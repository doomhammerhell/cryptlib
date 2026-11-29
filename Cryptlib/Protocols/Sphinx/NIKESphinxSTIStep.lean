/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.Sphinx.NIKESphinxSTIFront

namespace Cryptlib.Protocols.Sphinx.NIKESphinx

open OracleComp OracleSpec ENNReal
open Cryptlib.Protocols.Sphinx.Geometry (Geometry)
open Cryptlib.Protocols.Sphinx.Types
open Cryptlib.Protocols.Sphinx.Commands
open Cryptlib.Protocols.Sphinx.Constants
open Cryptlib.Protocols.Sphinx.Common (commandsToBytes zeroPadTo toVec32 xorBytes)
open Cryptlib.Protocols.Sphinx.KEMSphinx (procSpec ProcResult relayImpl keysKs keysTag keysEnc)
open Cryptlib.Protocols.Sphinx.Common (v0AD)
open Cryptlib.Protocols.Sphinx.KEMSphinx.RSOR (Name Msg Onion split join stepOf replyOf)
open Cryptlib.Primitives.WideBlockCipher (WideBlockCipher)
open Cryptlib.Primitives.MAC (MAC)
open Cryptlib.Primitives.KDF (KDF)
open Cryptlib.Primitives.StreamCipher (StreamCipher)
open Cryptlib.Primitives.NIKE.NIKE (NIKE)
open Cryptlib.Protocols.RSOR (Role)

/-! # STI↔ for NIKE Sphinx: a step of the hybrid from a uniform keystream

What is left of a step of the hybrid once the relay before the shown layer has a uniform
keystream: the layer after the relay against the first layer of an onion over the rest of the
path. The relay's blinding seed is uniform, so what lies after the relay starts afresh
(`dropGame`), and the keystream's tail with the filler is the filler of the rest of the
path. -/

section Final

variable (nike : NIKE) (cipher : WideBlockCipher) (macS : MAC) (kdfS : KDF)
  (streamS : StreamCipher) (geom : Geometry) (hvalid : geom.ValidForNIKE nike)
  (hmactag : macS.tagSize = macLength)
  (h16 : 16 ≤ geom.payloadTagLength + geom.forwardPayloadLength)

local notation "𝒮" => sphinx nike cipher macS kdfS streamS geom hvalid hmactag h16

/-- **The world a hybrid shows where the relay still waits, from what lies after the relay.**
The layer after the relay, from the hops' functions: those up to the relay from the hops' keys
with the relay's keystream `U`, those after it from `tail`, the element that reaches the hop
after the relay and the keys of the hops from there on. -/
noncomputable def tailFrontWT (dn : Role → Bool) (ρ : Role) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (D : (PropDraw
    nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom))
    A)) (U : KEMSphinx.Keystream geom)
    (tail : ByteArray × List HopKeys) : Protocols.RSOR.World 𝒮 where
  onion := layerFn nike macS kdfS streamS geom D.c.req D.o.1
    (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U))
      (keysKs geom streamS tail.2.toArray))
    (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS
        tail.2.toArray))
    (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (keysEnc cipher (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysEnc cipher
        tail.2.toArray))
    (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey
        (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (blindElem nike tail.1
        tail.2.toArray))
    ((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1)
  patch := (Protocols.RSOR.tailWorld (S := 𝒮) D.c.req D.o.1 D.c.pos D.c.back).patch

set_option maxHeartbeats 4000000 in
/-- **With what lies after the relay on the sender's own secret, that is the hybrid's world.**
Where the relay `ρ` still waits for its step, the world the hybrid shows in its game from a
uniform keystream is `tailFrontWT` on the tail of the forward path after the relay, from the
sender's secret through the relay's blinding seed. -/
theorem tailFrontWT_real (dn : Role → Bool) (ρ : Role) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (km seed : Vector
    UInt8 32) (D : (PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness
    nike geom) × (RSOR.Draw nike geom)) A))
    (U : KEMSphinx.Keystream geom) (u : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) (hon : tailFrontOn nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn ρ D.c) :
    tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn ((km, seed, D) :
        (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw
        nike geom)) A)) U u
      = tailFrontWT nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D U (tailOf nike
          kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) seed) := by
  obtain ⟨k, hk, -⟩ := hon.1
  have hk1 : k + 1 < D.c.req.fwd.hops.length := lt_of_eq_of_lt hk D.c.pos.isLt
  have hpos1 : D.c.pos.val - 1 = k :=
    (congrArg (· - 1) hk.symm).trans (Nat.add_sub_cancel k 1)
  have hpl : tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names
      (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D.k.1) = ((RSOR.path nike D.c.req.fwd []), k) := by
    unfold tailFrontPlace
    rw [ite_pos_inst _ hon, hpos1]
  have hJ : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) = k := congrArg Prod.snd hpl
  have hszF : (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size =
      D.c.req.fwd.hops.length := RSOR.path_size nike _ _
  have hposlt : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) < (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D).size := tailFrontPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
      dn D
  have hj1 : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1 < (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size := by
    rw [hJ, hszF]
    exact hk1
  have hjk : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) < (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), seed) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).length := by
    rw [hopKeysWith_length]
    exact hposlt
  have hT2 : (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) seed).2 = (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), seed) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).drop ((drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1) :=
    congrArg Prod.snd (tailOf_hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) seed (restKeys (((default, default, default), seed) : Rest) default) hposlt
        rfl)
  have hts := tail_splice nike macS kdfS streamS geom (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) seed (restKeys (((default, default, default), seed) : Rest) default) (restKeys
      (((default, default, default), default) : Rest) default) rfl hposlt
    (Util.Bytes.ofVector U) (fun b => b) (Util.Bytes.ofVector (nike.encodePublicKey
        (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D)))) rfl
  have e1 := nextOfStream_eq_layerFn nike cipher macS kdfS streamS geom D.c.req D.o.1
      (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey (drawKey nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), seed) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size) (drawPos nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (Util.Bytes.ofVector U) hvalid hmactag hj1
    hjk (Util.Bytes.size_ofVector _) (Util.Bytes.size_ofVector _)
  have e2 : layerFn nike macS kdfS streamS geom D.c.req D.o.1 (Function.update (keysKs geom streamS
      (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), seed) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U))
        (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), seed) : Rest) default) (drawHops nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysEnc cipher
            (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), seed) : Rest) default) (drawHops nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray)
        (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey (drawKey
            nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
            {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
            cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D))))
            (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), seed) : Rest) default) (drawHops nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) ((drawPos nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1)
      = layerFn nike macS kdfS streamS geom D.c.req D.o.1 (Function.update (keysKs geom streamS
          (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), seed) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Util.Bytes.ofVector U))
        (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysTag macS (hopKeysWith nike kdfS
            (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D)
            (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), default) : Rest) default) (drawHops nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS (tailOf
            nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) seed).2.toArray)) (spliceAt
            (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
            (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D)
            (keysEnc cipher (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), default) : Rest) default) (drawHops nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysEnc cipher
            (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) seed).2.toArray))
            (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey
            (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D))))
            (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), seed) : Rest) default) (drawHops nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) ((drawPos nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1) :=
    layerFn_succ_congr nike macS kdfS streamS geom D.c.req D.o.1 _ _ _ _ _ _ (drawPos nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) hj1
      (fun i hi => by
        rw [spliceAt_gt _ _ _ i hi, hT2]
        funext m
        unfold keysTag
        rw [toArray_drop_getElem!, Nat.add_sub_cancel' (Nat.succ_le_of_lt hi)])
      (fun i hi => by
        rw [spliceAt_gt _ _ _ i hi, hT2]
        funext m
        unfold keysEnc
        rw [toArray_drop_getElem!, Nat.add_sub_cancel' (Nat.succ_le_of_lt hi)])
  have e3 : layerFn nike macS kdfS streamS geom D.c.req D.o.1 (spliceAt (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Function.update (keysKs geom streamS
      (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom
      streamS (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) seed).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS (tailOf nike
      kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) seed).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (keysEnc cipher (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysEnc cipher (tailOf nike
      kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) seed).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (blindElem nike (tailOf nike
      kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) seed).1 (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) seed).2.toArray)) ((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1)
      = layerFn nike macS kdfS streamS geom D.c.req D.o.1 (Function.update (keysKs geom streamS
          (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), seed) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Util.Bytes.ofVector U))
        (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D) (keysTag macS (hopKeysWith nike kdfS
            (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D)
            (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), default) : Rest) default) (drawHops nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS (tailOf
            nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) seed).2.toArray)) (spliceAt
            (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
            (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D)
            (keysEnc cipher (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), default) : Rest) default) (drawHops nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysEnc cipher
            (tailOf nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) seed).2.toArray))
            (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey
            (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D))))
            (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (restKeys (((default,
            default, default), seed) : Rest) default) (drawHops nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) ((drawPos nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1) := by
    rw [hts.1, hts.2.2]
  have e0 : nextOfStream nike cipher macS kdfS streamS geom D.c.req D.o.1 (Util.Bytes.ofVector
      (nike.encodePublicKey (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), seed) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size) (D.c.pos.val - 1)
      (Util.Bytes.ofVector U)
      = nextOfStream nike cipher macS kdfS streamS geom D.c.req D.o.1 (Util.Bytes.ofVector
          (nike.encodePublicKey (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), seed) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Util.Bytes.ofVector U) := by
    rw [hpos1, hJ]
  unfold tailFrontViewS tailFrontViewU tailFrontWT
  rw [ite_pos_inst _ hon]
  exact congrArg (fun on : Onion geom => ({ onion := on, patch := (Protocols.RSOR.tailWorld (S :=
      𝒮) D.c.req D.o.1 D.c.pos D.c.back).patch } :
    Protocols.RSOR.World 𝒮)) (e0.trans (e1.trans (e2.trans e3.symm)))

open Classical in
/-- **The world a hybrid shows, from what lies after the relay**: `tailFrontWT` where the relay
`ρ` still waits for its step, and the hybrid's world elsewhere, which reads no keys of that
relay. -/
noncomputable def tailFrontPostW (dn : Role → Bool) (ρ : Role) {names : Role → Name}
    {A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary} (D : (PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) (U :
        (KEMSphinx.Keystream geom)) (tail : ByteArray × List HopKeys) :
    Protocols.RSOR.World 𝒮 :=
  if tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D.c then tailFrontWT
      nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D U tail else (tailHybWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn D.c D.o.1 D.o.2)

/-- **The adversary on `dropGame` that a step of the hybrid gives.** It draws what the game
from a uniform keystream draws besides the relay's blinding seed, names the secret of the
forward path, the path and the relay's place, and plays the game on the world shown from what
it is given. -/
noncomputable def tailFrontDropAdv (dn : Role → Bool) (ρ : Role) (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) : BlindAdversary nike where
  St := (KEMSphinx.Keystream geom) × Vector UInt8 32 × (PropDraw nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)
  pre := do
    let U ← $ᵗ (KEMSphinx.Keystream geom)
    let km ← $ᵗ (Vector UInt8 32)
    let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names _ (tailFrontDraw nike geom) A)
    return (((drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D), (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D), (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)), (U, km, D))
  post := fun s tail => tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
      s.2.1 s.2.2 (tailFrontPostW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ s.2.2
      s.1
    tail)

set_option maxHeartbeats 4000000 in
/-- **The hybrid's game from a uniform keystream is the game's side with the sender's own
secret.** -/
theorem tailFrontIdeal_evalDistEq_drop (dn : Role → Bool) (ρ : Role) (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)).Adversary) :
    PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names _ (tailFrontDraw nike geom) A
        (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
            nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
            (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) A
            (tailFrontMS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)
            (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)
            (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn)))
      =ᵈ dropGame kdfS (tailFrontDropAdv nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ
          names A) false := by
  have hL : PRGScheme.prgIdealExperiment (propStreamAdv nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names _
        (tailFrontDraw nike geom) A (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) A (tailFrontMS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn) (tailFrontPlainS nike cipher macS kdfS streamS
            geom hvalid hmactag h16 dn ρ dn) (tailFrontViewS nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn ρ dn)))
      = ($ᵗ (KEMSphinx.Keystream geom) >>= fun U => $ᵗ (Vector UInt8 32) >>= fun km =>
        $ᵗ (Vector UInt8 32) >>= fun seed => (propDrawOf nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A) >>=
            fun D =>
        $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun u => $ᵗ
            (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun v =>
            (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn names) A (tailFrontMS nike cipher macS kdfS
            streamS geom hvalid hmactag h16 dn ρ dn) (tailFrontPlainS nike cipher macS kdfS streamS
            geom hvalid hmactag h16 dn ρ dn) (tailFrontViewS nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn ρ dn)) ((km, seed, D) : (PropStrX nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
            (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) ×
            (RSOR.Draw nike geom)) A)) U u v) := by
    unfold PRGScheme.prgIdealExperiment propStreamAdv
    rfl
  have hR : dropGame kdfS (tailFrontDropAdv nike cipher macS kdfS streamS geom hvalid hmactag h16
      dn ρ names A) false
      = ($ᵗ (KEMSphinx.Keystream geom) >>= fun U => $ᵗ (Vector UInt8 32) >>= fun km => (propDrawOf
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
          : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names _ (tailFrontDraw nike geom) A) >>= fun
          D =>
        $ᵗ (Vector UInt8 32) >>= fun seed => $ᵗ (Vector UInt8 nike.privateKeySize) >>= fun _ =>
        tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D
            (tailFrontPostW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D U (tailOf
            nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
            Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
            : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher
            macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D) seed))) := by
    unfold dropGame tailFrontDropAdv
    simp only [bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
  rw [hL, hR]
  refine EvalDistEq.bind_right _ fun U => EvalDistEq.bind_right _ fun km => ?_
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun D => EvalDistEq.bind_right _ fun seed => ?_
  have hW : ∀ u : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)),
      tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn ((km, seed, D) :
      (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw
      nike geom)) A)) U u
      = tailFrontPostW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D U (tailOf nike
          kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) seed) := fun u => by
    unfold tailFrontPostW
    by_cases hon : tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D.c
    · rw [ite_pos_inst _ hon]
      exact tailFrontWT_real nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km seed D U
          u hon
    · rw [ite_neg_inst _ hon]
      unfold tailFrontViewS tailFrontViewU
      exact ite_neg_inst _ hon
  have hrun : ∀ u v : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)),
      (propStrRun nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) A (tailFrontMS nike cipher macS kdfS streamS
      geom hvalid hmactag h16 dn ρ dn) (tailFrontPlainS nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn ρ dn) (tailFrontViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
      ρ dn)) ((km, seed, D) : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) U u v
      = tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D
          (tailFrontPostW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D U (tailOf
          nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) seed)) := fun u v =>
    (tailFrontRun_world nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn ((km, seed,
        D) : (PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom)) A)) U u v).trans
      (congrArg (tailFrontRunW nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ km D) (hW
          u))
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun u => EvalDistEq.bind_right _ fun v =>
    Eq.mpr (congrArg (· =ᵈ _) (hrun u v)) EvalDistEq.rfl) ?_
  exact ((OracleComp.EvalDistEq.bind_const _ _).trans
    (OracleComp.EvalDistEq.bind_const _ _)).trans (OracleComp.EvalDistEq.bind_const _ _).symm

/-! ## A fresh start after the relay: the first layer over the rest of the path -/

/-- The payload's encryptions by the last hops read those hops' functions only, wherever they
are counted from. -/
theorem encTrace_shift (enc enc' : ℕ → ByteArray → ByteArray) (n n' : ℕ) (init : ByteArray)
    (m : ℕ) (h : ∀ i < m, enc (n - 1 - i) = enc' (n' - 1 - i)) :
    encTrace enc n init m = encTrace enc' n' init m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [encTrace_succ, encTrace_succ, ih fun i hi => h i (Nat.lt_succ_of_lt hi),
      h m (Nat.lt_succ_self m)]

/-- **The keys of the hops after the relay, from a fresh secret**, are the keys of the route
from the shown position on. -/
theorem tailFrontTail_keys (dn : Role → Bool) (ρ : Role) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (D : (PropDraw
    nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom))
    A)) (k : ℕ) (hp : D.c.pos.val = k + 1)
    (hpl : tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names
        (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D.k.1) = ((RSOR.path nike D.c.req.fwd []), k))
    (c' : nike.PrivateKey) (last : List RoutingCommand) :
    (freshTail nike kdfS c' (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2
      = RSOR.hopKeys nike kdfS c' (RSOR.path nike (D.c.req.fwd.drop D.c.pos) last)
        (RSOR.path nike (D.c.req.fwd.drop D.c.pos) last).size := by
  have hJ : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) = k := congrArg Prod.snd hpl
  have hH : (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) = (RSOR.path nike D.c.req.fwd []).modify k (fun h : PathHop =>
      { h with publicKey := Util.Bytes.ofVector (nike.encodePublicKey D.k.1.1) }) := by
    unfold drawHops
    beta_reduce
    rw [hpl]
  have hS : (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D).size = D.c.req.fwd.hops.length := by
    rw [hH, Array.size_modify]
    exact RSOR.path_size nike _ _
  have hl : (RSOR.path nike (D.c.req.fwd.drop D.c.pos) last).size = D.c.req.fwd.hops.length - (k +
      1) := by
    refine (RSOR.path_size nike (D.c.req.fwd.drop D.c.pos) last).trans ?_
    show (D.c.req.fwd.hops.drop D.c.pos.val).length = _
    rw [List.length_drop, hp]
  unfold freshTail
  rw [hJ, hS, hl]
  refine hopKeys_congr_pub nike kdfS c' _ _ _ fun i hi => ?_
  have hi' : k + 1 + i < D.c.req.fwd.hops.length := Nat.add_lt_of_lt_sub' hi
  rw [hH, hp]
  have hx := path_modify_extract nike geom D.c.req.fwd [] k i (fun h : PathHop =>
      { h with publicKey := Util.Bytes.ofVector (nike.encodePublicKey D.k.1.1) }) hi'
  exact (congrArg (·.publicKey) hx).trans
    ((congrArg (·.publicKey) (RSOR.path_getElem! nike D.c.req.fwd [] (k + 1 + i) hi')).trans
      ((congrArg (·.publicKey)
          (RSOR.path_getElem! nike D.c.req.fwd last (k + 1 + i) hi')).symm.trans
        (congrArg (·.publicKey)
          (path_drop_getElem! nike geom D.c.req.fwd last (k + 1) i hi')).symm))

set_option maxHeartbeats 8000000 in
/-- **With a fresh start after the relay, the shown layer is the first layer of an onion over
the rest of the path.** Where the relay `ρ` still waits for its step, `tailFrontWT` on a fresh
secret's tail is the world in the middle with that secret, when the middle world's onion
builds and its filler is the forward path's filler followed by the front of the padding. -/
theorem tailFrontWT_fresh (dn : Role → Bool) (ρ : Role) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)).Adversary} (D : (PropDraw
    nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
    kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag
    h16 (fun r => dn r || r == ρ) c)) ρ names ((RSOR.Randomness nike geom) × (RSOR.Draw nike geom))
    A)) (U : KEMSphinx.Keystream geom)
    (dm : RSOR.Draw nike geom) (hon : tailFrontOn nike cipher macS kdfS streamS geom hvalid hmactag
        h16 dn ρ D.c)
    (hB1 : pathBuilds geom (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]) 1) (pkt :
        ByteArray)
    (hpkt : RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (D.c.req.fwd.drop
        D.c.pos) [.recipient D.c.req.receiver]) dm (RSOR.body nike macS kdfS streamS geom D.c.req
        D.o.1) 0 = .ok pkt)
    (hfil : RSOR.filler nike geom (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
        D.c.req.receiver]) dm
      = (RSOR.filler nike geom (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]) D.o.1.1)
          ++ frontPad geom (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
          : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom streamS (freshTail nike kdfS
          (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (D.c.req.fwd.hops.length - 1)) :
    tailFrontWT nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ D U (freshTail nike kdfS
        (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)) = tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 D.c
        D.o.1 dm := by
  obtain ⟨hnnh, hper, hrouting, -⟩ := id hvalid
  obtain ⟨k, hk, -⟩ := hon.1
  have hk1 : k + 1 < D.c.req.fwd.hops.length := lt_of_eq_of_lt hk D.c.pos.isLt
  have hpos1 : D.c.pos.val - 1 = k :=
    (congrArg (· - 1) hk.symm).trans (Nat.add_sub_cancel k 1)
  have hpl : tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names
      (⟨D.keys, D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D.k.1) = ((RSOR.path nike D.c.req.fwd []), k) := by
    unfold tailFrontPlace
    rw [ite_pos_inst _ hon, hpos1]
  have hJ : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
      cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) = k := congrArg Prod.snd hpl
  have hJk1 : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1 < D.c.req.fwd.hops.length := lt_of_eq_of_lt (congrArg (· + 1) hJ) hk1
  have hJpos : (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1 = D.c.pos.val := (congrArg (· + 1) hJ).trans hk
  have hszF : (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size =
      D.c.req.fwd.hops.length := RSOR.path_size nike _ _
  have hlP : (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size =
      D.c.req.fwd.hops.length - ((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) + 1) := by
    refine (RSOR.path_size nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).trans ?_
    show (D.c.req.fwd.hops.drop D.c.pos.val).length = _
    rw [List.length_drop, hJpos]
  have hKT : (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2 = (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom dm) (RSOR.path nike
      (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path nike (D.c.req.fwd.drop
      D.c.pos) [.recipient D.c.req.receiver]).size) := tailFrontTail_keys nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ D k hk.symm hpl (RSOR.clientKey nike geom dm)
      [.recipient D.c.req.receiver]
  have hp0 := layer_zero_pktFn nike cipher macS kdfS streamS geom (RSOR.path nike (D.c.req.fwd.drop
      D.c.pos) [.recipient D.c.req.receiver]) dm (RSOR.body nike macS kdfS streamS geom D.c.req
      D.o.1) pkt hpkt
    (RSOR.path_keys nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver])
  unfold nikePktFn at hp0
  by_cases hb : (RSOR.body nike macS kdfS streamS geom D.c.req D.o.1).size =
      geom.forwardPayloadLength
  swap
  · rw [ite_eq_right hb] at hp0
    cases hp0
  rw [ite_eq_left hb] at hp0
  obtain ⟨s, hs, hpk⟩ := Option.map_eq_some_iff.mp hp0
  have hposP : 0 < (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size
      := by
    rw [hlP]
    exact Nat.sub_pos_of_lt hJk1
  have hz := layerHdr_zero geom (keysKs geom streamS (RSOR.hopKeys nike kdfS (RSOR.clientKey nike
      geom dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path
      nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size).toArray) (keysTag macS
      (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom dm) (RSOR.path nike (D.c.req.fwd.drop
      D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path nike (D.c.req.fwd.drop D.c.pos)
      [.recipient D.c.req.receiver]).size).toArray)
    (groupElem nike (RSOR.clientKey nike geom dm) (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom
        dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path
        nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size).toArray) (RSOR.filler
        nike geom (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) dm)
        (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) s hposP hs
  have hpk' : pkt = layerHdr geom (keysKs geom streamS (RSOR.hopKeys nike kdfS (RSOR.clientKey nike
      geom dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path
      nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size).toArray) (keysTag macS
      (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom dm) (RSOR.path nike (D.c.req.fwd.drop
      D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path nike (D.c.req.fwd.drop D.c.pos)
      [.recipient D.c.req.receiver]).size).toArray)
        (groupElem nike (RSOR.clientKey nike geom dm) (RSOR.hopKeys nike kdfS (RSOR.clientKey nike
            geom dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver])
            (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
            D.c.req.receiver]).size).toArray) (RSOR.filler nike geom (RSOR.path nike
            (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) dm) (RSOR.path nike
            (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) 0
      ++ encTrace (keysEnc cipher (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom dm) (RSOR.path
          nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path nike
          (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size).toArray) (RSOR.path nike
          (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size ((⟨Array.replicate
          geom.payloadTagLength 0⟩ : ByteArray) ++ (RSOR.body nike macS kdfS streamS geom D.c.req
          D.o.1)) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size :=
          by
    rw [← hz]
    exact hpk.symm
  have hT : (nikeHdrTrace geom (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom
      streamS (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS (freshTail
      nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (blindElem nike (freshTail
      nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (RSOR.filler nike geom (RSOR.path nike D.c.req.fwd [.recipient
      D.c.req.receiver]) D.o.1.1) (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver])
      (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size).isSome :=
    (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ (RSOR.path nike D.c.req.fwd [.recipient
        D.c.req.receiver]) (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size).trans
      (pathBuilds_route nike geom D.c.req.fwd _ hB1 _)
  have hLF := layerFn_eq nike macS kdfS streamS geom D.c.req D.o.1 (spliceAt (drawPos nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Function.update (keysKs geom streamS
      (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom
      streamS (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS (freshTail
      nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (keysEnc cipher (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysEnc cipher (freshTail
      nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (blindElem nike (freshTail
      nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray))
    ((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike
        cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮}
        (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1) hb hT
  have hfill : (RSOR.filler nike geom (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver])
      D.o.1.1).size = (geom.nrHops - D.c.req.fwd.hops.length) * geom.perHopRoutingInfoLength := by
    rw [filler_size nike geom hrouting, hszF]
  have hkf : ∀ m, ((Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U)) m).size =
      (geom.routingInfoLength + geom.perHopRoutingInfoLength) := fun m => by
    by_cases hm : m = (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)
    · rw [hm, Function.update_self]
      exact Util.Bytes.size_ofVector _
    · rw [Function.update_of_ne hm]
      exact streamS.keystream_size _ _ _
  have hH := layerHdr_spliceAt_route nike geom D.c.req.fwd [.recipient D.c.req.receiver]
      (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom
      streamS (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)
    (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS (freshTail
        nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2.toArray) (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey
        (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (blindElem nike (freshTail
        nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2.toArray) (RSOR.filler nike geom (RSOR.path nike D.c.req.fwd [.recipient
        D.c.req.receiver]) D.o.1.1) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)
    (le_of_lt hJk1) hnnh (by omega) hrouting hfill hkf
    (fun m => streamS.keystream_size _ _ _)
    (fun i m => (Util.Bytes.size_ofVector _).trans hmactag)
    (fun i m => (Util.Bytes.size_ofVector _).trans hmactag) 0 hJk1
  rw [hJpos] at hH
  have hH' : layerHdr geom (keysKs geom streamS (freshTail nike kdfS (RSOR.clientKey nike geom dm)
      (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray) (keysTag macS (freshTail nike kdfS (RSOR.clientKey nike geom dm)
      (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray) (blindElem nike (freshTail nike kdfS (RSOR.clientKey nike geom dm)
      (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray) ((RSOR.filler nike geom (RSOR.path nike D.c.req.fwd [.recipient
      D.c.req.receiver]) D.o.1.1) ++ frontPad geom (spliceAt (drawPos nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom
      streamS (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (D.c.req.fwd.hops.length - 1)) (RSOR.path nike (D.c.req.fwd.drop D.c.pos)
      [.recipient D.c.req.receiver]) 0
      = layerHdr geom (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
          : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom streamS (freshTail nike kdfS
          (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (keysTag macS (freshTail nike kdfS (RSOR.clientKey nike geom dm)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey
          (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (blindElem nike (freshTail nike kdfS (RSOR.clientKey nike geom dm)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray)) (RSOR.filler nike geom (RSOR.path nike D.c.req.fwd
          [.recipient D.c.req.receiver]) D.o.1.1) (RSOR.path nike D.c.req.fwd [.recipient
          D.c.req.receiver]) ((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) + 1) :=
    hH.trans (congrArg (layerHdr geom (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (Function.update (keysKs geom streamS (hopKeysWith nike kdfS (drawKey nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (drawPos nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom
        streamS (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
        hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (keysTag macS (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysTag macS (freshTail
        nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2.toArray)) (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey
        (nike.derivePublicKey (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D)))) (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (blindElem nike (freshTail
        nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D)).2.toArray)) (RSOR.filler nike geom (RSOR.path nike D.c.req.fwd [.recipient
        D.c.req.receiver]) D.o.1.1) (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]))
        hJpos.symm)
  have hgg : (blindElem nike (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray) = groupElem nike (RSOR.clientKey nike geom dm) (RSOR.hopKeys nike kdfS
      (RSOR.clientKey nike geom dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
      D.c.req.receiver]) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
      D.c.req.receiver]).size).toArray := by
    rw [hKT]
    funext i
    exact (groupElem_eq_blindElem nike (RSOR.clientKey nike geom dm) (RSOR.hopKeys nike kdfS
        (RSOR.clientKey nike geom dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
        D.c.req.receiver]) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
        D.c.req.receiver]).size).toArray i).symm
  have hdrR : layerHdr geom (keysKs geom streamS (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom
      dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path nike
      (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size).toArray) (keysTag macS
      (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom dm) (RSOR.path nike (D.c.req.fwd.drop
      D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path nike (D.c.req.fwd.drop D.c.pos)
      [.recipient D.c.req.receiver]).size).toArray)
        (groupElem nike (RSOR.clientKey nike geom dm) (RSOR.hopKeys nike kdfS (RSOR.clientKey nike
            geom dm) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver])
            (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient
            D.c.req.receiver]).size).toArray) (RSOR.filler nike geom (RSOR.path nike
            (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) dm) (RSOR.path nike
            (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) 0
      = layerHdr geom (keysKs geom streamS (freshTail nike kdfS (RSOR.clientKey nike geom dm)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names) D)
          (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D)).2.toArray) (keysTag macS (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
          : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray) (blindElem nike (freshTail nike kdfS (RSOR.clientKey nike
          geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).1 (freshTail nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray) ((RSOR.filler nike geom (RSOR.path nike D.c.req.fwd
          [.recipient D.c.req.receiver]) D.o.1.1) ++ frontPad geom (spliceAt (drawPos nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 dn ρ dn names) D) (Function.update (keysKs geom streamS
          (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (restKeys (((default, default, default), default) : Rest) default)
          (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb
          nike cipher macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ) c)) ρ names
          (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn names)
          D).size).toArray) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (Util.Bytes.ofVector U)) (keysKs geom streamS (freshTail nike kdfS
          (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D)).2.toArray)) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
          == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
          dn ρ dn names) D) (D.c.req.fwd.hops.length - 1)) (RSOR.path nike (D.c.req.fwd.drop
          D.c.pos) [.recipient D.c.req.receiver]) 0 := by
    rw [hfil, ← hgg, hKT]
  have har : ∀ (n j i : ℕ), i < n - (j + 1) →
      j < n - 1 - i ∧ n - 1 - i - (j + 1) = n - (j + 1) - 1 - i := by
    intro n j i h
    omega
  have hEnc : encTrace (spliceAt (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (keysEnc cipher (hopKeysWith nike kdfS (drawKey nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names D) (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (restKeys (((default, default, default), default) : Rest) default) (drawHops nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
      kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D).size).toArray) (keysEnc cipher (freshTail
      nike kdfS (RSOR.clientKey nike geom dm) (drawHops nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r == ρ)
      c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn ρ dn
      names) D)).2.toArray)) (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size
      ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray) ++ (RSOR.body nike macS kdfS streamS
      geom D.c.req D.o.1)) ((RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size -
      ((drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
      macS kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1))
      = encTrace (keysEnc cipher (RSOR.hopKeys nike kdfS (RSOR.clientKey nike geom dm) (RSOR.path
          nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]) (RSOR.path nike
          (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size).toArray) (RSOR.path nike
          (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size ((⟨Array.replicate
          geom.payloadTagLength 0⟩ : ByteArray) ++ (RSOR.body nike macS kdfS streamS geom D.c.req
          D.o.1)) (RSOR.path nike (D.c.req.fwd.drop D.c.pos) [.recipient D.c.req.receiver]).size :=
          by
    rw [show (RSOR.path nike D.c.req.fwd [.recipient D.c.req.receiver]).size - ((drawPos nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS
        kdfS streamS geom hvalid hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun r => dn r || r == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 dn ρ dn names) D) + 1) = (RSOR.path nike (D.c.req.fwd.drop
        D.c.pos) [.recipient D.c.req.receiver]).size from by rw [hszF, hlP]]
    refine encTrace_shift _ _ _ _ _ _ fun i hi => ?_
    obtain ⟨h1, h2⟩ := har D.c.req.fwd.hops.length (drawPos nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 dn c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
        hon) => tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun r => dn r || r
        == ρ) c)) ρ names (tailFrontPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 dn
        ρ dn names) D) i (lt_of_lt_of_eq hi hlP)
    rw [hszF, spliceAt_gt _ _ _ _ h1, h2, hKT, ← hlP]
  have hfinal := hLF.trans (congrArg (split geom)
    ((congrArg₂ (· ++ ·) (hH'.symm.trans hdrR.symm) hEnc).trans hpk'.symm))
  unfold tailFrontWT tailMidWorld
  refine congrArg (fun on : Onion geom => ({ onion := on, patch := (Protocols.RSOR.tailWorld (S :=
      𝒮) D.c.req D.o.1 D.c.pos D.c.back).patch } :
    Protocols.RSOR.World 𝒮)) ?_
  rw [hpkt]
  exact hfinal

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
