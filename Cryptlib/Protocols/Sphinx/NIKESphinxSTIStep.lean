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

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
