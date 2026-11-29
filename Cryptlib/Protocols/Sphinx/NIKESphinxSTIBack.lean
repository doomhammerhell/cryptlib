/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.Sphinx.NIKESphinxSTI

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

/-! # STI↔ for NIKE Sphinx: the whole backward path and the path cut at the honest relay

From a uniform keystream at the honest backward relay, the world of the request with the whole
backward path, at the relay's keystream with its head shifted, is the world of the request with
the path cut at the relay. -/

section Final

variable (nike : NIKE) (cipher : WideBlockCipher) (macS : MAC) (kdfS : KDF)
  (streamS : StreamCipher) (geom : Geometry) (hvalid : geom.ValidForNIKE nike)
  (hmactag : macS.tagSize = macLength)
  (h16 : 16 ≤ geom.payloadTagLength + geom.forwardPayloadLength)

local notation "𝒮" => sphinx nike cipher macS kdfS streamS geom hvalid hmactag h16

/-- The hops' keys of a request's backward path on a draw, the honest backward relay's
replaced. -/
def tbK (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary} (x :
    PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
    {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
    macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
    hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) : List HopKeys
    :=
  drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon
      : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS kdfS
      streamS geom hvalid hmactag h16 Q names) (propPayRest nike cipher macS kdfS streamS geom
      hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names x) default) default

/-- The hops' keystreams. -/
def tbKs (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary} (x :
    PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
    {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
    macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
    hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) : ℕ → ByteArray
    :=
  keysKs geom streamS (tbK nike cipher macS kdfS streamS geom hvalid hmactag h16 Q x).toArray

/-- The hops' tagging functions. -/
def tbTg (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary} (x :
    PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
    {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
    macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
    hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) :
    ℕ → ByteArray → ByteArray :=
  keysTag macS (tbK nike cipher macS kdfS streamS geom hvalid hmactag h16 Q x).toArray

/-- The elements that reach the hops. -/
def tbGe (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary} (x :
    PropStrX nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
    {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
    macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
    hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)) .back names (RSOR.Randomness nike geom) A) : ℕ → ByteArray
    :=
  blindElem nike (Util.Bytes.ofVector (nike.encodePublicKey (nike.derivePublicKey (drawKey nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names x.2.2))))
    (tbK nike cipher macS kdfS streamS geom hvalid hmactag h16 Q x).toArray

set_option maxHeartbeats 4000000 in
/-- **The hops up to the honest backward relay have the same keys on the whole backward path
and on the path cut at the relay.** -/
theorem tbK_front {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A) :
    ∀ i, i < (x.2.2.c.back : ℕ) + 1 → (tbK nike cipher macS kdfS streamS geom hvalid hmactag h16
        (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x).toArray[i]! = (tbK nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) x).toArray[i]! := by
  have hk : (x.2.2.c.back : ℕ) < x.2.2.c.req.back.hops.length := x.2.2.c.back.isLt
  have hlenc : (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length = (x.2.2.c.back : ℕ) + 1 :=
    (List.length_take (l := x.2.2.c.req.back.hops)).trans (Nat.min_eq_left (Nat.succ_le_of_lt hk))
  have hkc : (x.2.2.c.back : ℕ) < (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length :=
      lt_of_lt_of_eq (Nat.lt_succ_self _) hlenc.symm
  have hs0w : (RSOR.path nike x.2.2.c.req.back []).size = x.2.2.c.req.back.hops.length :=
      RSOR.path_size nike _ _
  have hs0c : (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) []).size = (x.2.2.c.back :
      ℕ) + 1 := (RSOR.path_size nike _ _).trans hlenc
  have hrelw : x.2.2.c.req.back.hops[(x.2.2.c.back : ℕ)]'hk = honAt nike cipher macS kdfS streamS
      geom hvalid hmactag h16 .back names x.2.2.k.1 x.2.2.keys .back :=
    x.2.2.c.backRelay
  have hkeyw : (x.2.2.c.req.back.hops[(x.2.2.c.back : ℕ)]'hk).key = x.2.2.k.1 := by
    rw [hrelw]
    rfl
  have hkeyc : ((x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops[(x.2.2.c.back : ℕ)]'hkc).key =
      x.2.2.k.1 := by
    have h1 : (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops[(x.2.2.c.back : ℕ)]'hkc =
        x.2.2.c.req.back.hops[(x.2.2.c.back : ℕ)]'hk := List.getElem_take
    rw [h1, hrelw]
    rfl
  have hmodw := modify_publicKey_self (RSOR.path nike x.2.2.c.req.back []) (x.2.2.c.back : ℕ)
    (Util.Bytes.ofVector (nike.encodePublicKey x.2.2.k.1.1)) (lt_of_lt_of_eq hk hs0w.symm) (by
      rw [RSOR.path_getElem! nike _ _ _ hk]
      exact congrArg (fun key : RSOR.Key nike =>
        Util.Bytes.ofVector (nike.encodePublicKey key.1)) hkeyw)
  have hmodc := modify_publicKey_self (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
      []) (x.2.2.c.back : ℕ)
    (Util.Bytes.ofVector (nike.encodePublicKey x.2.2.k.1.1))
    (lt_of_lt_of_eq (Nat.lt_succ_self _) hs0c.symm) (by
      rw [RSOR.path_getElem! nike _ _ _ hkc]
      exact congrArg (fun key : RSOR.Key nike =>
        Util.Bytes.ofVector (nike.encodePublicKey key.1)) hkeyc)
  have hKw : tbK nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) x = hopKeysWith nike kdfS (drawKey nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names x.2.2) (RSOR.path nike x.2.2.c.req.back
      []) (x.2.2.c.back : ℕ) (restKeys (propPayRest nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names x) default).1 default) (RSOR.path nike x.2.2.c.req.back []).size
      := by
    unfold tbK drawKeys drawHops
    exact congrArg (fun hp : Array PathHop => hopKeysWith nike kdfS (drawKey nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names x.2.2) hp (x.2.2.c.back : ℕ) (restKeys (propPayRest
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names x) default).1 default) hp.size) hmodw
  have hKc : tbK nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) x = hopKeysWith nike kdfS (drawKey nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names x.2.2) (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) []) (x.2.2.c.back : ℕ) (restKeys (propPayRest nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names x) default).1 default) (RSOR.path nike (x.2.2.c.req.back.take
      (x.2.2.c.back + 1)) []).size := by
    unfold tbK drawKeys drawHops
    exact congrArg (fun hp : Array PathHop => hopKeysWith nike kdfS (drawKey nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names x.2.2) hp (x.2.2.c.back : ℕ) (restKeys (propPayRest
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) .back names (propStrPay nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest
        𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
        {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) c)) .back names x) default).1 default) hp.size) hmodc
  intro i hi
  rw [hKc, hKw]
  exact hopKeysWith_cut nike kdfS _ (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [])
      (RSOR.path nike x.2.2.c.req.back []) (x.2.2.c.back : ℕ) _ (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) []).size (RSOR.path nike x.2.2.c.req.back []).size
    (by rw [hs0c, hs0w]; exact Nat.succ_le_of_lt hk)
    (fun m hm => by
      have hm' : m < (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length := lt_of_lt_of_eq hm
          (RSOR.path_size nike _ _)
      have hmw : m < x.2.2.c.req.back.hops.length :=
        lt_of_lt_of_le (lt_of_lt_of_eq hm' hlenc) (Nat.succ_le_of_lt hk)
      rw [RSOR.path_getElem! nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [] m hm',
          RSOR.path_getElem! nike x.2.2.c.req.back [] m hmw]
      exact congrArg (fun h : Protocols.RSOR.Hop Name (RSOR.Key nike) =>
        Util.Bytes.ofVector (nike.encodePublicKey h.key.1)) List.getElem_take)
    i (lt_of_lt_of_eq hi hs0c.symm)

/-- So the hops in front of the relay have the same keystreams, tagging functions and
elements, and the relay the same element. -/
theorem tb_front {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A) :
    (∀ m < (x.2.2.c.back : ℕ), (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
        nike cipher macS kdfS streamS geom hvalid hmactag h16) x) m = (tbKs nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
        h16) x) m ∧ (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16) x) m = (tbTg nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) m ∧
        (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
        streamS geom hvalid hmactag h16) x) m = (tbGe nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) m)
      ∧ (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) = (tbGe nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
          h16) x) (x.2.2.c.back : ℕ) := by
  have hkeys := tbK_front nike cipher macS kdfS streamS geom hvalid hmactag h16 x
  have hgeAll : ∀ m, m ≤ (x.2.2.c.back : ℕ) → (tbGe nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) m = (tbGe nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) x) m := fun m hm =>
    blindElem_congr_lt nike _ _ _ m fun n hn => by
      rw [hkeys n (lt_of_lt_of_le hn (Nat.le_succ_of_le hm))]
  refine ⟨fun m hm => ⟨?_, ?_, hgeAll m (le_of_lt hm)⟩, hgeAll _ (le_refl _)⟩
  · unfold tbKs keysKs
    rw [hkeys m (Nat.lt_succ_of_lt hm)]
  · funext M
    unfold tbTg keysTag
    rw [hkeys m (Nat.lt_succ_of_lt hm)]

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- The shifted keystream has a keystream's length. -/
theorem midShiftU_size (kf : ℕ → ByteArray) (tg : ℕ → ByteArray → ByteArray)
    (ge : ℕ → ByteArray) (fil fil' : ByteArray) (path path' : Array PathHop) (J : ℕ)
    (U : ByteArray) (hU : U.size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)) :
    (midShiftU nike geom kf tg ge fil fil' path path' J U).size = (geom.routingInfoLength +
        geom.perHopRoutingInfoLength) := by
  unfold midShiftU
  rw [ByteArray.size_append, Cryptlib.Protocols.Sphinx.Common.size_xorBytes,
    ByteArray.size_extract, ByteArray.size_extract, hU]
  omega

/-- **The honest backward relay's keystream for the whole backward path that matches a
keystream for the path cut at the relay**: its head shifted by the difference of what the
relay masks on the two paths. -/
def tailBackShift {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (U : KEMSphinx.Keystream geom) : KEMSphinx.Keystream geom :=
  Util.Bytes.toVecN _ (if (x.2.2.c.back : ℕ) + 1 < x.2.2.c.req.back.hops.length then (midShiftU
      nike geom (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x) (tbTg nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbGe nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take
      (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back
      [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
      [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U)) else (lastShiftU geom
      (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
      x.2.2.o.2.1) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back +
      1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.2.2.2]) (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
      x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U)))

/-- The draws on which the two requests' worlds show the same: both reply headers build. -/
def tailBackGood {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A) : Prop :=
  pathBuilds geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike
      x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]).size ∧ pathBuilds geom (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]).size

set_option maxHeartbeats 4000000 in
/-- **The reply's header over the whole backward path, at the shifted keystream, and over the
path cut at the relay.** The bytes under the relay's tag are the same, and with the same tag
there so is the header of every layer up to the relay. -/
theorem tb_hdr_shift {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (U : KEMSphinx.Keystream geom) (hg : tailBackGood nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x) (T : ByteArray)
    (hT : T.size = macLength) :
    hdrMsg geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16
        (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
        (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid hmactag h16 x
        U))) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
        nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ => T)
        (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
        streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back
        [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply
        x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ)
        = hdrMsg geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16
            (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
            (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
            (x.2.2.c.back : ℕ) fun _ => T) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag
            h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike
            geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
            x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
            [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ)
      ∧ ∀ i, i ≤ (x.2.2.c.back : ℕ) →
        layerHdr geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
            (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid hmactag
            h16 x U))) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16
            (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
            fun _ => T) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path
            nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike
            x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) i
          = layerHdr geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag
              h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
              ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
              (x.2.2.c.back : ℕ) fun _ => T) (tbGe nike cipher macS kdfS streamS geom hvalid
              hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
              (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
              [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike (x.2.2.c.req.back.take
              (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) i := by
  obtain ⟨hBw, hBc⟩ := hg
  obtain ⟨hnnh, hper, hrouting, -⟩ := id hvalid
  obtain ⟨hfront, hgeK⟩ := tb_front nike cipher macS kdfS streamS geom hvalid hmactag h16 x
  have hk : (x.2.2.c.back : ℕ) < x.2.2.c.req.back.hops.length := x.2.2.c.back.isLt
  have hlenc : (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length = (x.2.2.c.back : ℕ) + 1 :=
    (List.length_take (l := x.2.2.c.req.back.hops)).trans (Nat.min_eq_left (Nat.succ_le_of_lt hk))
  have hszw : (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]).size =
      x.2.2.c.req.back.hops.length := RSOR.path_size nike _ _
  have hszc : (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
      x.2.2.o.2.2.2]).size = (x.2.2.c.back : ℕ) + 1 := (RSOR.path_size nike _ _).trans hlenc
  have hpath : ∀ i < (x.2.2.c.back : ℕ), (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.2.2.2])[i]!.commands = (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
      [.surbReply x.2.2.o.2.2.2])[i]!.commands
      ∧ (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])[i + 1]!.id = (RSOR.path nike
          (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])[i + 1]!.id := fun
          i hi => by
    have hiw : i < x.2.2.c.req.back.hops.length := lt_trans hi hk
    have hic : i < (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length := lt_of_lt_of_eq
        (Nat.lt_succ_of_lt hi) hlenc.symm
    have hi1w : i + 1 < x.2.2.c.req.back.hops.length := lt_of_le_of_lt (Nat.succ_le_of_lt hi) hk
    have hi1c : i + 1 < (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length :=
      lt_of_lt_of_eq (Nat.succ_lt_succ hi) hlenc.symm
    rw [RSOR.path_getElem! nike x.2.2.c.req.back _ i hiw, RSOR.path_getElem! nike
        (x.2.2.c.req.back.take (x.2.2.c.back + 1)) _ i hic,
      RSOR.path_getElem! nike x.2.2.c.req.back _ (i + 1) hi1w, RSOR.path_getElem! nike
          (x.2.2.c.req.back.take (x.2.2.c.back + 1)) _ (i + 1) hi1c]
    exact ⟨(ite_eq_right (Nat.ne_of_lt hi1w)).trans (ite_eq_right (Nat.ne_of_lt hi1c)).symm,
      congrArg (fun h : Protocols.RSOR.Hop Name (RSOR.Key nike) => h.name)
        (List.getElem_take (xs := x.2.2.c.req.back.hops)).symm⟩
  have hUs : (Util.Bytes.ofVector U).size = (geom.routingInfoLength + geom.perHopRoutingInfoLength)
      := Util.Bytes.size_ofVector _
  have hkfw : ∀ k, ((tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x) k).size = (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := fun k => streamS.keystream_size _ _ _
  have hkfc : ∀ k, ((tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x) k).size = (geom.routingInfoLength +
      geom.perHopRoutingInfoLength) := fun k => streamS.keystream_size _ _ _
  have htgw : ∀ i m, ((tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16) x) i m).size = macLength :=
    fun i m => (Util.Bytes.size_ofVector _).trans hmactag
  have htgc : ∀ i m, ((tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16) x) i m).size = macLength :=
    fun i m => (Util.Bytes.size_ofVector _).trans hmactag
  have hgew : ∀ k, ((tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x) k).size = nike.publicKeySize :=
    fun k => (blindElem_size nike _ _ k).trans (Util.Bytes.size_ofVector _)
  have hnw : (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]).size ≤ geom.nrHops :=
      le_of_eq_of_le hszw x.2.2.c.req.back.length_le
  have hfillw : (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
      x.2.2.o.2.1).size = (geom.nrHops - (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.2.2.2]).size) * geom.perHopRoutingInfoLength :=
    filler_size nike geom hrouting _ _
  have hfillc : (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
      [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1).size = (geom.nrHops - (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]).size) *
      geom.perHopRoutingInfoLength :=
    filler_size nike geom hrouting _ _
  have hB1c : pathBuilds geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
      [.surbReply x.2.2.o.2.2.2]) 1 := nikeHdrTrace_isSome_of_le geom _ _ _ _ (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) 1 (x.2.2.c.back : ℕ)
      (by
    rw [show 1 + (x.2.2.c.back : ℕ) = (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
        [.surbReply x.2.2.o.2.2.2]).size from (Nat.add_comm 1 _).trans hszc.symm]
    exact hBc)
  by_cases hmid : (x.2.2.c.back : ℕ) + 1 < x.2.2.c.req.back.hops.length
  · have hSh : (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x U)) = (midShiftU nike geom (tbKs nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbTg nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) x) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path
      nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.filler nike geom
      (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
      x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ)
      (Util.Bytes.ofVector U)) := by
      unfold tailBackShift
      rw [ite_eq_left hmid]
      exact Util.Bytes.ofVector_toVecN _ (midShiftU_size nike geom _ _ _ _ _ _ _ _ _ hUs)
    rw [hSh]
    exact midHdr_shift nike geom hvalid (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16
        (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbKs nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) x) (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
        cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbTg nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
        (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
        streamS geom hvalid hmactag h16) x) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag
        h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike
        geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.filler
        nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
        x.2.2.o.2.2.2]) x.2.2.o.2.1)
      (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike
          (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ)
          (Util.Bytes.ofVector U) T (lt_of_lt_of_eq hmid hszw.symm) hszc.symm hfront hgeK hpath (by
        rw [RSOR.path_getElem! nike x.2.2.c.req.back _ (x.2.2.c.back : ℕ) hk]
        exact ite_eq_right (Nat.ne_of_lt hmid))
      hBw hB1c hnw hfillw hfillc hkfw hkfc hUs htgw htgc hT hgew
  · have hlast : (x.2.2.c.back : ℕ) + 1 = x.2.2.c.req.back.hops.length :=
      Nat.le_antisymm (Nat.succ_le_of_lt hk) (Nat.le_of_not_lt hmid)
    have hSh : (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x U)) = (lastShiftU geom (RSOR.filler nike geom (RSOR.path nike
        x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.filler nike geom (RSOR.path
        nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1)
        (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike
        (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back : ℕ)
        (Util.Bytes.ofVector U)) := by
      unfold tailBackShift
      rw [ite_eq_right hmid]
      exact Util.Bytes.ofVector_toVecN _ (lastShiftU_size geom _ _ _ _ _ _ hUs)
    have hB1w : pathBuilds geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) 1 :=
      nikeHdrTrace_isSome_of_le geom _ _ _ _ (RSOR.path nike x.2.2.c.req.back [.surbReply
          x.2.2.o.2.2.2]) 1 (x.2.2.c.back : ℕ) (by
        rw [show 1 + (x.2.2.c.back : ℕ) = (RSOR.path nike x.2.2.c.req.back [.surbReply
            x.2.2.o.2.2.2]).size from (Nat.add_comm 1 _).trans (hlast.trans hszw.symm)]
        exact hBw)
    have hL := lastHdr_shift nike geom hvalid (tbKs nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbKs nike
        cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
        hvalid hmactag h16) x) (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
        nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbTg nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
        h16) x) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16) x) (tbGe nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
        (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
        x.2.2.o.2.1)
      (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
          x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
          (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
          (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U) (hlast.trans hszw.symm) hszc.symm hfront hgeK
          hpath hB1w hB1c
      hnw hfillw hfillc hkfc hUs htgw htgc (hgew _)
    rw [hSh]
    exact ⟨hL.1 _ _, hL.2 T hT⟩

omit cipher macS kdfS streamS hvalid hmactag h16 in
/-- The header of the reply's first layer is that layer of the header function, when the
header builds. -/
theorem backHdrBytes_some (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom)
    (ks : ℕ → ByteArray) (tag : ℕ → ByteArray → ByteArray) (ge : ℕ → ByteArray)
    (h : (nikeHdrTrace geom ks tag ge (RSOR.filler nike geom (RSOR.path nike q.back [.surbReply
      r.2.2.2]) r.2.1) (RSOR.path nike q.back [.surbReply r.2.2.2]) (RSOR.path nike q.back
      [.surbReply r.2.2.2]).size).isSome) :
    backHdrBytes nike geom q r ks tag ge
      = layerHdr geom ks tag ge (RSOR.filler nike geom (RSOR.path nike q.back [.surbReply
        r.2.2.2]) r.2.1) (RSOR.path nike q.back [.surbReply r.2.2.2]) 0 := by
  unfold backHdrBytes
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  rw [ht]

/-- The first layer of a request around the reply block's header, with the honest backward
relay answering nothing to the header of the reply's layer `k`, both from the hops' functions. -/
def tbWorld (q : RSOR.Request nike geom) (o : (RSOR.Randomness nike geom)) (hb : 0 <
    q.back.hops.length) (k : ℕ)
    (ks : ℕ → ByteArray) (tag : ℕ → ByteArray → ByteArray) (ge : ℕ → ByteArray) :
    Protocols.RSOR.World 𝒮 where
  onion := backOnionOfHdr nike cipher macS kdfS streamS geom q o hb (backHdrBytes nike geom q o ks
      tag ge)
  patch :=
    { proc := fun (h : Role) (o' : Onion geom) out =>
        if h = .back ∧ o'.1 = backHdrFn nike geom q o ks tag ge k then pure none else pure out }

/-- The bytes under the relay's tag for the whole backward path, in the short forms. -/
theorem tailBackMS_mid {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (V : KEMSphinx.Keystream geom) :
    tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
        streamS geom hvalid hmactag h16) x V
      = hdrMsg geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16
          (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
          (Util.Bytes.ofVector V)) (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16
          (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbGe nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
          hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply
          x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
        (x.2.2.c.back : ℕ) :=
  rfl

/-- The bytes under the relay's tag for the path cut at the relay, in the short forms. -/
theorem tailBackMS_cut {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (V : KEMSphinx.Keystream geom) :
    tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
        streamS geom hvalid hmactag h16) x V
      = hdrMsg geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16
          (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
          (Util.Bytes.ofVector V)) (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16
          (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (tbGe nike cipher macS
          kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
          hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike (x.2.2.c.req.back.take
          (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike
          (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
        (x.2.2.c.back : ℕ) :=
  rfl

/-- The world of the request with the whole backward path, in the short forms. -/
theorem tailBackViewS_mid {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (V : KEMSphinx.Keystream geom) (u : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) :
    tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) x V u
      = tbWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16 x.2.2.c).1 x.2.2.o (Nat.zero_lt_of_lt (midReq nike cipher
          macS kdfS streamS geom hvalid hmactag h16 x.2.2.c).2.isLt) (x.2.2.c.back : ℕ)
        (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
            (Util.Bytes.ofVector V))
        (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ =>
            Util.Bytes.ofVector (macS.mac
          (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag
              h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x V))) (tbGe nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
              streamS geom hvalid hmactag h16) x) :=
  rfl

/-- The world of the request with the path cut at the relay, in the short forms. -/
theorem tailBackViewS_cut {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (V : KEMSphinx.Keystream geom) (u : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) :
    tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) x V u
      = tbWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16 x.2.2.c).1 x.2.2.o (Nat.zero_lt_of_lt (cutReq nike cipher
          macS kdfS streamS geom hvalid hmactag h16 x.2.2.c).2.isLt) (x.2.2.c.back : ℕ)
        (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
            (Util.Bytes.ofVector V))
        (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
            cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ =>
            Util.Bytes.ofVector (macS.mac
          (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag
              h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x V))) (tbGe nike
              cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
              streamS geom hvalid hmactag h16) x) :=
  rfl

set_option maxHeartbeats 4000000 in
/-- **The two requests' worlds from a uniform keystream at the honest backward relay show the
same.** The world of the request with the whole backward path, at the relay's keystream with
its head shifted, has the bytes under the relay's tag and the view of the world of the request
with the path cut at the relay. -/
theorem tailBackView_shift {names : Role → Name} {A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary} (x : PropStrX nike cipher macS kdfS streamS
    geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c)) .back names (RSOR.Randomness nike geom) A)
    (U : KEMSphinx.Keystream geom) (u u' : (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength))) (hg : tailBackGood nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x) :
    tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
        streamS geom hvalid hmactag h16) x (tailBackShift nike cipher macS kdfS streamS geom hvalid
        hmactag h16 x U) = (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16
        (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x U)
      ∧ tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
          macS kdfS streamS geom hvalid hmactag h16) x (tailBackShift nike cipher macS kdfS streamS
          geom hvalid hmactag h16 x U) u
        = tailBackViewS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) x U u' := by
  have hk : (x.2.2.c.back : ℕ) < x.2.2.c.req.back.hops.length := x.2.2.c.back.isLt
  have hlenc : (x.2.2.c.req.back.take (x.2.2.c.back + 1)).hops.length = (x.2.2.c.back : ℕ) + 1 :=
    (List.length_take (l := x.2.2.c.req.back.hops)).trans (Nat.min_eq_left (Nat.succ_le_of_lt hk))
  have hKPw : (x.2.2.c.back : ℕ) < (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.2.2.2]).size := lt_of_lt_of_eq hk (RSOR.path_size nike _ _).symm
  have hKPc : (x.2.2.c.back : ℕ) < (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1))
      [.surbReply x.2.2.o.2.2.2]).size :=
    lt_of_lt_of_eq (Nat.lt_succ_self _) ((RSOR.path_size nike _ _).trans hlenc).symm
  have hZ : (KEMSphinx.zeroBytes macLength).size = macLength := KEMSphinx.zeroBytes_size _
  have hMS : tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x (tailBackShift nike cipher macS kdfS streamS
      geom hvalid hmactag h16 x U) = (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x U) := by
    rw [tailBackMS_mid, tailBackMS_cut]
    exact (hdrMsg_update_tag geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back
        : ℕ) (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid hmactag
        h16 x U))) (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16) x) (tbGe nike cipher macS kdfS streamS geom
        hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
        (RSOR.filler nike geom (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2])
        x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) (x.2.2.c.back :
        ℕ) hKPw
        (fun _ => KEMSphinx.zeroBytes macLength)).symm.trans
      ((tb_hdr_shift nike cipher macS kdfS streamS geom hvalid hmactag h16 x U hg _ hZ).1.trans
          (hdrMsg_update_tag geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
          (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U)) (tbTg nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
          (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike
          (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1)
        (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
            (x.2.2.c.back : ℕ) hKPc (fun _ => KEMSphinx.zeroBytes macLength)))
  refine ⟨hMS, ?_⟩
  have hTAG : (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) x U))).size = macLength := (Util.Bytes.size_ofVector _).trans hmactag
  obtain ⟨-, hL⟩ := tb_hdr_shift nike cipher macS kdfS streamS geom hvalid hmactag h16 x U hg _ hTAG
  have hTrw : (nikeHdrTrace geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
      ℕ) (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid hmactag h16
      x U))) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ =>
      (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) x U)))) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike
      x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1) (RSOR.path nike x.2.2.c.req.back
      [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike x.2.2.c.req.back [.surbReply
      x.2.2.o.2.2.2]).size).isSome :=
    (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ (RSOR.path nike x.2.2.c.req.back [.surbReply
        x.2.2.o.2.2.2]) (RSOR.path nike x.2.2.c.req.back [.surbReply x.2.2.o.2.2.2]).size).trans
        hg.1
  have hTrc : (nikeHdrTrace geom (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
      ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back :
      ℕ) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) x U)))) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16) x) (RSOR.filler nike geom (RSOR.path nike
      (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2]) x.2.2.o.2.1)
      (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply x.2.2.o.2.2.2])
      (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back + 1)) [.surbReply
      x.2.2.o.2.2.2]).size).isSome :=
    (nikeHdrTrace_isSome geom _ _ _ _ _ _ _ _ (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back
        + 1)) [.surbReply x.2.2.o.2.2.2]) (RSOR.path nike (x.2.2.c.req.back.take (x.2.2.c.back +
        1)) [.surbReply x.2.2.o.2.2.2]).size).trans hg.2
  have hbm : 0 < (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16
      x.2.2.c).1.back.hops.length := Nat.zero_lt_of_lt (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16 x.2.2.c).2.isLt
  have hbc : 0 < (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16
      x.2.2.c).1.back.hops.length := Nat.zero_lt_of_lt (cutReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16 x.2.2.c).2.isLt
  have hb0 : backHdrBytes nike geom (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16
      x.2.2.c).1 x.2.2.o (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
      (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      U))) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ =>
      (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) x U)))) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x)
      = backHdrBytes nike geom (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16
          x.2.2.c).1 x.2.2.o (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
          (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
          h16) x) (x.2.2.c.back : ℕ) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector
          x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
          cipher macS kdfS streamS geom hvalid hmactag h16) x U)))) (tbGe nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
          h16) x) :=
    (backHdrBytes_some nike geom (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16
        x.2.2.c).1 x.2.2.o _ _ _ hTrw).trans
      ((hL 0 (Nat.zero_le _)).trans (backHdrBytes_some nike geom (cutReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16 x.2.2.c).1 x.2.2.o _ _ _ hTrc).symm)
  have hbk : backHdrFn nike geom (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16
      x.2.2.c).1 x.2.2.o (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
      (Util.Bytes.ofVector (tailBackShift nike cipher macS kdfS streamS geom hvalid hmactag h16 x
      U))) (Function.update (tbTg nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq
      nike cipher macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ) fun _ =>
      (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector x.1) (tailBackMS nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16) x U)))) (tbGe nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) x) (x.2.2.c.back : ℕ)
      = backHdrFn nike geom (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16
          x.2.2.c).1 x.2.2.o (Function.update (tbKs nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) x)
          (x.2.2.c.back : ℕ) (Util.Bytes.ofVector U)) (Function.update (tbTg nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
          h16) x) (x.2.2.c.back : ℕ) fun _ => (Util.Bytes.ofVector (macS.mac (Util.Bytes.ofVector
          x.1) (tailBackMS nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
          cipher macS kdfS streamS geom hvalid hmactag h16) x U)))) (tbGe nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag
          h16) x) (x.2.2.c.back : ℕ) :=
    (backHdrFn_some nike geom (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16
        x.2.2.c).1 x.2.2.o _ _ _ (x.2.2.c.back : ℕ) hTrw).trans
      ((congrArg (Util.Bytes.toVecN geom.headerLength) (hL (x.2.2.c.back : ℕ) (le_refl _))).trans
        (backHdrFn_some nike geom (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16
            x.2.2.c).1 x.2.2.o _ _ _ (x.2.2.c.back : ℕ) hTrc).symm)
  have hemp : ∀ {α : Type} (l : List α), 0 < l.length → l.isEmpty = false := fun l h => by
    cases l with
    | nil => exact absurd h (Nat.lt_irrefl 0)
    | cons _ _ => rfl
  have hbd : ∀ hdr : ByteArray, bodyH nike geom (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16 x.2.2.c).1 x.2.2.o hbm hdr
      = bodyH nike geom (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16 x.2.2.c).1
          x.2.2.o hbc hdr := fun hdr => by
    have h0 : ((cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16
        x.2.2.c).1.back.hops[0]'hbc) = ((midReq nike cipher macS kdfS streamS geom hvalid hmactag
        h16 x.2.2.c).1.back.hops[0]'hbm) := List.getElem_take
    unfold bodyH
    rw [hemp _ hbm, hemp _ hbc, h0]
    rfl
  have hon : ∀ hdr : ByteArray, backOnionOfHdr nike cipher macS kdfS streamS geom (midReq nike
      cipher macS kdfS streamS geom hvalid hmactag h16 x.2.2.c).1 x.2.2.o hbm hdr
      = backOnionOfHdr nike cipher macS kdfS streamS geom (cutReq nike cipher macS kdfS streamS
          geom hvalid hmactag h16 x.2.2.c).1 x.2.2.o hbc hdr := fun hdr =>
    congrArg (fun b : ByteArray =>
      (match RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (x.2.2.c.req.fwd.drop
          x.2.2.c.pos)
          [.recipient x.2.2.c.req.receiver]) x.2.2.o.1 b 0 with
        | .ok pkt => split geom pkt
        | .error _ => (default : Onion geom))) (hbd hdr)
  rw [tailBackViewS_mid, tailBackViewS_cut, hMS]
  unfold tbWorld
  exact congrArg₂ (fun (on : Onion geom) (ls : Vector UInt8 geom.headerLength) =>
    ({ onion := on
       patch := { proc := fun (h : Role) (o' : Onion geom) out =>
         if h = .back ∧ o'.1 = ls then pure none else pure out } } :
      Protocols.RSOR.World 𝒮))
    ((congrArg (backOnionOfHdr nike cipher macS kdfS streamS geom (midReq nike cipher macS kdfS
        streamS geom hvalid hmactag h16 x.2.2.c).1 x.2.2.o hbm) hb0).trans (hon _)) hbk

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
