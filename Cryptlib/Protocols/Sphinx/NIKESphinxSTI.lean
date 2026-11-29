/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.Sphinx.NIKESphinxSLUSender
import Cryptlib.Protocols.Sphinx.KEMSphinxSTI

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

/-! # STI↔ for NIKE Sphinx

World 0 shows the layer of the adversary's onion at forward position `pos`; world 1 shows the
first layer of an onion with the same message over the rest of the forward path and the
backward path up to its honest relay. As for KEM Sphinx, the two are compared through a world
in the middle: the first layer over the rest of the forward path, around the payload of the
adversary's onion. -/

section Final

variable (nike : NIKE) (cipher : WideBlockCipher) (macS : MAC) (kdfS : KDF)
  (streamS : StreamCipher) (geom : Geometry) (hvalid : geom.ValidForNIKE nike)
  (hmactag : macS.tagSize = macLength)
  (h16 : 16 ≤ geom.payloadTagLength + geom.forwardPayloadLength)

local notation "𝒮" => sphinx nike cipher macS kdfS streamS geom hvalid hmactag h16

/-- The first layer of an onion over the rest of the forward path, with the forward draw `d`,
around the payload of the adversary's onion. The honest backward relay answers nothing to the
reply's layer, as in world 0. -/
def tailMidWorld {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
    (r : RSOR.Randomness nike geom) (d : RSOR.Draw nike geom) : Protocols.RSOR.World 𝒮 where
  onion :=
    (match RSOR.layer nike cipher macS kdfS streamS geom
        (RSOR.path nike (c.req.fwd.drop c.pos) [.recipient c.req.receiver]) d
        (RSOR.body nike macS kdfS streamS geom c.req r) 0 with
    | .ok pkt => split geom pkt
    | .error _ => (default : Onion geom))
  patch := (Protocols.RSOR.tailWorld (S := 𝒮) c.req r c.pos c.back).patch

/-- **The world in the middle of STI↔**: `tailMidWorld` with its draws. The payload still
carries the SURB over the whole backward path. -/
def tailMid {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) :
    ProbComp (Protocols.RSOR.World 𝒮) := do
  let r ← $ᵗ (RSOR.Randomness nike geom)
  let d ← $ᵗ (RSOR.Draw nike geom)
  return tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c r d

/-- **STI↔ for NIKE Sphinx through the world in the middle.** The advantage is at most the
advantage in telling the middle world from world 1 (the honest relay on the backward path) and
the advantage in telling world 0 from the middle world (the relay before the shown layer). -/
theorem tailIndistinguishable_le_mid (names : Role → Name) (A :
    (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).Adversary) :
    ((Protocols.RSOR.tailIndistinguishable (S := 𝒮)).advantage names A).toReal
      ≤ ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
          hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c true)).advantage names
          (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom
              hvalid hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S :=
              𝒮)).world c true) (Protocols.RSOR.tailPair.ofTail A))).toReal
        + ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S :=
            𝒮)).world c false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
            hmactag h16 c)).advantage names
          (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S :=
              𝒮)).world c false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom
              hvalid hmactag h16 c) (Protocols.RSOR.tailPair.ofTail A))).toReal := by
  exact Protocols.RSOR.tailPair_advantage_le (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c
      false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailMid
      nike cipher macS kdfS streamS geom hvalid hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S :=
      𝒮)).world c true) names
    (Protocols.RSOR.tailPair.ofTail A)

/-! ## The second half: the honest relay on the backward path -/

/-- The request of the middle world: the adversary's, over the rest of the forward path. -/
def midReq {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) :
    (q : RSOR.Request nike geom) × Fin q.back.hops.length :=
  ⟨{ c.req with fwd := c.req.fwd.drop c.pos, fwd_ne := c.req.fwd.drop_ne c.pos.isLt }, c.back⟩

/-- The request of world 1: over the rest of the forward path, and the backward path up to
its honest relay. -/
def cutReq {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) :
    (q : RSOR.Request nike geom) × Fin q.back.hops.length :=
  ⟨{ c.req with fwd := c.req.fwd.drop c.pos, back := c.req.back.take (c.back + 1),
                fwd_ne := c.req.fwd.drop_ne c.pos.isLt },
    ⟨c.back, lt_of_lt_of_eq (lt_min (Nat.lt_succ_self _) c.back.isLt)
      List.length_take.symm⟩⟩

/-- The first layer of a request's onion, with the honest backward relay answering nothing to
the reply's layer at its position. -/
def backWorldOf (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) (r : RSOR.Randomness nike geom) :
    Protocols.RSOR.World 𝒮 :=
  Protocols.RSOR.tailWorld (S := 𝒮) (Q c).1 r (Q c).1.first (Q c).2

/-- That world with its draw. -/
def backWorld (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) : ProbComp (Protocols.RSOR.World 𝒮) := do
  let r ← $ᵗ (RSOR.Randomness nike geom)
  return backWorldOf nike cipher macS kdfS streamS geom hvalid hmactag h16 Q c r

/-- World 1 of STI↔ is that world for the cut request. -/
theorem tailWorld_true {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) :
    (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c true
      = backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
          kdfS streamS geom hvalid hmactag h16) c := by
  unfold Protocols.RSOR.tailIndistinguishable backWorld backWorldOf
  simp only [ite_true]
  rfl

set_option maxHeartbeats 2000000 in
/-- The world in the middle is that world for the request over the rest of the forward path,
after renaming the forward draw. -/
theorem tailMid_evalDistEq {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) :
    tailMid nike cipher macS kdfS streamS geom hvalid hmactag h16 c =ᵈ backWorld nike cipher macS
        kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c := by
  have hid : Function.Bijective (Function.uncurry fun (a : RSOR.Draw nike geom)
      (b : RSOR.Draw nike geom × Vector UInt8 64 × Vector UInt8 16) =>
      ((a, b) : RSOR.Randomness nike geom)) := Function.bijective_id
  have hpt : ∀ (a d : RSOR.Draw nike geom)
      (b : RSOR.Draw nike geom × Vector UInt8 64 × Vector UInt8 16),
      tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c (a, b) d = backWorldOf
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) c (d, b) :=
    fun _ _ _ => rfl
  unfold tailMid backWorld
  refine EvalDistEq.trans (KEMSphinx.evalDistEq_pair_of_bijective hid fun r =>
    $ᵗ (RSOR.Draw nike geom) >>= fun d =>
      (pure (tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c r d) : ProbComp
          _)).symm ?_
  simp only [hpt]
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_const _ _) ?_
  refine EvalDistEq.trans (OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  exact KEMSphinx.evalDistEq_pair_of_bijective hid fun r =>
    (pure (backWorldOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
        macS kdfS streamS geom hvalid hmactag h16) c r) : ProbComp _)

/-- **The second half of STI↔ is the game of the two requests' worlds**: the middle world is
the world of the request with the whole backward path, world 1 that of the request with the
backward path cut at its honest relay. -/
theorem tailSecond_advantage_eq (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
        hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c true)).Adversary) :
    ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
        hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c true)).advantage names A).toReal
      = ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)).advantage names
        (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c) A)).toReal := by
  have h := Protocols.RSOR.tailPair_play_congr (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
      hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
      (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c true) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c)
    (fun c => tailMid_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 c)
    (fun c => Eq.mpr (congrArg (· =ᵈ _) (tailWorld_true nike cipher macS kdfS streamS geom hvalid
        hmactag h16 c)) EvalDistEq.rfl) names A
  exact (Protocols.RSOR.Property.advantage_toReal
      (P := Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
          hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
          hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c true)) names A).trans
    ((congrArg₂ (fun a b : ENNReal => |a.toReal - b.toReal|)
      ((h true).prEvent_eq (fun b => b = true)) ((h false).prEvent_eq (fun b => b = true))).trans
    (Protocols.RSOR.Property.advantage_toReal (P := Protocols.RSOR.tailPair (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
        => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
        kdfS streamS geom hvalid hmactag h16) c)) names
      (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c) A)).symm)

/-! ### The key game at the honest backward relay -/

/-- The path whose keys the key game replaces for the second half, and the honest backward
relay's place on it: the request's backward path, and the relay's position. -/
def tailBackPlace (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        pk) : Array PathHop × ℕ :=
  (RSOR.path nike (Q ch.c).1.back [], (Q ch.c).2)

/-- **The world of a request around the honest backward relay's keys.** They enter through
the header of the reply's first layer, which the payload carries, and through the header that
the relay answers nothing to. -/
def tailBackView (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        pk) (o : (RSOR.Randomness nike geom)) (a : ByteArray) (ks : List HopKeys) :
    Protocols.RSOR.World 𝒮 where
  onion := backOnionOfKeys nike cipher macS kdfS streamS geom (Q ch.c).1 o (Nat.zero_lt_of_lt (Q
      ch.c).2.isLt) a ks
  patch :=
    { proc := fun (h : Role) (o' : Onion geom) out =>
        if h = .back ∧ o'.1 = (backLayerOfKeys nike cipher macS streamS geom (Q ch.c).2 (Q ch.c).1
            o a
            ks).1
        then pure none
        else pure out }

set_option maxHeartbeats 2000000 in
/-- **On the sender's own keys, the view is the world**, from the randomness with the secret
of the backward path replaced, when the reply's packet builds. -/
theorem tailBackView_real (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon
    → (q : RSOR.Request nike geom) × Fin q.back.hops.length)) (names : Role → Name) {pk : RSOR.Key
    nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        pk) (o : (RSOR.Randomness nike geom)) (d : Vector UInt8 nike.privateKeySize)
    (x0 : ByteArray)
    (hx0 : RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (Q ch.c).1.back
        [.surbReply o.2.2.2]) (relayKey ((Q ch.c).2 + 1) o d).2.1 (⟨Array.replicate
        geom.forwardPayloadLength 0⟩ : ByteArray) 0 = .ok x0) :
    tailBackView nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names ch o
        (groupElem nike ((nike.decodePrivateKey d).getD default) (RSOR.hopKeys nike kdfS
            ((nike.decodePrivateKey d).getD default) (RSOR.path nike (Q ch.c).1.back [.surbReply
            o.2.2.2]) (RSOR.path nike (Q ch.c).1.back [.surbReply o.2.2.2]).size).toArray 0)
        (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey d).getD default) (RSOR.path nike (Q
            ch.c).1.back [.surbReply o.2.2.2]) (RSOR.path nike (Q ch.c).1.back [.surbReply
            o.2.2.2]).size)
      = backWorldOf nike cipher macS kdfS streamS geom hvalid hmactag h16 Q ch.c (relayKey ((Q
          ch.c).2 + 1) o d) := by
  have hfst : ∀ e : Except String ByteArray,
      (match e with
        | .ok pkt => split geom pkt
        | .error _ => (default : Onion geom)).1
      = match e with
        | .ok pkt => (split geom pkt).1
        | .error _ => (default : Onion geom).1 := fun e => by
    cases e <;> rfl
  have honion := backOnionOfKeys_real nike cipher macS kdfS streamS geom hvalid hmactag (Q ch.c).1
      o d (Q ch.c).2
    (Nat.zero_lt_of_lt (Q ch.c).2.isLt) x0 hx0
  have hhdr : (backLayerOfKeys nike cipher macS streamS geom (Q ch.c).2 (Q ch.c).1 o
        (groupElem nike ((nike.decodePrivateKey d).getD default) (RSOR.hopKeys nike kdfS
            ((nike.decodePrivateKey d).getD default) (RSOR.path nike (Q ch.c).1.back [.surbReply
            o.2.2.2]) (RSOR.path nike (Q ch.c).1.back [.surbReply o.2.2.2]).size).toArray 0)
        (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey d).getD default) (RSOR.path nike (Q
            ch.c).1.back [.surbReply o.2.2.2]) (RSOR.path nike (Q ch.c).1.back [.surbReply
            o.2.2.2]).size)).1
      = (RSOR.formBack nike cipher macS kdfS streamS geom (Q ch.c).1 (relayKey ((Q ch.c).2 + 1) o
          d) (Q ch.c).1.msg (Q ch.c).2).1 := by
    rw [backLayerOfKeys_real nike cipher macS kdfS streamS geom (Q ch.c).2 (Q ch.c).1 o d (Q
        ch.c).2 x0
      (by rw [RSOR.path_size]; exact le_of_lt (Q ch.c).2.isLt) hx0]
    refine (hfst _).trans ?_
    exact (formBack_hdr nike cipher macS kdfS streamS geom hvalid hmactag h16 (Q ch.c).1 (relayKey
        ((Q ch.c).2 + 1) o d) (Q ch.c).1.msg (Q ch.c).2 x0 hx0).symm
  unfold tailBackView backWorldOf Protocols.RSOR.tailWorld
  rw [honion, hhdr]
  rfl

/-- The draws of the second half that the exact step does not cover: the reply's packet
cannot be built. -/
def tailBackBad (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) {names : Role → Name} {A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
        (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
        nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back names
        (RSOR.Randomness nike geom) A) : Prop :=
  ¬ ∃ x0, RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (Q D.c).1.back [.surbReply
      D.o.2.2.2]) (relayKey ((Q D.c).2 + 1) D.o D.d).2.1 (⟨Array.replicate
      geom.forwardPayloadLength 0⟩ : ByteArray) 0 = .ok x0

set_option maxHeartbeats 1000000 in
/-- **A world of the second half as its draws**, with the secret of the backward path drawn
apart, and then the adversary's guess against the honest relays. The key pair drawn first is
the honest backward relay's. -/
theorem tailBack_play_evalDistEq (Q : ({hon : Protocols.RSOR.Honest 𝒮} →
    Protocols.RSOR.TailChallenge hon → (q : RSOR.Request nike geom) × Fin q.back.hops.length)) (b :
    Bool)
    (hw : ∀ {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon),
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)).world c b = backWorld nike cipher macS kdfS streamS geom hvalid hmactag
        h16 Q c)
    (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)).Adversary) :
    Protocols.RSOR.Property.play names A b
      =ᵈ propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
          (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld
          nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)) .back
          names _ ($ᵗ (RSOR.Randomness nike geom)) A >>= fun D =>
        (simulateQ (Protocols.RSOR.honest (honAt nike cipher macS kdfS streamS geom hvalid hmactag
            h16 .back names D.k.1 D.keys)
            (fun h => if h = .back then D.k.2 else (D.keys h).2)
            (backWorldOf nike cipher macS kdfS streamS geom hvalid hmactag h16 Q D.c (relayKey ((Q
                D.c).2 + 1) D.o D.d)).patch)
          (A.guess D.st (backWorldOf nike cipher macS kdfS streamS geom hvalid hmactag h16 Q D.c
              (relayKey ((Q D.c).2 + 1) D.o D.d)).onion)).run'
            D.log := by
  refine (play_evalDistEq_honAt nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c)) .back names A b).trans ?_
  unfold Protocols.RSOR.Property.playFrom propDrawOf
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun k₁ =>
    EvalDistEq.bind_right _ fun k₂ => EvalDistEq.bind_right _ fun out => ?_
  have hcong : ∀ (m m' : ProbComp (Protocols.RSOR.World 𝒮))
      (F : Protocols.RSOR.World 𝒮 → ProbComp Bool), m = m' → m >>= F =ᵈ m' >>= F :=
    fun _ _ _ h => h ▸ EvalDistEq.rfl
  refine (hcong _ _ _ (hw out.1.1)).trans ?_
  unfold backWorld
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.symm ?_
  exact evalDistEq_relayKey nike geom ((Q out.1.1).2 + 1) fun r =>
    (simulateQ (Protocols.RSOR.honest (honAt nike cipher macS kdfS streamS geom hvalid hmactag h16
        .back names k.1 (keysOf nike .back k₁ k₂)) (fun h => if h = .back then k.2 else ((keysOf
        nike .back k₁ k₂) h).2) (backWorldOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        Q out.1.1 r).patch)
      (A.guess out.1.2 (backWorldOf nike cipher macS kdfS streamS geom hvalid hmactag h16 Q out.1.1
          r).onion)).run' out.2

set_option maxHeartbeats 4000000 in
/-- **A world of the second half is the key game's real world, off the bad draws.** -/
theorem tailBack_sub_keyGame_le (Q : ({hon : Protocols.RSOR.Honest 𝒮} →
    Protocols.RSOR.TailChallenge hon → (q : RSOR.Request nike geom) × Fin q.back.hops.length)) (b :
    Bool)
    (hw : ∀ {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon),
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)).world c b = backWorld nike cipher macS kdfS streamS geom hvalid hmactag
        h16 Q c)
    (hrel : ∀ {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon), (Q
        c).1.back.hops[(Q c).2] = hon .back)
    (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)).Adversary) :
    |(Pr{let x ← Protocols.RSOR.Property.play names A b}[x = true]).toReal
      - (Pr{let x ← (keyGame cipher macS kdfS streamS geom (propAdvOf nike cipher macS kdfS streamS
          geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c
          : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
          hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun
          {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
          cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS
          geom hvalid hmactag h16) c)) .back names
          (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) _ ($ᵗ
              (RSOR.Randomness nike geom)) (tailBackView nike cipher macS kdfS streamS geom hvalid
              hmactag h16 Q names) A)
          true)}[x = true]).toReal|
    ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) A)}[tailBackBad nike cipher
        macS kdfS streamS geom hvalid hmactag h16 Q
        D]).toReal := by
  have e1 := (tailBack_play_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 Q b hw
      names A).prEvent_eq (fun x => x = true)
  have e2 := (keyGame_true_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 _ .back
      names (tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) _
    ($ᵗ (RSOR.Randomness nike geom)) (tailBackView nike cipher macS kdfS streamS geom hvalid
        hmactag h16 Q names) A).prEvent_eq (fun x => x = true)
  refine le_of_eq_of_le (congrArg₂ (fun a b : ENNReal => |a.toReal - b.toReal|) e1 e2) ?_
  refine KEMSphinx.prEvent_bind_toReal_sub_le_of_bad _ _ _ (tailBackBad nike cipher macS kdfS
      streamS geom hvalid hmactag h16 Q) (fun D hD => ?_)
    (fun x => x = true)
  obtain ⟨x0, hx0⟩ := Classical.not_not.mp hD
  have hlast : ((Q D.c).2 : ℕ) < (Q D.c).1.back.hops.length := (Q D.c).2.isLt
  have hkey : ((Q D.c).1.back.hops[((Q D.c).2 : ℕ)]'hlast).key = D.k.1 := by
    have h1 : (Q D.c).1.back.hops[((Q D.c).2 : ℕ)]'hlast = honAt nike cipher macS kdfS streamS geom
        hvalid hmactag h16 .back names D.k.1 D.keys .back :=
      hrel D.c
    rw [h1]
    rfl
  have hsz := RSOR.path_size nike (Q D.c).1.back ([] : List RoutingCommand)
  have hmod := modify_publicKey_self (RSOR.path nike (Q D.c).1.back []) (Q D.c).2
    (Util.Bytes.ofVector (nike.encodePublicKey D.k.1.1))
    (lt_of_lt_of_eq hlast hsz.symm) (by
      rw [RSOR.path_getElem! nike _ _ _ hlast]
      exact congrArg (fun key : RSOR.Key nike =>
        Util.Bytes.ofVector (nike.encodePublicKey key.1)) hkey)
  have hK : RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike (Q
      D.c).1.back []) (RSOR.path nike (Q D.c).1.back []).size
      = RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike (Q
          D.c).1.back [.surbReply D.o.2.2.2]) (RSOR.path nike (Q D.c).1.back [.surbReply
          D.o.2.2.2]).size :=
    (congrArg (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike (Q
        D.c).1.back [])) hsz).trans
      ((hopKeys_congr_pub nike kdfS _ _ _ _ fun i hi =>
        (congrArg PathHop.publicKey (RSOR.path_getElem! nike (Q D.c).1.back [] i hi)).trans
          (congrArg PathHop.publicKey (RSOR.path_getElem! nike (Q D.c).1.back
            [.surbReply D.o.2.2.2] i hi)).symm).trans
        (congrArg (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path
            nike (Q D.c).1.back [.surbReply D.o.2.2.2])) (RSOR.path_size nike (Q D.c).1.back
          [.surbReply D.o.2.2.2]).symm))
  have hpl : tailBackPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names (⟨D.keys,
      D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names D.k.1) = ((RSOR.path nike (Q
      D.c).1.back []), ((Q D.c).2 : ℕ)) := rfl
  unfold propRealOf
  simp only [hpl]
  rw [hmod, hK]
  refine Eq.trans ?_ (ite_eq_left (lt_of_lt_of_eq hlast hsz.symm)).symm
  rw [tailBackView_real nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names (⟨D.keys,
      D.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair
      (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names D.k.1) D.o D.d x0 hx0]

/-- The adversary on the key game for a world of the second half. -/
abbrev tailBackAdv (Q : ({hon : Protocols.RSOR.Honest 𝒮} → Protocols.RSOR.TailChallenge hon → (q :
    RSOR.Request nike geom) × Fin q.back.hops.length)) (names : Role → Name) (A :
    (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
    hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher
    macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
    Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
    hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)).Adversary) :
    KeyAdversary nike :=
  propAdvOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.tailPair (fun
      {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge
      hon) => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16) c)) .back names (tailBackPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 Q names) _ ($ᵗ (RSOR.Randomness nike geom))
    (tailBackView nike cipher macS kdfS streamS geom hvalid hmactag h16 Q names) A

/-- **The second half of STI↔ with the honest backward relay's keys replaced.** The advantage
is at most the chance that the reply's packet does not build for either request, the advantage
of each world's adversary in the key game, and the distance between the two key games with the
relay's keys replaced. -/
theorem tailBack_le_keyGame (names : Role → Name) (A : (Protocols.RSOR.tailPair (fun {hon :
    Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
    kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag
    h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
    backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS
    streamS geom hvalid hmactag h16) c)).Adversary) :
    ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
        Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
        macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
        hmactag h16) c)).advantage names A).toReal
      ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
          hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike geom)) A)}[tailBackBad
          nike cipher macS kdfS streamS geom hvalid hmactag h16
          (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16) D]).toReal
        + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS kdfS streamS geom
            hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) c)
            (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
            backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher
            macS kdfS streamS geom hvalid hmactag h16) c)) .back names _ ($ᵗ (RSOR.Randomness nike
            geom)) A)}[tailBackBad nike cipher macS kdfS streamS geom hvalid hmactag h16
          (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16) D]).toReal
        + keyAdvantage cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
            names A)
        + keyAdvantage cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
            names A)
        + |(Pr{let x ← (keyGame cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS
            streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid
            hmactag h16) names A) false)}[x = true]).toReal
          - (Pr{let x ← (keyGame cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS
              streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
              hmactag h16) names A) false)}[x = true]).toReal| := by
  refine (Protocols.RSOR.Property.advantage_toReal (P := (Protocols.RSOR.tailPair (fun {hon :
      Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => backWorld nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid
      hmactag h16) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
      => backWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS
      kdfS streamS geom hvalid hmactag h16) c))) names A).le.trans ?_
  refine (abs_sub_le_five _ _ (Pr{let x ← (keyGame cipher macS kdfS streamS geom (tailBackAdv nike
      cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom
      hvalid hmactag h16) names A) true)}[x = true]).toReal
    (Pr{let x ← (keyGame cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
        names A) true)}[x = true]).toReal
    (Pr{let x ← (keyGame cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (cutReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
        names A) false)}[x = true]).toReal
    (Pr{let x ← (keyGame cipher macS kdfS streamS geom (tailBackAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 (midReq nike cipher macS kdfS streamS geom hvalid hmactag h16)
        names A) false)}[x = true]).toReal).trans ?_
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (tailBack_sub_keyGame_le nike cipher macS kdfS streamS geom hvalid hmactag h16 (cutReq nike
        cipher macS kdfS streamS geom hvalid hmactag h16) true (fun _ => rfl)
      (fun c => (List.getElem_take (xs := c.req.back.hops)).trans c.backRelay) names A)
    (tailBack_sub_keyGame_le nike cipher macS kdfS streamS geom hvalid hmactag h16 (midReq nike
        cipher macS kdfS streamS geom hvalid hmactag h16) false (fun _ => rfl) (fun c =>
        c.backRelay)
      names A))
    (le_of_eq rfl)) (le_of_eq rfl)) le_rfl

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
