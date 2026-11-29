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

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
