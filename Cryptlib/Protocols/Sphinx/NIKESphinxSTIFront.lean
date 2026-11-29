/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.Sphinx.NIKESphinxSTIBack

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

/-! # STI↔ for NIKE Sphinx: the relay before the shown layer

The first half of STI↔: world 0, which shows the layer of the adversary's onion at forward
position `pos`, against the world in the middle, which shows the first layer of an onion over
the rest of the forward path. The relay before the shown layer may have either honest role, so
the two are compared through a hybrid, one role at a time. -/

section Final

variable (nike : NIKE) (cipher : WideBlockCipher) (macS : MAC) (kdfS : KDF)
  (streamS : StreamCipher) (geom : Geometry) (hvalid : geom.ValidForNIKE nike)
  (hmactag : macS.tagSize = macLength)
  (h16 : 16 ≤ geom.payloadTagLength + geom.forwardPayloadLength)

local notation "𝒮" => sphinx nike cipher macS kdfS streamS geom hvalid hmactag h16

/-- The hop before the shown layer needs no further step: there is none, or it is the honest
relay with a role in `done`. -/
def tailDone {hon : Protocols.RSOR.Honest 𝒮} (done : Role → Bool)
    (c : Protocols.RSOR.TailChallenge hon) : Prop :=
  c.pos.val = 0
    ∨ ∃ ρ, done ρ = true ∧ ∃ k, k + 1 = c.pos.val ∧ c.req.fwd.hops[k]? = some (hon ρ)

open Classical in
/-- **A world between world 0 and the world in the middle**, from its draws: the middle world
when the hop before the shown layer needs no further step, and world 0 otherwise. -/
noncomputable def tailHybWorld (done : Role → Bool) {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) (r : RSOR.Randomness nike geom) (d : RSOR.Draw nike
        geom) :
    Protocols.RSOR.World 𝒮 :=
  if tailDone nike cipher macS kdfS streamS geom hvalid hmactag h16 done c then tailMidWorld nike
      cipher macS kdfS streamS geom hvalid hmactag h16 c r d
  else Protocols.RSOR.tailWorld (S := 𝒮) c.req r c.pos c.back

/-- That world with its draws. -/
noncomputable def tailHyb (done : Role → Bool) {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) : ProbComp (Protocols.RSOR.World 𝒮) := do
  let r ← $ᵗ (RSOR.Randomness nike geom)
  let d ← $ᵗ (RSOR.Draw nike geom)
  return tailHybWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 done c r d

/-- With both roles the relay before the shown layer can have handled, the hybrid is the world
in the middle. -/
theorem tailHyb_all {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) :
    tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun ρ => ρ == .relay || ρ ==
        .back) c = tailMid nike cipher macS kdfS streamS geom hvalid hmactag h16 c := by
  have hd : tailDone nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun ρ => ρ == .relay ||
      ρ == .back) c := by
    by_cases hp : c.pos.val = 0
    · exact Or.inl hp
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp
      rcases c.relay k hk.symm with h | h
      · exact Or.inr ⟨.relay, rfl, k, hk.symm, h⟩
      · exact Or.inr ⟨.back, rfl, k, hk.symm, h⟩
  unfold tailHyb tailHybWorld tailMid
  simp only [hd, ite_true]

/-- The middle world reads the challenger's randomness through its backward part only. -/
theorem tailMidWorld_congr {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) (r r' : RSOR.Randomness nike geom) (d : RSOR.Draw nike
        geom)
    (h : r.2 = r'.2) :
    tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c r d = tailMidWorld nike
        cipher macS kdfS streamS geom hvalid hmactag h16 c r' d := by
  obtain ⟨a, b⟩ := r
  obtain ⟨a', b'⟩ := r'
  obtain rfl : b = b' := h
  rfl

/-- When the shown layer is the first, world 0 is the middle world with the challenger's own
forward draw. -/
theorem tailWorld_zero {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon)
    (r : RSOR.Randomness nike geom) (hp : c.pos.val = 0) :
    Protocols.RSOR.tailWorld (S := 𝒮) c.req r c.pos c.back
      = tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c r r.1 := by
  unfold Protocols.RSOR.tailWorld tailMidWorld
  congr 1
  show RSOR.form nike cipher macS kdfS streamS geom c.req r c.pos = _
  unfold RSOR.form
  rw [hp]
  rfl

set_option maxHeartbeats 2000000 in
/-- **World 0 is the hybrid with no role handled.** When the shown layer is the first there is
no relay before it, and world 0 is the middle world after renaming the forward draw. -/
theorem tailWorld_evalDistEq_tailHyb {hon : Protocols.RSOR.Honest 𝒮}
    (c : Protocols.RSOR.TailChallenge hon) :
    (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c false
      =ᵈ tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun _ => false) c := by
  have hw : (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c false
      = ($ᵗ (RSOR.Randomness nike geom) >>= fun r =>
        pure (Protocols.RSOR.tailWorld (S := 𝒮) c.req r c.pos c.back)) := by
    simp [Protocols.RSOR.tailIndistinguishable]
    rfl
  rw [hw]
  unfold tailHyb tailHybWorld
  by_cases hp : c.pos.val = 0
  · have hd : tailDone nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun _ => false) c :=
      Or.inl hp
    simp only [hd, ite_true]
    have e : ∀ (r : RSOR.Randomness nike geom) (d : RSOR.Draw nike geom),
        tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c r d = tailMidWorld nike
            cipher macS kdfS streamS geom hvalid hmactag h16 c (default, r.2) d :=
      fun r d => tailMidWorld_congr nike cipher macS kdfS streamS geom hvalid hmactag h16 c r _ d
          rfl
    simp only [tailWorld_zero nike cipher macS kdfS streamS geom hvalid hmactag h16 c _ hp]
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r => by rw [e r r.1]) ?_
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_right _ fun r =>
      EvalDistEq.bind_right _ fun d => by rw [e r d]).symm
    refine EvalDistEq.trans (KEMSphinx.evalDistEq_pair_of_bijective
      (g := fun (x : RSOR.Draw nike geom) (y : RSOR.Draw nike geom × Vector UInt8 64 × Vector UInt8
          16) =>
        (x, y)) Function.bijective_id
      (fun r : RSOR.Randomness nike geom =>
        (pure (tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c (default, r.2)
            r.1) :
          ProbComp (Protocols.RSOR.World 𝒮)))).symm ?_
    refine EvalDistEq.trans ?_ (KEMSphinx.evalDistEq_snd (α := RSOR.Draw nike geom)
      (fun b : RSOR.Draw nike geom × Vector UInt8 64 × Vector UInt8 16 =>
        $ᵗ (RSOR.Draw nike geom) >>= fun d =>
          (pure (tailMidWorld nike cipher macS kdfS streamS geom hvalid hmactag h16 c (default, b)
              d) :
            ProbComp (Protocols.RSOR.World 𝒮)))).symm
    exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
  · have hd : ¬ tailDone nike cipher macS kdfS streamS geom hvalid hmactag h16 (fun _ => false) c :=
      fun h => by
      rcases h with h | ⟨ρ, h, -⟩
      · exact hp h
      · cases h
    simp only [hd, ite_false]
    exact (EvalDistEq.bind_right _ fun r =>
      OracleComp.EvalDistEq.bind_const ($ᵗ (RSOR.Draw nike geom)) _).symm

/-- **The first half of STI↔ through the hybrid.** The advantage in telling world 0 from the
world in the middle is at most the advantage in telling the hybrid with the role `.relay`
handled from the hybrid with both roles handled, and the advantage in telling the hybrid with
no role handled from the hybrid with the role `.relay` handled. -/
theorem tailFirst_le_steps (names : Role → Name)
    (A : (Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world
        c false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
        tailMid nike cipher macS kdfS streamS geom hvalid hmactag h16 c)).Adversary) :
    ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world
        c false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) =>
        tailMid nike cipher macS kdfS streamS geom hvalid hmactag h16 c)).advantage names A).toReal
      ≤ ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun ρ => ρ == .relay) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c)).advantage names
          (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (fun ρ => ρ == .relay) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c
              : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c) A)).toReal
        + ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun ρ => ρ == .relay) c)).advantage names
          (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
              Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom
              hvalid hmactag h16 (fun ρ => ρ == .relay) c) A)).toReal := by
  have h := Protocols.RSOR.tailPair_play_congr (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c
      false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailMid
      nike cipher macS kdfS streamS geom hvalid hmactag h16 c) (fun {hon : Protocols.RSOR.Honest 𝒮}
      (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c)
    (fun c => tailWorld_evalDistEq_tailHyb nike cipher macS kdfS streamS geom hvalid hmactag h16 c)
    (fun c => Eq.mpr (congrArg (_ =ᵈ ·) (tailHyb_all nike cipher macS kdfS streamS geom hvalid
        hmactag h16 c)) EvalDistEq.rfl) names A
  have e : ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S := 𝒮)).world c
      false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailMid
      nike cipher macS kdfS streamS geom hvalid hmactag h16 c)).advantage names A).toReal
      = ((Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
          Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
          hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c)).advantage names
        (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c) A)).toReal :=
    (Protocols.RSOR.Property.advantage_toReal
        (P := Protocols.RSOR.tailPair (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => (Protocols.RSOR.tailIndistinguishable (S :=
            𝒮)).world c false) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailMid nike cipher macS kdfS streamS geom hvalid
            hmactag h16 c)) names A).trans
      ((congrArg₂ (fun a b : ENNReal => |a.toReal - b.toReal|)
        ((h true).prEvent_eq (fun b => b = true)) ((h false).prEvent_eq (fun b => b = true))).trans
      (Protocols.RSOR.Property.advantage_toReal (P := Protocols.RSOR.tailPair (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun _ => false) c) (fun {hon :
          Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher
          macS kdfS streamS geom hvalid hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c)) names
        (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
            Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
            hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c) A)).symm)
  refine e.le.trans ?_
  exact Protocols.RSOR.tailPair_advantage_le (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun ρ => ρ == .relay) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
      Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c) names
    (Protocols.RSOR.tailPair.cast (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun _ => false) c) (fun {hon : Protocols.RSOR.Honest 𝒮} (c :
        Protocols.RSOR.TailChallenge hon) => tailHyb nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (fun ρ => ρ == .relay || ρ == .back) c) A)

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
