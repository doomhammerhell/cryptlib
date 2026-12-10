/- 
SPDX-FileCopyrightText: Copyright (C) 2026
SPDX-License-Identifier: AGPL-3.0-only
-/

import VCVio.CryptoFoundations.PRF

/-!
# Split-key PRF security model

This module starts the formal model for the split-key PRF assumption used by the
PRF-then-XOR KEM combiner in Giacon, Heuer, and Poettering, *KEM Combiners*
(PKC 2018).

The first layer deliberately separates two pieces of the definition:

* the algebraic response obtained by evaluating independently supplied keys
  and combining the outputs; and
* the admissibility condition on an adversary's query trace.

In particular, query uniqueness is imposed on the input alone, not on the
(key, input) pair. Thus changing the adversarially supplied keys does not make
a repeated input admissible.

This file does NOT yet define the real/ideal probability experiments or prove
the split-key PRF assumption. Those require the oracle-state and reduction
layers developed in subsequent commits.
-/

@[expose] public section

open scoped BigOperators

namespace Cryptlib.Primitives.KEM.CombinerSecurity

/-- A split-key query consists of a key vector chosen by the adversary and
an input to the keyed function. -/
structure SplitKeyQuery (K D : Type) (n : Nat) where
  keys : Fin n → K
  input : D

namespace SplitKeyQuery

variable {K D : Type} {n : Nat}

/-- The input projection of a split-key query. -/
def inputs (trace : List (SplitKeyQuery K D n)) : List D :=
  trace.map SplitKeyQuery.input

/-- The split-key restriction: no input may occur twice, even when the
adversary supplies different key vectors on the repeated query. -/
def IsAdmissibleTrace [DecidableEq D] (trace : List (SplitKeyQuery K D n)) : Prop :=
  trace.inputs.Nodup

theorem admissibleTrace_cons_iff [DecidableEq D]
    (q : SplitKeyQuery K D n) (trace : List (SplitKeyQuery K D n)) :
    IsAdmissibleTrace (q :: trace) ↔
      q.input ∉ trace.inputs ∧ IsAdmissibleTrace trace := by
  simp [IsAdmissibleTrace, inputs]

theorem admissibleTrace_inputs_nodup [DecidableEq D]
    (trace : List (SplitKeyQuery K D n))
    (h : IsAdmissibleTrace trace) : trace.inputs.Nodup := h

end SplitKeyQuery

/-- Replace the adversary's key at the hidden position with the challenger's
secret key. All other positions remain adversarially selected. -/
def challengeKeys {K : Type} {n : Nat} (hiddenIndex : Fin n)
    (secretKey : K) (adversarialKeys : Fin n → K) : Fin n → K :=
  Function.update adversarialKeys hiddenIndex secretKey

@[simp]
theorem challengeKeys_at_hidden {K : Type} {n : Nat}
    (hiddenIndex : Fin n) (secretKey : K) (adversarialKeys : Fin n → K) :
    challengeKeys hiddenIndex secretKey adversarialKeys hiddenIndex = secretKey := by
  simp [challengeKeys]

@[simp]
theorem challengeKeys_at_other {K : Type} {n : Nat}
    (hiddenIndex j : Fin n) (secretKey : K) (adversarialKeys : Fin n → K)
    (h : j ≠ hiddenIndex) :
    challengeKeys hiddenIndex secretKey adversarialKeys j = adversarialKeys j := by
  simp [challengeKeys, h]

/-- The additive composition of the keyed evaluations for one split-key
query. For byte strings with XOR, the additive operation is instantiated by
bytewise XOR. -/
def splitKeyResponse {K D R : Type} [AddCommMonoid R]
    (prf : VCVio.CryptoFoundations.PRFScheme K D R) {n : Nat}
    (keys : Fin n → K) (input : D) : R :=
  ∑ i : Fin n, prf.eval (keys i) input

/-- The response in the real split-key experiment: one key position is
challenger-generated and all remaining positions are adversarially chosen. -/
def realSplitKeyResponse {K D R : Type} [AddCommMonoid R]
    (prf : VCVio.CryptoFoundations.PRFScheme K D R) {n : Nat}
    (hiddenIndex : Fin n) (secretKey : K) (adversarialKeys : Fin n → K)
    (input : D) : R :=
  splitKeyResponse prf (challengeKeys hiddenIndex secretKey adversarialKeys) input

theorem realSplitKeyResponse_eq {K D R : Type} [AddCommMonoid R]
    (prf : VCVio.CryptoFoundations.PRFScheme K D R) {n : Nat}
    (hiddenIndex : Fin n) (secretKey : K) (adversarialKeys : Fin n → K)
    (input : D) :
    realSplitKeyResponse prf hiddenIndex secretKey adversarialKeys input =
      ∑ i : Fin n,
        prf.eval (challengeKeys hiddenIndex secretKey adversarialKeys i) input := rfl

end Cryptlib.Primitives.KEM.CombinerSecurity
