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
  (inputs trace).Nodup

theorem admissibleTrace_cons_iff [DecidableEq D]
    (q : SplitKeyQuery K D n) (trace : List (SplitKeyQuery K D n)) :
    IsAdmissibleTrace (q :: trace) ↔
      q.input ∉ inputs trace ∧ IsAdmissibleTrace trace := by
  simp [IsAdmissibleTrace, inputs]

theorem admissibleTrace_inputs_nodup [DecidableEq D]
    (trace : List (SplitKeyQuery K D n))
    (h : IsAdmissibleTrace trace) : (inputs trace).Nodup := h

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
    (prf : PRFScheme K D R) {n : Nat}
    (keys : Fin n → K) (input : D) : R :=
  ∑ i : Fin n, prf.eval (keys i) input

/-- The response in the real split-key experiment: one key position is
challenger-generated and all remaining positions are adversarially chosen. -/
def realSplitKeyResponse {K D R : Type} [AddCommMonoid R]
    (prf : PRFScheme K D R) {n : Nat}
    (hiddenIndex : Fin n) (secretKey : K) (adversarialKeys : Fin n → K)
    (input : D) : R :=
  splitKeyResponse prf (challengeKeys hiddenIndex secretKey adversarialKeys) input

theorem realSplitKeyResponse_eq {K D R : Type} [AddCommMonoid R]
    (prf : PRFScheme K D R) {n : Nat}
    (hiddenIndex : Fin n) (secretKey : K) (adversarialKeys : Fin n → K)
    (input : D) :
    realSplitKeyResponse prf hiddenIndex secretKey adversarialKeys input =
      ∑ i : Fin n,
        prf.eval (challengeKeys hiddenIndex secretKey adversarialKeys i) input := rfl

end Cryptlib.Primitives.KEM.CombinerSecurity


/-! ## Batch experiments (non-adaptive intermediate model)

The paper's split-key PRF adversary is adaptive.  The definitions below deliberately
model only a batch adversary: it fixes its complete query trace before seeing any
oracle response.  This is a strict intermediate layer, not a replacement for the
adaptive experiment.  Keeping this limitation explicit prevents the batch model
from being mistaken for the full split-key PRF definition.

For an admissible trace, the ideal experiment samples one independent uniform
range element per query.  Since admissibility rules out repeated inputs, this
batch sampling has the same response shape as restricting a lazy random function
to the trace.
-/

section BatchExperiments

variable {K D R : Type}
variable [DecidableEq D] [SampleableType R]
variable [AddCommMonoid R]

/-- The real batch response vector for a fixed split-key trace.  The challenger
samples one secret key and substitutes it at the hidden index in every query. -/
def realBatchResponses
    (prf : PRFScheme K D R) {n : Nat}
    (hiddenIndex : Fin n) (trace : List (SplitKeyQuery K D n)) : ProbComp (List R) := do
  let secretKey ← prf.keygen
  pure (trace.map fun q =>
    splitKeyResponse prf (challengeKeys hiddenIndex secretKey q.keys) q.input)

/-- The ideal batch response vector: one independent uniform output per query.
The trace is fixed before these samples are drawn. -/
def idealBatchResponses (trace : List (SplitKeyQuery K D n)) : ProbComp (List R) :=
  trace.mapM fun _ => ($ᵗ R)

/-- A batch distinguisher receives the complete response vector and returns its
guess.  It has no opportunity to choose later queries after seeing responses. -/
abbrev BatchDistinguisher (R : Type) := List R → ProbComp Bool

/-- Real split-key batch experiment.  The trace is fixed before the secret key
is sampled, and the distinguisher is invoked only after all responses exist. -/
def realBatchExperiment
    (prf : PRFScheme K D R) {n : Nat}
    (hiddenIndex : Fin n) (trace : List (SplitKeyQuery K D n))
    (adversary : BatchDistinguisher R) : ProbComp Bool := do
  let responses ← realBatchResponses prf hiddenIndex trace
  adversary responses

/-- Ideal split-key batch experiment.  The distinguisher sees independent
uniform responses, one for each fixed query in the trace. -/
def idealBatchExperiment
    (trace : List (SplitKeyQuery K D n))
    (adversary : BatchDistinguisher R) : ProbComp Bool := do
  let responses ← idealBatchResponses trace
  adversary responses

/-- The ideal batch experiment is only defined for an admissible trace.
This wrapper makes the uniqueness side-condition explicit at the call site. -/
def admissibleIdealBatchExperiment
    (trace : List (SplitKeyQuery K D n))
    (htrace : SplitKeyQuery.IsAdmissibleTrace trace)
    (adversary : BatchDistinguisher R) : ProbComp Bool :=
  idealBatchExperiment trace adversary

/-- The real batch experiment is only defined for an admissible trace.
The proof argument records that uniqueness is on inputs, not key/input pairs. -/
def admissibleRealBatchExperiment
    (prf : PRFScheme K D R) {n : Nat}
    (hiddenIndex : Fin n) (trace : List (SplitKeyQuery K D n))
    (htrace : SplitKeyQuery.IsAdmissibleTrace trace)
    (adversary : BatchDistinguisher R) : ProbComp Bool :=
  realBatchExperiment prf hiddenIndex trace adversary

end BatchExperiments
