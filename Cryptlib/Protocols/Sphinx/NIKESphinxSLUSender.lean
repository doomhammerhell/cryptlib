/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.Sphinx.NIKESphinxSLUExit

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

/-! # SLU← for NIKE Sphinx: the onion the relay sends on

In world 1 of SLU← the honest relay sends on the first layer of a fresh forward onion along the
rest of the backward path. Here that onion is told apart from one built like a reply layer
(`replySwap`). The two differ in their last layer only, which is the sender's. So the game is
written around the sender's keys. -/

section Final

variable (nike : NIKE) (cipher : WideBlockCipher) (macS : MAC) (kdfS : KDF)
  (streamS : StreamCipher) (geom : Geometry) (hvalid : geom.ValidForNIKE nike)
  (hmactag : macS.tagSize = macLength)
  (h16 : 16 ≤ geom.payloadTagLength + geom.forwardPayloadLength)

local notation "𝒮" => sphinx nike cipher macS kdfS streamS geom hvalid hmactag h16

/-- What the challenger draws for the fresh onion, one by one. -/
theorem freshSwap_draw_bind {β : Type}
    (K : Msg geom × Name × RSOR.Randomness nike geom → ProbComp β) :
    ((Protocols.RSOR.freshSwap (S := 𝒮)).draw >>= K)
      = (do
        let msg ← $ᵗ (Msg geom)
        let rcv ← $ᵗ Name
        let r' ← $ᵗ (RSOR.Randomness nike geom)
        K (msg, rcv, r')) :=
  (bind_assoc _ _ _).trans (bind_congr fun _ => (bind_assoc _ _ _).trans
    (bind_congr fun _ => (bind_assoc _ _ _).trans (bind_congr fun _ => pure_bind _ _)))

/-- What the challenger draws for the onion built like a reply layer, one by one. -/
theorem replySwap_draw_bind {β : Type}
    (K : RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)) → ProbComp β) :
    ((replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16).draw >>= K)
      = (do
        let r' ← $ᵗ (RSOR.Randomness nike geom)
        let b ← $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))
        K (r', b)) := by
  simp only [replySwap, bind_assoc, pure_bind]

set_option maxHeartbeats 1000000 in
/-- **World 1 with the fresh onion sent on, as its draws**, with the secret of that onion's
path drawn apart, and then the adversary's guess against the honest relays. The key pair drawn
first is the sender's. -/
theorem swapFresh_play_evalDistEq (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    Protocols.RSOR.Property.play names A true
      =ᵈ propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (Protocols.RSOR.freshSwap (S := 𝒮))) A >>= fun D =>
        (simulateQ (Protocols.RSOR.honest (honAt nike cipher macS kdfS streamS geom hvalid hmactag
            h16 .sender names D.k.1 D.keys)
            (fun h => if h = .sender then D.k.2 else (D.keys h).2)
            (Protocols.RSOR.BackwardChallenge.world1Of (Protocols.RSOR.freshSwap (S := 𝒮)) D.c D.o.1
              (D.o.2.1, D.o.2.2.1, setKey D.o.2.2.2 D.d)).patch)
          (A.guess D.st (Protocols.RSOR.BackwardChallenge.world1Of (Protocols.RSOR.freshSwap (S :=
              𝒮)) D.c D.o.1
            (D.o.2.1, D.o.2.2.1, setKey D.o.2.2.2 D.d)).onion)).run' D.log := by
  refine (play_evalDistEq_honAt nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names A true).trans ?_
  unfold Protocols.RSOR.Property.playFrom propDrawOf
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun k₁ =>
    EvalDistEq.bind_right _ fun k₂ => EvalDistEq.bind_right _ fun out => ?_
  have hcong : ∀ (m m' : ProbComp (Protocols.RSOR.World 𝒮))
      (F : Protocols.RSOR.World 𝒮 → ProbComp Bool), m = m' → m >>= F =ᵈ m' >>= F :=
    fun _ _ _ h => h ▸ EvalDistEq.rfl
  refine (hcong _ _ _ (Protocols.RSOR.backwardWith_world_true (Protocols.RSOR.freshSwap (S := 𝒮))
      out.1.1)).trans ?_
  simp only [swapDraw, bind_assoc, pure_bind]
  refine EvalDistEq.symm ?_
  refine EvalDistEq.bind_right _ fun r => ?_
  refine EvalDistEq.trans (Eq.mpr (congrArg (· =ᵈ _) (freshSwap_draw_bind nike cipher macS kdfS
      streamS geom hvalid hmactag h16 _))
    EvalDistEq.rfl) ?_
  refine EvalDistEq.trans ?_ (Eq.mpr (congrArg (· =ᵈ _) (freshSwap_draw_bind nike cipher macS kdfS
      streamS geom hvalid hmactag h16 _))
    EvalDistEq.rfl).symm
  exact EvalDistEq.bind_right _ fun msg => EvalDistEq.bind_right _ fun rcv =>
    evalDistEq_setKey nike geom fun r' =>
      (simulateQ (Protocols.RSOR.honest (honAt nike cipher macS kdfS streamS geom hvalid hmactag
          h16 .sender names k.1 (keysOf nike .sender k₁ k₂)) (fun h => if h = .sender then k.2 else
          ((keysOf nike .sender k₁ k₂) h).2)
          (Protocols.RSOR.BackwardChallenge.world1Of (Protocols.RSOR.freshSwap (S := 𝒮)) out.1.1 r
              (msg, rcv, r')).patch)
        (A.guess out.1.2
          (Protocols.RSOR.BackwardChallenge.world1Of (Protocols.RSOR.freshSwap (S := 𝒮)) out.1.1 r
              (msg, rcv, r')).onion)).run'
            out.2

set_option maxHeartbeats 1000000 in
/-- **World 1 with the onion built like a reply layer sent on, as its draws**, with the secret
of that onion's path drawn apart, and then the adversary's guess against the honest relays. -/
theorem swapReply_play_evalDistEq (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    Protocols.RSOR.Property.play names A false
      =ᵈ propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag
          h16 (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) A >>= fun D =>
        (simulateQ (Protocols.RSOR.honest (honAt nike cipher macS kdfS streamS geom hvalid hmactag
            h16 .sender names D.k.1 D.keys)
            (fun h => if h = .sender then D.k.2 else (D.keys h).2)
            (Protocols.RSOR.BackwardChallenge.world1Of (replySwap nike cipher macS kdfS streamS
                geom hvalid hmactag h16) D.c D.o.1
              (setKey D.o.2.1 D.d, D.o.2.2)).patch)
          (A.guess D.st (Protocols.RSOR.BackwardChallenge.world1Of (replySwap nike cipher macS kdfS
              streamS geom hvalid hmactag h16) D.c D.o.1
            (setKey D.o.2.1 D.d, D.o.2.2)).onion)).run' D.log := by
  refine (play_evalDistEq_honAt nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names A false).trans ?_
  unfold Protocols.RSOR.Property.playFrom propDrawOf
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun k => EvalDistEq.bind_right _ fun k₁ =>
    EvalDistEq.bind_right _ fun k₂ => EvalDistEq.bind_right _ fun out => ?_
  have hcong : ∀ (m m' : ProbComp (Protocols.RSOR.World 𝒮))
      (F : Protocols.RSOR.World 𝒮 → ProbComp Bool), m = m' → m >>= F =ᵈ m' >>= F :=
    fun _ _ _ h => h ▸ EvalDistEq.rfl
  refine (hcong _ _ _ (Protocols.RSOR.backwardWith_world_true (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16) out.1.1)).trans ?_
  simp only [swapDraw, bind_assoc, pure_bind]
  refine EvalDistEq.symm ?_
  refine EvalDistEq.bind_right _ fun r => ?_
  refine EvalDistEq.trans (Eq.mpr (congrArg (· =ᵈ _) (replySwap_draw_bind nike cipher macS kdfS
      streamS geom hvalid hmactag h16 _))
    EvalDistEq.rfl) ?_
  refine EvalDistEq.trans ?_ (Eq.mpr (congrArg (· =ᵈ _) (replySwap_draw_bind nike cipher macS kdfS
      streamS geom hvalid hmactag h16 _))
    EvalDistEq.rfl).symm
  refine EvalDistEq.trans (EvalDistEq.bind_right _ fun r' =>
    OracleComp.EvalDistEq.bind_bind_swap _ _ _) ?_
  exact evalDistEq_setKey nike geom fun r' =>
    $ᵗ (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)) >>= fun b =>
      (simulateQ (Protocols.RSOR.honest (honAt nike cipher macS kdfS streamS geom hvalid hmactag
          h16 .sender names k.1 (keysOf nike .sender k₁ k₂)) (fun h => if h = .sender then k.2 else
          ((keysOf nike .sender k₁ k₂) h).2)
          (Protocols.RSOR.BackwardChallenge.world1Of (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16) out.1.1 r (r', b)).patch)
        (A.guess out.1.2
          (Protocols.RSOR.BackwardChallenge.world1Of (replySwap nike cipher macS kdfS streamS geom
              hvalid hmactag h16) out.1.1 r (r', b)).onion)).run' out.2

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
