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

/-- The path whose keys the key game replaces for the comparison at the sender, and the
sender's place on it: the rest of the backward path, and its last hop. -/
def swapPlace (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk) : Array PathHop × ℕ :=
  (RSOR.path nike (ch.c.req.back.drop ch.c.pos) [],
    (ch.c.req.back.drop ch.c.pos).hops.length - 1)

/-- **World 1 with the fresh onion sent on, around the sender's keys.** The onion sent on and
the header the sender refuses are the first and the last layer of the replacement's onion, from
the hop keys of its path. -/
def swapFreshView (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk)
    (o : RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom))
    (a : ByteArray) (ks : List HopKeys) : Protocols.RSOR.World 𝒮 :=
  Protocols.RSOR.BackwardChallenge.world1With ch.c
    (RSOR.form nike cipher macS kdfS streamS geom ch.c.req o.1 ch.c.req.first)
    (Protocols.RSOR.BackwardChallenge.ownAt ch.c o.1)
    (Protocols.RSOR.BackwardChallenge.exitAt ch.c o.1)
    (onionOfKeys nike cipher macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1).first
        (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 a ks)
    (onionOfKeys nike cipher macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1).last (ch.c.swapReq
        o.2.1 o.2.2.1) o.2.2.2 a ks).1

/-- The adversary on the key game for world 1 with the fresh onion sent on. -/
abbrev swapFreshAdv (names : Role → Name) (A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
    (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary) :
    KeyAdversary nike :=
  propAdvOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.freshSwap (S := 𝒮)))
    (swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A

/-- **On the sender's own keys, the view is world 1 with the fresh onion sent on**, from the
randomness with the secret of that onion's path replaced, when the onion builds. -/
theorem swapFreshView_real (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk)
    (o : RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom))
    (d : Vector UInt8 nike.privateKeySize) (pkt : ByteArray)
    (h : RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (ch.c.swapReq o.2.1
        o.2.2.1).fwd [.recipient (ch.c.swapReq o.2.1 o.2.2.1).receiver]) (setKey o.2.2.2 d).1
      (RSOR.body nike macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1) (setKey o.2.2.2 d)) 0 =
          .ok pkt) :
    swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16 names ch o
        (groupElem nike ((nike.decodePrivateKey d).getD default) (RSOR.hopKeys nike kdfS
            ((nike.decodePrivateKey d).getD default) (RSOR.path nike (ch.c.swapReq o.2.1
            o.2.2.1).fwd [.recipient (ch.c.swapReq o.2.1 o.2.2.1).receiver]) (RSOR.path nike
            (ch.c.swapReq o.2.1 o.2.2.1).fwd [.recipient (ch.c.swapReq o.2.1
            o.2.2.1).receiver]).size).toArray 0)
        (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey d).getD default) (RSOR.path nike
            (ch.c.swapReq o.2.1 o.2.2.1).fwd [.recipient (ch.c.swapReq o.2.1 o.2.2.1).receiver])
            (RSOR.path nike (ch.c.swapReq o.2.1 o.2.2.1).fwd [.recipient (ch.c.swapReq o.2.1
            o.2.2.1).receiver]).size)
      = Protocols.RSOR.BackwardChallenge.world1Of (Protocols.RSOR.freshSwap (S := 𝒮)) ch.c o.1
        (o.2.1, o.2.2.1, setKey o.2.2.2 d) := by
  unfold swapFreshView Protocols.RSOR.BackwardChallenge.world1Of
  rw [onionOfKeys_real nike cipher macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 d
      pkt (ch.c.swapReq o.2.1 o.2.2.1).first h,
    onionOfKeys_real nike cipher macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 d pkt
        (ch.c.swapReq o.2.1 o.2.2.1).last h]
  rfl

/-- A request whose backward path is the rest of the challenge's backward path: the path of the
onion built like a reply layer. -/
def swapReplyReq {hon : Protocols.RSOR.Honest 𝒮} (c : Protocols.RSOR.BackwardChallenge hon) :
    RSOR.Request nike geom :=
  { msg := default, receiver := default, fwd := c.req.fwd, back := c.req.back.drop c.pos,
    fwd_ne := c.req.fwd_ne }

/-- **World 1 with the onion built like a reply layer sent on, around the sender's keys.** The
header sent on and the header the sender refuses are the first and the last layer's header of
a header-only packet over the rest of the backward path, from the hop keys of that path. -/
def swapReplyView (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk)
    (o : RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength))))
    (a : ByteArray) (ks : List HopKeys) : Protocols.RSOR.World 𝒮 :=
  Protocols.RSOR.BackwardChallenge.world1With ch.c
    (RSOR.form nike cipher macS kdfS streamS geom ch.c.req o.1 ch.c.req.first)
    (Protocols.RSOR.BackwardChallenge.ownAt ch.c o.1)
    (Protocols.RSOR.BackwardChallenge.exitAt ch.c o.1)
    ((backLayerOfKeys nike cipher macS streamS geom 0 (swapReplyReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) : RSOR.Randomness
        nike geom) a ks).1, o.2.2)
    (backLayerOfKeys nike cipher macS streamS geom ((ch.c.req.back.drop ch.c.pos).hops.length - 1)
        (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag h16 ch.c) ((default,
        o.2.1.1, default, o.2.1.2.2.2) : RSOR.Randomness nike geom) a ks).1

/-- The adversary on the key game for world 1 with the onion built like a reply layer sent
on. -/
abbrev swapReplyAdv (names : Role → Name) (A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
    (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary) :
    KeyAdversary nike :=
  propAdvOf nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) _ (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16))
    (swapReplyView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A

set_option maxHeartbeats 1000000 in
/-- **On the sender's own keys, the view is world 1 with the onion built like a reply layer
sent on**, from the randomness with the secret of that onion's path replaced, when its packet
builds. -/
theorem swapReplyView_real (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk)
    (o : RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
        (geom.payloadTagLength + geom.forwardPayloadLength))))
    (d : Vector UInt8 nike.privateKeySize) (x0 : ByteArray)
    (hx0 : RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (ch.c.req.back.drop
        ch.c.pos) [.surbReply o.2.1.2.2.2]) (d, o.2.1.1.2) (⟨Array.replicate
        geom.forwardPayloadLength 0⟩ : ByteArray) 0 = .ok x0) :
    swapReplyView nike cipher macS kdfS streamS geom hvalid hmactag h16 names ch o
        (groupElem nike ((nike.decodePrivateKey d).getD default) (RSOR.hopKeys nike kdfS
            ((nike.decodePrivateKey d).getD default) (RSOR.path nike (ch.c.req.back.drop ch.c.pos)
            [.surbReply o.2.1.2.2.2]) (RSOR.path nike (ch.c.req.back.drop ch.c.pos) [.surbReply
            o.2.1.2.2.2]).size).toArray 0)
        (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey d).getD default) (RSOR.path nike
            (ch.c.req.back.drop ch.c.pos) [.surbReply o.2.1.2.2.2]) (RSOR.path nike
            (ch.c.req.back.drop ch.c.pos) [.surbReply o.2.1.2.2.2]).size)
      = Protocols.RSOR.BackwardChallenge.world1Of (replySwap nike cipher macS kdfS streamS geom
          hvalid hmactag h16) ch.c o.1 (setKey o.2.1 d, o.2.2) := by
  have h0 := backLayerOfKeys_real nike cipher macS kdfS streamS geom 0 (swapReplyReq nike cipher
      macS kdfS streamS geom hvalid hmactag h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) :
      RSOR.Randomness nike geom) d 0 x0
    (Nat.zero_le _) hx0
  have hL := backLayerOfKeys_real nike cipher macS kdfS streamS geom ((ch.c.req.back.drop
      ch.c.pos).hops.length - 1) (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) : RSOR.Randomness nike geom) d 0 x0
    (by rw [RSOR.path_size]; exact Nat.sub_le _ _) hx0
  have hs : ((backLayerOfKeys nike cipher macS streamS geom 0 (swapReplyReq nike cipher macS kdfS
      streamS geom hvalid hmactag h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) :
      RSOR.Randomness nike geom)
        (groupElem nike ((nike.decodePrivateKey d).getD default) (RSOR.hopKeys nike kdfS
            ((nike.decodePrivateKey d).getD default) (RSOR.path nike (ch.c.req.back.drop ch.c.pos)
            [.surbReply o.2.1.2.2.2]) (RSOR.path nike (ch.c.req.back.drop ch.c.pos) [.surbReply
            o.2.1.2.2.2]).size).toArray 0)
        (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey d).getD default) (RSOR.path nike
            (ch.c.req.back.drop ch.c.pos) [.surbReply o.2.1.2.2.2]) (RSOR.path nike
            (ch.c.req.back.drop ch.c.pos) [.surbReply o.2.1.2.2.2]).size)).1, o.2.2)
      = ((replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16).of ch.c (setKey o.2.1 d,
          o.2.2)).1 := by
    refine (congrArg (fun x : Onion geom => (x.1, o.2.2)) h0).trans ?_
    unfold replySwap
    dsimp only [setKey, relayKey, swapReplyReq]
    rw [hx0]
    rfl
  have hr : (backLayerOfKeys nike cipher macS streamS geom ((ch.c.req.back.drop
      ch.c.pos).hops.length - 1) (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) : RSOR.Randomness nike geom)
        (groupElem nike ((nike.decodePrivateKey d).getD default) (RSOR.hopKeys nike kdfS
            ((nike.decodePrivateKey d).getD default) (RSOR.path nike (ch.c.req.back.drop ch.c.pos)
            [.surbReply o.2.1.2.2.2]) (RSOR.path nike (ch.c.req.back.drop ch.c.pos) [.surbReply
            o.2.1.2.2.2]).size).toArray 0)
        (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey d).getD default) (RSOR.path nike
            (ch.c.req.back.drop ch.c.pos) [.surbReply o.2.1.2.2.2]) (RSOR.path nike
            (ch.c.req.back.drop ch.c.pos) [.surbReply o.2.1.2.2.2]).size)).1
      = ((replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16).of ch.c (setKey o.2.1 d,
          o.2.2)).2 := by
    refine (congrArg (fun x : Onion geom => x.1) hL).trans ?_
    unfold replySwap
    dsimp only [setKey, relayKey, swapReplyReq]
    generalize RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (ch.c.req.back.drop
        ch.c.pos) [.surbReply o.2.1.2.2.2]) (d, o.2.1.1.2) (⟨Array.replicate
        geom.forwardPayloadLength 0⟩ : ByteArray) ((ch.c.req.back.drop ch.c.pos).hops.length - 1) =
        e
    cases e <;> rfl
  unfold swapReplyView Protocols.RSOR.BackwardChallenge.world1Of
  exact congrArg₂ (Protocols.RSOR.BackwardChallenge.world1With ch.c _ _ _) hs hr

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
