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

omit nike cipher macS kdfS streamS geom hvalid hmactag h16 in
/-- The last of a list's tail from a place on it is the list's last. -/
theorem getLast?_drop_of_lt {α : Type} (l : List α) (n : ℕ) (h : n < l.length) :
    (l.drop n).getLast? = l.getLast? := by
  rw [List.getLast?_drop, ite_eq_right (Nat.not_le.2 h)]

/-- The draws with the fresh onion sent on that the exact step does not cover: that onion
cannot be built. -/
def swapFreshBad {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (Msg geom × Name × RSOR.Randomness nike geom)) A) : Prop :=
  ¬ ∃ pkt, RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (D.c.swapReq D.o.2.1
      D.o.2.2.1).fwd [.recipient (D.c.swapReq D.o.2.1 D.o.2.2.1).receiver]) (setKey D.o.2.2.2 D.d).1
    (RSOR.body nike macS kdfS streamS geom (D.c.swapReq D.o.2.1 D.o.2.2.1) (setKey D.o.2.2.2 D.d))
        0 = .ok pkt

set_option maxHeartbeats 4000000 in
/-- **World 1 with the fresh onion sent on is the key game's real world, off the bad
draws.** -/
theorem swapFresh_sub_keyGame_le (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    |(Pr{let x ← Protocols.RSOR.Property.play names A true}[x = true]).toReal
      - (Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapFreshAdv nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names A)
          true)}[x = true]).toReal|
    ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮)))
        A)}[swapFreshBad nike cipher macS kdfS streamS geom hvalid hmactag h16 D]).toReal := by
  have e1 := (swapFresh_play_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 names
      A).prEvent_eq (fun x => x = true)
  have e2 := (keyGame_true_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 _
      .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _
    (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S :=
        𝒮))) (swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16 names)
        A).prEvent_eq (fun x => x = true)
  refine le_of_eq_of_le (congrArg₂ (fun a b : ENNReal => |a.toReal - b.toReal|) e1 e2) ?_
  refine KEMSphinx.prEvent_bind_toReal_sub_le_of_bad _ _ _ (swapFreshBad nike cipher macS kdfS
      streamS geom hvalid hmactag h16) (fun D hD => ?_)
    (fun x => x = true)
  obtain ⟨pkt, hpkt⟩ := Classical.not_not.mp hD
  have hne : (D.c.req.back.drop D.c.pos).hops ≠ [] := D.c.req.back.drop_ne D.c.pos.isLt
  have hlen : 0 < (D.c.req.back.drop D.c.pos).hops.length := List.length_pos_iff.2 hne
  have hlast : (D.c.req.back.drop D.c.pos).hops.length - 1 < (D.c.req.back.drop
      D.c.pos).hops.length := Nat.sub_one_lt (by omega)
  have hkey : ((D.c.req.back.drop D.c.pos).hops[(D.c.req.back.drop D.c.pos).hops.length -
      1]'hlast).key = D.k.1 := by
    have h1 : (D.c.req.back.drop D.c.pos).hops[(D.c.req.back.drop D.c.pos).hops.length - 1]'hlast
        = honAt nike cipher macS kdfS streamS geom hvalid hmactag h16 .sender names D.k.1 D.keys
            .sender :=
      Option.some.inj ((List.getElem?_eq_getElem hlast).symm.trans
        (List.getLast?_eq_getElem?.symm.trans
          ((getLast?_drop_of_lt _ _ D.c.pos.isLt).trans D.c.sender)))
    rw [h1]
    rfl
  have hsz := RSOR.path_size nike (D.c.req.back.drop D.c.pos) ([] : List RoutingCommand)
  have hmod := modify_publicKey_self (RSOR.path nike (D.c.req.back.drop D.c.pos) [])
      ((D.c.req.back.drop D.c.pos).hops.length - 1)
    (Util.Bytes.ofVector (nike.encodePublicKey D.k.1.1))
    (lt_of_lt_of_eq hlast hsz.symm) (by
      rw [RSOR.path_getElem! nike _ _ _ hlast]
      exact congrArg (fun key : RSOR.Key nike =>
        Util.Bytes.ofVector (nike.encodePublicKey key.1)) hkey)
  have hK : RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike
      (D.c.req.back.drop D.c.pos) []) (RSOR.path nike (D.c.req.back.drop D.c.pos) []).size
      = RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike
          (D.c.swapReq D.o.2.1 D.o.2.2.1).fwd [.recipient (D.c.swapReq D.o.2.1
          D.o.2.2.1).receiver]) (RSOR.path nike (D.c.swapReq D.o.2.1 D.o.2.2.1).fwd [.recipient
          (D.c.swapReq D.o.2.1 D.o.2.2.1).receiver]).size :=
    (congrArg (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike
        (D.c.req.back.drop D.c.pos) [])) hsz).trans
      ((hopKeys_congr_pub nike kdfS _ _ _ _ fun i hi =>
        (congrArg PathHop.publicKey (RSOR.path_getElem! nike (D.c.req.back.drop D.c.pos) [] i
            hi)).trans
          (congrArg PathHop.publicKey (RSOR.path_getElem! nike (D.c.req.back.drop D.c.pos)
            [.recipient (D.c.swapReq D.o.2.1 D.o.2.2.1).receiver] i hi)).symm).trans
        (congrArg (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path
            nike (D.c.swapReq D.o.2.1 D.o.2.2.1).fwd [.recipient (D.c.swapReq D.o.2.1
            D.o.2.2.1).receiver])) (RSOR.path_size nike (D.c.req.back.drop D.c.pos)
          [.recipient (D.c.swapReq D.o.2.1 D.o.2.2.1).receiver]).symm))
  have hpl : swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨D.keys, D.c⟩ :
      PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names D.k.1) = ((RSOR.path nike (D.c.req.back.drop D.c.pos) []),
      (D.c.req.back.drop D.c.pos).hops.length - 1) := rfl
  unfold propRealOf
  simp only [hpl]
  rw [hmod, hK]
  refine Eq.trans ?_ (ite_eq_left (lt_of_lt_of_eq hlast hsz.symm)).symm
  rw [swapFreshView_real nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨D.keys, D.c⟩
      : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names D.k.1) D.o D.d pkt hpkt]

/-- The draws with the onion built like a reply layer sent on that the exact step does not
cover: its packet cannot be built. -/
def swapReplyBad {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names
      (RSOR.Randomness nike geom × (RSOR.Randomness nike geom × (Vector UInt8
          (geom.payloadTagLength + geom.forwardPayloadLength)))) A) : Prop :=
  ¬ ∃ x0, RSOR.layer nike cipher macS kdfS streamS geom (RSOR.path nike (D.c.req.back.drop D.c.pos)
      [.surbReply D.o.2.1.2.2.2]) (D.d, D.o.2.1.1.2) (⟨Array.replicate geom.forwardPayloadLength 0⟩
      : ByteArray) 0 = .ok x0

set_option maxHeartbeats 4000000 in
/-- **World 1 with the onion built like a reply layer sent on is the key game's real world,
off the bad draws.** -/
theorem swapReply_sub_keyGame_le (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    |(Pr{let x ← Protocols.RSOR.Property.play names A false}[x = true]).toReal
      - (Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapReplyAdv nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names A)
          true)}[x = true]).toReal|
    ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS
        streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16))
        A)}[swapReplyBad nike cipher macS kdfS streamS geom hvalid hmactag h16 D]).toReal := by
  have e1 := (swapReply_play_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 names
      A).prEvent_eq (fun x => x = true)
  have e2 := (keyGame_true_evalDistEq nike cipher macS kdfS streamS geom hvalid hmactag h16 _
      .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _
    (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) (swapReplyView nike cipher macS kdfS streamS geom
        hvalid hmactag h16 names) A).prEvent_eq (fun x => x = true)
  refine le_of_eq_of_le (congrArg₂ (fun a b : ENNReal => |a.toReal - b.toReal|) e1 e2) ?_
  refine KEMSphinx.prEvent_bind_toReal_sub_le_of_bad _ _ _ (swapReplyBad nike cipher macS kdfS
      streamS geom hvalid hmactag h16) (fun D hD => ?_)
    (fun x => x = true)
  obtain ⟨x0, hx0⟩ := Classical.not_not.mp hD
  have hne : (D.c.req.back.drop D.c.pos).hops ≠ [] := D.c.req.back.drop_ne D.c.pos.isLt
  have hlen : 0 < (D.c.req.back.drop D.c.pos).hops.length := List.length_pos_iff.2 hne
  have hlast : (D.c.req.back.drop D.c.pos).hops.length - 1 < (D.c.req.back.drop
      D.c.pos).hops.length := Nat.sub_one_lt (by omega)
  have hkey : ((D.c.req.back.drop D.c.pos).hops[(D.c.req.back.drop D.c.pos).hops.length -
      1]'hlast).key = D.k.1 := by
    have h1 : (D.c.req.back.drop D.c.pos).hops[(D.c.req.back.drop D.c.pos).hops.length - 1]'hlast
        = honAt nike cipher macS kdfS streamS geom hvalid hmactag h16 .sender names D.k.1 D.keys
            .sender :=
      Option.some.inj ((List.getElem?_eq_getElem hlast).symm.trans
        (List.getLast?_eq_getElem?.symm.trans
          ((getLast?_drop_of_lt _ _ D.c.pos.isLt).trans D.c.sender)))
    rw [h1]
    rfl
  have hsz := RSOR.path_size nike (D.c.req.back.drop D.c.pos) ([] : List RoutingCommand)
  have hmod := modify_publicKey_self (RSOR.path nike (D.c.req.back.drop D.c.pos) [])
      ((D.c.req.back.drop D.c.pos).hops.length - 1)
    (Util.Bytes.ofVector (nike.encodePublicKey D.k.1.1))
    (lt_of_lt_of_eq hlast hsz.symm) (by
      rw [RSOR.path_getElem! nike _ _ _ hlast]
      exact congrArg (fun key : RSOR.Key nike =>
        Util.Bytes.ofVector (nike.encodePublicKey key.1)) hkey)
  have hK : RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike
      (D.c.req.back.drop D.c.pos) []) (RSOR.path nike (D.c.req.back.drop D.c.pos) []).size
      = RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike
          (D.c.req.back.drop D.c.pos) [.surbReply D.o.2.1.2.2.2]) (RSOR.path nike
          (D.c.req.back.drop D.c.pos) [.surbReply D.o.2.1.2.2.2]).size :=
    (congrArg (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path nike
        (D.c.req.back.drop D.c.pos) [])) hsz).trans
      ((hopKeys_congr_pub nike kdfS _ _ _ _ fun i hi =>
        (congrArg PathHop.publicKey (RSOR.path_getElem! nike (D.c.req.back.drop D.c.pos) [] i
            hi)).trans
          (congrArg PathHop.publicKey (RSOR.path_getElem! nike (D.c.req.back.drop D.c.pos)
            [.surbReply D.o.2.1.2.2.2] i hi)).symm).trans
        (congrArg (RSOR.hopKeys nike kdfS ((nike.decodePrivateKey D.d).getD default) (RSOR.path
            nike (D.c.req.back.drop D.c.pos) [.surbReply D.o.2.1.2.2.2])) (RSOR.path_size nike
                (D.c.req.back.drop D.c.pos)
          [.surbReply D.o.2.1.2.2.2]).symm))
  have hpl : swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨D.keys, D.c⟩ :
      PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names D.k.1) = ((RSOR.path nike (D.c.req.back.drop D.c.pos) []),
      (D.c.req.back.drop D.c.pos).hops.length - 1) := rfl
  unfold propRealOf
  simp only [hpl]
  rw [hmod, hK]
  refine Eq.trans ?_ (ite_eq_left (lt_of_lt_of_eq hlast hsz.symm)).symm
  rw [swapReplyView_real nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨D.keys, D.c⟩
      : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names D.k.1) D.o D.d x0 hx0]

omit nike cipher macS kdfS streamS geom hvalid hmactag h16 in
/-- Two numbers are as far apart as each is from its own game, each game from its other world,
and the two other worlds from each other. -/
theorem abs_sub_le_five (p q a b a' b' : ℝ) :
    |p - q| ≤ |p - a| + |q - b| + |a - a'| + |b - b'| + |a' - b'| := by
  have t1 := abs_sub_le p a q
  have t2 := abs_sub_le a a' q
  have t3 := abs_sub_le a' b' q
  have t4 := abs_sub_le b' b q
  rw [abs_sub_comm b' b, abs_sub_comm b q] at t4
  linarith

/-- **The comparison at the sender with the sender's keys replaced.** The advantage in telling
the fresh onion from the one built like a reply layer is at most the chance that either does
not build, the advantage of each world's adversary in the key game, and the distance between
the two key games with the sender's keys replaced. -/
theorem swapPair_le_keyGame (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    ((Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
        streamS geom hvalid hmactag h16)).advantage names A).toReal
      ≤ (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮)))
          A)}[swapFreshBad nike cipher macS kdfS streamS geom hvalid hmactag h16 D]).toReal
        + (Pr{let D ← (propDrawOf nike cipher macS kdfS streamS geom hvalid hmactag h16
            (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher
            macS kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS
            kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom
            hvalid hmactag h16))
          A)}[swapReplyBad nike cipher macS kdfS streamS geom hvalid hmactag h16 D]).toReal
        + keyAdvantage cipher macS kdfS streamS geom (swapFreshAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 names A)
        + keyAdvantage cipher macS kdfS streamS geom (swapReplyAdv nike cipher macS kdfS streamS
            geom hvalid hmactag h16 names A)
        + |(Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapFreshAdv nike cipher macS kdfS
            streamS geom hvalid hmactag h16 names A) false)}[x = true]).toReal
          - (Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapReplyAdv nike cipher macS kdfS
              streamS geom hvalid hmactag h16 names A) false)}[x = true]).toReal| := by
  refine (Protocols.RSOR.Property.advantage_toReal (P := (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16))) names A).le.trans ?_
  refine (abs_sub_le_five _ _ (Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapFreshAdv nike
      cipher macS kdfS streamS geom hvalid hmactag h16 names A) true)}[x = true]).toReal
    (Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapReplyAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 names A) true)}[x = true]).toReal
    (Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapFreshAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 names A) false)}[x = true]).toReal
    (Pr{let x ← (keyGame cipher macS kdfS streamS geom (swapReplyAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 names A) false)}[x = true]).toReal).trans ?_
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (swapFresh_sub_keyGame_le nike cipher macS kdfS streamS geom hvalid hmactag h16 names A)
        (swapReply_sub_keyGame_le nike cipher macS kdfS streamS geom hvalid hmactag h16 names A))
    (le_of_eq rfl)) (le_of_eq rfl)) le_rfl

/-- The sender's place is on the path whose keys are replaced. -/
theorem swapPos_lt {names : Role → Name} {Oth : Type} {A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary}
    (D : PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names Oth A) :
    drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) D
      < (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
          (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
          h16 names) D).size := by
  have h : (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) D).size
      = (D.c.req.back.drop D.c.pos).hops.length := by
    unfold drawHops
    simp only [Array.size_modify]
    exact RSOR.path_size nike _ _
  exact lt_of_lt_of_eq (Nat.sub_one_lt (Nat.ne_of_gt (List.length_pos_iff.2
    (D.c.req.back.drop_ne D.c.pos.isLt)))) h.symm

/-! ## The MAC step at the sender -/

/-- `swapFreshView`, with the tag of hop `j` of the fresh onion's path given. -/
def swapFreshViewTAt (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk) (o : (RSOR.Randomness nike geom × (Msg geom × Name ×
        RSOR.Randomness nike geom)))
    (a : ByteArray) (ks : List HopKeys) (j : ℕ) (tag : ByteArray) : Protocols.RSOR.World 𝒮 :=
  Protocols.RSOR.BackwardChallenge.world1With ch.c
    (RSOR.form nike cipher macS kdfS streamS geom ch.c.req o.1 ch.c.req.first)
    (Protocols.RSOR.BackwardChallenge.ownAt ch.c o.1)
    (Protocols.RSOR.BackwardChallenge.exitAt ch.c o.1)
    (onionOfTag nike cipher macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1).first (ch.c.swapReq
        o.2.1 o.2.2.1) o.2.2.2 a ks j tag)
    (onionOfTag nike cipher macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1).last (ch.c.swapReq
        o.2.1 o.2.2.1) o.2.2.2 a ks j tag).1

/-- **World 1 with the fresh onion sent on uses the replaced hop's MAC key for one tag only**,
when that hop is the last of the path. -/
theorem swapFreshView_tag (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk) (o : (RSOR.Randomness nike geom × (Msg geom × Name ×
        RSOR.Randomness nike geom)))
    (a : ByteArray) (c : nike.PrivateKey) (hops : Array PathHop) (j : ℕ) (x : Rest)
    (km : Vector UInt8 32) (n : ℕ) (hj : j < n)
    (hjp : j < (RSOR.path nike (ch.c.swapReq o.2.1 o.2.2.1).fwd [.recipient (ch.c.swapReq o.2.1
        o.2.2.1).receiver]).size)
    (hi : (ch.c.swapReq o.2.1 o.2.2.1).fwd.hops.length - 1 ≤ j) :
    swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16 names ch o a (hopKeysWith
        nike kdfS c hops j (restKeys x km) n)
      = swapFreshViewTAt nike cipher macS kdfS streamS geom hvalid hmactag h16 names ch o a
          (hopKeysWith nike kdfS c hops j (restKeys x default) n) j (Util.Bytes.ofVector (macS.mac
          (Util.Bytes.ofVector km) (onionMsg nike macS streamS geom (ch.c.swapReq o.2.1 o.2.2.1)
          o.2.2.2 a (hopKeysWith nike kdfS c hops j (restKeys x default) n) j))) :=
  congrArg₂ (Protocols.RSOR.BackwardChallenge.world1With ch.c _ _ _)
    (onionOfKeys_tag nike cipher macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1).first
        (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 a c hops j x km n hj hjp (Nat.zero_le j))
    (congrArg Prod.fst
      (onionOfKeys_tag nike cipher macS kdfS streamS geom (ch.c.swapReq o.2.1 o.2.2.1).last
          (ch.c.swapReq o.2.1 o.2.2.1) o.2.2.2 a c hops j x km n hj hjp hi))

/-- The bytes of the fresh onion that the sender's tag covers. -/
def swapFreshM {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
    𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom
        × Name × RSOR.Randomness nike geom)) A) : ByteArray :=
  onionMsg nike macS streamS geom (x.2.c.swapReq x.2.o.2.1 x.2.o.2.2.1) x.2.o.2.2.2 (groupElem nike
      (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x.2) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag
      h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
      kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS
      geom hvalid hmactag h16 names) x default).toArray 0) (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x default) (drawPos nike cipher
      macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap
      (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
      (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x.2)

/-- World 1 with the fresh onion sent on, from the sender's tag. -/
def swapFreshViewT {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom
        × Name × RSOR.Randomness nike geom)) A)
    (tag : Vector UInt8 macS.tagSize) : Protocols.RSOR.World 𝒮 :=
  swapFreshViewTAt nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨x.2.keys, x.2.c⟩ :
      PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x.2.k.1) x.2.o (groupElem nike (drawKey nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2)
      (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) x default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x default) (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 names) x.2) (Util.Bytes.ofVector tag)

/-- **World 1 with the fresh onion sent on and the sender's keys replaced, from the sender's
tag.** -/
theorem swapFreshView_draw_tag {names : Role → Name} {A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary}
    (x : Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom × (Msg geom
        × Name × RSOR.Randomness nike geom)) A) (km : Vector UInt8 32) :
    drawView nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x km
      = swapFreshViewT nike cipher macS kdfS streamS geom hvalid hmactag h16 x (macS.mac
          (Util.Bytes.ofVector km) (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag
          h16 x)) := by
  unfold drawView swapFreshViewT swapFreshM
  exact swapFreshView_tag nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨x.2.keys,
      x.2.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x.2.k.1) x.2.o _ (drawKey nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2)
    (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2) x.1 km _
    (swapPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 x.2)
    (lt_of_lt_of_eq (Nat.sub_one_lt (Nat.ne_of_gt (List.length_pos_iff.2
      (x.2.c.req.back.drop_ne x.2.c.pos.isLt)))) (RSOR.path_size nike _ _).symm)
    (le_of_eq rfl)

/-- **The MAC step for world 1 with the fresh onion sent on.** With the sender's keys replaced,
the sender may answer the element of its place under one header only, up to a MAC forgery and
the chance that the bytes under its tag do not have a header's length. -/
theorem swapFresh_keyGame_sub_macOnly_le (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    |(Pr{let b ← (keyGame cipher macS kdfS streamS geom (swapFreshAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 names A)
        false)}[b = true]).toReal
      - (Pr{let b ← (macOnly nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) _
          (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap
              (S := 𝒮))) (swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16
              names) A (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16))}[b =
              true]).toReal|
    ≤ (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _ (swapDraw nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮))) A
            (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16)
        (swapFreshViewT nike cipher macS kdfS streamS geom hvalid hmactag h16)))}[b = true]).toReal
      + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (Protocols.RSOR.freshSwap (S := 𝒮))) A)}[¬
          (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16 x).size = (2 +
              nike.publicKeySize + geom.routingInfoLength)]).toReal := by
  refine keyGame_false_sub_gameOnly_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) _ _
    (swapFreshView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A (swapFreshM nike
        cipher macS kdfS streamS geom hvalid hmactag h16) (swapFreshViewT nike cipher macS kdfS
        streamS geom hvalid hmactag h16)
    (fun x => (swapFreshM nike cipher macS kdfS streamS geom hvalid hmactag h16 x).size = (2 +
        nike.publicKeySize + geom.routingInfoLength))
    (fun x hg => hg) (fun x km _ => ?_)
  exact swapFreshView_draw_tag nike cipher macS kdfS streamS geom hvalid hmactag h16 x km

/-- `swapReplyView`, with the tag of hop `j` of the path given. -/
def swapReplyViewTAt (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk) (o : (RSOR.Randomness nike geom × (RSOR.Randomness nike
        geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))))
    (a : ByteArray) (ks : List HopKeys) (j : ℕ) (tag : ByteArray) : Protocols.RSOR.World 𝒮 :=
  Protocols.RSOR.BackwardChallenge.world1With ch.c
    (RSOR.form nike cipher macS kdfS streamS geom ch.c.req o.1 ch.c.req.first)
    (Protocols.RSOR.BackwardChallenge.ownAt ch.c o.1)
    (Protocols.RSOR.BackwardChallenge.exitAt ch.c o.1)
    ((backLayerOfTag nike cipher macS streamS geom 0 (swapReplyReq nike cipher macS kdfS streamS
        geom hvalid hmactag h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) : RSOR.Randomness
        nike geom) a ks j tag).1, o.2.2)
    (backLayerOfTag nike cipher macS streamS geom ((ch.c.req.back.drop ch.c.pos).hops.length - 1)
        (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag h16 ch.c) ((default,
        o.2.1.1, default, o.2.1.2.2.2) : RSOR.Randomness nike geom) a ks j tag).1

/-- **World 1 with the onion built like a reply layer sent on uses the replaced hop's MAC key
for one tag only.** -/
theorem swapReplyView_tag (names : Role → Name) {pk : RSOR.Key nike}
    (ch : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names pk) (o : (RSOR.Randomness nike geom × (RSOR.Randomness nike
        geom × (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))))
    (a : ByteArray) (c : nike.PrivateKey) (hops : Array PathHop) (j : ℕ) (x : Rest)
    (km : Vector UInt8 32) (n : ℕ) (hj : j < n)
    (hjp : j < (RSOR.path nike (ch.c.req.back.drop ch.c.pos) [.surbReply o.2.1.2.2.2]).size) :
    swapReplyView nike cipher macS kdfS streamS geom hvalid hmactag h16 names ch o a (hopKeysWith
        nike kdfS c hops j (restKeys x km) n)
      = swapReplyViewTAt nike cipher macS kdfS streamS geom hvalid hmactag h16 names ch o a
          (hopKeysWith nike kdfS c hops j (restKeys x default) n) j (Util.Bytes.ofVector (macS.mac
          (Util.Bytes.ofVector km) (backMsg nike macS streamS geom (swapReplyReq nike cipher macS
          kdfS streamS geom hvalid hmactag h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) :
          RSOR.Randomness nike geom) a (hopKeysWith nike kdfS c hops j (restKeys x default) n) j)))
          :=
  congrArg₂ (Protocols.RSOR.BackwardChallenge.world1With ch.c _ _ _)
    (congrArg (fun y : Onion geom => (y.1, o.2.2))
      (backLayerOfKeys_tag nike cipher macS kdfS streamS geom 0 (swapReplyReq nike cipher macS kdfS
          streamS geom hvalid hmactag h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) :
          RSOR.Randomness nike geom) a c hops j x km n hj hjp))
    (congrArg Prod.fst
      (backLayerOfKeys_tag nike cipher macS kdfS streamS geom ((ch.c.req.back.drop
          ch.c.pos).hops.length - 1) (swapReplyReq nike cipher macS kdfS streamS geom hvalid
          hmactag h16 ch.c) ((default, o.2.1.1, default, o.2.1.2.2.2) : RSOR.Randomness nike geom)
          a c hops j x km n hj hjp))

/-- The bytes of the onion built like a reply layer that the sender's tag covers. -/
def swapReplyM {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
    𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
        (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)))) A) : ByteArray :=
  backMsg nike macS streamS geom (swapReplyReq nike cipher macS kdfS streamS geom hvalid hmactag
      h16 x.2.c) ((default, x.2.o.2.1.1, default, x.2.o.2.1.2.2.2) : RSOR.Randomness nike geom)
      (groupElem nike (drawKey nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x.2) (drawKeys nike cipher macS kdfS streamS
      geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace
      nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x default).toArray 0) (drawKeys
      nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) x default) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x.2)

/-- World 1 with the onion built like a reply layer sent on, from the sender's tag. -/
def swapReplyViewT {names : Role → Name} {A : (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S
    := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)).Adversary}
    (x : Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
        (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)))) A)
    (tag : Vector UInt8 macS.tagSize) : Protocols.RSOR.World 𝒮 :=
  swapReplyViewTAt nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨x.2.keys, x.2.c⟩ :
      PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names x.2.k.1) x.2.o (groupElem nike (drawKey nike cipher macS kdfS
      streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮))
      (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2)
      (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
      (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
      hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16
      names) x default).toArray 0) (drawKeys nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) x default) (drawPos nike cipher macS kdfS streamS geom hvalid
      hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
      cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS
      kdfS streamS geom hvalid hmactag h16 names) x.2) (Util.Bytes.ofVector tag)

/-- **World 1 with the onion built like a reply layer sent on and the sender's keys replaced,
from the sender's tag.** -/
theorem swapReplyView_draw_tag {names : Role → Name} {A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary}
    (x : Rest × PropDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (RSOR.Randomness nike geom ×
        (RSOR.Randomness nike geom × (Vector UInt8 (geom.payloadTagLength +
        geom.forwardPayloadLength)))) A) (km : Vector UInt8 32) :
    drawView nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) (swapReplyView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) x km
      = swapReplyViewT nike cipher macS kdfS streamS geom hvalid hmactag h16 x (macS.mac
          (Util.Bytes.ofVector km) (swapReplyM nike cipher macS kdfS streamS geom hvalid hmactag
          h16 x)) := by
  unfold drawView swapReplyViewT swapReplyM
  exact swapReplyView_tag nike cipher macS kdfS streamS geom hvalid hmactag h16 names (⟨x.2.keys,
      x.2.c⟩ : PropCh nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names x.2.k.1) x.2.o _ (drawKey nike cipher macS
      kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S :=
      𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names x.2)
    (drawHops nike cipher macS kdfS streamS geom hvalid hmactag h16 (Protocols.RSOR.swapPair
        (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
        hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag
        h16 names) x.2) (drawPos nike cipher macS kdfS streamS geom hvalid hmactag h16
        (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
        kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
        streamS geom hvalid hmactag h16 names) x.2) x.1 km _
    (swapPos_lt nike cipher macS kdfS streamS geom hvalid hmactag h16 x.2)
    (lt_of_lt_of_eq (Nat.sub_one_lt (Nat.ne_of_gt (List.length_pos_iff.2
      (x.2.c.req.back.drop_ne x.2.c.pos.isLt)))) (RSOR.path_size nike _ _).symm)

/-- **The MAC step for world 1 with the onion built like a reply layer sent on.** With the sender's
    keys replaced,
the sender may answer the element of its place under one header only, up to a MAC forgery and
the chance that the bytes under its tag do not have a header's length. -/
theorem swapReply_keyGame_sub_macOnly_le (names : Role → Name) (A : (Protocols.RSOR.swapPair
    (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS streamS geom hvalid
    hmactag h16)).Adversary) :
    |(Pr{let b ← (keyGame cipher macS kdfS streamS geom (swapReplyAdv nike cipher macS kdfS streamS
        geom hvalid hmactag h16 names A)
        false)}[b = true]).toReal
      - (Pr{let b ← (macOnly nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS
          streamS geom hvalid hmactag h16 names) _
          (swapDraw nike cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher
              macS kdfS streamS geom hvalid hmactag h16)) (swapReplyView nike cipher macS kdfS
              streamS geom hvalid hmactag h16 names) A (swapReplyM nike cipher macS kdfS streamS
              geom hvalid hmactag h16))}[b = true]).toReal|
    ≤ (Pr{let b ← (Primitives.MAC.forgeExp macS (macForge nike cipher macS kdfS streamS geom hvalid
        hmactag h16 (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike
        cipher macS kdfS streamS geom hvalid hmactag h16)) .sender names
        (swapPlace nike cipher macS kdfS streamS geom hvalid hmactag h16 names) _ (swapDraw nike
            cipher macS kdfS streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS
            streamS geom hvalid hmactag h16)) A (swapReplyM nike cipher macS kdfS streamS geom
            hvalid hmactag h16)
        (swapReplyViewT nike cipher macS kdfS streamS geom hvalid hmactag h16)))}[b = true]).toReal
      + (Pr{let x ← (macDraw nike cipher macS kdfS streamS geom hvalid hmactag h16
          (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS
          kdfS streamS geom hvalid hmactag h16)) .sender names _ (swapDraw nike cipher macS kdfS
          streamS geom hvalid hmactag h16 (replySwap nike cipher macS kdfS streamS geom hvalid
          hmactag h16)) A)}[¬
          (swapReplyM nike cipher macS kdfS streamS geom hvalid hmactag h16 x).size = (2 +
              nike.publicKeySize + geom.routingInfoLength)]).toReal := by
  refine keyGame_false_sub_gameOnly_le nike cipher macS kdfS streamS geom hvalid hmactag h16
      (Protocols.RSOR.swapPair (Protocols.RSOR.freshSwap (S := 𝒮)) (replySwap nike cipher macS kdfS
      streamS geom hvalid hmactag h16)) .sender names (swapPlace nike cipher macS kdfS streamS geom
      hvalid hmactag h16 names) _ _
    (swapReplyView nike cipher macS kdfS streamS geom hvalid hmactag h16 names) A (swapReplyM nike
        cipher macS kdfS streamS geom hvalid hmactag h16) (swapReplyViewT nike cipher macS kdfS
        streamS geom hvalid hmactag h16)
    (fun x => (swapReplyM nike cipher macS kdfS streamS geom hvalid hmactag h16 x).size = (2 +
        nike.publicKeySize + geom.routingInfoLength))
    (fun x hg => hg) (fun x km _ => ?_)
  exact swapReplyView_draw_tag nike cipher macS kdfS streamS geom hvalid hmactag h16 x km

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
