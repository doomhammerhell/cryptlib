/-
SPDX-FileCopyrightText: Copyright (C) 2026 David Stainton
SPDX-License-Identifier: AGPL-3.0-only
-/

import Cryptlib.Protocols.Sphinx.NIKESphinxSLUJoin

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

/-! # SLU← for NIKE Sphinx: the exit

When the honest relay is the exit relay, it delivers the sender's message and replies with one
encryption under the SURB's payload key. -/

section Final

variable (nike : NIKE) (cipher : WideBlockCipher) (macS : MAC) (kdfS : KDF)
  (streamS : StreamCipher) (geom : Geometry) (hvalid : geom.ValidForNIKE nike)
  (hmactag : macS.tagSize = macLength)
  (h16 : 16 ≤ geom.payloadTagLength + geom.forwardPayloadLength)

include hvalid hmactag h16 in
set_option maxHeartbeats 2000000 in
/-- **The exit relay's reply to the sender's own payload**: the next relay on the backward
path, the header of the reply's first layer, and the padded message under the SURB's payload
key. The key and the message enter through that one encryption. -/
theorem replyOf_body_enc (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom)
    (m : Msg geom) (hr : RSOR.Reliable nike cipher macS kdfS streamS geom q r)
    (hb : 0 < q.back.hops.length) (hsh : Vector UInt8 32) (rc : Name) :
    replyOf cipher geom m (some (some (RSOR.body nike macS kdfS streamS geom q r), hsh,
        [RoutingCommand.recipient rc], none))
      = some ((q.back.hops[0]'hb).name,
        ((RSOR.formBack nike cipher macS kdfS streamS geom q r m ⟨0, hb⟩).1,
          Util.Bytes.toVecN _ (RSOR.sealed cipher geom r.2.2.1 m))) := by
  obtain ⟨-, -, x0, sprp, hx0, -, -, -, hxs, -, -, hfirst⟩ :=
    RSOR.reply_spec nike cipher macS kdfS streamS geom hvalid hmactag h16 q r m hr hb
  rw [replyOf_body nike cipher macS kdfS streamS geom hvalid hmactag h16 q r m hr hb hsh rc]
  refine congrArg (fun z => some ((q.back.hops[0]'hb).name, z)) (Prod.ext rfl ?_)
  unfold RSOR.formBack
  dsimp only
  rw [hx0]
  dsimp only
  show (split geom (x0.extract 0 geom.headerLength
    ++ (RSOR.replyPacket nike cipher macS kdfS streamS geom q r m).1.extract geom.headerLength
      (RSOR.replyPacket nike cipher macS kdfS streamS geom q r m).1.size)).2 = _
  rw [hfirst, split_append_bytes geom _ _ hxs]

include hvalid hmactag h16 in
/-- **The exit relay under its own header.** With the sender's block for the unchanged payload
and a block without the zero tag for any other, the relay delivers the sender's message and
replies with one encryption under the SURB's payload key for the unchanged payload, and does
nothing for any other. -/
theorem lastRes_exit (q : RSOR.Request nike geom) (r : RSOR.Randomness nike geom) (u v : (Vector
    UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)))
    (hr : RSOR.Reliable nike cipher macS kdfS streamS geom q r) (hb : 0 < q.back.hops.length)
    (hbody : (RSOR.body nike macS kdfS streamS geom q r).size = geom.forwardPayloadLength)
    (hv : ¬ ((Util.Bytes.ofVector v).extract 0 geom.payloadTagLength).data.all (· == 0) = true) :
    (∀ y : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength)), stepOf geom (lastRes
        geom q.receiver (if y = u then Util.Bytes.toVecN
          (geom.payloadTagLength + geom.forwardPayloadLength)
          ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray)
            ++ RSOR.body nike macS kdfS streamS geom q r) else v))
        = if y = u then some (.deliver q.msg q.receiver) else none)
    ∧ ∀ (y : (Vector UInt8 (geom.payloadTagLength + geom.forwardPayloadLength))) (m : Msg geom),
        replyOf cipher geom m (lastRes geom q.receiver (if y = u then
          Util.Bytes.toVecN (geom.payloadTagLength + geom.forwardPayloadLength)
          ((⟨Array.replicate geom.payloadTagLength 0⟩ : ByteArray)
            ++ RSOR.body nike macS kdfS streamS geom q r) else v))
        = if y = u then some ((q.back.hops[0]'hb).name,
            ((RSOR.formBack nike cipher macS kdfS streamS geom q r m ⟨0, hb⟩).1,
              Util.Bytes.toVecN _ (RSOR.sealed cipher geom r.2.2.1 m)))
          else none := by
  have hz := KEMSphinx.RSOR.zeroTag_block geom (RSOR.body nike macS kdfS streamS geom q r) hbody
  have hz2 := hz.2
  rw [Util.Bytes.size_ofVector] at hz2
  refine ⟨fun y => ?_, fun y m => ?_⟩
  · by_cases hy : y = u
    · rw [ite_eq_left hy, ite_eq_left hy]
      unfold lastRes
      rw [ite_eq_left hz.1, hz2]
      exact congrArg (fun z => some (Protocols.RSOR.Step.deliver z q.receiver))
        (msgOf_body nike macS kdfS streamS geom q r)
    · rw [ite_eq_right hy, ite_eq_right hy]
      unfold lastRes
      rw [ite_eq_right hv]
      rfl
  · by_cases hy : y = u
    · rw [ite_eq_left hy, ite_eq_left hy]
      unfold lastRes
      rw [ite_eq_left hz.1, hz2]
      exact replyOf_body_enc nike cipher macS kdfS streamS geom hvalid hmactag h16 q r m hr hb
        default q.receiver
    · rw [ite_eq_right hy, ite_eq_right hy]
      unfold lastRes
      rw [ite_eq_right hv]
      rfl

end Final

end Cryptlib.Protocols.Sphinx.NIKESphinx
