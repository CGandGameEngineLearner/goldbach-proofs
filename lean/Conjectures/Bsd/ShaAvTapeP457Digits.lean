import Conjectures.Bsd.ShaAvTapeP457Digits.DigitsCore

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvTapeV1
open Conjectures.Bsd.ShaAvTapeP457Digits

private theorem shaAvTapeP457Digits_sqLowAct_integral {D : Script} (S : Square D) (q : Nat.Primes) (d : ℝ)
    {f : D.R} (hf : Op.Good D.n f) :
    (S.V d).Fee (S.V d) (sqLowAct S q d f) 0 := by
  have hc := WC.Bundle.Fee.comp (sqLow_integral S q d (d + Op.cost D.n f))
    (S.send_integral hf (le_refl (d + Op.cost D.n f)))
  rw [add_zero] at hc
  exact hc

theorem Conjectures.Bsd.ShaAvTapeP457Digits : Conjectures.Bsd.ShaAvTapeV1.BlockTape4Digits :=
  ⟨fun {D} S t hr hsat =>
    ⟨sqLow S, sqLowAct S,
      { digit_self := fun q d => sqLow_self S q d
        digit_ker := fun q _ hd w => sqLow_ker S q hd w
        digit_prefix := fun q d _ _ hw => sqLow_prefix S q d hw
        digit_integral := fun q d w => sqLow_integral S q d w
        digAct_integral := fun q d _ hf => shaAvTapeP457Digits_sqLowAct_integral S q d hf
        digit_act := fun q d _ hf _ _ hw => sqLow_send S q d hf hw
        read_sat := fun q d _ hX => t_read_eq_sample t hr hsat q d hX
        len_read := fun q d hd X hX => by
          have h := t_len_read_any t hr hsat q d hX
          rw [max_eq_left hd] at h
          exact h
        deg_read := fun q d _ hX => t_neutral_read' t hr hsat q d hX
        read_mono := fun q d _ _ hX hY h => t_read_mono' t hr hsat q d hX hY h
        read_map := fun q d _ hf _ _ hX hY h => t_lowAct_read t hr hsat q d hf hX hY h
        len_digAct_map_read_crt := fun {X} hX {p} {v} {d} hd {f} hf hsc h he => by
          have h1 := t_len_spot_read t hr hsat (VPlace.mk v) hd (subset_closure hX)
          have h2 := sq_lowAct_eq_spot S (VPlace.mk v) hf
            (op_divAt_congr h (by simp))
            (fun w hw => he (VPlaceRep w) (by simpa [vplace_mk_rep] using hw))
          exact (congrArg (fun g : Stage.Obj.Hom (S.V d).obj (S.V d).obj =>
            len (g.map ({ t with digit := sqLow S, digAct := sqLowAct S }.read p d X))) h2).trans h1
        read_cheap := fun q d _ hX => t_read_cheap' t hr hsat q d hX
        read_rebate := fun s _ hf _ _ hX hY d => t_rebate t hr hsat s hf hX hY d }⟩⟩
