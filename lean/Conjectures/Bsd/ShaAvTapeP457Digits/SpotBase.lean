import Conjectures.Bsd.ShaAvTapeP457Digits.OpCrt

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457Digits

open Filter Topology Function
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR

/-! ## LowAct tail, Bezout, and Spot (from Tape.{LowAct, Bezout, Spot}) -/

section LowActBezoutSpot
open Stage.Obj
variable {D : Script} (S : Square D) (q : Nat.Primes) {f g : D.R} {d a b v w : ℝ}

theorem sqLow_surjective (ha : a ≤ b) : Surjective (sqLow S q a b) := by
  intro x
  refine ⟨S.send 1 a b x, ?_⟩
  rw [← Hom.comp_apply, sqLow_left S q le_rfl ha]
  exact DFunLike.congr_fun (cab_send_one_self S.toCabinet a) x

theorem sqLowAct_eq (d : ℝ) (hf : Op.Good D.n f) (hw : d + Op.cost D.n f ≤ w) :
    sqLowAct S q d f = (sqLow S q d w).comp (S.send f d w) :=
  (sqLow_emit S q d hf hw).symm

theorem sqLowAct_one (d : ℝ) : sqLowAct S q d 1 = 1 := by
  rw [sqLowAct_eq S q d (op_good_one (n := D.n) (Fits.large D.S (n := D.n))).1 (script_wc_one le_rfl),
    sqLow_self, cab_send_one_self]
  rfl

theorem sqLowAct_add (d : ℝ) (hf : Op.Good D.n f) (hg : Op.Good D.n g) :
    sqLowAct S q d (f + g) = sqLowAct S q d f + sqLowAct S q d g := by
  let u := max (d + Op.cost D.n f) (d + Op.cost D.n g)
  rw [sqLowAct_eq S q d (op_good_add hf hg).1 (script_wc_add hf hg (le_max_left ..) (le_max_right ..)),
    cab_send_add S.toCabinet hf hg (le_max_left ..) (le_max_right ..), hom_comp_add,
    ← sqLowAct_eq S q d hf (le_max_left ..), ← sqLowAct_eq S q d hg (le_max_right ..)]

theorem sqLowAct_mul (d : ℝ) (hf : Op.Good D.n f) (hg : Op.Good D.n g) :
    sqLowAct S q d (f * g) = sqLowAct S q d f * sqLowAct S q d g := by
  rw [sqLowAct_eq S q d (op_good_mul hf hg).1 (script_wc_mul hf hg le_rfl le_rfl),
    cab_send_mul S.toCabinet hf hg le_rfl le_rfl, ← Hom.assoc, sqLow_send S q d hf le_rfl, Hom.assoc]
  rfl

theorem sqLowAct_zero (d : ℝ) : sqLowAct S q d 0 = 0 := by
  have hz := (op_good_zero (S := D.S) (K := D.K) (G := Gate) (n := D.n) (Fits.large D.S (n := D.n))).1
  have := (sqLowAct_add S q d hz hz).symm
  simpa using this

theorem sqLowAct_sub (d : ℝ) (hf : Op.Good D.n f) (hg : Op.Good D.n g) :
    sqLowAct S q d (f - g) = sqLowAct S q d f - sqLowAct S q d g := by
  rw [eq_sub_iff_add_eq, ← sqLowAct_add S q d (op_good_sub hf hg).1 hg, sub_add_cancel]

theorem sqLowAct_commute (d : ℝ) (hf : Op.Good D.n f) (hg : Op.Good D.n g) (h : Commute f g) :
    Commute (sqLowAct S q d f) (sqLowAct S q d g) := by
  rw [Commute, SemiconjBy, ← sqLowAct_mul S q d hf hg, h.eq, sqLowAct_mul S q d hg hf]

theorem sqLowAct_pow_zero (hd : 0 ≤ d) : sqLowAct S q d (scriptPow D q d) = 0 := by
  rw [sqLowAct_eq S q d (f := scriptPow D q d) (op_good_qpow (n := D.n) q hd).1 (script_wc_pow q hd le_rfl)]
  exact sqLow_right S q le_rfl

theorem sqLowAct_pow_long (hd : 0 ≤ d) (ha : d ≤ a) : sqLowAct S q d (scriptPow D q a) = 0 := by
  have hp : scriptPow D q a = scriptPow D q (a - d) * scriptPow D q d := by
    rw [← script_pow_add, sub_add_cancel]
  rw [hp, sqLowAct_mul S q d (f := scriptPow D q (a - d)) (g := scriptPow D q d)
    (op_good_qpow (n := D.n) q (sub_nonneg.mpr ha)).1 (op_good_qpow (n := D.n) q hd).1,
    sqLowAct_pow_zero S q hd, mul_zero]

theorem sqLow_low (ha : d ≤ a) (w : ℝ) :
    (sqLow S q d a).comp (sqLow S q a w) = sqLow S q d w := by
  rcases le_total d 0 with h | hd
  · exact Hom.ext fun _ => (cab_subsingleton_V S.toCabinet h).elim ..
  have hp := hd.trans ha
  refine sq_eq_radix S q hp (fun u hu hw => ?_) (fun u hu => ?_)
  · rw [Hom.assoc, sqLow_left S q hu hw, sqLow_prefix S q d hu, sqLow_prefix S q d hw]
  · rw [Hom.assoc, sqLow_right S q hu, hom_comp_zero,
      sqLow_send S q d (f := scriptPow D q a) (op_good_qpow (n := D.n) q hp).1 (script_wc_pow q hp hu),
      sqLowAct_pow_long S q hd ha, hom_zero_comp]

theorem sqLow_lowAct (ha : d ≤ a) (hf : Op.Good D.n f) :
    (sqLow S q d a).comp (sqLowAct S q a f) = (sqLowAct S q d f).comp (sqLow S q d a) := by
  rw [sqLowAct_eq S q a hf le_rfl, ← Hom.assoc, sqLow_low S q ha, sqLow_send S q d hf le_rfl]

theorem sqLowAct_pow (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : a + d = b) :
    sqLowAct S q b (scriptPow D q d) = (S.send (scriptPow D q d) a b).comp (sqLow S q a b) := by
  refine sq_eq_radix S q ha (fun u hu hw => ?_) (fun u hu => ?_)
  · have hv : u + d ≤ b := by linarith
    rw [Hom.assoc, sqLow_left S q hu hw,
      cab_send_comp_one S.toCabinet (f := scriptPow D q d) (op_good_qpow (n := D.n) q hd).1
        (script_wc_pow q hd hb.le) hu,
      ← sqLow_short S q hw,
      ← sqLow_send S q b (f := scriptPow D q d) (op_good_qpow (n := D.n) q hd).1 (script_wc_pow q hd hv),
      sqLow_self]
    rfl
  · have e : S.send (scriptPow D q a) u b =
        (sqLowAct S q b (scriptPow D q a)).comp (sqLow S q b u) := by
      rw [← sqLow_send S q b (f := scriptPow D q a) (op_good_qpow (n := D.n) q ha).1 (script_wc_pow q ha hu),
        sqLow_self]
      rfl
    rw [Hom.assoc, sqLow_right S q hu, hom_comp_zero, e, ← Hom.assoc]
    change (_ * _ : Hom (S.V b).obj (S.V b).obj).comp _ = _
    rw [← sqLowAct_mul S q b (f := scriptPow D q d) (g := scriptPow D q a) (op_good_qpow (n := D.n) q hd).1 (op_good_qpow (n := D.n) q ha).1,
      ← script_pow_add, add_comm d, hb, sqLowAct_pow_zero S q (by linarith), hom_zero_comp]

theorem sqLowAct_suffix (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : a + d = b) (hf : Op.Good D.n f) :
    (sqLowAct S q b f).comp (S.send (scriptPow D q d) a b) =
      (S.send (scriptPow D q d) a b).comp (sqLowAct S q a f) := by
  have hab : a ≤ b := by linarith
  have e := (sqLowAct_commute S q b hf (g := scriptPow D q d) (op_good_qpow (n := D.n) q hd).1
    (script_scalar_commute (script_scalar_pow D q d) f).symm).eq
  rw [sqLowAct_pow S q ha hd hb] at e
  change (sqLowAct S q b f).comp _ = Hom.comp _ _ at e
  rw [← Hom.assoc, Hom.assoc (S.send ..), sqLow_lowAct S q hab hf, ← Hom.assoc] at e
  apply Hom.ext; intro x
  obtain ⟨y, rfl⟩ := sqLow_surjective S q hab x
  exact DFunLike.congr_fun e y

theorem sq_low_pow_inverse {p q : Nat.Primes} (hp : p ≠ q) (d : ℝ) {e : ℝ} (he : 0 ≤ e) :
    ∃ g : D.R, Op.Good D.n g ∧ OpScalar g ∧ sqLowAct S p d (scriptPow D q e * g) = 1 := by
  rcases le_total d 0 with hd | hd
  · exact ⟨1, (op_good_one (n := D.n) (Fits.large D.S (n := D.n))).1, script_scalar_one D,
      Hom.ext fun _ => (cab_subsingleton_V S.toCabinet hd).elim ..⟩
  obtain ⟨g, h, b, hg, hs, hh, _⟩ := op_bezout_scalar (S := D.S) (K := D.K) (G := Gate) (n := D.n) hp hd he
  have k := sqLowAct_add S p d (op_good_mul (op_good_qpow (n := D.n) q he).1 hg).1
    (op_good_mul (op_good_qpow (n := D.n) p hd).1 hh).1
  have hz : sqLowAct S p d (scriptPow D p d * h) = 0 := by
    rw [sqLowAct_mul S p d (f := scriptPow D p d) (op_good_qpow (n := D.n) p hd).1 hh,
      sqLowAct_pow_zero S p hd, zero_mul]
  rw [b, sqLowAct_one, show Op.qpow D.n p d * h = scriptPow D p d * h from rfl, hz, add_zero] at k
  exact ⟨g, hg, hs, k.symm⟩

theorem sq_low_separate {p q : Nat.Primes} (hp : p ≠ q) (d e : ℝ) :
    ∃ g : D.R, Op.Good D.n g ∧ OpScalar g ∧ sqLowAct S p d g = 1 ∧ sqLowAct S q e g = 0 := by
  rcases le_total e 0 with he | he
  · exact ⟨1, (op_good_one (n := D.n) (Fits.large D.S (n := D.n))).1, script_scalar_one D,
      sqLowAct_one S p d, Hom.ext fun _ => (cab_subsingleton_V S.toCabinet he).elim ..⟩
  obtain ⟨g, hg, hs, b⟩ := sq_low_pow_inverse S hp d he
  refine ⟨_, (op_good_mul (op_good_qpow (n := D.n) q he).1 hg).1,
    script_scalar_mul (script_scalar_pow D q e) hs, b, ?_⟩
  change sqLowAct S q e (scriptPow D q e * g) = 0
  rw [sqLowAct_mul S q e (f := scriptPow D q e) (op_good_qpow (n := D.n) q he).1 hg, sqLowAct_pow_zero S q he, zero_mul]

/-! ### Place splitting (from Tape.Spot) -/

theorem script_exists_spotOp (D : Script) {p : Nat.Primes} (v : VPlace D.K p) (d : ℝ) :
    ∃ f : D.R, Op.Good D.n f ∧ OpScalar f ∧ Op.DivAt D.n (VPlaceRep v) d (1 - f) ∧
      ∀ w : VPlace D.K p, w ≠ v → Op.DivAt D.n (VPlaceRep w) d f := by
  have hd : d ≤ max d 0 := le_max_left ..
  obtain ⟨f, hs, hf, _, l, r⟩ := op_crt_one (S := D.S) (K := D.K) (G := Gate) (n := D.n) (VPlaceRep v) (le_max_right d 0)
  exact ⟨f, hf, hs, op_divAt_mono l hd,
    fun w h => op_divAt_mono (r (VPlaceRep w) (by simpa [vplace_mk_rep])) hd⟩

def scriptSpotOp (D : Script) {p : Nat.Primes} (v : VPlace D.K p) (d : ℝ) : D.R :=
  (script_exists_spotOp D v d).choose

theorem script_spotGood {p : Nat.Primes} (v : VPlace D.K p) (d : ℝ) :
    Op.Good D.n (scriptSpotOp D v d) := (script_exists_spotOp D v d).choose_spec.1

theorem script_spotScalar {p : Nat.Primes} (v : VPlace D.K p) (d : ℝ) :
    OpScalar (scriptSpotOp D v d) := (script_exists_spotOp D v d).choose_spec.2.1

theorem script_spotHere {p : Nat.Primes} (v : VPlace D.K p) (d : ℝ) :
    Op.DivAt D.n (VPlaceRep v) d (1 - scriptSpotOp D v d) := (script_exists_spotOp D v d).choose_spec.2.2.1

theorem script_spotElse {p : Nat.Primes} {v w : VPlace D.K p} (d : ℝ) (h : w ≠ v) :
    Op.DivAt D.n (VPlaceRep w) d (scriptSpotOp D v d) := (script_exists_spotOp D v d).choose_spec.2.2.2 w h

theorem sq_lowAct_divAt {p : Nat.Primes} (hf : Op.Good D.n f)
    (h : ∀ v : VPlace D.K p, Op.DivAt D.n (VPlaceRep v) d f) :
    sqLowAct S p d f = 0 := by
  rcases le_total d 0 with hd | hd
  · exact Hom.ext fun _ => (cab_subsingleton_V S.toCabinet hd).elim ..
  have hg : (Op.qpow D.n p (-d) * f).Good D.n :=
    (op_div_good hf (fun w => op_divAt_congr (h (VPlace.mk w)) (vplace_mk_rep _))
      (le_max_left 0 (Op.cost D.n f - d))
      (by linarith [le_max_right (0 : ℝ) (Op.cost D.n f - d)])).1
  have e := sqLowAct_mul S p d (f := scriptPow D p d) (op_good_qpow (n := D.n) p hd).1 hg
  have k : scriptPow D p d * (Op.qpow D.n p (-d) * f) = f := op_qpow_left_neg' D.n p d f
  change sqLowAct S p d (scriptPow D p d * (Op.qpow D.n p (-d) * f)) = _ at e
  rw [k, sqLowAct_pow_zero S p hd, zero_mul] at e
  exact e

theorem sq_lowAct_congr {p : Nat.Primes} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    (h : ∀ v : VPlace D.K p, Op.DivAt D.n (VPlaceRep v) d (f - g)) :
    sqLowAct S p d f = sqLowAct S p d g := by
  rw [← sub_eq_zero, ← sqLowAct_sub S p d hf hg, sq_lowAct_divAt S (op_good_sub hf hg).1 h]

theorem sq_lowAct_sum (p : Nat.Primes) (d : ℝ) {ι : Type*} {s : Finset ι} {F : ι → D.R}
    (h : ∀ i ∈ s, Op.Good D.n (F i)) :
    sqLowAct S p d (∑ i ∈ s, F i) = ∑ i ∈ s, sqLowAct S p d (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sqLowAct_zero]
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, sqLowAct_add S p d h.1 (op_good_sum h.2), ih h.2, Finset.sum_insert hi]

def sqSpot {p : Nat.Primes} (v : VPlace D.K p) (d : ℝ) : Hom (S.V d).obj (S.V d).obj :=
  sqLowAct S p d (scriptSpotOp D v d)

theorem sq_spot_commute {p : Nat.Primes} (v : VPlace D.K p) (d : ℝ) (hf : Op.Good D.n f) :
    Commute (sqSpot S v d) (sqLowAct S p d f) :=
  sqLowAct_commute S p d (script_spotGood v d) hf
    (script_scalar_commute (script_spotScalar v d) f)

theorem sq_spot_zero {p : Nat.Primes} (v : VPlace D.K p) (hf : Op.Good D.n f)
    (hv : Op.DivAt D.n (VPlaceRep v) d f) :
    sqSpot S v d * sqLowAct S p d f = 0 := by
  rw [sqSpot, ← sqLowAct_mul S p d (script_spotGood v d) hf]
  refine sq_lowAct_divAt S (op_good_mul (script_spotGood v d) hf).1 fun w => ?_
  by_cases e : w = v
  · subst w; exact op_divAt_mul_left hv (op_integralAt_of_integral _ (script_spotGood v d).integral)
  · exact op_divAt_mul_right (script_spotElse d e) (op_integralAt_of_integral _ hf.integral)

theorem sq_spot_congr {p : Nat.Primes} (v : VPlace D.K p) (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    (hv : Op.DivAt D.n (VPlaceRep v) d (f - g)) :
    sqSpot S v d * sqLowAct S p d f = sqSpot S v d * sqLowAct S p d g := by
  rw [← sub_eq_zero, ← mul_sub, ← sqLowAct_sub S p d hf hg,
    sq_spot_zero S v (op_good_sub hf hg).1 hv]

theorem sq_spot_sq {p : Nat.Primes} (v : VPlace D.K p) (d : ℝ) :
    sqSpot S v d * sqSpot S v d = sqSpot S v d := by
  simpa [sqSpot, sqLowAct_one] using
    (sq_spot_congr S v (op_good_one (n := D.n) (Fits.large D.S (n := D.n))).1 (script_spotGood v d)
      (script_spotHere v d)).symm

theorem sq_ortho_spot (p : Nat.Primes) (d : ℝ) :
    Conjectures.Bsd.ShaAvImpossibleV1.Ortho (fun v : VPlace D.K p => sqSpot S v d) where
  sq v := sq_spot_sq S v d
  mul {v w} h := sq_spot_zero S v (script_spotGood w d) (script_spotElse d h)

theorem sq_sum_spot (p : Nat.Primes) (d : ℝ) :
    ∑ v : VPlace D.K p, sqSpot S v d = 1 := by
  classical
  have h (v : VPlace D.K p) (_ : v ∈ Finset.univ) := script_spotGood v d
  unfold sqSpot
  rw [← sq_lowAct_sum S p d h, ← sqLowAct_one S p d]
  refine (sq_lowAct_congr S (op_good_one (n := D.n) (Fits.large D.S (n := D.n))).1 (op_good_sum h) fun v => ?_).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← sub_sub]
  exact op_divAt_sub (script_spotHere v d)
    (op_divAt_sum fun w hw => script_spotElse d (Finset.mem_erase.mp hw).1.symm)

theorem sq_lowAct_eq_spot {p : Nat.Primes} (v : VPlace D.K p) (hf : Op.Good D.n f)
    (hv : Op.DivAt D.n (VPlaceRep v) d (1 - f))
    (he : ∀ w : VPlace D.K p, w ≠ v → Op.DivAt D.n (VPlaceRep w) d f) :
    sqLowAct S p d f = sqSpot S v d := by
  refine sq_lowAct_congr S hf (script_spotGood v d) fun w => ?_
  by_cases e : w = v
  · subst w
    simpa [sub_sub_sub_cancel_left] using op_divAt_sub (script_spotHere v d) hv
  · exact op_divAt_sub (he w e) (script_spotElse d e)

theorem sq_spot_long {p : Nat.Primes} (v : VPlace D.K p) {e : ℝ} (h : d ≤ e) :
    sqLowAct S p d (scriptSpotOp D v e) = sqSpot S v d :=
  sq_lowAct_eq_spot S v (script_spotGood v e) (op_divAt_mono (script_spotHere v e) h)
    (fun _ k => op_divAt_mono (script_spotElse e k) h)

theorem sq_low_spot {p : Nat.Primes} (v : VPlace D.K p) {e : ℝ} (h : d ≤ e) :
    (sqLow S p d e).comp (sqSpot S v e) = (sqSpot S v d).comp (sqLow S p d e) := by
  rw [sqSpot, sqLow_lowAct S p h (script_spotGood v e), sq_spot_long S v h]

end LowActBezoutSpot

end Conjectures.Bsd.ShaAvTapeP457Digits
