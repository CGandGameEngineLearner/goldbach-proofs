import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Plates
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.WebGeometry

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.Moment.Fair -/
noncomputable section FromC02MomentFair

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Moment.Desk

open Filter
open scoped Topology

variable {X Y : Plate} {D : Desk X Y}
variable {x x' a : X} {y y' : Y} {J J' K K' : ℝ}

lemma exp_q_div (h : 0 < D.R x y J) (hJ : 0 < J) :
    Real.exp (D.q x y J / J) = D.R x y J := by
  rw [q, mul_div_cancel_left₀ _ hJ.ne', Real.exp_log h]

lemma q_le_T (h : 0 < D.R x y J) (hJ : 0 < J) :
    D.q x y J ≤ D.T x y J :=
  mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hJ.le

lemma Align.R_eq (p : D.Align x y) (hJ : 0 < J) : D.R x y J = 1 := by
  rw [R, p.eq_one hJ, ENNReal.toReal_one]

lemma Align.T_eq (p : D.Align x y) (hJ : 0 < J) : D.T x y J = 0 := by
  rw [T, p.R_eq hJ, sub_self, mul_zero]

private lemma exp_tangent (u v : ℝ) : Real.exp v * (u - v + 1) ≤ Real.exp u :=
  (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq <| by
    rw [← Real.exp_add, add_sub_cancel]

private lemma exp_tangent_scaled {u v : ℝ} (hJ : 0 ≤ J) (h : J ≤ J') (huv : J' * v ≤ J * u) :
    J' * (Real.exp v - 1) ≤ J * (Real.exp u - 1) := by
  have h₂ := exp_tangent 0 v
  rw [Real.exp_zero] at h₂
  linear_combination
    mul_le_mul_of_nonneg_left (exp_tangent u v) hJ +
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h) +
    mul_le_mul_of_nonneg_left huv (Real.exp_pos v).le

lemma Good.control (hx : D.Good x) : ∀ᶠ k in atTop, D.Control k x := by
  obtain ⟨a,b,l,p⟩ := hx.lower
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (D.R x Y.o (1/2)),
      eventually_ge_atTop (D.R X.o b (1/2))] with k h₁ h₂ h₃
  exact ⟨h₁, hx.fair, h₂, a, b, l, p, h₃⟩

lemma Good.up (hx : D.Good x) (hx' : D.Fair x') (h : x ≤ x') : D.Good x' := by
  obtain ⟨a,b,l,p⟩ := hx.lower
  exact ⟨hx', a, b, l.trans h, p⟩

lemma Align.control (p : D.Align x y) (hK : 1 ≤ K)
    (hx : D.R x Y.o (1/2) ≤ K) (hy : D.R X.o y (1/2) ≤ K) : D.Control K x :=
  ⟨hK, p.left, hx, x, y, le_rfl, p, hy⟩

lemma Control.pos (hx : D.Control K x) : 0 < K := lt_of_lt_of_le zero_lt_one hx.one

lemma Control.mono (hx : D.Control K x) (h : K ≤ K') : D.Control K' x := by
  obtain ⟨a,b,l,p,bound⟩ := hx.lower
  exact ⟨hx.one.trans h, hx.fair, hx.le.trans h, a, b, l, p, bound.trans h⟩

variable [D.Laws]

lemma Fair.anti (hx : D.Fair x) (hy : D.rev.Fair y) (hJ : 0 < J) (h : J ≤ J') {t : ℝ}
    (ht : D.R x y J ≤ Real.exp (t / J)) : D.R x y J' ≤ Real.exp (t / J') :=
  ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le <|
    Laws.anti hJ h <| (ENNReal.le_ofReal_iff_toReal_le (hx.finite hy hJ)
      (Real.exp_pos _).le).mpr ht

lemma Fair.pos (hx : D.Fair x) (hy : D.rev.Fair y) (hJ : 0 < J) (h : J ≤ J')
    (hp : 0 < D.R x y J') : 0 < D.R x y J := by
  by_contra! hn
  have hu := hx.anti hy hJ h (t := D.q x y J' - 1) (hn.trans (Real.exp_pos _).le)
  rw [← exp_q_div hp (hJ.trans_le h), Real.exp_le_exp,
    div_le_div_iff_of_pos_right (hJ.trans_le h)] at hu
  exact (sub_lt_self _ zero_lt_one).not_ge hu

lemma Fair.q_anti (hx : D.Fair x) (hy : D.rev.Fair y) (hJ : 0 < J) (h : J ≤ J')
    (hp : 0 < D.R x y J') : D.q x y J' ≤ D.q x y J := by
  have hu := hx.anti hy hJ h (exp_q_div (hx.pos hy hJ h hp) hJ).ge
  rw [← exp_q_div hp (hJ.trans_le h), Real.exp_le_exp,
    div_le_div_iff_of_pos_right (hJ.trans_le h)] at hu
  exact hu

lemma Fair.T_anti (hx : D.Fair x) (hy : D.rev.Fair y) (hJ : 0 < J) (h : J ≤ J') :
    D.T x y J' ≤ D.T x y J := by
  unfold T
  rcases (R_nonneg D x y J').eq_or_lt with he|hp
  · rw [← he]
    exact (mul_le_mul_of_nonpos_right h (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub (D.R_nonneg ..) le_rfl) hJ.le)
  rw [← Real.exp_log hp, ← Real.exp_log (hx.pos hy hJ h hp)]
  exact exp_tangent_scaled hJ.le h (hx.q_anti hy hJ h hp)

lemma Fair.sup (hx : D.Fair x) (hx' : D.Fair x') : D.Fair (x ⊔ x') :=
  fun _ hJ => ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx hJ, hx' hJ⟩)
    (Laws.sub_left hJ ..)

lemma Good.sup_fair (hx : D.Good x) (hx' : D.Fair x') : D.Good (x ⊔ x') :=
  hx.up (hx.fair.sup hx') le_sup_left

lemma Good.sup (hx : D.Good x) (hx' : D.Good x') : D.Good (x ⊔ x') :=
  hx.sup_fair hx'.fair

lemma Fair.lift (hx : D.Fair x) (t : ℝ) : D.Fair (X.lift x t) := by
  intro J hJ
  rw [Laws.lift_left hJ]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hx hJ)

lemma Align.lift (p : D.Align x y) (t : ℝ) : D.Align (X.lift x t) (Y.lift y (-t)) := by
  refine ⟨p.left.lift _, p.right.lift _, fun _ hJ => ?_⟩
  rw [Laws.lift_left hJ, Laws.lift_right hJ, p.eq_one hJ, mul_one,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]

lemma Good.lift (hx : D.Good x) (t : ℝ) : D.Good (X.lift x t) := by
  obtain ⟨a,b,h,p⟩ := hx.lower
  exact ⟨hx.fair.lift _, _, _, X.mono_lift t h, p.lift t⟩

lemma R_lift_left (D : Desk X Y) [D.Laws] (hJ : 0 < J) (x y t) :
    D.R (X.lift x t) y J = Real.exp (t / J) * D.R x y J := by
  rw [R, Laws.lift_left hJ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rfl

lemma R_lift_right (D : Desk X Y) [D.Laws] (hJ : 0 < J) (x y t) :
    D.R x (Y.lift y t) J = Real.exp (t / J) * D.R x y J :=
  D.rev.R_lift_left hJ y x t

lemma Fair.R_mono (hx' : D.Fair x') (hy' : D.rev.Fair y') (hJ : 0 < J)
    (hx : x ≤ x') (hy : y ≤ y') : D.R x y J ≤ D.R x' y' J :=
  ENNReal.toReal_mono (hx'.finite hy' hJ) (Laws.mono hJ hx hy)

lemma Fair.T_mono (hx' : D.Fair x') (hy' : D.rev.Fair y') (hJ : 0 < J)
    (hx : x ≤ x') (hy : y ≤ y') : D.T x y J ≤ D.T x' y' J :=
  mul_le_mul_of_nonneg_left (sub_le_sub (hx'.R_mono hy' hJ hx hy) le_rfl) hJ.le

lemma Fair.half (hx : D.Fair x) (hy : D.rev.Fair y) (hJ : 0 < J) :
    D.R x y J ≤ max (D.R x Y.o (J/2)) (D.R X.o y (J/2)) :=
  (le_max_iff.mp (Laws.half (D := D) hJ x y)).elim
    (fun h => le_max_of_le_left (ENNReal.toReal_mono (hx (half_pos hJ)) h))
    (fun h => le_max_of_le_right (ENNReal.toReal_mono (hy (half_pos hJ)) h))

lemma Fair.sub_left (hx : D.Fair x) (hx' : D.Fair x') (hy : D.rev.Fair y) (hJ : 0 < J) :
    D.R (x ⊔ x') y J ≤ D.R x y J + D.R x' y J := by
  unfold R
  rw [← ENNReal.toReal_add (hx.finite hy hJ) (hx'.finite hy hJ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx.finite hy hJ, hx'.finite hy hJ⟩)
    (Laws.sub_left hJ ..)

lemma Fair.sub_right (hx : D.Fair x) (hy : D.rev.Fair y) (hy' : D.rev.Fair y') (hJ : 0 < J) :
    D.R x (y ⊔ y') J ≤ D.R x y J + D.R x y' J :=
  hy.sub_left hy' hx hJ

private lemma toReal_add_le {a b c d : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hc : c ≠ ⊤) (hd : d ≠ ⊤) (h : a + b ≤ c + d) :
    a.toReal + b.toReal ≤ c.toReal + d.toReal := by
  rw [← ENNReal.toReal_add ha hb, ← ENNReal.toReal_add hc hd]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hc,hd⟩) h

lemma Fair.dim (hx' : D.Fair x') (ha : D.Fair a) (hy : D.rev.Fair y) (hJ : 0 < J)
    (hx : x ≤ x') :
    D.R (x' ⊔ a) y J - D.R x' y J ≤ D.R (x ⊔ a) y J - D.R x y J :=
  sub_le_sub_iff.mpr <| toReal_add_le
    ((hx'.sup ha).finite hy hJ) ((hx'.down hx).finite hy hJ)
    (((hx'.down hx).sup ha).finite hy hJ) (hx'.finite hy hJ)
    (Laws.dim_left hJ hx ..)

lemma Fair.super (hx' : D.Fair x') (hy' : D.rev.Fair y') (hJ : 0 < J)
    (hx : x ≤ x') (hy : y ≤ y') :
    D.R x y' J + D.R x' y J ≤ D.R x y J + D.R x' y' J :=
  toReal_add_le ((hx'.down hx).finite hy' hJ) (hx'.finite (hy'.down hy) hJ)
    ((hx'.down hx).finite (hy'.down hy) hJ) (hx'.finite hy' hJ)
    (Laws.super hJ hx hy)

lemma Fair.cross (hx' : D.Fair x') (hy' : D.rev.Fair y') (hJ : 0 < J)
    (hx : x ≤ x') (hy : y ≤ y') :
    D.R x' y J - D.R x y J ≤ D.R x' y' J - D.R x y' J := by
  linear_combination hx'.super hy' hJ hx hy

lemma control_o (D : Desk X Y) [D.Laws] (hK : 1 ≤ K) : D.Control K X.o :=
  D.align_o.control hK
    ((D.align_o.R_eq (by norm_num)).trans_le hK)
    ((D.align_o.R_eq (by norm_num)).trans_le hK)

lemma Control.sup (hx : D.Control K x) (hx' : D.Control K' x') :
    D.Control (K + K') (x ⊔ x') := by
  obtain ⟨a,b,l,p,h⟩ := hx.lower
  have hK := le_add_of_nonneg_right (a := K) hx'.pos.le
  exact ⟨hx.one.trans hK, hx.fair.sup hx'.fair,
    (hx.fair.sub_left hx'.fair D.rev.fair_o (by norm_num)).trans (add_le_add hx.le hx'.le),
    a, b, le_sup_of_le_left l, p, h.trans hK⟩

lemma Control.le_one (hx : D.Control K x) (hy : D.rev.Control K y) :
    D.R x y 1 ≤ K :=
  (hx.fair.half hy.fair zero_lt_one).trans (max_le hx.le hy.le)

lemma Control.pair (hx : D.Control K x) :
    ∃ x₀ y, x₀ ≤ x ∧ D.Align x₀ y ∧ D.Control K x₀ ∧ D.rev.Control K y := by
  obtain ⟨x₀,y,l,p,h⟩ := hx.lower
  have h₀ := (hx.fair.R_mono D.rev.fair_o (by norm_num : (0:ℝ) < 1/2) l le_rfl).trans hx.le
  exact ⟨x₀,y,l,p,p.control hx.one h₀ h,p.rev.control hx.one h h₀⟩

end Conjectures.Bsd.BookModel.Moment.Desk

namespace Conjectures.Bsd.BookModel.Moment

def Plate.path (X : Plate) (x a : X) (t : ℝ) : X :=
  x ⊔ X.lift a (-t)

lemma Plate.le_path (X : Plate) (x a : X) (t : ℝ) : x ≤ X.path x a t := le_sup_left

lemma Plate.path_zero (X : Plate) (x a : X) : X.path x a 0 = x ⊔ a := by
  rw [path, neg_zero, X.lift_zero]

lemma Plate.path_anti (X : Plate) (x a : X) : Antitone (X.path x a) :=
  fun _ _ h => sup_le_sup le_rfl (X.lift_mono _ (neg_le_neg h))

lemma Plate.path_shift (X : Plate) (x a : X) (t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    X.path x a t ≤ X.lift (X.path x a (t+h)) h := by
  rw [path, path, X.lift_sup, X.lift_lift, neg_add_rev, add_comm (-h), add_assoc, neg_add_cancel, add_zero]
  exact sup_le_sup ((X.lift_zero x).symm.trans_le (X.lift_mono x hh)) le_rfl

namespace Desk

variable {X Y : Plate} {D : Desk X Y} [D.Laws] {x x' a : X} {y : Y} {K t J : ℝ}

lemma Fair.path (hx : D.Fair x) (ha : D.Fair a) (t : ℝ) : D.Fair (X.path x a t) :=
  hx.sup (ha.lift _)

lemma Good.path (hx : D.Good x) (ha : D.Good a) (t : ℝ) : D.Good (X.path x a t) :=
  hx.sup (ha.lift _)

lemma Fair.sub_path (hx : D.Fair x) (ha : D.Fair a) (hy : D.rev.Fair y)
    (hJ : 0 < J) (t : ℝ) :
    D.R (X.path x a t) y J ≤ D.R x y J + Real.exp (-t / J) * D.R a y J := by
  rw [← R_lift_left _ hJ]
  exact hx.sub_left (ha.lift _) hy hJ

lemma Fair.path_one (hx : D.Fair x) (ha : D.Fair a) (hy : D.rev.Fair y)
    (t : ℝ) (hk : D.R a y 1 ≤ K) :
    D.R (X.path x a t) y 1 ≤ D.R x y 1 + K * Real.exp (-t) := by
  refine (hx.sub_path ha hy zero_lt_one t).trans ?_
  rw [div_one, mul_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le)

private lemma control_dbl_path (hx : D.Control K x) (ha : D.Control K a)
    {z : Y} (hz : D.rev.Control K z) (hy : D.rev.Control K y)
    (p : D.Align x z) (ht : 0 ≤ t) :
    D.T (X.path x a t) (Y.path z y t) 1 ≤ 3*K * Real.exp (-t) := by
  let b := Y.path z y t
  have hxz : D.R x z 1 = 1 := p.R_eq zero_lt_one
  have hb (a : X) (ha : D.Control K a) :
      D.R a b 1 ≤ D.R a z 1 + K * Real.exp (-t) :=
    hz.fair.path_one hy.fair ha.fair t (ha.le_one hy)
  have hb' : D.R a b 1 ≤ K+K :=
    (hb a ha).trans (add_le_add (ha.le_one hz) (mul_le_of_le_one_right hx.pos.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))))
  have h := hx.fair.path_one ha.fair (hz.fair.path hy.fair t) t hb'
  change D.T _ b 1 ≤ _
  change D.R _ b 1 ≤ _ at h
  rw [T, one_mul]
  linear_combination h + hb x hx + hxz

lemma Control.path_bound (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (ht : 0 ≤ t) (hJ : 2 ≤ J) :
    D.T (X.path x a t) y J - D.T x y J ≤ 3*K * Real.exp (-t/2) := by
  obtain ⟨c,z,l,p,hc,hz⟩ := hx.pair
  have hJ₁ : 1 ≤ J := one_le_two.trans hJ
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ₁
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-t/J))
  calc
    _ = J * (D.R (X.path x a t) (Y.lift y (-t)) J - D.R x (Y.lift y (-t)) J) := by
      rw [R_lift_right _ hJ₀, R_lift_right _ hJ₀, T, T]
      ring
    _ ≤ J * (D.R (X.path c a t) (Y.path z y t) J - D.R c (Y.path z y t) J) := by
      apply mul_le_mul_of_nonneg_left _ hJ₀.le
      exact (hx.fair.dim (ha.fair.lift (-t)) (hy.fair.lift _) hJ₀ l).trans
        ((hc.fair.path ha.fair t).cross (hz.fair.path hy.fair t) hJ₀
          (X.le_path ..) le_sup_right)
    _ ≤ D.T (X.path c a t) (Y.path z y t) J :=
      mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ((p.R_eq hJ₀).ge.trans
        (hc.fair.R_mono (hz.fair.path hy.fair t) hJ₀ le_rfl (Y.le_path ..)))) hJ₀.le
    _ ≤ 3*K * Real.exp (-t) :=
      ((hc.fair.path ha.fair t).T_anti (hz.fair.path hy.fair t) zero_lt_one hJ₁).trans
        (control_dbl_path hc ha hz hy p ht)
    _ ≤ Real.exp (-t/J) * (3*K * Real.exp (-t/2)) := by
      rw [mul_left_comm, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hx.pos.le)
      rw [Real.exp_le_exp, ← sub_le_iff_le_add, le_div_iff₀ hJ₀]
      linear_combination mul_nonneg ht (sub_nonneg.mpr hJ) / 2

lemma Control.T_sub (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hJ : 2 ≤ J) :
    D.T a y J - D.T x y J ≤ 3*K := by
  have h := hx.path_bound ha hy le_rfl hJ
  rw [X.path_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at h
  exact (sub_le_sub ((hx.fair.sup ha.fair).T_mono hy.fair
    (zero_lt_two.trans_le hJ) le_sup_right le_rfl) le_rfl).trans h

lemma Control.abs_T_le (hx : D.Control K x) (hy : D.rev.Control K y) (hJ : 2 ≤ J) :
    |D.T x y J| ≤ 6*K := by
  have h₁ := D.control_o hx.one
  have h₂ := D.rev.control_o hx.one
  have hlo := hy.T_sub h₂ h₁ hJ
  have hhi := h₂.T_sub hy h₁ hJ
  rw [rev_T, rev_T] at hlo hhi
  have hz := D.align_o.T_eq (zero_lt_two.trans_le hJ)
  apply abs_le.mpr
  constructor
  · linear_combination hx.T_sub h₁ hy hJ + hlo - hz
  · linear_combination h₁.T_sub hx hy hJ + hhi + hz

lemma Control.lo (hx : D.Control K x) (hy : D.rev.Control K y) (hJ : 0 < J) :
    -(6*K) ≤ D.T x y J :=
  (abs_le.mp (hx.abs_T_le hy (le_max_left 2 J))).1.trans
    (hx.fair.T_anti hy.fair hJ (le_max_right ..))

open Filter
open scoped Topology

lemma Good.exists_lim (hx : D.Good x) (hy : D.rev.Good y) :
    ∃ l, Tendsto (D.T x y) atTop (𝓝 l) := by
  obtain ⟨K,hxK,hyK⟩ := (hx.control.and hy.control).exists
  let f : Set.Ioi (0:ℝ) → ℝ := fun J => D.T x y J
  have hb : BddBelow (Set.range f) := ⟨_, by rintro _ ⟨J,rfl⟩; exact hxK.lo hyK J.2⟩
  refine ⟨iInf f, tendsto_order.mpr ⟨fun b h => ?_, fun b h => ?_⟩⟩
  · exact (eventually_gt_atTop 0).mono fun J hJ => h.trans_le (ciInf_le hb ⟨J,hJ⟩)
  · obtain ⟨J,hJ⟩ := exists_lt_of_ciInf_lt h
    exact (eventually_ge_atTop J.val).mono fun _ hj =>
      (hx.fair.T_anti hy.fair J.2 hj).trans_lt hJ

lemma Good.T_v (hx : D.Good x) : Tendsto (D.T x Y.o) atTop (𝓝 (D.v x)) := by
  obtain ⟨l,h⟩ := hx.exists_lim D.rev.good_o
  rw [v,h.limUnder_eq]
  exact h

lemma Good.R_lim (hx : D.Good x) (hy : D.rev.Good y) :
    Tendsto (D.R x y) atTop (𝓝 1) := by
  obtain ⟨_,h⟩ := hx.exists_lim hy
  rw [← zero_add (1:ℝ)]
  exact ((h.div_atTop tendsto_id).add_const 1).congr'
    ((eventually_gt_atTop 0).mono fun J hJ => by
      rw [T, id_eq, mul_div_cancel_left₀ _ hJ.ne', sub_add_cancel])

lemma Good.R_pos (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    0 < D.R x y J := by
  obtain ⟨_,h₁,h₂⟩ := ((eventually_ge_atTop J).and
    ((hx.R_lim hy).eventually (lt_mem_nhds zero_lt_one))).exists
  exact hx.fair.pos hy.fair hJ h₁ h₂

lemma Good.q_anti (hx : D.Good x) (hy : D.rev.Good y) {J'} (hJ : 0 < J) (h : J ≤ J') :
    D.q x y J' ≤ D.q x y J :=
  hx.fair.q_anti hy.fair hJ h (hx.R_pos hy (hJ.trans_le h))

lemma Good.q_le_T (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    D.q x y J ≤ D.T x y J :=
  Desk.q_le_T (hx.R_pos hy hJ) hJ

lemma Good.exp_q (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    Real.exp (D.q x y J / J) = D.R x y J :=
  Desk.exp_q_div (hx.R_pos hy hJ) hJ

lemma Good.q_of_lim (hx : D.Good x) (hy : D.rev.Good y)
    {l} (h : Tendsto (D.T x y) atTop (𝓝 l)) :
    Tendsto (D.q x y) atTop (𝓝 l) := by
  have h₁ := h.div (hx.R_lim hy) one_ne_zero
  rw [div_one] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h ?_
    ((eventually_gt_atTop 0).mono fun _ => hx.q_le_T hy)
  filter_upwards [eventually_gt_atTop 0] with J hJ
  have hp := hx.R_pos hy hJ
  change D.T x y J / _ ≤ _
  rw [T, mul_div_assoc, sub_div, div_self hp.ne', one_div]
  exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hJ.le

lemma Good.q_v (hx : D.Good x) : Tendsto (D.q x Y.o) atTop (𝓝 (D.v x)) :=
  hx.q_of_lim D.rev.good_o hx.T_v

lemma v_o (D : Desk X Y) [D.Laws] : D.v X.o = 0 :=
  tendsto_nhds_unique D.good_o.T_v
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ h => (D.align_o.T_eq h).symm))

lemma Good.v_mono (hx : D.Good x) (hx' : D.Good x') (h : x ≤ x') :
    D.v x ≤ D.v x' :=
  le_of_tendsto_of_tendsto hx.T_v hx'.T_v
    ((eventually_gt_atTop 0).mono fun _ hJ => hx'.fair.T_mono D.rev.fair_o hJ h le_rfl)

lemma Good.q_lift (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) (t : ℝ) :
    D.q (X.lift x t) y J = D.q x y J + t := by
  rw [q, R_lift_left _ hJ, Real.log_mul (Real.exp_pos _).ne' (hx.R_pos hy hJ).ne', Real.log_exp,
    mul_add, mul_div_cancel₀ _ hJ.ne', q, add_comm]

lemma Good.v_lift (hx : D.Good x) (t : ℝ) : D.v (X.lift x t) = D.v x + t :=
  tendsto_nhds_unique (hx.lift t).q_v
    ((hx.q_v.add_const t).congr'
      ((eventually_gt_atTop 0).mono fun _ h => (hx.q_lift D.rev.good_o h t).symm))

end Desk
end Conjectures.Bsd.BookModel.Moment

end
end
end FromC02MomentFair

/- C02.Moment.Path -/
noncomputable section FromC02MomentPath

noncomputable section

namespace Conjectures.Bsd.BookModel.Moment.Desk

open MeasureTheory Filter Set
open scoped Topology

structure Tail (K : ℝ) (F : ℝ → ℝ) : Prop where
  nonneg (t) : 0 ≤ F t
  anti : Antitone F
  le {t} (ht : 0 ≤ t) : F t ≤ 3*K * Real.exp (-t/2)

namespace Tail

variable {K : ℝ} {F : ℝ → ℝ}

private lemma exp_int (K : ℝ) :
    IntegrableOn (fun t => 3*K * Real.exp (-t/2)) (Ioi 0) := by
  simp_rw [show ∀ t : ℝ, -t/2 = (-(1/2)) * t from fun t => by ring]
  exact (integrableOn_exp_mul_Ioi (by norm_num) _).integrable.const_mul _

private lemma bound (h : Tail K F) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), ‖F t‖ ≤ 3*K * Real.exp (-t/2) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (h.nonneg t)]
  exact h.le (mem_Ioi.mp ht).le

lemma int (h : Tail K F) : IntegrableOn F (Ioi 0) :=
  (exp_int _).integrable.mono' h.anti.measurable.aestronglyMeasurable h.bound

lemma integral_le (h : Tail K F) : (∫ t in Ioi 0, F t) ≤ 6*K := by
  refine (setIntegral_mono_on h.int (exp_int K) measurableSet_Ioi
    (fun _ ht => h.le (mem_Ioi.mp ht).le)).trans_eq ?_
  simp_rw [show ∀ t : ℝ, -t/2 = (-(1/2)) * t from fun t => by ring]
  rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num), mul_zero, Real.exp_zero]
  ring

lemma limit {f : ℝ → ℝ → ℝ} (h : ∀ᶠ J in atTop, Tail K (f J))
    (lim : ∀ t, Tendsto (fun J => f J t) atTop (𝓝 (F t))) :
    Tail K F ∧ Tendsto (fun J => ∫ t in Ioi 0, f J t) atTop (𝓝 (∫ t in Ioi 0, F t)) :=
  ⟨⟨fun t => ge_of_tendsto (lim t) (h.mono fun _ hf => hf.nonneg t),
    fun _ _ ht => le_of_tendsto_of_tendsto (lim _) (lim _) (h.mono fun _ hf => hf.anti ht),
    fun ht => le_of_tendsto (lim _) (h.mono fun _ hf => hf.le ht)⟩,
   tendsto_integral_filter_of_dominated_convergence _
    (h.mono fun _ hf => hf.int.integrable.aestronglyMeasurable)
    (h.mono fun _ hf => hf.bound)
    (exp_int K) (Eventually.of_forall lim)⟩

private lemma slice (h : Tail K F) {H : ℝ} (hH : 0 ≤ H) :
    H * F H ≤ ∫ t in Ioc 0 H, F t := by
  have small := h.int.mono_set (Ioc_subset_Ioi_self : Ioc 0 H ⊆ Ioi 0)
  have aux : IntegrableOn (fun _ => F H) (Ioc 0 H) :=
    integrableOn_const (by simp)
  have bound := setIntegral_mono_on aux small measurableSet_Ioc (fun t ht => h.anti ht.2)
  rwa [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hH, smul_eq_mul] at bound

private lemma slice_le {G : ℝ → ℝ} {H d : ℝ} (h : Tail K F) (hg : IntegrableOn G (Ioi 0))
    (hH : 0 ≤ H)
    (move : ∀ t, 0 ≤ t → F t - F (t+H) ≤ d * G t) :
    H * F 0 ≤ d * ((∫ t in Ioi 0, G t) + H * G 0) := by
  have h' : Tail K (fun t => F (t+H)) :=
    ⟨fun _ => h.nonneg _, fun _ _ ht => h.anti (add_le_add ht le_rfl),
      fun ht => (h.anti (le_add_of_nonneg_right hH)).trans (h.le ht)⟩
  have tr := (measurePreserving_add_right volume H).setIntegral_preimage_emb
    (Homeomorph.addRight H).measurableEmbedding F (Ioi H)
  rw [preimage_add_const_Ioi, sub_self] at tr
  have bound : H * F H ≤ d * ∫ t in Ioi 0, G t := by
    refine (h.slice hH).trans ?_
    rw [← Ioi_sdiff_Ioi, setIntegral_sdiff measurableSet_Ioi h.int (Ioi_subset_Ioi hH),
      ← tr, ← integral_sub h.int h'.int, ← integral_const_mul]
    exact setIntegral_mono_on (h.int.integrable.sub h'.int) (hg.integrable.const_mul d)
      measurableSet_Ioi (fun t ht => move t (mem_Ioi.mp ht).le)
  have at0 := move 0 le_rfl
  rw [zero_add] at at0
  linear_combination bound + mul_le_mul_of_nonneg_left at0 hH

private lemma slice_limit {G : ℝ → ℝ} (h : Tail K F) (hg : IntegrableOn G (Ioi 0))
    {J : ℝ} (hJ : 0 < J)
    (move : ∀ t H, 0 ≤ t → 0 ≤ H → F t - F (t+H) ≤ (Real.exp (H/J) - 1) * G t) :
    J * F 0 ≤ ∫ t in Ioi 0, G t := by
  set I := ∫ t in Ioi 0, G t
  have hu := (Real.hasDerivAt_exp 0).tendsto_slope_zero_right
  simp only [zero_add, Real.exp_zero, smul_eq_mul] at hu
  have H : Tendsto (fun u => u * J) (𝓝[>] 0) (𝓝 (0 * J)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const J)
  have lim := hu.mul (tendsto_const_nhds (x := I) |>.add (H.mul_const (G 0)))
  rw [zero_mul, zero_mul, add_zero, one_mul] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  rw [mul_assoc, le_inv_mul_iff₀ hu, ← mul_assoc]
  have hn := (mul_pos hu hJ).le
  exact h.slice_le hg hn (fun t ht => by
    simpa only [mul_div_cancel_right₀ _ hJ.ne'] using move t (u*J) ht hn)

end Tail

variable {X Y : Plate} {D : Desk X Y} [D.Laws]
variable {x a : X} {y b : Y} {K J : ℝ}

def gain (D : Desk X Y) (x a : X) (y : Y) (J s : ℝ) : ℝ :=
  D.T (X.path x a s) y J - D.T x y J

private lemma gain_nonneg (hx : D.Fair x) (ha : D.Fair a) (hy : D.rev.Fair y)
    (hJ : 0 < J) (s) : 0 ≤ D.gain x a y J s :=
  sub_nonneg.mpr ((hx.path ha s).T_mono hy hJ (X.le_path ..) le_rfl)

private lemma gain_anti (hx : D.Fair x) (ha : D.Fair a) (hy : D.rev.Fair y)
    (hJ : 0 < J) : Antitone (D.gain x a y J) :=
  fun _ _ h => sub_le_sub ((hx.path ha _).T_mono hy hJ (X.path_anti x a h) le_rfl) le_rfl

lemma Control.gain (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hJ : 2 ≤ J) :
    Tail K (D.gain x a y J) :=
  ⟨gain_nonneg hx.fair ha.fair hy.fair (zero_lt_two.trans_le hJ),
    gain_anti hx.fair ha.fair hy.fair (zero_lt_two.trans_le hJ),
    fun ht => hx.path_bound ha hy ht hJ⟩

private lemma gain_mono (hx : D.Fair x) (ha : D.Fair a) (hb : D.rev.Fair b)
    (hJ : 0 < J) (hy : y ≤ b) (s) :
    D.gain x a y J s ≤ D.gain x a b J s := by
  unfold gain T
  linear_combination mul_le_mul_of_nonneg_left
    ((hx.path ha s).cross hb hJ (X.le_path ..) hy) hJ.le

private lemma gain_lift (D : Desk X Y) [D.Laws] (hJ : 0 < J) (x a y s H) :
    D.gain x a (Y.lift y H) J s = Real.exp (H/J) * D.gain x a y J s := by
  unfold gain T
  rw [D.R_lift_right hJ, D.R_lift_right hJ]
  ring

private def wedge (D : Desk X Y) (x a : X) (y b : Y) (J s t : ℝ) : ℝ :=
  D.gain x a (Y.path y b t) J s - D.gain x a y J s

private lemma wedge_rev (D : Desk X Y) (x a : X) (y b : Y) (J s t : ℝ) :
    D.wedge x a y b J s t = D.rev.wedge y b x a J t s := by
  unfold wedge gain
  simp only [rev_T]
  ring

private lemma wedge_anti (hx : D.Fair x) (ha : D.Fair a) (hy : D.rev.Fair y)
    (hb : D.rev.Fair b) (hJ : 0 < J) (s) :
    Antitone (D.wedge x a y b J s) :=
  fun _ _ ht => sub_le_sub
    (gain_mono hx ha (hy.path hb _) hJ (Y.path_anti y b ht) s) le_rfl

lemma Control.wide (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hb : D.rev.Control K b) (hJ : 2 ≤ J) :
    Tail (K+K) (D.gain x a (y ⊔ b) J) :=
  have h := le_add_of_nonneg_right (a := K) hx.pos.le
  (hx.mono h).gain (ha.mono h) (hy.sup hb) hJ

private lemma wedge_tail (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hb : D.rev.Control K b) (hJ : 2 ≤ J) :
    Tail (K+K) (fun t => D.wedge x a y b J t t) := by
  have jp := zero_lt_two.trans_le hJ
  have anti := wedge_anti hx.fair ha.fair hy.fair hb.fair jp
  refine ⟨fun t => sub_nonneg.mpr (gain_mono hx.fair ha.fair (hy.fair.path hb.fair t)
    jp (Y.le_path ..) t), ?_, ?_⟩
  · intro t u h
    dsimp only
    refine (anti u h).trans ?_
    rw [wedge_rev D, wedge_rev D]
    exact wedge_anti hy.fair hb.fair hx.fair ha.fair jp t h
  · intro t ht
    refine (anti t ht).trans ?_
    rw [wedge, Y.path_zero]
    exact (sub_le_self _ (gain_nonneg hx.fair ha.fair hy.fair jp t)).trans
      ((hx.wide ha hy hb hJ).le ht)

private lemma wedge_step (hx : D.Fair x) (ha : D.Fair a) (hy : D.rev.Fair y)
    (hb : D.rev.Fair b) (hJ : 0 < J) {t s H : ℝ}
    (ht : 0 ≤ t) (hs : t ≤ s) (hH : 0 ≤ H) :
    D.wedge x a y b J s t - D.wedge x a y b J s (t+H) ≤
      (Real.exp (H/J) - 1) * D.gain x a (y ⊔ b) J t := by
  calc
    _ ≤ (Real.exp (H/J) - 1) * D.gain x a (Y.path y b (t+H)) J s := by
      unfold wedge
      have h := gain_mono hx ha ((hy.path hb _).lift H) hJ (Y.path_shift y b t hH) s
      rw [gain_lift D hJ] at h
      linear_combination h
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _
        (sub_nonneg.mpr (Real.one_le_exp (div_nonneg hH hJ.le)))
      rw [← Y.path_zero]
      exact (gain_anti hx ha (hy.path hb _) hJ hs).trans
        (gain_mono hx ha (hy.path hb 0) hJ (Y.path_anti _ _ (add_nonneg ht hH)) t)

def area (D : Desk X Y) (x a : X) (y : Y) (J : ℝ) : ℝ :=
  ∫ t in Ioi 0, D.gain x a y J t

private lemma wedge_bound (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hb : D.rev.Control K b) (hJ : 2 ≤ J) :
    J * D.wedge x a y b J 0 0 ≤
      D.area x a (y ⊔ b) J + D.rev.area y b (x ⊔ a) J := by
  have l := (hx.wide ha hy hb hJ).int.integrable
  have r := (hy.wide hb hx ha hJ).int.integrable
  have jp := zero_lt_two.trans_le hJ
  rw [area, area, ← integral_add l r]
  refine (wedge_tail hx ha hy hb hJ).slice_limit (l.add r) jp ?_
  intro t H ht hH
  have m := wedge_step hx.fair ha.fair hy.fair hb.fair jp ht le_rfl hH
  have n := wedge_step hy.fair hb.fair hx.fair ha.fair jp ht (le_add_of_nonneg_right hH) hH
  rw [← wedge_rev D, ← wedge_rev D] at n
  dsimp only [Pi.add_apply]
  linear_combination m + n

def rect (D : Desk X Y) (x a : X) (y b : Y) (J : ℝ) : ℝ :=
  D.err x y J + D.err a b J - D.err a y J - D.err x b J

lemma rect_T (D : Desk X Y) (x a : X) (y b : Y) (J : ℝ) :
    D.rect x a y b J = J * (D.T x y J + D.T a b J - D.T a y J - D.T x b J) := by
  unfold rect err
  ring

private lemma rect_split (D : Desk X Y) (x a : X) (y b : Y) (J : ℝ) :
    D.rect x a y b J = J * (D.wedge x a y b J 0 0 + D.wedge a x b y J 0 0 -
      D.wedge a x y b J 0 0 - D.wedge x a b y J 0 0) := by
  rw [rect_T]
  congr 1
  simp only [wedge, gain, Plate.path_zero, sup_comm a x, sup_comm b y]
  ring

def size (D : Desk X Y) (x a : X) (y : Y) (J : ℝ) : ℝ :=
  D.area x a y J + D.area a x y J

lemma Control.rect_le_size (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hb : D.rev.Control K b) (hJ : 2 ≤ J) :
    D.rect x a y b J ≤ D.size x a (y ⊔ b) J + D.rev.size y b (x ⊔ a) J := by
  rw [rect_split]
  calc
    _ ≤ J * (D.wedge x a y b J 0 0 + D.wedge a x b y J 0 0) :=
      mul_le_mul_of_nonneg_left
        ((sub_le_self _ ((wedge_tail hx ha hb hy hJ).nonneg 0)).trans
          (sub_le_self _ ((wedge_tail ha hx hy hb hJ).nonneg 0)))
        (zero_le_two.trans hJ)
    _ ≤ _ := by
      rw [mul_add]
      refine (add_le_add (wedge_bound hx ha hy hb hJ)
        (wedge_bound ha hx hb hy hJ)).trans_eq ?_
      rw [sup_comm a x, sup_comm b y, size, size]
      exact add_add_add_comm ..

private lemma Control.size_le (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hb : D.rev.Control K b) (hJ : 2 ≤ J) :
    D.size x a (y ⊔ b) J ≤ 24*K :=
  (add_le_add (hx.wide ha hy hb hJ).integral_le
    (ha.wide hx hy hb hJ).integral_le).trans_eq (by ring)

lemma Control.rect_le (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hb : D.rev.Control K b) (hJ : 2 ≤ J) :
    D.rect x a y b J ≤ 48*K :=
  (hx.rect_le_size ha hy hb hJ).trans <|
    (add_le_add (hx.size_le ha hy hb hJ)
      (hy.size_le hb hx ha hJ)).trans_eq (by ring)

lemma Control.abs_rect_le (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hb : D.rev.Control K b) (hJ : 2 ≤ J) :
    |D.rect x a y b J| ≤ 48*K := by
  apply abs_le.mpr
  refine ⟨neg_le.mp ?_, hx.rect_le ha hy hb hJ⟩
  rw [show -D.rect x a y b J = D.rect a x y b J by unfold rect; ring]
  exact ha.rect_le hx hy hb hJ

lemma Good.T_lim (hx : D.Good x) (hy : D.rev.Good y) :
    Tendsto (D.T x y) atTop (𝓝 (D.v x + D.rev.v y)) := by
  obtain ⟨k,hxk,hyk⟩ := (hx.control.and hy.control).exists
  have lim : Tendsto (fun J => D.rect x X.o y Y.o J / J) atTop (𝓝 0) := by
    apply squeeze_zero_norm'
      _ (tendsto_const_nhds (x := 48*k) |>.div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop 2] with J hJ
    have jp := zero_lt_two.trans_le hJ
    rw [Real.norm_eq_abs, abs_div, abs_of_pos jp]
    exact div_le_div_of_nonneg_right
      (hxk.abs_rect_le (D.control_o hxk.one) hyk (D.rev.control_o hxk.one) hJ) jp.le
  have lim' := lim.add (hx.T_v.add hy.T_v)
  rw [zero_add] at lim'
  refine lim'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [rect_T, mul_div_cancel_left₀ _ hJ.ne', rev_T, D.align_o.T_eq hJ]
  ring

lemma Good.q_lim (hx : D.Good x) (hy : D.rev.Good y) :
    Tendsto (D.q x y) atTop (𝓝 (D.v x + D.rev.v y)) :=
  hx.q_of_lim hy (hx.T_lim hy)

private lemma Good.gain_lim (hx : D.Good x) (ha : D.Good a) (hy : D.rev.Good y) (t) :
    Tendsto (fun J => D.gain x a y J t) atTop (𝓝 (D.rawCall x a t)) := by
  have h := ((hx.path ha t).T_lim hy).sub (hx.T_lim hy)
  rw [add_sub_add_right_eq_sub] at h
  exact h

lemma Control.tail (hx : D.Control K x) (ha : D.Control K a) :
    Tail K (D.rawCall x a) :=
  (Tail.limit ((eventually_ge_atTop 2).mono (fun _ h =>
      hx.gain ha (D.rev.control_o hx.one) h))
    (hx.good.gain_lim ha.good D.rev.good_o)).1

lemma Good.rawCall_int (hx : D.Good x) (ha : D.Good a) :
    IntegrableOn (D.rawCall x a) (Ioi 0) := by
  obtain ⟨_,h,k⟩ := (hx.control.and ha.control).exists
  exact (h.tail k).int

private lemma Control.area_lim (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) :
    Tendsto (D.area x a y) atTop (𝓝 (∫ t in Ioi 0, D.rawCall x a t)) :=
  (Tail.limit ((eventually_ge_atTop 2).mono (fun _ h => hx.gain ha hy h))
    (hx.good.gain_lim ha.good hy.good)).2

lemma Good.size_lim (hx : D.Good x) (ha : D.Good a) (hy : D.rev.Good y) :
    Tendsto (D.size x a y) atTop (𝓝 (D.rawHalf x a)) := by
  rw [rawHalf, integral_add (hx.rawCall_int ha) (ha.rawCall_int hx)]
  obtain ⟨_,p,q,r⟩ := (hx.control.and (ha.control.and hy.control)).exists
  exact (p.area_lim q r).add (q.area_lim p r)

lemma Good.rect_upper (hx : D.Good x) (ha : D.Good a)
    (hy : D.rev.Good y) (hb : D.rev.Good b)
    {r : ℝ} (hr : D.rawHalf x a + D.rev.rawHalf y b < r) :
    ∀ᶠ J in atTop, D.rect x a y b J < r := by
  have h := (hx.size_lim ha (hy.sup hb)).add (hy.size_lim hb (hx.sup ha))
  obtain ⟨_,p,q,s,t⟩ := (hx.control.and (ha.control.and (hy.control.and hb.control))).exists
  filter_upwards [eventually_ge_atTop 2, h.eventually (gt_mem_nhds hr)] with J hJ h
  exact (p.rect_le_size q s t hJ).trans_lt h

end Conjectures.Bsd.BookModel.Moment.Desk

end
end FromC02MomentPath

/- C02.Moment.Cube -/
noncomputable section FromC02MomentCube

noncomputable section
namespace Conjectures.Bsd.BookModel.Moment

open Conjectures.Bsd.SeedC03.HeckeWeil.G Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter MeasureTheory
open scoped Topology

variable {F : Frame} {X Y : F → Plate}
variable {D : ∀ A, Desk (X A) (Y A)}
variable {W : Web F} [Lat W] {pt : ∀ ⦃A⦄, X A → W A}
variable {t : Double X} {A : F} {x a : X A}

namespace Suitable

variable (h : Suitable D t pt)
include h

private lemma amortize {C r : ℝ} (hr : 0 ≤ r)
    {d} (k : Auxiliary D t d)
    (initial : ∀ ⦃B⦄ ⦃b c : X B⦄, (D B).Gen b → (D B).Gen c →
      (D B).rawHalf b c ≤ r * (d b c ^ 2 / 2) + C)
    (hx : (D A).Gen x) (ha : (D A).Gen a) (n : ℕ) :
    cube D t n x a ≤ r * (d x a ^ 2 / 2) + (1/2)^n * C := by
  induction n generalizing A x a with
  | zero => simpa [cube] using initial hx ha
  | succ n ih =>
    rw [cube, pow_succ]
    linear_combination
      ih (h.double hx hx) (h.double ha ha) / 4 +
      ih (h.double hx ha) (h.double ha hx) / 4 +
      r * k.quad hx ha / 8

omit h in
private lemma amortize_const (K : ℝ) {r : ℝ} (hr : 1 < r) :
    ∃ C, ∀ d : ℝ, (d + K)^2 / 2 ≤ r * (d^2 / 2) + C := by
  have p := sub_pos.mpr hr
  refine ⟨(r * K^2 / 2) / (r - 1), fun d => ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ p]
  linear_combination sq_nonneg ((r - 1) * d - K) / 2

private lemma upper_aux {d} (k : Auxiliary D t d)
    (hx : (D A).Gen x) (ha : (D A).Gen a)
    {z : ℝ} (hz : d x a ^ 2 / 2 < z) :
    ∀ᶠ n in atTop, cube D t n x a < z := by
  obtain ⟨K,_,b⟩ := k.bound
  have lim : Tendsto (fun r => r * (d x a ^ 2 / 2)) (𝓝[>] (1 : ℝ)) (𝓝 (d x a ^ 2 / 2)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 1)
      (tendsto_id (x := 𝓝 (1 : ℝ)))).mul_const (d x a ^ 2 / 2)
  obtain ⟨r,rz,hr⟩ := ((lim.eventually (gt_mem_nhds hz)).and
    (eventually_mem_nhdsWithin)).exists
  obtain ⟨C,kC⟩ := amortize_const K hr
  have lim' := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
    (by norm_num) (by norm_num)).mul_const C).const_add (r * (d x a ^ 2 / 2))
  rw [zero_mul, add_zero] at lim'
  filter_upwards [lim'.eventually (gt_mem_nhds rz)] with n hn
  exact (h.amortize (le_of_lt (zero_lt_one.trans hr)) k
    (fun _ _ _ hx ha => (b hx ha).trans (kC _)) hx ha n).trans_lt hn

variable [∀ A, (D A).Laws] [AllTight W] [DisplAPI.{1}]

lemma le_cube (hx : (D A).Gen x) (ha : (D A).Gen a) (n : ℕ) :
    dist (pt x) (pt a) ^ 2 / 2 ≤ cube D t n x a := by
  induction n generalizing A x a with
  | zero =>
    rw [cube, ← area_bt, area, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact integral_mono
      ((integrableOn_call ..).add (integrableOn_call ..))
      ((hx.toGood.rawCall_int ha.toGood).add (ha.toGood.rawCall_int hx.toGood))
      (fun s => add_le_add (h.gap hx ha s) (h.gap ha hx s))
  | succ n ih =>
    have r := add_le_add
      (ih (h.double hx hx) (h.double ha ha))
      (ih (h.double hx ha) (h.double ha hx))
    rw [h.ten hx hx, h.ten ha ha, h.ten hx ha, h.ten ha hx,
      ← add_div, (short (pt x) (pt a)).box] at r
    rw [cube]
    linear_combination r / 4

lemma cubeLimit : CubeLimit D t pt := by
  intro A x a hx ha
  apply tendsto_order.2
  constructor
  · exact fun _ hz => Eventually.of_forall fun n => hz.trans_le (h.le_cube hx ha n)
  · intro z hz
    obtain ⟨_,k,l⟩ := h.approx hx ha hz
    exact h.upper_aux k hx ha l

end Suitable

variable {V : Web F} [Lat V] {py : ∀ ⦃A⦄, Y A → V A}
variable {u : Double Y} {y b : Y A}

namespace Squares

private lemma divide_step {f g h p : ℝ → ℝ} {r s z : ℝ}
    (hg : ∀ a, r < a → ∀ᶠ J in atTop, g J < a)
    (hh : ∀ a, s < a → ∀ᶠ J in atTop, h J < a)
    (hp : Tendsto p atTop (𝓝 4))
    (he : ∀ J, 0 < J → f J * p J = g J + h J)
    (hz : (r + s)/4 < z) :
    ∀ᶠ J in atTop, f J < z := by
  obtain ⟨a,ha,az⟩ := exists_between (show r < z*4-s from by linarith)
  obtain ⟨b,hb,bz⟩ := exists_between (show s < z*4-a from by linarith)
  filter_upwards [eventually_gt_atTop 0, hg a ha, hh b hb,
    hp.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 4)),
    (hp.const_mul z).eventually (lt_mem_nhds (by linarith : a+b < z*4))]
    with J hJ h₁ h₂ h₃ h₄
  rw [← mul_lt_mul_iff_left₀ h₃, he J hJ]
  exact (add_lt_add h₁ h₂).trans h₄

variable (sq : Squares D t u)
include sq

lemma R (hx : (D A).Gen x) (ha : (D A).Gen a)
    (hy : (D A).rev.Gen y) (hb : (D A).rev.Gen b) {J} (hJ : 0 < J) :
    (D _).R (t x a) (u y b) J = (D _).R x y J * (D _).R a b J := by
  unfold Desk.R
  rw [sq hx ha hy hb hJ, ENNReal.toReal_mul]

private lemma step (hx : (D A).Gen x) (ha : (D A).Gen a)
    (hy : (D A).rev.Gen y) (hb : (D A).rev.Gen b) (J) (hJ : 0 < J) :
    (D A).rect x a y b J * ((D A).R x y J + (D A).R a b J +
      (D A).R a y J + (D A).R x b J) =
    (D _).rect (t x x) (t a a) (u y y) (u b b) J +
    (D _).rect (t x a) (t a x) (u y b) (u b y) J := by
  simp only [Desk.rect_T, Desk.T]
  rw [sq.R hx hx hy hy hJ, sq.R ha ha hb hb hJ,
    sq.R ha ha hy hy hJ, sq.R hx hx hb hb hJ,
    sq.R hx ha hy hb hJ, sq.R ha hx hb hy hJ,
    sq.R ha hx hy hb hJ, sq.R hx ha hb hy hJ]
  ring

variable [∀ A, (D A).Laws]
variable (h : Suitable D t pt) (k : Suitable (fun A => (D A).rev) u py)
include h k

private lemma upper (hx : (D A).Gen x) (ha : (D A).Gen a)
    (hy : (D A).rev.Gen y) (hb : (D A).rev.Gen b) (n z)
    (hz : cube D t n x a + cube (fun A => (D A).rev) u n y b < z) :
    ∀ᶠ J in atTop, (D A).rect x a y b J < z := by
  induction n generalizing A x a y b z with
  | zero =>
    rw [cube, cube] at hz
    exact hx.toGood.rect_upper ha.toGood hy.toGood hb.toGood hz
  | succ n ih =>
    refine divide_step
      (ih (h.double hx hx) (h.double ha ha) (k.double hy hy) (k.double hb hb))
      (ih (h.double hx ha) (h.double ha hx) (k.double hy hb) (k.double hb hy))
      ?_ (sq.step hx ha hy hb) ?_
    · rw [show (4:ℝ) = 1+1+1+1 by norm_num]
      exact (((hx.toGood.R_lim hy.toGood).add (ha.toGood.R_lim hb.toGood)).add
        (ha.toGood.R_lim hy.toGood)).add (hx.toGood.R_lim hb.toGood)
    · rw [add_add_add_comm, add_div]
      rwa [cube, cube] at hz

lemma rect_upper [AllTight W] [AllTight V] [DisplAPI.{1}]
    (hx : (D A).Gen x) (ha : (D A).Gen a)
    (hy : (D A).rev.Gen y) (hb : (D A).rev.Gen b) {z}
    (hz : dist (pt x) (pt a)^2/2 + dist (py y) (py b)^2/2 < z) :
    ∀ᶠ J in atTop, (D A).rect x a y b J < z := by
  obtain ⟨n, hn⟩ := (((h.cubeLimit hx ha).add
    (k.cubeLimit hy hb)).eventually (gt_mem_nhds hz)).exists
  exact sq.upper h k hx ha hy hb n z hn

end Squares
end Conjectures.Bsd.BookModel.Moment

end
end FromC02MomentCube
