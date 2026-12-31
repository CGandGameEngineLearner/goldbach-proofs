import GaussianModel.RankTwo.GenericSurface.GenericValues
import GaussianModel.RankTwo.Planes.Equivalences

noncomputable section
namespace RankTwoForms
open Lattices Planes Real
variable (g : Anchor) (m : Member) {s w : Leg}

def Anchor.flat : G := g.g * dil (.exp (0, 0, g.sheet))⁻¹

theorem Anchor.flat_mirror : g.mirror.flat = g.flat * fricke := by simp [flat, mirror, mul_assoc, dil_mul_fricke, ← dil_inv, ← Leg.exp_neg]

@[simps -fullyApplied] def Member.anchor : Anchor := ⟨m.g * g.g * dil (m.leg 0 / m.leg 1), g.sheet + (m.leg 0 / m.leg 1).cls⟩

def Member.pointLeg (e : Cls) : Leg := m.leg 0 / m.leg 1 * (Leg.exp (0, 0, e + (m.leg 0 / m.leg 1).cls))⁻¹

def Member.point (m : Member) (g : Anchor) : G := m.g * g.g * dil (m.pointLeg g.sheet)

theorem Member.flat_anchor : (m.anchor g).flat = m.point g := by rw [point, pointLeg, dil_mul, ← mul_assoc]; rfl

theorem Planes.AtPoint.log_size_mul (g h : G) : log (size (g * h)) ≤ log (size g) + log (size h) :=
  have p (g : G) : 0 < size g := two_pos.trans_le (two_le_size g)
  (log_le_log (p _) (size_mul_le g h)).trans_eq (log_mul (p _).ne' (p _).ne')
private theorem anchor_log_bound (v : G) (j) {x : ℝ} (p : 0 ≤ x) (h : x ≤ max 1 Leg.maxSkew * column v j) : log (2 + x) ≤ sizeConst * (2 * log (size v)) := (log_le_log (by positivity) (add_le_add le_rfl h)).trans ((Problem.log_two_add_le (le_max_left _ _) (column_nonneg v j)).trans (mul_le_mul_of_nonneg_left ((log_le_log (by have := column_nonneg v j; positivity) (add_le_add le_rfl (column_le v j))).trans (Problem.log_two_add_size v)) sizeConst_pos.le))
theorem Anchor.exists_size_mirror : ∃ K ≥ 1, ∀ g : Anchor, log (size g.mirror.flat) ≤ K * log (size g.flat) :=
  have := Problem.half_le_log_size fricke
  ⟨1 + 2 * log (size fricke), by linarith, fun g => by grw [flat_mirror, AtPoint.log_size_mul]; nlinarith [Problem.half_le_log_size g.flat]⟩
set_option maxHeartbeats 450000 in
open Problem in
theorem Anchor.size_ofPoint : (ofPoint g.g s w g.sheet).Size (2 * (s + w) * log (size g.flat)) := by
  let r : Leg := .exp (0, 0, g.sheet)
  let z := posn (r.log + (w.log - s.log)); let t := Leg.exp z.lift
  have l : t.skew ≤ max 1 Leg.maxSkew := le_max_of_le_right (Leg.skew_le_maxSkew (Leg.norm_lift_le z))
  have e : posn w.log = posn (r⁻¹ * t * s).log := by simp only [t, Leg.log_mul, Leg.log_inv, Leg.log_exp, map_add, map_neg, position_lift, z, map_sub, neg_add_cancel_left, sub_add_cancel]
  have n : ((r⁻¹ * t * s : Leg) : ℝ) = w := by obtain ⟨k, hk⟩ := Leg.position_log_eq_iff.1 e; rw [← hk, Leg.coe_mul, Leg.coe_unit, mul_one]
  have root : fldRoot ((s : ℝ) / w) = (fldRoot t)⁻¹ := by rw [← n, Leg.coe_mul, div_mul_cancel_right₀ s.pos.ne', fldRoot_inv, Leg.coe_mul, Leg.coe_inv, show (r : ℝ) = 1 by simp [r], inv_one, one_mul]
  refine ⟨on t.cls (g.flat * dil t) s (r⁻¹ * t * s) 0, ?_, (bound_ordinary (i := ⟨t.cls⟩) (B := g.flat * dil t) (s := s) (w := r⁻¹ * t * s)).mono ?_, isBoundedSheet_lift z.2.2⟩
  · have eq : ofPoint g.g s (r⁻¹ * t * s) g.sheet = on t.cls (g.flat * dil t) s (r⁻¹ * t * s) 0 := by rw [ofPoint, mul_div_cancel_right, dil_mul, ← mul_assoc]; simp [flat, r, Leg.cls]
    rw [← eq]; exact Near.near_ofPoint_of_position_eq rfl e
  rw [n, root, div_inv_eq_mul]
  have p : 0 < fldRoot t := exp_pos _
  have one := anchor_log_bound g.flat 1 (mul_nonneg (column_nonneg _ _) p.le) (((le_div_iff₀ p).1 (column_dil_one g.flat t)).trans (mul_le_mul_of_nonneg_right l (column_nonneg _ _)))
  have zero := anchor_log_bound g.flat 0 (mul_nonneg (column_nonneg _ _) (inv_nonneg.2 p.le)) ((show column (g.flat * dil t) 0 * (fldRoot t)⁻¹ ≤ t.skew * column g.flat 0 by rw [← div_eq_mul_inv]; exact (div_le_iff₀ p).2 (column_dil_zero g.flat t)).trans (mul_le_mul_of_nonneg_right l (column_nonneg _ _)))
  refine (add_le_add (mul_le_mul_of_nonneg_left one s.pos.le) (mul_le_mul_of_nonneg_left zero w.pos.le)).trans_eq ?_
  ring

end RankTwoForms

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
