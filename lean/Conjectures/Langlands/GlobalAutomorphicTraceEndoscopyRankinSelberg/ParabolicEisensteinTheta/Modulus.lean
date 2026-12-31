
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.Composition
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Finprod



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open Matrix
open scoped Classical NNReal Kronecker
variable {n k : ℕ} (b : Shape n k) {F : Type} [Field F]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Coordinates on the full block-upper-triangular algebra. -/
abbrev Slot := {s : Fin n × Fin n // b s.1 ≤ b s.2}
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def coord (x : std b F) : Slot b → F := fun i => x.val.val i.val.1 i.val.2

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem coord_injective : Function.Injective (coord (F := F) b) := by
  intro x y h
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
  rcases le_or_gt (b i) (b j) with e|e
  · exact congrFun h ⟨(i,j),e⟩
  exact (x.property e).trans (y.property e).symm

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Matrix of the two-sided action on all allowed entries. -/
def action (p r : std b F) : Matrix (Slot b) (Slot b) F :=
  Matrix.of fun i j => p.val.val i.val.1 j.val.1 * r.val.val j.val.2 i.val.2

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem coord_action (p r x : std b F) :
    coord b (p*x*r) = action b p r *ᵥ coord b x := by
  funext i
  change (p.val.val * x.val.val * r.val.val) i.val.1 i.val.2 =
    ∑ j : Slot b, p.val.val i.val.1 j.val.1 * r.val.val j.val.2 i.val.2 * x.val.val j.val.1 j.val.2
  let f := fun j : Fin n × Fin n => p.val.val i.val.1 j.1 * r.val.val j.2 i.val.2 * x.val.val j.1 j.2
  have t : ∑ j : Slot b, f j.val = ∑ j, f j := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun j : Fin n × Fin n => b j.1 ≤ b j.2))
      (fun _ => by simp) f]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro j _ h
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,not_le] at h
    unfold f; rw [show x.val.val j.1 j.2 = 0 from x.property h,mul_zero]
  refine Eq.trans ?_ t.symm
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => mul_right_comm _ _ _

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev OrderPair (k : ℕ) := Fin k ×ₗ (Fin k)ᵒᵈ
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def orderPair : (Fin k × Fin k) ≃ OrderPair k :=
  (Equiv.prodCongr (Equiv.refl _) OrderDual.toDual).trans toLex

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def label (i : Slot b) : OrderPair k := orderPair (b i.val.1,b i.val.2)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem triangular (p r : std b F) : (action b p r).BlockTriangular (label b) := by
  intro i j h
  rw [action,of_apply]
  rcases Prod.Lex.lt_iff.mp h with e|⟨_,e⟩
  · exact mul_eq_zero_of_left (p.property e) _
  exact mul_eq_zero_of_right _ (r.property (show b i.val.2 < b j.val.2 from e))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def rectangle (a c : Fin k) (h : a ≤ c) :
    (Fibre b a × Fibre b c) ≃ {i : Slot b // label b i = orderPair (a,c)} where
  toFun z := ⟨⟨(z.1.val,z.2.val),z.1.property.trans_le (h.trans_eq z.2.property.symm)⟩,
    congrArg orderPair (Prod.ext z.1.property z.2.property)⟩
  invFun z := (⟨z.val.val.1,congrArg Prod.fst (orderPair.injective z.property)⟩,
    ⟨z.val.val.2,congrArg Prod.snd (orderPair.injective z.property)⟩)
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem rectangle_det (p r : std b F) (a c : Fin k) (h : a ≤ c) :
    ((action b p r).toSquareBlock (label b) (orderPair (a,c))).det =
    (detBlock b a p).val ^ size b c * (detBlock b c r).val ^ size b a := by
  rw [← Matrix.det_reindex_self (rectangle b a c h).symm]
  change ((block b a p).val ⊗ₖ (block b c r).valᵀ).det = _
  rw [det_kronecker, det_transpose]; rfl

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem action_nz (p r : std b F) : (action b p r).det ≠ 0 := by
  rw [(triangular b p r).det_fintype,← Equiv.prod_comp orderPair,Fintype.prod_prod_type]
  refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun c _ => ?_
  rcases le_or_gt a c with h|h
  · rw [rectangle_det b p r a c h]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (pow_ne_zero _ (Units.ne_zero _))
  have : IsEmpty {i : Slot b // label b i = orderPair (a,c)} := by
    refine ⟨fun i => h.not_ge ?_⟩
    obtain ⟨u,v⟩ := Prod.mk.inj (orderPair.injective i.property)
    exact u.symm.trans_le (i.val.property.trans_eq v)
  rw [det_isEmpty]
  exact one_ne_zero

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- The diagonal rectangles cancel. Every strict rectangle contributes a
left determinant per column and an inverse right determinant per row. -/
theorem jacobian (p : std b F) :
    (action b p p⁻¹).det = ∏ a, ∏ c with a < c,
      (detBlock b a p).val ^ size b c * (detBlock b c p).val ^ (-(size b a : ℤ)) := by
  rw [(triangular b p p⁻¹).det_fintype,← Equiv.prod_comp orderPair,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun c _ => ?_
  rcases lt_trichotomy a c with h|rfl|h
  · rw [ite_eq_left h,rectangle_det b p p⁻¹ a c h.le,map_inv,Units.val_inv_eq_inv_val,
      zpow_neg,zpow_natCast,inv_pow]
  · rw [ite_eq_right (lt_irrefl _),rectangle_det b p p⁻¹ a a le_rfl,map_inv,
      Units.val_inv_eq_inv_val,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (Units.ne_zero _))]
  · rw [ite_eq_right h.not_gt]
    have : IsEmpty {i : Slot b // label b i = orderPair (a,c)} := by
      refine ⟨fun i => h.not_ge ?_⟩
      obtain ⟨u,v⟩ := Prod.mk.inj (orderPair.injective i.property)
      exact u.symm.trans_le (i.val.property.trans_eq v)
    exact det_isEmpty

variable (v : F →*₀ ℝ≥0)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def productLaw (p : std b F) : ℝ≥0 :=
  ∏ a, ∏ c with a < c,
    v (detBlock b a p).val ^ size b c * v (detBlock b c p).val ^ (-(size b a : ℤ))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem jacobian_abs (p : std b F) : v (action b p p⁻¹).det = productLaw b v p := by
  simp only [jacobian,productLaw,map_prod,map_mul,map_pow,map_zpow₀]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem product_mul (p r : std b F) : productLaw b v (p*r) = productLaw b v p * productLaw b v r := by
  simp only [productLaw,map_mul,Units.val_mul,mul_pow,mul_zpow,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def modulus : std b F →* ℝ≥0 where
  toFun := productLaw b v
  map_one' := by simp [productLaw]
  map_mul' := product_mul b v

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem modulus_cut (p : std b F) : modulus b v (cut b p) = modulus b v p := by
  have e (a) : detBlock b a (cut b p) = detBlock b a p :=
    congrArg GeneralLinearGroup.det (congrFun (read_cut b p) a)
  change productLaw b v _ = productLaw b v _
  simp only [productLaw,e]

section Half
variable {G : Type*} [Group G] (Δ : G →* ℝ≥0)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def half : G →* ℂˣ where
  toFun p := Units.mk0 (Real.sqrt (Δ p : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (by exact_mod_cast (pos_of_ne_zero ((Group.isUnit p).map Δ).ne_zero))))
  map_one' := Units.ext (by simp)
  map_mul' p r := Units.ext (by simp [Real.sqrt_mul])

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem half_eq (p : G) : (half Δ p : ℂ) = Real.sqrt (Δ p : ℝ) := rfl

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem half_square (p : G) : (half Δ p : ℂ)^2 = (Δ p : ℝ) := by
  rw [half_eq,← Complex.ofReal_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]
end Half

end LFInfra.ParabolicEisensteinTheta
end
