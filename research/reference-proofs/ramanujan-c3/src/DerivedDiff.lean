import DerivedAction
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
open Module Integration PolynomialFlow
noncomputable section
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
  {G : QuasiSplitModel F n}
  {d : Square m →ₗ[ℂ] End ℂ (derivedLie B.J)}
  (hd : SingleDiff (derivedAction B) d)

include hd in
theorem derived_diff {Y : Square m} (hy : Y ∈ lieSpace (neutral B))
    (x : derivedLie B.J) :
    (d Y x).val = lin Y * x.val - x.val * lin Y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub]
  let f : End ℂ (derivedLie B.J) →ₗ[ℂ] ℂ :=
    { toFun := fun A => l (A x).val
      map_add' := fun _ _ => map_add l _ _
      map_smul' := fun _ _ => map_smul l _ _ }
  have he (z : ℂ) : f (derivedAction B (expInside hy z)) =
      l (conjMap (exponentialUnit (lin Y) z) x.val) := by
    change l (conjMap (asGL m (expMatrix Y z)) x.val) = _
    rw [expMatrix,MulEquiv.apply_symm_apply]
  have e := hd.exp hy f
  simp_rw [he] at e
  exact sub_eq_zero.mpr (e.unique (conjugation_velocity (lin Y) x.val l))

include hd in
theorem derived_diff_ad (Y : Square m) (hy : Y ∈ lieSpace (neutral B))
    (Z : derivedLie B.J) (hc : ∀ X, Tangent B.J X → Commute (lin Y - Z.val) X) :
    d Y = LieAlgebra.ad ℂ (derivedLie B.J) Z := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [derived_diff hd hy x]
  change _ = Z.val * x.val - x.val * Z.val
  have h := (hc x.val (derivedTangent _ _ x.property)).eq
  rw [sub_mul,mul_sub] at h
  rw [← sub_eq_zero,show lin Y * x.val - x.val * lin Y - (Z.val * x.val - x.val * Z.val) =
    (lin Y * x.val - Z.val * x.val) - (x.val * lin Y - x.val * Z.val) by abel,h,sub_self]
