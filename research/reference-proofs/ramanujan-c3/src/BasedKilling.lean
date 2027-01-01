import DerivedDiff
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
open Module Integration LieAlgebra
noncomputable section
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing
variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
  {G : QuasiSplitModel F n}

theorem based_killing (D : BasedDual G B r) : LieAlgebra.IsKilling ℂ (derivedLie B.J) := by
  have ht := based_faithful D
  obtain ⟨d,hd⟩ := single_derivative (derived_rational B)
  constructor
  apply bot_unique
  intro Z hz
  have he := (LieIdeal.mem_killingCompl ℂ (derivedLie B.J) ⊤).mp hz
  obtain ⟨X,hx⟩ := (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin m)).surjective Z.val
  change lin X = Z.val at hx
  have hX : X ∈ lieSpace (neutral B) := tangent_to_lie (hx.symm ▸ derivedTangent B.J Z.val Z.property)
  have ha : d X = LieAlgebra.ad ℂ (derivedLie B.J) Z :=
    derived_diff_ad hd X hX Z (by intro x _;rw [hx,sub_self];exact Commute.zero_left _)
  have dz : d X = 0 := by
    apply hd.trace_faithful D.target (derived_rational B) D.red
    refine ⟨hX,?_⟩
    intro Y hy
    obtain ⟨U,hu,hc⟩ := split_tangent ht _ (lie_tangent hy)
    let W : derivedLie B.J := ⟨U,hu⟩
    rw [ha,derived_diff_ad hd Y hy W hc]
    rw [LinearMap.trace_mul_comm]
    exact he W (LieSubmodule.mem_top W)
  change Z = 0
  apply Subtype.ext
  apply derived_center_zero ht Z.property
  intro Y hy
  have h := DFunLike.congr_fun dz (⟨Y,hy⟩ : derivedLie B.J)
  rw [ha] at h
  exact sub_eq_zero.mp (congrArg (fun y : derivedLie B.J => y.val) h)
