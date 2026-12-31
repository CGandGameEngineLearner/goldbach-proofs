
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.SecondPrincipal

/-! # Iwasawa decomposition and finite double cosets of GL₂

Only the valuation-ring divisibility dichotomy and compactness of the integral
group are used. The elimination uses two elementary column operations.
-/

noncomputable section
namespace LanglandsAutomorphic.TateAndAdjoint.RankTwo
open Matrix Casselman

variable {R K : Type*} [CommRing R] [Field K]

theorem in_borel (g : GL₂ K) (hg : g.val 1 0 = 0) : g ∈ plus.borel := by
  have nz := GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at nz
  have h := right_ne_zero_of_mul nz
  refine ⟨g.val 0 1 / g.val 1 1, (Units.mk0 _ (left_ne_zero_of_mul nz),Units.mk0 _ h), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torus,diag,plus,up,hg,div_mul_cancel₀ _ h]

namespace Chart
variable (C : Chart R K)

/-- Valuation ring property expressed in terms of the fraction field. -/
def Comparable : Prop :=
  ∀ x y : K, (∃ r, x = y * C.f r) ∨ (∃ r, y = x * C.f r)

theorem eliminate (v : C.Comparable) (g : GL₂ K) :
    ∃ k ∈ C.group 0, (g * k).val 1 0 = 0 := by
  rcases v (g.val 1 0) (g.val 1 1) with ⟨x,h⟩ | ⟨y,h⟩
  · refine ⟨_, C.down_group (show C.π ^ 0 ∣ -x by simp), ?_⟩
    simp [down, Matrix.mul_apply, Fin.sum_univ_two, h]
  · refine ⟨_, (C.group 0).mul_mem (C.up_group (show C.π ^ 0 ∣ 1-y by simp))
      (C.down_group (show C.π ^ 0 ∣ -1 by simp)), ?_⟩
    simp [up, down, Matrix.mul_apply, Fin.sum_univ_two, h]

theorem iwasawa (v : C.Comparable) (g : GL₂ K) :
    ∃ x : K, ∃ m : T K, ∃ k ∈ C.group 0, g = up x * torus m * k := by
  obtain ⟨k,hk,h⟩ := C.eliminate v g
  obtain ⟨x,m,e⟩ := in_borel (g*k) h
  exact ⟨x,m,k⁻¹,(C.group 0).inv_mem hk,(eq_mul_inv_iff_mul_eq).mpr e⟩

variable [TopologicalSpace (GL₂ K)] [IsTopologicalGroup (GL₂ K)]
    [TopologicalSpace (T K)] [IsTopologicalGroup (T K)]

omit [TopologicalSpace (T K)] [IsTopologicalGroup (T K)] in
theorem finiteFlags (v : C.Comparable) (hc : IsCompact (C.group 0 : Set (GL₂ K)))
    (d : T K →* ℂˣ) : (plus.parabolic d).FiniteFlags := by
  intro H _
  let U : GL₂ K → Set (GL₂ K) := fun s => {x | s⁻¹ * x ∈ H}
  have hU : ∀ s, IsOpen (U s) := fun _ => H.isOpen.preimage (continuous_const.mul continuous_id)
  have cover : (C.group 0 : Set (GL₂ K)) ⊆ ⋃ s, U s := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, by show x⁻¹ * x ∈ H; rw [inv_mul_cancel]; exact H.one_mem⟩
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover U hU cover
  refine ⟨S,fun g => ?_⟩
  obtain ⟨x,m,k,hk,rfl⟩ := C.iwasawa v g
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp (hS hk)
  obtain ⟨hs,h⟩ := Set.mem_iUnion.mp hs
  refine ⟨plus.root d x,m,s,hs,s⁻¹ * k,h,?_⟩
  rw [mul_inv_cancel_left, mul_assoc]
  rfl

/-- The GL₂ regression with the finite flags supplied by Iwasawa decomposition. -/
def second [IsLocalRing R] (v : C.Comparable) (hc : IsCompact (C.group 0 : Set (GL₂ K)))
    (L : Levels (GL₂ K)) (hL : ∀ i, (L.K i).toSubgroup = C.group (i+1))
    (hT : diagonalBasis L) (ho : IsOpen (C.integralTorus : Set (T K)))
    (ht : IsCompact (C.integralTorus : Set (T K)))
    (d : T K →* ℂˣ) (hd : LeviTopology (plus.parabolic d))
    (hd' : LeviTopology (minus.parabolic d⁻¹))
    (χ η : T K →* ℂˣ) (hχ : C.Unramified χ)
    (unitary : ∀ m, starRingEnd ℂ (χ m : ℂ) = ((χ m)⁻¹ : ℂˣ).val)
    (μ : (plus.parabolic d).FlagIntegral) :
    ((plus.parabolic d).i (line χ)).IntertwiningMap ((plus.parabolic d).i (line η)) ≃ₗ[ℂ]
    (line χ).IntertwiningMap ((minus.parabolic d⁻¹).r ((plus.parabolic d).i (line η))) :=
  C.principalSecond L hL hT ho ht d hd hd' χ η hχ unitary μ (C.finiteFlags v hc d)

end Chart
end LanglandsAutomorphic.TateAndAdjoint.RankTwo
