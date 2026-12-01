import Lib.CM.Colmez.PeriodChartChange
import Lib.CM.Colmez.DegreeTransport

/-!
# The Faltings height does not depend on the chart

Let `A` be a commutative group scheme over `Spec 𝓞 K` and `z`, `z'` two charts at the origin of
its generic fibre with the same index set `ι`. If the Lie lattice in the chart `z` is finitely
generated, every Faltings height of `A` computed in the chart `z` is a Faltings height of `A`
computed in the chart `z'` (`IsFaltingsHeight.of_chart`): the Lie lattices correspond under the
change of chart (`map_chartChangeEquiv_lieLattice`), the period matrices by the chain rule
(`fderiv_chart_eq_mulVec`), and the Arakelov degree is invariant under the transport
(`deg_ofPeriods_mul_map`).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A] {ι : Type} [Fintype ι] [DecidableEq ι]
  {V V' : A.left.Opens} {z : ι → Γ(A.left, V)} {z' : ι → Γ(A.left, V')}
  {m m' : O → Matrix ι ι (of K)}

omit [NumberField K] in
/-- The degree for a period family depends only on the period matrices. -/
lemma deg_ofPeriods_congr [NumberField K] {P P' : (K →+* ℂ) → Matrix ι ι ℂ} (h : P = P')
    (hP : ∀ σ, (P σ).det ≠ 0) (hP' : ∀ σ, (P' σ).det ≠ 0) (κ : (K →+* ℂ) → ℝ)
    (hκ : ∀ σ, 0 < κ σ) (E : Submodule (𝓞 K) (ι → K)) :
    deg (HermFam.ofPeriods P hP κ hκ) E = deg (HermFam.ofPeriods P' hP' κ hκ) E := by
  subst h
  rfl

/-- **The Faltings height does not depend on the chart.** -/
theorem IsFaltingsHeight.of_chart (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart A (genericBase K) V' z' m') (hE : (lieLattice A z).FG) {x : ℝ}
    (h : IsFaltingsHeight A z x) : IsFaltingsHeight A z' x := by
  obtain ⟨P, hP, κ, hκ, h_per, rfl⟩ := h
  let f : (ι → K) ≃ₗ[K] (ι → K) := chartChangeEquiv z' hz hz' (genDualBase_eq K)
  let G : Matrix ι ι K := LinearMap.toMatrix' (f : (ι → K) →ₗ[K] (ι → K))
  let H : Matrix ι ι K := LinearMap.toMatrix' (f.symm : (ι → K) →ₗ[K] (ι → K))
  have hHG : H * G = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    ext x : 1
    simp
  have hGH : G * H = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    ext x : 1
    simp
  have hHGσ (σ : K →+* ℂ) : H.map σ * G.map σ = 1 := by
    rw [← Matrix.map_mul, hHG, Matrix.map_one _ (map_zero σ) (map_one σ)]
  have hGHσ (σ : K →+* ℂ) : G.map σ * H.map σ = 1 := by
    rw [← Matrix.map_mul, hGH, Matrix.map_one _ (map_zero σ) (map_one σ)]
  have hH_det (σ : K →+* ℂ) : (H.map σ).det ≠ 0 := fun h0 ↦ by
    have := congrArg Matrix.det (hHGσ σ)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  let P' : (K →+* ℂ) → Matrix ι ι ℂ := fun σ ↦ P σ * H.map σ
  have hP' (σ : K →+* ℂ) : (P' σ).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (hP σ) (hH_det σ)
  refine ⟨P', hP', κ, hκ, fun σ ↦ ?_, ?_⟩
  · -- the same uniformising family is a period datum in the chart `z'`
    obtain ⟨e, Λ, D, h_ker, h_surj, h_hol, h_fund, h_κ, h_der, h_rest⟩ := h_per σ
    refine ⟨e, Λ, D, h_ker, h_surj, h_hol, h_fund, h_κ, fun w i ↦ ?_, h_rest⟩
    have h_chain := congrFun
      (fderiv_chart_eq_mulVec hz hz' σ e (h_hol 0) ((P' σ).mulVec w)) i
    rw [h_chain]
    have h_inner : (fun k ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z k) (of ℂ) (e v).left) 0
        ((P' σ).mulVec w)) = (H.map σ).mulVec w := by
      funext k
      rw [← Matrix.mulVec_mulVec]
      exact h_der ((H.map σ).mulVec w) k
    rw [h_inner, Matrix.mulVec_mulVec, hGHσ σ, Matrix.one_mulVec]
  · -- the degrees agree
    have hP'' (σ : K →+* ℂ) : (P' σ * G.map σ).det ≠ 0 := by
      rw [Matrix.mul_assoc, hHGσ σ, Matrix.mul_one]
      exact hP σ
    have h_mul := deg_ofPeriods_mul_map P' hP' κ hκ f hP'' hE
    have h_eq : (fun σ ↦ P' σ * G.map σ) = P := funext fun σ ↦ by
      rw [Matrix.mul_assoc, hHGσ σ, Matrix.mul_one]
    rw [deg_ofPeriods_congr h_eq hP'' hP κ hκ, map_chartChangeEquiv_lieLattice z' hz hz'] at h_mul
    simp only [faltingsHeightInChart]
    rw [h_mul]

end New.Arakelov
