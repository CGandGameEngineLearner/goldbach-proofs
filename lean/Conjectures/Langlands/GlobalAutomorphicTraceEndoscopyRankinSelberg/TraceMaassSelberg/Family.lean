
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Diagonal
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.PointSpectrum


noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
open Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {C : Type} [Fintype C] {J : Jacobi C}
  {E : ℂ → Wave C} {M : ℂ → ℂ} {u v : ℂ} {ψ : Wave C}

/-- At a collision, move the incoming parameter in a punctured neighborhood.
The fiber of z ↦ z+1/z has at most two nonzero points. -/
theorem regular_eigenvalues (hu : u ≠ 0) (b : ℂ) :
    ∀ᶠ z in 𝓝[≠] u, eigenvalue z ≠ b := by
  have hz : Tendsto (fun z : ℂ => z) (𝓝[≠] u) (𝓝 u) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  by_cases e : eigenvalue u = b
  · have h₂ : ∀ᶠ z in 𝓝[≠] u, z*u ≠ 1 := by
      by_cases h : u*u = 1
      · filter_upwards [eventually_mem_nhdsWithin] with z hzu
        exact fun h' => hzu (mul_right_cancel₀ hu (h'.trans h.symm))
      exact (hz.mul_const u).eventually_ne h
    filter_upwards [h₂, eventually_mem_nhdsWithin, hz.eventually_ne hu] with z hzu hne hn
    intro he
    have h := eigen_difference hn hu
    rw [he,e,sub_self,mul_zero] at h
    exact mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hzu) h.symm
  · have hc : ContinuousAt eigenvalue u := by unfold eigenvalue; fun_prop (disch := assumption)
    exact (hc.tendsto.comp hz).eventually_ne e

theorem family_cusp_orthogonal (hf : ∀ᶠ z in 𝓝 u, Eisenstein J z (M z) (E z))
    (hc : ∀ x, ContinuousAt (fun z => E z x) u) (hψ : J.Eigen v ψ)
    (hcusp : constantTerm ψ = 0) (T : ℕ) :
    ⟪packet J.w T ψ, packet J.w T (E u)⟫_ℂ = 0 := by
  rw [hilbert_pairing J.pos]
  have ht : Tendsto (fun z => pairing J.w T (E z) ψ) (𝓝[≠] u) (𝓝 (pairing J.w T (E u) ψ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (pairing_continuous J.w T ψ hc).tendsto
  apply tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds,
    regular_eigenvalues hf.self_of_nhds.nonzero (conj (eigenvalue v))] with z hz he
  exact J.cusp_orthogonal hz.eigen hψ hcusp he T

/-- First apply Arthur truncation in raw coordinates, then pass to counting ℓ²
by multiplying by the square root of the measure. -/
theorem raw_truncation {q : ℝ} (hq : 0 < q) (w : ℝ) (T : ℕ) (φ : Wave C)
    (x : Domain C Unit) :
    density w x * normalize q (arthur T (induce q φ)) x = packet w T φ x := by
  have hs : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  by_cases h : height x ≤ T <;>
    simp [packet, truncated, normalize, cut, h, induce, hs]

theorem raw_constant {m : ℂ} {φ : Wave C} (h : Eisenstein J u m φ)
    (q : ℝ) (n : ℕ) :
    constantTerm (induce q φ) (Sum.inr ((),n)) =
    (Real.sqrt q : ℂ)^n * (u^n + m*(u⁻¹)^n) :=
  congrArg ((Real.sqrt q : ℂ)^n * ·) (h.constant n)

theorem unitary_away_from_endpoints {m : ℂ} {φ : Wave C} (h : Eisenstein J u m φ)
    (hu : ‖u‖ = 1) (hp : u ≠ 1) (hn : u ≠ -1) : ‖m‖ = 1 := by
  apply h.unitary hu
  intro he
  have hh := unit_product hu
  rw [← he, ← sq] at hh
  exact (sq_eq_one_iff.mp hh).elim hp hn

end LanglandsAutomorphic.TraceMaassSelberg
