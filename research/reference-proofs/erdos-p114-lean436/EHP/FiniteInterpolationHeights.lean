module

public import EHP.SliceParameterContinuity
public import Mathlib.Topology.Order.Monotone

@[expose] public section
noncomputable section
open Set MeasureTheory Polynomial Complex

namespace EHP

/-- A set of positive measure in an interval has two points of its closure
separated by at least its measure. Taking limits avoids losing a factor
in the reciprocal separation of the two slices. -/
theorem separated_heights_in_closure (E : Set ℝ) (H d : ℝ) (hd : 0<d)
    (hsub : E⊆Ioo 0 H) (hvol : ENNReal.ofReal d≤volume E) :
    ∃ h₀∈closure E, ∃ h₁∈closure E, 0≤h₀ ∧ h₁≤H ∧ d≤h₁-h₀ := by
  have he : E.Nonempty := by
    by_contra! hempty
    rw [hempty,measure_empty,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at hvol
    exact hd.not_ge hvol
  have hlo : BddBelow E := ⟨0,fun _ hx => (hsub hx).1.le⟩
  have hhi : BddAbove E := ⟨H,fun _ hx => (hsub hx).2.le⟩
  have hc : E⊆Icc (sInf E) (sSup E) :=
    fun x hx => ⟨csInf_le hlo hx,le_csSup hhi hx⟩
  have hwidth := hvol.trans (measure_mono hc)
  rw [Real.volume_Icc] at hwidth
  obtain ⟨x,hx⟩ := he
  refine ⟨sInf E,csInf_mem_closure ⟨x,hx⟩ hlo,sSup E,csSup_mem_closure ⟨x,hx⟩ hhi,
    le_csInf ⟨x,hx⟩ (fun _ ht => (hsub ht).1.le),
    csSup_le ⟨x,hx⟩ (fun _ ht => (hsub ht).2.le),?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr ((hc hx).1.trans (hc hx).2))).mp hwidth

private theorem p114_coeff_closure_aux (F : ℝ × ℝ → ℝ) (hf : Continuous F)
    (θ : ℝ) (E : Set ℝ) (K : ℝ) (he : ∀ t ∈ E, |F (θ,t)| ≤ K)
    (h : ℝ) (hh : h ∈ closure E) : |F (θ,h)| ≤ K := by
  have hp : Continuous (fun t : ℝ => (θ, t)) := continuous_const.prodMk continuous_id
  have hc : Continuous (fun t : ℝ => |F (θ,t)|) := (hf.comp hp).abs
  have hs : IsClosed {t : ℝ | |F (θ,t)| ≤ K} := isClosed_le hc continuous_const
  have sub : E ⊆ {t : ℝ | |F (θ,t)| ≤ K} := fun t ht => he t ht
  exact (closure_minimal sub hs) hh

/-- Coefficient constraints on a family of parallel real slices extend
to its limiting heights, including the extreme heights of the closure. -/
theorem realSlice_coeff_bound_closure (Q : ℂ[X]) (θ : ℝ) (E : Set ℝ)
    (k : ℕ) (K : ℕ → ℝ)
    (hK : ∀ h∈E, ∀ j<k, |(realSlice Q (Complex.exp ((θ:ℂ)*I)) h).coeff j|≤K j) :
    ∀ h∈closure E, ∀ j<k, |(realSlice Q (Complex.exp ((θ:ℂ)*I)) h).coeff j|≤K j := by
  intro h hh j hj
  exact p114_coeff_closure_aux
    (fun t : ℝ × ℝ => (realSlice Q (Complex.exp ((t.1 : ℂ) * I)) t.2).coeff j)
    (continuous_realSlice_coeff Q j) θ E (K j) (fun t ht => hK t ht j hj) h hh

end EHP
