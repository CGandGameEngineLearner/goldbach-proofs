module

public import EHP.PointwiseProjectionDeficit

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal

namespace EHP

theorem polynomial_intersection_bound_of_sin (p : ℂ[X]) (hp : p.Monic)
    (θ : ℝ) (hθ : Real.sin ((p.natDegree:ℝ)*θ)≠0) (h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im=0} θ h ≤ p.natDegree := by
  have he : (Complex.exp ((θ:ℂ)*Complex.I)^p.natDegree).im=
      Real.sin ((p.natDegree:ℝ)*θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul,mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((p.natDegree:ℝ)*θ)
  obtain ⟨hf,hc⟩ := realSlice_ncard_le_of_direction p hp (Complex.exp_ne_zero _)
    (by rwa [he]) h
  rw [polynomial_intersection_count_eq,← hf.cast_ncard_eq]
  exact_mod_cast hc

theorem sampled_direction_injective (m k : ℕ) (hm : 0 < m) (ψ : ℝ) :
    Function.Injective (fun θ : ℝ => θ-(ψ-(k:ℝ)*θ)/(m:ℝ)) := by
  have hm0 : (0:ℝ)<m := by exact_mod_cast hm
  intro x y h
  have he : ((m:ℝ)+(k:ℝ))*(x-y)=0 := by
    have hh := congrArg (fun t : ℝ => t*(m:ℝ)) h
    field_simp at hh
    nlinarith
  have hmk : (m:ℝ)+(k:ℝ)≠0 := ne_of_gt (by positivity)
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hmk)

theorem ae_sampled_directions (m k : ℕ) (hm : 0 < m) (ψ : ℝ) :
    ∀ᵐ θ : ℝ,
      Real.sin ((m:ℝ)*(θ-(ψ-(k:ℝ)*θ)/(m:ℝ)))≠0 ∧
      ∀ u ∈ nthRootsFinset (2*m) (1:ℂ),
        normalProjection (θ-(ψ-(k:ℝ)*θ)/(m:ℝ)) u≠0 := by
  have hinj := sampled_direction_injective m k hm ψ
  have hs : ∀ᵐ θ : ℝ, Real.sin ((m:ℝ)*(θ-(ψ-(k:ℝ)*θ)/(m:ℝ)))≠0 := by
    rw [ae_iff]
    simpa only [not_not,mem_preimage,mem_ofPred_eq] using!
      ((countable_zero_slice_directions m hm).preimage hinj).measure_zero volume
  have hu : ∀ᵐ θ : ℝ, ∀ u ∈ nthRootsFinset (2*m) (1:ℂ),
      normalProjection (θ-(ψ-(k:ℝ)*θ)/(m:ℝ)) u≠0 := by
    apply (eventually_all_finset _).mpr
    intro u hum
    have hn2 : 0 < 2*m := by omega
    have hunorm : ‖u‖=1 := Complex.norm_eq_one_of_pow_eq_one
      ((mem_nthRootsFinset hn2 1).mp hum) hn2.ne'
    have hun : u≠0 := by intro hz; simp [hz] at hunorm
    rw [ae_iff]
    simpa only [not_not,mem_preimage,mem_ofPred_eq] using!
      ((countable_zero_projection_directions u hun).preimage hinj).measure_zero volume
  exact hs.and hu

end EHP
