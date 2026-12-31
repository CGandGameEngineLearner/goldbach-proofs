import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PerturbProfiles
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PerturbTaylor

noncomputable section
namespace GLim.Perturbation
open MeasureTheory Set Filter Topology

variable {A d δ R t : ℝ} {m : ℕ} {f : ℂ → ℂ}
variable {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
variable {V : X → ℝ} {shift : X × ℂ → X}

lemma scales (A R : ℝ) (hδ : 0 < δ) :
    ∃ (t : ℝ) (m : ℕ), 0 ≤ t ∧ t < 1 ∧ A*Real.exp ((R+1)^2/2)*((1-t)*R) ≤ δ/2 ∧
       (1-t)⁻¹*t^m*A ≤ min 1 (δ/2) := by
  let g := fun t : ℝ => A*Real.exp ((R+1)^2/2)*((1-t)*R)
  have hg : Continuous g := by unfold g; fun_prop
  have ht : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t ∧ t < 1 ∧ g t < δ/2 := by
    have hh : g 1 < δ/2 := by simp [g,hδ]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hg.continuousAt.preimage_mem_nhds (gt_mem_nhds hh))]
      with t h₁ h₂ h₃ using ⟨h₁,h₂,h₃⟩
  obtain ⟨t,ht,ht',hl⟩ := ht.exists
  have hp : Tendsto (fun m : ℕ => (1-t)⁻¹*t^m*A) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht').const_mul
      (1-t)⁻¹).mul_const A
  obtain ⟨m,hm⟩ := (hp.eventually (gt_mem_nhds (show 0 < min 1 (δ/2) by positivity))).exists
  exact ⟨t,m,ht.le,ht',hl.le,le_of_lt hm⟩

lemma exp_cancel (x y : ℝ) :
    x * Real.exp (y/2) * Real.exp (-y/2) = x := by
  rw [mul_assoc,← Real.exp_add,show y/2 + -y/2 = 0 by ring,Real.exp_zero,mul_one]

lemma unweight {x y : ℝ} (h : x*Real.exp (-y/2) ≤ A) :
    x ≤ A*Real.exp (y/2) := by
  rw [← mul_le_mul_iff_left₀ (Real.exp_pos (-y/2)),exp_cancel]
  exact h

lemma polynomial_control (hA : 0 ≤ A) (hf : Differentiable ℂ f) (hg : growth A f)
    (ht : 0 ≤ t) (ht' : t < 1) (he : (1-t)⁻¹*t^m*A ≤ min 1 (δ/2)) (z : ℂ) :
    ‖(trunc f t m).eval z‖*Real.exp (-‖z‖^2/2) ≤ A+1 ∧
    |‖(trunc f t m).eval z‖*Real.exp (-‖z‖^2/2) -
      ‖f ((t:ℂ)*z)‖*Real.exp (-‖z‖^2/2)| ≤ δ/2 := by
  have hh := mul_le_mul_of_nonneg_right (trunc_remainder hf hg hA ht ht' m z)
    (Real.exp_pos (-‖z‖^2/2)).le
  rw [exp_cancel] at hh
  have hu : ‖(t:ℂ)*z‖ ≤ ‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_of_le_one_left (norm_nonneg _) ht'.le
  have hb : ‖f ((t:ℂ)*z)‖*Real.exp (-‖z‖^2/2) ≤ A := by
    have hh' := (hg ((t:ℂ)*z)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu 2) zero_le_two)) hA)
    exact (mul_le_mul_of_nonneg_right hh' (Real.exp_pos _).le).trans_eq (exp_cancel _ _)
  have hl : |‖(trunc f t m).eval z‖*Real.exp (-‖z‖^2/2) -
      ‖f ((t:ℂ)*z)‖*Real.exp (-‖z‖^2/2)| ≤ min 1 (δ/2) := by
    rw [← sub_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (Real.exp_pos _).le).trans
      (hh.trans he)
  exact ⟨by linarith [(abs_le.mp (hl.trans (min_le_left _ _))).2],hl.trans (min_le_right _ _)⟩

omit [MeasurableSpace X] in
lemma entire_profiles (hA : 0 ≤ A)
    (h : ∀ a : X, ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ z, ‖f z‖*Real.exp (-‖z‖^2/2) = V (shift (a,z)))
    (hb : ∀ x, V x ≤ A) : Profiles V shift (A+1) := by
  intro R δ _ hδ
  obtain ⟨t,m,ht,ht',hl,he⟩ := scales A R hδ
  refine ⟨m,m*(A*Real.exp (1/2)),by positivity,fun a => ?_⟩
  obtain ⟨f,hf,hv⟩ := h a
  have hg : growth A f := fun z => unweight ((hv z).trans_le (hb _))
  have hu := polynomial_control hA hf hg ht ht' he
  refine ⟨trunc f t m,trunc_degree _ _ _,trunc_growth hf hg hA ht ht'.le _,fun z => (hu z).1,
    fun z hz => ?_⟩
  have h₁ : |‖f ((t:ℂ)*z)‖*Real.exp (-‖z‖^2/2) - V (shift (a,z))| ≤ δ/2 := by
    rw [← hv,← sub_mul,abs_mul,abs_of_pos (Real.exp_pos _),abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (by linarith [sq_nonneg ‖z‖] : -‖z‖^2/2 ≤ 0))).trans
      ((abs_norm_sub_norm_le _ _).trans ((compact_diff hf hg hA ht ht'.le hz).trans hl))
  exact (abs_sub_le _ _ _).trans ((add_le_add (hu z).2 h₁).trans_eq (by ring))

theorem entire_sections (hA : 0 ≤ A) (hm : Measurable V) (hp : ∀ᵐ x ∂ρ, 0 < V x)
    (hi : Integrable (fun x => Real.log (V x)^2) ρ)
    (hd : (∫ x, Real.log (V x)^2 ∂ρ) ≤ d) (hm' : Measurable shift)
    (hs : ∀ z : ℂ, MeasurePreserving (fun a => shift (a,z)) ρ ρ)
    (h : ∀ a : X, ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ z, ‖f z‖*Real.exp (-‖z‖^2/2) = V (shift (a,z)))
    (hb : ∀ x, V x ≤ A) : Power.Sections d :=
  profiles_sections (by positivity : 0 ≤ A+1) hm hp hi hd hm' hs (entire_profiles hA h hb)

theorem centered_sections (hA : 0 ≤ A) (hm : Measurable V) (hp : ∀ᵐ x ∂ρ, 0 < V x)
    {c : ℝ} (hi : Integrable (fun x => (Real.log (V x)-c)^2) ρ)
    (hd : (∫ x, (Real.log (V x)-c)^2 ∂ρ) ≤ d) (hm' : Measurable shift)
    (hs : ∀ z : ℂ, MeasurePreserving (fun a => shift (a,z)) ρ ρ)
    (h : ∀ a : X, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ z, ‖g z‖*Real.exp (-‖z‖^2/2) = V (shift (a,z)))
    (hb : ∀ x, V x ≤ A) : Power.Sections d := by
  let k := Real.exp (-c)
  have hk : 0 < k := Real.exp_pos _
  have he : (fun x => Real.log (k*V x)^2) =ᵐ[ρ] fun x => (Real.log (V x)-c)^2 := by
    filter_upwards [hp] with x hx
    rw [Real.log_mul hk.ne' hx.ne',show Real.log k = -c from Real.log_exp _]
    ring
  refine entire_sections (V := fun x => k*V x) (mul_nonneg hk.le hA)
    (measurable_const.mul hm) (hp.mono fun x hx => mul_pos hk hx) (hi.congr he.symm)
    ((integral_congr_ae he).trans_le hd) hm' hs ?_
    (fun x => mul_le_mul_of_nonneg_left (hb x) hk.le)
  intro a
  obtain ⟨g,hg,hv⟩ := h a
  refine ⟨fun z => (k:ℂ)*g z,by fun_prop,fun z => ?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,mul_assoc,hv]

end GLim.Perturbation
end
