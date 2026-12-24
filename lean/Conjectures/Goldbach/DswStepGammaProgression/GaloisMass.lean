import Conjectures.Goldbach.DswStepGammaProgression.Tiers

noncomputable section
open Finset Equiv GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime]
variable {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} {T U : ℕ → ℤ} {z : ℂ_[p]}
variable {R S : ℝ} {n m : ℕ}
variable {l t : ℕ} [NeZero l]

def rootProduct (s : Finset ℂ_[p]) (a : ℂ_[p] → ℕ) := ∏ x ∈ s,x ^ a x

lemma PowerData.fixed_product (h : PowerData T s a b) (σ : ℂ_[p] ≃+* ℂ_[p]) :
    σ (rootProduct s a) = rootProduct s a := by
  let u := s.filter fun x => a x ≠ 0
  have he : rootProduct s a = ∏ x ∈ u,x^a x := by
    symm
    refine prod_subset (filter_subset _ _) ?_
    intro x hx h'
    rw [show a x = 0 from Classical.byContradiction fun hh => h' (mem_filter.mpr ⟨hx,hh⟩),pow_zero]
  have hu (τ : ℂ_[p] ≃+* ℂ_[p]) (x) (hx : x ∈ u) :
      τ x ∈ u ∧ a (τ x) = a x := by
    obtain ⟨hl,hr⟩ := mem_filter.mp hx
    have hm := (h.active hl (.inl hr) τ).1
    have hk := (h.mass_stable τ x).1
    rw [massAt,massAt,ite_eq_left hm,ite_eq_left hl] at hk
    exact ⟨mem_filter.mpr ⟨hm,hk ▸ hr⟩,hk⟩
  rw [he,map_prod]
  refine prod_nbij' σ σ.symm (fun x hx => (hu σ x hx).1) (fun x hx => (hu σ.symm x hx).1)
    (fun x _ => σ.symm_apply_apply x) (fun x _ => σ.apply_symm_apply x) ?_
  intro x hx
  rw [map_pow,(hu σ x hx).2]

lemma PowerData.det_bound (h : PowerData T s a b) (ι : ℂ_[p] ≃+* ℂ) :
    1 ≤ ‖rootProduct s a‖ * ‖ι (rootProduct s a)‖ := by
  have hi : IsIntegral ℤ (rootProduct s a) := by
    refine IsIntegral.prod _ fun x hx => ?_
    by_cases ha : a x = 0
    · rw [ha,pow_zero]
      exact isIntegral_one
    exact (h.integral hx (.inl ha)).pow _
  have h0 : rootProduct s a ≠ 0 :=
    prod_ne_zero_iff.mpr fun x hx => pow_ne_zero _ (by rintro rfl;exact h.1 hx)
  exact invariant_product hi h0 h.fixed_product ι

def light (R : ℝ) (s : Finset ℂ_[p]) :=
  s.filter fun z => 1 < ‖z‖ * R

lemma PowerData.radius_bound (h : PowerData T s a b) (hR : 0 ≤ R) :
    ‖rootProduct s a‖ * R^(∑ x ∈ s,a x) ≤ R^(∑ x ∈ light R s,a x) := by
  unfold rootProduct light
  rw [norm_prod,← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib,prod_filter]
  refine prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro x hx
  rw [norm_pow,← mul_pow]
  split
  · by_cases ha : a x = 0
    · rw [ha,pow_zero,pow_zero]
    have hu := integral_norm_le_one (h.integral hx (.inl ha))
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hR hu) _
  · rename_i hh
    exact pow_le_one₀ (by positivity) (le_of_not_gt hh)

lemma PowerData.arch_bound (_h : PowerData T s a b) (ι : ℂ_[p] ≃+* ℂ) (_hS : 0 ≤ S)
    (hw : ∀ x ∈ s, a x ≠ 0 → ‖ι x‖ ≤ S) :
    ‖ι (rootProduct s a)‖ ≤ S^(∑ x ∈ s,a x) := by
  rw [rootProduct,map_prod,norm_prod,← prod_pow_eq_pow_sum]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro x hx
  rw [map_pow,norm_pow]
  by_cases ha : a x = 0
  · rw [ha,pow_zero,pow_zero]
  exact pow_le_pow_left₀ (norm_nonneg _) (hw x hx ha) _

lemma PowerData.compare (h : PowerData T s a b) (ι : ℂ_[p] ≃+* ℂ)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hw : ∀ x ∈ s, a x ≠ 0 → ‖ι x‖ ≤ S) :
    R^(∑ x ∈ s,a x) ≤ R^(∑ x ∈ light R s,a x) * S^(∑ x ∈ s,a x) := by
  have hh := mul_le_mul (h.radius_bound hR) (h.arch_bound ι hS hw) (norm_nonneg _)
    (pow_nonneg hR _)
  rw [mul_right_comm _ (R^_) _] at hh
  exact (le_mul_of_one_le_left (pow_nonneg hR _) (h.det_bound ι)).trans hh

lemma radius_twenty (p l t : ℕ) [Fact p.Prime] :
    (GpFruit.radius p t ^ l)^20 = ((p^l:ℕ):ℝ)^(20*(t+2)) := by
  rw [GpFruit.radius,GpFruit.Raw.Canonical.rate,inv_pow (p:ℝ) (t+2),inv_inv,Nat.cast_pow,← pow_mul,
    ← pow_mul,← pow_mul]
  ring

lemma compare_powers {q R : ℝ} {j k t m : ℕ} (hq : 1 < q) (hR : 0 ≤ R)
    (he : R^20 = q^(20*(t+2))) (h : R^j ≤ R^k * (Real.sqrt q^m)^j) :
    20*(t+2)*j ≤ 20*(t+2)*k + 10*m*j := by
  have hp := zero_lt_one.trans hq
  have hu := pow_le_pow_left₀ (pow_nonneg hR _) h 20
  have hs : (Real.sqrt q)^20 = q^10 := by
    rw [show 20 = 2*10 by rfl,pow_mul,Real.sq_sqrt hp.le]
  rw [pow_right_comm R j 20,mul_pow,pow_right_comm R k 20,he,
    pow_right_comm _ j 20,pow_right_comm _ m 20,hs,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    ← pow_add] at hu
  rw [mul_assoc 10]
  exact (pow_le_pow_iff_right₀ hq).mp hu

theorem PowerData.mass_bound (h : PowerData T s a b)
    (hg : Orbit.Growth (Real.sqrt (p^l:ℕ)) t T) :
    (t+12)*(∑ x ∈ s,a x) ≤ 11*(t+2)*(∑ x ∈ light (GpFruit.radius p t^l) s,a x) := by
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  have hq : 1 < ((p^l:ℕ):ℝ) := Nat.one_lt_cast.mpr
    (one_lt_pow₀ (Fact.out : p.Prime).one_lt (NeZero.ne l))
  have hs : 0 < Real.sqrt (p^l:ℕ) := Real.sqrt_pos_of_pos (zero_lt_one.trans hq)
  have hr := (pow_pos (GpFruit.radius_pos p t) l).le
  have hm := h.compare ι hr (pow_nonneg hs.le (t+1)) fun _ hx ha =>
    h.poles ι hs hg hx (.inl ha)
  have he := compare_powers hq hr (radius_twenty p l t) hm
  linarith only [he,Nat.zero_le ((9*t+9)*(∑ x ∈ s,a x))]
