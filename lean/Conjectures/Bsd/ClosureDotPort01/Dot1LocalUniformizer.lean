import Conjectures.Goldbach.BsdClosurePlaceUnramLeInvP
noncomputable section
namespace Dot1Sha.LocalUniformizer
open Conjectures.Bsd.SeedPlace NumberField Module Filter Real
open scoped Conjectures.Bsd.SeedPlace
variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

abbrev ee (v : FinEmb K p) : ℕ := (padCenter v).ramificationIdx ℤ
def rad (v : FinEmb K p) : ℝ := exp (-log p.val / ee v)
lemma ee_pos (v : FinEmb K p) : 0 < ee v := (padCenter v).ramificationIdx_pos ℤ
lemma rad_pos (v : FinEmb K p) : 0 < rad v := exp_pos _
lemma rad_lt (v : FinEmb K p) : rad v < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (log_pos (by exact_mod_cast p.prop.one_lt)))
    (by exact_mod_cast ee_pos v))
lemma rad_pow (v : FinEmb K p) : rad v ^ ee v = ‖(p.val : Cp p)‖ := by
  have he : (ee v : ℝ) ≠ 0 := by exact_mod_cast (ee_pos v).ne'
  rw [rad, ← exp_nat_mul, mul_div_cancel₀ _ he, exp_neg, exp_log, cp_norm_p]
  exact_mod_cast p.prop.pos
lemma center_factor (v : FinEmb K p) :
    ∃ I, Ideal.span {(p.val : 𝓞 K)} = padCenter v ^ ee v * I ∧ ¬ I ≤ padCenter v := by
  have m : (padBase p).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p.val : 𝓞 K)} := by
    simp [padBase, Ideal.map_span]
  have hn : (padBase p).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by rw [m]; simp [p.prop.ne_zero]
  have hu : ¬ IsUnit (padCenter v) := by rw [Ideal.isUnit_iff]; exact Ideal.IsPrime.ne_top inferInstance
  rw [ee, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hn, ← m]
  simp only [← Ideal.dvd_iff_le]
  exact (FiniteMultiplicity.of_not_isUnit hu hn).exists_eq_pow_mul_and_not_dvd
lemma le_rad_int (v : FinEmb K p) (x : 𝓞 K) (hx : x ∈ padCenter v) : ‖v x‖ ≤ rad v := by
  obtain ⟨I,hi,hn⟩ := center_factor v
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ I, y ∉ padCenter v := Set.not_subset.mp hn
  rw [mem_padCenter,not_lt] at hy'
  have hz : x ^ ee v * y ∈ Ideal.span {(p.val : 𝓞 K)} :=
    hi.symm ▸ Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) hy
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hz
  apply le_of_pow_le_pow_left₀ (ee_pos v).ne' (rad_pos v).le
  rw [rad_pow]
  have h := congrArg (fun t : 𝓞 K => ‖v t‖) hz
  simp [norm_mul] at h
  calc
    _ ≤ _ * ‖v y‖ := le_mul_of_one_le_right (by positivity) hy'
    _ ≤ _ := h.le.trans (mul_le_of_le_one_right (norm_nonneg _) (finEmb_norm_le_one ..))
lemma exists_uniform_int (v : FinEmb K p) : ∃ x : 𝓞 K, ‖v x‖ = rad v := by
  by_contra! hn
  have h : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ padCenter v ^ n, ‖v (x : 𝓞 K)‖ < rad v ^ n := by
    intro n hp
    induction n, Nat.pos_of_ne_zero hp using Nat.le_induction with
    | base => simpa only [pow_one] using fun x hx => (le_rad_int v x hx).lt_of_ne (hn x)
    | succ n hp ih =>
      rw [pow_succ,pow_succ]
      intro x hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro y hy z hz
        have := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (ih (by omega) y hy)
          (le_rad_int v z hz) (norm_nonneg _) (rad_pos v)
        simpa [norm_mul] using this
      · intro y z h₁ h₂
        change ‖v (↑y+↑z)‖ < _
        rw [map_add]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..) (max_lt h₁ h₂)
  obtain ⟨I,hi,_⟩ := center_factor v
  have m : (p.val : 𝓞 K) ∈ padCenter v ^ ee v :=
    (Ideal.mul_le_left (J := I)) (by rw [← hi]; exact Ideal.mem_span_singleton_self _)
  simpa [rad_pow] using h _ (ee_pos v).ne' _ m
lemma le_rad (v : FinEmb K p) {x : K} (hx : ‖v x‖ < 1) : ‖v x‖ ≤ rad v := by
  obtain ⟨y,hy,_⟩ := weak_single v x hx.le (fun _ => rad v) (fun _ => rad_pos v)
  have hY : y ∈ padCenter v := by
    rw [mem_padCenter, ← sub_add_cancel (v y) (v x)]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..)
      (max_lt ((hy v rfl).trans (rad_lt v)) hx)
  rw [← sub_add_cancel (v x) (v y)]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_sub_rev]
  exact max_le (hy v rfl).le (le_rad_int v y hY)
lemma exists_uniformizer (v : FinEmb K p) : ∃ pi0 : 𝓞 K,
    0 < ‖v pi0‖ ∧ ‖v pi0‖ < 1 ∧ ‖v pi0‖ ^ ee v = (p.val : ℝ)⁻¹ := by
  obtain ⟨pi0,hpi0⟩ := exists_uniform_int v
  refine ⟨pi0,?_,?_,?_⟩
  · rw [hpi0]; exact rad_pos v
  · rw [hpi0]; exact rad_lt v
  · rw [hpi0,rad_pow,cp_norm_p]
end Dot1Sha.LocalUniformizer
