import Conjectures.TriangleLogSaving.Fb08.Foundation
import Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp

noncomputable section
namespace FB08
open Finset
open scoped Classical

variable {N : ℕ} [NeZero N]

-- Use (0,1] so that zero contributes the fraction 1/1.
private def sieveRep (r : ZMod N) : ℕ := if r = 0 then N else r.val

private lemma sieveRep_cast (r : ZMod N) : (sieveRep r : ZMod N) = r := by
  by_cases h : r = 0
  · rw [sieveRep, ite_eq_left h, ZMod.natCast_self, h]
  · rw [sieveRep, ite_eq_right h, ZMod.natCast_zmod_val]

private lemma sieveRep_bounds (r : ZMod N) : 0 < sieveRep r ∧ sieveRep r ≤ N := by
  by_cases h : r = 0
  · rw [sieveRep, ite_eq_left h]
    exact ⟨NeZero.pos N, le_rfl⟩
  · rw [sieveRep, ite_eq_right h]
    exact ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero r).mpr h), (ZMod.val_lt r).le⟩

private def sievePair (r : ZMod N) : Σ _ : ℕ, ℕ :=
  ⟨N / N.gcd (sieveRep r), sieveRep r / N.gcd (sieveRep r)⟩

private lemma sievePair_fst (r : ZMod N) : (sievePair r).1 = addOrderOf r := by
  exact (ZMod.addOrderOf_coe (sieveRep r) (NeZero.ne N)).symm.trans
    (congrArg addOrderOf (sieveRep_cast r))

private lemma sievePair_data (r : ZMod N) :
    1 ≤ (sievePair r).1 ∧ 1 ≤ (sievePair r).2 ∧
       (sievePair r).2 ≤ (sievePair r).1 ∧ Nat.Coprime (sievePair r).2 (sievePair r).1 := by
  have hN := NeZero.pos N
  have h := sieveRep_bounds r
  have hg := Nat.gcd_pos_of_pos_left (sieveRep r) hN
  exact ⟨Nat.div_pos (Nat.gcd_le_left _ hN) hg, Nat.div_pos (Nat.gcd_le_right _ h.1) hg,
    Nat.div_le_div_right h.2, (Nat.coprime_div_gcd_div_gcd hg).symm⟩

private lemma sievePair_value (r : ZMod N) :
    ((sievePair r).2 : ℝ) / (sievePair r).1 = (sieveRep r : ℝ) / N := by
  have hg : (N.gcd (sieveRep r) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left (sieveRep r) (NeZero.pos N)).ne'
  simp only [sievePair, Nat.cast_div_charZero (Nat.gcd_dvd_right N (sieveRep r)),
    Nat.cast_div_charZero (Nat.gcd_dvd_left N (sieveRep r)), div_div_div_cancel_right₀ hg]

private lemma sievePair_injective : Function.Injective (sievePair (N := N)) := by
  intro r s h
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have he : (sieveRep r : ℝ) / N = (sieveRep s : ℝ) / N := by
    rw [← sievePair_value, ← sievePair_value, h]
  have hr : sieveRep r = sieveRep s := Nat.cast_injective (R := ℝ) ((div_left_inj₀ hN).mp he)
  exact (sieveRep_cast r).symm.trans ((congrArg (fun m : ℕ => (m : ZMod N)) hr).trans
    (sieveRep_cast s))

private lemma sieve_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  rw [e, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

private lemma sieve_freq_nat (X : ℕ) (v : ℕ → ℝ) (α : ℝ) (k : ℕ) :
    freq X v (α + k) = freq X v α := by
  apply sum_congr rfl
  intro j _
  have he : e ((k:ℝ)*j) = 1 := by
    unfold e
    rw [← Nat.cast_mul, Complex.ofReal_natCast, mul_comm]
    exact Complex.exp_nat_mul_two_pi_mul_I (k*j)
  rw [add_mul, sieve_e_add, he, mul_one]

private lemma sieve_ft_eq (X : ℕ) (v : ℕ → ℝ) (t r : ZMod N) :
    ft X v (t+r) = freq X v (ang t + (sievePair r).2 / ((sievePair r).1:ℝ)) := by
  let k := (t.val + sieveRep r) / N
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hv : (t+r).val + N*k = t.val + sieveRep r := by
    have h : ((t.val + sieveRep r : ℕ) : ZMod N) = t+r := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, sieveRep_cast]
    rw [← h, ZMod.val_natCast]
    exact Nat.mod_add_div _ _
  have he : ang t + (sieveRep r : ℝ) / N = ang (t+r) + (k:ℝ) := by
    have hr : ((t+r).val : ℝ) + N*k = (t.val:ℝ) + sieveRep r := by exact_mod_cast hv
    unfold ang
    rw [← add_div, ← hr, add_div, mul_div_cancel_left₀ _ hN]
  rw [sievePair_value, he, sieve_freq_nat]
  rfl

theorem ft_add_rat {N s : ℕ} [NeZero N] (r : ZMod N) (hr : addOrderOf r ≤ s) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ s ∧
      ∀ (X : ℕ) (v : ℕ → ℝ) (t : ZMod N),
       ft X v (t+r) = freq X v (ang t + a / (q:ℝ)) := by
  refine ⟨(sievePair r).2, (sievePair r).1, (sievePair_data r).1,
    (sievePair_fst r).le.trans hr, ?_⟩
  intro X v t
  rw [Int.cast_natCast]
  exact sieve_ft_eq X v t r

private lemma sieve_coeff (v : ℕ → ℝ) (α : ℝ) (j : ℕ) :
    ‖(v j : ℂ) * e (α * j)‖ ^ 2 = (v j)^2 := by
  have h : ‖e (α * j)‖ = 1 := by
    simp [e, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  rw [norm_mul, h, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma sieve_eval (X : ℕ) (v : ℕ → ℝ) (α : ℝ) (q a : ℕ) :
    freq X v (α + a / (q:ℝ)) =
      ∑ j ∈ Icc 1 (2*X), ((v j : ℂ) * e (α * j)) *
        Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (↑((↑(a*j):ℝ)) / ↑((q:ℝ)))) := by
  apply sum_congr rfl
  intro j _
  rw [add_mul, sieve_e_add, ← mul_assoc, div_mul_eq_mul_div, ← Nat.cast_mul]
  unfold e
  rw [Complex.ofReal_div]

private lemma sieve_embed (N X B : ℕ) [NeZero N] (v : ℕ → ℝ) (t : ZMod N) :
    (∑ z ∈ rats N B, ‖ft X v (t+z)‖^2) ≤
      ∑ q ∈ Icc 1 B, ∑ a ∈ (Icc 1 q).filter (fun a => a.Coprime q),
        ‖freq X v (ang t + a / (q:ℝ))‖^2 := by
  let f : (Σ _ : ℕ, ℕ) → ℝ := fun y => ‖freq X v (ang t + y.2 / (y.1:ℝ))‖^2
  let S : ℕ → Finset ℕ := fun q => (Icc 1 q).filter (fun a => a.Coprime q)
  have sub : (rats N B).image sievePair ⊆ (Icc 1 B).sigma S := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨hq, ha, haq, hcop⟩ := sievePair_data z
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq,(sievePair_fst z).le.trans (mem_rats.mp hz)⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,haq⟩, hcop⟩⟩
  calc
    _ = ∑ y ∈ (rats N B).image sievePair, f y := by
      rw [sum_image sievePair_injective.injOn]
      apply sum_congr rfl
      intro z _
      rw [sieve_ft_eq]
    _ ≤ ∑ y ∈ (Icc 1 B).sigma S, f y :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ = _ := sum_sigma (Icc 1 B) S f

theorem shifted_sieve (N X B : ℕ) [NeZero N] (hx : 1 ≤ X) (hb : 1 ≤ B)
    (v : ℕ → ℝ) (t : ZMod N) :
    (∑ z ∈ rats N B, ‖ft X v (t+z)‖^2) ≤
      ((2:ℝ)*X + (B:ℝ)^2) * ∑ j ∈ Finset.Icc 1 (2*X), (v j)^2 := by
  have h := Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp
    (2*X) B (by omega) hb (fun j => (v j : ℂ) * e (ang t * j))
  simp only [sieve_coeff] at h
  refine (sieve_embed N X B v t).trans ?_
  simp only [sieve_eval]
  refine le_trans ?_ (le_trans h ?_)
  · apply sum_le_sum
    intro q _
    apply le_of_eq
    apply sum_congr
    · ext a
      simp only [mem_filter]
    · intro a _
      rfl
  · apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
    norm_cast
    omega

end FB08
end
