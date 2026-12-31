import Conjectures.TriangleLogSaving.Gi03.FloorSieve
import Conjectures.TriangleLogSaving.Fb13.RamEnergy
import Conjectures.TriangleLogSaving.Fb13.RamMean
import Conjectures.TriangleLogSaving.Fb13.PrimeProduct

/- SPDX-License-Identifier: Apache-2.0
   Finite product and fourth moment estimates adapted from goldbach-proofs
   Conjectures.TriangleLogSaving.Fb13.Lower and Fb13.Second at 3ce0350764.
   Here the dual large sieve replaces the global mean estimate. -/
noncomputable section
namespace GIB
open scoped Classical
open Finset Filter Real FB FB11

private def bigWheel (U : ℕ) := ∏ p ∈ Nat.primesLE U, p
private theorem wheel_pos (U : ℕ) : 0 < bigWheel U :=
  prod_pos fun _ hp => (Nat.mem_primesLE.mp hp).2.pos

private theorem wheel_dvd {q U : ℕ} (h : Squarefree q) (hq : q ≤ U) :
    q ∣ bigWheel U := by
  have he : q.primeFactors ⊆ Nat.primesLE U := by
    intro p hp
    obtain ⟨hp', hd, hn⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hq, hp'⟩
  exact (Nat.prod_primeFactors_of_squarefree h) ▸
    prod_dvd_prod_of_subset q.primeFactors (Nat.primesLE U) id he

private theorem fourth_tiny {q : ℕ} (hq : 1 ≤ q) :
    (q.totient:ℝ) * ‖wt q ^ 2‖^2 ≤ 4 * (1/(q:ℝ)^((3:ℝ)/2)) := by
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨h,_,h'⟩ := weight_small hq
  have hs : (1/(q.totient:ℝ))^2 ≤ 2/q := by
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hq', one_mul]
    exact phi_bound q hq
  rw [norm_pow]
  calc
    _ ≤ (q.totient:ℝ)*((1/(q.totient:ℝ))^2)^2 := by gcongr
    _ = (1/(q.totient:ℝ))^2 * (1/(q.totient:ℝ)) := by field_simp
    _ ≤ 2/(q:ℝ) * (2 / √(q:ℝ)) := mul_le_mul hs h' (by positivity) (by positivity)
    _ = _ := by
      rw [show (3:ℝ)/2 = 1+1/2 by norm_num, Real.rpow_add hq', Real.rpow_one, ← sqrt_eq_rpow]
      ring

private theorem wheel_tail {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : ℕ, 2 ≤ U ∧ ∀ H : ℕ,
      (∑ q ∈ Icc 1 H \ (bigWheel U).divisors, (q.totient:ℝ) * ‖wt q ^ 2‖^2) ≤ δ := by
  have hh := ((Real.summable_one_div_nat_rpow (p := (3:ℝ)/2)).mpr
    (by norm_num)).mul_left (4:ℝ)
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp hh δ hδ
  let U := max 2 (s.sup id)
  refine ⟨U,le_max_left _ _,fun H => ?_⟩
  let t := Icc 1 H \ (bigWheel U).divisors
  let good := t.filter fun q => U < q
  have hd : Disjoint good s := by
    apply disjoint_left.mpr
    intro q hq hi
    have hx : q ≤ s.sup id := le_sup (f := id) hi
    exact (mem_filter.mp hq).2.not_ge (hx.trans (le_max_right _ _))
  let f := fun q : ℕ => (q.totient:ℝ)*‖wt q ^ 2‖^2
  have he : (∑ q ∈ good, f q) = ∑ q ∈ t, f q := by
    refine sum_subset (filter_subset _ _) fun q hqt hqg => ?_
    have hq : q ≤ U := not_lt.mp (fun h => hqg (mem_filter.mpr ⟨hqt,h⟩))
    have hns : ¬ Squarefree q := fun h => (mem_sdiff.mp hqt).2
      (Nat.mem_divisors.mpr ⟨wheel_dvd h hq,(wheel_pos U).ne'⟩)
    simp [f,wt,mu,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
  change ∑ q ∈ t, f q ≤ δ
  rw [← he]
  exact (sum_le_sum (fun q hq => fourth_tiny
    (mem_Icc.mp (mem_sdiff.mp (mem_filter.mp hq).1).1).1)).trans
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (hs good hd).le))

private theorem diag_eq (H n : ℕ) :
    FB.diag H n = ∑ q ∈ Icc 1 H, (wt q)^2 * clockSum q n := by
  simp only [FB.diag, packet, sum_sigma, clockSum, freq, mul_sum]

private theorem floor_defect {U H : ℕ} (hU : 2 ≤ U) (hH : bigWheel U ≤ H)
    {n : ℕ} (hn : Even n) (hd : (FB.diag H n).re < 1/2) :
    1/4 ≤ ‖∑ q ∈ Icc 1 H \ (bigWheel U).divisors, (wt q)^2 * clockSum q n‖^2 := by
  have hs : (bigWheel U).divisors ⊆ Icc 1 H := by
    intro i hi
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi, (Nat.le_of_dvd (wheel_pos U) (Nat.mem_divisors.mp hi).1).trans hH⟩
  have hh := prime_product clock_prime clock_mul U hU n hn
  change 1 ≤ (∑ q ∈ (bigWheel U).divisors, (wt q)^2 * clockSum q n).re at hh
  rw [diag_eq] at hd
  have he := sum_sdiff hs (f := fun q => (wt q)^2 * clockSum q n)
  rw [← he,Complex.add_re] at hd
  have hm := (neg_le_abs _).trans (Complex.abs_re_le_norm (∑ q ∈ Icc 1 H \ (bigWheel U).divisors,
    (wt q)^2 * clockSum q n))
  have hhalf : (1:ℝ)/2 ≤ ‖∑ q ∈ Icc 1 H \ (bigWheel U).divisors,
    (wt q)^2 * clockSum q n‖ := by linarith
  nlinarith only [hhalf]

private lemma card_units (q : ℕ) : (units q).card = q.totient := by
  unfold units
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext a
  simp only [mem_filter, Nat.coprime_comm (m := a)]

private theorem shifted_second {X : ℕ} (Y : ℕ) (hk : 1 ≤ K X) (s : Finset ℕ)
    (hs : s ⊆ Icc 1 (K X)) :
    (∑ n ∈ Ico Y (Y + H X), ‖∑ q ∈ s, (wt q)^2 * clockSum q n‖^2) ≤
      2 * (H X:ℝ) * ∑ q ∈ s, (q.totient:ℝ) * ‖wt q ^ 2‖^2 := by
  have hsub : s.sigma units ⊆ packet (K X) := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨hs h₁,h₂⟩
  have hz := floor_dual Y hk _ hsub (fun p => (wt p.1)^2)
  simpa only [sum_sigma, freq, sum_const, nsmul_eq_mul, card_units, clockSum, mul_sum] using hz

theorem diagonal_floor (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ,
      (((J X Y).filter fun n => (FB.diag (K X) n).re < 1/2).card:ℝ) ≤ δ * H X := by
  obtain ⟨U,hU,ht⟩ := wheel_tail (by positivity : 0 < δ/8)
  filter_upwards [floor_kgrows (bigWheel U), floor_kgrows 1] with X hu hk
  intro Y
  let s := Icc 1 (K X) \ (bigWheel U).divisors
  let B := (J X Y).filter fun n => (FB.diag (K X) n).re < 1/2
  have hsub : B ⊆ Ico Y (Y + H X) :=
    fun _ hn => (mem_filter.mp (mem_filter.mp hn).1).1
  have h : (B.card:ℝ)*(1/4) ≤ 2 * (H X:ℝ) * (δ/8) := by
    calc
      _ = ∑ _n ∈ B, (1/4:ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ B, ‖∑ q ∈ s, (wt q)^2 * clockSum q n‖^2 := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨h1,h2⟩ := mem_filter.mp hn
        exact floor_defect hU hu (mem_filter.mp h1).2 h2
      _ ≤ ∑ n ∈ Ico Y (Y+H X), ‖∑ q ∈ s, (wt q)^2 * clockSum q n‖^2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ _ := (shifted_second Y hk s sdiff_subset).trans
        (mul_le_mul_of_nonneg_left (ht _) (by positivity))
  change (B.card:ℝ) ≤ δ * H X
  linarith only [h]

end GIB
end
