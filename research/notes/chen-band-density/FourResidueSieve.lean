import Conjectures.Goldbach.FareyInitialSieveLower
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! Local densities for the four forms x, x+2, n-x and n-x+2 in the Chen sieve. -/

namespace Conjectures.Cuts.ChenFourResidues

open Finset

/-- The short variable x can occupy none of these residues in a sifted representation. -/
def forbidden (l n : ℕ) : Finset (ZMod l) := {0, -2, (n : ZMod l), (n : ZMod l) + 2}

theorem mem_forbidden_iff (l n : ℕ) (x : ZMod l) :
    x ∈ forbidden l n ↔ x = 0 ∨ x + 2 = 0 ∨ (n : ZMod l) - x = 0 ∨ (n : ZMod l) - x + 2 = 0 := by
  simp only [forbidden, mem_insert, mem_singleton]
  grind

private theorem two_ne_zero (l : ℕ) (hl : 5 ≤ l) : (2 : ZMod l) ≠ 0 := by
  change (↑(2 : ℕ) : ZMod l) ≠ 0
  intro h
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h)

private theorem four_ne_zero (l : ℕ) (hl : 5 ≤ l) : (4 : ZMod l) ≠ 0 := by
  change (↑(4 : ℕ) : ZMod l) ≠ 0
  intro h
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h)

/-- Exact number of forbidden residues, including all collision cases at l = 5. -/
theorem forbidden_card (l n : ℕ) (hl : 5 ≤ l) :
    (forbidden l n).card = if l ∣ n + 2 then 2 else if l ∣ n ∨ l ∣ n + 4 then 3 else 4 := by
  have h₂ := two_ne_zero l hl
  have h₄ := four_ne_zero l hl
  have hn : l ∣ n ↔ (n : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).symm
  have hn₂ : l ∣ n + 2 ↔ (n : ZMod l) + 2 = 0 := by simpa using (ZMod.natCast_eq_zero_iff (n+2) l).symm
  have hn₄ : l ∣ n + 4 ↔ (n : ZMod l) + 4 = 0 := by simpa using (ZMod.natCast_eq_zero_iff (n+4) l).symm
  simp only [hn, hn₂, hn₄, forbidden]
  split_ifs with h2 h04
  · have : (n : ZMod l) = -2 := by linear_combination h2
    rw [this]
    simp [h₂]
  · rcases h04 with h0 | h4
    · rw [h0]
      have h : -(2 : ZMod l) ≠ 2 := fun e => h₄ (by linear_combination -e)
      simp [h₂, h, Ne.symm h₂]
    · have h : (n : ZMod l) + 2 = -2 := by linear_combination h4
      rw [h]
      have hn0 : (0 : ZMod l) ≠ n := fun e => h₄ (by linear_combination h4 + e)
      have hn2 : -(2 : ZMod l) ≠ n := fun e => h2 (by linear_combination -e)
      simp [hn0, h₂, hn2, Ne.symm hn2]
  · push Not at h04
    obtain ⟨hn0, hn4⟩ := h04
    have hA : (0 : ZMod l) ≠ -2 := fun e => h₂ (by linear_combination e)
    have hB : -(2 : ZMod l) ≠ n := fun e => h2 (by linear_combination -e)
    have hC : -(2 : ZMod l) ≠ (n : ZMod l) + 2 := fun e => hn4 (by linear_combination -e)
    have hD : (n : ZMod l) ≠ (n : ZMod l) + 2 := fun e => h₂ (by linear_combination -e)
    simp [hA, hB, hC, hD, Ne.symm hn0, Ne.symm h2]

theorem forbidden_card_generic (l n : ℕ) (hl : 5 ≤ l) (h : ¬ l ∣ n * (n + 2) * (n + 4)) :
    (forbidden l n).card = 4 := by
  rw [forbidden_card _ _ hl]
  have h0 : ¬ l ∣ n := fun hd => h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have h2 : ¬ l ∣ n + 2 := fun hd => h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
  have h4 : ¬ l ∣ n + 4 := fun hd => h (dvd_mul_of_dvd_right hd _)
  simp [h0, h2, h4]

/-- One local singular-factor correction. -/
noncomputable def correction (l k : ℕ) : ℝ := if l ∣ k then 1 + 10 / (l : ℝ) else 1

private theorem correction_one_le (l k : ℕ) : 1 ≤ correction l k := by
  unfold correction
  split_ifs <;> simp [show (0 : ℝ) ≤ 10 / l by positivity]

/-- The exact local sieve density is at most the generic density times three
divisor corrections. The most expensive collision is n = -2 modulo 5. -/
theorem local_density_le (l n : ℕ) (hl : 5 ≤ l) :
    (1 - (forbidden l n).card / (l : ℝ)) ≤ (1 - 4 / (l : ℝ)) *
      (correction l n * correction l (n + 2) * correction l (n + 4)) := by
  have hl5 : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hbase : 0 ≤ 1 - 4 / (l : ℝ) := sub_nonneg.mpr ((div_le_one hl0).2 (by linarith))
  have hlocal : 1 - 2 / (l : ℝ) ≤ (1 - 4 / (l : ℝ)) * (1 + 10 / (l : ℝ)) := by
    field_simp
    nlinarith
  have h3 : 1 - 3 / (l : ℝ) ≤ 1 - 2 / (l : ℝ) := by gcongr; norm_num
  have c0 := correction_one_le l n
  have c2 := correction_one_le l (n+2)
  have c4 := correction_one_le l (n+4)
  rw [forbidden_card _ _ hl]
  split_ifs with h2 h04
  · norm_num only [Nat.cast_ofNat]
    refine hlocal.trans (mul_le_mul_of_nonneg_left ?_ hbase)
    calc
      _ = 1 * correction l (n+2) * 1 := by simp [correction, h2]
      _ ≤ _ := by gcongr
  · norm_num only [Nat.cast_ofNat]
    refine (h3.trans hlocal).trans (mul_le_mul_of_nonneg_left ?_ hbase)
    rcases h04 with h0 | h4
    · calc
        _ = correction l n * 1 * 1 := by simp [correction, h0]
        _ ≤ _ := by gcongr
    · calc
        _ = 1 * 1 * correction l (n+4) := by simp [correction, h4]
        _ ≤ _ := by gcongr
  · simp [correction, h2, not_or.mp h04]

/-- Simultaneous finite upper density at any set of sieve primes. The three
products on the right are the factors used in the sixth-moment estimate. -/
theorem product_density_le (P : Finset ℕ) (n : ℕ) (hP : ∀ l ∈ P, 5 ≤ l) :
    (∏ l ∈ P, (1 - (forbidden l n).card / (l : ℝ))) ≤
      (∏ l ∈ P, (1 - 4 / (l : ℝ))) * (∏ l ∈ P, correction l n) *
        (∏ l ∈ P, correction l (n+2)) * (∏ l ∈ P, correction l (n+4)) := by
  rw [mul_assoc (∏ l ∈ P, (1 - 4 / (l : ℝ))) _ _, mul_assoc (∏ l ∈ P, (1 - 4 / (l : ℝ))) _ _,
    ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro l hl
    have hcard : (forbidden l n).card ≤ 4 := card_le_four
    have h : (forbidden l n).card ≤ l := hcard.trans (by have := hP l hl; omega)
    exact sub_nonneg.mpr ((div_le_one (by have := hP l hl; positivity)).2 (by exact_mod_cast h))
  · intro l hl
    simpa only [mul_assoc] using local_density_le l n (hP l hl)

/-- Restriction to x ≤ n translates the modular four forms back to natural numbers. -/
theorem natCast_notMem_iff (l n x : ℕ) (hx : x ≤ n) :
    (x : ZMod l) ∉ forbidden l n ↔
      ¬ l ∣ x ∧ ¬ l ∣ x + 2 ∧ ¬ l ∣ n - x ∧ ¬ l ∣ (n - x) + 2 := by
  simp only [mem_forbidden_iff, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_sub hx, not_or]

/-- Across a squarefree modulus the sieve deletes the indicated classes independently.
More generally the factors may be any pairwise coprime positive integers. -/
theorem crt_card {ι : Type*} [Fintype ι] (q : ι → ℕ)
    [∀ i, NeZero (q i)] [NeZero (∏ i, q i)] (hq : Pairwise fun i j => (q i).Coprime (q j))
    (n : ℕ) :
    ((univ : Finset (ZMod (∏ i, q i))).filter
      (fun r => ∀ i, ZMod.prodEquivPi q hq r i ∉ forbidden (q i) n)).card =
      ∏ i, (q i - (forbidden (q i) n).card) := by
  classical
  let e := (ZMod.prodEquivPi q hq).toEquiv
  let ok := fun (x : ∀ i, ZMod (q i)) => ∀ i, x i ∉ forbidden (q i) n
  have e' : {r : ZMod (∏ i, q i) // ok (e r)} ≃
      ∀ i, {s : ZMod (q i) // s ∉ forbidden (q i) n} :=
    (e.subtypeEquivOfSubtype (p := ok)).trans (Equiv.subtypePiEquivPi (p := fun i s => s ∉ forbidden (q i) n))
  calc
    _ = Fintype.card {r : ZMod (∏ i, q i) // ok (e r)} := (Fintype.card_subtype _).symm
    _ = _ := (Fintype.card_congr e').trans (by simp [Fintype.card_pi, ZMod.card])

/-- Any H consecutive naturals meet each permitted residue at most H/q+1 times.
Offsets x represent the actual interval [A,A+H). -/
theorem interval_residue_bound (q A H : ℕ) (R : Finset (ZMod q)) :
    ((range H).filter (fun x => (↑(A+x) : ZMod q) ∈ R)).card ≤ (H / q + 1) * R.card := by
  let encode := fun x : ℕ => (x / q, (↑(A+x) : ZMod q))
  have hinj : Function.Injective encode := by
    intro x y h
    have hd : x / q = y / q := congrArg Prod.fst h
    have hr : (↑(A+x) : ZMod q) = ↑(A+y) := congrArg Prod.snd h
    have hm := (ZMod.natCast_eq_natCast_iff' x y q).mp (add_left_cancel (by simpa using hr :
      (A : ZMod q) + x = (A : ZMod q) + y))
    calc
      x = x % q + q * (x / q) := (Nat.mod_add_div x q).symm
      _ = y % q + q * (y / q) := by rw [hd, hm]
      _ = y := Nat.mod_add_div _ _
  rw [← card_range (H / q + 1), ← card_product]
  apply card_le_card_of_injOn encode _ hinj.injOn
  intro x hx
  obtain ⟨hxH, hxR⟩ := mem_filter.mp hx
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hxH).le)), hxR⟩

/-- A finite interval upper sieve with exact good-class count in the complete CRT period. -/
theorem four_form_interval_sieve {ι : Type*} [Fintype ι] (q : ι → ℕ)
    [∀ i, NeZero (q i)] [NeZero (∏ i, q i)] (hq : Pairwise fun i j => (q i).Coprime (q j))
    (n A H : ℕ) :
    ((range H).filter (fun x => ∀ i, (↑(A+x) : ZMod (q i)) ∉ forbidden (q i) n)).card ≤
      (H / (∏ i, q i) + 1) * ∏ i, (q i - (forbidden (q i) n).card) := by
  classical
  let R := (univ : Finset (ZMod (∏ i, q i))).filter
    (fun r => ∀ i, ZMod.prodEquivPi q hq r i ∉ forbidden (q i) n)
  have hmem (k : ℕ) : (↑k : ZMod (∏ i, q i)) ∈ R ↔
      ∀ i, (↑k : ZMod (q i)) ∉ forbidden (q i) n := by simp only [R, mem_filter, mem_univ, true_and, map_natCast]; rfl
  have hcount := interval_residue_bound (∏ i, q i) A H R
  simpa only [hmem, (show R.card = _ from crt_card q hq n)] using hcount

/-- Primes at which all four classes are generically distinct. -/
def sievePrimes (z : ℕ) := (Icc 5 z).filter Nat.Prime

/-- The divisor reciprocal estimate follows the factorial argument of
Conjectures.Goldbach.BeaumontScaledDeletionSurvival (Apache-2.0). -/
private theorem divisor_reciprocal_le (m : ℕ) (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, (d : ℝ)⁻¹) ≤ ∏ p ∈ m.primeFactors, ((p : ℝ) / (p-1)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hsum : (∑ d ∈ m.divisors, (d : ℝ)⁻¹) * m = ∑ d ∈ m.divisors, (d : ℝ) := by
    rw [sum_mul, ← Nat.sum_div_divisors m (fun d => (d : ℝ))]
    apply sum_congr rfl
    intro d hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    have hdn := Nat.dvd_of_mem_divisors hd
    rw [Nat.cast_div hdn hd0]
    ring
  have hsig : (∑ d ∈ m.divisors, (d : ℝ)) =
      ∏ p ∈ m.primeFactors, (∑ k ∈ range (m.factorization p + 1), (p : ℝ)^k) := by
    simpa only [Nat.cast_sum, Nat.cast_prod, Nat.cast_pow] using congrArg (fun k : ℕ => (k : ℝ)) (Nat.sum_divisors hm)
  have hmprod : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm
  apply le_of_mul_le_mul_right _ hmR
  rw [hsum, hsig]
  conv_rhs => rw [hmprod, ← prod_mul_distrib]
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    exact sum_nonneg fun _ _ => by positivity
  intro p hp
  have hpR : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  rw [geom_sum_eq (ne_of_gt hpR), div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith)]
  rw [pow_succ]; linarith only

/-- An elementary finite Mertens upper bound, with the primes 2 and 3 removed. -/
theorem one_dimensional_product (z : ℕ) (hz : 3 ≤ z) :
    (∏ p ∈ sievePrimes z, (1 - 1 / (p : ℝ))) * Real.log z ≤ 3 := by
  let P := sievePrimes z
  have hp (p : ℕ) (h : p ∈ P) : 5 ≤ p := (mem_Icc.mp (mem_filter.mp h).1).1
  have hsplit : z.factorial.primeFactors = insert 2 (insert 3 P) := by
    ext p
    simp only [P, sievePrimes, mem_insert, Nat.mem_primeFactors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hpr, hd, _⟩
      have hle := hpr.dvd_factorial.mp hd
      have := hpr.two_le
      have h4 : p ≠ 4 := fun h => (by subst p; norm_num at hpr)
      by_cases h2 : p = 2
      · exact Or.inl h2
      by_cases h3 : p = 3
      · exact Or.inr (Or.inl h3)
      exact Or.inr (Or.inr ⟨⟨by omega,hle⟩,hpr⟩)
    · rintro (rfl | rfl | ⟨⟨_, hle⟩, hpr⟩)
      · exact ⟨Nat.prime_two, Nat.prime_two.dvd_factorial.mpr (by omega), z.factorial_ne_zero⟩
      · exact ⟨Nat.prime_three, Nat.prime_three.dvd_factorial.mpr hz, z.factorial_ne_zero⟩
      · exact ⟨hpr,hpr.dvd_factorial.mpr hle,z.factorial_ne_zero⟩
  have hincl : Icc 1 z ⊆ z.factorial.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2,z.factorial_ne_zero⟩
  have hbound := (sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (d : ℝ)⁻¹) hincl
    (fun _ _ _ => by positivity)).trans (divisor_reciprocal_le _ z.factorial_ne_zero)
  have h2 : 2 ∉ insert 3 P := by simp; exact fun h => by have := hp 2 h; omega
  have h3 : 3 ∉ P := fun h => by have := hp 3 h; omega
  rw [hsplit, prod_insert h2, prod_insert h3] at hbound
  have hlog := log_add_one_le_harmonic z
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hlog
  have hupper := (Real.log_le_log (show (0 : ℝ) < z by positivity)
    (show (z : ℝ) ≤ ↑(z+1) by exact_mod_cast Nat.le_succ z)).trans (hlog.trans hbound)
  let f := fun p : ℕ => 1 - 1 / (p : ℝ)
  have hf (p : ℕ) (h : p ∈ P) : 0 < f p := by
    have h1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := hp p h; omega)
    exact sub_pos.mpr ((div_lt_one (by linarith)).2 h1)
  have hprod : (∏ p ∈ P, f p) * (∏ p ∈ P, ((p : ℝ) / (p-1))) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro p h
    have h5 : (5 : ℝ) ≤ p := by exact_mod_cast hp p h
    dsimp [f]
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ)-1 ≠ 0 by linarith]
  have h := mul_le_mul_of_nonneg_left hupper (prod_pos hf).le
  change (∏ p ∈ P, f p) * _ ≤ _
  norm_num only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one,
    show (3 : ℝ) - 1 = 2 by norm_num] at h
  linarith only [h,hprod]

/-- The generic four-dimensional sieve supplies four powers of the logarithm. -/
theorem four_dimensional_product (z : ℕ) (hz : 3 ≤ z) :
    (∏ p ∈ sievePrimes z, (1 - 4 / (p : ℝ))) * Real.log z ^ 4 ≤ 81 := by
  have hp (p : ℕ) (h : p ∈ sievePrimes z) : (5 : ℝ) ≤ p := by
    exact_mod_cast (mem_Icc.mp (mem_filter.mp h).1).1
  have hle : (∏ p ∈ sievePrimes z, (1 - 4 / (p : ℝ))) ≤
      (∏ p ∈ sievePrimes z, (1 - 1 / (p : ℝ))) ^ 4 := by
    rw [← prod_pow]
    apply prod_le_prod₀
    · intro p h
      have := hp p h
      exact sub_nonneg.mpr ((div_le_one (by linarith)).2 (by linarith))
    · intro p h
      have := hp p h
      have h1 : (1 : ℝ) / p ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have hb := one_add_mul_le_pow (a := -(1 / (p : ℝ))) (by linarith) 4
      convert hb using 1; norm_num; ring
  have hv := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ Real.log (z : ℝ) ^ 4)
  rw [← mul_pow] at hv
  have h0 : 0 ≤ (∏ p ∈ sievePrimes z, (1 - 1 / (p : ℝ))) * Real.log z := by
    apply mul_nonneg _ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega)))
    apply prod_nonneg
    intro p h
    have := hp p h
    exact sub_nonneg.mpr ((div_le_one (by linarith)).2 (by linarith))
  exact hv.trans ((pow_le_pow_left₀ h0 (one_dimensional_product z hz) 4).trans_eq (by norm_num))

/-! The block Brun bound below is extracted from the project's Apache-2.0
`Conjectures.Goldbach.ChenOppositeShifts` (theorems `count_residue_box`,
`four_truncation_loss`, `upper_brun_count`, and `sieve_arbitrary_residues_upper`).
Only its finite Farey sieve dependency is required. -/

namespace Brun
private abbrev fourResidues (n p : ℕ) := forbidden p n
noncomputable def removedDensity (m p : ℕ) : ℝ :=
 ((fourResidues m p).card : ℝ) / p
open scoped Classical in
theorem count_residue_box (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (R : (p : ℕ) → Finset (ZMod p)) (t : ℕ) :
    |ErdosStraus.RoughEstimates.intersectionCount (Finset.Icc 1 t) (fun p u => (u : ZMod p) ∈ R p) s
       - t * ∏ p ∈ s, (((R p).card : ℝ) / p)| ≤ ∏ p ∈ s, ((R p).card : ℝ) := by
  classical
  unfold ErdosStraus.RoughEstimates.intersectionCount
  rw [Finset.filter_congr_decidable (Finset.Icc 1 t) _]
  by_cases ht : t = 0
  · simp [ht]; positivity
  let d : ℕ := ∏ i : s, (i : ℕ)
  have hd : 0 < d := Finset.prod_pos fun i _ => (hs i i.property).pos
  let : NeZero d := ⟨hd.ne'⟩
  have hcop : Pairwise (fun i j : s => Nat.Coprime (i:ℕ) (j:ℕ)) := by
    intro i j hij
    exact ((hs i i.property).coprime_iff_not_dvd.mpr
      (fun h => hij (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hs i i.property) (hs j j.property)).mp h))))
  let e : ZMod d ≃+* ((i : s) → ZMod (i:ℕ)) := ZMod.prodEquivPi (fun i : s => (i:ℕ)) hcop
  let T := (Fintype.piFinset fun i : s => R i).map e.symm.toEquiv.toEmbedding
  have hmem (u : ℕ) : (u : ZMod d) ∈ T ↔ ∀ p ∈ s, (u : ZMod p) ∈ R p := by
    change _ ∈ Finset.map _ _ ↔ _
    rw [Finset.mem_map_equiv]
    change (e (u : ZMod d)) ∈ Fintype.piFinset _ ↔ _
    rw [map_natCast, Fintype.mem_piFinset]
    exact ⟨fun h p hp => h ⟨p,hp⟩, fun h i => h _ i.property⟩
  have hcard : T.card = ∏ p ∈ s, (R p).card := by
    simp only [T, Finset.card_map, Fintype.card_piFinset]
    exact Finset.prod_coe_sort s (fun p => (R p).card)
  have hdval : d = ∏ p ∈ s, p := Finset.prod_coe_sort s id
  let C := fun r : ZMod d => ((Finset.Icc 1 t).filter (fun u : ℕ => (u : ZMod d) = r)).card
  have hfib (r : ZMod d) : |(C r : ℝ) - t/d| ≤ 1 := by
    have hx (u : ℕ) : ((u : ZMod d) = r) ↔ u ≡ r.val [MOD d] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    simpa only [C,hx, show t - 1 + 1 = t by omega] using Conjectures.Goldbach.FareyFullSieveRemainder_aux.card_modEq_Icc
      d r.val 1 t hd (by omega)
  have hsum : (∑ r ∈ T, C r) = ((Finset.Icc 1 t).filter fun u : ℕ =>
      ∀ p ∈ s, (u : ZMod p) ∈ R p).card := by
    simpa only [C,hmem] using Finset.sum_card_fiberwise_eq_card_filter (Finset.Icc 1 t) T
      (fun u : ℕ => (u : ZMod d))
  have hexp : (t : ℝ) * (∏ p ∈ s, ((R p).card : ℝ) / p) = ∑ _r ∈ T, (t : ℝ)/d := by
    rw [Finset.prod_div_distrib]
    simp [hcard, hdval, mul_comm, div_eq_mul_inv, mul_left_comm, mul_assoc]
  rw [← hsum, Nat.cast_sum, hexp, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ T, |(C r:ℝ) - t/d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ T, (1:ℝ) := Finset.sum_le_sum fun r _ => hfib r
    _ = _ := by simp [hcard]
theorem four_count_two {m : ℕ} (hm : m % 6 = 4) : (fourResidues m 2).card = 1 := by
 have h : (m : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
 simp [fourResidues,forbidden,h,show (2:ZMod 2)=0 by decide]
theorem four_count_three {m : ℕ} (hm : m % 6 = 4) : (fourResidues m 3).card = 2 := by
 have h : (m : ZMod 3) = 1 :=
  (ZMod.natCast_eq_natCast_iff m 1 3).mpr (by change m % 3 = 1 % 3; omega)
 rw [fourResidues,forbidden,h]; decide
theorem four_density_bounds {m p : ℕ} (hm : m % 6 = 4) (hp : p.Prime) :
  0 ≤ removedDensity m p ∧ removedDensity m p ≤ 4/(p:ℝ) ∧ removedDensity m p ≤ 4/5 := by
 have hc : (fourResidues m p).card ≤ 4 := by
  unfold fourResidues forbidden
  simp only [Finset.card_insert_eq_ite, Finset.card_singleton]; split_ifs <;> omega
 unfold removedDensity
 refine ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity), ?_⟩
 by_cases h2 : p=2
 ·subst p; rw [four_count_two hm]; norm_num
 by_cases h3 : p=3
 ·subst p; rw [four_count_three hm]; norm_num
 have h5 : 5 ≤ p := by
  have := hp.two_le
  have h4 : p≠4 := by rintro rfl; norm_num at hp
  omega
 calc
  _ ≤ 4/(p:ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast h5)
theorem block_sums_four {m z : ℕ} (hm : m % 6 = 4) (hz : 2 ≤ z) (j : ℕ) :
  (∑ p ∈ FareyBrun.blocks 1 z j, removedDensity m p) ≤ 16 ∧
  Real.exp (-80) ≤ ∏ p ∈ FareyBrun.blocks 1 z j, (1 - removedDensity m p) := by
 let S := FareyBrun.blocks 1 z j
 have hb p (hp : p ∈ S) := four_density_bounds hm (FareyBrun.blocks_prime 1 z j p hp)
 have hmass : (∑ p ∈ S, removedDensity m p) ≤ 16 := by
  calc
   _ ≤ ∑ p ∈ S, 2 * (2/(p:ℝ)) := Finset.sum_le_sum fun p hp =>
    (hb p hp).2.1.trans_eq (by ring)
   _ = 2 * ∑ p ∈ S, 2/(p:ℝ) := (Finset.mul_sum ..).symm
   _ ≤ 16 := by linarith [FareyBrun.block_mass 1 z j hz]
 refine ⟨hmass, ?_⟩
 have hpoint (p : ℕ) (hp : p ∈ S) : Real.exp (-5 * removedDensity m p) ≤ 1 - removedDensity m p := by
  obtain ⟨h0, _, h4⟩ := hb p hp
  let w := removedDensity m p
  have hpos : 0 < 1-w := by dsimp [w]; linarith
  have hi : (1-w)⁻¹ ≤ 5 := by
   rw [← one_div, div_le_iff₀ hpos]; dsimp [w]; linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have heq := mul_inv_cancel₀ hpos.ne'
  have hh := mul_le_mul_of_nonneg_left hi h0
  apply (Real.le_log_iff_exp_le hpos).mp
  change -5*w ≤ _
  change w * (1-w)⁻¹ ≤ w*5 at hh
  nlinarith
 calc
  _ ≤ Real.exp (∑ p ∈ S, -5 * removedDensity m p) := by
   apply Real.exp_le_exp.mpr; rw [← Finset.mul_sum]; linarith
  _ = ∏ p ∈ S, Real.exp (-5 * removedDensity m p) := Real.exp_sum _ _
  _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hpoint
open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley FareyBrun Finset in
set_option exponentiation.threshold 4096 in
theorem four_truncation_loss {m z : ℕ} (hm : m % 6 = 4) (hz : 2 ≤ z) :
  (∑ j : Fin (blockCount z), ((∑ p ∈ blocks 1 z j.val, removedDensity m p) ^
   (2*rank 200 j.val+1) / ((2*rank 200 j.val+1).factorial : ℝ)) /
   (∏ p ∈ blocks 1 z j.val, (1-removedDensity m p))) ≤ 1/65536 := by
 let k := fun j : ℕ => 2*rank 200 j+1
 let term := fun n : ℕ => (32:ℝ)^n/(n.factorial:ℝ)
 have ht (n : ℕ) (hn : 400 ≤ n) : (16:ℝ)^n ≤ 32^n / 2^400 := by
  apply (le_div_iff₀ (by positivity)).mpr
  have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
  calc
   _ ≤ (16:ℝ)^n * 2^n := mul_le_mul_of_nonneg_left this (by positivity)
   _ = _ := by rw [← mul_pow]; norm_num
 have hterm (j : Fin (blockCount z)) :
   ((∑ p ∈ blocks 1 z j.val, removedDensity m p)^(k j) / ((k j).factorial : ℝ)) /
    (∏ p ∈ blocks 1 z j.val, (1-removedDensity m p)) ≤
    (Real.exp 80 / 2^400) * term (k j) := by
  obtain ⟨hS,hV⟩ := block_sums_four hm hz j
  have hpow := pow_le_pow_left₀
   (sum_nonneg (s:=blocks 1 z j) fun p hp => (four_density_bounds hm (blocks_prime 1 z j p hp)).1) hS (k j)
  have hnum := div_le_div_of_nonneg_right (hpow.trans (ht _ (by dsimp [k,rank]; omega)))
   (Nat.cast_nonneg (α:=ℝ) (k j).factorial)
  calc
   _ ≤ (32^(k j) / 2^400 / ((k j).factorial : ℝ)) / Real.exp (-80) :=
    div_le_div₀ (by positivity) hnum (Real.exp_pos _) hV
   _ = _ := by rw [Real.exp_neg]; dsimp [term]; simp only [div_eq_mul_inv, inv_inv]; ring
 have hinj : Function.Injective k := by intro a b h; dsimp [k,rank] at h; omega
 have htSum : (∑ j : Fin (blockCount z), term (k j)) ≤ Real.exp 32 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => term (k i))]
  rw [← sum_image (f:=term) (g:=k) (fun _ _ _ _ h => hinj h)]
  have hsub : (range (blockCount z)).image k ⊆ range (k (blockCount z)+1) := by
   intro n hn; obtain ⟨j,hj,rfl⟩ := mem_image.mp hn; have := mem_range.mp hj
   apply mem_range.mpr; dsimp [k,rank]; omega
  exact (sum_le_sum_of_subset_of_nonneg (f:=term) hsub (fun n _ _ => by dsimp [term]; positivity)).trans
   (Real.sum_le_exp_of_nonneg (by norm_num) _)
 calc
  _ ≤ ∑ j : Fin (blockCount z), (Real.exp 80 / 2^400) * term (k j) := sum_le_sum fun j _ => hterm j
  _ ≤ (Real.exp 80 / 2^400) * Real.exp 32 := by rw [← mul_sum]; gcongr
  _ = Real.exp 112 / 2^400 := by rw [div_mul_eq_mul_div, ← Real.exp_add]; norm_num
  _ ≤ _ := by
   have h : Real.exp 112 ≤ (3:ℝ)^112 := by
    rw [show Real.exp 112 = Real.exp 1 ^ (112:ℕ) by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
   apply (div_le_iff₀ (by positivity)).mpr
   refine h.trans ?_
   calc
    (3:ℝ)^112 ≤ (2^2 : ℝ)^112 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = 2^224 := by rw [← pow_mul]
    _ ≤ 1/65536 * 2^400 := by
     rw [one_div_mul_eq_div, le_div_iff₀ (by norm_num),
      show (65536:ℝ) = 2^16 by norm_num, ← pow_add]
     exact pow_le_pow_right₀ (by norm_num) (by decide)
open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley FareyBrun Finset in
open scoped Classical in
theorem upper_brun_count {ι α β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
  [DecidableEq β] (A : Finset β) (P : ι → Finset α) (hit : α → β → Prop)
  (r : ι → ℕ) (w : α → ℝ) (X E : ℝ)
  (hr : ∀ f ∈ choices P (fun j => 2*r j),
   |intersectionCount A hit (selected f) - X * ∏ j, ∏ p ∈ f j, w p| ≤ E) :
  ((A.filter (fun u => ∀ j p, p ∈ P j → ¬hit p u)).card : ℝ) ≤
   X * box P w (fun j => 2*r j) + (choices P (fun j => 2*r j)).card * E := by
 have hb := (abs_le.mp (box_mean A P hit _ w X E hr)).2
 have hi : ((A.filter (fun u => ∀ j p, p ∈ P j → ¬hit p u)).card:ℝ) ≤
   ∑ u ∈ A, box P (fun p => if hit p u then 1 else 0) (fun j => 2*r j) := by
  rw [card_eq_sum_ones,Nat.cast_sum]
  simp only [Nat.cast_one,sum_filter]
  exact sum_le_sum fun u _ => sift_indicator_le_weight P (fun p => hit p u) r
 linarith only [hi,hb]
open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley FareyBrun Finset in
open scoped Classical in
set_option exponentiation.threshold 4096 in
theorem sieve_arbitrary_residues_upper {m z : ℕ} (hm : m % 6=4) (hz : 2≤z)
  (B : (p : ℕ) → Finset (ZMod p)) (hB : ∀ p∈primes z,(B p).card≤(fourResidues m p).card) (u : ℕ) :
  (((Icc 1 u).filter (fun n : ℕ => ∀ p∈primes z,(n:ZMod p)∉B p)).card:ℝ) ≤
   2*u*(∏ p∈primes z,(1-((B p).card:ℝ)/p))+(z:ℝ)^3232 := by
 classical
 let S := primes z
 let P := fun j : Fin (blockCount z) => blocks 1 z j.val
 let w := fun p : ℕ => ((B p).card:ℝ)/p
 let r := fun j : Fin (blockCount z) => rank 200 j.val
 let W := z^1616
 let k := fun j : Fin (blockCount z) => 2*r j
 let hit := fun p n : ℕ => (n:ZMod p)∈B p
 have cover : univ.biUnion P=S := by
  rw [show univ.biUnion P=good 1 z from block_cover 1 z hz]
  exact filter_eq_self.mpr fun p hp => (mem_filter.mp hp).2.not_dvd_one
 have hsep : Pairwise (fun j l => Disjoint (P j) (P l)) := block_disjoint 1 z hz
 have hp (j) (p : ℕ) (hp : p∈P j) := blocks_prime 1 z j.val p hp
 have hmem (j) (p : ℕ) (hp : p∈P j) : p∈S := cover ▸ mem_biUnion.mpr ⟨j,mem_univ _,hp⟩
 have hle (p : ℕ) (hp : p∈S) : w p≤removedDensity m p := by
  apply div_le_div_of_nonneg_right (by exact_mod_cast hB p hp) (Nat.cast_nonneg _)
 have hw (j) (p : ℕ) (hp' : p∈P j) : 0≤w p ∧ w p<1 := by
  refine ⟨by dsimp [w]; positivity,(hle p (hmem j p hp')).trans_lt ?_⟩
  exact (four_density_bounds hm (hp j p hp')).2.2.trans_lt (by norm_num)
 have hprod : (∏ j,∏ p∈P j,(1-w p))=∏ p∈S,(1-w p) := by rw [←cover,prod_biUnion (hsep.set_pairwise _)]
 have hnon : 0≤∏ p∈S,(1-w p) := by
  rw [←hprod]; exact prod_nonneg fun j _ => prod_nonneg fun p h => sub_nonneg.mpr (hw j p h).2.le
 have hW (f) (hf : f∈choices P k) : selectedProduct f≤W := by
  have h := rank_support 200 P hsep (by exact_mod_cast (by omega : 1≤z) : (1:ℝ)≤z)
   (fun j p hp => (mem_filter.mp hp).2.2) k (fun _ => by dsimp [k,r]; omega) hf
  exact_mod_cast h
 have hcount := choices_card_le_of_product_le P hp hsep k W hW
 have hround (f) (hf : f∈choices P k) :
   |intersectionCount (Icc 1 u) hit (selected f)-u*∏ j,∏ p∈f j,w p|≤W := by
  have hpr := selected_primes hp hf
  have hdis : ((univ:Finset (Fin (blockCount z))):Set _).Pairwise (fun j l => Disjoint (f j) (f l)) := by
   intro j _ l _ h; exact (hsep h).mono (mem_choices.mp hf j).1 (mem_choices.mp hf l).1
  rw [←prod_biUnion hdis]; apply (count_residue_box (selected f) hpr B u).trans
  apply le_trans _ (show (selectedProduct f:ℝ)≤W by exact_mod_cast hW f hf)
  unfold selectedProduct; push_cast
  apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _); intro p hp'
  let : NeZero p := ⟨(hpr p hp').ne_zero⟩
  exact_mod_cast (card_le_univ (s:=B p)).trans_eq (ZMod.card p)
 have hh := upper_brun_count (Icc 1 u) P hit r w u W hround
 have hset : (Icc 1 u).filter (fun n : ℕ => ∀ j p,p∈P j → ¬hit p n) =
   (Icc 1 u).filter (fun n : ℕ => ∀ p∈S,(n:ZMod p)∉B p) := by
  ext n; simp only [←cover,mem_filter,mem_biUnion,mem_univ,true_and,hit]; grind
 have hu' : (((Icc 1 u).filter (fun n : ℕ => ∀ p∈S,(n:ZMod p)∉B p)).card:ℝ)≤
   u*box P w (fun j => 2*r j)+(choices P (fun j => 2*r j)).card*(W:ℝ) := by
  apply le_trans _ hh; apply le_of_eq; apply congrArg (fun F : Finset ℕ => (F.card:ℝ))
  rw [←hset]; symm; apply filter_congr_decidable
 have htail := four_truncation_loss hm hz
 have herr := product_truncation_upper P w hw r
 rw [hprod] at herr
 have hsum : (∑ j : Fin (blockCount z),((∑ p∈P j,w p)^(2*r j+1)/((2*r j+1).factorial:ℝ))/(∏ p∈P j,(1-w p)))≤1/65536 := by
  apply le_trans _ htail; apply sum_le_sum; intro j _
  have hd₁ := (block_sums_four hm hz j.val).2
  have hd : 0<∏ p∈P j,(1-removedDensity m p) := (Real.exp_pos _).trans_le hd₁
  apply div_le_div₀ (by positivity [sum_nonneg (fun p (hp' : p∈P j) => (four_density_bounds hm (hp j p hp')).1)]) _ hd
   (prod_le_prod₀ (fun p hp' => sub_nonneg.mpr ((four_density_bounds hm (hp j p hp')).2.2.trans (by norm_num))) (fun p hp' => sub_le_sub_left (hle p (hmem j p hp')) _))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (sum_nonneg fun p hp' => (hw j p hp').1) (sum_le_sum fun p hp' => hle p (hmem j p hp')) _
 have hexp : Real.exp (1/65536:ℝ)≤2 := by
  have he := Real.exp_bound_div_one_sub_of_interval (x:=1/65536) (by norm_num) (by norm_num); linarith
 have hb := herr.trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hsum).trans hexp) hnon)
 have hc : ((choices P k).card:ℝ)*(W:ℝ)≤(z:ℝ)^3232 := by
  apply (mul_le_mul_of_nonneg_right (show ((choices P k).card:ℝ)≤W by exact_mod_cast hcount) (Nat.cast_nonneg (α:=ℝ) W)).trans_eq
  dsimp only [W]; push_cast; rw [←pow_add]
 change (((Icc 1 u).filter (fun n : ℕ => ∀ p∈S,(n:ZMod p)∉B p)).card:ℝ)≤_
 apply hu'.trans
 change u*box P w k+(choices P k).card*(W:ℝ)≤2*u*(∏ p∈S,(1-w p))+(z:ℝ)^3232
 exact (add_le_add (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) u)) hc).trans_eq (by ring)

end Brun

/-- This is definitionally the fullFactor of the sixth-moment file. -/
noncomputable def chenFactor (k : ℕ) : ℝ :=
  ∏ p ∈ k.primeFactors.filter (3 < ·), (1 + 10 / (p : ℝ))

private theorem corrections_le_full (z k : ℕ) (hk : 0 < k) :
    (∏ p ∈ sievePrimes z, correction p k) ≤ chenFactor k := by
  unfold correction chenFactor
  rw [← prod_filter]
  apply prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    obtain ⟨hs,hd⟩ := mem_filter.mp hp
    obtain ⟨hr,hpr⟩ := mem_filter.mp hs
    obtain ⟨h5,_⟩ := mem_Icc.mp hr
    exact mem_filter.mpr ⟨hpr.mem_primeFactors hd hk.ne', by omega⟩
  · intros; positivity
  · intros; exact le_add_of_nonneg_right (by positivity)

/-- Finite four-form upper sieve with the logarithmic saving and an explicit Brun
rounding error. For the dyadic short block it suffices to bound its prefix (0,U]. -/
theorem four_form_brun_upper {n z : ℕ} (hn : n % 6 = 4) (hz : 3 ≤ z) (U : ℕ) :
    (((Icc 1 U).filter (fun x => ∀ p ∈ sievePrimes z, (x : ZMod p) ∉ forbidden p n)).card : ℝ) ≤
      162 * U / Real.log z ^ 4 * (chenFactor n * chenFactor (n+2) * chenFactor (n+4)) + (z : ℝ)^3232 := by
  classical
  let P := sievePrimes z
  let S := FareyBrun.primes z
  let B := fun p => if p ∈ P then forbidden p n else ∅
  have hP : ∀ p ∈ P, 5 ≤ p := fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).1
  have hPS : P ⊆ S := by
    intro p hp
    obtain ⟨hr,hpr⟩ := mem_filter.mp hp
    obtain ⟨h5,hz⟩ := mem_Icc.mp hr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hz⟩, hpr⟩
  have hBrun := Brun.sieve_arbitrary_residues_upper hn (show 2 ≤ z by omega) B
    (fun p _ => by change (B p).card ≤ (forbidden p n).card; simp [B]; split <;> simp_all) U
  have hs (x : ℕ) : (∀ p ∈ S, (x : ZMod p) ∉ B p) ↔
      ∀ p ∈ P, (x : ZMod p) ∉ forbidden p n := by
    constructor
    · intro h p hp
      simpa [B,hp] using h p (hPS hp)
    · intro h p _
      by_cases hp : p ∈ P
      · simpa [B,hp] using h p hp
      · simp [B,hp]
  have harith : (∏ p ∈ S, (1 - ((B p).card : ℝ) / p)) =
      ∏ p ∈ P, (1 - ((forbidden p n).card : ℝ) / p) := by
    apply (prod_subset hPS (fun p _ hp => by simp [B,hp])).symm.trans
    apply prod_congr rfl
    intro p hp
    simp [B,hp]
  change (((Icc 1 U).filter (fun x => ∀ p ∈ S, (x : ZMod p) ∉ B p)).card : ℝ) ≤
    2 * U * (∏ p ∈ S, (1 - ((B p).card : ℝ) / p)) + _ at hBrun
  simp only [hs,harith] at hBrun
  refine hBrun.trans (add_le_add ?_ le_rfl)
  let G := ∏ p ∈ P, (1 - 4 / (p : ℝ))
  let W := ∏ p ∈ P, (1 - ((forbidden p n).card : ℝ) / p)
  have hW := product_density_le P n hP
  have hG : 0 ≤ G := by
    apply prod_nonneg
    intro p hp
    have h5 : (5 : ℝ) ≤ p := by exact_mod_cast hP p hp
    exact sub_nonneg.mpr ((div_le_one (by linarith)).2 (by linarith))
  have hc (k : ℕ) : 0 ≤ ∏ p ∈ P, correction p k :=
    prod_nonneg fun p _ => by unfold correction; split_ifs <;> positivity
  have hf (k : ℕ) : 0 ≤ chenFactor k := prod_nonneg fun _ _ => by positivity
  have hW' : W ≤ G * (chenFactor n * chenFactor (n+2) * chenFactor (n+4)) := by
    refine hW.trans ?_
    rw [mul_assoc G, mul_assoc G]
    apply mul_le_mul_of_nonneg_left _ hG
    apply mul_le_mul _ (corrections_le_full z (n+4) (by omega)) (hc _) (mul_nonneg (hf _) (hf _))
    exact mul_le_mul (corrections_le_full z n (by omega)) (corrections_le_full z (n+2) (by omega))
      (hc _) (hf _)
  have hL : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hdim : G ≤ 81 / Real.log z ^ 4 :=
    (le_div_iff₀ (pow_pos hL _)).mpr (four_dimensional_product z hz)
  calc
    2 * (U : ℝ) * W ≤ 2 * U * (G * (chenFactor n * chenFactor (n+2) * chenFactor (n+4))) :=
      mul_le_mul_of_nonneg_left hW' (by positivity)
    _ ≤ 2 * U * ((81 / Real.log z ^ 4) * (chenFactor n * chenFactor (n+2) * chenFactor (n+4))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right hdim (mul_nonneg (mul_nonneg (hf _) (hf _)) (hf _))
    _ = _ := by ring

/-- At the explicit polynomial sieve level U^(1/4000), the Brun error is absorbed.
The resulting bound is uniform in the target n. -/
theorem four_form_polynomial_level {n U z : ℕ} (hn : n % 6 = 4) (hz : 3 ≤ z)
    (hpow : (z : ℝ) ^ 4000 ≤ U) (htop : (U : ℝ) ≤ ((z : ℝ) + 1) ^ 4000) :
    (((Icc 1 U).filter (fun x => ∀ p ∈ sievePrimes z,
      (x : ZMod p) ∉ forbidden p n)).card : ℝ) ≤
      (163 * 8000 ^ 4) * U / Real.log U ^ 4 *
        (chenFactor n * chenFactor (n+2) * chenFactor (n+4)) := by
  have hz3 : (3 : ℝ) ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℝ) ≤ z := by linarith only [hz3]
  have hzU : (z : ℝ) ≤ U := le_trans (show (z : ℝ) ≤ (z : ℝ)^4000 by
    simpa only [pow_one] using pow_le_pow_right₀ hz1 (by decide : 1 ≤ 4000)) hpow
  have hU1 : (1 : ℝ) < U := lt_of_lt_of_le (by linarith only [hz3] : (1 : ℝ) < z) hzU
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith only [hz3])
  have hlogU : 0 < Real.log (U : ℝ) := Real.log_pos hU1
  have hsmall : (z : ℝ) + 1 ≤ (z : ℝ)^2 := by nlinarith only [hz3, sq_nonneg ((z : ℝ)-2)]
  have hlog : Real.log (U : ℝ) ≤ 8000 * Real.log z := by
    have h1 := Real.log_le_log (by linarith only [hU1] : (0 : ℝ) < U) htop
    have h2 := Real.log_le_log (by linarith only [hz3] : 0 < (z : ℝ) + 1) hsmall
    rw [Real.log_pow] at h1 h2
    norm_num only [Nat.cast_ofNat] at h1 h2
    linarith only [h1,h2]
  have hround : (z : ℝ)^3232 ≤ (U : ℝ) / Real.log z ^ 4 := by
    apply (le_div_iff₀ (pow_pos hlogz _)).mpr
    calc
      _ ≤ (z : ℝ)^3232 * (z : ℝ)^4 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ hlogz.le (Real.log_le_self (by positivity)) _
      _ = (z : ℝ)^3236 := by rw [← pow_add]
      _ ≤ (z : ℝ)^4000 := pow_le_pow_right₀ hz1 (by decide)
      _ ≤ _ := hpow
  have hratio : (U : ℝ) / Real.log z ^ 4 ≤ 8000 ^ 4 * U / Real.log U ^ 4 := by
    apply (div_le_div_iff₀ (pow_pos hlogz _) (pow_pos hlogU _)).mpr
    have h := pow_le_pow_left₀ hlogU.le hlog 4
    rw [mul_pow] at h
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg U)).trans_eq (by ring)
  let F := chenFactor n * chenFactor (n+2) * chenFactor (n+4)
  have hf (k : ℕ) : 1 ≤ chenFactor k := by
    apply one_le_prod₀
    intro p _
    exact le_add_of_nonneg_right (by positivity)
  have hF : 1 ≤ F := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (hf _) (hf _)) (hf _)
  have he := hround.trans (le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg U) (pow_pos hlogz _).le) hF)
  have hmain := four_form_brun_upper hn hz U
  have hx := mul_le_mul_of_nonneg_right hratio (zero_le_one.trans hF)
  change _ ≤ 162 * U / Real.log z ^ 4 * F + (z : ℝ)^3232 at hmain
  change _ ≤ (163 * 8000 ^ 4) * U / Real.log U ^ 4 * F
  calc
    _ ≤ 162 * U / Real.log z ^ 4 * F + (z : ℝ)^3232 := hmain
    _ ≤ 162 * U / Real.log z ^ 4 * F + (U : ℝ) / Real.log z ^ 4 * F := add_le_add le_rfl he
    _ = 163 * ((U : ℝ) / Real.log z ^ 4 * F) := by ring
    _ ≤ 163 * (8000 ^ 4 * U / Real.log U ^ 4 * F) := mul_le_mul_of_nonneg_left hx (by norm_num)
    _ = _ := by ring

/-- The integer root gives a cutoff unconditionally at every sufficiently large U. -/
theorem four_form_power_cutoff {n U : ℕ} (hn : n % 6 = 4) (hU : 3 ^ 4000 ≤ U) :
    (((Icc 1 U).filter (fun x => ∀ p ∈ sievePrimes (Nat.nthRoot 4000 U),
      (x : ZMod p) ∉ forbidden p n)).card : ℝ) ≤
      (163 * 8000 ^ 4) * U / Real.log U ^ 4 *
        (chenFactor n * chenFactor (n+2) * chenFactor (n+4)) := by
  have he : (4000 : ℕ) ≠ 0 := by decide
  refine four_form_polynomial_level hn ((Nat.le_nthRoot_iff he).mpr hU) ?_ ?_
  · simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr
      (Nat.pow_nthRoot_le (a := U) (Or.inl he))
  · simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr
      (Nat.lt_pow_nthRoot_add_one he U).le

/-- Apply the sieve bound directly to a set of representations for which all
four positive integers have least prime factor above the polynomial cutoff. -/
theorem rough_representations_upper {n U : ℕ} (hn : n % 6 = 4) (hU : 3 ^ 4000 ≤ U)
    (T : Finset ℕ) (hT : T ⊆ Icc 1 U) (hxn : ∀ x ∈ T, x ≤ n)
    (hrough : ∀ x ∈ T, let z := Nat.nthRoot 4000 U
      z < x.minFac ∧ z < (x+2).minFac ∧ z < (n-x).minFac ∧ z < (n-x+2).minFac) :
    (T.card : ℝ) ≤ (163 * 8000 ^ 4) * U / Real.log U ^ 4 *
        (chenFactor n * chenFactor (n+2) * chenFactor (n+4)) := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (four_form_power_cutoff hn hU)
  intro x hx
  refine mem_filter.mpr ⟨hT hx, fun p hp => (natCast_notMem_iff p n x (hxn x hx)).mpr ?_⟩
  obtain ⟨hr,hpr⟩ := mem_filter.mp hp
  have hpz := (mem_Icc.mp hr).2
  have avoid (k : ℕ) (hk : Nat.nthRoot 4000 U < k.minFac) : ¬ p ∣ k :=
    fun hd => (not_lt_of_ge ((Nat.minFac_le_of_dvd hpr.two_le hd).trans hpz)) hk
  obtain ⟨h1,h2,h3,h4⟩ := hrough x hx
  exact ⟨avoid _ h1,avoid _ h2,avoid _ h3,avoid _ h4⟩

end Conjectures.Cuts.ChenFourResidues
