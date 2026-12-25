import Mathlib
import Conjectures.CenterManuscripts.PunctureCyclotomicDescent.Grid
import Conjectures.CenterManuscripts.PunctureCyclotomicDescent.Jets
import Conjectures.CenterManuscripts.PunctureCyclotomicDescent.Core

open Polynomial
open scoped BigOperators

namespace Punc

noncomputable section

private lemma prime_dvd_finset_prod {R ι : Type} [CommMonoidWithZero R] {q : R} (hq : Prime q)
    {S : Finset ι} {f : ι → R} (h : q ∣ ∏ i ∈ S, f i) : ∃ i ∈ S, q ∣ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at h; exact (hq.not_isUnit (isUnit_of_dvd_one h)).elim
  | @insert a s has ih =>
    rw [Finset.prod_insert has] at h
    rcases hq.dvd_or_dvd h with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · obtain ⟨i, hi, hqi⟩ := ih hs
      exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

private lemma prod_zpow_eq_zpow_sum {F ι : Type} [Field F] {x : F} (hx : x ≠ 0)
    (S : Finset ι) (e : ι → ℤ) : (∏ i ∈ S, x ^ (e i)) = x ^ (∑ i ∈ S, e i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => rw [Finset.prod_insert has, Finset.sum_insert has, ih, ← zpow_add₀ hx]

private lemma finset_prod_zpow {F ι : Type} [Field F] (S : Finset ι) (f : ι → F) (n : ℤ) :
    (∏ i ∈ S, f i) ^ n = ∏ i ∈ S, (f i) ^ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => rw [Finset.prod_insert has, Finset.prod_insert has, mul_zpow, ih]

private lemma finrank_tower_adjoin {K E : Type} [Field K] [Field E] [Algebra K E]
    (x y : E) (hx : IsIntegral K x) (hy : IsIntegral (IntermediateField.adjoin K {x}) y) :
    let F1 : IntermediateField K E := IntermediateField.adjoin K {x}
    let F2 : IntermediateField F1 E := IntermediateField.adjoin F1 {y}
    let F2K : IntermediateField K E := F2.restrictScalars K
    Module.Finite K F2K ∧
    Module.finrank K F2K = (minpoly K x).natDegree * (minpoly F1 y).natDegree := by
  intro F1 F2 F2K
  have hfin1 : Module.Finite K F1 := IntermediateField.adjoin.finiteDimensional hx
  have hfin2 : Module.Finite F1 F2 := IntermediateField.adjoin.finiteDimensional hy
  have hfin : Module.Finite K F2 := Module.Finite.trans F1 F2
  let e : F2 ≃ₗ[K] F2K :=
    { toFun := fun a => ⟨a.val, a.property⟩
      invFun := fun a => ⟨a.val, a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨Module.Finite.equiv e, ?_⟩
  have hmul : Module.finrank K F1 * Module.finrank F1 F2 = Module.finrank K F2 :=
    @Module.finrank_mul_finrank K F1 F2 _ _ _ _ _ _ _ _ _
      (Module.Free.of_divisionRing K F1) (Module.Free.of_divisionRing F1 F2)
  rw [← e.finrank_eq, ← hmul, IntermediateField.adjoin.finrank hx, IntermediateField.adjoin.finrank hy]

private lemma coprime_of_squarefree_mul {a b : ℕ} (h : Squarefree (a * b)) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hdvd : Nat.gcd a b * Nat.gcd a b ∣ a * b :=
    mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  exact Nat.isUnit_iff.mp (h (Nat.gcd a b) hdvd)

lemma prod_primes_odd_squarefree {B : Finset ℕ} (hB : ∀ p ∈ B, Nat.Prime p ∧ Odd p) :
    0 < (∏ p ∈ B, p) ∧ Odd (∏ p ∈ B, p) ∧ Squarefree (∏ p ∈ B, p) := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨by decide, odd_one, squarefree_one⟩
  | @insert p s hps ih =>
    have hp := hB p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q ∧ Odd q := fun q hq => hB q (Finset.mem_insert_of_mem hq)
    obtain ⟨hpos, hodd, hsq⟩ := ih hs
    rw [Finset.prod_insert hps]
    have hcop : p.Coprime (∏ q ∈ s, q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes hp.1 (hs q hq).1).mpr (fun heq => hps (heq ▸ hq))
    exact ⟨mul_pos hp.1.pos hpos, hp.2.mul hodd,
      (Nat.squarefree_mul hcop).mpr ⟨hp.1.squarefree, hsq⟩⟩

lemma cyclotomic_irreducible_of_dvd {K : Type} [Field K] [CharZero K] {m d : ℕ}
    (hm_pos : 0 < m) (hm_sqf : Squarefree m)
    (hirr : Irreducible (Polynomial.cyclotomic m K)) (hd : d ∣ m) :
    Irreducible (Polynomial.cyclotomic d K) := by
  let q := m / d
  have hmq : d * q = m := Nat.mul_div_cancel' hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm_pos
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hm_pos hd) hd_pos
  have hcop : d.Coprime q := coprime_of_squarefree_mul (hmq.symm ▸ hm_sqf)
  have htot : m.totient = d.totient * q.totient := by rw [← hmq, Nat.totient_mul hcop]
  let E := AlgebraicClosure K
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : NeZero m := ⟨hm_pos.ne'⟩
  have : NeZero (m : E) := ⟨Nat.cast_ne_zero.mpr hm_pos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E m
  let ζ₁ : E := ζ ^ q
  let ζ₂ : E := ζ ^ d
  have hζ₁ : IsPrimitiveRoot ζ₁ d := by
    have h1 := hζ.pow_of_dvd hq_pos.ne' ⟨d, by rw [mul_comm, hmq]⟩
    rwa [Nat.div_eq_of_eq_mul_left hq_pos hmq.symm] at h1
  have hζ₂ : IsPrimitiveRoot ζ₂ q := hζ.pow_of_dvd hd_pos.ne' hd
  have haeval : ∀ {F : Type} [Field F] [Algebra F E] {n : ℕ} (hn : 0 < n) {μ : E},
      IsPrimitiveRoot μ n → Polynomial.aeval μ (Polynomial.cyclotomic n F) = 0 := by
    intro F _ _ n hn μ hμ
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hμ.isRoot_cyclotomic hn
  have hζ_int : IsIntegral K ζ :=
    ⟨Polynomial.cyclotomic m K, Polynomial.cyclotomic.monic m K, haeval hm_pos hζ⟩
  have hζ₁_int : IsIntegral K ζ₁ :=
    ⟨Polynomial.cyclotomic d K, Polynomial.cyclotomic.monic d K, haeval hd_pos hζ₁⟩
  have hmin_ζ : minpoly K ζ = Polynomial.cyclotomic m K :=
    (minpoly.eq_of_irreducible_of_monic hirr (haeval hm_pos hζ)
      (Polynomial.cyclotomic.monic m K)).symm
  have hdvd1 : minpoly K ζ₁ ∣ Polynomial.cyclotomic d K := minpoly.dvd K ζ₁ (haeval hd_pos hζ₁)
  have hdeg1 : (minpoly K ζ₁).natDegree ≤ d.totient := by
    rw [← Polynomial.natDegree_cyclotomic d K]
    exact Polynomial.natDegree_le_of_dvd hdvd1 (Polynomial.cyclotomic.monic d K).ne_zero
  let F1 : IntermediateField K E := IntermediateField.adjoin K {ζ₁}
  have hζ₂_int : IsIntegral F1 ζ₂ :=
    ⟨Polynomial.cyclotomic q F1, Polynomial.cyclotomic.monic q F1, haeval hq_pos hζ₂⟩
  have hdvd2 : minpoly F1 ζ₂ ∣ Polynomial.cyclotomic q F1 := minpoly.dvd F1 ζ₂ (haeval hq_pos hζ₂)
  have hdeg2 : (minpoly F1 ζ₂).natDegree ≤ q.totient := by
    rw [← Polynomial.natDegree_cyclotomic q F1]
    exact Polynomial.natDegree_le_of_dvd hdvd2 (Polynomial.cyclotomic.monic q F1).ne_zero
  let F2 : IntermediateField F1 E := IntermediateField.adjoin F1 {ζ₂}
  let F2_K : IntermediateField K E := F2.restrictScalars K
  have hζ₁_F2 : ζ₁ ∈ F2 :=
    F2.algebraMap_mem ⟨ζ₁, IntermediateField.mem_adjoin_simple_self K ζ₁⟩
  have hζ₂_F2 : ζ₂ ∈ F2 := IntermediateField.mem_adjoin_simple_self F1 ζ₂
  have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d q + (q : ℤ) * Nat.gcdB d q := by
    have h := Nat.gcd_eq_gcd_ab d q
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  have hζ_eq : ζ = ζ₂ ^ Nat.gcdA d q * ζ₁ ^ Nat.gcdB d q := by
    dsimp [ζ₁, ζ₂]
    rw [← zpow_natCast ζ d, ← zpow_natCast ζ q, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ (hζ.ne_zero hm_pos.ne'), ← hbez, zpow_one]
  have hζ_F2K : ζ ∈ F2_K := by
    change ζ ∈ F2
    rw [hζ_eq]
    exact F2.mul_mem (F2.pow_mem hζ₂_F2 _) (F2.pow_mem hζ₁_F2 _)
  have hle : IntermediateField.adjoin K {ζ} ≤ F2_K :=
    IntermediateField.adjoin_simple_le_iff.mpr hζ_F2K
  obtain ⟨hfin_F2K, hrank_F2⟩ := finrank_tower_adjoin ζ₁ ζ₂ hζ₁_int hζ₂_int
  have hrank_le : Module.finrank K (IntermediateField.adjoin K {ζ}) ≤ Module.finrank K F2_K :=
    @Submodule.finrank_mono K E _ _ _ _ (IntermediateField.adjoin K {ζ}).toSubmodule
      F2_K.toSubmodule hfin_F2K hle
  have hrank_ζ : Module.finrank K (IntermediateField.adjoin K {ζ}) = m.totient := by
    rw [IntermediateField.adjoin.finrank hζ_int, hmin_ζ, Polynomial.natDegree_cyclotomic]
  have hq_tot_pos : 0 < q.totient := Nat.totient_pos.mpr hq_pos
  have hdeg1_eq : (minpoly K ζ₁).natDegree = d.totient := by
    have h1 : d.totient * q.totient ≤ (minpoly K ζ₁).natDegree * (minpoly F1 ζ₂).natDegree := by
      rw [← htot, ← hrank_ζ, ← hrank_F2]
      exact hrank_le
    nlinarith
  have hmin_eq : minpoly K ζ₁ = Polynomial.cyclotomic d K := by
    obtain ⟨r, hr⟩ := hdvd1
    have hcyc_ne : Polynomial.cyclotomic d K ≠ 0 := (Polynomial.cyclotomic.monic d K).ne_zero
    have hmin_ne : minpoly K ζ₁ ≠ 0 := (minpoly.monic hζ₁_int).ne_zero
    have hr_ne : r ≠ 0 := fun h => hcyc_ne (by rw [hr, h, mul_zero])
    have hr_deg : r.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hr
      rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_mul hmin_ne hr_ne, hdeg1_eq] at h1
      omega
    have hr_C : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
    have hlc : r.coeff 0 = 1 := by
      have h1 := congrArg Polynomial.leadingCoeff hr
      rw [(Polynomial.cyclotomic.monic d K).leadingCoeff, Polynomial.leadingCoeff_mul,
        (minpoly.monic hζ₁_int).leadingCoeff, one_mul, hr_C, Polynomial.leadingCoeff_C] at h1
      exact h1.symm
    rw [hr, hr_C, hlc, map_one, mul_one]
  rw [← hmin_eq]
  exact minpoly.irreducible hζ₁_int

private lemma poly_dvd_prod_irreducible_pow {K : Type} [Field K] {ι : Type} [DecidableEq ι]
    (S : Finset ι) (f : ι → K[X]) (hf : ∀ i ∈ S, Irreducible (f i)) (M : ℕ)
    (P : K[X]) (hP : P ∣ (∏ i ∈ S, f i) ^ M) :
    ∃ (c : K) (e : ι → ℕ), c ≠ 0 ∧ P = Polynomial.C c * ∏ i ∈ S, (f i) ^ (e i) := by
  have hprod_ne : (∏ i ∈ S, f i) ^ M ≠ 0 :=
    pow_ne_zero M (Finset.prod_ne_zero_iff.mpr fun i hi => (hf i hi).ne_zero)
  suffices h : ∀ n : ℕ, ∀ P : K[X], P.natDegree = n → P ∣ (∏ i ∈ S, f i) ^ M →
      ∃ (c : K) (e : ι → ℕ), c ≠ 0 ∧ P = Polynomial.C c * ∏ i ∈ S, (f i) ^ (e i) from
    h P.natDegree P rfl hP
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hdeg hPdvd
    have hP_ne : P ≠ 0 := fun h0 => hprod_ne (zero_dvd_iff.mp (h0 ▸ hPdvd))
    by_cases hn0 : n = 0
    · have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (hdeg.trans hn0)
      have hc0 : P.coeff 0 ≠ 0 := fun h0 => hP_ne (by rw [hPC, h0, map_zero])
      exact ⟨P.coeff 0, fun _ => 0, hc0, by rw [hPC]; simp⟩
    · have hP_not_unit : ¬ IsUnit P := by
        intro hu
        obtain ⟨r, _, rfl⟩ := Polynomial.isUnit_iff.mp hu
        rw [Polynomial.natDegree_C] at hdeg
        exact hn0 hdeg.symm
      obtain ⟨q, hq_irr, hqP⟩ := WfDvdMonoid.exists_irreducible_factor hP_not_unit hP_ne
      have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
      have hq_prod : q ∣ ∏ i ∈ S, f i := hq_prime.dvd_of_dvd_pow (dvd_trans hqP hPdvd)
      obtain ⟨i, hiS, hqfi⟩ := prime_dvd_finset_prod hq_prime hq_prod
      have hfi_dvd_q : f i ∣ q := by
        obtain ⟨u, hu⟩ := hqfi
        have hu_unit : IsUnit u := ((hf i hiS).isUnit_or_isUnit hu).resolve_left hq_irr.not_isUnit
        obtain ⟨u', rfl⟩ := hu_unit
        refine ⟨(u'⁻¹ : K[X]ˣ), ?_⟩
        rw [hu, mul_assoc, Units.mul_inv, mul_one]
      obtain ⟨P', hP'⟩ := dvd_trans hfi_dvd_q hqP
      have hP'_ne : P' ≠ 0 := fun h0 => hP_ne (by rw [hP', h0, mul_zero])
      have hfi_pos : 0 < (f i).natDegree := by
        by_contra h0; push Not at h0
        have hC : f i = Polynomial.C ((f i).coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (by omega)
        have hc : (f i).coeff 0 ≠ 0 := fun hc0 => (hf i hiS).ne_zero (by rw [hC, hc0, map_zero])
        exact (hf i hiS).not_isUnit (by rw [hC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
      have hdeg' : P'.natDegree < n := by
        have h1 := congrArg Polynomial.natDegree hP'
        rw [Polynomial.natDegree_mul (hf i hiS).ne_zero hP'_ne] at h1
        omega
      have hP'_dvd : P' ∣ (∏ j ∈ S, f j) ^ M := dvd_trans ⟨f i, by rw [hP', mul_comm]⟩ hPdvd
      obtain ⟨c, e, hc, hP'eq⟩ := ih P'.natDegree hdeg' P' rfl hP'_dvd
      refine ⟨c, fun j => if j = i then e j + 1 else e j, hc, ?_⟩
      rw [hP', hP'eq]
      have hprod_eq : (∏ j ∈ S, (f j) ^ (if j = i then e j + 1 else e j)) =
          f i * ∏ j ∈ S, (f j) ^ (e j) := by
        rw [← Finset.mul_prod_erase S _ hiS, ← Finset.mul_prod_erase S (fun j => (f j) ^ (e j)) hiS]
        simp only [↓reduceIte, pow_succ']
        have hrest : (∏ j ∈ S.erase i, (f j) ^ (if j = i then e j + 1 else e j)) =
            ∏ j ∈ S.erase i, (f j) ^ (e j) :=
          Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
        rw [hrest]; ring
      rw [hprod_eq]; ring

private lemma divisors_two_mul_odd {d : ℕ} (hd : Odd d) :
    (2 * d).divisors = d.divisors ∪ d.divisors.image (2 * ·) ∧
    Disjoint d.divisors (d.divisors.image (2 * ·)) := by
  have hd0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hd
  have h2d0 : 2 * d ≠ 0 := by omega
  constructor
  · ext m
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hm, _⟩
      by_cases h2 : 2 ∣ m
      · obtain ⟨k, rfl⟩ := h2
        refine Or.inr ⟨k, ⟨?_, hd0⟩, rfl⟩
        exact (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hm
      · refine Or.inl ⟨?_, hd0⟩
        have hcop : Nat.Coprime m 2 :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
        exact hcop.dvd_of_dvd_mul_left hm
    · rintro (⟨hm, _⟩ | ⟨k, ⟨hk, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hm 2, h2d0⟩
      · exact ⟨mul_dvd_mul_left 2 hk, h2d0⟩
  · rw [Finset.disjoint_left]
    intro m hm1 hm2
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm2
    have hodd : Odd (2 * k) := hd.of_dvd_nat (Nat.mem_divisors.mp hm1).1
    exact (Nat.not_even_iff_odd.mpr hodd) ⟨k, by omega⟩

private lemma prod_cyclotomic_even {K : Type} [Field K] {d : ℕ} (hd_pos : 0 < d) (hd_odd : Odd d) :
    ∏ k ∈ d.divisors, Polynomial.cyclotomic (2 * k) K = 1 + (Polynomial.X : K[X]) ^ d := by
  obtain ⟨hdiv, hdisj⟩ := divisors_two_mul_odd hd_odd
  have h2d := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (show 0 < 2 * d by omega) K
  have hd1 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos K
  rw [hdiv, Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h => by omega), hd1] at h2d
  have hne : ((Polynomial.X : K[X]) ^ d - 1) ≠ 0 := by
    intro h
    have h1 : (1 - (Polynomial.X : K[X]) ^ d) = 0 := by linear_combination -h
    exact one_sub_X_pow_ne_zero K hd_pos h1
  apply mul_left_cancel₀ hne
  rw [h2d]
  have hpow : (Polynomial.X : K[X]) ^ (2 * d) = ((Polynomial.X : K[X]) ^ d) ^ 2 := by
    rw [mul_comm 2 d, pow_mul]
  rw [hpow]; ring

private lemma cyclotomic_odd_decomp {K : Type} [Field K] {N : ℕ} (hN_pos : 0 < N) :
    ∀ d ∈ N.divisors, ∃ (c : K) (a : ℕ → ℤ), c ≠ 0 ∧
      algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic d K) =
        RatFunc.C c * ∏ r ∈ N.divisors, (1 - (RatFunc.X : RatFunc K) ^ r) ^ (a r) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    have hd_dvd : d ∣ N := (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hN_pos
    have hprod := congrArg (algebraMap K[X] (RatFunc K))
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos K)
    rw [map_prod, map_sub, map_pow, map_one, RatFunc.algebraMap_X] at hprod
    have hsplit : d.divisors = insert d d.properDivisors := by
      ext k; simp only [Nat.mem_divisors, Nat.mem_properDivisors, Finset.mem_insert]
      constructor
      · rintro ⟨hk, _⟩
        by_cases hkeq : k = d
        · exact Or.inl hkeq
        · exact Or.inr ⟨hk, lt_of_le_of_ne (Nat.le_of_dvd hd_pos hk) hkeq⟩
      · rintro (rfl | ⟨hk, _⟩)
        · exact ⟨dvd_rfl, hd_pos.ne'⟩
        · exact ⟨hk, hd_pos.ne'⟩
    have hd_not_prop : d ∉ d.properDivisors := by simp [Nat.mem_properDivisors]
    rw [hsplit, Finset.prod_insert hd_not_prop] at hprod
    have hih : ∀ k ∈ d.properDivisors, ∃ (ck : K) (ak : ℕ → ℤ), ck ≠ 0 ∧
        algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic k K) =
          RatFunc.C ck * ∏ r ∈ N.divisors, (1 - (RatFunc.X : RatFunc K) ^ r) ^ (ak r) := by
      intro k hk
      obtain ⟨hkd, hklt⟩ := Nat.mem_properDivisors.mp hk
      exact ih k hklt (Nat.mem_divisors.mpr ⟨dvd_trans hkd hd_dvd, hN_pos.ne'⟩)
    choose ck ak hck_ne hck_eq using fun (k : d.properDivisors) => hih k.val k.property
    let Pck : K := ∏ k ∈ d.properDivisors.attach, ck k
    have hPck_ne : Pck ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hck_ne k
    have htail : (∏ k ∈ d.properDivisors, algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic k K)) =
        RatFunc.C Pck * ∏ r ∈ N.divisors,
          (1 - (RatFunc.X : RatFunc K) ^ r) ^ (∑ k ∈ d.properDivisors.attach, ak k r) := by
      rw [← Finset.prod_attach d.properDivisors]
      calc (∏ k ∈ d.properDivisors.attach,
              algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic k.val K))
          = ∏ k ∈ d.properDivisors.attach,
              (RatFunc.C (ck k) * ∏ r ∈ N.divisors, (1 - (RatFunc.X : RatFunc K) ^ r) ^ (ak k r)) :=
            Finset.prod_congr rfl fun k _ => hck_eq k
        _ = (∏ k ∈ d.properDivisors.attach, RatFunc.C (ck k)) *
            ∏ k ∈ d.properDivisors.attach, ∏ r ∈ N.divisors,
              (1 - (RatFunc.X : RatFunc K) ^ r) ^ (ak k r) := Finset.prod_mul_distrib
        _ = RatFunc.C Pck * ∏ r ∈ N.divisors, ∏ k ∈ d.properDivisors.attach,
              (1 - (RatFunc.X : RatFunc K) ^ r) ^ (ak k r) := by
            rw [← map_prod, Finset.prod_comm]
        _ = RatFunc.C Pck * ∏ r ∈ N.divisors,
              (1 - (RatFunc.X : RatFunc K) ^ r) ^ (∑ k ∈ d.properDivisors.attach, ak k r) := by
            congr 1; refine Finset.prod_congr rfl fun r hr => ?_
            have hr0 : 0 < r := Nat.pos_of_mem_divisors hr
            have hne : (1 - (RatFunc.X : RatFunc K) ^ r) ≠ 0 := one_sub_T_pow_ne_zero K hr0
            exact prod_zpow_eq_zpow_sum hne _ _
    have htail_ne : (∏ k ∈ d.properDivisors,
        algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic k K)) ≠ 0 := by
      rw [htail]
      refine mul_ne_zero (fun h => hPck_ne (RatFunc.C.injective (h.trans (map_zero _).symm))) ?_
      exact Finset.prod_ne_zero_iff.mpr fun r hr =>
        zpow_ne_zero _ (one_sub_T_pow_ne_zero K (Nat.pos_of_mem_divisors hr))
    refine ⟨-(Pck⁻¹), fun r => (if r = d then 1 else 0) - ∑ k ∈ d.properDivisors.attach, ak k r,
      neg_ne_zero.mpr (inv_ne_zero hPck_ne), ?_⟩
    apply mul_right_cancel₀ htail_ne
    rw [hprod, htail]
    have hCmul : RatFunc.C (-(Pck⁻¹)) * RatFunc.C Pck = -1 := by
      rw [← map_mul, neg_mul, inv_mul_cancel₀ hPck_ne, map_neg, map_one]
    have hprod_mul :
        (∏ r ∈ N.divisors, (1 - (RatFunc.X : RatFunc K) ^ r) ^
          ((if r = d then (1 : ℤ) else 0) - ∑ k ∈ d.properDivisors.attach, ak k r)) *
        (∏ r ∈ N.divisors, (1 - (RatFunc.X : RatFunc K) ^ r) ^
          (∑ k ∈ d.properDivisors.attach, ak k r)) =
        1 - (RatFunc.X : RatFunc K) ^ d := by
      rw [← Finset.prod_mul_distrib]
      have h1 : (∏ r ∈ N.divisors,
          (1 - (RatFunc.X : RatFunc K) ^ r) ^
            ((if r = d then (1 : ℤ) else 0) - ∑ k ∈ d.properDivisors.attach, ak k r) *
          (1 - (RatFunc.X : RatFunc K) ^ r) ^
            (∑ k ∈ d.properDivisors.attach, ak k r)) =
          ∏ r ∈ N.divisors, (1 - (RatFunc.X : RatFunc K) ^ r) ^ (if r = d then (1 : ℤ) else 0) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [← zpow_add₀ (one_sub_T_pow_ne_zero K (Nat.pos_of_mem_divisors hr)), sub_add_cancel]
      rw [h1, Finset.prod_eq_single d]
      · simp
      · intro r _ hrd; simp [hrd]
      · intro hnot; exact (hnot hd).elim
    calc (RatFunc.X : RatFunc K) ^ d - 1 = (-1) * (1 - (RatFunc.X : RatFunc K) ^ d) := by ring
      _ = (RatFunc.C (-(Pck⁻¹)) * RatFunc.C Pck) *
          ((∏ r ∈ N.divisors, (1 - (RatFunc.X : RatFunc K) ^ r) ^
            ((if r = d then (1 : ℤ) else 0) - ∑ k ∈ d.properDivisors.attach, ak k r)) *
           (∏ r ∈ N.divisors, (1 - (RatFunc.X : RatFunc K) ^ r) ^
            (∑ k ∈ d.properDivisors.attach, ak k r))) := by rw [hCmul, hprod_mul]
      _ = _ := by ring

private lemma one_add_T_pow_ne_zero (K : Type) [Field K] {m : ℕ} (hm : 0 < m) :
    (1 + (RatFunc.X : RatFunc K) ^ m) ≠ 0 := by
  have hfac : (1 - (RatFunc.X : RatFunc K) ^ m) * (1 + (RatFunc.X : RatFunc K) ^ m) =
      1 - (RatFunc.X : RatFunc K) ^ (2 * m) := by rw [mul_comm 2 m, pow_mul]; ring
  exact right_ne_zero_of_mul (hfac.symm ▸ one_sub_T_pow_ne_zero K (by omega))

private lemma cyclotomic_even_decomp {K : Type} [Field K] {N : ℕ} (hN_pos : 0 < N) (hN_odd : Odd N) :
    ∀ d ∈ N.divisors, ∃ b : ℕ → ℤ,
      algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic (2 * d) K) =
        ∏ r ∈ N.divisors, (1 + (RatFunc.X : RatFunc K) ^ r) ^ (b r) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    have hd_dvd : d ∣ N := (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hN_pos
    have hd_odd : Odd d := hN_odd.of_dvd_nat hd_dvd
    have hprod := congrArg (algebraMap K[X] (RatFunc K))
      (prod_cyclotomic_even (K := K) hd_pos hd_odd)
    rw [map_prod, map_add, map_one, map_pow, RatFunc.algebraMap_X] at hprod
    have hsplit : d.divisors = insert d d.properDivisors := by
      ext k; simp only [Nat.mem_divisors, Nat.mem_properDivisors, Finset.mem_insert]
      constructor
      · rintro ⟨hk, _⟩
        by_cases hkeq : k = d
        · exact Or.inl hkeq
        · exact Or.inr ⟨hk, lt_of_le_of_ne (Nat.le_of_dvd hd_pos hk) hkeq⟩
      · rintro (rfl | ⟨hk, _⟩)
        · exact ⟨dvd_rfl, hd_pos.ne'⟩
        · exact ⟨hk, hd_pos.ne'⟩
    have hd_not_prop : d ∉ d.properDivisors := by simp [Nat.mem_properDivisors]
    rw [hsplit, Finset.prod_insert hd_not_prop] at hprod
    have hih : ∀ k ∈ d.properDivisors, ∃ bk : ℕ → ℤ,
        algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic (2 * k) K) =
          ∏ r ∈ N.divisors, (1 + (RatFunc.X : RatFunc K) ^ r) ^ (bk r) := by
      intro k hk
      obtain ⟨hkd, hklt⟩ := Nat.mem_properDivisors.mp hk
      exact ih k hklt (Nat.mem_divisors.mpr ⟨dvd_trans hkd hd_dvd, hN_pos.ne'⟩)
    choose bk hbk_eq using fun (k : d.properDivisors) => hih k.val k.property
    have htail : (∏ k ∈ d.properDivisors,
          algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic (2 * k) K)) =
        ∏ r ∈ N.divisors,
          (1 + (RatFunc.X : RatFunc K) ^ r) ^ (∑ k ∈ d.properDivisors.attach, bk k r) := by
      rw [← Finset.prod_attach d.properDivisors]
      calc (∏ k ∈ d.properDivisors.attach,
              algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic (2 * k.val) K))
          = ∏ k ∈ d.properDivisors.attach, ∏ r ∈ N.divisors,
              (1 + (RatFunc.X : RatFunc K) ^ r) ^ (bk k r) :=
            Finset.prod_congr rfl fun k _ => hbk_eq k
        _ = ∏ r ∈ N.divisors, ∏ k ∈ d.properDivisors.attach,
              (1 + (RatFunc.X : RatFunc K) ^ r) ^ (bk k r) := Finset.prod_comm
        _ = ∏ r ∈ N.divisors,
              (1 + (RatFunc.X : RatFunc K) ^ r) ^ (∑ k ∈ d.properDivisors.attach, bk k r) := by
            refine Finset.prod_congr rfl fun r hr => ?_
            exact prod_zpow_eq_zpow_sum (one_add_T_pow_ne_zero K (Nat.pos_of_mem_divisors hr)) _ _
    have htail_ne : (∏ k ∈ d.properDivisors,
        algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic (2 * k) K)) ≠ 0 := by
      rw [htail]
      exact Finset.prod_ne_zero_iff.mpr fun r hr =>
        zpow_ne_zero _ (one_add_T_pow_ne_zero K (Nat.pos_of_mem_divisors hr))
    refine ⟨fun r => (if r = d then 1 else 0) - ∑ k ∈ d.properDivisors.attach, bk k r, ?_⟩
    apply mul_right_cancel₀ htail_ne
    rw [hprod, htail, ← Finset.prod_mul_distrib]
    have h1 : (∏ r ∈ N.divisors,
        (1 + (RatFunc.X : RatFunc K) ^ r) ^
          ((if r = d then (1 : ℤ) else 0) - ∑ k ∈ d.properDivisors.attach, bk k r) *
        (1 + (RatFunc.X : RatFunc K) ^ r) ^
          (∑ k ∈ d.properDivisors.attach, bk k r)) =
        ∏ r ∈ N.divisors, (1 + (RatFunc.X : RatFunc K) ^ r) ^ (if r = d then (1 : ℤ) else 0) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [← zpow_add₀ (one_add_T_pow_ne_zero K (Nat.pos_of_mem_divisors hr)), sub_add_cancel]
    rw [h1, Finset.prod_eq_single d]
    · simp
    · intro r _ hrd; simp [hrd]
    · intro hnot; exact (hnot hd).elim

lemma inv_one_sub_dvd_mem_adjoin {R K : Type} [CommRing R] [Field K] [Algebra R (RatFunc K)]
    {N d : ℕ} (hN_pos : 0 < N) (hd : d ∣ N) (hd_pos : 0 < d) :
    let T : RatFunc K := RatFunc.X
    (1 - T ^ (2 * d))⁻¹ ∈ Algebra.adjoin R ({T, (1 - T ^ (2 * N))⁻¹} : Set (RatFunc K)) := by
  intro T
  let q := N / d
  have hmul : 2 * N = (2 * d) * q := by
    rw [mul_assoc, Nat.mul_div_cancel' hd]
  have hgeom : (1 - T ^ (2 * d)) * (∑ j ∈ Finset.range q, (T ^ (2 * d)) ^ j) = 1 - T ^ (2 * N) := by
    have h1 := geom_sum_mul (T ^ (2 * d)) q
    rw [← pow_mul, ← hmul] at h1
    linear_combination -h1
  have hinv_eq : (1 - T ^ (2 * d))⁻¹ =
      (1 - T ^ (2 * N))⁻¹ * (∑ j ∈ Finset.range q, (T ^ (2 * d)) ^ j) := by
    apply mul_left_cancel₀ (one_sub_T_pow_ne_zero K (show 0 < 2 * d by omega))
    rw [mul_inv_cancel₀ (one_sub_T_pow_ne_zero K (show 0 < 2 * d by omega))]
    calc (1 : RatFunc K) = (1 - T ^ (2 * N))⁻¹ * (1 - T ^ (2 * N)) :=
          (inv_mul_cancel₀ (one_sub_T_pow_ne_zero K (show 0 < 2 * N by omega))).symm
      _ = (1 - T ^ (2 * N))⁻¹ * ((1 - T ^ (2 * d)) * ∑ j ∈ Finset.range q, (T ^ (2 * d)) ^ j) := by
          rw [hgeom]
      _ = (1 - T ^ (2 * d)) * ((1 - T ^ (2 * N))⁻¹ * ∑ j ∈ Finset.range q, (T ^ (2 * d)) ^ j) := by
          ring
  rw [hinv_eq]
  let S := Algebra.adjoin R ({T, (1 - T ^ (2 * N))⁻¹} : Set (RatFunc K))
  have hT : T ∈ S := Algebra.subset_adjoin (by simp)
  have hN : (1 - T ^ (2 * N))⁻¹ ∈ S := Algebra.subset_adjoin (by simp)
  exact S.mul_mem hN (S.sum_mem fun j _ => S.pow_mem (S.pow_mem hT _) _)

lemma Dring_divisors_eq {K : Type} [Field K] {N : ℕ} (hN : 1 < N) :
    let T : RatFunc K := RatFunc.X
    Dring K ((N.divisors.erase 1 : Finset ℕ) : Set ℕ) =
      Algebra.adjoin K ({T, (1 - T ^ (2 * N))⁻¹} : Set (RatFunc K)) := by
  intro T
  apply le_antisymm
  · rw [Dring, Algebra.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | ⟨d, hd, rfl⟩
    · exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · rw [Finset.mem_coe, Finset.mem_erase, Nat.mem_divisors] at hd
      exact inv_one_sub_dvd_mem_adjoin (by omega) hd.2.1 (Nat.pos_of_dvd_of_pos hd.2.1 (by omega))
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Algebra.subset_adjoin (Or.inl rfl)
    · refine Algebra.subset_adjoin (Or.inr ⟨N, ?_, rfl⟩)
      rw [Finset.mem_coe, Finset.mem_erase, Nat.mem_divisors]
      exact ⟨by omega, dvd_rfl, by omega⟩

lemma Lring_divisors_eq {K : Type} [Field K] {N : ℕ} (hN : 1 < N) :
    let T : RatFunc K := RatFunc.X
    Lring K ((N.divisors.erase 1 : Finset ℕ) : Set ℕ) =
      Algebra.adjoin ℤ ({T, (1 - T ^ (2 * N))⁻¹} : Set (RatFunc K)) := by
  intro T
  apply le_antisymm
  · rw [Lring, Algebra.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | ⟨d, hd, rfl⟩
    · exact Algebra.subset_adjoin (Set.mem_insert _ _)
    · rw [Finset.mem_coe, Finset.mem_erase, Nat.mem_divisors] at hd
      exact inv_one_sub_dvd_mem_adjoin (by omega) hd.2.1 (Nat.pos_of_dvd_of_pos hd.2.1 (by omega))
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Algebra.subset_adjoin (Or.inl rfl)
    · refine Algebra.subset_adjoin (Or.inr ⟨N, ?_, rfl⟩)
      rw [Finset.mem_coe, Finset.mem_erase, Nat.mem_divisors]
      exact ⟨by omega, dvd_rfl, by omega⟩

lemma cyclotomic_unit_rigidity {K : Type} [Field K] [CharZero K]
    {N : ℕ} (hN_gt1 : 1 < N) (hN_odd : Odd N) (hN_sqf : Squarefree N)
    (hirr : Irreducible (Polynomial.cyclotomic (2 * N) K)) :
    let A : Set ℕ := ((N.divisors.erase 1 : Finset ℕ) : Set ℕ)
    ∀ u : RatFunc K, u ∈ Dring K A → u⁻¹ ∈ Dring K A → u ≠ 0 →
      (∃ h ∈ Dring K A, u - 1 = (RatFunc.X : RatFunc K) ^ 3 * h) →
      ∃ (B0 : Finset ℕ) (a b : ℕ → ℤ), (B0 : Set ℕ) ⊆ A ∧
        u = ∏ p ∈ B0, (1 - (RatFunc.X : RatFunc K) ^ p) ^ (a p) *
          (1 + (RatFunc.X : RatFunc K) ^ p) ^ (b p) := by
  classical
  intro A u huD huiD hu_ne hcong
  have hN_pos : 0 < N := by omega
  have h2N_pos : 0 < 2 * N := by omega
  have h2N_sqf : Squarefree (2 * N) :=
    (Nat.squarefree_mul (Nat.coprime_two_left.mpr hN_odd)).mpr ⟨Nat.prime_two.squarefree, hN_sqf⟩
  have hcyc_irr : ∀ d ∈ (2 * N).divisors, Irreducible (Polynomial.cyclotomic d K) := fun d hd =>
    cyclotomic_irreducible_of_dvd h2N_pos h2N_sqf hirr (Nat.mem_divisors.mp hd).1
  let T : RatFunc K := RatFunc.X
  -- Step 1: Express u in Dring K {N}, so u * (1 - T^(2*N))^e1 = P1 and P1 ∣ (1 - X^(2*N))^(e1 + e2)
  have hD_eq : Dring K A = Dring K ({N} : Set ℕ) := by
    rw [Dring_divisors_eq hN_gt1]
    dsimp [Dring, genSet]; congr 1; ext x; simp
  have huN : u ∈ Dring K ({N} : Set ℕ) := hD_eq ▸ huD
  have huiN : u⁻¹ ∈ Dring K ({N} : Set ℕ) := hD_eq ▸ huiD
  have hN_singleton_pos : ∀ p ∈ ({N} : Set ℕ), 0 < p := by rintro p rfl; exact hN_pos
  obtain ⟨B1, e1f, P1, hB1, hP1⟩ := Dring_denominators hN_singleton_pos huN
  obtain ⟨B2, e2f, P2, hB2, hP2⟩ := Dring_denominators hN_singleton_pos huiN
  let e1 : ℕ := if N ∈ B1 then e1f N else 0
  let e2 : ℕ := if N ∈ B2 then e2f N else 0
  have hprod1 : (∏ p ∈ B1, (1 - T ^ (2 * p)) ^ (e1f p)) = (1 - T ^ (2 * N)) ^ e1 := by
    by_cases hmem : N ∈ B1
    · have hBeq : B1 = {N} := by
        ext p; simp only [Finset.mem_singleton]
        exact ⟨fun hp => hB1 hp, fun hp => hp ▸ hmem⟩
      rw [hBeq, Finset.prod_singleton]; simp [e1, hmem]
    · have hBeq : B1 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp; exact hmem ((Set.mem_singleton_iff.mp (hB1 hp)) ▸ hp)
      rw [hBeq, Finset.prod_empty]; simp [e1, hmem]
  have hprod2 : (∏ p ∈ B2, (1 - T ^ (2 * p)) ^ (e2f p)) = (1 - T ^ (2 * N)) ^ e2 := by
    by_cases hmem : N ∈ B2
    · have hBeq : B2 = {N} := by
        ext p; simp only [Finset.mem_singleton]
        exact ⟨fun hp => hB2 hp, fun hp => hp ▸ hmem⟩
      rw [hBeq, Finset.prod_singleton]; simp [e2, hmem]
    · have hBeq : B2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp; exact hmem ((Set.mem_singleton_iff.mp (hB2 hp)) ▸ hp)
      rw [hBeq, Finset.prod_empty]; simp [e2, hmem]
  rw [hprod1] at hP1
  rw [hprod2] at hP2
  have hP12 : P1 * P2 = (1 - (Polynomial.X : K[X]) ^ (2 * N)) ^ (e1 + e2) := by
    apply RatFunc.algebraMap_injective K
    rw [map_mul, ← hP1, ← hP2, map_pow, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    calc (u * (1 - T ^ (2 * N)) ^ e1) * (u⁻¹ * (1 - T ^ (2 * N)) ^ e2)
        = (u * u⁻¹) * ((1 - T ^ (2 * N)) ^ e1 * (1 - T ^ (2 * N)) ^ e2) := by ring
      _ = (1 - T ^ (2 * N)) ^ (e1 + e2) := by rw [mul_inv_cancel₀ hu_ne, one_mul, ← pow_add]
  have hP1_dvd : P1 ∣ (∏ d ∈ (2 * N).divisors, Polynomial.cyclotomic d K) ^ (e1 + e2) := by
    have hprod2N := Polynomial.prod_cyclotomic_eq_X_pow_sub_one h2N_pos K
    refine ⟨(-1) ^ (e1 + e2) * P2, ?_⟩
    have hneg : (Polynomial.X : K[X]) ^ (2 * N) - 1 = (-1) * (1 - (Polynomial.X : K[X]) ^ (2 * N)) := by ring
    rw [hprod2N, hneg, mul_pow, ← hP12]; ring
  obtain ⟨c1, m, hc1_ne, hP1_eq⟩ := poly_dvd_prod_irreducible_pow
    (2 * N).divisors (fun d => Polynomial.cyclotomic d K) hcyc_irr (e1 + e2) P1 hP1_dvd
  -- Step 2: Express u as RatFunc.C c2 * ∏ d ∈ (2*N).divisors, (cyclotomic d)^k_d
  let k : ℕ → ℤ := fun d => (m d : ℤ) - (e1 : ℤ)
  let c2 : K := (-1) ^ e1 * c1
  have hc2_ne : c2 ≠ 0 := mul_ne_zero (pow_ne_zero e1 (by norm_num)) hc1_ne
  have hcyc_ne : ∀ d ∈ (2 * N).divisors,
      algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic d K) ≠ 0 := fun d hd =>
    RatFunc.algebraMap_ne_zero (hcyc_irr d hd).ne_zero
  have hu_cyc : u = RatFunc.C c2 * ∏ d ∈ (2 * N).divisors,
      (algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic d K)) ^ (k d) := by
    have hden_ne : (1 - T ^ (2 * N)) ^ e1 ≠ 0 :=
      pow_ne_zero e1 (one_sub_T_pow_ne_zero K h2N_pos)
    apply mul_right_cancel₀ hden_ne
    rw [hP1, hP1_eq, map_mul, RatFunc.algebraMap_C, map_prod]
    have hden_eq : (1 - T ^ (2 * N)) ^ e1 =
        RatFunc.C ((-1 : K) ^ e1) *
        ∏ d ∈ (2 * N).divisors, (algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic d K)) ^ e1 := by
      have hprod2N := congrArg (algebraMap K[X] (RatFunc K))
        (Polynomial.prod_cyclotomic_eq_X_pow_sub_one h2N_pos K)
      rw [map_prod, map_sub, map_pow, map_one, RatFunc.algebraMap_X] at hprod2N
      rw [Finset.prod_pow, hprod2N, map_pow, map_neg, map_one, ← mul_pow]
      congr 1; ring
    rw [hden_eq]
    have hCeq : RatFunc.C c2 * RatFunc.C ((-1 : K) ^ e1) = RatFunc.C c1 := by
      dsimp [c2]; rw [← map_mul]; congr 1
      calc (-1 : K) ^ e1 * c1 * (-1 : K) ^ e1 = ((-1 : K) * (-1 : K)) ^ e1 * c1 := by
            rw [mul_pow]; ring
        _ = c1 := by norm_num
    have hPeq : (∏ d ∈ (2 * N).divisors,
          (algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic d K)) ^ (k d)) *
        (∏ d ∈ (2 * N).divisors,
          (algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic d K)) ^ e1) =
        ∏ d ∈ (2 * N).divisors,
          algebraMap K[X] (RatFunc K) ((Polynomial.cyclotomic d K) ^ (m d)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d hd => ?_
      rw [map_pow, ← zpow_natCast _ e1, ← zpow_add₀ (hcyc_ne d hd)]
      dsimp [k]; rw [sub_add_cancel, zpow_natCast]
    calc RatFunc.C c1 * ∏ d ∈ (2 * N).divisors,
            algebraMap K[X] (RatFunc K) ((Polynomial.cyclotomic d K) ^ (m d))
        = (RatFunc.C c2 * RatFunc.C ((-1 : K) ^ e1)) *
          ((∏ d ∈ (2 * N).divisors,
              (algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic d K)) ^ (k d)) *
           (∏ d ∈ (2 * N).divisors,
              (algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic d K)) ^ e1)) := by
          rw [hCeq, hPeq]
      _ = _ := by ring
  -- Step 3: Substitute cyclotomic_odd_decomp and cyclotomic_even_decomp!
  obtain ⟨hdiv2N, hdisj2N⟩ := divisors_two_mul_odd hN_odd
  choose c_odd a_odd hc_odd_ne ha_odd_eq using
    fun (d : N.divisors) => cyclotomic_odd_decomp (K := K) hN_pos d.val d.property
  choose b_even hb_even_eq using
    fun (d : N.divisors) => cyclotomic_even_decomp (K := K) hN_pos hN_odd d.val d.property
  let c3 : K := c2 * ∏ d ∈ N.divisors.attach, (c_odd d) ^ (k d.val)
  have hc3_ne : c3 ≠ 0 := mul_ne_zero hc2_ne
    (Finset.prod_ne_zero_iff.mpr fun d _ => zpow_ne_zero _ (hc_odd_ne d))
  let a : ℕ → ℤ := fun r => ∑ d ∈ N.divisors.attach, k d.val * a_odd d r
  let b : ℕ → ℤ := fun r => ∑ d ∈ N.divisors.attach, k (2 * d.val) * b_even d r
  have hu_ab : u = RatFunc.C c3 * ∏ r ∈ N.divisors,
      (1 - T ^ r) ^ (a r) * (1 + T ^ r) ^ (b r) := by
    rw [hu_cyc, hdiv2N, Finset.prod_union hdisj2N, Finset.prod_image (fun x _ y _ h => by omega)]
    have hodd_part : (∏ d ∈ N.divisors,
          (algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic d K)) ^ (k d)) =
        RatFunc.C (∏ d ∈ N.divisors.attach, (c_odd d) ^ (k d.val)) *
        ∏ r ∈ N.divisors, (1 - T ^ r) ^ (a r) := by
      rw [← Finset.prod_attach N.divisors]
      calc (∏ d ∈ N.divisors.attach,
              (algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic d.val K)) ^ (k d.val))
          = ∏ d ∈ N.divisors.attach,
              (RatFunc.C ((c_odd d) ^ (k d.val)) *
               ∏ r ∈ N.divisors, (1 - T ^ r) ^ (k d.val * a_odd d r)) := by
            refine Finset.prod_congr rfl fun d _ => ?_
            rw [ha_odd_eq d, mul_zpow, map_zpow₀, finset_prod_zpow]
            congr 1; refine Finset.prod_congr rfl fun r _ => by
              rw [← zpow_mul, mul_comm]
        _ = (∏ d ∈ N.divisors.attach, RatFunc.C ((c_odd d) ^ (k d.val))) *
            ∏ d ∈ N.divisors.attach, ∏ r ∈ N.divisors, (1 - T ^ r) ^ (k d.val * a_odd d r) :=
            Finset.prod_mul_distrib
        _ = RatFunc.C (∏ d ∈ N.divisors.attach, (c_odd d) ^ (k d.val)) *
            ∏ r ∈ N.divisors, ∏ d ∈ N.divisors.attach, (1 - T ^ r) ^ (k d.val * a_odd d r) := by
            rw [← map_prod, Finset.prod_comm]
        _ = RatFunc.C (∏ d ∈ N.divisors.attach, (c_odd d) ^ (k d.val)) *
            ∏ r ∈ N.divisors, (1 - T ^ r) ^ (a r) := by
            congr 1; refine Finset.prod_congr rfl fun r hr => ?_
            exact prod_zpow_eq_zpow_sum (one_sub_T_pow_ne_zero K (Nat.pos_of_mem_divisors hr)) _ _
    have heven_part : (∏ d ∈ N.divisors,
          (algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic (2 * d) K)) ^ (k (2 * d))) =
        ∏ r ∈ N.divisors, (1 + T ^ r) ^ (b r) := by
      rw [← Finset.prod_attach N.divisors]
      calc (∏ d ∈ N.divisors.attach,
              (algebraMap K[X] (RatFunc K) (Polynomial.cyclotomic (2 * d.val) K)) ^ (k (2 * d.val)))
          = ∏ d ∈ N.divisors.attach, ∏ r ∈ N.divisors, (1 + T ^ r) ^ (k (2 * d.val) * b_even d r) := by
            refine Finset.prod_congr rfl fun d _ => ?_
            rw [hb_even_eq d, finset_prod_zpow]
            refine Finset.prod_congr rfl fun r _ => by rw [← zpow_mul, mul_comm]
        _ = ∏ r ∈ N.divisors, ∏ d ∈ N.divisors.attach, (1 + T ^ r) ^ (k (2 * d.val) * b_even d r) :=
            Finset.prod_comm
        _ = ∏ r ∈ N.divisors, (1 + T ^ r) ^ (b r) := by
            refine Finset.prod_congr rfl fun r hr => ?_
            exact prod_zpow_eq_zpow_sum (one_add_T_pow_ne_zero K (Nat.pos_of_mem_divisors hr)) _ _
    rw [hodd_part, heven_part, Finset.prod_mul_distrib]
    have hC3 : RatFunc.C c3 = RatFunc.C c2 * RatFunc.C (∏ d ∈ N.divisors.attach, (c_odd d) ^ (k d.val)) := by
      dsimp only [c3]; rw [map_mul]
    rw [hC3]; ring
  -- Step 4: Kill c3, a 1, b 1 via jetMap mod T^3!
  have h1_mem : 1 ∈ N.divisors := Nat.mem_divisors.mpr ⟨one_dvd N, hN_pos.ne'⟩
  have hdiv_pos : ∀ r ∈ (N.divisors : Set ℕ), 0 < r := fun r hr => Nat.pos_of_mem_divisors hr
  have hD_sub : Dring K A ≤ Dring K (N.divisors : Set ℕ) :=
    Dring_mono (Finset.coe_subset.mpr (Finset.erase_subset 1 N.divisors))
  let φ := jetMap K (N.divisors : Set ℕ) hdiv_pos 3
  have hu_jet1 : φ ⟨u, hD_sub huD⟩ = 1 := by
    obtain ⟨h, hhD, hh⟩ := hcong
    have h0 : φ ⟨u - 1, (Dring K _).sub_mem (hD_sub huD) (Dring K _).one_mem⟩ = 0 :=
      (jetMap_eq_zero_iff_dvd hdiv_pos 3 _).mpr ⟨h, hD_sub hhD, hh⟩
    have hsub : (⟨u - 1, (Dring K _).sub_mem (hD_sub huD) (Dring K _).one_mem⟩ : Dring K _) =
        ⟨u, hD_sub huD⟩ - 1 := rfl
    rw [hsub, φ.map_sub, φ.map_one, sub_eq_zero] at h0
    exact h0
  have htail_jet : ∃ htailD : (∏ r ∈ N.divisors.erase 1, (1 - T ^ r) ^ (a r) * (1 + T ^ r) ^ (b r)) ∈
      Dring K (N.divisors : Set ℕ), φ ⟨_, htailD⟩ = 1 := by
    have hfac : ∀ r ∈ N.divisors.erase 1,
        ∃ hmem : (1 - T ^ r) ^ (a r) * (1 + T ^ r) ^ (b r) ∈ Dring K (N.divisors : Set ℕ),
          φ ⟨_, hmem⟩ = 1 := by
      intro r hr
      have hr1 : r ≠ 1 := (Finset.mem_erase.mp hr).1
      have hrd : r ∈ N.divisors := (Finset.mem_erase.mp hr).2
      have hr_odd : Odd r := hN_odd.of_dvd_nat (Nat.mem_divisors.mp hrd).1
      have hr_pos : 0 < r := Nat.pos_of_mem_divisors hrd
      have hr3 : 3 ≤ r := by
        obtain ⟨k, hk⟩ := hr_odd; omega
      exact jetMap_factor_gt hdiv_pos 3 hrd hr3 (a r) (b r)
    choose hmem h1 using hfac
    refine ⟨(Dring K _).prod_mem fun r hr => hmem r hr, ?_⟩
    have heq : (⟨∏ r ∈ N.divisors.erase 1, (1 - T ^ r) ^ (a r) * (1 + T ^ r) ^ (b r),
          (Dring K _).prod_mem fun r hr => hmem r hr⟩ : Dring K _) =
        ∏ r ∈ (N.divisors.erase 1).attach, ⟨_, hmem r.val r.property⟩ := by
      apply Subtype.ext
      change _ = (Dring K _).val (∏ r ∈ (N.divisors.erase 1).attach, ⟨_, hmem r.val r.property⟩)
      rw [map_prod]; exact (Finset.prod_attach (N.divisors.erase 1) _).symm
    rw [heq, map_prod]
    exact Finset.prod_eq_one fun r _ => h1 r.val r.property
  obtain ⟨htailD, htail1⟩ := htail_jet
  obtain ⟨hmidD, hmid_jet⟩ := jetMap_factor_mid (K := K) hdiv_pos 3 h1_mem (by decide : 3 ≤ 3 * 1) (a 1) (b 1)
  have hC3_D : RatFunc.C c3 ∈ Dring K (N.divisors : Set ℕ) := (Dring K _).algebraMap_mem c3
  have hC3_jet : φ ⟨RatFunc.C c3, hC3_D⟩ = mkJ K 3 (Polynomial.C c3) := by
    have hpoly : algebraMap K[X] (RatFunc K) (Polynomial.C c3) = RatFunc.C c3 :=
      RatFunc.algebraMap_C c3
    have h1 := jetMap_poly hdiv_pos 3 (Polynomial.C c3) (hpoly.symm ▸ hC3_D)
    have h2 : (⟨RatFunc.C c3, hC3_D⟩ : Dring K _) = ⟨algebraMap K[X] (RatFunc K) (Polynomial.C c3), hpoly.symm ▸ hC3_D⟩ :=
      Subtype.ext hpoly.symm
    rw [h2, h1]
  have hu_split : u = RatFunc.C c3 * ((1 - T ^ 1) ^ (a 1) * (1 + T ^ 1) ^ (b 1)) *
      ∏ r ∈ N.divisors.erase 1, (1 - T ^ r) ^ (a r) * (1 + T ^ r) ^ (b r) := by
    rw [hu_ab, ← Finset.mul_prod_erase N.divisors _ h1_mem]; ring
  have hjet_eq : mkJ K 3 (Polynomial.C c3 *
      (1 + Polynomial.C (zOfAB (a 1) (b 1) : K) * Polynomial.X ^ 1 +
        Polynomial.C (wOfAB (a 1) (b 1) : K) * Polynomial.X ^ (2 * 1))) = mkJ K 3 1 := by
    have heq : (⟨u, hD_sub huD⟩ : Dring K _) =
        ⟨RatFunc.C c3, hC3_D⟩ * ⟨_, hmidD⟩ * ⟨_, htailD⟩ := Subtype.ext hu_split
    have h1 := congrArg φ heq
    rw [hu_jet1, φ.map_mul, φ.map_mul, hC3_jet, hmid_jet, htail1, mul_one, ← map_mul] at h1
    rw [← h1, map_one]
  have hcoeffs := (mkJ_eq_iff K 3 _ _).mp hjet_eq
  have hc3_eq1 : c3 = 1 := by
    have h0 := hcoeffs 0 (by decide)
    rw [show 2 * 1 = 2 by rfl] at h0
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X_pow, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
      ↓reduceIte, mul_zero, add_zero, mul_one] at h0
    exact h0
  have hz1_eq0 : zOfAB (a 1) (b 1) = 0 := by
    have h1 := hcoeffs 1 (by decide)
    rw [show 2 * 1 = 2 by rfl] at h1
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X_pow, hc3_eq1, one_mul,
      show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
      zero_add, mul_zero, add_zero, mul_one] at h1
    exact Int.cast_eq_zero.mp h1
  have hw1_eq0 : wOfAB (a 1) (b 1) = 0 := by
    have h2 := hcoeffs 2 (by decide)
    rw [show 2 * 1 = 2 by rfl] at h2
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X_pow, hc3_eq1, one_mul,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ↓reduceIte, zero_add, mul_zero, mul_one] at h2
    exact Int.cast_eq_zero.mp h2
  have ha1_eq0 : a 1 = 0 ∧ b 1 = 0 := by
    have h1 : b 1 - a 1 = 0 := hz1_eq0
    have hba : b 1 = a 1 := by omega
    have h2 : ((b 1 - a 1) ^ 2 - a 1 - b 1) / 2 = 0 := hw1_eq0
    rw [hba, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub] at h2
    omega
  refine ⟨N.divisors.erase 1, a, b, Set.Subset.rfl, ?_⟩
  rw [hu_split, hc3_eq1, ha1_eq0.1, ha1_eq0.2, map_one, zpow_zero, zpow_zero, mul_one, one_mul, one_mul]

lemma divisors_split_gt_2r {W : ℕ → Prop} {n0 : ℕ} (G : PrimeGrid W n0)
    (hn0 : 3 ≤ n0) :
    let B : Finset ℕ := insert G.pStar G.Bsmall
    let N : ℕ := ∏ p ∈ B, p
    ∀ d ∈ N.divisors.erase 1, d ∉ G.Bsmall → 2 * G.r < d := by
  intro B N d hd hdNot
  have hB_prime : ∀ p ∈ B, Nat.Prime p ∧ Odd p := by
    intro p hp; rw [Finset.mem_insert] at hp
    rcases hp with rfl | hpS
    · exact G.hpStar_prime
    · exact G.hB_prime p hpS
  have hB_lo5 : ∀ p ∈ B, 4 * G.r < 5 * p := by
    intro p hp; rw [Finset.mem_insert] at hp
    rcases hp with rfl | hpS
    · have := G.hpStar_gt; have := G.hr_pos; omega
    · exact G.hB_lo p hpS
  have hr_big : 200 < G.r := by
    have hsh := G.hshift_hi 1 (by omega)
    simp only [shiftK, one_ne_zero, ↓reduceIte] at hsh
    have hk4 := G.hk_ge4
    omega
  have hd_ne1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
  have hd_dvd : d ∣ N := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hd).2
  have prime_mem_B : ∀ q : ℕ, Nat.Prime q → q ∣ N → q ∈ B := by
    intro q hq hqN
    obtain ⟨p, hpB, hqp⟩ := prime_dvd_finset_prod hq.prime hqN
    have hp_prime := (hB_prime p hpB).1
    rcases hp_prime.eq_one_or_self_of_dvd q hqp with h1 | hself
    · exact (hq.ne_one h1).elim
    · exact hself ▸ hpB
  by_cases hd_prime : Nat.Prime d
  · have hdB : d ∈ B := prime_mem_B d hd_prime hd_dvd
    rw [Finset.mem_insert] at hdB
    rcases hdB with rfl | hpS
    · exact G.hpStar_gt
    · exact (hdNot hpS).elim
  · have hd_ge2 : 2 ≤ d := by omega
    let p1 := d.minFac
    have hp1_prime : Nat.Prime p1 := Nat.minFac_prime (by omega)
    have hp1_dvd : p1 ∣ d := Nat.minFac_dvd d
    have hp1_ne_d : p1 ≠ d := fun heq => hd_prime (heq ▸ hp1_prime)
    have hp1_mem : p1 ∈ B := prime_mem_B p1 hp1_prime (dvd_trans hp1_dvd hd_dvd)
    let d' := d / p1
    have hd'_mul : p1 * d' = d := Nat.mul_div_cancel' hp1_dvd
    have hd'_ge2 : 2 ≤ d' := by
      cases hd' : d' with
      | zero => rw [hd', mul_zero] at hd'_mul; omega
      | succ k =>
        cases k with
        | zero => rw [hd', zero_add, mul_one] at hd'_mul; exact (hp1_ne_d hd'_mul).elim
        | succ m => omega
    let p2 := d'.minFac
    have hp2_prime : Nat.Prime p2 := Nat.minFac_prime (by omega)
    have hp2_dvd : p2 ∣ d' := Nat.minFac_dvd d'
    have hp2_le : p2 ≤ d' := Nat.le_of_dvd (by omega) hp2_dvd
    have hp2_mem : p2 ∈ B := prime_mem_B p2 hp2_prime
      (dvd_trans hp2_dvd (dvd_trans ⟨p1, by rw [mul_comm, hd'_mul]⟩ hd_dvd))
    have hmul_le : p1 * p2 ≤ d := by
      calc p1 * p2 ≤ p1 * d' := Nat.mul_le_mul_left p1 hp2_le
        _ = d := hd'_mul
    have hlo1 := hB_lo5 p1 hp1_mem
    have hlo2 := hB_lo5 p2 hp2_mem
    nlinarith

end

end Punc
