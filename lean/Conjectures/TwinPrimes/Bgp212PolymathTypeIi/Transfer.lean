import Conjectures.TwinPrimes.Bgp212PolymathTypeIi.Dyadic

/-
SPDX-License-Identifier: Apache-2.0
Copyright OpenAI and contributors.
Adapted for the single window of BGP212 from https://github.com/openai/PrimeGaps186/blob/61340d0b74163003b32756bb16e91d9209a5e330/PrimeGaps186.lean.
-/

open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open scoped MeasureTheory.BoundedContinuousFunction Pointwise

open MeasureTheory AddChar Filter Metric

namespace PrimeGap186

def b212_window (T Y : ℝ) (n : ℕ) : Prop :=
  ∃ r : ℕ, r ∣ n ∧ T / Y ≤ (r : ℝ) ∧ (r : ℝ) ≤ T

theorem b212_factor
    (Y Z : Set.Ici (1 : ℝ))
    (B n : ℕ) (T : ℝ) (hT : 1 ≤ T) (_hTn : T ≤ (n : ℝ))
    (hn : Squarefree n) (hdense : b212_window T Y n)
    (hsmall : (smallPrimePart B n : ℝ) ≤ (Z : ℝ)) :
    ∃ q r : ℕ, n = q * r ∧ 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧
      T / (Y : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ T * (Z : ℝ) ∧
      (∀ p ∈ q.primeFactors, B < p) := by
  classical
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  obtain ⟨r₀, ⟨q₀, hprod⟩, hrlo, hrhi⟩ := hdense
  have hprod₀ : n = q₀ * r₀ := hprod.trans (Nat.mul_comm ..)
  have hq₀pos : 0 < q₀ := Nat.pos_of_ne_zero (fun hz => hn.ne_zero (by simp [hprod₀,hz]))
  have hr₀pos : 0 < r₀ := Nat.pos_of_ne_zero (fun hz => hn.ne_zero (by simp [hprod₀,hz]))
  have hq₀dvd : q₀ ∣ n := ⟨r₀, hprod₀⟩
  have hq₀sf : Squarefree q₀ := hn.squarefree_of_dvd hq₀dvd
  let s := smallPrimePart B n
  let g := q₀.gcd s
  let q := q₀ / g
  let r := r₀ * g
  have hspos : 0 < s :=
    Finset.prod_pos fun p hp =>
      Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left s hq₀pos
  have hqpos : 0 < q := Nat.div_gcd_pos_of_pos_left s hq₀pos
  have hrpos : 0 < r := Nat.mul_pos hr₀pos hgpos
  have hqg : q * g = q₀ := Nat.div_mul_cancel (Nat.gcd_dvd_left q₀ s)
  have hprod : n = q * r := by
    calc
      n = q₀ * r₀ := hprod₀
      _ = (q * g) * r₀ := by rw [hqg]
      _ = q * r := by dsimp only [r]; ac_rfl
  have hsFactors : s.primeFactors = n.primeFactors.filter (fun p => p ≤ B) :=
    Nat.primeFactors_prod fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hqFactors : q.primeFactors = q₀.primeFactors \ s.primeFactors :=
    Nat.primeFactors_div_gcd hq₀sf hspos.ne'
  have hrough : ∀ p ∈ q.primeFactors, B < p := by
    intro p hp
    rw [hqFactors] at hp
    obtain ⟨hpq₀, hpnotS⟩ := Finset.mem_sdiff.mp hp
    have hpn : p ∈ n.primeFactors :=
      Nat.primeFactors_mono hq₀dvd hn.ne_zero hpq₀
    by_contra hnot
    exact hpnotS (by
      rw [hsFactors]
      exact Finset.mem_filter.mpr ⟨hpn, Nat.le_of_not_gt hnot⟩)
  have hgOne : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgpos
  have hgSmall : (g : ℝ) ≤ (Z : ℝ) := by
    exact (show (g : ℝ) ≤ (s : ℝ) by exact_mod_cast Nat.gcd_le_right q₀ hspos).trans
      hsmall

  have hrLower : T / (Y : ℝ) ≤ (r : ℝ) := by
    calc
      T / (Y : ℝ) ≤ (r₀ : ℝ) := hrlo
      _ ≤ (r₀ : ℝ) * (g : ℝ) := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hgOne (Nat.cast_nonneg r₀)
      _ = (r : ℝ) := by simp only [r, Nat.cast_mul]
  have hrUpper : (r : ℝ) ≤ T * (Z : ℝ) := by
    calc
      (r : ℝ) = (r₀ : ℝ) * (g : ℝ) := by simp only [r, Nat.cast_mul]
      _ ≤ T * (g : ℝ) := mul_le_mul_of_nonneg_right hrhi (Nat.cast_nonneg g)
      _ ≤ T * (Z : ℝ) := mul_le_mul_of_nonneg_left hgSmall hTpos.le
  refine ⟨q, r, hprod, hqpos, hrpos,
    Nat.coprime_of_squarefree_mul (hprod ▸ hn), hrLower, hrUpper, hrough⟩

theorem b212_select
    (Y Z : Set.Ici (1 : ℝ))
    (B : ℕ) (T : ℝ) (hT : 1 ≤ T) (E : Finset ℕ)
    (hE : ∀ n ∈ E, Squarefree n ∧ T ≤ (n : ℝ) ∧
      b212_window T Y n ∧
      (smallPrimePart B n : ℝ) ≤ (Z : ℝ)) :
    ∃ S : Finset (ℕ × ℕ),
      (∀ F : ℕ → ℝ, (∑ n ∈ E, F n) = ∑ p ∈ S, F (p.1 * p.2)) ∧
      Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) S ∧
      ∀ p ∈ S, p.1 * p.2 ∈ E ∧ 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
        T / (Y : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ T * (Z : ℝ) ∧
        (∀ t ∈ p.1.primeFactors, B < t) := by
  classical
  have hex : ∀ n : ℕ, ∃ q r : ℕ, n ∈ E → n = q * r ∧
      0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧
      T / (Y : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ T * (Z : ℝ) ∧
      (∀ p ∈ q.primeFactors, B < p) := by
    intro n
    by_cases hn : n ∈ E
    · obtain ⟨hnSq, hTn, hdn, hsmall⟩ := hE n hn
      obtain ⟨q, r, hqr⟩ :=
        b212_factor Y Z B n T hT hTn hnSq hdn hsmall
      exact ⟨q, r, fun _ => hqr⟩
    · exact ⟨0, 0, fun h => (hn h).elim⟩
  choose q r hqr using hex
  let pick : ℕ → ℕ × ℕ := fun n => (q n, r n)
  have hinj : Set.InjOn pick E := by
    intro n hn m hm hnm
    exact (hqr n hn).1.trans
      ((congrArg (fun p : ℕ × ℕ => p.1 * p.2) hnm).trans (hqr m hm).1.symm)
  refine ⟨E.image pick, ?_, ?_, ?_⟩
  · intro F
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro n hn
    exact congrArg F (hqr n hn).1
  · intro p hp p' hp' heq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hp'
    exact congrArg pick ((hqr n hn).1.trans (heq.trans (hqr m hm).1.symm))
  · intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨?_, (hqr n hn).2⟩
    simpa only [pick, ← (hqr n hn).1] using hn

section
open scoped ContDiff

open scoped Classical in
theorem b212_global
    (sieveOmega ε : ℝ) (hω : 0 < sieveOmega) (hε : 0 < ε)
    (hmargin : 24 * sieveOmega + 1000 * ε ≤ 1 / 2)
    {ι : Type*} (M N : ℝ → ι → ℝ) (α β : ℝ → ι → ℕ →₀ ℂ)
    (c C W X₀ : ℝ) (k s : ℕ)
    (hc : 0 < c) (hCscale : 1 ≤ C) (hW : 0 ≤ W) (hX₀ : Real.exp 1 ≤ X₀)
    (hscale : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      x / C ≤ M x i * N x i ∧ M x i * N x i ≤ C * x ∧
      x ^ (1 / 2 - 1 / 8 : ℝ) ≤ N x i ∧ N x i ≤ x ^ (1 / 2 : ℝ))
    (hsupport : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι,
      (∀ n ∈ (α x i).support,
        c * M x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * M x i) ∧
      (∀ n ∈ (β x i).support,
        c * N x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C * N x i))
    (hcoeff : ∀ x : ℝ, X₀ ≤ x → ∀ i : ι, ∀ n : ℕ,
      ‖α x i n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k ∧
      ‖β x i n‖ ≤ W * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ k)
    (hSW : ∀ A : ℝ, 0 < A →
      ∃ KSW XSW : ℝ, 0 < KSW ∧ X₀ ≤ XSW ∧
        ∀ x : ℝ, XSW ≤ x → ∀ i : ι,
        ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
          ‖fullDiscrepancy
              ((β x i).filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
            KSW * ((q * r).divisors.card : ℝ) ^ s * N x i /
              (Real.log x) ^ A) :
    ∀ A : ℝ, 0 < A →
      ∃ K X : ℝ, 0 < K ∧ X₀ ≤ X ∧
        ∀ x : ℝ, X ≤ x → ∀ i : ι, ∀ δ : ℝ, 0 < δ →
        24 * sieveOmega + 7 * δ - 5 * (Real.log (N x i) / Real.log x) + 1000 * ε ≤ -2 →
        8 * sieveOmega + 3 * δ - (Real.log (N x i) / Real.log x) + 1000 * ε ≤ 0 →
        ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) →
        ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
          (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * sieveOmega)⌋₊).filter (fun q =>
              q ∣ (∏ p ∈ I, p) ∧
                b212_window (x ^ (-5 * ε) * N x i) (max 1 (x ^ δ)) q),
            ‖fullDiscrepancy (finiteConvolution (α x i) (β x i)) q a‖) ≤
              K * x / (Real.log x) ^ A := by
  classical
  have hdyadic_bin_count (x θ : ℝ) (Q : ℕ) (hx : Real.exp 1 ≤ x)
      (hθ : 0 ≤ θ) (hQ : Q ≤ ⌊x ^ θ⌋₊) :
      ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤
        (1 + θ / Real.log 2) * Real.log x := by
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hx
    have hlogx : 1 ≤ Real.log x := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
    have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hQreal : (Q : ℝ) ≤ x ^ θ :=
      (show (Q : ℝ) ≤ (⌊x ^ θ⌋₊ : ℝ) by exact_mod_cast hQ).trans
        (Nat.floor_le (Real.rpow_nonneg hxpos.le θ))
    have hlogbound : (Nat.log 2 Q : ℝ) * Real.log 2 ≤ θ * Real.log x := by
      by_cases hQzero : Q = 0
      · simpa only [hQzero, Nat.log_zero_right, Nat.cast_zero, zero_mul] using
          mul_nonneg hθ (zero_le_one.trans hlogx)
      · have hpow : (2 : ℝ) ^ Nat.log 2 Q ≤ x ^ θ :=
          (show (2 : ℝ) ^ Nat.log 2 Q ≤ (Q : ℝ) by
            exact_mod_cast Nat.pow_log_le_self 2 hQzero).trans hQreal
        have h := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow
        simpa only [Real.log_pow, Real.log_rpow hxpos] using h
    have hquot : (Nat.log 2 Q : ℝ) ≤ θ * Real.log x / Real.log 2 :=
      (le_div_iff₀ hlogtwo).2 hlogbound
    calc
      ((Nat.log 2 Q + 1 : ℕ) : ℝ) = (Nat.log 2 Q : ℝ) + 1 := by norm_num
      _ ≤ θ * Real.log x / Real.log 2 + Real.log x := add_le_add hquot hlogx
      _ = (1 + θ / Real.log 2) * Real.log x := by ring
  have hpair_dyadic_cover (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (U V : ℕ)
      (hS : ∀ p ∈ S, 0 < p.1 ∧ p.1 ≤ U ∧ 0 < p.2 ∧ p.2 ≤ V)
      (hw : ∀ p ∈ S, 0 ≤ w p) :
      (∑ p ∈ S, w p) ≤
        ∑ j ∈ Finset.Icc 0 (Nat.log 2 U),
          ∑ k ∈ Finset.Icc 0 (Nat.log 2 V),
            ∑ p ∈ S.filter (fun p =>
              2 ^ j ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ j ∧
              2 ^ k ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k), w p := by
    have hmap : ∀ p ∈ S, (Nat.log 2 p.1, Nat.log 2 p.2) ∈
        (Finset.Icc 0 (Nat.log 2 U)) ×ˢ (Finset.Icc 0 (Nat.log 2 V)) := by
      intro p hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right (b := 2) (hS p hp).2.1⟩,
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right (b := 2) (hS p hp).2.2.2⟩⟩
    calc
      (∑ p ∈ S, w p) = ∑ j ∈ Finset.Icc 0 (Nat.log 2 U),
          ∑ k ∈ Finset.Icc 0 (Nat.log 2 V),
            ∑ p ∈ S.filter (fun p => Nat.log 2 p.1 = j ∧ Nat.log 2 p.2 = k), w p := by
        simpa only [Finset.sum_product, Prod.mk.injEq] using
          (Finset.sum_fiberwise_of_maps_to hmap w).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro k _
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hpS, hj, hk⟩ := Finset.mem_filter.mp hp
          refine Finset.mem_filter.mpr ⟨hpS, ?_, ?_, ?_, ?_⟩
          · simpa only [hj] using Nat.pow_log_le_self 2 (hS p hpS).1.ne'
          · simpa only [hj, pow_succ, Nat.mul_comm] using
              (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p.1).le
          · simpa only [hk] using Nat.pow_log_le_self 2 (hS p hpS).2.2.1.ne'
          · simpa only [hk, pow_succ, Nat.mul_comm] using
              (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p.2).le
        · intro p hp _
          exact hw p (Finset.mem_filter.mp hp).1
  have hprime_product_pos (P : Finset ℕ) (hP : ∀ t ∈ P, Nat.Prime t) :
      0 < ∏ t ∈ P, t :=
    Finset.prod_pos (fun t ht => (hP t ht).pos)
  have hprimitive_average_le (G : ℕ) (hG : 0 < G) (F : ℕ → ℝ) (E : ℝ)
      (hF : ∀ b ∈ primitiveResidues G, F b ≤ E) :
      (∑ b ∈ primitiveResidues G, F b) / (G.totient : ℝ) ≤ E := by
    have hcard : (primitiveResidues G).card = G.totient := by
      unfold primitiveResidues
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext b
      simp only [Finset.mem_filter, Nat.coprime_comm]
    have hphi : (G.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hG).ne'
    calc
      (∑ b ∈ primitiveResidues G, F b) / (G.totient : ℝ) ≤
          (∑ b ∈ primitiveResidues G, E) / (G.totient : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hF) (Nat.cast_nonneg _)
      _ = E := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        exact mul_div_cancel_left₀ E hphi
  let σ : ℝ := 1 / 8
  have hσlt : σ < 1 / 4 := by norm_num [σ]
  have hεbound : ε < 1 / 24 := by linarith only [hmargin,hω]
  let θ : ℝ := 1 / 2 + 2 * sieveOmega
  have hθpos : 0 < θ := by dsimp only [θ]; linarith only [hω]
  have hθlt : θ < 1 := by dsimp only [θ]; linarith only [hmargin,hε]
  have hCpos : 0 < C := zero_lt_one.trans_le hCscale
  let C' : ℝ := max 4 (max C W)
  let c' : ℝ := min c 1
  have hC'4 : 4 ≤ C' := le_max_left _ _
  have hC'C : C ≤ C' := (le_max_left C W).trans (le_max_right _ _)
  have hC'W : W ≤ C' := (le_max_right C W).trans (le_max_right _ _)
  have hC' : 1 ≤ C' := by linarith only [hC'4]
  have hc' : 0 < c' := lt_min hc zero_lt_one
  have hc'c : c' ≤ c := min_le_left _ _
  have hc'C' : c' ≤ C' := (min_le_right _ _).trans hC'
  have hCevent : ∀ᶠ x : ℝ in Filter.atTop, C ≤ x ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually
      (Filter.eventually_ge_atTop C)
  obtain ⟨XC, hXC⟩ := Filter.eventually_atTop.mp hCevent
  let Xbase : ℝ := max X₀ XC
  have hXbase₀ : X₀ ≤ Xbase := le_max_left _ _
  have hXbase : Real.exp 1 ≤ Xbase := hX₀.trans hXbase₀
  have hbalanced : ∀ x : ℝ, Xbase ≤ x → ∀ i : ι,
      x / C ≤ M x i * N x i ∧ M x i * N x i ≤ C * x ∧
      x ^ (1 / 8 : ℝ) ≤ M x i ∧ x ^ (1 / 8 : ℝ) ≤ N x i := by
    intro x hx i
    have hx₀ : X₀ ≤ x := hXbase₀.trans hx
    have hxexp : Real.exp 1 ≤ x := hX₀.trans hx₀
    have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
    have hx1 : 1 ≤ x :=
      (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hxexp
    obtain ⟨hMNlo, hMNhi, hNlo, hNhi⟩ := hscale x hx₀ i
    have hNpos : 0 < N x i := (Real.rpow_pos_of_pos hxpos _).trans_le hNlo
    have hMpos : 0 < M x i :=
      pos_of_mul_pos_left ((div_pos hxpos hCpos).trans_le hMNlo) hNpos.le
    have hCp : C ≤ x ^ (1 / 4 : ℝ) := hXC x ((le_max_right _ _).trans hx)
    have hMquarter : x ^ (1 / 4 : ℝ) ≤ M x i := by
      apply (mul_le_mul_iff_left₀ (mul_pos hCpos hNpos)).mp
      calc
        x ^ (1 / 4 : ℝ) * (C * N x i) ≤
            x ^ (1 / 4 : ℝ) * (x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hCp hNhi hNpos.le (Real.rpow_nonneg hxpos.le _))
            (Real.rpow_nonneg hxpos.le _)
        _ = x := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          norm_num
        _ ≤ M x i * (C * N x i) := by
          have hm := (div_le_iff₀ hCpos).mp hMNlo
          nlinarith only [hm]
    refine ⟨hMNlo, hMNhi, ?_, ?_⟩
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans hMquarter
    · exact (Real.rpow_le_rpow_of_exponent_le hx1
        (by linarith only [hσlt] : (1 / 8 : ℝ) ≤ 1 / 2 - σ)).trans hNlo
  have hsupportBase := fun x (hx : Xbase ≤ x) => hsupport x (hXbase₀.trans hx)
  have hcoeffBase := fun x (hx : Xbase ≤ x) => hcoeff x (hXbase₀.trans hx)
  have hSWbase : ∀ A : ℝ, 0 < A →
      ∃ KSW XSW : ℝ, 0 < KSW ∧ Xbase ≤ XSW ∧
        ∀ x : ℝ, XSW ≤ x → ∀ i : ι,
        ∀ q r a : ℕ, 0 < q → 0 < r → Nat.Coprime a q →
          ‖fullDiscrepancy ((β x i).filter (fun n : ℕ => Nat.Coprime n r)) q a‖ ≤
            KSW * ((q * r).divisors.card : ℝ) ^ s * N x i / (Real.log x) ^ A := by
    intro A hA
    obtain ⟨KSW, XSW, hKSW, _, hSW'⟩ := hSW A hA
    exact ⟨KSW, max Xbase XSW, hKSW, le_max_left _ _,
      fun x hx => hSW' x ((le_max_right _ _).trans hx)⟩
  intro A hA
  obtain ⟨B, KBV, XBV, hBpos, hKBV, hXBV, hBV⟩ :=
    balanced_bv_masked_uniform_log_saving M N α β c C W (1 / 8) Xbase k s
      hc hCscale hW (by norm_num) hXbase hbalanced hsupportBase hcoeffBase hSWbase A hA
  obtain ⟨KM, XM, hKM, hXM, hMean⟩ :=
    balanced_bv_meanTerm_uniform_log_saving M N α β c C W (1 / 8) Xbase k s
      hc hCscale hW (by norm_num) hXbase hbalanced hsupportBase hcoeffBase hSWbase
      θ (1 / 2 - 4 * ε) hθpos.le (by linarith only [hε]) A hA
  obtain ⟨KE, XE, hKE, hXE, hExceptional⟩ :=
    exceptional_smallPrimePart_fullDiscrepancy_log_saving
      θ hθpos hθlt (2 * k + 1) 0 (2 * k : ℕ) (C ^ 3)
      (one_le_pow₀ hCscale) A hA
  obtain ⟨XD, hXD, hDelta⟩ :=
    b212_rough sieveOmega ε C' c' C' c' C' hω hε hmargin
      hC' hc' hc'C' hc' hc'C' k k k k (A + 2) 1 (by linarith only [hA]) zero_lt_one
  have hZevent : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp ((Real.log x) ^ (2 / 3 : ℝ)) ≤ x ^ ε := by
    simpa only [Real.rpow_zero, one_mul] using
      small_prime_density_scale_absorption 0 ε hε
  have hLogevent : ∀ᶠ x : ℝ in Filter.atTop,
      ‖(Real.log x) ^ B‖ ≤ ‖x ^ ε‖ := by
    simpa only [one_mul] using
      (isLittleO_log_rpow_rpow_atTop B hε).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨XZ, hXZ⟩ := Filter.eventually_atTop.mp hZevent
  obtain ⟨XP, hXP⟩ := Filter.eventually_atTop.mp hLogevent
  let X : ℝ := max XBV (max XM (max XE (max XD (max XZ XP))))
  let Dθ : ℝ := 1 + θ / Real.log 2
  have hDθ : 0 < Dθ := by
    dsimp only [Dθ]
    exact add_pos zero_lt_one (div_pos hθpos (Real.log_pos (by norm_num)))
  let K : ℝ := KBV + KE * W ^ 2 + KM + C * Dθ ^ 2
  have hK : 0 < K := by
    dsimp only [K]
    positivity
  refine ⟨K, X, hK, hXbase₀.trans (hXBV.trans (le_max_left _ _)), ?_⟩
  intro x hx i δ hδ hγlt hγsec I hI a ha
  have hxBV : XBV ≤ x := (le_max_left _ _).trans hx
  have hxM : XM ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxE : XE ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hxD : XD ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx)))
  have hxZ : XZ ≤ x := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hx))))
  have hxP : XP ≤ x := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hx))))
  have hxbase : Xbase ≤ x := hXBV.trans hxBV
  have hx₀ : X₀ ≤ x := hXbase₀.trans hxbase
  have hxexp : Real.exp 1 ≤ x := hX₀.trans hx₀
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxexp
  have hx1 : 1 ≤ x :=
    (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)).trans hxexp
  have hlog1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog1
  obtain ⟨hMNlo, hMNhi, hNlo, hNhi⟩ := hscale x hx₀ i
  have hNpos : 0 < N x i := (Real.rpow_pos_of_pos hxpos _).trans_le hNlo
  have hMpos : 0 < M x i :=
    pos_of_mul_pos_left ((div_pos hxpos hCpos).trans_le hMNlo) hNpos.le
  have hMNpos : 0 < M x i * N x i := mul_pos hMpos hNpos
  let f : ℕ →₀ ℂ := finiteConvolution (α x i) (β x i)
  let Y : Set.Ici (1 : ℝ) := ⟨max 1 (x ^ δ), by exact le_max_left (1 : ℝ) (x ^ δ)⟩
  let Z : Set.Ici (1 : ℝ) :=
    ⟨Real.exp ((Real.log x) ^ (2 / 3 : ℝ)),
      Real.one_le_exp_iff.mpr (Real.rpow_nonneg hlogpos.le _)⟩
  let cutoff : ℕ := ⌊x ^ θ⌋₊
  let cutoffSmall : ℕ := ⌊x ^ (1 / 2 - ε)⌋₊
  let Brough : ℕ := ⌊Real.exp ((Real.log x) ^ (1 / 3 : ℝ))⌋₊
  let S₀ : Finset ℕ := (Finset.Icc 1 cutoff).filter (fun q =>
    q ∣ ∏ p ∈ I, p ∧
      b212_window (x ^ (-5 * ε) * N x i) Y q)
  let E : Finset ℕ := S₀.filter fun q =>
    cutoffSmall < q ∧ (smallPrimePart Brough q : ℝ) ≤ (Z : ℝ)
  let T : ℝ := x ^ (-5 * ε) * N x i
  have hY : (Y : ℝ) = x ^ δ := max_eq_right
    (Real.one_le_rpow hx1 hδ.le)
  have hZ : (Z : ℝ) ≤ x ^ ε := hXZ x hxZ
  have htwoPower : 2 ≤ x ^ ε := by
    calc
      (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ (Z : ℝ) := Real.exp_le_exp.mpr
        (Real.one_le_rpow hlog1 (by norm_num : (0 : ℝ) ≤ 2 / 3))
      _ ≤ x ^ ε := hZ

  have hT : 1 ≤ T := by
    calc
      1 ≤ x ^ (-5 * ε + (1 / 2 - σ)) :=
        Real.one_le_rpow hx1 (by linarith only [hεbound, hσlt])
      _ = x ^ (-5 * ε) * x ^ (1 / 2 - σ) := Real.rpow_add hxpos _ _
      _ ≤ T := mul_le_mul_of_nonneg_left hNlo (Real.rpow_nonneg hxpos.le _)
  have hTsmall : T ≤ x ^ (1 / 2 - ε) := by
    calc
      T ≤ x ^ (-5 * ε) * x ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hNhi (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (-5 * ε + 1 / 2) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ (1 / 2 - ε) := Real.rpow_le_rpow_of_exponent_le hx1
        (by linarith only [hε])
  have hTZ : T * (Z : ℝ) ≤ x ^ (-4 * ε) * N x i := by
    calc
      T * (Z : ℝ) ≤ (x ^ (-5 * ε) * N x i) * x ^ ε :=
        mul_le_mul_of_nonneg_left hZ (zero_le_one.trans hT)
      _ = x ^ (-4 * ε) * N x i := by
        rw [mul_right_comm, ← Real.rpow_add hxpos,
          show -5 * ε + ε = -4 * ε by ring]
  have hS₀data (q : ℕ) (hq : q ∈ S₀) :
      0 < q ∧ q ≤ cutoff ∧ q ∣ ∏ p ∈ I, p := by
    obtain ⟨hinterval, hdiv, _⟩ := Finset.mem_filter.mp hq
    exact ⟨(Finset.mem_Icc.mp hinterval).1,
      (Finset.mem_Icc.mp hinterval).2, hdiv⟩
  have hproductSquarefree : Squarefree (∏ p ∈ I, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hI p hp) (hI q hq)).mpr hpq)
    · intro p hp
      exact (hI p hp).squarefree
  have hS₀subset : S₀ ⊆ Finset.Icc 1 ⌊x ^ θ⌋₊ := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨(hS₀data q hq).1, (hS₀data q hq).2.1⟩
  have hS₀primitive (q : ℕ) (hq : q ∈ S₀) : Nat.Coprime a q :=
    ha.of_dvd_right (hS₀data q hq).2.2
  have hlogB : (Real.log x) ^ B ≤ x ^ ε := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlogpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _)] using hXP x hxP
  have hsmallcut : x ^ (1 / 2 - ε) ≤ Real.sqrt x / (Real.log x) ^ B := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogpos B)).mpr
    calc
      x ^ (1 / 2 - ε) * (Real.log x) ^ B ≤ x ^ (1 / 2 - ε) * x ^ ε :=
        mul_le_mul_of_nonneg_left hlogB (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring
      _ = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
  let U : ℕ := ⌊Real.sqrt x / (Real.log x) ^ B⌋₊
  have hsmallU : cutoffSmall ≤ U := Nat.floor_mono hsmallcut
  let F (q : ℕ) : ℝ := ⨆ b : (ZMod q)ˣ, ‖fullDiscrepancy f q (b : ZMod q).val‖
  have hFnonneg (q : ℕ) (hq : 0 < q) : 0 ≤ F q := by
    let : NeZero q := ⟨hq.ne'⟩
    have hb : BddAbove (Set.range fun b : (ZMod q)ˣ =>
        ‖fullDiscrepancy f q (b : ZMod q).val‖) := (Set.finite_range _).bddAbove
    exact (norm_nonneg _).trans (le_ciSup hb (1 : (ZMod q)ˣ))
  have hFbound (q : ℕ) (hq : q ∈ S₀) : ‖fullDiscrepancy f q a‖ ≤ F q := by
    let : NeZero q := ⟨(hS₀data q hq).1.ne'⟩
    have hb : BddAbove (Set.range fun b : (ZMod q)ˣ =>
        ‖fullDiscrepancy f q (b : ZMod q).val‖) := (Set.finite_range _).bddAbove
    have heq : ‖fullDiscrepancy f q
        (ZMod.unitOfCoprime a (hS₀primitive q hq) : ZMod q).val‖ =
          ‖fullDiscrepancy f q a‖ := by
      simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, fullDiscrepancy,
        progressionMass, Nat.mod_mod]
    exact heq.symm.trans_le (le_ciSup hb (ZMod.unitOfCoprime a (hS₀primitive q hq)))
  have hfilterOne : f.filter (fun n : ℕ => Nat.Coprime n 1) = f := by
    ext n
    simp only [Finsupp.filter_apply]
    exact ite_eq_left (Nat.coprime_one_right n)
  have hBVone : (∑ q ∈ Finset.Ioc 0 U, F q) ≤ KBV * x / (Real.log x) ^ A := by
    have hb := hBV x hxBV i 1 zero_lt_one
    change (∑ q ∈ Finset.Ioc 0 U,
      ⨆ b : (ZMod q)ˣ, ‖fullDiscrepancy
        (f.filter (fun n : ℕ => Nat.Coprime n 1)) q (b : ZMod q).val‖) ≤ _ at hb
    rw [hfilterOne] at hb
    simpa only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one,
      one_pow, mul_one, F] using hb
  have hsmallBound :
      (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) ≤
        KBV * x / (Real.log x) ^ A := by
    calc
      (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) ≤
          ∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), F q :=
        Finset.sum_le_sum fun q hq => hFbound q (Finset.mem_filter.mp hq).1
      _ ≤ ∑ q ∈ Finset.Ioc 0 U, F q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          obtain ⟨hqS, hqcut⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_Ioc.mpr ⟨(hS₀data q hqS).1, hqcut.trans hsmallU⟩
        · intro q hq _
          exact hFnonneg q (Finset.mem_Ioc.mp hq).1
      _ ≤ KBV * x / (Real.log x) ^ A := hBVone
  obtain ⟨hfSupport, hfCoeff⟩ := finiteConvolution_support_and_divisor_bound
    (α x i) (β x i) x (M x i) (N x i) c C W k
      hx1 hMpos hNpos hc hCscale hW hMNhi
      (hsupport x hx₀ i).1 (hsupport x hx₀ i).2
      (fun n _ => (hcoeff x hx₀ i n).1) (fun n _ => (hcoeff x hx₀ i n).2)
  have hExceptionalBound :
      (∑ q ∈ S₀.filter (fun q => (Z : ℝ) < (smallPrimePart Brough q : ℝ)),
        ‖fullDiscrepancy f q a‖) ≤ KE * W ^ 2 * x / (Real.log x) ^ A := by
    have hcoefE : ∀ n ∈ f.support,
        ‖f n‖ ≤ W ^ 2 * (n.divisors.card : ℝ) ^ (2 * k + 1) *
          (Real.log x) ^ ((2 * k : ℕ) : ℝ) := by
      intro n _
      simpa only [Real.rpow_natCast, f] using hfCoeff n
    have he := hExceptional x hxE (W ^ 2) (sq_nonneg W) S₀ hS₀subset
      (fun _ => a) hS₀primitive f hfSupport hcoefE
    simpa only [pow_zero, one_mul, Brough, Z] using he
  have hEdata (n : ℕ) (hn : n ∈ E) :
      Squarefree n ∧ T ≤ (n : ℝ) ∧
        b212_window T Y n ∧
        (smallPrimePart Brough n : ℝ) ≤ (Z : ℝ) := by
    obtain ⟨hnS, hnlarge, hnsmall⟩ := Finset.mem_filter.mp hn
    exact ⟨hproductSquarefree.squarefree_of_dvd (hS₀data n hnS).2.2,
      hTsmall.trans (Nat.lt_of_floor_lt hnlarge).le,
      (Finset.mem_filter.mp hnS).2.2, hnsmall⟩
  obtain ⟨S, hSsum, _hSinj, hSraw⟩ :=
    b212_select Y Z Brough T hT E hEdata
  have hS (p : ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ 0 < p.2 ∧ Squarefree (p.1 * p.2) ∧
        p.1 * p.2 ∈ E ∧ p.1 * p.2 ∣ (∏ t ∈ I, t) ∧
        T / (Y : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ T * (Z : ℝ) ∧

        (∀ t ∈ p.1.primeFactors, Brough < t) := by
    obtain ⟨hpE, hq, hr, _hcop, hlo, hhi, hrough⟩ := hSraw p hp
    have hpSource : p.1 * p.2 ∈ S₀ := (Finset.mem_filter.mp hpE).1
    have hdiv := (hS₀data _ hpSource).2.2
    exact ⟨hq, hr, hproductSquarefree.squarefree_of_dvd hdiv, hpE, hdiv,
      hlo, hhi, hrough⟩
  have hSpair (p : ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ cutoff ∧ p.2 ≤ cutoff ∧
        Nat.Coprime p.1 p.2 ∧ Nat.Coprime a (p.1 * p.2) := by
    obtain ⟨hq, hr, hsf, hpE, _, _, _, _⟩ := hS p hp
    have hpS : p.1 * p.2 ∈ S₀ := (Finset.mem_filter.mp hpE).1
    have hcut := (hS₀data _ hpS).2.1
    exact ⟨hq, hr, (Nat.le_mul_of_pos_right _ hr).trans hcut,
      (Nat.le_mul_of_pos_left _ hq).trans hcut,
      Nat.coprime_of_squarefree_mul hsf, hS₀primitive _ hpS⟩
  have hSmean (p : ℕ × ℕ) (hp : p ∈ S) :
      0 < p.1 ∧ p.1 ≤ ⌊x ^ θ⌋₊ ∧
        0 < p.2 ∧ p.2 ≤ ⌊x ^ (1 / 2 - 4 * ε)⌋₊ ∧ Nat.Coprime p.1 p.2 := by
    obtain ⟨hq, hr, hqcut, _, hcop, _⟩ := hSpair p hp
    refine ⟨hq, hqcut, hr, ?_, hcop⟩
    apply (Nat.le_floor_iff (Real.rpow_nonneg hxpos.le _)).mpr
    calc
      (p.2 : ℝ) ≤ T * (Z : ℝ) := (hS p hp).2.2.2.2.2.2.1
      _ ≤ x ^ (-4 * ε) * N x i := hTZ
      _ ≤ x ^ (-4 * ε) * x ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hNhi (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (1 / 2 - 4 * ε) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring
  have hMeanBound : (∑ p ∈ S, ‖meanTerm f p.1 p.2 a‖) ≤
      KM * x / (Real.log x) ^ A :=
    hMean x hxM i S hSmean a (fun p hp => (hSpair p hp).2.2.2.2.2)
  let γ : ℝ := Real.log (N x i) / Real.log x
  have hNγ : N x i = x ^ γ := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr hNpos)
      (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos hxpos γ))
    rw [Real.log_rpow hxpos]
    dsimp only [γ]
    field_simp

  have hγhi : γ ≤ 1 / 2 := by
    apply (div_le_iff₀ hlogpos).mpr
    have hn := Real.log_le_log hNpos hNhi
    rwa [Real.log_rpow hxpos] at hn
  have hδmax : δ ≤ 1 / 14 := by
    dsimp [γ] at hγhi
    linarith only [hγlt,hγhi,hε,hω]
  have hMNlo' : x / C' ≤ M x i * N x i :=
    (div_le_div_of_nonneg_left hxpos.le hCpos hC'C).trans hMNlo
  have hMNhi' : M x i * N x i ≤ C' * x :=
    hMNhi.trans (mul_le_mul_of_nonneg_right hC'C hxpos.le)
  have hαOpen : ∀ n ∈ (α x i).support,
      c' * M x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C' * M x i ∧
      ‖α x i n‖ ≤ C' * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ (k : ℝ) := by
    intro n hn
    obtain ⟨hnlo, hnhi⟩ := (hsupport x hx₀ i).1 n hn
    refine ⟨(mul_le_mul_of_nonneg_right hc'c hMpos.le).trans hnlo,
      hnhi.trans (mul_le_mul_of_nonneg_right hC'C hMpos.le), ?_⟩
    rw [Real.rpow_natCast]
    exact (hcoeff x hx₀ i n).1.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC'W (pow_nonneg (Nat.cast_nonneg _) _))
        (pow_nonneg hlogpos.le _))
  have hβOpen : ∀ n ∈ (β x i).support,
      c' * N x i ≤ (n : ℝ) ∧ (n : ℝ) ≤ C' * N x i ∧
      ‖β x i n‖ ≤ C' * (n.divisors.card : ℝ) ^ k * (Real.log x) ^ (k : ℝ) := by
    intro n hn
    obtain ⟨hnlo, hnhi⟩ := (hsupport x hx₀ i).2 n hn
    refine ⟨(mul_le_mul_of_nonneg_right hc'c hNpos.le).trans hnlo,
      hnhi.trans (mul_le_mul_of_nonneg_right hC'C hNpos.le), ?_⟩
    rw [Real.rpow_natCast]
    exact (hcoeff x hx₀ i n).2.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC'W (pow_nonneg (Nat.cast_nonneg _) _))
        (pow_nonneg hlogpos.le _))
  let G : ℕ := ∏ p ∈ I, p
  have hG : 0 < G := hprime_product_pos I hI
  have hDeltaBound (b : ℕ) (hb : b ∈ primitiveResidues G) :
      (∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖) ≤
        C * Dθ ^ 2 * x / (Real.log x) ^ A := by
    have hbG : Nat.Coprime b G := (Finset.mem_filter.mp hb).2
    have habG : Nat.Coprime (a * a * b) G := (ha.mul_left ha).mul_left hbG
    let J : Finset ℕ := Finset.Icc 0 (Nat.log 2 cutoff)
    let E₀ : ℝ := (M x i * N x i) * (Real.log x) ^ (-(A + 2))
    have hE₀ : 0 ≤ E₀ := mul_nonneg hMNpos.le (Real.rpow_nonneg hlogpos.le _)
    have hBand (jq k' : ℕ) :
        (∑ p ∈ S.filter (fun p =>
            2 ^ jq ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ jq ∧
            2 ^ k' ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k'),
          ‖deltaZero f p.1 p.2 a a b‖) ≤ E₀ := by
      let Q : ℝ := (2 ^ jq : ℕ)
      let R : ℝ := (2 ^ k' : ℕ)
      let S' : Finset (ℕ × ℕ) := S.filter fun p =>
        2 ^ jq ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ jq ∧
        2 ^ k' ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k'
      have hQ : 0 < Q := Nat.cast_pos.mpr (pow_pos (by norm_num) _)
      have hR : 0 < R := Nat.cast_pos.mpr (pow_pos (by norm_num) _)
      by_cases hS' : S' = ∅
      · change (∑ p ∈ S', ‖deltaZero f p.1 p.2 a a b‖) ≤ E₀
        simpa only [hS', Finset.sum_empty] using hE₀
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hS'
      obtain ⟨hpS, hqloN, hqhiN, hrloN, hrhiN⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqpos, hrpos, hsf, hpE, hpdiv, hrloT, hrhiT, hrough⟩ :=
        hS p hpS
      have hqlo : Q ≤ (p.1 : ℝ) := by dsimp only [Q]; exact_mod_cast hqloN
      have hqhi : (p.1 : ℝ) ≤ 2 * Q := by dsimp only [Q]; exact_mod_cast hqhiN
      have hrlo : R ≤ (p.2 : ℝ) := by dsimp only [R]; exact_mod_cast hrloN
      have hrhi : (p.2 : ℝ) ≤ 2 * R := by dsimp only [R]; exact_mod_cast hrhiN
      have hqp : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
      have hrp : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
      have hprodlo : R * Q ≤ (p.1 : ℝ) * p.2 := by
        simpa only [mul_comm] using mul_le_mul hqlo hrlo hR.le hqp
      have hprodhi : (p.1 : ℝ) * p.2 ≤ 4 * (R * Q) := by
        have hm := mul_le_mul hqhi hrhi hrp (by positivity : 0 ≤ 2 * Q)
        nlinarith only [hm]
      obtain ⟨hpSource, hpLarge, _⟩ := Finset.mem_filter.mp hpE
      have hlarge : x ^ (1 / 2 - ε) < (p.1 : ℝ) * p.2 := by
        exact_mod_cast Nat.lt_of_floor_lt hpLarge
      have hupper : (p.1 : ℝ) * p.2 ≤ x ^ θ := by
        have hh : ((p.1 * p.2 : ℕ) : ℝ) ≤ (cutoff : ℝ) :=
          Nat.cast_le.mpr (hS₀data _ hpSource).2.1
        have hpcast : (p.1 : ℝ) * p.2 ≤ (cutoff : ℝ) := by
          simpa only [Nat.cast_mul] using hh
        exact hpcast.trans (Nat.floor_le (Real.rpow_nonneg hxpos.le _))
      have hRQlo : x ^ (1 / 2 - ε) ≤ C' * R * Q := by
        have hc := mul_le_mul_of_nonneg_right hC'4 (mul_nonneg hR.le hQ.le)
        nlinarith only [hlarge, hprodhi, hc]
      have hRQhi : R * Q ≤ x ^ (1 / 2 + 2 * sieveOmega + ε) := by
        exact (hprodlo.trans hupper).trans
          (Real.rpow_le_rpow_of_exponent_le hx1
            (by dsimp only [θ]; linarith only [hε]))
      have hRhi : R ≤ x ^ (-4 * ε) * N x i :=
        (hrlo.trans hrhiT).trans hTZ
      have hNfromR : N x i ≤ x ^ (δ + 6 * ε) * R := by
        have hYpos : 0 < (Y : ℝ) := zero_lt_one.trans_le Y.property
        have ht := (div_le_iff₀ hYpos).mp hrloT
        have hNr : N x i ≤ x ^ (δ + 5 * ε) * (p.2 : ℝ) := by
          calc
            N x i = x ^ (5 * ε) * T := by
              dsimp only [T]
              rw [← mul_assoc, ← Real.rpow_add hxpos]
              rw [show 5 * ε + -5 * ε = 0 by ring, Real.rpow_zero, one_mul]
            _ ≤ x ^ (5 * ε) * ((p.2 : ℝ) * (Y : ℝ)) :=
              mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hxpos.le _)
            _ = x ^ (δ + 5 * ε) * (p.2 : ℝ) := by
              rw [hY]
              calc
                x ^ (5 * ε) * ((p.2 : ℝ) * x ^ δ) =
                    (x ^ (5 * ε) * x ^ δ) * (p.2 : ℝ) := by ring
                _ = x ^ (δ + 5 * ε) * (p.2 : ℝ) := by
                  rw [← Real.rpow_add hxpos,
                    show 5 * ε + δ = δ + 5 * ε by ring]
        calc
          N x i ≤ x ^ (δ + 5 * ε) * (p.2 : ℝ) := hNr
          _ ≤ x ^ (δ + 5 * ε) * (2 * R) :=
            mul_le_mul_of_nonneg_left hrhi (Real.rpow_nonneg hxpos.le _)
          _ = (2 * x ^ (δ + 5 * ε)) * R := by ring
          _ ≤ (x ^ ε * x ^ (δ + 5 * ε)) * R :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right htwoPower (Real.rpow_nonneg hxpos.le _)) hR.le
          _ = x ^ (δ + 6 * ε) * R := by
            rw [← Real.rpow_add hxpos]
            congr 1
            ring_nf

      have hRlo : x ^ (-δ - 6 * ε) * N x i ≤ R := by
        calc
          _ ≤ x ^ (-δ - 6 * ε) * (x ^ (δ + 6 * ε) * R) :=
            mul_le_mul_of_nonneg_left hNfromR (Real.rpow_nonneg hxpos.le _)
          _ = R := by
            rw [← mul_assoc, ← Real.rpow_add hxpos,
              show -δ - 6 * ε + (δ + 6 * ε) = 0 by ring, Real.rpow_zero, one_mul]
      have hSource : ∀ t ∈ S',
          0 < t.1 ∧ 0 < t.2 ∧ Squarefree (t.1 * t.2) ∧
          Q ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ 2 * Q ∧
          R ≤ (t.2 : ℝ) ∧ (t.2 : ℝ) ≤ 2 * R ∧

          (∀ u ∈ t.1.primeFactors,
            Real.exp ((Real.log x) ^ (1 / 3 : ℝ)) < (u : ℝ)) := by
        intro t ht
        obtain ⟨htS, htqlo, htqhi, htrlo, htrhi⟩ := Finset.mem_filter.mp ht
        obtain ⟨htq, htr, htsf, _, _, _, _, htrough⟩ := hS t htS
        refine ⟨htq, htr, htsf, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [Q]
          exact_mod_cast htqlo
        · dsimp only [Q]
          exact_mod_cast htqhi
        · dsimp only [R]
          exact_mod_cast htrlo
        · dsimp only [R]
          exact_mod_cast htrhi
        · intro u hu
          exact Nat.lt_of_floor_lt (htrough u hu)
      have hPrimitive : ∀ t ∈ S', Nat.Coprime (a * a * b) (t.1 * t.2) := by
        intro t ht
        exact habG.of_dvd_right (hS t (Finset.mem_filter.mp ht).1).2.2.2.2.1
      simpa only [one_mul, f, S', E₀] using
        hDelta x hxD δ hδ hδmax (M x i) (N x i) R Q γ hMpos hNpos hR hQ
          hMNlo' hMNhi' hNγ hγlt hγsec hγhi hRlo hRhi hRQlo hRQhi
          (α x i) (β x i) hαOpen hβOpen S' hSource a a b hPrimitive
    have hcover := hpair_dyadic_cover S
      (fun p => ‖deltaZero f p.1 p.2 a a b‖) cutoff cutoff
      (fun p hp => ⟨(hSpair p hp).1, (hSpair p hp).2.2.1,
        (hSpair p hp).2.1, (hSpair p hp).2.2.2.1⟩)
      (fun _ _ => norm_nonneg _)
    have hcard : (J.card : ℝ) ≤ Dθ * Real.log x :=
      by simpa only [J, Nat.card_Icc, Nat.sub_zero, Dθ] using
        hdyadic_bin_count x θ cutoff hxexp hθpos.le le_rfl
    calc
      (∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖) ≤
          ∑ j ∈ J, ∑ k' ∈ J,
            ∑ p ∈ S.filter (fun p =>
              2 ^ j ≤ p.1 ∧ p.1 ≤ 2 * 2 ^ j ∧
              2 ^ k' ≤ p.2 ∧ p.2 ≤ 2 * 2 ^ k'),
              ‖deltaZero f p.1 p.2 a a b‖ := hcover
      _ ≤ ∑ _j ∈ J, ∑ _k ∈ J, E₀ :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k' _ => hBand j k'
      _ = (J.card : ℝ) ^ 2 * E₀ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ (Dθ * Real.log x) ^ 2 * E₀ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hE₀
      _ ≤ (Dθ * Real.log x) ^ 2 * ((C * x) * (Real.log x) ^ (-(A + 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hMNhi (Real.rpow_nonneg hlogpos.le _))
          (sq_nonneg _)
      _ = C * Dθ ^ 2 * x / (Real.log x) ^ A := by
        rw [Real.rpow_neg hlogpos.le, Real.rpow_add hlogpos, Real.rpow_two]
        field_simp
  have hDispersionBound : (∑ p ∈ S, ‖dispersionTerm f p.1 p.2 a‖) ≤
      C * Dθ ^ 2 * x / (Real.log x) ^ A := by
    apply (sum_norm_dispersion_le_global_average f hG S ?_ a).trans
      (hprimitive_average_le G hG
        (fun b => ∑ p ∈ S, ‖deltaZero f p.1 p.2 a a b‖)
        (C * Dθ ^ 2 * x / (Real.log x) ^ A) hDeltaBound)
    intro p hp
    exact ⟨(hSpair p hp).2.2.2.2.1,
      (dvd_mul_right p.1 p.2).trans (hS p hp).2.2.2.2.1⟩
  have hGoodBound : (∑ q ∈ E, ‖fullDiscrepancy f q a‖) ≤
      (C * Dθ ^ 2 + KM) * x / (Real.log x) ^ A := by
    rw [hSsum]
    calc
      (∑ p ∈ S, ‖fullDiscrepancy f (p.1 * p.2) a‖) ≤
          ∑ p ∈ S, (‖dispersionTerm f p.1 p.2 a‖ + ‖meanTerm f p.1 p.2 a‖) := by
        apply Finset.sum_le_sum
        intro p _
        rw [fullDiscrepancy_eq_dispersion_add_mean]
        exact norm_add_le _ _
      _ = (∑ p ∈ S, ‖dispersionTerm f p.1 p.2 a‖) +
          ∑ p ∈ S, ‖meanTerm f p.1 p.2 a‖ := Finset.sum_add_distrib
      _ ≤ C * Dθ ^ 2 * x / (Real.log x) ^ A + KM * x / (Real.log x) ^ A :=
        (add_le_add) hDispersionBound hMeanBound
      _ = (C * Dθ ^ 2 + KM) * x / (Real.log x) ^ A := by ring
  have hSplit : (∑ q ∈ S₀, ‖fullDiscrepancy f q a‖) ≤
      (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) +
      (∑ q ∈ S₀.filter (fun q => (Z : ℝ) < (smallPrimePart Brough q : ℝ)),
        ‖fullDiscrepancy f q a‖) +
      ∑ q ∈ E, ‖fullDiscrepancy f q a‖ := by
    dsimp only [E]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q _
    by_cases hsmall : q ≤ cutoffSmall
    · by_cases hbad : (Z : ℝ) < (smallPrimePart Brough q : ℝ)
      · simp only [hsmall, hbad, not_lt_of_ge hsmall, false_and,
          ite_true, ite_false, add_zero]
        exact le_add_of_nonneg_right (norm_nonneg _)
      · simp only [hsmall, hbad, not_lt_of_ge hsmall, false_and,
          ite_true, ite_false, add_zero, le_refl]
    · have hlarge : cutoffSmall < q := lt_of_not_ge hsmall
      by_cases hbad : (Z : ℝ) < (smallPrimePart Brough q : ℝ)
      · simp only [hsmall, hbad, hlarge, not_le_of_gt hbad, and_false,
          ite_true, ite_false, zero_add, add_zero, le_refl]
      · have hgood : (smallPrimePart Brough q : ℝ) ≤ (Z : ℝ) := le_of_not_gt hbad
        simp only [hsmall, hbad, hlarge, hgood, and_self,
          ite_true, ite_false, zero_add, le_refl]
  change (∑ q ∈ S₀, ‖fullDiscrepancy f q a‖) ≤ K * x / (Real.log x) ^ A
  calc
    (∑ q ∈ S₀, ‖fullDiscrepancy f q a‖) ≤
        (∑ q ∈ S₀.filter (fun q => q ≤ cutoffSmall), ‖fullDiscrepancy f q a‖) +
        (∑ q ∈ S₀.filter (fun q => (Z : ℝ) < (smallPrimePart Brough q : ℝ)),
          ‖fullDiscrepancy f q a‖) +
        ∑ q ∈ E, ‖fullDiscrepancy f q a‖ := hSplit
    _ ≤ KBV * x / (Real.log x) ^ A + KE * W ^ 2 * x / (Real.log x) ^ A +
        (C * Dθ ^ 2 + KM) * x / (Real.log x) ^ A :=
      (add_le_add) (add_le_add hsmallBound hExceptionalBound) hGoodBound
    _ = K * x / (Real.log x) ^ A := by dsimp only [K]; ring

end

end PrimeGap186

namespace B212
open PrimeGap186 ArithmeticFunction
noncomputable section

def term (f : ℕ →₀ ℂ) (q a n : ℕ) : ℂ :=
  (if n % q = a % q then f n else 0) -
  (if n.Coprime q then f n else 0) / (q.totient : ℂ)

def mask (f : ℕ →₀ ℂ) (q r a : ℕ) : ℂ :=
  fullDiscrepancy (f.filter fun n => n.Coprime r) q a

theorem mask_eq (f : ℕ →₀ ℂ) (q r a : ℕ) :
    mask f q r a = ∑ n ∈ f.support with n.Coprime r, term f q a n := by
  rw [mask, fullDiscrepancy_eq_finsupp_sum, Finsupp.sum, Finsupp.support_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finsupp.filter_apply, ite_eq_left (Finset.mem_filter.mp hn).2]
  rfl

def component (f : ℕ →₀ ℂ) (q a : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun d => (moebius d : ℂ) * ∑ n ∈ f.support with d ∣ n, term f q a n, by simp⟩

theorem mask_sum (f : ℕ →₀ ℂ) (hf : ∀ n ∈ f.support, 0 < n) (q r a : ℕ) (hr : 0 < r) :
    mask f q r a = ∑ d ∈ r.divisors, component f q a d := by
  rw [mask_eq]
  change _ = ∑ d ∈ r.divisors, (moebius d : ℂ) * ∑ n ∈ f.support with d ∣ n, term f q a n
  simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have he (d : ℕ) : (if d ∣ n then (moebius d : ℂ) * term f q a n else 0) = (if d ∣ n then (moebius d : ℂ) else 0) * term f q a n := by simp [ite_mul]
  simp_rw [he]
  rw [← Finset.sum_mul]
  rw [sum_moebius_divisors_eq_coprimeIndicator (hf n hn) hr]
  simp only [ite_mul, one_mul, zero_mul]

theorem inv_mask (f : ℕ →₀ ℂ) (hf : ∀ n ∈ f.support, 0 < n) (q d a : ℕ) :
    component f q a d = ∑ e ∈ d.divisors, mask f q e a * (moebius (d/e) : ℂ) := by
  let g := component f q a
  have he : g = (g * (zeta : ArithmeticFunction ℂ)) * (moebius : ArithmeticFunction ℂ) := by
    rw [mul_assoc, mul_comm (zeta : ArithmeticFunction ℂ), coe_moebius_mul_coe_zeta, mul_one]
  change g d = _
  rw [he, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun u v => (g * (zeta : ArithmeticFunction ℂ)) u * (moebius : ArithmeticFunction ℂ) v)]
  apply Finset.sum_congr rfl
  intro e he'
  rw [coe_mul_zeta_apply, mask_sum f hf q e a (Nat.pos_of_mem_divisors he')]
  rfl

theorem moebius_bound (n : ℕ) : ‖(moebius n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast (abs_moebius_le_one (n := n))

theorem term_bound (f : ℕ →₀ ℂ) (q a n : ℕ) (hq : 0 < q) :
    ‖term f q a n‖ ≤ 2 * ‖f n‖ := by
  have ht : 1 ≤ ‖(q.totient : ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast (Nat.totient_pos.mpr hq)
  rw [term, two_mul]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · split <;> simp
  · rw [norm_div]
    exact (div_le_self (norm_nonneg _) ht).trans (by split <;> simp)

theorem component_sq (f : ℕ →₀ ℂ) (q a d : ℕ) (hq : 0 < q) (hd : 0 < d)
    (T N K L F : ℝ) (hT : 0 < T) (hN : 0 < N)
    (hs : ∀ n ∈ f.support, 0 < n ∧ (n : ℝ) ≤ T*N)
    (hm : (∑ n ∈ f.support, ‖f n‖ ^ 2) ≤ K*N*L^F) :
    ‖component f q a d‖ ^ 2 ≤ 4 * (T*N / (d:ℝ)) * (K*N*L^F) := by
  let S := f.support.filter (fun n => d ∣ n)
  have hcard : (S.card : ℝ) ≤ T*N / (d:ℝ) := by
    have hsub : S ⊆ (Finset.Ioc 0 ⌊T*N⌋₊).filter (fun n => d ∣ n) := by
      intro n hn
      obtain ⟨hm, hdn⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(hs n hm).1, Nat.le_floor (hs n hm).2⟩, hdn⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.cast_div_le.trans
      (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)))
  have hcs : (∑ n ∈ S, ‖f n‖) ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, ‖f n‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun n => ‖f n‖)
  have hsum : ‖component f q a d‖ ≤ 2 * ∑ n ∈ S, ‖f n‖ := by
    change ‖(moebius d : ℂ) * ∑ n ∈ S, term f q a n‖ ≤ _
    rw [norm_mul, Finset.mul_sum]
    exact (mul_le_of_le_one_left (norm_nonneg _) (moebius_bound _)).trans
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => term_bound f q a n hq))
  have hm' : (∑ n ∈ S, ‖f n‖ ^ 2) ≤ K*N*L^F :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
       (fun _ _ _ => sq_nonneg _)).trans hm
  refine (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans ?_
  rw [mul_pow, show (2:ℝ)^2 = 4 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul hcard hm' (by positivity) (by positivity))) (by norm_num)

theorem big_d (f : ℕ →₀ ℂ) (q a d : ℕ) (hq : 0 < q) (hd : 0 < d)
    (T N K L F A : ℝ) (hT : 0 < T) (hN : 0 < N) (hK : 0 < K) (hL : 1 ≤ L)
    (hs : ∀ n ∈ f.support, 0 < n ∧ (n : ℝ) ≤ T*N)
    (hm : (∑ n ∈ f.support, ‖f n‖ ^ 2) ≤ K*N*L^F)
    (hbig : L ^ (|F| + 2*A) ≤ (d:ℝ)) :
    ‖component f q a d‖ ≤ Real.sqrt (4*T*K) * N / L ^ A := by
  have hl : 0 < L := by linarith
  have hd' : 0 < (d : ℝ) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (component_sq f q a d hq hd T N K L F hT hN hs hm).trans
  have hpow : L ^ F * (L^A)^2 ≤ (d : ℝ) := by
    rw [← Real.rpow_two (L^A), ← Real.rpow_mul hl.le, ← Real.rpow_add hl]
    exact (Real.rpow_le_rpow_of_exponent_le hL (by linarith [le_abs_self F])).trans hbig
  rw [div_pow, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith only [hpow]

theorem small_d (f : ℕ →₀ ℂ) (q a d : ℕ) (hq : 0 < q) (hd : 0 < d)
    (hf : ∀ n ∈ f.support, 0 < n)
    (N K L A J : ℝ) (s : ℕ) (hN : 0 < N) (hK : 0 ≤ K) (hL : 1 ≤ L) (hJ : 0 < J)
    (hsize : (↑(q*d) : ℝ) ≤ L^J)
    (V : ℝ) (hV : 0 < V)
    (hpow : ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ^ (s+1) ≤ V * (n:ℝ) ^ J⁻¹)
    (hsw : ∀ e : ℕ, 0 < e → ‖mask f q e a‖ ≤
      K * ((q*e).divisors.card : ℝ)^s * N / L ^ (A+1)) :
    ‖component f q a d‖ ≤ V * K * N / L ^ A := by
  have hl : 0 < L := by linarith
  have hqd : q*d ≠ 0 := by positivity
  let t := ((q*d).divisors.card : ℝ)
  have htd : (d.divisors.card : ℝ) ≤ t :=
    Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hqd (dvd_mul_left d q)))
  have hv : t ^ (s+1) ≤ V * L := by
    apply (hpow _ hqd).trans
    have hh := Real.rpow_le_rpow (by positivity) hsize (by positivity : 0 ≤ J⁻¹)
    rw [← Real.rpow_mul hl.le, mul_inv_cancel₀ hJ.ne', Real.rpow_one] at hh
    exact mul_le_mul_of_nonneg_left hh hV.le
  have ht : 0 ≤ t := by unfold t; positivity
  rw [inv_mask f hf]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _e ∈ d.divisors, K * t^s * N / L^(A+1) := by
      refine Finset.sum_le_sum fun e he => ?_
      have heq : ((q*e).divisors.card : ℝ) ≤ t := Nat.cast_le.mpr
        (Finset.card_le_card (Nat.divisors_subset_of_dvd hqd
          (mul_dvd_mul_left q (Nat.dvd_of_mem_divisors he))))
      rw [norm_mul]
      apply (mul_le_of_le_one_right (norm_nonneg _) (moebius_bound _)).trans
      apply (hsw e (Nat.pos_of_mem_divisors he)).trans
      gcongr
    _ = (d.divisors.card : ℝ) * (K * t^s * N / L^(A+1)) := by simp
    _ ≤ t * (K * t^s * N / L^(A+1)) := mul_le_mul_of_nonneg_right htd (by positivity)
    _ = t^(s+1) * (K * N / L^(A+1)) := by ring
    _ ≤ (V*L) * (K * N / L^(A+1)) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by rw [Real.rpow_add hl, Real.rpow_one]; field_simp

def variableSW (f : ℕ →₀ ℂ) (N x : ℝ) (S : ℝ → ℝ) (E : ℝ → ℕ) : Prop :=
  ∀ B > (0:ℝ), ∀ q r a : ℕ, 0 < q → 0 < r → a.Coprime q →
    ‖mask f q r a‖ ≤ |S B| * ((q*r).divisors.card : ℝ) ^ E B * N / (Real.log x) ^ B

theorem fixedSW (k : ℕ) (W c T : ℝ) (S : ℝ → ℝ) (E : ℝ → ℕ)
    (hW : 0 ≤ W) (hc : 0 < c) (hT : 0 < T) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (N : ℝ), x ^ (1/8:ℝ) ≤ N → N ≤ x ^ (2:ℝ) →
      ∀ f : ℕ →₀ ℂ, (∀ n ∈ f.support, c*N ≤ (n:ℝ) ∧ (n:ℝ) ≤ T*N) →
      (∀ n ∈ f.support, ‖f n‖ ≤ W * (n.divisors.card : ℝ)^k * (Real.log x)^k) →
      variableSW f N x S E →
      ∀ q r a : ℕ, 0 < q → 0 < r → a.Coprime q →
        ‖mask f q r a‖ ≤ K * ((q*r).divisors.card : ℝ)^1 * N / (Real.log x) ^ A := by
  obtain ⟨B,hB,hlarge⟩ := eventually_large_modulus_finsupp_discrepancy_le
    k W (1/8) c T 2 (by norm_num) hc hT A hA
  obtain ⟨K,F,hK,hmom⟩ := opening_moment k k W T hW hT
  let J := B + (|F| + 2*A)
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨V,hV,hpow⟩ := exists_divisorPower_bound (E (A+1)+1) (inv_pos.mpr hJ)
  let U := 1 + V * |S (A+1)| + Real.sqrt (4*T*K)
  have hU : 1 ≤ U := by
    unfold U
    linarith only [mul_nonneg hV.le (abs_nonneg (S (A+1))), Real.sqrt_nonneg (4*T*K)]
  have hU0 := zero_lt_one.trans_le hU
  refine ⟨U,hU0,?_⟩
  filter_upwards [hlarge, hmom, Filter.eventually_ge_atTop (Real.exp 1)]
    with x hbig hm hx
  have hx0 := (Real.exp_pos 1).trans_le hx
  have hl : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hl0 := zero_lt_one.trans_le hl
  intro N hlo hhi f hs hw hsw q r a hq hr ha
  have hN := (Real.rpow_pos_of_pos hx0 _).trans_le hlo
  have hqr : q*r ≠ 0 := by positivity
  rw [pow_one]
  by_cases hqbig : (Real.log x)^B < (q:ℝ)
  · have hh := hbig N hlo hhi q hq hqbig a ha r hr f hs
      (fun n hn => by simpa only [Real.rpow_natCast] using hw n hn)
    have hm' : mask f q r a =
        (∑ n ∈ f.support with Nat.ModEq q n a ∧ Nat.Coprime n r, f n) -
        (q.totient : ℂ)⁻¹ * ∑ n ∈ f.support with Nat.Coprime n q ∧ Nat.Coprime n r, f n := by
      rw [mask_eq]
      unfold term
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_eq_inv_mul]
      congr 1
      · rw [Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        unfold Nat.ModEq; split_ifs <;> first | rfl | tauto
      · congr 1
        rw [Finset.sum_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n _
        split_ifs <;> first | rfl | tauto
    rw [hm']
    rw [Real.rpow_neg hl0.le] at hh
    apply hh.trans
    rw [← div_eq_mul_inv]
    have hqle : (q.divisors.card:ℝ) ≤ ((q*r).divisors.card:ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hqr (dvd_mul_right q r)))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hqle.trans (le_mul_of_one_le_left (by positivity) hU)) hN.le) (by positivity)
  have hf (n : ℕ) (hn : n ∈ f.support) : 0 < n :=
    Nat.cast_pos.mp ((mul_pos hc hN).trans_le (hs n hn).1)
  have hhi' : N ≤ x ^ (2:ℕ) := by simpa using hhi
  have hm' := hm N hN hhi' f (fun n hn => ⟨hf n hn, (hs n hn).2,
    by simpa only [Real.rpow_natCast] using hw n hn⟩)
  rw [mask_sum f hf q r a hr]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ r.divisors, U * N / (Real.log x)^A := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd0 := Nat.pos_of_mem_divisors hd
      by_cases hdb : (Real.log x) ^ (|F| + 2*A) ≤ (d:ℝ)
      · apply (big_d f q a d hq hd0 T N K _ F A hT hN hK hl
          (fun n hn => ⟨hf n hn, (hs n hn).2⟩) hm' hdb).trans
        have ht : Real.sqrt (4*T*K) ≤ U := le_add_of_nonneg_left (by positivity)
        gcongr
      · have hsize : (↑(q*d) : ℝ) ≤ (Real.log x)^J := by
          dsimp only [J]
          rw [Nat.cast_mul, Real.rpow_add hl0 B (|F|+2*A)]
          exact mul_le_mul (le_of_not_gt hqbig) (le_of_not_ge hdb) (by positivity) (by positivity)
        apply (small_d f q a d hq hd0 hf N |S (A+1)| _ A J (E (A+1))
          hN (abs_nonneg _) hl hJ hsize V hV hpow
          (fun e he => hsw _ (by positivity : 0 < A+1) q e a hq he ha)).trans
        have ht : V * |S (A+1)| ≤ U := (le_add_of_nonneg_left zero_le_one).trans
          (le_add_of_nonneg_right (by positivity))
        gcongr
    _ = U * (r.divisors.card : ℝ) * N / (Real.log x)^A := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
      have hh : (r.divisors.card:ℝ) ≤ ((q*r).divisors.card:ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Nat.divisors_subset_of_dvd hqr (dvd_mul_left r q)))
      gcongr

end
end B212

open PrimeGap186
namespace B212
noncomputable section
structure Box where
  M : ℝ
  N : ℝ
  u : ℕ →₀ ℂ
  v : ℕ →₀ ℂ

structure Good (c C W : ℝ) (k : ℕ) (S : ℝ → ℝ) (E : ℝ → ℕ) (x : ℝ) (z : Box) : Prop where
  scales : x / C ≤ z.M * z.N ∧ z.M * z.N ≤ C * x ∧
    x ^ (1/2-1/8:ℝ) ≤ z.N ∧ z.N ≤ x ^ (1/2:ℝ)
  supp : (∀ n ∈ z.u.support, c*z.M ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*z.M) ∧
         (∀ n ∈ z.v.support, c*z.N ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*z.N)
  coeff : ∀ n : ℕ,
    ‖z.u n‖ ≤ W * (n.divisors.card:ℝ)^k * (Real.log x)^k ∧
    ‖z.v n‖ ≤ W * (n.divisors.card:ℝ)^k * (Real.log x)^k
  sw : variableSW z.v z.N x S E

theorem fallback (c C W : ℝ) (k : ℕ) (S : ℝ → ℝ) (E : ℝ → ℕ) (x : ℝ)
    (hC : 1 ≤ C) (hW : 0 ≤ W) (hx : Real.exp 1 ≤ x) :
    Good c C W k S E x ⟨x^(1/2:ℝ), x^(1/2:ℝ), 0, 0⟩ := by
  have hx1 := Real.exp_one_gt_two.le.trans hx
  have hx1' : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_nonneg hx1'
  constructor
  · dsimp
    rw [← Real.rpow_add hx0, show (1/2 + 1/2 : ℝ) = 1 by norm_num, Real.rpow_one]
    exact ⟨div_le_self hx0.le hC, le_mul_of_one_le_left hx0.le hC,
      Real.rpow_le_rpow_of_exponent_le hx1' (by norm_num), le_rfl⟩
  · simp
  · intro n
    simp only [Finsupp.coe_zero, Pi.zero_apply, norm_zero]
    constructor <;> positivity
  · intro B hB q r a hq hr ha
    simp only [mask_eq, Finsupp.support_zero, Finset.filter_empty, Finset.sum_empty, norm_zero]
    positivity

open scoped Classical in
theorem uniform_large (ω ε c C W : ℝ) (k : ℕ) (S : ℝ → ℝ) (E : ℝ → ℕ)
    (hω : 0 < ω) (hε : 0 < ε) (hm : 24 * ω + 1000 * ε ≤ 1 / 2)
    (hc : 0 < c) (hC : 1 ≤ C) (hW : 0 ≤ W) (A : ℝ) (hA : 0 < A) :
    ∃ K X : ℝ, 0 < K ∧ Real.exp 1 ≤ X ∧
    ∀ x : ℝ, X ≤ x → ∀ z, Good c C W k S E x z → ∀ δ : ℝ, 0 < δ →
    24 * ω + 7 * δ - 5 * (Real.log z.N / Real.log x) + 1000 * ε ≤ -2 →
    8 * ω + 3 * δ - (Real.log z.N / Real.log x) + 1000 * ε ≤ 0 →
    ∀ I : Finset ℕ, (∀ p ∈ I, Nat.Prime p) → ∀ a : ℕ, Nat.Coprime a (∏ p ∈ I, p) →
    (∑ q ∈ (Finset.Icc 1 ⌊x ^ (1 / 2 + 2 * ω)⌋₊).filter (fun q =>
      q ∣ (∏ p ∈ I, p) ∧ b212_window (x ^ (-5 * ε) * z.N) (max 1 (x ^ δ)) q),
      ‖fullDiscrepancy (finiteConvolution z.u z.v) q a‖) ≤ K*x/(Real.log x)^A := by
  classical
  let Z (x : ℝ) (z : Box) : Box :=
    if Good c C W k S E x z then z else ⟨x^(1/2:ℝ), x^(1/2:ℝ), 0, 0⟩
  have hg (x : ℝ) (hx : Real.exp 1 ≤ x) (z : Box) : Good c C W k S E x (Z x z) := by
    unfold Z
    split
    · assumption
    · exact fallback c C W k S E x hC hW hx
  have hsw : ∀ B : ℝ, 0 < B →
      ∃ V Y : ℝ, 0 < V ∧ Real.exp 1 ≤ Y ∧
      ∀ x : ℝ, Y ≤ x → ∀ z : Box, ∀ q r a : ℕ, 0 < q → 0 < r → a.Coprime q →
      ‖mask (Z x z).v q r a‖ ≤ V * ((q*r).divisors.card : ℝ)^1 * (Z x z).N / (Real.log x)^B := by
    intro B hB
    obtain ⟨V,hV,h⟩ := fixedSW k W c C S E hW hc (zero_lt_one.trans_le hC) B hB
    obtain ⟨Y,hY⟩ := h.exists_forall_of_atTop
    refine ⟨V,max (Real.exp 1) Y,hV,le_max_left _ _,?_⟩
    intro x hx z
    have hx1 := (le_max_left _ _).trans hx
    have hx2 : 1 ≤ x := by linarith [Real.exp_one_gt_two]
    have hz := hg x hx1 z
    exact hY x ((le_max_right _ _).trans hx) _
      ((Real.rpow_le_rpow_of_exponent_le hx2 (by norm_num : (1/8:ℝ) ≤ 1/2-1/8)).trans hz.scales.2.2.1)
      (hz.scales.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le hx2 (by norm_num)))
      _ hz.supp.2 (fun n _ => (hz.coeff n).2) hz.sw
  obtain ⟨K,X,hK,hX,h⟩ := b212_global ω ε hω hε hm
    (fun x z => (Z x z).M) (fun x z => (Z x z).N)
    (fun x z => (Z x z).u) (fun x z => (Z x z).v) c C W (Real.exp 1) k 1
    hc hC hW le_rfl (fun x hx z => (hg x hx z).scales) (fun x hx z => (hg x hx z).supp)
    (fun x hx z => (hg x hx z).coeff) hsw A hA
  refine ⟨K,X,hK,hX,?_⟩
  intro x hx z hz
  have hh := h x hx z
  rw [show Z x z = z by exact ite_eq_left hz] at hh
  exact hh

theorem uniform (ω ε c C W : ℝ) (k : ℕ) (S : ℝ → ℝ) (E : ℝ → ℕ)
    (hω : 0 < ω) (hε : 0 < ε) (hm : 24 * ω + 1000 * ε ≤ 1 / 2)
    (hc : 0 < c) (hC : 1 ≤ C) (hW : 0 ≤ W) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, ∀ x ≥ (3:ℝ), ∀ z, Good c C W k S E x z → ∀ δ : ℝ, 0 < δ →
    24 * ω + 7 * δ - 5 * (Real.log z.N / Real.log x) + 1000 * ε ≤ -2 →
    8 * ω + 3 * δ - (Real.log z.N / Real.log x) + 1000 * ε ≤ 0 →
    ∀ D : Finset ℕ, (∀ q ∈ D, q ∈ Finset.Icc 1 ⌊x^(1/2+2*ω)⌋₊ ∧
      b212_window (x ^ (-5*ε)*z.N) (max 1 (x^δ)) q) →
    ∀ a : ℕ, (∀ p : ℕ, p.Prime → (p:ℝ) ≤ x → a.Coprime p) →
      (∑ q ∈ D with Squarefree q, ‖fullDiscrepancy (finiteConvolution z.u z.v) q a‖) ≤
        K * x / (Real.log x)^A := by
  classical
  obtain ⟨K,X,hK,hX,h⟩ := uniform_large ω ε c C W k S E hω hε hm hc hC hW A hA
  have hθ : 1/2+2*ω < 1 := by linarith
  obtain ⟨P,J,hJ,hj⟩ := weighted_fullDiscrepancy_positiveSupport_log_growth
    (1/2+2*ω) (by positivity) hθ (2*k+1) 0 (↑(2*k:ℕ)) (C^3) (one_le_pow₀ hC)
  let L := J * W^2 * (Real.log X)^P * (Real.log X)^A
  refine ⟨max K L, ?_⟩
  intro x hx z hz δ hd h₁ h₂ D hD a ha
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxE : Real.exp 1 ≤ x := Real.exp_one_lt_three.le.trans hx
  have hlog := Real.log_nonneg hx1
  let I := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  have hI (p : ℕ) (hp : p ∈ I) := (Finset.mem_filter.mp hp).2
  have haI : a.Coprime (∏ p ∈ I, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact ha p (hI p hp) ((Nat.le_floor_iff hx0.le).mp
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
  have hdvd (q : ℕ) (hq : q ∈ D.filter Squarefree) : q ∣ (∏ p ∈ I, p) := by
    obtain ⟨hq1,hqs⟩ := Finset.mem_filter.mp hq
    have hq2 := (Finset.mem_Icc.mp (hD q hq1).1).2
    have hq3 : (q:ℝ) ≤ x := ((Nat.le_floor_iff (by positivity)).mp hq2).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 hθ.le)
    have hs : q.primeFactors ⊆ I := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.pos, Nat.le_floor
        ((Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hqs.ne_zero)
          (Nat.dvd_of_mem_primeFactors hp))).trans hq3)⟩, hpp⟩
    exact (Nat.prod_primeFactors_of_squarefree hqs) ▸
      (Finset.prod_dvd_prod_of_subset q.primeFactors I (fun p => p) hs)
  by_cases hxX : X ≤ x
  · refine le_trans ?_ (le_trans (h x hxX z hz δ hd h₁ h₂ I hI a haI) ?_)
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        have ht := hD q (Finset.mem_filter.mp hq).1
        exact Finset.mem_filter.mpr ⟨ht.1,hdvd q hq,ht.2⟩
      · exact fun _ _ _ => norm_nonneg _
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le) (by positivity)
  · have hN := (Real.rpow_pos_of_pos hx0 _).trans_le hz.scales.2.2.1
    have hM := pos_of_mul_pos_left ((div_pos hx0 (zero_lt_one.trans_le hC)).trans_le hz.scales.1) hN.le
    obtain ⟨hs,hb⟩ := finiteConvolution_support_and_divisor_bound z.u z.v x z.M z.N c C W k
      hx1 hM hN hc hC hW hz.scales.2.1 hz.supp.1 hz.supp.2
      (fun n _ => (hz.coeff n).1) (fun n _ => (hz.coeff n).2)
    have ht := hj x hxE (W^2) (sq_nonneg W) (D.filter Squarefree)
      (fun q hq => (hD q (Finset.mem_filter.mp hq).1).1)
      (fun _ => a) (fun q hq => haI.of_dvd_right (hdvd q hq)) _ hs
      (fun n _ => by simpa only [Real.rpow_natCast] using hb n)
    simp only [pow_zero,one_mul] at ht
    apply ht.trans
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (Real.log_pos (by linarith : 1 < x)) A)).mpr
    have hxl := Real.log_le_log hx0 (le_of_not_ge hxX)
    have hlogX := hlog.trans hxl
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right K L) hx0.le)
    unfold L
    rw [show J * W^2 * x * Real.log x ^ P * Real.log x ^ A =
      J * W^2 * Real.log x ^ P * Real.log x ^ A * x by ring]
    gcongr
end
end B212

-- The coefficient and finite sum conversions adapt the existing BGP212 helpers.
-- SPDX-License-Identifier: Apache-2.0
namespace B212
open PrimeGap186

def AsympEq' (lo hi x y : ℝ) : Prop := lo * y ≤ x ∧ x ≤ hi * y

def IsCoeff' (C : ℝ) (k l : ℕ) (α : ℕ → ℂ) : Prop :=
  ∀ n ≥ (1 : ℕ), ‖α n‖ ≤ C * (n.divisors.card : ℝ) ^ k * (1 + Real.log n) ^ l

def LocScale' (c₀ c₁ : ℝ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
  ∀ n ≥ (1 : ℕ), α n ≠ 0 → c₀ * N ≤ (n : ℝ) ∧ (n : ℝ) ≤ c₁ * N

def DConv' (α β : ℕ → ℂ) : ℕ → ℂ :=
  fun n ↦ ∑ d ∈ n.divisors, α d * β (n / d)

noncomputable def SumErr' (f : ℕ → ℂ) (d a : ℕ) : ℂ :=
  (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD d]}, f n) -
    (1 / (Nat.totient d : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n d}, f n

def HasSW' (S : ℝ → ℝ) (E : ℝ → ℕ) (α : ℕ → ℂ) (N : ℝ) : Prop :=
  ∀ B > (0 : ℝ), ∀ q ≥ (1 : ℕ), ∀ r ≥ (1 : ℕ), ∀ a : ℕ, Nat.Coprime a q →
      ‖(∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, α n) -
        (1 / (Nat.totient q : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q * r)}, α n‖ ≤
      S B * ((q * r).divisors.card : ℝ) ^ E B * N / (1 + Real.log N) ^ B
lemma finsum_mem_finsupp (f : ℕ →₀ ℂ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ᶠ n ∈ {n : ℕ | P n}, f n) = ∑ n ∈ f.support, if P n then f n else 0 := by
  rw [finsum_mem_def]
  have hsub : Function.support (Set.indicator {n : ℕ | P n} (fun n => f n)) ⊆ (f.support : Set ℕ) := by
    intro n hn
    rw [Function.mem_support] at hn
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    apply hn
    simp [Set.indicator_apply, h0]
  rw [finsum_eq_sum_of_support_subset _ hsub]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [Set.indicator_apply]

lemma sumErr_eq_fullDiscrepancy (f : ℕ →₀ ℂ) (d a : ℕ) :
    SumErr' (fun n => f n) d a = PrimeGap186.fullDiscrepancy f d a := by
  classical
  unfold SumErr' PrimeGap186.fullDiscrepancy PrimeGap186.progressionMass PrimeGap186.reducedMass
  rw [finsum_mem_finsupp f (fun n => n ≡ a [MOD d]),
      finsum_mem_finsupp f (fun n => Nat.Coprime n d),
      one_div_mul_eq_div]
  rfl

lemma sw_lhs_eq_fullDiscrepancy (f : ℕ →₀ ℂ) (q r a : ℕ) :
    (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, f n) -
      (1 / (Nat.totient q : ℂ)) * ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q * r)}, f n =
    PrimeGap186.fullDiscrepancy (f.filter (fun n => Nat.Coprime n r)) q a := by
  classical
  rw [finsum_mem_finsupp f (fun n => n ≡ a [MOD q] ∧ Nat.Coprime n r),
      finsum_mem_finsupp f (fun n => Nat.Coprime n (q * r)),
      one_div_mul_eq_div]
  unfold PrimeGap186.fullDiscrepancy PrimeGap186.progressionMass PrimeGap186.reducedMass
  rw [Finsupp.support_filter]
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finsupp.filter_apply]
    unfold Nat.ModEq
    split_ifs <;> first | rfl | tauto
  · congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finsupp.filter_apply]
    simp only [Nat.coprime_mul_iff_right]
    split_ifs <;> first | rfl | tauto

lemma coeff_mul_eq_dconv (u v : MonoidAlgebra ℂ ℕ)
    (hu0 : u.coeff 0 = 0) (hv0 : v.coeff 0 = 0) (n : ℕ) :
    (u * v).coeff n = DConv' (fun k => u.coeff k) (fun k => v.coeff k) n := by
  unfold DConv'
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.divisors_zero, Finset.sum_empty]
    by_contra hne
    have hmem : (0 : ℕ) ∈ (u * v).coeff.support := Finsupp.mem_support_iff.mpr hne
    have hsub := MonoidAlgebra.support_coeff_mul_subset u v hmem
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_mul.mp hsub
    rcases mul_eq_zero.mp hab with rfl | rfl
    · exact Finsupp.mem_support_iff.mp ha hu0
    · exact Finsupp.mem_support_iff.mp hb hv0
  · rw [MonoidAlgebra.coeff_mul_antidiag u v n n.divisorsAntidiagonal
      (by simp [Nat.mem_divisorsAntidiagonal, hn])]
    exact Nat.sum_divisorsAntidiagonal (fun d k => u.coeff d * v.coeff k)

noncomputable def clip (f : ℕ → ℂ) (T : ℝ) : ℕ →₀ ℂ :=
  Finsupp.indicator (Finset.Icc 1 ⌊T⌋₊) (fun n _ => f n)

theorem clip_eq {c C M : ℝ} {f : ℕ → ℂ} (hl : LocScale' c C f M)
    (n : ℕ) (hn : 0 < n) : clip f (C*M) n = f n := by
  rw [clip, Finsupp.indicator_apply]
  split
  · rfl
  · rename_i h
    exact (not_ne_iff.mp (fun hne => h (Finset.mem_Icc.mpr
      ⟨hn, Nat.le_floor (hl n hn hne).2⟩))).symm

theorem clip_zero (f : ℕ → ℂ) (T : ℝ) : clip f T 0 = 0 := by
  simp [clip, Finsupp.indicator_apply]

theorem clip_support {c C M L : ℝ} {f : ℕ → ℂ} (hl : LocScale' c C f M)
    (hC : C ≤ L) (hm : 0 < M) (n : ℕ) (hn : n ∈ (clip f (C*M)).support) :
    c*M ≤ (n:ℝ) ∧ (n:ℝ) ≤ L*M := by
  have hne := Finsupp.mem_support_iff.mp hn
  have hpos : 0 < n := Nat.pos_of_ne_zero (by intro h; subst n; exact hne (clip_zero ..))
  rw [clip_eq hl n hpos] at hne
  have h := hl n hpos hne
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right hC hm.le)⟩

theorem conv_eq {c C M N : ℝ} {f g : ℕ → ℂ} (hf : LocScale' c C f M)
    (hg : LocScale' c C g N) :
    DConv' f g = ⇑(finiteConvolution (clip f (C*M)) (clip g (C*N))) := by
  funext n
  have he : finiteConvolution (clip f (C*M)) (clip g (C*N)) n =
      DConv' (clip f (C*M)) (clip g (C*N)) n :=
    coeff_mul_eq_dconv (MonoidAlgebra.ofCoeff (clip f (C*M)))
      (MonoidAlgebra.ofCoeff (clip g (C*N))) (clip_zero ..) (clip_zero ..) _
  rw [he]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 := Nat.pos_of_mem_divisors hd
  have hnd : 0 < n / d := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)) hd0
  rw [clip_eq hf _ hd0,clip_eq hg _ hnd]

theorem sw_clip {c C N x : ℝ} {g : ℕ → ℂ} {S : ℝ → ℝ} {E : ℝ → ℕ}
    (hg : LocScale' c C g N) (hs : HasSW' S E g N)
    (hx : 1 < x) (hN : x^(1/8:ℝ) ≤ N) :
    variableSW (clip g (C*N)) N x (fun B => |S B| * 8^B) E := by
  intro B hB q r a hq hr ha
  have hx0 := zero_lt_one.trans hx
  have hn := (Real.rpow_pos_of_pos hx0 _).trans_le hN
  have hl := Real.log_pos hx
  have hNlog := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hN
  rw [Real.log_rpow hx0] at hNlog
  by_cases hq1 : q = 1
  · subst q
    have hz : mask (clip g (C*N)) 1 r a = 0 := by
      rw [mask_eq]
      simp [term, Nat.mod_one]
    rw [hz,norm_zero]; positivity
  have h1 : (∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, g n) =
      ∑ᶠ n ∈ {n : ℕ | n ≡ a [MOD q] ∧ Nat.Coprime n r}, clip g (C*N) n := by
    apply finsum_mem_congr rfl
    intro n hn'
    apply (clip_eq hg n _).symm
    apply Nat.pos_of_ne_zero
    intro hz
    subst n
    have hqa := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.symm hn'.1)
    have hd := Nat.dvd_gcd hqa (dvd_refl q)
    rw [ha.gcd_eq_one] at hd
    exact hq1 (Nat.dvd_one.mp hd)
  have h2 : (∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q*r)}, g n) =
      ∑ᶠ n ∈ {n : ℕ | Nat.Coprime n (q*r)}, clip g (C*N) n := by
    apply finsum_mem_congr rfl
    intro n hn'
    apply (clip_eq hg n _).symm
    apply Nat.pos_of_ne_zero
    intro hz
    subst n
    exact hq1 ((Nat.coprime_zero_left q).mp ((Nat.coprime_mul_iff_right.mp hn').1))
  have h := hs B hB q hq r hr a ha
  rw [h1,h2,sw_lhs_eq_fullDiscrepancy] at h
  apply h.trans
  have hlog8 : 0 < Real.log x / 8 := by positivity
  have hlow : Real.log x / 8 ≤ 1 + Real.log N := by linarith
  have hnum := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self (S B))
      (pow_nonneg (Nat.cast_nonneg ((q*r).divisors.card) : (0:ℝ) ≤ _) (E B))) hn.le
  refine (div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hlog8 B)
    (Real.rpow_le_rpow hlog8.le hlow hB.le)).trans ?_
  dsimp only
  rw [abs_of_nonneg (by positivity : 0 ≤ |S B| * (8:ℝ)^B), Real.div_rpow hl.le (by norm_num : (0:ℝ) ≤ 8)]
  exact le_of_eq (by field_simp)

theorem coeff_clip {c C M x L W : ℝ} {f : ℕ → ℂ} {k l : ℕ}
    (hl : LocScale' c C f M) (hf : IsCoeff' W k l f)
    (hx : 3 ≤ x) (hL : 1 ≤ L) (hC : C ≤ L) (hm : 0 < M) (hMx : M ≤ L*x) (n : ℕ) :
    ‖clip f (C*M) n‖ ≤ (|W| * (2+2*Real.log L)^l) *
      (n.divisors.card:ℝ)^(k+l) * (Real.log x)^(k+l) := by
  have hx0 : 0 < x := by linarith
  have hL0 := zero_lt_one.trans_le hL
  have hlog := Real.log_nonneg hL
  have hlogx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr (Real.exp_one_lt_three.le.trans hx)
  have hlogx0 := zero_lt_one.trans_le hlogx
  by_cases hz : clip f (C*M) n = 0
  · rw [hz,norm_zero]; positivity
  have hn := Nat.pos_of_ne_zero (show n ≠ 0 by intro h; subst n; exact hz (clip_zero ..))
  have hne := Finsupp.mem_support_iff.mpr hz
  have hnL : (n:ℝ) ≤ L*(L*x) := (clip_support hl hC hm n hne).2.trans
    (mul_le_mul_of_nonneg_left hMx hL0.le)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht : 1 ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩)
  have hlogs : 1 + Real.log n ≤ (2 + 2*Real.log L)*Real.log x := by
    have h := Real.log_le_log (zero_lt_one.trans_le hn1) hnL
    rw [Real.log_mul hL0.ne' (mul_pos hL0 hx0).ne',Real.log_mul hL0.ne' hx0.ne'] at h
    nlinarith only [h,hlogx,mul_le_mul_of_nonneg_left hlogx hlog]
  rw [clip_eq hl n hn]
  apply (hf n hn).trans
  have hln := Real.log_nonneg hn1
  calc
    _ ≤ |W| * (n.divisors.card:ℝ)^(k+l) * ((2 + 2*Real.log L)*Real.log x)^l := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hlogs _) (by positivity) (by positivity)
      exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ ht (by omega)) (by positivity) (by positivity)
    _ = |W| * (2 + 2*Real.log L)^l * (n.divisors.card:ℝ)^(k+l) * (Real.log x)^l := by
      rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlogx (by omega)) (by positivity)

end B212
