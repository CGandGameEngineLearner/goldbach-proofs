import Lib.General.NumberTheory.DiscrAdjoinRootOfUnity
import New.Reduction.Data.LevelPrimeWindowSize
import New.Reduction.Data.SimultaneousLevelPrimePair
import New.Reduction.Data.RayCyclotomicDegree

/-!
# A simultaneous pair from one-prime window counts on the fixed radical ray

The lower bound for the total retained tent sum and the progression counts in (T3)
have their original, unnormalised weights. The selection uses no pair-count input.
-/

noncomputable section
open Finset Real Filter NumberField
open scoped Classical

namespace New

/-- Raw intersection used for one splitting-field count. Each test in `t`
requires one extra prime factor of the residual predecessor. -/
def levelIntersection (A t : Finset ℕ) (D : ℕ → Finset ℕ) :=
  A.filter fun p ↦ t ⊆ D p

/-- The candidates with precisely the forced depths at the bad primes. -/
def levelSift (A bad : Finset ℕ) (D : ℕ → Finset ℕ) :=
  A.filter fun p ↦ Disjoint bad (D p)

/-- Inclusion–exclusion with its error, for the actual weighted candidates.
The absolute errors of the individual intersection counts need only be bounded
by the same number E, including for the empty intersection. -/
theorem levelSift_count_error (A bad : Finset ℕ) (w : ℕ → ℝ) (D : ℕ → Finset ℕ)
    (r : ℕ → ℝ) (M E : ℝ)
    (h : ∀ t ⊆ bad, |(∑ p ∈ levelIntersection A t D, w p) - M * ∏ l ∈ t, r l| ≤ E) :
    |(∑ p ∈ levelSift A bad D, w p) - M * ∏ l ∈ bad, (1 - r l)| ≤ 2^bad.card * E := by
  classical
  induction bad using Finset.induction_on generalizing A M with
  | empty => simpa [levelSift, levelIntersection] using h ∅ (by simp)
  | @insert i b hi ih =>
    let Aᵢ := A.filter fun p ↦ i ∈ D p
    have hs : ∀ t ⊆ b, levelIntersection Aᵢ t D = levelIntersection A (insert i t) D := by
      intro t _
      ext p
      simp [Aᵢ, levelIntersection, and_assoc, insert_subset_iff]
    have all := ih A M (fun t ht ↦ h t (ht.trans (subset_insert i b)))
    have exc := ih Aᵢ (M * r i) (by
      intro t ht
      rw [hs t ht, mul_assoc, ← prod_insert (fun hit ↦ hi (ht hit))]
      exact h (insert i t) (insert_subset_insert i ht))
    have ht : levelSift A (insert i b) D = (levelSift A b D).filter (fun p ↦ i ∉ D p) := by
      ext p
      simp [levelSift, disjoint_insert_left, and_comm, and_left_comm, and_assoc]
    have he : levelSift Aᵢ b D = (levelSift A b D).filter (fun p ↦ i ∈ D p) := by
      ext p
      simp [Aᵢ, levelSift, and_comm, and_assoc]
    have total := sum_filter_add_sum_filter_not (levelSift A b D) (fun p ↦ i ∈ D p) w
    rw [← ht, ← he] at total
    rw [prod_insert hi, card_insert_of_notMem hi, pow_succ]
    have eqn : (∑ p ∈ levelSift A (insert i b) D, w p) -
        M * ((1 - r i) * ∏ l ∈ b, (1 - r l)) =
        ((∑ p ∈ levelSift A b D, w p) - M * ∏ l ∈ b, (1 - r l)) -
        ((∑ p ∈ levelSift Aᵢ b D, w p) - M * r i * ∏ l ∈ b, (1 - r l)) := by
      linear_combination total
    rw [eqn]
    exact (abs_sub _ _).trans (by linarith only [all, exc])

/-- T3 from the individual split-prime estimates. The bad-prime local
frequencies are the reciprocals of the first unforced cyclotomic degrees.
Every additional test uses only one prime outside the bad support. -/
theorem levelSift_T3 (A bad S : Finset ℕ) (w : ℕ → ℝ) (D : ℕ → Finset ℕ)
    (r : ℕ → ℝ) {V v n₀ μ : ℝ} (hv : 1 ≤ v) (hV : 2^20 * v^2 ≤ V)
    (hs : (bad.card : ℝ) ≤ v) (hn : 0 < n₀) (hμ : exp V / (8*n₀) ≤ μ)
    (hr : ∀ l ∈ bad, r l ≤ 1/2) (hS : ∀ l ∈ S, 2 ≤ l ∧ (l : ℝ) ≤ exp (V/1024))
    (hcount : ∀ t ⊆ bad,
      |(∑ p ∈ levelIntersection A t D, w p) - μ * ∏ l ∈ t, r l| ≤ μ * exp (-V/72))
    (hmore : ∀ l ∈ S, ∀ t ⊆ bad,
      |(∑ p ∈ levelIntersection A (insert l t) D, w p) -
        μ / ((l : ℝ)-1) * ∏ i ∈ t, r i| ≤ μ * exp (-V/72)) :
    let B := levelSift A bad D
    exp V / (16 * 2^bad.card * n₀) ≤ ∑ p ∈ B, w p ∧
      ∀ l ∈ S, levelTestMass B w D l ≤ (9 / (8*((l : ℝ)-1))) * ∑ p ∈ B, w p := by
  classical
  let B := levelSift A bad D
  let δ := ∏ l ∈ bad, (1-r l)
  let R := exp (V/1024)
  let E := (2:ℝ)^bad.card * (μ * exp (-V/72))
  have hVp : (2:ℝ)^20 ≤ V := by nlinarith [sq_nonneg (v-1)]
  have hR : 1 ≤ R := one_le_exp (by linarith)
  have hμp : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have hδ : (1/2:ℝ)^bad.card ≤ δ := by
    simpa [δ] using (prod_le_prod₀ (s := bad) (f := fun _ ↦ (1/2:ℝ))
      (g := fun i ↦ 1-r i) (fun _ _ ↦ by norm_num) (fun i hi ↦ by linarith [hr i hi]))
  have hsδ : 1 ≤ (2:ℝ)^bad.card * δ := by
    have h := mul_le_mul_of_nonneg_left hδ (show (0:ℝ) ≤ 2^bad.card by positivity)
    rwa [← mul_pow, show (2:ℝ)*(1/2) = 1 by norm_num, one_pow] at h
  have hδp : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h64 : exp (-V/80) ≤ 1/64 := by
    rw [show -V/80 = -(V/80) by ring, exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp (V/80), hVp])
  have agg := (levelWindow_aggregate_error hv hs hV).trans h64
  have hE : 64 * R * E ≤ μ * δ := by
    apply le_of_mul_le_mul_left (a := (2:ℝ)^bad.card) _ (by positivity)
    have heq : (4:ℝ)^bad.card = 2^bad.card * 2^bad.card := by rw [← mul_pow]; norm_num
    rw [heq] at agg
    calc
      _ = (2^bad.card * 2^bad.card * R * exp (-V/72)) * (64*μ) := by dsimp [E]; ring
      _ ≤ (1/64) * (64*μ) := mul_le_mul_of_nonneg_right agg (by positivity)
      _ ≤ (2:ℝ)^bad.card * (μ * δ) := by nlinarith only [mul_le_mul_of_nonneg_left hsδ hμp.le]
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hE' : 64 * E ≤ μ * δ := (by nlinarith only [hE, mul_le_mul_of_nonneg_right hR hE0] : _)
  have base := levelSift_count_error A bad w D r μ (μ*exp (-V/72)) hcount
  change |(∑ p ∈ B, w p) - μ*δ| ≤ E at base
  have lo : 63 * (μ * δ) ≤ 64 * ∑ p ∈ B, w p := by
    linarith only [(abs_le.mp base).1, hE']
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    have hx := (div_le_iff₀ (by positivity)).mp hμ
    have h1 := mul_le_mul_of_nonneg_left hsδ hμp.le
    have h2 : μ ≤ (2:ℝ)^bad.card * (2 * ∑ p ∈ B, w p) := calc
      _ ≤ (2:ℝ)^bad.card * (μ * δ) := by nlinarith only [h1]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [lo, mul_pos hμp hδp]) (by positivity)
    nlinarith only [hx, mul_le_mul_of_nonneg_right h2 hn.le]
  · intro l hl
    obtain ⟨hlt, hlR⟩ := hS l hl
    have hl' : (2:ℝ) ≤ l := by exact_mod_cast hlt
    have hlp : 0 < (l:ℝ)-1 := by linarith
    let Al := A.filter fun p ↦ l ∈ D p
    have more := levelSift_count_error Al bad w D r (μ / ((l:ℝ)-1)) (μ * exp (-V/72)) (by
      intro t ht
      have he : levelIntersection Al t D = levelIntersection A (insert l t) D := by
        ext p
        simp [Al, levelIntersection, and_assoc, insert_subset_iff]
      rw [he]
      exact hmore l hl t ht)
    have he : levelSift Al bad D = B.filter (fun p ↦ l ∈ D p) := by
      ext p
      simp [levelSift, Al, B, and_comm, and_assoc]
    rw [he, sum_filter] at more
    change |levelTestMass B w D l - μ/((l:ℝ)-1)*δ| ≤ E at more
    have hEs : 64 * (((l:ℝ)-1)*E) ≤ μ*δ := by
      nlinarith only [hE, mul_le_mul_of_nonneg_right hlR hE0, hE0]
    have hi := mul_le_mul_of_nonneg_right (abs_le.mp more).2 hlp.le
    field_simp [hlp.ne'] at hi
    change levelTestMass B w D l ≤ 9 / (8*((l:ℝ)-1)) * ∑ p ∈ B, w p
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [hi, hEs, lo, mul_pos hμp hδp]

/-- The finite selection in the physical window. Counts W are the actual tent
weights. N is any integral ceiling for the predecessors below 2 exp V. -/
theorem exists_levelPrimePair_of_tent_counts (A S bad : Finset ℕ) (w : ℕ → ℝ)
    {G N : ℕ} {V v n₀ : ℝ} (hv : 1 ≤ v) (hV : 2^20 * v^2 ≤ V) (hn : 0 < n₀)
    (hbase : (bad.card : ℝ) + log n₀ ≤ v)
    (hG : 0 < G) (hbad : G.primeFactors ⊆ bad)
    (hd : ∀ p ∈ A, G ∣ p-1) (hgt : ∀ p ∈ A, G < p-1)
    (hN : ∀ p ∈ A, p-1 ≤ N) (hNbound : (N : ℝ) ≤ 2 * exp V)
    (hlog : ∀ p ∈ A, log ((p-1 : ℕ) : ℝ) ≤ V+1)
    (hweight : ∀ p ∈ A, 0 ≤ w p ∧ w p ≤ V+1)
    (hsmall : S ⊆ Ico 5 (5 + N))
    (hcut : ∀ p ∈ A, ∀ l ∈ ((p-1)/G).primeFactors \ S, exp (V/1024) ≤ l)
    (hmass : exp V / (16 * 2^bad.card * n₀) ≤ ∑ p ∈ A, w p)
    (hprog : ∀ l ∈ S, levelTestMass A w (fun p ↦ ((p-1)/G).primeFactors) l ≤
      (9 / (8 * ((l : ℝ)-1))) * ∑ p ∈ A, w p) :
    ∃ p ∈ A, ∃ r ∈ A, p ≠ r ∧ Nat.gcd (p-1) (r-1) = G ∧
      levelPredecessorWeight p ≤ 16 * (20 + ∑ l ∈ bad, log l / (l-1)) ∧
      levelPredecessorWeight r ≤ 16 * (20 + ∑ l ∈ bad, log l / (l-1)) := by
  let M := ∑ p ∈ A, w p
  let f := fun p ↦ w p / M
  let D := fun p : ℕ ↦ ((p-1)/G).primeFactors
  let R := exp (V/1024)
  have hVp : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hmpos : 0 < M := lt_of_lt_of_le (by positivity) hmass
  have hR : 1 < R := one_lt_exp_iff.mpr (by positivity)
  have hf p (hp : p ∈ A) : 0 ≤ f p := div_nonneg (hweight p hp).1 hmpos.le
  have hf' : ∑ p ∈ A, f p = 1 := by simp [f, ← sum_div, M, hmpos.ne']
  have prog l (hl : l ∈ S) : levelTestMass A f D l ≤ 9 / (8 * ((l : ℝ)-1)) := by
    have h : levelTestMass A f D l = levelTestMass A w D l / M := by
      rw [levelTestMass, levelTestMass, sum_div]
      refine sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> simp [f]
    rw [h, div_le_iff₀ hmpos]
    exact hprog l hl
  obtain ⟨hsz, hprob⟩ := levelWindow_tail_bounds hv hV hn hbase
  let W := (V+1) / (exp V / (16 * 2^bad.card * n₀))
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hfw p (hp : p ∈ A) : f p ≤ W :=
    div_le_div₀ (by linarith) (hweight p hp).2 (by positivity) hmass
  have tail p (hp : p ∈ A) : (∑ l ∈ D p \ S, levelTestMass A f D l) ≤ 1/32 := calc
    _ ≤ (V+1) / log R * (N / R * W) := level_tail_collision_of_window hR (by linarith) hW hfw
      (fun r hr ↦ ⟨hG.trans (hgt r hr), hN r hr⟩) hd hcut hlog hp
    _ ≤ (V+1) / log R * (2 * exp V / R * W) := by
      have h : 0 ≤ (V+1)/log R := div_nonneg (by linarith) (log_pos hR).le
      gcongr
    _ ≤ _ := hprob
  have cost := level_height_moment_of_progressions hd hgt hG hbad hf hf' hsmall hR
    hcut hlog hsz prog
  have hC : 0 < 20 + ∑ l ∈ bad, log (l : ℝ) / (l - 1) := by
    have hnn (l : ℕ) : 0 ≤ log (l : ℝ) / (l - 1) := by
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp
      have h : (1 : ℝ) ≤ l := by exact_mod_cast hl
      exact div_nonneg (log_nonneg h) (by linarith)
    linarith [sum_nonneg (s := bad) (fun l _ ↦ hnn l)]
  exact exists_simultaneousLevelPrimePair A S f G _ hG hC hd hgt hf hf'
    (level_small_collision_of_progressions _ _ _ _ _ hsmall hf prog) tail cost

/-- Away from its order, complete splitting in a field containing a primitive
root forces the rational prime into the corresponding progression. -/
theorem levelPrime_modEq_of_root {K : Type} [Field K] [NumberField K] {p n : ℕ} [NeZero n]
    (hp : p.Prime) (hn : ¬p ∣ n) (hK : SplitsCompletely K p)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) : p ≡ 1 [MOD n] := by
  let v := ratPlace hp
  let A := placeOver v
  have hA : IsPlaceOver A v := v.isPlaceOver_placeOver
  have hpv : A p < 1 := by simpa [v, q_ratPlace] using hA.valuation_q_lt_one
  have hnv : A n = 1 := hA.valuation_natCast_eq_one_iff.mpr
    (v.isPrime.notMem_of_isCoprime_of_mem (hp.coprime_iff_not_dvd.mpr hn).cast
      (hA.valuation_natCast_lt_one_iff.mp hpv))
  obtain ⟨g, hg⟩ := hA.exists_isFrob Gal(Ω/ℚ)
  let φ := (Ω.fieldEmb K).toRatAlgHom
  have hfix := (splitsCompletely_iff_decompGroup_fixes hp).mp hK A hpv φ g hg.mem_decompGroup ζ
  have hc := cyclotomicCharMod_eq_of_isPrimitiveRoot (hζ.map_of_injective φ.injective)
    (g := g) (a := 1) (by change g (φ ζ) = (φ ζ)^1; simpa using hfix)
  have hker : g ∈ (cyclotomicCharMod Ω n).ker := Units.ext (by simpa using hc)
  simpa [v, q_ratPlace] using (hg.mem_ker_cyclotomicCharMod_iff hnv).mp hker

/-- The split-prime test in a cyclotomic layer of any number field is exactly
one divisibility test on the rational predecessor. -/
theorem levelPrime_splits_cyclotomic_iff (K : Type) [Field K] [NumberField K]
    {n p : ℕ} [NeZero n] (hp : p.Prime) (hn : ¬p ∣ n) :
    SplitsCompletely (CyclotomicField n K) p ↔ SplitsCompletely K p ∧ n ∣ p-1 := by
  constructor
  · intro h
    exact ⟨h.of_algHom hp (IsScalarTower.toAlgHom ℚ K _), (Nat.modEq_iff_dvd' hp.one_le).mp
      (levelPrime_modEq_of_root hp hn h (IsCyclotomicExtension.zeta_spec n K _)).symm⟩
  · rintro ⟨h, hd⟩
    exact SplitsCompletely.of_isCyclotomicExtension hp h ((Nat.modEq_iff_dvd' hp.one_le).mpr hd).symm

/-- The rational primes split in K in the open log window of width one quarter. -/
def levelRayWindow (K : Type) [Field K] [NumberField K] (V : ℝ) : Finset ℕ :=
  (Icc 2 ⌊2 * exp V⌋₊).filter fun p ↦ p.Prime ∧ SplitsCompletely K p ∧
    log (p : ℝ) ∈ Set.Ioo V (V + 1/4)

/-- Logarithmic tent weight on rational primes, of height one and width one quarter. -/
def levelTentWeight (V : ℝ) (p : ℕ) : ℝ :=
  max 0 (1 - 8 * |log (p : ℝ) - V - 1/8|) * log (p : ℝ)

/-- The individual rational split-prime sum in (T1). -/
def levelSplitTent (K : Type) [Field K] [NumberField K] (V : ℝ) : ℝ :=
  ∑ p ∈ levelRayWindow K V, levelTentWeight V p

private lemma levelWindow_prime_gt {p : ℕ} {V : ℝ} (hp : p.Prime) (h : V < log p) :
    exp V < p := (lt_log_iff_exp_lt (by exact_mod_cast hp.pos)).mp h

private lemma levelSubset_iff_dvd_prod {t : Finset ℕ} {u : ℕ} (hu : u ≠ 0)
    (ht : ∀ i ∈ t, i.Prime) : t ⊆ u.primeFactors ↔ (∏ i ∈ t, i) ∣ u := by
  constructor
  · intro h
    exact (Finset.prod_dvd_prod_of_subset _ _ _ h).trans u.prod_primeFactors_dvd
  · intro h i hi
    exact (ht i hi).mem_primeFactors ((dvd_prod_of_mem _ hi).trans h) hu

/-- Identifies an actual intersection of predecessor tests with the rational
split primes in a single field. In particular no pair-distribution Chebotarev
theorem is required by the selector. -/
theorem levelIntersection_eq_cyclotomic_window (K : Type) [Field K] [NumberField K]
    (V : ℝ) {G : ℕ} (hG : 0 < G) (t : Finset ℕ) (ht : ∀ l ∈ t, l.Prime)
    (hn : ((G * ∏ l ∈ t, l : ℕ) : ℝ) ≤ exp V)
    {ζ : K} (hζ : IsPrimitiveRoot ζ G) :
    levelIntersection (levelRayWindow K V) t (fun p ↦ ((p-1)/G).primeFactors) =
      levelRayWindow (CyclotomicField (G * ∏ l ∈ t, l) K) V := by
  let j := G * ∏ l ∈ t, l
  have hj : 0 < j := Nat.mul_pos hG (prod_pos fun l hl ↦ (ht l hl).pos)
  have : NeZero G := ⟨hG.ne'⟩
  have : NeZero j := ⟨hj.ne'⟩
  have hGj : G ∣ j := dvd_mul_right ..
  change _ = levelRayWindow (CyclotomicField j K) V
  ext p
  simp only [levelIntersection, levelRayWindow, mem_filter]
  by_cases hp : p.Prime <;> simp only [hp, false_and, and_false, true_and]
  by_cases hw : log (p:ℝ) ∈ Set.Ioo V (V+1/4) <;> simp only [hw, and_true, and_false, false_and]
  have hjp : j < p := by exact_mod_cast lt_of_le_of_lt hn (levelWindow_prime_gt hp hw.1)
  have hn' : ¬p ∣ j := fun h ↦ (Nat.le_of_dvd hj h).not_gt hjp
  rw [levelPrime_splits_cyclotomic_iff K hp hn']
  by_cases hk : SplitsCompletely K p <;> simp only [hk, and_false, false_and, and_true, true_and]
  have hd : G ∣ p-1 := (Nat.modEq_iff_dvd' hp.one_le).mp
    (levelPrime_modEq_of_root hp (fun h ↦ hn' (h.trans hGj)) hk hζ).symm
  have hu : 0 < (p-1)/G := Nat.div_pos (Nat.le_of_dvd (by have := hp.one_lt; omega) hd) hG
  rw [levelSubset_iff_dvd_prod hu.ne' ht, ← Nat.dvd_div_iff_mul_dvd hd]

/-- The outside primes tested individually, through the physical cutoff. -/
def levelWindowTests (bad : Finset ℕ) (V : ℝ) : Finset ℕ :=
  (Ico 5 (5 + ⌊2 * exp V⌋₊)).filter fun l ↦ l.Prime ∧ l ∉ bad ∧ (l : ℝ) ≤ exp (V/1024)

/-- The integral of the logarithmic tent against the main term. -/
def levelTentConstant : ℝ := 8 * (exp (1/8) - 1)^2

private lemma levelTentConstant_ge : 1/8 ≤ levelTentConstant := by
  unfold levelTentConstant
  have h := add_one_le_exp (1/8)
  nlinarith only [h, sq_nonneg (exp (1/8) - 1 - 1/8)]

/-- Convert a relative split-prime estimate on one actual counting field into
the intersection estimate with the product of the local frequencies. -/
theorem localRay_levelIntersection_estimate (B : Type) [Field B] [NumberField B] [Algebra B Ω]
    (q : ℕ) [NeZero q] (V : ℝ) {G : ℕ} (hG : 0 < G) (t : Finset ℕ)
    (ht : ∀ l ∈ t, l.Prime) {ζ : localRayFixedField B q} (hζ : IsPrimitiveRoot ζ G)
    (hn : ((G * ∏ l ∈ t, l : ℕ) : ℝ) ≤ exp V)
    (hc : let J := CyclotomicField (G * ∏ l ∈ t, l) (localRayFixedField B q)
          let m := levelTentConstant * exp V / Module.finrank ℚ J
          |levelSplitTent J V - m| ≤ m * exp (-V/72)) :
    let H := localRayFixedField B q
    let μ := levelTentConstant * exp V / Module.finrank ℚ H
    let A := levelRayWindow H V
    |(∑ p ∈ levelIntersection A t (fun p ↦ ((p-1)/G).primeFactors), levelTentWeight V p) -
      μ * ∏ l ∈ t, ((Module.finrank H (CyclotomicField (l^(G.factorization l+1)) H) : ℝ)⁻¹)| ≤
        μ * exp (-V/72) := by
  let H := localRayFixedField B q
  let J := CyclotomicField (G * ∏ l ∈ t, l) H
  let d (l : ℕ) := Module.finrank H (CyclotomicField (l^(G.factorization l+1)) H)
  let μ := levelTentConstant * exp V / Module.finrank ℚ H
  let m := levelTentConstant * exp V / Module.finrank ℚ J
  have hmain : m = μ * ∏ l ∈ t, ((d l : ℝ)⁻¹) := by
    dsimp [m, μ]
    rw [← Module.finrank_mul_finrank ℚ H J, Nat.cast_mul, div_mul_eq_div_div,
      Finset.prod_inv_distrib, ← Nat.cast_prod, ← div_eq_mul_inv]
    congr 2
    exact localRay_cyclotomicDegree_sieve B q hG t ht hζ
  have hμ : 0 ≤ μ := by
    dsimp [μ]
    exact div_nonneg (mul_nonneg (by linarith only [levelTentConstant_ge]) (exp_pos _).le) (Nat.cast_nonneg _)
  have hle : m ≤ μ := by
    rw [hmain]
    apply mul_le_of_le_one_right hμ
    exact prod_le_one₀ (fun _ _ ↦ by positivity) (fun l _ ↦ by
      have h : 1 ≤ (d l : ℝ) := by exact Nat.one_le_cast.mpr Module.finrank_pos
      exact inv_le_one_of_one_le₀ h)
  dsimp only
  rw [levelIntersection_eq_cyclotomic_window _ V hG t ht hn hζ]
  change |levelSplitTent J V - μ * ∏ l ∈ t, ((d l : ℝ)⁻¹)| ≤ μ * exp (-V/72)
  rw [← hmain]
  exact hc.trans (mul_le_mul_of_nonneg_right hle (exp_pos _).le)

/-- T3 and the simultaneous pair on the split primes of the specified ray.
The analytic assumption is the individual relative tent estimate on precisely
the fields indexed by a subset of the bad support and at most one outside prime.
G is the actual order of the roots of unity in the ray field. -/
theorem localRay_exists_pair_of_split_tents (B : Type) [Field B] [NumberField B] [Algebra B Ω]
    (q : ℕ) [NeZero q] (V v : ℝ) (bad : Finset ℕ)
    (hv : 1 ≤ v) (hV : 2^20 * v^2 ≤ V)
    (hbad : ∀ l ∈ bad, l.Prime) (h2 : 2 ∈ bad) (h3 : 3 ∈ bad)
    (hram : (discr (localRayFixedField B q)).natAbs.primeFactors ⊆ bad)
    (hbase : (bad.card : ℝ) + log (Module.finrank ℚ (localRayFixedField B q)) ≤ v)
    (hT : log ((Units.torsionOrder (localRayFixedField B q) * ∏ l ∈ bad, l : ℕ) : ℝ) ≤ v)
    (hcounts : ∀ t : Finset ℕ, (t ⊆ bad ∨ ∃ l ∈ levelWindowTests bad V, t ⊆ insert l bad) →
      let H := localRayFixedField B q
      let J := CyclotomicField (Units.torsionOrder H * ∏ l ∈ t, l) H
      let m := levelTentConstant * exp V / Module.finrank ℚ J
      |levelSplitTent J V - m| ≤ m * exp (-V/72)) :
    let H := localRayFixedField B q
    let G := Units.torsionOrder H
    ∃ p ∈ levelRayWindow H V, ∃ r ∈ levelRayWindow H V, p ≠ r ∧ Nat.gcd (p-1) (r-1) = G ∧
      levelPredecessorWeight p ≤ 16*(20 + ∑ l ∈ bad, log (l:ℝ)/(l-1)) ∧
      levelPredecessorWeight r ≤ 16*(20 + ∑ l ∈ bad, log (l:ℝ)/(l-1)) := by
  let H := localRayFixedField B q
  let G := Units.torsionOrder H
  let A := levelRayWindow H V
  let D := fun p : ℕ ↦ ((p-1)/G).primeFactors
  let S := levelWindowTests bad V
  let T := G * ∏ l ∈ bad, l
  let N := ⌊2 * exp V⌋₊
  let n₀ : ℝ := Module.finrank ℚ H
  let μ := levelTentConstant * exp V / n₀
  let freq := fun l : ℕ ↦ ((Module.finrank H (CyclotomicField (l^(G.factorization l+1)) H) : ℝ)⁻¹)
  obtain ⟨ζ, hζ⟩ := level_exists_torsionOrder_root H
  have hG : 0 < G := Units.torsionOrder_pos H
  have hn : 0 < n₀ := by dsimp [n₀]; exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ H)
  have hn1 : 1 ≤ n₀ := Nat.one_le_cast.mpr Module.finrank_pos
  have hforced : G.primeFactors ⊆ bad := (level_torsion_prime_support H).trans (insert_subset h2 hram)
  have hTpos : 0 < T := Nat.mul_pos hG (prod_pos fun l hl ↦ (hbad l hl).pos)
  have hVp : (2:ℝ)^20 ≤ V := by nlinarith [sq_nonneg (v-1)]
  have hv' : v ≤ V/2^20 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ v) (by linarith : 0 ≤ v-1)]
  have hR : 1 ≤ exp (V/1024) := one_le_exp (by linarith)
  have size : (T : ℝ)*exp (V/1024) ≤ exp V := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
    change log (T:ℝ) ≤ v at hT
    linarith only [hT, hv', hVp]
  have hbound (t : Finset ℕ) (ht : t ⊆ bad) : G * ∏ i ∈ t, i ≤ T :=
    Nat.le_of_dvd hTpos (Nat.mul_dvd_mul_left G (prod_dvd_prod_of_subset _ _ _ ht))
  have ceilBase : (T:ℝ) ≤ exp V := (le_mul_of_one_le_right (by positivity) hR).trans size
  have hfreq l (hl : l ∈ bad) : freq l ≤ 1/2 := by
    have hdeg := level_torsion_next_degree H (hbad l hl)
    change 2 ≤ Module.finrank H (CyclotomicField (l^(G.factorization l+1)) H) at hdeg
    simpa [freq, one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) (Nat.cast_le.mpr hdeg : (2:ℝ) ≤ _)
  have hS l (hl : l ∈ S) := (mem_filter.mp hl)
  have hμ : exp V/(8*n₀) ≤ μ := by
    change _ ≤ levelTentConstant * exp V / n₀
    rw [div_mul_eq_div_div]
    have h := mul_le_mul_of_nonneg_right levelTentConstant_ge (exp_pos V).le
    exact div_le_div_of_nonneg_right (by linarith only [h]) hn.le
  obtain ⟨hmass, hprog⟩ := levelSift_T3 A bad S (levelTentWeight V) D freq hv hV
    (by linarith only [hbase, log_nonneg hn1]) hn hμ hfreq
    (fun l hl ↦ ⟨(hS l hl).2.1.two_le, (hS l hl).2.2.2⟩)
    (fun t ht ↦ localRay_levelIntersection_estimate B q V hG t
      (fun i hi ↦ hbad i (ht hi)) hζ ((Nat.cast_le.mpr (hbound t ht)).trans ceilBase)
      (hcounts t (.inl ht))) (by
      intro l hl t ht
      obtain ⟨_, hprime, hnot, hlcut⟩ := hS l hl
      have hlt : l ∉ t := fun hit ↦ hnot (ht hit)
      have hdegree : freq l = 1 / ((l:ℝ)-1) := by
        have hld : ¬l ∣ G := fun hd ↦ hnot (hforced (hprime.mem_primeFactors hd hG.ne'))
        have hz : G.factorization l = 0 := Nat.factorization_eq_zero_of_not_dvd hld
        have hd := level_cyclotomicDegree_of_unramified H hprime
          (fun h ↦ hnot (hram (hprime.mem_primeFactors h (Int.natAbs_ne_zero.mpr (discr_ne_zero H)))))
        dsimp only [freq]
        rw [hz, zero_add, pow_one, hd, Nat.cast_sub hprime.one_le, Nat.cast_one, one_div]
      have bound : ((G*∏ i ∈ insert l t, i : ℕ) : ℝ) ≤ exp V := by
        rw [prod_insert hlt]
        push_cast
        calc
          _ = ((G*∏ i ∈ t, i : ℕ):ℝ)*l := by push_cast; ring
          _ ≤ (T:ℝ)*exp (V/1024) := mul_le_mul (by exact_mod_cast hbound t ht) hlcut (by positivity) (by positivity)
          _ ≤ _ := size
      have e := localRay_levelIntersection_estimate B q V hG (insert l t)
        (fun i hi ↦ (mem_insert.mp hi).elim (fun he ↦ he ▸ hprime) (fun hi ↦ hbad i (ht hi)))
        hζ bound (hcounts _ (.inr ⟨l, hl, insert_subset_insert l ht⟩))
      change |(_ : ℝ) - μ * ∏ i ∈ insert l t, freq i| ≤ _ at e
      rwa [prod_insert hlt, ← mul_assoc, hdegree, mul_one_div] at e)
  have memA p (hp : p ∈ levelSift A bad D) := (mem_filter.mp hp).1
  have window p (hp : p ∈ levelSift A bad D) := mem_filter.mp (memA p hp)
  have hGT : G+1 ≤ T := by
    have he : 2 ∣ ∏ l ∈ bad, l := dvd_prod_of_mem _ h2
    have ht : 0 < ∏ l ∈ bad, l := prod_pos fun l hl ↦ (hbad l hl).pos
    have htwo := Nat.le_of_dvd ht he
    change _ ≤ G * _
    nlinarith
  have hgt p (hp : p ∈ levelSift A bad D) : G < p-1 := by
    obtain ⟨_, hprime, _, hi⟩ := window p hp
    have hg : ((G+1:ℕ):ℝ) < p := (Nat.cast_le.mpr hGT).trans_lt
      (ceilBase.trans_lt (levelWindow_prime_gt hprime hi.1))
    have hg' : G+1 < p := by exact_mod_cast hg
    omega
  obtain ⟨p, hp, r, hr, result⟩ := exists_levelPrimePair_of_tent_counts
    (levelSift A bad D) S bad (levelTentWeight V) hv hV hn hbase hG hforced
    (fun p hp ↦ (Nat.modEq_iff_dvd' (window p hp).2.1.one_le).mp
      (levelPrime_modEq_of_root (window p hp).2.1
        (fun hh ↦ (Nat.le_of_dvd hG hh).not_gt (by have := hgt p hp; omega))
        (window p hp).2.2.1 hζ).symm) hgt
    (fun p hp ↦ (Nat.sub_le p 1).trans (mem_Icc.mp (window p hp).1).2)
    (Nat.floor_le (by positivity)) (fun p hp ↦ by
      have h := (window p hp).2.2.2.2
      exact (log_le_log (by exact_mod_cast (show 0 < p-1 by have := hgt p hp; omega))
        (Nat.cast_le.mpr (Nat.sub_le p 1))).trans (by linarith))
    (fun p hp ↦ by
      have hlo : 0 ≤ log (p:ℝ) := log_nonneg (by exact_mod_cast (window p hp).2.1.one_le)
      dsimp [levelTentWeight]
      refine ⟨mul_nonneg (le_max_left ..) hlo, ?_⟩
      have h1 : max 0 (1 - 8*|log (p:ℝ)-V-1/8|) ≤ 1 :=
        max_le (by norm_num) (by linarith [abs_nonneg (log (p:ℝ)-V-1/8)])
      have h := (window p hp).2.2.2.2
      linarith only [mul_le_mul_of_nonneg_right h1 hlo, h])
    (fun l hl ↦ (hS l hl).1) (by
      intro p hp l hl
      obtain ⟨hlp, hls⟩ := mem_sdiff.mp hl
      by_contra! h
      apply hls
      have hbad' : l ∉ bad := fun hh ↦ (Finset.disjoint_left.mp (mem_filter.mp hp).2) hh hlp
      have hprime := Nat.prime_of_mem_primeFactors hlp
      have hl5 : 5 ≤ l := by
        have := hprime.two_le
        have hne2 : l ≠ 2 := fun he ↦ hbad' (he ▸ h2)
        have hne3 : l ≠ 3 := fun he ↦ hbad' (he ▸ h3)
        have hne4 : l ≠ 4 := fun he ↦ (by decide : ¬ Nat.Prime 4) (he ▸ hprime)
        omega
      have hlu := Nat.le_of_mem_primeFactors hlp
      have hn' := (mem_Icc.mp (window p hp).1).2
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl5, by
        have := Nat.div_le_self (p-1) G
        change p ≤ N at hn'
        omega⟩, hprime, hbad', h.le⟩) hmass hprog
  exact ⟨p, memA p hp, r, memA r hr, result⟩

/-- Product of rational primes ramifying in the counting field. -/
def levelRamProduct (K : Type) [Field K] [NumberField K] : ℕ :=
  ∏ p ∈ (discr K).natAbs.primeFactors, p

private lemma levelRamProduct_pos (K : Type) [Field K] [NumberField K] : 0 < levelRamProduct K :=
  Finset.prod_pos fun _ h ↦ (Nat.prime_of_mem_primeFactors h).pos

/-- Express the logarithmic root discriminant using the absolute degree. -/
lemma levelWindow_log_rootDiscr_eq (K : Type) [Field K] [NumberField K] :
    log (rootDiscr K) = log ((discr K).natAbs : ℝ) / Module.finrank ℚ K := by
  have h : (0:ℝ) < (discr K).natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  rw [rootDiscr_def, ← Int.natCast_natAbs, Int.cast_natCast, log_rpow h,
    div_eq_inv_mul]

/-- Every number field has root discriminant at least one. -/
lemma levelWindow_log_rootDiscr_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ log (rootDiscr K) := by
  rw [levelWindow_log_rootDiscr_eq]
  exact div_nonneg (log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (discr_ne_zero K)))) (Nat.cast_nonneg _)

/-- All three inputs to T14 after adjoining m-th roots of unity.
The root-discriminant estimate is normalized by the full absolute degree.
Only primes of m may be added to the ramified support. -/
theorem levelWindow_cyclotomic_field_bounds (K : Type) [Field K] [NumberField K] (m : ℕ) [NeZero m] :
    let J := CyclotomicField m K
    Module.finrank ℚ J ≤ Module.finrank ℚ K * m ∧
      log (rootDiscr J) ≤ log (rootDiscr K) + log m ∧
      levelRamProduct J ∣ levelRamProduct K * m := by
  let J := CyclotomicField m K
  let ζ := IsCyclotomicExtension.zeta m K J
  have hζ : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m K J
  have hgen : Algebra.adjoin K {(hζ.toInteger : J)} = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hm := NeZero.pos m
  have hpow := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hM := NumberField.natAbs_discr_le_of_adjoin_pow_eq_one K J hm.ne' _ hpow hgen
  constructor
  · rw [← Module.finrank_mul_finrank ℚ K J]
    apply Nat.mul_le_mul_left
    apply le_trans _ (Nat.totient_le m)
    rw [(hζ.powerBasis K).finrank, IsPrimitiveRoot.powerBasis_dim]
    simpa only [Polynomial.natDegree_cyclotomic] using Polynomial.natDegree_le_of_dvd
      (minpoly.dvd K _ (IsCyclotomicExtension.aeval_zeta m K J)) (Polynomial.cyclotomic_ne_zero m K)
  constructor
  · have hp (F : Type) [Field F] [NumberField F] : (0:ℝ) < (discr F).natAbs :=
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero F))
    have h := log_le_log (hp J) (Nat.cast_le.mpr hM)
    push_cast at h
    rw [log_mul (by positivity [(hp K)]) (by positivity), log_pow, log_pow] at h
    rw [levelWindow_log_rootDiscr_eq, levelWindow_log_rootDiscr_eq, div_le_iff₀ (by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ J))]
    have he : (Module.finrank ℚ J : ℝ) = Module.finrank ℚ K * Module.finrank K J :=
      by exact_mod_cast (Module.finrank_mul_finrank ℚ K J).symm
    have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K).ne'
    convert h using 1
    rw [he]
    field_simp
  · change (∏ p ∈ (discr J).natAbs.primeFactors, p) ∣ _
    rw [Nat.prod_primeFactors_dvd_iff (Nat.mul_pos (levelRamProduct_pos K) hm).ne',
      Nat.primeFactors_mul (levelRamProduct_pos K).ne' hm.ne']
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    by_cases hpm : p ∣ m
    · exact mem_union_right _ (hprime.mem_primeFactors hpm hm.ne')
    apply mem_union_left
    rw [levelRamProduct, Nat.primeFactors_prod_primeFactors]
    by_contra hn
    have he := NumberField.factorization_discr_of_adjoin_pow_eq_one K J hprime hpm _ hpow hgen
    have hzero : (discr K).natAbs.factorization p = 0 := by
      simpa [Nat.support_factorization] using Finsupp.notMem_support_iff.mp
        (show p ∉ (discr K).natAbs.factorization.support by simpa using hn)
    exact (Finsupp.mem_support_iff.mp (show p ∈ (discr J).natAbs.factorization.support by simpa using hp))
      (by simp [he, hzero])

/-- The physical input from the analytic prime counter, with the
prime-power and ramified-prime corrections. -/
def LevelSplitTentEstimate (J : Type) [Field J] [NumberField J] (V : ℝ) : Prop :=
  |levelSplitTent J V - levelTentConstant * exp V / Module.finrank ℚ J| ≤
    10^7 * exp ((63/64)*V) * (1+log (rootDiscr J)) + sqrt (2*exp V)*log (2*exp V) +
      log (levelRamProduct J)

/-- The forced support consists solely of the primes of the fixed base
discriminant, the ray modulus, and 2 and 3. -/
def levelRayBad (B : Type) [Field B] [NumberField B] (q : ℕ) : Finset ℕ :=
  insert 2 (insert 3 ((discr B).natAbs.primeFactors ∪ q.primeFactors))

/-- Each member of the fixed support is a rational prime. -/
theorem levelRayBad_prime (B : Type) [Field B] [NumberField B] (q i : ℕ)
    (hi : i ∈ levelRayBad B q) : i.Prime := by
  simp only [levelRayBad, mem_insert, mem_union] at hi
  rcases hi with rfl | rfl | hi | hi
  · decide
  · decide
  · exact Nat.prime_of_mem_primeFactors hi
  · exact Nat.prime_of_mem_primeFactors hi

/-- One centre bound for all the single-field counts, in terms of the ray
field's degree, root discriminant and prime support. -/
def levelRaySize (B : Type) [Field B] [NumberField B] [Algebra B Ω] (q : ℕ) [NeZero q] : ℝ :=
  let H := localRayFixedField B q
  let bad := levelRayBad B q
  let T := Units.torsionOrder H * ∏ p ∈ bad, p
  1 + bad.card + log (Module.finrank ℚ H) + log (rootDiscr H) + log (levelRamProduct H) + log T

/-- At the physical threshold the entire window avoids the bad primes, including
every divisor of the ray modulus. -/
theorem levelRayWindow_notMem_bad (B : Type) [Field B] [NumberField B] [Algebra B Ω]
    (q : ℕ) [NeZero q] {V : ℝ} (hV : 2^20 * (levelRaySize B q)^2 ≤ V)
    {p : ℕ} (hp : p ∈ levelRayWindow (localRayFixedField B q) V) : p ∉ levelRayBad B q := by
  let H := localRayFixedField B q
  let bad := levelRayBad B q
  let T := Units.torsionOrder H * ∏ i ∈ bad, i
  intro hbad
  have prime := levelRayBad_prime B q p hbad
  have hT : 0 < T := Nat.mul_pos (Units.torsionOrder_pos H)
    (prod_pos fun i hi ↦ (levelRayBad_prime B q i hi).pos)
  have hpT : p ≤ T := Nat.le_of_dvd hT (dvd_mul_of_dvd_right (dvd_prod_of_mem id hbad) _)
  have ldeg := log_nonneg (Nat.one_le_cast.mpr Module.finrank_pos : (1:ℝ) ≤ Module.finrank ℚ H)
  have lram := log_nonneg (Nat.one_le_cast.mpr (levelRamProduct_pos H) : (1:ℝ) ≤ levelRamProduct H)
  have lg := log_le_log (Nat.cast_pos.mpr prime.pos : (0:ℝ) < _) (Nat.cast_le.mpr hpT)
  have hsize : 1 + log (p:ℝ) ≤ levelRaySize B q := by
    unfold levelRaySize
    change _ ≤ 1 + bad.card + log (Module.finrank ℚ H) + log (rootDiscr H) + log (levelRamProduct H) + log T
    linarith only [lg, ldeg, lram, levelWindow_log_rootDiscr_nonneg H, Nat.cast_nonneg (α := ℝ) bad.card]
  have hv := (mem_filter.mp hp).2.2.2.1
  have hpos := log_nonneg (Nat.one_le_cast.mpr prime.one_le : (1:ℝ) ≤ p)
  nlinarith only [hV, hsize, hv, hpos, sq_nonneg (levelRaySize B q - 1)]

/-- The relative split-prime tent error `≤ exp (-V / 72)` on all individual auxiliary fields
`H_q(μ_{G ∏ t})` (`t ⊆ bad` or `t ⊆ insert ℓ bad` with `ℓ ≤ exp (V / 1024)`), directly matched
by `SplitPrimeWindows.t14_rayField_window_split_prime_count` (without needing a fixed `10^7`
constant in front of `exp ((63 / 64) * V)`). -/
def LevelRaySplitTentRelEstimates (B : Type) [Field B] [NumberField B] [Algebra B Ω] (q : ℕ)
    [NeZero q] (V : ℝ) : Prop :=
  let H := localRayFixedField B q
  let bad := levelRayBad B q
  ∀ t : Finset ℕ, (t ⊆ bad ∨ ∃ l ∈ levelWindowTests bad V, t ⊆ insert l bad) →
    let J := CyclotomicField (Units.torsionOrder H * ∏ i ∈ t, i) H
    let m := levelTentConstant * exp V / Module.finrank ℚ J
    |levelSplitTent J V - m| ≤ m * exp (-V / 72)

/-- The analytic relative tent bounds `LevelRaySplitTentRelEstimates` on the individual fields
suffice for the simultaneous pair at a single physical centre. -/
theorem localRay_exists_pair_of_rel_tents (B : Type) [Field B] [NumberField B] [Algebra B Ω]
    (q : ℕ) [NeZero q] {V : ℝ} (hV : 2^20 * (levelRaySize B q)^2 ≤ V)
    (counts : LevelRaySplitTentRelEstimates B q V) :
    let H := localRayFixedField B q
    let bad := levelRayBad B q
    ∃ p ∈ levelRayWindow H V, ∃ r ∈ levelRayWindow H V, p ≠ r ∧
      Nat.gcd (p-1) (r-1) = Units.torsionOrder H ∧
      levelPredecessorWeight p ≤ 16*(20 + ∑ l ∈ bad, log (l:ℝ)/(l-1)) ∧
      levelPredecessorWeight r ≤ 16*(20 + ∑ l ∈ bad, log (l:ℝ)/(l-1)) := by
  let H := localRayFixedField B q
  let bad := levelRayBad B q
  let G := Units.torsionOrder H
  let T := G * ∏ i ∈ bad, i
  let v := levelRaySize B q
  have primes := levelRayBad_prime B q
  have Gpos : 0 < G := Units.torsionOrder_pos H
  have Tpos : 0 < T := Nat.mul_pos Gpos (prod_pos fun i hi ↦ (primes i hi).pos)
  have lT := log_nonneg (Nat.one_le_cast.mpr Tpos : (1:ℝ) ≤ T)
  have ldeg := log_nonneg (Nat.one_le_cast.mpr Module.finrank_pos : (1:ℝ) ≤ Module.finrank ℚ H)
  have lram (K : Type) [Field K] [NumberField K] :=
    log_nonneg (Nat.one_le_cast.mpr (levelRamProduct_pos K) : (1:ℝ) ≤ levelRamProduct K)
  have lrd := levelWindow_log_rootDiscr_nonneg H
  have hc : (0:ℝ) ≤ bad.card := Nat.cast_nonneg _
  have cal : v = 1 + bad.card + log (Module.finrank ℚ H) + log (rootDiscr H) +
      log (levelRamProduct H) + log T := rfl
  have hv : 1 ≤ v := by linarith only [cal, hc, lT, lrd, lram H, ldeg]
  change 2^20 * v^2 ≤ V at hV
  exact localRay_exists_pair_of_split_tents B q V v bad hv hV primes (by simp [bad, levelRayBad])
    (by simp [bad, levelRayBad]) ((localRay_discr_primeFactors_subset B q).trans
      ((subset_insert ..).trans (subset_insert ..)))
    (by linarith only [cal, lT, lrd, lram H]) (by linarith only [cal, hc, lrd, lram H, ldeg])
    counts

/-- The family counted at V. Its members adjoin roots of unity for some
forced tests and at most one outside prime. -/
def LevelRayTentEstimates (B : Type) [Field B] [NumberField B] [Algebra B Ω] (q : ℕ) [NeZero q]
    (V : ℝ) : Prop :=
  let H := localRayFixedField B q
  let bad := levelRayBad B q
  ∀ t : Finset ℕ, (t ⊆ bad ∨ ∃ l ∈ levelWindowTests bad V, t ⊆ insert l bad) →
    LevelSplitTentEstimate (CyclotomicField (Units.torsionOrder H * ∏ i ∈ t, i) H) V

/-- In each split-prime test the only varying cyclotomic factor is one
outside prime. Its logarithm costs at most V/1024, independently of all
intersections between the ray and cyclotomic fields. -/
theorem levelRay_testModulus_bounds (B : Type) [Field B] [NumberField B] [Algebra B Ω]
    (q : ℕ) [NeZero q] {V : ℝ} (hV : 0 ≤ V) (t : Finset ℕ)
    (ht : t ⊆ levelRayBad B q ∨ ∃ l ∈ levelWindowTests (levelRayBad B q) V,
      t ⊆ insert l (levelRayBad B q)) :
    let H := localRayFixedField B q
    let T := Units.torsionOrder H * ∏ i ∈ levelRayBad B q, i
    let m := Units.torsionOrder H * ∏ i ∈ t, i
    0 < m ∧ log (m : ℝ) ≤ log (T : ℝ) + V/1024 ∧
      1 + log (Module.finrank ℚ H) + log (T : ℝ) ≤ levelRaySize B q := by
  let H := localRayFixedField B q
  let bad := levelRayBad B q
  let G := Units.torsionOrder H
  let T := G * ∏ i ∈ bad, i
  let v := levelRaySize B q
  have primes := levelRayBad_prime B q
  have Gpos : 0 < G := Units.torsionOrder_pos H
  have Tpos : 0 < T := Nat.mul_pos Gpos (prod_pos fun i hi ↦ (primes i hi).pos)
  have lram := log_nonneg (Nat.one_le_cast.mpr (levelRamProduct_pos H) : (1:ℝ) ≤ levelRamProduct H)
  have lrd := levelWindow_log_rootDiscr_nonneg H
  have hc : (0:ℝ) ≤ bad.card := Nat.cast_nonneg _
  have cal : v = 1 + bad.card + log (Module.finrank ℚ H) + log (rootDiscr H) +
      log (levelRamProduct H) + log T := rfl
  let m := G * ∏ i ∈ t, i
  have Rpos : 1 ≤ exp (V/1024) := one_le_exp (by linarith)
  have bound : 0 < m ∧ (m:ℝ) ≤ T * exp (V/1024) := by
    rcases ht with ht | ⟨l, hl, ht⟩
    · have hm := Nat.mul_dvd_mul_left G (prod_dvd_prod_of_subset _ _ (fun i ↦ i) ht)
      exact ⟨Nat.mul_pos Gpos (prod_pos fun i hi ↦ (primes i (ht hi)).pos),
        (Nat.cast_le.mpr (Nat.le_of_dvd Tpos hm)).trans (le_mul_of_one_le_right (by positivity) Rpos)⟩
    · obtain ⟨_, hlp, hn, hcut⟩ := mem_filter.mp hl
      have hm := Nat.mul_dvd_mul_left G (prod_dvd_prod_of_subset _ _ (fun i ↦ i) ht)
      rw [prod_insert hn, mul_left_comm G] at hm
      have hmpos : 0 < m := Nat.mul_pos Gpos (prod_pos fun i hi ↦ by
        rcases mem_insert.mp (ht hi) with rfl | h
        · exact hlp.pos
        · exact (primes i h).pos)
      have hle : m ≤ l*T := Nat.le_of_dvd (Nat.mul_pos hlp.pos Tpos) hm
      refine ⟨hmpos, (Nat.cast_le.mpr hle).trans ?_⟩
      rw [Nat.cast_mul, mul_comm (l:ℝ)]
      exact mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg _)
  refine ⟨bound.1, ?_, by linarith only [cal, hc, lrd, lram]⟩
  have ml := log_le_log (Nat.cast_pos.mpr bound.1) bound.2
  rwa [log_mul (by positivity) (exp_pos _).ne', log_exp] at ml

/-- The range for the fixed-base analytic count includes the norm of the
entire ray modulus. At each test the same centre also excludes all primes
dividing the modulus, the cyclotomic order or the base discriminant. -/
theorem levelRay_testField_count_range (B : Type) [Field B] [NumberField B] [Algebra B Ω]
    (q : ℕ) [NeZero q] {V : ℝ} (hV : 2^20 * (levelRaySize B q)^2 ≤ V)
    (hmod : (Module.finrank ℚ B : ℝ) * log q + log ((discr B).natAbs : ℝ) ≤ V/2)
    (t : Finset ℕ) (ht : t ⊆ levelRayBad B q ∨ ∃ l ∈ levelWindowTests (levelRayBad B q) V,
      t ⊆ insert l (levelRayBad B q)) :
    let H := localRayFixedField B q
    let M := Units.torsionOrder H * ∏ i ∈ t, i
    let J := CyclotomicField M H
    let I := Ideal.span {(q : 𝓞 B)}
    0 < M ∧ (q : ℝ) * M * (discr B).natAbs ≤ exp V ∧
      (Module.finrank ℚ J : ℝ) * (1 + V + log ((I.absNorm : ℝ) * M)) ≤
        (exp V) ^ (1/1000 : ℝ) := by
  intro H M J I
  let v := levelRaySize B q
  let T := Units.torsionOrder H * ∏ i ∈ levelRayBad B q, i
  have hV₀ : 0 ≤ V := (mul_nonneg (by norm_num) (sq_nonneg _)).trans hV
  obtain ⟨hm, hmLog, hbase⟩ := levelRay_testModulus_bounds B q hV₀ t ht
  change 0 < M at hm
  change log (M : ℝ) ≤ log (T : ℝ) + V/1024 at hmLog
  change 1 + log (Module.finrank ℚ H) + log (T : ℝ) ≤ v at hbase
  have : NeZero M := ⟨hm.ne'⟩
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr hm
  have hD : (0 : ℝ) < (discr B).natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero B))
  have hn (K : Type) [Field K] [NumberField K] : (1 : ℝ) ≤ Module.finrank ℚ K :=
    Nat.one_le_cast.mpr Module.finrank_pos
  have hlogq := log_nonneg (Nat.one_le_cast.mpr (NeZero.pos q) : (1 : ℝ) ≤ q)
  have hlogD := log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (discr_ne_zero B)) :
    (1 : ℝ) ≤ (discr B).natAbs)
  have hlogT : 0 ≤ log (T : ℝ) := log_nonneg (Nat.one_le_cast.mpr
    (Nat.mul_pos (Units.torsionOrder_pos H) (prod_pos fun i hi ↦ (levelRayBad_prime B q i hi).pos)))
  have hv : 1 ≤ v := by linarith only [hbase, hlogT, log_nonneg (hn H)]
  have hvV : v ≤ V/2^20 := by
    change 2^20 * v^2 ≤ V at hV
    nlinarith only [hV, hv, sq_nonneg (v-1)]
  have hlogMV : log (M : ℝ) ≤ V/2 := by
    linarith only [hbase, log_nonneg (hn H), hmLog, hvV, hV₀]
  refine ⟨hm, ?_, ?_⟩
  · apply (log_le_iff_le_exp (mul_pos (mul_pos hq hM) hD)).mp
    rw [log_mul (mul_pos hq hM).ne' hD.ne', log_mul hq.ne' hM.ne']
    linarith only [hmod, hlogMV, le_mul_of_one_le_left hlogq (hn B)]
  · have hJ : (0 : ℝ) < Module.finrank ℚ J := zero_lt_one.trans_le (hn J)
    have hdeg := log_le_log hJ (Nat.cast_le.mpr (levelWindow_cyclotomic_field_bounds H M).1)
    rw [Nat.cast_mul, log_mul (zero_lt_one.trans_le (hn H)).ne' hM.ne'] at hdeg
    have hdbl : log (2 * Module.finrank ℚ J) ≤ v + V/1024 := by
      rw [log_mul (by norm_num) hJ.ne']
      linarith only [log_two_lt_d9, hbase, hmLog, hdeg]
    have hsmall := levelWindow_T14 hv hV (mul_pos (by norm_num : (0:ℝ)<2) hJ)
      (d := 0) le_rfl hdbl (by linarith only [hv, hV₀])
    rw [add_zero, log_lt_iff_lt_exp (by positivity)] at hsmall
    have hnorm : log ((I.absNorm : ℝ) * M) =
        (Module.finrank ℚ B : ℝ) * log q + log M := by
      simp only [I, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Nat.cast_pow,
        log_mul (pow_pos hq _).ne' hM.ne', log_pow]
    rw [hnorm, ← exp_mul]
    calc
      _ ≤ (Module.finrank ℚ J : ℝ) * (2 * (1 + V)) := by
        apply mul_le_mul_of_nonneg_left _ hJ.le
        linarith only [hmod, hlogD, hlogMV]
      _ ≤ exp (V * (1/1000)) := by convert hsmall.le using 1 <;> ring_nf

/-- The analytic T1 bounds on the individual fields suffice for the simultaneous
pair at a single physical centre. The only size parameter is computed in the
base ray field before adjoining any of the additional roots of unity. -/
theorem localRay_exists_pair_of_T1 (B : Type) [Field B] [NumberField B] [Algebra B Ω]
    (q : ℕ) [NeZero q] {V : ℝ} (hV : 2^20 * (levelRaySize B q)^2 ≤ V)
    (counts : LevelRayTentEstimates B q V) :
    let H := localRayFixedField B q
    let bad := levelRayBad B q
    ∃ p ∈ levelRayWindow H V, ∃ r ∈ levelRayWindow H V, p ≠ r ∧
      Nat.gcd (p-1) (r-1) = Units.torsionOrder H ∧
      levelPredecessorWeight p ≤ 16*(20 + ∑ l ∈ bad, log (l:ℝ)/(l-1)) ∧
      levelPredecessorWeight r ≤ 16*(20 + ∑ l ∈ bad, log (l:ℝ)/(l-1)) := by
  let H := localRayFixedField B q
  let bad := levelRayBad B q
  let G := Units.torsionOrder H
  let T := G * ∏ i ∈ bad, i
  let v := levelRaySize B q
  have primes := levelRayBad_prime B q
  have Gpos : 0 < G := Units.torsionOrder_pos H
  have Tpos : 0 < T := Nat.mul_pos Gpos (prod_pos fun i hi ↦ (primes i hi).pos)
  have lT := log_nonneg (Nat.one_le_cast.mpr Tpos : (1:ℝ) ≤ T)
  have ldeg := log_nonneg (Nat.one_le_cast.mpr Module.finrank_pos : (1:ℝ) ≤ Module.finrank ℚ H)
  have lram (K : Type) [Field K] [NumberField K] :=
    log_nonneg (Nat.one_le_cast.mpr (levelRamProduct_pos K) : (1:ℝ) ≤ levelRamProduct K)
  have lrd := levelWindow_log_rootDiscr_nonneg H
  have hc : (0:ℝ) ≤ bad.card := Nat.cast_nonneg _
  have cal : v = 1 + bad.card + log (Module.finrank ℚ H) + log (rootDiscr H) +
      log (levelRamProduct H) + log T := rfl
  have hv : 1 ≤ v := by linarith only [cal, hc, lT, lrd, lram H, ldeg]
  have Vpos : (2:ℝ)^20 ≤ V := by nlinarith only [hV, hv, sq_nonneg (v-1)]
  apply localRay_exists_pair_of_rel_tents B q hV
  intro t ht
  let m := G * ∏ i ∈ t, i
  obtain ⟨hm_pos, ml, _⟩ := levelRay_testModulus_bounds B q (by linarith only [Vpos]) t ht
  let J := CyclotomicField m H
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr hm_pos
  obtain ⟨hdeg, hrd, hram⟩ := levelWindow_cyclotomic_field_bounds H m
  have hJ : (0:ℝ) < Module.finrank ℚ J := Nat.cast_pos.mpr Module.finrank_pos
  have hn := log_le_log hJ (Nat.cast_le.mpr hdeg)
  rw [Nat.cast_mul, log_mul (by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ H).ne') hm.ne'] at hn
  have hu := log_le_log (Nat.cast_pos.mpr (levelRamProduct_pos J) : (0:ℝ) < _)
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos (levelRamProduct_pos H) hm_pos) hram))
  rw [Nat.cast_mul, log_mul (by exact_mod_cast (levelRamProduct_pos H).ne') hm.ne'] at hu
  have hn' : log (Module.finrank ℚ J) ≤ v + V/1024 := by
    linarith only [cal, hc, lrd, lram H, hn, ml]
  apply levelWindow_T1_relative Vpos hJ (levelWindow_log_rootDiscr_nonneg J) (lram J) levelTentConstant_ge
    (levelWindow_T14 hv hV hJ (levelWindow_log_rootDiscr_nonneg J) hn' (by
      linarith only [cal, hc, lram H, ldeg, hrd, ml]))
    (levelWindow_T14 hv hV hJ (lram J) hn' (by
      linarith only [cal, hc, lrd, ldeg, hu, ml]))
    (counts t ht)

end New
