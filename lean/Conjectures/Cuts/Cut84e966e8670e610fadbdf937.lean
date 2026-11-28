import Mathlib
import Conjectures.Goldbach.DynExceptionEnergy

-- child 1 zh: 对每个偶数目标，证明平方根加数的实际加权主弧系数至少为 c√X 乘截断奇异级数。
-- child 1 en: Bound the actual weighted major-arc coefficient for the square-root summand band below by c times sqrt X times the truncated singular series.
-- child 2 zh: 对每个长度由 13/225 指数确定的闭窗，证明同一实际加权计数与主弧系数之差的平方和不超过 C(W+1)X^(1−δ)。
-- child 2 en: In every closed window at exponent 13/225, bound the squared error between the same weighted count and its major-arc coefficient by C(W+1)X^(1−δ).

theorem Conjectures.Cuts.Cut84e966e8670e610fadbdf937
    (majorEstimate :
      let Q := fun X : ℕ => (Nat.log 2 (X + 2)) ^ 2
      let P := fun X : ℕ => (Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).filter Nat.Prime
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S := fun (s : Finset ℕ) (t : ℝ) => ∑ p ∈ s, (Real.log (p : ℝ) : ℂ) * E ((p : ℝ) * t)
      let arcs := fun X : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q X ∧ a ≤ q ∧
        Nat.Coprime a q ∧ |t - (a : ℝ) / q| ≤ (Q X : ℝ) / ((q : ℝ) * X)}
      let major := fun X n : ℕ => (intervalIntegral ((arcs X).indicator (fun t =>
        S (P X) t * S ((Finset.range (2 * X + 1)).filter Nat.Prime) t * E (-(n : ℝ) * t)))
        (0 : ℝ) 1 MeasureTheory.volume).re
      let series := fun X n : ℕ => 2 * ∏ k ∈ (Finset.range (Q X - 2)).filter (fun k => Nat.Prime (k + 3)),
        if k + 3 ∣ n then ((k : ℝ) + 3) / ((k : ℝ) + 2) else 1 - 1 / ((k : ℝ) + 2) ^ 2
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ n ∈ Finset.Icc X (2 * X), Even n →
        c * Real.sqrt X * series X n ≤ major X n)
    (windowError :
      let Q := fun X : ℕ => (Nat.log 2 (X + 2)) ^ 2
      let P := fun X : ℕ => (Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).filter Nat.Prime
      let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      let S := fun (s : Finset ℕ) (t : ℝ) => ∑ p ∈ s, (Real.log (p : ℝ) : ℂ) * E ((p : ℝ) * t)
      let arcs := fun X : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q X ∧ a ≤ q ∧
        Nat.Coprime a q ∧ |t - (a : ℝ) / q| ≤ (Q X : ℝ) / ((q : ℝ) * X)}
      let major := fun X n : ℕ => (intervalIntegral ((arcs X).indicator (fun t =>
        S (P X) t * S ((Finset.range (2 * X + 1)).filter Nat.Prime) t * E (-(n : ℝ) * t)))
        (0 : ℝ) 1 MeasureTheory.volume).re
      let W := fun y : ℕ => Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225))
      let weighted := fun X n : ℕ => ∑ p ∈ (P X).filter (fun p => p ≤ n ∧ Nat.Prime (n - p)),
        Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ)
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ X₁ : ℕ, ∀ X ≥ X₁, ∀ y : ℕ,
        X ≤ y → y + W y ≤ 2 * X →
        (∑ n ∈ (Finset.Icc y (y + W y)).filter Even, (weighted X n - major X n) ^ 2) ≤
          C * ((W y : ℝ) + 1) * (X : ℝ) ^ (1 - δ)) :
    (let W := fun y : ℕ => Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225)); let P := fun X : ℕ => (Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).filter Nat.Prime; let R := fun (X n : ℕ) => ((P X).filter (fun p => p ≤ n ∧ Nat.Prime (n-p))).card; ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ y : ℕ, X ≤ y → y + W y ≤ 2 * X → (((Finset.Icc y (y + W y)).filter (fun n => Even n ∧ R X n = 0)).card : ℝ) ≤ C * ((W y : ℝ) + 1) * (X : ℝ) ^ (-δ)) := by
  let Q := fun X : ℕ => (Nat.log 2 (X + 2)) ^ 2
  let P := fun X : ℕ => (Finset.Icc (Nat.sqrt X) (2 * Nat.sqrt X)).filter Nat.Prime
  let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let S := fun (s : Finset ℕ) (t : ℝ) => ∑ p ∈ s, (Real.log (p : ℝ) : ℂ) * E ((p : ℝ) * t)
  let arcs := fun X : ℕ => {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q X ∧ a ≤ q ∧
    Nat.Coprime a q ∧ |t - (a : ℝ) / q| ≤ (Q X : ℝ) / ((q : ℝ) * X)}
  let major := fun X n : ℕ => (intervalIntegral ((arcs X).indicator (fun t =>
    S (P X) t * S ((Finset.range (2 * X + 1)).filter Nat.Prime) t * E (-(n : ℝ) * t)))
    (0 : ℝ) 1 MeasureTheory.volume).re
  let W := fun y : ℕ => Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225))
  let pairs := fun X n : ℕ => (P X).filter (fun p => p ≤ n ∧ Nat.Prime (n - p))
  let weighted := fun X n : ℕ => ∑ p ∈ pairs X n, Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ)
  let baseFactor := fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2) ^ 2
  let localFactor := fun k n : ℕ =>
    if k + 3 ∣ n then ((k : ℝ) + 3) / ((k : ℝ) + 2) else baseFactor k
  let primeIndices := fun X : ℕ => (Finset.range (Q X - 2)).filter (fun k => Nat.Prime (k + 3))
  let series := fun X n : ℕ => 2 * ∏ k ∈ primeIndices X, localFactor k n
  have base_nonneg (k : ℕ) : 0 ≤ baseFactor k := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    dsimp [baseFactor]
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (k : ℝ)]
  have base_le_one (k : ℕ) : baseFactor k ≤ 1 := by
    exact sub_le_self _ (by positivity)
  have telescope (m : ℕ) : (∏ k ∈ Finset.range m, baseFactor k) =
      ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1)) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      dsimp [baseFactor]
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      field_simp (disch := positivity) <;> ring
  have series_floor (X n : ℕ) : 1 ≤ series X n := by
    let m := Q X - 2
    have telescoped_floor : (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.range m, baseFactor k := by
      rw [telescope, le_div_iff₀ (by positivity)]
      linarith
    have sieve_floor : (∏ k ∈ Finset.range m, baseFactor k) ≤
        ∏ k ∈ primeIndices X, baseFactor k :=
      Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.filter_subset _ _)
        (fun k _ => base_nonneg k) (fun k _ _ => base_le_one k)
    have factors_floor : (∏ k ∈ primeIndices X, baseFactor k) ≤
        ∏ k ∈ primeIndices X, localFactor k n := by
      apply Finset.prod_le_prod₀ (fun k _ => base_nonneg k)
      intro k _
      dsimp only [localFactor]
      split
      · refine (base_le_one k).trans ?_
        rw [le_div_iff₀ (by positivity)]
        linarith
      · exact le_rfl
    have h := telescoped_floor.trans (sieve_floor.trans factors_floor)
    dsimp only [series]
    linarith
  obtain ⟨c, hc, X₀, hmajor⟩ := majorEstimate
  obtain ⟨C, δ, hC, hδ, X₁, herror⟩ := windowError
  refine ⟨C / c ^ 2, δ, by positivity, hδ, max 1 (max X₀ X₁), ?_⟩
  intro X hX y hy hyEnd
  have hXmin : 1 ≤ X := (le_max_left 1 (max X₀ X₁)).trans hX
  have hX₀ : X₀ ≤ X := (le_max_left X₀ X₁).trans ((le_max_right 1 _).trans hX)
  have hX₁ : X₁ ≤ X := (le_max_right X₀ X₁).trans ((le_max_right 1 _).trans hX)
  have hXpos : 0 < X := by omega
  have hx : (0 : ℝ) < X := by exact_mod_cast hXpos
  have hlower : 0 < c * Real.sqrt X := by positivity
  let window := (Finset.Icc y (y + W y)).filter Even
  let missed := (Finset.Icc y (y + W y)).filter (fun n => Even n ∧ (pairs X n).card = 0)
  have hmain : ∀ n ∈ window, c * Real.sqrt X ≤ major X n := by
    intro n hn
    obtain ⟨hnIn, hnEven⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnStart, hnEnd⟩ := Finset.mem_Icc.mp hnIn
    have hmajorN : c * Real.sqrt X * series X n ≤ major X n :=
      hmajor X hX₀ n (Finset.mem_Icc.mpr ⟨hy.trans hnStart, hnEnd.trans hyEnd⟩) hnEven
    calc
      _ = c * Real.sqrt X * 1 := (mul_one _).symm
      _ ≤ c * Real.sqrt X * series X n := mul_le_mul_of_nonneg_left (series_floor X n) hlower.le
      _ ≤ _ := hmajorN
  have hsubset : missed ⊆ window.filter (fun n => weighted X n = 0) := by
    intro n hn
    obtain ⟨hnIn, hnEven, hnMiss⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnIn, hnEven⟩, ?_⟩
    dsimp only [weighted]
    rw [Finset.card_eq_zero.mp hnMiss, Finset.sum_empty]
  have hscale : (X : ℝ) ^ (1 - δ) = (X : ℝ) ^ (-δ) * X := by
    calc
      (X : ℝ) ^ (1 - δ) = (X : ℝ) ^ (-δ + 1) := by congr 1 <;> ring
      _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
  change (missed.card : ℝ) ≤ C / c ^ 2 * ((W y : ℝ) + 1) * (X : ℝ) ^ (-δ)
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hlower)).mp
  calc
    (missed.card : ℝ) * (c * Real.sqrt X) ^ 2 ≤
        ((window.filter (fun n => weighted X n = 0)).card : ℝ) * (c * Real.sqrt X) ^ 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsubset) (sq_nonneg _)
    _ ≤ ∑ n ∈ window, (weighted X n - major X n) ^ 2 :=
      Conjectures.Goldbach.DynExceptionEnergy window (weighted X) (major X) (c * Real.sqrt X) hlower hmain
    _ ≤ C * ((W y : ℝ) + 1) * (X : ℝ) ^ (1 - δ) := herror X hX₁ y hy hyEnd
    _ = _ := by
      rw [hscale, mul_pow, Real.sq_sqrt hx.le]
      field_simp (disch := positivity) <;> ring
