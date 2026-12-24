import Conjectures.LonelyRunner.WaveFourBinomialSieveAssembly

/- Uses the accepted WaveFourBinomialSieveAssembly, @thecats-jfm,
   commit c903caf5a30298b525d2e6dff138345f96d2ad7c, CI job_cad433241757a788dd34c308.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c903caf5a30298b525d2e6dff138345f96d2ad7c -/
theorem Conjectures.LonelyRunner.WaveFiveLosslessFloorAssembly : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  let PrimIntLRC : ℕ → Prop := fun M =>
    ∀ w : Fin (M - 1) → ℕ, StrictMono w → (∀ k : Fin (M - 1), 0 < w k) →
      Finset.univ.gcd w = 1 →
      ∃ t : ℝ, 0 < t ∧ ∀ k : Fin (M - 1), 1 / (M : ℝ) ≤ ρ ((w k : ℝ) * t)
  let SmallCounts : Prop := ∀ M : ℕ, 2 ≤ M → M ≤ 7 → PrimIntLRC M
  let BohmanPeng : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ (n : ℕ), n₀ ≤ n →
        let N : ℕ := n + 1
        ∀ w : Fin n → ℕ, StrictMono w → (∀ j : Fin n, 0 < w j) →
          (∀ j : Fin n,
            (w j : ℝ) ≤ 2 * (N : ℝ) - Real.exp (C * (Real.log (Real.log (N : ℝ))) ^ 2)) →
          ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)
  let TightCoreW3 (n : ℕ) (w : Fin n → ℕ) : Prop :=
    let N : ℕ := n + 1
    let H : ℕ := 2 * n ^ 4
    StrictMono w ∧ (∀ j : Fin n, 0 < w j) ∧
    Finset.univ.gcd w = 1 ∧
    (∃ i j : Fin n, i.val + 1 = j.val ∧ w j < 2 * w i) ∧
    (∀ D : ℕ, 2 ≤ D → D ≤ 2 * N → (∀ j : Fin n, w j % D ≠ 0) →
      N < D ∧ ∀ b : ℕ, 0 < b → b < D → Nat.Coprime b D →
        ∃ j : Fin n, w j % D = b ∨ w j % D = D - b) ∧
    (∀ (p a : ℕ) (last : Fin n),
      (∀ j : Fin n, j ≤ last) →
      p.Prime → N < p → p < 2 * N →
      (∀ j : Fin n, w j % p ≠ 0) →
      (a * w last) % p = 1 →
      let m : ℕ := if 2 * p ≤ 3 * N then 2 else 3
      ∃ j : Fin n, j ≠ last ∧ ρ ((a : ℝ) * (w j : ℝ) / (p : ℝ)) < (m : ℝ) / (p : ℝ)) ∧
    (∀ (p : ℕ) (last : Fin n),
      (∀ j : Fin n, j ≤ last) → p.Prime → p < 2 * N → p - N / 2 ≤ w last) ∧
    (∀ (first last : Fin n),
      (∀ j : Fin n, first ≤ j) → (∀ j : Fin n, j ≤ last) →
      w last ≤ 2 * N - 2 → w first = 1) ∧
    (let V : Submodule ℚ (Fin n → ℚ) :=
      Submodule.span ℚ {y : Fin n → ℚ | ∃ z : Fin n → ℤ,
        (∀ j : Fin n, (z j).natAbs ≤ H) ∧
        (∑ j : Fin n, z j * (w j : ℤ)) = 0 ∧
        ∀ j : Fin n, y j = (z j : ℚ)}
     Module.finrank ℚ V = n - 1) ∧
    (∀ j : Fin n, w j ≤ (2 * n ^ 5) ^ (n - 1))
  let TightCoreW4 (n : ℕ) (w : Fin n → ℕ) : Prop :=
    let N : ℕ := n + 1
    TightCoreW3 n w ∧
    (∑ T ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty, T.gcd w) ≤
      (Nat.choose N 2) ^ (n - 1) ∧
    (∀ (prev last : Fin n), prev.val + 1 = last.val → (∀ j : Fin n, j ≤ last) →
      w last < n * w prev) ∧
    (∀ (k : ℕ) (k_prev : Fin n), 1 ≤ k → k < n → n ≤ 2 * k → k_prev.val + 1 = k →
      (((n : ℝ) - (k : ℝ)) * (2 * (k : ℝ) - (n : ℝ) + 1)) /
        (((k : ℝ) + 1) * (N : ℝ) * (w k_prev : ℝ)) ≤
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j : Fin n => k ≤ j.val),
        (1 : ℝ) / (w j : ℝ)) ∧
    (∀ (k : ℕ) (k_prev : Fin n), 1 ≤ k → k < n → k_prev.val + 1 = k →
      2 * (n - k) *
        ((Finset.univ : Finset (Fin n)).filter (fun j : Fin n => k ≤ j.val)).gcd w <
        (k + 1) * N * w k_prev) ∧
    (∀ (S : Finset (Fin n)) (g : ℕ), S.Nonempty → S ≠ Finset.univ → 2 ≤ g →
      (∀ j : Fin n, j ∉ S → g ∣ w j) →
      g ≤ ∑ i ∈ S, Nat.gcd g (w i) * ((2 * (g / Nat.gcd g (w i)) + n) / N)) ∧
    (48 ≤ N → ∃ i j : Fin n, i.val + 1 = j.val ∧ 10 * w j < 19 * w i)
  let B1Real : Prop :=
    ∀ (n : ℕ), 2 ≤ n → ∀ w : Fin n → ℕ, TightCoreW4 n w →
      ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / ((n + 1 : ℕ) : ℝ) ≤ ρ ((w j : ℝ) * t)
  let Wave3B1 : Prop :=
    ∀ (n : ℕ), 2 ≤ n → ∀ w : Fin n → ℕ, TightCoreW3 n w →
      ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / ((n + 1 : ℕ) : ℝ) ≤ ρ ((w j : ℝ) * t)
  let FullLRC : Prop :=
    ∀ (N : ℕ), 2 ≤ N → ∀ v : Fin N → ℝ, Function.Injective v →
      ∀ i : Fin N, ∃ t : ℝ, 0 < t ∧
        ∀ j : Fin N, j ≠ i → 1 / (N : ℝ) ≤ ρ ((v j - v i) * t)
  exact
    (SmallCounts →
      (∀ (n : ℕ), 7 ≤ n → ∀ w : Fin n → ℕ, TightCoreW4 n w →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / ((n + 1 : ℕ) : ℝ) ≤ ρ ((w j : ℝ) * t)) →
      (FullLRC ∧ Wave3B1 ∧ B1Real)) ∧
    (SmallCounts → BohmanPeng →
      ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 16 ≤ n₀ ∧
        ((∀ (n : ℕ), 7 ≤ n → ∀ w : Fin n → ℕ, TightCoreW4 n w →
           (n₀ ≤ n → ∀ last : Fin n, (∀ j : Fin n, j ≤ last) →
             2 * ((n + 1 : ℕ) : ℝ) - Real.exp (C * (Real.log (Real.log ((n + 1 : ℕ) : ℝ))) ^ 2) <
               (w last : ℝ)) →
           ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / ((n + 1 : ℕ) : ℝ) ≤ ρ ((w j : ℝ) * t)) →
         (FullLRC ∧ Wave3B1 ∧ B1Real)))) := by
  classical
  intro ρ PrimIntLRC SmallCounts BohmanPeng TightCoreW3 TightCoreW4 B1Real Wave3B1 FullLRC
  have lift : B1Real → FullLRC ∧ Wave3B1 :=
    Conjectures.LonelyRunner.WaveFourBinomialSieveAssembly.1
  have small (hs : SmallCounts) (n : ℕ) (hn : 2 ≤ n) (hn' : n < 7)
      (w : Fin n → ℕ) (hw : TightCoreW4 n w) :
      ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / ((n+1:ℕ):ℝ) ≤ ρ ((w j:ℝ)*t) :=
    hs (n+1) (by omega) (by omega) w hw.1.1 hw.1.2.1 hw.1.2.2.1
  constructor
  · intro hs hbig
    have hB : B1Real := by
      intro n hn w hw
      by_cases hb : 7 ≤ n
      · exact hbig n hb w hw
      · exact small hs n hn (by omega) w hw
    exact ⟨(lift hB).1,(lift hB).2,hB⟩
  · intro hs hBP
    obtain ⟨C,hC,n₀,hn₀,hBP⟩ := hBP
    refine ⟨C,hC,n₀,hn₀,fun hbig => ?_⟩
    have hB : B1Real := by
      intro n hn w hw
      by_cases hn7 : 7 ≤ n
      · by_cases hnn : n₀ ≤ n
        · let last : Fin n := ⟨n-1,by omega⟩
          have hlast (j : Fin n) : j ≤ last := by
            change j.val ≤ n-1
            have := j.isLt
            omega
          by_cases hlo : (w last : ℝ) ≤
              2*((n+1:ℕ):ℝ) - Real.exp (C*(Real.log (Real.log ((n+1:ℕ):ℝ)))^2)
          · apply hBP n hnn w hw.1.1 hw.1.2.1
            intro j
            exact (Nat.cast_le.mpr (hw.1.1.monotone (hlast j))).trans hlo
          · apply hbig n hn7 w hw
            intro _ l hl
            have he : l = last := le_antisymm (hlast l) (hl last)
            simpa only [he] using lt_of_not_ge hlo
        · exact hbig n hn7 w hw (fun h => (hnn h).elim)
      · exact small hs n hn (by omega) w hw
    exact ⟨(lift hB).1,(lift hB).2,hB⟩
