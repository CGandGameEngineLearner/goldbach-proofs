import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Shifts
import Conjectures.TwinPrimes.Bgp212VariationalCertificate.Contractions

theorem Conjectures.TwinPrimes.Bgp212VariationalCertificate : (by
  classical
  exact
    let δ : ℝ := 41 / 2500
    let ε : ℝ := 1 / 125
    let n : ℕ := 1
    let A (i : Fin (n + 1)) : ℝ := (i.val : ℝ) * (53 / 200) - 1 / 125
    let gap212Cap (m : ℕ) : ℝ :=
      if m = 0 then 0
        else if m = 1 then 777 / 5000
        else if m = 2 then 794 / 5000
        else if m = 3 then 875 / 5000
        else if m = 4 then 917 / 5000
        else if m = 5 then 953 / 5000
        else if m = 6 then 983 / 5000
        else if m = 7 then 1016 / 5000
        else if m = 8 then 1042 / 5000
        else if m = 9 then 1063 / 5000
        else 1081 / 5000
    let B (_ : Fin n) (m : ℕ) : ℝ := gap212Cap m
    let large (k : ℕ) (t : Fin k → ℝ) : Finset (Fin k) :=
      {i ∈ Finset.univ | δ < t i}
    let stratum (k : ℕ) (j : Fin n) : Set (Fin k → ℝ) :=
      {t | (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) ∧
        (∑ i, t i) ∈ Set.Ico (A j.castSucc + ε) (A j.succ + ε) ∧
        ∑ i ∈ large k t, t i ≤ B j (large k t).card}
    let T (k : ℕ) : Set (Fin k → ℝ) :=
      ⋃ j : Fin n, stratum k j
    let Iint (k : ℕ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
      ∫ t in T k, F t ^ 2
    let Jregion (m : ℕ) (j j' : Fin n) : Set ((Fin m → ℝ) × ℝ × ℝ) :=
      {q | (∑ i, q.1 i) ≤ max (A j.succ - ε) (A j'.succ - ε) ∧
        (∑ i, q.1 i) + q.2.1 ∈ Set.Icc (A j.castSucc + ε) (A j.succ + ε) ∧
        (∑ i, q.1 i) + q.2.2 ∈ Set.Icc (A j'.castSucc + ε) (A j'.succ + ε)}
    let Jint (m : ℕ) (F : (Fin (m + 1) → ℝ) → ℝ) : ℝ :=
      ∑ j : Fin n, ∑ j' : Fin n,
        ∫ q in Jregion m j j', F (Fin.snoc q.1 q.2.1) * F (Fin.snoc q.1 q.2.2)
    let Kregion (m : ℕ) (j j' : Fin n) : Set (Fin (m + 1) → ℝ) :=
      {t | max (A j.succ - ε) (A j'.succ - ε) < ∑ i, Fin.init t i ∧
        (∑ i, t i) ∈ Set.Icc (A j.castSucc + ε) (A j.succ + ε)}
    let Kint (m : ℕ) (F : (Fin (m + 1) → ℝ) → ℝ) : ℝ :=
      ∑ j : Fin n, ∑ j' : Fin n, ∫ t in Kregion m j j', F t ^ 2
    ∃ F : (Fin (44 + 1) → ℝ) → ℝ,
      (∀ (σ : Equiv.Perm (Fin (44 + 1))) (t : Fin (44 + 1) → ℝ), F (t ∘ σ) = F t) ∧
      MeasureTheory.MemLp F 2 (MeasureTheory.volume.restrict (T (44 + 1))) ∧
      (∀ t, t ∉ T (44 + 1) → F t = 0) ∧
      0 < Iint (44 + 1) F ∧
      Iint (44 + 1) F < (44 + 1 : ℝ) * (1 - 0) * Jint 44 F - (44 + 1 : ℝ) * 0 * Kint 44 F) := by
  exact Bgp212.C3.frozen_of_eight Bgp212.UV.XC.cells_verified
