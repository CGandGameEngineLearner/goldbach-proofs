import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

private noncomputable def sufMin (n : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) (f n) (fun k acc => min (f (n - (k + 1))) acc) (n - i)

private lemma sufMin_n (n : ℕ) (f : ℕ → ℝ) : sufMin n f n = f n := by
  simp [sufMin]

private lemma sufMin_step (n : ℕ) (f : ℕ → ℝ) {i : ℕ} (hi : i < n) :
    sufMin n f i = min (f i) (sufMin n f (i + 1)) := by
  unfold sufMin
  have hsub : n - i = (n - (i + 1)) + 1 := by omega
  have hidx : n - ((n - (i + 1)) + 1) = i := by omega
  rw [hsub]
  dsimp only
  rw [hidx]

private lemma sufMin_le (n : ℕ) (f : ℕ → ℝ) :
    ∀ k : ℕ, ∀ i : ℕ, i ≤ n → n - i = k → ∀ j ∈ Finset.Icc i n, sufMin n f i ≤ f j
  | 0, i, hle, hk, j, hj => by
    have hij : i ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have heq : i = n := by omega
    have hj' : j = n := by omega
    subst heq; subst hj'; rw [sufMin_n]
  | k + 1, i, hle, hk, j, hj => by
    have hi : i < n := by omega
    rw [sufMin_step n f hi]
    have hij : i ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    by_cases hji : j = i
    · subst hji; exact min_le_left _ _
    · have h1 : i + 1 ≤ j := by omega
      exact (min_le_right _ _).trans
        (sufMin_le n f k (i + 1) (by omega) (by omega) j (Finset.mem_Icc.mpr ⟨h1, hjn⟩))

private lemma sufMin_attains (n : ℕ) (f : ℕ → ℝ) :
    ∀ m : ℕ, ∀ r : ℕ, r ≤ n → n - r = m → ∃ j ∈ Finset.Icc r n, sufMin n f r = f j
  | 0, r, hrle, hr => by
    have heq : r = n := by omega
    subst heq
    exact ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, sufMin_n r f⟩
  | m + 1, r, hrle, hr => by
    have hrn : r < n := by omega
    rw [sufMin_step n f hrn]
    rcases min_cases (f r) (sufMin n f (r + 1)) with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, hrle⟩, h1⟩
    · obtain ⟨j, hj, hfj⟩ := sufMin_attains n f m (r + 1) (by omega) (by omega)
      have hj' := Finset.mem_Icc.mp hj
      exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩, h2.trans hfj⟩

private lemma sufMin_eq_of_min (n : ℕ) (f : ℕ → ℝ) {i : ℕ} (hi : i < n)
    (hmin : ∀ j ∈ Finset.Icc i n, f i ≤ f j) : sufMin n f i = f i := by
  rw [sufMin_step n f hi]
  apply min_eq_left
  obtain ⟨j, hj, hfj⟩ := sufMin_attains n f (n - (i + 1)) (i + 1) (by omega) rfl
  rw [hfj]
  have hj' := Finset.mem_Icc.mp hj
  exact hmin j (Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩)

theorem Conjectures.Collatz.PeakSuffix : (by
  classical
  exact (∀ n : ℕ, ∀ f : ℕ → ℝ, ∀ b : ℝ, 0 ≤ b → (∀ i < n, f (i + 1) - f i ≤ b) → let s := (Finset.range n).filter (fun i => ∀ j ∈ Finset.Icc i n, f i ≤ f j); f n - f 0 ≤ b * (s.card : ℝ))) := by
  intro n f b hb hstep
  dsimp only
  have htel : ∀ k : ℕ, k ≤ n →
      sufMin n f k - sufMin n f 0 ≤
        b * (((Finset.range k).filter (fun i => ∀ j ∈ Finset.Icc i n, f i ≤ f j)).card : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (Finset.range 0).filter (fun i => ∀ j ∈ Finset.Icc i n, f i ≤ f j) = ∅ := by simp
      rw [h0]; simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hkn : k < n := by omega
      have hnotmem : k ∉ (Finset.range k).filter (fun i => ∀ j ∈ Finset.Icc i n, f i ≤ f j) := by simp
      have hfins : (Finset.range (k + 1)).filter (fun i => ∀ j ∈ Finset.Icc i n, f i ≤ f j) =
          if (∀ j ∈ Finset.Icc k n, f k ≤ f j) then
            insert k ((Finset.range k).filter (fun i => ∀ j ∈ Finset.Icc i n, f i ≤ f j))
          else (Finset.range k).filter (fun i => ∀ j ∈ Finset.Icc i n, f i ≤ f j) := by
        rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hmin : ∀ j ∈ Finset.Icc k n, f k ≤ f j
      · rw [hfins, if_pos hmin, Finset.card_insert_of_notMem hnotmem, Nat.cast_add, Nat.cast_one]
        have hu1 : sufMin n f k = f k := sufMin_eq_of_min n f hkn hmin
        have hu2 : sufMin n f (k + 1) ≤ f (k + 1) :=
          sufMin_le n f (n - (k + 1)) (k + 1) (by omega) rfl (k + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have hs := hstep k hkn
        linarith
      · rw [hfins, if_neg hmin]
        have hlt : sufMin n f (k + 1) ≤ f k := by
          have hex : ∃ j ∈ Finset.Icc k n, f j < f k := by
            by_contra hall
            apply hmin
            intro j hj
            by_contra hlt'
            exact hall ⟨j, hj, lt_of_not_ge hlt'⟩
          obtain ⟨j, hj, hfj⟩ := hex
          have hj' := Finset.mem_Icc.mp hj
          have hjk : k + 1 ≤ j := by
            by_contra hle
            have heq : j = k := by omega
            subst heq; linarith
          exact (sufMin_le n f (n - (k + 1)) (k + 1) (by omega) rfl j (Finset.mem_Icc.mpr ⟨hjk, hj'.2⟩)).trans hfj.le
        have heq : sufMin n f k = sufMin n f (k + 1) := by
          rw [sufMin_step n f hkn, min_eq_right hlt]
        linarith
  have hfull := htel n le_rfl
  rw [sufMin_n] at hfull
  have hu0 : sufMin n f 0 ≤ f 0 :=
    sufMin_le n f n 0 (Nat.zero_le n) (Nat.sub_zero n) 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩)
  linarith
