import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

private lemma two_pow_two_mul_mod3 (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

private lemma pow_mod3_shift2 (k r z : ℕ) :
    2 ^ (2 * k + r) * z % 3 = 2 ^ r * (z % 3) % 3 := by
  rw [pow_add, Nat.mul_mod, Nat.mul_mod (2 ^ (2 * k)), two_pow_two_mul_mod3, one_mul,
    Nat.mod_mod, Nat.mul_mod (2 ^ r), Nat.mod_mod]

private lemma two_pow_six_mul_mod9 (k : ℕ) : 2 ^ (6 * k) % 9 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
    decide

private lemma pow_mod9_shift6 (k r z : ℕ) :
    2 ^ (6 * k + r) * z % 9 = 2 ^ r * (z % 9) % 9 := by
  rw [pow_add, Nat.mul_mod, Nat.mul_mod (2 ^ (6 * k)), two_pow_six_mul_mod9, one_mul,
    Nat.mod_mod, Nat.mul_mod (2 ^ r), Nat.mod_mod]

private lemma pow_mod3_shift6 (k r z : ℕ) :
    2 ^ (6 * k + r) * z % 3 = 2 ^ r * (z % 9) % 3 := by
  have h := pow_mod9_shift6 k r z
  omega

private lemma rank_strict_mono (P : ℕ → Prop) [DecidablePred P] {b1 b2 : ℕ}
    (hlt : b1 < b2) (hb2 : P b2) :
    ((Finset.Icc 1 b1).filter P).card < ((Finset.Icc 1 b2).filter P).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
  · intro heq
    have hmem : b2 ∈ (Finset.Icc 1 b2).filter P := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, le_refl _⟩, hb2⟩
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
    omega

private lemma rank_unique (P : ℕ → Prop) [DecidablePred P] {b1 b2 : ℕ}
    (hb1 : P b1) (hb2 : P b2)
    (heq : ((Finset.Icc 1 b1).filter P).card = ((Finset.Icc 1 b2).filter P).card) :
    b1 = b2 := by
  rcases lt_trichotomy b1 b2 with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (rank_strict_mono P hlt hb2))
  · rfl
  · exact absurd heq.symm (ne_of_lt (rank_strict_mono P hgt hb1))

private lemma card_blocks_mod3 (z k : ℕ) (hz : z % 3 ≠ 0) :
    ((Finset.Icc 1 (2 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1))).card = k := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (2 * (k + 1)) =
        Finset.Icc 1 (2 * k) ∪ {2 * k + 1, 2 * k + 2} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint ((Finset.Icc 1 (2 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
        (({2 * k + 1, 2 * k + 2} : Finset ℕ).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih]
    have hlt : z % 3 < 3 := Nat.mod_lt z (by decide)
    interval_cases hzr : z % 3
    · exfalso; omega
    · have hf : ({2 * k + 1, 2 * k + 2} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {2 * k + 2} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rw [pow_mod3_shift2 k 1 z, hzr] at hx; simp at hx
          · rfl
        · rintro rfl; refine ⟨Or.inr rfl, by omega, ?_, Or.inl trivial⟩; rw [pow_mod3_shift2 k 2 z, hzr]; decide
      rw [hf, Finset.card_singleton]
    · have hf : ({2 * k + 1, 2 * k + 2} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {2 * k + 1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · rw [pow_mod3_shift2 k 2 z, hzr] at hx; simp at hx
        · rintro rfl; refine ⟨Or.inl rfl, by omega, ?_, Or.inl trivial⟩; rw [pow_mod3_shift2 k 1 z, hzr]; decide
      rw [hf, Finset.card_singleton]

private lemma pair_offsets_mod9 (z : ℕ) (hz : z % 3 ≠ 0) :
    ∃ r1 r2 : ℕ, 1 ≤ r1 ∧ r1 < r2 ∧ r1 ≤ 4 ∧ 3 ≤ r2 ∧ r2 ≤ 6 ∧
      ∀ k h : ℕ, 0 < h →
        ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) =
        {6 * k + r1, 6 * k + r2} := by
  classical
  have hlt : z % 9 < 9 := Nat.mod_lt z (by decide)
  have hA : ∀ k h r : ℕ, 0 < h →
      ((0 < 6 * k + r ∧ 2 ^ (6 * k + r) * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ (6 * k + r) * z % 9 ≠ 1)) ↔
       (0 < 6 * k + r ∧ 2 ^ r * (z % 9) % 3 = 1 ∧ 2 ^ r * (z % 9) % 9 ≠ 1)) := by
    intro k h r hh
    rw [pow_mod3_shift6 k r z, pow_mod9_shift6 k r z]
    have hne : h ≠ 0 := by omega
    simp [hne]
  interval_cases hzr : z % 9
  · exfalso; omega
  · refine ⟨2, 4, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)
  · refine ⟨1, 3, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)
  · exfalso; omega
  · refine ⟨2, 6, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)
  · refine ⟨3, 5, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)
  · exfalso; omega
  · refine ⟨4, 6, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)
  · refine ⟨1, 5, by omega, by omega, by omega, by omega, by omega, fun k h hh => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k h _ hh] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k h _ hh]; simp)

private lemma card_blocks_mod9 (z h k : ℕ) (hz : z % 3 ≠ 0) (hh : 0 < h) :
    ((Finset.Icc 1 (6 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1))).card = 2 * k := by
  classical
  obtain ⟨r1, r2, hr1, hr12, _, _, _, hblk⟩ := pair_offsets_mod9 z hz
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (6 * (k + 1)) =
        Finset.Icc 1 (6 * k) ∪ {6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint ((Finset.Icc 1 (6 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
        (({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih, hblk k h hh,
      Finset.card_pair (by omega)]
    omega

theorem Conjectures.Collatz.GapRank : (by
  classical
  exact (let A : ℕ → ℕ → ℕ → Prop := fun h z b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1); let R : ℕ → ℕ → ℕ → ℕ := fun h z b => ((Finset.Icc 1 b).filter (A h z)).card; ∀ h z j : ℕ, z % 3 ≠ 0 → 0 < j → (∃! b : ℕ, A h z b ∧ R h z b = j) ∧ (∀ b : ℕ, A h z b → R h z b = j → ((h = 0 → 2 * j ≤ b + 1 ∧ b ≤ 2 * j) ∧ (0 < h → 3 * j ≤ b + 3 ∧ b ≤ 3 * j + 1))))) := by
  classical
  dsimp only
  intro h z j hz hj
  suffices hex : ∃ b0 : ℕ,
      (0 < b0 ∧ 2 ^ b0 * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b0 * z % 9 ≠ 1)) ∧
      ((Finset.Icc 1 b0).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1))).card = j ∧
      (h = 0 → 2 * j ≤ b0 + 1 ∧ b0 ≤ 2 * j) ∧
      (0 < h → 3 * j ≤ b0 + 3 ∧ b0 ≤ 3 * j + 1) by
    obtain ⟨b0, hA0, hR0, hbd0, hbd1⟩ := hex
    refine ⟨⟨b0, ⟨hA0, hR0⟩, fun b ⟨hAb, hRb⟩ => rank_unique _ hAb hA0 (hRb.trans hR0.symm)⟩, ?_⟩
    intro b hAb hRb
    have hb : b = b0 := rank_unique _ hAb hA0 (hRb.trans hR0.symm)
    subst hb
    exact ⟨hbd0, hbd1⟩
  by_cases hh0 : h = 0
  · subst hh0
    have hlt : z % 3 < 3 := Nat.mod_lt z (by decide)
    interval_cases hzr : z % 3
    · exfalso; omega
    · refine ⟨2 * j, ?_, card_blocks_mod3 z j (by omega), fun _ => by omega, fun h0 => by omega⟩
      refine ⟨by omega, ?_, Or.inl rfl⟩
      have := pow_mod3_shift2 j 0 z
      simpa [hzr] using this
    · set k : ℕ := j - 1
      have hj_eq : j = k + 1 := by omega
      refine ⟨2 * k + 1, ?_, ?_, fun _ => by omega, fun h0 => by omega⟩
      · refine ⟨by omega, ?_, Or.inl rfl⟩
        have := pow_mod3_shift2 k 1 z
        simpa [hzr] using this
      · have hsplit : Finset.Icc 1 (2 * k + 1) = Finset.Icc 1 (2 * k) ∪ {2 * k + 1} := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
          omega
        have hdisj : Disjoint ((Finset.Icc 1 (2 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
            (({2 * k + 1} : Finset ℕ).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton] at hx1 hx2
          omega
        have hsing : ({2 * k + 1} : Finset ℕ).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (0 = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {2 * k + 1} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · exact fun hx => hx.1
          · rintro rfl
            refine ⟨rfl, by omega, ?_, Or.inl trivial⟩
            have := pow_mod3_shift2 k 1 z
            simpa [hzr] using this
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
          card_blocks_mod3 z k (by omega), hsing, Finset.card_singleton, hj_eq]
  · have hh : 0 < h := by omega
    obtain ⟨r1, r2, hr1, hr12, hr1_le, hr2_ge, hr2_le, hblk⟩ := pair_offsets_mod9 z hz
    by_cases hodd : j % 2 = 1
    · set k : ℕ := (j - 1) / 2
      have hj_eq : j = 2 * k + 1 := by omega
      have hmem1 : 6 * k + r1 ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) := by
        rw [hblk k h hh]; simp
      have hA1 : 0 < 6 * k + r1 ∧ 2 ^ (6 * k + r1) * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ (6 * k + r1) * z % 9 ≠ 1) :=
        (Finset.mem_filter.mp hmem1).2
      refine ⟨6 * k + r1, hA1, ?_, fun h0 => by omega, fun _ => by omega⟩
      have hsplit : Finset.Icc 1 (6 * k + r1) = Finset.Icc 1 (6 * k) ∪ Finset.Icc (6 * k + 1) (6 * k + r1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint ((Finset.Icc 1 (6 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
          ((Finset.Icc (6 * k + 1) (6 * k + r1)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
        omega
      have htail : (Finset.Icc (6 * k + 1) (6 * k + r1)).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {6 * k + r1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hAx⟩
          have hx6 : x ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
              (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) := by
            rw [Finset.mem_filter]
            refine ⟨?_, hAx⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          rw [hblk k h hh] at hx6
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx6
          omega
        · rintro rfl
          exact ⟨⟨by omega, le_refl _⟩, hA1⟩
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
        card_blocks_mod9 z h k hz hh, htail, Finset.card_singleton, hj_eq]
    · set k : ℕ := (j - 2) / 2
      have hj_eq : j = 2 * k + 2 := by omega
      have hmem1 : 6 * k + r1 ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) := by
        rw [hblk k h hh]; simp
      have hmem2 : 6 * k + r2 ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) := by
        rw [hblk k h hh]; simp
      have hA1 : 0 < 6 * k + r1 ∧ 2 ^ (6 * k + r1) * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ (6 * k + r1) * z % 9 ≠ 1) :=
        (Finset.mem_filter.mp hmem1).2
      have hA2 : 0 < 6 * k + r2 ∧ 2 ^ (6 * k + r2) * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ (6 * k + r2) * z % 9 ≠ 1) :=
        (Finset.mem_filter.mp hmem2).2
      refine ⟨6 * k + r2, hA2, ?_, fun h0 => by omega, fun _ => by omega⟩
      have hsplit : Finset.Icc 1 (6 * k + r2) = Finset.Icc 1 (6 * k) ∪ Finset.Icc (6 * k + 1) (6 * k + r2) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint ((Finset.Icc 1 (6 * k)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)))
          ((Finset.Icc (6 * k + 1) (6 * k + r2)).filter (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
        omega
      have htail : (Finset.Icc (6 * k + 1) (6 * k + r2)).filter
          (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) = {6 * k + r1, 6 * k + r2} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hAx⟩
          have hx6 : x ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
              (fun b => 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ (h = 0 ∨ 2 ^ b * z % 9 ≠ 1)) := by
            rw [Finset.mem_filter]
            refine ⟨?_, hAx⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          rw [hblk k h hh] at hx6
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx6
          exact hx6
        · rintro (rfl | rfl)
          · exact ⟨⟨by omega, by omega⟩, hA1⟩
          · exact ⟨⟨by omega, le_refl _⟩, hA2⟩
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
        card_blocks_mod9 z h k hz hh, htail, Finset.card_pair (by omega), hj_eq]
