import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

private def stepT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def iterT (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => stepT y) k

private def oddCount (t x : ℕ) : ℕ := ((Finset.range t).filter (fun i => iterT i x % 2 = 1)).card

private lemma oddCount_zero (x : ℕ) : oddCount 0 x = 0 := by simp [oddCount]

private lemma oddCount_succ (t x : ℕ) :
    oddCount (t + 1) x = oddCount t x + if iterT t x % 2 = 1 then 1 else 0 := by
  unfold oddCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private lemma iterT_bounds (n x : ℕ) (hlo : 2 ^ n ≤ x) (hhi : x < 2 ^ (n + 1)) :
    ∀ m ≤ n, 3 ^ oddCount m x * 2 ^ (n - m) ≤ iterT m x ∧
      iterT m x < 2 * 3 ^ oddCount m x * 2 ^ (n - m) := by
  intro m hm
  induction m with
  | zero =>
    simp only [oddCount_zero, pow_zero, one_mul, mul_one, Nat.sub_zero, iterT]
    exact ⟨hlo, by simpa [pow_succ, Nat.mul_comm] using hhi⟩
  | succ m ih =>
    have hm' : m ≤ n := by omega
    obtain ⟨h1, h2⟩ := ih hm'
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    rw [hsub, pow_succ] at h1 h2
    have hstep : iterT (m + 1) x = stepT (iterT m x) := rfl
    rw [hstep, oddCount_succ]
    unfold stepT
    set A : ℕ := 3 ^ oddCount m x * 2 ^ (n - (m + 1))
    have h1' : 2 * A ≤ iterT m x := by
      have : 3 ^ oddCount m x * (2 ^ (n - (m + 1)) * 2) = 2 * A := by dsimp only [A]; ring
      omega
    have h2' : iterT m x < 4 * A := by
      have : 2 * 3 ^ oddCount m x * (2 ^ (n - (m + 1)) * 2) = 4 * A := by dsimp only [A]; ring
      omega
    by_cases hev : iterT m x % 2 = 0
    · simp only [hev, ↓reduceIte, zero_ne_one, add_zero]
      have hgr : 2 * 3 ^ oddCount m x * 2 ^ (n - (m + 1)) = 2 * A := by dsimp only [A]; ring
      rw [hgr]
      change A ≤ iterT m x / 2 ∧ iterT m x / 2 < 2 * A
      omega
    · have hodd : iterT m x % 2 = 1 := by omega
      simp only [hodd, one_ne_zero, ↓reduceIte, pow_succ]
      have hgl : 3 ^ oddCount m x * 3 * 2 ^ (n - (m + 1)) = 3 * A := by dsimp only [A]; ring
      have hgr : 2 * (3 ^ oddCount m x * 3) * 2 ^ (n - (m + 1)) = 6 * A := by dsimp only [A]; ring
      rw [hgl, hgr]
      omega

private lemma oddCount_eq_k (n k y x : ℕ) (hlo : 3 ^ k < y) (hhi : y < 2 * 3 ^ k)
    (hx1 : 2 ^ n ≤ x) (hx2 : x < 2 ^ (n + 1)) (hT : iterT n x = y) :
    oddCount n x = k := by
  have hbd := iterT_bounds n x hx1 hx2 n (le_refl n)
  simp only [Nat.sub_self, pow_zero, mul_one, hT] at hbd
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 3 ^ oddCount n x * 3 ≤ 3 ^ k := by
      have : 3 ^ (oddCount n x + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hlt
      simpa [pow_succ] using this
    omega
  · have hpow : 3 ^ k * 3 ≤ 3 ^ oddCount n x := by
      have : 3 ^ (k + 1) ≤ 3 ^ oddCount n x := Nat.pow_le_pow_right (by decide) hgt
      simpa [pow_succ] using this
    omega

private lemma iterT_add (a b x : ℕ) : iterT (a + b) x = iterT a (iterT b x) := by
  induction a with
  | zero => simp [iterT]
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h]
    change stepT (iterT (a + b) x) = stepT (iterT a (iterT b x))
    rw [ih]

private def backStep (b z : ℕ) : ℕ := (2 ^ b * z - 1) / 3

private lemma iterT_all_even (d y : ℕ) (h : ∀ i < d, iterT i y % 2 = 0) :
    y = 2 ^ d * iterT d y := by
  induction d generalizing y with
  | zero => simp [iterT]
  | succ d ih =>
    have hev0 : y % 2 = 0 := by simpa [iterT] using h 0 (by omega)
    have hst : stepT y = y / 2 := by unfold stepT; simp [hev0]
    have h1 : iterT (d + 1) y = iterT d (y / 2) := by
      have := iterT_add d 1 y
      simpa [iterT, hst] using this
    have hrec := ih (y / 2) (fun i hi => by
      have := h (i + 1) (by omega)
      have ha : iterT (i + 1) y = iterT i (y / 2) := by
        have := iterT_add i 1 y; simpa [iterT, hst] using this
      rwa [← ha])
    rw [h1, pow_succ]
    have : 2 ^ d * 2 * iterT d (y / 2) = 2 * (2 ^ d * iterT d (y / 2)) := by ac_rfl
    omega

-- Decompose a trajectory of length n starting at odd x with k odd steps into k positive gaps summing to n
-- in reverse order (starting from y = iterT n x):
-- exists bs of length k with bs.sum = n, every b > 0, valid backward steps, and x = applyList bs y.
private def applyList : List ℕ → ℕ → ℕ
  | [], z => z
  | b :: bs, z => applyList bs (backStep b z)

private abbrev isLegal (z b : ℕ) : Prop := 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ 2 ^ b * z % 9 ≠ 1

private def validPrefix : List ℕ → ℕ → Prop
  | [], _ => True
  | b :: bs, z => isLegal z b ∧ validPrefix bs (backStep b z)

private lemma oddCount_split (n x : ℕ) (hodd : x % 2 = 1) (hn : 0 < n) :
    ∃ t : ℕ, t < n ∧ iterT t x % 2 = 1 ∧ (∀ i, t < i → i < n → iterT i x % 2 = 0) ∧
      oddCount n x = oddCount t x + 1 := by
  have hne : ((Finset.range n).filter (fun i => iterT i x % 2 = 1)).Nonempty := by
    refine ⟨0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hn, by simpa [iterT] using hodd⟩
  set S := (Finset.range n).filter (fun i => iterT i x % 2 = 1)
  set t := S.max' hne
  have ht_mem : t ∈ S := Finset.max'_mem S hne
  simp only [S, Finset.mem_filter, Finset.mem_range] at ht_mem
  refine ⟨t, ht_mem.1, ht_mem.2, ?_, ?_⟩
  · intro i hti hin
    by_contra hne0
    have hi_odd : iterT i x % 2 = 1 := by omega
    have hi_mem : i ∈ S := by simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨hin, hi_odd⟩
    have hle : i ≤ t := Finset.le_max' S i hi_mem
    omega
  · unfold oddCount
    have hsub : S = ((Finset.range t).filter (fun i => iterT i x % 2 = 1)) ∪ {t} := by
      ext i
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hin, hio⟩
        have hle : i ≤ t := Finset.le_max' S i (by simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨hin, hio⟩)
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact Or.inl ⟨hlt, hio⟩
        · exact Or.inr rfl
      · rintro (⟨hit, hio⟩ | rfl)
        · exact ⟨by omega, hio⟩
        · exact ht_mem
    have hnot : t ∉ (Finset.range t).filter (fun i => iterT i x % 2 = 1) := by simp
    change S.card = _
    rw [hsub, Finset.card_union_of_disjoint (by simp [hnot]), Finset.card_singleton]

private lemma orbit_to_gaps : ∀ k n x : ℕ, 0 < k → 0 < n → x % 2 = 1 → oddCount n x = k →
    ∃ bs : List ℕ, bs.length = k - 1 ∧ bs.sum < n ∧
      validPrefix bs (iterT n x) ∧
      backStep (n - bs.sum) (applyList bs (iterT n x)) = x ∧
      (∀ z, z = applyList bs (iterT n x) → z % 3 ≠ 0) := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro n x _ hn hodd hcnt
    obtain ⟨t, htn, htodd, heven, hcnt_t⟩ := oddCount_split n x hodd hn
    set b : ℕ := n - t
    have hb_pos : 0 < b := by omega
    -- Compute step from iterT t x to iterT n x
    have hst_t : stepT (iterT t x) = (3 * iterT t x + 1) / 2 := by
      unfold stepT
      have hne : iterT t x % 2 ≠ 0 := by omega
      simp only [hne, ite_false]
    have ht1 : iterT (t + 1) x = (3 * iterT t x + 1) / 2 := by
      change stepT (iterT t x) = _; exact hst_t
    have hev_after : ∀ i < b - 1, iterT i (iterT (t + 1) x) % 2 = 0 := by
      intro i hi
      rw [← iterT_add]
      exact heven (i + (t + 1)) (by omega) (by omega)
    have h2pow := iterT_all_even (b - 1) (iterT (t + 1) x) hev_after
    have htn_eq : iterT (b - 1) (iterT (t + 1) x) = iterT n x := by
      rw [← iterT_add]; congr 1; omega
    rw [htn_eq] at h2pow
    have hrel : 3 * iterT t x + 1 = 2 ^ b * iterT n x := by
      have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hb_pos]
        rw [pow_succ, Nat.mul_comm]
      have hdiv2 : 2 * iterT (t + 1) x = 3 * iterT t x + 1 := by
        rw [ht1]; omega
      rw [hpow, Nat.mul_assoc, ← h2pow, hdiv2]
    have hmod3 : 2 ^ b * iterT n x % 3 = 1 := by rw [← hrel]; omega
    have hback : backStep b (iterT n x) = iterT t x := by
      unfold backStep; rw [← hrel]; omega
    cases k with
    | zero =>
      -- k = 1, so oddCount t x = 0, hence t = 0 (since x is odd!)
      have ht0 : t = 0 := by
        by_contra htne
        have h0mem : 0 ∈ (Finset.range t).filter (fun i => iterT i x % 2 = 1) := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by simpa [iterT] using hodd⟩
        have hpos : 0 < oddCount t x := Finset.card_pos.mpr ⟨0, h0mem⟩
        omega
      subst ht0
      refine ⟨[], rfl, by simpa using hn, trivial, ?_, ?_⟩
      · simp only [List.sum_nil, Nat.sub_zero, applyList]
        have hb_eq : b = n := by dsimp only [b]; omega
        rw [← hb_eq]; exact hback
      · intro z hz
        simp only [applyList] at hz
        subst hz
        intro h0
        rw [Nat.mul_mod, h0, Nat.mul_zero] at hmod3
        simp at hmod3
    | succ k' =>
      -- k = k' + 2, so oddCount t x = k' + 1 > 0, hence t > 0
      have ht_pos : 0 < t := by
        by_contra ht0
        have : t = 0 := by omega
        subst this
        rw [oddCount_zero] at hcnt_t
        omega
      obtain ⟨bs', hlen', hsum', hv', hlast', hunit'⟩ :=
        ih t x (by omega) ht_pos hodd (by omega)
      -- Also need iterT t x % 3 ≠ 0!
      have ht_unit : iterT t x % 3 ≠ 0 := by
        by_cases hlen0 : bs'.length = 0
        · cases bs' with
          | nil => exact hunit' (iterT t x) rfl
          | cons _ _ => simp at hlen0
        · cases bs' with
          | nil => simp at hlen0
          | cons b2 bs2 =>
            have hleg := hv'.1
            have h3 := hleg.2.1
            intro h0
            rw [Nat.mul_mod, h0, Nat.mul_zero] at h3
            simp at h3
      have hmod9 : 2 ^ b * iterT n x % 9 ≠ 1 := by
        intro h9
        rw [← hrel] at h9
        have : iterT t x % 3 = 0 := by omega
        exact ht_unit this
      refine ⟨b :: bs', by simp [hlen'], by simp [b]; omega, ?_, ?_, ?_⟩
      · refine ⟨⟨hb_pos, hmod3, hmod9⟩, ?_⟩
        rw [hback]; exact hv'
      · simp only [List.sum_cons, applyList]
        rw [hback]
        have hsub_eq : n - (b + bs'.sum) = t - bs'.sum := by omega
        rw [hsub_eq]
        exact hlast'
      · intro z hz
        simp only [applyList] at hz
        rw [hback] at hz
        exact hunit' z hz

-- Reuse GapRank uniqueness and lower bound 3 * j ≤ b + 3!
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

private noncomputable def rank1 (z b : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 b).filter (isLegal z)).card

private lemma rank1_strict_mono (z : ℕ) {b1 b2 : ℕ} (hlt : b1 < b2) (hb2 : isLegal z b2) :
    rank1 z b1 < rank1 z b2 := by
  classical
  unfold rank1
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
  · intro heq
    have hmem : b2 ∈ (Finset.Icc 1 b2).filter (isLegal z) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hb2.1, le_refl _⟩, hb2⟩
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
    omega

private lemma rank1_unique (z : ℕ) {b1 b2 : ℕ} (hb1 : isLegal z b1) (hb2 : isLegal z b2)
    (heq : rank1 z b1 = rank1 z b2) : b1 = b2 := by
  rcases lt_trichotomy b1 b2 with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (rank1_strict_mono z hlt hb2))
  · rfl
  · exact absurd heq.symm (ne_of_lt (rank1_strict_mono z hgt hb1))

private lemma rank1_pos (z b : ℕ) (hb : isLegal z b) : 0 < rank1 z b := by
  classical
  unfold rank1
  apply Finset.card_pos.mpr
  refine ⟨b, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hb.1, le_refl _⟩, hb⟩

private lemma pair_offsets_mod9 (z : ℕ) (hz : z % 3 ≠ 0) :
    ∃ r1 r2 : ℕ, 1 ≤ r1 ∧ r1 < r2 ∧ r1 ≤ 4 ∧ 3 ≤ r2 ∧ r2 ≤ 6 ∧
      ∀ k : ℕ,
        ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (isLegal z) = {6 * k + r1, 6 * k + r2} := by
  classical
  have hlt : z % 9 < 9 := Nat.mod_lt z (by decide)
  have hA : ∀ k r : ℕ,
      (isLegal z (6 * k + r) ↔
       (0 < 6 * k + r ∧ 2 ^ r * (z % 9) % 3 = 1 ∧ 2 ^ r * (z % 9) % 9 ≠ 1)) := by
    intro k r
    dsimp only [isLegal]
    rw [pow_mod3_shift6 k r z, pow_mod9_shift6 k r z]
  interval_cases hzr : z % 9
  · exfalso; omega
  · refine ⟨2, 4, by omega, by omega, by omega, by omega, by omega, fun k => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k _] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k _]; simp)
  · refine ⟨1, 3, by omega, by omega, by omega, by omega, by omega, fun k => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k _] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k _]; simp)
  · exfalso; omega
  · refine ⟨2, 6, by omega, by omega, by omega, by omega, by omega, fun k => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k _] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k _]; simp)
  · refine ⟨3, 5, by omega, by omega, by omega, by omega, by omega, fun k => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k _] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k _]; simp)
  · exfalso; omega
  · refine ⟨4, 6, by omega, by omega, by omega, by omega, by omega, fun k => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k _] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k _]; simp)
  · refine ⟨1, 5, by omega, by omega, by omega, by omega, by omega, fun k => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k _] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k _]; simp)

private lemma rank1_blocks (z k : ℕ) (hz : z % 3 ≠ 0) :
    rank1 z (6 * k) = 2 * k := by
  classical
  unfold rank1
  obtain ⟨r1, r2, _, hr12, _, _, _, hblk⟩ := pair_offsets_mod9 z hz
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (6 * (k + 1)) =
        Finset.Icc 1 (6 * k) ∪ {6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
    have hdisj : Disjoint ((Finset.Icc 1 (6 * k)).filter (isLegal z))
        (({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter (isLegal z)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih, hblk k,
      Finset.card_pair (by omega)]
    omega

private lemma rank1_bound (z b : ℕ) (hb : isLegal z b) :
    3 * rank1 z b ≤ b + 3 := by
  classical
  have hz : z % 3 ≠ 0 := by
    have h3 := hb.2.1
    intro h0; rw [Nat.mul_mod, h0, Nat.mul_zero] at h3; simp at h3
  obtain ⟨r1, r2, hr1, hr12, _, hr2_ge, hr2_le, hblk⟩ := pair_offsets_mod9 z hz
  set k : ℕ := (b - 1) / 6
  set r : ℕ := b - 6 * k
  have hbr : b = 6 * k + r := by have := hb.1; omega
  have hr_bd : 1 ≤ r ∧ r ≤ 6 := by have := hb.1; omega
  have hb_in : b ∈ ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter (isLegal z) := by
    rw [Finset.mem_filter]
    refine ⟨?_, hb⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hblk k] at hb_in
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
  have hsplit : Finset.Icc 1 b = Finset.Icc 1 (6 * k) ∪ Finset.Icc (6 * k + 1) b := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint ((Finset.Icc 1 (6 * k)).filter (isLegal z))
      ((Finset.Icc (6 * k + 1) b).filter (isLegal z)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2; omega
  have hcard : rank1 z b = 2 * k + ((Finset.Icc (6 * k + 1) b).filter (isLegal z)).card := by
    unfold rank1
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
    have := rank1_blocks z k hz
    unfold rank1 at this
    rw [this]
  have hsub : (Finset.Icc (6 * k + 1) b).filter (isLegal z) ⊆
      ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter (isLegal z) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    exact ⟨by omega, hx.2⟩
  rw [hblk k] at hsub
  rcases hb_in with hb1 | hb2
  · have hsub1 : (Finset.Icc (6 * k + 1) b).filter (isLegal z) ⊆ {6 * k + r1} := by
      intro x hx
      have h1 := hsub hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
      omega
    have hle1 : ((Finset.Icc (6 * k + 1) b).filter (isLegal z)).card ≤ 1 := by
      calc _ ≤ ({6 * k + r1} : Finset ℕ).card := Finset.card_le_card hsub1
        _ = 1 := Finset.card_singleton _
    omega
  · have hle2 : ((Finset.Icc (6 * k + 1) b).filter (isLegal z)).card ≤ 2 := by
      calc _ ≤ ({6 * k + r1, 6 * k + r2} : Finset ℕ).card := Finset.card_le_card hsub
        _ = 2 := Finset.card_pair (by omega)
    omega

private noncomputable def encodeRanks : List ℕ → ℕ → List ℕ
  | [], _ => []
  | b :: bs, z => rank1 z b :: encodeRanks bs (backStep b z)

private lemma encodeRanks_length (bs : List ℕ) (z : ℕ) :
    (encodeRanks bs z).length = bs.length := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih => simp [encodeRanks, ih]

private lemma encodeRanks_inj (bs1 bs2 : List ℕ) (z : ℕ)
    (hv1 : validPrefix bs1 z) (hv2 : validPrefix bs2 z)
    (heq : encodeRanks bs1 z = encodeRanks bs2 z) : bs1 = bs2 := by
  induction bs1 generalizing bs2 z with
  | nil =>
    cases bs2 with
    | nil => rfl
    | cons _ _ => simp [encodeRanks] at heq
  | cons b1 bs1 ih =>
    cases bs2 with
    | nil => simp [encodeRanks] at heq
    | cons b2 bs2 =>
      simp only [encodeRanks, List.cons.injEq] at heq
      have hb : b1 = b2 := rank1_unique z hv1.1 hv2.1 heq.1
      subst hb
      congr 1
      exact ih bs2 (backStep b1 z) hv1.2 hv2.2 heq.2

private lemma encodeRanks_props (bs : List ℕ) (z : ℕ) (hv : validPrefix bs z) :
    (∀ j ∈ encodeRanks bs z, 0 < j) ∧ 3 * (encodeRanks bs z).sum ≤ bs.sum + 3 * bs.length := by
  induction bs generalizing z with
  | nil => simp [encodeRanks]
  | cons b bs ih =>
    obtain ⟨hpos, hsum⟩ := ih (backStep b z) hv.2
    have hbpos : 0 < rank1 z b := rank1_pos z b hv.1
    have hbbd : 3 * rank1 z b ≤ b + 3 := rank1_bound z b hv.1
    constructor
    · intro j hj
      simp only [encodeRanks, List.mem_cons] at hj
      rcases hj with rfl | hj'
      · exact hbpos
      · exact hpos j hj'
    · simp only [encodeRanks, List.sum_cons, List.length_cons]
      omega

-- Prefix sum subset map from positive vectors (c : Fin m → ℕ) with ∑ c ≤ N into powersetCard m (Fin N)
private def prefSum {m : ℕ} (c : Fin m → ℕ) (i : Fin m) : ℕ :=
  (Finset.range (i.val + 1)).sum (fun j => if h : j < m then c ⟨j, h⟩ else 0)

private lemma prefSum_mono {m : ℕ} (c : Fin m → ℕ) (hpos : ∀ i, 0 < c i)
    {i1 i2 : Fin m} (hlt : i1 < i2) : prefSum c i1 < prefSum c i2 := by
  unfold prefSum
  have hsub : Finset.range (i1.val + 1) ⊂ Finset.range (i2.val + 1) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.range_mono (by omega), fun h => ?_⟩
    have hmem : i2.val ∈ Finset.range (i2.val + 1) := Finset.mem_range.mpr (by omega)
    rw [← h, Finset.mem_range] at hmem
    omega
  have hlt_le := Finset.sum_le_sum_of_subset (f := fun j => if h : j < m then c ⟨j, h⟩ else 0)
    (Finset.range_mono (show i1.val + 1 ≤ i2.val by exact hlt))
  have hsucc : (Finset.range (i2.val + 1)).sum (fun j => if h : j < m then c ⟨j, h⟩ else 0) =
      (Finset.range i2.val).sum (fun j => if h : j < m then c ⟨j, h⟩ else 0) + c i2 := by
    rw [Finset.sum_range_succ, dif_pos i2.isLt]
  have hle2 := Finset.sum_le_sum_of_subset (f := fun j => if h : j < m then c ⟨j, h⟩ else 0)
    (Finset.range_mono (show i1.val + 1 ≤ i2.val from hlt))
  have hci2 : 0 < c i2 := hpos i2
  have hle3 : (Finset.range (i2.val + 1)).sum (fun j => if h : j < m then c ⟨j, h⟩ else 0) ≥
      (Finset.range (i1.val + 1)).sum (fun j => if h : j < m then c ⟨j, h⟩ else 0) + c i2 := by
    have : (Finset.range (i2.val + 1)).sum (fun j => if h : j < m then c ⟨j, h⟩ else 0) =
        (Finset.range i2.val).sum (fun j => if h : j < m then c ⟨j, h⟩ else 0) + c i2 := hsucc
    omega
  omega

private lemma prefSum_pos {m : ℕ} (c : Fin m → ℕ) (hpos : ∀ i, 0 < c i) (i : Fin m) :
    0 < prefSum c i := by
  unfold prefSum
  have h0 : i.val ∈ Finset.range (i.val + 1) := Finset.mem_range.mpr (by omega)
  have hle : (if h : i.val < m then c ⟨i.val, h⟩ else 0) ≤
      (Finset.range (i.val + 1)).sum (fun j => if h : j < m then c ⟨j, h⟩ else 0) :=
    Finset.single_le_sum (f := fun j => if h : j < m then c ⟨j, h⟩ else 0) (fun _ _ => Nat.zero_le _) h0
  rw [dif_pos i.isLt] at hle
  have hi : 0 < c ⟨i.val, i.isLt⟩ := hpos i
  omega

private lemma prefSum_le_sum {m : ℕ} (c : Fin m → ℕ) (i : Fin m) :
    prefSum c i ≤ ∑ j : Fin m, c j := by
  unfold prefSum
  have h1 : (Finset.range (i.val + 1)).sum (fun j => if h : j < m then c ⟨j, h⟩ else 0) ≤
      (Finset.range m).sum (fun j => if h : j < m then c ⟨j, h⟩ else 0) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono i.isLt)
  have h2 : ∑ j : Fin m, c j = (Finset.range m).sum (fun j => if h : j < m then c ⟨j, h⟩ else 0) := by
    calc ∑ j : Fin m, c j
        = ∑ j : Fin m, (if h : j.val < m then c ⟨j.val, h⟩ else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_; simp [j.isLt]
      _ = (Finset.range m).sum (fun j => if h : j < m then c ⟨j, h⟩ else 0) :=
            Fin.sum_univ_eq_sum_range (fun j => if h : j < m then c ⟨j, h⟩ else 0) m
  omega

private lemma prefSum_sub_one_eq_imp {m : ℕ} {c1 c2 : Fin m → ℕ}
    (hpos1 : ∀ i, 0 < c1 i) (hpos2 : ∀ i, 0 < c2 i)
    (himg : (Finset.univ : Finset (Fin m)).image (fun i => prefSum c1 i - 1) =
            (Finset.univ : Finset (Fin m)).image (fun i => prefSum c2 i - 1)) :
    c1 = c2 := by
  have hstrict1 : StrictMono (fun i => prefSum c1 i - 1) := by
    intro a b hlt
    dsimp only
    have hm := prefSum_mono c1 hpos1 hlt
    have hp := prefSum_pos c1 hpos1 a
    omega
  have hstrict2 : StrictMono (fun i => prefSum c2 i - 1) := by
    intro a b hlt
    dsimp only
    have hm := prefSum_mono c2 hpos2 hlt
    have hp := prefSum_pos c2 hpos2 a
    omega
  have hpref_eq : ∀ i : Fin m, prefSum c1 i = prefSum c2 i := by
    intro i
    -- Count elements strictly less than f i in the image: equals i.val!
    have hlt_card : ∀ (f : Fin m → ℕ), StrictMono f →
        (((Finset.univ : Finset (Fin m)).image f).filter (fun v => v < f i)).card = i.val := by
      intro f hf
      have heq : ((Finset.univ : Finset (Fin m)).image f).filter (fun v => v < f i) =
          ((Finset.univ : Finset (Fin m)).filter (fun j => j < i)).image f := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨j, rfl⟩, hlt⟩
          exact ⟨j, hf.lt_iff_lt.mp hlt, rfl⟩
        · rintro ⟨j, hlt, rfl⟩
          exact ⟨⟨j, rfl⟩, hf hlt⟩
      rw [heq, Finset.card_image_of_injective _ hf.injective]
      have hcard : ((Finset.univ : Finset (Fin m)).filter (fun j : Fin m => j < i)).card = i.val := by
        have hbij : ((Finset.univ : Finset (Fin m)).filter (fun j : Fin m => j < i)).image Fin.val =
            Finset.range i.val := by
          ext v
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨j, hji, rfl⟩; exact hji
          · intro hvi; exact ⟨⟨v, lt_trans hvi i.isLt⟩, hvi, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
      exact hcard
    have hmem : prefSum c1 i - 1 ∈ (Finset.univ : Finset (Fin m)).image (fun j => prefSum c2 j - 1) := by
      rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have hcj : j.val = i.val := by
      have h1 := hlt_card (fun k => prefSum c1 k - 1) hstrict1
      have h2 := hlt_card (fun k => prefSum c2 k - 1) hstrict2
      -- Compare filter card at value prefSum c2 j - 1 = prefSum c1 i - 1
      have h3 : (((Finset.univ : Finset (Fin m)).image (fun k => prefSum c2 k - 1)).filter
          (fun v => v < prefSum c2 j - 1)).card = j.val := by
        have := hlt_card (fun k => prefSum c2 k - 1) hstrict2
        -- reuse for j
        have heq : ((Finset.univ : Finset (Fin m)).image (fun k => prefSum c2 k - 1)).filter
            (fun v => v < prefSum c2 j - 1) =
            ((Finset.univ : Finset (Fin m)).filter (fun k => k < j)).image (fun k => prefSum c2 k - 1) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨k, rfl⟩, hlt⟩; exact ⟨k, hstrict2.lt_iff_lt.mp hlt, rfl⟩
          · rintro ⟨k, hlt, rfl⟩; exact ⟨⟨k, rfl⟩, hstrict2 hlt⟩
        rw [heq, Finset.card_image_of_injective _ hstrict2.injective]
        have hbij : ((Finset.univ : Finset (Fin m)).filter (fun k : Fin m => k < j)).image Fin.val =
            Finset.range j.val := by
          ext v
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨k, hkj, rfl⟩; exact hkj
          · intro hvj; exact ⟨⟨v, lt_trans hvj j.isLt⟩, hvj, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
      rw [← himg, hj] at h3
      omega
    have hji : j = i := Fin.ext hcj
    rw [hji] at hj
    have hp1 := prefSum_pos c1 hpos1 i
    have hp2 := prefSum_pos c2 hpos2 i
    omega
  funext i
  cases hi : i.val with
  | zero =>
    have h0 := hpref_eq i
    unfold prefSum at h0
    simp only [hi, Nat.zero_add, Finset.sum_range_one, dif_pos (by omega : 0 < m)] at h0
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi0]; exact h0
  | succ t =>
    have hcur := hpref_eq i
    have hprev := hpref_eq ⟨t, by omega⟩
    have hc1 : prefSum c1 i = prefSum c1 ⟨t, by omega⟩ + c1 ⟨t + 1, by omega⟩ := by
      unfold prefSum; rw [hi, Finset.sum_range_succ, dif_pos (by omega : t + 1 < m)]
    have hc2 : prefSum c2 i = prefSum c2 ⟨t, by omega⟩ + c2 ⟨t + 1, by omega⟩ := by
      unfold prefSum; rw [hi, Finset.sum_range_succ, dif_pos (by omega : t + 1 < m)]
    have hit : i = ⟨t + 1, by omega⟩ := Fin.ext hi
    rw [hit]
    omega

private lemma list_sum_fin (m : ℕ) (L : List ℕ) (hL : L.length = m) :
    ∑ i : Fin m, L[i.val]'(by omega) = L.sum := by
  subst hL
  induction L with
  | nil => simp
  | cons a L ih =>
    change ∑ i : Fin (L.length + 1), (a :: L)[i.val] = (a :: L).sum
    rw [Fin.sum_univ_succ, List.sum_cons]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [ih]

theorem Conjectures.Collatz.GapOdd : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let O : ℕ → ℕ → ℕ := fun n y => ((I n).filter (fun x => x % 2 = 1 ∧ Tn n x = y)).card; ∀ n k y : ℕ, 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → 0 < n → 3 ^ (k - 1) * O n y ≤ Nat.choose (n - 1 + 3 * (k - 1)) (k - 1))) := by
  classical
  dsimp only
  intro n k y hk hlo hhi hy hn
  set S : Finset ℕ := (Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x => x % 2 = 1 ∧ iterT n x = y)
  change 3 ^ (k - 1) * S.card ≤ Nat.choose (n - 1 + 3 * (k - 1)) (k - 1)
  set m : ℕ := k - 1
  set N : ℕ := n - 1 + 3 * m
  -- For each x ∈ S, choose its gap head bs x
  have hex : ∀ x : ℕ, x ∈ S →
      ∃ bs : List ℕ, bs.length = m ∧ bs.sum < n ∧ validPrefix bs y ∧
        backStep (n - bs.sum) (applyList bs y) = x := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hx
    have hcnt : oddCount n x = k := oddCount_eq_k n k y x hlo hhi hx.1.1 hx.1.2 hx.2.2
    obtain ⟨bs, hlen, hsum, hv, hlast, _⟩ := orbit_to_gaps k n x hk hn hx.2.1 hcnt
    rw [hx.2.2] at hv hlast
    exact ⟨bs, hlen, hsum, hv, hlast⟩
  choose bsOf hbs_len hbs_sum hbs_val hbs_last using hex
  -- Map (x ∈ S, r : Fin m → Fin 3) to an m-subset of Finset.range N
  let cVec : (p : ℕ × (Fin m → Fin 3)) → (Fin m → ℕ) := fun p i =>
    if hx : p.1 ∈ S then
      3 * ((encodeRanks (bsOf p.1 hx) y)[i.val]'(by rw [encodeRanks_length, hbs_len]; exact i.isLt)) - (p.2 i).val
    else 1
  let mapSub : ℕ × (Fin m → Fin 3) → Finset ℕ := fun p =>
    (Finset.univ : Finset (Fin m)).image (fun i => prefSum (cVec p) i - 1)
  have hc_pos : ∀ p, p.1 ∈ S → ∀ i : Fin m, 0 < cVec p i := by
    intro p hx i
    simp only [cVec, dif_pos hx]
    have hprops := encodeRanks_props (bsOf p.1 hx) y (hbs_val p.1 hx)
    have hjp : 0 < (encodeRanks (bsOf p.1 hx) y)[i.val]'(by rw [encodeRanks_length, hbs_len]; exact i.isLt) :=
      hprops.1 _ (List.getElem_mem _)
    have hrlt : (p.2 i).val < 3 := (p.2 i).isLt
    omega
  have hc_sum : ∀ p, p.1 ∈ S → ∑ i : Fin m, cVec p i ≤ N := by
    intro p hx
    have hprops := encodeRanks_props (bsOf p.1 hx) y (hbs_val p.1 hx)
    have hlen : (encodeRanks (bsOf p.1 hx) y).length = m := by
      rw [encodeRanks_length, hbs_len p.1 hx]
    have hsum_eq := list_sum_fin m (encodeRanks (bsOf p.1 hx) y) hlen
    have hle1 : ∑ i : Fin m, cVec p i ≤
        ∑ i : Fin m, 3 * ((encodeRanks (bsOf p.1 hx) y)[i.val]'(by rw [encodeRanks_length, hbs_len]; exact i.isLt)) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [cVec, dif_pos hx]
      omega
    have hmul3 : ∑ i : Fin m, 3 * ((encodeRanks (bsOf p.1 hx) y)[i.val]'(by rw [encodeRanks_length, hbs_len]; exact i.isLt)) =
        3 * (encodeRanks (bsOf p.1 hx) y).sum := by
      rw [← Finset.mul_sum, hsum_eq]
    have hlt_n := hbs_sum p.1 hx
    have hlen_bs := hbs_len p.1 hx
    omega
  have hmaps : Set.MapsTo mapSub (↑(S ×ˢ (Finset.univ : Finset (Fin m → Fin 3))))
      (↑((Finset.range N).powersetCard m)) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hp
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    have hpos := hc_pos p hp
    have hsum := hc_sum p hp
    constructor
    · intro v hv
      simp only [mapSub, Finset.mem_image, Finset.mem_univ, true_and] at hv
      obtain ⟨i, rfl⟩ := hv
      rw [Finset.mem_range]
      have h1 := prefSum_pos (cVec p) hpos i
      have h2 := prefSum_le_sum (cVec p) i
      omega
    · rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        dsimp only at hab
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · have hm := prefSum_mono (cVec p) hpos hlt
          have hp' := prefSum_pos (cVec p) hpos a
          omega
        · rfl
        · have hm := prefSum_mono (cVec p) hpos hgt
          have hp' := prefSum_pos (cVec p) hpos b
          omega
  have hinj : Set.InjOn mapSub (↑(S ×ˢ (Finset.univ : Finset (Fin m → Fin 3)))) := by
    intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hp1 hp2
    have hc_eq : cVec p1 = cVec p2 := prefSum_sub_one_eq_imp (hc_pos p1 hp1) (hc_pos p2 hp2) heq
    have hlen1 : (encodeRanks (bsOf p1.1 hp1) y).length = m := by rw [encodeRanks_length, hbs_len p1.1 hp1]
    have hlen2 : (encodeRanks (bsOf p2.1 hp2) y).length = m := by rw [encodeRanks_length, hbs_len p2.1 hp2]
    have hprops1 := encodeRanks_props (bsOf p1.1 hp1) y (hbs_val p1.1 hp1)
    have hprops2 := encodeRanks_props (bsOf p2.1 hp2) y (hbs_val p2.1 hp2)
    have hcoord : ∀ i : Fin m,
        (encodeRanks (bsOf p1.1 hp1) y)[i.val]'(by omega) = (encodeRanks (bsOf p2.1 hp2) y)[i.val]'(by omega) ∧
        p1.2 i = p2.2 i := by
      intro i
      have hci := congrFun hc_eq i
      simp only [cVec, dif_pos hp1, dif_pos hp2] at hci
      have h1pos : 0 < (encodeRanks (bsOf p1.1 hp1) y)[i.val]'(by omega) :=
        hprops1.1 _ (List.getElem_mem _)
      have h2pos : 0 < (encodeRanks (bsOf p2.1 hp2) y)[i.val]'(by omega) :=
        hprops2.1 _ (List.getElem_mem _)
      have hr1 := (p1.2 i).isLt
      have hr2 := (p2.2 i).isLt
      constructor
      · omega
      · exact Fin.ext (by omega)
    have hranks_eq : encodeRanks (bsOf p1.1 hp1) y = encodeRanks (bsOf p2.1 hp2) y := by
      apply List.ext_getElem (by omega)
      intro i hi1 hi2
      exact (hcoord ⟨i, by omega⟩).1
    have hbs_eq : bsOf p1.1 hp1 = bsOf p2.1 hp2 :=
      encodeRanks_inj _ _ y (hbs_val p1.1 hp1) (hbs_val p2.1 hp2) hranks_eq
    have hx_eq : p1.1 = p2.1 := by
      rw [← hbs_last p1.1 hp1, ← hbs_last p2.1 hp2, hbs_eq]
    have hr_eq : p1.2 = p2.2 := funext fun i => (hcoord i).2
    exact Prod.ext hx_eq hr_eq
  have hcard := Finset.card_le_card_of_injOn mapSub hmaps hinj
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Finset.card_powersetCard, Finset.card_range] at hcard
  rw [Nat.mul_comm]
  exact hcard
