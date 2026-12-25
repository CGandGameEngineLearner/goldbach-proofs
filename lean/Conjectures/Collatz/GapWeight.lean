import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
    have : 2 ^ d * 2 * iterT d (y / 2) = 2 * (2 ^ d * iterT d (y / 2)) := by ring
    omega

private def lastOdd (n x : ℕ) : ℕ :=
  if h : ((Finset.range n).filter (fun i => iterT i x % 2 = 1)).Nonempty then
    ((Finset.range n).filter (fun i => iterT i x % 2 = 1)).max' h
  else 0

private lemma lastOdd_spec (n x : ℕ) (hpos : 0 < oddCount n x) :
    let u := lastOdd n x
    u < n ∧ iterT u x % 2 = 1 ∧ (∀ i, u < i → i < n → iterT i x % 2 = 0) ∧
      oddCount n x = oddCount u x + 1 := by
  have hne : ((Finset.range n).filter (fun i => iterT i x % 2 = 1)).Nonempty :=
    Finset.card_pos.mp hpos
  set S := (Finset.range n).filter (fun i => iterT i x % 2 = 1)
  have hu : lastOdd n x = S.max' hne := by unfold lastOdd; simp [S, hne]
  dsimp only
  rw [hu]
  set u := S.max' hne
  have hu_mem : u ∈ S := Finset.max'_mem S hne
  simp only [S, Finset.mem_filter, Finset.mem_range] at hu_mem
  refine ⟨hu_mem.1, hu_mem.2, ?_, ?_⟩
  · intro i hui hin
    by_contra hne0
    have hi_odd : iterT i x % 2 = 1 := by omega
    have hi_mem : i ∈ S := by simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨hin, hi_odd⟩
    have hle : i ≤ u := Finset.le_max' S i hi_mem
    omega
  · unfold oddCount
    have hsub : S = ((Finset.range u).filter (fun i => iterT i x % 2 = 1)) ∪ {u} := by
      ext i
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hin, hio⟩
        have hle : i ≤ u := Finset.le_max' S i (by simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨hin, hio⟩)
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact Or.inl ⟨hlt, hio⟩
        · exact Or.inr rfl
      · rintro (⟨hiu, hio⟩ | rfl)
        · exact ⟨by omega, hio⟩
        · exact hu_mem
    have hnot : u ∉ (Finset.range u).filter (fun i => iterT i x % 2 = 1) := by simp
    change S.card = _
    rw [hsub, Finset.card_union_of_disjoint (by simp [hnot]), Finset.card_singleton]

private lemma lastOdd_step_rel (n x : ℕ) (hpos : 0 < oddCount n x) :
    let u := lastOdd n x
    let b := n - u
    0 < b ∧ b ≤ n ∧ 2 ^ b * iterT n x % 3 = 1 ∧
      3 * iterT u x + 1 = 2 ^ b * iterT n x ∧
      iterT u x = backStep b (iterT n x) := by
  have hsp := lastOdd_spec n x hpos
  dsimp only at hsp ⊢
  set u := lastOdd n x
  set b := n - u
  have hb_pos : 0 < b := by omega
  have hb_le : b ≤ n := Nat.sub_le _ _
  have hst_u : stepT (iterT u x) = (3 * iterT u x + 1) / 2 := by
    unfold stepT
    have hne : iterT u x % 2 ≠ 0 := by omega
    simp only [hne, ite_false]
  have hu1 : iterT (u + 1) x = (3 * iterT u x + 1) / 2 := by
    change stepT (iterT u x) = _; exact hst_u
  have hev_after : ∀ i < b - 1, iterT i (iterT (u + 1) x) % 2 = 0 := by
    intro i hi
    rw [← iterT_add]
    exact hsp.2.2.1 (i + (u + 1)) (by omega) (by omega)
  have h2pow := iterT_all_even (b - 1) (iterT (u + 1) x) hev_after
  have hun_eq : iterT (b - 1) (iterT (u + 1) x) = iterT n x := by
    rw [← iterT_add]; congr 1; omega
  rw [hun_eq] at h2pow
  have hrel : 3 * iterT u x + 1 = 2 ^ b * iterT n x := by
    have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hb_pos]
      rw [pow_succ, Nat.mul_comm]
    have hdiv2 : 2 * iterT (u + 1) x = 3 * iterT u x + 1 := by
      rw [hu1]; omega
    rw [hpow, Nat.mul_assoc, ← h2pow, hdiv2]
  refine ⟨hb_pos, hb_le, by rw [← hrel]; omega, hrel, ?_⟩
  unfold backStep
  rw [← hrel]
  omega

private lemma iterT_unit_of_oddCount_pos (n x : ℕ) (hpos : 0 < oddCount n x) :
    iterT n x % 3 ≠ 0 := by
  have hrel := lastOdd_step_rel n x hpos
  dsimp only at hrel
  have h3 := hrel.2.2.1
  intro h0
  rw [Nat.mul_mod, h0, Nat.mul_zero] at h3
  simp at h3

-- Geometric sum bounds
private lemma geom_sum_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ m ∈ Finset.range M, r ^ m ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hid : (1 - r) * ∑ m ∈ Finset.range M, r ^ m = 1 - r ^ M := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hrM : 0 ≤ r ^ M := pow_nonneg hr0 M
  rw [le_div_iff₀ h1r]
  linarith

private lemma two_pow_two_mul_mod3 (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]; decide

private lemma pow_mod3_shift2 (k r z : ℕ) :
    2 ^ (2 * k + r) * z % 3 = 2 ^ r * (z % 3) % 3 := by
  rw [pow_add, Nat.mul_mod, Nat.mul_mod (2 ^ (2 * k)), two_pow_two_mul_mod3, one_mul,
    Nat.mod_mod, Nat.mul_mod (2 ^ r), Nat.mod_mod]

private lemma sum_mod3_le (n z : ℕ) (hz : z % 3 ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∑ b ∈ (Finset.Icc 1 n).filter (fun b => 2 ^ b * z % 3 = 1), t ^ b ≤ t / (1 - t ^ 2) := by
  set K : ℕ := n / 2 + 1
  have hsub : (Finset.Icc 1 n).filter (fun b => 2 ^ b * z % 3 = 1) ⊆
      (Finset.Icc 1 (2 * K)).filter (fun b => 2 ^ b * z % 3 = 1) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    exact ⟨⟨hb.1.1, by omega⟩, hb.2⟩
  have hle1 : ∑ b ∈ (Finset.Icc 1 n).filter (fun b => 2 ^ b * z % 3 = 1), t ^ b ≤
      ∑ b ∈ (Finset.Icc 1 (2 * K)).filter (fun b => 2 ^ b * z % 3 = 1), t ^ b :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hblk : ∀ k : ℕ,
      ∑ b ∈ (Finset.Icc 1 (2 * k)).filter (fun b => 2 ^ b * z % 3 = 1), t ^ b ≤
        t * ∑ m ∈ Finset.range k, (t ^ 2) ^ m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc 1 (2 * (k + 1)) = Finset.Icc 1 (2 * k) ∪ {2 * k + 1, 2 * k + 2} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
      have hdisj : Disjoint ((Finset.Icc 1 (2 * k)).filter (fun b => 2 ^ b * z % 3 = 1))
          (({2 * k + 1, 2 * k + 2} : Finset ℕ).filter (fun b => 2 ^ b * z % 3 = 1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        omega
      rw [hsplit, Finset.filter_union, Finset.sum_union hdisj, Finset.sum_range_succ, mul_add]
      have hstep : ∑ b ∈ ({2 * k + 1, 2 * k + 2} : Finset ℕ).filter (fun b => 2 ^ b * z % 3 = 1), t ^ b ≤
          t * (t ^ 2) ^ k := by
        have hlt : z % 3 < 3 := Nat.mod_lt z (by decide)
        interval_cases hzr : z % 3
        · exfalso; omega
        · have hf : ({2 * k + 1, 2 * k + 2} : Finset ℕ).filter (fun b => 2 ^ b * z % 3 = 1) = {2 * k + 2} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · rw [pow_mod3_shift2 k 1 z, hzr] at hx; simp at hx
              · rfl
            · rintro rfl; refine ⟨Or.inr rfl, ?_⟩; rw [pow_mod3_shift2 k 2 z, hzr]; decide
          rw [hf, Finset.sum_singleton]
          have hpow : t ^ (2 * k + 2) = t * (t * (t ^ 2) ^ k) := by rw [pow_add, pow_mul]; ring
          rw [hpow]
          have hnn : 0 ≤ t * (t ^ 2) ^ k := by positivity
          nlinarith
        · have hf : ({2 * k + 1, 2 * k + 2} : Finset ℕ).filter (fun b => 2 ^ b * z % 3 = 1) = {2 * k + 1} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hx⟩
              · rfl
              · rw [pow_mod3_shift2 k 2 z, hzr] at hx; simp at hx
            · rintro rfl; refine ⟨Or.inl rfl, ?_⟩; rw [pow_mod3_shift2 k 1 z, hzr]; decide
          rw [hf, Finset.sum_singleton]
          have hpow : t ^ (2 * k + 1) = t * (t ^ 2) ^ k := by rw [pow_add, pow_mul]; ring
          linarith
      linarith
  have hgeom := geom_sum_le (t ^ 2) (by positivity) (by nlinarith) K
  have hmul := mul_le_mul_of_nonneg_left hgeom (le_of_lt ht0)
  have hdiv : t * (1 / (1 - t ^ 2)) = t / (1 - t ^ 2) := by ring
  linarith [hblk K]

private lemma two_pow_six_mul_mod9 (k : ℕ) : 2 ^ (6 * k) % 9 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]; decide

private lemma pow_mod9_shift6 (k r z : ℕ) :
    2 ^ (6 * k + r) * z % 9 = 2 ^ r * (z % 9) % 9 := by
  rw [pow_add, Nat.mul_mod, Nat.mul_mod (2 ^ (6 * k)), two_pow_six_mul_mod9, one_mul,
    Nat.mod_mod, Nat.mul_mod (2 ^ r), Nat.mod_mod]

private lemma pow_mod3_shift6 (k r z : ℕ) :
    2 ^ (6 * k + r) * z % 3 = 2 ^ r * (z % 9) % 3 := by
  have h := pow_mod9_shift6 k r z; omega

private abbrev isLegal (z b : ℕ) : Prop := 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ 2 ^ b * z % 9 ≠ 1

private lemma pair_offsets_mod9 (z : ℕ) (hz : z % 3 ≠ 0) :
    ∃ r1 r2 : ℕ, 1 ≤ r1 ∧ r1 < r2 ∧ 3 ≤ r2 ∧ r2 ≤ 6 ∧
      ∀ k : ℕ,
        ({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter
          (isLegal z) = {6 * k + r1, 6 * k + r2} := by
  have hlt : z % 9 < 9 := Nat.mod_lt z (by decide)
  have hA : ∀ k r : ℕ,
      (isLegal z (6 * k + r) ↔
       (0 < 6 * k + r ∧ 2 ^ r * (z % 9) % 3 = 1 ∧ 2 ^ r * (z % 9) % 9 ≠ 1)) := by
    intro k r
    dsimp only [isLegal]
    rw [pow_mod3_shift6 k r z, pow_mod9_shift6 k r z]
  interval_cases hzr : z % 9
  · exfalso; omega
  · refine ⟨2, 4, by omega, by omega, by omega, by omega, fun k => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k _] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k _]; simp)
  · refine ⟨1, 3, by omega, by omega, by omega, by omega, fun k => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k _] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k _]; simp)
  · exfalso; omega
  · refine ⟨2, 6, by omega, by omega, by omega, by omega, fun k => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k _] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k _]; simp)
  · refine ⟨3, 5, by omega, by omega, by omega, by omega, fun k => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k _] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k _]; simp)
  · exfalso; omega
  · refine ⟨4, 6, by omega, by omega, by omega, by omega, fun k => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k _] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k _]; simp)
  · refine ⟨1, 5, by omega, by omega, by omega, by omega, fun k => ?_⟩
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hx⟩ <;> (rw [hA k _] at hx; simp at hx; try simp)
    · rintro (rfl | rfl) <;> (refine ⟨by simp, ?_⟩; rw [hA k _]; simp)

private lemma sum_mod9_le (n z : ℕ) (hz : z % 3 ≠ 0) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∑ b ∈ (Finset.Icc 1 n).filter (isLegal z), t ^ b ≤ (t + t ^ 3) / (1 - t ^ 6) := by
  obtain ⟨r1, r2, hr1, hr12, hr2_ge, _, hblk9⟩ := pair_offsets_mod9 z hz
  set K : ℕ := n / 6 + 1
  have hsub : (Finset.Icc 1 n).filter (isLegal z) ⊆ (Finset.Icc 1 (6 * K)).filter (isLegal z) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    exact ⟨⟨hb.1.1, by omega⟩, hb.2⟩
  have hle1 : ∑ b ∈ (Finset.Icc 1 n).filter (isLegal z), t ^ b ≤
      ∑ b ∈ (Finset.Icc 1 (6 * K)).filter (isLegal z), t ^ b :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hblk : ∀ k : ℕ,
      ∑ b ∈ (Finset.Icc 1 (6 * k)).filter (isLegal z), t ^ b ≤
        (t + t ^ 3) * ∑ m ∈ Finset.range k, (t ^ 6) ^ m := by
    intro k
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
      rw [hsplit, Finset.filter_union, Finset.sum_union hdisj, hblk9 k,
        Finset.sum_pair (by omega), Finset.sum_range_succ, mul_add]
      have ht_le1 : t ≤ 1 := le_of_lt ht1
      have h1 : t ^ (6 * k + r1) ≤ t ^ (6 * k + 1) :=
        pow_le_pow_of_le_one (le_of_lt ht0) ht_le1 (by omega)
      have h2 : t ^ (6 * k + r2) ≤ t ^ (6 * k + 3) :=
        pow_le_pow_of_le_one (le_of_lt ht0) ht_le1 (by omega)
      have heq : t ^ (6 * k + 1) + t ^ (6 * k + 3) = (t + t ^ 3) * (t ^ 6) ^ k := by
        rw [pow_add, pow_add, pow_mul]; ring
      linarith
  have ht6_lt : t ^ 6 < 1 := pow_lt_one₀ (le_of_lt ht0) ht1 (by decide)
  have hgeom := geom_sum_le (t ^ 6) (by positivity) ht6_lt K
  have hmul := mul_le_mul_of_nonneg_left hgeom (show 0 ≤ t + t ^ 3 by positivity)
  have hdiv : (t + t ^ 3) * (1 / (1 - t ^ 6)) = (t + t ^ 3) / (1 - t ^ 6) := by ring
  linarith [hblk K]

private lemma fiber_weight_bound (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ m n z : ℕ, z % 3 ≠ 0 → ∀ S : Finset ℕ,
      (∀ x ∈ S, oddCount n x = m + 1 ∧ iterT n x = z) →
      t ^ n * (S.card : ℝ) ≤ ((t + t ^ 3) / (1 - t ^ 6)) ^ m * (t / (1 - t ^ 2)) := by
  intro m
  induction m with
  | zero =>
    intro n z hz S hS
    simp only [pow_zero, one_mul]
    set B := (Finset.Icc 1 n).filter (fun b => 2 ^ b * z % 3 = 1)
    let f : ℕ → ℕ := fun x => n - lastOdd n x
    have hmaps : Set.MapsTo f (↑S) (↑B) := by
      intro x hx
      obtain ⟨hcnt, hT⟩ := hS x hx
      have hrel := lastOdd_step_rel n x (by omega)
      dsimp only at hrel
      simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_Icc, f]
      rw [hT] at hrel
      exact ⟨⟨hrel.1, hrel.2.1⟩, hrel.2.2.1⟩
    have hinj : Set.InjOn f (↑S) := by
      intro x1 hx1 x2 hx2 hfeq
      obtain ⟨hcnt1, hT1⟩ := hS x1 hx1
      obtain ⟨hcnt2, hT2⟩ := hS x2 hx2
      have hsp1 := lastOdd_spec n x1 (by omega)
      have hsp2 := lastOdd_spec n x2 (by omega)
      have hrel1 := lastOdd_step_rel n x1 (by omega)
      have hrel2 := lastOdd_step_rel n x2 (by omega)
      dsimp only at hsp1 hsp2 hrel1 hrel2
      have hu_eq : lastOdd n x1 = lastOdd n x2 := by dsimp only [f] at hfeq; omega
      have hback1 : iterT (lastOdd n x1) x1 = backStep (n - lastOdd n x1) z := by
        rw [← hT1]; exact hrel1.2.2.2.2
      have hback2 : iterT (lastOdd n x2) x2 = backStep (n - lastOdd n x2) z := by
        rw [← hT2]; exact hrel2.2.2.2.2
      have hev1 : ∀ i < lastOdd n x1, iterT i x1 % 2 = 0 := by
        intro i hi
        by_contra hne
        have hi_odd : iterT i x1 % 2 = 1 := by omega
        have hpos : 0 < oddCount (lastOdd n x1) x1 :=
          Finset.card_pos.mpr ⟨i, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hi, hi_odd⟩⟩
        omega
      have hev2 : ∀ i < lastOdd n x2, iterT i x2 % 2 = 0 := by
        intro i hi
        by_contra hne
        have hi_odd : iterT i x2 % 2 = 1 := by omega
        have hpos : 0 < oddCount (lastOdd n x2) x2 :=
          Finset.card_pos.mpr ⟨i, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hi, hi_odd⟩⟩
        omega
      have hx1_eq := iterT_all_even (lastOdd n x1) x1 hev1
      have hx2_eq := iterT_all_even (lastOdd n x2) x2 hev2
      rw [hx1_eq, hx2_eq, hback1, hback2, hu_eq]
    have hsum1 : t ^ n * (S.card : ℝ) ≤ ∑ x ∈ S, t ^ (f x) := by
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro x hx
      have hfb : f x ≤ n := Nat.sub_le _ _
      exact pow_le_pow_of_le_one (le_of_lt ht0) (le_of_lt ht1) hfb
    have hsum2 : ∑ x ∈ S, t ^ (f x) = ∑ b ∈ S.image f, t ^ b :=
      (Finset.sum_image hinj).symm
    have himg_sub : S.image f ⊆ B := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      exact hmaps hx
    have hsum3 : ∑ b ∈ S.image f, t ^ b ≤ ∑ b ∈ B, t ^ b :=
      Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
    have hsum4 := sum_mod3_le n z hz t ht0 ht1
    linarith
  | succ m ih =>
    intro n z hz S hS
    set B := (Finset.Icc 1 n).filter (isLegal z)
    let f : ℕ → ℕ := fun x => n - lastOdd n x
    have hmaps : ∀ x ∈ S, f x ∈ B := by
      intro x hx
      obtain ⟨hcnt, hT⟩ := hS x hx
      have hsp := lastOdd_spec n x (by omega)
      have hrel := lastOdd_step_rel n x (by omega)
      dsimp only at hsp hrel
      have hu_unit : iterT (lastOdd n x) x % 3 ≠ 0 :=
        iterT_unit_of_oddCount_pos (lastOdd n x) x (by omega)
      have hmod9 : 2 ^ (n - lastOdd n x) * z % 9 ≠ 1 := by
        intro h9
        rw [← hT, ← hrel.2.2.2.1] at h9
        have : iterT (lastOdd n x) x % 3 = 0 := by omega
        exact hu_unit this
      rw [hT] at hrel
      simp only [B, Finset.mem_filter, Finset.mem_Icc, f, isLegal]
      exact ⟨⟨hrel.1, hrel.2.1⟩, hrel.1, hrel.2.2.1, hmod9⟩
    have hpart : (S.card : ℝ) = ∑ b ∈ B, ((S.filter (fun x => f x = b)).card : ℝ) := by
      have := Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := B) hmaps
      exact_mod_cast this
    rw [hpart, Finset.mul_sum]
    have hfiber : ∀ b ∈ B,
        t ^ n * ((S.filter (fun x => f x = b)).card : ℝ) ≤
          t ^ b * (((t + t ^ 3) / (1 - t ^ 6)) ^ m * (t / (1 - t ^ 2))) := by
      intro b hb
      simp only [B, Finset.mem_filter, Finset.mem_Icc, isLegal] at hb
      have hb_le : b ≤ n := hb.1.2
      have htn : t ^ n = t ^ b * t ^ (n - b) := by
        rw [← pow_add, Nat.add_sub_cancel' hb_le]
      rw [htn, mul_assoc]
      have hz' : backStep b z % 3 ≠ 0 := by
        unfold backStep
        have h3 := hb.2.2.1
        have h9 := hb.2.2.2
        omega
      have hrec := ih (n - b) (backStep b z) hz' (S.filter (fun x => f x = b)) (fun x hx => by
        simp only [Finset.mem_filter] at hx
        obtain ⟨hcnt, hT⟩ := hS x hx.1
        have hsp := lastOdd_spec n x (by omega)
        have hrel := lastOdd_step_rel n x (by omega)
        dsimp only at hsp hrel
        have hu_eq : lastOdd n x = n - b := by dsimp only [f] at hx; omega
        rw [← hu_eq]
        refine ⟨by omega, ?_⟩
        have hfb : n - lastOdd n x = b := hx.2; rw [hrel.2.2.2.2, hT, hfb])
      exact mul_le_mul_of_nonneg_left hrec (by positivity)
    have hsum_le : ∑ b ∈ B, t ^ n * ((S.filter (fun x => f x = b)).card : ℝ) ≤
        ∑ b ∈ B, t ^ b * (((t + t ^ 3) / (1 - t ^ 6)) ^ m * (t / (1 - t ^ 2))) :=
      Finset.sum_le_sum hfiber
    rw [← Finset.sum_mul] at hsum_le
    have hB_le := sum_mod9_le n z hz t ht0 ht1
    have h1t6 : 0 < 1 - t ^ 6 := by
      have : t ^ 6 < 1 := pow_lt_one₀ (le_of_lt ht0) ht1 (by decide)
      linarith
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
    have hfac_nn : 0 ≤ ((t + t ^ 3) / (1 - t ^ 6)) ^ m * (t / (1 - t ^ 2)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hB_le hfac_nn
    have hrhs : ((t + t ^ 3) / (1 - t ^ 6)) * (((t + t ^ 3) / (1 - t ^ 6)) ^ m * (t / (1 - t ^ 2))) =
        ((t + t ^ 3) / (1 - t ^ 6)) ^ (m + 1) * (t / (1 - t ^ 2)) := by
      rw [pow_succ]; ring
    linarith

theorem Conjectures.Collatz.GapWeight : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let N : ℕ → ℕ → ℕ := fun n y : ℕ => ((I n).filter (fun x : ℕ => (Tn n x : ℕ) = y)).card; ∀ n k y : ℕ, 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → ∀ t : ℝ, 0 < t → t < 1 → t ^ n * (N n y : ℝ) ≤ ((t + t ^ 3) / (1 - t ^ 6)) ^ (k - 1) * (t / (1 - t ^ 2)))) := by
  classical
  dsimp only
  intro n k y hk hlo hhi hy t ht0 ht1
  set S : Finset ℕ := (Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x => iterT n x = y)
  change t ^ n * (S.card : ℝ) ≤ ((t + t ^ 3) / (1 - t ^ 6)) ^ (k - 1) * (t / (1 - t ^ 2))
  have hS : ∀ x ∈ S, oddCount n x = (k - 1) + 1 ∧ iterT n x = y := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hx
    have hcnt := oddCount_eq_k n k y x hlo hhi hx.1.1 hx.1.2 hx.2
    exact ⟨by omega, hx.2⟩
  exact fiber_weight_bound t ht0 ht1 (k - 1) n y hy S hS
