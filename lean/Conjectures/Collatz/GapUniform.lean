import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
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

private lemma stepT_two_mul (u : ℕ) : stepT (2 * u) = u := by
  unfold stepT
  have hev : (2 * u) % 2 = 0 := by omega
  simp only [hev, ite_true]
  omega

private lemma iterT_pow_two_mul (k x : ℕ) : iterT k (2 ^ k * x) = x := by
  induction k generalizing x with
  | zero => simp [iterT]
  | succ k ih =>
    have h1 : iterT (k + 1) (2 ^ (k + 1) * x) = iterT k (stepT (2 ^ (k + 1) * x)) := by
      have := iterT_add k 1 (2 ^ (k + 1) * x)
      simpa [iterT] using this
    have hmul : 2 ^ (k + 1) * x = 2 * (2 ^ k * x) := by
      rw [pow_succ]; ring
    rw [h1, hmul, stepT_two_mul, ih]

private def backStep (b z : ℕ) : ℕ := (2 ^ b * z - 1) / 3

private lemma iterT_backStep (b z : ℕ) (hb : 0 < b) (hmod : 2 ^ b * z % 3 = 1) :
    iterT b (backStep b z) = z := by
  have hpow : 2 ^ b * z = 2 * (2 ^ (b - 1) * z) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb]
    rw [pow_succ]; ring
  have h3 : 3 * backStep b z + 1 = 2 ^ b * z := by unfold backStep; omega
  have hodd : backStep b z % 2 = 1 := by
    have : 3 * backStep b z + 1 = 2 * (2 ^ (b - 1) * z) := by rw [h3, hpow]
    omega
  have hst : stepT (backStep b z) = 2 ^ (b - 1) * z := by
    unfold stepT
    have hne : backStep b z % 2 ≠ 0 := by omega
    simp only [hne, ite_false]
    have : 3 * backStep b z + 1 = 2 * (2 ^ (b - 1) * z) := by rw [h3, hpow]
    omega
  have hiter : iterT b (backStep b z) = iterT (b - 1) (stepT (backStep b z)) := by
    have hsplit : b = (b - 1) + 1 := by omega
    have := iterT_add (b - 1) 1 (backStep b z)
    rw [← hsplit] at this
    simpa [iterT] using this
  rw [hiter, hst, iterT_pow_two_mul]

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

-- Exact recursive count countG m n z (for m + 1 = k odd steps)
private abbrev isLegal (z b : ℕ) : Prop := 0 < b ∧ 2 ^ b * z % 3 = 1 ∧ 2 ^ b * z % 9 ≠ 1

private def countG : ℕ → ℕ → ℕ → ℕ
  | 0, n, z => ((Finset.Icc 1 n).filter (fun b => 2 ^ b * z % 3 = 1)).card
  | m + 1, n, z => ∑ b ∈ (Finset.Icc 1 n).filter (isLegal z), countG m (n - b) (backStep b z)

-- Forward map from gap lists to trajectories, proving exact equality with fiber size!
private def applyList : List ℕ → ℕ → ℕ
  | [], z => z
  | b :: bs, z => applyList bs (backStep b z)

private lemma iterT_backStep_odd (b z : ℕ) (hb : 0 < b) (hmod : 2 ^ b * z % 3 = 1) :
    backStep b z % 2 = 1 ∧ ∀ i, 0 < i → i < b → iterT i (backStep b z) % 2 = 0 := by
  have hpow : 2 ^ b * z = 2 * (2 ^ (b - 1) * z) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb]
    rw [pow_succ]; ring
  have h3 : 3 * backStep b z + 1 = 2 ^ b * z := by unfold backStep; omega
  have hodd : backStep b z % 2 = 1 := by
    have : 3 * backStep b z + 1 = 2 * (2 ^ (b - 1) * z) := by rw [h3, hpow]
    omega
  refine ⟨hodd, fun i hi hib => ?_⟩
  have hst : stepT (backStep b z) = 2 ^ (b - 1) * z := by
    unfold stepT
    have hne : backStep b z % 2 ≠ 0 := by omega
    simp only [hne, ite_false]
    have : 3 * backStep b z + 1 = 2 * (2 ^ (b - 1) * z) := by rw [h3, hpow]
    omega
  have hi1 : iterT i (backStep b z) = iterT (i - 1) (2 ^ (b - 1) * z) := by
    have hsp : i = (i - 1) + 1 := by omega
    conv_lhs => rw [hsp]
    rw [iterT_add]
    change iterT (i - 1) (stepT (backStep b z)) = _
    rw [hst]
  rw [hi1]
  have hpow2 : 2 ^ (b - 1) * z = 2 ^ (i - 1) * (2 ^ (b - i) * z) := by
    rw [← Nat.mul_assoc, ← pow_add]
    congr 2; omega
  rw [hpow2, iterT_pow_two_mul]
  have hbi : 0 < b - i := by omega
  have h2 : 2 ^ (b - i) = 2 * 2 ^ (b - i - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hbi]
    rw [pow_succ]; ring
  rw [h2, Nat.mul_assoc]; omega

private lemma fiber_card_eq_countG : ∀ m n A z : ℕ, 0 < A →
    A * 3 ^ (m + 1) < z → z < 2 * A * 3 ^ (m + 1) → z % 3 ≠ 0 →
    ((Finset.Ico (A * 2 ^ n) (2 * A * 2 ^ n)).filter (fun x => oddCount n x = m + 1 ∧ iterT n x = z)).card =
      countG m n z := by
  intro m
  induction m with
  | zero =>
    intro n A z hA hlo hhi hz
    simp only [countG, zero_add, pow_one] at hlo hhi ⊢
    set S := (Finset.Ico (A * 2 ^ n) (2 * A * 2 ^ n)).filter (fun x => oddCount n x = 1 ∧ iterT n x = z)
    set B := (Finset.Icc 1 n).filter (fun b => 2 ^ b * z % 3 = 1)
    apply Finset.card_bij (fun x _ => n - lastOdd n x)
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hx
      have hrel := lastOdd_step_rel n x (by omega)
      dsimp only at hrel
      rw [hx.2.2] at hrel
      simp only [B, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hrel.1, hrel.2.1⟩, hrel.2.2.1⟩
    · intro x1 hx1 x2 hx2 hfeq
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
      have hsp1 := lastOdd_spec n x1 (by omega)
      have hsp2 := lastOdd_spec n x2 (by omega)
      have hrel1 := lastOdd_step_rel n x1 (by omega)
      have hrel2 := lastOdd_step_rel n x2 (by omega)
      dsimp only at hsp1 hsp2 hrel1 hrel2
      have hu_eq : lastOdd n x1 = lastOdd n x2 := by omega
      have hback1 : iterT (lastOdd n x1) x1 = backStep (n - lastOdd n x1) z := by
        rw [← hx1.2.2]; exact hrel1.2.2.2.2
      have hback2 : iterT (lastOdd n x2) x2 = backStep (n - lastOdd n x2) z := by
        rw [← hx2.2.2]; exact hrel2.2.2.2.2
      have hev1 : ∀ i < lastOdd n x1, iterT i x1 % 2 = 0 := by
        intro i hi; by_contra hne
        have hpos : 0 < oddCount (lastOdd n x1) x1 :=
          Finset.card_pos.mpr ⟨i, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hi, by omega⟩⟩
        omega
      have hev2 : ∀ i < lastOdd n x2, iterT i x2 % 2 = 0 := by
        intro i hi; by_contra hne
        have hpos : 0 < oddCount (lastOdd n x2) x2 :=
          Finset.card_pos.mpr ⟨i, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hi, by omega⟩⟩
        omega
      rw [iterT_all_even (lastOdd n x1) x1 hev1, iterT_all_even (lastOdd n x2) x2 hev2, hback1, hback2, hu_eq]
    · intro b hb
      simp only [B, Finset.mem_filter, Finset.mem_Icc] at hb
      set x : ℕ := 2 ^ (n - b) * backStep b z
      have h3 : 3 * backStep b z + 1 = 2 ^ b * z := by unfold backStep; have := hb.2; omega
      have h2b : 2 ≤ 2 ^ b := by
        have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb.1.1
        simpa using this
      have hblo : A * 2 ^ b < backStep b z := by
        have h1 : A * 3 + 1 ≤ z := by omega
        have h2 : 2 ^ b * (A * 3 + 1) ≤ 2 ^ b * z := Nat.mul_le_mul_left _ h1
        have h3' : 2 ^ b * (A * 3 + 1) = 3 * (A * 2 ^ b) + 2 ^ b := by ring
        omega
      have hbhi : backStep b z < 2 * A * 2 ^ b := by
        have h1 : z + 1 ≤ 2 * A * 3 := by omega
        have h2 : 2 ^ b * (z + 1) ≤ 2 ^ b * (2 * A * 3) := Nat.mul_le_mul_left _ h1
        have h3' : 2 ^ b * (2 * A * 3) = 3 * (2 * A * 2 ^ b) := by ring
        rw [Nat.mul_add, Nat.mul_one] at h2
        omega
      have hxlo : A * 2 ^ n ≤ x := by
        calc A * 2 ^ n = 2 ^ (n - b) * (A * 2 ^ b) := by
              rw [show A * 2 ^ b = 2 ^ b * A by ring, ← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hb.1.2]; ring
          _ ≤ 2 ^ (n - b) * backStep b z := Nat.mul_le_mul_left _ (le_of_lt hblo)
      have hxhi : x < 2 * A * 2 ^ n := by
        calc x = 2 ^ (n - b) * backStep b z := rfl
          _ < 2 ^ (n - b) * (2 * A * 2 ^ b) := Nat.mul_lt_mul_of_pos_left hbhi (Nat.pow_pos (by decide))
          _ = 2 * A * 2 ^ n := by
              rw [show 2 * A * 2 ^ b = 2 ^ b * (2 * A) by ring, ← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hb.1.2]; ring
      have hTx : iterT n x = z := by
        have hsp : n = b + (n - b) := by omega
        conv_lhs => rw [hsp]
        rw [iterT_add, iterT_pow_two_mul (n - b) (backStep b z), iterT_backStep b z hb.1.1 hb.2]
      have hodd_info := iterT_backStep_odd b z hb.1.1 hb.2
      have hfilt : (Finset.range n).filter (fun i => iterT i x % 2 = 1) = {n - b} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hin, hio⟩
          by_cases hlt : i < n - b
          · exfalso
            have hpow : 2 ^ (n - b) * backStep b z = 2 ^ i * (2 ^ (n - b - i) * backStep b z) := by
              rw [← Nat.mul_assoc, ← pow_add]; congr 2; omega
            have hi_eq : iterT i x = 2 ^ (n - b - i) * backStep b z := by
              dsimp only [x]; rw [hpow, iterT_pow_two_mul]
            rw [hi_eq] at hio
            have h2 : 2 ^ (n - b - i) = 2 * 2 ^ (n - b - i - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 0 < n - b - i)]
              rw [pow_succ]; ring
            rw [h2, Nat.mul_assoc] at hio; omega
          · by_cases heq : i = n - b
            · exact heq
            · exfalso
              have hgt : n - b < i := by omega
              have hi_eq : iterT i x = iterT (i - (n - b)) (backStep b z) := by
                have hsp : i = (i - (n - b)) + (n - b) := by omega
                conv_lhs => rw [hsp]
                rw [iterT_add, iterT_pow_two_mul]
              rw [hi_eq] at hio
              have := hodd_info.2 (i - (n - b)) (by omega) (by omega)
              omega
        · rintro rfl
          refine ⟨by omega, ?_⟩
          dsimp only [x]
          rw [iterT_pow_two_mul]
          exact hodd_info.1
      have hcnt : oddCount n x = 1 := by unfold oddCount; rw [hfilt, Finset.card_singleton]
      have hlast : lastOdd n x = n - b := by
        unfold lastOdd
        have hne : ((Finset.range n).filter (fun i => iterT i x % 2 = 1)).Nonempty := by
          rw [hfilt]; exact Finset.singleton_nonempty _
        rw [dif_pos hne]
        simp only [hfilt, Finset.max'_singleton]
      refine ⟨x, ?_, by omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hxlo, hxhi⟩, hcnt, hTx⟩
  | succ m ih =>
    intro n A z hA hlo hhi hz
    set S := (Finset.Ico (A * 2 ^ n) (2 * A * 2 ^ n)).filter (fun x => oddCount n x = m + 2 ∧ iterT n x = z)
    set B := (Finset.Icc 1 n).filter (isLegal z)
    let f : ℕ → ℕ := fun x => n - lastOdd n x
    have hmaps : ∀ x ∈ S, f x ∈ B := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hx
      have hsp := lastOdd_spec n x (by omega)
      have hrel := lastOdd_step_rel n x (by omega)
      dsimp only at hsp hrel
      have hu_unit : iterT (lastOdd n x) x % 3 ≠ 0 := iterT_unit_of_oddCount_pos (lastOdd n x) x (by omega)
      have hmod9 : 2 ^ (n - lastOdd n x) * z % 9 ≠ 1 := by
        intro h9
        rw [← hx.2.2, ← hrel.2.2.2.1] at h9
        have : iterT (lastOdd n x) x % 3 = 0 := by omega
        exact hu_unit this
      rw [hx.2.2] at hrel
      simp only [B, Finset.mem_filter, Finset.mem_Icc, f, isLegal]
      exact ⟨⟨hrel.1, hrel.2.1⟩, hrel.1, hrel.2.2.1, hmod9⟩
    change S.card = ∑ b ∈ B, countG m (n - b) (backStep b z)
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := B) hmaps]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [B, Finset.mem_filter, Finset.mem_Icc, isLegal] at hb
    have h3 : 3 * backStep b z + 1 = 2 ^ b * z := by unfold backStep; have := hb.2.2.1; omega
    have h2b : 2 ≤ 2 ^ b := by
      have : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb.2.1
      simpa using this
    have hlo' : (A * 2 ^ b) * 3 ^ (m + 1) < backStep b z := by
      have hpow : A * 3 ^ (m + 1 + 1) = A * 3 ^ (m + 1) * 3 := by rw [pow_succ]; ring
      rw [hpow] at hlo
      have h1 : A * 3 ^ (m + 1) * 3 + 1 ≤ z := by omega
      have h2 : 2 ^ b * (A * 3 ^ (m + 1) * 3 + 1) ≤ 2 ^ b * z := Nat.mul_le_mul_left _ h1
      have h3' : 2 ^ b * (A * 3 ^ (m + 1) * 3 + 1) = 3 * ((A * 2 ^ b) * 3 ^ (m + 1)) + 2 ^ b := by ring
      omega
    have hhi' : backStep b z < 2 * (A * 2 ^ b) * 3 ^ (m + 1) := by
      have hpow : 2 * A * 3 ^ (m + 1 + 1) = 2 * A * 3 ^ (m + 1) * 3 := by rw [pow_succ]; ring
      rw [hpow] at hhi
      have h1 : z + 1 ≤ 2 * A * 3 ^ (m + 1) * 3 := by omega
      have h2 : 2 ^ b * (z + 1) ≤ 2 ^ b * (2 * A * 3 ^ (m + 1) * 3) := Nat.mul_le_mul_left _ h1
      have h3' : 2 ^ b * (2 * A * 3 ^ (m + 1) * 3) = 3 * (2 * (A * 2 ^ b) * 3 ^ (m + 1)) := by ring
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    have hz' : backStep b z % 3 ≠ 0 := by
      unfold backStep; have := hb.2.2.1; have := hb.2.2.2; omega
    have hrec := ih (n - b) (A * 2 ^ b) (backStep b z) (Nat.mul_pos hA (Nat.pow_pos (by decide))) hlo' hhi' hz'
    rw [← hrec]
    have hA_lo : (A * 2 ^ b) * 2 ^ (n - b) = A * 2 ^ n := by
      rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hb.1.2]
    have hA_hi : 2 * (A * 2 ^ b) * 2 ^ (n - b) = 2 * A * 2 ^ n := by
      rw [show 2 * (A * 2 ^ b) * 2 ^ (n - b) = 2 * A * (2 ^ b * 2 ^ (n - b)) by ring,
        ← pow_add, Nat.add_sub_cancel' hb.1.2]
    rw [hA_lo, hA_hi]
    congr 1
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_Ico, f]
    constructor
    · rintro ⟨⟨⟨hx1, hx2⟩, hcnt, hT⟩, hfb⟩
      have hsp := lastOdd_spec n x (by omega)
      have hrel := lastOdd_step_rel n x (by omega)
      dsimp only at hsp hrel
      have hu_eq : lastOdd n x = n - b := by omega
      refine ⟨⟨hx1, hx2⟩, ?_, ?_⟩
      · rw [← hu_eq]; omega
      · rw [← hu_eq, hrel.2.2.2.2, hT, hfb]
    · rintro ⟨⟨hx1, hx2⟩, hcnt', hT'⟩
      have hodd_info := iterT_backStep_odd b z hb.2.1 hb.2.2.1
      have hTn : iterT n x = z := by
        have hsp : n = b + (n - b) := by omega
        conv_lhs => rw [hsp]
        rw [iterT_add, hT', iterT_backStep b z hb.2.1 hb.2.2.1]
      have hfilt : (Finset.range n).filter (fun i => iterT i x % 2 = 1) =
          ((Finset.range (n - b)).filter (fun i => iterT i x % 2 = 1)) ∪ {n - b} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hin, hio⟩
          by_cases hlt : i < n - b
          · exact Or.inl ⟨hlt, hio⟩
          · by_cases heq : i = n - b
            · exact Or.inr heq
            · exfalso
              have hi_eq : iterT i x = iterT (i - (n - b)) (backStep b z) := by
                have hsp : i = (i - (n - b)) + (n - b) := by omega
                conv_lhs => rw [hsp]
                rw [iterT_add, hT']
              rw [hi_eq] at hio
              have := hodd_info.2 (i - (n - b)) (by omega) (by omega)
              omega
        · rintro (⟨hlt, hio⟩ | rfl)
          · exact ⟨by omega, hio⟩
          · exact ⟨by omega, by rw [hT']; exact hodd_info.1⟩
      have hcnt : oddCount n x = m + 2 := by
        unfold oddCount at hcnt' ⊢
        rw [hfilt, Finset.card_union_of_disjoint (by simp), Finset.card_singleton, hcnt']
      have hlast : lastOdd n x = n - b := by
        unfold lastOdd
        have hne : ((Finset.range n).filter (fun i => iterT i x % 2 = 1)).Nonempty := by
          rw [hfilt]; exact ⟨n - b, by simp⟩
        rw [dif_pos hne]
        apply le_antisymm
        · apply Finset.max'_le
          intro i hi
          rw [hfilt] at hi
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hi
          rcases hi with ⟨hlt, _⟩ | rfl <;> omega
        · apply Finset.le_max'
          rw [hfilt]; simp
      exact ⟨⟨⟨hx1, hx2⟩, hcnt, hTn⟩, by omega⟩

-- Modular periodicity helpers (reused from GapConvex / GapRank)
private lemma two_pow_two_mul_mod3 (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]; decide

private lemma pow_mod3_shift2 (k r z : ℕ) :
    2 ^ (2 * k + r) * z % 3 = 2 ^ r * (z % 3) % 3 := by
  rw [pow_add, Nat.mul_mod, Nat.mul_mod (2 ^ (2 * k)), two_pow_two_mul_mod3, one_mul,
    Nat.mod_mod, Nat.mul_mod (2 ^ r), Nat.mod_mod]

private lemma card_blocks_mod3 (z k : ℕ) (hz : z % 3 ≠ 0) :
    ((Finset.Icc 1 (2 * k)).filter (fun b => 2 ^ b * z % 3 = 1)).card = k := by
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
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih]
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
      rw [hf, Finset.card_singleton]
    · have hf : ({2 * k + 1, 2 * k + 2} : Finset ℕ).filter (fun b => 2 ^ b * z % 3 = 1) = {2 * k + 1} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · rw [pow_mod3_shift2 k 2 z, hzr] at hx; simp at hx
        · rintro rfl; refine ⟨Or.inl rfl, ?_⟩; rw [pow_mod3_shift2 k 1 z, hzr]; decide
      rw [hf, Finset.card_singleton]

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

private lemma pair_offsets_mod9 (z : ℕ) (hz : z % 3 ≠ 0) :
    ∃ r1 r2 : ℕ, 1 ≤ r1 ∧ r1 < r2 ∧ r1 ≤ 4 ∧ 3 ≤ r2 ∧ r2 ≤ 6 ∧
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

-- Hockey-stick identity and GapConvex inequality
private lemma hockey_stick (M r : ℕ) :
    (Finset.range M).sum (fun m => Nat.choose m r) = Nat.choose M (r + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.add_comm]

private lemma choose_convex (r m : ℕ) :
    2 * Nat.choose (m + 1) (r + 1) ≤ Nat.choose m (r + 1) + Nat.choose (m + 2) (r + 1) := by
  have h1 : Nat.choose (m + 1) (r + 1) = Nat.choose m r + Nat.choose m (r + 1) := Nat.choose_succ_succ m r
  have h2 : Nat.choose (m + 2) (r + 1) = Nat.choose (m + 1) r + Nat.choose (m + 1) (r + 1) :=
    Nat.choose_succ_succ (m + 1) r
  have h3 : Nat.choose m r ≤ Nat.choose (m + 1) r := Nat.choose_le_choose r (by omega)
  omega

private lemma gap_convex_bound (n z : ℕ) (hz : z % 3 ≠ 0) (f : ℕ → ℕ)
    (hanti : Antitone f) (hconv : ∀ i : ℕ, 2 * f (i + 1) ≤ f i + f (i + 2))
    (hzero : ∀ i : ℕ, n + 1 < i → f i = 0) :
    3 * (((Finset.Icc 1 n).filter (isLegal z)).sum (fun b => f (b + 1))) ≤
      (Finset.range (n + 2)).sum f := by
  obtain ⟨r1, r2, hr1, hr12, _, hr2_ge, hr2_le, hblk9⟩ := pair_offsets_mod9 z hz
  set K : ℕ := (n + 1) / 6 + 1
  have hle1 : n ≤ 6 * K := by omega
  have hle2 : n + 2 ≤ 6 * K := by omega
  have hsub : (Finset.Icc 1 n).filter (isLegal z) ⊆ (Finset.Icc 1 (6 * K)).filter (isLegal z) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    exact ⟨⟨hb.1.1, le_trans hb.1.2 hle1⟩, hb.2⟩
  have hsum_le : ((Finset.Icc 1 n).filter (isLegal z)).sum (fun b => f (b + 1)) ≤
      ((Finset.Icc 1 (6 * K)).filter (isLegal z)).sum (fun b => f (b + 1)) :=
    Finset.sum_le_sum_of_subset hsub
  have hsum_eq : (Finset.range (6 * K)).sum f = (Finset.range (n + 2)).sum f := by
    symm
    apply Finset.sum_subset (Finset.range_mono hle2)
    intro i _ hi
    rw [Finset.mem_range] at hi
    exact hzero i (by omega)
  have hblk : ∀ k : ℕ,
      3 * (((Finset.Icc 1 (6 * k)).filter (isLegal z)).sum (fun b => f (b + 1))) ≤
        (Finset.range (6 * k)).sum f := by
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
      rw [hsplit, Finset.filter_union, Finset.sum_union hdisj, hblk9 k, Finset.sum_pair (by omega)]
      have h6 : 6 * (k + 1) = (((((6 * k + 1) + 1) + 1) + 1) + 1) + 1 := by omega
      have hrhs : (Finset.range (6 * (k + 1))).sum f = (Finset.range (6 * k)).sum f +
          (f (6 * k) + f (6 * k + 1) + f (6 * k + 2) + f (6 * k + 3) + f (6 * k + 4) + f (6 * k + 5)) := by
        rw [h6]; simp only [Finset.sum_range_succ, Nat.add_assoc, Nat.reduceAdd]
      rw [hrhs]
      have ha1 : f (6 * k + r1 + 1) ≤ f (6 * k + 2) := hanti (by omega)
      have ha2 : f (6 * k + r2 + 1) ≤ f (6 * k + 4) := hanti (by omega)
      have hm01 : f (6 * k + 1) ≤ f (6 * k) := hanti (by omega)
      have hm12 : f (6 * k + 2) ≤ f (6 * k + 1) := hanti (by omega)
      have hc3 : 2 * f (6 * k + 4) ≤ f (6 * k + 3) + f (6 * k + 5) := by
        have := hconv (6 * k + 3); simpa [Nat.add_assoc] using this
      omega
  have := hblk K
  rw [hsum_eq] at this
  omega

-- Main upper bound on 2 * 3 ^ m * countG m n z
private lemma countG_upper : ∀ m n z : ℕ, z % 3 ≠ 0 →
    2 * 3 ^ m * countG m n z ≤ Nat.choose (n + 2 * m + 1) (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro n z hz
    simp only [countG, pow_zero, mul_one, zero_add, Nat.choose_one_right]
    set K : ℕ := (n + 1) / 2
    have hsub : (Finset.Icc 1 n).filter (fun b => 2 ^ b * z % 3 = 1) ⊆
        (Finset.Icc 1 (2 * K)).filter (fun b => 2 ^ b * z % 3 = 1) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      exact ⟨⟨hb.1.1, by omega⟩, hb.2⟩
    have hle := Finset.card_le_card hsub
    rw [card_blocks_mod3 z K hz] at hle
    omega
  | succ m ih =>
    intro n z hz
    simp only [countG]
    set h' : ℕ := m + 1
    have hstep : 2 * 3 ^ (m + 1) * ∑ b ∈ (Finset.Icc 1 n).filter (isLegal z), countG m (n - b) (backStep b z) ≤
        3 * ∑ b ∈ (Finset.Icc 1 n).filter (isLegal z), Nat.choose ((n - b) + 2 * m + 1) h' := by
      have hrew : 2 * 3 ^ (m + 1) = 3 * (2 * 3 ^ m) := by rw [pow_succ]; ring
      rw [hrew, Nat.mul_assoc, Finset.mul_sum]
      apply Nat.mul_le_mul_left 3
      apply Finset.sum_le_sum
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_Icc, isLegal] at hb
      have hz' : backStep b z % 3 ≠ 0 := by unfold backStep; have := hb.2.2.1; have := hb.2.2.2; omega
      exact ih (n - b) (backStep b z) hz'
    let f : ℕ → ℕ := fun i => Nat.choose (n + 2 * h' - i) h'
    have hanti : Antitone f := fun a b hab => Nat.choose_le_choose h' (by omega)
    have hconv : ∀ i : ℕ, 2 * f (i + 1) ≤ f i + f (i + 2) := by
      intro i
      dsimp only [f]
      by_cases hi : i + 2 ≤ n + 2 * h'
      · set M : ℕ := n + 2 * h' - (i + 2)
        have h0 : n + 2 * h' - i = M + 2 := by omega
        have h1 : n + 2 * h' - (i + 1) = M + 1 := by omega
        rw [h0, h1]
        have hcv := choose_convex m M
        dsimp only [h']
        omega
      · have h0 : n + 2 * h' - (i + 1) < h' := by omega
        rw [Nat.choose_eq_zero_of_lt h0]
        omega
    set N' : ℕ := n + h' - 1
    have hzero : ∀ i : ℕ, N' + 1 < i → f i = 0 := by
      intro i hi
      dsimp only [f]
      exact Nat.choose_eq_zero_of_lt (by omega)
    have hsub_sum : ∑ b ∈ (Finset.Icc 1 n).filter (isLegal z), Nat.choose ((n - b) + 2 * m + 1) h' ≤
        ∑ b ∈ (Finset.Icc 1 N').filter (isLegal z), f (b + 1) := by
      have h1 : ∑ b ∈ (Finset.Icc 1 n).filter (isLegal z), Nat.choose ((n - b) + 2 * m + 1) h' =
          ∑ b ∈ (Finset.Icc 1 n).filter (isLegal z), f (b + 1) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc] at hb
        dsimp only [f]
        congr 1; omega
      rw [h1]
      apply Finset.sum_le_sum_of_subset
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      exact ⟨⟨hb.1.1, by omega⟩, hb.2⟩
    have hcvx := gap_convex_bound N' z hz f hanti hconv hzero
    -- Evaluate (Finset.range (N' + 2)).sum f = Nat.choose (n + 2 * h' + 1) (h' + 1)
    have hsum_eval : (Finset.range (N' + 2)).sum f ≤ Nat.choose (n + 2 * h' + 1) (h' + 1) := by
      rw [← hockey_stick (n + 2 * h' + 1) h']
      have hbij : (Finset.range (N' + 2)).sum f =
          ((Finset.range (N' + 2)).image (fun i => n + 2 * h' - i)).sum (fun u => Nat.choose u h') := by
        rw [Finset.sum_image]
        intro a ha b hb heq
        dsimp only at heq
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        omega
      rw [hbij]
      apply Finset.sum_le_sum_of_subset
      intro u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.mem_range] at hi ⊢
      omega
    have hfinal : n + 2 * (m + 1) + 1 = n + 2 * h' + 1 := rfl
    rw [hfinal]
    calc 2 * 3 ^ (m + 1) * ∑ b ∈ (Finset.Icc 1 n).filter (isLegal z), countG m (n - b) (backStep b z)
        ≤ 3 * ∑ b ∈ (Finset.Icc 1 n).filter (isLegal z), Nat.choose ((n - b) + 2 * m + 1) h' := hstep
      _ ≤ 3 * ∑ b ∈ (Finset.Icc 1 N').filter (isLegal z), f (b + 1) := Nat.mul_le_mul_left 3 hsub_sum
      _ ≤ (Finset.range (N' + 2)).sum f := hcvx
      _ ≤ Nat.choose (n + 2 * h' + 1) (h' + 1) := hsum_eval

-- Main lower bound on 2 * 3 ^ m * countG m n z
private lemma countG_lower : ∀ m n z : ℕ, z % 3 ≠ 0 →
    Nat.choose (n + 2 - 3 * (m + 1)) (m + 1) ≤ 2 * 3 ^ m * countG m n z := by
  intro m
  induction m with
  | zero =>
    intro n z hz
    simp only [countG, pow_zero, mul_one, zero_add, Nat.choose_one_right]
    set K : ℕ := n / 2
    have hsub : (Finset.Icc 1 (2 * K)).filter (fun b => 2 ^ b * z % 3 = 1) ⊆
        (Finset.Icc 1 n).filter (fun b => 2 ^ b * z % 3 = 1) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      exact ⟨⟨hb.1.1, by omega⟩, hb.2⟩
    have hle := Finset.card_le_card hsub
    rw [card_blocks_mod3 z K hz] at hle
    omega
  | succ m ih =>
    intro n z hz
    set h' : ℕ := m + 1
    set M : ℕ := n + 2 - 3 * (h' + 1)
    by_cases hM : M < h' + 1
    · rw [Nat.choose_eq_zero_of_lt hM]; exact Nat.zero_le _
    · change Nat.choose M (h' + 1) ≤ 2 * 3 ^ (m + 1) * ∑ b ∈ (Finset.Icc 1 n).filter (isLegal z), countG m (n - b) (backStep b z)
      have hstep : 3 * ∑ b ∈ (Finset.Icc 1 n).filter (isLegal z), Nat.choose ((n - b) + 2 - 3 * h') h' ≤
          2 * 3 ^ (m + 1) * ∑ b ∈ (Finset.Icc 1 n).filter (isLegal z), countG m (n - b) (backStep b z) := by
        have hrew : 2 * 3 ^ (m + 1) = 3 * (2 * 3 ^ m) := by rw [pow_succ]; ring
        rw [hrew, Nat.mul_assoc]
        apply Nat.mul_le_mul_left 3
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_Icc, isLegal] at hb
        have hz' : backStep b z % 3 ≠ 0 := by unfold backStep; have := hb.2.2.1; have := hb.2.2.2; omega
        exact ih (n - b) (backStep b z) hz'
      obtain ⟨r1, r2, hr1, hr12, hr1_le, hr2_ge, hr2_le, hblk9⟩ := pair_offsets_mod9 z hz
      let g : ℕ → ℕ := fun i => Nat.choose (M - 1 - i) h'
      set K : ℕ := n / 6
      have hsubK : (Finset.Icc 1 (6 * K)).filter (isLegal z) ⊆ (Finset.Icc 1 n).filter (isLegal z) := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
        exact ⟨⟨hb.1.1, by omega⟩, hb.2⟩
      have hblk_low : ∀ k : ℕ, 6 * k ≤ n →
          (Finset.range (6 * k)).sum g ≤
            3 * ∑ b ∈ (Finset.Icc 1 (6 * k)).filter (isLegal z), Nat.choose ((n - b) + 2 - 3 * h') h' := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          have hsplit : Finset.Icc 1 (6 * (k + 1)) =
              Finset.Icc 1 (6 * k) ∪ {6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
          have hdisj : Disjoint ((Finset.Icc 1 (6 * k)).filter (isLegal z))
              (({6 * k + 1, 6 * k + 2, 6 * k + 3, 6 * k + 4, 6 * k + 5, 6 * k + 6} : Finset ℕ).filter (isLegal z)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
            omega
          rw [hsplit, Finset.filter_union, Finset.sum_union hdisj, hblk9 k, Finset.sum_pair (by omega)]
          have h6 : 6 * (k + 1) = (((((6 * k + 1) + 1) + 1) + 1) + 1) + 1 := by omega
          have hlhs : (Finset.range (6 * (k + 1))).sum g = (Finset.range (6 * k)).sum g +
              (g (6 * k) + g (6 * k + 1) + g (6 * k + 2) + g (6 * k + 3) + g (6 * k + 4) + g (6 * k + 5)) := by
            rw [h6]; simp only [Finset.sum_range_succ, Nat.add_assoc, Nat.reduceAdd]
          rw [hlhs]
          have hg_anti : Antitone g := fun a b hab => Nat.choose_le_choose h' (by omega)
          have h1 : g (6 * k) ≤ Nat.choose ((n - (6 * k + r1)) + 2 - 3 * h') h' :=
            Nat.choose_le_choose h' (by omega)
          have h2 : g (6 * k + 2) ≤ Nat.choose ((n - (6 * k + r2)) + 2 - 3 * h') h' :=
            Nat.choose_le_choose h' (by omega)
          have hm1 : g (6 * k + 1) ≤ g (6 * k) := hg_anti (by omega)
          have hm2 : g (6 * k + 2) ≤ g (6 * k) := hg_anti (by omega)
          have hm3 : g (6 * k + 3) ≤ g (6 * k + 2) := hg_anti (by omega)
          have hm4 : g (6 * k + 4) ≤ g (6 * k + 2) := hg_anti (by omega)
          have hm5 : g (6 * k + 5) ≤ g (6 * k + 2) := hg_anti (by omega)
          have hih := ihk (by omega)
          omega
      have hchoose_le : Nat.choose M (h' + 1) ≤ (Finset.range (6 * K)).sum g := by
        rw [← hockey_stick M h']
        -- Rewrite range M sum by i ↦ M - 1 - i; all terms with i ≥ 6 * K have M - 1 - i < h', hence choose = 0!
        have hrev : (Finset.range M).sum (fun u => Nat.choose u h') = (Finset.range M).sum g := by
          symm
          have himg : (Finset.range M).image (fun i => M - 1 - i) = Finset.range M := by
            ext u
            simp only [Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨i, hi, rfl⟩; omega
            · intro hu; exact ⟨M - 1 - u, by omega, by omega⟩
          calc (Finset.range M).sum g
              = ((Finset.range M).image (fun i => M - 1 - i)).sum (fun u => Nat.choose u h') := by
                  rw [Finset.sum_image]
                  intro a ha b hb heq
                  dsimp only at heq
                  rw [Finset.mem_coe, Finset.mem_range] at ha hb
                  omega
            _ = (Finset.range M).sum (fun u => Nat.choose u h') := by rw [himg]
        rw [hrev]
        by_cases hMle : M ≤ 6 * K
        · exact Finset.sum_le_sum_of_subset (Finset.range_mono hMle)
        · have hsubM : Finset.range (6 * K) ⊆ Finset.range M := Finset.range_mono (by omega)
          have heq : (Finset.range (6 * K)).sum g = (Finset.range M).sum g := by
            apply Finset.sum_subset hsubM
            intro i _ hi
            rw [Finset.mem_range] at hi
            exact Nat.choose_eq_zero_of_lt (by omega)
          omega
      have hsub_le : ∑ b ∈ (Finset.Icc 1 (6 * K)).filter (isLegal z), Nat.choose ((n - b) + 2 - 3 * h') h' ≤
          ∑ b ∈ (Finset.Icc 1 n).filter (isLegal z), Nat.choose ((n - b) + 2 - 3 * h') h' :=
        Finset.sum_le_sum_of_subset hsubK
      have h6K : 6 * K ≤ n := by omega
      have hlow := hblk_low K h6K
      omega

theorem Conjectures.Collatz.GapUniform : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let N : ℕ → ℕ → ℕ := fun n y : ℕ => ((I n).filter (fun x : ℕ => (Tn n x : ℕ) = y)).card; let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ n k y : ℕ, 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → Nat.choose (n + 2 - 3 * k) k ≤ q k * N n y ∧ q k * N n y ≤ Nat.choose (n + 2 * k - 1) k)) := by
  classical
  dsimp only
  intro n k y hk hlo hhi hy
  set m : ℕ := k - 1
  have hkm : k = m + 1 := by omega
  have hN_eq : ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x => iterT n x = y)).card =
      ((Finset.Ico (1 * 2 ^ n) (2 * 1 * 2 ^ n)).filter (fun x => oddCount n x = m + 1 ∧ iterT n x = y)).card := by
    congr 1
    ext x
    simp only [one_mul, mul_one, Finset.mem_filter, Finset.mem_Ico]
    have h2 : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ]; ring
    rw [h2]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hT⟩
      have hcnt := oddCount_eq_k n k y x hlo hhi hx1 hx2 hT
      exact ⟨⟨hx1, hx2⟩, by omega, hT⟩
    · rintro ⟨⟨hx1, hx2⟩, _, hT⟩
      exact ⟨⟨hx1, hx2⟩, hT⟩
  have hcount : ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x => iterT n x = y)).card = countG m n y := by
    rw [hN_eq]
    apply fiber_card_eq_countG m n 1 y (by decide)
    · simpa [hkm] using hlo
    · simpa [hkm] using hhi
    · exact hy
  change Nat.choose (n + 2 - 3 * k) k ≤ 2 * 3 ^ (k - 1) * ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x => iterT n x = y)).card ∧
    2 * 3 ^ (k - 1) * ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x => iterT n x = y)).card ≤ Nat.choose (n + 2 * k - 1) k
  rw [hcount]
  constructor
  · have hlow := countG_lower m n y hy
    rwa [← hkm] at hlow
  · have hup := countG_upper m n y hy
    have harg : n + 2 * m + 1 = n + 2 * k - 1 := by omega
    rw [harg, ← hkm] at hup
    exact hup
