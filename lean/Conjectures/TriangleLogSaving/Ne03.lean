import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TriangleNe03Aux

def blockVal (m t : ℕ) : ℝ :=
  if t = 0 then 1
  else if t ≤ 2 * m then (if t % 2 = 1 then -2 else 2)
  else if t = 2 * m + 1 then -1
  else 0

lemma blockVal_abs_le_two (m t : ℕ) : |blockVal m t| ≤ 2 := by
  unfold blockVal
  split_ifs <;> norm_num

lemma blockVal_mem_set (m t : ℕ) :
    blockVal m t = -2 ∨ blockVal m t = -1 ∨ blockVal m t = 0 ∨ blockVal m t = 1 ∨ blockVal m t = 2 := by
  unfold blockVal
  split_ifs <;> simp

lemma sum_blockVal_pairs (m : ℕ) :
    ∀ k ≤ m, ∑ t ∈ Finset.range (2 * k + 1), blockVal m t = 1 := by
  intro k hk
  induction k with
  | zero =>
    simp [blockVal]
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
    have ha : blockVal m (2 * k + 1) = -2 := by
      unfold blockVal
      have hle : 2 * k + 1 ≤ 2 * m := by omega
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      simp [hle, hmod]
    have hb : blockVal m (2 * k + 1 + 1) = 2 := by
      unfold blockVal
      have hle : 2 * k + 1 + 1 ≤ 2 * m := by omega
      have hmod : (2 * k + 1 + 1) % 2 ≠ 1 := by omega
      simp [hle, hmod]
    rw [ha, hb]
    ring

lemma sum_blockVal (m : ℕ) (hm : 2 ≤ m) :
    ∑ t ∈ Finset.range (8 * m), blockVal m t = 0 := by
  have hsplit : Finset.range (8 * m) =
      Finset.range (2 * m + 2) ∪ Finset.Ico (2 * m + 2) (8 * m) := by
    ext t
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (2 * m + 2)) (Finset.Ico (2 * m + 2) (8 * m)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail : ∑ t ∈ Finset.Ico (2 * m + 2) (8 * m), blockVal m t = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    simp only [Finset.mem_Ico] at ht
    unfold blockVal
    have h1 : t ≠ 0 := by omega
    have h2 : ¬ (t ≤ 2 * m) := by omega
    have h3 : t ≠ 2 * m + 1 := by omega
    simp [h1, h2, h3]
  rw [htail, add_zero, Finset.sum_range_succ, sum_blockVal_pairs m m le_rfl]
  have hlast : blockVal m (2 * m + 1) = -1 := by
    unfold blockVal
    have h2 : ¬ (2 * m + 1 ≤ 2 * m) := by omega
    simp [h2]
  rw [hlast]
  ring

def sgn (N : ℕ) (ω : Fin N → Bool) (j : ℕ) : ℝ :=
  if h : j < N then (if ω ⟨j, h⟩ then 1 else -1) else 0

lemma sgn_sq {N : ℕ} (ω : Fin N → Bool) {j : ℕ} (hj : j < N) :
    sgn N ω j * sgn N ω j = 1 := by
  unfold sgn
  simp only [hj, ↓reduceDIte]
  cases ω ⟨j, hj⟩ <;> norm_num

lemma sgn_mem {N : ℕ} (ω : Fin N → Bool) {j : ℕ} (hj : j < N) :
    sgn N ω j = 1 ∨ sgn N ω j = -1 := by
  unfold sgn
  simp only [hj, ↓reduceDIte]
  cases ω ⟨j, hj⟩ <;> simp

def R (N : ℕ) (ω : Fin N → Bool) (q : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N - q), sgn N ω j * sgn N ω (j + q)

lemma sum_flip_zero {N : ℕ} (j₁ j₂ q : ℕ) (hq : 1 ≤ q) (h1 : j₁ < N - q) (h2 : j₂ < N - q)
    (hne : j₁ ≠ j₂) :
    ∑ ω : Fin N → Bool, (sgn N ω j₁ * sgn N ω (j₁ + q)) * (sgn N ω j₂ * sgn N ω (j₂ + q)) = 0 := by
  suffices hlt : ∀ a b : ℕ, a < b → b < N - q →
      ∑ ω : Fin N → Bool, (sgn N ω a * sgn N ω (a + q)) * (sgn N ω b * sgn N ω (b + q)) = 0 by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt j₁ j₂ h h2
    · have := hlt j₂ j₁ h h1
      simpa [mul_comm] using this
  intro a b hab hb
  have haN : a < N := by omega
  let idx : Fin N := ⟨a, haN⟩
  let flip : (Fin N → Bool) → (Fin N → Bool) := fun ω => Function.update ω idx (!(ω idx))
  have hinv : Function.Involutive flip := by
    intro ω
    funext k
    by_cases hk : k = idx
    · subst hk
      simp [flip]
    · simp [flip, hk]
  let e : Equiv.Perm (Fin N → Bool) := hinv.toPerm
  have hneg : ∀ ω : Fin N → Bool,
      (sgn N (e ω) a * sgn N (e ω) (a + q)) * (sgn N (e ω) b * sgn N (e ω) (b + q)) =
      -((sgn N ω a * sgn N ω (a + q)) * (sgn N ω b * sgn N ω (b + q))) := by
    intro ω
    have hfa : sgn N (e ω) a = -sgn N ω a := by
      unfold sgn
      simp only [haN, ↓reduceDIte]
      change (if flip ω idx then (1 : ℝ) else -1) = -(if ω idx then (1 : ℝ) else -1)
      simp only [flip, Function.update_self]
      cases ω idx <;> norm_num
    have hother : ∀ c : ℕ, c ≠ a → sgn N (e ω) c = sgn N ω c := by
      intro c hc
      unfold sgn
      by_cases hcN : c < N
      · simp only [hcN, ↓reduceDIte]
        have hne_fin : (⟨c, hcN⟩ : Fin N) ≠ idx := by
          intro heq
          exact hc (congrArg Fin.val heq)
        change (if flip ω ⟨c, hcN⟩ then (1 : ℝ) else -1) = (if ω ⟨c, hcN⟩ then (1 : ℝ) else -1)
        simp only [flip, Function.update_of_ne hne_fin]
      · simp only [hcN, ↓reduceDIte]
    rw [hfa, hother (a + q) (by omega), hother b (by omega), hother (b + q) (by omega)]
    ring
  set S := ∑ ω : Fin N → Bool, (sgn N ω a * sgn N ω (a + q)) * (sgn N ω b * sgn N ω (b + q))
  have hS : S = -S := by
    calc S = ∑ ω : Fin N → Bool,
          (sgn N (e ω) a * sgn N (e ω) (a + q)) * (sgn N (e ω) b * sgn N (e ω) (b + q)) :=
        (Equiv.sum_comp e _).symm
      _ = ∑ ω : Fin N → Bool, -((sgn N ω a * sgn N ω (a + q)) * (sgn N ω b * sgn N ω (b + q))) :=
        Finset.sum_congr rfl fun ω _ => hneg ω
      _ = -S := by rw [Finset.sum_neg_distrib]
  linarith

lemma sum_R_sq_le {N : ℕ} {q : ℕ} (hq : 1 ≤ q) :
    ∑ ω : Fin N → Bool, (R N ω q) ^ 2 ≤ (Fintype.card (Fin N → Bool) : ℝ) * (N : ℝ) := by
  have hexp : ∀ ω : Fin N → Bool,
      (R N ω q) ^ 2 = ∑ j₁ ∈ Finset.range (N - q), ∑ j₂ ∈ Finset.range (N - q),
        (sgn N ω j₁ * sgn N ω (j₁ + q)) * (sgn N ω j₂ * sgn N ω (j₂ + q)) := by
    intro ω
    rw [sq, R, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ j₁ ∈ Finset.range (N - q),
      ∑ ω : Fin N → Bool, ∑ j₂ ∈ Finset.range (N - q),
        (sgn N ω j₁ * sgn N ω (j₁ + q)) * (sgn N ω j₂ * sgn N ω (j₂ + q)) =
      (Fintype.card (Fin N → Bool) : ℝ) := by
    intro j₁ hj₁
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j₁]
    · have h1 : j₁ < N := by have := Finset.mem_range.mp hj₁; omega
      have h2 : j₁ + q < N := by have := Finset.mem_range.mp hj₁; omega
      have hterm : ∀ ω : Fin N → Bool,
          (sgn N ω j₁ * sgn N ω (j₁ + q)) * (sgn N ω j₁ * sgn N ω (j₁ + q)) = 1 := by
        intro ω
        calc (sgn N ω j₁ * sgn N ω (j₁ + q)) * (sgn N ω j₁ * sgn N ω (j₁ + q))
            = (sgn N ω j₁ * sgn N ω j₁) * (sgn N ω (j₁ + q) * sgn N ω (j₁ + q)) := by ring
          _ = 1 * 1 := by rw [sgn_sq ω h1, sgn_sq ω h2]
          _ = 1 := one_mul 1
      simp [hterm]
    · intro j₂ hj₂ hne
      exact sum_flip_zero j₁ j₂ q hq (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) hne.symm
    · intro hnot
      exact (hnot hj₁).elim
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hle : ((N - q : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N q)
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin N → Bool))]

lemma sum_abs_R_le {N : ℕ} {q : ℕ} (hq : 1 ≤ q) :
    ∑ ω : Fin N → Bool, |R N ω q| ≤ (Fintype.card (Fin N → Bool) : ℝ) * Real.sqrt (N : ℝ) := by
  have hcs : (∑ ω : Fin N → Bool, |R N ω q|) ^ 2 ≤
      (Finset.univ : Finset (Fin N → Bool)).card * ∑ ω : Fin N → Bool, |R N ω q| ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  simp only [Finset.card_univ, sq_abs] at hcs
  have h1 := sum_R_sq_le (N := N) hq
  have hcard_nn : (0 : ℝ) ≤ (Fintype.card (Fin N → Bool) : ℝ) := Nat.cast_nonneg _
  have h2 : (∑ ω : Fin N → Bool, |R N ω q|) ^ 2 ≤
      ((Fintype.card (Fin N → Bool) : ℝ) * Real.sqrt (N : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    have hmul := mul_le_mul_of_nonneg_left h1 hcard_nn
    linarith
  have hsum_nn : 0 ≤ ∑ ω : Fin N → Bool, |R N ω q| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hrhs_nn : 0 ≤ (Fintype.card (Fin N → Bool) : ℝ) * Real.sqrt (N : ℝ) := by positivity
  nlinarith

lemma exists_good_signs (N : ℕ) (hN : 1 ≤ N) :
    ∃ ω : Fin N → Bool, ∑ q ∈ Finset.range N, |R N ω q| ≤ 2 * (N : ℝ) * Real.sqrt (N : ℝ) := by
  have htot : ∑ ω : Fin N → Bool, ∑ q ∈ Finset.range N, |R N ω q| ≤
      ∑ _ω : Fin N → Bool, (2 * (N : ℝ) * Real.sqrt (N : ℝ)) := by
    rw [Finset.sum_comm]
    have h0 : ∑ ω : Fin N → Bool, |R N ω 0| = (Fintype.card (Fin N → Bool) : ℝ) * (N : ℝ) := by
      have hR0 : ∀ ω : Fin N → Bool, |R N ω 0| = (N : ℝ) := by
        intro ω
        unfold R
        simp only [Nat.sub_zero, Nat.add_zero]
        have h1 : ∀ j ∈ Finset.range N, sgn N ω j * sgn N ω j = 1 :=
          fun j hj => sgn_sq ω (Finset.mem_range.mp hj)
        rw [Finset.sum_congr rfl h1]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        exact abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)
      simp [hR0]
    have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext q
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnot : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
    rw [hsplit, Finset.sum_insert hnot, h0]
    have hrest : ∑ q ∈ Finset.Ico 1 N, ∑ ω : Fin N → Bool, |R N ω q| ≤
        ∑ _q ∈ Finset.Ico 1 N, ((Fintype.card (Fin N → Bool) : ℝ) * Real.sqrt (N : ℝ)) :=
      Finset.sum_le_sum fun q hq => sum_abs_R_le (Finset.mem_Ico.mp hq).1
    have hcard_Ico : (Finset.Ico 1 N).card = N - 1 := Nat.card_Ico 1 N
    simp only [Finset.sum_const, Finset.card_univ, hcard_Ico, nsmul_eq_mul] at hrest ⊢
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt h1
    have hNm1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card (Fin N → Bool) : ℝ) := Nat.cast_nonneg _
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hsq_nn : (0 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have hbound1 : (Fintype.card (Fin N → Bool) : ℝ) * (N : ℝ) ≤
        (Fintype.card (Fin N → Bool) : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ)) := by
      have : (N : ℝ) ≤ (N : ℝ) * Real.sqrt (N : ℝ) := by nlinarith
      exact mul_le_mul_of_nonneg_left this hcard_nn
    have hbound2 : ((N - 1 : ℕ) : ℝ) * ((Fintype.card (Fin N → Bool) : ℝ) * Real.sqrt (N : ℝ)) ≤
        (N : ℝ) * ((Fintype.card (Fin N → Bool) : ℝ) * Real.sqrt (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hNm1 (mul_nonneg hcard_nn hsq_nn)
    linarith
  obtain ⟨ω, _, hω⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := Fin N → Bool)) htot
  exact ⟨ω, hω⟩

def buildU (m : ℕ) (ω : Fin (2 ^ m) → Bool) (i : ℕ) : ℝ :=
  sgn (2 ^ m) ω (i / (8 * m)) * blockVal m (i % (8 * m))

lemma div_mul_add {q r L : ℕ} (hL : 0 < L) (hr : r < L) :
    (q * L + r) / L = q := by
  rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt hr, Nat.add_zero]

lemma mod_mul_add {q r L : ℕ} (hr : r < L) :
    (q * L + r) % L = r := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

lemma pair_injOn {L : ℕ} (hL : 0 < L) (A B : Finset ℕ) (hB : ∀ t ∈ B, t < L) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * L + p.2) (A ×ˢ B : Finset (ℕ × ℕ)) := by
  intro p1 hp1 p2 hp2 heq
  dsimp only at heq
  have h1 := hB p1.2 (Finset.mem_product.mp hp1).2
  have h2 := hB p2.2 (Finset.mem_product.mp hp2).2
  have hdiv : (p1.1 * L + p1.2) / L = (p2.1 * L + p2.2) / L := congrArg (· / L) heq
  have hmod : (p1.1 * L + p1.2) % L = (p2.1 * L + p2.2) % L := congrArg (· % L) heq
  rw [Nat.mul_comm p1.1 L, Nat.mul_add_div hL, Nat.div_eq_of_lt h1, Nat.add_zero,
    Nat.mul_comm p2.1 L, Nat.mul_add_div hL, Nat.div_eq_of_lt h2, Nat.add_zero] at hdiv
  rw [Nat.mul_comm p1.1 L, Nat.mul_add_mod, Nat.mod_eq_of_lt h1,
    Nat.mul_comm p2.1 L, Nat.mul_add_mod, Nat.mod_eq_of_lt h2] at hmod
  exact Prod.ext hdiv hmod

lemma corr_decomp (m : ℕ) (hm : 2 ≤ m) (ω : Fin (2 ^ m) → Bool) (q s : ℕ)
    (hq : q < 2 ^ m) (hs : s < 8 * m) :
    let L := 8 * m
    let N := 2 ^ m
    let n := N * L
    let r := q * L + s
    (∑ i ∈ Finset.range (n - r), buildU m ω i * buildU m ω (i + r)) =
      R N ω q * (∑ t ∈ Finset.range (L - s), blockVal m t * blockVal m (t + s)) +
      R N ω (q + 1) * (∑ t ∈ Finset.Ico (L - s) L, blockVal m t * blockVal m (t + s - L)) := by
  intro L N n r
  have hLpos : 0 < L := by omega
  have hr_le : r ≤ n := by
    have h1 : (q + 1) * L ≤ N * L := Nat.mul_le_mul_right L hq
    rw [Nat.succ_mul] at h1
    omega
  have hnr : n - r = (N - q) * L - s := by
    change N * L - (q * L + s) = (N - q) * L - s
    rw [Nat.sub_mul]
    omega
  have hS1_eq : Finset.range (n - r) =
      (Finset.range (N - q) ×ˢ Finset.range (L - s)).image (fun p => p.1 * L + p.2) ∪
      (Finset.range (N - (q + 1)) ×ˢ Finset.Ico (L - s) L).image (fun p => p.1 * L + p.2) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_Ico]
    constructor
    · intro hi
      have hq_i : (i / L) * L + i % L = i := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod i L
      have hmod_lt : i % L < L := Nat.mod_lt i hLpos
      by_cases ht : i % L < L - s
      · left
        refine ⟨(i / L, i % L), ⟨?_, ht⟩, hq_i⟩
        have hlt : (i / L) * L < (N - q) * L := by omega
        exact (Nat.mul_lt_mul_right hLpos).mp hlt
      · right
        refine ⟨(i / L, i % L), ⟨?_, ⟨by omega, hmod_lt⟩⟩, hq_i⟩
        rw [hnr] at hi
        have hle_s : s ≤ (N - q) * L := by
          have : 1 * L ≤ (N - q) * L := Nat.mul_le_mul_right L (by omega)
          omega
        have h2 : (i / L + 1) * L < (N - q) * L := by
          rw [Nat.succ_mul]
          omega
        have h3 : i / L + 1 < N - q := (Nat.mul_lt_mul_right hLpos).mp h2
        rw [Nat.sub_add_eq]
        omega
    · rintro (⟨⟨j, t⟩, ⟨hj, ht⟩, rfl⟩ | ⟨⟨j, t⟩, ⟨hj, ht1, ht2⟩, rfl⟩)
      · have hle : j + q + 1 ≤ N := by omega
        have hmul : (j + q + 1) * L ≤ N * L := Nat.mul_le_mul_right L hle
        rw [Nat.succ_mul, Nat.add_mul] at hmul
        change j * L + t < N * L - (q * L + s)
        omega
      · have hle : j + q + 2 ≤ N := by omega
        have hmul : (j + q + 2) * L ≤ N * L := Nat.mul_le_mul_right L hle
        have hmul' : j * L + q * L + L + L ≤ N * L := by
          have : (j + q + 2) * L = j * L + q * L + L + L := by ring
          omega
        change j * L + t < N * L - (q * L + s)
        omega
  have hdisj : Disjoint
      ((Finset.range (N - q) ×ˢ Finset.range (L - s)).image (fun p => p.1 * L + p.2))
      ((Finset.range (N - (q + 1)) ×ˢ Finset.Ico (L - s) L).image (fun p => p.1 * L + p.2)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rcases Finset.mem_image.mp hi1 with ⟨⟨j1, t1⟩, h1, rfl⟩
    rcases Finset.mem_image.mp hi2 with ⟨⟨j2, t2⟩, h2, heq⟩
    have ht1 : t1 < L - s := Finset.mem_range.mp (Finset.mem_product.mp h1).2
    have ht2 := Finset.mem_Ico.mp (Finset.mem_product.mp h2).2
    have hm1 : (j1 * L + t1) % L = t1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hm2 : (j2 * L + t2) % L = t2 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht2.2]
    have := congrArg (· % L) heq
    rw [hm1, hm2] at this
    omega
  rw [hS1_eq, Finset.sum_union hdisj,
    Finset.sum_image (pair_injOn hLpos _ _ fun t ht => by have := Finset.mem_range.mp ht; omega),
    Finset.sum_image (pair_injOn hLpos _ _ fun t ht => (Finset.mem_Ico.mp ht).2),
    Finset.sum_product, Finset.sum_product]
  dsimp only
  congr 1
  · rw [R, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htlt : t < L - s := Finset.mem_range.mp ht
    unfold buildU
    have hd1 : (j * L + t) / L = j := by
      rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hm1 : (j * L + t) % L = t := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have heq2 : j * L + t + r = (j + q) * L + (t + s) := by dsimp [r]; ring
    have hd2 : (j * L + t + r) / L = j + q := by
      rw [heq2, Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hm2 : (j * L + t + r) % L = t + s := by
      rw [heq2, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    change sgn N ω ((j * L + t) / L) * blockVal m ((j * L + t) % L) *
      (sgn N ω ((j * L + t + r) / L) * blockVal m ((j * L + t + r) % L)) = _
    rw [hd1, hm1, hd2, hm2]
    ring
  · rw [R, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htb := Finset.mem_Ico.mp ht
    unfold buildU
    have hd1 : (j * L + t) / L = j := by
      rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt htb.2, Nat.add_zero]
    have hm1 : (j * L + t) % L = t := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt htb.2]
    have heq2 : j * L + t + r = (j + (q + 1)) * L + (t + s - L) := by
      have hts_ge : L ≤ t + s := by omega
      have h1 : j * L + t + (q * L + s) + L = (j + (q + 1)) * L + (t + s) := by ring
      dsimp [r]
      omega
    have hd2 : (j * L + t + r) / L = j + (q + 1) := by
      rw [heq2, Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hm2 : (j * L + t + r) % L = t + s - L := by
      rw [heq2, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    change sgn N ω ((j * L + t) / L) * blockVal m ((j * L + t) % L) *
      (sgn N ω ((j * L + t + r) / L) * blockVal m ((j * L + t + r) % L)) = _
    rw [hd1, hm1, hd2, hm2]
    ring

lemma Q_bound (m : ℕ) (hm : 2 ≤ m) (ω : Fin (2 ^ m) → Bool)
    (hω : ∑ q ∈ Finset.range (2 ^ m), |R (2 ^ m) ω q| ≤ 2 * ((2 ^ m : ℕ) : ℝ) * Real.sqrt ((2 ^ m : ℕ) : ℝ)) :
    (∑ r ∈ Finset.range (8 * m * 2 ^ m),
      |∑ i ∈ Finset.range (8 * m * 2 ^ m - r), buildU m ω i * buildU m ω (i + r)|) ≤
      (128 : ℝ) * ((8 * m * 2 ^ m : ℕ) : ℝ) * Real.sqrt ((m : ℝ) * ((8 * m * 2 ^ m : ℕ) : ℝ)) := by
  let L := 8 * m
  let N := 2 ^ m
  let n := 8 * m * 2 ^ m
  have hn : n = N * L := by dsimp [n, N, L]; ring
  have hLpos : 0 < L := by omega
  have hrange : Finset.range n = (Finset.range N ×ˢ Finset.range L).image (fun p => p.1 * L + p.2) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product]
    constructor
    · intro hr
      refine ⟨(r / L, r % L), ⟨?_, Nat.mod_lt r hLpos⟩, ?_⟩
      · rw [hn] at hr
        exact (Nat.div_lt_iff_lt_mul hLpos).mpr hr
      · rw [Nat.mul_comm]; exact Nat.div_add_mod r L
    · rintro ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩
      dsimp only
      rw [hn]
      have h1 : (q + 1) * L ≤ N * L := Nat.mul_le_mul_right L hq
      rw [Nat.succ_mul] at h1
      omega
  have hrew : (∑ r ∈ Finset.range n, |∑ i ∈ Finset.range (n - r), buildU m ω i * buildU m ω (i + r)|) =
      ∑ q ∈ Finset.range N, ∑ s ∈ Finset.range L,
        |∑ i ∈ Finset.range (n - (q * L + s)), buildU m ω i * buildU m ω (i + (q * L + s))| := by
    rw [hrange, Finset.sum_image (pair_injOn hLpos _ _ fun t ht => Finset.mem_range.mp ht), Finset.sum_product]
  change (∑ r ∈ Finset.range n, |∑ i ∈ Finset.range (n - r), buildU m ω i * buildU m ω (i + r)|) ≤ _
  rw [hrew]
  have hterm_bound : ∀ q ∈ Finset.range N, ∀ s ∈ Finset.range L,
      |∑ i ∈ Finset.range (n - (q * L + s)), buildU m ω i * buildU m ω (i + (q * L + s))| ≤
      4 * (L : ℝ) * (|R N ω q| + |R N ω (q + 1)|) := by
    intro q hq s hs
    have hqlt := Finset.mem_range.mp hq
    have hslt := Finset.mem_range.mp hs
    have hd := corr_decomp m hm ω q s hqlt hslt
    rw [hn]
    rw [hd]
    have hb1 : |∑ t ∈ Finset.range (L - s), blockVal m t * blockVal m (t + s)| ≤ 4 * (L : ℝ) := by
      calc |∑ t ∈ Finset.range (L - s), blockVal m t * blockVal m (t + s)|
          ≤ ∑ t ∈ Finset.range (L - s), |blockVal m t * blockVal m (t + s)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Finset.range (L - s), (4 : ℝ) := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [abs_mul]
            nlinarith [blockVal_abs_le_two m t, blockVal_abs_le_two m (t + s), abs_nonneg (blockVal m t), abs_nonneg (blockVal m (t + s))]
        _ = ((L - s : ℕ) : ℝ) * 4 := by simp
        _ ≤ (L : ℝ) * 4 := by
            have : ((L - s : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Nat.sub_le L s)
            linarith
        _ = 4 * (L : ℝ) := by ring
    have hb2 : |∑ t ∈ Finset.Ico (L - s) L, blockVal m t * blockVal m (t + s - L)| ≤ 4 * (L : ℝ) := by
      calc |∑ t ∈ Finset.Ico (L - s) L, blockVal m t * blockVal m (t + s - L)|
          ≤ ∑ t ∈ Finset.Ico (L - s) L, |blockVal m t * blockVal m (t + s - L)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Finset.Ico (L - s) L, (4 : ℝ) := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [abs_mul]
            nlinarith [blockVal_abs_le_two m t, blockVal_abs_le_two m (t + s - L), abs_nonneg (blockVal m t), abs_nonneg (blockVal m (t + s - L))]
        _ = ((L - (L - s) : ℕ) : ℝ) * 4 := by simp [Nat.card_Ico]
        _ ≤ (L : ℝ) * 4 := by
            have : ((L - (L - s) : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Nat.sub_le L _)
            linarith
        _ = 4 * (L : ℝ) := by ring
    calc |R N ω q * (∑ t ∈ Finset.range (L - s), blockVal m t * blockVal m (t + s)) +
            R N ω (q + 1) * (∑ t ∈ Finset.Ico (L - s) L, blockVal m t * blockVal m (t + s - L))|
        ≤ |R N ω q * (∑ t ∈ Finset.range (L - s), blockVal m t * blockVal m (t + s))| +
          |R N ω (q + 1) * (∑ t ∈ Finset.Ico (L - s) L, blockVal m t * blockVal m (t + s - L))| := abs_add_le _ _
      _ = |R N ω q| * |∑ t ∈ Finset.range (L - s), blockVal m t * blockVal m (t + s)| +
          |R N ω (q + 1)| * |∑ t ∈ Finset.Ico (L - s) L, blockVal m t * blockVal m (t + s - L)| := by rw [abs_mul, abs_mul]
      _ ≤ |R N ω q| * (4 * (L : ℝ)) + |R N ω (q + 1)| * (4 * (L : ℝ)) := by gcongr
      _ = 4 * (L : ℝ) * (|R N ω q| + |R N ω (q + 1)|) := by ring
  have hsum1 : ∑ q ∈ Finset.range N, ∑ s ∈ Finset.range L,
        |∑ i ∈ Finset.range (n - (q * L + s)), buildU m ω i * buildU m ω (i + (q * L + s))| ≤
      ∑ q ∈ Finset.range N, ∑ _s ∈ Finset.range L, (4 * (L : ℝ) * (|R N ω q| + |R N ω (q + 1)|)) :=
    Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun s hs => hterm_bound q hq s hs
  have hshift : ∑ q ∈ Finset.range N, |R N ω (q + 1)| ≤ ∑ q ∈ Finset.range N, |R N ω q| := by
    have hRN : R N ω N = 0 := by simp [R]
    have hsucc : ∑ q ∈ Finset.range N, |R N ω (q + 1)| = (∑ q ∈ Finset.range (N + 1), |R N ω q|) - |R N ω 0| := by
      rw [Finset.sum_range_succ']
      ring
    rw [hsucc, Finset.sum_range_succ, hRN, abs_zero, add_zero]
    linarith [abs_nonneg (R N ω 0)]
  have hmain : ∑ q ∈ Finset.range N, ∑ _s ∈ Finset.range L, (4 * (L : ℝ) * (|R N ω q| + |R N ω (q + 1)|)) ≤
      16 * (L : ℝ) ^ 2 * (N : ℝ) * Real.sqrt (N : ℝ) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsum_le : (∑ q ∈ Finset.range N, |R N ω q|) + ∑ q ∈ Finset.range N, |R N ω (q + 1)| ≤
        4 * (N : ℝ) * Real.sqrt (N : ℝ) := by linarith
    calc (L : ℝ) * (4 * (L : ℝ) * ((∑ q ∈ Finset.range N, |R N ω q|) + ∑ q ∈ Finset.range N, |R N ω (q + 1)|))
        ≤ (L : ℝ) * (4 * (L : ℝ) * (4 * (N : ℝ) * Real.sqrt (N : ℝ))) := by gcongr
      _ = 16 * (L : ℝ) ^ 2 * (N : ℝ) * Real.sqrt (N : ℝ) := by ring
  have hsqrt_comp : (m : ℝ) * Real.sqrt (N : ℝ) ≤ Real.sqrt ((m : ℝ) * (n : ℝ)) := by
    have hmn : (m : ℝ) ^ 2 * (N : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
      have hnR : (n : ℝ) = 8 * (m : ℝ) * (N : ℝ) := by
        rw [hn]; push_cast [L]; ring
      rw [hnR]
      have : (0 : ℝ) ≤ (m : ℝ) ^ 2 * (N : ℝ) := by positivity
      linarith
    calc (m : ℝ) * Real.sqrt (N : ℝ)
        = Real.sqrt ((m : ℝ) ^ 2) * Real.sqrt (N : ℝ) := by rw [Real.sqrt_sq (Nat.cast_nonneg m)]
      _ = Real.sqrt ((m : ℝ) ^ 2 * (N : ℝ)) := (Real.sqrt_mul (sq_nonneg (m : ℝ)) (N : ℝ)).symm
      _ ≤ Real.sqrt ((m : ℝ) * (n : ℝ)) := Real.sqrt_le_sqrt hmn
  have hnR : (n : ℝ) = (L : ℝ) * (N : ℝ) := by rw [hn]; push_cast; ring
  have hLR : (L : ℝ) = 8 * (m : ℝ) := by push_cast [L]; ring
  calc ∑ q ∈ Finset.range N, ∑ s ∈ Finset.range L,
          |∑ i ∈ Finset.range (n - (q * L + s)), buildU m ω i * buildU m ω (i + (q * L + s))|
      ≤ 16 * (L : ℝ) ^ 2 * (N : ℝ) * Real.sqrt (N : ℝ) := le_trans hsum1 hmain
    _ = 128 * (n : ℝ) * ((m : ℝ) * Real.sqrt (N : ℝ)) := by rw [hnR, hLR]; ring
    _ ≤ 128 * (n : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ)) := by
        have hnn : (0 : ℝ) ≤ 128 * (n : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hsqrt_comp hnn

end TriangleNe03Aux

theorem Conjectures.TriangleLogSaving.Ne03 : (open scoped Classical in
let cost := fun (n : ℕ) (u : ℕ → ℝ) (σ : Equiv.Perm (Fin n)) =>
  ∑ i : Fin n, |u i + u (σ i)|
let corr := fun (n : ℕ) (u : ℕ → ℝ) (r : ℕ) =>
  ∑ i ∈ Finset.range (n-r), u i * u (i+r)
let Q := fun (n : ℕ) (u : ℕ → ℝ) => ∑ r ∈ Finset.range n, |corr n u r|
let level := fun (u : ℕ → ℝ) (t : ℝ) (i : ℕ) =>
  if t ≤ u i then (1:ℝ) else if u i ≤ -t then -1 else 0
∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, ∃ m ≥ max 2 b,
  let n : ℕ := 8*m*2^m
  ∃ u : ℕ → ℝ, (∀ i < n, u i ∈ ({-2,-1,0,1,2} : Finset ℝ)) ∧
    (∑ i ∈ Finset.range n, u i) = 0 ∧ Q n u ≤ C*n*Real.sqrt ((m:ℝ)*n) ∧
    (∀ t ∈ ({1,2} : Finset ℝ), ∃ σ : Equiv.Perm (Fin n),
     (∀ i, Nat.dist i.val (σ i).val ≤ 1) ∧ cost n (level u t) σ = 0) ∧
    (∀ σ : Equiv.Perm (Fin n), (∀ i, Nat.dist i.val (σ i).val ≤ m) →
     (2:ℝ)^m ≤ cost n u σ)) := by
  classical
  dsimp only
  refine ⟨128, by norm_num, ?_⟩
  intro b
  let m := max 2 b
  have hm : 2 ≤ m := le_max_left 2 b
  refine ⟨m, le_rfl, ?_⟩
  let L := 8 * m
  let N := 2 ^ m
  let n := 8 * m * 2 ^ m
  have hn : n = N * L := by dsimp [n, N, L]; ring
  have hLpos : 0 < L := by omega
  have hNpos : 1 ≤ N := Nat.one_le_pow m 2 (by decide)
  obtain ⟨ω, hω⟩ := TriangleNe03Aux.exists_good_signs N hNpos
  refine ⟨TriangleNe03Aux.buildU m ω, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    change TriangleNe03Aux.sgn N ω (i / L) * TriangleNe03Aux.blockVal m (i % L) ∈ ({-2, -1, 0, 1, 2} : Finset ℝ)
    have hdiv : i / L < N := (Nat.div_lt_iff_lt_mul hLpos).mpr (by rw [← hn]; exact hi)
    rcases TriangleNe03Aux.sgn_mem ω hdiv with hs | hs <;>
      rcases TriangleNe03Aux.blockVal_mem_set m (i % L) with hb | hb | hb | hb | hb <;>
      simp [hs, hb]
  · have hrange : Finset.range n = (Finset.range N ×ˢ Finset.range L).image (fun p => p.1 * L + p.2) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product]
      constructor
      · intro hi
        refine ⟨(i / L, i % L), ⟨?_, Nat.mod_lt i hLpos⟩, ?_⟩
        · exact (Nat.div_lt_iff_lt_mul hLpos).mpr (by rw [← hn]; exact hi)
        · rw [Nat.mul_comm]; exact Nat.div_add_mod i L
      · rintro ⟨⟨j, t⟩, ⟨hj, ht⟩, rfl⟩
        dsimp only
        rw [hn]
        have h1 : (j + 1) * L ≤ N * L := Nat.mul_le_mul_right L hj
        rw [Nat.succ_mul] at h1
        omega
    change ∑ i ∈ Finset.range n, TriangleNe03Aux.buildU m ω i = 0
    rw [hrange, Finset.sum_image (TriangleNe03Aux.pair_injOn hLpos _ _ fun t ht => Finset.mem_range.mp ht),
      Finset.sum_product]
    dsimp only
    refine Finset.sum_eq_zero fun j _ => ?_
    have hinner : ∀ t ∈ Finset.range L, TriangleNe03Aux.buildU m ω (j * L + t) =
        TriangleNe03Aux.sgn N ω j * TriangleNe03Aux.blockVal m t := by
      intro t ht
      have htlt := Finset.mem_range.mp ht
      unfold TriangleNe03Aux.buildU
      change TriangleNe03Aux.sgn N ω ((j * L + t) / L) * TriangleNe03Aux.blockVal m ((j * L + t) % L) = _
      rw [Nat.mul_comm j L, Nat.mul_add_div hLpos, Nat.div_eq_of_lt htlt, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt htlt]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, TriangleNe03Aux.sum_blockVal m hm, mul_zero]
  · exact TriangleNe03Aux.Q_bound m hm ω hω
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · let f1 : Fin n → Fin n := fun i =>
        let r := i.val % L
        if hr : r < 2 * m + 2 then
          if hmod : r % 2 = 0 then
            ⟨i.val + 1, by
              have hdiv : i.val / L < N := (Nat.div_lt_iff_lt_mul hLpos).mpr (by rw [← hn]; exact i.isLt)
              have hq : (i.val / L) * L + r = i.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod i.val L
              have h1 : (i.val / L + 1) * L ≤ N * L := Nat.mul_le_mul_right L hdiv
              rw [Nat.succ_mul] at h1
              have hL8 : L = 8 * m := rfl
              omega⟩
          else
            ⟨i.val - 1, by omega⟩
        else i
      have hinv1 : Function.Involutive f1 := by
        intro i
        apply Fin.ext
        dsimp only [f1]
        have hq : (i.val / L) * L + i.val % L = i.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod i.val L
        have hL8 : L = 8 * m := rfl
        by_cases hr : i.val % L < 2 * m + 2
        · simp only [hr, ↓reduceDIte]
          by_cases hmod : (i.val % L) % 2 = 0
          · simp only [hmod, ↓reduceDIte]
            have hr1 : (i.val + 1) % L = i.val % L + 1 := by
              have : i.val + 1 = (i.val / L) * L + (i.val % L + 1) := by omega
              rw [this, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hr1_lt : i.val % L + 1 < 2 * m + 2 := by omega
            have hmod1 : ¬ ((i.val % L + 1) % 2 = 0) := by omega
            simp only [hr1, hr1_lt, ↓reduceDIte, hmod1]
            omega
          · simp only [hmod, ↓reduceDIte]
            have hr_pos : 1 ≤ i.val % L := by omega
            have hr1 : (i.val - 1) % L = i.val % L - 1 := by
              have : i.val - 1 = (i.val / L) * L + (i.val % L - 1) := by omega
              rw [this, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hr1_lt : i.val % L - 1 < 2 * m + 2 := by omega
            have hmod1 : (i.val % L - 1) % 2 = 0 := by omega
            simp only [hr1, hr1_lt, ↓reduceDIte, hmod1]
            omega
        · simp only [hr, ↓reduceDIte]
      refine ⟨hinv1.toPerm, ?_, ?_⟩
      · intro i
        change Nat.dist i.val (f1 i).val ≤ 1
        dsimp only [f1]
        split_ifs
        · simp [Nat.dist]
        · simp [Nat.dist]; omega
        · simp [Nat.dist]
      · refine Finset.sum_eq_zero fun i _ => ?_
        change |((if (1 : ℝ) ≤ TriangleNe03Aux.buildU m ω i.val then (1 : ℝ) else if TriangleNe03Aux.buildU m ω i.val ≤ -1 then -1 else 0) +
          (if (1 : ℝ) ≤ TriangleNe03Aux.buildU m ω (f1 i).val then (1 : ℝ) else if TriangleNe03Aux.buildU m ω (f1 i).val ≤ -1 then -1 else 0))| = 0
        have hdiv : i.val / L < N := (Nat.div_lt_iff_lt_mul hLpos).mpr (by rw [← hn]; exact i.isLt)
        have hq : (i.val / L) * L + i.val % L = i.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod i.val L
        have hL8 : L = 8 * m := rfl
        dsimp only [f1]
        by_cases hr : i.val % L < 2 * m + 2
        · simp only [hr, ↓reduceDIte]
          by_cases hmod : (i.val % L) % 2 = 0
          · simp only [hmod, ↓reduceDIte]
            have hd1 : (i.val + 1) / L = i.val / L := by
              rw [show i.val + 1 = (i.val / L) * L + (i.val % L + 1) by omega]
              exact TriangleNe03Aux.div_mul_add hLpos (by omega)
            have hm1 : (i.val + 1) % L = i.val % L + 1 := by
              rw [show i.val + 1 = (i.val / L) * L + (i.val % L + 1) by omega]
              exact TriangleNe03Aux.mod_mul_add (by omega)
            have hb_pos : TriangleNe03Aux.blockVal m (i.val % L) = 1 ∨ TriangleNe03Aux.blockVal m (i.val % L) = 2 := by
              unfold TriangleNe03Aux.blockVal
              by_cases h0 : i.val % L = 0
              · left; simp [h0]
              · right
                have hle : i.val % L ≤ 2 * m := by omega
                have hne1 : (i.val % L) % 2 ≠ 1 := by omega
                simp [h0, hle, hne1]
            have hb_neg : TriangleNe03Aux.blockVal m (i.val % L + 1) = -1 ∨ TriangleNe03Aux.blockVal m (i.val % L + 1) = -2 := by
              unfold TriangleNe03Aux.blockVal
              by_cases hle : i.val % L + 1 ≤ 2 * m
              · right
                have h1 : (i.val % L + 1) % 2 = 1 := by omega
                simp [hle, h1]
              · left
                have heq : i.val % L + 1 = 2 * m + 1 := by omega
                simp [heq]
            unfold TriangleNe03Aux.buildU
            change |((if (1 : ℝ) ≤ TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) then (1 : ℝ) else if TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) ≤ -1 then -1 else 0) +
              (if (1 : ℝ) ≤ TriangleNe03Aux.sgn N ω ((i.val + 1) / L) * TriangleNe03Aux.blockVal m ((i.val + 1) % L) then (1 : ℝ) else if TriangleNe03Aux.sgn N ω ((i.val + 1) / L) * TriangleNe03Aux.blockVal m ((i.val + 1) % L) ≤ -1 then -1 else 0))| = 0
            rw [hd1, hm1]
            rcases TriangleNe03Aux.sgn_mem ω hdiv with hs | hs <;>
              rcases hb_pos with hp | hp <;> rcases hb_neg with hng | hng <;>
              simp [hs, hp, hng] <;> norm_num
          · simp only [hmod, ↓reduceDIte]
            have hr_pos : 1 ≤ i.val % L := by omega
            have hd1 : (i.val - 1) / L = i.val / L := by
              rw [show i.val - 1 = (i.val / L) * L + (i.val % L - 1) by omega]
              exact TriangleNe03Aux.div_mul_add hLpos (by omega)
            have hm1 : (i.val - 1) % L = i.val % L - 1 := by
              rw [show i.val - 1 = (i.val / L) * L + (i.val % L - 1) by omega]
              exact TriangleNe03Aux.mod_mul_add (by omega)
            have hb_neg : TriangleNe03Aux.blockVal m (i.val % L) = -1 ∨ TriangleNe03Aux.blockVal m (i.val % L) = -2 := by
              unfold TriangleNe03Aux.blockVal
              have h0 : i.val % L ≠ 0 := by omega
              by_cases hle : i.val % L ≤ 2 * m
              · right
                have h1 : (i.val % L) % 2 = 1 := by omega
                simp [h0, hle, h1]
              · left
                have heq : i.val % L = 2 * m + 1 := by omega
                simp [heq]
            have hb_pos : TriangleNe03Aux.blockVal m (i.val % L - 1) = 1 ∨ TriangleNe03Aux.blockVal m (i.val % L - 1) = 2 := by
              unfold TriangleNe03Aux.blockVal
              by_cases h0 : i.val % L - 1 = 0
              · left; simp [h0]
              · right
                have hle : i.val % L - 1 ≤ 2 * m := by omega
                have hne1 : (i.val % L - 1) % 2 ≠ 1 := by omega
                simp [h0, hle, hne1]
            unfold TriangleNe03Aux.buildU
            change |((if (1 : ℝ) ≤ TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) then (1 : ℝ) else if TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) ≤ -1 then -1 else 0) +
              (if (1 : ℝ) ≤ TriangleNe03Aux.sgn N ω ((i.val - 1) / L) * TriangleNe03Aux.blockVal m ((i.val - 1) % L) then (1 : ℝ) else if TriangleNe03Aux.sgn N ω ((i.val - 1) / L) * TriangleNe03Aux.blockVal m ((i.val - 1) % L) ≤ -1 then -1 else 0))| = 0
            rw [hd1, hm1]
            rcases TriangleNe03Aux.sgn_mem ω hdiv with hs | hs <;>
              rcases hb_pos with hp | hp <;> rcases hb_neg with hng | hng <;>
              simp [hs, hp, hng] <;> norm_num
        · simp only [hr, ↓reduceDIte]
          have hb0 : TriangleNe03Aux.blockVal m (i.val % L) = 0 := by
            unfold TriangleNe03Aux.blockVal
            have h1 : i.val % L ≠ 0 := by omega
            have h2 : ¬ (i.val % L ≤ 2 * m) := by omega
            have h3 : i.val % L ≠ 2 * m + 1 := by omega
            simp [h1, h2, h3]
          unfold TriangleNe03Aux.buildU
          change |((if (1 : ℝ) ≤ TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) then (1 : ℝ) else if TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) ≤ -1 then -1 else 0) +
            (if (1 : ℝ) ≤ TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) then (1 : ℝ) else if TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) ≤ -1 then -1 else 0))| = 0
          simp [hb0]
          norm_num
    · let f2 : Fin n → Fin n := fun i =>
        let r := i.val % L
        if hr : 1 ≤ r ∧ r ≤ 2 * m then
          if hmod : r % 2 = 1 then
            ⟨i.val + 1, by
              have hdiv : i.val / L < N := (Nat.div_lt_iff_lt_mul hLpos).mpr (by rw [← hn]; exact i.isLt)
              have hq : (i.val / L) * L + r = i.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod i.val L
              have h1 : (i.val / L + 1) * L ≤ N * L := Nat.mul_le_mul_right L hdiv
              rw [Nat.succ_mul] at h1
              have hL8 : L = 8 * m := rfl
              omega⟩
          else
            ⟨i.val - 1, by omega⟩
        else i
      have hinv2 : Function.Involutive f2 := by
        intro i
        apply Fin.ext
        dsimp only [f2]
        have hq : (i.val / L) * L + i.val % L = i.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod i.val L
        have hL8 : L = 8 * m := rfl
        by_cases hr : 1 ≤ i.val % L ∧ i.val % L ≤ 2 * m
        · simp only [hr, and_self, ↓reduceDIte]
          by_cases hmod : (i.val % L) % 2 = 1
          · simp only [hmod, ↓reduceDIte]
            have hr1 : (i.val + 1) % L = i.val % L + 1 := by
              rw [show i.val + 1 = (i.val / L) * L + (i.val % L + 1) by omega]
              exact TriangleNe03Aux.mod_mul_add (by omega)
            have hr1_in : 1 ≤ i.val % L + 1 ∧ i.val % L + 1 ≤ 2 * m := by omega
            have hmod1 : ¬ ((i.val % L + 1) % 2 = 1) := by omega
            simp only [hr1, hr1_in, and_self, ↓reduceDIte, hmod1]
            omega
          · simp only [hmod, ↓reduceDIte]
            have hr1 : (i.val - 1) % L = i.val % L - 1 := by
              rw [show i.val - 1 = (i.val / L) * L + (i.val % L - 1) by omega]
              exact TriangleNe03Aux.mod_mul_add (by omega)
            have hr1_in : 1 ≤ i.val % L - 1 ∧ i.val % L - 1 ≤ 2 * m := by omega
            have hmod1 : (i.val % L - 1) % 2 = 1 := by omega
            simp only [hr1, hr1_in, and_self, ↓reduceDIte, hmod1]
            omega
        · simp only [hr, ↓reduceDIte]
      refine ⟨hinv2.toPerm, ?_, ?_⟩
      · intro i
        change Nat.dist i.val (f2 i).val ≤ 1
        dsimp only [f2]
        split_ifs
        · simp [Nat.dist]
        · simp [Nat.dist]; omega
        · simp [Nat.dist]
      · refine Finset.sum_eq_zero fun i _ => ?_
        change |((if (2 : ℝ) ≤ TriangleNe03Aux.buildU m ω i.val then (1 : ℝ) else if TriangleNe03Aux.buildU m ω i.val ≤ -2 then -1 else 0) +
          (if (2 : ℝ) ≤ TriangleNe03Aux.buildU m ω (f2 i).val then (1 : ℝ) else if TriangleNe03Aux.buildU m ω (f2 i).val ≤ -2 then -1 else 0))| = 0
        have hdiv : i.val / L < N := (Nat.div_lt_iff_lt_mul hLpos).mpr (by rw [← hn]; exact i.isLt)
        have hq : (i.val / L) * L + i.val % L = i.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod i.val L
        have hL8 : L = 8 * m := rfl
        dsimp only [f2]
        by_cases hr : 1 ≤ i.val % L ∧ i.val % L ≤ 2 * m
        · simp only [hr, and_self, ↓reduceDIte]
          by_cases hmod : (i.val % L) % 2 = 1
          · simp only [hmod, ↓reduceDIte]
            have hd1 : (i.val + 1) / L = i.val / L := by
              rw [show i.val + 1 = (i.val / L) * L + (i.val % L + 1) by omega]
              exact TriangleNe03Aux.div_mul_add hLpos (by omega)
            have hm1 : (i.val + 1) % L = i.val % L + 1 := by
              rw [show i.val + 1 = (i.val / L) * L + (i.val % L + 1) by omega]
              exact TriangleNe03Aux.mod_mul_add (by omega)
            have hb1 : TriangleNe03Aux.blockVal m (i.val % L) = -2 := by
              unfold TriangleNe03Aux.blockVal
              have h0 : i.val % L ≠ 0 := by omega
              simp [h0, hr.2, hmod]
            have hb2 : TriangleNe03Aux.blockVal m (i.val % L + 1) = 2 := by
              unfold TriangleNe03Aux.blockVal
              have hle : i.val % L + 1 ≤ 2 * m := by omega
              have hne1 : (i.val % L + 1) % 2 ≠ 1 := by omega
              simp [hle, hne1]
            unfold TriangleNe03Aux.buildU
            change |((if (2 : ℝ) ≤ TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) then (1 : ℝ) else if TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) ≤ -2 then -1 else 0) +
              (if (2 : ℝ) ≤ TriangleNe03Aux.sgn N ω ((i.val + 1) / L) * TriangleNe03Aux.blockVal m ((i.val + 1) % L) then (1 : ℝ) else if TriangleNe03Aux.sgn N ω ((i.val + 1) / L) * TriangleNe03Aux.blockVal m ((i.val + 1) % L) ≤ -2 then -1 else 0))| = 0
            rw [hd1, hm1, hb1, hb2]
            rcases TriangleNe03Aux.sgn_mem ω hdiv with hs | hs <;> simp [hs] <;> norm_num
          · simp only [hmod, ↓reduceDIte]
            have hd1 : (i.val - 1) / L = i.val / L := by
              rw [show i.val - 1 = (i.val / L) * L + (i.val % L - 1) by omega]
              exact TriangleNe03Aux.div_mul_add hLpos (by omega)
            have hm1 : (i.val - 1) % L = i.val % L - 1 := by
              rw [show i.val - 1 = (i.val / L) * L + (i.val % L - 1) by omega]
              exact TriangleNe03Aux.mod_mul_add (by omega)
            have hb1 : TriangleNe03Aux.blockVal m (i.val % L) = 2 := by
              unfold TriangleNe03Aux.blockVal
              have h0 : i.val % L ≠ 0 := by omega
              simp [h0, hr.2, hmod]
            have hb2 : TriangleNe03Aux.blockVal m (i.val % L - 1) = -2 := by
              unfold TriangleNe03Aux.blockVal
              have h0 : i.val % L - 1 ≠ 0 := by omega
              have hle : i.val % L - 1 ≤ 2 * m := by omega
              have h1 : (i.val % L - 1) % 2 = 1 := by omega
              simp [h0, hle, h1]
            unfold TriangleNe03Aux.buildU
            change |((if (2 : ℝ) ≤ TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) then (1 : ℝ) else if TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) ≤ -2 then -1 else 0) +
              (if (2 : ℝ) ≤ TriangleNe03Aux.sgn N ω ((i.val - 1) / L) * TriangleNe03Aux.blockVal m ((i.val - 1) % L) then (1 : ℝ) else if TriangleNe03Aux.sgn N ω ((i.val - 1) / L) * TriangleNe03Aux.blockVal m ((i.val - 1) % L) ≤ -2 then -1 else 0))| = 0
            rw [hd1, hm1, hb1, hb2]
            rcases TriangleNe03Aux.sgn_mem ω hdiv with hs | hs <;> simp [hs] <;> norm_num
        · simp only [hr, ↓reduceDIte]
          have hb_small : TriangleNe03Aux.blockVal m (i.val % L) = 1 ∨ TriangleNe03Aux.blockVal m (i.val % L) = -1 ∨ TriangleNe03Aux.blockVal m (i.val % L) = 0 := by
            unfold TriangleNe03Aux.blockVal
            by_cases h0 : i.val % L = 0
            · left; simp [h0]
            · have hle : ¬ (i.val % L ≤ 2 * m) := by omega
              by_cases h1 : i.val % L = 2 * m + 1
              · right; left; simp [h1]
              · right; right; simp [h0, hle, h1]
          unfold TriangleNe03Aux.buildU
          change |((if (2 : ℝ) ≤ TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) then (1 : ℝ) else if TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) ≤ -2 then -1 else 0) +
            (if (2 : ℝ) ≤ TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) then (1 : ℝ) else if TriangleNe03Aux.sgn N ω (i.val / L) * TriangleNe03Aux.blockVal m (i.val % L) ≤ -2 then -1 else 0))| = 0
          rcases TriangleNe03Aux.sgn_mem ω hdiv with hs | hs <;>
            rcases hb_small with hb | hb | hb <;> simp [hs, hb] <;> norm_num
  · intro σ hσ
    let emb : Fin N → Fin n := fun j =>
      ⟨j.val * L, by
        rw [hn]
        have h1 : (j.val + 1) * L ≤ N * L := Nat.mul_le_mul_right L j.isLt
        rw [Nat.succ_mul] at h1
        omega⟩
    have hemb_inj : Function.Injective emb := by
      intro j1 j2 heq
      apply Fin.ext
      have := congrArg Fin.val heq
      dsimp only [emb] at this
      exact Nat.eq_of_mul_eq_mul_right hLpos this
    let S : Finset (Fin n) := Finset.univ.image emb
    have hcard : S.card = N := by
      rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
    have hge1 : ∀ x ∈ S, (1 : ℝ) ≤ |TriangleNe03Aux.buildU m ω x.val + TriangleNe03Aux.buildU m ω (σ x).val| := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      have hdist : Nat.dist (j.val * L) (σ (emb j)).val ≤ m := hσ (emb j)
      have huj : TriangleNe03Aux.buildU m ω (j.val * L) = TriangleNe03Aux.sgn N ω j.val := by
        unfold TriangleNe03Aux.buildU
        change TriangleNe03Aux.sgn N ω ((j.val * L) / L) * TriangleNe03Aux.blockVal m ((j.val * L) % L) = _
        rw [Nat.mul_div_cancel _ hLpos, Nat.mul_mod_left]
        simp [TriangleNe03Aux.blockVal]
      set k := (σ (emb j)).val
      have hk_div : k / L < N := (Nat.div_lt_iff_lt_mul hLpos).mpr (by rw [← hn]; exact (σ (emb j)).isLt)
      rw [show (emb j).val = j.val * L from rfl, huj]
      rcases lt_trichotomy k (j.val * L) with hlt | heq | hgt
      · have hsub : j.val * L - k ≤ m := by
          have : Nat.dist (j.val * L) k = j.val * L - k := by
            simp [Nat.dist, Nat.sub_eq_zero_of_le hlt.le]
          omega
        have hjpos : 1 ≤ j.val := by
          by_contra h0
          have : j.val = 0 := by omega
          rw [this, zero_mul] at hlt
          omega
        have hkm : k % L = L - (j.val * L - k) := by
          have h2 : j.val * L = (j.val - 1) * L + L := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hjpos]
          have h1 : k = (j.val - 1) * L + (L - (j.val * L - k)) := by omega
          conv_lhs => rw [h1]
          exact TriangleNe03Aux.mod_mul_add (by omega)
        have hbk : TriangleNe03Aux.blockVal m (k % L) = 0 := by
          rw [hkm]
          unfold TriangleNe03Aux.blockVal
          have hL8 : L = 8 * m := rfl
          have h1 : L - (j.val * L - k) ≠ 0 := by omega
          have h2 : ¬ (L - (j.val * L - k) ≤ 2 * m) := by omega
          have h3 : L - (j.val * L - k) ≠ 2 * m + 1 := by omega
          simp [h1, h2, h3]
        unfold TriangleNe03Aux.buildU
        change (1 : ℝ) ≤ |TriangleNe03Aux.sgn N ω j.val + TriangleNe03Aux.sgn N ω (k / L) * TriangleNe03Aux.blockVal m (k % L)|
        rw [hbk, mul_zero, add_zero]
        rcases TriangleNe03Aux.sgn_mem ω j.isLt with hs | hs <;> simp [hs]
      · rw [heq, huj]
        rcases TriangleNe03Aux.sgn_mem ω j.isLt with hs | hs <;> simp [hs] <;> norm_num
      · have hsub : k - j.val * L ≤ m := by
          have : Nat.dist (j.val * L) k = k - j.val * L := by
            simp [Nat.dist, Nat.sub_eq_zero_of_le hgt.le]
          omega
        have hkm : k % L = k - j.val * L := by
          have h1 : k = j.val * L + (k - j.val * L) := by omega
          conv_lhs => rw [h1]
          exact TriangleNe03Aux.mod_mul_add (by omega)
        have hbk : TriangleNe03Aux.blockVal m (k % L) = -2 ∨ TriangleNe03Aux.blockVal m (k % L) = 2 := by
          rw [hkm]
          unfold TriangleNe03Aux.blockVal
          have h1 : k - j.val * L ≠ 0 := by omega
          have h2 : k - j.val * L ≤ 2 * m := by omega
          by_cases hmod : (k - j.val * L) % 2 = 1
          · left; simp [h1, h2, hmod]
          · right; simp [h1, h2, hmod]
        unfold TriangleNe03Aux.buildU
        change (1 : ℝ) ≤ |TriangleNe03Aux.sgn N ω j.val + TriangleNe03Aux.sgn N ω (k / L) * TriangleNe03Aux.blockVal m (k % L)|
        rcases TriangleNe03Aux.sgn_mem ω j.isLt with hs1 | hs1 <;>
          rcases TriangleNe03Aux.sgn_mem ω hk_div with hs2 | hs2 <;>
          rcases hbk with hb | hb <;> simp [hs1, hs2, hb] <;> norm_num
    calc (2 : ℝ) ^ m = (N : ℝ) := by push_cast [N]; rfl
      _ = ∑ _x ∈ S, (1 : ℝ) := by simp [hcard]
      _ ≤ ∑ x ∈ S, |TriangleNe03Aux.buildU m ω x.val + TriangleNe03Aux.buildU m ω (σ x).val| :=
          Finset.sum_le_sum hge1
      _ ≤ ∑ x : Fin n, |TriangleNe03Aux.buildU m ω x.val + TriangleNe03Aux.buildU m ω (σ x).val| :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
