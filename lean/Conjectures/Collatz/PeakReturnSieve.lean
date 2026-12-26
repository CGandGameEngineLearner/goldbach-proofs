import Mathlib

namespace Conjectures.Collatz.PeakReturnSieveAux

open scoped BigOperators
open scoped Classical

private def TT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def XX : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => TT y) i

private def WW (t x : ℕ) : ℕ := ((Finset.range t).filter (fun i => XX i x % 2 = 1)).card

private def GG (t x : ℕ) : Prop :=
  0 < t ∧ 1 < x ∧ 1 < XX t x ∧ x ≠ XX t x ∧ x % 2 = 1 ∧ XX t x % 2 = 1 ∧
  x % 3 ≠ 0 ∧ XX t x % 3 ≠ 0 ∧ 2 * max x (XX t x) ≤ 3 * min x (XX t x) + 1 ∧
  (∀ i : ℕ, 0 < i → i < t → max x (XX t x) < XX i x)

private def RR (m a b : ℕ) : Prop :=
  0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b

private def Good (t x v : ℕ) : Prop :=
  max x (XX t x) < v ∧ v % 2 = 1 ∧ v % 3 ≠ 0 ∧ (∀ i : ℕ, i ≤ t → XX i x ≠ v)

/-! ### Basic iteration lemmas for XX -/

private lemma XX_zero (x : ℕ) : XX 0 x = x := rfl

private lemma XX_succ (i x : ℕ) : XX (i + 1) x = TT (XX i x) := rfl

private lemma XX_add (a b x : ℕ) : XX (a + b) x = XX a (XX b x) := by
  induction a with
  | zero => simp [XX]
  | succ a ih =>
      have h : a + 1 + b = (a + b) + 1 := by omega
      rw [h, XX_succ, ih, XX_succ]

private lemma XX_add' (a b x : ℕ) : XX (a + b) x = XX b (XX a x) := by
  rw [add_comm, XX_add]

private lemma TT_of_even {x : ℕ} (h : x % 2 = 0) : TT x = x / 2 := by
  simp [TT, h]

private lemma TT_of_odd {x : ℕ} (h : x % 2 = 1) : TT x = (3 * x + 1) / 2 := by
  have h0 : ¬ (x % 2 = 0) := by omega
  simp [TT, h0]

private lemma two_mul_TT_even {x : ℕ} (h : x % 2 = 0) : 2 * TT x = x := by
  rw [TT_of_even h]
  have hd := Nat.div_add_mod x 2
  omega

private lemma two_mul_TT_odd {x : ℕ} (h : x % 2 = 1) : 2 * TT x = 3 * x + 1 := by
  rw [TT_of_odd h]
  have hd := Nat.div_add_mod (3 * x + 1) 2
  have hm : (3 * x + 1) % 2 = 0 := by omega
  omega

private lemma TT_pos {x : ℕ} (h : 0 < x) : 0 < TT x := by
  by_cases h0 : x % 2 = 0
  · rw [TT_of_even h0]; omega
  · have h1 : x % 2 = 1 := by omega
    rw [TT_of_odd h1]; omega

/-! ### Counting odd inputs -/

private lemma WW_succ (n x : ℕ) :
    WW (n + 1) x = WW n x + (if XX n x % 2 = 1 then 1 else 0) := by
  unfold WW
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : XX n x % 2 = 1
  · rw [if_pos h]
    have hmem : n ∉ (Finset.range n).filter (fun i => XX i x % 2 = 1) := by
      simp
    rw [Finset.card_insert_of_notMem hmem]
    simp [h]
  · rw [if_neg h]
    simp [h]

private lemma WW_le (n x : ℕ) : WW n x ≤ n := by
  unfold WW
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma WW_zero (x : ℕ) : WW 0 x = 0 := by simp [WW]

private lemma WW_shift (m n x : ℕ) : WW (m + n) x = WW m x + WW n (XX m x) := by
  induction n with
  | zero => simp [WW]
  | succ n ih =>
      have h1 : m + (n + 1) = (m + n) + 1 := by omega
      rw [h1, WW_succ, ih, WW_succ, XX_add']
      omega

private lemma WW_mono {m n x : ℕ} (h : m ≤ n) : WW m x ≤ WW n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [WW_shift]
  omega

private lemma WW_pos {s a : ℕ} (hs : 1 ≤ s) (ha : a % 2 = 1) : 1 ≤ WW s a := by
  have hmem : (0 : ℕ) ∈ (Finset.range s).filter (fun i => XX i a % 2 = 1) := by
    simp [ha, XX_zero, Nat.lt_of_lt_of_le Nat.zero_lt_one hs]
  have := Finset.card_pos.mpr ⟨0, hmem⟩
  simpa [WW] using this

/-! ### Weighted additive formula bounds -/

private def QQ (n a : ℕ) : ℤ := (2 : ℤ) ^ n * (XX n a : ℤ) - (3 : ℤ) ^ (WW n a) * (a : ℤ)

private lemma pow2_le_pow3 (k : ℕ) : (2 : ℤ) ^ k ≤ (3 : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ]
      nlinarith [ih, pow_nonneg (by norm_num : (0:ℤ) ≤ 2) k]

private lemma QQ_bounds (n a : ℕ) :
    (3 : ℤ) ^ (WW n a) - (2 : ℤ) ^ (WW n a) ≤ QQ n a ∧
    QQ n a ≤ (2 : ℤ) ^ (n - WW n a) * ((3 : ℤ) ^ (WW n a) - (2 : ℤ) ^ (WW n a)) := by
  induction n with
  | zero =>
      have h0 : WW 0 a = 0 := WW_zero a
      have hXX0 : XX 0 a = a := XX_zero a
      constructor <;> simp [QQ, h0, hXX0]
  | succ n ih =>
      rcases ih with ⟨hlo, hhi⟩
      have hle : WW n a ≤ n := WW_le n a
      by_cases hpar : XX n a % 2 = 1
      · have hWW : WW (n + 1) a = WW n a + 1 := by
          rw [WW_succ]; simp [hpar]
        have h2 : 2 * (XX (n + 1) a : ℤ) = 3 * (XX n a : ℤ) + 1 := by
          have h := two_mul_TT_odd hpar
          rw [XX_succ]
          exact_mod_cast h
        have hQ : QQ (n + 1) a = 3 * QQ n a + (2 : ℤ) ^ n := by
          have h1 : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by rw [pow_succ]; ring
          have h3 : (3 : ℤ) ^ (WW n a + 1) = 3 * (3 : ℤ) ^ (WW n a) := by rw [pow_succ]; ring
          have hQ2 : QQ (n + 1) a = (2:ℤ)^n * (2 * (XX (n+1) a : ℤ)) - 3^(WW n a + 1) * (a:ℤ) := by
            unfold QQ
            rw [h1, hWW]
            ring
          rw [hQ2, h2]
          unfold QQ
          rw [h3]
          ring
        rw [hQ, hWW]
        constructor
        · have hp : (2 : ℤ) ^ (WW n a) ≤ (2 : ℤ) ^ n := by
            exact pow_le_pow_right₀ (by norm_num) hle
          have h3 : (3 : ℤ) ^ (WW n a + 1) = 3 * (3 : ℤ) ^ (WW n a) := by rw [pow_succ]; ring
          have h2' : (2 : ℤ) ^ (WW n a + 1) = 2 * (2 : ℤ) ^ (WW n a) := by rw [pow_succ]; ring
          rw [h3, h2']
          nlinarith
        · have hsub : n + 1 - (WW n a + 1) = n - WW n a := by omega
          have h3 : (3 : ℤ) ^ (WW n a + 1) = 3 * (3 : ℤ) ^ (WW n a) := by rw [pow_succ]; ring
          have h2' : (2 : ℤ) ^ (WW n a + 1) = 2 * (2 : ℤ) ^ (WW n a) := by rw [pow_succ]; ring
          have h2n : (2 : ℤ) ^ n = (2 : ℤ) ^ (n - WW n a) * (2 : ℤ) ^ (WW n a) := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          rw [hsub, h3, h2', h2n]
          nlinarith [hhi, pow_nonneg (by norm_num : (0:ℤ) ≤ 2) (n - WW n a)]
      · have h0 : XX n a % 2 = 0 := by omega
        have hWW : WW (n + 1) a = WW n a := by
          rw [WW_succ]; simp [hpar]
        have h2 : 2 * (XX (n + 1) a : ℤ) = (XX n a : ℤ) := by
          have h := two_mul_TT_even h0
          rw [XX_succ]
          exact_mod_cast h
        have hQ : QQ (n + 1) a = QQ n a := by
          have h1 : (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n := by rw [pow_succ]; ring
          have hQ2 : QQ (n + 1) a = (2:ℤ)^n * (2 * (XX (n+1) a : ℤ)) - 3^(WW n a) * (a:ℤ) := by
            unfold QQ
            rw [h1, hWW]
            ring
          rw [hQ2, h2]
          unfold QQ
          ring
        rw [hQ, hWW]
        constructor
        · exact hlo
        · have hstep : (2 : ℤ) ^ (n - WW n a) ≤ (2 : ℤ) ^ (n + 1 - WW n a) := by
            apply pow_le_pow_right₀ (by norm_num)
            omega
          have hnn : (0:ℤ) ≤ (3 : ℤ) ^ (WW n a) - (2 : ℤ) ^ (WW n a) := by
            linarith [pow2_le_pow3 (WW n a)]
          exact hhi.trans (mul_le_mul_of_nonneg_right hstep hnn)

private lemma pow3_sub_pow2_ge_one (k : ℕ) (hk : 1 ≤ k) :
    (1:ℤ) ≤ (3:ℤ)^k - (2:ℤ)^k := by
  induction k with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0; norm_num
      · have hik := ih hkpos
        have h2k : (1:ℤ) ≤ (2:ℤ)^k := by
          have : (1:ℤ) ≤ (2:ℤ)^k := one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2)
          exact this
        rw [pow_succ, pow_succ]
        nlinarith

private lemma QQ_lower {n a : ℕ} (hpos : 0 < WW n a) :
    (3 : ℤ) ^ (WW n a) * (a : ℤ) + 1 ≤ (2 : ℤ) ^ n * (XX n a : ℤ) := by
  have h := (QQ_bounds n a).1
  unfold QQ at h
  have hpos' : (1:ℤ) ≤ (3 : ℤ) ^ (WW n a) - (2 : ℤ) ^ (WW n a) :=
    pow3_sub_pow2_ge_one (WW n a) hpos
  linarith

/-! ### Product identity along a segment starting at an odd input -/

private lemma filter_odd_succ (a n : ℕ) :
    (Finset.range (n + 1)).filter (fun i => XX i a % 2 = 1)
      = if XX n a % 2 = 1 then insert n ((Finset.range n).filter (fun i => XX i a % 2 = 1))
        else (Finset.range n).filter (fun i => XX i a % 2 = 1) := by
  rw [Finset.range_add_one, Finset.filter_insert]

private lemma filter_odd_neq0_succ (a n : ℕ) :
    (Finset.range (n + 1)).filter (fun i => XX i a % 2 = 1 ∧ i ≠ 0)
      = if XX n a % 2 = 1 ∧ n ≠ 0 then insert n ((Finset.range n).filter (fun i => XX i a % 2 = 1 ∧ i ≠ 0))
        else (Finset.range n).filter (fun i => XX i a % 2 = 1 ∧ i ≠ 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]

private lemma prod_ident (a : ℕ) (ha : a % 2 = 1) :
    ∀ n : ℕ, 1 ≤ n →
      ∏ i ∈ (Finset.range n).filter (fun i => XX i a % 2 = 1), (3 * XX i a + 1)
        = 2 ^ n * XX n a *
            ∏ i ∈ (Finset.range n).filter (fun i => XX i a % 2 = 1 ∧ i ≠ 0), XX i a := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
      intro hn
      by_cases h0 : n = 0
      · subst h0
        have hF : (Finset.range 1).filter (fun i => XX i a % 2 = 1) = {0} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hi, ho⟩; omega
          · rintro rfl; exact ⟨by omega, by simpa [XX_zero] using ha⟩
        have hG : (Finset.range 1).filter (fun i => XX i a % 2 = 1 ∧ i ≠ 0) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
          rintro ⟨hi, _, hne⟩; omega
        rw [hF, hG]
        simp only [Finset.prod_singleton, Finset.prod_empty, mul_one]
        have h2 := two_mul_TT_odd ha
        show 3 * XX 0 a + 1 = 2 * XX 1 a
        rw [XX_zero]
        exact h2.symm
      · have hn1 : 1 ≤ n := by omega
        have ih' := ih hn1
        by_cases hpar : XX n a % 2 = 1
        · have hF : (Finset.range (n + 1)).filter (fun i => XX i a % 2 = 1)
              = insert n ((Finset.range n).filter (fun i => XX i a % 2 = 1)) := by
            rw [filter_odd_succ]; simp [hpar]
          have hG : (Finset.range (n + 1)).filter (fun i => XX i a % 2 = 1 ∧ i ≠ 0)
              = insert n ((Finset.range n).filter (fun i => XX i a % 2 = 1 ∧ i ≠ 0)) := by
            rw [filter_odd_neq0_succ]; simp [hpar, show n ≠ 0 by omega]
          rw [hF, hG]
          have hmem1 : n ∉ (Finset.range n).filter (fun i => XX i a % 2 = 1) := by simp
          have hmem2 : n ∉ (Finset.range n).filter (fun i => XX i a % 2 = 1 ∧ i ≠ 0) := by simp
          rw [Finset.prod_insert hmem1, Finset.prod_insert hmem2, ih']
          have h2 : 2 * XX (n + 1) a = 3 * XX n a + 1 := by
            rw [XX_succ]; exact two_mul_TT_odd hpar
          rw [pow_succ]
          rw [show 3 * XX n a + 1 = 2 * XX (n + 1) a from h2.symm]
          ring
        · have hpar2 : XX n a % 2 = 0 := by omega
          have hF : (Finset.range (n + 1)).filter (fun i => XX i a % 2 = 1)
              = (Finset.range n).filter (fun i => XX i a % 2 = 1) := by
            rw [filter_odd_succ]; simp [hpar]
          have hG : (Finset.range (n + 1)).filter (fun i => XX i a % 2 = 1 ∧ i ≠ 0)
              = (Finset.range n).filter (fun i => XX i a % 2 = 1 ∧ i ≠ 0) := by
            rw [filter_odd_neq0_succ]; simp [hpar]
          rw [hF, hG, ih']
          have h2 : 2 * XX (n + 1) a = XX n a := by
            rw [XX_succ]; exact two_mul_TT_even hpar2
          rw [pow_succ]
          rw [show XX n a = 2 * XX (n + 1) a from h2.symm]
          ring

/-! ### Cycle structure lemmas -/

private lemma XX_inj_of_min_period {x A : ℕ} (hXA : XX A x = x)
    (hleast : ∀ i : ℕ, 0 < i → i < A → XX i x ≠ x) :
    ∀ j k : ℕ, j < A → k < A → XX j x = XX k x → j = k := by
  intro j k hj hk heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have e1 : XX (A - k) (XX j x) = XX (A - k) (XX k x) := by rw [heq]
    rw [← XX_add, ← XX_add] at e1
    have hsub : A - k + k = A := Nat.sub_add_cancel (by omega)
    rw [hsub, hXA] at e1
    exact hleast (A - k + j) (by omega) (by omega) e1
  · have e1 : XX (A - j) (XX k x) = XX (A - j) (XX j x) := by rw [heq]
    rw [← XX_add, ← XX_add] at e1
    have hsub : A - j + j = A := Nat.sub_add_cancel (by omega)
    rw [hsub, hXA] at e1
    exact hleast (A - j + k) (by omega) (by omega) e1

private lemma TT_mod3_eq_zero {v : ℕ} (h : TT v % 3 = 0) : v % 3 = 0 := by
  by_cases hv : v % 2 = 0
  · rw [TT_of_even hv] at h
    have hv2 : v = 2 * (v / 2) := by omega
    have h2 : (2 * (v / 2)) % 3 = 0 := by
      simp [Nat.mul_mod, h]
    rw [hv2]
    exact h2
  · have hv1 : v % 2 = 1 := by omega
    rw [TT_of_odd hv1] at h
    have hdvd : 3 ∣ (3 * v + 1) / 2 := Nat.dvd_of_mod_eq_zero h
    obtain ⟨k, hk⟩ := hdvd
    have hdm := Nat.div_add_mod (3 * v + 1) 2
    have h2 : (3 * v + 1) % 2 = 0 := by omega
    have heq : 3 * v + 1 = 2 * (3 * k) := by omega
    have hmod : (3 * v + 1) % 3 = 1 := by omega
    have h0 : (3 * v + 1) % 3 = 0 := by
      rw [heq]
      have : 2 * (3 * k) = 3 * (2 * k) := by ring
      rw [this]
      omega
    omega

private lemma XX_mod3_ne_zero {x : ℕ} (hx3 : x % 3 ≠ 0) :
    ∀ i : ℕ, XX i x % 3 ≠ 0 := by
  intro i
  induction i with
  | zero => simpa [XX_zero] using hx3
  | succ i ih =>
      intro h
      have h' : TT (XX i x) % 3 = 0 := by
        rw [← XX_succ]
        exact h
      exact ih (TT_mod3_eq_zero h')

private lemma XX_ge_min {x A t : ℕ}
    (hGint : ∀ i : ℕ, 0 < i → i < t → max x (XX t x) < XX i x)
    (htail : ∀ i : ℕ, t < i → i < A → max x (XX t x) < XX i x) :
    ∀ i : ℕ, i < A → min x (XX t x) ≤ XX i x := by
  intro i hi
  rcases lt_trichotomy i t with hlt | heq | hgt
  · rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rw [XX_zero]
      exact min_le_left _ _
    · have h := hGint i hpos hlt
      have h1 : min x (XX t x) ≤ max x (XX t x) := by
        rcases le_total x (XX t x) with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]; exact hle
        · rw [min_eq_right hle, max_eq_left hle]; exact hle
      omega
  · subst heq
    exact min_le_right _ _
  · have h := htail i hgt hi
    have h1 : min x (XX t x) ≤ max x (XX t x) := by
      rcases le_total x (XX t x) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; exact hle
      · rw [min_eq_right hle, max_eq_left hle]; exact hle
    omega

/-! ### The greedy enumeration of good numbers -/

private lemma good_unbounded (t x : ℕ) :
    ∀ B : ℕ, ∃ v : ℕ, Good t x v ∧ B < v := by
  intro B
  set S : Finset ℕ := (Finset.range (t+1)).image (fun i => XX i x) with hS
  let M : ℕ := max (max B (max x (XX t x))) (S.sup id)
  refine ⟨6 * (M + 1) + 1, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have hle : max x (XX t x) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      omega
    · omega
    · omega
    · intro i hi
      have hmem : XX i x ∈ S := by
        rw [hS]
        exact Finset.mem_image.mpr ⟨i, by simp [Nat.lt_succ_of_le hi], rfl⟩
      have hle : XX i x ≤ S.sup id := Finset.le_sup (f := id) hmem
      have hM : S.sup id ≤ M := le_max_right _ _
      omega
  · omega

private noncomputable def zseq (P : ℕ → Prop) (hP : ∀ c, ∃ v, P v ∧ c < v) (c : ℕ) :
    ℕ → ℕ
  | 0 => Nat.find (hP c)
  | k + 1 => Nat.find (hP (zseq P hP c k))

private lemma zseq_spec_zero (P : ℕ → Prop) (hP : ∀ c, ∃ v, P v ∧ c < v) (c : ℕ) :
    P (zseq P hP c 0) ∧ c < zseq P hP c 0 :=
  Nat.find_spec (hP c)

private lemma zseq_spec_succ (P : ℕ → Prop) (hP : ∀ c, ∃ v, P v ∧ c < v) (c k : ℕ) :
    P (zseq P hP c (k+1)) ∧ zseq P hP c k < zseq P hP c (k+1) :=
  Nat.find_spec (hP (zseq P hP c k))

private lemma zseq_good (P : ℕ → Prop) (hP : ∀ c, ∃ v, P v ∧ c < v) (c : ℕ) :
    ∀ k, P (zseq P hP c k) := by
  intro k
  cases k with
  | zero => exact (zseq_spec_zero P hP c).1
  | succ k => exact (zseq_spec_succ P hP c k).1

private lemma zseq_lt (P : ℕ → Prop) (hP : ∀ c, ∃ v, P v ∧ c < v) (c : ℕ) :
    ∀ k, zseq P hP c k < zseq P hP c (k+1) := fun k => (zseq_spec_succ P hP c k).2

private lemma zseq_sub_lt (P : ℕ → Prop) (hP : ∀ c, ∃ v, P v ∧ c < v) (c : ℕ) :
    StrictMono (zseq P hP c) := by
  intro a b hab
  induction b with
  | zero => omega
  | succ b ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
      · exact lt_trans (ih h) (zseq_lt P hP c b)
      · rw [h]
        exact zseq_lt P hP c b

private lemma zseq_min (P : ℕ → Prop) (hP : ∀ c, ∃ v, P v ∧ c < v) (c : ℕ) {v : ℕ}
    (hv : P v) (hcv : c < v) : zseq P hP c 0 ≤ v :=
  Nat.find_min' (hP c) ⟨hv, hcv⟩

private lemma zseq_step_min (P : ℕ → Prop) (hP : ∀ c, ∃ v, P v ∧ c < v) (c k : ℕ) {v : ℕ}
    (hv : P v) (hkv : zseq P hP c k < v) : zseq P hP c (k+1) ≤ v :=
  Nat.find_min' (hP (zseq P hP c k)) ⟨hv, hkv⟩

private lemma zseq_enum (P : ℕ → Prop) (hP : ∀ c, ∃ v, P v ∧ c < v) (c : ℕ)
    (hc : ∀ v, P v → c < v) :
    ∀ i v, P v → v < zseq P hP c i → ∃ j, j < i ∧ zseq P hP c j = v := by
  intro i
  induction i with
  | zero =>
      intro v hv hlt
      have hle := zseq_min P hP c hv (hc v hv)
      omega
  | succ i ih =>
      intro v hv hlt
      by_cases h1 : v < zseq P hP c i
      · obtain ⟨j, hj, hje⟩ := ih v hv h1
        exact ⟨j, by omega, hje⟩
      · have hge : zseq P hP c i ≤ v := by omega
        by_cases h2 : zseq P hP c i = v
        · exact ⟨i, by omega, h2⟩
        · have hlt2 : zseq P hP c i < v := by omega
          have hle := zseq_step_min P hP c i hv hlt2
          omega

/-! ### Standalone pieces of the main proof -/

private lemma step2_alg {m v : ℕ} (h : m ≤ v) : m * (3 * v + 1) ≤ v * (3 * m + 1) := by
  have h1 : m * (3 * v + 1) = 3 * m * v + m := by ring
  have h2 : v * (3 * m + 1) = 3 * m * v + v := by ring
  rw [h1, h2]
  exact Nat.add_le_add_left h _

private lemma step3_alg {x m : ℕ} (h : m ≤ x) : (3 * x + 1) * m ≤ x * (3 * m + 1) := by
  have h1 : (3 * x + 1) * m = 3 * x * m + m := by ring
  have h2 : x * (3 * m + 1) = 3 * x * m + x := by ring
  rw [h1, h2]
  exact Nat.add_le_add_left h _

private lemma s_le_two_d (x A t : ℕ) (hx : 0 < x) (hG : GG t x) (hXA : XX A x = x)
    (htail : ∀ i : ℕ, t < i → i < A → max x (XX t x) < XX i x)
    (htA : t < A) :
    A - t ≤ 2 * WW (A - t) (XX t x) := by
  classical
  obtain ⟨hGt, hGx1, hGy1, hGne, hGxodd, hGyodd, hGx3, hGy3, hGmax, hGint⟩ := hG
  set y := XX t x with hy
  set s := A - t with hs
  set d := WW s y with hd
  have hts : t + s = A := Nat.add_sub_of_le (le_of_lt htA)
  have hspos : 1 ≤ s := by omega
  have hXsy : XX s y = x := by
    have h := XX_add' t s x
    rw [hts] at h
    exact h.symm.trans hXA
  have hyodd : y % 2 = 1 := hGyodd
  have htail' : ∀ i : ℕ, t < i → i < A → max x y < XX i x := htail
  have hGmax' : 2 * max x y ≤ 3 * min x y + 1 := hGmax
  set Gs : Finset ℕ := (Finset.range s).filter (fun i => XX i y % 2 = 1 ∧ i ≠ 0) with hGs
  have hFsplit : (Finset.range s).filter (fun i => XX i y % 2 = 1) = insert 0 Gs := by
    rw [hGs]
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hi, hp⟩
      by_cases h0 : i = 0
      · exact Or.inl h0
      · exact Or.inr ⟨hi, hp, h0⟩
    · rintro (rfl | ⟨hi, hp, _⟩)
      · exact ⟨by omega, by simpa [XX_zero] using hyodd⟩
      · exact ⟨hi, hp⟩
  have h0notin : (0:ℕ) ∉ Gs := by
    rw [hGs]; simp
  have hGscard : Gs.card = d - 1 := by
    have hc := congrArg Finset.card hFsplit
    rw [Finset.card_insert_of_notMem h0notin] at hc
    have hd' : ((Finset.range s).filter (fun i => XX i y % 2 = 1)).card = d := by
      rw [hd]; rfl
    omega
  have hident : (3 * y + 1) * ∏ i ∈ Gs, (3 * XX i y + 1)
      = 2 ^ s * x * ∏ i ∈ Gs, XX i y := by
    have hp := prod_ident y hyodd s hspos
    rw [hFsplit, Finset.prod_insert h0notin, XX_zero, hXsy] at hp
    exact hp
  have hd_pos : 1 ≤ d := by
    rw [hd]
    exact WW_pos hspos hyodd
  by_contra hcon
  have hge : 2 * d + 1 ≤ s := by omega
  have hvgt : ∀ i ∈ Gs, max x y < XX i y := by
    intro i hi
    rw [hGs] at hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨his, hpodd, hi0⟩ := hi
    have hi1 : 0 < i := by omega
    have h1 : t < t + i := by omega
    have h2 : t + i < A := by omega
    have h3 := htail' (t + i) h1 h2
    have e : XX (t + i) x = XX i y := by
      rw [hy]
      exact XX_add' t i x
    rwa [e] at h3
  have hv2 : ∀ i ∈ Gs, 2 ≤ XX i y := by
    intro i hi
    have h := hvgt i hi
    have hx_le : x ≤ max x y := le_max_left _ _
    omega
  have hstep : ∀ i ∈ Gs, 2 * (3 * XX i y + 1) ≤ 7 * XX i y := by
    intro i hi
    have h := hv2 i hi
    omega
  have hAprod : ∏ i ∈ Gs, (2 * (3 * XX i y + 1)) ≤ ∏ i ∈ Gs, (7 * XX i y) :=
    Finset.prod_le_prod hstep
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib,
    Finset.prod_const] at hAprod
  have hPvpos : 0 < ∏ i ∈ Gs, XX i y := by
    apply Finset.prod_pos
    intro i hi
    have h := hv2 i hi
    omega
  have hcancel : 2 ^ Gs.card * (2 ^ s * x) ≤ 7 ^ Gs.card * (3 * y + 1) := by
    have h' : (2 ^ Gs.card * (2 ^ s * x)) * ∏ i ∈ Gs, XX i y
        ≤ (7 ^ Gs.card * (3 * y + 1)) * ∏ i ∈ Gs, XX i y := by
      have h := Nat.mul_le_mul_left (3 * y + 1) hAprod
      calc (2 ^ Gs.card * (2 ^ s * x)) * ∏ i ∈ Gs, XX i y
          = 2 ^ Gs.card * ((3 * y + 1) * ∏ i ∈ Gs, (3 * XX i y + 1)) := by
            rw [hident]; ring
        _ = (3 * y + 1) * (2 ^ Gs.card * ∏ i ∈ Gs, (3 * XX i y + 1)) := by ring
        _ ≤ (3 * y + 1) * (7 ^ Gs.card * ∏ i ∈ Gs, XX i y) := h
        _ = (7 ^ Gs.card * (3 * y + 1)) * ∏ i ∈ Gs, XX i y := by ring
    exact Nat.le_of_mul_le_mul_right h' hPvpos
  have hlow : 2 ^ (3 * d) * x ≤ 2 ^ Gs.card * (2 ^ s * x) := by
    rw [hGscard]
    have hexp : 3 * d ≤ d - 1 + s := by omega
    have h2 : 2 ^ (3 * d) ≤ 2 ^ (d - 1 + s) := pow_le_pow_right₀ (by norm_num) hexp
    calc 2 ^ (3 * d) * x ≤ 2 ^ (d - 1 + s) * x := Nat.mul_le_mul_right x h2
      _ = 2 ^ (d - 1) * (2 ^ s * x) := by rw [pow_add]; ring
  have hhigh : 7 ^ Gs.card * (3 * y + 1) ≤ 7 ^ d * x := by
    rw [hGscard]
    have hy_le : y ≤ max x y := le_max_right _ _
    have hx_le : x ≤ max x y := le_max_left _ _
    have hm_le_x : min x y ≤ x := min_le_left _ _
    have hm1 : 1 ≤ min x y := le_min (by omega : 1 ≤ x) (le_of_lt hGy1)
    have hn2m : max x y ≤ 2 * min x y := by omega
    have h2y : 2 * y ≤ 3 * x + 1 := by
      have h1 := hGmax'
      have h2 : y ≤ max x y := le_max_right _ _
      have h3' : min x y ≤ x := min_le_left _ _
      omega
    have h3 : 3 * y + 1 ≤ 7 * x := by omega
    calc 7 ^ (d - 1) * (3 * y + 1) ≤ 7 ^ (d - 1) * (7 * x) :=
          Nat.mul_le_mul_left _ h3
      _ = 7 ^ d * x := by
            have hd1 : 7 ^ d = 7 ^ (d - 1) * 7 := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
            rw [hd1]
            ring
  have hcomb : 2 ^ (3 * d) * x ≤ 7 ^ d * x :=
    le_trans hlow (le_trans hcancel hhigh)
  have hcancel2 : 2 ^ (3 * d) ≤ 7 ^ d := Nat.le_of_mul_le_mul_right hcomb hx
  have hcontra : 7 ^ d < 2 ^ (3 * d) := by
    have h8 : 8 ^ d = 2 ^ (3 * d) := by
      rw [show (8:ℕ) = 2 ^ 3 by norm_num, pow_mul]
    rw [← h8]
    exact pow_lt_pow_left₀ (by norm_num : (7:ℕ) < 8) (by norm_num) (by omega)
  omega

private lemma six_bound (x A t : ℕ) (hG : GG t x) (hXA : XX A x = x) (htA : t < A) :
    3 ^ WW (A - t) (XX t x) + 3 ^ WW (A - t) (XX t x) * XX t x
      ≤ 2 ^ (A - t) * x + 2 ^ WW (A - t) (XX t x) := by
  classical
  obtain ⟨hGt, hGx1, hGy1, hGne, hGxodd, hGyodd, hGx3, hGy3, hGmax, hGint⟩ := hG
  set y := XX t x with hy
  set s := A - t with hs
  set d := WW s y with hd
  have hts : t + s = A := Nat.add_sub_of_le (le_of_lt htA)
  have hXsy : XX s y = x := by
    have h := XX_add' t s x
    rw [hts] at h
    exact h.symm.trans hXA
  have hb := (QQ_bounds s y).1
  rw [← hd] at hb
  unfold QQ at hb
  rw [hXsy] at hb
  have hcast : ((3 ^ d + 3 ^ d * y : ℕ) : ℤ) ≤ ((2 ^ s * x + 2 ^ d : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hcast

private lemma RR_bound (x A t : ℕ) (hx : 0 < x) (hXA : XX A x = x) (hG : GG t x)
    (htail : ∀ i : ℕ, t < i → i < A → max x (XX t x) < XX i x) (htA : t < A) :
    RR (min x (XX t x)) A (WW A x) := by
  classical
  obtain ⟨hGt, hGx1, hGy1, hGne, hGxodd, hGyodd, hGx3, hGy3, hGmax, hGint⟩ := hG
  set y := XX t x with hy
  have hOpos : 0 < WW A x := by
    have h1 : 1 ≤ WW t x := WW_pos (by omega : 1 ≤ t) hGxodd
    have h2 : WW t x ≤ WW A x := WW_mono (le_of_lt htA)
    omega
  refine ⟨hOpos, ?_, ?_⟩
  · have hb := (QQ_bounds A x).1
    unfold QQ at hb
    rw [hXA] at hb
    have hdiff : (1:ℤ) ≤ (3:ℤ)^(WW A x) - (2:ℤ)^(WW A x) :=
      pow3_sub_pow2_ge_one _ hOpos
    by_contra hcon
    have hcon' : 2 ^ A ≤ 3 ^ WW A x := Nat.le_of_not_lt hcon
    have hconZ : ((2:ℤ)^A) ≤ (3:ℤ)^(WW A x) := by exact_mod_cast hcon'
    have hxZ : (0:ℤ) ≤ (x:ℤ) := by exact_mod_cast Nat.zero_le x
    have hmul : (2:ℤ)^A * (x:ℤ) ≤ (3:ℤ)^(WW A x) * (x:ℤ) :=
      mul_le_mul_of_nonneg_right hconZ hxZ
    linarith
  · have hApos : 1 ≤ A := by omega
    have hpx := prod_ident x hGxodd A hApos
    set GA : Finset ℕ := (Finset.range A).filter (fun i => XX i x % 2 = 1 ∧ i ≠ 0) with hGA
    have hFAsplit : (Finset.range A).filter (fun i => XX i x % 2 = 1) = insert 0 GA := by
      rw [hGA]
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hi, hp⟩
        by_cases h0 : i = 0
        · exact Or.inl h0
        · exact Or.inr ⟨hi, hp, h0⟩
      · rintro (rfl | ⟨hi, hp, _⟩)
        · exact ⟨by omega, by simpa [XX_zero] using hGxodd⟩
        · exact ⟨hi, hp⟩
    have h0notinA : (0:ℕ) ∉ GA := by rw [hGA]; simp
    have hGAcard : GA.card = WW A x - 1 := by
      have hc := congrArg Finset.card hFAsplit
      rw [Finset.card_insert_of_notMem h0notinA] at hc
      have hd'' : ((Finset.range A).filter (fun i => XX i x % 2 = 1)).card = WW A x := rfl
      omega
    have hidentx : (3 * x + 1) * ∏ i ∈ GA, (3 * XX i x + 1)
        = 2 ^ A * x * ∏ i ∈ GA, XX i x := by
      rw [hFAsplit, Finset.prod_insert h0notinA, XX_zero, hXA] at hpx
      exact hpx
    have hge : ∀ i : ℕ, i < A → min x y ≤ XX i x := by
      intro i hi
      exact XX_ge_min hGint htail i hi
    have hstep2 : ∀ i ∈ GA, min x y * (3 * XX i x + 1) ≤ XX i x * (3 * min x y + 1) := by
      intro i hi
      rw [hGA] at hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨hiA, _, _⟩ := hi
      exact step2_alg (hge i hiA)
    have hAprod2 : ∏ i ∈ GA, (min x y * (3 * XX i x + 1))
        ≤ ∏ i ∈ GA, (XX i x * (3 * min x y + 1)) :=
      Finset.prod_le_prod hstep2
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib,
      Finset.prod_const] at hAprod2
    have hPvpos2 : 0 < ∏ i ∈ GA, XX i x := by
      apply Finset.prod_pos
      intro i hi
      rw [hGA] at hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨hiA, _, _⟩ := hi
      have h1 := hge i hiA
      have h2 : 1 ≤ min x y := le_min (by omega : 1 ≤ x) (le_of_lt hGy1)
      omega
    set k := GA.card with hkdef
    have hk : k = WW A x - 1 := hGAcard
    have hm_le_x : min x y ≤ x := min_le_left _ _
    have hstep3 : (3 * x + 1) * min x y ≤ x * (3 * min x y + 1) := step3_alg hm_le_x
    have hstepA : min x y ^ k * (2 ^ A * x) ≤ (3 * x + 1) * (3 * min x y + 1) ^ k := by
      have h := Nat.mul_le_mul_left (3 * x + 1) hAprod2
      have h5 : min x y ^ k * (2 ^ A * x * ∏ i ∈ GA, XX i x)
          = (3 * x + 1) * (min x y ^ k * ∏ i ∈ GA, (3 * XX i x + 1)) := by
        calc min x y ^ k * (2 ^ A * x * ∏ i ∈ GA, XX i x)
            = min x y ^ k * ((3 * x + 1) * ∏ i ∈ GA, (3 * XX i x + 1)) := by rw [hidentx]
          _ = (3 * x + 1) * (min x y ^ k * ∏ i ∈ GA, (3 * XX i x + 1)) := by ring
      have h6 : (3 * x + 1) * ((∏ i ∈ GA, XX i x) * (3 * min x y + 1) ^ k)
          = ((3 * x + 1) * (3 * min x y + 1) ^ k) * ∏ i ∈ GA, XX i x := by ring
      rw [h6] at h
      have hh : (min x y ^ k * (2 ^ A * x)) * ∏ i ∈ GA, XX i x
          ≤ ((3 * x + 1) * (3 * min x y + 1) ^ k) * ∏ i ∈ GA, XX i x := by
        calc (min x y ^ k * (2 ^ A * x)) * ∏ i ∈ GA, XX i x
            = min x y ^ k * (2 ^ A * x * ∏ i ∈ GA, XX i x) := by ring
          _ = (3 * x + 1) * (min x y ^ k * ∏ i ∈ GA, (3 * XX i x + 1)) := h5
          _ ≤ ((3 * x + 1) * (3 * min x y + 1) ^ k) * ∏ i ∈ GA, XX i x := h
      exact Nat.le_of_mul_le_mul_right hh hPvpos2
    have hstepB : min x y ^ (k + 1) * (2 ^ A * x)
        ≤ (3 * x + 1) * (3 * min x y + 1) ^ k * min x y := by
      calc min x y ^ (k + 1) * (2 ^ A * x)
          = min x y * (min x y ^ k * (2 ^ A * x)) := by rw [pow_succ]; ring
        _ ≤ min x y * ((3 * x + 1) * (3 * min x y + 1) ^ k) :=
              Nat.mul_le_mul_left _ hstepA
        _ = (3 * x + 1) * (3 * min x y + 1) ^ k * min x y := by ring
    have hstepC : (3 * x + 1) * (3 * min x y + 1) ^ k * min x y
        ≤ x * (3 * min x y + 1) ^ (k + 1) := by
      calc (3 * x + 1) * (3 * min x y + 1) ^ k * min x y
          = ((3 * x + 1) * min x y) * (3 * min x y + 1) ^ k := by ring
        _ ≤ (x * (3 * min x y + 1)) * (3 * min x y + 1) ^ k :=
              Nat.mul_le_mul_right _ hstep3
        _ = x * (3 * min x y + 1) ^ (k + 1) := by rw [pow_succ]; ring
    have hcombA : min x y ^ (k + 1) * (2 ^ A * x)
        ≤ x * (3 * min x y + 1) ^ (k + 1) :=
      le_trans hstepB hstepC
    have hfin : 2 ^ A * min x y ^ (WW A x) ≤ (3 * min x y + 1) ^ (WW A x) := by
      have hk1 : k + 1 = WW A x := by omega
      rw [hk1] at hcombA
      have hcomm : min x y ^ (WW A x) * (2 ^ A * x) = (2 ^ A * min x y ^ (WW A x)) * x := by
        ring
      rw [hcomm] at hcombA
      have hcomm2 : x * (3 * min x y + 1) ^ (WW A x)
          = (3 * min x y + 1) ^ (WW A x) * x := by ring
      rw [hcomm2] at hcombA
      exact Nat.le_of_mul_le_mul_right hcombA hx
    exact hfin

private lemma zprod_lemma (x A t : ℕ) (_hx : 0 < x) (htA : t < A) (hXA : XX A x = x)
    (hleast : ∀ i : ℕ, 0 < i → i < A → XX i x ≠ x) (hG : GG t x)
    (htail : ∀ i : ℕ, t < i → i < A → max x (XX t x) < XX i x) :
    ∃ z : ℕ → ℕ,
      (∀ i : ℕ, i < WW (A - t) (XX t x) - 1 →
         Good t x (z i) ∧ (∀ v : ℕ, Good t x v → v < z i → ∃ j : ℕ, j < i ∧ z j = v)) ∧
      (∀ i j : ℕ, i < j → j < WW (A - t) (XX t x) - 1 → z i < z j) ∧
      2 ^ (A - t) * x * (∏ i ∈ Finset.range (WW (A - t) (XX t x) - 1), z i) ≤
        (3 * (XX t x) + 1) * (∏ i ∈ Finset.range (WW (A - t) (XX t x) - 1), (3 * z i + 1)) := by
  classical
  obtain ⟨hGt, hGx1, hGy1, hGne, hGxodd, hGyodd, hGx3, hGy3, hGmax, hGint⟩ := hG
  set y := XX t x with hy
  set s := A - t with hs
  set d := WW s y with hd
  have hts : t + s = A := Nat.add_sub_of_le (le_of_lt htA)
  have hspos : 1 ≤ s := by omega
  have hXsy : XX s y = x := by
    have h := XX_add' t s x
    rw [hts] at h
    exact h.symm.trans hXA
  have hyodd : y % 2 = 1 := hGyodd
  have htail' : ∀ i : ℕ, t < i → i < A → max x y < XX i x := htail
  have hd_pos : 1 ≤ d := by
    rw [hd]
    exact WW_pos hspos hyodd
  have hP : ∀ c, ∃ v, Good t x v ∧ c < v := good_unbounded t x
  let z : ℕ → ℕ := zseq (Good t x) hP (max x y)
  have hzgood : ∀ i, Good t x (z i) := fun i => zseq_good (Good t x) hP (max x y) i
  have hzenum : ∀ i v, Good t x v → v < z i → ∃ j, j < i ∧ z j = v :=
    fun i v hv hlt => zseq_enum (Good t x) hP (max x y) (fun w hw => hw.1) i v hv hlt
  have hzmono : ∀ i j, i < j → z i < z j :=
    fun i j hij => zseq_sub_lt (Good t x) hP (max x y) hij
  refine ⟨z, ?_, ?_, ?_⟩
  · intro i _
    exact ⟨hzgood i, fun v hv hlt => hzenum i v hv hlt⟩
  · intro i j hij _
    exact hzmono i j hij
  · set Gs : Finset ℕ := (Finset.range s).filter (fun i => XX i y % 2 = 1 ∧ i ≠ 0) with hGs
    have hFsplit : (Finset.range s).filter (fun i => XX i y % 2 = 1) = insert 0 Gs := by
      rw [hGs]
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · rintro ⟨hi, hp⟩
        by_cases h0 : i = 0
        · exact Or.inl h0
        · exact Or.inr ⟨hi, hp, h0⟩
      · rintro (rfl | ⟨hi, hp, _⟩)
        · exact ⟨by omega, by simpa [XX_zero] using hyodd⟩
        · exact ⟨hi, hp⟩
    have h0notin : (0:ℕ) ∉ Gs := by
      rw [hGs]; simp
    have hGscard : Gs.card = d - 1 := by
      have hc := congrArg Finset.card hFsplit
      rw [Finset.card_insert_of_notMem h0notin] at hc
      have hd' : ((Finset.range s).filter (fun i => XX i y % 2 = 1)).card = d := by
        rw [hd]; rfl
      omega
    have hident : (3 * y + 1) * ∏ i ∈ Gs, (3 * XX i y + 1)
        = 2 ^ s * x * ∏ i ∈ Gs, XX i y := by
      have hp := prod_ident y hyodd s hspos
      rw [hFsplit, Finset.prod_insert h0notin, XX_zero, hXsy] at hp
      exact hp
    have hinj : Set.InjOn (fun i => XX i y) Gs := by
      intro i hi j hj heq
      have heq' : XX i y = XX j y := heq
      have hi' : i ∈ Gs := hi
      have hj' : j ∈ Gs := hj
      rw [hGs] at hi' hj'
      simp only [Finset.mem_filter, Finset.mem_range] at hi' hj'
      obtain ⟨his, _, _⟩ := hi'
      obtain ⟨hjs, _, _⟩ := hj'
      have e1 : XX (t + i) x = XX i y := by rw [hy]; exact XX_add' t i x
      have e2 : XX (t + j) x = XX j y := by rw [hy]; exact XX_add' t j x
      have h1 : t + i < A := by omega
      have h2 : t + j < A := by omega
      have heq2 : XX (t + i) x = XX (t + j) x := by rw [e1, e2, heq']
      have := XX_inj_of_min_period hXA hleast (t + i) (t + j) h1 h2 heq2
      omega
    set V : Finset ℕ := Gs.image (fun i => XX i y) with hV
    have hVcard : V.card = d - 1 := by
      rw [hV, Finset.card_image_of_injOn hinj, hGscard]
    set w : Fin (d - 1) ↪o ℕ := V.orderEmbOfFin hVcard with hw
    have hwgood : ∀ i : Fin (d - 1), Good t x (w i) := by
      intro i
      have hmem : w i ∈ V := Finset.orderEmbOfFin_mem V hVcard i
      rw [hV] at hmem
      obtain ⟨j, hj, hjw⟩ := Finset.mem_image.mp hmem
      rw [hGs] at hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hjs, hjodd, hjne⟩ := hj
      have h1 : t < t + j := by omega
      have h2 : t + j < A := by omega
      have e : XX (t + j) x = XX j y := by rw [hy]; exact XX_add' t j x
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hjw, ← e]
        exact htail' (t + j) h1 h2
      · rw [← hjw]
        exact hjodd
      · rw [← hjw]
        rw [← e]
        exact XX_mod3_ne_zero hGx3 (t + j)
      · intro k hk hkeq
        rw [← hjw, ← e] at hkeq
        have hkA : k < A := by omega
        have htjA : t + j < A := by omega
        have hcontra := XX_inj_of_min_period hXA hleast k (t + j) hkA htjA hkeq
        omega
    have hzle : ∀ n (hn : n < d - 1), z n ≤ w ⟨n, hn⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        by_contra hcon
        have hlt : w ⟨n, hn⟩ < z n := by omega
        have hgoodw := hwgood ⟨n, hn⟩
        obtain ⟨j, hjn, hjeq⟩ := hzenum n (w ⟨n, hn⟩) hgoodw hlt
        have hjn' : j < d - 1 := by omega
        have hle := ih j hjn hjn'
        have hwlt : w ⟨j, hjn'⟩ < w ⟨n, hn⟩ := by
          apply w.strictMono
          simp only [Fin.lt_def]
          omega
        omega
    have hpair : ∀ i : Fin (d - 1), z i * (3 * w i + 1) ≤ w i * (3 * z i + 1) := by
      intro i
      exact step2_alg (hzle i.val i.isLt)
    have hprodFin : ∏ i : Fin (d - 1), (z i * (3 * w i + 1))
        ≤ ∏ i : Fin (d - 1), (w i * (3 * z i + 1)) :=
      Finset.prod_le_prod (fun i _ => hpair i)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprodFin
    have hprodZ : ∏ i : Fin (d - 1), z i = ∏ i ∈ Finset.range (d - 1), z i :=
      Fin.prod_univ_eq_prod_range z (d - 1)
    have hprodZ3 : ∏ i : Fin (d - 1), (3 * z i + 1)
        = ∏ i ∈ Finset.range (d - 1), (3 * z i + 1) :=
      Fin.prod_univ_eq_prod_range (fun i => 3 * z i + 1) (d - 1)
    have hprodW1 : ∏ i : Fin (d - 1), (3 * w i + 1) = ∏ i ∈ Gs, (3 * XX i y + 1) := by
      have h1 : ∏ v ∈ V, (3 * v + 1) = ∏ i : Fin (d - 1), (3 * w i + 1) := by
        rw [← Finset.image_orderEmbOfFin_univ V hVcard]
        exact Finset.prod_image (f := fun v => 3 * v + 1) (by
          intro a _ b _ hab
          exact w.injective hab)
      rw [← h1, hV]
      exact Finset.prod_image (f := fun v => 3 * v + 1) hinj
    have hprodWv : ∏ i : Fin (d - 1), w i = ∏ i ∈ Gs, XX i y := by
      have h1 : ∏ v ∈ V, v = ∏ i : Fin (d - 1), w i := by
        rw [← Finset.image_orderEmbOfFin_univ V hVcard]
        exact Finset.prod_image (f := fun v => v) (by
          intro a _ b _ hab
          exact w.injective hab)
      rw [← h1, hV]
      exact Finset.prod_image (f := fun v => v) hinj
    have hstep : (∏ i ∈ Finset.range (d - 1), z i) * (∏ i ∈ Gs, (3 * XX i y + 1))
        ≤ (∏ i ∈ Gs, XX i y) * (∏ i ∈ Finset.range (d - 1), (3 * z i + 1)) := by
      rw [← hprodZ, ← hprodZ3, ← hprodW1, ← hprodWv]
      exact hprodFin
    have hPvpos : 0 < ∏ i ∈ Gs, XX i y := by
      apply Finset.prod_pos
      intro i hi
      rw [hGs] at hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨his, _, hi0⟩ := hi
      have h1 : t < t + i := by omega
      have h2 : t + i < A := by omega
      have h3 := htail' (t + i) h1 h2
      have e : XX (t + i) x = XX i y := by rw [hy]; exact XX_add' t i x
      rw [e] at h3
      omega
    have hbig : (3 * y + 1) * ((∏ i ∈ Finset.range (d - 1), z i) * (∏ i ∈ Gs, (3 * XX i y + 1)))
        ≤ (3 * y + 1) * ((∏ i ∈ Gs, XX i y) * (∏ i ∈ Finset.range (d - 1), (3 * z i + 1))) :=
      Nat.mul_le_mul_left (3 * y + 1) hstep
    have hlhs : (3 * y + 1) * ((∏ i ∈ Finset.range (d - 1), z i) * (∏ i ∈ Gs, (3 * XX i y + 1)))
        = (2 ^ s * x * ∏ i ∈ Finset.range (d - 1), z i) * (∏ i ∈ Gs, XX i y) := by
      calc (3 * y + 1) * ((∏ i ∈ Finset.range (d - 1), z i) * (∏ i ∈ Gs, (3 * XX i y + 1)))
          = (∏ i ∈ Finset.range (d - 1), z i) *
              ((3 * y + 1) * (∏ i ∈ Gs, (3 * XX i y + 1))) := by ring
        _ = (∏ i ∈ Finset.range (d - 1), z i) * (2 ^ s * x * ∏ i ∈ Gs, XX i y) := by rw [hident]
        _ = (2 ^ s * x * ∏ i ∈ Finset.range (d - 1), z i) * (∏ i ∈ Gs, XX i y) := by ring
    have hrhs : (3 * y + 1) * ((∏ i ∈ Gs, XX i y) * (∏ i ∈ Finset.range (d - 1), (3 * z i + 1)))
        = ((3 * y + 1) * (∏ i ∈ Finset.range (d - 1), (3 * z i + 1))) *
            (∏ i ∈ Gs, XX i y) := by ring
    rw [hlhs, hrhs] at hbig
    exact Nat.le_of_mul_le_mul_right hbig hPvpos

private lemma main :
    ∀ x A t : ℕ, 0 < x → t < A → XX A x = x →
      (∀ i : ℕ, 0 < i → i < A → XX i x ≠ x) → GG t x →
      (∀ i : ℕ, t < i → i < A → max x (XX t x) < XX i x) →
      WW A x ≤ 2 * WW t x →
      (let y := XX t x;
       let good : ℕ → Prop := fun v =>
         max x y < v ∧ v % 2 = 1 ∧ v % 3 ≠ 0 ∧ (∀ i : ℕ, i ≤ t → XX i x ≠ v);
       ∃ (d s : ℕ) (z : ℕ → ℕ),
         1 ≤ d ∧ d ≤ WW t x ∧ d ≤ s ∧ s ≤ 2 * d ∧
         RR (min x y) (t + s) (WW t x + d) ∧
         3 ^ d + 3 ^ d * y ≤ 2 ^ s * x + 2 ^ d ∧
         (∀ i : ℕ, i < d - 1 →
            good (z i) ∧ (∀ v : ℕ, good v → v < z i → ∃ j : ℕ, j < i ∧ z j = v)) ∧
         (∀ i j : ℕ, i < j → j < d - 1 → z i < z j) ∧
         2 ^ s * x * (∏ i ∈ Finset.range (d - 1), z i) ≤
           (3 * y + 1) * (∏ i ∈ Finset.range (d - 1), (3 * z i + 1))) := by
  intro x A t hx htA hXA hleast hG htail hWA
  classical
  dsimp only
  have hG0 : GG t x := hG
  obtain ⟨hGt, hGx1, hGy1, hGne, hGxodd, hGyodd, hGx3, hGy3, hGmax, hGint⟩ := hG
  set y := XX t x with hy
  set s := A - t with hs
  set d := WW s y with hd
  have hts : t + s = A := Nat.add_sub_of_le (le_of_lt htA)
  have hO : WW A x = WW t x + d := by
    have h := WW_shift t s x
    rw [hts] at h
    rw [← hy, ← hd] at h
    exact h
  have hLpos : 1 ≤ WW t x := WW_pos (by omega : 1 ≤ t) hGxodd
  have h1 : 1 ≤ d := by
    rw [hd]
    exact WW_pos (by omega : 1 ≤ s) hGyodd
  have h2 : d ≤ WW t x := by omega
  have h3 : d ≤ s := by
    rw [hd]
    exact WW_le s y
  have h4 : s ≤ 2 * d :=
    s_le_two_d x A t hx hG0 hXA htail htA
  have h6 := six_bound x A t hG0 hXA htA
  have hRR' := RR_bound x A t hx hXA hG0 htail htA
  have hRR : RR (min x y) (t + s) (WW t x + d) := by
    rw [hts, ← hO]
    exact hRR'
  obtain ⟨z, hz1, hz2, hz3⟩ := zprod_lemma x A t hx htA hXA hleast hG0 htail
  exact ⟨d, s, z, h1, h2, h3, h4, hRR, h6, hz1, hz2, hz3⟩

end Conjectures.Collatz.PeakReturnSieveAux

theorem Conjectures.Collatz.PeakReturnSieve : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let X : ℕ → ℕ → ℕ := fun i x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i; let W : ℕ → ℕ → ℕ := fun t x => ((Finset.range t).filter (fun i => X i x % 2 = 1)).card; let G : ℕ → ℕ → Prop := fun t x => 0 < t ∧ 1 < x ∧ 1 < X t x ∧ x ≠ X t x ∧ x % 2 = 1 ∧ X t x % 2 = 1 ∧ x % 3 ≠ 0 ∧ X t x % 3 ≠ 0 ∧ 2 * max x (X t x) ≤ 3 * min x (X t x) + 1 ∧ (∀ i : ℕ, 0 < i → i < t → max x (X t x) < X i x); let R : ℕ → ℕ → ℕ → Prop := fun m a b => 0 < b ∧ 3 ^ b < 2 ^ a ∧ 2 ^ a * m ^ b ≤ (3 * m + 1) ^ b; ∀ x A t : ℕ, 0 < x → t < A → X A x = x → (∀ i : ℕ, 0 < i → i < A → X i x ≠ x) → G t x → (∀ i : ℕ, t < i → i < A → max x (X t x) < X i x) → W A x ≤ 2 * W t x → (let y := X t x; let good : ℕ → Prop := fun v => max x y < v ∧ v % 2 = 1 ∧ v % 3 ≠ 0 ∧ (∀ i : ℕ, i ≤ t → X i x ≠ v); ∃ (d s : ℕ) (z : ℕ → ℕ), 1 ≤ d ∧ d ≤ W t x ∧ d ≤ s ∧ s ≤ 2 * d ∧ R (min x y) (t + s) (W t x + d) ∧ 3 ^ d + 3 ^ d * y ≤ 2 ^ s * x + 2 ^ d ∧ (∀ i : ℕ, i < d - 1 → good (z i) ∧ (∀ v : ℕ, good v → v < z i → ∃ j : ℕ, j < i ∧ z j = v)) ∧ (∀ i j : ℕ, i < j → j < d - 1 → z i < z j) ∧ 2 ^ s * x * (∏ i ∈ Finset.range (d - 1), z i) ≤ (3 * y + 1) * (∏ i ∈ Finset.range (d - 1), (3 * z i + 1))))) := by
  classical
  exact Conjectures.Collatz.PeakReturnSieveAux.main
