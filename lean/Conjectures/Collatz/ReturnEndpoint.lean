import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Ring

private def colT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def colTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => colT y) k
private def colW (n x : ℕ) : Finset ℕ := (Finset.range n).filter (fun i => colTn i x % 2 = 1)

private lemma colTn_succ_shift : ∀ j x : ℕ, colTn (j + 1) x = colTn j (colT x)
  | 0, _ => rfl
  | j + 1, x => by
    change colT (colTn (j + 1) x) = colT (colTn j (colT x))
    rw [colTn_succ_shift j x]

private lemma parity_step (k u v : ℕ) (hpar : u % 2 = v % 2)
    (hmod : Nat.ModEq (2 ^ k) (colT u) (colT v)) : Nat.ModEq (2 ^ (k + 1)) u v := by
  have h2 : Nat.ModEq (2 ^ (k + 1)) (2 * colT u) (2 * colT v) := by
    have hm := hmod.mul_left' 2
    rw [show 2 * 2 ^ k = 2 ^ (k + 1) by ring] at hm
    exact hm
  unfold colT at h2
  by_cases hu : u % 2 = 0
  · have hv : v % 2 = 0 := hpar.symm.trans hu
    rw [if_pos hu, if_pos hv] at h2
    have hu2 : 2 * (u / 2) = u := by omega
    have hv2 : 2 * (v / 2) = v := by omega
    rw [hu2, hv2] at h2
    exact h2
  · have hv : v % 2 ≠ 0 := by omega
    rw [if_neg hu, if_neg hv] at h2
    have hu2 : 2 * ((3 * u + 1) / 2) = 3 * u + 1 := by omega
    have hv2 : 2 * ((3 * v + 1) / 2) = 3 * v + 1 := by omega
    rw [hu2, hv2] at h2
    have h3 : Nat.ModEq (2 ^ (k + 1)) (3 * u) (3 * v) := Nat.ModEq.add_right_cancel' 1 h2
    have hcop : Nat.Coprime (2 ^ (k + 1)) 3 := (show Nat.Coprime 2 3 by decide).pow_left (k + 1)
    exact Nat.ModEq.cancel_left_of_coprime hcop h3

private lemma mod_of_code_eq : ∀ k u v : ℕ, colW k u = colW k v → Nat.ModEq (2 ^ k) u v
  | 0, u, v, _ => Nat.modEq_one
  | k + 1, u, v, hW => by
    have hpar : u % 2 = v % 2 := by
      have h0 : (0 ∈ colW (k + 1) u) ↔ (0 ∈ colW (k + 1) v) := by rw [hW]
      have hu0 : (0 ∈ colW (k + 1) u) ↔ u % 2 = 1 := by
        unfold colW; rw [Finset.mem_filter, Finset.mem_range]; simp [colTn]
      have hv0 : (0 ∈ colW (k + 1) v) ↔ v % 2 = 1 := by
        unfold colW; rw [Finset.mem_filter, Finset.mem_range]; simp [colTn]
      rw [hu0, hv0] at h0
      omega
    have hWt : colW k (colT u) = colW k (colT v) := by
      ext j
      simp only [colW, Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hj, hp⟩
      · refine ⟨hj, ?_⟩
        have hmem : j + 1 ∈ colW (k + 1) u := by
          simp only [colW, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by rw [colTn_succ_shift]; exact hp⟩
        rw [hW] at hmem
        have hp' := (Finset.mem_filter.mp hmem).2
        rw [colTn_succ_shift] at hp'
        exact hp'
      · refine ⟨hj, ?_⟩
        have hmem : j + 1 ∈ colW (k + 1) v := by
          simp only [colW, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by rw [colTn_succ_shift]; exact hp⟩
        rw [← hW] at hmem
        have hp' := (Finset.mem_filter.mp hmem).2
        rw [colTn_succ_shift] at hp'
        exact hp'
    exact parity_step k u v hpar (mod_of_code_eq k (colT u) (colT v) hWt)


private lemma return_word_inj (n : ℕ) :
    Set.InjOn (colW n) (Finset.Ico (2 ^ n) (2 ^ (n + 1)) : Set ℕ) := by
  intro u hu v hv heq
  have hmod : Nat.ModEq (2 ^ n) u v := mod_of_code_eq n u v heq
  have hu' := Finset.mem_Ico.mp hu
  have hv' := Finset.mem_Ico.mp hv
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  change u % 2 ^ n = v % 2 ^ n at hmod
  have hu_eq : u = 2 ^ n + u % 2 ^ n := by
    have hdiv : u / 2 ^ n = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    have := (Nat.div_add_mod u (2 ^ n)).symm
    rw [hdiv, mul_one] at this
    exact this
  have hv_eq : v = 2 ^ n + v % 2 ^ n := by
    have hdiv : v / 2 ^ n = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    have := (Nat.div_add_mod v (2 ^ n)).symm
    rw [hdiv, mul_one] at this
    exact this
  omega

private lemma return_word_image (n : ℕ) :
    (Finset.Ico (2 ^ n) (2 ^ (n + 1))).image (colW n) = (Finset.range n).powerset := by
  have hsub : (Finset.Ico (2 ^ n) (2 ^ (n + 1))).image (colW n) ⊆ (Finset.range n).powerset := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hcard1 : ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).image (colW n)).card = 2 ^ n := by
    rw [Finset.card_image_of_injOn (return_word_inj n), Nat.card_Ico, pow_succ]
    omega
  have hcard2 : (Finset.range n).powerset.card = 2 ^ n := by
    rw [Finset.card_powerset, Finset.card_range]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard1, hcard2])


private lemma colTn_affine : ∀ n x : ℕ,
    2 ^ n * colTn n x = 3 ^ (colW n x).card * x +
      (colW n x).sum (fun i => 3 ^ ((colW n x).filter (fun t => i < t)).card * 2 ^ i) := by
  intro n
  induction n with
  | zero =>
    intro x
    have h0 : colW 0 x = ∅ := by simp [colW]
    simp [h0, colTn]
  | succ m ih =>
    intro x
    have ihm := ih x
    have hnot : m ∉ colW m x := by simp [colW]
    have hWsucc : colW (m + 1) x = if colTn m x % 2 = 1 then insert m (colW m x) else colW m x := by
      unfold colW; rw [Finset.range_add_one, Finset.filter_insert]
    change 2 ^ (m + 1) * colT (colTn m x) = _
    unfold colT
    by_cases hev : colTn m x % 2 = 0
    · have hnotodd : ¬ (colTn m x % 2 = 1) := by omega
      rw [if_pos hev, hWsucc, if_neg hnotodd]
      have h2 : 2 ^ (m + 1) * (colTn m x / 2) = 2 ^ m * colTn m x := by
        have hdiv : 2 * (colTn m x / 2) = colTn m x := by omega
        calc 2 ^ (m + 1) * (colTn m x / 2) = 2 ^ m * (2 * (colTn m x / 2)) := by rw [pow_succ]; ring
          _ = 2 ^ m * colTn m x := by rw [hdiv]
      rw [h2, ihm]
    · have hodd : colTn m x % 2 = 1 := by omega
      rw [if_neg hev, hWsucc, if_pos hodd]
      have h2 : 2 ^ (m + 1) * ((3 * colTn m x + 1) / 2) = 3 * (2 ^ m * colTn m x) + 2 ^ m := by
        have hdiv : 2 * ((3 * colTn m x + 1) / 2) = 3 * colTn m x + 1 := by omega
        calc 2 ^ (m + 1) * ((3 * colTn m x + 1) / 2)
            = 2 ^ m * (2 * ((3 * colTn m x + 1) / 2)) := by rw [pow_succ]; ring
          _ = 2 ^ m * (3 * colTn m x + 1) := by rw [hdiv]
          _ = 3 * (2 ^ m * colTn m x) + 2 ^ m := by ring
      rw [h2, ihm, Finset.card_insert_of_notMem hnot, Finset.sum_insert hnot]
      have hm_empty : ((insert m (colW m x)).filter (fun t => m < t)) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
        intro ht
        rcases ht with rfl | htm
        · omega
        · have : t < m := Finset.mem_range.mp (Finset.mem_filter.mp htm).1
          omega
      have hsum_shift :
          (colW m x).sum (fun i => 3 ^ ((insert m (colW m x)).filter (fun t => i < t)).card * 2 ^ i) =
          3 * (colW m x).sum (fun i => 3 ^ ((colW m x).filter (fun t => i < t)).card * 2 ^ i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have him : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hfilt : (insert m (colW m x)).filter (fun t => i < t) =
            insert m ((colW m x).filter (fun t => i < t)) := by
          rw [Finset.filter_insert, if_pos him]
        have hnotf : m ∉ (colW m x).filter (fun t => i < t) := fun hm =>
          hnot (Finset.mem_filter.mp hm).1
        rw [hfilt, Finset.card_insert_of_notMem hnotf, pow_succ]
        ring
      rw [hm_empty, Finset.card_empty, pow_zero, one_mul, hsum_shift, pow_succ]
      ring

private lemma colTn_lt_two_pow3 (n x : ℕ) (hx : x < 2 ^ (n + 1)) :
    ∀ i : ℕ, i ≤ n → colTn i x < 2 * 3 ^ (colW i x).card * 2 ^ (n - i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : colW 0 x = ∅ := by simp [colW]
    simp only [colTn, h0, Finset.card_empty, pow_zero, mul_one, Nat.sub_zero]
    rw [pow_succ'] at hx
    exact hx
  | succ m ih =>
    intro hm
    have ihm := ih (by omega)
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    rw [hsub, pow_succ'] at ihm
    have hnot : m ∉ colW m x := by simp [colW]
    have hWsucc : colW (m + 1) x = if colTn m x % 2 = 1 then insert m (colW m x) else colW m x := by
      unfold colW; rw [Finset.range_add_one, Finset.filter_insert]
    change colT (colTn m x) < 2 * 3 ^ (colW (m + 1) x).card * 2 ^ (n - (m + 1))
    unfold colT
    by_cases hev : colTn m x % 2 = 0
    · have hnotodd : ¬ (colTn m x % 2 = 1) := by omega
      rw [if_pos hev, hWsucc, if_neg hnotodd]
      have hre : 2 * 3 ^ (colW m x).card * (2 * 2 ^ (n - (m + 1))) =
          2 * (2 * 3 ^ (colW m x).card * 2 ^ (n - (m + 1))) := by ring
      rw [hre] at ihm
      omega
    · have hodd : colTn m x % 2 = 1 := by omega
      rw [if_neg hev, hWsucc, if_pos hodd, Finset.card_insert_of_notMem hnot]
      have hre : 2 * 3 ^ (colW m x).card * (2 * 2 ^ (n - (m + 1))) =
          2 * (2 * 3 ^ (colW m x).card * 2 ^ (n - (m + 1))) := by ring
      have hre2 : 2 * 3 ^ ((colW m x).card + 1) * 2 ^ (n - (m + 1)) =
          3 * (2 * 3 ^ (colW m x).card * 2 ^ (n - (m + 1))) := by rw [pow_succ]; ring
      rw [hre] at ihm
      rw [hre2]
      omega

private lemma colTn_band_bounds (n x : ℕ) (hx1 : 2 ^ n ≤ x) (hx2 : x < 2 ^ (n + 1))
    (hk : 0 < (colW n x).card) :
    3 ^ (colW n x).card < colTn n x ∧ colTn n x < 2 * 3 ^ (colW n x).card := by
  have haff := colTn_affine n x
  have hsum_pos : 0 < (colW n x).sum (fun i => 3 ^ ((colW n x).filter (fun t => i < t)).card * 2 ^ i) := by
    obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hk
    have hterm : 0 < 3 ^ ((colW n x).filter (fun t => i0 < t)).card * 2 ^ i0 :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have hle : 3 ^ ((colW n x).filter (fun t => i0 < t)).card * 2 ^ i0 ≤
        (colW n x).sum (fun i => 3 ^ ((colW n x).filter (fun t => i < t)).card * 2 ^ i) :=
      Finset.single_le_sum (f := fun i => 3 ^ ((colW n x).filter (fun t => i < t)).card * 2 ^ i) (fun _ _ => Nat.zero_le _) hi0
    omega
  have hlow : 3 ^ (colW n x).card < colTn n x := by
    have hmul : 2 ^ n * 3 ^ (colW n x).card < 2 ^ n * colTn n x := by
      rw [haff]
      have h1 : 3 ^ (colW n x).card * 2 ^ n ≤ 3 ^ (colW n x).card * x := Nat.mul_le_mul_left _ hx1
      have hcomm : 2 ^ n * 3 ^ (colW n x).card = 3 ^ (colW n x).card * 2 ^ n := mul_comm _ _
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hup : colTn n x < 2 * 3 ^ (colW n x).card := by
    have h := colTn_lt_two_pow3 n x hx2 n le_rfl
    simpa [Nat.sub_self] using h
  exact ⟨hlow, hup⟩

theorem Conjectures.Collatz.ReturnEndpoint : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); ∀ n k y : ℕ, ∀ s : Finset ℕ, s ⊆ Finset.range n → s.card = k → 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → ((∃ x : ℕ, x ∈ I n ∧ W n x = s ∧ (Tn n x : ℕ) = y) ↔ Nat.ModEq (3 ^ k) (2 ^ n * y) (s.sum (fun i => 3 ^ (s.filter (fun t => i < t)).card * 2 ^ i))))) := by
  classical
  dsimp only
  intro n k y s hs hcard hk hylt1 hylt2
  constructor
  · rintro ⟨x, _, hxW, hxT⟩
    change colW n x = s at hxW
    change colTn n x = y at hxT
    have haff := colTn_affine n x
    rw [hxW, hcard, hxT] at haff
    change (2 ^ n * y) % 3 ^ k = (s.sum (fun i => 3 ^ (s.filter (fun t => i < t)).card * 2 ^ i)) % 3 ^ k
    rw [haff, Nat.mul_add_mod_self_left]
  · intro hmod
    have hmem : s ∈ (Finset.Ico (2 ^ n) (2 ^ (n + 1))).image (colW n) := by
      rw [return_word_image n]
      exact Finset.mem_powerset.mpr hs
    rcases Finset.mem_image.mp hmem with ⟨x, hxI, hxW⟩
    refine ⟨x, hxI, hxW, ?_⟩
    have hx' := Finset.mem_Ico.mp hxI
    have haff := colTn_affine n x
    rw [hxW, hcard] at haff
    have hmod_x : Nat.ModEq (3 ^ k) (2 ^ n * colTn n x)
        (s.sum (fun i => 3 ^ (s.filter (fun t => i < t)).card * 2 ^ i)) := by
      change (2 ^ n * colTn n x) % 3 ^ k = _
      rw [haff, Nat.mul_add_mod_self_left]
    have hmod_xy : Nat.ModEq (3 ^ k) (2 ^ n * colTn n x) (2 ^ n * y) := hmod_x.trans hmod.symm
    have hcop : Nat.Coprime (3 ^ k) (2 ^ n) := (by decide : Nat.Coprime 3 2).pow k n
    have hxy : Nat.ModEq (3 ^ k) (colTn n x) y := hmod_xy.cancel_left_of_coprime hcop
    have hband := colTn_band_bounds n x hx'.1 hx'.2 (by rw [hxW, hcard]; exact hk)
    rw [hxW, hcard] at hband
    change colTn n x % 3 ^ k = y % 3 ^ k at hxy
    have hdiv1 : colTn n x / 3 ^ k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have h3kpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
    have hdiv2 : y / 3 ^ k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have heq1 := (Nat.div_add_mod (colTn n x) (3 ^ k)).symm
    have heq2 := (Nat.div_add_mod y (3 ^ k)).symm
    rw [hdiv1, mul_one] at heq1
    rw [hdiv2, mul_one] at heq2
    change colTn n x = y
    omega
