import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Function
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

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

private theorem return_endpoint_local : (by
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

private lemma pow2_q_lte : ∀ m : ℕ,
    ∃ c : ℕ, 2 ^ (2 * 3 ^ m) = 1 + 3 ^ (m + 1) * c ∧ c % 3 ≠ 0 := by
  intro m
  induction m with
  | zero =>
    exact ⟨1, by decide, by decide⟩
  | succ r ih =>
    obtain ⟨c, hc, hc3⟩ := ih
    have hq : 2 * 3 ^ (r + 1) = 3 * (2 * 3 ^ r) := by
      rw [pow_succ]; ring
    have hcube : 2 ^ (2 * 3 ^ (r + 1)) = (1 + 3 ^ (r + 1) * c) ^ 3 := by
      rw [hq, mul_comm 3, pow_mul, hc]
    refine ⟨c + 3 ^ (r + 1) * c ^ 2 + 3 ^ (2 * r + 1) * c ^ 3, ?_, ?_⟩
    · rw [hcube]
      have h3a : 3 ^ (r + 2) * (3 ^ (r + 1) * c ^ 2) = 3 * (3 ^ (r + 1)) ^ 2 * c ^ 2 := by
        rw [pow_succ]; ring
      have h3b : 3 ^ (r + 2) * (3 ^ (2 * r + 1) * c ^ 3) = (3 ^ (r + 1)) ^ 3 * c ^ 3 := by
        have : 3 ^ (r + 2) * 3 ^ (2 * r + 1) = 3 ^ (3 * (r + 1)) := by
          rw [← pow_add]; congr 1; omega
        rw [← mul_assoc, this, mul_comm 3, pow_mul]
      calc (1 + 3 ^ (r + 1) * c) ^ 3
          = 1 + 3 * 3 ^ (r + 1) * c + 3 * (3 ^ (r + 1)) ^ 2 * c ^ 2 + (3 ^ (r + 1)) ^ 3 * c ^ 3 := by ring
        _ = 1 + 3 ^ (r + 2) * c + 3 ^ (r + 2) * (3 ^ (r + 1) * c ^ 2) +
              3 ^ (r + 2) * (3 ^ (2 * r + 1) * c ^ 3) := by
            rw [← h3a, ← h3b, pow_succ]; ring
        _ = 1 + 3 ^ (r + 2) * (c + 3 ^ (r + 1) * c ^ 2 + 3 ^ (2 * r + 1) * c ^ 3) := by ring
    · have hd1 : 3 ∣ 3 ^ (r + 1) * c ^ 2 :=
        dvd_mul_of_dvd_left (by rw [pow_succ]; exact dvd_mul_left 3 _) _
      have hd2 : 3 ∣ 3 ^ (2 * r + 1) * c ^ 3 :=
        dvd_mul_of_dvd_left (by rw [pow_succ]; exact dvd_mul_left 3 _) _
      obtain ⟨u, hu⟩ := hd1
      obtain ⟨v, hv⟩ := hd2
      rw [hu, hv]
      omega

private lemma dvd_pow3_lt : ∀ m t : ℕ, t ∣ 3 ^ (m + 1) → t < 3 ^ (m + 1) → t ∣ 3 ^ m := by
  intro m
  induction m with
  | zero =>
    intro t hdvd hlt
    have h3 : 3 ^ (0 + 1) = 3 := by decide
    have h1 : 3 ^ 0 = 1 := by decide
    rw [h3] at hdvd hlt
    rw [h1]
    obtain ⟨k, hk⟩ := hdvd
    have ht1 : t = 1 := by
      cases t with
      | zero => simp at hk
      | succ s =>
        cases s with
        | zero => rfl
        | succ u =>
          cases k with
          | zero => simp at hk
          | succ k' =>
            cases k' with
            | zero => omega
            | succ k'' =>
              have hge : 4 ≤ (u + 2) * (k'' + 2) := by
                calc 4 = 2 * 2 := by decide
                  _ ≤ (u + 2) * (k'' + 2) := Nat.mul_le_mul (by omega) (by omega)
              change 3 = (u + 2) * (k'' + 2) at hk
              omega
    rw [ht1]
  | succ r ih =>
    intro t hdvd hlt
    by_cases h3t : 3 ∣ t
    · obtain ⟨s, rfl⟩ := h3t
      have hs_dvd : s ∣ 3 ^ (r + 1) := by
        rw [pow_succ'] at hdvd
        exact (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp hdvd
      have hs_lt : s < 3 ^ (r + 1) := by
        rw [pow_succ'] at hlt
        omega
      have hs_prev := ih s hs_dvd hs_lt
      rw [pow_succ']
      exact mul_dvd_mul_left 3 hs_prev
    · have hcop : Nat.Coprime t 3 := by
        have h3nz : t % 3 ≠ 0 := fun h => h3t (Nat.dvd_of_mod_eq_zero h)
        have hlt3 : t % 3 = 1 ∨ t % 3 = 2 := by omega
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
        rcases hlt3 with h1 | h2
        · rw [h1]; decide
        · rw [h2]; decide
      have hcop_pow : Nat.Coprime t (3 ^ (r + 2)) := hcop.pow_right (r + 2)
      have ht1 : t ∣ 1 := by
        have := Nat.gcd_eq_left hdvd
        rw [hcop_pow.gcd_eq_one] at this
        rw [← this]
      have ht_eq1 : t = 1 := Nat.dvd_one.mp ht1
      rw [ht_eq1]
      exact one_dvd _

private lemma pow2_modeq_gcd {M : ℕ} (hcop : Nat.Coprime 2 M) :
    ∀ b a : ℕ, Nat.ModEq M (2 ^ a) 1 → Nat.ModEq M (2 ^ b) 1 →
      Nat.ModEq M (2 ^ Nat.gcd a b) 1 := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a ha hb
    by_cases hb0 : b = 0
    · subst hb0; simpa using ha
    · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
      have hrem : Nat.ModEq M (2 ^ (a % b)) 1 := by
        have hdiv : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
        have hq : Nat.ModEq M (2 ^ (b * (a / b))) 1 := by
          rw [pow_mul]
          simpa using hb.pow (a / b)
        have hmul : Nat.ModEq M (2 ^ (b * (a / b)) * 2 ^ (a % b)) (2 ^ (b * (a / b)) * 1) := by
          rw [← pow_add, ← hdiv, mul_one]
          exact ha.trans hq.symm
        exact hmul.cancel_left_of_coprime (hcop.pow_left _).symm
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      exact ih (a % b) hlt b hb hrem

private lemma pow2_modeq_one_iff {k d : ℕ} (hk : 0 < k) :
    Nat.ModEq (3 ^ k) (2 ^ d) 1 ↔ 2 * 3 ^ (k - 1) ∣ d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  constructor
  · intro hd
    have hq_modeq : Nat.ModEq (3 ^ (m + 1)) (2 ^ (2 * 3 ^ m)) 1 := by
      obtain ⟨c, hc, _⟩ := pow2_q_lte m
      change 2 ^ (2 * 3 ^ m) % 3 ^ (m + 1) = 1 % 3 ^ (m + 1)
      rw [hc, Nat.add_mul_mod_self_left]
    have hcop : Nat.Coprime 2 (3 ^ (m + 1)) := (by decide : Nat.Coprime 2 3).pow_right (m + 1)
    have hgcd_modeq : Nat.ModEq (3 ^ (m + 1)) (2 ^ Nat.gcd d (2 * 3 ^ m)) 1 :=
      pow2_modeq_gcd hcop _ _ hd hq_modeq
    have h2d : 2 ∣ d := by
      have h3 : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ]; exact dvd_mul_left 3 _
      have hmod3 : Nat.ModEq 3 (2 ^ d) 1 := hd.of_dvd h3
      by_contra hodd
      have h2m : 2 ^ d % 3 = 2 := by
        have : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
          intro n; induction n with
          | zero => decide
          | succ r ih =>
            rw [pow_succ]
            by_cases hr : r % 2 = 0
            · have hr1 : (r + 1) % 2 ≠ 0 := by omega
              simp [hr, hr1] at ih ⊢; omega
            · have hr1 : (r + 1) % 2 = 0 := by omega
              simp [hr, hr1] at ih ⊢; omega
        rw [this, if_neg (by omega)]
      change 2 ^ d % 3 = 1 % 3 at hmod3
      omega
    set g := Nat.gcd d (2 * 3 ^ m)
    have hg_dvd_q : g ∣ 2 * 3 ^ m := Nat.gcd_dvd_right d _
    have h2g : 2 ∣ g := Nat.dvd_gcd h2d (dvd_mul_right 2 _)
    by_cases heq : g = 2 * 3 ^ m
    · rw [← heq]; exact Nat.gcd_dvd_left d _
    · exfalso
      obtain ⟨t, ht⟩ := h2g
      have ht_dvd : t ∣ 3 ^ m := by
        rcases hg_dvd_q with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        have hu' : 2 * 3 ^ m = 2 * (t * u) := by rw [hu, ht]; ring
        omega
      have hqpos : 0 < 2 * 3 ^ m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      have ht_lt : t < 3 ^ m := by
        have hle : g ≤ 2 * 3 ^ m := Nat.le_of_dvd hqpos hg_dvd_q
        omega
      cases m with
      | zero =>
        have hgpos : 0 < g := Nat.gcd_pos_of_pos_right d hqpos
        have : 3 ^ 0 = 1 := by decide
        omega
      | succ r =>
        have ht_dvd_prev : t ∣ 3 ^ r := dvd_pow3_lt r t ht_dvd ht_lt
        have hg_dvd_prev : g ∣ 2 * 3 ^ r := by rw [ht]; exact mul_dvd_mul_left 2 ht_dvd_prev
        obtain ⟨u, hu⟩ := hg_dvd_prev
        have hprev_modeq : Nat.ModEq (3 ^ (r + 2)) (2 ^ (2 * 3 ^ r)) 1 := by
          rw [hu, pow_mul]
          simpa using hgcd_modeq.pow u
        obtain ⟨c, hc, hc3⟩ := pow2_q_lte r
        rw [hc] at hprev_modeq
        have hdvd : 3 ^ (r + 2) ∣ 3 ^ (r + 1) * c := by
          have h1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + 3 ^ (r + 1) * c)).mp hprev_modeq.symm
          rwa [Nat.add_sub_cancel_left] at h1
        rw [pow_succ] at hdvd
        have h3c : 3 ∣ c := (mul_dvd_mul_iff_left (Nat.ne_of_gt (Nat.pow_pos (by decide)))).mp hdvd
        omega
  · rintro ⟨u, rfl⟩
    obtain ⟨c, hc, _⟩ := pow2_q_lte m
    have hq_modeq : Nat.ModEq (3 ^ (m + 1)) (2 ^ (2 * 3 ^ m)) 1 := by
      change 2 ^ (2 * 3 ^ m) % 3 ^ (m + 1) = 1 % 3 ^ (m + 1)
      rw [hc, Nat.add_mul_mod_self_left]
    rw [pow_mul]
    simpa using hq_modeq.pow u

private lemma pow2_modeq_iff {k a b : ℕ} (hk : 0 < k) :
    Nat.ModEq (3 ^ k) (2 ^ a) (2 ^ b) ↔ a % (2 * 3 ^ (k - 1)) = b % (2 * 3 ^ (k - 1)) := by
  have hcop : Nat.Coprime 2 (3 ^ k) := (by decide : Nat.Coprime 2 3).pow_right k
  have hle_case : ∀ x y : ℕ, x ≤ y →
      (Nat.ModEq (3 ^ k) (2 ^ x) (2 ^ y) ↔ x % (2 * 3 ^ (k - 1)) = y % (2 * 3 ^ (k - 1))) := by
    intro x y hxy
    have hmul : Nat.ModEq (3 ^ k) (2 ^ x) (2 ^ y) ↔ Nat.ModEq (3 ^ k) (2 ^ (y - x)) 1 := by
      have hy : y = x + (y - x) := (Nat.add_sub_of_le hxy).symm
      constructor
      · intro h
        have h' : Nat.ModEq (3 ^ k) (2 ^ x * 2 ^ (y - x)) (2 ^ x * 1) := by
          rw [← pow_add, ← hy, mul_one]; exact h.symm
        exact h'.cancel_left_of_coprime (hcop.pow_left x).symm
      · intro h
        have h' : Nat.ModEq (3 ^ k) (2 ^ x * 1) (2 ^ x * 2 ^ (y - x)) :=
          Nat.ModEq.mul_left (2 ^ x) h.symm
        simpa [← pow_add, ← hy] using h'
    rw [hmul, pow2_modeq_one_iff hk]
    constructor
    · rintro ⟨m, hm⟩
      have hy : y = x + 2 * 3 ^ (k - 1) * m := by omega
      rw [hy, Nat.add_mul_mod_self_left]
    · intro hmod
      have h1 : x = 2 * 3 ^ (k - 1) * (x / (2 * 3 ^ (k - 1))) + x % (2 * 3 ^ (k - 1)) :=
        (Nat.div_add_mod _ _).symm
      have h2 : y = 2 * 3 ^ (k - 1) * (y / (2 * 3 ^ (k - 1))) + y % (2 * 3 ^ (k - 1)) :=
        (Nat.div_add_mod _ _).symm
      refine ⟨y / (2 * 3 ^ (k - 1)) - x / (2 * 3 ^ (k - 1)), ?_⟩
      have hdivle : x / (2 * 3 ^ (k - 1)) ≤ y / (2 * 3 ^ (k - 1)) := Nat.div_le_div_right hxy
      rw [Nat.mul_sub]
      omega
  rcases le_total a b with hab | hba
  · exact hle_case a b hab
  · rw [Nat.ModEq.comm, eq_comm]
    exact hle_case b a hba

private theorem return_units_local : (by
  classical
  exact (let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ k u : ℕ, 0 < k → u % 3 ≠ 0 → ∃ a : ℕ, a < q k ∧ ∀ t : ℕ, (Nat.ModEq (3 ^ k) (2 ^ t) u ↔ t % (q k) = a))) := by
  classical
  dsimp only
  intro k u hk hu3
  set q := 2 * 3 ^ (k - 1)
  have h3kpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  let U : Finset ℕ := (Finset.range (3 ^ k)).filter (fun r => r % 3 ≠ 0)
  let f : ℕ → ℕ := fun a => 2 ^ a % 3 ^ k
  have hsub : (Finset.range q).image f ⊆ U := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨a, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ h3kpos), ?_⟩
    have h3dvd : 3 ∣ 3 ^ k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [pow_succ]; exact dvd_mul_left 3 _
    have hmod3 : (2 ^ a % 3 ^ k) % 3 = 2 ^ a % 3 := Nat.mod_mod_of_dvd _ h3dvd
    rw [hmod3]
    have h2nz : ∀ n : ℕ, 2 ^ n % 3 ≠ 0 := by
      intro n; induction n with
      | zero => decide
      | succ t ih => rw [pow_succ]; omega
    exact h2nz a
  have hinj : Set.InjOn f (Finset.range q : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < q := Finset.mem_range.mp ha
    have hb' : b < q := Finset.mem_range.mp hb
    have hmeq : Nat.ModEq (3 ^ k) (2 ^ a) (2 ^ b) := hab
    have hmod := (pow2_modeq_iff hk).mp hmeq
    rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod
    exact hmod
  have hcard_img : ((Finset.range q).image f).card = q := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcard_U : U.card = q := by
    let M3 : Finset ℕ := (Finset.range (3 ^ k)).filter (fun r => r % 3 = 0)
    have hM3_eq : M3 = (Finset.range (3 ^ (k - 1))).image (fun j => 3 * j) := by
      ext r
      simp only [M3, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      have hpowk : 3 ^ k = 3 * 3 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ']
      constructor
      · rintro ⟨hrlt, hr3⟩
        exact ⟨r / 3, by omega, by omega⟩
      · rintro ⟨j, hjlt, rfl⟩
        exact ⟨by omega, by omega⟩
    have hM3_card : M3.card = 3 ^ (k - 1) := by
      rw [hM3_eq, Finset.card_image_of_injOn, Finset.card_range]
      intro x _ y _ hxy; dsimp only at hxy; omega
    have hsplit : M3.card + U.card = 3 ^ k := by
      have hunion : M3 ∪ U = Finset.range (3 ^ k) := by
        ext r; simp only [M3, U, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        tauto
      have hdisj : Disjoint M3 U := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        exact (Finset.mem_filter.mp hr2).2 (Finset.mem_filter.mp hr1).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
    have hpowk : 3 ^ k = 3 * 3 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [pow_succ']
    omega
  have heq_img : (Finset.range q).image f = U :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img, hcard_U])
  have hu_mem : u % 3 ^ k ∈ U := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ h3kpos), ?_⟩
    have h3dvd : 3 ∣ 3 ^ k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [pow_succ]; exact dvd_mul_left 3 _
    rw [Nat.mod_mod_of_dvd _ h3dvd]
    exact hu3
  rw [← heq_img] at hu_mem
  rcases Finset.mem_image.mp hu_mem with ⟨a, ha_rng, ha_eq⟩
  have ha_lt : a < q := Finset.mem_range.mp ha_rng
  have ha_modeq : Nat.ModEq (3 ^ k) (2 ^ a) u := ha_eq
  refine ⟨a, ha_lt, ?_⟩
  intro t
  have h1 : Nat.ModEq (3 ^ k) (2 ^ t) u ↔ Nat.ModEq (3 ^ k) (2 ^ t) (2 ^ a) :=
    ⟨fun h => h.trans ha_modeq.symm, fun h => h.trans ha_modeq⟩
  rw [h1, pow2_modeq_iff hk, Nat.mod_eq_of_lt ha_lt]


private lemma mod_unique_short {L q a t1 t2 : ℕ} (hq : 0 < q)
    (h1 : L ≤ t1) (h1' : t1 < L + q) (hm1 : t1 % q = a)
    (h2 : L ≤ t2) (h2' : t2 < L + q) (hm2 : t2 % q = a) : t1 = t2 := by
  rcases le_total t1 t2 with hle | hle
  · have hdvd : q ∣ t2 - t1 := by
      have h1e := (Nat.div_add_mod t1 q).symm
      have h2e := (Nat.div_add_mod t2 q).symm
      refine ⟨t2 / q - t1 / q, ?_⟩
      have hdle : t1 / q ≤ t2 / q := Nat.div_le_div_right hle
      rw [Nat.mul_sub]
      omega
    have hlt : t2 - t1 < q := by omega
    have h0 : t2 - t1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  · have hdvd : q ∣ t1 - t2 := by
      have h1e := (Nat.div_add_mod t1 q).symm
      have h2e := (Nat.div_add_mod t2 q).symm
      refine ⟨t1 / q - t2 / q, ?_⟩
      have hdle : t2 / q ≤ t1 / q := Nat.div_le_div_right hle
      rw [Nat.mul_sub]
      omega
    have hlt : t1 - t2 < q := by omega
    have h0 : t1 - t2 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega

private lemma count_mod_full_block (L q a : ℕ) (hq : 0 < q) (ha : a < q) :
    ((Finset.Ico L (L + q)).filter (fun t => t % q = a)).card = 1 := by
  let r : ℕ := (q + a - L % q) % q
  have hrlt : r < q := Nat.mod_lt _ hq
  have hmod_r : (L + r) % q = a := by
    have hLm : L % q < q := Nat.mod_lt L hq
    have h1 : (L + (q + a - L % q)) % q = a := by
      have heq : L + (q + a - L % q) = q * (L / q + 1) + a := by
        have := (Nat.div_add_mod L q).symm
        rw [mul_add, mul_one]; omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    have h2 : (L + r) % q = (L + (q + a - L % q)) % q := by
      dsimp [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h2, h1]
  have heq : (Finset.Ico L (L + q)).filter (fun t => t % q = a) = {L + r} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨ht1, ht2⟩, htm⟩
      exact mod_unique_short hq ht1 ht2 htm (by omega) (by omega) hmod_r
    · rintro rfl
      exact ⟨⟨by omega, by omega⟩, hmod_r⟩
  rw [heq, Finset.card_singleton]

private lemma count_mod_Ico_aux : ∀ h L q a : ℕ, 0 < q → a < q →
    let c := ((Finset.Ico L (L + h)).filter (fun t => t % q = a)).card
    q * c ≤ h + q ∧ h ≤ q * c + q := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro L q a hq ha
    dsimp only
    by_cases hlt : h < q
    · have hcle1 : ((Finset.Ico L (L + h)).filter (fun t => t % q = a)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro t1 ht1 t2 ht2
        rcases Finset.mem_filter.mp ht1 with ⟨ht1I, hm1⟩
        rcases Finset.mem_filter.mp ht2 with ⟨ht2I, hm2⟩
        rcases Finset.mem_Ico.mp ht1I with ⟨h1a, h1b⟩
        rcases Finset.mem_Ico.mp ht2I with ⟨h2a, h2b⟩
        exact mod_unique_short hq h1a (by omega) hm1 h2a (by omega) hm2
      have hmul : q * ((Finset.Ico L (L + h)).filter (fun t => t % q = a)).card ≤ q * 1 :=
        Nat.mul_le_mul_left q hcle1
      omega
    · have hsplit : Finset.Ico L (L + h) = Finset.Ico L (L + q) ∪ Finset.Ico (L + q) (L + h) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico L (L + q)) (Finset.Ico (L + q) (L + h)) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega
      have hcard_eq : ((Finset.Ico L (L + h)).filter (fun t => t % q = a)).card =
          1 + ((Finset.Ico (L + q) ((L + q) + (h - q))).filter (fun t => t % q = a)).card := by
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          count_mod_full_block L q a hq ha]
        have hadd : L + h = (L + q) + (h - q) := by omega
        rw [hadd]
      have hih := ih (h - q) (by omega) (L + q) q a hq ha
      dsimp only at hih
      rw [hcard_eq]
      rw [Nat.mul_add, mul_one]
      omega

private lemma count_mod_Ico (L n q a : ℕ) (hq : 0 < q) (ha : a < q) :
    let c := ((Finset.Ico L n).filter (fun t => t % q = a)).card
    q * c ≤ (n - L) + q ∧ (n - L) ≤ q * c + q := by
  by_cases hLn : L ≤ n
  · have h := count_mod_Ico_aux (n - L) L q a hq ha
    dsimp only at h ⊢
    rwa [Nat.add_sub_of_le hLn] at h
  · have hemp : Finset.Ico L n = ∅ := Finset.Ico_eq_empty (by omega)
    dsimp only
    rw [hemp, Finset.filter_empty, Finset.card_empty]
    omega

private def lowBound (s' : Finset ℕ) : ℕ :=
  if h : s'.Nonempty then s'.max' h + 1 else 0

private lemma lowBound_gt {s' : Finset ℕ} {i t : ℕ} (hi : i ∈ s') (ht : lowBound s' ≤ t) : i < t := by
  have hne : s'.Nonempty := ⟨i, hi⟩
  have hlb : lowBound s' = s'.max' hne + 1 := dif_pos hne
  have hle : i ≤ s'.max' hne := Finset.le_max' s' i hi
  omega

private lemma insert_max_eq {s' : Finset ℕ} {t : ℕ} (ht : lowBound s' ≤ t) :
    (insert t s').max' (Finset.insert_nonempty t s') = t := by
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact le_rfl
    · exact le_of_lt (lowBound_gt his ht)
  · exact Finset.le_max' _ t (Finset.mem_insert_self t s')

private lemma notMem_of_lowBound {s' : Finset ℕ} {t : ℕ} (ht : lowBound s' ≤ t) : t ∉ s' := by
  intro hmem
  exact lt_irrefl t (lowBound_gt hmem ht)

private lemma erase_max_lowBound {s : Finset ℕ} (hne : s.Nonempty) :
    lowBound (s.erase (s.max' hne)) ≤ s.max' hne := by
  unfold lowBound
  split_ifs with hne'
  · have hm := Finset.max'_mem (s.erase (s.max' hne)) hne'
    have hne_eq : (s.erase (s.max' hne)).max' hne' ≠ s.max' hne := (Finset.mem_erase.mp hm).1
    have hle : (s.erase (s.max' hne)).max' hne' ≤ s.max' hne :=
      Finset.le_max' s _ (Finset.mem_erase.mp hm).2
    omega
  · exact Nat.zero_le _

private lemma powersetCard_biUnion_eq (n k : ℕ) (hk : 0 < k) :
    (Finset.range n).powersetCard k =
      ((Finset.range n).powersetCard (k - 1)).biUnion
        (fun s' => (Finset.Ico (lowBound s') n).image (fun t => insert t s')) := by
  ext s
  simp only [Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨hsub, hcard⟩
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let t := s.max' hne
    let s' := s.erase t
    refine ⟨s', ⟨?_, ?_⟩, t, ⟨erase_max_lowBound hne, ?_⟩, Finset.insert_erase (Finset.max'_mem s hne)⟩
    · exact (Finset.erase_subset t s).trans hsub
    · rw [Finset.card_erase_of_mem (Finset.max'_mem s hne), hcard]
    · exact Finset.mem_range.mp (hsub (Finset.max'_mem s hne))
  · rintro ⟨s', ⟨hsub', hcard'⟩, t, ⟨htlo, htn⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Finset.mem_range.mpr htn
      · exact hsub' his
    · rw [Finset.card_insert_of_notMem (notMem_of_lowBound htlo), hcard']
      omega

private lemma powersetCard_biUnion_disjoint (n k : ℕ) :
    Set.PairwiseDisjoint (((Finset.range n).powersetCard (k - 1)) : Set (Finset ℕ))
      (fun s' => (Finset.Ico (lowBound s') n).image (fun t => insert t s')) := by
  intro s1 _ s2 _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro s hs1 hs2
  rcases Finset.mem_image.mp hs1 with ⟨t1, ht1, h1eq⟩
  rcases Finset.mem_image.mp hs2 with ⟨t2, ht2, h2eq⟩
  have hlo1 : lowBound s1 ≤ t1 := (Finset.mem_Ico.mp ht1).1
  have hlo2 : lowBound s2 ≤ t2 := (Finset.mem_Ico.mp ht2).1
  have ht_eq : t1 = t2 := by
    have hm1 := insert_max_eq hlo1
    have hm2 := insert_max_eq hlo2
    have hmax_eq : (insert t1 s1).max' (Finset.insert_nonempty t1 s1) =
        (insert t2 s2).max' (Finset.insert_nonempty t2 s2) := by
      congr 1; exact h1eq.trans h2eq.symm
    omega
  subst ht_eq
  have heq_ins : insert t1 s1 = insert t1 s2 := h1eq.trans h2eq.symm
  have hs_eq : s1 = s2 := by
    have h1 := Finset.erase_insert (notMem_of_lowBound hlo1)
    have h2 := Finset.erase_insert (notMem_of_lowBound hlo2)
    rw [← h1, heq_ins, h2]
  exact hne hs_eq

private lemma insert_weight_sum {s' : Finset ℕ} {t : ℕ} (ht : lowBound s' ≤ t) :
    (insert t s').sum (fun i => 3 ^ ((insert t s').filter (fun r => i < r)).card * 2 ^ i) =
      3 * s'.sum (fun i => 3 ^ (s'.filter (fun r => i < r)).card * 2 ^ i) + 2 ^ t := by
  have hnot : t ∉ s' := notMem_of_lowBound ht
  rw [Finset.sum_insert hnot]
  have ht_empty : (insert t s').filter (fun r => t < r) = ∅ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
    intro hr
    rcases hr with rfl | hrs
    · omega
    · have := lowBound_gt hrs ht; omega
  have hshift :
      s'.sum (fun i => 3 ^ ((insert t s').filter (fun r => i < r)).card * 2 ^ i) =
      3 * s'.sum (fun i => 3 ^ (s'.filter (fun r => i < r)).card * 2 ^ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hit : i < t := lowBound_gt hi ht
    have hfilt : (insert t s').filter (fun r => i < r) = insert t (s'.filter (fun r => i < r)) := by
      rw [Finset.filter_insert, if_pos hit]
    have hnotf : t ∉ s'.filter (fun r => i < r) := fun hm => hnot (Finset.mem_filter.mp hm).1
    rw [hfilt, Finset.card_insert_of_notMem hnotf, pow_succ]
    ring
  rw [ht_empty, Finset.card_empty, pow_zero, one_mul, hshift]
  ring

private lemma return_error_core (n k y : ℕ) (hk : 0 < k) (hy1 : 3 ^ k < y) (hy2 : y < 2 * 3 ^ k)
    (hy3 : y % 3 ≠ 0) :
    let q := 2 * 3 ^ (k - 1)
    let N := ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x : ℕ => colTn n x = y)).card
    q * N ≤ Nat.choose n k + q * Nat.choose n (k - 1) ∧
    Nat.choose n k ≤ q * N + q * Nat.choose n (k - 1) := by
  intro q N
  let P : Finset ℕ → Prop := fun s =>
    Nat.ModEq (3 ^ k) (2 ^ n * y) (s.sum (fun i => 3 ^ (s.filter (fun r => i < r)).card * 2 ^ i))
  let goodK : Finset (Finset ℕ) := ((Finset.range n).powersetCard k).filter P
  have hN_eq : N = goodK.card := by
    let Xset := (Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x : ℕ => colTn n x = y)
    have hinj : Set.InjOn (colW n) (Xset : Set ℕ) :=
      (return_word_inj n).mono (Finset.filter_subset _ _)
    have himg : Xset.image (colW n) = goodK := by
      ext s
      simp only [Xset, goodK, P, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨x, ⟨hxI, hxT⟩, rfl⟩
        have hx' := Finset.mem_Ico.mp hxI
        have hsub : colW n x ⊆ Finset.range n := Finset.filter_subset _ _
        have hcard : (colW n x).card = k := by
          by_cases hc0 : (colW n x).card = 0
          · have haff := colTn_affine n x
            have hemp : colW n x = ∅ := Finset.card_eq_zero.mp hc0
            rw [hemp, Finset.card_empty, Finset.sum_empty, pow_zero, one_mul, add_zero, hxT] at haff
            have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
            have hy_le : y < 2 := by
              have : 2 ^ n * y < 2 ^ n * 2 := by rw [haff]; omega
              exact Nat.lt_of_mul_lt_mul_left this
            have h3k_ge3 : 3 ≤ 3 ^ k := by
              calc 3 = 3 ^ 1 := by decide
                _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
            omega
          · have hband := colTn_band_bounds n x hx'.1 hx'.2 (Nat.pos_of_ne_zero hc0)
            rw [hxT] at hband
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hpow : 3 ^ ((colW n x).card + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
              rw [pow_succ] at hpow
              omega
            · have hpow : 3 ^ (k + 1) ≤ 3 ^ (colW n x).card := Nat.pow_le_pow_right (by decide) (by omega)
              rw [pow_succ] at hpow
              omega
        have hmod := (return_endpoint_local n k y (colW n x) hsub hcard hk hy1 hy2).mp ⟨x, hxI, rfl, hxT⟩
        exact ⟨⟨hsub, hcard⟩, hmod⟩
      · rintro ⟨⟨hsub, hcard⟩, hmod⟩
        obtain ⟨x, hxI, hxW, hxT⟩ := (return_endpoint_local n k y s hsub hcard hk hy1 hy2).mpr hmod
        exact ⟨x, ⟨hxI, hxT⟩, hxW⟩
    dsimp [N]
    rw [← himg, Finset.card_image_of_injOn hinj]
  -- Decompose Nat.choose n k and goodK.card over s' ∈ powersetCard (k - 1)
  let baseSet := (Finset.range n).powersetCard (k - 1)
  have hchoose_sum : Nat.choose n k = ∑ s' ∈ baseSet, (n - lowBound s') := by
    have h1 : Nat.choose n k = ((Finset.range n).powersetCard k).card := by
      rw [Finset.card_powersetCard, Finset.card_range]
    rw [h1, powersetCard_biUnion_eq n k hk, Finset.card_biUnion (powersetCard_biUnion_disjoint n k)]
    apply Finset.sum_congr rfl
    intro s' _
    have hinj : Set.InjOn (fun t => insert t s') (Finset.Ico (lowBound s') n : Set ℕ) := by
      intro t1 ht1 t2 ht2 heq
      have hm1 := insert_max_eq (Finset.mem_Ico.mp ht1).1
      have hm2 := insert_max_eq (Finset.mem_Ico.mp ht2).1
      have hmax : (insert t1 s').max' (Finset.insert_nonempty t1 s') =
          (insert t2 s').max' (Finset.insert_nonempty t2 s') := by congr 1
      omega
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
  have hgood_sum : goodK.card =
      ∑ s' ∈ baseSet, ((Finset.Ico (lowBound s') n).filter
        (fun t => P (insert t s'))).card := by
    dsimp [goodK]
    rw [powersetCard_biUnion_eq n k hk, Finset.filter_biUnion,
      Finset.card_biUnion (fun s1 h1 s2 h2 hne => (powersetCard_biUnion_disjoint n k h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    apply Finset.sum_congr rfl
    intro s' _
    have hinj : Set.InjOn (fun t => insert t s') (Finset.Ico (lowBound s') n : Set ℕ) := by
      intro t1 ht1 t2 ht2 heq
      have hm1 := insert_max_eq (Finset.mem_Ico.mp ht1).1
      have hm2 := insert_max_eq (Finset.mem_Ico.mp ht2).1
      have hmax : (insert t1 s').max' (Finset.insert_nonempty t1 s') =
          (insert t2 s').max' (Finset.insert_nonempty t2 s') := by congr 1
      omega
    have hfilt_eq : ((Finset.Ico (lowBound s') n).image (fun t => insert t s')).filter P =
        ((Finset.Ico (lowBound s') n).filter (fun t => P (insert t s'))).image (fun t => insert t s') := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hP⟩; exact ⟨t, ⟨ht, hP⟩, rfl⟩
      · rintro ⟨t, ⟨ht, hP⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, hP⟩
    rw [hfilt_eq, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
  have hfiber : ∀ s' ∈ baseSet,
      q * ((Finset.Ico (lowBound s') n).filter (fun t => P (insert t s'))).card ≤ (n - lowBound s') + q ∧
      (n - lowBound s') ≤ q * ((Finset.Ico (lowBound s') n).filter (fun t => P (insert t s'))).card + q := by
    intro s' _
    let C := s'.sum (fun i => 3 ^ (s'.filter (fun r => i < r)).card * 2 ^ i)
    let u := 2 ^ n * y + 3 ^ k * (3 * C) - 3 * C
    have h3kle : 3 * C ≤ 3 ^ k * (3 * C) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have hu_add : u + 3 * C = 2 ^ n * y + 3 ^ k * (3 * C) := by dsimp [u]; omega
    have hu3 : u % 3 ≠ 0 := by
      have h3dvd : 3 ∣ 3 ^ k := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [pow_succ]; exact dvd_mul_left 3 _
      obtain ⟨m3, hm3⟩ := h3dvd
      have h2nz : ∀ m : ℕ, 2 ^ m % 3 ≠ 0 := by
        intro m; induction m with
        | zero => decide
        | succ r ih => rw [pow_succ]; omega
      have h2y3 : (2 ^ n * y) % 3 ≠ 0 := by
        have h1 := h2nz n
        rw [Nat.mul_mod]
        have hcases : 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by omega
        rcases hcases with h | h <;> rw [h] <;> omega
      have hu_mod : u % 3 = (2 ^ n * y) % 3 := by
        have h1 : (u + 3 * C) % 3 = u % 3 := by omega
        have h2 : (2 ^ n * y + 3 ^ k * (3 * C)) % 3 = (2 ^ n * y) % 3 := by
          have hmul3 : 3 ^ k * (3 * C) = 3 * (3 ^ k * C) := by ring
          rw [hmul3]; omega
        rw [← h1, hu_add, h2]
      rw [hu_mod]
      exact h2y3
    obtain ⟨a, ha_lt, ha_iff⟩ := return_units_local k u hk hu3
    have hP_iff : ∀ t ∈ Finset.Ico (lowBound s') n, P (insert t s') ↔ t % q = a := by
      intro t ht
      have htlo : lowBound s' ≤ t := (Finset.mem_Ico.mp ht).1
      dsimp [P]
      rw [insert_weight_sum htlo]
      have h1 : Nat.ModEq (3 ^ k) (2 ^ n * y) (3 * C + 2 ^ t) ↔ Nat.ModEq (3 ^ k) (2 ^ t) u := by
        have hu_meq : Nat.ModEq (3 ^ k) (u + 3 * C) (2 ^ n * y) := by
          change (u + 3 * C) % 3 ^ k = (2 ^ n * y) % 3 ^ k
          rw [hu_add, Nat.add_mul_mod_self_left]
        constructor
        · intro h
          have h' : Nat.ModEq (3 ^ k) (2 ^ t + 3 * C) (u + 3 * C) := by
            rw [Nat.add_comm (2 ^ t) (3 * C)]
            exact h.symm.trans hu_meq.symm
          exact Nat.ModEq.add_right_cancel' (3 * C) h'
        · intro h
          have h' : Nat.ModEq (3 ^ k) (u + 3 * C) (3 * C + 2 ^ t) := by
            rw [Nat.add_comm (3 * C) (2 ^ t)]
            exact h.symm.add_right (3 * C)
          exact hu_meq.symm.trans h'
      rw [h1]
      exact ha_iff t
    have hcard_eq : ((Finset.Ico (lowBound s') n).filter (fun t => P (insert t s'))).card =
        ((Finset.Ico (lowBound s') n).filter (fun t => t % q = a)).card := by
      congr 1
      apply Finset.filter_congr
      exact hP_iff
    rw [hcard_eq]
    exact count_mod_Ico (lowBound s') n q a (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) ha_lt
  have hbase_card : baseSet.card = Nat.choose n (k - 1) := by
    dsimp [baseSet]; rw [Finset.card_powersetCard, Finset.card_range]
  rw [hN_eq, hgood_sum, hchoose_sum]
  constructor
  · calc q * ∑ s' ∈ baseSet, ((Finset.Ico (lowBound s') n).filter (fun t => P (insert t s'))).card
        = ∑ s' ∈ baseSet, q * ((Finset.Ico (lowBound s') n).filter (fun t => P (insert t s'))).card :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ s' ∈ baseSet, ((n - lowBound s') + q) :=
          Finset.sum_le_sum (fun s' hs' => (hfiber s' hs').1)
      _ = (∑ s' ∈ baseSet, (n - lowBound s')) + ∑ _s' ∈ baseSet, q := Finset.sum_add_distrib
      _ = (∑ s' ∈ baseSet, (n - lowBound s')) + q * Nat.choose n (k - 1) := by
          simp [hbase_card, mul_comm]
  · calc ∑ s' ∈ baseSet, (n - lowBound s')
        ≤ ∑ s' ∈ baseSet, (q * ((Finset.Ico (lowBound s') n).filter (fun t => P (insert t s'))).card + q) :=
          Finset.sum_le_sum (fun s' hs' => (hfiber s' hs').2)
      _ = (∑ s' ∈ baseSet, q * ((Finset.Ico (lowBound s') n).filter (fun t => P (insert t s'))).card) +
            ∑ _s' ∈ baseSet, q := Finset.sum_add_distrib
      _ = q * (∑ s' ∈ baseSet, ((Finset.Ico (lowBound s') n).filter (fun t => P (insert t s'))).card) +
            q * Nat.choose n (k - 1) := by
          rw [← Finset.mul_sum]; simp [hbase_card, mul_comm]



private lemma tendsto_choose_div_pow (k : ℕ) :
    Filter.Tendsto (fun n : ℕ => (Nat.choose n k : ℝ) / (n : ℝ) ^ k)
      Filter.atTop (nhds ((1 : ℝ) / (Nat.factorial k : ℝ))) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hprod : Filter.Tendsto (fun n : ℕ => (∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ))) / (Nat.factorial k : ℝ))
      Filter.atTop (nhds ((1 : ℝ) / (Nat.factorial k : ℝ))) := by
    have h1_all : ∀ m : ℕ, Filter.Tendsto (fun n : ℕ => ∏ i ∈ Finset.range m, (1 - (i : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 1) := by
      intro m
      induction m with
      | zero => simp
      | succ r ih =>
        have hstep : Filter.Tendsto (fun n : ℕ => 1 - (r : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
          have hdiv : Filter.Tendsto (fun n : ℕ => (r : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
            tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)
          simpa using tendsto_const_nhds.sub hdiv
        simpa [Finset.prod_range_succ] using ih.mul hstep
    have h1 := h1_all k
    exact h1.div_const (Nat.factorial k : ℝ)
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max k 1)] with n hn
  have hkn : k ≤ n := le_trans (le_max_left k 1) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right k 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdesc_nat : n.descFactorial k = Nat.factorial k * Nat.choose n k :=
    Nat.descFactorial_eq_factorial_mul_choose n k
  have hdesc_prod : ∀ m : ℕ, m ≤ n →
      (n.descFactorial m : ℝ) = ∏ i ∈ Finset.range m, ((n : ℝ) - (i : ℝ)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega)]
      have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
      rw [hsub, mul_comm]
  have hprod_eq : (∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ))) * (n : ℝ) ^ k =
      (Nat.factorial k : ℝ) * (Nat.choose n k : ℝ) := by
    have hnk : (n : ℝ) ^ k = ∏ _i ∈ Finset.range k, (n : ℝ) := by rw [Finset.prod_const, Finset.card_range]
    rw [hnk, ← Finset.prod_mul_distrib]
    have hcongr : (∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) * (n : ℝ)) =
        ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
      apply Finset.prod_congr rfl
      intro i _
      field_simp [ne_of_gt hn_pos]
    rw [hcongr, ← hdesc_prod k hkn]
    exact_mod_cast hdesc_nat
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := ne_of_gt hfac_pos
  have hnk_ne : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hn_pos)
  rw [div_eq_div_iff hfac_ne hnk_ne]
  linarith

private theorem return_fixed_local : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let N : ℕ → ℕ → ℕ := fun n y : ℕ => ((I n).filter (fun x : ℕ => (Tn n x : ℕ) = y)).card; let q : ℕ → ℕ := fun k => 2 * 3 ^ (k - 1); ∀ k y : ℕ, 0 < k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → Filter.Tendsto (fun n : ℕ => (N n y : ℝ) / (n : ℝ) ^ k) Filter.atTop (nhds ((1 : ℝ) / ((q k : ℝ) * (Nat.factorial k : ℝ)))))) := by
  classical
  dsimp only
  intro k y hk hy1 hy2 hy3
  set q : ℕ := 2 * 3 ^ (k - 1)
  have hqpos_nat : 0 < q := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos_nat
  have hmain := tendsto_choose_div_pow k
  have herr : Filter.Tendsto (fun n : ℕ => (Nat.choose n (k - 1) : ℝ) / (n : ℝ) ^ k) Filter.atTop (nhds 0) := by
    have hprev := tendsto_choose_div_pow (k - 1)
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have hmul := hprev.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hkeq : k = (k - 1) + 1 := by omega
    have hpow : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by conv_lhs => rw [hkeq]; rw [pow_succ]
    rw [hpow]; ring
  have hlo : Filter.Tendsto (fun n : ℕ => ((Nat.choose n k : ℝ) / (n : ℝ) ^ k) / (q : ℝ) -
      (Nat.choose n (k - 1) : ℝ) / (n : ℝ) ^ k) Filter.atTop
      (nhds ((1 : ℝ) / ((q : ℝ) * (Nat.factorial k : ℝ)))) := by
    have h1 := (hmain.div_const (q : ℝ)).sub herr
    have heq : (1 : ℝ) / (Nat.factorial k : ℝ) / (q : ℝ) - 0 = (1 : ℝ) / ((q : ℝ) * (Nat.factorial k : ℝ)) := by
      rw [sub_zero, div_div, mul_comm]
    rwa [heq] at h1
  have hhi : Filter.Tendsto (fun n : ℕ => ((Nat.choose n k : ℝ) / (n : ℝ) ^ k) / (q : ℝ) +
      (Nat.choose n (k - 1) : ℝ) / (n : ℝ) ^ k) Filter.atTop
      (nhds ((1 : ℝ) / ((q : ℝ) * (Nat.factorial k : ℝ)))) := by
    have h1 := (hmain.div_const (q : ℝ)).add herr
    have heq : (1 : ℝ) / (Nat.factorial k : ℝ) / (q : ℝ) + 0 = (1 : ℝ) / ((q : ℝ) * (Nat.factorial k : ℝ)) := by
      rw [add_zero, div_div, mul_comm]
    rwa [heq] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < n)) k
    have hbd := (return_error_core n k y hk hy1 hy2 hy3).2
    have hbdR : (Nat.choose n k : ℝ) ≤ (q : ℝ) * (((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter
        (fun x : ℕ => colTn n x = y)).card : ℝ) + (q : ℝ) * (Nat.choose n (k - 1) : ℝ) := by
      exact_mod_cast hbd
    have hdiv : (Nat.choose n k : ℝ) / ((q : ℝ) * (n : ℝ) ^ k) ≤
        (((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x : ℕ => colTn n x = y)).card : ℝ) / (n : ℝ) ^ k +
        (Nat.choose n (k - 1) : ℝ) / (n : ℝ) ^ k := by
      rw [div_le_iff₀ (mul_pos hqpos hnk_pos)]
      have hrew : ((((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x : ℕ => colTn n x = y)).card : ℝ) / (n : ℝ) ^ k +
          (Nat.choose n (k - 1) : ℝ) / (n : ℝ) ^ k) * ((q : ℝ) * (n : ℝ) ^ k) =
          (q : ℝ) * (((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x : ℕ => colTn n x = y)).card : ℝ) +
          (q : ℝ) * (Nat.choose n (k - 1) : ℝ) := by
        field_simp [ne_of_gt hnk_pos]
      linarith
    have hrew2 : (Nat.choose n k : ℝ) / (n : ℝ) ^ k / (q : ℝ) = (Nat.choose n k : ℝ) / ((q : ℝ) * (n : ℝ) ^ k) := by
      field_simp
    change _ ≤ (((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x : ℕ => colTn n x = y)).card : ℝ) / (n : ℝ) ^ k
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < n)) k
    have hbd := (return_error_core n k y hk hy1 hy2 hy3).1
    have hbdR : (q : ℝ) * (((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter
        (fun x : ℕ => colTn n x = y)).card : ℝ) ≤
        (Nat.choose n k : ℝ) + (q : ℝ) * (Nat.choose n (k - 1) : ℝ) := by
      exact_mod_cast hbd
    have hdiv : (((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x : ℕ => colTn n x = y)).card : ℝ) / (n : ℝ) ^ k ≤
        (Nat.choose n k : ℝ) / ((q : ℝ) * (n : ℝ) ^ k) + (Nat.choose n (k - 1) : ℝ) / (n : ℝ) ^ k := by
      rw [← mul_le_mul_iff_of_pos_left (mul_pos hqpos hnk_pos)]
      have hl : (q : ℝ) * (n : ℝ) ^ k *
          ((((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x : ℕ => colTn n x = y)).card : ℝ) / (n : ℝ) ^ k) =
          (q : ℝ) * (((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x : ℕ => colTn n x = y)).card : ℝ) := by
        field_simp [ne_of_gt hnk_pos]
      have hr : (q : ℝ) * (n : ℝ) ^ k *
          ((Nat.choose n k : ℝ) / ((q : ℝ) * (n : ℝ) ^ k) + (Nat.choose n (k - 1) : ℝ) / (n : ℝ) ^ k) =
          (Nat.choose n k : ℝ) + (q : ℝ) * (Nat.choose n (k - 1) : ℝ) := by
        field_simp [ne_of_gt hnk_pos, ne_of_gt hqpos]
      linarith
    have hrew2 : (Nat.choose n k : ℝ) / (n : ℝ) ^ k / (q : ℝ) = (Nat.choose n k : ℝ) / ((q : ℝ) * (n : ℝ) ^ k) := by
      field_simp
    change (((Finset.Ico (2 ^ n) (2 ^ (n + 1))).filter (fun x : ℕ => colTn n x = y)).card : ℝ) / (n : ℝ) ^ k ≤ _
    linarith

private def rpT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def rpTn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => rpT y) k

private lemma rpTn_add (a : ℕ) : ∀ b x : ℕ, rpTn (a + b) x = rpTn b (rpTn a x)
  | 0, _ => rfl
  | b + 1, x => by
    change rpT (rpTn (a + b) x) = rpT (rpTn b (rpTn a x))
    rw [rpTn_add a b x]

private lemma rpTn_mul {k x : ℕ} (hk : rpTn k x = x) : ∀ m : ℕ, rpTn (m * k) x = x
  | 0 => by simp [rpTn]
  | m + 1 => by rw [Nat.succ_mul, rpTn_add, rpTn_mul hk m, hk]

private lemma per_inj {t x y k l : ℕ} (hk0 : 0 < k) (hkx : rpTn k x = x)
    (hl0 : 0 < l) (hly : rpTn l y = y) (hxy : rpTn t x = rpTn t y) : x = y := by
  let L := (t + 1) * k * l
  have hkl : 1 ≤ k * l := Nat.mul_pos hk0 hl0
  have htL : t ≤ L := by
    have : t + 1 ≤ (t + 1) * (k * l) := Nat.le_mul_of_pos_right (t + 1) hkl
    have hL : L = (t + 1) * (k * l) := by ring
    omega
  have hxL : rpTn L x = x := by
    rw [show L = ((t + 1) * l) * k by ring]; exact rpTn_mul hkx _
  have hyL : rpTn L y = y := by
    rw [show L = ((t + 1) * k) * l by ring]; exact rpTn_mul hly _
  have hsum : t + (L - t) = L := Nat.add_sub_of_le htL
  calc
    x = rpTn L x := hxL.symm
    _ = rpTn (t + (L - t)) x := by rw [hsum]
    _ = rpTn (L - t) (rpTn t x) := rpTn_add t (L - t) x
    _ = rpTn (L - t) (rpTn t y) := congrArg (rpTn (L - t)) hxy
    _ = rpTn (t + (L - t)) y := (rpTn_add t (L - t) y).symm
    _ = rpTn L y := by rw [hsum]
    _ = y := hyL

private lemma rpT_mod3_pres {w : ℕ} (hw : w % 3 ≠ 0) : rpT w % 3 ≠ 0 := by
  unfold rpT; split <;> omega

private lemma rpTn_mod3_pres {w : ℕ} (hw : w % 3 ≠ 0) : ∀ t : ℕ, rpTn t w % 3 ≠ 0
  | 0 => hw
  | t + 1 => rpT_mod3_pres (rpTn_mod3_pres hw t)

private lemma rpT_pos {w : ℕ} (hw : 0 < w) : 0 < rpT w := by
  unfold rpT; split <;> omega

private lemma rpTn_pos {w : ℕ} (hw : 0 < w) : ∀ t : ℕ, 0 < rpTn t w
  | 0 => hw
  | t + 1 => rpT_pos (rpTn_pos hw t)

private theorem return_peak_local : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); ∀ M p : ℕ, 2 < M → 0 < p → Tn p M = M → (∀ i : ℕ, i < p → Tn i M ≤ M) → let d := Nat.log 3 (4 * M); ∃ y : ℕ, 3 ^ d < y ∧ y < 2 * 3 ^ d ∧ y % 3 ≠ 0 ∧ ∀ r : ℕ, p ≤ r → Y r y = true)) := by
  dsimp only
  intro M p hM2 hp0 hret hmax
  change rpTn p M = M at hret
  have hmax' : ∀ i < p, rpTn i M ≤ M := hmax
  -- Predecessor u = rpTn (p - 1) M of M on the cycle
  let u := rpTn (p - 1) M
  have hTu : rpT u = M := by
    have h1 : (p - 1) + 1 = p := by omega
    change rpTn ((p - 1) + 1) M = M
    rw [h1, hret]
  have hu_le : u ≤ M := hmax' (p - 1) (by omega)
  have hu_odd : u % 2 = 1 := by
    by_contra hne
    have hev : u % 2 = 0 := by omega
    unfold rpT at hTu; rw [if_pos hev] at hTu; omega
  have h2M_eq : 2 * M = 3 * u + 1 := by
    unfold rpT at hTu; rw [if_neg (by omega)] at hTu; omega
  have hM_mod3 : M % 3 ≠ 0 := by omega
  have hu_mod3 : u % 3 ≠ 0 := rpTn_mod3_pres hM_mod3 (p - 1)
  have hu_pos : 0 < u := by omega
  have hu_ret : rpTn p u = u := by
    dsimp [u]
    rw [← rpTn_add, Nat.add_comm, rpTn_add, hret]
  -- Predecessor of u on the cycle (for showing 2*u is not periodic)
  let v := rpTn (p - 1) u
  have hTv : rpT v = u := by
    have h1 : (p - 1) + 1 = p := by omega
    change rpTn ((p - 1) + 1) u = u
    rw [h1, hu_ret]
  have hv_le : v ≤ M := by
    have hveq : v = rpTn ((p - 1 + (p - 1)) % p) M := by
      dsimp [v, u]
      rw [← rpTn_add]
      have hdiv : p - 1 + (p - 1) = p * ((p - 1 + (p - 1)) / p) + (p - 1 + (p - 1)) % p :=
        (Nat.div_add_mod _ _).symm
      conv_lhs => rw [hdiv, mul_comm p]
      rw [rpTn_add, rpTn_mul hret]
    rw [hveq]
    exact hmax' _ (Nat.mod_lt _ hp0)
  have hv_ret : rpTn p v = v := by
    dsimp [v]; rw [← rpTn_add, Nat.add_comm, rpTn_add, hu_ret]
  -- Choose z = M if 4*M < 2*3^d else u
  let d := Nat.log 3 (4 * M)
  have hd_ge2 : 2 ≤ d := by
    apply (Nat.le_log_iff_pow_le (by decide : 1 < 3) (by omega)).mpr
    have : 3 ^ 2 = 9 := by decide
    omega
  have h3d_ge9 : 9 ≤ 3 ^ d := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) hd_ge2
  have h3d_le : 3 ^ d ≤ 4 * M := Nat.pow_log_le_self 3 (by omega)
  have h4M_lt : 4 * M < 3 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) (4 * M)
  have h3d1 : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ]; ring
  let z := if 4 * M < 2 * 3 ^ d then M else u
  let pz := if 4 * M < 2 * 3 ^ d then u else v
  have hz_pos : 0 < z := by dsimp [z]; split <;> omega
  have hz_ret : rpTn p z = z := by dsimp [z]; split; exact hret; exact hu_ret
  have hz_mod3 : z % 3 ≠ 0 := by dsimp [z]; split; exact hM_mod3; exact hu_mod3
  have hTpz : rpT pz = z := by dsimp [z, pz]; split; exact hTu; exact hTv
  have hpz_le : pz ≤ M := by dsimp [pz]; split; exact hu_le; exact hv_le
  have hpz_ret : rpTn p pz = pz := by dsimp [pz]; split; exact hu_ret; exact hv_ret
  have h2z_gt : M < 2 * z := by dsimp [z]; split <;> omega
  have h4z_lo : 3 ^ d < 4 * z := by
    have h3dvd : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
    dsimp [z]
    split
    · have hne : 4 * M ≠ 3 ^ d := by
        intro heq
        have : (4 * M) % 3 = 0 := by rw [heq]; exact Nat.mod_eq_zero_of_dvd h3dvd
        omega
      omega
    · omega
  have h4z_hi : 4 * z < 2 * 3 ^ d := by
    dsimp [z]
    split
    · assumption
    · omega
  refine ⟨4 * z, h4z_lo, h4z_hi, by omega, ?_⟩
  intro r hrp
  have hT4z : rpT (4 * z) = 2 * z := by unfold rpT; rw [if_pos (by omega)]; omega
  have hT24z : rpTn 2 (4 * z) = z := by
    change rpT (rpT (4 * z)) = z
    rw [hT4z]; unfold rpT; rw [if_pos (by omega)]; omega
  have hP2 : decide (0 < rpTn 2 (4 * z) ∧
      0 < ((Finset.Icc 1 r).filter (fun a : ℕ => rpTn a (rpTn 2 (4 * z)) = rpTn 2 (4 * z))).card) = true := by
    rw [hT24z]
    apply decide_eq_true
    refine ⟨hz_pos, Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hrp⟩, hz_ret⟩⟩⟩
  have hP1 : decide (0 < rpT (4 * z) ∧
      0 < ((Finset.Icc 1 r).filter (fun a : ℕ => rpTn a (rpT (4 * z)) = rpT (4 * z))).card) = false := by
    rw [hT4z]
    apply decide_eq_false
    intro ⟨_, hcard⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard
    have ha' := Finset.mem_filter.mp ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha'.1).1
    have hT2z : rpTn 1 (2 * z) = rpTn 1 pz := by
      change rpT (2 * z) = rpT pz
      rw [hTpz]; unfold rpT; rw [if_pos (by omega)]; omega
    have heq := per_inj (by omega : 0 < a) ha'.2 hp0 hpz_ret hT2z
    omega
  change (decide (0 < rpTn 2 (4 * z) ∧
      0 < ((Finset.Icc 1 r).filter (fun a : ℕ => rpTn a (rpTn 2 (4 * z)) = rpTn 2 (4 * z))).card) &&
    !decide (0 < rpT (4 * z) ∧
      0 < ((Finset.Icc 1 r).filter (fun a : ℕ => rpTn a (rpT (4 * z)) = rpT (4 * z))).card)) = true
  rw [hP2, hP1]
  rfl


private lemma tendsto_poly_div_higher (C d e : ℕ) (hde : d < e) :
    Filter.Tendsto (fun j : ℕ => ((C : ℝ) * ((j : ℝ) + 1) ^ d) / (j : ℝ) ^ e) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun j : ℕ => (C : ℝ) * (1 + (1 : ℝ) / (j : ℝ)) ^ d * ((1 : ℝ) / (j : ℝ)) ^ (e - d))
      Filter.atTop (nhds ((C : ℝ) * (1 + 0) ^ d * 0 ^ (e - d))) := by
    have hinv : Filter.Tendsto (fun j : ℕ => (1 : ℝ) / (j : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    exact ((tendsto_const_nhds.mul ((tendsto_const_nhds.add hinv).pow d)).mul (hinv.pow (e - d)))
  have hzero : (C : ℝ) * (1 + 0) ^ d * (0 : ℝ) ^ (e - d) = 0 := by
    rw [zero_pow (by omega : e - d ≠ 0), mul_zero]
  rw [hzero] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hjne : (j : ℝ) ≠ 0 := ne_of_gt hjpos
  have heq : (j : ℝ) ^ e = (j : ℝ) ^ d * (j : ℝ) ^ (e - d) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hde)]
  rw [heq]
  have hpow1 : (1 + (1 : ℝ) / (j : ℝ)) ^ d = ((j : ℝ) + 1) ^ d / (j : ℝ) ^ d := by
    rw [← div_pow]
    congr 1
    field_simp [hjne]
  have hpow2 : ((1 : ℝ) / (j : ℝ)) ^ (e - d) = 1 / (j : ℝ) ^ (e - d) := by
    rw [div_pow, one_pow]
  rw [hpow1, hpow2]
  field_simp [hjne]

private theorem return_infinite_core
    (hunbd : ¬ ∃ M : ℕ, ∀ x k : ℕ, x ≥ 1 → k > 0 → colTn k x = x → x ≤ M) :
    ∀ C d : ℕ, ∃ L : ℕ, ∀ j : ℕ, L ≤ j →
      C * (j + 1) ^ d <
      ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun x =>
        (decide (0 < colTn 2 (colTn j x) ∧ 0 < ((Finset.Icc 1 j).filter (fun a : ℕ => colTn a (colTn 2 (colTn j x)) = colTn 2 (colTn j x))).card) &&
        !(decide (0 < colT (colTn j x) ∧ 0 < ((Finset.Icc 1 j).filter (fun a : ℕ => colTn a (colT (colTn j x)) = colT (colTn j x))).card))) = true)).card := by
  intro C d
  have hex : ∃ x p : ℕ, x ≥ 1 ∧ p > 0 ∧ colTn p x = x ∧ 3 ^ (d + 1) < x := by
    by_contra hall
    push_neg at hall
    exact hunbd ⟨3 ^ (d + 1), fun x p hx hp hret => hall x p hx hp hret⟩
  obtain ⟨x0, p, hx0, hp0, hret0, hx0gt⟩ := hex
  have hne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr hp0⟩
  obtain ⟨i0, hi0, hmax_i0⟩ := (Finset.range p).exists_max_image (fun i => colTn i x0) hne
  let M := colTn i0 x0
  have hM_ge_x0 : x0 ≤ M := hmax_i0 0 (Finset.mem_range.mpr hp0)
  have hM2 : 2 < M := by
    have h3ge : 3 ≤ 3 ^ (d + 1) := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hM_ret : colTn p M = M := by
    have hadd : ∀ a b z : ℕ, colTn (a + b) z = colTn b (colTn a z) := by
      intro a b z
      induction b with
      | zero => rfl
      | succ m ih => change colT (colTn (a + m) z) = colT (colTn m (colTn a z)); rw [ih]
    dsimp [M]
    rw [← hadd, Nat.add_comm i0 p, hadd, hret0]
  have hM_max : ∀ i : ℕ, i < p → colTn i M ≤ M := by
    intro i hi
    have hadd : ∀ a b z : ℕ, colTn (a + b) z = colTn b (colTn a z) := by
      intro a b z
      induction b with
      | zero => rfl
      | succ m ih => change colT (colTn (a + m) z) = colT (colTn m (colTn a z)); rw [ih]
    have hmul : ∀ m z : ℕ, colTn p z = z → colTn (m * p) z = z := by
      intro m z hz
      induction m with
      | zero => simp [colTn]
      | succ r ih => rw [Nat.succ_mul, hadd, ih, hz]
    dsimp [M]
    rw [← hadd]
    have hdiv : i0 + i = (i0 + i) / p * p + (i0 + i) % p := by
      rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
    rw [hdiv, hadd, hmul _ x0 hret0]
    exact hmax_i0 _ (Finset.mem_range.mpr (Nat.mod_lt _ hp0))
  let e := Nat.log 3 (4 * M)
  have he_gt_d : d < e := by
    have hle : d + 1 ≤ e := (Nat.le_log_iff_pow_le (by decide : 1 < 3) (by omega)).mpr (by omega)
    omega
  have he_pos : 0 < e := by omega
  obtain ⟨y, hy1, hy2, hy3, hyY⟩ := return_peak_local M p hM2 hp0 hM_ret hM_max
  have hfix := return_fixed_local e y he_pos hy1 hy2 hy3
  have hlim_pos : (0 : ℝ) < (1 : ℝ) / (((2 * 3 ^ (e - 1) : ℕ) : ℝ) * (Nat.factorial e : ℝ)) := by
    have h1 : (0 : ℝ) < ((2 * 3 ^ (e - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have h2 : (0 : ℝ) < (Nat.factorial e : ℝ) := by exact_mod_cast Nat.factorial_pos e
    positivity
  have hpoly := tendsto_poly_div_higher C d e he_gt_d
  have hdiff : Filter.Tendsto
      (fun j : ℕ => (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun x : ℕ => colTn j x = y)).card : ℝ) / (j : ℝ) ^ e -
        ((C : ℝ) * ((j : ℝ) + 1) ^ d) / (j : ℝ) ^ e)
      Filter.atTop (nhds ((1 : ℝ) / (((2 * 3 ^ (e - 1) : ℕ) : ℝ) * (Nat.factorial e : ℝ)))) := by
    have hsub := hfix.sub hpoly
    rw [sub_zero] at hsub
    exact hsub
  have hev : ∀ᶠ j : ℕ in Filter.atTop,
      (0 : ℝ) < (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun x : ℕ => colTn j x = y)).card : ℝ) / (j : ℝ) ^ e -
        ((C : ℝ) * ((j : ℝ) + 1) ^ d) / (j : ℝ) ^ e :=
    hdiff.eventually (Ioi_mem_nhds hlim_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L0, hL0⟩ := hev
  refine ⟨max (max L0 p) 1, ?_⟩
  intro j hj
  have hjL0 : L0 ≤ j := le_trans (le_trans (le_max_left L0 p) (le_max_left _ 1)) hj
  have hjp : p ≤ j := le_trans (le_trans (le_max_right L0 p) (le_max_left _ 1)) hj
  have hj1 : 1 ≤ j := le_trans (le_max_right _ 1) hj
  have hjpos : (0 : ℝ) < (j : ℝ) ^ e := pow_pos (by exact_mod_cast (by omega : 0 < j)) e
  have hltR := hL0 j hjL0
  have hN_gt : ((C : ℝ) * ((j : ℝ) + 1) ^ d) <
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun x : ℕ => colTn j x = y)).card : ℝ) := by
    have hdivlt : ((C : ℝ) * ((j : ℝ) + 1) ^ d) / (j : ℝ) ^ e <
        (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun x : ℕ => colTn j x = y)).card : ℝ) / (j : ℝ) ^ e := by
      linarith
    exact (div_lt_div_iff_of_pos_right hjpos).mp hdivlt
  have hN_gt_nat : C * (j + 1) ^ d <
      ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun x : ℕ => colTn j x = y)).card := by
    have hcast : ((C * (j + 1) ^ d : ℕ) : ℝ) <
        (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun x : ℕ => colTn j x = y)).card : ℝ) := by
      push_cast; exact hN_gt
    exact_mod_cast hcast
  have hsub : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun x : ℕ => colTn j x = y) ⊆
      (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun x =>
        (decide (0 < colTn 2 (colTn j x) ∧ 0 < ((Finset.Icc 1 j).filter (fun a : ℕ => colTn a (colTn 2 (colTn j x)) = colTn 2 (colTn j x))).card) &&
        !(decide (0 < colT (colTn j x) ∧ 0 < ((Finset.Icc 1 j).filter (fun a : ℕ => colTn a (colT (colTn j x)) = colT (colTn j x))).card))) = true) := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxI, hxT⟩
    refine Finset.mem_filter.mpr ⟨hxI, ?_⟩
    rw [hxT]
    exact hyY j hjp
  exact lt_of_lt_of_le hN_gt_nat (Finset.card_le_card hsub)


private lemma le_two_mul_colT (y : ℕ) : y ≤ 2 * colT y := by
  unfold colT
  by_cases h : y % 2 = 0 <;> simp [h] <;> omega

private lemma choose_le_pow_succ (j k d : ℕ) (hk : k ≤ d) : Nat.choose j k ≤ (j + 1) ^ d := by
  have h1 : Nat.choose j k ≤ j ^ k := by
    have hdesc : j.descFactorial k ≤ j ^ k := Nat.descFactorial_le_pow j k
    have hfac : Nat.factorial k * Nat.choose j k = j.descFactorial k :=
      (Nat.descFactorial_eq_factorial_mul_choose j k).symm
    have hfpos : 1 ≤ Nat.factorial k := Nat.factorial_pos k
    have hle : 1 * Nat.choose j k ≤ Nat.factorial k * Nat.choose j k := Nat.mul_le_mul_right _ hfpos
    omega
  calc Nat.choose j k ≤ j ^ k := h1
    _ ≤ (j + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    _ ≤ (j + 1) ^ d := Nat.pow_le_pow_right (by omega) hk

theorem Conjectures.Collatz.ReturnPolynomial : (by
  classical
  exact ((let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ∃ M : ℕ, ∀ x k : ℕ, x ≥ 1 → k > 0 → Tn k x = x → x ≤ M) ↔ (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let P : ℕ → ℕ → Bool := fun r y : ℕ => decide (0 < y ∧ 0 < ((Finset.Icc 1 r).filter (fun a : ℕ => (Tn a y : ℕ) = y)).card); let Y : ℕ → ℕ → Bool := fun r y : ℕ => P r (Tn 2 y) && !(P r (T y)); let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let A : ℕ → ℕ → ℕ := fun n r : ℕ => ((I n).filter (fun x => Y r (Tn n x) = true)).card; ∃ C d : ℕ, ∀ j : ℕ, A j j ≤ C * (j + 1) ^ d))) := by
  classical
  dsimp only
  constructor
  · rintro ⟨M, hM⟩
    have hM1 : 1 ≤ M := hM 1 2 (by decide) (by decide) (by decide)
    let d := Nat.log 3 (4 * M)
    refine ⟨d + 1, d, ?_⟩
    intro j
    let S := (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun x =>
      (decide (0 < colTn 2 (colTn j x) ∧ 0 < ((Finset.Icc 1 j).filter (fun a : ℕ => colTn a (colTn 2 (colTn j x)) = colTn 2 (colTn j x))).card) &&
      !(decide (0 < colT (colTn j x) ∧ 0 < ((Finset.Icc 1 j).filter (fun a : ℕ => colTn a (colT (colTn j x)) = colT (colTn j x))).card))) = true)
    have hsub : S ⊆ (Finset.range (d + 1)).biUnion
        (fun k => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun x => (colW j x).card = k)) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxI, hxY⟩
      have hx' := Finset.mem_Ico.mp hxI
      have hP2 : 0 < colTn 2 (colTn j x) ∧ 0 < ((Finset.Icc 1 j).filter (fun a : ℕ => colTn a (colTn 2 (colTn j x)) = colTn 2 (colTn j x))).card := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hxY
        exact hxY.1
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hP2.2
      rcases Finset.mem_filter.mp ha with ⟨haIcc, hret⟩
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haIcc).1
      have hT2_le : colTn 2 (colTn j x) ≤ M := hM (colTn 2 (colTn j x)) a hP2.1 (by omega) hret
      have hTj_le : colTn j x ≤ 4 * M := by
        have h1 := le_two_mul_colT (colTn j x)
        have h2 := le_two_mul_colT (colT (colTn j x))
        change colT (colT (colTn j x)) ≤ M at hT2_le
        omega
      have hkle : (colW j x).card ≤ d := by
        by_cases h0 : (colW j x).card = 0
        · omega
        · have hband := colTn_band_bounds j x hx'.1 hx'.2 (Nat.pos_of_ne_zero h0)
          exact (Nat.le_log_iff_pow_le (by decide : 1 < 3) (by omega)).mpr (by omega)
      exact Finset.mem_biUnion.mpr ⟨(colW j x).card, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨hxI, rfl⟩⟩
    have hlayer : ∀ k : ℕ, ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun x => (colW j x).card = k)).card = Nat.choose j k := by
      intro k
      let Lk := (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun x => (colW j x).card = k)
      have hinj : Set.InjOn (colW j) (Lk : Set ℕ) := (return_word_inj j).mono (Finset.filter_subset _ _)
      have himg : Lk.image (colW j) = (Finset.range j).powersetCard k := by
        ext s
        simp only [Lk, Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨x, ⟨_, hkc⟩, rfl⟩; exact ⟨Finset.filter_subset _ _, hkc⟩
        · rintro ⟨hsub', hkc⟩
          have hmem : s ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).image (colW j) := by
            rw [return_word_image j]; exact Finset.mem_powerset.mpr hsub'
          rcases Finset.mem_image.mp hmem with ⟨x, hxI, hxW⟩
          exact ⟨x, ⟨hxI, by rw [hxW]; exact hkc⟩, hxW⟩
      calc Lk.card = (Lk.image (colW j)).card := (Finset.card_image_of_injOn hinj).symm
        _ = ((Finset.range j).powersetCard k).card := by rw [himg]
        _ = Nat.choose j k := by rw [Finset.card_powersetCard, Finset.card_range]
    calc S.card
        ≤ ((Finset.range (d + 1)).biUnion
            (fun k => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun x => (colW j x).card = k))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.range (d + 1),
            ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun x => (colW j x).card = k)).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range (d + 1), Nat.choose j k := by
          apply Finset.sum_congr rfl; intro k _; exact hlayer k
      _ ≤ ∑ _k ∈ Finset.range (d + 1), (j + 1) ^ d := by
          apply Finset.sum_le_sum; intro k hk
          exact choose_le_pow_succ j k d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = (d + 1) * (j + 1) ^ d := by simp
  · rintro ⟨C, d, hbd⟩
    by_contra hunbd
    obtain ⟨L, hL⟩ := return_infinite_core hunbd C d
    have hlt := hL L le_rfl
    have hle := hbd L
    exact absurd hlt (not_lt_of_ge hle)
