import Mathlib

namespace CensusLiftAux

private def TT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
private def Tn (k x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) x (fun _ y => TT y) k
private def II (n : ℕ) : Finset ℕ := Finset.Ico (2 ^ n) (2 ^ (n + 1))
private def WW (n x : ℕ) : Finset ℕ := (Finset.range n).filter (fun i => Tn i x % 2 = 1)
private def KK (n x : ℕ) : ℕ := (WW n x).card
private def PH (s : Finset ℕ) : ℕ :=
  s.sum (fun i => 3 ^ (s.filter (fun t => i < t)).card * 2 ^ i)
private def CC (h b m y : ℕ) : ℕ :=
  ((II (h + m)).filter (fun x => x % (2 ^ h) = b ∧ Tn (h + m) x = y)).card

private lemma Tn_succ_shift : ∀ j x : ℕ, Tn (j + 1) x = Tn j (TT x)
  | 0, _ => rfl
  | j + 1, x => by
    change TT (Tn (j + 1) x) = TT (Tn j (TT x))
    rw [Tn_succ_shift j x]

private lemma parity_step (k u v : ℕ) (hpar : u % 2 = v % 2)
    (hmod : Nat.ModEq (2 ^ k) (TT u) (TT v)) : Nat.ModEq (2 ^ (k + 1)) u v := by
  have h2 : Nat.ModEq (2 ^ (k + 1)) (2 * TT u) (2 * TT v) := by
    have hm := hmod.mul_left' 2
    rw [show 2 * 2 ^ k = 2 ^ (k + 1) by ring] at hm
    exact hm
  unfold TT at h2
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

private lemma mod_of_code_eq : ∀ k u v : ℕ, WW k u = WW k v → Nat.ModEq (2 ^ k) u v
  | 0, u, v, _ => Nat.modEq_one
  | k + 1, u, v, hW => by
    have hpar : u % 2 = v % 2 := by
      have h0 : (0 ∈ WW (k + 1) u) ↔ (0 ∈ WW (k + 1) v) := by rw [hW]
      have hu0 : (0 ∈ WW (k + 1) u) ↔ u % 2 = 1 := by
        unfold WW; rw [Finset.mem_filter, Finset.mem_range]; simp [Tn]
      have hv0 : (0 ∈ WW (k + 1) v) ↔ v % 2 = 1 := by
        unfold WW; rw [Finset.mem_filter, Finset.mem_range]; simp [Tn]
      rw [hu0, hv0] at h0
      omega
    have hWt : WW k (TT u) = WW k (TT v) := by
      ext j
      simp only [WW, Finset.mem_filter, Finset.mem_range]
      constructor <;> rintro ⟨hj, hp⟩
      · refine ⟨hj, ?_⟩
        have hmem : j + 1 ∈ WW (k + 1) u := by
          simp only [WW, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by rw [Tn_succ_shift]; exact hp⟩
        rw [hW] at hmem
        have hp' := (Finset.mem_filter.mp hmem).2
        rw [Tn_succ_shift] at hp'
        exact hp'
      · refine ⟨hj, ?_⟩
        have hmem : j + 1 ∈ WW (k + 1) v := by
          simp only [WW, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by rw [Tn_succ_shift]; exact hp⟩
        rw [← hW] at hmem
        have hp' := (Finset.mem_filter.mp hmem).2
        rw [Tn_succ_shift] at hp'
        exact hp'
    exact parity_step k u v hpar (mod_of_code_eq k (TT u) (TT v) hWt)

private lemma return_word_inj (n : ℕ) :
    Set.InjOn (WW n) (Finset.Ico (2 ^ n) (2 ^ (n + 1)) : Set ℕ) := by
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
    (Finset.Ico (2 ^ n) (2 ^ (n + 1))).image (WW n) = (Finset.range n).powerset := by
  have hsub : (Finset.Ico (2 ^ n) (2 ^ (n + 1))).image (WW n) ⊆ (Finset.range n).powerset := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨x, _, rfl⟩
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hcard1 : ((Finset.Ico (2 ^ n) (2 ^ (n + 1))).image (WW n)).card = 2 ^ n := by
    rw [Finset.card_image_of_injOn (return_word_inj n), Nat.card_Ico, pow_succ]
    omega
  have hcard2 : (Finset.range n).powerset.card = 2 ^ n := by
    rw [Finset.card_powerset, Finset.card_range]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard1, hcard2])

private lemma Tn_affine : ∀ n x : ℕ,
    2 ^ n * Tn n x = 3 ^ (WW n x).card * x + PH (WW n x) := by
  intro n
  induction n with
  | zero =>
    intro x
    have h0 : WW 0 x = ∅ := by simp [WW]
    simp [h0, Tn, PH]
  | succ m ih =>
    intro x
    have ihm := ih x
    have hnot : m ∉ WW m x := by simp [WW]
    have hWsucc : WW (m + 1) x = if Tn m x % 2 = 1 then insert m (WW m x) else WW m x := by
      unfold WW; rw [Finset.range_add_one, Finset.filter_insert]
    change 2 ^ (m + 1) * TT (Tn m x) = _
    unfold TT
    by_cases hev : Tn m x % 2 = 0
    · have hnotodd : ¬ (Tn m x % 2 = 1) := by omega
      rw [if_pos hev, hWsucc, if_neg hnotodd]
      have h2 : 2 ^ (m + 1) * (Tn m x / 2) = 2 ^ m * Tn m x := by
        have hdiv : 2 * (Tn m x / 2) = Tn m x := by omega
        calc 2 ^ (m + 1) * (Tn m x / 2) = 2 ^ m * (2 * (Tn m x / 2)) := by rw [pow_succ]; ring
          _ = 2 ^ m * Tn m x := by rw [hdiv]
      rw [h2, ihm]
    · have hodd : Tn m x % 2 = 1 := by omega
      rw [if_neg hev, hWsucc, if_pos hodd]
      have h2 : 2 ^ (m + 1) * ((3 * Tn m x + 1) / 2) = 3 * (2 ^ m * Tn m x) + 2 ^ m := by
        have hdiv : 2 * ((3 * Tn m x + 1) / 2) = 3 * Tn m x + 1 := by omega
        calc 2 ^ (m + 1) * ((3 * Tn m x + 1) / 2)
            = 2 ^ m * (2 * ((3 * Tn m x + 1) / 2)) := by rw [pow_succ]; ring
          _ = 2 ^ m * (3 * Tn m x + 1) := by rw [hdiv]
          _ = 3 * (2 ^ m * Tn m x) + 2 ^ m := by ring
      rw [h2, ihm, Finset.card_insert_of_notMem hnot]
      unfold PH
      rw [Finset.sum_insert hnot]
      have hm_empty : ((insert m (WW m x)).filter (fun t => m < t)) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
        intro ht
        rcases ht with rfl | htm
        · omega
        · have : t < m := Finset.mem_range.mp (Finset.mem_filter.mp htm).1
          omega
      have hsum_shift :
          (WW m x).sum (fun i => 3 ^ ((insert m (WW m x)).filter (fun t => i < t)).card * 2 ^ i) =
          3 * (WW m x).sum (fun i => 3 ^ ((WW m x).filter (fun t => i < t)).card * 2 ^ i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have him : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hfilt : (insert m (WW m x)).filter (fun t => i < t) =
            insert m ((WW m x).filter (fun t => i < t)) := by
          rw [Finset.filter_insert, if_pos him]
        have hnotf : m ∉ (WW m x).filter (fun t => i < t) := fun hm =>
          hnot (Finset.mem_filter.mp hm).1
        rw [hfilt, Finset.card_insert_of_notMem hnotf, pow_succ]
        ring
      rw [hm_empty, Finset.card_empty, pow_zero, one_mul, hsum_shift, pow_succ]
      ring

private lemma Tn_lt_two_pow3 (n x : ℕ) (hx : x < 2 ^ (n + 1)) :
    ∀ i : ℕ, i ≤ n → Tn i x < 2 * 3 ^ (WW i x).card * 2 ^ (n - i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : WW 0 x = ∅ := by simp [WW]
    simp only [Tn, h0, Finset.card_empty, pow_zero, mul_one, Nat.sub_zero]
    rw [pow_succ'] at hx
    exact hx
  | succ m ih =>
    intro hm
    have ihm := ih (by omega)
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    rw [hsub, pow_succ'] at ihm
    have hnot : m ∉ WW m x := by simp [WW]
    have hWsucc : WW (m + 1) x = if Tn m x % 2 = 1 then insert m (WW m x) else WW m x := by
      unfold WW; rw [Finset.range_add_one, Finset.filter_insert]
    change TT (Tn m x) < 2 * 3 ^ (WW (m + 1) x).card * 2 ^ (n - (m + 1))
    unfold TT
    by_cases hev : Tn m x % 2 = 0
    · have hnotodd : ¬ (Tn m x % 2 = 1) := by omega
      rw [if_pos hev, hWsucc, if_neg hnotodd]
      have hre : 2 * 3 ^ (WW m x).card * (2 * 2 ^ (n - (m + 1))) =
          2 * (2 * 3 ^ (WW m x).card * 2 ^ (n - (m + 1))) := by ring
      rw [hre] at ihm
      omega
    · have hodd : Tn m x % 2 = 1 := by omega
      rw [if_neg hev, hWsucc, if_pos hodd, Finset.card_insert_of_notMem hnot]
      have hre : 2 * 3 ^ (WW m x).card * (2 * 2 ^ (n - (m + 1))) =
          2 * (2 * 3 ^ (WW m x).card * 2 ^ (n - (m + 1))) := by ring
      have hre2 : 2 * 3 ^ ((WW m x).card + 1) * 2 ^ (n - (m + 1)) =
          3 * (2 * 3 ^ (WW m x).card * 2 ^ (n - (m + 1))) := by rw [pow_succ]; ring
      rw [hre] at ihm
      rw [hre2]
      omega

private lemma Tn_band_bounds (n x : ℕ) (hx1 : 2 ^ n ≤ x) (hx2 : x < 2 ^ (n + 1))
    (hk : 0 < (WW n x).card) :
    3 ^ (WW n x).card < Tn n x ∧ Tn n x < 2 * 3 ^ (WW n x).card := by
  have haff := Tn_affine n x
  have hsum_pos : 0 < PH (WW n x) := by
    obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hk
    have hterm : 0 < 3 ^ ((WW n x).filter (fun t => i0 < t)).card * 2 ^ i0 :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have hle : 3 ^ ((WW n x).filter (fun t => i0 < t)).card * 2 ^ i0 ≤
        (WW n x).sum (fun i => 3 ^ ((WW n x).filter (fun t => i < t)).card * 2 ^ i) :=
      Finset.single_le_sum (f := fun i => 3 ^ ((WW n x).filter (fun t => i < t)).card * 2 ^ i)
        (fun _ _ => Nat.zero_le _) hi0
    exact lt_of_lt_of_le hterm hle
  have hlow : 3 ^ (WW n x).card < Tn n x := by
    have hmul : 2 ^ n * 3 ^ (WW n x).card < 2 ^ n * Tn n x := by
      rw [haff]
      have h1 : 3 ^ (WW n x).card * 2 ^ n ≤ 3 ^ (WW n x).card * x :=
        Nat.mul_le_mul_left _ hx1
      have h2 : 3 ^ (WW n x).card * x <
          3 ^ (WW n x).card * x + PH (WW n x) := Nat.lt_add_of_pos_right hsum_pos
      have h3 : 3 ^ (WW n x).card * 2 ^ n <
          3 ^ (WW n x).card * x + PH (WW n x) := lt_of_le_of_lt h1 h2
      simpa [mul_comm] using h3
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hup : Tn n x < 2 * 3 ^ (WW n x).card := by
    have h := Tn_lt_two_pow3 n x hx2 n le_rfl
    simpa [Nat.sub_self] using h
  exact ⟨hlow, hup⟩

private lemma Tn_eq_one_of_K_zero (n x : ℕ) (hx1 : 2 ^ n ≤ x) (hx2 : x < 2 ^ (n + 1))
    (hk : (WW n x).card = 0) : Tn n x = 1 := by
  have haff := Tn_affine n x
  have hWempty : WW n x = ∅ := Finset.card_eq_zero.mp hk
  rw [hWempty, Finset.card_empty, pow_zero, one_mul] at haff
  simp [PH] at haff
  have hlt : 2 ^ n * Tn n x < 2 ^ n * 2 := by
    rw [haff]
    rw [pow_succ] at hx2
    linarith
  have hylt : Tn n x < 2 := Nat.lt_of_mul_lt_mul_left hlt
  have hypos : 0 < Tn n x := by
    by_contra h
    have hzero : Tn n x = 0 := by omega
    rw [hzero, mul_zero] at haff
    omega
  omega

private lemma band_eq_of_modEq {k y1 y2 : ℕ}
    (h1a : 3 ^ k < y1) (h1b : y1 < 2 * 3 ^ k)
    (h2a : 3 ^ k < y2) (h2b : y2 < 2 * 3 ^ k)
    (hmod : Nat.ModEq (3 ^ k) y1 y2) : y1 = y2 := by
  have hpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have h1lt : y1 - 3 ^ k < 3 ^ k := by omega
  have h2lt : y2 - 3 ^ k < 3 ^ k := by omega
  have hr1 : y1 % 3 ^ k = y1 - 3 ^ k := by
    have := Nat.add_mul_div_left (y1 - 3 ^ k) 1 hpos
    have hrew : 3 ^ k + (y1 - 3 ^ k) = y1 := by omega
    rw [← hrew]
    have hdm := Nat.div_add_mod (3 ^ k + (y1 - 3 ^ k)) (3 ^ k)
    have hdiv : (3 ^ k + (y1 - 3 ^ k)) / 3 ^ k = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [hdiv, mul_one] at hdm
    omega
  have hr2 : y2 % 3 ^ k = y2 - 3 ^ k := by
    have := Nat.add_mul_div_left (y2 - 3 ^ k) 1 hpos
    have hrew : 3 ^ k + (y2 - 3 ^ k) = y2 := by omega
    rw [← hrew]
    have hdm := Nat.div_add_mod (3 ^ k + (y2 - 3 ^ k)) (3 ^ k)
    have hdiv : (3 ^ k + (y2 - 3 ^ k)) / 3 ^ k = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [hdiv, mul_one] at hdm
    omega
  change y1 % 3 ^ k = y2 % 3 ^ k at hmod
  omega

private lemma Tn_band_layer (n x : ℕ) (hx1 : 2 ^ n ≤ x) (hx2 : x < 2 ^ (n + 1))
    (hk : 0 < (WW n x).card) :
    3 ^ (WW n x).card < Tn n x ∧ Tn n x < 2 * 3 ^ (WW n x).card :=
  Tn_band_bounds n x hx1 hx2 hk

private lemma band_index_unique {k1 k2 y : ℕ}
    (h1a : 3 ^ k1 < y) (h1b : y < 2 * 3 ^ k1)
    (h2a : 3 ^ k2 < y) (h2b : y < 2 * 3 ^ k2) : k1 = k2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : k1 + 1 ≤ k2 := by omega
    have hp : 3 ^ (k1 + 1) ≤ 3 ^ k2 := Nat.pow_le_pow_right (by decide) hle
    have h3 : 3 ^ (k1 + 1) = 3 * 3 ^ k1 := by rw [pow_succ, mul_comm]
    omega
  · have hle : k2 + 1 ≤ k1 := by omega
    have hp : 3 ^ (k2 + 1) ≤ 3 ^ k1 := Nat.pow_le_pow_right (by decide) hle
    have h3 : 3 ^ (k2 + 1) = 3 * 3 ^ k2 := by rw [pow_succ, mul_comm]
    omega

private lemma lte_four (m : ℕ) :
    ∃ c : ℕ, c % 3 ≠ 0 ∧ 4 ^ (3 ^ m) = 1 + 3 ^ (m + 1) * c := by
  induction m with
  | zero =>
    exact ⟨1, by decide, by decide⟩
  | succ m ih =>
    rcases ih with ⟨c, hc, heq⟩
    refine ⟨c + 3 ^ (m + 1) * c ^ 2 + 3 ^ (2 * m + 1) * c ^ 3, ?_, ?_⟩
    · have h1 : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero m)
      have h2 : 3 ∣ 3 ^ (2 * m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero (2 * m))
      rcases h1 with ⟨r1, hr1⟩
      rcases h2 with ⟨r2, hr2⟩
      have hrewrite :
          c + 3 ^ (m + 1) * c ^ 2 + 3 ^ (2 * m + 1) * c ^ 3 =
            c + 3 * (r1 * c ^ 2 + r2 * c ^ 3) := by
        rw [hr1, hr2]; ring
      rw [hrewrite, Nat.add_mul_mod_self_left]
      exact hc
    · calc
        4 ^ (3 ^ (m + 1)) = (4 ^ (3 ^ m)) ^ 3 := by rw [pow_succ, pow_mul]
        _ = (1 + 3 ^ (m + 1) * c) ^ 3 := by rw [heq]
        _ = 1 + 3 * 3 ^ (m + 1) * c + 3 * (3 ^ (m + 1)) ^ 2 * c ^ 2 +
            (3 ^ (m + 1)) ^ 3 * c ^ 3 := by ring
        _ = 1 + 3 ^ (m + 2) * (c + 3 ^ (m + 1) * c ^ 2 + 3 ^ (2 * m + 1) * c ^ 3) := by
          have ha : 3 * 3 ^ (m + 1) = 3 ^ (m + 2) := by
            rw [pow_succ 3 (m + 1), mul_comm]
          have hb : 3 * (3 ^ (m + 1)) ^ 2 = 3 ^ (m + 2) * 3 ^ (m + 1) := by
            rw [← ha]; ring
          have hc' : (3 ^ (m + 1)) ^ 3 = 3 ^ (m + 2) * 3 ^ (2 * m + 1) := by
            rw [← pow_mul, ← pow_add]
            congr 1; omega
          rw [ha, hb, hc']; ring

private lemma two_pow_q_modEq (k : ℕ) (hk : 0 < k) :
    Nat.ModEq (3 ^ k) (2 ^ (2 * 3 ^ (k - 1))) 1 := by
  rcases lte_four (k - 1) with ⟨c, _, hc⟩
  have h1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [h1] at hc
  have h2 : 2 ^ (2 * 3 ^ (k - 1)) = 4 ^ (3 ^ (k - 1)) := by
    rw [pow_mul]; rfl
  rw [h2, hc]
  exact Nat.add_mul_mod_self_left 1 (3 ^ k) c

private lemma three_pow_odd (m : ℕ) : 3 ^ m % 2 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma two_pow_odd_mod_three (n : ℕ) (hn : n % 2 = 1) : 2 ^ n % 3 = 2 := by
  have h2 : ∀ r : ℕ, 2 ^ (2 * r) % 3 = 1 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      have : 2 ^ (2 * (r + 1)) = 2 ^ (2 * r) * 4 := by
        rw [mul_add, pow_add]; rfl
      rw [this, Nat.mul_mod, ih]
  have hsplit : n = 2 * (n / 2) + 1 := by omega
  rw [hsplit, pow_succ, Nat.mul_mod, h2 (n / 2)]

private lemma two_pow_half_not_modEq (k : ℕ) (hk : 0 < k) :
    ¬ Nat.ModEq (3 ^ k) (2 ^ (3 ^ (k - 1))) 1 := by
  intro h
  have hdvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (Nat.ne_of_gt hk)
  have h3 : Nat.ModEq 3 (2 ^ (3 ^ (k - 1))) 1 := h.of_dvd hdvd
  have hmod : 2 ^ (3 ^ (k - 1)) % 3 = 2 := two_pow_odd_mod_three _ (three_pow_odd _)
  change 2 ^ (3 ^ (k - 1)) % 3 = 1 % 3 at h3
  omega

private lemma two_pow_third_not_modEq (k : ℕ) (hk : 2 ≤ k) :
    ¬ Nat.ModEq (3 ^ k) (2 ^ (2 * 3 ^ (k - 2))) 1 := by
  intro h
  rcases lte_four (k - 2) with ⟨c, hc_mod, hc⟩
  have h1 : k - 2 + 1 = k - 1 := by omega
  rw [h1] at hc
  have h2 : 2 ^ (2 * 3 ^ (k - 2)) = 4 ^ (3 ^ (k - 2)) := by
    rw [pow_mul]; rfl
  rw [h2, hc] at h
  change (1 + 3 ^ (k - 1) * c) % 3 ^ k = 1 % 3 ^ k at h
  have hk_eq : 3 ^ k = 3 ^ (k - 1) * 3 := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
  have hpos : 0 < 3 ^ (k - 1) := Nat.pow_pos (by decide)
  have h1_lt : 1 < 3 ^ k := by
    rw [hk_eq]; omega
  rw [Nat.mod_eq_of_lt h1_lt] at h
  have hdvd : 3 ^ k ∣ 3 ^ (k - 1) * c := by
    have hdiv := Nat.div_add_mod (1 + 3 ^ (k - 1) * c) (3 ^ k)
    rw [h] at hdiv
    refine ⟨(1 + 3 ^ (k - 1) * c) / 3 ^ k, ?_⟩
    omega
  rw [hk_eq] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have h3c : c = 3 * q := Nat.eq_of_mul_eq_mul_left hpos (by rw [hq, mul_assoc])
  omega

private lemma two_pow_mod_modEq {m a b : ℕ}
    (ha : Nat.ModEq m (2 ^ a) 1) (hb : Nat.ModEq m (2 ^ b) 1) :
    Nat.ModEq m (2 ^ (a % b)) 1 := by
  have hbq : Nat.ModEq m (2 ^ (b * (a / b))) 1 := by
    rw [pow_mul]
    simpa using hb.pow (a / b)
  have h1 : Nat.ModEq m (1 * 2 ^ (a % b)) (2 ^ (b * (a / b)) * 2 ^ (a % b)) :=
    hbq.symm.mul_right (2 ^ (a % b))
  rw [one_mul, ← pow_add, Nat.div_add_mod] at h1
  exact h1.trans ha

private lemma two_pow_gcd_modEq {m : ℕ} :
    ∀ b a : ℕ, Nat.ModEq m (2 ^ a) 1 → Nat.ModEq m (2 ^ b) 1 →
      Nat.ModEq m (2 ^ Nat.gcd a b) 1 := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a ha hb
    by_cases hb0 : b = 0
    · subst hb0; simpa using ha
    · rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      exact ih (a % b) (Nat.mod_lt a (Nat.pos_of_ne_zero hb0)) b hb (two_pow_mod_modEq ha hb)

private lemma coprime_of_not_dvd_two {r : ℕ} (h : ¬ 2 ∣ r) : Nat.Coprime 2 r := by
  have h1 := Nat.gcd_dvd_left 2 r
  have h2 := Nat.gcd_dvd_right 2 r
  have hle : Nat.gcd 2 r ≤ 2 := Nat.le_of_dvd (by decide) h1
  have hpos : 0 < Nat.gcd 2 r := Nat.gcd_pos_of_pos_left r (by decide)
  have hne2 : Nat.gcd 2 r ≠ 2 := fun heq => h (heq ▸ h2)
  show Nat.gcd 2 r = 1
  omega

private lemma coprime_of_not_dvd_three {r : ℕ} (h : ¬ 3 ∣ r) : Nat.Coprime 3 r := by
  have h1 := Nat.gcd_dvd_left 3 r
  have h2 := Nat.gcd_dvd_right 3 r
  have hle : Nat.gcd 3 r ≤ 3 := Nat.le_of_dvd (by decide) h1
  have hpos : 0 < Nat.gcd 3 r := Nat.gcd_pos_of_pos_left r (by decide)
  have hne3 : Nat.gcd 3 r ≠ 3 := fun heq => h (heq ▸ h2)
  have hne2 : Nat.gcd 3 r ≠ 2 := by
    intro heq; rw [heq] at h1; exact absurd h1 (by decide)
  show Nat.gcd 3 r = 1
  omega

private lemma dvd_two_mul_three_pow {m g : ℕ}
    (hdvd : g ∣ 2 * 3 ^ m) (hlt : g < 2 * 3 ^ m) :
    g ∣ 3 ^ m ∨ (1 ≤ m ∧ g ∣ 2 * 3 ^ (m - 1)) := by
  rcases hdvd with ⟨r, hr⟩
  have hpos : 0 < 2 * 3 ^ m := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hr2 : 2 ≤ r := by
    by_contra hlt2
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl <;> omega
  by_cases h2 : 2 ∣ r
  · left
    rcases h2 with ⟨r', rfl⟩
    refine ⟨r', ?_⟩
    linarith
  · right
    have hr_dvd : r ∣ 2 * 3 ^ m := ⟨g, by rw [hr, mul_comm]⟩
    have hcop2 : Nat.Coprime r 2 := (coprime_of_not_dvd_two h2).symm
    have hr_dvd3m : r ∣ 3 ^ m := hcop2.dvd_of_dvd_mul_left hr_dvd
    have hm : 1 ≤ m := by
      by_contra hm0
      have hm' : m = 0 := by omega
      subst hm'
      have : r ≤ 1 := Nat.le_of_dvd (by decide) hr_dvd3m
      omega
    have h3 : 3 ∣ r := by
      by_contra h3
      have hcop3m : Nat.Coprime (3 ^ m) r := (coprime_of_not_dvd_three h3).pow_left m
      have hr1 : r ∣ 1 := by
        have := Nat.dvd_gcd hr_dvd3m (dvd_refl r)
        rwa [hcop3m.gcd_eq_one] at this
      have : r ≤ 1 := Nat.le_of_dvd (by decide) hr1
      omega
    rcases h3 with ⟨r', rfl⟩
    refine ⟨hm, r', ?_⟩
    have hm_eq : 3 ^ m = 3 * 3 ^ (m - 1) := by
      have : m = (m - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    rw [hm_eq] at hr
    linarith

private lemma two_pow_not_modEq_one_of_lt {k d : ℕ} (hk : 0 < k)
    (hd0 : 0 < d) (hd : d < 2 * 3 ^ (k - 1)) :
    ¬ Nat.ModEq (3 ^ k) (2 ^ d) 1 := by
  intro h
  set g := Nat.gcd d (2 * 3 ^ (k - 1))
  have hg_mod : Nat.ModEq (3 ^ k) (2 ^ g) 1 :=
    two_pow_gcd_modEq (2 * 3 ^ (k - 1)) d h (two_pow_q_modEq k hk)
  have hg_dvd : g ∣ 2 * 3 ^ (k - 1) := Nat.gcd_dvd_right d _
  have hg_le : g ≤ d := Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d _)
  have hg_lt : g < 2 * 3 ^ (k - 1) := lt_of_le_of_lt hg_le hd
  rcases dvd_two_mul_three_pow hg_dvd hg_lt with ⟨t, ht⟩ | ⟨hm1, ⟨t, ht⟩⟩
  · have hhalf : Nat.ModEq (3 ^ k) (2 ^ (3 ^ (k - 1))) 1 := by
      rw [ht, pow_mul]
      simpa using hg_mod.pow t
    exact two_pow_half_not_modEq k hk hhalf
  · have hk2 : 2 ≤ k := by omega
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub] at ht
    have hthird : Nat.ModEq (3 ^ k) (2 ^ (2 * 3 ^ (k - 2))) 1 := by
      rw [ht, pow_mul]
      simpa using hg_mod.pow t
    exact two_pow_third_not_modEq k hk2 hthird

private lemma two_pow_inj_on_range {k a b : ℕ} (hk : 0 < k)
    (ha : a < 2 * 3 ^ (k - 1)) (hb : b < 2 * 3 ^ (k - 1))
    (heq : Nat.ModEq (3 ^ k) (2 ^ a) (2 ^ b)) : a = b := by
  set q := 2 * 3 ^ (k - 1)
  have hstep : ∀ x y : ℕ, x < q → y < q → x ≤ y →
      Nat.ModEq (3 ^ k) (2 ^ x) (2 ^ y) → x = y := by
    intro x y hx hy hxy hmod
    by_contra hne
    have hlt : x < y := lt_of_le_of_ne hxy hne
    have hqmod : Nat.ModEq (3 ^ k) (2 ^ q) 1 := two_pow_q_modEq k hk
    have h1 : Nat.ModEq (3 ^ k) (2 ^ (q - x) * 2 ^ x) (2 ^ (q - x) * 2 ^ y) :=
      hmod.mul_left (2 ^ (q - x))
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt hx)] at h1
    have hexp : q - x + y = q + (y - x) := by omega
    rw [← pow_add, hexp, pow_add] at h1
    have h2 : Nat.ModEq (3 ^ k) (2 ^ q * 2 ^ (y - x)) (1 * 2 ^ (y - x)) :=
      hqmod.mul_right (2 ^ (y - x))
    rw [one_mul] at h2
    have h3 : Nat.ModEq (3 ^ k) (2 ^ (y - x)) 1 :=
      (hqmod.symm.trans (h1.trans h2)).symm
    exact two_pow_not_modEq_one_of_lt hk (by omega) (by omega) h3
  rcases le_total a b with hab | hba
  · exact hstep a b ha hb hab heq
  · exact (hstep b a hb ha hba heq.symm).symm

private lemma two_pow_mod_three_ne_zero (a : ℕ) : 2 ^ a % 3 ≠ 0 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod]
    omega

private lemma card_filter_mod_three_ne_zero (m : ℕ) :
    ((Finset.range (3 * m)).filter (fun r => r % 3 ≠ 0)).card = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by omega
    rw [hsplit, Finset.range_add_one, Finset.range_add_one, Finset.range_add_one]
    have h0 : (3 * m) % 3 = 0 := by omega
    simp [Finset.filter_insert, h0, ih]
    omega

private lemma pow2_surj (k u : ℕ) (hk : 0 < k) (hu : u % 3 ≠ 0) :
    ∃ a : ℕ, a < 2 * 3 ^ (k - 1) ∧ ∀ t : ℕ,
      (Nat.ModEq (3 ^ k) (2 ^ t) u ↔ t % (2 * 3 ^ (k - 1)) = a) := by
  set q := 2 * 3 ^ (k - 1)
  set f : ℕ → ℕ := fun a => 2 ^ a % 3 ^ k
  set U := (Finset.range (3 ^ k)).filter (fun r => r % 3 ≠ 0)
  have h3dvd : 3 ∣ 3 ^ k := dvd_pow_self 3 (Nat.ne_of_gt hk)
  have hsub : (Finset.range q).image f ⊆ U := by
    intro r hr
    rcases Finset.mem_image.1 hr with ⟨a, _, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
    rw [Nat.mod_mod_of_dvd _ h3dvd]
    exact two_pow_mod_three_ne_zero a
  have hinj : Set.InjOn f (Finset.range q) := by
    intro a ha b hb hab
    exact two_pow_inj_on_range hk (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
  have hcard_img : ((Finset.range q).image f).card = q := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hcard_U : U.card = q := by
    have hk_eq : 3 ^ k = 3 * 3 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    dsimp only [U]
    rw [hk_eq]
    exact card_filter_mod_three_ne_zero (3 ^ (k - 1))
  have heq_set : (Finset.range q).image f = U :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img, hcard_U])
  have hu_mem : u % 3 ^ k ∈ U := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
    rw [Nat.mod_mod_of_dvd _ h3dvd]
    exact hu
  rw [← heq_set] at hu_mem
  rcases Finset.mem_image.1 hu_mem with ⟨a, ha_mem, ha_eq⟩
  have ha_lt : a < q := Finset.mem_range.1 ha_mem
  have ha_mod : Nat.ModEq (3 ^ k) (2 ^ a) u := ha_eq
  refine ⟨a, ha_lt, fun t => ?_⟩
  have hq_pos : 0 < q := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have ht_mod : Nat.ModEq (3 ^ k) (2 ^ t) (2 ^ (t % q)) := by
    have hdiv : q * (t / q) + t % q = t := Nat.div_add_mod t q
    have hqpow : Nat.ModEq (3 ^ k) (2 ^ (q * (t / q))) 1 := by
      rw [pow_mul]
      simpa using (two_pow_q_modEq k hk).pow (t / q)
    have hmul : Nat.ModEq (3 ^ k) (2 ^ (q * (t / q)) * 2 ^ (t % q)) (1 * 2 ^ (t % q)) :=
      hqpow.mul_right (2 ^ (t % q))
    rw [← pow_add, hdiv, one_mul] at hmul
    exact hmul
  constructor
  · intro h
    have hta : Nat.ModEq (3 ^ k) (2 ^ (t % q)) (2 ^ a) :=
      (ht_mod.symm.trans h).trans ha_mod.symm
    exact two_pow_inj_on_range hk (Nat.mod_lt t hq_pos) ha_lt hta
  · intro h
    rw [h] at ht_mod
    exact ht_mod.trans ha_mod

private lemma Tn_add_right (a b x : ℕ) : Tn (a + b) x = Tn b (Tn a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change TT (Tn (a + b) x) = TT (Tn b (Tn a x))
    rw [ih]

private lemma Tn_add_left (a b x : ℕ) : Tn (a + b) x = Tn a (Tn b x) := by
  rw [Nat.add_comm a b]
  exact Tn_add_right b a x

private lemma WW_succ (n x : ℕ) :
    WW (n + 1) x = if Tn n x % 2 = 1 then insert n (WW n x) else WW n x := by
  unfold WW
  rw [Finset.range_add_one, Finset.filter_insert]

private lemma not_mem_WW_self (n x : ℕ) : n ∉ WW n x := by
  simp [WW]

private lemma KK_succ (n x : ℕ) :
    KK (n + 1) x = if Tn n x % 2 = 1 then KK n x + 1 else KK n x := by
  unfold KK
  rw [WW_succ]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (not_mem_WW_self n x)]
  · rfl

private lemma KK_add (a b x : ℕ) : KK (a + b) x = KK a x + KK b (Tn a x) := by
  induction b with
  | zero => simp [KK, WW]
  | succ b ih =>
    have hleft : KK (a + (b + 1)) x = KK (a + b) x +
        (if Tn (a + b) x % 2 = 1 then 1 else 0) := by
      have hs := KK_succ (a + b) x
      rw [show a + (b + 1) = (a + b) + 1 by omega]
      rw [hs]
      split_ifs <;> omega
    have hright : KK (b + 1) (Tn a x) = KK b (Tn a x) +
        (if Tn b (Tn a x) % 2 = 1 then 1 else 0) := by
      have hs := KK_succ b (Tn a x)
      rw [hs]
      split_ifs <;> omega
    rw [hleft, ih, hright]
    have hpar : Tn (a + b) x = Tn b (Tn a x) := Tn_add_right a b x
    rw [hpar]
    omega

private lemma shift_aux (h x v : ℕ) : ∀ j : ℕ, j ≤ h →
    Tn j (x + 2 ^ h * v) =
      Tn j x + 3 ^ KK j x * (2 ^ (h - j) * v) ∧
    WW j (x + 2 ^ h * v) = WW j x := by
  intro j
  induction j with
  | zero =>
    intro _
    constructor
    · have hWW0 : WW 0 x = ∅ := by simp [WW]
      have hK0 : KK 0 x = 0 := by simp [KK, hWW0]
      simp [Tn, hK0]
    · ext i
      simp [WW]
  | succ j ih =>
    intro hj
    have hjlt : j < h := by omega
    obtain ⟨hT, hW⟩ := ih (by omega)
    have hK : KK j (x + 2 ^ h * v) = KK j x := by
      unfold KK
      rw [hW]
    have hpow : 2 ^ (h - j) = 2 * 2 ^ (h - (j + 1)) := by
      have heq : h - j = (h - (j + 1)) + 1 := by omega
      rw [heq, pow_succ]
      ring
    let e : ℕ := 3 ^ KK j x * (2 ^ (h - (j + 1)) * v)
    have hshift : 3 ^ KK j x * (2 ^ (h - j) * v) = 2 * e := by
      dsimp [e]
      rw [hpow]
      ring
    have hpar : Tn j (x + 2 ^ h * v) % 2 = Tn j x % 2 := by
      rw [hT, hshift, Nat.add_mul_mod_self_left]
    have hWsucc : WW (j + 1) (x + 2 ^ h * v) = WW (j + 1) x := by
      rw [WW_succ, WW_succ, hW, hpar]
    have hKsucc : KK (j + 1) (x + 2 ^ h * v) = KK (j + 1) x := by
      rw [KK_succ, KK_succ, hpar, hK]
    constructor
    · change TT (Tn j (x + 2 ^ h * v)) = TT (Tn j x) +
        3 ^ KK (j + 1) x * (2 ^ (h - (j + 1)) * v)
      rw [hT, hshift]
      by_cases hy : Tn j x % 2 = 0
      · have hy' : (Tn j x + 2 * e) % 2 = 0 := by
          rw [Nat.add_mul_mod_self_left]
          exact hy
        have hTT : TT (Tn j x + 2 * e) = TT (Tn j x) + e := by
          unfold TT
          rw [if_pos hy', if_pos hy]
          have hdiv : (Tn j x + 2 * e) / 2 = Tn j x / 2 + e := by
            rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
          rw [hdiv]
        have hKKs : KK (j + 1) x = KK j x := by
          rw [KK_succ, if_neg (by omega)]
        rw [hTT]
        dsimp [e]
        rw [hKKs]
      · have hodd : Tn j x % 2 = 1 := by omega
        have hy' : (Tn j x + 2 * e) % 2 ≠ 0 := by
          rw [Nat.add_mul_mod_self_left]
          omega
        have hTT : TT (Tn j x + 2 * e) = TT (Tn j x) + 3 * e := by
          unfold TT
          rw [if_neg hy', if_neg (by omega : ¬ Tn j x % 2 = 0)]
          have harg : 3 * (Tn j x + 2 * e) + 1 = (3 * Tn j x + 1) + 2 * (3 * e) := by ring
          rw [harg, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
        have hKKs : KK (j + 1) x = KK j x + 1 := by
          rw [KK_succ, if_pos hodd]
        rw [hTT]
        dsimp [e]
        rw [hKKs, pow_succ]
        ring
    · exact hWsucc

private lemma shift_Tn (h x v : ℕ) :
    Tn h (x + 2 ^ h * v) = Tn h x + 3 ^ KK h x * v := by
  have hres := (shift_aux h x v h le_rfl).1
  rw [Nat.sub_self] at hres
  simpa using hres

private lemma shift_WW (h x v : ℕ) (j : ℕ) (hj : j ≤ h) :
    WW j (x + 2 ^ h * v) = WW j x :=
  (shift_aux h x v j hj).2

private lemma shift_KK (h x v : ℕ) :
    KK h (x + 2 ^ h * v) = KK h x := by
  unfold KK
  rw [shift_WW h x v h le_rfl]

private lemma WW_add (h m x : ℕ) :
    WW (h + m) x = WW h x ∪ (WW m (Tn h x)).image (fun i => h + i) := by
  ext i
  simp only [WW, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range]
  constructor
  · rintro ⟨hi, hodd⟩
    by_cases hih : i < h
    · exact Or.inl ⟨hih, hodd⟩
    · right
      refine ⟨i - h, ⟨by omega, ?_⟩, by omega⟩
      have hi_eq : h + (i - h) = i := by omega
      rw [← Tn_add_right h (i - h) x, hi_eq]
      exact hodd
  · rintro (⟨hi, hodd⟩ | ⟨j, ⟨hj, hodd⟩, rfl⟩)
    · exact ⟨by omega, hodd⟩
    · exact ⟨by omega, by rw [Tn_add_right h j x]; exact hodd⟩

private lemma WW_filter_lt (h m x : ℕ) :
    (WW (h + m) x).filter (fun i => i < h) = WW h x := by
  ext i
  simp only [WW, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hi, hodd⟩, hih⟩
    exact ⟨hih, hodd⟩
  · rintro ⟨hih, hodd⟩
    exact ⟨⟨by omega, hodd⟩, hih⟩

private lemma WW_subset_range (n x : ℕ) : WW n x ⊆ Finset.range n :=
  Finset.filter_subset _ _

private lemma prefix_eq_add (h b x : ℕ) (hb : b < 2 ^ h) (hxmod : x % (2 ^ h) = b) :
    x = b + 2 ^ h * (x / (2 ^ h)) := by
  have hdm := Nat.div_add_mod x (2 ^ h)
  rw [hxmod] at hdm
  omega

private lemma prefix_KK_eq (h b x : ℕ) (hb : b < 2 ^ h) (hxmod : x % (2 ^ h) = b) :
    KK h x = KK h b := by
  have hxv := prefix_eq_add h b x hb hxmod
  rw [hxv]
  exact shift_KK h b (x / (2 ^ h))

private lemma prefix_WW_eq (h b x : ℕ) (hb : b < 2 ^ h) (hxmod : x % (2 ^ h) = b) :
    WW h x = WW h b := by
  have hxv := prefix_eq_add h b x hb hxmod
  rw [hxv]
  exact shift_WW h b (x / (2 ^ h)) h le_rfl

private lemma modEq_of_add_pow_mul (A B v k : ℕ) :
    Nat.ModEq (3 ^ k) (A + 3 ^ k * v + B) (A + B) := by
  change (A + 3 ^ k * v + B) % 3 ^ k = (A + B) % 3 ^ k
  rw [show A + 3 ^ k * v + B = (A + B) + 3 ^ k * v by ring]
  rw [Nat.add_mul_mod_self_left]

private lemma modEq_of_three_pow_mul_left (A B v k : ℕ) :
    Nat.ModEq (3 ^ k) (3 ^ k * v + A + B) (A + B) := by
  change (3 ^ k * v + A + B) % 3 ^ k = (A + B) % 3 ^ k
  rw [show 3 ^ k * v + A + B = 3 ^ k * v + (A + B) by ring]
  rw [Nat.mul_add_mod_self_left]

private lemma count_formula (h b m d y : ℕ) (hb : b < 2 ^ h)
    (hy1 : 3 ^ (KK h b + d) < y) (hy2 : y < 2 * 3 ^ (KK h b + d)) :
    CC h b m y =
      (((Finset.range m).powersetCard d).filter (fun S =>
        Nat.ModEq (3 ^ (KK h b + d)) (2 ^ m * y)
          (3 ^ d * Tn h b + PH S))).card := by
  classical
  let l := KK h b
  let k := l + d
  let B := Tn h b
  let Q : Finset (Finset ℕ) :=
    ((Finset.range m).powersetCard d).filter (fun S =>
      Nat.ModEq (3 ^ k) (2 ^ m * y) (3 ^ d * B + PH S))
  let X : Finset ℕ :=
    (II (h + m)).filter (fun x => x % (2 ^ h) = b ∧ Tn (h + m) x = y)
  change X.card = Q.card
  have hy1' : 3 ^ k < y := by simpa [k, l] using hy1
  have hy2' : y < 2 * 3 ^ k := by simpa [k, l] using hy2
  have hkpos : 0 < k := by
    by_contra hknot
    have hk0 : k = 0 := by omega
    have h3one : 3 ^ k = 1 := by rw [hk0]; norm_num
    omega
  refine Finset.card_bij (fun x _ => WW m (Tn h x)) ?_ ?_ ?_
  · intro x hx
    have hxI : x ∈ II (h + m) := (Finset.mem_filter.mp hx).1
    have hxcond := (Finset.mem_filter.mp hx).2
    have hxmod : x % (2 ^ h) = b := hxcond.1
    have hxend : Tn (h + m) x = y := hxcond.2
    have hxIco := Finset.mem_Ico.mp hxI
    have hx1 : 2 ^ (h + m) ≤ x := hxIco.1
    have hx2 : x < 2 ^ (h + m + 1) := hxIco.2
    have hKtot_pos : 0 < KK (h + m) x := by
      by_contra hnot
      have h0 : KK (h + m) x = 0 := by omega
      have hone := Tn_eq_one_of_K_zero (h + m) x hx1 hx2 h0
      rw [hxend] at hone
      have h3 : 1 < 3 ^ k := by
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ k by omega)
        norm_num at hpow
        omega
      omega
    have hKtot : KK (h + m) x = k := by
      have hband := Tn_band_bounds (h + m) x hx1 hx2 hKtot_pos
      rw [hxend] at hband
      exact band_index_unique hband.1 hband.2 hy1 hy2
    have hKKhx : KK h x = l := by
      dsimp [l]
      exact prefix_KK_eq h b x hb hxmod
    have hcardS : (WW m (Tn h x)).card = d := by
      have hKadd := KK_add h m x
      have hKadd' : k = l + (WW m (Tn h x)).card := by
        rw [← hKtot, hKadd, hKKhx]
        rfl
      dsimp [k] at hKadd'
      omega
    have hSsub : WW m (Tn h x) ⊆ Finset.range m := WW_subset_range m (Tn h x)
    have haff := Tn_affine m (Tn h x)
    have hcardS' : (WW m (Tn h x)).card = d := hcardS
    have hz : Tn h x = B + 3 ^ l * (x / (2 ^ h)) := by
      have hxv := prefix_eq_add h b x hb hxmod
      calc
        Tn h x = Tn h (b + 2 ^ h * (x / (2 ^ h))) := congrArg (fun t => Tn h t) hxv
        _ = Tn h b + 3 ^ KK h b * (x / (2 ^ h)) := shift_Tn h b (x / (2 ^ h))
        _ = B + 3 ^ l * (x / (2 ^ h)) := rfl
    have hEq : 2 ^ m * y = 3 ^ d * B + 3 ^ k * (x / (2 ^ h)) + PH (WW m (Tn h x)) := by
      rw [← hxend, Tn_add_right h m x]
      rw [haff, hcardS']
      have hz1 : 3 ^ d * Tn h x + PH (WW m (Tn h x)) =
          3 ^ d * (B + 3 ^ l * (x / (2 ^ h))) + PH (WW m (Tn h x)) :=
        congrArg (fun z => 3 ^ d * z + PH (WW m (Tn h x))) hz
      refine hz1.trans ?_
      dsimp [k]
      rw [show 3 ^ d * (B + 3 ^ l * (x / (2 ^ h))) + PH (WW m (Tn h x)) =
          3 ^ d * B + 3 ^ (l + d) * (x / (2 ^ h)) + PH (WW m (Tn h x)) by
        rw [pow_add]; ring]
    have hmod : Nat.ModEq (3 ^ k) (2 ^ m * y) (3 ^ d * B + PH (WW m (Tn h x))) := by
      have hstep := modEq_of_add_pow_mul (3 ^ d * B) (PH (WW m (Tn h x)))
        (x / (2 ^ h)) k
      rw [hEq]
      exact hstep
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨hSsub, hcardS⟩
    · dsimp [Q, k, B]
      exact hmod
  · intro x1 hx1mem x2 hx2mem heq
    have hx1I : x1 ∈ II (h + m) := (Finset.mem_filter.mp hx1mem).1
    have hx2I : x2 ∈ II (h + m) := (Finset.mem_filter.mp hx2mem).1
    have hx1mod : x1 % (2 ^ h) = b := ((Finset.mem_filter.mp hx1mem).2).1
    have hx2mod : x2 % (2 ^ h) = b := ((Finset.mem_filter.mp hx2mem).2).1
    have hW1 : WW h x1 = WW h b := prefix_WW_eq h b x1 hb hx1mod
    have hW2 : WW h x2 = WW h b := prefix_WW_eq h b x2 hb hx2mod
    have hfull1 : WW (h + m) x1 = WW h b ∪ (WW m (Tn h x1)).image (fun i => h + i) := by
      rw [WW_add, hW1]
    have hfull2 : WW (h + m) x2 = WW h b ∪ (WW m (Tn h x2)).image (fun i => h + i) := by
      rw [WW_add, hW2]
    have hfullEq : WW (h + m) x1 = WW (h + m) x2 := by
      rw [hfull1, hfull2, heq]
    exact return_word_inj (h + m) (by simpa [II] using hx1I) (by simpa [II] using hx2I) hfullEq
  · intro S hS
    simp only [Q, Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨⟨hSsub, hScard⟩, hSmod⟩ := hS
    let Ffull : Finset ℕ := WW h b ∪ S.image (fun i => h + i)
    have hFsub : Ffull ⊆ Finset.range (h + m) := by
      intro t ht
      rw [Finset.mem_range]
      dsimp [Ffull] at ht
      rcases Finset.mem_union.mp ht with ht1 | ht2
      · have := Finset.mem_range.mp (WW_subset_range h b ht1)
        omega
      · rcases Finset.mem_image.mp ht2 with ⟨i, hiS, rfl⟩
        have := Finset.mem_range.mp (hSsub hiS)
        omega
    have hmemimage : Ffull ∈ (II (h + m)).image (WW (h + m)) := by
      dsimp [II]
      rw [return_word_image (h + m), Finset.mem_powerset]
      exact hFsub
    rcases Finset.mem_image.mp hmemimage with ⟨x, hxII, hxW⟩
    have hxIIco := Finset.mem_Ico.mp hxII
    have hWfilterLeft : (WW (h + m) x).filter (fun i => i < h) = WW h x :=
      WW_filter_lt h m x
    have hWfilterRight : Ffull.filter (fun i => i < h) = WW h b := by
      dsimp [Ffull]
      rw [Finset.filter_union]
      have himg : (S.image (fun i => h + i)).filter (fun i => i < h) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htimg, hlt⟩
        rcases Finset.mem_image.mp htimg with ⟨i, _, rfl⟩
        omega
      have hw : (WW h b).filter (fun i => i < h) = WW h b :=
        Finset.filter_true_of_mem
          (fun t ht => Finset.mem_range.mp (WW_subset_range h b ht))
      rw [himg, Finset.union_empty, hw]
    have hWhx : WW h x = WW h b := by
      have hEqFilter := congrArg (fun T : Finset ℕ => T.filter (fun i => i < h)) hxW
      rw [hWfilterLeft, hWfilterRight] at hEqFilter
      exact hEqFilter
    have hmod2 : Nat.ModEq (2 ^ h) x b := mod_of_code_eq h x b hWhx
    have hxmod : x % (2 ^ h) = b := by
      change x % 2 ^ h = b % 2 ^ h at hmod2
      rwa [Nat.mod_eq_of_lt hb] at hmod2
    have hSx_eq_S : WW m (Tn h x) = S := by
      apply Finset.Subset.antisymm
      · intro j hj
        have hjlt : j < m := Finset.mem_range.mp (WW_subset_range m (Tn h x) hj)
        have hmem_full : h + j ∈ WW (h + m) x := by
          rw [WW_add]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
        rw [hxW] at hmem_full
        dsimp [Ffull] at hmem_full
        rcases Finset.mem_union.mp hmem_full with hleft | hright
        · have := Finset.mem_range.mp (WW_subset_range h b hleft)
          omega
        · rcases Finset.mem_image.mp hright with ⟨i, hiS, hi_eq⟩
          have hij : i = j := by omega
          simpa [hij] using hiS
      · intro j hjS
        have hjlt : j < m := Finset.mem_range.mp (hSsub hjS)
        rw [show WW m (Tn h x) = (Finset.range m).filter (fun i => Tn i (Tn h x) % 2 = 1) from rfl]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr hjlt, ?_⟩
        have hmem_full : h + j ∈ Ffull := by
          dsimp [Ffull]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hjS, rfl⟩)
        rw [← hxW] at hmem_full
        have hodd := (Finset.mem_filter.mp hmem_full).2
        rwa [Tn_add_right h j x] at hodd
    have hKKhx : KK h x = l := by
      dsimp [l]
      exact prefix_KK_eq h b x hb hxmod
    have hKKtot : KK (h + m) x = k := by
      have hKadd := KK_add h m x
      rw [hKKhx] at hKadd
      change KK (h + m) x = l + (WW m (Tn h x)).card at hKadd
      rw [hSx_eq_S, hScard] at hKadd
      dsimp [k, l] at hKadd ⊢
      exact hKadd
    have hKtot_pos : 0 < KK (h + m) x := by rw [hKKtot]; exact hkpos
    have hy'band := Tn_band_bounds (h + m) x hxIIco.1 hxIIco.2 hKtot_pos
    have hcardtot : (WW (h + m) x).card = k := hKKtot
    rw [hcardtot] at hy'band
    have hz : Tn h x = B + 3 ^ l * (x / (2 ^ h)) := by
      have hxv := prefix_eq_add h b x hb hxmod
      calc
        Tn h x = Tn h (b + 2 ^ h * (x / (2 ^ h))) := congrArg (fun t => Tn h t) hxv
        _ = Tn h b + 3 ^ KK h b * (x / (2 ^ h)) := shift_Tn h b (x / (2 ^ h))
        _ = B + 3 ^ l * (x / (2 ^ h)) := rfl
    have haff := Tn_affine m (Tn h x)
    have hcardSx : (WW m (Tn h x)).card = d := by rw [hSx_eq_S, hScard]
    have hEq : 2 ^ m * Tn (h + m) x = 3 ^ d * B + 3 ^ k * (x / (2 ^ h)) + PH S := by
      rw [Tn_add_right h m x]
      rw [haff, hcardSx, hSx_eq_S]
      have hz1 : 3 ^ d * Tn h x + PH S =
          3 ^ d * (B + 3 ^ l * (x / (2 ^ h))) + PH S :=
        congrArg (fun z => 3 ^ d * z + PH S) hz
      refine hz1.trans ?_
      dsimp [k]
      rw [show 3 ^ d * (B + 3 ^ l * (x / (2 ^ h))) + PH S =
          3 ^ d * B + 3 ^ (l + d) * (x / (2 ^ h)) + PH S by
        rw [pow_add]; ring]
    have hmod1 : Nat.ModEq (3 ^ k) (2 ^ m * Tn (h + m) x) (3 ^ d * B + PH S) := by
      have hstep := modEq_of_add_pow_mul (3 ^ d * B) (PH S) (x / (2 ^ h)) k
      rw [hEq]
      exact hstep
    have hmod_y' : Nat.ModEq (3 ^ k) (2 ^ m * Tn (h + m) x) (2 ^ m * y) :=
      hmod1.trans hSmod.symm
    have hcop : Nat.Coprime (3 ^ k) (2 ^ m) :=
      (by decide : Nat.Coprime 3 2).pow k m
    have hmod_y't : Nat.ModEq (3 ^ k) (Tn (h + m) x) y :=
      Nat.ModEq.cancel_left_of_coprime (by simpa [Nat.Coprime] using hcop) hmod_y'
    have hy'eq : Tn (h + m) x = y :=
      band_eq_of_modEq hy'band.1 hy'band.2 hy1' hy2' hmod_y't
    refine ⟨x, ?_, hSx_eq_S⟩
    exact Finset.mem_filter.mpr ⟨hxII, hxmod, hy'eq⟩

private lemma exists_prefix_suffix (h b m : ℕ) (hb : b < 2 ^ h)
    (S : Finset ℕ) (hS : S ⊆ Finset.range m) :
    ∃! x : ℕ, x ∈ II (h + m) ∧ x % (2 ^ h) = b ∧ WW m (Tn h x) = S := by
  classical
  let Ffull : Finset ℕ := WW h b ∪ S.image (fun i => h + i)
  have hFsub : Ffull ⊆ Finset.range (h + m) := by
    intro t ht
    rw [Finset.mem_range]
    dsimp [Ffull] at ht
    rcases Finset.mem_union.mp ht with ht1 | ht2
    · have := Finset.mem_range.mp (WW_subset_range h b ht1)
      omega
    · rcases Finset.mem_image.mp ht2 with ⟨i, hiS, rfl⟩
      have := Finset.mem_range.mp (hS hiS)
      omega
  have hmemimage : Ffull ∈ (II (h + m)).image (WW (h + m)) := by
    dsimp [II]
    rw [return_word_image (h + m), Finset.mem_powerset]
    exact hFsub
  rcases Finset.mem_image.mp hmemimage with ⟨x, hxII, hxW⟩
  have hWfilterRight : Ffull.filter (fun i => i < h) = WW h b := by
    dsimp [Ffull]
    rw [Finset.filter_union]
    have himg : (S.image (fun i => h + i)).filter (fun i => i < h) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htimg, hlt⟩
      rcases Finset.mem_image.mp htimg with ⟨i, _, rfl⟩
      omega
    have hw : (WW h b).filter (fun i => i < h) = WW h b :=
      Finset.filter_true_of_mem
        (fun t ht => Finset.mem_range.mp (WW_subset_range h b ht))
    rw [himg, Finset.union_empty, hw]
  have hWhx : WW h x = WW h b := by
    have hEqFilter := congrArg (fun T : Finset ℕ => T.filter (fun i => i < h)) hxW
    rw [WW_filter_lt h m x, hWfilterRight] at hEqFilter
    exact hEqFilter
  have hmod2 : Nat.ModEq (2 ^ h) x b := mod_of_code_eq h x b hWhx
  have hxmod : x % (2 ^ h) = b := by
    change x % 2 ^ h = b % 2 ^ h at hmod2
    rwa [Nat.mod_eq_of_lt hb] at hmod2
  have hSx : WW m (Tn h x) = S := by
    apply Finset.Subset.antisymm
    · intro j hj
      have hjlt : j < m := Finset.mem_range.mp (WW_subset_range m (Tn h x) hj)
      have hmem_full : h + j ∈ WW (h + m) x := by
        rw [WW_add]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
      rw [hxW] at hmem_full
      dsimp [Ffull] at hmem_full
      rcases Finset.mem_union.mp hmem_full with hleft | hright
      · have := Finset.mem_range.mp (WW_subset_range h b hleft)
        omega
      · rcases Finset.mem_image.mp hright with ⟨i, hiS, hi_eq⟩
        have hij : i = j := by omega
        simpa [hij] using hiS
    · intro j hjS
      have hjlt : j < m := Finset.mem_range.mp (hS hjS)
      rw [show WW m (Tn h x) = (Finset.range m).filter
          (fun i => Tn i (Tn h x) % 2 = 1) from rfl]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr hjlt, ?_⟩
      have hmem_full : h + j ∈ Ffull := by
        dsimp [Ffull]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hjS, rfl⟩)
      rw [← hxW] at hmem_full
      have hodd := (Finset.mem_filter.mp hmem_full).2
      rwa [Tn_add_right h j x] at hodd
  refine ⟨x, ⟨hxII, hxmod, hSx⟩, ?_⟩
  intro y hy
  rcases hy with ⟨hyII, hymod, hyS⟩
  have hWy : WW h y = WW h b := prefix_WW_eq h b y hb hymod
  have hfullx : WW (h + m) x =
      WW h b ∪ (WW m (Tn h x)).image (fun i => h + i) := by
    rw [WW_add, hWhx]
  have hfully : WW (h + m) y =
      WW h b ∪ (WW m (Tn h y)).image (fun i => h + i) := by
    rw [WW_add, hWy]
  have hfullEq : WW (h + m) y = WW (h + m) x := by
    rw [hfully, hfullx, hyS, hSx]
  exact return_word_inj (h + m) (by simpa [II] using hyII) (by simpa [II] using hxII) hfullEq

private lemma Y_layer (l d u i : ℕ) (hu0 : 0 < u) (hu : u < 3 ^ d) (hi : i < 3 ^ l) :
    3 ^ (l + d) < 3 ^ (l + d) + u + 3 ^ d * i ∧
    3 ^ (l + d) + u + 3 ^ d * i < 2 * 3 ^ (l + d) := by
  have hpow : 3 ^ (l + d) = 3 ^ d * 3 ^ l := by
    rw [pow_add, Nat.mul_comm]
  constructor
  · omega
  · have hi1 : i + 1 ≤ 3 ^ l := by omega
    have hmle : 3 ^ d * (i + 1) ≤ 3 ^ d * 3 ^ l := Nat.mul_le_mul_left _ hi1
    rw [← hpow] at hmle
    have hmul2 : 3 ^ d * (i + 1) = 3 ^ d * i + 3 ^ d := by ring
    omega

private lemma Y_modEq_d (l d u i : ℕ) :
    Nat.ModEq (3 ^ d) (3 ^ (l + d) + u + 3 ^ d * i) u := by
  have hpow : 3 ^ (l + d) = 3 ^ d * 3 ^ l := by
    rw [pow_add, Nat.mul_comm]
  change (3 ^ (l + d) + u + 3 ^ d * i) % 3 ^ d = u % 3 ^ d
  rw [show 3 ^ (l + d) + u + 3 ^ d * i = u + 3 ^ d * (3 ^ l + i) by
    rw [hpow]; ring]
  rw [Nat.add_mul_mod_self_left]

private lemma exists_Y_of_band_cong (l d u y : ℕ) (hu : u < 3 ^ d)
    (hy1 : 3 ^ (l + d) < y) (hy2 : y < 2 * 3 ^ (l + d))
    (hcong : Nat.ModEq (3 ^ d) y u) :
    ∃ i : ℕ, i < 3 ^ l ∧ y = 3 ^ (l + d) + u + 3 ^ d * i := by
  have hpow : 3 ^ (l + d) = 3 ^ d * 3 ^ l := by
    rw [pow_add, Nat.mul_comm]
  let r := y - 3 ^ (l + d)
  have hy_eq : y = 3 ^ (l + d) + r := by
    dsimp [r]
    omega
  have hrlt : r < 3 ^ d * 3 ^ l := by
    dsimp [r]
    rw [← hpow]
    omega
  have hrmod : r % 3 ^ d = u % 3 ^ d := by
    have hdy : 3 ^ d ∣ 3 ^ (l + d) := by
      rw [pow_add]
      exact dvd_mul_left (3 ^ d) (3 ^ l)
    rcases hdy with ⟨q, hq⟩
    change y % 3 ^ d = u % 3 ^ d at hcong
    rw [hy_eq, hq, add_comm, Nat.add_mul_mod_self_left] at hcong
    exact hcong
  have hr_mod : r % 3 ^ d = u := by
    rw [hrmod, Nat.mod_eq_of_lt hu]
  let i := r / 3 ^ d
  have hdiv := Nat.div_add_mod r (3 ^ d)
  rw [hr_mod] at hdiv
  refine ⟨i, ?_, ?_⟩
  · have hle : 3 ^ d * (r / 3 ^ d) ≤ r := by omega
    have hlt : 3 ^ d * (r / 3 ^ d) < 3 ^ d * 3 ^ l := lt_of_le_of_lt hle hrlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  · change y = 3 ^ (l + d) + u + 3 ^ d * (r / 3 ^ d)
    omega

private lemma Y_inj (l d u i j : ℕ)
    (heq : 3 ^ (l + d) + u + 3 ^ d * i = 3 ^ (l + d) + u + 3 ^ d * j) : i = j := by
  have hmul : 3 ^ d * i = 3 ^ d * j := by omega
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hmul

private lemma modEq_mul_add_right (m a b : ℕ) :
    Nat.ModEq m (m * a + b) b := by
  change (m * a + b) % m = b % m
  rw [Nat.mul_add_mod_self_left]

private lemma modEq_pow_add_self (k a b : ℕ) :
    Nat.ModEq (3 ^ k) (a * (3 ^ k + b)) (a * b) := by
  change (a * (3 ^ k + b)) % 3 ^ k = (a * b) % 3 ^ k
  rw [Nat.mul_add, mul_comm a (3 ^ k)]
  rw [Nat.mul_add_mod_self_left]

private lemma sum_identity (h b d m u : ℕ) (hb : b < 2 ^ h) (hd : 0 < d)
    (hu : u < 3 ^ d) (hu3 : u % 3 ≠ 0) :
    (∑ i ∈ Finset.range (3 ^ KK h b),
        CC h b m (3 ^ (KK h b + d) + u + 3 ^ d * i)) =
      CC 0 0 m (3 ^ d + u) := by
  classical
  have hu0 : 0 < u := by
    by_contra hnot
    have hu0' : u = 0 := by omega
    have hzero : u % 3 = 0 := by simpa [hu0']
    exact hu3 hzero
  let l := KK h b
  let n := 3 ^ l
  let k := l + d
  let Y : ℕ → ℕ := fun i => 3 ^ k + u + 3 ^ d * i
  let Xi : ℕ → Finset ℕ := fun i =>
    (II (h + m)).filter (fun x => x % (2 ^ h) = b ∧ Tn (h + m) x = Y i)
  let X0 : Finset ℕ := (II m).filter (fun x => Tn m x = 3 ^ d + u)
  let U : Finset ℕ := (Finset.range n).biUnion Xi
  have hYband : ∀ i, i < n → 3 ^ k < Y i ∧ Y i < 2 * 3 ^ k := by
    intro i hi
    dsimp [Y, k, n, l] at hi ⊢
    exact Y_layer (KK h b) d u i hu0 hu hi
  have hdisj : ((Finset.range n : Finset ℕ) : Set ℕ).PairwiseDisjoint Xi := by
    rw [Finset.pairwiseDisjoint_iff]
    intro i hi j hj hne
    rcases hne with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    have hxi := Finset.mem_filter.mp hx.1
    have hxj := Finset.mem_filter.mp hx.2
    have heqY : Y i = Y j := by rw [← hxi.2.2, ← hxj.2.2]
    have hij := Y_inj l d u i j heqY
    exact hij
  have hUcard : U.card = ∑ i ∈ Finset.range n, (Xi i).card :=
    Finset.card_biUnion hdisj
  have hCC0 : CC 0 0 m (3 ^ d + u) = X0.card := by
    have h1 : (II (0 + m)).filter (fun x => x % 2 ^ 0 = 0 ∧ Tn (0 + m) x = 3 ^ d + u)
        = (II m).filter (fun x => Tn m x = 3 ^ d + u) := by
      rw [Nat.zero_add]
      apply Finset.filter_congr
      intro x hx
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨Nat.mod_one x, h⟩
    simpa [CC, X0] using congrArg Finset.card h1
  let lift : ℕ → ℕ := fun x =>
    Classical.choose (exists_prefix_suffix h b m hb (WW m x) (WW_subset_range m x))
  have lift_spec : ∀ x, lift x ∈ II (h + m) ∧ lift x % (2 ^ h) = b ∧
      WW m (Tn h (lift x)) = WW m x := by
    intro x
    dsimp [lift]
    exact (Classical.choose_spec (exists_prefix_suffix h b m hb (WW m x)
      (WW_subset_range m x))).1
  have lift_uniq : ∀ x y, y ∈ II (h + m) → y % (2 ^ h) = b →
      WW m (Tn h y) = WW m x → y = lift x := by
    intro x y hy1 hy2 hy3
    dsimp [lift]
    exact (Classical.choose_spec (exists_prefix_suffix h b m hb (WW m x)
      (WW_subset_range m x))).2 y ⟨hy1, hy2, hy3⟩
  have hcard_bij : X0.card = U.card := by
    refine Finset.card_bij (fun x _ => lift x) ?_ ?_ ?_
    · intro x hx
      have hxI : x ∈ II m := (Finset.mem_filter.mp hx).1
      have hxend : Tn m x = 3 ^ d + u := (Finset.mem_filter.mp hx).2
      have hxIco := Finset.mem_Ico.mp hxI
      have hspec := lift_spec x
      have hx'II : lift x ∈ II (h + m) := hspec.1
      have hx'mod : lift x % (2 ^ h) = b := hspec.2.1
      have hx'suffix : WW m (Tn h (lift x)) = WW m x := hspec.2.2
      have hKx_pos : 0 < KK m x := by
        by_contra hnot
        have h0 : KK m x = 0 := by omega
        have hone := Tn_eq_one_of_K_zero m x hxIco.1 hxIco.2 h0
        rw [hxend] at hone
        have h3 : 1 < 3 ^ d := by
          have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ d by omega)
          norm_num at hpow
          omega
        omega
      have hKx : KK m x = d := by
        have hband := Tn_band_bounds m x hxIco.1 hxIco.2 hKx_pos
        rw [hxend] at hband
        have hy_d1 : 3 ^ d < 3 ^ d + u := by omega
        have hy_d2 : 3 ^ d + u < 2 * 3 ^ d := by omega
        exact band_index_unique hband.1 hband.2 hy_d1 hy_d2
      have hKtotal : KK (h + m) (lift x) = k := by
        have hKadd := KK_add h m (lift x)
        have hpre : KK h (lift x) = l := by
          dsimp [l]
          exact prefix_KK_eq h b (lift x) hb hx'mod
        have hsuf : KK m (Tn h (lift x)) = d := by
          unfold KK
          rw [hx'suffix]
          exact hKx
        rw [hpre, hsuf] at hKadd
        dsimp [k]
        exact hKadd
      have hx'band : 3 ^ k < Tn (h + m) (lift x) ∧
          Tn (h + m) (lift x) < 2 * 3 ^ k := by
        have hpos : 0 < KK (h + m) (lift x) := by rw [hKtotal]; dsimp [k]; omega
        have hb0 := Tn_band_bounds (h + m) (lift x) (Finset.mem_Ico.mp hx'II).1
          (Finset.mem_Ico.mp hx'II).2 hpos
        have hcardtot : (WW (h + m) (lift x)).card = k := hKtotal
        rw [hcardtot] at hb0
        exact hb0
      have hxaff : 2 ^ m * Tn m x = 3 ^ (WW m x).card * x + PH (WW m x) :=
        Tn_affine m x
      have hcardx : (WW m x).card = d := hKx
      rw [hxend, hcardx] at hxaff
      have hmod_aff_x : Nat.ModEq (3 ^ d) (2 ^ m * (3 ^ d + u)) (PH (WW m x)) := by
        rw [hxaff]
        exact modEq_mul_add_right (3 ^ d) x (PH (WW m x))
      have hmod_red_x : Nat.ModEq (3 ^ d) (2 ^ m * (3 ^ d + u)) (2 ^ m * u) :=
        modEq_pow_add_self d (2 ^ m) u
      have hmod_PH_S : Nat.ModEq (3 ^ d) (2 ^ m * u) (PH (WW m x)) :=
        hmod_red_x.symm.trans hmod_aff_x
      have hx'aff : 2 ^ m * Tn (h + m) (lift x) =
          3 ^ (WW m (Tn h (lift x))).card * Tn h (lift x) +
            PH (WW m (Tn h (lift x))) := by
        have := Tn_affine m (Tn h (lift x))
        rwa [← Tn_add_right h m (lift x)] at this
      have hsufcard : (WW m (Tn h (lift x))).card = d := by
        rw [hx'suffix]
        rw [← hKx]
        rfl
      have hx'aff' : 2 ^ m * Tn (h + m) (lift x) =
          3 ^ d * Tn h (lift x) + PH (WW m x) := by
        rw [hx'aff, hsufcard, hx'suffix]
      have hmod_aff_x' : Nat.ModEq (3 ^ d) (2 ^ m * Tn (h + m) (lift x)) (PH (WW m x)) := by
        rw [hx'aff']
        exact modEq_mul_add_right (3 ^ d) (Tn h (lift x)) (PH (WW m x))
      have hmod_y'u : Nat.ModEq (3 ^ d) (2 ^ m * Tn (h + m) (lift x)) (2 ^ m * u) :=
        hmod_aff_x'.trans hmod_PH_S.symm
      have hcop : Nat.Coprime (3 ^ d) (2 ^ m) :=
        (by decide : Nat.Coprime 3 2).pow d m
      have hmod_y'u' : Nat.ModEq (3 ^ d) (Tn (h + m) (lift x)) u :=
        Nat.ModEq.cancel_left_of_coprime (by simpa [Nat.Coprime] using hcop) hmod_y'u
      have hu_lt : u < 3 ^ d := hu
      have hYrep := exists_Y_of_band_cong l d u (Tn (h + m) (lift x)) hu_lt
        (by simpa [k] using hx'band.1) (by simpa [k] using hx'band.2) hmod_y'u'
      rcases hYrep with ⟨i, hi, hYi⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
      dsimp [Xi]
      exact Finset.mem_filter.mpr ⟨hx'II, hx'mod, hYi⟩
    · intro x1 hx1 x2 hx2 heq
      have hx1I : x1 ∈ II m := (Finset.mem_filter.mp hx1).1
      have hx2I : x2 ∈ II m := (Finset.mem_filter.mp hx2).1
      have h1 := (lift_spec x1).2.2
      have h2 := (lift_spec x2).2.2
      rw [heq] at h1
      have hW : WW m x1 = WW m x2 := by rw [← h1, h2]
      exact return_word_inj m (by simpa [II] using hx1I) (by simpa [II] using hx2I) hW
    · intro x' hx'U
      rcases Finset.mem_biUnion.mp hx'U with ⟨i, hi_range, hxi⟩
      have hi : i < n := Finset.mem_range.mp hi_range
      have hxi' := Finset.mem_filter.mp hxi
      have hx'II : x' ∈ II (h + m) := hxi'.1
      have hx'mod : x' % (2 ^ h) = b := hxi'.2.1
      have hx'end : Tn (h + m) x' = Y i := hxi'.2.2
      have hYb := hYband i hi
      have hx'Ico := Finset.mem_Ico.mp hx'II
      have hYpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
      have hKtot_pos : 0 < KK (h + m) x' := by
        by_contra hnot
        have h0 : KK (h + m) x' = 0 := by omega
        have hone := Tn_eq_one_of_K_zero (h + m) x' hx'Ico.1 hx'Ico.2 h0
        rw [hx'end] at hone
        dsimp [Y] at hone
        omega
      have hKtot : KK (h + m) x' = k := by
        have hband := Tn_band_bounds (h + m) x' hx'Ico.1 hx'Ico.2 hKtot_pos
        rw [hx'end] at hband
        exact band_index_unique hband.1 hband.2 hYb.1 hYb.2
      have hpreK : KK h x' = l := by
        dsimp [l]
        exact prefix_KK_eq h b x' hb hx'mod
      let S := WW m (Tn h x')
      have hScard : S.card = d := by
        have hKadd := KK_add h m x'
        change KK (h + m) x' = KK h x' + (WW m (Tn h x')).card at hKadd
        rw [hKtot, hpreK] at hKadd
        dsimp [S, k] at hKadd ⊢
        omega
      have hSmem : S ∈ (II m).image (WW m) := by
        dsimp [II]
        rw [return_word_image m, Finset.mem_powerset]
        exact WW_subset_range m (Tn h x')
      rcases Finset.mem_image.mp hSmem with ⟨x, hxI, hxW⟩
      have hSx : WW m x = S := hxW
      have hxIco := Finset.mem_Ico.mp hxI
      have hKx : KK m x = d := by
        unfold KK
        rw [hSx]
        exact hScard
      have hKx_pos : 0 < KK m x := by rw [hKx]; exact hd
      have hy0band := Tn_band_bounds m x hxIco.1 hxIco.2 hKx_pos
      have hcardx : (WW m x).card = d := hKx
      rw [hcardx] at hy0band
      have hxaff : 2 ^ m * Tn m x = 3 ^ d * x + PH S := by
        have := Tn_affine m x
        rw [hSx, hScard] at this
        exact this
      have hmod_y0 : Nat.ModEq (3 ^ d) (2 ^ m * Tn m x) (PH S) := by
        rw [hxaff]
        exact modEq_mul_add_right (3 ^ d) x (PH S)
      have hx'aff : 2 ^ m * Y i = 3 ^ d * Tn h x' + PH S := by
        have := Tn_affine m (Tn h x')
        have hsufcard : (WW m (Tn h x')).card = d := hScard
        change 2 ^ m * Tn m (Tn h x') = 3 ^ (WW m (Tn h x')).card * Tn h x' +
          PH (WW m (Tn h x')) at this
        rw [hsufcard] at this
        rw [← Tn_add_right h m x', hx'end] at this
        exact this
      have hmod_Yi : Nat.ModEq (3 ^ d) (2 ^ m * Y i) (PH S) := by
        rw [hx'aff]
        exact modEq_mul_add_right (3 ^ d) (Tn h x') (PH S)
      have hYcong : Nat.ModEq (3 ^ d) (Y i) u := by
        dsimp [Y]
        exact Y_modEq_d l d u i
      have hmod_Yu : Nat.ModEq (3 ^ d) (2 ^ m * Y i) (2 ^ m * u) :=
        Nat.ModEq.mul_left (2 ^ m) hYcong
      have hmod_PHu : Nat.ModEq (3 ^ d) (2 ^ m * u) (PH S) :=
        hmod_Yu.symm.trans hmod_Yi
      have hmod_y0u : Nat.ModEq (3 ^ d) (2 ^ m * Tn m x) (2 ^ m * u) :=
        hmod_y0.trans hmod_PHu.symm
      have hcop : Nat.Coprime (3 ^ d) (2 ^ m) :=
        (by decide : Nat.Coprime 3 2).pow d m
      have hmod_y0u' : Nat.ModEq (3 ^ d) (Tn m x) u :=
        Nat.ModEq.cancel_left_of_coprime (by simpa [Nat.Coprime] using hcop) hmod_y0u
      have hdu_band : 3 ^ d < 3 ^ d + u ∧ 3 ^ d + u < 2 * 3 ^ d := by
        constructor <;> omega
      have hmod_u_du : Nat.ModEq (3 ^ d) u (3 ^ d + u) := by
        simpa using (modEq_mul_add_right (3 ^ d) 1 u).symm
      have hmod_final : Nat.ModEq (3 ^ d) (Tn m x) (3 ^ d + u) :=
        hmod_y0u'.trans hmod_u_du
      have hy0eq : Tn m x = 3 ^ d + u :=
        band_eq_of_modEq hy0band.1 hy0band.2 hdu_band.1 hdu_band.2 hmod_final
      have hxX0 : x ∈ X0 := by
        dsimp [X0]
        exact Finset.mem_filter.mpr ⟨hxI, hy0eq⟩
      have hx'W : WW m (Tn h x') = WW m x := by
        rw [hSx]
      have hlift_eq : lift x = x' :=
        (lift_uniq x x' hx'II hx'mod hx'W).symm
      exact ⟨x, hxX0, hlift_eq⟩
  calc
    (∑ i ∈ Finset.range (3 ^ KK h b),
        CC h b m (3 ^ (KK h b + d) + u + 3 ^ d * i))
        = ∑ i ∈ Finset.range n, (Xi i).card := by
          apply Finset.sum_congr rfl
          intro i hi
          dsimp [CC, Xi, Y, k, n, l]
    _ = U.card := hUcard.symm
    _ = X0.card := hcard_bij.symm
    _ = CC 0 0 m (3 ^ d + u) := hCC0.symm

private lemma Y_modEq_shift (l d u i δ : ℕ) :
    Nat.ModEq (3 ^ (l + d))
      (3 ^ (l + d) + u + 3 ^ d * ((i + δ) % 3 ^ l))
      (3 ^ (l + d) + u + 3 ^ d * (i + δ)) := by
  let jj := (i + δ) % 3 ^ l
  let q := (i + δ) / 3 ^ l
  let A := 3 ^ (l + d) + u
  have hq : i + δ = jj + 3 ^ l * q := by
    dsimp [jj, q]
    have hdiv := Nat.div_add_mod (i + δ) (3 ^ l)
    omega
  have hpow : 3 ^ (l + d) = 3 ^ d * 3 ^ l := by
    rw [pow_add, Nat.mul_comm]
  change (A + 3 ^ d * jj) % 3 ^ (l + d) = (A + 3 ^ d * (i + δ)) % 3 ^ (l + d)
  rw [hq, show A + 3 ^ d * (jj + 3 ^ l * q) = (A + 3 ^ d * jj) + 3 ^ (l + d) * q by
    rw [hpow]; ring]
  rw [Nat.add_mul_mod_self_left]

private lemma part1_pointwise (h b j c d m u δ i : ℕ)
    (hb : b < 2 ^ h) (hc : c < 2 ^ j) (hK : KK h b = KK j c)
    (hd : 0 < d) (hu : u < 3 ^ d) (hu3 : u % 3 ≠ 0)
    (hδ : Nat.ModEq (3 ^ KK h b) (2 ^ m * δ + Tn h b) (Tn j c))
    (hi : i < 3 ^ KK h b) :
    CC h b m (3 ^ (KK h b + d) + u + 3 ^ d * i) =
      CC j c m (3 ^ (KK h b + d) + u +
        3 ^ d * ((i + δ) % 3 ^ KK h b)) := by
  classical
  have hu0 : 0 < u := by
    by_contra hnot
    have hu0' : u = 0 := by omega
    have hzero : u % 3 = 0 := by simpa [hu0']
    exact hu3 hzero
  let l := KK h b
  let k := l + d
  let n := 3 ^ l
  let B := Tn h b
  let B' := Tn j c
  let jj := (i + δ) % n
  let Yi := 3 ^ k + u + 3 ^ d * i
  let Yj := 3 ^ k + u + 3 ^ d * jj
  have hjlt : jj < n := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hYi_band := Y_layer l d u i hu0 hu (by simpa [n, l] using hi)
  have hYj_band := Y_layer l d u jj hu0 hu (by simpa [n, l] using hjlt)
  have hYi_band' : 3 ^ (KK h b + d) < Yi ∧ Yi < 2 * 3 ^ (KK h b + d) := by
    simpa [Yi, k, l] using hYi_band
  have hYj_band' : 3 ^ (KK j c + d) < Yj ∧ Yj < 2 * 3 ^ (KK j c + d) := by
    rw [← hK]
    simpa [Yj, k, l] using hYj_band
  have hcf1 := count_formula h b m d Yi hb hYi_band'.1 hYi_band'.2
  have hcf2 := count_formula j c m d Yj hc hYj_band'.1 hYj_band'.2
  let base : Finset (Finset ℕ) := (Finset.range m).powersetCard d
  let P1 : Finset ℕ → Prop := fun S =>
    Nat.ModEq (3 ^ (KK h b + d)) (2 ^ m * Yi) (3 ^ d * Tn h b + PH S)
  let P2 : Finset ℕ → Prop := fun S =>
    Nat.ModEq (3 ^ (KK j c + d)) (2 ^ m * Yj) (3 ^ d * Tn j c + PH S)
  have hscaleδ : Nat.ModEq (3 ^ k) (3 ^ d * B') (3 ^ d * B + 2 ^ m * 3 ^ d * δ) := by
    have hscaled := Nat.ModEq.mul_left' (3 ^ d) hδ
    have hm : 3 ^ d * 3 ^ l = 3 ^ k := by
      dsimp [k]
      rw [← pow_add, Nat.add_comm]
    rw [hm] at hscaled
    have hlhs : 3 ^ d * (2 ^ m * δ + Tn h b) = 2 ^ m * 3 ^ d * δ + 3 ^ d * Tn h b := by ring
    rw [hlhs] at hscaled
    have hcomm : 2 ^ m * 3 ^ d * δ + 3 ^ d * Tn h b =
        3 ^ d * Tn h b + 2 ^ m * 3 ^ d * δ := by ring
    rw [hcomm] at hscaled
    dsimp [B, B']
    exact hscaled.symm
  have hYmod : Nat.ModEq (3 ^ k) Yj (Yi + 3 ^ d * δ) := by
    have hraw := Y_modEq_shift l d u i δ
    have hYj_eq : Yj = 3 ^ (l + d) + u + 3 ^ d * ((i + δ) % 3 ^ l) := by
      dsimp [Yj, jj, n, k]
    have hYi_eq : Yi + 3 ^ d * δ =
        3 ^ (l + d) + u + 3 ^ d * (i + δ) := by
      dsimp [Yi, k]
      ring
    rw [hYj_eq, hYi_eq]
    exact hraw
  let Δ := 2 ^ m * 3 ^ d * δ
  have hYscaled : Nat.ModEq (3 ^ k) (2 ^ m * Yj) (2 ^ m * Yi + Δ) := by
    have h := Nat.ModEq.mul_left (2 ^ m) hYmod
    have hrw : 2 ^ m * (Yi + 3 ^ d * δ) = 2 ^ m * Yi + Δ := by
      dsimp [Δ]; ring
    rw [hrw] at h
    exact h
  have hBmodP : ∀ S, Nat.ModEq (3 ^ k) (3 ^ d * B' + PH S)
      (3 ^ d * B + Δ + PH S) := by
    intro S
    have h := Nat.ModEq.add_right (PH S) hscaleδ
    have hright : 3 ^ d * B + 2 ^ m * 3 ^ d * δ + PH S =
        3 ^ d * B + Δ + PH S := rfl
    rwa [hright] at h
  have hiff : ∀ S, P1 S ↔ P2 S := by
    intro S
    dsimp [P1, P2]
    have hk1 : KK h b + d = k := rfl
    have hk2 : KK j c + d = k := by dsimp [k, l]; rw [hK]
    have hBp := hBmodP S
    constructor
    · intro h1
      have h1' : Nat.ModEq (3 ^ k) (2 ^ m * Yi) (3 ^ d * B + PH S) := by
        simpa [hk1, k, l, Yi] using h1
      have hgoal : Nat.ModEq (3 ^ k) (2 ^ m * Yj) (3 ^ d * B' + PH S) := by
        calc
          2 ^ m * Yj ≡ 2 ^ m * Yi + Δ [MOD 3 ^ k] := hYscaled
          _ ≡ (3 ^ d * B + PH S) + Δ [MOD 3 ^ k] := h1'.add_right Δ
          _ = 3 ^ d * B + Δ + PH S := by ring
          _ ≡ 3 ^ d * B' + PH S [MOD 3 ^ k] := hBp.symm
      simpa [← hk2, B, B'] using hgoal
    · intro h2
      have h2' : Nat.ModEq (3 ^ k) (2 ^ m * Yj) (3 ^ d * B' + PH S) := by
        simpa [hk2, k, l, Yj, jj, n] using h2
      have hchain : Nat.ModEq (3 ^ k) (2 ^ m * Yi + Δ)
          ((3 ^ d * B + PH S) + Δ) := by
        calc
          2 ^ m * Yi + Δ ≡ 2 ^ m * Yj [MOD 3 ^ k] := hYscaled.symm
          _ ≡ 3 ^ d * B' + PH S [MOD 3 ^ k] := h2'
          _ ≡ 3 ^ d * B + Δ + PH S [MOD 3 ^ k] := hBp
          _ = (3 ^ d * B + PH S) + Δ := by ring
      have h1' : Nat.ModEq (3 ^ k) (2 ^ m * Yi) (3 ^ d * B + PH S) :=
        Nat.ModEq.add_right_cancel' Δ hchain
      simpa [← hk1, B] using h1'
  have hfilterEq : base.filter P1 = base.filter P2 := by
    apply Finset.filter_congr
    intro S hS
    exact hiff S
  calc
    CC h b m Yi = (base.filter P1).card := by
      simpa [base, P1, k, l, Yi] using hcf1
    _ = (base.filter P2).card := by rw [hfilterEq]
    _ = CC j c m Yj := by
      have hcf2' : CC j c m Yj = (base.filter P2).card := by
        simpa [base, P2] using hcf2
      exact hcf2'.symm

private lemma PH_block (l a : ℕ) (ha : l - 1 ≤ a) :
    PH (Finset.range (l - 1) ∪ {a}) =
      3 * PH (Finset.range (l - 1)) + 2 ^ a := by
  classical
  let A : Finset ℕ := Finset.range (l - 1)
  have hnotA : a ∉ A := by
    dsimp [A]
    rw [Finset.mem_range]
    omega
  have hdisj : Disjoint A {a} := by
    rw [Finset.disjoint_right]
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact hnotA
  have hsumA : ∑ i ∈ A,
      3 ^ ((A ∪ {a}).filter (fun t => i < t)).card * 2 ^ i =
      ∑ i ∈ A, 3 * (3 ^ (A.filter (fun t => i < t)).card * 2 ^ i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hilt : i < a := by
      have hi' : i < l - 1 := Finset.mem_range.mp hi
      omega
    have hfilt : (A ∪ {a}).filter (fun t => i < t) =
        insert a (A.filter (fun t => i < t)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_insert]
      constructor
      · rintro ⟨ht | rfl, hit⟩
        · exact Or.inr ⟨ht, hit⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨ht, hit⟩)
        · exact ⟨Or.inr rfl, hilt⟩
        · exact ⟨Or.inl ht, hit⟩
    have hnotmem : a ∉ A.filter (fun t => i < t) := by
      intro hmem
      exact hnotA (Finset.mem_filter.mp hmem).1
    rw [hfilt, Finset.card_insert_of_notMem hnotmem, pow_succ]
    ring
  have hsum_single : ∑ i ∈ ({a} : Finset ℕ),
      3 ^ ((A ∪ {a}).filter (fun t => i < t)).card * 2 ^ i = 2 ^ a := by
    rw [Finset.sum_singleton]
    have hfilt_empty : (A ∪ {a}).filter (fun t => a < t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htunion, hlt⟩
      rcases Finset.mem_union.mp htunion with htA | hts
      · have : t < l - 1 := Finset.mem_range.mp htA
        omega
      · rw [Finset.mem_singleton] at hts
        subst hts
        omega
    rw [hfilt_empty, Finset.card_empty, pow_zero, one_mul]
  change ∑ i ∈ A ∪ {a},
      3 ^ ((A ∪ {a}).filter (fun t => i < t)).card * 2 ^ i =
    3 * ∑ i ∈ A, 3 ^ (A.filter (fun t => i < t)).card * 2 ^ i + 2 ^ a
  rw [Finset.sum_union hdisj, hsumA, ← Finset.mul_sum, hsum_single]

private lemma lt_two_mul_three_pow (n : ℕ) : n < 2 * 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpow : 2 * 3 ^ (n + 1) = 3 * (2 * 3 ^ n) := by
      rw [pow_succ]; ring
    have hpos : 0 < 2 * 3 ^ n := by positivity
    omega

private lemma exists_prefix_unit (l h z : ℕ) (hl : 2 ≤ l) (hz : z % 3 ≠ 0)
    (hh : 2 * (2 * 3 ^ (l - 1)) ≤ h) :
    ∃ b : ℕ, b < 2 ^ h ∧ b % 2 = 1 ∧ KK h b = l ∧
      Nat.ModEq (3 ^ l) (Tn h b) z := by
  classical
  let q := 2 * 3 ^ (l - 1)
  let M := 3 ^ l
  let A : Finset ℕ := Finset.range (l - 1)
  let C0 := 3 * PH A
  let C := C0 % M
  let u := (2 ^ h * z + M - C) % M
  have hMpos : 0 < M := Nat.pow_pos (by decide)
  have hC_lt : C < M := Nat.mod_lt _ hMpos
  have hC_le : C ≤ 2 ^ h * z + M := by omega
  have hSC : C + (2 ^ h * z + M - C) = 2 ^ h * z + M := by omega
  have hu_mod : Nat.ModEq M (C0 + u) (2 ^ h * z) := by
    have hC0C : Nat.ModEq M C0 C := by
      dsimp [C]
      exact (Nat.mod_modEq C0 M).symm
    have huS : Nat.ModEq M u (2 ^ h * z + M - C) := by
      dsimp [u]
      exact Nat.mod_modEq _ M
    have h1 : Nat.ModEq M (C0 + u) (C + (2 ^ h * z + M - C)) :=
      hC0C.add huS
    rw [hSC] at h1
    have h2 : Nat.ModEq M (2 ^ h * z + M) (2 ^ h * z) := by
      have := modEq_mul_add_right M 1 (2 ^ h * z)
      simpa [add_comm, mul_one] using this
    exact h1.trans h2
  have h3dvdM : 3 ∣ M := by
    dsimp [M]
    exact dvd_pow_self 3 (by omega)
  have hmod3 : Nat.ModEq 3 (C0 + u) (2 ^ h * z) := hu_mod.of_dvd h3dvdM
  have hC0mod3 : C0 % 3 = 0 := by
    dsimp [C0]
    rw [Nat.mul_mod]
    norm_num
  have hu_mod3 : u % 3 = (2 ^ h * z) % 3 := by
    change (C0 + u) % 3 = (2 ^ h * z) % 3 at hmod3
    rw [Nat.add_mod, hC0mod3, zero_add, Nat.mod_mod] at hmod3
    exact hmod3
  have h2mod : 2 ^ h % 3 = 1 ∨ 2 ^ h % 3 = 2 := by
    have hlt := Nat.mod_lt (2 ^ h) (by decide : 0 < 3)
    have hne := two_pow_mod_three_ne_zero h
    omega
  have hzmod : z % 3 = 1 ∨ z % 3 = 2 := by
    have hlt := Nat.mod_lt z (by decide : 0 < 3)
    omega
  have hprod_ne : (2 ^ h * z) % 3 ≠ 0 := by
    rw [Nat.mul_mod]
    rcases h2mod with h2 | h2 <;> rcases hzmod with hz1 | hz1 <;>
      rw [h2, hz1] <;> decide
  have hu3 : u % 3 ≠ 0 := by
    rw [hu_mod3]
    exact hprod_ne
  have hpow_surj := pow2_surj l u (by omega) hu3
  rcases hpow_surj with ⟨a0, ha0lt, ha0prop⟩
  let a := a0 + q
  have hlq : l - 1 < q := by
    dsimp [q]
    exact lt_two_mul_three_pow (l - 1)
  have ha_ge : l - 1 ≤ a := by
    dsimp [a]
    omega
  have ha_lt_h : a < h := by
    dsimp [a, q] at hh ⊢
    omega
  have ha_mod_q : a % q = a0 := by
    dsimp [a]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt ha0lt]
  have h2a_u : Nat.ModEq (3 ^ l) (2 ^ a) u :=
    (ha0prop a).mpr ha_mod_q
  let S : Finset ℕ := A ∪ {a}
  have hnot_aA : a ∉ A := by
    dsimp [A]
    rw [Finset.mem_range]
    omega
  have hdisj : Disjoint A {a} := by
    rw [Finset.disjoint_right]
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact hnot_aA
  have hScard : S.card = l := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    dsimp [A]
    rw [Finset.card_range]
    omega
  have hSsub : S ⊆ Finset.range h := by
    intro i hi
    rw [Finset.mem_range]
    dsimp [S, A] at hi
    rcases Finset.mem_union.mp hi with hiA | his
    · have : i < l - 1 := Finset.mem_range.mp hiA
      omega
    · rw [Finset.mem_singleton] at his
      subst his
      exact ha_lt_h
  have hmemimage : S ∈ (II h).image (WW h) := by
    dsimp [II]
    rw [return_word_image h, Finset.mem_powerset]
    exact hSsub
  rcases Finset.mem_image.mp hmemimage with ⟨x, hxII, hxW⟩
  have hxIco := Finset.mem_Ico.mp hxII
  let b := x - 2 ^ h
  have hx_eq : x = 2 ^ h + b := by
    dsimp [b]
    omega
  have hb_lt : b < 2 ^ h := by
    dsimp [b]
    omega
  have hbadd : b + 2 ^ h * 1 = x := by omega
  have hWb : WW h b = S := by
    have hsw := shift_WW h b 1 h le_rfl
    rw [hbadd, hxW] at hsw
    exact hsw.symm
  have hKb : KK h b = l := by
    unfold KK
    rw [hWb, hScard]
  have h0A : 0 ∈ A := by
    dsimp [A]
    rw [Finset.mem_range]
    omega
  have h0W : 0 ∈ WW h b := by
    rw [hWb]
    exact Finset.mem_union_left _ h0A
  have hbodd : b % 2 = 1 := by
    have hmem := (Finset.mem_filter.mp h0W).2
    simpa [Tn] using hmem
  have hSph : PH S = C0 + 2 ^ a := by
    dsimp [S, C0, A]
    exact PH_block l a ha_ge
  have hWcard : (WW h x).card = l := by
    rw [hxW, hScard]
  have haff := Tn_affine h x
  rw [hWcard] at haff
  have hTx_aff : Nat.ModEq M (2 ^ h * Tn h x) (PH S) := by
    dsimp [M]
    rw [haff, hxW]
    exact modEq_mul_add_right (3 ^ l) x (PH S)
  have hshiftTn := shift_Tn h b 1
  rw [hbadd, hKb] at hshiftTn
  have hTx_b : Nat.ModEq M (Tn h x) (Tn h b) := by
    dsimp [M]
    rw [hshiftTn]
    have := modEq_mul_add_right (3 ^ l) 1 (Tn h b)
    simpa [add_comm, mul_one] using this
  have hTx_b_mul : Nat.ModEq M (2 ^ h * Tn h x) (2 ^ h * Tn h b) :=
    Nat.ModEq.mul_left (2 ^ h) hTx_b
  have hTnb_PH : Nat.ModEq M (2 ^ h * Tn h b) (PH S) :=
    hTx_b_mul.symm.trans hTx_aff
  have hPHeq : Nat.ModEq M (PH S) (C0 + 2 ^ a) := by
    rw [hSph]
  have hC0shift : Nat.ModEq M (C0 + 2 ^ a) (C0 + u) :=
    Nat.ModEq.add_left C0 h2a_u
  have hfinal_mul : Nat.ModEq M (2 ^ h * Tn h b) (2 ^ h * z) :=
    hTnb_PH.trans (hPHeq.trans (hC0shift.trans hu_mod))
  have hcop : Nat.Coprime M (2 ^ h) := by
    dsimp [M]
    exact (by decide : Nat.Coprime 3 2).pow l h
  have hTnb_z : Nat.ModEq (3 ^ l) (Tn h b) z := by
    have hc := Nat.ModEq.cancel_left_of_coprime (by simpa [Nat.Coprime] using hcop) hfinal_mul
    simpa [M] using hc
  exact ⟨b, hb_lt, hbodd, hKb, hTnb_z⟩

private lemma part2 (l m : ℕ) (hl : 2 ≤ l) :
    ∃ N : ℕ, ∀ h : ℕ, N ≤ h → ∀ δ : ℕ,
      ∃ b c : ℕ, b < 2 ^ h ∧ c < 2 ^ h ∧ b % 2 = 1 ∧ c % 2 = 1 ∧
        KK h b = l ∧ KK h c = l ∧
        Nat.ModEq (3 ^ l) (2 ^ m * δ + Tn h b) (Tn h c) := by
  classical
  refine ⟨2 * (2 * 3 ^ (l - 1)), ?_⟩
  intro h hh δ
  have h3dvd : 3 ∣ 3 ^ l := dvd_pow_self 3 (by omega)
  let s := (2 ^ m * δ) % 3
  have hslt : s < 3 := Nat.mod_lt _ (by decide)
  let z1 := if s = 2 then 2 else 1
  have hz1small : z1 < 3 := by
    dsimp [z1]
    split_ifs <;> omega
  have hz1lt : z1 < 3 ^ l := by
    have h9 : 9 ≤ 3 ^ l := by
      have hp := Nat.pow_le_pow_right (by decide : 0 < 3) hl
      norm_num at hp
      exact hp
    omega
  have hz1mod3 : z1 % 3 ≠ 0 := by
    dsimp [z1]
    split_ifs <;> decide
  have hsum_mod3 : (z1 + s) % 3 ≠ 0 := by
    by_cases hs2 : s = 2
    · dsimp [z1]
      rw [if_pos hs2, hs2]
      norm_num
    · have hs01 : s = 0 ∨ s = 1 := by omega
      dsimp [z1]
      rw [if_neg hs2]
      rcases hs01 with hs0 | hs1
      · rw [hs0]; norm_num
      · rw [hs1]; norm_num
  let z2 := (z1 + 2 ^ m * δ) % 3 ^ l
  have hz2lt : z2 < 3 ^ l := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hz2mod3 : z2 % 3 ≠ 0 := by
    dsimp [z2]
    rw [Nat.mod_mod_of_dvd _ h3dvd]
    rw [Nat.add_mod]
    change (z1 % 3 + s) % 3 ≠ 0
    rw [Nat.mod_eq_of_lt hz1small]
    exact hsum_mod3
  rcases exists_prefix_unit l h z1 hl hz1mod3 hh with
    ⟨b, hb1, hbodd, hKb, hbmod⟩
  rcases exists_prefix_unit l h z2 hl hz2mod3 hh with
    ⟨c, hc1, hcodd, hKc, hcmod⟩
  refine ⟨b, c, hb1, hc1, hbodd, hcodd, hKb, hKc, ?_⟩
  have hz2eq : Nat.ModEq (3 ^ l) z2 (z1 + 2 ^ m * δ) := by
    dsimp [z2]
    exact Nat.mod_modEq (z1 + 2 ^ m * δ) (3 ^ l)
  calc
    2 ^ m * δ + Tn h b ≡ 2 ^ m * δ + z1 [MOD 3 ^ l] :=
      Nat.ModEq.add_left (2 ^ m * δ) hbmod
    _ = z1 + 2 ^ m * δ := by ring
    _ ≡ z2 [MOD 3 ^ l] := hz2eq.symm
    _ ≡ Tn h c [MOD 3 ^ l] := hcmod.symm

end CensusLiftAux

open CensusLiftAux

theorem Conjectures.Collatz.CensusLiftProfile : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let C : ℕ → ℕ → ℕ → ℕ → ℕ := fun h b m y => ((I (h + m)).filter (fun x => x % (2 ^ h) = b ∧ Tn (h + m) x = y)).card; ((∀ h b j c d m u : ℕ, b < 2 ^ h → c < 2 ^ j → K h b = K j c → 0 < d → u < 3 ^ d → u % 3 ≠ 0 → (let l := K h b; let n := 3 ^ l; let Y : ℕ → ℕ := fun i => 3 ^ (l + d) + u + 3 ^ d * i; (∀ δ : ℕ, Nat.ModEq n (2 ^ m * δ + Tn h b) (Tn j c) → ∀ i : ℕ, i < n → C h b m (Y i) = C j c m (Y ((i + δ) % n))) ∧ (∑ i ∈ Finset.range n, C h b m (Y i)) = C 0 0 m (3 ^ d + u))) ∧ (∀ l m : ℕ, 2 ≤ l → ∃ N : ℕ, ∀ h : ℕ, N ≤ h → ∀ δ : ℕ, ∃ b c : ℕ, b < 2 ^ h ∧ c < 2 ^ h ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ K h b = l ∧ K h c = l ∧ Nat.ModEq (3 ^ l) (2 ^ m * δ + Tn h b) (Tn h c))))) := by
  classical
  dsimp only
  change (∀ h b j c d m u : ℕ, b < 2 ^ h → c < 2 ^ j → KK h b = KK j c →
      0 < d → u < 3 ^ d → u % 3 ≠ 0 →
      (let l := KK h b; let n := 3 ^ l;
        let Y : ℕ → ℕ := fun i => 3 ^ (l + d) + u + 3 ^ d * i;
        (∀ δ : ℕ, Nat.ModEq n (2 ^ m * δ + Tn h b) (Tn j c) → ∀ i : ℕ, i < n →
          CC h b m (Y i) = CC j c m (Y ((i + δ) % n))) ∧
        (∑ i ∈ Finset.range n, CC h b m (Y i)) = CC 0 0 m (3 ^ d + u))) ∧
    (∀ l m : ℕ, 2 ≤ l → ∃ N : ℕ, ∀ h : ℕ, N ≤ h → ∀ δ : ℕ,
      ∃ b c : ℕ, b < 2 ^ h ∧ c < 2 ^ h ∧ b % 2 = 1 ∧ c % 2 = 1 ∧
        KK h b = l ∧ KK h c = l ∧
        Nat.ModEq (3 ^ l) (2 ^ m * δ + Tn h b) (Tn h c))
  constructor
  · intro h b j c d m u hb hc hK hd hu hu3
    constructor
    · intro δ hδ i hi
      exact part1_pointwise h b j c d m u δ i hb hc hK hd hu hu3 hδ hi
    · exact sum_identity h b d m u hb hd hu hu3
  · intro l m hl
    exact part2 l m hl
