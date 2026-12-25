import Mathlib

private noncomputable def distZDef (x : ℝ) : ℝ := |x - (round x : ℝ)|

private noncomputable def phiDef (b : ℕ) (x : ℝ) : ℝ :=
  if distZDef x = 0 then (b : ℝ) else min (b : ℝ) (1 / (2 * distZDef x))

private noncomputable def harmDef (n : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ)

private def carryCountDef (b Nj a0 v w : ℕ) : ℕ :=
  ((Finset.range b).filter (fun d =>
    d ≠ a0 ∧ d + v ≤ Nj + b * w ∧ Nj + b * w < d + v + b ∧ Nj + b * w - v - d ≠ a0)).card

private def AllowedDef (b a0 n : ℕ) : Prop :=
  ∀ k : ℕ, b ^ k ≤ n → (n / b ^ k) % b ≠ a0

private noncomputable def failCountDef (b a0 j : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico 1 (b ^ j)).filter (fun T =>
    ¬ ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ AllowedDef b a0 u ∧ AllowedDef b a0 v ∧ u + v = T)).card

private lemma distZ_nonneg (x : ℝ) : 0 ≤ distZDef x := abs_nonneg _

private lemma distZ_add_int (x : ℝ) (k : ℤ) : distZDef (x + (k : ℝ)) = distZDef x := by
  dsimp only [distZDef]
  rw [round_add_intCast]
  push_cast
  congr 1
  ring

private lemma distZ_neg (x : ℝ) : distZDef (-x) = distZDef x := by
  have hle := abs_sub_round x
  dsimp only [distZDef]
  have h1 : |-x - (round (-x) : ℝ)| ≤ |x - (round x : ℝ)| := by
    have hmin : ∀ z : ℤ, |-x - (round (-x) : ℝ)| ≤ |-x - (z : ℝ)| := by
      intro z
      have hr := abs_sub_round (-x)
      by_contra hlt
      push Not at hlt
      have hne : round (-x) ≠ z := by intro heq; subst heq; linarith
      have hdist : (1 : ℝ) ≤ |(round (-x) : ℝ) - (z : ℝ)| := by
        have : (1 : ℤ) ≤ |round (-x) - z| := Int.one_le_abs (sub_ne_zero.mpr hne)
        exact_mod_cast this
      have htri : |(round (-x) : ℝ) - (z : ℝ)| ≤ |-x - (round (-x) : ℝ)| + |-x - (z : ℝ)| := by
        calc
          |(round (-x) : ℝ) - (z : ℝ)| = |(-x - (z : ℝ)) - (-x - (round (-x) : ℝ))| := by
            congr 1; ring
          _ ≤ |-x - (z : ℝ)| + |-x - (round (-x) : ℝ)| := abs_sub _ _
          _ = _ := by ring
      linarith
    have hround_neg : ∀ z : ℤ, |-x - (z : ℝ)| = |x - ((-z : ℤ) : ℝ)| := fun z => by
      push_cast; rw [← abs_neg]; congr 1; ring
    exact (hmin (-round x)).trans_eq (by rw [hround_neg (-round x), neg_neg])
  exact le_antisymm h1 (by
    have h2 : ∀ z : ℤ, |-x - (round (-x) : ℝ)| ≤ |-x - (z : ℝ)| := by
      intro z
      have hmin : ∀ y : ℝ, ∀ w : ℤ, |y - (round y : ℝ)| ≤ |y - (w : ℝ)| := fun y w => by
        have hr := abs_sub_round y
        by_contra hlt
        push Not at hlt
        have hne : round y ≠ w := by intro heq; subst heq; linarith
        have hdist : (1 : ℝ) ≤ |(round y : ℝ) - (w : ℝ)| := by
          have : (1 : ℤ) ≤ |round y - w| := Int.one_le_abs (sub_ne_zero.mpr hne)
          exact_mod_cast this
        have htri : |(round y : ℝ) - (w : ℝ)| ≤ |y - (round y : ℝ)| + |y - (w : ℝ)| := by
          calc
            |(round y : ℝ) - (w : ℝ)| = |(y - (w : ℝ)) - (y - (round y : ℝ))| := by
              congr 1; ring
            _ ≤ |y - (w : ℝ)| + |y - (round y : ℝ)| := abs_sub _ _
            _ = _ := by ring
        linarith
      exact hmin (-x) z
    have h3 : |x - (round x : ℝ)| ≤ |x - ((-round (-x) : ℤ) : ℝ)| := by
      have hmin : ∀ y : ℝ, ∀ w : ℤ, |y - (round y : ℝ)| ≤ |y - (w : ℝ)| := fun y w => by
        have hr := abs_sub_round y
        by_contra hlt
        push Not at hlt
        have hne : round y ≠ w := by intro heq; subst heq; linarith
        have hdist : (1 : ℝ) ≤ |(round y : ℝ) - (w : ℝ)| := by
          have : (1 : ℤ) ≤ |round y - w| := Int.one_le_abs (sub_ne_zero.mpr hne)
          exact_mod_cast this
        have htri : |(round y : ℝ) - (w : ℝ)| ≤ |y - (round y : ℝ)| + |y - (w : ℝ)| := by
          calc
            |(round y : ℝ) - (w : ℝ)| = |(y - (w : ℝ)) - (y - (round y : ℝ))| := by
              congr 1; ring
            _ ≤ |y - (w : ℝ)| + |y - (round y : ℝ)| := abs_sub _ _
            _ = _ := by ring
        linarith
      exact hmin x (-round (-x))
    have heq : |x - ((-round (-x) : ℤ) : ℝ)| = |-x - (round (-x) : ℝ)| := by
      push_cast; rw [← abs_neg]; congr 1; ring
    linarith)

private lemma distZ_le_abs_sub_int (x : ℝ) (z : ℤ) : distZDef x ≤ |x - (z : ℝ)| := by
  dsimp only [distZDef]
  have hr := abs_sub_round x
  by_contra hlt
  push Not at hlt
  have hne : round x ≠ z := by intro heq; subst heq; linarith
  have hdist : (1 : ℝ) ≤ |(round x : ℝ) - (z : ℝ)| := by
    have : (1 : ℤ) ≤ |round x - z| := Int.one_le_abs (sub_ne_zero.mpr hne)
    exact_mod_cast this
  have htri : |(round x : ℝ) - (z : ℝ)| ≤ |x - (round x : ℝ)| + |x - (z : ℝ)| := by
    calc
      |(round x : ℝ) - (z : ℝ)| = |(x - (z : ℝ)) - (x - (round x : ℝ))| := by
        congr 1; ring
      _ ≤ |x - (z : ℝ)| + |x - (round x : ℝ)| := abs_sub _ _
      _ = _ := by ring
  linarith

private lemma distZ_eq_of_mem_Icc_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    distZDef x = x := by
  apply le_antisymm
  · have := distZ_le_abs_sub_int x 0
    simp only [Int.cast_zero, sub_zero, abs_of_nonneg h0] at this
    exact this
  · dsimp only [distZDef]
    have hr := abs_sub_round x
    have hlo : -1 < (round x : ℝ) := by
      have := (abs_le.mp hr).2; linarith
    have hhi : (round x : ℝ) ≤ 1 := by
      have := (abs_le.mp hr).1; linarith
    have hlo' : (-1 : ℤ) < round x := by exact_mod_cast hlo
    have hhi' : round x ≤ (1 : ℤ) := by exact_mod_cast hhi
    by_cases hpos : round x = 1
    · have hx : x = 1 / 2 := by
        have := (abs_le.mp hr).1
        rw [hpos] at this; push_cast at this; linarith
      rw [hpos, hx]; norm_num
    · have hz : round x = 0 := by omega
      rw [hz]
      simp only [Int.cast_zero, sub_zero, abs_of_nonneg h0]
      exact le_rfl

private lemma distZ_eq_sub_of_mem_Icc_half {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1) :
    distZDef x = 1 - x := by
  have h := distZ_eq_of_mem_Icc_half (x := 1 - x) (by linarith) (by linarith)
  have hsym : distZDef (1 - x) = distZDef x := by
    calc
      distZDef (1 - x) = distZDef (-x + (1 : ℤ)) := by push_cast; ring_nf
      _ = distZDef (-x) := distZ_add_int (-x) 1
      _ = distZDef x := distZ_neg x
  rw [hsym] at h
  exact h

private lemma distZ_ge_of_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    min x (1 - x) ≤ distZDef x := by
  by_cases hhalf : x ≤ 1 / 2
  · have h := distZ_le_abs_sub_int x 0
    have hmin : min x (1 - x) = x := min_eq_left (by linarith)
    rw [hmin]
    dsimp only [distZDef]
    have hr := abs_sub_round x
    by_cases hpos : round x ≤ 0
    · have : (round x : ℝ) ≤ 0 := by exact_mod_cast hpos
      have : x - (round x : ℝ) ≥ x := by linarith
      exact this.trans (le_abs_self _)
    · have hge1 : (1 : ℝ) ≤ (round x : ℝ) := by
        have : (1 : ℤ) ≤ round x := by omega
        exact_mod_cast this
      have : (round x : ℝ) - x ≥ 1 - x := by linarith
      have : x ≤ 1 - x := by linarith
      linarith [neg_le_abs (x - (round x : ℝ))]
  · have hmin : min x (1 - x) = 1 - x := min_eq_right (by linarith)
    rw [hmin]
    dsimp only [distZDef]
    have hr := abs_sub_round x
    by_cases hle0 : round x ≤ 0
    · have : (round x : ℝ) ≤ 0 := by exact_mod_cast hle0
      have : x - (round x : ℝ) ≥ x := by linarith
      have : 1 - x ≤ x := by linarith
      linarith [le_abs_self (x - (round x : ℝ))]
    · have hge1 : (1 : ℝ) ≤ (round x : ℝ) := by
        have : (1 : ℤ) ≤ round x := by omega
        exact_mod_cast this
      have : (round x : ℝ) - x ≥ 1 - x := by linarith
      linarith [neg_le_abs (x - (round x : ℝ))]

private lemma phi_add_int (b : ℕ) (x : ℝ) (k : ℤ) :
    phiDef b (x + (k : ℝ)) = phiDef b x := by
  simp only [phiDef, distZ_add_int]

private lemma phi_neg (b : ℕ) (x : ℝ) : phiDef b (-x) = phiDef b x := by
  simp only [phiDef, distZ_neg]

private lemma phi_one_sub (b : ℕ) (x : ℝ) : phiDef b (1 - x) = phiDef b x := by
  calc
    phiDef b (1 - x) = phiDef b (-x + (1 : ℤ)) := by push_cast; ring_nf
    _ = phiDef b (-x) := phi_add_int b (-x) 1
    _ = phiDef b x := phi_neg b x

private lemma phi_le_b (b : ℕ) (x : ℝ) : phiDef b x ≤ (b : ℝ) := by
  dsimp only [phiDef]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private lemma phi_le_inv_two_dist {b : ℕ} {x d : ℝ} (hd : 0 < d) (hge : d ≤ distZDef x) :
    phiDef b x ≤ 1 / (2 * d) := by
  dsimp only [phiDef]
  have hne : distZDef x ≠ 0 := by linarith
  rw [if_neg hne]
  exact (min_le_right _ _).trans (one_div_le_one_div_of_le (by linarith) (by linarith))

private lemma part1_unit (b : ℕ) (hb : 2 ≤ b) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ∑ m ∈ Finset.range b, phiDef b ((t + (m : ℝ)) / (b : ℝ)) ≤ (b : ℝ) * (1 + harmDef (b - 1)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hsum_eq : ∑ m ∈ Finset.range b, phiDef b ((t + (m : ℝ)) / (b : ℝ)) =
      phiDef b (t / (b : ℝ)) + phiDef b ((t + ((b - 1 : ℕ) : ℝ)) / (b : ℝ)) +
      ∑ m ∈ Finset.Icc 1 (b - 2), phiDef b ((t + (m : ℝ)) / (b : ℝ)) := by
    have hsplit1 : ∑ m ∈ Finset.range b, phiDef b ((t + (m : ℝ)) / (b : ℝ)) =
        phiDef b ((t + (0 : ℝ)) / (b : ℝ)) +
        ∑ m ∈ Finset.Icc 1 (b - 1), phiDef b ((t + (m : ℝ)) / (b : ℝ)) := by
      rw [← Finset.add_sum_erase (Finset.range b) _ (show 0 ∈ Finset.range b from Finset.mem_range.mpr (by omega))]
      congr 1
      · congr 1
        ext m
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
        omega
    have hsplit2 : ∑ m ∈ Finset.Icc 1 (b - 1), phiDef b ((t + (m : ℝ)) / (b : ℝ)) =
        phiDef b ((t + ((b - 1 : ℕ) : ℝ)) / (b : ℝ)) +
        ∑ m ∈ Finset.Icc 1 (b - 2), phiDef b ((t + (m : ℝ)) / (b : ℝ)) := by
      rw [← Finset.add_sum_erase (Finset.Icc 1 (b - 1)) _
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
      congr 1
      congr 1
      ext m
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [hsplit1, hsplit2]
    simp [add_assoc]
  rw [hsum_eq]
  have h0_le : phiDef b (t / (b : ℝ)) ≤ (b : ℝ) := phi_le_b b _
  have hlast_le : phiDef b ((t + ((b - 1 : ℕ) : ℝ)) / (b : ℝ)) ≤ (b : ℝ) := phi_le_b b _
  let idx : ℕ → ℕ := fun m => if 2 * m < b then 2 * m else 2 * (b - 1 - m) + 1
  have hmid_le : ∀ m ∈ Finset.Icc 1 (b - 2),
      phiDef b ((t + (m : ℝ)) / (b : ℝ)) ≤ (b : ℝ) / (idx m : ℝ) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
    have hx0 : 0 ≤ (t + (m : ℝ)) / (b : ℝ) := by positivity
    have hx1 : (t + (m : ℝ)) / (b : ℝ) ≤ 1 := by
      rw [div_le_one hb_pos]
      have : (m : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ b)
      linarith
    have hge_min := distZ_ge_of_mem_Icc hx0 hx1
    by_cases hlt : 2 * m < b
    · have hidx : idx m = 2 * m := if_pos hlt
      rw [hidx]
      have hmin_ge : (m : ℝ) / (b : ℝ) ≤ min ((t + (m : ℝ)) / (b : ℝ)) (1 - (t + (m : ℝ)) / (b : ℝ)) := by
        refine le_min ?_ ?_
        · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hb_pos)
        · have : (2 * m : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 ≤ b)
          rw [show 1 - (t + (m : ℝ)) / (b : ℝ) = ((b : ℝ) - t - (m : ℝ)) / (b : ℝ) by field_simp; ring]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hb_pos)
      have hle := phi_le_inv_two_dist (b := b) (d := (m : ℝ) / (b : ℝ))
        (by exact div_pos (by exact_mod_cast (by omega : 0 < m)) hb_pos) (hmin_ge.trans hge_min)
      calc
        phiDef b ((t + (m : ℝ)) / (b : ℝ)) ≤ 1 / (2 * ((m : ℝ) / (b : ℝ))) := hle
        _ = (b : ℝ) / ((2 * m : ℕ) : ℝ) := by
          push_cast; field_simp
    · have hidx : idx m = 2 * (b - 1 - m) + 1 := if_neg hlt
      rw [hidx]
      set r : ℕ := b - 1 - m
      have hr1 : 1 ≤ r := by omega
      have hmin_ge : ((r : ℝ) + 1 / 2) / (b : ℝ) ≤
          min ((t + (m : ℝ)) / (b : ℝ)) (1 - (t + (m : ℝ)) / (b : ℝ)) := by
        have hmr : (m : ℝ) = (b : ℝ) - 1 - (r : ℝ) := by
          have : m + 1 + r = b := by omega
          have h' : (m : ℝ) + 1 + (r : ℝ) = (b : ℝ) := by exact_mod_cast this
          linarith
        refine le_min ?_ ?_
        · have : (b : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast (by omega : b ≤ 2 * m)
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hb_pos)
        · rw [show 1 - (t + (m : ℝ)) / (b : ℝ) = ((b : ℝ) - t - (m : ℝ)) / (b : ℝ) by field_simp; ring]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hb_pos)
      have hle := phi_le_inv_two_dist (b := b) (d := ((r : ℝ) + 1 / 2) / (b : ℝ))
        (by positivity) (hmin_ge.trans hge_min)
      calc
        phiDef b ((t + (m : ℝ)) / (b : ℝ)) ≤ 1 / (2 * (((r : ℝ) + 1 / 2) / (b : ℝ))) := hle
        _ = (b : ℝ) / ((2 * r + 1 : ℕ) : ℝ) := by
          push_cast; field_simp
  have hidx_mem : ∀ m ∈ Finset.Icc 1 (b - 2), idx m ∈ Finset.Icc 2 (b - 1) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm2⟩
    dsimp only [idx]
    split_ifs with hlt <;> simp only [Finset.mem_Icc] <;> omega
  have hidx_inj : Set.InjOn idx (Finset.Icc 1 (b - 2) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    dsimp only [idx] at heq
    split_ifs at heq <;> omega
  have hsum_mid : ∑ m ∈ Finset.Icc 1 (b - 2), phiDef b ((t + (m : ℝ)) / (b : ℝ)) ≤
      ∑ j ∈ Finset.Icc 2 (b - 1), (b : ℝ) / (j : ℝ) := by
    calc
      ∑ m ∈ Finset.Icc 1 (b - 2), phiDef b ((t + (m : ℝ)) / (b : ℝ))
          ≤ ∑ m ∈ Finset.Icc 1 (b - 2), (b : ℝ) / (idx m : ℝ) := Finset.sum_le_sum hmid_le
      _ = ∑ j ∈ (Finset.Icc 1 (b - 2)).image idx, (b : ℝ) / (j : ℝ) := by
          rw [Finset.sum_image hidx_inj]
      _ ≤ ∑ j ∈ Finset.Icc 2 (b - 1), (b : ℝ) / (j : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
          exact hidx_mem m hm
  have hharm_eq : (b : ℝ) * (1 + harmDef (b - 1)) =
      (b : ℝ) + (b : ℝ) + ∑ j ∈ Finset.Icc 2 (b - 1), (b : ℝ) / (j : ℝ) := by
    have hsplit : harmDef (b - 1) = 1 + ∑ j ∈ Finset.Icc 2 (b - 1), (1 : ℝ) / (j : ℝ) := by
      dsimp only [harmDef]
      rw [← Finset.add_sum_erase (Finset.Icc 1 (b - 1)) _
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
      congr 1
      · norm_num
      · congr 1
        ext j
        simp only [Finset.mem_erase, Finset.mem_Icc]
        omega
    rw [hsplit]
    have hmul : (b : ℝ) * ∑ j ∈ Finset.Icc 2 (b - 1), (1 : ℝ) / (j : ℝ) =
        ∑ j ∈ Finset.Icc 2 (b - 1), (b : ℝ) / (j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  rw [hharm_eq]
  linarith

private lemma part1_core (b : ℕ) (hb : 2 ≤ b) (t : ℝ) :
    (1 / (b : ℝ)) * ∑ m ∈ Finset.range b, phiDef b ((t + (m : ℝ)) / (b : ℝ)) ≤ 1 + harmDef (b - 1) ∧
    (1 / (b : ℝ)) * ∑ m ∈ Finset.range b, (phiDef b ((t + (m : ℝ)) / (b : ℝ)) + 1) ≤ 2 + harmDef (b - 1) ∧
    (1 / (b : ℝ)) * ∑ m ∈ Finset.range b, (2 * phiDef b ((t + (m : ℝ)) / (b : ℝ)) + 4) ≤ 6 + 2 * harmDef (b - 1) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set t0 : ℝ := t - (⌊t⌋ : ℝ)
  have ht0_nn : 0 ≤ t0 := sub_nonneg.mpr (Int.floor_le t)
  have ht0_lt1 : t0 < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
  have hshift : ∑ m ∈ Finset.range b, phiDef b ((t + (m : ℝ)) / (b : ℝ)) =
      ∑ m ∈ Finset.range b, phiDef b ((t0 + (m : ℝ)) / (b : ℝ)) := by
    have hbij : ∑ m ∈ Finset.range b, phiDef b ((t0 + ((m + (⌊t⌋ : ℤ)) : ℝ)) / (b : ℝ)) =
        ∑ m ∈ Finset.range b, phiDef b ((t0 + (m : ℝ)) / (b : ℝ)) := by
      set r0 : ℤ := ⌊t⌋ % (b : ℤ)
      have hr0_nn : 0 ≤ r0 := Int.emod_nonneg _ (by exact_mod_cast (by omega : b ≠ 0))
      have hr0_lt : r0 < (b : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast (by omega : 0 < b))
      set q0 : ℤ := ⌊t⌋ / (b : ℤ)
      have hdecomp : ⌊t⌋ = (b : ℤ) * q0 + r0 := (Int.mul_ediv_add_emod ⌊t⌋ (b : ℤ)).symm
      have hstep1 : ∀ m ∈ Finset.range b,
          phiDef b ((t0 + ((m + (⌊t⌋ : ℤ)) : ℝ)) / (b : ℝ)) =
          phiDef b ((t0 + ((((m : ℤ) + r0) % (b : ℤ) : ℤ) : ℝ)) / (b : ℝ)) := by
        intro m _
        set rem : ℤ := ((m : ℤ) + r0) % (b : ℤ)
        set k : ℤ := q0 + ((m : ℤ) + r0) / (b : ℤ)
        have harg : (t0 + ((m + (⌊t⌋ : ℤ)) : ℝ)) / (b : ℝ) =
            (t0 + (rem : ℝ)) / (b : ℝ) + (k : ℝ) := by
          have hnum : (m : ℤ) + ⌊t⌋ = (b : ℤ) * k + rem := by
            have := Int.mul_ediv_add_emod ((m : ℤ) + r0) (b : ℤ)
            dsimp only [k, rem]
            linarith
          have hnumR : (m : ℝ) + (⌊t⌋ : ℝ) = (b : ℝ) * (k : ℝ) + (rem : ℝ) := by
            have := congr_arg (fun z : ℤ => (z : ℝ)) hnum
            push_cast at this
            exact this
          field_simp
          linarith
        rw [harg, phi_add_int]
      rw [Finset.sum_congr rfl hstep1]
      refine Finset.sum_bij (fun m _ => (((m : ℤ) + r0) % (b : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro m _
        rw [Finset.mem_range]
        have hnn : 0 ≤ ((m : ℤ) + r0) % (b : ℤ) :=
          Int.emod_nonneg _ (by exact_mod_cast (by omega : b ≠ 0))
        have hlt : ((m : ℤ) + r0) % (b : ℤ) < (b : ℤ) :=
          Int.emod_lt_of_pos _ (by exact_mod_cast (by omega : 0 < b))
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_range] at hm₁ hm₂
        have hnn₁ : 0 ≤ ((m₁ : ℤ) + r0) % (b : ℤ) :=
          Int.emod_nonneg _ (by exact_mod_cast (by omega : b ≠ 0))
        have hnn₂ : 0 ≤ ((m₂ : ℤ) + r0) % (b : ℤ) :=
          Int.emod_nonneg _ (by exact_mod_cast (by omega : b ≠ 0))
        have heqZ : ((m₁ : ℤ) + r0) % (b : ℤ) = ((m₂ : ℤ) + r0) % (b : ℤ) := by omega
        have hdvd : (b : ℤ) ∣ ((m₁ : ℤ) - (m₂ : ℤ)) := by
          have := (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp heqZ
          have hsub : (m₁ : ℤ) + r0 - ((m₂ : ℤ) + r0) = (m₁ : ℤ) - (m₂ : ℤ) := by ring
          rw [hsub] at this
          exact Int.dvd_of_emod_eq_zero this
        rcases hdvd with ⟨c, hc⟩
        have hlt1 : (m₁ : ℤ) - (m₂ : ℤ) < (b : ℤ) := by omega
        have hgt1 : -(b : ℤ) < (m₁ : ℤ) - (m₂ : ℤ) := by omega
        have hc0 : c = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hneg | hpos
          · have : (b : ℤ) * c ≤ -(b : ℤ) := by nlinarith
            linarith
          · have : (b : ℤ) ≤ (b : ℤ) * c := by nlinarith
            linarith
        rw [hc0, mul_zero] at hc
        omega
      · intro y hy
        rw [Finset.mem_range] at hy
        set x : ℤ := ((y : ℤ) - r0) % (b : ℤ)
        have hnn : 0 ≤ x := Int.emod_nonneg _ (by exact_mod_cast (by omega : b ≠ 0))
        have hlt : x < (b : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast (by omega : 0 < b))
        refine ⟨x.toNat, Finset.mem_range.mpr (by omega), ?_⟩
        have hx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hnn
        rw [hx]
        have hmod : (x + r0) % (b : ℤ) = (y : ℤ) := by
          dsimp only [x]
          rw [Int.emod_add_emod]
          have : (y : ℤ) - r0 + r0 = (y : ℤ) := by ring
          rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hmod]
        omega
      · intro m _
        have hnn : 0 ≤ ((m : ℤ) + r0) % (b : ℤ) :=
          Int.emod_nonneg _ (by exact_mod_cast (by omega : b ≠ 0))
        congr 3
        have htn : ((((m : ℤ) + r0) % (b : ℤ)).toNat : ℤ) = ((m : ℤ) + r0) % (b : ℤ) :=
          Int.toNat_of_nonneg hnn
        have := congr_arg (fun z : ℤ => (z : ℝ)) htn.symm
        push_cast at this
        exact this
    have heq_t : ∑ m ∈ Finset.range b, phiDef b ((t + (m : ℝ)) / (b : ℝ)) =
        ∑ m ∈ Finset.range b, phiDef b ((t0 + ((m + (⌊t⌋ : ℤ)) : ℝ)) / (b : ℝ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1; dsimp only [t0]; ring
    rw [heq_t, hbij]
  have hsum_le : ∑ m ∈ Finset.range b, phiDef b ((t + (m : ℝ)) / (b : ℝ)) ≤
      (b : ℝ) * (1 + harmDef (b - 1)) := by
    rw [hshift]
    by_cases hhalf : t0 ≤ 1 / 2
    · exact part1_unit b hb t0 ht0_nn hhalf
    · have hrev : ∑ m ∈ Finset.range b, phiDef b ((t0 + (m : ℝ)) / (b : ℝ)) =
          ∑ m ∈ Finset.range b, phiDef b (((1 - t0) + (m : ℝ)) / (b : ℝ)) := by
        refine Finset.sum_bij (fun m _ => b - 1 - m) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
        · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_range] at hm₁ hm₂; omega
        · intro y hy; rw [Finset.mem_range] at hy; exact ⟨b - 1 - y, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m hm
          rw [Finset.mem_range] at hm
          rw [← phi_one_sub b ((t0 + (m : ℝ)) / (b : ℝ))]
          congr 1
          have hmcast : ((b - 1 - m : ℕ) : ℝ) = (b : ℝ) - 1 - (m : ℝ) := by
            have : (b - 1 - m) + 1 + m = b := by omega
            have h' : ((b - 1 - m : ℕ) : ℝ) + 1 + (m : ℝ) = (b : ℝ) := by exact_mod_cast this
            linarith
          rw [hmcast]
          field_simp
          ring
      rw [hrev]
      exact part1_unit b hb (1 - t0) (by linarith) (by linarith)
  have h1 : (1 / (b : ℝ)) * ∑ m ∈ Finset.range b, phiDef b ((t + (m : ℝ)) / (b : ℝ)) ≤
      1 + harmDef (b - 1) := by
    have := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
    field_simp at this ⊢
    linarith
  have h2 : (1 / (b : ℝ)) * ∑ m ∈ Finset.range b, (phiDef b ((t + (m : ℝ)) / (b : ℝ)) + 1) ≤
      2 + harmDef (b - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_add]
    have hb1 : (1 / (b : ℝ)) * (b : ℝ) = 1 := by field_simp
    rw [hb1]
    linarith
  have h3 : (1 / (b : ℝ)) * ∑ m ∈ Finset.range b, (2 * phiDef b ((t + (m : ℝ)) / (b : ℝ)) + 4) ≤
      6 + 2 * harmDef (b - 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
    have hb4 : (1 / (b : ℝ)) * ((b : ℝ) * 4) = 4 := by field_simp
    rw [hb4]
    linarith
  exact ⟨h1, h2, h3⟩

private lemma part2_core (b : ℕ) (hb : 1 ≤ b) (f : ℝ → ℝ) (C : ℝ)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hf_per : ∀ x : ℝ, f (x + 1) = f x)
    (hf_avg : ∀ t : ℝ, (1 / (b : ℝ)) * ∑ m ∈ Finset.range b, f ((t + (m : ℝ)) / (b : ℝ)) ≤ C) :
    ∀ (k : ℕ) (t : ℝ),
      (1 / (b : ℝ) ^ k) *
        ∑ m ∈ Finset.range (b ^ k), ∏ j ∈ Finset.range k,
          f ((b : ℝ) ^ j * ((t + (m : ℝ)) / (b : ℝ) ^ k)) ≤ C ^ k := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hf_per_nat : ∀ (x : ℝ) (n : ℕ), f (x + (n : ℝ)) = f x := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [← add_assoc, hf_per, ih]
  have hC_nn : 0 ≤ C := by
    have h0 := hf_avg 0
    have hnn : 0 ≤ (1 / (b : ℝ)) * ∑ m ∈ Finset.range b, f ((0 + (m : ℝ)) / (b : ℝ)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => hf_nn _)
    linarith
  intro k
  induction k with
  | zero => intro t; simp
  | succ k ih =>
    intro t
    have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos hb_pos k
    have hdecomp : ∑ m ∈ Finset.range (b ^ (k + 1)),
        ∏ j ∈ Finset.range (k + 1), f ((b : ℝ) ^ j * ((t + (m : ℝ)) / (b : ℝ) ^ (k + 1))) =
        ∑ q ∈ Finset.range (b ^ k), ∑ r ∈ Finset.range b,
          ∏ j ∈ Finset.range (k + 1),
            f ((b : ℝ) ^ j * ((t + (q : ℝ) + (b : ℝ) ^ k * (r : ℝ)) / (b : ℝ) ^ (k + 1))) := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => p.1 + b ^ k * p.2) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hq, hr⟩
        rw [Finset.mem_range] at hq hr ⊢
        calc
          p.1 + b ^ k * p.2 < b ^ k + b ^ k * p.2 := Nat.add_lt_add_right hq _
          _ = b ^ k * (p.2 + 1) := by ring
          _ ≤ b ^ k * b := Nat.mul_le_mul_left _ hr
          _ = b ^ (k + 1) := by rw [pow_succ]
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨hq₁, _⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hq₂, _⟩
        rw [Finset.mem_range] at hq₁ hq₂
        have hr_eq : p₁.2 = p₂.2 := by
          have h1 : (p₁.1 + b ^ k * p₁.2) / b ^ k = p₁.2 := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hq₁, zero_add]
          have h2 : (p₂.1 + b ^ k * p₂.2) / b ^ k = p₂.2 := by
            rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hq₂, zero_add]
          rw [← h1, ← h2, heq]
        exact Prod.ext (by rw [hr_eq] at heq; exact Nat.add_right_cancel heq) hr_eq
      · intro m hm
        rw [Finset.mem_range] at hm
        refine ⟨(m % b ^ k, m / b ^ k), ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
            Finset.mem_range.mpr ?_⟩
          exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm, ← pow_succ]; exact hm)
        · dsimp only
          exact Nat.mod_add_div m (b ^ k)
      · intro p _
        push_cast
        ring_nf
    rw [hdecomp]
    have hinner : ∀ q ∈ Finset.range (b ^ k),
        ∑ r ∈ Finset.range b,
          ∏ j ∈ Finset.range (k + 1),
            f ((b : ℝ) ^ j * ((t + (q : ℝ) + (b : ℝ) ^ k * (r : ℝ)) / (b : ℝ) ^ (k + 1))) ≤
        ((b : ℝ) * C) *
          ∏ j ∈ Finset.range k, f ((b : ℝ) ^ j * ((t + (q : ℝ)) / (b : ℝ) ^ k)) := by
      intro q _
      have hterm : ∀ r ∈ Finset.range b,
          ∏ j ∈ Finset.range (k + 1),
            f ((b : ℝ) ^ j * ((t + (q : ℝ) + (b : ℝ) ^ k * (r : ℝ)) / (b : ℝ) ^ (k + 1))) =
          f (((t + (q : ℝ)) / (b : ℝ) ^ k + (r : ℝ)) / (b : ℝ)) *
          ∏ j ∈ Finset.range k, f ((b : ℝ) ^ j * ((t + (q : ℝ)) / (b : ℝ) ^ k)) := by
        intro r _
        rw [Finset.prod_range_succ']
        rw [mul_comm]
        congr 1
        · congr 1
          rw [pow_zero, one_mul, pow_succ]
          field_simp
        · refine Finset.prod_congr rfl fun j _ => ?_
          have harg : (b : ℝ) ^ (j + 1) *
              ((t + (q : ℝ) + (b : ℝ) ^ k * (r : ℝ)) / (b : ℝ) ^ (k + 1)) =
              (b : ℝ) ^ j * ((t + (q : ℝ)) / (b : ℝ) ^ k) + ((b ^ j * r : ℕ) : ℝ) := by
            push_cast
            rw [pow_succ, pow_succ]
            field_simp
          rw [harg, hf_per_nat]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have havg := hf_avg ((t + (q : ℝ)) / (b : ℝ) ^ k)
      have havg_mul : ∑ r ∈ Finset.range b, f (((t + (q : ℝ)) / (b : ℝ) ^ k + (r : ℝ)) / (b : ℝ)) ≤
          (b : ℝ) * C := by
        have := mul_le_mul_of_nonneg_left havg (le_of_lt hb_pos)
        field_simp at this ⊢
        linarith
      exact mul_le_mul_of_nonneg_right havg_mul (Finset.prod_nonneg fun j _ => hf_nn _)
    have hsum_le : ∑ q ∈ Finset.range (b ^ k), ∑ r ∈ Finset.range b,
        ∏ j ∈ Finset.range (k + 1),
          f ((b : ℝ) ^ j * ((t + (q : ℝ) + (b : ℝ) ^ k * (r : ℝ)) / (b : ℝ) ^ (k + 1))) ≤
        ((b : ℝ) * C) *
          ∑ q ∈ Finset.range (b ^ k), ∏ j ∈ Finset.range k,
            f ((b : ℝ) ^ j * ((t + (q : ℝ)) / (b : ℝ) ^ k)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hinner
    calc
      (1 / (b : ℝ) ^ (k + 1)) * ∑ q ∈ Finset.range (b ^ k), ∑ r ∈ Finset.range b,
          ∏ j ∈ Finset.range (k + 1),
            f ((b : ℝ) ^ j * ((t + (q : ℝ) + (b : ℝ) ^ k * (r : ℝ)) / (b : ℝ) ^ (k + 1)))
          ≤ (1 / (b : ℝ) ^ (k + 1)) * (((b : ℝ) * C) *
            ∑ q ∈ Finset.range (b ^ k), ∏ j ∈ Finset.range k,
              f ((b : ℝ) ^ j * ((t + (q : ℝ)) / (b : ℝ) ^ k))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = C * ((1 / (b : ℝ) ^ k) *
            ∑ q ∈ Finset.range (b ^ k), ∏ j ∈ Finset.range k,
              f ((b : ℝ) ^ j * ((t + (q : ℝ)) / (b : ℝ) ^ k))) := by
            rw [pow_succ]; field_simp
      _ ≤ C * C ^ k := mul_le_mul_of_nonneg_left (ih t) hC_nn
      _ = C ^ (k + 1) := by rw [pow_succ, mul_comm]

private lemma part3_core (b Nj a0 : ℕ) (hb : 10 ≤ b) (hNj : Nj < b) (ha0 : a0 < b) :
    b - 2 ≤ carryCountDef b Nj a0 0 0 + carryCountDef b Nj a0 0 1 ∧
    b - 2 ≤ carryCountDef b Nj a0 1 0 + carryCountDef b Nj a0 1 1 ∧
    |(carryCountDef b Nj a0 0 0 : ℤ) - (carryCountDef b Nj a0 1 0 : ℤ)| +
      |(carryCountDef b Nj a0 0 1 : ℤ) - (carryCountDef b Nj a0 1 1 : ℤ)| ≤ 4 ∧
    ∀ (c0 c1 : ℝ), 0 ≤ c0 → 0 ≤ c1 → c0 ≤ 2 * c1 → c1 ≤ 2 * c0 →
      (carryCountDef b Nj a0 0 0 : ℝ) * c0 + (carryCountDef b Nj a0 0 1 : ℝ) * c1 ≤
        2 * ((carryCountDef b Nj a0 1 0 : ℝ) * c0 + (carryCountDef b Nj a0 1 1 : ℝ) * c1) ∧
      (carryCountDef b Nj a0 1 0 : ℝ) * c0 + (carryCountDef b Nj a0 1 1 : ℝ) * c1 ≤
        2 * ((carryCountDef b Nj a0 0 0 : ℝ) * c0 + (carryCountDef b Nj a0 0 1 : ℝ) * c1) := by
  classical
  have hrow : ∀ v : ℕ, v ≤ 1 → b - 2 ≤ carryCountDef b Nj a0 v 0 + carryCountDef b Nj a0 v 1 := by
    intro v hv
    set S0 := (Finset.range b).filter (fun d =>
      d ≠ a0 ∧ d + v ≤ Nj ∧ Nj < d + v + b ∧ Nj - v - d ≠ a0)
    set S1 := (Finset.range b).filter (fun d =>
      d ≠ a0 ∧ d + v ≤ Nj + b ∧ Nj + b < d + v + b ∧ Nj + b - v - d ≠ a0)
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro d h0 h1
      simp only [S0, S1, Finset.mem_filter] at h0 h1
      omega
    have hbad_card : ((Finset.range b).filter (fun d => d = a0 ∨ d = (Nj + b - v - a0) % b)).card ≤ 2 := by
      calc
        ((Finset.range b).filter (fun d => d = a0 ∨ d = (Nj + b - v - a0) % b)).card
            ≤ ({a0, (Nj + b - v - a0) % b} : Finset ℕ).card := by
              refine Finset.card_le_card fun d hd => ?_
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
              exact hd.2
        _ ≤ 2 := Finset.card_le_two
    have hcomp : (Finset.range b).filter (fun d => ¬ (d = a0 ∨ d = (Nj + b - v - a0) % b)) ⊆ S0 ∪ S1 := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_range] at hd
      have hda0 : d ≠ a0 := fun h => hd.2 (Or.inl h)
      have hd2 : d ≠ (Nj + b - v - a0) % b := fun h => hd.2 (Or.inr h)
      rw [Finset.mem_union]
      by_cases hle : d + v ≤ Nj
      · left
        simp only [S0, Finset.mem_filter, Finset.mem_range]
        refine ⟨hd.1, hda0, hle, by omega, ?_⟩
        intro heq
        apply hd2
        have : Nj + b - v - a0 = d + b := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd.1]
      · right
        simp only [S1, Finset.mem_filter, Finset.mem_range]
        refine ⟨hd.1, hda0, by omega, by omega, ?_⟩
        intro heq
        apply hd2
        have : Nj + b - v - a0 = d := by omega
        rw [this, Nat.mod_eq_of_lt hd.1]
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range b)
      (p := fun d => d = a0 ∨ d = (Nj + b - v - a0) % b)
    rw [Finset.card_range] at hpart
    have hle_union : ((Finset.range b).filter (fun d => ¬ (d = a0 ∨ d = (Nj + b - v - a0) % b))).card ≤
        S0.card + S1.card :=
      (Finset.card_le_card hcomp).trans (by rw [Finset.card_union_of_disjoint hdisj])
    have hc0 : carryCountDef b Nj a0 v 0 = S0.card := by simp [carryCountDef, S0]
    have hc1 : carryCountDef b Nj a0 v 1 = S1.card := by simp [carryCountDef, S1]
    rw [hc0, hc1]
    omega
  have hdiff : ∀ w : ℕ, w ≤ 1 →
      |(carryCountDef b Nj a0 0 w : ℤ) - (carryCountDef b Nj a0 1 w : ℤ)| ≤ 2 := by
    intro w _
    set S0 := (Finset.range b).filter (fun d =>
      d ≠ a0 ∧ d + 0 ≤ Nj + b * w ∧ Nj + b * w < d + 0 + b ∧ Nj + b * w - 0 - d ≠ a0)
    set S1 := (Finset.range b).filter (fun d =>
      d ≠ a0 ∧ d + 1 ≤ Nj + b * w ∧ Nj + b * w < d + 1 + b ∧ Nj + b * w - 1 - d ≠ a0)
    have h1_le : S1.card ≤ S0.card + 2 := by
      have hbad : (S1.filter (fun d => d + 1 = b ∨ d + 1 = a0)).card ≤ 2 := by
        calc
          (S1.filter (fun d => d + 1 = b ∨ d + 1 = a0)).card
              ≤ ({b - 1, a0 - 1} : Finset ℕ).card := by
                refine Finset.card_le_card fun d hd => ?_
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
                omega
          _ ≤ 2 := Finset.card_le_two
      have hgood : (S1.filter (fun d => ¬ (d + 1 = b ∨ d + 1 = a0))).card ≤ S0.card := by
        refine Finset.card_le_card_of_injOn (fun d => d + 1) ?_ ?_
        · intro d hd
          simp only [Finset.mem_coe, Finset.mem_filter, S1, Finset.mem_range] at hd
          simp only [Finset.mem_coe, S0, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, by omega, by omega, by omega, ?_⟩
          have : Nj + b * w - 0 - (d + 1) = Nj + b * w - 1 - d := by omega
          rw [this]
          exact hd.1.2.2.2.2
        · intro d₁ _ d₂ _ heq; dsimp only at heq; omega
      have hpart := Finset.card_filter_add_card_filter_not (s := S1) (p := fun d => d + 1 = b ∨ d + 1 = a0)
      omega
    have h0_le : S0.card ≤ S1.card + 2 := by
      have hbad : (S0.filter (fun d => d = 0 ∨ d = a0 + 1)).card ≤ 2 := by
        calc
          (S0.filter (fun d => d = 0 ∨ d = a0 + 1)).card
              ≤ ({0, a0 + 1} : Finset ℕ).card := by
                refine Finset.card_le_card fun d hd => ?_
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
                exact hd.2
          _ ≤ 2 := Finset.card_le_two
      have hgood : (S0.filter (fun d => ¬ (d = 0 ∨ d = a0 + 1))).card ≤ S1.card := by
        refine Finset.card_le_card_of_injOn (fun d => d - 1) ?_ ?_
        · intro d hd
          simp only [Finset.mem_coe, Finset.mem_filter, S0, Finset.mem_range] at hd
          simp only [Finset.mem_coe, S1, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, by omega, by omega, by omega, ?_⟩
          have : Nj + b * w - 1 - (d - 1) = Nj + b * w - 0 - d := by omega
          rw [this]
          exact hd.1.2.2.2.2
        · intro d₁ hd₁ d₂ hd₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
          omega
      have hpart := Finset.card_filter_add_card_filter_not (s := S0) (p := fun d => d = 0 ∨ d = a0 + 1)
      omega
    have hc0 : carryCountDef b Nj a0 0 w = S0.card := rfl
    have hc1 : carryCountDef b Nj a0 1 w = S1.card := rfl
    rw [hc0, hc1, abs_le]
    omega
  have hr0 := hrow 0 (by omega)
  have hr1 := hrow 1 le_rfl
  have hd0 := hdiff 0 (by omega)
  have hd1 := hdiff 1 le_rfl
  refine ⟨hr0, hr1, by linarith, ?_⟩
  intro c0 c1 hc0 hc1 h02 h12
  have hdiff0 : |(carryCountDef b Nj a0 0 0 : ℝ) - (carryCountDef b Nj a0 1 0 : ℝ)| ≤ 2 := by
    exact_mod_cast hd0
  have hdiff1 : |(carryCountDef b Nj a0 0 1 : ℝ) - (carryCountDef b Nj a0 1 1 : ℝ)| ≤ 2 := by
    exact_mod_cast hd1
  have hr0R : (b : ℝ) - 2 ≤ (carryCountDef b Nj a0 0 0 : ℝ) + (carryCountDef b Nj a0 0 1 : ℝ) := by
    have : ((b - 2 : ℕ) : ℝ) ≤ ((carryCountDef b Nj a0 0 0 + carryCountDef b Nj a0 0 1 : ℕ) : ℝ) := by
      exact_mod_cast hr0
    push_cast at this
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    exact this
  have hr1R : (b : ℝ) - 2 ≤ (carryCountDef b Nj a0 1 0 : ℝ) + (carryCountDef b Nj a0 1 1 : ℝ) := by
    have : ((b - 2 : ℕ) : ℝ) ≤ ((carryCountDef b Nj a0 1 0 + carryCountDef b Nj a0 1 1 : ℕ) : ℝ) := by
      exact_mod_cast hr1
    push_cast at this
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    exact this
  have hbR : (10 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hd0l := (abs_le.mp hdiff0).1
  have hd0r := (abs_le.mp hdiff0).2
  have hd1l := (abs_le.mp hdiff1).1
  have hd1r := (abs_le.mp hdiff1).2
  constructor
  · have hA : ((carryCountDef b Nj a0 0 0 : ℝ) - (carryCountDef b Nj a0 1 0 : ℝ)) * c0 +
        ((carryCountDef b Nj a0 0 1 : ℝ) - (carryCountDef b Nj a0 1 1 : ℝ)) * c1 ≤
        2 * c0 + 2 * c1 := by nlinarith
    have hB : 2 * c0 + 2 * c1 ≤ 8 * min c0 c1 := by
      rcases le_total c0 c1 with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have hC : 8 * min c0 c1 ≤
        (carryCountDef b Nj a0 1 0 : ℝ) * c0 + (carryCountDef b Nj a0 1 1 : ℝ) * c1 := by
      calc
        8 * min c0 c1 ≤ ((b : ℝ) - 2) * min c0 c1 := by nlinarith [le_min hc0 hc1]
        _ ≤ ((carryCountDef b Nj a0 1 0 : ℝ) + (carryCountDef b Nj a0 1 1 : ℝ)) * min c0 c1 :=
          mul_le_mul_of_nonneg_right hr1R (le_min hc0 hc1)
        _ = (carryCountDef b Nj a0 1 0 : ℝ) * min c0 c1 +
            (carryCountDef b Nj a0 1 1 : ℝ) * min c0 c1 := by ring
        _ ≤ (carryCountDef b Nj a0 1 0 : ℝ) * c0 + (carryCountDef b Nj a0 1 1 : ℝ) * c1 := by
          have h1 := mul_le_mul_of_nonneg_left (min_le_left c0 c1) (Nat.cast_nonneg (α := ℝ) (carryCountDef b Nj a0 1 0))
          have h2 := mul_le_mul_of_nonneg_left (min_le_right c0 c1) (Nat.cast_nonneg (α := ℝ) (carryCountDef b Nj a0 1 1))
          linarith
    linarith
  · have hA : ((carryCountDef b Nj a0 1 0 : ℝ) - (carryCountDef b Nj a0 0 0 : ℝ)) * c0 +
        ((carryCountDef b Nj a0 1 1 : ℝ) - (carryCountDef b Nj a0 0 1 : ℝ)) * c1 ≤
        2 * c0 + 2 * c1 := by nlinarith
    have hB : 2 * c0 + 2 * c1 ≤ 8 * min c0 c1 := by
      rcases le_total c0 c1 with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have hC : 8 * min c0 c1 ≤
        (carryCountDef b Nj a0 0 0 : ℝ) * c0 + (carryCountDef b Nj a0 0 1 : ℝ) * c1 := by
      calc
        8 * min c0 c1 ≤ ((b : ℝ) - 2) * min c0 c1 := by nlinarith [le_min hc0 hc1]
        _ ≤ ((carryCountDef b Nj a0 0 0 : ℝ) + (carryCountDef b Nj a0 0 1 : ℝ)) * min c0 c1 :=
          mul_le_mul_of_nonneg_right hr0R (le_min hc0 hc1)
        _ = (carryCountDef b Nj a0 0 0 : ℝ) * min c0 c1 +
            (carryCountDef b Nj a0 0 1 : ℝ) * min c0 c1 := by ring
        _ ≤ (carryCountDef b Nj a0 0 0 : ℝ) * c0 + (carryCountDef b Nj a0 0 1 : ℝ) * c1 := by
          have h1 := mul_le_mul_of_nonneg_left (min_le_left c0 c1) (Nat.cast_nonneg (α := ℝ) (carryCountDef b Nj a0 0 0))
          have h2 := mul_le_mul_of_nonneg_left (min_le_right c0 c1) (Nat.cast_nonneg (α := ℝ) (carryCountDef b Nj a0 0 1))
          linarith
    linarith

private lemma allowed_zero (b a0 : ℕ) (hb : 1 ≤ b) : AllowedDef b a0 0 := by
  intro k hk
  have : 1 ≤ b ^ k := Nat.one_le_pow k b hb
  omega

private lemma allowed_mul_add {b a0 q d : ℕ} (hb : 1 ≤ b) (hd : d < b) (hda0 : d ≠ a0)
    (hq : AllowedDef b a0 q) : AllowedDef b a0 (b * q + d) := by
  intro k hk
  cases k with
  | zero =>
    simp only [pow_zero, Nat.div_one]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
    exact hda0
  | succ k =>
    have hdiv : (b * q + d) / b ^ (k + 1) = q / b ^ k := by
      rw [pow_succ, mul_comm (b ^ k) b, ← Nat.div_div_eq_div_mul]
      rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hd, add_zero]
    rw [hdiv]
    apply hq k
    rw [pow_succ, mul_comm (b ^ k) b] at hk
    by_contra hlt
    push Not at hlt
    have : b * q + d < b * b ^ k := by
      have : q + 1 ≤ b ^ k := hlt
      calc
        b * q + d < b * q + b := Nat.add_lt_add_left hd _
        _ = b * (q + 1) := by ring
        _ ≤ b * b ^ k := Nat.mul_le_mul_left b this
    omega

private lemma exists_pos_pair_low {b a0 s : ℕ} (hs4 : 4 ≤ s) (hsb : s < b) :
    ∃ d₁ d₂ : ℕ, 1 ≤ d₁ ∧ d₁ < b ∧ d₁ ≠ a0 ∧ 1 ≤ d₂ ∧ d₂ < b ∧ d₂ ≠ a0 ∧ d₁ + d₂ = s := by
  set S := Finset.Icc 1 (s - 1)
  have hScard : 3 ≤ S.card := by simp [S]; omega
  set Bad := ({a0, s - a0} : Finset ℕ)
  have hBcard : Bad.card ≤ 2 := Finset.card_le_two
  have hne : (S \ Bad).Nonempty := by
    refine Finset.card_pos.mp ?_
    have := Finset.card_sdiff_add_card_inter S Bad
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := Bad))
    omega
  rcases hne with ⟨d₁, hd₁⟩
  have hdS := (Finset.mem_sdiff.mp hd₁).1
  have hdB := (Finset.mem_sdiff.mp hd₁).2
  rcases Finset.mem_Icc.mp hdS with ⟨h1, h2⟩
  refine ⟨d₁, s - d₁, h1, by omega, ?_, by omega, by omega, ?_, by omega⟩
  · intro heq; apply hdB; simp [Bad, heq]
  · intro heq; apply hdB; simp [Bad]; right; omega

private lemma exists_pos_pair_high {b a0 r : ℕ} (hb : 10 ≤ b) (hr : r ≤ b - 4) :
    ∃ d₁ d₂ : ℕ, 1 ≤ d₁ ∧ d₁ < b ∧ d₁ ≠ a0 ∧ 1 ≤ d₂ ∧ d₂ < b ∧ d₂ ≠ a0 ∧ d₁ + d₂ = b + r := by
  set S := Finset.Icc (r + 1) (b - 1)
  have hScard : 3 ≤ S.card := by simp [S]; omega
  set Bad := ({a0, b + r - a0} : Finset ℕ)
  have hBcard : Bad.card ≤ 2 := Finset.card_le_two
  have hne : (S \ Bad).Nonempty := by
    refine Finset.card_pos.mp ?_
    have := Finset.card_sdiff_add_card_inter S Bad
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := Bad))
    omega
  rcases hne with ⟨d₁, hd₁⟩
  have hdS := (Finset.mem_sdiff.mp hd₁).1
  have hdB := (Finset.mem_sdiff.mp hd₁).2
  rcases Finset.mem_Icc.mp hdS with ⟨h1, h2⟩
  refine ⟨d₁, b + r - d₁, by omega, by omega, ?_, by omega, by omega, ?_, by omega⟩
  · intro heq; apply hdB; simp [Bad, heq]
  · intro heq; apply hdB; simp [Bad]; right; omega

private lemma exists_digit_pair_ge2 {b a0 r : ℕ} (hr2 : 2 ≤ r) (hrb : r < b) :
    ∃ d₁ d₂ : ℕ, d₁ < b ∧ d₁ ≠ a0 ∧ d₂ < b ∧ d₂ ≠ a0 ∧ d₁ + d₂ = r := by
  set S := Finset.Icc 0 r
  have hScard : 3 ≤ S.card := by simp [S]; omega
  set Bad := ({a0, r - a0} : Finset ℕ)
  have hBcard : Bad.card ≤ 2 := Finset.card_le_two
  have hne : (S \ Bad).Nonempty := by
    refine Finset.card_pos.mp ?_
    have := Finset.card_sdiff_add_card_inter S Bad
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := Bad))
    omega
  rcases hne with ⟨d₁, hd₁⟩
  have hdS := (Finset.mem_sdiff.mp hd₁).1
  have hdB := (Finset.mem_sdiff.mp hd₁).2
  rcases Finset.mem_Icc.mp hdS with ⟨_, h2⟩
  refine ⟨d₁, r - d₁, by omega, ?_, by omega, ?_, by omega⟩
  · intro heq; apply hdB; simp [Bad, heq]
  · intro heq; apply hdB; simp [Bad]; right; omega

private lemma part4_rep_all_zero {b : ℕ} (hb : 10 ≤ b) :
    ∀ T : ℕ, ∃ u v : ℕ, AllowedDef b 0 u ∧ AllowedDef b 0 v ∧ u + v = T := by
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    by_cases hlt : T < b
    · by_cases hT0 : T = 0
      · subst hT0; exact ⟨0, 0, allowed_zero b 0 (by omega), allowed_zero b 0 (by omega), rfl⟩
      · exact ⟨0, T, allowed_zero b 0 (by omega), fun k hk => by
          cases k with
          | zero => simp [Nat.mod_eq_of_lt hlt]; exact hT0
          | succ k =>
            have : b ≤ b ^ (k + 1) := by
              rw [pow_succ]; exact Nat.le_mul_of_pos_left b (Nat.one_le_pow k b (by omega))
            omega, by omega⟩
    · by_cases hlt2 : T < 2 * b
      · by_cases heq : T = 2 * b - 1
        · have h1a : AllowedDef b 0 1 := by
            have := allowed_mul_add (b := b) (a0 := 0) (q := 0) (d := 1)
              (by omega) (by omega) (by omega) (allowed_zero b 0 (by omega))
            simpa using this
          have h2a : AllowedDef b 0 (2 * b - 2) := by
            have hdecomp : b * 1 + (b - 2) = 2 * b - 2 := by omega
            rw [← hdecomp]
            exact allowed_mul_add (by omega) (by omega) (by omega) h1a
          exact ⟨1, 2 * b - 2, h1a, h2a, by omega⟩
        · have ha1 : AllowedDef b 0 (T - (b - 1)) := by
            have hdecomp : b * 0 + (T - (b - 1)) = T - (b - 1) := by omega
            rw [← hdecomp]
            exact allowed_mul_add (by omega) (by omega) (by omega) (allowed_zero b 0 (by omega))
          have ha2 : AllowedDef b 0 (b - 1) := by
            have hdecomp : b * 0 + (b - 1) = b - 1 := by omega
            rw [← hdecomp]
            exact allowed_mul_add (by omega) (by omega) (by omega) (allowed_zero b 0 (by omega))
          exact ⟨T - (b - 1), b - 1, ha1, ha2, by omega⟩
      · set q : ℕ := T / b
        set r : ℕ := T % b
        have hqr : b * q + r = T := Nat.div_add_mod T b
        have hrb : r < b := Nat.mod_lt T (by omega)
        have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        by_cases hr2 : 2 ≤ r
        · rcases ih q (by nlinarith) with ⟨u, v, hu, hv, huv⟩
          exact ⟨b * u + 1, b * v + (r - 1),
            allowed_mul_add (by omega) (by omega) (by omega) hu,
            allowed_mul_add (by omega) (by omega) (by omega) hv,
            by
              have h1 : b * u + 1 + (b * v + (r - 1)) = b * (u + v) + r := by
                have : 1 + (r - 1) = r := by omega
                calc b * u + 1 + (b * v + (r - 1)) = b * (u + v) + (1 + (r - 1)) := by ring
                _ = b * (u + v) + r := by rw [this]
              rw [h1, huv, hqr]⟩
        · rcases ih (q - 1) (by have := Nat.div_lt_self (by omega : 0 < T) (by omega : 1 < b); omega) with ⟨u, v, hu, hv, huv⟩
          exact ⟨b * u + 2, b * v + (b + r - 2),
            allowed_mul_add (by omega) (by omega) (by omega) hu,
            allowed_mul_add (by omega) (by omega) (by omega) hv,
            by
              have hqeq : b * (q - 1) + b = b * q := by
                have : q - 1 + 1 = q := by omega
                calc b * (q - 1) + b = b * (q - 1 + 1) := by ring
                _ = b * q := by rw [this]
              have h1 : b * u + 2 + (b * v + (b + r - 2)) = b * (u + v) + b + r := by
                have : 2 + (b + r - 2) = b + r := by omega
                calc b * u + 2 + (b * v + (b + r - 2)) = b * (u + v) + (2 + (b + r - 2)) := by ring
                _ = b * (u + v) + b + r := by rw [this]; ring
              rw [h1, huv, hqeq, hqr]⟩

private lemma part4_rep_all_ge2 {b a0 : ℕ} (hb : 10 ≤ b) (ha0_2 : 2 ≤ a0) (ha0_lt : a0 < b) :
    ∀ T : ℕ, ∃ u v : ℕ, AllowedDef b a0 u ∧ AllowedDef b a0 v ∧ u + v = T := by
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    by_cases hT0 : T = 0
    · subst hT0
      exact ⟨0, 0, allowed_zero b a0 (by omega), allowed_zero b a0 (by omega), rfl⟩
    · set q : ℕ := T / b
      set r : ℕ := T % b
      have hqr : b * q + r = T := Nat.div_add_mod T b
      have hrb : r < b := Nat.mod_lt T (by omega)
      have hqlt : q < T := Nat.div_lt_self (by omega) (by omega)
      rcases ih q hqlt with ⟨u, v, hu, hv, huv⟩
      by_cases hr0 : r = 0
      · exact ⟨b * u + 0, b * v + 0,
          allowed_mul_add (by omega) (by omega) (by omega) hu,
          allowed_mul_add (by omega) (by omega) (by omega) hv,
          by rw [show b * u + 0 + (b * v + 0) = b * (u + v) by ring, huv]; omega⟩
      · by_cases hr1 : r = 1
        · exact ⟨b * u + 0, b * v + 1,
            allowed_mul_add (by omega) (by omega) (by omega) hu,
            allowed_mul_add (by omega) (by omega) (by omega) hv,
            by rw [show b * u + 0 + (b * v + 1) = b * (u + v) + 1 by ring, huv]; omega⟩
        · rcases exists_digit_pair_ge2 (by omega) hrb with ⟨d₁, d₂, hd1, ha1, hd2, ha2, hsum⟩
          exact ⟨b * u + d₁, b * v + d₂,
            allowed_mul_add (by omega) hd1 ha1 hu,
            allowed_mul_add (by omega) hd2 ha2 hv,
            by rw [show b * u + d₁ + (b * v + d₂) = b * (u + v) + (d₁ + d₂) by ring, huv, hsum, hqr]⟩

private lemma part4_rep_adj_one {b : ℕ} (hb : 10 ≤ b) :
    ∀ T : ℕ,
      (∃ u v : ℕ, AllowedDef b 1 u ∧ AllowedDef b 1 v ∧ u + v = T) ∨
      (∃ u v : ℕ, AllowedDef b 1 u ∧ AllowedDef b 1 v ∧ u + v = T + 1) := by
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
    by_cases hT0 : T = 0
    · subst hT0
      left
      exact ⟨0, 0, allowed_zero b 1 (by omega), allowed_zero b 1 (by omega), rfl⟩
    · set q : ℕ := T / b
      set r : ℕ := T % b
      have hqr : b * q + r = T := Nat.div_add_mod T b
      have hrb : r < b := Nat.mod_lt T (by omega)
      by_cases hq0 : q = 0
      · have hTr : T = r := by rw [← hqr, hq0]; omega
        by_cases hr1 : r = 1
        · right
          have h2a : AllowedDef b 1 2 := by
            have h := allowed_mul_add (b := b) (a0 := 1) (q := 0) (d := 2)
              (by omega) (by omega) (by omega) (allowed_zero b 1 (by omega))
            simpa using h
          exact ⟨0, 2, allowed_zero b 1 (by omega), h2a, by omega⟩
        · left
          have hTa : AllowedDef b 1 T := by
            have hdecomp : b * 0 + T = T := by omega
            rw [← hdecomp]
            exact allowed_mul_add (by omega) (by omega) (by omega) (allowed_zero b 1 (by omega))
          exact ⟨0, T, allowed_zero b 1 (by omega), hTa, by omega⟩
      · have hqlt : q < T := Nat.div_lt_self (by omega) (by omega)
        rcases ih q hqlt with ⟨u, v, hu, hv, huv⟩ | ⟨u, v, hu, hv, huv⟩
        · by_cases hr0 : r = 0
          · left
            exact ⟨b * u + 0, b * v + 0,
              allowed_mul_add (by omega) (by omega) (by omega) hu,
              allowed_mul_add (by omega) (by omega) (by omega) hv,
              by rw [show b * u + 0 + (b * v + 0) = b * (u + v) by ring, huv]; omega⟩
          · by_cases hr1 : r = 1
            · right
              exact ⟨b * u + 0, b * v + 2,
                allowed_mul_add (by omega) (by omega) (by omega) hu,
                allowed_mul_add (by omega) (by omega) (by omega) hv,
                by rw [show b * u + 0 + (b * v + 2) = b * (u + v) + 2 by ring, huv]; omega⟩
            · left
              rcases exists_digit_pair_ge2 (by omega) hrb with ⟨d₁, d₂, hd1, ha1, hd2, ha2, hsum⟩
              exact ⟨b * u + d₁, b * v + d₂,
                allowed_mul_add (by omega) hd1 ha1 hu,
                allowed_mul_add (by omega) hd2 ha2 hv,
                by rw [show b * u + d₁ + (b * v + d₂) = b * (u + v) + (d₁ + d₂) by ring, huv, hsum, hqr]⟩
        · by_cases hrb1 : r = b - 1
          · right
            exact ⟨b * u + 0, b * v + 0,
              allowed_mul_add (by omega) (by omega) (by omega) hu,
              allowed_mul_add (by omega) (by omega) (by omega) hv,
              by
                rw [show b * u + 0 + (b * v + 0) = b * (u + v) by ring, huv]
                calc b * (q + 1) = b * q + b := by ring
                _ = b * q + r + 1 := by omega
                _ = T + 1 := by rw [hqr]⟩
          · by_cases hq_rep : ∃ u' v' : ℕ, AllowedDef b 1 u' ∧ AllowedDef b 1 v' ∧ u' + v' = q
            · rcases hq_rep with ⟨u', v', hu', hv', huv'⟩
              by_cases hr0 : r = 0
              · left
                exact ⟨b * u' + 0, b * v' + 0,
                  allowed_mul_add (by omega) (by omega) (by omega) hu',
                  allowed_mul_add (by omega) (by omega) (by omega) hv',
                  by rw [show b * u' + 0 + (b * v' + 0) = b * (u' + v') by ring, huv']; omega⟩
              · by_cases hr1 : r = 1
                · right
                  exact ⟨b * u' + 0, b * v' + 2,
                    allowed_mul_add (by omega) (by omega) (by omega) hu',
                    allowed_mul_add (by omega) (by omega) (by omega) hv',
                    by rw [show b * u' + 0 + (b * v' + 2) = b * (u' + v') + 2 by ring, huv']; omega⟩
                · left
                  rcases exists_digit_pair_ge2 (by omega) hrb with ⟨d₁, d₂, hd1, ha1, hd2, ha2, hsum⟩
                  exact ⟨b * u' + d₁, b * v' + d₂,
                    allowed_mul_add (by omega) hd1 ha1 hu',
                    allowed_mul_add (by omega) hd2 ha2 hv',
                    by rw [show b * u' + d₁ + (b * v' + d₂) = b * (u' + v') + (d₁ + d₂) by ring, huv', hsum, hqr]⟩
            · have hqpos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
              have hq1_rep : ∃ u' v' : ℕ, AllowedDef b 1 u' ∧ AllowedDef b 1 v' ∧ u' + v' = q - 1 := by
                rcases ih (q - 1) (by omega) with h | h
                · exact h
                · exfalso; apply hq_rep
                  have hqq : q - 1 + 1 = q := by omega
                  rw [hqq] at h
                  exact h
              rcases hq1_rep with ⟨u', v', hu', hv', huv'⟩
              have hqeq : b * (q - 1) + b = b * q := by
                have : q - 1 + 1 = q := by omega
                calc b * (q - 1) + b = b * (q - 1 + 1) := by ring
                _ = b * q := by rw [this]
              by_cases hr_hi : r ≤ b - 4
              · left
                rcases exists_pos_pair_high hb hr_hi with ⟨d₁, d₂, _, hd1, ha1, _, hd2, ha2, hsum⟩
                exact ⟨b * u' + d₁, b * v' + d₂,
                  allowed_mul_add (by omega) hd1 ha1 hu',
                  allowed_mul_add (by omega) hd2 ha2 hv',
                  by
                    calc b * u' + d₁ + (b * v' + d₂) = b * (u' + v') + (d₁ + d₂) := by ring
                    _ = b * (q - 1) + (b + r) := by rw [huv', hsum]
                    _ = b * (q - 1) + b + r := by omega
                    _ = b * q + r := by rw [hqeq]
                    _ = T := hqr⟩
              · left
                exact ⟨b * u' + (r + 1), b * v' + (b - 1),
                  allowed_mul_add (by omega) (by omega) (by omega) hu',
                  allowed_mul_add (by omega) (by omega) (by omega) hv',
                  by
                    have hsum : (r + 1) + (b - 1) = b + r := by omega
                    calc b * u' + (r + 1) + (b * v' + (b - 1)) = b * (u' + v') + ((r + 1) + (b - 1)) := by ring
                    _ = b * (q - 1) + (b + r) := by rw [huv', hsum]
                    _ = b * (q - 1) + b + r := by omega
                    _ = b * q + r := by rw [hqeq]
                    _ = T := hqr⟩

private lemma part4_core (b a0 : ℕ) (hb : 10 ≤ b) (ha0 : a0 < b) :
    (∀ T : ℕ,
      (∃ u v : ℕ, AllowedDef b a0 u ∧ AllowedDef b a0 v ∧ u + v = T) ∨
      (∃ u v : ℕ, AllowedDef b a0 u ∧ AllowedDef b a0 v ∧ u + v = T + 1)) ∧
    (∀ j : ℕ, 1 ≤ j → failCountDef b a0 (j + 1) ≤ 14 * failCountDef b a0 j + 14) := by
  classical
  have hadj : ∀ T : ℕ,
      (∃ u v : ℕ, AllowedDef b a0 u ∧ AllowedDef b a0 v ∧ u + v = T) ∨
      (∃ u v : ℕ, AllowedDef b a0 u ∧ AllowedDef b a0 v ∧ u + v = T + 1) := by
    by_cases ha0_0 : a0 = 0
    · subst ha0_0; intro T; exact Or.inl (part4_rep_all_zero hb T)
    · by_cases ha0_1 : a0 = 1
      · subst ha0_1; exact part4_rep_adj_one hb
      · intro T; exact Or.inl (part4_rep_all_ge2 hb (by omega) ha0 T)
  refine ⟨hadj, ?_⟩
  intro j hj
  set PosRep : ℕ → Prop := fun T =>
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ AllowedDef b a0 u ∧ AllowedDef b a0 v ∧ u + v = T
  set FailJ : Finset ℕ := (Finset.Ico 1 (b ^ j)).filter (fun q => ¬ PosRep q)
  set FailJ1 : Finset ℕ := (Finset.Ico 1 (b ^ (j + 1))).filter (fun T => ¬ PosRep T)
  have hfc : failCountDef b a0 j = FailJ.card := by simp [failCountDef, FailJ, PosRep]
  have hfc1 : failCountDef b a0 (j + 1) = FailJ1.card := by simp [failCountDef, FailJ1, PosRep]
  rw [hfc, hfc1]
  have hbj : b ≤ b ^ j := by
    cases j with
    | zero => omega
    | succ j => rw [pow_succ]; exact Nat.le_mul_of_pos_left b (Nat.one_le_pow j b (by omega))
  have hsub : FailJ1 ⊆
      ({1, 2, 3} : Finset ℕ) ∪
      ({2 * b - 3, 2 * b - 2, 2 * b - 1} : Finset ℕ) ∪
      (FailJ.biUnion (fun q =>
        ((Finset.range 4).image (fun r => b * q + r)) ∪
        ((Finset.range 3).image (fun r => b * q + (b - 3 + r))) ∪
        ((Finset.range 4).image (fun r => b * (q + 1) + r)) ∪
        ((Finset.range 3).image (fun r => b * (q + 1) + (b - 3 + r))))) := by
    intro T hT
    simp only [FailJ1, Finset.mem_filter, Finset.mem_Ico] at hT
    rcases hT with ⟨⟨hT1, hTlt⟩, hTfail⟩
    set q : ℕ := T / b
    set r : ℕ := T % b
    have hqr : b * q + r = T := Nat.div_add_mod T b
    have hrb : r < b := Nat.mod_lt T (by omega)
    have hqlt : q < b ^ j :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [pow_succ] at hTlt; linarith)
    have hlow_imp : ∀ q0 : ℕ,
        (∃ u v : ℕ, AllowedDef b a0 u ∧ AllowedDef b a0 v ∧ u + v = q0) →
        b * q0 + r = T → r < 4 := by
      intro q0 ⟨u, v, hu, hv, huv⟩ heq
      by_contra hge
      rcases exists_pos_pair_low (by omega) hrb with ⟨d₁, d₂, h1, hd1, ha1, h2, hd2, ha2, hsum⟩
      exact hTfail ⟨b * u + d₁, b * v + d₂, by omega, by omega,
        allowed_mul_add (by omega) hd1 ha1 hu,
        allowed_mul_add (by omega) hd2 ha2 hv,
        by
          calc b * u + d₁ + (b * v + d₂) = b * (u + v) + (d₁ + d₂) := by ring
          _ = b * q0 + r := by rw [huv, hsum]
          _ = T := heq⟩
    have hhigh_imp : ∀ q0 : ℕ,
        (∃ u v : ℕ, AllowedDef b a0 u ∧ AllowedDef b a0 v ∧ u + v = q0) →
        b * (q0 + 1) + r = T → b - 3 ≤ r := by
      intro q0 ⟨u, v, hu, hv, huv⟩ heq
      by_contra hlt
      rcases exists_pos_pair_high hb (by omega : r ≤ b - 4) with
        ⟨d₁, d₂, h1, hd1, ha1, h2, hd2, ha2, hsum⟩
      exact hTfail ⟨b * u + d₁, b * v + d₂, by omega, by omega,
        allowed_mul_add (by omega) hd1 ha1 hu,
        allowed_mul_add (by omega) hd2 ha2 hv,
        by
          calc b * u + d₁ + (b * v + d₂) = b * (u + v) + (d₁ + d₂) := by ring
          _ = b * q0 + (b + r) := by rw [huv, hsum]
          _ = b * (q0 + 1) + r := by ring
          _ = T := heq⟩
    by_cases hq0 : q = 0
    · have hTr : T = r := by rw [← hqr, hq0]; omega
      have hr4 : r < 4 := hlow_imp 0 ⟨0, 0, allowed_zero b a0 (by omega),
        allowed_zero b a0 (by omega), rfl⟩ (by rw [mul_zero, zero_add]; exact hTr.symm)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      left; left; omega
    · by_cases hq1 : q = 1
      · have hTbr : T = b + r := by rw [← hqr, hq1]; omega
        have hrhi : b - 3 ≤ r := hhigh_imp 0 ⟨0, 0, allowed_zero b a0 (by omega),
          allowed_zero b a0 (by omega), rfl⟩ (by simp [hTbr])
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        left; right; omega
      · have hq_ge2 : 2 ≤ q := by
          rcases q with _ | _ | q'
          · exact (hq0 rfl).elim
          · exact (hq1 rfl).elim
          · omega
        by_cases hq_mem : q ∈ FailJ
        · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
          right
          refine ⟨q, hq_mem, ?_⟩
          rcases hadj (q - 1) with hprev | hcurr
          · have hrhi : b - 3 ≤ r := hhigh_imp (q - 1) hprev (by
              have : q - 1 + 1 = q := by omega
              rw [this]; exact hqr)
            left; left; right
            refine ⟨r - (b - 3), by omega, by omega⟩
          · have hr4 : r < 4 := hlow_imp q (by
              have : q - 1 + 1 = q := by omega
              rwa [this] at hcurr) hqr
            left; left; left
            exact ⟨r, hr4, hqr⟩
        · by_cases hqm_mem : q - 1 ∈ FailJ
          · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
            right
            refine ⟨q - 1, hqm_mem, ?_⟩
            have hqeq : q - 1 + 1 = q := by omega
            rcases hadj (q - 1) with hprev | hcurr
            · have hrhi : b - 3 ≤ r := hhigh_imp (q - 1) hprev (by rw [hqeq]; exact hqr)
              right
              refine ⟨r - (b - 3), by omega, by rw [hqeq]; omega⟩
            · have hr4 : r < 4 := hlow_imp q (by rwa [hqeq] at hcurr) hqr
              left; right
              refine ⟨r, hr4, by rw [hqeq]; exact hqr⟩
          · exfalso
            have hq_pos : PosRep q := by
              by_contra hn; exact hq_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hqlt⟩, hn⟩)
            have hqm_pos : PosRep (q - 1) := by
              by_contra hn
              exact hqm_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hn⟩)
            have hq_rep : ∃ u v : ℕ, AllowedDef b a0 u ∧ AllowedDef b a0 v ∧ u + v = q := by
              rcases hq_pos with ⟨u, v, _, _, hu, hv, huv⟩; exact ⟨u, v, hu, hv, huv⟩
            have hqm_rep : ∃ u v : ℕ, AllowedDef b a0 u ∧ AllowedDef b a0 v ∧ u + v = q - 1 := by
              rcases hqm_pos with ⟨u, v, _, _, hu, hv, huv⟩; exact ⟨u, v, hu, hv, huv⟩
            have hr4 := hlow_imp q hq_rep hqr
            have hrhi := hhigh_imp (q - 1) hqm_rep (by
              have : q - 1 + 1 = q := by omega
              rw [this]; exact hqr)
            omega
  have hcard_le := Finset.card_le_card hsub
  have hu1 : (({1, 2, 3} : Finset ℕ) ∪ ({2 * b - 3, 2 * b - 2, 2 * b - 1} : Finset ℕ)).card ≤ 6 := by
    calc
      _ ≤ ({1, 2, 3} : Finset ℕ).card + ({2 * b - 3, 2 * b - 2, 2 * b - 1} : Finset ℕ).card :=
        Finset.card_union_le _ _
      _ ≤ 3 + 3 := Nat.add_le_add Finset.card_le_three Finset.card_le_three
      _ = 6 := by norm_num
  have hu2 : (FailJ.biUnion (fun q =>
        ((Finset.range 4).image (fun r => b * q + r)) ∪
        ((Finset.range 3).image (fun r => b * q + (b - 3 + r))) ∪
        ((Finset.range 4).image (fun r => b * (q + 1) + r)) ∪
        ((Finset.range 3).image (fun r => b * (q + 1) + (b - 3 + r))))).card ≤ 14 * FailJ.card := by
    calc
      _ ≤ ∑ q ∈ FailJ,
          (((Finset.range 4).image (fun r => b * q + r)) ∪
          ((Finset.range 3).image (fun r => b * q + (b - 3 + r))) ∪
          ((Finset.range 4).image (fun r => b * (q + 1) + r)) ∪
          ((Finset.range 3).image (fun r => b * (q + 1) + (b - 3 + r)))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ FailJ, 14 := by
        refine Finset.sum_le_sum fun q _ => ?_
        have c1 : ((Finset.range 4).image (fun r => b * q + r)).card ≤ 4 :=
          (Finset.card_image_le).trans (by simp)
        have c2 : ((Finset.range 3).image (fun r => b * q + (b - 3 + r))).card ≤ 3 :=
          (Finset.card_image_le).trans (by simp)
        have c3 : ((Finset.range 4).image (fun r => b * (q + 1) + r)).card ≤ 4 :=
          (Finset.card_image_le).trans (by simp)
        have c4 : ((Finset.range 3).image (fun r => b * (q + 1) + (b - 3 + r))).card ≤ 3 :=
          (Finset.card_image_le).trans (by simp)
        have u1 := Finset.card_union_le
          (((Finset.range 4).image (fun r => b * q + r)) ∪
            ((Finset.range 3).image (fun r => b * q + (b - 3 + r))) ∪
            ((Finset.range 4).image (fun r => b * (q + 1) + r)))
          ((Finset.range 3).image (fun r => b * (q + 1) + (b - 3 + r)))
        have u2 := Finset.card_union_le
          (((Finset.range 4).image (fun r => b * q + r)) ∪
            ((Finset.range 3).image (fun r => b * q + (b - 3 + r))))
          ((Finset.range 4).image (fun r => b * (q + 1) + r))
        have u3 := Finset.card_union_le
          ((Finset.range 4).image (fun r => b * q + r))
          ((Finset.range 3).image (fun r => b * q + (b - 3 + r)))
        omega
      _ = 14 * FailJ.card := by simp [mul_comm]
  have htot := Finset.card_union_le
    (({1, 2, 3} : Finset ℕ) ∪ ({2 * b - 3, 2 * b - 2, 2 * b - 1} : Finset ℕ))
    (FailJ.biUnion (fun q =>
        ((Finset.range 4).image (fun r => b * q + r)) ∪
        ((Finset.range 3).image (fun r => b * q + (b - 3 + r))) ∪
        ((Finset.range 4).image (fun r => b * (q + 1) + r)) ∪
        ((Finset.range 3).image (fun r => b * (q + 1) + (b - 3 + r)))))
  omega

theorem Conjectures.Goldbach.RoughMissingDigitFourierL1AndPrefixRecursion : (by
  classical
  let distZ : ℝ → ℝ := fun x => |x - (round x : ℝ)|
  let phi (b : ℕ) (x : ℝ) : ℝ := if distZ x = 0 then (b : ℝ) else min (b : ℝ) (1 / (2 * distZ x))
  let harm (n : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ)
  let carryCount (b Nj a0 v w : ℕ) : ℕ :=
    ((Finset.range b).filter (fun d =>
      d ≠ a0 ∧ d + v ≤ Nj + b * w ∧ Nj + b * w < d + v + b ∧ Nj + b * w - v - d ≠ a0)).card
  let Allowed (b a0 n : ℕ) : Prop := ∀ k : ℕ, b ^ k ≤ n → (n / b ^ k) % b ≠ a0
  let failCount (b a0 j : ℕ) : ℕ :=
    ((Finset.Ico 1 (b ^ j)).filter (fun T =>
      ¬ ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ Allowed b a0 u ∧ Allowed b a0 v ∧ u + v = T)).card
  exact
    (∀ (b : ℕ), 2 ≤ b → ∀ t : ℝ,
      (1 / (b : ℝ)) * ∑ m ∈ Finset.range b, phi b ((t + (m : ℝ)) / (b : ℝ)) ≤ 1 + harm (b - 1) ∧
      (1 / (b : ℝ)) * ∑ m ∈ Finset.range b, (phi b ((t + (m : ℝ)) / (b : ℝ)) + 1) ≤ 2 + harm (b - 1) ∧
      (1 / (b : ℝ)) * ∑ m ∈ Finset.range b, (2 * phi b ((t + (m : ℝ)) / (b : ℝ)) + 4) ≤ 6 + 2 * harm (b - 1)) ∧
    (∀ (b : ℕ), 1 ≤ b → ∀ (f : ℝ → ℝ) (C : ℝ),
      (∀ x : ℝ, 0 ≤ f x) →
      (∀ x : ℝ, f (x + 1) = f x) →
      (∀ t : ℝ, (1 / (b : ℝ)) * ∑ m ∈ Finset.range b, f ((t + (m : ℝ)) / (b : ℝ)) ≤ C) →
      ∀ (k : ℕ) (t : ℝ),
        (1 / (b : ℝ) ^ k) *
          ∑ m ∈ Finset.range (b ^ k), ∏ j ∈ Finset.range k,
            f ((b : ℝ) ^ j * ((t + (m : ℝ)) / (b : ℝ) ^ k)) ≤ C ^ k) ∧
    (∀ (b Nj a0 : ℕ), 10 ≤ b → Nj < b → a0 < b →
      b - 2 ≤ carryCount b Nj a0 0 0 + carryCount b Nj a0 0 1 ∧
      b - 2 ≤ carryCount b Nj a0 1 0 + carryCount b Nj a0 1 1 ∧
      |(carryCount b Nj a0 0 0 : ℤ) - (carryCount b Nj a0 1 0 : ℤ)| +
        |(carryCount b Nj a0 0 1 : ℤ) - (carryCount b Nj a0 1 1 : ℤ)| ≤ 4 ∧
      ∀ (c0 c1 : ℝ), 0 ≤ c0 → 0 ≤ c1 → c0 ≤ 2 * c1 → c1 ≤ 2 * c0 →
        (carryCount b Nj a0 0 0 : ℝ) * c0 + (carryCount b Nj a0 0 1 : ℝ) * c1 ≤
          2 * ((carryCount b Nj a0 1 0 : ℝ) * c0 + (carryCount b Nj a0 1 1 : ℝ) * c1) ∧
        (carryCount b Nj a0 1 0 : ℝ) * c0 + (carryCount b Nj a0 1 1 : ℝ) * c1 ≤
          2 * ((carryCount b Nj a0 0 0 : ℝ) * c0 + (carryCount b Nj a0 0 1 : ℝ) * c1)) ∧
    (∀ (b a0 : ℕ), 10 ≤ b → a0 < b →
      (∀ T : ℕ,
        (∃ u v : ℕ, Allowed b a0 u ∧ Allowed b a0 v ∧ u + v = T) ∨
        (∃ u v : ℕ, Allowed b a0 u ∧ Allowed b a0 v ∧ u + v = T + 1)) ∧
      (∀ j : ℕ, 1 ≤ j → failCount b a0 (j + 1) ≤ 14 * failCount b a0 j + 14))) := by
  classical
  refine ⟨part1_core, part2_core, part3_core, ?_⟩
  intro b a0 hb ha0
  have h := part4_core b a0 hb ha0
  refine ⟨h.1, ?_⟩
  intro j hj
  have hfc : ((Finset.Ico 1 (b ^ j)).filter (fun T =>
      ¬ ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧
        (∀ k : ℕ, b ^ k ≤ u → (u / b ^ k) % b ≠ a0) ∧
        (∀ k : ℕ, b ^ k ≤ v → (v / b ^ k) % b ≠ a0) ∧ u + v = T)).card =
      failCountDef b a0 j := by
    dsimp only [failCountDef]
    congr 1
  have hfc1 : ((Finset.Ico 1 (b ^ (j + 1))).filter (fun T =>
      ¬ ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧
        (∀ k : ℕ, b ^ k ≤ u → (u / b ^ k) % b ≠ a0) ∧
        (∀ k : ℕ, b ^ k ≤ v → (v / b ^ k) % b ≠ a0) ∧ u + v = T)).card =
      failCountDef b a0 (j + 1) := by
    dsimp only [failCountDef]
    congr 1
  dsimp only
  exact h.2 j hj
