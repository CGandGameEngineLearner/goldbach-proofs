import Conjectures.TriangleLogSaving.Fb08.Foundation

noncomputable section
namespace FB08
open Finset Filter
open scoped Classical

private def windowPart (b H d a : ℕ) : Finset ℕ :=
  (Icc b (b + H)).filter fun q => q % d = a

private lemma windowPart_card (b H d a : ℕ) :
    (windowPart b H d a).card ≤ H / d + 2 := by
  let t := Icc (b / d) (b / d + H / d + 1)
  have h : (windowPart b H d a).card ≤ t.card := by
    apply card_le_card_of_injOn (fun q => q / d)
    · intro q hq
      have e := mem_Icc.mp (mem_filter.mp hq).1
      exact mem_Icc.mpr ⟨Nat.div_le_div_right e.1,
        (Nat.div_le_div_right e.2).trans (Nat.add_div_le_div_add_div_add_one b H d)⟩
    · intro q hq r hr eq
      have hq' : q % d = a := (mem_filter.mp hq).2
      have hr' : r % d = a := (mem_filter.mp hr).2
      change q / d = r / d at eq
      calc
        q = q % d + d * (q / d) := (Nat.mod_add_div q d).symm
        _ = r % d + d * (r / d) := by rw [hq', hr', eq]
        _ = r := Nat.mod_add_div r d
  unfold t at h
  rw [Nat.card_Icc] at h
  generalize b / d = u, H / d = v at *
  omega

private def windowEnds (m H d a : ℕ) : Finset ℕ :=
  windowPart (m / 2) H d a ∪ windowPart (3 * m / 4) H d a

private lemma windowEnds_card (m H d a : ℕ) (hd : 0 < d) (hdH : d ≤ H) :
    ((windowEnds m H d a).card : ℝ) ≤ 6 * H / (d:ℝ) := by
  have hl : (windowEnds m H d a).card ≤ (H / d + 2) + (H / d + 2) :=
    (card_union_le _ _).trans
      (Nat.add_le_add (windowPart_card _ _ _ _) (windowPart_card _ _ _ _))
  have ho : 1 ≤ H / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hdH)
  have hk : (windowEnds m H d a).card ≤ 6 * (H / d) := by omega
  have hu : ((windowEnds m H d a).card : ℝ) ≤ 6 * ((H / d : ℕ):ℝ) := by
    exact_mod_cast hk
  rw [mul_div_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num))

private lemma windowEnds_eq {X m n H d a q : ℕ}
    (hm : m ≤ n) (hn : n < m + H) (hq : q % d = a)
    (ho : q ∉ windowEnds m H d a) : pw X n q = pw X m q := by
  have he : q ∈ Q n ↔ q ∈ Q m := by
    simp only [windowEnds, windowPart, mem_union, mem_filter, mem_Icc, hq,
      and_true] at ho
    simp only [Q, win, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨_, _, _⟩, hp⟩
      exact ⟨⟨by omega, by omega, by omega⟩, hp⟩
    · rintro ⟨⟨_, _, _⟩, hp⟩
      exact ⟨⟨by omega, by omega, by omega⟩, hp⟩
  simp only [pw, he]

private lemma window_pw_diff {X n m q : ℕ} (hq : q ∈ Icc 1 (2*X)) :
    |pw X n q - pw X m q| ≤ 1 := by
  obtain ⟨ha, hb⟩ := mem_Icc.mp hq
  have ha' : (1:ℝ) ≤ q := by exact_mod_cast ha
  have hb' : (q:ℝ) ≤ 2*X := by exact_mod_cast hb
  have hlog := Real.log_le_log (zero_lt_one.trans_le ha') hb'
  have hn := Real.log_nonneg ha'
  have hp : 0 < L X := by
    unfold L
    linarith
  have h : |Real.log q / L X| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hn hp.le), div_le_iff₀ hp, one_mul]
    unfold L
    linarith
  by_cases h₁ : q ∈ Q n <;> by_cases h₂ : q ∈ Q m <;> simp [pw, h₁, h₂, h]

private lemma window_row_eq {X n : ℕ} (hn : n < 2*X) (v : ℕ → ℝ) (d a : ℕ) :
    (∑ q ∈ (Q n).filter (fun q => q % d = a), pw X n q * v (n-q)) =
      rowSum X (pw X n) v n d a := by
  unfold rowSum
  apply sum_subset
  · intro q hq
    have hp := (mem_filter.mp hq).2
    have hs := (mem_filter.mp (mem_filter.mp hq).1).1
    simp only [win, mem_filter, mem_range] at hs
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hp⟩
  · intro q hq hne
    have h : q ∉ Q n := fun h => hne (mem_filter.mpr ⟨h, (mem_filter.mp hq).2.2⟩)
    simp [pw, h]

private lemma window_row_diff {C : ℝ} {X n m H d a : ℕ} {v : ℕ → ℝ}
    (hc : 0 < C) (hv : ∀ x, |v x| ≤ C)
    (hm : m ≤ n) (hn : n < m + H) (hd : 0 < d) (hdH : d ≤ H) :
    |rowSum X (pw X n) v n d a - rowSum X (pw X m) v n d a| ≤
      6 * C * H * (d:ℝ)⁻¹ := by
  let s := (Icc 1 (2*X)).filter (fun q => q ≤ n ∧ q % d = a)
  let t := s ∩ windowEnds m H d a
  let w := fun q => pw X n q * v (n-q) - pw X m q * v (n-q)
  have he : (∑ q ∈ t, w q) = ∑ q ∈ s, w q := by
    apply sum_subset (inter_subset_left)
    intro q hq hne
    have ho : q ∉ windowEnds m H d a := fun h => hne (mem_inter.mpr ⟨hq,h⟩)
    have hp := windowEnds_eq (X:=X) hm hn (mem_filter.mp hq).2.2 ho
    simp [w, hp]
  have hb : ∀ q ∈ t, |w q| ≤ C := by
    intro q hq
    have hq' := (mem_filter.mp (mem_inter.mp hq).1).1
    unfold w
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul (window_pw_diff hq') (hv _) (abs_nonneg _) zero_le_one).trans
      (le_of_eq (one_mul _))
  unfold rowSum
  rw [← sum_sub_distrib]
  change |∑ q ∈ s, w q| ≤ _
  rw [← he]
  calc
    _ ≤ ∑ q ∈ t, |w q| := abs_sum_le_sum_abs w t
    _ ≤ t.card • C := sum_le_card_nsmul t _ C hb
    _ = (t.card:ℝ) * C := nsmul_eq_mul _ _
    _ ≤ ((windowEnds m H d a).card:ℝ) * C := by
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) hc.le
    _ ≤ (6 * H / (d:ℝ)) * C :=
      mul_le_mul_of_nonneg_right (windowEnds_card m H d a hd hdH) hc.le
    _ = _ := by rw [div_eq_mul_inv]; ring


private lemma window_inv_sum {X n : ℕ} (hx : 0 < X)
    (hl : 1 ≤ Real.log X) (hn : n ∈ E X) :
    (∑ d ∈ J n, (d:ℝ)⁻¹) ≤ 3 * Real.log X := by
  obtain ⟨hxn, hnX⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  have hxx : (X:ℝ) ≤ n := by exact_mod_cast hxn
  have hnX' : (n:ℝ) ≤ 2*X := by exact_mod_cast hnX.le
  have hlog := Real.log_le_log (hx'.trans_le hxx) hnX'
  rw [Real.log_mul (by norm_num) hx'.ne'] at hlog
  have hh := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  calc
    _ ≤ ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ 1 + Real.log n := hh
    _ ≤ _ := by linarith only [hlog, hl, Real.log_two_lt_d9]

private def windowGrid (X H : ℕ) : Finset ℕ :=
  ((range (X / H + 1)).image fun i => X + H * i).filter fun m => m ∈ Ico X (2*X)

private lemma windowGrid_card (X H : ℕ) :
    ((windowGrid X H).card:ℝ) ≤ (X:ℝ)/H + 1 := by
  have h : (windowGrid X H).card ≤ X / H + 1 :=
    (card_filter_le _ _).trans (card_image_le.trans (by rw [card_range]))
  calc
    _ ≤ ((X / H : ℕ):ℝ) + 1 := by exact_mod_cast h
    _ ≤ _ := add_le_add_left Nat.cast_div_le _

private lemma windowGrid_near {X n H : ℕ} (hH : 0 < H) (hn : n ∈ E X) :
    ∃ m ∈ windowGrid X H, m ≤ n ∧ n < m + H := by
  obtain ⟨hxn, hnX⟩ := mem_Ico.mp (mem_filter.mp hn).1
  let i := (n-X) / H
  have hi : H*i + (n-X) % H = n-X := Nat.div_add_mod _ _
  have hr : (n-X) % H < H := Nat.mod_lt _ hH
  refine ⟨X + H*i, ?_, by omega, by omega⟩
  refine mem_filter.mpr ⟨mem_image.mpr ⟨i, ?_, rfl⟩, mem_Ico.mpr ⟨by omega, by omega⟩⟩
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))

private lemma window_ap_of_sum {X H n m : ℕ} {C : ℝ} {v : ℕ → ℝ} {U : ℕ → ℝ}
    (hc : 0 < C) (hv : ∀ x, |v x| ≤ C) (hx : 0 < X) (hl : 1 ≤ Real.log X)
    (hn : n ∈ E X) (hm : m ≤ n) (hnH : n < m + H)
    (hdH : ∀ d ∈ J n, d ≤ H)
    (hu : ∀ d ∈ J n, ∀ a < d, |rowSum X (pw X m) v n d a| ≤ U d)
    (hs : (∑ d ∈ J n, U d) ≤ (X:ℝ)/(Real.log X)^10 / 2)
    (he : 18 * C * H * Real.log X ≤ (X:ℝ)/(Real.log X)^10 / 2) :
    APBound n (fun q => pw X n q * v (n-q)) (X / (Real.log X)^10) := by
  refine ⟨fun d => U d + 6*C*H*(d:ℝ)⁻¹, ?_, ?_⟩
  · rw [sum_add_distrib, ← mul_sum]
    have hi := mul_le_mul_of_nonneg_left (window_inv_sum hx hl hn)
      (show 0 ≤ 6*C*H by positivity)
    linarith only [hi, hs, he]
  · intro d hd a ha
    have hnx := (mem_Ico.mp (mem_filter.mp hn).1).2
    rw [window_row_eq hnx]
    have hb := window_row_diff (X:=X) (a:=a) hc hv hm hnH (Nat.zero_lt_of_lt ha) (hdH d hd)
    have ht := abs_add_le (rowSum X (pw X m) v n d a)
      (rowSum X (pw X n) v n d a - rowSum X (pw X m) v n d a)
    rw [add_sub_cancel] at ht
    exact ht.trans (add_le_add (hu d hd a ha) hb)


private lemma window_markov {X : ℕ} {y B : ℝ} (hy : 0 < y) {loss : ℕ → ℝ}
    (hpos : ∀ n ∈ E X, 0 ≤ loss n) (htot : (∑ n ∈ E X, loss n) ≤ B * y) :
    ∃ T ⊆ E X, (((E X) \ T).card:ℝ) ≤ B ∧ ∀ n ∈ T, loss n ≤ y := by
  let T := (E X).filter fun n => loss n ≤ y
  refine ⟨T, filter_subset _ _, ?_, fun n hn => (mem_filter.mp hn).2⟩
  apply le_of_mul_le_mul_right _ hy
  calc
    _ = ∑ _n ∈ E X \ T, y := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ E X \ T, loss n := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hnE, hnT⟩ := mem_sdiff.mp hn
      exact le_of_not_ge (fun h => hnT (mem_filter.mpr ⟨hnE, h⟩))
    _ ≤ ∑ n ∈ E X, loss n := sum_le_sum_of_subset_of_nonneg
      sdiff_subset (fun n hn _ => hpos n hn)
    _ ≤ _ := htot

private lemma window_select {X H : ℕ} {C δ : ℝ} {v : ℕ → ℝ}
    (hc : 0 < C) (hv : ∀ x, |v x| ≤ C) (hx : 0 < X) (hl : 1 ≤ Real.log X)
    (hH : 0 < H) (hdH : ∀ n ∈ E X, ∀ d ∈ J n, d ≤ H)
    (he : 18 * C * H * Real.log X ≤ (X:ℝ)/(Real.log X)^10 / 2)
    (ht : ((windowGrid X H).card:ℝ) * ((X:ℝ)^2 / (Real.log X)^40) ≤
      δ * X * ((X:ℝ)/(Real.log X)^10 / 2))
    (hrows : ∀ m ∈ Ico X (2*X), AllRows X (pw X m) v ((X:ℝ)^2 / (Real.log X)^40)) :
    ∃ T ⊆ E X, (((E X) \ T).card:ℝ) ≤ δ * X ∧
      ∀ n ∈ T, APBound n (fun q => pw X n q * v (n-q)) (X / (Real.log X)^10) := by
  have hall : ∀ m, ∃ U : ℕ → ℕ → ℝ, m ∈ windowGrid X H →
      (∑ n ∈ E X, ∑ d ∈ J n, U n d) ≤ (X:ℝ)^2 / (Real.log X)^40 ∧
      ∀ n ∈ E X, ∀ d ∈ J n, ∀ a < d, |rowSum X (pw X m) v n d a| ≤ U n d := by
    intro m
    by_cases hm : m ∈ windowGrid X H
    · obtain ⟨U, hs, hu⟩ := hrows m (mem_filter.mp hm).2
      exact ⟨U, fun _ => ⟨hs, hu⟩⟩
    · exact ⟨0, fun h => (hm h).elim⟩
  choose U hu using hall
  let row : ℕ → ℕ → ℝ := fun m n => ∑ d ∈ J n, U m n d
  let loss : ℕ → ℝ := fun n => ∑ m ∈ windowGrid X H, row m n
  have hrow : ∀ n ∈ E X, ∀ m ∈ windowGrid X H, 0 ≤ row m n := by
    intro n hn m hm
    apply sum_nonneg
    intro d hd
    have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    exact (abs_nonneg _).trans ((hu m hm).2 n hn d hd 0 hd0)
  have hs : (∑ n ∈ E X, loss n) ≤ δ * X * ((X:ℝ)/(Real.log X)^10 / 2) := by
    unfold loss
    rw [sum_comm]
    refine le_trans ?_ ht
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun m hm => (hu m hm).1)
  have hy : 0 < (X:ℝ)/(Real.log X)^10 / 2 := by
    have : 0 < Real.log X := zero_lt_one.trans_le hl
    positivity
  obtain ⟨T, hT, hbad, hgood⟩ :=
    window_markov hy (fun n hn => sum_nonneg (hrow n hn)) hs
  refine ⟨T, hT, hbad, ?_⟩
  intro n hn
  have hnx := hT hn
  obtain ⟨m, hm, hmn, hnH⟩ := windowGrid_near hH hnx
  have hsum : row m n ≤ loss n := single_le_sum (hrow n hnx) hm
  exact window_ap_of_sum hc hv hx hl hnx hmn hnH (hdH n hnx) ((hu m hm).2 n hnx)
    (hsum.trans (hgood n hn)) he


private lemma window_logSmall :
    ∀ᶠ X : ℕ in atTop, 2 * (Real.log X)^28 ≤ (X:ℝ) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n:=28)).def
    (show 0 < (1/2:ℝ) by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h] with X he
  change ‖(Real.log X)^28‖ ≤ 1/2 * ‖(X:ℝ)‖ at he
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ X from Nat.cast_nonneg X)] at he
  linarith only [he, le_abs_self ((Real.log X)^28)]

private lemma window_d_le {X n d : ℕ} {l : ℝ} (hl : 1 ≤ l) (hB : 2*l^28 ≤ X)
    (hn : n ∈ E X) (hd : d ∈ J n) : d ≤ ⌊(X:ℝ)/l^14⌋₊ := by
  have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hd4 : d^4 ≤ n := (mem_filter.mp hd).2
  have hnX : n < 2*X := (mem_Ico.mp (mem_filter.mp hn).1).2
  have hd2 : d^2 ≤ 2*X :=
    (pow_le_pow_right₀ hd1 (show 2 ≤ 4 by decide)).trans (hd4.trans hnX.le)
  have hd2' : (d:ℝ)^2 ≤ 2*X := by exact_mod_cast hd2
  have hl0 := zero_lt_one.trans_le hl
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ = (d:ℝ)^2 * l^28 := by ring
    _ ≤ 2*X * l^28 := mul_le_mul_of_nonneg_right hd2' (by positivity)
    _ = X * (2*l^28) := by ring
    _ ≤ (X:ℝ) * X := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by ring

private lemma window_floor {X : ℕ} {l : ℝ} (hl : 1 ≤ l) (hB : 2*l^28 ≤ X) :
    0 < ⌊(X:ℝ)/l^14⌋₊ ∧
      ((windowGrid X ⌊(X:ℝ)/l^14⌋₊).card:ℝ) ≤ 3*l^14 := by
  let H := ⌊(X:ℝ)/l^14⌋₊
  have hl0 := zero_lt_one.trans_le hl
  have hl1 : 1 ≤ l^14 := one_le_pow₀ hl
  have hl2 : l^14 ≤ l^28 := pow_le_pow_right₀ hl (by decide)
  have hH : 1 ≤ H := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (by positivity)]
    linarith only [hl1, hl2, hB]
  have hHr : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hdiv : (X:ℝ) / H ≤ 2*l^14 := by
    rw [div_le_iff₀ (zero_lt_one.trans_le hHr)]
    have hu : (X:ℝ)/l^14 < (H:ℝ)+1 := Nat.lt_floor_add_one _
    have hv : (X:ℝ)/l^14 ≤ 2*H := by linarith only [hu, hHr]
    have hw := (div_le_iff₀ (by positivity : 0 < l^14)).mp hv
    linarith only [hw]
  exact ⟨hH, (windowGrid_card X H).trans (by linarith only [hdiv, hl1])⟩

private lemma window_cost {x l C : ℝ} (hx : 0 < x)
    (hl : 1 ≤ l) (hc : 0 < C) (hC : 36*C ≤ l) :
    18 * C * (⌊x/l^14⌋₊:ℝ) * l ≤ x/l^10 / 2 := by
  have hl0 := zero_lt_one.trans_le hl
  have h₁ : 36*C ≤ l^3 :=
    hC.trans (by simpa using pow_le_pow_right₀ hl (show 1 ≤ 3 by decide))
  calc
    _ ≤ 18 * C * (x/l^14) * l := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ = 36*C*x / (2*l^13) := by field_simp; ring
    _ ≤ l^3*x / (2*l^13) := by gcongr
    _ = _ := by field_simp

private lemma window_budget {x l δ k : ℝ} (hx : 0 < x)
    (hl : 1 ≤ l) (hd : 0 < δ) (hδ : 6/δ ≤ l) (hk : k ≤ 3*l^14) :
    k * (x^2 / l^40) ≤ δ * x * (x/l^10 / 2) := by
  have hl0 := zero_lt_one.trans_le hl
  have h₁ : 6 ≤ l^16 * δ := by
    have h₂ : l ≤ l^16 := by
      simpa using pow_le_pow_right₀ hl (show 1 ≤ 16 by decide)
    exact (div_le_iff₀ hd).mp (hδ.trans h₂)
  calc
    _ ≤ 3*l^14 * (x^2 / l^40) := by gcongr
    _ = 6*x^2 / (2*l^26) := by field_simp; ring
    _ ≤ l^16*δ*x^2 / (2*l^26) := by gcongr
    _ = _ := by field_simp

theorem many_rows (C δ : ℝ) (hc : 0 < C) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ v : ℕ → ℝ, (∀ x, |v x| ≤ C) →
    (∀ m ∈ Finset.Ico X (2*X), AllRows X (pw X m) v ((X:ℝ)^2 / (Real.log X)^40)) →
    ∃ T ⊆ E X, (((E X) \ T).card:ℝ) ≤ δ * X ∧
      ∀ n ∈ T, APBound n (fun q => pw X n q * v (n-q)) (X / (Real.log X)^10) := by
  have hg : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ), window_logSmall,
    hg.eventually (eventually_ge_atTop 1),
    hg.eventually (eventually_ge_atTop (36*C)),
    hg.eventually (eventually_ge_atTop (6/δ))] with X hx hB hl hC hδ
  intro v hv ha
  have hx' : 0 < (X:ℝ) := by exact_mod_cast hx
  obtain ⟨hH, hk⟩ := window_floor hl hB
  exact window_select hc hv hx hl hH (fun _ hn _ hd' => window_d_le hl hB hn hd')
    (window_cost hx' hl hc hC) (window_budget hx' hl hd hδ hk) ha

end FB08
end
