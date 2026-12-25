import Mathlib

private lemma stepR_nonneg {α : Type} (P : α → ℝ) (D : ℕ → α → ℝ)
    (hP : ∀ x, 0 ≤ P x) (x : α) (k : ℕ) :
    0 ≤ (Nat.rec (P x, max (D 1 x - P x) 0)
      (fun n prev => (prev.2, max (prev.1 - D (n + 2) x) 0)) k : ℝ × ℝ).1 ∧
    0 ≤ (Nat.rec (P x, max (D 1 x - P x) 0)
      (fun n prev => (prev.2, max (prev.1 - D (n + 2) x) 0)) k : ℝ × ℝ).2 := by
  induction k with
  | zero =>
    exact ⟨hP x, le_max_right _ _⟩
  | succ n ih =>
    exact ⟨ih.2, le_max_right _ _⟩

private lemma part1_telescoping {α : Type} (P : α → ℝ) (D : ℕ → α → ℝ)
    (hP : ∀ x, 0 ≤ P x) (hD : ∀ n x, 0 ≤ D n x) (k : ℕ) (x y : α) :
    (Nat.rec (D 1 x * P y)
      (fun k prev => prev -
        if Even (k + 2) then
          (Nat.rec (P x, max (D 1 x - P x) 0)
            (fun n prev => (prev.2, max (prev.1 - D (n + 2) x) 0)) k : ℝ × ℝ).2 * D (k + 2) y
        else
          D (k + 2) x *
            (Nat.rec (P y, max (D 1 y - P y) 0)
              (fun n prev => (prev.2, max (prev.1 - D (n + 2) y) 0)) k : ℝ × ℝ).2) k : ℝ) ≤
      P x * P y +
        if Even k then
          (Nat.rec (P x, max (D 1 x - P x) 0)
            (fun n prev => (prev.2, max (prev.1 - D (n + 2) x) 0)) k : ℝ × ℝ).2 *
          (Nat.rec (P y, max (D 1 y - P y) 0)
            (fun n prev => (prev.2, max (prev.1 - D (n + 2) y) 0)) k : ℝ × ℝ).1
        else
          (Nat.rec (P x, max (D 1 x - P x) 0)
            (fun n prev => (prev.2, max (prev.1 - D (n + 2) x) 0)) k : ℝ × ℝ).1 *
          (Nat.rec (P y, max (D 1 y - P y) 0)
            (fun n prev => (prev.2, max (prev.1 - D (n + 2) y) 0)) k : ℝ × ℝ).2 := by
  induction k with
  | zero =>
    have he : Even (0 : ℕ) := by decide
    simp only [he, ↓reduceIte]
    have h1 : D 1 x - P x ≤ max (D 1 x - P x) 0 := le_max_left _ _
    have hpy : 0 ≤ P y := hP y
    have hm : (D 1 x - P x) * P y ≤ max (D 1 x - P x) 0 * P y :=
      mul_le_mul_of_nonneg_right h1 hpy
    change D 1 x * P y ≤ P x * P y + max (D 1 x - P x) 0 * P y
    linarith
  | succ k ih =>
    have hstep := stepR_nonneg P D hP
    set Rx : ℝ × ℝ := Nat.rec (P x, max (D 1 x - P x) 0)
      (fun n prev => (prev.2, max (prev.1 - D (n + 2) x) 0)) k
    set Ry : ℝ × ℝ := Nat.rec (P y, max (D 1 y - P y) 0)
      (fun n prev => (prev.2, max (prev.1 - D (n + 2) y) 0)) k
    have hRx1 : 0 ≤ Rx.1 := (hstep x k).1
    have hRx2 : 0 ≤ Rx.2 := (hstep x k).2
    have hRy1 : 0 ≤ Ry.1 := (hstep y k).1
    have hRy2 : 0 ≤ Ry.2 := (hstep y k).2
    by_cases hk : Even k
    · have hk2 : Even (k + 2) := hk.add (by decide)
      have hk1 : ¬ Even (k + 1) := by
        intro h
        exact absurd (Nat.even_add_one.mp h) (not_not.mpr hk)
      simp only [hk, ↓reduceIte] at ih
      simp only [hk2, hk1, ↓reduceIte]
      have h1 : Ry.1 - D (k + 2) y ≤ max (Ry.1 - D (k + 2) y) 0 := le_max_left _ _
      have hm : Rx.2 * (Ry.1 - D (k + 2) y) ≤ Rx.2 * max (Ry.1 - D (k + 2) y) 0 :=
        mul_le_mul_of_nonneg_left h1 hRx2
      have hih : _ ≤ P x * P y + Rx.2 * Ry.1 := ih
      change _ - Rx.2 * D (k + 2) y ≤ P x * P y + Rx.2 * max (Ry.1 - D (k + 2) y) 0
      linarith
    · have hk2 : ¬ Even (k + 2) := by
        intro h
        rcases h with ⟨m, hm⟩
        apply hk
        refine ⟨m - 1, ?_⟩
        omega
      have hk1 : Even (k + 1) := Nat.even_add_one.mpr hk
      simp only [hk, ↓reduceIte] at ih
      simp only [hk2, hk1, ↓reduceIte]
      have h1 : Rx.1 - D (k + 2) x ≤ max (Rx.1 - D (k + 2) x) 0 := le_max_left _ _
      have hm : (Rx.1 - D (k + 2) x) * Ry.2 ≤ max (Rx.1 - D (k + 2) x) 0 * Ry.2 :=
        mul_le_mul_of_nonneg_right h1 hRy2
      have hih : _ ≤ P x * P y + Rx.1 * Ry.2 := ih
      change _ - D (k + 2) x * Ry.2 ≤ P x * P y + max (Rx.1 - D (k + 2) x) 0 * Ry.2
      linarith

private lemma part2_wooley_iff (k j : ℕ) (t : ℝ) (hj : 1 ≤ j) :
    1 - ((j + 1 : ℝ) - (k : ℝ) * t) / ((((j + 1) * (j + 1 + 1) : ℕ) : ℝ) / 2) <
      1 - ((j : ℝ) - (k : ℝ) * t) / (((j * (j + 1) : ℕ) : ℝ) / 2) ↔
      (j : ℝ) < 2 * (k : ℝ) * t := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
  have hj1pos : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  have hj2pos : (0 : ℝ) < (j : ℝ) + 2 := by linarith
  have hcast1 : (((j * (j + 1) : ℕ) : ℝ) / 2) = (j : ℝ) * ((j : ℝ) + 1) / 2 := by
    push_cast
    ring
  have hcast2 : ((((j + 1) * (j + 1 + 1) : ℕ) : ℝ) / 2) = ((j : ℝ) + 1) * ((j : ℝ) + 2) / 2 := by
    push_cast
    ring
  rw [hcast1, hcast2]
  have hd1 : (0 : ℝ) < (j : ℝ) * ((j : ℝ) + 1) / 2 := by positivity
  have hd2 : (0 : ℝ) < ((j : ℝ) + 1) * ((j : ℝ) + 2) / 2 := by positivity
  have hdiff :
      (1 - ((j : ℝ) - (k : ℝ) * t) / ((j : ℝ) * ((j : ℝ) + 1) / 2)) -
        (1 - ((j + 1 : ℝ) - (k : ℝ) * t) / (((j : ℝ) + 1) * ((j : ℝ) + 2) / 2)) =
      2 * (2 * (k : ℝ) * t - (j : ℝ)) / ((j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
    field_simp
    ring
  have hden : (0 : ℝ) < (j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) := by positivity
  constructor
  · intro hlt
    have hpos : 0 < 2 * (2 * (k : ℝ) * t - (j : ℝ)) / ((j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
      linarith
    have hnum : 0 < 2 * (2 * (k : ℝ) * t - (j : ℝ)) := by
      exact (div_pos_iff_of_pos_right hden).mp hpos
    linarith
  · intro hlt
    have hnum : 0 < 2 * (2 * (k : ℝ) * t - (j : ℝ)) := by linarith
    have hpos : 0 < 2 * (2 * (k : ℝ) * t - (j : ℝ)) / ((j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2)) :=
      div_pos hnum hden
    linarith

private lemma part2_wooley_k5 (k : ℕ) (hk : 5 ≤ k) :
    1 - ((k : ℝ) - (k : ℝ) * (29 / 225 : ℝ)) / (((k * (k + 1) : ℕ) : ℝ) / 2) <
      1 - 1 / ((k : ℝ) + 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hcast : (((k * (k + 1) : ℕ) : ℝ) / 2) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
    push_cast
    ring
  rw [hcast]
  have hdiff :
      (1 - 1 / ((k : ℝ) + 1)) -
        (1 - ((k : ℝ) - (k : ℝ) * (29 / 225 : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1) / 2)) =
      (167 / 225 : ℝ) / ((k : ℝ) + 1) := by
    field_simp
    ring
  have hpos : (0 : ℝ) < (167 / 225 : ℝ) / ((k : ℝ) + 1) := by positivity
  linarith

private lemma part3_conic_pell {R : Type} [CommRing R] (a b c d e f u v : R)
    (heq : a * u ^ 2 + b * u * v + c * v ^ 2 + d * u + e * v + f = 0) :
    let Delta : R := b ^ 2 - 4 * a * c
    let B : R := 2 * b * d - 4 * a * e
    let D : R := d ^ 2 - 4 * a * f
    (2 * Delta * v + B) ^ 2 - Delta * (2 * (2 * a * u + b * v + d)) ^ 2 = B ^ 2 - 4 * Delta * D ∧
    B ^ 2 - 4 * Delta * D = -16 * a * (4 * a * c * f + b * d * e - a * e ^ 2 - c * d ^ 2 - b ^ 2 * f) := by
  dsimp only
  constructor
  · linear_combination -16 * a * (b ^ 2 - 4 * a * c) * heq
  · ring

private lemma diff_poly_coeff_top (phi : Polynomial ℤ) (h v : ℤ)
    (hdeg : 2 ≤ phi.natDegree) (hv : v ≠ 0) :
    let Q := phi.comp (Polynomial.X + Polynomial.C v) - phi - Polynomial.C h
    Q.coeff (phi.natDegree - 1) = (phi.natDegree : ℤ) * phi.leadingCoeff * v ∧
    ∀ m, phi.natDegree - 1 < m → Q.coeff m = 0 := by
  set k := phi.natDegree
  have hk2 : 2 ≤ k := hdeg
  have hsum : phi = ∑ i ∈ Finset.range (k + 1), Polynomial.C (phi.coeff i) * Polynomial.X ^ i := by
    exact phi.as_sum_range_C_mul_X_pow
  have hcomp_eq :
      phi.comp (Polynomial.X + Polynomial.C v) - phi =
        ∑ i ∈ Finset.range (k + 1),
          Polynomial.C (phi.coeff i) * ((Polynomial.X + Polynomial.C v) ^ i - Polynomial.X ^ i) := by
    conv_lhs => rw [hsum]
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    ring
  have hcoeff_binom : ∀ (i m : ℕ),
      ((Polynomial.X + Polynomial.C v) ^ i - Polynomial.X ^ i).coeff m =
        if m < i then ((Nat.choose i m : ℕ) : ℤ) * v ^ (i - m) else 0 := by
    intro i m
    rw [Polynomial.coeff_sub, add_pow]
    have hl : (∑ j ∈ Finset.range (i + 1),
        Polynomial.X ^ j * Polynomial.C v ^ (i - j) * (Nat.choose i j : Polynomial ℤ)).coeff m =
      ∑ j ∈ Finset.range (i + 1),
        (Polynomial.X ^ j * Polynomial.C v ^ (i - j) * (Nat.choose i j : Polynomial ℤ)).coeff m := by
      exact map_sum (Polynomial.lcoeff ℤ m) _ _
    rw [hl]
    have hX : (Polynomial.X ^ i : Polynomial ℤ).coeff m = if i = m then 1 else 0 := by
      rw [Polynomial.coeff_X_pow]
      by_cases him : i = m
      · subst him; simp
      · have hmi : m ≠ i := Ne.symm him
        simp [him, hmi]
    have hterm : ∀ j ∈ Finset.range (i + 1),
        (Polynomial.X ^ j * Polynomial.C v ^ (i - j) * (Nat.choose i j : Polynomial ℤ)).coeff m =
          if j = m then ((Nat.choose i j : ℕ) : ℤ) * v ^ (i - j) else 0 := by
      intro j _
      rw [← map_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ j),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hjm : j = m
      · subst hjm; simp [mul_comm]
      · have hmj : m ≠ j := Ne.symm hjm
        simp [hjm, hmj]
    have hsumj :
        (∑ j ∈ Finset.range (i + 1),
          (Polynomial.X ^ j * Polynomial.C v ^ (i - j) * (Nat.choose i j : Polynomial ℤ)).coeff m) =
        if m ≤ i then ((Nat.choose i m : ℕ) : ℤ) * v ^ (i - m) else 0 := by
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_range, Nat.lt_succ_iff]
    rw [hsumj, hX]
    by_cases hlt : m < i
    · have hle : m ≤ i := le_of_lt hlt
      have hne : i ≠ m := ne_of_gt hlt
      simp only [hle, hne, hlt, ↓reduceIte, sub_zero]
    · by_cases heq : i = m
      · subst heq
        simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
          lt_irrefl, sub_self, Nat.cast_one]
      · have hnle : ¬ m ≤ i := by omega
        simp only [hnle, heq, hlt, ↓reduceIte, sub_self]
  have hQ_coeff : ∀ m, 0 < m →
      (phi.comp (Polynomial.X + Polynomial.C v) - phi - Polynomial.C h).coeff m =
        ∑ i ∈ Finset.range (k + 1),
          phi.coeff i * (if m < i then ((Nat.choose i m : ℕ) : ℤ) * v ^ (i - m) else 0) := by
    intro m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero (ne_of_gt hm), sub_zero, hcomp_eq]
    change (Polynomial.lcoeff ℤ m) (∑ i ∈ Finset.range (k + 1), Polynomial.C (phi.coeff i) * ((Polynomial.X + Polynomial.C v) ^ i - Polynomial.X ^ i)) = _
    rw [map_sum (Polynomial.lcoeff ℤ m)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (Polynomial.C (phi.coeff i) * ((Polynomial.X + Polynomial.C v) ^ i - Polynomial.X ^ i)).coeff m = _
    rw [Polynomial.coeff_C_mul, hcoeff_binom]
  dsimp only
  constructor
  · rw [hQ_coeff (k - 1) (by omega)]
    rw [Finset.sum_eq_single k]
    · have hlt : k - 1 < k := by omega
      have hsub : k - (k - 1) = 1 := by omega
      have hch : Nat.choose k (k - 1) = k := by
        rw [← Nat.choose_symm (by omega : k - 1 ≤ k), hsub, Nat.choose_one_right]
      simp only [hlt, ↓reduceIte, hch, hsub, pow_one]
      rw [Polynomial.leadingCoeff]
      ring
    · intro i hi hik
      have hile : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hnotlt : ¬ k - 1 < i := by omega
      simp only [hnotlt, ↓reduceIte, mul_zero]
    · intro hkmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hkmem
  · intro m hm
    rw [hQ_coeff m (by omega)]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hile : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnotlt : ¬ m < i := by omega
    simp only [hnotlt, ↓reduceIte, mul_zero]

private lemma part4_diff_natDegree (phi : Polynomial ℤ) (h : ℤ)
    (hdeg : 2 ≤ phi.natDegree) (hlc : 0 < phi.leadingCoeff) (v : ℤ) (hv : v ≠ 0) :
    (phi.comp (Polynomial.X + Polynomial.C v) - phi - Polynomial.C h).natDegree = phi.natDegree - 1 := by
  set Q := phi.comp (Polynomial.X + Polynomial.C v) - phi - Polynomial.C h
  obtain ⟨htop, hzero⟩ := diff_poly_coeff_top phi h v hdeg hv
  have hne : Q.coeff (phi.natDegree - 1) ≠ 0 := by
    rw [htop]
    have hk_ne : (phi.natDegree : ℤ) ≠ 0 := by exact_mod_cast (show phi.natDegree ≠ 0 by omega)
    exact mul_ne_zero (mul_ne_zero hk_ne (ne_of_gt hlc)) hv
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ hne
  exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hzero

private lemma int_eval_sub_dvd (phi : Polynomial ℤ) (x y : ℤ) :
    x - y ∣ phi.eval x - phi.eval y := by
  exact Polynomial.sub_dvd_eval_sub x y phi

private lemma part4_card_bound (phi : Polynomial ℤ) (h : ℤ)
    (hdeg : 2 ≤ phi.natDegree) (hlc : 0 < phi.leadingCoeff) (hh : h ≠ 0) (S : Finset ℤ) :
    ((S ×ˢ S).filter (fun xy => phi.eval xy.1 - phi.eval xy.2 = h)).card ≤
      2 * (phi.natDegree - 1) * (Int.natAbs h).divisors.card := by
  set pairs := (S ×ˢ S).filter (fun xy => phi.eval xy.1 - phi.eval xy.2 = h)
  set divs : Finset ℤ := (Int.natAbs h).divisors.biUnion (fun d => {(d : ℤ), -(d : ℤ)})
  have hdivs_card : divs.card ≤ 2 * (Int.natAbs h).divisors.card := by
    calc
      divs.card ≤ ∑ d ∈ (Int.natAbs h).divisors, ({(d : ℤ), -(d : ℤ)} : Finset ℤ).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ (Int.natAbs h).divisors, 2 := by
        refine Finset.sum_le_sum fun d _ => ?_
        exact Finset.card_le_two
      _ = 2 * (Int.natAbs h).divisors.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hmaps : ∀ xy ∈ pairs, xy.1 - xy.2 ∈ divs := by
    intro xy hxy
    have heq : phi.eval xy.1 - phi.eval xy.2 = h := (Finset.mem_filter.mp hxy).2
    have hdvd : xy.1 - xy.2 ∣ h := by
      rw [← heq]
      exact int_eval_sub_dvd phi xy.1 xy.2
    have hnat_dvd : (xy.1 - xy.2).natAbs ∣ h.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
    have hmem_div : (xy.1 - xy.2).natAbs ∈ (Int.natAbs h).divisors :=
      Nat.mem_divisors.mpr ⟨hnat_dvd, Int.natAbs_ne_zero.mpr hh⟩
    rw [Finset.mem_biUnion]
    refine ⟨(xy.1 - xy.2).natAbs, hmem_div, ?_⟩
    rcases Int.natAbs_eq (xy.1 - xy.2) with hpos | hneg
    · exact Finset.mem_insert.mpr (Or.inl hpos)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by linarith)))
  have hpart : pairs.card = ∑ v ∈ divs, (pairs.filter (fun xy => xy.1 - xy.2 = v)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext xy
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hxy
        exact ⟨xy.1 - xy.2, hmaps xy hxy, hxy, rfl⟩
      · rintro ⟨_, _, hxy, _⟩
        exact hxy
    · intro v1 _ v2 _ hne
      change Disjoint (pairs.filter (fun xy => xy.1 - xy.2 = v1))
        (pairs.filter (fun xy => xy.1 - xy.2 = v2))
      rw [Finset.disjoint_left]
      intro xy h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfiber : ∀ v ∈ divs, (pairs.filter (fun xy => xy.1 - xy.2 = v)).card ≤ phi.natDegree - 1 := by
    intro v hv
    by_cases hv0 : v = 0
    · have hemp : pairs.filter (fun xy => xy.1 - xy.2 = v) = ∅ := by
        ext xy
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hxy, hsub⟩
        have heq_xy : xy.1 = xy.2 := sub_eq_zero.mp (hsub.trans hv0)
        have hphi : phi.eval xy.1 - phi.eval xy.2 = h := (Finset.mem_filter.mp hxy).2
        rw [heq_xy, sub_self] at hphi
        exact hh hphi.symm
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · set Q := phi.comp (Polynomial.X + Polynomial.C v) - phi - Polynomial.C h
      have hQdeg : Q.natDegree = phi.natDegree - 1 := part4_diff_natDegree phi h hdeg hlc v hv0
      have hQne : Q ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hQdeg
        omega
      let img := (pairs.filter (fun xy => xy.1 - xy.2 = v)).image Prod.snd
      have hinj : Set.InjOn Prod.snd (pairs.filter (fun xy => xy.1 - xy.2 = v) : Set (ℤ × ℤ)) := by
        intro p1 hp1 p2 hp2 hsnd
        have h1 : p1.1 - p1.2 = v := (Finset.mem_filter.mp hp1).2
        have h2 : p2.1 - p2.2 = v := (Finset.mem_filter.mp hp2).2
        ext
        · linarith
        · exact hsnd
      have hcard_eq : (pairs.filter (fun xy => xy.1 - xy.2 = v)).card = img.card :=
        (Finset.card_image_of_injOn hinj).symm
      have hsub_roots : img ⊆ Q.roots.toFinset := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨xy, hxy, rfl⟩
        have hmem_p : xy ∈ pairs := (Finset.mem_filter.mp hxy).1
        have hsub : xy.1 - xy.2 = v := (Finset.mem_filter.mp hxy).2
        have hx : xy.1 = xy.2 + v := by linarith
        have hphi : phi.eval xy.1 - phi.eval xy.2 = h := (Finset.mem_filter.mp hmem_p).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot]
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C, ← hx]
        linarith
      calc
        (pairs.filter (fun xy => xy.1 - xy.2 = v)).card = img.card := hcard_eq
        _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
        _ = phi.natDegree - 1 := hQdeg
  calc
    pairs.card = ∑ v ∈ divs, (pairs.filter (fun xy => xy.1 - xy.2 = v)).card := hpart
    _ ≤ ∑ _v ∈ divs, (phi.natDegree - 1) := Finset.sum_le_sum hfiber
    _ = (phi.natDegree - 1) * divs.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ (phi.natDegree - 1) * (2 * (Int.natAbs h).divisors.card) :=
      Nat.mul_le_mul_left _ hdivs_card
    _ = 2 * (phi.natDegree - 1) * (Int.natAbs h).divisors.card := by ring

theorem Conjectures.Goldbach.RoughPolynomialWooleyConicPellAndTelescoping : (by
  classical
  let stepR {α : Type} (P : α → ℝ) (D : ℕ → α → ℝ) (x : α) : ℕ → ℝ × ℝ :=
    Nat.rec (P x, max (D 1 x - P x) 0)
      (fun n prev => (prev.2, max (prev.1 - D (n + 2) x) 0))
  let phiT {α : Type} (P : α → ℝ) (D : ℕ → α → ℝ) (x y : α) : ℕ → ℝ :=
    Nat.rec (D 1 x * P y)
      (fun k prev => prev -
        if Even (k + 2) then (stepR P D x k).2 * D (k + 2) y else D (k + 2) x * (stepR P D y k).2)
  let tri (j : ℕ) : ℝ := ((j * (j + 1) : ℕ) : ℝ) / 2
  exact
    (∀ {α : Type} (P : α → ℝ) (D : ℕ → α → ℝ),
      (∀ x, 0 ≤ P x) → (∀ n x, 0 ≤ D n x) →
      ∀ (k : ℕ) (x y : α),
        phiT P D x y k ≤
          P x * P y + if Even k then (stepR P D x k).2 * (stepR P D y k).1 else (stepR P D x k).1 * (stepR P D y k).2) ∧
    ((∀ (k j : ℕ) (t : ℝ), 1 ≤ k → 1 ≤ j → 0 < t →
      (1 - ((j + 1 : ℝ) - (k : ℝ) * t) / tri (j + 1) < 1 - ((j : ℝ) - (k : ℝ) * t) / tri j ↔
        (j : ℝ) < 2 * (k : ℝ) * t)) ∧
      (∀ k : ℕ, 5 ≤ k →
        1 - ((k : ℝ) - (k : ℝ) * (29 / 225 : ℝ)) / tri k < 1 - 1 / ((k : ℝ) + 1))) ∧
    (∀ {R : Type} [CommRing R] (a b c d e f u v : R),
      a * u ^ 2 + b * u * v + c * v ^ 2 + d * u + e * v + f = 0 →
      let Delta : R := b ^ 2 - 4 * a * c
      let B : R := 2 * b * d - 4 * a * e
      let D : R := d ^ 2 - 4 * a * f
      (2 * Delta * v + B) ^ 2 - Delta * (2 * (2 * a * u + b * v + d)) ^ 2 = B ^ 2 - 4 * Delta * D ∧
      B ^ 2 - 4 * Delta * D = -16 * a * (4 * a * c * f + b * d * e - a * e ^ 2 - c * d ^ 2 - b ^ 2 * f)) ∧
    (∀ (phi : Polynomial ℤ) (h : ℤ), 2 ≤ phi.natDegree → 0 < phi.leadingCoeff → h ≠ 0 →
      (∀ v : ℤ, v ≠ 0 →
        (phi.comp (Polynomial.X + Polynomial.C v) - phi - Polynomial.C h).natDegree = phi.natDegree - 1) ∧
      (∀ S : Finset ℤ,
        ((S ×ˢ S).filter (fun xy => phi.eval xy.1 - phi.eval xy.2 = h)).card ≤
          2 * (phi.natDegree - 1) * (Int.natAbs h).divisors.card))) := by
  classical
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro α P D hP hD k x y
    exact part1_telescoping P D hP hD k x y
  · intro k j t _ hj _
    exact part2_wooley_iff k j t hj
  · intro k hk
    exact part2_wooley_k5 k hk
  · intro R _ a b c d e f u v heq
    exact part3_conic_pell a b c d e f u v heq
  · intro phi h hdeg hlc hh
    exact ⟨fun v hv => part4_diff_natDegree phi h hdeg hlc v hv,
      fun S => part4_card_bound phi h hdeg hlc hh S⟩
