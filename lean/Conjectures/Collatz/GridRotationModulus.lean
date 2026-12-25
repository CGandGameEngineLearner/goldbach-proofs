import Mathlib

/- Quantitative oscillation for a circle rotation.
   The block strategy follows the task brief for L-collatz-grid-rotation-modulus.
   We compare every orbit block with the same grid by two applications
   of a variation estimate on interleaved samples. -/

namespace CollatzRotation

open Finset

def Variation (g : ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ m : ℕ, ∀ x : ℕ → ℝ, (∀ i : ℕ, i < m → x i ≤ x (i + 1)) → x m ≤ x 0 + 1 →
    (∑ i ∈ range m, |g (x (i + 1)) - g (x i)|) ≤ d

def Regular (H : ℝ → ℝ) : Prop :=
  Function.Periodic H 1 ∧ ∀ x y, |H x - H y| ≤ |x - y|

def Separated (a c : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ p : ℤ, c ≤ |(q : ℝ) * a - p| * (q : ℝ) ^ (9 / 2 : ℝ)

noncomputable def grid (g : ℝ → ℝ) (q : ℕ) (b : ℝ) := ∑ j ∈ range q, g (b + j / (q : ℝ))

variable {a c d : ℝ} {g H : ℝ → ℝ} {q : ℕ} {p : ℤ}

lemma residue (hq : 0 < q) (hp : p.natAbs.Coprime q) (k : ℤ) :
    ∃ i : ℕ, i < q ∧ ∃ l : ℤ, (i : ℤ) * p = k + q * l := by
  have he := Int.gcd_eq_gcd_ab p q
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, hp.gcd_eq_one, Nat.cast_one] at he
  let u := k * p.gcdA q
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hl := Int.emod_lt_of_pos u hq'
  refine ⟨(u % q).toNat, by omega, -k * p.gcdB q - p * (u / q), ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg u hq'.ne')]
  have hu := Int.emod_add_mul_ediv u q
  dsimp [u] at *
  linear_combination p * hu - k * he

/- The even edges in a partition of one period compare the grid points
   with arbitrary samples in their respective cells. -/
lemma samples (hv : Variation g d) (hq : 0 < q) (b : ℝ) (z : ℕ → ℝ)
    (hz : ∀ i : ℕ, i < q → z i ∈ Set.Icc (b + i / (q : ℝ)) (b + (i + 1 : ℝ) / q)) :
    |(∑ j ∈ range q, g (z j)) - grid g q b| ≤ d := by
  let u : ℕ → ℝ := fun j => if j % 2 = 0 then b + ((j / 2 : ℕ) : ℝ) / q else z (j / 2)
  have he (i : ℕ) : u (2 * i) = b + (i : ℝ) / q := by simp [u]
  have ho (i : ℕ) : u (2 * i + 1) = z i := by
    simp only [u, show (2 * i + 1) % 2 ≠ 0 by omega, ite_false, show (2 * i + 1) / 2 = i by omega]
  have hstep : ∀ j, j < 2 * q → u j ≤ u (j + 1) := by
    intro j hj
    obtain ⟨i, hi, h | h⟩ : ∃ i, i < q ∧ (j = 2 * i ∨ j = 2 * i + 1) :=
      ⟨j / 2, by omega, by omega⟩
    · rw [h, he, ho]
      exact (hz i hi).1
    · rw [h, ho, show 2 * i + 1 + 1 = 2 * (i + 1) by omega, he, Nat.cast_add, Nat.cast_one]
      exact (hz i hi).2
  have hend : u (2 * q) ≤ u 0 + 1 := by
    simp [u, hq.ne']
  let t := fun j : ℕ => |g (u (j + 1)) - g (u j)|
  have hsub : (range q).image (fun i => 2 * i) ⊆ range (2 * q) := by
    simp [Finset.image_subset_iff]
  unfold grid
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hv (2 * q) u hstep hend))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := t) hsub (fun _ _ _ => abs_nonneg _))
  rw [sum_image (by intro i _ j _ hij; dsimp at hij; omega)]
  simp only [t, he, ho, le_refl]

/- For each grid index j choose an orbit index i with i p + k congruent
   to j modulo q. The error hypothesis places the translated orbit point
   in the j-th cell. -/
lemma near_grid (hg : Function.Periodic g 1) (hv : Variation g d)
    (hq : 0 < q) (hp : p.natAbs.Coprime q) (x b : ℝ) (k : ℤ)
    (herr : ∀ i : ℕ, i < q → (x - b) * q - k + i * (q * a - p) ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ i ∈ range q, g (x + i * a)) - grid g q b| ≤ d := by
  choose f hf hex using fun j : ℕ => residue hq hp (j - k)
  choose l hl using hex
  have hmap : Set.MapsTo f (↑(range q) : Set ℕ) ↑(range q) := fun j _ => mem_range.mpr (hf j)
  have hinj : Set.InjOn f (↑(range q) : Set ℕ) := by
    intro i hi j hj he
    have hmod : (i : ℤ) ≡ j [ZMOD (q : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨l i - l j, ?_⟩
      have h := hl i
      rw [he] at h
      linear_combination h - hl j
    exact (Int.natCast_modEq_iff.mp hmod).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  let z := fun j : ℕ => x + (f j : ℝ) * a - l j
  have hsum : (∑ j ∈ range q, g (z j)) = ∑ i ∈ range q, g (x + i * a) :=
    sum_nbij f (fun j _ => mem_range.mpr (hf j)) hinj
      (surjOn_of_injOn_of_card_le f hmap hinj le_rfl)
      (fun j _ => by simpa [z] using hg.sub_int_mul_eq (x := x + f j * a) (l j))
  rw [← hsum]
  apply samples hv hq
  intro i _
  have hi : (f i : ℝ) * p = (i : ℝ) - k + q * (l i : ℝ) := by exact_mod_cast hl i
  have he := herr (f i) (hf i)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  change b + (i : ℝ) / q ≤ z i ∧ z i ≤ b + ((i : ℝ)+1) / q
  rw [← le_sub_iff_add_le', div_le_iff₀ hq', ← sub_le_iff_le_add', le_div_iff₀ hq']
  dsimp [z]
  constructor <;> linarith only [he.1, he.2, hi]

/- A full block is close to a fixed grid total for every starting point.
   Shift the grid left when the rational approximation is from above. -/
lemma uniform_grid (hg : Function.Periodic g 1) (hv : Variation g d)
    (hq : 0 < q) (hp : p.natAbs.Coprime q) (ha : |(q : ℝ) * a - p| * q ≤ 1)
    (x : ℝ) : |(∑ i ∈ range q, g (x + i * a)) - grid g q 0| ≤ 2 * d := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let e : ℝ := q * a - p
  let b := x + min 0 e
  have h₁ : |(∑ i ∈ range q, g (x + i * a)) - grid g q b| ≤ d := by
    apply near_grid hg hv hq hp x b 0
    intro i hi
    have hi' : (i : ℝ) ≤ q := by exact_mod_cast hi.le
    have hi0 : 0 ≤ (i : ℝ) := by positivity
    change |e| * q ≤ 1 at ha
    change (x - (x + min 0 e)) * q - ((0 : ℤ) : ℝ) + i * e ∈ Set.Icc (0 : ℝ) 1
    rw [Int.cast_zero, Set.mem_Icc]
    rcases le_total 0 e with h | h
    · rw [min_eq_left h]
      rw [abs_of_nonneg h] at ha
      constructor <;> nlinarith
    · rw [min_eq_right h]
      rw [abs_of_nonpos h] at ha
      constructor <;> nlinarith
  have h₂ : |grid g q b - grid g q 0| ≤ d := by
    have h := near_grid (a := 1 / (q : ℝ)) (p := 1) hg hv hq (by simp) b 0 ⌊b * q⌋
    simp only [sub_zero, Int.cast_one, mul_one_div_cancel hq'.ne', sub_self, mul_zero, add_zero,
      mul_one_div] at h
    exact h (fun _ _ => ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (b * q)]⟩)
  exact (abs_sub_le _ (grid g q b) _).trans (by linarith only [h₁, h₂])

lemma extremal (hH : Regular H) :
    ∃ u v : ℝ, ∀ z : ℝ, H u ≤ H z ∧ H z ≤ H v := by
  have hl : LipschitzWith 1 H := by
    apply LipschitzWith.of_dist_le_mul
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hH.2
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMinOn hne hl.continuous.continuousOn
  obtain ⟨v, _, hv⟩ := isCompact_Icc.exists_isMaxOn hne hl.continuous.continuousOn
  refine ⟨u, v, fun z => ?_⟩
  obtain ⟨y, hy, he⟩ := hH.1.exists_mem_Ico zero_lt_one z 0
  rw [zero_add] at hy
  rw [he]
  exact ⟨hu (Set.Ico_subset_Icc_self hy), hv (Set.Ico_subset_Icc_self hy)⟩

/- The block sum telescopes. Its values at a minimum and a maximum
   have opposite weak signs, so the common grid total is small. -/
lemma block (hH : Regular H) (hv : Variation (fun x => H (x + a) - H x) d)
    (hq : 0 < q) (hp : p.natAbs.Coprime q) (ha : |(q : ℝ) * a - p| * q ≤ 1)
    (x : ℝ) : |H (x + q * a) - H x| ≤ 4 * d := by
  let f := fun t => H (t + a) - H t
  have hf : Function.Periodic f 1 := by
    intro t
    simp only [f, add_right_comm t 1 a, hH.1 (t + a), hH.1 t]
  have key (z : ℝ) : |H (z + q * a) - H z - grid f q 0| ≤ 2 * d := by
    have he : (∑ i ∈ range q, f (z + i * a)) = H (z + q * a) - H z := by
      simpa only [f, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc,
        Nat.cast_zero, zero_mul, add_zero] using sum_range_sub (fun i => H (z + i * a)) q
    rw [← he]
    exact uniform_grid hf hv hq hp ha z
  obtain ⟨u, v, huv⟩ := extremal hH
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp (key x)).1, (abs_le.mp (key x)).2,
    (abs_le.mp (key u)).2, (abs_le.mp (key v)).1, (huv (u + q * a)).1, (huv (v + q * a)).2]

lemma approx (hc : 0 < c) (hs : Separated a c) {m : ℕ} (hm : 0 < m) :
    ∃ q : ℕ, 0 < q ∧ q ≤ m ∧ (c * (m + 1)) ^ (2 / 9 : ℝ) ≤ (q : ℝ) ∧
      ∃ p : ℤ, p.natAbs.Coprime q ∧ |(q : ℝ) * a - p| * q ≤ 1 := by
  obtain ⟨r, he, hle⟩ := Real.exists_rat_abs_sub_le_and_den_le a hm
  have hr : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hm' : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have he' : |(r.den : ℝ) * a - r.num| * (m + 1) ≤ 1 := by
    rw [Rat.cast_def, le_div_iff₀ (by positivity : (0 : ℝ) < (m + 1) * (r.den : ℝ))] at he
    rw [show (r.den : ℝ) * a - r.num = (a - r.num / (r.den : ℝ)) * r.den by
      field_simp, abs_mul, abs_of_pos hr, mul_assoc, mul_comm (r.den : ℝ)]
    exact he
  refine ⟨r.den, r.pos, hle, ?_, r.num, r.reduced, ?_⟩
  · have hb : c * ((m : ℝ) + 1) ≤ (r.den : ℝ) ^ (9 / 2 : ℝ) := by
      calc
        _ ≤ (|(r.den : ℝ) * a - r.num| * (r.den : ℝ) ^ (9 / 2 : ℝ)) * (m + 1) :=
          mul_le_mul_of_nonneg_right (hs _ r.pos r.num) hm'.le
        _ = |(r.den : ℝ) * a - r.num| * (m + 1) * (r.den : ℝ) ^ (9 / 2 : ℝ) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) he'
    refine (Real.rpow_le_rpow (by positivity) hb (by norm_num : (0 : ℝ) ≤ 2 / 9)).trans_eq ?_
    rw [← Real.rpow_mul hr.le, show (9 / 2 : ℝ) * (2 / 9) = 1 by norm_num, Real.rpow_one]
  · exact (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr hle).trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)).trans he'

/- Removing one approximating block pays for its error from the
   decrease of m^(7/9), by weighted AM-GM. -/
lemma decrement (hc : 0 < c) {m q : ℝ} (hm : 0 < m) (hq : q ≤ m)
    (h : (c * (m + 1)) ^ (2 / 9 : ℝ) ≤ q) :
    4 + 6 / c ^ (2 / 9 : ℝ) * (m - q) ^ (7 / 9 : ℝ) ≤
      6 / c ^ (2 / 9 : ℝ) * m ^ (7 / 9 : ℝ) := by
  have hq' : c ^ (2 / 9 : ℝ) * m ^ (2 / 9 : ℝ) ≤ q := by
    rw [← Real.mul_rpow hc.le hm.le]
    exact (Real.rpow_le_rpow (by positivity) (by nlinarith : c * m ≤ c * (m + 1))
      (by norm_num : (0 : ℝ) ≤ 2 / 9)).trans h
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0 : ℝ) ≤ 7 / 9) (by norm_num : (0 : ℝ) ≤ 2 / 9)
    (sub_nonneg.mpr hq) hm.le (by norm_num)
  have hid : m ^ (7 / 9 : ℝ) * m ^ (2 / 9 : ℝ) = m := by
    rw [← Real.rpow_add hm, show (7 / 9 : ℝ) + 2 / 9 = 1 by norm_num, Real.rpow_one]
  have h0 : 0 ≤ c ^ (2 / 9 : ℝ) * m ^ (2 / 9 : ℝ) := by positivity
  field_simp
  apply le_of_mul_le_mul_right _ (by positivity : 0 < m ^ (2 / 9 : ℝ))
  linarith only [hq', hgm, hid, h0]

lemma orbit (hc : 0 < c) (hs : Separated a c) (hH : Regular H) (hd : 0 < d)
    (hv : Variation (fun x => H (x + a) - H x) d) (m : ℕ) (x : ℝ) :
    |H (x + m * a) - H x| ≤ 6 / c ^ (2 / 9 : ℝ) * d * (m : ℝ) ^ (7 / 9 : ℝ) := by
  induction m using Nat.strong_induction_on
  rename_i m ih
  by_cases hm : m = 0
  · simp [hm, Real.zero_rpow (by norm_num : (7 / 9 : ℝ) ≠ 0)]
  have hm' := Nat.pos_of_ne_zero hm
  obtain ⟨q, hq, hqm, hlow, p, hp, ha⟩ := approx hc hs hm'
  have hstep := decrement hc (by exact_mod_cast hm' : (0 : ℝ) < m)
    (by exact_mod_cast hqm : (q : ℝ) ≤ m) hlow
  have hsmall := ih (m - q) (by omega)
  rw [Nat.cast_sub hqm] at hsmall
  have hbig := block hH hv hq hp ha (x + ((m : ℝ) - q) * a)
  rw [show x + ((m : ℝ) - q) * a + q * a = x + m * a by ring] at hbig
  exact (abs_sub_le _ (H (x + ((m : ℝ) - q) * a)) _).trans
    (by linarith only [hbig, hsmall, mul_le_mul_of_nonneg_right hstep hd.le])

/- The same rational grid is a net for the orbit modulo one. -/
lemma net (hH : Regular H) (hq : 0 < q) (hp : p.natAbs.Coprime q)
    (ha : |(q : ℝ) * a - p| * q ≤ 1) (x y : ℝ) :
    ∃ i : ℕ, i < q ∧ |H x - H (y + i * a)| ≤ 2 / (q : ℝ) := by
  let t := (x - y) * q
  obtain ⟨i, hi, l, hl⟩ := residue hq hp ⌊t⌋
  have hl' : (i : ℝ) * p = (⌊t⌋ : ℝ) + q * (l : ℝ) := by exact_mod_cast hl
  refine ⟨i, hi, ?_⟩
  have hper : H (y + i * a - l) = H (y + i * a) := by
    simpa using hH.1.sub_int_mul_eq (x := y + i * a) l
  rw [← hper]
  refine (hH.2 x _).trans ?_
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [le_div_iff₀ hq', ← abs_of_pos hq', ← abs_mul]
  have hid : (x - (y + i * a - l)) * q = (t - ⌊t⌋) - (q * a - p) * i := by
    unfold t at *
    linear_combination -hl'
  rw [hid]
  refine (abs_sub _ _).trans ?_
  have hfloor : |t - ⌊t⌋| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]
    linarith [Int.lt_floor_add_one t]
  rw [abs_mul, Nat.abs_cast]
  have he := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.le) (abs_nonneg _)).trans ha
  linarith only [he, hfloor]

/- At length floor (1/d), both the net radius and the accumulated
   block error are bounded by constant multiples of (d/c)^(2/9). -/
lemma oscillation (hc : 0 < c) (hs : Separated a c) (hH : Regular H)
    (hd : 0 < d) (hd' : d ≤ 1) (hv : Variation (fun x => H (x + a) - H x) d)
    (x y : ℝ) : |H x - H y| ≤ 8 / c ^ (2 / 9 : ℝ) * d ^ (2 / 9 : ℝ) := by
  let m := ⌊d⁻¹⌋₊
  have hm : 0 < m := Nat.floor_pos.mpr (one_le_inv₀ hd |>.mpr hd')
  obtain ⟨q, hq, hqm, hlow, p, hp, ha⟩ := approx hc hs hm
  obtain ⟨i, hi, hnear⟩ := net hH hq hp ha x y
  have hi' : (i : ℝ) ≤ d⁻¹ :=
    (Nat.cast_le.mpr (hi.le.trans hqm)).trans (Nat.floor_le (by positivity))
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hscale : c ^ (2 / 9 : ℝ) / d ^ (2 / 9 : ℝ) ≤ (q : ℝ) := by
    rw [← Real.div_rpow hc.le hd.le, div_eq_mul_inv]
    exact (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one d⁻¹).le hc.le)
      (by norm_num : (0 : ℝ) ≤ 2 / 9)).trans hlow
  have hnet : 2 / (q : ℝ) ≤ 2 / c ^ (2 / 9 : ℝ) * d ^ (2 / 9 : ℝ) := by
    field_simp at hscale ⊢
    linarith
  have ht : d * (i : ℝ) ^ (7 / 9 : ℝ) ≤ d ^ (2 / 9 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hi'
      (by norm_num : (0 : ℝ) ≤ 7 / 9)) hd.le).trans_eq ?_
    rw [Real.inv_rpow hd.le, ← div_eq_mul_inv,
      show (2 / 9 : ℝ) = 1 - 7 / 9 by norm_num, Real.rpow_sub hd, Real.rpow_one]
  refine (abs_sub_le _ (H (y + i * a)) _).trans ?_
  have horb := orbit hc hs hH hd hv i y
  have hcost := mul_le_mul_of_nonneg_left ht
    (by positivity : (0 : ℝ) ≤ 6 / c ^ (2 / 9 : ℝ))
  rw [mul_assoc] at horb
  exact (add_le_add (hnear.trans hnet) (horb.trans hcost)).trans_eq (by ring)

end CollatzRotation

open CollatzRotation

theorem Conjectures.Collatz.GridRotationModulus : (by
  classical
  exact (let BV : (ℝ → ℝ) → ℝ → Prop := fun g d => ∀ m : ℕ, ∀ x : ℕ → ℝ, (∀ i : ℕ, i < m → x i ≤ x (i + 1)) → x m ≤ x 0 + 1 → (∑ i ∈ Finset.range m, |g (x (i + 1)) - g (x i)|) ≤ d; let Reg : (ℝ → ℝ) → Prop := fun H => (∀ x : ℝ, H (x + 1) = H x) ∧ ∀ x y : ℝ, |H x - H y| ≤ |x - y|; let D : ℝ → (ℝ → ℝ) → ℝ → ℝ := fun a H x => H (x + a) - H x; let Sep : ℝ → Prop := fun a => ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 0 < q → ∀ p : ℤ, c ≤ |(q : ℝ) * a - p| * Real.rpow q (9 / 2); ∀ a : ℝ, Sep a → ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ → ℝ, Reg H → ∀ d : ℝ, 0 < d → d ≤ 1 → BV (D a H) d → ∀ x y : ℝ, |H x - H y| ≤ C * Real.rpow d (2 / 9))) := by
  dsimp only
  intro a ha
  obtain ⟨c, hc, hs⟩ := ha
  refine ⟨8 / c ^ (2 / 9 : ℝ), by positivity, ?_⟩
  intro H hH d hd hd' hv x y
  exact oscillation hc hs hH hd hd' hv x y
