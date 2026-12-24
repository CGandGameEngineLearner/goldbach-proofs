import Mathlib

namespace Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz

open WeierstrassCurve.Affine

section PadicHelpers

def ValGe (p : ℕ) (n : ℤ) (q : ℚ) : Prop :=
  q = 0 ∨ n ≤ padicValRat p q

lemma valGe_zero (p : ℕ) (n : ℤ) : ValGe p n 0 :=
  Or.inl rfl
lemma valGe_of_le {p : ℕ} {m n : ℤ} {q : ℚ} (hmn : m ≤ n) (hq : ValGe p n q) : ValGe p m q :=
  hq.imp_right fun h => hmn.trans h

lemma valGe_of_int (p : ℕ) (z : ℤ) : ValGe p 0 (z : ℚ) :=
  Or.inr (by rw [padicValRat.of_int]; exact Int.natCast_nonneg _)
lemma valGe_of_nat (p : ℕ) (n : ℕ) : ValGe p 0 (n : ℚ) :=
  Or.inr (by rw [padicValRat.of_nat]; exact Int.natCast_nonneg _)
lemma valGe_neg {p : ℕ} {n : ℤ} {q : ℚ} (hq : ValGe p n q) : ValGe p n (-q) := by
  rcases hq with rfl | h
  · exact Or.inl neg_zero
  · exact Or.inr (by rwa [padicValRat.neg])

lemma valGe_add {p : ℕ} [Fact p.Prime] {n : ℤ} {q r : ℚ}
    (hq : ValGe p n q) (hr : ValGe p n r) : ValGe p n (q + r) := by
  by_cases hqr : q + r = 0
  · exact Or.inl hqr
  · rcases hq with rfl | hq
    · rw [zero_add]; exact hr
    · rcases hr with rfl | hr
      · rw [add_zero]; exact Or.inr hq
      · exact Or.inr ((le_min hq hr).trans (padicValRat.min_le_padicValRat_add hqr))

lemma valGe_sub {p : ℕ} [Fact p.Prime] {n : ℤ} {q r : ℚ}
    (hq : ValGe p n q) (hr : ValGe p n r) : ValGe p n (q - r) := by
  rw [sub_eq_add_neg]; exact valGe_add hq (valGe_neg hr)

lemma valGe_mul {p : ℕ} [Fact p.Prime] {m n : ℤ} {q r : ℚ}
    (hq : ValGe p m q) (hr : ValGe p n r) : ValGe p (m + n) (q * r) := by
  rcases hq with rfl | hq
  · exact Or.inl (zero_mul r)
  · rcases hr with rfl | hr
    · exact Or.inl (mul_zero q)
    · by_cases hq0 : q = 0
      · exact Or.inl (by simp [hq0])
      · by_cases hr0 : r = 0
        · exact Or.inl (by simp [hr0])
        · exact Or.inr (by rw [padicValRat.mul hq0 hr0]; exact add_le_add hq hr)

lemma valGe_pow {p : ℕ} [Fact p.Prime] {m : ℤ} {q : ℚ} (hq : ValGe p m q) (k : ℕ) :
    ValGe p ((k : ℤ) * m) (q ^ k) := by
  induction k with
  | zero => simp only [Nat.cast_zero, zero_mul, pow_zero]; exact Or.inr (by simp)
  | succ k ih => rw [pow_succ]; exact valGe_of_le (by push_cast; linarith) (valGe_mul ih hq)

lemma unit_of_one_add_valGe {p : ℕ} [Fact p.Prime] {δ : ℚ} (hδ : ValGe p 1 δ) :
    1 + δ ≠ 0 ∧ padicValRat p (1 + δ) = 0 := by
  rcases hδ with rfl | hδ
  · simp
  · by_cases h0 : δ = 0
    · simp [h0]
    · have hlt : padicValRat p (1 : ℚ) < padicValRat p δ := by rw [padicValRat.one]; omega
      have hne : (1 : ℚ) + δ ≠ 0 := by
        intro heq
        have hδ1 : δ = -1 := eq_neg_of_add_eq_zero_right heq
        rw [hδ1, padicValRat.neg, padicValRat.one] at hδ; omega
      exact ⟨hne, by rw [padicValRat.add_eq_of_lt hne one_ne_zero h0 hlt, padicValRat.one]⟩

lemma unit_of_one_sub_valGe {p : ℕ} [Fact p.Prime] {δ : ℚ} (hδ : ValGe p 1 δ) :
    1 - δ ≠ 0 ∧ padicValRat p (1 - δ) = 0 := by
  rw [sub_eq_add_neg]; exact unit_of_one_add_valGe (valGe_neg hδ)

lemma valGe_div_unit {p : ℕ} [Fact p.Prime] {m : ℤ} {q r : ℚ}
    (hq : ValGe p m q) (hr0 : r ≠ 0) (hrv : padicValRat p r = 0) :
    ValGe p m (q / r) := by
  rcases hq with rfl | hq
  · exact Or.inl (zero_div r)
  · by_cases hq0 : q = 0
    · exact Or.inl (by simp [hq0])
    · exact Or.inr (by rw [padicValRat.div hq0 hr0, hrv, sub_zero]; exact hq)

lemma valGe_zero_iff_not_dvd_den {p : ℕ} (hp : p.Prime) (q : ℚ) :
    ValGe p 0 q ↔ ¬ p ∣ q.den := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hq : q = 0
  · subst hq; simp [ValGe, hp.ne_one]
  · constructor
    · intro h hdvd
      rcases h with rfl | h
      · exact hq rfl
      · have hpos : 1 ≤ multiplicity p q.den := one_le_multiplicity_of_dvd q.den_nz hdvd
        have hzero : padicValInt p q.num = 0 := by
          rcases Rat.num_or_den_zero_padicVal q hp with h1 | h2
          · exact h1
          · omega
        rw [padicValRat_def, hzero] at h; omega
    · intro hndvd
      right; rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hndvd]; omega

lemma den_eq_one_iff_forall_valGe_zero (q : ℚ) :
    q.den = 1 ↔ ∀ p : ℕ, p.Prime → ValGe p 0 q := by
  constructor
  · intro hd p hp; rw [valGe_zero_iff_not_dvd_den hp, hd]; exact hp.not_dvd_one
  · intro hall
    by_contra hne
    have hprime : q.den.minFac.Prime := Nat.minFac_prime hne
    exact ((valGe_zero_iff_not_dvd_den hprime q).mp (hall q.den.minFac hprime)) (Nat.minFac_dvd q.den)

end PadicHelpers

section IntegralNagellLutz

abbrev shortCurve (A B : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, A, B⟩

abbrev intCurve (A B : ℤ) : WeierstrassCurve.Affine ℚ :=
  (shortCurve (A : ℚ) (B : ℚ)).toAffine

lemma shortCurve_equation_iff (A B x y : ℚ) :
    (shortCurve A B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * x + B := by
  rw [equation_iff]; simp

lemma shortCurve_negY (A B x y : ℚ) :
    (shortCurve A B).toAffine.negY x y = -y := by
  simp [negY]

lemma shortCurve_delta (A B : ℚ) :
    (shortCurve A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma shortCurve_isElliptic_iff (A B : ℚ) :
    (shortCurve A B).IsElliptic ↔ 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, shortCurve_delta]
  exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero (by norm_num) h⟩

lemma valGe_zero_y_of_x {A B : ℤ} {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ)) (hx : ValGe p 0 x) :
    ValGe p 0 y := by
  have hy2 : ValGe p 0 (y ^ 2) := by
    rw [heq]
    exact valGe_add
      (valGe_add (valGe_of_le (by omega) (valGe_pow hx 3))
        (valGe_of_le (by omega) (valGe_mul (valGe_of_int p A) hx)))
      (valGe_of_int p B)
  by_cases hy0 : y = 0
  · exact Or.inl hy0
  · rcases hy2 with h0 | hv
    · exact Or.inl (eq_zero_of_pow_eq_zero h0)
    · rw [padicValRat.pow] at hv; exact Or.inr (by omega)

lemma val_pairing_of_neg_x {A B : ℤ} {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ)) (hx0 : x ≠ 0)
    (hxneg : padicValRat p x < 0) :
    y ≠ 0 ∧ 2 * padicValRat p y = 3 * padicValRat p x := by
  have htail : ValGe p (padicValRat p x) ((A : ℚ) * x + (B : ℚ)) :=
    valGe_add
      (valGe_of_le (by omega) (valGe_mul (valGe_of_int p A) (Or.inr le_rfl)))
      (valGe_of_le (by omega) (valGe_of_int p B))
  have hx3_ne : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0
  have hx3_val : padicValRat p (x ^ 3) = 3 * padicValRat p x := by rw [padicValRat.pow]; norm_num
  have hsum : x ^ 3 + ((A : ℚ) * x + (B : ℚ)) ≠ 0 ∧
      padicValRat p (x ^ 3 + ((A : ℚ) * x + (B : ℚ))) = 3 * padicValRat p x := by
    rcases htail with h0 | hv
    · rw [h0, add_zero]; exact ⟨hx3_ne, hx3_val⟩
    · by_cases ht0 : (A : ℚ) * x + (B : ℚ) = 0
      · rw [ht0, add_zero]; exact ⟨hx3_ne, hx3_val⟩
      · have hlt : padicValRat p (x ^ 3) < padicValRat p ((A : ℚ) * x + (B : ℚ)) := by
          rw [hx3_val]; omega
        have hne : x ^ 3 + ((A : ℚ) * x + (B : ℚ)) ≠ 0 := by
          intro hzero
          have h1 : (A : ℚ) * x + (B : ℚ) = -(x ^ 3) := eq_neg_of_add_eq_zero_right hzero
          rw [h1, padicValRat.neg] at hlt; exact lt_irrefl _ hlt
        exact ⟨hne, by rw [padicValRat.add_eq_of_lt hne hx3_ne ht0 hlt, hx3_val]⟩
  have heq' : y ^ 2 = x ^ 3 + ((A : ℚ) * x + (B : ℚ)) := by linarith
  have hy0 : y ≠ 0 := fun h => hsum.1 (by rw [← heq', h]; norm_num)
  refine ⟨hy0, ?_⟩
  have hv := hsum.2; rw [← heq', padicValRat.pow] at hv; simpa using hv

lemma val_pairing_of_neg_y {A B : ℤ} {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ)) (hy0 : y ≠ 0)
    (hyneg : padicValRat p y < 0) :
    x ≠ 0 ∧ padicValRat p x < 0 ∧ 2 * padicValRat p y = 3 * padicValRat p x := by
  have hxnot : ¬ ValGe p 0 x := fun hx => by
    rcases valGe_zero_y_of_x heq hx with h | h
    · exact hy0 h
    · omega
  have hx0 : x ≠ 0 := fun h => hxnot (Or.inl h)
  have hxneg : padicValRat p x < 0 := by by_contra hge; exact hxnot (Or.inr (not_lt.mp hge))
  exact ⟨hx0, hxneg, (val_pairing_of_neg_x heq hx0 hxneg).2⟩

def InFiltration {A B : ℤ} (p r : ℕ) (P : (intCurve A B).Point) : Prop :=
  match P with
  | .zero => True
  | .some x y _ =>
    x ≠ 0 ∧ y ≠ 0 ∧ padicValRat p x ≤ -2 * (r : ℤ) ∧ padicValRat p y ≤ -3 * (r : ℤ)

def tCoord {A B : ℚ} (P : (shortCurve A B).toAffine.Point) : ℚ :=
  match P with
  | .zero => 0
  | .some x y _ => -x / y

lemma inFiltration_of_not_valGe {A B : ℤ} {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hns : (intCurve A B).Nonsingular x y)
    (hbad : ¬ ValGe p 0 x ∨ ¬ ValGe p 0 y) :
    InFiltration p 1 (Point.some x y hns) := by
  have heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ) :=
    (shortCurve_equation_iff (A : ℚ) (B : ℚ) x y).mp hns.1
  have hxnot : ¬ ValGe p 0 x := hbad.elim id fun hy hx => hy (valGe_zero_y_of_x heq hx)
  have hx0 : x ≠ 0 := fun h => hxnot (Or.inl h)
  have hxneg : padicValRat p x < 0 := by by_contra hge; exact hxnot (Or.inr (not_lt.mp hge))
  obtain ⟨hy0, hpair⟩ := val_pairing_of_neg_x heq hx0 hxneg
  exact ⟨hx0, hy0, by omega, by omega⟩

lemma filtration_coords {A B : ℤ} {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r) {x y : ℚ}
    (hns : (intCurve A B).Nonsingular x y)
    (hP : InFiltration p r (Point.some x y hns)) :
    let t := -x / y
    let w := -1 / y
    t ≠ 0 ∧ w ≠ 0 ∧ ValGe p (r : ℤ) t ∧ ValGe p (3 * (r : ℤ)) w ∧
      w = t ^ 3 + (A : ℚ) * t * w ^ 2 + (B : ℚ) * w ^ 3 ∧
      x = t / w ∧ y = -1 / w := by
  rcases hP with ⟨hx0, hy0, hvx, hvy⟩
  have heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ) :=
    (shortCurve_equation_iff (A : ℚ) (B : ℚ) x y).mp hns.1
  have hpair : 2 * padicValRat p y = 3 * padicValRat p x :=
    (val_pairing_of_neg_x heq hx0 (by omega)).2
  dsimp only
  have ht0 : -x / y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0) hy0
  have hw0 : -1 / y ≠ 0 := div_ne_zero (by norm_num) hy0
  have hvt : (r : ℤ) ≤ padicValRat p (-x / y) := by
    rw [padicValRat.div (neg_ne_zero.mpr hx0) hy0, padicValRat.neg]; omega
  have hvw : 3 * (r : ℤ) ≤ padicValRat p (-1 / y) := by
    rw [padicValRat.div (by norm_num) hy0, padicValRat.neg, padicValRat.one]; omega
  refine ⟨ht0, hw0, Or.inr hvt, Or.inr hvw, ?_, ?_, ?_⟩
  · field_simp [hy0]; linear_combination -heq
  · field_simp [hy0]
  · field_simp [hy0]

lemma shortCurve_vieta {A B : ℚ} {x₁ x₂ y₁ y₂ : ℚ}
    (h₁ : (shortCurve A B).toAffine.Equation x₁ y₁)
    (h₂ : (shortCurve A B).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (shortCurve A B).toAffine.negY x₂ y₂)) :
    let ℓ := (shortCurve A B).toAffine.slope x₁ x₂ y₁ y₂
    let ν := y₁ - ℓ * x₁
    let x₃ := (shortCurve A B).toAffine.addX x₁ x₂ ℓ
    x₁ + x₂ + x₃ = ℓ ^ 2 ∧
    x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = A - 2 * ℓ * ν ∧
    x₁ * x₂ * x₃ = ν ^ 2 - B := by
  dsimp only
  let ℓ := (shortCurve A B).toAffine.slope x₁ x₂ y₁ y₂
  let x₃ := (shortCurve A B).toAffine.addX x₁ x₂ ℓ
  have hpoly := (shortCurve A B).toAffine.addPolynomial_slope h₁ h₂ hxy
  rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective] at hpoly
  have hb : -ℓ ^ 2 - 0 * ℓ + 0 = -(x₁ + x₂ + x₃) := congrArg Cubic.b hpoly
  have hc : 2 * x₁ * ℓ ^ 2 + (0 * x₁ - 2 * y₁ - 0) * ℓ + (-0 * y₁ + A) =
      x₁ * x₂ + x₁ * x₃ + x₂ * x₃ := congrArg Cubic.c hpoly
  have hd : -x₁ ^ 2 * ℓ ^ 2 + (2 * x₁ * y₁ + 0 * x₁) * ℓ - (y₁ ^ 2 + 0 * y₁ - B) =
      -(x₁ * x₂ * x₃) := congrArg Cubic.d hpoly
  change x₁ + x₂ + x₃ = ℓ ^ 2 ∧
    x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = A - 2 * ℓ * (y₁ - ℓ * x₁) ∧
    x₁ * x₂ * x₃ = (y₁ - ℓ * x₁) ^ 2 - B
  exact ⟨by linear_combination hb, by linear_combination -hc, by linear_combination hd⟩

private lemma filtration_add_some {A B : ℤ} {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    {x₁ y₁ x₂ y₂ : ℚ} {h₁ : (intCurve A B).Nonsingular x₁ y₁}
    {h₂ : (intCurve A B).Nonsingular x₂ y₂}
    (hP₁ : InFiltration p r (Point.some x₁ y₁ h₁))
    (hP₂ : InFiltration p r (Point.some x₂ y₂ h₂))
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (intCurve A B).negY x₂ y₂)) :
    InFiltration p r (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) ∧
      ValGe p (5 * (r : ℤ)) (tCoord (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) -
        (tCoord (Point.some x₁ y₁ h₁) + tCoord (Point.some x₂ y₂ h₂))) := by
  rw [Point.add_some hxy]
  let t₁ : ℚ := -x₁ / y₁
  let w₁ : ℚ := -1 / y₁
  let t₂ : ℚ := -x₂ / y₂
  let w₂ : ℚ := -1 / y₂
  obtain ⟨ht₁0, hw₁0, hvt₁, hvw₁, hweq₁, hx₁w, hy₁w⟩ := filtration_coords hr h₁ hP₁
  obtain ⟨ht₂0, hw₂0, hvt₂, hvw₂, hweq₂, hx₂w, hy₂w⟩ := filtration_coords hr h₂ hP₂
  change w₁ ≠ 0 at hw₁0
  change w₂ ≠ 0 at hw₂0
  change ValGe p (r : ℤ) t₁ at hvt₁
  change ValGe p (3 * (r : ℤ)) w₁ at hvw₁
  change ValGe p (r : ℤ) t₂ at hvt₂
  change ValGe p (3 * (r : ℤ)) w₂ at hvw₂
  change w₁ = t₁ ^ 3 + (A : ℚ) * t₁ * w₁ ^ 2 + (B : ℚ) * w₁ ^ 3 at hweq₁
  change w₂ = t₂ ^ 3 + (A : ℚ) * t₂ * w₂ ^ 2 + (B : ℚ) * w₂ ^ 3 at hweq₂
  change x₁ = t₁ / w₁ at hx₁w
  change y₁ = -1 / w₁ at hy₁w
  change x₂ = t₂ / w₂ at hx₂w
  change y₂ = -1 / w₂ at hy₂w
  let Nα : ℚ := t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2 + (A : ℚ) * w₂ ^ 2
  let δα : ℚ := (A : ℚ) * t₁ * (w₂ + w₁) + (B : ℚ) * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)
  let Dα : ℚ := 1 - δα
  have hvNα : ValGe p (2 * (r : ℤ)) Nα :=
    valGe_add (valGe_add (valGe_add
      (valGe_of_le (by omega) (valGe_pow hvt₂ 2))
      (valGe_of_le (by omega) (valGe_mul hvt₂ hvt₁)))
      (valGe_of_le (by omega) (valGe_pow hvt₁ 2)))
      (valGe_of_le (by omega) (valGe_mul (valGe_of_int p A) (valGe_pow hvw₂ 2)))
  have hvδα : ValGe p (4 * (r : ℤ)) δα := by
    have hw6 : ValGe p (6 * (r : ℤ)) (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2) :=
      valGe_add
        (valGe_add (valGe_of_le (by omega) (valGe_pow hvw₂ 2))
          (valGe_of_le (by omega) (valGe_mul hvw₂ hvw₁)))
        (valGe_of_le (by omega) (valGe_pow hvw₁ 2))
    exact valGe_add
      (valGe_of_le (by omega)
        (valGe_mul (valGe_mul (valGe_of_int p A) hvt₁) (valGe_add hvw₂ hvw₁)))
      (valGe_of_le (by omega) (valGe_mul (valGe_of_int p B) hw6))
  obtain ⟨hDα0, hDαv⟩ := unit_of_one_sub_valGe (valGe_of_le (by omega) hvδα)
  change Dα ≠ 0 at hDα0
  change padicValRat p Dα = 0 at hDαv
  let α : ℚ := Nα / Dα
  let β : ℚ := w₁ - α * t₁
  have hvα : ValGe p (2 * (r : ℤ)) α := valGe_div_unit hvNα hDα0 hDαv
  have hvβ : ValGe p (3 * (r : ℤ)) β :=
    valGe_sub hvw₁ (valGe_of_le (by omega) (valGe_mul hvα hvt₁))
  have hline₁ : w₁ = α * t₁ + β := by dsimp only [β]; ring
  have hline₂ : w₂ = α * t₂ + β := by
    have hid : (w₂ - w₁) * Dα = Nα * (t₂ - t₁) := by
      dsimp only [Dα, δα, Nα]; linear_combination hweq₂ - hweq₁
    have hdiff : w₂ - w₁ = α * (t₂ - t₁) := by
      dsimp only [α]; rw [div_mul_eq_mul_div, eq_div_iff hDα0]; exact hid
    linarith
  have hβy₁ : β * y₁ = α * x₁ - 1 := by
    have h := congrArg (· * y₁) hline₁
    dsimp only [t₁, w₁] at h
    rw [add_mul, div_mul_cancel₀ _ hP₁.2.1, mul_div_assoc', div_mul_cancel₀ _ hP₁.2.1] at h
    linarith
  have hβy₂ : β * y₂ = α * x₂ - 1 := by
    have h := congrArg (· * y₂) hline₂
    dsimp only [t₂, w₂] at h
    rw [add_mul, div_mul_cancel₀ _ hP₂.2.1, mul_div_assoc', div_mul_cancel₀ _ hP₂.2.1] at h
    linarith
  have hβD_eq : x₁ = x₂ → β * Dα = -2 * w₁ ∧ α * Dα = 3 * t₁ ^ 2 + (A : ℚ) * w₁ ^ 2 := by
    intro hx
    have hy : y₁ = y₂ := Y_eq_of_Y_ne h₁.1 h₂.1 hx (fun h => hxy ⟨hx, h⟩)
    have ht : t₂ = t₁ := by simp [t₁, t₂, hx, hy]
    have hw : w₂ = w₁ := by simp [w₁, w₂, hy]
    have hαD : α * Dα = Nα := div_mul_cancel₀ Nα hDα0
    refine ⟨?_, ?_⟩
    · have h1 : β * Dα = w₁ * Dα - Nα * t₁ := by
        dsimp only [β, α]; rw [sub_mul, mul_right_comm, div_mul_cancel₀ _ hDα0]
      rw [h1]; dsimp only [Dα, δα, Nα]; rw [ht, hw]; linear_combination 3 * hweq₁
    · rw [hαD]; dsimp only [Nα]; rw [ht, hw]; ring
  have hβ0 : β ≠ 0 := by
    by_cases hx : x₁ = x₂
    · have hβD := (hβD_eq hx).1
      intro hβz; rw [hβz, zero_mul] at hβD
      exact mul_ne_zero (by norm_num) hw₁0 hβD.symm
    · intro hβz
      rw [hβz, zero_mul] at hβy₁ hβy₂
      have hα0 : α ≠ 0 := fun h => by rw [h, zero_mul, zero_sub] at hβy₁; norm_num at hβy₁
      exact hx (sub_eq_zero.mp ((mul_eq_zero.mp (show α * (x₁ - x₂) = 0 by linarith)).resolve_left hα0))
  let ℓ : ℚ := (intCurve A B).slope x₁ x₂ y₁ y₂
  have hℓ : ℓ = α / β := by
    by_cases hx : x₁ = x₂
    · have hyne : y₁ ≠ (intCurve A B).negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      obtain ⟨hβD, hαD⟩ := hβD_eq hx
      dsimp only [ℓ]; rw [slope_of_Y_ne hx hyne]; simp only [shortCurve_negY]
      have h2y : y₁ - -y₁ = 2 * y₁ := by ring
      rw [h2y, hx₁w, hy₁w]
      have hmul : (3 * (t₁ / w₁) ^ 2 + (A : ℚ)) * (β * Dα) =
          (2 * (-1 / w₁)) * (α * Dα) := by
        rw [hβD, hαD]; field_simp [hw₁0]
      have h2y0 : 2 * (-1 / w₁) ≠ 0 :=
        mul_ne_zero (by norm_num) (div_ne_zero (by norm_num) hw₁0)
      simp only [mul_zero, zero_mul, add_zero, sub_zero]
      rw [div_eq_div_iff h2y0 hβ0]
      exact mul_right_cancel₀ hDα0 (by rw [mul_assoc, mul_comm α, mul_assoc]; exact hmul)
    · dsimp only [ℓ]; rw [slope_of_X_ne hx, div_eq_div_iff (sub_ne_zero.mpr hx) hβ0]; linarith
  have hν : y₁ - ℓ * x₁ = -1 / β := by
    rw [hℓ, eq_div_iff hβ0, sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hβ0]; linarith
  obtain ⟨he₁, he₂, he₃⟩ := shortCurve_vieta h₁.1 h₂.1 hxy
  let x₃ : ℚ := (intCurve A B).addX x₁ x₂ ℓ
  let y₃ : ℚ := (intCurve A B).addY x₁ x₂ y₁ ℓ
  let y₃' : ℚ := (intCurve A B).negAddY x₁ x₂ y₁ ℓ
  change x₁ + x₂ + x₃ = ℓ ^ 2 at he₁
  change x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = (A : ℚ) - 2 * ℓ * (y₁ - ℓ * x₁) at he₂
  change x₁ * x₂ * x₃ = (y₁ - ℓ * x₁) ^ 2 - (B : ℚ) at he₃
  have hy₃_neg : y₃ = -y₃' := by simp [y₃, y₃', addY]
  have hβy₃' : β * y₃' = α * x₃ - 1 := by
    have hy3eq : y₃' = ℓ * x₃ + (y₁ - ℓ * x₁) := by simp only [y₃', negAddY]; ring
    rw [hy3eq, hν, hℓ]; field_simp [hβ0]; ring
  let δc : ℚ := (A : ℚ) * α ^ 2 + (B : ℚ) * α ^ 3
  let c₃ : ℚ := 1 + δc
  let c₂ : ℚ := (2 * (A : ℚ) * α + 3 * (B : ℚ) * α ^ 2) * β
  have hvδc : ValGe p (4 * (r : ℤ)) δc :=
    valGe_add
      (valGe_of_le (by omega) (valGe_mul (valGe_of_int p A) (valGe_pow hvα 2)))
      (valGe_of_le (by omega) (valGe_mul (valGe_of_int p B) (valGe_pow hvα 3)))
  obtain ⟨hc₃0, hc₃v⟩ := unit_of_one_add_valGe (valGe_of_le (by omega) hvδc)
  change c₃ ≠ 0 at hc₃0
  change padicValRat p c₃ = 0 at hc₃v
  have hvc₂ : ValGe p (5 * (r : ℤ)) c₂ := by
    have h1 : ValGe p (2 * (r : ℤ)) (2 * (A : ℚ) * α) :=
      valGe_of_le (by omega) (valGe_mul (valGe_mul (valGe_of_nat p 2) (valGe_of_int p A)) hvα)
    have h2 : ValGe p (2 * (r : ℤ)) (3 * (B : ℚ) * α ^ 2) :=
      valGe_of_le (by omega)
        (valGe_mul (valGe_mul (valGe_of_nat p 3) (valGe_of_int p B)) (valGe_pow hvα 2))
    exact valGe_of_le (by omega) (valGe_mul (valGe_add h1 h2) hvβ)
  have heq₃ : y₃ ^ 2 = x₃ ^ 3 + (A : ℚ) * x₃ + (B : ℚ) :=
    (shortCurve_equation_iff (A : ℚ) (B : ℚ) x₃ y₃).mp (equation_add h₁.1 h₂.1 hxy)
  have hy₃'0 : y₃' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hβy₃'
    have hαx₃ : α * x₃ = 1 := by linarith
    have hα0 : α ≠ 0 := fun h => by rw [h, zero_mul] at hαx₃; norm_num at hαx₃
    have hy₃0 : y₃ = 0 := by rw [hy₃_neg, h0, neg_zero]
    rw [hy₃0, zero_pow (by norm_num)] at heq₃
    apply hc₃0
    have hx3α : x₃ = 1 / α := by rw [eq_div_iff hα0]; linarith
    rw [hx3α] at heq₃; dsimp only [c₃, δc]; field_simp [hα0] at heq₃; linarith
  have hy₃0 : y₃ ≠ 0 := by rw [hy₃_neg]; exact neg_ne_zero.mpr hy₃'0
  let w₃' : ℚ := -1 / y₃'
  let t₃' : ℚ := -x₃ / y₃'
  have hw₃'0 : w₃' ≠ 0 := div_ne_zero (by norm_num) hy₃'0
  have hx₃w : x₃ = t₃' / w₃' := by dsimp only [t₃', w₃']; field_simp [hy₃'0]
  have hline₃ : w₃' = α * t₃' + β := by dsimp only [t₃', w₃']; field_simp [hy₃'0]; linarith
  have h1α₁ : w₁ * (1 - α * x₁) = β := by rw [hx₁w]; field_simp [hw₁0]; linarith
  have h1α₂ : w₂ * (1 - α * x₂) = β := by rw [hx₂w]; field_simp [hw₂0]; linarith
  have h1α₃ : w₃' * (1 - α * x₃) = β := by rw [hx₃w]; field_simp [hw₃'0]; linarith
  have hsym₁ : x₁ + x₂ + x₃ = (α / β) ^ 2 := by rw [he₁, hℓ]
  have hsym₂ : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = (A : ℚ) + 2 * α / β ^ 2 := by
    rw [he₂, hν, hℓ]; field_simp [hβ0]; ring
  have hsym₃ : x₁ * x₂ * x₃ = 1 / β ^ 2 - (B : ℚ) := by rw [he₃, hν]; field_simp [hβ0]
  have hc₃_eq : (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃) = c₃ := by
    have hexp : (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃) =
        1 - α * (x₁ + x₂ + x₃) + α ^ 2 * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) -
          α ^ 3 * (x₁ * x₂ * x₃) := by ring
    rw [hexp, hsym₁, hsym₂, hsym₃]; dsimp only [c₃, δc]; field_simp [hβ0]; ring
  have hsum_t : c₃ * (t₁ + t₂ + t₃') = -c₂ := by
    have ht₁' : t₁ * (1 - α * x₁) = β * x₁ := by
      have h1 : x₁ * w₁ = t₁ := by rw [hx₁w]; field_simp [hw₁0]
      linear_combination x₁ * h1α₁ + (1 - α * x₁) * (-h1)
    have ht₂' : t₂ * (1 - α * x₂) = β * x₂ := by
      have h2 : x₂ * w₂ = t₂ := by rw [hx₂w]; field_simp [hw₂0]
      linear_combination x₂ * h1α₂ + (1 - α * x₂) * (-h2)
    have ht₃' : t₃' * (1 - α * x₃) = β * x₃ := by
      have h3 : x₃ * w₃' = t₃' := by rw [hx₃w]; field_simp [hw₃'0]
      linear_combination x₃ * h1α₃ + (1 - α * x₃) * (-h3)
    have hlin : (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃) * (t₁ + t₂ + t₃') =
        β * (x₁ * (1 - α * x₂) * (1 - α * x₃) +
          x₂ * (1 - α * x₁) * (1 - α * x₃) +
          x₃ * (1 - α * x₁) * (1 - α * x₂)) := by
      linear_combination
        (1 - α * x₂) * (1 - α * x₃) * ht₁' +
        (1 - α * x₁) * (1 - α * x₃) * ht₂' +
        (1 - α * x₁) * (1 - α * x₂) * ht₃'
    rw [hc₃_eq] at hlin
    rw [hlin]
    have hexp : x₁ * (1 - α * x₂) * (1 - α * x₃) +
        x₂ * (1 - α * x₁) * (1 - α * x₃) +
        x₃ * (1 - α * x₁) * (1 - α * x₂) =
        (x₁ + x₂ + x₃) - 2 * α * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) +
          3 * α ^ 2 * (x₁ * x₂ * x₃) := by ring
    rw [hexp, hsym₁, hsym₂, hsym₃]; dsimp only [c₂]; field_simp [hβ0]; ring
  have ht₃_eq : tCoord (Point.some x₃ y₃ (nonsingular_add h₁ h₂ hxy)) = -t₃' := by
    simp only [tCoord, t₃', hy₃_neg]; field_simp [hy₃'0]
  have hdiff_val : -t₃' - (t₁ + t₂) = c₂ / c₃ := by
    rw [eq_div_iff hc₃0]; linear_combination -hsum_t
  have hdiff_eq : tCoord (Point.some x₃ y₃ (nonsingular_add h₁ h₂ hxy)) -
      (tCoord (Point.some x₁ y₁ h₁) + tCoord (Point.some x₂ y₂ h₂)) = c₂ / c₃ := by
    rw [ht₃_eq]; exact hdiff_val
  have hvdiff : ValGe p (5 * (r : ℤ)) (c₂ / c₃) := valGe_div_unit hvc₂ hc₃0 hc₃v
  have hvt₃' : ValGe p (r : ℤ) t₃' := by
    rw [show t₃' = -(t₁ + t₂ + c₂ / c₃) by linarith]
    exact valGe_neg (valGe_add (valGe_add hvt₁ hvt₂) (valGe_of_le (by omega) hvdiff))
  have hvw₃' : ValGe p (3 * (r : ℤ)) w₃' := by
    rw [hline₃]
    exact valGe_add (valGe_of_le (by omega) (valGe_mul hvα hvt₃')) hvβ
  have hvy₃ : padicValRat p y₃ ≤ -3 * (r : ℤ) := by
    rcases hvw₃' with h0 | hv
    · exact absurd h0 hw₃'0
    · have hvw_eq : padicValRat p w₃' = -padicValRat p y₃ := by
        dsimp only [w₃']
        rw [padicValRat.div (by norm_num) hy₃'0, padicValRat.neg, padicValRat.one,
          zero_sub, hy₃_neg, padicValRat.neg]
      omega
  obtain ⟨hx₃0, _, hpair₃⟩ := val_pairing_of_neg_y (p := p) heq₃ hy₃0 (by omega)
  have hvx₃ : padicValRat p x₃ ≤ -2 * (r : ℤ) := by omega
  exact ⟨⟨hx₃0, hy₃0, hvx₃, hvy₃⟩, hdiff_eq.symm ▸ hvdiff⟩

lemma filtration_add {A B : ℤ} {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    {P₁ P₂ : (intCurve A B).Point}
    (hP₁ : InFiltration p r P₁) (hP₂ : InFiltration p r P₂) :
    InFiltration p r (P₁ + P₂) ∧
      ValGe p (5 * (r : ℤ)) (tCoord (P₁ + P₂) - (tCoord P₁ + tCoord P₂)) := by
  cases P₁ with
  | zero =>
    rw [show (Point.zero : (intCurve A B).Point) = 0 from rfl, zero_add]
    refine ⟨hP₂, ?_⟩
    have h0 : tCoord (0 : (intCurve A B).Point) = 0 := rfl
    rw [h0, zero_add, sub_self]; exact valGe_zero p _
  | some x₁ y₁ h₁ =>
    cases P₂ with
    | zero =>
      rw [show (Point.zero : (intCurve A B).Point) = 0 from rfl, add_zero]
      refine ⟨hP₁, ?_⟩
      have h0 : tCoord (0 : (intCurve A B).Point) = 0 := rfl
      rw [h0, add_zero, sub_self]; exact valGe_zero p _
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = (intCurve A B).negY x₂ y₂
      · rw [Point.add_of_Y_eq hxy.1 hxy.2]
        refine ⟨trivial, ?_⟩
        have hy : y₁ = -y₂ := by simpa [shortCurve_negY] using hxy.2
        have hdiff : tCoord (0 : (intCurve A B).Point) -
            (tCoord (Point.some x₁ y₁ h₁) + tCoord (Point.some x₂ y₂ h₂)) = 0 := by
          simp only [tCoord, hxy.1, hy]; ring
        rw [hdiff]; exact valGe_zero p _
      · exact filtration_add_some hr hP₁ hP₂ hxy

lemma filtration_nsmul {A B : ℤ} {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    {P : (intCurve A B).Point} (hP : InFiltration p r P) (n : ℕ) :
    InFiltration p r (n • P) ∧
      ValGe p (5 * (r : ℤ)) (tCoord (n • P) - (n : ℚ) * tCoord P) := by
  induction n with
  | zero =>
    rw [zero_nsmul, Nat.cast_zero, zero_mul]
    refine ⟨trivial, ?_⟩
    have h0 : tCoord (0 : (intCurve A B).Point) = 0 := rfl
    rw [h0, sub_self]; exact valGe_zero p _
  | succ n ih =>
    rw [succ_nsmul]
    obtain ⟨hadd, hcong⟩ := filtration_add hr ih.1 hP
    refine ⟨hadd, ?_⟩
    have hrew : tCoord (n • P + P) - ((n + 1 : ℕ) : ℚ) * tCoord P =
        (tCoord (n • P + P) - (tCoord (n • P) + tCoord P)) +
          (tCoord (n • P) - (n : ℚ) * tCoord P) := by push_cast; ring
    rw [hrew]; exact valGe_add hcong ih.2

lemma filtration_no_torsion {A B : ℤ} {p : ℕ} [hp : Fact p.Prime] :
    ∀ m : ℕ, 0 < m →
      ∀ P : (intCurve A B).Point, InFiltration p 1 P → P ≠ 0 → m • P ≠ 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm P hP hP0 hmP
    cases P with
    | zero => exact hP0 rfl
    | some x y hns =>
      rcases hP with ⟨hx0, hy0, hvx, hvy⟩
      have heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ) :=
        (shortCurve_equation_iff (A : ℚ) (B : ℚ) x y).mp hns.1
      have hpair : 2 * padicValRat p y = 3 * padicValRat p x :=
        (val_pairing_of_neg_x heq hx0 (by omega)).2
      let t : ℚ := -x / y
      have ht0 : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0) hy0
      have hvt_eq : padicValRat p t = padicValRat p x - padicValRat p y := by
        dsimp only [t]; rw [padicValRat.div (neg_ne_zero.mpr hx0) hy0, padicValRat.neg]
      have hvt_pos : 1 ≤ padicValRat p t := by omega
      let r : ℕ := (padicValRat p t).toNat
      have hr_cast : (r : ℤ) = padicValRat p t := Int.toNat_of_nonneg (by omega)
      have hr1 : 1 ≤ r := by omega
      have hPr : InFiltration p r (Point.some x y hns) := ⟨hx0, hy0, by omega, by omega⟩
      by_cases hdvd : p ∣ m
      · obtain ⟨k, hk⟩ := hdvd
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk_eq : k = 0 := by omega
          rw [hk_eq, mul_zero] at hk
          omega
        have hk_lt : k < m := by have := hp.out.two_le; nlinarith
        obtain ⟨hp_filt, hp_cong⟩ := filtration_nsmul hr1 hPr p
        let Q := p • Point.some x y hns
        have hQ1 : InFiltration p 1 Q := by
          change InFiltration p r Q at hp_filt
          cases hQ : Q with
          | zero => trivial
          | some xq yq hq =>
            rw [hQ] at hp_filt
            rcases hp_filt with ⟨hxq0, hyq0, hvxq, hvyq⟩
            exact ⟨hxq0, hyq0, by omega, by omega⟩
        have hQ0 : Q ≠ 0 := by
          intro hQz
          have htQ : tCoord Q = 0 := by rw [hQz]; rfl
          change ValGe p (5 * (r : ℤ)) (tCoord Q - (p : ℚ) * t) at hp_cong
          rw [htQ, zero_sub] at hp_cong
          have hneg : ValGe p (5 * (r : ℤ)) ((p : ℚ) * t) := by simpa using valGe_neg hp_cong
          have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
          rcases hneg with h0 | hv
          · exact mul_ne_zero hp0 ht0 h0
          · rw [padicValRat.mul hp0 ht0, padicValRat.self hp.out.one_lt, ← hr_cast] at hv; omega
        have hkQ : k • Q = 0 := by
          dsimp only [Q]; rw [← mul_nsmul, ← hk]; exact hmP
        exact ih k hk_lt hk_pos Q hQ1 hQ0 hkQ
      · obtain ⟨_, hm_cong⟩ := filtration_nsmul hr1 hPr m
        have ht0' : tCoord (m • Point.some x y hns) = 0 := by rw [hmP]; rfl
        change ValGe p (5 * (r : ℤ)) (tCoord (m • Point.some x y hns) - (m : ℚ) * t) at hm_cong
        rw [ht0', zero_sub] at hm_cong
        have hpos : ValGe p (5 * (r : ℤ)) ((m : ℚ) * t) := by simpa using valGe_neg hm_cong
        have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
        rcases hpos with h0 | hv
        · exact mul_ne_zero hm0 ht0 h0
        · rw [padicValRat.mul hm0 ht0, padicValRat.of_nat,
            multiplicity_eq_zero_of_not_dvd hdvd, Nat.cast_zero, zero_add, ← hr_cast] at hv
          omega

theorem integral_torsion_den_eq_one (A B : ℤ) {x y : ℚ}
    (hns : (intCurve A B).Nonsingular x y)
    (htors : ∃ k : ℕ, 0 < k ∧ k • (Point.some x y hns) = 0) :
    x.den = 1 ∧ y.den = 1 := by
  obtain ⟨k, hk, hkP⟩ := htors
  suffices h : ∀ p : ℕ, p.Prime → ValGe p 0 x ∧ ValGe p 0 y by
    exact ⟨(den_eq_one_iff_forall_valGe_zero x).mpr fun p hp => (h p hp).1,
      (den_eq_one_iff_forall_valGe_zero y).mpr fun p hp => (h p hp).2⟩
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  by_contra hnot
  rw [not_and_or] at hnot
  exact filtration_no_torsion k hk (Point.some x y hns)
    (inFiltration_of_not_valGe hns hnot) (Point.some_ne_zero hns) hkP

lemma int_of_den_eq_one {q : ℚ} (hq : q.den = 1) : ((q.num : ℤ) : ℚ) = q := by
  have h := Rat.num_div_den q; rw [hq, Nat.cast_one, div_one] at h; exact h

theorem integral_torsion_dvd_disc (A B : ℤ) {x y : ℚ}
    (hns : (intCurve A B).Nonsingular x y)
    (htors : ∃ k : ℕ, 0 < k ∧ k • (Point.some x y hns) = 0) :
    y.num = 0 ∨ y.num ^ 2 ∣ 4 * A ^ 3 + 27 * B ^ 2 := by
  obtain ⟨hxd, hyd⟩ := integral_torsion_den_eq_one A B hns htors
  have hx_eq : (x.num : ℚ) = x := int_of_den_eq_one hxd
  have hy_eq : (y.num : ℚ) = y := int_of_den_eq_one hyd
  by_cases hy0 : y.num = 0
  · exact Or.inl hy0
  · right
    have hyq0 : y ≠ 0 := by rw [← hy_eq]; exact Int.cast_ne_zero.mpr hy0
    have hyne : y ≠ (intCurve A B).negY x y := by
      rw [shortCurve_negY]; intro h; exact hyq0 (by linarith)
    let P := Point.some x y hns
    have h2P_eq : P + P = Point.some _ _ (nonsingular_add hns hns fun h => hyne h.2) :=
      Point.add_self_of_Y_ne hyne
    obtain ⟨k, hk, hkP⟩ := htors
    have h2tors : ∃ m : ℕ, 0 < m ∧ m • (P + P) = 0 :=
      ⟨k, hk, by rw [nsmul_add, hkP, add_zero]⟩
    rw [h2P_eq] at h2tors
    obtain ⟨hx2d, _⟩ := integral_torsion_den_eq_one A B _ h2tors
    let x₂ : ℚ := (intCurve A B).addX x x ((intCurve A B).slope x x y y)
    have hx2_eq : (x₂.num : ℚ) = x₂ := int_of_den_eq_one hx2d
    have hx2_formula : x₂ = ((3 * x ^ 2 + (A : ℚ)) / (2 * y)) ^ 2 - 2 * x := by
      dsimp only [x₂]; rw [slope_of_Y_ne rfl hyne]; simp only [addX, shortCurve_negY]; ring
    have hmul_q : ((3 * x.num ^ 2 + A) ^ 2 : ℚ) =
        ((4 * (x₂.num + 2 * x.num) * y.num ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hx_eq, hy_eq, hx2_eq]
      have h2y2 : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hyq0)
      have hsq : ((3 * x ^ 2 + (A : ℚ)) / (2 * y)) ^ 2 = x₂ + 2 * x := by linarith
      rw [div_pow, div_eq_iff h2y2] at hsq; linarith
    have hmul_z : (3 * x.num ^ 2 + A) ^ 2 = y.num ^ 2 * (4 * (x₂.num + 2 * x.num)) := by
      apply Int.cast_injective (α := ℚ); push_cast; rw [hmul_q]; push_cast; ring
    have hdvd1 : y.num ^ 2 ∣ (3 * x.num ^ 2 + A) ^ 2 := ⟨4 * (x₂.num + 2 * x.num), hmul_z⟩
    have heq_z : y.num ^ 2 = x.num ^ 3 + A * x.num + B := by
      apply Int.cast_injective (α := ℚ); push_cast; rw [hx_eq, hy_eq]
      exact (shortCurve_equation_iff (A : ℚ) (B : ℚ) x y).mp hns.1
    have hdvd2 : y.num ^ 2 ∣ x.num ^ 3 + A * x.num + B := ⟨1, by linarith⟩
    have hid : (-27 * x.num ^ 3 - 27 * A * x.num + 27 * B) * (x.num ^ 3 + A * x.num + B) +
        (3 * x.num ^ 2 + 4 * A) * (3 * x.num ^ 2 + A) ^ 2 = 4 * A ^ 3 + 27 * B ^ 2 := by ring
    rw [← hid]
    exact dvd_add (dvd_mul_of_dvd_right hdvd2 _) (dvd_mul_of_dvd_right hdvd1 _)

end IntegralNagellLutz

section CurveScaling

lemma scale_equation_iff {A B u : ℚ} (hu : u ≠ 0) (x y : ℚ) :
    (shortCurve (u ^ 4 * A) (u ^ 6 * B)).toAffine.Equation (u ^ 2 * x) (u ^ 3 * y) ↔
      (shortCurve A B).toAffine.Equation x y := by
  rw [shortCurve_equation_iff, shortCurve_equation_iff]
  have hu6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
  exact ⟨fun h => mul_left_cancel₀ hu6 (by linear_combination h),
    fun h => by linear_combination u ^ 6 * h⟩

lemma scale_nonsingular_iff {A B u : ℚ} (hu : u ≠ 0) (x y : ℚ) :
    (shortCurve (u ^ 4 * A) (u ^ 6 * B)).toAffine.Nonsingular (u ^ 2 * x) (u ^ 3 * y) ↔
      (shortCurve A B).toAffine.Nonsingular x y := by
  rw [nonsingular_iff', nonsingular_iff', scale_equation_iff hu]
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have hu4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu
  have h1 : 0 * (u ^ 3 * y) - (3 * (u ^ 2 * x) ^ 2 + 2 * 0 * (u ^ 2 * x) + u ^ 4 * A) =
      u ^ 4 * (0 * y - (3 * x ^ 2 + 2 * 0 * x + A)) := by ring
  have h2 : 2 * (u ^ 3 * y) + 0 * (u ^ 2 * x) + 0 = u ^ 3 * (2 * y + 0 * x + 0) := by ring
  change (shortCurve A B).toAffine.Equation x y ∧
      (0 * (u ^ 3 * y) - (3 * (u ^ 2 * x) ^ 2 + 2 * 0 * (u ^ 2 * x) + u ^ 4 * A) ≠ 0 ∨
        2 * (u ^ 3 * y) + 0 * (u ^ 2 * x) + 0 ≠ 0) ↔
    (shortCurve A B).toAffine.Equation x y ∧
      (0 * y - (3 * x ^ 2 + 2 * 0 * x + A) ≠ 0 ∨ 2 * y + 0 * x + 0 ≠ 0)
  rw [h1, h2, mul_ne_zero_iff_left hu4, mul_ne_zero_iff_left hu3]

lemma scale_slope {A B u : ℚ} (hu : u ≠ 0) (x₁ x₂ y₁ y₂ : ℚ) :
    (shortCurve (u ^ 4 * A) (u ^ 6 * B)).toAffine.slope
      (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * (shortCurve A B).toAffine.slope x₁ x₂ y₁ y₂ := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  by_cases hx : x₁ = x₂
  · have hx' : u ^ 2 * x₁ = u ^ 2 * x₂ := by rw [hx]
    by_cases hy : y₁ = (shortCurve A B).toAffine.negY x₂ y₂
    · have hy' : u ^ 3 * y₁ =
          (shortCurve (u ^ 4 * A) (u ^ 6 * B)).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂) := by
        simp only [shortCurve_negY] at hy ⊢; rw [hy]; ring
      rw [slope_of_Y_eq hx' hy', slope_of_Y_eq hx hy, mul_zero]
    · have hy' : u ^ 3 * y₁ ≠
          (shortCurve (u ^ 4 * A) (u ^ 6 * B)).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂) := by
        simp only [shortCurve_negY] at hy ⊢
        exact fun h => hy (mul_left_cancel₀ hu3 (by linarith))
      rw [slope_of_Y_ne hx' hy', slope_of_Y_ne hx hy]
      simp only [shortCurve_negY]; field_simp [hu]; ring
  · have hx' : u ^ 2 * x₁ ≠ u ^ 2 * x₂ := fun h => hx (mul_left_cancel₀ hu2 h)
    rw [slope_of_X_ne hx', slope_of_X_ne hx]; field_simp [hu]

def scalePoint {A B u : ℚ} (hu : u ≠ 0) :
    (shortCurve A B).toAffine.Point →+
      (shortCurve (u ^ 4 * A) (u ^ 6 * B)).toAffine.Point where
  toFun P := match P with
    | .zero => 0
    | .some x y h =>
      .some (u ^ 2 * x) (u ^ 3 * y) ((scale_nonsingular_iff hu x y).mpr h)
  map_zero' := rfl
  map_add' P Q := by
    have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
    cases P with
    | zero =>
      rw [show (Point.zero : (shortCurve A B).toAffine.Point) = 0 from rfl, zero_add, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        rw [show (Point.zero : (shortCurve A B).toAffine.Point) = 0 from rfl, add_zero, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (shortCurve A B).toAffine.negY x₂ y₂
        · have hxy' : u ^ 2 * x₁ = u ^ 2 * x₂ ∧ u ^ 3 * y₁ =
              (shortCurve (u ^ 4 * A) (u ^ 6 * B)).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂) := by
            refine ⟨by rw [hxy.1], ?_⟩; simp only [shortCurve_negY] at hxy ⊢; rw [hxy.2]; ring
          rw [Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq hxy'.1 hxy'.2]
        · have hxy' : ¬(u ^ 2 * x₁ = u ^ 2 * x₂ ∧ u ^ 3 * y₁ =
              (shortCurve (u ^ 4 * A) (u ^ 6 * B)).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂)) := by
            rintro ⟨hx, hy⟩; apply hxy
            refine ⟨mul_left_cancel₀ hu2 hx, ?_⟩
            simp only [shortCurve_negY] at hy ⊢; exact mul_left_cancel₀ hu3 (by linarith)
          rw [Point.add_some hxy, Point.add_some hxy']
          simp only [Point.some.injEq]
          rw [scale_slope hu]
          exact ⟨by simp only [addX]; ring,
            by simp only [addY, negAddY, addX, shortCurve_negY]; ring⟩

lemma scalePoint_injective {A B u : ℚ} (hu : u ≠ 0) :
    Function.Injective (scalePoint (A := A) (B := B) hu) := by
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · exact absurd h.symm (Point.some_ne_zero _)
  · exact absurd h (Point.some_ne_zero _)
  · simp only [scalePoint, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Point.some.injEq] at h
    simp only [Point.some.injEq]
    exact ⟨mul_left_cancel₀ hu2 h.1, mul_left_cancel₀ hu3 h.2⟩

lemma scalePoint_nsmul_eq_zero_iff {A B u : ℚ} (hu : u ≠ 0)
    (P : (shortCurve A B).toAffine.Point) (k : ℕ) :
    k • scalePoint hu P = 0 ↔ k • P = 0 := by
  rw [← map_nsmul, ← map_zero (scalePoint hu)]
  exact (scalePoint_injective hu).eq_iff

end CurveScaling

section IntGroupLawAndBox

def exactDivInt (num den : ℤ) : ℤ :=
  if Encodable.encode num % 2 = Encodable.encode den % 2 then
    Int.ofNat (num.natAbs / den.natAbs)
  else
    -(Int.ofNat (num.natAbs / den.natAbs))

lemma int_encode_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := by
  change Nat.bit false n = 2 * n; simp

lemma int_encode_natCast (n : ℕ) : Encodable.encode (n : ℤ) = 2 * n :=
  int_encode_ofNat n

lemma int_encode_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Nat.bit true n = 2 * n + 1; simp

lemma exactDivInt_mul_cancel {num den : ℤ} (_ : den ≠ 0)
    (hmod : num.natAbs % den.natAbs = 0) :
    exactDivInt num den * den = num := by
  have hmul : num.natAbs / den.natAbs * den.natAbs = num.natAbs :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  unfold exactDivInt
  cases num with
  | ofNat a =>
    cases den with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, Int.natAbs_natCast] at hmul ⊢
      have hm : 2 * a % 2 = 2 * b % 2 := by omega
      simp only [hm, ↓reduceIte]; exact_mod_cast hmul
    | negSucc b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, int_encode_negSucc,
        Int.natAbs_natCast, Int.natAbs_negSucc] at hmul ⊢
      have hm : 2 * a % 2 ≠ (2 * b + 1) % 2 := by omega
      simp only [hm, ↓reduceIte, Int.negSucc_eq]
      have hmulz : ((a / (b + 1) : ℕ) : ℤ) * ((b + 1 : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast hmul
      push_cast at hmulz ⊢; linarith
  | negSucc a =>
    cases den with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, int_encode_negSucc,
        Int.natAbs_natCast, Int.natAbs_negSucc] at hmul ⊢
      have hm : (2 * a + 1) % 2 ≠ 2 * b % 2 := by omega
      simp only [hm, ↓reduceIte, Int.negSucc_eq]
      have hmulz : (((a + 1) / b : ℕ) : ℤ) * (b : ℤ) = ((a + 1 : ℕ) : ℤ) := by exact_mod_cast hmul
      push_cast at hmulz ⊢; linarith
    | negSucc b =>
      simp only [int_encode_negSucc, Int.ofNat_eq_natCast, Int.natAbs_negSucc] at hmul ⊢
      have hm : (2 * a + 1) % 2 = (2 * b + 1) % 2 := by omega
      simp only [hm, ↓reduceIte, Int.negSucc_eq]
      have hmulz : (((a + 1) / (b + 1) : ℕ) : ℤ) * ((b + 1 : ℕ) : ℤ) = ((a + 1 : ℕ) : ℤ) := by
        exact_mod_cast hmul
      push_cast at hmulz ⊢; linarith

def intAdd (A' : ℤ) : Option (Option (ℤ × ℤ)) → Option (Option (ℤ × ℤ)) →
    Option (Option (ℤ × ℤ))
  | none, _ => none
  | _, none => none
  | some none, q => q
  | p, some none => p
  | some (some (x₁, y₁)), some (some (x₂, y₂)) =>
    if x₁ = x₂ ∧ y₁ = -y₂ then
      some none
    else
      let num : ℤ := if x₁ = x₂ then 3 * x₁ * x₁ + A' else y₁ - y₂
      let den : ℤ := if x₁ = x₂ then 2 * y₁ else x₁ - x₂
      if den ≠ 0 ∧ num.natAbs % den.natAbs = 0 then
        let lam : ℤ := exactDivInt num den
        let x₃ : ℤ := lam * lam - x₁ - x₂
        let y₃ : ℤ := -(lam * (x₃ - x₁) + y₁)
        some (some (x₃, y₃))
      else
        none

def intMul (A' : ℤ) (k : ℕ) (p : ℤ × ℤ) : Option (Option (ℤ × ℤ)) :=
  (fun acc => intAdd A' acc (some (some p)))^[k] (some none)

def Represents {A' B' : ℤ} :
    Option (ℤ × ℤ) → (intCurve A' B').Point → Prop
  | none, P => P = 0
  | some (x, y), P => ∃ hns, P = Point.some (x : ℚ) (y : ℚ) hns

lemma intAdd_sound {A' B' : ℤ} {p q r : Option (ℤ × ℤ)}
    {P Q : (intCurve A' B').Point}
    (hp : Represents p P) (hq : Represents q Q)
    (hadd : intAdd A' (some p) (some q) = some r) :
    Represents r (P + Q) := by
  cases p with
  | none => simp only [intAdd, Option.some.injEq] at hadd; subst hadd; rw [hp, zero_add]; exact hq
  | some p1 =>
    rcases p1 with ⟨x₁, y₁⟩
    cases q with
    | none => simp only [intAdd, Option.some.injEq] at hadd; subst hadd; rw [hq, add_zero]; exact hp
    | some p2 =>
      rcases p2 with ⟨x₂, y₂⟩
      rcases hp with ⟨h₁, rfl⟩
      rcases hq with ⟨h₂, rfl⟩
      dsimp only [intAdd] at hadd
      by_cases hneg : x₁ = x₂ ∧ y₁ = -y₂
      · rw [ite_eq_left hneg] at hadd
        simp only [Option.some.injEq] at hadd; subst hadd
        have hx : (x₁ : ℚ) = (x₂ : ℚ) := by exact_mod_cast hneg.1
        have hy : (y₁ : ℚ) = (intCurve A' B').negY (x₂ : ℚ) (y₂ : ℚ) := by
          rw [shortCurve_negY]; exact_mod_cast hneg.2
        exact Point.add_of_Y_eq hx hy
      · rw [ite_eq_right hneg] at hadd
        let num : ℤ := if x₁ = x₂ then 3 * x₁ * x₁ + A' else y₁ - y₂
        let den : ℤ := if x₁ = x₂ then 2 * y₁ else x₁ - x₂
        let lam : ℤ := exactDivInt num den
        change (if den ≠ 0 ∧ num.natAbs % den.natAbs = 0 then
          some (some (lam * lam - x₁ - x₂, -(lam * (lam * lam - x₁ - x₂ - x₁) + y₁)))
          else none) = some r at hadd
        by_cases hdiv : den ≠ 0 ∧ num.natAbs % den.natAbs = 0
        · rw [ite_eq_left hdiv] at hadd
          simp only [Option.some.injEq] at hadd; subst hadd
          have hxy : ¬((x₁ : ℚ) = (x₂ : ℚ) ∧ (y₁ : ℚ) = (intCurve A' B').negY (x₂ : ℚ) (y₂ : ℚ)) := by
            rintro ⟨hx, hy⟩; apply hneg
            refine ⟨Int.cast_injective hx, ?_⟩
            rw [shortCurve_negY] at hy; exact Int.cast_injective (by simpa using hy)
          rw [Point.add_some hxy]
          have hlam_mul : lam * den = num := exactDivInt_mul_cancel hdiv.1 hdiv.2
          have hdenq : (den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdiv.1
          have hlam_eq : (lam : ℚ) = (intCurve A' B').slope (x₁ : ℚ) (x₂ : ℚ) (y₁ : ℚ) (y₂ : ℚ) := by
            by_cases hx : x₁ = x₂
            · have hx' : (x₁ : ℚ) = (x₂ : ℚ) := by exact_mod_cast hx
              have hyne : (y₁ : ℚ) ≠ (intCurve A' B').negY (x₂ : ℚ) (y₂ : ℚ) := fun h => hxy ⟨hx', h⟩
              rw [slope_of_Y_ne hx' hyne]; simp only [shortCurve_negY]
              have hnum : num = 3 * x₁ * x₁ + A' := by simp [num, hx]
              have hden : den = 2 * y₁ := by simp [den, hx]
              have hq : (lam : ℚ) * (2 * (y₁ : ℚ)) = 3 * (x₁ : ℚ) ^ 2 + (A' : ℚ) := by
                have := congrArg (Int.cast (R := ℚ)) hlam_mul
                rw [hnum, hden] at this; push_cast at this; linarith
              have h2y0 : (y₁ : ℚ) - -(y₁ : ℚ) ≠ 0 := by
                rw [hden] at hdenq; push_cast at hdenq
                intro h0; exact hdenq (by linarith)
              rw [eq_div_iff h2y0]; linarith
            · have hx' : (x₁ : ℚ) ≠ (x₂ : ℚ) := fun h => hx (Int.cast_injective h)
              rw [slope_of_X_ne hx']
              have hnum : num = y₁ - y₂ := by simp [num, hx]
              have hden : den = x₁ - x₂ := by simp [den, hx]
              have hq : (lam : ℚ) * ((x₁ : ℚ) - (x₂ : ℚ)) = (y₁ : ℚ) - (y₂ : ℚ) := by
                have := congrArg (Int.cast (R := ℚ)) hlam_mul
                rw [hnum, hden] at this; push_cast at this; exact this
              rw [eq_div_iff (sub_ne_zero.mpr hx')]; linarith
          have hx3 : (intCurve A' B').addX (x₁ : ℚ) (x₂ : ℚ)
              ((intCurve A' B').slope (x₁ : ℚ) (x₂ : ℚ) (y₁ : ℚ) (y₂ : ℚ)) =
              ((lam * lam - x₁ - x₂ : ℤ) : ℚ) := by
            rw [← hlam_eq]; simp only [addX]; push_cast; ring
          have hy3 : (intCurve A' B').addY (x₁ : ℚ) (x₂ : ℚ) (y₁ : ℚ)
              ((intCurve A' B').slope (x₁ : ℚ) (x₂ : ℚ) (y₁ : ℚ) (y₂ : ℚ)) =
              ((-(lam * (lam * lam - x₁ - x₂ - x₁) + y₁) : ℤ) : ℚ) := by
            rw [← hlam_eq]; simp only [addY, negAddY, addX, shortCurve_negY]; push_cast; ring
          have hns3 : (intCurve A' B').Nonsingular ((lam * lam - x₁ - x₂ : ℤ) : ℚ)
              ((-(lam * (lam * lam - x₁ - x₂ - x₁) + y₁) : ℤ) : ℚ) := by
            rw [← hx3, ← hy3]; exact nonsingular_add h₁ h₂ hxy
          refine ⟨hns3, ?_⟩
          simp only [Point.some.injEq]
          exact ⟨hx3, hy3⟩
        · rw [ite_eq_right hdiv] at hadd; exact absurd hadd (by simp)

lemma intAdd_complete {A' B' : ℤ} {p q : Option (ℤ × ℤ)}
    {P Q : (intCurve A' B').Point}
    (hp : Represents p P) (hq : Represents q Q)
    (hint : P + Q = 0 ∨ ∃ (x₃ y₃ : ℚ) (h₃ : _),
      P + Q = Point.some x₃ y₃ h₃ ∧ x₃.den = 1 ∧ y₃.den = 1) :
    ∃ r, intAdd A' (some p) (some q) = some r ∧ Represents r (P + Q) := by
  cases p with
  | none => refine ⟨q, rfl, ?_⟩; rw [hp, zero_add]; exact hq
  | some p1 =>
    rcases p1 with ⟨x₁, y₁⟩
    cases q with
    | none => refine ⟨some (x₁, y₁), rfl, ?_⟩; rw [hq, add_zero]; exact hp
    | some p2 =>
      rcases p2 with ⟨x₂, y₂⟩
      rcases hp with ⟨h₁, rfl⟩
      rcases hq with ⟨h₂, rfl⟩
      by_cases hneg : x₁ = x₂ ∧ y₁ = -y₂
      · refine ⟨none, by simp [intAdd, hneg], ?_⟩
        have hx : (x₁ : ℚ) = (x₂ : ℚ) := by exact_mod_cast hneg.1
        have hy : (y₁ : ℚ) = (intCurve A' B').negY (x₂ : ℚ) (y₂ : ℚ) := by
          rw [shortCurve_negY]; exact_mod_cast hneg.2
        exact Point.add_of_Y_eq hx hy
      · have hxy : ¬((x₁ : ℚ) = (x₂ : ℚ) ∧ (y₁ : ℚ) = (intCurve A' B').negY (x₂ : ℚ) (y₂ : ℚ)) := by
          rintro ⟨hx, hy⟩; apply hneg
          refine ⟨Int.cast_injective hx, ?_⟩
          rw [shortCurve_negY] at hy; exact Int.cast_injective (by simpa using hy)
        have hsum_eq := Point.add_some (h₁ := h₁) (h₂ := h₂) hxy
        rcases hint with h0 | ⟨x₃, y₃, h₃, hsum, hx3d, _⟩
        · rw [hsum_eq] at h0; exact absurd h0 (Point.some_ne_zero _)
        · rw [hsum_eq, Point.some.injEq] at hsum
          let ℓ : ℚ := (intCurve A' B').slope (x₁ : ℚ) (x₂ : ℚ) (y₁ : ℚ) (y₂ : ℚ)
          have hℓsq : ℓ ^ 2 = x₃ + (x₁ : ℚ) + (x₂ : ℚ) := by
            have hx3 : x₃ = ℓ ^ 2 - (x₁ : ℚ) - (x₂ : ℚ) := by
              rw [← hsum.1]; simp only [addX]; ring
            linarith
          have hℓsq_den : (ℓ ^ 2).den = 1 := by
            rw [hℓsq, ← int_of_den_eq_one hx3d]
            have hcast : ((x₃.num + x₁ + x₂ : ℤ) : ℚ) = (x₃.num : ℚ) + (x₁ : ℚ) + (x₂ : ℚ) := by
              push_cast; rfl
            rw [← hcast]; exact Rat.den_intCast _
          have hℓden : ℓ.den = 1 := by
            have hsqd : ℓ.den * ℓ.den = 1 := by simpa [sq, Rat.mul_self_den] using hℓsq_den
            exact (mul_eq_one.mp hsqd).1
          have hℓint : (ℓ.num : ℚ) = ℓ := int_of_den_eq_one hℓden
          let num : ℤ := if x₁ = x₂ then 3 * x₁ * x₁ + A' else y₁ - y₂
          let den : ℤ := if x₁ = x₂ then 2 * y₁ else x₁ - x₂
          have hden_ne : den ≠ 0 := by
            by_cases hx : x₁ = x₂
            · simp only [den, hx, ↓reduceIte]
              intro h2y; apply hneg; refine ⟨hx, ?_⟩
              have hy2eq : y₁ = y₂ := Int.cast_injective (Y_eq_of_Y_ne h₁.1 h₂.1
                (by exact_mod_cast hx) (fun h => hxy ⟨by exact_mod_cast hx, h⟩))
              omega
            · simp only [den, hx, ↓reduceIte]; omega
          have hnum_eq : num = ℓ.num * den := by
            apply Int.cast_injective (α := ℚ); push_cast; rw [hℓint]
            by_cases hx : x₁ = x₂
            · have hx' : (x₁ : ℚ) = (x₂ : ℚ) := by exact_mod_cast hx
              have hyne : (y₁ : ℚ) ≠ (intCurve A' B').negY (x₂ : ℚ) (y₂ : ℚ) := fun h => hxy ⟨hx', h⟩
              have hℓy : ℓ = (3 * (x₁ : ℚ) ^ 2 + (A' : ℚ)) / (2 * (y₁ : ℚ)) := by
                dsimp only [ℓ]; rw [slope_of_Y_ne hx' hyne]; simp only [shortCurve_negY]; ring
              have h2y0 : 2 * (y₁ : ℚ) ≠ 0 := by
                have hden' : (2 * y₁ : ℤ) ≠ 0 := by simpa [den, hx] using hden_ne
                exact_mod_cast hden'
              have hy10 : (y₁ : ℚ) ≠ 0 := fun h => h2y0 (by rw [h, mul_zero])
              rw [hℓy]; simp only [num, den, hx, ↓reduceIte]
              push_cast; field_simp [hy10]
            · have hx' : (x₁ : ℚ) ≠ (x₂ : ℚ) := fun h => hx (Int.cast_injective h)
              have hℓx : ℓ = ((y₁ : ℚ) - (y₂ : ℚ)) / ((x₁ : ℚ) - (x₂ : ℚ)) := by
                dsimp only [ℓ]; exact slope_of_X_ne hx'
              rw [hℓx]; simp only [num, den, hx, ↓reduceIte]
              push_cast; field_simp [sub_ne_zero.mpr hx']
          have hmod : num.natAbs % den.natAbs = 0 := by
            rw [hnum_eq, Int.natAbs_mul]; exact Nat.mul_mod_left ℓ.num.natAbs den.natAbs
          have hdiv : den ≠ 0 ∧ num.natAbs % den.natAbs = 0 := ⟨hden_ne, hmod⟩
          have hstep : intAdd A' (some (some (x₁, y₁))) (some (some (x₂, y₂))) =
              some (some (exactDivInt num den * exactDivInt num den - x₁ - x₂,
                -(exactDivInt num den * (exactDivInt num den * exactDivInt num den - x₁ - x₂ - x₁) +
                  y₁))) := by
            dsimp only [intAdd]; rw [ite_eq_right hneg]
            change (if den ≠ 0 ∧ num.natAbs % den.natAbs = 0 then _ else none) = _
            rw [ite_eq_left hdiv]
          exact ⟨_, hstep, intAdd_sound (p := some (x₁, y₁)) (q := some (x₂, y₂)) ⟨h₁, rfl⟩ ⟨h₂, rfl⟩ hstep⟩

lemma intMul_sound {A' B' : ℤ} {x y : ℤ}
    (hns : (intCurve A' B').Nonsingular (x : ℚ) (y : ℚ))
    {k : ℕ} {r : Option (ℤ × ℤ)} (hm : intMul A' k (x, y) = some r) :
    Represents r (k • Point.some (x : ℚ) (y : ℚ) hns) := by
  induction k generalizing r with
  | zero =>
    simp only [intMul, Function.iterate_zero, id_eq, Option.some.injEq] at hm
    subst hm; rw [zero_nsmul]; rfl
  | succ k ih =>
    rw [intMul, Function.iterate_succ_apply'] at hm
    cases hprev : intMul A' k (x, y) with
    | none => rw [intMul] at hprev; rw [hprev] at hm; simp [intAdd] at hm
    | some prev =>
      rw [intMul] at hprev; rw [hprev] at hm; rw [succ_nsmul]
      exact intAdd_sound (p := prev) (q := some (x, y)) (ih hprev) ⟨hns, rfl⟩ hm

lemma intMul_complete_of_torsion {A' B' : ℤ} {x y : ℤ}
    (hns : (intCurve A' B').Nonsingular (x : ℚ) (y : ℚ))
    (htors : ∃ m : ℕ, 0 < m ∧ m • Point.some (x : ℚ) (y : ℚ) hns = 0) (k : ℕ) :
    ∃ r, intMul A' k (x, y) = some r ∧
      Represents r (k • Point.some (x : ℚ) (y : ℚ) hns) := by
  obtain ⟨m, hm, hmP⟩ := htors
  induction k with
  | zero => exact ⟨none, rfl, by rw [zero_nsmul]; rfl⟩
  | succ k ih =>
    obtain ⟨prev, hprev, hrep⟩ := ih
    rw [intMul, Function.iterate_succ_apply', ← intMul, hprev, succ_nsmul]
    have hktors : ∃ j : ℕ, 0 < j ∧
        j • (k • Point.some (x : ℚ) (y : ℚ) hns + Point.some (x : ℚ) (y : ℚ) hns) = 0 :=
      ⟨m, hm, by rw [← succ_nsmul, ← mul_nsmul, mul_comm, mul_nsmul, hmP, nsmul_zero]⟩
    have hint : k • Point.some (x : ℚ) (y : ℚ) hns + Point.some (x : ℚ) (y : ℚ) hns = 0 ∨
        ∃ (x₃ y₃ : ℚ) (h₃ : _),
          k • Point.some (x : ℚ) (y : ℚ) hns + Point.some (x : ℚ) (y : ℚ) hns =
            Point.some x₃ y₃ h₃ ∧ x₃.den = 1 ∧ y₃.den = 1 := by
      cases hpt : k • Point.some (x : ℚ) (y : ℚ) hns + Point.some (x : ℚ) (y : ℚ) hns with
      | zero => exact Or.inl rfl
      | some x₃ y₃ h₃ =>
        rw [hpt] at hktors
        obtain ⟨hxd, hyd⟩ := integral_torsion_den_eq_one A' B' h₃ hktors
        exact Or.inr ⟨x₃, y₃, h₃, rfl, hxd, hyd⟩
    exact intAdd_complete (p := prev) (q := some (x, y)) hrep ⟨hns, rfl⟩ hint

def intRange (B : ℕ) : List ℤ :=
  (List.range (2 * B + 1)).map (Denumerable.ofNat ℤ)

lemma int_natAbs_le_iff_encode_lt (z : ℤ) (B : ℕ) :
    z.natAbs ≤ B ↔ Encodable.encode z < 2 * B + 1 := by
  cases z with
  | ofNat n => rw [int_encode_ofNat]; simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; omega
  | negSucc n => rw [int_encode_negSucc]; simp only [Int.natAbs_negSucc]; omega

lemma mem_intRange_iff (B : ℕ) (z : ℤ) : z ∈ intRange B ↔ z.natAbs ≤ B := by
  unfold intRange; rw [List.mem_map]
  constructor
  · rintro ⟨n, hn, rfl⟩
    rw [List.mem_range] at hn; rw [int_natAbs_le_iff_encode_lt, Denumerable.encode_ofNat]; exact hn
  · intro h
    exact ⟨Encodable.encode z, List.mem_range.mpr ((int_natAbs_le_iff_encode_lt z B).mp h),
      Denumerable.ofNat_encode z⟩

lemma intRange_nodup (B : ℕ) : (intRange B).Nodup :=
  List.Nodup.map
    (fun a b h => by simpa [Denumerable.encode_ofNat] using congrArg Encodable.encode h)
    List.nodup_range

def candY (A' B' : ℤ) : List ℤ :=
  let D : ℤ := 4 * A' * A' * A' + 27 * B' * B'
  (intRange D.natAbs).filter fun y =>
    decide (y = 0 ∨ (y ≠ 0 ∧ D.natAbs % (y.natAbs * y.natAbs) = 0))

def candX (A' B' y : ℤ) : List ℤ :=
  let bnd : ℕ := A'.natAbs + (B' - y * y).natAbs
  (intRange bnd).filter fun x => decide (y * y = x * x * x + A' * x + B')

def integralBox (A' B' : ℤ) : List (ℤ × ℤ) :=
  (candY A' B').flatMap fun y => (candX A' B' y).map fun x => (x, y)

lemma mem_integralBox_iff {A' B' : ℤ} (hD : 4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0) (p : ℤ × ℤ) :
    p ∈ integralBox A' B' ↔
      (p.2 ^ 2 = p.1 ^ 3 + A' * p.1 + B') ∧
        (p.2 = 0 ∨ p.2 ^ 2 ∣ 4 * A' ^ 3 + 27 * B' ^ 2) := by
  rcases p with ⟨x, y⟩
  unfold integralBox candY candX
  have hDeq : 4 * A' * A' * A' + 27 * B' * B' = 4 * A' ^ 3 + 27 * B' ^ 2 := by ring
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, mem_intRange_iff,
    decide_eq_true_eq, Prod.mk.injEq, hDeq]
  constructor
  · rintro ⟨y', ⟨_, hydiv⟩, x', ⟨_, hxy⟩, rfl, rfl⟩
    refine ⟨by linear_combination hxy, ?_⟩
    rcases hydiv with rfl | ⟨_, hmod⟩
    · exact Or.inl rfl
    · right; rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, sq]; exact Nat.dvd_of_mod_eq_zero hmod
  · rintro ⟨heq, hydiv⟩
    refine ⟨y, ⟨?_, ?_⟩, x, ⟨?_, by linear_combination heq⟩, rfl, rfl⟩
    · rcases hydiv with rfl | hdvd
      · simp
      · have h1 : (y ^ 2).natAbs ≤ (4 * A' ^ 3 + 27 * B' ^ 2).natAbs :=
          Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natAbs_dvd_natAbs.mpr hdvd)
        rw [Int.natAbs_pow, sq] at h1; exact (Nat.le_mul_self y.natAbs).trans h1
    · rcases hydiv with rfl | hdvd
      · exact Or.inl rfl
      · by_cases hy0 : y = 0
        · exact Or.inl hy0
        · right
          refine ⟨hy0, ?_⟩
          have hndvd : (y ^ 2).natAbs ∣ (4 * A' ^ 3 + 27 * B' ^ 2).natAbs :=
            Int.natAbs_dvd_natAbs.mpr hdvd
          rw [Int.natAbs_pow, sq] at hndvd; exact Nat.mod_eq_zero_of_dvd hndvd
    · by_cases hx0 : x = 0
      · simp [hx0]
      · let c : ℤ := B' - y * y
        have hfac : x * (x ^ 2 + A') = -c := by dsimp only [c]; linarith
        by_cases hc0 : c = 0
        · rw [hc0, neg_zero] at hfac
          have hsq : x ^ 2 = -A' := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left hx0)
          have habs : x.natAbs * x.natAbs = A'.natAbs := by
            have h := congrArg Int.natAbs hsq; rw [Int.natAbs_pow, sq, Int.natAbs_neg] at h; exact h
          exact (Nat.le_mul_self x.natAbs).trans (habs ▸ Nat.le_add_right _ _)
        · have hdvd : x.natAbs ∣ c.natAbs := by
            simpa using Int.natAbs_dvd_natAbs.mpr (show x ∣ -c from ⟨x ^ 2 + A', hfac.symm⟩)
          exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) hdvd).trans (Nat.le_add_left _ _)

lemma integralBox_nodup (A' B' : ℤ) : (integralBox A' B').Nodup := by
  unfold integralBox
  refine List.nodup_flatMap.mpr ⟨fun y _ =>
    List.Nodup.map (fun _ _ h => (Prod.mk.inj h).1) ((intRange_nodup _).filter _), ?_⟩
  refine ((intRange_nodup _).filter _).pairwise_of_forall_ne ?_
  intro y₁ _ y₂ _ hne p hp₁ hp₂
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁
  obtain ⟨_, _, h2⟩ := List.mem_map.mp hp₂
  exact hne (Prod.mk.inj h2).2.symm

def isIntTorsion (A' : ℤ) (bound : ℕ) (p : ℤ × ℤ) : Bool :=
  (List.range bound).any fun k => decide (intMul A' (k + 1) p = some none)

def natGcd (a b : ℕ) : ℕ :=
  if b = 0 then a else Nat.findGreatest (fun k => a % k = 0 ∧ b % k = 0) b

lemma natGcd_eq_gcd (a b : ℕ) : natGcd a b = Nat.gcd a b := by
  unfold natGcd
  split_ifs with hb
  · subst hb; simp
  · have hbpos : 0 < b := Nat.pos_of_ne_zero hb
    have hle1 : Nat.gcd a b ≤ Nat.findGreatest (fun k => a % k = 0 ∧ b % k = 0) b :=
      Nat.le_findGreatest (Nat.le_of_dvd hbpos (Nat.gcd_dvd_right a b))
        ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b),
          Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)⟩
    have hspec : a % Nat.findGreatest (fun k => a % k = 0 ∧ b % k = 0) b = 0 ∧
        b % Nat.findGreatest (fun k => a % k = 0 ∧ b % k = 0) b = 0 :=
      Nat.findGreatest_spec (P := fun k => a % k = 0 ∧ b % k = 0) (m := 1) hbpos
        ⟨Nat.mod_one a, Nat.mod_one b⟩
    have hdvd : Nat.findGreatest (fun k => a % k = 0 ∧ b % k = 0) b ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hspec.1) (Nat.dvd_of_mod_eq_zero hspec.2)
    exact le_antisymm (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right a hbpos) hdvd) hle1

def mkRatSafe (p : ℤ × ℕ) : ℚ :=
  if h : 0 < p.2 ∧ p.1.natAbs.Coprime p.2 then
    ⟨p.1, p.2, Nat.pos_iff_ne_zero.mp h.1, h.2⟩
  else 0

lemma mkRatSafe_eq_div {p : ℤ × ℕ} (h : 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :
    mkRatSafe p = (p.1 : ℚ) / (p.2 : ℚ) := by
  have hq := (Rat.num_div_den (mkRatSafe p)).symm
  have hnum : (mkRatSafe p).num = p.1 := by unfold mkRatSafe; split_ifs; rfl
  have hden : (mkRatSafe p).den = p.2 := by unfold mkRatSafe; split_ifs; rfl
  rw [hnum, hden] at hq; exact hq

def mkRatDiv (n : ℤ) (d : ℕ) : ℚ :=
  if d = 0 then 0
  else
    let g := natGcd n.natAbs d
    mkRatSafe (exactDivInt n (Int.ofNat g), d / g)

lemma mkRatDiv_eq_div (n : ℤ) {d : ℕ} (hd : 0 < d) :
    mkRatDiv n d = (n : ℚ) / (d : ℚ) := by
  have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp hd
  unfold mkRatDiv; simp only [hd0, ↓reduceIte, natGcd_eq_gcd]
  let g := Nat.gcd n.natAbs d
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hg0 : g ≠ 0 := Nat.pos_iff_ne_zero.mp hgpos
  have hg_dvd_n : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hdiv_n : exactDivInt n (Int.ofNat g) * (g : ℤ) = n :=
    exactDivInt_mul_cancel (Int.ofNat_ne_zero.mpr hg0) (Nat.mod_eq_zero_of_dvd hg_dvd_n)
  have hdiv_d : d / g * g = d := Nat.div_mul_cancel hg_dvd_d
  have hdg_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hgpos
  have hn_abs : (exactDivInt n (Int.ofNat g)).natAbs = n.natAbs / g := by
    have h := congrArg Int.natAbs hdiv_n
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact Nat.eq_of_mul_eq_mul_right hgpos (h.trans (Nat.div_mul_cancel hg_dvd_n).symm)
  have hcop : (exactDivInt n (Int.ofNat g)).natAbs.Coprime (d / g) := by
    rw [hn_abs]; exact Nat.coprime_div_gcd_div_gcd hgpos
  rw [mkRatSafe_eq_div ⟨hdg_pos, hcop⟩]
  have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg0
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hdgq : ((d / g : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hdg_pos)
  have h1 : (exactDivInt n (Int.ofNat g) : ℚ) * (g : ℚ) = (n : ℚ) := by exact_mod_cast hdiv_n
  have h2 : ((d / g : ℕ) : ℚ) * (g : ℚ) = (d : ℚ) := by exact_mod_cast hdiv_d
  rw [div_eq_div_iff hdgq hdq]
  exact mul_right_cancel₀ hgq (by linear_combination (d : ℚ) * h1 - (n : ℚ) * h2)

def shortTorsionCore (A' B' : ℤ) (u : ℕ) : List (ℚ × ℚ) :=
  let D : ℤ := 4 * A' * A' * A' + 27 * B' * B'
  if D = 0 then []
  else
    let box := integralBox A' B'
    (box.filter fun p => isIntTorsion A' (box.length + 1) p).map fun p =>
      (mkRatDiv p.1 (u * u), mkRatDiv p.2 (u * u * u))

def shortTorsionList (A B : ℚ) : List (ℚ × ℚ) :=
  shortTorsionCore
    (A.num * (A.den : ℤ) ^ 3 * (B.den : ℤ) ^ 4)
    (B.num * (A.den : ℤ) ^ 6 * (B.den : ℤ) ^ 5)
    (A.den * B.den)

theorem shortTorsionList_nodup (A B : ℚ) : (shortTorsionList A B).Nodup := by
  unfold shortTorsionList shortTorsionCore
  dsimp only
  split_ifs
  · exact List.nodup_nil
  · let u : ℕ := A.den * B.den
    have hu_pos : 0 < u := Nat.mul_pos A.pos B.pos
    have hu2 : 0 < u * u := Nat.mul_pos hu_pos hu_pos
    have hu3 : 0 < u * u * u := Nat.mul_pos hu2 hu_pos
    have hu2q : ((u * u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hu2)
    have hu3q : ((u * u * u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hu3)
    refine List.Nodup.map ?_ ((integralBox_nodup _ _).filter _)
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [Prod.mk.injEq] at h
    change mkRatDiv x₁ (u * u) = mkRatDiv x₂ (u * u) ∧
      mkRatDiv y₁ (u * u * u) = mkRatDiv y₂ (u * u * u) at h
    rw [mkRatDiv_eq_div _ hu2, mkRatDiv_eq_div _ hu2,
      mkRatDiv_eq_div _ hu3, mkRatDiv_eq_div _ hu3] at h
    exact Prod.ext (Int.cast_injective ((div_left_inj₀ hu2q).mp h.1))
      (Int.cast_injective ((div_left_inj₀ hu3q).mp h.2))

theorem mem_shortTorsionList_iff (A B : ℚ)
    [h : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).IsElliptic] (x y : ℚ) :
    (x, y) ∈ shortTorsionList A B ↔
      ∃ (hns : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).toAffine.Nonsingular x y),
        ∃ k : ℕ, 0 < k ∧ k • (WeierstrassCurve.Affine.Point.some x y hns) = 0 := by
  let u : ℕ := A.den * B.den
  let A' : ℤ := A.num * (A.den : ℤ) ^ 3 * (B.den : ℤ) ^ 4
  let B' : ℤ := B.num * (A.den : ℤ) ^ 6 * (B.den : ℤ) ^ 5
  have hu_pos : 0 < u := Nat.mul_pos A.pos B.pos
  have hu2_pos : 0 < u * u := Nat.mul_pos hu_pos hu_pos
  have hu3_pos : 0 < u * u * u := Nat.mul_pos hu2_pos hu_pos
  have huq : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hu_pos)
  have hAq : (A' : ℚ) = (u : ℚ) ^ 4 * A := by
    dsimp only [A', u]
    have hAd : (A.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A.den_nz
    have hA : (A.num : ℚ) = A * (A.den : ℚ) := (div_eq_iff hAd).mp (Rat.num_div_den A)
    push_cast; rw [hA]; ring
  have hBq : (B' : ℚ) = (u : ℚ) ^ 6 * B := by
    dsimp only [B', u]
    have hBd : (B.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr B.den_nz
    have hB : (B.num : ℚ) = B * (B.den : ℚ) := (div_eq_iff hBd).mp (Rat.num_div_den B)
    push_cast; rw [hB]; ring
  have hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := (shortCurve_isElliptic_iff A B).mp h
  have hD_ne : 4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0 := by
    intro h0; apply hΔ
    have hq : ((4 * A' ^ 3 + 27 * B' ^ 2 : ℤ) : ℚ) = 0 := by exact_mod_cast h0
    push_cast at hq; rw [hAq, hBq] at hq
    exact (mul_eq_zero.mp (show (u : ℚ) ^ 12 * (4 * A ^ 3 + 27 * B ^ 2) = 0 by
      linear_combination hq)).resolve_left (pow_ne_zero 12 huq)
  have hD_ne' : 4 * A' * A' * A' + 27 * B' * B' ≠ 0 := by convert hD_ne using 1; ring
  have hE'_ell : (shortCurve (A' : ℚ) (B' : ℚ)).IsElliptic := by
    rw [shortCurve_isElliptic_iff]; exact_mod_cast hD_ne
  unfold shortTorsionList shortTorsionCore
  dsimp only
  change (x, y) ∈ (if 4 * A' * A' * A' + 27 * B' * B' = 0 then [] else _) ↔ _
  simp only [hD_ne', ↓reduceIte, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x', y'⟩, ⟨hbox, htors⟩, hx', hy'⟩
    rw [mkRatDiv_eq_div _ hu2_pos] at hx'
    rw [mkRatDiv_eq_div _ hu3_pos] at hy'
    have hmem := (mem_integralBox_iff hD_ne (x', y')).mp hbox
    have hx_scale : (u : ℚ) ^ 2 * x = (x' : ℚ) := by rw [← hx']; push_cast; field_simp [huq]
    have hy_scale : (u : ℚ) ^ 3 * y = (y' : ℚ) := by rw [← hy']; push_cast; field_simp [huq]
    have heq' : (intCurve A' B').Equation (x' : ℚ) (y' : ℚ) := by
      rw [shortCurve_equation_iff]; exact_mod_cast hmem.1
    have hns' : (intCurve A' B').Nonsingular (x' : ℚ) (y' : ℚ) :=
      (equation_iff_nonsingular (W := shortCurve (A' : ℚ) (B' : ℚ))).mp heq'
    have hns_sc : (shortCurve ((u : ℚ) ^ 4 * A) ((u : ℚ) ^ 6 * B)).toAffine.Nonsingular
        ((u : ℚ) ^ 2 * x) ((u : ℚ) ^ 3 * y) := by
      rw [← hAq, ← hBq, hx_scale, hy_scale]; exact hns'
    have hns : (shortCurve A B).toAffine.Nonsingular x y := (scale_nonsingular_iff huq x y).mp hns_sc
    refine ⟨hns, ?_⟩
    unfold isIntTorsion at htors; rw [List.any_eq_true] at htors
    obtain ⟨k, _, hk⟩ := htors; rw [decide_eq_true_eq] at hk
    have hrep := intMul_sound (B' := B') hns' hk
    refine ⟨k + 1, Nat.succ_pos k, ?_⟩
    rw [← scalePoint_nsmul_eq_zero_iff huq]
    have hsp : scalePoint huq (Point.some x y hns) =
        Point.some ((u : ℚ) ^ 2 * x) ((u : ℚ) ^ 3 * y) hns_sc := rfl
    rw [hsp]
    have hcast_eq : ∀ {A₁ B₁ A₂ B₂ : ℚ} (_ : A₁ = A₂) (_ : B₁ = B₂)
        {x₁ y₁ x₂ y₂ : ℚ} (_ : x₁ = x₂) (_ : y₁ = y₂)
        (h₁ : (shortCurve A₁ B₁).toAffine.Nonsingular x₁ y₁)
        (h₂ : (shortCurve A₂ B₂).toAffine.Nonsingular x₂ y₂),
        (k + 1) • Point.some x₂ y₂ h₂ = 0 → (k + 1) • Point.some x₁ y₁ h₁ = 0 := by
      rintro _ _ _ _ rfl rfl _ _ _ _ rfl rfl _ _ h0; exact h0
    exact hcast_eq hAq.symm hBq.symm hx_scale hy_scale hns_sc hns' hrep
  · rintro ⟨hns, k, hk, hkP⟩
    have hsc_ns : (shortCurve ((u : ℚ) ^ 4 * A) ((u : ℚ) ^ 6 * B)).toAffine.Nonsingular
        ((u : ℚ) ^ 2 * x) ((u : ℚ) ^ 3 * y) := (scale_nonsingular_iff huq x y).mpr hns
    have hsc_k : k • Point.some ((u : ℚ) ^ 2 * x) ((u : ℚ) ^ 3 * y) hsc_ns = 0 :=
      (scalePoint_nsmul_eq_zero_iff huq (Point.some x y hns) k).mpr hkP
    have htr : ∀ {A₁ B₁ A₂ B₂ : ℚ} (_ : A₁ = A₂) (_ : B₁ = B₂)
        {x₁ y₁ : ℚ} (h₁ : (shortCurve A₁ B₁).toAffine.Nonsingular x₁ y₁),
        k • Point.some x₁ y₁ h₁ = 0 →
        ∃ h₂ : (shortCurve A₂ B₂).toAffine.Nonsingular x₁ y₁, k • Point.some x₁ y₁ h₂ = 0 := by
      rintro _ _ _ _ rfl rfl _ _ h₁ h0; exact ⟨h₁, h0⟩
    obtain ⟨hns', hkP'⟩ := htr hAq.symm hBq.symm hsc_ns hsc_k
    let xq : ℚ := (u : ℚ) ^ 2 * x
    let yq : ℚ := (u : ℚ) ^ 3 * y
    obtain ⟨hxd, hyd⟩ := integral_torsion_den_eq_one A' B' hns' ⟨k, hk, hkP'⟩
    have hdisc := integral_torsion_dvd_disc A' B' hns' ⟨k, hk, hkP'⟩
    let x' : ℤ := xq.num
    let y' : ℤ := yq.num
    have hx'_eq : (x' : ℚ) = xq := int_of_den_eq_one hxd
    have hy'_eq : (y' : ℚ) = yq := int_of_den_eq_one hyd
    have heq_z : y' ^ 2 = x' ^ 3 + A' * x' + B' := by
      apply Int.cast_injective (α := ℚ); push_cast; rw [hx'_eq, hy'_eq]
      exact (shortCurve_equation_iff (A' : ℚ) (B' : ℚ) xq yq).mp hns'.1
    have hbox : (x', y') ∈ integralBox A' B' :=
      (mem_integralBox_iff hD_ne (x', y')).mpr ⟨heq_z, hdisc⟩
    have hns_int : (intCurve A' B').Nonsingular (x' : ℚ) (y' : ℚ) := by
      rw [hx'_eq, hy'_eq]; exact hns'
    have hkP_int : k • Point.some (x' : ℚ) (y' : ℚ) hns_int = 0 := by
      have hpeq : Point.some (x' : ℚ) (y' : ℚ) hns_int = Point.some xq yq hns' := by
        simp only [Point.some.injEq]; exact ⟨hx'_eq, hy'_eq⟩
      rw [hpeq]; exact hkP'
    let P' := Point.some (x' : ℚ) (y' : ℚ) hns_int
    let d : ℕ := addOrderOf P'
    have hd_pos : 0 < d := addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, hkP_int⟩)
    have hd_zero : d • P' = 0 := addOrderOf_nsmul_eq_zero P'
    have hd_le : d ≤ (integralBox A' B').length + 1 := by
      let f : Fin (d - 1) → ℤ × ℤ := fun i =>
        match (i.1 + 1) • P' with
        | .zero => (0, 0)
        | .some xi yi _ => (xi.num, yi.num)
      have hf_mem : ∀ i : Fin (d - 1), f i ∈ (integralBox A' B').toFinset := by
        intro i; rw [List.mem_toFinset]
        have hne0 : (i.1 + 1) • P' ≠ 0 := fun h0 => by
          have := addOrderOf_le_of_nsmul_eq_zero (Nat.succ_pos i.1) h0; omega
        dsimp only [f]
        cases hpt : (i.1 + 1) • P' with
        | zero => exact absurd hpt hne0
        | some xi yi hi =>
          have htors_i : ∃ m : ℕ, 0 < m ∧ m • Point.some xi yi hi = 0 :=
            ⟨d, hd_pos, by rw [← hpt, ← mul_nsmul, mul_comm, mul_nsmul, hd_zero, nsmul_zero]⟩
          obtain ⟨hxi_d, hyi_d⟩ := integral_torsion_den_eq_one A' B' hi htors_i
          have hdi := integral_torsion_dvd_disc A' B' hi htors_i
          have heqi : yi.num ^ 2 = xi.num ^ 3 + A' * xi.num + B' := by
            apply Int.cast_injective (α := ℚ); push_cast
            rw [int_of_den_eq_one hxi_d, int_of_den_eq_one hyi_d]
            exact (shortCurve_equation_iff (A' : ℚ) (B' : ℚ) xi yi).mp hi.1
          exact (mem_integralBox_iff hD_ne (xi.num, yi.num)).mpr ⟨heqi, hdi⟩
      have hf_inj : Function.Injective f := by
        intro i j hij
        have hne_i : (i.1 + 1) • P' ≠ 0 := fun h0 => by
          have := addOrderOf_le_of_nsmul_eq_zero (Nat.succ_pos i.1) h0; omega
        have hne_j : (j.1 + 1) • P' ≠ 0 := fun h0 => by
          have := addOrderOf_le_of_nsmul_eq_zero (Nat.succ_pos j.1) h0; omega
        have heq_pt : (i.1 + 1) • P' = (j.1 + 1) • P' := by
          dsimp only [f] at hij
          cases hpi : (i.1 + 1) • P' with
          | zero => exact absurd hpi hne_i
          | some xi yi hi =>
            cases hpj : (j.1 + 1) • P' with
            | zero => exact absurd hpj hne_j
            | some xj yj hj =>
              rw [hpi, hpj] at hij
              have ht_i : ∃ m, 0 < m ∧ m • Point.some xi yi hi = 0 :=
                ⟨d, hd_pos, by rw [← hpi, ← mul_nsmul, mul_comm, mul_nsmul, hd_zero, nsmul_zero]⟩
              have ht_j : ∃ m, 0 < m ∧ m • Point.some xj yj hj = 0 :=
                ⟨d, hd_pos, by rw [← hpj, ← mul_nsmul, mul_comm, mul_nsmul, hd_zero, nsmul_zero]⟩
              obtain ⟨hxi_d, hyi_d⟩ := integral_torsion_den_eq_one A' B' hi ht_i
              obtain ⟨hxj_d, hyj_d⟩ := integral_torsion_den_eq_one A' B' hj ht_j
              simp only [Prod.mk.injEq] at hij
              simp only [Point.some.injEq]
              exact ⟨by rw [← int_of_den_eq_one hxi_d, ← int_of_den_eq_one hxj_d, hij.1],
                by rw [← int_of_den_eq_one hyi_d, ← int_of_den_eq_one hyj_d, hij.2]⟩
        rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
        · exfalso
          have hsub : (j.1 - i.1) • P' = 0 := by
            have h1 : (j.1 - i.1) • P' + (i.1 + 1) • P' = (j.1 + 1) • P' := by
              rw [← add_nsmul]; congr 1; omega
            rw [← heq_pt] at h1
            exact add_right_cancel (h1.trans (zero_add _).symm)
          have := addOrderOf_le_of_nsmul_eq_zero (by omega) hsub; omega
        · exact Fin.ext heq
        · exfalso
          have hsub : (i.1 - j.1) • P' = 0 := by
            have h1 : (i.1 - j.1) • P' + (j.1 + 1) • P' = (i.1 + 1) • P' := by
              rw [← add_nsmul]; congr 1; omega
            rw [heq_pt] at h1
            exact add_right_cancel (h1.trans (zero_add _).symm)
          have := addOrderOf_le_of_nsmul_eq_zero (by omega) hsub; omega
      have hcard : (Finset.univ : Finset (Fin (d - 1))).card ≤ (integralBox A' B').toFinset.card :=
        Finset.card_le_card_of_injOn f (fun i _ => hf_mem i) (fun i _ j _ h => hf_inj h)
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      have hlen : (integralBox A' B').toFinset.card ≤ (integralBox A' B').length :=
        List.toFinset_card_le _
      omega
    obtain ⟨r, hr_eq, hr_rep⟩ := intMul_complete_of_torsion hns_int ⟨k, hk, hkP_int⟩ d
    have hr_none : r = none := by
      cases r with
      | none => rfl
      | some q =>
        rcases hr_rep with ⟨_, hq⟩; rw [hd_zero] at hq
        exact absurd hq.symm (Point.some_ne_zero _)
    rw [hr_none] at hr_eq
    have htors_true : isIntTorsion A' ((integralBox A' B').length + 1) (x', y') = true := by
      unfold isIntTorsion; rw [List.any_eq_true]
      refine ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
      rw [decide_eq_true_eq, Nat.sub_add_cancel hd_pos]; exact hr_eq
    refine ⟨(x', y'), ⟨hbox, htors_true⟩, ?_, ?_⟩
    · rw [mkRatDiv_eq_div _ hu2_pos, hx'_eq]; dsimp only [xq]; push_cast; field_simp [huq]
    · rw [mkRatDiv_eq_div _ hu3_pos, hy'_eq]; dsimp only [yq]; push_cast; field_simp [huq]

end IntGroupLawAndBox

section Computability

open Primrec (succ fst snd nat_add nat_sub nat_mul nat_div nat_mod nat_le nat_lt list_range list_map list_flatMap list_length list_any option_some option_casesOn const ite unpair)

lemma int_natAbs_eq_encode (z : ℤ) : z.natAbs = (Encodable.encode z + 1) / 2 := by
  cases z with
  | ofNat n => rw [int_encode_ofNat]; simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; omega
  | negSucc n => rw [int_encode_negSucc]; simp only [Int.natAbs_negSucc]; omega

lemma pIntNatAbs : Primrec Int.natAbs :=
  (nat_div.comp (nat_add.comp Primrec.encode (const 1))
    (const 2)).of_eq fun z => (int_natAbs_eq_encode z).symm

lemma pIntOfNat : Primrec (Int.ofNat : ℕ → ℤ) :=
  Primrec.encode_iff.mp <|
    (nat_mul.comp (const 2) Primrec.id).of_eq fun n => (int_encode_ofNat n).symm

lemma pIntOfNatD : Primrec (Denumerable.ofNat ℤ) :=
  Primrec.encode_iff.mp <| Primrec.id.of_eq fun n => (Denumerable.encode_ofNat (α := ℤ) n).symm

lemma pIntNeg : Primrec (Neg.neg : ℤ → ℤ) := by
  refine Primrec.encode_iff.mp ?_
  have h1 : Primrec (fun z : ℤ =>
      if Encodable.encode z = 0 then 0
      else if Encodable.encode z % 2 = 0 then Encodable.encode z - 1
      else Encodable.encode z + 1) :=
    ite (Primrec.eq.comp Primrec.encode (const 0)) (const 0)
      (ite
        (Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 0))
        (nat_sub.comp Primrec.encode (const 1))
        (nat_add.comp Primrec.encode (const 1)))
  refine h1.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      have h0 : Encodable.encode (0 : ℤ) = 0 := by simpa using int_encode_ofNat 0
      simp [h0]
    | succ k =>
      have hneg : -(Int.ofNat (k + 1)) = Int.negSucc k := rfl
      rw [hneg, int_encode_ofNat, int_encode_negSucc]
      have hne : 2 * (k + 1) ≠ 0 := by omega
      have hmod : 2 * (k + 1) % 2 = 0 := by omega
      simp only [hne, hmod, ↓reduceIte]; omega
  | negSucc k =>
    have hneg : -(Int.negSucc k) = Int.ofNat (k + 1) := rfl
    rw [hneg, int_encode_negSucc, int_encode_ofNat]
    have hne : 2 * k + 1 ≠ 0 := by omega
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    simp only [hne, hmod, ↓reduceIte]; omega

lemma pIntIsNeg : PrimrecPred (fun z : ℤ => Encodable.encode z % 2 = 1) :=
  Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 1)

lemma pIntAdd : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec (fun p : ℤ × ℤ =>
      if Encodable.encode p.1 % 2 = 1 then
        if Encodable.encode p.2 % 2 = 1 then -(Int.ofNat (p.1.natAbs + p.2.natAbs))
        else if p.1.natAbs ≤ p.2.natAbs then Int.ofNat (p.2.natAbs - p.1.natAbs)
        else -(Int.ofNat (p.1.natAbs - p.2.natAbs))
      else
        if Encodable.encode p.2 % 2 = 1 then
          if p.2.natAbs ≤ p.1.natAbs then Int.ofNat (p.1.natAbs - p.2.natAbs)
          else -(Int.ofNat (p.2.natAbs - p.1.natAbs))
        else Int.ofNat (p.1.natAbs + p.2.natAbs)) := by
    have hA := pIntNatAbs.comp (fst : Primrec (Prod.fst : ℤ × ℤ → ℤ))
    have hB := pIntNatAbs.comp (snd : Primrec (Prod.snd : ℤ × ℤ → ℤ))
    refine ite (pIntIsNeg.comp fst) ?_ ?_
    · refine ite (pIntIsNeg.comp snd)
        (pIntNeg.comp (pIntOfNat.comp (nat_add.comp hA hB))) ?_
      exact ite (nat_le.comp hA hB)
        (pIntOfNat.comp (nat_sub.comp hB hA))
        (pIntNeg.comp (pIntOfNat.comp (nat_sub.comp hA hB)))
    · refine ite (pIntIsNeg.comp snd) ?_
        (pIntOfNat.comp (nat_add.comp hA hB))
      exact ite (nat_le.comp hB hA)
        (pIntOfNat.comp (nat_sub.comp hA hB))
        (pIntNeg.comp (pIntOfNat.comp (nat_sub.comp hB hA)))
  refine h.of_eq fun p => ?_
  rcases p with ⟨x, y⟩
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, Int.natAbs_natCast]; simp
    | negSucc b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, int_encode_negSucc,
        Int.natAbs_natCast, Int.natAbs_negSucc]
      have h1 : 2 * a % 2 ≠ 1 := by omega
      have h2 : (2 * b + 1) % 2 = 1 := by omega
      simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
  | negSucc a =>
    cases y with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, int_encode_negSucc,
        Int.natAbs_natCast, Int.natAbs_negSucc]
      have h1 : (2 * a + 1) % 2 = 1 := by omega
      have h2 : 2 * b % 2 ≠ 1 := by omega
      simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
    | negSucc b =>
      simp only [int_encode_negSucc, Int.ofNat_eq_natCast, Int.natAbs_negSucc]
      have h1 : (2 * a + 1) % 2 = 1 := by omega
      have h2 : (2 * b + 1) % 2 = 1 := by omega
      simp only [h1, h2, ↓reduceIte]; omega

lemma pIntSub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (pIntAdd.comp fst (pIntNeg.comp snd)).of_eq fun p =>
    (sub_eq_add_neg p.1 p.2).symm

lemma pIntMul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have hprod : Primrec (fun p : ℤ × ℤ => Int.ofNat (p.1.natAbs * p.2.natAbs)) :=
    pIntOfNat.comp (nat_mul.comp
      (pIntNatAbs.comp fst) (pIntNatAbs.comp snd))
  have h : Primrec (fun p : ℤ × ℤ =>
      if Encodable.encode p.1 % 2 = Encodable.encode p.2 % 2 then
        Int.ofNat (p.1.natAbs * p.2.natAbs)
      else -(Int.ofNat (p.1.natAbs * p.2.natAbs))) :=
    ite
      (Primrec.eq.comp
        (nat_mod.comp (Primrec.encode.comp fst) (const 2))
        (nat_mod.comp (Primrec.encode.comp snd) (const 2)))
      hprod (pIntNeg.comp hprod)
  refine h.of_eq fun p => ?_
  rcases p with ⟨x, y⟩
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, Int.natAbs_natCast]
      have hmod : 2 * a % 2 = 2 * b % 2 := by omega
      simp [hmod]
    | negSucc b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, int_encode_negSucc,
        Int.natAbs_natCast, Int.natAbs_negSucc]
      have hmod : 2 * a % 2 ≠ (2 * b + 1) % 2 := by omega
      simp only [hmod, ↓reduceIte, Int.negSucc_eq]; push_cast; ring
  | negSucc a =>
    cases y with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, int_encode_negSucc,
        Int.natAbs_natCast, Int.natAbs_negSucc]
      have hmod : (2 * a + 1) % 2 ≠ 2 * b % 2 := by omega
      simp only [hmod, ↓reduceIte, Int.negSucc_eq]; push_cast; ring
    | negSucc b =>
      simp only [int_encode_negSucc, Int.ofNat_eq_natCast, Int.natAbs_negSucc]
      have hmod : (2 * a + 1) % 2 = (2 * b + 1) % 2 := by omega
      simp only [hmod, ↓reduceIte, Int.negSucc_eq]; push_cast; ring

lemma pExactDivInt : Primrec₂ exactDivInt := by
  have hq : Primrec (fun p : ℤ × ℤ => Int.ofNat (p.1.natAbs / p.2.natAbs)) :=
    pIntOfNat.comp (nat_div.comp
      (pIntNatAbs.comp fst) (pIntNatAbs.comp snd))
  exact ite
    (Primrec.eq.comp
      (nat_mod.comp (Primrec.encode.comp fst) (const 2))
      (nat_mod.comp (Primrec.encode.comp snd) (const 2)))
    hq (pIntNeg.comp hq)

lemma pNatGcd : Primrec₂ natGcd := by
  have hP : PrimrecRel (fun (p : ℕ × ℕ) (k : ℕ) => p.1 % k = 0 ∧ p.2 % k = 0) :=
    PrimrecPred.and
      (Primrec.eq.comp (nat_mod.comp (fst.comp fst) snd)
        (const 0))
      (Primrec.eq.comp (nat_mod.comp (snd.comp fst) snd)
        (const 0))
  exact ite (Primrec.eq.comp snd (const 0))
    fst (Primrec.nat_findGreatest snd hP)

lemma pos_coprime_iff_forall (a b : ℕ) :
    (0 < b ∧ a.Coprime b) ↔
      0 < b ∧ ∀ d ∈ List.range (b + 1), ¬ (2 ≤ d ∧ a % d = 0 ∧ b % d = 0) := by
  constructor
  · rintro ⟨hb, hcop⟩
    refine ⟨hb, fun d _ ⟨hd2, hda, hdb⟩ => ?_⟩
    have hd_dvd : d ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hda) (Nat.dvd_of_mod_eq_zero hdb)
    rw [hcop.gcd_eq_one] at hd_dvd
    have := Nat.le_of_dvd Nat.one_pos hd_dvd; omega
  · rintro ⟨hb, hall⟩
    refine ⟨hb, ?_⟩
    rw [Nat.Coprime]; by_contra hg1
    let g := Nat.gcd a b
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hb
    have hg_le : g ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
    exact hall g (List.mem_range.mpr (by omega))
      ⟨by omega, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b),
        Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)⟩

lemma pPosCoprime : PrimrecRel (fun a b : ℕ => 0 < b ∧ a.Coprime b) := by
  have hR : PrimrecRel (fun (d : ℕ) (p : ℕ × ℕ) => ¬ (2 ≤ d ∧ p.1 % d = 0 ∧ p.2 % d = 0)) :=
    PrimrecPred.not (PrimrecPred.and (nat_le.comp (const 2) fst)
      (PrimrecPred.and
        (Primrec.eq.comp (nat_mod.comp (fst.comp snd) fst)
          (const 0))
        (Primrec.eq.comp (nat_mod.comp (snd.comp snd) fst)
          (const 0))))
  have hall : PrimrecPred (fun p : ℕ × ℕ =>
      ∀ d ∈ List.range (p.2 + 1), ¬ (2 ≤ d ∧ p.1 % d = 0 ∧ p.2 % d = 0)) :=
    (PrimrecRel.forall_mem_list hR).comp
      (list_range.comp (nat_add.comp snd (const 1))) Primrec.id
  exact (PrimrecPred.and (nat_lt.comp (const 0) snd) hall).of_eq fun p =>
    (pos_coprime_iff_forall p.1 p.2).symm

def validRatCode (n : ℕ) : Prop :=
  0 < (Nat.unpair n).2 ∧ (((Nat.unpair n).1 + 1) / 2).Coprime (Nat.unpair n).2

instance (n : ℕ) : Decidable (validRatCode n) := by unfold validRatCode; infer_instance

lemma pValidRat : PrimrecPred validRatCode :=
  pPosCoprime.comp
    (nat_div.comp
      (nat_add.comp (fst.comp unpair) (const 1)) (const 2))
    (snd.comp unpair)

def rawRatCode (q : ℚ) : ℕ :=
  Nat.pair (Encodable.encode q.num) q.den

abbrev ratEnc (q : ℚ) : ℕ :=
  @Encodable.encode ℚ (inferInstance : Primcodable ℚ).toEncodable q

lemma rawRatCode_eq_enc (q : ℚ) : @Encodable.encode ℚ Rat.instEncodable q = rawRatCode q := by
  cases q; rfl

lemma validRatCode_iff_mem_range (n : ℕ) :
    validRatCode n ↔ n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) := by
  constructor
  · rintro ⟨hd, hcop⟩
    let num : ℤ := Denumerable.ofNat ℤ (Nat.unpair n).1
    let den : ℕ := (Nat.unpair n).2
    have hnum_enc : Encodable.encode num = (Nat.unpair n).1 := Denumerable.encode_ofNat (α := ℤ) _
    have hcop' : num.natAbs.Coprime den := by rw [int_natAbs_eq_encode, hnum_enc]; exact hcop
    refine ⟨⟨num, den, Nat.pos_iff_ne_zero.mp hd, hcop'⟩, ?_⟩
    change Nat.pair (Encodable.encode num) den = n; rw [hnum_enc]; exact Nat.pair_unpair n
  · rintro ⟨q, rfl⟩
    rw [rawRatCode_eq_enc, rawRatCode, validRatCode, Nat.unpair_pair, ← int_natAbs_eq_encode]
    exact ⟨q.pos, q.reduced⟩

def denseRatIndex (k : ℕ) : ℕ :=
  ((List.range k).filter fun m => decide (validRatCode m)).length

lemma pDenseRat : Primrec denseRatIndex :=
  list_length.comp ((Primrec.listFilter pValidRat).comp list_range)

lemma encode_rat_eq_denseRatIndex (q : ℚ) : ratEnc q = denseRatIndex (rawRatCode q) := by
  let _ := @Encodable.decidableRangeEncode ℚ Rat.instEncodable
  have hrfl : ratEnc q =
      (List.range (@Encodable.encode ℚ Rat.instEncodable q)).countP
        (fun n => @decide (n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable))
          (@Encodable.decidableRangeEncode ℚ Rat.instEncodable n)) := rfl
  rw [hrfl, List.countP_eq_length_filter, rawRatCode_eq_enc]
  unfold denseRatIndex
  congr 1; apply List.filter_congr; intro n _
  rw [decide_eq_decide]; exact (validRatCode_iff_mem_range n).symm

lemma denseRatIndex_lt_of_valid {k₁ k₂ : ℕ} (hk : k₁ < k₂) (hv : validRatCode k₁) :
    denseRatIndex k₁ < denseRatIndex k₂ := by
  have hcard : ∀ k, denseRatIndex k = (Finset.filter validRatCode (Finset.range k)).card := by
    intro k; unfold denseRatIndex
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]; congr 1; ext x; simp
  rw [hcard, hcard]; apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; exact ⟨lt_trans hx.1 hk, hx.2⟩
  · have hmem : k₁ ∈ Finset.filter validRatCode (Finset.range k₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hv⟩
    rw [← heq] at hmem; simp at hmem

lemma cRawRat : Computable rawRatCode := by
  have hrel : PrimrecRel (fun (q : ℚ) (k : ℕ) => validRatCode k ∧ denseRatIndex k = ratEnc q) :=
    PrimrecPred.and (pValidRat.comp snd)
      (Primrec.eq.comp (pDenseRat.comp snd)
        ((Primrec.encode : Primrec ratEnc).comp fst))
  have hpred : Primrec₂ (fun (q : ℚ) (k : ℕ) =>
      decide (validRatCode k ∧ denseRatIndex k = ratEnc q)) :=
    primrecRel_iff_primrec_decide.mp hrel
  have hr : Partrec (fun q : ℚ =>
      Nat.rfind (fun k => Part.some (decide (validRatCode k ∧ denseRatIndex k = ratEnc q)) : ℕ →. Bool)) :=
    Partrec.rfind hpred.to_comp.partrec₂
  refine hr.of_eq fun q => ?_
  let g : ℕ →. Bool := fun k => Part.some (decide (validRatCode k ∧ denseRatIndex k = ratEnc q))
  have hvq : validRatCode (rawRatCode q) :=
    (validRatCode_iff_mem_range _).mpr ⟨q, rawRatCode_eq_enc q⟩
  have henc : denseRatIndex (rawRatCode q) = ratEnc q := (encode_rat_eq_denseRatIndex q).symm
  have hmem : rawRatCode q ∈ Nat.rfind g := by
    rw [Nat.mem_rfind]
    refine ⟨by simp [g, hvq, henc], fun {m} hm => ?_⟩
    simp only [g, Part.mem_some_iff, eq_comm (a := false), decide_eq_false_iff_not, not_and]
    intro hvm heqm; have hlt := denseRatIndex_lt_of_valid hm hvm; omega
  exact Part.eq_some_iff.mpr hmem

lemma cRatNum : Computable Rat.num := by
  have h : Computable (fun q : ℚ => Denumerable.ofNat ℤ (rawRatCode q).unpair.1) :=
    pIntOfNatD.to_comp.comp
      (fst.to_comp.comp (unpair.to_comp.comp cRawRat))
  refine h.of_eq fun q => ?_
  simp only [rawRatCode, Nat.unpair_pair]
  exact Denumerable.ofNat_encode q.num

lemma cRatDen : Computable Rat.den := by
  have h : Computable (fun q : ℚ => (rawRatCode q).unpair.2) :=
    snd.to_comp.comp (unpair.to_comp.comp cRawRat)
  exact h.of_eq fun q => by simp [rawRatCode]

lemma pMkRatSafe : Primrec mkRatSafe := by
  refine Primrec.encode_iff.mp ?_
  have hcond : PrimrecPred (fun p : ℤ × ℕ => 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :=
    pPosCoprime.comp (pIntNatAbs.comp fst) snd
  have hraw : Primrec (fun p : ℤ × ℕ =>
      if 0 < p.2 ∧ p.1.natAbs.Coprime p.2 then Nat.pair (Encodable.encode p.1) p.2
      else rawRatCode 0) :=
    ite hcond
      (Primrec₂.natPair.comp (Primrec.encode.comp fst) snd)
      (const (rawRatCode 0))
  refine (pDenseRat.comp hraw).of_eq fun p => ?_
  change denseRatIndex _ = ratEnc (mkRatSafe p)
  rw [encode_rat_eq_denseRatIndex]; congr 1; unfold mkRatSafe; split_ifs <;> rfl

lemma pMkRatDiv : Primrec₂ mkRatDiv := by
  have hg : Primrec (fun p : ℤ × ℕ => natGcd p.1.natAbs p.2) :=
    pNatGcd.comp (pIntNatAbs.comp fst) snd
  have hn' : Primrec (fun p : ℤ × ℕ => exactDivInt p.1 (Int.ofNat (natGcd p.1.natAbs p.2))) :=
    pExactDivInt.comp fst (pIntOfNat.comp hg)
  have hd' : Primrec (fun p : ℤ × ℕ => p.2 / natGcd p.1.natAbs p.2) :=
    nat_div.comp snd hg
  exact ite (Primrec.eq.comp snd (const 0))
    (const (0 : ℚ)) (pMkRatSafe.comp (hn'.pair hd'))

lemma pIntRange : Primrec intRange :=
  list_map
    (list_range.comp
      (nat_add.comp (nat_mul.comp (const 2) Primrec.id) (const 1)))
    (pIntOfNatD.comp snd).to₂

lemma pCandY : Primrec₂ candY := by
  have hD : Primrec (fun p : ℤ × ℤ => 4 * p.1 * p.1 * p.1 + 27 * p.2 * p.2) :=
    pIntAdd.comp
      (pIntMul.comp
        (pIntMul.comp
          (pIntMul.comp (const (4 : ℤ)) fst) fst) fst)
      (pIntMul.comp
        (pIntMul.comp (const (27 : ℤ)) snd) snd)
  have hR : PrimrecRel (fun (y : ℤ) (ab : ℤ × ℤ) =>
      y = 0 ∨ (y ≠ 0 ∧ (4 * ab.1 * ab.1 * ab.1 + 27 * ab.2 * ab.2).natAbs % (y.natAbs * y.natAbs) = 0)) :=
    PrimrecPred.or (Primrec.eq.comp fst (const (0 : ℤ)))
      (PrimrecPred.and (PrimrecPred.not (Primrec.eq.comp fst (const (0 : ℤ))))
        (Primrec.eq.comp
          (nat_mod.comp
            (pIntNatAbs.comp (hD.comp snd))
            (nat_mul.comp (pIntNatAbs.comp fst)
              (pIntNatAbs.comp fst)))
          (const 0)))
  exact ((PrimrecRel.listFilter hR).comp
    (pIntRange.comp (pIntNatAbs.comp hD)) Primrec.id).to₂

lemma pCandX : Primrec (fun p : (ℤ × ℤ) × ℤ => candX p.1.1 p.1.2 p.2) := by
  have hA : Primrec (fun p : (ℤ × ℤ) × ℤ => p.1.1) := fst.comp fst
  have hB : Primrec (fun p : (ℤ × ℤ) × ℤ => p.1.2) := snd.comp fst
  have hY : Primrec (fun p : (ℤ × ℤ) × ℤ => p.2) := snd
  have hbnd : Primrec (fun p : (ℤ × ℤ) × ℤ => p.1.1.natAbs + (p.1.2 - p.2 * p.2).natAbs) :=
    nat_add.comp (pIntNatAbs.comp hA)
      (pIntNatAbs.comp (pIntSub.comp hB (pIntMul.comp hY hY)))
  have hR : PrimrecRel (fun (x : ℤ) (p : (ℤ × ℤ) × ℤ) =>
      p.2 * p.2 = x * x * x + p.1.1 * x + p.1.2) := by
    have hX : Primrec (fun q : ℤ × ((ℤ × ℤ) × ℤ) => q.1) := fst
    have hA' := hA.comp (snd : Primrec (Prod.snd : ℤ × ((ℤ × ℤ) × ℤ) → _))
    have hB' := hB.comp (snd : Primrec (Prod.snd : ℤ × ((ℤ × ℤ) × ℤ) → _))
    have hY' := hY.comp (snd : Primrec (Prod.snd : ℤ × ((ℤ × ℤ) × ℤ) → _))
    exact Primrec.eq.comp (pIntMul.comp hY' hY')
      (pIntAdd.comp
        (pIntAdd.comp
          (pIntMul.comp (pIntMul.comp hX hX) hX)
          (pIntMul.comp hA' hX)) hB')
  exact (PrimrecRel.listFilter hR).comp (pIntRange.comp hbnd) Primrec.id

lemma pBox : Primrec₂ integralBox := by
  have hinner : Primrec₂ (fun (ab : ℤ × ℤ) (y : ℤ) => (candX ab.1 ab.2 y).map fun x => (x, y)) :=
    (list_map pCandX
      (Primrec.pair snd (snd.comp fst)).to₂).to₂
  exact (list_flatMap pCandY hinner).to₂

private abbrev OptP := Option (ℤ × ℤ)
private abbrev IntP := Option OptP
private abbrev AddU := (ℤ × (ℤ × ℤ)) × (ℤ × ℤ)
private abbrev MulT := (ℤ × ℕ) × (ℤ × ℤ)
private abbrev CoreD := (ℤ × ℤ) × ℕ

lemma pPtAddSome :
    Primrec (fun v : ℤ × (OptP × OptP) => intAdd v.1 (some v.2.1) (some v.2.2)) := by
  have hpt : Primrec (fun u : AddU => intAdd u.1.1 (some (some u.1.2)) (some (some u.2))) := by
    have hA : Primrec (fun u : AddU => u.1.1) := fst.comp fst
    have hx₁ : Primrec (fun u : AddU => u.1.2.1) := fst.comp (snd.comp fst)
    have hy₁ : Primrec (fun u : AddU => u.1.2.2) := snd.comp (snd.comp fst)
    have hx₂ : Primrec (fun u : AddU => u.2.1) := fst.comp snd
    have hy₂ : Primrec (fun u : AddU => u.2.2) := snd.comp snd
    have hxeq := Primrec.eq.comp hx₁ hx₂
    have hneg := PrimrecPred.and hxeq (Primrec.eq.comp hy₁ (pIntNeg.comp hy₂))
    have hnum := ite hxeq
      (pIntAdd.comp
        (pIntMul.comp (pIntMul.comp (const (3 : ℤ)) hx₁) hx₁) hA)
      (pIntSub.comp hy₁ hy₂)
    have hden := ite hxeq
      (pIntMul.comp (const (2 : ℤ)) hy₁) (pIntSub.comp hx₁ hx₂)
    have hdiv := PrimrecPred.and
      (PrimrecPred.not (Primrec.eq.comp hden (const (0 : ℤ))))
      (Primrec.eq.comp
        (nat_mod.comp (pIntNatAbs.comp hnum) (pIntNatAbs.comp hden))
        (const 0))
    have hlam := pExactDivInt.comp hnum hden
    have hx₃ := pIntSub.comp
      (pIntSub.comp (pIntMul.comp hlam hlam) hx₁) hx₂
    have hy₃ := pIntNeg.comp
      (pIntAdd.comp (pIntMul.comp hlam (pIntSub.comp hx₃ hx₁)) hy₁)
    exact (ite hneg (const (some none))
      (ite hdiv
        (option_some.comp (option_some.comp (hx₃.pair hy₃)))
        (const none))).of_eq fun _ => rfl
  have hinner : Primrec₂ (fun (v : ℤ × (OptP × OptP)) (p1 : ℤ × ℤ) =>
      Option.casesOn (motive := fun _ => IntP) v.2.2 (some (some p1))
        fun p2 => intAdd v.1 (some (some p1)) (some (some p2))) :=
    (option_casesOn
      (snd.comp (snd.comp fst))
      (option_some.comp (option_some.comp snd))
      (hpt.comp (((fst.comp (fst.comp fst)).pair
        (snd.comp fst)).pair snd)).to₂).to₂
  have houter := option_casesOn
    (fst.comp (snd : Primrec (Prod.snd : ℤ × (OptP × OptP) → _)))
    (option_some.comp (snd.comp snd)) hinner
  exact houter.of_eq fun v => by cases v.2.1 <;> cases v.2.2 <;> rfl

lemma pPtAdd :
    Primrec (fun t : ℤ × (IntP × IntP) => intAdd t.1 t.2.1 t.2.2) := by
  have hinner : Primrec₂ (fun (t : ℤ × (IntP × IntP)) (p : OptP) =>
      Option.casesOn (motive := fun _ => IntP) t.2.2 none fun q => intAdd t.1 (some p) (some q)) :=
    (option_casesOn
      (snd.comp (snd.comp fst))
      (const (none : IntP))
      (pPtAddSome.comp ((fst.comp (fst.comp fst)).pair
        ((snd.comp fst).pair snd))).to₂).to₂
  have houter := option_casesOn
    (fst.comp (snd : Primrec (Prod.snd : ℤ × (IntP × IntP) → _)))
    (const (none : IntP)) hinner
  exact houter.of_eq fun t => by cases t.2.1 <;> cases t.2.2 <;> rfl

lemma pPtMul : Primrec (fun t : MulT => intMul t.1.1 t.1.2 t.2) := by
  have hstep : Primrec₂ (fun (t : MulT) (acc : IntP) => intAdd t.1.1 acc (some (some t.2))) :=
    (pPtAdd.comp
      ((fst.comp (fst.comp fst)).pair
        (snd.pair
          (option_some.comp (option_some.comp (snd.comp fst)))))).to₂
  exact Primrec.nat_iterate (snd.comp fst) (const (some none)) hstep

lemma pIsTors : Primrec (fun t : MulT => isIntTorsion t.1.1 t.1.2 t.2) := by
  unfold isIntTorsion
  have hrel : PrimrecRel (fun (t : MulT) (k : ℕ) => intMul t.1.1 (k + 1) t.2 = some none) :=
    Primrec.eq.comp
      (pPtMul.comp
        (((fst.comp (fst.comp fst)).pair
          (succ.comp snd)).pair (snd.comp fst)))
      (const (some none))
  exact list_any (list_range.comp (snd.comp fst))
    (primrecRel_iff_primrec_decide.mp hrel)

lemma pTorsCore :
    Primrec (fun d : CoreD => shortTorsionCore d.1.1 d.1.2 d.2) := by
  have hA : Primrec (fun d : CoreD => d.1.1) := fst.comp fst
  have hB : Primrec (fun d : CoreD => d.1.2) := snd.comp fst
  have hu' : Primrec (fun d : CoreD => d.2) := snd
  have hD : Primrec (fun d : CoreD => 4 * d.1.1 * d.1.1 * d.1.1 + 27 * d.1.2 * d.1.2) :=
    pIntAdd.comp
      (pIntMul.comp
        (pIntMul.comp (pIntMul.comp (const (4 : ℤ)) hA) hA) hA)
      (pIntMul.comp (pIntMul.comp (const (27 : ℤ)) hB) hB)
  have hbox : Primrec (fun d : CoreD => integralBox d.1.1 d.1.2) := pBox.comp hA hB
  have hfilt_rel : PrimrecRel (fun (p : ℤ × ℤ) (d : CoreD) =>
      isIntTorsion d.1.1 ((integralBox d.1.1 d.1.2).length + 1) p = true) :=
    Primrec.eq.comp
      (pIsTors.comp
        (((hA.comp snd).pair
          (succ.comp (list_length.comp (hbox.comp snd)))).pair
          fst))
      (const true)
  have hfilt : Primrec (fun d : CoreD =>
      (integralBox d.1.1 d.1.2).filter
        (fun p => isIntTorsion d.1.1 ((integralBox d.1.1 d.1.2).length + 1) p)) :=
    ((PrimrecRel.listFilter hfilt_rel).comp hbox Primrec.id).of_eq fun d =>
      List.filter_congr fun p _ => by simp
  have hmap : Primrec (fun d : CoreD =>
      ((integralBox d.1.1 d.1.2).filter
        (fun p => isIntTorsion d.1.1 ((integralBox d.1.1 d.1.2).length + 1) p)).map fun p =>
          (mkRatDiv p.1 (d.2 * d.2), mkRatDiv p.2 (d.2 * d.2 * d.2))) := by
    have hu2 : Primrec (fun q : CoreD × (ℤ × ℤ) => q.1.2 * q.1.2) :=
      nat_mul.comp (hu'.comp fst) (hu'.comp fst)
    have hu3 : Primrec (fun q : CoreD × (ℤ × ℤ) => q.1.2 * q.1.2 * q.1.2) :=
      nat_mul.comp hu2 (hu'.comp fst)
    exact list_map hfilt
      ((pMkRatDiv.comp (fst.comp snd) hu2).pair
        (pMkRatDiv.comp (snd.comp snd) hu3)).to₂
  exact (ite (Primrec.eq.comp hD (const (0 : ℤ))) (const []) hmap).of_eq
    fun _ => rfl

theorem computable_shortTorsionList : Computable₂ shortTorsionList := by
  have han : Computable (fun ab : ℚ × ℚ => ab.1.num) := cRatNum.comp Computable.fst
  have hbn : Computable (fun ab : ℚ × ℚ => ab.2.num) := cRatNum.comp Computable.snd
  have had : Computable (fun ab : ℚ × ℚ => Int.ofNat ab.1.den) :=
    pIntOfNat.to_comp.comp (cRatDen.comp Computable.fst)
  have hbd : Computable (fun ab : ℚ × ℚ => Int.ofNat ab.2.den) :=
    pIntOfNat.to_comp.comp (cRatDen.comp Computable.snd)
  have hm : Computable₂ ((· * ·) : ℤ → ℤ → ℤ) := pIntMul.to_comp
  have had2 := hm.comp had had
  have had3 := hm.comp had2 had
  have hbd2 := hm.comp hbd hbd
  have hbd4 := hm.comp hbd2 hbd2
  have hA' : Computable (fun ab : ℚ × ℚ =>
      ab.1.num * (ab.1.den : ℤ) ^ 3 * (ab.2.den : ℤ) ^ 4) :=
    (hm.comp (hm.comp han had3) hbd4).of_eq fun ab => by simp only [Int.ofNat_eq_natCast]; ring
  have had6 := hm.comp had3 had3
  have hbd5 := hm.comp hbd4 hbd
  have hB' : Computable (fun ab : ℚ × ℚ =>
      ab.2.num * (ab.1.den : ℤ) ^ 6 * (ab.2.den : ℤ) ^ 5) :=
    (hm.comp (hm.comp hbn had6) hbd5).of_eq fun ab => by simp only [Int.ofNat_eq_natCast]; ring
  have hu : Computable (fun ab : ℚ × ℚ => ab.1.den * ab.2.den) :=
    (nat_mul.to_comp : Computable₂ ((· * ·) : ℕ → ℕ → ℕ)).comp
      (cRatDen.comp Computable.fst) (cRatDen.comp Computable.snd)
  exact (pTorsCore.to_comp.comp ((hA'.pair hB').pair hu)).of_eq fun _ => rfl

end Computability

end Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz
