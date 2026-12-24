import Mathlib

namespace Conjectures.CenterManuscripts.MazurCompositeExclusions

instance instDecidableWeierstrassNonsingular {R : Type*} [CommRing R] [DecidableEq R]
    (W : WeierstrassCurve.Affine R) (x y : R) : Decidable (W.Nonsingular x y) :=
  decidable_of_iff
    ((y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) ∧
      (W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ ∨ y ≠ -y - W.a₁ * x - W.a₃))
    (by rw [W.nonsingular_iff, W.equation_iff])

private def pointEquivOption {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R) :
    W.Point ≃ Option {xy : R × R // W.Nonsingular xy.1 xy.2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), h⟩
  invFun
    | none => .zero
    | some ⟨⟨x, y⟩, h⟩ => .some x y h
  left_inv
    | .zero => rfl
    | .some _ _ _ => rfl
  right_inv
    | none => rfl
    | some ⟨⟨_, _⟩, _⟩ => rfl

instance instFintypeWeierstrassPoint {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (W : WeierstrassCurve.Affine R) : Fintype W.Point :=
  Fintype.ofEquiv (Option {xy : R × R // W.Nonsingular xy.1 xy.2}) (pointEquivOption W).symm

private abbrev curveQ (a b : ℤ) : WeierstrassCurve ℚ :=
  ⟨0, (a : ℚ), 0, (b : ℚ), 0⟩

private abbrev curveMod (a b : ℤ) (p : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, (a : ZMod p), 0, (b : ZMod p), 0⟩

private lemma curveQ_eq_iff (a b : ℤ) (x y : ℚ) :
    (curveQ a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp

private lemma curveQ_negY (a b : ℤ) (x y : ℚ) :
    (curveQ a b).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY]

private lemma curveMod_eq_iff (a b : ℤ) (p : ℕ) (x y : ZMod p) :
    (curveMod a b p).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + (a : ZMod p) * x ^ 2 + (b : ZMod p) * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp

private lemma curveMod_negY (a b : ℤ) (p : ℕ) (x y : ZMod p) :
    (curveMod a b p).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY]

private def ValGe (q : ℕ) (k : ℤ) (r : ℚ) : Prop :=
  r = 0 ∨ k ≤ padicValRat q r

private lemma valGe_zero (q : ℕ) (k : ℤ) : ValGe q k 0 :=
  Or.inl rfl

private lemma valGe_mono {q : ℕ} {k₁ k₂ : ℤ} {r : ℚ} (hk : k₁ ≤ k₂) (hr : ValGe q k₂ r) :
    ValGe q k₁ r :=
  hr.elim Or.inl fun h => Or.inr (hk.trans h)

private lemma valGe_int (q : ℕ) (n : ℤ) : ValGe q 0 (n : ℚ) := by
  right
  rw [padicValRat.of_int]
  exact Nat.cast_nonneg _

private lemma valGe_neg {q : ℕ} {k : ℤ} {r : ℚ} (hr : ValGe q k r) : ValGe q k (-r) := by
  rcases hr with rfl | h
  · exact Or.inl neg_zero
  · right
    rw [padicValRat.neg]
    exact h

private lemma valGe_add {q : ℕ} [Fact q.Prime] {k : ℤ} {r₁ r₂ : ℚ}
    (h₁ : ValGe q k r₁) (h₂ : ValGe q k r₂) : ValGe q k (r₁ + r₂) := by
  by_cases hsum : r₁ + r₂ = 0
  · exact Or.inl hsum
  · rcases h₁ with rfl | hv₁
    · simpa using h₂
    · rcases h₂ with rfl | hv₂
      · rw [add_zero]
        exact Or.inr hv₁
      · right
        exact (le_min hv₁ hv₂).trans (padicValRat.min_le_padicValRat_add hsum)

private lemma valGe_sub {q : ℕ} [Fact q.Prime] {k : ℤ} {r₁ r₂ : ℚ}
    (h₁ : ValGe q k r₁) (h₂ : ValGe q k r₂) : ValGe q k (r₁ - r₂) := by
  rw [sub_eq_add_neg]
  exact valGe_add h₁ (valGe_neg h₂)

private lemma valGe_mul {q : ℕ} [Fact q.Prime] {k₁ k₂ : ℤ} {r₁ r₂ : ℚ}
    (h₁ : ValGe q k₁ r₁) (h₂ : ValGe q k₂ r₂) : ValGe q (k₁ + k₂) (r₁ * r₂) := by
  by_cases hr₁ : r₁ = 0
  · simp [hr₁, valGe_zero]
  · by_cases hr₂ : r₂ = 0
    · simp [hr₂, valGe_zero]
    · right
      rw [padicValRat.mul hr₁ hr₂]
      exact Int.add_le_add (h₁.resolve_left hr₁) (h₂.resolve_left hr₂)

private lemma valGe_sq {q : ℕ} [Fact q.Prime] {k : ℤ} {r : ℚ} (hr : ValGe q k r) :
    ValGe q (2 * k) (r ^ 2) := by
  rw [sq, two_mul]
  exact valGe_mul hr hr

private lemma one_add_valGe_ne_zero {q : ℕ} {u : ℚ} (hu : ValGe q 1 u) : 1 + u ≠ 0 := by
  intro h
  have hu1 : u = -1 := by linarith
  subst hu1
  rcases hu with h0 | hle
  · norm_num at h0
  · simp at hle

private lemma padicValRat_one_add_eq_zero {q : ℕ} [Fact q.Prime] {u : ℚ}
    (hu : ValGe q 1 u) : padicValRat q (1 + u) = 0 := by
  by_cases hu0 : u = 0
  · simp [hu0]
  · have h1 : 1 ≤ padicValRat q u := hu.resolve_left hu0
    have hne : 1 + u ≠ 0 := one_add_valGe_ne_zero hu
    have hlt : padicValRat q 1 < padicValRat q u := by
      simp
      omega
    simpa using padicValRat.add_eq_of_lt hne one_ne_zero hu0 hlt

private lemma valGe_div_one_add {q : ℕ} [Fact q.Prime] {k : ℤ} {r u : ℚ}
    (hr : ValGe q k r) (hu : ValGe q 1 u) : ValGe q k (r / (1 + u)) := by
  by_cases hr0 : r = 0
  · simp [hr0, valGe_zero]
  · right
    rw [padicValRat.div hr0 (one_add_valGe_ne_zero hu), padicValRat_one_add_eq_zero hu, sub_zero]
    exact hr.resolve_left hr0

private lemma rat_den_eq_one_of_forall_padicValRat_nonneg (r : ℚ)
    (h : ∀ q : ℕ, q.Prime → 0 ≤ padicValRat q r) : r.den = 1 := by
  by_contra hden
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hden
  have : Fact q.Prime := ⟨hq⟩
  have hle : 0 ≤ padicValRat q r := h q hq
  have hnum_not_dvd : ¬ (q : ℤ) ∣ r.num := by
    intro hd
    have hd' : q ∣ r.num.natAbs := Int.natCast_dvd.mp hd
    have hg : q ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd hd' hqd
    rw [r.reduced] at hg
    exact hq.not_dvd_one hg
  have hden_pos : 1 ≤ multiplicity q r.den :=
    one_le_multiplicity_of_dvd r.den_nz hqd
  rw [padicValRat.multiplicity_sub_multiplicity, multiplicity_eq_zero_of_not_dvd hnum_not_dvd] at hle
  omega

private def InFilt (q : ℕ) (k : ℤ) (x y : ℚ) : Prop :=
  y ≠ 0 ∧ k ≤ padicValRat q (-x / y) ∧ 3 * k ≤ padicValRat q (-1 / y)

private lemma val_y_nonneg_of_val_x_nonneg {a b : ℤ} {q : ℕ} [Fact q.Prime] {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x)
    (hx : 0 ≤ padicValRat q x) : 0 ≤ padicValRat q y := by
  by_cases hy : y = 0
  · simp [hy]
  · have hgx : ValGe q 0 x := Or.inr hx
    have hgx2 : ValGe q 0 (x ^ 2) := by
      simpa using valGe_sq hgx
    have hgx3 : ValGe q 0 (x ^ 3) := by
      rw [pow_succ]
      simpa using valGe_mul hgx2 hgx
    have hga : ValGe q 0 ((a : ℚ) * x ^ 2) := by
      simpa using valGe_mul (valGe_int q a) hgx2
    have hgb : ValGe q 0 ((b : ℚ) * x) := by
      simpa using valGe_mul (valGe_int q b) hgx
    have hgr : ValGe q 0 (y ^ 2) := by
      rw [heq]
      exact valGe_add (valGe_add hgx3 hga) hgb
    have hv : 0 ≤ padicValRat q (y ^ 2) := hgr.resolve_left (pow_ne_zero 2 hy)
    rw [padicValRat.pow] at hv
    omega

private lemma inFilt_one_of_val_x_neg {a b : ℤ} {q : ℕ} [Fact q.Prime] {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x)
    (hx : padicValRat q x < 0) : InFilt q 1 x y := by
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hx
  set vx : ℤ := padicValRat q x
  have hgx : ValGe q vx x := Or.inr le_rfl
  have hgx2 : ValGe q (2 * vx) (x ^ 2) := valGe_sq hgx
  have hga : ValGe q (2 * vx) ((a : ℚ) * x ^ 2) := by
    simpa using valGe_mul (valGe_int q a) hgx2
  have hgb : ValGe q (2 * vx) ((b : ℚ) * x) :=
    valGe_mono (k₂ := vx) (by omega) (by simpa using valGe_mul (valGe_int q b) hgx)
  have htail : ValGe q (2 * vx) ((a : ℚ) * x ^ 2 + (b : ℚ) * x) := valGe_add hga hgb
  have hy0 : y ≠ 0 := by
    intro hy
    have hx3eq : x ^ 3 = -((a : ℚ) * x ^ 2 + (b : ℚ) * x) := by
      rw [hy] at heq
      linarith
    have h3 : ValGe q (2 * vx) (x ^ 3) := by
      rw [hx3eq]
      exact valGe_neg htail
    have hv3 : 2 * vx ≤ padicValRat q (x ^ 3) := h3.resolve_left (pow_ne_zero 3 hx0)
    rw [padicValRat.pow] at hv3
    omega
  have hv_y2 : padicValRat q (y ^ 2) = 3 * vx := by
    rw [heq]
    have hre : x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x =
        x ^ 3 + ((a : ℚ) * x ^ 2 + (b : ℚ) * x) := by ring
    rw [hre]
    by_cases ht0 : (a : ℚ) * x ^ 2 + (b : ℚ) * x = 0
    · rw [ht0, add_zero, padicValRat.pow]
      ring
    · have hlt : padicValRat q (x ^ 3) < padicValRat q ((a : ℚ) * x ^ 2 + (b : ℚ) * x) := by
        have htv : 2 * vx ≤ padicValRat q ((a : ℚ) * x ^ 2 + (b : ℚ) * x) :=
          htail.resolve_left ht0
        rw [padicValRat.pow]
        omega
      have hne : x ^ 3 + ((a : ℚ) * x ^ 2 + (b : ℚ) * x) ≠ 0 := by
        rw [← hre, ← heq]
        exact pow_ne_zero 2 hy0
      rw [padicValRat.add_eq_of_lt hne (pow_ne_zero 3 hx0) ht0 hlt, padicValRat.pow]
      ring
  have hv23 : 2 * padicValRat q y = 3 * vx := by
    rw [← hv_y2, padicValRat.pow]
    ring
  refine ⟨hy0, ?_, ?_⟩
  · rw [padicValRat.div (neg_ne_zero.mpr hx0) hy0, padicValRat.neg]
    omega
  · rw [padicValRat.div (by norm_num) hy0, padicValRat.neg, padicValRat.one]
    omega

private lemma inFilt_self_of_inFilt_one {a b : ℤ} {q : ℕ} [Fact q.Prime] {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x)
    (hf : InFilt q 1 x y) : InFilt q (padicValRat q (-x / y)) x y := by
  have hy0 : y ≠ 0 := hf.1
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx] at heq
    have : y ^ 2 = 0 := by simpa using heq
    exact hy0 (sq_eq_zero_iff.mp this)
  set z : ℚ := -x / y
  set w : ℚ := -1 / y
  have hz0 : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0) hy0
  have hw0 : w ≠ 0 := div_ne_zero (by norm_num) hy0
  have hzw : w * (1 + (-(a : ℚ) * z ^ 2 - (b : ℚ) * z * w)) = z ^ 3 := by
    dsimp [z, w]
    field_simp [hy0]
    linear_combination -heq
  have hgz : ValGe q 1 z := Or.inr hf.2.1
  have hgw : ValGe q 3 w := Or.inr (by simpa using hf.2.2)
  have hu : ValGe q 1 (-(a : ℚ) * z ^ 2 - (b : ℚ) * z * w) := by
    have h1 : ValGe q 2 (-(a : ℚ) * z ^ 2) := by
      have := valGe_mul (valGe_neg (valGe_int q a)) (valGe_sq hgz)
      simpa using this
    have h2 : ValGe q 4 ((b : ℚ) * z * w) := by
      have hbz : ValGe q 1 ((b : ℚ) * z) := by
        simpa using valGe_mul (valGe_int q b) hgz
      have := valGe_mul hbz hgw
      simpa using this
    exact valGe_sub (valGe_mono (by omega) h1) (valGe_mono (by omega) h2)
  have hv_eq : padicValRat q w = 3 * padicValRat q z := by
    have hval := congrArg (padicValRat q) hzw
    rw [padicValRat.mul hw0 (one_add_valGe_ne_zero hu), padicValRat_one_add_eq_zero hu, add_zero,
      padicValRat.pow] at hval
    norm_num at hval
    linarith
  exact ⟨hy0, le_rfl, by linarith⟩

private lemma inFilt_add_step {a b : ℤ} {q : ℕ} [Fact q.Prime] {k : ℤ} (hk : 1 ≤ k)
    {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : (curveQ a b).toAffine.Equation x₁ y₁)
    (h₂ : (curveQ a b).toAffine.Equation x₂ y₂)
    (hf₁ : InFilt q k x₁ y₁) (hf₂ : InFilt q k x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = (curveQ a b).toAffine.negY x₂ y₂)) :
    let ℓ := (curveQ a b).toAffine.slope x₁ x₂ y₁ y₂
    let x₃ := (curveQ a b).toAffine.addX x₁ x₂ ℓ
    let y₃ := (curveQ a b).toAffine.addY x₁ x₂ y₁ ℓ
    InFilt q k x₃ y₃ ∧ ValGe q (3 * k) (-x₃ / y₃ - (-x₁ / y₁ + -x₂ / y₂)) := by
  intro ℓ x₃ y₃
  have heq₁ : y₁ ^ 2 = x₁ ^ 3 + (a : ℚ) * x₁ ^ 2 + (b : ℚ) * x₁ :=
    (curveQ_eq_iff a b x₁ y₁).mp h₁
  have heq₂ : y₂ ^ 2 = x₂ ^ 3 + (a : ℚ) * x₂ ^ 2 + (b : ℚ) * x₂ :=
    (curveQ_eq_iff a b x₂ y₂).mp h₂
  have hy₁ : y₁ ≠ 0 := hf₁.1
  have hy₂ : y₂ ≠ 0 := hf₂.1
  set z₁ : ℚ := -x₁ / y₁
  set w₁ : ℚ := -1 / y₁
  set z₂ : ℚ := -x₂ / y₂
  set w₂ : ℚ := -1 / y₂
  have hw₁ : w₁ ≠ 0 := div_ne_zero (by norm_num) hy₁
  have hw₂ : w₂ ≠ 0 := div_ne_zero (by norm_num) hy₂
  have hgz₁ : ValGe q k z₁ := Or.inr hf₁.2.1
  have hgw₁ : ValGe q (3 * k) w₁ := Or.inr hf₁.2.2
  have hgz₂ : ValGe q k z₂ := Or.inr hf₂.2.1
  have hgw₂ : ValGe q (3 * k) w₂ := Or.inr hf₂.2.2
  have hzw₁ : w₁ = z₁ ^ 3 + (a : ℚ) * z₁ ^ 2 * w₁ + (b : ℚ) * z₁ * w₁ ^ 2 := by
    dsimp [z₁, w₁]
    field_simp [hy₁]
    linear_combination -heq₁
  have hzw₂ : w₂ = z₂ ^ 3 + (a : ℚ) * z₂ ^ 2 * w₂ + (b : ℚ) * z₂ * w₂ ^ 2 := by
    dsimp [z₂, w₂]
    field_simp [hy₂]
    linear_combination -heq₂
  obtain ⟨α, β, hα_ge, hβ_ge, hβ_ne, hw₁_line, hw₂_line, hℓ_eq⟩ :
      ∃ α β : ℚ, ValGe q (2 * k) α ∧ ValGe q (3 * k) β ∧ β ≠ 0 ∧
        w₁ = α * z₁ + β ∧ w₂ = α * z₂ + β ∧ ℓ = α / β := by
    by_cases hx : x₁ = x₂
    · have hy_ne : y₁ ≠ (curveQ a b).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have hy_eq : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ hx hy_ne
      set u : ℚ := -(a : ℚ) * z₁ ^ 2 - 2 * (b : ℚ) * z₁ * w₁
      have hu : ValGe q 1 u := by
        have ht1 : ValGe q (2 * k) (-(a : ℚ) * z₁ ^ 2) := by
          simpa using valGe_mul (valGe_neg (valGe_int q a)) (valGe_sq hgz₁)
        have ht2 : ValGe q (4 * k) (2 * (b : ℚ) * z₁ * w₁) := by
          have h2b : ValGe q 0 (2 * (b : ℚ)) := by
            simpa using valGe_mul (valGe_int q 2) (valGe_int q b)
          have h2bz : ValGe q k (2 * (b : ℚ) * z₁) := by
            simpa using valGe_mul h2b hgz₁
          have := valGe_mul h2bz hgw₁
          simpa [show k + 3 * k = 4 * k by ring] using this
        exact valGe_sub (valGe_mono (by omega) ht1) (valGe_mono (by omega) ht2)
      have hd_ne : 1 + u ≠ 0 := one_add_valGe_ne_zero hu
      set α : ℚ := (3 * z₁ ^ 2 + 2 * (a : ℚ) * z₁ * w₁ + (b : ℚ) * w₁ ^ 2) / (1 + u)
      set β : ℚ := w₁ - α * z₁
      have hnum : ValGe q (2 * k) (3 * z₁ ^ 2 + 2 * (a : ℚ) * z₁ * w₁ + (b : ℚ) * w₁ ^ 2) := by
        have ht1 : ValGe q (2 * k) (3 * z₁ ^ 2) := by
          simpa using valGe_mul (valGe_int q 3) (valGe_sq hgz₁)
        have ht2 : ValGe q (4 * k) (2 * (a : ℚ) * z₁ * w₁) := by
          have h2a : ValGe q 0 (2 * (a : ℚ)) := by
            simpa using valGe_mul (valGe_int q 2) (valGe_int q a)
          have h2az : ValGe q k (2 * (a : ℚ) * z₁) := by
            simpa using valGe_mul h2a hgz₁
          have := valGe_mul h2az hgw₁
          simpa [show k + 3 * k = 4 * k by ring] using this
        have ht3 : ValGe q (6 * k) ((b : ℚ) * w₁ ^ 2) := by
          have := valGe_mul (valGe_int q b) (valGe_sq hgw₁)
          simpa [show 0 + 2 * (3 * k) = 6 * k by ring] using this
        exact valGe_add (valGe_add ht1 (valGe_mono (by omega) ht2)) (valGe_mono (by omega) ht3)
      have hα_ge : ValGe q (2 * k) α := valGe_div_one_add hnum hu
      have hβ_ge : ValGe q (3 * k) β := by
        have hαz : ValGe q (3 * k) (α * z₁) := by
          have := valGe_mul hα_ge hgz₁
          simpa [show 2 * k + k = 3 * k by ring] using this
        exact valGe_sub hgw₁ hαz
      have hβd : β * (1 + u) = -2 * w₁ := by
        have hαd : α * (1 + u) = 3 * z₁ ^ 2 + 2 * (a : ℚ) * z₁ * w₁ + (b : ℚ) * w₁ ^ 2 :=
          div_mul_cancel₀ _ hd_ne
        have hu_eq : u = -(a : ℚ) * z₁ ^ 2 - 2 * (b : ℚ) * z₁ * w₁ := rfl
        dsimp [β]
        linear_combination -z₁ * hαd + w₁ * hu_eq + 3 * hzw₁
      have hβ_ne : β ≠ 0 := by
        intro hβ0
        rw [hβ0, zero_mul] at hβd
        have : w₁ = 0 := by linarith
        exact hw₁ this
      have hℓ_tan : ℓ = (3 * x₁ ^ 2 + 2 * (a : ℚ) * x₁ + (b : ℚ)) / (2 * y₁) := by
        dsimp [ℓ]
        rw [WeierstrassCurve.Affine.slope_of_Y_ne hx hy_ne, curveQ_negY]
        simp
        ring
      have hℓ_eq : ℓ = α / β := by
        rw [hℓ_tan]
        have hβ_eq : β = -2 * w₁ / (1 + u) := eq_div_of_mul_eq hd_ne hβd
        rw [hβ_eq]
        dsimp [α, z₁, w₁]
        field_simp [hy₁, hd_ne]
      refine ⟨α, β, hα_ge, hβ_ge, hβ_ne, by ring, ?_, hℓ_eq⟩
      have hz21 : z₂ = z₁ := by dsimp [z₁, z₂]; rw [hx, hy_eq]
      have hw21 : w₂ = w₁ := by dsimp [w₁, w₂]; rw [hy_eq]
      rw [hz21, hw21]
      ring
    · set u : ℚ := -(a : ℚ) * z₂ ^ 2 - (b : ℚ) * z₂ * (w₁ + w₂)
      have hu : ValGe q 1 u := by
        have ht1 : ValGe q (2 * k) (-(a : ℚ) * z₂ ^ 2) := by
          simpa using valGe_mul (valGe_neg (valGe_int q a)) (valGe_sq hgz₂)
        have ht2 : ValGe q (4 * k) ((b : ℚ) * z₂ * (w₁ + w₂)) := by
          have hbz : ValGe q k ((b : ℚ) * z₂) := by
            simpa using valGe_mul (valGe_int q b) hgz₂
          have := valGe_mul hbz (valGe_add hgw₁ hgw₂)
          simpa [show k + 3 * k = 4 * k by ring] using this
        exact valGe_sub (valGe_mono (by omega) ht1) (valGe_mono (by omega) ht2)
      have hd_ne : 1 + u ≠ 0 := one_add_valGe_ne_zero hu
      set α : ℚ := (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + (a : ℚ) * (z₂ + z₁) * w₁ + (b : ℚ) * w₁ ^ 2) / (1 + u)
      set β : ℚ := w₁ - α * z₁
      have hnum : ValGe q (2 * k)
          (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + (a : ℚ) * (z₂ + z₁) * w₁ + (b : ℚ) * w₁ ^ 2) := by
        have ht1 : ValGe q (2 * k) (z₂ ^ 2) := valGe_sq hgz₂
        have ht2 : ValGe q (2 * k) (z₂ * z₁) := by
          simpa [two_mul] using valGe_mul hgz₂ hgz₁
        have ht3 : ValGe q (2 * k) (z₁ ^ 2) := valGe_sq hgz₁
        have ht4 : ValGe q (4 * k) ((a : ℚ) * (z₂ + z₁) * w₁) := by
          have haz : ValGe q k ((a : ℚ) * (z₂ + z₁)) := by
            simpa using valGe_mul (valGe_int q a) (valGe_add hgz₂ hgz₁)
          have := valGe_mul haz hgw₁
          simpa [show k + 3 * k = 4 * k by ring] using this
        have ht5 : ValGe q (6 * k) ((b : ℚ) * w₁ ^ 2) := by
          have := valGe_mul (valGe_int q b) (valGe_sq hgw₁)
          simpa [show 0 + 2 * (3 * k) = 6 * k by ring] using this
        exact valGe_add
          (valGe_add (valGe_add (valGe_add ht1 ht2) ht3) (valGe_mono (by omega) ht4))
          (valGe_mono (by omega) ht5)
      have hα_ge : ValGe q (2 * k) α := valGe_div_one_add hnum hu
      have hβ_ge : ValGe q (3 * k) β := by
        have hαz : ValGe q (3 * k) (α * z₁) := by
          have := valGe_mul hα_ge hgz₁
          simpa [show 2 * k + k = 3 * k by ring] using this
        exact valGe_sub hgw₁ hαz
      have hw₂_line : w₂ = α * z₂ + β := by
        have hdiff : (w₂ - w₁) * (1 + u) =
            (z₂ - z₁) * (z₂ ^ 2 + z₂ * z₁ + z₁ ^ 2 + (a : ℚ) * (z₂ + z₁) * w₁ + (b : ℚ) * w₁ ^ 2) := by
          dsimp [u]
          linear_combination hzw₂ - hzw₁
        have hrel : w₂ - w₁ = α * (z₂ - z₁) := by
          dsimp [α]
          field_simp [hd_ne]
          linarith
        dsimp [β]
        linarith
      have hβ_ne : β ≠ 0 := by
        intro hβ0
        have hw1a : w₁ = α * z₁ := by dsimp [β] at hβ0; linarith
        have hw2a : w₂ = α * z₂ := by rw [hβ0, add_zero] at hw₂_line; exact hw₂_line
        have h1ax1 : α * x₁ = 1 := by
          dsimp [z₁, w₁] at hw1a
          field_simp [hy₁] at hw1a
          linarith
        have h1ax2 : α * x₂ = 1 := by
          dsimp [z₂, w₂] at hw2a
          field_simp [hy₂] at hw2a
          linarith
        have hα_ne : α ≠ 0 := by
          intro hα0
          rw [hα0, zero_mul] at h1ax1
          norm_num at h1ax1
        have : α * (x₁ - x₂) = 0 := by linarith
        exact hx (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hα_ne))
      have hℓ_eq : ℓ = α / β := by
        dsimp [ℓ]
        rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
        have hrel1 : 1 - α * x₁ = -β * y₁ := by
          have : w₁ = α * z₁ + β := by dsimp [β]; ring
          dsimp [z₁, w₁] at this
          field_simp [hy₁] at this
          linarith
        have hrel2 : 1 - α * x₂ = -β * y₂ := by
          dsimp [z₂, w₂] at hw₂_line
          field_simp [hy₂] at hw₂_line
          linarith
        field_simp [sub_ne_zero.mpr hx, hβ_ne]
        linarith
      exact ⟨α, β, hα_ge, hβ_ge, hβ_ne, by ring, hw₂_line, hℓ_eq⟩
  have hc3_u : ValGe q 1 ((a : ℚ) * α + (b : ℚ) * α ^ 2) := by
    have ht1 : ValGe q (2 * k) ((a : ℚ) * α) := by
      simpa using valGe_mul (valGe_int q a) hα_ge
    have ht2 : ValGe q (4 * k) ((b : ℚ) * α ^ 2) := by
      have := valGe_mul (valGe_int q b) (valGe_sq hα_ge)
      simpa [show 0 + 2 * (2 * k) = 4 * k by ring] using this
    exact valGe_add (valGe_mono (by omega) ht1) (valGe_mono (by omega) ht2)
  have hc3_ne : 1 + ((a : ℚ) * α + (b : ℚ) * α ^ 2) ≠ 0 := one_add_valGe_ne_zero hc3_u
  have h1ax1 : 1 - α * x₁ = -β * y₁ := by
    dsimp [z₁, w₁] at hw₁_line
    field_simp [hy₁] at hw₁_line
    linarith
  have h1ax2 : 1 - α * x₂ = -β * y₂ := by
    dsimp [z₂, w₂] at hw₂_line
    field_simp [hy₂] at hw₂_line
    linarith
  have hy3_formula : y₃ = -(ℓ * (x₃ - x₁) + y₁) := by
    dsimp [y₃]
    rw [WeierstrassCurve.Affine.addY, curveQ_negY, WeierstrassCurve.Affine.negAddY]
  have h1ax3 : 1 - α * x₃ = β * y₃ := by
    rw [hy3_formula, hℓ_eq]
    field_simp [hβ_ne]
    linarith
  have h₃ : (curveQ a b).toAffine.Equation x₃ y₃ :=
    WeierstrassCurve.Affine.equation_add h₁ h₂ hxy
  have heq₃ : y₃ ^ 2 = x₃ ^ 3 + (a : ℚ) * x₃ ^ 2 + (b : ℚ) * x₃ :=
    (curveQ_eq_iff a b x₃ y₃).mp h₃
  have hy₃ : y₃ ≠ 0 := by
    intro hy30
    rw [hy30] at h1ax3 heq₃
    have hax3 : α * x₃ = 1 := by linarith
    have hzero : 1 + ((a : ℚ) * α + (b : ℚ) * α ^ 2) = 0 := by
      calc
        1 + ((a : ℚ) * α + (b : ℚ) * α ^ 2)
            = (α * x₃) ^ 3 + (a : ℚ) * α * (α * x₃) ^ 2 + (b : ℚ) * α ^ 2 * (α * x₃) := by
                rw [hax3]; ring
        _ = α ^ 3 * (x₃ ^ 3 + (a : ℚ) * x₃ ^ 2 + (b : ℚ) * x₃) := by ring
        _ = α ^ 3 * 0 ^ 2 := by rw [← heq₃]
        _ = 0 := by ring
    exact hc3_ne hzero
  have hpoly := WeierstrassCurve.Affine.addPolynomial_slope h₁ h₂ hxy
  rw [WeierstrassCurve.Affine.addPolynomial_eq, Cubic.prod_X_sub_C_eq, neg_inj,
    Cubic.toPoly_injective] at hpoly
  have hline_const : y₁ - ℓ * x₁ = -1 / β := by
    rw [hℓ_eq]
    field_simp [hβ_ne]
    linarith
  have hs1 : x₁ + x₂ + x₃ = (α / β) ^ 2 - (a : ℚ) := by
    have hx3_def : x₃ = ℓ ^ 2 - (a : ℚ) - x₁ - x₂ := by
      simp [x₃, WeierstrassCurve.Affine.addX]
    rw [hx3_def, hℓ_eq]
    ring
  have hs2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = (b : ℚ) + 2 * α / β ^ 2 := by
    have hc_eq := congrArg Cubic.c hpoly
    change 2 * x₁ * ℓ ^ 2 + (0 * x₁ - 2 * y₁ - 0) * ℓ + ((-0) * y₁ + (b : ℚ)) =
      x₁ * x₂ + x₁ * x₃ + x₂ * x₃ at hc_eq
    have hrew : 2 * x₁ * ℓ ^ 2 + (0 * x₁ - 2 * y₁ - 0) * ℓ + ((-0) * y₁ + (b : ℚ)) =
        -2 * ℓ * (y₁ - ℓ * x₁) + (b : ℚ) := by ring
    rw [hrew, hline_const, hℓ_eq] at hc_eq
    rw [← hc_eq]
    ring
  have hs3 : x₁ * x₂ * x₃ = 1 / β ^ 2 := by
    have hd_eq := congrArg Cubic.d hpoly
    change -x₁ ^ 2 * ℓ ^ 2 + (2 * x₁ * y₁ + 0 * x₁) * ℓ - (y₁ ^ 2 + 0 * y₁ - 0) =
      -(x₁ * x₂ * x₃) at hd_eq
    have hrew : -x₁ ^ 2 * ℓ ^ 2 + (2 * x₁ * y₁ + 0 * x₁) * ℓ - (y₁ ^ 2 + 0 * y₁ - 0) =
        -(y₁ - ℓ * x₁) ^ 2 := by ring
    rw [hrew, hline_const] at hd_eq
    have hpos : x₁ * x₂ * x₃ = (-1 / β) ^ 2 := neg_inj.mp hd_eq.symm
    rw [hpos]
    ring
  have hd1_ne : 1 - α * x₁ ≠ 0 := by rw [h1ax1]; exact mul_ne_zero (neg_ne_zero.mpr hβ_ne) hy₁
  have hd2_ne : 1 - α * x₂ ≠ 0 := by rw [h1ax2]; exact mul_ne_zero (neg_ne_zero.mpr hβ_ne) hy₂
  have hd3_ne : 1 - α * x₃ ≠ 0 := by rw [h1ax3]; exact mul_ne_zero hβ_ne hy₃
  have hprod : (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃) =
      1 + ((a : ℚ) * α + (b : ℚ) * α ^ 2) := by
    calc
      (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃)
          = 1 - α * (x₁ + x₂ + x₃) + α ^ 2 * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) -
              α ^ 3 * (x₁ * x₂ * x₃) := by ring
      _ = 1 - α * ((α / β) ^ 2 - (a : ℚ)) + α ^ 2 * ((b : ℚ) + 2 * α / β ^ 2) -
            α ^ 3 * (1 / β ^ 2) := by rw [hs1, hs2, hs3]
      _ = 1 + ((a : ℚ) * α + (b : ℚ) * α ^ 2) := by field_simp [hβ_ne]; ring
  have hsum_z : z₁ + z₂ + x₃ / y₃ =
      -((a : ℚ) * β + 2 * (b : ℚ) * α * β) / (1 + ((a : ℚ) * α + (b : ℚ) * α ^ 2)) := by
    have hz1' : z₁ = β * x₁ / (1 - α * x₁) := by
      rw [h1ax1]
      dsimp [z₁]
      field_simp [hβ_ne, hy₁]
    have hz2' : z₂ = β * x₂ / (1 - α * x₂) := by
      rw [h1ax2]
      dsimp [z₂]
      field_simp [hβ_ne, hy₂]
    have hz3' : x₃ / y₃ = β * x₃ / (1 - α * x₃) := by
      rw [h1ax3]
      field_simp [hβ_ne, hy₃]
    rw [hz1', hz2', hz3', ← hprod]
    have hcomb : β * x₁ / (1 - α * x₁) + β * x₂ / (1 - α * x₂) + β * x₃ / (1 - α * x₃) =
        β * ((x₁ + x₂ + x₃) - 2 * α * (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) +
          3 * α ^ 2 * (x₁ * x₂ * x₃)) /
          ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃)) := by
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero hd1_ne hd2_ne) hd3_ne)]
      have ht1 : β * x₁ / (1 - α * x₁) * ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃)) =
          β * x₁ * (1 - α * x₂) * (1 - α * x₃) := by
        have hre : (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃) =
            (1 - α * x₁) * ((1 - α * x₂) * (1 - α * x₃)) := by ring
        rw [hre, ← mul_assoc, div_mul_cancel₀ _ hd1_ne]
        ring
      have ht2 : β * x₂ / (1 - α * x₂) * ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃)) =
          β * x₂ * (1 - α * x₁) * (1 - α * x₃) := by
        have hre : (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃) =
            (1 - α * x₂) * ((1 - α * x₁) * (1 - α * x₃)) := by ring
        rw [hre, ← mul_assoc, div_mul_cancel₀ _ hd2_ne]
        ring
      have ht3 : β * x₃ / (1 - α * x₃) * ((1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃)) =
          β * x₃ * (1 - α * x₁) * (1 - α * x₂) := by
        have hre : (1 - α * x₁) * (1 - α * x₂) * (1 - α * x₃) =
            (1 - α * x₃) * ((1 - α * x₁) * (1 - α * x₂)) := by ring
        rw [hre, ← mul_assoc, div_mul_cancel₀ _ hd3_ne]
        ring
      linear_combination ht1 + ht2 + ht3
    rw [hcomb, hs1, hs2, hs3]
    congr 1
    field_simp [hβ_ne]
    ring
  have hz3_diff_eq : -x₃ / y₃ - (z₁ + z₂) =
      ((a : ℚ) * β + 2 * (b : ℚ) * α * β) / (1 + ((a : ℚ) * α + (b : ℚ) * α ^ 2)) := by
    have hneg : -x₃ / y₃ = -(x₃ / y₃) := neg_div y₃ x₃
    have hneg2 : -((a : ℚ) * β + 2 * (b : ℚ) * α * β) / (1 + ((a : ℚ) * α + (b : ℚ) * α ^ 2)) =
        -(((a : ℚ) * β + 2 * (b : ℚ) * α * β) / (1 + ((a : ℚ) * α + (b : ℚ) * α ^ 2))) :=
      neg_div _ _
    linarith [hsum_z, hneg, hneg2]
  have hdiff_ge : ValGe q (3 * k) (-x₃ / y₃ - (z₁ + z₂)) := by
    rw [hz3_diff_eq]
    have ht1 : ValGe q (3 * k) ((a : ℚ) * β) := by
      simpa using valGe_mul (valGe_int q a) hβ_ge
    have ht2 : ValGe q (5 * k) (2 * (b : ℚ) * α * β) := by
      have h2b : ValGe q 0 (2 * (b : ℚ)) := by
        simpa using valGe_mul (valGe_int q 2) (valGe_int q b)
      have h2ba : ValGe q (2 * k) (2 * (b : ℚ) * α) := by
        simpa using valGe_mul h2b hα_ge
      have := valGe_mul h2ba hβ_ge
      simpa [show 2 * k + 3 * k = 5 * k by ring] using this
    exact valGe_div_one_add (valGe_add ht1 (valGe_mono (by omega) ht2)) hc3_u
  have hz3_ge : ValGe q k (-x₃ / y₃) := by
    have hrew : -x₃ / y₃ = (-x₃ / y₃ - (z₁ + z₂)) + (z₁ + z₂) := by ring
    rw [hrew]
    exact valGe_add (valGe_mono (by omega) hdiff_ge) (valGe_add hgz₁ hgz₂)
  have hx₃ : x₃ ≠ 0 := by
    intro hx30
    rw [hx30] at heq₃
    have : y₃ ^ 2 = 0 := by simpa using heq₃
    exact hy₃ (sq_eq_zero_iff.mp this)
  have hz3_ne : -x₃ / y₃ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx₃) hy₃
  have hw3_eq : -1 / y₃ = α * (-x₃ / y₃) - β := by
    field_simp [hy₃]
    linarith [h1ax3]
  have hw3_ge : ValGe q (3 * k) (-1 / y₃) := by
    rw [hw3_eq]
    have hαz : ValGe q (3 * k) (α * (-x₃ / y₃)) := by
      have := valGe_mul hα_ge hz3_ge
      simpa [show 2 * k + k = 3 * k by ring] using this
    exact valGe_sub hαz hβ_ge
  have hw3_ne : -1 / y₃ ≠ 0 := div_ne_zero (by norm_num) hy₃
  exact ⟨⟨hy₃, hz3_ge.resolve_left hz3_ne, hw3_ge.resolve_left hw3_ne⟩, hdiff_ge⟩

private def MemFilt (a b : ℤ) (q : ℕ) (k : ℤ) : (curveQ a b).toAffine.Point → Prop
  | .zero => True
  | .some x y _ => InFilt q k x y

private lemma memFilt_add {a b : ℤ} {q : ℕ} [Fact q.Prime] {k : ℤ} (hk : 1 ≤ k)
    {P₁ P₂ : (curveQ a b).toAffine.Point}
    (h₁ : MemFilt a b q k P₁) (h₂ : MemFilt a b q k P₂) :
    MemFilt a b q k (P₁ + P₂) := by
  cases P₁ with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
    exact h₂
  | some x₁ y₁ hn₁ =>
    cases P₂ with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
      exact h₁
    | some x₂ y₂ hn₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = (curveQ a b).toAffine.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        trivial
      · rw [WeierstrassCurve.Affine.Point.add_some hxy]
        exact (inFilt_add_step hk hn₁.1 hn₂.1 h₁ h₂ hxy).1

private lemma memFilt_nsmul {a b : ℤ} {q : ℕ} [Fact q.Prime] {k : ℤ} (hk : 1 ≤ k)
    {P : (curveQ a b).toAffine.Point} (hP : MemFilt a b q k P) :
    ∀ n : ℕ, MemFilt a b q k (n • P)
  | 0 => by simp [MemFilt, WeierstrassCurve.Affine.Point.zero_def]
  | n + 1 => by
    rw [succ_nsmul]
    exact memFilt_add hk (memFilt_nsmul hk hP n) hP

private lemma padicValRat_x_nonneg_of_finAddOrder {a b : ℤ} {q : ℕ} [Fact q.Prime]
    {x y : ℚ} (hP : (curveQ a b).toAffine.Nonsingular x y)
    (hfin : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y hP)) :
    0 ≤ padicValRat q x := by
  by_contra hlt
  have hlt : padicValRat q x < 0 := lt_of_not_ge hlt
  set P : (curveQ a b).toAffine.Point := .some x y hP
  have hfiltP : MemFilt a b q 1 P :=
    inFilt_one_of_val_x_neg ((curveQ_eq_iff a b x y).mp hP.1) hlt
  have hord_pos : 0 < addOrderOf P := hfin.addOrderOf_pos
  have hP_ne : P ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hP
  have hord_ne1 : addOrderOf P ≠ 1 := by
    intro h1
    have h1P : (1 : ℕ) • P = 0 := h1 ▸ addOrderOf_nsmul_eq_zero P
    simp at h1P
  obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hord_ne1
  obtain ⟨d, hd⟩ := hr_dvd
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    rw [hd_eq, mul_zero] at hd
    omega
  set Q : (curveQ a b).toAffine.Point := d • P
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hdiv : addOrderOf P ∣ d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hQ0
    rw [hd] at hdiv
    have hle : r * d ≤ d := Nat.le_of_dvd hd_pos hdiv
    have hr2 : 2 ≤ r := hr_prime.two_le
    nlinarith
  have hrQ : r • Q = 0 := by
    dsimp [Q]
    rw [← mul_nsmul, mul_comm, ← hd, addOrderOf_nsmul_eq_zero]
  have hordQ : addOrderOf Q = r := by
    have hdvd : addOrderOf Q ∣ r := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hrQ
    have hne1 : addOrderOf Q ≠ 1 := by
      intro h1
      have h1Q : (1 : ℕ) • Q = 0 := h1 ▸ addOrderOf_nsmul_eq_zero Q
      exact hQ_ne (by simpa using h1Q)
    exact (hr_prime.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  have hfiltQ1 : MemFilt a b q 1 Q := memFilt_nsmul (by omega) hfiltP d
  cases hQ_cases : Q with
  | zero => exact hQ_ne (by simpa [WeierstrassCurve.Affine.Point.zero_def] using hQ_cases)
  | some x₀ y₀ h₀ =>
    rw [hQ_cases] at hfiltQ1
    set z₀ : ℚ := -x₀ / y₀
    set k : ℤ := padicValRat q z₀
    have hk : 1 ≤ k := hfiltQ1.2.1
    have hfiltQk : InFilt q k x₀ y₀ :=
      inFilt_self_of_inFilt_one ((curveQ_eq_iff a b x₀ y₀).mp h₀.1) hfiltQ1
    have hclaim : ∀ m : ℕ, 1 ≤ m → m < r →
        ∃ (xm ym : ℚ) (hm : (curveQ a b).toAffine.Nonsingular xm ym),
          m • Q = .some xm ym hm ∧ InFilt q k xm ym ∧
            ValGe q (3 * k) (-xm / ym - (m : ℚ) * z₀) := by
      intro m
      induction m with
      | zero => intro h1; omega
      | succ m ih =>
        intro _ hmr
        by_cases hm0 : m = 0
        · subst hm0
          refine ⟨x₀, y₀, h₀, ?_, hfiltQk, ?_⟩
          · simp [hQ_cases]
          · simp [z₀, valGe_zero]
        · have hm1 : 1 ≤ m := by omega
          obtain ⟨xm, ym, hm, hmq, hfm, hdiffm⟩ := ih hm1 (by omega)
          have hne_succ : (m + 1) • Q ≠ 0 := by
            intro h0
            have hdvd : addOrderOf Q ∣ m + 1 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
            rw [hordQ] at hdvd
            have hle : r ≤ m + 1 := Nat.le_of_dvd (by omega) hdvd
            omega
          have hxy : ¬ (xm = x₀ ∧ ym = (curveQ a b).toAffine.negY x₀ y₀) := by
            intro hbad
            apply hne_succ
            rw [succ_nsmul, hmq, hQ_cases,
              WeierstrassCurve.Affine.Point.add_of_Y_eq hbad.1 hbad.2]
          have hstep := inFilt_add_step hk hm.1 h₀.1 hfm hfiltQk hxy
          refine ⟨_, _, WeierstrassCurve.Affine.nonsingular_add hm h₀ hxy, ?_, hstep.1, ?_⟩
          · rw [succ_nsmul, hmq, hQ_cases, WeierstrassCurve.Affine.Point.add_some hxy]
          · have hcomb := valGe_add hstep.2 hdiffm
            have hrew :
                (-((curveQ a b).toAffine.addX xm x₀ ((curveQ a b).toAffine.slope xm x₀ ym y₀)) /
                    ((curveQ a b).toAffine.addY xm x₀ ym
                      ((curveQ a b).toAffine.slope xm x₀ ym y₀)) -
                  (-xm / ym + -x₀ / y₀)) +
                  (-xm / ym - (m : ℚ) * z₀) =
                -((curveQ a b).toAffine.addX xm x₀ ((curveQ a b).toAffine.slope xm x₀ ym y₀)) /
                    ((curveQ a b).toAffine.addY xm x₀ ym
                      ((curveQ a b).toAffine.slope xm x₀ ym y₀)) -
                  (((m + 1 : ℕ) : ℚ) * z₀) := by
              push_cast
              dsimp [z₀]
              ring
            rwa [hrew] at hcomb
    have hr2 : 2 ≤ r := hr_prime.two_le
    obtain ⟨xm, ym, hm, hrm, _, hdiff_last⟩ := hclaim (r - 1) (by omega) (by omega)
    have hrm_neg : (r - 1) • Q = -Q := by
      apply eq_neg_of_add_eq_zero_left
      have hsum : (r - 1) • Q + Q = r • Q := by
        rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
      rw [hsum, hrQ]
    rw [hrm_neg, hQ_cases, WeierstrassCurve.Affine.Point.neg_some] at hrm
    have hxm : xm = x₀ := (WeierstrassCurve.Affine.Point.some.inj hrm).1.symm
    have hym : ym = -y₀ := by
      have h2 := (WeierstrassCurve.Affine.Point.some.inj hrm).2.symm
      simpa [curveQ_negY] using h2
    have hval_rz : ValGe q (3 * k) (-((r : ℚ) * z₀)) := by
      have hrew : -xm / ym - ((r - 1 : ℕ) : ℚ) * z₀ = -((r : ℚ) * z₀) := by
        rw [hxm, hym, Nat.cast_sub (by omega), Nat.cast_one]
        dsimp [z₀]
        ring
      rwa [hrew] at hdiff_last
    have hval_rz' : ValGe q (3 * k) ((r : ℚ) * z₀) := by
      simpa using valGe_neg hval_rz
    have hx₀ : x₀ ≠ 0 := by
      intro h0x
      have heq0 := (curveQ_eq_iff a b x₀ y₀).mp h₀.1
      rw [h0x] at heq0
      have : y₀ ^ 2 = 0 := by simpa using heq0
      exact hfiltQ1.1 (sq_eq_zero_iff.mp this)
    have hz₀_ne : z₀ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx₀) hfiltQ1.1
    have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_prime.ne_zero
    have hle3 : 3 * k ≤ padicValRat q ((r : ℚ) * z₀) :=
      hval_rz'.resolve_left (mul_ne_zero hr_ne hz₀_ne)
    rw [padicValRat.mul hr_ne hz₀_ne, padicValRat.of_nat] at hle3
    have hmult_le : (multiplicity q r : ℤ) ≤ 1 := by
      by_cases hqr : q = r
      · subst hqr
        simp [Nat.Prime.multiplicity_self]
      · have hndvd : ¬ q ∣ r := by
          intro hdvd
          exact hqr ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) hr_prime).mp hdvd)
        rw [multiplicity_eq_zero_of_not_dvd hndvd]
        norm_num
    omega

private lemma den_eq_one_of_finite {a b : ℤ}
    [Finite (curveQ a b).toAffine.Point]
    {x y : ℚ} (hP : (curveQ a b).toAffine.Nonsingular x y) :
    x.den = 1 ∧ y.den = 1 := by
  have hfin : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y hP) :=
    isOfFinAddOrder_of_finite _
  have hx : ∀ q : ℕ, q.Prime → 0 ≤ padicValRat q x := fun q hq => by
    have : Fact q.Prime := ⟨hq⟩
    exact padicValRat_x_nonneg_of_finAddOrder hP hfin
  have hy : ∀ q : ℕ, q.Prime → 0 ≤ padicValRat q y := fun q hq => by
    have : Fact q.Prime := ⟨hq⟩
    exact val_y_nonneg_of_val_x_nonneg ((curveQ_eq_iff a b x y).mp hP.1) (hx q hq)
  exact ⟨rat_den_eq_one_of_forall_padicValRat_nonneg x hx,
    rat_den_eq_one_of_forall_padicValRat_nonneg y hy⟩

private lemma nonsingular_mod_of_integral {a b : ℤ} {p : ℕ} [Fact p.Prime]
    [(curveMod a b p).IsElliptic] [Finite (curveQ a b).toAffine.Point]
    {x y : ℚ} (hP : (curveQ a b).toAffine.Nonsingular x y) :
    (curveMod a b p).toAffine.Nonsingular (x.num : ZMod p) (y.num : ZMod p) := by
  have hden := den_eq_one_of_finite hP
  have hx : (x.num : ℚ) = x := (Rat.den_eq_one_iff x).mp hden.1
  have hy : (y.num : ℚ) = y := (Rat.den_eq_one_iff y).mp hden.2
  have heqQ : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x :=
    (curveQ_eq_iff a b x y).mp hP.1
  have heqZ : y.num ^ 2 = x.num ^ 3 + a * x.num ^ 2 + b * x.num := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hx, hy]
    exact heqQ
  rw [← (curveMod a b p).toAffine.equation_iff_nonsingular, curveMod_eq_iff]
  have hcast := congrArg (Int.cast : ℤ → ZMod p) heqZ
  simpa using hcast

private def redFun (a b : ℤ) (p : ℕ) [Fact p.Prime]
    [(curveMod a b p).IsElliptic] [Finite (curveQ a b).toAffine.Point] :
    (curveQ a b).toAffine.Point → (curveMod a b p).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (x.num : ZMod p) (y.num : ZMod p) (nonsingular_mod_of_integral h)

private lemma redFun_add (a b : ℤ) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    [(curveMod a b p).IsElliptic] [Finite (curveQ a b).toAffine.Point]
    (P Q : (curveQ a b).toAffine.Point) :
    redFun a b p (P + Q) = redFun a b p P + redFun a b p Q := by
  have h2p : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hd : p ∣ 2 := by
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2
      exact (ZMod.natCast_eq_zero_iff 2 p).mp h2'
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  cases P with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
    change redFun a b p Q = 0 + redFun a b p Q
    rw [zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
      change redFun a b p (.some x₁ y₁ h₁) = redFun a b p (.some x₁ y₁ h₁) + 0
      rw [add_zero]
    | some x₂ y₂ h₂ =>
      have hden₁ := den_eq_one_of_finite h₁
      have hden₂ := den_eq_one_of_finite h₂
      set X₁ : ℤ := x₁.num
      set Y₁ : ℤ := y₁.num
      set X₂ : ℤ := x₂.num
      set Y₂ : ℤ := y₂.num
      have hx₁ : (X₁ : ℚ) = x₁ := (Rat.den_eq_one_iff x₁).mp hden₁.1
      have hy₁ : (Y₁ : ℚ) = y₁ := (Rat.den_eq_one_iff y₁).mp hden₁.2
      have hx₂ : (X₂ : ℚ) = x₂ := (Rat.den_eq_one_iff x₂).mp hden₂.1
      have hy₂ : (Y₂ : ℚ) = y₂ := (Rat.den_eq_one_iff y₂).mp hden₂.2
      have heqZ₁ : Y₁ ^ 2 = X₁ ^ 3 + a * X₁ ^ 2 + b * X₁ := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [hx₁, hy₁]
        exact (curveQ_eq_iff a b x₁ y₁).mp h₁.1
      have heqZ₂ : Y₂ ^ 2 = X₂ ^ 3 + a * X₂ ^ 2 + b * X₂ := by
        apply Int.cast_injective (α := ℚ)
        push_cast
        rw [hx₂, hy₂]
        exact (curveQ_eq_iff a b x₂ y₂).mp h₂.1
      by_cases hxy : x₁ = x₂ ∧ y₁ = (curveQ a b).toAffine.negY x₂ y₂
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        have hXeq : X₁ = X₂ := by
          apply Int.cast_injective (α := ℚ)
          rw [hx₁, hx₂, hxy.1]
        have hYeq : Y₁ = -Y₂ := by
          apply Int.cast_injective (α := ℚ)
          push_cast
          rw [hy₁, hy₂, hxy.2, curveQ_negY]
        have hXeq' : (x₁.num : ZMod p) = (x₂.num : ZMod p) :=
          congrArg (Int.cast : ℤ → ZMod p) hXeq
        have hYeq' :
            (y₁.num : ZMod p) = (curveMod a b p).toAffine.negY (x₂.num : ZMod p) (y₂.num : ZMod p) := by
          rw [curveMod_negY]
          have h := congrArg (Int.cast : ℤ → ZMod p) hYeq
          simpa using h
        dsimp only [redFun]
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hXeq' hYeq']
        rfl
      · have hadd :
            WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
            WeierstrassCurve.Affine.Point.some _ _
              (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy) :=
          WeierstrassCurve.Affine.Point.add_some hxy
        conv_lhs => rw [hadd]
        let ℓ : ℚ := (curveQ a b).toAffine.slope x₁ x₂ y₁ y₂
        let x₃ : ℚ := (curveQ a b).toAffine.addX x₁ x₂ ℓ
        let y₃ : ℚ := (curveQ a b).toAffine.addY x₁ x₂ y₁ ℓ
        have h₃ : (curveQ a b).toAffine.Nonsingular x₃ y₃ :=
          WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy
        have hden₃ := den_eq_one_of_finite h₃
        let X₃ : ℤ := x₃.num
        let Y₃ : ℤ := y₃.num
        have hx₃ : (X₃ : ℚ) = x₃ := (Rat.den_eq_one_iff x₃).mp hden₃.1
        have hy₃ : (Y₃ : ℚ) = y₃ := (Rat.den_eq_one_iff y₃).mp hden₃.2
        have hx3_def : x₃ = ℓ ^ 2 - (a : ℚ) - x₁ - x₂ := by
          simp [x₃, WeierstrassCurve.Affine.addX]
        have hy3_def : y₃ = -(ℓ * (x₃ - x₁) + y₁) := by
          dsimp [y₃]
          rw [WeierstrassCurve.Affine.addY, curveQ_negY, WeierstrassCurve.Affine.negAddY]
        have hℓ_sq : ℓ ^ 2 = ((X₃ + a + X₁ + X₂ : ℤ) : ℚ) := by
          push_cast
          rw [hx₁, hx₂, hx₃]
          linarith
        have hℓ_den : ℓ.den = 1 :=
          rat_den_eq_one_of_forall_padicValRat_nonneg ℓ fun q hq => by
            have : Fact q.Prime := ⟨hq⟩
            have h0 : 0 ≤ padicValRat q (ℓ ^ 2) := by
              rw [hℓ_sq, padicValRat.of_int]
              exact Nat.cast_nonneg _
            rw [padicValRat.pow] at h0
            omega
        let L : ℤ := ℓ.num
        have hL : (L : ℚ) = ℓ := (Rat.den_eq_one_iff ℓ).mp hℓ_den
        have hX3Z : X₃ = L ^ 2 - a - X₁ - X₂ := by
          apply Int.cast_injective (α := ℚ)
          push_cast
          rw [hx₁, hx₂, hx₃, hL]
          exact hx3_def
        have hY3Z : Y₃ = -(L * (X₃ - X₁) + Y₁) := by
          apply Int.cast_injective (α := ℚ)
          push_cast
          rw [hx₁, hy₁, hx₃, hy₃, hL]
          exact hy3_def
        have hslopeZ : (X₁ - X₂) * L = Y₁ - Y₂ ∧
            (Y₁ + Y₂) * L = X₁ ^ 2 + X₁ * X₂ + X₂ ^ 2 + a * (X₁ + X₂) + b := by
          by_cases hx12 : x₁ = x₂
          · have hXeq : X₁ = X₂ := by
              apply Int.cast_injective (α := ℚ)
              rw [hx₁, hx₂, hx12]
            have hy_ne : y₁ ≠ (curveQ a b).toAffine.negY x₂ y₂ := fun h => hxy ⟨hx12, h⟩
            have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx12 hy_ne
            have hYeq : Y₁ = Y₂ := by
              apply Int.cast_injective (α := ℚ)
              rw [hy₁, hy₂, hy12]
            have hy1_ne : y₁ ≠ 0 := by
              intro h0
              rw [curveQ_negY, ← hy12, h0, neg_zero] at hy_ne
              exact hy_ne rfl
            have hℓ_tan : ℓ = (3 * x₁ ^ 2 + 2 * (a : ℚ) * x₁ + (b : ℚ)) / (2 * y₁) := by
              dsimp [ℓ]
              rw [WeierstrassCurve.Affine.slope_of_Y_ne hx12 hy_ne, curveQ_negY]
              simp
              ring
            have h2yL : 2 * Y₁ * L = 3 * X₁ ^ 2 + 2 * a * X₁ + b := by
              apply Int.cast_injective (α := ℚ)
              push_cast
              rw [hx₁, hy₁, hL, hℓ_tan]
              exact mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hy1_ne)
            rw [hXeq, hYeq] at h2yL ⊢
            constructor
            · ring
            · linear_combination h2yL
          · have hXne : X₁ - X₂ ≠ 0 := by
              intro h0
              have hXeq : X₁ = X₂ := sub_eq_zero.mp h0
              apply hx12
              rw [← hx₁, ← hx₂, hXeq]
            have hℓ_ch : ℓ = (y₁ - y₂) / (x₁ - x₂) :=
              WeierstrassCurve.Affine.slope_of_X_ne hx12
            have heq1 : (X₁ - X₂) * L = Y₁ - Y₂ := by
              apply Int.cast_injective (α := ℚ)
              push_cast
              rw [hx₁, hx₂, hy₁, hy₂, hL, hℓ_ch]
              exact mul_div_cancel₀ _ (sub_ne_zero.mpr hx12)
            have heq2 : (Y₁ + Y₂) * L = X₁ ^ 2 + X₁ * X₂ + X₂ ^ 2 + a * (X₁ + X₂) + b := by
              apply mul_left_cancel₀ hXne
              calc
                (X₁ - X₂) * ((Y₁ + Y₂) * L) = (Y₁ + Y₂) * ((X₁ - X₂) * L) := by ring
                _ = (Y₁ + Y₂) * (Y₁ - Y₂) := by rw [heq1]
                _ = Y₁ ^ 2 - Y₂ ^ 2 := by ring
                _ = (X₁ ^ 3 + a * X₁ ^ 2 + b * X₁) - (X₂ ^ 3 + a * X₂ ^ 2 + b * X₂) := by
                      rw [heqZ₁, heqZ₂]
                _ = (X₁ - X₂) * (X₁ ^ 2 + X₁ * X₂ + X₂ ^ 2 + a * (X₁ + X₂) + b) := by ring
            exact ⟨heq1, heq2⟩
        let u₁ : ZMod p := (X₁ : ZMod p)
        let v₁ : ZMod p := (Y₁ : ZMod p)
        let u₂ : ZMod p := (X₂ : ZMod p)
        let v₂ : ZMod p := (Y₂ : ZMod p)
        let lp : ZMod p := (L : ZMod p)
        have hm1 : (u₁ - u₂) * lp = v₁ - v₂ := by
          have h := congrArg (Int.cast : ℤ → ZMod p) hslopeZ.1
          simpa [u₁, u₂, v₁, v₂, lp] using h
        have hm2 : (v₁ + v₂) * lp =
            u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 + (a : ZMod p) * (u₁ + u₂) + (b : ZMod p) := by
          have h := congrArg (Int.cast : ℤ → ZMod p) hslopeZ.2
          simpa [u₁, u₂, v₁, v₂, lp] using h
        have hns₁ : (curveMod a b p).toAffine.Nonsingular u₁ v₁ :=
          nonsingular_mod_of_integral h₁
        have hxy_p : ¬ (u₁ = u₂ ∧ v₁ = (curveMod a b p).toAffine.negY u₂ v₂) := by
          rintro ⟨hu, hv⟩
          rw [curveMod_negY] at hv
          rw [hu, sub_self, zero_mul] at hm1
          have hv12 : v₁ = v₂ := sub_eq_zero.mp hm1.symm
          have h2v : 2 * v₁ = 0 := by
            linear_combination hv + hv12
          have hv0 : v₁ = 0 := (mul_eq_zero.mp h2v).resolve_left h2p
          have hv20 : v₂ = 0 := by rw [← hv12, hv0]
          rw [hu, hv0, hv20] at hm2
          have hderivX : 3 * u₂ ^ 2 + 2 * (a : ZMod p) * u₂ + (b : ZMod p) = 0 := by
            linear_combination -hm2
          have hns := (WeierstrassCurve.Affine.nonsingular_iff' u₁ v₁).mp hns₁
          rcases hns.2 with hX | hY
          · apply hX
            simp [hu, hderivX]
          · apply hY
            simp [hv0]
        have hslope_p : (curveMod a b p).toAffine.slope u₁ u₂ v₁ v₂ = lp := by
          by_cases hu : u₁ = u₂
          · have hv_ne : v₁ ≠ (curveMod a b p).toAffine.negY u₂ v₂ := fun h => hxy_p ⟨hu, h⟩
            rw [hu, sub_self, zero_mul] at hm1
            have hv12 : v₁ = v₂ := sub_eq_zero.mp hm1.symm
            have h2v_ne : 2 * v₁ ≠ 0 := by
              intro h0
              apply hv_ne
              rw [curveMod_negY, ← hv12]
              linear_combination h0
            rw [WeierstrassCurve.Affine.slope_of_Y_ne hu hv_ne, curveMod_negY]
            change (3 * u₁ ^ 2 + 2 * (a : ZMod p) * u₁ + (b : ZMod p) - 0 * v₁) / (v₁ - -v₁) = lp
            rw [zero_mul, sub_zero, sub_neg_eq_add, ← two_mul, div_eq_iff h2v_ne]
            rw [← hu, ← hv12] at hm2
            linear_combination -hm2
          · rw [WeierstrassCurve.Affine.slope_of_X_ne hu, div_eq_iff (sub_ne_zero.mpr hu)]
            linear_combination -hm1
        have hX3p : (X₃ : ZMod p) = (curveMod a b p).toAffine.addX u₁ u₂ lp := by
          have h := congrArg (Int.cast : ℤ → ZMod p) hX3Z
          push_cast at h
          rw [WeierstrassCurve.Affine.addX]
          change (X₃ : ZMod p) = lp ^ 2 + 0 * lp - (a : ZMod p) - u₁ - u₂
          linear_combination h
        have hY3p : (Y₃ : ZMod p) = (curveMod a b p).toAffine.addY u₁ u₂ v₁ lp := by
          have h := congrArg (Int.cast : ℤ → ZMod p) hY3Z
          push_cast at h
          rw [WeierstrassCurve.Affine.addY, curveMod_negY, WeierstrassCurve.Affine.negAddY, ← hX3p]
          exact h
        change WeierstrassCurve.Affine.Point.some (X₃ : ZMod p) (Y₃ : ZMod p)
            (nonsingular_mod_of_integral h₃) =
          WeierstrassCurve.Affine.Point.some u₁ v₁ hns₁ +
          WeierstrassCurve.Affine.Point.some u₂ v₂ (nonsingular_mod_of_integral h₂)
        rw [WeierstrassCurve.Affine.Point.add_some hxy_p]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        rw [hslope_p]
        exact ⟨hX3p, hY3p⟩

private def redHom (a b : ℤ) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    [(curveMod a b p).IsElliptic] [Finite (curveQ a b).toAffine.Point] :
    (curveQ a b).toAffine.Point →+ (curveMod a b p).toAffine.Point where
  toFun := redFun a b p
  map_zero' := rfl
  map_add' := redFun_add a b p hp

private lemma redHom_injective (a b : ℤ) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    [(curveMod a b p).IsElliptic] [Finite (curveQ a b).toAffine.Point] :
    Function.Injective (redHom a b p hp) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  cases P with
  | zero => rfl
  | some x y h =>
    exfalso
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ hP

theorem card_le_of_good_reduction
    (a b : ℤ) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    [(⟨0, (a : ℚ), 0, (b : ℚ), 0⟩ : WeierstrassCurve ℚ).IsElliptic]
    [(⟨0, (a : ZMod p), 0, (b : ZMod p), 0⟩ : WeierstrassCurve (ZMod p)).IsElliptic]
    [Finite (⟨0, (a : ℚ), 0, (b : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point] :
    Nat.card (⟨0, (a : ℚ), 0, (b : ℚ), 0⟩ : WeierstrassCurve ℚ).toAffine.Point ≤
      Fintype.card (⟨0, (a : ZMod p), 0, (b : ZMod p), 0⟩ : WeierstrassCurve (ZMod p)).toAffine.Point := by
  have hle :
      Nat.card (curveQ a b).toAffine.Point ≤ Nat.card (curveMod a b p).toAffine.Point :=
    Nat.card_le_card_of_injective (redHom a b p hp) (redHom_injective a b p hp)
  exact hle.trans_eq Nat.card_eq_fintype_card

end Conjectures.CenterManuscripts.MazurCompositeExclusions
