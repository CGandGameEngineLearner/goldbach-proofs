import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Stage 3 (Number Field `K = ℚ(√13)` & Minkowski Degree-14 Bound)

Concrete arithmetic of the ring of integers `OK13 = ℤ[w]` (`w = (1 + √13)/2`, `w² = w + 3`)
and its fraction field `K13 = ℚ(√13)`, together with:
1. `EuclideanDomain OK13` (hence `PrincipalIdealRing` and `UniqueFactorizationMonoid`).
2. Full unit group classification `OK13ˣ = {± ε₁₃^k | k ∈ ℤ}` for `ε₁₃ = 1 + w = (3 + √13)/2`.
3. The anti-invariant `{13}`-unit / `7`-Selmer target theorem in `K13`.
4. The Minkowski degree-14 discriminant lower bound `|discr L| > 5.5 × 10⁸ > 13⁷`.
-/

namespace BdmtvSplitCartan13.Stage3

/-! ## 1. Ring of integers `OK13 = ℤ[w]` with `w^2 = w + 3` -/

/-- The ring of integers `𝓞_K = ℤ[w]` of `K = ℚ(√13)`, where `w = (1 + √13)/2` satisfies
`w² = w + 3`. An element `⟨a, b⟩` represents `a + b · w`. -/
structure OK13 where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

theorem OK13.ext {x y : OK13} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl
theorem OK13.ext_iff {x y : OK13} : x = y ↔ x.a = y.a ∧ x.b = y.b :=
  ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun ⟨ha, hb⟩ => OK13.ext ha hb⟩

namespace OK13

/-- The algebraic integer `w = (1 + √13)/2`. -/
def w : OK13 := ⟨0, 1⟩

/-- The element `√13 = 2w - 1`. -/
def sqrt13 : OK13 := ⟨-1, 2⟩

/-- The fundamental unit `ε₁₃ = 1 + w = (3 + √13)/2`. -/
def eps13 : OK13 := ⟨1, 1⟩

/-- The inverse of the fundamental unit `ε₁₃⁻¹ = -2 + w = (-3 + √13)/2`. -/
def eps13Inv : OK13 := ⟨-2, 1⟩

instance : Zero OK13 := ⟨⟨0, 0⟩⟩
instance : One OK13 := ⟨⟨1, 0⟩⟩
instance : Add OK13 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg OK13 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub OK13 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul OK13 := ⟨fun x y => ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
instance : NatCast OK13 := ⟨fun n => ⟨(n : ℤ), 0⟩⟩
instance : IntCast OK13 := ⟨fun n => ⟨n, 0⟩⟩

@[simp] theorem zero_a : (0 : OK13).a = 0 := rfl
@[simp] theorem zero_b : (0 : OK13).b = 0 := rfl
@[simp] theorem one_a : (1 : OK13).a = 1 := rfl
@[simp] theorem one_b : (1 : OK13).b = 0 := rfl
@[simp] theorem mk_add_a (x y : OK13) : (x + y).a = x.a + y.a := rfl
@[simp] theorem mk_add_b (x y : OK13) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : OK13) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : OK13) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : OK13) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : OK13) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : OK13) : (x * y).a = x.a * y.a + 3 * x.b * y.b := rfl
@[simp] theorem mul_b (x y : OK13) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : OK13).a = (n : ℤ) := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : OK13).b = 0 := rfl
@[simp] theorem intCast_a (n : ℤ) : (n : OK13).a = n := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : OK13).b = 0 := rfl

instance : CommRing OK13 := {
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  sub := (· - ·)
  mul := (· * ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast := fun n => ⟨(n : ℤ), 0⟩
  intCast := fun n => ⟨n, 0⟩
  zero_add := fun x => by apply OK13.ext <;> simp, add_zero := fun x => by apply OK13.ext <;> simp
  zero_mul := fun x => by apply OK13.ext <;> simp, add_assoc := fun x y z => by apply OK13.ext <;> simp <;> ring
  mul_zero := fun x => by apply OK13.ext <;> simp, add_comm := fun x y => by apply OK13.ext <;> simp <;> ring
  one_mul := fun x => by apply OK13.ext <;> simp
  mul_one := fun x => by apply OK13.ext <;> simp
  mul_assoc := fun x y z => by apply OK13.ext <;> simp <;> ring
  mul_comm := fun x y => by apply OK13.ext <;> simp <;> ring
  left_distrib := fun x y z => by apply OK13.ext <;> simp <;> ring
  right_distrib := fun x y z => by apply OK13.ext <;> simp <;> ring
  sub_eq_add_neg := fun x y => by apply OK13.ext <;> simp [sub_eq_add_neg]
  neg_add_cancel := fun x => by apply OK13.ext <;> simp
  natCast_zero := by apply OK13.ext <;> simp
  natCast_succ := fun n => by apply OK13.ext <;> simp
  intCast_ofNat := fun n => by apply OK13.ext <;> simp
  intCast_negSucc := fun n => by apply OK13.ext <;> simp [Int.negSucc_eq]
}

instance : Nontrivial OK13 := ⟨⟨0, 1, by decide⟩⟩

theorem mk_eq_add_mul_w (a b : ℤ) : (⟨a, b⟩ : OK13) = (a : OK13) + (b : OK13) * w := by
  apply OK13.ext <;> simp [w]

theorem w_sq : w ^ 2 = w + 3 := by
  rw [sq]; decide

theorem sqrt13_eq : sqrt13 = 2 * w - 1 := by decide

theorem sqrt13_sq : sqrt13 ^ 2 = 13 := by
  rw [sq]; decide

theorem eps13_eq : eps13 = 1 + w := by decide

theorem eps13_mul_inv : eps13 * eps13Inv = 1 := by decide

theorem inv_mul_eps13 : eps13Inv * eps13 = 1 := by decide

/-- The fundamental unit `ε₁₃ = 1 + w` as an element of `OK13ˣ`. -/
def eps13Unit : OK13ˣ where
  val := eps13
  inv := eps13Inv
  val_inv := eps13_mul_inv
  inv_val := inv_mul_eps13

@[simp] theorem coe_eps13Unit : (eps13Unit : OK13) = eps13 := rfl
@[simp] theorem coe_eps13Unit_inv : ((eps13Unit⁻¹ : OK13ˣ) : OK13) = eps13Inv := rfl

/-- The Galois involution `σ : OK13 ≃+* OK13` sending `w ↦ 1 - w`. -/
def conj : OK13 ≃+* OK13 where
  toFun x := ⟨x.a + x.b, -x.b⟩
  invFun x := ⟨x.a + x.b, -x.b⟩
  left_inv x := by apply OK13.ext <;> simp
  right_inv x := by apply OK13.ext <;> simp
  map_mul' x y := by apply OK13.ext <;> simp <;> ring
  map_add' x y := by apply OK13.ext <;> simp <;> ring

@[simp] theorem conj_apply (x : OK13) : conj x = ⟨x.a + x.b, -x.b⟩ := rfl
@[simp] theorem conj_conj (x : OK13) : conj (conj x) = x := conj.symm_apply_apply x
theorem conj_w : conj w = 1 - w := by decide
theorem conj_sqrt13 : conj sqrt13 = -sqrt13 := by decide
theorem conj_eps13 : conj eps13 = -eps13Inv := by decide
@[simp] theorem conj_intCast (n : ℤ) : conj (n : OK13) = (n : OK13) := by apply OK13.ext <;> simp
@[simp] theorem conj_natCast (n : ℕ) : conj (n : OK13) = (n : OK13) := by apply OK13.ext <;> simp

/-- The algebraic norm `N(a + bw) = a² + ab - 3b²` on `OK13`. -/
def norm (x : OK13) : ℤ := x.a ^ 2 + x.a * x.b - 3 * x.b ^ 2

@[simp] theorem norm_zero : norm 0 = 0 := rfl
@[simp] theorem norm_one : norm 1 = 1 := rfl
@[simp] theorem norm_neg (x : OK13) : norm (-x) = norm x := by simp [norm]
@[simp] theorem norm_intCast (n : ℤ) : norm (n : OK13) = n ^ 2 := by simp [norm]
@[simp] theorem norm_natCast (n : ℕ) : norm (n : OK13) = (n : ℤ) ^ 2 := by simp [norm]
theorem norm_eps13 : norm eps13 = -1 := by decide
theorem norm_eps13Inv : norm eps13Inv = -1 := by decide
theorem norm_sqrt13 : norm sqrt13 = -13 := by decide

theorem norm_conj (x : OK13) : norm (conj x) = norm x := by
  simp only [norm, conj_apply]; ring

theorem norm_mul (x y : OK13) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b]; ring

theorem norm_pow (x : OK13) (n : ℕ) : norm (x ^ n) = norm x ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, norm_mul, ih, pow_succ]

theorem mul_conj (x : OK13) : x * conj x = (norm x : OK13) := by
  apply OK13.ext <;> simp only [mul_a, mul_b, conj_apply, intCast_a, intCast_b, norm] <;> ring

theorem conj_mul (x : OK13) : conj x * x = (norm x : OK13) := by
  rw [mul_comm, mul_conj]

private lemma nat_sq_eq_thirteen_mul_sq_imp_zero : ∀ b a : ℕ, a ^ 2 = 13 * b ^ 2 → b = 0 := by
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a hab
    by_contra hb
    have h13_prime : Nat.Prime 13 := by decide
    have h13_dvd_a2 : 13 ∣ a ^ 2 := ⟨b ^ 2, hab⟩
    have h13_dvd_a : 13 ∣ a := h13_prime.dvd_of_dvd_pow h13_dvd_a2
    rcases h13_dvd_a with ⟨a', rfl⟩
    have hb2 : b ^ 2 = 13 * a' ^ 2 := by nlinarith
    have h13_dvd_b : 13 ∣ b := h13_prime.dvd_of_dvd_pow ⟨a' ^ 2, hb2⟩
    rcases h13_dvd_b with ⟨b', rfl⟩
    have hb'_pos : 0 < b' := by omega
    have hlt : b' < 13 * b' := by omega
    have ha'2 : a' ^ 2 = 13 * b' ^ 2 := by nlinarith
    exact absurd (ih b' hlt a' ha'2) (by omega)

theorem norm_eq_zero_iff (x : OK13) : norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 : (2 * x.a + x.b) ^ 2 = 13 * x.b ^ 2 := by
      have : 4 * (x.a ^ 2 + x.a * x.b - 3 * x.b ^ 2) = 0 := by rw [← norm, h]; ring
      linarith
    have hnat : (2 * x.a + x.b).natAbs ^ 2 = 13 * x.b.natAbs ^ 2 := by
      zify
      simpa [sq_abs] using h4
    have hb0 : x.b.natAbs = 0 := nat_sq_eq_thirteen_mul_sq_imp_zero x.b.natAbs _ hnat
    have hxb : x.b = 0 := Int.natAbs_eq_zero.mp hb0
    have hxa : x.a = 0 := by
      rw [hxb] at h4
      nlinarith
    apply OK13.ext <;> simp [hxa, hxb]
  · rintro rfl; rfl

theorem norm_ne_zero_of_ne_zero {x : OK13} (hx : x ≠ 0) : norm x ≠ 0 :=
  fun h => hx ((norm_eq_zero_iff x).mp h)

instance : NoZeroDivisors OK13 where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    have h : norm x * norm y = 0 := by rw [← norm_mul, hxy, norm_zero]
    rcases mul_eq_zero.mp h with hx | hy
    · exact Or.inl ((norm_eq_zero_iff x).mp hx)
    · exact Or.inr ((norm_eq_zero_iff y).mp hy)

instance : IsDomain OK13 := NoZeroDivisors.to_isDomain OK13

theorem isUnit_iff_norm_eq_pm_one (x : OK13) : IsUnit x ↔ norm x = 1 ∨ norm x = -1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : norm (u : OK13) * norm ((u⁻¹ : OK13ˣ) : OK13) = 1 := by
      rw [← norm_mul, Units.mul_inv, norm_one]
    exact Int.eq_one_or_neg_one_of_mul_eq_one h
  · rintro (h | h)
    · refine isUnit_iff_exists_inv.mpr ⟨conj x, ?_⟩
      rw [mul_conj, h]; rfl
    · refine isUnit_iff_exists_inv.mpr ⟨-conj x, ?_⟩
      rw [mul_neg, mul_conj, h]; decide

theorem isUnit_iff_norm_natAbs_eq_one (x : OK13) : IsUnit x ↔ (norm x).natAbs = 1 := by
  rw [isUnit_iff_norm_eq_pm_one, Int.natAbs_eq_iff]
  simp

theorem norm_natAbs_ge_two_of_ne_zero_of_not_isUnit {x : OK13} (hx : x ≠ 0) (hu : ¬IsUnit x) :
    2 ≤ (norm x).natAbs := by
  have h0 : (norm x).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (norm_ne_zero_of_ne_zero hx)
  have h1 : (norm x).natAbs ≠ 1 := fun h => hu ((isUnit_iff_norm_natAbs_eq_one x).mpr h)
  omega

end OK13

/-! ## 2. Quadratic Field `K13 = ℚ(√13)` as Concrete Fraction Field of `OK13` -/

/-- The quadratic field `K = ℚ(√13) = ℚ[w]/(w² - w - 3)`. An element `⟨a, b⟩` represents `a + b · w`. -/
structure K13 where
  a : ℚ
  b : ℚ
  deriving DecidableEq, Repr

theorem K13.ext {x y : K13} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl
theorem K13.ext_iff {x y : K13} : x = y ↔ x.a = y.a ∧ x.b = y.b :=
  ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun ⟨ha, hb⟩ => K13.ext ha hb⟩

namespace K13

/-- The algebraic norm `N(a + bw) = a² + ab - 3b²` on `K13`. -/
def normK (x : K13) : ℚ := x.a ^ 2 + x.a * x.b - 3 * x.b ^ 2

instance : Zero K13 := ⟨⟨0, 0⟩⟩
instance : One K13 := ⟨⟨1, 0⟩⟩
instance : Add K13 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg K13 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub K13 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul K13 := ⟨fun x y => ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
instance : Inv K13 := ⟨fun x => ⟨(x.a + x.b) / normK x, -x.b / normK x⟩⟩
instance : NatCast K13 := ⟨fun n => ⟨(n : ℚ), 0⟩⟩
instance : IntCast K13 := ⟨fun n => ⟨(n : ℚ), 0⟩⟩
instance : RatCast K13 := ⟨fun q => ⟨q, 0⟩⟩

@[simp] theorem zero_a : (0 : K13).a = 0 := rfl
@[simp] theorem zero_b : (0 : K13).b = 0 := rfl
@[simp] theorem one_a : (1 : K13).a = 1 := rfl
@[simp] theorem one_b : (1 : K13).b = 0 := rfl
@[simp] theorem mk_add_a (x y : K13) : (x + y).a = x.a + y.a := rfl
@[simp] theorem mk_add_b (x y : K13) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : K13) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : K13) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : K13) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : K13) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : K13) : (x * y).a = x.a * y.a + 3 * x.b * y.b := rfl
@[simp] theorem mul_b (x y : K13) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] theorem inv_a (x : K13) : x⁻¹.a = (x.a + x.b) / normK x := rfl
@[simp] theorem inv_b (x : K13) : x⁻¹.b = -x.b / normK x := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : K13).a = (n : ℚ) := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : K13).b = 0 := rfl
@[simp] theorem intCast_a (n : ℤ) : (n : K13).a = (n : ℚ) := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : K13).b = 0 := rfl
@[simp] theorem ratCast_a (q : ℚ) : (q : K13).a = q := rfl
@[simp] theorem ratCast_b (q : ℚ) : (q : K13).b = 0 := rfl

/-- Canonical numerator of `x ∈ K13` in `OK13`. -/
def numer (x : K13) : OK13 := ⟨x.a.num * (x.b.den : ℤ), x.b.num * (x.a.den : ℤ)⟩

/-- Canonical positive integer denominator of `x ∈ K13`. -/
def denom (x : K13) : ℕ := x.a.den * x.b.den

theorem denom_pos (x : K13) : 0 < denom x :=
  Nat.mul_pos x.a.pos x.b.pos

theorem denom_ne_zero (x : K13) : denom x ≠ 0 :=
  (denom_pos x).ne'

theorem denom_ok_ne_zero (x : K13) : (denom x : OK13) ≠ 0 := by
  intro h
  have h0 : ((denom x : OK13)).a = (0 : OK13).a := congrArg OK13.a h
  simp only [OK13.natCast_a, OK13.zero_a] at h0
  exact denom_ne_zero x (by exact_mod_cast h0)

theorem normK_eq_zero_iff (x : K13) : normK x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hnum : OK13.norm (numer x) = 0 := by
      have ha : (x.a.num : ℚ) = x.a * (x.a.den : ℚ) := by
        have h1 := Rat.num_div_den x.a
        have hd : (x.a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.a.den_nz
        field_simp [hd] at h1 ⊢; linarith
      have hb : (x.b.num : ℚ) = x.b * (x.b.den : ℚ) := by
        have h1 := Rat.num_div_den x.b
        have hd : (x.b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.b.den_nz
        field_simp [hd] at h1 ⊢; linarith
      have hq : (OK13.norm (numer x) : ℚ) = ((denom x : ℚ) ^ 2) * normK x := by
        simp only [OK13.norm, numer, denom, normK]
        push_cast
        rw [ha, hb]
        ring
      rw [h, mul_zero] at hq
      exact_mod_cast hq
    have h0 : numer x = 0 := (OK13.norm_eq_zero_iff _).mp hnum
    have ha0 : x.a.num * (x.b.den : ℤ) = 0 := congrArg OK13.a h0
    have hb0 : x.b.num * (x.a.den : ℤ) = 0 := congrArg OK13.b h0
    have hxa : x.a.num = 0 := (mul_eq_zero.mp ha0).resolve_right (by exact_mod_cast x.b.den_nz)
    have hxb : x.b.num = 0 := (mul_eq_zero.mp hb0).resolve_right (by exact_mod_cast x.a.den_nz)
    apply K13.ext
    · exact Rat.num_eq_zero.mp hxa
    · exact Rat.num_eq_zero.mp hxb
  · rintro rfl; simp [normK]

theorem normK_ne_zero {x : K13} (hx : x ≠ 0) : normK x ≠ 0 :=
  fun h => hx ((normK_eq_zero_iff x).mp h)

theorem normK_mul (x y : K13) : normK (x * y) = normK x * normK y := by
  simp only [normK, mul_a, mul_b]; ring

instance : Field K13 := {
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  sub := (· - ·)
  mul := (· * ·)
  inv := (·⁻¹)
  nsmul := nsmulRec
  zsmul := zsmulRec
  qsmul := _
  natCast := fun n => ⟨(n : ℚ), 0⟩
  intCast := fun n => ⟨(n : ℚ), 0⟩
  ratCast := fun q => ⟨q, 0⟩
  nnqsmul := _
  zero_add := fun x => by apply K13.ext <;> simp, add_zero := fun x => by apply K13.ext <;> simp
  zero_mul := fun x => by apply K13.ext <;> simp, add_assoc := fun x y z => by apply K13.ext <;> simp <;> ring
  mul_zero := fun x => by apply K13.ext <;> simp, add_comm := fun x y => by apply K13.ext <;> simp <;> ring
  one_mul := fun x => by apply K13.ext <;> simp
  mul_one := fun x => by apply K13.ext <;> simp
  mul_assoc := fun x y z => by apply K13.ext <;> simp <;> ring
  mul_comm := fun x y => by apply K13.ext <;> simp <;> ring
  left_distrib := fun x y z => by apply K13.ext <;> simp <;> ring
  right_distrib := fun x y z => by apply K13.ext <;> simp <;> ring
  sub_eq_add_neg := fun x y => by apply K13.ext <;> simp [sub_eq_add_neg]
  neg_add_cancel := fun x => by apply K13.ext <;> simp
  natCast_zero := by apply K13.ext <;> simp
  natCast_succ := fun n => by apply K13.ext <;> simp
  intCast_ofNat := fun n => by apply K13.ext <;> simp
  intCast_negSucc := fun n => by apply K13.ext <;> simp [Int.negSucc_eq]
  ratCast_def := fun q => by
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    change (⟨q, 0⟩ : K13) = ⟨(q.num : ℚ), 0⟩ * (⟨(q.den : ℚ), 0⟩)⁻¹
    apply K13.ext
    · simp only [mul_a, inv_a, inv_b, normK]
      field_simp [hd] at hq ⊢
      rw [hq]; ring
    · simp only [mul_b, inv_a, inv_b, normK]
      ring
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := fun x hx => by
    have hn : normK x ≠ 0 := normK_ne_zero hx
    apply K13.ext
    · simp only [mul_a, inv_a, inv_b, one_a]
      field_simp [hn]
      simp only [normK]; ring
    · simp only [mul_b, inv_a, inv_b, one_b]
      field_simp [hn]
      ring
  inv_zero := by apply K13.ext <;> simp [normK]
}

/-- Canonical ring embedding `OK13 →+* K13`. -/
def ofOK : OK13 →+* K13 where
  toFun x := ⟨(x.a : ℚ), (x.b : ℚ)⟩
  map_one' := by apply K13.ext <;> simp
  map_mul' x y := by apply K13.ext <;> simp
  map_zero' := by apply K13.ext <;> simp
  map_add' x y := by apply K13.ext <;> simp

instance : Coe OK13 K13 := ⟨ofOK⟩

@[simp] theorem ofOK_a (x : OK13) : (ofOK x).a = (x.a : ℚ) := rfl
@[simp] theorem ofOK_b (x : OK13) : (ofOK x).b = (x.b : ℚ) := rfl

theorem ofOK_injective : Function.Injective ofOK := by
  intro x y h
  apply OK13.ext
  · exact Int.cast_injective (congrArg K13.a h)
  · exact Int.cast_injective (congrArg K13.b h)

@[simp] theorem ofOK_eq_zero_iff (x : OK13) : ofOK x = 0 ↔ x = 0 :=
  ⟨fun h => ofOK_injective (h.trans ofOK.map_zero.symm), fun h => by rw [h, map_zero]⟩

@[simp] theorem normK_ofOK (x : OK13) : normK (ofOK x) = (OK13.norm x : ℚ) := by
  simp only [normK, ofOK_a, ofOK_b, OK13.norm]; push_cast; ring

/-- The Galois involution `σ : K13 ≃+* K13` extending `OK13.conj`. -/
def sigma : K13 ≃+* K13 where
  toFun x := ⟨x.a + x.b, -x.b⟩
  invFun x := ⟨x.a + x.b, -x.b⟩
  left_inv x := by apply K13.ext <;> simp
  right_inv x := by apply K13.ext <;> simp
  map_mul' x y := by apply K13.ext <;> simp <;> ring
  map_add' x y := by apply K13.ext <;> simp <;> ring

@[simp] theorem sigma_apply (x : K13) : sigma x = ⟨x.a + x.b, -x.b⟩ := rfl
@[simp] theorem sigma_sigma (x : K13) : sigma (sigma x) = x := sigma.symm_apply_apply x

theorem sigma_ofOK (x : OK13) : sigma (ofOK x) = ofOK (OK13.conj x) := by
  apply K13.ext <;> simp

theorem mul_sigma (x : K13) : x * sigma x = (normK x : K13) := by
  apply K13.ext <;> simp [normK] <;> ring

theorem sigma_eps13 : sigma (ofOK OK13.eps13) = -(ofOK OK13.eps13)⁻¹ := by
  have h : ofOK OK13.eps13 * ofOK OK13.eps13Inv = 1 := by
    rw [← map_mul, OK13.eps13_mul_inv, map_one]
  have hinv : (ofOK OK13.eps13)⁻¹ = ofOK OK13.eps13Inv :=
    inv_eq_of_mul_eq_one_right h
  rw [sigma_ofOK, OK13.conj_eps13, map_neg, hinv]

theorem ofOK_numer_eq_denom_mul (x : K13) :
    ofOK (numer x) = ofOK (denom x : OK13) * x := by
  have ha : (x.a.num : ℚ) = x.a * (x.a.den : ℚ) := by
    have := Rat.num_div_den x.a
    have hd : (x.a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.a.den_nz
    field_simp [hd] at this ⊢; linarith
  have hb : (x.b.num : ℚ) = x.b * (x.b.den : ℚ) := by
    have := Rat.num_div_den x.b
    have hd : (x.b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.b.den_nz
    field_simp [hd] at this ⊢; linarith
  apply K13.ext
  · simp only [ofOK_a, numer, denom, mul_a, ofOK_b, OK13.natCast_a, OK13.natCast_b]
    push_cast; rw [ha]; ring
  · simp only [ofOK_b, numer, denom, mul_b, ofOK_a, OK13.natCast_a, OK13.natCast_b]
    push_cast; rw [hb]; ring

theorem eq_numer_div_denom (x : K13) :
    x = ofOK (numer x) / ofOK (denom x : OK13) := by
  have hd : ofOK (denom x : OK13) ≠ 0 := by
    rw [ne_eq, ofOK_eq_zero_iff]
    exact denom_ok_ne_zero x
  rw [ofOK_numer_eq_denom_mul, mul_div_cancel_left₀ _ hd]

theorem numer_ne_zero_iff (x : K13) : numer x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro hn hx
    rw [hx] at hn
    exact hn rfl
  · intro hx hn
    apply hx
    rw [eq_numer_div_denom x, hn, map_zero, zero_div]

instance : Algebra OK13 K13 := ofOK.toAlgebra

theorem algebraMap_OK13_eq : algebraMap OK13 K13 = ofOK := rfl

instance : IsFractionRing OK13 K13 where
  map_units s := by
    change IsUnit (ofOK (s : OK13))
    refine isUnit_iff_ne_zero.mpr ?_
    rw [ne_eq, ofOK_eq_zero_iff]
    exact mem_nonZeroDivisors_iff_ne_zero.mp s.2
  surj x := by
    refine ⟨(numer x, ⟨(denom x : OK13), mem_nonZeroDivisors_iff_ne_zero.mpr (denom_ok_ne_zero x)⟩), ?_⟩
    change x * ofOK (denom x : OK13) = ofOK (numer x)
    rw [mul_comm, ← ofOK_numer_eq_denom_mul]
  exists_of_eq {x y} h := by
    refine ⟨1, ?_⟩
    simpa using ofOK_injective h

end K13

/-! ## 3. `OK13` is a `EuclideanDomain` (hence `PrincipalIdealRing` and `UniqueFactorizationMonoid`) -/

namespace OK13

private lemma abs_normK_le_thirteen_sixteenths {u v : ℚ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) :
    |K13.normK ⟨u, v⟩| ≤ 13 / 16 := by
  have hu1 : -(1 / 2 : ℚ) ≤ u ∧ u ≤ 1 / 2 := abs_le.mp hu
  have hv1 : -(1 / 2 : ℚ) ≤ v ∧ v ≤ 1 / 2 := abs_le.mp hv
  have huv : (u + v / 2) ^ 2 ≤ 9 / 16 := by nlinarith
  have hv2 : v ^ 2 ≤ 1 / 4 := by nlinarith
  have hident : K13.normK ⟨u, v⟩ = (u + v / 2) ^ 2 - (13 / 4) * v ^ 2 := by
    simp only [K13.normK]; ring
  rw [abs_le, hident]
  constructor <;> nlinarith

/-- Euclidean quotient on `OK13`: nearest lattice point to `x / y` in `K13`. -/
def euclQuot (x y : OK13) : OK13 :=
  if y = 0 then 0
  else
    let q := K13.ofOK x / K13.ofOK y
    ⟨round q.a, round q.b⟩

/-- Euclidean remainder `x - y * euclQuot x y` on `OK13`. -/
def euclRem (x y : OK13) : OK13 := x - y * euclQuot x y

theorem euclQuot_zero (x : OK13) : euclQuot x 0 = 0 := by simp [euclQuot]

theorem euclQuot_mul_add_rem (x y : OK13) : y * euclQuot x y + euclRem x y = x := by
  simp [euclRem]

theorem norm_euclRem_lt (x : OK13) {y : OK13} (hy : y ≠ 0) :
    (norm (euclRem x y)).natAbs < (norm y).natAbs := by
  have hyK : K13.ofOK y ≠ 0 := by rwa [ne_eq, K13.ofOK_eq_zero_iff]
  let q : K13 := K13.ofOK x / K13.ofOK y
  let r : K13 := ⟨q.a - (round q.a : ℚ), q.b - (round q.b : ℚ)⟩
  have hremK : K13.ofOK (euclRem x y) = K13.ofOK y * r := by
    have hq : K13.ofOK (euclQuot x y) = ⟨(round q.a : ℚ), (round q.b : ℚ)⟩ := by
      simp [euclQuot, hy, q]; rfl
    have h1 : K13.ofOK (euclRem x y) = K13.ofOK x - K13.ofOK y * K13.ofOK (euclQuot x y) := by
      simp [euclRem]
    rw [h1, hq]
    have hmul : K13.ofOK y * q = K13.ofOK x := mul_div_cancel₀ _ hyK
    have hr : r = q - ⟨(round q.a : ℚ), (round q.b : ℚ)⟩ := by apply K13.ext <;> simp [r]
    rw [hr, mul_sub, hmul]
  have hnorm : (norm (euclRem x y) : ℚ) = (norm y : ℚ) * K13.normK r := by
    rw [← K13.normK_ofOK, hremK, K13.normK_mul, K13.normK_ofOK]
  have hr_bd : |K13.normK r| ≤ 13 / 16 :=
    abs_normK_le_thirteen_sixteenths (abs_sub_round q.a) (abs_sub_round q.b)
  have hny_pos : (0 : ℚ) < |(norm y : ℚ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (norm_ne_zero_of_ne_zero hy))
  have hlt_q : |(norm (euclRem x y) : ℚ)| < |(norm y : ℚ)| := by
    rw [hnorm, abs_mul]
    nlinarith
  have hcast : ∀ z : ℤ, |(z : ℚ)| = (z.natAbs : ℚ) := fun z => by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcast, hcast] at hlt_q
  exact_mod_cast hlt_q

instance : EuclideanDomain OK13 where
  quotient := euclQuot
  quotient_zero := euclQuot_zero
  remainder := euclRem
  quotient_mul_add_remainder_eq := euclQuot_mul_add_rem
  r := fun x y => (norm x).natAbs < (norm y).natAbs
  r_wellFounded := InvImage.wf (fun x => (norm x).natAbs) wellFounded_lt
  remainder_lt := fun a {_} hb => norm_euclRem_lt a hb
  mul_left_not_lt := fun a {b} hb => by
    show ¬ (norm (a * b)).natAbs < (norm a).natAbs
    rw [norm_mul, Int.natAbs_mul]
    have hb_pos : 1 ≤ (norm b).natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (norm_ne_zero_of_ne_zero hb))
    have hle : (norm a).natAbs ≤ (norm a).natAbs * (norm b).natAbs :=
      Nat.le_mul_of_pos_right _ hb_pos
    omega

-- Confirming automatic PID and UFD instances from `EuclideanDomain OK13`:
example : IsPrincipalIdealRing OK13 := inferInstance
example : UniqueFactorizationMonoid OK13 := inferInstance

/-- `√13 = ⟨-1, 2⟩` is prime in `OK13`. -/
theorem prime_sqrt13 : Prime sqrt13 := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · rw [isUnit_iff_norm_eq_pm_one, norm_sqrt13]; omega
  · intro x y hxy
    have hnorm : (norm x).natAbs * (norm y).natAbs = 13 := by
      have h1 : norm x * norm y = -13 := by rw [← norm_mul, ← hxy, norm_sqrt13]
      have h2 := congrArg Int.natAbs h1
      simpa [Int.natAbs_mul] using h2
    have h13 : Nat.Prime 13 := by decide
    have hdiv : (norm x).natAbs ∣ 13 := ⟨(norm y).natAbs, hnorm.symm⟩
    rcases h13.eq_one_or_self_of_dvd _ hdiv with hx1 | hx13
    · exact Or.inl ((isUnit_iff_norm_natAbs_eq_one x).mpr hx1)
    · have hy1 : (norm y).natAbs = 1 := by rw [hx13] at hnorm; omega
      exact Or.inr ((isUnit_iff_norm_natAbs_eq_one y).mpr hy1)

/-! ## 4. Real Embeddings & Full Unit Group Classification `OK13ˣ = {± ε₁₃^k}` -/

/-- The principal real embedding `OK13 →+* ℝ` sending `w ↦ (1 + √13)/2`. -/
noncomputable def embedReal : OK13 →+* ℝ where
  toFun x := (x.a : ℝ) + (x.b : ℝ) * ((1 + Real.sqrt 13) / 2)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [mk_add_a, mk_add_b, Int.cast_add]; ring
  map_mul' x y := by
    have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    simp only [mul_a, mul_b, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -((x.b : ℝ) * (y.b : ℝ) / 4) * h13

/-- The conjugate real embedding `OK13 →+* ℝ` sending `w ↦ (1 - √13)/2`. -/
noncomputable def embedConj : OK13 →+* ℝ := embedReal.comp conj.toRingHom

theorem embedConj_apply (x : OK13) :
    embedConj x = (x.a : ℝ) + (x.b : ℝ) * ((1 - Real.sqrt 13) / 2) := by
  change embedReal (conj x) = _
  simp only [embedReal, conj_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_add,
    Int.cast_neg]
  ring

theorem embedReal_mul_embedConj (x : OK13) : embedReal x * embedConj x = (norm x : ℝ) := by
  have h : embedReal (x * conj x) = embedReal (norm x : OK13) := congrArg embedReal (mul_conj x)
  rw [map_mul, map_intCast] at h
  exact h

theorem embedReal_sub_embedConj (x : OK13) : embedReal x - embedConj x = (x.b : ℝ) * Real.sqrt 13 := by
  simp only [embedReal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, embedConj_apply]
  ring

private lemma three_lt_sqrt13 : (3 : ℝ) < Real.sqrt 13 := by
  have h : (3 : ℝ) ^ 2 < Real.sqrt 13 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 13]

private lemma sqrt13_lt_four : Real.sqrt 13 < (4 : ℝ) := by
  have h : Real.sqrt 13 ^ 2 < (4 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 13]

theorem embedReal_eps13 : embedReal eps13 = (3 + Real.sqrt 13) / 2 := by
  simp only [embedReal, eps13, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_one]
  ring

theorem one_lt_embedReal_eps13 : (1 : ℝ) < embedReal eps13 := by
  rw [embedReal_eps13]
  linarith [three_lt_sqrt13]

theorem embedReal_unit_zpow (u : OK13ˣ) (k : ℤ) :
    embedReal ((u ^ k : OK13ˣ) : OK13) = (embedReal (u : OK13)) ^ k := by
  have h : Units.map (embedReal : OK13 →* ℝ) (u ^ k) = (Units.map (embedReal : OK13 →* ℝ) u) ^ k :=
    map_zpow (Units.map (embedReal : OK13 →* ℝ)) u k
  have hval := congrArg Units.val h
  simpa only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_zpow_eq_zpow_val] using hval

/-- No unit of `OK13` has principal real embedding strictly between `1` and `ε₁₃ = (3 + √13)/2`. -/
theorem eq_one_of_isUnit_of_embedReal_bounds {v : OK13} (hv : IsUnit v)
    (h1 : 1 ≤ embedReal v) (h2 : embedReal v < embedReal eps13) : v = 1 := by
  have hsqrt3 : (3 : ℝ) < Real.sqrt 13 := three_lt_sqrt13
  have hsqrt4 : Real.sqrt 13 < 4 := sqrt13_lt_four
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 13 := by linarith
  have hnorm : norm v = 1 ∨ norm v = -1 := (isUnit_iff_norm_eq_pm_one v).mp hv
  have hprod : embedReal v * embedConj v = 1 ∨ embedReal v * embedConj v = -1 := by
    rw [embedReal_mul_embedConj]
    rcases hnorm with h | h <;> simp [h]
  have hr'_le : embedConj v ≤ 1 := by
    rcases hprod with h | h <;> nlinarith
  have hr'_ge : -1 ≤ embedConj v := by
    rcases hprod with h | h <;> nlinarith
  have hdiff : (v.b : ℝ) * Real.sqrt 13 = embedReal v - embedConj v :=
    (embedReal_sub_embedConj v).symm
  have hb_nonneg_r : (0 : ℝ) ≤ (v.b : ℝ) := by
    have : 0 ≤ (v.b : ℝ) * Real.sqrt 13 := by linarith
    nlinarith
  have hb_lt_two_r : (v.b : ℝ) < 2 := by
    have hlt : (v.b : ℝ) * Real.sqrt 13 < 2 * Real.sqrt 13 := by
      rw [embedReal_eps13] at h2
      linarith
    nlinarith
  have hb_ge : 0 ≤ v.b := by exact_mod_cast hb_nonneg_r
  have hb_lt : v.b < 2 := by exact_mod_cast hb_lt_two_r
  have hb_cases : v.b = 0 ∨ v.b = 1 := by omega
  rcases hb_cases with hb0 | hb1
  · have ha_sq : v.a ^ 2 = 1 := by
      rcases hnorm with h | h <;> simp only [norm, hb0] at h <;> nlinarith
    have ha_cases : v.a = 1 ∨ v.a = -1 := sq_eq_one_iff.mp ha_sq
    rcases ha_cases with ha1 | ham1
    · apply OK13.ext <;> simp [ha1, hb0]
    · exfalso
      have hv_val : embedReal v = -1 := by
        simp [embedReal, ham1, hb0]
      linarith
  · exfalso
    rcases hnorm with h | h
    · have ha : v.a ^ 2 + v.a = 4 := by simp only [norm, hb1] at h; linarith
      have : v.a ≤ -3 ∨ v.a = -2 ∨ v.a = -1 ∨ v.a = 0 ∨ v.a = 1 ∨ 2 ≤ v.a := by omega
      rcases this with h' | h' | h' | h' | h' | h' <;> nlinarith
    · have ha : (v.a + 2) * (v.a - 1) = 0 := by simp only [norm, hb1] at h; nlinarith
      rcases mul_eq_zero.mp ha with h1' | h2'
      · have ham2 : v.a = -2 := by linarith
        have hv_val : embedReal v = (-3 + Real.sqrt 13) / 2 := by
          simp only [embedReal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ham2, hb1]
          push_cast; ring
        linarith
      · have ha1 : v.a = 1 := by linarith
        have hv_val : embedReal v = (3 + Real.sqrt 13) / 2 := by
          simp only [embedReal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ha1, hb1]
          push_cast; ring
        rw [embedReal_eps13] at h2
        linarith

private lemma exists_zpow_le_lt_zpow {E r : ℝ} (hE : 1 < E) (hr : 0 < r) :
    ∃ k : ℤ, E ^ k ≤ r ∧ r < E ^ (k + 1) := by
  have hE_pos : 0 < E := by linarith
  by_cases hr1 : 1 ≤ r
  · have hex : ∃ n : ℕ, r < E ^ n := pow_unbounded_of_one_lt r hE
    classical
    let m := Nat.find hex
    have hm : r < E ^ m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hm
      linarith
    have hprev : ¬ r < E ^ (m - 1) := Nat.find_min hex (by omega)
    refine ⟨(m - 1 : ℕ), ?_, ?_⟩
    · rw [zpow_natCast]; linarith
    · have hsucc : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
      rw [hsucc, zpow_natCast]; exact hm
  · push Not at hr1
    have hinv_gt : 1 < r⁻¹ := (one_lt_inv₀ hr).mpr hr1
    have hex : ∃ n : ℕ, r⁻¹ < E ^ n := pow_unbounded_of_one_lt r⁻¹ hE
    classical
    let m := Nat.find hex
    have hm : r⁻¹ < E ^ m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hm
      linarith
    have hprev : E ^ (m - 1) ≤ r⁻¹ := le_of_not_gt (Nat.find_min hex (by omega))
    by_cases heq : E ^ (m - 1) = r⁻¹
    · refine ⟨-((m - 1 : ℕ) : ℤ), ?_, ?_⟩
      · rw [zpow_neg, zpow_natCast, heq, inv_inv]
      · rw [zpow_add_one₀ hE_pos.ne', zpow_neg, zpow_natCast, heq, inv_inv]
        nlinarith
    · have hlt : E ^ (m - 1) < r⁻¹ := lt_of_le_of_ne hprev heq
      refine ⟨-(m : ℤ), ?_, ?_⟩
      · rw [zpow_neg, zpow_natCast]
        have : (E ^ m)⁻¹ < (r⁻¹)⁻¹ := (inv_lt_inv₀ (pow_pos hE_pos m) (inv_pos.mpr hr)).mpr hm
        rw [inv_inv] at this
        exact this.le
      · have hsucc : -(m : ℤ) + 1 = -((m - 1 : ℕ) : ℤ) := by omega
        rw [hsucc, zpow_neg, zpow_natCast]
        have : (r⁻¹)⁻¹ < (E ^ (m - 1))⁻¹ :=
          (inv_lt_inv₀ (inv_pos.mpr hr) (pow_pos hE_pos (m - 1))).mpr hlt
        rwa [inv_inv] at this

/-- Every unit `u ∈ OK13ˣ` has the form `± ε₁₃^k` for some `k : ℤ`. -/
theorem unit_eq_pm_eps13Unit_zpow (u : OK13ˣ) :
    ∃ k : ℤ, u = eps13Unit ^ k ∨ u = -(eps13Unit ^ k) := by
  have hne : embedReal (u : OK13) ≠ 0 := by
    intro h0
    have hprod := embedReal_mul_embedConj (u : OK13)
    rw [h0, zero_mul] at hprod
    have hnz : (norm (u : OK13) : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (norm_ne_zero_of_ne_zero u.ne_zero)
    exact hnz hprod.symm
  have hpos_case : ∀ w : OK13ˣ, 0 < embedReal (w : OK13) → ∃ k : ℤ, w = eps13Unit ^ k := by
    intro w hw
    obtain ⟨k, hle, hlt⟩ := exists_zpow_le_lt_zpow one_lt_embedReal_eps13 hw
    refine ⟨k, ?_⟩
    let v : OK13ˣ := w * (eps13Unit ^ k)⁻¹
    have hv_val : embedReal (v : OK13) = embedReal (w : OK13) * (embedReal eps13) ^ (-k) := by
      have : (v : OK13) = (w : OK13) * ((eps13Unit ^ (-k) : OK13ˣ) : OK13) := by
        simp [v, zpow_neg]
      rw [this, map_mul, embedReal_unit_zpow, coe_eps13Unit]
    have hE_pos : 0 < embedReal eps13 := by linarith [one_lt_embedReal_eps13]
    have hEk_pos : 0 < (embedReal eps13) ^ k := zpow_pos hE_pos k
    have hv1 : 1 ≤ embedReal (v : OK13) := by
      rw [hv_val, zpow_neg, ← div_eq_mul_inv, one_le_div hEk_pos]
      exact hle
    have hv2 : embedReal (v : OK13) < embedReal eps13 := by
      rw [hv_val, zpow_neg, ← div_eq_mul_inv, div_lt_iff₀ hEk_pos, mul_comm,
        ← zpow_add_one₀ hE_pos.ne']
      exact hlt
    have hv_eq_one : (v : OK13) = 1 := eq_one_of_isUnit_of_embedReal_bounds v.isUnit hv1 hv2
    have hv_u : v = 1 := Units.ext hv_eq_one
    exact eq_of_mul_inv_eq_one hv_u
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hpos' : 0 < embedReal ((-u : OK13ˣ) : OK13) := by
      simp only [Units.val_neg, map_neg]; linarith
    obtain ⟨k, hk⟩ := hpos_case (-u) hpos'
    refine ⟨k, Or.inr ?_⟩
    rw [← neg_neg u, hk]
  · obtain ⟨k, hk⟩ := hpos_case u hpos
    exact ⟨k, Or.inl hk⟩

end OK13

/-! ## 5. Prime Valuations on `K13` and the Anti-Invariant `{13}`-Unit / `7`-Selmer Theorem -/

namespace OK13

theorem finiteMultiplicity_of_ne_zero {p a : OK13} (hpu : ¬IsUnit p) (ha : a ≠ 0) :
    FiniteMultiplicity p a := by
  by_cases hp0 : p = 0
  · subst hp0
    exact ⟨0, by simpa using ha⟩
  · have hp2 : 2 ≤ (norm p).natAbs := norm_natAbs_ge_two_of_ne_zero_of_not_isUnit hp0 hpu
    refine ⟨(norm a).natAbs, ?_⟩
    intro hdvd
    rcases hdvd with ⟨c, hc⟩
    have hnorm : (norm p).natAbs ^ ((norm a).natAbs + 1) * (norm c).natAbs = (norm a).natAbs := by
      have h1 := congrArg (fun z => (norm z).natAbs) hc
      simp only [norm_mul, norm_pow, Int.natAbs_mul, Int.natAbs_pow] at h1
      exact h1.symm
    have hc_ne : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      exact ha hc
    have hc1 : 1 ≤ (norm c).natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (norm_ne_zero_of_ne_zero hc_ne))
    have hpow : (norm a).natAbs < 2 ^ ((norm a).natAbs + 1) :=
      lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
    have hpow2 : 2 ^ ((norm a).natAbs + 1) ≤ (norm p).natAbs ^ ((norm a).natAbs + 1) :=
      Nat.pow_le_pow_left hp2 _
    have hmul : (norm p).natAbs ^ ((norm a).natAbs + 1) ≤
        (norm p).natAbs ^ ((norm a).natAbs + 1) * (norm c).natAbs :=
      Nat.le_mul_of_pos_right _ hc1
    omega

theorem multiplicity_conj (p a : OK13) : multiplicity p (conj a) = multiplicity (conj p) a := by
  have hdvd : ∀ n : ℕ, p ^ n ∣ conj a ↔ (conj p) ^ n ∣ a := by
    intro n
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨conj c, ?_⟩
      have := congrArg conj hc
      simpa [map_mul, map_pow] using this
    · rintro ⟨c, hc⟩
      refine ⟨conj c, ?_⟩
      have := congrArg conj hc
      simpa [map_mul, map_pow] using this
  have hfin : FiniteMultiplicity p (conj a) ↔ FiniteMultiplicity (conj p) a := by
    simp only [FiniteMultiplicity, hdvd]
  by_cases hf : FiniteMultiplicity p (conj a)
  · have hf' : FiniteMultiplicity (conj p) a := hfin.mp hf
    exact (hf.multiplicity_eq_iff).mpr
      ⟨(hdvd _).mpr (pow_multiplicity_dvd _ _),
       mt (hdvd _).mp (hf'.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _))⟩
  · have hf' : ¬FiniteMultiplicity (conj p) a := mt hfin.mpr hf
    rw [multiplicity_eq_zero_of_not_finiteMultiplicity hf,
        multiplicity_eq_zero_of_not_finiteMultiplicity hf']

theorem multiplicity_of_associated {p q : OK13} (h : Associated p q) (a : OK13) :
    multiplicity p a = multiplicity q a := by
  rcases h with ⟨u, rfl⟩
  have hdvd : ∀ n : ℕ, p ^ n ∣ a ↔ (p * (u : OK13)) ^ n ∣ a := by
    intro n
    rw [mul_pow, ← Units.val_pow_eq_pow_val]
    exact Units.mul_right_dvd.symm
  have hfin : FiniteMultiplicity p a ↔ FiniteMultiplicity (p * (u : OK13)) a := by
    simp only [FiniteMultiplicity, hdvd]
  by_cases hf : FiniteMultiplicity p a
  · have hf' : FiniteMultiplicity (p * (u : OK13)) a := hfin.mp hf
    exact (hf.multiplicity_eq_iff).mpr
      ⟨(hdvd _).mpr (pow_multiplicity_dvd _ _),
       mt (hdvd _).mp (hf'.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _))⟩
  · have hf' : ¬FiniteMultiplicity (p * (u : OK13)) a := mt hfin.mpr hf
    rw [multiplicity_eq_zero_of_not_finiteMultiplicity hf,
        multiplicity_eq_zero_of_not_finiteMultiplicity hf']

/-- In `OK13`, if every prime divides `c ≠ 0` with multiplicity divisible by `m`, then `c = u * d^m`. -/
theorem exists_unit_mul_pow_of_dvd_multiplicity (m : ℕ) (hm : 0 < m) :
    ∀ c : OK13, c ≠ 0 → (∀ π : OK13, Prime π → m ∣ multiplicity π c) →
      ∃ (u : OK13ˣ) (d : OK13), c = (u : OK13) * d ^ m := by
  intro c
  suffices h : ∀ n : ℕ, ∀ c : OK13, (norm c).natAbs = n → c ≠ 0 →
      (∀ π : OK13, Prime π → m ∣ multiplicity π c) →
      ∃ (u : OK13ˣ) (d : OK13), c = (u : OK13) * d ^ m from
    fun hc hmul => h (norm c).natAbs c rfl hc hmul
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hn hc hmul
    by_cases hu : IsUnit c
    · rcases hu with ⟨u, rfl⟩
      exact ⟨u, 1, by simp⟩
    · obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hc
      have hπ_prime : Prime π := irreducible_iff_prime.mp hπ_irr
      have hfin : FiniteMultiplicity π c :=
        finiteMultiplicity_of_ne_zero hπ_prime.not_isUnit hc
      have hge1 : 1 ≤ multiplicity π c := by
        have hlt : 0 < multiplicity π c := by
          by_contra h0
          have h0' : multiplicity π c = 0 := by omega
          have hnot : ¬ π ^ (0 + 1) ∣ c := by
            rw [← h0']
            exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
          rw [pow_one] at hnot
          exact hnot hπ_dvd
        omega
      have hmdvd : m ∣ multiplicity π c := hmul π hπ_prime
      have hgem : m ≤ multiplicity π c := Nat.le_of_dvd (by omega) hmdvd
      have hpow_dvd : π ^ m ∣ c :=
        dvd_trans (pow_dvd_pow π hgem) (pow_multiplicity_dvd π c)
      rcases hpow_dvd with ⟨c', hc'⟩
      have hc'_ne : c' ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hc'
        exact hc hc'
      have hπ2 : 2 ≤ (norm π).natAbs :=
        norm_natAbs_ge_two_of_ne_zero_of_not_isUnit hπ_prime.ne_zero hπ_prime.not_isUnit
      have hπm2 : 2 ≤ (norm π).natAbs ^ m := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
          _ ≤ (norm π).natAbs ^ m := Nat.pow_le_pow_left hπ2 m
      have hnorm_c : (norm π).natAbs ^ m * (norm c').natAbs = n := by
        rw [← hn, hc', norm_mul, norm_pow, Int.natAbs_mul, Int.natAbs_pow]
      have hc'_pos : 0 < (norm c').natAbs :=
        Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (norm_ne_zero_of_ne_zero hc'_ne))
      have hlt_n : (norm c').natAbs < n := by nlinarith
      have hmul' : ∀ q : OK13, Prime q → m ∣ multiplicity q c' := by
        intro q hq
        have hfin_c : FiniteMultiplicity q (π ^ m * c') := by
          rw [← hc']
          exact finiteMultiplicity_of_ne_zero hq.not_isUnit hc
        have h1 : multiplicity q c = m * multiplicity q π + multiplicity q c' := by
          rw [hc', multiplicity_mul hq hfin_c, multiplicity_pow hq]
        have htot : m ∣ multiplicity q c := hmul q hq
        rw [h1] at htot
        exact (Nat.dvd_add_right (dvd_mul_right m _)).mp htot
      obtain ⟨u, d', hd'⟩ := ih (norm c').natAbs hlt_n c' rfl hc'_ne hmul'
      refine ⟨u, π * d', ?_⟩
      rw [hc', hd', mul_pow]
      ring

end OK13

namespace K13

/-- The `π`-adic valuation on `K13` for a prime element `π : OK13`, computed via the canonical
integral fraction representation `x = numer x / denom x`. -/
noncomputable def valAt (π : OK13) (x : K13) : ℤ :=
  (multiplicity π (numer x) : ℤ) - (multiplicity π (denom x : OK13) : ℤ)

theorem valAt_eq_of_eq_div {π a b : OK13} (hπ : Prime π) (ha : a ≠ 0) (hb : b ≠ 0) {x : K13}
    (hx : x = ofOK a / ofOK b) :
    valAt π x = (multiplicity π a : ℤ) - (multiplicity π b : ℤ) := by
  have hx_ne : x ≠ 0 := by
    rw [hx]
    exact div_ne_zero (by rwa [ne_eq, ofOK_eq_zero_iff]) (by rwa [ne_eq, ofOK_eq_zero_iff])
  have hnum_ne : numer x ≠ 0 := (numer_ne_zero_iff x).mpr hx_ne
  have hden_ne : (denom x : OK13) ≠ 0 := by
    intro h
    have h0 : (denom x : ℤ) = 0 := congrArg OK13.a h
    exact denom_ne_zero x (by exact_mod_cast h0)
  have hcross : numer x * b = a * (denom x : OK13) := by
    apply ofOK_injective
    rw [map_mul, map_mul, ofOK_numer_eq_denom_mul x, hx]
    have hbK : ofOK b ≠ 0 := by rwa [ne_eq, ofOK_eq_zero_iff]
    field_simp [hbK]
  have hfin1 : FiniteMultiplicity π (numer x * b) :=
    OK13.finiteMultiplicity_of_ne_zero hπ.not_isUnit (mul_ne_zero hnum_ne hb)
  have hfin2 : FiniteMultiplicity π (a * (denom x : OK13)) :=
    OK13.finiteMultiplicity_of_ne_zero hπ.not_isUnit (mul_ne_zero ha hden_ne)
  have hmul : multiplicity π (numer x) + multiplicity π b =
      multiplicity π a + multiplicity π (denom x : OK13) := by
    rw [← multiplicity_mul hπ hfin1, ← multiplicity_mul hπ hfin2, hcross]
  unfold valAt
  omega

theorem valAt_ofOK {π a : OK13} (hπ : Prime π) (ha : a ≠ 0) :
    valAt π (ofOK a) = (multiplicity π a : ℤ) := by
  have h := valAt_eq_of_eq_div hπ ha one_ne_zero (x := ofOK a) (by simp)
  have h1 : multiplicity π (1 : OK13) = 0 := by
    unfold multiplicity
    rw [emultiplicity_of_one_right hπ.not_isUnit]
    rfl
  rw [h, h1, Nat.cast_zero, sub_zero]

theorem valAt_mul {π : OK13} (hπ : Prime π) {x y : K13} (hx : x ≠ 0) (hy : y ≠ 0) :
    valAt π (x * y) = valAt π x + valAt π y := by
  have hnx : numer x ≠ 0 := (numer_ne_zero_iff x).mpr hx
  have hny : numer y ≠ 0 := (numer_ne_zero_iff y).mpr hy
  have hdx : (denom x : OK13) ≠ 0 := denom_ok_ne_zero x
  have hdy : (denom y : OK13) ≠ 0 := denom_ok_ne_zero y
  have hxy : x * y = ofOK (numer x * numer y) / ofOK ((denom x : OK13) * (denom y : OK13)) := by
    rw [map_mul, map_mul, ← div_mul_div_comm, ← eq_numer_div_denom x, ← eq_numer_div_denom y]
  rw [valAt_eq_of_eq_div hπ (mul_ne_zero hnx hny) (mul_ne_zero hdx hdy) hxy]
  have hf1 : FiniteMultiplicity π (numer x * numer y) :=
    OK13.finiteMultiplicity_of_ne_zero hπ.not_isUnit (mul_ne_zero hnx hny)
  have hf2 : FiniteMultiplicity π ((denom x : OK13) * (denom y : OK13)) :=
    OK13.finiteMultiplicity_of_ne_zero hπ.not_isUnit (mul_ne_zero hdx hdy)
  rw [multiplicity_mul hπ hf1, multiplicity_mul hπ hf2]
  unfold valAt
  push_cast
  ring

theorem valAt_pow {π : OK13} (hπ : Prime π) {x : K13} (hx : x ≠ 0) (n : ℕ) :
    valAt π (x ^ n) = (n : ℤ) * valAt π x := by
  induction n with
  | zero =>
    have h1 : valAt π (ofOK 1) = (multiplicity π (1 : OK13) : ℤ) := valAt_ofOK hπ one_ne_zero
    have h0 : multiplicity π (1 : OK13) = 0 := by
      unfold multiplicity
      rw [emultiplicity_of_one_right hπ.not_isUnit]
      rfl
    simpa [h0] using h1
  | succ k ih =>
    rw [pow_succ, valAt_mul hπ (pow_ne_zero k hx) hx, ih]
    push_cast; ring

theorem valAt_sigma {π : OK13} (hπ : Prime π) {x : K13} (hx : x ≠ 0) :
    valAt π (sigma x) = valAt (OK13.conj π) x := by
  have hnx : numer x ≠ 0 := (numer_ne_zero_iff x).mpr hx
  have hdx : (denom x : OK13) ≠ 0 := denom_ok_ne_zero x
  have hcn : OK13.conj (numer x) ≠ 0 := fun h => hnx (OK13.conj.injective (h.trans (map_zero _).symm))
  have hcd : OK13.conj (denom x : OK13) ≠ 0 :=
    fun h => hdx (OK13.conj.injective (h.trans (map_zero _).symm))
  have hsig : sigma x = ofOK (OK13.conj (numer x)) / ofOK (OK13.conj (denom x : OK13)) := by
    conv_lhs => rw [eq_numer_div_denom x]
    rw [map_div₀, sigma_ofOK, sigma_ofOK]
  rw [valAt_eq_of_eq_div hπ hcn hcd hsig, OK13.multiplicity_conj, OK13.multiplicity_conj]
  rfl

theorem valAt_of_associated {p q : OK13} (h : Associated p q) (x : K13) :
    valAt p x = valAt q x := by
  unfold valAt
  rw [OK13.multiplicity_of_associated h, OK13.multiplicity_of_associated h]

/-- **Anti-invariant `{13}`-unit / `7`-Selmer target theorem (general `K13ˣ/(K13ˣ)⁷` form)**:
If `x ∈ K13ˣ` satisfies `σ(x) · x ∈ (K13ˣ)⁷` and `7 ∣ v_π(x)` for every prime `π ≁ √13` of `OK13`,
then `x = ε₁₃^k · y⁷` for some `k ∈ Fin 7` and `y ∈ K13ˣ`. -/
theorem selmer7_anti_invariant {x : K13} (hx : x ≠ 0)
    (hanti : ∃ z : K13, z ≠ 0 ∧ sigma x * x = z ^ 7)
    (hval : ∀ π : OK13, Prime π → ¬ Associated π OK13.sqrt13 → (7 : ℤ) ∣ valAt π x) :
    ∃ (k : Fin 7) (y : K13), y ≠ 0 ∧ x = (ofOK OK13.eps13) ^ (k : ℕ) * y ^ 7 := by
  -- Step 1: deduce 7 ∣ valAt sqrt13 x from anti-invariance and conj(sqrt13) = -sqrt13
  have hval_all : ∀ π : OK13, Prime π → (7 : ℤ) ∣ valAt π x := by
    intro π hπ
    by_cases hassoc : Associated π OK13.sqrt13
    · rw [valAt_of_associated hassoc]
      rcases hanti with ⟨z, hz, hzx⟩
      have hsig_ne : sigma x ≠ 0 := fun h => hx (sigma.injective (h.trans (map_zero _).symm))
      have hv1 : valAt OK13.sqrt13 (sigma x * x) = valAt OK13.sqrt13 (z ^ 7) :=
        congrArg (valAt OK13.sqrt13) hzx
      rw [valAt_mul OK13.prime_sqrt13 hsig_ne hx,
        valAt_pow OK13.prime_sqrt13 hz 7,
        valAt_sigma OK13.prime_sqrt13 hx] at hv1
      have hconj_assoc : Associated (OK13.conj OK13.sqrt13) OK13.sqrt13 := by
        rw [OK13.conj_sqrt13]
        exact ⟨-1, by simp⟩
      rw [valAt_of_associated hconj_assoc] at hv1
      simp only [Nat.cast_ofNat] at hv1
      have h2 : (7 : ℤ) ∣ 2 * valAt OK13.sqrt13 x := ⟨valAt OK13.sqrt13 z, by linarith⟩
      have hcop : IsCoprime (7 : ℤ) 2 := ⟨1, -3, by norm_num⟩
      exact hcop.dvd_of_dvd_mul_left h2
    · exact hval π hπ hassoc
  -- Step 2: clear denominators into c = numer x * (denom x)^6 ∈ OK13
  let a : OK13 := numer x
  let b : OK13 := (denom x : OK13)
  have ha : a ≠ 0 := (numer_ne_zero_iff x).mpr hx
  have hb : b ≠ 0 := denom_ok_ne_zero x
  let c : OK13 := a * b ^ 6
  have hc : c ≠ 0 := mul_ne_zero ha (pow_ne_zero 6 hb)
  have hx_cb : x = ofOK c / (ofOK b) ^ 7 := by
    have hbK : ofOK b ≠ 0 := by rwa [ne_eq, ofOK_eq_zero_iff]
    rw [eq_numer_div_denom x]
    change ofOK a / ofOK b = ofOK (a * b ^ 6) / ofOK b ^ 7
    rw [map_mul, map_pow]
    field_simp [hbK]
  have hmul_c : ∀ π : OK13, Prime π → 7 ∣ multiplicity π c := by
    intro π hπ
    have hv_c : valAt π (ofOK c) = (multiplicity π c : ℤ) := valAt_ofOK hπ hc
    have hcb : ofOK c = x * (ofOK b) ^ 7 := by
      have hbK : ofOK b ≠ 0 := by rwa [ne_eq, ofOK_eq_zero_iff]
      rw [hx_cb, div_mul_cancel₀ _ (pow_ne_zero 7 hbK)]
    have h7 : (7 : ℤ) ∣ (multiplicity π c : ℤ) := by
      rw [← hv_c, hcb, valAt_mul hπ hx (pow_ne_zero 7 (by rwa [ne_eq, ofOK_eq_zero_iff])),
        valAt_pow hπ (by rwa [ne_eq, ofOK_eq_zero_iff]) 7]
      exact dvd_add (hval_all π hπ) (dvd_mul_right 7 _)
    exact_mod_cast h7
  -- Step 3: factor c = u * d^7 in OK13
  obtain ⟨u, d, hcd⟩ := OK13.exists_unit_mul_pow_of_dvd_multiplicity 7 (by norm_num) c hc hmul_c
  have hd : d ≠ 0 := by
    rintro rfl
    simp [hcd] at hc
  -- Step 4: use u = ± eps13^m and reduce m modulo 7
  obtain ⟨m, hu⟩ := OK13.unit_eq_pm_eps13Unit_zpow u
  have heps_ne : ofOK OK13.eps13 ≠ 0 := by
    rw [ne_eq, ofOK_eq_zero_iff]; decide
  have hpow_u : ∀ m : ℤ, ofOK ((OK13.eps13Unit ^ m : OK13ˣ) : OK13) = (ofOK OK13.eps13) ^ m := by
    intro m'
    have h := map_zpow (Units.map (ofOK : OK13 →* K13)) OK13.eps13Unit m'
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_zpow_eq_zpow_val,
      OK13.coe_eps13Unit] using congrArg Units.val h
  let q : ℤ := Int.ediv m 7
  let r : ℤ := Int.emod m 7
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg m (by norm_num)
  have hr_lt : r < 7 := Int.emod_lt_of_pos m (by norm_num)
  have hm_eq : m = r + 7 * q := (Int.emod_add_mul_ediv m 7).symm
  let k : Fin 7 := ⟨r.toNat, by omega⟩
  have hk_cast : ((k : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  have heps_m : (ofOK OK13.eps13) ^ m =
      (ofOK OK13.eps13) ^ (k : ℕ) * ((ofOK OK13.eps13) ^ q) ^ 7 := by
    rw [hm_eq, zpow_add₀ heps_ne, ← zpow_natCast, hk_cast, mul_comm (7 : ℤ) q,
      zpow_mul, zpow_ofNat]
  have hdb_ne : ofOK d / ofOK b ≠ 0 :=
    div_ne_zero (by rwa [ne_eq, ofOK_eq_zero_iff]) (by rwa [ne_eq, ofOK_eq_zero_iff])
  have hepsq_ne : (ofOK OK13.eps13) ^ q ≠ 0 := zpow_ne_zero q heps_ne
  rcases hu with rfl | rfl
  · refine ⟨k, (ofOK OK13.eps13) ^ q * (ofOK d / ofOK b), mul_ne_zero hepsq_ne hdb_ne, ?_⟩
    rw [hx_cb, hcd, map_mul, map_pow, hpow_u, heps_m, mul_pow, div_pow]
    ring
  · refine ⟨k, -((ofOK OK13.eps13) ^ q * (ofOK d / ofOK b)), neg_ne_zero.mpr (mul_ne_zero hepsq_ne hdb_ne), ?_⟩
    rw [hx_cb, hcd, Units.val_neg, map_mul, map_neg, map_pow, hpow_u, heps_m]
    have hneg7 : ∀ t : K13, (-t) ^ 7 = -(t ^ 7) := fun t => by ring
    rw [hneg7, mul_pow, div_pow]
    ring

/-- Special case of `selmer7_anti_invariant` when `σ(x) · x = 1`. -/
theorem selmer7_anti_invariant_eq_one {x : K13} (hx : x ≠ 0)
    (hanti : sigma x * x = 1)
    (hval : ∀ π : OK13, Prime π → ¬ Associated π OK13.sqrt13 → (7 : ℤ) ∣ valAt π x) :
    ∃ (k : Fin 7) (y : K13), y ≠ 0 ∧ x = (ofOK OK13.eps13) ^ (k : ℕ) * y ^ 7 :=
  selmer7_anti_invariant hx ⟨1, one_ne_zero, by simpa using hanti⟩ hval

end K13

/-! ## 6. Minkowski Degree-14 Discriminant Lower Bound -/

/-- For any degree-14 number field `L`, the Minkowski bound gives `|discr L| > 5.5 × 10⁸`. -/
theorem minkowski_discr_deg14_gt (L : Type*) [Field L] [NumberField L]
    (hdeg : Module.finrank ℚ L = 14) :
    (550000000 : ℝ) < |(NumberField.discr L : ℝ)| := by
  have hmink := NumberField.abs_discr_ge' L
  rw [hdeg, Int.cast_abs] at hmink
  simp only [Nat.cast_ofNat] at hmink
  have hrc : 2 * NumberField.InfinitePlace.nrComplexPlaces L ≤ 14 := by
    have hcard := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank L
    rw [hdeg] at hcard
    omega
  have h4pi_ge1 : (1 : ℝ) ≤ 4 / Real.pi :=
    (one_le_div Real.pi_pos).mpr Real.pi_le_four
  have hpi_lb : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have h4pi_lt : 4 / Real.pi < (4 / 3.1415 : ℝ) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lb
  have hpow1 : (4 / Real.pi) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces L) ≤
      (4 / Real.pi) ^ 14 :=
    pow_le_pow_right₀ h4pi_ge1 hrc
  have hpow2 : (4 / Real.pi) ^ 14 < (4 / 3.1415 : ℝ) ^ 14 :=
    pow_lt_pow_left₀ h4pi_lt (by positivity) (by norm_num)
  have hden_lt :
      (4 / Real.pi) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces L) * ((14).factorial : ℝ) ^ 2 <
        (4 / 3.1415 : ℝ) ^ 14 * ((14).factorial : ℝ) ^ 2 := by
    have hfac_pos : (0 : ℝ) < ((14).factorial : ℝ) ^ 2 := by positivity
    exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hpow1 hpow2) hfac_pos
  have hdiv_lt :
      (14 : ℝ) ^ (2 * 14) / ((4 / 3.1415 : ℝ) ^ 14 * ((14).factorial : ℝ) ^ 2) <
        (14 : ℝ) ^ (2 * 14) /
          ((4 / Real.pi) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces L) *
            ((14).factorial : ℝ) ^ 2) := by
    refine div_lt_div_of_pos_left (by positivity) ?_ hden_lt
    have h1 : (0 : ℝ) < (4 / Real.pi) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces L) :=
      pow_pos (div_pos (by norm_num) Real.pi_pos) _
    have h2 : (0 : ℝ) < ((14).factorial : ℝ) ^ 2 := by positivity
    exact mul_pos h1 h2
  have hnum : (550000000 : ℝ) <
      (14 : ℝ) ^ (2 * 14) / ((4 / 3.1415 : ℝ) ^ 14 * ((14).factorial : ℝ) ^ 2) := by
    have h14 : ((14 : ℕ).factorial : ℝ) = (87178291200 : ℝ) := by norm_num [Nat.factorial]
    rw [h14]
    norm_num
  exact lt_of_lt_of_le (lt_trans hnum hdiv_lt) hmink

/-- Minkowski degree-14 discriminant contradiction against `13⁷ = 62748517` (over `ℝ`). -/
theorem minkowski_discr_deg14_gt_pow (L : Type*) [Field L] [NumberField L]
    (hdeg : Module.finrank ℚ L = 14) :
    (13 : ℝ) ^ 7 < |(NumberField.discr L : ℝ)| := by
  have h := minkowski_discr_deg14_gt L hdeg
  linarith [show (13 : ℝ) ^ 7 < 550000000 by norm_num]

/-- Minkowski degree-14 discriminant contradiction against `13⁷ = 62748517` (over `ℤ`). -/
theorem minkowski_discr_deg14_int_gt (L : Type*) [Field L] [NumberField L]
    (hdeg : Module.finrank ℚ L = 14) :
    (13 : ℤ) ^ 7 < |NumberField.discr L| := by
  have h := minkowski_discr_deg14_gt_pow L hdeg
  exact_mod_cast h

end BdmtvSplitCartan13.Stage3

end MergedPart0

section MergedPart1

/-!
# Stage 3 (Cusp Polynomials, Mod-7 Non-Collinearity & Sextic `F₁` Evaluations)

Formalizes the cubic cusp divisor `C₁` over `OK13 = ℤ[w]`, its defining polynomial `f1Mon`,
its coordinate polynomials `Xr, Yr, Zr` lying on `Q_f = 0 (mod f1Mon)`, its mod-7 arithmetic
in `𝔽₄₉ = 𝔽₇[w]/(w² - w - 3)` (non-collinearity, irreducibility, distinctness from conjugate),
and the primitive degree-6 polynomial `F1_sextic` with exact evaluations and `Φ₇(D_i)` values
at all rational points `P₀, ..., P₆`.
-/

namespace BdmtvSplitCartan13.Stage3

open Polynomial

/-! ## 1. Cusp Polynomial `f1Mon` and Cusp Coordinate Polynomials `Xr, Yr, Zr` -/

/-- Monic cubic polynomial `f₁(z) = z³ + (-3w - 5)z² + (-13w - 26)z + (39w + 65)` over `OK13`
defining the cubic cusp Galois orbit `C₁`. -/
noncomputable def f1Mon : Polynomial OK13 :=
  X ^ 3 + C ⟨-5, -3⟩ * X ^ 2 + C ⟨-26, -13⟩ * X + C ⟨65, 39⟩

/-- Cusp coordinate polynomials `Xr, Yr, Zr ∈ Polynomial OK13` parametrizing `C₁`. -/
noncomputable def XrPoly : Polynomial OK13 :=
  C ⟨-22, -17⟩ * X ^ 2 + C ⟨-57, -42⟩ * X + C ⟨208, 156⟩

noncomputable def YrPoly : Polynomial OK13 :=
  C ⟨-17, -12⟩ * X ^ 2 + C ⟨-42, -33⟩ * X + C ⟨156, 117⟩

noncomputable def ZrPoly : Polynomial OK13 :=
  C ⟨-14, -9⟩ * X ^ 2 + C ⟨-16, -20⟩ * X + C ⟨91, 78⟩

/-- Pointwise evaluation forms of `f1Mon, Xr, Yr, Zr` over `OK13`. -/
def f1MonEval (z : OK13) : OK13 :=
  z ^ 3 + (-3 * OK13.w - 5) * z ^ 2 + (-13 * OK13.w - 26) * z + (39 * OK13.w + 65)

def Xr (z : OK13) : OK13 :=
  OK13.w * (-17 * z ^ 2 - 42 * z + 156) - 22 * z ^ 2 - 57 * z + 208

def Yr (z : OK13) : OK13 :=
  OK13.w * (-12 * z ^ 2 - 33 * z + 117) - 17 * z ^ 2 - 42 * z + 156

def Zr (z : OK13) : OK13 :=
  OK13.w * (-9 * z ^ 2 - 20 * z + 78) - 14 * z ^ 2 - 16 * z + 91

theorem f1Mon_eq_w :
    f1Mon = X ^ 3 + C (-3 * OK13.w - 5) * X ^ 2 + C (-13 * OK13.w - 26) * X + C (39 * OK13.w + 65) := by
  have h1 : (⟨-5, -3⟩ : OK13) = -3 * OK13.w - 5 := by decide
  have h2 : (⟨-26, -13⟩ : OK13) = -13 * OK13.w - 26 := by decide
  have h3 : (⟨65, 39⟩ : OK13) = 39 * OK13.w + 65 := by decide
  simp only [f1Mon, h1, h2, h3]

theorem f1Mon_eval (z : OK13) : f1Mon.eval z = f1MonEval z := by
  rw [f1Mon_eq_w]
  simp only [f1MonEval, eval_add, eval_mul, eval_pow, eval_X, eval_C]

theorem XrPoly_eval (z : OK13) : XrPoly.eval z = Xr z := by
  have h1 : (⟨-22, -17⟩ : OK13) = -22 - 17 * OK13.w := by decide
  have h2 : (⟨-57, -42⟩ : OK13) = -57 - 42 * OK13.w := by decide
  have h3 : (⟨208, 156⟩ : OK13) = 208 + 156 * OK13.w := by decide
  simp only [XrPoly, Xr, h1, h2, h3, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

theorem YrPoly_eval (z : OK13) : YrPoly.eval z = Yr z := by
  have h1 : (⟨-17, -12⟩ : OK13) = -17 - 12 * OK13.w := by decide
  have h2 : (⟨-42, -33⟩ : OK13) = -42 - 33 * OK13.w := by decide
  have h3 : (⟨156, 117⟩ : OK13) = 156 + 117 * OK13.w := by decide
  simp only [YrPoly, Yr, h1, h2, h3, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

theorem ZrPoly_eval (z : OK13) : ZrPoly.eval z = Zr z := by
  have h1 : (⟨-14, -9⟩ : OK13) = -14 - 9 * OK13.w := by decide
  have h2 : (⟨-16, -20⟩ : OK13) = -16 - 20 * OK13.w := by decide
  have h3 : (⟨91, 78⟩ : OK13) = 91 + 78 * OK13.w := by decide
  simp only [ZrPoly, Zr, h1, h2, h3, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-- Explicit degree-5 cofactor `Q(z)` such that `qfPoly(Xr, Yr, Zr) = f1Mon * Q` in `Polynomial OK13`. -/
noncomputable def qfCuspQuot : Polynomial OK13 :=
  C ⟨-74599, -57249⟩ * X ^ 5 + C ⟨-127890, -98327⟩ * X ^ 4
    + C ⟨1494220, 1147718⟩ * X ^ 3 + C ⟨306449, 233454⟩ * X ^ 2
    + C ⟨-9102847, -6985277⟩ * X + C ⟨9459606, 7260240⟩

private lemma C_mk_eq (a b : ℤ) :
    (C (⟨a, b⟩ : OK13) : Polynomial OK13) = (a : Polynomial OK13) + (b : Polynomial OK13) * C OK13.w := by
  rw [OK13.mk_eq_add_mul_w, map_add, map_mul, map_intCast, map_intCast]

private lemma C_w_sq_sub : (C OK13.w : Polynomial OK13) ^ 2 - C OK13.w - 3 = 0 := by
  have h : (C OK13.w : Polynomial OK13) ^ 2 = C OK13.w + 3 := by
    rw [← map_pow, OK13.w_sq, map_add, map_ofNat]
  rw [h]; ring

/-- Exact polynomial identity `qfPoly(Xr, Yr, Zr) = f1Mon * qfCuspQuot` in `Polynomial OK13`. -/
theorem qfPoly_cusp_eq : qfPoly XrPoly YrPoly ZrPoly = f1Mon * qfCuspQuot := by
  unfold qfPoly XrPoly YrPoly ZrPoly f1Mon qfCuspQuot
  simp only [C_mk_eq]
  set W : Polynomial OK13 := C OK13.w
  set T : Polynomial OK13 := X
  have hW : W ^ 2 - W - 3 = 0 := C_w_sq_sub
  let Q0 : Polynomial OK13 :=
    174140811 - 241349238 * T + 65310895 * T ^ 2 + 38634362 * T ^ 3
      - 16809797 * T ^ 4 - 2186232 * T ^ 5 + 1180669 * T ^ 6 + 58696 * T ^ 7 - 23127 * T ^ 8
  let Q1 : Polynomial OK13 :=
    135721872 - 182761839 * T + 46420920 * T ^ 2 + 28152254 * T ^ 3
      - 10780026 * T ^ 4 - 1738706 * T ^ 5 + 638028 * T ^ 6 + 61533 * T ^ 7 - 6605 * T ^ 8
  let Q2 : Polynomial OK13 :=
    18507528 - 25269894 * T + 6967701 * T ^ 2 + 3492801 * T ^ 3
      - 1463543 * T ^ 4 - 198029 * T ^ 5 + 82437 * T ^ 6 + 7099 * T ^ 7 - 828 * T ^ 8
  linear_combination (Q0 + Q1 * W + Q2 * W ^ 2) * hW

/-- The cusp coordinates `(Xr, Yr, Zr)` satisfy `qfPoly(Xr, Yr, Zr) ≡ 0 (mod f1Mon)` in `Polynomial OK13`. -/
theorem f1Mon_dvd_qfPoly_cusp : f1Mon ∣ qfPoly XrPoly YrPoly ZrPoly :=
  ⟨qfCuspQuot, qfPoly_cusp_eq⟩

theorem f1Mon_monic : f1Mon.Monic := by
  have hdeg : (C (⟨-5, -3⟩ : OK13) * X ^ 2 + C (⟨-26, -13⟩ : OK13) * X + C (⟨65, 39⟩ : OK13)).degree <
      (X ^ 3 : Polynomial OK13).degree := by
    rw [degree_X_pow]
    compute_degree!
  have hadd : f1Mon = X ^ 3 + (C (⟨-5, -3⟩ : OK13) * X ^ 2 + C (⟨-26, -13⟩ : OK13) * X + C (⟨65, 39⟩ : OK13)) := by
    unfold f1Mon; ring
  rw [hadd]
  exact (monic_X_pow 3).add_of_left hdeg

theorem qfPoly_cusp_modByMonic :
    Polynomial.modByMonic (qfPoly XrPoly YrPoly ZrPoly) f1Mon = 0 :=
  (modByMonic_eq_zero_iff_dvd f1Mon_monic).mpr f1Mon_dvd_qfPoly_cusp

/-! ## 2. Finite Field `𝔽₄₉ = 𝔽₇[w]/(w² - w - 3)` and Mod-7 Cusp Properties -/

/-- The finite field `𝔽₄₉ = 𝔽₇[w]/(w² - w - 3) ≅ OK13 / (7)`. -/
structure F49 where
  a : ZMod 7
  b : ZMod 7
  deriving DecidableEq, Repr

theorem F49.ext {x y : F49} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl

namespace F49

/-- Norm `a² + ab - 3b²` in `ZMod 7`. -/
def norm7 (x : F49) : ZMod 7 := x.a ^ 2 + x.a * x.b - 3 * x.b ^ 2

instance : Zero F49 := ⟨⟨0, 0⟩⟩
instance : One F49 := ⟨⟨1, 0⟩⟩
instance : Add F49 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg F49 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub F49 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul F49 := ⟨fun x y => ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
instance : Inv F49 := ⟨fun x => ⟨(x.a + x.b) * (norm7 x)⁻¹, -x.b * (norm7 x)⁻¹⟩⟩
instance : NatCast F49 := ⟨fun n => ⟨(n : ZMod 7), 0⟩⟩
instance : IntCast F49 := ⟨fun n => ⟨(n : ZMod 7), 0⟩⟩

instance : Fintype F49 :=
  Fintype.ofEquiv (ZMod 7 × ZMod 7)
    ⟨fun p => ⟨p.1, p.2⟩, fun x => (x.a, x.b), fun _ => rfl, fun _ => rfl⟩

theorem card_F49 : Fintype.card F49 = 49 := by decide

@[simp] theorem zero_a : (0 : F49).a = 0 := rfl
@[simp] theorem zero_b : (0 : F49).b = 0 := rfl
@[simp] theorem one_a : (1 : F49).a = 1 := rfl
@[simp] theorem one_b : (1 : F49).b = 0 := rfl
@[simp] theorem mk_add_a (x y : F49) : (x + y).a = x.a + y.a := rfl
@[simp] theorem mk_add_b (x y : F49) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : F49) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : F49) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : F49) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : F49) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : F49) : (x * y).a = x.a * y.a + 3 * x.b * y.b := rfl
@[simp] theorem mul_b (x y : F49) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] theorem inv_a (x : F49) : x⁻¹.a = (x.a + x.b) * (norm7 x)⁻¹ := rfl
@[simp] theorem inv_b (x : F49) : x⁻¹.b = -x.b * (norm7 x)⁻¹ := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : F49).a = (n : ZMod 7) := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : F49).b = 0 := rfl
@[simp] theorem intCast_a (n : ℤ) : (n : F49).a = (n : ZMod 7) := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : F49).b = 0 := rfl

theorem norm7_eq_zero_iff : ∀ x : F49, norm7 x = 0 ↔ x = 0 := by decide

private theorem mul_inv_cancel_F49 : ∀ x : F49, x ≠ 0 → x * x⁻¹ = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro x hx
  have hn : norm7 x ≠ 0 := fun h => hx ((norm7_eq_zero_iff x).mp h)
  apply F49.ext
  · simp only [mul_a, inv_a, inv_b, one_a]
    have hident : x.a * ((x.a + x.b) * (norm7 x)⁻¹) + 3 * x.b * (-x.b * (norm7 x)⁻¹) =
        norm7 x * (norm7 x)⁻¹ := by
      simp only [norm7]; ring
    rw [hident, mul_inv_cancel₀ hn]
  · simp only [mul_b, inv_a, inv_b, one_b]
    ring

private theorem inv_zero_F49 : (0 : F49)⁻¹ = 0 := by
  apply F49.ext <;> simp [norm7]

instance : Field F49 := {
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  sub := (· - ·)
  mul := (· * ·)
  inv := (·⁻¹)
  nsmul := nsmulRec
  zsmul := zsmulRec
  qsmul := _
  nnqsmul := _
  natCast := fun n => ⟨(n : ZMod 7), 0⟩
  intCast := fun n => ⟨(n : ZMod 7), 0⟩
  zero_add := fun x => by apply F49.ext <;> simp, add_zero := fun x => by apply F49.ext <;> simp
  zero_mul := fun x => by apply F49.ext <;> simp, add_assoc := fun x y z => by apply F49.ext <;> simp <;> ring
  mul_zero := fun x => by apply F49.ext <;> simp, add_comm := fun x y => by apply F49.ext <;> simp <;> ring
  one_mul := fun x => by apply F49.ext <;> simp
  mul_one := fun x => by apply F49.ext <;> simp
  mul_assoc := fun x y z => by apply F49.ext <;> simp <;> ring
  mul_comm := fun x y => by apply F49.ext <;> simp <;> ring
  left_distrib := fun x y z => by apply F49.ext <;> simp <;> ring
  right_distrib := fun x y z => by apply F49.ext <;> simp <;> ring
  sub_eq_add_neg := fun x y => by apply F49.ext <;> simp [sub_eq_add_neg]
  neg_add_cancel := fun x => by apply F49.ext <;> simp
  natCast_zero := by apply F49.ext <;> simp
  natCast_succ := fun n => by apply F49.ext <;> simp
  intCast_ofNat := fun n => by apply F49.ext <;> simp
  intCast_negSucc := fun n => by apply F49.ext <;> simp [Int.negSucc_eq]
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := mul_inv_cancel_F49
  inv_zero := inv_zero_F49
}

/-- Reduction modulo `7`: `OK13 →+* F49`. -/
def toF49 : OK13 →+* F49 where
  toFun x := ⟨(x.a : ZMod 7), (x.b : ZMod 7)⟩
  map_one' := by apply F49.ext <;> simp
  map_zero' := by apply F49.ext <;> simp
  map_add' x y := by apply F49.ext <;> simp
  map_mul' x y := by apply F49.ext <;> simp

/-- Frobenius / Galois involution on `F49`: `w ↦ 1 - w`. -/
def conjF49 : F49 ≃+* F49 where
  toFun x := ⟨x.a + x.b, -x.b⟩
  invFun x := ⟨x.a + x.b, -x.b⟩
  left_inv x := by apply F49.ext <;> simp
  right_inv x := by apply F49.ext <;> simp
  map_mul' x y := by apply F49.ext <;> simp <;> ring
  map_add' x y := by apply F49.ext <;> simp <;> ring

theorem toF49_conj (x : OK13) : toF49 (OK13.conj x) = conjF49 (toF49 x) := by
  apply F49.ext <;> simp [toF49, conjF49]

end F49

/-- The 3×3 coefficient matrix of `(Xr, Yr, Zr)` with respect to `(1, z, z²)` over `OK13`. -/
def cuspCoeffMatrix : Matrix (Fin 3) (Fin 3) OK13 :=
  ![![⟨208, 156⟩, ⟨-57, -42⟩, ⟨-22, -17⟩],
    ![⟨156, 117⟩, ⟨-42, -33⟩, ⟨-17, -12⟩],
    ![⟨91, 78⟩, ⟨-16, -20⟩, ⟨-14, -9⟩]]

theorem cuspCoeffMatrix_det : cuspCoeffMatrix.det = ⟨247, 182⟩ := by
  decide

theorem cuspCoeffMatrix_det_mod7 : (cuspCoeffMatrix.map F49.toF49).det = (2 : F49) := by
  change (F49.toF49.mapMatrix cuspCoeffMatrix).det = (2 : F49)
  rw [← RingHom.map_det, cuspCoeffMatrix_det]
  decide

theorem cuspCoeffMatrix_det_mod7_ne_zero : (cuspCoeffMatrix.map F49.toF49).det ≠ 0 := by
  rw [cuspCoeffMatrix_det_mod7]
  decide

/-- The cusp divisor `C₁` is NOT collinear modulo `7`: no nonzero `F49`-linear combination of
`Xr, Yr, Zr` vanishes mod `7`. -/
theorem cusp_not_collinear_mod7 (c0 c1 c2 : F49)
    (h : C c0 * XrPoly.map F49.toF49 + C c1 * YrPoly.map F49.toF49 +
        C c2 * ZrPoly.map F49.toF49 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have hc0 : (C c0 * XrPoly.map F49.toF49 + C c1 * YrPoly.map F49.toF49 +
      C c2 * ZrPoly.map F49.toF49).coeff 0 = 0 := by rw [h, coeff_zero]
  have hc1 : (C c0 * XrPoly.map F49.toF49 + C c1 * YrPoly.map F49.toF49 +
      C c2 * ZrPoly.map F49.toF49).coeff 1 = 0 := by rw [h, coeff_zero]
  have hc2 : (C c0 * XrPoly.map F49.toF49 + C c1 * YrPoly.map F49.toF49 +
      C c2 * ZrPoly.map F49.toF49).coeff 2 = 0 := by rw [h, coeff_zero]
  have hx0 : F49.toF49 ⟨208, 156⟩ = ⟨5, 2⟩ := by decide
  have hx1 : F49.toF49 ⟨-57, -42⟩ = ⟨6, 0⟩ := by decide
  have hx2 : F49.toF49 ⟨-22, -17⟩ = ⟨6, 4⟩ := by decide
  have hy0 : F49.toF49 ⟨156, 117⟩ = ⟨2, 5⟩ := by decide
  have hy1 : F49.toF49 ⟨-42, -33⟩ = ⟨0, 2⟩ := by decide
  have hy2 : F49.toF49 ⟨-17, -12⟩ = ⟨4, 2⟩ := by decide
  have hz0 : F49.toF49 ⟨91, 78⟩ = ⟨0, 1⟩ := by decide
  have hz1 : F49.toF49 ⟨-16, -20⟩ = ⟨5, 1⟩ := by decide
  have hz2 : F49.toF49 ⟨-14, -9⟩ = ⟨0, 5⟩ := by decide
  have hXr : XrPoly.map F49.toF49 = C ⟨6, 4⟩ * X ^ 2 + C ⟨6, 0⟩ * X + C ⟨5, 2⟩ := by
    simp only [XrPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, hx0, hx1, hx2]
  have hYr : YrPoly.map F49.toF49 = C ⟨4, 2⟩ * X ^ 2 + C ⟨0, 2⟩ * X + C ⟨2, 5⟩ := by
    simp only [YrPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, hy0, hy1, hy2]
  have hZr : ZrPoly.map F49.toF49 = C ⟨0, 5⟩ * X ^ 2 + C ⟨5, 1⟩ * X + C ⟨0, 1⟩ := by
    simp only [ZrPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, hz0, hz1, hz2]
  rw [hXr, hYr, hZr] at hc0 hc1 hc2
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, mul_ite, mul_one, mul_zero]
    at hc0 hc1 hc2
  norm_num at hc0 hc1 hc2
  have hvec : Matrix.vecMul ![c0, c1, c2] (cuspCoeffMatrix.map F49.toF49) = 0 := by
    funext j
    fin_cases j
    · rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      change c0 * F49.toF49 ⟨208, 156⟩ + c1 * F49.toF49 ⟨156, 117⟩ + c2 * F49.toF49 ⟨91, 78⟩ = 0
      rw [hx0, hy0, hz0]; exact hc0
    · rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      change c0 * F49.toF49 ⟨-57, -42⟩ + c1 * F49.toF49 ⟨-42, -33⟩ + c2 * F49.toF49 ⟨-16, -20⟩ = 0
      rw [hx1, hy1, hz1]; exact hc1
    · rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
      change c0 * F49.toF49 ⟨-22, -17⟩ + c1 * F49.toF49 ⟨-17, -12⟩ + c2 * F49.toF49 ⟨-14, -9⟩ = 0
      rw [hx2, hy2, hz2]; exact hc2
  have hmul := congrArg (fun v => Matrix.vecMul v (cuspCoeffMatrix.map F49.toF49).adjugate) hvec
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
    Matrix.zero_vecMul, cuspCoeffMatrix_det_mod7] at hmul
  have h2 : (2 : F49) ≠ 0 := by decide
  have h0 : (2 : F49) * c0 = 0 := by simpa using congrFun hmul 0
  have h1 : (2 : F49) * c1 = 0 := by simpa using congrFun hmul 1
  have h2' : (2 : F49) * c2 = 0 := by simpa using congrFun hmul 2
  exact ⟨(mul_eq_zero.mp h0).resolve_left h2,
    (mul_eq_zero.mp h1).resolve_left h2,
    (mul_eq_zero.mp h2').resolve_left h2⟩

/-- Reduction of `f1Mon` modulo `7` in `Polynomial F49`. -/
noncomputable def f1MonMod7 : Polynomial F49 := f1Mon.map F49.toF49

/-- Reduction of `σ(f1Mon)` modulo `7` in `Polynomial F49`. -/
noncomputable def f1MonConjMod7 : Polynomial F49 := (f1Mon.map OK13.conj.toRingHom).map F49.toF49

/-- Computable evaluation of `f1Mon mod 7` on `F49`. -/
def f1MonF49Eval (z : F49) : F49 :=
  z ^ 3 + ⟨2, 4⟩ * z ^ 2 + ⟨2, 1⟩ * z + ⟨2, 4⟩

theorem f1MonMod7_eq :
    f1MonMod7 = X ^ 3 + C ⟨2, 4⟩ * X ^ 2 + C ⟨2, 1⟩ * X + C ⟨2, 4⟩ := by
  have h2 : F49.toF49 ⟨-5, -3⟩ = ⟨2, 4⟩ := by decide
  have h1 : F49.toF49 ⟨-26, -13⟩ = ⟨2, 1⟩ := by decide
  have h0 : F49.toF49 ⟨65, 39⟩ = ⟨2, 4⟩ := by decide
  simp only [f1MonMod7, f1Mon, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, h2, h1, h0]

theorem f1MonConjMod7_eq :
    f1MonConjMod7 = X ^ 3 + C ⟨6, 3⟩ * X ^ 2 + C ⟨3, 6⟩ * X + C ⟨6, 3⟩ := by
  have h2 : F49.toF49 (OK13.conj.toRingHom ⟨-5, -3⟩) = ⟨6, 3⟩ := by decide
  have h1 : F49.toF49 (OK13.conj.toRingHom ⟨-26, -13⟩) = ⟨3, 6⟩ := by decide
  have h0 : F49.toF49 (OK13.conj.toRingHom ⟨65, 39⟩) = ⟨6, 3⟩ := by decide
  simp only [f1MonConjMod7, f1Mon, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, h2, h1, h0]

theorem f1MonMod7_eval_eq (z : F49) : f1MonMod7.eval z = f1MonF49Eval z := by
  rw [f1MonMod7_eq]
  simp only [f1MonF49Eval, eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- `f1Mon mod 7` has NO roots in `𝔽₄₉`. -/
theorem f1MonMod7_no_root : ∀ z : F49, f1MonMod7.eval z ≠ 0 := by
  intro z
  rw [f1MonMod7_eval_eq]
  revert z
  decide

theorem f1MonMod7_monic : f1MonMod7.Monic := f1Mon_monic.map F49.toF49

theorem f1MonMod7_natDegree : f1MonMod7.natDegree = 3 := by
  rw [f1MonMod7_eq]
  compute_degree!

/-- `f1Mon mod 7` is irreducible over `𝔽₄₉`. -/
theorem f1MonMod7_irreducible : Irreducible f1MonMod7 := by
  have hdeg : f1MonMod7.natDegree = 3 := f1MonMod7_natDegree
  have hne0 : f1MonMod7 ≠ 0 := f1MonMod7_monic.ne_zero
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro p q hpq
    have hp0 : p ≠ 0 := fun h => hne0 (by rw [hpq, h, zero_mul])
    have hq0 : q ≠ 0 := fun h => hne0 (by rw [hpq, h, mul_zero])
    have hsum : p.natDegree + q.natDegree = 3 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
    by_cases hp : p.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp]
      refine isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
      intro h0
      apply hp0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp, h0, map_zero]
    · by_cases hq : q.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq]
        refine isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
        intro h0
        apply hq0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq, h0, map_zero]
      · exfalso
        have hlin : p.natDegree = 1 ∨ q.natDegree = 1 := by omega
        rcases hlin with hp1 | hq1
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one hp1
          have hroot : f1MonMod7.eval r = 0 := by
            rw [hpq, eval_mul, hr, zero_mul]
          exact f1MonMod7_no_root r hroot
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one hq1
          have hroot : f1MonMod7.eval r = 0 := by
            rw [hpq, eval_mul, hr, mul_zero]
          exact f1MonMod7_no_root r hroot

/-- `f1Mon mod 7 ≠ σ(f1Mon) mod 7` in `Polynomial F49`. -/
theorem f1MonMod7_ne_conj : f1MonMod7 ≠ f1MonConjMod7 := by
  intro h
  have hc0 : f1MonMod7.coeff 0 = f1MonConjMod7.coeff 0 := congrArg (fun p => p.coeff 0) h
  rw [f1MonMod7_eq, f1MonConjMod7_eq] at hc0
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc0
  exact absurd hc0 (by decide)

/-- `f1Mon mod 7` and `σ(f1Mon) mod 7` are coprime in `Polynomial F49`. -/
theorem f1MonMod7_isCoprime_conj : IsCoprime f1MonMod7 f1MonConjMod7 := by
  refine f1MonMod7_irreducible.coprime_iff_not_dvd.mpr ?_
  intro hdvd
  have hmonic_conj : f1MonConjMod7.Monic := by
    have h1 : (f1Mon.map OK13.conj.toRingHom).Monic := f1Mon_monic.map OK13.conj.toRingHom
    exact h1.map F49.toF49
  have hdeg_conj : f1MonConjMod7.natDegree = 3 := by
    rw [f1MonConjMod7_eq]
    compute_degree!
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hmonic_conj.ne_zero (by simpa using hq)
  have hqdeg : q.natDegree = 0 := by
    have hsum := natDegree_mul f1MonMod7_monic.ne_zero hq0
    rw [← hq, hdeg_conj, f1MonMod7_natDegree] at hsum
    omega
  have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hqdeg
  have hq1 : q.coeff 0 = 1 := by
    have hlc : f1MonConjMod7.leadingCoeff = (f1MonMod7 * q).leadingCoeff := congrArg leadingCoeff hq
    rw [hmonic_conj.leadingCoeff, leadingCoeff_mul, f1MonMod7_monic.leadingCoeff, one_mul,
      hqC, leadingCoeff_C] at hlc
    exact hlc.symm
  have heq : f1MonConjMod7 = f1MonMod7 := by
    rw [hq, hqC, hq1, map_one, mul_one]
  exact f1MonMod7_ne_conj heq.symm

/-! ## 3. The Exact Degree-6 Polynomial `F1_sextic`, Evaluations & `Φ₇(D_i)` -/

/-- The exact primitive degree-6 homogeneous polynomial `F₁(X, Y, Z)` over `OK13 = ℤ[w]`. -/
def F1_sextic (x y z : OK13) : OK13 :=
  (⟨-84256810, 52711983⟩ : OK13) * z ^ 6 +
  (⟨372457151, -232682751⟩ : OK13) * y * z ^ 5 +
  (⟨-405348208, 283149665⟩ : OK13) * y ^ 2 * z ^ 4 +
  (⟨36886429, -79379649⟩ : OK13) * y ^ 3 * z ^ 3 +
  (⟨3085006, 1794787⟩ : OK13) * y ^ 4 * z ^ 2 +
  (⟨4077851, 3144290⟩ : OK13) * y ^ 5 * z +
  (⟨126438, 97260⟩ : OK13) * y ^ 6 +
  (⟨-150600652, 65350956⟩ : OK13) * x * z ^ 5 +
  (⟨134779292, -29108362⟩ : OK13) * x * y * z ^ 4 +
  (⟨250579290, -172821799⟩ : OK13) * x * y ^ 2 * z ^ 3 +
  (⟨-200319394, 141132060⟩ : OK13) * x * y ^ 3 * z ^ 2 +
  (⟨84425303, -50217023⟩ : OK13) * x * y ^ 4 * z +
  (⟨7834211, 5088693⟩ : OK13) * x * y ^ 5 +
  (⟨192266708, -99974252⟩ : OK13) * x ^ 2 * z ^ 4 +
  (⟨-433375849, 215760328⟩ : OK13) * x ^ 2 * y * z ^ 3 +
  (⟨313115144, -150786698⟩ : OK13) * x ^ 2 * y ^ 2 * z ^ 2 +
  (⟨-115418936, 49867016⟩ : OK13) * x ^ 2 * y ^ 3 * z +
  (⟨-83883162, 17766265⟩ : OK13) * x ^ 2 * y ^ 4 +
  (⟨158154926, -54501566⟩ : OK13) * x ^ 3 * y ^ 3 +
  (⟨-118325242, 49151794⟩ : OK13) * x ^ 4 * y ^ 2 +
  (⟨43118775, -20021654⟩ : OK13) * x ^ 5 * y +
  (⟨-6150934, 3075467⟩ : OK13) * x ^ 6

/-- `F1_sextic` is homogeneous of degree `6`. -/
theorem F1_sextic_homog (t x y z : OK13) :
    F1_sextic (t * x) (t * y) (t * z) = t ^ 6 * F1_sextic x y z := by
  simp only [F1_sextic]
  ring

-- Exact evaluations of `F1_sextic` at the seven rational points `P₀, ..., P₆`:

theorem F1_sextic_P0_val : F1_sextic 1 0 0 = ⟨-6150934, 3075467⟩ := by decide
theorem F1_sextic_P0 : F1_sextic 1 0 0 = (3075467 : OK13) * (OK13.w - 2) := by decide

theorem F1_sextic_P1_val : F1_sextic 0 1 0 = ⟨126438, 97260⟩ := by decide
theorem F1_sextic_P1 : F1_sextic 0 1 0 = (9726 : OK13) * (13 + 10 * OK13.w) := by decide

theorem F1_sextic_P2 : F1_sextic 1 1 0 = ⟨875012, 656259⟩ := by decide
theorem F1_sextic_P3 : F1_sextic 1 0 1 = ⟨-48741688, 21164154⟩ := by decide
theorem F1_sextic_P4 : F1_sextic 1 1 1 = ⟨3227337, -1403190⟩ := by decide
theorem F1_sextic_P5 : F1_sextic 1 (-1) 1 = ⟨-13161575, 0⟩ := by decide
theorem F1_sextic_P6 : F1_sextic 5 3 2 = ⟨553785020, -240459285⟩ := by decide

/-- The local Kummer/descent ratio `F₁(P) / σ(F₁)(P)` in `K13` at an integral point `(x, y, z)`. -/
def phi7At (x y z : OK13) : K13 :=
  K13.ofOK (F1_sextic x y z) / K13.sigma (K13.ofOK (F1_sextic x y z))

/-- The normalized divisor value `Φ₇(P - P₀) = (F₁(P)/σ(F₁)(P)) / (F₁(P₀)/σ(F₁)(P₀))` in `K13`. -/
def phi7Div (x y z : OK13) : K13 :=
  phi7At x y z / phi7At 1 0 0

private lemma eps13_K_ne_zero : K13.ofOK OK13.eps13 ≠ 0 := by
  rw [ne_eq, K13.ofOK_eq_zero_iff]; decide

private lemma phi7At_eq_of_mul_conj {x y z : OK13} {u : K13}
    (hne : F1_sextic x y z ≠ 0)
    (h : K13.ofOK (F1_sextic x y z) = u * K13.ofOK (OK13.conj (F1_sextic x y z))) :
    phi7At x y z = u := by
  unfold phi7At
  rw [K13.sigma_ofOK]
  have hcj : K13.ofOK (OK13.conj (F1_sextic x y z)) ≠ 0 := by
    rw [ne_eq, K13.ofOK_eq_zero_iff]
    intro h0
    exact hne (OK13.conj.injective (h0.trans (map_zero _).symm))
  exact (div_eq_iff hcj).mpr h

private lemma ofOK_eps13_inv : (K13.ofOK OK13.eps13)⁻¹ = K13.ofOK OK13.eps13Inv := by
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, OK13.eps13_mul_inv, map_one]

theorem phi7At_P0 : phi7At 1 0 0 = -((K13.ofOK OK13.eps13) ^ (-2 : ℤ)) := by
  apply phi7At_eq_of_mul_conj (by rw [F1_sextic_P0_val]; decide)
  rw [zpow_neg, zpow_ofNat, ← inv_pow, ofOK_eps13_inv, ← map_pow, ← map_neg, ← map_mul]
  exact congrArg K13.ofOK (by decide)

theorem phi7At_P0_mod7 :
    ∃ y : K13, y ≠ 0 ∧ phi7At 1 0 0 = (K13.ofOK OK13.eps13) ^ (-2 : ℤ) * y ^ 7 :=
  ⟨-1, by decide, by rw [phi7At_P0]; ring⟩

theorem phi7At_P1 : phi7At 0 1 0 = -((K13.ofOK OK13.eps13) ^ (6 : ℤ)) := by
  apply phi7At_eq_of_mul_conj (by rw [F1_sextic_P1_val]; decide)
  rw [zpow_ofNat, ← map_pow, ← map_neg, ← map_mul]
  exact congrArg K13.ofOK (by decide)

theorem phi7At_P1_mod7 :
    ∃ y : K13, y ≠ 0 ∧ phi7At 0 1 0 = (K13.ofOK OK13.eps13) ^ (6 : ℤ) * y ^ 7 :=
  ⟨-1, by decide, by rw [phi7At_P1]; ring⟩

theorem phi7At_P2 : phi7At 1 1 0 = (K13.ofOK OK13.eps13) ^ (4 : ℤ) := by
  apply phi7At_eq_of_mul_conj (by rw [F1_sextic_P2]; decide)
  rw [zpow_ofNat, ← map_pow, ← map_mul]
  exact congrArg K13.ofOK (by decide)

theorem phi7At_P3 : phi7At 1 0 1 = (K13.ofOK OK13.eps13) ^ (-8 : ℤ) := by
  apply phi7At_eq_of_mul_conj (by rw [F1_sextic_P3]; decide)
  rw [zpow_neg, zpow_ofNat, ← inv_pow, ofOK_eps13_inv, ← map_pow, ← map_mul]
  exact congrArg K13.ofOK (by decide)

theorem phi7At_P4 : phi7At 1 1 1 = -((K13.ofOK OK13.eps13) ^ (-6 : ℤ)) := by
  apply phi7At_eq_of_mul_conj (by rw [F1_sextic_P4]; decide)
  rw [zpow_neg, zpow_ofNat, ← inv_pow, ofOK_eps13_inv, ← map_pow, ← map_neg, ← map_mul]
  exact congrArg K13.ofOK (by decide)

theorem phi7At_P5 : phi7At 1 (-1) 1 = 1 := by
  apply phi7At_eq_of_mul_conj (by rw [F1_sextic_P5]; decide)
  rw [one_mul]
  exact congrArg K13.ofOK (by decide)

theorem phi7At_P6 : phi7At 5 3 2 = (K13.ofOK OK13.eps13) ^ (-8 : ℤ) := by
  apply phi7At_eq_of_mul_conj (by rw [F1_sextic_P6]; decide)
  rw [zpow_neg, zpow_ofNat, ← inv_pow, ofOK_eps13_inv, ← map_pow, ← map_mul]
  exact congrArg K13.ofOK (by decide)

/-- `Φ₇(D₁) = ε₁₃⁸` (generating the cyclic 7-Selmer group since `8 ≡ 1 (mod 7)`). -/
theorem phi7Div_D1 : phi7Div 0 1 0 = (K13.ofOK OK13.eps13) ^ (8 : ℤ) := by
  unfold phi7Div
  rw [phi7At_P1, phi7At_P0, neg_div_neg_eq, ← zpow_sub₀ eps13_K_ne_zero]
  norm_num

/-- `Φ₇(D₁) = ε₁₃ · ε₁₃⁷`, exhibiting a nontrivial class in `K13ˣ / (K13ˣ)⁷`. -/
theorem phi7Div_D1_gen :
    phi7Div 0 1 0 = K13.ofOK OK13.eps13 * (K13.ofOK OK13.eps13) ^ 7 := by
  rw [phi7Div_D1, zpow_ofNat]
  ring

/-- `Φ₇(D₂) = -ε₁₃⁶`. -/
theorem phi7Div_D2 : phi7Div 1 1 0 = -((K13.ofOK OK13.eps13) ^ (6 : ℤ)) := by
  unfold phi7Div
  rw [phi7At_P2, phi7At_P0, div_neg, ← zpow_sub₀ eps13_K_ne_zero]
  norm_num

/-- `Φ₇(D₃) = -ε₁₃⁻⁶`. -/
theorem phi7Div_D3 : phi7Div 1 0 1 = -((K13.ofOK OK13.eps13) ^ (-6 : ℤ)) := by
  unfold phi7Div
  rw [phi7At_P3, phi7At_P0, div_neg, ← zpow_sub₀ eps13_K_ne_zero]
  norm_num

/-- `Φ₇(D₄) = ε₁₃⁻⁴`. -/
theorem phi7Div_D4 : phi7Div 1 1 1 = (K13.ofOK OK13.eps13) ^ (-4 : ℤ) := by
  unfold phi7Div
  rw [phi7At_P4, phi7At_P0, neg_div_neg_eq, ← zpow_sub₀ eps13_K_ne_zero]
  norm_num

/-- `Φ₇(D₅) = -ε₁₃²`. -/
theorem phi7Div_D5 : phi7Div 1 (-1) 1 = -((K13.ofOK OK13.eps13) ^ (2 : ℤ)) := by
  unfold phi7Div
  rw [phi7At_P5, phi7At_P0, div_neg, one_div, ← zpow_neg]
  norm_num

/-- `Φ₇(D₆) = -ε₁₃⁻⁶`. -/
theorem phi7Div_D6 : phi7Div 5 3 2 = -((K13.ofOK OK13.eps13) ^ (-6 : ℤ)) := by
  unfold phi7Div
  rw [phi7At_P6, phi7At_P0, div_neg, ← zpow_sub₀ eps13_K_ne_zero]
  norm_num

/-! ## 4. Primitivity of `F1_sextic` in `OK13` -/

/-- The full list of 22 nonzero coefficients of `F1_sextic` in `OK13`. -/
def F1_sextic_coeffs : List OK13 :=
  [⟨-84256810, 52711983⟩, ⟨372457151, -232682751⟩, ⟨-405348208, 283149665⟩,
   ⟨36886429, -79379649⟩, ⟨3085006, 1794787⟩, ⟨4077851, 3144290⟩,
   ⟨126438, 97260⟩, ⟨-150600652, 65350956⟩, ⟨134779292, -29108362⟩,
   ⟨250579290, -172821799⟩, ⟨-200319394, 141132060⟩, ⟨84425303, -50217023⟩,
   ⟨7834211, 5088693⟩, ⟨192266708, -99974252⟩, ⟨-433375849, 215760328⟩,
   ⟨313115144, -150786698⟩, ⟨-115418936, 49867016⟩, ⟨-83883162, 17766265⟩,
   ⟨158154926, -54501566⟩, ⟨-118325242, 49151794⟩, ⟨43118775, -20021654⟩,
   ⟨-6150934, 3075467⟩]

/-- Explicit Bézout combination of the `Y⁵Z` and `Y⁶` coefficients of `F1_sextic` equal to `1`
in `OK13` (derived from their coprime norms `-208863913309` and `-94595076`). -/
theorem F1_sextic_bezout :
    (⟨339109932385751, -147637656105190⟩ : OK13) * ⟨4077851, 3144290⟩ +
    (⟨-23191643623619100, 10083323314617000⟩ : OK13) * ⟨126438, 97260⟩ = 1 := by
  decide

/-- The `Y⁵Z` and `Y⁶` coefficients of `F1_sextic` are coprime in `OK13`. -/
theorem F1_sextic_coeffs_coprime :
    IsCoprime (⟨4077851, 3144290⟩ : OK13) (⟨126438, 97260⟩ : OK13) :=
  ⟨⟨339109932385751, -147637656105190⟩, ⟨-23191643623619100, 10083323314617000⟩, F1_sextic_bezout⟩

/-- `F1_sextic` is primitive in `OK13`: any common divisor of its coefficients is a unit. -/
theorem F1_sextic_primitive (d : OK13) (hd : ∀ c ∈ F1_sextic_coeffs, d ∣ c) : IsUnit d := by
  have h1 : d ∣ (⟨4077851, 3144290⟩ : OK13) := hd _ (by simp [F1_sextic_coeffs])
  have h2 : d ∣ (⟨126438, 97260⟩ : OK13) := hd _ (by simp [F1_sextic_coeffs])
  have h1' : d ∣ (⟨339109932385751, -147637656105190⟩ : OK13) * ⟨4077851, 3144290⟩ :=
    dvd_mul_of_dvd_right h1 _
  have h2' : d ∣ (⟨-23191643623619100, 10083323314617000⟩ : OK13) * ⟨126438, 97260⟩ :=
    dvd_mul_of_dvd_right h2 _
  have hsum : d ∣ 1 := by
    rw [← F1_sextic_bezout]
    exact dvd_add h1' h2'
  exact isUnit_of_dvd_one hsum

/-- The ideal generated by the coefficients of `F1_sextic` in `OK13` is the unit ideal `⊤`. -/
theorem F1_sextic_ideal_eq_top :
    Ideal.span ({c : OK13 | c ∈ F1_sextic_coeffs} : Set OK13) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h1 : (⟨4077851, 3144290⟩ : OK13) ∈ Ideal.span ({c : OK13 | c ∈ F1_sextic_coeffs} : Set OK13) :=
    Ideal.subset_span (by simp [F1_sextic_coeffs])
  have h2 : (⟨126438, 97260⟩ : OK13) ∈ Ideal.span ({c : OK13 | c ∈ F1_sextic_coeffs} : Set OK13) :=
    Ideal.subset_span (by simp [F1_sextic_coeffs])
  rw [← F1_sextic_bezout]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)

end BdmtvSplitCartan13.Stage3

end MergedPart1
