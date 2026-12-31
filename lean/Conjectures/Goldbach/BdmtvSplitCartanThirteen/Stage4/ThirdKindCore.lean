import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.PadicIntegrals

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Foundation 6a: 7-Adic Lift of `A_inf` / `Ser5`, Symmetric Bidifferential, and Cocycle Identity

Provides the pure algebraic core for `Stage4/ThirdKindDiff.lean` with ZERO dependency on
Stage 2 Divisors/HeckeData:
1. 7-adic lifts `AInfZ7`, `AInfQ7`, `AInfF7` of `DeRhamBasis.AInf`, `Ser2Z7` / `Ser5Z7` of
   `DeRhamBasis.Ser5`, explicit `invAInfZ7` via `4 × 4` multiplication matrix adjugates,
   and lifted symplectic cup product `cupInfZ7` / `cupInf2Z7` satisfying
   `cupInfZ7 (omegaSerZ7 i) (etaSerZ7 j) = δ_{ij}` and `cupInfZ7 (etaSerZ7 i) (etaSerZ7 j) = 0`.
2. Exact canonical symmetric `(3, 3)` bidifferential numerators `phi0XY, phi0YZ, phi0ZX` (pure
   integer polynomials), the 6-entry symmetric normalization matrix `bilAW` (denominator `etaDen`),
   and exact chart-compatibility identities modulo `(Q_f(R), Q_f(S))`.
3. Universal degree-4 polynomial cocycle identity `cocycle_poly_identity_universal` valid over
   ANY commutative `R`-algebra `S` (including `Ser2Z7` and `PowerSeries ℤ_[7]`) for all generic
   and collinear configurations.
-/

namespace BdmtvSplitCartan13.Stage4

/-! ## Section 1: `ratToZ7`, 7-Adic Lifts `AInfQ7` / `AInfZ7` / `AInfF7`, `Ser2Z7`, `Ser5Z7` -/

theorem norm_ratCast_le_one_of_not_dvd (q : ℚ) (hq : ¬ (7 ∣ q.den)) :
    ‖(q : ℚ_[7])‖ ≤ 1 := by
  have hden_norm : ‖(q.den : ℚ_[7])‖ = 1 := by
    have hunit : IsUnit (q.den : ℤ_[7]) :=
      (isUnit_iff_toZMod_ne_zero _).mpr (by
        rw [map_natCast]; intro h; exact hq ((ZMod.natCast_eq_zero_iff q.den 7).mp h))
    have h1 := PadicInt.isUnit_iff.mp hunit
    simpa [PadicInt.norm_def, PadicInt.coe_natCast] using h1
  have hnum_le : ‖(q.num : ℚ_[7])‖ ≤ 1 := by
    have h1 := PadicInt.norm_le_one (q.num : ℤ_[7])
    simpa [PadicInt.norm_def, PadicInt.coe_intCast] using h1
  rw [Rat.cast_def, norm_div, hden_norm, div_one]
  exact hnum_le

/-- Canonical `ℤ_[7]` lift of any rational `q : ℚ` whose denominator is coprime to `7`. -/
noncomputable def ratToZ7 (q : ℚ) (hq : ¬ (7 ∣ q.den)) : ℤ_[7] :=
  ⟨(q : ℚ_[7]), norm_ratCast_le_one_of_not_dvd q hq⟩

theorem coe_ratToZ7 (q : ℚ) (hq : ¬ (7 ∣ q.den)) : (ratToZ7 q hq : ℚ_[7]) = (q : ℚ_[7]) := rfl

theorem not_seven_dvd_den_of_mul_eq_int {q : ℚ} {n : ℕ} {m : ℤ}
    (h : q * (n : ℚ) = (m : ℚ)) (hn : ¬ (7 ∣ n)) : ¬ (7 ∣ q.den) := by
  intro h7
  have hmul : (q.num : ℚ) * (n : ℚ) = (m : ℚ) * (q.den : ℚ) := by
    have hq : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
    calc (q.num : ℚ) * (n : ℚ) = (q * (q.den : ℚ)) * (n : ℚ) := by rw [hq]
      _ = (q * (n : ℚ)) * (q.den : ℚ) := by ring
      _ = (m : ℚ) * (q.den : ℚ) := by rw [h]
  have hz : q.num * (n : ℤ) = m * (q.den : ℤ) := by exact_mod_cast hmul
  have hdvd : (q.den : ℤ) ∣ q.num * (n : ℤ) := ⟨m, by linarith⟩
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change Nat.gcd (q.den : ℤ).natAbs q.num.natAbs = 1
    simpa using q.reduced.symm.gcd_eq_one
  have hdn : (q.den : ℤ) ∣ (n : ℤ) := hcop.dvd_of_dvd_mul_left hdvd
  exact hn (dvd_trans h7 (Int.natCast_dvd_natCast.mp hdn))

theorem not_seven_dvd_den_zero : ¬ (7 ∣ (0 : ℚ).den) := by decide
theorem not_seven_dvd_den_one : ¬ (7 ∣ (1 : ℚ).den) := by decide
theorem not_seven_dvd_den_neg {a : ℚ} (ha : ¬ (7 ∣ a.den)) : ¬ (7 ∣ (-a).den) := by simpa using ha

theorem not_seven_dvd_den_add {a b : ℚ} (ha : ¬ (7 ∣ a.den)) (hb : ¬ (7 ∣ b.den)) :
    ¬ (7 ∣ (a + b).den) := by
  intro h7
  have h7mul : 7 ∣ a.den * b.den := dvd_trans h7 (Rat.add_den_dvd a b)
  rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 7)).mp h7mul with h | h
  · exact ha h
  · exact hb h

theorem not_seven_dvd_den_sub {a b : ℚ} (ha : ¬ (7 ∣ a.den)) (hb : ¬ (7 ∣ b.den)) :
    ¬ (7 ∣ (a - b).den) := by
  rw [sub_eq_add_neg]; exact not_seven_dvd_den_add ha (not_seven_dvd_den_neg hb)

theorem not_seven_dvd_den_mul {a b : ℚ} (ha : ¬ (7 ∣ a.den)) (hb : ¬ (7 ∣ b.den)) :
    ¬ (7 ∣ (a * b).den) := by
  intro h7
  have h7mul : 7 ∣ a.den * b.den := dvd_trans h7 (Rat.mul_den_dvd a b)
  rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 7)).mp h7mul with h | h
  · exact ha h
  · exact hb h

theorem not_seven_dvd_den_intCast (z : ℤ) : ¬ (7 ∣ (z : ℚ).den) := by simp
theorem not_seven_dvd_den_natCast (n : ℕ) : ¬ (7 ∣ (n : ℚ).den) := by simp
theorem not_seven_dvd_den_ofNat (n : ℕ) [n.AtLeastTwo] : ¬ (7 ∣ (OfNat.ofNat n : ℚ).den) := by
  change ¬ (7 ∣ (n : ℚ).den); simp

noncomputable def inv2Z7 : ℤ_[7] := invOfToZModNeZero (2 : ℤ_[7]) (by rw [map_ofNat]; decide)
noncomputable def inv4Z7 : ℤ_[7] := invOfToZModNeZero (4 : ℤ_[7]) (by rw [map_ofNat]; decide)
noncomputable def inv16Z7 : ℤ_[7] := invOfToZModNeZero (16 : ℤ_[7]) (by rw [map_ofNat]; decide)
noncomputable def inv64Z7 : ℤ_[7] := invOfToZModNeZero (64 : ℤ_[7]) (by rw [map_ofNat]; decide)

theorem two_mul_inv2Z7 : (2 : ℤ_[7]) * inv2Z7 = 1 :=
  mul_invOfToZModNeZero (2 : ℤ_[7]) (by rw [map_ofNat]; decide)
theorem four_mul_inv4Z7 : (4 : ℤ_[7]) * inv4Z7 = 1 :=
  mul_invOfToZModNeZero (4 : ℤ_[7]) (by rw [map_ofNat]; decide)
theorem sixteen_mul_inv16Z7 : (16 : ℤ_[7]) * inv16Z7 = 1 :=
  mul_invOfToZModNeZero (16 : ℤ_[7]) (by rw [map_ofNat]; decide)
theorem sixtyfour_mul_inv64Z7 : (64 : ℤ_[7]) * inv64Z7 = 1 :=
  mul_invOfToZModNeZero (64 : ℤ_[7]) (by rw [map_ofNat]; decide)

theorem coe_inv2Z7 : (inv2Z7 : ℚ_[7]) = 1 / 2 := by
  have h := congrArg (fun a : ℤ_[7] => (a : ℚ_[7])) two_mul_inv2Z7
  rw [PadicInt.coe_mul, padicInt_coe_ofNat 2, PadicInt.coe_one] at h
  have hne : (2 : ℚ_[7]) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hne; rw [h]; norm_num

theorem coe_inv4Z7 : (inv4Z7 : ℚ_[7]) = 1 / 4 := by
  have h := congrArg (fun a : ℤ_[7] => (a : ℚ_[7])) four_mul_inv4Z7
  rw [PadicInt.coe_mul, padicInt_coe_ofNat 4, PadicInt.coe_one] at h
  have hne : (4 : ℚ_[7]) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hne; rw [h]; norm_num

theorem coe_inv16Z7 : (inv16Z7 : ℚ_[7]) = 1 / 16 := by
  have h := congrArg (fun a : ℤ_[7] => (a : ℚ_[7])) sixteen_mul_inv16Z7
  rw [PadicInt.coe_mul, padicInt_coe_ofNat 16, PadicInt.coe_one] at h
  have hne : (16 : ℚ_[7]) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hne; rw [h]; norm_num

theorem coe_inv64Z7 : (inv64Z7 : ℚ_[7]) = 1 / 64 := by
  have h := congrArg (fun a : ℤ_[7] => (a : ℚ_[7])) sixtyfour_mul_inv64Z7
  rw [PadicInt.coe_mul, padicInt_coe_ofNat 64, PadicInt.coe_one] at h
  have hne : (64 : ℚ_[7]) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hne; rw [h]; norm_num

/-! ### 7-Adic Expansion Algebras `AInfQ7`, `AInfZ7`, `AInfF7` -/

/-- The `ℚ_[7]`-algebra `ℚ_[7][α] / (Q_inf(α))`. -/
structure AInfQ7 where
  c0 : ℚ_[7]
  c1 : ℚ_[7]
  c2 : ℚ_[7]
  c3 : ℚ_[7]

theorem AInfQ7.ext {x y : AInfQ7} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; cases h3; rfl

namespace AInfQ7
noncomputable section

def ofQ7 (q : ℚ_[7]) : AInfQ7 := ⟨q, 0, 0, 0⟩
def alpha : AInfQ7 := ⟨0, 1, 0, 0⟩
def zero : AInfQ7 := ⟨0, 0, 0, 0⟩
def one : AInfQ7 := ⟨1, 0, 0, 0⟩
def neg (a : AInfQ7) : AInfQ7 := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩
def sum (a b : AInfQ7) : AInfQ7 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩
def diff (a b : AInfQ7) : AInfQ7 := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩
def scale (q : ℚ_[7]) (a : AInfQ7) : AInfQ7 := ⟨q * a.c0, q * a.c1, q * a.c2, q * a.c3⟩

def mul (a b : AInfQ7) : AInfQ7 :=
  let p0 := a.c0 * b.c0
  let p1 := a.c0 * b.c1 + a.c1 * b.c0
  let p2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let p3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let p4 := a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1
  let p5 := a.c2 * b.c3 + a.c3 * b.c2
  let p6 := a.c3 * b.c3
  ⟨p0 + (5 / 4) * p4 - (5 / 16) * p5 + (265 / 64) * p6,
   p1 + (17 / 4) * p4 + (3 / 16) * p5 + (881 / 64) * p6,
   p2 + (13 / 4) * p4 + (55 / 16) * p5 + (701 / 64) * p6,
   p3 - (1 / 4) * p4 + (53 / 16) * p5 + (167 / 64) * p6⟩

instance : Zero AInfQ7 := ⟨zero⟩
instance : One AInfQ7 := ⟨one⟩
instance : Add AInfQ7 := ⟨sum⟩
instance : Neg AInfQ7 := ⟨neg⟩
instance : Sub AInfQ7 := ⟨diff⟩
instance : Mul AInfQ7 := ⟨mul⟩
instance : NatCast AInfQ7 := ⟨fun n => ofQ7 n⟩
instance : IntCast AInfQ7 := ⟨fun z => ofQ7 z⟩

@[simp] lemma zero_c0 : (0 : AInfQ7).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : AInfQ7).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : AInfQ7).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : AInfQ7).c3 = 0 := rfl
@[simp] lemma one_c0 : (1 : AInfQ7).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : AInfQ7).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : AInfQ7).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : AInfQ7).c3 = 0 := rfl
@[simp] lemma sum_c0 (a b : AInfQ7) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma sum_c1 (a b : AInfQ7) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma sum_c2 (a b : AInfQ7) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma sum_c3 (a b : AInfQ7) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] lemma neg_c0 (a : AInfQ7) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : AInfQ7) : (-a).c1 = -a.c1 := rfl
@[simp] lemma neg_c2 (a : AInfQ7) : (-a).c2 = -a.c2 := rfl
@[simp] lemma neg_c3 (a : AInfQ7) : (-a).c3 = -a.c3 := rfl
@[simp] lemma sub_c0 (a b : AInfQ7) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : AInfQ7) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma sub_c2 (a b : AInfQ7) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma sub_c3 (a b : AInfQ7) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] lemma ofQ7_c0 (q : ℚ_[7]) : (ofQ7 q).c0 = q := rfl
@[simp] lemma ofQ7_c1 (q : ℚ_[7]) : (ofQ7 q).c1 = 0 := rfl
@[simp] lemma ofQ7_c2 (q : ℚ_[7]) : (ofQ7 q).c2 = 0 := rfl
@[simp] lemma ofQ7_c3 (q : ℚ_[7]) : (ofQ7 q).c3 = 0 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : AInfQ7).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : AInfQ7).c1 = 0 := rfl
@[simp] lemma natCast_c2 (n : ℕ) : (n : AInfQ7).c2 = 0 := rfl
@[simp] lemma natCast_c3 (n : ℕ) : (n : AInfQ7).c3 = 0 := rfl
@[simp] lemma intCast_c0 (z : ℤ) : (z : AInfQ7).c0 = z := rfl
@[simp] lemma intCast_c1 (z : ℤ) : (z : AInfQ7).c1 = 0 := rfl
@[simp] lemma intCast_c2 (z : ℤ) : (z : AInfQ7).c2 = 0 := rfl
@[simp] lemma intCast_c3 (z : ℤ) : (z : AInfQ7).c3 = 0 := rfl

lemma mul_c0 (a b : AInfQ7) : (a * b).c0 =
    a.c0 * b.c0 + (5 / 4) * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    - (5 / 16) * (a.c2 * b.c3 + a.c3 * b.c2) + (265 / 64) * (a.c3 * b.c3) := rfl
lemma mul_c1 (a b : AInfQ7) : (a * b).c1 =
    (a.c0 * b.c1 + a.c1 * b.c0) + (17 / 4) * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    + (3 / 16) * (a.c2 * b.c3 + a.c3 * b.c2) + (881 / 64) * (a.c3 * b.c3) := rfl
lemma mul_c2 (a b : AInfQ7) : (a * b).c2 =
    (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) + (13 / 4) * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    + (55 / 16) * (a.c2 * b.c3 + a.c3 * b.c2) + (701 / 64) * (a.c3 * b.c3) := rfl
lemma mul_c3 (a b : AInfQ7) : (a * b).c3 =
    (a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0)
    - (1 / 4) * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    + (53 / 16) * (a.c2 * b.c3 + a.c3 * b.c2) + (167 / 64) * (a.c3 * b.c3) := rfl

instance : CommRing AInfQ7 :=
  { zero_add := fun a => by apply AInfQ7.ext <;> simp, add_zero := fun a => by apply AInfQ7.ext <;> simp,
    nsmul := nsmulRec, add_assoc := fun a b c => by apply AInfQ7.ext <;> simp <;> ring,
    zsmul := zsmulRec, add_comm := fun a b => by apply AInfQ7.ext <;> simp <;> ring,
    natCast := Nat.cast, natCast_zero := by apply AInfQ7.ext <;> simp,
    natCast_succ := fun n => by apply AInfQ7.ext <;> simp,
    intCast := Int.cast, intCast_ofNat := fun n => by apply AInfQ7.ext <;> simp,
    intCast_negSucc := fun n => by apply AInfQ7.ext <;> simp,
    neg_add_cancel := fun a => by apply AInfQ7.ext <;> simp,
    left_distrib := fun a b c => by apply AInfQ7.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring,
    right_distrib := fun a b c => by apply AInfQ7.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring,
    zero_mul := fun a => by apply AInfQ7.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3],
    mul_zero := fun a => by apply AInfQ7.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3],
    mul_assoc := fun a b c => by apply AInfQ7.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring,
    one_mul := fun a => by apply AInfQ7.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3],
    mul_one := fun a => by apply AInfQ7.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3],
    mul_comm := fun a b => by apply AInfQ7.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring,
    sub_eq_add_neg := fun a b => by apply AInfQ7.ext <;> simp [sub_eq_add_neg] }

def trace (x : AInfQ7) : ℚ_[7] :=
  4 * x.c0 - (1 / 4) * x.c1 + (105 / 16) * x.c2 + (659 / 64) * x.c3

theorem trace_zero : (0 : AInfQ7).trace = 0 := by simp [trace]
theorem trace_add (a b : AInfQ7) : (a + b).trace = a.trace + b.trace := by simp [trace]; ring
theorem trace_scale (q : ℚ_[7]) (a : AInfQ7) : (scale q a).trace = q * a.trace := by simp [trace, scale]; ring

end
end AInfQ7

/-- Canonical ring homomorphism `AInf →+* AInfQ7`. -/
noncomputable def ofAInfQ7 : AInf →+* AInfQ7 where
  toFun a := ⟨(a.c0 : ℚ_[7]), (a.c1 : ℚ_[7]), (a.c2 : ℚ_[7]), (a.c3 : ℚ_[7])⟩
  map_one' := by apply AInfQ7.ext <;> simp
  map_mul' a b := by
    apply AInfQ7.ext <;>
      simp [AInf.mul_c0, AInf.mul_c1, AInf.mul_c2, AInf.mul_c3,
        AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
  map_zero' := by apply AInfQ7.ext <;> simp
  map_add' a b := by apply AInfQ7.ext <;> simp

theorem trace_ofAInfQ7 (a : AInf) : (ofAInfQ7 a).trace = (a.trace : ℚ_[7]) := by
  simp [AInf.trace, AInfQ7.trace, ofAInfQ7]

/-- The `ℤ_[7]`-algebra `ℤ_[7][α] / (Q_inf(α))`. -/
structure AInfZ7 where
  c0 : ℤ_[7]
  c1 : ℤ_[7]
  c2 : ℤ_[7]
  c3 : ℤ_[7]

theorem AInfZ7.ext {x y : AInfZ7} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; cases h3; rfl

namespace AInfZ7
noncomputable section

def ofZ7 (q : ℤ_[7]) : AInfZ7 := ⟨q, 0, 0, 0⟩
def alpha : AInfZ7 := ⟨0, 1, 0, 0⟩
def zero : AInfZ7 := ⟨0, 0, 0, 0⟩
def one : AInfZ7 := ⟨1, 0, 0, 0⟩
def neg (a : AInfZ7) : AInfZ7 := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩
def sum (a b : AInfZ7) : AInfZ7 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩
def diff (a b : AInfZ7) : AInfZ7 := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩
def scale (q : ℤ_[7]) (a : AInfZ7) : AInfZ7 := ⟨q * a.c0, q * a.c1, q * a.c2, q * a.c3⟩

def mul (a b : AInfZ7) : AInfZ7 :=
  let p0 := a.c0 * b.c0
  let p1 := a.c0 * b.c1 + a.c1 * b.c0
  let p2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let p3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let p4 := a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1
  let p5 := a.c2 * b.c3 + a.c3 * b.c2
  let p6 := a.c3 * b.c3
  ⟨p0 + 5 * inv4Z7 * p4 - 5 * inv16Z7 * p5 + 265 * inv64Z7 * p6,
   p1 + 17 * inv4Z7 * p4 + 3 * inv16Z7 * p5 + 881 * inv64Z7 * p6,
   p2 + 13 * inv4Z7 * p4 + 55 * inv16Z7 * p5 + 701 * inv64Z7 * p6,
   p3 - inv4Z7 * p4 + 53 * inv16Z7 * p5 + 167 * inv64Z7 * p6⟩

instance : Zero AInfZ7 := ⟨zero⟩
instance : One AInfZ7 := ⟨one⟩
instance : Add AInfZ7 := ⟨sum⟩
instance : Neg AInfZ7 := ⟨neg⟩
instance : Sub AInfZ7 := ⟨diff⟩
instance : Mul AInfZ7 := ⟨mul⟩
instance : NatCast AInfZ7 := ⟨fun n => ofZ7 n⟩
instance : IntCast AInfZ7 := ⟨fun z => ofZ7 z⟩

@[simp] lemma zero_c0 : (0 : AInfZ7).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : AInfZ7).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : AInfZ7).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : AInfZ7).c3 = 0 := rfl
@[simp] lemma one_c0 : (1 : AInfZ7).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : AInfZ7).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : AInfZ7).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : AInfZ7).c3 = 0 := rfl
@[simp] lemma sum_c0 (a b : AInfZ7) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma sum_c1 (a b : AInfZ7) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma sum_c2 (a b : AInfZ7) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma sum_c3 (a b : AInfZ7) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] lemma neg_c0 (a : AInfZ7) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : AInfZ7) : (-a).c1 = -a.c1 := rfl
@[simp] lemma neg_c2 (a : AInfZ7) : (-a).c2 = -a.c2 := rfl
@[simp] lemma neg_c3 (a : AInfZ7) : (-a).c3 = -a.c3 := rfl
@[simp] lemma sub_c0 (a b : AInfZ7) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : AInfZ7) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma sub_c2 (a b : AInfZ7) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma sub_c3 (a b : AInfZ7) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] lemma ofZ7_c0 (q : ℤ_[7]) : (ofZ7 q).c0 = q := rfl
@[simp] lemma ofZ7_c1 (q : ℤ_[7]) : (ofZ7 q).c1 = 0 := rfl
@[simp] lemma ofZ7_c2 (q : ℤ_[7]) : (ofZ7 q).c2 = 0 := rfl
@[simp] lemma ofZ7_c3 (q : ℤ_[7]) : (ofZ7 q).c3 = 0 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : AInfZ7).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : AInfZ7).c1 = 0 := rfl
@[simp] lemma natCast_c2 (n : ℕ) : (n : AInfZ7).c2 = 0 := rfl
@[simp] lemma natCast_c3 (n : ℕ) : (n : AInfZ7).c3 = 0 := rfl
@[simp] lemma intCast_c0 (z : ℤ) : (z : AInfZ7).c0 = z := rfl
@[simp] lemma intCast_c1 (z : ℤ) : (z : AInfZ7).c1 = 0 := rfl
@[simp] lemma intCast_c2 (z : ℤ) : (z : AInfZ7).c2 = 0 := rfl
@[simp] lemma intCast_c3 (z : ℤ) : (z : AInfZ7).c3 = 0 := rfl

lemma mul_c0 (a b : AInfZ7) : (a * b).c0 =
    a.c0 * b.c0 + 5 * inv4Z7 * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    - 5 * inv16Z7 * (a.c2 * b.c3 + a.c3 * b.c2) + 265 * inv64Z7 * (a.c3 * b.c3) := rfl
lemma mul_c1 (a b : AInfZ7) : (a * b).c1 =
    (a.c0 * b.c1 + a.c1 * b.c0) + 17 * inv4Z7 * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    + 3 * inv16Z7 * (a.c2 * b.c3 + a.c3 * b.c2) + 881 * inv64Z7 * (a.c3 * b.c3) := rfl
lemma mul_c2 (a b : AInfZ7) : (a * b).c2 =
    (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) + 13 * inv4Z7 * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    + 55 * inv16Z7 * (a.c2 * b.c3 + a.c3 * b.c2) + 701 * inv64Z7 * (a.c3 * b.c3) := rfl
lemma mul_c3 (a b : AInfZ7) : (a * b).c3 =
    (a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0)
    - inv4Z7 * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    + 53 * inv16Z7 * (a.c2 * b.c3 + a.c3 * b.c2) + 167 * inv64Z7 * (a.c3 * b.c3) := rfl

def coeQ7 (a : AInfZ7) : AInfQ7 := ⟨a.c0, a.c1, a.c2, a.c3⟩

theorem coeQ7_injective : Function.Injective coeQ7 := by
  intro a b h
  exact AInfZ7.ext
    (PadicInt.coe_inj.mp (congrArg AInfQ7.c0 h))
    (PadicInt.coe_inj.mp (congrArg AInfQ7.c1 h))
    (PadicInt.coe_inj.mp (congrArg AInfQ7.c2 h))
    (PadicInt.coe_inj.mp (congrArg AInfQ7.c3 h))

lemma coeQ7_zero : coeQ7 0 = 0 := by apply AInfQ7.ext <;> simp [coeQ7]
lemma coeQ7_one : coeQ7 1 = 1 := by apply AInfQ7.ext <;> simp [coeQ7]
lemma coeQ7_add (a b : AInfZ7) : coeQ7 (a + b) = coeQ7 a + coeQ7 b := by
  apply AInfQ7.ext <;> simp [coeQ7]
lemma coeQ7_neg (a : AInfZ7) : coeQ7 (-a) = -coeQ7 a := by
  apply AInfQ7.ext <;> simp [coeQ7]
lemma coeQ7_sub (a b : AInfZ7) : coeQ7 (a - b) = coeQ7 a - coeQ7 b := by
  apply AInfQ7.ext <;> simp [coeQ7]
lemma coeQ7_mul (a b : AInfZ7) : coeQ7 (a * b) = coeQ7 a * coeQ7 b := by
  apply AInfQ7.ext
  · simp only [coeQ7, mul_c0, AInfQ7.mul_c0, PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul,
      padicInt_coe_ofNat 5, padicInt_coe_ofNat 265, coe_inv4Z7, coe_inv16Z7, coe_inv64Z7]; ring
  · simp only [coeQ7, mul_c1, AInfQ7.mul_c1, PadicInt.coe_add, PadicInt.coe_mul,
      padicInt_coe_ofNat 17, padicInt_coe_ofNat 3, padicInt_coe_ofNat 881, coe_inv4Z7, coe_inv16Z7, coe_inv64Z7]; ring
  · simp only [coeQ7, mul_c2, AInfQ7.mul_c2, PadicInt.coe_add, PadicInt.coe_mul,
      padicInt_coe_ofNat 13, padicInt_coe_ofNat 55, padicInt_coe_ofNat 701, coe_inv4Z7, coe_inv16Z7, coe_inv64Z7]; ring
  · simp only [coeQ7, mul_c3, AInfQ7.mul_c3, PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul,
      padicInt_coe_ofNat 53, padicInt_coe_ofNat 167, coe_inv4Z7, coe_inv16Z7, coe_inv64Z7]; ring

instance : CommRing AInfZ7 :=
  { zero_add := fun a => by apply AInfZ7.ext <;> simp, add_zero := fun a => by apply AInfZ7.ext <;> simp,
    nsmul := nsmulRec, add_assoc := fun a b c => by apply AInfZ7.ext <;> simp <;> ring,
    zsmul := zsmulRec, add_comm := fun a b => by apply AInfZ7.ext <;> simp <;> ring,
    natCast := Nat.cast, natCast_zero := by apply AInfZ7.ext <;> simp,
    natCast_succ := fun n => by apply AInfZ7.ext <;> simp,
    intCast := Int.cast, intCast_ofNat := fun n => by apply AInfZ7.ext <;> simp,
    intCast_negSucc := fun n => by apply AInfZ7.ext <;> simp,
    neg_add_cancel := fun a => by apply AInfZ7.ext <;> simp,
    left_distrib := fun a b c => coeQ7_injective (by simp only [coeQ7_mul, coeQ7_add]; ring),
    right_distrib := fun a b c => coeQ7_injective (by simp only [coeQ7_mul, coeQ7_add]; ring),
    zero_mul := fun a => coeQ7_injective (by simp only [coeQ7_mul, coeQ7_zero, zero_mul]),
    mul_zero := fun a => coeQ7_injective (by simp only [coeQ7_mul, coeQ7_zero, mul_zero]),
    mul_assoc := fun a b c => coeQ7_injective (by simp only [coeQ7_mul]; ring),
    one_mul := fun a => coeQ7_injective (by simp only [coeQ7_mul, coeQ7_one, one_mul]),
    mul_one := fun a => coeQ7_injective (by simp only [coeQ7_mul, coeQ7_one, mul_one]),
    mul_comm := fun a b => coeQ7_injective (by simp only [coeQ7_mul]; ring),
    sub_eq_add_neg := fun a b => by apply AInfZ7.ext <;> simp [sub_eq_add_neg] }

/-- Canonical injective ring homomorphism `AInfZ7 →+* AInfQ7`. -/
def coeHom : AInfZ7 →+* AInfQ7 where
  toFun := coeQ7
  map_one' := coeQ7_one
  map_mul' := coeQ7_mul
  map_zero' := coeQ7_zero
  map_add' := coeQ7_add

def trace (x : AInfZ7) : ℤ_[7] :=
  4 * x.c0 - inv4Z7 * x.c1 + 105 * inv16Z7 * x.c2 + 659 * inv64Z7 * x.c3

theorem coe_trace (x : AInfZ7) : (x.trace : ℚ_[7]) = (coeQ7 x).trace := by
  simp only [trace, AInfQ7.trace, coeQ7, PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul,
    padicInt_coe_ofNat 4, padicInt_coe_ofNat 105, padicInt_coe_ofNat 659,
    coe_inv4Z7, coe_inv16Z7, coe_inv64Z7]
  ring

theorem trace_zero : (0 : AInfZ7).trace = 0 :=
  PadicInt.coe_inj.mp (by rw [coe_trace, coeQ7_zero, AInfQ7.trace_zero, PadicInt.coe_zero])

theorem trace_add (a b : AInfZ7) : (a + b).trace = a.trace + b.trace :=
  PadicInt.coe_inj.mp (by rw [coe_trace, coeQ7_add, AInfQ7.trace_add, PadicInt.coe_add, coe_trace, coe_trace])

theorem trace_scale (q : ℤ_[7]) (a : AInfZ7) : (scale q a).trace = q * a.trace := by
  apply PadicInt.coe_inj.mp
  rw [coe_trace, PadicInt.coe_mul, coe_trace]
  change (AInfQ7.scale (q : ℚ_[7]) (coeQ7 a)).trace = _
  rw [AInfQ7.trace_scale]

theorem scale_eq_ofZ7_mul (q : ℤ_[7]) (a : AInfZ7) : scale q a = ofZ7 q * a := by
  apply coeQ7_injective
  rw [coeQ7_mul]
  apply AInfQ7.ext <;> simp [coeQ7, scale, ofZ7, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]

def basis : Fin 4 → AInfZ7
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩

def coord (a : AInfZ7) : Fin 4 → ℤ_[7]
  | 0 => a.c0
  | 1 => a.c1
  | 2 => a.c2
  | 3 => a.c3

def ofVec (v : Fin 4 → ℤ_[7]) : AInfZ7 := ⟨v 0, v 1, v 2, v 3⟩

def mulMat (a : AInfZ7) : Matrix (Fin 4) (Fin 4) ℤ_[7] :=
  Matrix.of fun i j => coord (a * basis j) i

theorem mulVec_mulMat (a b : AInfZ7) :
    (mulMat a).mulVec (coord b) = coord (a * b) := by
  have hb : b = ofZ7 b.c0 * basis 0 + ofZ7 b.c1 * basis 1 + ofZ7 b.c2 * basis 2 + ofZ7 b.c3 * basis 3 := by
    apply coeQ7_injective
    simp only [coeQ7_add, coeQ7_mul]
    apply AInfQ7.ext <;>
      simp [coeQ7, ofZ7, basis, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
  have hab : a * b = ofZ7 b.c0 * (a * basis 0) + ofZ7 b.c1 * (a * basis 1)
      + ofZ7 b.c2 * (a * basis 2) + ofZ7 b.c3 * (a * basis 3) := by
    conv_lhs => rw [hb]
    ring
  funext i
  rw [hab]
  have hsc : ∀ (q : ℤ_[7]) (x : AInfZ7), coord (ofZ7 q * x) i = q * coord x i := fun q x => by
    rw [← scale_eq_ofZ7_mul]; fin_cases i <;> rfl
  have hadd : ∀ (x y : AInfZ7), coord (x + y) i = coord x i + coord y i := fun x y => by
    fin_cases i <;> rfl
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, mulMat, Matrix.of_apply, hadd, hsc]
  simp only [coord]
  ring

def invOfDetNeZero (a : AInfZ7) (hdet : PadicInt.toZMod (mulMat a).det ≠ 0) : AInfZ7 :=
  let dInv := invOfToZModNeZero (mulMat a).det hdet
  ofVec ((dInv • (mulMat a).adjugate).mulVec (coord 1))

theorem mul_invOfDetNeZero (a : AInfZ7) (hdet : PadicInt.toZMod (mulMat a).det ≠ 0) :
    a * invOfDetNeZero a hdet = 1 := by
  have hcoord : coord (a * invOfDetNeZero a hdet) = coord 1 := by
    rw [← mulVec_mulMat]
    change (mulMat a).mulVec ((invOfToZModNeZero (mulMat a).det hdet • (mulMat a).adjugate).mulVec (coord 1)) = coord 1
    rw [Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
      invOfToZModNeZero_mul, one_smul, Matrix.one_mulVec]
  exact AInfZ7.ext (congrFun hcoord 0) (congrFun hcoord 1) (congrFun hcoord 2) (congrFun hcoord 3)

theorem invOfDetNeZero_mul (a : AInfZ7) (hdet : PadicInt.toZMod (mulMat a).det ≠ 0) :
    invOfDetNeZero a hdet * a = 1 := by
  rw [mul_comm, mul_invOfDetNeZero]

theorem isUnit_of_det_ne_zero (a : AInfZ7) (hdet : PadicInt.toZMod (mulMat a).det ≠ 0) :
    IsUnit a :=
  ⟨⟨a, invOfDetNeZero a hdet, mul_invOfDetNeZero a hdet, invOfDetNeZero_mul a hdet⟩, rfl⟩

end
end AInfZ7

/-- The finite field `𝔽_7[α] / (Q_inf(α)) ≅ 𝔽_{7^4}` (`4⁻¹ = 2, 16⁻¹ = 4, 64⁻¹ = 1` in `ZMod 7`). -/
structure AInfF7 where
  c0 : ZMod 7
  c1 : ZMod 7
  c2 : ZMod 7
  c3 : ZMod 7
  deriving DecidableEq

theorem AInfF7.ext {x y : AInfF7} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; cases h3; rfl

namespace AInfF7

def mul (a b : AInfF7) : AInfF7 :=
  let p0 := a.c0 * b.c0
  let p1 := a.c0 * b.c1 + a.c1 * b.c0
  let p2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let p3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let p4 := a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1
  let p5 := a.c2 * b.c3 + a.c3 * b.c2
  let p6 := a.c3 * b.c3
  ⟨p0 + 3 * p4 - 6 * p5 + 6 * p6,
   p1 + 6 * p4 + 5 * p5 + 6 * p6,
   p2 + 5 * p4 + 3 * p5 + 1 * p6,
   p3 - 2 * p4 + 2 * p5 + 6 * p6⟩

def basis : Fin 4 → AInfF7
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩

def coord (a : AInfF7) : Fin 4 → ZMod 7
  | 0 => a.c0
  | 1 => a.c1
  | 2 => a.c2
  | 3 => a.c3

def mulMat (a : AInfF7) : Matrix (Fin 4) (Fin 4) (ZMod 7) :=
  Matrix.of fun i j => coord (mul a (basis j)) i

/-- Explicit 30-term norm polynomial `det(mulMat ⟨a, b, c, d⟩)` over `ZMod 7`. -/
def detPoly (a b c d : ZMod 7) : ZMod 7 :=
  a ^ 4 - 2 * a ^ 3 * b + a ^ 3 * d + 2 * a ^ 2 * b ^ 2 - a ^ 2 * b * c + a ^ 2 * c ^ 2
  - 3 * a ^ 2 * c * d + 2 * a ^ 2 * d ^ 2 - a * b ^ 3 + a * b ^ 2 * d + a * b * c ^ 2
  - a * b * c * d + 3 * a * b * d ^ 2 - a * c ^ 3 - a * c ^ 2 * d - 2 * a * c * d ^ 2
  - 3 * a * d ^ 3 - 3 * b ^ 4 - b ^ 3 * c + b ^ 2 * c ^ 2 + 3 * b ^ 2 * c * d
  - 3 * b ^ 2 * d ^ 2 + 3 * b * c ^ 3 - 3 * b * c * d ^ 2 + 3 * b * d ^ 3 + 2 * c ^ 4
  + 3 * c ^ 3 * d - 3 * c ^ 2 * d ^ 2 - 2 * c * d ^ 3 + d ^ 4

lemma det_mulMat_eq_detPoly (x : AInfF7) :
    (mulMat x).det = detPoly x.c0 x.c1 x.c2 x.c3 := by
  apply sub_eq_zero.mp
  have hid : (mulMat x).det - detPoly x.c0 x.c1 x.c2 x.c3 =
      (7 : ZMod 7) * (x.c0 ^ 3 * x.c2 + 2 * x.c0 ^ 3 * x.c3 - x.c0 ^ 2 * x.c1 ^ 2 - 2 * x.c0 ^ 2 * x.c1 * x.c2 - 4 * x.c0 ^ 2 * x.c1 * x.c3 + x.c0 ^ 2 * x.c2 ^ 2 + 9 * x.c0 ^ 2 * x.c2 * x.c3 + 7 * x.c0 ^ 2 * x.c3 ^ 2 + x.c0 * x.c1 ^ 3 + 2 * x.c0 * x.c1 ^ 2 * x.c2 + 3 * x.c0 * x.c1 ^ 2 * x.c3 - 5 * x.c0 * x.c1 * x.c2 ^ 2 - 3 * x.c0 * x.c1 * x.c2 * x.c3 - 15 * x.c0 * x.c1 * x.c3 ^ 2 - 2 * x.c0 * x.c2 ^ 2 * x.c3 + 16 * x.c0 * x.c2 * x.c3 ^ 2 - x.c0 * x.c3 ^ 3 + x.c1 ^ 3 * x.c2 - x.c1 ^ 2 * x.c2 ^ 2 + 15 * x.c1 ^ 2 * x.c2 * x.c3 - 3 * x.c1 ^ 2 * x.c3 ^ 2 - 6 * x.c1 * x.c2 ^ 3 - 18 * x.c1 * x.c2 ^ 2 * x.c3 + 9 * x.c1 * x.c2 * x.c3 ^ 2 - 39 * x.c1 * x.c3 ^ 3 + 7 * x.c2 ^ 4 - 3 * x.c2 ^ 3 * x.c3 - 9 * x.c2 ^ 2 * x.c3 ^ 2 + 68 * x.c2 * x.c3 ^ 3 + 32 * x.c3 ^ 4) := by
    simp only [Matrix.det_succ_row_zero, Matrix.det_fin_zero, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.succAbove, Matrix.submatrix_apply,
      mulMat, Matrix.of_apply, coord, mul, basis, detPoly]
    norm_num [Fin.lt_def]
    ring
  rw [hid, show (7 : ZMod 7) = 0 by decide, zero_mul]

private lemma detPoly_homog (t a b c d : ZMod 7) :
    detPoly (t * a) (t * b) (t * c) (t * d) = t ^ 4 * detPoly a b c d := by
  unfold detPoly; ring

private lemma detPoly_1 (b c d : ZMod 7) : detPoly 1 b c d ≠ 0 := by
  revert b c d; decide +kernel
private lemma detPoly_01 (c d : ZMod 7) : detPoly 0 1 c d ≠ 0 := by
  revert c d; decide +kernel
private lemma detPoly_001 (d : ZMod 7) : detPoly 0 0 1 d ≠ 0 := by
  revert d; decide +kernel
private lemma detPoly_0001 : detPoly 0 0 0 1 ≠ 0 := by decide

theorem det_mulMat_ne_zero (x : AInfF7) (hx : x ≠ ⟨0, 0, 0, 0⟩) :
    (mulMat x).det ≠ 0 := by
  rw [det_mulMat_eq_detPoly]
  rcases x with ⟨a, b, c, d⟩
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      by_cases hc : c = 0
      · subst hc
        have hd : d ≠ 0 := fun h => hx (by subst h; rfl)
        have h := detPoly_homog d 0 0 0 1
        simp only [mul_zero, mul_one] at h
        rw [h]; exact mul_ne_zero (pow_ne_zero 4 hd) detPoly_0001
      · have h := detPoly_homog c 0 0 1 (c⁻¹ * d)
        simp only [mul_zero, mul_one, mul_inv_cancel_left₀ hc] at h
        rw [h]; exact mul_ne_zero (pow_ne_zero 4 hc) (detPoly_001 _)
    · have h := detPoly_homog b 0 1 (b⁻¹ * c) (b⁻¹ * d)
      simp only [mul_zero, mul_one, mul_inv_cancel_left₀ hb] at h
      rw [h]; exact mul_ne_zero (pow_ne_zero 4 hb) (detPoly_01 _ _)
  · have h := detPoly_homog a 1 (a⁻¹ * b) (a⁻¹ * c) (a⁻¹ * d)
    simp only [mul_one, mul_inv_cancel_left₀ ha] at h
    rw [h]; exact mul_ne_zero (pow_ne_zero 4 ha) (detPoly_1 _ _ _)

end AInfF7

noncomputable def toAInfF7 (a : AInfZ7) : AInfF7 :=
  ⟨PadicInt.toZMod a.c0, PadicInt.toZMod a.c1, PadicInt.toZMod a.c2, PadicInt.toZMod a.c3⟩

private lemma toZMod_inv4Z7 : PadicInt.toZMod inv4Z7 = 2 := by
  have h1 := congrArg PadicInt.toZMod four_mul_inv4Z7
  simp only [map_mul, map_ofNat, map_one] at h1
  have h2 : (2 : ZMod 7) * 4 = 1 := by decide
  calc PadicInt.toZMod inv4Z7 = (2 * 4) * PadicInt.toZMod inv4Z7 := by rw [h2, one_mul]
    _ = 2 * (4 * PadicInt.toZMod inv4Z7) := by ring
    _ = 2 := by rw [h1, mul_one]

private lemma toZMod_inv16Z7 : PadicInt.toZMod inv16Z7 = 4 := by
  have h1 := congrArg PadicInt.toZMod sixteen_mul_inv16Z7
  simp only [map_mul, map_ofNat, map_one] at h1
  have h2 : (4 : ZMod 7) * 16 = 1 := by decide
  calc PadicInt.toZMod inv16Z7 = (4 * 16) * PadicInt.toZMod inv16Z7 := by rw [h2, one_mul]
    _ = 4 * (16 * PadicInt.toZMod inv16Z7) := by ring
    _ = 4 := by rw [h1, mul_one]

private lemma toZMod_inv64Z7 : PadicInt.toZMod inv64Z7 = 1 := by
  have h1 := congrArg PadicInt.toZMod sixtyfour_mul_inv64Z7
  simp only [map_mul, map_ofNat, map_one] at h1
  have h2 : (1 : ZMod 7) * 64 = 1 := by decide
  calc PadicInt.toZMod inv64Z7 = (1 * 64) * PadicInt.toZMod inv64Z7 := by rw [h2, one_mul]
    _ = 1 * (64 * PadicInt.toZMod inv64Z7) := by ring
    _ = 1 := by rw [h1, mul_one]

theorem toAInfF7_mul (a b : AInfZ7) : toAInfF7 (a * b) = AInfF7.mul (toAInfF7 a) (toAInfF7 b) := by
  have c0a : (5 : ZMod 7) * 2 = 3 := by decide
  have c0b : (5 : ZMod 7) * 4 = 6 := by decide
  have c0c : (265 : ZMod 7) * 1 = 6 := by decide
  have c1a : (17 : ZMod 7) * 2 = 6 := by decide
  have c1b : (3 : ZMod 7) * 4 = 5 := by decide
  have c1c : (881 : ZMod 7) * 1 = 6 := by decide
  have c2a : (13 : ZMod 7) * 2 = 5 := by decide
  have c2b : (55 : ZMod 7) * 4 = 3 := by decide
  have c2c : (701 : ZMod 7) * 1 = 1 := by decide
  have c3b : (53 : ZMod 7) * 4 = 2 := by decide
  have c3c : (167 : ZMod 7) * 1 = 6 := by decide
  apply AInfF7.ext
  · simp only [toAInfF7, AInfF7.mul, AInfZ7.mul_c0, map_add, map_sub, map_mul, map_ofNat,
      toZMod_inv4Z7, toZMod_inv16Z7, toZMod_inv64Z7, c0a, c0b, c0c]
  · simp only [toAInfF7, AInfF7.mul, AInfZ7.mul_c1, map_add, map_mul, map_ofNat,
      toZMod_inv4Z7, toZMod_inv16Z7, toZMod_inv64Z7, c1a, c1b, c1c]
  · simp only [toAInfF7, AInfF7.mul, AInfZ7.mul_c2, map_add, map_mul, map_ofNat,
      toZMod_inv4Z7, toZMod_inv16Z7, toZMod_inv64Z7, c2a, c2b, c2c]
  · simp only [toAInfF7, AInfF7.mul, AInfZ7.mul_c3, map_add, map_sub, map_mul, map_ofNat,
      toZMod_inv4Z7, toZMod_inv16Z7, toZMod_inv64Z7, c3b, c3c]

theorem mapMatrix_toZMod_mulMat (a : AInfZ7) :
    PadicInt.toZMod.mapMatrix (AInfZ7.mulMat a) = AInfF7.mulMat (toAInfF7 a) := by
  ext i j
  change PadicInt.toZMod (AInfZ7.coord (a * AInfZ7.basis j) i) =
    AInfF7.coord (AInfF7.mul (toAInfF7 a) (AInfF7.basis j)) i
  have hb : toAInfF7 (AInfZ7.basis j) = AInfF7.basis j := by
    fin_cases j <;> simp [AInfZ7.basis, AInfF7.basis, toAInfF7]
  rw [← hb, ← toAInfF7_mul]
  fin_cases i <;> rfl

theorem toZMod_det_mulMat (a : AInfZ7) :
    PadicInt.toZMod (AInfZ7.mulMat a).det = (AInfF7.mulMat (toAInfF7 a)).det := by
  rw [RingHom.map_det, mapMatrix_toZMod_mulMat]

theorem toZMod_det_mulMat_ne_zero (a : AInfZ7) (h : toAInfF7 a ≠ ⟨0, 0, 0, 0⟩) :
    PadicInt.toZMod (AInfZ7.mulMat a).det ≠ 0 := by
  rw [toZMod_det_mulMat]
  exact AInfF7.det_mulMat_ne_zero _ h

theorem isUnit_in_AInfZ7_of_mod7 (a : AInfZ7) (h : toAInfF7 a ≠ ⟨0, 0, 0, 0⟩) : IsUnit a :=
  AInfZ7.isUnit_of_det_ne_zero a (toZMod_det_mulMat_ne_zero a h)

noncomputable def invAInfZ7 (a : AInfZ7) (h : toAInfF7 a ≠ ⟨0, 0, 0, 0⟩) : AInfZ7 :=
  AInfZ7.invOfDetNeZero a (toZMod_det_mulMat_ne_zero a h)

theorem mul_invAInfZ7 (a : AInfZ7) (h : toAInfF7 a ≠ ⟨0, 0, 0, 0⟩) :
    a * invAInfZ7 a h = 1 :=
  AInfZ7.mul_invOfDetNeZero a _

theorem invAInfZ7_mul (a : AInfZ7) (h : toAInfF7 a ≠ ⟨0, 0, 0, 0⟩) :
    invAInfZ7 a h * a = 1 :=
  AInfZ7.invOfDetNeZero_mul a _

/-- `7`-adic integrality predicate on `DeRhamBasis.AInf` and `DeRhamBasis.Ser5`. -/
def IsZ7IntegralAInf (a : AInf) : Prop :=
  ¬ (7 ∣ a.c0.den) ∧ ¬ (7 ∣ a.c1.den) ∧ ¬ (7 ∣ a.c2.den) ∧ ¬ (7 ∣ a.c3.den)

noncomputable def ofAInfZ7 (a : AInf) (ha : IsZ7IntegralAInf a) : AInfZ7 :=
  ⟨ratToZ7 a.c0 ha.1, ratToZ7 a.c1 ha.2.1, ratToZ7 a.c2 ha.2.2.1, ratToZ7 a.c3 ha.2.2.2⟩

theorem coeQ7_ofAInfZ7 (a : AInf) (ha : IsZ7IntegralAInf a) :
    AInfZ7.coeQ7 (ofAInfZ7 a ha) = ofAInfQ7 a := rfl

theorem isZ7IntegralAInf_add {a b : AInf} (ha : IsZ7IntegralAInf a) (hb : IsZ7IntegralAInf b) :
    IsZ7IntegralAInf (a + b) :=
  ⟨not_seven_dvd_den_add ha.1 hb.1, not_seven_dvd_den_add ha.2.1 hb.2.1,
   not_seven_dvd_den_add ha.2.2.1 hb.2.2.1, not_seven_dvd_den_add ha.2.2.2 hb.2.2.2⟩

theorem isZ7IntegralAInf_sub {a b : AInf} (ha : IsZ7IntegralAInf a) (hb : IsZ7IntegralAInf b) :
    IsZ7IntegralAInf (a - b) :=
  ⟨not_seven_dvd_den_sub ha.1 hb.1, not_seven_dvd_den_sub ha.2.1 hb.2.1,
   not_seven_dvd_den_sub ha.2.2.1 hb.2.2.1, not_seven_dvd_den_sub ha.2.2.2 hb.2.2.2⟩

theorem isZ7IntegralAInf_neg {a : AInf} (ha : IsZ7IntegralAInf a) : IsZ7IntegralAInf (-a) :=
  ⟨not_seven_dvd_den_neg ha.1, not_seven_dvd_den_neg ha.2.1,
   not_seven_dvd_den_neg ha.2.2.1, not_seven_dvd_den_neg ha.2.2.2⟩

theorem isZ7IntegralAInf_ofRat {q : ℚ} (hq : ¬ (7 ∣ q.den)) : IsZ7IntegralAInf (AInf.ofRat q) :=
  ⟨hq, not_seven_dvd_den_zero, not_seven_dvd_den_zero, not_seven_dvd_den_zero⟩

theorem isZ7IntegralAInf_mul {a b : AInf} (ha : IsZ7IntegralAInf a) (hb : IsZ7IntegralAInf b) :
    IsZ7IntegralAInf (a * b) := by
  have hp0 := not_seven_dvd_den_mul ha.1 hb.1
  have hp1 := not_seven_dvd_den_add (not_seven_dvd_den_mul ha.1 hb.2.1) (not_seven_dvd_den_mul ha.2.1 hb.1)
  have hp2 := not_seven_dvd_den_add
    (not_seven_dvd_den_add (not_seven_dvd_den_mul ha.1 hb.2.2.1) (not_seven_dvd_den_mul ha.2.1 hb.2.1))
    (not_seven_dvd_den_mul ha.2.2.1 hb.1)
  have hp3 := not_seven_dvd_den_add
    (not_seven_dvd_den_add
      (not_seven_dvd_den_add (not_seven_dvd_den_mul ha.1 hb.2.2.2) (not_seven_dvd_den_mul ha.2.1 hb.2.2.1))
      (not_seven_dvd_den_mul ha.2.2.1 hb.2.1))
    (not_seven_dvd_den_mul ha.2.2.2 hb.1)
  have hp4 := not_seven_dvd_den_add
    (not_seven_dvd_den_add (not_seven_dvd_den_mul ha.2.1 hb.2.2.2) (not_seven_dvd_den_mul ha.2.2.1 hb.2.2.1))
    (not_seven_dvd_den_mul ha.2.2.2 hb.2.1)
  have hp5 := not_seven_dvd_den_add (not_seven_dvd_den_mul ha.2.2.1 hb.2.2.2) (not_seven_dvd_den_mul ha.2.2.2 hb.2.2.1)
  have hp6 := not_seven_dvd_den_mul ha.2.2.2 hb.2.2.2
  have h54 : ¬ (7 ∣ (5 / 4 : ℚ).den) := not_seven_dvd_den_of_mul_eq_int (n := 4) (m := 5) (by norm_num) (by decide)
  have h516 : ¬ (7 ∣ (5 / 16 : ℚ).den) := not_seven_dvd_den_of_mul_eq_int (n := 16) (m := 5) (by norm_num) (by decide)
  have h265 : ¬ (7 ∣ (265 / 64 : ℚ).den) := not_seven_dvd_den_of_mul_eq_int (n := 64) (m := 265) (by norm_num) (by decide)
  have h174 : ¬ (7 ∣ (17 / 4 : ℚ).den) := not_seven_dvd_den_of_mul_eq_int (n := 4) (m := 17) (by norm_num) (by decide)
  have h316 : ¬ (7 ∣ (3 / 16 : ℚ).den) := not_seven_dvd_den_of_mul_eq_int (n := 16) (m := 3) (by norm_num) (by decide)
  have h881 : ¬ (7 ∣ (881 / 64 : ℚ).den) := not_seven_dvd_den_of_mul_eq_int (n := 64) (m := 881) (by norm_num) (by decide)
  have h134 : ¬ (7 ∣ (13 / 4 : ℚ).den) := not_seven_dvd_den_of_mul_eq_int (n := 4) (m := 13) (by norm_num) (by decide)
  have h5516 : ¬ (7 ∣ (55 / 16 : ℚ).den) := not_seven_dvd_den_of_mul_eq_int (n := 16) (m := 55) (by norm_num) (by decide)
  have h701 : ¬ (7 ∣ (701 / 64 : ℚ).den) := not_seven_dvd_den_of_mul_eq_int (n := 64) (m := 701) (by norm_num) (by decide)
  have h14 : ¬ (7 ∣ (1 / 4 : ℚ).den) := not_seven_dvd_den_of_mul_eq_int (n := 4) (m := 1) (by norm_num) (by decide)
  have h5316 : ¬ (7 ∣ (53 / 16 : ℚ).den) := not_seven_dvd_den_of_mul_eq_int (n := 16) (m := 53) (by norm_num) (by decide)
  have h167 : ¬ (7 ∣ (167 / 64 : ℚ).den) := not_seven_dvd_den_of_mul_eq_int (n := 64) (m := 167) (by norm_num) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_seven_dvd_den_add
      (not_seven_dvd_den_sub (not_seven_dvd_den_add hp0 (not_seven_dvd_den_mul h54 hp4))
        (not_seven_dvd_den_mul h516 hp5))
      (not_seven_dvd_den_mul h265 hp6)
  · exact not_seven_dvd_den_add
      (not_seven_dvd_den_add (not_seven_dvd_den_add hp1 (not_seven_dvd_den_mul h174 hp4))
        (not_seven_dvd_den_mul h316 hp5))
      (not_seven_dvd_den_mul h881 hp6)
  · exact not_seven_dvd_den_add
      (not_seven_dvd_den_add (not_seven_dvd_den_add hp2 (not_seven_dvd_den_mul h134 hp4))
        (not_seven_dvd_den_mul h5516 hp5))
      (not_seven_dvd_den_mul h701 hp6)
  · exact not_seven_dvd_den_add
      (not_seven_dvd_den_add (not_seven_dvd_den_sub hp3 (not_seven_dvd_den_mul h14 hp4))
        (not_seven_dvd_den_mul h5316 hp5))
      (not_seven_dvd_den_mul h167 hp6)

/-! ### Truncated Series Rings `Ser2Q7`, `Ser2Z7`, `Ser5Q7`, `Ser5Z7` and Lifted Cup Products -/

structure Ser2Q7 where
  s0 : AInfQ7
  s1 : AInfQ7

theorem Ser2Q7.ext {x y : Ser2Q7} (h0 : x.s0 = y.s0) (h1 : x.s1 = y.s1) : x = y := by
  cases x; cases y; cases h0; cases h1; rfl

namespace Ser2Q7
noncomputable section

def ofAInf (a : AInfQ7) : Ser2Q7 := ⟨a, 0⟩
def ofQ7 (q : ℚ_[7]) : Ser2Q7 := ofAInf (AInfQ7.ofQ7 q)
def zero : Ser2Q7 := ⟨0, 0⟩
def one : Ser2Q7 := ⟨1, 0⟩
def neg (a : Ser2Q7) : Ser2Q7 := ⟨-a.s0, -a.s1⟩
def sum (a b : Ser2Q7) : Ser2Q7 := ⟨a.s0 + b.s0, a.s1 + b.s1⟩
def diff (a b : Ser2Q7) : Ser2Q7 := ⟨a.s0 - b.s0, a.s1 - b.s1⟩
def mul (a b : Ser2Q7) : Ser2Q7 := ⟨a.s0 * b.s0, a.s0 * b.s1 + a.s1 * b.s0⟩

instance : Zero Ser2Q7 := ⟨zero⟩
instance : One Ser2Q7 := ⟨one⟩
instance : Add Ser2Q7 := ⟨sum⟩
instance : Neg Ser2Q7 := ⟨neg⟩
instance : Sub Ser2Q7 := ⟨diff⟩
instance : Mul Ser2Q7 := ⟨mul⟩
instance : NatCast Ser2Q7 := ⟨fun n => ofQ7 n⟩
instance : IntCast Ser2Q7 := ⟨fun z => ofQ7 z⟩

@[simp] lemma zero_s0 : (0 : Ser2Q7).s0 = 0 := rfl
@[simp] lemma zero_s1 : (0 : Ser2Q7).s1 = 0 := rfl
@[simp] lemma one_s0 : (1 : Ser2Q7).s0 = 1 := rfl
@[simp] lemma one_s1 : (1 : Ser2Q7).s1 = 0 := rfl
@[simp] lemma sum_s0 (a b : Ser2Q7) : (a + b).s0 = a.s0 + b.s0 := rfl
@[simp] lemma sum_s1 (a b : Ser2Q7) : (a + b).s1 = a.s1 + b.s1 := rfl
@[simp] lemma neg_s0 (a : Ser2Q7) : (-a).s0 = -a.s0 := rfl
@[simp] lemma neg_s1 (a : Ser2Q7) : (-a).s1 = -a.s1 := rfl
@[simp] lemma sub_s0 (a b : Ser2Q7) : (a - b).s0 = a.s0 - b.s0 := rfl
@[simp] lemma sub_s1 (a b : Ser2Q7) : (a - b).s1 = a.s1 - b.s1 := rfl
@[simp] lemma mul_s0 (a b : Ser2Q7) : (a * b).s0 = a.s0 * b.s0 := rfl
@[simp] lemma mul_s1 (a b : Ser2Q7) : (a * b).s1 = a.s0 * b.s1 + a.s1 * b.s0 := rfl
@[simp] lemma ofQ7_s0 (q : ℚ_[7]) : (ofQ7 q).s0 = AInfQ7.ofQ7 q := rfl
@[simp] lemma ofQ7_s1 (q : ℚ_[7]) : (ofQ7 q).s1 = 0 := rfl
@[simp] lemma natCast_s0 (n : ℕ) : (n : Ser2Q7).s0 = n := rfl
@[simp] lemma natCast_s1 (n : ℕ) : (n : Ser2Q7).s1 = 0 := rfl
@[simp] lemma intCast_s0 (z : ℤ) : (z : Ser2Q7).s0 = z := rfl
@[simp] lemma intCast_s1 (z : ℤ) : (z : Ser2Q7).s1 = 0 := rfl

instance : CommRing Ser2Q7 :=
  { zero_add := fun a => by apply Ser2Q7.ext <;> simp, add_zero := fun a => by apply Ser2Q7.ext <;> simp,
    nsmul := nsmulRec, add_assoc := fun a b c => by apply Ser2Q7.ext <;> simp <;> ring,
    zsmul := zsmulRec, add_comm := fun a b => by apply Ser2Q7.ext <;> simp <;> ring,
    natCast := Nat.cast, natCast_zero := by apply Ser2Q7.ext <;> simp,
    natCast_succ := fun n => by apply Ser2Q7.ext <;> simp,
    intCast := Int.cast, intCast_ofNat := fun n => by apply Ser2Q7.ext <;> simp,
    intCast_negSucc := fun n => by apply Ser2Q7.ext <;> simp,
    neg_add_cancel := fun a => by apply Ser2Q7.ext <;> simp,
    left_distrib := fun a b c => by apply Ser2Q7.ext <;> simp <;> ring,
    right_distrib := fun a b c => by apply Ser2Q7.ext <;> simp <;> ring,
    zero_mul := fun a => by apply Ser2Q7.ext <;> simp,
    mul_zero := fun a => by apply Ser2Q7.ext <;> simp,
    mul_assoc := fun a b c => by apply Ser2Q7.ext <;> simp <;> ring,
    one_mul := fun a => by apply Ser2Q7.ext <;> simp,
    mul_one := fun a => by apply Ser2Q7.ext <;> simp,
    mul_comm := fun a b => by apply Ser2Q7.ext <;> simp <;> ring,
    sub_eq_add_neg := fun a b => by apply Ser2Q7.ext <;> simp [sub_eq_add_neg] }

end
end Ser2Q7

structure Ser2Z7 where
  s0 : AInfZ7
  s1 : AInfZ7

theorem Ser2Z7.ext {x y : Ser2Z7} (h0 : x.s0 = y.s0) (h1 : x.s1 = y.s1) : x = y := by
  cases x; cases y; cases h0; cases h1; rfl

namespace Ser2Z7
noncomputable section

def ofAInf (a : AInfZ7) : Ser2Z7 := ⟨a, 0⟩
def ofZ7 (q : ℤ_[7]) : Ser2Z7 := ofAInf (AInfZ7.ofZ7 q)
def zero : Ser2Z7 := ⟨0, 0⟩
def one : Ser2Z7 := ⟨1, 0⟩
def neg (a : Ser2Z7) : Ser2Z7 := ⟨-a.s0, -a.s1⟩
def sum (a b : Ser2Z7) : Ser2Z7 := ⟨a.s0 + b.s0, a.s1 + b.s1⟩
def diff (a b : Ser2Z7) : Ser2Z7 := ⟨a.s0 - b.s0, a.s1 - b.s1⟩
def mul (a b : Ser2Z7) : Ser2Z7 := ⟨a.s0 * b.s0, a.s0 * b.s1 + a.s1 * b.s0⟩

instance : Zero Ser2Z7 := ⟨zero⟩
instance : One Ser2Z7 := ⟨one⟩
instance : Add Ser2Z7 := ⟨sum⟩
instance : Neg Ser2Z7 := ⟨neg⟩
instance : Sub Ser2Z7 := ⟨diff⟩
instance : Mul Ser2Z7 := ⟨mul⟩
instance : NatCast Ser2Z7 := ⟨fun n => ofZ7 n⟩
instance : IntCast Ser2Z7 := ⟨fun z => ofZ7 z⟩

@[simp] lemma zero_s0 : (0 : Ser2Z7).s0 = 0 := rfl
@[simp] lemma zero_s1 : (0 : Ser2Z7).s1 = 0 := rfl
@[simp] lemma one_s0 : (1 : Ser2Z7).s0 = 1 := rfl
@[simp] lemma one_s1 : (1 : Ser2Z7).s1 = 0 := rfl
@[simp] lemma sum_s0 (a b : Ser2Z7) : (a + b).s0 = a.s0 + b.s0 := rfl
@[simp] lemma sum_s1 (a b : Ser2Z7) : (a + b).s1 = a.s1 + b.s1 := rfl
@[simp] lemma neg_s0 (a : Ser2Z7) : (-a).s0 = -a.s0 := rfl
@[simp] lemma neg_s1 (a : Ser2Z7) : (-a).s1 = -a.s1 := rfl
@[simp] lemma sub_s0 (a b : Ser2Z7) : (a - b).s0 = a.s0 - b.s0 := rfl
@[simp] lemma sub_s1 (a b : Ser2Z7) : (a - b).s1 = a.s1 - b.s1 := rfl
@[simp] lemma mul_s0 (a b : Ser2Z7) : (a * b).s0 = a.s0 * b.s0 := rfl
@[simp] lemma mul_s1 (a b : Ser2Z7) : (a * b).s1 = a.s0 * b.s1 + a.s1 * b.s0 := rfl
@[simp] lemma ofZ7_s0 (q : ℤ_[7]) : (ofZ7 q).s0 = AInfZ7.ofZ7 q := rfl
@[simp] lemma ofZ7_s1 (q : ℤ_[7]) : (ofZ7 q).s1 = 0 := rfl
@[simp] lemma natCast_s0 (n : ℕ) : (n : Ser2Z7).s0 = n := rfl
@[simp] lemma natCast_s1 (n : ℕ) : (n : Ser2Z7).s1 = 0 := rfl
@[simp] lemma intCast_s0 (z : ℤ) : (z : Ser2Z7).s0 = z := rfl
@[simp] lemma intCast_s1 (z : ℤ) : (z : Ser2Z7).s1 = 0 := rfl

instance : CommRing Ser2Z7 :=
  { zero_add := fun a => by apply Ser2Z7.ext <;> simp, add_zero := fun a => by apply Ser2Z7.ext <;> simp,
    nsmul := nsmulRec, add_assoc := fun a b c => by apply Ser2Z7.ext <;> simp <;> ring,
    zsmul := zsmulRec, add_comm := fun a b => by apply Ser2Z7.ext <;> simp <;> ring,
    natCast := Nat.cast, natCast_zero := by apply Ser2Z7.ext <;> simp,
    natCast_succ := fun n => by apply Ser2Z7.ext <;> simp,
    intCast := Int.cast, intCast_ofNat := fun n => by apply Ser2Z7.ext <;> simp,
    intCast_negSucc := fun n => by apply Ser2Z7.ext <;> simp,
    neg_add_cancel := fun a => by apply Ser2Z7.ext <;> simp,
    left_distrib := fun a b c => by apply Ser2Z7.ext <;> simp <;> ring,
    right_distrib := fun a b c => by apply Ser2Z7.ext <;> simp <;> ring,
    zero_mul := fun a => by apply Ser2Z7.ext <;> simp,
    mul_zero := fun a => by apply Ser2Z7.ext <;> simp,
    mul_assoc := fun a b c => by apply Ser2Z7.ext <;> simp <;> ring,
    one_mul := fun a => by apply Ser2Z7.ext <;> simp,
    mul_one := fun a => by apply Ser2Z7.ext <;> simp,
    mul_comm := fun a b => by apply Ser2Z7.ext <;> simp <;> ring,
    sub_eq_add_neg := fun a b => by apply Ser2Z7.ext <;> simp [sub_eq_add_neg] }

def coeQ7 (a : Ser2Z7) : Ser2Q7 := ⟨AInfZ7.coeQ7 a.s0, AInfZ7.coeQ7 a.s1⟩

def coeHom : Ser2Z7 →+* Ser2Q7 where
  toFun := coeQ7
  map_one' := by apply Ser2Q7.ext <;> simp [coeQ7, AInfZ7.coeQ7_one, AInfZ7.coeQ7_zero]
  map_mul' _ _ := by apply Ser2Q7.ext <;> simp [coeQ7, AInfZ7.coeQ7_mul, AInfZ7.coeQ7_add]
  map_zero' := by apply Ser2Q7.ext <;> simp [coeQ7, AInfZ7.coeQ7_zero]
  map_add' _ _ := by apply Ser2Q7.ext <;> simp [coeQ7, AInfZ7.coeQ7_add]

theorem coeQ7_injective : Function.Injective coeQ7 := fun _ _ h =>
  Ser2Z7.ext (AInfZ7.coeQ7_injective (congrArg Ser2Q7.s0 h))
    (AInfZ7.coeQ7_injective (congrArg Ser2Q7.s1 h))

/-- Canonical ring homomorphism `ℤ_[7] →+* Ser2Z7`. -/
def ofZ7Hom : ℤ_[7] →+* Ser2Z7 where
  toFun := ofZ7
  map_one' := rfl
  map_mul' a b := by
    apply coeQ7_injective
    change coeHom (ofZ7 (a * b)) = coeHom (ofZ7 a * ofZ7 b)
    rw [map_mul]
    apply Ser2Q7.ext <;> apply AInfQ7.ext <;>
      simp [coeHom, coeQ7, ofZ7, ofAInf, AInfZ7.coeQ7, AInfZ7.ofZ7,
        AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
  map_zero' := rfl
  map_add' _ _ := by apply Ser2Z7.ext <;> apply AInfZ7.ext <;> simp [ofZ7, ofAInf, AInfZ7.ofZ7]

/-- Explicit inverse in `Ser2Z7` of any series `a` whose `s0` reduces nonzero in `AInfF7`. -/
def inv (a : Ser2Z7) (h : toAInfF7 a.s0 ≠ ⟨0, 0, 0, 0⟩) : Ser2Z7 :=
  let i0 := invAInfZ7 a.s0 h
  ⟨i0, -(a.s1 * i0 * i0)⟩

theorem mul_inv (a : Ser2Z7) (h : toAInfF7 a.s0 ≠ ⟨0, 0, 0, 0⟩) : a * inv a h = 1 := by
  have hi := mul_invAInfZ7 a.s0 h
  apply Ser2Z7.ext
  · exact hi
  · change a.s0 * (-(a.s1 * invAInfZ7 a.s0 h * invAInfZ7 a.s0 h)) + a.s1 * invAInfZ7 a.s0 h = 0
    calc a.s0 * (-(a.s1 * invAInfZ7 a.s0 h * invAInfZ7 a.s0 h)) + a.s1 * invAInfZ7 a.s0 h
        = -((a.s0 * invAInfZ7 a.s0 h) * a.s1 * invAInfZ7 a.s0 h) + a.s1 * invAInfZ7 a.s0 h := by ring
      _ = 0 := by rw [hi]; ring

theorem inv_mul (a : Ser2Z7) (h : toAInfF7 a.s0 ≠ ⟨0, 0, 0, 0⟩) : inv a h * a = 1 := by
  rw [mul_comm, mul_inv]

end
end Ser2Z7

structure Ser5Q7 where
  s0 : AInfQ7
  s1 : AInfQ7
  s2 : AInfQ7
  s3 : AInfQ7
  s4 : AInfQ7

theorem Ser5Q7.ext {x y : Ser5Q7} (h0 : x.s0 = y.s0) (h1 : x.s1 = y.s1) (h2 : x.s2 = y.s2) (h3 : x.s3 = y.s3) (h4 : x.s4 = y.s4) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; cases h3; cases h4; rfl

namespace Ser5Q7
noncomputable section

def coeff (f : Ser5Q7) : Fin 5 → AInfQ7
  | 0 => f.s0
  | 1 => f.s1
  | 2 => f.s2
  | 3 => f.s3
  | 4 => f.s4

def zero : Ser5Q7 := ⟨0, 0, 0, 0, 0⟩
def one : Ser5Q7 := ⟨1, 0, 0, 0, 0⟩
def neg (a : Ser5Q7) : Ser5Q7 := ⟨-a.s0, -a.s1, -a.s2, -a.s3, -a.s4⟩
def sum (a b : Ser5Q7) : Ser5Q7 := ⟨a.s0 + b.s0, a.s1 + b.s1, a.s2 + b.s2, a.s3 + b.s3, a.s4 + b.s4⟩
def diff (a b : Ser5Q7) : Ser5Q7 := ⟨a.s0 - b.s0, a.s1 - b.s1, a.s2 - b.s2, a.s3 - b.s3, a.s4 - b.s4⟩
def mul (a b : Ser5Q7) : Ser5Q7 :=
  ⟨a.s0 * b.s0,
   a.s0 * b.s1 + a.s1 * b.s0,
   a.s0 * b.s2 + a.s1 * b.s1 + a.s2 * b.s0,
   a.s0 * b.s3 + a.s1 * b.s2 + a.s2 * b.s1 + a.s3 * b.s0,
   a.s0 * b.s4 + a.s1 * b.s3 + a.s2 * b.s2 + a.s3 * b.s1 + a.s4 * b.s0⟩

instance : Zero Ser5Q7 := ⟨zero⟩
instance : One Ser5Q7 := ⟨one⟩
instance : Add Ser5Q7 := ⟨sum⟩
instance : Neg Ser5Q7 := ⟨neg⟩
instance : Sub Ser5Q7 := ⟨diff⟩
instance : Mul Ser5Q7 := ⟨mul⟩
instance : NatCast Ser5Q7 := ⟨fun n => ⟨n, 0, 0, 0, 0⟩⟩
instance : IntCast Ser5Q7 := ⟨fun z => ⟨z, 0, 0, 0, 0⟩⟩

@[simp] lemma zero_s0 : (0 : Ser5Q7).s0 = 0 := rfl
@[simp] lemma zero_s1 : (0 : Ser5Q7).s1 = 0 := rfl
@[simp] lemma zero_s2 : (0 : Ser5Q7).s2 = 0 := rfl
@[simp] lemma zero_s3 : (0 : Ser5Q7).s3 = 0 := rfl
@[simp] lemma zero_s4 : (0 : Ser5Q7).s4 = 0 := rfl
@[simp] lemma one_s0 : (1 : Ser5Q7).s0 = 1 := rfl
@[simp] lemma one_s1 : (1 : Ser5Q7).s1 = 0 := rfl
@[simp] lemma one_s2 : (1 : Ser5Q7).s2 = 0 := rfl
@[simp] lemma one_s3 : (1 : Ser5Q7).s3 = 0 := rfl
@[simp] lemma one_s4 : (1 : Ser5Q7).s4 = 0 := rfl
@[simp] lemma sum_s0 (a b : Ser5Q7) : (a + b).s0 = a.s0 + b.s0 := rfl
@[simp] lemma sum_s1 (a b : Ser5Q7) : (a + b).s1 = a.s1 + b.s1 := rfl
@[simp] lemma sum_s2 (a b : Ser5Q7) : (a + b).s2 = a.s2 + b.s2 := rfl
@[simp] lemma sum_s3 (a b : Ser5Q7) : (a + b).s3 = a.s3 + b.s3 := rfl
@[simp] lemma sum_s4 (a b : Ser5Q7) : (a + b).s4 = a.s4 + b.s4 := rfl
@[simp] lemma neg_s0 (a : Ser5Q7) : (-a).s0 = -a.s0 := rfl
@[simp] lemma neg_s1 (a : Ser5Q7) : (-a).s1 = -a.s1 := rfl
@[simp] lemma neg_s2 (a : Ser5Q7) : (-a).s2 = -a.s2 := rfl
@[simp] lemma neg_s3 (a : Ser5Q7) : (-a).s3 = -a.s3 := rfl
@[simp] lemma neg_s4 (a : Ser5Q7) : (-a).s4 = -a.s4 := rfl
@[simp] lemma sub_s0 (a b : Ser5Q7) : (a - b).s0 = a.s0 - b.s0 := rfl
@[simp] lemma sub_s1 (a b : Ser5Q7) : (a - b).s1 = a.s1 - b.s1 := rfl
@[simp] lemma sub_s2 (a b : Ser5Q7) : (a - b).s2 = a.s2 - b.s2 := rfl
@[simp] lemma sub_s3 (a b : Ser5Q7) : (a - b).s3 = a.s3 - b.s3 := rfl
@[simp] lemma sub_s4 (a b : Ser5Q7) : (a - b).s4 = a.s4 - b.s4 := rfl
@[simp] lemma mul_s0 (a b : Ser5Q7) : (a * b).s0 = a.s0 * b.s0 := rfl
@[simp] lemma mul_s1 (a b : Ser5Q7) : (a * b).s1 = a.s0 * b.s1 + a.s1 * b.s0 := rfl
@[simp] lemma mul_s2 (a b : Ser5Q7) : (a * b).s2 = a.s0 * b.s2 + a.s1 * b.s1 + a.s2 * b.s0 := rfl
@[simp] lemma mul_s3 (a b : Ser5Q7) : (a * b).s3 = a.s0 * b.s3 + a.s1 * b.s2 + a.s2 * b.s1 + a.s3 * b.s0 := rfl
@[simp] lemma mul_s4 (a b : Ser5Q7) : (a * b).s4 = a.s0 * b.s4 + a.s1 * b.s3 + a.s2 * b.s2 + a.s3 * b.s1 + a.s4 * b.s0 := rfl
@[simp] lemma natCast_s0 (n : ℕ) : (n : Ser5Q7).s0 = n := rfl
@[simp] lemma natCast_s1 (n : ℕ) : (n : Ser5Q7).s1 = 0 := rfl
@[simp] lemma natCast_s2 (n : ℕ) : (n : Ser5Q7).s2 = 0 := rfl
@[simp] lemma natCast_s3 (n : ℕ) : (n : Ser5Q7).s3 = 0 := rfl
@[simp] lemma natCast_s4 (n : ℕ) : (n : Ser5Q7).s4 = 0 := rfl
@[simp] lemma intCast_s0 (z : ℤ) : (z : Ser5Q7).s0 = z := rfl
@[simp] lemma intCast_s1 (z : ℤ) : (z : Ser5Q7).s1 = 0 := rfl
@[simp] lemma intCast_s2 (z : ℤ) : (z : Ser5Q7).s2 = 0 := rfl
@[simp] lemma intCast_s3 (z : ℤ) : (z : Ser5Q7).s3 = 0 := rfl
@[simp] lemma intCast_s4 (z : ℤ) : (z : Ser5Q7).s4 = 0 := rfl

instance : CommRing Ser5Q7 :=
  { zero_add := fun a => by apply Ser5Q7.ext <;> simp, add_zero := fun a => by apply Ser5Q7.ext <;> simp,
    nsmul := nsmulRec, add_assoc := fun a b c => by apply Ser5Q7.ext <;> simp <;> ring,
    zsmul := zsmulRec, add_comm := fun a b => by apply Ser5Q7.ext <;> simp <;> ring,
    natCast := Nat.cast, natCast_zero := by apply Ser5Q7.ext <;> simp,
    natCast_succ := fun n => by apply Ser5Q7.ext <;> simp,
    intCast := Int.cast, intCast_ofNat := fun n => by apply Ser5Q7.ext <;> simp,
    intCast_negSucc := fun n => by apply Ser5Q7.ext <;> simp,
    neg_add_cancel := fun a => by apply Ser5Q7.ext <;> simp,
    left_distrib := fun a b c => by apply Ser5Q7.ext <;> simp <;> ring,
    right_distrib := fun a b c => by apply Ser5Q7.ext <;> simp <;> ring,
    zero_mul := fun a => by apply Ser5Q7.ext <;> simp,
    mul_zero := fun a => by apply Ser5Q7.ext <;> simp,
    mul_assoc := fun a b c => by apply Ser5Q7.ext <;> simp <;> ring,
    one_mul := fun a => by apply Ser5Q7.ext <;> simp,
    mul_one := fun a => by apply Ser5Q7.ext <;> simp,
    mul_comm := fun a b => by apply Ser5Q7.ext <;> simp <;> ring,
    sub_eq_add_neg := fun a b => by apply Ser5Q7.ext <;> simp [sub_eq_add_neg] }

end
end Ser5Q7

structure Ser5Z7 where
  s0 : AInfZ7
  s1 : AInfZ7
  s2 : AInfZ7
  s3 : AInfZ7
  s4 : AInfZ7

theorem Ser5Z7.ext {x y : Ser5Z7} (h0 : x.s0 = y.s0) (h1 : x.s1 = y.s1) (h2 : x.s2 = y.s2) (h3 : x.s3 = y.s3) (h4 : x.s4 = y.s4) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; cases h3; cases h4; rfl

namespace Ser5Z7
noncomputable section

def coeff (f : Ser5Z7) : Fin 5 → AInfZ7
  | 0 => f.s0
  | 1 => f.s1
  | 2 => f.s2
  | 3 => f.s3
  | 4 => f.s4

def toSer2 (f : Ser5Z7) : Ser2Z7 := ⟨f.s0, f.s1⟩
def coeQ7 (f : Ser5Z7) : Ser5Q7 :=
  ⟨AInfZ7.coeQ7 f.s0, AInfZ7.coeQ7 f.s1, AInfZ7.coeQ7 f.s2, AInfZ7.coeQ7 f.s3, AInfZ7.coeQ7 f.s4⟩

def zero : Ser5Z7 := ⟨0, 0, 0, 0, 0⟩
def one : Ser5Z7 := ⟨1, 0, 0, 0, 0⟩
def neg (a : Ser5Z7) : Ser5Z7 := ⟨-a.s0, -a.s1, -a.s2, -a.s3, -a.s4⟩
def sum (a b : Ser5Z7) : Ser5Z7 := ⟨a.s0 + b.s0, a.s1 + b.s1, a.s2 + b.s2, a.s3 + b.s3, a.s4 + b.s4⟩
def diff (a b : Ser5Z7) : Ser5Z7 := ⟨a.s0 - b.s0, a.s1 - b.s1, a.s2 - b.s2, a.s3 - b.s3, a.s4 - b.s4⟩
def mul (a b : Ser5Z7) : Ser5Z7 :=
  ⟨a.s0 * b.s0,
   a.s0 * b.s1 + a.s1 * b.s0,
   a.s0 * b.s2 + a.s1 * b.s1 + a.s2 * b.s0,
   a.s0 * b.s3 + a.s1 * b.s2 + a.s2 * b.s1 + a.s3 * b.s0,
   a.s0 * b.s4 + a.s1 * b.s3 + a.s2 * b.s2 + a.s3 * b.s1 + a.s4 * b.s0⟩

instance : Zero Ser5Z7 := ⟨zero⟩
instance : One Ser5Z7 := ⟨one⟩
instance : Add Ser5Z7 := ⟨sum⟩
instance : Neg Ser5Z7 := ⟨neg⟩
instance : Sub Ser5Z7 := ⟨diff⟩
instance : Mul Ser5Z7 := ⟨mul⟩
instance : NatCast Ser5Z7 := ⟨fun n => ⟨n, 0, 0, 0, 0⟩⟩
instance : IntCast Ser5Z7 := ⟨fun z => ⟨z, 0, 0, 0, 0⟩⟩

@[simp] lemma zero_s0 : (0 : Ser5Z7).s0 = 0 := rfl
@[simp] lemma zero_s1 : (0 : Ser5Z7).s1 = 0 := rfl
@[simp] lemma zero_s2 : (0 : Ser5Z7).s2 = 0 := rfl
@[simp] lemma zero_s3 : (0 : Ser5Z7).s3 = 0 := rfl
@[simp] lemma zero_s4 : (0 : Ser5Z7).s4 = 0 := rfl
@[simp] lemma one_s0 : (1 : Ser5Z7).s0 = 1 := rfl
@[simp] lemma one_s1 : (1 : Ser5Z7).s1 = 0 := rfl
@[simp] lemma one_s2 : (1 : Ser5Z7).s2 = 0 := rfl
@[simp] lemma one_s3 : (1 : Ser5Z7).s3 = 0 := rfl
@[simp] lemma one_s4 : (1 : Ser5Z7).s4 = 0 := rfl
@[simp] lemma sum_s0 (a b : Ser5Z7) : (a + b).s0 = a.s0 + b.s0 := rfl
@[simp] lemma sum_s1 (a b : Ser5Z7) : (a + b).s1 = a.s1 + b.s1 := rfl
@[simp] lemma sum_s2 (a b : Ser5Z7) : (a + b).s2 = a.s2 + b.s2 := rfl
@[simp] lemma sum_s3 (a b : Ser5Z7) : (a + b).s3 = a.s3 + b.s3 := rfl
@[simp] lemma sum_s4 (a b : Ser5Z7) : (a + b).s4 = a.s4 + b.s4 := rfl
@[simp] lemma neg_s0 (a : Ser5Z7) : (-a).s0 = -a.s0 := rfl
@[simp] lemma neg_s1 (a : Ser5Z7) : (-a).s1 = -a.s1 := rfl
@[simp] lemma neg_s2 (a : Ser5Z7) : (-a).s2 = -a.s2 := rfl
@[simp] lemma neg_s3 (a : Ser5Z7) : (-a).s3 = -a.s3 := rfl
@[simp] lemma neg_s4 (a : Ser5Z7) : (-a).s4 = -a.s4 := rfl
@[simp] lemma sub_s0 (a b : Ser5Z7) : (a - b).s0 = a.s0 - b.s0 := rfl
@[simp] lemma sub_s1 (a b : Ser5Z7) : (a - b).s1 = a.s1 - b.s1 := rfl
@[simp] lemma sub_s2 (a b : Ser5Z7) : (a - b).s2 = a.s2 - b.s2 := rfl
@[simp] lemma sub_s3 (a b : Ser5Z7) : (a - b).s3 = a.s3 - b.s3 := rfl
@[simp] lemma sub_s4 (a b : Ser5Z7) : (a - b).s4 = a.s4 - b.s4 := rfl
@[simp] lemma mul_s0 (a b : Ser5Z7) : (a * b).s0 = a.s0 * b.s0 := rfl
@[simp] lemma mul_s1 (a b : Ser5Z7) : (a * b).s1 = a.s0 * b.s1 + a.s1 * b.s0 := rfl
@[simp] lemma mul_s2 (a b : Ser5Z7) : (a * b).s2 = a.s0 * b.s2 + a.s1 * b.s1 + a.s2 * b.s0 := rfl
@[simp] lemma mul_s3 (a b : Ser5Z7) : (a * b).s3 = a.s0 * b.s3 + a.s1 * b.s2 + a.s2 * b.s1 + a.s3 * b.s0 := rfl
@[simp] lemma mul_s4 (a b : Ser5Z7) : (a * b).s4 = a.s0 * b.s4 + a.s1 * b.s3 + a.s2 * b.s2 + a.s3 * b.s1 + a.s4 * b.s0 := rfl
@[simp] lemma natCast_s0 (n : ℕ) : (n : Ser5Z7).s0 = n := rfl
@[simp] lemma natCast_s1 (n : ℕ) : (n : Ser5Z7).s1 = 0 := rfl
@[simp] lemma natCast_s2 (n : ℕ) : (n : Ser5Z7).s2 = 0 := rfl
@[simp] lemma natCast_s3 (n : ℕ) : (n : Ser5Z7).s3 = 0 := rfl
@[simp] lemma natCast_s4 (n : ℕ) : (n : Ser5Z7).s4 = 0 := rfl
@[simp] lemma intCast_s0 (z : ℤ) : (z : Ser5Z7).s0 = z := rfl
@[simp] lemma intCast_s1 (z : ℤ) : (z : Ser5Z7).s1 = 0 := rfl
@[simp] lemma intCast_s2 (z : ℤ) : (z : Ser5Z7).s2 = 0 := rfl
@[simp] lemma intCast_s3 (z : ℤ) : (z : Ser5Z7).s3 = 0 := rfl
@[simp] lemma intCast_s4 (z : ℤ) : (z : Ser5Z7).s4 = 0 := rfl

instance : CommRing Ser5Z7 :=
  { zero_add := fun a => by apply Ser5Z7.ext <;> simp, add_zero := fun a => by apply Ser5Z7.ext <;> simp,
    nsmul := nsmulRec, add_assoc := fun a b c => by apply Ser5Z7.ext <;> simp <;> ring,
    zsmul := zsmulRec, add_comm := fun a b => by apply Ser5Z7.ext <;> simp <;> ring,
    natCast := Nat.cast, natCast_zero := by apply Ser5Z7.ext <;> simp,
    natCast_succ := fun n => by apply Ser5Z7.ext <;> simp,
    intCast := Int.cast, intCast_ofNat := fun n => by apply Ser5Z7.ext <;> simp,
    intCast_negSucc := fun n => by apply Ser5Z7.ext <;> simp,
    neg_add_cancel := fun a => by apply Ser5Z7.ext <;> simp,
    left_distrib := fun a b c => by apply Ser5Z7.ext <;> simp <;> ring,
    right_distrib := fun a b c => by apply Ser5Z7.ext <;> simp <;> ring,
    zero_mul := fun a => by apply Ser5Z7.ext <;> simp,
    mul_zero := fun a => by apply Ser5Z7.ext <;> simp,
    mul_assoc := fun a b c => by apply Ser5Z7.ext <;> simp <;> ring,
    one_mul := fun a => by apply Ser5Z7.ext <;> simp,
    mul_one := fun a => by apply Ser5Z7.ext <;> simp,
    mul_comm := fun a b => by apply Ser5Z7.ext <;> simp <;> ring,
    sub_eq_add_neg := fun a b => by apply Ser5Z7.ext <;> simp [sub_eq_add_neg] }

end
end Ser5Z7

noncomputable def ofSer5Q7 : Ser5 →+* Ser5Q7 where
  toFun f := ⟨ofAInfQ7 f.s0, ofAInfQ7 f.s1, ofAInfQ7 f.s2, ofAInfQ7 f.s3, ofAInfQ7 f.s4⟩
  map_one' := by apply Ser5Q7.ext <;> simp
  map_mul' _ _ := by apply Ser5Q7.ext <;> simp
  map_zero' := by apply Ser5Q7.ext <;> simp
  map_add' _ _ := by apply Ser5Q7.ext <;> simp

def IsZ7IntegralSer5 (f : Ser5) : Prop :=
  IsZ7IntegralAInf f.s0 ∧ IsZ7IntegralAInf f.s1 ∧ IsZ7IntegralAInf f.s2 ∧
  IsZ7IntegralAInf f.s3 ∧ IsZ7IntegralAInf f.s4

noncomputable def ofSer5Z7 (f : Ser5) (hf : IsZ7IntegralSer5 f) : Ser5Z7 :=
  ⟨ofAInfZ7 f.s0 hf.1, ofAInfZ7 f.s1 hf.2.1, ofAInfZ7 f.s2 hf.2.2.1,
   ofAInfZ7 f.s3 hf.2.2.2.1, ofAInfZ7 f.s4 hf.2.2.2.2⟩

theorem isZ7IntegralSer5_add {a b : Ser5} (ha : IsZ7IntegralSer5 a) (hb : IsZ7IntegralSer5 b) :
    IsZ7IntegralSer5 (a + b) :=
  ⟨isZ7IntegralAInf_add ha.1 hb.1, isZ7IntegralAInf_add ha.2.1 hb.2.1,
   isZ7IntegralAInf_add ha.2.2.1 hb.2.2.1, isZ7IntegralAInf_add ha.2.2.2.1 hb.2.2.2.1,
   isZ7IntegralAInf_add ha.2.2.2.2 hb.2.2.2.2⟩

theorem isZ7IntegralSer5_sub {a b : Ser5} (ha : IsZ7IntegralSer5 a) (hb : IsZ7IntegralSer5 b) :
    IsZ7IntegralSer5 (a - b) :=
  ⟨isZ7IntegralAInf_sub ha.1 hb.1, isZ7IntegralAInf_sub ha.2.1 hb.2.1,
   isZ7IntegralAInf_sub ha.2.2.1 hb.2.2.1, isZ7IntegralAInf_sub ha.2.2.2.1 hb.2.2.2.1,
   isZ7IntegralAInf_sub ha.2.2.2.2 hb.2.2.2.2⟩

theorem isZ7IntegralSer5_neg {a : Ser5} (ha : IsZ7IntegralSer5 a) : IsZ7IntegralSer5 (-a) :=
  ⟨isZ7IntegralAInf_neg ha.1, isZ7IntegralAInf_neg ha.2.1,
   isZ7IntegralAInf_neg ha.2.2.1, isZ7IntegralAInf_neg ha.2.2.2.1,
   isZ7IntegralAInf_neg ha.2.2.2.2⟩

theorem isZ7IntegralSer5_mul {a b : Ser5} (ha : IsZ7IntegralSer5 a) (hb : IsZ7IntegralSer5 b) :
    IsZ7IntegralSer5 (a * b) := by
  refine ⟨isZ7IntegralAInf_mul ha.1 hb.1, ?_, ?_, ?_, ?_⟩
  · exact isZ7IntegralAInf_add (isZ7IntegralAInf_mul ha.1 hb.2.1) (isZ7IntegralAInf_mul ha.2.1 hb.1)
  · exact isZ7IntegralAInf_add
      (isZ7IntegralAInf_add (isZ7IntegralAInf_mul ha.1 hb.2.2.1) (isZ7IntegralAInf_mul ha.2.1 hb.2.1))
      (isZ7IntegralAInf_mul ha.2.2.1 hb.1)
  · exact isZ7IntegralAInf_add
      (isZ7IntegralAInf_add
        (isZ7IntegralAInf_add (isZ7IntegralAInf_mul ha.1 hb.2.2.2.1) (isZ7IntegralAInf_mul ha.2.1 hb.2.2.1))
        (isZ7IntegralAInf_mul ha.2.2.1 hb.2.1))
      (isZ7IntegralAInf_mul ha.2.2.2.1 hb.1)
  · exact isZ7IntegralAInf_add
      (isZ7IntegralAInf_add
        (isZ7IntegralAInf_add
          (isZ7IntegralAInf_add (isZ7IntegralAInf_mul ha.1 hb.2.2.2.2) (isZ7IntegralAInf_mul ha.2.1 hb.2.2.2.1))
          (isZ7IntegralAInf_mul ha.2.2.1 hb.2.2.1))
        (isZ7IntegralAInf_mul ha.2.2.2.1 hb.2.1))
      (isZ7IntegralAInf_mul ha.2.2.2.2 hb.1)

private theorem isZ7IntegralAInf_zero : IsZ7IntegralAInf 0 :=
  ⟨not_seven_dvd_den_zero, not_seven_dvd_den_zero, not_seven_dvd_den_zero, not_seven_dvd_den_zero⟩

private theorem isZ7IntegralAInf_one : IsZ7IntegralAInf 1 :=
  ⟨not_seven_dvd_den_one, not_seven_dvd_den_zero, not_seven_dvd_den_zero, not_seven_dvd_den_zero⟩

theorem isZ7IntegralSer5_pow {a : Ser5} (ha : IsZ7IntegralSer5 a) (n : ℕ) :
    IsZ7IntegralSer5 (a ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨isZ7IntegralAInf_one, isZ7IntegralAInf_zero, isZ7IntegralAInf_zero, isZ7IntegralAInf_zero, isZ7IntegralAInf_zero⟩
  | succ k ih => rw [pow_succ]; exact isZ7IntegralSer5_mul ih ha

theorem isZ7IntegralSer5_ofRat {q : ℚ} (hq : ¬ (7 ∣ q.den)) : IsZ7IntegralSer5 (Ser5.ofRat q) :=
  ⟨isZ7IntegralAInf_ofRat hq, isZ7IntegralAInf_zero, isZ7IntegralAInf_zero, isZ7IntegralAInf_zero, isZ7IntegralAInf_zero⟩

theorem isZ7IntegralSer5_ofNat (n : ℕ) [n.AtLeastTwo] : IsZ7IntegralSer5 (OfNat.ofNat n : Ser5) :=
  ⟨isZ7IntegralAInf_ofRat (not_seven_dvd_den_ofNat n), isZ7IntegralAInf_zero, isZ7IntegralAInf_zero, isZ7IntegralAInf_zero, isZ7IntegralAInf_zero⟩

private theorem rat_not7_den (m : ℤ) (n : ℕ) (hn : ¬ (7 ∣ n)) :
    ¬ (7 ∣ ((m : ℚ) / (n : ℚ)).den) :=
  not_seven_dvd_den_of_mul_eq_int (n := n) (m := m) (by
    have h0 : (n : ℚ) ≠ 0 := by intro h; exact hn (by rw [Nat.cast_eq_zero.mp h]; exact dvd_zero 7)
    exact div_mul_cancel₀ _ h0) hn

theorem isZ7Integral_xSer : IsZ7IntegralSer5 xSer := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
    ⟨rat_not7_den 98870 330747 (by decide), rat_not7_den (-448825) 661494 (by decide),
     rat_not7_den (-96191) 661494 (by decide), rat_not7_den 34978 330747 (by decide)⟩,
    ⟨rat_not7_den (-5577821672) 109393578009 (by decide), rat_not7_den (-26200943821) 437574312036 (by decide),
     rat_not7_den 9794140687 437574312036 (by decide), rat_not7_den 447244007 109393578009 (by decide)⟩,
    ⟨rat_not7_den (-18041142229145119) 289452781965941784 (by decide), rat_not7_den (-25223355752319995) 289452781965941784 (by decide),
     rat_not7_den (-77670860435749) 72363195491485446 (by decide), rat_not7_den 824249955264812 36181597745742723 (by decide)⟩,
    ⟨rat_not7_den (-561944338308480553633) 11966954909611168404081 (by decide), rat_not7_den (-6261630687300970517125) 95735639276889347232648 (by decide),
     rat_not7_den (-233892822567452180153) 95735639276889347232648 (by decide), rat_not7_den 435853907184098088479 23933909819222336808162 (by decide)⟩⟩

theorem isZ7Integral_ySer : IsZ7IntegralSer5 ySer :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩,
   ⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩,
   ⟨by decide, by decide, by decide, by decide⟩⟩

theorem isZ7Integral_zSer : IsZ7IntegralSer5 zSer :=
  isZ7IntegralSer5_sub
    (isZ7IntegralSer5_sub
      ⟨⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩,
       ⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩,
       ⟨by decide, by decide, by decide, by decide⟩⟩
      isZ7Integral_ySer)
    isZ7Integral_xSer

theorem isZ7Integral_invDQSer : IsZ7IntegralSer5 invDQSer := by
  refine ⟨
    ⟨rat_not7_den 216817 661494 (by decide), rat_not7_den 273833 661494 (by decide),
     rat_not7_den (-2104) 330747 (by decide), rat_not7_den (-37448) 330747 (by decide)⟩,
    ⟨rat_not7_den 166269530957 437574312036 (by decide), rat_not7_den 54336180901 109393578009 (by decide),
     rat_not7_den 6551136947 437574312036 (by decide), rat_not7_den (-15872140313) 109393578009 (by decide)⟩,
    ⟨rat_not7_den 32669231516314715 96484260655313928 (by decide), rat_not7_den 43181397843224383 96484260655313928 (by decide),
     rat_not7_den 490289411976599 24121065163828482 (by decide), rat_not7_den (-1611552942869056) 12060532581914241 (by decide)⟩,
    ⟨rat_not7_den 13825403279556454026623 47867819638444673616324 (by decide), rat_not7_den 36987179827779628125887 95735639276889347232648 (by decide),
     rat_not7_den 2214799521414004458493 95735639276889347232648 (by decide), rat_not7_den (-2813743323551711792179) 23933909819222336808162 (by decide)⟩,
    ⟨rat_not7_den 15317168453610447586393154855 63328550967826641858313256112 (by decide), rat_not7_den 20746826286784786255835249533 63328550967826641858313256112 (by decide),
     rat_not7_den 765820581046093157091953539 31664275483913320929156628056 (by decide), rat_not7_den (-802832927089232976855182971) 7916068870978330232289157014 (by decide)⟩⟩

theorem isZ7Integral_omegaSer (i : Fin 3) : IsZ7IntegralSer5 (omegaSer i) := by
  fin_cases i
  · exact isZ7IntegralSer5_mul isZ7Integral_xSer isZ7Integral_invDQSer
  · exact isZ7IntegralSer5_mul isZ7Integral_ySer isZ7Integral_invDQSer
  · exact isZ7IntegralSer5_mul isZ7Integral_zSer isZ7Integral_invDQSer

theorem isZ7Integral_pEtaNum (j : Fin 3) {x y z : Ser5}
    (hx : IsZ7IntegralSer5 x) (hy : IsZ7IntegralSer5 y) (hz : IsZ7IntegralSer5 z) :
    IsZ7IntegralSer5 (pEtaNum j x y z) := by
  have hi : ∀ (n : ℕ) [n.AtLeastTwo], IsZ7IntegralSer5 (OfNat.ofNat n : Ser5) :=
    fun n _ => isZ7IntegralSer5_ofNat n
  have m := @isZ7IntegralSer5_mul
  have a := @isZ7IntegralSer5_add
  have s := @isZ7IntegralSer5_sub
  have ng := @isZ7IntegralSer5_neg
  have p := @isZ7IntegralSer5_pow
  fin_cases j
  · dsimp only [pEtaNum, pEtaNum0]
    repeat first | with_reducible apply a | with_reducible apply s | with_reducible apply m | with_reducible apply p | with_reducible apply hi | exact hx | exact hy | exact hz
  · dsimp only [pEtaNum, pEtaNum1]
    repeat first | with_reducible apply a | with_reducible apply s | with_reducible apply m | with_reducible apply ng | with_reducible apply p | with_reducible apply hi | exact hx | exact hy | exact hz
  · dsimp only [pEtaNum, pEtaNum2]
    repeat first | with_reducible apply a | with_reducible apply s | with_reducible apply m | with_reducible apply p | with_reducible apply hi | exact hx | exact hy | exact hz

theorem isZ7Integral_etaSer (j : Fin 3) : IsZ7IntegralSer5 (etaSer j) :=
  isZ7IntegralSer5_mul
    (isZ7IntegralSer5_mul
      (isZ7IntegralSer5_ofRat (rat_not7_den 1 etaDen not_seven_dvd_etaDen))
      (isZ7Integral_pEtaNum j isZ7Integral_xSer isZ7Integral_ySer isZ7Integral_zSer))
    isZ7Integral_invDQSer

noncomputable def xSerZ7 : Ser5Z7 := ofSer5Z7 xSer isZ7Integral_xSer
noncomputable def ySerZ7 : Ser5Z7 := ofSer5Z7 ySer isZ7Integral_ySer
noncomputable def zSerZ7 : Ser5Z7 := ofSer5Z7 zSer isZ7Integral_zSer
noncomputable def invDQSerZ7 : Ser5Z7 := ofSer5Z7 invDQSer isZ7Integral_invDQSer
noncomputable def omegaSerZ7 (i : Fin 3) : Ser5Z7 := ofSer5Z7 (omegaSer i) (isZ7Integral_omegaSer i)
noncomputable def etaSerZ7 (j : Fin 3) : Ser5Z7 := ofSer5Z7 (etaSer j) (isZ7Integral_etaSer j)

noncomputable def xSer2Z7 : Ser2Z7 := xSerZ7.toSer2
noncomputable def ySer2Z7 : Ser2Z7 := ySerZ7.toSer2
noncomputable def zSer2Z7 : Ser2Z7 := zSerZ7.toSer2
noncomputable def invDQSer2Z7 : Ser2Z7 := invDQSerZ7.toSer2
noncomputable def omegaSer2Z7 (i : Fin 3) : Ser2Z7 := (omegaSerZ7 i).toSer2
noncomputable def etaSer2Z7 (j : Fin 3) : Ser2Z7 := (etaSerZ7 j).toSer2

noncomputable def cupInfZ7_0_m3 (w e : Ser5Z7) : ℤ_[7] :=
  (w.s0 * e.s1 + AInfZ7.scale inv2Z7 (w.s1 * e.s0)).trace

noncomputable def cupInfZ7_m3_m3 (e1 e2 : Ser5Z7) : ℤ_[7] :=
  (AInfZ7.scale (-inv2Z7) (e1.s0 * e2.s4) + AInfZ7.scale (-1) (e1.s1 * e2.s3)
   + e1.s3 * e2.s1 + AInfZ7.scale inv2Z7 (e1.s4 * e2.s0)).trace

/-- Fast `Ser2Z7` cup product `⟨w, η_j⟩_∞ ∈ ℤ_[7]` for any form `w` regular at `L_1 = 0`. -/
noncomputable def cupInf2Z7 (w : Ser2Z7) (j : Fin 3) : ℤ_[7] :=
  (w.s0 * (etaSer2Z7 j).s1 + AInfZ7.scale inv2Z7 (w.s1 * (etaSer2Z7 j).s0)).trace

/-- `ℚ_[7]`-valued `Ser2Q7` cup product `⟨w, η_j⟩_∞ ∈ ℚ_[7]`. -/
noncomputable def cupInf2Q7 (w : Ser2Q7) (j : Fin 3) : ℚ_[7] :=
  (w.s0 * ofAInfQ7 (etaSer j).s1 + AInfQ7.scale (1 / 2) (w.s1 * ofAInfQ7 (etaSer j).s0)).trace

theorem coe_cupInf2Z7 (w : Ser2Z7) (j : Fin 3) :
    (cupInf2Z7 w j : ℚ_[7]) = cupInf2Q7 (Ser2Z7.coeQ7 w) j := by
  rw [cupInf2Z7, AInfZ7.coe_trace, cupInf2Q7]
  congr 1
  rw [AInfZ7.coeQ7_add, AInfZ7.coeQ7_mul]
  congr 1
  rw [AInfZ7.scale_eq_ofZ7_mul, AInfZ7.coeQ7_mul, AInfZ7.coeQ7_mul]
  apply AInfQ7.ext <;>
    simp [AInfZ7.coeQ7, AInfZ7.ofZ7, AInfQ7.scale, Ser2Z7.coeQ7, etaSer2Z7, etaSerZ7,
      ofSer5Z7, Ser5Z7.toSer2, ofAInfZ7, ofAInfQ7, coe_inv2Z7, coe_ratToZ7,
      AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]

theorem cupInf2Z7_zero (j : Fin 3) : cupInf2Z7 0 j = 0 := by
  simp [cupInf2Z7, AInfZ7.scale_eq_ofZ7_mul, AInfZ7.trace_zero]

theorem cupInf2Z7_add (u v : Ser2Z7) (j : Fin 3) :
    cupInf2Z7 (u + v) j = cupInf2Z7 u j + cupInf2Z7 v j := by
  simp only [cupInf2Z7, Ser2Z7.sum_s0, Ser2Z7.sum_s1, add_mul, AInfZ7.scale_eq_ofZ7_mul, mul_add]
  have hrew :
      u.s0 * (etaSer2Z7 j).s1 + v.s0 * (etaSer2Z7 j).s1 +
        (AInfZ7.ofZ7 inv2Z7 * (u.s1 * (etaSer2Z7 j).s0) + AInfZ7.ofZ7 inv2Z7 * (v.s1 * (etaSer2Z7 j).s0)) =
      (u.s0 * (etaSer2Z7 j).s1 + AInfZ7.ofZ7 inv2Z7 * (u.s1 * (etaSer2Z7 j).s0)) +
      (v.s0 * (etaSer2Z7 j).s1 + AInfZ7.ofZ7 inv2Z7 * (v.s1 * (etaSer2Z7 j).s0)) := by ring
  rw [hrew, AInfZ7.trace_add]

theorem cupInf2Z7_neg (u : Ser2Z7) (j : Fin 3) :
    cupInf2Z7 (-u) j = -cupInf2Z7 u j := by
  have h := cupInf2Z7_add u (-u) j
  rw [add_neg_cancel, cupInf2Z7_zero] at h
  linear_combination -h

theorem cupInf2Z7_sub (u v : Ser2Z7) (j : Fin 3) :
    cupInf2Z7 (u - v) j = cupInf2Z7 u j - cupInf2Z7 v j := by
  rw [sub_eq_add_neg, cupInf2Z7_add, cupInf2Z7_neg, ← sub_eq_add_neg]

theorem cupInf2Z7_ofZ7_mul (c : ℤ_[7]) (u : Ser2Z7) (j : Fin 3) :
    cupInf2Z7 (Ser2Z7.ofZ7 c * u) j = c * cupInf2Z7 u j := by
  unfold cupInf2Z7
  rw [← AInfZ7.trace_scale, AInfZ7.scale_eq_ofZ7_mul, AInfZ7.scale_eq_ofZ7_mul, AInfZ7.scale_eq_ofZ7_mul]
  congr 1
  simp only [Ser2Z7.mul_s0, Ser2Z7.mul_s1, Ser2Z7.ofZ7_s0, Ser2Z7.ofZ7_s1, zero_mul, add_zero]
  ring

/-- Lifted exact symplectic pairing `⟨ω_i, η_j⟩ = δ_{ij}` in `ℤ_[7]`. -/
theorem cupInf2Z7_omega_eta (i j : Fin 3) :
    cupInf2Z7 (omegaSer2Z7 i) j = if i = j then 1 else 0 := by
  apply PadicInt.coe_inj.mp
  rw [coe_cupInf2Z7, cupInf2Q7]
  have h := congrArg (Rat.cast (K := ℚ_[7])) (cup_omega_eta i j)
  rw [cupAtInf_0_m3] at h
  have hmatch :
      ((Ser2Z7.coeQ7 (omegaSer2Z7 i)).s0 * ofAInfQ7 (etaSer j).s1 +
        AInfQ7.scale (1 / 2) ((Ser2Z7.coeQ7 (omegaSer2Z7 i)).s1 * ofAInfQ7 (etaSer j).s0)).trace =
      (((omegaSer i).s0 * (etaSer j).s1 + AInf.scale (1 / 2) ((omegaSer i).s1 * (etaSer j).s0)).trace : ℚ_[7]) := by
    rw [← trace_ofAInfQ7, map_add, map_mul]
    congr 1
    have hs0 : (Ser2Z7.coeQ7 (omegaSer2Z7 i)).s0 = ofAInfQ7 (omegaSer i).s0 := rfl
    have hs1 : (Ser2Z7.coeQ7 (omegaSer2Z7 i)).s1 = ofAInfQ7 (omegaSer i).s1 := rfl
    rw [hs0, hs1]
    congr 1
    rw [← map_mul]
    apply AInfQ7.ext <;> simp [AInfQ7.scale, AInf.scale, ofAInfQ7]
  rw [hmatch, h]
  split_ifs <;> simp

theorem cupInfZ7_omega_eta (i j : Fin 3) :
    cupInfZ7_0_m3 (omegaSerZ7 i) (etaSerZ7 j) = if i = j then 1 else 0 :=
  cupInf2Z7_omega_eta i j

/-- Lifted exact isotropy `⟨η_i, η_j⟩ = 0` in `ℤ_[7]`. -/
theorem cupInfZ7_eta_eta (i j : Fin 3) :
    cupInfZ7_m3_m3 (etaSerZ7 i) (etaSerZ7 j) = 0 := by
  apply PadicInt.coe_inj.mp
  rw [cupInfZ7_m3_m3, AInfZ7.coe_trace, PadicInt.coe_zero]
  have h := congrArg (Rat.cast (K := ℚ_[7])) (cup_eta_eta i j)
  rw [cupAtInf_m3_m3, Rat.cast_zero] at h
  have hmatch :
      (AInfZ7.coeQ7 (AInfZ7.scale (-inv2Z7) ((etaSerZ7 i).s0 * (etaSerZ7 j).s4) +
        AInfZ7.scale (-1) ((etaSerZ7 i).s1 * (etaSerZ7 j).s3) +
        (etaSerZ7 i).s3 * (etaSerZ7 j).s1 +
        AInfZ7.scale inv2Z7 ((etaSerZ7 i).s4 * (etaSerZ7 j).s0))).trace =
      (((AInf.scale (-1 / 2) ((etaSer i).s0 * (etaSer j).s4) +
        AInf.scale (-1) ((etaSer i).s1 * (etaSer j).s3) +
        (etaSer i).s3 * (etaSer j).s1 +
        AInf.scale (1 / 2) ((etaSer i).s4 * (etaSer j).s0)).trace : ℚ_[7])) := by
    rw [← trace_ofAInfQ7]
    congr 1
    simp only [AInfZ7.scale_eq_ofZ7_mul, AInfZ7.coeQ7_add, AInfZ7.coeQ7_mul, map_add, map_mul]
    have hneg_half : AInfZ7.coeQ7 (AInfZ7.ofZ7 (-inv2Z7)) * (ofAInfQ7 (etaSer i).s0 * ofAInfQ7 (etaSer j).s4) =
        ofAInfQ7 (AInf.scale (-1 / 2) ((etaSer i).s0 * (etaSer j).s4)) := by
      rw [← map_mul]
      apply AInfQ7.ext <;>
        simp [AInfZ7.coeQ7, AInfZ7.ofZ7, coe_inv2Z7, ofAInfQ7, AInf.scale,
          AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3] <;> ring
    have hneg_one : AInfZ7.coeQ7 (AInfZ7.ofZ7 (-1)) * (ofAInfQ7 (etaSer i).s1 * ofAInfQ7 (etaSer j).s3) =
        ofAInfQ7 (AInf.scale (-1) ((etaSer i).s1 * (etaSer j).s3)) := by
      rw [← map_mul]
      apply AInfQ7.ext <;>
        simp [AInfZ7.coeQ7, AInfZ7.ofZ7, ofAInfQ7, AInf.scale,
          AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
    have hpos_half : AInfZ7.coeQ7 (AInfZ7.ofZ7 inv2Z7) * (ofAInfQ7 (etaSer i).s4 * ofAInfQ7 (etaSer j).s0) =
        ofAInfQ7 (AInf.scale (1 / 2) ((etaSer i).s4 * (etaSer j).s0)) := by
      rw [← map_mul]
      apply AInfQ7.ext <;>
        simp [AInfZ7.coeQ7, AInfZ7.ofZ7, coe_inv2Z7, ofAInfQ7, AInf.scale,
          AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
    change AInfZ7.coeQ7 (AInfZ7.ofZ7 (-inv2Z7)) * (ofAInfQ7 (etaSer i).s0 * ofAInfQ7 (etaSer j).s4) +
        AInfZ7.coeQ7 (AInfZ7.ofZ7 (-1)) * (ofAInfQ7 (etaSer i).s1 * ofAInfQ7 (etaSer j).s3) +
        ofAInfQ7 (etaSer i).s3 * ofAInfQ7 (etaSer j).s1 +
        AInfZ7.coeQ7 (AInfZ7.ofZ7 inv2Z7) * (ofAInfQ7 (etaSer i).s4 * ofAInfQ7 (etaSer j).s0) = _
    rw [hneg_half, hneg_one, hpos_half]
  rw [hmatch, h]

/-- `Q_f(xSer2Z7, ySer2Z7, zSer2Z7) = 0` in `Ser2Z7`. -/
theorem qfPoly_at_inf_Ser2Z7 : qfPoly xSer2Z7 ySer2Z7 zSer2Z7 = 0 := by
  apply Ser2Z7.coeQ7_injective
  let f : Ser5 →+* Ser2Q7 :=
    { toFun := fun a => ⟨ofAInfQ7 a.s0, ofAInfQ7 a.s1⟩,
      map_one' := by apply Ser2Q7.ext <;> simp,
      map_mul' := fun _ _ => by apply Ser2Q7.ext <;> simp,
      map_zero' := by apply Ser2Q7.ext <;> simp,
      map_add' := fun _ _ => by apply Ser2Q7.ext <;> simp }
  have hq : qfPoly (f xSer) (f ySer) (f zSer) = 0 := by
    rw [← Stage2.map_qfPoly f, qfPoly_at_inf, map_zero]
  have hcoe : Ser2Z7.coeQ7 (qfPoly xSer2Z7 ySer2Z7 zSer2Z7) = qfPoly (f xSer) (f ySer) (f zSer) := by
    change Ser2Z7.coeHom (qfPoly xSer2Z7 ySer2Z7 zSer2Z7) = _
    rw [Stage2.map_qfPoly]
    rfl
  rw [hcoe, hq]; rfl

/-! ## Section 2: Canonical Symmetric `(3, 3)` Bidifferential `phi0XY/YZ/ZX` and `phiWXY/YZ/ZX` -/

/-- Canonical integer symmetric `(3, 3)` bidifferential numerator for `(x1*y2 - y1*x2)^2`. -/
def phi0XY {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
    x1 ^ 3 * x2 ^ 3 - 3 * x1 ^ 3 * x2 ^ 2 * z2 + 2 * x1 ^ 3 * x2 * y2 * z2 + x1 ^ 3 * x2 * z2 ^ 2
    - 3 * x1 ^ 3 * y2 * z2 ^ 2 + x1 ^ 3 * z2 ^ 3 - 6 * x1 ^ 2 * y1 * x2 ^ 2 * y2
    + 5 * x1 ^ 2 * y1 * x2 * y2 ^ 2 + 4 * x1 ^ 2 * y1 * x2 * y2 * z2
    - 3 * x1 ^ 2 * y1 * y2 ^ 2 * z2 + 2 * x1 ^ 2 * y1 * y2 * z2 ^ 2 - 3 * x1 ^ 2 * z1 * x2 ^ 3
    + 16 * x1 ^ 2 * z1 * x2 ^ 2 * z2 - 9 * x1 ^ 2 * z1 * x2 * y2 * z2
    - 9 * x1 ^ 2 * z1 * x2 * z2 ^ 2 + 18 * x1 ^ 2 * z1 * y2 * z2 ^ 2 - 6 * x1 ^ 2 * z1 * z2 ^ 3
    + 5 * x1 * y1 ^ 2 * x2 ^ 2 * y2 - 2 * x1 * y1 ^ 2 * x2 * y2 ^ 2
    - 9 * x1 * y1 ^ 2 * x2 * y2 * z2 + 2 * x1 * y1 ^ 2 * x2 * z2 ^ 2 - x1 * y1 ^ 2 * y2 ^ 3
    + 6 * x1 * y1 ^ 2 * y2 ^ 2 * z2 - 3 * x1 * y1 ^ 2 * y2 * z2 ^ 2 + 2 * x1 * y1 * z1 * x2 ^ 3
    + 4 * x1 * y1 * z1 * x2 ^ 2 * y2 - 9 * x1 * y1 * z1 * x2 ^ 2 * z2
    - 9 * x1 * y1 * z1 * x2 * y2 ^ 2 + 4 * x1 * y1 * z1 * x2 * z2 ^ 2 + 3 * x1 * y1 * z1 * y2 ^ 3
    + 2 * x1 * y1 * z1 * y2 ^ 2 * z2 - 12 * x1 * y1 * z1 * y2 * z2 ^ 2 + 4 * x1 * y1 * z1 * z2 ^ 3
    + x1 * z1 ^ 2 * x2 ^ 3 - 9 * x1 * z1 ^ 2 * x2 ^ 2 * z2 + 2 * x1 * z1 ^ 2 * x2 * y2 ^ 2
    + 4 * x1 * z1 ^ 2 * x2 * y2 * z2 + 9 * x1 * z1 ^ 2 * x2 * z2 ^ 2 - x1 * z1 ^ 2 * y2 ^ 3
    + 2 * x1 * z1 ^ 2 * y2 ^ 2 * z2 - 11 * x1 * z1 ^ 2 * y2 * z2 ^ 2 + 3 * x1 * z1 ^ 2 * z2 ^ 3
    - y1 ^ 3 * x2 * y2 ^ 2 + 3 * y1 ^ 3 * x2 * y2 * z2 - y1 ^ 3 * x2 * z2 ^ 2
    - 3 * y1 ^ 2 * z1 * x2 ^ 2 * y2 + 6 * y1 ^ 2 * z1 * x2 * y2 ^ 2
    + 2 * y1 ^ 2 * z1 * x2 * y2 * z2 + 2 * y1 ^ 2 * z1 * x2 * z2 ^ 2
    + 2 * y1 ^ 2 * z1 * y2 ^ 2 * z2 - 6 * y1 ^ 2 * z1 * y2 * z2 ^ 2 + 2 * y1 ^ 2 * z1 * z2 ^ 3
    - 3 * y1 * z1 ^ 2 * x2 ^ 3 + 2 * y1 * z1 ^ 2 * x2 ^ 2 * y2 + 18 * y1 * z1 ^ 2 * x2 ^ 2 * z2
    - 3 * y1 * z1 ^ 2 * x2 * y2 ^ 2 - 12 * y1 * z1 ^ 2 * x2 * y2 * z2
    - 11 * y1 * z1 ^ 2 * x2 * z2 ^ 2 - 6 * y1 * z1 ^ 2 * y2 ^ 2 * z2
    + 25 * y1 * z1 ^ 2 * y2 * z2 ^ 2 - 9 * y1 * z1 ^ 2 * z2 ^ 3 + z1 ^ 3 * x2 ^ 3
    - 6 * z1 ^ 3 * x2 ^ 2 * z2 + 4 * z1 ^ 3 * x2 * y2 * z2 + 3 * z1 ^ 3 * x2 * z2 ^ 2
    + 2 * z1 ^ 3 * y2 ^ 2 * z2 - 9 * z1 ^ 3 * y2 * z2 ^ 2 + 4 * z1 ^ 3 * z2 ^ 3

/-- Canonical integer symmetric `(3, 3)` bidifferential numerator for `(y1*z2 - z1*y2)^2`. -/
def phi0YZ {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
    3 * x1 ^ 2 * z1 * x2 ^ 2 * z2 - 2 * x1 ^ 2 * z1 * x2 * y2 ^ 2 - 6 * x1 ^ 2 * z1 * x2 * z2 ^ 2
    + x1 ^ 2 * z1 * y2 ^ 3 + 2 * x1 ^ 2 * z1 * y2 * z2 ^ 2 + x1 ^ 2 * z1 * z2 ^ 3
    - 2 * x1 * y1 ^ 2 * x2 ^ 2 * z2 + 2 * x1 * y1 ^ 2 * x2 * y2 ^ 2 - x1 * y1 ^ 2 * x2 * y2 * z2
    + 6 * x1 * y1 ^ 2 * x2 * z2 ^ 2 - x1 * y1 ^ 2 * y2 ^ 3 - 2 * x1 * y1 ^ 2 * y2 * z2 ^ 2
    - 2 * x1 * y1 ^ 2 * z2 ^ 3 - x1 * y1 * z1 * x2 * y2 ^ 2 - 2 * x1 * y1 * z1 * x2 * z2 ^ 2
    + 3 * x1 * y1 * z1 * z2 ^ 3 - 6 * x1 * z1 ^ 2 * x2 ^ 2 * z2 + 6 * x1 * z1 ^ 2 * x2 * y2 ^ 2
    - 2 * x1 * z1 ^ 2 * x2 * y2 * z2 + 16 * x1 * z1 ^ 2 * x2 * z2 ^ 2 - 3 * x1 * z1 ^ 2 * y2 ^ 3
    - 2 * x1 * z1 ^ 2 * y2 ^ 2 * z2 - 6 * x1 * z1 ^ 2 * z2 ^ 3 + y1 ^ 3 * x2 ^ 2 * z2
    - y1 ^ 3 * x2 * y2 ^ 2 - 3 * y1 ^ 3 * x2 * z2 ^ 2 + y1 ^ 3 * y2 ^ 3 + 2 * y1 ^ 3 * y2 * z2 ^ 2
    + y1 ^ 3 * z2 ^ 3 - 2 * y1 ^ 2 * z1 * x2 * z2 ^ 2 + 2 * y1 ^ 2 * z1 * y2 ^ 2 * z2
    - 3 * y1 ^ 2 * z1 * y2 * z2 ^ 2 + 6 * y1 ^ 2 * z1 * z2 ^ 3 + 2 * y1 * z1 ^ 2 * x2 ^ 2 * z2
    - 2 * y1 * z1 ^ 2 * x2 * y2 ^ 2 + 2 * y1 * z1 ^ 2 * y2 ^ 3 - 3 * y1 * z1 ^ 2 * y2 ^ 2 * z2
    - 7 * y1 * z1 ^ 2 * z2 ^ 3 + z1 ^ 3 * x2 ^ 2 * z2 - 2 * z1 ^ 3 * x2 * y2 ^ 2
    + 3 * z1 ^ 3 * x2 * y2 * z2 - 6 * z1 ^ 3 * x2 * z2 ^ 2 + z1 ^ 3 * y2 ^ 3
    + 6 * z1 ^ 3 * y2 ^ 2 * z2 - 7 * z1 ^ 3 * y2 * z2 ^ 2 + 7 * z1 ^ 3 * z2 ^ 3

/-- Canonical integer symmetric `(3, 3)` bidifferential numerator for `(z1*x2 - x1*z2)^2`. -/
def phi0ZX {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
    x1 ^ 3 * x2 ^ 2 * z2 - x1 ^ 3 * x2 * y2 * z2 - x1 ^ 3 * z2 ^ 3 + 2 * x1 ^ 2 * y1 * x2 ^ 2 * y2
    - 2 * x1 ^ 2 * y1 * x2 ^ 2 * z2 - 2 * x1 ^ 2 * y1 * x2 * y2 ^ 2 + x1 ^ 2 * y1 * x2 * z2 ^ 2
    - 2 * x1 ^ 2 * y1 * y2 * z2 ^ 2 + 3 * x1 ^ 2 * y1 * z2 ^ 3 + x1 ^ 2 * z1 * x2 ^ 3
    - 2 * x1 ^ 2 * z1 * x2 ^ 2 * y2 - 6 * x1 ^ 2 * z1 * x2 ^ 2 * z2
    + 6 * x1 ^ 2 * z1 * x2 * y2 * z2 + x1 ^ 2 * z1 * x2 * z2 ^ 2 + 6 * x1 ^ 2 * z1 * z2 ^ 3
    - 2 * x1 * y1 ^ 2 * x2 ^ 2 * y2 + 3 * x1 * y1 ^ 2 * x2 * y2 ^ 2
    + 2 * x1 * y1 ^ 2 * x2 * z2 ^ 2 + 2 * x1 * y1 ^ 2 * y2 * z2 ^ 2 - 3 * x1 * y1 ^ 2 * z2 ^ 3
    - x1 * y1 * z1 * x2 ^ 3 + 6 * x1 * y1 * z1 * x2 ^ 2 * z2 - 4 * x1 * y1 * z1 * x2 * y2 * z2
    - 3 * x1 * y1 * z1 * x2 * z2 ^ 2 + 3 * x1 * y1 * z1 * y2 * z2 ^ 2 - 2 * x1 * y1 * z1 * z2 ^ 3
    + x1 * z1 ^ 2 * x2 ^ 2 * y2 + x1 * z1 ^ 2 * x2 ^ 2 * z2 + 2 * x1 * z1 ^ 2 * x2 * y2 ^ 2
    - 3 * x1 * z1 ^ 2 * x2 * y2 * z2 + x1 * z1 ^ 2 * y2 * z2 ^ 2 - 7 * x1 * z1 ^ 2 * z2 ^ 3
    - 2 * y1 * z1 ^ 2 * x2 ^ 2 * y2 + 2 * y1 * z1 ^ 2 * x2 * y2 ^ 2
    + 3 * y1 * z1 ^ 2 * x2 * y2 * z2 + y1 * z1 ^ 2 * x2 * z2 ^ 2 + 2 * y1 * z1 ^ 2 * y2 * z2 ^ 2
    - 3 * y1 * z1 ^ 2 * z2 ^ 3 - z1 ^ 3 * x2 ^ 3 + 3 * z1 ^ 3 * x2 ^ 2 * y2
    + 6 * z1 ^ 3 * x2 ^ 2 * z2 - 3 * z1 ^ 3 * x2 * y2 ^ 2 - 2 * z1 ^ 3 * x2 * y2 * z2
    - 7 * z1 ^ 3 * x2 * z2 ^ 2 - 3 * z1 ^ 3 * y2 * z2 ^ 2 + 7 * z1 ^ 3 * z2 ^ 3

/-- Integer-cleared symmetric `3 × 3` normalization bilinear form `etaDen * (R^T A^{(W)} S)`. -/
def bilAWNum {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
  -117576 * x1 * x2 - 1489814 * (x1 * y2 + y1 * x2) + 101042 * (x1 * z2 + z1 * x2)
  + 1058958 * y1 * y2 - 3571296 * (y1 * z2 + z1 * y2) - 2004450 * z1 * z2

/-- The symmetric `3 × 3` `W`-normalization bilinear form `R^T A^{(W)} S` over `ℤ_[7]`. -/
noncomputable def bilAW (x1 y1 z1 x2 y2 z2 : ℤ_[7]) : ℤ_[7] :=
  DiskSpec.invEtaDenZ7 * bilAWNum x1 y1 z1 x2 y2 z2

/-- Full `W`-normalized symmetric `(3, 3)` bidifferential numerators over `ℤ_[7]`. -/
noncomputable def phiWXY (x1 y1 z1 x2 y2 z2 : ℤ_[7]) : ℤ_[7] :=
  phi0XY x1 y1 z1 x2 y2 z2 + (x1 * y2 - y1 * x2) ^ 2 * bilAW x1 y1 z1 x2 y2 z2

noncomputable def phiWYZ (x1 y1 z1 x2 y2 z2 : ℤ_[7]) : ℤ_[7] :=
  phi0YZ x1 y1 z1 x2 y2 z2 + (y1 * z2 - z1 * y2) ^ 2 * bilAW x1 y1 z1 x2 y2 z2

noncomputable def phiWZX (x1 y1 z1 x2 y2 z2 : ℤ_[7]) : ℤ_[7] :=
  phi0ZX x1 y1 z1 x2 y2 z2 + (z1 * x2 - x1 * z2) ^ 2 * bilAW x1 y1 z1 x2 y2 z2

theorem phi0XY_symm {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) :
    phi0XY x1 y1 z1 x2 y2 z2 = phi0XY x2 y2 z2 x1 y1 z1 := by unfold phi0XY; ring

theorem phi0YZ_symm {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) :
    phi0YZ x1 y1 z1 x2 y2 z2 = phi0YZ x2 y2 z2 x1 y1 z1 := by unfold phi0YZ; ring

theorem phi0ZX_symm {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) :
    phi0ZX x1 y1 z1 x2 y2 z2 = phi0ZX x2 y2 z2 x1 y1 z1 := by unfold phi0ZX; ring

theorem bilAWNum_symm {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) :
    bilAWNum x1 y1 z1 x2 y2 z2 = bilAWNum x2 y2 z2 x1 y1 z1 := by unfold bilAWNum; ring

theorem bilAW_symm (x1 y1 z1 x2 y2 z2 : ℤ_[7]) :
    bilAW x1 y1 z1 x2 y2 z2 = bilAW x2 y2 z2 x1 y1 z1 := by
  unfold bilAW; rw [bilAWNum_symm]

theorem phiWXY_symm (x1 y1 z1 x2 y2 z2 : ℤ_[7]) :
    phiWXY x1 y1 z1 x2 y2 z2 = phiWXY x2 y2 z2 x1 y1 z1 := by
  unfold phiWXY; rw [phi0XY_symm, bilAW_symm]; ring

theorem phiWYZ_symm (x1 y1 z1 x2 y2 z2 : ℤ_[7]) :
    phiWYZ x1 y1 z1 x2 y2 z2 = phiWYZ x2 y2 z2 x1 y1 z1 := by
  unfold phiWYZ; rw [phi0YZ_symm, bilAW_symm]; ring

theorem phiWZX_symm (x1 y1 z1 x2 y2 z2 : ℤ_[7]) :
    phiWZX x1 y1 z1 x2 y2 z2 = phiWZX x2 y2 z2 x1 y1 z1 := by
  unfold phiWZX; rw [phi0ZX_symm, bilAW_symm]; ring

private def compatXYYZ_c1 {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
    -3 * x1 * x2 ^ 2 * y2 ^ 2 * z2 + 2 * x1 * x2 * y2 ^ 4 + 6 * x1 * x2 * y2 ^ 2 * z2 ^ 2
    - x1 * y2 ^ 5 - 2 * x1 * y2 ^ 3 * z2 ^ 2 - x1 * y2 ^ 2 * z2 ^ 3 - 2 * y1 * x2 ^ 3 * y2 * z2
    + 2 * y1 * x2 ^ 2 * y2 ^ 3 + 12 * y1 * x2 ^ 2 * y2 * z2 ^ 2 - 3 * y1 * x2 * y2 ^ 4
    - 10 * y1 * x2 * y2 ^ 2 * z2 ^ 2 - 6 * y1 * x2 * y2 * z2 ^ 3 - 6 * y1 * y2 ^ 3 * z2 ^ 2
    + 21 * y1 * y2 ^ 2 * z2 ^ 3 - 8 * y1 * y2 * z2 ^ 4 + z1 * x2 ^ 3 * y2 ^ 2
    - 6 * z1 * x2 ^ 2 * y2 ^ 2 * z2 + 4 * z1 * x2 * y2 ^ 3 * z2 + 3 * z1 * x2 * y2 ^ 2 * z2 ^ 2
    + 2 * z1 * y2 ^ 4 * z2 - 9 * z1 * y2 ^ 3 * z2 ^ 2 + 4 * z1 * y2 ^ 2 * z2 ^ 3
private def compatXYYZ_c2 {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
    x1 ^ 3 * y1 ^ 2 * z2 + 6 * x1 ^ 3 * y1 * z1 * y2 - 6 * x1 ^ 2 * y1 ^ 3 * y2
    - 3 * x1 ^ 2 * y1 ^ 2 * z1 * x2 - 6 * x1 ^ 2 * y1 ^ 2 * z1 * z2
    - 12 * x1 ^ 2 * y1 * z1 ^ 2 * y2 + 2 * x1 * y1 ^ 4 * x2 + 5 * x1 * y1 ^ 4 * y2
    + 4 * x1 * y1 ^ 3 * z1 * z2 + 6 * x1 * y1 ^ 2 * z1 ^ 2 * x2 + 6 * x1 * y1 ^ 2 * z1 ^ 2 * y2
    + 3 * x1 * y1 ^ 2 * z1 ^ 2 * z2 + 2 * x1 * y1 * z1 ^ 3 * y2 - y1 ^ 5 * x2
    + 2 * y1 ^ 4 * z1 * z2 - 2 * y1 ^ 3 * z1 ^ 2 * x2 + 2 * y1 ^ 3 * z1 ^ 2 * y2
    - 9 * y1 ^ 3 * z1 ^ 2 * z2 - y1 ^ 2 * z1 ^ 3 * x2 - 3 * y1 ^ 2 * z1 ^ 3 * y2
    + 4 * y1 ^ 2 * z1 ^ 3 * z2

private def compatXYZX_c1 {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
    -5 * x1 * x2 ^ 4 * z2 + 2 * x1 * x2 ^ 3 * y2 ^ 2 + 18 * x1 * x2 ^ 3 * z2 ^ 2
    - x1 * x2 ^ 2 * y2 ^ 3 - 10 * x1 * x2 ^ 2 * y2 * z2 ^ 2 - 7 * x1 * x2 ^ 2 * z2 ^ 3
    - 4 * x1 * x2 * y2 ^ 2 * z2 ^ 2 + 18 * x1 * x2 * y2 * z2 ^ 3 - 8 * x1 * x2 * z2 ^ 4
    + 2 * y1 * x2 ^ 4 * y2 - 3 * y1 * x2 ^ 3 * y2 ^ 2 - 2 * y1 * x2 ^ 3 * z2 ^ 2
    - 2 * y1 * x2 ^ 2 * y2 * z2 ^ 2 + 3 * y1 * x2 ^ 2 * z2 ^ 3 + z1 * x2 ^ 5
    - 6 * z1 * x2 ^ 4 * z2 + 4 * z1 * x2 ^ 3 * y2 * z2 + 3 * z1 * x2 ^ 3 * z2 ^ 2
    + 2 * z1 * x2 ^ 2 * y2 ^ 2 * z2 - 9 * z1 * x2 ^ 2 * y2 * z2 ^ 2 + 4 * z1 * x2 ^ 2 * z2 ^ 3
private def compatXYZX_c2 {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
    x1 ^ 5 * z2 + 2 * x1 ^ 4 * y1 * y2 + 3 * x1 ^ 4 * z1 * x2 - 6 * x1 ^ 4 * z1 * z2
    - 6 * x1 ^ 3 * y1 ^ 2 * x2 - 3 * x1 ^ 3 * y1 ^ 2 * y2 + 4 * x1 ^ 3 * y1 * z1 * z2
    - 6 * x1 ^ 3 * z1 ^ 2 * x2 - 2 * x1 ^ 3 * z1 ^ 2 * y2 + 3 * x1 ^ 3 * z1 ^ 2 * z2
    + 7 * x1 ^ 2 * y1 ^ 3 * x2 + 2 * x1 ^ 2 * y1 ^ 2 * z1 * z2 + 6 * x1 ^ 2 * y1 * z1 ^ 2 * x2
    - 2 * x1 ^ 2 * y1 * z1 ^ 2 * y2 - 9 * x1 ^ 2 * y1 * z1 ^ 2 * z2 + x1 ^ 2 * z1 ^ 3 * x2
    + 3 * x1 ^ 2 * z1 ^ 3 * y2 + 4 * x1 ^ 2 * z1 ^ 3 * z2 + 4 * x1 * y1 ^ 2 * z1 ^ 2 * x2
    - 6 * x1 * y1 * z1 ^ 3 * x2

private def compatYZZX_c1 {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
    -7 * x1 * x2 ^ 4 * z2 + 7 * x1 * x2 ^ 3 * y2 ^ 2 - 5 * x1 * x2 ^ 3 * y2 * z2
    + 20 * x1 * x2 ^ 3 * z2 ^ 2 - 2 * x1 * x2 ^ 2 * y2 ^ 3 + x1 * x2 ^ 2 * y2 ^ 2 * z2
    + x1 * x2 ^ 2 * y2 * z2 ^ 2 - x1 * x2 ^ 2 * z2 ^ 3 - 5 * x1 * x2 * y2 ^ 4
    - x1 * x2 * y2 ^ 3 * z2 - 19 * x1 * x2 * y2 ^ 2 * z2 ^ 2 + 14 * x1 * x2 * y2 * z2 ^ 3
    - 14 * x1 * x2 * z2 ^ 4 - 4 * x1 * y2 ^ 3 * z2 ^ 2 + 14 * x1 * y2 ^ 2 * z2 ^ 3
    + 5 * y1 * x2 ^ 4 * z2 - 5 * y1 * x2 ^ 3 * y2 ^ 2 + 7 * y1 * x2 ^ 3 * y2 * z2
    - 18 * y1 * x2 ^ 3 * z2 ^ 2 - 2 * y1 * x2 ^ 2 * y2 ^ 3 + 3 * y1 * x2 ^ 2 * y2 ^ 2 * z2
    - 9 * y1 * x2 ^ 2 * y2 * z2 ^ 2 + 14 * y1 * x2 ^ 2 * z2 ^ 3 + 7 * y1 * x2 * y2 ^ 4
    - 3 * y1 * x2 * y2 ^ 3 * z2 + 16 * y1 * x2 * y2 ^ 2 * z2 ^ 2 - 14 * y1 * x2 * y2 * z2 ^ 3
    + 7 * y1 * y2 ^ 3 * z2 ^ 2 - 24 * y1 * y2 ^ 2 * z2 ^ 3 + 14 * y1 * y2 * z2 ^ 4
    + z1 * x2 ^ 4 * z2 - z1 * x2 ^ 3 * y2 ^ 2 + 3 * z1 * x2 ^ 3 * y2 * z2
    - 6 * z1 * x2 ^ 3 * z2 ^ 2 - 2 * z1 * x2 ^ 2 * y2 ^ 3 - 7 * z1 * x2 ^ 2 * y2 * z2 ^ 2
    + 7 * z1 * x2 ^ 2 * z2 ^ 3 + 3 * z1 * x2 * y2 ^ 4 + 2 * z1 * x2 * y2 ^ 3 * z2
    + 7 * z1 * x2 * y2 ^ 2 * z2 ^ 2 + 3 * z1 * y2 ^ 3 * z2 ^ 2 - 7 * z1 * y2 ^ 2 * z2 ^ 3
private def compatYZZX_c2 {R : Type*} [CommRing R] (x1 y1 z1 x2 y2 z2 : R) : R :=
    7 * x1 ^ 4 * z1 * x2 + 5 * x1 ^ 4 * z1 * y2 + x1 ^ 4 * z1 * z2 - 7 * x1 ^ 3 * y1 ^ 2 * x2
    - 5 * x1 ^ 3 * y1 ^ 2 * y2 - x1 ^ 3 * y1 ^ 2 * z2 - 5 * x1 ^ 3 * y1 * z1 * x2
    - 7 * x1 ^ 3 * y1 * z1 * y2 + 3 * x1 ^ 3 * y1 * z1 * z2 - 22 * x1 ^ 3 * z1 ^ 2 * x2
    - 18 * x1 ^ 3 * z1 ^ 2 * y2 - 6 * x1 ^ 3 * z1 ^ 2 * z2 + 12 * x1 ^ 2 * y1 ^ 3 * x2
    + 12 * x1 ^ 2 * y1 ^ 3 * y2 - 2 * x1 ^ 2 * y1 ^ 3 * z2 + x1 ^ 2 * y1 ^ 2 * z1 * x2
    + 3 * x1 ^ 2 * y1 ^ 2 * z1 * y2 + 29 * x1 ^ 2 * y1 * z1 ^ 2 * x2
    + 33 * x1 ^ 2 * y1 * z1 ^ 2 * y2 - 7 * x1 ^ 2 * y1 * z1 ^ 2 * z2 + 13 * x1 ^ 2 * z1 ^ 3 * x2
    + 14 * x1 ^ 2 * z1 ^ 3 * y2 + 7 * x1 ^ 2 * z1 ^ 3 * z2 - 5 * x1 * y1 ^ 4 * x2
    - 7 * x1 * y1 ^ 4 * y2 + 3 * x1 * y1 ^ 4 * z2 - x1 * y1 ^ 3 * z1 * x2
    - 3 * x1 * y1 ^ 3 * z1 * y2 + 2 * x1 * y1 ^ 3 * z1 * z2 - 5 * x1 * y1 ^ 2 * z1 ^ 2 * x2
    - 12 * x1 * y1 ^ 2 * z1 ^ 2 * y2 + 7 * x1 * y1 ^ 2 * z1 ^ 2 * z2 - 28 * x1 * y1 * z1 ^ 3 * x2
    - 28 * x1 * y1 * z1 ^ 3 * y2 - 4 * y1 ^ 3 * z1 ^ 2 * x2 - 7 * y1 ^ 3 * z1 ^ 2 * y2
    + 3 * y1 ^ 3 * z1 ^ 2 * z2 + 14 * y1 ^ 2 * z1 ^ 3 * x2 + 18 * y1 ^ 2 * z1 ^ 3 * y2
    - 7 * y1 ^ 2 * z1 ^ 3 * z2

theorem phi0_compat_XY_YZ {R : Type*} [CommRing R] {x1 y1 z1 x2 y2 z2 : R}
    (h1 : qfPoly x1 y1 z1 = 0) (h2 : qfPoly x2 y2 z2 = 0) :
    (y1 * z2 - z1 * y2) ^ 2 * phi0XY x1 y1 z1 x2 y2 z2 =
      (x1 * y2 - y1 * x2) ^ 2 * phi0YZ x1 y1 z1 x2 y2 z2 := by
  have hid : (y1 * z2 - z1 * y2) ^ 2 * phi0XY x1 y1 z1 x2 y2 z2 -
      (x1 * y2 - y1 * x2) ^ 2 * phi0YZ x1 y1 z1 x2 y2 z2 =
      compatXYYZ_c1 x1 y1 z1 x2 y2 z2 * qfPoly x1 y1 z1 +
      compatXYYZ_c2 x1 y1 z1 x2 y2 z2 * qfPoly x2 y2 z2 := by
    unfold phi0XY phi0YZ compatXYYZ_c1 compatXYYZ_c2 qfPoly; ring
  rw [h1, h2, mul_zero, mul_zero, add_zero] at hid
  exact sub_eq_zero.mp hid

theorem phi0_compat_XY_ZX {R : Type*} [CommRing R] {x1 y1 z1 x2 y2 z2 : R}
    (h1 : qfPoly x1 y1 z1 = 0) (h2 : qfPoly x2 y2 z2 = 0) :
    (z1 * x2 - x1 * z2) ^ 2 * phi0XY x1 y1 z1 x2 y2 z2 =
      (x1 * y2 - y1 * x2) ^ 2 * phi0ZX x1 y1 z1 x2 y2 z2 := by
  have hid : (z1 * x2 - x1 * z2) ^ 2 * phi0XY x1 y1 z1 x2 y2 z2 -
      (x1 * y2 - y1 * x2) ^ 2 * phi0ZX x1 y1 z1 x2 y2 z2 =
      compatXYZX_c1 x1 y1 z1 x2 y2 z2 * qfPoly x1 y1 z1 +
      compatXYZX_c2 x1 y1 z1 x2 y2 z2 * qfPoly x2 y2 z2 := by
    unfold phi0XY phi0ZX compatXYZX_c1 compatXYZX_c2 qfPoly; ring
  rw [h1, h2, mul_zero, mul_zero, add_zero] at hid
  exact sub_eq_zero.mp hid

theorem phi0_compat_YZ_ZX {R : Type*} [CommRing R] {x1 y1 z1 x2 y2 z2 : R}
    (h1 : qfPoly x1 y1 z1 = 0) (h2 : qfPoly x2 y2 z2 = 0) :
    (z1 * x2 - x1 * z2) ^ 2 * phi0YZ x1 y1 z1 x2 y2 z2 =
      (y1 * z2 - z1 * y2) ^ 2 * phi0ZX x1 y1 z1 x2 y2 z2 := by
  have hid : (z1 * x2 - x1 * z2) ^ 2 * phi0YZ x1 y1 z1 x2 y2 z2 -
      (y1 * z2 - z1 * y2) ^ 2 * phi0ZX x1 y1 z1 x2 y2 z2 =
      compatYZZX_c1 x1 y1 z1 x2 y2 z2 * qfPoly x1 y1 z1 +
      compatYZZX_c2 x1 y1 z1 x2 y2 z2 * qfPoly x2 y2 z2 := by
    unfold phi0YZ phi0ZX compatYZZX_c1 compatYZZX_c2 qfPoly; ring
  rw [h1, h2, mul_zero, mul_zero, add_zero] at hid
  exact sub_eq_zero.mp hid

theorem phiW_compat_XY_YZ {x1 y1 z1 x2 y2 z2 : ℤ_[7]}
    (h1 : qfPoly x1 y1 z1 = 0) (h2 : qfPoly x2 y2 z2 = 0) :
    (y1 * z2 - z1 * y2) ^ 2 * phiWXY x1 y1 z1 x2 y2 z2 =
      (x1 * y2 - y1 * x2) ^ 2 * phiWYZ x1 y1 z1 x2 y2 z2 := by
  unfold phiWXY phiWYZ
  have h := phi0_compat_XY_YZ h1 h2
  linear_combination h

theorem phiW_compat_XY_ZX {x1 y1 z1 x2 y2 z2 : ℤ_[7]}
    (h1 : qfPoly x1 y1 z1 = 0) (h2 : qfPoly x2 y2 z2 = 0) :
    (z1 * x2 - x1 * z2) ^ 2 * phiWXY x1 y1 z1 x2 y2 z2 =
      (x1 * y2 - y1 * x2) ^ 2 * phiWZX x1 y1 z1 x2 y2 z2 := by
  unfold phiWXY phiWZX
  have h := phi0_compat_XY_ZX h1 h2
  linear_combination h

theorem phiW_compat_YZ_ZX {x1 y1 z1 x2 y2 z2 : ℤ_[7]}
    (h1 : qfPoly x1 y1 z1 = 0) (h2 : qfPoly x2 y2 z2 = 0) :
    (z1 * x2 - x1 * z2) ^ 2 * phiWYZ x1 y1 z1 x2 y2 z2 =
      (y1 * z2 - z1 * y2) ^ 2 * phiWZX x1 y1 z1 x2 y2 z2 := by
  unfold phiWYZ phiWZX
  have h := phi0_compat_YZ_ZX h1 h2
  linear_combination h

/-! ## Section 3: Universal Degree-4 Polynomial Cocycle Identity (Step C) -/

/-- Homogeneous degree-4 polynomial in `(u, v, w)` with coefficients in `R`. -/
structure Deg4Form (R : Type*) where
  q4 : R
  q3u : R
  q3v : R
  q22 : R
  q21 : R
  q20 : R
  q13 : R
  q12 : R
  q11 : R
  q10 : R
  q04 : R
  q03 : R
  q02 : R
  q01 : R
  q00 : R

/-- Homogeneous degree-2 binary form `c2 * v^2 + c1 * u * v + c0 * u^2` with coefficients in `R`. -/
structure QuadForm2 (R : Type*) where
  c2 : R
  c1 : R
  c0 : R

def Deg4Form.eval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (Q : Deg4Form R)
    (u v w : S) : S :=
  φ Q.q4 * w ^ 4 + (φ Q.q3u * u + φ Q.q3v * v) * w ^ 3
  + (φ Q.q22 * v ^ 2 + φ Q.q21 * u * v + φ Q.q20 * u ^ 2) * w ^ 2
  + (φ Q.q13 * v ^ 3 + φ Q.q12 * u * v ^ 2 + φ Q.q11 * u ^ 2 * v + φ Q.q10 * u ^ 3) * w
  + (φ Q.q04 * v ^ 4 + φ Q.q03 * u * v ^ 3 + φ Q.q02 * u ^ 2 * v ^ 2 + φ Q.q01 * u ^ 3 * v + φ Q.q00 * u ^ 4)

def QuadForm2.eval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (C : QuadForm2 R)
    (u v : S) : S :=
  φ C.c2 * v ^ 2 + φ C.c1 * u * v + φ C.c0 * u ^ 2

theorem quad_coeffs_eq_zero_of_three_roots {D : Type*} [CommRing D] [IsDomain D]
    {p2 p1 p0 r1 r2 r3 : D}
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (h1 : p2 * r1 ^ 2 + p1 * r1 + p0 = 0)
    (h2 : p2 * r2 ^ 2 + p1 * r2 + p0 = 0)
    (h3 : p2 * r3 ^ 2 + p1 * r3 + p0 = 0) :
    p2 = 0 ∧ p1 = 0 ∧ p0 = 0 := by
  have h12' : r1 - r2 ≠ 0 := sub_ne_zero.mpr h12
  have h13' : r1 - r3 ≠ 0 := sub_ne_zero.mpr h13
  have h23' : r2 - r3 ≠ 0 := sub_ne_zero.mpr h23
  have hp2_mul : (r1 - r2) * (r1 - r3) * (r2 - r3) * p2 = 0 := by
    linear_combination (r2 - r3) * h1 - (r1 - r3) * h2 + (r1 - r2) * h3
  have hp2 : p2 = 0 :=
    (mul_eq_zero.mp hp2_mul).resolve_left (mul_ne_zero (mul_ne_zero h12' h13') h23')
  rw [hp2, zero_mul, zero_add] at h1 h2
  have hp1_mul : (r1 - r2) * p1 = 0 := by linear_combination h1 - h2
  have hp1 : p1 = 0 := (mul_eq_zero.mp hp1_mul).resolve_left h12'
  rw [hp1, zero_mul, zero_add] at h1
  exact ⟨hp2, hp1, h1⟩

private lemma poly_X_sub_C_ne_zero {R : Type*} [CommRing R] [Nontrivial R] (c : R) :
    Polynomial.X - Polynomial.C c ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : Polynomial R => p.coeff 1) h
  simp at h1

private lemma hom2_zero_of_poly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a2 a1 a0 : R}
    (h : Polynomial.C a2 * Polynomial.X ^ 2 + Polynomial.C a1 * Polynomial.X + Polynomial.C a0 = 0)
    (u v : S) :
    φ a2 * v ^ 2 + φ a1 * u * v + φ a0 * u ^ 2 = 0 := by
  have h2 : a2 = 0 := by have := congrArg (fun p : Polynomial R => p.coeff 2) h; simp [Polynomial.coeff_X_pow] at this; exact this
  have h1 : a1 = 0 := by have := congrArg (fun p : Polynomial R => p.coeff 1) h; simp [Polynomial.coeff_X_pow] at this; exact this
  have h0 : a0 = 0 := by have := congrArg (fun p : Polynomial R => p.coeff 0) h; simp [Polynomial.coeff_X_pow] at this; exact this
  rw [h2, h1, h0, map_zero]; ring

private lemma hom3_zero_of_poly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a3 a2 a1 a0 : R}
    (h : Polynomial.C a3 * Polynomial.X ^ 3 + Polynomial.C a2 * Polynomial.X ^ 2 +
         Polynomial.C a1 * Polynomial.X + Polynomial.C a0 = 0)
    (u v : S) :
    φ a3 * v ^ 3 + φ a2 * u * v ^ 2 + φ a1 * u ^ 2 * v + φ a0 * u ^ 3 = 0 := by
  have h3 : a3 = 0 := by have := congrArg (fun p : Polynomial R => p.coeff 3) h; simp [Polynomial.coeff_X_pow] at this; exact this
  have h2 : a2 = 0 := by have := congrArg (fun p : Polynomial R => p.coeff 2) h; simp [Polynomial.coeff_X_pow] at this; exact this
  have h1 : a1 = 0 := by have := congrArg (fun p : Polynomial R => p.coeff 1) h; simp [Polynomial.coeff_X_pow] at this; exact this
  have h0 : a0 = 0 := by have := congrArg (fun p : Polynomial R => p.coeff 0) h; simp [Polynomial.coeff_X_pow] at this; exact this
  rw [h3, h2, h1, h0, map_zero]; ring

private lemma hom4_zero_of_poly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a4 a3 a2 a1 a0 : R}
    (h : Polynomial.C a4 * Polynomial.X ^ 4 + Polynomial.C a3 * Polynomial.X ^ 3 +
         Polynomial.C a2 * Polynomial.X ^ 2 + Polynomial.C a1 * Polynomial.X + Polynomial.C a0 = 0)
    (u v : S) :
    φ a4 * v ^ 4 + φ a3 * u * v ^ 3 + φ a2 * u ^ 2 * v ^ 2 + φ a1 * u ^ 3 * v + φ a0 * u ^ 4 = 0 := by
  have h4 : a4 = 0 := by have := congrArg (fun p : Polynomial R => p.coeff 4) h; simp [Polynomial.coeff_X_pow] at this; exact this
  have h3 : a3 = 0 := by have := congrArg (fun p : Polynomial R => p.coeff 3) h; simp [Polynomial.coeff_X_pow] at this; exact this
  have h2 : a2 = 0 := by have := congrArg (fun p : Polynomial R => p.coeff 2) h; simp [Polynomial.coeff_X_pow] at this; exact this
  have h1 : a1 = 0 := by have := congrArg (fun p : Polynomial R => p.coeff 1) h; simp [Polynomial.coeff_X_pow] at this; exact this
  have h0 : a0 = 0 := by have := congrArg (fun p : Polynomial R => p.coeff 0) h; simp [Polynomial.coeff_X_pow] at this; exact this
  rw [h4, h3, h2, h1, h0, map_zero]; ring

theorem cocycle_poly_identity_universal {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    (φ : R →+* S) (Q : Deg4Form R)
    (v1 v2 v3 a1 a2 a3 b1 b2 b3 : R)
    (h12_1 : a1 * v1 + b1 = a3 * v1 + b3)
    (h12_2 : a1 * v2 + b1 = a2 * v2 + b2)
    (h23_3 : a2 * v3 + b2 = a3 * v3 + b3)
    (C1 C2 C3 : QuadForm2 R)
    (hC1 : Q.eval Polynomial.C 1 Polynomial.X (Polynomial.C a1 * Polynomial.X + Polynomial.C b1) =
      (Polynomial.X - Polynomial.C v1) * (Polynomial.X - Polynomial.C v2) * C1.eval Polynomial.C 1 Polynomial.X)
    (hC2 : Q.eval Polynomial.C 1 Polynomial.X (Polynomial.C a2 * Polynomial.X + Polynomial.C b2) =
      (Polynomial.X - Polynomial.C v2) * (Polynomial.X - Polynomial.C v3) * C2.eval Polynomial.C 1 Polynomial.X)
    (hC3 : Q.eval Polynomial.C 1 Polynomial.X (Polynomial.C a3 * Polynomial.X + Polynomial.C b3) =
      (Polynomial.X - Polynomial.C v1) * (Polynomial.X - Polynomial.C v3) * C3.eval Polynomial.C 1 Polynomial.X)
    (u v w : S) :
    let L1 := w - φ a1 * v - φ b1 * u
    let L2 := w - φ a2 * v - φ b2 * u
    let L3 := w - φ a3 * v - φ b3 * u
    let lam := -(a1 - a2) * (a1 - a3) * (v1 - v2)
    let cw := -lam * Q.q4
    let cu := cw * (b1 + b2 + b3) - lam * Q.q3u
    let cv := cw * (a1 + a2 + a3) - lam * Q.q3v;
    -(φ (v1 - v2)) * C1.eval φ u v * L2 * L3
      - (φ (v2 - v3)) * C2.eval φ u v * L1 * L3
      + (φ (v1 - v3)) * C3.eval φ u v * L1 * L2 =
      (φ cu * u + φ cv * v + φ cw * w) * L1 * L2 * L3 + φ lam * Q.eval φ u v w := by
  intro L1 L2 L3 lam cw cu cv
  have hrel1 : b1 - b3 = -(a1 - a3) * v1 := by linear_combination h12_1
  have hrel2 : b1 - b2 = -(a1 - a2) * v2 := by linear_combination h12_2
  have hrel3 : b2 - b3 = -(a2 - a3) * v3 := by linear_combination h23_3
  have hrel_a : (a1 - a2) * (v1 - v2) = (a2 - a3) * (v3 - v1) := by
    have hsum : (b1 - b2) + (b2 - b3) - (b1 - b3) = 0 := by ring
    linear_combination hsum - hrel2 - hrel3 + hrel1
  have hlam2 : lam = (a1 - a2) * (a2 - a3) * (v2 - v3) := by
    have hsum : (b1 - b2) + (b2 - b3) - (b1 - b3) = 0 := by ring
    have heq : (a1 - a3) * (v1 - v2) = -(a2 - a3) * (v2 - v3) := by
      linear_combination hsum - hrel2 - hrel3 + hrel1
    dsimp only [lam]
    linear_combination -(a1 - a2) * heq
  have hlam3 : lam = (a1 - a3) * (a2 - a3) * (v1 - v3) := by
    dsimp only [lam]
    linear_combination -(a1 - a3) * hrel_a
  let X : Polynomial R := Polynomial.X
  let r1 : Polynomial R := Polynomial.C a1 * X + Polynomial.C b1
  let r2 : Polynomial R := Polynomial.C a2 * X + Polynomial.C b2
  let r3 : Polynomial R := Polynomial.C a3 * X + Polynomial.C b3
  let c1P : Polynomial R := C1.eval Polynomial.C 1 X
  let c2P : Polynomial R := C2.eval Polynomial.C 1 X
  let c3P : Polynomial R := C3.eval Polynomial.C 1 X
  let q2P : Polynomial R := Polynomial.C Q.q22 * X ^ 2 + Polynomial.C Q.q21 * X + Polynomial.C Q.q20
  let q1P : Polynomial R := Polynomial.C Q.q13 * X ^ 3 + Polynomial.C Q.q12 * X ^ 2 + Polynomial.C Q.q11 * X + Polynomial.C Q.q10
  let q0P : Polynomial R := Polynomial.C Q.q04 * X ^ 4 + Polynomial.C Q.q03 * X ^ 3 + Polynomial.C Q.q02 * X ^ 2 + Polynomial.C Q.q01 * X + Polynomial.C Q.q00
  let p2 : Polynomial R := -(Polynomial.C (v1 - v2)) * c1P - (Polynomial.C (v2 - v3)) * c2P + (Polynomial.C (v1 - v3)) * c3P
    + (Polynomial.C cu + Polynomial.C cv * X) * (r1 + r2 + r3) - Polynomial.C cw * (r1 * r2 + r1 * r3 + r2 * r3) - Polynomial.C lam * q2P
  let p1 : Polynomial R := (Polynomial.C (v1 - v2)) * c1P * (r2 + r3) + (Polynomial.C (v2 - v3)) * c2P * (r1 + r3)
    - (Polynomial.C (v1 - v3)) * c3P * (r1 + r2)
    - (Polynomial.C cu + Polynomial.C cv * X) * (r1 * r2 + r1 * r3 + r2 * r3) + Polynomial.C cw * (r1 * r2 * r3) - Polynomial.C lam * q1P
  let p0 : Polynomial R := -(Polynomial.C (v1 - v2)) * c1P * (r2 * r3) - (Polynomial.C (v2 - v3)) * c2P * (r1 * r3)
    + (Polynomial.C (v1 - v3)) * c3P * (r1 * r2) + (Polynomial.C cu + Polynomial.C cv * X) * (r1 * r2 * r3) - Polynomial.C lam * q0P
  have hp_zero : p2 = 0 ∧ p1 = 0 ∧ p0 = 0 := by
    have hr12 : r1 - r2 = Polynomial.C (a1 - a2) * (X - Polynomial.C v2) := by
      dsimp only [r1, r2, X]
      have h := congrArg Polynomial.C hrel2
      simp only [map_sub, map_mul, map_neg] at h ⊢
      linear_combination h
    have hr13 : r1 - r3 = Polynomial.C (a1 - a3) * (X - Polynomial.C v1) := by
      dsimp only [r1, r3, X]
      have h := congrArg Polynomial.C hrel1
      simp only [map_sub, map_mul, map_neg] at h ⊢
      linear_combination h
    have hr23 : r2 - r3 = Polynomial.C (a2 - a3) * (X - Polynomial.C v3) := by
      dsimp only [r2, r3, X]
      have h := congrArg Polynomial.C hrel3
      simp only [map_sub, map_mul, map_neg] at h ⊢
      linear_combination h
    by_cases ha12 : a1 = a2
    · have hb12 : b1 = b2 := by rw [ha12] at hrel2; linear_combination hrel2
      have hr12_eq : r1 = r2 := by simp [r1, r2, ha12, hb12]
      have hlam0 : lam = 0 := by simp [lam, ha12]
      have hcw0 : cw = 0 := by simp [cw, hlam0]
      have hcu0 : cu = 0 := by simp [cu, hcw0, hlam0]
      have hcv0 : cv = 0 := by simp [cv, hcw0, hlam0]
      by_cases ha23 : a2 = a3
      · have hb23 : b2 = b3 := by rw [ha23] at hrel3; linear_combination hrel3
        have hr23_eq : r2 = r3 := by simp [r2, r3, ha23, hb23]
        have hcol_mul : (X - Polynomial.C v1) * (X - Polynomial.C v2) * (X - Polynomial.C v3) *
            (-(Polynomial.C (v1 - v2)) * c1P - (Polynomial.C (v2 - v3)) * c2P + (Polynomial.C (v1 - v3)) * c3P) = 0 := by
          have hB1 : (X - Polynomial.C v1) * (X - Polynomial.C v2) * c1P = Q.eval Polynomial.C 1 X r1 := hC1.symm
          have hB2 : (X - Polynomial.C v2) * (X - Polynomial.C v3) * c2P = Q.eval Polynomial.C 1 X r1 := by
            rw [hr12_eq]; exact hC2.symm
          have hB3 : (X - Polynomial.C v1) * (X - Polynomial.C v3) * c3P = Q.eval Polynomial.C 1 X r1 := by
            rw [hr12_eq, hr23_eq]; exact hC3.symm
          have hfac : -(Polynomial.C (v1 - v2)) * (X - Polynomial.C v3) -
              (Polynomial.C (v2 - v3)) * (X - Polynomial.C v1) +
              (Polynomial.C (v1 - v3)) * (X - Polynomial.C v2) = 0 := by
            simp only [map_sub]; ring
          linear_combination
            -(Polynomial.C (v1 - v2)) * (X - Polynomial.C v3) * hB1
            - (Polynomial.C (v2 - v3)) * (X - Polynomial.C v1) * hB2
            + (Polynomial.C (v1 - v3)) * (X - Polynomial.C v2) * hB3
            + Q.eval Polynomial.C 1 X r1 * hfac
        have hcol0 : -(Polynomial.C (v1 - v2)) * c1P - (Polynomial.C (v2 - v3)) * c2P + (Polynomial.C (v1 - v3)) * c3P = 0 :=
          (mul_eq_zero.mp hcol_mul).resolve_left
            (mul_ne_zero (mul_ne_zero (poly_X_sub_C_ne_zero v1) (poly_X_sub_C_ne_zero v2)) (poly_X_sub_C_ne_zero v3))
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [p2]; rw [hcu0, hcv0, hcw0, hlam0]; simp only [map_zero, zero_mul, add_zero, sub_zero]; exact hcol0
        · dsimp only [p1]; rw [hr12_eq, hr23_eq, hcu0, hcv0, hcw0, hlam0]
          simp only [map_zero, zero_mul, add_zero, sub_zero]
          linear_combination -(2 * r3) * hcol0
        · dsimp only [p0]; rw [hr12_eq, hr23_eq, hcu0, hcv0, hlam0]
          simp only [map_zero, zero_mul, add_zero, sub_zero]
          linear_combination (r3 ^ 2) * hcol0
      · have hv13 : v1 = v3 := by
          rw [ha12, hb12] at hrel1
          have h0 : (a2 - a3) * (v1 - v3) = 0 := by linear_combination hrel1 - hrel3
          have h1 := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha23)
          linear_combination h1
        have hC12_mul : (X - Polynomial.C v1) * (X - Polynomial.C v2) * (c1P - c2P) = 0 := by
          have h1 : (X - Polynomial.C v1) * (X - Polynomial.C v2) * c1P = Q.eval Polynomial.C 1 X r1 := hC1.symm
          have h2 : (X - Polynomial.C v2) * (X - Polynomial.C v1) * c2P = Q.eval Polynomial.C 1 X r1 := by
            rw [hr12_eq, hv13]; exact hC2.symm
          linear_combination h1 - h2
        have hC12 : c1P = c2P := sub_eq_zero.mp
          ((mul_eq_zero.mp hC12_mul).resolve_left (mul_ne_zero (poly_X_sub_C_ne_zero v1) (poly_X_sub_C_ne_zero v2)))
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [p2]; rw [hr12_eq, hv13, hC12, hcu0, hcv0, hcw0, hlam0]; simp only [sub_self, map_zero, map_sub]; ring
        · dsimp only [p1]; rw [hr12_eq, hv13, hC12, hcu0, hcv0, hcw0, hlam0]; simp only [sub_self, map_zero, map_sub]; ring
        · dsimp only [p0]; rw [hr12_eq, hv13, hC12, hcu0, hcv0, hlam0]; simp only [sub_self, map_zero, map_sub]; ring
    · by_cases ha23 : a2 = a3
      · have hb23 : b2 = b3 := by rw [ha23] at hrel3; linear_combination hrel3
        have hr23_eq : r2 = r3 := by simp [r2, r3, ha23, hb23]
        have hlam0 : lam = 0 := by rw [hlam2, ha23]; ring
        have hcw0 : cw = 0 := by simp [cw, hlam0]
        have hcu0 : cu = 0 := by simp [cu, hcw0, hlam0]
        have hcv0 : cv = 0 := by simp [cv, hcw0, hlam0]
        have hv12 : v1 = v2 := by
          rw [← ha23, ← hb23] at hrel1
          have h0 : (a1 - a2) * (v1 - v2) = 0 := by linear_combination hrel1 - hrel2
          have h1 := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha12)
          linear_combination h1
        have hC23_mul : (X - Polynomial.C v2) * (X - Polynomial.C v3) * (c2P - c3P) = 0 := by
          have h2 : (X - Polynomial.C v2) * (X - Polynomial.C v3) * c2P = Q.eval Polynomial.C 1 X r2 := hC2.symm
          have h3 : (X - Polynomial.C v2) * (X - Polynomial.C v3) * c3P = Q.eval Polynomial.C 1 X r2 := by
            rw [hr23_eq, ← hv12]; exact hC3.symm
          linear_combination h2 - h3
        have hC23 : c2P = c3P := sub_eq_zero.mp
          ((mul_eq_zero.mp hC23_mul).resolve_left (mul_ne_zero (poly_X_sub_C_ne_zero v2) (poly_X_sub_C_ne_zero v3)))
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [p2]; rw [hr23_eq, hv12, hC23, hcu0, hcv0, hcw0, hlam0]; simp only [sub_self, map_zero, map_sub]; ring
        · dsimp only [p1]; rw [hr23_eq, hv12, hC23, hcu0, hcv0, hcw0, hlam0]; simp only [sub_self, map_zero, map_sub]; ring
        · dsimp only [p0]; rw [hr23_eq, hv12, hC23, hcu0, hcv0, hlam0]; simp only [sub_self, map_zero, map_sub]; ring
      · by_cases ha13 : a1 = a3
        · have hb13 : b1 = b3 := by rw [ha13] at hrel1; linear_combination hrel1
          have hr13_eq : r1 = r3 := by simp [r1, r3, ha13, hb13]
          have hlam0 : lam = 0 := by simp [lam, ha13]
          have hcw0 : cw = 0 := by simp [cw, hlam0]
          have hcu0 : cu = 0 := by simp [cu, hcw0, hlam0]
          have hcv0 : cv = 0 := by simp [cv, hcw0, hlam0]
          have hv23 : v2 = v3 := by
            rw [ha13, hb13] at hrel2
            have h0 : (a2 - a3) * (v2 - v3) = 0 := by linear_combination -hrel3 - hrel2
            have h1 := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha23)
            linear_combination h1
          have hC13_mul : (X - Polynomial.C v1) * (X - Polynomial.C v3) * (c1P - c3P) = 0 := by
            have h1 : (X - Polynomial.C v1) * (X - Polynomial.C v3) * c1P = Q.eval Polynomial.C 1 X r1 := by
              rw [← hv23]; exact hC1.symm
            have h3 : (X - Polynomial.C v1) * (X - Polynomial.C v3) * c3P = Q.eval Polynomial.C 1 X r1 := by
              rw [hr13_eq]; exact hC3.symm
            linear_combination h1 - h3
          have hC13 : c1P = c3P := sub_eq_zero.mp
            ((mul_eq_zero.mp hC13_mul).resolve_left (mul_ne_zero (poly_X_sub_C_ne_zero v1) (poly_X_sub_C_ne_zero v3)))
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [p2]; rw [hr13_eq, hv23, hC13, hcu0, hcv0, hcw0, hlam0]; simp only [sub_self, map_zero, map_sub]; ring
          · dsimp only [p1]; rw [hr13_eq, hv23, hC13, hcu0, hcv0, hcw0, hlam0]; simp only [sub_self, map_zero, map_sub]; ring
          · dsimp only [p0]; rw [hr13_eq, hv23, hC13, hcu0, hcv0, hlam0]; simp only [sub_self, map_zero, map_sub]; ring
        · have hr12_ne : r1 ≠ r2 := fun h => by
            have h0 : r1 - r2 = 0 := sub_eq_zero.mpr h
            rw [hr12] at h0
            exact mul_ne_zero (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr ha12)) (poly_X_sub_C_ne_zero v2) h0
          have hr13_ne : r1 ≠ r3 := fun h => by
            have h0 : r1 - r3 = 0 := sub_eq_zero.mpr h
            rw [hr13] at h0
            exact mul_ne_zero (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr ha13)) (poly_X_sub_C_ne_zero v1) h0
          have hr23_ne : r2 ≠ r3 := fun h => by
            have h0 : r2 - r3 = 0 := sub_eq_zero.mpr h
            rw [hr23] at h0
            exact mul_ne_zero (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr ha23)) (poly_X_sub_C_ne_zero v3) h0
          have hP_eval : ∀ w' : Polynomial R,
              p2 * w' ^ 2 + p1 * w' + p0 =
                -(Polynomial.C (v1 - v2)) * c1P * (w' - r2) * (w' - r3)
                - (Polynomial.C (v2 - v3)) * c2P * (w' - r1) * (w' - r3)
                + (Polynomial.C (v1 - v3)) * c3P * (w' - r1) * (w' - r2)
                - (Polynomial.C cu + Polynomial.C cv * X + Polynomial.C cw * w') * (w' - r1) * (w' - r2) * (w' - r3)
                - Polynomial.C lam * Q.eval Polynomial.C 1 X w' := fun w' => by
            dsimp only [p2, p1, p0, cu, cv, cw, r1, r2, r3, q2P, q1P, q0P, Deg4Form.eval]
            simp only [map_sub, map_add, map_mul, map_neg]
            ring
          have h1 : p2 * r1 ^ 2 + p1 * r1 + p0 = 0 := by
            rw [hP_eval r1, hr12, hr13, hC1]
            dsimp only [lam, c1P]
            simp only [map_sub, map_mul, map_neg]; ring
          have h2 : p2 * r2 ^ 2 + p1 * r2 + p0 = 0 := by
            rw [hP_eval r2]
            have hr21 : r2 - r1 = -(Polynomial.C (a1 - a2) * (X - Polynomial.C v2)) := by linear_combination -hr12
            rw [hr21, hr23, hC2, hlam2]
            dsimp only [c2P]
            simp only [map_sub, map_mul]; ring
          have h3 : p2 * r3 ^ 2 + p1 * r3 + p0 = 0 := by
            rw [hP_eval r3]
            have hr31 : r3 - r1 = -(Polynomial.C (a1 - a3) * (X - Polynomial.C v1)) := by linear_combination -hr13
            have hr32 : r3 - r2 = -(Polynomial.C (a2 - a3) * (X - Polynomial.C v3)) := by linear_combination -hr23
            rw [hr31, hr32, hC3, hlam3]
            dsimp only [c3P, X]
            simp only [map_sub, map_mul]; ring
          exact quad_coeffs_eq_zero_of_three_roots hr12_ne hr13_ne hr23_ne h1 h2 h3
  let s12a := a1 * a2 + a1 * a3 + a2 * a3
  let s12m := a1 * b2 + a2 * b1 + a1 * b3 + a3 * b1 + a2 * b3 + a3 * b2
  let s12b := b1 * b2 + b1 * b3 + b2 * b3
  let s3a := a1 * a2 * a3
  let s3m2 := a1 * a2 * b3 + a1 * b2 * a3 + b1 * a2 * a3
  let s3m1 := a1 * b2 * b3 + b1 * a2 * b3 + b1 * b2 * a3
  let s3b := b1 * b2 * b3
  let p2_2 : R := -(v1 - v2) * C1.c2 - (v2 - v3) * C2.c2 + (v1 - v3) * C3.c2 + cv * (a1 + a2 + a3) - cw * s12a - lam * Q.q22
  let p2_1 : R := -(v1 - v2) * C1.c1 - (v2 - v3) * C2.c1 + (v1 - v3) * C3.c1 + cu * (a1 + a2 + a3) + cv * (b1 + b2 + b3) - cw * s12m - lam * Q.q21
  let p2_0 : R := -(v1 - v2) * C1.c0 - (v2 - v3) * C2.c0 + (v1 - v3) * C3.c0 + cu * (b1 + b2 + b3) - cw * s12b - lam * Q.q20
  let p1_3 : R := (v1 - v2) * C1.c2 * (a2 + a3) + (v2 - v3) * C2.c2 * (a1 + a3) - (v1 - v3) * C3.c2 * (a1 + a2) - cv * s12a + cw * s3a - lam * Q.q13
  let p1_2 : R := (v1 - v2) * (C1.c2 * (b2 + b3) + C1.c1 * (a2 + a3)) + (v2 - v3) * (C2.c2 * (b1 + b3) + C2.c1 * (a1 + a3))
    - (v1 - v3) * (C3.c2 * (b1 + b2) + C3.c1 * (a1 + a2)) - cu * s12a - cv * s12m + cw * s3m2 - lam * Q.q12
  let p1_1 : R := (v1 - v2) * (C1.c1 * (b2 + b3) + C1.c0 * (a2 + a3)) + (v2 - v3) * (C2.c1 * (b1 + b3) + C2.c0 * (a1 + a3))
    - (v1 - v3) * (C3.c1 * (b1 + b2) + C3.c0 * (a1 + a2)) - cu * s12m - cv * s12b + cw * s3m1 - lam * Q.q11
  let p1_0 : R := (v1 - v2) * C1.c0 * (b2 + b3) + (v2 - v3) * C2.c0 * (b1 + b3) - (v1 - v3) * C3.c0 * (b1 + b2) - cu * s12b + cw * s3b - lam * Q.q10
  let p0_4 : R := -(v1 - v2) * C1.c2 * (a2 * a3) - (v2 - v3) * C2.c2 * (a1 * a3) + (v1 - v3) * C3.c2 * (a1 * a2) + cv * s3a - lam * Q.q04
  let p0_3 : R := -(v1 - v2) * (C1.c2 * (a2 * b3 + a3 * b2) + C1.c1 * (a2 * a3)) - (v2 - v3) * (C2.c2 * (a1 * b3 + a3 * b1) + C2.c1 * (a1 * a3))
    + (v1 - v3) * (C3.c2 * (a1 * b2 + a2 * b1) + C3.c1 * (a1 * a2)) + cu * s3a + cv * s3m2 - lam * Q.q03
  let p0_2 : R := -(v1 - v2) * (C1.c2 * (b2 * b3) + C1.c1 * (a2 * b3 + a3 * b2) + C1.c0 * (a2 * a3))
    - (v2 - v3) * (C2.c2 * (b1 * b3) + C2.c1 * (a1 * b3 + a3 * b1) + C2.c0 * (a1 * a3))
    + (v1 - v3) * (C3.c2 * (b1 * b2) + C3.c1 * (a1 * b2 + a2 * b1) + C3.c0 * (a1 * a2)) + cu * s3m2 + cv * s3m1 - lam * Q.q02
  let p0_1 : R := -(v1 - v2) * (C1.c1 * (b2 * b3) + C1.c0 * (a2 * b3 + a3 * b2))
    - (v2 - v3) * (C2.c1 * (b1 * b3) + C2.c0 * (a1 * b3 + a3 * b1))
    + (v1 - v3) * (C3.c1 * (b1 * b2) + C3.c0 * (a1 * b2 + a2 * b1)) + cu * s3m1 + cv * s3b - lam * Q.q01
  let p0_0 : R := -(v1 - v2) * C1.c0 * (b2 * b3) - (v2 - v3) * C2.c0 * (b1 * b3) + (v1 - v3) * C3.c0 * (b1 * b2) + cu * s3b - lam * Q.q00
  have hp2_poly : Polynomial.C p2_2 * X ^ 2 + Polynomial.C p2_1 * X + Polynomial.C p2_0 = 0 := by
    rw [← hp_zero.1]
    dsimp only [p2, p2_2, p2_1, p2_0, c1P, c2P, c3P, QuadForm2.eval, r1, r2, r3, q2P, s12a, s12m, s12b]
    simp only [map_add, map_sub, map_mul, map_neg]; ring
  have hp1_poly : Polynomial.C p1_3 * X ^ 3 + Polynomial.C p1_2 * X ^ 2 + Polynomial.C p1_1 * X + Polynomial.C p1_0 = 0 := by
    rw [← hp_zero.2.1]
    dsimp only [p1, p1_3, p1_2, p1_1, p1_0, c1P, c2P, c3P, QuadForm2.eval, r1, r2, r3, q1P, s12a, s12m, s12b, s3a, s3m2, s3m1, s3b]
    simp only [map_add, map_sub, map_mul]; ring
  have hp0_poly : Polynomial.C p0_4 * X ^ 4 + Polynomial.C p0_3 * X ^ 3 + Polynomial.C p0_2 * X ^ 2 + Polynomial.C p0_1 * X + Polynomial.C p0_0 = 0 := by
    rw [← hp_zero.2.2]
    dsimp only [p0, p0_4, p0_3, p0_2, p0_1, p0_0, c1P, c2P, c3P, QuadForm2.eval, r1, r2, r3, q0P, s3a, s3m2, s3m1, s3b]
    simp only [map_add, map_sub, map_mul, map_neg]; ring
  have hS2 := hom2_zero_of_poly φ hp2_poly u v
  have hS1 := hom3_zero_of_poly φ hp1_poly u v
  have hS0 := hom4_zero_of_poly φ hp0_poly u v
  have hdiff : -(φ (v1 - v2)) * C1.eval φ u v * L2 * L3
      - (φ (v2 - v3)) * C2.eval φ u v * L1 * L3
      + (φ (v1 - v3)) * C3.eval φ u v * L1 * L2
      - ((φ cu * u + φ cv * v + φ cw * w) * L1 * L2 * L3 + φ lam * Q.eval φ u v w) =
      (φ p2_2 * v ^ 2 + φ p2_1 * u * v + φ p2_0 * u ^ 2) * w ^ 2
      + (φ p1_3 * v ^ 3 + φ p1_2 * u * v ^ 2 + φ p1_1 * u ^ 2 * v + φ p1_0 * u ^ 3) * w
      + (φ p0_4 * v ^ 4 + φ p0_3 * u * v ^ 3 + φ p0_2 * u ^ 2 * v ^ 2 + φ p0_1 * u ^ 3 * v + φ p0_0 * u ^ 4) := by
    dsimp only [L1, L2, L3, QuadForm2.eval, Deg4Form.eval,
      p2_2, p2_1, p2_0, p1_3, p1_2, p1_1, p1_0, p0_4, p0_3, p0_2, p0_1, p0_0,
      cu, cv, cw, s12a, s12m, s12b, s3a, s3m2, s3m1, s3b]
    simp only [map_add, map_sub, map_mul, map_neg]
    ring
  rw [hS2, hS1, hS0, zero_mul, zero_mul, zero_add, zero_add] at hdiff
  exact sub_eq_zero.mp hdiff

end BdmtvSplitCartan13.Stage4
