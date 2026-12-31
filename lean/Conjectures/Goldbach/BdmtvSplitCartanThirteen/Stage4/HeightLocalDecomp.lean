import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.FiniteFields
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.PadicIntegrals
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindDiff
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalBaseChange
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalShift

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Local Height Decomposition: Infinity Place and Tiny-Divisor Rational Factorization

Constructs `Ser5Z7.inv`, `evalV_Ser5Z7`, the degree-4 infinity place `L1_spec` over `ZMod 7`,
and proves `exists_tiny_func_decomp`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical

/-! ## Section 3: `Ser5Z7.inv`, `evalV_Ser5Z7`, and the Infinity Place `L1_spec` over `ZMod 7` -/

/-- Ring homomorphism `ℤ_[7] →+* Ser5Z7`. -/
noncomputable def Ser5Z7.ofZ7Hom : ℤ_[7] →+* Ser5Z7 where
  toFun := Ser5Z7.ofZ7
  map_one' := rfl
  map_mul' a b := by
    apply Ser5Z7.ext
    · change AInfZ7.ofZ7 (a * b) = AInfZ7.ofZ7 a * AInfZ7.ofZ7 b
      apply AInfZ7.coeQ7_injective
      rw [AInfZ7.coeQ7_mul]
      apply AInfQ7.ext <;>
        simp [AInfZ7.coeQ7, AInfZ7.ofZ7, AInfQ7.mul_c0, AInfQ7.mul_c1, AInfQ7.mul_c2, AInfQ7.mul_c3]
    · simp [Ser5Z7.ofZ7, Ser5Z7.ofAInf]
    · simp [Ser5Z7.ofZ7, Ser5Z7.ofAInf]
    · simp [Ser5Z7.ofZ7, Ser5Z7.ofAInf]
    · simp [Ser5Z7.ofZ7, Ser5Z7.ofAInf]
  map_zero' := rfl
  map_add' _ _ := by
    apply Ser5Z7.ext <;> apply AInfZ7.ext <;> simp [Ser5Z7.ofZ7, Ser5Z7.ofAInf, AInfZ7.ofZ7]

/-- Explicit inverse in `Ser5Z7` of any series `a` with `toAInfF7 a.s0 ≠ 0`
(using `1 - n + n^2 - n^3 + n^4` where `n = ⟨0, a.s1*i0, a.s2*i0, a.s3*i0, a.s4*i0⟩` has `n^5 = 0`). -/
noncomputable def Ser5Z7.inv (a : Ser5Z7) (h : toAInfF7 a.s0 ≠ ⟨0, 0, 0, 0⟩) : Ser5Z7 :=
  let i0 := invAInfZ7 a.s0 h
  let n : Ser5Z7 := ⟨0, a.s1 * i0, a.s2 * i0, a.s3 * i0, a.s4 * i0⟩
  Ser5Z7.ofAInf i0 * (1 - n + n ^ 2 - n ^ 3 + n ^ 4)

theorem Ser5Z7.mul_inv (a : Ser5Z7) (h : toAInfF7 a.s0 ≠ ⟨0, 0, 0, 0⟩) :
    a * Ser5Z7.inv a h = 1 := by
  let i0 := invAInfZ7 a.s0 h
  let n : Ser5Z7 := ⟨0, a.s1 * i0, a.s2 * i0, a.s3 * i0, a.s4 * i0⟩
  have ha_mul : a * Ser5Z7.ofAInf i0 = 1 + n := by
    apply Ser5Z7.ext <;> simp [Ser5Z7.ofAInf, n, i0, mul_invAInfZ7]
  have hn5 : n ^ 5 = 0 := by
    have hn2 : n ^ 2 = ⟨0, 0, n.s1 * n.s1, n.s1 * n.s2 + n.s2 * n.s1,
        n.s1 * n.s3 + n.s2 * n.s2 + n.s3 * n.s1⟩ := by
      rw [sq]; apply Ser5Z7.ext <;> simp [n]
    have hn4 : n ^ 4 = ⟨0, 0, 0, 0, (n.s1 * n.s1) * (n.s1 * n.s1)⟩ := by
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, hn2]
      apply Ser5Z7.ext <;> simp
    rw [pow_succ, hn4]; apply Ser5Z7.ext <;> simp [n]
  change a * (Ser5Z7.ofAInf i0 * (1 - n + n ^ 2 - n ^ 3 + n ^ 4)) = 1
  rw [← mul_assoc, ha_mul]
  linear_combination hn5

theorem Ser5Z7.inv_mul (a : Ser5Z7) (h : toAInfF7 a.s0 ≠ ⟨0, 0, 0, 0⟩) :
    Ser5Z7.inv a h * a = 1 := by rw [mul_comm, Ser5Z7.mul_inv]

theorem Ser5Z7.toSer2_inv (a : Ser5Z7) (h : toAInfF7 a.s0 ≠ ⟨0, 0, 0, 0⟩) :
    (Ser5Z7.inv a h).toSer2 = Ser2Z7.inv a.toSer2 h := by
  have hm : a.toSer2 * (Ser5Z7.inv a h).toSer2 = 1 := congrArg Ser5Z7.toSer2 (Ser5Z7.mul_inv a h)
  have hinv : Ser2Z7.inv a.toSer2 h * a.toSer2 = 1 :=
    Ser2Z7.inv_mul a.toSer2 (show toAInfF7 a.toSer2.s0 ≠ ⟨0, 0, 0, 0⟩ from h)
  calc (Ser5Z7.inv a h).toSer2
      = (Ser2Z7.inv a.toSer2 h * a.toSer2) * (Ser5Z7.inv a h).toSer2 := by
        rw [hinv, one_mul]
    _ = Ser2Z7.inv a.toSer2 h * (a.toSer2 * (Ser5Z7.inv a h).toSer2) := mul_assoc _ _ _
    _ = Ser2Z7.inv a.toSer2 h := by rw [hm, mul_one]

/-- Evaluation of `g ∈ V d ℤ_[7]` at `L1 = 0` in `Ser5Z7`. -/
noncomputable def evalV_Ser5Z7 (d : ℕ) (g : Stage2.V d ℤ_[7]) : Ser5Z7 :=
  Stage2.evalV d (Stage2.mapV d Ser5Z7.ofZ7Hom g) xSerZ7 ySerZ7 zSerZ7

private def ofZMod7AInfF7 (c : ZMod 7) : AInfF7 := ⟨c, 0, 0, 0⟩

namespace AInfF7

instance : Zero AInfF7 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One AInfF7 := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add AInfF7 := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩⟩
instance : Neg AInfF7 := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩⟩
instance : Sub AInfF7 := ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩⟩
instance : Mul AInfF7 := ⟨AInfF7.mul⟩
instance : NatCast AInfF7 := ⟨fun n => ofZMod7AInfF7 n⟩
instance : IntCast AInfF7 := ⟨fun z => ofZMod7AInfF7 z⟩

@[simp] lemma zero_c0 : (0 : AInfF7).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : AInfF7).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : AInfF7).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : AInfF7).c3 = 0 := rfl
@[simp] lemma one_c0 : (1 : AInfF7).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : AInfF7).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : AInfF7).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : AInfF7).c3 = 0 := rfl
@[simp] lemma add_c0 (a b : AInfF7) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_c1 (a b : AInfF7) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma add_c2 (a b : AInfF7) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma add_c3 (a b : AInfF7) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] lemma neg_c0 (a : AInfF7) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : AInfF7) : (-a).c1 = -a.c1 := rfl
@[simp] lemma neg_c2 (a : AInfF7) : (-a).c2 = -a.c2 := rfl
@[simp] lemma neg_c3 (a : AInfF7) : (-a).c3 = -a.c3 := rfl
@[simp] lemma sub_c0 (a b : AInfF7) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : AInfF7) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma sub_c2 (a b : AInfF7) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma sub_c3 (a b : AInfF7) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : AInfF7).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : AInfF7).c1 = 0 := rfl
@[simp] lemma natCast_c2 (n : ℕ) : (n : AInfF7).c2 = 0 := rfl
@[simp] lemma natCast_c3 (n : ℕ) : (n : AInfF7).c3 = 0 := rfl
@[simp] lemma intCast_c0 (z : ℤ) : (z : AInfF7).c0 = z := rfl
@[simp] lemma intCast_c1 (z : ℤ) : (z : AInfF7).c1 = 0 := rfl
@[simp] lemma intCast_c2 (z : ℤ) : (z : AInfF7).c2 = 0 := rfl
@[simp] lemma intCast_c3 (z : ℤ) : (z : AInfF7).c3 = 0 := rfl

lemma mul_c0 (a b : AInfF7) : (a * b).c0 =
    a.c0 * b.c0 + 3 * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    - 6 * (a.c2 * b.c3 + a.c3 * b.c2) + 6 * (a.c3 * b.c3) := rfl
lemma mul_c1 (a b : AInfF7) : (a * b).c1 =
    (a.c0 * b.c1 + a.c1 * b.c0) + 6 * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    + 5 * (a.c2 * b.c3 + a.c3 * b.c2) + 6 * (a.c3 * b.c3) := rfl
lemma mul_c2 (a b : AInfF7) : (a * b).c2 =
    (a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0) + 5 * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    + 3 * (a.c2 * b.c3 + a.c3 * b.c2) + 1 * (a.c3 * b.c3) := rfl
lemma mul_c3 (a b : AInfF7) : (a * b).c3 =
    (a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0)
    - 2 * (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1)
    + 2 * (a.c2 * b.c3 + a.c3 * b.c2) + 6 * (a.c3 * b.c3) := rfl

private noncomputable def liftAInfF7 (x : AInfF7) : AInfZ7 :=
  ⟨(x.c0.val : ℤ_[7]), (x.c1.val : ℤ_[7]), (x.c2.val : ℤ_[7]), (x.c3.val : ℤ_[7])⟩

private lemma toAInfF7_lift (x : AInfF7) : toAInfF7 (liftAInfF7 x) = x := by
  apply AInfF7.ext <;> simp [liftAInfF7, toAInfF7]

private lemma toAInfF7_add (a b : AInfZ7) : toAInfF7 (a + b) = toAInfF7 a + toAInfF7 b := by
  apply AInfF7.ext <;> simp [toAInfF7]

private lemma toAInfF7_mul' (a b : AInfZ7) : toAInfF7 (a * b) = toAInfF7 a * toAInfF7 b :=
  toAInfF7_mul a b

instance : CommRing AInfF7 :=
  { zero_add := fun a => by apply AInfF7.ext <;> simp, add_zero := fun a => by apply AInfF7.ext <;> simp,
    nsmul := nsmulRec, add_assoc := fun a b c => by apply AInfF7.ext <;> simp <;> ring,
    zsmul := zsmulRec, add_comm := fun a b => by apply AInfF7.ext <;> simp <;> ring,
    natCast := Nat.cast,
    natCast_zero := by apply AInfF7.ext <;> simp,
    natCast_succ := fun n => by apply AInfF7.ext <;> simp,
    intCast := Int.cast,
    intCast_ofNat := fun n => by apply AInfF7.ext <;> simp,
    intCast_negSucc := fun n => by apply AInfF7.ext <;> simp,
    neg_add_cancel := fun a => by apply AInfF7.ext <;> simp,
    left_distrib := fun a b c => by
      rw [← toAInfF7_lift a, ← toAInfF7_lift b, ← toAInfF7_lift c,
        ← toAInfF7_add, ← toAInfF7_mul', ← toAInfF7_mul', ← toAInfF7_mul', ← toAInfF7_add]
      congr 1; ring,
    right_distrib := fun a b c => by
      rw [← toAInfF7_lift a, ← toAInfF7_lift b, ← toAInfF7_lift c,
        ← toAInfF7_add, ← toAInfF7_mul', ← toAInfF7_mul', ← toAInfF7_mul', ← toAInfF7_add]
      congr 1; ring,
    zero_mul := fun a => by apply AInfF7.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3],
    mul_zero := fun a => by apply AInfF7.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3],
    mul_assoc := fun a b c => by
      rw [← toAInfF7_lift a, ← toAInfF7_lift b, ← toAInfF7_lift c,
        ← toAInfF7_mul', ← toAInfF7_mul', ← toAInfF7_mul', ← toAInfF7_mul']
      congr 1; ring,
    one_mul := fun a => by apply AInfF7.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3],
    mul_one := fun a => by apply AInfF7.ext <;> simp [mul_c0, mul_c1, mul_c2, mul_c3],
    mul_comm := fun a b => by
      rw [← toAInfF7_lift a, ← toAInfF7_lift b, ← toAInfF7_mul', ← toAInfF7_mul']
      congr 1; ring,
    sub_eq_add_neg := fun a b => by apply AInfF7.ext <;> simp [sub_eq_add_neg] }

end AInfF7

/-- Surjective ring homomorphism `toAInfF7Hom : AInfZ7 →+* AInfF7`. -/
noncomputable def toAInfF7Hom : AInfZ7 →+* AInfF7 where
  toFun := toAInfF7
  map_one' := by apply AInfF7.ext <;> simp [toAInfF7]
  map_mul' := toAInfF7_mul
  map_zero' := by apply AInfF7.ext <;> simp [toAInfF7]
  map_add' _ _ := by apply AInfF7.ext <;> simp [toAInfF7]

/-- Every nonzero element of `AInfF7` is invertible (making `AInfF7` a field of order `7^4`). -/
theorem isUnit_AInfF7_of_ne_zero (x : AInfF7) (hx : x ≠ 0) : IsUnit x := by
  let aZ : AInfZ7 := ⟨(x.c0.val : ℤ_[7]), (x.c1.val : ℤ_[7]), (x.c2.val : ℤ_[7]), (x.c3.val : ℤ_[7])⟩
  have haZ : toAInfF7 aZ = x := by
    apply AInfF7.ext <;> simp [aZ, toAInfF7]
  have hne : toAInfF7 aZ ≠ ⟨0, 0, 0, 0⟩ := by rwa [haZ]
  have hu := isUnit_in_AInfZ7_of_mod7 aZ hne
  simpa [toAInfF7Hom, haZ] using hu.map toAInfF7Hom

instance : Nontrivial AInfF7 := ⟨⟨0, 1, by decide⟩⟩

instance : IsDomain AInfF7 := by
  have : NoZeroDivisors AInfF7 := ⟨by
    intro a b hab
    by_contra h
    push Not at h
    rcases isUnit_AInfF7_of_ne_zero a h.1 with ⟨ua, hua⟩
    have hb0 : b = 0 := by
      calc b = (ua⁻¹.1 * a) * b := by rw [← hua, ua.inv_mul, one_mul]
        _ = ua⁻¹.1 * (a * b) := mul_assoc _ _ _
        _ = 0 := by rw [hab, mul_zero]
    exact h.2 hb0⟩
  exact NoZeroDivisors.to_isDomain AInfF7

/-- Canonical embedding `ZMod 7 →+* AInfF7`. -/
def zmod7ToAInfF7 : ZMod 7 →+* AInfF7 where
  toFun := ofZMod7AInfF7
  map_one' := rfl
  map_mul' a b := by
    apply AInfF7.ext <;>
      simp [ofZMod7AInfF7, AInfF7.mul_c0, AInfF7.mul_c1, AInfF7.mul_c2, AInfF7.mul_c3]
  map_zero' := rfl
  map_add' a b := by apply AInfF7.ext <;> simp [ofZMod7AInfF7]

/-- Explicit inverse of `z0 = -1 - α = ⟨6, 6, 0, 0⟩` in `AInfF7`. -/
private def invZ0AInfF7 : AInfF7 := ⟨0, 2, 2, 2⟩

private theorem z0_mul_invZ0AInfF7 : (⟨6, 6, 0, 0⟩ : AInfF7) * invZ0AInfF7 = 1 := by decide

/-- Evaluation ring homomorphism `φ_L1 : QfAffRing (ZMod 7) →+* AInfF7` at the infinity divisor `L1 = 0`. -/
noncomputable def evalL1Mod7 : Stage2.QfAffRing (ZMod 7) →+* AInfF7 := by
  let x0 : AInfF7 := ⟨0, 1, 0, 0⟩
  let y0 : AInfF7 := ⟨1, 0, 0, 0⟩
  let xAff : AInfF7 := x0 * invZ0AInfF7
  let yAff : AInfF7 := y0 * invZ0AInfF7
  refine AdjoinRoot.lift (Polynomial.eval₂RingHom zmod7ToAInfF7 yAff) xAff ?_
  have hC : ∀ c : ZMod 7, Polynomial.eval₂RingHom zmod7ToAInfF7 yAff (Polynomial.C c) =
      zmod7ToAInfF7 c := fun c => Polynomial.eval₂_C _ _
  have hX : Polynomial.eval₂RingHom zmod7ToAInfF7 yAff Polynomial.X = yAff :=
    Polynomial.eval₂_X _ _
  unfold Stage2.qfPolyY
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_neg,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Polynomial.eval₂_one, Polynomial.eval₂_ofNat, map_add, map_sub, map_neg, map_mul,
    map_pow, map_one, map_ofNat, hX]
  decide

/-- The unique degree-4 closed point `L1_spec` of `Q_f / ZMod 7` where `X + Y + Z = 0`. -/
noncomputable def L1_spec : IsDedekindDomain.HeightOneSpectrum (Stage2.QfAffRing (ZMod 7)) where
  asIdeal := RingHom.ker evalL1Mod7
  isPrime := RingHom.ker_isPrime evalL1Mod7
  ne_bot := by
    intro hbot
    have hmem : Stage2.affX (ZMod 7) + Stage2.affY (ZMod 7) + 1 ∈ RingHom.ker evalL1Mod7 := by
      change evalL1Mod7 (Stage2.affX (ZMod 7) + Stage2.affY (ZMod 7) + 1) = 0
      rw [map_add, map_add, map_one]
      have hx : evalL1Mod7 (Stage2.affX (ZMod 7)) = (⟨0, 1, 0, 0⟩ : AInfF7) * invZ0AInfF7 := by
        unfold evalL1Mod7; dsimp only; exact AdjoinRoot.lift_root _
      have hy : evalL1Mod7 (Stage2.affY (ZMod 7)) = (⟨1, 0, 0, 0⟩ : AInfF7) * invZ0AInfF7 := by
        change evalL1Mod7 (AdjoinRoot.of (Stage2.qfPolyY (ZMod 7)) Polynomial.X) = _
        unfold evalL1Mod7; dsimp only; rw [AdjoinRoot.lift_of]; exact Polynomial.eval₂_X _ _
      rw [hx, hy]; decide
    rw [hbot, Ideal.mem_bot] at hmem
    have hne : Stage2.affX (ZMod 7) + Stage2.affY (ZMod 7) + 1 ≠ 0 := by
      intro h0
      have h1 := congrArg (Stage2.infEmb (ZMod 7) .P0)
        (congrArg (algebraMap (Stage2.QfAffRing (ZMod 7)) (Stage2.QfFuncField (ZMod 7))) h0)
      rw [map_zero, map_zero, map_add, map_add, map_one, map_add, map_add, map_one,
        Stage2.infEmb_affX, Stage2.infEmb_affY] at h1
      have hc := congrArg (fun s : LaurentSeries (ZMod 7) => s.coeff (-2)) h1
      have ha : (Stage2.infAlpha (ZMod 7) .P0).coeff (-2) = 1 := by
        have := (Stage2.infEmb_mon_order_P0 (ZMod 7) 1 0).2; simpa using this
      have hy : (Stage2.laurentTInv (ZMod 7)).coeff (-2) = 0 := by
        simp [Stage2.laurentTInv]
      have h1c : (1 : LaurentSeries (ZMod 7)).coeff (-2) = 0 := by
        simp [HahnSeries.coeff_one]
      rw [HahnSeries.coeff_add, HahnSeries.coeff_add, ha, hy, h1c, add_zero, add_zero,
        HahnSeries.coeff_zero] at hc
      exact one_ne_zero hc
    exact hne hmem

theorem placeDeg_L1_spec_le_four : Stage2.placeDeg (Stage2.Place.fin L1_spec) ≤ 4 := by
  let liftL1 : (Stage2.QfAffRing (ZMod 7) ⧸ L1_spec.asIdeal) →+* AInfF7 :=
    Ideal.Quotient.lift L1_spec.asIdeal evalL1Mod7 (fun _ h => h)
  let fLin : (Stage2.QfAffRing (ZMod 7) ⧸ L1_spec.asIdeal) →ₗ[ZMod 7] (Fin 4 → ZMod 7) :=
    { toFun := fun q => AInfF7.coord (liftL1 q)
      map_add' := fun a b => by
        rw [map_add]
        ext i; fin_cases i <;> rfl
      map_smul' := fun c a => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hc : evalL1Mod7 (algebraMap (ZMod 7) (Stage2.QfAffRing (ZMod 7)) c) = ofZMod7AInfF7 c := by
          change evalL1Mod7 (AdjoinRoot.of (Stage2.qfPolyY (ZMod 7)) (Polynomial.C c)) = _
          unfold evalL1Mod7; dsimp only; rw [AdjoinRoot.lift_of]; exact Polynomial.eval₂_C _ _
        have hsm : c • Ideal.Quotient.mk L1_spec.asIdeal x =
            Ideal.Quotient.mk L1_spec.asIdeal (algebraMap (ZMod 7) (Stage2.QfAffRing (ZMod 7)) c * x) := by
          rw [Algebra.smul_def]; rfl
        have hmk : ∀ z, liftL1 (Ideal.Quotient.mk L1_spec.asIdeal z) = evalL1Mod7 z := fun _ => rfl
        rw [hsm, hmk, hmk, map_mul, hc]
        ext i; fin_cases i <;>
          simp [AInfF7.coord, ofZMod7AInfF7, AInfF7.mul_c0, AInfF7.mul_c1, AInfF7.mul_c2, AInfF7.mul_c3] }
  have hinj : Function.Injective fLin := by
    intro a b hab
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.Quotient.eq]
    change evalL1Mod7 (x - y) = 0
    rw [map_sub, sub_eq_zero]
    apply AInfF7.ext
    · exact congrFun hab 0
    · exact congrFun hab 1
    · exact congrFun hab 2
    · exact congrFun hab 3
  have hfd : Module.Finite (ZMod 7) (Stage2.QfAffRing (ZMod 7) ⧸ L1_spec.asIdeal) :=
    Stage2.qfAffRing_quot_finite L1_spec.asIdeal
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Stage2.placeDeg] using hle

theorem toAInfF7_evalV_Ser5Z7_s0_eq (d : ℕ) (g : Stage2.V d ℤ_[7]) :
    toAInfF7 (evalV_Ser5Z7 d g).s0 =
      (⟨6, 6, 0, 0⟩ : AInfF7) ^ d * evalL1Mod7 (Stage2.toAffFunc d (Stage2.mapV d PadicInt.toZMod g)) := by
  have hz0_c : PadicInt.toZMod (ratToZ7 0 (by norm_num)) = 0 := by
    have : ratToZ7 0 (by norm_num) = 0 := PadicInt.coe_inj.mp (by simp [ratToZ7])
    rw [this, map_zero]
  have hz1_c : PadicInt.toZMod (ratToZ7 1 (by norm_num)) = 1 := by
    have : ratToZ7 1 (by norm_num) = 1 := PadicInt.coe_inj.mp (by simp [ratToZ7])
    rw [this, map_one]
  have hzm1_c : PadicInt.toZMod (ratToZ7 (-1) (by norm_num)) = 6 := by
    have : ratToZ7 (-1) (by norm_num) = -1 := PadicInt.coe_inj.mp (by simp [ratToZ7])
    rw [this, map_neg, map_one]; decide
  have hx0 : toAInfF7 xSerZ7.s0 = ⟨0, 1, 0, 0⟩ := by
    apply AInfF7.ext <;> simp [xSerZ7, ofSer5Z7, xSer, uSer, ofAInfZ7, toAInfF7, hz0_c, hz1_c]
  have hy0 : toAInfF7 ySerZ7.s0 = ⟨1, 0, 0, 0⟩ := by
    apply AInfF7.ext <;> simp [ySerZ7, ofSer5Z7, ySer, ofAInfZ7, toAInfF7, hz0_c, hz1_c]
  have hz0 : toAInfF7 zSerZ7.s0 = ⟨6, 6, 0, 0⟩ := by
    apply AInfF7.ext <;>
      simp [zSerZ7, ofSer5Z7, zSer, uSer, ofAInfZ7, toAInfF7, Ser5.varS, hz0_c, hzm1_c]
  let s0Hom : Ser5Z7 →+* AInfF7 :=
    { toFun := fun f => toAInfF7 f.s0
      map_one' := toAInfF7Hom.map_one
      map_mul' := fun a b => toAInfF7_mul a.s0 b.s0
      map_zero' := toAInfF7Hom.map_zero
      map_add' := fun a b => toAInfF7Hom.map_add a.s0 b.s0 }
  change s0Hom (evalV_Ser5Z7 d g) = _
  rw [evalV_Ser5Z7, Stage2.mapV_evalV]
  have hsx : s0Hom xSerZ7 = ⟨0, 1, 0, 0⟩ := hx0
  have hsy : s0Hom ySerZ7 = ⟨1, 0, 0, 0⟩ := hy0
  have hsz : s0Hom zSerZ7 = ⟨6, 6, 0, 0⟩ := hz0
  rw [hsx, hsy, hsz, Stage2.toAffFunc_apply, map_sum, Stage2.evalV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hdeg := t.2.1
  have hcoeff : s0Hom (Ser5Z7.ofZ7Hom (g t)) = zmod7ToAInfF7 (PadicInt.toZMod (g t)) := by
    change toAInfF7 (Ser5Z7.ofZ7 (g t)).s0 = ofZMod7AInfF7 (PadicInt.toZMod (g t))
    apply AInfF7.ext <;> simp [Ser5Z7.ofZ7, Ser5Z7.ofAInf, AInfZ7.ofZ7, toAInfF7, ofZMod7AInfF7]
  have haffX : evalL1Mod7 (Stage2.affX (ZMod 7)) = (⟨0, 1, 0, 0⟩ : AInfF7) * invZ0AInfF7 := by
    unfold evalL1Mod7; dsimp only; exact AdjoinRoot.lift_root _
  have haffY : evalL1Mod7 (Stage2.affY (ZMod 7)) = (⟨1, 0, 0, 0⟩ : AInfF7) * invZ0AInfF7 := by
    change evalL1Mod7 (AdjoinRoot.of (Stage2.qfPolyY (ZMod 7)) Polynomial.X) = _
    unfold evalL1Mod7; dsimp only; rw [AdjoinRoot.lift_of]; exact Polynomial.eval₂_X _ _
  have hsc : evalL1Mod7 (algebraMap (ZMod 7) (Stage2.QfAffRing (ZMod 7)) (PadicInt.toZMod (g t))) =
      zmod7ToAInfF7 (PadicInt.toZMod (g t)) := by
    change evalL1Mod7 (AdjoinRoot.of (Stage2.qfPolyY (ZMod 7)) (Polynomial.C _)) = _
    unfold evalL1Mod7; dsimp only; rw [AdjoinRoot.lift_of]; exact Polynomial.eval₂_C _ _
  simp only [Stage2.mapV, Algebra.smul_def, map_mul, map_pow, hcoeff, haffX, haffY, hsc]
  have hzpow : (⟨6, 6, 0, 0⟩ : AInfF7) ^ d =
      (⟨6, 6, 0, 0⟩ : AInfF7) ^ t.1.1 * (⟨6, 6, 0, 0⟩ : AInfF7) ^ t.1.2.1 * (⟨6, 6, 0, 0⟩ : AInfF7) ^ t.1.2.2 := by
    rw [← pow_add, ← pow_add, hdeg]
  rw [hzpow, mul_pow, mul_pow]
  have hcancel1 : (⟨6, 6, 0, 0⟩ : AInfF7) ^ t.1.1 * invZ0AInfF7 ^ t.1.1 = 1 := by
    rw [← mul_pow, z0_mul_invZ0AInfF7, one_pow]
  have hcancel2 : (⟨6, 6, 0, 0⟩ : AInfF7) ^ t.1.2.1 * invZ0AInfF7 ^ t.1.2.1 = 1 := by
    rw [← mul_pow, z0_mul_invZ0AInfF7, one_pow]
  calc zmod7ToAInfF7 (PadicInt.toZMod (g t)) * (⟨0, 1, 0, 0⟩ : AInfF7) ^ t.1.1 *
        (⟨1, 0, 0, 0⟩ : AInfF7) ^ t.1.2.1 * (⟨6, 6, 0, 0⟩ : AInfF7) ^ t.1.2.2
      = ((⟨6, 6, 0, 0⟩ : AInfF7) ^ t.1.1 * invZ0AInfF7 ^ t.1.1) *
        ((⟨6, 6, 0, 0⟩ : AInfF7) ^ t.1.2.1 * invZ0AInfF7 ^ t.1.2.1) *
        (zmod7ToAInfF7 (PadicInt.toZMod (g t)) * (⟨0, 1, 0, 0⟩ : AInfF7) ^ t.1.1 *
        (⟨1, 0, 0, 0⟩ : AInfF7) ^ t.1.2.1 * (⟨6, 6, 0, 0⟩ : AInfF7) ^ t.1.2.2) := by
          rw [hcancel1, hcancel2, one_mul, one_mul]
    _ = _ := by ring

theorem toAInfF7_evalV_Ser5Z7_s0_ne_zero_of_divHom_zero (d : ℕ) (g : Stage2.V d ℤ_[7])
    (hgbar_ne : Stage2.mapV d PadicInt.toZMod g ≠ 0)
    (hord0 : Stage2.divHom d (Stage2.mapV d PadicInt.toZMod g) hgbar_ne (Stage2.Place.fin L1_spec) = 0) :
    toAInfF7 (evalV_Ser5Z7 d g).s0 ≠ ⟨0, 0, 0, 0⟩ := by
  rw [toAInfF7_evalV_Ser5Z7_s0_eq]
  change (⟨6, 6, 0, 0⟩ : AInfF7) ^ d * evalL1Mod7 (Stage2.toAffFunc d (Stage2.mapV d PadicInt.toZMod g)) ≠ 0
  refine mul_ne_zero (pow_ne_zero d (by decide)) ?_
  intro hker
  have hmem : Stage2.toAffFunc d (Stage2.mapV d PadicInt.toZMod g) ∈ L1_spec.asIdeal := hker
  have hpos : 1 ≤ Stage2.divHom d (Stage2.mapV d PadicInt.toZMod g) hgbar_ne (Stage2.Place.fin L1_spec) := by
    have haff_ne : Stage2.toAffFunc d (Stage2.mapV d PadicInt.toZMod g) ≠ 0 := fun h0 =>
      hgbar_ne (Stage2.toAffFunc_injective d (h0.trans (map_zero _).symm))
    have hfin := Stage2.ordAt_fin_algebraMap L1_spec haff_ne
    have hdiv_eq : Stage2.divHom d (Stage2.mapV d PadicInt.toZMod g) hgbar_ne (Stage2.Place.fin L1_spec) =
        (multiplicity L1_spec.asIdeal (Ideal.span ({Stage2.toAffFunc d (Stage2.mapV d PadicInt.toZMod g)} :
          Set (Stage2.QfAffRing (ZMod 7)))) : ℤ) := by
      have hH0 : Stage2.H_Z (ZMod 7) (Stage2.Place.fin L1_spec) = 0 := by
        simp [Stage2.H_Z, Stage2.Place.fin, Stage2.Place.inf]
      simp only [Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply, Finsupp.smul_apply,
        hH0, smul_zero, add_zero]
      exact hfin
    rw [hdiv_eq]
    have hd : L1_spec.asIdeal ^ 1 ∣ Ideal.span ({Stage2.toAffFunc d (Stage2.mapV d PadicInt.toZMod g)} :
        Set (Stage2.QfAffRing (ZMod 7))) := by
      rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hmem
    have hfm := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime L1_spec.ne_bot L1_spec.isPrime)
      (by rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp haff_ne)
    have h1 := (hfm.pow_dvd_iff_le_multiplicity).mp hd
    omega
  omega

/-! ## Section 4: Main Tiny-Divisor Function Decomposition Theorem `exists_tiny_func_decomp` -/

/-- **Main Tiny-Divisor Rational Function Decomposition**:
For ANY finite family `(Q_d k, m₁ k, m₀ k)_{k ∈ I}` and ANY `f ∈ (QfFuncField ℚ_[7])ˣ` with
`divFuncRaw f = ∑ k ∈ I, (ptPlace (diskParamPt (Q_d k) (m₁ k)) - ptPlace (diskParamPt (Q_d k) (m₀ k)))`,
there exist:
- degree `d ≥ 1` and primitive homogeneous polynomials `A, B ∈ V d ℤ_[7]` with `A ≡ B (mod 7)`
  and a scalar `c ∈ ℚ_[7]ˣ` such that `c • f = toFuncField d A / toFuncField d B`,
- `B` nonvanishing at `L1_spec` mod 7 (so `fInf := evalV_Ser5Z7 d A * (evalV_Ser5Z7 d B)⁻¹`
  satisfies `fInf = 1 + 7 * U_inf` in `Ser5Z7`),
- for EVERY `Q : Disk11`, unit power series `uA Q, uB Q ∈ PowerSeries ℤ_[7]` (`uA Q ≡ uB Q mod 7`,
  constant coefficients nonzero mod 7) such that
  `evalV_PS d A Q = (∏ k ∈ I.filter (Q_d · = Q), (X - C (7 * m₁ k))) * uA Q`,
  `evalV_PS d B Q = (∏ k ∈ I.filter (Q_d · = Q), (X - C (7 * m₀ k))) * uB Q`. -/
theorem exists_tiny_func_decomp {ι : Type*} (I : Finset ι)
    (Q_d : ι → Disk11) (m₁ m₀ : ι → ℤ_[7]) (f : (Stage2.QfFuncField ℚ_[7])ˣ)
    (hf_div : Stage2.divFuncRaw f = ∑ k ∈ I,
      (Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) 1 -
       Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) 1)) :
    ∃ (d : ℕ) (A B : Stage2.V d ℤ_[7])
      (_hA_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A ≠ 0)
      (_hB_ne : Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B ≠ 0)
      (hB_inf : toAInfF7 (evalV_Ser5Z7 d B).s0 ≠ ⟨0, 0, 0, 0⟩)
      (c : ℚ_[7]) (_hc : c ≠ 0) (U_inf : Ser5Z7)
      (uA uB : Disk11 → PowerSeries ℤ_[7]),
      Stage2.mapV d PadicInt.toZMod A = Stage2.mapV d PadicInt.toZMod B ∧
      algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) c * f.val =
        Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) /
        Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B) ∧
      evalV_Ser5Z7 d A * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf = 1 + Ser5Z7.ofZ7 7 * U_inf ∧
      (∀ Q : Disk11,
        PadicInt.toZMod (PowerSeries.constantCoeff (uA Q)) ≠ 0 ∧
        PadicInt.toZMod (PowerSeries.constantCoeff (uB Q)) ≠ 0 ∧
        PowerSeries.map PadicInt.toZMod (uA Q) = PowerSeries.map PadicInt.toZMod (uB Q) ∧
        evalV_PS d A Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * uA Q ∧
        evalV_PS d B Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₀ k))) * uB Q) := by
  let Dp : Stage2.Div ℚ_[7] := ∑ k ∈ I, Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) 1
  let Dm : Stage2.Div ℚ_[7] := ∑ k ∈ I, Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) 1
  have hDp_nn : 0 ≤ Dp := Finset.sum_nonneg fun k _ => Finsupp.single_nonneg.mpr (by norm_num)
  have hDm_nn : 0 ≤ Dm := Finset.sum_nonneg fun k _ => Finsupp.single_nonneg.mpr (by norm_num)
  have hf_sub : Stage2.divFuncRaw f = Dp - Dm := by rw [hf_div, Finset.sum_sub_distrib]
  let D0 : Stage2.Div (ZMod 7) := ∑ k ∈ I, Finsupp.single (Stage2.ptPlace (diskPt7 (Q_d k))) 1
  have hD0_nn : 0 ≤ D0 := Finset.sum_nonneg fun k _ => Finsupp.single_nonneg.mpr (by norm_num)
  have hred_Dp : redDiv7 Dp = D0 := by
    simp [Dp, D0, map_sum, redDiv7_ptPlace, redPt7_diskParamPt]
  have hred_Dm : redDiv7 Dm = D0 := by
    simp [Dm, D0, map_sum, redDiv7_ptPlace, redPt7_diskParamPt]
  have hD0_deg : Stage2.degDiv D0 = I.card := by
    simp [D0, map_sum, Stage2.degDiv_single, Stage2.placeDeg_ptPlace]
  have hDm_deg : Stage2.degDiv Dm = I.card := by
    rw [← degDiv_redDiv7 Dm, hred_Dm, hD0_deg]
  -- Avoid all 11 disks + `L1_spec` (total degree `≤ 11 + 4 = 15`)!
  let allD11 : Finset Disk11 := {.P0, .P1, .P2, .P3, .P4, .P5, .P6, .V0, .V1, .V2, .V3}
  have hallD11 : ∀ Q : Disk11, Q ∈ allD11 := fun Q => by cases Q <;> decide
  let S11 : Finset (Stage2.Place (ZMod 7)) := allD11.image (fun Q : Disk11 => Stage2.ptPlace (diskPt7 Q))
  let S12 : Finset (Stage2.Place (ZMod 7)) := insert (Stage2.Place.fin L1_spec) S11
  have hS12_deg : ∑ v ∈ S12, Stage2.placeDeg v ≤ 15 := by
    have h11 : ∑ v ∈ S11, Stage2.placeDeg v = 11 := by
      rw [Finset.sum_image (fun _ _ _ _ h => diskPt7_injective (Stage2.ptPlace_injective (ZMod 7) h))]
      simp only [Stage2.placeDeg_ptPlace, Finset.sum_const, smul_eq_mul, mul_one]
      decide
    have h4 := placeDeg_L1_spec_le_four
    by_cases hmem : Stage2.Place.fin L1_spec ∈ S11
    · dsimp only [S12]; rw [Finset.insert_eq_of_mem hmem]; omega
    · dsimp only [S12]; rw [Finset.sum_insert hmem]; omega
  let d : ℕ := I.card + 8
  obtain ⟨gbar, hgbar_ne, hgbar_mem, hgbar_ord⟩ :=
    exists_avoiding_hom_mod7 D0 hD0_nn S12 d (by rw [hD0_deg]; omega)
  -- Lift `gbar ∈ homSpace d D0 = specSubspace ℤ_[7] toZMod d (homSpace d Dm)` to `B ∈ satLattice`!
  have hsp_eq : Stage2.specSubspace ℤ_[7] PadicInt.toZMod d (Stage2.homSpace d Dm) = Stage2.homSpace d D0 := by
    have h1 := Stage2.specSubspace_homSpace_eq (R := ℤ_[7]) (d := d) PadicInt.toZMod hDm_nn (by rw [hDm_deg]; omega)
    rwa [← Stage2.specDiv_of_nonneg (R := ℤ_[7]) PadicInt.toZMod hDm_nn, ← redDiv7, hred_Dm] at h1
  have hlift : ∃ B : Stage2.V d ℤ_[7],
      B ∈ Stage2.satLattice ℤ_[7] d (Stage2.homSpace d Dm) ∧ Stage2.mapV d PadicInt.toZMod B = gbar := by
    refine Submodule.span_induction (p := fun w _ =>
      ∃ B : Stage2.V d ℤ_[7], B ∈ Stage2.satLattice ℤ_[7] d (Stage2.homSpace d Dm) ∧
        Stage2.mapV d PadicInt.toZMod B = w) ?_ ?_ ?_ ?_ (hsp_eq.symm ▸ hgbar_mem)
    · rintro _ ⟨B, hB, rfl⟩; exact ⟨B, hB, rfl⟩
    · exact ⟨0, Submodule.zero_mem _, Stage2.mapV_zero d _⟩
    · rintro _ _ _ _ ⟨B1, hB1, rfl⟩ ⟨B2, hB2, rfl⟩
      exact ⟨B1 + B2, Submodule.add_mem _ hB1 hB2, Stage2.mapV_add d _ B1 B2⟩
    · rintro c _ _ ⟨B, hB, rfl⟩
      refine ⟨(c.val : ℤ_[7]) • B, Submodule.smul_mem _ _ hB, ?_⟩
      rw [Stage2.mapV_smul, map_natCast, ZMod.natCast_zmod_val]
  rcases hlift with ⟨B, hB_lat, hB_red⟩
  set BQ7 := Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B
  have hB_ne : BQ7 ≠ 0 := by
    intro h0; apply hgbar_ne; rw [← hB_red]; ext t
    simp [Stage2.mapV, PadicInt.coe_eq_zero.mp (congrFun h0 t)]
  -- Construct `A0 ∈ V d ℚ_[7]` with `toFuncField d A0 = f * toFuncField d BQ7`!
  have hfB_mem : f.val * Stage2.toFuncField d BQ7 ∈ Stage2.rrSpace (d • Stage2.H_Z ℚ_[7]) := by
    intro h0 p
    have hu : Units.mk0 (f.val * Stage2.toFuncField d BQ7) h0 = f * Stage2.toFuncFieldUnit d BQ7 hB_ne := by
      ext; rfl
    rw [hu, Stage2.ordAt_mul]
    have h1 : Dm p ≤ Stage2.divHom d BQ7 hB_ne p := hB_lat hB_ne p
    have h2 := congrFun (congrArg DFunLike.coe hf_sub) p
    have h3 : 0 ≤ Dp p := hDp_nn p
    simp only [Stage2.divHom, Finsupp.add_apply, Finsupp.sub_apply, Stage2.divFuncRaw_apply,
      Finsupp.smul_apply, nsmul_eq_mul] at h1 h2 ⊢
    omega
  obtain ⟨A0, hA0_eq⟩ := Stage2.toFuncField_surj_rrSpace d hfB_mem
  have hA0_ne : A0 ≠ 0 := fun h0 => mul_ne_zero f.ne_zero (Stage2.toFuncFieldUnit d BQ7 hB_ne).ne_zero
    (by change f.val * Stage2.toFuncField d BQ7 = 0; rw [← hA0_eq, h0, map_zero])
  -- Scale `A0` to primitive `A1 ∈ V d ℤ_[7]` (`c1 • A0 = A1`)!
  obtain ⟨c1, A1, hc1_ne, hA1_eq, hA1_red_ne⟩ :=
    Stage2.exists_primitive_rep_V (R := ℤ_[7]) d PadicInt.toZMod hA0_ne
  set A1Q7 := Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A1
  have hA1_ne : A1Q7 ≠ 0 := by rw [← hA1_eq]; exact smul_ne_zero hc1_ne hA0_ne
  -- Show `divHom d (mapV toZMod A1) = divHom d gbar` (both equal `redDiv7 (divHom d A0)`!)
  have hdiv_A1_eq : Stage2.divHom d (Stage2.mapV d PadicInt.toZMod A1) hA1_red_ne =
      Stage2.divHom d gbar hgbar_ne := by
    have hrA : redDiv7 (Stage2.divHom d A1Q7 hA1_ne) =
        Stage2.divHom d (Stage2.mapV d PadicInt.toZMod A1) hA1_red_ne :=
      Stage2.specDiv_divHom_primitive (R := ℤ_[7]) (K := ℚ_[7]) PadicInt.toZMod A1 hA1_red_ne
    have hrB : redDiv7 (Stage2.divHom d BQ7 hB_ne) = Stage2.divHom d gbar hgbar_ne := by
      have h1 : redDiv7 (Stage2.divHom d BQ7 hB_ne) =
          Stage2.divHom d (Stage2.mapV d PadicInt.toZMod B) (by rwa [hB_red]) :=
        Stage2.specDiv_divHom_primitive (R := ℤ_[7]) (K := ℚ_[7]) PadicInt.toZMod B (by rwa [hB_red])
      exact h1.trans (by subst hB_red; rfl)
    have hdiv_A1_A0 : Stage2.divHom d A1Q7 hA1_ne = Stage2.divHom d A0 hA0_ne := by
      have hsc : A1Q7 = c1 • A0 := hA1_eq.symm
      ext p; simp only [Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply]
      have hu : Stage2.toFuncFieldUnit d A1Q7 hA1_ne =
          Units.mk0 (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) c1)
            (fun h0 => hc1_ne ((algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7])).injective (h0.trans (map_zero _).symm))) *
          Stage2.toFuncFieldUnit d A0 hA0_ne := by
        ext; change Stage2.toFuncField d A1Q7 = _; rw [hsc, map_smul, Algebra.smul_def]; rfl
      rw [hu, Stage2.ordAt_mul, Stage2.ordAt_const p hc1_ne, zero_add]
    have hdiv_A0_B : Stage2.divHom d A0 hA0_ne = Stage2.divFuncRaw f + Stage2.divHom d BQ7 hB_ne := by
      ext p; simp only [Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply]
      have hu : Stage2.toFuncFieldUnit d A0 hA0_ne = f * Stage2.toFuncFieldUnit d BQ7 hB_ne := by
        ext; exact hA0_eq
      rw [hu, Stage2.ordAt_mul]; ring
    have hred_f : redDiv7 (Stage2.divFuncRaw f) = 0 := by
      rw [hf_sub, map_sub, hred_Dp, hred_Dm, sub_self]
    rw [← hrA, hdiv_A1_A0, hdiv_A0_B, map_add, hred_f, zero_add, hrB]
  -- Hence `mapV toZMod A1 = lam • gbar` for a nonzero `lam : ZMod 7`!
  have hlam : ∃ lam : ZMod 7, lam ≠ 0 ∧ Stage2.mapV d PadicInt.toZMod A1 = lam • gbar := by
    let u7 : (Stage2.QfFuncField (ZMod 7))ˣ :=
      Stage2.toFuncFieldUnit d (Stage2.mapV d PadicInt.toZMod A1) hA1_red_ne /
      Stage2.toFuncFieldUnit d gbar hgbar_ne
    have hu7_mem : u7.val ∈ Stage2.rrSpace (0 : Stage2.Div (ZMod 7)) := by
      intro h0 p
      have h1 := congrFun (congrArg DFunLike.coe hdiv_A1_eq) p
      have hu_eq : Units.mk0 u7.val h0 = u7 := by ext; rfl
      rw [hu_eq]
      simp only [u7, Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply, Stage2.ordAt_div,
        Finsupp.zero_apply] at h1 ⊢
      omega
    obtain ⟨lam, hlam_eq⟩ := (Stage2.mem_rrSpace_zero_iff u7.val).mp hu7_mem
    have hlam_ne : lam ≠ 0 := fun h0 => u7.ne_zero (by rw [← hlam_eq, h0, map_zero])
    refine ⟨lam, hlam_ne, Stage2.toFuncField_injective d ?_⟩
    rw [map_smul, Algebra.smul_def, hlam_eq]
    have hu_val : u7.val = Stage2.toFuncField d (Stage2.mapV d PadicInt.toZMod A1) /
        Stage2.toFuncField d gbar := by simp [u7, Stage2.toFuncFieldUnit]
    have hg_ff : Stage2.toFuncField d gbar ≠ 0 := (Stage2.toFuncFieldUnit d gbar hgbar_ne).ne_zero
    rw [hu_val, div_mul_cancel₀ _ hg_ff]
  rcases hlam with ⟨lam, hlam_ne, hlam_eq⟩
  let lamInvZ : ℤ_[7] := ((lam⁻¹).val : ℤ_[7])
  have hlamInv_red : PadicInt.toZMod lamInvZ = lam⁻¹ := by
    simp [lamInvZ]
  have hlamInv_ne : (lamInvZ : ℚ_[7]) ≠ 0 := fun h0 => by
    have h1 := congrArg PadicInt.toZMod (PadicInt.coe_eq_zero.mp h0)
    rw [hlamInv_red, map_zero] at h1; exact inv_ne_zero hlam_ne h1
  let A : Stage2.V d ℤ_[7] := lamInvZ • A1
  have hA_red : Stage2.mapV d PadicInt.toZMod A = gbar := by
    rw [Stage2.mapV_smul, hlamInv_red, hlam_eq, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
  have hAB_red : Stage2.mapV d PadicInt.toZMod A = Stage2.mapV d PadicInt.toZMod B := by
    rw [hA_red, hB_red]
  set AQ7 := Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A
  have hA_ne : AQ7 ≠ 0 := by
    intro h0; apply hgbar_ne; rw [← hA_red]; funext t
    have ht : ((A t : ℤ_[7]) : ℚ_[7]) = 0 := congrFun h0 t
    simp [Stage2.mapV, PadicInt.coe_eq_zero.mp ht]
  let c : ℚ_[7] := (lamInvZ : ℚ_[7]) * c1
  have hc : c ≠ 0 := mul_ne_zero hlamInv_ne hc1_ne
  have hcf_eq : algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) c * f.val =
      Stage2.toFuncField d AQ7 / Stage2.toFuncField d BQ7 := by
    have hAQ7 : AQ7 = c • A0 := by
      have hmap : AQ7 = (lamInvZ : ℚ_[7]) • A1Q7 := Stage2.mapV_smul d (algebraMap ℤ_[7] ℚ_[7]) lamInvZ A1
      rw [hmap, ← hA1_eq, mul_smul]
    have hB_ff_ne : Stage2.toFuncField d BQ7 ≠ 0 := (Stage2.toFuncFieldUnit d BQ7 hB_ne).ne_zero
    rw [hAQ7, map_smul, Algebra.smul_def, hA0_eq, mul_div_assoc, mul_div_cancel_right₀ _ hB_ff_ne]
  -- Check `B` nonvanishing at `L1_spec`!
  have hB_L1_ord0 : Stage2.divHom d (Stage2.mapV d PadicInt.toZMod B) (by rwa [hB_red])
      (Stage2.Place.fin L1_spec) = 0 := by
    have hD0_L1 : D0 (Stage2.Place.fin L1_spec) = 0 := by
      have hsum_app : ∀ (s : Finset ι) (f : ι → Stage2.Div (ZMod 7)) (u : Stage2.Place (ZMod 7)),
          (∑ x ∈ s, f x) u = ∑ x ∈ s, f x u := fun s f u => by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons x s hx ihs => simp
      change (∑ k ∈ I, Finsupp.single (Stage2.ptPlace (diskPt7 (Q_d k))) (1 : ℤ))
        (Stage2.Place.fin L1_spec) = 0
      rw [hsum_app]
      refine Finset.sum_eq_zero fun k _ => Finsupp.single_eq_of_ne ?_
      intro heq
      have hL1_ne : (diskF7Pt (Q_d k)).1 + (diskF7Pt (Q_d k)).2.1 + (diskF7Pt (Q_d k)).2.2 ≠ 0 := by
        cases Q_d k <;> decide
      let L1v : Stage2.V 1 (ZMod 7) := fun _ => 1
      have hL1v_ne : L1v ≠ 0 := fun h0 => by
        have h1 := congrFun h0 ⟨(1, 0, 0), by decide, by decide⟩
        exact one_ne_zero h1
      have hL1v_aff : Stage2.toAffFunc 1 L1v = Stage2.affX (ZMod 7) + Stage2.affY (ZMod 7) + 1 := by
        let mx : Stage2.ReducedMon 1 := ⟨(1, 0, 0), by decide, by decide⟩
        let my : Stage2.ReducedMon 1 := ⟨(0, 1, 0), by decide, by decide⟩
        let mz : Stage2.ReducedMon 1 := ⟨(0, 0, 1), by decide, by decide⟩
        have hfin : (Finset.univ : Finset (Stage2.ReducedMon 1)) = {mx, my, mz} := by
          ext ⟨⟨a, b, c⟩, hd, _⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          dsimp only at hd
          have hcases : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by omega
          rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rw [Stage2.toAffFunc_apply, hfin,
          Finset.sum_insert (by simp [show mx ≠ my by decide, show mx ≠ mz by decide]),
          Finset.sum_insert (by simp [show my ≠ mz by decide]), Finset.sum_singleton]
        simp [L1v, mx, my, mz, add_assoc]
      have hmem_L1 : Stage2.toAffFunc 1 L1v ∈ L1_spec.asIdeal := by
        rw [hL1v_aff]; change evalL1Mod7 (Stage2.affX (ZMod 7) + Stage2.affY (ZMod 7) + 1) = 0
        rw [map_add, map_add, map_one]
        have hx : evalL1Mod7 (Stage2.affX (ZMod 7)) = (⟨0, 1, 0, 0⟩ : AInfF7) * invZ0AInfF7 := by
          unfold evalL1Mod7; dsimp only; exact AdjoinRoot.lift_root _
        have hy : evalL1Mod7 (Stage2.affY (ZMod 7)) = (⟨1, 0, 0, 0⟩ : AInfF7) * invZ0AInfF7 := by
          change evalL1Mod7 (AdjoinRoot.of (Stage2.qfPolyY (ZMod 7)) Polynomial.X) = _
          unfold evalL1Mod7; dsimp only; rw [AdjoinRoot.lift_of]; exact Polynomial.eval₂_X _ _
        rw [hx, hy]; decide
      have haff_ne : Stage2.toAffFunc 1 L1v ≠ 0 := fun h0 =>
        hL1v_ne (Stage2.toAffFunc_injective 1 (h0.trans (map_zero _).symm))
      have hH0 : Stage2.H_Z (ZMod 7) (Stage2.Place.fin L1_spec) = 0 := by
        simp [Stage2.H_Z, Stage2.Place.fin, Stage2.Place.inf]
      have hL1_div : 1 ≤ Stage2.divHom 1 L1v hL1v_ne (Stage2.Place.fin L1_spec) := by
        have hdiv_eq : Stage2.divHom 1 L1v hL1v_ne (Stage2.Place.fin L1_spec) =
            (multiplicity L1_spec.asIdeal (Ideal.span ({Stage2.toAffFunc 1 L1v} : Set (Stage2.QfAffRing (ZMod 7)))) : ℤ) := by
          simp only [Stage2.divHom, Finsupp.add_apply, Stage2.divFuncRaw_apply, Finsupp.smul_apply, hH0, smul_zero, add_zero]
          exact Stage2.ordAt_fin_algebraMap L1_spec haff_ne
        rw [hdiv_eq]
        have hd : L1_spec.asIdeal ^ 1 ∣ Ideal.span ({Stage2.toAffFunc 1 L1v} : Set (Stage2.QfAffRing (ZMod 7))) := by
          rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hmem_L1
        have hfm := FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime L1_spec.ne_bot L1_spec.isPrime)
          (by rw [Ideal.zero_eq_bot]; exact mt Ideal.span_singleton_eq_bot.mp haff_ne)
        have h1 := (hfm.pow_dvd_iff_le_multiplicity).mp hd
        omega
      rw [heq] at hL1_div
      unfold diskPt7 at hL1_div
      have hvan := (Stage2.divHom_ptPlace_pos_iff 1 L1v hL1v_ne _ _ _
        (diskF7Pt_ne (Q_d k)) (diskF7Pt_qfPoly (Q_d k))).mp (by omega)
      have hev_L1v : Stage2.evalV 1 L1v (diskF7Pt (Q_d k)).1 (diskF7Pt (Q_d k)).2.1 (diskF7Pt (Q_d k)).2.2 =
          (diskF7Pt (Q_d k)).1 + (diskF7Pt (Q_d k)).2.1 + (diskF7Pt (Q_d k)).2.2 := by
        let mx : Stage2.ReducedMon 1 := ⟨(1, 0, 0), by decide, by decide⟩
        let my : Stage2.ReducedMon 1 := ⟨(0, 1, 0), by decide, by decide⟩
        let mz : Stage2.ReducedMon 1 := ⟨(0, 0, 1), by decide, by decide⟩
        have hfin : (Finset.univ : Finset (Stage2.ReducedMon 1)) = {mx, my, mz} := by
          ext ⟨⟨a, b, c⟩, hd, _⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          dsimp only at hd
          have hcases : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by omega
          rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rw [Stage2.evalV, hfin,
          Finset.sum_insert (by simp [show mx ≠ my by decide, show mx ≠ mz by decide]),
          Finset.sum_insert (by simp [show my ≠ mz by decide]), Finset.sum_singleton]
        simp [L1v, mx, my, mz, add_assoc]
      rw [hev_L1v] at hvan
      exact hL1_ne hvan
    have hord := hgbar_ord (Stage2.Place.fin L1_spec) (Finset.mem_insert_self _ _)
    have hB_eq : Stage2.divHom d (Stage2.mapV d PadicInt.toZMod B) (by rwa [hB_red]) =
        Stage2.divHom d gbar hgbar_ne := by subst hB_red; rfl
    rw [hB_eq, hord, hD0_L1]
  have hB_inf : toAInfF7 (evalV_Ser5Z7 d B).s0 ≠ ⟨0, 0, 0, 0⟩ :=
    toAInfF7_evalV_Ser5Z7_s0_ne_zero_of_divHom_zero d B (by rwa [hB_red]) hB_L1_ord0
  -- Show `evalV_Ser5Z7 d A * (evalV_Ser5Z7 d B)⁻¹ = 1 + 7 * U_inf` (since `A ≡ B mod 7` → `A - B = 7 * Δ`)!
  have hex_Uinf : ∃ U_inf : Ser5Z7,
      evalV_Ser5Z7 d A * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf = 1 + Ser5Z7.ofZ7 7 * U_inf := by
    let Δ : Stage2.V d ℤ_[7] := fun t => divSeven ((toZMod_eq_zero_iff_dvd_seven (A t - B t)).mp
      (by rw [map_sub, sub_eq_zero]; exact congrFun hAB_red t))
    have hAB_diff : A - B = (7 : ℤ_[7]) • Δ := by
      funext t; change A t - B t = 7 * Δ t; exact (seven_mul_divSeven _).symm
    have hser_diff : evalV_Ser5Z7 d A - evalV_Ser5Z7 d B = Ser5Z7.ofZ7 7 * evalV_Ser5Z7 d Δ := by
      have hA_eq : A = B + (7 : ℤ_[7]) • Δ := by rw [← hAB_diff]; abel
      rw [hA_eq, evalV_Ser5Z7, Stage2.mapV_add, Stage2.mapV_smul, Stage2.evalV_add, Stage2.evalV_smul]
      change (evalV_Ser5Z7 d B + Ser5Z7.ofZ7 7 * evalV_Ser5Z7 d Δ) - evalV_Ser5Z7 d B = _
      ring
    refine ⟨evalV_Ser5Z7 d Δ * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf, ?_⟩
    calc evalV_Ser5Z7 d A * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf
        = (evalV_Ser5Z7 d B + (evalV_Ser5Z7 d A - evalV_Ser5Z7 d B)) * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf := by ring
      _ = evalV_Ser5Z7 d B * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf +
          (Ser5Z7.ofZ7 7 * evalV_Ser5Z7 d Δ) * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf := by rw [hser_diff, add_mul]
      _ = 1 + Ser5Z7.ofZ7 7 * (evalV_Ser5Z7 d Δ * Ser5Z7.inv (evalV_Ser5Z7 d B) hB_inf) := by
          rw [Ser5Z7.mul_inv, mul_assoc]
  rcases hex_Uinf with ⟨U_inf, hU_inf⟩
  -- For EVERY `Q : Disk11`, factor `evalV_PS d A Q` and `evalV_PS d B Q`!
  have hA_ge_Dp : Dp ≤ Stage2.divHom d AQ7 hA_ne := by
    have hdiv_A : Stage2.divHom d AQ7 hA_ne = Dp - Dm + Stage2.divHom d BQ7 hB_ne := by
      ext p
      have hu : Stage2.toFuncFieldUnit d AQ7 hA_ne =
          Units.mk0 (algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7]) c)
            (fun h0 => hc ((algebraMap ℚ_[7] (Stage2.QfFuncField ℚ_[7])).injective (h0.trans (map_zero _).symm))) *
          f * Stage2.toFuncFieldUnit d BQ7 hB_ne := by
        ext; change Stage2.toFuncField d AQ7 = _
        have hB_ff_ne : Stage2.toFuncField d BQ7 ≠ 0 := (Stage2.toFuncFieldUnit d BQ7 hB_ne).ne_zero
        have h1 := congrArg (· * Stage2.toFuncField d BQ7) hcf_eq
        rw [div_mul_cancel₀ _ hB_ff_ne] at h1
        exact h1.symm
      have h2 := congrFun (congrArg DFunLike.coe hf_sub) p
      simp only [Stage2.divHom, Finsupp.add_apply, Finsupp.sub_apply, Stage2.divFuncRaw_apply] at h2 ⊢
      rw [hu, Stage2.ordAt_mul, Stage2.ordAt_mul, Stage2.ordAt_const p hc, zero_add]; omega
    rw [hdiv_A]
    intro p; have h1 : Dm p ≤ Stage2.divHom d BQ7 hB_ne p := hB_lat hB_ne p
    simp only [Finsupp.add_apply, Finsupp.sub_apply]; omega
  have hex_u : ∀ Q : Disk11, ∃ uAq uBq : PowerSeries ℤ_[7],
      PadicInt.toZMod (PowerSeries.constantCoeff uAq) ≠ 0 ∧
      PadicInt.toZMod (PowerSeries.constantCoeff uBq) ≠ 0 ∧
      PowerSeries.map PadicInt.toZMod uAq = PowerSeries.map PadicInt.toZMod uBq ∧
      evalV_PS d A Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * uAq ∧
      evalV_PS d B Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₀ k))) * uBq := by
    intro Q
    let IQ := I.filter (fun k => Q_d k = Q)
    have hle_A : ∑ k ∈ IQ, Finsupp.single (Stage2.ptPlace (diskParamPt Q (m₁ k))) (1 : ℤ) ≤
        Stage2.divHom d AQ7 hA_ne := by
      refine le_trans ?_ hA_ge_Dp
      have hsub_s : ∑ k ∈ IQ, Finsupp.single (Stage2.ptPlace (diskParamPt Q (m₁ k))) (1 : ℤ) =
          ∑ k ∈ IQ, Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₁ k))) (1 : ℤ) :=
        Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [hsub_s]; dsimp only [Dp]
      rw [← Finset.sum_filter_add_sum_filter_not I (fun k => Q_d k = Q)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => Finsupp.single_nonneg.mpr (by norm_num))
    have hle_B : ∑ k ∈ IQ, Finsupp.single (Stage2.ptPlace (diskParamPt Q (m₀ k))) (1 : ℤ) ≤
        Stage2.divHom d BQ7 hB_ne := by
      refine le_trans ?_ (hB_lat hB_ne)
      have hsub_s : ∑ k ∈ IQ, Finsupp.single (Stage2.ptPlace (diskParamPt Q (m₀ k))) (1 : ℤ) =
          ∑ k ∈ IQ, Finsupp.single (Stage2.ptPlace (diskParamPt (Q_d k) (m₀ k))) (1 : ℤ) :=
        Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [hsub_s]; dsimp only [Dm]
      rw [← Finset.sum_filter_add_sum_filter_not I (fun k => Q_d k = Q)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => Finsupp.single_nonneg.mpr (by norm_num))
    rcases prod_X_sub_dvd_evalV_PS IQ m₁ d A hA_ne Q hle_A with ⟨uAq, huAq⟩
    rcases prod_X_sub_dvd_evalV_PS IQ m₀ d B hB_ne Q hle_B with ⟨uBq, huBq⟩
    have hD0_Q : D0 (Stage2.ptPlace (diskPt7 Q)) = (IQ.card : ℤ) := by
      have hsum_app : ∀ (s : Finset ι) (f : ι → Stage2.Div (ZMod 7)) (u : Stage2.Place (ZMod 7)),
          (∑ x ∈ s, f x) u = ∑ x ∈ s, f x u := fun s f u => by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons x s hx ihs => simp
      change (∑ k ∈ I, Finsupp.single (Stage2.ptPlace (diskPt7 (Q_d k))) (1 : ℤ))
        (Stage2.ptPlace (diskPt7 Q)) = _
      rw [hsum_app, ← Finset.sum_filter_add_sum_filter_not I (fun k => Q_d k = Q)]
      have h0 : ∑ k ∈ I.filter (fun k => ¬ Q_d k = Q),
          Finsupp.single (Stage2.ptPlace (diskPt7 (Q_d k))) (1 : ℤ) (Stage2.ptPlace (diskPt7 Q)) = 0 :=
        Finset.sum_eq_zero fun k hk => Finsupp.single_eq_of_ne (fun h =>
          (Finset.mem_filter.mp hk).2 (diskPt7_injective (Stage2.ptPlace_injective (ZMod 7) h)).symm)
      rw [h0, add_zero]
      have h1 : ∑ k ∈ IQ, Finsupp.single (Stage2.ptPlace (diskPt7 (Q_d k))) (1 : ℤ) (Stage2.ptPlace (diskPt7 Q)) =
          ∑ _ ∈ IQ, (1 : ℤ) :=
        Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2, Finsupp.single_eq_same]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hord7_Q : Stage2.divHom d gbar hgbar_ne (Stage2.ptPlace (diskPt7 Q)) = (IQ.card : ℤ) := by
      rw [hgbar_ord _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hallD11 Q))), hD0_Q]
    have huA_u := isUnit_cofactor_of_mod7_ord IQ m₁ d A gbar hA_red hgbar_ne Q hord7_Q uAq huAq
    have huB_u := isUnit_cofactor_of_mod7_ord IQ m₀ d B gbar hB_red hgbar_ne Q hord7_Q uBq huBq
    have hu_mod7 : PowerSeries.map PadicInt.toZMod uAq = PowerSeries.map PadicInt.toZMod uBq := by
      have hAB_ps : PowerSeries.map PadicInt.toZMod (evalV_PS d A Q) =
          PowerSeries.map PadicInt.toZMod (evalV_PS d B Q) := by
        simp only [evalV_PS, Stage2.mapV_evalV]
        congr 1; funext t; simp only [Stage2.mapV, PowerSeries.map_C]
        exact congrArg PowerSeries.C (congrFun hAB_red t)
      have h7prod : ∀ n : ι → ℤ_[7],
          PowerSeries.map PadicInt.toZMod (∏ k ∈ IQ, (PowerSeries.X - PowerSeries.C (7 * n k))) =
            PowerSeries.X ^ IQ.card := fun n => by
        rw [map_prod, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [map_sub, PowerSeries.map_X, PowerSeries.map_C, map_mul,
          show PadicInt.toZMod (7 : ℤ_[7]) = 0 by rw [toZMod_eq_zero_iff_dvd_seven],
          zero_mul, map_zero, sub_zero]
      rw [huAq, huBq, map_mul, map_mul, h7prod m₁, h7prod m₀] at hAB_ps
      ext r
      have hr := congrArg (PowerSeries.coeff (r + IQ.card)) hAB_ps
      simpa [PowerSeries.coeff_X_pow_mul] using hr
    exact ⟨uAq, uBq, huA_u, huB_u, hu_mod7, huAq, huBq⟩
  refine ⟨d, A, B, hA_ne, hB_ne, hB_inf, c, hc, U_inf,
    fun Q => Classical.choose (hex_u Q),
    fun Q => Classical.choose (Classical.choose_spec (hex_u Q)),
    hAB_red, hcf_eq, hU_inf,
    fun Q => Classical.choose_spec (Classical.choose_spec (hex_u Q))⟩

end BdmtvSplitCartan13.Stage4
