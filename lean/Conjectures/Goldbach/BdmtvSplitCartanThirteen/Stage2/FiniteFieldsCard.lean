import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.CuspsPoly
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Concrete Finite Fields `F9, F27, F49, F343`, Automorphism Counts & `Q_f` Point Counts

Constructs the explicit degree-2 and degree-3 finite field extensions of `ZMod 3` and `ZMod 7`:
- `F9 = 𝔽₃[i]/(i² + 1)` (9 elements, `|Aut_{𝔽₃}(F9)| = 2`)
- `F27 = 𝔽₃[t]/(t³ - t + 1)` (27 elements, `|Aut_{𝔽₃}(F27)| = 3`)
- `Stage3.F49 = 𝔽₇[w]/(w² - w - 3)` (49 elements, `|Aut_{𝔽₇}(F49)| = 2`)
- `F343 = 𝔽₇[t]/(t³ - 2)` (343 elements, `|Aut_{𝔽₇}(F343)| = 3`)

and proves the exact affine point counts on `Q_f(X, Y, 1) = 0`:
- `ZMod 3`: `3` (total projective `6`)
- `F9`: `19` (total projective `22`)
- `F27`: `18` (total projective `21`)
- `ZMod 7`: `8` (total projective `11`)
- `F49`: `72` (total projective `75`)
- `F343`: `302` (total projective `305`, certified via 119 Frobenius-orbit cubic witnesses).
-/

namespace BdmtvSplitCartan13
namespace Stage2

private local instance instFactPrime3_ffc : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance instFactPrime7_ffc : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ## Section 1: Concrete Finite Field `F9 = 𝔽₃[i]/(i² + 1)` -/

/-- The finite field `𝔽₉ = 𝔽₃[i]/(i² + 1)`. An element `⟨a, b⟩` represents `a + b · i`. -/
structure F9 where
  a : ZMod 3
  b : ZMod 3
  deriving DecidableEq, Repr

theorem F9.ext {x y : F9} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; cases ha; cases hb; rfl

namespace F9

def norm9 (x : F9) : ZMod 3 := x.a ^ 2 + x.b ^ 2

instance : Zero F9 := ⟨⟨0, 0⟩⟩
instance : One F9 := ⟨⟨1, 0⟩⟩
instance : Add F9 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg F9 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub F9 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul F9 := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩⟩
instance : Inv F9 := ⟨fun x => ⟨x.a * (norm9 x)⁻¹, -x.b * (norm9 x)⁻¹⟩⟩
instance : NatCast F9 := ⟨fun n => ⟨(n : ZMod 3), 0⟩⟩
instance : IntCast F9 := ⟨fun n => ⟨(n : ZMod 3), 0⟩⟩

instance : Fintype F9 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3)
    ⟨fun p => ⟨p.1, p.2⟩, fun x => (x.a, x.b), fun _ => rfl, fun _ => rfl⟩

theorem card_F9 : Fintype.card F9 = 9 := by decide +kernel

@[simp] theorem zero_a : (0 : F9).a = 0 := rfl
@[simp] theorem zero_b : (0 : F9).b = 0 := rfl
@[simp] theorem one_a : (1 : F9).a = 1 := rfl
@[simp] theorem one_b : (1 : F9).b = 0 := rfl
@[simp] theorem mk_add_a (x y : F9) : (x + y).a = x.a + y.a := rfl
@[simp] theorem mk_add_b (x y : F9) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : F9) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : F9) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : F9) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : F9) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : F9) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] theorem mul_b (x y : F9) : (x * y).b = x.a * y.b + x.b * y.a := rfl
@[simp] theorem inv_a (x : F9) : x⁻¹.a = x.a * (norm9 x)⁻¹ := rfl
@[simp] theorem inv_b (x : F9) : x⁻¹.b = -x.b * (norm9 x)⁻¹ := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : F9).a = (n : ZMod 3) := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : F9).b = 0 := rfl
@[simp] theorem intCast_a (n : ℤ) : (n : F9).a = (n : ZMod 3) := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : F9).b = 0 := rfl

theorem norm9_eq_zero_iff : ∀ x : F9, norm9 x = 0 ↔ x = 0 := by decide +kernel

private theorem mul_inv_cancel_F9 : ∀ x : F9, x ≠ 0 → x * x⁻¹ = 1 := by
  intro x hx
  have hn : norm9 x ≠ 0 := fun h => hx ((norm9_eq_zero_iff x).mp h)
  apply F9.ext
  · simp only [mul_a, inv_a, inv_b, one_a]
    have hident : x.a * (x.a * (norm9 x)⁻¹) - x.b * (-x.b * (norm9 x)⁻¹) = norm9 x * (norm9 x)⁻¹ := by
      simp only [norm9]; ring
    rw [hident, mul_inv_cancel₀ hn]
  · simp only [mul_b, inv_a, inv_b, one_b]; ring

private theorem inv_zero_F9 : (0 : F9)⁻¹ = 0 := by apply F9.ext <;> simp [norm9]

instance : Field F9 := {
  zero := 0, one := 1, add := (· + ·), neg := (-·), sub := (· - ·), mul := (· * ·), inv := (·⁻¹)
  nsmul := nsmulRec, zsmul := zsmulRec, qsmul := _, nnqsmul := _
  natCast := fun n => ⟨(n : ZMod 3), 0⟩, intCast := fun n => ⟨(n : ZMod 3), 0⟩
  zero_add := fun x => by apply F9.ext <;> simp, add_zero := fun x => by apply F9.ext <;> simp
  zero_mul := fun x => by apply F9.ext <;> simp, add_assoc := fun x y z => by apply F9.ext <;> simp <;> ring
  mul_zero := fun x => by apply F9.ext <;> simp, add_comm := fun x y => by apply F9.ext <;> simp <;> ring
  one_mul := fun x => by apply F9.ext <;> simp
  mul_one := fun x => by apply F9.ext <;> simp
  mul_assoc := fun x y z => by apply F9.ext <;> simp <;> ring
  mul_comm := fun x y => by apply F9.ext <;> simp <;> ring
  left_distrib := fun x y z => by apply F9.ext <;> simp <;> ring
  right_distrib := fun x y z => by apply F9.ext <;> simp <;> ring
  sub_eq_add_neg := fun x y => by apply F9.ext <;> simp [sub_eq_add_neg]
  neg_add_cancel := fun x => by apply F9.ext <;> simp
  natCast_zero := by apply F9.ext <;> simp
  natCast_succ := fun n => by apply F9.ext <;> simp
  intCast_ofNat := fun n => by apply F9.ext <;> simp
  intCast_negSucc := fun n => by apply F9.ext <;> simp [Int.negSucc_eq]
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := mul_inv_cancel_F9
  inv_zero := inv_zero_F9
}

/-- Embedding `ZMod 3 →+* F9`. -/
def ofZMod3 : ZMod 3 →+* F9 where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := by apply F9.ext <;> simp
  map_mul' _ _ := by apply F9.ext <;> simp

instance : Algebra (ZMod 3) F9 := ofZMod3.toAlgebra

/-- Frobenius automorphism `i ↦ -i` on `F9`. -/
def frob : F9 ≃ₐ[ZMod 3] F9 where
  toFun x := ⟨x.a, -x.b⟩
  invFun x := ⟨x.a, -x.b⟩
  left_inv x := by apply F9.ext <;> simp
  right_inv x := by apply F9.ext <;> simp
  map_mul' x y := by apply F9.ext <;> simp; ring
  map_add' x y := by apply F9.ext <;> simp; ring
  commutes' c := by apply F9.ext <;> simp [Algebra.algebraMap, ofZMod3]

theorem eq_add_mul_gen (x : F9) :
    x = algebraMap (ZMod 3) F9 x.a + algebraMap (ZMod 3) F9 x.b * ⟨0, 1⟩ := by
  apply F9.ext <;> simp [Algebra.algebraMap, ofZMod3]

theorem algEquiv_eq_id_or_frob (σ : F9 ≃ₐ[ZMod 3] F9) :
    σ = AlgEquiv.refl ∨ σ = frob := by
  have hsq : σ ⟨0, 1⟩ ^ 2 + 1 = 0 := by
    rw [← map_pow, ← map_one σ, ← map_add]
    have h0 : (⟨0, 1⟩ : F9) ^ 2 + 1 = 0 := by decide
    rw [h0, map_zero]
  have hroots : ∀ z : F9, z ^ 2 + 1 = 0 → z = ⟨0, 1⟩ ∨ z = ⟨0, 2⟩ := by decide +kernel
  have hf : frob ⟨0, 1⟩ = ⟨0, 2⟩ := by decide
  rcases hroots (σ ⟨0, 1⟩) hsq with h1 | h2
  · left
    apply AlgEquiv.ext; intro x
    conv_lhs => rw [eq_add_mul_gen x]
    rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, h1]
    exact (eq_add_mul_gen x).symm
  · right
    apply AlgEquiv.ext; intro x
    conv_lhs => rw [eq_add_mul_gen x]
    rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, h2, ← hf,
      ← AlgEquiv.commutes frob x.a, ← AlgEquiv.commutes frob x.b, ← map_mul, ← map_add,
      ← eq_add_mul_gen x]

theorem card_algEquiv_F9 : Fintype.card (F9 ≃ₐ[ZMod 3] F9) = 2 := by
  classical
  have huniv : (Finset.univ : Finset (F9 ≃ₐ[ZMod 3] F9)) = {AlgEquiv.refl, frob} := by
    ext σ; simp [algEquiv_eq_id_or_frob σ]
  have hne : (AlgEquiv.refl : F9 ≃ₐ[ZMod 3] F9) ≠ frob := by
    intro h
    have := congrArg (fun e : F9 ≃ₐ[ZMod 3] F9 => e ⟨0, 1⟩) h
    exact absurd this (by decide)
  rw [← Finset.card_univ, huniv, Finset.card_pair hne]

end F9

/-! ## Section 2: Concrete Finite Field `F27 = 𝔽₃[t]/(t³ - t + 1)` -/

/-- The finite field `𝔽₂₇ = 𝔽₃[t]/(t³ - t + 1)` (`t³ = t + 2`). -/
structure F27 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq, Repr

theorem F27.ext {x y : F27} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; cases ha; cases hb; cases hc; rfl

namespace F27

def norm27 (x : F27) : ZMod 3 :=
  x.a * ((x.a + x.c) * (x.a + x.c) - (x.b + 2 * x.c) * x.b) -
  2 * x.c * (x.b * (x.a + x.c) - (x.b + 2 * x.c) * x.c) +
  2 * x.b * (x.b * x.b - (x.a + x.c) * x.c)

def adj0 (x : F27) : ZMod 3 := (x.a + x.c) * (x.a + x.c) - (x.b + 2 * x.c) * x.b
def adj1 (x : F27) : ZMod 3 := -(x.b * (x.a + x.c) - (x.b + 2 * x.c) * x.c)
def adj2 (x : F27) : ZMod 3 := x.b * x.b - (x.a + x.c) * x.c

instance : Zero F27 := ⟨⟨0, 0, 0⟩⟩
instance : One F27 := ⟨⟨1, 0, 0⟩⟩
instance : Add F27 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg F27 := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Sub F27 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩
instance : Mul F27 := ⟨fun x y =>
  let c0 := x.a * y.a
  let c1 := x.a * y.b + x.b * y.a
  let c2 := x.a * y.c + x.b * y.b + x.c * y.a
  let c3 := x.b * y.c + x.c * y.b
  let c4 := x.c * y.c
  ⟨c0 + 2 * c3, c1 + c3 + 2 * c4, c2 + c4⟩⟩
instance : Inv F27 := ⟨fun x =>
  ⟨adj0 x * (norm27 x)⁻¹, adj1 x * (norm27 x)⁻¹, adj2 x * (norm27 x)⁻¹⟩⟩
instance : NatCast F27 := ⟨fun n => ⟨(n : ZMod 3), 0, 0⟩⟩
instance : IntCast F27 := ⟨fun n => ⟨(n : ZMod 3), 0, 0⟩⟩

instance : Fintype F27 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3 × ZMod 3)
    ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun x => (x.a, x.b, x.c), fun _ => rfl, fun _ => rfl⟩

theorem card_F27 : Fintype.card F27 = 27 := by decide +kernel

@[simp] theorem zero_a : (0 : F27).a = 0 := rfl
@[simp] theorem zero_b : (0 : F27).b = 0 := rfl
@[simp] theorem zero_c : (0 : F27).c = 0 := rfl
@[simp] theorem one_a : (1 : F27).a = 1 := rfl
@[simp] theorem one_b : (1 : F27).b = 0 := rfl
@[simp] theorem one_c : (1 : F27).c = 0 := rfl
@[simp] theorem mk_add_a (x y : F27) : (x + y).a = x.a + y.a := rfl
@[simp] theorem mk_add_b (x y : F27) : (x + y).b = x.b + y.b := rfl
@[simp] theorem mk_add_c (x y : F27) : (x + y).c = x.c + y.c := rfl
@[simp] theorem neg_a (x : F27) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : F27) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : F27) : (-x).c = -x.c := rfl
@[simp] theorem sub_a (x y : F27) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : F27) : (x - y).b = x.b - y.b := rfl
@[simp] theorem sub_c (x y : F27) : (x - y).c = x.c - y.c := rfl
@[simp] theorem mul_a (x y : F27) :
    (x * y).a = x.a * y.a + 2 * (x.b * y.c + x.c * y.b) := rfl
@[simp] theorem mul_b (x y : F27) :
    (x * y).b = (x.a * y.b + x.b * y.a) + (x.b * y.c + x.c * y.b) + 2 * (x.c * y.c) := rfl
@[simp] theorem mul_c (x y : F27) :
    (x * y).c = (x.a * y.c + x.b * y.b + x.c * y.a) + x.c * y.c := rfl
@[simp] theorem inv_a (x : F27) : x⁻¹.a = adj0 x * (norm27 x)⁻¹ := rfl
@[simp] theorem inv_b (x : F27) : x⁻¹.b = adj1 x * (norm27 x)⁻¹ := rfl
@[simp] theorem inv_c (x : F27) : x⁻¹.c = adj2 x * (norm27 x)⁻¹ := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : F27).a = (n : ZMod 3) := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : F27).b = 0 := rfl
@[simp] theorem natCast_c (n : ℕ) : (n : F27).c = 0 := rfl
@[simp] theorem intCast_a (n : ℤ) : (n : F27).a = (n : ZMod 3) := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : F27).b = 0 := rfl
@[simp] theorem intCast_c (n : ℤ) : (n : F27).c = 0 := rfl

theorem norm27_eq_zero_iff : ∀ x : F27, norm27 x = 0 ↔ x = 0 := by decide +kernel

private theorem mul_inv_cancel_F27 : ∀ x : F27, x ≠ 0 → x * x⁻¹ = 1 := by
  intro x hx
  have hn : norm27 x ≠ 0 := fun h => hx ((norm27_eq_zero_iff x).mp h)
  apply F27.ext
  · simp only [mul_a, inv_a, inv_b, inv_c, one_a]
    have hident : x.a * (adj0 x * (norm27 x)⁻¹) +
        2 * (x.b * (adj2 x * (norm27 x)⁻¹) + x.c * (adj1 x * (norm27 x)⁻¹)) =
        norm27 x * (norm27 x)⁻¹ := by
      simp only [adj0, adj1, adj2, norm27]; ring
    rw [hident, mul_inv_cancel₀ hn]
  · simp only [mul_b, inv_a, inv_b, inv_c, one_b, adj0, adj1, adj2]; ring
  · simp only [mul_c, inv_a, inv_b, inv_c, one_c, adj0, adj1, adj2]; ring

private theorem inv_zero_F27 : (0 : F27)⁻¹ = 0 := by apply F27.ext <;> simp [norm27, adj0, adj1, adj2]

private lemma zmod3_char : (3 : ZMod 3) = 0 := by decide

instance : Field F27 := {
  zero := 0, one := 1, add := (· + ·), neg := (-·), sub := (· - ·), mul := (· * ·), inv := (·⁻¹)
  nsmul := nsmulRec, zsmul := zsmulRec, qsmul := _, nnqsmul := _
  natCast := fun n => ⟨(n : ZMod 3), 0, 0⟩, intCast := fun n => ⟨(n : ZMod 3), 0, 0⟩
  zero_add := fun x => by apply F27.ext <;> simp, add_zero := fun x => by apply F27.ext <;> simp
  zero_mul := fun x => by apply F27.ext <;> simp, add_assoc := fun x y z => by apply F27.ext <;> simp <;> ring
  mul_zero := fun x => by apply F27.ext <;> simp, add_comm := fun x y => by apply F27.ext <;> simp <;> ring
  one_mul := fun x => by apply F27.ext <;> simp
  mul_one := fun x => by apply F27.ext <;> simp
  mul_assoc := fun x y z => by apply F27.ext <;> simp <;> ring
  mul_comm := fun x y => by apply F27.ext <;> simp <;> ring
  left_distrib := fun x y z => by apply F27.ext <;> simp <;> ring
  right_distrib := fun x y z => by apply F27.ext <;> simp <;> ring
  sub_eq_add_neg := fun x y => by apply F27.ext <;> simp [sub_eq_add_neg]
  neg_add_cancel := fun x => by apply F27.ext <;> simp
  natCast_zero := by apply F27.ext <;> simp
  natCast_succ := fun n => by apply F27.ext <;> simp
  intCast_ofNat := fun n => by apply F27.ext <;> simp
  intCast_negSucc := fun n => by apply F27.ext <;> simp [Int.negSucc_eq]
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := mul_inv_cancel_F27
  inv_zero := inv_zero_F27
}

def ofZMod3 : ZMod 3 →+* F27 where
  toFun c := ⟨c, 0, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := by apply F27.ext <;> simp
  map_mul' _ _ := by apply F27.ext <;> simp

instance : Algebra (ZMod 3) F27 := ofZMod3.toAlgebra

/-- Frobenius automorphism `t ↦ t + 2` on `F27`. -/
def frob : F27 ≃ₐ[ZMod 3] F27 where
  toFun x := ⟨x.a + 2 * x.b + x.c, x.b + x.c, x.c⟩
  invFun x := ⟨x.a + x.b + x.c, x.b + 2 * x.c, x.c⟩
  left_inv x := by
    have h3 := zmod3_char
    apply F27.ext
    · dsimp only; linear_combination (x.b + x.c) * h3
    · dsimp only; linear_combination x.c * h3
    · rfl
  right_inv x := by
    have h3 := zmod3_char
    apply F27.ext
    · dsimp only; linear_combination (x.b + 2 * x.c) * h3
    · dsimp only; linear_combination x.c * h3
    · rfl
  map_mul' x y := by
    have h3 := zmod3_char
    apply F27.ext
    · simp only [mul_a, mul_b, mul_c]
      linear_combination -(x.b * y.b) * h3
    · simp only [mul_b, mul_c]
      linear_combination -((x.b + x.c) * (y.b + y.c)) * h3
    · simp only [mul_c]
      linear_combination -(x.b * y.c + x.c * y.b + x.c * y.c) * h3
  map_add' x y := by apply F27.ext <;> simp <;> ring
  commutes' c := by apply F27.ext <;> simp [Algebra.algebraMap, ofZMod3]

theorem eq_poly_gen (x : F27) :
    x = algebraMap (ZMod 3) F27 x.a + algebraMap (ZMod 3) F27 x.b * ⟨0, 1, 0⟩ +
      algebraMap (ZMod 3) F27 x.c * (⟨0, 1, 0⟩ : F27) ^ 2 := by
  have hsq : (⟨0, 1, 0⟩ : F27) ^ 2 = ⟨0, 0, 1⟩ := by decide
  rw [hsq]
  apply F27.ext <;> simp [Algebra.algebraMap, ofZMod3]

theorem algEquiv_eq_frob_pow (σ : F27 ≃ₐ[ZMod 3] F27) :
    σ = AlgEquiv.refl ∨ σ = frob ∨ σ = frob.trans frob := by
  have hcub : σ ⟨0, 1, 0⟩ ^ 3 - σ ⟨0, 1, 0⟩ + 1 = 0 := by
    rw [← map_pow, ← map_sub, ← map_one σ, ← map_add]
    have h0 : (⟨0, 1, 0⟩ : F27) ^ 3 - ⟨0, 1, 0⟩ + 1 = 0 := by decide
    rw [h0, map_zero]
  have hroots : ∀ z : F27, z ^ 3 - z + 1 = 0 →
      z = ⟨0, 1, 0⟩ ∨ z = ⟨2, 1, 0⟩ ∨ z = ⟨1, 1, 0⟩ := by decide +kernel
  have hf1 : frob ⟨0, 1, 0⟩ = ⟨2, 1, 0⟩ := by decide
  have hf2 : (frob.trans frob) ⟨0, 1, 0⟩ = ⟨1, 1, 0⟩ := by decide
  rcases hroots (σ ⟨0, 1, 0⟩) hcub with h0 | h1 | h2
  · left
    apply AlgEquiv.ext; intro x
    conv_lhs => rw [eq_poly_gen x]
    rw [map_add, map_add, map_mul, map_mul, map_pow,
      AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes, h0]
    exact (eq_poly_gen x).symm
  · right; left
    apply AlgEquiv.ext; intro x
    conv_lhs => rw [eq_poly_gen x]
    rw [map_add, map_add, map_mul, map_mul, map_pow,
      AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes, h1, ← hf1,
      ← AlgEquiv.commutes frob x.a, ← AlgEquiv.commutes frob x.b, ← AlgEquiv.commutes frob x.c,
      ← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add, ← eq_poly_gen x]
  · right; right
    apply AlgEquiv.ext; intro x
    conv_lhs => rw [eq_poly_gen x]
    rw [map_add, map_add, map_mul, map_mul, map_pow,
      AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes, h2, ← hf2,
      ← AlgEquiv.commutes (frob.trans frob) x.a, ← AlgEquiv.commutes (frob.trans frob) x.b,
      ← AlgEquiv.commutes (frob.trans frob) x.c,
      ← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add, ← eq_poly_gen x]

theorem card_algEquiv_F27 : Fintype.card (F27 ≃ₐ[ZMod 3] F27) = 3 := by
  classical
  have huniv : (Finset.univ : Finset (F27 ≃ₐ[ZMod 3] F27)) =
      {AlgEquiv.refl, frob, frob.trans frob} := by
    ext σ; simp [algEquiv_eq_frob_pow σ]
  have h01 : (AlgEquiv.refl : F27 ≃ₐ[ZMod 3] F27) ≠ frob := fun h =>
    absurd (congrArg (fun e : F27 ≃ₐ[ZMod 3] F27 => e ⟨0, 1, 0⟩) h) (by decide)
  have h02 : (AlgEquiv.refl : F27 ≃ₐ[ZMod 3] F27) ≠ frob.trans frob := fun h =>
    absurd (congrArg (fun e : F27 ≃ₐ[ZMod 3] F27 => e ⟨0, 1, 0⟩) h) (by decide)
  have h12 : frob ≠ frob.trans frob := fun h =>
    absurd (congrArg (fun e : F27 ≃ₐ[ZMod 3] F27 => e ⟨0, 1, 0⟩) h) (by decide)
  rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_pair h12]

end F27

/-! ## Section 3: Algebra Structure & Automorphism Count of `Stage3.F49` -/

/-- Embedding `ZMod 7 →+* Stage3.F49`. -/
def ofZMod7_F49 : ZMod 7 →+* Stage3.F49 where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := by apply Stage3.F49.ext <;> simp
  map_mul' _ _ := by apply Stage3.F49.ext <;> simp

instance instAlgebraZMod7F49 : Algebra (ZMod 7) Stage3.F49 := ofZMod7_F49.toAlgebra

/-- Frobenius `ZMod 7`-algebra automorphism `w ↦ 1 - w` on `Stage3.F49`. -/
def frobF49 : Stage3.F49 ≃ₐ[ZMod 7] Stage3.F49 :=
  { Stage3.F49.conjF49 with
    commutes' := fun c => by apply Stage3.F49.ext <;> simp [Algebra.algebraMap, ofZMod7_F49, Stage3.F49.conjF49] }

theorem eq_add_mul_gen_F49 (x : Stage3.F49) :
    x = algebraMap (ZMod 7) Stage3.F49 x.a + algebraMap (ZMod 7) Stage3.F49 x.b * ⟨0, 1⟩ := by
  apply Stage3.F49.ext <;> simp [Algebra.algebraMap, ofZMod7_F49]

theorem algEquiv_F49_eq (σ : Stage3.F49 ≃ₐ[ZMod 7] Stage3.F49) :
    σ = AlgEquiv.refl ∨ σ = frobF49 := by
  have hsq : σ ⟨0, 1⟩ ^ 2 - σ ⟨0, 1⟩ - 3 = 0 := by
    rw [← map_pow, ← map_sub, ← map_ofNat σ 3, ← map_sub]
    have h0 : (⟨0, 1⟩ : Stage3.F49) ^ 2 - ⟨0, 1⟩ - 3 = 0 := by decide
    rw [h0, map_zero]
  have hroots : ∀ z : Stage3.F49, z ^ 2 - z - 3 = 0 → z = ⟨0, 1⟩ ∨ z = ⟨1, 6⟩ := by
    decide +kernel
  have hf : frobF49 ⟨0, 1⟩ = ⟨1, 6⟩ := by decide
  rcases hroots (σ ⟨0, 1⟩) hsq with h1 | h2
  · left
    apply AlgEquiv.ext; intro x
    conv_lhs => rw [eq_add_mul_gen_F49 x]
    rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, h1]
    exact (eq_add_mul_gen_F49 x).symm
  · right
    apply AlgEquiv.ext; intro x
    conv_lhs => rw [eq_add_mul_gen_F49 x]
    rw [map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, h2, ← hf,
      ← AlgEquiv.commutes frobF49 x.a, ← AlgEquiv.commutes frobF49 x.b, ← map_mul, ← map_add,
      ← eq_add_mul_gen_F49 x]

theorem card_algEquiv_F49 : Fintype.card (Stage3.F49 ≃ₐ[ZMod 7] Stage3.F49) = 2 := by
  classical
  have huniv : (Finset.univ : Finset (Stage3.F49 ≃ₐ[ZMod 7] Stage3.F49)) =
      {AlgEquiv.refl, frobF49} := by
    ext σ; simp [algEquiv_F49_eq σ]
  have hne : (AlgEquiv.refl : Stage3.F49 ≃ₐ[ZMod 7] Stage3.F49) ≠ frobF49 := fun h =>
    absurd (congrArg (fun e : Stage3.F49 ≃ₐ[ZMod 7] Stage3.F49 => e ⟨0, 1⟩) h) (by decide)
  rw [← Finset.card_univ, huniv, Finset.card_pair hne]

/-! ## Section 4: Concrete Finite Field `F343 = 𝔽₇[t]/(t³ - 2)` -/

/-- The finite field `𝔽₃₄₃ = 𝔽₇[t]/(t³ - 2)` (`t³ = 2`). -/
structure F343 where
  a : ZMod 7
  b : ZMod 7
  c : ZMod 7
  deriving DecidableEq, Repr

theorem F343.ext {x y : F343} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; cases ha; cases hb; cases hc; rfl

namespace F343

def norm343 (x : F343) : ZMod 7 :=
  x.a ^ 3 + 2 * x.b ^ 3 + 4 * x.c ^ 3 - 6 * x.a * x.b * x.c

instance : Zero F343 := ⟨⟨0, 0, 0⟩⟩
instance : One F343 := ⟨⟨1, 0, 0⟩⟩
instance : Add F343 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg F343 := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Sub F343 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩
instance : Mul F343 := ⟨fun x y =>
  ⟨x.a * y.a + 2 * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a + 2 * x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a⟩⟩
instance : Inv F343 := ⟨fun x =>
  ⟨(x.a * x.a - 2 * x.b * x.c) * (norm343 x)⁻¹,
   (2 * x.c * x.c - x.a * x.b) * (norm343 x)⁻¹,
   (x.b * x.b - x.a * x.c) * (norm343 x)⁻¹⟩⟩
instance : NatCast F343 := ⟨fun n => ⟨(n : ZMod 7), 0, 0⟩⟩
instance : IntCast F343 := ⟨fun n => ⟨(n : ZMod 7), 0, 0⟩⟩

instance : Fintype F343 :=
  Fintype.ofEquiv (ZMod 7 × ZMod 7 × ZMod 7)
    ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun x => (x.a, x.b, x.c), fun _ => rfl, fun _ => rfl⟩

theorem card_F343 : Fintype.card F343 = 343 := by decide +kernel

@[simp] theorem zero_a : (0 : F343).a = 0 := rfl
@[simp] theorem zero_b : (0 : F343).b = 0 := rfl
@[simp] theorem zero_c : (0 : F343).c = 0 := rfl
@[simp] theorem one_a : (1 : F343).a = 1 := rfl
@[simp] theorem one_b : (1 : F343).b = 0 := rfl
@[simp] theorem one_c : (1 : F343).c = 0 := rfl
@[simp] theorem mk_add_a (x y : F343) : (x + y).a = x.a + y.a := rfl
@[simp] theorem mk_add_b (x y : F343) : (x + y).b = x.b + y.b := rfl
@[simp] theorem mk_add_c (x y : F343) : (x + y).c = x.c + y.c := rfl
@[simp] theorem neg_a (x : F343) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : F343) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : F343) : (-x).c = -x.c := rfl
@[simp] theorem sub_a (x y : F343) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : F343) : (x - y).b = x.b - y.b := rfl
@[simp] theorem sub_c (x y : F343) : (x - y).c = x.c - y.c := rfl
@[simp] theorem mul_a (x y : F343) :
    (x * y).a = x.a * y.a + 2 * (x.b * y.c + x.c * y.b) := rfl
@[simp] theorem mul_b (x y : F343) :
    (x * y).b = x.a * y.b + x.b * y.a + 2 * x.c * y.c := rfl
@[simp] theorem mul_c (x y : F343) :
    (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a := rfl
@[simp] theorem inv_a (x : F343) : x⁻¹.a = (x.a * x.a - 2 * x.b * x.c) * (norm343 x)⁻¹ := rfl
@[simp] theorem inv_b (x : F343) : x⁻¹.b = (2 * x.c * x.c - x.a * x.b) * (norm343 x)⁻¹ := rfl
@[simp] theorem inv_c (x : F343) : x⁻¹.c = (x.b * x.b - x.a * x.c) * (norm343 x)⁻¹ := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : F343).a = (n : ZMod 7) := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : F343).b = 0 := rfl
@[simp] theorem natCast_c (n : ℕ) : (n : F343).c = 0 := rfl
@[simp] theorem intCast_a (n : ℤ) : (n : F343).a = (n : ZMod 7) := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : F343).b = 0 := rfl
@[simp] theorem intCast_c (n : ℤ) : (n : F343).c = 0 := rfl

theorem norm343_eq_zero_iff : ∀ x : F343, norm343 x = 0 ↔ x = 0 := by decide +kernel

private theorem mul_inv_cancel_F343 : ∀ x : F343, x ≠ 0 → x * x⁻¹ = 1 := by
  intro x hx
  have hn : norm343 x ≠ 0 := fun h => hx ((norm343_eq_zero_iff x).mp h)
  apply F343.ext
  · simp only [mul_a, inv_a, inv_b, inv_c, one_a]
    have hident : x.a * ((x.a * x.a - 2 * x.b * x.c) * (norm343 x)⁻¹) +
        2 * (x.b * ((x.b * x.b - x.a * x.c) * (norm343 x)⁻¹) +
          x.c * ((2 * x.c * x.c - x.a * x.b) * (norm343 x)⁻¹)) =
        norm343 x * (norm343 x)⁻¹ := by
      simp only [norm343]; ring
    rw [hident, mul_inv_cancel₀ hn]
  · simp only [mul_b, inv_a, inv_b, inv_c, one_b]; ring
  · simp only [mul_c, inv_a, inv_b, inv_c, one_c]; ring

private theorem inv_zero_F343 : (0 : F343)⁻¹ = 0 := by apply F343.ext <;> simp [norm343]

instance : Field F343 := {
  zero := 0, one := 1, add := (· + ·), neg := (-·), sub := (· - ·), mul := (· * ·), inv := (·⁻¹)
  nsmul := nsmulRec, zsmul := zsmulRec, qsmul := _, nnqsmul := _
  natCast := fun n => ⟨(n : ZMod 7), 0, 0⟩, intCast := fun n => ⟨(n : ZMod 7), 0, 0⟩
  zero_add := fun x => by apply F343.ext <;> simp, add_zero := fun x => by apply F343.ext <;> simp
  zero_mul := fun x => by apply F343.ext <;> simp, add_assoc := fun x y z => by apply F343.ext <;> simp <;> ring
  mul_zero := fun x => by apply F343.ext <;> simp, add_comm := fun x y => by apply F343.ext <;> simp <;> ring
  one_mul := fun x => by apply F343.ext <;> simp
  mul_one := fun x => by apply F343.ext <;> simp
  mul_assoc := fun x y z => by apply F343.ext <;> simp <;> ring
  mul_comm := fun x y => by apply F343.ext <;> simp <;> ring
  left_distrib := fun x y z => by apply F343.ext <;> simp <;> ring
  right_distrib := fun x y z => by apply F343.ext <;> simp <;> ring
  sub_eq_add_neg := fun x y => by apply F343.ext <;> simp [sub_eq_add_neg]
  neg_add_cancel := fun x => by apply F343.ext <;> simp
  natCast_zero := by apply F343.ext <;> simp
  natCast_succ := fun n => by apply F343.ext <;> simp
  intCast_ofNat := fun n => by apply F343.ext <;> simp
  intCast_negSucc := fun n => by apply F343.ext <;> simp [Int.negSucc_eq]
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := mul_inv_cancel_F343
  inv_zero := inv_zero_F343
}

def ofZMod7 : ZMod 7 →+* F343 where
  toFun c := ⟨c, 0, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := by apply F343.ext <;> simp
  map_mul' _ _ := by apply F343.ext <;> simp

instance : Algebra (ZMod 7) F343 := ofZMod7.toAlgebra

private lemma zmod7_char : (7 : ZMod 7) = 0 := by decide

/-- Frobenius automorphism `t ↦ 4 t`, `t² ↦ 2 t²` on `F343`. -/
def frob : F343 ≃ₐ[ZMod 7] F343 where
  toFun x := ⟨x.a, 4 * x.b, 2 * x.c⟩
  invFun x := ⟨x.a, 2 * x.b, 4 * x.c⟩
  left_inv x := by
    have h7 := zmod7_char
    apply F343.ext
    · rfl
    · dsimp only; linear_combination x.b * h7
    · dsimp only; linear_combination x.c * h7
  right_inv x := by
    have h7 := zmod7_char
    apply F343.ext
    · rfl
    · dsimp only; linear_combination x.b * h7
    · dsimp only; linear_combination x.c * h7
  map_mul' x y := by
    have h7 := zmod7_char
    apply F343.ext
    · simp only [mul_a]
      linear_combination -(2 * (x.b * y.c + x.c * y.b)) * h7
    · simp only [mul_b]; ring
    · simp only [mul_c]
      linear_combination -(2 * x.b * y.b) * h7
  map_add' x y := by apply F343.ext <;> simp <;> ring
  commutes' c := by apply F343.ext <;> simp [Algebra.algebraMap, ofZMod7]

theorem eq_poly_gen (x : F343) :
    x = algebraMap (ZMod 7) F343 x.a + algebraMap (ZMod 7) F343 x.b * ⟨0, 1, 0⟩ +
      algebraMap (ZMod 7) F343 x.c * (⟨0, 1, 0⟩ : F343) ^ 2 := by
  have hsq : (⟨0, 1, 0⟩ : F343) ^ 2 = ⟨0, 0, 1⟩ := by decide
  rw [hsq]
  apply F343.ext <;> simp [Algebra.algebraMap, ofZMod7]

theorem pow_seven_eq_frob (x : F343) : x ^ 7 = frob x := by
  have hchar : (7 : F343) = 0 := by decide
  have hadd7 : ∀ u v : F343, (u + v) ^ 7 = u ^ 7 + v ^ 7 := fun u v => by
    have h := add_pow u v 7
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h
    norm_num [Nat.choose] at h
    rw [h]
    linear_combination (u ^ 6 * v + 3 * u ^ 5 * v ^ 2 + 5 * u ^ 4 * v ^ 3 +
      5 * u ^ 3 * v ^ 4 + 3 * u ^ 2 * v ^ 5 + u * v ^ 6) * hchar
  have hz7 : ∀ c : ZMod 7, c ^ 7 = c := by decide
  have ha7 : ∀ c : ZMod 7, (algebraMap (ZMod 7) F343 c) ^ 7 = algebraMap (ZMod 7) F343 c := fun c => by
    rw [← map_pow, hz7 c]
  have ht7 : (⟨0, 1, 0⟩ : F343) ^ 7 = frob ⟨0, 1, 0⟩ := by decide
  conv_lhs => rw [eq_poly_gen x]
  rw [hadd7, hadd7, mul_pow, mul_pow, ha7, ha7, ha7,
    ← pow_mul, mul_comm 2 7, pow_mul, ht7]
  conv_rhs => rw [eq_poly_gen x]
  simp only [map_add, map_mul, map_pow, AlgEquiv.commutes]

theorem pow_343_eq_self (x : F343) : x ^ 343 = x := by
  have h1 : x ^ 343 = ((x ^ 7) ^ 7) ^ 7 := by ring
  rw [h1, pow_seven_eq_frob, pow_seven_eq_frob, pow_seven_eq_frob]
  have h7 := zmod7_char
  apply F343.ext
  · rfl
  · change 4 * (4 * (4 * x.b)) = x.b; linear_combination 9 * x.b * h7
  · change 2 * (2 * (2 * x.c)) = x.c; linear_combination x.c * h7

theorem algEquiv_eq_frob_pow (σ : F343 ≃ₐ[ZMod 7] F343) :
    σ = AlgEquiv.refl ∨ σ = frob ∨ σ = frob.trans frob := by
  have hcub : σ ⟨0, 1, 0⟩ ^ 3 - 2 = 0 := by
    rw [← map_pow, ← map_ofNat σ 2, ← map_sub]
    have h0 : (⟨0, 1, 0⟩ : F343) ^ 3 - 2 = 0 := by decide
    rw [h0, map_zero]
  have hroots : ∀ z : F343, z ^ 3 - 2 = 0 →
      z = ⟨0, 1, 0⟩ ∨ z = ⟨0, 4, 0⟩ ∨ z = ⟨0, 2, 0⟩ := by decide +kernel
  have hf1 : frob ⟨0, 1, 0⟩ = ⟨0, 4, 0⟩ := by decide
  have hf2 : (frob.trans frob) ⟨0, 1, 0⟩ = ⟨0, 2, 0⟩ := by decide
  rcases hroots (σ ⟨0, 1, 0⟩) hcub with h0 | h1 | h2
  · left
    apply AlgEquiv.ext; intro x
    conv_lhs => rw [eq_poly_gen x]
    rw [map_add, map_add, map_mul, map_mul, map_pow,
      AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes, h0]
    exact (eq_poly_gen x).symm
  · right; left
    apply AlgEquiv.ext; intro x
    conv_lhs => rw [eq_poly_gen x]
    rw [map_add, map_add, map_mul, map_mul, map_pow,
      AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes, h1, ← hf1,
      ← AlgEquiv.commutes frob x.a, ← AlgEquiv.commutes frob x.b, ← AlgEquiv.commutes frob x.c,
      ← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add, ← eq_poly_gen x]
  · right; right
    apply AlgEquiv.ext; intro x
    conv_lhs => rw [eq_poly_gen x]
    rw [map_add, map_add, map_mul, map_mul, map_pow,
      AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes, h2, ← hf2,
      ← AlgEquiv.commutes (frob.trans frob) x.a, ← AlgEquiv.commutes (frob.trans frob) x.b,
      ← AlgEquiv.commutes (frob.trans frob) x.c,
      ← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add, ← eq_poly_gen x]

theorem card_algEquiv_F343 : Fintype.card (F343 ≃ₐ[ZMod 7] F343) = 3 := by
  classical
  have huniv : (Finset.univ : Finset (F343 ≃ₐ[ZMod 7] F343)) =
      {AlgEquiv.refl, frob, frob.trans frob} := by
    ext σ; simp [algEquiv_eq_frob_pow σ]
  have h01 : (AlgEquiv.refl : F343 ≃ₐ[ZMod 7] F343) ≠ frob := fun h =>
    absurd (congrArg (fun e : F343 ≃ₐ[ZMod 7] F343 => e ⟨0, 1, 0⟩) h) (by decide)
  have h02 : (AlgEquiv.refl : F343 ≃ₐ[ZMod 7] F343) ≠ frob.trans frob := fun h =>
    absurd (congrArg (fun e : F343 ≃ₐ[ZMod 7] F343 => e ⟨0, 1, 0⟩) h) (by decide)
  have h12 : frob ≠ frob.trans frob := fun h =>
    absurd (congrArg (fun e : F343 ≃ₐ[ZMod 7] F343 => e ⟨0, 1, 0⟩) h) (by decide)
  rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_pair h12]

end F343

/-! ## Section 5: Exact Affine Point Counts on `Q_f(X, Y, 1) = 0` -/

theorem affCount_ZMod3 :
    (Finset.univ.filter fun p : ZMod 3 × ZMod 3 => qfPoly p.1 p.2 1 = 0).card = 3 := by
  decide +kernel

theorem affCount_F9 :
    (Finset.univ.filter fun p : F9 × F9 => qfPoly p.1 p.2 1 = 0).card = 19 := by
  decide +kernel

theorem affCount_F27 :
    (Finset.univ.filter fun p : F27 × F27 => qfPoly p.1 p.2 1 = 0).card = 18 := by
  decide +kernel

theorem affCount_ZMod7 :
    (Finset.univ.filter fun p : ZMod 7 × ZMod 7 => qfPoly p.1 p.2 1 = 0).card = 8 := by
  decide +kernel

private lemma affCount_eq_sum_y {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    (Finset.univ.filter fun p : K × K => qfPoly p.1 p.2 1 = 0).card =
    ∑ y : K, (Finset.univ.filter fun x : K => qfPoly x y 1 = 0).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_nbij (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sigma] at hp ⊢
    exact hp
  · intro p1 _ p2 _ h
    exact Prod.ext (congrArg Sigma.snd h) (congrArg Sigma.fst h)
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
      true_and] at hs
    exact ⟨(s.2, s.1), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩), rfl⟩

private lemma affCount_fiber_ringEquiv {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (σ : K ≃+* K) (y : K) :
    (Finset.univ.filter fun x : K => qfPoly x (σ y) 1 = 0).card =
    (Finset.univ.filter fun x : K => qfPoly x y 1 = 0).card := by
  refine Finset.card_nbij σ.symm ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have h1 := congrArg σ.symm hx
    simp only [qfPoly, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero,
      RingEquiv.symm_apply_apply] at h1
    exact h1
  · intro x1 _ x2 _ h; exact σ.symm.injective h
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨σ x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
      σ.symm_apply_apply x⟩
    have h1 := congrArg σ hx
    simp only [qfPoly, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero] at h1
    exact h1

theorem affCount_F49 :
    (Finset.univ.filter fun p : Stage3.F49 × Stage3.F49 => qfPoly p.1 p.2 1 = 0).card = 72 := by
  rw [affCount_eq_sum_y]
  let cnt : Stage3.F49 → ℕ := fun y =>
    (Finset.univ.filter fun x : Stage3.F49 => qfPoly x y 1 = 0).card
  change ∑ y : Stage3.F49, cnt y = 72
  have hfrob_cnt : ∀ y : Stage3.F49, cnt (frobF49 y) = cnt y := fun y =>
    affCount_fiber_ringEquiv frobF49.toRingEquiv y
  let S0 : Finset Stage3.F49 := Finset.univ.filter fun y => y.b = 0
  let S1 : Finset Stage3.F49 := Finset.univ.filter fun y => y.b = 1 ∨ y.b = 2 ∨ y.b = 3
  let S2 : Finset Stage3.F49 := S1.image frobF49
  have hpart : (Finset.univ : Finset Stage3.F49) = S0 ∪ (S1 ∪ S2) := by decide +kernel
  have hd0 : Disjoint S0 (S1 ∪ S2) := by decide +kernel
  have hd12 : Disjoint S1 S2 := by decide +kernel
  have hsum2 : ∑ y ∈ S2, cnt y = ∑ y ∈ S1, cnt y := by
    rw [show S2 = S1.image frobF49 from rfl,
      Finset.sum_image (fun a _ b _ h => frobF49.injective h)]
    exact Finset.sum_congr rfl fun y _ => hfrob_cnt y
  rw [hpart, Finset.sum_union hd0, Finset.sum_union hd12, hsum2]
  have hS0 : ∑ y ∈ S0, cnt y = 14 := by decide +kernel
  have hS1 : ∑ y ∈ S1, cnt y = 29 := by decide +kernel
  rw [hS0, hS1]
  norm_num

/-! ### Certified `F343` Affine Point Count (`302`, total projective `305`) -/

private abbrev Poly3 := F343 × F343 × F343

private def poly3Eval (u : Poly3) (x : F343) : F343 :=
  u.1 + u.2.1 * x + u.2.2 * x ^ 2

/-- Multiplication modulo `X³ + c2 X² + c1 X + c0` in `F343[X]`. -/
private def poly3Mul (c0 c1 c2 : F343) (u v : Poly3) : Poly3 :=
  let d0 := u.1 * v.1
  let d1 := u.1 * v.2.1 + u.2.1 * v.1
  let d2 := u.1 * v.2.2 + u.2.1 * v.2.1 + u.2.2 * v.1
  let d3 := u.2.1 * v.2.2 + u.2.2 * v.2.1
  let d4 := u.2.2 * v.2.2
  -- First reduce `d4 X⁴` using `X⁴ = -(c2 X³ + c1 X² + c0 X)`, giving new `X³` coeff `e3 = d3 - d4 * c2`
  let e3 := d3 - d4 * c2
  (d0 - e3 * c0, d1 - d4 * c0 - e3 * c1, d2 - d4 * c1 - e3 * c2)

private lemma poly3Mul_eval (c0 c1 c2 : F343) (u v : Poly3) (x : F343)
    (hx : x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = 0) :
    poly3Eval (poly3Mul c0 c1 c2 u v) x = poly3Eval u x * poly3Eval v x := by
  unfold poly3Eval poly3Mul
  dsimp only
  linear_combination -(u.2.2 * v.2.2 * x + (u.2.1 * v.2.2 + u.2.2 * v.2.1 - u.2.2 * v.2.2 * c2)) * hx

/-- Binary exponentiation modulo `X³ + c2 X² + c1 X + c0`. -/
private def poly3Pow (c0 c1 c2 : F343) : ℕ → Poly3 → Poly3
  | 0, _ => (1, 0, 0)
  | n + 1, u =>
    if 2 * ((n + 1) / 2) == n + 1 then
      let h := poly3Pow c0 c1 c2 ((n + 1) / 2) u
      poly3Mul c0 c1 c2 h h
    else
      poly3Mul c0 c1 c2 u (poly3Pow c0 c1 c2 n u)

private lemma poly3Pow_eval (c0 c1 c2 : F343) (u : Poly3) (x : F343)
    (hx : x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = 0) :
    ∀ n : ℕ, poly3Eval (poly3Pow c0 c1 c2 n u) x = (poly3Eval u x) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [poly3Pow, poly3Eval]
    | m + 1 =>
      rw [poly3Pow]
      by_cases hev : (2 * ((m + 1) / 2) == m + 1) = true
      · simp only [hev, ↓reduceIte]
        have heq : 2 * ((m + 1) / 2) = m + 1 := by simpa using hev
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by omega)
        have hdiv : (m + 1) / 2 + (m + 1) / 2 = m + 1 := by omega
        rw [poly3Mul_eval c0 c1 c2 _ _ x hx, ih _ hlt, ← pow_add, hdiv]
      · simp only [hev, Bool.false_eq_true, ↓reduceIte]
        rw [poly3Mul_eval c0 c1 c2 _ _ x hx, ih m (by omega), pow_succ']

/-- Certificate for the exact root set in `F343` of the cubic `Q_f(X, y, 1)`. -/
private inductive F343Cert where
  | zero (b0 b1 b2 : F343)
  | one (r1 : F343)
  | two (r1 r2 : F343)
  | three (r1 r2 r3 : F343)
  deriving DecidableEq

private def F343Cert.count : F343Cert → ℕ
  | .zero _ _ _ => 0
  | .one _ => 1
  | .two _ _ => 2
  | .three _ _ _ => 3

private def f343CubicCoeffs (y : F343) : F343 × F343 × F343 :=
  (y ^ 2 - 3 * y + 1, y ^ 3 + 2 * y + 1, -y ^ 2 - 3)

private lemma qfPoly_eq_cubic (x y : F343) :
    let (c0, c1, c2) := f343CubicCoeffs y
    qfPoly x y 1 = x ^ 3 + c2 * x ^ 2 + c1 * x + c0 := by
  dsimp only [f343CubicCoeffs, qfPoly]; ring

private def f343PowNat (u : F343) : ℕ → F343
  | 0 => 1
  | n + 1 =>
    if 2 * ((n + 1) / 2) == n + 1 then
      let h := f343PowNat u ((n + 1) / 2)
      h * h
    else
      u * f343PowNat u n

private lemma f343PowNat_eq (u : F343) : ∀ n : ℕ, f343PowNat u n = u ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [f343PowNat]
    | m + 1 =>
      rw [f343PowNat]
      by_cases hev : (2 * ((m + 1) / 2) == m + 1) = true
      · simp only [hev, ↓reduceIte]
        have heq : 2 * ((m + 1) / 2) = m + 1 := by simpa using hev
        have hdiv : (m + 1) / 2 + (m + 1) / 2 = m + 1 := by omega
        rw [ih _ (Nat.div_lt_self (by omega) (by omega)), ← pow_add, hdiv]
      · simp only [hev, Bool.false_eq_true, ↓reduceIte]
        rw [ih m (by omega), pow_succ']

private def F343Cert.check (y : F343) : F343Cert → Bool
  | .zero b0 b1 b2 =>
    let (c0, c1, c2) := f343CubicCoeffs y
    let R := poly3Pow c0 c1 c2 343 (0, 1, 0)
    let RmX : Poly3 := (R.1, R.2.1 - 1, R.2.2)
    decide (poly3Mul c0 c1 c2 RmX (b0, b1, b2) = (1, 0, 0))
  | .one r1 =>
    let (c0, c1, c2) := f343CubicCoeffs y
    let u := c2 + r1
    let v := c1 + r1 * u
    decide (c0 + r1 * v = 0 ∧ f343PowNat (u * u - 4 * v) 171 = -1)
  | .two r1 r2 =>
    let (c0, c1, c2) := f343CubicCoeffs y
    decide (r1 ≠ r2 ∧ c2 = -(r1 + r1 + r2) ∧ c1 = r1 * r1 + r1 * r2 + r1 * r2 ∧
      c0 = -(r1 * r1 * r2))
  | .three r1 r2 r3 =>
    let (c0, c1, c2) := f343CubicCoeffs y
    decide (r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ c2 = -(r1 + r2 + r3) ∧
      c1 = r1 * r2 + r1 * r3 + r2 * r3 ∧ c0 = -(r1 * r2 * r3))

private lemma f343_not_sq_of_pow171_eq_neg_one {d : F343} (hd : d ^ 171 = -1) (z : F343) :
    z ^ 2 ≠ d := by
  intro hsq
  have hz0 : z ≠ 0 := by
    rintro rfl
    have hd0 : d = 0 := by simpa using hsq.symm
    rw [hd0, zero_pow (by omega)] at hd
    exact absurd hd (by decide)
  have h342 : z ^ 342 = 1 := by
    have hmul : z * z ^ 342 = z * 1 := by
      calc z * z ^ 342 = z ^ 343 := by ring
        _ = z := F343.pow_343_eq_self z
        _ = z * 1 := (mul_one z).symm
    exact mul_left_cancel₀ hz0 hmul
  have h1 : d ^ 171 = 1 := by
    rw [← hsq, ← pow_mul]
    exact h342
  rw [hd] at h1
  exact absurd h1 (by decide)

private lemma f343Cert_sound (y : F343) (cert : F343Cert) (h : cert.check y = true) :
    (Finset.univ.filter fun x : F343 => qfPoly x y 1 = 0).card = cert.count := by
  set c := f343CubicCoeffs y with hc_def
  cases cert with
  | zero b0 b1 b2 =>
    have hmul : poly3Mul c.1 c.2.1 c.2.2
        ((poly3Pow c.1 c.2.1 c.2.2 343 (0, 1, 0)).1,
         (poly3Pow c.1 c.2.1 c.2.2 343 (0, 1, 0)).2.1 - 1,
         (poly3Pow c.1 c.2.1 c.2.2 343 (0, 1, 0)).2.2) (b0, b1, b2) = (1, 0, 0) := by
      simpa [F343Cert.check, ← hc_def] using h
    have hempty : (Finset.univ.filter fun x : F343 => qfPoly x y 1 = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      have hcub : x ^ 3 + c.2.2 * x ^ 2 + c.2.1 * x + c.1 = 0 := by
        simpa [hc_def, f343CubicCoeffs] using (qfPoly_eq_cubic x y).symm.trans hx
      have hR : poly3Eval (poly3Pow c.1 c.2.1 c.2.2 343 (0, 1, 0)) x = x := by
        rw [poly3Pow_eval _ _ _ _ x hcub]
        have hev : poly3Eval (0, 1, 0) x = x := by simp [poly3Eval]
        rw [hev, F343.pow_343_eq_self]
      have hRmX : poly3Eval ((poly3Pow c.1 c.2.1 c.2.2 343 (0, 1, 0)).1,
          (poly3Pow c.1 c.2.1 c.2.2 343 (0, 1, 0)).2.1 - 1,
          (poly3Pow c.1 c.2.1 c.2.2 343 (0, 1, 0)).2.2) x = 0 := by
        unfold poly3Eval at hR ⊢
        linear_combination hR
      have h10 := congrArg (fun p => poly3Eval p x) hmul
      rw [poly3Mul_eval _ _ _ _ _ x hcub, hRmX, zero_mul] at h10
      have hone : poly3Eval (1, 0, 0) x = 1 := by simp [poly3Eval]
      rw [hone] at h10
      exact zero_ne_one h10
    rw [hempty, Finset.card_empty]; rfl
  | one r1 =>
    have hchk : c.1 + r1 * (c.2.1 + r1 * (c.2.2 + r1)) = 0 ∧
        f343PowNat ((c.2.2 + r1) * (c.2.2 + r1) - 4 * (c.2.1 + r1 * (c.2.2 + r1))) 171 = -1 := by
      simpa [F343Cert.check, ← hc_def] using h
    let u := c.2.2 + r1
    let v := c.2.1 + r1 * u
    have hd171 : (u * u - 4 * v) ^ 171 = -1 := by
      rw [← f343PowNat_eq]; exact hchk.2
    have hset : (Finset.univ.filter fun x : F343 => qfPoly x y 1 = 0) = {r1} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hfac : qfPoly x y 1 = (x - r1) * (x ^ 2 + u * x + v) := by
        have hq : qfPoly x y 1 = x ^ 3 + c.2.2 * x ^ 2 + c.2.1 * x + c.1 := qfPoly_eq_cubic x y
        rw [hq]
        linear_combination hchk.1
      rw [hfac, mul_eq_zero]
      constructor
      · rintro (h1 | h2)
        · exact sub_eq_zero.mp h1
        · exfalso
          have hsq : (2 * x + u) ^ 2 = u * u - 4 * v := by linear_combination 4 * h2
          exact f343_not_sq_of_pow171_eq_neg_one hd171 (2 * x + u) hsq
      · rintro rfl; left; ring
    rw [hset, Finset.card_singleton]; rfl
  | two r1 r2 =>
    have hchk : r1 ≠ r2 ∧ c.2.2 = -(r1 + r1 + r2) ∧ c.2.1 = r1 * r1 + r1 * r2 + r1 * r2 ∧
        c.1 = -(r1 * r1 * r2) := by
      simpa [F343Cert.check, ← hc_def] using h
    have hset : (Finset.univ.filter fun x : F343 => qfPoly x y 1 = 0) = {r1, r2} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have hfac : qfPoly x y 1 = (x - r1) ^ 2 * (x - r2) := by
        have hq : qfPoly x y 1 = x ^ 3 + c.2.2 * x ^ 2 + c.2.1 * x + c.1 := qfPoly_eq_cubic x y
        rw [hq, hchk.2.1, hchk.2.2.1, hchk.2.2.2]; ring
      rw [hfac, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero]
    rw [hset, Finset.card_pair hchk.1]; rfl
  | three r1 r2 r3 =>
    have hchk : r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ c.2.2 = -(r1 + r2 + r3) ∧
        c.2.1 = r1 * r2 + r1 * r3 + r2 * r3 ∧ c.1 = -(r1 * r2 * r3) := by
      simpa [F343Cert.check, ← hc_def] using h
    have hset : (Finset.univ.filter fun x : F343 => qfPoly x y 1 = 0) = {r1, r2, r3} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      have hfac : qfPoly x y 1 = (x - r1) * ((x - r2) * (x - r3)) := by
        have hq : qfPoly x y 1 = x ^ 3 + c.2.2 * x ^ 2 + c.2.1 * x + c.1 := qfPoly_eq_cubic x y
        rw [hq, hchk.2.2.2.1, hchk.2.2.2.2.1, hchk.2.2.2.2.2]; ring
      rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
    rw [hset, Finset.card_insert_of_notMem (by simp [hchk.1, hchk.2.1]),
      Finset.card_pair hchk.2.2.1]; rfl

private def f343OrbitCerts : List (F343 × F343Cert) :=
[
  (⟨0, 0, 0⟩, .three ⟨1, 0, 0⟩ ⟨4, 0, 0⟩ ⟨5, 0, 0⟩),
  (⟨1, 0, 0⟩, .one ⟨1, 0, 0⟩),
  (⟨2, 0, 0⟩, .one ⟨5, 0, 0⟩),
  (⟨3, 0, 0⟩, .three ⟨4, 3, 0⟩ ⟨4, 5, 0⟩ ⟨4, 6, 0⟩),
  (⟨4, 0, 0⟩, .three ⟨4, 1, 4⟩ ⟨4, 2, 2⟩ ⟨4, 4, 1⟩),
  (⟨5, 0, 0⟩, .one ⟨6, 0, 0⟩),
  (⟨6, 0, 0⟩, .two ⟨1, 0, 0⟩ ⟨2, 0, 0⟩),
  (⟨0, 1, 0⟩, .zero ⟨5, 6, 5⟩ ⟨4, 5, 0⟩ ⟨0, 4, 3⟩),
  (⟨0, 1, 1⟩, .zero ⟨0, 3, 6⟩ ⟨3, 5, 6⟩ ⟨3, 5, 2⟩),
  (⟨0, 1, 2⟩, .zero ⟨1, 0, 3⟩ ⟨3, 0, 2⟩ ⟨1, 3, 3⟩),
  (⟨0, 1, 3⟩, .zero ⟨4, 2, 1⟩ ⟨5, 5, 2⟩ ⟨0, 2, 0⟩),
  (⟨0, 1, 4⟩, .zero ⟨0, 2, 6⟩ ⟨3, 4, 5⟩ ⟨0, 5, 0⟩),
  (⟨0, 1, 5⟩, .three ⟨0, 3, 5⟩ ⟨3, 4, 1⟩ ⟨6, 1, 2⟩),
  (⟨0, 1, 6⟩, .one ⟨1, 3, 5⟩),
  (⟨0, 3, 0⟩, .one ⟨5, 4, 0⟩),
  (⟨0, 3, 1⟩, .one ⟨3, 2, 4⟩),
  (⟨0, 3, 2⟩, .three ⟨3, 5, 4⟩ ⟨4, 5, 5⟩ ⟨6, 5, 0⟩),
  (⟨0, 3, 3⟩, .zero ⟨4, 4, 5⟩ ⟨0, 5, 0⟩ ⟨3, 6, 3⟩),
  (⟨0, 3, 4⟩, .zero ⟨5, 6, 0⟩ ⟨0, 1, 2⟩ ⟨3, 4, 4⟩),
  (⟨0, 3, 5⟩, .zero ⟨3, 3, 2⟩ ⟨6, 6, 2⟩ ⟨3, 2, 1⟩),
  (⟨0, 3, 6⟩, .one ⟨2, 2, 6⟩),
  (⟨1, 1, 0⟩, .one ⟨0, 1, 2⟩),
  (⟨1, 1, 1⟩, .one ⟨5, 4, 4⟩),
  (⟨1, 1, 2⟩, .one ⟨5, 5, 0⟩),
  (⟨1, 1, 3⟩, .one ⟨0, 0, 5⟩),
  (⟨1, 1, 4⟩, .zero ⟨3, 4, 5⟩ ⟨6, 1, 0⟩ ⟨0, 4, 6⟩),
  (⟨1, 1, 5⟩, .one ⟨1, 3, 0⟩),
  (⟨1, 1, 6⟩, .one ⟨6, 1, 4⟩),
  (⟨1, 3, 0⟩, .zero ⟨5, 0, 4⟩ ⟨5, 0, 4⟩ ⟨6, 2, 2⟩),
  (⟨1, 3, 1⟩, .one ⟨0, 0, 5⟩),
  (⟨1, 3, 2⟩, .zero ⟨4, 4, 1⟩ ⟨0, 2, 2⟩ ⟨0, 1, 6⟩),
  (⟨1, 3, 3⟩, .three ⟨3, 4, 2⟩ ⟨4, 3, 6⟩ ⟨5, 3, 0⟩),
  (⟨1, 3, 4⟩, .zero ⟨0, 2, 2⟩ ⟨2, 1, 0⟩ ⟨2, 3, 3⟩),
  (⟨1, 3, 5⟩, .one ⟨0, 1, 3⟩),
  (⟨1, 3, 6⟩, .zero ⟨0, 2, 6⟩ ⟨3, 3, 5⟩ ⟨0, 3, 0⟩),
  (⟨2, 1, 0⟩, .one ⟨6, 3, 1⟩),
  (⟨2, 1, 1⟩, .zero ⟨0, 0, 3⟩ ⟨2, 3, 6⟩ ⟨1, 6, 1⟩),
  (⟨2, 1, 2⟩, .zero ⟨1, 4, 2⟩ ⟨6, 5, 4⟩ ⟨3, 2, 0⟩),
  (⟨2, 1, 3⟩, .one ⟨5, 2, 4⟩),
  (⟨2, 1, 4⟩, .one ⟨5, 5, 5⟩),
  (⟨2, 1, 5⟩, .zero ⟨2, 4, 0⟩ ⟨6, 4, 0⟩ ⟨3, 6, 0⟩),
  (⟨2, 1, 6⟩, .zero ⟨1, 4, 1⟩ ⟨5, 6, 3⟩ ⟨0, 0, 6⟩),
  (⟨2, 3, 0⟩, .one ⟨4, 0, 5⟩),
  (⟨2, 3, 1⟩, .zero ⟨5, 4, 5⟩ ⟨2, 2, 5⟩ ⟨6, 3, 1⟩),
  (⟨2, 3, 2⟩, .one ⟨1, 5, 0⟩),
  (⟨2, 3, 3⟩, .zero ⟨5, 2, 2⟩ ⟨3, 5, 5⟩ ⟨0, 6, 2⟩),
  (⟨2, 3, 4⟩, .one ⟨1, 0, 4⟩),
  (⟨2, 3, 5⟩, .three ⟨2, 3, 0⟩ ⟨3, 2, 4⟩ ⟨6, 1, 4⟩),
  (⟨2, 3, 6⟩, .one ⟨3, 6, 3⟩),
  (⟨3, 1, 0⟩, .one ⟨5, 5, 1⟩),
  (⟨3, 1, 1⟩, .one ⟨3, 5, 6⟩),
  (⟨3, 1, 2⟩, .zero ⟨4, 5, 2⟩ ⟨5, 0, 3⟩ ⟨0, 3, 4⟩),
  (⟨3, 1, 3⟩, .zero ⟨3, 2, 2⟩ ⟨3, 3, 0⟩ ⟨6, 5, 5⟩),
  (⟨3, 1, 4⟩, .one ⟨5, 5, 6⟩),
  (⟨3, 1, 5⟩, .one ⟨2, 3, 3⟩),
  (⟨3, 1, 6⟩, .one ⟨0, 6, 6⟩),
  (⟨3, 3, 0⟩, .one ⟨1, 0, 3⟩),
  (⟨3, 3, 1⟩, .zero ⟨2, 4, 2⟩ ⟨0, 1, 0⟩ ⟨4, 1, 1⟩),
  (⟨3, 3, 2⟩, .one ⟨2, 2, 4⟩),
  (⟨3, 3, 3⟩, .three ⟨1, 1, 1⟩ ⟨2, 6, 3⟩ ⟨3, 1, 2⟩),
  (⟨3, 3, 4⟩, .three ⟨1, 3, 2⟩ ⟨4, 1, 2⟩ ⟨6, 4, 1⟩),
  (⟨3, 3, 5⟩, .zero ⟨3, 5, 5⟩ ⟨2, 6, 4⟩ ⟨6, 4, 4⟩),
  (⟨3, 3, 6⟩, .one ⟨1, 5, 1⟩),
  (⟨4, 1, 0⟩, .zero ⟨2, 5, 2⟩ ⟨1, 4, 1⟩ ⟨6, 3, 3⟩),
  (⟨4, 1, 1⟩, .one ⟨5, 4, 5⟩),
  (⟨4, 1, 2⟩, .one ⟨3, 0, 0⟩),
  (⟨4, 1, 3⟩, .zero ⟨2, 2, 3⟩ ⟨5, 6, 3⟩ ⟨0, 4, 4⟩),
  (⟨4, 1, 4⟩, .three ⟨3, 0, 4⟩ ⟨5, 2, 5⟩ ⟨6, 3, 3⟩),
  (⟨4, 1, 5⟩, .one ⟨1, 0, 5⟩),
  (⟨4, 1, 6⟩, .zero ⟨2, 5, 5⟩ ⟨1, 4, 6⟩ ⟨3, 5, 4⟩),
  (⟨4, 3, 0⟩, .three ⟨0, 1, 2⟩ ⟨2, 2, 5⟩ ⟨3, 0, 2⟩),
  (⟨4, 3, 1⟩, .zero ⟨0, 1, 0⟩ ⟨1, 6, 6⟩ ⟨6, 2, 3⟩),
  (⟨4, 3, 2⟩, .one ⟨4, 3, 5⟩),
  (⟨4, 3, 3⟩, .zero ⟨0, 4, 1⟩ ⟨1, 1, 5⟩ ⟨3, 3, 6⟩),
  (⟨4, 3, 4⟩, .zero ⟨5, 3, 5⟩ ⟨5, 5, 3⟩ ⟨1, 0, 2⟩),
  (⟨4, 3, 5⟩, .three ⟨1, 2, 0⟩ ⟨4, 4, 0⟩ ⟨4, 5, 0⟩),
  (⟨4, 3, 6⟩, .one ⟨5, 4, 1⟩),
  (⟨5, 1, 0⟩, .one ⟨1, 4, 1⟩),
  (⟨5, 1, 1⟩, .zero ⟨1, 3, 5⟩ ⟨1, 6, 4⟩ ⟨4, 4, 6⟩),
  (⟨5, 1, 2⟩, .one ⟨2, 3, 5⟩),
  (⟨5, 1, 3⟩, .one ⟨3, 5, 3⟩),
  (⟨5, 1, 4⟩, .one ⟨0, 1, 3⟩),
  (⟨5, 1, 5⟩, .zero ⟨6, 2, 1⟩ ⟨6, 3, 3⟩ ⟨0, 0, 2⟩),
  (⟨5, 1, 6⟩, .zero ⟨5, 4, 6⟩ ⟨2, 3, 4⟩ ⟨2, 6, 1⟩),
  (⟨5, 3, 0⟩, .one ⟨6, 5, 5⟩),
  (⟨5, 3, 1⟩, .one ⟨4, 1, 2⟩),
  (⟨5, 3, 2⟩, .one ⟨4, 2, 1⟩),
  (⟨5, 3, 3⟩, .one ⟨0, 4, 6⟩),
  (⟨5, 3, 4⟩, .one ⟨0, 0, 6⟩),
  (⟨5, 3, 5⟩, .three ⟨0, 2, 1⟩ ⟨1, 4, 4⟩ ⟨3, 4, 5⟩),
  (⟨5, 3, 6⟩, .one ⟨0, 4, 3⟩),
  (⟨6, 1, 0⟩, .one ⟨0, 6, 6⟩),
  (⟨6, 1, 1⟩, .one ⟨3, 0, 1⟩),
  (⟨6, 1, 2⟩, .zero ⟨5, 3, 5⟩ ⟨5, 4, 2⟩ ⟨5, 1, 1⟩),
  (⟨6, 1, 3⟩, .one ⟨0, 5, 1⟩),
  (⟨6, 1, 4⟩, .zero ⟨3, 3, 3⟩ ⟨5, 1, 5⟩ ⟨6, 3, 2⟩),
  (⟨6, 1, 5⟩, .one ⟨0, 4, 0⟩),
  (⟨6, 1, 6⟩, .one ⟨0, 0, 1⟩),
  (⟨6, 3, 0⟩, .zero ⟨0, 4, 5⟩ ⟨5, 1, 6⟩ ⟨1, 2, 5⟩),
  (⟨6, 3, 1⟩, .one ⟨6, 6, 6⟩),
  (⟨6, 3, 2⟩, .one ⟨2, 5, 1⟩),
  (⟨6, 3, 3⟩, .one ⟨2, 1, 6⟩),
  (⟨6, 3, 4⟩, .zero ⟨4, 6, 0⟩ ⟨2, 4, 6⟩ ⟨6, 1, 1⟩),
  (⟨6, 3, 5⟩, .one ⟨1, 0, 6⟩),
  (⟨6, 3, 6⟩, .one ⟨4, 5, 0⟩),
  (⟨0, 0, 1⟩, .three ⟨5, 0, 2⟩ ⟨6, 0, 5⟩ ⟨6, 2, 0⟩),
  (⟨0, 0, 3⟩, .one ⟨4, 6, 4⟩),
  (⟨1, 0, 1⟩, .one ⟨4, 5, 5⟩),
  (⟨1, 0, 3⟩, .one ⟨6, 0, 1⟩),
  (⟨2, 0, 1⟩, .one ⟨1, 5, 5⟩),
  (⟨2, 0, 3⟩, .one ⟨5, 6, 0⟩),
  (⟨3, 0, 1⟩, .zero ⟨4, 6, 1⟩ ⟨5, 5, 2⟩ ⟨3, 6, 1⟩),
  (⟨3, 0, 3⟩, .one ⟨2, 0, 3⟩),
  (⟨4, 0, 1⟩, .one ⟨6, 2, 5⟩),
  (⟨4, 0, 3⟩, .one ⟨0, 5, 4⟩),
  (⟨5, 0, 1⟩, .one ⟨4, 5, 1⟩),
  (⟨5, 0, 3⟩, .zero ⟨0, 0, 1⟩ ⟨2, 4, 6⟩ ⟨2, 2, 3⟩),
  (⟨6, 0, 1⟩, .one ⟨3, 5, 0⟩),
  (⟨6, 0, 3⟩, .one ⟨1, 3, 0⟩)
]

private lemma f343OrbitCerts_all_check :
    f343OrbitCerts.all (fun p => p.2.check p.1) = true := by
  decide +kernel

private def f343OrbitWeight (y : F343) : ℕ :=
  if y.b = 0 ∧ y.c = 0 then 1 else 3

private lemma f343OrbitCerts_weighted_sum :
    (f343OrbitCerts.map (fun p => f343OrbitWeight p.1 * p.2.count)).sum = 302 := by
  decide +kernel

private def f343OrbList (y : F343) : List F343 :=
  if y.b = 0 ∧ y.c = 0 then [y] else [y, F343.frob y, F343.frob (F343.frob y)]

private def f343AllYs : List F343 :=
  (f343OrbitCerts.map fun p => f343OrbList p.1).flatten

private lemma f343AllYs_nodup : f343AllYs.Nodup := by decide +kernel

private lemma f343AllYs_length : f343AllYs.length = 343 := by decide +kernel

private lemma sum_flatten_orb_eq (cnt : F343 → ℕ)
    (hfrob : ∀ y : F343, cnt (F343.frob y) = cnt y)
    (hsound : ∀ (y : F343) (c : F343Cert), c.check y = true → cnt y = c.count) :
    ∀ (L : List (F343 × F343Cert)),
      (∀ p ∈ L, p.2.check p.1 = true) →
      (((L.map fun p => f343OrbList p.1).flatten).map cnt).sum =
        (L.map fun p => f343OrbitWeight p.1 * p.2.count).sum := by
  intro L hL
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.sum_cons]
    rw [ih (fun p hp => hL p (List.mem_cons_of_mem hd hp))]
    have hhd : cnt hd.1 = hd.2.count := hsound hd.1 hd.2 (hL hd List.mem_cons_self)
    have hstep : ((f343OrbList hd.1).map cnt).sum = f343OrbitWeight hd.1 * hd.2.count := by
      dsimp only [f343OrbList, f343OrbitWeight]
      split_ifs
      · simp [hhd]
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hfrob, hhd]; ring
    rw [hstep]

theorem affCount_F343 :
    (Finset.univ.filter fun p : F343 × F343 => qfPoly p.1 p.2 1 = 0).card = 302 := by
  rw [affCount_eq_sum_y]
  let cnt : F343 → ℕ := fun y => (Finset.univ.filter fun x : F343 => qfPoly x y 1 = 0).card
  change ∑ y : F343, cnt y = 302
  have hall_finset : f343AllYs.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup f343AllYs_nodup, f343AllYs_length, F343.card_F343]
  rw [← hall_finset, List.sum_toFinset cnt f343AllYs_nodup]
  rw [show f343AllYs = (f343OrbitCerts.map fun p => f343OrbList p.1).flatten from rfl,
    sum_flatten_orb_eq cnt (fun y => affCount_fiber_ringEquiv F343.frob.toRingEquiv y)
      f343Cert_sound f343OrbitCerts
      (fun p hp => List.all_eq_true.mp f343OrbitCerts_all_check p hp),
    f343OrbitCerts_weighted_sum]

end Stage2
end BdmtvSplitCartan13

end MergedPart0

section MergedPart1

/-!
# Exact Jacobian Cardinalities & Group Exponents over `𝔽₃` and `𝔽₇`

Proves the exact cardinality of `Pic0 F` for `Q_f` over a finite field `F` with `(13 : F) ≠ 0`
via elementary fiber counting on the canonical surjection `Eff3 F → Pic0 F`:

  `#Pic0(F) + q · a₁ = (a₁ + 2).choose 3 + a₁ · a₂ + a₃`,

where `q = #F` and `a_d = #{v : Place F | placeDeg v = d}`.

Combined with the prime-degree place-counting relation `ℓ · a_ℓ + N₁ = N_ℓ` and the
certified point counts from `Stage2.FiniteFieldsCounts`, we deduce:
- Over `𝔽₃`: `N₁ = 6`, `N₂ = 22` (`a₂ = 8`), `N₃ = 21` (`a₃ = 5`),
  hence `Fintype.card (Pic0 (ZMod 3)) = 91` and **`∀ x : Pic0 (ZMod 3), (91 : ℤ) • x = 0`**.
- Over `𝔽₇`: `N₁ = 11`, `N₂ = 75` (`a₂ = 32`), `N₃ = 305` (`a₃ = 98`),
  hence `Fintype.card (Pic0 (ZMod 7)) = 659` and **`∀ x : Pic0 (ZMod 7), (659 : ℤ) • x = 0`**.
-/

namespace BdmtvSplitCartan13
namespace Stage2

/-! ## Section 1: Exact Cardinality of `QfPoint K` and `PlaceDeg F d` -/

/-- The affine chart `{ (a, b) ∈ K × K | Q_f(a, b, 1) = 0 }`. -/
abbrev AffPt (K : Type*) [Field K] := { p : K × K // qfPoly p.1 p.2 1 = 0 }

/-- Places of `Q_f / F` of exact degree `d`. -/
abbrev PlaceDeg (F : Type*) [Field F] (d : ℕ) := { v : Place F // placeDeg v = d }

private def infPlaceToQfPoint (K : Type*) [Field K] : InfPlace → QfPoint K
  | .P0 => P0_pt K
  | .P1 => P1_pt K
  | .P2 => P2_pt K

private lemma ptPlace_infPlaceToQfPoint (K : Type*) [Field K] (p : InfPlace) :
    ptPlace (infPlaceToQfPoint K p) = Place.inf p := by
  cases p
  · exact ptPlace_P0 K
  · exact ptPlace_P1 K
  · exact ptPlace_P2 K

private def qfPointFromSum (K : Type*) [Field K] : InfPlace ⊕ AffPt K → QfPoint K
  | Sum.inl p => infPlaceToQfPoint K p
  | Sum.inr q => mkAffPt q.1.1 q.1.2 q.2

private lemma qfPointFromSum_bijective (K : Type*) [Field K] :
    Function.Bijective (qfPointFromSum K) := by
  constructor
  · intro x y hxy
    cases x with
    | inl p1 =>
      cases y with
      | inl p2 =>
        have h := congrArg ptPlace hxy
        simp only [qfPointFromSum, ptPlace_infPlaceToQfPoint] at h
        exact congrArg Sum.inl (Sum.inr.inj h)
      | inr q2 =>
        have h := congrArg ptPlace hxy
        simp only [qfPointFromSum, ptPlace_infPlaceToQfPoint, ptPlace_mkAffPt] at h
        exact absurd h (by simp)
    | inr q1 =>
      cases y with
      | inl p2 =>
        have h := congrArg ptPlace hxy
        simp only [qfPointFromSum, ptPlace_infPlaceToQfPoint, ptPlace_mkAffPt] at h
        exact absurd h (by simp)
      | inr q2 =>
        simp only [qfPointFromSum, mkAffPt, mkPt_eq_iff] at hxy
        rcases hxy with ⟨u, _, hx, hy, hz⟩
        have hu1 : u = 1 := by linear_combination -hz
        subst hu1
        simp only [one_mul] at hx hy
        exact congrArg Sum.inr (Subtype.ext (Prod.ext hx hy))
  · intro P
    induction P using Quotient.inductionOn with
    | h t =>
      by_cases hz : t.z = 0
      · have hxy : t.x ≠ 0 ∨ t.y ≠ 0 := by
          rcases t.hne with hx | hy | hzt
          · exact Or.inl hx
          · exact Or.inr hy
          · exact absurd hz hzt
        have hQ0 : qfPoly t.x t.y 0 = 0 := by simpa [hz] using t.hQ
        rcases (qfPoly_z_eq_zero_iff hxy).mp hQ0 with h0 | h1 | h2
        · refine ⟨Sum.inl .P0, Quotient.sound ?_⟩
          change ProjEq 1 0 0 t.x t.y t.z; rw [hz]; exact projEq_symm h0
        · refine ⟨Sum.inl .P1, Quotient.sound ?_⟩
          change ProjEq 0 1 0 t.x t.y t.z; rw [hz]; exact projEq_symm h1
        · refine ⟨Sum.inl .P2, Quotient.sound ?_⟩
          change ProjEq 1 1 0 t.x t.y t.z; rw [hz]; exact projEq_symm h2
      · have hQ1 : qfPoly (t.z⁻¹ * t.x) (t.z⁻¹ * t.y) 1 = 0 := by
          have h1 : t.z⁻¹ * t.z = 1 := inv_mul_cancel₀ hz
          rw [← h1, qfPoly_homog, t.hQ, mul_zero]
        refine ⟨Sum.inr ⟨(t.z⁻¹ * t.x, t.z⁻¹ * t.y), hQ1⟩, ?_⟩
        exact Quotient.sound ⟨t.z⁻¹, inv_ne_zero hz, rfl, rfl, (inv_mul_cancel₀ hz).symm⟩

/-- Bijection between `InfPlace ⊕ AffPt K` and `QfPoint K`. -/
noncomputable def qfPointEquiv (K : Type*) [Field K] : InfPlace ⊕ AffPt K ≃ QfPoint K :=
  Equiv.ofBijective (qfPointFromSum K) (qfPointFromSum_bijective K)

/-- `QfPoint K` is finite whenever `K` is finite. -/
noncomputable instance instFintypeQfPoint (K : Type*) [Field K] [Fintype K] :
    Fintype (QfPoint K) := by
  classical
  exact Fintype.ofEquiv (InfPlace ⊕ AffPt K) (qfPointEquiv K)

theorem card_qfPoint_eq_aff_add_three (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Fintype.card (QfPoint K) =
      (Finset.univ.filter fun p : K × K => qfPoly p.1 p.2 1 = 0).card + 3 := by
  let _ : Fintype (AffPt K) := Subtype.fintype (fun p : K × K => qfPoly p.1 p.2 1 = 0)
  have h1 : Fintype.card (QfPoint K) = Fintype.card (InfPlace ⊕ AffPt K) :=
    Fintype.card_congr (qfPointEquiv K).symm
  rw [h1, Fintype.card_sum]
  have hinf : Fintype.card InfPlace = 3 := rfl
  have haff : Fintype.card (AffPt K) =
      (Finset.univ.filter fun p : K × K => qfPoly p.1 p.2 1 = 0).card :=
    Fintype.card_subtype (fun p : K × K => qfPoly p.1 p.2 1 = 0)
  rw [hinf, haff, Nat.add_comm]

theorem card_qfPoint_eq_of_affCount {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {P : K × K → Prop} [DecidablePred P]
    (hiff : ∀ p : K × K, qfPoly p.1 p.2 1 = 0 ↔ P p)
    {n : ℕ} (hcard : (Finset.univ.filter P).card = n) :
    Fintype.card (QfPoint K) = n + 3 := by
  rw [card_qfPoint_eq_aff_add_three K, ← hcard]
  exact congrArg (· + 3) (congrArg Finset.card (Finset.filter_congr fun p _ => hiff p))

/-- Bijection `QfPoint F ≃ PlaceDeg F 1`. -/
noncomputable def qfPointEquivPlaceDegOne (F : Type*) [Field F] :
    QfPoint F ≃ PlaceDeg F 1 :=
  Equiv.ofBijective (fun P => ⟨ptPlace P, placeDeg_ptPlace P⟩)
    ⟨fun _ _ h => ptPlace_injective F (congrArg Subtype.val h),
     fun ⟨v, hv⟩ => by
       obtain ⟨P, hP⟩ := exists_ptPlace_of_placeDeg_eq_one hv
       exact ⟨P, Subtype.ext hP⟩⟩

noncomputable instance instFintypePlaceDegOne (F : Type*) [Field F] [Fintype F] :
    Fintype (PlaceDeg F 1) :=
  Fintype.ofEquiv (QfPoint F) (qfPointEquivPlaceDegOne F)

theorem card_placeDeg_one (F : Type*) [Field F] [Fintype F] :
    Fintype.card (PlaceDeg F 1) = Fintype.card (QfPoint F) :=
  Fintype.card_congr (qfPointEquivPlaceDegOne F).symm

/-! ## Section 2: Counting Prime-Degree Places via Finite Field Extensions -/

/-- Evaluation `F`-algebra homomorphism `QfAffRing F →ₐ[F] L` at an affine `L`-point `(x, y)`. -/
noncomputable def evAffL {F L : Type*} [Field F] [Field L] [Algebra F L]
    (x y : L) (hQ : qfPoly x y 1 = 0) : QfAffRing F →ₐ[F] L where
  toRingHom :=
    AdjoinRoot.lift (Polynomial.aeval y).toRingHom x (by
      unfold qfPolyY
      rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_add,
        Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_sub, map_mul,
        map_pow, map_neg, Polynomial.aeval_X, map_one, map_ofNat]
      unfold qfPoly at hQ
      linear_combination hQ)
  commutes' c := by
    change AdjoinRoot.lift (Polynomial.aeval y).toRingHom x _
      (AdjoinRoot.of (qfPolyY F) (Polynomial.C c)) = algebraMap F L c
    simp

theorem evAffL_affX {F L : Type*} [Field F] [Field L] [Algebra F L]
    (x y : L) (hQ : qfPoly x y 1 = 0) : evAffL x y hQ (affX F) = x := by
  simp [evAffL, affX]

theorem evAffL_affY {F L : Type*} [Field F] [Field L] [Algebra F L]
    (x y : L) (hQ : qfPoly x y 1 = 0) : evAffL x y hQ (affY F) = y := by
  simp [evAffL, affY]

theorem algHom_qfAffRing_ext {F L : Type*} [Field F] [Field L] [Algebra F L]
    (f g : QfAffRing F →ₐ[F] L)
    (hx : f (affX F) = g (affX F)) (hy : f (affY F) = g (affY F)) : f = g := by
  have hof : ∀ q : Polynomial F, f (AdjoinRoot.of (qfPolyY F) q) = g (AdjoinRoot.of (qfPolyY F) q) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q1 q2 ih1 ih2 => simp only [map_add, ih1, ih2]
    | monomial m c =>
      have h1 : AdjoinRoot.of (qfPolyY F) (Polynomial.monomial m c) =
          algebraMap F (QfAffRing F) c * (affY F) ^ m := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [h1, map_mul, map_mul, map_pow, map_pow, AlgHom.commutes, AlgHom.commutes, hy]
  apply AlgHom.ext
  intro r
  induction r using AdjoinRoot.induction_on with
  | ih P =>
    induction P using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp only [map_add, ih1, ih2]
    | monomial n q =>
      have hmk : AdjoinRoot.mk (qfPolyY F) (Polynomial.monomial n q) =
          AdjoinRoot.of (qfPolyY F) q * (affX F) ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hmk, map_mul, map_mul, map_pow, map_pow, hx, hof q]

private noncomputable def subalgebraToIntermediateField {F L : Type*} [Field F] [Field L]
    [Fintype L] [Algebra F L] (S : Subalgebra F L) : IntermediateField F L where
  toSubalgebra := S
  inv_mem' a ha := by
    by_cases ha0 : a = 0
    · rw [ha0, inv_zero]; exact S.zero_mem
    · have hcard : 2 ≤ Fintype.card L := Fintype.one_lt_card
      have hpow : a ^ (Fintype.card L - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha0
      have hinv : a⁻¹ = a ^ (Fintype.card L - 2) := by
        apply mul_left_cancel₀ ha0
        rw [mul_inv_cancel₀ ha0, ← pow_succ', show Fintype.card L - 2 + 1 = Fintype.card L - 1 by
          omega, hpow]
      rw [hinv]
      exact S.pow_mem ha _

private lemma finrank_eq_of_card_eq_pow {p ℓ : ℕ} [Fact p.Prime] {L : Type*} [Field L]
    [Fintype L] [Algebra (ZMod p) L] (hcard : Fintype.card L = p ^ ℓ) :
    Module.finrank (ZMod p) L = ℓ := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1 : Fintype.card L = p ^ Module.finrank (ZMod p) L := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := L), ZMod.card]
  rw [hcard] at h1
  exact (Nat.pow_right_injective hp h1).symm

/-- For a prime `ℓ` and a degree-`ℓ` finite field extension `L / ZMod p` with
`|Aut_{ZMod p}(L)| = ℓ`, the places of degree `ℓ` on `Q_f / ZMod p` are finite and satisfy
`ℓ · a_ℓ + N₁ = N_ℓ`. -/
theorem card_places_prime_deg {p ℓ : ℕ} [Fact p.Prime] [Fact ((13 : ZMod p) ≠ 0)]
    (hℓ : Nat.Prime ℓ) (L : Type) [Field L] [Fintype L] [Algebra (ZMod p) L]
    (hcardL : Fintype.card L = p ^ ℓ)
    (hcardAut : Nat.card (L ≃ₐ[ZMod p] L) = ℓ) :
    ∃ (_ : Finite (PlaceDeg (ZMod p) ℓ)),
      letI := Fintype.ofFinite (PlaceDeg (ZMod p) ℓ)
      ℓ * Fintype.card (PlaceDeg (ZMod p) ℓ) + Fintype.card (QfPoint (ZMod p)) =
        Fintype.card (QfPoint L) := by
  classical
  have hfinL : Module.finrank (ZMod p) L = ℓ := finrank_eq_of_card_eq_pow hcardL
  have hℓ_gt1 : 1 < ℓ := hℓ.one_lt
  let IsOld : AffPt L → Prop := fun q =>
    ∃ a b : ZMod p, algebraMap (ZMod p) L a = q.1.1 ∧ algebraMap (ZMod p) L b = q.1.2
  let NewAff := { q : AffPt L // ¬ IsOld q }
  let OldAff := { q : AffPt L // IsOld q }
  -- Step 1: `card NewAff + card (AffPt (ZMod p)) = card (AffPt L)`.
  have hOldEquiv : AffPt (ZMod p) ≃ OldAff := by
    refine Equiv.ofBijective
      (fun q => ⟨⟨(algebraMap (ZMod p) L q.1.1, algebraMap (ZMod p) L q.1.2), by
        rw [← map_one (algebraMap (ZMod p) L), ← map_qfPoly, q.2, map_zero]⟩,
        ⟨q.1.1, q.1.2, rfl, rfl⟩⟩) ⟨?_, ?_⟩
    · intro q1 q2 h
      have h1 := congrArg (fun z : OldAff => z.1.1.1) h
      have h2 := congrArg (fun z : OldAff => z.1.1.2) h
      exact Subtype.ext (Prod.ext ((algebraMap (ZMod p) L).injective h1)
        ((algebraMap (ZMod p) L).injective h2))
    · rintro ⟨⟨⟨x, y⟩, hQ⟩, ⟨a, b, ha, hb⟩⟩
      dsimp only at ha hb
      have hQa : qfPoly a b 1 = 0 := by
        apply (algebraMap (ZMod p) L).injective
        rw [map_qfPoly, map_one, map_zero, ha, hb]
        exact hQ
      refine ⟨⟨(a, b), hQa⟩, Subtype.ext (Subtype.ext (Prod.ext ha hb))⟩
  have hNewOld : Fintype.card NewAff + Fintype.card (AffPt (ZMod p)) = Fintype.card (AffPt L) := by
    rw [Fintype.card_congr hOldEquiv]
    change Fintype.card { q : AffPt L // ¬ IsOld q } + Fintype.card { q : AffPt L // IsOld q } =
      Fintype.card (AffPt L)
    have hcomp := Fintype.card_subtype_compl (p := IsOld)
    have hle := Fintype.card_subtype_le IsOld
    omega
  -- Step 2: For any `q : NewAff`, `evAffL q` is surjective onto `L`!
  have hev_surj : ∀ q : NewAff, Function.Surjective (evAffL (F := ZMod p) q.1.1.1 q.1.1.2 q.1.2) := by
    intro q
    let ev := evAffL (F := ZMod p) q.1.1.1 q.1.1.2 q.1.2
    let E : IntermediateField (ZMod p) L := subalgebraToIntermediateField ev.range
    have hmul : Module.finrank (ZMod p) E * Module.finrank E L = ℓ := by
      rw [Module.finrank_mul_finrank (ZMod p) E L, hfinL]
    have hdvd : Module.finrank (ZMod p) E ∣ ℓ := ⟨Module.finrank E L, hmul.symm⟩
    rcases hℓ.eq_one_or_self_of_dvd _ hdvd with h1 | hEℓ
    · exfalso
      have hlin : Function.Bijective (Algebra.linearMap (ZMod p) E) := by
        have hinj : Function.Injective (Algebra.linearMap (ZMod p) E) :=
          (algebraMap (ZMod p) E).injective
        refine ⟨hinj, ?_⟩
        rw [← LinearMap.range_eq_top]
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, h1]
      have hxE : q.1.1.1 ∈ E := ⟨affX (ZMod p), evAffL_affX _ _ _⟩
      have hyE : q.1.1.2 ∈ E := ⟨affY (ZMod p), evAffL_affY _ _ _⟩
      obtain ⟨a, ha⟩ := hlin.2 ⟨q.1.1.1, hxE⟩
      obtain ⟨b, hb⟩ := hlin.2 ⟨q.1.1.2, hyE⟩
      exact q.2 ⟨a, b, congrArg Subtype.val ha, congrArg Subtype.val hb⟩
    · have htop : E.toSubmodule = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hfinL]; exact hEℓ)
      intro z
      have hz : z ∈ E.toSubmodule := htop ▸ Submodule.mem_top
      exact hz
  -- Step 3: Build the map `Φ : NewAff → PlaceDeg (ZMod p) ℓ` via `ker (evAffL q)`.
  have hne_bot_ker : ∀ q : NewAff,
      RingHom.ker (evAffL (F := ZMod p) q.1.1.1 q.1.1.2 q.1.2).toRingHom ≠ ⊥ := by
    intro q hbot
    let ev := evAffL (F := ZMod p) q.1.1.1 q.1.1.2 q.1.2
    have hsurj : Function.Surjective ev := hev_surj q
    have hinj : Function.Injective ev :=
      (RingHom.injective_iff_ker_eq_bot ev.toRingHom).mpr hbot
    apply qfAffRing_not_isField (ZMod p)
    refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
    have heva : ev a ≠ 0 := fun h0 => ha (hinj (by rw [h0, map_zero]))
    obtain ⟨b, hb⟩ := hsurj (ev a)⁻¹
    refine ⟨b, hinj ?_⟩
    rw [map_mul, hb, mul_inv_cancel₀ heva, map_one]
  let mkSpec : NewAff → IsDedekindDomain.HeightOneSpectrum (QfAffRing (ZMod p)) := fun q =>
    { asIdeal := RingHom.ker (evAffL (F := ZMod p) q.1.1.1 q.1.1.2 q.1.2).toRingHom
      isPrime := (RingHom.ker_isMaximal_of_surjective _ (hev_surj q)).isPrime
      ne_bot := hne_bot_ker q }
  let Φ : NewAff → PlaceDeg (ZMod p) ℓ := fun q =>
    ⟨Place.fin (mkSpec q), by
      change Module.finrank (ZMod p)
        (QfAffRing (ZMod p) ⧸ RingHom.ker (evAffL (F := ZMod p) q.1.1.1 q.1.1.2 q.1.2)) = ℓ
      let e := Ideal.quotientKerAlgEquivOfSurjective (hev_surj q)
      rw [e.toLinearEquiv.finrank_eq, hfinL]⟩
  -- Step 4: `Φ` is surjective (via `FiniteField.algEquivOfCardEq`)!
  have hΦ_surj : Function.Surjective Φ := by
    intro ⟨v, hv⟩
    cases v with
    | inr ip =>
      have h1 : placeDeg (Sum.inr ip : Place (ZMod p)) = 1 := rfl
      rw [h1] at hv
      omega
    | inl P =>
      have : P.asIdeal.IsMaximal := P.isMaximal
      let _ : Field (QfAffRing (ZMod p) ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
      have hfinK' : Module.finrank (ZMod p) (QfAffRing (ZMod p) ⧸ P.asIdeal) = ℓ := hv
      have : Module.Finite (ZMod p) (QfAffRing (ZMod p) ⧸ P.asIdeal) :=
        Module.finite_of_finrank_pos (by omega)
      have : Finite (QfAffRing (ZMod p) ⧸ P.asIdeal) := Module.finite_of_finite (ZMod p)
      let _ : Fintype (QfAffRing (ZMod p) ⧸ P.asIdeal) := Fintype.ofFinite _
      have hcardK' : Fintype.card (QfAffRing (ZMod p) ⧸ P.asIdeal) = Fintype.card L := by
        rw [Module.card_eq_pow_finrank (K := ZMod p) (V := QfAffRing (ZMod p) ⧸ P.asIdeal),
          ZMod.card, hfinK', hcardL]
      let e : (QfAffRing (ZMod p) ⧸ P.asIdeal) ≃ₐ[ZMod p] L :=
        FiniteField.algEquivOfCardEq p hcardK'
      let φ : QfAffRing (ZMod p) →ₐ[ZMod p] L :=
        e.toAlgHom.comp (Ideal.Quotient.mkₐ (ZMod p) P.asIdeal)
      have hφ_surj : Function.Surjective φ :=
        e.surjective.comp Ideal.Quotient.mk_surjective
      let x := φ (affX (ZMod p))
      let y := φ (affY (ZMod p))
      have hQxy : qfPoly x y 1 = 0 := by
        have h0 := congrArg φ.toRingHom (qfPoly_affX_affY (ZMod p))
        rw [map_qfPoly, map_one, map_zero] at h0
        exact h0
      have hφ_eq : φ = evAffL (F := ZMod p) x y hQxy :=
        algHom_qfAffRing_ext _ _ (evAffL_affX x y hQxy).symm (evAffL_affY x y hQxy).symm
      have hnotOld : ¬ IsOld ⟨(x, y), hQxy⟩ := by
        rintro ⟨a, b, ha, hb⟩
        have hQab : qfPoly a b 1 = 0 := by
          apply (algebraMap (ZMod p) L).injective
          rw [map_qfPoly, map_one, map_zero, ha, hb]; exact hQxy
        have hrange_le : φ.range ≤ ⊥ := by
          rintro z ⟨r, rfl⟩
          have hr_mem : φ r ∈ (⊥ : Subalgebra (ZMod p) L) := by
            rw [hφ_eq]
            have hcomp : evAffL (F := ZMod p) x y hQxy =
                (Algebra.ofId (ZMod p) L).comp (evAffPt a b hQab) := by
              apply algHom_qfAffRing_ext
              · simp [evAffL_affX, evAffPt_affX, ha]
              · simp [evAffL_affY, evAffPt_affY, hb]
            rw [hcomp]
            exact ⟨evAffPt a b hQab r, rfl⟩
          exact hr_mem
        have htop_le : (⊤ : Submodule (ZMod p) L) ≤ (⊥ : Subalgebra (ZMod p) L).toSubmodule := by
          intro z _
          obtain ⟨r, rfl⟩ := hφ_surj z
          exact hrange_le ⟨r, rfl⟩
        have hdim_le : Module.finrank (ZMod p) L ≤ 1 := by
          have h1 := Submodule.finrank_mono htop_le
          rw [finrank_top] at h1
          have h2 : Module.finrank (ZMod p) (⊥ : Subalgebra (ZMod p) L).toSubmodule = 1 := by
            have heq : (⊥ : Subalgebra (ZMod p) L).toSubmodule =
                LinearMap.range (Algebra.linearMap (ZMod p) L) := by
              ext z; simp [Algebra.mem_bot]
            rw [heq, LinearMap.finrank_range_of_inj (algebraMap (ZMod p) L).injective,
              Module.finrank_self]
          omega
        omega
      refine ⟨⟨⟨(x, y), hQxy⟩, hnotOld⟩, Subtype.ext ?_⟩
      change Place.fin (mkSpec _) = Place.fin P
      congr 1
      ext r
      change r ∈ RingHom.ker (evAffL (F := ZMod p) x y hQxy).toRingHom ↔ r ∈ P.asIdeal
      rw [← hφ_eq, RingHom.mem_ker]
      change e (Ideal.Quotient.mk P.asIdeal r) = 0 ↔ r ∈ P.asIdeal
      rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]
  -- Step 5: Every fiber of `Φ` is in bijection with `L ≃ₐ[ZMod p] L` (of card `ℓ`)!
  have hfiber_card : ∀ v : PlaceDeg (ZMod p) ℓ,
      (Finset.univ.filter fun q : NewAff => Φ q = v).card = ℓ := by
    intro v
    obtain ⟨q0, hq0⟩ := hΦ_surj v
    let ev0 := evAffL (F := ZMod p) q0.1.1.1 q0.1.1.2 q0.1.2
    have hev0_surj : Function.Surjective ev0 := hev_surj q0
    let e0 : (QfAffRing (ZMod p) ⧸ RingHom.ker ev0.toRingHom) ≃ₐ[ZMod p] L :=
      Ideal.quotientKerAlgEquivOfSurjective hev0_surj
    have hbij : ∃ f : (L ≃ₐ[ZMod p] L) → { q : NewAff // Φ q = v }, Function.Bijective f := by
      let toFib : (L ≃ₐ[ZMod p] L) → { q : NewAff // Φ q = v } := fun σ =>
        let x := σ q0.1.1.1
        let y := σ q0.1.1.2
        have hQ : qfPoly x y 1 = 0 := by
          have h1 := congrArg σ.toRingHom q0.1.2
          rw [map_qfPoly, map_one, map_zero] at h1
          exact h1
        have hnotOld : ¬ IsOld ⟨(x, y), hQ⟩ := by
          rintro ⟨a, b, ha, hb⟩
          refine q0.2 ⟨a, b, ?_, ?_⟩
          · apply σ.injective; rw [AlgEquiv.commutes]; exact ha
          · apply σ.injective; rw [AlgEquiv.commutes]; exact hb
        have hev_eq : evAffL (F := ZMod p) x y hQ = σ.toAlgHom.comp ev0 := by
          apply algHom_qfAffRing_ext
          · simp [evAffL_affX, ev0, x]
          · simp [evAffL_affY, ev0, y]
        ⟨⟨⟨(x, y), hQ⟩, hnotOld⟩, by
          rw [← hq0]
          apply Subtype.ext
          change Place.fin (mkSpec _) = Place.fin (mkSpec q0)
          congr 1
          ext r
          change r ∈ RingHom.ker (evAffL (F := ZMod p) x y hQ).toRingHom ↔
            r ∈ RingHom.ker ev0.toRingHom
          rw [hev_eq, RingHom.mem_ker, RingHom.mem_ker]
          change σ (ev0 r) = 0 ↔ ev0 r = 0
          exact map_eq_zero_iff σ σ.injective⟩
      refine ⟨toFib, ?_, ?_⟩
      · intro σ1 σ2 h
        have hx : σ1 q0.1.1.1 = σ2 q0.1.1.1 := congrArg (fun z => z.1.1.1.1) h
        have hy : σ1 q0.1.1.2 = σ2 q0.1.1.2 := congrArg (fun z => z.1.1.1.2) h
        have hcomp : σ1.toAlgHom.comp ev0 = σ2.toAlgHom.comp ev0 :=
          algHom_qfAffRing_ext _ _ (by simp [ev0, evAffL_affX, hx])
            (by simp [ev0, evAffL_affY, hy])
        apply AlgEquiv.ext
        intro z
        obtain ⟨r, rfl⟩ := hev0_surj z
        exact AlgHom.congr_fun hcomp r
      · rintro ⟨q, hqv⟩
        have hker : RingHom.ker (evAffL (F := ZMod p) q.1.1.1 q.1.1.2 q.1.2).toRingHom =
            RingHom.ker ev0.toRingHom := by
          have h1 : Φ q = Φ q0 := hqv.trans hq0.symm
          have h2 := congrArg Subtype.val h1
          have h3 := Sum.inl.inj h2
          exact congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h3
        let eq_q : (QfAffRing (ZMod p) ⧸ RingHom.ker ev0.toRingHom) ≃ₐ[ZMod p] L :=
          (Ideal.quotientEquivAlgOfEq (ZMod p) hker.symm).trans
            (Ideal.quotientKerAlgEquivOfSurjective (hev_surj q))
        let σ : L ≃ₐ[ZMod p] L := e0.symm.trans eq_q
        refine ⟨σ, Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext ?_ ?_)))⟩
        · change σ q0.1.1.1 = q.1.1.1
          have h1 : q0.1.1.1 = e0 (Ideal.Quotient.mk _ (affX (ZMod p))) :=
            (evAffL_affX q0.1.1.1 q0.1.1.2 q0.1.2).symm
          rw [h1]
          simp only [σ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
          exact evAffL_affX q.1.1.1 q.1.1.2 q.1.2
        · change σ q0.1.1.2 = q.1.1.2
          have h1 : q0.1.1.2 = e0 (Ideal.Quotient.mk _ (affY (ZMod p))) :=
            (evAffL_affY q0.1.1.1 q0.1.1.2 q0.1.2).symm
          rw [h1]
          simp only [σ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
          exact evAffL_affY q.1.1.1 q.1.1.2 q.1.2
    rcases hbij with ⟨f, hf⟩
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card,
      ← Nat.card_congr (Equiv.ofBijective f hf), hcardAut]
  -- Step 6: Conclude `Finite (PlaceDeg (ZMod p) ℓ)` and sum fibers!
  have hfin : Finite (PlaceDeg (ZMod p) ℓ) := Finite.of_surjective Φ hΦ_surj
  refine ⟨hfin, ?_⟩
  let _ : Fintype (PlaceDeg (ZMod p) ℓ) := Fintype.ofFinite (PlaceDeg (ZMod p) ℓ)
  have hcard_new : Fintype.card NewAff = ℓ * Fintype.card (PlaceDeg (ZMod p) ℓ) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Φ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    simp only [hfiber_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hqf_p : Fintype.card (QfPoint (ZMod p)) = Fintype.card (AffPt (ZMod p)) + 3 := by
    rw [Fintype.card_congr (qfPointEquiv (ZMod p)).symm, Fintype.card_sum]
    have hinf : Fintype.card InfPlace = 3 := rfl
    omega
  have hqf_L : Fintype.card (QfPoint L) = Fintype.card (AffPt L) + 3 := by
    rw [Fintype.card_congr (qfPointEquiv L).symm, Fintype.card_sum]
    have hinf : Fintype.card InfPlace = 3 := rfl
    omega
  omega

/-! ## Section 3: Exact Cardinality Formula for `Pic0 F` over Any Finite Field `F` -/

section CardFormula

open scoped Classical

/-- Effective degree-`3` divisors on `Q_f / F`. -/
abbrev Eff3 (F : Type*) [Field F] := { E : Div F // 0 ≤ E ∧ degDiv E = 3 }

private lemma degDiv_eq_one_iff_exists_single {F : Type*} [Field F] {E : Div F} (hE : 0 ≤ E) :
    degDiv E = 1 ↔ ∃ v : PlaceDeg F 1, E = Finsupp.single v.1 1 := by
  constructor
  · intro hdeg
    have hne : E ≠ 0 := by
      intro h0; rw [h0, map_zero] at hdeg; omega
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hEv_pos : 1 ≤ E v := by
      have h1 : 0 ≤ E v := hE v
      have h2 : E v ≠ 0 := Finsupp.mem_support_iff.mp hv
      omega
    have hdv_pos : 1 ≤ (placeDeg v : ℤ) := by exact_mod_cast placeDeg_pos v
    have hterm_le : (placeDeg v : ℤ) * E v ≤ degDiv E := by
      rw [degDiv_apply]
      exact Finset.single_le_sum (f := fun w => (placeDeg w : ℤ) * E w)
        (fun w _ => mul_nonneg (Nat.cast_nonneg _) (hE w)) hv
    have hdv1 : placeDeg v = 1 := by nlinarith
    have hEv1 : E v = 1 := by nlinarith
    have hsub_nn : 0 ≤ E - Finsupp.single v 1 := fun w => by
      simp only [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.zero_apply]
      have hEw : 0 ≤ E w := hE w
      split_ifs with hw
      · subst hw; omega
      · omega
    have hsub_deg : degDiv (E - Finsupp.single v 1) = 0 := by
      rw [map_sub, hdeg, degDiv_single, hdv1]; norm_num
    have hsub0 : E - Finsupp.single v 1 = 0 := degDiv_eq_zero_of_nonneg hsub_nn hsub_deg
    exact ⟨⟨v, hdv1⟩, sub_eq_zero.mp hsub0⟩
  · rintro ⟨⟨v, hv⟩, rfl⟩
    rw [degDiv_single, hv]; norm_num

private noncomputable def eff3FromSum (F : Type*) [Field F] :
    Sym (PlaceDeg F 1) 3 ⊕ (PlaceDeg F 1 × PlaceDeg F 2) ⊕ PlaceDeg F 3 → Eff3 F
  | Sum.inl s =>
    ⟨(s.val.map fun v => Finsupp.single v.1 (1 : ℤ)).sum,
      by
        have haux : ∀ m : Multiset (PlaceDeg F 1),
            0 ≤ (m.map fun v => Finsupp.single v.1 (1 : ℤ)).sum := fun m => by
          induction m using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            exact add_nonneg (fun w => by
              simp only [Finsupp.zero_apply, Finsupp.single_apply]; split_ifs <;> omega) ih
        exact haux s.val,
      by
        have haux : ∀ m : Multiset (PlaceDeg F 1),
            degDiv (m.map fun v => Finsupp.single v.1 (1 : ℤ)).sum = (m.card : ℤ) := fun m => by
          induction m using Multiset.induction_on with
          | empty => simp
          | cons a t ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons, map_add, degDiv_single, a.2,
              ih, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
            ring
        rw [haux s.val, s.2]; norm_num⟩
  | Sum.inr (Sum.inl p) =>
    ⟨Finsupp.single p.1.1 1 + Finsupp.single p.2.1 1,
      by
        exact add_nonneg
          (fun w => by simp only [Finsupp.zero_apply, Finsupp.single_apply]; split_ifs <;> omega)
          (fun w => by simp only [Finsupp.zero_apply, Finsupp.single_apply]; split_ifs <;> omega),
      by rw [map_add, degDiv_single, degDiv_single, p.1.2, p.2.2]; norm_num⟩
  | Sum.inr (Sum.inr v) =>
    ⟨Finsupp.single v.1 1,
      fun w => by simp only [Finsupp.zero_apply, Finsupp.single_apply]; split_ifs <;> omega,
      by rw [degDiv_single, v.2]; norm_num⟩

private lemma multiset_single_sum_apply {F : Type*} [Field F] (m : Multiset (PlaceDeg F 1))
    (w : Place F) :
    ((m.map fun v => Finsupp.single v.1 (1 : ℤ)).sum) w =
      if hw : placeDeg w = 1 then (m.count ⟨w, hw⟩ : ℤ) else 0 := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, ih, Finsupp.single_apply,
      Multiset.count_cons]
    by_cases hw : placeDeg w = 1
    · simp only [hw, ↓reduceDIte]
      by_cases haw : a.1 = w
      · have heq : (⟨w, hw⟩ : PlaceDeg F 1) = a := Subtype.ext haw.symm
        simp only [haw, heq, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      · have hne : (⟨w, hw⟩ : PlaceDeg F 1) ≠ a := fun h => haw (congrArg Subtype.val h).symm
        simp only [haw, hne, ↓reduceIte, add_zero, zero_add]
    · have haw : a.1 ≠ w := fun h => hw (h ▸ a.2)
      simp only [hw, haw, ↓reduceDIte, ↓reduceIte, add_zero]

private lemma eff3FromSum_bijective (F : Type*) [Field F] :
    Function.Bijective (eff3FromSum F) := by
  constructor
  · intro x y hxy
    have hval : (eff3FromSum F x).1 = (eff3FromSum F y).1 := congrArg Subtype.val hxy
    cases x with
    | inl s1 =>
      cases y with
      | inl s2 =>
        apply congrArg Sum.inl
        apply Subtype.ext
        apply Multiset.ext.mpr
        intro u
        have hw := congrFun (congrArg DFunLike.coe hval) u.1
        simp only [eff3FromSum, multiset_single_sum_apply, u.2, ↓reduceDIte] at hw
        exact_mod_cast hw
      | inr y2 =>
        cases y2 with
        | inl p2 =>
          have hw := congrFun (congrArg DFunLike.coe hval) p2.2.1
          simp only [eff3FromSum, multiset_single_sum_apply, p2.2.2,
            show ¬ (2 = 1) by omega, ↓reduceDIte, Finsupp.add_apply, Finsupp.single_apply] at hw
          have hne : p2.1.1 ≠ p2.2.1 := fun h => by
            have := p2.1.2; rw [h, p2.2.2] at this; omega
          simp [hne] at hw
        | inr v3 =>
          have hw := congrFun (congrArg DFunLike.coe hval) v3.1
          simp only [eff3FromSum, multiset_single_sum_apply, v3.2,
            show ¬ (3 = 1) by omega, ↓reduceDIte, Finsupp.single_apply, ↓reduceIte] at hw
          omega
    | inr x2 =>
      cases x2 with
      | inl p1 =>
        cases y with
        | inl s2 =>
          have hw := congrFun (congrArg DFunLike.coe hval) p1.2.1
          simp only [eff3FromSum, multiset_single_sum_apply, p1.2.2,
            show ¬ (2 = 1) by omega, ↓reduceDIte, Finsupp.add_apply, Finsupp.single_apply] at hw
          have hne : p1.1.1 ≠ p1.2.1 := fun h => by
            have := p1.1.2; rw [h, p1.2.2] at this; omega
          simp [hne] at hw
        | inr y2 =>
          cases y2 with
          | inl p2 =>
            have h2 : p1.2 = p2.2 := by
              have hw := congrFun (congrArg DFunLike.coe hval) p1.2.1
              simp only [eff3FromSum, Finsupp.add_apply, Finsupp.single_apply] at hw
              have hne1 : p1.1.1 ≠ p1.2.1 := fun h => by
                have := p1.1.2; rw [h, p1.2.2] at this; omega
              have hne2 : p2.1.1 ≠ p1.2.1 := fun h => by
                have := p2.1.2; rw [h, p1.2.2] at this; omega
              simp only [hne1, hne2, ↓reduceIte, zero_add] at hw
              by_contra hne
              have hne' : p2.2.1 ≠ p1.2.1 := fun h => hne (Subtype.ext h.symm)
              simp [hne'] at hw
            simp only [eff3FromSum] at hval
            rw [h2] at hval
            have h1 : Finsupp.single p1.1.1 (1 : ℤ) = Finsupp.single p2.1.1 1 := by
              exact add_right_cancel hval
            have hw1 := congrFun (congrArg DFunLike.coe h1) p1.1.1
            simp only [Finsupp.single_apply, ↓reduceIte] at hw1
            have hp1 : p1.1 = p2.1 := by
              by_contra hne
              have hne' : p2.1.1 ≠ p1.1.1 := fun h => hne (Subtype.ext h.symm)
              simp [hne'] at hw1
            exact congrArg (fun p => Sum.inr (Sum.inl p)) (Prod.ext hp1 h2)
          | inr v3 =>
            have hw := congrFun (congrArg DFunLike.coe hval) v3.1
            simp only [eff3FromSum, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at hw
            have hne1 : p1.1.1 ≠ v3.1 := fun h => by
              have := p1.1.2; rw [h, v3.2] at this; omega
            have hne2 : p1.2.1 ≠ v3.1 := fun h => by
              have := p1.2.2; rw [h, v3.2] at this; omega
            simp [hne1, hne2] at hw
      | inr v1 =>
        cases y with
        | inl s2 =>
          have hw := congrFun (congrArg DFunLike.coe hval) v1.1
          simp only [eff3FromSum, multiset_single_sum_apply, v1.2,
            show ¬ (3 = 1) by omega, ↓reduceDIte, Finsupp.single_apply, ↓reduceIte] at hw
          omega
        | inr y2 =>
          cases y2 with
          | inl p2 =>
            have hw := congrFun (congrArg DFunLike.coe hval) v1.1
            simp only [eff3FromSum, Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at hw
            have hne1 : p2.1.1 ≠ v1.1 := fun h => by
              have := p2.1.2; rw [h, v1.2] at this; omega
            have hne2 : p2.2.1 ≠ v1.1 := fun h => by
              have := p2.2.2; rw [h, v1.2] at this; omega
            simp [hne1, hne2] at hw
          | inr v2 =>
            have hw := congrFun (congrArg DFunLike.coe hval) v1.1
            simp only [eff3FromSum, Finsupp.single_apply, ↓reduceIte] at hw
            have hv : v1 = v2 := by
              by_contra hne
              have hne' : v2.1 ≠ v1.1 := fun h => hne (Subtype.ext h.symm)
              simp [hne'] at hw
            rw [hv]
  · rintro ⟨E, hE, hdeg⟩
    have hdeg_bound : ∀ v ∈ E.support, (placeDeg v : ℤ) * E v ≤ 3 := fun v hv => by
      rw [← hdeg, degDiv_apply]
      exact Finset.single_le_sum (f := fun w => (placeDeg w : ℤ) * E w)
        (fun w _ => mul_nonneg (Nat.cast_nonneg _) (hE w)) hv
    by_cases h3 : ∃ v ∈ E.support, placeDeg v = 3
    · rcases h3 with ⟨v, hv, hdv⟩
      have hEv_pos : 1 ≤ E v := by
        have h1 : 0 ≤ E v := hE v
        have h2 := Finsupp.mem_support_iff.mp hv
        omega
      have hEv_le := hdeg_bound v hv
      have hEv1 : E v = 1 := by nlinarith
      have hsub_nn : 0 ≤ E - Finsupp.single v 1 := fun w => by
        simp only [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.zero_apply]
        have hEw : 0 ≤ E w := hE w
        split_ifs with hw
        · subst hw; omega
        · omega
      have hsub_deg : degDiv (E - Finsupp.single v 1) = 0 := by
        rw [map_sub, hdeg, degDiv_single, hdv]; norm_num
      have hEq : E = Finsupp.single v 1 := sub_eq_zero.mp (degDiv_eq_zero_of_nonneg hsub_nn hsub_deg)
      exact ⟨Sum.inr (Sum.inr ⟨v, hdv⟩), Subtype.ext hEq.symm⟩
    · by_cases h2 : ∃ v ∈ E.support, placeDeg v = 2
      · rcases h2 with ⟨v, hv, hdv⟩
        have hEv_pos : 1 ≤ E v := by
          have h1 : 0 ≤ E v := hE v
          have h2' := Finsupp.mem_support_iff.mp hv
          omega
        have hEv_le := hdeg_bound v hv
        have hEv1 : E v = 1 := by nlinarith
        have hsub_nn : 0 ≤ E - Finsupp.single v 1 := fun w => by
          simp only [Finsupp.sub_apply, Finsupp.single_apply, Finsupp.zero_apply]
          have hEw : 0 ≤ E w := hE w
          split_ifs with hw
          · subst hw; omega
          · omega
        have hsub_deg : degDiv (E - Finsupp.single v 1) = 1 := by
          rw [map_sub, hdeg, degDiv_single, hdv]; norm_num
        obtain ⟨u, hu⟩ := (degDiv_eq_one_iff_exists_single hsub_nn).mp hsub_deg
        have hEq : E = Finsupp.single u.1 1 + Finsupp.single v 1 := by
          rw [← hu, sub_add_cancel]
        exact ⟨Sum.inr (Sum.inl (u, ⟨v, hdv⟩)), Subtype.ext hEq.symm⟩
      · have hall1 : ∀ v ∈ E.support, placeDeg v = 1 := fun v hv => by
          have hEv_pos : 1 ≤ E v := by
            have h1 : 0 ≤ E v := hE v
            have h2' := Finsupp.mem_support_iff.mp hv
            omega
          have hdv_pos : 1 ≤ placeDeg v := placeDeg_pos v
          have hle := hdeg_bound v hv
          have hne3 : placeDeg v ≠ 3 := fun h => h3 ⟨v, hv, h⟩
          have hne2 : placeDeg v ≠ 2 := fun h => h2 ⟨v, hv, h⟩
          have hdv_le3 : (placeDeg v : ℤ) ≤ 3 := by nlinarith
          omega
        classical
        let m : Multiset (PlaceDeg F 1) :=
          E.support.val.bind fun v =>
            if hv : placeDeg v = 1 then Multiset.replicate (E v).toNat ⟨v, hv⟩ else 0
        have hm_count : ∀ u : PlaceDeg F 1, (m.count u : ℤ) = E u.1 := fun u => by
          rw [Multiset.count_bind]
          change ((E.support.sum fun v =>
            (if hv : placeDeg v = 1 then Multiset.replicate (E v).toNat ⟨v, hv⟩ else 0).count u : ℕ) : ℤ) = E u.1
          by_cases hu : u.1 ∈ E.support
          · rw [Finset.sum_eq_single u.1]
            · simp only [u.2, ↓reduceDIte, Multiset.count_replicate_self]
              exact Int.toNat_of_nonneg (hE u.1)
            · intro v _ hvu
              split_ifs with hv
              · rw [Multiset.count_replicate, ite_eq_right (fun h => absurd (congrArg Subtype.val h) hvu)]
              · simp
            · intro hnot; exact absurd hu hnot
          · rw [Finset.sum_eq_zero]
            · simp [Finsupp.notMem_support_iff.mp hu]
            · intro v hv
              have hvu : v ≠ u.1 := fun h => hu (h ▸ hv)
              split_ifs with hv1
              · rw [Multiset.count_replicate, ite_eq_right (fun h => absurd (congrArg Subtype.val h) hvu)]
              · simp
        have hm_card : m.card = 3 := by
          have hcard : (m.card : ℤ) = degDiv E := by
            rw [degDiv_apply]
            have h1 : m.card = E.support.sum fun v => (E v).toNat := by
              simp only [m, Multiset.card_bind]
              have hsum_eq : (E.support.val.map (Multiset.card ∘ fun v : Place F =>
                  if hv : placeDeg v = 1 then Multiset.replicate (E v).toNat (⟨v, hv⟩ : PlaceDeg F 1)
                  else 0)).sum =
                  E.support.sum fun v =>
                    (if hv : placeDeg v = 1 then Multiset.replicate (E v).toNat (⟨v, hv⟩ : PlaceDeg F 1)
                    else 0).card := rfl
              rw [hsum_eq]
              refine Finset.sum_congr rfl fun v hv => ?_
              simp [hall1 v hv]
            rw [h1, Nat.cast_sum]
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [hall1 v hv, Nat.cast_one, one_mul, Int.toNat_of_nonneg (hE v)]
          omega
        refine ⟨Sum.inl ⟨m, hm_card⟩, Subtype.ext ?_⟩
        ext w
        simp only [eff3FromSum, multiset_single_sum_apply]
        split_ifs with hw
        · exact hm_count ⟨w, hw⟩
        · by_contra hne
          exact hw (hall1 w (Finsupp.mem_support_iff.mpr (Ne.symm hne)))

/-- Exact cardinality of effective degree-`3` divisors on `Q_f / F`. -/
theorem card_eff3 {F : Type*} [Field F] [Fintype (PlaceDeg F 1)] [Fintype (PlaceDeg F 2)]
    [Fintype (PlaceDeg F 3)] :
    letI : Fintype (Eff3 F) := Fintype.ofEquiv _ (Equiv.ofBijective _ (eff3FromSum_bijective F))
    Fintype.card (Eff3 F) =
      (Fintype.card (PlaceDeg F 1) + 2).choose 3 +
      Fintype.card (PlaceDeg F 1) * Fintype.card (PlaceDeg F 2) +
      Fintype.card (PlaceDeg F 3) := by
  classical
  let e := Equiv.ofBijective _ (eff3FromSum_bijective F)
  let _ : Fintype (Eff3 F) := Fintype.ofEquiv _ e
  rw [Fintype.card_congr e.symm, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
    Sym.card_sym_eq_multichoose, Nat.multichoose_eq]
  simp only [show ∀ n : ℕ, n + 3 - 1 = n + 2 by intro n; omega, Nat.add_assoc]

/-- Canonical map `Eff3 F → Pic0 F`, `E ↦ [E - 3 • P₀]`. -/
noncomputable def eff3ToPic0 {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (E : Eff3 F) : Pic0 F :=
  mkPic0 (E.1 - 3 • Finsupp.single (Place.inf .P0) 1) (by
    rw [map_sub, map_nsmul, degDiv_single, E.2.2]; simp [placeDeg])

/-- Special collinear Jacobian class `colClass P = [H_Z - P - 3 • P₀]`. -/
noncomputable def colClass {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (P : QfPoint F) : Pic0 F :=
  mkPic0 (H_Z F - Finsupp.single (ptPlace P) 1 - 3 • Finsupp.single (Place.inf .P0) 1) (by
    rw [map_sub, map_sub, degDiv_H_Z, degDiv_single, placeDeg_ptPlace, map_nsmul, degDiv_single]
    simp [placeDeg])

private lemma colClass_injective {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] :
    Function.Injective (colClass (F := F)) := by
  intro P Q hPQ
  apply jEmb_injective F
  apply Eq.symm
  rw [← sub_eq_zero]
  have h0 : colClass P - colClass Q = 0 := sub_eq_zero.mpr hPQ
  rw [colClass, colClass, ← mkPic0_sub] at h0
  rw [jEmb, jEmb, ← mkPic0_sub]
  have heq : (H_Z F - Finsupp.single (ptPlace P) (1 : ℤ) - 3 • Finsupp.single (Place.inf .P0) 1) -
      (H_Z F - Finsupp.single (ptPlace Q) 1 - 3 • Finsupp.single (Place.inf .P0) 1) =
      (Finsupp.single (ptPlace Q) 1 - Finsupp.single (Place.inf .P0) 1) -
      (Finsupp.single (ptPlace P) 1 - Finsupp.single (Place.inf .P0) 1) := by abel
  simpa only [heq] using h0

private lemma eff3ToPic0_surjective {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] :
    Function.Surjective (eff3ToPic0 (F := F)) := fun x => by
  obtain ⟨E, hE, hdeg, hx⟩ := exists_eff_deg3_rep x
  exact ⟨⟨E, hE, hdeg⟩, hx.symm⟩

private lemma eff3ToPic0_eq_colClass_of_line {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E : Eff3 F} {ℓ : V 1 F} (hℓ : ℓ ≠ 0) {P : QfPoint F}
    (hEq : E.1 + Finsupp.single (ptPlace P) 1 = divHom 1 ℓ hℓ) :
    eff3ToPic0 E = colClass P := by
  rw [eff3ToPic0, colClass, mkPic0_eq_iff]
  refine ⟨toFuncFieldUnit 1 ℓ hℓ, ?_⟩
  have hdiv : divHom 1 ℓ hℓ = divFuncRaw (toFuncFieldUnit 1 ℓ hℓ) + 1 • H_Z F := rfl
  have hEeq : E.1 = divFuncRaw (toFuncFieldUnit 1 ℓ hℓ) + H_Z F - Finsupp.single (ptPlace P) 1 := by
    have h1 : E.1 = divHom 1 ℓ hℓ - Finsupp.single (ptPlace P) 1 := eq_sub_of_add_eq hEq
    rw [h1, hdiv, one_smul]
  rw [hEeq]; abel

private lemma exists_line_not_mem_homSpace_one {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (P : QfPoint F) : homSpace 1 (Finsupp.single (ptPlace P) 1) ≠ ⊤ := by
  intro htop
  induction P using Quotient.inductionOn with
  | h t =>
    let x := t.x; let y := t.y; let z := t.z
    have hvan : ∀ ℓ : V 1 F, ℓ ≠ 0 → evalV 1 ℓ x y z = 0 := fun ℓ hℓ => by
      have hmem : ℓ ∈ homSpace 1 (Finsupp.single (ptPlace (Quotient.mk (projSetoid F) t)) 1) :=
        htop ▸ Submodule.mem_top
      have hle : Finsupp.single (ptPlace (Quotient.mk (projSetoid F) t)) 1 ≤ divHom 1 ℓ hℓ :=
        (mem_homSpace_iff.mp hmem) hℓ
      have hpos : 0 < divHom 1 ℓ hℓ (ptPlace (Quotient.mk (projSetoid F) t)) := by
        have h1 := hle (ptPlace (Quotient.mk (projSetoid F) t))
        simp only [Finsupp.single_apply, ↓reduceIte] at h1
        omega
      exact (divHom_ptPlace_pos_iff 1 ℓ hℓ t.x t.y t.z t.hne t.hQ).mp hpos
    have hmem_mon : ∀ a b c : ℕ, a + b + c = 1 →
        ∃ m : ReducedMon 1, m.1 = (a, b, c) := fun a b c hab =>
      ⟨⟨(a, b, c), ⟨hab, by omega⟩⟩, rfl⟩
    have hzero : ∀ a b c : ℕ, a + b + c = 1 → x ^ a * y ^ b * z ^ c = 0 := fun a b c hab => by
      obtain ⟨m, hm⟩ := hmem_mon a b c hab
      let ℓ : V 1 F := Pi.single m 1
      have hℓ : ℓ ≠ 0 := by
        intro h0
        have := congrFun h0 m
        simp [ℓ] at this
      have hev := hvan ℓ hℓ
      rw [evalV, Finset.sum_eq_single m] at hev
      · simp only [ℓ, Pi.single_eq_same, one_mul, hm] at hev
        exact hev
      · intro m' _ hne; simp [ℓ, hne]
      · intro hnot; exact absurd (Finset.mem_univ m) hnot
    rcases t.hne with hx | hy | hz
    · have := hzero 1 0 0 rfl; simp at this; exact hx this
    · have := hzero 0 1 0 rfl; simp at this; exact hy this
    · have := hzero 0 0 1 rfl; simp at this; exact hz this

private lemma finrank_homSpace_one_pt {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] (P : QfPoint F) :
    Module.finrank F (homSpace 1 (Finsupp.single (ptPlace P) 1)) = 2 := by
  have hP_nn : 0 ≤ Finsupp.single (ptPlace P) (1 : ℤ) := fun w => by
    simp only [Finsupp.zero_apply, Finsupp.single_apply]; split_ifs <;> omega
  have hge := finrank_homSpace_one_ge hP_nn
  rw [degDiv_single, placeDeg_ptPlace] at hge
  have hlt : Module.finrank F (homSpace 1 (Finsupp.single (ptPlace P) 1)) <
      Module.finrank F (V 1 F) :=
    Submodule.finrank_lt (exists_line_not_mem_homSpace_one P)
  have hV1 : Module.finrank F (V 1 F) = 3 := by
    rw [Module.finrank_pi, card_reducedMon 1, length_reducedMonList_1]
  omega

private lemma divHom_eq_iff_smul {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {d : ℕ} {u v : V d F} (hu : u ≠ 0) (hv : v ≠ 0) :
    divHom d u hu = divHom d v hv ↔ ∃ c : F, c ≠ 0 ∧ u = c • v := by
  constructor
  · intro heq
    let r : (QfFuncField F)ˣ := toFuncFieldUnit d u hu / toFuncFieldUnit d v hv
    have hr0 : divFuncRaw r = 0 := by
      have hdiv_u : divHom d u hu = divFuncRaw (toFuncFieldUnit d u hu) + d • H_Z F := rfl
      have hdiv_v : divHom d v hv = divFuncRaw (toFuncFieldUnit d v hv) + d • H_Z F := rfl
      have hsub : divFuncRaw (toFuncFieldUnit d u hu) = divFuncRaw (toFuncFieldUnit d v hv) := by
        apply add_right_cancel (b := d • H_Z F)
        rw [← hdiv_u, ← hdiv_v, heq]
      rw [show r = toFuncFieldUnit d u hu * (toFuncFieldUnit d v hv)⁻¹ from div_eq_mul_inv _ _,
        divFuncRaw_mul, divFuncRaw_inv, hsub, add_neg_cancel]
    have hr_mem : r.val ∈ rrSpace (0 : Div F) := by
      intro hne w
      have h1 : Units.mk0 r.val hne = r := by ext; rfl
      rw [h1]
      have hw := congrFun (congrArg DFunLike.coe hr0) w
      simp only [divFuncRaw_apply, Finsupp.zero_apply] at hw
      simp [hw]
    obtain ⟨c, hc⟩ := (mem_rrSpace_zero_iff r.val).mp hr_mem
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [map_zero] at hc; exact r.ne_zero hc.symm
    refine ⟨c, hc0, ?_⟩
    apply toFuncField_injective d
    rw [LinearMap.map_smul, Algebra.smul_def]
    have hrv : r.val * toFuncField d v = toFuncField d u := by
      change ((toFuncFieldUnit d u hu : QfFuncField F) / (toFuncFieldUnit d v hv : QfFuncField F)) *
        (toFuncFieldUnit d v hv : QfFuncField F) = (toFuncFieldUnit d u hu : QfFuncField F)
      exact div_mul_cancel₀ _ (toFuncFieldUnit d v hv).ne_zero
    rw [hc, hrv]
  · rintro ⟨c, hc0, rfl⟩
    exact divHom_smul d hc0 hv

private lemma card_fiber_colClass {F : Type*} [Field F] [Fintype F] [Fact ((13 : F) ≠ 0)]
    [Fintype (Eff3 F)] (P : QfPoint F) :
    (Finset.univ.filter fun E : Eff3 F => eff3ToPic0 E = colClass P).card =
      Fintype.card F + 1 := by
  let WP := homSpace 1 (Finsupp.single (ptPlace P) 1)
  let b : Module.Basis (Fin 2) F WP :=
    Module.finBasisOfFinrankEq F WP (finrank_homSpace_one_pt P)
  have hb_ne : ∀ w : WP, w ≠ 0 → (w : V 1 F) ≠ 0 := fun w hw h0 => hw (Subtype.ext h0)
  let mkEff : (w : WP) → ((w : V 1 F) ≠ 0) → Eff3 F := fun w hw =>
    ⟨divHom 1 (w : V 1 F) hw - Finsupp.single (ptPlace P) 1,
      sub_nonneg.mpr ((mem_homSpace_iff.mp w.2) hw),
      by rw [map_sub, degDiv_divHom, degDiv_single, placeDeg_ptPlace]; norm_num⟩
  have hmk_col : ∀ (w : WP) (hw : (w : V 1 F) ≠ 0), eff3ToPic0 (mkEff w hw) = colClass P :=
    fun w hw => eff3ToPic0_eq_colClass_of_line hw (sub_add_cancel _ _)
  have hb1_ne : ((b 1 : WP) : V 1 F) ≠ 0 := hb_ne _ (b.ne_zero 1)
  have hbt_ne : ∀ t : F, ((b 0 + t • b 1 : WP) : V 1 F) ≠ 0 := fun t => by
    apply hb_ne
    intro h0
    have hcoord := congrArg (fun u : WP => b.repr u 0) h0
    simp [map_add, map_smul, b.repr_self] at hcoord
  let lineMap : Option F → { E : Eff3 F // eff3ToPic0 E = colClass P }
    | none => ⟨mkEff (b 1) hb1_ne, hmk_col (b 1) hb1_ne⟩
    | some t => ⟨mkEff (b 0 + t • b 1) (hbt_ne t), hmk_col (b 0 + t • b 1) (hbt_ne t)⟩
  have hline_bij : Function.Bijective lineMap := by
    constructor
    · intro o1 o2 h
      have hval : (lineMap o1).1.1 = (lineMap o2).1.1 := congrArg (fun z => z.1.1) h
      cases o1 with
      | none =>
        cases o2 with
        | none => rfl
        | some t2 =>
          exfalso
          have hdiv : divHom 1 ((b 1 : WP) : V 1 F) hb1_ne =
              divHom 1 ((b 0 + t2 • b 1 : WP) : V 1 F) (hbt_ne t2) := sub_left_inj.mp hval
          obtain ⟨c, hc0, hsmul⟩ := (divHom_eq_iff_smul hb1_ne (hbt_ne t2)).mp hdiv
          have hWP : b 1 = c • (b 0 + t2 • b 1) := Subtype.ext hsmul
          have hcoord := congrArg (fun u : WP => b.repr u 0) hWP
          simp [map_add, map_smul, b.repr_self] at hcoord
          exact hc0 hcoord.symm
      | some t1 =>
        cases o2 with
        | none =>
          exfalso
          have hdiv : divHom 1 ((b 0 + t1 • b 1 : WP) : V 1 F) (hbt_ne t1) =
              divHom 1 ((b 1 : WP) : V 1 F) hb1_ne := sub_left_inj.mp hval
          obtain ⟨c, _, hsmul⟩ := (divHom_eq_iff_smul (hbt_ne t1) hb1_ne).mp hdiv
          have hWP : b 0 + t1 • b 1 = c • b 1 := Subtype.ext hsmul
          have hcoord := congrArg (fun u : WP => b.repr u 0) hWP
          simp [map_add, map_smul, b.repr_self] at hcoord
        | some t2 =>
          congr 1
          have hdiv : divHom 1 ((b 0 + t1 • b 1 : WP) : V 1 F) (hbt_ne t1) =
              divHom 1 ((b 0 + t2 • b 1 : WP) : V 1 F) (hbt_ne t2) := sub_left_inj.mp hval
          obtain ⟨c, _, hsmul⟩ := (divHom_eq_iff_smul (hbt_ne t1) (hbt_ne t2)).mp hdiv
          have hWP : b 0 + t1 • b 1 = c • (b 0 + t2 • b 1) := Subtype.ext hsmul
          have hc0 := congrArg (fun u : WP => b.repr u 0) hWP
          have hc1 := congrArg (fun u : WP => b.repr u 1) hWP
          simp [map_add, map_smul, b.repr_self] at hc0 hc1
          rw [← hc0, one_mul] at hc1
          exact hc1
    · rintro ⟨E, hEcol⟩
      have hsub0 : mkPic0 (E.1 - (H_Z F - Finsupp.single (ptPlace P) 1)) (by
          rw [map_sub, map_sub, E.2.2, degDiv_H_Z, degDiv_single, placeDeg_ptPlace]; norm_num) = 0 := by
        have h1 : eff3ToPic0 E - colClass P = 0 := sub_eq_zero.mpr hEcol
        rw [eff3ToPic0, colClass, ← mkPic0_sub] at h1
        have heq : (E.1 - 3 • Finsupp.single (Place.inf .P0) (1 : ℤ)) -
            (H_Z F - Finsupp.single (ptPlace P) 1 - 3 • Finsupp.single (Place.inf .P0) 1) =
            E.1 - (H_Z F - Finsupp.single (ptPlace P) 1) := by abel
        simpa only [heq] using h1
      obtain ⟨f, hf⟩ := (mkPic0_eq_zero_iff _).mp hsub0
      have hf_mem : f.val ∈ rrSpace (1 • H_Z F) := by
        intro hne w
        have h1 : Units.mk0 f.val hne = f := by ext; rfl
        rw [h1]
        have hw := congrFun (congrArg DFunLike.coe hf) w
        simp only [divFuncRaw_apply, Finsupp.sub_apply, one_smul] at hw ⊢
        have hEw : 0 ≤ E.1 w := E.2.1 w
        have hPw : 0 ≤ Finsupp.single (ptPlace P) (1 : ℤ) w := by
          simp only [Finsupp.single_apply]; split_ifs <;> omega
        omega
      obtain ⟨ℓ, hℓf⟩ := toFuncField_surj_rrSpace 1 hf_mem
      have hℓ0 : ℓ ≠ 0 := by
        rintro rfl; rw [map_zero] at hℓf; exact f.ne_zero hℓf.symm
      have hunit : toFuncFieldUnit 1 ℓ hℓ0 = f := Units.ext hℓf
      have hdiv : divHom 1 ℓ hℓ0 = E.1 + Finsupp.single (ptPlace P) 1 := by
        change divFuncRaw (toFuncFieldUnit 1 ℓ hℓ0) + 1 • H_Z F = _
        rw [hunit, hf, one_smul]; abel
      have hℓW : ℓ ∈ WP := mem_homSpace_iff.mpr fun _ => by
        rw [hdiv]
        exact le_add_of_nonneg_left E.2.1
      let w : WP := ⟨ℓ, hℓW⟩
      let c0 := b.repr w 0
      let c1 := b.repr w 1
      have hw_exp : w = c0 • b 0 + c1 • b 1 := by
        have hsum := (b.sum_repr w).symm
        rw [Fin.sum_univ_two] at hsum
        exact hsum
      by_cases hc0 : c0 = 0
      · have hc1 : c1 ≠ 0 := by
          intro h1; rw [hc0, h1, zero_smul, zero_smul, add_zero] at hw_exp
          exact hℓ0 (congrArg Subtype.val hw_exp)
        have hℓeq : ℓ = c1 • ((b 1 : WP) : V 1 F) := by
          have := congrArg Subtype.val hw_exp
          simpa [hc0, w] using this
        refine ⟨none, Subtype.ext (Subtype.ext ?_)⟩
        change divHom 1 ((b 1 : WP) : V 1 F) hb1_ne - Finsupp.single (ptPlace P) 1 = E.1
        rw [← divHom_smul 1 hc1 hb1_ne,
          show divHom 1 (c1 • ((b 1 : WP) : V 1 F)) _ = divHom 1 ℓ hℓ0 from by congr 1; exact hℓeq.symm,
          hdiv, add_sub_cancel_right]
      · let t := c0⁻¹ * c1
        have hℓeq : ℓ = c0 • ((b 0 + t • b 1 : WP) : V 1 F) := by
          have h1 : w = c0 • (b 0 + t • b 1) := by
            rw [hw_exp, smul_add, smul_smul, mul_inv_cancel_left₀ hc0]
          exact congrArg Subtype.val h1
        refine ⟨some t, Subtype.ext (Subtype.ext ?_)⟩
        change divHom 1 ((b 0 + t • b 1 : WP) : V 1 F) (hbt_ne t) - Finsupp.single (ptPlace P) 1 = E.1
        rw [← divHom_smul 1 hc0 (hbt_ne t),
          show divHom 1 (c0 • ((b 0 + t • b 1 : WP) : V 1 F)) _ = divHom 1 ℓ hℓ0 from by
            congr 1; exact hℓeq.symm,
          hdiv, add_sub_cancel_right]
  rw [← Fintype.card_subtype, ← Fintype.card_congr (Equiv.ofBijective lineMap hline_bij),
    Fintype.card_option]

/-- **Exact Jacobian Cardinality Formula for `Q_f` over Any Finite Field `F` (`13 ≠ 0`)**:
`#Pic0(F) + (#F) · a₁ = (a₁ + 2).choose 3 + a₁ · a₂ + a₃`. -/
theorem card_pic0_formula {F : Type*} [Field F] [Fintype F] [Fact ((13 : F) ≠ 0)]
    [Fintype (PlaceDeg F 1)] [Fintype (PlaceDeg F 2)] [Fintype (PlaceDeg F 3)] :
    ∃ (_ : Finite (Pic0 F)),
      letI := Fintype.ofFinite (Pic0 F)
      Fintype.card (Pic0 F) + Fintype.card F * Fintype.card (PlaceDeg F 1) =
        (Fintype.card (PlaceDeg F 1) + 2).choose 3 +
        Fintype.card (PlaceDeg F 1) * Fintype.card (PlaceDeg F 2) +
        Fintype.card (PlaceDeg F 3) := by
  let _ : Fintype (Eff3 F) := Fintype.ofEquiv _ (Equiv.ofBijective _ (eff3FromSum_bijective F))
  have hfin_pic0 : Finite (Pic0 F) := Finite.of_surjective eff3ToPic0 eff3ToPic0_surjective
  refine ⟨hfin_pic0, ?_⟩
  let _ : Fintype (Pic0 F) := Fintype.ofFinite (Pic0 F)
  let Scol : Finset (Pic0 F) := Finset.univ.image (colClass (F := F))
  have hScol_card : Scol.card = Fintype.card (PlaceDeg F 1) := by
    rw [Finset.card_image_of_injective _ colClass_injective, Finset.card_univ,
      Fintype.card_congr (qfPointEquivPlaceDegOne F)]
  have hfiber_nc : ∀ x : Pic0 F, x ∉ Scol →
      (Finset.univ.filter fun E : Eff3 F => eff3ToPic0 E = x).card = 1 := by
    intro x hx
    obtain ⟨E1, hE1x⟩ := eff3ToPic0_surjective x
    have hnc : homSpace 1 E1.1 = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro ℓ hℓmem
      by_contra hℓ0
      have hle : E1.1 ≤ divHom 1 ℓ hℓ0 := (mem_homSpace_iff.mp hℓmem) hℓ0
      have hR_nn : 0 ≤ divHom 1 ℓ hℓ0 - E1.1 := sub_nonneg.mpr hle
      have hR_deg : degDiv (divHom 1 ℓ hℓ0 - E1.1) = 1 := by
        rw [map_sub, degDiv_divHom 1 ℓ hℓ0, E1.2.2]; norm_num
      obtain ⟨v, hv⟩ := (degDiv_eq_one_iff_exists_single hR_nn).mp hR_deg
      obtain ⟨P, hP⟩ := exists_ptPlace_of_placeDeg_eq_one v.2
      have hsum : E1.1 + Finsupp.single (ptPlace P) 1 = divHom 1 ℓ hℓ0 := by
        rw [hP, ← hv, add_sub_cancel]
      have hxcol : x = colClass P := hE1x.symm.trans (eff3ToPic0_eq_colClass_of_line hℓ0 hsum)
      exact hx (Finset.mem_image.mpr ⟨P, Finset.mem_univ P, hxcol.symm⟩)
    have hset : (Finset.univ.filter fun E : Eff3 F => eff3ToPic0 E = x) = {E1} := by
      ext E2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hE2x
        by_contra hne
        have hne_val : E1.1 ≠ E2.1 := fun h => hne (Subtype.ext h.symm)
        have hsub0 : mkPic0 (E1.1 - E2.1) (by rw [map_sub, E1.2.2, E2.2.2, sub_self]) = 0 := by
          have h1 : eff3ToPic0 E1 - eff3ToPic0 E2 = 0 := by rw [hE1x, hE2x, sub_self]
          rw [eff3ToPic0, eff3ToPic0, ← mkPic0_sub] at h1
          have heq : (E1.1 - 3 • Finsupp.single (Place.inf .P0) (1 : ℤ)) -
              (E2.1 - 3 • Finsupp.single (Place.inf .P0) 1) = E1.1 - E2.1 := by abel
          simpa only [heq] using h1
        exact noncollinear_deg3_ne_zero E1.2.1 E2.2.1 E1.2.2 E2.2.2 hnc hne_val hsub0
      · rintro rfl; exact hE1x
    rw [hset, Finset.card_singleton]
  have hsum : Fintype.card (Eff3 F) =
      ∑ x : Pic0 F, (Finset.univ.filter fun E : Eff3 F => eff3ToPic0 E = x).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := eff3ToPic0)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hterm : ∀ x : Pic0 F,
      (Finset.univ.filter fun E : Eff3 F => eff3ToPic0 E = x).card =
        1 + if x ∈ Scol then Fintype.card F else 0 := fun x => by
    by_cases hx : x ∈ Scol
    · simp only [hx, ↓reduceIte]
      rcases Finset.mem_image.mp hx with ⟨P, _, rfl⟩
      rw [card_fiber_colClass P, Nat.add_comm]
    · simp only [hx, ↓reduceIte, add_zero]
      exact hfiber_nc x hx
  have htotal : Fintype.card (Eff3 F) =
      Fintype.card (Pic0 F) + Fintype.card F * Fintype.card (PlaceDeg F 1) := by
    rw [hsum]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Finset.sum_ite_mem, Finset.univ_inter, hScol_card]
    ring
  rw [← htotal, card_eff3]

/-- Lagrange's theorem on a finite Jacobian `Pic0 F`: every element is killed by `#Pic0(F)`. -/
theorem pic0_card_zsmul_eq_zero {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)] [Fintype (Pic0 F)]
    {N : ℕ} (hcard : Fintype.card (Pic0 F) = N) (x : Pic0 F) : (N : ℤ) • x = 0 := by
  rw [natCast_zsmul, ← hcard]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp addOrderOf_dvd_card

end CardFormula

/-! ## Section 4: Exact Cardinalities & Exponents of `Pic0 (ZMod 3)` (`91`) and `Pic0 (ZMod 7)` (`659`) -/

private local instance instFactPrime3_card : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance instFactPrime7_card : Fact (Nat.Prime 7) := ⟨by decide⟩

instance fact_thirteen_ne_zero_ZMod3 : Fact ((13 : ZMod 3) ≠ 0) := ⟨by decide⟩
instance fact_thirteen_ne_zero_ZMod7 : Fact ((13 : ZMod 7) ≠ 0) := ⟨by decide⟩

theorem card_qfPoint_ZMod3 : Fintype.card (QfPoint (ZMod 3)) = 6 :=
  card_qfPoint_eq_of_affCount (fun _ => Iff.rfl) affCount_ZMod3

theorem card_qfPoint_F9 : Fintype.card (QfPoint F9) = 22 :=
  card_qfPoint_eq_of_affCount (fun _ => Iff.rfl) affCount_F9

theorem card_qfPoint_F27 : Fintype.card (QfPoint F27) = 21 :=
  card_qfPoint_eq_of_affCount (fun _ => Iff.rfl) affCount_F27

theorem card_qfPoint_ZMod7 : Fintype.card (QfPoint (ZMod 7)) = 11 :=
  card_qfPoint_eq_of_affCount (fun _ => Iff.rfl) affCount_ZMod7

theorem card_qfPoint_F49 : Fintype.card (QfPoint Stage3.F49) = 75 :=
  card_qfPoint_eq_of_affCount (fun _ => Iff.rfl) affCount_F49

theorem card_qfPoint_F343 : Fintype.card (QfPoint F343) = 305 :=
  card_qfPoint_eq_of_affCount (fun _ => Iff.rfl) affCount_F343

theorem pic0_ZMod3_finite_and_card :
    ∃ (_ : Finite (Pic0 (ZMod 3))),
      letI := Fintype.ofFinite (Pic0 (ZMod 3))
      Fintype.card (Pic0 (ZMod 3)) = 91 := by
  have h2 := card_places_prime_deg (p := 3) (ℓ := 2) (by decide) F9 F9.card_F9
    (by rw [← Fintype.card_eq_nat_card]; exact F9.card_algEquiv_F9)
  have h3 := card_places_prime_deg (p := 3) (ℓ := 3) (by decide) F27 F27.card_F27
    (by rw [← Fintype.card_eq_nat_card]; exact F27.card_algEquiv_F27)
  rcases h2 with ⟨hfin2, ha2⟩
  rcases h3 with ⟨hfin3, ha3⟩
  let _ : Fintype (PlaceDeg (ZMod 3) 2) := Fintype.ofFinite _
  let _ : Fintype (PlaceDeg (ZMod 3) 3) := Fintype.ofFinite _
  have ha1 : Fintype.card (PlaceDeg (ZMod 3) 1) = 6 := by
    rw [card_placeDeg_one, card_qfPoint_ZMod3]
  have ha2' : Fintype.card (PlaceDeg (ZMod 3) 2) = 8 := by
    rw [card_qfPoint_ZMod3, card_qfPoint_F9] at ha2; omega
  have ha3' : Fintype.card (PlaceDeg (ZMod 3) 3) = 5 := by
    rw [card_qfPoint_ZMod3, card_qfPoint_F27] at ha3; omega
  rcases card_pic0_formula (F := ZMod 3) with ⟨hfin, hform⟩
  refine ⟨hfin, ?_⟩
  let _ : Fintype (Pic0 (ZMod 3)) := Fintype.ofFinite _
  rw [ZMod.card, ha1, ha2', ha3'] at hform
  have hch : (6 + 2).choose 3 = 56 := by decide
  rw [hch] at hform
  omega

/-- `Pic0 (ZMod 3)` is finite. -/
noncomputable instance instFintypePic0ZMod3 : Fintype (Pic0 (ZMod 3)) :=
  @Fintype.ofFinite (Pic0 (ZMod 3)) pic0_ZMod3_finite_and_card.1

/-- Exact Jacobian order over `𝔽₃`: `|J(𝔽₃)| = 91`. -/
theorem pic0_ZMod3_card : Fintype.card (Pic0 (ZMod 3)) = 91 :=
  pic0_ZMod3_finite_and_card.2

/-- Every element of `Pic0 (ZMod 3)` is annihilated by `91`. -/
theorem pic0_ZMod3_91_smul (x : Pic0 (ZMod 3)) : (91 : ℤ) • x = 0 :=
  pic0_card_zsmul_eq_zero pic0_ZMod3_card x

theorem pic0_ZMod7_finite_and_card :
    ∃ (_ : Finite (Pic0 (ZMod 7))),
      letI := Fintype.ofFinite (Pic0 (ZMod 7))
      Fintype.card (Pic0 (ZMod 7)) = 659 := by
  have h2 := card_places_prime_deg (p := 7) (ℓ := 2) (by decide) Stage3.F49
    Stage3.F49.card_F49 (by rw [← Fintype.card_eq_nat_card]; exact card_algEquiv_F49)
  have h3 := card_places_prime_deg (p := 7) (ℓ := 3) (by decide) F343
    F343.card_F343 (by rw [← Fintype.card_eq_nat_card]; exact F343.card_algEquiv_F343)
  rcases h2 with ⟨hfin2, ha2⟩
  rcases h3 with ⟨hfin3, ha3⟩
  let _ : Fintype (PlaceDeg (ZMod 7) 2) := Fintype.ofFinite _
  let _ : Fintype (PlaceDeg (ZMod 7) 3) := Fintype.ofFinite _
  have ha1 : Fintype.card (PlaceDeg (ZMod 7) 1) = 11 := by
    rw [card_placeDeg_one, card_qfPoint_ZMod7]
  have ha2' : Fintype.card (PlaceDeg (ZMod 7) 2) = 32 := by
    rw [card_qfPoint_ZMod7, card_qfPoint_F49] at ha2; omega
  have ha3' : Fintype.card (PlaceDeg (ZMod 7) 3) = 98 := by
    rw [card_qfPoint_ZMod7, card_qfPoint_F343] at ha3; omega
  rcases card_pic0_formula (F := ZMod 7) with ⟨hfin, hform⟩
  refine ⟨hfin, ?_⟩
  let _ : Fintype (Pic0 (ZMod 7)) := Fintype.ofFinite _
  rw [ZMod.card, ha1, ha2', ha3'] at hform
  have hch : (11 + 2).choose 3 = 286 := by decide
  rw [hch] at hform
  omega

/-- `Pic0 (ZMod 7)` is finite. -/
noncomputable instance instFintypePic0ZMod7 : Fintype (Pic0 (ZMod 7)) :=
  @Fintype.ofFinite (Pic0 (ZMod 7)) pic0_ZMod7_finite_and_card.1

/-- Exact Jacobian order over `𝔽₇`: `|J(𝔽₇)| = 659`. -/
theorem pic0_ZMod7_card : Fintype.card (Pic0 (ZMod 7)) = 659 :=
  pic0_ZMod7_finite_and_card.2

/-- Every element of `Pic0 (ZMod 7)` is annihilated by `659`. -/
theorem pic0_ZMod7_659_smul (x : Pic0 (ZMod 7)) : (659 : ℤ) • x = 0 :=
  pic0_card_zsmul_eq_zero pic0_ZMod7_card x

end Stage2
end BdmtvSplitCartan13

end MergedPart1
