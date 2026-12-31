
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Units
import Mathlib.Data.Sym.Sym2


/-!
# Depth-zero inertial characters

Fix compatible tame generators. A character is recorded by its values on
geometric Frobenius and on tame inertia. In degree two the first value is
on Frobenius squared. Scalar extension from the base field by the norm
therefore squares the first component and preserves the second.
-/


noncomputable section
namespace LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero

variable (q : ℕ) (K : Type*) [Field K]

/-- Values on a generator of the cyclic group of order q − 1. -/
def inertia : Subgroup Kˣ where
  carrier := {x | x ^ q = x}
  one_mem' := one_pow q
  mul_mem' := fun {x y} hx hy => (mul_pow x y q).trans (congrArg₂ (· * ·) hx hy)
  inv_mem' := fun {x} hx => (inv_pow x q).trans (congrArg Inv.inv hx)

abbrev Tame := Kˣ × ↥(inertia q K)

/-- A free two-element orbit of the q-power automorphism. -/
def Orbit := {o : Sym2 Kˣ // ∃ x : Kˣ, (x ^ q) ^ q = x ∧ x ^ q ≠ x ∧ o = s(x, x ^ q)}

abbrev Regular := Kˣ × Orbit q K

variable {q K}

def orbit (x : Kˣ) (h : (x ^ q) ^ q = x) (hr : x ^ q ≠ x) : Orbit q K :=
  ⟨s(x, x ^ q), x, h, hr, rfl⟩

theorem orbit_eq_iff (x y : Kˣ) (hx : (x ^ q) ^ q = x) (hy : (y ^ q) ^ q = y)
    (hr : x ^ q ≠ x) (hs : y ^ q ≠ y) :
    orbit x hx hr = orbit y hy hs ↔ x = y ∨ x = y ^ q := by
  refine (Subtype.ext_iff.trans ?_)
  change s(x, x ^ q) = s(y, y ^ q) ↔ _
  rw [Sym2.eq_iff]
  constructor
  · exact Or.imp And.left And.left
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, hy⟩

def Orbit.twist (o : Orbit q K) (a : inertia q K) : Orbit q K := by
  refine ⟨o.val.map (· * a.val), ?_⟩
  obtain ⟨x, h, hr, hx⟩ := o.property
  have ha : a.val ^ q = a.val := a.property
  refine ⟨x * a.val, ?_, ?_, ?_⟩
  · rw [mul_pow, ha, mul_pow, h, ha]
  · rw [mul_pow, ha]
    exact fun e => hr (mul_right_cancel e)
  · rw [hx, Sym2.map_mk, mul_pow, ha]

/-- Restriction from the residue extension multiplies the conjugate eigenvalues. -/
def Orbit.restrict (o : Orbit q K) : inertia q K := by
  refine ⟨o.val.mul, ?_⟩
  obtain ⟨x, h, _, hx⟩ := o.property
  change o.val.mul ^ q = o.val.mul
  rw [hx, Sym2.mul_mk, mul_pow, h, mul_comm]

theorem Orbit.restrict_twist (o : Orbit q K) (a : inertia q K) :
    (o.twist a).restrict = o.restrict * a ^ 2 := by
  apply Subtype.ext
  change (o.val.map (· * a.val)).mul = o.val.mul * (a ^ 2).val
  obtain ⟨x, _, _, hx⟩ := o.property
  rw [hx, Sym2.map_mk, Sym2.mul_mk, Sym2.mul_mk, sq]
  change x * a.val * (x ^ q * a.val) = x * x ^ q * (a.val * a.val)
  ac_rfl

def Regular.twist (d : Regular q K) (a : Tame q K) : Regular q K :=
  (d.1 * a.1 ^ 2, d.2.twist a.2)

/-- Tensor with the unramified quadratic character of the extension. -/
def rectify (d : Regular q K) : Regular q K := (-d.1, d.2)

theorem rectify_twice (d : Regular q K) : rectify (rectify d) = d := by
  simp [rectify]

theorem rectify_twist (d : Regular q K) (a : Tame q K) :
    rectify (d.twist a) = (rectify d).twist a := by
  simp [Regular.twist, rectify, neg_mul]

def restriction (d : Regular q K) : Tame q K := (d.1, d.2.restrict)

def inducedDet (d : Regular q K) : Tame q K := (-d.1, d.2.restrict)

theorem inducedDet_sign (d : Regular q K) : inducedDet d = (-1, 1) * restriction d := by
  change (-d.1, d.2.restrict) = (-1 * d.1, 1 * d.2.restrict)
  rw [neg_one_mul, one_mul]

theorem inducedDet_twist (d : Regular q K) (a : Tame q K) :
    inducedDet (d.twist a) = inducedDet d * a ^ 2 := by
  rw [sq]
  change (-(d.1 * a.1 ^ 2), (d.2.twist a.2).restrict) =
    (-d.1 * (a.1 * a.1), d.2.restrict * (a.2 * a.2))
  rw [Orbit.restrict_twist, sq, sq, neg_mul]

end LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero
