
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Int.Cast.Lemmas

/-! # Split Weil groups and covariance

Write the degree group multiplicatively. A choice of a degree-one element
provides a splitting. No finiteness is required of the geometric kernel.
-/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

abbrev Degrees := Multiplicative ℤ

def step : Degrees := Multiplicative.ofAdd 1

structure Weil (W : Type*) [Group W] where
  deg : W →* Degrees
  lift : Degrees →* W
  section_deg : ∀ z, deg (lift z) = z

namespace Weil
variable {W M : Type*} [Group W] [Monoid M] (D : Weil W)

def frob := D.lift step

def inertia (w : W) : D.deg.ker :=
  ⟨w * (D.lift (D.deg w))⁻¹, by simp [MonoidHom.mem_ker, D.section_deg]⟩

def turn (z : Degrees) (x : D.deg.ker) : D.deg.ker :=
  ⟨D.lift z * x.val * (D.lift z)⁻¹, by
    simp [MonoidHom.mem_ker, show D.deg x.val = 1 from x.property]⟩

theorem normal_form (w : W) : (D.inertia w).val * D.lift (D.deg w) = w := by
  simp [inertia]

theorem inertia_mul (u v : W) :
    D.inertia (u * v) = D.inertia u * D.turn (D.deg u) (D.inertia v) := by
  apply Subtype.ext
  simp [inertia, turn, mul_assoc]

/-- The second homomorphism records all powers, including inverse powers, of Φ. -/
structure Datum (D : Weil W) (M : Type*) [Monoid M] where
  geom : D.deg.ker →* M
  phase : Degrees →* M
  covariance : ∀ z x, phase z * geom x = geom (D.turn z x) * phase z

namespace Datum
variable {D} (A : D.Datum M)

def extend : W →* M where
  toFun w := A.geom (D.inertia w) * A.phase (D.deg w)
  map_one' := by
    have h : D.inertia 1 = 1 := Subtype.ext (by simp [inertia])
    simp [h]
  map_mul' u v := by
    rw [D.inertia_mul, map_mul, map_mul, map_mul, mul_assoc, mul_assoc,
      ← mul_assoc (A.phase _), A.covariance, mul_assoc]

@[simp] theorem on_geom (x : D.deg.ker) : A.extend x.val = A.geom x := by
  have hx : D.deg x.val = 1 := x.property
  have h : D.inertia x.val = x := Subtype.ext (by simp [inertia, hx])
  simp [extend, h, hx]

@[simp] theorem on_phase (z : Degrees) : A.extend (D.lift z) = A.phase z := by
  have h : D.inertia (D.lift z) = 1 := Subtype.ext (by simp [inertia, D.section_deg])
  simp [extend, h, D.section_deg]

theorem phase_power (z : Degrees) :
    A.phase z = A.phase (step ^ Multiplicative.toAdd z) := by
  have h : step ^ Multiplicative.toAdd z = z := by
    apply Multiplicative.toAdd.injective
    simp [step]
  rw [h]

def read (D : Weil W) (r : W →* M) : D.Datum M where
  geom := r.comp D.deg.ker.subtype
  phase := r.comp D.lift
  covariance z x := by
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, ← map_mul]
    simp [turn]

@[simp] theorem extend_read (D : Weil W) (r : W →* M) : (read D r).extend = r := by
  ext w
  change r (D.inertia w).val * r (D.lift (D.deg w)) = _
  rw [← map_mul, D.normal_form]

theorem read_extend : read D A.extend = A := by
  have hg : A.extend.comp D.deg.ker.subtype = A.geom := MonoidHom.ext A.on_geom
  have hp : A.extend.comp D.lift = A.phase := MonoidHom.ext A.on_phase
  unfold read
  cases A
  congr

def equiv (D : Weil W) (M : Type*) [Monoid M] : D.Datum M ≃ (W →* M) :=
  ⟨extend, read D, read_extend, extend_read D⟩

theorem finite_extend (hg : (Set.range A.geom).Finite) (hp : (Set.range A.phase).Finite) :
    (Set.range A.extend).Finite := by
  refine ((hg.prod hp).image (fun p => p.1 * p.2)).subset ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨(_, _), ⟨⟨D.inertia w, rfl⟩, ⟨D.deg w, rfl⟩⟩, rfl⟩

end Datum
end Weil
end LanglandsGaloisGeo.GOSDrinfeld
