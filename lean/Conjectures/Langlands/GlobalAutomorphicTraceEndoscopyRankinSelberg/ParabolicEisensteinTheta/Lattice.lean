
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open Matrix
open scoped Classical
namespace VectorRR
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Scalar data for a divisor filtration. Translation by a unit shifts a box,
and the character pairs opposite boxes about the canonical divisor. -/
structure Curve where
  q : ℕ
  large : 1 < q
  genus : ℕ
  F : Type
  [field : Field F]
  A : Type
  [ring : CommRing A]
  [top : TopologicalSpace A]
  [cont : IsTopologicalRing A]
  Div : Type
  [group : AddCommGroup Div]
  deg : Div →+ ℤ
  K : Div
  canonical : deg K = 2 * (genus : ℤ) - 2
  diag : F →+* A
  box : Div → AddSubgroup A
  compact : ∀ U, IsCompact (box U : Set A)
  opened : ∀ U, IsOpen (box U : Set A)
  bound : ∀ s : Set A, s.Finite → ∃ B, ∀ t ∈ s, ∀ U z, z ∈ box (U-B) → t*z ∈ box U
  scale : Div → Aˣ
  shift : ∀ U x T, (scale U).val * x ∈ box T ↔ x ∈ box (T+U)
  ψ : AddChar A ℂ
  polar : ∀ U y, (∀ x ∈ box U, ψ (y*x) = 1) ↔ y ∈ box (K-U)
  finite : ∀ U x, Finite {z : F // x + diag z ∈ box U}
  negative : ∀ U, deg U < 0 → ∀ z, diag z ∈ box U → z = 0

namespace CurveInst
scoped instance instCurveField (X : Curve) : Field X.F := X.field
scoped instance instCurveRing (X : Curve) : CommRing X.A := X.ring
scoped instance instCurveTop (X : Curve) : TopologicalSpace X.A := X.top
scoped instance instCurveCont (X : Curve) : IsTopologicalRing X.A := X.cont
scoped instance instCurveGroup (X : Curve) : AddCommGroup X.Div := X.group
end CurveInst
open scoped CurveInst
variable {X : Curve} {n : ℕ}
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev LSpace (X : Curve) (U : X.Div) := (X.box U).comap X.diag.toAddMonoidHom
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev fiber (X : Curve) (U : X.Div) (x : X.A) := {z : X.F // x + X.diag z ∈ X.box U}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem diag_box (U : X.Div) (x : X.F) : (X.diag) x ∈ X.box U ↔ x ∈ LSpace X U := Iff.rfl

namespace CurveInst
scoped instance instCurveFinite (X : Curve) (U : X.Div) (x : X.A) : Finite {z : X.F // x + X.diag z ∈ X.box U} := X.finite U x
end CurveInst

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
scoped instance finiteSpace (U : X.Div) : Finite (LSpace X U) :=
  Finite.of_injective (fun x => (⟨x.val, by rw [zero_add]; exact x.property⟩ : fiber X U 0))
    (by have := X.finite U 0; exact fun _ _ e => Subtype.ext (congrArg (fun z : fiber X U 0 => z.val) e))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
scoped instance finiteBasis (U : X.Div) : Fintype (LSpace X U) := by
  letI := finiteSpace U
  exact Fintype.ofFinite _



set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def rrPower (X : Curve) (U : X.Div) := (X.q : ℂ) ^ (X.deg U + 1 - X.genus : ℤ)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- The one-dimensional Fourier formula is the scalar input to vector Poisson. -/
def ScalarRR (X : Curve) : Prop :=
  ∀ U x, (Nat.card (fiber X U x) : ℂ) =
    rrPower X U * ∑ a : LSpace X (X.K - U), X.ψ (X.diag a.val * x)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem q0 (X : Curve) : (X.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := X.large; omega)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev Frame (X : Curve) (n : ℕ) := GL (Fin n) X.A
variable (g : Frame X n)
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def dual : (Frame X n) := ⟨(g⁻¹).valᵀ,g.valᵀ,by rw [← transpose_mul,← Units.val_mul,mul_inv_cancel,
  Units.val_one,transpose_one],by rw [← transpose_mul,← Units.val_mul,inv_mul_cancel,
  Units.val_one,transpose_one]⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem dual_dual : dual (dual g) = g := Units.ext (transpose_transpose _)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def lattice (U : X.Div) : AddSubgroup (Fin n → X.A) :=
  { carrier := {x | ∀ i, (g.val *ᵥ x) i ∈ X.box U}, zero_mem' := by intro i; simp, add_mem' := fun {x y} h a i => by rw [Matrix.mulVec_add]; exact (X.box U).add_mem (h i) (a i),
    neg_mem' := fun {x} h i => by rw [Matrix.mulVec_neg]; exact (X.box U).neg_mem (h i) }

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem undo (x : (Fin n → X.A)) : g.val *ᵥ (g⁻¹).val *ᵥ x = x := by
  rw [mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mulVec]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem compact (U : X.Div) : IsCompact (lattice g U : Set ((Fin n → X.A))) := by
  have e : (lattice g U : Set ((Fin n → X.A))) =
      ((g⁻¹).val *ᵥ ·) '' Set.univ.pi (fun _ => (X.box U : Set (X.A))) := by
    ext x
    constructor
    · intro h
      exact ⟨g.val *ᵥ x,fun i _ => h i,by simpa only [inv_inv] using undo g⁻¹ x⟩
    rintro ⟨y,t,rfl⟩ i
    rw [undo]; exact t i trivial
  rw [e]
  exact (isCompact_univ_pi fun _ => (X.compact U)).image
    (continuous_pi fun i => continuous_finsetSum (f := fun j (x : (Fin n → X.A)) => (g⁻¹).val i j * x j)
        Finset.univ fun j _ => continuous_const.mul (continuous_apply j))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem open_lattice (U : X.Div) : IsOpen (lattice g U : Set ((Fin n → X.A))) := by
  change IsOpen {x : (Fin n → X.A) | ∀ i, (g.val *ᵥ x) i ∈ X.box U}
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => (X.opened U).preimage
    (show Continuous (fun x : (Fin n → X.A) => (g.val *ᵥ x) i) from
      continuous_finsetSum (f := fun j (x : (Fin n → X.A)) => g.val i j * x j)
        Finset.univ fun j _ => continuous_const.mul (continuous_apply j))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def entries : Set X.A := Set.range (fun p : Fin n × Fin n => g.val p.1 p.2) ∪
  Set.range (fun p : Fin n × Fin n => (dual g).val p.1 p.2)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem bounded : ∃ B, ∀ t ∈ entries g, ∀ U z, z ∈ X.box (U-B) → t*z ∈ X.box U :=
  X.bound _ ((Set.finite_range _).union (Set.finite_range _))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def bound := (bounded g).choose

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem symmetric : bound (dual g) = bound g := by
  have e : entries (dual g) = entries g := by unfold entries; rw [dual_dual,Set.union_comm]
  unfold bound
  simp only [e]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem small (U : X.Div) (x : (Fin n → X.A)) (h : ∀ i, x i ∈ X.box (U-bound g)) : x ∈ lattice g U := by
  intro i
  change ∑ j, g.val i j * x j ∈ X.box U
  apply (X.box U).sum_mem
  intro j _
  exact (bounded g).choose_spec _ (Or.inl ⟨(i,j),rfl⟩) U _ (h j)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem char_sum (x : (Fin n → X.A)) (s : Finset (Fin n)) :
    X.ψ (∑ i ∈ s, x i) = ∏ i ∈ s, X.ψ (x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [Finset.sum_insert h,Finset.prod_insert h,AddChar.map_add_eq_mul,ih]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem polarity (U : X.Div) (y : (Fin n → X.A)) :
    (∀ x ∈ lattice g U, X.ψ (y ⬝ᵥ x) = 1) ↔ y ∈ lattice (dual g) (X.K-U) := by
  have p (x : (Fin n → X.A)) : ((dual g).val *ᵥ y) ⬝ᵥ x = y ⬝ᵥ ((g⁻¹).val *ᵥ x) := by
    rw [dotProduct_mulVec]
    exact congrArg (· ⬝ᵥ x) (mulVec_transpose (g⁻¹).val y)
  constructor
  · intro t i
    apply (X.polar U _).mp
    intro z hz
    have h : (g⁻¹).val *ᵥ Pi.single i z ∈ lattice g U := by
      intro j; rw [undo]; by_cases e : j = i
      · simpa [e] using hz
      simp [e]
    have u := t _ h
    rwa [← p,dotProduct_single] at u
  intro h x hx
  have w : X.ψ (((dual g).val *ᵥ y) ⬝ᵥ (g.val *ᵥ x)) = 1 := by
    rw [dotProduct,char_sum]
    exact Finset.prod_eq_one fun i _ => (X.polar U _).mpr (h i) _ (hx i)
  rwa [p,show (g⁻¹).val *ᵥ g.val *ᵥ x = x by simpa only [inv_inv] using undo g⁻¹ x] at w

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def diagonals : (Fin n → X.F) →+ ((Fin n → X.A)) where
  toFun x := (X.diag) ∘ x
  map_zero' := funext fun _ => map_zero ((X.diag))
  map_add' x y := funext fun i => map_add ((X.diag)) (x i) (y i)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def sections (U : X.Div) := (lattice g U).comap diagonals

end VectorRR

end LFInfra.ParabolicEisensteinTheta
end
