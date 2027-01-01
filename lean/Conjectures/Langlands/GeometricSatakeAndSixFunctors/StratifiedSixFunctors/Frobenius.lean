import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Coefficients
import Mathlib.RepresentationTheory.Character


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits
open scoped Classical
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
structure CompactSupport (C : Coeff) where
  degrees : Finset ℤ
  dim : ℤ → ℕ
  frob : ∀ i, Matrix (Fin (dim i)) (Fin (dim i)) (CoeffField C)

namespace CompactSupport
variable {C : Coeff}

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def trace (H : CompactSupport C) (r : ℕ) : ℂ :=
  ∑ i ∈ H.degrees, (-1 : ℂ)^i * C.ι ((H.frob i ^ r).trace)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def single (C : Coeff) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : CompactSupport C where
  degrees := {0}
  dim i := if i = 0 then n else 0
  frob i := by
    by_cases h : i = 0
    · simp only [h, ↓reduceIte]
      exact A.map C.ι.symm.toRingHom
    exact 0

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem trace_single (C : Coeff) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (r : ℕ) :
    (single C A).trace r = (A ^ r).trace := by
  rw [trace,show (single C A).degrees = {0} from rfl,Finset.sum_singleton,zpow_zero,one_mul]
  change C.ι (((A.map C.ι.symm.toRingHom) ^ r).trace) = _
  rw [← Matrix.map_pow,Matrix.trace,Matrix.trace,map_sum]
  exact Finset.sum_congr rfl fun _ _ => C.ι.apply_symm_apply _
end CompactSupport

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
structure FrobeniusSpace where
  Y : Type
  fr : Y → Y
  finite : ∀ r : ℕ, 0 < r → Finite {y // fr^[r] y = y}
  aut : Y → ℕ
  pos : ∀ y, 0 < aut y

namespace FrobeniusSpace
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev Fix (Z : FrobeniusSpace) (r : ℕ) := {y // Z.fr^[r] y = y}
variable (Z : FrobeniusSpace) {C : Coeff}

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def Lefschetz (H : CompactSupport C) (stalk : ℕ → Z.Y → ℂ) : Prop :=
  ∀ r (hr : 0 < r), let _ := @Fintype.ofFinite (Z.Fix r) (Z.finite r hr)
    H.trace r = ∑ y : Z.Fix r, stalk r y.val / Z.aut y.val

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum {H : CompactSupport C} {stalk : ℕ → Z.Y → ℂ} (h : Z.Lefschetz H stalk)
    {r : ℕ} (hr : 0 < r) {B : Type} [Fintype B] (labels : Z.Fix r ≃ B)
    (f : B → ℂ) (localTerm : ∀ y, stalk r y.val = Z.aut y.val * f (labels y)) :
    H.trace r = ∑ b, f b := by
  let := @Fintype.ofFinite (Z.Fix r) (Z.finite r hr)
  refine (h r hr).trans (Fintype.sum_equiv labels _ _ fun y => ?_)
  rw [localTerm,mul_comm,mul_div_cancel_right₀]
  exact Nat.cast_ne_zero.mpr (Z.pos _).ne'

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Group local terms by the actual branch map. It need not be injective. -/
def contribution {B : Type} [DecidableEq B] (stalk : ℕ → Z.Y → ℂ)
    (r : ℕ) (hr : 0 < r) (label : Z.Fix r → B) (q : B) : ℂ :=
  letI := @Fintype.ofFinite (Z.Fix r) (Z.finite r hr)
  ∑ y : Z.Fix r with label y = q, stalk r y.val / Z.aut y.val

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem fibres {H : CompactSupport C} {stalk : ℕ → Z.Y → ℂ} (h : Z.Lefschetz H stalk)
    {r : ℕ} (hr : 0 < r) {B : Type} [Fintype B] [DecidableEq B] (label : Z.Fix r → B) :
    H.trace r = ∑ q, Z.contribution stalk r hr label q := by
  let := @Fintype.ofFinite (Z.Fix r) (Z.finite r hr)
  exact (h r hr).trans (Finset.sum_fiberwise Finset.univ label _).symm

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A single geometric point, with scalar Frobenius on a rank-one stalk. -/
def pt : FrobeniusSpace := ⟨Unit,id,fun _ _ => inferInstance,fun _ => 1,fun _ => Nat.one_pos⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def ptH (C : Coeff) (a : ℂ) : CompactSupport C :=
  .single C (a • (1 : Matrix (Fin 1) (Fin 1) ℂ))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ptTrace (C : Coeff) (a : ℂ) (r : ℕ) : (ptH C a).trace r = a^r := by
  simp [ptH,CompactSupport.trace_single,smul_pow,Matrix.trace_smul]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ptLefschetz (C : Coeff) (a : ℂ) : pt.Lefschetz (ptH C a) (fun r _ => a^r) := by
  intro r _ inst
  let : Unique (pt.Fix r) := ⟨⟨⟨(),by simp [pt]⟩⟩,fun y =>
    Subtype.ext (Subsingleton.elim (α := Unit) _ _)⟩
  rw [ptTrace,Fintype.sum_unique]
  simp [pt]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ptContribution {B : Type} [DecidableEq B] (label : pt.Fix 1 → B)
    (b : B) (h : ∀ y, label y = b) (a : ℂ) :
    pt.contribution (fun r _ => a^r) 1 Nat.one_pos label b = a := by
  let : Unique (pt.Fix 1) := ⟨⟨⟨(),rfl⟩⟩,fun _ =>
    Subtype.ext (Subsingleton.elim (α := Unit) _ _)⟩
  unfold contribution
  simp only [Finset.sum_filter,h,↓reduceIte,Fintype.sum_unique,pow_one]
  simp [pt]
end FrobeniusSpace

namespace Six
open Module
variable {C : Coeff} {E : Type 1} [Category.{0} E]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Each degree sees the full action of the monoid generated by Frobenius.
The degree bound belongs to an object and is not uniform on the category. -/
abbrev Grades (C : Coeff) (E : Type 1) [Category.{0} E] :=
  ℤ → E ⥤ FDRep (CoeffField C) (Multiplicative ℕ)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
structure Cut (H : Grades C E) (A : E) where
  degrees : Finset ℤ
  outside : ∀ i ∉ degrees, IsZero ((H i).obj A)

namespace Cut
variable {H : Grades C E} {A B : E} (u : Cut H A)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def matrices : CompactSupport C where
  degrees := u.degrees
  dim i := finrank (CoeffField C) ((H i).obj A).V
  frob i := LinearMap.toMatrixAlgEquiv (finBasis (CoeffField C) ((H i).obj A).V)
    (((H i).obj A).ρ (.ofAdd 1))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def trace (r : ℕ) : ℂ :=
  ∑ i ∈ u.degrees, (-1 : ℂ)^i * C.ι (((H i).obj A).character (.ofAdd r))

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem computed (r : ℕ) : u.matrices.trace r = u.trace r := by
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg ((-1 : ℂ)^i * ·)
  apply congrArg C.ι
  let V := (H i).obj A
  let b := finBasis (CoeffField C) V.V
  change ((LinearMap.toMatrixAlgEquiv b (V.ρ (.ofAdd 1))) ^ r).trace =
    LinearMap.trace _ _ (V.ρ (.ofAdd r))
  rw [← map_pow,← map_pow,← ofAdd_nsmul,smul_eq_mul,mul_one,
    LinearMap.trace_eq_matrix_trace _ b]
  rfl

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
def transport (e : A ≅ B) : Cut H B :=
  ⟨u.degrees,fun i hi => (u.outside i hi).of_iso ((H i).mapIso e.symm)⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem invariant (e : A ≅ B) (r : ℕ) :
    u.matrices.trace r = (u.transport e).matrices.trace r := by
  rw [computed,computed]
  apply Finset.sum_congr rfl
  intro i _
  rw [FDRep.char_iso ((H i).mapIso e)]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Exchange, projection and IC isomorphisms preserve the entire trace law. -/
theorem transfer {Z : FrobeniusSpace} {stalk : ℕ → Z.Y → ℂ} (e : A ≅ B)
    (h : Z.Lefschetz u.matrices stalk) : Z.Lefschetz (u.transport e).matrices stalk :=
  fun r hr => (u.invariant e r).symm.trans (h r hr)
end Cut

end Six

end LFInfra.StratifiedSixFunctors
