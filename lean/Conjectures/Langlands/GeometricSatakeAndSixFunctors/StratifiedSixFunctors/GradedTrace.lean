import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.Frobenius
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.ExactTrace


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits

open Module

variable {C : Coeff} {E : Type 1} [Category.{0} E] {A B D : E}

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev Rep (C : Coeff) := FDRep (CoeffField C) (Multiplicative ℕ)

namespace ActionMap
variable {V W : Rep C}

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev linear (f : V ⟶ W) : V →ₗ[CoeffField C] W := f.hom.hom.hom

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem intertwine (f : V ⟶ W) (r : ℕ) :
    (linear f).comp (V.ρ (.ofAdd r)) = (W.ρ (.ofAdd r)).comp (linear f) :=
  congrArg (fun g : V.V ⟶ W.V => g.hom.hom) (f.comm (.ofAdd r))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem trivial (h : IsZero V) : Subsingleton V := by
  have e : (LinearMap.id : V →ₗ[CoeffField C] V) = 0 :=
    congrArg (fun f : V ⟶ V => linear f) ((IsZero.iff_id_eq_zero _).mp h)
  exact ⟨fun x y => (LinearMap.congr_fun e x).trans (LinearMap.congr_fun e y).symm⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem power (V : Rep C) (r : ℕ) : (V.ρ (.ofAdd 1)) ^ r = V.ρ (.ofAdd r) := by
  rw [← map_pow, ← ofAdd_nsmul, smul_eq_mul, mul_one]

end ActionMap

open ActionMap
variable {H : Six.Grades C E}

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The two maps are taken before cohomology. Only ordinary exactness of their
underlying vector spaces is required. Frobenius equivariance follows by functoriality. -/
structure Excision (H : Six.Grades C E) (A B D : E) where
  inc : A ⟶ B
  res : B ⟶ D
  exactAt : ∀ i, Function.Injective (linear ((H i).map inc)) ∧
    LinearMap.range (linear ((H i).map inc)) = LinearMap.ker (linear ((H i).map res)) ∧
    Function.Surjective (linear ((H i).map res))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem sign (i : ℤ) : (-1 : ℂ) ^ i.natAbs = (-1 : ℂ) ^ i := by
  cases i with
  | ofNat n => exact (zpow_natCast (-1 : ℂ) n).symm
  | negSucc n => rw [zpow_negSucc, ← inv_pow, inv_neg, inv_one]; rfl

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def weighted (H : Six.Grades C E) (A : E) (r : ℕ) (i : ℤ) : CoeffField C :=
  (-1 : CoeffField C) ^ i.natAbs *
    LinearMap.trace _ _ ((((H i).obj A).ρ (.ofAdd 1)) ^ r)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Allows each of the three cuts to have a different degree window. -/
theorem onWindow (u : Six.Cut H A) (r : ℕ) {S : Finset ℤ} (h : u.degrees ⊆ S) :
    u.matrices.trace r = C.ι (∑ i ∈ S, weighted H A r i) := by
  rw [u.computed, Six.Cut.trace, ← Finset.sum_subset h (f := weighted H A r) (by
    intro i _ hi
    let := trivial (u.outside i hi)
    unfold weighted
    rw [show (((H i).obj A).ρ (.ofAdd 1)) ^ r = 0 from Subsingleton.elim _ _,
      map_zero, mul_zero]), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [weighted, map_mul, map_pow, map_neg, map_one, sign, power]
  rfl

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem independent (u v : Six.Cut H A) (r : ℕ) :
    u.matrices.trace r = v.matrices.trace r :=
  (onWindow u r (Finset.subset_union_left (s₂ := v.degrees))).trans
    (onWindow v r Finset.subset_union_right).symm

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem Excision.add (e : Excision H A B D) (a : Six.Cut H A) (b : Six.Cut H B)
    (d : Six.Cut H D) (r : ℕ) :
    b.matrices.trace r = a.matrices.trace r + d.matrices.trace r := by
  let S := a.degrees ∪ b.degrees
  let U := d.degrees ∪ b.degrees
  have h := gradedSesTraceTruncationAdditivity (CoeffField C)
    (fun i => (H i).obj A) (fun i => (H i).obj B) (fun i => (H i).obj D)
    (fun i => linear ((H i).map e.inc)) (fun i => linear ((H i).map e.res))
    (fun i => ((H i).obj A).ρ (.ofAdd 1)) (fun i => ((H i).obj B).ρ (.ofAdd 1))
    (fun i => ((H i).obj D).ρ (.ofAdd 1)) b.degrees S b.degrees U r
    e.exactAt (fun i => ⟨(intertwine ((H i).map e.inc) 1).symm,
      intertwine ((H i).map e.res) 1⟩) (fun i hi => trivial (b.outside i hi))
    Finset.subset_union_right (Finset.Subset.refl _) Finset.subset_union_right
  rw [onWindow a r (S := S) Finset.subset_union_left,
    onWindow d r (S := U) Finset.subset_union_left,
    onWindow b r (Finset.Subset.refl _), ← map_add]
  exact congrArg C.ι h

end LFInfra.StratifiedSixFunctors
