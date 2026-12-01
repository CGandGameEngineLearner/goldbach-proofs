import Lib.Shimura.WeakNeron.ProperTorsion.CocharacterCriterion

/-! # The special-fibre properness criterion on an additive group scheme -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion

/-- Read the given addition as a group law in multiplicative notation. -/
@[reducible] def multiplicativeGroup {S : Scheme.{0}} (G : Over S) [AddGrpObj G] : GrpObj G where
  one := AddMonObj.zero
  mul := AddMonObj.add
  one_mul := AddMonObj.zero_add G
  mul_one := AddMonObj.add_zero G
  mul_assoc := AddMonObj.add_assoc G
  inv := AddGrpObj.neg
  left_inv := AddGrpObj.left_neg G
  right_inv := AddGrpObj.right_neg G

/-- The operations are evaluated on the very same point in either notation. -/
theorem point_pow_eq_nsmul {S : Scheme.{0}} {G T : Over S} [AddObj G] (x : T ⟶ G) (m : ℕ) :
    letI := multiplicativeGroup G
    x ^ m = m • x := by
  let := multiplicativeGroup G
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, succ_nsmul, ih]
    rfl

/-- Apply the finite-set test to the points in the receiver's additive convention. -/
theorem isProper_of_many_add_torsion_of_quotient
    (quotient : DivisibleGroupStructure) (degree : AbelianTorsionDegree)
    (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (G : Over (Spec (.of k))) [AddObj G] [IsSeparated G.hom] [QuasiCompact G.hom]
    [GeometricallyConnected G.hom] (g : ℕ) (hd : SmoothOfRelativeDimension g G.hom)
    (m : ℕ) (hm : (m : k) ≠ 0) (s : Finset (𝟙_ (Over (Spec (.of k))) ⟶ G))
    (ht : ∀ x ∈ s, m • x = 0) (hc : m ^ (2 * g) < m * s.card) : IsProper G.hom := by
  let := multiplicativeGroup G
  have comm : IsCommMonObj G := ⟨IsCommAddMonObj.add_comm G⟩
  apply isProper_of_many_torsion_of_quotient quotient degree k p G
    ⟨comm, hd.smooth, inferInstance, inferInstance, inferInstance⟩ g hd m hm s _ hc
  intro x hx
  exact (point_pow_eq_nsmul x m).trans (ht x hx)

/-- Apply the finite-set test to the points in the receiver's additive convention. -/
theorem isProper_of_many_add_torsion
    (quotient : CocharacterQuotient) (degree : AbelianTorsionDegree)
    (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (G : Over (Spec (.of k))) [AddObj G] [IsSeparated G.hom] [QuasiCompact G.hom]
    [GeometricallyConnected G.hom] (g : ℕ) (hd : SmoothOfRelativeDimension g G.hom)
    (m : ℕ) (hm : (m : k) ≠ 0) (s : Finset (𝟙_ (Over (Spec (.of k))) ⟶ G))
    (ht : ∀ x ∈ s, m • x = 0) (hc : m ^ (2 * g) < m * s.card) : IsProper G.hom := by
  let := multiplicativeGroup G
  have comm : IsCommMonObj G := ⟨IsCommAddMonObj.add_comm G⟩
  apply isProper_of_many_torsion quotient degree p G
    ⟨comm, hd.smooth, inferInstance, inferInstance, inferInstance⟩ g hd m hm s _ hc
  intro x hx
  exact (point_pow_eq_nsmul x m).trans (ht x hx)

end New.WeakNeron.ProperTorsion
