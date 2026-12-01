import New.Congruences.FirstOrder.RitterWeissComparison
import New.Congruences.FirstOrder.RitterWeiss
import Mathlib.RepresentationTheory.Induced

/-!
# Induction of the local Tate square

The induction–restriction adjunction assembles the Tate comparison over the
global integral group ring from the equality of the two fundamental classes.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

section Induced

open CategoryTheory

universe w
variable {K D : Type w} [Group K] [Group D] (ι : K →* D)
  {A B : Rep.{w} ℤ K} {C E : Rep.{w} ℤ D}

/-- Adjunction carries a commuting square with restricted codomains to a
square over the global integral group ring. -/
def induceSquare (l : A ⟶ B) (d : C ⟶ E)
    (a : A ⟶ Rep.res ι C) (b : B ⟶ Rep.res ι E)
    (h : l ≫ b = a ≫ (Rep.resFunctor ι).map d) :
    TateSquare (MonoidAlgebra ℤ D)
      (Rep.ind ι A).ρ.asModule (Rep.ind ι B).ρ.asModule C.ρ.asModule E.ρ.asModule := by
  let adj := Rep.indResAdjunction ℤ ι
  let v := (adj.homEquiv A C).symm a
  let t := (adj.homEquiv B E).symm b
  let liftHom {X Y : Rep.{w} ℤ D} (z : X ⟶ Y) : X.ρ.asModule →ₗ[MonoidAlgebra ℤ D] Y.ρ.asModule :=
    Representation.IntertwiningMap.equivLinearMapAsModule X.ρ Y.ρ z.hom
  exact {
    loc := liftHom (Rep.indMap ι l)
    glob := liftHom d
    v := liftHom v
    b := liftHom t
    comm := fun x ↦ congrArg (fun z ↦ (liftHom z) x) (adj.homEquiv_naturality_right_square l b a d h)
  }

variable [Fintype K] [Fintype D] [TopologicalSpace K] [TopologicalSpace D]
  {P Q : Type w} [AddCommGroup P] [AddCommGroup Q]
  [TopologicalSpace P] [DiscreteTopology P] [TopologicalSpace Q] [DiscreteTopology Q]
  {τ : Representation ℤ K P} {η : Representation ℤ D Q}
  (p : New.Z2 τ) (q : New.Z2 η) (j : K →ₜ* D)
  (v : τ.IntertwiningMap (η.comp j.toMonoidHom))

/-- DKSW (52), over the global integral group ring. The local and global
two-cocycles need agree only in cohomology after coefficient change and
restriction. -/
def inducedTateSquare (h : CompatibleClasses p q j v) :
    TateSquare (MonoidAlgebra ℤ D)
      (Rep.ind j.toMonoidHom (Rep.of (action p))).ρ.asModule
      (Rep.ind j.toMonoidHom (Rep.of (Representation.leftRegular ℤ K))).ρ.asModule
      (Rep.of (action q)).ρ.asModule (Rep.of (Representation.leftRegular ℤ D)).ρ.asModule := by
  let c := (exists_comparison_cochain p q j v h).choose
  have hc := (exists_comparison_cochain p q j v h).choose_spec.2
  let a := comparison j.toMonoidHom p q v c hc
  exact induceSquare (A := Rep.of (action p)) (B := Rep.of (Representation.leftRegular ℤ K))
    (C := Rep.of (action q)) (E := Rep.of (Representation.leftRegular ℤ D))
    j.toMonoidHom (Rep.ofHom (differential p)) (Rep.ofHom (differential q))
    (Rep.ofHom a) (Rep.ofHom (regularMap j.toMonoidHom)) (by
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      exact (comparison_differential j.toMonoidHom p q v c hc x).symm)

end Induced

end New.OddPart.RitterWeiss.Tate
