import RootOrbitChart
namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

def field : IntermediateField F (AlgebraicClosure F) := (exists_field P b).choose

instance orbitFinite : FiniteDimensional F (field P b) :=
  (exists_field P b).choose_spec.1

instance orbitSeparable : Algebra.IsSeparable F (field P b) :=
  (exists_field P b).choose_spec.2.1

theorem fixer_eq : (field P b).fixingSubgroup = stabilizer P b :=
  (exists_field P b).choose_spec.2.2

def chart : OrbitChart P b (field P b) (Nat.card (roots P b)) :=
  (make_chart P b _ (fixer_eq P b)).some

variable (k : Type) [Field k] [Algebra (RatFunc k) F] [FunctionField k F]

abbrev ground : Algebra (RatFunc k) (field P b) :=
  ((algebraMap F (field P b)).comp (algebraMap (RatFunc k) F)).toAlgebra

theorem global_field :
    let := ground P b k
    FunctionField k (field P b) := by
  let := ground P b k
  exact @Module.Finite.trans (RatFunc k) F (field P b) _ _ _ _
    (@Algebra.toModule (RatFunc k) (field P b) _ _ (ground P b k)) _
    (IsScalarTower.of_algebraMap_eq (R := RatFunc k) (S := F) (A := (field P b)) fun _ => rfl) ‹FunctionField k F› (orbitFinite P b)
