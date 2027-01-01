import PinnedOrbitField
namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

open Whittaker
open scoped Classical
variable {U : GroupModel F n} {ψ : U.adelic →* ℂˣ}
    {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

def PinnedAxes (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (P : PinnedAction D) (U : GroupModel F n) (ψ : U.adelic →* ℂˣ) : Prop :=
  ∀ b : Weight r, SimpleWeight D.target D.borel b →
    let L := field P b
    let d := Nat.card (roots P b)
    let g := underPlace F (E := L)
    (∀ a : roots P b, SimpleWeight D.target D.borel a.val) ∧
    ∃ c : Coordinates g d, c.base = (chart P b).basis.equivFun ∧
    (∀ v, ∃ e : Block g v ≃ₜ+ (Fin d → LocalField v), ⇑e = c.read v) ∧
    ∀ (s : PolySection U d) (A : RadicalData G U), RootProjection s A →
    (∀ v, CoversAt s A v) ∧
    ∀ w, let χ := fun t : LocalField w =>
      component (g w) ψ (s.realize (g w) (c.read (g w) (Pi.single (⟨w,rfl⟩ : Fiber g (g w)) t)))
    (∀ x y, χ (x+y) = χ x * χ y) ∧ ∃ t, χ t ≠ 1

theorem pinned_axes (h : GeometricAxes k G U ψ) : PinnedAxes k P U ψ := by
  intro b hb
  let := ground P b k
  have : FunctionField k (field P b) := global_field P b k
  exact ⟨simple_orbit P b hb,h (field P b) _ (chart P b).basis⟩
