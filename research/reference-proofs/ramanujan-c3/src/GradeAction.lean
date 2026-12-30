import DiagonalGrade
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (u : (End ℂ V)ˣ)


theorem commutes_root (A E : End ℂ V) (n : ℕ) (hn : E^n = 0)
    (h : ∀ t, Commute A (truncated n E t)) : Commute A E := by
  have hv := truncVelocity E n hn
  have ha := Velocity.const A
  have he := (ha.mul hv).unique ((hv.mul ha).congr (Filter.Eventually.of_forall fun t => (h t).eq))
  change A * E = E * A
  simpa only [zero_mul,mul_zero,zero_add,add_zero] using he

def GradeAction (A : End ℂ V) : Prop :=
  Commute A P.N ∧
  ∀ (x : V) (j : ℕ) (a : ℂ), P.N x = 0 → x ∈ LinearMap.range (P.N^j) →
    A x = a • x → (P.r D.frob).val.val x - (a * (D.half D.frob : ℂ)^j) • x ∈
      LinearMap.range (P.N^(j+1))
