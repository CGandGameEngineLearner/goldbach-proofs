import Contract157
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

structure Horosphere (r : ℕ) (N : Type) [Group N] [TopologicalSpace N] where
  D : Contraction N
  tor : Lattice r → N ≃ₜ* N
  phase : Lattice r → ℂ
  unit : ∀ a, ‖phase a‖ = 1

namespace Horosphere
variable (F : Horosphere r N)
def K (a : Lattice r) : Subgroup N :=
  F.D.U.comap (F.tor a).symm.toMulEquiv.toMonoidHom

theorem op (a : Lattice r) : IsOpen (F.K a : Set N) :=
  F.D.op.preimage (F.tor a).symm.continuous

theorem cmp (a : Lattice r) : IsCompact (F.K a : Set N) :=
  (F.tor a).symm.toHomeomorph.isCompact_preimage.mpr F.D.cmp

abbrev Index := Σ a : Lattice r, N ⧸ F.K a
def proj (a : Lattice r) (g : N) : F.Index := ⟨a,↑g⟩
def rep (q : F.Index) : N := q.2.out

theorem section_eq (q : F.Index) : F.proj q.1 (F.rep q) = q := by
  rcases q with ⟨a,x⟩
  exact congrArg (Sigma.mk a) (Quotient.out_eq x)

theorem same (a : Lattice r) (g h : N) : F.proj a g = F.proj a h ↔ g⁻¹*h ∈ F.K a := by
  simp [proj,QuotientGroup.eq]

theorem fiber_eq {a : Lattice r} (q : F.Index) (hq : q.1 = a) :
    (F.proj a) ⁻¹' {q} = (fun g => (F.rep q)⁻¹*g) ⁻¹' (F.K a : Set N) := by
  subst a
  ext g
  change F.proj q.1 g = q ↔ (F.rep q)⁻¹*g ∈ F.K q.1
  rw [eq_comm,← F.same,F.section_eq]

#print axioms fiber_eq
#print axioms cmp
