import Orbit166
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

namespace Iw
variable (A : Iw F G)

variable {W : Type} [Group W] (P : WeylAction r W)

namespace Chamber
variable {A P} (C : A.Chamber P)

structure Tests where
  count : ℕ
  gauge : Fin count → A.Gauge
  highest : ∀ i, C.Highest (gauge i)
  span : ∀ j : Fin C.m, ∃ (n : ℤ) (c : Fin count → ℤ), n ≠ 0 ∧
    ∀ v : Lattice C.m, n * v j = ∑ i, c i * (highest i).high v

variable {C} (T : C.Tests)

theorem Tests.determine (a b : Lattice r) (z : A.Z)
    (h : ∀ i, (T.gauge i).level b z = (T.gauge i).level a 1) :
    C.rep b z = C.rep a 1 := by
  funext j
  obtain ⟨n,c,hn,he⟩ := T.span j
  apply mul_left_cancel₀ hn
  rw [he,he]
  apply Finset.sum_congr rfl
  intro i _
  rw [Highest.at_rep,Highest.at_rep,h]

def Tests.height (a : Lattice r) : ℕ := ∑ i, (T.gauge i).width a

#print axioms Tests.determine
