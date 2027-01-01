import Unique159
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

structure Parts (g : G) where
  n : N
  a : Lattice r
  z : A.Z
  k : A.K
  eq : g = A.point n a * z.val * k.val

def parts (g : G) : A.Parts g := Classical.choice (by
  obtain ⟨n,a,z,k,e⟩ := A.cover g
  exact ⟨⟨n,a,z,k,e⟩⟩)

def idx (g : G) := F.proj (A.parts g).a (A.parts g).n
def eval (v : CountingSpace F.Index) (g : G) : ℂ :=
  (A.χ (A.parts g).z : ℂ) * v.val (A.idx g)
def base (q : F.Index) := A.point (F.rep q) q.1

theorem spec {g : G} {n : N} {a : Lattice r} {z : A.Z} {k : A.K}
    (h : g = A.point n a * z.val * k.val) :
    A.idx g = F.proj a n ∧ A.χ (A.parts g).z = A.χ z :=
  A.unique ((A.parts g).eq.symm.trans h)

theorem clean (n : N) (a : Lattice r) :
    A.idx (A.point n a) = F.proj a n ∧ A.χ (A.parts (A.point n a)).z = 1 := by
  simpa using A.spec (g := A.point n a) (n := n) (a := a) (z := 1) (k := 1) (by simp)

theorem at_point (v : CountingSpace F.Index) (n : N) (a : Lattice r) :
    A.eval v (A.point n a) = v.val (F.proj a n) := by
  rw [eval,(A.clean n a).1,(A.clean n a).2,Units.val_one,one_mul]

theorem at_base (v : CountingSpace F.Index) (q : F.Index) : A.eval v (A.base q) = v.val q := by
  rw [base,A.at_point,F.section_eq]

#print axioms spec
#print axioms at_base
