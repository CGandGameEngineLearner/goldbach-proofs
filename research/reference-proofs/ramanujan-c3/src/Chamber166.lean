import Width166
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

structure Chamber where
  m : ℕ
  s : ℕ
  roots : Fin s → Lattice m →ₗ[ℤ] ℤ
  lift : Lattice r → A.Z → Lattice m
  move : W → Lattice m →ₗ[ℤ] Lattice m
  choose : Lattice m → W
  dominant : ∀ v i, 0 ≤ roots i (move (choose v) v)
  pair : Lattice m → SatTorus r → ℂ
  restrict : ∀ a z x, pair (lift a z) x = (A.χ z : ℂ) * monomial x a
  action : ∀ w v x, pair (move w v) x = pair v (P.act w x)

namespace Chamber
variable {A P} (C : A.Chamber P)

def rep (a : Lattice r) (z : A.Z) :=
  C.move (C.choose (C.lift a z)) (C.lift a z)

structure Highest (R : A.Gauge) where
  high : Lattice C.m →ₗ[ℤ] ℤ
  lines : Fin R.d → Lattice C.m →ₗ[ℤ] ℤ
  torus : ∀ a z j, lines j (C.lift a z) = R.wt j a + (R.shift z).toAdd
  perm : W → Equiv.Perm (Fin R.d)
  weyl : ∀ w j v, lines j (C.move w v) = lines (perm w j) v
  first : Fin R.d
  lead : lines first = high
  steps : Fin R.d → Fin C.s → ℕ
  lower : ∀ j, high - lines j = ∑ i, (steps j i) • C.roots i

variable {C} {R : A.Gauge} (H : C.Highest R)
theorem Highest.le (a : Lattice r) (z : A.Z) (j : Fin R.d) :
    H.lines j (C.rep a z) ≤ H.high (C.rep a z) := by
  apply sub_nonneg.mp
  change 0 ≤ (H.high - H.lines j) (C.rep a z)
  rw [H.lower,LinearMap.sum_apply]
  apply Finset.sum_nonneg
  intro i _
  rw [LinearMap.smul_apply,nsmul_eq_mul]
  exact mul_nonneg (Int.natCast_nonneg _) (C.dominant _ _)
#print axioms Highest.le
