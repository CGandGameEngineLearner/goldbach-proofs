import Modulus157
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

namespace Horosphere
variable (F : Horosphere r N) [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] [LocallyCompactSpace N]

structure SphericalSum (s : Finset I) (U : I → End ℂ (CountingSpace F.Index)) (d : I → ℂ) where
  J : Type
  t : Finset J
  u : I → J → Lattice r
  n : I → J → N
  c : I → J → ℂ
  value : ∀ i ∈ s, d i = ∑ j ∈ t, c i j * F.factor μ (u i j)
  act : ∀ i ∈ s, ∀ (v : CountingSpace F.Index) (q : F.Index), (U i v).val q =
    ∑ j ∈ t, c i j * v.val
      (F.proj (q.1 + u i j) (F.rep q * F.tor q.1 (n i j)))

variable {s : Finset I} {U : I → End ℂ (CountingSpace F.Index)} {d : I → ℂ}

def expansion (h : F.Laws) (D : F.SphericalSum μ s U d) :
    Expansion (F.chart μ) s U d where
  J := D.J
  t := D.t
  u := D.u
  b := fun i j a => F.tor a (D.n i j)
  c := fun i j _ => D.c i j
  w := fun i j => D.c i j * F.factor μ (D.u i j)
  value := D.value
  weight := by
    intro i _ j _ q
    change D.c i j * F.amp μ (q.1 + D.u i j) = _ * F.amp μ q.1
    rw [F.amp_add μ h,mul_assoc]
  act := D.act

#print axioms expansion
