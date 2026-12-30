import Scale165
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

variable [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N]
  (μ : Measure N) [μ.IsHaarMeasure] [LocallyCompactSpace N]

omit [LocallyCompactSpace N] in
def sectionValue (x : SatTorus r) (g : G) : ℂ :=
  (A.χ (A.parts g).z : ℂ) * weight (F := F) μ x (A.parts g).a

omit [LocallyCompactSpace N] in
theorem section_read (x : SatTorus r) (n : N) (a : Lattice r) (z : A.Z) (k : A.K) :
    A.sectionValue μ x (A.point n a * z.val * k.val) = (A.χ z : ℂ) * weight (F := F) μ x a := by
  obtain ⟨hi,hz⟩ := A.spec (n := n) (a := a) (z := z) (k := k) rfl
  have ha : (A.parts (A.point n a * z.val * k.val)).a = a := congrArg Sigma.fst hi
  rw [sectionValue,hz,ha]

omit [LocallyCompactSpace N] in
theorem section_right (x : SatTorus r) (g : G) (k : A.K) :
    A.sectionValue μ x (g*k.val) = A.sectionValue μ x g := by
  obtain ⟨n,a,z,l,hg⟩ := A.cover g
  rw [show g = A.point n a * z.val * l.val from hg,mul_assoc _ l.val,← Subgroup.coe_mul,A.section_read,A.section_read]

theorem section_left (h : F.Laws) (x : SatTorus r) (n : N) (a : Lattice r) (z : A.Z) (g : G) :
    A.sectionValue μ x (A.point n a * z.val * g) =
      ((A.χ z : ℂ) * weight (F := F) μ x a) * A.sectionValue μ x g := by
  obtain ⟨m,b,w,k,hg⟩ := A.cover g
  rw [show g = A.point m b * w.val * k.val from hg,A.section_read,← mul_assoc,← mul_assoc, mul_assoc (A.point n a) z.val,
    ← A.comm z,← mul_assoc,A.prod,mul_assoc _ z.val,← Subgroup.coe_mul,A.section_read,
    map_mul,Units.val_mul,weight_add μ h,mul_mul_mul_comm]
#print axioms section_left
