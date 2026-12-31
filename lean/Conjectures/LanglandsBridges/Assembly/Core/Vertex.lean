import Conjectures.LanglandsBridges.Assembly.Core.Specialize

noncomputable section
open scoped Classical
namespace LiuTrace

/-- Basis adapted to the filtration of 24.6. The vertex stalks may have
different dimensions, and off-diagonal terms of lower filtration degree
need not vanish. The filtration is defined before choosing the level of the double quotient. -/
structure Filtration (B : ComplexData) where
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  p : Equiv.Perm I
  dim : Finset I → ℕ
  basis : Module.Basis (Σ s, Fin (dim s)) ℂ B.V
  filtration : ∀ s t i j, s.card ≤ t.card → t ≠ s.map p.toEmbedding →
    LinearMap.toMatrix basis basis (B.P * B.F) ⟨t,i⟩ ⟨s,j⟩ = 0

attribute [instance] Filtration.fi Filtration.di
variable {Y : Type} {B : ComplexData} {stalk : Y → ComplexData}

def Filtration.block (v : Filtration B) (s : Finset v.I) : ℂ :=
  ∑ i, LinearMap.toMatrix v.basis v.basis (B.P * B.F) ⟨s,i⟩ ⟨s,i⟩

theorem Filtration.exists_vertex (v : Filtration B) (h : str B ≠ 0) :
    ∃ s : Finset v.I, s.map v.p.toEmbedding = s ∧ v.block s ≠ 0 := by
  unfold str at h
  rw [LinearMap.trace_eq_matrix_trace ℂ v.basis,Matrix.trace,Fintype.sum_sigma] at h
  obtain ⟨s,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [Matrix.diag_apply] at hs
  have fixed : s.map v.p.toEmbedding = s := by
    by_contra he
    exact hs (Finset.sum_eq_zero fun i _ => v.filtration s s i i le_rfl (Ne.symm he))
  exact ⟨s,fixed,hs⟩

/-- Choose the vertex on the special fibre, before specifying a level or
a lift. A single lift suffices in Step 4 of Proposition 24.6. -/
def Filtration.vertex (v : Filtration B) (h : str B ≠ 0) : Finset v.I :=
  Classical.choose (v.exists_vertex h)

theorem Filtration.fixed (v : Filtration B) (h : str B ≠ 0) :
    (v.vertex h).map v.p.toEmbedding = v.vertex h ∧ v.block (v.vertex h) ≠ 0 :=
  Classical.choose_spec (v.exists_vertex h)

def Filtration.Lifts (v : Filtration B) (st : Y → ComplexData) : Prop :=
  ∀ h : str B ≠ 0,
    let s := v.vertex h
    ∃ (y : Y) (e : Module.Basis (Fin (v.dim s)) ℂ (st y).V) (sign : ℂ),
    ∀ i j, LinearMap.toMatrix v.basis v.basis (B.P * B.F) ⟨s,i⟩ ⟨s,j⟩ =
      sign * LinearMap.toMatrix e e ((st y).P * (st y).F) i j

theorem Filtration.point (v : Filtration B) (h : str B ≠ 0) (lift : v.Lifts stalk) :
    ∃ y, str (stalk y) ≠ 0 := by
  obtain ⟨y,e,sign,he⟩ := lift h
  refine ⟨y,?_⟩
  intro hz
  apply (v.fixed h).2
  unfold block
  calc
    _ = sign * str (stalk y) := by
      unfold str
      rw [LinearMap.trace_eq_matrix_trace ℂ e,Matrix.trace,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => he i i
    _ = 0 := by rw [hz,mul_zero]

/-- Input still required from the geometry of the two specializations,
the gluing isomorphism and the vertex filtration. -/
structure Route (stalk : Y → ComplexData) where
  generic : ComplexData
  nodal : ComplexData
  normalized : ComplexData
  special : ComplexData
  first : Specialization generic nodal
  glue : Gluing nodal normalized
  second : Specialization normalized special
  vertices : Filtration special
  lift : vertices.Lifts stalk

theorem Route.nonzero (r : Route stalk) (h : str r.generic ≠ 0) :
    (fun y => str (stalk y)) ≠ 0 := by
  have hs : str r.special ≠ 0 := by
    rw [← r.second.preserve]
    exact r.glue.nonzero (r.first.preserve ▸ h)
  obtain ⟨y,hy⟩ := r.vertices.point hs r.lift
  exact fun hz => hy (congrFun hz y)

end LiuTrace
#print axioms LiuTrace.Route.nonzero
