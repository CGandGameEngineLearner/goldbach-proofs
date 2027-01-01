import Conjectures.LanglandsBridges.Assembly.Core.EquivariantStalk
import Conjectures.LanglandsBridges.Assembly.Core.Seed

noncomputable section
namespace LiuTrace
variable {k K R : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  [Algebra.IsAlgebraic k K] [CommRing R] [Algebra k R]
  {A : Scaling k K (R := R)} {Y : Type}

/-- The geometric trace formula and pullback comparison are explicit inputs.
No rational point with a nonzero trace is given. -/
structure ChartFormula (E : EquivariantStalk A) (B : ComplexData)
    (stalk : Y → ComplexData) where
  n : ℕ
  twist : Fin n → Kˣ
  pt : Fin n → (R →ₐ[k] K)
  fixPt : ∀ i, A.act (twist i) (geo k (pt i)) = pt i
  weight : Fin n → ℂ
  formula : str B = ∑ i, weight i *
    LinearMap.trace ℂ _ (E.twisted (twist i) (pt i) (fixPt i))
  bundle : (R →ₐ[k] k) → Y
  pull : ∀ (y : R →ₐ[k] k) (hy : geo k (basePoint k K y) = basePoint k K y),
    ∃ (e : (E.H (basePoint k K y)).V ≃ₗ[ℂ] (stalk (bundle y)).V) (u : ℂˣ),
      e.conj (E.ordinary _ hy) = (u : ℂ) • ((stalk (bundle y)).P * (stalk (bundle y)).F)

variable {E : EquivariantStalk A} {B : ComplexData} {stalk : Y → ComplexData}

theorem ChartFormula.point [IsAlgClosed K] (C : ChartFormula E B stalk) (hn : str B ≠ 0) :
    ∃ y : R →ₐ[k] k, str (stalk (C.bundle y)) ≠ 0 := by
  rw [C.formula] at hn
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨y,hy,h⟩ := E.rational_trace (C.twist i) (C.pt i) (C.fixPt i)
  obtain ⟨e,u,he⟩ := C.pull y hy
  refine ⟨y,?_⟩
  intro hz
  apply hi
  unfold str at hz
  rw [h,← LinearMap.trace_conj' (E.ordinary _ hy) e,he,map_smul,hz,smul_zero,mul_zero]

/-- Two specializations with a gluing step, as in the nodal case.
The two comparison maps may be chain homotopy equivalences. -/
structure ChartRoute (E : EquivariantStalk A) (stalk : Y → ComplexData) where
  generic : ComplexData
  nodal : ComplexData
  normalized : ComplexData
  special : ComplexData
  first : Specialization generic nodal
  glue : Gluing nodal normalized
  second : Specialization normalized special
  chart : ChartFormula E special stalk

theorem ChartRoute.point [IsAlgClosed K] (C : ChartRoute E stalk) (h : GenericInput C.generic) :
    ∃ y : R →ₐ[k] k, str (stalk (C.chart.bundle y)) ≠ 0 := by
  apply C.chart.point
  rw [← C.second.preserve]
  apply C.glue.nonzero
  rw [← C.first.preserve]
  exact h.nonzero
end LiuTrace
#print axioms LiuTrace.ChartRoute.point
