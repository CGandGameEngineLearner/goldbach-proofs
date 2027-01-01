import Conjectures.LanglandsBridges.Assembly.Core.JointTests
import Conjectures.LanglandsBridges.Assembly.Core.Radical
import Conjectures.LanglandsBridges.Assembly.Core.ChartPoint

open LiuPairCount LiuMass LiuSynthesis LiuTrace
open scoped Classical
noncomputable section
namespace LiuAssembly
variable {G I P : Type} [Group G] (Γ M : Subgroup G) [TopologicalSpace G] [IsTopologicalGroup G]
  (D : P → RadicalData Γ) (ho : IsOpen (M : Set G))
  (c : I → ℂ) (n : I → ℕ) (b : ∀ i, Fin (n i) → G)

def scalarCheck (f : Q Γ M → ℂ) : ((P ⊕ I) × G) → Prop
  | (.inl p,g) => (D p).average M ho (fun x => f (cls Γ M x)) g = 0
  | (.inr i,g) => ∑ j, f (cls Γ M (g * b i j)) = c i * f (cls Γ M g)

theorem jointAverage (S : Finset (Q Γ M)) :
    ∃ T : Finset ((P ⊕ I) × G), T.card ≤ S.card ∧
      ∀ f ∈ supportedLevel Γ M S,
      (∀ z ∈ T, scalarCheck Γ M D ho c n b f z) ↔
      (fun g => f (cls Γ M g)) ∈ fixedKernel (fun p => (D p).period) M ∧
      ∀ i g, ∑ j, f (cls Γ M (g * b i j)) = c i * f (cls Γ M g) := by
  obtain ⟨T,hT,h⟩ := jointTests Γ M (fun p => (D p).period) ho c n b S
  refine ⟨T,hT,fun f hf => ?_⟩
  rw [← h f hf]
  refine forall_congr' fun z => forall_congr' fun _ => ?_
  rcases z with ⟨p|i,g⟩
  · simp only [scalarCheck]
    rw [(D p).average_eq M ho (fun x => f (cls Γ M x)) (liftLevel Γ M ho f).property
      (fun k hk x => congrArg f (cr Γ M k hk x))]
    rfl
  · exact sub_eq_zero.symm

def cutTrace (S : Finset (Q Γ M)) (stalk : Q Γ M → ComplexData) (x : Q Γ M) : ℂ :=
  if x ∈ S then str (stalk x) else 0

variable {k L R : Type} [Field k] [Fintype k] [Field L] [Algebra k L]
  [Algebra.IsAlgebraic k L] [CommRing R] [Algebra k R]
  {A : Scaling k L (R := R)} {E : EquivariantStalk A}

/-- The chosen bundle fixes the nonzero coordinate before any equations
are selected. No global support claim for the original trace is needed. -/
theorem chartChecks [IsAlgClosed L] (stalk : Q Γ M → ComplexData)
    (route : ChartRoute E stalk) (seed : GenericInput route.generic) (S : Finset (Q Γ M)) :
    ∃ (y : R →ₐ[k] k) (T : Finset ((P ⊕ I) × G)), T.card ≤ S.card + 1 ∧
      let f := cutTrace Γ M (insert (route.chart.bundle y) S) stalk
      (fun g => f (cls Γ M g)) ≠ 0 ∧
      ((∀ z ∈ T, scalarCheck Γ M D ho c n b f z) ↔
        (fun g => f (cls Γ M g)) ∈ fixedKernel (fun p => (D p).period) M ∧
        ∀ i g, ∑ j, f (cls Γ M (g * b i j)) = c i * f (cls Γ M g)) := by
  obtain ⟨y,hy⟩ := route.point seed
  let x := route.chart.bundle y
  obtain ⟨T,hT,h⟩ := jointAverage Γ M D ho c n b (insert x S)
  refine ⟨y,T,hT.trans (Finset.card_insert_le _ _),?_,h _ ?_⟩
  · intro hz
    have eq := congrFun hz x.out
    change cutTrace Γ M (insert x S) stalk (cls Γ M x.out) = 0 at eq
    rw [show cls Γ M x.out = x from DoubleCoset.out_eq' x,cutTrace,ite_eq_left (Finset.mem_insert_self _ _)] at eq
    exact hy eq
  · intro z hz
    exact ite_eq_right hz
end LiuAssembly
#print axioms LiuAssembly.chartChecks
