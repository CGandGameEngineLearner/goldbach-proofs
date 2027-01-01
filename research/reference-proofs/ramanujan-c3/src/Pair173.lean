import Tensor173
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open MeasureTheory Set Filter Topology
open scoped Pointwise InnerProductSpace ComplexConjugate Classical
noncomputable section
variable {A B : Type} [Group A] [Group B]

open Module
variable {I J E H L : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup L] [InnerProductSpace ℂ L]


variable {X Y Z Ω : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace Ω] {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} {σ : Measure Ω}

structure ProductChart (Ω : Type) [MeasurableSpace Ω] (σ : Measure Ω) where
  X : Type
  Y : Type
  Z : Type
  [mx : MeasurableSpace X]
  [my : MeasurableSpace Y]
  [mz : MeasurableSpace Z]
  μ : Measure X
  ν : Measure Y
  ρ : Measure Z
  [sx : SFinite μ]
  [sy : SFinite ν]
  [sz : SFinite ρ]
  p : Ω → X × Y × Z
  prod : MeasurePreserving p σ (μ.prod (ν.prod ρ))
  u : Ω → ℂ
  phase : ∀ x, conj (u x) * u x = 1
  b : Lp ℂ 2 ρ
  nz : b ≠ 0

attribute [local instance] ProductChart.mx ProductChart.my ProductChart.mz
  ProductChart.sx ProductChart.sy ProductChart.sz

structure LocalBatch (μ : Measure X) (s : Finset I) (T : I → End ℂ E) (v : E) where
  vec : Option ↥s → Lp ℂ 2 μ
  realises : ∀ i j, ⟪vec i,vec j⟫_ℂ = ⟪batchVector s T v i,batchVector s T v j⟫_ℂ
  nz : vec none ≠ 0

variable [MeasurableSpace A] {m : Measure A}

def TensorPair (Γ : Subgroup A) (m : Measure A) (D S : Set A) (u : Γ → A → ℂ)
    (ev : H → A → ℂ) (s : Finset I) (T : I → End ℂ E) (v : E) (R : I → End ℂ H)
    (t : Finset J) (U : J → End ℂ L) (z : L) (Q : J → End ℂ H) (w : H) : Prop :=
  ∃ (P : ProductChart A m) (a : LocalBatch P.μ s T v) (b : LocalBatch P.ν t U z)
    (f : Option ↥s → A → ℂ) (g : Option ↥t → A → ℂ),
    (∀ i, Function.support (f i) ⊆ S) ∧
    (∀ j, Function.support (g j) ⊆ S) ∧
    (∀ i, ev (batchVector s R w i) =ᵐ[m.restrict D] periodSum u (f i)) ∧
    (∀ j, ev (batchVector t Q w j) =ᵐ[m.restrict D] periodSum u (g j)) ∧
    (∀ i, f i =ᵐ[m] tensorValue P.p P.u (a.vec i) (b.vec none) P.b) ∧
    (∀ j, g j =ᵐ[m] tensorValue P.p P.u (a.vec none) (b.vec j) P.b)

theorem period_of_tensor {Γ : Subgroup A} {D S : Set A} {u : Γ → A → ℂ}
    {ev : H → A → ℂ} {s : Finset I} {T : I → End ℂ E} {v : E} {R : I → End ℂ H}
    {t : Finset J} {U : J → End ℂ L} {z : L} {Q : J → End ℂ H} {w : H}
    (h : TensorPair Γ m D S u ev s T v R t U z Q w) :
    PeriodBatch Γ m D S u ev s T v R w ∧ PeriodBatch Γ m D S u ev t U z Q w := by
  obtain ⟨P,a,b,f,g,hs,ht,he,hd,hf,hg⟩ := h
  constructor
  · refine ⟨f,‖b.vec none‖ * ‖P.b‖,mul_pos (norm_pos_iff.mpr b.nz)
      (norm_pos_iff.mpr P.nz),hs,he,fun i j => ?_⟩
    obtain ⟨hi,eq⟩ := tensor_inner P.prod P.phase _ _ _ _ _ (hf i) (hf j)
    refine ⟨hi,eq.trans ?_⟩
    rw [a.realises,inner_self_eq_norm_sq_to_K,Complex.ofReal_mul,mul_pow,mul_comm]
    rfl
  · refine ⟨g,‖a.vec none‖ * ‖P.b‖,mul_pos (norm_pos_iff.mpr a.nz)
      (norm_pos_iff.mpr P.nz),ht,hd,fun i j => ?_⟩
    obtain ⟨hi,eq⟩ := tensor_inner P.prod P.phase _ _ _ _ _ (hg i) (hg j)
    refine ⟨hi,eq.trans ?_⟩
    rw [b.realises,inner_self_eq_norm_sq_to_K,Complex.ofReal_mul,mul_pow,
      mul_comm ⟪batchVector t U z i,batchVector t U z j⟫_ℂ,← mul_assoc]
    rfl
#print axioms period_of_tensor
