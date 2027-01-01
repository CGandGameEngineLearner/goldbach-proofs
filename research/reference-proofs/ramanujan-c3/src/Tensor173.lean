import Product173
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

variable [SFinite μ] [SFinite ν] [SFinite ρ]
def tensorValue (p : Ω → X × Y × Z) (u : Ω → ℂ)
    (v : Lp ℂ 2 μ) (w : Lp ℂ 2 ν) (b : Lp ℂ 2 ρ) (x : Ω) :=
  u x * (v (p x).1 * (w (p x).2.1 * b (p x).2.2))

theorem tensor_inner {p : Ω → X × Y × Z}
    (hp : MeasurePreserving p σ (μ.prod (ν.prod ρ)))
    {u : Ω → ℂ} (hu : ∀ x, conj (u x) * u x = 1)
    (v v' : Lp ℂ 2 μ) (w w' : Lp ℂ 2 ν) (b : Lp ℂ 2 ρ)
    {f g : Ω → ℂ} (hf : f =ᵐ[σ] tensorValue p u v w b)
    (hg : g =ᵐ[σ] tensorValue p u v' w' b) :
    Integrable (fun x => conj (f x) * g x) σ ∧
    (∫ x, conj (f x) * g x ∂σ) =
      ⟪v,v'⟫_ℂ * (⟪w,w'⟫_ℂ * (‖b‖ : ℂ)^2) := by
  have e : (fun x => conj (f x) * g x) =ᵐ[σ] fun x =>
      (conj (v (p x).1) * v' (p x).1) *
        ((conj (w (p x).2.1) * w' (p x).2.1) * (conj (b (p x).2.2) * b (p x).2.2)) := by
    filter_upwards [hf,hg] with x hx hy
    simp only [hx,hy,tensorValue,map_mul]
    rw [mul_mul_mul_comm,hu,one_mul,mul_mul_mul_comm]
    congr 1
    exact mul_mul_mul_comm _ _ _ _
  obtain ⟨hi,eq⟩ := triple_product hp (local_product v v').1 (local_product w w').1
    (local_product b b).1
  refine ⟨hi.congr e.symm,(integral_congr_ae e).trans (eq.trans ?_)⟩
  rw [(local_product v v').2,(local_product w w').2,(local_product b b).2,
    inner_self_eq_norm_sq_to_K]
  rfl
#print axioms tensor_inner
