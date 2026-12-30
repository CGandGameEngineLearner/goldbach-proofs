import Level163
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

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (π : G →* End ℂ E) (x : E) (hx : ∀ k ∈ A.K, π k x = x)

include μ hx in
theorem global_adjoint [μ.IsInvInvariant] (hu : IsUnitaryAction π) (b : A.bi) :
    ⟪A.applyK π x b,x⟫_ℂ = ⟪x,A.applyK π x (A.adj ho hc b)⟫_ℂ := by
  let c := A.adj ho hc b
  let f := fun q => ⟪A.kernelValue π x b q,x⟫_ℂ
  let g := fun q => ⟪x,A.kernelValue π x c q⟫_ℂ
  have h : (∫ a : G, f ↑a ∂μ) = ∫ a : G, g ↑a ∂μ := by
    rw [← integral_inv_eq_self (fun a : G => f ↑a) μ]
    exact integral_congr_ae (Eventually.of_forall (A.kernel_pair π x hx ho hc hu b))
  have hf (q) (hq : q ∉ b.val.support) : f q = 0 := by
    simp only [f,A.kernel_off π x b q hq,inner_zero_left]
  have hg (q) (hq : q ∉ c.val.support) : g q = 0 := by
    simp only [g,A.kernel_off π x c q hq,inner_zero_right]
  rw [A.coset_integral ho hc μ f _ hf,A.coset_integral ho hc μ g _ hg] at h
  have hp : 0 < μ.real (A.K : Set G) :=
    ENNReal.toReal_pos (ho.measure_pos μ ⟨1,A.K.one_mem⟩).ne' (hc.measure_lt_top (μ := μ)).ne
  rw [applyK,applyK,sum_inner,inner_sum]
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne') h
#print axioms global_adjoint
