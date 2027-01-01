
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.FiniteSupport.Basic


/-! Counting Haar measure, trivial compact open level. We index Γx by x⁻¹Γ.
No finiteness assumption on G or Γ is needed. -/
noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
open LinearMap

variable {G X V : Type} [Group G] [MulAction G X] [AddCommGroup V] [Module ℂ V]

def translations (G X : Type) [Group G] [MulAction G X] : Representation ℂ G (X → ℂ) where
  toFun g :=
    { toFun := fun v x => v (g⁻¹ • x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext v x; change v ((1 : G)⁻¹ • x) = v x; simp
  map_mul' a b := by
    ext v x
    change v ((a * b)⁻¹ • x) = v (b⁻¹ • a⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

def integrated (ρ : Representation ℂ G V) (f : G →₀ ℂ) : Module.End ℂ V :=
  ∑ g ∈ f.support, f g • ρ g

def testTrace (ρ : Representation ℂ G V) (f : G →₀ ℂ) : ℂ :=
  trace ℂ V (integrated ρ f)

theorem trace_expansion (ρ : Representation ℂ G V) (f : G →₀ ℂ) :
    testTrace ρ f = ∑ g ∈ f.support, f g * trace ℂ V (ρ g) := by
  simp [testTrace, integrated]

def automorphicKernel (H : Subgroup G) (f : G →₀ ℂ) (x y : G ⧸ H) : ℂ :=
  ∑' γ : H, f (x.out * γ.val * y.out⁻¹)

theorem kernel_summable (H : Subgroup G) (f : G →₀ ℂ) (x y : G ⧸ H) :
    Summable (fun γ : H => f (x.out * γ.val * y.out⁻¹)) := by
  apply summable_of_hasFiniteSupport
  exact f.hasFiniteSupport.comp_of_injective (g := fun γ : H => x.out * γ.val * y.out⁻¹)
    (fun _ _ h => Subtype.ext (mul_left_cancel (mul_right_cancel h)))

def cosetChart (H : Subgroup G) : (G ⧸ H) × H ≃ G :=
  Equiv.ofBijective (fun p => p.1.out * p.2.val) (by
    have key (x : G ⧸ H) (h : H) : ((x.out * h.val : G) : G ⧸ H) = x :=
      (QuotientGroup.mk_mul_of_mem _ h.property).trans (Quotient.out_eq' x)
    constructor
    · rintro ⟨x,h⟩ ⟨y,k⟩ e
      change x.out * h.val = y.out * k.val at e
      have : x = y := by rw [← key x h, e, key]
      subst y
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
    · intro g
      have he : (((g : G ⧸ H).out : G) : G ⧸ H) = g := Quotient.out_eq' _
      exact ⟨(g, ⟨_, QuotientGroup.eq.mp he⟩), mul_inv_cancel_left _ _⟩)

/-- A partition of G adapted to the row of the automorphic kernel. -/
def rowEquiv (H : Subgroup G) (x : G ⧸ H) : (G ⧸ H) × H ≃ G :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.inv H)).trans
    (cosetChart H)).trans
    ((Equiv.inv G).trans (Equiv.mulLeft x.out))

theorem rowEquiv_apply (H : Subgroup G) (x y : G ⧸ H) (γ : H) :
    rowEquiv H x (y, γ) = x.out * γ.val * y.out⁻¹ := by
  change x.out * (y.out * (γ⁻¹ : H).val)⁻¹ = _
  rw [Subgroup.coe_inv, mul_inv_rev, inv_inv, mul_assoc]

theorem rowEquiv_translate (H : Subgroup G) (x y : G ⧸ H) (γ : H) :
    (rowEquiv H x (y, γ))⁻¹ • x = y := by
  rw [rowEquiv_apply]
  calc
    _ = ((x.out * γ.val * y.out⁻¹)⁻¹ • (x.out : G ⧸ H)) :=
      congrArg _ (Quotient.out_eq' x).symm
    _ = ((y.out * (γ⁻¹ : H).val : G) : G ⧸ H) := by
      change (((x.out * γ.val * y.out⁻¹)⁻¹ * x.out : G) : G ⧸ H) = _
      simp [mul_assoc]
    _ = y := by rw [QuotientGroup.mk_mul_of_mem _ (γ⁻¹).property]; exact Quotient.out_eq' y

theorem convolution_apply (f : G →₀ ℂ) (v : X → ℂ) (x : X) :
    integrated (translations G X) f v x = ∑' g, f g * v (g⁻¹ • x) := by
  rw [tsum_eq_sum (s := f.support) (fun g hg => by
    rw [Finsupp.notMem_support_iff.mp hg, zero_mul])]
  unfold integrated
  rw [LinearMap.sum_apply, Finset.sum_apply]
  rfl

variable (H : Subgroup G) [Fintype (G ⧸ H)]

theorem convolution_kernel (f : G →₀ ℂ) (v : G ⧸ H → ℂ) (x : G ⧸ H) :
    integrated (translations G (G ⧸ H)) f v x =
      ∑ y, automorphicKernel H f x y * v y := by
  let w : G → ℂ := fun g => f g * v (g⁻¹ • x)
  have hw : Summable w := summable_of_ne_finset_zero (s := f.support) fun g hg => by
    simp [w, Finsupp.notMem_support_iff.mp hg]
  have he : Summable (fun p => w (rowEquiv H x p)) := (rowEquiv H x).summable_iff.mpr hw
  rw [convolution_apply, ← (rowEquiv H x).tsum_eq w, he.tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro y _
  simp only [automorphicKernel, ← tsum_mul_right, w, rowEquiv_translate]
  simp only [rowEquiv_apply]

theorem diagonal_trace (f : G →₀ ℂ) :
    testTrace (translations G (G ⧸ H)) f = ∑ x, automorphicKernel H f x x := by
  classical
  rw [testTrace, trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (G ⧸ H)), Matrix.trace]
  simp [Matrix.diag_apply, convolution_kernel,
    Pi.single_apply]

end LanglandsAutomorphic.TraceMaassSelberg
