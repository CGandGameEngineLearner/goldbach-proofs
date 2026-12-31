
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Selberg
import Mathlib.RepresentationTheory.Invariants


/-! Non-normal level. A space of K-fixed vectors need not be a G-module.
We restrict the integrated operator on each irreducible to its fixed
vectors and transfer the result to genuine double-coset functions. -/
noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
open LinearMap
open scoped MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (K : Subgroup G) {f : G →₀ ℂ}

def LeftLevel (K : Subgroup G) (f : G →₀ ℂ) : Prop :=
  ∀ k : K, ∀ g, f (k.val * g) = f g

abbrev fixed := Representation.invariants (ρ.comp K.subtype : Representation ℂ K V)

theorem integrated_fixed (hf : LeftLevel K f) (v : V) : integrated ρ f v ∈ fixed ρ K := by
  intro k
  change ρ k.val _ = _
  unfold integrated
  rw [LinearMap.sum_apply, map_sum]
  have hs (a : K) (g : G) (hg : g ∈ f.support) : a.val * g ∈ f.support := by
    rwa [Finsupp.mem_support_iff, hf, ← Finsupp.mem_support_iff]
  apply Finset.sum_nbij' (k.val * ·) ((k⁻¹ : K).val * ·) (hs k) (hs k⁻¹)
  · intro g _
    simp
  · intro g _
    simp
  · intro g _
    rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hf, map_mul]
    rfl

def atLevel (hf : LeftLevel K f) : Module.End ℂ (fixed ρ K) :=
  (LinearMap.codRestrict _ (integrated ρ f) (integrated_fixed ρ K hf)).comp (fixed ρ K).subtype

theorem trace_atLevel [Module.Finite ℂ V] (hf : LeftLevel K f) :
    trace ℂ _ (atLevel ρ K hf) = testTrace ρ f :=
  trace_comp_comm' (fixed ρ K).subtype
    (LinearMap.codRestrict _ (integrated ρ f) (integrated_fixed ρ K hf))

variable (H : Subgroup G)
abbrev DoubleCosets := Quotient (MulAction.orbitRel K (G ⧸ H))

def pull : (DoubleCosets K H → ℂ) →ₗ[ℂ] fixed (translations G (G ⧸ H)) K where
  toFun v := ⟨fun x => v (Quotient.mk'' x), by
    intro k
    funext x
    exact congrArg v (Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨k⁻¹,rfl⟩))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def descend : (DoubleCosets K H → ℂ) ≃ₗ[ℂ] fixed (translations G (G ⧸ H)) K :=
  LinearEquiv.ofBijective (pull K H) (by
    constructor
    · intro v w h
      funext x
      induction x using Quotient.inductionOn' with
      | _ x => exact congrFun (congrArg Subtype.val h) x
    · intro v
      refine ⟨fun x => v.val x.out, Subtype.ext (funext fun x => ?_)⟩
      let y : DoubleCosets K H := Quotient.mk'' x
      obtain ⟨k,h⟩ := MulAction.orbitRel_apply.mp (Quotient.exact' (Quotient.out_eq' y))
      change k.val • x = y.out at h
      change v.val y.out = v.val x
      rw [← h]
      have e : v.val ((k⁻¹ : K).val⁻¹ • x) = v.val x := congrFun (v.property k⁻¹) x
      simpa using e)

def doubleConvolution (hf : LeftLevel K f) : Module.End ℂ (DoubleCosets K H → ℂ) :=
  (descend K H).symm.conj (atLevel (translations G (G ⧸ H)) K hf)

variable [Fintype (G ⧸ H)]

theorem double_kernel (hf : LeftLevel K f) (v : DoubleCosets K H → ℂ) (x : G ⧸ H) :
    doubleConvolution K H hf v (Quotient.mk'' x) =
      ∑ y, automorphicKernel H f x y * v (Quotient.mk'' y) := by
  have e := (descend K H).apply_symm_apply
    (atLevel (translations G (G ⧸ H)) K hf (descend K H v))
  exact (congrFun (congrArg Subtype.val e) x).trans (convolution_kernel H f (descend K H v) x)

theorem double_trace (hf : LeftLevel K f) :
    trace ℂ _ (doubleConvolution K H hf) = ∑ x, automorphicKernel H f x x := by
  rw [doubleConvolution, trace_conj', trace_atLevel, diagonal_trace]

def restrictedTrace (hf : LeftLevel K f) : ℂ := trace ℂ _ (atLevel ρ K hf)

namespace Splitting
variable {ρ} (D : Splitting ρ)

def fixedTrace (i : Fin D.n) (hf : LeftLevel K f) : ℂ :=
  @restrictedTrace G (D.Space i) _ _ (RestrictScalars.module ℂ ℂ[G] (D.summand i))
    (D.block i) K f hf

theorem fixedTrace_eq [Module.Finite ℂ V] (i : Fin D.n) (hf : LeftLevel K f) :
    D.fixedTrace K i hf = D.blockTrace i f :=
  @trace_atLevel G (D.Space i) _ _ (RestrictScalars.module ℂ ℂ[G] (D.summand i))
    (D.block i) K f (D.finite_block i) hf
end Splitting

theorem selberg_level (hf : LeftLevel K f) :
    let D := automorphicSpectrum H
    (∑ π ∈ D.spectrum, (D.multiplicity π : ℂ) * D.fixedTrace K π.out hf) =
      trace ℂ _ (doubleConvolution K H hf) ∧
    trace ℂ _ (doubleConvolution K H hf) =
      ∑' c : Classes H, (volume H c.out : ℂ) * orbitalIntegral f c.out.val := by
  dsimp only
  simp only [Splitting.fixedTrace_eq, double_trace, geometric_unfolding]
  exact ⟨compact_quotient_selberg H f, trivial⟩

end LanglandsAutomorphic.TraceMaassSelberg
