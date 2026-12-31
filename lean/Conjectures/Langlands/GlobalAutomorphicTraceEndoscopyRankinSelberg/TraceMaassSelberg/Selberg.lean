
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Orbital
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Splitting


noncomputable section
namespace LanglandsAutomorphic.TraceMaassSelberg
open LinearMap
open scoped MonoidAlgebra Classical

/-- Trace on a finite direct sum, proved by resolving the identity into
coordinate inclusions and projections and cycling each term. -/
theorem trace_coordinates {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (B : ι → Type) [∀ i, AddCommGroup (B i)] [∀ i, Module ℂ (B i)]
    (e : V ≃ₗ[ℂ] ((i : ι) → B i)) (A : Module.End ℂ V)
    (a : ∀ i, Module.End ℂ (B i)) (h : ∀ v i, e (A v) i = a i (e v i)) :
    trace ℂ V A = ∑ i, trace ℂ (B i) (a i) := by
  have := Module.Finite.equiv e
  let u := fun i => LinearMap.single ℂ B i
  let p := fun i => LinearMap.proj (R := ℂ) (φ := B) i
  have split : e.conj A = ∑ i, u i ∘ₗ (a i ∘ₗ p i) := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply, ← LinearMap.sum_single_apply B (e.conj A x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearEquiv.conj_apply_apply, h, e.apply_symm_apply]
    rfl
  rw [← trace_conj' A e, split, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have := Module.Finite.of_surjective (p i) (LinearMap.proj_surjective _)
  rw [trace_comp_comm']
  congr 1
  ext x
  simp [u, p]

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

namespace Splitting
variable (D : Splitting ρ)

def isoCopies : Setoid (Fin D.n) where
  r i j := Nonempty (Representation.Equiv (D.block i) (D.block j))
  iseqv := ⟨fun _ => ⟨Representation.Equiv.refl _⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

abbrev Types := Quotient D.isoCopies

def typeOf (i : Fin D.n) : D.Types := Quotient.mk _ i

def spectrum : Finset D.Types := Finset.univ.image D.typeOf

def multiplicity (π : D.Types) : ℕ := (Finset.univ.filter fun i => D.typeOf i = π).card

theorem multiplicity_pos (π : D.Types) : 0 < D.multiplicity π :=
  Finset.card_pos.mpr ⟨π.out, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq' π⟩⟩

def blockTrace (i : Fin D.n) (f : G →₀ ℂ) : ℂ :=
  @testTrace G (D.Space i) _ _ (RestrictScalars.module ℂ ℂ[G] (D.summand i)) (D.block i) f

theorem block_expansion (i : Fin D.n) (f : G →₀ ℂ) :
    D.blockTrace i f = ∑ g ∈ f.support, f g * trace ℂ (D.Space i) (D.block i g) :=
  @trace_expansion G (D.Space i) _ _ (RestrictScalars.module ℂ ℂ[G] (D.summand i))
    (D.block i) f

theorem iso_trace (f : G →₀ ℂ) {i j : Fin D.n} (h : D.typeOf i = D.typeOf j) :
    D.blockTrace i f = D.blockTrace j f := by
  obtain ⟨e⟩ : Nonempty (Representation.Equiv (D.block i) (D.block j)) := Quotient.exact h
  rw [block_expansion, block_expansion]
  apply Finset.sum_congr rfl
  intro g _
  rw [← e.conj_apply_self]
  exact congrArg (f g * ·) (@trace_conj' ℂ _ (D.Space i) _
    (RestrictScalars.module ℂ ℂ[G] (D.summand i)) (D.Space j) _
    (RestrictScalars.module ℂ ℂ[G] (D.summand j)) (D.block i g) e.toLinearEquiv).symm

theorem spectral_trace [Module.Finite ℂ V] (f : G →₀ ℂ) :
    testTrace ρ f = ∑ π ∈ D.spectrum, (D.multiplicity π : ℂ) * D.blockTrace π.out f := by
  have decomposed : testTrace ρ f = ∑ i, D.blockTrace i f := by
    simp only [block_expansion, trace_expansion]
    rw [Finset.sum_comm (s := Finset.univ)]
    apply Finset.sum_congr rfl
    intro g _
    rw [← Finset.mul_sum]
    congr 1
    exact @trace_coordinates _ _ _ _ _ _ D.Space _
      (fun i => RestrictScalars.module ℂ ℂ[G] (D.summand i)) D.coordinates (ρ g)
      (fun i => D.block i g) (D.intertwines g)
  rw [decomposed]
  symm
  apply Finset.sum_image'
  intro i _
  have e : D.typeOf (D.typeOf i).out = D.typeOf i := Quotient.out_eq' _
  rw [← Finset.sum_congr (s₁ := Finset.univ.filter fun j => D.typeOf j = D.typeOf i)
    (f := fun _ => D.blockTrace (D.typeOf i).out f) rfl
    (fun j hj => D.iso_trace f (e.trans (Finset.mem_filter.mp hj).2.symm))]
  simp [multiplicity]

end Splitting

/-- The splitting is constructed once for the whole Hecke algebra. -/
def automorphicSpectrum (H : Subgroup G) [Fintype (G ⧸ H)] :
    Splitting (translations G (G ⧸ H)) :=
  Classical.choice (splitting_exists _ (permutation_semisimple G (G ⧸ H)))

theorem compact_quotient_selberg (H : Subgroup G) [Fintype (G ⧸ H)] (f : G →₀ ℂ) :
    let D := automorphicSpectrum H
    (∑ π ∈ D.spectrum, (D.multiplicity π : ℂ) * D.blockTrace π.out f) =
      ∑' c : Classes H, (volume H c.out : ℂ) * orbitalIntegral f c.out.val := by
  dsimp only
  rw [← Splitting.spectral_trace, diagonal_trace, geometric_unfolding]

end LanglandsAutomorphic.TraceMaassSelberg
