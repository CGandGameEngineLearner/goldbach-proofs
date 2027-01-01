import Two167
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical

namespace Resolution
variable [FiniteDimensional ℂ E]

def liftAux167 (K S : Type) [Field K] [CommRing S] [IsDomain S] [Algebra K S]
    [Algebra K ℂ] [Algebra.IsIntegral K S] : S →ₐ[K] ℂ := IsAlgClosed.lift

theorem extend_scalar {B : Type} [CommRing B] [Algebra ℂ B]
    (D : Subalgebra ℂ B) [Algebra.IsIntegral D B] (f : D →ₐ[ℂ] ℂ) :
    ∃ g : B →ₐ[ℂ] ℂ, ∀ x : D, g x = f x := by
  have hmax : (RingHom.ker f).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective f fun z => ⟨algebraMap ℂ D z,f.commutes z⟩
  have hle : RingHom.ker (algebraMap D B) ≤ RingHom.ker f := by
    intro x hx
    have he : x = 0 := Subtype.ext hx
    rw [he]
    exact Ideal.zero_mem _
  obtain ⟨Q,hQ,hq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (RingHom.ker f) hle
  let P := Q.comap (algebraMap D B)
  have hp : P = RingHom.ker f := hq
  have hP : P.IsMaximal := hp.symm ▸ hmax
  let : Field (D ⧸ P) := Ideal.Quotient.field P
  let l := Ideal.Quotient.lift P f.toRingHom (fun a ha => RingHom.mem_ker.mp (hp ▸ ha))
  let : Algebra (D ⧸ P) ℂ := l.toAlgebra
  have : Algebra.IsIntegral (D ⧸ P) (B ⧸ Q) := Algebra.IsIntegral.quotient
  let ψ : (B ⧸ Q) →ₐ[D ⧸ P] ℂ := liftAux167 (D ⧸ P) (B ⧸ Q)
  let g := ψ.toRingHom.comp (Ideal.Quotient.mk Q)
  have he (x : D) : g x = f x := ψ.commutes (Ideal.Quotient.mk P x)
  exact ⟨{ g with commutes' := fun z => (he (algebraMap ℂ D z)).trans (f.commutes z) },he⟩
#print axioms extend_scalar
