import Conjectures.Bsd.ClosureDotPort01.Dot1FiniteResidueImage
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
noncomputable section
namespace Dot1Sha.RelativeResidue
open scoped Pointwise
variable {A B C G : Type*} [CommRing A] [CommRing B] [Field C]
  [Algebra A B] [Group G] [Finite G] [MulSemiringAction G B]
  [SMulCommClass G A B] [Algebra.IsInvariant A B G]

theorem correct (r s : B →+* C)
    [(RingHom.ker r).IsMaximal] [Fintype (B ⧸ RingHom.ker r)]
    (h : ∀ a : A, r (algebraMap A B a) = s (algebraMap A B a))
    (hfix : ∀ (g : G) (a : A), g • algebraMap A B a = algebraMap A B a) :
    ∃ u : G, ∀ b : B, s (u • b) = r b := by
  classical
  let P := RingHom.ker r
  let Q := RingHom.ker s
  haveI : P.IsPrime := RingHom.ker_isPrime r
  haveI : Q.IsPrime := RingHom.ker_isPrime s
  have hPQ : P.under A = Q.under A := by
    ext a
    change r (algebraMap A B a) = 0 ↔ s (algebraMap A B a) = 0
    rw [h a]
  obtain ⟨g,hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G P Q hPQ
  let t : B →+* C := s.comp (MulSemiringAction.toRingHom G B g)
  have ht : RingHom.ker t = P := by
    ext b
    change s (g • b) = 0 ↔ b ∈ P
    change (g • b) ∈ Q ↔ b ∈ P
    rw [hg,Ideal.smul_mem_pointwise_smul_iff]
  letI : P.IsMaximal := ‹(RingHom.ker r).IsMaximal›
  letI : Field (B ⧸ P) := Ideal.Quotient.field P
  letI : Fintype (B ⧸ P) := ‹Fintype (B ⧸ RingHom.ker r)›
  let f : B ⧸ P →+* C := Ideal.Quotient.lift P r (fun b hb => hb)
  let z : B ⧸ P →+* C := Ideal.Quotient.lift P t (fun b hb => (show b ∈ RingHom.ker t by rwa [ht]))
  obtain ⟨φ,hφ⟩ := Dot1Sha.FiniteResidue.image_equiv (F:=B ⧸ P) (C:=C) f z
  let J := P.under A
  letI : P.LiesOver J := ⟨rfl⟩
  have hcomm (a : A) : φ (algebraMap A (B ⧸ P) a) = algebraMap A (B ⧸ P) a := by
    apply f.injective
    rw [hφ]
    change s (g • algebraMap A B a) = r (algebraMap A B a)
    rw [hfix,h]
  let ψ : (B ⧸ P) ≃ₐ[A ⧸ J] (B ⧸ P) := AlgEquiv.ofRingEquiv (f := φ) (fun a => by
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [Ideal.Quotient.algebraMap_mk_of_liesOver P J]
      change φ (algebraMap A (B ⧸ P) x) = algebraMap A (B ⧸ P) x
      exact hcomm x)
  obtain ⟨k,hk⟩ := Ideal.Quotient.stabilizerHom_surjective G J P ψ.symm
  refine ⟨g * k.val,fun b => ?_⟩
  have hkb : Ideal.Quotient.mk P (k.val • b) = φ.symm (Ideal.Quotient.mk P b) := by
    have h₁ := DFunLike.congr_fun hk (Ideal.Quotient.mk P b)
    change (Ideal.Quotient.stabilizerHom P J G k) (Ideal.Quotient.mk P b) =
      φ.symm (Ideal.Quotient.mk P b) at h₁
    rw [Ideal.Quotient.stabilizerHom_apply] at h₁
    exact h₁
  calc
    s ((g*k.val) • b) = z (Ideal.Quotient.mk P (k.val • b)) := by rw [mul_smul]; rfl
    _ = f (φ (Ideal.Quotient.mk P (k.val • b))) := (hφ _).symm
    _ = f (Ideal.Quotient.mk P b) := by rw [hkb,φ.apply_symm_apply]
    _ = r b := rfl
end Dot1Sha.RelativeResidue
