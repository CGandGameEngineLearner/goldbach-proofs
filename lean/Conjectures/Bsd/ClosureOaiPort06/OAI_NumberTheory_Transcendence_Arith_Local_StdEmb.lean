import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.RingTheory.Localization.Cardinality

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/Transcendence/Arith/Local/StdEmb.lean
   Original module: OAI.NumberTheory.Transcendence.Arith.Local.StdEmb -/
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Local

open Cardinal

variable (p : ℕ) [Fact p.Prime]

theorem mk_padic_le_continuum : #(ℚ_[p]) ≤ 𝔠 := by
  let f : ℚ_[p] → ℚ → ℝ := fun x q => dist x q
  have hf : Function.Injective f := by
    intro x y h
    have H : dist x = dist y :=
      (Padic.denseRange_ratCast p).equalizer (by fun_prop) (by fun_prop) h
    exact dist_eq_zero.mp ((congrFun H y).trans (dist_self _))
  apply (mk_le_of_injective hf).trans
  rw [mk_arrow, mk_real, Cardinal.mkRat, lift_id, lift_id, continuum_power_aleph0]

private theorem embed_domain {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (h : Cardinal.mk R = 𝔠) : ∃ f : R →+* ℂ, Function.Injective f := by
  let F := FractionRing R
  have hF : Cardinal.mk F = 𝔠 := (mk_fractionRing R).trans h
  let L := AlgebraicClosure F
  have hi := (algebraMap F L).injective
  have hL : Cardinal.mk L = 𝔠 := by
    apply le_antisymm _ (hF.ge.trans (mk_le_of_injective hi))
    exact (Algebra.IsAlgebraic.cardinalMk_le_max F L).trans
      (max_le hF.le aleph0_le_continuum)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := L) (L := ℂ)
    (aleph0_lt_continuum.trans_eq hL.symm)
    (Cardinal.eq.mp (hL.trans mk_complex.symm))
  exact ⟨e.toRingHom.comp ((algebraMap F L).comp (algebraMap R F)),
    e.injective.comp (hi.comp (IsFractionRing.injective R F))⟩

private theorem exists_emb :
    ∃ σ : ℚ_[p] →+* ℂ,
      ∃ f : MvPolynomial ℂ ℚ_[p] →+* ℂ,
        Function.Injective f ∧ f.comp MvPolynomial.C = σ := by
  have h : #(MvPolynomial ℂ ℚ_[p]) = 𝔠 := by
    rw [MvPolynomial.cardinalMk_eq_max, mk_complex, sup_eq_right.mpr (mk_padic_le_continuum p),
      sup_eq_left.mpr aleph0_le_continuum]
  obtain ⟨f, hf⟩ := embed_domain h
  exact ⟨_, f, hf, rfl⟩

section

 
def stdEmb : ℚ_[p] →+* ℂ := (exists_emb p).choose

theorem exists_injective_mvPolynomial_stdEmb :
    ∃ f : MvPolynomial ℂ ℚ_[p] →+* ℂ, Function.Injective f ∧ f.comp MvPolynomial.C = stdEmb p :=
  (exists_emb p).choose_spec

 
 def stdEmbInt : ℤ_[p] →+* ℂ :=
  (stdEmb p).comp (algebraMap _ _)

theorem stdEmbInt_apply (x : ℤ_[p]) : stdEmbInt p x = stdEmb p ↑x := rfl

theorem stdEmbInt_injective : Function.Injective (stdEmbInt p) :=
  (stdEmb p).injective.comp Subtype.val_injective

end

end OAI.NumberTheory.Transcendence.Arith.Local
