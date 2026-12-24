import Conjectures.CenterManuscripts.PlaneHighDecision.Descent
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.Fin.VecNotation

namespace Conjectures.CenterManuscripts.PlaneHighAux

open MvPolynomial

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

abbrev PlaneRing (K : Type*) [Field K] := MvPolynomial (Fin 2) K

theorem maximal_over {I J : Ideal (PlaneRing K)} [I.IsPrime] [J.IsPrime]
    (hI : I ≠ ⊥) (hIJ : I < J) : J.IsMaximal := by
  obtain ⟨P, hp, hle⟩ := Ideal.exists_le_maximal J (Ideal.IsPrime.ne_top inferInstance)
  have he : J = P := by
    by_contra hn
    have hh : (3 : ℕ∞) ≤ P.height := by
      have h₁ := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hI)
      have h₂ := Ideal.height_add_one_le_of_lt_of_isPrime hIJ
      have h₃ := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hn)
      have h : (1 : ℕ∞) ≤ I.height := le_trans (le_add_self) h₁
      have k := (add_le_add_left h 1).trans h₂
      exact (add_le_add_left k 1).trans h₃
    have hk := P.height_le_ringKrullDim_of_isPrime
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at hk
    have bad : (3 : ℕ∞) ≤ 2 := hh.trans (WithBot.coe_le_coe.mp hk)
    exact (by norm_num : ¬(3 : ℕ∞) ≤ 2) bad
  exact he.symm ▸ hp

theorem eval_kernel [IsAlgClosed K] (I : Ideal (PlaneRing K)) [I.IsPrime] (hI : I ≠ ⊥)
    (x y : M) (h : I ≤ RingHom.ker (aeval (R := K) ![x,y]))
    (hnt : ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)) :
    RingHom.ker (aeval (R := K) ![x,y]) = I := by
  by_contra he
  have : (RingHom.ker (aeval (R := K) ![x,y])).IsPrime := RingHom.ker_isPrime _
  have hm := maximal_over hI (lt_of_le_of_ne h (Ne.symm he))
  obtain ⟨v, hv⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hm
  have hc (i : Fin 2) : IsAlgebraic K (![x,y] i) := by
    have hmem : X i - C (v i) ∈ RingHom.ker (aeval (R := K) ![x,y]) := by
      rw [hv, mem_vanishingIdeal_singleton_iff]
      simp
    rw [RingHom.mem_ker, map_sub, aeval_X, aeval_C, sub_eq_zero] at hmem
    rw [hmem]
    exact isAlgebraic_algebraMap _
  exact hnt ⟨hc 0, hc 1⟩

theorem plane_embedding [IsAlgClosed K] (I : Ideal (PlaneRing K)) [I.IsPrime] (hI : I ≠ ⊥)
    (x y : M) (h : I ≤ RingHom.ker (aeval (R := K) ![x,y]))
    (hnt : ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)) :
    Nonempty (FractionRing (PlaneRing K ⧸ I) →ₐ[K] M) := by
  let g := aeval (R := K) ![x,y]
  have hv : ∀ a, a ∈ I → g a = 0 := fun a ha => h ha
  let f := Ideal.Quotient.liftₐ I g hv
  have hf : Function.Injective f :=
    (Ideal.injective_lift_iff (f := g.toRingHom) hv).mpr (eval_kernel I hI x y h hnt)
  exact ⟨IsFractionRing.liftAlgHom hf⟩

def obstructionCert (K F : Type*) [Field K] [Field F] [Algebra K F] : Prop :=
  ∃ t z w : F, Transcendental K t ∧ overlap K t z ∧ overlap K t w ∧
    independentClasses (chart K t) (chart K t⁻¹) K z w

theorem high_of_cert [IsAlgClosed K] [CharZero K] (p : MvPolynomial (Fin 2) ℤ)
    (I : Ideal (PlaneRing K)) [I.IsPrime] (hI : I ≠ ⊥)
    (he : I = Ideal.span {MvPolynomial.map (Int.castRingHom K) p})
    (hc : obstructionCert K (FractionRing (PlaneRing K ⧸ I)))
    (E : WeierstrassCurve K) (x y : E.toAffine.FunctionField)
    (hz : aeval ![x,y] p = 0) : IsAlgebraic K x ∧ IsAlgebraic K y := by
  by_contra hn
  have h : I ≤ RingHom.ker (aeval (R := K) ![x,y]) := by
    rw [he, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, aeval_eq_eval₂Hom,
      eval₂Hom_map_hom]
    rw [aeval_eq_eval₂Hom] at hz
    exact (Subsingleton.elim ((algebraMap K E.toAffine.FunctionField).comp (Int.castRingHom K))
      (algebraMap ℤ E.toAffine.FunctionField)).symm ▸ hz
  obtain ⟨e⟩ := plane_embedding I hI x y h hn
  obtain ⟨t, z, w, ht, h₁, h₂, hi⟩ := hc
  exact exclude ht h₁ h₂ hi E e

end Conjectures.CenterManuscripts.PlaneHighAux
