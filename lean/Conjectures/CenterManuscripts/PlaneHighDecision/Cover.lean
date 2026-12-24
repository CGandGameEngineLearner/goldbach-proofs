import Conjectures.CenterManuscripts.PlaneHighDecision.PlaneField
import Conjectures.CenterManuscripts.PlaneHighDecision.Reduction
import Mathlib.Tactic.FinCases

namespace Conjectures.CenterManuscripts.PlaneHighAux

open MvPolynomial IntermediateField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem variable_transcendental [IsAlgClosed K] (p : PlaneRing K) (hp : Irreducible p)
    (v : Fin 2 → F) (hk : RingHom.ker (aeval (R := K) v) = Ideal.span {p}) :
    ∃ i, Transcendental K (v i) := by
  by_contra hn
  have hh (i : Fin 2) : ∃ c : K, p ∣ X i - C c := by
    have ha : IsAlgebraic K (v i) := not_not.mp (fun h => hn ⟨i, h⟩)
    have hb := mem_algebraicClosure_iff.mpr ha
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K F)] at hb
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hb
    refine ⟨c, ?_⟩
    rw [← Ideal.mem_span_singleton, ← hk, RingHom.mem_ker, map_sub, aeval_X,
      aeval_C, sub_eq_zero]
    exact hc.symm
  obtain ⟨a, ha⟩ := hh 0
  obtain ⟨b, hb⟩ := hh 1
  exact no_two_constants p hp a b ha hb

theorem field_cover [IsAlgClosed K] [CharZero K] (p : PlaneRing K) (hp : Irreducible p)
    (v : Fin 2 → F) (hk : RingHom.ker (aeval (R := K) v) = Ideal.span {p})
    (hg : ∀ L : IntermediateField K F, (∀ i, v i ∈ L) → L = ⊤)
    (hn : ¬obstructionCert K F) :
    ∃ (E : WeierstrassCurve K), E.IsElliptic ∧
      ∃ w : Fin 2 → E.toAffine.FunctionField, aeval w p = 0 ∧ ∃ i, Transcendental K (w i) := by
  obtain ⟨i, hi⟩ := variable_transcendental p hp v hk
  have he : aeval v p = 0 := by
    change p ∈ RingHom.ker (aeval (R := K) v)
    rw [hk]
    exact Ideal.subset_span rfl
  have hdep : ¬AlgebraicIndependent K v := by
    intro h
    exact hp.ne_zero ((algebraicIndependent_iff_injective_aeval.mp h)
      (he.trans (map_zero _).symm))
  have : FiniteDimensional K⟮v i⟯ F := finite_of_generators v hdep hg i hi
  have hd := dim_of_finite hi
  obtain ⟨P⟩ := pole_exists hd hi
  obtain ⟨E, hell, ⟨g⟩⟩ := P.low_model hd hn
  refine ⟨E, hell, fun j => g (v j), ?_, i, ?_⟩
  · have hh : (aeval (R := K) (fun j => g (v j))) = g.comp (aeval v) := by
      ext j
      simp
    rw [hh, AlgHom.comp_apply, he, map_zero]
  · exact fun ha => hi ((isAlgebraic_algHom_iff g g.injective).mp ha)

theorem quotient_cover [IsAlgClosed K] [CharZero K] (p : PlaneRing K) (hp : Irreducible p)
    (I : Ideal (PlaneRing K)) [I.IsPrime] (he : I = Ideal.span {p})
    (hn : ¬obstructionCert K (FractionRing (PlaneRing K ⧸ I))) :
    ∃ (E : WeierstrassCurve K), E.IsElliptic ∧
      ∃ w : Fin 2 → E.toAffine.FunctionField, aeval w p = 0 ∧ ∃ i, Transcendental K (w i) := by
  let A := PlaneRing K ⧸ I
  let M := FractionRing A
  let g : PlaneRing K →ₐ[K] M :=
    (IsScalarTower.toAlgHom K A M).comp (Ideal.Quotient.mkₐ K I)
  let v : Fin 2 → M := fun i => g (X i)
  have hv : aeval v = g := by ext i; simp [v]
  apply field_cover p hp v _ _ hn
  · rw [hv, ← he]
    ext a
    rw [RingHom.mem_ker]
    change algebraMap A M (Ideal.Quotient.mk I a) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  · intro L hl
    have ha (a : A) : algebraMap A M a ∈ L := by
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
      change g q ∈ L
      induction q using MvPolynomial.induction_on with
      | C c =>
        rw [← hv, aeval_C]
        exact L.algebraMap_mem c
      | add p q ha hb => rw [map_add]; exact L.add_mem ha hb
      | mul_X p i ha => rw [map_mul]; exact L.mul_mem ha (hl i)
    apply top_unique
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A x
    exact L.div_mem (ha a) (ha b)

theorem positive_complete (l : Input) (ha : absolute l) (he : exclusion Ground l) :
    positive l := by
  let p := MvPolynomial.map (Int.castRingHom Ground) (sparse l)
  have hp : Irreducible p := ha
  let I := Ideal.span ({p} : Set (PlaneRing Ground))
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  refine ⟨I, hI, fun h => hp.ne_zero (Ideal.span_singleton_eq_bot.mp h), rfl, ?_⟩
  by_contra hn
  obtain ⟨E, hell, w, hw, i, hi⟩ := quotient_cover p hp I rfl hn
  have hz : aeval w (sparse l) = 0 := by
    unfold p at hw
    rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom] at hw
    rw [aeval_eq_eval₂Hom, Subsingleton.elim (algebraMap ℤ E.toAffine.FunctionField)
      ((algebraMap Ground E.toAffine.FunctionField).comp (Int.castRingHom Ground))]
    exact hw
  have hw' : ![w 0,w 1] = w := by funext j; fin_cases j <;> rfl
  have h := he E (w 0) (w 1) (by rw [hw']; exact hz)
  fin_cases i
  · exact hi h.1
  · exact hi h.2

theorem dichotomy (l : Input) (ha : absolute l) : positive l ↔ ¬negative Ground l := by
  rw [negative_iff, not_not]
  exact ⟨positive_sound, positive_complete l ha⟩

end Conjectures.CenterManuscripts.PlaneHighAux
