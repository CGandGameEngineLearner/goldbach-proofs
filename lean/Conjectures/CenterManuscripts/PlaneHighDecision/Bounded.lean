import Conjectures.CenterManuscripts.PlaneHighDecision.Bound

namespace Conjectures.CenterManuscripts.PlaneHighAux

open MvPolynomial IntermediateField

theorem quotient_small (l : Input) (p : PlaneRing Ground) (hp : Irreducible p)
    (hpl : p = MvPolynomial.map (Int.castRingHom Ground) (sparse l))
    (I : Ideal (PlaneRing Ground)) [I.IsPrime] (he : I = Ideal.span {p})
    (hn : ¬obstructionCert Ground (FractionRing (PlaneRing Ground ⧸ I))) :
    bounded Ground l := by
  let A := PlaneRing Ground ⧸ I
  let M := FractionRing A
  let g : PlaneRing Ground →ₐ[Ground] M :=
    (IsScalarTower.toAlgHom Ground A M).comp (Ideal.Quotient.mkₐ Ground I)
  let v : Fin 2 → M := fun i => g (X i)
  have hv : aeval v = g := by ext i; simp [v]
  apply small_cover l p hp hpl v _ _ hn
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

theorem bounded_iff (l : Input) (ha : absolute l) :
    bounded Ground l ↔ negative Ground l := by
  constructor
  · rintro ⟨a, b, r, s, _, _, he, hr, hs, hv, hz⟩
    exact ⟨curve a b, r, s, he, hr, hs, hv, (r.test s _ hr hs l).mpr hz⟩
  intro hn
  let p := MvPolynomial.map (Int.castRingHom Ground) (sparse l)
  have hp : Irreducible p := ha
  let I := Ideal.span ({p} : Set (PlaneRing Ground))
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  apply quotient_small l p hp rfl I rfl
  intro hc
  exact disjoint_checks (l := l)
    ⟨I, hI, fun h => hp.ne_zero (Ideal.span_singleton_eq_bot.mp h), rfl, hc⟩ hn

end Conjectures.CenterManuscripts.PlaneHighAux
