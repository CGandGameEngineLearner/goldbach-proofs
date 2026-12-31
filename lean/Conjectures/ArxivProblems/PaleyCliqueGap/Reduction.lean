import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.Marked
import Conjectures.ArxivProblems.PaleyCliqueGap.CompositePower
import Conjectures.ArxivProblems.PaleyCliqueGap.Prime
import Conjectures.ArxivProblems.PaleyCliqueGap.Small

namespace SquareFields

open PaleyChart Finset

variable {E : Type} [Field E] [Fintype E] {p e q d : ℕ}

/-- A counterexample yields the specified signed data over an algebraic closure. -/
theorem closure_marks (hp : p.Prime) (hl : 3 ≤ p) (he : 0 < e)
    (ho : Fintype.card E = (p^e)^2) (hbig : 25 ≤ p^e) (hd : 2*d = p^e+1)
    (hbad : ¬ Gap E (p^e)) :
    ∃ (R : Finset (AlgebraicClosure E)) (ε : AlgebraicClosure E → AlgebraicClosure E),
      Mark (AlgebraicClosure E) p e d ↥R (fun i => i.val) (fun i => ε i.val) := by
  have hq : IsPrimePow (p^e) := (isPrimePow_nat_iff _).mpr ⟨p,e,hp,he,rfl⟩
  let φ := algebraMap E (AlgebraicClosure E)
  let : Fact p.Prime := ⟨hp⟩
  let : CharP E p := characteristic (t := e*2) hp (by
    rw [Nat.card_eq_fintype_card,ho,pow_mul])
  let : CharP (AlgebraicClosure E) p := charP_of_injective_ringHom φ.injective p
  exact PaleyChart.marks φ hl ho hq hbig hd hbad

/-- All higher exponents except the middle cubic parameter. -/
theorem higher (hp : p.Prime) (hl : 3 ≤ p) (he : 3 ≤ e)
    (ho : Fintype.card E = (p^e)^2) (hq : 81 ≤ p^e) (h125 : p^e ≠ 125)
    (hodd : Odd (p^e)) : Gap E (p^e) := by
  classical
  by_contra hbad
  let d := (p^e+1)/2
  have hm := Nat.odd_iff.mp hodd
  have hd : 2*d = p^e+1 := by unfold d; omega
  obtain ⟨R,ε,S⟩ := closure_marks hp hl (by omega) ho (by omega) hd hbad
  let : Fact p.Prime := ⟨hp⟩
  let : CharP E p := characteristic (t := e*2) hp (by
    rw [Nat.card_eq_fintype_card,ho,pow_mul])
  let : CharP (AlgebraicClosure E) p :=
    charP_of_injective_ringHom (algebraMap E (AlgebraicClosure E)).injective p
  have hn := S.nodes
  exact PaleyShift.composite hl he hq h125 hd (by omega) (by intros; omega)
    (by omega) S.injective S.fix S.signs S.pair S.cap

lemma small_composite (hp : p.Prime) (hl : 3 ≤ p) (he : 2 ≤ e)
    (ho : Fintype.card E = (p^e)^2) (hq : p^e < 81) :
    Gap E (p^e) := by
  have hlt : p < 9 := by
    by_contra! h
    have hh : 9^2 ≤ p^e := (Nat.pow_le_pow_left h 2).trans
      (Nat.pow_le_pow_right hp.pos he)
    omega
  have he' : e < 4 := by
    by_contra! h
    have hh : 3^4 ≤ p^e := (Nat.pow_le_pow_left hl 4).trans
      (Nat.pow_le_pow_right hp.pos h)
    omega
  interval_cases p <;> interval_cases e <;>
    first | exact gap_nine ho | exact PaleyFinite.gap25 ho | exact PaleyFinite.gap27 ho |
      exact PaleyFinite.gap49 ho | (exfalso; revert hp; decide) |
      (exfalso; revert hq; decide)

theorem finish_gap (hq : IsPrimePow q) (hodd : Odd q)
    (ho : Fintype.card E = q^2)
    (hbig : ∀ p : ℕ, p.Prime → 11 ≤ p → Fintype.card E = (p^2)^2 → Gap E (p^2))
    (hcube : Fintype.card E = 125^2 → Gap E 125) :
    Gap E q := by
  by_cases hc : q = 125
  · subst q; exact hcube ho
  obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp hq
  rcases (show 1 ≤ e by omega).eq_or_lt with he'|he'
  · subst e; simp only [pow_one] at *
    exact prime ho hp hodd
  have hl : 3 ≤ p := by
    rcases hp.eq_two_or_odd with heq|h
    · subst p
      have : Even (2^e) := even_two.pow_of_ne_zero (by omega)
      obtain ⟨r,hr⟩ := this
      have := Nat.odd_iff.mp hodd
      omega
    have := hp.two_le
    omega
  by_cases hsmall : p^e < 81
  · exact small_composite hp hl (by omega) ho hsmall
  rcases (show 2 ≤ e by omega).eq_or_lt with h2|he₂
  · subst e
    have : 11 ≤ p := by
      by_contra! h
      interval_cases p <;> first | (exfalso; revert hp; decide) | (exfalso; revert hsmall; decide)
    exact hbig _ hp this ho
  · exact higher hp hl he₂ ho (by omega) hc hodd

end SquareFields
