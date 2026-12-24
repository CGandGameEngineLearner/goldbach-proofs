import Conjectures.CenterManuscripts.PlaneHighDecision.Negative
import Conjectures.CenterManuscripts.PlaneHighDecision.Search

namespace Conjectures.CenterManuscripts.PlaneHighAux

abbrev Ground := AlgebraicClosure ℚ

def absolute (l : Input) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom Ground) (sparse l))

def positive (l : Input) : Prop :=
  ∃ (I : Ideal (PlaneRing Ground)) (_h : I.IsPrime), I ≠ ⊥ ∧
    I = Ideal.span {MvPolynomial.map (Int.castRingHom Ground) (sparse l)} ∧
    obstructionCert Ground (FractionRing (PlaneRing Ground ⧸ I))

theorem positive_sound {l : Input} (h : positive l) : exclusion Ground l := by
  obtain ⟨I, hI, hn, he, hc⟩ := h
  intro E _ x y hz
  exact high_of_cert _ I hn he hc E x y hz

theorem disjoint_checks {l : Input} (h : positive l) : ¬negative Ground l :=
  fun hn => (negative_iff l).mp hn (positive_sound h)

theorem decide_of_checks
    (base : ∃ b : Input → Bool, Computable b ∧ ∀ l, (b l = true ↔ absolute l))
    (yes no : Input × ℕ → Bool) (hy : Computable yes) (hn : Computable no)
    (ys : ∀ l, absolute l → ((∃ i, yes (l, i) = true) ↔ positive l))
    (ns : ∀ l, absolute l → ((∃ i, no (l, i) = true) ↔ negative Ground l))
    (cover : ∀ l, absolute l → exclusion Ground l → positive l) :
    ∃ f : Input → Bool, Computable f ∧ ∀ l, (f l = true ↔ absolute l ∧ exclusion Ground l) := by
  obtain ⟨b, hb, bs⟩ := base
  apply searchBoth b yes no _ hb hy hn (fun l h => (bs l).mpr h.1)
  · intro l hl
    have ha := (bs l).mp hl
    rw [ys l ha]
    exact ⟨fun h => ⟨ha, positive_sound h⟩, fun h => cover l ha h.2⟩
  · intro l hl
    have ha := (bs l).mp hl
    rw [ns l ha, negative_iff, and_iff_right ha]

end Conjectures.CenterManuscripts.PlaneHighAux
