
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Count
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Descent
import Mathlib.Data.Fin.Tuple.Basic


namespace LanglandsGroups.HigherRankBT.Hecke

open Weyl
open scoped Pointwise

variable {n : ℕ} {G : Type*} [Group G] {I : Subgroup G} {m : Extended n →* G}
  {w v : Extended n} {i j : Fin n} {k : Type*}

/-- The triangle inequality forces every prefx of a reduced product to be reduced. -/
theorem Rules.reduced (A : Rules I m) (l : length (w*v) = length w + length v) :
    Reduced I m w v := by
  induction v using length_induction_right with
  | base v h => exact A.zero h _
  | @step i j s v hv ih =>
    rw [← mul_assoc,s.ascend_right _ hv] at l
    have h₁ := length_mul_le w v
    have h₂ := length_mul_le (w*v) (refl i j)
    rw [s.length] at h₂
    exact (ih (by omega)).assoc (A.asc s (by omega))

theorem Rules.doubleCoset (A : Rules I m) (l : length (w*v) = length w + length v) :
    DoubleCoset.doubleCoset (m w) I I * DoubleCoset.doubleCoset (m v) I I =
      DoubleCoset.doubleCoset (m (w*v)) I I :=
  (A.reduced l).doubleCoset

/-- Removing the last reflection separates off one arbitrary residue parameter.
This parametrization does not require the residue field to be finite. -/
theorem Rules.coordinates (A : Rules I m) (P : Panels I m k) (w : Extended n) (x : G ⧸ I) :
    Nonempty (Fibre I m w x ≃ (Fin (length w) → k)) := by
  induction w using length_induction_right with
  | base w hw =>
    obtain ⟨a⟩ := fibre_nonempty I m w x
    rw [hw]
    refine ⟨⟨fun _ => Fin.elim0,fun _ => a,?_,?_⟩⟩
    · exact fun b => Subtype.ext (A.only hw a.property b.property)
    · exact fun f => funext fun i => Fin.elim0 i
  | @step i j s w hw ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨f⟩ := (A.asc s (s.ascend_right _ hw)).product x
    have g := Equiv.sigmaEquivProdOfEquiv (α := Fibre I m w x)
      (β₁ := fun y => Fibre I m (refl i j) y.val)
      (fun y => (Classical.choice (P.bijection s y.val)).symm)
    rw [s.ascend_right _ hw]
    exact ⟨f.symm.trans (g.trans ((Equiv.prodComm _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) e).trans (Fin.consEquiv (fun _ => k)))))⟩

theorem Rules.finite (A : Rules I m) [Finite k] (P : Panels I m k)
    (w : Extended n) (x : G ⧸ I) : Finite (Fibre I m w x) :=
  Finite.of_equiv _ (Classical.choice (A.coordinates P w x)).symm

theorem Rules.card (A : Rules I m) [Finite k] (P : Panels I m k)
    (w : Extended n) (x : G ⧸ I) : Nat.card (Fibre I m w x) = Nat.card k ^ length w := by
  rw [Nat.card_congr (Classical.choice (A.coordinates P w x)), Nat.card_fun, Nat.card_fin]

/-- Exact cardinal of the set of right I-orbits in the actual double coset. -/
theorem Rules.card_doubleCoset (A : Rules I m) [Finite k] (P : Panels I m k) (w : Extended n) :
    Nat.card (QuotientGroup.mk '' DoubleCoset.doubleCoset (m w) I I : Set (G ⧸ I)) =
      Nat.card k ^ length w := by
  rw [← fibre_eq_image]
  exact A.card P _ _

theorem Rules.cell_tits (A : Rules I m) (s : Simple i j) {g h : G}
    (p : Cell I m w g) (q : Cell I m (refl i j) h) :
    Cell I m (w * refl i j) (g*h) ∨ Cell I m w (g*h) := by
  have k : Step I m (refl i j) ↑g ↑(g*h) := step_mk.mpr (by rw [inv_mul_cancel_left]; exact q)
  rw [← step_at_one, ← step_at_one (w := w)]
  exact A.tits s (step_at_one.mpr p) k

end LanglandsGroups.HigherRankBT.Hecke
