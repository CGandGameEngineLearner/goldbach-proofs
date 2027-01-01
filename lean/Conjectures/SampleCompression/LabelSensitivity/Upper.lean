import Mathlib
import Conjectures.SampleCompression.LabelSensitivity.Rule
import Conjectures.SampleCompression.LabelSensitivity.Replication

namespace PairLift

open PairRule PairRep
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} {g : Rule X} {m : ℕ}

/-- Repeated coordinates carry the same label on a realizable input.
Conjunction makes the decoder symmetric even on inconsistent inputs. -/
noncomputable def liftRule (g : Rule X) (m : ℕ) : Rule (X × Fin m) :=
  fun i j a b k => if i.1 = j.1 then a && b else g i.1 j.1 a b k.1

theorem works_lift (hg : Works H g) (m : ℕ) :
    Works (pull Prod.fst H) (liftRule g m) := by
  constructor
  · intro i j a b
    funext k
    by_cases eq : i.1 = j.1
    · simp [liftRule, eq, Bool.and_comm]
    · simp only [liftRule, ite_eq_right eq, ite_eq_right (Ne.symm eq), hg.1 i.1 j.1 a b]
  · rintro _ ⟨h, hh, rfl⟩ S hS
    by_cases hmany : 2 ≤ (S.image Prod.fst).card
    · obtain ⟨x, hx, y, hy, ne, fit⟩ := hg.2 h hh _ hmany
      obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, hjy⟩ := Finset.mem_image.mp hy
      refine ⟨i, hi, j, hj, ?_, ?_⟩
      · exact fun eq => ne (hix.symm.trans ((congrArg Prod.fst eq).trans hjy))
      · intro k hk
        simpa only [liftRule, Function.comp_apply, hix, hjy, ite_eq_right ne] using
          fit k.1 (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    · obtain ⟨i, hi, j, hj, ne⟩ := Finset.one_lt_card.mp hS
      have one : (S.image Prod.fst).card ≤ 1 := by omega
      have eq (k : X × Fin m) (hk : k ∈ S) : k.1 = i.1 :=
        Finset.card_le_one_iff.mp one (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
          (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      refine ⟨i, hi, j, hj, ne, ?_⟩
      intro k hk
      simp [liftRule, eq j hj, eq k hk]

theorem rich_fst {i j : X × Fin m} (hr : Rich (pull Prod.fst H) i j) :
    Rich H i.1 j.1 := by
  intro a b
  obtain ⟨_, ⟨h, hh, rfl⟩, ha, hb⟩ := hr a b
  exact ⟨h, hh, ha, hb⟩

/-- Richness excludes pairs from a single fiber, so every counted change
arises from a change of the underlying decoder. -/
theorem active_fst {i j : X × Fin m}
    (ha : Active (pull Prod.fst H) (liftRule g m) i j) : Active H g i.1 j.1 := by
  obtain ⟨hij, k, hik, hjk, a, b, c, d, ne⟩ := ha
  have hr := rich_fst hij
  refine ⟨hr, k.1, rich_fst hik, rich_fst hjk, a, b, c, d, ?_⟩
  simpa only [liftRule, ite_eq_right hr.ne] using ne

theorem count_lift [Finite X] (H : Set (X → Bool)) (g : Rule X) (m : ℕ) :
    Count (pull Prod.fst H) (liftRule g m) ≤ Count H g * m^2 := by
  let B := {p : X × X | Active H g p.1 p.2}
  let U : Set (Fin m × Fin m) := Set.univ
  calc
    _ ≤ (B ×ˢ U).ncard := by
      let e := Equiv.prodProdProdComm X (Fin m) X (Fin m)
      unfold Count
      refine Set.ncard_le_ncard_of_injOn e ?_ e.injective.injOn
      intro p hp
      exact ⟨active_fst hp, Set.mem_univ _⟩
    _ = _ := by
      rw [Set.ncard_prod]
      simp [B, U, Count, Nat.card_eq_fintype_card, sq]

theorem upper {X : Type} [Finite X] {H : Set (X → Bool)} {g : Rule X}
    (hg : Works H g) (m : ℕ) :
    ∃ d : Rule (X × Fin m), Works (pull Prod.fst H) d ∧
      Count (pull Prod.fst H) d ≤ Count H g * m^2 :=
  ⟨liftRule g m, works_lift hg m, count_lift H g m⟩

end PairLift
