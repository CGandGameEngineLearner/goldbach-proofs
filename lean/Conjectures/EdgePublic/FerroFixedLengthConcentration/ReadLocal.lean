import Conjectures.EdgePublic.FerroFixedLengthConcentration.ReadBase

noncomputable section
namespace FTOD.FLC.Read
open Finset Equiv Function FixedClock
open scoped Classical
variable {l D : ℕ} {β s t δ : ℝ}


def near (e : E l) := Patch.touch {e.1,tip e}
def far (e : E l) := univ \ near e

def Clear (e : E l) (w : W l) :=
  e ∉ w.2 ∧ w.1 e.1 = e.1 ∧ w.1 (tip e) = tip e ∧ ∀ i ∈ w.2, i ∉ near e

def Half (e : E l) (w : W l) :=
  e ∉ w.2 ∧ (w.1 e.1 = e.1 ∨ w.1 (tip e) = tip e)

lemma near_bound (e : E l) : (near e).card ≤ 12 := by
  have hs := card_insert_le e.1 {tip e}
  rw [card_singleton] at hs
  exact (Patch.touch_le {e.1,tip e}).trans (by omega)

lemma near_mem (e : E l) : e ∈ near e :=
  (Patch.touch_iff _).mpr (.inl (mem_insert_self _ _))

lemma far_fix {e i : E l} (hi : i ∈ far e) :
    i ≠ e ∧ tau l i e.1 = e.1 ∧ tau l i (tip e) = tip e := by
  have h := (mem_sdiff.mp hi).2
  have hn : i ≠ e := fun he => h (he.symm ▸ near_mem e)
  unfold near at h
  rw [Patch.touch_iff] at h
  have h₁ := (not_or.mp h).1
  have h₂ := (not_or.mp h).2
  simp only [mem_insert,mem_singleton,not_or] at h₁ h₂
  exact ⟨hn,swap_apply_of_ne_of_ne (Ne.symm h₁.1) (Ne.symm h₂.1),
    swap_apply_of_ne_of_ne (Ne.symm h₁.2) (Ne.symm h₂.2)⟩

lemma clear_far {e i : E l} (hi : i ∈ far e)
    {w : W l} (hw : Clear e w) : Clear e (tick i w) := by
  obtain ⟨hne,h1,h2⟩ := far_fix hi
  refine ⟨fun h => ((mem_insert.mp h).elim hne.symm hw.1),?_,?_,?_⟩
  · exact (congrArg w.1 h1).trans hw.2.1
  · exact (congrArg w.1 h2).trans hw.2.2.1
  intro j hj
  rcases mem_insert.mp hj with h|h
  · exact h.symm ▸ (mem_sdiff.mp hi).2
  exact hw.2.2.2 j h

lemma half_far {e i : E l} (hi : i ∈ far e)
    {w : W l} (hw : Half e w) : Half e (tick i w) := by
  obtain ⟨hne,h1,h2⟩ := far_fix hi
  simp only [Half,tick,mem_insert,not_or,Perm.mul_apply,h1,h2]
  exact ⟨⟨hne.symm,hw.1⟩,hw.2⟩

lemma far_tick {e i : E l} (hi : i ∈ far e) (w : W l) :
    tick i (tick e w) = tick e (tick i w) := by
  obtain ⟨_,h1,h2⟩ := far_fix hi
  apply Prod.ext
  · change w.1 * swap e.1 (tip e) * tau l i = w.1 * tau l i * swap e.1 (tip e)
    rw [mul_assoc,mul_assoc,mul_swap_eq_swap_mul,h1,h2]
  · exact insert_comm _ _ _

lemma other_ne (e : E l) : e.1 ≠ tip e := by
  intro h
  have he : e.1 e.2 = e.1 e.2 + 1 := by simpa [tip,FSM.tip] using congrFun h e.2
  have hz : (1:ZMod (l+3)) = 0 := (add_left_cancel (he.symm.trans (add_zero _).symm))
  exact FixedClock.Gap.step_nz hz

lemma not_reverse (e : E l) (d : Fin 3) : e.1 ≠ tip (tip e,d) := by
  intro h
  have he : e.1 e.2 = e.1 e.2 + 1 + (if e.2 = d then 1 else 0) := by
    simpa [tip,FSM.tip] using congrFun h e.2
  have hz := add_left_cancel ((add_assoc _ _ _).symm.trans
    (he.symm.trans (add_zero _).symm))
  by_cases h0 : e.2 = d
  · have ht : ((2:ℕ):ZMod (l+3)) = 0 := by
      rw [Nat.cast_two,← one_add_one_eq_two]
      simpa only [ite_eq_left h0] using hz
    have h' := congrArg ZMod.val ht
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at h'
    contradiction
  · exact FixedClock.Gap.step_nz (show (1:ZMod (l+3)) = 0 by simpa [h0] using hz)

lemma tick_half {e i : E l} (hi : i ≠ e) {w : W l}
    (hw : Clear e w) : Half e (tick i w) := by
  refine ⟨fun h => ((mem_insert.mp h).elim hi.symm hw.1),?_⟩
  change w.1 (swap i.1 (tip i) e.1) = e.1 ∨ w.1 (swap i.1 (tip i) (tip e)) = tip e
  by_cases hx : e.1 = i.1
  · have h0 : i.2 ≠ e.2 := fun h => hi (Prod.ext hx.symm h)
    have h1 : tip e ≠ i.1 := fun h => other_ne e (hx.trans h.symm)
    have h2 : tip e ≠ tip i := by
      intro he
      have h' : e.1 e.2 + 1 = e.1 e.2 := by
        simpa [tip,FSM.tip,← hx,h0.symm] using congrFun he e.2
      exact FixedClock.Gap.step_nz (add_left_cancel (h'.trans (add_zero _).symm))
    right
    rw [swap_apply_of_ne_of_ne h1 h2,hw.2.2.1]
  by_cases hy : e.1 = tip i
  · have h1 : tip e ≠ i.1 := by
      intro h
      have h' : i = (tip e,i.2) := Prod.ext h.symm rfl
      exact not_reverse e i.2 (hy.trans (congrArg tip h'))
    have h2 : tip e ≠ tip i := fun h => other_ne e (hy.trans h.symm)
    right
    rw [swap_apply_of_ne_of_ne h1 h2,hw.2.2.1]
  left
  rw [swap_apply_of_ne_of_ne hx hy,hw.2.1]

end FTOD.FLC.Read
