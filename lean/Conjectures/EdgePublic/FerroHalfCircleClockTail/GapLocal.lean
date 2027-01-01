import Conjectures.EdgePublic.FerroHalfCircleClockTail.Base
noncomputable section
namespace FTOD.HC.Gap
open Filter Finset Equiv Matrix NormedSpace EndWindow.Last
open scoped Classical Topology Matrix.Norms.L2Operator

variable {l : ℕ}

def near (x : X l) : Finset (E l) := Patch.touch {x,other x}
def far (x : X l) : Finset (E l) := univ \ near x

def Clear (x : X l) (w : W l) :=
  (x,0) ∉ w.2 ∧ w.1 x = x ∧ w.1 (other x) = other x

def Half (x : X l) (w : W l) :=
  (x,0) ∉ w.2 ∧ (w.1 x = x ∨ w.1 (other x) = other x)

lemma near_bound (x : X l) : (near x).card ≤ 12 := by
  have hs := card_insert_le x {other x}
  rw [card_singleton] at hs
  exact (Patch.touch_le {x,other x}).trans (by omega)

lemma near_mem (x : X l) : (x,0) ∈ near x :=
  (Patch.touch_iff _).mpr (.inl (mem_insert_self _ _))

lemma far_fix {x : X l} {i : E l} (hi : i ∈ far x) :
    i ≠ (x,0) ∧ tau l i x = x ∧ tau l i (other x) = other x := by
  have h := (mem_sdiff.mp hi).2
  have hn : i ≠ (x,0) := fun he => h (he.symm ▸ near_mem x)
  unfold near at h
  rw [Patch.touch_iff] at h
  have h₁ := (not_or.mp h).1
  have h₂ := (not_or.mp h).2
  simp only [mem_insert,mem_singleton,not_or] at h₁ h₂
  exact ⟨hn,swap_apply_of_ne_of_ne (Ne.symm h₁.1) (Ne.symm h₂.1),
    swap_apply_of_ne_of_ne (Ne.symm h₁.2) (Ne.symm h₂.2)⟩

lemma clear_far {x : X l} {i : E l} (hi : i ∈ far x)
    {w : W l} (hw : Clear x w) : Clear x (tick i w) := by
  obtain ⟨hne,h1,h2⟩ := far_fix hi
  simp only [Clear,tick,mem_insert,not_or,Perm.mul_apply,h1,h2]
  exact ⟨⟨hne.symm,hw.1⟩,hw.2⟩

lemma half_far {x : X l} {i : E l} (hi : i ∈ far x)
    {w : W l} (hw : Half x w) : Half x (tick i w) := by
  obtain ⟨hne,h1,h2⟩ := far_fix hi
  simp only [Half,tick,mem_insert,not_or,Perm.mul_apply,h1,h2]
  exact ⟨⟨hne.symm,hw.1⟩,hw.2⟩

lemma far_tick {x : X l} {i : E l} (hi : i ∈ far x) (w : W l) :
    tick i (tick (x,0) w) = tick (x,0) (tick i w) := by
  obtain ⟨_,h1,h2⟩ := far_fix hi
  apply Prod.ext
  · change w.1 * swap x (other x) * tau l i = w.1 * tau l i * swap x (other x)
    rw [mul_assoc,mul_assoc,mul_swap_eq_swap_mul,h1,h2]
  · exact insert_comm _ _ _

lemma step_nz : (1 : ZMod (l+3)) ≠ 0 := by
  intro h
  have ht : ((1:ℕ) : ZMod (l+3)) = 0 := by simpa only [Nat.cast_one] using h
  have hh := congrArg ZMod.val ht
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hh
  contradiction

lemma other_ne (x : X l) : x ≠ other x := by
  intro h
  have he : x 0 = x 0 + 1 := by simpa [other,FSM.tip] using congrFun h 0
  have hz : (1:ZMod (l+3)) = 0 := (add_left_cancel (he.symm.trans (add_zero _).symm))
  exact step_nz hz

lemma not_reverse (x : X l) (d : Fin 3) : x ≠ FSM.tip (L:=l+3) (other x,d) := by
  intro h
  have he : x 0 = x 0 + 1 + (if (0:Fin 3) = d then 1 else 0) := by
    simpa [other,FSM.tip] using congrFun h 0
  have hz := add_left_cancel ((add_assoc _ _ _).symm.trans
    (he.symm.trans (add_zero _).symm))
  by_cases h0 : (0:Fin 3) = d
  · have ht : ((2:ℕ):ZMod (l+3)) = 0 := by
      rw [Nat.cast_two,← one_add_one_eq_two]
      simpa only [h0,↓reduceIte] using hz
    have h' := congrArg ZMod.val ht
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at h'
    contradiction
  · exact step_nz (show (1:ZMod (l+3)) = 0 by simpa [h0] using hz)

lemma tick_half {x : X l} {i : E l} (hi : i ≠ (x,0)) {w : W l}
    (hw : Clear x w) : Half x (tick i w) := by
  refine ⟨fun h => ((mem_insert.mp h).elim hi.symm hw.1),?_⟩
  change w.1 (swap i.1 (FSM.tip i) x) = x ∨
    w.1 (swap i.1 (FSM.tip i) (other x)) = other x
  by_cases hx : x = i.1
  · have h0 : i.2 ≠ 0 := fun h => hi (Prod.ext hx.symm h)
    have h1 : other x ≠ i.1 := fun h => other_ne x (hx.trans h.symm)
    have h2 : other x ≠ FSM.tip i := by
      intro he
      have h' : x 0 + 1 = x 0 := by
        simpa [other,FSM.tip,← hx,h0.symm] using congrFun he 0
      exact step_nz (add_left_cancel (h'.trans (add_zero _).symm))
    right
    rw [swap_apply_of_ne_of_ne h1 h2,hw.2.2]
  by_cases hy : x = FSM.tip i
  · have h1 : other x ≠ i.1 := by
      intro h
      have h' : i = (other x,i.2) := Prod.ext h.symm rfl
      exact not_reverse x i.2 (hy.trans (congrArg FSM.tip h'))
    have h2 : other x ≠ FSM.tip i := fun h => other_ne x (hy.trans h.symm)
    right
    rw [swap_apply_of_ne_of_ne h1 h2,hw.2.2]
  left
  rw [swap_apply_of_ne_of_ne hx hy,hw.2.1]

end FTOD.HC.Gap
