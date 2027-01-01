import Conjectures.EdgePublic.FerroFixedLengthConcentration.ReadLocal

noncomputable section
namespace FTOD.FLC.Read
open Finset Equiv Function FixedClock
open scoped Classical
variable {l D : ℕ} {β s t δ : ℝ}

lemma dye_update (t : ℝ) (p : FixedClock.Path l D) (i : T D) (w : W l) (u : Spins l D) :
    dye t (update p i w) u =
    if u (i+1) = u i ∘ w.1 then
      (if ∀ j, j ≠ i → u (j+1) = u j ∘ (p j).1 then Real.exp (t*spinSum (u 0)) else 0)
    else 0 := by
  have hh : valid (update p i w) u ↔ u (i+1) = u i ∘ w.1 ∧
      ∀ j, j ≠ i → u (j+1) = u j ∘ (p j).1 := by
    refine ⟨fun h => ⟨by simpa using h i,fun j hj => by
      simpa only [update_of_ne hj] using h j⟩,?_⟩
    intro h j
    by_cases he : j = i
    · subst j;simpa only [update_self] using h.1
    rw [update_of_ne he];exact h.2 j he
  simp only [dye,hh,ite_and]

lemma same_fiber {e : E l} {w : W l} (hw : Clear e w)
    (u : Press.Col l) (h : u e.1 = u (tip e)) :
    u ∘ (tick e w).1 = u ∘ w.1 := by
  funext z
  change u (w.1 (swap e.1 (tip e) z)) = u (w.1 z)
  by_cases h1 : z = e.1
  · rw [h1,swap_apply_left,hw.2.1,hw.2.2.1,h]
  by_cases h2 : z = tip e
  · rw [h2,swap_apply_right,hw.2.1,hw.2.2.1,h]
  rw [swap_apply_of_ne_of_ne h1 h2]

lemma mask_match (z : Slot l D) (p : FixedClock.Path l D) (w : W l)
    (d : Slot l D) (hd : d ≠ z) :
    mask (update p z.1 (tick z.2 w)) d = mask (update p z.1 w) d := by
  by_cases h : d.1 = z.1
  · have hn : d.2 ≠ z.2 := fun h' => hd (Prod.ext h h')
    simp [mask,h,hn,tick]
  simp [mask,update_of_ne h]

lemma bit_set (z : Slot l D) (p : FixedClock.Path l D) (w : W l) :
    bit (update p z.1 (tick z.2 w)) z = 1 := by
  simp [bit,mask,tick]

lemma bit_erase (z : Slot l D) (p : FixedClock.Path l D) (w : W l) (hw : z.2 ∉ w.2) :
    bit (update p z.1 w) z = 0 := by
  simp [bit,mask,hw]

lemma unequal_base (s : ℝ) (z : Slot l D) (w : W l) (hw : Clear z.2 w) (u : Spins l D)
    (h : u z.1 z.2.1 ≠ u z.1 (tip z.2)) (hv : u (z.1+1) = u z.1 ∘ w.1) :
    chance s u z = 0 := by
  simp [chance,h,hv,hw.2.1]

lemma unequal_tick (s : ℝ) (z : Slot l D) (w : W l) (hw : Clear z.2 w) (u : Spins l D)
    (h : u z.1 z.2.1 ≠ u z.1 (tip z.2)) (hv : u (z.1+1) = u z.1 ∘ (tick z.2 w).1) :
    chance s u z = 1 := by
  rw [chance,ite_eq_right h,ite_eq_left]
  rw [hv]
  change (u z.1 z.2.1 ≠ u z.1 (w.1 (swap z.2.1 (tip z.2) z.2.1)) ∧
    u z.1 (tip z.2) ≠ u z.1 (w.1 (swap z.2.1 (tip z.2) (tip z.2))))
  rw [swap_apply_left,swap_apply_right,hw.2.1,hw.2.2.1]
  exact ⟨h,Ne.symm h⟩

def probe (s : ℝ) (z : Slot l D) (F : Bits l D → Spins l D → ℝ)
    (p : FixedClock.Path l D) (u : Spins l D) :=
  (bit p z - chance s u z) * F (mask p) u

theorem atom (hs : 0 < s) (t : ℝ) (z : Slot l D) (F : Bits l D → Spins l D → ℝ)
    (hi : ∀ (a b : Bits l D) u, (∀ z', z' ≠ z → a z' = b z') → F a u = F b u)
    (p : FixedClock.Path l D) (w : W l) (hw : Clear z.2 w) (u : Spins l D) :
    let g := fun a => dye t (update p z.1 a) u * probe s z F (update p z.1 a) u
    g w + s * g (tick z.2 w) = 0 := by
  dsimp only
  rw [probe,probe,bit_set,bit_erase z p w hw.1,hi _ _ u (mask_match z p w),
    dye_update,dye_update]
  by_cases h : u z.1 z.2.1 = u z.1 (tip z.2)
  · rw [same_fiber hw _ h,chance,ite_eq_left h]
    field_simp
    ring
  by_cases hv : u (z.1+1) = u z.1 ∘ w.1
  · rw [unequal_base s z w hw u h hv]
    have hne : u (z.1+1) ≠ u z.1 ∘ (tick z.2 w).1 := by
      intro h'
      exact zero_ne_one ((unequal_base s z w hw u h hv).symm.trans (unequal_tick s z w hw u h h'))
    rw [ite_eq_right hne]
    ring
  rw [ite_eq_right hv]
  by_cases ht : u (z.1+1) = u z.1 ∘ (tick z.2 w).1
  · rw [unequal_tick s z w hw u h ht]
    ring
  rw [ite_eq_right ht]
  ring

end FTOD.FLC.Read
