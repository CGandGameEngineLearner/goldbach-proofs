import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Anchor
import Conjectures.TriangleLogSaving.Ow05.Coord

namespace F.Cup
open Finset
abbrev Sp (T : Finset ℕ) := (↥T → ℝ)
noncomputable def delta {T : Finset ℕ} (w : Sp T) (x : ℕ) : ℝ :=
  ∑ j : ↥T, (z j x : ℝ) * w j

noncomputable def ev {T : Finset ℕ} (w : Sp T) (m : ℕ) : ℝ :=
  ∑ j : ↥T, (coeff m j : ℝ) * w j

noncomputable def coord (T S : Finset ℕ) : Sp T →ₗ[ℝ] (↥S → ℝ) where
  toFun w i := ev w (extra i)
  map_add' w t := by
    ext j
    simp [ev,mul_add,Finset.sum_add_distrib]
  map_smul' a w := by
    ext j
    simp only [ev,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

def within (T : Finset ℕ) := ∀ j ∈ T, j < 36
theorem inner {T : Finset ℕ} (t : inn T) : within T :=
  fun j hj => (t j hj).1

theorem action {T : Finset ℕ} (ht : within T) (w : Sp T) (m : ℕ) :
    lin (paint m) (delta w) = ev w m := by
  have hc (j : ↥T) : (coeff m j : ℝ) = ∑ x ∈ D, if m.testBit x then -(z j x : ℝ) else z j x := by
    rw [coeff_eq m (ht j j.property)]
    push_cast
    rfl
  simp only [ev,hc,Finset.sum_mul]
  rw [sum_comm (s := (univ : Finset ↥T))]
  apply sum_congr rfl
  intro x hx
  simp only [delta,paint,mem_filter,hx,true_and]
  split <;> rename_i h
  · simp [h,Finset.sum_neg_distrib]
  simp [h]

theorem unique {T : Finset ℕ} (ht : within T) {w : Sp T}
    (h : ∀ x ∈ D, delta w x = 0) : w = 0 := by
  funext j
  let v := baseMask (place j)
  have hz : lin (paint v) (delta w) = 0 := by
    apply sum_eq_zero
    intro x hx
    simp [h x hx]
  have hd := table.1 j (good_axis (ht j j.property))
  rw [action ht, ev, sum_eq_single j] at hz
  · exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hd.1)
  · intro i _ hn
    rw [hd.2 i (good_axis (ht i i.property)) (fun he => hn (Subtype.ext he)),Int.cast_zero,zero_mul]
  · simp

def spansOn (T S : Finset ℕ) :=
  ∀ w : Sp T, (∀ i ∈ S, ev w (extra i) = 0) → w = 0

theorem by_rank {T S : Finset ℕ} (h : spansOn T S) : T.card ≤ S.card := by
  have inj : Function.Injective (coord T S) := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun w hw => h w (fun i hi => congrFun hw ⟨i,hi⟩)
  have hl := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Sp,Module.finrank_pi] using hl

theorem zero_at {T : Finset ℕ} (w : Sp T) {m : ℕ}
    (h : ∀ j ∈ T, coeff m j = 0) : ev w m = 0 := by
  exact sum_eq_zero (fun j _ => by rw [h j j.property,Int.cast_zero,zero_mul])
end F.Cup
