import Conjectures.TriangleLogSaving.Pa05.Meet.Base
import Conjectures.TriangleLogSaving.Pa05.Dim.Support

/- SPDX-License-Identifier: Apache-2.0
   One nonzero annihilator coefficient removes at least one degree of
   freedom from each nonempty block. The blocks may overlap. -/
namespace CollisionSpan
open Finset XFour
open scoped Classical

noncomputable def band (b : Finset ℕ) : Submodule ℝ V :=
  Submodule.span ℝ {z : V | supported b z ∧ ann XFour.u z}

lemma band_iff (b : Finset ℕ) (z : V) :
    z ∈ band b ↔ supported b z ∧ ann XFour.u z := by
  constructor
  · intro h
    refine ⟨support_span (T := b) (A := {v : V | supported b v ∧ ann XFour.u v})
      (fun _ h => h.1) z h,?_⟩
    unfold band at h
    induction h using Submodule.span_induction with
    | mem v hv => exact hv.2
    | zero =>
      apply sum_eq_zero
      intro i hi
      rw [get_eval _ _ (mem_range.mp hi),Pi.zero_apply,mul_zero]
    | add z w _ _ az aw =>
      unfold ann at az aw ⊢
      calc
        _ = (∑ i ∈ I, (XFour.u i : ℝ) * get z i) +
            ∑ i ∈ I, (XFour.u i : ℝ) * get w i := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun i hi => ?_
          simp only [get_eval _ _ (mem_range.mp hi),Pi.add_apply,mul_add]
        _ = 0 := by rw [az,aw,add_zero]
    | smul c z _ az =>
      unfold ann at az ⊢
      calc
        _ = c * ∑ i ∈ I, (XFour.u i : ℝ) * get z i := by
          rw [mul_sum]
          refine sum_congr rfl fun i hi => ?_
          simp only [get_eval _ _ (mem_range.mp hi),Pi.smul_apply,smul_eq_mul]
          ring
        _ = 0 := by rw [az,mul_zero]
  · exact fun h => Submodule.subset_span h

noncomputable def bands : List (Finset ℕ) → Submodule ℝ V
  | [] => ⊥
  | b :: bs => band b ⊔ bands bs

def price (bs : List (Finset ℕ)) : ℕ := (bs.map fun b => b.card - 1).sum

theorem band_bound (b : Finset ℕ) (hb : b ⊆ I) (hn : b.Nonempty) :
    Module.finrank ℝ (band b) ≤ b.card - 1 := by
  obtain ⟨a,ha⟩ := hn
  have ai := hb ha
  rw [← card_erase_of_mem ha]
  refine rank_upper _ _ ((erase_subset _ _).trans hb) ?_
  intro z hz h
  rw [band_iff] at hz
  have hs : supported b z := hz.1
  have annz : ann XFour.u z := hz.2
  have out (i : ℕ) (hi : i ∈ I) (ne : i ≠ a) : get z i = 0 := by
    by_cases mem : i ∈ b
    · rw [get_eval _ _ (mem_range.mp hi)]
      exact h ⟨i,mem_range.mp hi⟩ (mem_erase.mpr ⟨ne,mem⟩)
    exact hs i hi mem
  unfold ann at annz
  rw [sum_eq_single_of_mem a ai (fun i hi ne => by rw [out i hi ne,mul_zero])] at annz
  have pivot : get z a = 0 :=
    (mul_eq_zero.mp annz).resolve_left (by exact_mod_cast (XFour.roots a ai).1)
  funext i
  have hi : i.val ∈ I := mem_range.mpr i.isLt
  have t : get z i.val = 0 := by
    by_cases e : i.val = a
    · rwa [e]
    · exact out i.val hi e
  rw [get_eval _ _ i.isLt] at t
  exact t

theorem price_bound (bs : List (Finset ℕ))
    (h : ∀ b ∈ bs, b ⊆ XFour.I ∧ b.Nonempty) :
    Module.finrank ℝ (bands bs) ≤ price bs := by
  induction bs with
  | nil =>
    rw [bands]
    exact rank_upper _ ∅ (empty_subset _) (fun _ hz _ => (Submodule.mem_bot ℝ).mp hz)
  | cons b bs ih =>
    obtain ⟨hb,hn⟩ := h b List.mem_cons_self
    have first := band_bound b hb hn
    have next := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have rank := Submodule.finrank_sup_add_finrank_inf_eq (band b) (bands bs)
    rw [bands]
    change _ ≤ b.card - 1 + price bs
    omega

theorem band_le {b : Finset ℕ} {bs : List (Finset ℕ)} (hb : b ∈ bs) :
    band b ≤ bands bs := by
  induction bs with
  | nil => simp at hb
  | cons t bs ih =>
    rw [bands]
    rcases List.mem_cons.mp hb with rfl | h
    · exact le_sup_left
    · exact le_trans (ih h) le_sup_right

theorem in_bands (checks : ∀ k ∈ range 42, criterion k) (k n : ℕ) (hk : k ∈ range 42)
    (hn : n ∈ lit k) (bs : List (Finset ℕ)) (h : ∃ b ∈ bs, XFour.S n ⊆ b) :
    vector k n ∈ bands bs := by
  obtain ⟨b,hb,sub⟩ := h
  apply band_le hb
  rw [band_iff]
  constructor
  · intro i hi outside
    rw [get_eval _ _ (mem_range.mp hi)]
    have absent : i ∉ S n := fun t => outside (sub t)
    simp only [vector,seed,absent,ite_false]
  · apply base_ann Up.neutral_u
    exact to_old _ (subset_insert _ _) (in_space (checks k hk) hn)

end CollisionSpan
