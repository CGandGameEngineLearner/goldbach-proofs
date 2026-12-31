import Conjectures.TriangleLogSaving.Gr05.Primary

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Resolve with its original credits.
-- Fixed modulus extension of our GR05 Primary shift argument.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineV
open Crown

private lemma evenShift (C D : Finset ℤ) (hc : 2 ≤ C.card)
    (hd : ∀ x ∈ D, x % 3 = 0) (hs : ∀ x ∈ D, -x ∈ D)
    (hm : ∀ x ∈ C, x % 3 = 1)
    (v : ℤ → ℝ) (hv : ∀ t, v t ≠ 0 → t ∈ D)
    (eq : ∀ d : ℤ, d % 3 = 0 →
      (∑ x ∈ C, ∑ y ∈ C, (v (x+d-y) - v (-(x+d-y)))) = v d - v (-d)) :
    ∀ t, v (-t) = v t := by
  let S := D.filter fun t => v (-t) ≠ v t
  have mem (t : ℤ) (ht : v (-t) ≠ v t) : t ∈ S := by
    refine mem_filter.mpr ⟨?_,ht⟩
    by_cases h : v t = 0
    · simpa using hs _ (hv _ (by rw [h] at ht; exact ht : v (-t) ≠ 0))
    exact hv t h
  intro t
  by_contra ht
  have sn : S.Nonempty := ⟨t,mem t ht⟩
  let u := S.max' sn
  obtain ⟨hu,ne⟩ := mem_filter.mp (S.max'_mem sn)
  have vanish (z : ℤ) (hz : u < z) : v z - v (-z) = 0 :=
    sub_eq_zero.mpr (by_contra fun h => hz.not_ge (S.le_max' z (mem z (Ne.symm h))))
  have cn : C.Nonempty := card_pos.mp (by omega)
  let l := C.min' cn
  let r := C.max' cn
  have hl : l ∈ C := C.min'_mem cn
  have hr : r ∈ C := C.max'_mem cn
  have small (x : ℤ) (hx : x ∈ C) : l ≤ x := C.min'_le x hx
  have large (x : ℤ) (hx : x ∈ C) : x ≤ r := C.le_max' x hx
  have gap : l < r := by
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hc
    have := small x hx
    have := small y hy
    have := large x hx
    have := large y hy
    omega
  let d := u+r-l
  have hu' : u % 3 = 0 := hd u hu
  have hl' := hm l hl
  have hr' := hm r hr
  have e := eq d (by unfold d; omega)
  rw [vanish d (by unfold d; omega),sum_eq_single_of_mem l hl] at e
  · rw [sum_eq_single_of_mem r hr] at e
    · rw [show l+d-r = u by unfold d; ring] at e
      exact ne (sub_eq_zero.mp e).symm
    intro y hy hn
    have := large y hy
    exact vanish _ (by unfold d; omega)
  intro x hx hn
  refine sum_eq_zero fun y hy => vanish _ ?_
  have := small x hx
  have := large y hy
  unfold d
  omega

theorem resolve (C D : Finset ℤ) (a : ℤ) (E : Set ℤ) (hc : 2 ≤ C.card)
    (ha : a % 3 = 2) (hm : ∀ x ∈ C, x % 3 = 1)
    (hd : ∀ x ∈ D, x % 3 = 0) (hs : ∀ x ∈ D, -x ∈ D)
    (he : ∀ x ∈ E, x % 3 ≠ 0)
    (cover : ∀ t : ℤ, (∀ x ∈ C, x+t ∈ E) → t ∈ D)
    (w : ℤ → ℝ) (hw : ∀ z, 0 ≤ w z) (h0 : ∀ z, w z ≠ 0 → z ∈ E) :
    Crown.sym (insert a C) w ↔
     ∃ v : ℤ → ℝ, (∀ t, 0 ≤ v t) ∧ (∀ t, v (-t) = v t) ∧ (∀ t, v t ≠ 0 → t ∈ D) ∧
       ∀ z, w z = ∑ x ∈ insert a C, v (z-x) := by
  constructor
  · intro h
    have out : a ∉ C := by intro hh; have := hm a hh; omega
    let v := fun t : ℤ => if t % 3 = 0 then w (a-t) else 0
    have hv (t : ℤ) : 0 ≤ v t := by unfold v; split; exact hw _; exact le_rfl
    have vz (t : ℤ) (ht : t % 3 ≠ 0) : v t = 0 := ite_eq_right ht
    have wz (t : ℤ) (ht : t % 3 = 0) : w t = 0 :=
      by_contra fun hn => he _ (h0 _ hn) ht
    have one (z : ℤ) (hz : z % 3 = 1) : w z = ∑ x ∈ C, v (z-x) := by
      have e := h (a-z)
      rw [sum_insert out,sum_insert out,wz (a+(a-z)) (by omega),
        sum_eq_zero (s := C) (f := fun x => w (x-(a-z))) (fun x hx =>
          wz _ (by have := hm x hx; omega)),zero_add,add_zero,sub_sub_cancel] at e
      refine e.symm.trans (sum_congr rfl fun x hx => ?_)
      have := hm x hx
      rw [show v (z-x) = w (a-(z-x)) from ite_eq_left (by omega)]
      congr 1
      ring
    have two (z : ℤ) (hz : z % 3 = 2) : w z = v (a-z) := by
      unfold v
      rw [ite_eq_left (by omega),sub_sub_cancel]
    have supp (t : ℤ) (ht : v t ≠ 0) : t ∈ D := by
      have ht' : t % 3 = 0 := by_contra fun hn => ht (vz _ hn)
      apply cover
      intro x hx
      apply h0
      rw [one _ (by have := hm x hx; omega)]
      apply ne_of_gt
      have e := single_le_sum (f := fun y => v (x+t-y)) (fun _ _ => hv _) hx
      rw [add_sub_cancel_left] at e
      exact (lt_of_le_of_ne (hv t) (Ne.symm ht)).trans_le e
    have even : ∀ t, v (-t) = v t := by
      apply evenShift C D hc hd hs hm v supp
      intro d hdm
      have e := h d
      rw [sum_insert out,sum_insert out,two _ (by omega),two (a-d) (by omega),
        sub_sub_cancel,show a-(a+d) = -d by ring] at e
      have ep : (∑ x ∈ C, ∑ y ∈ C, v (x+d-y)) = ∑ x ∈ C, w (x+d) :=
        sum_congr rfl fun x hx => (one _ (by have := hm x hx; omega)).symm
      have en : (∑ x ∈ C, ∑ y ∈ C, v (-(x+d-y))) = ∑ x ∈ C, w (x-d) := by
        rw [sum_comm]
        refine sum_congr rfl fun x hx => ?_
        rw [one _ (by have := hm x hx; omega)]
        exact sum_congr rfl fun y _ => congrArg v (by ring)
      simp only [sum_sub_distrib,ep,en]
      linarith
    refine ⟨v,hv,even,supp,?_⟩
    intro z
    rw [sum_insert out]
    by_cases hz : z % 3 = 1
    · rw [one _ hz,vz (z-a) (by omega),zero_add]
    rw [sum_eq_zero (s := C) (f := fun x => v (z-x)) (fun x hx =>
      vz _ (by have := hm x hx; omega)),add_zero]
    by_cases hz' : z % 3 = 2
    · rw [two _ hz',show a-z = -(z-a) by ring,even]
    rw [wz _ (by omega),vz _ (by omega)]
  rintro ⟨v,_,ev,_,eq⟩ d
  simp only [eq]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show y+d-x = -(x-d-y) by ring,ev]

end EngineV
