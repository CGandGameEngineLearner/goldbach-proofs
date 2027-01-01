import Mathlib

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 BResolve for modulus five.
-- Adapted from our GL06 Resolve with its original credits.
-- Fixed modulus extension of our GR05 Primary shift argument.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace TileC

def sig (C N : Finset ℤ) (w : ℤ → ℝ) (z : ℤ) :=
  (∑ x ∈ C, w (z-x)) - ∑ x ∈ N, w (z-x)
def bal (C N : Finset ℤ) (w : ℤ → ℝ) :=
  ∀ d : ℤ, ((∑ x ∈ C, w (x+d)) - ∑ x ∈ N, w (x+d)) =
    (∑ x ∈ C, w (x-d)) - ∑ x ∈ N, w (x-d)

private lemma evenShift (C D : Finset ℤ) (k : ℤ → ℝ) (hk : ∀ x ∈ C, k x ≠ 0) (hc : 2 ≤ C.card)
    (hd : ∀ x ∈ D, x % 5 = 0) (hs : ∀ x ∈ D, -x ∈ D)
    (hm : ∀ x ∈ C, x % 5 = 1)
    (v : ℤ → ℝ) (hv : ∀ t, v t ≠ 0 → t ∈ D)
    (eq : ∀ d : ℤ, d % 5 = 0 →
      (∑ x ∈ C, ∑ y ∈ C, k x * k y * (v (x+d-y) - v (-(x+d-y)))) = v d - v (-d)) :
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
  have hu' : u % 5 = 0 := hd u hu
  have hl' := hm l hl
  have hr' := hm r hr
  have e := eq d (by unfold d; omega)
  rw [vanish d (by unfold d; omega),sum_eq_single_of_mem l hl] at e
  · rw [sum_eq_single_of_mem r hr] at e
    · rw [show l+d-r = u by unfold d; ring] at e
      exact ne (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (hk _ hl) (hk _ hr)))).symm
    intro y hy hn
    have := large y hy
    rw [vanish _ (by unfold d; omega), mul_zero]
  intro x hx hn
  refine sum_eq_zero fun y hy => mul_eq_zero_of_right _ (vanish _ ?_)
  have := small x hx
  have := large y hy
  unfold d
  omega

private lemma signedSum {C N : Finset ℤ} (hn : Disjoint C N) (f : ℤ → ℝ) :
    (∑ x ∈ C ∪ N, (if x ∈ C then (1:ℝ) else -1) * f x) =
      (∑ x ∈ C, f x) - ∑ x ∈ N, f x := by
  rw [sum_union hn, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun x hx => by simp [hx]
  · exact sum_congr rfl fun x hx => by simp [disjoint_left.mp hn.symm hx]

private lemma symmetry (S : Finset ℤ) (k v : ℤ → ℝ) (d : ℤ) :
    (∑ x ∈ S, ∑ y ∈ S, k x * k y * v (-(x+d-y))) =
    (∑ x ∈ S, ∑ y ∈ S, k x * k y * v (x-d-y)) := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show -(y+d-x) = x-d-y by ring, mul_comm (k y)]

private lemma evalDouble {C N : Finset ℤ} (hn : Disjoint C N)
    (k : ℤ → ℝ) (hk : ∀ x, k x = if x ∈ C then 1 else -1)
    (v w : ℤ → ℝ) (g : ℤ → ℤ) (h : ∀ x ∈ C ∪ N, w (g x) = sig C N v (g x)) :
    (∑ x ∈ C ∪ N, ∑ y ∈ C ∪ N, k x * k y * v (g x-y)) =
      (∑ x ∈ C, w (g x)) - ∑ x ∈ N, w (g x) := by
  rw [← signedSum hn (fun x => w (g x))]
  refine sum_congr rfl fun x hx => ?_
  rw [h x hx, sig, ← signedSum hn (fun y => v (g x-y)), mul_sum]
  exact sum_congr rfl fun y _ => by rw [hk x,hk y,mul_assoc]

private lemma support {C N D : Finset ℤ} {a : ℤ} {E : Set ℤ}
    (hf : E.Finite)
    (cover : ∃ f : ℤ → ℤ, ∀ t : ℤ, t ∉ D → ∃ x ∈ C, x+t ∉ E ∧
      ∀ y ∈ N, t+x-y ∉ D ∧ f t < f (t+x-y))
    (P : ℤ → Prop) (hp : ∀ t, P t → a-t ∈ E)
    (step : ∀ t, P t → ∀ x ∈ C, x+t ∉ E → (∀ y ∈ N, ¬ P (t+x-y)) → False) :
    ∀ t, P t → t ∈ D := by
  obtain ⟨f, h⟩ := cover
  let S := (hf.toFinset.image (fun z => a-z)).filter fun t => P t ∧ t ∉ D
  have mem (t : ℤ) (ht : P t) (hd : t ∉ D) : t ∈ S := by
    exact mem_filter.mpr ⟨mem_image.mpr ⟨a-t, hf.mem_toFinset.mpr (hp t ht),
      sub_sub_cancel _ _⟩, ht, hd⟩
  intro t ht
  by_contra hd
  obtain ⟨u,hu,hm⟩ := exists_max_image S f ⟨t,mem t ht hd⟩
  obtain ⟨_,pu,du⟩ := mem_filter.mp hu
  obtain ⟨x,hx,he,hy⟩ := h u du
  exact step u pu x hx he fun y yn p =>
    (hy y yn).2.not_ge (hm _ (mem _ p (hy y yn).1))

theorem signedResolve (C N D : Finset ℤ) (a : ℤ) (E : Set ℤ)
    (hc : 2 ≤ C.card) (hn : Disjoint C N) (ha : a % 5 = 4)
    (hm : ∀ x ∈ C ∪ N, x % 5 = 1)
    (hd : ∀ x ∈ D, x % 5 = 0) (hs : ∀ x ∈ D, -x ∈ D)
    (he : ∀ x ∈ E, x % 5 ≠ 0) (hf : E.Finite)
    (cover : ∃ f : ℤ → ℤ, ∀ t : ℤ, t ∉ D → ∃ x ∈ C, x+t ∉ E ∧
      ∀ y ∈ N, t+x-y ∉ D ∧ f t < f (t+x-y))
    (w : ℤ → ℝ) (hw : ∀ z, 0 ≤ w z) (h0 : ∀ z, w z ≠ 0 → z ∈ E) :
    bal (insert a C) N w ↔
     ∃ v : ℤ → ℝ, (∀ t, 0 ≤ v t) ∧ (∀ t, v (-t) = v t) ∧ (∀ t, v t ≠ 0 → t ∈ D) ∧
       ∀ z, w z = sig (insert a C) N v z := by
  have cm (x : ℤ) (hx : x ∈ C) := hm x (mem_union_left _ hx)
  have nm (x : ℤ) (hx : x ∈ N) := hm x (mem_union_right _ hx)
  have out : a ∉ C := by intro hh; have := cm a hh; omega
  constructor
  · intro h
    let v := fun t : ℤ => if t % 5 = 0 then w (a-t) else 0
    have hv (t : ℤ) : 0 ≤ v t := by unfold v; split; exact hw _; exact le_rfl
    have vz (t : ℤ) (ht : t % 5 ≠ 0) : v t = 0 := ite_eq_right ht
    have zeroW (t : ℤ) (ht : t % 5 = 0) : w t = 0 :=
      by_contra fun hn => he _ (h0 _ hn) ht
    have shift (d : ℤ) (hdm : d % 5 = 1) :
        w (a-d) = (∑ x ∈ C, w (x+d)) - ∑ x ∈ N, w (x+d) := by
      have e := h d
      rw [sum_insert out,sum_insert out,zeroW (a+d) (by omega),
        sum_eq_zero (s := C) (f := fun x => w (x-d)) (fun x hx =>
          zeroW _ (by have := cm x hx; omega)),
        sum_eq_zero (s := N) (f := fun x => w (x-d)) (fun x hx =>
          zeroW _ (by have := nm x hx; omega)),zero_add,add_zero,sub_zero] at e
      exact e.symm
    have twoW (z : ℤ) (hz : z % 5 = 2) : w z = 0 := by
      have mem := support (a := a) hf cover (fun t => (a-t) % 5 = 2 ∧ w (a-t) ≠ 0)
        (fun _ ht => h0 _ ht.2)
      have submem : ∀ t, (a-t) % 5 = 2 ∧ w (a-t) ≠ 0 → t ∈ D := by
        apply mem
        rintro t ⟨ht,ht'⟩ x hx hxe hy
        have mx := cm x hx
        let d := a-t-x
        have e := shift d (by unfold d; omega)
        have wn : (∑ y ∈ N, w (y+d)) = 0 := by
          refine sum_eq_zero fun y yn => ?_
          rw [show y+d = a-(t+x-y) by unfold d; ring]
          exact by_contra fun hne => hy _ yn ⟨by have := nm y yn; omega,hne⟩
        have wx : w (a-d) = 0 := by
          rw [show a-d = x+t by unfold d; ring]
          exact by_contra fun hne => hxe (h0 _ hne)
        rw [wn,sub_zero,wx] at e
        have le := single_le_sum (f := fun y => w (y+d)) (fun _ _ => hw _) hx
        rw [show x+d = a-t by unfold d; ring, ← e] at le
        exact ht' (le.antisymm (hw _))
      by_contra hne
      have := hd _ (submem (a-z) (by rw [sub_sub_cancel]; exact ⟨hz,hne⟩))
      omega
    have wz (t : ℤ) (ht : t % 5 ≠ 1) (hu : t % 5 ≠ 4) : w t = 0 := by
      by_cases hzero : t % 5 = 0
      · exact zeroW t hzero
      by_cases htwo : t % 5 = 2
      · exact twoW t htwo
      have e := shift (a-t) (by omega)
      rw [sub_sub_cancel,
        sum_eq_zero (s := C) (f := fun x => w (x+(a-t))) (fun x hx =>
          twoW _ (by have := cm x hx; omega)),
        sum_eq_zero (s := N) (f := fun x => w (x+(a-t))) (fun x hx =>
          twoW _ (by have := nm x hx; omega)),sub_zero] at e
      exact e
    have one (z : ℤ) (hz : z % 5 = 1) : w z = sig C N v z := by
      have e := h (a-z)
      have wc (x : ℤ) (hx : x % 5 = 1) : w (x-(a-z)) = 0 :=
        wz _ (by omega) (by omega)
      rw [sum_insert out,sum_insert out,wz (a+(a-z)) (by omega) (by omega),
        sum_eq_zero (s := C) (f := fun x => w (x-(a-z))) (fun x hx => wc x (cm x hx)),
        sum_eq_zero (s := N) (f := fun x => w (x-(a-z))) (fun x hx => wc x (nm x hx)),
        zero_add,add_zero,sub_zero,sub_sub_cancel] at e
      have vc (x : ℤ) (hx : x % 5 = 1) : w (x+(a-z)) = v (z-x) := by
        unfold v
        rw [ite_eq_left (by omega),show x+(a-z) = a-(z-x) by ring]
      exact e.symm.trans (congrArg₂ (· - ·) (sum_congr rfl fun x hx => vc x (cm x hx))
        (sum_congr rfl fun x hx => vc x (nm x hx)))
    have two (z : ℤ) (hz : z % 5 = 4) : w z = v (a-z) := by
      unfold v
      rw [ite_eq_left (by omega),sub_sub_cancel]
    have supp : ∀ t, v t ≠ 0 → t ∈ D := by
      apply support (a := a) hf cover (fun t => v t ≠ 0)
      · intro t ht
        have ht' : t % 5 = 0 := by_contra fun hn => ht (vz _ hn)
        unfold v at ht
        rw [ite_eq_left ht'] at ht
        exact h0 _ ht
      intro t ht x hx hxe hy
      have ht' : t % 5 = 0 := by_contra fun hn => ht (vz _ hn)
      have e : w (x+t) = 0 := by_contra fun hne => hxe (h0 _ hne)
      rw [one _ (by have := cm x hx; omega), sig,
        sum_eq_zero (s := N) (f := fun y => v (x+t-y)) (fun y yn => by
          rw [add_comm x t]; exact not_not.mp (hy y yn)),sub_zero] at e
      have le := single_le_sum (f := fun y => v (x+t-y)) (fun _ _ => hv _) hx
      rw [add_sub_cancel_left,e] at le
      exact ht (le.antisymm (hv _))
    have even : ∀ t, v (-t) = v t := by
      let k := fun x : ℤ => if x ∈ C then (1:ℝ) else -1
      apply evenShift (C ∪ N) D k (fun x _ => by unfold k; split <;> norm_num)
        (hc.trans (card_le_card subset_union_left)) hd hs hm v supp
      intro d hdm
      have e := h d
      rw [sum_insert out,sum_insert out,two _ (by omega),two (a-d) (by omega),
        sub_sub_cancel,show a-(a+d) = -d by ring] at e
      have ep := evalDouble hn k (fun _ => rfl) v w (fun x => x+d)
        (fun x hx => one _ (by have := hm x hx; omega))
      have en := evalDouble hn k (fun _ => rfl) v w (fun x => x-d)
        (fun x hx => one _ (by have := hm x hx; omega))
      simp only [mul_sub, sum_sub_distrib]
      rw [symmetry (C ∪ N) k v d,ep,en]
      linarith
    refine ⟨v,hv,even,supp,?_⟩
    intro z
    rw [sig,sum_insert out]
    by_cases hz : z % 5 = 1
    · rw [one _ hz,sig,vz (z-a) (by omega),zero_add]
    rw [sum_eq_zero (s := C) (f := fun x => v (z-x)) (fun x hx =>
      vz _ (by have := cm x hx; omega)),
      sum_eq_zero (s := N) (f := fun x => v (z-x)) (fun x hx =>
      vz _ (by have := nm x hx; omega)),add_zero,sub_zero]
    by_cases hz' : z % 5 = 4
    · rw [two _ hz',show a-z = -(z-a) by ring,even]
    rw [wz _ hz hz',vz _ (by omega)]
  rintro ⟨v,_,ev,_,eq⟩ d
  have dis : Disjoint (insert a C) N :=
    disjoint_insert_left.mpr ⟨by intro h; have := nm a h; omega,hn⟩
  let k := fun x : ℤ => if x ∈ insert a C then (1:ℝ) else -1
  have ep := evalDouble dis k (fun _ => rfl) v w (fun x => x+d) (fun _ _ => eq _)
  have en := evalDouble dis k (fun _ => rfl) v w (fun x => x-d) (fun _ _ => eq _)
  rw [← ep, ← en, ← symmetry]
  simp only [ev]

end TileC
