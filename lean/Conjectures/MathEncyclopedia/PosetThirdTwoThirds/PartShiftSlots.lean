import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartHazard

/- ShiftSlots -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance

variable {P : Type} [DecidableEq P]
  {S A : Finset P} {x y : P} {w u v : List P} {i j : ℕ}

theorem entry_shift (h : x ∉ A) (v : List P) :
    entry A (u ++ x :: v) =
      if u.length < entry A (u++v) then entry A (u++v)+1 else entry A (u++v) := by
  rw [entry_append,entry_append A u v,entry_cons,ite_eq_right h]
  have hp := entry_pos A v
  split <;> split <;> omega

theorem finish_shift (h : x ∉ A) (u : List P) :
    finish A (u ++ x :: v) =
      if u.length < finish A (u++v) then finish A (u++v)+1 else finish A (u++v) := by
  have h₁ := finish_rev A (u++x::v)
  have h₂ := finish_rev A (u++v)
  simp only [List.length_append,List.length_cons,List.reverse_append,List.reverse_cons,
    List.append_assoc,List.singleton_append] at h₁ h₂
  rw [entry_shift h,List.length_reverse] at h₁
  split <;> split at h₁ <;> omega

theorem entry_put_other (h : y ∉ A) (hj : j ≤ w.length) :
    entry A (put y j w) = if j < entry A w then entry A w + 1 else entry A w := by
  rw [put,entry_shift h,List.take_append_drop,List.length_take,min_eq_left hj]

theorem finish_put_other (h : y ∉ A) (hj : j ≤ w.length) :
    finish A (put y j w) = if j < finish A w then finish A w + 1 else finish A w := by
  rw [put,finish_shift h,List.take_append_drop,List.length_take,min_eq_left hj]

variable [PartialOrder P]

theorem slots_forget (f : Forward S x y) (g : Forward S y x) (w : List P) :
    slots (S.erase x) y w = slots S y w := by
  have hd : down (S.erase x) y = down S y := by
    ext a;simp only [down,mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => f.free (e ▸ h.2.le),h.1⟩,h.2⟩⟩
  have hu : up (S.erase x) y = up S y := by
    ext a;simp only [up,mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun e => g.free (e ▸ h.2.le),h.1⟩,h.2⟩⟩
  rw [slots,hd,hu];rfl

theorem shifted_slots (f : Forward S x y) (g : Forward S y x) (hj : j ≤ w.length) :
    i ∈ slots S x (put y j w) ↔
    (i ≤ j ∧ i ∈ slots S x w) ∨ (j < i ∧ i-1 ∈ slots S x w) := by
  have hd : y ∉ down S x := fun h => g.free (mem_filter.mp h).2.le
  have hu : y ∉ up S x := fun h => f.free (mem_filter.mp h).2.le
  simp only [slots,mem_Ico,entry_put_other hu hj,finish_put_other hd hj]
  split_ifs <;> omega

theorem across_slots (f : Forward S x y) (g : Forward S y x) (hj : j ≤ w.length)
    (F : ℕ → ℝ) :
    ∑ i ∈ slots S x (put y j w), F i =
    ∑ i ∈ slots S x w, ((if i ≤ j then F i else 0) + (if j ≤ i then F (i+1) else 0)) := by
  rw [sum_add_distrib,← sum_filter,← sum_filter,
      ← sum_filter_add_sum_filter_not (slots S x (put y j w)) (fun i => i ≤ j)]
  congr 1
  · apply sum_congr _ (fun _ _ => rfl)
    ext i
    rw [mem_filter,mem_filter,shifted_slots f g hj]
    exact ⟨fun h => ⟨(h.1.resolve_right fun g => h.2.not_gt g.1).2,h.2⟩,
      fun h => ⟨Or.inl ⟨h.2,h.1⟩,h.2⟩⟩
  · symm
    apply sum_bij (fun i _ => i+1)
    · intro i hi
      rw [mem_filter] at hi
      rw [mem_filter,shifted_slots f g hj]
      exact ⟨Or.inr ⟨by omega,by simpa using hi.1⟩,by omega⟩
    · intros;omega
    · intro i hi
      rw [mem_filter,shifted_slots f g hj] at hi
      exact ⟨i-1,mem_filter.mpr ⟨(hi.1.resolve_left fun h => hi.2 h.1).2,by omega⟩,by omega⟩
    · intros;rfl

theorem width_shift (f : Forward S x y) (g : Forward S y x) (hj : j ≤ w.length) :
    ((slots S x (put y j w)).card : ℝ) = ((slots S x w).card:ℝ) + hit (j ∈ slots S x w) := by
  have H := across_slots f g hj (fun _ => 1)
  calc
    _ = ∑ i ∈ slots S x (put y j w), (1 : ℝ) := by simp
    _ = ∑ i ∈ slots S x w, (1 + if j = i then (1 : ℝ) else 0) := by
      rw [H];apply sum_congr rfl
      intro i _;split_ifs <;> first | omega | norm_num
    _ = _ := by rw [sum_add_distrib];simp [hit]

end Balance
end
end

/- Rect -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance

def box (X Y : Finset ℕ) (f : ℕ → ℕ → ℝ) := ∑ i ∈ X, ∑ l ∈ Y, f i l
def distSum (X Y : Finset ℕ) (f : ℕ → ℕ → ℝ) := box X Y fun i l =>
  ((if i ≤ l then f i (l+1) else 0) + (if l ≤ i then f (i+1) l else 0))
def close (j i l : ℕ) := hit (i+1 < l ∧ l ≤ i+j)
def turns (X Y : Finset ℕ) := (X.card:ℝ) * Y.card + (X ∩ Y).card
def halfWidth (X Y : Finset ℕ) := ((X.card:ℝ)+Y.card)/2

variable (X Y : Finset ℕ)

theorem box_const (c : ℝ) : box X Y (fun _ _ => c) = (X.card:ℝ)*Y.card*c := by
  simp [box];ring

theorem box_diag (c : ℝ) : box X Y (fun i l => if i = l then c else 0) =
    ((X ∩ Y).card:ℝ)*c := by
  unfold box
  simp only [sum_ite_eq]
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]

theorem box_mono {X' Y' : Finset ℕ} (hX : X' ⊆ X) (hY : Y' ⊆ Y) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i l, 0 ≤ f i l) : box X' Y' f ≤ box X Y f := by
  refine le_trans (sum_le_sum fun i (_ : i ∈ X') =>
    sum_le_sum_of_subset_of_nonneg hY (fun l _ _ => hf i l)) ?_
  exact sum_le_sum_of_subset_of_nonneg hX fun i _ _ => sum_nonneg fun l _ => hf i l

theorem dist_one : distSum X Y (fun _ _ => 1) = turns X Y := by
  have h (i l : ℕ) :
      ((if i ≤ l then (1:ℝ) else 0) + if l ≤ i then 1 else 0) =
      1 + if i = l then 1 else 0 := by
    split_ifs <;> first | omega | norm_num
  unfold distSum box
  simp_rw [h,sum_add_distrib]
  rw [← box,← box,box_const,box_diag,turns];ring

theorem dist_contact :
    distSum X Y (fun i l => hit (i+1 = l)) = ((X ∩ Y).card:ℝ) := by
  have h (i l : ℕ) : ((if i ≤ l then hit (i+1 = l+1) else 0) +
      if l ≤ i then hit (i+1+1 = l) else 0) = if i = l then (1:ℝ) else 0 := by
    unfold hit;split_ifs <;> first | omega | norm_num
  unfold distSum
  simp_rw [h,box_diag,mul_one]

theorem dist_negative :
    ((X ∩ Y).card:ℝ)^2 + (X ∩ Y).card ≤
      2*distSum X Y (fun i l => hit (l < i)) := by
  have h (i l : ℕ) : ((if i ≤ l then hit (l+1 < i) else 0) +
      if l ≤ i then hit (l < i+1) else 0) = hit (l ≤ i) := by
    unfold hit;split_ifs <;> first | omega | norm_num
  unfold distSum
  simp_rw [h]
  let O := X ∩ Y
  have ha : O ⊆ X := inter_subset_left
  have hb : O ⊆ Y := inter_subset_right
  have hh := box_mono X Y ha hb (fun i l => hit (l ≤ i)) (fun _ _ => hit_nonneg _)
  have sym : box O O (fun i l => hit (l ≤ i)) = box O O (fun i l => hit (i ≤ l)) :=
    sum_comm
  have hb : box O O (fun i l => hit (l ≤ i)) + box O O (fun i l => hit (i ≤ l)) =
      (O.card:ℝ)^2 + O.card := by
    have he (i l : ℕ) : hit (l ≤ i) + hit (i ≤ l) = 1 + if i = l then (1:ℝ) else 0 := by
      unfold hit;split_ifs <;> first | omega | norm_num
    unfold box
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib,he,sum_add_distrib]
    rw [← box,← box,box_const,box_diag,inter_self];ring
  change (O.card:ℝ)^2 + O.card ≤ _
  linarith only [hb,sym,hh]

theorem dist_close (j : ℕ) :
    distSum X Y (close j) = ∑ r ∈ Ico 1 j, box X Y (fun i l => hit (i+r=l)) := by
  have h (i l : ℕ) : ((if i ≤ l then close j i (l+1) else 0) +
      if l ≤ i then close j (i+1) l else 0) = ∑ r ∈ Ico 1 j, hit (i+r=l) := by
    have he (r : ℕ) : hit (i+r=l) = if l-i = r then hit (i ≤ l) else 0 := by
      unfold hit;split_ifs <;> first | omega | norm_num
    simp_rw [he]
    simp only [sum_ite_eq,mem_Ico]
    unfold close hit
    split_ifs <;> first | omega | norm_num
  unfold distSum box
  simp_rw [h]
  rw [sum_comm (s := Ico 1 j)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem small_diag (j : ℕ) :
    (∑ r ∈ Ico 1 j, box X Y (fun i l => hit (i+r=l))) ≤ (X.card:ℝ)*Y.card := by
  rw [← dist_close]
  unfold distSum
  have h (i l : ℕ) : ((if i ≤ l then close j i (l+1) else 0) +
      if l ≤ i then close j (i+1) l else 0) ≤ 1 := by
    unfold close hit;split_ifs <;> first | omega | norm_num
  refine le_trans (sum_le_sum fun i (_ : i ∈ X) => sum_le_sum fun l (_ : l ∈ Y) => h i l) ?_
  simp

end Balance
end
end

/- Placement -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {x y : P}

def under (S : Finset P) (x y : P) (F : Finset ℕ → Finset ℕ → ℝ) :=
  (∑ w ∈ orders ((S.erase x).erase y), F (slots S x w) (slots S y w)) / count S

theorem under_add (S : Finset P) (x y : P) (F G : Finset ℕ → Finset ℕ → ℝ) :
    under S x y (fun X Y => F X Y + G X Y) = under S x y F + under S x y G := by
  simp only [under,sum_add_distrib,add_div]

theorem under_sub (S : Finset P) (x y : P) (F G : Finset ℕ → Finset ℕ → ℝ) :
    under S x y (fun X Y => F X Y - G X Y) = under S x y F - under S x y G := by
  simp only [under,sum_sub_distrib,sub_div]

theorem under_mul (S : Finset P) (x y : P) (c : ℝ) (F : Finset ℕ → Finset ℕ → ℝ) :
    under S x y (fun X Y => c * F X Y) = c * under S x y F := by
  simp only [under,← mul_sum,mul_div_assoc]

theorem under_flip (S : Finset P) (x y : P) (F : Finset ℕ → Finset ℕ → ℝ) :
    under S x y F = under S y x (fun X Y => F Y X) := by
  rw [under,erase_right_comm,under]

theorem under_mono (f : Forward S x y) (g : Forward S y x)
    {F G : Finset ℕ → Finset ℕ → ℝ}
    (h : ∀ a b d e : ℕ, a < b → d < e → F (Ico a b) (Ico d e) ≤ G (Ico a b) (Ico d e)) :
    under S x y F ≤ under S x y G := by
  apply div_le_div_of_nonneg_right _ (count_pos _).le
  apply sum_le_sum
  intro w hw
  have hy := mem_orders.mp hw
  rw [erase_right_comm] at hw
  have hx := mem_orders.mp hw
  rw [← slots_forget f g,← slots_forget g f]
  exact h _ _ _ _ (slots_gap hx) (slots_gap hy)

theorem erase_second (f : Forward S x y) : y ∈ S.erase x :=
  mem_erase.mpr ⟨fun e => f.free e.symm.le,f.right⟩

theorem pair_sum (f : Forward S x y) (g : Forward S y x) (F : ℕ → ℕ → ℝ) :
    av (orders S) (fun w => F (w.idxOf x) (w.idxOf y)) =
    under S x y (fun X Y => distSum X Y F) := by
  rw [av,insertion_sum f.left,insertion_sum (erase_second f),under]
  congr 1
  apply sum_congr rfl
  intro w hw
  unfold distSum box
  rw [sum_comm,slots_forget f g]
  apply sum_congr rfl
  intro l hl
  have hw' := mem_orders.mp hw
  have hl' : l ∈ slots (S.erase x) y w := by rwa [slots_forget f g]
  have he := hw'.place (erase_second f) hl'
  have hn : x ≠ y := fun e => f.free e.le
  calc
    _ = ∑ i ∈ slots S x (put y l w), F i (if l < i then l else l+1) := by
      apply sum_congr rfl
      intro i hi
      rw [idx_put he f.left hi,shift_idx hn (slot_bound hi),idx_put hw' (erase_second f) hl']
    _ = _ := by
      rw [across_slots f g (slot_bound hl)]
      apply sum_congr rfl
      intro i _
      split_ifs <;> first | omega | rfl

theorem under_turns (f : Forward S x y) (g : Forward S y x) :
    under S x y turns = 1 := by
  have h := pair_sum f g (fun _ _ => 1)
  simp_rw [dist_one] at h
  exact h.symm.trans (av_const (orders_nonempty _) _)

theorem slots_width_sum (X Y : Finset ℕ) :
    ∑ j ∈ Y, ((X.card:ℝ) + hit (j ∈ X))^2 =
      X.card * turns X Y + ((X.card:ℝ)+1)*(X ∩ Y).card := by
  have hh (j : ℕ) : ((X.card:ℝ) + hit (j ∈ X))^2 =
      (X.card:ℝ)^2+(2*X.card+1)*hit (j ∈ X) := by
    unfold hit;split <;> ring
  simp_rw [hh]
  rw [sum_add_distrib,← mul_sum,sum_hit,filter_mem_eq_inter,inter_comm Y X,
      sum_const,nsmul_eq_mul,turns];ring

theorem under_width (f : Forward S x y) (g : Forward S y x) :
    under S x y (fun X Y => X.card * turns X Y + ((X.card:ℝ)+1)*(X ∩ Y).card) =
      2*wait S x-1 := by
  rw [← width_avg f.left,av,insertion_sum f.left,insertion_sum (erase_second f),under]
  congr 1
  apply sum_congr rfl
  intro w hw
  rw [← slots_width_sum,slots_forget f g]
  apply sum_congr rfl
  intro l hl
  have hl' : l ∈ slots (S.erase x) y w := by rwa [slots_forget f g]
  have he := (mem_orders.mp hw).place (erase_second f) hl'
  simp_rw [width_put he]
  rw [sum_const,nsmul_eq_mul,width_shift f g (slot_bound hl),sq]

theorem under_wait (f : Forward S x y) (g : Forward S y x) :
    under S x y (fun X Y => (halfWidth X Y+1)*(turns X Y + (X ∩ Y).card)) =
      wait S x + wait S y := by
  have h := under_width g f
  rw [under_flip] at h
  have H := congrArg₂ (· + ·) (under_width f g) h
  have T := congrArg₂ (· + ·) H (congrArg ((2:ℝ) * ·) (under_turns f g))
  rw [← under_mul,← under_add,← under_add] at T
  have he (X Y : Finset ℕ) :
      (X.card * turns X Y + ((X.card:ℝ)+1)*(X ∩ Y).card +
       (Y.card * turns Y X + ((Y.card:ℝ)+1)*(Y ∩ X).card)) + 2*turns X Y =
      2*((halfWidth X Y+1)*(turns X Y+(X ∩ Y).card)) := by
    unfold halfWidth turns
    rw [inter_comm Y X];ring
  simp_rw [he] at T
  rw [under_mul] at T
  linarith only [T]

end Balance
end
end

/- ThreeSlots -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {x y z : P}
  {w : List P} {i j k : ℕ}

structure FreePair (S : Finset P) (x y : P) : Prop where
  f : Forward S x y
  g : Forward S y x

structure Independent (S : Finset P) (x y z : P) : Prop where
  xy : FreePair S x y
  xz : FreePair S x z
  yz : FreePair S y z

omit [DecidableEq P] in
theorem FreePair.symm (h : FreePair S x y) : FreePair S y x := ⟨h.g,h.f⟩
omit [DecidableEq P] in
theorem FreePair.ne (h : FreePair S x y) : x ≠ y := fun e => h.f.free e.le
theorem FreePair.forget (h : FreePair S x y) (w : List P) :
    slots (S.erase x) y w = slots S y w := slots_forget h.f h.g w

theorem FreePair.front (h : FreePair S x y) (hj : j ≤ w.length) (hi : i ≤ j) :
    i ∈ slots S x (put y j w) ↔ i ∈ slots S x w := by
  rw [shifted_slots h.f h.g hj]
  simp only [hi,hi.not_gt,true_and,false_and,or_false]

omit [DecidableEq P] in
theorem Independent.ab (h : Independent S x y z) : Independent S y x z := ⟨h.xy.symm,h.yz,h.xz⟩
omit [DecidableEq P] in
theorem Independent.bc (h : Independent S x y z) : Independent S x z y := ⟨h.xz,h.xy,h.yz.symm⟩
theorem Independent.drop (h : Independent S x y z) : FreePair (S.erase x) y z :=
  ⟨⟨erase_second h.xy.f,erase_second h.xz.f,h.yz.f.free⟩,
   ⟨erase_second h.xz.f,erase_second h.xy.f,h.yz.g.free⟩⟩

def omit3 (S : Finset P) (x y z : P) := ((S.erase x).erase y).erase z

omit [PartialOrder P] in
theorem omit3_ab (S : Finset P) (x y z : P) : omit3 S y x z = omit3 S x y z := by
  unfold omit3;rw [erase_right_comm (a := y) (b := x)]

omit [PartialOrder P] in
theorem omit3_bc (S : Finset P) (x y z : P) : omit3 S x z y = omit3 S x y z := by
  unfold omit3;rw [erase_right_comm (a := z) (b := y)]

def inseq (F : ℕ → ℕ → ℕ → ℝ) (i j k : ℕ) : ℝ :=
  if i < j ∧ j < k then F i j k else 0
def trislot (F : ℕ → ℕ → ℕ → ℝ) (i j k : ℕ) : ℝ :=
  if i ≤ j ∧ j ≤ k then F i (j+1) (k+2) else 0

theorem first_three (h : Independent S x y z) (hw : Ext (S.erase x) w)
    (F : ℕ → ℕ → ℕ → ℝ) (hi : i ∈ slots S x w) :
    inseq F ((put x i w).idxOf x) ((put x i w).idxOf y) ((put x i w).idxOf z) =
    if i ≤ w.idxOf y ∧ w.idxOf y < w.idxOf z then F i (w.idxOf y + 1) (w.idxOf z + 1)
    else 0 := by
  rw [inseq,idx_put hw h.xy.f.left hi,shift_idx h.xy.ne (slot_bound hi),
     shift_idx h.xz.ne (slot_bound hi)]
  split_ifs <;> first | omega | rfl

theorem second_three (h : Independent S x y z) (hw : Ext ((S.erase x).erase y) w)
    (F : ℕ → ℕ → ℕ → ℝ) (hj : j ∈ slots (S.erase x) y w) (i : ℕ) :
    (if i ≤ (put y j w).idxOf y ∧ (put y j w).idxOf y < (put y j w).idxOf z
     then F i ((put y j w).idxOf y + 1) ((put y j w).idxOf z + 1) else 0) =
     trislot F i j (w.idxOf z) := by
  rw [idx_put hw (erase_second h.xy.f) hj,shift_idx h.yz.ne (slot_bound hj),trislot]
  split_ifs <;> first | omega | rfl

theorem pin_last (h : Independent S x y z) (hw : Ext (omit3 S x y z) w)
    (F : ℕ → ℕ → ℕ → ℝ) (hk : k ∈ slots ((S.erase x).erase y) z w) :
    ∑ j ∈ slots (S.erase x) y (put z k w),
      ∑ i ∈ slots S x (put y j (put z k w)),
      inseq F ((put x i (put y j (put z k w))).idxOf x)
        ((put x i (put y j (put z k w))).idxOf y)
        ((put x i (put y j (put z k w))).idxOf z) =
    ∑ j ∈ slots S y w, ∑ i ∈ slots S x w, trislot F i j k := by
  have hz := erase_second h.drop.f
  have he := hw.place hz hk
  let J := slots (S.erase x) y (put z k w)
  let I (j : ℕ) := slots S x (put y j (put z k w))
  have e (j : ℕ) (hj : j ∈ J) : ∀ i ∈ I j,
      inseq F ((put x i (put y j (put z k w))).idxOf x)
        ((put x i (put y j (put z k w))).idxOf y)
        ((put x i (put y j (put z k w))).idxOf z) = trislot F i j k := by
    intro i hi
    rw [first_three h (he.place (erase_second h.xy.f) hj) F hi,
        second_three h he F hj,idx_put hw hz hk]
  refine (sum_congr rfl (fun j hj => sum_congr rfl (e j hj))).trans ?_
  have cut (A : Finset ℕ) (B : ℕ → Finset ℕ) :
      ∑ j ∈ A, ∑ i ∈ B j, trislot F i j k =
      ∑ j ∈ A.filter (· ≤ k), ∑ i ∈ (B j).filter (· ≤ j), trislot F i j k := by
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    rw [sum_filter]
    by_cases hg : j ≤ k
    · rw [ite_eq_left hg]
      apply sum_congr rfl
      intro i _
      unfold trislot
      split_ifs <;> first | omega | rfl
    · rw [ite_eq_right hg]
      simp [trislot,hg]
  rw [cut J I,cut _ (fun _ => slots S x w)]
  apply sum_congr
  · ext j
    rw [mem_filter,mem_filter]
    refine and_congr_left fun hj => ?_
    exact (h.drop.front (slot_bound hk) hj).trans (h.xy.forget w ▸ Iff.rfl)
  intro j hj
  have hjk := (mem_filter.mp hj).2
  have hj₁ := slot_bound ((h.drop.front (slot_bound hk) hjk).mpr
    (show j ∈ slots (S.erase x) y w by rw [h.xy.forget];exact (mem_filter.mp hj).1))
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  rw [mem_filter,mem_filter]
  refine and_congr_left fun hi => ?_
  exact (h.xy.front hj₁ hi).trans (h.xz.front (slot_bound hk) (hi.trans hjk))

end Balance
end
end

/- SixThree -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Function Finset
open scoped Classical
noncomputable section
namespace Balance

abbrev TriFn (R : Type) := ℕ → ℕ → ℕ → R

def brick {R : Type} [AddCommMonoid R] (X Y Z : Finset ℕ) (F : TriFn R) :=
  ∑ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Z, F i j k

def six {R : Type} [Add R] (op : TriFn R → TriFn R) (F : TriFn R) (i j k : ℕ) :=
  op F i j k +
  op (fun a b c => F b a c) j i k +
  op (fun a b c => F a c b) i k j +
  op (fun a b c => F c a b) j k i +
  op (fun a b c => F b c a) k i j +
  op (fun a b c => F c b a) k j i

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {x y z : P}
    {F G H J : TriFn ℝ}

def Transfers (S : Finset P) (x y z : P) (F G : TriFn ℝ) :=
  ∑ w ∈ orders S, F (w.idxOf x) (w.idxOf y) (w.idxOf z) =
    ∑ w ∈ orders (omit3 S x y z), brick (slots S x w) (slots S y w) (slots S z w) G

theorem Transfers.ab (h : Transfers S y x z F G) :
    Transfers S x y z (fun i j k => F j i k) (fun i j k => G j i k) := by
  unfold Transfers at *
  rw [h,omit3_ab]
  apply sum_congr rfl
  intro w _
  unfold brick
  exact sum_comm

theorem Transfers.bc (h : Transfers S x z y F G) :
    Transfers S x y z (fun i j k => F i k j) (fun i j k => G i k j) := by
  unfold Transfers at *
  rw [h,omit3_bc]
  apply sum_congr rfl
  intro w _
  exact sum_congr rfl fun _ _ => sum_comm

theorem Transfers.add (h : Transfers S x y z F G) (k : Transfers S x y z H J) :
    Transfers S x y z (fun i j l => F i j l + H i j l) (fun i j l => G i j l + J i j l) := by
  unfold Transfers brick at *
  simp only [sum_add_distrib,h,k]

theorem Independent.transfer (h : Independent S x y z) (F : TriFn ℝ) :
    Transfers S x y z (inseq F) (trislot F) := by
  unfold Transfers
  rw [insertion_sum h.xy.f.left,insertion_sum (erase_second h.xy.f),
      insertion_sum (erase_second h.drop.f)]
  apply sum_congr rfl
  intro w hw
  rw [h.drop.forget,h.xz.forget,brick]
  calc
    _ = ∑ k ∈ slots S z w, ∑ j ∈ slots S y w, ∑ i ∈ slots S x w, trislot F i j k := by
      apply sum_congr rfl
      intro k hk
      exact pin_last h (mem_orders.mp hw) F (by rw [h.drop.forget,h.xz.forget]; exact hk)
    _ = _ := by
      conv_rhs =>
        arg 2
        ext i
        rw [sum_comm]
      rw [sum_comm (s := slots S x w)]
      apply sum_congr rfl
      intro k _
      rw [sum_comm]

theorem Independent.all_transfer (h : Independent S x y z) (F : TriFn ℝ) :
    Transfers S x y z (six inseq F) (six trislot F) := by
  have h₁ := h.transfer F
  have h₂ := (h.ab.transfer (fun a b c => F b a c)).ab
  have h₃ := (h.bc.transfer (fun a b c => F a c b)).bc
  have h₄ := (h.ab.bc.transfer (fun a b c => F c a b)).bc.ab
  have h₅ := (h.bc.ab.transfer (fun a b c => F b c a)).ab.bc
  have h₆ := (h.ab.bc.ab.transfer (fun a b c => F c b a)).ab.bc.ab
  exact ((((h₁.add h₂).add h₃).add h₄).add h₅).add h₆

theorem inseq_sum (F : TriFn ℝ) {i j k : ℕ} (h₁ : i ≠ j) (h₂ : i ≠ k) (h₃ : j ≠ k) :
    six inseq F i j k = F i j k := by
  unfold six inseq
  rcases lt_or_gt_of_ne h₁ with h|h <;>
    rcases lt_or_gt_of_ne h₂ with g|g <;>
    rcases lt_or_gt_of_ne h₃ with k|k <;>
    first | omega | simp [*,lt_asymm]

theorem Independent.conditional (h : Independent S x y z) (F : TriFn ℝ)
    (hh : ∀ w, Ext (omit3 S x y z) w →
      0 ≤ brick (slots S x w) (slots S y w) (slots S z w) (six trislot F)) :
    0 ≤ av (orders S) (fun w => F (w.idxOf x) (w.idxOf y) (w.idxOf z)) := by
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  have he := h.all_transfer F
  unfold Transfers at he
  rw [← show (∑ w ∈ orders S, six inseq F (w.idxOf x) (w.idxOf y) (w.idxOf z)) =
      ∑ w ∈ orders S, F (w.idxOf x) (w.idxOf y) (w.idxOf z) from ?_,he]
  · exact sum_nonneg fun w hw => hh w (mem_orders.mp hw)
  apply sum_congr rfl
  intro w hw
  have e := mem_orders.mp hw
  exact inseq_sum F (mt (e.inj h.xy.f.left).mp h.xy.ne) (mt (e.inj h.xy.f.left).mp h.xz.ne)
    (mt (e.inj h.yz.f.left).mp h.yz.ne)

end Balance
end
end

/- Segments -/
section
/-
SPDX-License-Identifier: Apache-2.0
Original formalization of results on finite posets and linear extensions.
Mathematical references include Kahn and Saks, Bai and Chan, Heilman and
Aguilera, A gap above one third in the balance constants of finite posets,
https://arxiv.org/abs/2612.27594. Volume inequalities use Chandler, XTT.
Project reference lsernau/abc-lean at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License, Version 2.0. Full notices and license in the entry file.
-/

open Finset
open scoped Classical
namespace Balance

structure Seg where
  lo : ℕ
  hi : ℕ

namespace Seg

def cells (x : Seg) := Ico x.lo x.hi
def active (x : Seg) := x.lo < x.hi
def apart (x y : Seg) := x.hi ≠ y.lo ∧ y.hi ≠ x.lo
def stops (x y z : Seg) : Finset ℕ := {x.lo,y.lo,z.lo,x.hi,y.hi,z.hi}
def tight (x : Seg) (E : Finset ℕ) := ∀ t, x.lo < t → t < x.hi → t ∈ E

structure Fit (x y z : Seg) : Prop where
  a : x.active
  b : y.active
  c : z.active
  ab : x.apart y
  ac : x.apart z
  bc : y.apart z

variable {x y z : Seg} {p : ℕ}

theorem ab_stops (x y z : Seg) : stops y x z = stops x y z := by
  ext; simp [stops];tauto

theorem ac_stops (x y z : Seg) : stops z y x = stops x y z := by
  ext; simp [stops];tauto

theorem apart.symm (h : apart x y) : apart y x := And.symm h
theorem Fit.swap (h : Fit x y z) : Fit y x z := ⟨h.b,h.a,h.c,h.ab.symm,h.bc,h.ac⟩
theorem Fit.rev (h : Fit x y z) : Fit z y x :=
  ⟨h.c,h.b,h.a,h.bc.symm,h.ac.symm,h.ab.symm⟩

theorem Fit.split (h : Fit x y z) (hp : p ∉ stops x y z) (hl : x.lo < p) (hr : p < x.hi) :
    Fit ⟨x.lo,p⟩ y z ∧ Fit ⟨p,x.hi⟩ y z := by
  simp only [stops,mem_insert,mem_singleton,not_or] at hp
  exact ⟨⟨hl,h.b,h.c,⟨hp.2.1,h.ab.2⟩,⟨hp.2.2.1,h.ac.2⟩,h.bc⟩,
    ⟨hr,h.b,h.c,⟨h.ab.1,Ne.symm hp.2.2.2.2.1⟩,⟨h.ac.1,Ne.symm hp.2.2.2.2.2⟩,h.bc⟩⟩

end Seg

section
noncomputable section
variable {P : Type} [PartialOrder P] [DecidableEq P] {S T : Finset P} {x y z : P} {w : List P}

def segment (S : Finset P) (w : List P) (x : P) : Seg :=
  ⟨finish (down S x) w, entry (up S x) w⟩

theorem never_adjacent (hw : Ext T w) (h : ¬ x ≤ y)
    (hx : up S x ⊆ T) (hy : down S y ⊆ T) :
    entry (up S x) w ≠ finish (down S y) w := by
  intro he
  have h₁ := entry_pos (up S x) w
  have h₂ := finish_le (down S y) w
  let i := entry (up S x) w
  have hd : 0 < i := h₁
  have hf : i ≤ w.length := he.le.trans h₂
  have hn : ¬ ∀ a ∈ up S x, i ≤ w.idxOf a :=
    fun hh => (lt_irrefl i) ((hw.entry_index hx hf).mpr hh)
  push Not at hn
  obtain ⟨a,ha,hi⟩ := hn
  have hk : ¬ ∀ b ∈ down S y, w.idxOf b < i-1 := fun hh =>
    (show ¬finish (down S y) w ≤ i-1 by change i = _ at he;omega)
      ((hw.finish_index hy (by omega)).mpr hh)
  push Not at hk
  obtain ⟨b,hb,hj⟩ := hk
  have ha' : i ≤ w.idxOf a + 1 := hw.earliest (hx ha) ha
  have hb' : w.idxOf b < i := (hw.finished hy hb).trans_le he.ge
  have heq := (hw.inj (hx ha)).mp (show w.idxOf a = w.idxOf b by omega)
  exact h (le_trans (mem_filter.mp ha).2.le (heq.symm ▸ (mem_filter.mp hb).2.le))

theorem Independent.up_sub (h : Independent S x y z) : up S x ⊆ omit3 S x y z := by
  intro a ha
  have hxa := (mem_filter.mp ha).2.le
  exact mem_erase.mpr ⟨fun e => h.xz.f.free (e ▸ hxa),
    mem_erase.mpr ⟨fun e => h.xy.f.free (e ▸ hxa),Balance.up_sub S x ha⟩⟩

theorem Independent.down_sub (h : Independent S x y z) : down S x ⊆ omit3 S x y z := by
  intro a ha
  have hax := (mem_filter.mp ha).2.le
  exact mem_erase.mpr ⟨fun e => h.xz.g.free (e ▸ hax),
    mem_erase.mpr ⟨fun e => h.xy.g.free (e ▸ hax),Balance.down_sub S x ha⟩⟩

theorem Independent.active (h : Independent S x y z) (hw : Ext (omit3 S x y z) w) :
    (segment S w x).active := hw.spaced h.down_sub h.up_sub
      (fun _ ha _ hb => lt_trans (mem_filter.mp ha).2 (mem_filter.mp hb).2)

theorem Independent.apart (h : Independent S x y z) (hw : Ext (omit3 S x y z) w) :
    (segment S w x).apart (segment S w y) := by
  have h₁ := h.ab.up_sub
  have h₂ := h.ab.down_sub
  rw [omit3_ab] at h₁ h₂
  exact ⟨never_adjacent hw h.xy.f.free h.up_sub h₂,
         never_adjacent hw h.xy.g.free h₁ h.down_sub⟩

theorem Independent.fit (h : Independent S x y z) (hw : Ext (omit3 S x y z) w) :
    Seg.Fit (segment S w x) (segment S w y) (segment S w z) := by
  have ab : Ext (omit3 S y x z) w := by rwa [omit3_ab]
  have ac : Ext (omit3 S x z y) w := by rwa [omit3_bc]
  exact ⟨h.active hw,h.ab.active ab,h.bc.ab.active (by rwa [omit3_ab]),
    h.apart hw,h.bc.apart ac,h.ab.bc.apart (by rwa [omit3_bc])⟩

end
end

end Balance
end
