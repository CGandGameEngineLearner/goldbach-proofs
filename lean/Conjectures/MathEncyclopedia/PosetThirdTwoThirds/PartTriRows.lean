import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartSplitting

/- TriRows -/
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
noncomputable section
namespace Balance

namespace Seg

theorem global {x y z : Seg} {v w : Row} (h : checked v w) (hf : Fit x y z) :
    0 ≤ total (six triI (pairRow v w)) x y z := by
  refine by_blocks _ ?_ hf
  intro a b c h₀ ha hb hc
  have h₁ := far_keeps h₀ ha hb hc (a := a) (by simp)
  have h₂ := far_keeps h₀ ha hb hc (a := b) (by simp)
  have h₃ := far_keeps h₀ ha hb hc (a := c) (by simp)
  rw [total_invariant v w h₀ h₁ h₂ h₃]
  exact exact_of_complete all_seven (index_fit h₀ h₁ h₂ h₃) (far_seven (by simp))
    (far_seven (by simp)) (far_seven (by simp)) (index_tight h₀.a h₁ ha)
    (index_tight h₀.b h₂ hb) (index_tight h₀.c h₃ hc) h

end Seg

theorem trislot_real (v w : Row) (i j k : ℕ) :
    six trislot (fun a b c => (v.read a b:ℝ) + w.read b c) i j k =
    ((six triI (pairRow v w) i j k : ℤ) : ℝ) := by
  simp only [six,triI,trislot,pairRow,Int.cast_add,apply_ite (Int.cast (R := ℝ)),Int.cast_zero]

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {x y z : P}

def Row.expected (v : Row) (S : Finset P) (x y : P) :=
  av (orders S) fun w => (v.read (w.idxOf x) (w.idxOf y) : ℝ)

theorem Independent.table (h : Independent S x y z) {v w : Row} (hw : Seg.checked v w) :
    0 ≤ v.expected S x y + w.expected S y z := by
  rw [Row.expected,Row.expected,← av_add]
  refine h.conditional (fun a b c => (v.read a b:ℝ)+w.read b c) ?_
  intro u hu
  have hh := Seg.global hw (h.fit hu)
  unfold brick
  simp_rw [trislot_real,← Int.cast_sum]
  exact Int.cast_nonneg hh

theorem expected_expand (v : Row) (hx : x ∈ S) (hxy : x ≠ y) :
    v.expected S x y =
      (v.one:ℝ)*mass S x y 1 + v.two*mass S x y 2 + v.three*mass S x y 3 +
      v.rest*tail S x y 3 + v.neg*prob S y x := by
  rw [mass_av,mass_av,mass_av,tail,prob,← av_smul,← av_smul,← av_smul,← av_smul,← av_smul,
    ← av_add,← av_add,← av_add,← av_add]
  apply av_congr
  intro u hu
  have he := mt ((mem_orders.mp hu).inj hx).mp hxy
  let i := u.idxOf x
  let j := u.idxOf y
  change i ≠ j at he
  unfold Row.read hit
  split_ifs <;> first | omega | ring

end Balance
end
end

/- Diagonals -/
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

theorem diag_box (a b d e r : ℕ) :
    box (Ico a b) (Ico d e) (fun i l => hit (i+r=l)) =
    ((min b (e-r) - max a (d-r) : ℕ) : ℝ) := by
  have he : (Ico a b).filter (fun i => i+r ∈ Ico d e) = Ico (max a (d-r)) (min b (e-r)) := by
    ext i
    simp only [mem_filter,mem_Ico]
    omega
  unfold box
  have hh (i : ℕ) : ∑ l ∈ Ico d e, hit (i+r=l) =
      if i+r ∈ Ico d e then (1:ℝ) else 0 := by
    have aux (l : ℕ) : hit (i+r=l) = if i+r=l then (1:ℝ) else 0 := by simp [hit]
    simp_rw [aux,sum_ite_eq]
  simp_rw [hh]
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,Nat.card_Ico,mul_one]

theorem diag_cut (a b d e r o : ℕ) :
    box (Ico a b) (Ico d e) (fun i l => hit (i+r=l)) ≤
      box (Ico a (b-o)) (Ico d (e-o)) (fun i l => hit (i+r=l)) + o := by
  rw [diag_box,diag_box];exact_mod_cast (show min b (e-r) - max a (d-r) ≤
    min (b-o) (e-o-r) - max a (d-r) + o by omega)

theorem dist_short (a b d e : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    let X := Ico a b
    let Y := Ico d e
    let o : ℝ := (X ∩ Y).card
    distSum X Y (close j) ≤ ((X.card:ℝ)-o)*((Y.card:ℝ)-o) + (j-1:ℝ)*o := by
  let X := Ico a b
  let Y := Ico d e
  let o := (X ∩ Y).card
  have hx : o ≤ (Ico a b).card := card_le_card inter_subset_left
  have hy : o ≤ (Ico d e).card := card_le_card inter_subset_right
  rw [Nat.card_Ico] at hx hy
  have h := sum_le_sum fun r (_ : r ∈ Ico 1 j) => diag_cut a b d e r o
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hj,Nat.cast_one] at h
  have h₂ := small_diag (Ico a (b-o)) (Ico d (e-o)) j
  rw [Nat.card_Ico,Nat.card_Ico,show b-o-a = b-a-o by omega,show e-o-d = e-d-o by omega,
    Nat.cast_sub hx,Nat.cast_sub hy] at h₂
  change distSum X Y _ ≤ ((X.card:ℝ)-o)*((Y.card:ℝ)-o) + (j-1:ℝ)*o
  unfold X Y
  rw [dist_close,Nat.card_Ico,Nat.card_Ico]
  exact h.trans (add_le_add h₂ le_rfl)

end Balance
end
end

/- Cubic -/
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

structure Feasible (s c : ℝ) : Prop where
  pos : 0 < s
  small : s ≤ 1/2
  nonneg : 0 ≤ c
  sixth : c ≤ 1/6
  bound : ∃ r : ℝ, 0 ≤ r ∧ 2*s ≤ r^2 ∧ c ≤ s*(1-2*r/3)

theorem cube_tangent {s c k : ℝ} (h : Feasible s c) (hk : 0 ≤ k) (t : ℝ) :
    6*k^2*(c*k-s*t) ≤ rise (k-t)^3 := by
  obtain ⟨r,hr,hr₂,hc⟩ := h.bound
  have hrp : 0 < r^2 := lt_of_lt_of_le (by linarith only [h.pos]) hr₂
  have z := rise_nonneg (k-t)
  have aux (x : ℝ) (hx : 0 ≤ x) : 6*k^2*s*(x-2*r*k/3) ≤ x^3 := by
    apply le_of_mul_le_mul_left _ hrp
    linarith only [mul_nonneg (sub_nonneg.mpr hr₂) (pow_nonneg hx 3),
      mul_nonneg (mul_nonneg h.pos.le (sq_nonneg (x-r*k)))
        (show 0 ≤ x+2*r*k by positivity)]
  refine le_trans ?_ (aux _ z)
  rw [mul_assoc (6*k^2) s]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hc hk,
    mul_le_mul_of_nonneg_left (rise_ge (k-t)) h.pos.le]

theorem cube_scale {k v t : ℝ} (hv : 0 ≤ v) (hvk : v ≤ k) (ht : 0 ≤ t) :
    k^2 * rise (v-t)^3 ≤ v^2 * rise (k-t)^3 := by
  have hk := hv.trans hvk
  have ha : rise (v-t) ≤ rise (k-t) := max_le_max (sub_le_sub_right hvk t) le_rfl
  have hb : k*rise (v-t) ≤ v*rise (k-t) := by
    rcases le_total v t with he|he
    · rw [rise_neg (sub_nonpos.mpr he),mul_zero]
      exact mul_nonneg hv (rise_nonneg _)
    rw [rise_pos (sub_nonneg.mpr he),rise_pos (sub_nonneg.mpr (he.trans hvk))]
    linarith only [mul_le_mul_of_nonneg_right hvk ht]
  have hc := mul_le_mul (pow_le_pow_left₀ (mul_nonneg hk (rise_nonneg _)) hb 2)
    ha (rise_nonneg _) (sq_nonneg _)
  linarith only [hc]

def cubeInt (s t : ℝ) := (rise t ^ 3 - s*t^3)/6
def corners (s k v t : ℝ) :=
  cubeInt s (k-t) + cubeInt s (-k-t) - cubeInt s (v-t) - cubeInt s (-v-t)

theorem cube_refl (s x : ℝ) :
    cubeInt s x - cubeInt s (-x) = (1-2*s)*x^3/6 := by
  unfold cubeInt
  linarith only [cube_flip x]

theorem corners_refl (s k v t : ℝ) :
    corners s k v (-t) - corners s k v t = (1-2*s)*(k^2-v^2)*t := by
  have h (u : ℝ) : cubeInt s (u- -t) - cubeInt s (-u-t) = (1-2*s)*(u+t)^3/6 := by
    rw [sub_neg_eq_add,show -u-t = -(u+t) by ring,cube_refl]
  unfold corners
  have hk := h (-k)
  have hv := h (-v)
  rw [neg_neg] at hk hv
  linarith only [h k,h v,hk,hv]

theorem corners_pos {s c k v t : ℝ} (h : Feasible s c) (hk : 0 < k) (hv : 0 ≤ v)
    (hvk : v ≤ k) (ht : 0 ≤ t) : (k^2-v^2)*(c*k) ≤ corners s k v t := by
  have h₁ : 0 ≤ k^2-v^2 := sub_nonneg.mpr (pow_le_pow_left₀ hv hvk _)
  unfold corners cubeInt
  rw [rise_neg (by linarith : -k-t ≤ 0),rise_neg (by linarith : -v-t ≤ 0)]
  apply le_of_mul_le_mul_left _ (pow_pos hk 2)
  linarith only [mul_le_mul_of_nonneg_left (cube_tangent h hk.le t) h₁,cube_scale hv hvk ht]

theorem corners_lower {s c k v : ℝ} (h : Feasible s c) (hk : 0 < k) (hl : -k ≤ v)
    (hu : v ≤ k) (t : ℝ) : (k^2-v^2)*(c*k) ≤ corners s k v t := by
  have h₁ : 0 ≤ k^2-v^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  have aux (x : ℝ) (hx : 0 ≤ x) : (k^2-v^2)*(c*k) ≤ corners s k v x := by
    rcases le_total 0 v with hv|hv
    · exact corners_pos h hk hv hu hx
    have he := corners_pos h hk (neg_nonneg.mpr hv) (by linarith) hx
    rw [neg_sq] at he
    unfold corners at *
    rw [neg_neg] at he
    linarith only [he]
  rcases le_total 0 t with ht|ht
  · exact aux _ ht
  have hr := corners_refl s k v (-t)
  rw [neg_neg] at hr
  have h₂ : 0 ≤ 1-2*s := by linarith only [h.small]
  linarith only [hr,aux (-t) (by linarith),
    mul_nonneg (mul_nonneg h₂ h₁) (neg_nonneg.mpr ht)]

end Balance
end
end

/- SecondDiff -/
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

theorem cube_diff (s t : ℝ) :
    roundPair s t = (cubeInt s (t+1) - cubeInt s t) - (cubeInt s t - cubeInt s (t-1)) := by
  unfold roundPair cubeInt; ring

theorem sum_cubes (s z : ℝ) {a b d e : ℕ} (hab : a ≤ b) (hde : d ≤ e) :
    ∑ i ∈ Ico a b, ∑ j ∈ Ico d e, roundPair s ((j : ℝ)-i-z) =
      (cubeInt s (e-a-z) - cubeInt s (d-a-z)) - (cubeInt s (e-b-z) - cubeInt s (d-b-z)) := by
  let f (i j : ℕ) := cubeInt s ((j:ℝ)-i-z)
  have he (i j : ℕ) : roundPair s ((j:ℝ)-i-z) =
      (f i (j+1) - f i j) - (f (i+1) (j+1) - f (i+1) j) := by
    rw [cube_diff]
    unfold f
    simp only [Nat.cast_add,Nat.cast_one]
    ring_nf
  have step (i : ℕ) : ∑ j ∈ Ico d e, roundPair s ((j:ℝ)-i-z) =
      (f i e - f i d) - (f (i+1) e - f (i+1) d) := by
    simp_rw [he]
    rw [sum_sub_distrib,sum_Ico_sub _ hde,sum_Ico_sub _ hde]
  simp_rw [step]
  have h := sum_Ico_sub (fun i => f i e - f i d) hab
  rw [← neg_sub (f b e-f b d) (f a e-f a d),← h,← Finset.sum_neg_distrib]
  simp_rw [neg_sub]

theorem second_rectangle {s c : ℝ} (h : Feasible s c)
    {a b d e : ℕ} (hab : a < b) (hde : d < e) (z : ℝ) :
    let m : ℝ := (Ico a b).card
    let r : ℝ := (Ico d e).card
    m*r*(c*((m+r)/2)) ≤
      ∑ i ∈ Ico a b, ∑ j ∈ Ico d e, roundPair s ((j : ℝ)-i-z) := by
  dsimp
  rw [Nat.card_Ico,Nat.card_Ico,Nat.cast_sub hab.le,Nat.cast_sub hde.le,
      sum_cubes s z hab.le hde.le]
  let k := (((b:ℝ)-a)+(e-d))/2
  let v := (((b:ℝ)-a)-(e-d))/2
  let t := z+((a:ℝ)+b-d-e)/2
  have h₁ : (a:ℝ)<b := by exact_mod_cast hab
  have h₂ : (d:ℝ)<e := by exact_mod_cast hde
  have hh := corners_lower h (show 0 < k by unfold k;linarith)
    (show -k ≤ v by unfold k v;linarith) (show v ≤ k by unfold k v;linarith) t
  unfold corners at hh
  rw [show k-t = e-a-z by unfold k t;ring,
      show -k-t = d-b-z by unfold k t;ring,
      show v-t = d-a-z by unfold v t;ring,
      show -v-t = e-b-z by unfold v t;ring,
      show k^2-v^2 = (b-a:ℝ)*(e-d) by unfold k v;ring] at hh
  unfold k at hh
  linarith only [hh]

end Balance
end
end

/- PairSlice -/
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

theorem box_pair (X Y : Finset ℕ) (s : ℝ) {j : ℕ} (hj : 2 ≤ j) {u : ℝ}
    (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    distSum X Y (slice 2 s u j) =
      box X Y (fun i l => roundPair s ((l:ℝ)-i-(j+u-1))) + (s*(j+u-1))*(X ∩ Y).card := by
  have he (i l : ℕ) :
      ((if i ≤ l then slice 2 s u j i (l+1) else 0) +
       if l ≤ i then slice 2 s u j (i+1) l else 0) =
      roundPair s ((l:ℝ)-i-(j+u-1)) + if i=l then s*(j+u-1) else 0 := by
    have ha : i ≤ l → slice 2 s u j i (l+1) = roundPair s ((l:ℝ)-i-(j+u-1)) := by
      intro h
      rw [slice_forward _ _ h₀ h₁ _ (by omega),Nat.cast_add,Nat.cast_one]
      change roundPair _ _ = _
      ring_nf
    have hb : l ≤ i → slice 2 s u j (i+1) l = roundPair s ((l:ℝ)-i-(j+u-1)) := by
      intro h
      rw [slice_reverse _ hj h₀ (by omega),Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      change roundPair _ _ = _
      ring_nf
    rcases lt_trichotomy i l with h|h|h
    · rw [ite_eq_left h.le,ite_eq_right h.not_ge,ite_eq_right h.ne,ha h.le]
    · subst l
      rw [ite_eq_left le_rfl,ite_eq_left le_rfl,ite_eq_left rfl,ha le_rfl,hb le_rfl]
      have hz : (i:ℝ)-i-(j+u-1) ≤ -1 := by
        have : 2 ≤ (j:ℝ) := by exact_mod_cast hj
        linarith
      have hp : roundPair s ((i:ℝ)-i-(j+u-1)) = -s*((i:ℝ)-i-(j+u-1)) := smooth_neg 2 s hz
      rw [hp];ring
    · rw [ite_eq_right h.not_ge,ite_eq_left h.le,ite_eq_right h.ne.symm,hb h.le,zero_add,add_zero]
  unfold distSum box
  simp_rw [he,sum_add_distrib]
  rw [← box,← box,box_diag,mul_comm ((X ∩ Y).card:ℝ)]

theorem rect_bound {s c : ℝ} (h : Feasible s c) {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1)
    {j : ℕ} (hj : 2 ≤ j) (a b d e : ℕ) (hab : a < b) (hde : d < e) :
    let X := Ico a b
    let Y := Ico d e
    c*((halfWidth X Y+1)*(turns X Y+(X ∩ Y).card) - 2*turns X Y +
       (X ∩ Y).card - 2*distSum X Y (fun i l => hit (l < i)) +
       distSum X Y (close j) - (j-1:ℝ)*(X ∩ Y).card) +
      (s*(j+u-1))*(X ∩ Y).card ≤ distSum X Y (slice 2 s u j) := by
  dsimp
  rw [box_pair _ _ s hj h₀ h₁]
  refine add_le_add ?_ le_rfl
  refine le_trans ?_ (second_rectangle h hab hde (j+u-1))
  rw [mul_comm _ (c * _),mul_assoc c]
  apply mul_le_mul_of_nonneg_left _ h.nonneg
  have hg := dist_short a b d e (show 1 ≤ j by omega)
  have hb := dist_negative (Ico a b) (Ico d e)
  unfold halfWidth turns
  dsimp at *
  linarith only [hb,hg]

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {x y : P}

theorem under_contact (f : Forward S x y) (g : Forward S y x) :
    under S x y (fun X Y => ((X ∩ Y).card:ℝ)) = mass S x y 1 := by
  rw [mass_av,pair_sum f g (fun i l => hit (i+1=l))]
  simp_rw [dist_contact]

theorem under_negative (f : Forward S x y) (g : Forward S y x) :
    under S x y (fun X Y => distSum X Y (fun i l => hit (l < i))) = prob S y x :=
  (pair_sum f g _).symm

theorem under_close (f : Forward S x y) (g : Forward S y x) {j : ℕ} (hj : 1 ≤ j) :
    under S x y (fun X Y => distSum X Y (close j)) =
      prob S x y - mass S x y 1 - tail S x y j := by
  rw [← pair_sum f g,prob,mass_av,tail,← av_sub,← av_sub]
  apply av_congr
  intro w _
  unfold close hit
  split_ifs <;> first | omega | norm_num

theorem Opposed.double_slice (o : Opposed S x y) {s c : ℝ} (h : Feasible s c) {u : ℝ}
    (h₀ : 0 ≤ u) (h₁ : u ≤ 1) {j : ℕ} (hj : 2 ≤ j) :
    c * (wait S x + wait S y - 2 - 3*prob S y x + (1-tail S x y j) -
      (j-1:ℝ)*mass S x y 1) + (s*(j+u-1))*mass S x y 1 ≤
      av (orders S) (readSlice x y 2 s u j) := by
  have f := o.fwd
  have g := o.rev
  unfold readSlice
  rw [pair_sum f g (slice 2 s u j)]
  refine le_trans ?_ (under_mono (F := fun X Y => c*((halfWidth X Y+1)*(turns X Y+(X ∩ Y).card) - 2*turns X Y +
       (X ∩ Y).card - 2*distSum X Y (fun i l => hit (l < i)) +
       distSum X Y (close j) - (j-1:ℝ)*(X ∩ Y).card) +
      (s*(j+u-1))*(X ∩ Y).card) f g (rect_bound h h₀ h₁ hj))
  rw [under_add,under_mul,under_mul,under_sub,under_add,under_sub,under_add,under_sub,
      under_mul,under_mul,under_mul,under_wait f g,under_contact f g,under_turns f g,
      under_negative f g,under_close f g (show 1 ≤ j by omega)]
  rw [show prob S x y = 1-prob S y x by linarith only [o.complement]]
  exact le_of_eq (by ring)

end Balance
end
end

/- Charge -/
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

structure Gauge (k : ℕ) (s c : ℝ) (n : ℕ) (u : ℝ) : Prop where
  one : 1 ≤ n
  lo : 0 ≤ u
  hi : u ≤ 1
  mode : (k = 1 ∧ c = 0 ∧ 0 < s ∧ s ≤ 1/2) ∨ (k = 2 ∧ Feasible s c)

def charge (k : ℕ) (s c : ℝ) (n : ℕ) (u v : ℝ) :=
  (1+(1+u-c)*v+(u-c+patch k u+patch k (1-u)*(1+v))*v^2)*(1+v)^n +
  (3*c-k*s)*v + (c*n-(k-1:ℝ)*s*(n+u))*v^2

def requireCost (k : ℕ) (s c z : ℝ) :=
  if k = 1 then (1-s)*s*(z-1/2) else c*z

def measureWait (k : ℕ) (a b : ℝ) := if k = 1 then max a b else a+b

variable {k n : ℕ} {s c u : ℝ}

theorem Gauge.core (h : Gauge k s c n u) :
    0 < s ∧ s ≤ 1/2 ∧ 0 ≤ c ∧ c ≤ 1/6 ∧ (k = 1 ∨ k = 2) := by
  rcases h.mode with ⟨rfl,rfl,h₁,h₂⟩|⟨rfl,e⟩
  · exact ⟨h₁,h₂,le_rfl,by norm_num,Or.inl rfl⟩
  · exact ⟨e.pos,e.small,e.nonneg,e.sixth,Or.inr rfl⟩

theorem Gauge.patch (h : Gauge k s c n u) : 0 ≤ u-c+Balance.patch k u := by
  rcases h.mode with ⟨rfl,rfl,_⟩|⟨rfl,e⟩
  · exact add_nonneg (by simpa using h.lo) (patch_pos _ h.hi)
  · simp only [Balance.patch,show (2:ℕ) ≠ 1 by decide,ite_false]
    linarith only [e.sixth,h.lo,mul_nonneg (sq_nonneg u) (show 0 ≤ 3-u by linarith [h.hi])]

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P} {x y : P}

theorem Opposed.slice_lo (o : Opposed S x y) (h : Gauge k s c n u) :
    requireCost k s c (measureWait k (wait S x) (wait S y)) ≤
    (1-s)*(delta S x y-(n+1+u)) + 2*c +
    (loss S x y n + (1+u-c)*(1-tail S x y n) +
      (u-c+patch k u)*mass S x y (n+1) + patch k (1-u)*mass S x y (n+1+1)) +
    (3*c-k*s)*prob S y x + (c*n-(k-1:ℝ)*s*(n+u))*mass S x y 1 := by
  obtain ⟨h₀,h₁,hu⟩ := And.intro h.lo (And.intro h.hi h.one)
  have e := tail_add S x y n
  rw [e]
  rcases h.mode with ⟨rfl,rfl,hs,ht⟩|⟨rfl,hh⟩
  · have he := single_slice o.fwd.left o.fwd.right (fun he => o.fwd.free he.le)
      hs.le (show s ≤ 1 by linarith) h₀ h₁ (show 1 ≤ n+1 by omega)
    rw [slice_av,loss_add,e,Nat.cast_one,Nat.cast_add,Nat.cast_one] at he
    simp only [requireCost,measureWait,ite_true,Nat.cast_one]
    linarith only [he]
  · have he := o.double_slice hh h₀ h₁ (show 2 ≤ n+1 by omega)
    rw [slice_av,loss_add,e,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at he
    simp only [requireCost,measureWait,show (2:ℕ) ≠ 1 by decide,ite_false,Nat.cast_ofNat]
    linarith only [he]

theorem Opposed.charge_bound (o : Opposed S x y) (h : Gauge k s c n u) :
    let v := 1/scale S x y
    v * (requireCost k s c (measureWait k (wait S x) (wait S y)) -
      (1-s)*(delta S x y-(n+1+u)) - 2*c) ≤ prob S y x * charge k s c n u v := by
  let v := 1/scale S x y
  have hv : 0 < v := one_div_pos.mpr o.positive
  have e₀ := o.lower_loss n
  have e₁ := mul_le_mul_of_nonneg_left (o.cdf n) (show 0 ≤ 1+u-c by linarith [h.lo,h.core.2.2.2.1])
  have e₂ := mul_le_mul_of_nonneg_left (o.maj n) h.patch
  have e₃ := mul_le_mul_of_nonneg_left (o.maj (n+1))
    (patch_pos k (show 1-u ≤ 1 by linarith [h.lo]))
  have he := o.slice_lo h
  have hg := add_le_add (add_le_add (add_le_add e₀ e₁) e₂) e₃
  have hh := add_le_add (add_le_add (add_le_add (le_refl
    ((1-s)*(delta S x y-(n+1+u)) + 2*c)) hg)
    (le_refl ((3*c-k*s)*prob S y x))) (le_refl ((c*n-(k-1:ℝ)*s*(n+u))*mass S x y 1))
  have ht := mul_le_mul_of_nonneg_left (he.trans hh) hv.le
  rw [pow_succ (1+1/scale S x y) n,
    show mass S x y 1 = prob S y x*v by rw [← o.evaluated];unfold v;ring] at ht
  have hv₁ : v*scale S x y = 1 := one_div_mul_cancel o.positive.ne'
  dsimp only [charge]
  change v * _ ≤ _ * ((1+(1+u-c)*v+(u-c+patch k u+patch k (1-u)*(1+v))*v^2)*(1+v)^n +
    (3*c-k*s)*v + (c*n-(k-1:ℝ)*s*(n+u))*v^2)
  linarith only [ht,congrArg (fun a => a*prob S y x*(1+v)^n) hv₁]

end Balance
end
end
