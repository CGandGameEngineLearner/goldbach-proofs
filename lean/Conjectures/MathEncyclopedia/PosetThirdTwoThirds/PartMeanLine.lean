import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartPriceLog

/- MeanLine -/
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

variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P}

structure Line (S : Finset P) where
  sep : separated S
  atPos : ℕ → P
  mem : ∀ {i}, i < S.card → atPos i ∈ S
  inc : ∀ {i j}, i < j → j < S.card → mean S (atPos i) < mean S (atPos j)

namespace Line

theorem exists_line (h : separated S) (hs : S.Nonempty) : Nonempty (Line S) := by
  let r (x : S) := mean S x.val
  have he : Injective r := fun x y he => Subtype.ext (by
    by_contra hn
    exact h.distinct x.2 y.2 hn he)
  let cmp (a b : S) := r a ≤ r b
  have : IsTrans S cmp := ⟨fun _ _ _ => le_trans⟩
  have : Std.Antisymm cmp := ⟨fun _ _ h h' => he (le_antisymm h h')⟩
  have : Std.Total cmp := ⟨fun _ _ => le_total _ _⟩
  let l := (univ : Finset S).sort cmp
  have hl : l.length = S.card := by simp [l]
  have hu : l.Pairwise (fun a b => r a < r b) := by
    have hn : l.Nodup := sort_nodup _ _
    have hm : l.Pairwise cmp := pairwise_sort _ _
    exact (hm.and hn).imp (fun k => lt_of_le_of_ne k.1 fun e => k.2 (he e))
  let f (i : ℕ) := if h : i < l.length then l[i].val else hs.choose
  refine ⟨⟨h,f,?_,?_⟩⟩
  · intro i hi
    unfold f
    rw [dite_eq_left (by omega : i < l.length)]
    exact Subtype.property _
  · intro i j hij hj
    unfold f
    rw [dite_eq_left (by omega : i < l.length),dite_eq_left (by omega : j < l.length)]
    exact List.pairwise_iff_getElem.mp hu _ _ _ _ hij

variable (L : Line S) {i j k : ℕ} {x : P} {word : List P}

def h (i : ℕ) := mean S (L.atPos i)
def w (i : ℕ) := wait S (L.atPos i)
def pre (k : ℕ) := (range k).image L.atPos

theorem ne (hij : i < j) (hj : j < S.card) : L.atPos i ≠ L.atPos j :=
  fun e => (L.inc hij hj).ne (congrArg _ e)

theorem unique (hi : i < S.card) (hj : j < S.card) (he : L.atPos i = L.atPos j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (L.ne h hj he)
  · exact h
  · exact False.elim (L.ne h hi he.symm)

theorem idx_ne (hw : Ext S word) (hij : i < j) (hj : j < S.card) :
    word.idxOf (L.atPos i) ≠ word.idxOf (L.atPos j) :=
  mt (hw.inj (L.mem (hij.trans hj))).mp (L.ne hij hj)

theorem pre_mem : x ∈ L.pre k ↔ ∃ i, i < k ∧ L.atPos i = x := by
  simp [pre]

theorem in_pre (hi : i < k) : L.atPos i ∈ L.pre k := L.pre_mem.mpr ⟨i,hi,rfl⟩

theorem pre_iff (hi : i < S.card) (hk : k ≤ S.card) : L.atPos i ∈ L.pre k ↔ i < k := by
  refine ⟨?_,L.in_pre⟩
  intro h
  obtain ⟨j,hj,e⟩ := L.pre_mem.mp h
  rwa [← L.unique (hj.trans_le hk) hi e]

theorem pre_card (hk : k ≤ S.card) : (L.pre k).card = k := by
  rw [pre,card_image_iff.mpr,card_range]
  exact fun _ hi _ hj he => L.unique ((mem_range.mp hi).trans_le hk)
    ((mem_range.mp hj).trans_le hk) he

theorem pre_sub (hk : k ≤ S.card) : L.pre k ⊆ S := by
  intro y hy
  obtain ⟨j,hj,rfl⟩ := L.pre_mem.mp hy
  exact L.mem (hj.trans_le hk)

theorem pre_all : L.pre S.card = S :=
  eq_of_subset_of_card_le (L.pre_sub le_rfl) (L.pre_card le_rfl).ge

theorem onto (hx : x ∈ S) : ∃ i, i < S.card ∧ L.atPos i = x := by
  apply L.pre_mem.mp
  rwa [L.pre_all]

theorem index_lt (hi : i < S.card) (hj : j < S.card) (h : L.atPos i < L.atPos j) : i < j := by
  have hm := mean_strict (L.mem hi) (L.mem hj) h
  rcases lt_trichotomy i j with e|e|e
  · exact e
  · subst j;exact False.elim (lt_irrefl _ h)
  · have he := L.inc e hi
    unfold delta at hm
    linarith

theorem lower (hk : k ≤ S.card) : Lower S (L.pre k) := by
  refine ⟨L.pre_sub hk,?_⟩
  intro a ha b hb he
  rcases he.eq_or_lt with e|e
  · rwa [e]
  obtain ⟨i,hi,rfl⟩ := L.onto ha
  obtain ⟨j,hj,rfl⟩ := L.pre_mem.mp hb
  exact L.in_pre ((L.index_lt hi (hj.trans_le hk) e).trans hj)

theorem one (hi : i < S.card) : 1 ≤ L.w i := wait_one (L.mem hi)

theorem pair (hij : i < j) (hj : j < S.card) :
    WaitSeparation (L.w i) (L.w j) (L.h j - L.h i) :=
  L.sep.wait_gap (L.mem (hij.trans hj)) (L.mem hj) (L.inc hij hj)

theorem gap (hij : i < j) (hj : j < S.card) : 2/3 ≤ L.h j - L.h i :=
  (L.pair hij hj).short

theorem inverse (hij : i < j) (hj : j < S.card) :
    prob S (L.atPos j) (L.atPos i) < 1/3 :=
  L.sep.ordered (L.mem (hij.trans hj)) (L.mem hj) (L.inc hij hj)

theorem cases (hij : i < j) (hj : j < S.card) :
    L.atPos i < L.atPos j ∨ Opposed S (L.atPos i) (L.atPos j) :=
  L.sep.either_pair (L.mem (hij.trans hj)) (L.mem hj) (L.inc hij hj)

end Line
end Balance
end
end

/- Contact -/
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

theorem separated.contact_sum (h : separated S) (hx : x ∈ S) (hy : y ∈ S)
    (hl : mean S x < mean S y) :
    3*prob S y x + mass S x y 1 ≤ 1 + mass S y x 1 := by
  rcases h.either_pair hx hy hl with he|he
  · have hp := prob_add hx he.ne
    rw [prob_certain hx hy he] at hp
    linarith only [hp,mass_le_prob S x y 0,prob_certain hx hy he,mass_nonneg S y x 1]
  · rw [he.swap]
    linarith only [he.small]

theorem separated.adjacent (h : separated S) (hx : x ∈ S) (hy : y ∈ S)
    (hl : mean S x < mean S y) : 1 ≤ mean S y - mean S x + 2 * mass S y x 1 := by
  rcases h.either_pair hx hy hl with he|he
  · linarith only [show 1 ≤ mean S y - mean S x from mean_strict hx hy he,mass_nonneg S y x 1]
  · have hh := he.prof.adjacent
    rwa [he.evaluated,← he.swap,delta] at hh

theorem inside_bound {a b c : ℕ} (hab : a ≠ b) (hbc : b ≠ c) :
    1 ≤ hit (a < b ∧ b < c) + hit (b < a) + hit (c < b) := by
  unfold hit
  split_ifs <;> first | omega | norm_num

theorem point_contacts {a b c : ℕ} (h : a < c) :
    (a:ℝ)+1+3*hit (a < b ∧ b < c) ≤ c+hit (a+1=b)+hit (b+1=c) := by
  unfold hit
  split_ifs <;> norm_cast <;> omega

theorem point_extra {a b c : ℕ} (h : a < c) {l r : Prop}
    (hl : l → a+1 < c ∧ a+1 ≠ b) (hr : r → a+1 < c ∧ b+1 ≠ c)
    (ht : l → r → a+2 ≠ c) :
    (a:ℝ)+1+hit (a < b ∧ b < c)+hit l+hit r ≤ c := by
  unfold hit
  by_cases hl₀ : l <;> by_cases hr₀ : r <;> simp only [hl₀,hr₀,ite_true,ite_false,true_implies,false_implies] at * <;>
    split_ifs <;> norm_cast <;> omega

namespace Line
variable (L : Line S) {i j : ℕ}

def contact (j : ℕ) := if 0 < j ∧ j < S.card then mass S (L.atPos j) (L.atPos (j-1)) 1 else 0
def rebate (j : ℕ) := max (1/12-L.contact j) 0
def touch (j : ℕ) (u : List P) :=
  0 < j ∧ j < S.card ∧ u.idxOf (L.atPos j)+1 = u.idxOf (L.atPos (j-1))

theorem contact_av (j : ℕ) :
    av (orders S) (fun u => hit (L.touch j u)) = L.contact j := by
  rw [contact]
  split
  next h =>
    rw [mass_av]
    exact av_congr fun _ _ => congrArg hit (by simp [touch,h.1,h.2])
  next h =>
    have he (u : List P) : hit (L.touch j u) = 0 :=
      hit_no fun hh => h ⟨hh.1,hh.2.1⟩
    simp_rw [he]
    exact av_const (orders_nonempty _) _

theorem contact_succ (hj : j+1 < S.card) :
    L.contact (j+1) = mass S (L.atPos (j+1)) (L.atPos j) 1 := by
  rw [contact,ite_eq_left (by omega : 0 < j+1 ∧ j+1 < S.card),Nat.add_sub_cancel]

theorem contact_pos (j : ℕ) : 0 ≤ L.contact j := by
  unfold contact
  split
  · exact mass_nonneg ..
  · exact le_rfl

theorem contact_small (j : ℕ) : L.contact j ≤ 1/3 := by
  unfold contact
  split
  next h => exact (mass_le_prob _ _ _ 0).trans (L.inverse (by omega) h.2).le
  · norm_num

theorem rebate_lo (j : ℕ) : 0 ≤ L.rebate j := le_max_right .. 
theorem rebate_hi (j : ℕ) : L.rebate j ≤ 1/12 :=
  max_le (sub_le_self _ (L.contact_pos j)) (by norm_num)
theorem rebate_le (j : ℕ) : 1/12 - L.contact j ≤ L.rebate j := le_max_left ..

theorem contact_gap (hi : i+1 < S.card) :
    1-2*L.contact (i+1) ≤ L.h (i+1)-L.h i := by
  rw [L.contact_succ hi]
  exact sub_le_iff_le_add.mpr (L.sep.adjacent (L.mem (by omega)) (L.mem hi)
    (L.inc (by omega) hi))

theorem step_bonus (hi : i+1 < S.card) :
    2/3 + 2*L.rebate (i+1) ≤ L.h (i+1)-L.h i := by
  unfold rebate
  rcases max_choice (1/12 - L.contact (i+1)) 0 with he|he <;> rw [he] <;>
    linarith only [L.contact_gap hi,L.gap (Nat.lt_succ_self i) hi]

end Line
end Balance
end
end

/- Between -/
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
namespace Balance.Line
variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P}
    (L : Line S) {i : ℕ} {u : List P}

def inside (i : ℕ) (u : List P) :=
  hit (u.idxOf (L.atPos i) < u.idxOf (L.atPos (i+1)) ∧
      u.idxOf (L.atPos (i+1)) < u.idxOf (L.atPos (i+2)))

theorem inside_avg (hi : i+2 < S.card) :
    1 ≤ av (orders S) (L.inside i) + prob S (L.atPos (i+1)) (L.atPos i) +
      prob S (L.atPos (i+2)) (L.atPos (i+1)) := by
  rw [prob,prob,← av_add,← av_add]
  apply le_av (orders_nonempty _)
  intro w hw
  exact inside_bound (L.idx_ne (mem_orders.mp hw) (by omega : i < i+1) (by omega))
    (L.idx_ne (mem_orders.mp hw) (by omega : i+1 < i+2) hi)

theorem contact_line (hi : i+1 < S.card) :
    3*prob S (L.atPos (i+1)) (L.atPos i) + mass S (L.atPos i) (L.atPos (i+1)) 1 ≤
      1 + L.contact (i+1) := by
  rw [L.contact_succ hi]
  exact L.sep.contact_sum (L.mem (by omega)) (L.mem hi) (L.inc (by omega) hi)

theorem touching_pair (hi : i+2 < S.card) (h : L.atPos i < L.atPos (i+2)) :
    2 - L.contact (i+1) - L.contact (i+2) ≤ L.h (i+2) - L.h i := by
  let x := L.atPos i
  let y := L.atPos (i+1)
  let z := L.atPos (i+2)
  have h₁ : L.h i + 1 + 3*av (orders S) (L.inside i) ≤ L.h (i+2) + mass S x y 1 + mass S y z 1 := by
    rw [Line.h,Line.h,mean,mean,mass_av,mass_av,← av_smul,← av_const (orders_nonempty S) 1,
       ← av_add,← av_add,← av_add,← av_add]
    apply av_mono
    intro w hw
    have he := (mem_orders.mp hw).respects (L.mem (by omega)) (L.mem hi) h
    have hh := point_contacts (b := w.idxOf y) he
    change (w.idxOf x:ℝ)+1+1+3*hit (w.idxOf x < w.idxOf y ∧ w.idxOf y < w.idxOf z) ≤
      (w.idxOf z:ℝ)+1+hit (w.idxOf x+1 = w.idxOf y)+hit (w.idxOf y+1=w.idxOf z)
    linarith only [hh]
  linarith only [h₁,L.inside_avg hi,L.contact_line (i := i) (by omega),L.contact_line (i := i+1) hi]

theorem extra_point (hi : i+2 < S.card) (h : L.atPos i < L.atPos (i+2)) (hw : Ext S u) :
    rank u (L.atPos i) + 1 + L.inside i u + hit (L.touch i u) + hit (L.touch (i+3) u) ≤
      rank u (L.atPos (i+2)) := by
  have he := hw.respects (L.mem (by omega)) (L.mem hi) h
  unfold rank inside
  rw [add_right_comm _ (1:ℝ) 1]
  have hh := point_extra (b := u.idxOf (L.atPos (i+1))) he
    (l := L.touch i u) (r := L.touch (i+3) u)
  suffices hg : (u.idxOf (L.atPos i):ℝ)+1 + L.inside i u + hit (L.touch i u) +
      hit (L.touch (i+3) u) ≤ u.idxOf (L.atPos (i+2)) by
    unfold inside at hg; linarith only [hg]
  apply hh
  · rintro ⟨h₀,_,hl⟩
    have ha := L.idx_ne hw (by omega : i-1 < i+2) hi
    have hb := L.idx_ne hw (by omega : i-1 < i+1) (by omega)
    omega
  · rintro ⟨_,h₀,hr⟩
    rw [show i+3-1 = i+2 by omega] at hr
    have ha := L.idx_ne hw (by omega : i < i+3) h₀
    have hb := L.idx_ne hw (by omega : i+1 < i+3) h₀
    omega
  · rintro ⟨h₀,_,hl⟩ ⟨_,h₁,hr⟩
    rw [show i+3-1 = i+2 by omega] at hr
    have ha := L.idx_ne hw (by omega : i-1 < i+3) h₁
    omega

theorem surrounding (hi : i+2 < S.card) (h : L.atPos i < L.atPos (i+2)) :
    4/3 + L.contact i + L.contact (i+3) ≤ L.h (i+2) - L.h i := by
  have he := av_mono (I := orders S) (fun _ hw => L.extra_point hi h (mem_orders.mp hw))
  rw [av_add,av_add,av_add,av_add,av_const (orders_nonempty _),
    L.contact_av,L.contact_av] at he
  change L.h i+1+av (orders S) (L.inside i)+L.contact i+L.contact (i+3) ≤ L.h (i+2) at he
  linarith only [he,L.inside_avg hi,L.inverse (by omega : i < i+1) (by omega),
    L.inverse (by omega : i+1 < i+2) hi]

end Balance.Line
end
end

/- Rebate -/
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

theorem comp_rebate {u v d r q : ℝ} (hu : u ≤ 1/3) (hv : v ≤ 1/3)
    (h₁ : 3/2-r-q ≤ d) (h₂ : 2-u-v ≤ d) (hr : 0 ≤ r) (hq : 0 ≤ q) :
    3/2 + max (1/12-u) 0 + max (1/12-v) 0 - r - q ≤ d := by
  rcases max_choice (1/12-u) 0 with e|e <;>
    rcases max_choice (1/12-v) 0 with f|f <;> rw [e,f] <;> linarith

theorem free_rebate {u v d r q : ℝ} (hd : 3/2 ≤ d)
    (h₁ : 1-2*u+2/3 ≤ d) (h₂ : 1-2*v+2/3 ≤ d) (hr : 0 ≤ r) (hq : 0 ≤ q) :
    3/2 + max (1/12-u) 0 + max (1/12-v) 0 - r - q ≤ d := by
  rcases max_choice (1/12-u) 0 with e|e <;>
    rcases max_choice (1/12-v) 0 with f|f <;> rw [e,f] <;> linarith

def psi (n : ℕ) : ℝ := max (2*n/3) (3*n/4-1/6)

namespace Line
variable {P : Type} [PartialOrder P] [DecidableEq P] {S : Finset P}
  (L : Line S) {i j n : ℕ}

theorem two_steps (hi : i+2 < S.card) :
    3/2 + L.rebate (i+1) + L.rebate (i+2) - L.rebate i - L.rebate (i+3) ≤
      L.h (i+2) - L.h i := by
  by_cases he : L.atPos i ≤ L.atPos (i+2)
  · have hx := he.lt_of_ne (L.ne (by omega) hi)
    exact comp_rebate (L.contact_small _) (L.contact_small _)
      (by linarith only [L.surrounding hi hx,L.rebate_le i,L.rebate_le (i+3)])
      (L.touching_pair hi hx) (L.rebate_lo _) (L.rebate_lo _)
  have h₁ := L.inc (by omega : i < i+1) (by omega)
  have h₂ := L.inc (by omega : i+1 < i+2) hi
  refine free_rebate (L.sep.triple (L.mem (by omega)) (L.mem (by omega)) (L.mem hi) h₁ h₂ he)
    ?_ ?_ (L.rebate_lo _) (L.rebate_lo _)
  · linarith only [L.contact_gap (i := i) (by omega),L.gap (by omega : i+1 < i+2) hi]
  · linarith only [L.contact_gap (i := i+1) hi,L.gap (by omega : i < i+1) (by omega)]

theorem spread (hi : i+n < S.card) :
    3*n/4 + L.rebate (i+1) - L.rebate i - 1/12 ≤ L.h (i+n) - L.h i := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [Nat.add_zero,Nat.cast_zero]
      linarith only [L.rebate_hi (i+1),L.rebate_lo i]
    | 1 =>
      rw [Nat.cast_one]
      linarith only [L.step_bonus hi,L.rebate_lo i,L.rebate_lo (i+1)]
    | n+2 =>
      have h₂ := L.two_steps (show i+2 < S.card by omega)
      have h₀ := ih n (by omega) (i := i+2) (by omega)
      rw [show i+2+n=i+(n+2) by omega] at h₀
      rw [Nat.cast_add,Nat.cast_ofNat]
      linarith only [h₂,h₀]

theorem spread_simple (hi : i+n < S.card) :
    (2:ℝ)*n/3 ≤ L.h (i+n) - L.h i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← Nat.add_assoc]
    linarith only [ih (by omega),L.gap (Nat.lt_succ_self (i+n)) hi]

theorem spread_interval (hi : i+n < S.card) :
    psi n ≤ L.h (i+n) - L.h i := by
  exact max_le (L.spread_simple hi)
    (by linarith only [L.spread hi,L.rebate_hi i,L.rebate_lo (i+1)])

theorem spread_to (hij : i ≤ j) (hj : j < S.card) :
    psi (j-i) ≤ L.h j - L.h i := by
  have h := L.spread_interval (show i+(j-i) < S.card by omega)
  rwa [Nat.add_sub_of_le hij] at h

end Line
end Balance
end
end

/- Flow -/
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
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S A B : Finset P} {x y : P} {w u v : List P} {i j k : ℕ}

def flow (S : Finset P) (f : List P → ℕ → ℝ) :=
  av (orders S) fun w => ∑ k ∈ Finset.range S.card, f w k

theorem flow_eq (S : Finset P) (f : List P → ℕ → ℝ) :
    flow S f = ∑ k ∈ Finset.range S.card, av (orders S) (fun w => f w k) := av_sum _ _ _

theorem flow_congr {f g : List P → ℕ → ℝ}
    (h : ∀ w, Ext S w → ∀ k, k < S.card → f w k = g w k) : flow S f = flow S g :=
  av_congr fun w hw => sum_congr rfl fun k hk => h w (mem_orders.mp hw) k (mem_range.mp hk)

theorem flow_le {f g : List P → ℕ → ℝ}
    (h : ∀ w, Ext S w → ∀ k, k < S.card → f w k ≤ g w k) : flow S f ≤ flow S g :=
  av_mono fun w hw => sum_le_sum fun k hk => h w (mem_orders.mp hw) k (mem_range.mp hk)

theorem flow_add (S : Finset P) (f g : List P → ℕ → ℝ) :
    flow S (fun w k => f w k + g w k) = flow S f + flow S g := by
  simp only [flow,sum_add_distrib,av_add]

theorem flow_sub (S : Finset P) (f g : List P → ℕ → ℝ) :
    flow S (fun w k => f w k - g w k) = flow S f - flow S g := by
  simp only [flow,sum_sub_distrib,av_sub]

theorem flow_mul (S : Finset P) (c : ℝ) (f : List P → ℕ → ℝ) :
    flow S (fun w k => c * f w k) = c * flow S f := by
  simp only [flow,← mul_sum,av_smul]

theorem flow_sum (S B : Finset P) (f : List P → ℕ → P → ℝ) :
    flow S (fun w k => ∑ x ∈ B, f w k x) = ∑ x ∈ B, flow S (fun w k => f w k x) := by
  simp only [flow_eq,av_sum]
  rw [sum_comm]

theorem flow_const (S : Finset P) (c : ℝ) : flow S (fun _ _ => c) = S.card * c := by
  simp only [flow,sum_const,nsmul_eq_mul,card_range,av_const (orders_nonempty _)]

theorem flow_pick (hx : x ∈ S) (f : List P → ℕ → ℝ) :
    flow S (fun w k => hit (w.idxOf x = k) * f w k) = av (orders S) (fun w => f w (w.idxOf x)) := by
  apply av_congr
  intro w hw
  dsimp only
  rw [sum_eq_single_of_mem _ (mem_range.mpr ((mem_orders.mp hw).lt hx))]
  · rw [hit_yes rfl,one_mul]
  · intro k _ he
    rw [hit_no he.symm,zero_mul]

theorem conditional_last (hk : k < S.card) (x : P) (g : List P → ℝ) :
    av (orders S) (fun w => hit (w.idxOf x = k) * g (w.drop (k+1))) =
    av (orders S) (fun w => lastP (initial (k+1) w) x * g (w.drop (k+1))) := by
  rw [av,av,split_sum S (Nat.succ_le_of_lt hk),split_sum S (Nat.succ_le_of_lt hk)]
  congr 1
  apply integral_congr
  rintro B ⟨_,hb⟩
  let p (u : List P) := hit (u.idxOf x + 1 = u.length)
  have h₁ : blockAvg S B (fun u v => hit ((u++v).idxOf x = k) * g ((u++v).drop (k+1))) =
      blockAvg S B (fun u v => p u * g v) := by
    apply blockAvg_eq
    intro u v hu _
    have hl : u.length = k+1 := hu.len.trans hb
    rw [← hl,List.drop_left]
    congr 2
    apply propext
    by_cases hm : x ∈ u
    · rw [List.idxOf_append_of_mem hm];omega
    · rw [List.idxOf_append_of_notMem hm,List.idxOf_eq_length_iff.mpr hm];omega
  have h₂ : blockAvg S B (fun u v => lastP (initial (k+1) (u++v)) x * g ((u++v).drop (k+1))) =
      blockAvg S B (fun _ v => lastP B x * g v) := by
    apply blockAvg_eq
    intro u v hu _
    change B.card = k+1 at hb
    rw [← hb,hu.prefix_eq,← hu.len,List.drop_left]
  rw [h₁,h₂,blockAvg_mul,blockAvg_mul S B (fun _ => lastP B x),av_const (orders_nonempty _)]
  exact congrArg (· * _) (av_last B x)

theorem flow_last (hx : x ∈ S) :
    flow S (fun w k => lastP (initial (k+1) w) x) = 1 := by
  have he : flow S (fun w k => hit (w.idxOf x = k)) = 1 := by
    simpa only [mul_one,av_const (orders_nonempty _)] using flow_pick hx (fun _ _ => 1)
  rw [← he,flow_eq,flow_eq]
  apply sum_congr rfl
  intro k hk
  simpa only [mul_one] using (conditional_last (mem_range.mp hk) x (fun _ => 1)).symm

theorem Ext.after (hw : Ext S w) (hy : y ∈ S) (hk : k < S.card) (j : ℕ) :
    k + j < w.idxOf y ↔ y ∈ w.drop (k+1) ∧ j ≤ (w.drop (k+1)).idxOf y := by
  let u := w.take (k+1)
  let v := w.drop (k+1)
  have he : u ++ v = w := List.take_append_drop _ _
  have hl : u.length = k+1 := by simp [u,hw.len,hk]
  change _ ↔ y ∈ v ∧ j ≤ v.idxOf y
  rw [← he]
  by_cases hu : y ∈ u
  · have hv : y ∉ v := by
      have hd : (u ++ v).Nodup := by rw [he];exact hw.nd
      exact fun h => (List.nodup_append.mp hd).2.2 y hu y h rfl
    have := List.idxOf_lt_length_iff.mpr hu
    rw [List.idxOf_append_of_mem hu]
    exact ⟨fun hl' => by omega,fun h => (hv h.1).elim⟩
  · have hv : y ∈ v := (List.mem_append.mp (show y ∈ u ++ v by rw [he];exact hw.mem.mpr hy)).resolve_left hu
    rw [List.idxOf_append_of_notMem hu]
    simp only [hv,true_and];omega

theorem flow_tail (hx : x ∈ S) (hy : y ∈ S) (j : ℕ) :
    flow S (fun w k => lastP (initial (k+1) w) x * hit (k+j < w.idxOf y)) = tail S x y j := by
  rw [tail,← flow_pick hx (fun w k => hit (k+j < w.idxOf y)),flow_eq,flow_eq]
  apply sum_congr rfl
  intro k hk
  let g (v : List P) := hit (y ∈ v ∧ j ≤ v.idxOf y)
  have he := conditional_last (mem_range.mp hk) x g
  refine Eq.trans (av_congr ?_) (he.symm.trans (av_congr ?_))
  · intro w hw
    rw [(mem_orders.mp hw).after hy (mem_range.mp hk) j]
  · intro w hw
    rw [(mem_orders.mp hw).after hy (mem_range.mp hk) j]

end Balance
end
end

/- Occupancy -/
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
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S A B : Finset P} {x y : P} {w : List P} {i j k : ℕ}

theorem hit_range {n a b : ℕ} (hb : b ≤ n) :
    ∑ k ∈ Finset.range n, hit (a ≤ k ∧ k < b) = ((b-a : ℕ) : ℝ) := by
  rw [sum_hit]
  have he : (Finset.range n).filter (fun k => a ≤ k ∧ k < b) = Ico a b := by
    ext k
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [he,Nat.card_Ico]

theorem flow_occupy (hx : x ∈ S) :
    flow S (fun w k => hit (x ∈ initial (k+1) w)) = S.card + 1 - mean S x := by
  rw [mean,← av_const (orders_nonempty S) ((S.card : ℝ)+1),← av_sub]
  unfold flow
  apply av_congr
  intro w hw
  have h := mem_orders.mp hw
  have hi := h.lt hx
  calc
    _ = ∑ k ∈ Finset.range S.card, hit (w.idxOf x ≤ k ∧ k < S.card) := by
      apply sum_congr rfl
      intro k hk
      dsimp only
      rw [h.mem_prefix hx,Nat.lt_succ_iff,and_iff_left (mem_range.mp hk)]
    _ = _ := by
      rw [hit_range le_rfl,Nat.cast_sub hi.le,rank];ring

theorem flow_area (hx : x ∈ S) (hy : y ∈ S) (j : ℕ) :
    flow S (fun w k => hit (x ∈ initial (k+1) w) * hit (k+j < w.idxOf y)) = area S x y j := by
  unfold flow area
  apply av_congr
  intro w hw
  have h := mem_orders.mp hw
  calc
    _ = ∑ k ∈ Finset.range S.card, hit (w.idxOf x ≤ k ∧ k < w.idxOf y - j) := by
      apply sum_congr rfl
      intro k _
      dsimp only
      rw [h.mem_prefix hx,Nat.lt_succ_iff,← hit_and,Nat.lt_sub_iff_add_lt]
    _ = _ := by
      rw [hit_range ((Nat.sub_le _ _).trans (h.lt hy).le),Nat.sub_sub,add_comm j]

theorem Ext.terminal_at (h : Ext S w) (hx : x ∈ S) (hk : k < S.card) :
    terminal (initial (k+1) w) x ↔ w.idxOf x ≤ k ∧ k < entry (up S x) w - 1 := by
  have ht := h.piece (k+1)
  have hu : up S x ⊆ S := filter_subset _ _
  have hk' : k+1 ≤ w.length := by rw [h.len];exact hk
  rw [terminal,h.mem_prefix hx,Nat.lt_succ_iff,Nat.lt_sub_iff_add_lt,h.entry_index hu hk']
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro hp a ha
    obtain ⟨ha,hx'⟩ := mem_filter.mp ha
    exact le_of_not_gt fun h' => hx'.ne (hp _ ((h.mem_prefix ha _).mpr h') hx'.le).symm
  · intro hp a ha hl
    rcases hl.eq_or_lt with he|he
    · exact he.symm
    · have ha' := ht.1.1 ha
      exact ((hp a (mem_filter.mpr ⟨ha',he⟩)).not_gt ((h.mem_prefix ha' _).mp ha)).elim

theorem Ext.first_up (h : Ext S w) (hx : x ∈ S) :
    w.idxOf x + 1 < entry (up S x) w := by
  apply (h.entry_index (A := up S x) (filter_subset _ _) (Nat.succ_le_of_lt (h.pos hx))).mpr
  intro a ha
  obtain ⟨ha,hl⟩ := mem_filter.mp ha
  exact h.respects hx ha hl

theorem flow_maximal (hx : x ∈ S) :
    flow S (fun w k => hit (terminal (initial (k+1) w) x)) = wait S x := by
  rw [← av_lead hx]
  unfold flow
  apply av_congr
  intro w hw
  have h := mem_orders.mp hw
  have hu := h.first_up hx
  have hb : entry (up S x) w - 1 ≤ S.card := by
    have he := entry_le (up S x) w
    rw [h.len] at he;omega
  calc
    _ = ∑ k ∈ Finset.range S.card, hit (w.idxOf x ≤ k ∧ k < entry (up S x) w - 1) := by
      exact sum_congr rfl fun k hk => congrArg hit (propext (h.terminal_at hx (mem_range.mp hk)))
    _ = _ := by
      rw [hit_range hb,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one,lead,rank]
      ring

end Balance
end
end

/- Overlap -/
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
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S A B : Finset P} {x y : P} {w : List P} {i j k : ℕ}

def overlap (S B : Finset P) (x : P) :=
  flow S (fun w k => min (lastP B x) (lastP (initial (k+1) w) x))

theorem lastP_out (hx : x ∉ B) : lastP B x = 0 := lastP_zero fun h => hx h.1

theorem lastP_total (h : A ⊆ B) : ∑ x ∈ B, lastP A x ≤ 1 := by
  rw [← sum_subset h (fun x _ hn => lastP_out hn)]
  rcases A.eq_empty_or_nonempty with e|ne
  · simp [e]
  exact (lastP_sum ne).le

theorem share (ha : Lower S A) (hb : Lower S B) (hx : x ∈ A) :
    lastP A x * hit (x ∈ B) + lastP B x ≤
      min (lastP A x) (lastP B x) + lastP (A ∩ B) x := by
  by_cases hy : x ∈ B
  · have hi := mem_inter.mpr ⟨hx,hy⟩
    have h₁ := ((ha.inter hb).narrow ha.1 inter_subset_left).last hi
    have h₂ := ((ha.inter hb).narrow hb.1 inter_subset_right).last hi
    rw [hit_yes hy,mul_one]
    rcases le_total (lastP A x) (lastP B x) with h|h
    · rw [min_eq_left h]
      exact add_le_add_right h₂ _
    · rw [min_eq_right h,add_comm (lastP B x)]
      exact add_le_add_left h₁ _
  · rw [hit_no hy,mul_zero,lastP_out hy,min_eq_right (lastP_nonneg A x),zero_add,zero_add]
    exact lastP_nonneg _ _

theorem share_all (ha : Lower S A) (hb : Lower S B) :
    (∑ x ∈ A, (lastP A x * hit (x ∈ B) + lastP B x)) ≤
      (∑ x ∈ A, min (lastP A x) (lastP B x)) + 1 := by
  have he := sum_le_sum (s := A) (fun x hx => share ha hb hx)
  rw [sum_add_distrib (f := fun x => min (lastP A x) (lastP B x))] at he
  exact he.trans (add_le_add le_rfl (lastP_total inter_subset_left))

theorem overlap_lower (ha : Lower S A) (hn : A.Nonempty) :
    A.card + 1 - (∑ x ∈ A, lastP A x * mean S x) ≤ ∑ x ∈ A, overlap S A x := by
  have he : flow S (fun w k => ∑ x ∈ A, (lastP A x * hit (x ∈ initial (k+1) w) +
        lastP (initial (k+1) w) x)) ≤
      flow S (fun w k => (∑ x ∈ A, min (lastP A x) (lastP (initial (k+1) w) x)) + 1) :=
    flow_le fun w hw k _ => share_all ha (hw.piece (k+1)).1
  rw [flow_sum,flow_add,flow_sum,flow_const,mul_one] at he
  have hl : (∑ x ∈ A, flow S (fun w k => lastP A x * hit (x ∈ initial (k+1) w) +
      lastP (initial (k+1) w) x)) =
      ∑ x ∈ A, (lastP A x * ((S.card : ℝ)+1 - mean S x) + 1) := by
    apply sum_congr rfl
    intro x hx
    rw [flow_add,flow_mul,flow_occupy (ha.1 hx),flow_last (ha.1 hx)]
  rw [hl,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at he
  simp_rw [mul_sub] at he
  rw [sum_sub_distrib,← sum_mul,lastP_sum hn,one_mul] at he
  unfold overlap
  linarith only [he]

theorem overlap_nonneg (S B : Finset P) (x : P) : 0 ≤ overlap S B x :=
  av_nonneg fun _ _ => sum_nonneg fun _ _ => le_min (lastP_nonneg ..) (lastP_nonneg ..)

theorem overlap_cap (hx : x ∈ S) (B : Finset P) : overlap S B x ≤ 1 := by
  exact (flow_le (S := S) (f := fun w k => min (lastP B x) (lastP (initial (k+1) w) x))
    (g := fun w k => lastP (initial (k+1) w) x)
    (fun _ _ _ _ => min_le_right ..)).trans_eq (flow_last hx)

theorem overlap_wait (hx : x ∈ S) (B : Finset P) : overlap S B x ≤ lastP B x * wait S x := by
  rw [← flow_maximal hx,← flow_mul]
  apply flow_le
  intro w _ k _
  by_cases h : terminal (initial (k+1) w) x
  · rw [hit_yes h,mul_one]
    exact min_le_left ..
  · rw [hit_no h,mul_zero,lastP_zero h]
    exact min_le_right ..

theorem overlap_tail (hx : x ∈ S) (hy : y ∈ S) (B : Finset P) (j : ℕ) :
    overlap S B x ≤ 1 - tail S x y j + lastP B x * area S x y j := by
  have he : flow S (fun w k => min (lastP B x) (lastP (initial (k+1) w) x) +
         lastP (initial (k+1) w) x * hit (k+j < w.idxOf y)) ≤
      flow S (fun w k => lastP (initial (k+1) w) x +
        lastP B x * (hit (x ∈ initial (k+1) w) * hit (k+j < w.idxOf y))) := by
    apply flow_le
    intro w _ k _
    by_cases hlt : k+j < w.idxOf y
    · rw [hit_yes hlt,mul_one,mul_one,add_comm]
      apply add_le_add le_rfl
      by_cases h : x ∈ initial (k+1) w
      · rw [hit_yes h,mul_one];exact min_le_left ..
      · rw [hit_no h,mul_zero,lastP_out h];exact min_le_right ..
    · rw [hit_no hlt,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
      exact min_le_right ..
  rw [flow_add,flow_add,flow_mul,flow_area hx hy,flow_last hx,flow_tail hx hy] at he
  unfold overlap
  linarith only [he]

theorem Opposed.overlap_est (h : Opposed S x y) (B : Finset P) (j : ℕ) :
    overlap S B x ≤ prob S y x * (1+1/scale S x y)^j +
      lastP B x * (delta S x y - j + prob S y x * scale S x y * (1+1/scale S x y)^j) := by
  apply le_trans (overlap_tail h.fwd.left h.fwd.right B j)
  apply add_le_add (h.cdf j)
  apply mul_le_mul_of_nonneg_left _ (lastP_nonneg ..)
  have he := h.lower_loss j
  rw [loss] at he
  linarith only [he]

end Balance
end
end

/- Prices -/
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
namespace Pricing
variable {l a b c m g d w : ℝ}

def Policy (l m g : ℝ) :=
  ∀ j : ℕ, g ≤ (1 + m*l)*(1+1/l)^j / 3 - m*j

theorem interpolate (hl : 1 ≤ l) (hm : 0 ≤ m) (hc : 1 < 3*c) (hp : Policy l m g)
    (h : ∀ j : ℕ, (1+1/l)^j ≤ 3*c → a*l+b ≤ (j : ℝ) + l*(3*c/(1+1/l)^j-1)) :
    g ≤ c + m * ((c-a)*l-b) := by
  have h₀ : 0 < l := by linarith
  let r := 1 + 1/l
  have hr : 0 < r := by dsimp [r];positivity
  obtain ⟨j,hj,hj'⟩ := threshold_index h₀ hc
  let u := l * (3*c/r^j-1)
  have hu : 0 ≤ u := mul_nonneg h₀.le (sub_nonneg.mpr ((one_le_div (by positivity)).mpr hj))
  have hu' : u ≤ 1 := by
    have hk : 3*c/r^j ≤ r :=
      (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm r,← pow_succ];exact hj')
    calc
      u ≤ l * (r-1) := mul_le_mul_of_nonneg_left (by linarith only [hk]) h₀.le
      _ = 1 := by dsimp [r];field_simp;ring
  have hg : g ≤ (1+m*l)*((1-u)*r^j + u*r^(j+1))/3 - m*(j+u) := by
    have h₁ := hp j
    have h₂ := hp (j+1)
    rw [Nat.cast_succ] at h₂
    change g ≤ (1+m*l)*r^j / 3 - m*j at h₁
    change g ≤ (1+m*l)*r^(j+1) / 3 - m*((j:ℝ)+1) at h₂
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu'),mul_le_mul_of_nonneg_left h₂ hu]
  have eq : (1-u)*r^j + u*r^(j+1) = 3*c := by
    rw [pow_succ]
    calc
      _ = r^j + u * r^j * (1/l) := by dsimp [r];ring
      _ = _ := by dsimp [u];field_simp;ring
  rw [eq] at hg
  have h₃ : a*l+b ≤ j+u := h j hj
  linarith only [hg,mul_le_mul_of_nonneg_left h₃ hm]

theorem line₁ (hl : 1 ≤ l) (hm : 0 ≤ m) (hp : Policy l m g) :
    g ≤ 0.62 - m*0.236 := by
  linarith only [interpolate hl hm (by norm_num : (1:ℝ) < 3*0.62) hp (index_long hl)]

theorem line₂ (hl : 1 ≤ l) (hm : 0 ≤ m) (hw : 0 ≤ w)
    (hd : 0.49 + 0.0986*l ≤ d) (hg : g + m*d ≤ m*w) (hp : Policy l m g) :
    g ≤ 0.251 + m * (0.497*w-0.289) := by
  have he := interpolate hl hm (by norm_num : (1:ℝ) < 3*0.4973) hp (index_short hl)
  linarith only [he,hg,hm,mul_nonneg hm hw,mul_le_mul_of_nonneg_left hd hm]

theorem line₃ (hm : 0 ≤ m) (hw : 0 ≤ w)
    (hd : 0.49 + 0.0986*l ≤ d) (hg : g + m*d ≤ m*w) (hp : Policy l m g) :
    g ≤ 0.077 + m * (0.772*w-0.378) := by
  have he := hp 0
  rw [pow_zero,Nat.cast_zero,mul_zero] at he
  linarith only [he,hg,hm,mul_nonneg hm hw,mul_le_mul_of_nonneg_left hd hm]

end Pricing

variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S B : Finset P} {x y : P}

theorem Opposed.policy (h : Opposed S x y) (B : Finset P) :
    Pricing.Policy (scale S x y) (lastP B x) (overlap S B x - lastP B x * delta S x y) := by
  intro j
  have he := h.overlap_est B j
  have hp := h.positive
  have hm := lastP_nonneg B x
  have hc := mul_le_mul_of_nonneg_left h.small.le
    (show 0 ≤ (1+lastP B x*scale S x y)*(1+1/scale S x y)^j by positivity)
  linarith only [he,hc]

structure Prices (g m w : ℝ) : Prop where
  first : g ≤ 0.62 - m*0.236
  second : g ≤ 0.251 + m*(0.497*w-0.289)
  third : g ≤ 0.077 + m*(0.772*w-0.378)

theorem Opposed.prices (h : Opposed S x y) (B : Finset P) :
    Prices (overlap S B x - lastP B x * delta S x y) (lastP B x) (wait S x) := by
  have hm := lastP_nonneg B x
  have hw := zero_le_one.trans (wait_one h.fwd.left)
  have hg : overlap S B x - lastP B x * delta S x y + lastP B x * delta S x y ≤
      lastP B x * wait S x := by rw [sub_add_cancel];exact overlap_wait h.fwd.left B
  exact ⟨Pricing.line₁ h.one hm (h.policy B),Pricing.line₂ h.one hm hw h.prof.linear hg (h.policy B),
    Pricing.line₃ hm hw h.prof.linear hg (h.policy B)⟩

end Balance
end
end
