import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.Agenda
import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartBookMatrix

/- Moves -/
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
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

theorem bit_index (i : ℕ) : indexBit i = 2^i := by
  change 1 <<< i = _
  rw [Nat.shiftLeft_eq,one_mul]

theorem bit_has : has a i = true ↔ a.testBit i = true := by
  rw [has,Nat.beq_eq]
  change (a >>> i) &&& 1 = 1 ↔ _
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]

theorem tag_on (a i j : ℕ) :
    (Nat.lor a (indexBit i)).testBit j = true ↔ a.testBit j = true ∨ i = j := by
  rw [bit_index,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]

theorem tag_off (a i j : ℕ) :
    (removeCode a i).testBit j = true ↔ a.testBit j = true ∧ i ≠ j := by
  rw [removeCode,Bool.cond_eq_ite,bit_index]
  split
  · rename_i h
    have hm := bit_has.mp h
    change (a ^^^ 2^i).testBit j = true ↔ _
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases he : i = j
    · subst j;simp [hm]
    simp [he]
  rename_i h
  have hm := mt bit_has.mpr h
  by_cases he : i = j
  · subst j;simp [hm]
  simp [he]

theorem same_eq {g h : Goal} : same g h = true ↔ g = h := by
  cases g;cases h
  simp only [same,Bool.and_eq_true,Nat.beq_eq,Goal.mk.injEq,and_assoc]

theorem same_list {s t : List Goal} (h : sameList s t = true) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [sameList]
  | cons x l ih =>
    cases t with
    | nil => simp [sameList] at h
    | cons y u =>
      rw [sameList,Bool.and_eq_true,same_eq] at h
      rw [h.1,ih h.2]

theorem allowed_mem {g : Goal} {l : List ℕ} (ha : a ∈ l) (hf : g.f.testBit a = false) :
    extend g a ∈ allowed g l := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [allowed,Bool.cond_eq_ite]
    rcases List.mem_cons.mp ha with rfl|ha
    · rw [ite_eq_right (mt bit_has.mp (by simp [hf]))]
      exact List.mem_cons_self
    split
    · exact ih ha
    exact List.mem_cons_of_mem _ (ih ha)

end Balance.Packet
end
end

/- RowBits -/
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
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

def pushed (p n a : ℕ) := p + a*2^(12*n)

theorem pushed_lt {p : ℕ} (hp : p < 2^(12*n)) (ha : a < 2^12) :
    pushed p n a < 2^(12*(n+1)) := by
  rw [pushed,Nat.mul_succ,add_comm (12*n),pow_add]
  have h := Nat.mul_le_mul_right (2^(12*n)) ha
  rw [Nat.succ_mul] at h
  omega

theorem pushed_get {p : ℕ} (hp : p < 2^(12*n)) (ha : a < 2^12) :
    preds (pushed p n a) n = a := by
  rw [preds_eq,pushed,mul_comm a,Nat.add_mul_div_left _ _ (two_pow_pos _),
    Nat.div_eq_of_lt hp,zero_add,Nat.mod_eq_of_lt ha]

theorem pushed_old {p : ℕ} (a : ℕ) (hi : i < n) :
    preds (pushed p n a) i = preds p i := by
  have hd : 2^(12*i)*2^12 ∣ 2^(12*n) := by
    rw [← pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  have he := fun z => Nat.mod_mod_of_dvd z hd
  rw [preds_eq,preds_eq,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self p,
    ← he,← he p,pushed,Nat.add_mul_mod_self_right]

theorem extend_p (g : Goal) (a : ℕ) : (extend g a).p = pushed g.p g.n a := by
  change g.p + (a <<< (12*g.n)) = _
  rw [Nat.shiftLeft_eq]
  rfl

end Balance.Packet
end
end

/- Scenario -/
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
namespace Balance.Line
open Balance.Packet Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C I J H K : Finset P}
  {x y : P} {p a b d i j k m n : ℕ} (L : Line S)

variable {g : Goal}

def later (n a : ℕ) := ∃ C, L.occurs n C ∧ L.code C = a

structure Scenario (g : Goal) : Prop where
  many : 12 ≤ S.card
  nz : 1 ≤ g.n
  cap : g.n ≤ 11
  shape : g.p < 2^(12*g.n)
  fit : L.Fits g.n g.p
  absent : ∀ C, L.occurs g.n C → g.f.testBit (L.code C) = false
  need : ∀ a, g.must.testBit a = true → L.later g.n a

theorem occurs_sub (h : L.occurs n C) : C ⊆ S := by
  obtain ⟨i,_,_,rfl⟩ := h
  exact filter_subset _ _

theorem later_code_iff (hc : C ⊆ S) : L.later n (L.code C) ↔ L.occurs n C := by
  refine ⟨?_,fun h => ⟨C,h,rfl⟩⟩
  rintro ⟨A,h,e⟩
  exact ((L.code_eq (L.occurs_sub h) hc).mp e) ▸ h

theorem later_zero : L.later n 0 ↔ L.occurs n ∅ := by rw [← L.code_empty,L.later_code_iff (empty_subset _)]

theorem initial (hc : 12 ≤ S.card) (he : L.occurs 1 ∅) : L.Scenario firstGoal := by
  refine ⟨hc,by decide,by decide,by decide,?_,?_,?_⟩
  · intro i hi
    change i < 1 at hi
    have h := L.minimal (by omega)
    rw [show i = 0 by omega,(available_iff h.1).mp h,L.code_empty]
    rfl
  · intro C _
    change Nat.testBit 0 _ = false
    simp
  intro a ha
  change Nat.testBit 1 a = true at ha
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at ha
  rw [ha,L.later_zero]
  exact he

namespace Scenario
variable {L} (w : L.Scenario g)
include w

theorem enough : g.n < S.card := lt_of_le_of_lt w.cap (lt_of_lt_of_le (by decide) w.many)

theorem require (h : L.later g.n a) : L.Scenario (requireCode g a) := by
  refine ⟨w.many,w.nz,w.cap,w.shape,w.fit,w.absent,?_⟩
  intro b hb
  rcases (tag_on g.must a b).mp hb with h'|rfl
  · exact w.need b h'
  exact h

theorem forbid (h : ¬L.later g.n a) : L.Scenario (forbidCode g a) := by
  refine ⟨w.many,w.nz,w.cap,w.shape,w.fit,?_,w.need⟩
  intro C hc
  apply Bool.eq_false_iff.mpr
  intro ht
  rcases (tag_on g.f a _).mp ht with ht|ht
  · rw [w.absent C hc] at ht
    contradiction
  exact h ⟨C,hc,ht.symm⟩

theorem extension (hn : g.n < 11) : L.Scenario (extend g (L.code (down S (L.atPos g.n)))) := by
  let C := down S (L.atPos g.n)
  have hh : L.code C < 2^12 :=
    bits_lo (L.code_bound (L.pre_down w.enough) w.enough.le) (by omega)
  refine ⟨w.many,Nat.succ_pos _,hn,?_,?_,?_,?_⟩
  · rw [extend_p]
    exact pushed_lt w.shape hh
  · intro i hi
    rw [extend_p]
    change i < g.n + 1 at hi
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|h
    · exact pushed_get w.shape hh
    rw [pushed_old _ h,w.fit i h]
  · rintro A ⟨i,hi,hx,hA⟩
    exact w.absent A ⟨i,(Nat.le_succ _).trans hi,hx,hA⟩
  intro a ha
  obtain ⟨he,hne⟩ := (tag_off _ _ _).mp ha
  obtain ⟨A,⟨i,hi,hs,hc⟩,hx⟩ := w.need a he
  refine ⟨A,⟨i,?_,hs,hc⟩,hx⟩
  exact lt_of_le_of_ne hi (fun e => hne ((congrArg (fun j => L.code (down S (L.atPos j))) e).trans
    ((congrArg L.code hc).trans hx)))

theorem fork (hn : g.n < 11) : ∃ h ∈ choicesOf g, L.Scenario h := by
  have hm := (L.ideal_codes w.enough.le w.fit).mpr ⟨_,L.lower_down w.enough,rfl⟩
  exact ⟨_,allowed_mem hm (w.absent _ ⟨_,le_rfl,w.enough,rfl⟩),w.extension hn⟩

end Scenario

end Balance.Line
end
end

/- ScoreBound -/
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
namespace Balance.Line
open Balance.Packet Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C I J H K : Finset P}
  {x y : P} {p a b d i j k m n : ℕ} (L : Line S)

def measured (n : ℕ) (s : Score) : Tariff P where
  start := s.const
  rate J := (Packet.charge (L.code J) s.rate : ℝ)
  move J x := (cost (L.code J) (L.atom x) s.turn : ℝ)
  take J x := if L.atom x = indexBit (n-1) then
      (if dis (L.code J) (indexBit (n-1)) then (penalty (L.code J) s.late:ℝ) else 0) else 0
  stop J := if dis (L.code J) (indexBit (n-1)) then (penalty (L.code J) s.late:ℝ) else 0

def average (n : ℕ) (s : Score) := (L.measured n s).expect S (L.pre n)

def material (n p f h : ℕ) (s : Score) : Layer :=
  ⟨pads (ideals n p).length,{s with const := Int.sub s.const (.ofNat (Nat.mul n Packet.scale))},
    indexBit (n-1),f,h,lo n⟩

theorem agreement (hn : n ≤ S.card) (h : L.Fits n p) (f a : ℕ) (s : Score) :
    Tariff.Agree (L.pre n) ((L.book hn h).tariff (material n p f a s)) (L.measured n s) := by
  refine ⟨?_,?_⟩
  · change (((s.const - ↑(n * Packet.scale):ℤ):ℝ) + ↑(L.pre n).card * Tariff.extra) = (s.const:ℝ)
    rw [Int.cast_sub,Int.cast_natCast,Nat.cast_mul,Book.scale_eq,L.pre_card hn]
    ring
  exact fun _ _ => ⟨rfl,rfl,fun _ _ => ⟨rfl,rfl⟩⟩

theorem positive_check {g : Goal} {s : Score}
    (w : L.Scenario g) (hc : check g.n g.p g.f a i j s = true) :
    0 < L.average g.n s := by
  have hn := w.enough.le
  let F := L.book hn w.fit
  let u := material g.n g.p g.f a s
  have hp : F.Passed u := by
    apply F.passed (d := i) (z := j)
    · rw [show F.size = _ from L.num_keys hn w.fit];rfl
    · exact (L.code_pre hn).symm
    rw [show F.keys.map F.code = _ from L.ready_keys hn w.fit]
    exact hc
  rw [average,← Tariff.expect_agree _ _ (L.agreement hn w.fit g.f a s)]
  exact hp.positive (L.lower hn) (fun _ hx _ =>
    L.code_enabled hn w.fit u (w.absent _ (L.ext_occurs hn hx)))

end Balance.Line
end
end

/- ListsFee -/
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
namespace Balance.Packet
variable {a b c d i j k m n x y z : ℕ}

theorem add_int (x y : ℤ) : Int.add x y = x+y := rfl
theorem add_nat (x y : ℕ) : Nat.add x y = x+y := rfl
theorem mul_nat (x y : ℕ) : Nat.mul x y = x*y := rfl
theorem sub_nat (x y : ℕ) : Nat.sub x y = x-y := rfl

theorem charge_append (a : ℕ) (l r : List Cash) :
    charge a (l++r) = charge a l + charge a r := by
  induction l with
  | nil => change _ = 0+_;rw [zero_add];rfl
  | cons x l ih =>
    cases x <;> simp only [List.cons_append,charge,ih,Bool.cond_eq_ite,add_int] <;>
      split <;> simp [add_assoc]

theorem cost_append (a b : ℕ) (l r : List Toll) :
    cost a b (l++r) = cost a b l + cost a b r := by
  induction l with
  | nil => change _ = 0+_;rw [zero_add];rfl
  | cons x l ih =>
    simp only [List.cons_append,cost,ih,Bool.cond_eq_ite,add_int]
    split <;> simp [add_assoc]

theorem penalty_append (a : ℕ) (l r : List Late) :
    penalty a (l++r) = penalty a l + penalty a r := by
  induction l with
  | nil => change _ = 0+_;rw [zero_add];rfl
  | cons x l ih =>
    simp only [List.cons_append,penalty,ih,Bool.cond_eq_ite,add_nat]
    split <;> simp [add_assoc]

end Balance.Packet
end
end

/- FareFinish -/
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
namespace Balance.Exterior
open Balance.Matrix
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S I J H K A : Finset P} {x y : P} {u v w zs : List P}

theorem finish_cons (hw : Ext S (x::w)) (ha : A ⊆ S) (hn : A.Nonempty) :
    finish A (x::w) = finish (A.erase x) w + 1 := by
  have h := hw.drop_head.2
  have he : A.erase x ⊆ S.erase x := erase_subset_erase x ha
  have hp := finish_le (A.erase x) w
  apply le_antisymm
  · apply (hw.finish_index ha (by simp only [List.length_cons];omega)).mpr
    intro y hy
    by_cases hyx : x = y
    · simp [hyx]
    rw [List.idxOf_cons_ne w hyx]
    exact Nat.add_lt_add_right (h.finished he (mem_erase.mpr ⟨Ne.symm hyx,hy⟩)) 1
  have h₁ := finish_le A (x::w)
  obtain ⟨y,hy⟩ := hn
  have h₂ := hw.finished ha hy
  rw [List.length_cons] at h₁
  have h₃ : finish (A.erase x) w ≤ finish A (x::w) - 1 := by
    apply (h.finish_index he (by omega)).mpr
    intro z hz
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    have := hw.finished ha hz
    rw [List.idxOf_cons_ne w (Ne.symm hne)] at this
    omega
  omega

theorem finish_single (h : Ext S w) (hx : x ∈ S) :
    (finish {x} w : ℝ) = rank w x := by
  have hs := singleton_subset_iff.mpr hx
  have hu : finish {x} w ≤ w.idxOf x + 1 := by
    apply (h.finish_index hs (h.pos hx)).mpr
    simp
  have hl := h.finished hs (mem_singleton_self x)
  unfold rank
  exact_mod_cast (show finish {x} w = w.idxOf x + 1 by omega)

omit [PartialOrder P] in
theorem remaining (h : A ⊆ I) :
    (if x ∈ I then A \ insert x J else A \ J) = (A \ J).erase x := by
  ext y
  by_cases he : x ∈ I
  · simp only [he,ite_true,mem_erase,mem_sdiff,mem_insert]
    tauto
  simp only [he,ite_false,mem_erase,mem_sdiff]
  exact ⟨fun hm => ⟨fun e => he (e ▸ h hm.1),hm⟩,And.right⟩


end Balance.Exterior
end
end

/- FareRank -/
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
namespace Balance.Exterior
open Balance.Matrix
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S I J H K A : Finset P} {x y : P} {u v w zs : List P}

namespace Tariff

def latest (A : Finset P) : Tariff P :=
  ⟨0,fun J => hit (¬A ⊆ J),fun _ _ => 0,fun _ _ => 0,fun _ => 0⟩

def earliest (A : Finset P) : Tariff P :=
  ⟨0,fun J => hit (Disjoint J A),fun _ _ => 0,fun _ _ => 0,fun _ => 0⟩

variable (b : Bool)

theorem bill_latest (ha : A ⊆ I) (hw : Ext S w) (hs : A \ J ⊆ S) :
    (latest A).bill I b J w = finish (A \ J) w := by
  induction w generalizing S J b with
  | nil => simp [bill,latest,finish,entry]
  | cons x w ih =>
    have h := hw.drop_head.2
    have hr := remaining (J := J) (x := x) ha
    have he := erase_subset_erase x hs
    have hv : hit (¬A ⊆ J) + (finish ((A \ J).erase x) w : ℝ) = finish (A \ J) (x::w) := by
      by_cases hm : A ⊆ J
      · simp [hit,hm,sdiff_eq_empty_iff_subset.mpr hm,finish_empty]
      rw [hit_yes hm,finish_cons hw hs (sdiff_nonempty.mpr hm)]
      push_cast
      ring
    rw [bill]
    by_cases hx : x ∈ I
    · rw [ite_eq_left hx] at hr
      rw [ite_eq_left hx,ih b h (hr.symm ▸ he),hr]
      simpa only [named,latest,ite_self,add_zero,sub_zero] using hv
    rw [ite_eq_right hx] at hr
    rw [ite_eq_right hx,ih false h (hr.symm ▸ he)]
    simpa only [named,latest,ite_self,add_zero,sub_zero,← hr] using hv

theorem expect_latest (ha : A ⊆ I) (hi : I ⊆ S) :
    expect S I (latest A) = lastIn S A := by
  refine av_congr fun w hw => ?_
  rw [total,bill_latest true ha (mem_orders.mp hw) (Subset.trans sdiff_subset (Subset.trans ha hi)),
    sdiff_empty]
  simp [latest]

theorem expect_rank (hx : x ∈ I) (hi : I ⊆ S) :
    expect S I (latest {x}) = mean S x := by
  rw [expect_latest (singleton_subset_iff.mpr hx) hi]
  exact av_congr fun _ hw => finish_single (mem_orders.mp hw) (hi hx)

theorem bill_earliest (ha : A ⊆ I) (hn : A.Nonempty) (hw : Ext S w) (hs : A \ J ⊆ S) :
    (earliest A).bill I b J w = if Disjoint J A then (entry A w : ℝ) else 0 := by
  induction w generalizing S J b with
  | nil =>
    obtain ⟨z,hz⟩ := hn
    have hz' : z ∈ J := by
      by_contra h
      exact List.not_mem_nil (hw.mem.mpr (hs (mem_sdiff.mpr ⟨hz,h⟩)))
    have hd : ¬Disjoint J A := fun h => disjoint_left.mp h hz' hz
    simp [bill,earliest,hd]
  | cons x w ih =>
    have h := hw.drop_head.2
    have hr := remaining (J := J) (x := x) ha
    have he := erase_subset_erase x hs
    rw [bill,entry_cons]
    by_cases hx : x ∈ I
    · rw [ite_eq_left hx] at hr
      rw [ite_eq_left hx,ih b h (hr.symm ▸ he)]
      by_cases d : Disjoint J A <;> by_cases e : x ∈ A <;>
        simp [named,earliest,hit,d,e,disjoint_insert_left]
    rw [ite_eq_right hx] at hr
    rw [ite_eq_right hx,ih false h (hr.symm ▸ he)]
    have hni : x ∉ A := fun e => hx (ha e)
    by_cases d : Disjoint J A <;> simp [earliest,hit,d,hni]

theorem expect_earliest (ha : A ⊆ I) (hi : I ⊆ S) (hn : A.Nonempty) :
    expect S I (earliest A) = firstIn S A := by
  refine av_congr fun w hw => ?_
  rw [total,bill_earliest true ha hn (mem_orders.mp hw) (Subset.trans sdiff_subset (Subset.trans ha hi))]
  simp [earliest]

end Tariff

end Balance.Exterior
end
end

/- ScoreCash -/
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
namespace Balance.Line
open Balance.Packet Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C I J H K : Finset P}
  {x y : P} {p a b d i j k m n : ℕ} (L : Line S)

open Tariff

theorem average_plus (n : ℕ) (s t : Score) :
    L.average n (s.plus t) = L.average n s + L.average n t := by
  have he : Agree (L.pre n) (L.measured n (s.plus t)) ((L.measured n s).plus (L.measured n t)) := by
    unfold Agree
    simp only [measured,Score.plus,Tariff.plus,add_int,Int.cast_add,charge_append,
      penalty_append,Nat.cast_add,cost_append,true_and]
    intro J _
    by_cases hd : dis (L.code J) (indexBit (n-1)) = true
    · simp only [hd,ite_true,true_and]
      intro x _
      split <;> simp
    simp [hd]
  rw [average,Tariff.expect_agree _ _ he,Tariff.expect_plus]
  rfl

theorem average_const (n : ℕ) (a : ℤ) : L.average n (Score.start a) = (a:ℝ) := by
  have he : Agree (L.pre n) (L.measured n (Score.start a)) (flat P a) := by
    simp [Agree,measured,Score.start,flat,Packet.charge,cost,penalty]
  rw [average,Tariff.expect_agree _ _ he,Tariff.expect_flat]

theorem average_miss (hn : n ≤ S.card) (ha : A ⊆ L.pre n) (c : ℤ) :
    L.average n (Score.miss (L.code A) c) = (c:ℝ)*lastIn S A := by
  have hs := L.pre_sub hn
  have he : Agree (L.pre n) (L.measured n (Score.miss (L.code A) c)) (times c (latest A)) := by
    refine ⟨by simp [measured,Score.miss,times,latest],?_⟩
    intro J hj
    have ht := L.code_holds (Subset.trans ha hs) (Subset.trans hj hs)
    by_cases h : A ⊆ J <;>
      simp [measured,Score.miss,times,latest,Packet.charge,cost,penalty,
        Bool.cond_eq_ite,ht,h,hit]
  rw [average,Tariff.expect_agree _ _ he,Tariff.expect_times,Tariff.expect_latest ha hs]

theorem average_clear (hn : n ≤ S.card) (ha : A ⊆ L.pre n) (he : A.Nonempty) (c : ℤ) :
    L.average n (Score.clear (L.code A) c) = (c:ℝ)*firstIn S A := by
  have hs := L.pre_sub hn
  have hh : Agree (L.pre n) (L.measured n (Score.clear (L.code A) c)) (times c (earliest A)) := by
    refine ⟨by simp [measured,Score.clear,times,earliest],?_⟩
    intro J hj
    have ht := L.code_dis (Subset.trans hj hs) A
    by_cases h : Disjoint J A <;>
      simp [measured,Score.clear,times,earliest,Packet.charge,cost,penalty,
        Bool.cond_eq_ite,ht,h,hit]
  rw [average,Tariff.expect_agree _ _ hh,Tariff.expect_times,Tariff.expect_earliest ha hs he]

theorem bit_atom (hi : i < S.card) : indexBit i = L.atom (L.atPos i) :=
  (bit_index i).trans (L.atom_at hi).symm

theorem average_mark (hn : n ≤ S.card) (hi : i < n) (c : ℤ) :
    L.average n (Score.mark i c) = (c:ℝ)*L.h i := by
  have he : lastIn S {L.atPos i} = L.h i :=
    av_congr fun _ hw => finish_single (mem_orders.mp hw) (L.mem (hi.trans_le hn))
  rw [Score.mark,L.bit_atom (hi.trans_le hn),atom,L.average_miss hn (singleton_subset_iff.mpr
    (L.in_pre hi)),he]

end Balance.Line
end
end

/- FareTurn -/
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
namespace Balance.Exterior
open Balance.Matrix
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S I J H K A : Finset P} {x y : P} {u v w zs : List P}

namespace Tariff
def turn (x y : P) : Tariff P :=
  ⟨0,fun _ => 0,fun J z => hit (z = y ∧ x ∉ J),fun _ _ => 0,fun _ => 0⟩

omit [PartialOrder P] in
theorem bill_turn (hx : x ∈ I) (hy : y ∈ I) (hne : x ≠ y) (hw : w.Nodup) (b : Bool) :
    (turn x y).bill I b J w = hit (x ∉ J ∧ w.idxOf y < w.idxOf x) := by
  induction w generalizing J b with
  | nil => simp [bill,turn,hit]
  | cons z w ih =>
    obtain ⟨hz,hw₀⟩ := List.nodup_cons.mp hw
    rw [bill]
    by_cases hz' : z = x
    · subst z
      rw [ite_eq_left hx,ih hw₀]
      simp [named,turn,hit,hne]
    rw [List.idxOf_cons_ne w hz']
    by_cases hz'' : z = y
    · subst z
      have hlt : ¬w.idxOf y < w.idxOf x := by rw [List.idxOf_eq_length hz];exact List.idxOf_le_length.not_gt
      rw [ite_eq_left hy,ih hw₀]
      simp [named,turn,hit,hlt]
    rw [List.idxOf_cons_ne w hz'']
    by_cases hm : z ∈ I
    · rw [ite_eq_left hm,ih hw₀]
      simp [named,turn,hit,hz'',Ne.symm hz']
    rw [ite_eq_right hm,ih hw₀]
    simp [turn]

theorem expect_turn (hx : x ∈ I) (hy : y ∈ I) (hne : x ≠ y) :
    expect S I (turn x y) = prob S y x := by
  refine av_congr fun w hw => ?_
  rw [total,bill_turn hx hy hne (mem_orders.mp hw).nd]
  simp [turn]

end Tariff

end Balance.Exterior
end
end

/- FareLate -/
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
namespace Balance.Exterior
open Balance.Matrix
variable {P : Type} [PartialOrder P] [DecidableEq P]
  {S I J H K A : Finset P} {x y : P} {u v w zs : List P}

theorem finish_at_exit (hw : Ext S (x::w)) (hs : A \ J ⊆ S) (hx : x ∈ H) :
    entry H (x::w) ≤ finish (A \ J) (x::w) ↔ ¬ A ⊆ J := by
  rw [entry_cons,ite_eq_left hx]
  by_cases h : A ⊆ J
  · simp [h,sdiff_eq_empty_iff_subset.mpr h,finish_empty]
  rw [finish_cons hw hs (sdiff_nonempty.mpr h)]
  simp [h]

theorem finish_before_exit (hw : Ext S (x::w)) (hs : A \ J ⊆ S) (hx : x ∉ H) :
    entry H (x::w) ≤ finish (A \ J) (x::w) ↔ entry H w ≤ finish ((A \ J).erase x) w := by
  rw [entry_cons,ite_eq_right hx]
  by_cases h : A ⊆ J
  · have := entry_pos H w
    simp [sdiff_eq_empty_iff_subset.mpr h,finish_empty]
    omega
  rw [finish_cons hw hs (sdiff_nonempty.mpr h)]
  omega

namespace Tariff

def late (A : Finset P) (y : P) : Tariff P :=
  ⟨0,fun _ => 0,fun _ _ => 0,fun J z => hit (z = y ∧ y ∉ J ∧ ¬A ⊆ J),
    fun J => hit (y ∉ J ∧ ¬A ⊆ J)⟩

theorem bill_late (ha : A ⊆ I) (hw : Ext S w) (hs : A \ J ⊆ S)
    (he : ∀ z ∈ w, z ∈ H ↔ z ∉ I ∨ z = y) (b : Bool) :
    (late A y).bill I b J w =
    -hit (b = true ∧ y ∉ J ∧ entry H w ≤ finish (A \ J) w) := by
  induction w generalizing J S b with
  | nil =>
    have hm : A ⊆ J := by
      intro z hz
      by_contra hn
      exact List.not_mem_nil (hw.mem.mpr (hs (mem_sdiff.mpr ⟨hz,hn⟩)))
    simp [bill,late,hm,hit,sdiff_eq_empty_iff_subset.mpr hm,finish_empty,entry]
  | cons x w ih =>
    have h := hw.drop_head.2
    have hr := remaining (J := J) (x := x) ha
    have hx := he x List.mem_cons_self
    have he' : ∀ z ∈ w, z ∈ H ↔ z ∉ I ∨ z = y :=
      fun z hz => he z (List.mem_cons_of_mem _ hz)
    have hm := erase_subset_erase x hs
    rw [bill]
    by_cases hi : x ∈ I
    · rw [ite_eq_left hi] at hr
      rw [ite_eq_left hi,ih h (hr.symm ▸ hm) he']
      by_cases hxy : x = y
      · simp only [finish_at_exit hw hs (hx.mpr (.inr hxy))]
        cases b <;> simp [late,named,hit,hxy]
      have hn : x ∉ H := fun t => (hx.mp t).elim (fun e => e hi) hxy
      simp only [finish_before_exit hw hs hn,hr]
      simp [named,late,hit,hxy,Ne.symm hxy]
    rw [ite_eq_right hi] at hr
    rw [ite_eq_right hi,ih h (hr.symm ▸ hm) he']
    simp only [finish_at_exit hw hs (hx.mpr (.inl hi))]
    cases b <;> simp [late,hit]

theorem expect_late (ha : A ⊆ I) (hi : I ⊆ S) (y : P) :
    expect S I (late A y) = -Later.missing S A (I.erase y) := by
  rw [← neg_one_mul,Later.missing,← av_smul]
  refine av_congr fun w hw => ?_
  have hw' := mem_orders.mp hw
  have he : ∀ z ∈ w, z ∈ S \ I.erase y ↔ z ∉ I ∨ z = y := by
    intro z hz
    simp only [mem_sdiff,hw'.mem.mp hz,true_and,mem_erase]
    tauto
  rw [total,bill_late ha hw' (Subset.trans sdiff_subset (Subset.trans ha hi)) he]
  simp [late]

end Tariff

end Balance.Exterior
end
end

/- ScoreTurn -/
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
namespace Balance.Line
open Balance.Packet Balance.Exterior
variable {P : Type} [PartialOrder P] [DecidableEq P] {S A B C I J H K : Finset P}
  {x y : P} {p a b d i j k m n : ℕ} (L : Line S)

open Tariff

theorem bit_absent (hi : i < S.card) (hj : J ⊆ S) :
    dis (L.code J) (indexBit i) = true ↔ L.atPos i ∉ J := by
  rw [L.bit_atom hi,atom,L.code_dis hj,disjoint_singleton_right]

theorem bit_taken (hi : i < S.card) (hx : x ∈ S) :
    Nat.beq (indexBit i) (L.atom x) = true ↔ x = L.atPos i := by
  rw [Nat.beq_eq,L.bit_atom hi,L.atom_eq (L.mem hi) hx,eq_comm]

theorem average_turn (hn : n ≤ S.card) (hi : i < j) (hj : j < n) (c : ℤ) :
    L.average n (Score.turnAt i j c) = c * prob S (L.atPos j) (L.atPos i) := by
  have hs := L.pre_sub hn
  have he : Agree (L.pre n) (L.measured n (Score.turnAt i j c))
      (times c (turn (L.atPos i) (L.atPos j))) := by
    refine ⟨by simp [measured,Score.turnAt,times,turn],?_⟩
    intro J hJ
    refine ⟨by simp [measured,Score.turnAt,times,turn,Packet.charge],
      by simp [measured,Score.turnAt,times,turn,penalty],?_⟩
    intro x hx
    have h₁ : indexBit j = L.atom x ↔ x = L.atPos j := by
      rw [← L.bit_taken (hj.trans_le hn) (hs hx),Nat.beq_eq]
    have h₂ := L.bit_absent ((hi.trans hj).trans_le hn) (Subset.trans hJ hs)
    by_cases h : x = L.atPos j ∧ L.atPos i ∉ J <;>
      simp [measured,Score.turnAt,times,turn,cost,penalty,hit,Bool.cond_eq_ite,h₁,h₂,h]
    exact fun hn' => (hn' (L.bit_atom (hj.trans_le hn))).elim
  rw [average,Tariff.expect_agree _ _ he,Tariff.expect_times,
    Tariff.expect_turn (L.in_pre (hi.trans hj)) (L.in_pre hj) (L.ne hi (hj.trans_le hn))]

theorem last_is (hn : 1 ≤ n) (hl : n ≤ S.card) (hx : x ∈ L.pre n) :
    L.atom x = indexBit (n-1) ↔ x = L.atPos (n-1) := by
  have hi : n-1 < S.card := by omega
  rw [L.bit_atom hi,L.atom_eq (L.pre_sub hl hx) (L.mem hi)]

theorem average_late (hn : 1 ≤ n) (hl : n ≤ S.card) (ha : A ⊆ L.pre n) (w : ℕ) :
    L.average n (Score.penaltyAt (L.code A) w) =
      -(w:ℝ)*Later.missing S A (L.pre (n-1)) := by
  have hs := L.pre_sub hl
  have he : Agree (L.pre n) (L.measured n (Score.penaltyAt (L.code A) w))
      (times w (late A (L.atPos (n-1)))) := by
    refine ⟨by simp [measured,Score.penaltyAt,times,late],?_⟩
    intro J hJ
    have h₁ := L.bit_absent (show n-1 < S.card by omega) (Subset.trans hJ hs)
    have h₂ := L.code_holds (Subset.trans ha hs) (Subset.trans hJ hs)
    refine ⟨by simp [measured,Score.penaltyAt,times,late,Packet.charge],?_,?_⟩
    · by_cases hj : L.atPos (n-1) ∉ J <;> by_cases hu : A ⊆ J <;>
        simp [measured,Score.penaltyAt,times,late,penalty,hit,Bool.cond_eq_ite,h₁,h₂,hj,hu]
    intro x hx
    have h₃ := L.last_is hn hl hx
    refine ⟨by simp [measured,Score.penaltyAt,times,late,cost],?_⟩
    by_cases h : x = L.atPos (n-1)
    · by_cases hj : L.atPos (n-1) ∉ J <;> by_cases hu : A ⊆ J <;>
        simp only [measured,Score.penaltyAt,times,late,penalty,hit,Bool.cond_eq_ite,h₁,h₂,h₃] <;>
          simp [h,hj,hu]
    simp only [measured,Score.penaltyAt,times,late,hit,h₃,ite_eq_right h]
    simp [h]
  rw [average,Tariff.expect_agree _ _ he,Tariff.expect_times,
    Tariff.expect_late ha hs,L.pre_erase hn hl,mul_neg,neg_mul]

end Balance.Line
end
end
