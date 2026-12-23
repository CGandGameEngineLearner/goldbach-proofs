import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartShiftSlots

/- Splitting -/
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
namespace Balance.Seg

variable {x y z : Seg} {p : ℕ} {R : Type} [AddCommMonoid R]

def total (f : TriFn R) (x y z : Seg) := brick x.cells y.cells z.cells f

theorem combine_x (f : TriFn R) (y z : Seg) (hl : x.lo < p) (hr : p < x.hi) :
    total f ⟨x.lo,p⟩ y z + total f ⟨p,x.hi⟩ y z = total f x y z :=
  sum_Ico_consecutive _ hl.le hr.le

theorem combine_y (f : TriFn R) (x z : Seg) (hl : y.lo < p) (hr : p < y.hi) :
    total f x ⟨y.lo,p⟩ z + total f x ⟨p,y.hi⟩ z = total f x y z := by
  unfold total brick
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_Ico_consecutive _ hl.le hr.le

theorem combine_z (f : TriFn R) (x y : Seg) (hl : z.lo < p) (hr : p < z.hi) :
    total f x y ⟨z.lo,p⟩ + total f x y ⟨p,z.hi⟩ = total f x y z := by
  unfold total brick
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_Ico_consecutive _ hl.le hr.le

theorem by_blocks (f : TriFn ℤ)
    (h : ∀ x y z : Seg, Fit x y z →
      tight x (stops x y z) → tight y (stops x y z) → tight z (stops x y z) →
      0 ≤ total f x y z) (hh : Fit x y z) :
    0 ≤ total f x y z := by
  suffices he : ∀ n : ℕ, ∀ x y z : Seg, Fit x y z →
      x.hi-x.lo + (y.hi-y.lo) + (z.hi-z.lo) < n → 0 ≤ total f x y z from
    he _ x y z hh (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro a b d ha hb
    by_cases hx : tight a (stops a b d)
    · by_cases hy : tight b (stops a b d)
      · by_cases hz : tight d (stops a b d)
        · exact h _ _ _ ha hx hy hz
        unfold tight at hz
        push Not at hz
        obtain ⟨p,hp,hq,hn⟩ := hz
        rw [← combine_z f a b hp hq]
        rw [← ac_stops] at hn
        obtain ⟨h₁,h₂⟩ := ha.rev.split hn hp hq
        exact add_nonneg (ih _ _ _ h₁.rev (by dsimp;omega)) (ih _ _ _ h₂.rev (by dsimp;omega))
      unfold tight at hy
      push Not at hy
      obtain ⟨p,hp,hq,hn⟩ := hy
      rw [← combine_y f a d hp hq]
      rw [← ab_stops] at hn
      obtain ⟨h₁,h₂⟩ := ha.swap.split hn hp hq
      exact add_nonneg (ih _ _ _ h₁.swap (by dsimp;omega)) (ih _ _ _ h₂.swap (by dsimp;omega))
    unfold tight at hx
    push Not at hx
    obtain ⟨p,hp,hq,hn⟩ := hx
    rw [← combine_x f b d hp hq]
    obtain ⟨h₁,h₂⟩ := ha.split hn hp hq
    exact add_nonneg (ih _ _ _ h₁ (by dsimp;omega)) (ih _ _ _ h₂ (by dsimp;omega))

end Balance.Seg
end

/- PackSlots -/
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
namespace Balance.Seg

def numberAt (A : Finset ℕ) (i : ℕ) := (A.filter (· < i)).card
def index (A : Finset ℕ) (a : Seg) : Seg := ⟨numberAt A a.lo,numberAt A a.hi⟩
def keeps (A : Finset ℕ) (a : Seg) := ∀ i ∈ a.cells, i ∈ A ∧ i+1 ∈ A ∧ i+2 ∈ A
def farSet (x y z : Seg) : Finset ℕ := insert (x.hi+1) (insert (y.hi+1) (insert (z.hi+1) (stops x y z)))

variable {A : Finset ℕ} {i j : ℕ} {a b x y z : Seg}

theorem number_mono (A : Finset ℕ) : Monotone (numberAt A) := by
  intro i j hij
  exact card_le_card (fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,
    lt_of_lt_of_le (mem_filter.mp ha).2 hij⟩)

theorem number_next (h : i ∈ A) : numberAt A (i+1) = numberAt A i + 1 := by
  have he : A.filter (· < i+1) = insert i (A.filter (· < i)) := by
    ext j
    simp only [mem_filter,mem_insert]
    exact ⟨fun g => (eq_or_lt_of_le (Nat.le_of_lt_succ g.2)).imp_right
      (fun hl => ⟨g.1,hl⟩),fun h' => h'.elim (fun e => ⟨e.symm ▸ h,by omega⟩)
        (fun g => ⟨g.1,by omega⟩)⟩
  rw [numberAt,he,card_insert_of_notMem (by simp)];rfl

theorem number_strict (h : i ∈ A) (hij : i < j) : numberAt A i < numberAt A j := by
  have he := number_mono A (Nat.succ_le_iff.mpr hij)
  rw [number_next h] at he
  omega

theorem number_inj (hi : i ∈ A) (hj : j ∈ A) (hn : i ≠ j) : numberAt A i ≠ numberAt A j := by
  rcases lt_or_gt_of_ne hn with h|h
  · exact (number_strict hi h).ne
  · exact (number_strict hj h).ne.symm

theorem number_less (hi : i ∈ A) : numberAt A i < A.card :=
  card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr
    ⟨i,hi,by simp⟩)

theorem number_at_most (hi : i ∈ A) (hj : i+1 ∈ A) (hb : A.card ≤ 9) : numberAt A i ≤ 7 := by
  have he := number_less hj
  rw [number_next hi] at he
  omega

theorem keeps.interval (h : keeps A a) (hi : a.lo ≤ i) (hi' : i ≤ a.hi) :
    numberAt A i = numberAt A a.lo + (i-a.lo) := by
  induction i,hi using Nat.le_induction with
  | base => simp
  | succ i hl ih =>
    rw [number_next (h i (mem_Ico.mpr ⟨hl,by omega⟩)).1,ih (by omega)]
    omega

theorem keeps.map (h : keeps A a) (hi : i ∈ a.cells) : numberAt A i ∈ (index A a).cells :=
  mem_Ico.mpr ⟨number_mono A (mem_Ico.mp hi).1,number_strict (h _ hi).1 (mem_Ico.mp hi).2⟩

theorem keeps.onto (h : keeps A a) (ha : a.active) (hi : i ∈ (index A a).cells) :
    ∃ j ∈ a.cells, numberAt A j = i := by
  have h₁ := h.interval ha.le le_rfl
  have h₂ : numberAt A a.lo ≤ i ∧ i < numberAt A a.hi := mem_Ico.mp hi
  have hl := ha.le
  have hs : a.lo + (i - numberAt A a.lo) ∈ a.cells := mem_Ico.mpr (by omega)
  exact ⟨_,hs,(h.interval (mem_Ico.mp hs).1 (mem_Ico.mp hs).2.le).trans (by omega)⟩

theorem keeps.integral (h : keeps A a) (ha : a.active) (f : ℕ → ℤ) :
    ∑ i ∈ a.cells, f (numberAt A i) = ∑ i ∈ (index A a).cells, f i := by
  apply sum_bij (fun i _ => numberAt A i)
  · exact fun _ hi => h.map hi
  · intro i hi j hj he
    exact by_contra fun hn => number_inj (h _ hi).1 (h _ hj).1 hn he
  · intro j hj
    obtain ⟨i,hi,he⟩ := h.onto ha hj
    exact ⟨i,hi,he⟩
  · intros;rfl

theorem keeps.off (h : keeps A a) (hi : i ∈ a.cells) :
    numberAt A (i+1) = numberAt A i + 1 ∧
    numberAt A (i+2) = numberAt A i + 2 ∧
    numberAt A (i+3) = numberAt A i + 3 := by
  obtain ⟨h₀,h₁,h₂⟩ := h _ hi
  rw [number_next h₂,number_next h₁,number_next h₀]
  simp

theorem keeps.active (h : keeps A a) (ha : a.active) : (index A a).active :=
  number_strict (h _ (mem_Ico.mpr ⟨le_rfl,ha⟩)).1 ha

theorem keeps.lo (h : keeps A a) (ha : a.active) : a.lo ∈ A :=
  (h _ (mem_Ico.mpr ⟨le_rfl,ha⟩)).1
theorem keeps.hi (h : keeps A a) (ha : a.active) : a.hi ∈ A := by
  have hg : a.lo < a.hi := ha
  have hu := (h (a.hi-1) (mem_Ico.mpr (by omega))).2.1
  rwa [Nat.sub_add_cancel (by omega)] at hu

theorem keeps.apart (hx : keeps A a) (hy : keeps A b) (ha : a.active) (hb : b.active)
    (h : apart a b) : apart (index A a) (index A b) :=
  ⟨number_inj (hx.hi ha) (hy.lo hb) h.1,number_inj (hy.hi hb) (hx.lo ha) h.2⟩

end Balance.Seg
end

/- KeepStops -/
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
namespace Balance.Seg

variable {A : Finset ℕ} {x y z a : Seg} {i j : ℕ}

theorem far_card (x y z : Seg) : (farSet x y z).card ≤ 9 := by
  let l := [x.hi+1,y.hi+1,z.hi+1,x.lo,y.lo,z.lo,x.hi,y.hi,z.hi]
  have h := List.toFinset_card_le l
  simpa only [farSet,stops,l,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,
    List.length_cons,List.length_nil] using h

theorem stops_subset (x y z : Seg) : stops x y z ⊆ farSet x y z :=
  fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h))

theorem far_seven (ha : a = x ∨ a = y ∨ a = z) : (index (farSet x y z) a).hi ≤ 7 := by
  apply number_at_most _ _ (far_card x y z)
  · exact stops_subset _ _ _ (by rcases ha with rfl|rfl|rfl <;> simp [stops])
  · rcases ha with rfl|rfl|rfl <;> simp [farSet]

theorem tight.gives (ha : a = x ∨ a = y ∨ a = z) (h : tight a (stops x y z)) (hi : i ∈ a.cells) :
    i ∈ stops x y z ∧ i+1 ∈ stops x y z := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  constructor
  · rcases hl.eq_or_lt with he|he
    · rw [← he];rcases ha with rfl|rfl|rfl <;> simp [stops]
    · exact h i he hu
  · rcases (Nat.succ_le_of_lt hu).eq_or_lt with he|he
    · change i+1 = a.hi at he
      rw [he];rcases ha with rfl|rfl|rfl <;> simp [stops]
    · exact h _ (by omega) he

theorem next_stop (hf : Fit x y z)
    (hx : tight x (stops x y z)) (hy : tight y (stops x y z))
    (hz : tight z (stops x y z)) (h : i ∈ stops x y z) :
    i+1 ∈ farSet x y z := by
  simp only [stops,mem_insert,mem_singleton] at h
  have aux (t : Seg) (ha : t = x ∨ t = y ∨ t = z) (ht : t.active)
      (hs : t.tight (stops x y z)) : t.lo+1 ∈ farSet x y z :=
    stops_subset _ _ _ (hs.gives ha (mem_Ico.mpr ⟨le_rfl,ht⟩)).2
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact aux x (by simp) hf.a hx
  · exact aux y (by simp) hf.b hy
  · exact aux z (by simp) hf.c hz
  all_goals simp [farSet]

theorem far_keeps (hf : Fit x y z)
    (hx : tight x (stops x y z)) (hy : tight y (stops x y z))
    (hz : tight z (stops x y z)) (ha : a = x ∨ a = y ∨ a = z) :
    keeps (farSet x y z) a := by
  have ht : a.tight (stops x y z) := by
    rcases ha with rfl|rfl|rfl <;> assumption
  intro i hi
  obtain ⟨h₁,h₂⟩ := ht.gives ha hi
  exact ⟨stops_subset _ _ _ h₁,stops_subset _ _ _ h₂,next_stop hf hx hy hz h₂⟩

theorem index_fit (hf : Fit x y z) (hx : keeps A x) (hy : keeps A y) (hz : keeps A z) :
    Fit (index A x) (index A y) (index A z) :=
  ⟨hx.active hf.a,hy.active hf.b,hz.active hf.c,hx.apart hy hf.a hf.b hf.ab,
    hx.apart hz hf.a hf.c hf.ac,hy.apart hz hf.b hf.c hf.bc⟩

theorem index_tight (ha : a.active) (hk : keeps A a) (ht : a.tight (stops x y z)) :
    (index A a).tight (stops (index A x) (index A y) (index A z)) := by
  have he : stops (index A x) (index A y) (index A z) =
      (stops x y z).image (numberAt A) := by simp [stops,index]
  intro i hi hj
  rw [he]
  obtain ⟨j,hj',hh⟩ := hk.onto ha (mem_Ico.mpr ⟨hi.le,hj⟩)
  obtain ⟨hl,hr⟩ := mem_Ico.mp hj'
  refine mem_image.mpr ⟨j,ht j (lt_of_le_of_ne hl ?_) hr,hh⟩
  intro hn
  subst j
  exact hi.ne hh

end Balance.Seg
end

/- TriCalc -/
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
namespace Balance

structure Row where
  one : ℤ
  two : ℤ
  three : ℤ
  rest : ℤ
  neg : ℤ

def Row.read (v : Row) (i j : ℕ) : ℤ :=
  if j ≤ i then v.neg else if j = i+1 then v.one else if j = i+2 then v.two
  else if j = i+3 then v.three else v.rest

def abLeft : Row := ⟨-1,-4,0,4,4⟩
def abRight : Row := ⟨1,-4,0,4,2⟩
def acLeft : Row := ⟨2,-10,6,22,4⟩
def acRight : Row := ⟨16,-17,1,2,2⟩
def eeRow : Row := ⟨4,-5,0,4,1⟩

def pairRow (v w : Row) (i j k : ℕ) : ℤ := v.read i j + w.read j k

def triI (F : TriFn ℤ) (i j k : ℕ) :=
  if i ≤ j ∧ j ≤ k then F i (j+1) (k+2) else 0

namespace Seg

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && every f k

def tally (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => f k + tally f k

def allSeg (f : Seg → Bool) (n : ℕ) :=
  every (fun i => every (fun j => f ⟨j,i+1⟩) (i+1)) n

def apartB (x y : Seg) :=
  !(Nat.beq x.hi y.lo) && !(Nat.beq y.hi x.lo)

def ends (x y z : Seg) (i : ℕ) :=
  Nat.beq x.lo i || Nat.beq y.lo i || Nat.beq z.lo i ||
  Nat.beq x.hi i || Nat.beq y.hi i || Nat.beq z.hi i

def ready (x y z : Seg) (a : Seg) :=
  every (fun j => ends x y z (a.lo+1+j)) (a.hi-(a.lo+1))

def integrate (x : Seg) (f : ℕ → ℤ) := tally (fun j => f (x.lo+j)) (x.hi-x.lo)
def compute (v w : Row) (x y z : Seg) :=
  integrate x fun i => integrate y fun j => integrate z fun k => six triI (pairRow v w) i j k

def goodB (x y z : Seg) :=
  decide (0 ≤ compute abLeft abRight x y z) &&
  decide (0 ≤ compute acLeft acRight x y z) &&
  decide (0 ≤ compute eeRow eeRow x y z)

def validate (x y z : Seg) :=
  bif apartB x z && apartB y z && ready x y z x && ready x y z y && ready x y z z
  then goodB x y z else true

def checker (x : Seg) (n : ℕ) :=
  allSeg (fun y => bif apartB x y then allSeg (fun z => validate x y z) n else true) n

def complete (n : ℕ) := allSeg (fun x => checker x n) n

end Seg
end Balance
end

/- RowInvariant -/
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
namespace Balance.Seg

def link (i j u v : ℕ) := ∀ r : Row, r.read i j = r.read u v ∧ r.read j i = r.read v u
def stable (F : TriFn ℤ) :=
  ∀ {a b c d e f : ℕ}, link a b d e → link a c d f → link b c e f → F a b c = F d e f

variable {A : Finset ℕ} {i j k : ℕ} {x y z : Seg}

theorem link_small {a b d e : ℕ} (hab : a < b) (hde : d < e)
    (h : b+d = a+e ∨ (a+3 < b ∧ d+3 < e)) : link a b d e := by
  intro r
  unfold Row.read
  rw [ite_eq_right hab.not_ge,ite_eq_right hde.not_ge,ite_eq_left hab.le,ite_eq_left hde.le]
  refine ⟨?_,rfl⟩
  split_ifs <;> omega

theorem link_shift (hx : keeps A x) (hi : i ∈ x.cells) (hij : i ≤ j)
    {d e : ℕ} (hde : d < e) :
    link (i+d) (j+e) (numberAt A i+d) (numberAt A j+e) := by
  have h := number_mono A hij
  apply link_small (by omega) (by omega)
  rcases lt_or_ge j (i+3) with he|he
  · left
    have ho := hx.off hi
    rcases (show j=i ∨ j=i+1 ∨ j=i+2 by omega) with rfl|rfl|rfl <;> omega
  · have hp := number_mono A he
    rw [(hx.off hi).2.2] at hp
    right;omega

theorem number_le_iff (_hi : i ∈ A) (hj : j ∈ A) : numberAt A i ≤ numberAt A j ↔ i ≤ j :=
  ⟨fun he => le_of_not_gt fun h => he.not_gt (number_strict hj h),fun h => number_mono A h⟩

theorem tri_invariant (F : TriFn ℤ) (h : stable F) (hx : keeps A x) (hy : keeps A y)
    (hz : keeps A z) (hi : i ∈ x.cells) (hj : j ∈ y.cells) (hk : k ∈ z.cells) :
    triI F i j k = triI F (numberAt A i) (numberAt A j) (numberAt A k) := by
  simp only [triI,number_le_iff (hx _ hi).1 (hy _ hj).1,number_le_iff (hy _ hj).1 (hz _ hk).1]
  split
  next e =>
    exact h (link_shift hx hi e.1 (by decide : 0 < (1:ℕ)))
      (link_shift hx hi (e.1.trans e.2) (by decide : 0 < (2:ℕ)))
      (link_shift hy hj e.2 (by decide : 1 < (2:ℕ)))
  · rfl

theorem six_invariant (v w : Row) (hx : keeps A x) (hy : keeps A y) (hz : keeps A z)
    (hi : i ∈ x.cells) (hj : j ∈ y.cells) (hk : k ∈ z.cells) :
    six triI (pairRow v w) i j k =
      six triI (pairRow v w) (numberAt A i) (numberAt A j) (numberAt A k) := by
  unfold six
  refine congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·)
    (congrArg₂ (·+·) (tri_invariant _ ?_ hx hy hz hi hj hk)
      (tri_invariant _ ?_ hy hx hz hj hi hk))
      (tri_invariant _ ?_ hx hz hy hi hk hj))
      (tri_invariant _ ?_ hy hz hx hj hk hi))
      (tri_invariant _ ?_ hz hx hy hk hi hj))
      (tri_invariant _ ?_ hz hy hx hk hj hi)
  all_goals
    intro a b c d e f h₁ h₂ h₃
    unfold pairRow
    simp only [(h₁ v).1,(h₁ v).2,(h₂ v).1,(h₂ v).2,(h₃ v).1,(h₃ v).2,
      (h₁ w).1,(h₁ w).2,(h₂ w).1,(h₂ w).2,(h₃ w).1,(h₃ w).2]

theorem total_invariant (v w : Row) (hf : Fit x y z) (hx : keeps A x) (hy : keeps A y)
    (hz : keeps A z) :
    total (six triI (pairRow v w)) x y z =
    total (six triI (pairRow v w)) (index A x) (index A y) (index A z) := by
  unfold total brick
  rw [← hx.integral hf.a]
  apply sum_congr rfl
  intro i hi
  rw [← hy.integral hf.b]
  apply sum_congr rfl
  intro j hj
  rw [← hz.integral hf.c]
  exact sum_congr rfl fun _ hk => six_invariant v w hx hy hz hi hj hk

end Balance.Seg
end

/- TriVerify -/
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
namespace Balance.Seg

theorem every_at {f : ℕ → Bool} {i n : ℕ} (h : every f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hg
    · exact h.1
    · exact ih h.2 hg

theorem allSeg_at {f : Seg → Bool} {n : ℕ} {x : Seg} (h : allSeg f n = true)
    (hx : x.active) (hn : x.hi ≤ n) : f x = true := by
  rcases x with ⟨a,b⟩
  change a < b at hx
  change b ≤ n at hn
  obtain _|b := b
  · omega
  unfold allSeg at h
  have hb := every_at h (Nat.lt_of_succ_le hn)
  exact every_at hb hx

theorem tally_eq (f : ℕ → ℤ) (n : ℕ) : tally f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,sum_range_succ,ih,add_comm]

theorem integrate_eq (x : Seg) (f : ℕ → ℤ) :
    integrate x f = ∑ i ∈ x.cells, f i := by
  rw [integrate,tally_eq]
  apply sum_bij (fun i _ => x.lo+i)
  · intro i hi;rw [mem_range] at hi
    exact mem_Ico.mpr (by omega)
  · intros;omega
  · intro i hi
    have he := mem_Ico.mp hi
    exact ⟨i-x.lo,mem_range.mpr (by omega),by omega⟩
  · intros;rfl

theorem compute_eq (v w : Row) (x y z : Seg) :
    compute v w x y z = total (six triI (pairRow v w)) x y z := by
  unfold compute total brick
  simp_rw [integrate_eq]

def checked (v w : Row) : Prop :=
  v = abLeft ∧ w = abRight ∨ v = acLeft ∧ w = acRight ∨ v = eeRow ∧ w = eeRow

variable {x y z a : Seg} {n : ℕ} {v w : Row}

theorem good_of_rows (h : goodB x y z = true) (hw : checked v w) :
    0 ≤ total (six triI (pairRow v w)) x y z := by
  rw [← compute_eq]
  simp only [goodB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.1.1
  · exact h.1.2
  · exact h.2

theorem apart.ok (h : apart x y) : apartB x y = true := by
  unfold apartB
  change (!(x.hi == y.lo) && !(y.hi == x.lo)) = true
  simp [h.1,h.2]

theorem ready_of_tight (h : tight a (stops x y z)) : ready x y z a = true := by
  have aux (m : ℕ) (hm : m ≤ a.hi-(a.lo+1)) :
      every (fun j => ends x y z (a.lo+1+j)) m = true := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [every,Bool.and_eq_true]
      refine ⟨?_,ih (by omega)⟩
      have hh := h (a.lo+1+m) (by omega) (by omega)
      simp only [stops,mem_insert,mem_singleton] at hh
      simp only [ends,Bool.or_eq_true,Nat.beq_eq]
      rcases hh with he|he|he|he|he|he <;> simp [he.symm]
  exact aux _ le_rfl

theorem exact_of_complete (h : complete n = true)
    (hf : Fit x y z) (hx : x.hi ≤ n) (hy : y.hi ≤ n) (hz : z.hi ≤ n)
    (ht : tight x (stops x y z)) (hu : tight y (stops x y z))
    (hv : tight z (stops x y z)) (hw : checked v w) :
    0 ≤ total (six triI (pairRow v w)) x y z := by
  have hi := allSeg_at (allSeg_at (show allSeg _ _ = true from h) hf.a hx) hf.b hy
  rw [hf.ab.ok] at hi
  change allSeg (fun z => validate x y z) n = true at hi
  have he := allSeg_at hi hf.c hz
  rw [validate,hf.ac.ok,hf.bc.ok,ready_of_tight ht,ready_of_tight hu,ready_of_tight hv] at he
  exact good_of_rows he hw

end Balance.Seg
end

/- TriTest -/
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

namespace Balance.Seg

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem all_seven : complete 7 = true := by decide +kernel

end Balance.Seg
end
