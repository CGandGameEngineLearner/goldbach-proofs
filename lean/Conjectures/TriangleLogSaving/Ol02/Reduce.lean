import Conjectures.TriangleLogSaving.Ol02.Packed
import Conjectures.TriangleLogSaving.Ol02.Realize

namespace Slice
open Finset
open OE Shells
def cat8 (e : ℕ) := cod e % 8

lemma mix (x y z t : ℕ) :
    x ^^^ y ^^^ (z ^^^ t) = x ^^^ z ^^^ (y ^^^ t) := by
  rw [Nat.xor_assoc,Nat.xor_left_comm y,Nat.xor_assoc x z]

def add8 (f : ℕ → ℕ) :=
  (∀ i ∈ range 256, f i = f (i % 16) ^^^ f (i >>> 4 <<< 4)) ∧
  ∀ i ∈ range 16, ∀ j ∈ range 16,
    f (i ^^^ j) = f i ^^^ f j ∧
    f ((i ^^^ j) <<< 4) = f (i <<< 4) ^^^ f (j <<< 4)
instance (f : ℕ → ℕ) : Decidable (add8 f) := by unfold add8; infer_instance

lemma add8_sound {f : ℕ → ℕ} (h : add8 f) {i j : ℕ} (hi : i < 256) (hj : j < 256) :
    f (i ^^^ j) = f i ^^^ f j := by
  have d (a : ℕ) (ha : a < 256) : a >>> 4 ∈ range 16 := by
    rw [Nat.shiftRight_eq_div_pow,mem_range]; omega
  have g (a : ℕ) : a % 16 ∈ range 16 := mem_range.mpr (Nat.mod_lt _ (by decide))
  have e : (i ^^^ j) % 16 = i % 16 ^^^ j % 16 := Nat.xor_mod_two_pow (n:=4)
  calc
    _ = _ := h.1 _ (mem_range.mpr (Nat.xor_lt_two_pow (n:=8) hi hj))
    _ = _ := by
      rw [e,Nat.shiftRight_xor_distrib,(h.2 _ (g _) _ (g _)).1,
        (h.2 _ (d _ hi) _ (d _ hj)).2,mix,← h.1 i (mem_range.mpr hi),← h.1 j (mem_range.mpr hj)]

def keys := Ico 2 171
def mark (i : ℕ) := cat8 (ep i)
def term (i : ℕ) := G i ^^^ corr (ep i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
lemma keys_ok : keys.image rid = kept ∧ keys.card = kept.card ∧
    (∀ i ∈ I, ep i < 256) ∧ (∀ i ∈ keys, mark (rid i) = tag i) ∧
    (∀ i ∈ old, mark i = 0 ∧ ∃ j ∈ range 16, term i = lab j) ∧
    (∀ a ∈ range 8, C a = lab (a*2)) ∧
    (∀ a ∈ range 16, ∀ b ∈ range 16, lab (a ^^^ b) = lab a ^^^ lab b) ∧
    (∀ i ∈ range 171, liftX i < 2^171) ∧ add8 corr ∧ add8 cat8 := by decide +kernel

lemma lab_add {i j : ℕ} (a : i < 16) (b : j < 16) :
    lab (i ^^^ j) = lab i ^^^ lab j :=
  keys_ok.2.2.2.2.2.2.1 i (mem_range.mpr a) j (mem_range.mpr b)

lemma rid_inj : Set.InjOn rid (↑keys : Set ℕ) :=
  card_image_iff.mp (by rw [keys_ok.1,keys_ok.2.1])
end Slice

namespace Slice
open Finset
open OE Shells

variable {a : ℕ} {l : List ℕ}
lemma hrow {i} (h : i ∈ keys) : rid i ∈ kept := by
  rw [← keys_ok.1]
  exact mem_image_of_mem _ h

lemma epfold (h : ∀ j ∈ l, j ∈ I) :
    fold ep l < 256 ∧ fold mark l = cat8 (fold ep l) ∧
      fold term l = fold G l ^^^ corr (fold ep l) := by
  induction l with
  | nil => decide +kernel
  | cons i l ih =>
    obtain ⟨a1,a2,a3⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have b := keys_ok.2.2.1 i (h _ List.mem_cons_self)
    obtain ⟨hv,hw⟩ := keys_ok.2.2.2.2.2.2.2.2
    change ep i ^^^ fold ep l < 256 ∧
      mark i ^^^ fold mark l = cat8 (ep i ^^^ fold ep l) ∧
      term i ^^^ fold term l = G i ^^^ fold G l ^^^ corr (ep i ^^^ fold ep l)
    rw [a2,a3,add8_sound hw b a1,add8_sound hv b a1,term,mark,mix]
    exact ⟨Nat.xor_lt_two_pow (n:=8) b a1,rfl,rfl⟩

lemma tag_fold (h : ∀ i ∈ l, i ∈ keys) :
    fold mark (l.map rid) = fold tag l ∧
    ∃ a < 16, fold term (l.map rid) = fold liftX l ^^^ lab a := by
  induction l with
  | nil => exact ⟨rfl,0,by decide,by decide +kernel⟩
  | cons i l ih =>
    have hi := h i List.mem_cons_self
    obtain ⟨he,a,ha,hm⟩ := ih fun j hj => h _ (List.mem_cons_of_mem _ hj)
    have h0 := keys_ok.2.2.2.1 i hi
    have v : which i < 16 := Nat.mod_lt _ (by decide)
    have eq : term (rid i) = liftX i ^^^ lab (which i) := by
      rw [liftX,ite_eq_right (not_lt_of_ge (mem_Ico.mp hi).1),Nat.xor_assoc,
        Nat.xor_self,Nat.xor_zero]; rfl
    refine ⟨?_,which i ^^^ a,Nat.xor_lt_two_pow (n:=4) v ha,?_⟩
    · change mark (rid i) ^^^ fold mark (l.map rid) = tag i ^^^ fold tag l
      rw [he,h0]
    change term (rid i) ^^^ fold term (l.map rid) = liftX i ^^^ fold liftX l ^^^ _
    rw [eq,hm,lab_add v ha,mix]

lemma old_fold (h : ∀ i ∈ l, i ∈ old) :
    fold mark l = 0 ∧ ∃ a < 16, fold term l = lab a := by
  induction l with
  | nil => exact ⟨rfl,0,by decide,by decide +kernel⟩
  | cons i l ih =>
    obtain ⟨he,a,ha,hm⟩ := ih fun j hj => h _ (List.mem_cons_of_mem _ hj)
    obtain ⟨g,b,hb,hv⟩ := keys_ok.2.2.2.2.1 i (h i List.mem_cons_self)
    have ht := mem_range.mp hb
    refine ⟨?_,b ^^^ a,Nat.xor_lt_two_pow (n:=4) ht ha,?_⟩
    · change mark i ^^^ fold mark l = 0
      rw [he,g,Nat.xor_self]
    change term i ^^^ fold term l = _
    rw [hv,hm,lab_add ht ha]

lemma join_words (f : ℕ → ℕ) (l r : List ℕ) : fold f (l++r) = fold f l ^^^ fold f r := by
  induction l with
  | nil => exact (Nat.zero_xor _).symm
  | cons i l ih =>
    change f i ^^^ fold f (l++r) = f i ^^^ fold f l ^^^ _
    rw [ih,Nat.xor_assoc]
end Slice

namespace Slice
open Finset
open OE Shells
noncomputable def edges (z : ℕ) := keys.filter fun i => (rowMask z).testBit (rid i)

lemma edge_set (z : ℕ) : (edges z).image rid = kept ∩ support (rowMask z) := by
  ext i
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨v,w⟩ := mem_filter.mp hj
    exact mem_inter.mpr ⟨hrow v,mem_filter.mpr ⟨(mem_sdiff.mp (hrow v)).1,w⟩⟩
  intro h
  obtain ⟨hi,hu⟩ := mem_inter.mp h
  rw [← keys_ok.1] at hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,(mem_filter.mp hu).2⟩,rfl⟩

lemma strip {z : ℕ} {s : List ℕ} (hn : s.Nodup) (he : s.toFinset = edges z) :
    let m := (old ∩ support (rowMask z)).toList
    (s.map rid ++ m).Nodup ∧ (s.map rid ++ m).toFinset = support (rowMask z) := by
  intro m
  have hs : ∀ i ∈ s, i ∈ keys := fun i hi =>
    (mem_filter.mp (show i ∈ edges z by rw [← he]; exact List.mem_toFinset.mpr hi)).1
  constructor
  · refine List.Nodup.append (hn.map_on fun a ha b hb => rid_inj (hs a ha) (hs b hb))
      (nodup_toList _) ?_
    intro i hi h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact (mem_sdiff.mp (hrow (hs a ha))).2 (mem_inter.mp (mem_toList.mp h)).1
  have ej : (s.map rid).toFinset = s.toFinset.image rid := by
    ext i; simp only [List.mem_toFinset,List.mem_map,mem_image]
  rw [List.toFinset_append,ej,he,edge_set,show m.toFinset = old ∩ support (rowMask z) from toList_toFinset _]
  ext i
  simp only [kept,mem_union,mem_inter,mem_sdiff]
  have hh : i ∈ support (rowMask z) → i ∈ I := fun h => (mem_filter.mp h).1
  tauto

lemma decode {U : ℕ → ℕ} (p : Profile U) {i : ℕ} (hi : i < 16) {s : List ℕ}
    (hn : s.Nodup) (he : s.toFinset = edges (U i)) :
    fold tag s = 0 ∧ ∃ a < 16, U i = fold liftX s ^^^ lab a := by
  let m := (old ∩ support (rowMask (U i))).toList
  obtain ⟨hd,hf⟩ := strip hn he
  have h0 := rowMask_ep (z:=U i) (by rw [dig_wt,p.weight i hi,← dig_wt];exact Bridge.even hi) hd hf
  obtain ⟨c,hc,hz⟩ := rowMask_lift (p.bound i hi) hd hf
  have hs : ∀ j ∈ s, j ∈ keys := fun j hj =>
    (mem_filter.mp (show j ∈ edges (U i) by rw [← he]; exact List.mem_toFinset.mpr hj)).1
  obtain ⟨_,e,f⟩ := epfold (l:=s.map rid ++ m) (by
    intro j hj
    have h : j ∈ support (rowMask (U i)) := hf ▸ List.mem_toFinset.mpr hj
    exact (mem_filter.mp h).1)
  obtain ⟨u,a,ha,hu⟩ := tag_fold hs
  obtain ⟨v,b,hb,hv⟩ := old_fold (l:=m) fun _ hm => (mem_inter.mp (mem_toList.mp hm)).1
  change fold ep (s.map rid ++ m) = 0 at h0
  change U i = fold G (s.map rid ++ m) ^^^ C c at hz
  rw [join_words,u,v,Nat.xor_zero,h0,show cat8 0 = 0 by decide +kernel] at e
  rw [join_words,hu,hv,h0,show corr 0 = 0 by decide +kernel,Nat.xor_zero] at f
  have ht : c*2 < 16 := by omega
  have hw := Nat.xor_lt_two_pow (n:=4) ha hb
  refine ⟨e,a ^^^ b ^^^ (c*2),Nat.xor_lt_two_pow (n:=4) hw ht,?_⟩
  rw [hz,← f,keys_ok.2.2.2.2.2.1 c (mem_range.mpr hc),lab_add hw ht,lab_add ha hb,
    Nat.xor_assoc,Nat.xor_assoc,Nat.xor_assoc]
end Slice

namespace Slice
open Finset
open OE
def wgt (i : ℕ) := (0x525a505652565a504e5a5a5058545600 >>> (8*i)) % 256

set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
lemma metrics :
    (∀ j ∈ range 16, pop (lab j) = wgt j ∧ pop (T j) = wgt j ∧ lab j < 2^171) ∧
    (∀ i ∈ range 171, ∀ j ∈ range 16, pop (lab j &&& liftX i) % 2 = 0) :=
  by decide +kernel

lemma lwt {a : ℕ} (h : a < 16) : wt (lab a) = wgt a :=
  (pop_eq _).symm.trans (metrics.1 _ (mem_range.mpr h)).1

lemma uwt {U : ℕ → ℕ} (p : Profile U) {a} (h : a < 16) : wt (U a) = wgt a :=
  (p.weight _ h).trans ((pop_eq _).symm.trans (metrics.1 _ (mem_range.mpr h)).2.1)

-- The weight identity follows the finite sum in OE02.
lemma weigh (x y : ℕ) : wt (x ^^^ y) + 2*wt (x &&& y) = wt x + wt y := by
  unfold wt
  rw [card_filter,card_filter,card_filter,card_filter,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> decide

def perp (x : ℕ) := ∀ a < 16, wt (lab a &&& x) % 2 = 0

lemma orth {s : List ℕ} (h : ∀ i ∈ s, i < 171) : perp (fold liftX s) := by
  intro a ha
  induction s with
  | nil =>
    change wt (lab a &&& 0) % 2 = 0
    rw [Nat.and_zero,← pop_eq]; decide +kernel
  | cons i l ih =>
    change wt (lab a &&& (liftX i ^^^ fold liftX l)) % 2 = 0
    rw [Nat.and_xor_distrib_left]
    have g := metrics.2 i (mem_range.mpr (h _ List.mem_cons_self)) a (mem_range.mpr ha)
    rw [pop_eq] at g
    have u := weigh (lab a &&& liftX i) (lab a &&& fold liftX l)
    have := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    omega

lemma weight_mod {x a : ℕ} (h : perp x) (ha : a < 16) :
    wt (x ^^^ lab a) % 4 = (wt x + wgt a) % 4 := by
  have eq := weigh x (lab a)
  rw [Nat.and_comm,lwt ha] at eq
  have := h a ha
  omega
end Slice

namespace Slice
open Finset
open OE
abbrev Labels := List (ℕ × ℕ)
def blend (x q : ℕ) := (if q.testBit 4 then x else 0) ^^^ lab (q % 16)
def fits (r : ℕ) (j : ℕ × ℕ) : Bool :=
  if j.2.testBit 4 then (r+wgt (j.2 % 16)) % 4 == wgt j.1 % 4
  else wgt (j.2 % 16) == wgt j.1
def plus (p q : ℕ × ℕ) := (p.1 ^^^ q.1,p.2 ^^^ q.2)
def stepR (r i : ℕ) (s : List Labels) := s.flatMap fun t =>
  ((List.range 32).filterMap fun a =>
    let d := t.map (plus (i,a))
    if d.all (fits r) then some (t++d) else none)
def candi (r : ℕ) := (List.range 4).foldl (fun s b => stepR r (2^b) s) [[(0,0)]]
def symbol (j i : ℕ) :=
  if j = 34 then i else dest j i + if (area j).testBit i then 16 else 0
def cover (t : Labels) (j : ℕ) :=
  (List.range 16).all (fun i => t.contains (i,symbol j i))
def traced (r : ℕ) := (candi r).all fun s => (List.range 35).any (cover s)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma classify : ∀ r ∈ range 4, traced r = true := by decide +kernel
end Slice

namespace Slice
open Finset
open OE

lemma blend_add (x i j : ℕ) : blend x (i ^^^ j) = blend x i ^^^ blend x j := by
  have e : (i ^^^ j) % 16 = i % 16 ^^^ j % 16 := Nat.xor_mod_two_pow (n:=4)
  unfold blend
  rw [e,lab_add (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
    Nat.testBit_xor,mix _ (lab _) _ (lab _)]
  cases i.testBit 4 <;> cases j.testBit 4 <;> simp

variable {U : ℕ → ℕ} {x : ℕ}
def admits (U : ℕ → ℕ) (x : ℕ) (p : ℕ × ℕ) :=
  p.1 < 16 ∧ p.2 < 32 ∧ U p.1 = blend x p.2

lemma joint_code (p : Profile U) {a b} (ha : admits U x a) (hb : admits U x b) :
    admits U x (plus a b) := by
  refine ⟨Nat.xor_lt_two_pow (n:=4) ha.1 hb.1,Nat.xor_lt_two_pow (n:=5) ha.2.1 hb.2.1,?_⟩
  change U (a.1 ^^^ b.1) = _
  rw [p.xor _ ha.1 _ hb.1,ha.2.2,hb.2.2]
  exact (blend_add ..).symm

lemma fits_code (p : Profile U) (h : perp x) {a} (ha : admits U x a) :
    fits (wt x % 4) a = true := by
  have e := uwt p ha.1
  rw [ha.2.2,blend] at e
  have g : a.2 % 16 < 16 := Nat.mod_lt _ (by decide)
  rw [fits]
  split
  next hh =>
    rw [ite_eq_left hh] at e
    rw [beq_iff_eq,← e,weight_mod h g,Nat.mod_add_mod]
  next hh =>
    rw [ite_eq_right hh,Nat.zero_xor,lwt g] at e
    exact beq_iff_eq.mpr e

def stageC (U : ℕ → ℕ) (x : ℕ) (s : List Labels) :=
  ∃ t ∈ s, ∀ a ∈ t, admits U x a

lemma advances (p : Profile U) (h : perp x) (i) (hi : i < 16)
    (v : ∃ q < 32, U i = blend x q) {s : List Labels}
    (a : stageC U x s) : stageC U x (stepR (wt x % 4) i s) := by
  obtain ⟨t,ht,at'⟩ := a
  obtain ⟨q,hq,he⟩ := v
  let d := t.map (plus (i,q))
  have hd : ∀ u ∈ d, admits U x u := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact joint_code p (a:=(i,q)) ⟨hi,hq,he⟩ (at' v hv)
  have ef := List.all_eq_true.mpr (fun u hu => fits_code p h (hd u hu))
  refine ⟨t++d,List.mem_flatMap.mpr ⟨t,ht,List.mem_filterMap.mpr ⟨q,List.mem_range.mpr hq,?_⟩⟩,?_⟩
  · change (if d.all (fits (wt x % 4)) then some (t++d) else none) = _
    rw [ite_eq_left ef]
  intro u hu
  exact (List.mem_append.mp hu).elim (at' u) (hd u)

lemma scan_codes (p : Profile U) (h : perp x) (v : ∀ i < 16, ∃ q < 32, U i = blend x q) :
    ∃ j < 35, ∀ i < 16, U i = blend x (symbol j i) := by
  have a : stageC U x [[(0,0)]] := by
    refine ⟨_,List.mem_cons_self,?_⟩
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    refine ⟨by decide,by decide,?_⟩
    change U 0 = blend x 0
    rw [p.zero,blend,ite_eq_right (by decide),Nat.zero_xor]
    decide +kernel
  have b : stageC U x (candi (wt x % 4)) :=
    advances p h 8 (by decide) (v _ (by decide)) (advances p h 4 (by decide) (v _ (by decide))
      (advances p h 2 (by decide) (v _ (by decide)) (advances p h 1 (by decide) (v _ (by decide)) a)))
  obtain ⟨t,ht,ht'⟩ := b
  have g := classify _ (mem_range.mpr (Nat.mod_lt (wt x) (by decide : 0 < 4)))
  obtain ⟨j,hj,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp g t ht)
  exact ⟨j,List.mem_range.mp hj,fun i hi =>
    (ht' _ (List.contains_iff_mem.mp (List.all_eq_true.mp hc i (List.mem_range.mpr hi)))).2.2⟩
end Slice

namespace Slice
open Finset
open OE

def basket (c : ℕ) := colors.getD c []
def seats (c : ℕ) := (basket c).toFinset
def negbit (j c : ℕ) := (lab j).testBit ((basket c).headD 0)
def sign (j c : ℕ) : ℤ := if negbit j c then -1 else 1
def hist (x c : ℕ) : ℤ := gray x (basket c)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
lemma partition_ok :
    (range 16).biUnion seats = D ∧
    (∀ i ∈ range 16, ∀ j ∈ range 16, i ≠ j → seats i ∩ seats j = ∅) ∧
    ∀ c ∈ range 16, (basket c).Nodup ∧ ∀ j ∈ range 16, ∀ t ∈ seats c,
      (lab j).testBit t = negbit j c :=
  by decide +kernel

lemma splitSum (v : ℕ → ℤ) : ∑ i ∈ D, v i = ∑ c ∈ range 16, ∑ i ∈ seats c, v i := by
  rw [← partition_ok.1]
  exact sum_biUnion (fun i hi j hj h => disjoint_iff_inter_eq_empty.mpr (partition_ok.2.1 i hi j hj h))

lemma trans (x : ℕ) {j : ℕ} (h : j < 16) :
    (wt (x ^^^ lab j) : ℤ) - wgt j =
      ∑ c ∈ range 16, sign j c * hist x c := by
  rw [← lwt h,wt,wt,card_filter,card_filter,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,splitSum]
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨hn,he⟩ := partition_ok.2.2 _ hc
  have hh : hist x c = ((seats c).filter fun i => x.testBit i).card := by
    rw [hist,gray,List.countP_eq_length_filter,← List.toFinset_card_of_nodup (hn.filter _),
      List.toFinset_filter,seats]
  rw [hh,card_filter,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.testBit_xor,he j (mem_range.mpr h) i hi,sign]
  cases x.testBit i <;> cases negbit j c <;> decide
end Slice

namespace Slice
open Finset

def cloud (a : ℕ) := (range 16).filter fun i => (area a).testBit i
def order (a i : ℕ) : ℤ := (wgt i : ℤ) - wgt (dest a i)
def sg (a i c : ℕ) := sign (dest a i) c
def pairID (a : ℕ) (p : Atom) :=
  lawful colors p ∧ p.1 < 16 ∧ p.2.1 < 16 ∧
    (∑ i ∈ cloud a, sg a i p.1 * order a i) = 8*(p.2.2 : ℤ) ∧
    ∀ j ∈ range 16, (∑ i ∈ cloud a, sg a i p.1 * sg a i j) =
      (if j = p.1 then (8:ℤ) else 0) - (if j = p.2.1 then (8:ℤ) else 0)
instance (a : ℕ) (p : Atom) : Decidable (pairID a p) := by unfold pairID; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
lemma plan : ∀ a ∈ range 34, ∀ p ∈ scheme a, pairID a p :=
  by decide +kernel

open OE
lemma accounted {U : ℕ → ℕ} (h : Profile U) {a x : ℕ} (ha : a < 34)
    (hu : ∀ i < 16, U i = moves a x i) :
    ∀ p ∈ scheme a, lawful colors p ∧ right colors x p := by
  have deriv (i) (hi : i ∈ cloud a) :
      order a i = ∑ c ∈ range 16, sg a i c * hist x c := by
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    have hc := mem_range.mp hi
    rw [order,← uwt h hc,hu i hc,moves,ite_eq_left hv]
    exact trans x (show dest a i < 16 from Nat.mod_lt _ (by decide))
  intro p hp
  obtain ⟨hw,h1,h2,eq1,eq2⟩ := plan _ (mem_range.mpr ha) _ hp
  refine ⟨hw,?_⟩
  have e : 8*(p.2.2 : ℤ) = 8*hist x p.1 - 8*hist x p.2.1 := by
    calc
      _ = ∑ i ∈ cloud a, sg a i p.1 * order a i := eq1.symm
      _ = ∑ i ∈ cloud a, ∑ j ∈ range 16, (sg a i p.1 * sg a i j) * hist x j := by
        refine sum_congr rfl fun i hi => ?_
        rw [deriv i hi,mul_sum]; simp only [mul_assoc]
      _ = ∑ j ∈ range 16, ((if j = p.1 then (8:ℤ) else 0) -
          (if j = p.2.1 then (8:ℤ) else 0)) * hist x j := by
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        rw [← sum_mul,eq2 j hj]
      _ = _ := by simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
        mem_range,h1,h2,ite_true]
  unfold hist basket at e
  unfold right
  omega
end Slice

namespace Slice
open Finset
open OE Shells

def view (U : ℕ → ℕ) : Q4 := (U 2,U 1,U 4,U 8)
def named (U : ℕ → ℕ) := ∃ j ∈ range 259, view U = entry j

variable {U : ℕ → ℕ} {x : ℕ}
lemma interpret (h : Profile U) (hx : perp x)
    (hc : ∀ i < 16, ∃ a < 32, U i = blend x a) :
    named U ∨ ∃ a < 34, (∀ i < 16, U i = moves a x i) ∧ view U = quad a x := by
  obtain ⟨a,ha,hg⟩ := scan_codes h hx hc
  by_cases e : a = 34
  · subst a
    left
    refine ⟨0,by decide,?_⟩
    rw [view,hg 2 (by decide),hg 1 (by decide),hg 4 (by decide),hg 8 (by decide)]
    have g (i : ℕ) (hi : i < 16) : blend x (symbol 34 i) = lab i := by
      rw [symbol,ite_eq_left rfl,blend,ite_eq_right (by rw [Nat.testBit_lt_two_pow (i:=4) hi];decide),
        Nat.zero_xor,Nat.mod_eq_of_lt hi]
    rw [g 2 (by decide),g 1 (by decide),g 4 (by decide),g 8 (by decide)]
    decide +kernel
  right
  have f (i) (hi : i < 16) : U i = moves a x i := by
    have e16 : dest a i < 16 := Nat.mod_lt _ (by decide)
    rw [hg i hi,blend,symbol,ite_eq_right e,moves]
    by_cases u : (area a).testBit i = true
    · have h4 : (dest a i + 16).testBit 4 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]; omega
      rw [ite_eq_left u,h4,ite_eq_left rfl,ite_eq_left u,Nat.add_mod_right,Nat.mod_eq_of_lt e16]
    have n : (dest a i).testBit 4 = false := Nat.testBit_lt_two_pow e16
    rw [ite_eq_right u,add_zero,n,ite_eq_right (by decide : false ≠ true),
      Nat.zero_xor,Nat.mod_eq_of_lt e16,ite_eq_right u]
  exact ⟨a,by omega,f,by rw [quad,view,f 2 (by decide),f 1 (by decide),f 4 (by decide),
    f 8 (by decide)]⟩

lemma lift_one {i : ℕ} (hi : i < 16) (h : Profile U) {s : List ℕ} (hs : s.Nodup)
    (he : edges (U i) = ∅ ∨ s.toFinset = edges (U i)) :
    ∃ q < 32, U i = blend (fold liftX s) q := by
  rcases he with e|e
  · obtain ⟨a,ha,eq⟩ := (decode h hi (s:=[]) (by simp) e.symm).2
    refine ⟨a,by omega,?_⟩
    rw [blend,ite_eq_right (by rw [Nat.testBit_lt_two_pow (i:=4) ha]; decide),Nat.mod_eq_of_lt ha]
    exact eq
  obtain ⟨a,ha,eq⟩ := (decode h hi hs e).2
  have h4 : (a+16).testBit 4 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]; omega
  exact ⟨a+16,by omega,by rw [blend,ite_eq_left h4,Nat.add_mod_right,Nat.mod_eq_of_lt ha,eq]⟩
end Slice

namespace Slice
open Finset
open OE

lemma pack5 {s : List ℕ} (h : ∀ i ∈ s, i ∈ keys) (hl : 3 ≤ s.length)
    (hu : s.length ≤ 5) (ho : s.SortedLT) (hz : fold tag s = 0) :
    ∃ i j k l m, i < j ∧ j < k ∧ k < l ∧ l < m ∧ m < 171 ∧
      other k (tag i ^^^ tag j) = tag m ^^^ tag l ∧ spot i j k l m = fold liftX s := by
  have ex : ∃ d : List ℕ, d.length+s.length = 5 ∧ d.SortedLT ∧
      (∀ i ∈ d, i < 2) ∧ fold tag d = 0 ∧ fold liftX d = 0 := by
    by_cases e : s.length = 3
    · exact ⟨[0,1],by simp [e],by decide,by decide,by decide +kernel,by decide +kernel⟩
    by_cases g : s.length = 4
    · exact ⟨[0],by simp [g],by decide,by decide,by decide +kernel,by decide +kernel⟩
    exact ⟨[],by simp only [List.length_nil]; omega,by decide,by decide,rfl,rfl⟩
  obtain ⟨d,hd,hd',hm,v,w⟩ := ex
  have hlt : (d++s).SortedLT := by
    rw [List.sortedLT_iff_pairwise,List.pairwise_append]
    exact ⟨hd'.pairwise,ho.pairwise,fun i hi j hj =>
      (hm _ hi).trans_le (mem_Ico.mp (h j hj)).1⟩
  have h5 : (d++s).length = 4+1 := by rwa [List.length_append]
  obtain ⟨i,t,ht,hh⟩ := List.length_eq_succ_iff.mp h5
  obtain ⟨j,k,l,m,rfl⟩ := List.length_eq_four.mp hh
  have hb : m < 171 := by
    have a : m ∈ d++s := by rw [← ht]; simp
    rcases List.mem_append.mp a with hd|hs
    · exact (hm _ hd).trans (by decide)
    exact (mem_Ico.mp (h _ hs)).2
  rw [← ht] at hlt
  simp only [List.sortedLT_cons,List.mem_cons,forall_eq_or_imp] at hlt
  refine ⟨i,j,k,l,m,by tauto,by tauto,by tauto,by tauto,hb,?_,?_⟩
  · have e : fold tag [i,j,k,l,m] = 0 := by
      rw [ht,join_words,v,hz,Nat.zero_xor]
    simp only [OE.fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero] at e
    rw [← Nat.xor_assoc,← Nat.xor_assoc,Nat.xor_eq_zero_iff] at e
    exact e.trans (Nat.xor_comm ..)
  have e : fold liftX [i,j,k,l,m] = fold liftX s := by
    rw [ht,join_words,w,Nat.zero_xor]
  rw [← e,spot]
  simp only [OE.fold,List.foldr_cons,List.foldr_nil,Nat.xor_zero]
  ac_rfl

lemma lift_bound {s : List ℕ} (h : ∀ i ∈ s, i < 171) : fold liftX s < 2^171 := by
  induction s with
  | nil => decide +kernel
  | cons i s ih =>
    exact Nat.xor_lt_two_pow (keys_ok.2.2.2.2.2.2.2.1 i (mem_range.mpr (h _ List.mem_cons_self)))
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
end Slice

namespace Slice
open Finset
open OE Shells
noncomputable def trail (U : ℕ → ℕ) := (range 16).biUnion (fun i => edges (U i))
def oneDim (U : ℕ → ℕ) := ∀ i < 16, edges (U i) = ∅ ∨ edges (U i) = trail U

lemma in_keys {U : ℕ → ℕ} : trail U ⊆ keys := by
  intro i hi
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp hi
  exact (mem_filter.mp ht).1

lemma full_trail {U : ℕ → ℕ} (h : oneDim U) (hl : 3 ≤ (trail U).card) :
    ∃ i < 16, trail U = edges (U i) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (trail U).card by omega)
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hx
  have hn : edges (U i) ≠ ∅ := nonempty_iff_ne_empty.mp ⟨x,he⟩
  exact ⟨_,mem_range.mp hi,((h i (mem_range.mp hi)).resolve_left hn).symm⟩

lemma rank_one (verified : actual) {U : ℕ → ℕ} (p : Profile U)
    (hl : 3 ≤ (trail U).card) (hu : (trail U).card ≤ 5) (ho : oneDim U) :
    named U := by
  let s := (trail U).sort (· ≤ ·)
  have hs : s.toFinset = trail U := sort_toFinset _ _
  have hn : s.Nodup := sort_nodup _ _
  have hi : ∀ i ∈ s, i ∈ keys := fun _ h => in_keys ((mem_sort _).mp h)
  have hb : ∀ i ∈ s, i < 171 := fun i h => (mem_Ico.mp (hi i h)).2
  have hv (i : ℕ) (h : i < 16) : ∃ q < 32, U i = blend (fold liftX s) q :=
    lift_one h p hn ((ho i h).imp_right fun h' => hs.trans h'.symm)
  rcases interpret p (orth hb) hv with h|⟨a,ha,hy,he⟩
  · exact h
  obtain ⟨t,ht,htr⟩ := full_trail ho hl
  have g := (decode p ht hn (hs.trans htr)).1
  have hl' : s.length = (trail U).card := length_sort _
  obtain ⟨i,j,k,l,m,h1,h2,h3,h4,h5,hh,hm⟩ :=
    pack5 hi (by omega) (by omega) (sortedLT_sort _) g
  have hw := accounted p ha hy
  have hc := lift_bound hb
  rw [← hm] at he hw hc
  obtain ⟨q,hq,eq⟩ := projected verified h1 h2 h3 h4 h5 rfl hh hc ha hw
  exact ⟨q,hq,he.trans eq⟩
end Slice

namespace Slice
open Finset
open OE Shells
noncomputable section
open scoped Classical
def codes (f : ℕ → ℕ) (i : ℕ) := relabel f (T i)

lemma exactTable {f : ℕ → ℕ} (hf : bij f) : family f = table (view (codes f)) := by
  apply filter_congr
  intro U hU
  rw [colOK_iff (OH.bij_oh hf) (mem_powerset.mp hU)]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have e : OHOne.pb f j = Shells.stripe (relabel f (T (OH.coord j))) := by
    ext x
    simp only [OHOne.pb,Shells.stripe,mem_filter]
    refine and_congr_right fun hx => ?_
    rw [OH.stripe_mem (hf.mapsTo hx) hj,relabel_inside f _ hx]
  rw [e]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by have := mem_range.mp hj; omega)
    with rfl|rfl|rfl|rfl <;> rfl

lemma even_iff {i : ℕ} (hi : i ∈ I) (u : ℕ) :
    Even (row i ∩ Shells.stripe u).card ↔ (rowMask u).testBit i = false := by
  have e : (row i ∩ Shells.stripe u) = (row i).filter fun x => u.testBit x := by
    ext x
    simp only [mem_inter,Shells.stripe,mem_filter]
    exact and_congr_right fun hx => and_iff_right (row_sub i hx)
  rw [e,even_iff_two_dvd,← ZMod.natCast_eq_zero_iff]
  have he : ((↑((row i).filter fun x => u.testBit x).card : ZMod 2)) = rowParity u i := by
    rw [card_filter,Nat.cast_sum]
    simp only [dig,rowParity,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  rw [he,← Bool.not_eq_true,rowMask_bit,and_iff_right hi]
  have : ∀ a : ZMod 2, a = 0 ↔ a ≠ 1 := by decide
  exact this _

lemma all_keys {f : ℕ → ℕ} (hf : bij f) : (trail (codes f)).image rid = wrong (family f) := by
  apply Subset.antisymm
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp hi
    obtain ⟨g,hb⟩ := mem_filter.mp he
    have hk := hrow g
    rw [← misses]
    refine mem_inter.mpr ⟨?_,hk⟩
    by_contra h
    have ho := ((rowMask_bit _ _).mp hb).2
    have hv := relabel_supported hf a (mem_range.mp ha) _ (mem_sdiff.mp hk).1 h
    exact zero_ne_one (hv.symm.trans ho)
  intro j hj
  obtain ⟨hk,hh⟩ := mem_filter.mp hj
  have hi := (mem_sdiff.mp hk).1
  rw [exactTable hf,table,mem_filter,mem_powerset,and_iff_right (row_sub j)] at hh
  obtain ⟨t,hu⟩ := not_forall.mp hh
  obtain ⟨ht,hx⟩ := not_forall.mp hu
  rw [even_iff hi,Bool.not_eq_false] at hx
  have eq : poleAt (view (codes f)) t = codes f (OH.coord t) := by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by have := mem_range.mp ht; omega)
      with rfl|rfl|rfl|rfl <;> rfl
  rw [eq] at hx
  have hv : j ∈ (edges (codes f (OH.coord t))).image rid := by
    rw [edge_set]
    exact mem_inter.mpr ⟨hk,mem_filter.mpr ⟨hi,hx⟩⟩
  obtain ⟨a,ha,hv⟩ := mem_image.mp hv
  exact mem_image.mpr ⟨a,mem_biUnion.mpr ⟨_,mem_range.mpr (OH.coord_eq _ ht).1,ha⟩,hv⟩

lemma count_keys {f : ℕ → ℕ} (hf : bij f) :
    (trail (codes f)).card = (miss f ∩ kept).card := by
  rw [misses,← all_keys hf,card_image_of_injOn (rid_inj.mono in_keys)]
end
end Slice

namespace Slice
open Finset
open Shells OE

def remaining := ∀ U, Profile U → 3 ≤ (trail U).card → (trail U).card ≤ 5 →
  ¬ oneDim U → named U

lemma endpoint (hw : listed) (ha : actual) (rest : remaining) : Covers := by
  intro f hf hu
  have hc := count_keys hf
  by_cases h : (miss f ∩ kept).card ≤ 2
  · have hs : family f ∈ shell (miss f ∩ kept).card :=
      (mem_shell _ _).mpr ⟨⟨f,hf,rfl⟩,(misses f ▸ rfl)⟩
    rw [small hw h] at hs
    obtain ⟨i,hi,he⟩ := mem_image.mp hs
    exact ⟨i,(mem_filter.mp hi).1,he.symm⟩
  have hi : 3 ≤ (trail (codes f)).card := by omega
  have hn : (trail (codes f)).card ≤ 5 := hc.le.trans hu
  have p : Profile (codes f) := relabel_profile hf
  have ht : named (codes f) := by
    by_cases g : oneDim (codes f)
    · exact rank_one ha p hi hn g
    exact rest _ p hi hn g
  obtain ⟨i,hi,hg⟩ := ht
  exact ⟨i,hi,by rw [exactTable hf,hg]; rfl⟩
end Slice
