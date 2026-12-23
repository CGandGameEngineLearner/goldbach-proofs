import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Conjectures.TriangleLogSaving.Jd01.Screen0
import Conjectures.TriangleLogSaving.Jd01.Screen1
import Conjectures.TriangleLogSaving.Jd01.Screen2
import Conjectures.TriangleLogSaving.Jd01.Screen3
import Conjectures.TriangleLogSaving.Jd01.Screen4
import Conjectures.TriangleLogSaving.Jd01.Screen5
import Conjectures.TriangleLogSaving.Jd01.Screen6
import Conjectures.TriangleLogSaving.Jd01.Screen7
import Conjectures.TriangleLogSaving.Jd01.Screen8
import Conjectures.TriangleLogSaving.Jd01.Screen9
import Conjectures.TriangleLogSaving.Jd01.Screen10
import Conjectures.TriangleLogSaving.Jd01.Screen11
import Conjectures.TriangleLogSaving.Jd01.Screen12
import Conjectures.TriangleLogSaving.Jd01.Screen13
import Conjectures.TriangleLogSaving.Jd01.Screen14
import Conjectures.TriangleLogSaving.Jd01.Screen15
import Conjectures.TriangleLogSaving.Jd01.Screen16
import Conjectures.TriangleLogSaving.Jd01.Screen17
import Conjectures.TriangleLogSaving.Jd01.Screen18
import Conjectures.TriangleLogSaving.Jd01.Screen19
import Conjectures.TriangleLogSaving.Jd01.Screen20
import Conjectures.TriangleLogSaving.Jd01.Screen21
import Conjectures.TriangleLogSaving.Jd01.Screen22
import Conjectures.TriangleLogSaving.Jd01.Screen23
import Conjectures.TriangleLogSaving.Jd01.Screen24
import Conjectures.TriangleLogSaving.Jd01.Screen25
import Conjectures.TriangleLogSaving.Jd01.Screen26
import Conjectures.TriangleLogSaving.Jd01.Screen27
import Conjectures.TriangleLogSaving.Jd01.Screen28
import Conjectures.TriangleLogSaving.Jd01.Screen29
import Conjectures.TriangleLogSaving.Jd01.Screen30
import Conjectures.TriangleLogSaving.Jd01.Screen31

/- The first projection is chosen to minimize the number of nonzero rows. In a three-way tie the projection of weight 86 is used. -/

namespace JD
deriving instance DecidableEq for Half
set_option maxHeartbeats 3000000 in
theorem bandOk : ∀ b ∈ base, b ∈ band b.key ∧ b.name = b.lo ∧ 0 < b.name ∧ b.key < 32 := by decide +kernel

def near (a b : Half) : Prop := a.name+a.name ≤ b.lo ∧ a.uses &&& b.uses = 0
def neat (l : List Half) : Prop := (∀ x ∈ l, x ∈ base) ∧ l.Pairwise near
def collect : List Half → Half
  | [] => ⟨0,0,0,0,0⟩
  | a::t => merge a (collect t)

lemma singleton (a : Half) : collect [a] = a := by
  cases a; simp [collect,merge]
lemma pair_eq (a b : Half) : collect [a,b] = merge a b := by
  rw [collect,singleton]
lemma triple_eq (a b c : Half) : collect [a,b,c] = merge a (merge b c) := by
  rw [collect,pair_eq]
lemma part (a b : Half) (h : near a b) (ha : a ∈ base) : apart a b = true := by
  have hh := (bandOk a ha).2.2.1
  obtain ⟨hl,hw⟩ := h
  simp [apart,hw,show a.name < b.lo by omega]
lemma in_pair (a b : Half) (h : neat [a,b]) :
    merge a b ∈ pairs (a.key ^^^ b.key) := by
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hw := (List.pairwise_cons.mp h.2).1 b (by simp)
  refine List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b,
    List.mem_filter.mpr ⟨?_,part a b hw ha⟩,rfl⟩⟩
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  exact (bandOk b hb).1

lemma in_triple (a b c : Half) (h : neat [a,b,c]) :
    collect [a,b,c] ∈ triples (collect [a,b,c]).key := by
  have ha := h.1 a (by simp)
  obtain ⟨hl,hp⟩ := List.pairwise_cons.mp h.2
  have hb := hl b (by simp)
  have hc := hl c (by simp)
  have hab := part a b hb ha
  have hu : apart a (merge b c) = true := by
    have hh : a.name < b.lo := by simpa [apart,hb.2] using hab
    simp [apart,merge,Nat.and_or_distrib_left,hb.2,hc.2,hh]
  rw [triple_eq]
  refine List.mem_flatMap.mpr ⟨a,List.mem_reverse.mpr ha,List.mem_map.mpr
    ⟨merge b c,List.mem_filter.mpr ⟨?_,hu⟩,rfl⟩⟩
  change _ ∈ pairs ((a.key ^^^ (b.key ^^^ c.key)) ^^^ a.key)
  rw [Nat.xor_comm _ a.key,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  exact in_pair b c ⟨fun i hi => h.1 i (List.mem_cons_of_mem a hi),hp⟩

lemma boundLo {t : List Half} {k : ℕ} (h : desc k t = true) (z : Half) (hz : z ∈ t) :
    z.lo ≤ k := by
  induction t generalizing k with
  | nil => simp at hz
  | cons a t ih =>
    simp only [desc,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases List.mem_cons.mp hz with rfl|hx
    · exact h.1
    · exact (ih h.2 hx).trans h.1

lemma checked {t : List Half} {hi : ℕ} (h : desc hi t = true) {a b : Half}
    (hb : b ∈ t) (p : Nat → Nat → Bool) (hc : firstHalf t a p = true)
    (hs : a.name < b.lo) (hw : a.uses &&& b.uses = 0) :
    p (a.name + b.name) (a.word ^^^ b.word) = true := by
  induction t generalizing hi with
  | nil => contradiction
  | cons c t ih =>
    rw [desc,Bool.and_eq_true] at h
    have he : a.name < c.lo := by
      rcases List.mem_cons.mp hb with h|h'
      · rwa [← h]
      · exact hs.trans_le (boundLo h.2 b h')
    simp only [firstHalf,he,↓reduceIte,Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hb with rfl|hm
    · simpa [hw] using hc.1
    · exact ih h.2 hm hc.2

end JD

namespace JD
lemma neat_cons {a : Half} {l : List Half} (h : neat (a::l)) :
    a ∈ base ∧ neat l ∧ ∀ b ∈ l, near a b :=
  ⟨h.1 _ (by simp), ⟨fun b hb => h.1 _ (List.mem_cons_of_mem a hb),
    (List.pairwise_cons.mp h.2).2⟩,(List.pairwise_cons.mp h.2).1⟩

lemma ceil_sum {a b : ℕ} {l : List Half} (h : neat l) (h0 : a < b)
    (hu : ∀ x ∈ l, a < x.lo ∧ x.name+x.name ≤ b) :
    a+(collect l).name < b := by
  induction l generalizing a with
  | nil => simpa [collect] using h0
  | cons x t ih =>
    obtain ⟨hx,ht,hs⟩ := neat_cons h
    have he := (bandOk x hx).2.1
    have hh := hu x (by simp)
    rw [collect,merge,← Nat.add_assoc]
    apply ih ht (by omega)
    intro y hy
    have hl := (hs y hy).1
    exact ⟨by omega,(hu y (List.mem_cons_of_mem x hy)).2⟩

lemma uses_none (l t : List Half) (h : ∀ a ∈ l, ∀ b ∈ t, near a b) :
    (collect l).uses &&& (collect t).uses = 0 := by
  suffices k : ∀ a ∈ l, a.uses &&& (collect t).uses = 0 by
    clear h
    induction l with
    | nil => simp [collect]
    | cons a l ih =>
      rw [collect,merge,Nat.and_or_distrib_right,k a (by simp),ih
        (fun x hx => k x (List.mem_cons_of_mem _ hx)),Nat.zero_or]
  intro a ha
  have u : ∀ b ∈ t, a.uses &&& b.uses = 0 := fun b hb => (h a ha b hb).2
  clear h
  induction t with
  | nil => simp [collect]
  | cons b t ih =>
    rw [collect,merge,Nat.and_or_distrib_left,u b (by simp),ih
      (fun x hx => u x (List.mem_cons_of_mem _ hx)),Nat.zero_or]

lemma key_lt {l : List Half} (h : neat l) : (collect l).key < 32 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    obtain ⟨ha,ht,_⟩ := neat_cons h
    exact Nat.xor_lt_two_pow (n := 5) (bandOk a ha).2.2.2 (ih ht)

lemma together (l t : List Half) :
    (collect (l++t)).name = (collect l).name+(collect t).name ∧
    (collect (l++t)).key = (collect l).key ^^^ (collect t).key ∧
    (collect (l++t)).word = (collect l).word ^^^ (collect t).word := by
  induction l with
  | nil => simp [collect]
  | cons a l ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    simp only [List.cons_append,collect,merge,h1,h2,h3,Nat.add_assoc,Nat.xor_assoc,
      and_self]

lemma checked_big {l t : List Half} (hp : neat (l++t)) (hl : 0 < l.length)
    (hu : l.length ≤ 3) (ht : t.length = 3) (he : (collect (l++t)).key = 0)
    (hc : ∀ z < 32, screen z = true) :
    gates (l++t).length (collect (l++t)).name (collect (l++t)).word = true := by
  obtain ⟨u,v,w⟩ := List.pairwise_append.mp hp.2
  have na : neat l := ⟨fun a ha => hp.1 a (List.mem_append.mpr (Or.inl ha)),u⟩
  have nb : neat t := ⟨fun b hb => hp.1 b (List.mem_append.mpr (Or.inr hb)),v⟩
  have hs : (collect l).name < (collect t).lo := by
    cases t with
    | nil => simp at ht
    | cons b t =>
      have hb := (bandOk b (neat_cons nb).1)
      have hpos : 0 < b.lo := by rw [← hb.2.1];exact hb.2.2.1
      have hh := ceil_sum na hpos (by
        intro a ha
        have ha' := bandOk a (na.1 a ha)
        exact ⟨ha'.2.1 ▸ ha'.2.2.1,(w a ha b (by simp)).1⟩)
      change (collect l).name < b.lo
      simpa only [Nat.zero_add] using hh
  have hb : collect t ∈ triples (collect t).key := by
    match t with
    | [a,b,c] => exact in_triple a b c nb
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at ht
  have hw := uses_none l t w
  obtain ⟨en,ek,ew⟩ := together l t
  have eq := Nat.xor_eq_zero_iff.mp (ek.symm.trans he)
  have r := hc (collect t).key (key_lt nb)
  simp only [screen,Bool.and_eq_true] at r
  obtain ⟨⟨⟨hd,h6⟩,h5⟩,h4⟩ := r
  rw [en,ew,List.length_append,ht]
  refine checked hd hb (gates (l.length+3)) ?_ hs hw
  match l with
  | [a] =>
    have h : collect [a] ∈ band (collect t).key := by
      rw [← eq,singleton]; exact (bandOk a (na.1 a (by simp))).1
    exact List.all_eq_true.mp h4 _ h
  | [a,b] =>
    have h : collect [a,b] ∈ pairs (collect t).key := by
      rw [← eq,pair_eq];exact in_pair a b na
    exact List.all_eq_true.mp h5 _ h
  | [a,b,c] =>
    have h : collect [a,b,c] ∈ triples (collect t).key := by
      rw [← eq]; exact in_triple a b c na
    exact List.all_eq_true.mp h6 _ h
  | [] | _::_::_::_::_ => simp at hl hu
end JD

namespace JD

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma little_ok : little = true := by decide +kernel

theorem by_length (l : List Half) (hp : neat l)
    (hl : 0 < l.length) (hu : l.length ≤ 6) (he : (collect l).key = 0)
    (hc : ∀ z < 32, screen z = true) :
    gates l.length (collect l).name (collect l).word = true := by
  by_cases h : 3 < l.length
  · let k := l.length - 3
    have ek : k ≤ l.length := Nat.sub_le _ _
    have hh := checked_big (l := l.take k) (t := l.drop k)
      (by rw [List.take_append_drop]; exact hp)
      (by rw [List.length_take, Nat.min_eq_left ek]; omega)
      (by rw [List.length_take, Nat.min_eq_left ek]; omega)
      (by rw [List.length_drop]; omega)
      (by rw [List.take_append_drop];exact he) hc
    rwa [List.take_append_drop] at hh
  have hs := little_ok
  simp only [little,Bool.and_eq_true] at hs
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hs
  match l with
  | [a] =>
    rw [singleton] at he ⊢
    have hbit := List.all_eq_true.mp h₁ a (hp.1 a (by simp))
    change gates 1 a.name a.word = true
    simpa only [he,bne_self_eq_false,Bool.false_or] using hbit
  | [a,b] =>
    have hmem : collect [a,b] ∈ pairs 0 := by
      rw [← he,pair_eq]
      exact in_pair a b hp
    exact List.all_eq_true.mp h₂ _ hmem
  | [a,b,c] =>
    have hmem : collect [a,b,c] ∈ triples 0 := by
      rw [← he]
      exact in_triple a b c hp
    exact List.all_eq_true.mp h₃ _ hmem
  | [] | _::_::_::_::_ => simp at hl h

lemma survives (l : List Half) (hp : neat l) (hl : 0 < l.length) (hu : l.length ≤ 6)
    (he : (collect l).key = 0) (hc : ∀ z < 32, screen z = true) (x : Nat)
    (hx : x = (collect l).word ∨ x = (collect l).word ^^^ flip)
    (hw : x % 255 = 86 ∨ (l.length ≠ 6 ∧ x % 255 = 80)) :
    (⟨l.length,(collect l).name,x⟩ : Candidate) ∈ hits := by
  have m := by_length l hp hl hu he hc
  rw [gates,Bool.and_eq_true] at m
  have ok : selectX l.length (collect l).name x = true := by
    rcases hx with rfl|rfl
    · exact m.1
    · exact m.2
  have ht : (x % 255 == 86 || (l.length != 6 && x % 255 == 80)) = true := by
    simpa only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] using hw
  simpa only [selectX,ht,↓reduceIte,List.contains_iff_mem] using ok
end JD

namespace JD
theorem full_screen (z : Nat) (h : z < 32) : screen z = true := by
  interval_cases z
  · exact screen0
  · exact screen1
  · exact screen2
  · exact screen3
  · exact screen4
  · exact screen5
  · exact screen6
  · exact screen7
  · exact screen8
  · exact screen9
  · exact screen10
  · exact screen11
  · exact screen12
  · exact screen13
  · exact screen14
  · exact screen15
  · exact screen16
  · exact screen17
  · exact screen18
  · exact screen19
  · exact screen20
  · exact screen21
  · exact screen22
  · exact screen23
  · exact screen24
  · exact screen25
  · exact screen26
  · exact screen27
  · exact screen28
  · exact screen29
  · exact screen30
  · exact screen31
end JD
