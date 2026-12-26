import Conjectures.Cuts.Refute9e95a9ce62b1a7eac21ec5e1.FourPlan

/- Trace -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

variable {D : ℕ → ℕ → ℕ} {s : Bool}

structure SmallBand (f : ℕ → ℕ) (L : Block) (H : Family) (k : ℕ) : Prop where
  state : State f L H
  uniq : Set.InjOn owner (↑L : Set ℕ)
  light : ∀ p ∈ touched L, label f (gap p) ≠ 0
  index : Lane L k
  lo : 2 ≤ (par ∩ L).card
  hi : (par ∩ L).card ≤ 3
  lowBit : k < 3654
  two : (par ∩ L).card = 2 ↔ k < 378

lemma Miss.focused (m : Miss L H i) (b : SmallBand f L H k) :
    (focus i).testBit k = true := by
  obtain ⟨kb,kp⟩ := m.keep b.uniq
  rw [focus,low,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,b.index.neg,
    Nat.testBit_or,Bool.or_eq_true,b.index.code _ (baseP (broken_pair m.1)),b.index.code _ (own i)]
  exact ⟨decide_eq_true b.lowBit,fun h => h.elim (fun z => kb (mem_inter.mp z).2)
    (fun z => kp (mem_inter.mp z).2)⟩

lemma Miss.active (m : Miss L H i) (b : SmallBand f L H k) :
    (hot i).testBit k = true := by
  rw [hot,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true]
  refine ⟨m.focused b,?_⟩
  by_contra! n
  obtain ⟨_,_,u,v,d⟩ := m.tags b.state b.uniq
  exact d (uniqueControlled b.state u.mem v.mem u.fresh v.fresh
    (u.controlled b.state b.uniq b.light b.hi b.index (by simp [n.1]))
    (v.controlled b.state b.uniq b.light b.hi b.index (by simp [n.2])))

structure Glows (L : Block) (H : Family) (k i : ℕ) (s : Bool) (U : Block) : Prop extends
    Tagged L H i s U where
  bright : (brightSide i s).testBit k = true
  ctrl : Controlled L U

lemma Glows.free (c : Glows L H k i s U) : FreeWide L H :=
  ⟨U,c.mem,c.fresh,c.wide,c.ctrl⟩

lemma Miss.trace (m : Miss L H i) (b : SmallBand f L H k)
    (n : ¬ (cold i).testBit k = true) : ∃ s U, Glows L H k i s U := by
  obtain ⟨U,V,c,d,_⟩ := m.tags b.state b.uniq
  have pick : ∀ {a Y}, Tagged L H i a Y → ¬ (risk missing i a).testBit k = true →
      Glows L H k i a Y := by
    intro a Y h e
    refine ⟨h,?_,h.controlled b.state b.uniq b.light b.hi b.index e⟩
    rw [brightSide,Nat.testBit_and,Bool.and_eq_true,b.index.neg]
    exact ⟨m.active b,e⟩
  by_cases z : (risk missing i false).testBit k = true
  · refine ⟨true,V,pick d (fun e => n ?_)⟩
    rw [cold,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨m.focused b,z,e⟩
  · exact ⟨false,U,pick c z⟩

lemma Glows.single (c : Glows L H k i s U) (b : SmallBand f L H k)
    (h : (brightSide i (!s)).testBit k = true) : False := by
  have a := c.bright
  rw [brightSide,Nat.testBit_and,Bool.and_eq_true,b.index.neg] at a h
  have z := a.1
  rw [hot,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true] at z
  cases s
  · exact z.2.elim a.2 h.2
  · exact z.2.elim h.2 a.2

lemma Glows.column (c : Glows L H k i s U) (b : SmallBand f L H k)
    (g : Correct D i) {q : ℕ} (h : 2 ≤ q) (hq : q < 34) :
    (D i q).testBit k = true ↔
      (if q < 30 then invert (join (ban i s) (entries (q-2))) else ban i s (watch q)).testBit k = true := by
  rw [g _ (mem_range.mpr hq),stats,ite_eq_right (show q ≠ 0 by omega),
    ite_eq_right (show q ≠ 1 by omega),Nat.testBit_or,Bool.or_eq_true]
  simp only [recordAt,Nat.testBit_and,Bool.and_eq_true]
  have z := c.single b
  have v := c.bright
  cases s <;> simp only [Bool.not_true,Bool.not_false] at z <;> simp [v] <;> aesop

lemma Glows.row (c : Glows L H k i s U) (b : SmallBand f L H k)
    (g : Correct D i) (p0 : p ∈ par) (sub : TapeRigidity.row p ⊆ face pts U (pivot i)) :
    (D i (p+2)).testBit k = true := by
  have l : p < 28 := mem_range.mp p0
  rw [c.column b g (by omega) (by omega),ite_eq_left (by omega),Nat.add_sub_cancel,b.index.neg,joinAt]
  rintro ⟨x,hx,e⟩
  exact c.toTagged.clear b.state b.uniq b.index x (sub (List.mem_toFinset.mpr hx)) e

lemma Glows.point (c : Glows L H k i s U) (b : SmallBand f L H k)
    (g : Correct D i) {q : ℕ} (hq : q ∈ ([30,31,32,33] : List ℕ))
    (e : (D i q).testBit k = true) : watch q ∉ face pts U (pivot i) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rw [c.column b g (by omega) (by omega),ite_eq_right (by omega)] at e
  exact fun t => c.toTagged.clear b.state b.uniq b.index _ t e

end Wide

end TapeRigidity.JD04
end

end

/- Graph -/
section

noncomputable section
open Finset BalancedCuts PhaseRows
open scoped Classical
namespace TapeRigidity.JD04


namespace Wide
variable {f : ℕ → ℕ} {L K J U V : Block} {H : Family} {p q r i j k x y t : ℕ}

variable {D : ℕ → ℕ → ℕ} {s e : Bool}

def apart (i j : ℕ) : Prop :=
  owner i ≠ owner j ∧ owner i ≠ base j ∧ base i ≠ owner j ∧ base i ≠ base j

instance (i j : ℕ) : Decidable (apart i j) := by
  unfold apart
  infer_instance

def touch (D : ℕ → ℕ → ℕ) (i j : ℕ) :=
  D i (base j + 2) ||| D i (owner j + 2)

def sharedNeg (D : ℕ → ℕ → ℕ) (i j : ℕ) :=
  join (fun q => D i q &&& D j q) [30,31,32,33]

def coincide (D : ℕ → ℕ → ℕ) (i j : ℕ) :=
  (touch D i j &&& touch D j i) ||| invert (sharedNeg D i j)

def eligibleBits (i j : ℕ) :=
  if owner (mate i) = owner (mate j) then total
  else (2^378-1) ||| missing (owner (mate i)) ||| missing (owner (mate j))

def edge (D : ℕ → ℕ → ℕ) (i j : ℕ) :=
  if apart i j then
    D i 0 &&& D j 0 &&& eligibleBits i j &&& (D i 1 ||| D j 1 ||| coincide D i j)
  else 0

def coldPair (D : ℕ → ℕ → ℕ) (i j : ℕ) :=
  if apart i j then D i 1 &&& D j 1 else 0

lemma Glows.touching (c : Glows L H k i s U) (d : Glows L H k j e U)
    (b : SmallBand f L H k) (g : Correct D i) (pj : j ∈ pairs)
    (a : face pts U (pivot i) = face pts U (pivot j)) :
    (touch D i j).testBit k = true := by
  have sub := d.pos
  rw [anchorRow pj,← a] at sub
  rw [touch,Nat.testBit_or,Bool.or_eq_true]
  cases e
  · exact .inl (c.row b g (baseP pj) sub)
  · exact .inr (c.row b g (own j) sub)

lemma watch_small {q : ℕ} (_hq : q ∈ ([30,31,32,33] : List ℕ)) : watch q ∈ pts := by
  rw [pts,mem_range]
  unfold watch
  split_ifs <;> decide

lemma Glows.coincidence (c : Glows L H k i s U) (d : Glows L H k j e V)
    (b : SmallBand f L H k) (g : Correct D i) (r : Correct D j)
    (pi : i ∈ pairs) (pj : j ∈ pairs) : (coincide D i j).testBit k = true := by
  have eq := uniqueControlled b.state c.mem d.mem c.fresh d.fresh c.ctrl d.ctrl
  subst V
  rw [coincide,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,b.index.neg,sharedNeg,joinAt]
  by_cases h : face pts U (pivot i) = face pts U (pivot j)
  · exact .inl ⟨c.touching d b g pj h,d.touching c b r pi h.symm⟩
  right
  rintro ⟨q,hq,t⟩
  rw [Nat.testBit_and,Bool.and_eq_true] at t
  have m := c.point b g hq t.1
  have n := d.point b r hq t.2
  rcases face_eq U (pivot i) with a|a <;> rcases face_eq U (pivot j) with z|z
  · exact h (a.trans z.symm)
  · rw [a] at m
    rw [z] at n
    exact n (mem_sdiff.mpr ⟨watch_small hq,m⟩)
  · rw [a] at m
    rw [z] at n
    exact m (mem_sdiff.mpr ⟨watch_small hq,n⟩)
  · exact h (a.trans z.symm)

lemma Miss.eligibleAt (m : Miss L H i) (n : Miss L H j)
    (b : SmallBand f L H k) (w : FreeWide L H) :
    (eligibleBits i j).testBit k = true := by
  rw [eligibleBits]
  split
  · rw [total,Nat.testBit_two_pow_sub_one,decide_eq_true b.index.small]
  next diff =>
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow_sub_one,
      b.index.code _ (own _),b.index.code _ (own _)]
    by_cases sm : k < 378
    · exact .inl (.inl (decide_eq_true sm))
    by_cases a : owner (mate i) ∈ L
    · exact .inl (.inr (mem_inter.mpr ⟨own _,a⟩))
    by_cases c : owner (mate j) ∈ L
    · exact .inr (mem_inter.mpr ⟨own _,c⟩)
    have t := b.lo
    have u := b.two
    obtain ⟨W,p,q,y,z⟩ := w
    rcases Reg.regularOwner b.state (by omega) a c (Ne.symm diff) with r|r
    · exact (Reg.noWide b.state b.uniq b.light m.1 m.2.1 a r m.2.2 p q y z).elim
    · exact (Reg.noWide b.state b.uniq b.light n.1 n.2.1 c r n.2.2 p q y z).elim

lemma Miss.edgeAt (m : Miss L H i) (n : Miss L H j) (ne : i ≠ j)
    (b : SmallBand f L H k) (w : FreeWide L H) (g : Correct D i) (r : Correct D j) :
    (edge D i j).testBit k = true := by
  rw [edge,ite_eq_left (show apart i j from m.separate n b.uniq ne),g 0 (by decide),
    r 0 (by decide),g 1 (by decide),r 1 (by decide)]
  simp only [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true]
  refine ⟨⟨⟨m.active b,n.active b⟩,m.eligibleAt n b w⟩,?_⟩
  by_cases a : (cold i).testBit k = true
  · exact .inl (.inl a)
  by_cases a' : (cold j).testBit k = true
  · exact .inl (.inr a')
  obtain ⟨_,_,u⟩ := m.trace b a
  obtain ⟨_,_,v⟩ := n.trace b a'
  exact .inr (u.coincidence v b g r (broken_pair m.1) (broken_pair n.1))

lemma Miss.coldAt (m : Miss L H i) (b : SmallBand f L H k) (w : ¬ FreeWide L H)
    (g : Correct D i) : (D i 1).testBit k = true := by
  rw [g 1 (by decide)]
  by_contra h
  obtain ⟨_,_,c⟩ := m.trace b h
  exact w c.free

lemma Miss.coldEdge (m : Miss L H i) (n : Miss L H j) (ne : i ≠ j)
    (b : SmallBand f L H k) (w : ¬ FreeWide L H) (g : Correct D i) (r : Correct D j) :
    (coldPair D i j).testBit k = true := by
  rw [coldPair,ite_eq_left (show apart i j from m.separate n b.uniq ne),Nat.testBit_and,Bool.and_eq_true]
  exact ⟨m.coldAt b w g,n.coldAt b w r⟩

end Wide

end TapeRigidity.JD04
end

end
