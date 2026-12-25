import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3542780
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354278, Apache-2.0. -/
namespace OMA.CurlingR3H1R1H2R1H3
namespace Alternating
open F1Rows
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y z t : ℤ}

/- The alternative in which both markers can repeat -/

noncomputable def spots (w : Line) (C : Marker) (a b : ℤ) : Finset ℕ := by
  classical
  exact (Finset.range (b-a).toNat).filter (fun k => C.ends w (b-k))
noncomputable def tally (w : Line) (C : Marker) (a b : ℤ) : ℕ :=
  (spots w C a b).card
noncomputable def depth (w : Line) (C : Marker) (c b : ℤ) : ℕ :=
  tally w C (c-1) b
lemma spot {k : ℕ} : k ∈ spots w C a b ↔ a < b-k ∧ C.ends w (b-k) := by
  classical
  rw [spots, Finset.mem_filter, Finset.mem_range]
  exact and_congr (by omega) Iff.rfl
lemma initialSpot (u : LiveSpan w C A c b) : (b-c).toNat ∈ spots w C (c-1) b := by
  have := u.1.later
  exact spot.mpr ⟨by omega,by rw [show b-↑(b-c).toNat = c by omega]; exact u.1.fromA⟩
lemma depth_pos (u : LiveSpan w C A c b) : 0 < depth w C c b :=
  Finset.card_pos.mpr ⟨_,initialSpot u⟩
lemma spot_subset (g : BestPair w A C) (u : LiveSpan w C A c b) (v : LiveSpan w C A z y)
    (le : b-c ≤ y-z) : spots w C (c-1) b ⊆ spots w C (z-1) y := by
  intro k hk
  obtain ⟨early,hit⟩ := spot.mp hk
  have cp := hit.copy (g.flip.chain u v le) (by omega) (by omega)
  rw [show y-(b-(b-k)) = y-k by omega] at cp
  exact spot.mpr ⟨by omega,cp⟩
lemma depth_le (g : BestPair w A C) (u : LiveSpan w C A c b) (v : LiveSpan w C A z y) :
    depth w C c b ≤ depth w C z y ↔ b-c ≤ y-z := by
  constructor
  · intro le
    by_contra! gt
    have ss : spots w C (z-1) y ⊂ spots w C (c-1) b := by
      refine ⟨spot_subset g v u gt.le, ?_⟩
      intro bad
      have := (spot.mp (bad (initialSpot u))).1
      omega
    exact (not_lt_of_ge le) (Finset.card_lt_card ss)
  exact fun le => Finset.card_le_card (spot_subset g u v le)
lemma depth_eq (g : BestPair w A C) (u : LiveSpan w C A c b) (v : LiveSpan w C A z y) :
    depth w C c b = depth w C z y ↔ b-c = y-z := by
  constructor
  · intro e
    exact le_antisymm ((depth_le g u v).mp e.le) ((depth_le g v u).mp e.ge)
  intro e
  exact le_antisymm ((depth_le g u v).mpr e.le) ((depth_le g v u).mpr e.ge)
lemma depth_step (s : Slice w C A a b c) :
    depth w C a c = depth w C b c + 1 := by
  have lt := s.next.later
  have le := s.internal
  have eq : spots w C (a-1) c = insert (c-a).toNat (spots w C (b-1) c) := by
    ext k
    rw [Finset.mem_insert,spot,spot]
    constructor
    · rintro ⟨lo,h⟩
      by_cases first : c-k = a
      · exact Or.inl (by omega)
      have := s.next.first _ (by omega) h
      exact Or.inr ⟨by omega,h⟩
    rintro (rfl | ⟨lo,h⟩)
    · exact spot.mp (initialSpot s.span)
    exact ⟨by omega,h⟩
  have no : (c-a).toNat ∉ spots w C (b-1) c := by
    intro hit
    have := (spot.mp hit).1
    omega
  unfold depth tally
  rw [eq, Finset.card_insert_of_notMem no]
lemma depth_one (u : Direct w C A c b) (g : EndPair w A C) : depth w C c b = 1 := by
  have lt := u.later
  have eq : spots w C (c-1) b = {(b-c).toNat} := by
    ext k
    rw [Finset.mem_singleton]
    constructor
    · intro mem
      obtain ⟨lo,hit⟩ := spot.mp mem
      have := g.apart _ _ u.hit hit
      have := g.left.pos
      have := g.right.pos
      by_contra ne
      exact u.empty _ (by omega) (by omega) hit
    rintro rfl
    exact initialSpot u.span
  unfold depth tally
  rw [eq, Finset.card_singleton]
lemma split_depth (g : LivePair w A C) (u : LiveSpan w C A c b)
    (two : 2 ≤ depth w C c b) : ∃ x, Slice w C A c x b := by
  obtain ⟨x,h⟩ := g.oftenC.next c
  by_cases lt : x < b
  · exact ⟨x,u,h,lt⟩
  have r : Direct w C A c b := by
    refine ⟨⟨u.1,?_⟩,u.2⟩
    intro i lo hi hit
    have := h.first _ lo hit
    omega
  have := depth_one r g.toEndPair
  omega
lemma proper_depth (g : LivePair w A C) (u : LiveSpan w C A c b) {n : ℕ}
    (pos : 0 < n) (lt : n < depth w C c b) :
    ∃ z x, c ≤ z ∧ Slice w C A z x b ∧ depth w C x b = n := by
  suffices ∀ k : ℕ, depth w C c b = n + 1 + k →
      ∃ z x, c ≤ z ∧ Slice w C A z x b ∧ depth w C x b = n from
    this (depth w C c b - (n+1)) (by omega)
  clear lt
  intro k
  induction k generalizing c with
  | zero =>
    intro eq
    obtain ⟨x,r⟩ := split_depth g u (by omega)
    have := depth_step r
    exact ⟨c,x,le_rfl,r,by omega⟩
  | succ k ih =>
    intro eq
    obtain ⟨x,r⟩ := split_depth g u (by omega)
    have := depth_step r
    obtain ⟨z,t,le,v,h⟩ := ih r.piece (by omega)
    exact ⟨z,t,r.next.later.le.trans le,v,h⟩
end Alternating

namespace Isolated
open Alternating F1Rows
def Level (w : Line) (A C : Marker) (n : ℕ) (d : ℤ) : Prop :=
  ∃ a b, LiveSpan w A C a b ∧ depth w A a b = n ∧ b-a = d
noncomputable def countOf (w : Line) (A C : Marker) (S : Row) (u : ℕ) : ℕ := by
  classical
  exact if e : ∃ n, Level w A C n (u-S.span) then e.choose else 0
def literalStep (w : Line) (a b : ℤ) : ℤ × Line :=
  (b-a, fun i => if 0 ≤ i ∧ i < b-a then w (a+i) else 0)
def IsStep (w : Line) (A C : Marker) (k : ℕ) (s : ℤ × Line) : Prop :=
  ∃ a r b, Slice w A C a r b ∧ depth w A a b = k ∧ literalStep w a r = s
noncomputable def selfList (w : Line) (A C : Marker) (n i : ℕ) : ℤ × Line := by
  classical
  exact if e : ∃ s, IsStep w A C (n-i) s then e.choose else (0,fun _ => 0)
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d r t : ℤ}
  {e : ℕ → ℤ} {n k i j u v : ℕ}
lemma Level.le (h : Level w A C n r) (s : Level w A C k t)
    (g : BestPair w A C) : n ≤ k ↔ r ≤ t := by
  obtain ⟨a,b,p,rfl,rfl⟩ := h
  obtain ⟨c,d,q,rfl,rfl⟩ := s
  exact depth_le g.flip p q
lemma Level.label (h : Level w A C n (u-S.span)) (g : BestPair w A C) :
    countOf w A C S u = n := by
  have ex : ∃ k, Level w A C k (u-S.span) := ⟨n,h⟩
  rw [countOf,dite_eq_left ex]
  exact le_antisymm ((ex.choose_spec.le h g).mpr le_rfl) ((h.le ex.choose_spec g).mpr le_rfl)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma visit (i : ℕ) : LiveSpan w A C (e i+S.span) (e (i+1)) :=
  h.layout.liveAC (h.layout.rest (h.step i) (h.late i))
    ((h.late i).trans (h.layout.firstA (h.step i).start (h.late i)).later.le)
lemma levelAt (i : ℕ) : Level w A C (depth w A (e i+S.span) (e (i+1)))
    (weight e i - S.span) :=
  ⟨_,_,h.visit i,rfl,by have := h.val i; omega⟩
lemma count_val (i : ℕ) :
    countOf w A C S (weight e i) = depth w A (e i+S.span) (e (i+1)) :=
  (h.levelAt i).label h.layout.best.toBestPair
lemma count_pos (i : ℕ) : 0 < countOf w A C S (weight e i) :=
  (h.count_val i).symm ▸ depth_pos (h.visit i)
lemma count_le (i j : ℕ) :
    countOf w A C S (weight e i) ≤ countOf w A C S (weight e j) ↔ weight e i ≤ weight e j := by
  rw [h.count_val,h.count_val,(h.levelAt i).le (h.levelAt j) h.layout.best.toBestPair]
  omega
lemma count_lt (i j : ℕ) :
    countOf w A C S (weight e i) < countOf w A C S (weight e j) ↔ weight e i < weight e j := by
  rw [← not_le,h.count_le,not_le]
lemma count_eq (i j : ℕ) :
    countOf w A C S (weight e i) = countOf w A C S (weight e j) ↔ weight e i = weight e j := by
  rw [le_antisymm_iff,le_antisymm_iff (a:=weight e i),h.count_le,h.count_le]
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows
variable {w : Line} {A C : Marker} {a b c d r s i j t : ℤ} {n k : ℕ}
lemma matchA (u : A.ends w a) (v : A.ends w c) (e : Block w w a c j)
    (l : a ≤ t) (h : t ≤ a+j) (m : A.ends w t) : A.ends w (c+(t-a)) := by
  intro z lo hi
  rw [m _ lo hi,add_assoc c]
  by_cases lt : t-a+z < 0
  · have f := u.same v (t-a+z) (by omega) lt
    rwa [show a+(t-a+z) = t+z by omega] at f
  have f := e (t-a+z) (by omega) (by omega)
  rwa [show a+(t-a+z) = t+z by omega] at f
lemma literal_eq (p : literalStep w a r = literalStep w c s) :
    SameReturn w a r c s := by
  have len : r-a = s-c := congrArg Prod.fst p
  refine ⟨len,?_⟩
  intro i l h
  simpa only [literalStep,ite_eq_left (And.intro l h),ite_eq_left (And.intro l (h.trans_eq len))]
    using congrFun (congrArg Prod.snd p) i
lemma self_step (g : BestPair w A C) (u : Slice w A C a r b) :
    selfList w A C (depth w A a b) 0 = literalStep w a r := by
  have ex : ∃ s, IsStep w A C (depth w A a b) s := ⟨_,a,r,b,u,rfl,rfl⟩
  rw [selfList,Nat.sub_zero,dite_eq_left ex]
  obtain ⟨c,s,d,v,count,eq⟩ := ex.choose_spec
  rw [← eq]
  have same := (depth_eq g.flip v.span u.span).mp count
  have other := (depth_eq g.flip v.piece u.piece).mp
    (by rw [depth_step u,depth_step v] at count; omega)
  have cp := g.chain v.span u.span same.le
  have := g.left.pos
  have := v.internal
  have le : s-c = r-a := by omega
  unfold literalStep
  apply Prod.ext le
  funext i
  dsimp only
  rw [← le]
  split
  · have x := cp (c-d+i) (by omega) (by omega)
    rwa [show d+(c-d+i) = c+i by omega,show b+(c-d+i) = a+i by omega] at x
  rfl
lemma self_next (u : Slice w A C a r b) (i : ℕ) :
    selfList w A C (depth w A a b) (i+1) = selfList w A C (depth w A r b) i := by
  unfold selfList
  rw [depth_step u,show depth w A r b+1-(i+1) = depth w A r b-i by omega]
lemma same_step (g : LivePair w A C) (u : LiveSpan w A C a b) (v : LiveSpan w A C c d)
    (e : Block w w a c j) (past : c+j < d)
    (lt : a < t) (rt : t < b) (le : t ≤ a+j) (hit : A.ends w t) :
    ∃ r s, Slice w A C a r b ∧ Slice w A C c s d ∧
      r-a = s-c ∧ r ≤ t ∧ Block w w r s (j-(r-a)) := by
  obtain ⟨r,x⟩ := g.oftenA.next a
  obtain ⟨s,y⟩ := g.oftenA.next c
  have f := x.first t lt hit
  have l := x.later
  have h := y.first _ (by omega : c < c+(r-a))
    (matchA u.1.fromA v.1.fromA e l.le (by omega) x.hit)
  have q := y.later
  have m := x.first _ (by omega : a < a+(s-c))
    (matchA v.1.fromA u.1.fromA e.flip q.le (by omega) y.hit)
  refine ⟨r,s,⟨u,x,by omega⟩,⟨v,y,by omega⟩,by omega,f,?_⟩
  intro i lo hi
  have z := e (r-a+i) (by omega) (by omega)
  rwa [show a+(r-a+i) = r+i by omega,show c+(r-a+i) = s+i by omega] at z

theorem read_self (g : BestPair w A C) (u : LiveSpan w A C a b) (v : LiveSpan w A C c d)
    (e : Block w w a c j) (past : c+j < d)
    (lt : a ≤ t) (rt : t < b) (le : t ≤ a+j) (hit : A.ends w t) :
    depth w A a b + depth w A (c+(t-a)) d = depth w A c d + depth w A t b ∧
      depth w A a b - depth w A t b < depth w A c d ∧
      ∀ i, i < depth w A a b - depth w A t b →
        selfList w A C (depth w A a b) i = selfList w A C (depth w A c d) i := by
  suffices aux : ∀ n : ℕ, t-a ≤ (n:ℤ) →
      depth w A a b + depth w A (c+(t-a)) d = depth w A c d + depth w A t b ∧
      depth w A a b - depth w A t b < depth w A c d ∧
        ∀ i, i < depth w A a b - depth w A t b →
          selfList w A C (depth w A a b) i = selfList w A C (depth w A c d) i from
    aux (t-a).toNat (by omega)
  intro n
  induction n generalizing a c j with
  | zero =>
    intro hi
    have := depth_pos v
    rw [show a = t by omega]
    rw [sub_self,add_zero]
    exact ⟨by omega,by omega,fun i l => by omega⟩
  | succ n ih =>
    intro hi
    rcases lt.eq_or_lt with rfl|l
    · have := depth_pos v
      rw [sub_self,add_zero]
      exact ⟨by omega,by omega,fun i k => by omega⟩
    obtain ⟨r,s,p,q,eq,bound,copy⟩ := same_step g.toLivePair u v e past l rt le hit
    have := p.next.later
    obtain ⟨balance,short,same⟩ := ih p.piece q.piece copy (by omega) bound (by omega) (by omega)
    have := depth_step p
    have := depth_step q
    rw [show c+(t-a) = s+(t-r) by omega]
    refine ⟨by omega,by omega,?_⟩
    intro i lo
    cases i with
    | zero =>
        rw [self_step g p,self_step g q]
        unfold literalStep
        apply Prod.ext eq
        funext k
        dsimp only
        rw [← eq]
        split
        · exact e k (by omega) (by omega)
        rfl
    | succ i =>
      rw [self_next p,self_next q]
      exact same i (by omega)
end Isolated

namespace CurlingRotation
open CurlingComb

structure ForkList {α : Type*} (f : ℕ → α) (z t w : ℕ) : Prop where
  pos : 0 < t
  middle : t < w
  bigger : w < z
  outer : HasStep f (z-1) (z-t)
  same : Agree f (z-w) (t-1)
  diff : f (t-1) ≠ f (t-1+(z-w))
def FullStep {α : Type*} (f : ℕ → α) (z u : ℕ) : Prop :=
  ∃ p, 0 < p ∧ p ≤ u+1 ∧ Agree f p (z-u-2)
variable {α : Type*} {f : ℕ → α} {z t w u j : ℕ}

theorem ForkList.short (r : ForkList f z t w) : 2*t < z := by
  have := r.pos
  have := r.middle
  have := r.bigger
  have := early r.outer (by omega) r.same (by omega) r.diff
  omega

theorem ForkList.two (r : ForkList f z t w) (s : FullStep f z t) :
    ∀ i, i < z-1 → f i = f (t-1) ∨ f i = f (t-1+(z-w)) := by
  have := r.pos
  have := r.short
  have := r.middle
  have := r.bigger
  have usePeriod (p : ℕ) (pos : 0 < p) (per : HasStep f (z-1) p) (le : p ≤ t+1) :
      ∃ a b, ∀ i, i < z-1 → f i = a ∨ f i = b := by
    rcases near per pos r.same (by omega) (by omega) with all|done
    · have bad := all (t-1)
      rw [wrap_eq per pos _ (by omega),wrap_eq per pos _ (by omega)] at bad
      exact (r.diff bad).elim
    exact done
  obtain ⟨p,pos,le,ag⟩ := s
  obtain ⟨a,b,pair⟩ : ∃ a b, ∀ i, i < z-1 → f i = a ∨ f i = b := by
    rcases near r.outer (by omega) ag (by omega) (by omega) with all|done
    · exact usePeriod p pos
        (aligned r.outer (by omega) (by omega) pos (by omega) all).1 le
    exact done
  intro i l
  have ne := r.diff
  rcases pair (t-1) (by omega) with e|e <;>
    rcases pair (t-1+(z-w)) (by omega) with g|g <;>
    rcases pair i l with k|k <;> grind
end CurlingRotation

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j x : ℤ}
  {e : ℕ → ℤ} {n u v a z b i : ℕ}
lemma self_shift (le : b ≤ z) (i : ℕ) :
    selfList w A C b i = selfList w A C z (i + (z-b)) := by
  unfold selfList
  rw [show z-(i+(z-b)) = b-i by omega]
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma read_return (prefixEq : Block w w (e v) (e n) j)
    (endLt : e n+j < e (n+1)) (lo : e v+S.span ≤ x)
    (hi : x < e (v+1)) (copied : x ≤ e v+j) (hit : A.ends w x) :
    countOf w A C S (weight e v) + depth w A (e n+(x-e v)) (e (n+1)) =
      countOf w A C S (weight e n) + depth w A x (e (v+1)) ∧
    countOf w A C S (weight e v) - depth w A x (e (v+1)) < countOf w A C S (weight e n) ∧
      ∀ i, i < countOf w A C S (weight e v) - depth w A x (e (v+1)) →
        selfList w A C (countOf w A C S (weight e v)) i =
          selfList w A C (countOf w A C S (weight e n)) i := by
  rw [h.count_val,h.count_val]
  rw [show e n+(x-e v) = e n+S.span+(x-(e v+S.span)) by omega]
  refine read_self h.layout.best.toBestPair (h.visit v) (h.visit n) (j:=j-S.span)
    ?_ (by omega) lo hi (by omega) hit
  intro k l r
  have := (h.layout.firstA (h.step v).start (h.late v)).later
  rw [add_assoc,add_assoc]
  exact prefixEq _ (by omega) (by omega)
lemma past_source (d : SplitAt w C e z a n u v j) (hit : A.ends w x)
    (hi : x < e (v+1)) (span : LiveSpan w A C x (e (v+1)))
    (lt : countOf w A C S (weight e u) < depth w A x (e (v+1))) :
    x-A.len < e v+j := by
  by_contra! bad
  have g := h.layout.best.toBestPair
  rw [h.count_val] at lt
  have more := mt (depth_le g.flip span (h.visit u)).mpr (not_le.mpr lt)
  have back := hit.copy d.offset.copy.flip (by omega) hi.le
  have lim := h.layout.limited (h.step u) (h.step v) (h.less d.lt) d.offset
  have side := g.apart _ _ back (h.step u).start
  have := g.left.pos
  have := (h.layout.firstA (h.step u).start (h.late u)).first _ (by omega) back
  omega
lemma key_agree (d : SplitAt w C e z a n u v j) :
    countOf w A C S z - countOf w A C S a - 2 < countOf w A C S (weight e n) ∧
      ∀ i, i < countOf w A C S z - countOf w A C S a - 2 →
        selfList w A C (countOf w A C S z) i =
          selfList w A C (countOf w A C S (weight e n)) i := by
  rw [← d.source,← d.base]
  have pos := h.count_pos n
  by_cases large : countOf w A C S (weight e u) + 2 < countOf w A C S (weight e v)
  · obtain ⟨r,t,base,s,eq⟩ := proper_depth h.layout.best.toLivePair.flip (h.visit v)
      (n:=countOf w A C S (weight e u)+1) (by omega) (by rw [← h.count_val]; omega)
    have late := h.past_source d s.next.hit s.piece.1.later s.piece (by omega)
    have := h.layout.best.left.distance s.span.1.fromA s.next.hit s.next.later
    have rcopy := h.read_return d.fork.common.flip d.fork.bound base
      s.span.1.later (by omega) s.span.1.fromA
    have rcopy := rcopy.2
    rw [depth_step s,eq] at rcopy
    rwa [show countOf w A C S (weight e v) - countOf w A C S (weight e u) - 2 =
      countOf w A C S (weight e v) - (countOf w A C S (weight e u)+1+1) by omega]
  exact ⟨by omega,fun i l => by omega⟩

theorem full_step (d : SplitAt w C e z a n u v j) (lt : weight e n < z) :
    FullStep (selfList w A C (countOf w A C S z))
      (countOf w A C S z) (countOf w A C S a) := by
  obtain ⟨short,same⟩ := h.key_agree d
  have less : countOf w A C S (weight e n) < countOf w A C S z := by
    rw [← d.base,h.count_lt,d.base]
    exact lt
  refine ⟨countOf w A C S z-countOf w A C S (weight e n),by omega,by omega,?_⟩
  intro i l
  exact (same i l).trans (self_shift less.le i)

theorem key_step (d : Key w C e B z a b) (lt : b < z) :
    FullStep (selfList w A C (countOf w A C S z))
      (countOf w A C S z) (countOf w A C S a) := by
  obtain ⟨n,g,rfl⟩ := d
  obtain ⟨u,v,j,r⟩ := h.keyHit g
  exact h.full_step r lt
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j k x y : ℤ}
  {e : ℕ → ℤ} {n u v a z b i : ℕ}

structure LastOn (w : Line) (A C : Marker) (S : Row) (e : ℕ → ℤ) (v : ℕ) (x : ℤ) : Prop where
  start : e v+S.span ≤ x
  fine : x < e (v+1)
  hit : A.ends w x
  last : ∀ t, x < t → A.ends w t → e (v+1) ≤ t
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma last_on (v : ℕ) : ∃ x, LastOn w A C S e v x := by
  obtain ⟨x,l,r,m,t⟩ := h.layout.lastA (h.step v) (h.late v)
  exact ⟨x,l,r,m,t⟩
lemma one_left (s : LastOn w A C S e v x) : depth w A x (e (v+1)) = 1 := by
  have span := span_inside (h.visit v) s.start s.fine s.hit
  exact depth_one (show Direct w A C x (e (v+1)) from
    ⟨⟨span.1,fun t l r hit => r.not_ge (s.last _ l hit)⟩,span.2⟩) h.layout.best.toEndPair.flip
lemma last_before (s : LastOn w A C S e v x) (late : e (v+1)-C.len ≤ e v+j) :
    x ≤ e v+j := by
  have := h.layout.best.apart _ _ s.hit (h.step v).hit
  have := s.fine
  have := h.layout.best.left.pos
  omega

theorem read_edge (s : LastOn w A C S e v x) (pre : Block w w (e v) (e n) j)
    (past : e n+j < e (n+1)) (bound : e v+j < e (v+1))
    (edge : x ≤ e v+j) (lt : weight e v < weight e n) :
    (∀ i, i < countOf w A C S (weight e v)-1 →
        selfList w A C (countOf w A C S (weight e v)) i =
        selfList w A C (countOf w A C S (weight e n)) i) ∧
    ∃ r, e n+j < r ∧
      selfList w A C (countOf w A C S (weight e n)) (countOf w A C S (weight e v)-1) =
      literalStep w (e n+(x-e v)) r := by
  obtain ⟨bal,_,cp⟩ := h.read_return pre past s.start s.fine edge s.hit
  rw [h.one_left s] at bal cp
  have inc := (h.count_lt v n).mpr lt
  have len := (h.layout.firstA (h.step v).start (h.late v)).room h.layout.best.toEndPair.flip
  have lo := s.start
  have atN := s.hit.copy pre.tail (by omega) edge
  rw [show e n+j-(e v+j-x) = e n+(x-e v) by omega] at atN
  have span := span_inside (h.visit n) (by omega) (by omega) atN
  obtain ⟨r,q⟩ := split_depth h.layout.best.toLivePair.flip span (by omega)
  refine ⟨cp,r,?_,?_⟩
  · by_contra! bad
    have := q.next.later
    have back := q.next.hit.copy pre.tail.flip (by omega) bad
    have := s.last _ (by omega) back
    omega
  have eq := self_step h.layout.best.toBestPair q
  have := h.count_pos v
  unfold selfList at eq ⊢
  rw [Nat.sub_zero] at eq
  rwa [show countOf w A C S (weight e n) - (countOf w A C S (weight e v)-1) =
    depth w A (e n+(x-e v)) (e (n+1)) by omega]
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f : ℤ}
  {e : ℕ → ℤ} {n q v i : ℕ}

structure SharedEnd (w : Line) (A C : Marker) (S : Row) (e : ℕ → ℤ) (v n i : ℕ)
    (j : ℤ) : Prop where
  late : ∃ x, LastOn w A C S e v x ∧ x ≤ e v+j
  bound : e v+j < e (v+1)
  one : Block w w (e v) (e n) j
  two : Block w w (e v) (e i) j
  pre : e n+j < e (n+1)
  post : e i+j < e (i+1)
  diff : w (e n+j) ≠ w (e i+j)
noncomputable def TripFork (w : Line) (A C : Marker) (S : Row) (z t y : ℕ) : Prop :=
  ForkList (selfList w A C (countOf w A C S z))
    (countOf w A C S z) (countOf w A C S t) (countOf w A C S y)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma clipped (u : F3Trace.Window w C e n j p s f B q 1)
    (r : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j) :
    SharedEnd w A C S e (n-q) n i j := by
  obtain ⟨x,t⟩ := h.last_on (n-q)
  have cut := (u.clip.resolve_left (by omega)).2
  have := u.back
  have := u.next
  have hi := h.last_before t (j:=s) (by omega)
  have gap := u.pay.shift
  have e1 : Block w w (e (n-q)) (e n) j := fun k l b => u.fork.common.flip k l (by omega)
  have early : x ≤ e (n-q)+j := by
    by_contra! bad
    have eq := u.fork.common.flip (x-1-e (n-q)) (by have := r.nn; omega) (by omega)
    rw [show e (n-q)+(x-1-e (n-q)) = x-1 by omega,t.hit.low h.layout.best.left] at eq
    exact u.pay.gap _ (by omega) (by omega) eq.symm
  exact ⟨⟨x,t,early⟩,by have := u.fork.before; omega,e1,
    fun k l b => (e1 k l b).trans (r.common k l b),r.bound,r.before,by rw [r.high,r.low]; decide⟩

theorem share_fork (u : SharedEnd w A C S e v n i j)
    (mid : weight e v < weight e n) (big : weight e n < weight e i) :
    TripFork w A C S (weight e i) (weight e v) (weight e n) := by
  obtain ⟨x,t,l⟩ := u.late
  obtain ⟨a,r,hr,eqr⟩ := h.read_edge t u.one u.pre u.bound l mid
  obtain ⟨b,d,hd,eqd⟩ := h.read_edge t u.two u.post u.bound l (mid.trans big)
  have sm := (h.count_lt v n).mpr mid
  have lg := (h.count_lt n i).mpr big
  have pos := h.count_pos v
  refine ⟨pos,sm,lg,?_,?_,?_⟩
  · intro k lo
    exact (b k (by omega)).symm.trans (self_shift (sm.trans lg).le k)
  · intro k lo
    exact (b k lo).symm.trans ((a k lo).trans (self_shift lg.le k))
  intro bad
  rw [← self_shift lg.le,eqr,eqd] at bad
  have same := (literal_eq bad).2 (e v+j-x) (by omega) (by omega)
  rw [show e i+(x-e v)+(e v+j-x) = e i+j by omega,
    show e n+(x-e v)+(e v+j-x) = e n+j by omega] at same
  exact u.diff same.symm

theorem clipped_fork (u : F3Trace.Window w C e n j p s f B q 1)
    (r : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (lt : weight e n < weight e i) :
    TripFork w A C S (weight e i) (weight e (n-q)) (weight e n) :=
  h.share_fork (h.clipped u r) (h.higher u) lt
end Stream
end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f j' p' s' f' : ℤ}
variable {e : ℕ → ℤ} {a b i k n q q' r t u x y z : ℕ}
def slotIndex (n q r : ℕ) := if r = 0 then n - 3 * q else second n q
def Via (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) (j : ℤ) :=
  ∃ p s f q, F3Trace.Window w C e n j p s f B q k ∧
    weight e (n - q) = t ∧ weight e (slotIndex n q k) = a

def ViaSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) (j : ℤ) : Prop :=
  ∃ p s f q, F3Trace.WindowSpec w C e n j p s f B q k ∧
    weight e (n - q) = t ∧ weight e (slotIndex n q k) = a

lemma Via.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) (j : ℤ) :
    Via w C e B k t a n j ↔ ViaSpec w C e B k t a n j := by
  unfold Via ViaSpec
  simp only [← F3Trace.Window.iff_spec]

structure SelectAt (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) : Prop where
  hit : ∃ j, Via w C e B k t a n j
  unique : ∀ i j, ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j →
    price w C e B t ≤ price w C e B (weight e i) → Via w C e B k t a n j

def SelectAtSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) : Prop :=
  (∃ j, ViaSpec w C e B k t a n j) ∧
  (∀ i j, ForkAtSpec w C (e n) (e (n + 1)) (e i) (e (i + 1)) j →
    costOf w C e B t ≤ costOf w C e B (weight e i) → ViaSpec w C e B k t a n j)

lemma SelectAt.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a n : ℕ) :
    SelectAt w C e B k t a n ↔ SelectAtSpec w C e B k t a n := by
  unfold SelectAtSpec
  simp only [← Via.iff_spec, ← ForkAt.iff_spec, ← costOf_eq]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h1,h2⟩,
    fun ⟨h1,h2⟩ => ⟨h1,h2⟩⟩

def Selection (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a y : ℕ) :=
  ∃ n, SelectAt w C e B k t a n ∧ weight e n = y

def SelectionSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a y : ℕ) : Prop :=
  ∃ n, SelectAtSpec w C e B k t a n ∧ weight e n = y

lemma Selection.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B : ℤ) (k t a y : ℕ) :
    Selection w C e B k t a y ↔ SelectionSpec w C e B k t a y := by
  unfold Selection SelectionSpec
  simp only [← SelectAt.iff_spec]

end Isolated

namespace Isolated
open Alternating F1Rows CurlingComb F3Trace
variable {w : Line} {A C : Marker} {a b c d B M L : ℤ} {e : ℕ → ℤ} {R S : Row}
lemma literal_code : literalStep w a b = literalStep w c d ↔ SameReturn w a b c d := by
  refine ⟨literal_eq,?_⟩
  rintro ⟨len,cp⟩
  unfold literalStep
  apply Prod.ext len
  funext i
  dsimp only
  rw [← len]
  split
  · exact cp i (by omega) (by omega)
  rfl
lemma from_first (g : BestPair w A C) (hit : A.ends w a) :
    ∃ f, f 0 = a ∧ Coding w A f (fun i => literalStep w (f i) (f (i+1))) := by
  choose r hr using fun t => g.oftenA.next t
  let f : ℕ → ℤ := Nat.rec a (fun _ t => r t)
  have next (i : ℕ) : NextEnd w A (f i) (f (i+1)) := hr _
  refine ⟨f,rfl,⟨?_⟩,g.left,fun _ _ => literal_code⟩
  intro i
  refine ⟨next i,?_⟩
  cases i with
  | zero => exact hit
  | succ i => exact (next i).hit
lemma spell (g : BestPair w A C) (v : LiveSpan w A C (e 0) b)
    (r : Trace w A e) (i : ℕ) (lt : i < depth w A (e 0) b-1) :
    selfList w A C (depth w A (e 0) b) i = literalStep w (e i) (e (i+1)) := by
  have aux (j : ℕ) (hj : j < depth w A (e 0) b) :
      LiveSpan w A C (e j) b ∧ depth w A (e j) b = depth w A (e 0) b-j := by
    induction j with
    | zero => exact ⟨v,rfl⟩
    | succ j ih =>
      obtain ⟨s,dep⟩ := ih (by omega)
      obtain ⟨x,q⟩ := split_depth g.toLivePair.flip s (by omega)
      have eq := q.next.unique (r.step j).toNextEnd
      subst x
      exact ⟨q.piece,by have := depth_step q; omega⟩
  obtain ⟨p,dep⟩ := aux i (by omega)
  have q : Slice w A C (e i) (e (i+1)) b :=
    ⟨p,(r.step i).toNextEnd,(aux (i+1) (by omega)).1.1.later⟩
  have eq := self_step g q
  unfold selfList at eq ⊢
  rwa [Nat.sub_zero,dep] at eq
end Isolated

namespace Isolated
open Alternating F1Rows CurlingComb
variable {w : Line} {A C : Marker} {a b c d r t x y j : ℤ}
  {B M L : ℤ} {e : ℕ → ℤ} {R S : Row} {i n : ℕ}
lemma join_block (p : Block w w a c (r-a)) (eq : r-a = t-c)
    (q : Block w w r t (x-r)) : Block w w a c (x-a) := by
  intro k l h
  by_cases lt : k < r-a
  · exact p k l lt
  have z := q (a+k-r) (by omega) (by omega)
  rwa [show r+(a+k-r) = a+k by omega,show t+(a+k-r) = c+k by omega] at z
lemma direct_literal (g : BestPair w A C) (p : Direct w A C a b) (q : Direct w A C c d) :
    literalStep w a b = literalStep w c d := by
  have eq := p.unique g q
  have cp := g.chain p.span q.span eq.le
  have := g.left.pos
  apply literal_code.mpr
  refine ⟨eq,?_⟩
  intro k lo hi
  have h := cp (a+k-b) (by omega) (by omega)
  rwa [show b+(a+k-b) = a+k by omega,show d+(a+k-b) = c+k by omega] at h

theorem read_back {a c : ℤ} (g : BestPair w A C) (u : LiveSpan w A C a b) (v : LiveSpan w A C c d)
    (lt : depth w A a b < depth w A c d)
    (cp : ∀ i, i < depth w A a b-1 →
      selfList w A C (depth w A a b) i = selfList w A C (depth w A c d) i) :
    ∃ x y t, Direct w A C x b ∧ Slice w A C y t d ∧ a ≤ x ∧ x-a = y-c ∧
      Block w w a c (x-a) ∧ selfList w A C (depth w A c d) (depth w A a b-1) =
        literalStep w y t := by
  by_cases long : 2 ≤ depth w A a b
  · obtain ⟨r,p⟩ := split_depth g.toLivePair.flip u long
    obtain ⟨s,q⟩ := split_depth g.toLivePair.flip v (long.trans lt.le)
    have step := cp 0 (by omega)
    rw [self_step g p,self_step g q] at step
    obtain ⟨le,pre⟩ := literal_eq step
    have dep := depth_step p
    have dep' := depth_step q
    have nxt : ∀ i, i < depth w A r b-1 →
        selfList w A C (depth w A r b) i = selfList w A C (depth w A s d) i := by
      intro i hi
      rw [← self_next p,← self_next q]
      exact cp _ (by omega)
    obtain ⟨x,y,t,f,z,lo,eq,both,finalEq⟩ := read_back g p.piece q.piece (by omega) nxt
    have := p.next.later
    refine ⟨x,y,t,f,z,by omega,by omega,join_block pre le both,?_⟩
    rwa [show depth w A a b-1 = depth w A r b-1+1 by omega,self_next q]
  have := depth_pos u
  obtain ⟨t,p⟩ := split_depth g.toLivePair.flip v (by omega)
  refine ⟨a,c,t,⟨⟨u.1,?_⟩,u.2⟩,p,le_rfl,by omega,fun k l h => by omega,?_⟩
  · intro i lo hi hit
    obtain ⟨r,first⟩ := g.oftenA.next a
    have q : Slice w A C a r b := ⟨u,first,(first.first _ lo hit).trans_lt hi⟩
    have := depth_step q
    have := depth_pos q.piece
    omega
  rw [show depth w A a b-1 = 0 by omega,self_step g p]
termination_by depth w A a b
decreasing_by omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma back_edge (lt : weight e i < weight e n)
    (per : HasStep (selfList w A C (countOf w A C S (weight e n)))
      (countOf w A C S (weight e n)-1)
      (countOf w A C S (weight e n)-countOf w A C S (weight e i))) :
    ∃ x y t, LastOn w A C S e i x ∧ Direct w A C x (e (i+1)) ∧
      Slice w A C y t (e (n+1)) ∧ x-e i = y-e n ∧
      Block w w (e i) (e n) (x-e i) ∧
      selfList w A C (countOf w A C S (weight e n)) (countOf w A C S (weight e i)-1) =
        literalStep w y t := by
  have small := (h.count_lt i n).mpr lt
  have pre : ∀ k, k < countOf w A C S (weight e i)-1 →
      selfList w A C (countOf w A C S (weight e i)) k =
        selfList w A C (countOf w A C S (weight e n)) k := by
    intro k l
    exact (self_shift small.le k).trans (per k (by omega)).symm
  rw [h.count_val,h.count_val] at small pre ⊢
  obtain ⟨x,y,t,f,z,lo,eq,both,finalEq⟩ :=
    read_back h.layout.best.toBestPair (h.visit i) (h.visit n) small pre
  have start := h.layout.firstText (h.step i).start (h.step n).start (h.late i) (h.late n)
  refine ⟨x,y,t,⟨lo,f.later,f.fromA,?_⟩,f,z,by omega,?_,finalEq⟩
  · intro a l hit
    exact le_of_not_gt fun r => f.empty _ l r hit
  exact join_block (r:=e i+S.span) (t:=e n+S.span)
    (by rwa [add_sub_cancel_left]) (by omega) both
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingComb
variable {w : Line} {A C : Marker} {B M L j l r : ℤ}
  {e : ℕ → ℤ} {R S : Row} {i n a b : ℕ} {X Y : ℤ × Line}
def StepDiff (X Y : ℤ × Line) (l r : ℤ) : Prop :=
  ∃ j, 0 ≤ j ∧ j < X.1 ∧ j < Y.1 ∧ X.2 j = l ∧ Y.2 j = r ∧
    ∀ u, 0 ≤ u → u < j → X.2 u = Y.2 u
lemma literal_diff {a b c d : ℤ} (nn : 0 ≤ j) (lo : a+j < b) (hi : c+j < d)
    (low : w (a+j) = l) (high : w (c+j) = r) (pre : Block w w a c j) :
    StepDiff (literalStep w a b) (literalStep w c d) l r := by
  unfold literalStep StepDiff
  dsimp only
  refine ⟨j,nn,by omega,by omega,?_,?_,?_⟩
  · rwa [ite_eq_left (by omega)]
  · rwa [ite_eq_left (by omega)]
  intro u hu eu
  rw [ite_eq_left (by omega),ite_eq_left (by omega),pre _ hu eu]
def InitialList (w : Line) (A C : Marker) (S : Row) (a b : ℕ) : Prop :=
  HasStep (selfList w A C (countOf w A C S b))
    (countOf w A C S b-1) (countOf w A C S b-countOf w A C S a)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma split_end (lt : weight e i < weight e n) (per : InitialList w A C S (weight e i) (weight e n))
    (nn : 0 ≤ j) (stop : e i+j < e (i+1)) (common : Block w w (e i) (e n) j)
    (lo : w (e i+j) = l) (hi : w (e n+j) = r) (ne : l ≠ r) :
    ∃ x, Direct w A C x (e (i+1)) ∧ x ≤ e i+j ∧
      StepDiff (literalStep w x (e (i+1)))
        (selfList w A C (countOf w A C S (weight e n)) (countOf w A C S (weight e i)-1)) l r := by
  obtain ⟨x,y,t,u,d,q,eq,cp,step⟩ := h.back_edge lt per
  have before : x ≤ e i+j := by
    by_contra! bad
    have := cp j nn (by omega)
    exact ne (lo.symm.trans (this.trans hi))
  have past : e n+j < t := by
    by_contra! bad
    have len := (h.layout.firstA (h.step i).start (h.late i)).room h.layout.best.toEndPair.flip
    have := u.start
    have := q.next.later
    have back := q.next.hit.copy common.tail.flip (by omega) bad
    have := u.last _ (by omega) back
    omega
  refine ⟨x,d,before,?_⟩
  rw [step]
  refine literal_diff (j:=e i+j-x) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · rwa [show x+(e i+j-x) = e i+j by omega]
  · rwa [show y+(e i+j-x) = e n+j by omega]
  intro k kl kr
  have := (h.layout.firstA (h.step i).start (h.late i)).later
  have := u.start
  have lit := common (x-e i+k) (by omega) (by omega)
  rwa [show e i+(x-e i+k) = x+k by omega,show e n+(x-e i+k) = y+k by omega] at lit
lemma terminal_initial (lt : weight e i < weight e n) (fork : ForkAt w C
    (e n) (e (n+1)) (e i) (e (i+1)) j) (late : e (i+1)-C.len ≤ e i+j) :
    InitialList w A C S (weight e i) (weight e n) := by
  obtain ⟨x,t⟩ := h.last_on i
  have cp := (h.read_edge t fork.common.flip fork.bound fork.before (h.last_before t late) lt).1
  have := (h.count_lt _ _).mpr lt
  intro k l
  exact (cp k (by omega)).symm.trans (self_shift this.le k)
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingComb CurlingRotation
variable {w : Line} {A C : Marker} {B M L j p s f : ℤ} {e : ℕ → ℤ}
  {R S : Row} {i n q u v a z m y : ℕ}

structure RiseAt (w : Line) (A C : Marker) (S : Row) (z m : ℕ) : Prop where
  pos : 0 < countOf w A C S z
  lt : countOf w A C S z < countOf w A C S m
  per : InitialList w A C S z m
  sign : ∃ x b, Direct w A C x b ∧
    StepDiff (literalStep w x b)
      (selfList w A C (countOf w A C S m) (countOf w A C S z-1)) 2 3
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma rise_at (lt : weight e i < weight e n)
    (g : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) j)
    (late : e (i+1)-C.len ≤ e i+j) :
    RiseAt w A C S (weight e i) (weight e n) := by
  have per := h.terminal_initial lt g late
  obtain ⟨x,d,_,l⟩ := h.split_end lt per g.nn g.before g.common.flip g.low g.high (by decide)
  exact ⟨h.count_pos i,(h.count_lt _ _).mpr lt,per,x,_,d,l⟩
lemma rise_partial (d : F3Trace.Window w C e n j p s f B q 1) :
    RiseAt w A C S (weight e (n-q)) (weight e n) := by
  have := d.back
  have := d.next
  have := (d.clip.resolve_left (by omega)).2
  exact h.rise_at (h.higher d) d.fork (by omega)
lemma rise_pay (d : FirstPay w C e B z z m) : RiseAt w A C S z m := by
  obtain ⟨_,_,_,_,_,v,rfl,rfl,_⟩ := d.pay
  exact h.rise_partial v
end Stream
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
variable {e : ℕ → ℤ} {x : ℕ → ℕ} {a b i k m n p t v y z : ℕ}

structure FirstRise (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop where
  row : BaseRow w C e B M z m
  pay : FirstPay w C e B z z v
  pick : Selection w C e B 1 z z v
  lt : z < v
  le : v ≤ m

def FirstRiseSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) : Prop :=
  (BaseRowSpec w C e B M z m) ∧
  (FirstPaySpec w C e B z z v) ∧
  (SelectionSpec w C e B 1 z z v) ∧
  (z < v) ∧
  (v ≤ m)

lemma FirstRise.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ) (z v m : ℕ) :
    FirstRise w C e B M z v m ↔ FirstRiseSpec w C e B M z v m := by
  unfold FirstRiseSpec
  simp only [← BaseRow.iff_spec, ← FirstPay.iff_spec, ← Selection.iff_spec]
  exact ⟨fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩,
    fun ⟨h1,h2,h3,h4,h5⟩ => ⟨h1,h2,h3,h4,h5⟩⟩

end Isolated

namespace Isolated
variable {w : Line} {A C : Marker} {R S : Row} {B M L j p s f j' : ℤ}
variable {e : ℕ → ℤ} {a b c i k m n q r t u v y z : ℕ}
def LateSplit (w : Line) (C : Marker) (e : ℕ → ℤ) (a b : ℕ) :=
  ∃ i n j, weight e i = a ∧ weight e n = b ∧
    ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j ∧ e (i + 1) < e i + j + C.len
lemma LateSplit.ofWindow (d : F3Trace.Window w C e n j p s f B q 1) :
    LateSplit w C e (weight e (n - q)) (weight e n) := by
  have := d.back
  have := d.next
  have := (d.clip.resolve_left (by omega)).2
  exact ⟨_,_,s,rfl,rfl,d.fork,by omega⟩
lemma Selection.late (d : Selection w C e B 1 a b y) : LateSplit w C e a y := by
  obtain ⟨i,g,rfl⟩ := d
  obtain ⟨_,_,_,_,_,win,rfl,_⟩ := g.hit
  exact LateSplit.ofWindow win
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma lateAt (l : LateSplit w C e (weight e i) (weight e n))
    (g : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j) :
    e (i + 1) < e i + j + C.len := by
  obtain ⟨b,a,_,hb,ha,d,lt⟩ := l
  have eq := F3Trace.forkUnique (h.moveFork d ha hb) g
  have := ((h.literal _ _).mpr hb).1
  omega
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L t u j : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b : ℕ}

/- Restricting the labels above the first rise -/

def letters (w : Line) (f : ℕ → ℤ) (i : ℕ) : ℤ × Line :=
  literalStep w (f i) (f (i+1))

structure ATape (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e f : ℕ → ℤ) : Prop extends Stream w A C R S B M L e where
  trace : Trace w A f
  first : f 0 = e 0+S.span
def InsideC (w : Line) (C : Marker) (f : ℕ → ℤ) (i : ℕ) (t : ℤ) : Prop :=
  f i < t ∧ t < f (i+1) ∧ C.ends w t

theorem Stream.tape (h : Stream w A C R S B M L e) :
    ∃ f, ATape w A C R S B M L e f := by
  obtain ⟨f,l,r⟩ := from_first h.layout.best.toBestPair (h.visit 0).1.fromA
  exact ⟨f,h,r.toTrace,l⟩
lemma index_of {X : Marker} (h : Trace w X f) (hit : X.ends w t) (lt : f 0 ≤ t) :
    ∃ i, f i = t := by
  obtain ⟨k,r⟩ := h.beyond t
  obtain ⟨i,_,p⟩ := h.cover hit lt r
  exact ⟨i,p⟩
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma lateA (i : ℕ) : L ≤ f i := by
  have := (h.layout.firstA (h.step 0).start (h.late 0)).later
  exact le_trans (by have := h.first; have := h.late 0; omega : L ≤ f 0)
    (h.trace.strict.monotone (Nat.zero_le i))
lemma codingA : Coding w A f (letters w f) :=
  ⟨h.trace,h.layout.best.left,fun _ _ => literal_code⟩
lemma availableA : ∃ N, Offers w A f B N :=
  h.trace.offers h.layout.actual h.layout.best.left (h.layout.start.trans (h.lateA 0))
lemma cross_pos (x : InsideC w C f i t) : f (i+1) = t+S.span := by
  have n := h.layout.firstA x.2.2 ((h.lateA i).trans x.1.le)
  exact ((h.trace.step i).toNextEnd.middle x.1.le x.2.1).unique n.toNextEnd
lemma cross_left (x : InsideC w C f i t) : Direct w A C (f i) t := by
  have d : UntilEnd w A C (f i) t := by
    refine ⟨⟨x.1,x.2.2,?_⟩,(h.trace.step i).start⟩
    intro u l atU
    by_contra! bad
    have := h.cross_pos x
    have := h.cross_pos (show InsideC w C f i u from ⟨l,bad.trans x.2.1,atU⟩)
    omega
  refine ⟨⟨d,?_⟩,(h.layout.liveAC d (h.lateA i)).2⟩
  intro y lo hi hit
  exact (hi.trans x.2.1).not_ge ((h.trace.step i).first _ lo hit)
lemma cross_same (x : InsideC w C f i t) (y : InsideC w C f k u) :
    letters w f i = letters w f k := by
  obtain ⟨le,cp⟩ := literal_eq
    (direct_literal h.layout.best.toBestPair (h.cross_left x) (h.cross_left y))
  have := h.cross_pos x
  have := h.cross_pos y
  have tail := h.layout.firstText x.2.2 y.2.2
    ((h.lateA i).trans x.1.le) ((h.lateA k).trans y.1.le)
  exact literal_code.mpr ⟨by omega,join_block cp le (by rwa [show f (i+1)-t = S.span by omega])⟩
lemma cross_copy (x : InsideC w C f i t) (eq : letters w f i = letters w f k) :
    ∃ u, InsideC w C f k u ∧ u-f k = t-f i := by
  obtain ⟨len,p⟩ := literal_eq eq
  have := (h.cross_left x).toUntilEnd.room h.layout.best.toEndPair
  have := x.1
  have := x.2.1
  have atU := x.2.2.copy p.tail (by omega) (by omega)
  exact ⟨_,⟨by omega,by omega,atU⟩,by omega⟩
lemma cross_index (x : InsideC w C f i t) : ∃ k, e k = t := by
  have := h.first
  have := h.trace.strict.monotone (Nat.zero_le i)
  have := (h.layout.firstA (h.step 0).start (h.late 0)).later
  have := x.1
  exact index_of h.coding.toTrace x.2.2 (by omega)
lemma enter (hk : 0 < k) : ∃ i, InsideC w C f i (e k) := by
  have hi := h.inc.monotone (show 1 ≤ k by omega)
  have := h.first
  have lo := (h.visit 0).1.later
  obtain ⟨x,l,r,m,last⟩ := h.layout.lastA (h.step (k-1)) (h.late _)
  rw [show k-1+1 = k by omega] at r last
  have := h.inc.monotone (Nat.zero_le (k-1))
  obtain ⟨i,eq⟩ := index_of h.trace m (by omega)
  subst x
  refine ⟨i,r,?_,(h.step k).start⟩
  have := last _ (h.trace.step i).later (h.trace.step i).hit
  have := h.layout.best.apart _ _ (h.trace.step i).hit (h.step k).start
  have := h.layout.best.left.pos
  have := h.layout.best.right.pos
  omega
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L t u : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b g : ℕ}

structure Passage (w : Line) (A C : Marker) (e f : ℕ → ℤ) (k a g : ℕ) : Prop where
  pos : 0 < g
  start : InsideC w C f a (e k)
  stop : InsideC w C f (a+g) (e (k+1))
  self : ∀ i, i < g-1 → letters w f (a+1+i) = selfList w A C g i
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma between (x : InsideC w C f a (e k)) (y : InsideC w C f b (e (k+1))) :
    a < b ∧ ∀ i, a < i → i ≤ b → LiveSpan w A C (f i) (e (k+1)) := by
  have v := h.visit k
  rw [← h.cross_pos x] at v
  have lt : a < b := by
    have := h.cross_pos x
    have := h.cross_pos y
    have := (h.step k).later
    exact Nat.lt_of_succ_lt_succ (h.trace.strict.lt_iff_lt.mp (by omega : f (a+1) < f (b+1)))
  exact ⟨lt,fun i lo hi => span_inside v (h.trace.strict.monotone lo)
    ((h.trace.strict.monotone hi).trans_lt y.1) (h.trace.step i).start⟩
lemma ends_left (x : InsideC w C f a (e k)) (y : InsideC w C f b (e (k+1)))
    (lo : a < i) (hi : i ≤ b) : depth w A (f i) (e (k+1)) = b+1-i := by
  have run := h.between x y
  suffices ∀ n : ℕ, b-i ≤ n → depth w A (f i) (e (k+1)) = b+1-i from this _ le_rfl
  intro n
  induction n generalizing i with
  | zero =>
    intro le
    rw [show i = b by omega,depth_one (h.cross_left y) h.layout.best.toEndPair.flip]
    omega
  | succ n ih =>
    intro le
    rcases hi.eq_or_lt with eq|lt
    · rw [eq,depth_one (h.cross_left y) h.layout.best.toEndPair.flip]
      omega
    have s : Slice w A C (f i) (f (i+1)) (e (k+1)) :=
      ⟨run.2 _ lo hi,(h.trace.step i).toNextEnd,(run.2 _ (by omega : a < i+1) lt).1.later⟩
    rw [depth_step s,ih (by omega) (by omega) (by omega)]
    omega
lemma passage (x : InsideC w C f a (e k)) :
    Passage w A C e f k a (countOf w A C S (weight e k)) := by
  obtain ⟨b,y⟩ := h.enter (k:=k+1) (by omega)
  obtain ⟨lt,q⟩ := h.between x y
  have eq : countOf w A C S (weight e k) = depth w A (f (a+1)) (e (k+1)) := by
    rw [h.count_val,h.cross_pos x]
  refine ⟨h.count_pos _,x,?_,?_⟩
  · rwa [eq,h.ends_left x y (by omega) lt,show a+(b+1-(a+1)) = b by omega]
  intro i hi
  rw [eq] at hi ⊢
  have r : Trace w A (fun i => f (a+1+i)) := ⟨fun j => h.trace.step (a+1+j)⟩
  exact (spell h.layout.best.toBestPair (q (a+1) (by omega) lt) r i hi).symm
lemma within (x : Passage w A C e f k a g) (l : a < i) (r : i < a+g) :
    e k < f i ∧ f (i+1) < e (k+1) := by
  have lo := h.trace.strict.monotone (show a+1 ≤ i by omega)
  have hi := h.trace.strict.monotone (show i+1 ≤ a+g by omega)
  exact ⟨x.start.2.1.trans_le lo,hi.trans_lt x.stop.1⟩
lemma middle (x : Passage w A C e f k a g) (l : a < i) (r : i < a+g) :
    letters w f i ≠ letters w f a := by
  intro eq
  obtain ⟨z,hit,_⟩ := h.cross_copy x.start eq.symm
  obtain ⟨lo,hi⟩ := h.within x l r
  exact (hit.2.1.trans hi).not_ge ((h.step k).first _ (lo.trans hit.1) hit.2.2)
lemma passage_late (N : ℕ) : ∃ J, ∀ k, J ≤ k → ∃ a, N ≤ a ∧ InsideC w C f a (e k) := by
  obtain ⟨j,hi⟩ := h.coding.toTrace.beyond (f N)
  refine ⟨j+1,?_⟩
  intro k l
  obtain ⟨a,hit⟩ := h.enter (k:=k) (by omega)
  have lt := h.trace.strict.lt_iff_lt.mp
    ((hi.trans (h.inc.monotone (by omega : j ≤ k))).trans_lt hit.2.1)
  exact ⟨a,by omega,hit⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L j s : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b g x y : ℕ}
def digitLess (u v : ℤ × Line) := StepDiff u v 2 3
lemma digit_fork {p q r t : ℤ} (lo : ReturnTo w A p q) (hi : ReturnTo w A r t)
    (less : digitLess (literalStep w p q) (literalStep w r t)) :
    ∃ j, ForkAt w A r t p q j := by
  obtain ⟨j,nn,u,v,l,h,cp⟩ := less
  change j < q-p at u
  change j < t-r at v
  refine ⟨j,hi,lo,nn,by omega,by omega,?_,?_,?_⟩
  · intro z pz lz
    have e := (cp z pz lz).symm
    unfold literalStep at e
    dsimp only at e
    rwa [ite_eq_left (by omega),ite_eq_left (by omega)] at e
  · simpa only [literalStep,ite_eq_left (And.intro nn v)] using h
  simpa only [literalStep,ite_eq_left (And.intro nn u)] using l
lemma less_digits {p q r t : ℤ} (u : ForkAt w A p q r t j) :
    digitLess (literalStep w r t) (literalStep w p q) :=
  literal_diff u.nn u.before u.bound u.low u.high u.common.flip
lemma digit_ne {X Y : ℤ × Line} (h : digitLess X Y) : X ≠ Y := by
  obtain ⟨j,_,_,_,l,r,_⟩ := h
  intro eq
  subst Y
  omega
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma cannot_copy (x : InsideC w C f i s) (pre : Block w w (f i) (f k) j)
    (bound : f k+j < f (k+1)) (ne : letters w f i ≠ letters w f k) :
    f i+j < s := by
  by_contra! bad
  have := (h.cross_left x).toUntilEnd.room h.layout.best.toEndPair
  have := x.1
  have cp := x.2.2.copy pre.tail (by omega) bad
  exact ne (h.cross_same x (show InsideC w C f k _ from ⟨by omega,by omega,cp⟩))
lemma stop_before (x : Passage w A C e f k a g)
    (l : a < i) (r : i ≤ a+g)
    (pre : Block w w (f i) (f n) j) (bound : f n+j < f (n+1))
    (fit : f i+j < f (i+1)) (ne : letters w f i ≠ letters w f n) :
    f i+j < e (k+1) := by
  rcases r.eq_or_lt with rfl|lt
  · exact h.cannot_copy x.stop pre bound ne
  exact fit.trans (h.within x l lt).2
lemma no_partial_switch {u t : ℤ} {q : ℕ} (d : F3Trace.Window w A f n j t s u B q 1)
    (x : InsideC w C f (n-q) (e k)) : False := by
  have le := (h.layout.firstA (h.step k).start (h.late k)).room h.layout.best.toEndPair.flip
  have pos := h.cross_pos x
  have short := h.cannot_copy x d.fork.common.flip d.fork.bound
    (digit_ne (show digitLess (letters w f (n-q)) (letters w f n) from less_digits d.fork))
  have := d.back
  have := d.next
  have := (d.clip.resolve_left (by omega)).2
  omega
lemma write_same (size : ℕ)
    (eq : ∀ r, r < size → letters w f (a+r) = letters w f (b+r)) :
    SameReturn w (f a) (f (a+size)) (f b) (f (b+size)) := by
  induction size with
  | zero =>
    simp only [Nat.add_zero]
    exact ⟨by omega,fun i l h => by omega⟩
  | succ n ih =>
    obtain ⟨len,pre⟩ := ih (fun r l => eq r (by omega))
    obtain ⟨last,tail⟩ := (h.codingA.code _ _).mp (eq n (by omega))
    rw [show a+n.succ = a+n+1 by omega,show b+n.succ = b+n+1 by omega]
    exact ⟨by omega,join_block pre len tail⟩
end ATape
end Isolated

namespace Isolated
open F1Rows CurlingLeast F3Trace
variable {w : Line} {A C : Marker} {B M L j : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b g v y z : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma join_comparison (x : Passage w A C e f k a g) (lo : a < i) (hi : i ≤ a+g)
    (cp : ∀ u, u < i-a → letters w f (a+u) = letters w f (b+u))
    (endEq : a+n = b+i)
    (fo : ForkAt w A (f i) (f (i+1)) (f n) (f (n+1)) j) :
    ∃ m, ForkAt w C (e k) (e (k+1)) (e m) (e (m+1)) (f i-e k+j) := by
  have es : letters w f a = letters w f b := cp 0 (by omega)
  obtain ⟨t,r,align⟩ := h.cross_copy x.start es
  obtain ⟨m,atM⟩ := h.cross_index r
  subst t
  have p := h.passage r
  have ub : n ≤ b+countOf w A C S (weight e m) := by
    by_contra! bad
    have := p.pos
    have eq := (cp (countOf w A C S (weight e m)) (by omega)).trans
      (h.cross_same p.stop x.start)
    exact h.middle x (by omega) (by omega) eq
  have ne := digit_ne (show digitLess (letters w f n) (letters w f i) from less_digits fo)
  have left := h.stop_before x lo hi fo.common fo.before fo.bound (Ne.symm ne)
  have right := h.stop_before p (by omega : b < n) ub fo.common.flip fo.bound fo.before ne
  have s := h.write_same _ cp
  rw [show a+(i-a) = i by omega,show b+(i-a) = n by omega] at s
  obtain ⟨eq,pre⟩ := s
  have := (h.trace.strict.monotone (show a+1 ≤ i by omega))
  have := x.start.2.1
  have := x.start.1
  have := fo.nn
  refine ⟨m,h.step _,h.step _,by omega,by omega,by omega,?_,?_,?_⟩
  · intro u l t
    by_cases short : u < f i-e k
    · have r := pre (e k-f a+u) (by omega) (by omega)
      rwa [show f a+(e k-f a+u) = e k+u by omega,show f b+(e k-f a+u) = e m+u by omega] at r
    have r := fo.common (e k-f i+u) (by omega) (by omega)
    rwa [show f i+(e k-f i+u) = e k+u by omega,show f n+(e k-f i+u) = e m+u by omega] at r
  · rw [show e k+(f i-e k+j) = f i+j by omega,fo.high]
  rw [show e m+(f i-e k+j) = f n+j by omega,fo.low]
lemma least_after (x : Passage w A C e f k a g) (lo : a < i) (hi : i ≤ a+g)
    (ban : ∀ m j, ForkAt w C (e k) (e (k+1)) (e m) (e (m+1)) j →
      f i-e k ≤ j → False) :
    Least (letters w f) digitLess i (i-a) := by
  intro n limit _ same low
  obtain ⟨j,fo⟩ := digit_fork (h.trace.step n) (h.trace.step i) low
  have cp (u : ℕ) (l : u < i-a) :
      letters w f (a+u) = letters w f (n-(i-a)+u) := by
    have eq := same (i-1-(a+u)) (by omega)
    rwa [show i-1-(i-1-(a+u)) = a+u by omega,
      show n-1-(i-1-(a+u)) = n-(i-a)+u by omega] at eq
  obtain ⟨m,d⟩ := h.join_comparison x lo hi cp (by omega) fo
  exact ban _ _ d (by have := fo.nn; omega)
lemma least_preferred (p : Preferred w C e z) (tag : weight e k = z)
    (x : Passage w A C e f k a g) (lo : a < i) (hi : i ≤ a+g) :
    Least (letters w f) digitLess i (i-a) :=
  h.least_after x lo hi (fun _ _ d _ => p.least _ _ _ d tag)
end ATape
end Isolated

namespace Isolated
open F1Rows CurlingLeast F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i k n a b g q r z : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma as_test (d : F3Trace.Window w A f n j p s u B q r) :
    Test (letters w f) digitLess n q (r+1) := by
  refine ⟨d.pos,by have := d.fits; omega,d.le,less_digits d.fork,?_⟩
  intro i lo hi
  have := d.fits
  have copy := d.matched (i:=i-q) (by omega) (by omega)
  rw [show i-q+q = i by omega] at copy
  exact ((h.codingA.code _ _).mpr copy).symm

theorem internal (x : Passage w A C e f k a g) (lo : a < n) (hi : n ≤ a+g)
    (least : Least (letters w f) digitLess n (n-a))
    (d : F3Trace.Window w A f n j p s u B q r) :
    3*q ≤ n-a+r := by
  have tag := d.small
  have one := d.pos
  have le := (h.as_test d).internal least (by omega) lo
    (fun i l t => h.middle x l (by omega)) (by
      intro lt eq
      have rr : r = 1 := by omega
      subst r
      obtain ⟨t,hx,_⟩ := h.cross_copy x.start eq.symm
      obtain ⟨v,rfl⟩ := h.cross_index hx
      exact h.no_partial_switch d hx)
  omega

theorem min_internal (v : Preferred w C e z) (t : weight e k = z)
    (x : Passage w A C e f k a g) (lo : a < n) (hi : n ≤ a+g)
    (d : F3Trace.Window w A f n j p s u B q r) :
    3*q ≤ n-a+r :=
  h.internal x lo hi (h.least_preferred v t x lo hi) d
end ATape
end Isolated

namespace Isolated
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ} {e f : ℕ → ℤ}
  {R S : Row} {i n a b : ℕ} {X Y Z : ℤ × Line}

structure SuffixAt (w : Line) (f : ℕ → ℤ) (X Y : ℤ × Line) (k : ℤ) : Prop where
  ne : X ≠ Y
  proof : ∃ i n, letters w f i = X ∧ letters w f n = Y ∧ Restored w (f (i+1)) (f (n+1)) k
lemma SuffixAt.symm (v : SuffixAt w f X Y k) : SuffixAt w f Y X k := by
  obtain ⟨i,n,q,r,d⟩ := v.proof
  exact ⟨Ne.symm v.ne,n,i,r,q,reverse d⟩
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma letter_tail (eq : letters w f i = letters w f n) :
    Tail w w (f (i+1)) (f (n+1)) (f (i+1)-f i+A.len+1) ∧
      w (f (n+1)-(f (i+1)-f i+A.len+1)) = 2 := by
  obtain ⟨len,cp⟩ := (h.codingA.code _ _).mp eq
  have tail := cp.tail
  rw [show f i+(f (i+1)-f i) = f (i+1) by omega,
    show f n+(f (i+1)-f i) = f (n+1) by omega] at tail
  have lo t := preceded h.layout.actual h.layout.best h.layout.live
    (h.trace.step t).start (h.lateA t)
  refine ⟨joinLeft tail ((h.trace.step i).start.same (h.trace.step n).start)
    len le_rfl (lo i) (lo n),?_⟩
  rw [show f (n+1)-(f (i+1)-f i+A.len+1) = f n-A.len-1 by omega,lo]
lemma letter_ne (z : Restored w (f (i+1)) (f (n+1)) k)
    (lt : k < f (n+1)-f n+A.len+1) : letters w f i ≠ letters w f n := by
  intro eq
  have len := ((h.codingA.code _ _).mp eq).1
  have tail := h.letter_tail eq
  have := z.le tail.1 tail.2
  omega
lemma limit_left (neq : letters w f i ≠ letters w f n)
    (cp : Tail w w (f (i+1)) (f (n+1)) k)
    (le : f (i+1)-f i ≤ f (n+1)-f n) :
    k < f (i+1)-f i+A.len := by
  by_contra! bad
  have := (h.trace.step i).later
  have copied := (h.trace.step i).start.copy cp (by omega) (by omega)
  have eq : f (i+1)-f i = f (n+1)-f n := by
    by_contra ne
    have := (h.trace.step n).first _ (by omega) copied
    omega
  apply neq
  apply (h.codingA.code _ _).mpr
  refine ⟨eq,Tail.block ?_⟩
  rw [show f i+(f (i+1)-f i) = f (i+1) by omega,show f n+(f (i+1)-f i) = f (n+1) by omega]
  exact cp.sub (by have := h.layout.best.left.pos; omega)
lemma limit_letters (neq : letters w f i ≠ letters w f n)
    (cp : Tail w w (f (i+1)) (f (n+1)) k) :
    k < f (i+1)-f i+A.len ∧ k < f (n+1)-f n+A.len := by
  rcases le_total (f (i+1)-f i) (f (n+1)-f n) with l|l
  · have := h.limit_left neq cp l
    omega
  have := h.limit_left (Ne.symm neq) cp.flip l
  omega
lemma change_tail (eq : letters w f i = letters w f a) (s : letters w f n = letters w f b)
    (ne : letters w f i ≠ letters w f n)
    (cp : Tail w w (f (i+1)) (f (n+1)) k)
    (low : w (f (n+1)-k) = 2) (pos : 0 < k) :
    Tail w w (f (a+1)) (f (b+1)) k ∧ w (f (b+1)-k) = 2 := by
  have := h.limit_letters ne cp
  have l := (h.letter_tail eq).1.sub (show k ≤ _ by omega)
  have r := (h.letter_tail s).1.sub (show k ≤ _ by omega)
  exact ⟨l.flip.trans (cp.trans r),by rw [sub_eq_add_neg,← r _ le_rfl (by omega),← sub_eq_add_neg,low]⟩
lemma suffix_copy (v : SuffixAt w f X Y k) (eq : letters w f a = X) (s : letters w f b = Y) :
    Restored w (f (a+1)) (f (b+1)) k := by
  obtain ⟨i,n,l,r,z⟩ := v.proof
  subst X Y
  have ne := v.ne
  have orig : letters w f i ≠ letters w f n := by rwa [l,r]
  obtain ⟨c,u⟩ := h.change_tail l r orig z.copy z.low z.pos
  refine ⟨z.pos,c,u,?_⟩
  intro d lt cp lo
  have := z.pos
  obtain ⟨p,q⟩ := h.change_tail l.symm r.symm ne cp lo (by omega)
  exact z.maximal d lt p q
lemma suffix_unique (v : SuffixAt w f X Y k) (r : SuffixAt w f X Y d) : k = d := by
  obtain ⟨i,n,l,m,z⟩ := v.proof
  exact z.unique (h.suffix_copy r l m)
end ATape
end Isolated

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t r u f k : ℤ}
lemma putTail (v : Tail w w b y d) (s : Tail w w c z k)
    (eq : b-c = y-z) (le : b-c ≤ d) : Tail w w b y (b-c+k) := by
  intro i lo hi
  rcases le_or_gt c (b+i) with l | l
  · exact v _ (by omega) hi
  rw [show b+i = c+(b+i-c) by omega,show y+i = z+(b+i-c) by omega]
  exact s _ (by omega) (by omega)
end Alternating

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L a b d k t u : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n r : ℕ} {O X Y : ℤ × Line}
def Gate (w : Line) (C : Marker) (f : ℕ → ℤ) (O : ℤ × Line) : Prop :=
  ∃ i t, InsideC w C f i t ∧ letters w f i = O
lemma cut_suffix (p : Restored w a b k) (nn : 0 ≤ d) (le : d < k) :
    Restored w (a-d) (b-d) (k-d) := by
  refine ⟨by omega,p.copy.back nn,by rw [show b-d-(k-d) = b-k by omega,p.low],?_⟩
  intro j h cp low
  have z := Alternating.putTail p.copy cp (by omega) (by omega)
  apply p.maximal _ (by omega) z
  rwa [show b-(a-(a-d)+j) = b-d-j by omega]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma gate_exists : ∃ O, Gate w C f O := by
  obtain ⟨i,p⟩ := h.enter (k:=1) (by decide)
  exact ⟨_,i,_,p,rfl⟩
lemma gate_label (p : Gate w C f O) (x : InsideC w C f i t) : letters w f i = O := by
  obtain ⟨_,_,y,rfl⟩ := p
  exact h.cross_same x y
lemma at_gate (p : Gate w C f O) (eq : letters w f i = O) : ∃ t, InsideC w C f i t := by
  obtain ⟨_,_,y,rfl⟩ := p
  obtain ⟨_,q,_⟩ := h.cross_copy y eq.symm
  exact ⟨_,q⟩
lemma no_self_gate (p : Gate w C f O) (hit : Slice w A C (f i) (f (i+1)) u) :
    letters w f i ≠ O := by
  intro eq
  obtain ⟨t,x⟩ := h.at_gate p eq
  exact (x.2.1.trans hit.internal).not_ge (hit.span.1.first t x.1 x.2.2)
lemma prior (lt : weight e i < weight e n) :
    ∃ b, Slice w A C (f b) (f (b+1)) (e (n+1)) ∧
      e (n+1)-f (b+1) = e (i+1)-(e i+S.span) ∧
      letters w f b = selfList w A C (countOf w A C S (weight e i)+1) 0 := by
  have small := (h.count_lt i n).mpr lt
  obtain ⟨x,y,base,q,eq⟩ := proper_depth h.layout.best.toLivePair.flip (h.visit n)
    (h.count_pos i) (by rwa [← h.count_val])
  have lo := h.inc.monotone (Nat.zero_le n)
  obtain ⟨b,hit⟩ := index_of h.trace q.span.1.fromA (by have := h.first; omega)
  subst x
  have atY := q.next.unique (h.trace.step b).toNextEnd
  subst y
  refine ⟨b,q,?_,?_⟩
  · exact (depth_eq h.layout.best.toBestPair.flip q.piece (h.visit i)).mp
      (eq.trans (h.count_val i))
  have d := self_step h.layout.best.toBestPair q
  rw [depth_step q,eq] at d
  exact d.symm
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z : ℕ} {O X Y : ℤ × Line}
noncomputable def incoming (w : Line) (A C : Marker) (S : Row) (t : ℕ) :=
  selfList w A C (countOf w A C S t + 1) 0
lemma incoming_eq (lt : countOf w A C S t < countOf w A C S z) :
    incoming w A C S t =
      selfList w A C (countOf w A C S z) (countOf w A C S z-countOf w A C S t-1) := by
  unfold incoming selfList
  rw [Nat.sub_zero,show countOf w A C S z-(countOf w A C S z-countOf w A C S t-1)=
    countOf w A C S t+1 by omega]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma remove_trip (gate : Gate w C f O) (lo : 0 < i) (lt : weight e i < weight e n)
    (d0 : 0 < d)
    (z : Restored w (e (i+1)) (e (n+1)) (e (i+1)-e i+d)) :
    SuffixAt w f O (incoming w A C S (weight e i)) (S.span+d) := by
  obtain ⟨a,x⟩ := h.enter lo
  obtain ⟨b,y,gap,lab⟩ := h.prior lt
  have pos := (h.layout.firstA (h.step i).start (h.late i)).later
  have size := (h.visit i).1.later
  have hit := h.cross_pos x
  have exactK := cut_suffix z (d:=e (i+1)-(e i+S.span)) (by omega) (by omega)
  rw [show e (i+1)-(e (i+1)-(e i+S.span)) = f (a+1) by omega,
    show e (n+1)-(e (i+1)-(e i+S.span)) = f (b+1) by omega,
    show e (i+1)-e i+d-(e (i+1)-(e i+S.span)) = S.span+d by omega] at exactK
  have diff := h.no_self_gate gate y
  exact ⟨fun eq => diff (lab.trans eq.symm),a,b,h.gate_label gate x,lab,exactK⟩
lemma partial_k (gate : Gate w C f O) (v : F3Trace.Window w C e n j p s u B q 1) :
    SuffixAt w f O (incoming w A C S (weight e (second n q))) (S.span+(u-(e n-p+s))) := by
  have := v.fits
  have := v.pos
  have atR : n+1 = (n+1-3*q)+3*q := by omega
  obtain ⟨r,eq⟩ := h.partFacts v atR
  rw [eq,h.val] at r
  have pos : 0 < second n q := by unfold second; split <;> omega
  have := (v.clip.resolve_left (by omega)).2
  have := v.pay.fork.before
  exact h.remove_trip gate pos (h.secondLt v atR) (by omega) r
lemma early_split (gate : Gate w C f O) (v : F3Trace.Window w C e n j p s u B q 1)
    (x : LastOn w A C S e (n-q) k) :
    SuffixAt w f O (incoming w A C S (weight e (second n q))) (O.1-(e (n-q)+s-k)) := by
  have := v.next
  have := v.back
  obtain ⟨a,y⟩ := h.enter (k:=n-q+1) (by omega)
  have cross := h.cross_pos y
  have eq : f a = k := by
    rcases lt_trichotomy (f a) k with l|r|l
    · exact False.elim ((x.fine.trans y.2.1).not_ge ((h.trace.step a).first _ l x.hit))
    · exact r
    exact False.elim (y.1.not_ge (x.last _ l (h.trace.step a).start))
  have len : f (a+1)-f a = O.1 := congrArg Prod.fst (h.gate_label gate y)
  rw [show O.1-(e (n-q)+s-k) = S.span+(u-(e n-p+s)) by omega]
  exact h.partial_k gate v
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}

structure BreakAt (X Y : ℤ × Line) (j : ℤ) : Prop where
  nn : 0 ≤ j
  short : j < X.1
  long : j < Y.1
  low : X.2 j = 2
  high : Y.2 j = 3
  pre : ∀ k, 0 ≤ k → k < j → X.2 k = Y.2 k
namespace BreakAt
lemma less (v : BreakAt X Y j) : digitLess X Y :=
  ⟨j,v.nn,v.short,v.long,v.low,v.high,v.pre⟩
lemma unique (v : BreakAt X Y j) (r : BreakAt X Y k) : j = k := by
  have aux {s d : ℤ} (a : BreakAt X Y s) (b : BreakAt X Y d) : d ≤ s := by
    by_contra! lt
    have := b.pre _ a.nn lt
    rw [a.low,a.high] at this
    omega
  exact le_antisymm (aux r v) (aux v r)
lemma chain (v : BreakAt X Y j) (r : BreakAt Y Z k) : j ≠ k ∧ BreakAt X Z (min j k) := by
  have ne : j ≠ k := by
    rintro rfl
    exact (by decide : (3:ℤ) ≠ 2) (v.high.symm.trans r.low)
  refine ⟨ne,le_min v.nn r.nn,lt_of_le_of_lt (min_le_left ..) v.short,
    lt_of_le_of_lt (min_le_right ..) r.long,?_,?_,?_⟩
  · rcases lt_or_gt_of_ne ne with l|l
    · rw [min_eq_left l.le,v.low]
    rw [min_eq_right l.le,v.pre _ r.nn l,r.low]
  · rcases lt_or_gt_of_ne ne with l|l
    · rw [min_eq_left l.le,←r.pre _ v.nn l,v.high]
    rw [min_eq_right l.le,r.high]
  intro i l r'
  exact (v.pre i l (lt_min_iff.mp r').1).trans (r.pre i l (lt_min_iff.mp r').2)
lemma ofFork {a b c d : ℤ} (v : ForkAt w A a b c d j) :
    BreakAt (literalStep w c d) (literalStep w a b) j := by
  have := v.nn
  have := v.bound
  have := v.before
  refine ⟨v.nn,by change j < d-c; omega,by change j < b-a; omega,?_,?_,?_⟩ <;> simp only [literalStep]
  · rw [ite_eq_left (by omega),v.low]
  · rw [ite_eq_left (by omega),v.high]
  intro i l r
  rw [ite_eq_left (by omega),ite_eq_left (by omega),v.common _ l r]
lemma toFork {a b c d : ℤ} (v : BreakAt (literalStep w c d) (literalStep w a b) j)
    (x : ReturnTo w A c d) (y : ReturnTo w A a b) : ForkAt w A a b c d j := by
  obtain ⟨k,r⟩ := digit_fork x y v.less
  rwa [v.unique (ofFork r)]
end BreakAt
noncomputable def token (w : Line) (A C : Marker) (S : Row) (z i : ℕ) :=
  selfList w A C (countOf w A C S z) i
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma end_gate (gate : Gate w C f O) (x : LastOn w A C S e i k) :
    O = literalStep w k (e (i+1)+S.span) := by
  obtain ⟨a,y⟩ := h.enter (k:=i+1) (by omega)
  have pos := h.cross_pos y
  have eq : f a = k := by
    rcases lt_trichotomy (f a) k with l|r|l
    · exact False.elim ((x.fine.trans y.2.1).not_ge ((h.trace.step a).first _ l x.hit))
    · exact r
    exact False.elim (y.1.not_ge (x.last _ l (h.trace.step a).start))
  rw [← h.gate_label gate y,letters,eq,pos]
lemma gate_edge (gate : Gate w C f O) (x : LastOn w A C S e i k)
    (pre : Block w w (e i) (e n) j)
    (past : e n+j < e (n+1)) (bound : e i+j < e (i+1))
    (edge : k ≤ e i+j) (lt : weight e i < weight e n) :
    ∃ r, e n+j < r ∧
      token w A C S (weight e n) (countOf w A C S (weight e i)-1) =
        literalStep w (e n+(k-e i)) r ∧ O = literalStep w k (e (i+1)+S.span) ∧
      Block w w k (e n+(k-e i)) (e i+j-k) := by
  obtain ⟨_,r,b,eq⟩ := h.read_edge x pre past bound edge lt
  refine ⟨r,b,eq,h.end_gate gate x,?_⟩
  intro m l t
  have := x.start
  have := (h.layout.firstA (h.step i).start (h.late i)).later
  have cp := pre (k-e i+m) (by omega) (by omega)
  rwa [show e i+(k-e i+m) = k+m by omega,show e n+(k-e i+m) = e n+(k-e i)+m by omega] at cp
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
lemma break_lit {a b c d : ℤ} (nn : 0 ≤ j) (lo : a+j < b) (hi : c+j < d)
    (low : w (a+j) = 2) (high : w (c+j) = 3) (pre : Block w w a c j) :
    BreakAt (literalStep w a b) (literalStep w c d) j := by
  refine ⟨nn,by change j < b-a; omega,by change j < d-c; omega,?_,?_,?_⟩ <;> simp only [literalStep]
  · rw [ite_eq_left (by omega),low]
  · rw [ite_eq_left (by omega),high]
  intro i l r
  rw [ite_eq_left (by omega),ite_eq_left (by omega),pre _ l r]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma upper_split (gate : Gate w C f O) (v : F3Trace.Window w C e n j p s u B q 1) :
    ∃ d, BreakAt O (token w A C S (weight e n) (countOf w A C S (weight e (n-q))-1)) d ∧
      SuffixAt w f O (incoming w A C S (weight e (second n q))) (O.1-d) := by
  obtain ⟨k,x⟩ := h.last_on (n-q)
  refine ⟨_,?_,h.early_split gate v x⟩
  have := v.back
  have := v.next
  have := (v.clip.resolve_left (by omega)).2
  have hi := h.last_before x (j:=s) (by omega)
  obtain ⟨r,b,eq,g,cp⟩ := h.gate_edge gate x v.fork.common.flip
    v.fork.bound v.fork.before hi (h.higher v)
  have := (h.layout.firstA (h.step 0).start (h.late 0)).later
  have := v.fork.before
  rw [eq,g]
  refine break_lit (by omega) (by omega) (by omega) ?_ ?_ cp
  · rw [show k+(e (n-q)+s-k) = e (n-q)+s by omega,v.fork.low]
  rw [show e n+(k-e (n-q))+(e (n-q)+s-k) = e n+s by omega,v.fork.high]
lemma lower_split (gate : Gate w C f O) (v : Preferred w C e z)
    (tag : weight e i = t) (lt : t < z) (per : InitialList w A C S t z) :
    ∃ k, BreakAt (token w A C S z (countOf w A C S t-1)) O k := by
  subst t
  obtain ⟨n,j,p,fo⟩ := h.againstPreferred v lt.ne
  subst z
  obtain ⟨x,_,_,a,_,_,_,cp,_⟩ := h.back_edge lt per
  have l : x ≤ e i+j := by
    by_contra! bad
    have := cp j fo.nn (by omega)
    rw [fo.high,fo.low] at this
    omega
  obtain ⟨r,b,eq,g,s⟩ := h.gate_edge gate a fo.common fo.before fo.bound l lt
  have := (h.layout.firstA (h.step 0).start (h.late 0)).later
  have := fo.bound
  rw [eq,g]
  refine ⟨e i+j-x,break_lit (by omega) (by omega) (by omega) ?_ ?_ s.flip⟩
  · rw [show e n+(x-e i)+(e i+j-x) = e n+j by omega,fo.low]
  rw [show x+(e i+j-x) = e i+j by omega,fo.high]
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {r : ℕ}
def viewed (n q r : ℕ) := n-q+min r (q-1)
def Amount (X Y : ℤ × Line) (s : ℤ) (r : ℕ) :=
  X.1-s+(if r = 0 then 0 else Y.1)

structure Charge (w : Line) (f : ℕ → ℤ) (l : ℤ) (X Y Z : ℤ × Line)
    (s : ℤ) (r : ℕ) : Prop where
  clip : (r = 0 ∧ l ≤ X.1-s) ∨ (r = 1 ∧ X.1-s < l)
  suffix : SuffixAt w f Z Y (Amount X Y s r)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma goodA : B ≤ f 0 := by
  have := h.good
  have := h.first
  have := (h.layout.firstA (h.step 0).start (h.late 0)).later
  omega
lemma clip_rest (v : F3Trace.Window w A f n j p s u B q 1) :
    Restored w (f (n+1-3*q+1)) (f (viewed n q 1+1))
      (Amount (letters w f (n-q)) (letters w f (viewed n q 1)) s 1) := by
  have pos := v.pos
  have := v.fits
  have z := v.restore h.layout.actual h.goodA
  have last : min n (n-q+1+1) = viewed n q 1+1 := by unfold viewed; omega
  rw [show n+1+1-3*q = n+1-3*q+1 by omega,last] at z
  convert z using 1
  change f (n-q+1)-f (n-q)-s+(f (viewed n q 1+1)-f (viewed n q 1)) =
    f (n+1-3*q+1) - (f n+s-3*p)
  have := v.back
  by_cases one : q = 1
  · rw [show viewed n q 1 = n-q by unfold viewed; omega,
      show n-q+1 = n by omega,show n+1-3*q+1 = n-q by omega]
    omega
  have := v.partialEnd rfl (by omega)
  rw [show viewed n q 1 = n-q+1 by unfold viewed; omega]
  rw [show n+2-3*q = n+1-3*q+1 by omega,show n-q+2 = n-q+1+1 by omega] at this
  omega
lemma charge (v : F3Trace.Window w A f n j p s u B q r) :
    Charge w f A.len (letters w f (n-q)) (letters w f (viewed n q r))
      (letters w f (n+r-3*q)) s r := by
  have := v.back
  have := v.next
  have := h.layout.best.left.pos
  have := v.fork.nn
  rcases v.clip with ⟨rfl,le⟩|⟨rfl,lt⟩
  · have r := v.completeFrom h.layout.actual h.goodA rfl (u:=n-3*q) (by have := v.fits; omega)
    rw [show viewed n q 0 = n-q by unfold viewed; omega]
    refine ⟨Or.inl ⟨rfl,?_⟩,h.letter_ne r (by omega),_,_,rfl,rfl,?_⟩
    · change A.len ≤ f (n-q+1)-f (n-q)-s
      omega
    change Restored _ _ _ (f (n-q+1)-f (n-q)-s+0)
    simpa only [add_zero] using r
  have r := h.clip_rest v
  have diff : letters w f (n+1-3*q) ≠ letters w f (viewed n q 1) := by
    apply h.letter_ne r
    change f (n-q+1)-f (n-q)-s+(f (viewed n q 1+1)-f (viewed n q 1)) < _
    omega
  refine ⟨Or.inr ⟨rfl,?_⟩,diff,_,_,rfl,rfl,r⟩
  change f (n-q+1)-f (n-q)-s < A.len
  omega
end ATape
end Isolated

namespace CurlingDecisions
abbrev Tag := ℕ × ℕ × ℕ
def atRev (H : List ℕ) (i : ℕ) := H[i]?.getD 0
def ticket (H : List ℕ) (q r : ℕ) : Tag :=
  (r,atRev H (q-1-min r (q-1)),atRev H (3*q-1-r))
def matchesLag (H : List ℕ) (q k : ℕ) : Bool :=
  (List.range k).all fun i => atRev H i == atRev H (i+q)
def permitted (H : List ℕ) (T : List Tag) (q r : ℕ) : Bool :=
  decide (3*q ≤ H.length + r) && atRev H (q-1) == 0 &&
  matchesLag H q (2*q-1-r) && decide (ticket H q r ∈ T)
def canPay (H : List ℕ) (T : List Tag) : Bool :=
  (List.range ((H.length+1)/3)).any fun i => permitted H T (i+1) 0 || permitted H T (i+1) 1
def hasCube (H : List ℕ) : Bool :=
  (List.range (H.length/3)).any fun i => matchesLag H (i+1) (2*(i+1))
def cert (E F : List Tag) (V : List (List ℕ)) : ℕ → List ℕ → Bool
  | 0, H => hasCube H
  | k+1, H => hasCube H ||
    ((!canPay H F || decide (H ∈ V)) && cert E F V k (0::H) &&
      (!canPay H E || cert E F V k (2::H)))

structure Occurs (v : ℕ → ℕ) (H : List ℕ) : Prop where
  seek : ∀ i, i < H.length → atRev H i = v (H.length-1-i)

structure Receipt (v : ℕ → ℕ) (i q r : ℕ) : Prop where
  pos : 0 < q
  clip : r ≤ 1
  size : 3*q ≤ i+r
  cmp : v (i-q) = 0
  echo : ∀ a, i+1+r ≤ a+3*q → a+q < i → v a = v (a+q)
def code (v : ℕ → ℕ) (i q r : ℕ) : Tag :=
  (r,v (i-q+min r (q-1)),v (i+r-3*q))
def Legal (v : ℕ → ℕ) (i : ℕ) (T : List Tag) :=
  ∃ q r, Receipt v i q r ∧ code v i q r ∈ T
variable {v : ℕ → ℕ} {H : List ℕ} {i q r n l : ℕ} {E F : List Tag} {V : List (List ℕ)}
lemma Occurs.cons (a : Occurs v H) (e : v H.length = i) : Occurs v (i::H) := by
  constructor
  rintro (_|k) lt
  · exact e.symm
  simp only [List.length_cons] at lt ⊢
  rw [show H.length+1-1-(k+1) = H.length-1-k by omega]
  exact a.seek k (by omega)
lemma Occurs.cube (a : Occurs v H) (free : CurlingComb.NoCube v n) (le : H.length ≤ n) :
    hasCube H = false := by
  by_contra! b
  obtain ⟨k,hk,z⟩ := List.any_eq_true.mp (show hasCube H = true by cases u:hasCube H <;> simp_all)
  have := List.mem_range.mp hk
  apply free (H.length-3*(k+1)) (k+1) (by omega) (by omega)
  intro j lo hi
  have p := List.all_eq_true.mp z (H.length-1-j-(k+1)) (List.mem_range.mpr (by omega))
  have eq := eq_of_beq p
  rw [a.seek _ (by omega),a.seek _ (by omega),
    show H.length-1-(H.length-1-j-(k+1)) = j+(k+1) by omega,
    show H.length-1-(H.length-1-j-(k+1)+(k+1)) = j by omega] at eq
  exact eq.symm
lemma Occurs.payment (a : Occurs v H) (b : Legal v H.length F) : canPay H F = true := by
  obtain ⟨q,r,d,mem⟩ := b
  have := d.pos
  have := d.size
  have := d.clip
  have pay : permitted H F q r = true := by
    unfold permitted
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    refine ⟨⟨⟨d.size,?_⟩,?_⟩,?_⟩
    · rw [a.seek _ (by omega),show H.length-1-(q-1) = H.length-q by omega,d.cmp]
    · apply List.all_eq_true.mpr
      intro j lj
      have := List.mem_range.mp lj
      rw [beq_iff_eq,a.seek _ (by omega),a.seek _ (by omega)]
      have cp := d.echo (H.length-1-(j+q)) (by omega) (by omega)
      rw [show H.length-1-(j+q)+q = H.length-1-j by omega] at cp
      exact cp.symm
    unfold ticket
    rw [a.seek _ (by omega),a.seek _ (by omega),
      show H.length-1-(q-1-min r (q-1)) = H.length-q+min r (q-1) by omega,
      show H.length-1-(3*q-1-r) = H.length+r-3*q by omega]
    exact mem
  apply List.any_eq_true.mpr
  refine ⟨q-1,List.mem_range.mpr (by omega),?_⟩
  rw [show q-1+1 = q by omega,Bool.or_eq_true]
  rcases show r = 0 ∨ r = 1 by omega with rfl|rfl
  · exact Or.inl pay
  exact Or.inr pay
end CurlingDecisions

namespace CurlingDecisions
variable {v : ℕ → ℕ} {H : List ℕ} {i q r n l k : ℕ} {E F : List Tag} {V : List (List ℕ)}
def EndsAs (v : ℕ → ℕ) (n : ℕ) (V : List (List ℕ)) :=
  ∃ H ∈ V, H.length = n ∧ Occurs v H

structure Route (v : ℕ → ℕ) (l n : ℕ) (E F : List Tag) : Prop where
  free : CurlingComb.NoCube v n
  lowHigh : ∀ i, l ≤ i → i < n → v i = 0 ∨ v i = 2 ∧ Legal v i E
  stop : Legal v n F
lemma Route.sound (r : Route v l n E F) (a : Occurs v H) (b : l ≤ H.length)
    (le : H.length ≤ n) (ok : cert E F V k H = true) : EndsAs v n V := by
  induction k generalizing H with
  | zero =>
    rw [cert,a.cube r.free le] at ok
    contradiction
  | succ k ih =>
    rw [cert,a.cube r.free le,Bool.false_or] at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨stop,low⟩,high⟩ := ok
    rcases le.eq_or_lt with eq|lt
    · subst n
      rw [a.payment r.stop] at stop
      exact ⟨H,by simpa using stop,rfl,a⟩
    rcases r.lowHigh _ b lt with u|⟨u,w⟩
    · exact ih (a.cons u) (by simp; omega) (by simp; omega) low
    rw [a.payment w] at high
    exact ih (a.cons u) (by simp; omega) (by simp; omega) (by simpa using high)
lemma Route.first (r : Route v 1 n E F) (a : v 0 = 1) (pos : 0 < n)
    (ok : cert E F V k [1] = true) : EndsAs v n V := by
  apply r.sound (H:=[1]) _ le_rfl pos ok
  constructor
  intro i hi
  have eq : i = 0 := by simp at hi; omega
  subst i
  exact a.symm
abbrev CLO : Tag := (0,0,1)
abbrev CLJ : Tag := (0,0,2)
abbrev PLO : Tag := (1,0,1)
abbrev PLJ : Tag := (1,0,2)
abbrev PJO : Tag := (1,2,1)
abbrev PJL : Tag := (1,2,0)
abbrev smallA := [0,2,0,1]
abbrev longA := [2,0,2,0,1]
abbrev smallB := [0,0,2,0,0,1]
abbrev longB := [0,2,0,0,2,0,0,1]
set_option maxHeartbeats 1500000 in
lemma first_table :
    cert [PLO,PLJ,PJL] [PJO,PJL] [longA] 11 [1] = true ∧
    cert [PLO,PJL] [PJO,PJL,PLJ] [smallA] 11 [1] = true ∧
    cert [CLO,CLJ] [PJO,PJL] [longB] 13 [1] = true ∧
    cert [CLO] [PJO,PJL,CLJ] [smallB] 13 [1] = true := by
  decide +kernel
end CurlingDecisions

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
def symbol (X O Y : ℤ × Line) (r : ℕ) :=
  if r = 0 then X else if r = 1 then O else Y
def settle (w : Line) (f : ℕ → ℤ) (l : ℤ) (X O Y : ℤ × Line) (s : ℤ) (b : Tag) :=
  Charge w f l X (symbol X O Y b.2.1) (symbol X O Y b.2.2) s b.1

structure Script (w : Line) (f : ℕ → ℤ) (X O Y : ℤ × Line) (a n : ℕ) (v : ℕ → ℕ) : Prop where
  start : v 0 = 1
  finish : v n = 1
  mid : ∀ i, 0 < i → i < n → v i = 0 ∨ v i = 2
  read : ∀ i, i ≤ n → letters w f (a+i) = symbol X O Y (v i)

structure Supported (w : Line) (f : ℕ → ℤ) (d : ℤ) (X O Y : ℤ × Line) (j k : ℤ)
    (v : ℕ → ℕ) (l n : ℕ) : Prop where
  pos : 0 < n
  first : v 0 = 1
  last : v n = 1
  mid : ∀ i, 0 < i → i < n → v i = 0 ∨ v i = 2
  free : CurlingComb.NoCube v n
  high : ∀ i, l ≤ i → i < n → v i = 2 → j < k ∧
    ∃ q r, Receipt v i q r ∧ settle w f d X O Y j (code v i q r)
  stop : ∃ q r, Receipt v n q r ∧ settle w f d X O Y k (code v n q r)
lemma BreakAt.anti (v : BreakAt X Y j) (z : BreakAt Y X k) : False := by
  obtain ⟨_,b⟩ := v.chain z
  exact digit_ne b.less rfl
lemma Script.read0 (x : Script w f X O Y a n v) (l : i ≤ n) (eq : v i = 0) :
    letters w f (a+i) = X := by rw [x.read _ l,eq]; rfl
lemma Script.read2 (x : Script w f X O Y a n v) (l : i ≤ n) (eq : v i = 2) :
    letters w f (a+i) = Y := by rw [x.read _ l,eq]; rfl
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma script_free (x : Script w f X O Y a n v) : CurlingComb.NoCube v n := by
  intro u q pos le cp
  apply h.codingA.noCube h.layout.actual h.goodA (a+u) q pos
  intro i b
  rw [add_assoc,add_assoc a,x.read _ (by omega),x.read _ (by omega),cp _ (by omega) (by omega)]
lemma bill (ne : X ≠ Y) (x : Script w f X O Y a n v) (hi : i ≤ n)
    (z : F3Trace.Window w A f (a+i) d p s u B q r)
    (le : 3*q ≤ i+r) (eq : v (i-q) = 0) :
    Receipt v i q r ∧ settle w f A.len X O Y s (code v i q r) := by
  have := z.pos
  have := z.small
  have := h.charge z
  rw [show a+i-q = a+(i-q) by omega,x.read0 (by omega) eq,
    show viewed (a+i) q r = a+(i-q+min r (q-1)) by unfold viewed; omega,
    show a+i+r-3*q = a+(i+r-3*q) by omega,
    x.read _ (by omega),x.read _ (by omega)] at this
  refine ⟨⟨z.pos,z.small,le,eq,?_⟩,this⟩
  intro b fl fr
  have cp := (h.codingA.code _ _).mpr (z.matched (i:=a+b) (by omega) (by omega))
  rw [add_assoc a,x.read _ (by omega),x.read _ (by omega)] at cp
  have start : 0 < b := by omega
  rcases x.mid b start (by omega) with r0|r2 <;>
    rcases x.mid (b+q) (by omega) (by omega) with s0|s2 <;>
    first | omega | skip
  · rw [r0,s2] at cp
    change X = Y at cp
    exact False.elim (ne cp)
  · rw [r2,s0] at cp
    change Y = X at cp
    exact False.elim (ne cp.symm)
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
def Known (w : Line) (f : ℕ → ℤ) (X : ℤ × Line) := ∃ i, letters w f i = X
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma support (x : Script w f X O Y a n v) (z : Passage w A C e f c a n)
    (l0 : 0 < l) (le : l ≤ n)
    (gate : Gate w C f O) (hit : Known w f X)
    (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (offer : ∀ i, l ≤ i → i ≤ n → ∀ b d,
      ForkAt w A (f (a+i)) (f (a+i+1)) (f b) (f (b+1)) d →
      ∃ p s u q r, F3Trace.Window w A f (a+i) d p s u B q r ∧ 3*q ≤ i+r) :
    Supported w f A.len X O Y j k v l n := by
  obtain ⟨ne,cmp⟩ := lo.chain hi
  have diff := digit_ne cmp.less
  refine ⟨z.pos,x.start,x.finish,x.mid,h.script_free x,?_,?_⟩
  · intro i l1 i1 y
    have br : BreakAt (letters w f a) (letters w f (a+i)) j := by
      rw [h.gate_label gate z.start,x.read2 i1.le y]
      exact hi
    obtain ⟨p,s,u,q,r,d,le'⟩ := offer i l1 i1.le _ _ (br.toFork (h.trace.step _) (h.trace.step _))
    have act : BreakAt (letters w f (a+(i-q))) Y s := by
      rw [show a+(i-q) = a+i-q by have := d.small; omega,← x.read2 i1.le y]
      exact BreakAt.ofFork d.fork
    have := d.small
    have := d.pos
    have eq : v (i-q) = 0 := by
      refine (x.mid _ (by omega) (by omega)).resolve_right ?_
      intro two
      rw [x.read2 (by omega) two] at act
      exact digit_ne act.less rfl
    rw [x.read0 (by omega) eq] at act
    have := d.pay.shift
    have := act.unique cmp
    have eqs : s = j := by omega
    rw [eqs] at d
    exact ⟨by omega,q,r,h.bill diff x i1.le d le' eq⟩
  obtain ⟨b,t⟩ := hit
  have br : BreakAt (letters w f b) (letters w f (a+n)) k := by
    rw [t,h.gate_label gate z.stop]
    exact lo
  obtain ⟨p,s,u,q,r,d,le'⟩ := offer _ le le_rfl _ _ (br.toFork (h.trace.step _) (h.trace.step _))
  have := d.pos
  have := d.small
  have act : BreakAt (letters w f (a+(n-q))) O s := by
    rw [show a+(n-q) = a+n-q by omega,←h.gate_label gate z.stop]
    exact BreakAt.ofFork d.fork
  have eq : v (n-q) = 0 := by
    refine (x.mid _ (by omega) (by omega)).resolve_right ?_
    intro two
    rw [x.read2 (by omega) two] at act
    exact act.anti hi
  rw [x.read0 (by omega) eq] at act
  have := act.unique lo
  subst s
  exact ⟨q,r,h.bill diff x le_rfl d le' eq⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r l c : ℕ}
variable {E F : List Tag}
def covered (w : Line) (f : ℕ → ℤ) (d : ℤ) (X O Y : ℤ × Line) (s : ℤ) (T : List Tag) :=
  ∀ b ∈ [CLO,CLJ,PLO,PLJ,PJO,PJL], settle w f d X O Y s b → b ∈ T
namespace Supported
variable (a : Supported w f d X O Y j k v l n)
include a
lemma pay_tags (hi : i ≤ n) (z : Receipt v i q r)
    (p : settle w f d X O Y s (code v i q r)) :
    code v i q r ∈ [CLO,CLJ,PLO,PLJ,PJO,PJL] := by
  have := z.size
  have := z.clip
  have := z.pos
  have sec := a.mid (i-q+min r (q-1)) (by omega) (by omega)
  have src : v (i+r-3*q) = 0 ∨ v (i+r-3*q) = 1 ∨ v (i+r-3*q) = 2 := by
    rcases Nat.eq_zero_or_pos (i+r-3*q) with eq|lt
    · exact Or.inr (Or.inl (by rw [eq,a.first]))
    have := a.mid _ lt (by omega)
    omega
  have ne : v (i+r-3*q) ≠ v (i-q+min r (q-1)) :=
    fun eq => p.suffix.ne (congrArg (symbol X O Y) eq)
  have h0 : r = 0 → v (i-q+min r (q-1)) = 0 := by
    rintro rfl
    simpa using z.cmp
  simp only [CurlingDecisions.code,CLO,CLJ,PLO,PLJ,PJO,PJL,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq]
  omega
lemma gives (hi : i ≤ n) (cov : covered w f d X O Y s F)
    (z : ∃ q r, Receipt v i q r ∧ settle w f d X O Y s (code v i q r)) :
    Legal v i F := by
  obtain ⟨q,r,t,p⟩ := z
  exact ⟨q,r,t,cov _ (a.pay_tags hi t p) p⟩
lemma route (e : covered w f d X O Y j E) (t : covered w f d X O Y k F) (l0 : 0 < l) :
    Route v l n E F := by
  refine ⟨a.free,?_,a.gives le_rfl t a.stop⟩
  intro i lo h
  rcases a.mid _ (by omega : 0 < i) h with m|m
  · exact Or.inl m
  exact Or.inr ⟨m,a.gives h.le e (a.high i lo h m).2⟩
lemma first_high (lo : l = 1) (existsHigh : ∃ i, i < n ∧ v i = 2) :
    j < k ∧ ∃ r, Charge w f d X X O j r := by
  classical
  let i := Nat.find existsHigh
  obtain ⟨hi,u⟩ := Nat.find_spec existsHigh
  have hit : v i = 2 := u
  have last : i < n := hi
  have := a.first
  have ip : 0 < i := Nat.pos_of_ne_zero (by intro eq; rw [eq] at hit; omega)
  obtain ⟨lt,q,r,z,p⟩ := a.high i (by omega) last hit
  have zero (b : ℕ) (lb : 0 < b) (hb : b < i) : v b = 0 :=
    (a.mid _ lb (by omega)).resolve_right (fun y => Nat.find_min existsHigh hb ⟨by omega,y⟩)
  have := z.size
  have := z.pos
  have := z.clip
  have eq := zero (i-q+min r (q-1)) (by omega) (by omega)
  have src : v (i+r-3*q) = 1 := by
    rcases Nat.eq_zero_or_pos (i+r-3*q) with same|pos
    · rw [same,a.first]
    have diff : v (i+r-3*q) ≠ v (i-q+min r (q-1)) :=
      fun e => p.suffix.ne (congrArg (symbol X O Y) e)
    exact (diff ((zero _ pos (by omega)).trans eq.symm)).elim
  unfold CurlingDecisions.code at p
  rw [eq,src] at p
  exact ⟨lt,r,p⟩
end Supported
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
lemma lowBound {a b c : ℤ} (l : Restored w a b j) (r : Restored w b c k)
    (t : Restored w a c d) : min j k ≤ d := by
  apply t.le ((l.copy.sub (min_le_left ..)).trans (r.copy.sub (min_le_right ..)))
  rcases le_total j k with s|s
  · rw [min_eq_left s,sub_eq_add_neg,←r.copy _ (by omega) (by have := l.pos; omega),
      ← sub_eq_add_neg,l.low]
  rw [min_eq_right s,r.low]
lemma litSize (h : letters w f i = X) : f (i+1)-f i = X.1 := congrArg Prod.fst h
lemma litDigit (h : letters w f i = X) (lo : 0 ≤ k) (hi : k < X.1) :
    w (f i+k) = X.2 k := by
  subst X
  change k < f (i+1)-f i at hi
  simp only [letters,literalStep,ite_eq_left (And.intro lo hi)]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma triangle (l : SuffixAt w f X O j) (r : SuffixAt w f X Y k)
    (t : SuffixAt w f O Y d) (lt : j < k) : d = j := by
  obtain ⟨i,o,u,a,p⟩ := l.proof
  obtain ⟨_,y,_,b,_⟩ := r.proof
  have m := h.suffix_copy r u b
  have n := h.suffix_copy t a b
  have := lowBound (reverse p) m n
  have := lowBound m (reverse n) p
  omega
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma offset_same (a : Charge w f d X Y Z j r) (b : Charge w f d X Y Z k r) : j = k := by
  have := h.suffix_unique a.suffix b.suffix
  unfold Amount at this
  omega
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {H : List ℕ}
noncomputable def digits (w : Line) (A C : Marker) (X : ℤ × Line) (g i : ℕ) : ℕ := by
  classical
  exact if i = 0 ∨ i = g then 1 else if selfList w A C g (i-1) = X then 0 else 2
def binary (w : Line) (A C : Marker) (X Y : ℤ × Line) (g : ℕ) :=
  ∀ i, i < g-1 → selfList w A C g i = X ∨ selfList w A C g i = Y
lemma binary.take (x : binary w A C X Y g) (lt : n ≤ g) : binary w A C X Y n := by
  intro i l
  rw [self_shift lt]
  exact x _ (by omega)
lemma digitAt (l : 0 < i) (t : i < g) :
    digits w A C X g i = 0 ∨ digits w A C X g i = 2 := by
  unfold digits
  split_ifs <;> omega
lemma digitLow (l : 0 < i) (t : i < g) :
    digits w A C X g i = 0 ↔ selfList w A C g (i-1) = X := by
  unfold digits
  rw [ite_eq_right (by omega)]
  split <;> simp_all
lemma digitHigh (x : binary w A C X Y g) (l : 0 < i) (t : i < g) (p : digits w A C X g i = 2) :
    selfList w A C g (i-1) = Y :=
  (x _ (by omega)).resolve_left fun eq => (by decide : (2:ℕ) ≠ 0) (p.symm.trans ((digitLow l t).mpr eq))
lemma digitSuffix (l : i < g-1) (t : g ≤ n) :
    digits w A C X g (g-1-i) = digits w A C X n (n-1-i) := by
  unfold digits
  rw [ite_eq_right (by omega),ite_eq_right (by omega : ¬(n-1-i = 0 ∨ n-1-i = n)),
    self_shift t,show g-1-i-1+(n-g) = n-1-i-1 by omega]
def tailWord (H : List ℕ) (g : ℕ) := H.take (g-1) ++ [1]
lemma digitTail (z : Occurs (digits w A C X n) H) (len : H.length = n)
    (l : 0 < g) (t : g ≤ n) :
    Occurs (digits w A C X g) (tailWord H g) := by
  have size : (H.take (g-1)).length = g-1 := by rw [List.length_take]; omega
  constructor
  intro i low
  have eq : (tailWord H g).length = g := by
    simp only [tailWord,List.length_append,size,List.length_cons,List.length_nil]
    omega
  rw [eq] at low ⊢
  by_cases lt : i < g-1
  · have cur := z.seek i (by omega)
    rw [len] at cur
    rw [digitSuffix lt t,←cur]
    unfold atRev tailWord
    rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt lt]
  rw [show i = g-1 by omega,show g-1-(g-1) = 0 by omega]
  unfold atRev tailWord
  rw [List.getElem?_append_right (by omega),size,Nat.sub_self]
  simp [digits]
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma makeScript (gate : Gate w C f O) (x : binary w A C X Y g)
    (p : Passage w A C e f c a g) : Script w f X O Y a g (digits w A C X g) := by
  have := p.pos
  refine ⟨by simp [digits],by simp [digits],fun _ l t => digitAt l t,?_⟩
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl|l
  · rw [Nat.add_zero,h.gate_label gate p.start]
    simp [digits,symbol]
  rcases hi.eq_or_lt with rfl|t
  · rw [h.gate_label gate p.stop]
    simp [digits,symbol]
  rw [show a+i = a+1+(i-1) by omega,p.self _ (by omega)]
  rcases digitAt (w:=w) (A:=A) (C:=C) (X:=X) l t with zero|two
  · rw [(digitLow l t).mp zero,zero]
    rfl
  rw [digitHigh x l t two,two]
  rfl
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {H : List ℕ}
def deadShorter (H : List ℕ) (T : List Tag) : Bool :=
  (List.range H.length).all fun b => !canPay (tailWord H b) T
def halfKey (H : List ℕ) : Bool :=
  let g := H.length
  (List.range g).all fun b =>
    decide (b < g/2) || !(List.range (g/2-1)).all
        (fun i => atRev H (g-2-i) == atRev H (b-2-i)) ||
      (b == g/2 && atRev H (g-1-b) == 2)
lemma bookEnds :
    deadShorter longA [PJO,PJL] = true ∧ deadShorter longB [PJO,PJL] = true ∧
    halfKey smallA = true ∧ halfKey smallB = true := by
  decide +kernel
lemma deadEnd {F : List Tag} (closed : deadShorter H F = true)
    (z : Occurs (digits w A C X n) H) (len : H.length = n)
    (l : 0 < g) (t : g < n) (p : Legal (digits w A C X g) g F) : False := by
  have s : (tailWord H g).length = g := by
    simp only [tailWord,List.length_append,List.length_take,List.length_cons,List.length_nil]
    omega
  have d := List.all_eq_true.mp closed g (List.mem_range.mpr (by omega))
  have u := (digitTail z len l t.le).payment (F:=F) (by rwa [s])
  rw [u] at d
  contradiction
lemma from_table (z : Occurs (digits w A C X n) H) (len : H.length = n)
    (l : i < g-1) (le : g ≤ n) :
    atRev H (g-2-i) = digits w A C X g (i+1) := by
  have cp := z.seek (g-2-i) (by omega)
  rw [len] at cp
  rw [cp,← digitSuffix (X:=X) (w:=w) (A:=A) (C:=C) (i:=g-2-i) (by omega) le,
    show g-1-(g-2-i) = i+1 by omega]
lemma key_half (forced : halfKey H = true) (z : Occurs (digits w A C X n) H)
    (len : H.length = n) (x : binary w A C X Y n) (pos : 0 < b) (lt : b < n) (sz : 2*t < n)
    (room : n-t-2 < b)
    (cp : ∀ i, i < n-t-2 → selfList w A C n i = selfList w A C b i) :
    CurlingComb.HasStep (selfList w A C n) (n-1) (n-b) ∧ selfList w A C n (b-1) = Y := by
  unfold halfKey at forced
  rw [len] at forced
  have agree : (List.range (n/2-1)).all
      (fun i => atRev H (n-2-i) == atRev H (b-2-i)) = true := by
    apply List.all_eq_true.mpr
    intro i hit
    have := List.mem_range.mp hit
    rw [beq_iff_eq,from_table z len (by omega) le_rfl,from_table z len (by omega) lt.le]
    unfold digits
    rw [ite_eq_right (by omega),ite_eq_right (by omega : ¬(i+1 = 0 ∨ i+1 = b)),Nat.add_sub_cancel,cp _ (by omega)]
  have d := List.all_eq_true.mp forced b (List.mem_range.mpr lt)
  simp only [agree,Bool.or_eq_true,Bool.and_eq_true,Bool.not_true,decide_eq_true_eq,beq_iff_eq,
    Bool.false_eq_true,or_false] at d
  obtain ⟨eq,high⟩ := d.resolve_left (by omega)
  rw [show n-1-b = n-2-(b-1) by omega,from_table z len (by omega) le_rfl,
    Nat.sub_add_cancel pos] at high
  refine ⟨?_,digitHigh x pos lt high⟩
  intro i u
  exact (cp i (by omega)).trans (self_shift lt.le i)
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
def MaxHigh (w : Line) (A C : Marker) (S : Row) (e : ℕ → ℤ) (Y : ℤ × Line)
    (t g : ℕ) : Prop :=
  ∀ i, t < countOf w A C S (weight e i) →
    token w A C S (weight e i) (t-1) = Y → countOf w A C S (weight e i) ≤ g
def CheapEnd (w : Line) (A C : Marker) (S : Row) (e : ℕ → ℤ) (y : ℕ) :=
  ∀ i n j x, weight e i = y → ForkAt w C (e i) (e (i+1)) (e n) (e (n+1)) j →
    LastOn w A C S e i x → e i+j < x
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma max_least (p : Passage w A C e f c a g) (pos : 0 < t) (lt : t < g)
    (z : selfList w A C g (t-1) = Y) (m : MaxHigh w A C S e Y t g) :
    Least (letters w f) digitLess (a+g) g := by
  intro i le _ same low
  let b := i-g
  have copy (k : ℕ) (l : k < g) : letters w f (a+k) = letters w f (b+k) := by
    have r := same (g-1-k) (by omega)
    rwa [show a+g-1-(g-1-k) = a+k by omega,show i-1-(g-1-k) = b+k by omega] at r
  have first : letters w f a = letters w f b := copy 0 p.pos
  obtain ⟨u,hit,_⟩ := h.cross_copy p.start first
  obtain ⟨r,rfl⟩ := h.cross_index hit
  have q := h.passage hit
  have l : g ≤ countOf w A C S (weight e r) := by
    by_contra! bad
    have s := copy _ bad
    rw [h.cross_same q.stop p.start] at s
    exact h.middle p (by have := q.pos; omega) (by omega) s
  have lab : token w A C S (weight e r) (t-1) = Y := by
    unfold token
    rw [← q.self _ (by omega),show b+1+(t-1) = b+t by omega,← copy _ lt,
      show a+t = a+1+(t-1) by omega,p.self _ (by omega),z]
  have more := m r (by omega) lab
  exact digit_ne low (by
    rw [show i = b+countOf w A C S (weight e r) by omega]
    exact h.cross_same q.stop p.stop)
lemma latePass (seen : CurlingWords.Present (weight e) y) :
    ∃ c a, weight e c = y ∧ Passage w A C e f c a (countOf w A C S y) ∧
      Offers w A f B a := by
  obtain ⟨N,offer⟩ := h.availableA
  obtain ⟨J,late⟩ := h.passage_late N
  obtain ⟨c,l,rfl⟩ := seen J
  obtain ⟨a,le,p⟩ := late c l
  exact ⟨c,a,rfl,h.passage p,fun i hi => offer i (le.trans hi)⟩
lemma read_preferred (gate : Gate w C f O) (hit : Known w f X)
    (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (pr : Preferred w C e z) (seen : CurlingWords.Present (weight e) z)
    (x : binary w A C X Y (countOf w A C S z)) :
    Supported w f A.len X O Y j k (digits w A C X (countOf w A C S z)) 1
      (countOf w A C S z) := by
  obtain ⟨c,a,tag,p,offer⟩ := h.latePass seen
  apply h.support (h.makeScript gate x p) p (by decide) p.pos gate hit lo hi
  intro i l t b d br
  obtain ⟨p',s,u,q,r,v⟩ := offer _ (by omega) b d br
  have := h.min_internal pr tag p (by omega : a < a+i) (by omega) v
  exact ⟨p',s,u,q,r,v,by omega⟩
lemma last_pass (p : Passage w A C e f c a g) :
    LastOn w A C S e c (f (a+g)) := by
  have d := h.cross_left p.stop
  refine ⟨?_,d.later,d.fromA,?_⟩
  · rw [← h.cross_pos p.start]
    exact h.trace.strict.monotone (by have := p.pos; omega)
  intro z l r
  exact le_of_not_gt fun t => d.empty _ l t r
lemma read_max (gate : Gate w C f O) (hit : Known w f X)
    (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (seen : CurlingWords.Present (weight e) y) (x : binary w A C X Y (countOf w A C S y))
    (pos : 0 < t) (lt : t < countOf w A C S y)
    (z : token w A C S y (t-1) = Y) (m : MaxHigh w A C S e Y t (countOf w A C S y) ∨ CheapEnd w A C S e y) :
    Supported w f A.len X O Y j k (digits w A C X (countOf w A C S y)) (countOf w A C S y)
      (countOf w A C S y) := by
  obtain ⟨c,a,tag,p,offer⟩ := h.latePass seen
  apply h.support (h.makeScript gate x p) p p.pos le_rfl gate hit lo hi
  intro i l t' b d br
  have eq := le_antisymm t' l
  subst i
  obtain ⟨p',s,u,q,r,v⟩ := offer _ (by omega) b d br
  have least : Least (letters w f) digitLess (a+countOf w A C S y) (countOf w A C S y) := by
    rcases m with yes|yes
    · exact h.max_least p pos lt z yes
    have ls := h.least_after p (by omega : a < a+countOf w A C S y) le_rfl (by
      intro i d fo late
      have := yes _ _ _ _ tag fo (h.last_pass p)
      omega)
    simpa using ls
  have := h.internal p (by omega : a < a+countOf w A C S y) le_rfl (by simpa using least) v
  exact ⟨p',s,u,q,r,v,by omega⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {H : List ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma knownA (i : ℕ) (m : ℕ) (l : m < countOf w A C S (weight e i)-1) :
    Known w f (token w A C S (weight e i) m) := by
  have := h.inc.monotone (Nat.zero_le i)
  have hit := (h.visit i).1.fromA
  obtain ⟨a,r⟩ := index_of h.trace hit (by have := h.first; omega)
  let g := fun b => f (a+b)
  have tr : Trace w A g := ⟨fun b => by
    dsimp [g]
    rw [show a+(b+1) = a+b+1 by omega]
    exact h.trace.step _⟩
  have u : LiveSpan w A C (g 0) (e (i+1)) := by
    dsimp [g]
    rw [r]
    exact h.visit i
  have eq : countOf w A C S (weight e i) = depth w A (g 0) (e (i+1)) := by
    dsimp [g]
    rw [r,h.count_val]
  unfold token
  rw [eq] at l ⊢
  refine ⟨a+m,?_⟩
  rw [spell h.layout.best.toBestPair u tr m l]
  change literalStep w (f (a+m)) (f (a+m+1)) = literalStep w (f (a+m)) (f (a+(m+1)))
  rw [add_assoc]
lemma key_death (pr : Preferred w C e z) (gate : Gate w C f O) (high : BreakAt O Y j)
    (x : binary w A C X Y (countOf w A C S z)) (d : Key w C e B z t b) (lt : b < z)
    (sz : 2*countOf w A C S t < countOf w A C S z)
    (occ : Occurs (digits w A C X (countOf w A C S z)) H)
    (len : H.length = countOf w A C S z) (er : halfKey H = true) : False := by
  obtain ⟨n,d,rfl⟩ := d
  obtain ⟨u,r,s,g⟩ := h.keyHit d
  obtain ⟨room,cp⟩ := h.key_agree g
  have less : countOf w A C S (weight e n) < countOf w A C S z := by
    rw [←g.base,h.count_lt,g.base]
    exact lt
  obtain ⟨per,tag⟩ := key_half er occ len x (h.count_pos n) less sz room cp
  obtain ⟨u,contra⟩ := h.lower_split gate pr (i:=n) rfl lt per
  unfold token at contra
  rw [tag] at contra
  exact contra.anti high
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h

/- Excluding a preferred return of maximal length -/

lemma selectedBound (pick : Selection w C e B 1 (weight e i) t (weight e n))
    (main : ForkAt w C (e n) (e (n+1)) (e i) (e (i+1)) s)
    (act : ForkAt w C (e n) (e (n+1)) (e b) (e (b+1)) j) : j ≤ s := by
  by_contra! bad
  have cmp : ForkAt w C (e b) (e (b+1)) (e i) (e (i+1)) s := by
    refine ⟨h.step _,h.step _,main.nn,by have := act.before; omega,main.before,?_,
      (act.common _ main.nn bad).symm.trans main.high,main.low⟩
    intro x l r
    exact (act.common _ l (r.trans bad)).symm.trans (main.common _ l r)
  obtain ⟨m,g,eq⟩ := pick
  have f := h.moveFork act (x:=m) (y:=b) eq.symm rfl
  obtain ⟨p,u,r,q,win,tag,_⟩ := g.unique _ _ f (h.forkPrice cmp).le
  have := win.pay.shift
  have := forkUnique (h.moveFork win.fork eq tag) main
  omega
lemma clipEnd (d : F3Trace.Window w C e n j p s u B q 1)
    (bound : ∀ b k, ForkAt w C (e n) (e (n+1)) (e b) (e (b+1)) k → k ≤ s) :
    CheapEnd w A C S e (weight e n) := by
  intro i b k x eq f last
  have le := bound b k (h.moveFork f eq rfl)
  have l := h.moveFork d.fork (x:=i) (y:=n-q) eq.symm rfl
  have sm := h.higher d
  rw [←eq] at sm
  obtain ⟨y,t,c,a⟩ := h.layout.split (h.step (n-q)) (h.step i)
    (h.late _) (h.late _) (h.less sm) l.common.flip
  have last' : y ≤ x := by
    by_contra! bad
    have := last.last _ bad a
    have := h.layout.best.right.pos
    omega
  omega
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
lemma Stream.repoint (h : Stream w A C R S B M L e) (lt : weight e i < weight e n)
    (eq : weight e i = weight e a) (v : Restored w (e (i+1)) (e (n+1)) k) :
    Restored w (e (a+1)) (e (n+1)) k := by
  have other := lt_of_eq_of_lt eq.symm lt
  obtain ⟨cp,low⟩ := h.transport lt other eq v
  refine ⟨v.pos,cp,low,?_⟩
  intro d high tail
  have short : d < e (a+1)-e a+C.len := by
    by_contra! bad
    have := (h.step a).span h.layout.best.right
    have := h.layout.best.right.pos
    have := h.less other
    have g := (h.step a).start.copy tail (by omega) (by omega)
    have := (h.step n).first _ (by omega) g
    omega
  have changeA := h.layout.transferShort (h.step a) (h.step i) (h.late _) (h.late _)
    ((h.literal _ _).mpr eq.symm).1 short.le
  exact v.maximal d high (changeA.flip.trans tail)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma fullK (gate : Gate w C f O) (d : SplitAt w C e m z n i b j)
    (seen : CurlingWords.Present (weight e) z) :
    SuffixAt w f O (incoming w A C S z) (S.span+((m:ℤ)-j-(z:ℤ))) := by
  obtain ⟨c,lo,tag⟩ := seen 1
  have lt : weight e c < weight e b := lt_of_eq_of_lt (tag.trans d.source.symm) d.lt
  have rest := h.repoint d.lt (d.source.trans tag.symm) d.offset
  have top := h.above lt rest
  have := h.layout.best.left.pos
  obtain ⟨a,u⟩ := h.enter (show 0 < c from lo)
  obtain ⟨v,y,gap,lab⟩ := h.prior lt
  have size := (h.visit c).1.later
  have cross := h.cross_pos u
  have base := (h.val b).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) d.base)
  have src := (h.val c).symm.trans (congrArg (fun x : ℕ => (x:ℤ)) tag)
  have p := cut_suffix rest (d:=e (c+1)-(e c+S.span)) (by omega) (by omega)
  rw [show e (c+1)-(e (c+1)-(e c+S.span)) = f (a+1) by omega,
    show e (b+1)-(e (c+1)-(e c+S.span)) = f (v+1) by omega,
    show e (b+1)-e b-j-(e (c+1)-(e c+S.span)) = S.span+((m:ℤ)-j-(z:ℤ)) by omega] at p
  rw [tag] at lab
  have ne := h.no_self_gate gate y
  exact ⟨fun eq => ne (lab.trans eq.symm),a,v,h.gate_label gate u,lab,p⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma pass_depth (p : Passage w A C e f c a g) (l : a < i) (hi : i ≤ a+g)
    (eq : a+g+1-i = countOf w A C S (weight e b)) :
    e (c+1)-f i = (weight e b:ℤ)-S.span := by
  have u := (h.between p.start p.stop).2 i l hi
  have depth_ := (h.ends_left p.start p.stop l hi).trans (eq.trans (h.count_val b))
  have := (depth_eq h.layout.best.toBestPair.flip u (h.visit b)).mp depth_
  have := h.val b
  omega
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma pay_in (gate : Gate w C f O) (d : FirstPay w C e B z z m) :
    ∃ j, BreakAt O (token w A C S m (countOf w A C S z-1)) j ∧
      SuffixAt w f O (incoming w A C S z) (O.1-j) := by
  obtain ⟨a,_,_,_,_,p,rfl,rfl,_⟩ := d.pay
  exact h.upper_split gate p
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma leastSelected (p : Passage w A C e f c a (countOf w A C S m))
    (tag : weight e c = m) (pick : Selection w C e B 1 (weight e b) z m)
    (main : ForkAt w C (e c) (e (c+1)) (e b) (e (b+1)) s)
    (lo : countOf w A C S (weight e b) < i) (hi : i ≤ countOf w A C S m) :
    Least (letters w f) digitLess (a+i) (a+i-a) := by
  apply h.least_after p (by omega) (by omega)
  intro n j cmp le
  have bound := h.selectedBound (by rwa [tag] : Selection w C e B 1 (weight e b) z (weight e c)) main cmp
  have lower := h.trace.strict.monotone (by omega : a+1 ≤ a+i)
  rw [h.cross_pos p.start] at lower
  have upper := (h.trace.strict.monotone (by omega : a+i ≤ a+countOf w A C S m)).trans_lt p.stop.1
  have bad := (h.read_return main.common main.before lower upper (by omega)
    (h.trace.step _).start).2.1
  rw [tag,h.ends_left p.start p.stop (by omega) (by omega)] at bad
  omega
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma completeSplit (win : F3Trace.Window w C e n j p s u B q 0)
    (cmp : weight e (n-q) = m) (src : weight e (n-3*q) = z) :
    SplitAt w C e m z n (n-3*q) (n-q) s :=
  ⟨win.fork,src,cmp,h.completeLess win,
    win.completeFrom h.layout.actual h.good rfl (by have := win.fits; omega)⟩
end Stream

lemma prefix_token (p : RiseAt w A C S z m) (l : i < countOf w A C S z-1) :
    token w A C S m i = token w A C S z i := by
  have := p.lt
  unfold token
  rw [self_shift (z:=countOf w A C S m) p.lt.le]
  exact p.per i (by omega)
end Isolated

namespace Isolated
open CurlingWords

structure MiddleCase (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r a b y : ℕ) : Prop where
  rise : FirstRise w C e B M z m m
  lower : z < r
  upper : r < m
  present : Present (weight e) r
  unique : ∀ i, z < weight e i → weight e i < m → weight e i = r
  keys : ∀ u, Low (weight e) z u → ∃ d, Low (weight e) z d ∧ Key w C e B z u d
  onto : ∀ d, Low (weight e) z d → ∃ u, Low (weight e) z u ∧ Key w C e B z u d
  small : Low (weight e) z a
  minimum : ∀ u, Low (weight e) z u → a ≤ u
  target : Low (weight e) z b
  exit : Low (weight e) z y
  select : Selection w C e B 0 m r b
  key : Key w C e B z a b
  clip : ∃ n j p s f q, F3Trace.Window w C e n j p s f B q 1 ∧
    weight e (n - q) = a ∧ weight e (second n q) = z ∧ weight e n = y ∧
    ∃ i, weight e i = z ∧ ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) j

def MiddleCaseSpec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r a b y : ℕ) : Prop :=
  (FirstRiseSpec w C e B M z m m) ∧
  (z < r) ∧
  (r < m) ∧
  (Present (weight e) r) ∧
  (∀ i, z < weight e i → weight e i < m → weight e i = r) ∧
  (∀ u, Low (weight e) z u → ∃ d, Low (weight e) z d ∧ KeySpec w C e B z u d) ∧
  (∀ d, Low (weight e) z d → ∃ u, Low (weight e) z u ∧ KeySpec w C e B z u d) ∧
  (Low (weight e) z a) ∧
  (∀ u, Low (weight e) z u → a ≤ u) ∧
  (Low (weight e) z b) ∧
  (Low (weight e) z y) ∧
  (SelectionSpec w C e B 0 m r b) ∧
  (KeySpec w C e B z a b) ∧
  (∃ n j p s f q, F3Trace.WindowSpec w C e n j p s f B q 1 ∧
    weight e (n - q) = a ∧ weight e (second n q) = z ∧ weight e n = y ∧
    ∃ i, weight e i = z ∧ ForkAtSpec w C (e n) (e (n + 1)) (e i) (e (i + 1)) j)

lemma MiddleCase.iff_spec (w : Line) (C : Marker) (e : ℕ → ℤ) (B M : ℤ)
    (z m r a b y : ℕ) :
    MiddleCase w C e B M z m r a b y ↔ MiddleCaseSpec w C e B M z m r a b y := by
  unfold MiddleCaseSpec
  simp only [← FirstRise.iff_spec, ← Key.iff_spec, ← Selection.iff_spec,
    ← F3Trace.Window.iff_spec, ← ForkAt.iff_spec]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩

end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
abbrev fiveCode := [0,2,0,0,1]
def wideEarly (r : ℕ) (u : Bool) : List Tag :=
  if r = 0 then if u then [CLO,CLJ] else [CLO]
  else if u then [PLO,PLJ,PJL,PJO] else [PLO,PJL,PJO]
def wideLate (r : ℕ) (u : Bool) : List Tag :=
  if u then [PJO,PJL] else if r = 0 then [PJO,PJL,CLJ,PLJ] else [PJO,PJL,PLJ]
def wideAnswers (r : ℕ) (u : Bool) : List (List ℕ) :=
  if r = 0 then if u then [longB] else [smallB,fiveCode]
  else if u then [longA] else [smallA]
set_option maxHeartbeats 2000000 in
lemma wideCert :
    cert [PLO,PLJ,PJL,PJO] [PJO,PJL] [longA] 11 [1] = true ∧
    cert [PLO,PJL,PJO] [PJO,PJL,PLJ] [smallA] 11 [1] = true ∧
    cert [CLO] [PJO,PJL,CLJ,PLJ] [smallB,fiveCode] 11 [1] = true ∧
    canPay fiveCode [PJO,PJL,CLJ] = false := by
  decide +kernel
lemma widePaths (d : Route v 1 n (wideEarly r c₀) (wideLate r c₀)) (st : v 0 = 1) (pos : 0 < n) :
    EndsAs v n (wideAnswers r c₀) := by
  unfold wideEarly wideLate wideAnswers at *
  by_cases eq : r = 0
  · simp only [eq,if_true] at *
    cases c₀
    · exact d.first st pos wideCert.2.2.1
    exact d.first st pos first_table.2.2.1
  simp only [ite_eq_right eq] at *
  cases c₀
  · exact d.first st pos wideCert.2.1
  exact d.first st pos wideCert.1
lemma wideHead (p : Charge w f A.len X X O j r)
    (ok : Charge w f A.len X X Y j r → c₀ = true) :
    covered w f A.len X O Y j (wideEarly r c₀) := by
  intro b mem paid
  have flag : b.1 = r := by
    rcases p.clip with m|m <;> rcases paid.clip with u|u <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> subst r
  · cases c₀ <;> decide
  · rw [ok paid]; decide
  · cases c₀ <;> decide
  · rw [ok paid]; decide
  · cases c₀ <;> decide
  cases c₀ <;> decide
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma wideTail (nn : 0 ≤ j) (b : BreakAt X O k) (lt : j < k)
    (p : Charge w f A.len X X O j r) (ok : c₀ = true → Charge w f A.len X X Y j r) :
    covered w f A.len X O Y k (wideLate r c₀) := by
  intro t mem paid
  have no (a : Charge w f A.len X X O k r) := lt.ne (h.offset_same p a)
  have one (a : Charge w f A.len X X Y k r) : c₀ = false := by
    cases c₀ with
    | false => rfl
    | true => exact (lt.ne (h.offset_same (ok rfl) a)).elim
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · have := (show Charge w f A.len X X O k 0 from paid).clip
    have eq : r = 0 := by rcases p.clip with z|z <;> omega
    subst r
    exact (no paid).elim
  · have := (show Charge w f A.len X X Y k 0 from paid).clip
    have eq : r = 0 := by rcases p.clip with z|z <;> omega
    subst r
    rw [one paid]
    decide
  · rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · have eq := h.suffix_unique p.suffix paid.suffix
      change X.1-j+0 = X.1-k+X.1 at eq
      have := b.short
      omega
    exact (no paid).elim
  · rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩
    · cases c₀ with
      | false => decide
      | true =>
        have eq := h.suffix_unique (ok rfl).suffix paid.suffix
        change X.1-j+0 = X.1-k+X.1 at eq
        have := b.short
        omega
    rw [one paid]
    decide
  · rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩ <;> cases c₀ <;> decide
  rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩ <;> cases c₀ <;> decide
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}

structure FiveRead (w : Line) (A C : Marker) (f : ℕ → ℤ) (X O Y : ℤ × Line)
    (j k : ℤ) (g : ℕ) : Prop where
  len : g = 5
  book : Occurs (digits w A C X g) fiveCode
  order : j < k
  start : Charge w f A.len X X O j 0
  tail : Charge w f A.len X X Y k 1
lemma fivePaid (sup : Supported w f A.len X O Y j k v 1 g)
    (l : fiveCode.length = g) (txt : Occurs v fiveCode)
    (cl : covered w f A.len X O Y k (wideLate 0 false)) :
    Charge w f A.len X X Y k 1 := by
  by_contra bad
  have stop : covered w f A.len X O Y k [PJO,PJL,CLJ] := by
    intro t mem p
    have got := cl t mem p
    change t ∈ [PJO,PJL,CLJ,PLJ] at got
    simp only [List.mem_cons,List.not_mem_nil,or_false] at got
    rcases got with rfl|rfl|rfl|rfl
    · decide
    · decide
    · decide
    exact (bad p).elim
  have e := txt.payment (F:=[PJO,PJL,CLJ]) (by rw [l]; exact sup.gives le_rfl stop sup.stop)
  exact Bool.false_ne_true (wideCert.2.2.2.symm.trans e)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma fiveRead (lo : BreakAt X O k) (hi : BreakAt O Y j)
    (sup : Supported w f A.len X O Y j k (digits w A C X g) 1 g)
    (short : Supported w f A.len X O Y j k (digits w A C X n) n n)
    (lt : n < g) (high : ∃ i, i < g ∧ digits w A C X g i = 2)
    (kill : ∀ H, halfKey H = true → Occurs (digits w A C X g) H → H.length = g → False) :
    FiveRead w A C f X O Y j k g := by
  classical
  obtain ⟨jk,r,p⟩ := sup.first_high rfl high
  let u := decide (Charge w f A.len X X Y j r)
  have ok : Charge w f A.len X X Y j r ↔ u = true := by simp [u]
  have tail := h.wideTail hi.nn lo jk p ok.mpr
  obtain ⟨H,mem,len,read⟩ := widePaths (sup.route (wideHead p ok.mp) tail (by decide))
    sup.first sup.pos
  by_cases yes : u = true
  · have dead : deadShorter H [PJO,PJL] = true := by
      rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rw [yes] at mem <;>
        simp only [wideAnswers,if_true,if_false,one_ne_zero,List.mem_singleton] at mem <;> subst H
      · exact bookEnds.2.1
      exact bookEnds.1
    rw [yes] at tail
    exact (deadEnd dead read len short.pos lt (short.gives le_rfl tail short.stop)).elim
  have no : u = false := Bool.eq_false_iff.mpr yes
  rw [no] at mem tail
  rcases p.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · change H ∈ [smallB,fiveCode] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact (kill _ bookEnds.2.2.2 read len).elim
    exact ⟨len.symm,read,jk,p,fivePaid sup len read tail⟩
  change H ∈ [smallA] at mem
  rw [List.mem_singleton] at mem
  subst H
  exact (kill _ bookEnds.2.2.1 read len).elim
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k d : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}

structure FiveSetup (w : Line) (A C : Marker) (S : Row) (f : ℕ → ℤ)
    (z a y : ℕ) (O X Y : ℤ × Line) (j k : ℤ) : Prop where
  gate : Gate w C f O
  lo : BreakAt X O k
  hi : BreakAt O Y j
  pos : 0 < countOf w A C S a
  middle : countOf w A C S a < countOf w A C S y
  bigger : countOf w A C S y < countOf w A C S z
  short : 2*countOf w A C S a < countOf w A C S z
  base : token w A C S z (countOf w A C S a-1) = X
  step : token w A C S y (countOf w A C S a-1) = Y
  co : SuffixAt w f O (incoming w A C S z) (O.1-j)
  two : binary w A C X Y (countOf w A C S z)
  read : FiveRead w A C f X O Y j k (countOf w A C S z)
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (mc : MiddleCase w C e B M z m r a b y)
include mc
lemma fiveSetup : ∃ O X Y j k, FiveSetup w A C S f z a y O X Y j k := by
  obtain ⟨n,j,p,s,u,q,win,rfl,second',rfl,i,tag,fo⟩ := mc.clip
  obtain ⟨O,gate⟩ := h.gate_exists
  have row := mc.rise.row
  have key := mc.key
  have lower := mc.exit.2
  obtain ⟨_,_,ey⟩ := mc.onto _ mc.exit
  have proper : CheapEnd w A C S e (weight e n) := by
    apply h.clipEnd win
    intro c k act
    obtain ⟨i',tag',p'⟩ := h.keyedSplit ey row.toPreferred act
    have := forkUnique (h.moveFork p' (x:=n) (y:=i) rfl (tag'.trans tag.symm)) fo
    have := win.pay.shift
    omega
  have fork := h.clipped_fork win fo (by rwa [tag])
  rw [tag] at fork
  unfold TripFork at fork
  have two := ForkList.two fork (h.key_step key mc.target.2)
  have small := h.higher win
  obtain ⟨d,hi,ak⟩ := h.upper_split gate win
  rw [second'] at ak
  obtain ⟨k,lo⟩ := h.lower_split gate row.toPreferred (i:=n-q) rfl
    (small.trans lower) fork.outer
  have known : Known w f (token w A C S z (countOf w A C S (weight e (n-q))-1)) := by
    have := fork.short
    have := fork.pos
    rw [←tag] at *
    exact h.knownA i _ (by omega)
  let X := token w A C S z (countOf w A C S (weight e (n-q))-1)
  let Y := token w A C S (weight e n) (countOf w A C S (weight e (n-q))-1)
  have x : binary w A C X Y (countOf w A C S z) := by
    intro m l
    dsimp only [X,Y,token]
    rw [self_shift fork.bigger.le]
    exact two m l
  have tiny := h.read_max gate known lo hi (row.present n) (x.take fork.bigger.le)
    fork.pos fork.middle rfl (Or.inr proper)
  have full := h.read_preferred gate known lo hi row.toPreferred row.minimum x
  refine ⟨O,X,Y,d,k,gate,lo,hi,fork.pos,fork.middle,fork.bigger,fork.short,rfl,rfl,ak,x,
    h.fiveRead lo hi full tiny fork.bigger ?_ ?_⟩
  · let t := countOf w A C S (weight e (n-q))-1
    have := fork.pos
    have := fork.middle
    have := fork.bigger
    refine ⟨t+1+(countOf w A C S z-countOf w A C S (weight e n)),
      by unfold t; omega,(digitAt (by omega) (by unfold t; omega)).resolve_left ?_⟩
    intro bad
    have eq := (digitLow (by omega) (by unfold t; omega)).mp bad
    rw [show t+1+(countOf w A C S z-countOf w A C S (weight e n))-1=
      t+(countOf w A C S z-countOf w A C S (weight e n)) by omega] at eq
    exact fork.diff eq.symm
  intro H dead occ len
  exact h.key_death row.toPreferred gate hi x key mc.target.2 fork.short occ len dead
end ATape
end Isolated

namespace Isolated
open CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L j k s : ℤ}
variable {e : ℕ → ℤ} {a b i m n r t u v y z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma keyedAside (d : MiddleCase w C e B M z m r a b y)
    (low : weight e n < z) (tag : weight e i = z)
    (first : ForkAt w C (e n) (e (n + 1)) (e i) (e (i + 1)) k)
    (cp : w (e n + k) = w (e t + k))
    (f : ForkAt w C (e n) (e (n + 1)) (e t) (e (t + 1)) s) : False := by
  obtain ⟨_,_,key⟩ := d.onto _ ⟨d.rise.row.present _,low⟩
  obtain ⟨l,eq,g⟩ := h.keyedSplit key d.rise.row.toPreferred f
  have off := F3Trace.forkUnique first (h.moveFork g (x := n) (y := i) rfl (eq.trans tag.symm))
  subst s
  have := f.high
  have := f.low
  omega

theorem middleWindow (d : MiddleCase w C e B M z m r a b y)
    (nr : weight e n = r) (ty : weight e t = y) (tag : weight e i = z)
    (base : ForkAt w C (e t) (e (t + 1)) (e i) (e (i + 1)) k)
    (fo : ForkAt w C (e n) (e (n + 1)) (e t) (e (t + 1)) j) (lt : k < j) :
    ∃ l p f q c, F3Trace.Window w C e l j p j f B q c ∧
      weight e l = r ∧ weight e (l - q) = y := by
  obtain ⟨K,off⟩ := h.offers
  obtain ⟨l,late,hit⟩ := d.present K
  have main := h.moveFork fo (x := l) (y := t) (nr.trans hit.symm) rfl
  obtain ⟨p,s,f,q,c,win⟩ := off _ late t j main
  have shift := win.pay.shift
  have early := lt.trans_le shift
  have low := lt_of_eq_of_lt ty d.exit.2
  have cp := (win.fork.common _ base.nn early).symm.trans (main.common _ base.nn lt)
  have split : ForkAt w C (e (l - q)) (e (l - q + 1)) (e i) (e (i + 1)) k := by
    refine ⟨h.step _,h.step _,base.nn,by have := win.fork.before; omega,base.before,?_,
      cp.trans base.high,base.low⟩
    intro u lo hi
    exact (win.fork.common _ lo (hi.trans early)).symm.trans
      ((main.common _ lo (hi.trans lt)).trans (base.common _ lo hi))
  have small : weight e (l - q) < z := by
    rcases lt_trichotomy (weight e (l - q)) z with lo|eq|gt
    · exact lo
    · exact False.elim (d.rise.row.least _ _ _ split eq)
    rcases (d.rise.row.top (l - q)).eq_or_lt with top|below
    · have l' : LateSplit w C e (weight e i) (weight e (l - q)) := by
        rw [tag,top]
        exact d.rise.pick.late
      have late' := h.lateAt l' split
      exact False.elim (low.not_ge (tag.ge.trans (h.clippedHigher base late').le))
    have eq := d.unique _ gt below
    exact False.elim (h.coding.different win.fork (hit.trans eq.symm))
  have same : weight e (l - q) = weight e t := by
    by_contra ne
    have diff : e (l - q + 1) - e (l - q) ≠ e (t + 1) - e t := by
      rw [← h.val,← h.val]
      omega
    obtain ⟨_,_,left|right⟩ := h.layout.fork (h.step _) (h.step _) (h.late _) (h.late _) diff
    · exact h.keyedAside d small tag split cp left
    exact h.keyedAside d low tag base cp.symm right
  have eq := F3Trace.forkUnique (h.moveFork win.fork (x := l) (y := t) rfl same) main
  subst s
  exact ⟨l,p,f,q,c,win,hit,same.trans ty⟩
end Stream
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
namespace FiveSetup
variable (d : FiveSetup w A C S f z a y O X Y j k)
include d
lemma ne : X ≠ Y := digit_ne (d.lo.chain d.hi).2.less
lemma lettersAt (l : i < g-1) (le : g ≤ 5) :
    selfList w A C g i = if g = i+3 then Y else X := by
  have len := d.read.len
  have a := from_table d.read.book (show fiveCode.length = countOf w A C S z from len.symm)
    l (by omega)
  split
  · have : g-2-i = 1 := by omega
    rw [this] at a
    exact digitHigh (d.two.take (by omega)) (by omega) (by omega) a.symm
  have : atRev fiveCode (g-2-i) = 0 := by
    rcases show g-2-i = 0 ∨ g-2-i = 2 ∨ g-2-i = 3 by omega with e|e|e <;> rw [e] <;> rfl
  rw [this] at a
  exact (digitLow (by omega) (by omega)).mp a.symm
lemma firstBound
    (lo : countOf w A C S (weight e n) < countOf w A C S z)
    (room : countOf w A C S z - countOf w A C S a - 2 < countOf w A C S (weight e n))
    (cp : ∀ i, i < countOf w A C S z - countOf w A C S a - 2 →
      selfList w A C (countOf w A C S z) i = selfList w A C (countOf w A C S (weight e n)) i) :
    countOf w A C S a = 2 ∧
      (countOf w A C S (weight e n) = 2 ∨ countOf w A C S (weight e n) = 4) := by
  have l := d.read.len
  have := d.short
  have := d.pos
  have u := cp 0 (by omega)
  rw [d.lettersAt (by omega) (by omega),d.lettersAt (by omega) (by omega)] at u
  have := d.ne
  have ex : countOf w A C S (weight e n) ≠ 3 := by split_ifs at u <;> first | omega | contradiction
  by_cases v : countOf w A C S a = 2
  · exact ⟨v,by omega⟩
  have w' := cp 1 (by omega)
  rw [d.lettersAt (by omega) (by omega),d.lettersAt (by omega) (by omega)] at w'
  split_ifs at w' <;> first | omega | contradiction
lemma four (two : countOf w A C S a = 2) : countOf w A C S y = 4 := by
  have l := d.read.len
  have := d.middle
  have := d.bigger
  have t := d.step
  unfold token at t
  rw [d.lettersAt (by omega) (by omega)] at t
  split at t
  · omega
  exact (d.ne t).elim
end FiveSetup

namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
variable (mc : MiddleCase w C e B M z m r a b y)
include mc
lemma fiveCounts (d : FiveSetup w A C S f z a y O X Y j k) :
    countOf w A C S a = 2 ∧ countOf w A C S y = 4 ∧
      (countOf w A C S b = 2 ∨ countOf w A C S b = 4) := by
  obtain ⟨n,key,eq⟩ := mc.key
  obtain ⟨i,t,s,u⟩ := h.keyHit key
  obtain ⟨room,cp⟩ := h.key_agree u
  have l := (h.count_lt n t).mpr (by rw [u.base,eq]; exact mc.target.2)
  rw [u.base] at l
  obtain ⟨two,both⟩ := d.firstBound l room cp
  rw [eq] at both
  exact ⟨two,d.four two,both⟩
end ATape
end Isolated

namespace Isolated
open Alternating F1Rows CurlingRotation F3Trace CurlingDecisions CurlingLeast CurlingWords CurlingComb
variable {w : Line} {A C : Marker} {B M L j p s u k : ℤ}
  {e f : ℕ → ℤ} {R S : Row} {i n q t z b y g m : ℕ} {O X Y Z : ℤ × Line}
variable {v : ℕ → ℕ} {r a l c : ℕ}
variable {a' b' t' m' : ℕ}
variable {H : List ℕ} {c₀ : Bool}
variable {x x' : ℤ}
def Spot (w : Line) (A C : Marker) (S : Row) (e f : ℕ → ℤ) (z i : ℕ) (x : ℤ) :=
  ∃ n a, weight e n = z ∧ Passage w A C e f n a (countOf w A C S z) ∧ f (a+1+i) = e n+x
def Piece (w : Line) (e : ℕ → ℤ) (z : ℕ) (x : ℤ) (X : ℤ × Line) :=
  ∃ n, weight e n = z ∧ 0 ≤ x ∧ ∀ u, 0 ≤ u → u < X.1 → w (e n+(x+u)) = X.2 u
lemma Spot.step (pos : Spot w A C S e f z i x) (l : i < countOf w A C S z-1)
    (eq : token w A C S z i = X) : Spot w A C S e f z (i+1) (x+X.1) := by
  obtain ⟨n,a,t,p,c⟩ := pos
  have size := litSize ((p.self _ l).trans eq)
  exact ⟨n,a,t,p,by rw [←add_assoc]; omega⟩
namespace ATape
variable (h : ATape w A C R S B M L e f)
include h
lemma startSpot (seen : CurlingWords.Present (weight e) z) :
    Spot w A C S e f z 0 S.span := by
  obtain ⟨n,a,t,p,_⟩ := h.latePass seen
  exact ⟨n,a,t,p,h.cross_pos p.start⟩
lemma spotPiece (pos : Spot w A C S e f z i x) (l : i < countOf w A C S z-1)
    (eq : token w A C S z i = X) : Piece w e z x X := by
  obtain ⟨n,a,t,p,c⟩ := pos
  have := (h.within p (by omega : a < a+1+i) (by omega)).1
  refine ⟨n,t,by omega,?_⟩
  intro u lo hi
  rw [← add_assoc,← c]
  exact litDigit ((p.self _ l).trans eq) lo hi
lemma spotEnd (gate : Gate w C f O) (pos : Spot w A C S e f z i x)
    (l : i+1 = countOf w A C S z) : Piece w e z x O ∧ (z:ℤ) = x+O.1-S.span := by
  obtain ⟨n,a,t,p,c⟩ := pos
  rw [show a+1+i = a+countOf w A C S z by omega] at c
  have eq := h.gate_label gate p.stop
  have := h.cross_pos p.stop
  have := litSize eq
  have := h.val n
  have := (h.trace.strict.monotone (by omega : a+1 ≤ a+countOf w A C S z))
  have := p.start.2.1
  refine ⟨⟨n,t,by omega,?_⟩,by omega⟩
  intro u lo hi
  rw [←add_assoc,←c]
  exact litDigit eq lo hi
lemma spotDiff (pos : Spot w A C S e f z i x) (seen : CurlingWords.Present (weight e) y)
    (eq : countOf w A C S z = i+countOf w A C S y) : (z:ℤ)-y = x-S.span := by
  obtain ⟨n,a,t,p,c⟩ := pos
  obtain ⟨b,_,tag⟩ := seen 0
  have hb := h.count_pos b
  rw [tag] at hb
  have := h.pass_depth p (by omega : a < a+1+i) (by omega) (b:=b) (by rw [tag]; omega)
  have := h.val n
  omega
end ATape
end Isolated


end OMA.CurlingR3H1R1H2R1H3
