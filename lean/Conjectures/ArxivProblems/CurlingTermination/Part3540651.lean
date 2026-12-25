import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3540650
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354065, Apache-2.0. -/
namespace OMA.CurlingR3H2R1H1
section
namespace F1Rows
namespace Projection

/- Excluding a return strictly between the preferred label and its first rise -/

def tag (A C : Marker) (v : Bool) : Marker := if v then C else A
variable {w : Line} {A C : Marker} {b b' : Bool} {x y : ℕ → Bool} {e f : ℕ → ℤ}
  {i j m n k : ℕ} {a c d r t u v : ℤ}
lemma hard (g : EndPair w A C) (b : Bool) : HardEnd w (tag A C b) := by
  cases b
  · exact g.left
  · exact g.right
lemma same (g : EndPair w A C) (p : (tag A C b).ends w t)
    (q : (tag A C b').ends w t) : b = b' := by
  have pa := g.left.pos
  have pc := g.right.pos
  cases b <;> cases b'
  · rfl
  · have := g.apart t t p q
    omega
  · have := g.apart t t q p
    omega
  · rfl
lemma space (g : EndPair w A C) (p : (tag A C b).ends w t)
    (q : (tag A C b').ends w u) (lt : t < u) : t ≤ u-(tag A C b').len := by
  have pa := g.left.pos
  have pc := g.right.pos
  cases b <;> cases b'
  · exact g.left.distance p q lt
  · change t ≤ u-C.len
    have := g.apart t u p q
    omega
  · change t ≤ u-A.len
    have := g.apart u t q p
    omega
  · exact g.right.distance p q lt

structure Edge (w : Line) (A C : Marker) (b b' : Bool) (t u : ℤ) : Prop where
  left : (tag A C b).ends w t
  right : (tag A C b').ends w u
  lt : t < u
  gap : ∀ i, t < i → i < u → ∀ s, ¬ (tag A C s).ends w i

def taggedHit (w : Line) (A C : Marker) (b : Bool) (t : ℤ) :=
  if b then C.ends w t else A.ends w t

lemma taggedHit_iff (w : Line) (A C : Marker) (b : Bool) (t : ℤ) :
    (tag A C b).ends w t ↔ taggedHit w A C b t := by
  cases b <;> rfl

def EdgeSpec (w : Line) (A C : Marker) (b b' : Bool) (t u : ℤ) : Prop :=
  (taggedHit w A C b t) ∧
  (taggedHit w A C b' u) ∧
  (t < u) ∧
  (∀ i, t < i → i < u → ∀ s, ¬ taggedHit w A C s i)

lemma Edge.iff_spec (w : Line) (A C : Marker) (b b' : Bool) (t u : ℤ) :
    Edge w A C b b' t u ↔ EdgeSpec w A C b b' t u := by
  unfold EdgeSpec
  simp only [← taggedHit_iff]
  exact ⟨fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩,
    fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩

lemma Edge.copy (h : Edge w A C b b' t u) (g : EndPair w A C)
    (cp : Tail w w a c d) (lo : a-d ≤ t-(tag A C b).len) (hi : u ≤ a) :
    Edge w A C b b' (c-(a-t)) (c-(a-u)) := by
  have pos := (hard g b).pos
  have order := h.lt
  have room := space g h.left h.right order
  have left := h.left.copy cp lo (by omega)
  have right := h.right.copy cp (by omega) hi
  refine ⟨left,right,by omega,?_⟩
  intro i l r s hit
  have hold := space g left hit l
  have moved := hit.copy cp.flip (by omega) (by omega)
  exact h.gap _ (by omega) (by omega) s moved

structure Chain (w : Line) (A C : Marker) (e : ℕ → ℤ) (x : ℕ → Bool) (n : ℕ) : Prop where
  hit : ∀ i ≤ n, (tag A C (x i)).ends w (e i)
  edge : ∀ i < n, Edge w A C (x i) (x (i+1)) (e i) (e (i+1))
def size (A C : Marker) (e : ℕ → ℤ) (x : ℕ → Bool) (n : ℕ) : ℤ :=
  e n-e 0+(tag A C (x 0)).len
def lift (A C : Marker) (e : ℕ → ℤ) (x : ℕ → Bool) (n : ℕ) : Marker :=
  ⟨e n,size A C e x n⟩
def shift (e : ℕ → ℤ) (n : ℕ) (t : ℤ) (i : ℕ) : ℤ := t-(e n-e i)
namespace Chain
variable (h : Chain w A C e x n)
include h
lemma sub (le : m ≤ n) : Chain w A C e x m :=
  ⟨fun i hi => h.hit i (by omega),fun i hi => h.edge i (by omega)⟩
lemma strict (lt : i < j) (le : j ≤ n) : e i < e j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have last := (h.edge j (by omega)).lt
    rcases eq_or_lt_of_le (show i ≤ j by omega) with eq|low
    · subst i
      exact last
    exact lt_trans (ih low (by omega)) last
lemma mono (l : i ≤ j) (r : j ≤ n) : e i ≤ e j := by
  rcases eq_or_lt_of_le l with eq|lt
  · exact le_of_eq (congrArg e eq)
  exact (h.strict lt r).le
lemma room (g : EndPair w A C) (hi : i ≤ n) :
    e 0-(tag A C (x 0)).len ≤ e i-(tag A C (x i)).len := by
  by_cases zero : i = 0
  · rw [zero]
  have := (hard g (x 0)).pos
  have := space g (h.hit 0 (by omega)) (h.hit i hi) (h.strict (by omega) hi)
  omega
lemma cover (g : EndPair w A C) (atT : (tag A C b).ends w t)
    (lo : e 0-(tag A C (x 0)).len < t) (hi : t ≤ e n) :
    ∃ i ≤ n, e i = t ∧ x i = b := by
  induction n with
  | zero =>
    have eq : e 0 = t := by
      by_contra! ne
      have := space g atT (h.hit 0 le_rfl) (by omega)
      omega
    exact ⟨0,le_rfl,eq,same g (by rw [← eq]; exact h.hit 0 le_rfl) atT⟩
  | succ n ih =>
    by_cases low : t ≤ e n
    · obtain ⟨i,le,eq,key⟩ := ih (h.sub (by omega)) low
      exact ⟨i,by omega,eq,key⟩
    have eq : e (n+1) = t := by
      by_contra! ne
      exact (h.edge n (by omega)).gap t (by omega) (by omega) _ atT
    exact ⟨n+1,le_rfl,eq,same g (by rw [← eq]; exact h.hit _ le_rfl) atT⟩
lemma copy (g : EndPair w A C) (cp : (lift A C e x n).ends w t) :
    Chain w A C (shift e n t) x n := by
  change Tail w w (e n) t (e n-e 0+(tag A C (x 0)).len) at cp
  refine ⟨?_,?_⟩
  · intro i hi
    have := h.room g hi
    exact (h.hit i hi).copy cp (by omega) (h.mono hi le_rfl)
  intro i hi
  have := h.room g hi.le
  exact (h.edge i hi).copy g cp (by omega)
    (h.mono (show i+1 ≤ n by omega) le_rfl)
lemma lift_size (g : EndPair w A C) : 0 < (lift A C e x n).len := by
  have := (hard g (x 0)).pos
  have := h.mono (show 0 ≤ n by omega) le_rfl
  change 0 < e n-e 0+(tag A C (x 0)).len
  omega
end Chain
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection
variable {w : Line} {A C : Marker} {b b' : Bool} {R S : Row}
  {a c i j t u v B M L : ℤ}
lemma neg_tag (A C : Marker) (b : Bool) : tag C A (!b) = tag A C b := by
  cases b <;> rfl
lemma tag_live (g : LivePair w A C) (b : Bool) :
    LivePair w (tag A C b) (tag A C (!b)) := by
  cases b
  · exact g
  · exact g.flip
lemma Edge.flip (h : Edge w A C b b' t u) : Edge w C A (!b) (!b') t u := by
  refine ⟨by rw [neg_tag]; exact h.left,by rw [neg_tag]; exact h.right,h.lt,?_⟩
  intro i lo hi s hit
  exact h.gap i lo hi (!s) (by rwa [neg_tag C A s])
lemma Edge.self (h : Edge w A C b b t u) : ReturnTo w (tag A C b) t u :=
  ⟨⟨h.lt,h.right,fun i l e => le_of_not_gt (fun r => h.gap i l r b e)⟩,h.left⟩
lemma Edge.change (h : Edge w A C b (!b) t u) :
    Change w (tag A C b) (tag A C (!b)) t u :=
  ⟨⟨⟨h.lt,h.right,fun i l e => le_of_not_gt (fun r => h.gap i l r (!b) e)⟩,h.left⟩,
    fun i l r => h.gap i l r b⟩
lemma Edge.of_change (h : Change w A C t u) : Edge w A C false true t u := by
  refine ⟨h.fromA,h.hit,h.later,?_⟩
  intro i l r s hit
  cases s
  · exact h.empty i l r hit
  · exact (not_le_of_gt r) (h.first _ l hit)
lemma Edge.turn (h : Edge w A C false true t u) : Change w A C t u :=
  Edge.change (b := false) h
lemma Edge.direct (h : Edge w A C false true t u)
    (r : Ready w A C L) (hi : L ≤ u) : Direct w A C t u :=
  ⟨h.turn,(r.ac hi h.turn.toUntilEnd).2⟩
lemma Edge.slice (h : Edge w A C false false t u) (g : LivePair w A C)
    (r : Ready w A C L) (hi : L ≤ t) : ∃ c, Slice w A C t u c := by
  obtain ⟨c,p⟩ := g.oftenC.next t
  have lt := p.later
  have step := h.lt
  have cut : u < c := by
    have pc := g.right.pos
    have pa := g.left.pos
    have := g.apart _ _ h.right p.hit
    by_contra! small
    exact h.gap c lt (by omega) true p.hit
  exact ⟨c,r.ac (by omega) ⟨p,h.left⟩,h.self.toNextEnd,cut⟩
lemma Edge.bound (h : Edge w A C b b' t u) (g : LivePair w A C)
    (v : Actual w B M) : u-t < B := by
  have q := tag_live g b
  obtain ⟨c,atC⟩ := q.oftenC.next t
  have count : UntilEnd w (tag A C b) (tag A C (!b)) t c := ⟨atC,h.left⟩
  have upper : u ≤ c :=
    le_of_not_gt fun lt => h.gap c atC.later lt _ atC.hit
  have := count.short v.toHistory q.toEndPair q.oftenA
  have := q.left.pos
  omega
lemma Edge.beyond (g : LivePair w A C) (atT : (tag A C b).ends w t) :
    ∃ u b', Edge w A C b b' t u := by
  obtain ⟨a,p⟩ := g.oftenA.next t
  obtain ⟨c,q⟩ := g.oftenC.next t
  rcases le_total a c with le|le
  · refine ⟨a,false,atT,p.hit,p.later,?_⟩
    intro i lo hi s hit
    cases s
    · exact (not_le_of_gt hi) (p.first _ lo hit)
    · exact (not_le_of_gt (hi.trans_le le)) (q.first _ lo hit)
  refine ⟨c,true,atT,q.hit,q.later,?_⟩
  intro i lo hi s hit
  cases s
  · exact (not_le_of_gt (hi.trans_le le)) (p.first _ lo hit)
  · exact (not_le_of_gt hi) (q.first _ lo hit)
lemma Edge.unique (h : Edge w A C b b' t u)
    {z : Bool} (other : Edge w A C b z t v) (g : EndPair w A C) :
    u = v ∧ b' = z := by
  rcases lt_trichotomy u v with lt|eq|gt
  · exact (other.gap _ h.lt lt _ h.right).elim
  · subst v
    exact ⟨rfl,same g h.right other.right⟩
  exact (h.gap _ other.lt gt _ other.right).elim
lemma direct_exists (g : LivePair w A C) (r : Ready w A C L) :
    ∃ t u, L ≤ t ∧ Direct w A C t u := by
  obtain ⟨y,late,atY⟩ := g.oftenA L
  obtain ⟨u,first_⟩ := g.oftenC.next y
  have head : Head w C A u := ⟨_,atY,first_⟩
  obtain ⟨t,change_⟩ := head.change
  have lateT : y ≤ t := by
    by_contra! bad
    exact change_.empty y bad first_.later atY
  exact ⟨t,u,late.trans lateT,change_,(r.ac (late.trans first_.later.le) change_.toUntilEnd).2⟩
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection

structure Split (w : Line) (t u a c d : ℤ) : Prop where
  nn : 0 ≤ d
  bound : t+d < u
  before : a+d < c
  common : Block w w t a d
  high : w (t+d) = 3
  low : w (a+d) = 2

def SplitSpec (w : Line) (t u a c d : ℤ) : Prop :=
  (0 ≤ d) ∧
  (t+d < u) ∧
  (a+d < c) ∧
  (Block w w t a d) ∧
  (w (t+d) = 3) ∧
  (w (a+d) = 2)

lemma Split.iff_spec (w : Line) (t u a c d : ℤ) :
    Split w t u a c d ↔ SplitSpec w t u a c d := by
  unfold SplitSpec
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6⟩ <;>
    exact ⟨h1,h2,h3,h4,h5,h6⟩

def Switches (w : Line) (A C : Marker) : Prop :=
  ∃ L, ∀ t u a c, L ≤ t → L ≤ a → Edge w A C false false t u →
    Edge w A C false true a c → ∃ d, Split w t u a c d

def SwitchesSpec (w : Line) (A C : Marker) : Prop :=
  ∃ L, ∀ t u a c, L ≤ t → L ≤ a → EdgeSpec w A C false false t u →
    EdgeSpec w A C false true a c → ∃ d, SplitSpec w t u a c d

lemma Switches.iff_spec (w : Line) (A C : Marker) :
    Switches w A C ↔ SwitchesSpec w A C := by
  unfold Switches SwitchesSpec
  simp only [← Edge.iff_spec, ← Split.iff_spec]

variable {w : Line} {A C : Marker} {b b' s : Bool} {t u a c d i j r v f B M : ℤ}
lemma Edge.prefix_free (h : Edge w A C b b' t u) (g : EndPair w A C)
    (k : Edge w A C b s a c) (le : u-t ≤ c-a) (cp : Block w w t a (u-t)) :
    u-t = c-a ∧ b' = s := by
  have room := space g h.left h.right h.lt
  have order := h.lt
  have e := cp.tail
  rw [show t+(u-t) = u by omega] at e
  have hit := h.right.transfer e (by omega)
  have eq : a+(u-t) = c := by
    by_contra ne
    exact k.gap _ (by omega) (by omega) _ hit
  rw [eq] at hit
  exact ⟨by omega,same g hit k.right⟩
lemma Edge.same_prefix (h : Edge w A C b b' t u) (g : EndPair w A C)
    (k : Edge w A C b s a c) (lo : u-t ≤ r ∨ c-a ≤ r) (cp : Block w w t a r) :
    SameReturn w t u a c ∧ b' = s := by
  rcases le_total (u-t) (c-a) with le|le
  · have p := cp.sub (show u-t ≤ r by omega)
    have f := h.prefix_free g k le p
    exact ⟨⟨f.1,p⟩,f.2⟩
  have p := cp.flip.sub (show c-a ≤ r by omega)
  have f := k.prefix_free g h le p
  exact ⟨SameReturn.flip ⟨f.1,p⟩,f.2.symm⟩
lemma Edge.next_return (h : Edge w A C b b' t u) (g : LivePair w A C) :
    ∃ v, ReturnTo w (tag A C b) t v := by
  obtain ⟨v,k⟩ := (tag_live g b).oftenA.next t
  exact ⟨v,k,h.left⟩
lemma Edge.first (h : Edge w A C b b' t u) (r : ReturnTo w (tag A C b) t v) :
    u ≤ v := le_of_not_gt fun lt => h.gap _ r.later lt _ r.hit
lemma Edge.split (h : Edge w A C b b' t u) (g : EndPair w A C)
    (k : Edge w A C b s a c) (p : ForkAt w (tag A C b) t v a f d)
    (ne : ¬ (SameReturn w t u a c ∧ b' = s)) : Split w t u a c d := by
  have short : ¬ (u-t ≤ d ∨ c-a ≤ d) := fun le => ne (h.same_prefix g k le p.common)
  exact ⟨p.nn,by omega,by omega,p.common,p.high,p.low⟩
lemma Edge.split_self (h : Edge w A C b b t u) (g : EndPair w A C)
    (k : Edge w A C b s a c) (p : ForkAt w (tag A C b) t u a f d) :
    Split w t u a c d := by
  have bound := p.bound
  apply h.split g k p
  rintro ⟨⟨eq,cp⟩,_⟩
  have := cp d p.nn (by omega)
  have := p.high
  have := p.low
  omega
lemma Split.opposite (h : Split w t u a c d) (k : Split w a c t u r) : False := by
  rcases lt_trichotomy d r with lt|eq|gt
  · have := k.common d h.nn lt
    have := h.low
    have := h.high
    omega
  · subst r
    have := h.low
    have := k.high
    omega
  have := h.common r k.nn gt
  have := k.low
  have := k.high
  omega
lemma Split.move (h : Split w t u a c d) (x : SameReturn w t u i j)
    (y : SameReturn w a c v f) : Split w i j v f d := by
  have bound := h.bound
  have before := h.before
  have xl := x.1
  have yl := y.1
  refine ⟨h.nn,by omega,by omega,?_,?_,?_⟩
  · intro z lo hi
    exact (x.2 z lo (by omega)).symm.trans
      ((h.common z lo hi).trans (y.2 z lo (by omega)))
  · exact (x.2 d h.nn (by omega)).symm.trans h.high
  exact (y.2 d h.nn (by omega)).symm.trans h.low
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {b : Bool}
  {e : ℕ → ℤ} {L B M t u a c d i j : ℤ}
lemma step_of_slice (s : Slice w A C a c d) : Edge w A C false false a c := by
  refine ⟨s.span.1.fromA,s.next.hit,s.next.later,?_⟩
  intro x lo hi z hit
  cases z
  · exact (not_le_of_gt hi) (s.next.first _ lo hit)
  exact (not_le_of_gt (hi.trans s.internal)) (s.span.1.first _ lo hit)
lemma direct_same (g : BestPair w A C) (u : Direct w A C a c) (v : Direct w A C i j) :
    SameReturn w a c i j := by
  have eq := u.unique g v
  have pos := g.left.pos
  refine ⟨eq,Tail.block ?_⟩
  rw [show a+(c-a) = c by omega,show i+(c-a) = j by omega]
  exact (g.chain u.span v.span eq.le).sub (by omega)
lemma initial_stream (h : Both w A C R S B M L) :
    ∃ e, Stream w A C R S B M L e ∧
      ∀ a c, L ≤ a → ReturnTo w A a c → ∃ j, e j = a ∧ e (j+1) = c := by
  obtain ⟨x,nx⟩ := h.best.oftenA.next (L-1)
  obtain ⟨e,s,eq⟩ := h.stream nx.hit (by have := nx.later; omega)
  refine ⟨e,s,?_⟩
  intro a c late u
  obtain ⟨i,bound⟩ := s.toTrace.beyond a
  have lo := nx.first a (by omega) u.start
  obtain ⟨j,_,ej⟩ := s.toTrace.cover u.start (by omega) bound
  have r := (s.step j).toNextEnd
  rw [ej] at r
  exact ⟨j,ej,r.unique u.toNextEnd⟩
def Cheapest (w : Line) (A : Marker) (L t u : ℤ) : Prop :=
  ∀ a c, L ≤ a → ReturnTo w A a c →
    SameReturn w t u a c ∨ ∃ d, ForkAt w A a c t u d
lemma cheapest_exists (h : Both w A C R S B M L) :
    ∃ t u, L ≤ t ∧ ReturnTo w A t u ∧ Cheapest w A L t u := by
  classical
  obtain ⟨e,s,all⟩ := initial_stream h
  obtain ⟨p,prices⟩ := s.priced
  have ex : ∃ n, ∃ i, p (spanLabel e i) = n := ⟨_,0,rfl⟩
  obtain ⟨i,eq⟩ := Nat.find_spec ex
  refine ⟨e i,e (i+1),s.late i,s.step i,?_⟩
  intro a c late u
  obtain ⟨j,rfl,rfl⟩ := all _ _ late u
  have le : p (spanLabel e i) ≤ p (spanLabel e j) :=
    eq.trans_le (Nat.find_min' ex ⟨j,rfl⟩)
  rcases le.eq_or_lt with same|lt
  · exact Or.inl ((s.literal.code i j).mp (prices.separates i j same))
  exact Or.inr ((prices.lower i j).mp lt)

structure LowSelf (w : Line) (A C : Marker) (L t u : ℤ) : Prop where
  late : L ≤ t
  step : Edge w A C false false t u
  least : Cheapest w A L t u
lemma low_or_change (h : Both w A C R S B M L) :
    (∃ t u, LowSelf w A C L t u) ∨
    ∀ t u a c, L ≤ t → L ≤ a → Edge w A C false false t u →
      Edge w A C false true a c → ∃ d, Split w t u a c d := by
  obtain ⟨i,j,late,r,least⟩ := cheapest_exists h
  rcases h.casesOf r late with ⟨k,s⟩|⟨k,v⟩
  · exact Or.inl ⟨i,j,late,step_of_slice s,least⟩
  right
  intro t u a c lt la self change_
  have toC := Edge.of_change v.out.toChange
  have ne : ¬ SameReturn w i j t u := by
    intro eq
    have eq' := eq.1
    have := toC.first r
    exact Bool.noConfusion (toC.same_prefix h.best.toEndPair self
      (Or.inl (by omega)) eq.2).2
  obtain ⟨d,fork⟩ := (least _ _ lt self.self).resolve_left ne
  have eq := direct_same h.best.toBestPair v.out
    (change_.direct h.ready (la.trans change_.lt.le))
  have refl : SameReturn w t u t u := ⟨rfl,fun _ _ _ => rfl⟩
  exact ⟨d,(self.split_self h.best.toEndPair toC fork).move refl eq⟩

theorem low_of_not_switches (h : Both w A C R S B M L) (ns : ¬ Switches w A C) :
    ∃ t u, LowSelf w A C L t u :=
  (low_or_change h).resolve_right fun r => ns ⟨L,r⟩
lemma LowSelf.compare (h : LowSelf w A C L t u) (g : LivePair w A C)
    (late : L ≤ a) (k : Edge w A C false b a c) :
    (SameReturn w t u a c ∧ false = b) ∨ ∃ d, Split w a c t u d := by
  obtain ⟨j,r⟩ := k.next_return g
  rcases h.least a j late r with eq|⟨d,f⟩
  · exact Or.inl (h.step.same_prefix g.toEndPair k (Or.inl le_rfl) eq.2)
  right
  refine ⟨d,k.split g.toEndPair h.step f ?_⟩
  rintro ⟨⟨l,cp⟩,_⟩
  have := f.before
  have := cp d f.nn (by omega)
  have := f.low
  have := f.high
  omega
lemma LowSelf.switch_high (h : LowSelf w A C L t u) (g : LivePair w A C)
    (late : L ≤ a) (k : Edge w A C false true a c) :
    ∃ d, Split w a c t u d :=
  (h.compare g late k).resolve_left fun bad => Bool.noConfusion bad.2
lemma LowSelf.again (p : LowSelf w A C L t u) (h : Both w A C R S B M L) (N : ℤ) :
    ∃ i j, N ≤ i ∧ Edge w A C false false i j ∧ SameReturn w t u i j := by
  have lim := h.bounds p.step.self p.late
  have := p.step.lt
  obtain ⟨x,late,cp⟩ := h.live u (by have := p.late; omega) (u-t+A.len)
    (by omega) (N+(u-t))
  change Tail w w u x (u-t+A.len) at cp
  have k := p.step.copy h.best.toEndPair cp
    (by change u-(u-t+A.len) ≤ t-A.len; omega) le_rfl
  rw [sub_self,sub_zero] at k
  have := h.best.left.pos
  refine ⟨x-(u-t),x,by omega,k,by omega,Tail.block ?_⟩
  rw [show t+(u-t) = u by omega,show x-(u-t)+(u-t) = x by omega]
  exact cp.sub (by omega)
lemma LowSelf.no_switches (p : LowSelf w A C L t u) (h : Both w A C R S B M L) :
    ¬ Switches w A C := by
  rintro ⟨N,law⟩
  obtain ⟨i,j,late,k,eq⟩ := p.again h N
  obtain ⟨a,c,base,sw⟩ := direct_exists h.best.toLivePair
    (show Ready w A C (max L N) from
      ⟨fun {_ _} hi => h.ready.ac (by omega),fun {_ _} hi => h.ready.ca (by omega)⟩)
  have turn := Edge.of_change sw.toChange
  obtain ⟨d,hi⟩ := law i j a c late (by omega) k turn
  obtain ⟨f,lo⟩ := p.switch_high h.best.toLivePair (by omega) turn
  exact hi.opposite (lo.move ⟨rfl,fun _ _ _ => rfl⟩ eq)

theorem switch_law (h : Both w A C R S B M L) (yes : Switches w A C)
    (lt : L ≤ t) (la : L ≤ a) (s : Edge w A C false false t u)
    (v : Edge w A C false true a c) : ∃ d, Split w t u a c d := by
  rcases low_or_change h with ⟨_,_,p⟩|law
  · exact (p.no_switches h yes).elim
  exact law t u a c lt la s v
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
def BlockRun (w : Line) (A C : Marker) (a b : ℤ) (i : ℕ) : Prop :=
  ∃ x y, Tour w C A a y x ∧ Direct w A C b y ∧ Alternating.tally w A a y = i
def Twins (w : Line) (A C : Marker) (i j : ℕ) : Prop :=
  ∀ N, ∃ a b c, N ≤ a ∧ BlockRun w A C a b i ∧ BlockRun w C A b c j
def Three (w : Line) (A C : Marker) (i j k : ℕ) : Prop :=
  ∀ N, ∃ a b c d, N ≤ a ∧ BlockRun w A C a b i ∧
    BlockRun w C A b c j ∧ BlockRun w A C c d k
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y t u : ℤ}
  {i j k : ℕ}
lemma same_source (f : Direct w A C a y) (g : Direct w A C b y) : a = b := by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact (f.empty b lt g.later g.fromA).elim
  · exact eq
  exact (g.empty a gt f.later f.fromA).elim
lemma tour_inside (p : Tour w C A a y x) (r : Direct w A C b y) : x ≤ b :=
  le_of_not_gt fun lt => r.empty _ lt p.back.1.later p.out.hit
namespace BlockRun
variable (h : BlockRun w A C a b i)
include h
lemma pos : 0 < i := by
  obtain ⟨x,y,v,_,e⟩ := h
  exact (tour_pos v).trans_eq e
lemma lt : a < b := by
  obtain ⟨x,y,v,r,_⟩ := h
  exact v.out.later.trans_le (tour_inside v r)
lemma left : ∃ x, Direct w C A a x := by
  obtain ⟨x,_,v,_⟩ := h
  exact ⟨x,v.out⟩
lemma right : ∃ y, Direct w A C b y := by
  obtain ⟨_,y,_,r,_⟩ := h
  exact ⟨y,r⟩
lemma begins : C.ends w a := by
  obtain ⟨_,v⟩ := h.left
  exact v.fromA
lemma ends : A.ends w b := by
  obtain ⟨_,v⟩ := h.right
  exact v.fromA
lemma bound (p : Both w A C R S B M L) : i ≤ cap w A R := by
  obtain ⟨_,_,v,_,e⟩ := h
  rw [← e,tour_tally v]
  exact p.flip.upper v.back
lemma next (p : Both w A C R S B M L) (late : L ≤ b) :
    ∃ c j, BlockRun w C A b c j := by
  obtain ⟨y,out⟩ := h.right
  obtain ⟨z,step⟩ := p.best.oftenA.next y
  have high := (late.trans out.later.le).trans step.later.le
  have f : Tour w A C b z y := ⟨out,p.ready.ca high ⟨step,out.hit⟩⟩
  obtain ⟨c,_,r⟩ := f.endLeg p.ready high
  exact ⟨c,_,y,z,f,r,rfl⟩
lemma unique (r : BlockRun w A C a d j) : b = d ∧ i = j := by
  obtain ⟨x,y,v,q,e⟩ := h
  obtain ⟨u,t,f,s,l⟩ := r
  have hh := v.out.toNextEnd.unique f.out.toNextEnd
  subst u
  have ee := v.back.1.toNextEnd.unique f.back.1.toNextEnd
  subst t
  exact ⟨same_source q s,e.symm.trans l⟩
lemma literal (p : BestPair w A C) (r : BlockRun w A C t u i) :
    SameReturn w a b t u := by
  obtain ⟨x,y,v,q,e⟩ := h
  obtain ⟨z,c,f,s,l⟩ := r
  have eq := e.trans l.symm
  have h1 := (tour_order p.flip v f).mp eq.le
  have h2 := (tour_order p.flip f v).mp eq.ge
  have len := q.unique p s
  have := q.later
  exact ⟨by omega,(v.same f p.flip (le_antisymm h1 h2)).2.sub (by omega)⟩
end BlockRun

lemma Three.first (h : Three w A C i j k) : Twins w A C i j := by
  intro N
  obtain ⟨a,b,c,_,l,u,v,_⟩ := h N
  exact ⟨a,b,c,l,u,v⟩
lemma Three.last (h : Three w A C i j k) : Twins w C A j k := by
  intro N
  obtain ⟨a,b,c,d,l,u,v,r⟩ := h N
  exact ⟨b,c,d,l.trans u.lt.le,v,r⟩
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y t u z f : ℤ}
  {i j k : ℕ}
lemma direct_after (h : Both w A C R S B M L) (v : Direct w C A a x) (late : L ≤ a) :
    ∃ b i, BlockRun w A C a b i := by
  obtain ⟨y,step⟩ := h.best.oftenC.next x
  have high := (late.trans v.later.le).trans step.later.le
  have f : Tour w C A a y x := ⟨v,h.ready.ac high ⟨step,v.hit⟩⟩
  obtain ⟨b,_,r⟩ := f.endLeg h.ready.flip high
  exact ⟨b,_,x,y,f,r,rfl⟩
namespace BlockRun
variable (p : BlockRun w A C a b i)
include p
lemma span (h : Both w A C R S B M L) : b-a < 2*B := by
  obtain ⟨_,_,v,r,_⟩ := p
  have := v.out.toChange.toUntilEnd.short h.actual.toHistory h.best.toEndPair.flip h.best.oftenC
  have := v.back.1.short h.actual.toHistory h.best.toEndPair h.best.oftenA
  have := h.best.left.pos
  have := h.best.right.pos
  have := r.later
  omega
lemma before_next (q : BlockRun w C A b c j) (g : EndPair w A C)
    (v : Direct w C A t u) (lt : t < c) : t ≤ a := by
  obtain ⟨x,y,st,r,_⟩ := p
  obtain ⟨l,f,w',s,_⟩ := q
  by_contra! pos
  have le := (st.step g.flip).first _ pos v.fromA
  have late := r.later
  have small := s.later
  have high := (w'.step g).first _ (show b < u by have := v.later; omega) v.hit
  exact v.empty _ lt (by omega) s.fromA
lemma replay (h : Both w A C R S B M L) (cp : Tail w w b u d)
    (full : b-a+C.len ≤ d) (late : L ≤ u-(b-a)) (q : Direct w A C u f) :
    BlockRun w A C (u-(b-a)) u i := by
  obtain ⟨x,y,v,r,eq⟩ := p
  have lo := v.out.later
  have hi := tour_inside v r
  have cut := r.later
  have diff := r.unique h.best.toBestPair q
  have edge := (Edge.of_change v.out.toChange).copy h.best.toEndPair.flip cp
    (by change b-d ≤ a-C.len; omega) hi
  have l := edge.direct h.ready.flip (by omega)
  have base := (direct_same h.best.toBestPair r q).2.tail
  rw [show b+(y-b) = y by omega, show u+(y-b) = f by omega] at base
  have more := putTail base cp diff le_rfl
  have room := h.best.apart x a v.out.hit v.out.fromA
  have pc := h.best.right.pos
  have pa := h.best.left.pos
  have tail := v.back.1.transfer h.best.toEndPair (more.sub (by omega))
  rw [show f-(y-x) = u-(b-x) by omega] at tail
  have run : Tour w C A (u-(b-a)) f (u-(b-x)) :=
    ⟨l,h.ready.ac (by omega) tail⟩
  exact ⟨_,_,run,q,((tour_tally run).trans
    ((depth_eq h.best.toBestPair.flip run.back v.back).mpr (by omega))).trans
      ((tour_tally v).symm.trans eq)⟩
lemma singleton (g : EndPair w A C) (v : Direct w C A a b) : i = 1 := by
  obtain ⟨x,y,r,o,eq⟩ := p
  have e := r.out.toNextEnd.unique v.toNextEnd
  subst x
  rw [← eq,tour_tally r]
  exact depth_one o g.flip
end BlockRun
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
def side {α : Type} (a c : α) (b : Bool) : α := if b then c else a

structure RunLine (w : Line) (A C : Marker) (L : ℤ)
    (e : ℕ → ℤ) (x : ℕ → Bool) (y : ℕ → ℕ) : Prop where
  start : L ≤ e 0
  next : ∀ i, x (i+1) = !(x i)
  step : ∀ i, BlockRun w (tag A C (x i)) (tag C A (x i)) (e i) (e (i+1)) (y i)
variable {w : Line} {A C : Marker} {R S : Row} {B M L t u a b : ℤ}
  {i j m : ℕ} {e : ℕ → ℤ} {x : ℕ → Bool} {y : ℕ → ℕ} {v : Bool}
lemma on_side (h : Both w A C R S B M L) (v : Bool) :
    Both w (tag A C v) (tag C A v) (side R S v) (side S R v) B M L := by
  cases v
  · exact h
  exact h.flip

theorem run_line (h : Both w A C R S B M L) : ∃ e x y, RunLine w A C L e x y := by
  classical
  let Node := {q : ℤ × Bool // L ≤ q.1 ∧
    ∃ c, Direct w (tag C A q.2) (tag A C q.2) q.1 c}
  obtain ⟨t,u,late,r⟩ := direct_exists h.flip.best.toLivePair h.ready.flip
  let o : Node := ⟨(t,false),late,u,r⟩
  have successor (a : Node) : ∃ b : Node, ∃ n : ℕ, b.val.2 = !(a.val.2) ∧
      BlockRun w (tag A C a.val.2) (tag C A a.val.2) a.val.1 b.val.1 n := by
    obtain ⟨c,d⟩ := a.property.2
    obtain ⟨s,n,q⟩ := direct_after (on_side h a.val.2) d a.property.1
    obtain ⟨z,g⟩ := q.right
    have out : Direct w (tag C A (!a.val.2)) (tag A C (!a.val.2)) s z := by
      cases eq : a.val.2 <;> rw [eq] at g <;> exact g
    exact ⟨⟨(s,!a.val.2),a.property.1.trans q.lt.le,z,out⟩,n,rfl,q⟩
  choose f label ok using successor
  let path : ℕ → Node := Nat.rec o (fun _ a => f a)
  exact ⟨fun i => (path i).val.1,fun i => (path i).val.2,fun i => label (path i),
    o.property.1,fun i => (ok (path i)).1,fun i => (ok (path i)).2⟩
lemma BlockRun.covers (p : BlockRun w A C a b m) (g : EndPair w A C)
    (r : Direct w (tag A C v) (tag C A v) t u)
    (lo : a < t) (hi : t ≤ b) : b = t ∧ v = false := by
  obtain ⟨_,c,d,s,_⟩ := p
  have := s.later
  cases v
  · change Direct w A C t u at r
    have := r.later
    have := (d.step g.flip).first _ (by omega) r.hit
    exact ⟨le_antisymm (le_of_not_gt fun lt => r.empty b lt (by omega) s.fromA) hi,rfl⟩
  change Direct w C A t u at r
  have := (d.step g.flip).first _ lo r.fromA
  omega
namespace RunLine
variable (h : RunLine w A C L e x y)
include h
lemma strict : StrictMono e := strictMono_nat_of_lt_succ (fun i => (h.step i).lt)
lemma grows (i : ℕ) : e 0+i ≤ e i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := (h.step i).lt
    omega
lemma late (i : ℕ) : L ≤ e i := h.start.trans (h.strict.monotone (Nat.zero_le i))
lemma cover (g : EndPair w A C) (r : Direct w (tag A C v) (tag C A v) t u)
    (lo : e 0 < t) : ∃ i, e (i+1) = t ∧ x i = v := by
  have find (n : ℕ) (hi : t ≤ e n) : ∃ i, e i < t ∧ t ≤ e (i+1) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases lt_or_ge (e n) t with l|l
      · exact ⟨n,l,hi⟩
      exact ih l
  obtain ⟨i,l,u'⟩ := find (t-e 0).toNat (by have := h.grows (t-e 0).toNat; omega)
  have p := h.step i
  refine ⟨i,?_⟩
  cases eq : x i
  · rw [eq] at p
    change BlockRun w A C (e i) (e (i+1)) (y i) at p
    have z := p.covers g r l u'
    exact ⟨z.1,z.2.symm⟩
  rw [eq] at p
  change BlockRun w C A (e i) (e (i+1)) (y i) at p
  have d : Direct w (tag C A (!v)) (tag A C (!v)) t u := by cases v <;> exact r
  have z := p.covers g.flip d l u'
  refine ⟨z.1,?_⟩
  have f := z.2
  cases v
  · cases f
  rfl
end RunLine
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection
namespace Chain
variable {w : Line} {A C : Marker} {b b' : Bool} {x y : ℕ → Bool} {e f : ℕ → ℤ}
  {i j m n k : ℕ} {d t u : ℤ}
lemma index_lt (h : Chain w A C e x n) (hi : i ≤ n) (lt : e i < e j) : i < j := by
  by_contra! bad
  exact (not_le_of_gt lt) (h.mono bad hi)
lemma next_index (h : Chain w A C e x n)
    (lo : i ≤ n) (hi : j ≤ n) (edge : Edge w A C b b' (e i) (e j)) :
    i+1 = j := by
  have lt := h.index_lt lo edge.lt
  by_contra! bad
  exact edge.gap (e (i+1)) (h.strict (by omega) (by omega))
    (h.strict (by omega) hi) (x (i+1)) (h.hit _ (by omega))
lemma mirror (h : Chain w A C e x n) (r : Chain w A C f y m)
    (g : EndPair w A C) (copy : Tail w w (e n) (f m) d)
    (room : d ≤ size A C f y m) (hi : k ≤ n)
    (fits : e n-d ≤ e (n-k)-(tag A C (x (n-k))).len) :
    k ≤ m ∧ f (m-k) = f m-(e n-e (n-k)) ∧ x (n-k) = y (m-k) := by
  unfold size at room
  have inside (i : ℕ) (a : i ≤ n)
      (lo : e n-d ≤ e i-(tag A C (x i)).len) :
      ∃ j ≤ m, f j = f m-(e n-e i) ∧ y j = x i := by
    have atI := (h.hit i a).copy copy lo (h.mono a le_rfl)
    have := h.mono a le_rfl
    have := (hard g (x i)).pos
    exact r.cover g atI (by omega) (by omega)
  induction k with
  | zero =>
    simp only [Nat.sub_zero] at fits ⊢
    have atLast := (h.hit n le_rfl).copy copy fits le_rfl
    rw [sub_self,sub_zero] at atLast
    exact ⟨by omega,by omega,same g atLast (r.hit m le_rfl)⟩
  | succ k ih =>
    have order := h.strict (show n-(k+1) < n-k by omega) (by omega)
    have gap := space g (h.hit (n-(k+1)) (by omega)) (h.hit (n-k) (by omega)) order
    have := (hard g (x (n-(k+1)))).pos
    obtain ⟨km,atNext,_⟩ := ih (by omega) (by omega)
    obtain ⟨i,j,eq,bit⟩ := inside (n-(k+1)) (by omega) fits
    have step := (h.edge (n-(k+1)) (by omega)).copy g copy fits
      (h.mono (show n-(k+1)+1 ≤ n by omega) le_rfl)
    rw [show n-(k+1)+1 = n-k by omega,← atNext,← eq] at step
    have := r.next_index j (show m-k ≤ m by omega) step
    rw [show m-(k+1) = i by omega]
    exact ⟨by omega,eq,bit.symm⟩
lemma suffix (h : Chain w A C e x n) (r : Chain w A C f y m)
    (g : EndPair w A C) (copy : Tail w w (e n) (f m) d)
    (room : d ≤ size A C f y m) (hi : j ≤ n)
    (fits : e n-d ≤ e j-(tag A C (x j)).len) :
    n-j ≤ m ∧ ∀ i, i ≤ n-j → x (n-i) = y (m-i) := by
  have top := h.mirror r g copy room (k := n-j) (by omega)
    (by rwa [show n-(n-j) = j by omega])
  refine ⟨top.1,?_⟩
  intro i l
  have fit : e n-d ≤ e (n-i)-(tag A C (x (n-i))).len := by
    by_cases eq : j = n-i
    · rw [← eq]
      exact fits
    have space_ := space g (h.hit j hi) (h.hit (n-i) (by omega))
      (h.strict (by omega) (by omega))
    have := (hard g (x j)).pos
    omega
  exact (h.mirror r g copy room (by omega : i ≤ n) fit).2.2
lemma whole (h : Chain w A C e x n) (r : Chain w A C f y m)
    (g : EndPair w A C) (copy : Tail w w (e n) (f m) (size A C e x n))
    (room : size A C e x n ≤ size A C f y m) :
    n ≤ m ∧ ∀ i, i ≤ n → x (n-i) = y (m-i) := by
  have := h.suffix r g copy room (j := 0) (by omega) (by unfold size; omega)
  rwa [Nat.sub_zero] at this
end Chain
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection
variable {w : Line} {A C : Marker} {x y : ℕ → Bool} {e f : ℕ → ℤ}
  {i j m n k : ℕ} {d p t u : ℤ}

structure Rigid (x : ℕ → Bool) (n : ℕ) : Prop where
  mixed : x 0 ≠ x n
  border : ∀ j < n, (∀ k ≤ j, x (j-k) = x (n-k)) → False
  square : ∀ j < n, n-j ≤ j+1 → (∀ k < n-j, x (n-k) = x (j-k)) → False
lemma shift_end (e : ℕ → ℤ) (n : ℕ) (t : ℤ) : shift e n t n = t := by
  unfold shift
  omega
lemma shift_size (A C : Marker) (e : ℕ → ℤ) (x : ℕ → Bool) (n : ℕ) (t : ℤ) :
    size A C (shift e n t) x n = size A C e x n := by
  unfold size shift
  omega
namespace Chain
variable (h : Chain w A C e x n)
include h
lemma long (g : EndPair w A C) (u : Rigid x n) :
    A.len+C.len ≤ size A C e x n := by
  have ne := u.mixed
  have pos : 0 < n := by
    by_contra! bad
    have eq : n = 0 := by omega
    exact ne (congrArg x eq.symm)
  have le := space g (h.hit 0 (by omega)) (h.hit n le_rfl) (h.strict pos le_rfl)
  unfold size
  cases l : x 0 <;> cases r : x n <;> simp [l,r,tag] at ne le ⊢ <;> omega
lemma deep (g : EndPair w A C) (r : Rigid x n)
    (square : SqAt w (e n) p) : size A C e x n ≤ p := by
  by_contra! short
  obtain ⟨_,first_⟩ := (h.hit n le_rfl).square (hard g _) square
  have pp := square.1
  unfold size at short
  obtain ⟨j,low,eq,_⟩ := h.cover g first_ (by omega) (by omega)
  have lt : j < n := h.index_lt low (by omega)
  have copy : Tail w w (e j) (e n) p := by rw [eq]; exact square.tail
  rcases le_total (size A C e x j) p with le|le
  · have length : size A C e x j ≤ size A C e x n := by
      unfold size
      omega
    exact r.border j lt ((h.sub low).whole h g (copy.sub le) length).2
  have room := space g (h.hit j low) (h.hit (j+1) (by omega))
    (h.strict (by omega) (by omega))
  obtain ⟨count,same⟩ := h.suffix (h.sub low) g copy.flip le (j := j+1)
    (by omega) (by omega)
  exact r.square j lt (by omega) (fun k hk => same k (by omega))

theorem hard_lift (g : EndPair w A C) (r : Rigid x n) :
    HardEnd w (lift A C e x n) := by
  refine ⟨h.lift_size g,(h.hit n le_rfl).low (hard g _),?_⟩
  intro t eq p square
  have sq : SqAt w (shift e n t n) p := by rwa [shift_end]
  have le := (h.copy g eq).deep g r sq
  rw [shift_size] at le
  exact le
end Chain
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection
variable {w : Line} {A C : Marker} {x y : ℕ → Bool} {e f : ℕ → ℤ} {b : Bool}
  {B M L t u : ℤ} {n m k i j : ℕ}

structure Tape (w : Line) (A C : Marker) (e : ℕ → ℤ) (x : ℕ → Bool) : Prop where
  edge : ∀ i, Edge w A C (x i) (x (i+1)) (e i) (e (i+1))

theorem build (g : LivePair w A C) (h : (tag A C b).ends w t) :
    ∃ e x, e 0 = t ∧ x 0 = b ∧ Tape w A C e x := by
  classical
  let Node := {p : ℤ × Bool // (tag A C p.2).ends w p.1}
  let first_ : Node := ⟨(t,b),h⟩
  have next (a : Node) :
      ∃ d : Node, Edge w A C a.val.2 d.val.2 a.val.1 d.val.1 := by
    obtain ⟨y,v,f⟩ := Edge.beyond g a.property
    exact ⟨⟨(y,v),f.right⟩,f⟩
  choose step ok using next
  let z : ℕ → Node := Nat.rec first_ (fun _ u => step u)
  exact ⟨fun i => (z i).val.1,fun i => (z i).val.2,rfl,rfl,⟨fun i => ok (z i)⟩⟩
def fromIndex {α : Type} (e : ℕ → α) (i j : ℕ) := e (i+j)
namespace Tape
variable (h : Tape w A C e x)
include h
lemma hit (i : ℕ) : (tag A C (x i)).ends w (e i) := (h.edge i).left
lemma chain (n : ℕ) : Chain w A C e x n :=
  ⟨fun i _ => h.hit i,fun i _ => h.edge i⟩
lemma after (i : ℕ) : Tape w A C (fromIndex e i) (fromIndex x i) := by
  constructor
  intro j
  unfold fromIndex
  rw [← Nat.add_assoc]
  exact h.edge (i+j)
lemma strict : StrictMono e := strictMono_nat_of_lt_succ (fun i => (h.edge i).lt)
lemma grows (i : ℕ) : e 0+i ≤ e i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := (h.edge i).lt
    omega
lemma cover (g : EndPair w A C) (hit : (tag A C b).ends w t) (lo : e 0 ≤ t) :
    ∃ i, e i = t ∧ x i = b := by
  let j := (t-e 0).toNat
  have end_ : t ≤ e j := by
    have g := h.grows j
    dsimp [j] at *
    omega
  have pos := (hard g (x 0)).pos
  obtain ⟨i,_,eq,tag_⟩ := (h.chain j).cover g hit (by omega) end_
  exact ⟨i,eq,tag_⟩
lemma flip : Tape w C A e (fun i => !x i) := ⟨fun i => (h.edge i).flip⟩
lemma cut (z : ℕ → Bool) (agree : ∀ i ≤ n, x (k+i) = z i) :
    Chain w A C (fromIndex e k) z n := by
  refine ⟨?_,?_⟩
  · intro i hi
    rw [← agree _ hi]
    exact h.hit _
  intro i hi
  rw [← agree _ hi.le,← agree _ (by omega)]
  exact ((h.after k).chain n).edge i hi
lemma realize (g : EndPair w A C) (r : Chain w A C f y n) (start : e i = f 0) :
    ∀ j ≤ n, e (i+j) = f j ∧ x (i+j) = y j := by
  intro j hi
  induction j with
  | zero =>
    rw [Nat.add_zero]
    exact ⟨start,same g (h.hit i) (by rw [start]; exact r.hit 0 hi)⟩
  | succ j ih =>
    obtain ⟨eq,mark⟩ := ih (by omega)
    have step := h.edge (i+j)
    rw [eq,mark] at step
    rw [← Nat.add_assoc]
    exact step.unique (r.edge j hi) g
end Tape
def Present (w : Line) (A C : Marker) (x : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ N, ∃ e, N ≤ e 0 ∧ Chain w A C e x n
def OftenBits (x y : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ m, ∃ k, m ≤ k ∧ ∀ i ≤ n, x (k+i) = y i

theorem Tape.present (h : Tape w A C e x) (g : EndPair w A C) :
    Present w A C y n ↔ OftenBits x y n := by
  constructor
  · intro p m
    obtain ⟨f,lo,r⟩ := p (e m)
    obtain ⟨i,eq,_⟩ := h.cover g (r.hit 0 (by omega))
      ((h.strict.monotone (Nat.zero_le m)).trans lo)
    have le : m ≤ i := by
      by_contra! bad
      have := h.strict bad
      omega
    exact ⟨i,le,fun j l => (h.realize g r eq j l).2⟩
  intro p N
  obtain ⟨k,lo,step⟩ := p (N-e 0).toNat
  have := h.grows k
  exact ⟨fromIndex e k,by unfold fromIndex; rw [Nat.add_zero]; omega,h.cut y step⟩
lemma Chain.bound (h : Chain w A C e x n) (v : Actual w B M) (g : LivePair w A C) :
    e n-e 0 ≤ (n:ℤ)*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih (h.sub (by omega))
    have := (h.edge n (by omega)).bound g v
    rw [Nat.cast_succ,add_mul,one_mul]
    omega

theorem Present.live (h : Present w A C x n) (g : LivePair w A C) (v : Actual w B M) :
    ∃ e, Chain w A C e x n ∧ (lift A C e x n).recurs w := by
  obtain ⟨m,ok⟩ := v.recurrent_tail ((n:ℤ)*B+(tag A C (x 0)).len)
  obtain ⟨e,high,c⟩ := h m
  have late := c.mono (Nat.zero_le n) le_rfl
  have upper := c.bound v g
  exact ⟨e,c,ok (e n) (by omega) (size A C e x n) (by unfold size; omega)⟩
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection
variable {w : Line} {A C D E : Marker} {x y z : ℕ → Bool} {e f r : ℕ → ℤ}
  {B M t : ℤ} {a b i k m n : ℕ}
def MatchBits (x : ℕ → Bool) (a : ℕ) (y : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ i ≤ n, x (a+i) = y i
lemma large_meet (g : StrongPair w A C) (d : D.recurs w) (f : E.recurs w)
    (hd : HardEnd w D) (he : HardEnd w E) (long : A.len+C.len < D.len+E.len)
    (N : ℤ) : ∃ t u, N ≤ t ∧ N ≤ u ∧ D.ends w t ∧ E.ends w u ∧
      u-E.len < t ∧ t-D.len < u := by
  by_contra! bad
  apply (not_le_of_gt long)
  refine g.late D E ⟨d,f,hd.pos,he.pos,hd.low,he.low,
    ⟨0,fun t _ => hd.hard t⟩,⟨0,fun t _ => he.hard t⟩,N,?_⟩
  intro t u lo hi p q
  rcases le_or_gt t (u-E.len) with le|gt
  · exact Or.inl le
  exact Or.inr (bad t u lo hi p q gt)
lemma Chain.place (h : Chain w A C f y n) (s : Tape w A C e x)
    (g : EndPair w A C) (p : (lift A C f y n).ends w t)
    (lo : e k + size A C f y n ≤ t) :
    ∃ i, k ≤ i ∧ MatchBits x i y n ∧ e (i+n) = t ∧
      e i-(tag A C (x i)).len = t-size A C f y n := by
  have sub := h.copy g p
  have pos := (hard g (y 0)).pos
  unfold size at lo
  have le := s.strict.monotone (Nat.zero_le k)
  obtain ⟨i,atI,lab⟩ := s.cover g (sub.hit 0 (by omega)) (by unfold shift; omega)
  have bounds := s.realize g sub atI
  refine ⟨i,?_,fun j l => (bounds j l).2,?_,?_⟩
  · by_contra! lt
    have := s.strict lt
    unfold shift at atI
    omega
  · rw [(bounds n le_rfl).1,shift_end]
  rw [atI,lab]
  unfold shift size
  omega
lemma Tape.no_gap (h : Tape w A C e x) (g : EndPair w A C)
    (lt : e i-(tag A C (x i)).len < e k) : i ≤ k := by
  by_contra! bad
  exact (not_le_of_gt lt) (space g (h.hit _) (h.hit _) (h.strict bad))
lemma Tape.meet_at (s : Tape w A C e x) (g : StrongPair w A C)
    (p : Chain w A C f y n) (q : Chain w A C r z m)
    (u : (lift A C f y n).recurs w) (v : (lift A C r z m).recurs w)
    (hp : HardEnd w (lift A C f y n)) (hq : HardEnd w (lift A C r z m))
    (big : A.len+C.len < size A C f y n+size A C r z m) (N : ℕ) :
    ∃ i j, N ≤ i ∧ N ≤ j ∧ MatchBits x i y n ∧ MatchBits x j z m ∧
      i ≤ j+m ∧ j ≤ i+n := by
  let bound := max (size A C f y n) (size A C r z m)
  obtain ⟨t,a,lt,la,atT,atA,left,right⟩ :=
    large_meet g u v hp hq big (e N+bound)
  dsimp [bound] at lt la
  obtain ⟨i,low,c,stop,fromI⟩ :=
    p.place s g.toEndPair atT (k := N) (by omega)
  obtain ⟨j,hi,d,fin,fromJ⟩ :=
    q.place s g.toEndPair atA (k := N) (by omega)
  refine ⟨i,j,low,hi,c,d,s.no_gap g.toEndPair ?_,s.no_gap g.toEndPair ?_⟩
  · rw [fromI,fin]
    exact right
  rw [fromJ,stop]
  exact left

theorem Tape.meet (s : Tape w A C e x) (g : StrongPair w A C)
    (v : Actual w B M) (p : OftenBits x y n) (q : OftenBits x z m)
    (hy : Rigid y n) (hz : Rigid z m) (N : ℕ) :
    ∃ i j, N ≤ i ∧ N ≤ j ∧ MatchBits x i y n ∧ MatchBits x j z m ∧
      i ≤ j+m ∧ j ≤ i+n := by
  obtain ⟨f,c,u⟩ := ((s.present g.toEndPair).mpr p).live g.toLivePair v
  obtain ⟨r,d,t⟩ := ((s.present g.toEndPair).mpr q).live g.toLivePair v
  refine s.meet_at g c d u t (c.hard_lift g.toEndPair hy) (d.hard_lift g.toEndPair hz) ?_ N
  have := c.long g.toEndPair hy
  have := d.long g.toEndPair hz
  have := g.left.pos
  have := g.right.pos
  omega
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection

structure Chunk (x : ℕ → Bool) (a n : ℕ) : Prop where
  pos : 0 < n
  start : x a = true
  middle : ∀ k, a < k → k ≤ a+n → x k = false
  stop : x (a+n+1) = true
variable {w : Line} {A C : Marker} {R S : Row} {x : ℕ → Bool} {e : ℕ → ℤ}
  {B M L u t : ℤ} {a b i j k n : ℕ}
namespace Tape
variable (h : Tape w A C e x)
include h
lemma count (g : EndPair w A C) (p : LiveSpan w A C (e a) (e b))
    (lt : a < b) (middle : ∀ k, a ≤ k → k < b → x k = false) :
    depth w A (e a) (e b) = b-a := by
  suffices ∀ l : ℕ, b = a+1+l → depth w A (e a) (e b) = b-a from
    this (b-a-1) (by omega)
  intro l
  induction l generalizing a with
  | zero =>
    intro eq
    have d : Direct w A C (e a) (e b) := by
      have s := h.edge a
      have bit := same g (h.hit b) (b' := true) p.1.hit
      rw [middle a le_rfl lt,← eq,bit] at s
      exact ⟨s.turn,p.2⟩
    have := depth_one d g.flip
    omega
  | succ l ih =>
    intro eq
    have s := h.edge a
    rw [middle a le_rfl lt,middle (a+1) (by omega) (by omega)] at s
    have r : Slice w A C (e a) (e (a+1)) (e b) :=
      ⟨p,s.self.toNextEnd,h.strict (by omega)⟩
    have := ih r.piece (by omega) (fun k u v => middle k (by omega) v) (by omega)
    rw [depth_step r]
    omega
lemma block (g : EndPair w A C) (r : Ready w A C L)
    (late : L ≤ e a) (f : Chunk x a n) :
    BlockRun w A C (e a) (e (a+n)) n := by
  have pos := f.pos
  have left := h.flip.edge a
  simp only [f.start,f.middle (a+1) (by omega) (by omega),Bool.not_true,Bool.not_false] at left
  have right := h.edge (a+n)
  rw [f.middle _ (by omega) le_rfl,f.stop] at right
  have high := late.trans (h.strict.monotone (show a ≤ a+n+1 by omega))
  have out := left.direct r.flip (late.trans (h.edge a).lt.le)
  have back : UntilEnd w A C (e (a+1)) (e (a+n+1)) := by
    refine ⟨⟨h.strict (by omega),right.right,?_⟩,out.hit⟩
    intro t lo hit
    obtain ⟨i,eq,bit⟩ := h.cover g (b := true) hit
      ((h.strict.monotone (Nat.zero_le _)).trans lo.le)
    rw [← eq] at lo ⊢
    apply h.strict.monotone
    have lt := h.strict.lt_iff_lt.mp lo
    by_contra! small
    rw [f.middle i (by omega) (by omega)] at bit
    contradiction
  have v : Tour w C A (e a) (e (a+n+1)) (e (a+1)) := ⟨out,r.ac high back⟩
  refine ⟨_,_,v,right.direct r high,?_⟩
  rw [tour_tally v,h.count g v.back (by omega) (fun k l t => f.middle k (by omega) (by omega))]
  omega
lemma extend (g : LivePair w A C) (left : x a = true) (right : x (a+1) = false) :
    ∃ n, Chunk x a n := by
  obtain ⟨c,v⟩ := g.oftenC.next (e (a+1))
  obtain ⟨j,eq,key⟩ := h.cover g.toEndPair (b := true) v.hit
    ((h.strict.monotone (Nat.zero_le _)).trans v.later.le)
  have lt : a+1 < j := h.strict.lt_iff_lt.mp (by rw [eq]; exact v.later)
  refine ⟨j-a-1,by omega,left,?_,by rwa [show a+(j-a-1)+1 = j by omega]⟩
  intro k lo hi
  by_cases near : k = a+1
  · rwa [near]
  cases ebit : x k with
  | false => rfl
  | true =>
    have hit := h.hit k
    rw [ebit] at hit
    have le := v.first _ (h.strict (show a+1 < k by omega)) hit
    have high := h.strict (show k < j by omega)
    omega
lemma chunk (g : LivePair w A C) (r : Ready w A C L)
    (late : L ≤ e a) (p : BlockRun w A C (e a) t n) :
    Chunk x a n ∧ e (a+n) = t := by
  obtain ⟨u,f⟩ := p.left
  have bit := same g.toEndPair (h.hit a) (b' := true) f.fromA
  have edge := h.flip.edge a
  simp only [bit,Bool.not_true] at edge
  have bit' := (edge.unique (Edge.of_change f.toChange) g.toEndPair.flip).2
  have key : x (a+1) = false := by
    change (!x (a+1)) = true at bit'
    cases h' : x (a+1)
    · rfl
    rw [h'] at bit'
    contradiction
  obtain ⟨i,c⟩ := h.extend g bit key
  obtain ⟨stop,eq⟩ := (h.block g.toEndPair r late c).unique p
  subst i
  exact ⟨c,stop⟩
lemma locate_run (g : LivePair w A C) (r : Ready w A C L)
    (late : L ≤ u) (lo : e k ≤ u) (p : BlockRun w A C u t n) :
    ∃ a, k ≤ a ∧ e a = u ∧ Chunk x a n ∧ e (a+n) = t := by
  obtain ⟨a,eq,_⟩ := h.cover g.toEndPair (b := true) p.begins
    ((h.strict.monotone (Nat.zero_le k)).trans lo)
  subst u
  exact ⟨a,h.strict.le_iff_le.mp lo,rfl,h.chunk g r late p⟩
end Tape
end Projection
end F1Rows
end

section
namespace F1Rows
namespace Projection
def crown (l k : ℕ) : Bool := decide (l ≤ k)
def fall (r j i k : ℕ) : Bool := decide ((r ≤ k ∧ k < r+j) ∨ r+j+i ≤ k)
variable {l r j i k a b d f : ℕ} {x : ℕ → Bool}
lemma bool_dec {P Q : Prop} [Decidable P] [Decidable Q] :
    decide P = decide Q ↔ (P ↔ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]
lemma crown_rigid (pos : 0 < l) : Rigid (crown l) l := by
  refine ⟨by simp [crown,pos.ne'],?_,?_⟩
  · intro k lt copy
    have := copy 0 (by omega)
    simp only [crown,Nat.sub_zero,bool_dec] at this
    omega
  intro k lt _ copy
  have := copy 0 (by omega)
  simp only [crown,Nat.sub_zero,bool_dec] at this
  omega
lemma fall_rigid (desc : i < r) (pos : 0 < i) (mid : 2 ≤ j) :
    Rigid (fall r j i) (r+j+i) := by
  have first_ (k : ℕ) (lt : k < r+j+i)
      (eq : fall r j i k = fall r j i (r+j+i)) : r ≤ k ∧ k < r+j := by
    simp only [fall,bool_dec] at eq
    omega
  have origin (k : ℕ) (le : r ≤ k) (hi : k < r+j)
      (eq : fall r j i (k-1) = fall r j i (r+j+i-1)) : k = r := by
    simp only [fall,bool_dec] at eq
    omega
  have bad : fall r j i (r+j+i-(i+1)) ≠ fall r j i (r-(i+1)) := by
    simp only [fall,ne_eq,bool_dec]
    omega
  refine ⟨?_,?_,?_⟩
  · simp only [fall,ne_eq,bool_dec]
    omega
  · intro k lt copy
    obtain ⟨le,hi⟩ := first_ k lt (by simpa using copy 0 (by omega))
    have eq := origin k le hi (copy 1 (by omega))
    subst k
    exact bad (copy _ (by omega)).symm
  intro k lt _ copy
  obtain ⟨le,hi⟩ := first_ k lt (by simpa using (copy 0 (by omega)).symm)
  have eq := origin k le hi (copy 1 (by omega)).symm
  subst k
  exact bad (copy _ (by omega))
lemma MatchBits.top (h : MatchBits x a (crown l) l) : x (a+l) = true := by
  rw [h _ le_rfl]
  simp [crown]
lemma MatchBits.head (h : MatchBits x a (crown l) l) (lo : a ≤ k) (hi : k < a+l) :
    x k = false := by
  rw [show k = a+(k-a) by omega,h (k-a) (by omega)]
  simp [crown,show ¬ l ≤ k-a by omega]
lemma MatchBits.fall_pos (h : MatchBits x a (fall r j i) (r+j+i)) (lo : a ≤ k)
    (hi : k ≤ a+(r+j+i)) :
    x k = true ↔ (a+r ≤ k ∧ k < a+r+j) ∨ a+r+j+i ≤ k := by
  rw [show k = a+(k-a) by omega,h (k-a) (by omega),fall,decide_eq_true_eq]
  omega
lemma MatchBits.fall_neg (h : MatchBits x a (fall r j i) (r+j+i)) (lo : a ≤ k)
    (hi : k ≤ a+(r+j+i)) :
    x k = false ↔ k < a+r ∨ (a+r+j ≤ k ∧ k < a+r+j+i) := by
  have e : x k = false ↔ ¬ x k = true := by cases x k <;> decide
  rw [e,h.fall_pos lo hi]
  omega
lemma align (p : MatchBits x a (crown l) l) (q : MatchBits x b (fall r j i) (r+j+i))
    (desc : i < r) (pos : 0 < i) (mid : 2 ≤ j) (big : r ≤ l)
    (lo : a ≤ b+(r+j+i)) (hi : b ≤ a+l) : a+l = b+r := by
  have stop : a+l ≤ b+(r+j+i) := by
    by_contra! gt
    have val := p.head lo gt
    rw [q.fall_neg (by omega) le_rfl] at val
    omega
  have val := (q.fall_pos hi stop).mp p.top
  by_cases before : a+l < b+r+j
  · by_contra diff
    have eq := p.head (k := a+l-1) (by omega) (by omega)
    rw [q.fall_neg (by omega) (by omega)] at eq
    omega
  have eq := p.head (k := b+r+j-1) (by omega) (by omega)
  rw [q.fall_neg (by omega) (by omega)] at eq
  omega
lemma join_fall (p : MatchBits x a (crown l) l) (q : MatchBits x b (fall r j i) (r+j+i))
    (desc : i < r) (pos : 0 < i) (mid : 2 ≤ j) (big : r ≤ l)
    (lo : a ≤ b+(r+j+i)) (hi : b ≤ a+l) :
    MatchBits x a (fall l j i) (l+j+i) := by
  have eq := align p q desc pos mid big lo hi
  intro k hk
  have bool : ∀ u v : Bool, (u = true ↔ v = true) → u = v := by decide
  apply bool
  rw [fall,decide_eq_true_eq]
  rcases lt_or_ge k l with lt|ge
  · rw [p.head (by omega) (by omega)]
    constructor
    · intro e; cases e
    intro bad
    omega
  rw [q.fall_pos (by omega) (by omega)]
  omega
lemma fall_overlap (p : MatchBits x a (fall l j i) (l+j+i))
    (q : MatchBits x b (fall l d f) (l+d+f)) (small : i < l) (mid : 2 ≤ j)
    (lo : a ≤ b) (hi : b ≤ a+(l+j+i)) : a = b := by
  have first_ := (q.fall_neg (k := b) le_rfl (by omega)).mpr (by omega)
  have test := (p.fall_neg lo hi).mp first_
  rcases test with lt|⟨ge,lt⟩
  · by_contra ne
    have y := (q.fall_neg (k := a+l) (by omega) (by omega)).mpr (by omega)
    rw [p.fall_neg (by omega) (by omega)] at y
    omega
  have y := (q.fall_neg (k := a+l+j+i) (by omega) (by omega)).mpr (by omega)
  rw [p.fall_neg (by omega) (by omega)] at y
  omega
lemma fall_unique (p : MatchBits x a (fall l j i) (l+j+i))
    (q : MatchBits x a (fall l d f) (l+d+f)) (pos : 0 < i) (other : 0 < f) :
    j = d ∧ i = f := by
  have low := (p.fall_neg (k := a+l+j) (by omega) (by omega)).mpr (by omega)
  have high := (q.fall_neg (k := a+l+d) (by omega) (by omega)).mpr (by omega)
  have eq : j = d := by
    rcases lt_trichotomy j d with lt|eq|gt
    · rw [q.fall_neg (by omega) (by omega)] at low
      omega
    · exact eq
    rw [p.fall_neg (by omega) (by omega)] at high
    omega
  refine ⟨eq,?_⟩
  rcases lt_trichotomy i f with lt|same|gt
  · have v := (p.fall_pos (k := a+l+j+i) (by omega) (by omega)).mpr (by omega)
    rw [q.fall_pos (by omega) (by omega)] at v
    omega
  · exact same
  have v := (q.fall_pos (k := a+l+d+f) (by omega) (by omega)).mpr (by omega)
  rw [p.fall_pos (by omega) (by omega)] at v
  omega
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection

structure Layout (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (x : ℕ → Bool) : Prop extends Both w A C R S B M L, Tape w A C e x where
  baseCut : L ≤ e 0
variable {w : Line} {A C : Marker} {R S : Row} {x : ℕ → Bool} {e : ℕ → ℤ}
  {B M L t : ℤ} {a b i j k n : ℕ}
lemma layout (h : Both w A C R S B M L) :
    ∃ e x, Layout w A C R S B M L e x := by
  obtain ⟨a,late,hit⟩ := h.best.oftenA L
  obtain ⟨e,x,eq,_,s⟩ := build h.best.toLivePair (b := false) hit
  exact ⟨e,x,h,s,eq.symm ▸ late⟩
lemma run_exists (h : Both w A C R S B M L) (pos : 0 < i) (le : i ≤ cap w A R)
    (N : ℤ) : ∃ a b, N ≤ a ∧ BlockRun w A C a b i := by
  obtain ⟨x,late,hit⟩ := h.best.oftenC (max L N)
  obtain ⟨e,r,eq⟩ := h.flip.stream hit (by omega)
  obtain ⟨j,_,count⟩ := r.realize pos le 0
  obtain ⟨z,v⟩ := r.positive (i := j) (by omega)
  obtain ⟨b,_,d⟩ := v.endLeg h.ready.flip (r.late _)
  have := r.strict.monotone (Nat.zero_le j)
  exact ⟨e j,b,by omega,z,_,v,d,count⟩
def inv (x : ℕ → Bool) (i : ℕ) : Bool := !x i
lemma inv_inv (x : ℕ → Bool) : inv (inv x) = x := by
  funext i
  simp [inv]
namespace Layout
variable (h : Layout w A C R S B M L e x)
include h
lemma reverse : Layout w C A S R B M L e (inv x) :=
  ⟨h.toBoth.flip,h.toTape.flip,h.baseCut⟩
lemma late (i : ℕ) : L ≤ e i := h.baseCut.trans (h.strict.monotone (Nat.zero_le i))
lemma beyond (N : ℤ) : ∃ i, N ≤ e i :=
  ⟨(N-e 0).toNat,by have := h.grows (N-e 0).toNat; omega⟩
lemma read (p : Chunk x a n) : BlockRun w A C (e a) (e (a+n)) n :=
  h.block h.best.toEndPair h.ready (h.late _) p
lemma show_bits (p : BlockRun w A C (e a) t n) : Chunk x a n ∧ e (a+n) = t :=
  h.chunk h.best.toLivePair h.ready (h.late _) p
lemma supply (pos : 0 < i) (le : i ≤ cap w A R) (N : ℕ) :
    ∃ a, N ≤ a ∧ Chunk x a i := by
  obtain ⟨t,u,lo,run⟩ := run_exists h.toBoth pos le (e N)
  obtain ⟨a,l,_,bits,_⟩ := h.locate_run h.best.toLivePair h.ready
    ((h.late N).trans lo) lo run
  exact ⟨a,l,bits⟩
lemma length (lt : a < b) (last : x b = true)
    (middle : ∀ k, a ≤ k → k < b → x k = false) : b-a ≤ cap w A R := by
  have step : UntilEnd w A C (e a) (e b) := by
    have f := h.hit a
    have s := h.hit b
    rw [middle _ le_rfl lt] at f
    rw [last] at s
    refine ⟨⟨h.strict lt,s,?_⟩,f⟩
    intro t lo hit
    obtain ⟨i,eq,bit⟩ := h.cover h.best.toEndPair (b := true) hit
      ((h.strict.monotone (Nat.zero_le _)).trans lo.le)
    rw [← eq] at lo ⊢
    have l := h.strict.lt_iff_lt.mp lo
    apply h.strict.monotone
    by_contra! small
    rw [middle i l.le small] at bit
    contradiction
  have p := h.ready.ac (h.late b) step
  rw [← h.count h.best.toEndPair p lt middle]
  exact h.toBoth.flip.upper p
lemma full (s : MatchBits x (a+1) (crown (cap w A R)) (cap w A R)) :
    Chunk x a (cap w A R) := by
  have pos := h.toBoth.flip.cap_two
  have stop : x (a+cap w A R+1) = true := by
    rw [show a+cap w A R+1 = a+1+cap w A R by omega,s.top]
  refine ⟨by omega,?_,fun _ l r => s.head (by omega) (by omega),stop⟩
  cases eq : x a with
  | true => rfl
  | false =>
    have too := h.length (a := a) (by omega) stop (by
      intro k l r
      rcases l.eq_or_lt with e|lt
      · rwa [← e]
      exact s.head (by omega) (by omega))
    omega
lemma maximum : OftenBits x (crown (cap w A R)) (cap w A R) := by
  intro N
  have pos := h.toBoth.flip.cap_two
  obtain ⟨a,lo,f⟩ := h.supply (by omega) le_rfl N
  refine ⟨a+1,by omega,?_⟩
  intro k le
  rcases le.eq_or_lt with eq|lt
  · rw [eq,show a+1+cap w A R = a+cap w A R+1 by omega,f.stop]
    simp [crown]
  rw [f.middle _ (by omega) (by omega)]
  simp [crown,not_le_of_gt lt]
end Layout
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L a b c d t u x y s r : ℤ} {i j k z m : ℕ} {p : ℕ → ℕ}
def Higher (w : Line) (A C : Marker) (i j : ℕ) (d : ℤ) : Prop :=
  ∃ a b x t u y, Tour w C A a b x ∧ Tour w C A t u y ∧
    Alternating.tally w A a b = i ∧ Alternating.tally w A t u = j ∧ ForkAt w C a b t u d
lemma same_tour (g : BestPair w A C) (v : Tour w C A a b x) (f : Tour w C A t u y)
    (eq : Alternating.tally w A a b = Alternating.tally w A t u) :
    SameReturn w a b t u :=
  v.same f g.flip (le_antisymm ((tour_order g.flip v f).mp eq.le)
    ((tour_order g.flip f v).mp eq.ge))
lemma Higher.at_tours (h : Higher w A C i j d) (g : BestPair w A C)
    (v : Tour w C A a b x) (f : Tour w C A t u y)
    (hi : Alternating.tally w A a b = i) (hj : Alternating.tally w A t u = j) :
    ForkAt w C a b t u d := by
  obtain ⟨_,_,_,_,_,_,v',f',i',j',cmp⟩ := h
  exact forkMove cmp (v.step g.toEndPair.flip) (f.step g.toEndPair.flip)
    (same_tour g v' v (i'.trans hi.symm)) (same_tour g f' f (j'.trans hj.symm))
lemma Higher.unique (h : Higher w A C i j d) (k : Higher w A C i j s)
    (g : BestPair w A C) : d = s := by
  obtain ⟨_,_,_,_,_,_,v,f,hi,hj,cmp⟩ := h
  exact forkUnique cmp (k.at_tours g v f hi hj)
lemma Higher.opposite (h : Higher w A C i j d) (k : Higher w A C j i s)
    (g : BestPair w A C) : False := by
  obtain ⟨_,_,_,_,_,_,v,f,hi,hj,cmp⟩ := h
  exact forkOpposite cmp (k.at_tours g f v hj hi)
lemma Higher.ne (h : Higher w A C i j d) (g : BestPair w A C) : i ≠ j := by
  rintro rfl
  exact h.opposite h g

structure OrderRuns (w : Line) (A C : Marker) (m : ℕ) (p : ℕ → ℕ) : Prop where
  less : ∀ i j, 0 < i → i ≤ m → 0 < j → j ≤ m →
    (p j < p i ↔ ∃ d, Higher w A C i j d)
  inj : ∀ i j, 0 < i → i ≤ m → 0 < j → j ≤ m → p i = p j → i = j
lemma ranks (h : Both w A C R S B M L) :
    ∃ p, OrderRuns w A C (cap w A R) p := by
  classical
  obtain ⟨e,f,_⟩ := initial_stream h.flip
  obtain ⟨p,rt⟩ := f.priced
  have take (i : ℕ) (lower : 0 < i) (hit : i ≤ cap w A R) :
      ∃ n, counts w A e n = i := by
    obtain ⟨n,_,eq⟩ := f.realize lower hit 0
    exact ⟨n,eq⟩
  choose! index lab using take
  refine ⟨fun i => p (spanLabel e (index i)),?_,?_⟩
  · intro i j ip il jp jl
    have vi := lab i ip il
    have vj := lab j jp jl
    obtain ⟨x,u⟩ := f.positive (i := index i) (by omega)
    obtain ⟨y,v⟩ := f.positive (i := index j) (by omega)
    rw [rt.lower]
    constructor
    · rintro ⟨d,q⟩
      exact ⟨d,_,_,x,_,_,y,u,v,vi,vj,q⟩
    rintro ⟨d,q⟩
    exact ⟨d,q.at_tours h.best.toBestPair u v vi vj⟩
  intro i j ip il jp jl eq
  have := f.count_unique (rt.separates _ _ eq)
  exact (lab i ip il).symm.trans (this.trans (lab j jp jl))

structure Preferred (w : Line) (A C : Marker) (m z : ℕ) : Prop where
  pos : 0 < z
  le : z ≤ m
  beats : ∀ i, 0 < i → i ≤ m → i ≠ z → ∃ d, Higher w A C i z d
lemma OrderRuns.minimize (r : OrderRuns w A C m p) (P : ℕ → Prop)
    (nonempty : ∃ i, P i) (valid : ∀ i, P i → 0 < i ∧ i ≤ m) :
    ∃ z, P z ∧ ∀ i, P i → i ≠ z → ∃ d, Higher w A C i z d := by
  classical
  obtain ⟨i,h⟩ := nonempty
  have ex : ∃ n, ∃ j, P j ∧ p j = n := ⟨p i,i,h,rfl⟩
  obtain ⟨z,hz,eq⟩ := Nat.find_spec ex
  refine ⟨z,hz,?_⟩
  intro a ha ne
  obtain ⟨ap,al⟩ := valid _ ha
  obtain ⟨zp,zl⟩ := valid _ hz
  have le := eq.trans_le (Nat.find_min' ex ⟨a,ha,rfl⟩)
  exact (r.less _ _ ap al zp zl).mp
    (lt_of_le_of_ne le fun e => ne (r.inj _ _ ap al zp zl e.symm))

theorem preferred_exists (h : Both w A C R S B M L) :
    ∃ z, Preferred w A C (cap w A R) z := by
  obtain ⟨_,r⟩ := ranks h
  have := h.flip.cap_two
  obtain ⟨z,⟨pos,le⟩,v⟩ := r.minimize (fun i => 0 < i ∧ i ≤ cap w A R)
    ⟨1,by omega,by omega⟩ (fun _ p => p)
  exact ⟨z,pos,le,fun i a b => v i ⟨a,b⟩⟩
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d t u x y s r f : ℤ} {i j k z : ℕ}
lemma singleton_exit (v : Tour w C A a b x) (one : Alternating.tally w A a b = 1) :
    Direct w A C x b := by
  refine ⟨⟨v.back.1,?_⟩,v.back.2⟩
  intro i lo hi hit
  rw [tour_tally v] at one
  have at0 := initialSpot v.back
  have at1 := initialSpot (span_inside v.back lo.le hi hit)
  have := v.back.1.later
  have next : (b-i).toNat ∈ spots w A (x-1) b :=
    spot.mpr ⟨by omega,(spot.mp at1).2⟩
  change (spots w A (x-1) b).card = 1 at one
  obtain ⟨p,eq⟩ := Finset.card_eq_one.mp one
  rw [eq,Finset.mem_singleton] at at0 next
  omega
lemma split_inside (h : BestPair w A C) (v : Tour w C A a b x) (q : Tour w C A t u y)
    (hi : r ≤ b) (lo : f ≤ u) (cmp : Split w x r y f d) :
    ForkAt w C a b t u (x-a+d) := by
  have cp := direct_same h.flip v.out q.out
  have eq := cp.1
  have lt := v.out.later
  have high := cmp.bound
  have low := cmp.before
  have nn := cmp.nn
  refine ⟨v.step h.toEndPair.flip,q.step h.toEndPair.flip,by omega,by omega,by omega,?_,?_,?_⟩
  · intro i i0 il
    by_cases early : i < x-a
    · exact cp.2 _ i0 early
    rw [show a+i = x+(i-(x-a)) by omega,show t+i = y+(i-(x-a)) by omega]
    exact cmp.common _ (by omega) (by omega)
  · rw [show a+(x-a+d) = x+d by omega,cmp.high]
  rw [show t+(x-a+d) = y+d by omega,cmp.low]
lemma first_self (h : Both w A C R S B M L) (q : Edge w A C false false t u)
    (late : L ≤ t) :
    ∃ a b x r, L ≤ a ∧ Tour w C A a b x ∧ Slice w A C x r b ∧
      SameReturn w t u x r := by
  obtain ⟨c,p⟩ := q.slice h.best.toLivePair h.ready late
  obtain ⟨a,j,lo,y,b,v,_,same⟩ :=
    run_exists h (depth_pos p.span) (h.flip.upper p.span) L
  rw [tour_tally v] at same
  have length := (depth_eq h.best.toBestPair.flip v.back p.span).mp same
  have cp := h.best.toBestPair.chain p.span v.back (by omega)
  have ut := q.lt
  have uc := p.internal
  have step := q.copy h.best.toEndPair cp
    (by change c-(c-t+A.len) ≤ t-A.len; omega) uc.le
  rw [show b-(c-t) = y by omega] at step
  have r : Slice w A C y (b-(c-u)) b := ⟨v.back,step.self.toNextEnd,by omega⟩
  exact ⟨a,b,y,_,lo,v,r,h.sameSelf p r (by omega)⟩
lemma switch_beats (h : Both w A C R S B M L) (yes : Switches w A C)
    (big : 2 ≤ i) (le : i ≤ cap w A R) : ∃ d, Higher w A C i 1 d := by
  obtain ⟨a,_,lo,x,b,v,_,hi⟩ := run_exists h (i := i) (by omega) le L
  obtain ⟨t,_,lt,y,u,q,_,one⟩ := run_exists h (i := 1) (by omega) (by omega) L
  obtain ⟨r,p⟩ := split_depth h.best.toLivePair.flip v.back
    (by rw [← tour_tally v,hi]; exact big)
  obtain ⟨d,cmp⟩ := switch_law h yes (lo.trans v.out.later.le) (lt.trans q.out.later.le)
    (step_of_slice p) (Edge.of_change (singleton_exit q one).toChange)
  exact ⟨_,a,b,x,t,u,y,v,q,hi,one,split_inside h.best.toBestPair v q p.internal.le le_rfl cmp⟩
lemma self_beats (h : Both w A C R S B M L) (no : ¬ Switches w A C) :
    ∃ i d, 2 ≤ i ∧ i ≤ cap w A R ∧ Higher w A C 1 i d := by
  obtain ⟨t,u,p⟩ := low_of_not_switches h no
  obtain ⟨a,b,x,r,_,v,s,eq⟩ := first_self h p.step p.late
  have big : 2 ≤ Alternating.tally w A a b := by
    rw [tour_tally v,depth_step s]
    have := depth_pos s.piece
    omega
  have le : Alternating.tally w A a b ≤ cap w A R := by
    rw [tour_tally v]
    exact h.flip.upper v.back
  obtain ⟨i,_,li,y,j,q,_,one⟩ := run_exists h (i := 1) (by omega) (by omega) L
  obtain ⟨d,cp⟩ := p.switch_high h.best.toLivePair (li.trans q.out.later.le)
    (Edge.of_change (singleton_exit q one).toChange)
  have cmp : Split w y j x r d := cp.move ⟨rfl,fun _ _ _ => rfl⟩ eq
  exact ⟨_,_,big,le,i,j,y,a,b,x,q,v,one,rfl,
    split_inside h.best.toBestPair q v le_rfl s.internal.le cmp⟩

theorem Preferred.one_iff (p : Preferred w A C (cap w A R) z)
    (h : Both w A C R S B M L) : z = 1 ↔ Switches w A C := by
  constructor
  · rintro rfl
    by_contra no
    obtain ⟨i,_,big,le,cmp⟩ := self_beats h no
    obtain ⟨_,opp⟩ := p.beats i (by omega) le (by omega)
    exact cmp.opposite opp h.best.toBestPair
  intro yes
  by_contra ne
  have small := p.pos
  have lim := p.le
  obtain ⟨_,cmp⟩ := switch_beats h yes (by omega : 2 ≤ z) lim
  obtain ⟨_,opp⟩ := p.beats 1 (by omega) (by omega) (by omega)
  exact cmp.opposite opp h.best.toBestPair
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p d s t u r v N : ℤ}
  {i j k : ℕ}
lemma fork_after_switch (g : BestPair w A C) (h : Tour w C A a b x)
    (m : Tour w C A t u y) (q : ForkAt w C a b t u d) : x-a ≤ d := by
  by_contra! lt
  have := (direct_same g.flip h.out m.out).2 d q.nn lt
  have := q.high
  have := q.low
  omega
lemma fork_larger (g : BestPair w A C) (h : Tour w C A a b x)
    (m : Tour w C A t u y) (l : Direct w A C r b) (q : Direct w A C v u)
    (cmp : ForkAt w C a b t u s) (inside : u-C.len < t+s) :
    Alternating.tally w A t u < Alternating.tally w A a b := by
  have ht := m.out.later
  have hv := tour_inside m q
  have hi := cmp.bound
  have le := q.toChange.toUntilEnd.room g.toEndPair
  have len := l.unique g q
  have dist := g.apart _ _ q.fromA m.out.fromA
  have := g.left.pos
  have := g.right.pos
  have tail := (cmp.common.flip.sub (show v-t ≤ s by omega)).tail
  rw [show t+(v-t) = v by omega] at tail
  have hit := q.fromA.transfer tail (by omega)
  have end_ : a+(v-t) ≤ r := le_of_not_gt fun gt => l.empty _ gt (by omega) hit
  have low : u-t ≤ b-a := by omega
  have weak := (tour_order g.flip m h).mpr low
  apply lt_of_le_of_ne weak
  intro eq
  have cp := (same_tour g h m eq.symm).2 s cmp.nn (by omega)
  have := cmp.low
  have := cmp.high
  omega

structure RunPay (w : Line) (A C : Marker) (a b x f y d p s B : ℤ) : Prop where
  now : Tour w C A a b x
  prior : Tour w C A (a-p) f y
  raw : ReturnPayment w C a b d p s f B
  delay : x-a ≤ d
lemma run_pay (h : Both w A C R S B M L) (N : ℤ) :
    ∃ T, ∀ {a b x i j d}, T ≤ a → Tour w C A a b x →
      Alternating.tally w A a b = i → 0 < j → j ≤ cap w A R → Higher w A C i j d →
      ∃ f y p s, RunPay w A C a b x f y d p s B ∧ max N L < a+s-3*p := by
  obtain ⟨T,_,give⟩ := h.actual.late_payments (max N L)
  refine ⟨T,?_⟩
  intro a b x i j d late v hi jp jl higher
  obtain ⟨t,_,lt,y,u,m,_,hj⟩ := run_exists h jp jl L
  have cmp := higher.at_tours h.best.toBestPair v m hi hj
  obtain ⟨p,s,f,q,small⟩ := give C a b t u d late (h.base.trans lt)
    h.best.right h.best.oftenC cmp
  have lag := fork_after_switch h.best.toBestPair v m cmp
  have shift := q.shift
  have tt := q.fork.before
  have bound := q.inside
  have nn := q.fork.nn
  have cp := (q.fork.common.sub (show x-a ≤ s by omega)).tail
  rw [show a+(x-a) = x by omega] at cp
  have hit := v.out.hit.transfer cp (v.out.toChange.toUntilEnd.room h.best.toEndPair.flip)
  rcases h.flip.casesOf q.copied (by omega) with ⟨_,k⟩|⟨z,r⟩
  · have := v.out.later
    have := k.span.1.first _ (by omega) hit
    have := k.internal
    omega
  exact ⟨f,z,p,s,⟨v,r,q,lag⟩,small⟩
namespace RunPay
variable (q : RunPay w A C a b x f y d p s B)
include q
lemma higher : Higher w A C (Alternating.tally w A a b) (Alternating.tally w A (a-p) f) s :=
  ⟨_,_,_,_,_,_,q.now,q.prior,rfl,rfl,q.raw.fork⟩
lemma back (h : EndPair w A C) (u1 : BlockRun w A C t u i) (u2 : BlockRun w C A u a j) :
    a-p ≤ t :=
  u1.before_next u2 h q.prior.out (by have := q.raw.inside; have := q.raw.fork.nn; omega)
lemma context (h : Both w A C R S B M L) (u1 : BlockRun w A C t u i)
    (u2 : BlockRun w C A u a j) (late : L ≤ a-p) :
    a-t+C.len ≤ 2*p-s ∨ (a-p = t ∧ j = 1 ∧ i < Alternating.tally w A a b) := by
  by_cases enough : a-t+C.len ≤ 2*p-s
  · exact Or.inl enough
  have le := q.back h.best.toEndPair u1 u2
  have bound := q.raw.inside
  have eq : a-p = t := by
    by_contra ne
    have := h.best.right.distance q.prior.out.fromA u1.begins (by omega)
    omega
  subst t
  obtain ⟨z,g,v,r,hi⟩ := u1
  have ef := (v.step h.best.toEndPair.flip).toNextEnd.unique q.raw.copied.toNextEnd
  subst g
  have low := q.raw.fork.before
  have stop : a = f := by
    have step := u2.lt
    have l := r.first _ step u2.ends
    by_contra ne
    have := h.best.right.distance r.hit u2.ends (by omega)
    omega
  obtain ⟨l,_,o⟩ := q.now.endLeg h.ready.flip
    (by have := q.now.back.1.later; have := q.now.out.later; have := q.raw.fork.nn; omega)
  have inc := fork_larger h.best.toBestPair q.now q.prior o r q.raw.fork (by omega)
  exact Or.inr ⟨rfl,u2.singleton h.best.toEndPair.flip (by rwa [stop]),by omega⟩
end RunPay
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
def Frequent (P : ℤ → Prop) : Prop := ∀ N, ∃ a, N ≤ a ∧ P a
def More (w : Line) (A C : Marker) (P : ℤ → Prop) (i : ℕ) (b : ℤ) : Prop :=
  ∃ a, P a ∧ BlockRun w A C a b i
def Can (w : Line) (A C : Marker) (P : ℤ → Prop) (i : ℕ) : Prop :=
  Frequent (More w A C P i)

structure LeastAfter (w : Line) (A C : Marker) (P : ℤ → Prop) (i : ℕ) : Prop where
  often : Can w A C P i
  minimal : ∀ j d, Higher w A C i j d → ¬ Can w A C P j
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b t u : ℤ}
  {i j k z : ℕ} {P : ℤ → Prop}
lemma Can.late (p : Can w A C P i) (h : Both w A C R S B M L) (N : ℤ) :
    ∃ a b, N ≤ a ∧ P a ∧ BlockRun w A C a b i := by
  obtain ⟨y,ly,x,q,r⟩ := p (N+2*B)
  have := r.span h
  exact ⟨x,y,by omega,q,r⟩
lemma Can.sizes (p : Can w A C P i) (h : Both w A C R S B M L) :
    0 < i ∧ i ≤ cap w A R := by
  obtain ⟨_,_,_,_,r⟩ := p 0
  exact ⟨r.pos,r.bound h⟩
lemma stable_choices (Q : ℕ → ℤ → Prop) (m : ℕ) :
    ∃ N, ∀ i ≤ m, ∀ t, N ≤ t → Q i t → Frequent (Q i) := by
  classical
  have single (i : ℕ) : ∃ N, ∀ t, N ≤ t → Q i t → Frequent (Q i) := by
    by_cases live : Frequent (Q i)
    · exact ⟨0,fun _ _ _ => live⟩
    unfold Frequent at live
    obtain ⟨n,bad⟩ := not_forall.mp live
    exact ⟨n,fun t l p => (bad ⟨t,l,p⟩).elim⟩
  induction m with
  | zero =>
    obtain ⟨n,r⟩ := single 0
    exact ⟨n,fun i h => by rw [show i = 0 by omega]; exact r⟩
  | succ m ih =>
    obtain ⟨n,r⟩ := ih
    obtain ⟨l,s⟩ := single (m+1)
    refine ⟨max n l,?_⟩
    intro i le t lo p
    rcases le.eq_or_lt with eq|lt
    · subst i
      exact s t (by omega) p
    exact r i (by omega) t (by omega) p
lemma minimum (h : Both w A C R S B M L) (nonempty : ∃ i, Can w A C P i) :
    ∃ i, LeastAfter w A C P i := by
  obtain ⟨_,order⟩ := ranks h
  obtain ⟨i,r,least⟩ := order.minimize _ nonempty (fun _ p => p.sizes h)
  refine ⟨i,r,?_⟩
  intro j d higher can
  obtain ⟨_,q⟩ := least j can (Ne.symm (higher.ne h.best.toBestPair))
  exact higher.opposite q h.best.toBestPair
lemma continue_run (h : Both w A C R S B M L) (p : Can w C A P j) :
    ∃ i, LeastAfter w A C (More w C A P j) i := by
  apply minimum h
  obtain ⟨N,fixed⟩ := stable_choices (More w A C (More w C A P j)) (cap w A R)
  obtain ⟨t,lo,u,ctx,q⟩ := p (max L N)
  obtain ⟨b,i,k⟩ := q.next h.flip (by omega)
  have := k.lt
  exact ⟨i,fixed i (k.bound h) b (by omega) ⟨t,⟨u,ctx,q⟩,k⟩⟩
lemma LeastAfter.depart (p : LeastAfter w A C P i) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (ne : i ≠ z) (N : ℤ) :
    ∃ a b x f y d q s, P a ∧ Higher w A C i z d ∧
      RunPay w A C a b x f y d q s B ∧ max L N < a+s-3*q ∧
      Alternating.tally w A a b = i ∧ ¬ P (a-q) := by
  obtain ⟨n,fixed⟩ := stable_choices (More w A C P) (cap w A R)
  obtain ⟨T,give⟩ := run_pay h (max n N)
  obtain ⟨a,u,lo,ctx,x,b,v,_,hi⟩ := p.often.late h T
  obtain ⟨ip,il⟩ := p.often.sizes h
  obtain ⟨d,cmp⟩ := best.beats i ip il ne
  obtain ⟨f,y,q,s,pay,late⟩ := give lo v hi best.pos best.le cmp
  refine ⟨a,b,x,f,y,d,q,s,ctx,cmp,pay,by omega,hi,?_⟩
  intro lower
  have := pay.raw.inside
  have := pay.raw.fork.nn
  have := pay.raw.copied.later
  obtain ⟨t,l,r⟩ := pay.prior.endLeg h.ready.flip (by omega)
  have earlier : BlockRun w A C (a-q) t (Alternating.tally w A (a-q) f) :=
    ⟨y,f,pay.prior,r,rfl⟩
  have high := pay.higher
  rw [hi] at high
  apply p.minimal _ s high
  have := earlier.lt
  exact fixed _ (earlier.bound h) _ (by omega) ⟨a-q,lower,earlier⟩
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {x : ℕ → Bool} {e : ℕ → ℤ}
  {B M L : ℤ} {a b i j k n d f l : ℕ}
lemma inv_true : inv x i = true ↔ x i = false := by
  simp [inv]
lemma inv_false : inv x i = false ↔ x i = true := by
  simp [inv]
lemma dec_neg {P : Prop} [Decidable P] : decide P = false ↔ ¬ P := by
  by_cases h : P <;> simp [h]
lemma Chunk.fall (p : Chunk x a k) (q : Chunk (inv x) (a+k) j)
    (r : Chunk x (a+k+j) i) :
    MatchBits x (a+1) (Projection.fall k j i) (k+j+i) := by
  intro b le
  rcases lt_or_ge b k with lt|ge
  · rw [p.middle _ (by omega) (by omega)]
    symm
    rw [Projection.fall,dec_neg]
    omega
  rcases lt_or_ge b (k+j) with low|high
  · rw [inv_false.mp (q.middle (a+1+b) (by omega) (by omega))]
    symm
    rw [Projection.fall,decide_eq_true_eq]
    omega
  rcases le.eq_or_lt with eq|lt
  · rw [show a+1+b = a+k+j+i+1 by omega,r.stop]
    symm
    rw [Projection.fall,decide_eq_true_eq]
    omega
  rw [r.middle _ (by omega) (by omega)]
  symm
  rw [Projection.fall,dec_neg]
  omega
lemma MatchBits.descending (p : MatchBits x (a+1) (fall l j i) (l+j+i))
    (mid : 2 ≤ j) (pos : 0 < i) (big : 0 < l) :
    MatchBits x (a+1) (crown l) l ∧ Chunk (inv x) (a+l) j ∧
      Chunk x (a+l+j) i := by
  refine ⟨?_,⟨by omega,?_,?_,?_⟩,pos,?_,?_,?_⟩
  · intro b le
    rcases le.eq_or_lt with eq|lt
    · rw [eq,(p.fall_pos (k := a+1+l) (by omega) (by omega)).mpr (by omega)]
      simp [crown]
    rw [(p.fall_neg (k := a+1+b) (by omega) (by omega)).mpr (by omega)]
    simp [crown,not_le_of_gt lt]
  · rw [inv_true,p.fall_neg (by omega) (by omega)]
    omega
  · intro b lo hi
    rw [inv_false,p.fall_pos (by omega) (by omega)]
    omega
  · rw [inv_true,p.fall_neg (by omega) (by omega)]
    omega
  · rw [p.fall_pos (by omega) (by omega)]
    omega
  · intro b lo hi
    rw [p.fall_neg (by omega) (by omega)]
    omega
  rw [p.fall_pos (by omega) (by omega)]
  omega
lemma Three.sizes (q : Three w A C k j i) (h : Both w A C R S B M L) :
    0 < k ∧ k ≤ cap w A R ∧ 0 < j ∧ j ≤ cap w C S ∧ 0 < i ∧ i ≤ cap w A R := by
  obtain ⟨_,_,_,_,_,u,v,r⟩ := q 0
  exact ⟨u.pos,u.bound h,v.pos,v.bound h.flip,r.pos,r.bound h⟩
lemma Three.bits (q : Three w A C k j i) (h : Layout w A C R S B M L e x) :
    OftenBits x (fall k j i) (k+j+i) := by
  intro N
  obtain ⟨t,u,v,s,lo,p,r,f⟩ := q (e N)
  obtain ⟨a,l,eq,head,step⟩ := h.locate_run h.best.toLivePair h.ready
    ((h.late N).trans lo) lo p
  subst u
  obtain ⟨mid,stop⟩ := h.reverse.show_bits r
  subst v
  exact ⟨a+1,by omega,head.fall mid (h.show_bits f).1⟩
lemma Three.promote_bits (q : Three w A C k j i) (h : Layout w A C R S B M L e x)
    (lt : i < k) (mid : 2 ≤ j) :
    OftenBits x (fall (cap w A R) j i) (cap w A R+j+i) := by
  obtain ⟨_,big,_,_,pos,_⟩ := q.sizes h.toBoth
  intro N
  obtain ⟨a,b,lo,_,s,r,l,t⟩ := h.meet h.best h.actual h.maximum (q.bits h)
    (crown_rigid (by omega)) (fall_rigid lt pos mid) N
  exact ⟨a,lo,join_fall s r lt pos mid big l t⟩

theorem Three.promote (q : Three w A C k j i) (h : Both w A C R S B M L)
    (lt : i < k) (mid : 2 ≤ j) : Three w A C (cap w A R) j i := by
  obtain ⟨e,x,s⟩ := layout h
  obtain ⟨_,big,_,_,pos,_⟩ := q.sizes h
  intro N
  obtain ⟨m,late⟩ := s.beyond N
  obtain ⟨a,lo,p⟩ := q.promote_bits s lt mid (m+1)
  cases a with
  | zero => omega
  | succ a =>
    obtain ⟨first_,second,third⟩ := MatchBits.descending p mid pos (by omega)
    exact ⟨_,_,_,_,late.trans (s.strict.monotone (show m ≤ a by omega)),
      s.read (s.full first_),s.reverse.read second,s.read third⟩

theorem Three.unique_descent (q : Three w A C k j i) (r : Three w A C n d f)
    (h : Both w A C R S B M L) (lt : i < k) (mid : 2 ≤ j)
    (lt' : f < n) (mid' : 2 ≤ d) : j = d ∧ i = f := by
  obtain ⟨e,x,s⟩ := layout h
  obtain ⟨_,big,_,_,pos,_⟩ := q.sizes h
  obtain ⟨_,high,_,_,pos',_⟩ := r.sizes h
  have li := lt.trans_le big
  have lf := lt'.trans_le high
  obtain ⟨a,b,_,_,u,v,left,right⟩ := s.meet h.best h.actual
    (q.promote_bits s lt mid) (r.promote_bits s lt' mid')
    (fall_rigid li pos mid) (fall_rigid lf pos' mid') 0
  have eq : a = b := by
    rcases le_total a b with le|le
    · exact fall_overlap u v li mid le right
    exact (fall_overlap v u lf mid' le left).symm
  subst b
  exact fall_unique u v pos pos'
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c t u d : ℤ}
  {i j k z : ℕ}
lemma BlockRun.room (p : BlockRun w A C a b i) (g : EndPair w A C) :
    A.len ≤ b-a := by
  have := g.apart _ _ p.ends p.begins
  have := p.lt
  have := g.right.pos
  omega
lemma replay_pair (h : Both w A C R S B M L)
    (p : BlockRun w A C a b i) (q : BlockRun w C A b c j)
    (cp : Tail w w c t d) (full : c-a+C.len ≤ d)
    (late : L ≤ t-(c-a)) (r : Direct w C A t u) :
    BlockRun w A C (t-(c-a)) (t-(c-b)) i ∧ BlockRun w C A (t-(c-b)) t j := by
  have := p.room h.best.toEndPair
  have := h.best.right.pos
  have := p.lt
  have last := q.replay h.flip cp (by omega) (by omega) r
  obtain ⟨z,sw⟩ := last.left
  have := q.lt
  have back := cp.back (k := c-b) (by omega)
  rw [show c-(c-b) = b by omega] at back
  have first_ := p.replay h back (by omega) (by omega) sw
  rw [show t-(c-b)-(b-a) = t-(c-a) by omega] at first_
  exact ⟨first_,last⟩
def Anywhere (_ : ℤ) : Prop := True
def Past2 (w : Line) (A C : Marker) (i j : ℕ) : ℤ → Prop :=
  More w C A (More w A C Anywhere i) j
lemma Twins.frequent (p : Twins w A C i j) : Frequent (Past2 w A C i j) := by
  intro N
  obtain ⟨a,b,c,l,u,v⟩ := p N
  exact ⟨c,(l.trans u.lt.le).trans v.lt.le,b,⟨a,trivial,u⟩,v⟩
lemma Twins.sizes (p : Twins w A C i j) (h : Both w A C R S B M L) :
    0 < i ∧ i ≤ cap w A R ∧ 0 < j ∧ j ≤ cap w C S := by
  obtain ⟨_,_,_,_,u,v⟩ := p 0
  exact ⟨u.pos,u.bound h,v.pos,v.bound h.flip⟩
lemma twins_of_freq (h : Both w A C R S B M L) (p : Frequent (Past2 w A C i j)) :
    Twins w A C i j := by
  intro N
  obtain ⟨c,l,b,⟨a,_,r⟩,q⟩ := p (N+4*B)
  have := r.span h
  have := q.span h.flip
  exact ⟨a,b,c,by omega,r,q⟩
lemma three_of_can (h : Both w A C R S B M L) (p : Can w A C (Past2 w A C i j) k) :
    Three w A C i j k := by
  intro N
  obtain ⟨c,d,l,⟨b,⟨a,_,r⟩,q⟩,s⟩ := p.late h (N+4*B)
  have := r.span h
  have := q.span h.flip
  exact ⟨a,b,c,d,by omega,r,q,s⟩
lemma LeastAfter.pair (v : LeastAfter w A C (Past2 w A C i j) k)
    (h : Both w A C R S B M L) (best : Preferred w A C (cap w A R) z) :
    k = z ∨ (j = 1 ∧ i < k) := by
  by_cases eq : k = z
  · exact Or.inl eq
  obtain ⟨a,b,x,f,y,d,p,s,⟨u,⟨t,_,r⟩,q⟩,_,pay,late,hi,missing⟩ :=
    v.depart h best eq L
  have := pay.raw.inside
  have := pay.raw.fork.nn
  rcases pay.context h r q (by omega) with full|⟨_,one,gt⟩
  · obtain ⟨k',l'⟩ := replay_pair h r q pay.raw.copy.flip full
      (by have := h.best.right.pos; omega) pay.prior.out
    exact (missing ⟨_,⟨_,trivial,k'⟩,l'⟩).elim
  exact Or.inr ⟨one,by omega⟩

theorem Twins.least (p : Twins w A C i j) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (test : 2 ≤ j ∨ i = cap w A R) :
    LeastAfter w A C (Past2 w A C i j) z := by
  obtain ⟨k,r⟩ := continue_run h (P := More w A C Anywhere i) (j := j) p.frequent
  rcases LeastAfter.pair (i := i) (j := j) r h best with same|higher
  · subst k
    exact r
  have := r.often.sizes h
  omega

theorem Twins.extend (p : Twins w A C i j) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (mid : 2 ≤ j) :
    Three w A C i j z :=
  three_of_can h (p.least h best (Or.inl mid)).often

theorem Twins.extend_top (p : Twins w A C (cap w A R) j) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) :
    Three w A C (cap w A R) j z :=
  three_of_can h (p.least h best (Or.inr rfl)).often
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
def Past (w : Line) (A C : Marker) : List ℕ → ℤ → Prop
  | [],_ => True
  | i :: xs,b => ∃ a, Past w C A xs a ∧ BlockRun w A C a b i

inductive Parsed (w : Line) : Marker → Marker → List ℕ → ℤ → ℤ → Prop
  | nil (A C : Marker) (b : ℤ) : Parsed w A C [] b (b-A.len)
  | cons {A C : Marker} {a b o : ℤ} {i : ℕ} {xs : List ℕ}
      (run : BlockRun w A C a b i) (earlier : Parsed w C A xs a o) :
      Parsed w A C (i :: xs) b o
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d u t o y : ℤ}
  {i j k : ℕ} {xs ys : List ℕ}
lemma Past.parse (h : Past w A C xs b) : ∃ o, Parsed w A C xs b o := by
  induction xs generalizing A C b with
  | nil => exact ⟨_,.nil _ _ _⟩
  | cons i xs ih =>
    obtain ⟨a,f,r⟩ := h
    obtain ⟨o,l⟩ := ih f
    exact ⟨o,.cons r l⟩
lemma BlockRun.same_end (p : BlockRun w A C a b i)
    (q : BlockRun w A C t b j) (g : EndPair w A C) : a = t ∧ i = j := by
  obtain ⟨x,y,r,s,h⟩ := p
  obtain ⟨u,d,f,l,k⟩ := q
  have end_ := s.toNextEnd.unique l.toNextEnd
  subst d
  have left := r.step g.flip
  have right := f.step g.flip
  have eq : a = t := by
    rcases lt_trichotomy a t with lt|eq|gt
    · have := left.first _ lt right.start
      have := right.later
      omega
    · exact eq
    have := right.first _ gt left.start
    have := left.later
    omega
  subst t
  exact ⟨rfl,h.symm.trans k⟩
namespace Parsed
lemma past (p : Parsed w A C xs b o) : Past w A C xs b := by
  induction p with
  | nil => trivial
  | cons r _ ih => exact ⟨_,ih,r⟩
lemma uncons (p : Parsed w A C (i :: xs) b o) :
    ∃ a, BlockRun w A C a b i ∧ Parsed w C A xs a o := by
  cases p with
  | cons r g => exact ⟨_,r,g⟩
lemma start (p : Parsed w A C xs b o) (g : EndPair w A C) : o ≤ b-A.len := by
  induction p with
  | nil => exact le_rfl
  | cons r _ ih =>
    have := r.room g
    have := g.right.pos
    have := ih g.flip
    omega
lemma same (p : Parsed w A C xs b o) (q : Parsed w A C ys b y) (g : EndPair w A C) :
    ∀ k, k < xs.length → k < ys.length → xs[k]? = ys[k]? := by
  induction xs generalizing A C ys b with
  | nil =>
    intro k l
    simp at l
  | cons i xs ih =>
    cases ys with
    | nil =>
      intro k _ l
      simp at l
    | cons j ys =>
      obtain ⟨a,r,f⟩ := p.uncons
      obtain ⟨u,s,h⟩ := q.uncons
      obtain ⟨eq,lab⟩ := r.same_end s g
      subst u
      subst j
      intro k lo hi
      cases k with
      | zero => rfl
      | succ k =>
        simp only [List.length_cons,Nat.succ_lt_succ_iff] at lo hi
        exact ih f h g.flip k lo hi
lemma replay (p : Parsed w A C xs b o) (h : Both w A C R S B M L)
    (cp : Tail w w b t d) (full : b-o ≤ d) (late : L ≤ t-d)
    (s : Direct w A C t u) : ∃ q, Parsed w A C xs t q := by
  induction xs generalizing A C R S b t d u with
  | nil => exact ⟨_,.nil _ _ _⟩
  | cons i xs ih =>
    obtain ⟨a,r,v⟩ := p.uncons
    have := v.start h.best.toEndPair.flip
    have := h.best.right.pos
    have := r.lt
    have r' := r.replay h cp (by omega) (by omega) s
    obtain ⟨z,f⟩ := r'.left
    have left := cp.back (k := b-a) (by omega)
    rw [show b-(b-a) = a by omega] at left
    obtain ⟨q,g⟩ := ih v h.flip left (by omega) (by omega) f
    exact ⟨q,.cons r' g⟩
end Parsed
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d u t o y p s f : ℤ} {i j k q : ℕ} {xs : List ℕ}
lemma BlockRun.before_last (h : BlockRun w C A b c j) (g : EndPair w A C)
    (v : Direct w C A t u) (lt : t < c) : t ≤ b := by
  obtain ⟨_,_,r,q,_⟩ := h
  by_contra! high
  have := (r.step g).first _ (high.trans v.later) v.hit
  have := q.later
  exact v.empty _ lt (by omega) q.fromA
lemma Parsed.empty (r : Parsed w A C [] b o) : o = b-A.len := by
  cases r
  rfl
lemma Parsed.cut (r : Parsed w C A xs a o) (g : EndPair w A C) (atA : C.ends w a)
    (sw : Direct w C A t u) (early : t ≤ a) (late : o < t) :
    ∃ q, q % 2 = 0 ∧ q ≤ xs.length ∧
      Parsed w C A (xs.take q) a (t-C.len) ∧ Parsed w C A (xs.drop q) t o := by
  suffices ∀ n : ℕ, xs.length ≤ n →
      ∃ q, q % 2 = 0 ∧ q ≤ xs.length ∧
        Parsed w C A (xs.take q) a (t-C.len) ∧ Parsed w C A (xs.drop q) t o from
    this _ le_rfl
  intro n
  induction n generalizing xs a with
  | zero =>
    intro size
    have eq : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    have same : t = a := by
      by_contra ne
      have := g.right.distance sw.fromA atA (by omega)
      have := r.empty
      omega
    subst a
    exact ⟨0,rfl,by omega,.nil _ _ _,r⟩
  | succ n ih =>
    intro size
    rcases early.eq_or_lt with eq|lt
    · subst a
      exact ⟨0,rfl,by omega,.nil _ _ _,r⟩
    cases xs with
    | nil =>
      have := g.right.distance sw.fromA atA lt
      have := r.empty
      omega
    | cons j rest =>
      obtain ⟨b,h,l⟩ := r.uncons
      cases rest with
      | nil =>
        have := l.empty
        have := h.before_last g sw lt
        have := g.apart _ _ h.begins sw.fromA
        have := g.right.pos
        omega
      | cons i tail =>
        obtain ⟨c,k,v⟩ := l.uncons
        have before := k.before_next h g sw lt
        simp only [List.length_cons] at size
        obtain ⟨q,even,hi,left,right⟩ := ih v k.begins before (by omega)
        exact ⟨q+2,by omega,by simp only [List.length_cons]; omega,
          .cons h (.cons k left),right⟩

structure Echo (xs : List ℕ) (q : ℕ) : Prop where
  even : q % 2 = 0
  big : 4 ≤ q
  proper : q < xs.length
  copy : ∀ k, k < q → q+k < xs.length → xs[k]? = xs[q+k]?
lemma Parsed.echo (r : Parsed w C A xs a o) (h : Both w A C R S B M L)
    (atA : C.ends w a) (sw : Direct w C A t u)
    (early : t < a) (cp : Tail w w a t d) (full : a-t+C.len ≤ d)
    (late : L ≤ t-d) (miss : o < a-d) :
    ∃ q, 0 < q ∧ q % 2 = 0 ∧ q < xs.length ∧ Parsed w C A (xs.take q) a (t-C.len) ∧
      ∀ k, k < q → q+k < xs.length → xs[k]? = xs[q+k]? := by
  have := h.best.right.pos
  obtain ⟨q,ev,hi,first_,last⟩ := r.cut h.best.toEndPair atA sw early.le (by omega)
  have pos : 0 < q := by
    by_contra! bad
    have eq : q = 0 := by omega
    subst q
    have := first_.empty
    omega
  have lo : q < xs.length := by
    by_contra! bad
    rw [show q = xs.length by omega,List.drop_length] at last
    have := last.empty
    omega
  obtain ⟨l,left⟩ := first_.replay h.flip cp (by omega) late sw
  refine ⟨q,pos,ev,lo,first_,?_⟩
  intro k l r'
  have test := left.same last h.best.toEndPair.flip k
    (by rw [List.length_take]; omega) (by rw [List.length_drop]; omega)
  simpa [List.getElem?_take,List.getElem?_drop,l] using test
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection
def ShortOnly (xs : List ℕ) : Prop := ∀ q, ¬ Echo xs q
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p d s t u o : ℤ}
  {i j k z n : ℕ} {xs : List ℕ}
lemma short_four (le : xs.length ≤ 4) : ShortOnly xs := by
  intro q h
  have := h.big
  have := h.proper
  omega
lemma RunPay.local_pair (p0 : RunPay w A C a b x f y d p s B)
    (h : Both w A C R S B M L) (late : L < a+s-3*p)
    (r : BlockRun w A C t u i) (q : BlockRun w C A u a j)
    (earlier : Past w C A xs t) (miss : ¬ Past w C A (j::i::xs) (a-p))
    (short : ShortOnly (j::i::xs)) : a-p = t := by
  have le := p0.back h.best.toEndPair r q
  by_contra ne
  have lt : a-p < t := by omega
  have prior := p0.raw.copied.first _ lt r.begins
  have order := r.lt.trans q.lt
  have sep := h.best.right.distance r.begins q.ends order
  have bound := p0.raw.fork.before
  have inside := p0.raw.inside
  have nn := p0.raw.fork.nn
  obtain ⟨o,fst⟩ := earlier.parse
  have path := Parsed.cons q (.cons r fst)
  have low : L ≤ a-p-(2*p-s) := by omega
  have cut : o < a-(2*p-s) := by
    by_contra! ge
    obtain ⟨_,copy⟩ := path.replay h.flip p0.raw.copy.flip (by omega) low p0.prior.out
    exact miss copy.past
  obtain ⟨l,pos,even,len,first_,same⟩ := path.echo h q.ends p0.prior.out
    (by omega) p0.raw.copy.flip (by omega) low cut
  have big : 4 ≤ l := by
    by_contra! small
    have eq : l = 2 := by omega
    subst l
    change Parsed w C A [j,i] a (a-p-C.len) at first_
    obtain ⟨v,last,left⟩ := first_.uncons
    have vu := (last.same_end q h.best.toEndPair.flip).1
    subst v
    obtain ⟨e,prev,atE⟩ := left.uncons
    have := (prev.same_end r h.best.toEndPair).1
    have := atE.empty
    omega
  exact short l ⟨even,big,len,same⟩

structure Turn (w : Line) (A C : Marker) (L B : ℤ) (xs : List ℕ) (i j k : ℕ)
    (a b x f y d p s u : ℤ) : Prop where
  pay : RunPay w A C a b x f y d p s B
  late : L < a+s-3*p
  first : BlockRun w A C (a-p) u i
  last : BlockRun w C A u a j
  past : Past w C A xs (a-p)
  current : Alternating.tally w A a b = k
lemma LeastAfter.turn (p0 : LeastAfter w A C (Past w C A (j::i::xs)) k)
    (h : Both w A C R S B M L) (best : Preferred w A C (cap w A R) z)
    (ne : k ≠ z) (short : ShortOnly (j::i::xs)) :
    ∃ a b x f y d p s u, Turn w A C L B xs i j k a b x f y d p s u := by
  obtain ⟨a,b,x,f,y,d,p,s,⟨u,⟨t,earlier,r⟩,q⟩,_,pay,late,lab,miss⟩ :=
    p0.depart h best ne L
  have start : L < a+s-3*p := by omega
  have eq := pay.local_pair h start r q earlier miss short
  subst t
  exact ⟨a,b,x,f,y,d,p,s,u,pay,start,r,q,earlier,lab⟩
namespace Turn
variable (v : Turn w A C L B xs i j k a b x f y d p s u)
include v
lemma via (g : EndPair w A C) : Direct w A C u f ∧ Alternating.tally w A (a-p) f = i := by
  obtain ⟨_,c,m,r,tie⟩ := v.first
  have eq := (m.step g.flip).toNextEnd.unique v.pay.raw.copied.toNextEnd
  subst c
  exact ⟨r,tie⟩
lemma departure (g : EndPair w A C) : Higher w A C k i s := by
  have q := v.pay.higher
  rwa [v.current,(v.via g).2] at q
lemma replay_last (h : Both w A C R S B M L) :
    BlockRun w C A (u-p) (a-p) j := by
  have := v.first.room h.best.toEndPair
  have := v.pay.raw.inside
  have := v.pay.raw.fork.nn
  have := v.late
  have := v.last.lt
  have := h.best.left.pos
  have q := v.last.replay h.flip v.pay.raw.copy.flip (by omega) (by omega) v.pay.prior.out
  rwa [show a-p-(a-u) = u-p by omega] at q
lemma twice (h : Both w A C R S B M L) (mid : 2 ≤ j) :
    BlockRun w A C (a-2*p) (u-p) i ∧ BlockRun w C A (u-p) (a-p) j := by
  have := v.pay.raw.inside
  have := v.pay.raw.fork.nn
  have := v.late
  have more := (v.pay.context h v.first v.last (by omega)).resolve_right (by omega)
  have pair := replay_pair h v.first v.last v.pay.raw.copy.flip more (by omega)
    v.pay.prior.out
  rwa [show a-p-(a-(a-p)) = a-2*p by omega,show a-p-(a-u) = u-p by omega] at pair
end Turn
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
def SeenRuns (w : Line) (A C : Marker) (xs : List ℕ) : Prop :=
  Frequent (Past w A C xs)
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {i j k l z v : ℕ} {xs : List ℕ}
lemma LeastAfter.seen (p : LeastAfter w A C (Past w C A xs) i) :
    SeenRuns w A C (i::xs) := p.often
lemma SeenRuns.choose (p : SeenRuns w C A (i::xs)) (h : Both w A C R S B M L) :
    ∃ k, LeastAfter w A C (Past w C A (i::xs)) k :=
  continue_run h (P := Past w A C xs) (j := i) p
lemma SeenRuns.triple (p : SeenRuns w A C (k::j::i::xs)) (h : Both w A C R S B M L) :
    Three w A C i j k := by
  apply three_of_can h
  intro N
  obtain ⟨d,lo,c,⟨b,⟨a,_,r⟩,s⟩,v⟩ := p N
  exact ⟨d,lo,c,⟨b,⟨a,trivial,r⟩,s⟩,v⟩
lemma SeenRuns.head (p : SeenRuns w A C (i::xs)) (h : Both w A C R S B M L) :
    0 < i ∧ i ≤ cap w A R := by
  obtain ⟨_,_,_,_,r⟩ := p 0
  exact ⟨r.pos,r.bound h⟩
lemma SeenRuns.force_one (p : SeenRuns w C A (j::i::k::xs)) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (ne : k ≠ j)
    (short : ShortOnly (j::i::k::xs)) :
    SeenRuns w A C (z::j::i::k::xs) := by
  obtain ⟨y,s⟩ := p.choose h
  by_cases same : y = z
  · subst y
    exact s.seen
  obtain ⟨_,_,_,_,_,_,_,_,_,turn⟩ := s.turn h best same short
  obtain ⟨_,_,r⟩ := turn.past
  exact (ne (r.same_end (turn.replay_last h) h.best.toEndPair.flip).2).elim
lemma SeenRuns.force_two (p : SeenRuns w C A (j::i::k::l::xs)) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (mid : 2 ≤ j) (ne : l ≠ i)
    (short : ShortOnly (j::i::k::l::xs)) :
    SeenRuns w A C (z::j::i::k::l::xs) := by
  obtain ⟨y,s⟩ := p.choose h
  by_cases same : y = z
  · subst y
    exact s.seen
  obtain ⟨_,_,_,_,_,_,_,_,_,turn⟩ := s.turn h best same short
  obtain ⟨_,⟨_,_,r⟩,q⟩ := turn.past
  obtain ⟨r',q'⟩ := turn.twice h mid
  have eq := (q.same_end q' h.best.toEndPair.flip).1
  rw [eq] at r
  exact (ne (r.same_end r' h.best.toEndPair).2).elim
lemma short_five (ne : i ≠ z) : ShortOnly [z,v,z,v,i] := by
  intro q h
  have := h.big
  have small : q < 5 := h.proper
  have eq : q = 4 := by omega
  subst q
  have e : some z = some i := h.copy 0 (by decide) (by simp)
  exact ne (Option.some.inj e.symm)
lemma short_six (ne : i ≠ z) (v : ℕ) : ShortOnly [v,z,v,z,v,i] := by
  intro q h
  have := h.big
  have := h.even
  have small : q < 6 := h.proper
  have eq : q = 4 := by omega
  subst q
  have e : some z = some i := h.copy 1 (by decide) (by simp)
  exact ne (Option.some.inj e.symm)

theorem Twins.first_five (p : Twins w A C i v) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (other : Preferred w C A (cap w C S) v)
    (mid : 2 ≤ v) (ne : i ≠ z) : SeenRuns w A C [z,v,z,v,i] := by
  have first_ : SeenRuns w A C [z,v,i] := (p.least h best (Or.inl mid)).often
  have next := first_.force_one h.flip other ne (short_four (by simp))
  exact next.force_two h best mid ne (short_four (by simp))
end Projection
end F1Rows
end

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t r u f k : ℤ} {e : ℕ → ℤ} {i j : ℕ}
lemma returnCopy (h : ReturnTo w A a b)
    (cp : Tail w w b t (b-a+A.len)) : ReturnTo w A (t-(b-a)) t := by
  have ba := h.later
  have start := h.start.copy cp (by omega) ba.le
  refine ⟨⟨by omega,h.hit.transfer cp (by omega),?_⟩,start⟩
  intro i late hit
  by_contra! lt
  have back := hit.copy cp.flip (by omega) lt.le
  have := h.first _ (by omega) back
  omega
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma prior (u : A.ends w a) (late : L ≤ a) : w (a-A.len-1) = 2 := by
  have := h.actual.bp
  exact Isolated.preceded h.actual h.best
    (fun t l d le => h.live t l d (by omega)) u late
end Both

namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma locateA (hit : A.ends w a) (late : e i ≤ a) : ∃ j, i ≤ j ∧ e j = a := by
  obtain ⟨n,le⟩ := h.beyond a
  obtain ⟨j,_,eq⟩ := h.cover hit ((h.strict.monotone (Nat.zero_le i)).trans late) le
  exact ⟨j,h.strict.le_iff_le.mp (by rwa [eq]),eq⟩
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace

structure HighMark (w : Line) (A C D : Marker) (e : ℕ → ℤ) (k : ℕ) : Prop where
  live : D.recurs w
  hard : HardEnd w D
  span : A.len+C.len ≤ D.len
  final_ : A.ends w D.stop
  clean : Clean w A D
  level : ∀ i, D.ends w (e (i+1)) ↔ k ≤ counts w C e i
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L a b t y : ℤ} {i j k m : ℕ}
lemma HighMark.atA (v : HighMark w A C D e k) (hit : D.ends w t) : A.ends w t :=
  v.clean.occurs hit
lemma HighMark.fits (v : HighMark w A C D e k) (u : ReturnTo w A a b)
    (hit : D.ends w b) : D.len ≤ b-a := by
  have := v.clean.2.2 _ _ hit u.start u.later
  omega
lemma HighMark.room (v : HighMark w A C D e k) (u : Trace w A e)
    (hi : k ≤ counts w C e i) : D.len ≤ e (i+1)-e i :=
  v.fits (u.step i) ((v.level i).mpr hi)
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma anchor_present (f : LiveSpan w C A a b) (hit : (piece C a b).ends w (e (i+1))) :
    depth w C a b ≤ counts w C e i := by
  have cp := f.1.transfer h.best.toEndPair.flip hit
  have low : e i < e (i+1)-(b-a) := by
    rcases lt_trichotomy (e i) (e (i+1)-(b-a)) with l|eq|gt
    · exact l
    · have := h.best.apart _ _ (h.step i).start cp.fromA
      have := h.best.left.pos
      have := h.best.right.pos
      omega
    have := cp.first _ gt (h.step i).start
    have := (h.step i).later
    omega
  obtain ⟨j,z,l,eq,le,v⟩ := h.locate cp low
  have same := h.strict.injective eq
  have jj : j = i := by omega
  subst j
  unfold counts
  rw [tour_tally v,depth_le h.best.toBestPair f v.back]
  omega
lemma anchor_level (f : LiveSpan w C A a b) (i : ℕ) :
    (piece C a b).ends w (e (i+1)) ↔ depth w C a b ≤ counts w C e i := by
  refine ⟨h.anchor_present f,?_⟩
  intro le
  obtain ⟨z,v⟩ := h.positive ((depth_pos f).trans_le le)
  unfold counts at le
  rw [tour_tally v,depth_le h.best.toBestPair f v.back] at le
  exact h.best.toBestPair.flip.chain f v.back le

theorem high_mark (pos : 0 < k) (le : k ≤ cap w C S) :
    ∃ D, HighMark w A C D e k := by
  obtain ⟨i,_,eq⟩ := h.realize pos le 0
  obtain ⟨t,v⟩ := h.positive (i := i) (by omega)
  have f := v.back
  have clean := f.1.clean h.best.toEndPair.flip
  have size := f.1.room h.best.toEndPair.flip
  refine ⟨piece C t (e (i+1)),f.2,clean.hardEnd h.best.left,?_,f.1.hit,clean,?_⟩
  · change A.len+C.len ≤ e (i+1)-t+C.len
    omega
  intro j
  unfold counts at eq
  rw [tour_tally v] at eq
  rw [← eq]
  exact h.anchor_level f j
lemma short_return (u : counts w C e i < counts w C e j) :
    e (i+1)-e i < e (j+1)-e j := by
  have bound : spanLabel e i < spanLabel e j := by
    rcases Nat.eq_zero_or_pos (counts w C e i) with zero|pos
    · exact h.self_short zero (by omega)
    exact lt_of_not_ge fun ge => (not_le_of_gt u) ((h.label_le (by omega) pos).mp ge)
  have := (h.step i).later
  have := (h.step j).later
  unfold spanLabel at bound
  omega
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d f g i j x y z t p : ℤ}
lemma stepped (u : SameReturn w a b c d) (eq : c = a+p)
    (lo : a ≤ i) (hi : i < b) : w i = w (i+p) := by
  have cp := u.2 (i-a) (by omega) (by omega)
  rwa [show a+(i-a) = i by omega,show c+(i-a) = i+p by omega] at cp
namespace Both
variable (h : Both w A C R S B M L)
include h
lemma ordered_tail (u : Tour w A C a b x) (v : Tour w A C c d y)
    (late : L ≤ a) (later : L ≤ c) (le : b-x ≥ d-y) :
    Tail w w b d (d-y+C.len+1) := by
  have cp := h.best.toBestPair.flip.chain v.back u.back le
  have hit := v.back.1.transfer h.best.toEndPair.flip cp
  have low := u.out.later
  have high := v.out.later
  intro k lo hi
  by_cases more : -(d-y+C.len) ≤ k
  · exact cp.flip _ more hi
  rw [show b+k = b-(d-y)-C.len-1 by omega,show d+k = y-C.len-1 by omega,
    h.flip.prior hit.fromA (by omega),h.flip.prior v.out.hit (by omega)]

theorem ordered (u : Tour w A C a b x) (v : Tour w A C c d y)
    (r : Tour w A C f g z) (exit_ : Direct w A C i t)
    (early : L ≤ a) (_left : b ≤ c) (middle : d ≤ f) (_right : g ≤ i)
    (ge : tally w C c d ≤ tally w C a b) (same : tally w C c d = tally w C f g)
    (gap : SameReturn w b c d f) (end_ : SameReturn w d f g i) : False := by
  have ub := u.back.1.later
  have ux := u.out.later
  have vc := v.out.later
  have vd := v.back.1.later
  have rz := r.out.later
  have rg := r.back.1.later
  have xy := u.out.unique h.best.toBestPair v.out
  have yz := v.out.unique h.best.toBestPair r.out
  have zt := r.out.unique h.best.toBestPair exit_
  have l := gap.1
  have m := end_.1
  have vr := same_tour h.best.toBestPair.flip v r same
  have len := vr.1
  have order := (tour_order h.best.toBestPair v u).mp ge
  have head := h.ordered_tail u v early (by omega) (by omega)
  let lag := z-f-C.len-1
  have lagEq : lag = z-f-C.len-1 := rfl
  have body (k : ℤ) (lo : b ≤ k) (hi : k < f) : w k = w (k+(f-c)) := by
    rcases lt_or_ge k c with lt|lc
    · exact stepped gap (by omega) lo lt
    rcases lt_or_ge k d with lt|ld
    · exact stepped vr (by omega) lc lt
    exact stepped end_ (by omega) ld hi
  have pc := h.best.right.pos
  have cube := buildCube (w := w) (a := b) (b := d) (c := f) (d := i)
    (p := f-c) (s := lag) (by omega) (by omega) (by omega) body
    (head.sub (by omega))
    ((direct_same h.best.toBestPair r.out exit_).2.sub (by omega))
  have bound := v.back.1.short h.actual.toHistory h.best.toEndPair.flip h.best.oftenC
  have := h.actual.bp
  have := h.base
  have room := exit_.toChange.toUntilEnd.room h.best.toEndPair
  have force := h.actual.force _ _ (by omega) (by omega) cube
  have before := h.flip.prior exit_.hit (by omega)
  rw [show i+lag = t-C.len-1 by omega,before] at force
  omega
end Both
end Alternating

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d f g t u v x y : ℤ}
  {i j k l z : ℕ} {xs : List ℕ}
lemma BlockRun.after_switch (p : BlockRun w C A a b i)
    (q : BlockRun w C A c d i) (best : BestPair w A C)
    (first_ : Direct w A C a x) (second : Direct w A C c y) :
    SameReturn w x b y d := by
  have cp := p.literal best.flip q
  have eq := cp.1
  have same := first_.unique best second
  have := first_.later
  refine ⟨by omega,?_⟩
  intro k l r
  have e := cp.2 (x-a+k) (by omega) (by omega)
  rwa [show a+(x-a+k) = x+k by omega,show c+(x-a+k) = y+k by omega] at e
lemma BlockRun.leg (p : BlockRun w C A a b i) (first_ : Direct w A C a x) : x ≤ b := by
  obtain ⟨_,_,v,r,_⟩ := p
  have := v.out.toNextEnd.unique first_.toNextEnd
  have := tour_inside v r
  omega

theorem six_ban (h : Both w A C R S B M L)
    (r0 : BlockRun w A C a b i) (s0 : BlockRun w C A b c j)
    (r1 : BlockRun w A C c d k) (s1 : BlockRun w C A d f j)
    (r2 : BlockRun w A C f g k) (s2 : BlockRun w C A g t j)
    (late : L ≤ a) (le : k ≤ i) : False := by
  obtain ⟨_,_,v0,e0,eq0⟩ := r0
  obtain ⟨_,_,v1,e1,eq1⟩ := r1
  obtain ⟨_,_,v2,e2,eq2⟩ := r2
  obtain ⟨_,o⟩ := s2.right
  exact h.flip.ordered v0 v1 v2 o late (s0.leg e0) (s1.leg e1) (s2.leg e2)
    (by omega) (eq1.trans eq2.symm) (s0.after_switch s1 h.best.toBestPair e0 e1)
    (s1.after_switch s2 h.best.toBestPair e1 e2)
lemma SeenRuns.six (p : SeenRuns w C A (j::k::j::k::j::i::xs))
    (h : Both w A C R S B M L) (le : k ≤ i) : False := by
  obtain ⟨t,late,g,⟨f,⟨d,⟨c,⟨b,⟨a,_,r0⟩,s0⟩,r1⟩,s1⟩,r2⟩,s2⟩ := p (L+12*B)
  have := r0.span h
  have := r1.span h
  have := r2.span h
  have := s0.span h.flip
  have := s1.span h.flip
  have := s2.span h.flip
  exact six_ban h r0 s0 r1 s1 r2 s2 (by omega) le
lemma BlockRun.sharp (r : BlockRun w A C a b i) (q : BlockRun w A C c d j)
    (h : Both w A C R S B M L) (lt : i < j) (cp : Tail w w b d t) :
    t < b-a+C.len ∧ t < d-c := by
  obtain ⟨x,y,v,s,eq⟩ := r
  obtain ⟨z,u,p,f,same⟩ := q
  have ne : y-a < u-c := by
    apply lt_of_not_ge
    intro ge
    have := (tour_order h.best.toBestPair.flip p v).mpr ge
    omega
  have len := s.unique h.best.toBestPair f
  have base := (direct_same h.best.toBestPair s f).2.tail
  rw [show b+(y-b) = y by omega,show d+(y-b) = u by omega] at base
  have := h.flip.sharp v p ne (putTail base cp len le_rfl)
  have := p.out.toChange.toUntilEnd.room h.best.toEndPair.flip
  omega
lemma BlockRun.not_same (r : BlockRun w A C a b i) (q : BlockRun w A C c d j)
    (h : Both w A C R S B M L) (ne : i ≠ j) (cp : Tail w w b d t) :
    t < d-c+C.len := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · have := (r.sharp q h lt cp).2
    have := h.best.right.pos
    omega
  exact (q.sharp r h gt cp.flip).1
end Projection
end F1Rows
end

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L a b c d x y z t l p s f : ℤ} {e : ℕ → ℤ} {i j q r n : ℕ}
lemma moveEnd (cp : Block w w a x s) (hit : C.ends w t)
    (lo : a ≤ t-C.len) (hi : t ≤ a+s) : C.ends w (x+(t-a)) := by
  intro k lk hk
  rw [hit _ lk hk,show t+k = a+(t-a+k) by omega,show x+(t-a)+k = x+(t-a+k) by omega]
  exact cp _ (by omega) (by omega)
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d x y t s : ℤ}
  {e : ℕ → ℤ} {price Q : Seq} {i j n H J Y : ℕ}
lemma copy_count (g : EndPair w A C) (p : ReturnTo w A a b)
    (last : Direct w C A t b) (cp : Block w w a x s)
    (low : t-C.len ≤ a+s) (hi : x+s < y) :
    tally w C a b ≤ tally w C x y + 1 := by
  let F (k : ℕ) : ℕ := if b-k = t then 0 else (y-(x+(b-k-a))).toNat
  have move (k : ℕ) (hk : k ∈ spots w C a b) (ne : b-k ≠ t) :
      b-k ≤ t-C.len ∧ a ≤ b-k-C.len ∧ C.ends w (x+(b-k-a)) := by
    obtain ⟨lo,hit⟩ := spot.mp hk
    have start := g.apart _ _ p.start hit
    have stop := g.apart _ _ p.hit hit
    have := g.left.pos
    have := g.right.pos
    have lt : b-k < t := by
      by_contra! bad
      exact last.empty _ (by omega) (by omega) hit
    have := g.right.distance hit last.fromA lt
    exact ⟨by omega,by omega,moveEnd cp hit (by omega) (by omega)⟩
  have eval (k : ℕ) (hk : k ∈ spots w C a b) (ne : b-k ≠ t) :
      (F k : ℤ) = y-(x+(b-k-a)) ∧ 0 < F k := by
    have := (move k hk ne).1
    unfold F
    rw [ite_eq_right ne]
    omega
  unfold tally
  refine le_trans (b := (insert 0 (spots w C x y)).card) ?_ (Finset.card_insert_le _ _)
  apply Finset.card_le_card_of_injOn F
  · intro k hk
    change F k ∈ insert 0 (spots w C x y)
    rw [Finset.mem_insert]
    by_cases eq : b-k = t
    · exact Or.inl (ite_eq_left eq)
    right
    have := (spot.mp hk).1
    have tag := (eval k hk eq).1
    rw [spot,show y-↑(F k) = x+(b-k-a) by omega]
    exact ⟨by omega,(move k hk eq).2.2⟩
  intro k hk j hj same
  by_cases u : b-k = t
  · have fk : F k = 0 := ite_eq_left u
    by_cases v : b-j = t
    · omega
    have := (eval j hj v).2
    omega
  have ek := eval k hk u
  by_cases v : b-j = t
  · have fj : F j = 0 := ite_eq_left v
    omega
  have ej := eval j hj v
  omega
end Alternating

section
namespace F1Rows
open Alternating F3Trace
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p d s t u : ℤ}
  {i j k l : ℕ} {xs : List ℕ}
namespace Turn
section
variable (v : Turn w A C L B xs i j k a b x f y d p s u)
include v
lemma restored (h : Both w A C R S B M L) :
    Restored w (a-2*p) (a-p) (p-s) := by
  have := h.base
  have := h.actual.bp
  have := v.late
  have := v.pay.raw.inside
  have := v.pay.raw.fork.nn
  have raw := v.pay.raw.endpoint.least.1
  have low := v.pay.raw.fork.low
  rw [show p-s = a-2*p-(a+s-3*p) by omega]
  exact restoreBefore (t := a+s-3*p) h.actual (by omega)
    (p := p) (by rwa [sub_add_cancel])
    (by rwa [show a+s-3*p+2*p = a-p+s by omega])
    (by omega) (by omega) (Or.inl (by omega))
lemma after_end (h : Both w A C R S B M L) (reach : u ≤ a-p+s) : i < k := by
  have := v.late
  have := v.pay.raw.inside
  have := v.pay.raw.fork.nn
  have := v.pay.raw.fork.bound
  obtain ⟨r,_,last⟩ := v.pay.now.endLeg h.ready.flip (by omega)
  obtain ⟨prior,eq⟩ := v.via h.best.toEndPair
  have hit := moveEnd v.pay.raw.fork.common.flip prior.fromA
    (by have := v.first.room h.best.toEndPair; omega) reach
  have len := last.unique h.best.toBestPair prior
  have end_ : a+(u-(a-p)) ≤ r :=
    le_of_not_gt fun gt => last.empty _ gt (by omega) hit
  have le := (tour_order h.best.toBestPair.flip v.pay.prior v.pay.now).mpr
    (by omega)
  have := (v.departure h.best.toEndPair).ne h.best.toBestPair
  have := v.current
  omega
lemma adjacent (h : Both w A C R S B M L) (reach : u-A.len ≤ a-p+s) : i ≤ k+1 := by
  obtain ⟨prior,eq⟩ := v.via h.best.toEndPair
  have le := copy_count h.best.toEndPair.flip v.pay.raw.copied prior
    v.pay.raw.fork.common.flip reach v.pay.raw.fork.bound
  rwa [eq,v.current] at le
end
variable (v : Turn w A C L B (j::i::l::xs) i j k a b x f y d p s u)
include v
lemma source (h : Both w A C R S B M L) (mid : 2 ≤ j) :
    ∃ t, Past w A C xs t ∧ BlockRun w C A t (a-2*p) l := by
  obtain ⟨c,⟨b,⟨t,earlier,old⟩,r⟩,q⟩ := v.past
  obtain ⟨r',q'⟩ := v.twice h mid
  rw [(q.same_end q' h.best.toEndPair.flip).1] at r
  rw [(r.same_end r' h.best.toEndPair).1] at old
  exact ⟨_,earlier,old⟩
lemma shorter (h : Both w A C R S B M L) (mid : 2 ≤ j) (lt : l < j) :
    u < a-p+s ∧ i < k := by
  obtain ⟨_,_,old⟩ := v.source h mid
  have := (old.sharp (v.replay_last h) h.flip lt (v.restored h).copy).2
  exact ⟨by omega,v.after_end h (by omega)⟩
lemma different (h : Both w A C R S B M L) (mid : 2 ≤ j) (ne : l ≠ j) :
    u-A.len < a-p+s ∧ i ≤ k+1 := by
  obtain ⟨_,_,old⟩ := v.source h mid
  have := old.not_same (v.replay_last h) h.flip ne (v.restored h).copy
  exact ⟨by omega,v.adjacent h (by omega)⟩
end Turn
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d e f u t x y s : ℤ}
  {i j k z : ℕ}
lemma BlockRun.longtail (p : BlockRun w A C a b i) (q : BlockRun w A C c d j)
    (h : Both w A C R S B M L) (lo : L ≤ a) (hi : L ≤ c) (le : i ≤ j)
    (first_ : Direct w C A a x) :
    Tail w w b d (b-x+A.len+1) ∧ w (b-(b-x+A.len+1)) = 2 := by
  obtain ⟨x',y,v,r,eq⟩ := p
  obtain ⟨z,u,m,g,same⟩ := q
  have ex := v.out.toNextEnd.unique first_.toNextEnd
  have len := r.unique h.best.toBestPair g
  have cmp := v.out.unique h.best.toBestPair.flip m.out
  have := (tour_order h.best.toBestPair.flip v m).mp (by omega)
  have cp := (h.flip.ordered_tail m v hi lo (by omega)).flip.back
    (k := y-b) (by have := r.later; omega)
  rw [show y-(y-b) = b by omega,show u-(y-b) = d by omega,
    show y-x'+A.len+1-(y-b) = b-x+A.len+1 by omega] at cp
  have := first_.later
  exact ⟨cp,by rw [show b-(b-x+A.len+1) = x-A.len-1 by omega]; exact h.prior first_.hit (by omega)⟩
lemma BlockRun.miss (p : BlockRun w A C a b i) (q : BlockRun w A C c d j)
    (h : Both w A C R S B M L) (lt : i < j)
    (first_ : Direct w C A c x) (cp : Tail w w b d t) : t < d-x+A.len := by
  obtain ⟨_,y,v,r,eq⟩ := p
  obtain ⟨z,u,m,g,same⟩ := q
  have ex := m.out.toNextEnd.unique first_.toNextEnd
  have len := r.unique h.best.toBestPair g
  have ne : y-a < u-c := by
    apply lt_of_not_ge
    intro ge
    have := (tour_order h.best.toBestPair.flip m v).mpr ge
    omega
  have base := (direct_same h.best.toBestPair r g).2.tail
  rw [show b+(y-b) = y by omega,show d+(y-b) = u by omega] at base
  have := h.flip.sharp v m ne (putTail base cp len le_rfl)
  omega
def Remnant (w : Line) (A C : Marker) (i z : ℕ) (d : ℤ) : Prop :=
  ∃ a b t u x, BlockRun w A C a b i ∧ BlockRun w A C t u z ∧ Direct w C A a x ∧
    b-x+A.len+1 ≤ d ∧ Tail w w b u d
def SplitLeft (w : Line) (A C : Marker) (z k : ℕ) (d : ℤ) : Prop :=
  ∃ a b s, BlockRun w A C a b z ∧ Higher w A C k z s ∧ d = b-a-s
lemma SplitLeft.unique (p : SplitLeft w A C z k d) (q : SplitLeft w A C z k e)
    (g : BestPair w A C) : d = e := by
  obtain ⟨_,_,_,u,r,_⟩ := p
  obtain ⟨_,_,_,v,s,_⟩ := q
  have := (u.literal g v).1
  have := r.unique s g
  omega
lemma Remnant.full (p : Remnant w A C i z d) : A.len+1 ≤ d := by
  obtain ⟨_,_,_,_,_,r,_,f,_,_⟩ := p
  have := r.leg f
  omega
lemma Remnant.smaller (p : Remnant w A C i z d) (q : Remnant w A C j z d)
    (h : Both w A C R S B M L) (lt : i < j) (le : j ≤ z) : False := by
  obtain ⟨a,b,c,u,x,l,r,_,_,cp⟩ := p
  obtain ⟨e,f,g,t,y,m,n,o,_,eq⟩ := q
  have := (l.sharp r h (lt.trans_le le) cp).2
  obtain ⟨same,word⟩ := r.literal h.best.toBestPair n
  have base := word.tail
  rw [show c+(u-c) = u by omega,show g+(u-c) = t by omega] at base
  have := l.miss m h lt o ((cp.trans (base.sub (by omega))).trans eq.flip)
  omega
lemma Remnant.unique (p : Remnant w A C i z d) (q : Remnant w A C j z e)
    (h : Both w A C R S B M L) (le : i ≤ z) (hi : j ≤ z)
    (a : SplitLeft w A C z k d) (b : SplitLeft w A C z k e) : i = j := by
  have eq := a.unique b h.best.toBestPair
  subst e
  rcases lt_trichotomy i j with lt|same|gt
  · exact (p.smaller q h lt hi).elim
  · exact same
  exact (q.smaller p h gt le).elim
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p d s t u : ℤ}
  {i j k l z : ℕ} {xs : List ℕ}
lemma LeastAfter.late_turn (p0 : LeastAfter w A C (Past w C A (j::i::xs)) k)
    (h : Both w A C R S B M L) (best : Preferred w A C (cap w A R) z)
    (ne : k ≠ z) (short : ShortOnly (j::i::xs)) :
    ∃ a b x f y d p s u, Turn w A C L B xs i j k a b x f y d p s u ∧
      L + 4*B < a+s-3*p := by
  obtain ⟨a,b,x,f,y,d,p,s,⟨u,⟨t,earlier,r⟩,q⟩,_,pay,late,lab,miss⟩ :=
    p0.depart h best ne (L+4*B)
  have start : L < a+s-3*p := by omega
  have eq := pay.local_pair h start r q earlier miss short
  subst t
  exact ⟨a,b,x,f,y,d,p,s,u,⟨pay,start,r,q,earlier,lab⟩,by omega⟩
lemma Turn.split (v : Turn w A C L B xs i j k a b x f y d p s u)
    (g : EndPair w A C) : SplitLeft w A C i k (u-(a-p)-s) :=
  ⟨_,_,_,v.first,v.departure g,rfl⟩
lemma Turn.fragment (v : Turn w A C L B (j::i::j::l::xs) i j k a b x f y d p s u)
    (h : Both w A C R S B M L) (mid : 2 ≤ j) (le : l ≤ i)
    (late : L + 4*B < a+s-3*p) : Remnant w A C l i (u-(a-p)-s) := by
  obtain ⟨o,⟨e,_,old⟩,last0⟩ := v.source h mid
  obtain ⟨prior,last1⟩ := v.twice h mid
  obtain ⟨t,r⟩ := old.left
  have := v.pay.raw.inside
  have := last0.span h.flip
  have := old.span h
  have := h.actual.bp
  obtain ⟨cp,low⟩ := old.longtail prior h (by omega) (by omega) le r
  obtain ⟨same,word⟩ := last0.literal h.best.toBestPair.flip last1
  have tail := word.tail
  rw [show o+(a-2*p-o) = a-2*p by omega,
    show u-p+(a-2*p-o) = a-p by omega] at tail
  have := old.leg r
  have := h.best.left.pos
  have hit := (cp.letter (by omega) le_rfl).symm.trans low
  have bound := (v.restored h).le (putTail tail cp same le_rfl)
    (by rw [show a-p-(a-2*p-o+(o-t+A.len+1)) = u-p-(o-t+A.len+1) by omega]; exact hit)
  refine ⟨_,_,_,_,_,old,prior,r,by omega,?_⟩
  have := last0.lt
  have back := (v.restored h).copy.back (k := a-2*p-o) (by omega)
  rwa [show a-2*p-(a-2*p-o) = o by omega,show a-p-(a-2*p-o) = u-p by omega,
    show p-s-(a-2*p-o) = u-(a-p)-s by omega] at back
lemma disjoint_split (p : SplitLeft w A C i k d) (q : SplitLeft w A C i k t)
    (g : BestPair w A C) (small : d < A.len) (big : A.len+1 ≤ t) : False := by
  have := p.unique q g
  omega
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {x : ℕ → Bool}
  {e : ℕ → ℤ} {B M L N : ℤ} {i j k a b z : ℕ}
lemma predecessor (h : Both w A C R S B M L) (pos : 0 < i) (le : i ≤ cap w A R) :
    ∃ j, Twins w C A j i := by
  obtain ⟨n,fixed⟩ := stable_choices (fun j => Past2 w C A j i) (cap w C S)
  obtain ⟨e,r,_⟩ := initial_stream h
  obtain ⟨t,u,lo,p⟩ := run_exists h pos le (max n (e 0+1))
  obtain ⟨x,s⟩ := p.left
  obtain ⟨j,y,_,_,_,q⟩ := r.locate s.toChange.toUntilEnd (N := 0) (by omega)
  have v : BlockRun w C A (e j) t (Alternating.tally w C (e j) x) :=
    ⟨y,x,q,s,rfl⟩
  have := p.lt
  exact ⟨_,twins_of_freq h.flip (fixed _ (v.bound h.flip) u (by omega)
    ⟨t,⟨e j,trivial,v⟩,p⟩)⟩
lemma follows (h : Both w A C R S B M L) (best : Preferred w C A (cap w C S) z)
    (big : 2 ≤ i) (le : i ≤ cap w A R) : Twins w A C i z := by
  obtain ⟨j,q⟩ := predecessor h (by omega : 0 < i) le
  exact (q.extend h.flip best big).last
lemma follows_two (h : Both w A C R S B M L) (best : Preferred w C A (cap w C S) z)
    (two : cap w C S = 2) (pos : 0 < i) (le : i ≤ cap w A R)
    (high : 2 ≤ z) : Twins w A C i z := by
  obtain ⟨j,q⟩ := predecessor h pos le
  obtain ⟨k,r⟩ := continue_run h.flip (P := More w C A Anywhere j) (j := i) q.frequent
  have eq : k = z := by
    rcases LeastAfter.pair (i := j) (j := i) r h.flip best with same|gt
    · exact same
    have := r.often.sizes h.flip
    have := q.sizes h.flip
    have := best.le
    omega
  subst k
  exact (three_of_can h.flip r.often).last
lemma inverse_crown (h : Layout w A C R S B M L e x) :
    OftenBits x (inv (crown (cap w C S))) (cap w C S) := by
  intro n
  obtain ⟨k,lo,s⟩ := h.reverse.maximum n
  refine ⟨k,lo,?_⟩
  intro j le
  have f := congrArg Bool.not (s _ le)
  simpa [inv] using f
lemma meet_top (h : Layout w A C R S B M L e x)
    (p : MatchBits x (a+1) (crown (cap w A R)) (cap w A R))
    (q : MatchBits (inv x) (b+1) (crown (cap w C S)) (cap w C S))
    (lo : a ≤ b) (hi : b+1 ≤ a+1+cap w A R) : b = a+cap w A R := by
  have zero := h.cap_two
  have bit := inv_false.mp (q.head (k := b+1) le_rfl (by omega))
  by_contra ne
  rw [p.head (by omega) (by omega)] at bit
  contradiction
lemma inv_rigid (h : Rigid x k) : Rigid (inv x) k := by
  have eq (a b : ℕ) (e : inv x a = inv x b) : x a = x b := by
    simpa [inv] using congrArg Bool.not e
  exact ⟨fun e => h.mixed (eq _ _ e),
    fun i l cp => h.border i l (fun j r => eq _ _ (cp j r)),
    fun i l a cp => h.square i l a (fun j r => eq _ _ (cp j r))⟩

theorem adjacent (h : Both w A C R S B M L) :
    Twins w A C (cap w A R) (cap w C S) ∨ Twins w C A (cap w C S) (cap w A R) := by
  obtain ⟨e,x,s⟩ := layout h
  by_contra! bad
  obtain ⟨n,none⟩ := not_forall.mp bad.1
  obtain ⟨m,none'⟩ := not_forall.mp bad.2
  obtain ⟨z,late⟩ := s.beyond (max n m)
  have ha := h.flip.cap_two
  have hc := h.cap_two
  obtain ⟨a,b,la,lb,p,q,ab,ba⟩ := s.meet h.best h.actual s.maximum (inverse_crown s)
    (crown_rigid (by omega)) (inv_rigid (crown_rigid (by omega))) (z+1)
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have r : MatchBits (inv x) (b+1) (crown (cap w C S)) (cap w C S) := by
        intro j le
        simpa [inv] using congrArg Bool.not (q j le)
      have pc := s.read (s.full p)
      have rc := s.reverse.read (s.reverse.full r)
      rcases le_total a b with le|le
      · have eq := meet_top s p r le ba
        subst b
        exact none ⟨_,_,_,(le_max_left _ _).trans (late.trans
          (s.strict.monotone (show z ≤ a by omega))),pc,rc⟩
      have eq := meet_top s.reverse r (by rw [inv_inv]; exact p) le ab
      subst a
      exact none' ⟨_,_,_,(le_max_right _ _).trans (late.trans
        (s.strict.monotone (show z ≤ b by omega))),rc,pc⟩
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L N a b c d t : ℤ}
  {i j k z v m : ℕ}
def Single (w : Line) (A C : Marker) (t : ℤ) : Prop :=
  (∃ u, BlockRun w A C t u 1) ∨ (∃ u, BlockRun w C A t u 1)
def Down (w : Line) (A C : Marker) (N : ℤ) : Prop :=
  ∃ a b c d i j, N ≤ a ∧ 2 ≤ i ∧ 2 ≤ j ∧
    BlockRun w A C a b i ∧ BlockRun w C A b c j ∧ BlockRun w A C c d 1
def Landing (w : Line) (A C : Marker) (m : ℕ) : Prop :=
  ∃ j, 2 ≤ j ∧ Three w A C m j 1
lemma next_single (h : Both w A C R S B M L) (p : BlockRun w C A b c j)
    (q : BlockRun w A C c d k) (extra : 2 ≤ k) (s : Single w A C t)
    (lo : c ≤ t) : d ≤ t := by
  by_contra! early
  rcases s with ⟨u,r⟩|⟨u,r⟩
  · rcases lo.eq_or_lt with eq|lt
    · subst t
      have := (q.unique r).2
      omega
    have hit := r.begins
    obtain ⟨x,y,v,f,_⟩ := q
    have := (v.step h.best.toEndPair.flip).first _ lt hit
    have := f.later
    omega
  obtain ⟨_,v⟩ := r.left
  have := p.before_next q h.best.toEndPair.flip v early
  have := p.lt
  omega
lemma reach (h : Both w A C R S B M L) (p : BlockRun w A C a b i)
    (q : BlockRun w C A b c j) (large : 2 ≤ i) (big : 2 ≤ j)
    (late : L ≤ a) (start : N ≤ a) (s : Single w A C t)
    (lo : c ≤ t) (n : ℕ) (size : t-c < (n:ℤ)) :
    Down w A C N ∨ Down w C A N := by
  induction n generalizing A C R S a b c i j with
  | zero => omega
  | succ n ih =>
    have := p.lt
    have := q.lt
    obtain ⟨d,k,r⟩ := q.next h.flip (by omega)
    have := r.pos
    by_cases one : k = 1
    · subst k
      exact Or.inl ⟨a,b,c,d,i,j,start,large,big,p,q,r⟩
    have small := next_single h q r (by omega) s lo
    have := r.lt
    exact (ih h.flip q r big (by omega) (by omega) (by omega) (Or.symm s)
      small (by omega)).symm
lemma down_late (h : Both w A C R S B M L) (p : Twins w A C i j)
    (large : 2 ≤ i) (big : 2 ≤ j) (N : ℤ) : Down w A C N ∨ Down w C A N := by
  obtain ⟨a,b,c,l,u,v⟩ := p (max L N)
  obtain ⟨t,x,lo,r⟩ := run_exists h (i := 1) (by omega) (by have := h.flip.cap_two; omega) c
  exact reach h u v large big (by omega) (by omega) (Or.inl ⟨x,r⟩) lo
    ((t-c).toNat+1) (by omega)
lemma down_antitone (p : Down w A C a) (l : b ≤ a) : Down w A C b := by
  obtain ⟨x,y,u,v,k,r,e,f⟩ := p
  exact ⟨x,y,u,v,k,r,l.trans e,f⟩
lemma landing_of_down (h : Both w A C R S B M L) (p : ∀ N, Down w A C N) :
    Landing w A C (cap w A R) := by
  let P (i j : ℕ) (a : ℤ) := ∃ b c d, 2 ≤ i ∧ 2 ≤ j ∧
    BlockRun w A C a b i ∧ BlockRun w C A b c j ∧ BlockRun w A C c d 1
  obtain ⟨N,warm⟩ := stable_choices (fun i a => ∃ j, P i j a) (cap w A R)
  obtain ⟨a,b,c,d,i,j,l,r,s,x,y,z⟩ := p N
  have many := warm i (x.bound h) a l ⟨j,b,c,d,r,s,x,y,z⟩
  obtain ⟨n,steady⟩ := stable_choices (P i) (cap w C S)
  obtain ⟨e,f,k,u,v,t,_,mid,p',q,r'⟩ := many n
  have live := steady k (q.bound h.flip) e f ⟨u,v,t,r,mid,p',q,r'⟩
  have triple : Three w A C i k 1 := by
    intro K
    obtain ⟨a',late,b',c',d',_,_,first_,second,third⟩ := live K
    exact ⟨a',b',c',d',late,first_,second,third⟩
  exact ⟨k,mid,triple.promote h (by omega) mid⟩

theorem landing (h : Both w A C R S B M L) :
    Landing w A C (cap w A R) ∨ Landing w C A (cap w C S) := by
  have both (N : ℤ) : Down w A C N ∨ Down w C A N := by
    rcases adjacent h with p|p
    · exact down_late h p h.flip.cap_two h.cap_two N
    exact (down_late h.flip p h.cap_two h.flip.cap_two N).symm
  by_cases first_ : ∀ N, Down w A C N
  · exact Or.inl (landing_of_down h first_)
  obtain ⟨n,none⟩ := not_forall.mp first_
  apply Or.inr
  apply landing_of_down h.flip
  intro N
  rcases both (max n N) with l|r
  · exact (none (down_antitone l (by omega))).elim
  exact down_antitone r (by omega)

theorem Landing.extreme (p : Landing w A C (cap w A R))
    (h : Both w A C R S B M L) (best : Preferred w A C (cap w A R) z) :
    z = 1 ∨ z = cap w A R := by
  obtain ⟨j,big,v⟩ := p
  rcases best.le.eq_or_lt with eq|lt
  · exact Or.inr eq
  have q := v.first.extend h best big
  exact Or.inl (q.unique_descent v h lt big (by have := h.flip.cap_two; omega) big).2

theorem no_both_interior (h : Both w A C R S B M L)
    (p : Preferred w A C (cap w A R) z) (q : Preferred w C A (cap w C S) v)
    (zp : 2 ≤ z) (zl : z < cap w A R) (vp : 2 ≤ v) (vl : v < cap w C S) : False := by
  rcases landing h with a|b
  · have := a.extreme h p
    omega
  have := b.extreme h.flip q
  omega
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {i j k l z v : ℕ}

structure Peel (w : Line) (A C : Marker) (i v z k : ℕ) : Prop where
  different : k ≠ z
  seen : SeenRuns w A C [k,v,z,v,z,v,i]
  fragment : ∃ d, SplitLeft w A C z k d ∧ Remnant w A C i z d
lemma Peel.injective (p : Peel w A C i v z k) (q : Peel w A C j v z k)
    (h : Both w A C R S B M L) (le : i ≤ z) (hi : j ≤ z) : i = j := by
  obtain ⟨_,u,r⟩ := p.fragment
  obtain ⟨_,s,t⟩ := q.fragment
  exact r.unique t h le hi u s
lemma Peel.full (p : Peel w A C i v z k) :
    ∃ d, SplitLeft w A C z k d ∧ A.len+1 ≤ d := by
  obtain ⟨_,u,r⟩ := p.fragment
  exact ⟨_,u,r.full⟩

theorem Twins.above (p : Twins w A C i v) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (other : Preferred w C A (cap w C S) v)
    (big : 2 ≤ z) (mid : 2 ≤ v) (lt : z < i) :
    ∃ k d, SeenRuns w C A [k,z,v,z,v,i] ∧ k ≠ v ∧ v ≤ k+1 ∧
      SplitLeft w C A v k d ∧ d < C.len := by
  have five := p.first_five h best other mid lt.ne'
  obtain ⟨k,q⟩ := five.choose h.flip
  have ne : k ≠ v := by
    rintro rfl
    exact q.seen.six h lt.le
  obtain ⟨_,_,_,_,_,_,_,_,_,turn⟩ := q.turn h.flip other ne (short_five lt.ne')
  obtain ⟨lag,bound⟩ := turn.different h.flip big lt.ne'
  exact ⟨k,_,q.seen,ne,bound,turn.split h.best.toEndPair.flip,by omega⟩
lemma Twins.sixth (p : Twins w A C i v) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (other : Preferred w C A (cap w C S) v)
    (big : 2 ≤ z) (mid : 2 ≤ v) (top : v = cap w C S) (lt : i < z) :
    SeenRuns w C A [v,z,v,z,v,i] := by
  have five := p.first_five h best other mid lt.ne
  obtain ⟨k,q⟩ := five.choose h.flip
  by_cases ne : k = v
  · subst k
    exact q.seen
  obtain ⟨_,_,_,_,_,_,_,_,_,turn⟩ := q.turn h.flip other ne (short_five lt.ne)
  have := (turn.shorter h.flip big lt).2
  have := q.seen.head h.flip
  omega

theorem Twins.below (p : Twins w A C i v) (h : Both w A C R S B M L)
    (best : Preferred w A C (cap w A R) z) (other : Preferred w C A (cap w C S) v)
    (big : 2 ≤ z) (mid : 2 ≤ v) (top : v = cap w C S) (lt : i < z) :
    ∃ k, Peel w A C i v z k := by
  have six := p.sixth h best other big mid top lt
  obtain ⟨k,q⟩ := six.choose h
  have ne : k ≠ z := by
    rintro rfl
    exact q.seen.six h.flip le_rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,turn,late⟩ := q.late_turn h best ne (short_six lt.ne v)
  exact ⟨k,ne,q.seen,_,turn.split h.best.toEndPair,turn.fragment h mid lt.le late⟩
end Projection
end F1Rows
end


end OMA.CurlingR3H2R1H1
