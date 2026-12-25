import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3540651
import Conjectures.ArxivProblems.CurlingTermination.Part353904
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354065, Apache-2.0. -/
namespace OMA.CurlingR3H2R1H1
section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ}
  {i j k l : ℕ}
abbrev TopChoice (w : Line) (A C : Marker) (R : Row) :=
  Preferred w A C (cap w A R) (cap w A R)
lemma Peel.descent (p : Peel w A C i (cap w C S) (cap w A R) k)
    (h : Both w A C R S B M L) :
    Three w A C (cap w A R) (cap w C S) k ∧ k < cap w A R := by
  have := p.seen.head h
  have := p.different
  exact ⟨p.seen.triple h,by omega⟩
lemma Peel.answers (p : Peel w A C i (cap w C S) (cap w A R) k)
    (q : Peel w A C j (cap w C S) (cap w A R) l)
    (h : Both w A C R S B M L) (le : i ≤ cap w A R) (hi : j ≤ cap w A R) : i = j := by
  obtain ⟨x,a⟩ := p.descent h
  obtain ⟨y,b⟩ := q.descent h
  have := (x.unique_descent y h a h.cap_two b h.cap_two).2
  subst l
  exact p.injective q h le hi
section
variable (h : Both w A C R S B M L)
    (p : TopChoice w A C R) (q : TopChoice w C A S)
include h p q
lemma top_answer (r : Twins w A C i (cap w C S)) (lt : i < cap w A R) :
    ∃ k, Peel w A C i (cap w C S) (cap w A R) k :=
  r.below h p q h.flip.cap_two h.cap_two rfl lt
lemma cap_two_of_one (r : Twins w A C 1 (cap w C S)) : cap w A R = 2 := by
  have := h.flip.cap_two
  by_contra ne
  obtain ⟨_,a⟩ := top_answer h p q r (by omega)
  obtain ⟨_,b⟩ := top_answer h p q (follows h q (i := 2) le_rfl (by omega)) (by omega)
  have := a.answers b h (by omega) (by omega)
  omega
lemma cap_two_of_landing (a : Landing w A C (cap w A R)) : cap w A R = 2 := by
  have := h.flip.cap_two
  by_contra ne
  obtain ⟨_,big,r⟩ := a
  obtain ⟨k,b⟩ := top_answer h p q (follows h q (i := 2) le_rfl (by omega)) (by omega)
  obtain ⟨s,lt⟩ := b.descent h
  have eq := (s.unique_descent r h lt h.cap_two (by omega) big).2
  subst k
  exact ne (cap_two_of_one h p q (s.last.extend_top h.flip q).last)

theorem both_caps : cap w A R = 2 ∧ cap w C S = 2 := by
  have := h.flip.cap_two
  have := h.cap_two
  rcases landing h with a|b
  · have eq := cap_two_of_landing h p q a
    exact ⟨eq,cap_two_of_one h.flip q p
      (follows_two h.flip p eq (by omega) (by omega) h.flip.cap_two)⟩
  have eq := cap_two_of_landing h.flip q p b
  exact ⟨cap_two_of_one h p q (follows_two h q eq (by omega) (by omega) h.cap_two),eq⟩

theorem singleton_split :
    cap w A R = 2 ∧ ∃ d, SplitLeft w A C 2 1 d ∧ A.len+1 ≤ d := by
  obtain ⟨left,right⟩ := both_caps h p q
  have twin : Twins w A C 1 (cap w C S) :=
    follows_two h q right (by omega) (by omega) h.cap_two
  obtain ⟨k,s⟩ := top_answer h p q twin (by omega)
  have := s.different
  have := s.seen.head h
  have eq : k = 1 := by omega
  subst k
  have r := s.full
  rw [left] at r
  exact ⟨left,r⟩
end
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection

structure Wire (w : Line) (A C : Marker) (R : Row) (s d : ℤ) : Prop where
  two : cap w A R = 2
  level : Higher w A C 1 2 s
  room : A.len+1 ≤ d
  fixed : ∀ {a b}, BlockRun w A C a b 2 → d = b-a-s
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p s d t u : ℤ}
  {i : ℕ}
lemma wire (h : Both w A C R S B M L) (l : TopChoice w A C R) (r : TopChoice w C A S) :
    ∃ s d, Wire w A C R s d := by
  obtain ⟨two,d,⟨a,b,s,z,price,eq⟩,full⟩ := singleton_split h l r
  refine ⟨s,d,two,price,full,?_⟩
  intro c e g
  have := (z.literal h.best.toBestPair g).1
  omega
namespace Wire
variable (v : Wire w A C R s d)
include v
lemma compare (g : BestPair w A C) (single_ : BlockRun w A C a b 1)
    (double_ : BlockRun w A C t u 2) :
    0 ≤ s ∧ Block w w a t s ∧ w (t+s) = 2 := by
  obtain ⟨_,_,h,_,one⟩ := single_
  obtain ⟨_,_,q,_,two⟩ := double_
  have f := v.level.at_tours g h q one two
  exact ⟨f.nn,f.common,f.low⟩
lemma common (g : BestPair w A C) (one : BlockRun w A C a b 1)
    (other : BlockRun w A C t u 1) :
    ∃ k, 0 < k ∧ w (a+s-k) = 2 ∧ Tail w w (a+s) (t+s) k := by
  obtain ⟨x,f,p,_,lo⟩ := one
  obtain ⟨_,_,q,_,hi⟩ := other
  obtain ⟨_,_,_,_,_,_,_,r,_,eq,_⟩ := v.level
  have fork := v.level.at_tours g p r lo eq
  have := fork_after_switch g p r fork
  have := fork.bound
  have := p.out.later
  have same := (same_tour g p q (lo.trans hi.symm)).2
  refine ⟨a+s-x+1,by omega,?_,((same.sub (show s ≤ f-a by omega)).tail.sub (by omega))⟩
  rw [show a+s-(a+s-x+1) = x-1 by omega]
  exact p.out.hit.low g.left
lemma identify (h : Both w A C R S B M L)
    (q : RunPay w A C a b x f y s p t B) (one : Alternating.tally w A a b = 1) :
    t = s ∧ Alternating.tally w A (a-p) f = 2 := by
  have high := q.higher
  rw [one] at high
  have := high.ne h.best.toBestPair
  have := tour_pos q.prior
  have bound := h.flip.upper q.prior.back
  rw [← tour_tally q.prior] at bound
  have := v.two
  have eq : Alternating.tally w A (a-p) f = 2 := by omega
  rw [eq] at high
  exact ⟨high.unique v.level h.best.toBestPair,eq⟩
end Wire
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
def runCode (x : ℕ → Bool) (y : ℕ → ℕ) (i : ℕ) : Bool × Bool :=
  (x i,decide (y i = 1))
def due (e : ℕ → ℤ) (x : ℕ → Bool) (s : Bool → ℤ) (i : ℕ) := e i+s (x i)
def oldCut (e : ℕ → ℤ) (x : ℕ → Bool) (d : Bool → ℤ) (i : ℕ) := e (i+1)-d (x i)

structure Signed (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (x : ℕ → Bool) (y : ℕ → ℕ) (s d : Bool → ℤ) : Prop
    extends Both w A C R S B M L, RunLine w A C L e x y where
  fees : ∀ b, Wire w (tag A C b) (tag C A b) (side R S b) (s b) (d b)
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {i j : ℕ}
  {e : ℕ → ℤ} {x : ℕ → Bool} {y : ℕ → ℕ} {s d : Bool → ℤ}
lemma signed_line (h : Both w A C R S B M L) (p : TopChoice w A C R) (q : TopChoice w C A S) :
    ∃ e x y s d, Signed w A C R S B M L e x y s d := by
  obtain ⟨e,x,y,r⟩ := run_line h
  obtain ⟨a,b,l⟩ := wire h p q
  obtain ⟨c,f,t⟩ := wire h.flip q p
  refine ⟨e,x,y,side a c,side b f,h,r,?_⟩
  intro v
  cases v
  · exact l
  exact t
namespace Signed
variable (h : Signed w A C R S B M L e x y s d)
include h
lemma number (i : ℕ) : y i = 1 ∨ y i = 2 := by
  have := (h.step i).pos
  have := (h.step i).bound (on_side h.toBoth (x i))
  have := (h.fees (x i)).two
  omega
lemma start_low (i : ℕ) : w (e i-1) = 2 :=
  (h.step i).begins.low (on_side h.toBoth (x i)).best.right
lemma spells : Spells w e (runCode x y) := by
  intro a b eq
  have label : x a = x b := congrArg Prod.fst eq
  have bit : decide (y a = 1) = decide (y b = 1) := congrArg Prod.snd eq
  have same : y a = y b := by
    rcases h.number a with l|l <;> rcases h.number b with r|r <;> simp [l,r] at bit ⊢
  have left := h.step a
  rw [same,label] at left
  exact left.literal (on_side h.toBoth (x b)).best.toBestPair (h.step b)
lemma from_one (label : x i = x j) (one : y i = 1) (two : y j = 2) :
    Lower w e (due e x s) i j := by
  have l := h.step i
  have r := h.step j
  rw [one] at l
  rw [two,← label] at r
  obtain ⟨nn,cp,low⟩ := (h.fees _).compare (on_side h.toBoth (x i)).best.toBestPair l r
  have eq : due e x s i-e i = s (x i) := by unfold due; omega
  exact ⟨by omega,by rwa [eq],by rwa [eq]⟩
lemma differs (ip : 0 < i) (jp : 0 < j) (prev : runCode x y (i-1) = runCode x y (j-1))
    (ne : runCode x y i ≠ runCode x y j) :
    (y i = 1 ∧ Lower w e (due e x s) i j) ∨ (y j = 1 ∧ Lower w e (due e x s) j i) := by
  have bits : x (i-1) = x (j-1) := congrArg Prod.fst prev
  have label : x i = x j := by
    have a := h.next (i-1)
    have b := h.next (j-1)
    rw [Nat.sub_add_cancel ip,bits] at a
    rw [Nat.sub_add_cancel jp] at b
    exact a.trans b.symm
  have count : y i ≠ y j := by
    intro eq
    apply ne
    unfold runCode
    rw [label,eq]
  rcases h.number i with l|l
  · exact Or.inl ⟨l,h.from_one label l (by have := h.number j; omega)⟩
  have r : y j = 1 := by have := h.number j; omega
  exact Or.inr ⟨r,h.from_one label.symm r l⟩
lemma common (a : y i = 1) (b : y j = 1) (label : x i = x j) :
    due e x s i-e i = due e x s j-e j ∧
    ∃ k, 0 < k ∧ w (due e x s i-k) = 2 ∧ Tail w w (due e x s i) (due e x s j) k := by
  have l := h.step i
  have r := h.step j
  rw [a] at l
  rw [b,← label] at r
  unfold due
  rw [← label]
  exact ⟨by omega,(h.fees _).common (on_side h.toBoth (x i)).best.toBestPair l r⟩
end Signed
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating F3Trace
namespace Projection

structure Origin (w : Line) (A C : Marker) (B L a s d t : ℤ) : Prop where
  earlier : t < a
  edge : ∃ u, Direct w A C t u
  marked : ∀ {c i}, L ≤ c → BlockRun w A C c t i → i = 1 ∧ c-C.len < t-d
  exit : ∃ p, ExitAt w (a+s) p ∧ 2*B ≤ a+s-3*p ∧ a+s-3*p = t-d
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b x f y p s d t u N : ℤ}
  {i : ℕ}
namespace Wire
lemma copy_edge (h : Both w A C R S B M L)
    (q : RunPay w A C a b x f y s p s B)
    (late : L < a+s-3*p) (last : Direct w A C u f) (room : A.len+1 ≤ u-(a-p)-s) :
    Direct w A C (u-2*p) (f-2*p) := by
  have := q.raw.before
  have := q.raw.fork.nn
  have := h.best.left.pos
  have := last.later
  have pat := q.raw.endpoint.least.1.2
  have l := pat.tail (i := f-2*p) (h := f-u+A.len) (by omega) (by omega)
  have r := pat.tail (i := f-p) (h := f-u+A.len) (by omega) (by omega)
  rw [show f-2*p+p = f-p by omega] at l
  rw [sub_add_cancel] at r
  have cp := (l.trans r).flip
  have move := (Edge.of_change last.toChange).copy h.best.toEndPair cp
    (by change f-(f-u+A.len) ≤ u-A.len; omega) le_rfl
  rw [show f-2*p-(f-u) = u-2*p by omega,show f-2*p-(f-f) = f-2*p by omega] at move
  exact move.direct h.ready (by omega)
variable (v : Wire w A C R s d)
include v
lemma origin (h : Both w A C R S B M L) (q : RunPay w A C a b x f y s p s B)
    (late : L < a+s-3*p) (last : Direct w A C u f)
    (two : Alternating.tally w A (a-p) f = 2) : Origin w A C B L a s d (u-2*p) := by
  have r : BlockRun w A C (a-p) u 2 := ⟨_,_,q.prior,last,two⟩
  have := h.actual.bp
  have := h.base
  have := q.raw.inside
  have := q.raw.fork.nn
  have := q.raw.before
  have := last.later
  have eq := v.fixed r
  have := v.room
  have := h.best.left.pos
  refine ⟨by omega,⟨_,copy_edge h q late last (by omega)⟩,?_,
    p,q.raw.endpoint,by omega,by omega⟩
  intro c i lc old
  have restore : Restored w (u-2*p) u d := by
    have raw := q.raw.endpoint.least.1
    have low := q.raw.fork.low
    rw [show d = u-2*p-(a+s-3*p) by omega]
    exact restoreBefore (t := a+s-3*p) h.actual (by omega)
      (p := p) (by rwa [sub_add_cancel])
      (by rwa [show a+s-3*p+2*p = a-p+s by omega])
      (by omega) (by omega) (Or.inr (by omega))
  have one : i = 1 := by
    have := old.pos
    by_contra ne
    obtain ⟨cp,lo⟩ := r.longtail old h (by omega) lc (by omega) q.prior.out
    have := restore.le cp.flip lo
    have := q.now.out.unique h.best.toBestPair.flip q.prior.out
    have := fork_after_switch h.best.toBestPair q.now q.prior q.raw.fork
    omega
  have := (old.sharp r h (by omega) restore.copy).1
  exact ⟨one,by omega⟩

theorem supply (h : Both w A C R S B M L) (N : ℤ) :
    ∃ T, ∀ {a u}, T ≤ a → BlockRun w A C a u 1 →
      ∃ t, N < t-d ∧ Origin w A C B L a s d t := by
  obtain ⟨T,give⟩ := run_pay h N
  refine ⟨T,?_⟩
  rintro a u late ⟨x,b,r,_,one⟩
  obtain ⟨f,y,p,j,q,hi⟩ := give late r one (by decide) v.two.ge v.level
  obtain ⟨same,two⟩ := v.identify h q one
  subst j
  have := q.raw.inside
  have := q.raw.fork.nn
  have := q.raw.copied.later
  obtain ⟨z,_,last⟩ := q.prior.endLeg h.ready.flip (by omega)
  have eq := v.fixed (a := a-p) (b := z) ⟨_,_,q.prior,last,two⟩
  exact ⟨_,by omega,v.origin h q (by omega) last two⟩
end Wire
end Projection
end F1Rows
end

section
namespace F1Rows
open F1.EventWidth
variable {α β : Type} {w : Line} {e t src : ℕ → ℤ} {x : ℕ → α}
  {pay : ℕ → Prop} {kind : ℕ → β} {B M : ℤ} {n : ℕ}
lemma Spells.no_cube (h : Spells w e x) (act : Actual w B M)
    (step : StrictMono e) (start : B ≤ e 0)
    (low : ∀ i, w (e i-1) = 2) (N : ℕ) : NoCube x N := by
  intro a _ p pos same
  have span (r : ℕ) (le : r ≤ 2*p) :
      e (a+r)-e a = e (a+r+p)-e (a+p) ∧
      Tail w w (e (a+r)) (e (a+r+p)) (e (a+r)-e a) := by
    have old : PastEq x (a+r) (a+r+p) r := by
      intro i hi
      rw [show a+r-(i+1) = a+(r-(i+1)) by omega,
        show a+r+p-(i+1) = a+(r-(i+1))+p by omega]
      exact same _ (by omega)
    have pair := h.past (by omega) (by omega) old
    rwa [show a+r-r = a by omega,show a+r+p-r = a+p by omega] at pair
  obtain ⟨both,cp⟩ := span (2*p) le_rfl
  have one := (span p (by omega)).1
  rw [show a+p+p = a+2*p by omega] at one
  have := step (show a < a+p by omega)
  have := step.monotone (Nat.zero_le a)
  have := act.bp
  have cube : CuAt w (e (a+2*p+p)-1) (e (a+p)-e a) := by
    refine ⟨by omega,?_⟩
    intro j l r
    by_cases first_ : j = e a-1
    · rw [first_,show e a-1+(e (a+p)-e a) = e (a+p)-1 by omega,low,low]
    have eq := cp (j-e (a+2*p)) (by omega) (by omega)
    rwa [show e (a+2*p)+(j-e (a+2*p)) = j by omega,
      show e (a+2*p+p)+(j-e (a+2*p)) = j+(e (a+p)-e a) by omega] at eq
  have := act.force _ _ (by omega) (by omega) cube
  have := low (a+2*p+p)
  omega

structure Ledger (w : Line) (e t src : ℕ → ℤ) (x : ℕ → α) (kind : ℕ → β)
    (pay : ℕ → Prop) (B : ℤ) (n : ℕ) : Prop where
  step : StrictMono e
  start : B ≤ e 0
  spell : Spells w e x
  low : ∀ i, w (e i-1) = 2
  issue : ∀ a ≥ n, pay a → ∃ i, kind a = kind i ∧ Receipt w e t src pay B a i
  differs : ∀ a b, n < a → n < b → x (a-1) = x (b-1) → x a ≠ x b →
    (pay a ∧ Lower w e t a b) ∨ (pay b ∧ Lower w e t b a)
  same : ∀ a b, n ≤ a → n ≤ b → pay a → pay b → kind a = kind b →
    t a-e a = t b-e b ∧ ∃ d, 0 < d ∧ w (t a-d) = 2 ∧ Tail w w (t a) (t b) d

theorem Ledger.impossible [Fintype α] (h : Ledger w e t src x kind pay B n)
    (v : Actual w B M) : False := by
  classical
  have one (a : ℕ) (lower : n ≤ a) (hit : pay a) :
      ∃ i, kind a = kind i ∧ Receipt w e t src pay B a i := by
    exact h.issue _ lower hit
  choose! f bill using one
  apply F1.EventWidth.paid (f := f) (h.spell.no_cube v h.step h.start h.low n) pay
  · intro a ha pa
    have u := (bill a ha pa).2
    exact ⟨u.prior,u.occupied⟩
  · intro a ha b hb pa pb eq
    obtain ⟨left,u⟩ := bill a ha pa
    obtain ⟨right,z⟩ := bill b hb pb
    rw [eq] at left u
    obtain ⟨len,d,lo,low,same⟩ := h.same a b ha hb pa pb (left.trans right.symm)
    obtain ⟨p,r,late,start⟩ := u.exit
    obtain ⟨q,g,_,other⟩ := z.exit
    have := r.same_tail g v late (start.trans other.symm) lo low same
    exact h.step.injective (by omega)
  intro d
  refine ⟨d+1,?_⟩
  intro a b ha hb sa sb past
  by_contra ne
  have prev : x (a-1) = x (b-1) := past 0 (by omega)
  rcases h.differs a b (by omega) (by omega) prev ne with ⟨pa,l⟩|⟨pb,l⟩
  · exact (bill a (by omega) pa).2.conflict v h.step h.start h.spell past
      (by omega) (by omega) (sa pa) l
  exact (bill b (by omega) pb).2.conflict v h.step h.start h.spell past.symm
    (by omega) (by omega) (sb pb) l
end F1Rows
end

namespace Alternating
open F1Rows F3Trace CurlingWords
def RunAt (w : Line) (A C : Marker) (e : ℕ → ℤ) (i n : ℕ) : Prop :=
  ∃ c, LiveSpan w A C (e i) c ∧ depth w A (e i) c = n+1
variable {w : Line} {A C : Marker} {R S : Row} {B M L a b c d : ℤ}
  {e : ℕ → ℤ} {i j k n m t : ℕ}
lemma RunAt.unique (x : RunAt w A C e i n) (y : RunAt w A C e i m) : n = m := by
  obtain ⟨c,u,h⟩ := x
  obtain ⟨d,v,k⟩ := y
  have eq := u.1.toNextEnd.unique v.1.toNextEnd
  subst d
  omega
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma run (i : ℕ) : ∃ n, RunAt w A C e i n := by
  obtain ⟨c,q⟩ := h.best.oftenC.next (e i)
  have u : LiveSpan w A C (e i) c :=
    h.ready.ac ((h.late i).trans q.later.le) ⟨q,(h.step i).start⟩
  have := depth_pos u
  exact ⟨depth w A (e i) c - 1,c,u,by omega⟩
lemma run_bound (p : RunAt w A C e i n) : n < cap w A R := by
  obtain ⟨_,u,dep⟩ := p
  have := h.toBoth.flip.upper u
  omega
lemma run_zero : RunAt w A C e i 0 ↔ 0 < counts w C e i := by
  constructor
  · rintro ⟨c,u,eq⟩
    by_contra! bad
    obtain ⟨d,s⟩ := h.zero (i := i) (by omega)
    have : d = c := s.span.1.toNextEnd.unique u.1.toNextEnd
    subst d
    have := depth_pos s.piece
    have := depth_step s
    omega
  intro positive
  obtain ⟨c,v⟩ := h.positive positive
  exact ⟨c,v.out.span,depth_one v.out h.best.toEndPair.flip⟩
lemma run_step : RunAt w A C e i (n+1) ↔
    counts w C e i = 0 ∧ RunAt w A C e (i+1) n := by
  constructor
  · intro p
    have z : counts w C e i = 0 := by
      by_contra! bad
      have := p.unique (h.run_zero.mpr (by omega))
      omega
    obtain ⟨c,s⟩ := h.zero z
    obtain ⟨d,u,eq⟩ := p
    have : d = c := u.1.toNextEnd.unique s.span.1.toNextEnd
    subst d
    have := depth_step s
    exact ⟨z,c,s.piece,by omega⟩
  rintro ⟨z,d,u,eq⟩
  obtain ⟨c,s⟩ := h.zero z
  have : d = c := u.1.toNextEnd.unique s.piece.1.toNextEnd
  subst d
  have := depth_step s
  exact ⟨c,s.span,by omega⟩
lemma run_full (allSelf : ∀ j, j < n → counts w C e (i+j) = 0)
    (end_ : RunAt w A C e (i+n) m) : RunAt w A C e i (m+n) := by
  induction n generalizing m with
  | zero => exact end_
  | succ n ih =>
    have v := (h.run_step (i := i+n) (n := m)).mpr ⟨allSelf n (by omega),end_⟩
    rw [show m+(n+1) = m+1+n by omega]
    exact ih (fun j hj => allSelf j (by omega)) v
lemma run_label (x : RunAt w A C e i (n+1)) (y : RunAt w A C e j (n+1)) :
    spanLabel e i = spanLabel e j := by
  obtain ⟨c,s⟩ := h.zero (h.run_step.mp x).1
  obtain ⟨d,v⟩ := h.zero (h.run_step.mp y).1
  obtain ⟨a,p,dp⟩ := x
  obtain ⟨b,q,dq⟩ := y
  have : a = c := p.1.toNextEnd.unique s.span.1.toNextEnd
  subst a
  have : b = d := q.1.toNextEnd.unique v.span.1.toNextEnd
  subst b
  have := depth_step s
  have := depth_step v
  have front := (depth_eq h.best.toBestPair.flip s.span v.span).mp (by omega)
  have back := (depth_eq h.best.toBestPair.flip s.piece v.piece).mp (by omega)
  unfold spanLabel
  omega
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L a b t u : ℤ} {i j k m n z : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma run_count (p : BlockRun w C A (e i) t m) : counts w C e i = m := by
  obtain ⟨c,d,v,_,eq⟩ := p
  have stop := (h.step i).toNextEnd.unique (v.step h.best.toEndPair).toNextEnd
  unfold counts
  rwa [stop]
lemma run_span (p : BlockRun w C A (e i) t m) (q : BlockRun w A C t u n) :
    e (i+n) = u ∧ ∀ r, 0 < r → r < n → counts w C e (i+r) = 0 := by
  obtain ⟨a,b,v,first_,_⟩ := p
  obtain ⟨x,y,s,last,len⟩ := q
  have atB := (h.step i).toNextEnd.unique (v.step h.best.toEndPair).toNextEnd
  have eq := first_.toNextEnd.unique s.out.toNextEnd
  subst x
  subst b
  have le := tour_inside s last
  obtain ⟨j,lo,atJ⟩ := h.locateA last.fromA le
  have self (k : ℕ) (lk : i+1 ≤ k) (kj : k < j) : counts w C e k = 0 := by
    by_contra! bad
    obtain ⟨d,r⟩ := h.positive (i := k) (by omega)
    have sub := h.strict.monotone lk
    have high := h.strict kj
    have step := r.out.later
    have before := s.back.1.first _ (by omega) r.out.hit
    have := last.later
    exact r.out.empty u (by omega) (by omega) last.fromA
  have run : RunAt w A C e (i+1) (n-1) := by
    rw [tour_tally s] at len
    exact ⟨y,s.back,by have := depth_pos s.back; omega⟩
  have tail : RunAt w A C e j 0 := by
    unfold RunAt
    rw [atJ]
    exact ⟨y,last.span,depth_one last h.best.toEndPair.flip⟩
  have r := h.run_full (i := i+1) (n := j-(i+1)) (m := 0)
    (fun k lk => self _ (by omega) (by omega))
    (by rwa [show i+1+(j-(i+1)) = j by omega])
  have unique := run.unique r
  have := tour_pos s
  have sj : i+n = j := by omega
  rw [sj]
  exact ⟨atJ,fun r l k => self _ (by omega) (by omega)⟩
lemma read_three (p : Three w C A m n z) (N : ℕ) :
    ∃ i, N ≤ i ∧ counts w C e i = m ∧ counts w C e (i+n) = z ∧
      ∀ r, 0 < r → r < n → counts w C e (i+r) = 0 := by
  obtain ⟨t,u,a,b,lo,v,r,s⟩ := p (e N)
  obtain ⟨i,hi,eq⟩ := h.locateA v.begins lo
  subst t
  obtain ⟨atA,zero⟩ := h.run_span v r
  subst a
  exact ⟨i,hi,h.run_count v,h.run_count s,zero⟩
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
namespace Stream
variable {w : Line} {A C : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L : ℤ} {i j k v : ℕ} (h : Stream w A C R S B M L e)
include h
lemma before_zero (two : cap w A R = 2) (ip : 0 < i)
    (z : counts w C e i = 0) : 0 < counts w C e (i-1) := by
  by_contra! bad
  obtain ⟨n,r⟩ := h.run (i+1)
  have cur := h.run_step.mpr ⟨z,r⟩
  have prev : RunAt w A C e (i-1) (n+1+1) :=
    h.run_step.mpr ⟨by omega,by rwa [Nat.sub_add_cancel ip]⟩
  have := h.run_bound prev
  omega
lemma single_after (two : cap w A R = 2) (ip : 0 < i)
    (z : counts w C e i = 0) (p : 0 < counts w C e (i+1))
    (q : 0 < counts w C e (i+2)) :
    ∃ a b, e (i-1) ≤ a ∧ BlockRun w A C a (e (i+1)) 2 ∧
      BlockRun w C A (e (i+1)) b (counts w C e (i+1)) ∧
      BlockRun w A C b (e (i+2)) 1 := by
  obtain ⟨_,before⟩ := h.positive (h.before_zero two ip z)
  rw [Nat.sub_add_cancel ip] at before
  obtain ⟨a,l,first_⟩ := before.endLeg h.ready (h.late _)
  obtain ⟨c,s⟩ := h.zero z
  obtain ⟨x,v⟩ := h.positive p
  obtain ⟨b,_,last⟩ := v.endLeg h.ready (h.late _)
  obtain ⟨y,r⟩ := h.positive q
  have eq := s.piece.1.toNextEnd.unique v.out.toNextEnd
  subst c
  have start : Tour w C A a x (e i) := ⟨first_,s.span⟩
  have final_ : Tour w C A b y (e (i+2)) := ⟨last,r.out.span⟩
  refine ⟨a,b,before.out.later.le.trans l,⟨_,_,start,v.out,?_⟩,⟨_,_,v,last,rfl⟩,
    ⟨_,_,final_,r.out,?_⟩⟩
  · rw [tour_tally start]
    rw [depth_step s,depth_one v.out h.best.toEndPair.flip]
  rw [tour_tally final_]
  exact depth_one r.out h.best.toEndPair.flip

theorem ban_single (two : cap w A R = 2) (ref : Three w A C 2 v 1)
    (vp : 2 ≤ v) (gt : v < k) :
    ∃ N, ∀ i, N ≤ i → counts w C e i = 0 → counts w C e (i+1) = k →
      0 < counts w C e (i+2) → False := by
  by_contra! bad
  have alt : Three w A C 2 k 1 := by
    intro T
    obtain ⟨j,lo⟩ := h.beyond T
    obtain ⟨i,l,z,p,q⟩ := bad (j+1)
    obtain ⟨a,b,u,x,y,r⟩ := h.single_after two (by omega : 0 < i) z (by omega) q.1
    rw [p] at y
    exact ⟨_,_,_,_,lo.trans ((h.strict.monotone (by omega)).trans u),x,y,r⟩
  have := alt.unique_descent ref h.toBoth (by decide) (by omega) (by decide) vp
  omega
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
def segment (D : Marker) (e : ℕ → ℤ) (i n : ℕ) : Marker :=
  ⟨e (i+n),e (i+n)-e i+D.len⟩
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L t : ℤ} {i j k m n r : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma interval_length (i n : ℕ) : e (i+n)-e i ≤ ↑n*(2*B) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := (h.bounds (h.step (i+n)) (h.late _)).2
    rw [Nat.cast_succ,add_mul,one_mul,← Nat.add_assoc]
    omega
lemma live_segment (D : Marker) (n : ℕ) :
    ∃ N, ∀ i, N ≤ i → (segment D e i n).recurs w := by
  obtain ⟨m,supply⟩ := h.actual.recurrent_tail (↑n*(2*B)+D.len)
  obtain ⟨N,l⟩ := h.beyond m
  refine ⟨N,?_⟩
  intro i lo
  have := h.interval_length i n
  exact supply (e (i+n)) (l.trans (h.strict.monotone (by omega)))
    (e (i+n)-e i+D.len) (by omega)
lemma segment_step (span : A.len ≤ D.len) (cp : (segment D e i n).ends w t) (lt : r < n) :
    ReturnTo w A (t-(e (i+n)-e (i+r))) (t-(e (i+n)-e (i+(r+1)))) := by
  have lo := h.strict.monotone (show i ≤ i+r by omega)
  have hi := h.strict.monotone (show i+r+1 ≤ i+n by omega)
  change Tail w w (e (i+n)) t (e (i+n)-e i+D.len) at cp
  have sub := cp.back (k := e (i+n)-e (i+r+1)) (by omega)
  rw [show e (i+n)-(e (i+n)-e (i+r+1)) = e (i+r+1) by omega] at sub
  have turn := returnCopy (h.step (i+r)) (sub.sub (by omega))
  rw [show t-(e (i+n)-e (i+r+1))-(e (i+r+1)-e (i+r)) = t-(e (i+n)-e (i+r)) by omega,
    Nat.add_assoc i r 1] at turn
  exact turn

theorem read_segment (span : A.len ≤ D.len) (start : D.ends w (e i))
    (cp : (segment D e i n).ends w t) (late : e 1+(segment D e i n).len ≤ t) :
    ∃ j, 0 < j ∧ e (j+n) = t ∧ e j = t-(e (i+n)-e i) ∧ D.ends w (e j) ∧
      ∀ r < n, counts w C e (j+r) = counts w C e (i+r) := by
  have le := h.strict.monotone (show i ≤ i+n by omega)
  have len := h.best.left.pos
  have first_ := cp
  change Tail w w (e (i+n)) t (e (i+n)-e i+D.len) at first_
  change e 1+(e (i+n)-e i+D.len) ≤ t at late
  have mark := start.copy first_ (by omega) le
  have hit := (h.step i).start.copy first_ (by omega) le
  obtain ⟨j,lo,eq⟩ := h.locateA hit (i := 1) (by omega)
  have match_ (k : ℕ) (small : k ≤ n) :
      e (j+k) = t-(e (i+n)-e (i+k)) := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      have u := (h.step (j+k)).toNextEnd
      rw [ih (by omega)] at u
      exact u.unique (h.segment_step span cp small).toNextEnd
  refine ⟨j,by omega,by simpa using match_ n le_rfl,eq,by rwa [eq],?_⟩
  intro r hi
  have back := match_ r hi.le
  have next := match_ (r+1) hi
  rw [← Nat.add_assoc,← Nat.add_assoc] at next
  apply h.count_unique
  unfold spanLabel
  omega
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L t u : ℤ} {i j k m n : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma return_mark (hit : E.ends w (e i)) (clean : Clean w A E)
    (v : HighMark w A C D e k) (low : ∀ r, r+1 < n → counts w C e (i+r) < k)
    (pos : e i-E.len < t) (stop : t < e (i+n)) (atT : D.ends w t) : t = e i := by
  rcases lt_trichotomy t (e i) with lt|eq|gt
  · exact False.elim <| (not_le_of_gt pos) (clean.2.2 _ _ hit (v.atA atT) lt)
  · exact eq
  obtain ⟨j,lo,atJ⟩ := h.index (v.atA atT) gt
  have short := h.strict.lt_iff_lt.mp (atJ.trans_lt stop)
  have high := (v.level j).mp (by rwa [atJ])
  have := low (j-i) (by omega)
  rw [show i+(j-i) = j by omega] at this
  omega
lemma return_hard (v : HighMark w A C D e k) (pos : 0 < n)
    (term : counts w C e (i+(n-1)) = k)
    (live : (segment A e i n).recurs w)
    (low : ∀ r, r+1 < n → counts w C e (i+r) < k)
    (ban : ∀ j, 0 < j → (∀ r < n, counts w C e (j+r) = counts w C e (i+r)) →
      ¬ D.ends w (e j)) : LateWord w (segment A e i n) := by
  have end_ : i+(n-1)+1 = i+n := by omega
  have len := v.room h.toTrace term.ge
  rw [end_] at len
  have le := h.strict.monotone (show i ≤ i+(n-1) by omega)
  have pa := h.best.left.pos
  refine late_clean v.hard live (by change D.len ≤ e (i+n)-e i+A.len; omega)
    (by change D.ends w (e (i+n)); rw [← end_]; exact (v.level _).mpr term.ge)
    (e 1+(segment A e i n).len) ?_
  intro t u late cp hit lt
  by_contra! bad
  obtain ⟨j,l,eq,start,first_,lab⟩ := h.read_segment le_rfl (h.step i).start cp late
  have lo : ∀ r, r+1 < n → counts w C e (j+r) < k := by
    intro r small
    rw [lab r (by omega)]
    exact low _ small
  change t-(e (i+n)-e i+A.len) < u at bad
  have atU := h.return_mark first_ h.best.left.clean v lo (by omega) (by omega) hit
  exact ban j l lab (by rwa [← atU])

theorem return_crest (pos : 0 < n) (kp : 0 < k)
    (term : counts w C e (i+(n-1)) = k)
    (live : (segment A e i n).recurs w)
    (low : ∀ r, r+1 < n → counts w C e (i+r) < k)
    (ban : ∀ j, 0 < j → (∀ r < n, counts w C e (j+r) = counts w C e (i+r)) →
      counts w C e (j-1) < k) : k = cap w C S := by
  have bound : k ≤ cap w C S := term ▸ h.count_bound (i+(n-1))
  obtain ⟨D,v⟩ := h.high_mark kp bound
  have base (j : ℕ) (jp : 0 < j)
      (lab : ∀ r < n, counts w C e (j+r) = counts w C e (i+r)) : ¬ D.ends w (e j) := by
    intro hit
    have low' := ban j jp lab
    exact (not_le_of_gt low') ((v.level _).mp (by rwa [Nat.sub_add_cancel jp]))
  have hard := h.return_hard v pos term live low base
  obtain ⟨E,p⟩ := h.high_mark (k := cap w C S) (by omega) le_rfl
  have span := p.span
  have ppos := hard.pos
  obtain ⟨t,u,lt,_,raw,atU,tu,ut⟩ := F1Rows.meet h.best hard
    (late_of_hard p.hard p.live) (by omega) (e 1+(segment A e i n).len)
  obtain ⟨j,l,eq,start,first_,lab⟩ := h.read_segment le_rfl (h.step i).start raw lt
  have atT : A.ends w t := by rw [← eq]; exact (h.step _).start
  have end_ : j+(n-1)+1 = j+n := by omega
  have stop : u ≤ t := le_of_not_gt fun gt => (not_le_of_gt tu)
    (p.clean.2.2 _ _ atU atT gt)
  rcases stop.eq_or_lt with same|before
  · have high := (p.level (j+(n-1))).mp (by rwa [end_,eq,← same])
    rw [lab _ (by omega),term] at high
    omega
  have lo : ∀ r, r+1 < n → counts w C e (j+r) < cap w C S := by
    intro r small
    rw [lab _ (by omega)]
    exact (low _ small).trans_le bound
  change t-(e (i+n)-e i+A.len) < u at ut
  have atJ := h.return_mark first_ h.best.left.clean p lo (by omega) (by omega) atU
  have high := (p.level (j-1)).mp (by rwa [Nat.sub_add_cancel l,← atJ])
  have := ban j l lab
  omega
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace

structure Valley (w : Line) (C D : Marker) (e : ℕ → ℤ) (i n k : ℕ) : Prop where
  length : 2 ≤ n
  live : (segment D e i n).recurs w
  head : D.ends w (e i)
  peak : counts w C e (i+(n-1)) = k
  dip : ∀ r, r+1 < n → counts w C e (i+r) < k
variable {w : Line} {A C D E : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L t u p : ℤ} {i j k m n d a b r : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma valley_read (v : HighMark w A C D e (cap w C S)) (q : Valley w C D e i n k)
    (cp : (segment D e i n).ends w t) (late : e 1+(segment D e i n).len ≤ t) :
    ∃ j, 0 < j ∧ e (j+n) = t ∧ t-(segment D e i n).len = e j-D.len ∧
      D.ends w (e j) ∧ counts w C e (j-1) = cap w C S ∧
      counts w C e (j+(n-1)) = k ∧
      (∀ r, r+1 < n → counts w C e (j+r) < k) ∧
      ∀ r < n, counts w C e (j+r) = counts w C e (i+r) := by
  obtain ⟨j,pos,eq,start,hit,lab⟩ := h.read_segment v.clean.1 q.head cp late
  have := q.length
  have top := (v.level (j-1)).mp (by rwa [Nat.sub_add_cancel pos])
  refine ⟨j,pos,eq,?_,hit,le_antisymm (h.count_bound _) top,
    (lab _ (by omega)).trans q.peak,?_,lab⟩
  · change t-(e (i+n)-e i+D.len) = e j-D.len
    omega
  intro r l
  rw [lab r (by omega)]
  exact q.dip _ l
lemma valley_mid (jp : 0 < j) (pn : 2 ≤ n)
    (high : counts w C e (j+(n-1)) < counts w C e (j-1))
    (sq : SqAt w (e (j+n)) p) (eq : e (j+n)-p = e j) : False := by
  have short := h.short_return high
  rw [Nat.sub_add_cancel jp,show j+(n-1)+1 = j+n by omega] at short
  have lt := h.strict (show j < j+(n-1) by omega)
  have room := h.best.left.distance (h.step j).start (h.step (j+(n-1))).start lt
  have cp := sq.tail.flip
  rw [eq] at cp
  have hit := (h.step (j+(n-1))).start.copy cp (by omega) (h.strict.monotone (by omega))
  have order := h.strict (show j+(n-1) < j+n by omega)
  have bad := (h.step (j-1)).first _ (by omega) hit
  rw [Nat.sub_add_cancel jp] at bad
  omega

theorem valley_hard (v : HighMark w A C D e (cap w C S)) (q : Valley w C D e i n k)
    (kp : 0 < k) (kl : k < cap w C S) : LateWord w (segment D e i n) := by
  obtain ⟨E,r⟩ := h.high_mark kp kl.le
  have pn := q.length
  have last := q.peak
  have suffix_ := r.room h.toTrace last.ge
  rw [show i+(n-1)+1 = i+n by omega] at suffix_
  have := h.strict.monotone (show i ≤ i+(n-1) by omega)
  have := v.hard.pos
  have size : E.len ≤ (segment D e i n).len := by
    change E.len ≤ e (i+n)-e i+D.len
    omega
  have final_ : E.ends w (segment D e i n).stop := by
    change E.ends w (e (i+n))
    rw [show i+n = i+(n-1)+1 by omega]
    exact (r.level _).mpr last.ge
  refine ⟨q.live,r.hard.pos.trans_le size,final_.low r.hard,e 1+(segment D e i n).len,?_⟩
  intro t hi cp p sq
  by_contra! bad
  obtain ⟨j,jp,eq,origin,atJ,top,term,low,_⟩ := h.valley_read v q cp hi
  obtain ⟨_,prior⟩ := (final_.transfer cp size).square r.hard sq
  have := sq.1
  have middle := h.return_mark atJ v.clean r low (by omega) (by omega) prior
  subst t
  exact h.valley_mid jp pn (by rwa [term,top]) sq middle
lemma valley_front (v : HighMark w A C D e (cap w C S)) (q : Valley w C D e i n k)
    (kl : k < cap w C S) (cp : (segment D e i n).ends w t)
    (late : e 1+(segment D e i n).len ≤ t) (atU : D.ends w u)
    (l : t-(segment D e i n).len < u) (s : u-D.len < t) :
    ∃ j, e j = u ∧ counts w C e j = counts w C e i := by
  obtain ⟨j,_,eq,origin,atJ,_,term,low,lab⟩ := h.valley_read v q cp late
  have pn := q.length
  have atT : A.ends w t := by rw [← eq]; exact (h.step _).start
  have lt : u < t := by
    rcases lt_trichotomy u t with lt|same|gt
    · exact lt
    · have high := (v.level (j+(n-1))).mp (by
        rw [show j+(n-1)+1 = j+n by omega,eq,← same]
        exact atU)
      omega
    exact ((not_le_of_gt s) (v.clean.2.2 _ _ atU atT gt)).elim
  have at_ := h.return_mark atJ v.clean v (n := n)
    (fun r hr => (low r hr).trans kl) (by omega) (by omega) atU
  exact ⟨j,at_.symm,lab 0 (by omega)⟩

theorem valley_agree (v : HighMark w A C D e (cap w C S))
    (q : Valley w C D e i n k) (r : Valley w C D e j d m)
    (kp : 0 < k) (kl : k < cap w C S) (mp : 0 < m) (ml : m < cap w C S) :
    counts w C e i = counts w C e j := by
  have qh := h.valley_hard v q kp kl
  have rh := h.valley_hard v r mp ml
  have long : A.len+C.len < (segment D e i n).len+(segment D e j d).len := by
    have := v.span
    have := h.strict.monotone (show i ≤ i+n by omega)
    have := rh.pos
    change A.len+C.len < e (i+n)-e i+D.len+(segment D e j d).len
    omega
  obtain ⟨t,u,lt,lu,p,s,tu,ut⟩ := F1Rows.meet h.best qh rh long
    (e 1+max (segment D e i n).len (segment D e j d).len)
  obtain ⟨a,_,_,lo,atA,_,_,_,left⟩ := h.valley_read v q p (by omega)
  obtain ⟨b,_,_,hi,atB,_,_,_,right⟩ := h.valley_read v r s (by omega)
  have := q.length
  have := r.length
  have := v.hard.pos
  rcases le_total (e a) (e b) with le|le
  · obtain ⟨c,eq,lab⟩ := h.valley_front v q kl p (by omega) atB (by omega) (by omega)
    have := h.strict.injective eq
    subst c
    exact lab.symm.trans (right 0 (by omega))
  obtain ⟨c,eq,lab⟩ := h.valley_front v r ml s (by omega) atA (by omega) (by omega)
  have := h.strict.injective eq
  subst c
  exact (left 0 (by omega)).symm.trans lab
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
variable {w : Line} {A C D : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L : ℤ} {H i k d : ℕ}
namespace Stream
variable (h : Stream w A C R S B M L e)
include h
lemma reference_valley (v : HighMark w A C D e (cap w C S))
    (abc : Three w C A (cap w C S) (cap w A R) H) (hp : 0 < H) :
    ∃ i, Valley w C D e i (cap w A R) H ∧ counts w C e i = 0 := by
  obtain ⟨N,stable⟩ := h.live_segment D (cap w A R)
  obtain ⟨j,late,head,stop,zero⟩ := h.read_three abc N
  have size := h.toBoth.flip.cap_two
  refine ⟨j+1,⟨size,stable _ (by omega),(v.level j).mpr head.ge,?_,?_⟩,
    zero 1 (by omega) (by omega)⟩
  · rwa [show j+1+(cap w A R-1) = j+cap w A R by omega]
  intro r le
  rw [Nat.add_assoc,zero _ (by omega) (by omega)]
  exact hp
end Stream
end Alternating

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
namespace Stream
variable {w : Line} {A C D : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L p t : ℤ} {i j k v N : ℕ} (h : Stream w A C R S B M L e)
include h
lemma copy_last_pair (cp : (segment A e i 5).ends w t)
    (sq : SqAt w t p) (eq : t-p = e j) (start : e j = t-(e (i+5)-e i))
    (late : e (N+1)+2*(segment A e i 5).len ≤ t) :
    ∃ r, N ≤ r ∧ r+2 = j ∧ counts w C e r = counts w C e (i+3) ∧
      counts w C e (r+1) = counts w C e (i+4) := by
  have room := h.best.left.distance (h.step i).start (h.step (i+3)).start
    (h.strict (by omega))
  have := h.best.left.pos
  have := h.strict.monotone (show 1 ≤ N+1 by omega)
  change e (N+1)+2*(e (i+5)-e i+A.len) ≤ t at late
  have short : (segment A e (i+3) 2).ends w (e j) := by
    change Tail w w (e (i+5)) t (e (i+5)-e i+A.len) at cp
    change Tail w w (e (i+5)) (e j) (e (i+5)-e (i+3)+A.len)
    rw [← eq]
    exact (cp.sub (by omega)).trans (sq.tail.flip.sub (by omega))
  obtain ⟨r,_,end_,origin,_,lab⟩ := h.read_segment le_rfl (h.step (i+3)).start short
    (by change e 1+(e (i+5)-e (i+3)+A.len) ≤ e j; omega)
  change e r = e j-(e (i+5)-e (i+3)) at origin
  have := h.strict.monotone (show N ≤ N+1 by omega)
  exact ⟨r,h.strict.le_iff_le.mp (by omega),h.strict.injective end_,
    lab 0 (by decide),lab 1 (by decide)⟩

theorem strict_five (two : cap w A R = 2) (down : Three w A C 2 v 1)
    (vp : 2 ≤ v) (gt : v < k) (live : (segment A e i 5).recurs w)
    (first_ : 0 < counts w C e i) (zero : counts w C e (i+3) = 0)
    (last : counts w C e (i+4) = k)
    (low : ∀ r, r+1 < 5 → counts w C e (i+r) < k) :
    LateWord w (segment A e i 5) := by
  obtain ⟨N,ban⟩ := h.ban_single two down vp gt
  obtain ⟨D,v⟩ := h.high_mark (k := k) (by omega) (last ▸ h.count_bound (i+4))
  have room := v.room h.toTrace last.ge
  have := h.strict.monotone (show i ≤ i+4 by omega)
  have := h.best.left.pos
  have size : D.len ≤ (segment A e i 5).len := by
    change D.len ≤ e (i+5)-e i+A.len
    have : e (i+4+1) = e (i+5) := rfl
    omega
  have end_ : D.ends w (segment A e i 5).stop := (v.level (i+4)).mpr last.ge
  refine ⟨live,v.hard.pos.trans_le size,end_.low v.hard,e (N+1)+2*(segment A e i 5).len,?_⟩
  intro t late cp p sq
  by_contra! bad
  have := v.hard.pos
  have := h.strict.monotone (show 1 ≤ N+1 by omega)
  obtain ⟨j,_,endJ,start,hit,lab⟩ :=
    h.read_segment le_rfl (h.step i).start cp (by omega)
  obtain ⟨_,prior⟩ := (end_.transfer cp size).square v.hard sq
  have := sq.1
  have lo : ∀ r, r+1 < 5 → counts w C e (j+r) < k := by
    intro r l
    rw [lab _ (by omega)]
    exact low _ l
  change p < e (i+5)-e i+A.len at bad
  have mid := h.return_mark hit h.best.left.clean v lo (by omega) (by omega) prior
  obtain ⟨r,bound,eq,z,m⟩ := h.copy_last_pair cp sq mid start late
  have next : counts w C e j = counts w C e i := lab 0 (by decide)
  exact ban _ bound (z.trans zero) (m.trans last) (by rw [eq,next]; exact first_)
end Stream
end Alternating

section
namespace F1Rows
open Alternating
namespace Projection

structure Middle (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (v : ℕ) extends Both w A C R S B M L where
  two : cap w A R = 2
  bestA : Preferred w A C (cap w A R) 2
  bestC : Preferred w C A (cap w C S) v
  high : 2 ≤ v
  short : v < cap w C S
  downA : Three w A C 2 v 1
  downC : Three w C A (cap w C S) 2 v
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {i j k v : ℕ}

theorem middle (h : Both w A C R S B M L) (p : TopChoice w A C R)
    (q : Preferred w C A (cap w C S) v) (big : 2 ≤ v) (lt : v < cap w C S) :
    Middle w A C R S B M L v := by
  have land : Landing w A C (cap w A R) := by
    rcases landing h with a|b
    · exact a
    have := b.extreme h.flip q
    omega
  obtain ⟨j,mid,down⟩ := land
  have edge := follows h.flip p h.cap_two le_rfl
  have other := edge.extend h.flip q h.flip.cap_two
  obtain ⟨k,_,seen,ne,bound,_,_⟩ :=
    edge.above h.flip q p big h.flip.cap_two lt
  have := seen.head h
  have := h.flip.cap_two
  have eq := (seen.triple h).unique_descent down h (by omega) big (by omega) mid
  have two : cap w A R = 2 := by omega
  have left : Preferred w A C (cap w A R) 2 := two ▸ p
  have first_ := seen.triple h
  rw [two,eq.2] at first_
  rw [two] at other
  exact ⟨h,two,left,q,big,lt,first_,other⟩
namespace Middle
variable (h : Middle w A C R S B M L v)
include h
lemma above (lt : v < i) (le : i ≤ cap w C S) :
    SeenRuns w A C [1,v,2,v,2,i] ∧ ∃ d, SplitLeft w A C 2 1 d ∧ d < A.len := by
  have := h.high
  have p := follows h.toBoth.flip h.bestA (by omega : 2 ≤ i) le
  obtain ⟨k,d,seen,ne,_,s,small⟩ :=
    p.above h.toBoth.flip h.bestC h.bestA h.high le_rfl lt
  have := seen.head h.toBoth
  have := h.two
  have eq : k = 1 := by omega
  subst k
  exact ⟨seen,d,s,small⟩
lemma below (pos : 0 < i) (lt : i < v) : ∃ k, v < k ∧ Peel w C A i 2 v k := by
  have := h.short
  have p := follows_two h.toBoth.flip h.bestA h.two pos (by omega) le_rfl
  obtain ⟨k,r⟩ := p.below h.toBoth.flip h.bestC h.bestA h.high le_rfl h.two.symm lt
  refine ⟨k,?_,r⟩
  have ne := r.different
  by_contra! le
  have := (r.seen.triple h.toBoth.flip).unique_descent h.downC h.toBoth.flip
    (by omega) le_rfl h.short le_rfl
  omega
end Middle
end Projection
end F1Rows
end

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
namespace Stream
variable {w : Line} {A C : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L : ℤ} {i j k v m : ℕ} (h : Stream w A C R S B M L e)
include h
lemma same_self (a : counts w C e i = 0) (b : 0 < counts w C e (i+1))
    (c : counts w C e j = 0) (d : 0 < counts w C e (j+1)) :
    SameReturn w (e i) (e (i+1)) (e j) (e (j+1)) :=
  (h.literal.code _ _).mp (h.run_label (n := 0)
    (h.run_step.mpr ⟨a,h.run_zero.mpr b⟩) (h.run_step.mpr ⟨c,h.run_zero.mpr d⟩))
lemma before_double (ip : 0 < i) (vp : 0 < v)
    (a : counts w C e i = 0) (b : counts w C e (i+1) = v)
    (c : counts w C e (i+2) = 0) (d : counts w C e (i+3) = v)
    (r : counts w C e (i+4) = 0) (s : 0 < counts w C e (i+5)) :
    counts w C e (i-1) < v := by
  by_contra! ge
  have bp : 0 < counts w C e (i+1) := by omega
  have dp : 0 < counts w C e (i+3) := by omega
  obtain ⟨_,u⟩ := h.positive (vp.trans_le ge)
  obtain ⟨_,m⟩ := h.positive bp
  obtain ⟨_,n⟩ := h.positive dp
  obtain ⟨_,o⟩ := h.positive s
  have xy := h.same_self a bp c dp
  have yz := h.same_self c dp r s
  unfold counts at ge b d
  rw [Nat.sub_add_cancel ip] at u ge
  exact h.toBoth.ordered u m n o.out (h.late _) (h.strict (Nat.lt_succ_self _)).le
    (h.strict (Nat.lt_succ_self _)).le (h.strict (Nat.lt_succ_self _)).le
    (by omega) (by omega) xy yz
lemma read_double (seen : SeenRuns w C A [k,2,v,2,v,2,m]) (N : ℕ) :
    ∃ i, N ≤ i ∧ counts w C e i = 0 ∧ counts w C e (i+1) = v ∧
      counts w C e (i+2) = 0 ∧ counts w C e (i+3) = v ∧
      counts w C e (i+4) = 0 ∧ counts w C e (i+5) = k := by
  obtain ⟨t,lo,g,⟨f,⟨d,⟨c,⟨b,⟨a,⟨o,_,r0⟩,s0⟩,r1⟩,s1⟩,r2⟩,s2⟩,r3⟩ :=
    seen (e N+14*B)
  have := r0.span h.toBoth.flip
  have := r1.span h.toBoth.flip
  have := r2.span h.toBoth.flip
  have := r3.span h.toBoth.flip
  have := s0.span h.toBoth
  have := s1.span h.toBoth
  have := s2.span h.toBoth
  obtain ⟨i,le,eq⟩ := h.locateA (i := N) r0.begins (by omega)
  subst o
  obtain ⟨q0,z0⟩ := h.run_span r0 s0
  subst b
  obtain ⟨q1,z1⟩ := h.run_span r1 s1
  subst d
  obtain ⟨q2,z2⟩ := h.run_span r2 s2
  subst g
  exact ⟨i+1,by omega,z0 1 (by omega) (by omega),h.run_count r1,z1 1 (by omega) (by omega),
    h.run_count r2,z2 1 (by omega) (by omega),h.run_count r3⟩

theorem double_max (seen : SeenRuns w C A [k,2,v,2,v,2,m])
    (vp : 0 < v) (high : v < k) : k = cap w C S := by
  obtain ⟨N,stable⟩ := h.live_segment A 6
  obtain ⟨i,lo,a,b,c,d,r,s⟩ := h.read_double seen N
  refine h.return_crest (n := 6) (i := i) (by omega) (by omega : 0 < k) s
    (stable _ lo) ?_ ?_
  · intro x small
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact a.trans_lt (by omega)
    · exact b.trans_lt high
    · exact c.trans_lt (by omega)
    · exact d.trans_lt high
    exact r.trans_lt (by omega)
  intro j jp lab
  have kp := (lab 5 (by omega)).trans s
  exact (h.before_double jp vp ((lab 0 (by omega)).trans a) ((lab 1 (by omega)).trans b)
    ((lab 2 (by omega)).trans c) ((lab 3 (by omega)).trans d) ((lab 4 (by omega)).trans r)
    (by omega)).trans high
end Stream
end Alternating

section
namespace F1Rows
open Alternating
namespace Projection
variable {m : ℕ}
lemma prefix_6 (m : ℕ) : ShortOnly [1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 6 := r.proper
  rcases (show q = 4 by omega) with rfl
  · have eq : some (1 : ℕ) = some 2 := r.copy 0 (by decide) (by simp)
    have := Option.some.inj eq
    omega
lemma prefix_7 (gt : 2 < m) : ShortOnly [2,1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 7 := r.proper
  rcases (show q = 4 ∨ q = 6 by omega) with rfl|rfl
  · have eq : some (1 : ℕ) = some 2 := r.copy 1 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 0 (by decide) (by simp)
    have := Option.some.inj eq
    omega
lemma prefix_8 (gt : 2 < m) : ShortOnly [2,2,1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 8 := r.proper
  rcases (show q = 4 ∨ q = 6 by omega) with rfl|rfl
  · have eq : some (1 : ℕ) = some 2 := r.copy 2 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 1 (by decide) (by simp)
    have := Option.some.inj eq
    omega
lemma prefix_9 (gt : 2 < m) : ShortOnly [2,2,2,1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 9 := r.proper
  rcases (show q = 4 ∨ q = 6 ∨ q = 8 by omega) with rfl|rfl|rfl
  · have eq : some (1 : ℕ) = some 2 := r.copy 3 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 2 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 0 (by decide) (by simp)
    have := Option.some.inj eq
    omega
lemma prefix_10 (gt : 2 < m) : ShortOnly [2,2,2,2,1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 10 := r.proper
  rcases (show q = 4 ∨ q = 6 ∨ q = 8 by omega) with rfl|rfl|rfl
  · have eq : some (2 : ℕ) = some 1 := r.copy 0 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 3 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 1 (by decide) (by simp)
    have := Option.some.inj eq
    omega
lemma prefix_11 (gt : 2 < m) : ShortOnly [2,2,2,2,2,1,2,2,2,2,m] := by
  intro q r
  have := r.big
  have := r.even
  have small : q < 11 := r.proper
  rcases (show q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 10 by omega) with rfl|rfl|rfl|rfl
  · have eq : some (2 : ℕ) = some 1 := r.copy 1 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 4 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 2 (by decide) (by simp)
    have := Option.some.inj eq
    omega
  · have eq : some (2 : ℕ) = some m := r.copy 0 (by decide) (by simp)
    have := Option.some.inj eq
    omega
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {i j k v : ℕ}
namespace Middle
lemma to_max (h : Middle w A C R S B M L v) (pos : 0 < i) (lt : i < v) :
    Peel w C A i 2 v (cap w C S) := by
  obtain ⟨k,gt,p⟩ := h.below pos lt
  obtain ⟨_,stream,_⟩ := initial_stream h.toBoth
  have := h.high
  have eq := stream.double_max p.seen (by omega) gt
  subst k
  exact p

theorem interior_two (h : Middle w A C R S B M L v) : v = 2 := by
  have := h.high
  by_contra ne
  have one := h.to_max (i := 1) (by omega) (by omega)
  have two := h.to_max (i := 2) (by omega) (by omega)
  have := one.injective two h.toBoth.flip (by omega) (by omega)
  omega
variable (h : Middle w A C R S B M L 2)
include h
lemma first_split : ∃ d, SplitLeft w A C 2 1 d ∧ d < A.len :=
  (h.above h.short le_rfl).2
lemma forced_ten : SeenRuns w A C [2,2,2,2,1,2,2,2,2,cap w C S] := by
  have a := (h.above h.short le_rfl).1
  have b := a.force_one h.toBoth.flip h.bestC (by decide) (prefix_6 _)
  have c := b.force_two h.toBoth h.bestA le_rfl (by decide) (prefix_7 h.short)
  have d := c.force_one h.toBoth.flip h.bestC (by decide) (prefix_8 h.short)
  exact d.force_two h.toBoth h.bestA le_rfl (by decide) (prefix_9 h.short)
lemma no_eleventh_double
    (p : SeenRuns w C A [2,2,2,2,2,1,2,2,2,2,cap w C S]) : False := by
  obtain ⟨k,q⟩ := p.choose h.toBoth
  have ne : k ≠ 2 := by
    rintro rfl
    exact q.seen.six h.toBoth.flip le_rfl
  have := q.seen.head h.toBoth
  have := h.two
  have eq : k = 1 := by omega
  subst k
  obtain ⟨_,_,_,_,_,_,_,_,_,turn,late⟩ :=
    q.late_turn h.toBoth h.bestA ne (prefix_11 h.short)
  obtain ⟨d,u,small⟩ := h.first_split
  have full := (turn.fragment h.toBoth le_rfl (by decide) late).full
  exact disjoint_split u (turn.split h.best.toEndPair) h.best.toBestPair small full

theorem second_split :
    ∃ k, 2 < k ∧ k < cap w C S ∧ SeenRuns w C A [k,2,2,2,2,1,2,2,2,2,cap w C S] := by
  obtain ⟨k,q⟩ := h.forced_ten.choose h.toBoth.flip
  have ne : k ≠ 2 := by
    rintro rfl
    exact h.no_eleventh_double q.seen
  obtain ⟨_,_,_,_,_,_,_,_,_,turn⟩ := q.turn h.toBoth.flip h.bestC ne (prefix_10 h.short)
  obtain ⟨lag,gt⟩ := turn.shorter h.toBoth.flip le_rfl (by decide)
  refine ⟨k,gt,?_,q.seen⟩
  apply lt_of_le_of_ne (q.seen.head h.toBoth.flip).2
  intro eq
  subst k
  obtain ⟨_,u,full⟩ := (h.to_max (i := 1) (by decide) (by decide)).full
  have := h.best.right.pos
  exact disjoint_split (turn.split h.best.toEndPair.flip) u h.best.toBestPair.flip
    (by omega) full
end Middle
end Projection
end F1Rows
end

namespace Alternating
open F1Rows F3Trace
open F1Rows.Projection
namespace Stream
variable {w : Line} {A C D : Marker} {R S : Row} {e : ℕ → ℤ}
  {B M L : ℤ} {i j k v n : ℕ} {xs : List ℕ}
  (h : Stream w A C R S B M L e)
include h
lemma attach_max (p : HighMark w A C D e (cap w C S))
    (hard : LateWord w (segment A e i n)) (pn : 2 ≤ n)
    (term : counts w C e (i+(n-1)) = k) (lt : k < cap w C S)
    (low : ∀ r, r+1 < n → counts w C e (i+r) < k) :
    ∃ j, Valley w C D e j n k ∧ counts w C e j = counts w C e i := by
  obtain ⟨N,stable⟩ := h.live_segment D n
  have := p.span
  have := hard.pos
  have := h.strict.monotone (show 1 ≤ N+1 by omega)
  obtain ⟨t,u,l,_,raw,atU,tu,ut⟩ := F1Rows.meet h.best hard
    (late_of_hard p.hard p.live) (by omega) (e (N+1)+(segment A e i n).len)
  obtain ⟨j,_,eq,start,first_,lab⟩ :=
    h.read_segment le_rfl (h.step i).start raw (by omega)
  have atT : A.ends w t := by rw [← eq]; exact (h.step _).start
  have stop : u ≤ t := le_of_not_gt fun gt => (not_le_of_gt tu)
    (p.clean.2.2 _ _ atU atT gt)
  rcases stop.eq_or_lt with same|before
  · have high := (p.level (j+(n-1))).mp (by
      rwa [show j+(n-1)+1 = j+n by omega,eq,← same])
    rw [lab _ (by omega),term] at high
    omega
  have lo : ∀ r, r+1 < n → counts w C e (j+r) < k := by
    intro r small
    rw [lab _ (by omega)]
    exact low _ small
  change t-(e (i+n)-e i+A.len) < u at ut
  change e (N+1)+(e (i+n)-e i+A.len) ≤ t at l
  have atJ := h.return_mark first_ h.best.left.clean p (n := n)
    (fun r f => (lo r f).trans lt) (by omega) (by omega) atU
  have := h.strict.monotone (show N ≤ N+1 by omega)
  have := h.best.left.pos
  have late : N ≤ j := h.strict.le_iff_le.mp (by omega)
  exact ⟨j,⟨pn,stable _ late,by rwa [← atJ],(lab _ (by omega)).trans term,lo⟩,
    lab 0 (by omega)⟩
lemma five_impossible (two : cap w A R = 2) (down : Three w A C 2 v 1)
    (other : Three w C A (cap w C S) 2 v)
    (vp : 2 ≤ v) (gt : v < k) (lt : k < cap w C S)
    (live : (segment A e i 5).recurs w)
    (first_ : 0 < counts w C e i) (zero : counts w C e (i+3) = 0)
    (last : counts w C e (i+4) = k)
    (low : ∀ r, r+1 < 5 → counts w C e (i+r) < k) : False := by
  have hard := h.strict_five two down vp gt live first_ zero last low
  obtain ⟨D,p⟩ := h.high_mark (k := cap w C S) (by omega) le_rfl
  obtain ⟨j,q,f⟩ := h.attach_max p hard (by decide) last lt low
  have other' : Three w C A (cap w C S) (cap w A R) v := by rwa [two]
  obtain ⟨a,r,z⟩ := h.reference_valley p other' (by omega)
  have := h.valley_agree p q r (by omega) lt (by omega) (by omega)
  omega
end Stream
end Alternating

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L : ℤ} {e : ℕ → ℤ}
  {i j k v : ℕ} {xs : List ℕ}
lemma SeenRuns.at_five (p : SeenRuns w C A (k::2::v::2::v::xs))
    (h : Stream w A C R S B M L e) (N : ℕ) :
    ∃ i, N ≤ i ∧ counts w C e i = v ∧ counts w C e (i+1) = 0 ∧
      counts w C e (i+2) = v ∧ counts w C e (i+3) = 0 ∧ counts w C e (i+4) = k := by
  obtain ⟨t,lo,g,⟨f,⟨d,⟨c,⟨b,_,r1⟩,s1⟩,r2⟩,s2⟩,r3⟩ := p (e N+10*B)
  have := r1.span h.toBoth.flip
  have := r2.span h.toBoth.flip
  have := r3.span h.toBoth.flip
  have := s1.span h.toBoth
  have := s2.span h.toBoth
  obtain ⟨i,le,eq⟩ := h.locateA (i := N) r1.begins (by omega)
  subst b
  obtain ⟨q1,z1⟩ := h.run_span r1 s1
  subst d
  obtain ⟨q2,z2⟩ := h.run_span r2 s2
  subst g
  exact ⟨i,le,h.run_count r1,z1 1 (by omega) (by omega),
    h.run_count r2,z2 1 (by omega) (by omega),h.run_count r3⟩

theorem Middle.impossible (h : Middle w A C R S B M L v) : False := by
  have eq := h.interior_two
  subst v
  obtain ⟨k,gt,lt,p⟩ := h.second_split
  obtain ⟨e,s,_⟩ := initial_stream h.toBoth
  obtain ⟨N,stable⟩ := s.live_segment A 5
  obtain ⟨i,lo,a,b,c,d,f⟩ := p.at_five s N
  apply s.five_impossible h.two h.downA h.downC le_rfl gt lt (stable i lo) (by omega) d f
  intro r small
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl|rfl|rfl|rfl
  · exact a.trans_lt gt
  · exact b.trans_lt (by omega)
  · exact c.trans_lt gt
  exact d.trans_lt (by omega)

theorem no_mixed (h : Both w A C R S B M L) (p : TopChoice w A C R)
    (q : Preferred w C A (cap w C S) v) (big : 2 ≤ v) (lt : v < cap w C S) :
    False := (middle h p q big lt).impossible

theorem both_top (h : Both w A C R S B M L)
    (p : Preferred w A C (cap w A R) i) (q : Preferred w C A (cap w C S) j)
    (ip : 2 ≤ i) (jp : 2 ≤ j) : TopChoice w A C R ∧ TopChoice w C A S := by
  rcases p.le.eq_or_lt with eq|lt
  · subst i
    rcases q.le.eq_or_lt with eq|lt
    · subst j
      exact ⟨p,q⟩
    exact (no_mixed h p q jp lt).elim
  rcases q.le.eq_or_lt with eq|lt'
  · subst j
    exact (no_mixed h.flip q p ip lt).elim
  exact (no_both_interior h p q ip lt jp lt').elim
end Projection
end F1Rows
end

section
namespace F1Rows
open Alternating
namespace Projection
variable {w : Line} {A C : Marker} {R S : Row} {B M L t : ℤ} {i j : ℕ}
  {e : ℕ → ℤ} {x : ℕ → Bool} {y : ℕ → ℕ} {s d : Bool → ℤ}
namespace Signed
variable (h : Signed w A C R S B M L e x y s d)
include h

/- At least one direction must prefer a switch -/

lemma previous_room (ip : 0 < i) : (tag C A (x i)).len ≤ e i-e (i-1) := by
  have room := (h.step (i-1)).room (on_side h.toBoth (x (i-1))).best.toEndPair
  have eq := h.next (i-1)
  rw [Nat.sub_add_cancel ip] at room eq
  rw [eq]
  cases v : x (i-1) <;> rw [v] at room <;> exact room
lemma record (late : e 0 < t-d (x i))
    (o : Origin w (tag A C (x i)) (tag C A (x i)) B L (e i) (s (x i)) (d (x i)) t) :
    ∃ j, x i = x j ∧ Receipt w e (due e x s) (oldCut e x d) (fun r => y r = 1) B i j := by
  have := (h.fees (x i)).room
  have := (on_side h.toBoth (x i)).best.left.pos
  obtain ⟨_,edge⟩ := o.edge
  obtain ⟨j,eq,label⟩ := h.toRunLine.cover h.best.toEndPair edge (by omega)
  have old := h.step j
  rw [label,eq] at old
  obtain ⟨one,bound⟩ := o.marked (h.toRunLine.late j) old
  have start : oldCut e x d j = t-d (x i) := by unfold oldCut; rw [eq,label]
  have earlier := o.earlier
  have before := h.toRunLine.strict.lt_iff_lt.mp (eq.trans_lt earlier)
  refine ⟨j,label.symm,by omega,one,?_,?_⟩
  · rcases Nat.eq_zero_or_pos j with zero|pos
    · rw [start,zero]
      exact late.le
    have room := h.previous_room pos
    rw [label] at room
    omega
  rw [start]
  exact o.exit
lemma issues : ∃ n, ∀ i ≥ n, y i = 1 →
    ∃ j, x i = x j ∧ Receipt w e (due e x s) (oldCut e x d) (fun r => y r = 1) B i j := by
  have give (b : Bool) := (h.fees b).supply (on_side h.toBoth b) (e 0)
  choose T ready using give
  refine ⟨(max (T false) (T true) - e 0).toNat,?_⟩
  intro i hi one
  have l := h.toRunLine.grows i
  have late : T (x i) ≤ e i := by cases x i <;> omega
  have q := h.step i
  rw [one] at q
  obtain ⟨_,bound,o⟩ := ready _ late q
  exact h.record bound o

theorem impossible : False := by
  obtain ⟨n,pay⟩ := h.issues
  have := h.base
  have := h.start
  have := h.actual.bp
  have ledger : Ledger w e (due e x s) (oldCut e x d) (runCode x y) x
      (fun i => y i = 1) B n :=
    ⟨h.toRunLine.strict,by omega,h.spells,h.start_low,pay,
      fun _ _ a b => h.differs (by omega) (by omega),fun _ _ _ _ => h.common⟩
  exact ledger.impossible h.actual
end Signed

theorem no_both_top (h : Both w A C R S B M L)
    (p : TopChoice w A C R) (q : TopChoice w C A S) : False := by
  obtain ⟨_,_,_,_,_,v⟩ := signed_line h p q
  exact v.impossible

theorem no_both_self (h : Both w A C R S B M L)
    (p : Preferred w A C (cap w A R) i) (q : Preferred w C A (cap w C S) j)
    (ip : 2 ≤ i) (jp : 2 ≤ j) : False := by
  obtain ⟨l,r⟩ := both_top h p q ip jp
  exact no_both_top h l r

theorem one_switch (h : Both w A C R S B M L) : Switches w A C ∨ Switches w C A := by
  obtain ⟨i,p⟩ := preferred_exists h
  obtain ⟨j,q⟩ := preferred_exists h.flip
  have := p.pos
  have := q.pos
  by_cases a : i = 1
  · exact Or.inl ((p.one_iff h).mp a)
  by_cases b : j = 1
  · exact Or.inr ((q.one_iff h.flip).mp b)
  exact (no_both_self h p q (by omega) (by omega)).elim
end Projection
end F1Rows
end

theorem conclude :
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ),
    Alternating.BothSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L →
    F1Rows.Projection.SwitchesSpec w ⟨a,k⟩ ⟨c,l⟩ ∨ F1Rows.Projection.SwitchesSpec w ⟨c,l⟩ ⟨a,k⟩ := by
  intro w B M a k c l x y u v L path
  let A : Marker := ⟨a,k⟩
  let C : Marker := ⟨c,l⟩
  let R : Row := ⟨w,k,x,y⟩
  let S : Row := ⟨w,l,u,v⟩
  have h := (Alternating.Both.iff_spec w A C R S B M L).mpr path
  rcases F1Rows.Projection.one_switch h with left|right
  · exact Or.inl ((F1Rows.Projection.Switches.iff_spec w A C).mp left)
  exact Or.inr ((F1Rows.Projection.Switches.iff_spec w C A).mp right)

end OMA.CurlingR3H2R1H1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution354065 : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H2_R1.H1 := by
  exact OMA.CurlingR3H2R1H1.conclude
