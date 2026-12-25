import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3540882
import Conjectures.ArxivProblems.CurlingTermination.Part353904
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/354088, Apache-2.0. -/
namespace OMA.CurlingR3H2R1H3
namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma takeR (v : Routine w A e price y B (t+3)) (key : FirstAt w A e price (Q 2) X α)
    (low : y t = Q 1) (one : y (t+1) = Q 2) (two : y (t+2) = Q 2) :
    y (t+3) = X := by
  have ne : y (t+3) ≠ Q 2 := by
    intro eq
    obtain ⟨a,_,g⟩ := v.live 0
    apply h.literal.noCube h.actual h.basic (a+(t+1)) 1 (by omega)
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact ((g (t+1) (by omega)).trans one).trans ((g (t+2) (by omega)).trans two).symm
    exact ((g (t+2) (by omega)).trans two).trans ((g (t+3) (by omega)).trans eq).symm
  refine h.sameChoice (h.firstAt v.live v.least ne ?_) key
  intro a i l p s f q r d
  have := v.localize d
  subst q
  have ex := h.localExit d low one two
  exact ⟨by rw [show a+(t+3)-1 = a+(t+2) by omega,d.agree _ (by omega),two],
    (h.low.exitD ex).1⟩
lemma noPartialD (v : F3Trace.Window w A e t l p s f B q 1)
    (d : spanLabel e (t-q) = Q 1)
    (scope : counts w C e t ≤ 2 ∨ counts w C e t = cap w C S) : False := by
  have := h.low.smallCount d
  have rise := h.partial_target v (by omega)
  have hit := (h.rank.lower _ _).mpr ⟨s,v.fork⟩
  rcases scope with small|top
  · rw [h.atCount (i := t) (n := 2) (by omega) (by omega)] at hit
    exact hit.not_ge (h.minimum _)
  obtain ⟨j,_,win⟩ := h.head 0
  have max_ := h.atCount top (h.pos.trans h.high)
  have := forkUnique (h.nw max_ win) (forkChain v.fork (h.low.dw d win))
  have := h.early
  omega
lemma afterWD (v : Routine w A e price y B (t+2)) (scope : RangeAt w C S e 2 (y (t+2)))
    (win : y t = Q 2) (d : y (t+1) = Q 1) : y (t+2) = Q 2 := by
  by_contra ne
  obtain ⟨a,i,l,p,s,f,r,_,u⟩ := h.endWinner v ne
  have := h.singleTag u (by rw [d,win]; exact h.low.shortGap.ne')
  subst r
  exact h.noPartialD u.win (by rw [show a+(t+2)-1 = a+(t+1) by omega,u.agree _ (by omega),d])
    (scope _ (u.agree _ le_rfl))
end ExtendedLow
end Alternating

namespace CurlingWheel
open CurlingWords CurlingCycle
def track (b : Seq) (n N W D : ℕ) : Seq := fun i =>
  if i = 0 then N else if i = 1 then W else face b n W D (phase n 2 i)

structure Track (b : Seq) (n N W D : ℕ) : Prop where
  plan : Plan b n (if n = 0 then 1 else 0) D W D
  high : W < N
  first : D < N
  away : ∀ i, i ≤ n → b i ≠ N
variable {b y : Seq} {n N W D i j t q r : ℕ}
namespace Track
variable (h : Track b n N W D)
include h
lemma unique (pos : 0 < i) : track b n N W D i ≠ N := by
  rw [track,ite_eq_right pos.ne']
  split
  · exact h.high.ne
  unfold face
  split_ifs with lo
  · exact h.away _ lo
  · exact h.first.ne
  exact h.high.ne
lemma notRun (pos : 0 < i) (hi : i+2 < 3*(n+6)) (x : track b n N W D i = W)
    (u : track b n N W D (i+1) = W) (z : track b n N W D (i+2) = W) : False := by
  by_cases one : i = 1
  · subst i
    have start : track b n N W D 2 = b 0 := by
      rw [track,ite_eq_right (by omega),ite_eq_right (by omega),face,
        show phase n 2 2 = 0 by unfold phase; split_ifs <;> omega,ite_eq_left (by omega)]
    exact (h.plan.away 0 (by omega)).1 (start.symm.trans u)
  have f (k : ℕ) (lo : i ≤ k) (le : k ≤ i+2) (eq : track b n N W D k = W) :
      phase n 2 k = n+1 ∨ phase n 2 k = n+2 ∨
      phase n 2 k = n+4 ∨ phase n 2 k = n+5 := by
    rw [track,ite_eq_right (by omega),ite_eq_right (by omega)] at eq
    have lim : phase n 2 k < n+6 := phase_size (by omega)
    exact h.plan.atW (by omega) eq
  have := f i le_rfl (by omega) x
  have := f (i+1) (by omega) (by omega) u
  have := f (i+2) (by omega) le_rfl z
  have := phase_next (n := n) (show 2 ≤ i by omega) (by omega)
  have := phase_next (n := n) (show 2 ≤ i+1 by omega) (by omega)
  have : phase n 2 (i+1+1) = phase n 2 (i+2) := rfl
  omega
lemma same (pos : 0 < i) (hi : i+q < 3*(n+6)) (ne : track b n N W D i ≠ W)
    (eq : track b n N W D i = track b n N W D (i+q)) (big : 2 ≤ q)
    (fit : 3*q ≤ 3*(n+6)) : q = n+6 := by
  have : i ≠ 1 := by intro hit; subst i; exact ne rfl
  rw [track,ite_eq_right (by omega),ite_eq_right (by omega)] at ne eq
  rw [track,ite_eq_right (by omega),ite_eq_right (by omega)] at eq
  have f : phase n 2 i < n+6 := phase_size (by omega)
  have g : phase n 2 (i+q) < n+6 := phase_size (by omega)
  have := h.plan.same_face (by omega) (by omega) ne eq
  have := phase_at (n := n) (show 2 ≤ i by omega)
  have := phase_at (n := n) (show 2 ≤ i+q by omega)
  omega
end Track
end CurlingWheel

namespace CurlingWheel
open CurlingWords CurlingCycle
variable {b y : Seq} {n N W D i j t q r : ℕ}
namespace Track
variable (h : Track b n N W D)
include h
lemma window (stop : t < 3*(n+6)) (test : Test (track b n N W D) t q r) :
    q = n+6 ∧ t+1 = 3*(n+6) ∧ r = 1 ∧ track b n N W D (t-q) = D := by
  have := test.long
  have := test.tag
  have := test.fits
  have size : 3*q ≤ t+r := by
    by_contra! bad
    have eq : N = track b n N W D (0+q) := test.copies 0 (by omega) (by omega)
    exact h.unique (by omega : 0 < 0+q) eq.symm
  let a := t+1+r-3*q
  have sa : 0 < a := by omega
  have first := test.copies a (by omega) (by omega)
  have second := test.copies (a+1) (by omega) (by omega)
  have step : q = n+6 := by
    by_cases one : track b n N W D a = W
    · by_cases two : track b n N W D (a+1) = W
      · have third := h.notRun sa (by omega) one two
        by_cases eq : q = 2
        · subst q
          exact (third (first.symm.trans one)).elim
        exact h.same (i := a+2) (by omega) (by omega) third
          (test.copies _ (by omega) (by omega)) test.long (by omega)
      exact h.same (by omega) (by omega) two second test.long (by omega)
    exact h.same sa (by omega) one first test.long (by omega)
  refine ⟨step,by omega,by omega,?_⟩
  rw [track,ite_eq_right (by omega),ite_eq_right (by omega),face,
    show phase n 2 (t-q) = n+3 by unfold phase; split_ifs <;> omega,
    ite_eq_right (by omega),ite_eq_left rfl]
omit h in
lemma repeats (pos : 0 < i) (hi : i < 2*(n+6)) :
    track b n N W D i = track b n N W D (i+(n+6)) := by
  by_cases one : i = 1
  · subst i
    change W = track b n N W D (1+(n+6))
    rw [track,ite_eq_right (by omega),ite_eq_right (by omega),face,
      show phase n 2 (1+(n+6)) = n+5 by unfold phase; split_ifs <;> omega,
      ite_eq_right (by omega),ite_eq_right (by omega)]
  unfold track
  rw [ite_eq_right pos.ne',ite_eq_right one,ite_eq_right (by omega),ite_eq_right (by omega),
    phase_step (by omega) (by omega)]
omit h in
lemma middle : track b n N W D (n+6) = W := by
  rw [track,ite_eq_right (by omega),ite_eq_right (by omega),face,
    show phase n 2 (n+6) = n+4 by unfold phase; split_ifs <;> omega,
    ite_eq_right (by omega),ite_eq_right (by omega)]
end Track
end CurlingWheel

namespace CurlingWheel.Track
open CurlingWords
variable {b y : Seq} {n N W D t : ℕ}
lemma look (lo : 2+n+1 ≤ t) (stop : t < 3*(n+6))
    (prefix_ : ∀ i, i < t → y i = track b n N W D i)
    (k j : ℕ) (pos : 0 < k) (past : k < t) (fit : j < n+6)
    (step : j+k = phase n 2 t ∨ j+k = n+6+phase n 2 t) :
    y (t-k) = face b n W D j := by
  have u := phase_at (n := n) (show 2 ≤ t by omega)
  by_cases one : t-k = 1
  · have jlast : j = n+5 := by omega
    rw [one,prefix_ _ (by omega)]
    change W = face b n W D j
    rw [jlast,face,ite_eq_right (by omega),ite_eq_right (by omega)]
  have early : 2 ≤ t-k := by omega
  have a := phase_at (n := n) early
  have s : phase n 2 (t-k) < n+6 := phase_size (by omega)
  rw [prefix_ _ (by omega),track,ite_eq_right (by omega),ite_eq_right (by omega),
    show phase n 2 (t-k) = j by omega]
lemma read (lo : 2+n+1 ≤ t) (stop : t < 3*(n+6))
    (prefix_ : ∀ i, i < t → y i = track b n N W D i)
    (rule : Moves b y n W D t) : y t = track b n N W D t := by
  have large := phase_at (n := n) (show 2 ≤ t by omega)
  have size := phase_size (n := n) (δ := 2) (i := t) (by omega)
  have seen := look lo stop prefix_
  have letter (k j : ℕ) (pos : 0 < k) (past : k < t) (small : j ≤ n)
      (hit : j+k = phase n 2 t ∨ j+k = n+6+phase n 2 t) :
      y (t-k) = b j := by rw [seen k j pos past (by omega) hit,face,ite_eq_left small]
  have low (k j : ℕ) (pos : 0 < k) (past : k < t)
      (fit : n < j ∧ j < n+6 ∧ j ≠ n+3)
      (hit : j+k = phase n 2 t ∨ j+k = n+6+phase n 2 t) :
      y (t-k) = W := by
    rw [seen k j pos past (by omega) hit,face,ite_eq_right (by omega),ite_eq_right fit.2.2]
  have middle (k : ℕ) (pos : 0 < k) (past : k < t)
      (hit : n+3+k = phase n 2 t ∨ n+3+k = n+6+phase n 2 t) :
      y (t-k) = D := by
    rw [seen k (n+3) pos past (by omega) hit,face,ite_eq_right (by omega),ite_eq_left rfl]
  rw [track,ite_eq_right (by omega),ite_eq_right (by omega),face]
  rcases Nat.eq_zero_or_pos (phase n 2 t) with z|p
  · rw [ite_eq_left (by omega),z]
    exact rule.dww (by omega) (middle 3 (by omega) (by omega) (by omega))
      (low 2 (n+4) (by omega) (by omega) (by omega) (by omega))
      (low 1 (n+5) (by omega) (by omega) (by omega) (by omega))
  by_cases le : phase n 2 t ≤ n
  · rw [ite_eq_left le]
    have step := rule.self (phase n 2 t-1) (by omega) (by omega)
      (letter 1 _ (by omega) (by omega) (by omega) (by omega))
    rwa [Nat.sub_add_cancel p] at step
  rw [ite_eq_right le]
  by_cases hit : phase n 2 t = n+3
  · rw [ite_eq_left hit]
    exact rule.jww (by omega) (letter 3 n (by omega) (by omega) le_rfl (by omega))
      (low 2 (n+1) (by omega) (by omega) (by omega) (by omega))
      (low 1 (n+2) (by omega) (by omega) (by omega) (by omega))
  rw [ite_eq_right hit]
  rcases (show phase n 2 t = n+1 ∨ phase n 2 t = n+2 ∨
      phase n 2 t = n+4 ∨ phase n 2 t = n+5 by omega) with a|a|a|a
  · exact rule.last (by omega) (letter 1 n (by omega) (by omega) le_rfl (by omega))
  · exact rule.jw (by omega) (letter 2 n (by omega) (by omega) le_rfl (by omega))
      (low 1 (n+1) (by omega) (by omega) (by omega) (by omega))
  · exact rule.wd (by omega) (low 2 (n+2) (by omega) (by omega) (by omega) (by omega))
      (middle 1 (by omega) (by omega) (by omega))
  exact rule.dw (by omega) (middle 2 (by omega) (by omega) (by omega))
    (low 1 (n+4) (by omega) (by omega) (by omega) (by omega))
end CurlingWheel.Track

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel

structure Passage (w : Line) (A C : Marker) (e : ℕ → ℤ) (price Q b : Seq)
    (J n N : ℕ) (α : ℤ) : Prop extends Track b n N (Q 2) (Q 1) where
  finish : b n = J
  key : FirstAt w A e price (Q 2) (b 0) α
  path : ∀ k, k < n → ∀ i, spanLabel e i = b k → spanLabel e (i+1) = b (k+1)
  self : ∀ k, k ≤ n → ∀ i, spanLabel e i = b k → counts w C e i = 0
  start : CurlingWords.Triple (spanLabel e) N (Q 2) (b 0)
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {b : Seq} {n : ℕ}
lemma Passage.seed {N : ℕ} (c : Passage w A C e price Q b J n N α) :
    Often (spanLabel e) (track b n N (Q 2) (Q 1)) (2+n+1) := by
  intro m
  obtain ⟨i,le,top,win,start⟩ := c.start m
  have walk (k : ℕ) (hi : k ≤ n) : spanLabel e (i+2+k) = b k := by
    induction k with
    | zero => exact start
    | succ k ih => exact c.path k (by omega) _ (ih (by omega))
  refine ⟨i,le,?_⟩
  intro k hi
  rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl|rfl|lo
  · exact top
  · exact win
  rw [track,ite_eq_right (by omega),ite_eq_right (by omega),face,
    show phase n 2 k = k-2 by unfold phase; split_ifs <;> omega,ite_eq_left (by omega)]
  have cp := walk (k-2) (by omega)
  rwa [show i+2+(k-2) = i+k by omega] at cp
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma passage : ∃ b n, Passage w A C e price Q b J n (Q (cap w C S)) α := by
  obtain ⟨X,start,key,self⟩ := h.firstR
  obtain ⟨i,_,_,_,hit⟩ := start 0
  obtain ⟨n,x⟩ := h.block h.peak (self _ hit)
  have diff := h.low.shortGap
  have high := h.order h.pos h.high le_rfl
  have plan : Plan (blockWord e (i+2)) n (if n = 0 then 1 else 0) (Q 1) (Q 2) (Q 1) := by
    refine ⟨?_,diff.ne,?_,?_⟩
    · split_ifs
      · exact Or.inl ⟨by omega,rfl,diff.ne⟩
      exact Or.inr ⟨by omega,rfl,rfl⟩
    · intro k le
      have := x.self k le
      change spanLabel e (i+2+k) ≠ Q 2 ∧ spanLabel e (i+2+k) ≠ Q 1
      exact ⟨fun eq => by have := h.winner eq; omega,
        fun eq => by have := h.low.smallCount eq; omega⟩
    intro a b l r same
    change spanLabel e (i+2+a) = spanLabel e (i+2+b) at same
    rcases lt_trichotomy a b with lt|eq|gt
    · exact ((x.before lt r).ne (congrArg price same)).elim
    · exact eq
    exact ((x.before gt l).ne (congrArg price same.symm)).elim
  rw [← hit] at key start
  refine ⟨blockWord e (i+2),n,⟨plan,high,diff.trans high,?_⟩,x.last,key,?_,?_,start⟩
  · intro k le eq
    have := x.self k le
    have := h.top_count (i := i+2+k) eq
    have := h.high
    omega
  · intro k lt j eq
    have ne : spanLabel e (i+2+k) ≠ J :=
      fun bad => (x.before lt le_rfl).ne (congrArg price (bad.trans x.last.symm))
    exact (h.unique_next h.peak (x.self k lt.le) ne eq.symm).symm
  intro k le j eq
  exact (h.count_unique (j := i+2+k) eq).trans (x.self k le)
end ExtendedLow
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {b : Seq} {n : ℕ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma trackSmall (c : Passage w A C e price Q b J n (Q (cap w C S)) α)
    (pos : 0 < k)
    (eq : spanLabel e i = track b n (Q (cap w C S)) (Q 2) (Q 1) k) :
    counts w C e i ≤ 2 := by
  rw [track,ite_eq_right pos.ne'] at eq
  split at eq
  · exact (h.winner eq).le
  unfold face at eq
  split_ifs at eq with lo
  · rw [c.self _ lo i eq]
    omega
  · rw [h.low.smallCount eq]
    omega
  exact (h.winner eq).le
lemma trackScope (c : Passage w A C e price Q b J n (Q (cap w C S)) α)
    (pre : ∀ k, k < t → y k = track b n (Q (cap w C S)) (Q 2) (Q 1) k)
    (lo : 2 ≤ t) (live : Often (spanLabel e) y (t+1)) :
    RangeAt w C S e 2 (y t) := by
  intro i eq
  rcases le_or_gt (counts w C e i) 2 with le|gt
  · exact Or.inl le
  right
  apply h.valley_end gt lo
  intro m
  obtain ⟨a,late,g⟩ := live m
  have top : spanLabel e a = Q (cap w C S) := (g 0 (by omega)).trans (pre 0 (by omega))
  have win : spanLabel e (a+1) = Q 2 := (g 1 (by omega)).trans (pre 1 (by omega))
  refine ⟨a,late,h.top_count top,by rw [h.winner win]; omega,
    h.count_unique ((g t (by omega)).trans eq.symm),?_⟩
  intro j pos hi
  exact h.trackSmall c pos ((g j (by omega)).trans (pre j hi))
lemma trackLocal (c : Passage w A C e price Q b J n (Q (cap w C S)) α)
    (pre : ∀ k, k < t → y k = track b n (Q (cap w C S)) (Q 2) (Q 1) k)
    (stop : t < 3*(n+6)) (scope : RangeAt w C S e 2 (y t))
    (v : Bid w A e (spanLabel e) y a t i l p s f B q r) : q = 1 := by
  by_contra! bad
  have := v.positive
  have test := v.test h.literal (by omega)
  have obs : CurlingCycle.Test (track b n (Q (cap w C S)) (Q 2) (Q 1)) t q r := by
    refine ⟨test.tag,test.long,test.fits,?_⟩
    intro k lo hi
    rw [← pre k (by omega),← pre (k+q) hi]
    exact test.copies k lo hi
  obtain ⟨size,last,rfl,d⟩ := c.toTrack.window stop obs
  refine h.noPartialD v.win ?_ (scope _ (v.agree _ le_rfl))
  rw [show a+t-q = a+(t-q) by omega,v.agree _ (by omega),pre _ (by omega),d]
end ExtendedLow
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {b : Seq} {n : ℕ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h
lemma moves (c : Passage w A C e price Q b J n (Q (cap w C S)) α)
    (v : Routine w A e price y B t) (scope : RangeAt w C S e 2 (y t)) :
    Moves b y n (Q 2) (Q 1) t := by
  have short : b n < Q 2 := by rw [c.finish]; exact h.short_self
  constructor
  · intro k lt le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+1 := ⟨t-1,by omega⟩
    rw [Nat.add_sub_cancel]
    intro eq
    obtain ⟨a,_,copy⟩ := v.live 0
    have atK := c.path k lt (a+j) ((copy j (by omega)).trans eq)
    rw [← copy (j+1) (by omega),← Nat.add_assoc]
    exact atK
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+1 := ⟨t-1,by omega⟩
    rw [Nat.add_sub_cancel,c.finish]
    exact h.nextGreatest h.peak v
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
    rw [show j+2-2 = j by omega,show j+2-1 = j+1 by omega]
    exact fun eq => h.nextShort v (by rw [eq]; exact short)
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
    rw [show j+2-2 = j by omega,show j+2-1 = j+1 by omega]
    exact fun eq => h.nextShort v (by rw [eq]; exact h.low.shortGap)
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+2 := ⟨t-2,by omega⟩
    rw [show j+2-2 = j by omega,show j+2-1 = j+1 by omega]
    exact h.afterWD v scope
  · intro le
    obtain ⟨j,rfl⟩ : ∃ j, t = j+3 := ⟨t-3,by omega⟩
    rw [show j+3-3 = j by omega,show j+3-2 = j+1 by omega,show j+3-1 = j+2 by omega,c.finish]
    exact h.low.nextD v
  intro le
  obtain ⟨j,rfl⟩ : ∃ j, t = j+3 := ⟨t-3,by omega⟩
  rw [show j+3-3 = j by omega,show j+3-2 = j+1 by omega,show j+3-1 = j+2 by omega]
  exact h.takeR v c.key
lemma trackLive (c : Passage w A C e price Q b J n (Q (cap w C S)) α) :
    Often (spanLabel e) (track b n (Q (cap w C S)) (Q 2) (Q 1)) (3*(n+6)) := by
  obtain ⟨z,live,start,cheap⟩ := c.seed.walk h.finite price (k := 3*(n+6)) (by omega)
  apply live.change
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro stop
    by_cases small : t < 2+n+1
    · exact start _ small
    have pre : ∀ k, k < t → z k = track b n (Q (cap w C S)) (Q 2) (Q 1) k :=
      fun k lt => ih _ lt (by omega)
    have seen := live.shortenWord (show t+1 ≤ 3*(n+6) by omega)
    have scope := h.trackScope c pre (by omega) seen
    have v : Routine w A e price z B t :=
      ⟨seen,cheap t (by omega) stop,
        fun {_ _ _ _ _ _ _ _} d => h.trackLocal c pre stop scope d⟩
    exact Track.read (by omega) stop pre (h.moves c v scope)
end ExtendedLow
end Alternating

namespace CurlingSeven
open CurlingWords CurlingCycle
def seven (X W J D N d : ℕ) : Seq := fun i =>
  if i = 0 then X else if (i+d) % 7 = 0 then N else if (i+d) % 7 = 3 then J
  else if (i+d) % 7 = 6 then D else W

structure Rhythm (W J D N : ℕ) : Prop where
  small : J < D
  mid : D < W
  big : W < N
variable {X W J D N d i t q r : ℕ}
lemma repeats (pos : 0 < i) :
    seven X W J D N d i = seven X W J D N d (i+7) := by
  unfold seven
  rw [ite_eq_right pos.ne',ite_eq_right (show i+7 ≠ 0 by omega),show (i+7+d) % 7 = (i+d) % 7 by omega]
namespace Rhythm
variable (h : Rhythm W J D N)
include h
lemma aligned (pos : 0 < i)
    (eq : seven X W J D N d i = seven X W J D N d (i+q)) :
    q % 7 = 0 ∨ ((i+d) % 7 ≠ 0 ∧ (i+d) % 7 ≠ 3 ∧ (i+d) % 7 ≠ 6 ∧
      (i+q+d) % 7 ≠ 0 ∧ (i+q+d) % 7 ≠ 3 ∧ (i+q+d) % 7 ≠ 6) := by
  obtain ⟨_,_,_⟩ := h
  unfold seven at eq
  rw [ite_eq_right pos.ne',ite_eq_right (show i+q ≠ 0 by omega)] at eq
  split_ifs at eq <;> omega
lemma positive (stop : t ≤ 21) (lb : 3*q ≤ t+r)
    (test : Test (seven X W J D N d) t q r) :
    q = 7 ∧ 21 ≤ t+r := by
  have := test.tag
  have := test.long
  let a := t+1+r-3*q
  have one := h.aligned (by omega : 0 < a) (test.copies a (by omega) (by omega))
  have two := h.aligned (by omega : 0 < a+1) (test.copies (a+1) (by omega) (by omega))
  by_cases small : q = 2
  · omega
  have three := h.aligned (by omega : 0 < a+2) (test.copies (a+2) (by omega) (by omega))
  omega
lemma window (stop : t ≤ 21)
    (phase : (d = 0 ∧ W < X ∧ (X ≠ N ∨ t ≤ 7)) ∨ (d = 2 ∧ X = D) ∨ (d = 6 ∧ X ≠ D))
    (test : Test (seven X W J D N d) t q r) :
    (q = 7 ∧ 21 ≤ t+r) ∨ (d = 6 ∧ q = 2 ∧ t = 3 ∧ r = 1) := by
  by_cases lb : 3*q ≤ t+r
  · exact Or.inl (h.positive stop lb test)
  have := test.fits
  have := test.tag
  have := test.long
  have eq := test.copies 0 (by omega) (by omega)
  rw [Nat.zero_add,seven,ite_eq_left rfl,seven,ite_eq_right (show q ≠ 0 by omega)] at eq
  have := h.small
  have := h.mid
  have := h.big
  right
  by_cases fit : 1+q < t
  · have one := h.aligned (by omega : 0 < 1) (test.copies 1 (by omega) fit)
    rcases phase with ⟨rfl,_,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> split_ifs at eq <;> omega
  rcases phase with ⟨rfl,_,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> split_ifs at eq <;> omega
end Rhythm
end CurlingSeven

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSeven

structure Linked (w : Line) (A C : Marker) (R S : Row) (B M L : ℤ)
    (e : ℕ → ℤ) (price Q : Seq) (J : ℕ) (α β : ℤ) : Prop
    extends Plain w A C R S B M L e price Q J α β where
  route : FirstAt w A e price (Q 1) (Q (cap w C S)) (2*(Q 1 : ℤ)-((Q 2 : ℤ)-α))
  longD : (Q 1 : ℤ) < (Q 2 : ℤ)-α
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Plain
variable (h : Plain w A C R S B M L e price Q J α β)
include h
lemma rhythm : Rhythm (Q 2) J (Q 1) (Q (cap w C S)) :=
  ⟨h.shorterJ (by omega) (by have := h.high; omega),h.low.shortGap,h.order h.pos h.high le_rfl⟩
lemma afterWD (v : Routine w A e price y B (t+2))
    (win : y t = Q 2) (d : y (t+1) = Q 1) :
    FirstAt w A e price (Q 1) (y (t+2)) (2*(Q 1 : ℤ)-((Q 2 : ℤ)-α)) ∧
    ∃ k, 2 < k ∧ k ≤ cap w C S ∧ y (t+2) = Q k := by
  have ne : y (t+2) ≠ Q 2 := by
    intro hit
    have pair := v.live.pair (i := t+1) (by omega)
    change Pair (spanLabel e) (y (t+1)) (y (t+2)) at pair
    rw [d,hit] at pair
    exact h.noDW pair
  have diff : y t ≠ Q 1 := by rw [win]; exact h.low.shortGap.ne'
  constructor
  · refine h.firstAt v.live v.least ne (fun {_ _ _ _ _ _ _ _} b =>
      h.singleLag v d diff ?_ b)
    intro a one two
    have cp := h.low.kD two (j := a) (by rw [h.winner (one.trans win)]; omega)
    rw [show 2*(Q 1 : ℤ)-(2*(Q 1 : ℤ)-((Q 2 : ℤ)-α)) = (Q 2 : ℤ)-α by omega]
    exact cp.swapEnds
  obtain ⟨a,i,l,p,s,f,r,_,b⟩ := h.endWinner v ne
  have := h.singleTag b (by rwa [d])
  subst r
  have low := h.low.smallCount ((b.agree (t+1) (by omega)).trans d)
  have rise := h.partial_target b.win (by
    rw [show a+(t+2)-1 = a+(t+1) by omega,low]
    omega)
  rw [show a+(t+2)-1 = a+(t+1) by omega,low] at rise
  have eq := (b.agree _ le_rfl).symm.trans (h.names _ (by omega : 0 < counts w C e (a+(t+2))))
  have : counts w C e (a+(t+2)) ≠ 2 := by intro same; rw [same] at eq; exact ne eq
  exact ⟨_,by omega,h.count_bound _,eq⟩
lemma testSeven {d : ℕ} (stop : t ≤ 21)
    (phase : (d = 0 ∧ Q 2 < X ∧ (X ≠ Q (cap w C S) ∨ t ≤ 7)) ∨
      (d = 2 ∧ X = Q 1) ∨ (d = 6 ∧ X ≠ Q 1))
    (pre : ∀ k, k < t → y k = seven X (Q 2) J (Q 1) (Q (cap w C S)) d k)
    (v : Bid w A e (spanLabel e) y a t i l p s f B q r) (big : 2 ≤ q) :
    (q = 7 ∧ 21 ≤ t+r) ∨ (d = 6 ∧ q = 2 ∧ t = 3 ∧ r = 1) := by
  have test := v.test h.literal big
  apply h.rhythm.window stop phase
  refine ⟨test.tag,test.long,test.fits,?_⟩
  intro k lo hi
  rw [← pre k (by omega),← pre (k+q) hi]
  exact test.copies k lo hi
end Plain
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Plain
variable (h : Plain w A C R S B M L e price Q J α β)
include h
lemma openSeven (v : Routine w A e price y B t) (lo : 2 ≤ t) (hi : t ≤ 6)
    (gt : 2 < k) (le : k ≤ cap w C S)
    (pre : ∀ i, i < t → y i = seven (Q k) (Q 2) J (Q 1) (Q (cap w C S)) 0 i) :
    y t = seven (Q k) (Q 2) J (Q 1) (Q (cap w C S)) 0 t := by
  rcases (show t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 by omega) with
    rfl|rfl|rfl|rfl|rfl
  · refine h.nextW (t := 0) v ?_ (pre 1 (by omega))
    rw [pre 0 (by omega)]
    exact (h.order h.pos gt le).ne'
  · exact h.nextJ (t := 0) v.live gt le (pre 0 (by omega)) (pre 1 (by omega))
      (pre 2 (by omega))
  · exact h.nextGreatest (t := 3) h.peak v (pre 3 (by omega))
  · refine h.nextW (t := 3) v ?_ (pre 4 (by omega))
    rw [pre 3 (by omega)]
    exact h.short_self.ne
  exact h.low.nextD (t := 3) v (pre 3 (by omega)) (pre 4 (by omega)) (pre 5 (by omega))
lemma link : Linked w A C R S B M L e price Q J α β := by
  obtain ⟨z,live,agree,cheap⟩ := (often_pair h.follows_top).walk h.finite price (k := 8)
    (by omega)
  let u := seven (Q (cap w C S)) (Q 2) J (Q 1) (Q (cap w C S)) 0
  have easy (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 7) (pre : ∀ i, i < n → z i = u i) :
      Routine w A e price z B n := by
    refine ⟨live.shortenWord (by omega),cheap n lo (by omega),?_⟩
    intro a i l p s f q r b
    by_contra! bad
    have := b.tag
    have := b.positive
    have test := h.testSeven (d := 0) (X := Q (cap w C S)) (by omega)
      (Or.inl ⟨rfl,h.rhythm.big,Or.inr hi⟩) pre b (by omega)
    omega
  have pre : ∀ t, t < 7 → z t = u t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro hi
      rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl|rfl|lo
      · exact agree 0 (by omega)
      · exact agree 1 (by omega)
      have eq : ∀ k, k < t → z k = u k := fun k lt => ih _ lt (by omega)
      exact h.openSeven (easy t lo hi.le eq) lo (by omega) h.high le_rfl eq
  obtain ⟨route,k,gt,le,last⟩ := h.afterWD (t := 5) (easy 7 (by omega) le_rfl pre)
    (pre 5 (by omega)) (pre 6 (by omega))
  have eq := h.wordValley live (a := 0) (b := 7) (by omega) (by omega)
    (pre 0 (by omega)) (pre 1 (by omega)) (by
      intro i pos hi
      have win : Below Q 2 J (Q 2) := Or.inr ⟨2,by omega,le_rfl,rfl⟩
      rw [pre _ hi]
      rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
        rfl|rfl|rfl|rfl|rfl|rfl
      · exact win
      · exact win
      · exact Or.inl rfl
      · exact win
      · exact win
      exact Or.inr ⟨1,by omega,by omega,rfl⟩) gt le last
  change FirstAt w A e price (Q 1) (z 7) _ at route
  change z 7 = Q k at last
  rw [last,eq] at route
  refine ⟨h,route,?_⟩
  obtain ⟨_,_,_,small,fo⟩ := route.rises
  have := h.labelSize small
  have := fo.before
  omega
end Plain
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma nd (n : spanLabel e i = Q (cap w C S)) (d : spanLabel e j = Q 1) :
    ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) (2*(Q 1 : ℤ)-((Q 2 : ℤ)-α)) := by
  obtain ⟨_,_,x,y,v⟩ := h.route.rises
  exact h.relocate v (x.trans n.symm) (y.trans d.symm)
lemma atMax (cmp : spanLabel e j = Q (cap w C S)) (pos : 0 < counts w C e i)
    (scope : counts w C e i ≤ 2 ∨ counts w C e i = cap w C S)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s) : False := by
  rcases (show counts w C e i = 1 ∨ counts w C e i = 2 ∨
      counts w C e i = cap w C S by omega) with one|two|top
  · exact forkOpposite fo (h.nd cmp (h.atCount one (by omega)))
  · have := (h.rank.lower j i).mpr ⟨s,fo⟩
    rw [h.atCount two h.pos] at this
    exact this.not_ge (h.minimum j)
  exact h.literal.different fo ((h.atCount top (by omega)).trans cmp.symm)
lemma noN (v : F3Trace.Window w A e t l p s f B q r)
    (scope : counts w C e t ≤ 2 ∨ counts w C e t = cap w C S)
    (cmp : spanLabel e (t-q) = Q (cap w C S)) : False := by
  rcases v.clip with ⟨rfl,_⟩|⟨rfl,_⟩
  · have := v.fits
    have cp := v.completeFrom h.actual h.basic rfl (u := t-3*q) (by omega)
    have top := h.top_count cmp
    have lt : counts w C e (t-3*q) < counts w C e (t-q) := by
      have := h.count_bound (t-3*q)
      by_contra! ge
      have eq := h.atCount (show counts w C e (t-3*q) = cap w C S by omega)
        (h.pos.trans h.high)
      exact h.literal.extended cp (by have := v.fork.nn; omega) (eq.trans cmp.symm)
    have := h.restShort lt cp.copy
    have := h.high
    exact h.atMax cmp (h.positiveChoice (by omega) (by omega) v.fork) scope v.fork
  exact h.noMax v cmp
lemma noW (v : F3Trace.Window w A e t l p s f B q 1)
    (scope : counts w C e t ≤ 2 ∨ counts w C e t = cap w C S)
    (cmp : spanLabel e (t-q) = Q 2) : False := by
  have mid := h.winner cmp
  have := h.partial_target v (by omega)
  have top := h.atCount (show counts w C e t = cap w C S by omega)
    (h.pos.trans h.high)
  obtain ⟨i,_,d⟩ := h.counted (n := 1) (by omega) (by have := h.high; omega) 0
  have := forkUnique v.fork (forkChain (h.nd top d) (h.low.dw d cmp))
  have := h.labelSize cmp
  have := h.low.early
  have := (v.clip.resolve_left (by omega)).2
  have := v.back
  have := v.next
  omega
lemma noAlpha (z : 0 < counts w C e j)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) α) : False := by
  have pos := h.positiveChoice z h.low.alpha fo
  obtain ⟨c,u⟩ := h.positive pos
  obtain ⟨b,v⟩ := h.positive z
  have := (h.low.location u).2
  have cp := direct_copy h.best.toBestPair u.out v.out α h.low.alpha.le (by omega)
  rw [fo.high,fo.low] at cp
  omega
end Linked
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {d : ℕ}
def SevenMode (Q : Seq) (m d X : ℕ) : Prop :=
  (d = 0 ∧ ∃ k, 2 < k ∧ k < m ∧ X = Q k) ∨
  (m = 3 ∧ ((d = 2 ∧ X = Q 1) ∨ (d = 6 ∧ X ≠ Q 1)))
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma nextN (v : Routine w A e price y B (t+2)) (u : y t = Q 2) (z : y (t+1) = Q 1) :
    y (t+2) = Q (cap w C S) := h.sameChoice (h.afterWD v u z).1 h.route
lemma laterSeven (v : Routine w A e price y B (t+4))
    (pre : ∀ k, k < t+4 → y k = seven X (Q 2) J (Q 1) (Q (cap w C S)) d k) :
    y (t+4) = seven X (Q 2) J (Q 1) (Q (cap w C S)) d (t+4) := by
  have wn (i : ℕ) (pos : 0 < i) (hi : i < t+4)
      (x : (i+d) % 7 ≠ 0) (z : (i+d) % 7 ≠ 3) (u : (i+d) % 7 ≠ 6) : y i = Q 2 := by
    rw [pre i hi,seven,ite_eq_right pos.ne',ite_eq_right x,ite_eq_right z,ite_eq_right u]
  have max_ (i : ℕ) (pos : 0 < i) (hi : i < t+4) (x : (i+d) % 7 = 0) :
      y i = Q (cap w C S) := by
    rw [pre i hi,seven,ite_eq_right pos.ne',ite_eq_left x]
  have j (i : ℕ) (pos : 0 < i) (hi : i < t+4) (x : (i+d) % 7 = 3) : y i = J := by
    rw [pre i hi,seven,ite_eq_right pos.ne',ite_eq_right (show (i+d) % 7 ≠ 0 by omega),ite_eq_left x]
  have low (i : ℕ) (pos : 0 < i) (hi : i < t+4) (x : (i+d) % 7 = 6) : y i = Q 1 := by
    rw [pre i hi,seven,ite_eq_right pos.ne',ite_eq_right (show (i+d) % 7 ≠ 0 by omega),
      ite_eq_right (show (i+d) % 7 ≠ 3 by omega),ite_eq_left x]
  rw [seven,ite_eq_right (show t+4 ≠ 0 by omega)]
  split_ifs with x z u
  · exact h.nextN (t := t+2) v (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (low _ (by omega) (by omega) (by omega))
  · exact h.nextJ (t := t+1) v.live h.high le_rfl (max_ _ (by omega) (by omega) (by omega))
      (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact h.low.nextD (t := t+1) v (j _ (by omega) (by omega) (by omega))
      (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
  rcases (show (t+4+d) % 7 = 1 ∨ (t+4+d) % 7 = 2 ∨ (t+4+d) % 7 = 4 ∨ (t+4+d) % 7 = 5
    by omega) with r|r|r|r
  · refine h.nextMax (t := t+2) v ?_ (max_ _ (by omega) (by omega) (by omega))
    rw [low (t+2) (by omega) (by omega) (by omega)]
    exact (h.rhythm.mid.trans h.rhythm.big).ne
  · refine h.nextW (t := t+2) v ?_ (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
    rw [max_ (t+2) (by omega) (by omega) (by omega)]
    exact h.rhythm.big.ne'
  · exact h.nextGreatest (t := t+3) h.peak v (j _ (by omega) (by omega) (by omega))
  refine h.nextW (t := t+2) v ?_ (wn _ (by omega) (by omega) (by omega) (by omega) (by omega))
  rw [j (t+2) (by omega) (by omega) (by omega)]
  exact h.short_self.ne
end Linked
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {d : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma closedW (src : spanLabel e a = Q 1) (win : spanLabel e j = Q 2)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (a+1)) (e (j+1)) (e (j+1)-e j-s)) : False := by
  have := h.winner win
  have := cp.unique (h.low.kD src (j := j) (by omega))
  have := h.labelSize win
  have : s = α := by omega
  subst s
  exact h.noAlpha (by omega) fo
lemma closedD (src : spanLabel e a ≠ Q 1) (mid : spanLabel e j = Q 1)
    (fo : ForkAt w A (e i) (e (i+1)) (e j) (e (j+1)) s)
    (cp : Restored w (e (a+1)) (e (j+1)) (e (j+1)-e j-s)) : False := by
  have := h.low.smallCount mid
  have := h.labelSize mid
  rcases lt_trichotomy (counts w C e a) 1 with low|eq|gt
  · have := cp.unique (h.low.kJ (h.sole a (by omega)) (j := j) (by omega))
    have := h.low.span
    have : s = α := by omega
    subst s
    exact h.noAlpha (by omega) fo
  · exact src (h.atCount eq (by omega))
  have := cp.unique (h.low.kD mid gt).swapEnds
  have := fo.nn
  have := h.longD
  omega
lemma smallScope (sm : cap w C S = 3) (n : ℕ) :
    counts w C e n ≤ 2 ∨ counts w C e n = cap w C S := by
  have := h.count_bound n
  omega
lemma lastSeven (mode : SevenMode Q (cap w C S) d X)
    (pre : ∀ i, i < 21 → y i = seven X (Q 2) J (Q 1) (Q (cap w C S)) d i)
    (live : Often (spanLabel e) y 22)
    (b : Bid w A e (spanLabel e) y a 21 i l p s f B 7 0) : False := by
  have cp := b.sourceC h.actual h.basic rfl (by omega)
  have fo := b.win.fork
  rw [show a+21-7 = a+14 by omega] at fo cp
  change Restored w (e (a+1)) (e (a+14+1)) (e (a+14+1)-e (a+14)-s) at cp
  have src : spanLabel e a = X := (b.agree 0 (by omega)).trans (pre 0 (by omega))
  have mid := (b.agree 14 (by omega)).trans (pre 14 (by omega))
  rcases mode with ⟨rfl,k,gt,lt,rfl⟩|⟨_,⟨rfl,rfl⟩|⟨rfl,diff⟩⟩
  · refine h.noN b.win ?_ (by rw [show a+21-7 = a+14 by omega]; exact mid)
    by_cases low : counts w C e (a+21) ≤ 2
    · exact Or.inl low
    right
    refine h.wordValley live (a := 14) (b := 21) (by omega) (by omega)
      (pre 14 (by omega)) (pre 15 (by omega)) ?_ (by omega) (h.count_bound _)
      ((b.agree 21 le_rfl).symm.trans (h.names _ (by omega)))
    intro k pos hi
    have win : Below Q 2 J (Q 2) := Or.inr ⟨2,by omega,le_rfl,rfl⟩
    rw [pre _ hi]
    rcases (show k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact win
    · exact win
    · exact Or.inl rfl
    · exact win
    · exact win
    exact Or.inr ⟨1,by omega,by omega,rfl⟩
  · exact h.closedW src mid fo cp
  exact h.closedD (by rwa [src]) mid fo cp
end Linked
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {d : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma partialSeven (mode : SevenMode Q (cap w C S) d X)
    (pre : ∀ i, i < t → y i = seven X (Q 2) J (Q 1) (Q (cap w C S)) d i)
    (lo : 20 ≤ t) (hi : t ≤ 21)
    (b : Bid w A e (spanLabel e) y a t i l p s f B 7 1) : False := by
  rcases mode with ⟨rfl,_⟩|⟨sm,⟨rfl,_⟩|⟨rfl,_⟩⟩
  · apply h.noHigh b.win (by omega)
    rw [show a+t-7+1 = a+(t-7+1) by omega,b.agree _ (by omega),pre _ (by omega)]
    rcases (show t = 20 ∨ t = 21 by omega) with rfl|rfl
    · exact Or.inr rfl
    exact Or.inl rfl
  · apply h.noW b.win (h.smallScope sm _)
    rw [show a+t-7 = a+(t-7) by omega,b.agree _ (by omega),pre _ (by omega)]
    rcases (show t = 20 ∨ t = 21 by omega) with rfl|rfl <;> rfl
  rcases (show t = 20 ∨ t = 21 by omega) with rfl|rfl
  · apply h.noW b.win (h.smallScope sm _)
    rw [show a+20-7 = a+13 by omega,b.agree _ (by omega),pre _ (by omega)]
    rfl
  apply h.noHigh b.win (by omega)
  right
  rw [show a+21-7+1 = a+15 by omega,b.agree _ (by omega),pre _ (by omega)]
  rfl
lemma sevenLocal (mode : SevenMode Q (cap w C S) d X)
    (pre : ∀ i, i < t → y i = seven X (Q 2) J (Q 1) (Q (cap w C S)) d i)
    (hi : t ≤ 21) (live : Often (spanLabel e) y (t+1))
    (b : Bid w A e (spanLabel e) y a t i l p s f B q r) : q = 1 := by
  have phase : (d = 0 ∧ Q 2 < X ∧ (X ≠ Q (cap w C S) ∨ t ≤ 7)) ∨
      (d = 2 ∧ X = Q 1) ∨ (d = 6 ∧ X ≠ Q 1) := by
    rcases mode with ⟨rfl,k,gt,lt,rfl⟩|⟨_,cases_⟩
    · exact Or.inl ⟨rfl,h.order h.pos gt lt.le,Or.inl ((h.order (h.pos.trans gt) lt le_rfl).ne)⟩
    exact Or.inr cases_
  by_contra! bad
  have := b.positive
  have := b.tag
  rcases h.testSeven hi phase pre b (by omega) with ⟨rfl,lim⟩|⟨rfl,rfl,rfl,rfl⟩
  · rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
    · have : t = 21 := by omega
      subst t
      exact h.lastSeven mode pre live b
    exact h.partialSeven mode pre (by omega) hi b
  apply h.noMax b.win
  rw [show a+3-2 = a+1 by omega,b.agree _ (by omega),pre _ (by omega)]
  rfl
end Linked
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingSeven
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
variable {d : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma sevenStep (mode : SevenMode Q (cap w C S) d X)
    (pre : ∀ i, i < t → y i = seven X (Q 2) J (Q 1) (Q (cap w C S)) d i)
    (lo : 2 ≤ t) (v : Routine w A e price y B t) :
    y t = seven X (Q 2) J (Q 1) (Q (cap w C S)) d t := by
  by_cases hi : 4 ≤ t
  · obtain ⟨a,rfl⟩ : ∃ a, t = a+4 := ⟨t-4,by omega⟩
    exact h.laterSeven v pre
  rcases mode with ⟨rfl,k,gt,lt,rfl⟩|⟨sm,⟨rfl,rfl⟩|⟨rfl,_⟩⟩
  · exact h.openSeven v lo (by omega) gt lt.le pre
  · rcases (show t = 2 ∨ t = 3 by omega) with rfl|rfl
    · exact h.nextGreatest (t := 1) h.peak v (pre 1 (by omega))
    refine h.nextW (t := 1) v ?_ (pre 2 (by omega))
    rw [pre 1 (by omega)]
    exact h.short_self.ne
  rcases (show t = 2 ∨ t = 3 by omega) with rfl|rfl
  · change y 2 = Q 2
    by_contra ne
    obtain ⟨a,i,l,p,s,f,r,_,b⟩ := h.endWinner v ne
    apply h.noN b.win (h.smallScope sm _)
    rw [show a+2-1 = a+1 by omega,b.agree _ (by omega),pre _ (by omega)]
    rfl
  refine h.nextW (t := 1) v ?_ (pre 2 (by omega))
  rw [pre 1 (by omega)]
  exact h.rhythm.big.ne'
lemma sevenBan (mode : SevenMode Q (cap w C S) d X)
    (start : Pair (spanLabel e) X (seven X (Q 2) J (Q 1) (Q (cap w C S)) d 1)) :
    False := by
  obtain ⟨z,live,agree,cheap⟩ := (often_pair start).walk h.finite price (k := 22) (by omega)
  have path : ∀ t, t < 22 → z t = seven X (Q 2) J (Q 1) (Q (cap w C S)) d t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro hi
      rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl|rfl|lo
      · exact agree 0 (by omega)
      · exact agree 1 (by omega)
      have pre : ∀ i, i < t → z i = seven X (Q 2) J (Q 1) (Q (cap w C S)) d i :=
        fun i lt => ih _ lt (by omega)
      have seen := live.shortenWord (show t+1 ≤ 22 by omega)
      exact h.sevenStep mode pre lo ⟨seen,cheap t lo hi,
        fun {_ _ _ _ _ _ _ _} b => h.sevenLocal mode pre (by omega) seen b⟩
  obtain ⟨a,_,copy⟩ := live.change path 0
  apply h.literal.noCube h.actual h.basic (a+1) 7 (by omega)
  intro k hi
  rw [Nat.add_assoc,Nat.add_assoc,copy _ (by omega),copy _ (by omega)]
  exact CurlingSeven.repeats (by omega)
lemma three : cap w C S = 3 := by
  have := h.high
  by_contra! bad
  exact h.sevenBan (d := 0) (X := Q 3) (Or.inl ⟨rfl,3,by omega,by omega,rfl⟩)
    (h.follows_high (n := 3) (by omega) (by omega))
lemma noDJ : ¬ Pair (spanLabel e) (Q 1) J :=
  fun v => h.sevenBan (d := 2) (X := Q 1) (Or.inr ⟨h.three,Or.inl ⟨rfl,rfl⟩⟩) v
lemma beforeN (pair : Pair (spanLabel e) X (Q (cap w C S))) : X = Q 1 := by
  by_contra bad
  exact h.sevenBan (d := 6) (X := X) (Or.inr ⟨h.three,Or.inr ⟨rfl,bad⟩⟩) pair
end Linked
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma afterJDD (zero : counts w C e i = 0) (x : spanLabel e (i+1) = Q 1)
    (y : spanLabel e (i+2) = Q 1) (pos : 0 < counts w C e (i+3)) : False := by
  have := h.low.smallCount x
  have := h.low.smallCount y
  have span := h.low.span
  have len := h.labelSize x
  have : e (i+1+1) = e (i+2) := rfl
  have cp := h.low.kJ (h.sole _ zero) (j := i+1) (by omega)
  rw [show (Q 2 : ℤ)-β = e (i+2)-e (i+1)-α by omega,
    show i+1+1 = i+2 by omega] at cp
  have low := cp.low
  rw [show e (i+2)-(e (i+2)-e (i+1)-α) = e (i+1)+α by omega] at low
  have fit := fitsOfLow h.actual cp.copy cp.pos cp.low
  obtain ⟨b,u⟩ := h.positive (i := i+1) (by omega)
  obtain ⟨c,v⟩ := h.positive (i := i+2) (by omega)
  obtain ⟨d,z⟩ := h.positive pos
  have lt := (h.low.location u).2
  have lim := (h.low.location v).2
  have ap := h.low.alpha
  have next := (direct_copy h.best.toBestPair u.out z.out α ap.le (by omega)).symm.trans low
  have high := h.literal.force h.actual h.basic (s := α) (by omega)
    (by omega : 0 < (1 : ℕ)) (Book.nearTrail (x.trans y.symm)) cp.copy
    (fun k kl kr => direct_copy h.best.toBestPair v.out z.out k kl (by omega)) fit
  rw [show i+3*1 = i+3 by omega,next] at high
  omega
lemma noDD : ¬ Pair (spanLabel e) (Q 1) (Q 1) := by
  intro both
  obtain ⟨n,ok⟩ := h.finite.settled 2
  obtain ⟨a,late,x,y⟩ := both (n+1)
  obtain ⟨i,rfl⟩ : ∃ i, a = i+1 := ⟨a-1,by omega⟩
  change spanLabel e (i+2) = Q 1 at y
  have one := h.low.smallCount x
  rcases lt_trichotomy (counts w C e i) 1 with low|eq|gt
  · have pos : 0 < counts w C e (i+3) := by
      by_contra! bad
      have pair : Pair (spanLabel e) (spanLabel e (i+2)) (spanLabel e (i+3)) :=
        (ok (i+2) (by omega)).pair (i := 0) (by omega)
      rw [y,h.sole (i+3) (by omega)] at pair
      exact h.noDJ pair
    exact h.afterJDD (by omega) x y pos
  · apply h.literal.noCube h.actual h.basic i 1 (by omega)
    intro k hi
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact (h.atCount eq (by omega)).trans x.symm
    exact x.trans y.symm
  have cp := h.plateau (i := i) (by omega) (x.trans y.symm) (by omega)
  have := cp.unique (h.low.kD x gt).swapEnds
  have := h.labelSize x
  have : e (i+1+1) = e (i+2) := rfl
  have := h.longD
  omega
lemma afterD (pair : Pair (spanLabel e) (Q 1) X) : X = Q (cap w C S) := by
  obtain ⟨i,_,_,same⟩ := pair 0
  have := h.count_bound (i+1)
  have := h.three
  rcases (show counts w C e (i+1) = 0 ∨ counts w C e (i+1) = 1 ∨
      counts w C e (i+1) = 2 ∨ counts w C e (i+1) = cap w C S by omega) with
    z|d|u|n
  · rw [← same,h.sole _ z] at pair
    exact (h.noDJ pair).elim
  · rw [← same,h.atCount d (by omega)] at pair
    exact (h.noDD pair).elim
  · rw [← same,h.atCount u (by omega)] at pair
    exact (h.noDW pair).elim
  exact same.symm.trans (h.atCount n (by omega))
end Linked
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords F1.FourReturns
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace Linked
variable (h : Linked w A C R S B M L e price Q J α β)
include h
lemma threeBound (i : ℕ) : counts w C e i ≤ 3 := (h.count_bound i).trans h.three.le
lemma atN (hit : shade (counts w C e i) = .N) :
    spanLabel e i = Q (cap w C S) := by
  have := shade_many.mp hit
  have := h.three
  have := h.count_bound i
  exact h.atCount (by omega) (by omega)
lemma paired : ∃ n, ∀ t, shade (counts w C e (n+t)) = .N ↔
    0 < t ∧ shade (counts w C e (n+(t-1))) = .D := by
  obtain ⟨m,ok⟩ := h.finite.settled 2
  obtain ⟨n,late,start⟩ := h.head m
  refine ⟨n,?_⟩
  intro t
  cases t with
  | zero =>
    constructor
    · intro bad
      exact (h.rhythm.big.ne (start.symm.trans (h.atN (i := n) bad))).elim
    rintro ⟨bad,_⟩
    omega
  | succ t =>
    have pair : Pair (spanLabel e) (spanLabel e (n+t)) (spanLabel e (n+t+1)) :=
      (ok (n+t) (by omega)).pair (i := 0) (by omega)
    constructor
    · intro hit
      rw [h.atN (i := n+t+1) hit] at pair
      exact ⟨Nat.succ_pos _,shade_one.mpr (h.low.smallCount (h.beforeN pair))⟩
    rintro ⟨_,hit⟩
    rw [h.low.atD (i := n+t) hit] at pair
    exact shade_many.mpr ((h.top_count (h.afterD pair)).symm ▸ h.high)
lemma four (n : ℕ) (pairs : ∀ t, shade (counts w C e (n+t)) = .N ↔
    0 < t ∧ shade (counts w C e (n+(t-1))) = .D) :
    F3Trace.Four.Shape w A (fun t => e (n+t)) (fun t => shade (counts w C e (n+t))) β := by
  have old := h.low.codeSmall h.sole h.three.le
  have code : Coding w A (fun t => e (n+t)) (fun t => shade (counts w C e (n+t))) :=
    ⟨⟨fun i => h.step (n+i)⟩,h.best.left,fun i j => old.code (n+i) (n+j)⟩
  have seen (k : ℕ) (pos : 0 < k) (le : k ≤ cap w C S) :
      ∃ t, counts w C e (n+t) = k := by
    obtain ⟨i,hi,x⟩ := h.realize pos le n
    exact ⟨i-n,by rwa [Nat.add_sub_of_le hi]⟩
  refine ⟨code,?_,?_,pairs,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨t,hit⟩ := seen 2 h.pos h.valid
    exact ⟨t,shade_two.mpr hit⟩
  · obtain ⟨t,hit⟩ := seen 1 (by omega) (by have := h.high; omega)
    exact ⟨t,shade_one.mpr hit⟩
  · intro i ne
    exact h.lowTour (i := n+i) (Nat.pos_of_ne_zero (fun z => ne (shade_zero.mpr z)))
  · intro i self
    exact h.highJ _ (h.sole _ (shade_zero.mp self))
  · intro i win
    exact h.low.earlyAt win
  · intro i j d u
    exact h.low.forkAtDW d u
  · intro i j top d
    exact ⟨_,h.nd (h.atN top) (h.low.atD d)⟩
  · intro i j cp
    rw [shade_count (h.threeBound _),shade_count (h.threeBound _)]
    by_contra! lt
    exact (lt_irrefl _ (h.restShort lt cp))
  · intro i j top win
    exact (h.higherTail (i := n+j) (j := n+i) (by
      have := shade_many.mp top
      have := shade_two.mp win
      omega)).flip
  · intro i j self win
    have eq := h.low.atW win
    have cp := h.low.kJ (h.sole _ (shade_zero.mp self)) (j := n+j)
      (by rw [h.winner eq]; omega)
    rw [← h.labelSize eq] at cp
    exact cp.copy
  · intro i j big d
    rw [shade_count (h.threeBound _)] at big
    have eq := h.low.atD d
    have cp := h.low.kD eq big
    exact ⟨_,(h.labelSize eq).trans_lt h.longD,cp.copy.flip,cp.left⟩
  intro i j d win
  have eq := h.low.atW win
  have cp := h.low.kD (h.low.atD d) (j := n+j) (by rw [h.winner eq]; omega)
  have lt : e (n+j+1)-e (n+j)-β < (Q 2 : ℤ)-α := by
    rw [h.labelSize eq]
    have := h.low.beta
    omega
  exact ⟨_,lt,cp.copy,cp.low⟩

theorem impossible : False := by
  obtain ⟨n,pair⟩ := h.paired
  exact (h.four n pair).impossible h.actual (h.base.trans (h.late n))
end Linked

theorem Plain.impossible (h : Plain w A C R S B M L e price Q J α β) : False :=
  h.link.impossible
end Alternating

namespace Alternating
open F1Rows F3Trace CurlingWords CurlingWheel F1Rows.Projection
variable {w : Line} {A C : Marker} {R S : Row}
  {B M L α β δ l p s f : ℤ} {e : ℕ → ℤ} {price Q y : Seq}
  {a i j t H J X Y Z k q r : ℕ}
namespace ExtendedLow
variable (h : ExtendedLow w A C R S B M L e price Q J α β δ)
include h

/- The two switch preferences coincide -/

theorem impossible : False := by
  obtain ⟨b,n,c⟩ := h.passage
  obtain ⟨a,_,copy⟩ := h.trackLive c 0
  let q := n+6
  have size : q = n+6 := rfl
  have pos : 0 < q := by omega
  have path : Trail (spanLabel e) a q := by
    intro i lo hi
    have eq := Track.repeats (b := b) (n := n) (N := Q (cap w C S)) (W := Q 2) (D := Q 1)
      (i := i-a) (by omega) (by omega)
    rw [← copy _ (by omega),← copy _ (by omega),
      show a+(i-a) = i by omega,show a+(i-a+(n+6)) = i+q by omega] at eq
    exact eq
  have max_ : spanLabel e a = Q (cap w C S) := copy 0 (by omega)
  have win : spanLabel e (a+q) = Q 2 :=
    (copy q (by omega)).trans Track.middle
  have rest := (h.extra _ a win (by rw [h.top_count max_]; exact h.high)).swapEnds
  have := h.labelSize win
  have := h.inside
  have left : Tail w w (e (a+1)) (e (a+q+1)) (e (a+q+1)-e (a+q)-(-1)) :=
    rest.copy.sub (by omega)
  have := (h.step (a+q)).later
  have fit := fitsOfLow h.actual left (by omega) (by
    rw [show e (a+q+1)-(e (a+q+1)-e (a+q)-(-1)) = e (a+q)-1 by omega]
    exact (h.step (a+q)).start.low h.best.left)
  have clash := h.literal.force h.actual h.basic (s := -1) le_rfl pos path left
    (by intro _ lo hi; omega) fit
  rw [← sub_eq_add_neg,(h.step (a+3*q)).start.low h.best.left] at clash
  omega
end ExtendedLow
end Alternating

theorem conclude :
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v L : ℤ)
    (e : ℕ → ℤ) (price Q : ℕ → ℕ) (j : ℕ) (α β : ℤ),
    Alternating.InteriorSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e price Q 2 j →
    Alternating.LowCaseSpec w ⟨a,k⟩ ⟨c,l⟩ ⟨w,k,x,y⟩ ⟨w,l,u,v⟩ B M L e price Q j α β → False := by
  intro w B M a k c l x y u v L e price Q j α β inside low
  let A : Marker := ⟨a,k⟩
  let C : Marker := ⟨c,l⟩
  let R : Row := ⟨w,k,x,y⟩
  let S : Row := ⟨w,l,u,v⟩
  have interior := (Alternating.Interior.iff_spec w A C R S B M L e price Q 2 j).mpr inside
  have d := (Alternating.LowCase.iff_spec w A C R S B M L e price Q j α β).mpr low
  rcases interior.divide d with g|⟨_,g⟩
  · exact g.impossible
  exact g.impossible

end OMA.CurlingR3H2R1H3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution354088 : OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3_H2_R1.H3 := by
  exact OMA.CurlingR3H2R1H3.conclude
