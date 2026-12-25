import Mathlib
import Conjectures.ArxivProblems.CurlingTermination.Part3538480
/- Adapted and split from Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/353848, Apache-2.0. -/
namespace OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3
section
section SeedMarkers
variable {w z : Line} {A C : Marker} {B M i j t k a c : ℤ}

/- Two maximal nonoverlapping hard words -/

def Marker.recurs (A : Marker) (w : Line) : Prop :=
  ∀ N : ℤ, ∃ t, N ≤ t ∧ A.ends w t
lemma Marker.recurs.repeat (u : A.recurs w) : Repeats w w (A.stop-A.len) A.len := by
  intro N
  obtain ⟨a,lo,h⟩ := u (N+A.len)
  refine ⟨a-A.len,by omega,?_⟩
  apply Tail.block
  rw [sub_add_cancel,sub_add_cancel]
  exact Tail.flip h
lemma Marker.recurs.next (v : A.recurs w) (a : ℤ) : ∃ c, NextEnd w A a c := by
  classical
  obtain ⟨b,l,e⟩ := v (a+1)
  have ex : ∃ n : ℕ, 0 < n ∧ A.ends w (a+n) :=
    ⟨(b-a).toNat,by omega,by rwa [show a+↑(b-a).toNat = b by omega]⟩
  obtain ⟨lo,h⟩ := Nat.find_spec ex
  refine ⟨_,⟨by omega,h,?_⟩⟩
  intro t hi atT
  have := Nat.find_min' ex (m:=(t-a).toNat)
    ⟨by omega,by rwa [show a+↑(t-a).toNat = t by omega]⟩
  omega
lemma Marker.recurs.bounds (u : A.recurs w) (v : History w B M)
    (l : A.stop-A.len ≤ i) (r : i < A.stop) : 2 ≤ w i ∧ w i ≤ M := by
  obtain ⟨c,hi,e⟩ := u (B+A.len)
  rw [show i = A.stop+(i-A.stop) by omega,e _ (by omega) (by omega)]
  exact (v.law _ (by omega)).bounds

theorem History.first_end (v : History w B M) (h : HardEnd w A) :
    ∃ t, 1 ≤ t ∧ t < B ∧ A.ends w t := by
  classical
  have nn (i : ℤ) (f : A.ends w i) : 1 ≤ i := by
    by_contra! bad
    have e := f.low h
    rw [v.pad _ (by omega)] at e
    omega
  have hi := nn _ (A.here w)
  have ex : ∃ n : ℕ, A.ends w n :=
    ⟨A.stop.toNat,by rw [Int.toNat_of_nonneg (by omega)]; exact A.here w⟩
  have e := Nat.find_spec ex
  refine ⟨_,nn _ e,?_,e⟩
  by_contra! late
  obtain ⟨d,sq⟩ := v.support _ late
  obtain ⟨_,prior⟩ := e.square h sq
  have := nn _ prior
  have := sq.1
  have := Nat.find_min' ex (m:=((Nat.find ex:ℤ)-d).toNat)
    (by rwa [Int.toNat_of_nonneg (by omega : 0 ≤ (Nat.find ex:ℤ)-d)])
  omega
lemma History.seed_end (v : History w B M) (h : HardEnd w A)
    (real : w (A.stop-A.len) ≠ 0) :
    ∃ t, A.len ≤ t ∧ t < B ∧ A.ends w t := by
  obtain ⟨t,_,lt,e⟩ := v.first_end h
  refine ⟨t,?_,lt,e⟩
  by_contra! bad
  apply real
  have p := h.pos
  rw [sub_eq_add_neg,e _ le_rfl (by omega),v.pad _ (by omega)]
lemma Marker.recurs.nonzero (u : A.recurs w) (v : History w B M) (pos : 0 < A.len) :
    w (A.stop-A.len) ≠ 0 := by
  have := u.bounds v le_rfl (by omega)
  omega
lemma Marker.recurs.short (u : A.recurs w) (v : History w B M) (h : HardEnd w A) :
    A.len < B := by
  obtain ⟨_,l,r,_⟩ := v.seed_end h (u.nonzero v h.pos)
  omega

theorem UntilEnd.seed (e : UntilEnd w A C a c) (v : History w B M)
    (g : EndPair w A C) (r : A.recurs w) :
    ∃ t, c-a+A.len ≤ t ∧ t < B ∧ Tail w w c t (c-a+A.len) := by
  apply v.seed_end ((e.clean g).hardEnd g.right)
  change w (c-(c-a+A.len)) ≠ 0
  have pos := g.left.pos
  have h := e.fromA (-A.len) le_rfl (by omega)
  rw [show c-(c-a+A.len) = a+ -A.len by omega,← h,← sub_eq_add_neg]
  exact r.nonzero v pos

theorem UntilEnd.short (e : UntilEnd w A C a c) (v : History w B M)
    (g : EndPair w A C) (r : A.recurs w) : c-a+A.len < B := by
  obtain ⟨_,lo,hi,_⟩ := e.seed v g r
  omega
end SeedMarkers

section PairsOnHistory
variable {w z : Line} {B M D a t u : ℤ} {A C : Marker}
lemma Actual.recurrent_tail (v : Actual w B M) (D : ℤ) :
    ∃ L, ∀ t, L ≤ t → ∀ d, d ≤ D → (Marker.mk t d).recurs w := by
  obtain ⟨N,later⟩ := v.later D
  refine ⟨N+D+1,?_⟩
  intro t late d le
  have aux (n : ℕ) : ∃ b, t+(n:ℤ) ≤ b ∧ Tail w w t b D := by
    induction n with
    | zero => exact ⟨t,by omega,Tail.refl _ _ _⟩
    | succ n ih =>
      obtain ⟨b,h,e⟩ := ih
      obtain ⟨c,lt,bl⟩ := later (b-D) (by omega)
      have f := bl.tail
      rw [sub_add_cancel] at f
      exact ⟨c+D,by omega,e.trans f⟩
  intro K
  obtain ⟨b,l,h⟩ := aux (K-t).toNat
  exact ⟨b,by omega,h.sub le⟩

structure LivePair (w : Line) (A C : Marker) : Prop extends EndPair w A C where
  oftenA : A.recurs w
  oftenC : C.recurs w

structure BestPair (w : Line) (A C : Marker) : Prop extends LivePair w A C where
  largest : ∀ D E, LivePair w D E → D.len+E.len ≤ A.len+C.len
lemma LivePair.flip (u : LivePair w A C) : LivePair w C A :=
  ⟨u.toEndPair.flip,u.oftenC,u.oftenA⟩
lemma BestPair.flip (u : BestPair w A C) : BestPair w C A := by
  refine ⟨u.toLivePair.flip,?_⟩
  intro D E h
  have := u.largest D E h
  omega
end PairsOnHistory
end

section
section RowsOnHistory
variable {w : Line} {A C : Marker} {B M a b t c d L : ℤ} {R S : Row}
def LiveSpan (w : Line) (A C : Marker) (a c : ℤ) : Prop :=
  UntilEnd w A C a c ∧ (Marker.mk c (c-a+A.len)).recurs w
def LiveRow (w : Line) (A C : Marker) (R : Row) : Prop :=
  ∃ a c, LiveSpan w A C a c ∧ (∀ b d, LiveSpan w A C b d → d-b ≤ c-a) ∧
    R=⟨w,A.len,a,c⟩
lemma LivePair.span_after (u : LivePair w A C) (v : Actual w B M)
    (late : ∀ t, L ≤ t → ∀ d, d ≤ B → (Marker.mk t d).recurs w)
    (atA : A.ends w a) (l : L ≤ a) : ∃ c, LiveSpan w A C a c := by
  obtain ⟨c,h⟩ := u.oftenC.next a
  have e : UntilEnd w A C a c := ⟨h,atA⟩
  exact ⟨c,e,late c (l.trans h.later.le) _ (e.short v.toHistory u.toEndPair u.oftenA).le⟩

theorem LivePair.row (u : LivePair w A C) (v : Actual w B M) : ∃ R, LiveRow w A C R := by
  classical
  have bound (a c : ℤ) (e : LiveSpan w A C a c) : c-a < B := by
    have := e.1.short v.toHistory u.toEndPair u.oftenA
    have := u.left.pos
    omega
  obtain ⟨L,late⟩ := v.recurrent_tail B
  obtain ⟨a,l,h⟩ := u.oftenA L
  obtain ⟨c,e⟩ := u.span_after v late h l
  have ex : ∃ n : ℕ, ∃ b d, LiveSpan w A C b d ∧ d-b = B-n :=
    ⟨(B-(c-a)).toNat,a,c,e,by have := bound _ _ e; omega⟩
  obtain ⟨b,d,f,eq⟩ := Nat.find_spec ex
  refine ⟨_,b,d,f,?_,rfl⟩
  intro i j g
  have := bound _ _ g
  have := Nat.find_min' ex (m:=(B-(j-i)).toNat) ⟨i,j,g,by omega⟩
  omega
end RowsOnHistory
end

section
section DiscardingPrefixes
variable {w x z : Line} {B M t d p i a h n k r b : ℤ}
def repad (w : Line) (a : ℤ) : Line := fun i => if i < 0 then 0 else w (a+i)
lemma repad_at (nn : 0 ≤ i) : repad w a i = w (a+i) := ite_eq_right (by omega)
lemma repad_power (fit : r*p ≤ i) : Power (repad w a) i r p ↔ Power w (a+i) r p := by
  have e : Same (repad w a) (offset w a) (i-r*p) i :=
    fun _ l _ => repad_at (by omega)
  rw [← offset_power (a:=a)]
  exact ⟨fun u => ⟨u.1,e.move u.1 u.2⟩,fun u => ⟨u.1,e.flip.move u.1 u.2⟩⟩
lemma repad_copy (nn : 0 ≤ b) :
    Block (repad w a) z b t n ↔ Block w z (a+b) t n := by
  constructor
  · intro f i l h
    rw [add_assoc,← repad_at (w:=w) (a:=a) (by omega : 0 ≤ b+i)]
    exact f i l h
  · intro f i l h
    rw [repad_at (by omega),← add_assoc]
    exact f i l h
lemma repad_repeats :
    Repeats (repad w a) z t n ↔ Repeats w z t n := by
  constructor
  · intro h N
    obtain ⟨b,l,e⟩ := h (max 0 (N-a))
    exact ⟨a+b,by omega,(repad_copy (by omega)).mp e⟩
  intro h N
  obtain ⟨b,l,e⟩ := h (max a (a+N))
  exact ⟨b-a,by omega,(repad_copy (by omega)).mpr
    (by rwa [show a+(b-a) = b by omega])⟩
end DiscardingPrefixes
end

section
section StableOrigin
def Stable (w : Line) (K : ℤ) : Prop :=
  ∀ t n, 0 ≤ t → n ≤ 2*K → Repeats w w t n
def EventuallyHard (w : Line) (A : Marker) : Prop :=
  ∃ N : ℤ, ∀ t, N ≤ t → A.ends w t → ∀ d, SqAt w t d → A.len ≤ d
def EventuallyApart (w : Line) (A C : Marker) : Prop :=
  ∃ N : ℤ, ∀ a c, N ≤ a → N ≤ c → A.ends w a → C.ends w c →
    a ≤ c-C.len ∨ c ≤ a-A.len
end StableOrigin
end

section
section EventualMaximality
variable {w : Line} {A C : Marker} {B M K t i a c : ℤ}
lemma Marker.recurs.real (u : A.recurs w) (v : History w B M) (e : A.ends w t)
    (l : t-A.len ≤ i) (r : i < t) : 2 ≤ w i := by
  rw [show i = t+(i-t) by omega,← e _ (by omega) (by omega)]
  exact (u.bounds v (by omega) (by omega)).1
lemma Marker.recurs.in_history (u : A.recurs w) (v : History w B M)
    (e : A.ends w t) (pos : 0 < A.len) : A.len ≤ t := by
  by_contra! bad
  have := u.real v e (i:=t-A.len) le_rfl (by omega)
  rw [v.pad _ (by omega)] at this
  omega

theorem Stable.hard (f : Stable w K) (v : History w B M)
    (u : A.recurs w) (pos : 0 < A.len) (le : A.len ≤ K)
    (h : EventuallyHard w A) : Hard w A.stop A.len := by
  obtain ⟨N,late⟩ := h
  intro t atT d sq
  by_contra! bad
  have room := u.in_history v atT pos
  have pp := sq.1
  have full : 2*d ≤ t := by
    by_contra! early
    have eq := sq.2 (-1) (by omega) (by omega)
    have := u.real v atT (i:= -1+d) (by omega) (by omega)
    rw [v.pad _ (by omega)] at eq
    omega
  let l := max A.len (2*d)
  have el : l = max A.len (2*d) := rfl
  obtain ⟨b,high,copy⟩ := f (t-l) l (by omega) (by omega) N
  have r := copy.tail.flip
  rw [sub_add_cancel] at r
  exact (not_le_of_gt bad) (late (b+l) (by omega)
    (Marker.ends.transfer (A:=A) atT r (by omega)) d (r.sq sq (by omega)))

theorem Stable.apart (f : Stable w K) (v : History w B M)
    (u : A.recurs w) (r : C.recurs w) (pa : 0 < A.len) (pc : 0 < C.len)
    (ha : A.len ≤ K) (hc : C.len ≤ K) (h : EventuallyApart w A C) : Apart w A C := by
  obtain ⟨N,late⟩ := h
  intro a c e g
  by_contra! bad
  have := u.in_history v e pa
  have := r.in_history v g pc
  let l := min (a-A.len) (c-C.len)
  let m := max a c
  have el : l = min (a-A.len) (c-C.len) := rfl
  have em : m = max a c := rfl
  obtain ⟨b,lo,copy⟩ := f l (m-l) (by omega) (by omega) N
  have p := copy.tail.flip
  rw [show l+(m-l) = m by omega] at p
  have := late _ _ (by omega) (by omega) (e.copy p (by omega) (by omega))
    (g.copy p (by omega) (by omega))
  omega

structure LatePair (w : Line) (A C : Marker) : Prop where
  freqA : A.recurs w
  freqC : C.recurs w
  posA : 0 < A.len
  posC : 0 < C.len
  endA : w (A.stop-1) = 2
  endC : w (C.stop-1) = 2
  hardA : EventuallyHard w A
  hardC : EventuallyHard w C
  apart : EventuallyApart w A C
lemma Stable.upgrade (f : Stable w K) (v : History w B M)
    (u : LatePair w A C) (ha : A.len ≤ K) (hc : C.len ≤ K) : LivePair w A C :=
  ⟨⟨⟨u.posA,u.endA,f.hard v u.freqA u.posA ha u.hardA⟩,
    ⟨u.posC,u.endC,f.hard v u.freqC u.posC hc u.hardC⟩,
    f.apart v u.freqA u.freqC u.posA u.posC ha hc u.apart⟩,u.freqA,u.freqC⟩

structure StrongPair (w : Line) (A C : Marker) : Prop extends BestPair w A C where
  late : ∀ D E, LatePair w D E → D.len+E.len ≤ A.len+C.len
end EventualMaximality
end

namespace F1
section FiniteWidth

structure Flow (f : ℕ → ℕ) (N : ℕ) : Prop where
  backstep : ∀ t ≥ N, f t ≤ t
  unique : ∀ t ≥ N, ∀ u ≥ N, f t = f u → t = u
lemma cut_bound {f : ℕ → ℕ} {N a : ℕ} (hf : Flow f N) (ha : N ≤ a)
    (g : ℕ → ℕ) (ge : ∀ i ≤ N, a ≤ g i) (lt : ∀ i ≤ N, f (g i) < a)
    (distinct : ∀ i ≤ N, ∀ j ≤ N, g i = g j → i = j) : False := by
  let h (i : ℕ) := if i ≤ N then g i else i-1
  have large (i : ℕ) (hi : i ≤ a) : N ≤ h i := by
    unfold h
    split
    · exact ha.trans (ge _ (by omega))
    · omega
  have small (i : ℕ) (hi : i ≤ a) : f (h i) < a := by
    unfold h
    split
    · exact lt _ (by omega)
    · have := hf.backstep (i-1) (by omega)
      omega
  let F : Fin (a+1) → Fin a := fun i => ⟨f (h i.val),small i.val (by omega)⟩
  have inj : Function.Injective F := by
    intro i j eq
    have val : f (h i.val) = f (h j.val) := congrArg Fin.val eq
    have same := hf.unique _ (large _ (by omega : i.val ≤ a))
      _ (large _ (by omega : j.val ≤ a)) val
    apply Fin.ext
    by_cases bi : i.val ≤ N
    · by_cases bj : j.val ≤ N
      · rw [show h i.val = g i.val from ite_eq_left bi,
          show h j.val = g j.val from ite_eq_left bj] at same
        exact distinct _ bi _ bj same
      · rw [show h i.val = g i.val from ite_eq_left bi,
          show h j.val = j.val-1 from ite_eq_right bj] at same
        have := ge _ bi
        omega
    · by_cases bj : j.val ≤ N
      · rw [show h i.val = i.val-1 from ite_eq_right bi,
          show h j.val = g j.val from ite_eq_left bj] at same
        have := ge _ bj
        omega
      · rw [show h i.val = i.val-1 from ite_eq_right bi,
          show h j.val = j.val-1 from ite_eq_right bj] at same
        omega
  have bad := Fintype.card_le_of_injective F inj
  simp at bad
def LongLinks (f : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ d : ℕ, ∃ M : ℕ, 0 < M ∧ ∀ a ≥ N, ∃ t, a ≤ t ∧ t < a+M ∧ f t+d < t
lemma internal_link {f : ℕ → ℕ} {N : ℕ} (hf : Flow f N)
    (long : LongLinks f N) (d : ℕ) :
    ∃ L, ∀ a ≥ N, ∃ t, a ≤ f t ∧ f t+d < t ∧ t < a+L := by
  classical
  obtain ⟨M,pos,hit⟩ := long d
  refine ⟨(N+1)*M,?_⟩
  intro a ha
  have find (i : ℕ) : ∃ t, a+i*M ≤ t ∧ t < a+(i+1)*M ∧ f t+d < t := by
    obtain ⟨t,x,y,z⟩ := hit (a+i*M) (by omega)
    exact ⟨t,x,by rw [Nat.succ_mul]; omega,z⟩
  choose g hg using find
  by_contra! no
  have before (i : ℕ) (hi : i ≤ N) : f (g i) < a := by
    have ord := Nat.mul_le_mul_right M (show i+1 ≤ N+1 by omega)
    obtain ⟨_,y,z⟩ := hg i
    by_contra! ge
    have := no (g i) ge z
    omega
  have strict (i j : ℕ) (ij : i < j) : g i < g j := by
    have ord := Nat.mul_le_mul_right M (show i+1 ≤ j by omega)
    have h := (hg i).2.1
    have k := (hg j).1
    omega
  refine cut_bound hf ha g (fun i _ => by have := (hg i).1; omega) before ?_
  intro i _ j _ same
  rcases lt_trichotomy i j with h | h | h
  · have := strict i j h
    omega
  · exact h
  · have := strict j i h
    omega
lemma enclosing {f : ℕ → ℕ} {N : ℕ} (hf : Flow f N)
    (long : LongLinks f N) (k d : ℕ) :
    ∃ a ≥ N, ∃ g : ℕ → ℕ, (∀ i < k, f (g i) < a) ∧
      (∀ i < k, a+d ≤ g i) ∧
      ∀ i < k, ∀ j < k, g i = g j → i = j := by
  induction k generalizing d with
  | zero =>
    exact ⟨N,le_rfl,id,by intros; omega,by intros; omega,by intros; omega⟩
  | succ k ih =>
    obtain ⟨L,test⟩ := internal_link hf long d
    obtain ⟨a,ha,g,before,after_,distinct⟩ := ih L
    obtain ⟨t,ht,span,stop⟩ := test a ha
    let v := fun i => if i < k then g i else t
    refine ⟨f t+1,by omega,v,?_,?_,?_⟩
    · intro i hi
      unfold v
      split
      · have := before i (by omega)
        omega
      · omega
    · intro i hi
      unfold v
      split
      · have := after_ i (by omega)
        omega
      · omega
    · intro i hi j hj eq
      unfold v at eq
      by_cases l : i < k
      · rw [ite_eq_left l] at eq
        by_cases r : j < k
        · rw [ite_eq_left r] at eq
          exact distinct i l j r eq
        · rw [ite_eq_right r] at eq
          have := after_ i l
          omega
      · rw [ite_eq_right l] at eq
        by_cases r : j < k
        · rw [ite_eq_left r] at eq
          have := after_ j r
          omega
        · omega

theorem finite_width {f : ℕ → ℕ} {N : ℕ} (hf : Flow f N)
    (long : LongLinks f N) : False := by
  obtain ⟨a,ha,g,before,after_,distinct⟩ := enclosing hf long (N+1) 0
  exact cut_bound hf ha g (fun i hi => after_ i (by omega))
    (fun i hi => before i (by omega))
    (fun i hi j hj => distinct i (by omega) j (by omega))
end FiniteWidth

lemma finite_repeat (α : Type) [Fintype α] (g : ℕ → α) :
    ∃ i j, i < j ∧ j ≤ Fintype.card α ∧ g i = g j := by
  classical
  let G : Fin (Fintype.card α+1) → α := fun i => g i.val
  have fail : ¬ Function.Injective G := by
    intro hi
    have le := Fintype.card_le_of_injective G hi
    rw [Fintype.card_fin] at le
    omega
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨i,j,eq,ne⟩ := fail
  have neq : i.val ≠ j.val := fun h => ne (Fin.ext h)
  rcases lt_or_gt_of_ne neq with h | h
  · exact ⟨i.val,j.val,h,by omega,eq⟩
  · exact ⟨j.val,i.val,h,by omega,eq.symm⟩
end F1

section
section FiniteMemoryCuts
open F1
variable {w : Line} {B M t a b k p q L lag : ℤ} {m : ℕ}

theorem Actual.forgets (v : Actual w B M) (big : B < k) :
    ∃ H : ℤ, 0 < H ∧ ∀ a, 2*B ≤ a →
      ∃ i j, a ≤ i ∧ i < j ∧ j < a+H ∧ Tail w w i j k ∧ w i ≠ w j := by
  let D := Fintype.card (Fin k.toNat → Fin M.toNat)
  have bp := v.bp
  refine ⟨k+4*D+B,by omega,?_⟩
  intro a l
  let code (n : ℕ) (r : Fin k.toNat) : Fin M.toNat :=
    ⟨(w (a+n+r.val)-2).toNat,by have := (v.law (a+n+r.val) (by omega)).bounds; omega⟩
  obtain ⟨u,h,lt,hi,eq⟩ := finite_repeat _ code
  change h ≤ D at hi
  have block : Block w w (a+u) (a+h) k := by
    intro r lo hr
    have e := congrArg Fin.val (congrFun eq (⟨r.toNat,by omega⟩ : Fin k.toNat))
    change (w (a+u+r.toNat)-2).toNat = (w (a+h+r.toNat)-2).toNat at e
    rw [Int.toNat_of_nonneg lo] at e
    have := (v.law (a+u+r) (by omega)).bounds
    have := (v.law (a+h+r) (by omega)).bounds
    omega
  obtain ⟨d,nn,diff,same⟩ := v.diverge (by omega) big (by omega) block.tail
  refine ⟨_,_,by omega,by omega,?_,same.sub (by omega),diff⟩
  by_contra! far
  let z := a+u
  let P : ℤ := h-u
  have ze : z = a+u := rfl
  have pe : P = (h:ℤ)-u := rfl
  obtain ⟨b,lo,up,two⟩ := v.windows (z+3*P+B) (by omega) 2 le_rfl (by have := v.top; omega)
  have cu : CuAt w b P := by
    refine ⟨by omega,?_⟩
    intro i lb ub
    have e := same (i-(a+u+k+d)) (by omega) (by omega)
    rwa [show a+u+k+d+(i-(a+u+k+d)) = i by omega,
      show a+h+k+d+(i-(a+u+k+d)) = i+P by omega] at e
  have := v.force _ _ (by omega) (by omega) cu
  omega

theorem Actual.no_local_flow (v : Actual w B M) {N : ℕ} {f : ℕ → ℕ}
    (large : 2*B ≤ N) (moves : Flow f N)
    (determined : ∀ d : ℕ, ∃ k : ℤ, B < k ∧ ∀ a b : ℕ, N ≤ a → N ≤ b →
      a ≤ f a+d → b ≤ f b+d → Tail w w a b k → w a = w b) : False := by
  apply finite_width moves
  intro d
  obtain ⟨k,big,rule⟩ := determined d
  obtain ⟨H,hp,dup⟩ := v.forgets big
  refine ⟨H.toNat,by omega,?_⟩
  intro a late
  obtain ⟨i,j,l,lt,r,h,ne⟩ := dup a (by omega)
  by_contra! bad
  have i0 : (i.toNat:ℤ) = i := by omega
  have j0 : (j.toNat:ℤ) = j := by omega
  apply ne
  have := rule i.toNat j.toNat (by omega) (by omega)
    (bad _ (by omega) (by omega)) (bad _ (by omega) (by omega)) (by rwa [i0,j0])
  rwa [i0,j0] at this
lemma ExitAt.gapBack (e : ExitAt w t p) (h : GapAtEnd w t m) :
    GapAtEnd w (t-2*p) m := by
  have pp := e.least.1.1
  have start := h.short e.two (by omega)
  have zero := h.1
  have cp (i : ℤ) (lo : t-2*p-m ≤ i) (hi : i < t-2*p) : w i = w (i+2*p) := by
    rw [e.least.1.2 i (by omega) (by omega),e.least.1.2 (i+p) (by omega) (by omega)]
    congr 1
    omega
  refine ⟨zero,?_,?_⟩
  · rw [cp _ le_rfl (by omega),show t-2*p-m+2*p = t-m by omega,h.2.1]
  intro i lo hi low
  rw [cp _ (by omega) hi] at low
  exact h.2.2 _ (by omega) (by omega) low
end FiniteMemoryCuts
end

section
section ChargeTheCuts
variable {w : Line} {B M t a b k p q L lag c : ℤ} {m : ℕ} {S : ℤ → Prop}

structure Debit (w : Line) (B lag : ℤ) (m : ℕ) (S : ℤ → Prop) (t c : ℤ) : Prop where
  prev : 0 ≤ c
  step : c ≤ t
  live : S c
  due : ∃ p, ExitAt w t p ∧ 2*B ≤ t-3*p ∧ c = t-3*p+lag ∧ GapAtEnd w t m
lemma ExitAt.same_charge (v : Actual w B M) (u : ExitAt w a p) (z : ExitAt w b q)
    (late : 2*B ≤ a-3*p) (eq : a-3*p = b-3*q)
    (h : GapAtEnd w a m) (g : GapAtEnd w b m) : a = b := by
  have e : p = q := by
    apply v.labels late
    · rwa [show a-3*p+3*p = a by omega]
    · rwa [show a-3*p+3*q = b by omega]
    · rw [show a-3*p+p = a-2*p by omega]
      exact u.gapBack h
    rw [show a-3*p+q = b-2*q by omega]
    exact z.gapBack g
  omega
lemma Debit.unique (f : Debit w B lag m S a c) (g : Debit w B lag m S b c)
    (v : Actual w B M) : a = b := by
  obtain ⟨p,u,late,e,h⟩ := f.due
  obtain ⟨q,z,_,eq,two⟩ := g.due
  exact ExitAt.same_charge v u z late (by omega) h two
def PaidAt (w : Line) (B lag : ℤ) (m : ℕ) (S : ℤ → Prop) (t c : ℤ) :=
  (S t ∧ Debit w B lag m S t c) ∨ (¬ S t ∧ t = c)
lemma PaidAt.unique (f : PaidAt w B lag m S a c) (g : PaidAt w B lag m S b c)
    (v : Actual w B M) : a = b := by
  rcases f with ⟨_,u⟩|⟨bad,rfl⟩ <;> rcases g with ⟨_,h⟩|⟨off,eq⟩
  · exact u.unique h v
  · exact (off (eq.symm ▸ u.live)).elim
  · exact (bad h.live).elim
  exact eq.symm
lemma PaidAt.different (f : PaidAt w B lag m S a c) (v : Actual w B M)
    (la : 2*B ≤ b) (low : w b = 2) (same : Tail w w a b k)
    (on : S a) (le : a+lag ≤ c+k) : False := by
  rcases f with ⟨_,u⟩|⟨off,_⟩
  · obtain ⟨p,e,_,h,_⟩ := u.due
    have cu := same.cube e.least.1 (by omega)
    have := v.bp
    have := v.force _ _ (by omega) (v.cube_fits la cu) cu
    omega
  exact off on

theorem Actual.no_debits (v : Actual w B M) (big : 2*B ≤ L)
    (detect : ∀ i j, L ≤ i → L ≤ j → Tail w w i j L → w i = 3 → w j = 2 → S i)
    (source : ∀ t, L ≤ t → S t → ∃ c, Debit w B lag m S t c) : False := by
  classical
  have bp := v.bp
  let N := L.toNat
  have ndef : (N:ℤ) = L := by dsimp [N]; omega
  have ex (n : ℕ) (late : N ≤ n) : ∃ c : ℕ, PaidAt w B lag m S n c := by
    by_cases he : S n
    · obtain ⟨t,d⟩ := source n (by omega) he
      exact ⟨t.toNat,Or.inl ⟨he,by rwa [Int.toNat_of_nonneg d.prev]⟩⟩
    exact ⟨n,Or.inr ⟨he,rfl⟩⟩
  choose! f hf using ex
  have moves : F1.Flow f N := by
    constructor
    · intro n hi
      rcases hf _ hi with ⟨_,u⟩|⟨_,eq⟩
      · have := u.step
        omega
      omega
    intro i il j jl eq
    have u := hf i il
    rw [eq] at u
    have := u.unique (hf j jl) v
    omega
  apply v.no_local_flow (by omega : 2*B ≤ N) moves
  intro d
  let k : ℤ := max L (d+lag)
  have kl : L ≤ k := le_max_left _ _
  have kd : d+lag ≤ k := le_max_right _ _
  refine ⟨k,by omega,?_⟩
  intro i j il jl is js same
  by_contra ne
  rcases (v.law i (by omega)).mismatch (v.law j (by omega))
      (same.sub (by omega)) ne with ⟨a,b⟩|⟨a,b⟩
  · exact (hf i il).different v (by omega) b same
      (detect _ _ (by omega) (by omega) (same.sub kl) a b) (by omega)
  exact (hf j jl).different v (by omega) a same.flip
    (detect _ _ (by omega) (by omega) (same.flip.sub kl) b a) (by omega)
end ChargeTheCuts
end

section
section NoBackwardExtension
variable {w : Line} {A : Marker} {a b j p s f B M t : ℤ}
lemma CuAt.extendLeft (cu : CuAt w t p) {d : ℤ} (nn : 0 ≤ d)
    (same : Tail w w (t-3*p) (t-2*p) d) : CuAt w (t-d) p := by
  refine ⟨cu.1,?_⟩
  intro i lo hi
  by_cases late : t-3*p ≤ i
  · exact cu.2 _ late (by omega)
  have h := same (i-(t-3*p)) (by omega) (by omega)
  rwa [show t-3*p+(i-(t-3*p)) = i by omega,
    show t-2*p+(i-(t-3*p)) = i+p by omega] at h
end NoBackwardExtension
end

section
section ForcedDouble
variable {w : Line} {B M t p : ℤ}
lemma CuAt.earlier_non_two (cu : CuAt w t p) (v : Actual w B M)
    (late : B < t) (fit : 3*p < t) (low : w (t-1) = 2) : w (t-3*p-1) ≠ 2 := by
  intro prev
  have pp := cu.1
  have eq : Tail w w (t-3*p) (t-2*p) 1 := by
    intro i l r
    rw [show i= -1 by omega,← sub_eq_add_neg,← sub_eq_add_neg,prev,
      cu.2 _ (by omega) (by omega),cu.2 (t-2*p-1+p) (by omega) (by omega),
      show t-2*p-1+p+p = t-1 by omega,low]
  have := v.force _ _ (by omega) (by omega) (cu.extendLeft (by omega) eq)
  omega

theorem Actual.double_three (v : Actual w B 3) (N : ℤ) :
    ∃ t, N ≤ t ∧ w t = 3 ∧ w (t+1) = 3 := by
  by_contra! isolated
  have bp := v.bp
  obtain ⟨K,big,hi⟩ := v.initial_cubes (2*B).toNat
  let L := max (N+1) (2*B+3*K+1)
  have le : N+1 ≤ L := le_max_left _ _
  have far : 2*B+3*K+1 ≤ L := le_max_right _ _
  apply v.no_debits (lag:= -1) (m:=1) (S:=fun i => w i = 3) (L:=L) (by omega)
  · exact fun _ _ _ _ _ h _ => h
  intro t l hit
  change w t = 3 at hit
  obtain ⟨p,fit,cu⟩ := v.least (by omega) hit
  have pp := cu.1.1
  have start : 2*B < t-3*p := by
    by_contra! small
    have := hi (t-3*p) p (by omega) (by omega) (by rw [sub_add_cancel]; exact cu.1)
    omega
  have low : w (t-1) = 2 := by
    have := (v.law (t-1) (by omega)).bounds
    by_contra ne
    have e := isolated (t-1) (by omega) (by omega)
    rw [sub_add_cancel] at e
    exact e hit
  have after : w (t+1) = 2 := by
    have := (v.law (t+1) (by omega)).bounds
    have := isolated t (by omega) hit
    omega
  obtain ⟨u,h,_,_,gap,exit⟩ := v.align (by omega) fit cu.1
    ⟨t-1,by omega,by omega,low⟩
  have eq : u = t := by
    by_contra ne
    exact gap _ (by omega) (by omega) after
  subst u
  have above := cu.1.earlier_non_two v (by omega) (by omega) low
  have := (v.law (t-3*p-1) (by omega)).bounds
  refine ⟨t-3*p-1,by omega,by omega,?_,p,exit,by omega,by omega,
    by decide,by simpa using low,?_⟩
  · omega
  intro i l r
  omega
end ForcedDouble
end

section
namespace Duo

/- Finding a pair of markers over the binary alphabet -/

abbrev Past := ℕ → ℤ
def Tile (x : Past) (a p : ℕ) : Prop :=
  0 < p ∧ ∀ i < 2*p, x (a+i) = x (a+i+p)
def digit : List ℤ → ℕ → ℤ
  | [], _ => 0
  | z :: _, 0 => z
  | _ :: zs, i+1 => digit zs i
lemma dig_left (A B : List ℤ) (i : ℕ) (hi : i < A.length) :
    digit (A ++ B) i = digit A i := by
  induction A generalizing i with
  | nil => simp at hi
  | cons z zs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.length_cons] at hi
      exact ih i (by omega)
lemma dig_right (A B : List ℤ) (i : ℕ) :
    digit (A ++ B) (i + A.length) = digit B i := by
  induction A with
  | nil => rfl
  | cons z zs ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    exact ih
lemma shift_right {x : Past} {a p : ℕ} (h : Tile x a p)
    (eq : x a = x (a+3*p)) : Tile x (a+1) p := by
  have pos := h.1
  refine ⟨pos,?_⟩
  intro i hi
  by_cases e : i+1 < 2*p
  · rw [show a+1+i = a+(i+1) by omega]
    exact h.2 _ e
  · have u := h.2 0 (by omega)
    have v := h.2 p (by omega)
    rw [show a+1+i = a+p+p by omega,show a+p+p+p = a+3*p by omega]
    exact (u.trans v).symm.trans eq
def End332 (x : Past) (t : ℕ) : Prop :=
  3 ≤ t ∧ x (t-2) = 3 ∧ x (t-1) = 3 ∧ x t = 2
def Occurs (x : Past) (i : ℕ) (V : List ℤ) : Prop :=
  ∀ u < V.length, x (i+u) = digit V u

structure Data where
  x : Past
  length : ℕ
abbrev letter (L : Data) := L.x
def Bits (L : Data) := ∀ t, 0 < t → letter L t = 2 ∨ letter L t = 3
def Witness (L : Data) := ∀ t, L.length < t → letter L t = 3 →
  ∃ a p, t = a+3*p+1 ∧ Tile (letter L) (a+1) p

structure outputs (L : Data) : Prop where
  force : ∀ a p, L.length ≤ a+3*p → Tile (letter L) (a+1) p → letter L (a+3*p+1) = 3
  ban : ∀ t, L.length < t → letter L t = 3 → letter L (t+1) = 3 → letter L (t+2) = 3 → False
lemma letter_binary {L : Data} (h : Bits L) : Bits L := h
lemma forward_witness {L : Data} (h : Witness L) : Witness L := h
abbrev forward_force {L : Data} (h : outputs L) := h.force
abbrev no_three_letters {L : Data} (h : outputs L) := h.ban
lemma square332 {L : Data} {t r : ℕ}
    (pos : 0 < r) (fit : 2*r ≤ t)
    (sq : ∀ z, t < z+r → z ≤ t → letter L z = letter L (z-r))
    (h : End332 (letter L) t) :
    3 ≤ r ∧ End332 (letter L) (t-r) := by
  obtain ⟨_,a,b,c⟩ := h
  have bound : 3 ≤ r := by
    have e := sq t (by omega) le_rfl
    by_contra! small
    rcases show t-r = t-1 ∨ t-r = t-2 by omega with q|q <;>
      rw [q] at e <;> omega
  refine ⟨bound,by omega,?_,?_,(sq t (by omega) le_rfl).symm.trans c⟩
  · rw [show t-r-2 = t-2-r by omega,← sq (t-2) (by omega) (by omega),a]
  · rw [show t-r-1 = t-1-r by omega,← sq (t-1) (by omega) (by omega),b]
section RecurrentPrefixes
def RecurrentFactor (x : Past) (V : List ℤ) : Prop :=
  ∀ N, ∃ i ≥ N, ∀ j < V.length, x (i+j) = digit V j
lemma occ_snoc {x : Past} {i : ℕ} {V : List ℤ} {c : ℤ}
    (h : Occurs x i V) (e : x (i+V.length) = c) : Occurs x i (V++[c]) := by
  intro j hj
  by_cases w : j < V.length
  · rw [dig_left _ _ _ w]
    exact h j w
  · simp only [List.length_append,List.length_cons,List.length_nil] at hj
    rw [show j = V.length by omega,e]
    have d := dig_right V [c] 0
    rw [Nat.zero_add] at d
    exact d.symm
def NoPartial (V : List ℤ) : Prop :=
  ∀ p : Fin V.length, 0 < p.val → 2*p.val < V.length →
    ∃ i : Fin V.length, V.length ≤ i.val+3*p.val ∧ i.val+p.val < V.length ∧
      digit V i.val ≠ digit V (i.val+p.val)
instance (V : List ℤ) : Decidable (NoPartial V) := by
  unfold NoPartial
  infer_instance
lemma partial_bound {x : Past} {V : List ℤ} {i a p : ℕ}
    (none : NoPartial V) (occ : Occurs x i V)
    (line : i+V.length = a+3*p+1) (h : Tile x (a+1) p) :
    V.length ≤ 2*p := by
  by_contra! small
  obtain ⟨j,ge,lt,ne⟩ := none ⟨p,by omega⟩ h.1 small
  dsimp only at ge lt ne
  apply ne
  rw [← occ j.val j.isLt,← occ (j.val+p) lt,← Nat.add_assoc]
  have u := h.2 (i+j.val-(a+1)) (by omega)
  rwa [show a+1+(i+j.val-(a+1)) = i+j.val by omega] at u
lemma two_copies {x : Past} {a p : ℕ}
    (h : Tile x a p) : x a = x (a+p+p) := by
  have pos := h.1
  exact (h.2 0 (by omega)).trans (h.2 p (by omega))
lemma earlier_alternative {L : Data} (hn : Witness L)
    (out : outputs L) {V : List ℤ} (none : NoPartial V)
    {N : ℕ} (late : L.length < N) (size : V.length ≤ N)
    (always : ∀ i ≥ N, Occurs (letter L) i V → letter L (i+V.length) = 3)
    (i : ℕ) (big : 2*N ≤ i) (occ : Occurs (letter L) i V) :
    letter L (i+V.length+1) = 3 ∧
    ∃ j, 3*j+N ≥ 2*i ∧ N ≤ j ∧ Occurs (letter L) j V ∧
      letter L (j+V.length+1) ≠ 3 := by
  have three := always i (by omega) occ
  obtain ⟨a,p,line,h⟩ := forward_witness hn (i+V.length) (by omega) three
  have lim := partial_bound none occ line h
  let j := i-p
  have ge : N ≤ j := by omega
  have prev : Occurs (letter L) j V := by
    intro b hb
    have u := h.2 (j+b-(a+1)) (by omega)
    rw [show a+1+(j+b-(a+1)) = j+b by omega,
        show j+b+p = i+b by omega] at u
    exact u.trans (occ b hb)
  have eq := two_copies h
  rw [show a+1+p+p = j+V.length by omega,always j ge prev] at eq
  have h' := shift_right h (by rw [show a+1+3*p = i+V.length by omega,eq,three])
  have next3 := forward_force out (a+1) p (by omega) h'
  rw [show a+1+3*p+1 = i+V.length+1 by omega] at next3
  refine ⟨next3,j,by omega,ge,prev,?_⟩
  intro nextPrev
  have e := two_copies h'
  rw [show a+1+1+p+p = j+V.length+1 by omega,nextPrev] at e
  have h'' := shift_right h' (by rw [show a+1+1+3*p = i+V.length+1 by omega,e,next3])
  have bad := forward_force out (a+1+1) p (by omega) h''
  rw [show a+1+1+3*p+1 = i+V.length+2 by omega] at bad
  exact no_three_letters out (i+V.length) (by omega) three next3 bad
lemma recurring_two {L : Data} (hn : Witness L)
    (out : outputs L) (inv : Bits L)
    {V : List ℤ} (recV : RecurrentFactor (letter L) V) (none : NoPartial V) :
    RecurrentFactor (letter L) (V++[2]) := by
  intro b
  by_contra h
  let N := b+L.length+V.length+1
  have always (i : ℕ) (hi : N ≤ i) (o : Occurs (letter L) i V) :
      letter L (i+V.length) = 3 := by
    rcases letter_binary inv (i+V.length) (by omega) with two|three
    · exact (h ⟨i,by omega,occ_snoc o two⟩).elim
    · exact three
  have move := earlier_alternative hn out none (N := N) (by omega) (by omega) always
  obtain ⟨i,big,occ⟩ := recV (4*N)
  obtain ⟨_,j,ge,_,prev,not3⟩ := move i (by omega) occ
  exact not3 (move j (by omega) prev).1
end RecurrentPrefixes

section DoubleReturn
def FullTriple (V : List ℤ) (p : ℕ) : Prop :=
  0 < p ∧ 3*p ≤ V.length ∧ ∀ j : Fin (2*p),
    digit V (V.length-3*p+j.val) = digit V (V.length-3*p+j.val+p)
instance (V : List ℤ) (p : ℕ) : Decidable (FullTriple V p) := by
  unfold FullTriple
  infer_instance
lemma recurring_three {L : Data} (out : outputs L)
    {V : List ℤ} (recV : RecurrentFactor (letter L) V) {p : ℕ}
    (test : FullTriple V p) : RecurrentFactor (letter L) (V++[3]) := by
  intro b
  obtain ⟨i,hi,occ⟩ := recV (b+L.length+1)
  obtain ⟨pos,lim,ag⟩ := test
  let a := i+V.length-3*p-1
  have tile : Tile (letter L) (a+1) p := by
    refine ⟨pos,?_⟩
    intro j hj
    have e := ag ⟨j,hj⟩
    change digit V (V.length-3*p+j) = digit V (V.length-3*p+j+p) at e
    rw [show a+1+j = i+(V.length-3*p+j) by omega, Nat.add_assoc i,
      occ _ (by omega),occ _ (by omega)]
    exact e
  have val := forward_force out a p (by omega) tile
  rw [show a+3*p+1 = i+V.length by omega] at val
  exact ⟨i,by omega,occ_snoc occ val⟩
def transitionCheck (V : List ℤ) : ℕ → Bool
  | 0 => decide (NoPartial V)
  | p+1 => decide (FullTriple V (p+1))
def emits : ℕ → ℤ
  | 0 => 2
  | _+1 => 3
def checkedSteps : List ℤ → List ℕ → Bool
  | _, [] => true
  | V, p::ps => transitionCheck V p && checkedSteps (V++[emits p]) ps
lemma follow_checked {L : Data} (hn : Witness L)
    (out : outputs L) (inv : Bits L)
    {V : List ℤ} (recV : RecurrentFactor (letter L) V)
    (ps : List ℕ) (ok : checkedSteps V ps = true) :
    RecurrentFactor (letter L) (V++ps.map emits) := by
  induction ps generalizing V with
  | nil => simpa using recV
  | cons p ps ih =>
    rw [checkedSteps,Bool.and_eq_true] at ok
    have stepV : RecurrentFactor (letter L) (V++[emits p]) := by
      cases p with
      | zero =>
        exact recurring_two hn out inv recV (of_decide_eq_true ok.1)
      | succ p =>
        exact recurring_three out recV (p := p+1) (of_decide_eq_true ok.1)
    simpa only [List.map_cons,List.append_assoc,List.singleton_append] using ih stepV ok.2
def gapSteps : List ℕ := [0,0,0,1,0,0,0,1,0,0,0,1,4]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma two_steps_checked :
    checkedSteps [3,3] (gapSteps++gapSteps) = true := by
  decide +kernel
def BasicGap : List ℤ := [2,2,2,3,2,2,2,3,2,2,2,3,3]
end DoubleReturn
end Duo
end

section
namespace Duo
namespace BinaryPair
variable {X : Past} {W U V : List ℤ} {i j n g : ℕ}
def EndSquare (X : Past) (t r : ℕ) : Prop :=
  0 < r ∧ 2*r ≤ t ∧ ∀ z, t < z+r → z ≤ t → X z = X (z-r)
def Stiff (X : Past) (W : List ℤ) : Prop :=
  ∃ N, ∀ i ≥ N, Occurs X i W → ∀ r, EndSquare X (i+W.length-1) r → W.length ≤ r
def Apart (X : Past) (U V : List ℤ) : Prop :=
  ∃ N, ∀ i ≥ N, ∀ j ≥ N, Occurs X i U → Occurs X j V →
    i+U.length ≤ j ∨ j+V.length ≤ i
def Marker (X : Past) (W : List ℤ) : Prop :=
  0 < W.length ∧ W.length ≤ 12 ∧ digit W (W.length-1) = 2 ∧
  RecurrentFactor X W ∧ Stiff X W
def Pair (X : Past) : Prop :=
  ∃ U V, Marker X U ∧ Marker X V ∧ Apart X U V
def Inside (U V : List ℤ) (n : ℕ) : Prop :=
  n+V.length ≤ U.length ∧ ∀ j : Fin V.length, digit U (n+j.val) = digit V j.val
instance (U V : List ℤ) (n : ℕ) : Decidable (Inside U V n) := by
  unfold Inside
  infer_instance
lemma from_inside (h : Occurs X i U) (part : Inside U V n) :
    Occurs X (i+n) V := by
  intro k hk
  have lim := part.1
  rw [Nat.add_assoc,h _ (by omega)]
  exact part.2 ⟨k,hk⟩
lemma again (h : RecurrentFactor X U) (part : Inside U V n) :
    RecurrentFactor X V := by
  intro N
  obtain ⟨a,ha,occ⟩ := h N
  exact ⟨a+n,by omega,from_inside occ part⟩
def Anchor (W : List ℤ) : Prop :=
  0 < W.length ∧ W.length ≤ 12 ∧ digit W (W.length-1) = 2 ∧
  ∀ d : Fin W.length, 0 < d.val →
    ∃ u : Fin W.length, u.val+d.val < W.length ∧ W.length ≤ u.val+2*d.val ∧
      digit W u.val ≠ digit W (u.val+d.val)
def Incompatible (U V : List ℤ) : Prop :=
  ∀ a : Fin U.length, ∃ b : Fin V.length,
    a.val+b.val < U.length ∧ digit U (a.val+b.val) ≠ digit V b.val
instance (W : List ℤ) : Decidable (Anchor W) := by
  unfold Anchor
  infer_instance
instance (U V : List ℤ) : Decidable (Incompatible U V) := by
  unfold Incompatible
  infer_instance

theorem anchor_mark (recW : RecurrentFactor X W) (test : Anchor W) :
    Marker X W := by
  obtain ⟨pos,lim,last,ex⟩ := test
  refine ⟨pos,lim,last,recW,1,?_⟩
  intro a ha occ d sq
  obtain ⟨dp,_,same⟩ := sq
  by_contra! dh
  obtain ⟨u,lo,hi,ne⟩ := ex ⟨d,dh⟩ dp
  change u.val+d < W.length at lo
  change W.length ≤ u.val+2*d at hi
  change digit W u.val ≠ digit W (u.val+d) at ne
  have h := same (a+(u.val+d)) (by omega) (by omega)
  rw [show a+(u.val+d)-d = a+u.val by omega,occ _ lo,occ _ u.isLt] at h
  exact ne h.symm

theorem no_meet (test : Incompatible U V) (hu : Occurs X i U)
    (hv : Occurs X j V) (low : i ≤ j) : i+U.length ≤ j := by
  by_contra! bad
  obtain ⟨v,lt,ne⟩ := test ⟨j-i,by omega⟩
  change j-i+v.val < U.length at lt
  change digit U (j-i+v.val) ≠ digit V v.val at ne
  apply ne
  rw [← hu _ lt,show i+(j-i+v.val) = j+v.val by omega,hv _ v.isLt]

theorem by_anchors (ru : RecurrentFactor X U) (rv : RecurrentFactor X V)
    (tests : Anchor U ∧ Anchor V ∧ Incompatible U V ∧ Incompatible V U) :
    Pair X := by
  obtain ⟨au,av,uv,vu⟩ := tests
  refine ⟨U,V,anchor_mark ru au,anchor_mark rv av,0,?_⟩
  intro a _ b _ o u
  rcases le_total a b with ab | ba
  · exact Or.inl (no_meet uv o u ab)
  · exact Or.inr (no_meet vu u o ba)
def Guard (X : Past) (W : List ℤ) : Prop :=
  ∃ N, ∀ i ≥ N, X i = 3 → X (i+1) = 3 → Occurs X i W
def Sealed (W : List ℤ) : Prop :=
  3 ≤ W.length ∧ W.length ≤ 12 ∧ digit W (W.length-3) = 3 ∧
    digit W (W.length-2) = 3 ∧ digit W (W.length-1) = 2 ∧
    ∀ j : Fin W.length, j.val+3 < W.length →
      (2 ≤ j.val → digit W (j.val-2) = 3) →
      (1 ≤ j.val → digit W (j.val-1) = 3) →
      digit W j.val = 2 → digit W (j.val+1) = 2 → digit W (j.val+2) = 2 → False
instance (W : List ℤ) : Decidable (Sealed W) := by
  unfold Sealed
  infer_instance
def Different (U V : List ℤ) : Prop :=
  ∃ j : Fin U.length, j.val < V.length ∧
    digit U (U.length-1-j.val) ≠ digit V (V.length-1-j.val)
instance (U V : List ℤ) : Decidable (Different U V) := by
  unfold Different
  infer_instance
def Alone (X : Past) (W : List ℤ) : Prop :=
  ∃ N, ∀ i ≥ N, Occurs X i W →
    End332 X (i+W.length-1) ∧ ∀ s, i ≤ s → s < i+W.length-1 → ¬ End332 X s

theorem only_last (guard : Guard X [3,3,2,2,2]) (test : Sealed W) :
    Alone X W := by
  obtain ⟨N,force⟩ := guard
  obtain ⟨size,_,u,v,w,miss⟩ := test
  refine ⟨N+3,?_⟩
  intro a ha h
  refine ⟨⟨by omega,?_,?_,?_⟩,?_⟩
  · rw [show a+W.length-1-2 = a+(W.length-3) by omega,h _ (by omega),u]
  · rw [show a+W.length-1-1 = a+(W.length-2) by omega,h _ (by omega),v]
  · rw [show a+W.length-1 = a+(W.length-1) by omega,h _ (by omega),w]
  intro s lo hi e
  obtain ⟨_,s₁,s₂,s₃⟩ := e
  have gap : s+3 ≤ a+W.length-1 := by
    by_contra! short
    rcases show s = a+(W.length-3) ∨ s = a+(W.length-2) by omega with hs | hs
    · rw [hs,h _ (by omega),u] at s₃
      omega
    · rw [hs,h _ (by omega),v] at s₃
      omega
  have more := force (s-2) (by omega) s₁ (by rwa [show s-2+1 = s-1 by omega])
  have l₁ := more 3 (by decide)
  have l₂ := more 4 (by decide)
  change X (s-2+3) = 2 at l₁
  change X (s-2+4) = 2 at l₂
  apply miss ⟨s-a,by omega⟩ (by change s-a+3 < W.length; omega)
  · change 2 ≤ s-a → digit W (s-a-2) = 3
    intro le
    rw [← h (s-a-2) (by omega),show a+(s-a-2) = s-2 by omega,s₁]
  · change 1 ≤ s-a → digit W (s-a-1) = 3
    intro le
    rw [← h (s-a-1) (by omega),show a+(s-a-1) = s-1 by omega,s₂]
  · change digit W (s-a) = 2
    rw [← h (s-a) (by omega),show a+(s-a) = s by omega,s₃]
  · change digit W (s-a+1) = 2
    rw [← h (s-a+1) (by omega),show a+(s-a+1) = s-2+3 by omega,l₁]
  · change digit W (s-a+2) = 2
    rw [← h (s-a+2) (by omega),show a+(s-a+2) = s-2+4 by omega,l₂]

theorem alone_stiff {L : Data} (only : Alone (letter L) W) :
    Stiff (letter L) W := by
  obtain ⟨N,rule⟩ := only
  refine ⟨N+1,?_⟩
  intro a ha h d sq
  obtain ⟨e,absent⟩ := rule a (by omega) h
  have back := (square332 sq.1 sq.2.1 sq.2.2 e).2
  have dp := sq.1
  by_contra! lt
  exact absent _ (by omega) (by omega) back

theorem both_alone (one : Alone X U) (other : Alone X V)
    (diff : Different U V) : Apart X U V := by
  obtain ⟨N,fst⟩ := one
  obtain ⟨M,snd⟩ := other
  refine ⟨N+M+1,?_⟩
  intro a ha b hb u v
  obtain ⟨x₁,x₂⟩ := fst a (by omega) u
  obtain ⟨y₁,y₂⟩ := snd b (by omega) v
  by_contra! meet
  rcases lt_trichotomy (a+U.length-1) (b+V.length-1) with lt | eq | gt
  · exact y₂ _ (by omega) lt x₁
  · obtain ⟨s,lo,ne⟩ := diff
    have su := s.isLt
    apply ne
    rw [← u (U.length-1-s.val) (by omega),← v (V.length-1-s.val) (by omega),
        show a+(U.length-1-s.val) = b+(V.length-1-s.val) by omega]
  · exact x₂ _ (by omega) gt y₁

theorem by_seals {L : Data} (guard : Guard (letter L) [3,3,2,2,2])
    (ru : RecurrentFactor (letter L) U) (rv : RecurrentFactor (letter L) V)
    (tests : Sealed U ∧ Sealed V ∧ Different U V) :
    Pair (letter L) := by
  obtain ⟨au,av,ne⟩ := tests
  have su := only_last guard au
  have sv := only_last guard av
  obtain ⟨ul,uh,_,_,ue,_⟩ := au
  obtain ⟨vl,vh,_,_,ve,_⟩ := av
  exact ⟨U,V,⟨by omega,uh,ue,ru,alone_stiff su⟩,
    ⟨by omega,vh,ve,rv,alone_stiff sv⟩,both_alone su sv ne⟩
def missing (W : List ℤ) (p : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => decide (W.length ≤ k+3*p ∧ digit W k ≠ digit W (k+p)) || missing W p k
def blockedBelow (W : List ℤ) : ℕ → Bool
  | 0 => true
  | p+1 => missing W (p+1) (W.length-(p+1)) && blockedBelow W p
def certify : List ℤ → List ℕ → Bool
  | _, [] => true
  | W, 0::ps => blockedBelow W ((W.length-1)/2) && certify (W++[2]) ps
  | W, (p+1)::ps => decide (FullTriple W (p+1)) && certify (W++[3]) ps
lemma missing_ok {p k : ℕ} (h : missing W p k = true) :
    ∃ j < k, W.length ≤ j+3*p ∧ digit W j ≠ digit W (j+p) := by
  induction k with
  | zero => simp [missing] at h
  | succ k ih =>
    rw [missing,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨k,by omega,of_decide_eq_true h⟩
    · obtain ⟨j,lt,bad⟩ := ih h
      exact ⟨j,by omega,bad⟩
lemma blocked_ok {p k : ℕ} (h : blockedBelow W k = true)
    (pos : 0 < p) (lim : p ≤ k) :
    missing W p (W.length-p) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [blockedBelow,Bool.and_eq_true] at h
    by_cases eq : p = k+1
    · rw [eq]
      exact h.1
    · exact ih h.2 (by omega)
lemma small_ok (h : blockedBelow W ((W.length-1)/2) = true) :
    NoPartial W := by
  intro p pos low
  obtain ⟨j,lt,ge,bad⟩ := missing_ok (blocked_ok h pos (by omega))
  exact ⟨⟨j,by omega⟩,ge,by change j+p.val < W.length; omega,bad⟩
lemma certify_ok {ps : List ℕ} (test : certify W ps = true) :
    checkedSteps W ps = true := by
  induction ps generalizing W with
  | nil => rfl
  | cons p ps ih =>
    rw [checkedSteps,Bool.and_eq_true]
    cases p with
    | zero =>
      rw [certify,Bool.and_eq_true] at test
      exact ⟨decide_eq_true (small_ok test.1),ih test.2⟩
    | succ p =>
      rw [certify,Bool.and_eq_true] at test
      exact ⟨test.1,ih test.2⟩
variable {L : Data}

theorem force_suffix (hn : Witness L) (out : outputs L)
    (inv : Bits L) (h : RecurrentFactor (letter L) W)
    (ps : List ℕ) (pos : ℕ)
    (ok : certify W ps = true) (part : Inside (W++ps.map emits) V pos) :
    RecurrentFactor (letter L) V :=
  again (follow_checked hn out inv h ps (certify_ok ok)) part
def Excluded (X : Past) (W : List ℤ) : Prop :=
  ∃ N, ∀ i ≥ N, ¬ Occurs X i W
lemma eventually_omit (h : ¬ RecurrentFactor X W) : Excluded X W := by
  by_contra bad
  apply h
  intro N
  by_contra no
  exact bad ⟨N,fun i hi occ => no ⟨i,hi,occ⟩⟩
lemma force_two (inv : Bits L)
    (h : Guard (letter L) W) (bad : Excluded (letter L) (W++[3])) :
    Guard (letter L) (W++[2]) := by
  obtain ⟨N,f⟩ := h
  obtain ⟨M,g⟩ := bad
  refine ⟨N+M+1,?_⟩
  intro a ha u v
  have occ := f a (by omega) u v
  rcases letter_binary inv (a+W.length) (by omega) with two | three
  · exact occ_snoc occ two
  · exact (g a (by omega) (occ_snoc occ three)).elim
lemma start_guard (out : outputs L) (inv : Bits L) :
    Guard (letter L) [3,3,2] := by
  refine ⟨L.length+1,?_⟩
  intro a ha u v
  have two : letter L (a+2) = 2 := by
    rcases letter_binary inv (a+2) (by omega) with two | three
    · exact two
    · exact (no_three_letters out a (by omega) u v three).elim
  intro k hk
  change k < 3 at hk
  rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl
  · exact u
  · exact v
  · exact two
end BinaryPair
end Duo
end

section
namespace Duo.BinaryPair
variable {L : Data} {X : Past} {W U V : List ℤ} {i j n g : ℕ}
def firstMark : List ℤ := [3,3,2,2,2,3,2]
def lastMark : List ℤ := [2,3,2,2,2,3,2,2,2,3,3,2]
def alt1 : List ℤ := [3,3,2,3]
def target1 : List ℤ := [3,3,2,3,2,2,2,3,2]
def cert1 : List ℕ := [0,0,0,1,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified1 : certify alt1 cert1 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut1 : Inside (alt1++cert1.map emits) target1 0 := by
  decide +kernel

theorem omit1 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) firstMark)
    (np : ¬ Pair (letter L)) : Excluded (letter L) alt1 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert1 0 verified1 cut1
  exact np (by_anchors ru tr (by decide +kernel))
def alt2 : List ℤ := [3,3,2,2,3]
def target2 : List ℤ := [3,3,2,2,3,2]
def cert2 : List ℕ := [0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified2 : certify alt2 cert2 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut2 : Inside (alt2++cert2.map emits) target2 0 := by
  decide +kernel

theorem omit2 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) firstMark)
    (np : ¬ Pair (letter L)) : Excluded (letter L) alt2 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert2 0 verified2 cut2
  exact np (by_anchors ru tr (by decide +kernel))
def alt5 : List ℤ := [3,3,2,2,2,3,2,3]
def target5 : List ℤ := [3,2,2,3,2,2,2,3,3,2]
def cert5 : List ℕ := [0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,21,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified5 : certify alt5 cert5 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut5 : Inside (alt5++cert5.map emits) target5 57 := by
  decide +kernel

theorem omit5 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) lastMark)
    (guard : Guard (letter L) [3,3,2,2,2]) (np : ¬ Pair (letter L)) :
    Excluded (letter L) alt5 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert5 57 verified5 cut5
  exact np (by_seals guard ru tr (by decide +kernel))
def alt6 : List ℤ := [3,3,2,2,2,3,2,2,3]
def target6 : List ℤ := [3,2,3,2,2,2,3,3,2]
def cert6 : List ℕ := [0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,21,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified6 : certify alt6 cert6 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut6 : Inside (alt6++cert6.map emits) target6 58 := by
  decide +kernel

theorem omit6 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) lastMark)
    (guard : Guard (letter L) [3,3,2,2,2]) (np : ¬ Pair (letter L)) :
    Excluded (letter L) alt6 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert6 58 verified6 cut6
  exact np (by_seals guard ru tr (by decide +kernel))
def alt9 : List ℤ := [3,3,2,2,2,3,2,2,2,3,2,3]
def target9 : List ℤ := [3,2,2,3,3,2]
def cert9 : List ℕ := [0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,21,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified9 : certify alt9 cert9 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut9 : Inside (alt9++cert9.map emits) target9 61 := by
  decide +kernel

theorem omit9 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) lastMark)
    (guard : Guard (letter L) [3,3,2,2,2]) (np : ¬ Pair (letter L)) :
    Excluded (letter L) alt9 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert9 61 verified9 cut9
  exact np (by_seals guard ru tr (by decide +kernel))
def alt10 : List ℤ := [3,3,2,2,2,3,2,2,2,3,2,2,3]
def target10 : List ℤ := [3,2,3,3,2]
def cert10 : List ℕ := [0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,0,0,0,1,0,0,0,1,0,0,4,0,0,0,1,0,0,0,1,0,4,21,0]
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem verified10 : certify alt10 cert10 = true := by
  decide +kernel
set_option maxRecDepth 8192 in
theorem cut10 : Inside (alt10++cert10.map emits) target10 62 := by
  decide +kernel

theorem omit10 (hn : Witness L) (out : outputs L)
    (inv : Bits L) (ru : RecurrentFactor (letter L) lastMark)
    (guard : Guard (letter L) [3,3,2,2,2]) (np : ¬ Pair (letter L)) :
    Excluded (letter L) alt10 := by
  apply eventually_omit
  intro h
  have tr := force_suffix hn out inv h cert10 62 verified10 cut10
  exact np (by_seals guard ru tr (by decide +kernel))
def shortGap : List ℤ := [2,2,2,3,3]
def midGap : List ℤ := [2,2,2,3,2,2,2,3,3]
def headGap : List ℤ := [2,2,2,3]
def initial : List ℤ := [3,3]++BasicGap++BasicGap
lemma visible (out : outputs L) (late : L.length < i)
    (h : Occurs (letter L) i W) (p : ℕ) (hit : FullTriple W p) :
    Occurs (letter L) i (W++[3]) := by
  apply occ_snoc h
  obtain ⟨pos,lim,ag⟩ := hit
  let a := i+W.length-3*p-1
  have tile : Tile (letter L) (a+1) p := by
    refine ⟨pos,?_⟩
    intro k hk
    have e := ag ⟨k,hk⟩
    change digit W (W.length-3*p+k) = digit W (W.length-3*p+k+p) at e
    rw [show a+1+k = i+(W.length-3*p+k) by omega,Nat.add_assoc i,
      h (W.length-3*p+k) (by omega),h (W.length-3*p+k+p) (by omega)]
    exact e
  have val := forward_force out a p (by omega) tile
  rwa [show a+3*p+1 = i+W.length by omega] at val
lemma avoid (inv : Bits L) (hi : 0 < i)
    (h : Occurs (letter L) i W) (no : ¬ Occurs (letter L) i (W++[3])) :
    Occurs (letter L) i (W++[2]) := by
  rcases letter_binary inv (i+W.length) (by omega) with bit | bit
  · exact occ_snoc h bit
  · exact (no (occ_snoc h bit)).elim
def Choices (X : Past) (N : ℕ) : Prop :=
  ∀ i ≥ N, X i = 3 → X (i+1) = 3 →
    Occurs X (i+2) shortGap ∨ Occurs X (i+2) midGap ∨ Occurs X (i+2) BasicGap

theorem choices (out : outputs L) (inv : Bits L)
    (guard : Guard (letter L) [3,3,2,2,2])
    (not5 : Excluded (letter L) alt5) (not6 : Excluded (letter L) alt6)
    (not9 : Excluded (letter L) alt9) (not10 : Excluded (letter L) alt10) :
    ∃ N, Choices (letter L) N := by
  obtain ⟨a,f⟩ := guard
  obtain ⟨b,f5⟩ := not5
  obtain ⟨c,f6⟩ := not6
  obtain ⟨d,f9⟩ := not9
  obtain ⟨e,f10⟩ := not10
  refine ⟨a+b+c+d+e+L.length+1,?_⟩
  intro t ht u v
  have late : L.length < t := by omega
  have pos : 0 < t := by omega
  have s := visible out late (f t (by omega) u v) 1 (by decide +kernel)
  rcases letter_binary inv (t+6) (by omega) with z | z
  · have s₁ := occ_snoc s (c := 2) z
    have s₂ := avoid inv pos s₁ (f5 t (by omega))
    have s₃ := avoid inv pos s₂ (f6 t (by omega))
    have r := visible out late s₃ 1 (by decide +kernel)
    rcases letter_binary inv (t+10) (by omega) with y | y
    · have r₁ := occ_snoc r (c := 2) y
      have r₂ := avoid inv pos r₁ (f9 t (by omega))
      have r₃ := avoid inv pos r₂ (f10 t (by omega))
      have r₄ := visible out late r₃ 1 (by decide +kernel)
      have r₅ := visible out late r₄ 4 (by decide +kernel)
      exact Or.inr (Or.inr (from_inside r₅ (by decide +kernel)))
    · have m := occ_snoc r (c := 3) y
      exact Or.inr (Or.inl (from_inside m (by decide +kernel)))
  · have l := occ_snoc s (c := 3) z
    exact Or.inl (from_inside l (by decide +kernel))
def Ready (W : List ℤ) : Prop :=
  2 ≤ W.length ∧ digit W (W.length-2) = 3 ∧ digit W (W.length-1) = 3
instance (W : List ℤ) : Decidable (Ready W) := by
  unfold Ready
  infer_instance
lemma add_right (a : Occurs X i U) (b : Occurs X (i+U.length) V) :
    Occurs X i (U++V) := by
  intro u hu
  by_cases hi : u < U.length
  · rw [dig_left _ _ _ hi]
    exact a u hi
  rw [List.length_append] at hu
  let k := u-U.length
  have eq : u = k+U.length := by dsimp [k]; omega
  rw [eq,dig_right,show i+(k+U.length) = i+U.length+k by omega]
  exact b k (by omega)
lemma continue_gap (choicesAt : Choices X n) (ge : n ≤ i)
    (h : Occurs X i W) (ready : Ready W) :
    Occurs X i (W++shortGap) ∨ Occurs X i (W++midGap) ∨
    Occurs X i (W++BasicGap) := by
  obtain ⟨size,a,b⟩ := ready
  have u : X (i+W.length-2) = 3 := by
    rw [show i+W.length-2 = i+(W.length-2) by omega,h (W.length-2) (by omega),a]
  have v : X (i+W.length-2+1) = 3 := by
    rw [show i+W.length-2+1 = i+(W.length-1) by omega,h (W.length-1) (by omega),b]
  have next := choicesAt (i+W.length-2) (by omega) u v
  rw [show i+W.length-2+2 = i+W.length by omega] at next
  rcases next with next | next | next
  · exact Or.inl (add_right h next)
  · exact Or.inr (Or.inl (add_right h next))
  · exact Or.inr (Or.inr (add_right h next))
lemma continue_first (choicesAt : Choices X n) (ge : n ≤ i)
    (h : Occurs X i W) (ready : Ready W) : Occurs X i (W++headGap) := by
  obtain ⟨size,a,b⟩ := ready
  apply add_right h
  have u : X (i+W.length-2) = 3 := by
    rw [show i+W.length-2 = i+(W.length-2) by omega,h (W.length-2) (by omega),a]
  have v : X (i+W.length-2+1) = 3 := by
    rw [show i+W.length-2+1 = i+(W.length-1) by omega,h (W.length-1) (by omega),b]
  have next := choicesAt (i+W.length-2) (by omega) u v
  rw [show i+W.length-2+2 = i+W.length by omega] at next
  rcases next with next | next | next
  · exact from_inside (n := 0) next (by decide +kernel)
  · exact from_inside (n := 0) next (by decide +kernel)
  · exact from_inside (n := 0) next (by decide +kernel)
def Trap (W : List ℤ) (a p : ℕ) : Prop :=
  0 < p ∧ a+3*p ≤ W.length ∧ digit W a = 3 ∧ digit W (a+3*p-1) = 3 ∧
    ∀ u : Fin (2*p), digit W (a+u.val) = digit W (a+u.val+p)
instance (W : List ℤ) (a p : ℕ) : Decidable (Trap W a p) := by
  unfold Trap
  infer_instance

theorem no_trap (out : outputs L) (late : L.length < i)
    (h : Occurs (letter L) i W) (a p : ℕ) (test : Trap W a p) : False := by
  obtain ⟨pos,fit,begin3,end3,same⟩ := test
  let b := i+a-1
  have eq : b+1 = i+a := by dsimp [b]; omega
  have tile : Tile (letter L) (b+1) p := by
    refine ⟨pos,?_⟩
    intro k hk
    rw [eq,Nat.add_assoc i a k,Nat.add_assoc i,h (a+k) (by omega),
        h (a+k+p) (by omega)]
    exact same ⟨k,hk⟩
  have first : letter L (b+1) = 3 := by
    rw [eq,h a (by omega),begin3]
  have last : letter L (b+3*p) = 3 := by
    rw [show b+3*p = i+(a+3*p-1) by omega,h (a+3*p-1) (by omega),end3]
  have next := forward_force out b p (by omega) tile
  have run := shift_right tile (by rw [show b+1+3*p = b+3*p+1 by omega,first,next])
  have extra := forward_force out (b+1) p (by omega) run
  rw [show b+1+3*p+1 = b+3*p+2 by omega] at extra
  exact no_three_letters out (b+3*p) (by omega) last next extra
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem dead (out : outputs L) (choice : Choices (letter L) n)
    (seed : RecurrentFactor (letter L) initial) : False := by
  obtain ⟨a,ha,start⟩ := seed (n+L.length+1)
  have late : L.length < a := by omega
  have ge : n ≤ a := by omega
  have h : Occurs (letter L) a initial := start
  rcases continue_gap choice ge h (by decide +kernel) with f | f | f
  · have r := continue_first choice ge f (by decide +kernel)
    exact no_trap out late r 22 5 (by decide +kernel)
  · rcases continue_gap choice ge f (by decide +kernel) with g | g | g
    · have r := continue_first choice ge g (by decide +kernel)
      exact no_trap out late r 31 5 (by decide +kernel)
    · have r := continue_first choice ge g (by decide +kernel)
      exact no_trap out late r 18 9 (by decide +kernel)
    · exact no_trap out late g 18 9 (by decide +kernel)
  · have r := continue_first choice ge f (by decide +kernel)
    exact no_trap out late r 1 13 (by decide +kernel)

theorem exists_pair (L : Data) (hn : Witness L) (inv : Bits L) (out : outputs L)
    (start : RecurrentFactor (letter L) [3,3]) : Pair (letter L) := by
  have seed : RecurrentFactor (letter L) initial :=
    follow_checked hn out inv start (gapSteps++gapSteps) two_steps_checked
  have ru : RecurrentFactor (letter L) firstMark :=
    again seed (n := 0) (by decide +kernel)
  have rv : RecurrentFactor (letter L) lastMark :=
    again seed (n := 4) (by decide +kernel)
  by_contra np
  have a := omit1 hn out inv ru np
  have b := omit2 hn out inv ru np
  have g : Guard (letter L) [3,3,2,2,2] :=
    force_two inv (force_two inv (start_guard out inv) a) b
  obtain ⟨N,step⟩ := choices out inv g (omit5 hn out inv rv g np)
    (omit6 hn out inv rv g np) (omit9 hn out inv rv g np) (omit10 hn out inv rv g np)
  exact dead out step seed
end Duo.BinaryPair
end

section
namespace Duo
variable {w : Line} {B t p K : ℤ}
def input (w : Line) (B : ℤ) : Data := ⟨fun i => w (i-1 : ℤ),B.toNat⟩
lemma index (w : Line) (B : ℤ) (i : ℕ) : letter (input w B) i = w (i-1 : ℤ) := rfl
lemma bits (v : Actual w B 3) (stable : Stable w K) (pos : 0 < K) : Bits (input w B) := by
  intro t h
  obtain ⟨j,l,e⟩ := stable (t-1) 1 (by omega) (by omega) B
  have := (v.law j l).bounds
  have match0 := e 0 le_rfl (by decide)
  rw [add_zero,add_zero] at match0
  rw [index]
  omega
lemma witness (v : Actual w B 3) : Witness (input w B) := by
  intro t late hit
  change B.toNat < t at late
  rw [index] at hit
  obtain ⟨d,fit,cu⟩ := v.mark (t-1) (by omega) hit
  have dp := cu.1
  let a := (t-1-3*d : ℤ).toNat
  have ae : (a:ℤ) = t-1-3*d := by dsimp [a]; omega
  refine ⟨a,d.toNat,by omega,by omega,?_⟩
  intro i lo
  rw [index,index,show (↑(a+1+i:ℕ):ℤ)-1 = a+(i:ℤ) by omega,
    show (↑(a+1+i+d.toNat:ℕ):ℤ)-1 = a+(i:ℤ)+d by omega]
  exact cu.2 _ (by omega) (by omega)
lemma three (v : Actual w B 3) (late : B ≤ t) (fit : 3*p ≤ t) (cu : CuAt w t p) :
    w t = 3 := by
  have := (v.law t late).bounds
  have := v.force t p late fit cu
  omega
lemma ban (v : Actual w B 3) (late : B ≤ t)
    (a : w t = 3) (b : w (t+1) = 3) (c : w (t+2) = 3) : False := by
  have bp := v.bp
  have cu : CuAt w (t+3) 1 := by
    refine ⟨by decide,?_⟩
    intro i l r
    rcases (show i = t ∨ i = t+1 by omega) with eq|eq
    · rw [eq,a,b]
    rw [eq,b,show t+1+1 = t+2 by omega,c]
  have d := three v (by omega) (by omega) cu
  have pow : Power w (t+4) 4 1 := by
    refine ⟨by decide,?_⟩
    intro i l r
    rcases (show i = t ∨ i = t+1 ∨ i = t+2 by omega) with eq|eq|eq
    · rw [eq,a,b]
    · rw [eq,b,show t+1+1 = t+2 by omega,c]
    rw [eq,c,show t+2+1 = t+3 by omega,d]
  have := v.strong (t+4) 4 1 (by omega) (by decide) (by omega) pow
  have := (v.law (t+4) (by omega)).bounds
  omega
lemma rules (v : Actual w B 3) : outputs (input w B) := by
  constructor
  · intro a p late tile
    change B.toNat ≤ a+3*p at late
    have pp := tile.1
    rw [index,show (↑(a+3*p+1:ℕ):ℤ)-1 = a+3*(p:ℤ) by omega]
    apply three v (p:=p) (by omega) (by omega)
    refine ⟨by omega,?_⟩
    intro i lo hi
    have h := tile.2 (i-a).toNat (by omega)
    rw [index,index,show (↑(a+1+(i-a).toNat:ℕ):ℤ)-1 = i by omega,
      show (↑(a+1+(i-a).toNat+p:ℕ):ℤ)-1 = i+p by omega] at h
    exact h
  intro t l a b c
  change B.toNat < t at l
  rw [index] at a b c
  exact ban v (t:=t-1) (by omega) a (by rwa [show (t:ℤ)-1+1 = (↑(t+1:ℕ):ℤ)-1 by omega])
    (by rwa [show (t:ℤ)-1+2 = (↑(t+2:ℕ):ℤ)-1 by omega])

theorem pair (v : Actual w B 3) (stable : Stable w K) (pos : 0 < K) :
    BinaryPair.Pair (letter (input w B)) := by
  apply BinaryPair.exists_pair _ (witness v) (bits v stable pos) (rules v)
  intro N
  obtain ⟨t,hi,a,b⟩ := v.double_three N
  refine ⟨t.toNat+1,by omega,?_⟩
  intro j hj
  change j < 2 at hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rw [index,show (↑(t.toNat+1+0:ℕ):ℤ)-1 = t by omega]
    exact a
  rw [index,show (↑(t.toNat+1+1:ℕ):ℤ)-1 = t+1 by omega]
  exact b
end Duo
end

section
namespace Duo
variable {w : Line} {A C : Marker} {W U V : List ℤ} {B M t d u K : ℤ} {i : ℕ}
def Spells (w : Line) (W : List ℤ) (t : ℤ) : Prop :=
  ∀ r : ℕ, r < W.length → w (t-W.length+r) = digit W r
lemma spelling (e : (i:ℤ)+W.length-1 = t) :
    Occurs (letter (input w B)) i W ↔ Spells w W t := by
  unfold Occurs Spells
  simp only [index]
  have h (r : ℕ) : (↑(i+r:ℕ):ℤ)-1 = t-W.length+r := by omega
  simp only [h]
lemma Spells.tail (x : Spells w W t) (y : Spells w W u) : Tail w w t u W.length := by
  intro r lo hi
  let i := (W.length+r : ℤ).toNat
  have eq : (i:ℤ) = W.length+r := by dsimp [i]; omega
  rw [show t+r = t-W.length+i by omega,show u+r = u-W.length+i by omega,
    x i (by omega),y i (by omega)]
lemma Spells.transfer (x : Spells w W t) (e : Tail w w t u W.length) :
    Spells w W u := by
  intro i hi
  have g := e ((i:ℤ)-W.length) (by omega) (by omega)
  rw [show t+(i-W.length) = t-W.length+i by omega,
      show u+(i-W.length) = u-W.length+i by omega,x i hi] at g
  exact g.symm

structure Represents (w : Line) (W : List ℤ) (A : Marker) : Prop where
  length : A.len = W.length
  text : Spells w W A.stop
lemma Represents.readAt (h : Represents w W A) (u : A.ends w t)
    (e : (i:ℤ)+W.length-1 = t) (B : ℤ) : Occurs (letter (input w B)) i W := by
  apply (spelling e).mpr
  apply h.text.transfer
  rwa [← h.length]
lemma as_marker (v : Actual w B M) (h : BinaryPair.Marker (letter (input w B)) W) :
    ∃ A, Represents w W A ∧ A.recurs w ∧ 0 < A.len ∧ w (A.stop-1) = 2 ∧
      EventuallyHard w A := by
  obtain ⟨pos,_,last,freq,N,stiff⟩ := h
  obtain ⟨s,_,atS⟩ := freq 1
  let A := Marker.mk ((s:ℤ)+W.length-1) W.length
  have len : A.len = W.length := rfl
  have g : Represents w W A := ⟨len,(spelling (B:=B) (i:=s) rfl).mp atS⟩
  refine ⟨A,g,?_,by omega,?_,?_⟩
  · intro L
    obtain ⟨j,l,e⟩ := freq (L.toNat+1)
    exact ⟨(j:ℤ)+W.length-1,by omega,
      g.text.tail ((spelling (B:=B) (i:=j) rfl).mp e)⟩
  · rw [show A.stop-1 = A.stop-W.length+(↑(W.length-1:ℕ):ℤ) by omega,
      g.text _ (by omega),last]
  have bp := v.bp
  refine ⟨2*B+N+W.length,?_⟩
  intro a late hit p sq
  let j := (a+1-W.length).toNat
  have je : (j:ℤ)+W.length-1 = a := by dsimp [j]; omega
  have fit := v.square_fits (by omega) sq
  have pp := sq.1
  have cut : BinaryPair.EndSquare (letter (input w B)) (j+W.length-1) p.toNat := by
    refine ⟨by omega,by omega,?_⟩
    intro k lo hi
    have rep := sq.2 ((k:ℤ)-1-p) (by omega) (by omega)
    rw [index,index,show (↑(k-p.toNat:ℕ):ℤ)-1 = k-1-p by omega,rep,sub_add_cancel]
  have := stiff j (by omega) (g.readAt hit je B) p.toNat cut
  omega

theorem two_markers (v : Actual w B 3) (f : Stable w K) (pos : 0 < K) :
    ∃ A C, LatePair w A C := by
  obtain ⟨U,V,hu,hv,N,apart⟩ := pair v f pos
  obtain ⟨A,r,x,s,b,p⟩ := as_marker v hu
  obtain ⟨C,q,y,l,a,t⟩ := as_marker v hv
  refine ⟨A,C,x,y,s,l,b,a,p,t,N+A.len+C.len,?_⟩
  intro i j il jl u z
  have := r.length
  have := q.length
  let n := (i+1-U.length).toNat
  let m := (j+1-V.length).toNat
  have ne : (n:ℤ)+U.length-1 = i := by dsimp [n]; omega
  have me : (m:ℤ)+V.length-1 = j := by dsimp [m]; omega
  have := apart n (by omega) m (by omega) (r.readAt u ne B) (q.readAt z me B)
  omega
end Duo
end

section
section SharedEndgame
variable {w : Line} {M B : ℤ} {A C : Marker}

theorem LivePair.maximize (p : LivePair w A C) (v : Actual w B M) :
    ∃ P Q, BestPair w P Q := by
  classical
  have bound (F G : Marker) (z : LivePair w F G) : F.len+G.len ≤ 2*B := by
    have := z.oftenA.short v.toHistory z.left
    have := z.oftenC.short v.toHistory z.right
    omega
  have ex : ∃ n : ℕ, ∃ D E, LivePair w D E ∧ D.len+E.len = 2*B-n :=
    ⟨(2*B-(A.len+C.len)).toNat,A,C,p,by have := bound _ _ p; omega⟩
  obtain ⟨D,E,h,eq⟩ := Nat.find_spec ex
  refine ⟨D,E,h,?_⟩
  intro F G q
  have := bound _ _ q
  have := Nat.find_min' ex (m:=(2*B-(F.len+G.len)).toNat) ⟨F,G,q,by omega⟩
  omega
lemma StrongPair.swap (u : StrongPair w A C) : StrongPair w C A := by
  refine ⟨u.toBestPair.flip,?_⟩
  intro P Q z
  have := u.late _ _ z
  omega
end SharedEndgame
end

section
open Arxiv.Curling0912
namespace Orbit
section Helpers

/- From a hypothetical infinite orbit to the recurrence on a tail -/

-- Source: @para1lel, PR #222059
theorem crop (P T : List ℤ) (c : ℤ) (hlen : P.length + 1 ≤ T.length)
    (hc : c ∉ T) : k (P ++ [c] ++ T) = k T :=
  Restart.crop P T c hlen hc

theorem shift (L : List ℤ) (j m : ℕ) : S (S L j) m = S L (j + m) :=
  Restart.shift L j m

theorem split_last_bad (A : ℤ → Prop) [DecidablePred A] (W : List ℤ)
    (hW : ¬ ∀ x ∈ W, A x) :
    ∃ P T c, W = P ++ [c] ++ T ∧ (¬ A c) ∧
      (∀ x ∈ T, A x) := by
  induction W using List.reverseRecOn with
  | nil => simp at hW
  | append_singleton W a ih =>
    by_cases ha : A a
    · have hW' : ¬ ∀ x ∈ W, A x := by
        intro hw
        apply hW
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hw x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact ha
      obtain ⟨P, T, c, he, hc, ht⟩ := ih hW'
      refine ⟨P, T ++ [a], c, ?_, hc, ?_⟩
      · rw [he, List.append_assoc]
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ht x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact ha
    · exact ⟨W, [], a, by simp, by simpa using ha, by simp⟩

theorem restart (A : ℤ → Prop) [DecidablePred A] (L : List ℤ) (hL : L ≠ []) (N : ℕ)
    (hb : ∀ n ≥ N, A (k (S L n) : ℤ)) :
    ∃ j T, N ≤ j ∧ T ≠ [] ∧ (∀ x ∈ T, A x) ∧
      ∀ m, k (S T m) = k (S L (j + m)) := by
  by_cases hgood : ∀ x ∈ S L N, A x
  · exact ⟨N, S L N, le_rfl, S_ne_nil hL N, hgood,
      fun m => congrArg k (shift L N m)⟩
  obtain ⟨P, Q, c, he, hc, hQ⟩ := split_last_bad A (S L N) hgood
  have grow (n : ℕ) : ∃ T, S L (N + n) = P ++ [c] ++ T ∧ n ≤ T.length ∧
      (∀ x ∈ T, A x) := by
    induction n with
    | zero => exact ⟨Q, he, Nat.zero_le _, hQ⟩
    | succ n ih =>
      obtain ⟨T, ht, hn, hT⟩ := ih
      refine ⟨T ++ [(k (S L (N + n)) : ℤ)], ?_, ?_, ?_⟩
      · calc
          S L (N + (n + 1)) = S L (N + n) ++ [Int.ofNat (k (S L (N + n)))] := by
            rw [show N + (n + 1) = N + n + 1 by omega, Arxiv.Curling0912.S.eq_def]
          _ = P ++ [c] ++ (T ++ [Int.ofNat (k (S L (N + n)))]) := by rw [ht, List.append_assoc]
          _ = P ++ [c] ++ (T ++ [(k (S L (N + n)) : ℤ)]) := by rfl
      · simpa using Nat.succ_le_succ hn
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hT x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact hb (N + n) (by omega)
  obtain ⟨T, ht, hlen, hT⟩ := grow (P.length + 1)
  let j := N + (P.length + 1)
  have inv (m : ℕ) : S L (j + m) = P ++ [c] ++ S T m ∧
      (∀ x ∈ S T m, A x) := by
    induction m with
    | zero => exact ⟨ht, hT⟩
    | succ m ih =>
      have hnot : c ∉ S T m := by
        intro hm
        exact hc (ih.2 c hm)
      have same : k (S L (j + m)) = k (S T m) := by
        rw [ih.1]
        exact crop P (S T m) c (by rw [S_length]; omega) hnot
      constructor
      · calc
          S L (j + (m + 1)) = S L (j + m) ++ [Int.ofNat (k (S L (j + m)))] := by
            rw [show j + (m + 1) = j + m + 1 by omega, Arxiv.Curling0912.S.eq_def]
          _ = P ++ [c] ++ (S T m ++ [Int.ofNat (k (S T m))]) := by
            rw [same, ih.1, List.append_assoc]
          _ = P ++ [c] ++ S T (m + 1) := by simp [S]
      · have hg := hb (j + m) (by dsimp [j]; omega)
        rw [same] at hg
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ih.2 x hx
        · have hxa := List.mem_singleton.mp hx
          subst x
          exact hg
  refine ⟨j, T, by dsimp [j]; omega, ?_, hT, ?_⟩
  · intro hz
    simp [hz] at hlen
  · intro m
    rw [(inv m).1]
    exact (crop P (S T m) c (by rw [S_length]; omega) (by
      intro hm
      exact hc ((inv m).2 c hm))).symm
noncomputable def seq (L : List ℤ) (i : ℕ) : ℤ :=
  if h : i < L.length then L[i] else (k (S L (i - L.length)) : ℤ)

theorem out (L : List ℤ) (n : ℕ) :
    seq L (L.length + n) = (k (S L n) : ℤ) := by
  rw [seq, dite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem seq_eq_getElem (L : List ℤ) (n i : ℕ) (hi : i < (S L n).length) :
    (S L n)[i] = seq L i := by
  induction n with
  | zero =>
    change i < L.length at hi
    change L[i] = _
    rw [seq, dite_eq_left hi]
  | succ n ih =>
    have e := S_length L n
    have d := S_length L (n+1)
    change i < ((S L n) ++ [Int.ofNat (k (S L n))]).length at hi
    change ((S L n) ++ [Int.ofNat (k (S L n))])[i]'hi = _
    by_cases h : i < (S L n).length
    · rw [List.getElem_append_left h, ih h]
    · have eq : i = L.length + n := by simp [List.length_append] at hi; omega
      subst i
      rw [List.getElem_append_right (by omega), out]
      simp [S_length]
def Per (f : ℕ → ℤ) (N s p : ℕ) : Prop :=
  s ≤ N ∧ ∀ i, N ≤ i + s → i + p < N → f i = f (i+p)
def SuffixPow (L : List ℤ) (n r p : ℕ) : Prop :=
  Per (seq L) (L.length+n) (r*p) p

theorem repLen (r : ℕ) (Y : List ℤ) :
    (List.replicate r Y).flatten.length = r * Y.length := by
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate_nat]

theorem readAt {W X Y Z : List ℤ} (e : W = X ++ Y ++ Z)
    (j : ℕ) (hj : j < Y.length) : seq W (X.length+j) = Y[j] := by
  subst W
  rw [seq, dite_eq_left (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_append_right (by omega)]
  simp

theorem block {W X Y : List ℤ} {r : ℕ}
    (e : W = X ++ (List.replicate r Y).flatten) (hr : 1 ≤ r) :
    Per (seq W) W.length (r*Y.length) Y.length := by
  cases r with
  | zero => omega
  | succ r =>
    let R := (List.replicate r Y).flatten
    have a : W = X ++ R ++ Y := by
      rw [e, List.replicate_succ', List.flatten_append, List.flatten_singleton,
        List.append_assoc]
    have b : W = X ++ Y ++ R := by
      rw [e, List.replicate_succ, List.flatten_cons, List.append_assoc]
    have d : W.length = X.length + R.length + Y.length := by
      rw [a, List.length_append, List.length_append]
    have l : R.length = r * Y.length := repLen _ _
    rw [Nat.succ_mul]
    refine ⟨by omega, ?_⟩
    intro i hi hj
    have h : i-X.length < R.length := by omega
    have u := readAt a _ h
    have v := readAt (W := W) (X := X ++ Y) (Y := R) (Z := [])
      (by rw [List.append_nil, b]) _ h
    rw [List.length_append, show X.length + Y.length + (i-X.length) = i+Y.length by omega] at v
    rw [show X.length + (i-X.length) = i by omega] at u
    exact u.trans v.symm

theorem realize (W : List ℤ) (r p : ℕ) (hp : 0 < p) (hr : 1 ≤ r)
    (h : Per (seq W) W.length (r*p) p) :
    ∃ X Y : List ℤ, Y.length = p ∧ W = X ++ (List.replicate r Y).flatten := by
  have hs := h.1
  have ht : p ≤ r*p := by simpa using Nat.mul_le_mul_right p hr
  let X := W.take (W.length-r*p)
  let Y := W.drop (W.length-p)
  let V := X ++ (List.replicate r Y).flatten
  have lx : X.length = W.length-r*p := by
    unfold X
    rw [List.length_take, min_eq_left (by omega)]
  have ly : Y.length = p := by
    unfold Y
    rw [List.length_drop]
    omega
  have lv : V.length = W.length := by
    dsimp [V]
    rw [List.length_append, lx, repLen, ly]
    omega
  have hv := block (W := V) (X := X) (Y := Y) (r := r) rfl hr
  rw [lv, ly] at hv
  have eq (i : ℕ) (hi : i < W.length) : seq W i = seq V i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases a : i < X.length
      · have b : i < V.length := by omega
        rw [seq, dite_eq_left hi, seq, dite_eq_left b]
        unfold V
        rw [List.getElem_append_left a]
        simp only [X, List.getElem_take]
      by_cases b : i < X.length + p
      · have c : i-X.length < Y.length := by omega
        have u := readAt (W := V) (X := X) (Y := Y)
          (Z := (List.replicate (r-1) Y).flatten) (by
            have head : List.replicate r Y = Y :: List.replicate (r-1) Y := by
              cases r with
              | zero => omega
              | succ r => rfl
            unfold V
            rw [head, List.flatten_cons, List.append_assoc]) _ c
        rw [show X.length + (i-X.length) = i by omega] at u
        rw [u]
        have step (m : ℕ) (hm : i + m*p < W.length) :
            seq W i = seq W (i+m*p) := by
          induction m with
          | zero => simp
          | succ m ih' =>
            rw [Nat.succ_mul, ← Nat.add_assoc] at hm ⊢
            exact (ih' (by omega)).trans (h.2 _ (by omega) hm)
        have d : i+(r-1)*p = W.length-p+(i-X.length) := by
          rw [Nat.sub_mul, one_mul]
          omega
        have u' := step (r-1) (by omega)
        rw [d] at u'
        rw [u', seq, dite_eq_left (by omega)]
        simp only [Y, List.getElem_drop]
      have u := h.2 (i-p) (by omega) (by omega)
      have v := hv.2 (i-p) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ i)] at u v
      exact u.symm.trans ((ih (i-p) (by omega) (by omega)).trans v)
  refine ⟨X, Y, ly, List.ext_getElem lv.symm ?_⟩
  intro i hi hj
  change W[i]'hi = V[i]'hj
  simpa only [seq, dite_eq_left hi, dite_eq_left (show i < V.length from hj)] using eq i hi

theorem agree (L : List ℤ) (n i : ℕ) (hi : i < L.length+n) :
    seq (S L n) i = seq L i := by
  have h : i < (S L n).length := by rwa [S_length]
  rw [seq, dite_eq_left h, seq_eq_getElem]

theorem hasPower_iff_periodic (L : List ℤ) (n r p : ℕ) (hp : 0 < p) (hr : 1 ≤ r) :
    (∃ X Y : List ℤ, Y.length = p ∧ S L n = X ++ (List.replicate r Y).flatten) ↔
      SuffixPow L n r p := by
  constructor
  · rintro ⟨X,Y,rfl,e⟩
    have b := block e hr
    rw [S_length] at b
    refine ⟨b.1, fun i a c => ?_⟩
    rw [← agree L n i (by omega), ← agree L n (i+Y.length) c]
    exact b.2 i a c
  · intro h
    apply realize _ _ _ hp hr
    rw [S_length]
    refine ⟨h.1, fun i a c => ?_⟩
    rw [agree L n i (by omega), agree L n _ c]
    exact h.2 i a c
variable {L : List ℤ} {n r p q M : ℕ}

theorem lower (hp : 0 < p) (hr : 1 ≤ r) (h : SuffixPow L n r p) :
    r ≤ k (S L n) := by
  obtain ⟨X,Y,l,e⟩ := (hasPower_iff_periodic L n r p hp hr).mpr h
  exact le_csSup (bddAbove_exponents (S L n)) ⟨X,Y,List.length_pos_iff.mp (by omega),e⟩

theorem witness (hL : L ≠ []) (_hr : 1 ≤ r) (h : r ≤ k (S L n)) :
    ∃ p, 0 < p ∧ SuffixPow L n r p := by
  obtain ⟨X,Y,y,e⟩ := k_attained (S_ne_nil hL n)
  have hp := List.length_pos_iff.mpr y
  have b := (hasPower_iff_periodic L n _ _ hp (one_le_k (S_ne_nil hL n))).mp ⟨X,Y,rfl,e⟩
  have d := Nat.mul_le_mul_right Y.length h
  exact ⟨_,hp,le_trans d b.1,fun i a c => b.2 i (by omega) c⟩

theorem descent (a : SuffixPow L n 3 p) (pn : p ≤ n)
    (b : SuffixPow L (n-p) 3 q) (lt : q < p) : SuffixPow L n 3 q := by
  have s := a.1
  refine ⟨by omega, ?_⟩
  intro i hi hj
  by_cases c : i+q < L.length+(n-p)
  · exact b.2 i (by omega) c
  have u := a.2 (i-p) (by omega) (by omega)
  have v := a.2 (i-p+q) (by omega) (by omega)
  have w := b.2 (i-p) (by omega) (by omega)
  rw [show i-p+p = i by omega] at u
  rw [show i-p+q+p = i+q by omega] at v
  exact u.symm.trans (w.trans v)
def Often (f : ℕ → ℕ) (a : ℕ) : Prop := ∀ N, ∃ i ≥ N, f i = a

theorem peak (f : ℕ → ℕ) (B : ℕ) (bound : ∀ i, f i ≤ B) :
    ∃ d N, Often f d ∧ ∀ i ≥ N, Often f (f i) ∧ f i ≤ d := by
  classical
  have cut (b : ℕ) : ∃ N, ∀ i ≥ N, f i ≤ b → Often f (f i) := by
    induction b with
    | zero =>
      by_cases h : Often f 0
      · exact ⟨0, fun i _ hi => by rwa [show f i = 0 by omega]⟩
      unfold Often at h
      push Not at h
      obtain ⟨N,hN⟩ := h
      exact ⟨N, fun i hi h' => False.elim (hN i hi (by omega))⟩
    | succ b ih =>
      obtain ⟨N,hN⟩ := ih
      by_cases h : Often f (b+1)
      · refine ⟨N, fun i hi h' => ?_⟩
        by_cases e : f i = b+1
        · rwa [e]
        exact hN i hi (by omega)
      unfold Often at h
      push Not at h
      obtain ⟨K,hK⟩ := h
      refine ⟨N+K, fun i hi h' => hN i (by omega) ?_⟩
      have := hK i (by omega)
      omega
  obtain ⟨N,hN⟩ := cut B
  let A := (Finset.range (B+1)).filter (Often f)
  have mem (i : ℕ) (hi : N ≤ i) : f i ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound i)), hN i hi (bound i)⟩
  have ne : A.Nonempty := ⟨_,mem N le_rfl⟩
  exact ⟨A.max' ne,N,(Finset.mem_filter.mp (A.max'_mem ne)).2,
    fun i hi => ⟨hN i hi (bound i), A.le_max' _ (mem i hi)⟩⟩
noncomputable def val (T : List ℤ) (i : ℕ) := k (S T i)

theorem two (hL : L ≠ []) (bounds : ∀ i, 2 ≤ val L i ∧ val L i ≤ M) :
    Often (val L) 2 := by
  classical
  by_contra bad
  unfold Often at bad
  push Not at bad
  obtain ⟨K,hK⟩ := bad
  have ex (i : ℕ) : ∃ p, 0 < p ∧ SuffixPow L (K+i) 3 p := by
    apply witness (n := K+i) (r := 3) hL (by decide)
    change 3 ≤ val L (K+i)
    have miss := hK (K+i) (by omega)
    have low := (bounds (K+i)).1
    omega
  let f := fun i => Nat.find (ex i)
  have spec (i : ℕ) : 0 < f i ∧ SuffixPow L (K+i) 3 (f i) := Nat.find_spec (ex i)
  have back (i : ℕ) (hi : f i ≤ i) : f i ≤ f (i-f i) := by
    by_contra! lt
    have b := (spec (i-f i)).2
    rw [show K+(i-f i) = K+i-f i by omega] at b
    exact Nat.find_min (ex i) lt ⟨(spec _).1, descent (spec i).2 (by omega) b lt⟩
  have small (i : ℕ) : f i ≤ L.length+K := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have pos := (spec i).1
      have len := (spec i).2.1
      by_cases le : f i ≤ i
      · exact (back i le).trans (ih _ (by omega : i-f i < i))
      omega
  obtain ⟨d,N,hd,hN⟩ := peak f _ small
  have grow (m i : ℕ) (hi : N+m*d ≤ i) (e : f i = d) :
      SuffixPow L (K+i) (m+3) d := by
    induction m generalizing i with
    | zero =>
      rw [← e]
      exact (spec i).2
    | succ m ih =>
      rw [Nat.succ_mul] at hi
      have b := back i (by omega)
      rw [e] at b
      have u := (hN (i-d) (by omega)).2
      have a := ih (i-d) (by omega) (by omega)
      have c := (spec i).2
      rw [e] at c
      have s := a.1
      unfold SuffixPow
      rw [show m.succ+3 = (m+3).succ by omega, Nat.succ_mul]
      refine ⟨by omega, ?_⟩
      intro j hj hk
      by_cases t : j+d < L.length+(K+(i-d))
      · exact a.2 j (by omega) t
      exact c.2 j (by omega) hk
  obtain ⟨i,hi,e⟩ := hd (N+M*d)
  have pos : 0 < d := by rw [← e]; exact (spec i).1
  have lo := lower pos (by omega : 1 ≤ M+3) (grow M i hi e)
  have up := (bounds (K+i)).2
  unfold val at up
  omega

theorem gap (hL : L ≠ []) (lo : ∀ i, 2 ≤ val L i)
    (i g : ℕ) (hg : g ≤ i)
    (free : ∀ t, i ≤ t+g → t < i → seq L t ≠ seq L i) : g < L.length := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases a : i < L.length
    · omega
    obtain ⟨p,hp,b⟩ := witness (n := i-L.length+1) hL (by decide : 1 ≤ 2) (lo _)
    have d := b.1
    have e := b.2 (i-p) (by omega) (by omega)
    rw [show i-p+p = i by omega] at e
    have gp : g < p := by
      by_contra! h
      exact free (i-p) (by omega) (by omega) e
    apply ih (i-p) (by omega) (by omega)
    intro t ht hu eq
    have u := b.2 t (by omega) (by omega)
    exact free (t+p) (by omega) (by omega) (u.symm.trans (eq.trans e))

theorem support (hL : L ≠ []) (lo : ∀ i, 2 ≤ val L i) (i : ℕ) :
    seq L i ∈ L := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases a : i < L.length
    · rw [seq, dite_eq_left a]
      exact List.getElem_mem _
    obtain ⟨p,hp,b⟩ := witness (n := i-L.length+1) hL (by decide : 1 ≤ 2) (lo _)
    have d := b.1
    have e := b.2 (i-p) (by omega) (by omega)
    rw [show i-p+p = i by omega] at e
    rw [← e]
    exact ih _ (by omega)
def Windows (T : List ℤ) (m : ℕ) : Prop :=
  ∀ n a : ℕ, 2 ≤ a → a ≤ m →
    ∃ j, n ≤ j ∧ j < n + T.length ∧ k (S T j) = a

theorem rise (i : ℕ) : val L (i+1) ≤ val L i + 1 := by
  by_contra! bad
  have ne : S L (i+1) ≠ [] := by
    have := S_length L (i+1)
    exact List.length_pos_iff.mp (by omega)
  obtain ⟨X,Y,y,e⟩ := k_attained ne
  have hp := List.length_pos_iff.mpr y
  have b := (hasPower_iff_periodic L (i+1) _ _ hp (one_le_k ne)).mp ⟨X,Y,rfl,e⟩
  have d := b.1
  unfold val at bad
  have u := Nat.mul_le_mul_right Y.length
    (show (k (S L i)+1).succ ≤ k (S L (i+1)) from bad)
  rw [Nat.succ_mul] at u
  have a : SuffixPow L i (k (S L i)+1) Y.length :=
    ⟨by omega, fun j hj hk => b.2 j (by omega) (by omega)⟩
  exact Nat.not_succ_le_self _ (lower hp (by omega) a)

theorem windows (hL : L ≠ []) (bounds : ∀ i, 2 ≤ val L i ∧ val L i ≤ M)
    (high : Often (val L) M) : Windows L M := by
  classical
  intro n a ha am
  obtain ⟨i,hi,ei⟩ := two hL bounds n
  obtain ⟨m,hm,em⟩ := high i
  have reach (t : ℕ) (ht : i ≤ t) (hu : a ≤ val L t) : ∃ j ≥ n, val L j = a := by
    induction t with
    | zero =>
      have e : i = 0 := by omega
      subst i
      exact ⟨0,hi,by omega⟩
    | succ t ih =>
      by_cases e : val L (t+1) = a
      · exact ⟨t+1,by omega,e⟩
      have := rise (L := L) t
      apply ih
      · by_contra! h
        rw [show i = t+1 by omega] at ei
        omega
      omega
  have ex := reach m hm (by omega)
  let j := Nat.find ex
  have hj : n ≤ j ∧ val L j = a := Nat.find_spec ex
  have g := gap hL (fun t => (bounds t).1) (L.length+j) (j-n) (by omega)
  have small : j-n < L.length := by
    apply g
    intro t ht hu e
    rw [show t = L.length+(t-L.length) by omega, out, out] at e
    apply Nat.find_min ex (show t-L.length < j by omega)
    refine ⟨by omega, ?_⟩
    have u := hj.2
    unfold val at u ⊢
    omega
  exact ⟨j,hj.1,by omega,hj.2⟩
def Short (T : List ℤ) : Prop :=
  ∀ n, 4 ≤ k (S T n) → ∀ X Y : List ℤ, Y ≠ [] →
    S T n = X ++ (List.replicate (k (S T n)) Y).flatten →
    k (S T n) * Y.length < T.length

theorem barrier {j : ℕ} (hj : j < n) (ej : k (S L j) = 2)
    (last : ∀ i, j < i → i < n → k (S L i) ≠ 2)
    (hr : 4 ≤ r) (hp : 0 < p) (h : SuffixPow L n r p) : r*p < n-j := by
  have d := h.1
  by_cases a : j+p < n
  · by_contra! bad
    have e := h.2 (L.length+j) (by omega) (by omega)
    rw [Nat.add_assoc, out, out, ej] at e
    exact last (j+p) (by omega) a (by omega)
  have u := Nat.mul_le_mul_right p hr
  have b : SuffixPow L j 3 p := ⟨by omega, fun i hi hu => h.2 i (by omega) (by omega)⟩
  have := lower hp (by decide : 1 ≤ 3) b
  omega

theorem shortAfter (win : Windows L M) (hm : 4 ≤ M)
    (z : ℕ) (ez : k (S L z) = 2) : Short (S L (z+1)) := by
  intro n hn X Y y e
  rw [shift] at hn e ⊢
  have last (t : ℕ) : ∃ j, z ≤ j ∧ j < z+1+t ∧ k (S L j) = 2 ∧
      ∀ i, j < i → i < z+1+t → k (S L i) ≠ 2 := by
    induction t with
    | zero => exact ⟨z,le_rfl,by omega,ez,fun i a b => by omega⟩
    | succ t ih =>
      by_cases c : k (S L (z+1+t)) = 2
      · exact ⟨z+1+t,by omega,by omega,c,fun i a b => by omega⟩
      obtain ⟨j,a,b,d,f⟩ := ih
      refine ⟨j,a,by omega,d,fun i hi hu => ?_⟩
      by_cases u : i = z+1+t
      · rwa [u]
      exact f i hi (by omega)
  obtain ⟨j,a,b,d,f⟩ := last n
  have hp := List.length_pos_iff.mpr y
  have h := (hasPower_iff_periodic L (z+1+n) _ _ hp (by omega : 1 ≤ k (S L (z+1+n)))).mp
    ⟨X,Y,rfl,e⟩
  have s := barrier b d f hn hp h
  rw [S_length]
  by_cases u : z+1+n-j ≤ L.length
  · omega
  obtain ⟨i,hi,hu,ei⟩ := win (j+1) 2 le_rfl (by omega)
  exact False.elim (f i (by omega) (by omega) ei)

theorem highCube (hL : L ≠ []) (sh : Short L) (hn : 4 ≤ k (S L n)) :
    ∃ p, 0 < p ∧ SuffixPow L n (k (S L n)) p ∧ k (S L n)*p < L.length := by
  obtain ⟨X,Y,hy,e⟩ := k_attained (S_ne_nil hL n)
  have hp := List.length_pos_iff.mpr hy
  exact ⟨_,hp,(hasPower_iff_periodic L n _ _ hp (one_le_k (S_ne_nil hL n))).mp
    ⟨X,Y,rfl,e⟩, sh n hn X Y hy e⟩

theorem boundSeed (hL : L ≠ []) (lo : ∀ i, 2 ≤ val L i) :
    ∃ B, ∀ i, val L i ≤ B := by
  let A := (L.map Int.toNat).toFinset
  have mem (i : ℕ) : val L i ∈ A := by
    have h := support hL lo (L.length+i)
    rw [out] at h
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,by simp [val]⟩)
  have ne : A.Nonempty := ⟨_,mem 0⟩
  exact ⟨A.max' ne, fun i => A.le_max' _ (mem i)⟩

theorem transfer {T : List ℤ} {j : ℕ}
    (same : ∀ m, k (S T m) = k (S L (j+m))) (h : Often (val L) M) :
    Often (val T) M := by
  intro N
  obtain ⟨i,hi,e⟩ := h (j+N)
  refine ⟨i-j,by omega,?_⟩
  unfold val
  rw [same,show j+(i-j) = i by omega]
  exact e
end Helpers
end Orbit
open Arxiv.Curling0912
namespace Orbit
variable {T L : List ℤ} {M : ℕ} {t p r : ℤ}

structure Cropped (T : List ℤ) (M : ℕ) : Prop where
  ne : T ≠ []
  top : 3 ≤ M
  seed : ∀ x ∈ T, 2 ≤ x ∧ x ≤ (M:ℤ)
  bounds : ∀ n, 2 ≤ val T n ∧ val T n ≤ M
  win : Windows T M
  sh : Short T
noncomputable def tape (T : List ℤ) : Line := fun i =>
  if i < 0 then 0 else seq T i.toNat
lemma tape_out (T : List ℤ) (n : ℕ) :
    tape T (T.length+n : ℤ) = (k (S T n) : ℤ) := by
  simp only [tape,ite_eq_right (by omega : ¬ (T.length+n : ℤ) < 0)]
  rw [show (T.length+n : ℤ).toNat = T.length+n by omega,out]
lemma pos_time (ht : T.length ≤ t) : ∃ n : ℕ, t = (T.length+n : ℤ) :=
  ⟨(t-T.length).toNat,by omega⟩
lemma as_int {n r p : ℕ} (pos : 0 < p) (v : SuffixPow T n r p) :
    (r:ℤ)*p ≤ (T.length+n:ℤ) ∧ Power (tape T) (T.length+n : ℤ) r p := by
  have cast : (r:ℤ)*p = (↑(r*p:ℕ) : ℤ) := (Int.natCast_mul r p).symm
  have len := v.1
  refine ⟨by omega,by omega,?_⟩
  intro i lo hi
  have nn : 0 ≤ i := by omega
  have e := v.2 i.toNat (by omega) (by omega)
  simp only [tape,ite_eq_right (by omega : ¬ i < 0),ite_eq_right (by omega : ¬ i+(p:ℤ) < 0)]
  rwa [show (i+(p:ℤ)).toNat = i.toNat+p by omega]
lemma as_nat {n : ℕ} (pos : 0 < r) (len : r*p ≤ (T.length+n:ℤ))
    (w : Power (tape T) (T.length+n : ℤ) r p) : SuffixPow T n r.toNat p.toNat := by
  have pp := w.1
  have cast : (↑(r.toNat*p.toNat:ℕ) : ℤ) = r*p := by
    rw [Int.natCast_mul,Int.toNat_of_nonneg pos.le,Int.toNat_of_nonneg pp.le]
  refine ⟨by omega,?_⟩
  intro i lo hi
  have e := w.2 i (by omega) (by omega)
  simp only [tape,ite_eq_right (by omega : ¬ (i:ℤ) < 0),
    ite_eq_right (by omega : ¬ (i:ℤ)+p < 0),Int.toNat_natCast] at e
  rwa [show ((i:ℤ)+p).toNat = i+p.toNat by omega] at e
lemma Cropped.force (_g : Cropped T M) (ht : T.length ≤ t) (pos : 0 < r)
    (fit : r*p ≤ t) (pow : Power (tape T) t r p) : r ≤ tape T t := by
  obtain ⟨n,rfl⟩ := pos_time ht
  have pp := pow.1
  have le := lower (by omega) (by omega) (as_nat pos fit pow)
  rw [tape_out]
  omega
lemma Cropped.localRule (g : Cropped T M) (ht : T.length ≤ t) :
    LocalRule (tape T) t T.length M := by
  refine ⟨?_,?_,fun r p hr le pow => g.force ht (by omega) (le.trans ht) pow⟩
  · obtain ⟨n,rfl⟩ := pos_time ht
    have b := g.bounds n
    unfold val at b
    rw [tape_out]
    omega
  · obtain ⟨n,rfl⟩ := pos_time ht
    rw [tape_out]
    intro hi
    obtain ⟨p,pos,w,len⟩ := highCube (n:=n) g.ne g.sh (by omega)
    refine ⟨p,(as_int pos w).2,?_⟩
    rw [← Int.natCast_mul]
    omega
lemma Cropped.history (g : Cropped T M) : History (tape T) T.length M := by
  have len := List.length_pos_iff.mpr g.ne
  refine ⟨by omega,fun i neg => by simp [tape,neg],fun _ ht => g.localRule ht,
    ?_,fun i p ht fit cu => g.force ht (by omega) fit cu,?_⟩
  · intro i hi
    obtain ⟨n,rfl⟩ := pos_time hi
    obtain ⟨p,pos,w⟩ := witness g.ne (by decide : 1 ≤ 2) (g.bounds n).1
    exact ⟨p,(as_int pos w).2⟩
  · intro i hi hit
    obtain ⟨n,rfl⟩ := pos_time hi
    rw [tape_out] at hit
    obtain ⟨p,pos,w⟩ := witness (n:=n) g.ne (by decide : 1 ≤ 3) (by omega)
    exact ⟨p,as_int pos w⟩
lemma Cropped.window (g : Cropped T M) (late : 2*(T.length:ℤ) ≤ t) :
    Window (tape T) t T.length M := by
  intro z lo hi
  obtain ⟨j,l,u,e⟩ := g.win (t-2*T.length).toNat z.toNat (by omega) (by omega)
  refine ⟨T.length+j,by omega,by omega,?_⟩
  rw [tape_out,e]
  omega
end Orbit

section CroppedOrbits
variable {T : List ℤ} {M : ℕ}

theorem Orbit.Cropped.actual (g : Orbit.Cropped T M) :
    Actual (Orbit.tape T) T.length M := by
  have top := g.top
  exact ⟨g.history,by omega,fun _ _ _ late hr len pow =>
    g.force late (by omega) len pow,fun _ late => g.window late⟩
end CroppedOrbits

namespace Orbit

theorem binary_orbit (L : List ℤ) (hL : L ≠ []) (binary : ∀ x ∈ L, x = 2 ∨ x = 3)
    (never : ∀ n, k (S L n) ≠ 1) : Cropped L 3 := by
  have lo (n : ℕ) : 2 ≤ val L n := by
    have := one_le_k (S_ne_nil hL n)
    have := never n
    unfold val
    omega
  have bounds (n : ℕ) : 2 ≤ val L n ∧ val L n ≤ 3 := by
    have e := support hL lo (L.length+n)
    rw [out] at e
    have := binary _ e
    exact ⟨lo n,by unfold val; omega⟩
  have high : Often (val L) 3 := by
    intro N
    by_contra! bad
    have two (i : ℕ) (l : L.length+N ≤ i) : seq L i = 2 := by
      have e := bad (i-L.length) (by omega)
      have b := bounds (i-L.length)
      unfold val at b e
      rw [show i = L.length+(i-L.length) by omega,out]
      omega
    have triple : SuffixPow L (N+3) 3 1 := by
      refine ⟨by omega,?_⟩
      intro i l r
      rw [two i (by omega),two (i+1) (by omega)]
    have := lower (by decide) (by decide) triple
    have a := bad (N+3) (by omega)
    have b := bounds (N+3)
    unfold val at a b
    omega
  refine ⟨hL,le_rfl,fun x hx => by have := binary x hx; omega,
    bounds,windows hL bounds high,?_⟩
  intro n big
  have := bounds n
  unfold val at this
  omega
end Orbit

namespace Orbit

theorem cropWitness (L : List ℤ) (hL : L ≠ []) (never : ∀ i, k (S L i) ≠ 1)
    (bad : ¬ ∃ N : ℕ, ∀ i ≥ N, k (S L i) ≤ 3) :
    ∃ M T j, 4 ≤ M ∧ Cropped T M ∧ ∀ i, k (S T i) = k (S L (j+i)) := by
  classical
  have lo (i : ℕ) : 2 ≤ val L i := by
    have := one_le_k (S_ne_nil hL i)
    have h := never i
    unfold val
    omega
  obtain ⟨B,hB⟩ := boundSeed hL lo
  obtain ⟨M,N,high,tail⟩ := peak (val L) B hB
  have hm : 4 ≤ M := by
    by_contra! h
    apply bad
    exact ⟨N,fun i hi => (tail i hi).2.trans (by omega)⟩
  let A := fun x : ℤ => 2 ≤ x ∧ x ≤ (M : ℤ)
  have good (i : ℕ) (hi : N ≤ i) : A (k (S L i) : ℤ) := by
    have u := lo i
    have v := (tail i hi).2
    unfold val at u v
    dsimp [A]
    omega
  obtain ⟨j,U,hj,hU,alphabet,same⟩ := restart A L hL N good
  have bounds (i : ℕ) : 2 ≤ val U i ∧ val U i ≤ M := by
    unfold val
    rw [same]
    exact ⟨lo _,(tail _ (by omega : N ≤ j+i)).2⟩
  have top := transfer same high
  obtain ⟨z,_,ez⟩ := two hU bounds 0
  let T := S U (z+1)
  have ht : T ≠ [] := S_ne_nil hU _
  have eq (i : ℕ) : k (S T i) = k (S U (z+1+i)) := congrArg k (shift U _ _)
  have bt (i : ℕ) : 2 ≤ val T i ∧ val T i ≤ M := by
    unfold val
    rw [eq]
    exact bounds _
  have atT (x : ℤ) (hx : x ∈ T) : A x := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    change A ((S U (z+1))[i]'hi)
    rw [seq_eq_getElem]
    exact alphabet _ (support hU (fun t => (bounds t).1) i)
  have win := windows ht bt (transfer eq top)
  have sh : Short T := shortAfter (windows hU bounds top) hm z ez
  refine ⟨M,T,j+(z+1),hm,⟨ht,by omega,atT,bt,win,sh⟩,?_⟩
  intro i
  rw [eq,same,Nat.add_assoc j (z+1) i]
end Orbit

theorem finish_binary (ban : ∀ w B, Actual w B 3 → False) :
    Restart.Binary := by
  intro L ne binary
  by_contra! live
  exact ban _ _ (Orbit.binary_orbit L ne binary live).actual

theorem finish_upper (ban : ∀ w B M, 4 ≤ M → Actual w B M → False) :
    Restart.TailBound := by
  intro L ne never
  by_contra bad
  obtain ⟨M,T,_,hm,g,_⟩ := Orbit.cropWitness L ne never bad
  exact ban _ _ _ (by omega) g.actual
end

section
section DiscardingPrefixes
variable {w x z : Line} {B M t d p i a h n k r b : ℤ}

/- Bounding the hard words and fixing the two longest rows -/

lemma Actual.square_inside (v : Actual w B M) (h : Internal w a k B)
    (s : Short w t d) (late : 2*a+6*k < t) : a+2*d ≤ t := by
  have := v.bp
  have := h.nn
  have := h.bound
  have fit := v.square_fits (by omega) s.1
  by_contra! bad
  obtain ⟨j,nj,_,ne,pat⟩ := v.mismatch s.1 fit (by omega)
  have avoid (i p : ℤ) (c : CuAt w i p) (l : a+3*k < i) : a+3*p < i := by
    have := h.inside (i-a) p (by omega) (by rwa [show a+(i-a) = i by omega])
    omega
  by_cases e : d ≤ j
  · have := avoid (t+d) d ⟨s.1.1,pat.sub (by omega) (by omega)⟩ (by omega)
    omega
  obtain ⟨i,p,side,_,_,cu,long⟩ := v.expose
    (pat.tail (i:=t-d+j) (h:=d+j) (by omega) le_rfl)
    (by omega) (by omega) (by omega) ne
  have := avoid i p cu.1 (by omega)
  have eq : i = t+j := by omega
  by_cases u : j ≤ p
  · exact s.2 p (by omega) (cu.1.square (by omega) (by omega))
  exact cu.forbidAbove (by omega : p < d) (by omega) (pat.sub
    (show t-2*d ≤ t-d by omega) le_rfl) (by omega) (by omega) (by omega)

theorem Actual.recropDirect (v : Actual w B M) (nn : 0 ≤ a) :
    ∃ D : ℤ, B ≤ D ∧ Actual (repad w a) D M := by
  obtain ⟨K,inK⟩ := v.internal a.toNat
  have h := inK a nn (by omega)
  have bound := h.bound
  let D := a+6*K+1
  have de : D = a+6*K+1 := rfl
  have bp := v.bp
  have f := v.enlarge (show B ≤ D by omega)
  have strong (i r p : ℤ) (hi : D ≤ i) (hr : 3 ≤ r) (fit : r*p ≤ i)
      (pow : Power (repad w a) i r p) : r ≤ repad w a i := by
    rw [repad_at (by omega)]
    exact v.strong _ r p (by omega) hr (by omega) ((repad_power fit).mp pow)
  refine ⟨D,by omega,⟨⟨by omega,fun _ h => ite_eq_left h,?_,?_,?_,?_⟩,v.top,strong,?_⟩⟩
  · intro i hi
    have g := f.law (a+i) (by omega)
    refine ⟨by rw [repad_at (by omega)]; exact g.bounds,?_,?_⟩
    · rw [repad_at (by omega)]
      intro high
      obtain ⟨p,u,l⟩ := g.high high
      exact ⟨p,(repad_power (l.trans hi)).mpr u,l⟩
    exact fun r p hr le => strong i r p hi (by omega) (le.trans hi)
  · intro i hi
    obtain ⟨_,s⟩ := v.support (a+i) (by omega)
    obtain ⟨d,_,sq⟩ := leastSquare s
    have := v.square_inside h sq (by omega)
    have e : Same (offset w a) (repad w a) (i-2*d) i :=
      fun _ l _ => (repad_at (by omega)).symm
    have h : SqAt (offset w a) i d := offset_square.mpr sq.1
    exact ⟨d,h.1,e.move h.1 h.2⟩
  · exact fun i p hi le => strong i 3 p hi le_rfl le
  · intro i hi hit
    rw [repad_at (by omega)] at hit
    obtain ⟨p,fit,u⟩ := v.mark _ (by omega) hit
    have le := (h.inside i p (by omega) u).le
    exact ⟨p,le,(repad_power (r:=3) le).mpr u⟩
  intro i hi k l h
  obtain ⟨j,lo,r,g⟩ := v.windows (a+i) (by omega) k l h
  exact ⟨j-a,by omega,by omega,by rw [repad_at (by omega),show a+(j-a) = j by omega,g]⟩
end DiscardingPrefixes

section StableOrigin
variable {w z x : Line} {A C : Marker} {B M K t m a b : ℤ}

theorem Actual.late_completion (v : Actual w B M) (r : Repeats w z (t-m) m)
    (big : cutoff B M < m) (N : ℤ) :
    ∃ c d, N ≤ c ∧ Tail z w t c m ∧ d < m ∧ SqAt w c d := by
  have := cutoff_ge B M
  have := v.bp
  obtain ⟨L,late⟩ := v.late_triple N
  let K := max m L
  have k : K = max m L := rfl
  obtain ⟨E,after⟩ := v.later (3*K)
  obtain ⟨a,lo,u⟩ := r (max E 0+3*K+1)
  have u' := u.tail.flip
  rw [sub_add_cancel] at u'
  let c := a+m
  have eq : c = a+m := rfl
  obtain ⟨b,hi,bl⟩ := after (c-3*K) (by omega)
  have e := bl.tail
  rw [sub_add_cancel] at e
  obtain ⟨h,pos,ne,tail⟩ := v.diverge (by omega) (by omega) (by omega) e
  obtain ⟨s,p,side,hit,fit,cu,long⟩ := v.expose tail (by omega) (by omega) (by omega) ne
  have part : Tail w w c (s-h) K := by
    rcases side with f|f
    · rw [show s-h = c by omega]
      exact Tail.refl _ _ _
    rw [show s-h = b+3*K by omega]
    exact e.sub (by omega)
  have inC : ContainsWord w c K s p :=
    ⟨hit,cu,fit,by omega,s-h,by omega,by omega,part⟩
  obtain ⟨x,q,_,j,_,_,_,_,size,g,obs,link⟩ := v.lift (by omega) inC
  obtain ⟨i,d,xs,lt,sq⟩ := v.completion v.top obs g j big
  obtain ⟨y,_,nn,raw⟩ := late x q (by omega) g obs
  obtain ⟨b,hi,_,copy⟩ := raw.forward g.prim (h:=2*m) (by omega) (i-2*m)
  have f := copy.tail.flip
  rw [sub_add_cancel] at f
  exact ⟨_,d,by show N ≤ b+2*m; omega,
    ((u'.trans (link.sub (by omega))).trans xs).trans (f.sub (by omega)),lt,
    f.sq sq (by omega)⟩

theorem Actual.eventual_boundDirect (v : Actual w B M)
    (u : A.recurs (repad w a)) (h : EventuallyHard (repad w a) A) :
    A.len ≤ cutoff B M := by
  obtain ⟨L,hard⟩ := h
  by_contra! big
  have := cutoff_ge B M
  have := v.bp
  obtain ⟨c,d,hi,atC,lt,sq⟩ :=
    v.late_completion (repad_repeats.mp u.repeat) big (a+2*A.len+max L 0)
  have tail : Tail w (repad w a) c (c-a) (2*A.len) := by
    intro i l r
    rw [repad_at (by omega),show a+(c-a+i) = c+i by omega]
  exact (not_le_of_gt lt) (hard (c-a) (by omega)
    (atC.trans (tail.sub (by omega))) d (tail.sq sq (by omega)))

theorem Actual.stableDirect (v : Actual w B M) (K : ℤ) :
    ∃ a D, B ≤ a ∧ B ≤ D ∧ Actual (repad w a) D M ∧ Stable (repad w a) K := by
  obtain ⟨L,late⟩ := v.recurrent_tail (2*K)
  let a := max B (L-2*K)
  have ae : a = max B (L-2*K) := rfl
  have := v.bp
  obtain ⟨D,bd,next⟩ := v.recropDirect (a:=a) (by omega)
  refine ⟨a,D,by omega,bd,next,?_⟩
  intro t n nn le
  apply repad_repeats.mpr
  have e := (late (a+t+2*K) (by omega) (2*K) le_rfl).repeat
  change Repeats w w (a+t+2*K-2*K) (2*K) at e
  rw [show a+t+2*K-2*K = a+t by omega] at e
  intro N
  obtain ⟨c,l,h⟩ := e N
  have orig : Block w (repad w a) (a+t) t n :=
    (repad_copy nn).mp (fun _ _ _ => rfl)
  exact ⟨c,l,(h.sub le).trans orig⟩
end StableOrigin

section LateGaps
variable {w : Line} {B M a i t L : ℤ}
lemma Actual.high_after (v : Actual w B M) (late : 2*B ≤ a) (low : w a = 2)
    (lt : a < t) (hi : 4 ≤ w t) : w t < t-a := by
  have := v.bp
  obtain ⟨p,d,_⟩ := (v.law t (by omega)).high hi
  have pp := d.1
  have := mul_le_mul_of_nonneg_right hi pp.le
  have := mul_le_mul_of_nonneg_left (show 1 ≤ p by omega) (show 0 ≤ w t by omega)
  by_contra! bad
  have tail : NoTwo w (t-p) t := by
    intro k l h hit
    have := v.force k p (by omega) (by omega) ⟨pp,d.2.sub (by omega) h.le⟩
    omega
  exact tail.extend pp d.2 le_rfl a (by omega) lt low
lemma Actual.shorten_gap (v : Actual w B M) (ll : 4*B ≤ L)
    (often : ∀ k, L ≤ k → ∀ d, d ≤ B+7 → (Marker.mk k d).recurs w)
    (la : L ≤ a) (low : w a = 2) (pos : 0 < i) (sm : i ≤ 6)
    (gap : NoTwo w (a+1) (a+i))
    (short : ∀ p, CuAt w (a+i) p → i ≤ 3*p) :
    ∃ b, L ≤ b ∧ Block w w a b i ∧ w (b+i) = 2 := by
  classical
  have := v.bp
  have := v.top
  have ex : ∃ n : ℕ, i ≤ n ∧ n < i+B ∧ ∃ b, L ≤ b ∧ Block w w a b i ∧ w (b+n) = 2 := by
    obtain ⟨k,l,h,e⟩ := v.windows (a+i+B) (by omega) 2 le_rfl (by omega)
    exact ⟨(k-a).toNat,by omega,by omega,a,la,fun _ _ _ => rfl,by rwa [show a+↑(k-a).toNat = k by omega]⟩
  let n : ℤ := Nat.find ex
  have en : n = (Nat.find ex:ℤ) := rfl
  obtain ⟨le,up,b,lb,bl,fin⟩ := Nat.find_spec ex
  change i ≤ n at le
  change w (b+n) = 2 at fin
  rcases le.eq_or_lt with eq|lt
  · exact ⟨b,lb,bl,eq.symm ▸ fin⟩
  obtain ⟨c,lc,rep⟩ := (often (b+n+1) (by omega) (n+1) (by omega)).repeat (3*L+12)
  change Block w w c (b+n+1-(n+1)) (n+1) at rep
  rw [show b+n+1-(n+1) = b by omega] at rep
  have same := bl.trans (rep.flip.sub (by omega))
  have first := same 0 le_rfl pos
  rw [add_zero,add_zero,low] at first
  have mid : NoTwo w (c+1) (c+i) := by
    intro k l h hit
    exact gap (a+(k-c)) (by omega) (by omega) (by
      rw [same _ (by omega) (by omega),show c+(k-c) = k by omega,hit])
  have last := (rep n (by omega) (by omega)).trans fin
  have hit : w (c+i) = 3 := by
    have := (v.law (c+i) (by omega)).bounds
    have ne : w (c+i) ≠ 2 := by
      intro e
      have := Nat.find_min' ex (m:=i.toNat)
        ⟨by omega,by omega,c,by omega,same,by rwa [Int.toNat_of_nonneg pos.le]⟩
      omega
    by_contra! bad
    have hi : 4 ≤ w (c+i) := by omega
    obtain ⟨p,pow,_⟩ := (v.law (c+i) (by omega)).high hi
    have pp := pow.1
    have span := mul_le_mul_of_nonneg_right hi pp.le
    have f : w (c+i)*p < i := by
      have tail : NoTwo w (c+i-p) (c+i) := by
        intro k l h e
        have := v.force k p (by omega) (by omega) ⟨pp,pow.2.sub (by omega) h.le⟩
        omega
      by_contra! fail
      exact tail.extend pp pow.2 le_rfl c (by omega) (by omega) first.symm
    have := short p (same.tail.flip.cube (pow.cube (by omega)) (by omega))
    omega
  obtain ⟨p,fit,d⟩ := v.mark _ (by omega : B ≤ c+i) hit
  have pp := d.1
  have inside : i ≤ 3*p := by
    by_contra! bad
    exact (not_le_of_gt bad) (short p (same.tail.flip.cube d bad.le))
  have ge : i ≤ p := by
    by_contra! bad
    exact mid (c+p) (by omega) (by omega)
      ((d.2 c (by omega) (by omega)).symm.trans first.symm)
  have prior : Block w w c (c-p) i := by
    intro k l h
    have e := d.2 (c-p+k) (by omega) (by omega)
    rwa [show c-p+k+p = c+k by omega,eq_comm] at e
  obtain ⟨K,lo,_,_,clear,exit⟩ := v.align (by omega) fit d ⟨c,by omega,by omega,first.symm⟩
  have upper : K < c+n := lt_of_not_ge fun bad => clear _ (by omega) (by omega) last
  have := Nat.find_min' ex (m:=(K-c).toNat)
    ⟨by omega,by omega,c-p,by omega,same.trans prior,
      by rw [show c-p+↑(K-c).toNat = K-p by omega,exit.two]⟩
  omega
end LateGaps

section DirectPair
variable {w : Line} {B M : ℤ}

theorem Actual.wide_pair (v : Actual w B M) (large : 4 ≤ M) :
    ∃ A C, LivePair w A C := by
  have := v.bp
  obtain ⟨U,late⟩ := v.recurrent_tail (B+7)
  let L := max U (4*B)
  have ll : 4*B ≤ L := le_max_right _ _
  have often (k : ℤ) (lk : L ≤ k) := late k ((le_max_left _ _).trans lk)
  obtain ⟨t,lt,_,hit⟩ := v.windows (L+2*B) (by omega) 4 (by omega) large
  obtain ⟨m,le,pos,low,gap⟩ := gap_label (v.windows t (by omega) 2 le_rfl (by omega))
  let a := t-(m:ℤ)
  have ae : a = t-(m:ℤ) := rfl
  have la : L ≤ a := by omega
  have := v.high_after (by omega : 2*B ≤ a) low (by omega) hit.ge
  have h : NoTwo w (a+1) (a+6) := by
    intro i l r
    by_cases lt : i < t
    · exact gap i l lt
    rw [show i = t by omega,hit]
    decide
  have early (k : ℤ) (lo : 1 ≤ k) (hi : k ≤ 4) : w (a+k) = 3 := by
    have := (v.law (a+k) (by omega)).bounds
    have := h (a+k) (by omega) (by omega)
    have := v.high_after (by omega : 2*B ≤ a) low (by omega : a < a+k)
    omega
  have pow : Power w (a+5) 4 1 := by
    refine ⟨by decide,?_⟩
    intro j l r
    rw [show j+1 = a+(j+1-a) by omega,early _ (by omega) (by omega)]
    rw [show j = a+(j-a) by omega,early _ (by omega) (by omega)]
  have high := v.strong _ 4 1 (by omega) (by omega) (by omega) pow
  have := v.high_after (by omega : 2*B ≤ a) low (by omega) high
  have five : w (a+5) = 4 := by omega
  have four := early 4 (by omega) le_rfl
  have last (p : ℤ) (cu : CuAt w (a+6) p) : 6 ≤ 3*p := by
    have := cu.1
    by_contra! small
    have : p = 1 := by omega
    subst p
    have e := cu.2 (a+4) (by omega) (by omega)
    rw [show a+4+1 = a+5 by omega,four,five] at e
    omega
  obtain ⟨x,lx,ex,two⟩ := v.shorten_gap ll often la low (i:=2)
    (by omega) (by omega) (h.sub le_rfl (by omega)) (fun _ d => by have := d.1; omega)
  obtain ⟨y,ly,ey,endp⟩ := v.shorten_gap ll often la low (i:=6)
    (by omega) le_rfl h last
  have hi : w (x+3-2) = 3 := by
    rw [show x+3-2 = x+1 by omega,← ex _ (by omega) (by omega),early _ le_rfl (by omega)]
  have lo : w (x+3-1) = 2 := by rwa [show x+3-1 = x+2 by omega]
  have left : w (y+7-2) = 4 := by
    rw [show y+7-2 = y+5 by omega,← ey _ (by omega) (by omega),five]
  have l : w (y+7-1) = 2 := by rwa [show y+7-1 = y+6 by omega]
  refine ⟨⟨x+3,2⟩,⟨y+7,2⟩,⟨two_marker (by omega) lo,two_marker (by omega) l,?_⟩,
    often _ (by omega) _ (by omega),often _ (by omega) _ (by omega)⟩
  intro b d atB atD
  change Tail w w (x+3) b 2 at atB
  change Tail w w (y+7) d 2 at atD
  have e := atB (-2) le_rfl (by decide)
  have f := atB (-1) (by decide) (by decide)
  have g := atD (-2) le_rfl (by decide)
  have r := atD (-1) (by decide) (by decide)
  change w (x+3-2) = w (b-2) at e
  change w (x+3-1) = w (b-1) at f
  change w (y+7-2) = w (d-2) at g
  change w (y+7-1) = w (d-1) at r
  change b ≤ d-2 ∨ d ≤ b-2
  by_contra! bad
  rcases (show b-2 = d-1 ∨ b = d ∨ d-2 = b-1 by omega) with eq|eq|eq
  · rw [eq] at e
    omega
  · subst b
    omega
  rw [eq] at g
  omega
end DirectPair

section FinalProtocol
variable {w : Line} {B M : ℤ}

theorem Actual.protocol (v : Actual w B M)
    (start : ∀ z D K, Actual z D M → Stable z K → 0 < K →
      (∀ A C, LatePair z A C → LivePair z A C) → ∃ A C, LivePair z A C)
    (isolated : ∀ z D P Q R S, Actual z D M → StrongPair z P Q →
      LiveRow z P Q R → LiveRow z Q P S → ¬ S.repeats → False)
    (both : ∀ z D P Q R S, Actual z D M → StrongPair z P Q →
      LiveRow z P Q R → LiveRow z Q P S → R.repeats → S.repeats → False) : False := by
  have pos := v.bp
  have k := cutoff_ge B M
  obtain ⟨a,D,_,_,g,f⟩ := v.stableDirect (cutoff B M)
  have up (P Q : Marker) (u : LatePair (repad w a) P Q) : LivePair (repad w a) P Q :=
    f.upgrade g.toHistory u (v.eventual_boundDirect u.freqA u.hardA)
      (v.eventual_boundDirect u.freqC u.hardC)
  obtain ⟨A,C,u⟩ := start _ _ _ g f (by omega) up
  obtain ⟨P,Q,h⟩ := u.maximize g
  obtain ⟨R,p⟩ := h.toLivePair.row g
  obtain ⟨S,q⟩ := h.toLivePair.flip.row g
  have best : StrongPair (repad w a) P Q := ⟨h,fun F G y => h.largest _ _ (up F G y)⟩
  by_cases r : R.repeats
  · by_cases s : S.repeats
    · exact both _ _ _ _ _ _ g best p q r s
    exact isolated _ _ _ _ _ _ g best p q s
  exact isolated _ _ _ _ _ _ g best.swap q p r

theorem Actual.binary_start {z : Line} {D K : ℤ} (g : Actual z D 3) (f : Stable z K)
    (pos : 0 < K) (up : ∀ A C, LatePair z A C → LivePair z A C) :
    ∃ A C, LivePair z A C := by
  obtain ⟨A,C,u⟩ := Duo.two_markers g f pos
  exact ⟨A,C,up A C u⟩
end FinalProtocol
end

/- Coordinates for the two return rows.

A marker is specified by its right endpoint and length. All occurrences
are measured by right endpoints. A complete row from one marker to the
other runs to the first hit of the second marker. We take a longest row
whose whole word recurs arbitrarily late. These conditions quantify only
over integers and integer sequences, so they can be used independently
of the record types in the construction above.
-/

def Admissible (w : ℤ → ℤ) (B M : ℤ) : Prop :=
  0 < B ∧ 3 ≤ M ∧ (∀ i, i < 0 → w i = 0) ∧
  (∀ i, B ≤ i → (2 ≤ w i ∧ w i ≤ M) ∧
    (4 ≤ w i → ∃ p, Power w i (w i) p ∧ w i*p ≤ B) ∧
    (∀ r p, 4 ≤ r → r*p ≤ B → Power w i r p → r ≤ w i)) ∧
  (∀ i, B ≤ i → ∃ d, SqAt w i d) ∧
  (∀ i p, B ≤ i → 3*p ≤ i → CuAt w i p → 3 ≤ w i) ∧
  (∀ i, B ≤ i → w i = 3 → ∃ p, 3*p ≤ i ∧ CuAt w i p) ∧
  (∀ i r p, B ≤ i → 3 ≤ r → r*p ≤ i → Power w i r p → r ≤ w i) ∧
  (∀ i, 2*B ≤ i → Window w i B M)

def Frequent (w : ℤ → ℤ) (a k : ℤ) : Prop :=
  ∀ N : ℤ, ∃ i, N ≤ i ∧ Tail w w a i k

def Separated (w : ℤ → ℤ) (a k c l : ℤ) : Prop :=
  (0 < k ∧ w (a-1) = 2 ∧ Hard w a k) ∧
  (0 < l ∧ w (c-1) = 2 ∧ Hard w c l) ∧
  (∀ i j, Tail w w a i k → Tail w w c j l → i ≤ j-l ∨ j ≤ i-k) ∧
  Frequent w a k ∧ Frequent w c l

def SeparatedLate (w : ℤ → ℤ) (a k c l : ℤ) : Prop :=
  Frequent w a k ∧ Frequent w c l ∧ 0 < k ∧ 0 < l ∧
  w (a-1) = 2 ∧ w (c-1) = 2 ∧
  (∃ N : ℤ, ∀ i, N ≤ i → Tail w w a i k → ∀ d, SqAt w i d → k ≤ d) ∧
  (∃ N : ℤ, ∀ j, N ≤ j → Tail w w c j l → ∀ d, SqAt w j d → l ≤ d) ∧
  (∃ N : ℤ, ∀ i j, N ≤ i → N ≤ j → Tail w w a i k → Tail w w c j l →
    i ≤ j-l ∨ j ≤ i-k)

def MaximalPair (w : ℤ → ℤ) (a k c l : ℤ) : Prop :=
  Separated w a k c l ∧
  (∀ b d f g, Separated w b d f g → d+g ≤ k+l) ∧
  (∀ b d f g, SeparatedLate w b d f g → d+g ≤ k+l)

def Passage (w : ℤ → ℤ) (a k c l x y : ℤ) : Prop :=
  x < y ∧ Tail w w c y l ∧ (∀ b, x < b → Tail w w c b l → y ≤ b) ∧
  Tail w w a x k ∧ Frequent w y (y-x+k)

def Longest (w : ℤ → ℤ) (a k c l x y : ℤ) : Prop :=
  Passage w a k c l x y ∧ ∀ u v, Passage w a k c l u v → v-u ≤ y-x

def RowInside (w : ℤ → ℤ) (k x y : ℤ) : Prop :=
  ∃ t, x < t ∧ t < y ∧ Tail w w x t k

/-- On the row from the second marker back to the first, the second
marker cannot be isolated. The two directions can be exchanged. -/
def H1 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v : ℤ),
    Admissible w B M → MaximalPair w a k c l →
    Longest w a k c l x y → Longest w c l a k u v →
    ¬ RowInside w l u v → False

/-- It is impossible that each marker occurs again strictly inside its
own longest return row. -/
def H2 : Prop :=
  ∀ (w : ℤ → ℤ) (B M a k c l x y u v : ℤ),
    Admissible w B M → MaximalPair w a k c l →
    Longest w a k c l x y → Longest w c l a k u v →
    RowInside w k x y → RowInside w l u v → False

/-- A recurrent marker that is hard from some point on has bounded
length. This coordinate form also applies when the discarded initial segment
of the original orbit has already been removed. -/
theorem marker_length {w : ℤ → ℤ} {B M t n : ℤ}
    (orbit : Admissible w B M) (often : Frequent w t n)
    (hard : ∃ N : ℤ, ∀ i, N ≤ i → Tail w w t i n → ∀ d, SqAt w i d → n ≤ d) :
    n ≤ cutoff B M := by
  obtain ⟨p,top,pad,law,support,force,mark,strong,windows⟩ := orbit
  have act : Actual w B M := by
    refine ⟨⟨p,pad,?_,support,force,mark⟩,top,strong,windows⟩
    intro i l
    obtain ⟨a,b,c⟩ := law i l
    exact ⟨a,b,c⟩
  have e : repad w 0 = w := by
    funext i
    unfold repad
    split
    · exact (act.pad i (by omega)).symm
    rw [zero_add]
  apply act.eventual_boundDirect (A := ⟨t,n⟩) (a := 0)
  · rw [e]
    exact often
  rw [e]
  exact hard

section Coordinates
variable {w : Line} {A C : Marker} {R : Row} {B M a k c l x y : ℤ}

lemma Actual.admissible (g : Actual w B M) : Admissible w B M :=
  ⟨g.bp, g.top, g.pad, fun i h => ⟨(g.law i h).bounds, (g.law i h).high,
    (g.law i h).lower⟩, g.support, g.force, g.mark, g.strong, g.windows⟩

lemma live_iff_separated : LivePair w A C ↔ Separated w A.stop A.len C.stop C.len := by
  constructor
  · intro h
    exact ⟨⟨h.left.pos,h.left.low,h.left.hard⟩,⟨h.right.pos,h.right.low,h.right.hard⟩,
      h.apart,h.oftenA,h.oftenC⟩
  rintro ⟨⟨p,q,r⟩,⟨s,t,u⟩,v,f,g⟩
  exact ⟨⟨⟨p,q,r⟩,⟨s,t,u⟩,v⟩,f,g⟩

lemma StrongPair.maximal (g : StrongPair w A C) :
    MaximalPair w A.stop A.len C.stop C.len := by
  refine ⟨live_iff_separated.mp g.toLivePair,?_,?_⟩
  · intro b d f j h
    exact g.largest ⟨b,d⟩ ⟨f,j⟩ (live_iff_separated.mpr h)
  rintro b d f j ⟨p,q,r,s,t,u,v,x,y⟩
  exact g.late ⟨b,d⟩ ⟨f,j⟩ ⟨p,q,r,s,t,u,v,x,y⟩

lemma span_iff_passage : LiveSpan w A C x y ↔ Passage w A.stop A.len C.stop C.len x y := by
  constructor
  · intro h
    exact ⟨h.1.later,h.1.hit,h.1.first,h.1.fromA,h.2⟩
  rintro ⟨p,q,r,s,t⟩
  exact ⟨⟨⟨p,q,r⟩,s⟩,t⟩

lemma LiveRow.longest (p : LiveRow w A C R) :
    Longest w A.stop A.len C.stop C.len R.a R.c ∧
      (R.repeats ↔ RowInside w A.len R.a R.c) := by
  obtain ⟨x,y,h,b,rfl⟩ := p
  exact ⟨⟨span_iff_passage.mp h,fun u v g => b u v (span_iff_passage.mpr g)⟩,Iff.rfl⟩

theorem Actual.excluded (iso : H1) (both : H2) (v : Actual w B M)
    (start : ∀ z D K, Actual z D M → Stable z K → 0 < K →
      (∀ P Q, LatePair z P Q → LivePair z P Q) → ∃ P Q, LivePair z P Q) : False := by
  apply v.protocol start
  · intro z D P Q R S h g p q alone
    exact iso z D M P.stop P.len Q.stop Q.len R.a R.c S.a S.c
      h.admissible g.maximal p.longest.1 q.longest.1 (mt q.longest.2.mpr alone)
  intro z D P Q R S h g p q r s
  exact both z D M P.stop P.len Q.stop Q.len R.a R.c S.a S.c
    h.admissible g.maximal p.longest.1 q.longest.1 (p.longest.2.mp r) (q.longest.2.mp s)
end Coordinates

theorem main : H1 → H2 → ∀ A : List ℤ, A ≠ [] → ∃ m, Arxiv.Curling0912.k (Arxiv.Curling0912.S A m) = 1 := by
  intro iso both
  apply Restart.fromTail
  · exact finish_binary fun _ _ v =>
      Actual.excluded iso both v (fun _ _ _ => Actual.binary_start)
  exact finish_upper fun _ _ _ big v =>
    Actual.excluded iso both v (fun _ _ _ g _ _ _ => g.wide_pair big)

end OMA.R_Arxiv_0912_2382_curling_number_conjecture_R3
