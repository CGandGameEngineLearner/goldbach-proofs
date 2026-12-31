import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Conjectures.SampleCompression.GuardedMenuLinearErasure.PartA

section
namespace Guarded
open ProperList Finset
noncomputable section
variable {X H J : Type*} [LinearOrder X] {S I T U V : Finset X}
  {gate : Finset X → Finset X} {p k n : ℕ}

structure Frame (S : Finset X) (gate : Finset X → Finset X) (p : ℕ) where
  ids : Finset X
  seed : Finset X
  group : X → Finset X
  live : X → Finset X
  inside : seed ⊆ ids
  cover : ids.biUnion group = S
  own : ∀ i ∈ ids, i ∈ group i
  width : ∀ i ∈ ids, (group i).card ≤ p
  separate : ∀ i ∈ ids, ∀ j ∈ ids, i < j → ∀ x ∈ group i, ∀ y ∈ group j, x < y
  valid : ∀ i ∈ ids, live i ⊆ group i
  parse : ∀ I, seed ⊆ I → I ⊆ ids → gate (I.biUnion group) = I.biUnion live
  margin : ∀ i ∈ ids, i ∉ seed → ∃ a ∈ group i, ∃ b ∈ group i, a < b ∧
    (∀ x ∈ group i, a ≤ x ∧ x ≤ b) ∧ (∀ x ∈ live i, a < x ∧ x < b)

namespace Frame

variable (P : Frame S gate p) (D : Problem X H J)

def page (I : Finset X) := I.biUnion P.group
def keys (I : Finset X) := I.biUnion P.live

lemma subset (sub : I ⊆ P.ids) : P.page I ⊆ S := by
  intro x hx
  rw [← P.cover]
  exact biUnion_subset_biUnion_of_subset_left P.group sub hx

lemma mono (sub : I ⊆ T) : P.page I ⊆ P.page T :=
  biUnion_subset_biUnion_of_subset_left P.group sub

lemma live_sub (sub : I ⊆ P.ids) : P.keys I ⊆ P.page I := by
  intro x hx
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨i,hi,P.valid i (sub hi) m⟩

lemma cap (sub : I ⊆ P.ids) : (P.page I).card ≤ I.card*p :=
  card_biUnion_le_card_mul _ _ p fun i hi => P.width i (sub hi)

def settled (I : Finset X) (k : ℕ) :=
  ∀ A ⊆ P.keys I, A.card ≤ k → ∀ j, D.fits (P.page I) (D.pick A j) →
    D.fits S (D.pick A j)

def marks (I : Finset X) (f : X → X) (U V : Finset X) :=
  ∀ i ∈ I, f i ∈ U ∧ f i ∈ V ∧
    (aligned U V (f i) → fixedAt U V (P.live i))

structure Record (I : Finset X) (f : X → X) (k : ℕ) : Prop where
  lower : P.seed ⊆ I
  upper : I ⊆ P.ids
  known : ∀ i ∈ P.seed, f i = i
  kept : ∀ i ∈ I, f i ∈ P.group i
  explain : ∀ {n : ℕ} {U V : Finset X}, ∀ (hu : U.card = n) (hv : V.card = n),
    U ⊆ S → V ⊆ S → tab D k (row U hu) = tab D k (row V hv) →
    fixedAt U V P.seed → P.marks I f U V → ∀ i ∈ I, aligned U V (f i)

lemma start (k : ℕ) : P.Record D P.seed id k :=
  ⟨Subset.rfl,P.inside,fun _ _ => rfl,fun i hi => P.own i (P.inside hi),
    fun _ _ _ _ _ initial _ => initial⟩

lemma extend {f : X → X} (h : P.Record D I f k) (need : ¬P.settled D I k) :
    ∃ T g, T.card = I.card + 1 ∧ P.Record D T g k := by
  classical
  unfold settled at need
  push Not at need
  obtain ⟨A,sub,small,j,agree,err⟩ := need
  obtain ⟨x,fail⟩ := choose_error D S _ err
  have hx := fail.1
  rw [← P.cover] at hx
  obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hx
  have outside : i ∉ I := by
    intro ha
    exact Bool.noConfusion (fail.2.1.symm.trans (agree x (mem_biUnion.mpr ⟨i,ha,mem⟩)))
  let g := fun a => if a = i then x else f a
  have old (a) (ha : a ∈ I) : g a = f a :=
    ite_eq_right (show a ≠ i from fun eq => outside (eq ▸ ha))
  have newx : g i = x := ite_eq_left rfl
  have inc : I ⊆ insert i I := subset_insert _ _
  refine ⟨insert i I,g,card_insert_of_notMem outside,
    h.lower.trans inc,insert_subset hi h.upper,?_,?_,?_⟩
  · intro a ha
    exact (old a (h.lower ha)).trans (h.known a ha)
  · intro a ha
    rcases mem_insert.mp ha with rfl|m
    · rwa [newx]
    · rw [old a m]
      exact h.kept a m
  · intro n U V hu hv su sv eq initial marked
    have back : P.marks I f U V := by
      intro a ha
      rw [← old a ha]
      exact marked a (inc ha)
    have get := h.explain hu hv su sv eq initial back
    intro a ha
    rcases mem_insert.mp ha with rfl|m
    · have left := marked a (mem_insert_self _ _)
      rw [newx] at left ⊢
      apply locate D hu hv su sv left.1 left.2.1 eq _ small fail
      intro y hy
      obtain ⟨b,hb,t⟩ := mem_biUnion.mp (sub hy)
      exact (back b hb).2.2 (get b hb) y t
    · rw [old a m]
      exact get a m

theorem grow (k m : ℕ) : ∃ I f, P.Record D I f k ∧ I.card ≤ P.seed.card+m ∧
    (P.settled D I k ∨ I.card = P.seed.card+m) := by
  induction m with
  | zero =>
    exact ⟨P.seed,id,P.start D k,le_rfl,Or.inr rfl⟩
  | succ m ih =>
    obtain ⟨I,f,h,lim,alt⟩ := ih
    by_cases done : P.settled D I k
    · exact ⟨I,f,h,by omega,Or.inl done⟩
    obtain ⟨T,g,sz,hg⟩ := P.extend D h done
    exact ⟨T,g,hg,by omega,Or.inr (by have := alt.resolve_left done; omega)⟩

end Frame
end
end Guarded
end

section
namespace Guarded.Frame
open ProperList Finset
noncomputable section

variable {X H J : Type*} [LinearOrder X] {S I A K R T : Finset X}
  {gate : Finset X → Finset X} {p k n m : ℕ} {e f : X → X} {left : Bool}
  {P : Frame S gate p} {D : Problem X H J}

def before (left : Bool) (j i : X) := j < i ∨ j = i ∧ left = true

instance (left : Bool) (j i : X) : Decidable (before left j i) := by
  unfold before
  infer_instance

structure Sites (P : Frame S gate p) (I : Finset X) (f : X → X)
    (A : Finset X) (e : X → X) (left : Bool) : Prop where
  sub : A ⊆ I \ P.seed
  upper : I ⊆ P.ids
  inside : ∀ j ∈ A, e j ∈ P.group j
  free : ∀ j ∈ A, ∀ u, u = f j ∨ u ∈ P.live j →
    if left then e j < u else u < e j

lemma Record.select (h : P.Record D I f k) (size : I.card = P.seed.card+4*m) :
    ∃ A e left, 2*m ≤ A.card ∧ P.Sites I f A e left := by
  classical
  let B := I \ P.seed
  have count : B.card = 4*m := by
    have := card_sdiff_add_card_eq_card h.lower
    unfold B
    omega
  have each (i : X) : ∃ a : X, i ∈ B → a ∈ P.group i ∧ a ≠ f i ∧
      ∀ x ∈ P.live i, (a < f i → a < x) ∧ (¬ a < f i → x < a) := by
    by_cases mem : i ∈ B
    · obtain ⟨ii,no⟩ := mem_sdiff.mp mem
      obtain ⟨a,am,b,bm,lt,ends,live⟩ := P.margin i (h.upper ii) no
      by_cases less : a < f i
      · exact ⟨a,fun _ => ⟨am,less.ne,fun x hx =>
          ⟨fun _ => (live x hx).1,fun ng => (ng less).elim⟩⟩⟩
      · have feq := le_antisymm (le_of_not_gt less) (ends _ (h.kept i ii)).1
        have right : f i < b := feq.symm ▸ lt
        exact ⟨b,fun _ => ⟨bm,right.ne',fun x hx =>
          ⟨fun v => (lt_asymm v right).elim,fun _ => (live x hx).2⟩⟩⟩
    · exact ⟨i,fun yes => (mem yes).elim⟩
  choose e he using each
  by_cases many : 2*m ≤ (B.filter fun i => e i < f i).card
  · refine ⟨_,e,true,many,filter_subset _ _,h.upper,
      fun j hj => (he j (mem_filter.mp hj).1).1,?_⟩
    intro j hj u hu
    obtain ⟨hs,lt⟩ := mem_filter.mp hj
    exact hu.elim (fun eq => eq.symm ▸ lt) fun m => ((he j hs).2.2 u m).1 lt
  · have t := card_filter_add_card_filter_not (s:=B) (fun i => e i < f i)
    have big : 2*m ≤ (B.filter fun i => ¬e i < f i).card := by omega
    refine ⟨_,e,false,big,filter_subset _ _,h.upper,
      fun j hj => (he j (mem_filter.mp hj).1).1,?_⟩
    intro j hj u hu
    obtain ⟨hs,lt⟩ := mem_filter.mp hj
    have small := lt_of_le_of_ne (le_of_not_gt lt) (he j hs).2.1.symm
    exact hu.elim (fun eq => eq.symm ▸ small) fun m => ((he j hs).2.2 u m).2 lt

def drop (K : Finset X) (e : X → X) (R : Finset X) := K \ R.image e

namespace Sites

variable (s : P.Sites I f A e left)
include s

lemma get {j : X} (hj : j ∈ A) : j ∈ P.ids := s.upper (mem_sdiff.mp (s.sub hj)).1

lemma inc : StrictMonoOn e ↑A :=
  fun _ hj _ hi lt => P.separate _ (s.get hj) _ (s.get hi) lt _ (s.inside _ hj) _ (s.inside _ hi)

lemma removed (ik : P.page I ⊆ K) (sub : R ⊆ A) : R.image e ⊆ K := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact ik (mem_biUnion.mpr ⟨j,(mem_sdiff.mp (s.sub (sub hj))).1,s.inside _ (sub hj)⟩)

lemma length (ik : P.page I ⊆ K) (sub : R ⊆ A) (num : R.card = m)
    (room : K.card = n+m) : (drop K e R).card = n := by
  have h := card_sdiff_add_card_eq_card (s.removed ik sub)
  rw [card_image_of_injOn (s.inc.injOn.mono sub),num,room] at h
  exact Nat.add_right_cancel h

lemma compare {j i u : X} (hj : j ∈ A) (hi : i ∈ I) (ui : u ∈ P.group i)
    (use : u = f i ∨ u ∈ P.live i) :
    e j ≠ u ∧ (e j < u ↔ before left j i) := by
  rcases lt_trichotomy j i with lt|rfl|gt
  · have v := P.separate _ (s.get hj) _ (s.upper hi) lt _ (s.inside _ hj) _ ui
    exact ⟨v.ne,iff_of_true v (Or.inl lt)⟩
  · have q := s.free j hj u use
    cases left <;> simp only [Bool.false_eq_true,ite_false,ite_true] at q
    · exact ⟨q.ne',iff_of_false (not_lt_of_gt q) (by simp [before])⟩
    · exact ⟨q.ne,iff_of_true q (by simp [before])⟩
  · have v := P.separate _ (s.upper hi) _ (s.get hj) gt _ ui _ (s.inside _ hj)
    exact ⟨v.ne',iff_of_false (not_lt_of_gt v)
      (fun h => h.elim (fun a => lt_asymm a gt) (fun a => gt.ne' a.1))⟩

end Sites
end
end Guarded.Frame
end

section
namespace Guarded.Frame.Sites
open ProperList Finset
noncomputable section

variable {X H J : Type*} [LinearOrder X] {S I A K R T : Finset X}
  {gate : Finset X → Finset X} {p k n : ℕ} {e f : X → X} {left : Bool}
  {P : Frame S gate p} {D : Problem X H J} (s : P.Sites I f A e left)
  {i u : X}

def amount (b : Bool) (R : Finset X) (i : X) := (R.filter fun j => before b j i).card

include s

lemma motion (ik : P.page I ⊆ K) (sub : R ⊆ A)
    (hi : i ∈ I) (ui : u ∈ P.group i) (use : u = f i ∨ u ∈ P.live i) :
    u ∈ drop K e R ∧ pos (drop K e R) u + amount left R i = pos K u := by
  refine ⟨mem_sdiff.mpr ⟨ik (mem_biUnion.mpr ⟨i,hi,ui⟩),?_⟩,?_⟩
  · intro m
    obtain ⟨j,hj,eq⟩ := mem_image.mp m
    exact (s.compare (sub hj) hi ui use).1 eq
  have contain : (R.image e).filter (· < u) ⊆ K.filter (· < u) :=
    filter_subset_filter _ (s.removed ik sub)
  have eq : (K.filter (· < u)) \ ((R.image e).filter (· < u)) =
      (drop K e R).filter (· < u) := by
    ext y
    simp only [mem_filter,mem_sdiff,drop]
    tauto
  have step : (R.image e).filter (· < u) =
      (R.filter fun j => before left j i).image e := by
    ext x
    constructor
    · intro hx
      obtain ⟨m,lt⟩ := mem_filter.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,(s.compare (sub hj) hi ui use).2.mp lt⟩,rfl⟩
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨m,c⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_image_of_mem _ m,(s.compare (sub m) hi ui use).2.mpr c⟩
  have count := card_sdiff_add_card_eq_card contain
  rw [eq,step,card_image_of_injOn (s.inc.injOn.mono
    (show ↑(R.filter fun j => before left j i) ⊆ (↑A : Set X)
     from fun _ h => sub (mem_filter.mp h).1))] at count
  exact count

lemma go (h : P.Record D I f k) (ik : P.page I ⊆ K) (sub : R ⊆ A) (hi : i ∈ I) :
    f i ∈ drop K e R ∧ pos (drop K e R) (f i) + amount left R i = pos K (f i) :=
  s.motion ik sub hi (h.kept _ hi) (Or.inl rfl)

lemma seed (h : P.Record D I f k) (ik : P.page I ⊆ K) (sub : R ⊆ A) :
    P.seed ⊆ drop K e R := by
  intro i hi
  have m := (s.go h ik sub (h.lower hi)).1
  rwa [h.known i hi] at m

lemma stable (h : P.Record D I f k) (ik : P.page I ⊆ K) (rs : R ⊆ A) (ts : T ⊆ A) :
    P.marks I f (drop K e R) (drop K e T) := by
  intro i hi
  obtain ⟨mr,er⟩ := s.go h ik rs hi
  obtain ⟨mt,et⟩ := s.go h ik ts hi
  refine ⟨mr,mt,fun a x hx => ?_⟩
  obtain ⟨rx,gr⟩ := s.motion ik rs hi (P.valid _ (s.upper hi) hx) (Or.inr hx)
  obtain ⟨tx,gt⟩ := s.motion ik ts hi (P.valid _ (s.upper hi) hx) (Or.inr hx)
  exact ⟨rx,tx,by have := a.2.2; omega⟩

lemma distances (h : P.Record D I f k) (ik : P.page I ⊆ K) (ks : K ⊆ S)
    (rs : R ⊆ A) (ts : T ⊆ A) (hr : (drop K e R).card = n) (ht : (drop K e T).card = n)
    (eq : tab D k (row _ hr) = tab D k (row _ ht))
    (anchors : fixedAt (drop K e R) (drop K e T) P.seed) :
    ∀ i ∈ A, amount left R i = amount left T i := by
  have sub (Q : Finset X) : drop K e Q ⊆ S := sdiff_subset.trans ks
  have track := h.explain hr ht (sub R) (sub T) eq anchors (s.stable h ik rs ts)
  intro i hi
  have ii := (mem_sdiff.mp (s.sub hi)).1
  have := (track i ii).2.2
  have := (s.go h ik rs ii).2
  have := (s.go h ik ts ii).2
  omega

end
end Guarded.Frame.Sites
end

section
namespace Guarded
open Finset ProperList Frame Frame.Sites
noncomputable section
variable {X : Type*} [LinearOrder X] {A U V R T : Finset X} {left : Bool}
  {n k : ℕ} {i j : X}

lemma different (ri : i ∈ R \ T) (tj : j ∈ T \ R)
    (first : ∀ x ∈ T \ R, j ≤ x) (lt : i < j) (rs : R ⊆ A) (ts : T ⊆ A)
    (he : ∀ x ∈ A, amount left R x = amount left T x) : False := by
  let a := if left then i else j
  have mem : a ∈ A := by
    unfold a
    split
    · exact rs (mem_sdiff.mp ri).1
    · exact ts (mem_sdiff.mp tj).1
  have inside : before left i a := by
    cases left <;> simp [before,a,lt]
  have strict : (T.filter fun x => before left x a) ⊂ R.filter fun x => before left x a := by
    constructor
    · intro x hx
      obtain ⟨xt,early⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨?_,early⟩
      by_contra miss
      have ge := first x (mem_sdiff.mpr ⟨xt,miss⟩)
      cases left
      · simp only [before,a,Bool.false_eq_true,ite_false,and_false,or_false] at early
        exact (not_lt_of_ge ge) early
      · simp only [before,a,ite_true,and_true] at early
        exact (not_le_of_gt (lt.trans_le ge)) (le_iff_lt_or_eq.mpr early)
    · intro bad
      exact (mem_sdiff.mp ri).2 (mem_filter.mp (bad (mem_filter.mpr ⟨(mem_sdiff.mp ri).1,inside⟩))).1
  exact (ne_of_lt (card_lt_card strict)) (he a mem).symm

lemma unique (rs : R ⊆ A) (ts : T ⊆ A) (num : R.card = T.card)
    (he : ∀ x ∈ A, amount left R x = amount left T x) : R = T := by
  by_contra ne
  have r : (R \ T).Nonempty :=
    sdiff_nonempty.mpr fun sub => ne (eq_of_subset_of_card_le sub num.ge)
  have t : (T \ R).Nonempty :=
    sdiff_nonempty.mpr fun sub => ne (eq_of_subset_of_card_le sub num.le).symm
  have ri := (R \ T).min'_mem r
  have tj := (T \ R).min'_mem t
  rcases lt_trichotomy ((R \ T).min' r) ((T \ R).min' t) with less|eq|more
  · exact different ri tj (fun x h => min'_le _ x h) less rs ts he
  · exact (mem_sdiff.mp ri).2 (eq.symm ▸ (mem_sdiff.mp tj).1)
  · exact different tj ri (fun x h => min'_le _ x h) more ts rs (fun x h => (he x h).symm)

lemma nums (hu : U.card = n) (au : A ⊆ U) (small : A.card ≤ k) :
    (slots hu au small).val.image Fin.val = A.image (pos U) := by
  simp only [slots,image_image,Function.comp_def,addr]
  change A.attach.image (pos U ∘ Subtype.val) = A.image (pos U)
  rw [← image_image,attach_image_val]

lemma anchors (hu : U.card = n) (hv : V.card = n)
    (au : A ⊆ U) (av : A ⊆ V) (small : A.card ≤ k)
    (eq : slots hu au small = slots hv av small) : fixedAt U V A := by
  have same : A.image (pos U) = A.image (pos V) := by
    rw [← nums hu au small,eq,nums]
  intro x hx
  refine ⟨au hx,av hx,?_⟩
  have top := pos_image au (au hx)
  rw [same] at top
  have mem : pos U x ∈ A.image (pos V) := by rw [← same]; exact mem_image_of_mem _ hx
  exact pos_inj _ mem (mem_image_of_mem _ hx) (top.trans (pos_image av (av hx)).symm)

end
end Guarded
end

section
namespace Guarded.Frame
open ProperList Finset
noncomputable section
variable {X H J : Type*} [LinearOrder X] {S I A K W : Finset X}
  {gate : Finset X → Finset X} {p k n m a r : ℕ} {e f : X → X} {left : Bool}
  {P : Frame S gate p} {D : Problem X H J}

lemma Sites.safe (s : P.Sites I f A e left) (h : P.Record D I f k) (ik : P.page I ⊆ K)
    {R : Finset X} (sub : R ⊆ A) : P.page P.seed ⊆ drop K e R := by
  intro x hx
  obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
  have incl : P.seed ⊆ I := by
    exact h.lower
  refine mem_sdiff.mpr ⟨ik (mem_biUnion.mpr ⟨i,incl hi,xi⟩),?_⟩
  intro bad
  obtain ⟨j,hj,rfl⟩ := mem_image.mp bad
  have ej := s.inside j (sub hj)
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact lt_irrefl _ (P.separate i (P.inside hi) j (s.get (sub hj)) lt _ xi _ ej)
  · exact (mem_sdiff.mp (s.sub (sub hj))).2 hi
  · exact lt_irrefl _ (P.separate j (s.get (sub hj)) i (P.inside hi) gt _ ej _ xi)

theorem Sites.count (s : P.Sites I f A e left) (h : P.Record D I f k)
    (ik : P.page I ⊆ K) (ks : K ⊆ S) (wk : W ⊆ P.page P.seed)
    (hk : K.card = n+m) (many : 2*m ≤ A.card)
    (seed : P.seed.card ≤ a) (cost : 2^r * (n+a).choose a ≤ 2^m) :
    diverse D K W n k r := by
  classical
  let B := powersetCard m A
  let data := fun R : ↥B => drop K e R.val
  have bound (R : ↥B) : R.val ⊆ A := (mem_powersetCard.mp R.property).1
  have num (R : ↥B) : R.val.card = m := (mem_powersetCard.mp R.property).2
  have sub (R : ↥B) : P.seed ⊆ data R := s.seed h ik (bound R)
  have len (R : ↥B) : (data R).card = n := s.length ik (bound R) (num R) hk
  let small := fun R : ↥B => tab D k (row _ (len R))
  let code := fun R : ↥B => (small R,slots (len R) (sub R) seed)
  have inj : Function.Injective code := by
    intro R T eq
    have same : fixedAt (data R) (data T) P.seed :=
      anchors (len R) (len T) (sub R) (sub T) seed (congrArg Prod.snd eq)
    exact Subtype.ext (unique (bound R) (bound T) ((num R).trans (num T).symm)
      (s.distances h ik ks (bound R) (bound T) (len R) (len T) (congrArg Prod.fst eq) same))
  let Z := univ.image small
  have cover : univ.image code ⊆ Z ×ˢ (univ : Finset (Addr n a)) := by
    intro u hu
    obtain ⟨R,_,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_image_of_mem small (mem_univ R),mem_univ _⟩
  have ct := card_le_card cover
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,card_product,card_univ] at ct
  have lo : 2^m ≤ B.card := by
    unfold B
    rw [card_powersetCard]
    exact SignaturePool.ratio_lower (by decide) many
  refine ⟨Z,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show a ≤ n+a by omega))
    exact cost.trans (lo.trans (ct.trans (Nat.mul_le_mul_left _ (addresses n a))))
  · intro t ht
    obtain ⟨R,_,rfl⟩ := mem_image.mp ht
    exact ⟨data R,sdiff_subset,wk.trans (s.safe h ik (bound R)),len R,rfl⟩

theorem Record.count (h : P.Record D I f k)
    (wk : W ⊆ P.page P.seed) (size : I.card = P.seed.card+4*m)
    (seed : P.seed.card ≤ a) (cost : 2^r * (n+a).choose a ≤ 2^m)
    (cap : I.card*p ≤ n+m) (room : n+m ≤ S.card) :
    ∃ K ⊆ S, K.card = n+m ∧ diverse D K W n k r := by
  obtain ⟨A,e,left,num,sites⟩ := h.select size
  obtain ⟨K,ik,ks,hk⟩ := exists_subsuperset_card_eq
    (P.subset h.upper) ((P.cap h.upper).trans cap) room
  exact ⟨K,ks,hk,sites.count h ik ks wk hk num seed cost⟩

end
end Guarded.Frame
end

section
namespace Guarded
open ProperList Finset
noncomputable section

variable {X H J : Type*} [LinearOrder X] (D : Problem X H J)
  (gate : Finset X → Finset X) {k n m p a r l : ℕ}

def hasFrame (S : Finset X) (k p a : ℕ) :=
  ∃ P : Frame S gate p, P.seed.card ≤ a ∧ ∃ W ⊆ P.keys P.seed,
    W.card ≤ k ∧ ∃ j, D.fits S (D.pick W j)

structure Solves (k p a N : ℕ) (L : Finset X → H) : Prop where
  consistent : ∀ U, (∃ h, D.fits U h) → D.fits U (L U)
  from_list : ∀ U, D.ready U k → D.offer U k (L U)
  success : ∀ S, hasFrame D gate S k p a →
    ∃ U ⊆ S, U.card ≤ N ∧ D.offer U k (L U) ∧ D.fits S (L U)

def prefer (paint : Table n k J → Cmd n k J) (U : Finset X) (h : H) : Prop :=
  D.fits U h ∧ if hu : U.card = n then h = instruction D paint hu
    else D.offer (gate U ∩ U) k h

lemma sound (paint : Table n k J → Cmd n k J) (U : Finset X) (h : H)
    (ok : prefer D gate paint U h) : D.fits U h ∧ D.offer U k h := by
  refine ⟨ok.1,?_⟩
  have use := ok.2
  split at use
  · subst h
    exact allowed D _ _
  · exact D.offer_mono inter_subset_right use

theorem decode [Fintype J] [Nonempty J]
    (bound : (a+4*m)*p < n) (cost : 2^r * (n+a).choose a ≤ 2^m)
    (pc : fitsBudget n (n+m) k (Fintype.card J) l)
    (st : enoughTables n (n+m) k (Fintype.card J) l r) :
    ∃ L, Solves D gate k p a (n+m) L := by
  classical
  obtain ⟨paint,full⟩ := choose_all pc
  obtain ⟨L,ok⟩ := D.choose_decoder k _ (sound D gate paint)
  refine ⟨L,fun U => (ok U).2.2,fun U => (ok U).2.1,?_⟩
  intro S hyp
  obtain ⟨P,small,W,sub,size,j,sol⟩ := hyp
  have kept := sub.trans (P.live_sub P.inside)
  have ws := kept.trans (P.subset P.inside)
  by_cases short : S.card ≤ n+m
  · have ready : D.ready S k := ⟨_,⟨W,ws,size,j,rfl⟩,sol⟩
    exact ⟨S,Subset.rfl,short,(ok S).2.1 ready,(ok S).2.2 ⟨_,sol⟩⟩
  obtain ⟨I,f,h,lim,alt⟩ := P.grow D k (4*m)
  have cap : I.card*p < n := lt_of_le_of_lt (Nat.mul_le_mul_right _
    (lim.trans (Nat.add_le_add_right small _))) bound
  rcases alt with stop|many
  · let U := P.page I
    have us : U ⊆ S := P.subset h.upper
    have len : U.card < n := lt_of_le_of_lt (P.cap h.upper) cap
    have eq : gate U ∩ U = P.keys I := by
      rw [show gate U = P.keys I from P.parse _ h.lower h.upper]
      exact inter_eq_left.mpr (P.live_sub h.upper)
    have good : prefer D gate paint U (D.pick W j) := by
      refine ⟨fun x hx => sol x (us hx),?_⟩
      rw [dite_eq_right len.ne,eq]
      exact D.offer_mono (biUnion_subset_biUnion_of_subset_left P.live h.lower)
        (show D.offer (P.keys P.seed) k (D.pick W j) from ⟨W,sub,size,j,rfl⟩)
    have out := (ok U).1 ⟨_,good⟩
    refine ⟨U,us,by omega,(sound D gate paint _ _ out).2,?_⟩
    obtain ⟨onU,msg⟩ := out
    rw [dite_eq_right len.ne,eq] at msg
    obtain ⟨A,as,sz,t,read⟩ := msg
    rw [← read] at onU ⊢
    exact stop A as sz t onU
  · obtain ⟨K,ks,hk,tables⟩ := h.count kept many small cost (by omega) (by omega)
    obtain ⟨U,uk,hu,hit⟩ := recover D hk tables size j st paint full
    have us := uk.trans ks
    have good : prefer D gate paint U (D.pick W j) :=
      ⟨fun x hx => sol x (us hx),by rw [dite_eq_left hu]; exact hit.symm⟩
    have out := (ok U).1 ⟨_,good⟩
    refine ⟨U,us,by omega,(sound D gate paint _ _ out).2,?_⟩
    have msg := out.2
    rw [dite_eq_left hu] at msg
    rwa [msg,hit]

end
end Guarded
end

section
namespace Guarded
open ProperList
variable {N n a k b c s p q d : ℕ}

def scale (k a s b : ℕ) := (s+1)*(k+a+1)+b
def length (a p d : ℕ) := (a+4*(80*d))*p+1

lemma common (k a s b : ℕ) : ∃ q, 0 < q ∧ k ≤ q ∧ a ≤ q ∧
    (s+1)*q ≤ scale k a s b ∧ scale k a s b ≤ 2*((s+1)*q) := by
  let t := b/(s+1)
  have lt : b < (s+1)*(t+1) := Nat.lt_mul_div_succ _ (Nat.succ_pos _)
  have lo : (s+1)*t ≤ b := Nat.mul_div_le _ _
  have base : s+1 ≤ (s+1)*(k+a+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have nonneg : 0 ≤ t := Nat.zero_le _
  refine ⟨k+a+1+t,by omega,by omega,by omega,?_⟩
  unfold scale
  rw [Nat.mul_add (s+1) (k+a+1) t]
  rw [Nat.mul_add _ t,mul_one] at lt
  omega

lemma cap (hp : p ≤ 2^s) (ha : a ≤ q) (hd : (s+1)*q ≤ d) (hq : 0 < q) :
    length a p d + 80*d + q ≤ 2^(9+s)*d := by
  have l : q ≤ d := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hd
  have one : 1 ≤ 2^s := Nat.one_le_pow _ _ (by decide)
  unfold length
  rw [pow_add,show 2^9=512 by decide]
  nlinarith only [l,ha,hq,Nat.mul_le_mul_left (a+4*(80*d)) hp,
    Nat.mul_le_mul_right (2^s) (ha.trans l),Nat.mul_le_mul_right d one]

lemma choose_small (lim : N+q ≤ 2^(9+s)*d)
    (hd : (s+1)*q ≤ d) (up : d ≤ 2*((s+1)*q)) (le : k ≤ q) :
    (N+k).choose k ≤ 2^(12*d) := by
  have big : N+q ≤ 2^(10+s+s)*q := by
    apply lim.trans
    have mid : d ≤ 2*(2^s*q) :=
      up.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self))
    exact (Nat.mul_le_mul_left _ mid).trans_eq (by
      rw [show 10+s+s=9+s+1+s by omega,pow_add _ _ s,pow_succ]; ring)
  calc
    _ = (N+k).choose N := Nat.choose_symm_add.symm
    _ ≤ (N+q).choose N := Nat.choose_le_choose _ (Nat.add_le_add_left le _)
    _ = (N+q).choose q := Nat.choose_symm_add
    _ ≤ (4*2^(10+s+s))^q := SignaturePool.ratio_upper (Nat.pow_pos (by decide)) big
    _ = 2^((2+(10+s+s))*q) := by rw [pow_mul,pow_add 2 2 (10+s+s)]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

lemma budget (hn : n ≤ N) (hd : 0 < d)
    (rows : N ≤ 2^(11*d)) (col : cols N k c ≤ 2^(13*d)) :
    fitsBudget n N k c (40*d) ∧ enoughTables n N k c (40*d) (68*d) := by
  have loc : cols n k c ≤ 2^(13*d) := by
    apply le_trans _ col
    exact Nat.mul_le_mul_right c (Nat.choose_le_choose k (Nat.add_le_add_right hn k))
  have main : N*cols N k c ≤ 2^(24*d) := by
    apply (Nat.mul_le_mul rows col).trans
    rw [← pow_add,show 11*d+13*d=24*d by omega]
  have small : 2^(13*d) ≤ 2^(24*d) := Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · have t : N*cols N k c + cols n k c + cols N k c + cols n k c ≤ 2^(2+24*d) := by
      rw [pow_add,show 2^2=4 by decide]
      omega
    unfold fitsBudget
    apply (Nat.mul_le_mul loc t).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold enoughTables
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul loc col)).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem costs (hp : p ≤ 2^s) (hc : c ≤ 2^b) (k a : ℕ) :
    let v := scale k a s b
    let w := length a p v
    2^(68*v) * (w+a).choose a ≤ 2^(80*v) ∧
    fitsBudget w (w+80*v) k c (40*v) ∧ enoughTables w (w+80*v) k c (40*v) (68*v) := by
  let d := scale k a s b
  let n := length a p d
  obtain ⟨q,hq,hk,ha,low,up⟩ := common k a s b
  have lim : n+80*d+q ≤ 2^(9+s)*d := cap hp ha low hq
  have hd : 0 < d := lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) hq) low
  have hs : s+1 ≤ d := le_trans (Nat.le_mul_of_pos_right _ hq) low
  have large : n+80*d ≤ 2^(11*d) := by
    apply (Nat.le_add_right _ _).trans lim |>.trans
    apply (Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self (n:=d)).le)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have col : cols (n+80*d) k c ≤ 2^(13*d) := by
    unfold cols
    apply (Nat.mul_le_mul (choose_small lim low up hk) hc).trans
    rw [← pow_add]
    have : b ≤ d := Nat.le_add_left _ _
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_,budget (Nat.le_add_right _ _) hd large col⟩
  have bound : n+q ≤ 2^(9+s)*d := le_trans (by omega) lim
  apply (Nat.mul_le_mul_left (2^(68*d)) (choose_small bound low up ha)).trans
  rw [← pow_add,show 68*d+12*d=80*d by omega]

end Guarded
end

section
namespace Guarded
open ProperList Finset

variable {X H J : Type*} [LinearOrder X] (D : Problem X H J)
  (gate : Finset X → Finset X) {b p s : ℕ}

def rate (k a p s b : ℕ) : ℕ :=
  let d := Guarded.scale k a s b
  length a p d + 80*d

theorem compress [Fintype J] [Nonempty J] (k a : ℕ)
    (hp : p ≤ 2^s) (hc : Fintype.card J ≤ 2^b) :
    ∃ L, Solves D gate k p a (rate k a p s b) L := by
  obtain ⟨cost,pc,st⟩ := costs hp hc k a
  exact decode D gate (Nat.lt_succ_self _) cost pc st

theorem rate_bound (k a s b : ℕ) (hp : 0 < p) :
    rate k a p s b ≤ 402 * p * Guarded.scale k a s b := by
  let d := Guarded.scale k a s b
  have big : k+a+1 ≤ d :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_right _ _)
  have h : a+1 ≤ d := by omega
  change (a+4*(80*d))*p+1+80*d ≤ 402*p*d
  nlinarith only [Nat.mul_le_mul_right p h,Nat.mul_le_mul_right d hp,hp]

theorem linear [Fintype J] [Nonempty J] (k a : ℕ)
    (pos : 0 < p) (hp : p ≤ 2^s) (hc : Fintype.card J ≤ 2^b) :
    ∃ L, Solves D gate k p a (402*p*((s+1)*(k+a+1)+b)) L := by
  obtain ⟨L,h⟩ := compress D gate k a hp hc
  refine ⟨L,h.consistent,h.from_list,fun S hyp => ?_⟩
  obtain ⟨U,sub,sz,ok⟩ := h.success S hyp
  exact ⟨U,sub,sz.trans (rate_bound k a s b pos),ok⟩

end Guarded
end

theorem Conjectures.SampleCompression.GuardedMenuLinearErasure :
  (by
  classical
  exact ∀ (X : Type) [LinearOrder X] (H J : Type) [Fintype J] [Nonempty J]
    (test : H → X → Bool) (pick : Finset X → J → H) (k b : ℕ),
    Fintype.card J ≤ 2^b →
    let fits := fun (S : Finset X) h => ∀ x ∈ S, test h x = true
    let offer := fun (S : Finset X) h => ∃ A ⊆ S, A.card ≤ k ∧ ∃ j, pick A j = h
    let ready := fun S => ∃ h, offer S h ∧ fits S h
    ∀ (gate : Finset X → Finset X) (p s a : ℕ), 0 < p → p ≤ 2^s →
    ∃ L : Finset X → H, (∀ U, (∃ h, fits U h) → fits U (L U)) ∧
      (∀ U, ready U → offer U (L U)) ∧
      ∀ (S ids seed : Finset X) (grp live : X → Finset X),
        seed ⊆ ids → ids.biUnion grp = S → (∀ i ∈ ids, i ∈ grp i) →
        (∀ i ∈ ids, (grp i).card ≤ p) →
        (∀ i ∈ ids, ∀ j ∈ ids, i < j → ∀ x ∈ grp i, ∀ y ∈ grp j, x < y) →
        (∀ i ∈ ids, live i ⊆ grp i) →
        (∀ I, seed ⊆ I → I ⊆ ids → gate (I.biUnion grp) = I.biUnion live) →
        (∀ i ∈ ids, i ∉ seed → ∃ u ∈ grp i, ∃ v ∈ grp i, u < v ∧
          (∀ x ∈ grp i, u ≤ x ∧ x ≤ v) ∧ (∀ x ∈ live i, u < x ∧ x < v)) →
        seed.card ≤ a → (∃ W ⊆ seed.biUnion live, W.card ≤ k ∧ ∃ j, fits S (pick W j)) →
        ∃ U ⊆ S, U.card ≤ 402*p*((s+1)*(k+a+1)+b) ∧ offer U (L U) ∧ fits S (L U)) := by
  classical
  intro X _ H J _ _ test pick k b hc fits offer ready gate p s a hp up
  let D : ProperList.Problem X H J := ⟨test,pick⟩
  obtain ⟨L,h⟩ := Guarded.linear D gate k a hp up hc
  refine ⟨L,h.consistent,h.from_list,?_⟩
  intro S ids seed grp live sub cover own width sep valid parse margin size key
  let P : Guarded.Frame S gate p :=
    ⟨ids,seed,grp,live,sub,cover,own,width,sep,valid,parse,margin⟩
  exact h.success S ⟨P,size,key⟩
