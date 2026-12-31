import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Combinatorics.SetFamily.DualVC
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Sum.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Order.PiLex
import Mathlib.Order.Interval.Set.Basic
import Conjectures.BenGreen.RectangleWeakNet
import Conjectures.ArxivProblems.PlanarRectangleUnionPiercing.PartB

section
namespace BoxDigits
open Finset PairWitness SmallWitness WordBoxes
open scoped Classical
noncomputable section

variable {d s : ℕ} {K B : Type*}

abbrev Owner (d s : ℕ) (B K : Type*) := Word d s B × Aux d K
abbrev Place (d s : ℕ) (B K : Type*) := WordBoxes.Point d s B × Field d s K
abbrev Component (d s : ℕ) (K : Type*) := Role d s × Tail s K

variable (hd : 0 < d) (hs : 0 < s) (c : Color d s) [Nonempty B]

def reader (y : Place d s B K) (v : Role d s) : Owner d s B K :=
  (wordAt c y.1 v,value hs y.2 v)

def present (a : Owner d s B K) (y : Place d s B K) := ∃ v, reader hs c y v = a

variable [Nonempty K]

def match_part (t : Component d s K) (a : Owner d s B K) (y : Place d s B K) :=
  reader hs c y t.1 = a ∧ label hd hs y.2 t.1 = t.2

lemma both (a : Owner d s B K) (y : Place d s B K) :
    present hs c a y ↔ ∃ t, match_part hd hs c t a y := by
  exact ⟨fun ⟨v,hv⟩ => ⟨(v,label hd hs y.2 v),hv,rfl⟩,fun ⟨t,h⟩ => ⟨t.1,h.1⟩⟩

lemma main_equal (good : faithful c) (y f : Place d s B K) (v : Role d s) :
    reader hs c y v = reader hs c f v ∧ label hd hs y.2 v = label hd hs f.2 v ↔
      (∀ z ∈ tiles v, y.1 z = f.1 z) ∧ (∀ z ∈ area v, y.2 z = f.2 z) := by
  rw [← same_area hd hs]
  simp only [reader,Prod.mk.injEq,and_assoc]
  apply and_congr_left'
  rw [cell good]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro hz
  rw [at_tile good f.1 hz]

variable [Fintype B] [Fintype K]

omit [Fintype K] in
include hd in
theorem assign (good : faithful c) (A : Finset (Owner d s B K))
    (large : threshold d s (Fintype.card B) < A.card) :
    ∃ y : Place d s B K, Function.Injective (reader hs c y) ∧
      ∀ v, reader hs c y v ∈ A := by
  obtain ⟨f,y,inj,inside,eq⟩ := inject_roles hd hs good Prod.fst A large
  obtain ⟨g,ok⟩ := all_values hs (fun v => (f v).2)
  have same : reader hs c (y,g) = f := by
    funext v
    exact Prod.ext (eq v) (ok v)
  exact ⟨(y,g),same.symm ▸ inj,by rw [same]; exact inside⟩

omit [Nonempty K] in
theorem depth (y : Place d s B K) :
    qty (fun a => present hs c a y) ≤ d+s := by
  have eq : marks (fun a => present hs c a y) = univ.image (reader hs c y) := by
    ext a; simp [present]
  rw [qty,eq]
  exact card_image_le.trans_eq (by rw [card_univ,role_count])

omit [Nonempty K] [Nonempty B] in
theorem population : Fintype.card (Owner d s B K) = Fintype.card B^len d s * Fintype.card K^d := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin]

omit [Nonempty K] in
theorem pieces : Fintype.card (Component d s K) = (d+s)*Fintype.card K^s := by
  rw [Fintype.card_prod,role_count,Fintype.card_fun,Fintype.card_fin]

end
end BoxDigits
end

section
namespace WordBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open ThresholdWitness
variable {d s p m : ℕ} {B : Type*} [Fintype B] [Nonempty B] {c : Color d s}

def boxes (c : Color d s) (x : Word d s B) := marks fun y => ∃ v, wordAt c y v = x

lemma covers (hd : 0 < d) (good : faithful c) (x : Word d s B) :
    (boxes c x).Nonempty := by
  let y (z : Grid d s) := x (c z)
  exact ⟨y,mem_marks.mpr ⟨.inr ⟨0,hd⟩,(cell good y _ _).mpr (fun _ _ => rfl)⟩⟩

theorem intersect (hd : 0 < d) (hs : 0 < s) (good : faithful c)
    (enough : threshold d s (Fintype.card B) < p) :
    HasPQ (boxes (B:=B) c) p (d+s) := by
  intro U sz
  obtain ⟨f,y,inj,inU,pick⟩ := inject_roles hd hs good id U (enough.trans_eq sz.symm)
  have sub : univ.image f ⊆ U.filter (fun x => y ∈ boxes c x) := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨inU _,mem_marks.mpr ⟨v,pick v⟩⟩
  have count := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,role_count] at count
  refine ⟨y,?_⟩
  convert! count using 2
  congr 1

lemma at_most (y : Point d s B) :
    qty (fun x => y ∈ boxes c x) ≤ d+s := by
  have same : marks (fun x => y ∈ boxes c x) = univ.image (wordAt c y) := by
    ext x; simp [boxes]
  rw [qty,same]
  exact card_image_le.trans_eq (by rw [card_univ,role_count])

theorem cost (hit : Hit (boxes (B:=B) c) m) :
    Fintype.card B^len d s ≤ m*(d+s) := by
  obtain ⟨W,sz,all⟩ := hit
  let f (y : Point d s B) (x) := y ∈ boxes c x
  have h := qty_union (P:=fun _ : Word d s B => True) (T:=W) f
    (fun x _ => all x) (fun y _ => at_most y)
  simp only [qty,marks,filter_true,card_univ,Fintype.card_fun,Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ sz)

theorem example_family (hd : 0 < d) (hs : 0 < s)
    (enough : threshold d s (Fintype.card B) < p) :
    ∃ c : Color d s, faithful c ∧
      (∀ x : Word d s B, (boxes c x).Nonempty) ∧
      HasPQ (boxes (B:=B) c) p (d+s) ∧
      (∀ y : Point d s B, qty (fun x => y ∈ boxes c x) ≤ d+s) ∧
      ∀ m, Hit (boxes (B:=B) c) m → Fintype.card B^len d s ≤ m*(d+s) := by
  obtain ⟨c,ok⟩ := colors hd hs
  exact ⟨c,ok,covers hd ok,intersect hd hs ok enough,at_most,fun _ => cost⟩

end
end WordBoxes
end

section
namespace WordBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open PiecewiseHit PairWitness.Tree

variable {d s m : ℕ} {B : Type} [LinearOrder B] [BoundedOrder B]

def padded (p : Fin m → B) (l : ℕ) (a : B) (i : Fin m) :=
  if i.val < l then p i else a

theorem interval (p x : Fin m → B) (l : ℕ) :
    (∀ i : Fin m, i.val < l → x i = p i) ↔
      toLex (padded p l ⊥) ≤ toLex x ∧ toLex x ≤ toLex (padded p l ⊤) := by
  constructor
  · intro h
    constructor
    · apply Pi.toLex_monotone
      intro i
      by_cases hi : i.val < l
      · simp [padded,hi,h i hi]
      simp [padded,hi]
    apply Pi.toLex_monotone
    intro i
    by_cases hi : i.val < l
    · simp [padded,hi,h i hi]
    simp [padded,hi]
  rintro ⟨low,high⟩ i hi
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have eq (a : B) (j : Fin m) (lt : j < i) : x j = padded p l a j := by
      have hj := lt_trans (show j.val < i.val from lt) hi
      simpa [padded,hj] using ih j lt hj
    have a := Pi.apply_le_of_toLex high (eq ⊤)
    have b := Pi.apply_le_of_toLex low (i:=i) (fun j lt => (eq ⊥ j lt).symm)
    simp [padded,hi] at a b
    exact le_antisymm a b

variable [Fintype B] [Nonempty B] {c : Color d s}

def part (c : Color d s) (v : Role d s) (x : Word d s B) :=
  marks fun y => wordAt c y v = x

omit [LinearOrder B] [BoundedOrder B] in
lemma one_layer (v : Role d s) : Nested (part (B:=B) c v) := by
  rintro a b ⟨y,ha,hb⟩
  simp only [part,mem_marks] at ha hb
  rw [← ha,← hb]
  exact .inl (Subset.refl _)

omit [LinearOrder B] [BoundedOrder B] in
lemma of_parts (c : Color d s) : gather (part (B:=B) c) = boxes c := by
  funext x
  ext y
  rw [assembled]
  simp [part,boxes]

def coordinate (i : Fin d) (y : Point d s B) := toLex (fun j => y (i,j))
def endpoint (c : Color d s) (a : B) (i : Fin d) (v : Role d s) (x : Word d s B) :=
  toLex (padded (fun j => x (c (i,j))) (lengths v i) a)

theorem shape (good : faithful c) :
    rectangular (part (B:=B) c) coordinate (endpoint c ⊥) (endpoint c ⊤) := by
  intro v x y
  simp only [part,mem_marks,cell good,coordinate,endpoint,← interval]
  constructor
  · intro h i j hj
    exact h (i,j) ((in_tiles _ _).mpr hj)
  rintro h ⟨i,j⟩ hz
  exact h i j ((in_tiles _ _).mp hz)

theorem closed_family {p : ℕ} (hd : 0 < d) (hs : 0 < s)
    (big : threshold d s (Fintype.card B) < p) :
    ∃ c : Color d s,
      rectangular (part (B:=B) c) coordinate (endpoint c ⊥) (endpoint c ⊤) ∧
      (∀ v, Nested (part (B:=B) c v)) ∧
      (∀ x, (gather (part (B:=B) c) x).Nonempty) ∧
      ThresholdWitness.HasPQ (gather (part (B:=B) c)) p (d+s) ∧
      (∀ y, qty (fun x => y ∈ gather (part (B:=B) c) x) ≤ d+s) ∧
      ∀ m, Hit (gather (part (B:=B) c)) m → Fintype.card B^len d s ≤ m*(d+s) := by
  obtain ⟨c,ok,non,pq,mult,lb⟩ := example_family hd hs big
  refine ⟨c,shape ok,one_layer,?_⟩
  rw [of_parts]
  exact ⟨non,pq,mult,lb⟩

end
end WordBoxes
end

section
namespace CutBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open WordBoxes BoxDigits

variable {d s : ℕ} {B K : Type} [Nonempty B]

def letters (i : Fin d) (x : Place d s B K) (j : Fin (d+s)) :=
  toLex (if h : j.val < len d s then x.1 (i,⟨j.val,h⟩) else Classical.choice inferInstance,
    x.2 (i,j))

def axis (i : Fin d) (x : Place d s B K) := toLex (letters i x)

def agree (r : Role d s) (i : Fin d) (x y : Place d s B K) :=
  ∀ j : Fin (d+s), j.val < extra r i → letters i x j = letters i y j

lemma complete_words : full (axis (d:=d) (s:=s) (B:=B) (K:=K)) := by
  intro f
  refine ⟨(fun z => (f z.1).1 z,fun z => (f z.1).2 z),fun i => ?_⟩
  apply congrArg toLex
  funext j
  simp [letters]

lemma unpack (x y : Place d s B K) (v : Role d s) :
    (∀ i, agree v i x y) ↔
      (∀ z ∈ tiles v, x.1 z = y.1 z) ∧ (∀ z ∈ area v, x.2 z = y.2 z) := by
  constructor
  · intro eq
    constructor
    · rintro ⟨i,j⟩ hj
      have bound : j.val < d+s := by have := j.isLt; unfold len at this; omega
      have yes := eq i ⟨j.val,bound⟩ ((aligned v i j.val j.isLt).mpr ((in_tiles _ _).mp hj))
      simpa [letters,j.isLt] using congrArg (fun a => (ofLex a).1) yes
    rintro ⟨i,j⟩ hj
    exact congrArg (fun a => (ofLex a).2) (eq i j ((at_area _ _).mp hj))
  rintro ⟨h,g⟩ i j hj
  apply congrArg toLex
  refine Prod.ext ?_ (g _ ((at_area v (i,j)).mpr hj))
  by_cases small : j.val < len d s
  · have a := h (i,⟨j.val,small⟩) ((in_tiles _ _).mpr ((aligned v i j.val small).mp hj))
    simpa [small] using a
  simp [small]

variable [Nonempty K] (hd : 0 < d) (hs : 0 < s) {c : Color d s}

lemma reads (good : faithful c) (v : Role d s) (l : Tail s K) (a : Owner d s B K)
    {x : Place d s B K} (hx : match_part hd hs c (v,l) a x) (y : Place d s B K) :
    match_part hd hs c (v,l) a y ↔ ∀ i, agree v i x y := by
  rw [unpack,← main_equal hd hs c good]
  change reader hs c x v = a ∧ label hd hs x.2 v = l at hx
  rw [hx.1,hx.2,eq_comm,eq_comm (a:=l)]
  rfl

variable [LinearOrder B] [LinearOrder K] [BoundedOrder B] [BoundedOrder K]

omit [Nonempty K] in
lemma segments : partitioned (axis (d:=d) (s:=s) (B:=B) (K:=K)) agree := by
  intro v i
  constructor
  · exact ⟨fun _ _ _ => rfl,fun h j hj => (h j hj).symm,
      fun h g j hj => (h j hj).trans (g j hj)⟩
  intro x y z low high same
  have first := (interval (letters i x) (letters i x) (extra v i)).mp fun _ _ => rfl
  have last := (interval (letters i x) (letters i z) (extra v i)).mp fun j hj => (same j hj).symm
  have eq := (interval (letters i x) (letters i y) (extra v i)).mpr
    ⟨first.1.trans low,high.trans last.2⟩
  exact fun j hj => (eq j hj).symm

variable [Fintype B] [Fintype K]

def base (c : Color d s) (a : Owner d s B K) (v : Role d s) (l : Tail s K) :=
  marks (match_part hd hs c (v,l) a)

theorem base_shape (good : faithful c) (e : Fin d) (a : Owner d s B K)
    (v : Role d s) (l : Tail s K) :
    strip axis e agree v (base hd hs c a v l) := by
  have test (x : Place d s B K) (hx : x ∈ base hd hs c a v l) (y : Place d s B K) :
      y ∈ base hd hs c a v l ↔ ∀ i, agree v i x y := by
    exact mem_marks.trans (reads hd hs good v l a (mem_marks.mp hx) y)
  refine ⟨fun x hx y hy i _ => (test x hx y).mp hy i,?_⟩
  intro x hx y hy z lo hi other
  apply (test x hx z).mpr
  intro i
  by_cases first : i = e
  · subst i
    exact (segments v e).2 x z y lo hi ((test x hx y).mp hy e)
  exact other i first

omit [LinearOrder B] [LinearOrder K] [BoundedOrder B] [BoundedOrder K] in
lemma one_label (a : Owner d s B K) (v : Role d s) (x : Place d s B K)
    {l t : Tail s K} (hl : x ∈ base hd hs c a v l) (ht : x ∈ base hd hs c a v t) : l = t :=
  (mem_marks.mp hl).2.symm.trans (mem_marks.mp ht).2

end
end CutBoxes
end

section
namespace CutBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {L D X R C : Type} [LinearOrder L]

def gap (U : Finset L) (x : L) := (U.filter fun v => v < x).card

lemma gap_subset (U : Finset L) {a b : L} (h : a ≤ b) :
    (U.filter fun v => v < a) ⊆ U.filter fun v => v < b := by
  intro v hv
  obtain ⟨inU,lt⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨inU,lt_of_lt_of_le lt h⟩

lemma gap_monotone (U : Finset L) : Monotone (gap U) := by
  intro a b le
  exact card_le_card (gap_subset U le)

lemma between_gaps (U : Finset L) {x y z : L} {j : ℕ}
    (lo : x ≤ y) (hi : y ≤ z) (last : z ∉ U) (a : gap U x = j) (b : gap U z = j) :
    y ∉ U ∧ gap U y = j := by
  have eq := le_antisymm ((gap_monotone U hi).trans b.le) (a.ge.trans (gap_monotone U lo))
  refine ⟨fun hy => ?_,eq⟩
  have gt : y < z := lt_of_le_of_ne hi fun e => last (e ▸ hy)
  have sub := gap_subset U hi
  have same := eq_of_subset_of_card_le sub (b.le.trans eq.ge)
  have v : y ∈ U.filter (fun v => v < z) := mem_filter.mpr ⟨hy,gt⟩
  rw [← same] at v
  exact lt_irrefl _ (mem_filter.mp v).2

variable (u : D → X → L) (e : D) [Bot C]

def fine (i : D) (z : X × C) := toLex (u i z.1, if i = e then z.2 else ⊥)

def pull (same : R → D → X → X → Prop) (r : R) (i : D) (z w : X × C) :=
  same r i z.1 w.1

omit [LinearOrder L] in
lemma color {z w : X × C} (eq : fine u e e z = fine u e e w) : z.2 = w.2 := by
  simpa [fine] using congrArg (fun a => (ofLex a).2) eq

omit [LinearOrder L] in
lemma fine_grid (grid : full u) : full (fine (C:=C) u e) := by
  intro f
  obtain ⟨y,hy⟩ := grid fun i => (f i).1
  refine ⟨(y,(f e).2),fun i => ?_⟩
  by_cases h : i = e
  · subst i; simp [fine,hy]
  simp [fine,h,hy]

variable [LinearOrder C]

lemma coarse {x y : X × C} {i : D} (h : fine u e i x ≤ fine u e i y) :
    u i x.1 ≤ u i y.1 :=
  Prod.Lex.monotone_fst _ _ h

variable (same : R → D → X → X → Prop)

lemma fine_part (valid : partitioned u same) :
    partitioned (fine (C:=C) u e) (pull same) := by
  intro r i
  constructor
  · exact ⟨fun x => (valid r i).1.refl x.1,fun h => (valid r i).1.symm h,
      fun h g => (valid r i).1.trans h g⟩
  exact fun _ _ _ h g => (valid r i).2 _ _ _ (coarse u e h) (coarse u e g)

end
end CutBoxes
end

section
namespace CutBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {X D L C R T : Type} (u : D → X → L) (e : D)
variable [LinearOrder L] [LinearOrder C] [Bot C] (W : Finset (X × C)) (S : Finset X)

def cuts := (W.filter fun z => z.1 ∈ S).image (fine u e e)

variable [Fintype X] [Fintype C]

def segment (j : ℕ) := marks fun z : X × C =>
  z.1 ∈ S ∧ fine u e e z ∉ cuts u e W S ∧ gap (cuts u e W S) (fine u e e z) = j

def slices := (range ((cuts u e W S).card+1)).image (segment u e W S)

lemma keeps (z : X × C) :
    (∃ U ∈ slices u e W S, z ∈ U) ↔ z.1 ∈ S ∧ fine u e e z ∉ cuts u e W S := by
  constructor
  · rintro ⟨U,hU,hz⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp hU
    exact ⟨(mem_marks.mp hz).1,(mem_marks.mp hz).2.1⟩
  rintro ⟨a,b⟩
  let j := gap (cuts u e W S) (fine u e e z)
  have small : j ≤ (cuts u e W S).card := card_le_card (filter_subset _ _)
  exact ⟨_,mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le small)),
    mem_marks.mpr ⟨a,b,rfl⟩⟩

omit [Fintype C] [Fintype X] in
lemma removes {z : X × C} (inW : z ∈ W) (orig : z.1 ∈ S) : fine u e e z ∈ cuts u e W S :=
  mem_image_of_mem _ (mem_filter.mpr ⟨inW,orig⟩)

omit [Fintype C] [Fintype X] in
lemma safe {z : X × C} (out : z.2 ∉ W.image Prod.snd) : fine u e e z ∉ cuts u e W S := by
  intro hz
  obtain ⟨w,hw,eq⟩ := mem_image.mp hz
  exact out (mem_image.mpr ⟨w,(mem_filter.mp hw).1,color u e eq⟩)

lemma sliced {same : R → D → X → X → Prop} {r : R} (ok : strip u e same r S)
    {U : Finset (X × C)} (h : U ∈ slices u e W S) :
    strip (fine u e) e (pull same) r U := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  constructor
  · intro x hx y hy i ne
    exact ok.1 x.1 (mem_marks.mp hx).1 y.1 (mem_marks.mp hy).1 i ne
  intro x hx y hy z lo hi other
  obtain ⟨a,_,p⟩ := mem_marks.mp hx
  obtain ⟨b,free,q⟩ := mem_marks.mp hy
  exact mem_marks.mpr ⟨ok.2 _ a _ b _ (coarse u e lo) (coarse u e hi) other,
    between_gaps _ lo hi free p q⟩

lemma slices_bound : (slices u e W S).card ≤ (W.filter fun z => z.1 ∈ S).card+1 := by
  apply card_image_le.trans
  rw [card_range]
  exact Nat.add_le_add_right card_image_le _

variable [Fintype T]

omit [Fintype X] [Fintype C] [LinearOrder L] [LinearOrder C] [Bot C] in
lemma one_visit (A : T → Finset X) (one : ∀ x i j, x ∈ A i → x ∈ A j → i = j) :
    (∑ i, (W.filter fun z => z.1 ∈ A i).card) ≤ W.card := by
  simp only [card_filter]
  rw [sum_comm]
  have le (z : X × C) : (∑ i, if z.1 ∈ A i then 1 else 0) ≤ 1 := by
    rw [← card_filter]
    exact card_le_one.mpr fun i hi j hj => one _ i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  simpa using sum_le_sum (s:=W) (fun z _ => le z)

theorem per_layer (A : T → Finset X) (one : ∀ x i j, x ∈ A i → x ∈ A j → i = j) :
    (univ.biUnion fun i => slices u e W (A i)).card ≤ Fintype.card T + W.card := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun i _ => slices_bound u e W (A i))).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one,add_comm]
  exact Nat.add_le_add_left (one_visit W A one) _

end
end CutBoxes
end

section
namespace BoxDigits
open Finset PairWitness SmallWitness WordBoxes
open scoped Classical
noncomputable section

open ThresholdWitness

variable {B K : Type*} {d s p : ℕ} [Nonempty B] [Nonempty K]
variable (hd : 0 < d) (hs : 0 < s) (c : Color d s)

include hd in
lemma reachable (good : faithful c) (a : Owner d s B K) : ∃ y, present hs c a y := by
  let y (z : WordBoxes.Grid d s) := a.1 (c z)
  obtain ⟨g,hg⟩ := all_values hs (fun _ => a.2)
  exact ⟨(y,g),.inr ⟨0,hd⟩,Prod.ext ((cell good y _ _).mpr (fun _ _ => rfl)) (hg _)⟩

variable [Fintype B]

include hd in
theorem gathered (good : faithful c)
    (bound : (d+s-1)*threshold d s (Fintype.card B) < p) (f : Fin p → Owner d s B K) :
    ∃ y, d+s ≤ qty (fun i => present hs c (f i) y) := by
  by_cases big : threshold d s (Fintype.card B) < (univ.image f).card
  · obtain ⟨y,inj,all⟩ := assign hd hs c good _ big
    refine ⟨y,?_⟩
    let T := marks fun i => present hs c (f i) y
    have sub : univ.image (reader hs c y) ⊆ T.image f := by
      intro x hx
      obtain ⟨v,_,rfl⟩ := mem_image.mp hx
      obtain ⟨i,_,eq⟩ := mem_image.mp (all v)
      exact mem_image.mpr ⟨i,mem_marks.mpr ⟨v,eq.symm⟩,eq⟩
    have cmp := (card_le_card sub).trans card_image_le
    rwa [card_image_of_injective _ inj,card_univ,role_count] at cmp
  obtain ⟨a,sz⟩ := frequent_label f (by omega : 0 < d+s) (p:=threshold d s (Fintype.card B)+1)
    (by simpa using bound) (Nat.lt_succ_of_le (le_of_not_gt big))
  obtain ⟨y,hy⟩ := reachable hd hs c good a
  exact ⟨y,sz.trans (qty_mono fun i eq => by rwa [eq])⟩

omit [Fintype B] in
theorem constant_words [Subsingleton B] (f : Fin (d+s) → Owner d s B K) :
    ∃ y, ∀ i, present hs c (f i) y := by
  let e := Fintype.equivFinOfCardEq (role_count (d:=d) (s:=s))
  obtain ⟨g,hg⟩ := all_values hs (fun v => (f (e v)).2)
  let y : WordBoxes.Point d s B := fun _ => Classical.choice inferInstance
  refine ⟨(y,g),fun i => ⟨e.symm i,Prod.ext (Subsingleton.elim _ _) ?_⟩⟩
  change value hs g (e.symm i) = _
  rw [hg,e.apply_symm_apply]

omit [Fintype B] in
theorem small_p [Subsingleton B] (large : d+s ≤ p) (f : Fin p → Owner d s B K) :
    ∃ y, d+s ≤ qty (fun i => present hs c (f i) y) := by
  let e (i : Fin (d+s)) := i.castLE large
  have inj : Function.Injective e := fun _ _ eq => Fin.ext (congrArg (@Fin.val p) eq)
  obtain ⟨y,hits⟩ := constant_words hs c (f ∘ e)
  have sub : univ.image e ⊆ marks (fun i => present hs c (f i) y) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_marks.mpr (hits i)
  have cmp := card_le_card sub
  rw [card_image_of_injective _ inj,card_fin] at cmp
  exact ⟨y,cmp⟩

end
end BoxDigits
end

section
namespace BoxDigits
open Finset PairWitness SmallWitness WordBoxes
open scoped Classical
noncomputable section

open ThresholdWitness

variable {V P C : Type*} {q h p m : ℕ}

abbrev Copy (V P C : Type*) (h : ℕ) := V × {W : Finset (P × C) // W.card ≤ h}

structure Avoids (R : V → P → Prop) (E : Copy V P C h → Finset (P × C)) : Prop where
  inside : ∀ a z, z ∈ E a → R a.1 z.1
  avoids : ∀ a z, z ∈ a.2.val → z ∉ E a
  survives : ∀ a z, R a.1 z.1 → z.2 ∉ a.2.val.image Prod.snd → z ∈ E a

variable (R : V → P → Prop) (E : Copy V P C h → Finset (P × C))

def repeated (p q : ℕ) := ∀ f : Fin p → V, ∃ y, q ≤ qty (fun i => R (f i) y)

variable [Fintype C]

lemma clean {I : Type*} (A : Finset I) (W : I → Finset (P × C))
    (short : ∀ i, (W i).card ≤ h) (room : A.card*h < Fintype.card C) :
    ∃ c : C, ∀ i ∈ A, c ∉ (W i).image Prod.snd := by
  let L := A.biUnion fun i => (W i).image Prod.snd
  have sz : L.card < Fintype.card C :=
    lt_of_le_of_lt (card_biUnion_le_card_mul _ _ _ (fun i _ => card_image_le.trans (short i))) room
  rw [← card_univ] at sz
  obtain ⟨c,_,bad⟩ := exists_mem_notMem_of_card_lt_card sz
  exact ⟨c,fun i hi hin => bad (mem_biUnion.mpr ⟨i,hi,hin⟩)⟩

theorem punctured_indexed {X J : Type*} {P : V → X → Prop}
    {E : Copy V X C h → Finset (X × C)} (ok : Avoids P E) (meet : repeated P p q)
    (space : q*h < Fintype.card C) (f : J → Copy V X C h) : HasPQ (E ∘ f) p q := by
  intro U hu
  let e := (equivFinOfCardEq hu).symm
  let a (i) := f (e i).val
  obtain ⟨y,many⟩ := meet (fun i => (a i).1)
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq many
  obtain ⟨c,free⟩ := clean S (fun i => (a i).2.val)
    (fun i => (a i).2.property) (by rwa [sz])
  refine ⟨(y,c),?_⟩
  let b (i) := (e i).val
  have inj : Function.Injective b := fun _ _ eq => e.injective (Subtype.ext eq)
  have sub' : S.image b ⊆ U.filter (fun j => (y,c) ∈ (E ∘ f) j) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨(e i).property,ok.survives _ _ (by simpa using sub hi) (free i hi)⟩
  have cmp := card_le_card sub'
  rw [card_image_of_injective _ inj,sz] at cmp
  convert! cmp using 2
  congr 1

theorem punctured_pq (ok : Avoids R E) (pq : repeated R p q) (room : q*h < Fintype.card C) :
    HasPQ E p q :=
  punctured_indexed ok pq room id

theorem inhabited (ok : Avoids R E) (each : ∀ v, ∃ y, R v y)
    (room : h < Fintype.card C) (a : Copy V P C h) : (E a).Nonempty := by
  obtain ⟨y,hy⟩ := each a.1
  have sz : (a.2.val.image Prod.snd).card < (univ : Finset C).card :=
    lt_of_le_of_lt (card_image_le.trans a.2.property) (by rwa [card_univ])
  obtain ⟨c,_,bad⟩ := exists_mem_notMem_of_card_lt_card sz
  exact ⟨(y,c),ok.survives _ _ hy bad⟩

omit [Fintype C] in
theorem expensive [Fintype V] (ok : Avoids R E) (cover : Hit E m)
    (bound : ∀ y, qty (fun v => R v y) ≤ q) :
    Fintype.card V*(h+1) ≤ m*q := by
  obtain ⟨T,sz,all⟩ := cover
  let W (v : V) := T.filter fun z => R v z.1
  have demand (v) : h+1 ≤ (W v).card := by
    by_contra! low
    let a : Copy V P C h := (v,⟨W v,by omega⟩)
    obtain ⟨z,hz,hit⟩ := all a
    exact ok.avoids a z (mem_filter.mpr ⟨hz,ok.inside a z hit⟩) hit
  have enough := sum_le_sum (s:=univ) fun v _ => demand v
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at enough
  apply enough.trans
  unfold W
  simp only [card_filter]
  rw [sum_comm]
  have each (z : P × C) : (∑ v, if R v z.1 then 1 else 0) ≤ q := by
    rw [← qty_sum]
    exact bound _
  have cap := sum_le_sum (s:=T) fun z _ => each z
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at cap
  exact cap.trans (Nat.mul_le_mul_right _ sz)

end
end BoxDigits
end

section
namespace CutBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open BoxDigits ThresholdWitness
variable {V D R T X L C : Type} {h m p q z : ℕ}
variable [LinearOrder L] (u : D → X → L) (e : D) [LinearOrder C] [Bot C]
variable [Fintype R] [Fintype T] [Fintype X] [Fintype C]
variable (A : V → R → T → Finset X)

def parts (a : Copy V X C h) :=
  univ.biUnion fun r => univ.biUnion fun t => slices u e a.2.val (A a.1 r t)

def family (a : Copy V X C h) := (parts u e A a).biUnion id

lemma in_parts (a : Copy V X C h) (S : Finset (X × C)) :
    S ∈ parts u e A a ↔ ∃ r t, S ∈ slices u e a.2.val (A a.1 r t) := by
  simp [parts]

lemma in_family (a : Copy V X C h) (b : X × C) :
    b ∈ family u e A a ↔ ∃ r t, b.1 ∈ A a.1 r t ∧ fine u e e b ∉ cuts u e a.2.val (A a.1 r t) := by
  rw [family,mem_biUnion]
  constructor
  · rintro ⟨S,hs,hb⟩
    obtain ⟨r,t,h⟩ := (in_parts _ _ _ _ _).mp hs
    exact ⟨r,t,(keeps _ _ _ _ _).mp ⟨S,h,hb⟩⟩
  rintro ⟨r,t,h⟩
  obtain ⟨S,hs,hb⟩ := (keeps _ _ _ _ _).mpr h
  exact ⟨S,(in_parts _ _ _ _ _).mpr ⟨r,t,hs⟩,hb⟩

variable (P : V → X → Prop)
variable (same : R → D → X → X → Prop)

theorem admissible (view : ∀ v x, P v x ↔ ∃ r t, x ∈ A v r t) :
    Avoids P (family (C:=C) (h:=h) u e A) := by
  constructor
  · intro a b hb
    obtain ⟨r,t,orig,_⟩ := (in_family _ _ _ _ _).mp hb
    exact (view _ _).mpr ⟨r,t,orig⟩
  · intro a b ban hb
    obtain ⟨r,t,orig,kept⟩ := (in_family _ _ _ _ _).mp hb
    exact kept (removes u e _ _ ban orig)
  intro a b base free
  obtain ⟨r,t,orig⟩ := (view _ _).mp base
  exact (in_family _ _ _ _ _).mpr ⟨r,t,orig,safe u e _ _ (by simpa only [mem_image] using free)⟩

def unique := ∀ a r x i j, x ∈ A a r i → x ∈ A a r j → i = j

theorem budget (single : unique A) (a : Copy V X C h) :
    (parts u e A a).card ≤ Fintype.card R * (Fintype.card T + h) := by
  rw [← card_univ]
  apply card_biUnion_le_card_mul
  intro r _
  exact (per_layer u e a.2.val (A a.1 r) (single a.1 r)).trans (Nat.add_le_add_left a.2.property _)

theorem geometry (grid : full u) (valid : partitioned u same) (single : unique A)
    (shape : ∀ a r t, strip u e same r (A a r t)) :
    full (fine (C:=C) u e) ∧
    decomposition (fine u e) (parts (h:=h) (C:=C) u e A) (family u e A)
      (Fintype.card R * (Fintype.card T + h)) ∧
    projection_bound (fine u e) e (parts (h:=h) (C:=C) u e A) (Fintype.card R) := by
  have layers (a : Copy V X C h) (S) (hs : S ∈ parts u e A a) :
      ∃ r, strip (fine u e) e (pull same) r S := by
    obtain ⟨r,t,hS⟩ := (in_parts _ _ _ _ _).mp hs
    exact ⟨r,sliced u e _ _ (shape _ _ _) hS⟩
  have law := fine_part (C:=C) u e same valid
  have reach := fine_grid (C:=C) u e grid
  refine ⟨reach,⟨budget u e A single,?_,?_⟩,by_layers _ _ _ _ law reach layers⟩
  · intro a S hs
    obtain ⟨r,ok⟩ := layers a S hs
    exact strip_box _ _ _ law ok
  intro a x
  simp [family]

theorem cost [Fintype V] (view : ∀ v x, P v x ↔ ∃ r t, x ∈ A v r t)
    (each : ∀ v, ∃ x, P v x) (depth : ∀ x, qty (fun v => P v x) ≤ z)
    (pq : repeated P p q) (hq : 0 < q) (room : q*h < Fintype.card C) :
    (∀ a, (family (C:=C) (h:=h) u e A a).Nonempty) ∧ HasPQ (family (C:=C) (h:=h) u e A) p q ∧
      ∀ n, Hit (family (C:=C) (h:=h) u e A) n → Fintype.card V * (h+1) ≤ n*z := by
  have ok := admissible (C:=C) (h:=h) u e A P view
  have lt := lt_of_le_of_lt (Nat.le_mul_of_pos_left h hq) room
  exact ⟨BoxDigits.inhabited _ _ ok each lt,punctured_pq _ _ ok pq room,
    fun _ hit => expensive _ _ ok hit depth⟩

end
end CutBoxes
end

section
namespace CutBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open WordBoxes BoxDigits ThresholdWitness

variable {d s p : ℕ} (B K : Type)
variable [Fintype B] [Fintype K] [Nonempty B] [Nonempty K]

abbrev Hue (d s h : ℕ) := Fin ((d+s)*h+1)
abbrev Member (d s h : ℕ) := Copy (Owner d s B K) (Place d s B K) (Hue d s h) h
abbrev Location (d s h : ℕ) := Place d s B K × Hue d s h

def enough (d s p b : ℕ) :=
  (d+s-1)*threshold d s b < p ∨ b = 1 ∧ d+s ≤ p

omit [Fintype K] in
lemma repeatable (hd : 0 < d) (hs : 0 < s) {c : Color d s} (good : faithful c)
    (big : enough d s p (Fintype.card B)) :
    repeated (present (K:=K) (B:=B) hs c) p (d+s) := by
  rcases big with large | ⟨small,le⟩
  · exact gathered hd hs c good large
  have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp small.le
  exact small_p hs c le

variable [LinearOrder B] [LinearOrder K] [BoundedOrder B] [BoundedOrder K]

theorem lower (hd : 0 < d) (hs : 0 < s) (h : ℕ) (e : Fin d)
    (big : enough d s p (Fintype.card B)) :
    ∃ F : Member B K d s h → Finset (Finset (Location B K d s h)),
    ∃ E : Member B K d s h → Finset (Location B K d s h),
      full (fine (C:=Hue d s h) (axis (s:=s) (B:=B) (K:=K)) e) ∧
      decomposition (fine axis e) F E ((d+s)*(Fintype.card K^s+h)) ∧
      projection_bound (fine axis e) e F (d+s) ∧
      (∀ a, (E a).Nonempty) ∧ HasPQ E p (d+s) ∧
      HasPQ (fun a : Member B K d s h × Fin p => E a.1) p (d+s) ∧
      ∀ m, Hit E m → Fintype.card B^len d s * Fintype.card K^d * (h+1) ≤ m*(d+s) := by
  obtain ⟨c,good⟩ := colors hd hs
  let A := base (B:=B) (K:=K) hd hs c
  have uniq : unique A := fun a v x _ _ => one_label hd hs a v x
  have shape := geometry (C:=Hue d s h) (h:=h) axis e A agree complete_words segments uniq
    (base_shape hd hs good e)
  rw [role_count,show Fintype.card (Tail s K) = Fintype.card K ^ s by
    rw [Fintype.card_fun,Fintype.card_fin]] at shape
  have view (v : Owner d s B K) (x) : present hs c v x ↔ ∃ r t, x ∈ A v r t := by
    rw [both hd hs c]
    simp only [A,base,mem_marks,Prod.exists]
  have hits := CutBoxes.cost (C:=Hue d s h) (h:=h) axis e A (present hs c) view
    (reachable hd hs c good) (depth hs c) (repeatable B K hd hs good big)
    (by omega) (by rw [Fintype.card_fin]; omega)
  rw [population] at hits
  have admiss := admissible (C:=Hue d s h) (h:=h) axis e A (present hs c) view
  have more := punctured_indexed admiss (repeatable B K hd hs good big)
    (by rw [Fintype.card_fin]; omega) (fun a : Member B K d s h × Fin p => a.1)
  exact ⟨_,_,shape.1,shape.2.1,shape.2.2,hits.1,hits.2.1,more,hits.2.2⟩

end
end CutBoxes
end

section
namespace CutBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open PiecewiseHit ThresholdWitness

variable {X D L A : Type} [LinearOrder L] (u : D → X → L)
variable {k q l : ℕ} {E : A → Finset X} {F : A → Finset (Finset X)}

omit [LinearOrder L] in
lemma fill (size : ∀ a, (F a).card ≤ k)
    (assembled' : ∀ a x, x ∈ E a ↔ ∃ S ∈ F a, x ∈ S) (live : ∀ a, (E a).Nonempty) :
    ∃ C : Fin k → A → Finset X, (∀ i a, C i a ∈ F a) ∧ from_parts C E := by
  have non (a) : Nonempty ↥(F a) := by
    obtain ⟨x,hx⟩ := live a
    obtain ⟨S,hS,_⟩ := (assembled' _ _).mp hx
    exact ⟨⟨S,hS⟩⟩
  have emb (a) : Nonempty (↥(F a) ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,Fintype.card_fin]; exact size a)
  let f (a) := Classical.choice (emb a)
  let r (a) : Fin k → ↥(F a) := @Function.invFun _ _ (non a) (f a)
  refine ⟨fun i a => (r a i).val,fun i a => (r a i).property,?_⟩
  intro a x
  rw [assembled']
  constructor
  · rintro ⟨S,hs,hx⟩
    have := non a
    have atS : r a (f a ⟨S,hs⟩) = ⟨S,hs⟩ := Function.leftInverse_invFun (f a).injective _
    exact ⟨f a ⟨S,hs⟩,by change x ∈ (r a (f a ⟨S,hs⟩)).val; rw [atS]; exact hx⟩
  rintro ⟨i,h⟩
  exact ⟨_,(r a i).property,h⟩

variable (C : Fin k → A → Finset X)

def bit (i : D) (b : Bool) (t : Fin k) (a : A) (x : X) :=
  if b then ∃ y ∈ C t a, u i y ≤ u i x else ¬ ∃ y ∈ C t a, u i x ≤ u i y

lemma monotone_bits : chain_reads (bit u C) := by
  intro i x y
  have cmp (a b : X) (lt : u i a ≤ u i b) :
      ∀ c t z, bit u C i c t z a → bit u C i c t z b := by
    intro c t z
    cases c
    · change (¬∃ v ∈ C t z, u i a ≤ u i v) → ¬∃ v ∈ C t z, u i b ≤ u i v
      rintro h ⟨v,hv,up⟩
      exact h ⟨v,hv,lt.trans up⟩
    change (∃ v ∈ C t z, u i v ≤ u i a) → ∃ v ∈ C t z, u i v ≤ u i b
    rintro ⟨v,hv,dn⟩
    exact ⟨v,hv,dn.trans lt⟩
  exact (le_total (u i x) (u i y)).imp (cmp _ _) (cmp _ _)

lemma by_bits (shape : ∀ t a, Box u (C t a)) : determined C (bit u C) := by
  intro t a x y eq
  have transfer (z w : X) (same : ∀ i b, bit u C i b t a z ↔ bit u C i b t a w)
      (hz : z ∈ C t a) : w ∈ C t a := by
    apply shape
    intro i
    have lo : ∃ v ∈ C t a, u i v ≤ u i w := (same i true).mp ⟨z,hz,le_rfl⟩
    have hi : ∃ v ∈ C t a, u i w ≤ u i v := by
      by_contra h
      exact (same i false).mpr h ⟨z,hz,le_rfl⟩
    obtain ⟨v,hv,dn⟩ := lo
    obtain ⟨p,hp,up⟩ := hi
    exact ⟨v,hv,p,hp,dn,up⟩
  exact ⟨transfer x y eq,transfer y x fun i b => (eq i b).symm⟩

variable [Fintype X] [Fintype D]

theorem traces_of_boxes (hl : 1 < l) (shape : ∀ t a, Box u (C t a))
    (built : from_parts C E) :
    Forward (fun x a => x ∈ E a) q l q ((2*(k*(q*l))+1)^Fintype.card D) := by
  have eq : E = gather C := by
    funext a
    ext x
    rw [built,assembled]
  rw [eq]
  intro z
  apply le_trans (basis_le _ _)
  have cmp := trace_bound C (bit u C) z (monotone_bits u C) (by_bits u C shape)
  rwa [Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_option,Fintype.card_fin,Nat.sub_add_cancel (show 1 ≤ l by omega)] at cmp

end
end CutBoxes
end

section
namespace CutBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {X Y L D : Type} (key : Finset X → Y)

def separable (W : Finset (Finset X)) :=
  ∀ U ⊆ W, U.Nonempty → ∃ S ∈ U, ∃ x ∈ S,
    ∀ T ∈ U, key S = key T → ∀ y ∈ S, y ∈ T → x ∈ T

def sparse (Q : Finset (Finset X)) :=
  ∀ S ∈ Q, ∀ T ∈ Q, key S = key T → ∀ y ∈ S, y ∈ T → S = T

def stabs (W : Finset (Finset X)) (Z : Finset X) :=
  ∀ S ∈ W, ∃ x ∈ Z, x ∈ S

theorem select {W : Finset (Finset X)} (able : separable key W) :
    ∃ Q ⊆ W, ∃ Z : Finset X, Z.card ≤ Q.card ∧ sparse key Q ∧ stabs W Z := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases eq_empty_or_nonempty W with rfl|live
    · exact ⟨∅,Subset.refl _,∅,le_rfl,by simp [sparse],by simp [stabs]⟩
    obtain ⟨S,hs,x,hx,near⟩ := able W (Subset.refl _) live
    let U := W.filter fun T => x ∉ T
    have sub : U ⊆ W := filter_subset _ _
    have absent : S ∉ U := fun h => (mem_filter.mp h).2 hx
    have lt : U ⊂ W := ⟨sub,fun h => absent (h hs)⟩
    obtain ⟨Q,q,Z,sz,dis,hit⟩ := ih U lt (fun V hv => able V (hv.trans sub))
    refine ⟨insert S Q,insert_subset hs (q.trans sub),insert x Z,?_,?_,?_⟩
    · rw [card_insert_of_notMem (show S ∉ Q from fun h => absent (q h))]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ sz)
    · intro A ha B hb eq y hA hB
      rcases mem_insert.mp ha with rfl|a <;> rcases mem_insert.mp hb with rfl|b
      · rfl
      · exact ((mem_filter.mp (q b)).2 (near _ (sub (q b)) eq _ hA hB)).elim
      · exact ((mem_filter.mp (q a)).2 (near _ (sub (q a)) eq.symm _ hB hA)).elim
      exact dis _ a _ b eq _ hA hB
    intro T ht
    by_cases yes : x ∈ T
    · exact ⟨x,mem_insert_self _ _,yes⟩
    obtain ⟨y,hy,h⟩ := hit T (mem_filter.mpr ⟨ht,yes⟩)
    exact ⟨y,mem_insert_of_mem hy,h⟩

variable [Fintype X] [LinearOrder L] (u : D → X → L) (e : D)

theorem separable_boxes {W : Finset (Finset X)}
    (ok : ∀ S ∈ W, S.Nonempty ∧ Box u S) : separable (foot u e) W := by
  intro U sub non
  choose right inside last using fun S : ↥U => exists_max_image S.val (u e) (ok _ (sub S.property)).1
  obtain ⟨S,_,earliest⟩ := exists_min_image U.attach (fun T => u e (right T))
    (by obtain ⟨a,ha⟩ := non; exact ⟨⟨a,ha⟩,mem_attach _ _⟩)
  refine ⟨S.val,S.property,right S,inside S,?_⟩
  intro T ht eq y _ hy
  have inT := on_foot u e (inside S)
  rw [eq] at inT
  obtain ⟨z,hz,same⟩ := mem_marks.mp inT
  apply (ok T (sub ht)).2
  intro i
  by_cases h : i = e
  · subst i
    let t : ↥U := ⟨T,ht⟩
    exact ⟨y,hy,right t,inside t,last S _ ‹y ∈ S.val›,earliest t (mem_attach _ _)⟩
  exact ⟨z,hz,z,hz,(same i h).ge,(same i h).le⟩

variable {A : Type} {h : ℕ}

omit [LinearOrder L] in
theorem by_foot {F : A → Finset (Finset X)} (bound : projection_bound u e F h)
    {Q : Finset (Finset X)} (source : ∀ S ∈ Q, ∃ a, S ∈ F a)
    (uniq : sparse (foot u e) Q) (x : X) :
    (Q.filter (fun S => x ∈ S)).card ≤ h := by
  apply le_trans _ (bound x)
  apply card_le_card_of_injOn (foot u e)
  · intro S hs
    obtain ⟨inQ,hit⟩ := mem_filter.mp hs
    obtain ⟨a,ha⟩ := source S inQ
    exact mem_marks.mpr ⟨on_foot u e hit,a,S,ha,rfl⟩
  intro S hs T ht eq
  exact uniq S (mem_filter.mp hs).1 T (mem_filter.mp ht).1 eq x (mem_filter.mp hs).2 (mem_filter.mp ht).2

end
end CutBoxes
end

section
namespace CutBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open PiecewiseHit
variable {X A : Type} [Fintype X] {b h : ℕ} (F : A → Finset (Finset X)) (g : ℕ → ℕ)

def pool (W : Finset (Finset X)) := ∀ S ∈ W, S.Nonempty ∧ ∃ a, S ∈ F a

def multiply (Q : Finset (Finset X)) (h : ℕ) :=
  ∀ x, (Q.filter (fun S => x ∈ S)).card ≤ h

def from_packing :=
  ∀ W, pool F W → ∀ b, (∀ Q ⊆ W, multiply Q 1 → Q.card ≤ b) →
    ∃ Z : Finset X, Z.card ≤ g b ∧ stabs W Z

def weak :=
  ∀ W, pool F W → ∀ (w : X → ℕ), 0 < ∑ x, w x →
    ∀ b, (∀ S ∈ W, (∑ x, w x) ≤ b * mass w S) →
    ∃ Z : Finset X, Z.card ≤ g b ∧ stabs W Z

theorem charge {W Q : Finset (Finset X)} (w : X → ℕ) (pos : 0 < ∑ x, w x)
    (high : ∀ S ∈ W, (∑ x, w x) ≤ b * mass w S) (sub : Q ⊆ W)
    (cap : multiply Q h) : Q.card ≤ b*h := by
  have lim := sum_le_sum (s:=Q) (fun S hs => high S (sub hs))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at lim
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [mul_assoc]
  exact lim.trans (Nat.mul_le_mul_left _ (total w Q cap))

theorem via_packing (bound : from_packing F g) : weak F g := by
  intro W src w pos n high
  apply bound W src n
  intro Q sub cap
  simpa using charge w pos high sub cap

variable {D L : Type} [LinearOrder L] (u : D → X → L) (e : D)

theorem via_foot (bound : projection_bound u e F h)
    (shape : ∀ a, ∀ S ∈ F a, Box u S) : weak F (fun b => b*h) := by
  intro W src w pos n high
  have valid (S) (hs : S ∈ W) : S.Nonempty ∧ Box u S := by
    obtain ⟨non,a,ha⟩ := src S hs
    exact ⟨non,shape _ _ ha⟩
  obtain ⟨Q,sub,Z,sz,dis,ok⟩ := select _ (separable_boxes u e valid)
  have cap := by_foot u e bound (fun S hs => (src S (sub hs)).2) dis
  exact ⟨Z,sz.trans (charge w pos high sub cap),ok⟩

variable {k : ℕ} {E : A → Finset X} [Nonempty X]
variable (C : Fin k → A → Finset X)

theorem rounding (hk : 0 < k) (built : from_parts C E) (src : ∀ i a, C i a ∈ F a)
    (net : weak F g) (high : heavy (fun a x => x ∈ E a) b) : Hit E (g (k*b)) := by
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨w,pos,good⟩ := high
  have totalPos : 0 < ∑ x, w x := sum_pos (fun x _ => pos x) univ_nonempty
  let W := large C w (k*b)
  have high' : ∀ S ∈ W, (∑ x, w x) ≤ k*b * mass w S := fun _ hs => (mem_marks.mp hs).2
  have source : pool F W := by
    intro S hs
    obtain ⟨⟨i,a,rfl⟩,hi⟩ := mem_marks.mp hs
    refine ⟨?_,a,src i a⟩
    by_contra! empty
    exact totalPos.not_ge (hi.trans_eq (by simp [mass,empty]))
  obtain ⟨Z,sz,ok⟩ := net W source w totalPos (k*b) high'
  refine ⟨Z,sz,fun a => ?_⟩
  have hi : (∑ x, w x) ≤ b * mass w (E a) := by
    convert! good a using 2
    unfold mass
    congr 2
    funext x
    by_cases h : x ∈ E a <;> simp [h]
  obtain ⟨i,enough⟩ := component C w built b a hi
  rw [Fintype.card_fin] at enough
  obtain ⟨x,hx,hit⟩ := ok _ (mem_marks.mpr ⟨⟨i,a,rfl⟩,enough⟩)
  exact ⟨x,hx,(built _ _).mpr ⟨i,hit⟩⟩

end
end CutBoxes
end

section
namespace CutBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open ThresholdWitness
variable {D L X A : Type} [Fintype X] [Fintype D] [Nonempty X] [LinearOrder L]
variable {k h p q l j w : ℕ} {F : A → Finset (Finset X)} {E : A → Finset X}
variable (u : D → X → L)

def margin (d k q l j w : ℕ) :=
  2*(2*(k*(q*l))+1)^d * Nat.choose (j+w) q < (w+1)*l^q

def price (k q l : ℕ) := k*(2*(4*(q*l)))

variable (parts : decomposition u F E k) (live : ∀ a, (E a).Nonempty) (pq : HasPQ E p q)
variable (hk : 0 < k) (hq : 0 < q) (slots : (q-1)*(p-1) < j) (hl : 1 < l)
variable (room : margin (Fintype.card D) k q l j w)

include parts live pq hk hq slots hl room

theorem upper (g : ℕ → ℕ) (net : weak F g) : Hit E (g (price k q l)) := by
  obtain ⟨C,src,built⟩ := fill parts.1 parts.2.2 live
  have few := traces_of_boxes (q:=q) u C hl (fun t a => parts.2.1 a _ (src t a)) built
  have wt := hard_many _ few hq hl (show 2*(2*(k*(q*l))+1)^Fintype.card D *
    Nat.choose (j+w) q < (w+1)*l^q from room) (on_positions E live pq hq slots)
  have eq : (fun a x => x ∈ missesOf (fun x a => x ∈ E a) a) =
      (fun a x => x ∈ E a) := by funext a x; simp [missesOf]
  rw [eq] at wt
  exact rounding _ g C hk built src net wt

theorem with_packing (g : ℕ → ℕ) (rate : from_packing F g) : Hit E (g (price k q l)) :=
  upper u parts live pq hk hq slots hl room g (via_packing F g rate)

theorem restricted (e : D) (depth : projection_bound u e F h) :
    Hit E (price k q l * h) :=
  upper u parts live pq hk hq slots hl room _ (via_foot F u e depth parts.2.1)

end
end CutBoxes
end

section
namespace CutBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

variable {s c a d p q k l : ℕ}

lemma lower_root (hs : 0 < s) (hc : 0 < c) :
    ∃ t : ℕ, 0 < t ∧ (t = 1 ∨ c*t^s < a) ∧ a ≤ c*2^s*t^s := by
  have exists' : ∃ n, a ≤ c*n^s :=
    ⟨a,(Nat.le_self_pow hs.ne' a).trans (Nat.le_mul_of_pos_left _ hc)⟩
  let n := Nat.find exists'
  have bound : a ≤ c*n^s := Nat.find_spec exists'
  by_cases small : n ≤ 1
  · refine ⟨1,by decide,Or.inl rfl,?_⟩
    rw [mul_assoc,← mul_pow]
    exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have pos : n-1 < n := by omega
  refine ⟨n-1,by omega,.inr (lt_of_not_ge (Nat.find_min exists' pos)),?_⟩
  rw [mul_assoc,← mul_pow]
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

lemma upper_root (hs : 0 < s) (ha : 0 < a) :
    ∃ t : ℕ, 1 < t ∧ a < t^s ∧ t^s ≤ 2^s*a := by
  have exists' : ∃ n, a < n^s :=
    ⟨a+1,lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_self_pow hs.ne' _)⟩
  let n := Nat.find exists'
  have bound : a < n^s := Nat.find_spec exists'
  have large : 1 < n := by
    by_contra! small
    have le := Nat.pow_le_pow_left small s
    rw [one_pow] at le
    omega
  have low : (n-1)^s ≤ a := le_of_not_gt (Nat.find_min exists' (show n-1 < n by omega))
  refine ⟨n,large,bound,?_⟩
  apply le_trans _ (Nat.mul_le_mul_left (2^s) low)
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

def baseFactor (d q : ℕ) := 2*(2*q+1)^d*(2*q)^q
def upperFactor (d s : ℕ) := (16*(d+s))^s * baseFactor d (d+s)

lemma ready (hs : 0 < s) (hp : 0 < p) (hk : 0 < k) (hl : 1 < l)
    (eq : q = d+s) (size : baseFactor d q * k^d * p^(q-1) < l^s) :
    margin d k q l (q*p) (q*p) := by
  have hq : 0 < q := by omega
  have trace : 2*(k*(q*l))+1 ≤ (2*q+1)*k*l := by
    have one : 1 ≤ k*l := Nat.mul_pos hk (by omega)
    nlinarith
  have bound : Nat.choose (q*p+q*p) q ≤ (2*q)^q * p^(q-1) * p := by
    apply (Nat.choose_le_pow _ _).trans
    rw [show q*p+q*p=2*q*p by ring,mul_pow,mul_assoc,← pow_succ,Nat.sub_add_cancel hq]
  unfold margin
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left trace d)) bound)
  calc
    _ = baseFactor d q * k^d * p^(q-1) * (l^d * p) := by
      unfold baseFactor
      simp only [mul_pow]
      ring
    _ < l^s * (l^d * p) := Nat.mul_lt_mul_of_pos_right size (by positivity)
    _ = p * l^q := by rw [eq,pow_add]; ring
    _ ≤ (q*p+1)*l^q := Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left p hq).trans (by omega))

lemma choice (hs : 0 < s) (hp : 0 < p) (hk : 0 < k) (d : ℕ) :
    ∃ l, 1 < l ∧ margin d k (d+s) l ((d+s)*p) ((d+s)*p) ∧
      price k (d+s) l ^ s ≤ upperFactor d s * k^(d+s) * p^(d+s-1) := by
  let a := baseFactor d (d+s) * k^d * p^(d+s-1)
  have pos : 0 < a := by unfold a baseFactor; positivity
  obtain ⟨l,hl,lo,hi⟩ := upper_root hs pos
  refine ⟨l,hl,ready hs hp hk hl rfl lo,?_⟩
  rw [show price k (d+s) l = 8*(d+s)*k*l by unfold price; ring,mul_pow]
  apply le_trans (Nat.mul_le_mul_left _ hi)
  unfold upperFactor a
  rw [pow_add]
  rw [show 16*(d+s)=8*(d+s)*2 by ring]
  simp only [mul_pow]
  ring_nf
  exact le_rfl

open ThresholdWitness
variable {D L X A : Type} [Fintype X] [Fintype D] [Nonempty X] [LinearOrder L]
variable {h : ℕ} {F : A → Finset (Finset X)} {E : A → Finset X}
variable (u : D → X → L)
variable (dim : Fintype.card D = d) (parts : decomposition u F E k)
variable (live : ∀ a, (E a).Nonempty) (pq : HasPQ E p (d+s))
variable (hk : 0 < k) (hs : 0 < s) (hp : 0 < p)

include dim parts live pq hk hs hp

theorem scale (g : ℕ → ℕ) (net : weak F g) :
    ∃ n, Hit E (g n) ∧ n^s ≤ upperFactor d s * k^(d+s) * p^(d+s-1) := by
  obtain ⟨l,hl,room,bound⟩ := choice hs hp hk d
  have slots : (d+s-1)*(p-1) < (d+s)*p :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      (Nat.mul_lt_mul_of_pos_right (by omega) hp)
  exact ⟨price k (d+s) l,upper u parts live pq hk (by omega) slots hl (w:=(d+s)*p)
    (by rwa [dim]) _ net,bound⟩

theorem restricted_scale (e : D) (depth : projection_bound u e F h) :
    ∃ m, Hit E m ∧ m^s ≤ h^s * upperFactor d s * k^(d+s) * p^(d+s-1) := by
  obtain ⟨n,hit,bound⟩ := scale u dim parts live pq hk hs hp _ (via_foot F u e depth parts.2.1)
  refine ⟨n*h,hit,?_⟩
  rw [mul_pow]
  exact (Nat.mul_le_mul_right _ bound).trans_eq (by ring)

end
end CutBoxes
end

section
namespace CutBoxes
open Finset PairWitness SmallWitness
open scoped Classical
noncomputable section

open WordBoxes

variable {d s b t h p k m q : ℕ}

def lowerFactor (d s : ℕ) :=
  (2*(d+s)*2^s)^(d+s) * ((d+s)^3*2^s)^(d+s-1) * (d+s)^s

lemma pick_k (hs : 0 < s) (hq : 0 < q) (hk : q ≤ k) :
    ∃ t h, 0 < t ∧ q*(t^s+h) ≤ k ∧ t^s ≤ h+1 ∧ k ≤ 2*q*2^s*t^s := by
  obtain ⟨t,pos,sz,cmp⟩ := lower_root (a:=k) hs (show 0 < 2*q by omega)
  rcases sz with rfl | ok
  · exact ⟨1,0,pos,by simpa using hk,by simp,cmp⟩
  exact ⟨t,t^s,pos,le_trans (by ring_nf; exact le_rfl) ok.le,Nat.le_succ _,cmp⟩

lemma pick_p (hs : 0 < s) (hp : d+s ≤ p) :
    ∃ b, 0 < b ∧ enough d s p b ∧ p ≤ (d+s)^3*2^s*b^s := by
  obtain ⟨b,pos,sz,cmp⟩ := lower_root (a:=p) hs (show 0 < (d+s)^3 by positivity)
  refine ⟨b,pos,?_,cmp⟩
  rcases sz with rfl | ok
  · exact .inr ⟨rfl,hp⟩
  left
  unfold threshold
  apply lt_of_le_of_lt _ ok
  have h := Nat.sub_le (d+s) 1
  exact (Nat.mul_le_mul h (Nat.mul_le_mul_right _ h)).trans_eq (by ring)

lemma scaled (eq : q = d+s) (hd : 0 < d)
    (terms : k ≤ 2*q*2^s*t^s) (localSize : p ≤ q^3*2^s*b^s)
    (copies : t^s ≤ h+1) (cost : b^len d s*t^d*(h+1) ≤ m*q) :
    k^q * p^(q-1) ≤ lowerFactor d s * m^s := by
  have L : len d s = q-1 := by unfold len; omega
  have small := (Nat.mul_le_mul_left (b^len d s*t^d) copies).trans cost
  rw [L,mul_assoc,← pow_add,← eq] at small
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left terms q) (Nat.pow_le_pow_left localSize (q-1)))
  calc
    _ = (2*q*2^s)^q * (q^3*2^s)^(q-1) * (b^(q-1)*t^q)^s := by
      rw [mul_pow,mul_pow (q^3*2^s),mul_pow (b^(q-1)),← pow_mul,← pow_mul,← pow_mul,← pow_mul]
      rw [mul_comm s q,mul_comm s (q-1)]
      ring
    _ ≤ (2*q*2^s)^q * (q^3*2^s)^(q-1) * (m*q)^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
    _ = lowerFactor d s * m^s := by rw [mul_pow m,eq]; unfold lowerFactor; ring

open ThresholdWitness

def attains (d s k p : ℕ) :=
  ∃ (X A L : Type) (_ : Fintype X) (_ : Fintype A) (_ : Nonempty X) (_ : LinearOrder L),
  ∃ (u : Fin d → X → L) (e : Fin d) (F : A → Finset (Finset X)) (E : A → Finset X),
    p ≤ Fintype.card A ∧ full u ∧ decomposition u F E k ∧ projection_bound u e F (d+s) ∧
    (∀ a, (E a).Nonempty) ∧ HasPQ E p (d+s) ∧
    ∀ n, Hit E n → k^(d+s)*p^(d+s-1) ≤ lowerFactor d s * n^s

theorem lower_scale (hd : 0 < d) (hs : 0 < s) (hk : d+s ≤ k) (hp : d+s ≤ p) :
    attains d s k p := by
  obtain ⟨b,bb,localSize,bp⟩ := pick_p hs hp
  obtain ⟨t,h,bt,cap,copies,terms⟩ := pick_k hs (by omega) hk
  have : NeZero b := ⟨bb.ne'⟩
  have : NeZero t := ⟨bt.ne'⟩
  let e : Fin d := ⟨0,hd⟩
  obtain ⟨F,E,grid,built,depth,non,_,pq,cost⟩ := lower (Fin b) (Fin t) hd hs h e
    (p:=p) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at built
  rw [Fintype.card_fin,Fintype.card_fin] at cost
  let I := Member (Fin b) (Fin t) d s h
  let i : I := (Classical.choice inferInstance,⟨∅,by simp⟩)
  have many : p ≤ Fintype.card (I × Fin p) := by
    have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ hi
  refine ⟨Location (Fin b) (Fin t) d s h,I × Fin p,_,inferInstance,
    inferInstance,inferInstance,_,_,e,(fun a => F a.1),(fun a => E a.1),many,grid,
    ⟨fun a => (built.1 a.1).trans cap,fun a => built.2.1 a.1,fun a => built.2.2 a.1⟩,
    ?_,fun a => non a.1,pq,fun n hit => ?_⟩
  · intro x
    apply le_trans _ (depth x)
    apply qty_mono
    rintro W ⟨hx,a,S,hs,eq⟩
    exact ⟨hx,a.1,S,hs,eq⟩
  obtain ⟨Z,sz,good⟩ := hit
  exact scaled rfl hd terms bp copies (cost n ⟨Z,sz,fun a => good (a,⟨0,by omega⟩)⟩)

end
end CutBoxes
end

section
namespace RealBoxes
open Finset PairWitness SmallWitness CutBoxes ThresholdWitness
open scoped Classical
noncomputable section

variable {d s p k : ℕ}

theorem lower (hd : 0 < d) (hs : 0 < s) (hk : d+s ≤ k) (hp : d+s ≤ p) :
    ∃ (A : Type) (_ : Fintype A) (F : Table A (Fin d)) (e : Fin d),
      p ≤ Fintype.card A ∧ legal F k p (d+s) ∧ shallow F e (d+s) ∧
      ∀ m, pierce F m → k^(d+s)*p^(d+s-1) ≤ lowerFactor d s * m^s := by
  obtain ⟨X,A,L,fX,fA,nX,oL,u,e,F,E,many,grid,parts,depth,non,pq,cost⟩ :=
    lower_scale hd hs hk hp
  have : Nonempty (Fin d) := ⟨e⟩
  obtain ⟨fullGrid,ok,cap⟩ := convert_grid u grid parts depth
  exact ⟨A,fA,expand (coord u) F,e,many,legal_expansion _ _ ok non pq,
    depth_expansion _ _ ok fullGrid cap,
    fun m hit => cost m (return_points _ _ ok fullGrid hit)⟩

end
end RealBoxes
end

section
namespace RealBoxes
open Finset PairWitness SmallWitness CutBoxes ThresholdWitness
open scoped Classical
noncomputable section

variable {A D : Type} {k p q : ℕ} [Fintype A] (F : Table A D)

abbrev Pattern := ↥(pieces F) → Bool
abbrev Grid := D → Pattern F

def code (z : Space D) : Pattern F := fun S => decide (z ∈ S.val)
def sampled (x : Grid F) : Space D := fun i => Function.invFun (code F) (x i) i
def unitPoint (z : Space D) : Grid F := fun _ => code F z
def axis (i : D) (x : Grid F) := sampled F x i

lemma complete : full (axis F) := fun f => ⟨fun i => f i i,fun _ => rfl⟩

lemma equivalent (z : Space D) {S : Set (Space D)} (inF : S ∈ pieces F) :
    sampled F (unitPoint F z) ∈ S ↔ z ∈ S := by
  have same : code F (sampled F (unitPoint F z)) = code F z :=
    Function.invFun_eq ⟨z,rfl⟩
  simpa [code] using congrFun same ⟨S,inF⟩

variable [Fintype D]

def sampleSet (S : Set (Space D)) := marks fun x => sampled F x ∈ S
def sampleParts (a : A) := (F a).image (sampleSet F)
def sampleObj (a : A) := marks fun x => has F a (sampled F x)

lemma in_sample {x : Grid F} {S : Set (Space D)} : x ∈ sampleSet F S ↔ sampled F x ∈ S := mem_marks

lemma to_sample {z : Space D} {S : Set (Space D)} (inF : S ∈ pieces F) :
    unitPoint F z ∈ sampleSet F S ↔ z ∈ S :=
  (in_sample F).trans (equivalent F z inF)

lemma membership {a : A} {x : Grid F} : x ∈ sampleObj F a ↔ has F a (sampled F x) := mem_marks

lemma old_point {a : A} {z : Space D} (h : has F a z) : unitPoint F z ∈ sampleObj F a := by
  obtain ⟨S,hs,inS⟩ := h
  exact (membership _).mpr ⟨S,hs,(equivalent _ z ((mem_pieces _).mpr ⟨a,hs⟩)).mpr inS⟩

lemma sampled_box [Nonempty D] {S : Set (Space D)} (box : closed S) :
    Box (axis F) (sampleSet F S) := by
  intro x test
  apply (in_sample F).mpr
  rcases box with rfl|⟨l,r,ok⟩
  · obtain ⟨i⟩ := (inferInstance : Nonempty D)
    obtain ⟨y,hy,_⟩ := test i
    exact (Set.notMem_empty _ ((in_sample F).mp hy)).elim
  apply (ok _).mpr
  intro i
  obtain ⟨y,hy,z,hz,lo,hi⟩ := test i
  exact ⟨((ok _).mp ((in_sample F).mp hy) i).1.trans lo,hi.trans ((ok _).mp ((in_sample F).mp hz) i).2⟩

theorem restrict [Nonempty D] (ok : legal F k p q) :
    decomposition (axis F) (sampleParts F) (sampleObj F) k ∧
    (∀ a, (sampleObj F a).Nonempty) ∧ HasPQ (sampleObj F) p q := by
  refine ⟨⟨fun a => card_image_le.trans (ok.budget a),?_,?_⟩,?_,?_⟩
  · intro a T hT
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hT
    exact sampled_box F (ok.shape _ _ hs)
  · intro a x
    simp only [sampleParts,exists_mem_image,membership,in_sample,has]
  · intro a
    obtain ⟨z,h⟩ := ok.live a
    exact ⟨_,old_point _ h⟩
  intro U sz
  obtain ⟨z,hz⟩ := ok.meet U sz
  have sub : U.filter (fun a => has F a z) ⊆ U.filter (fun a => unitPoint F z ∈ sampleObj F a) := by
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,old_point _ (mem_filter.mp ha).2⟩
  refine ⟨unitPoint F z,?_⟩
  convert! hz.trans (card_le_card sub) using 2
  congr 1

end
end RealBoxes
end

section
namespace RealBoxes
open Finset PairWitness SmallWitness CutBoxes ThresholdWitness
open scoped Classical
noncomputable section

open PiecewiseHit

variable {D A I : Type} {k d s p : ℕ}

def pointCover (W : Finset (Set (Space D))) (b : ℕ) :=
  ∃ Z : Finset (Space D), Z.card ≤ b ∧ ∀ S ∈ W, ∃ z ∈ Z, z ∈ S

def obligation (W : Finset (Set (Space D))) :=
  ∀ S ∈ W, S.Nonempty ∧ closed S

def separate (Q : Finset (Set (Space D))) :=
  ∀ S ∈ Q, ∀ T ∈ Q, ∀ z ∈ S, z ∈ T → S = T

def packingLaw (D : Type) (g : ℕ → ℕ) :=
  ∀ W : Finset (Set (Space D)), obligation W → ∀ b, (∀ Q ⊆ W, separate Q → Q.card ≤ b) →
    pointCover W (g b)

def votes [Fintype I] (f : I → Space D) (w : I → ℕ) (S : Set (Space D)) :=
  ∑ i, if f i ∈ S then w i else 0

def netLaw (D : Type) (g : ℕ → ℕ) :=
  ∀ W : Finset (Set (Space D)), obligation W →
    ∀ (I : Type) (_ : Fintype I) (f : I → Space D) (w : I → ℕ), 0 < ∑ i, w i →
    ∀ b, (∀ S ∈ W, (∑ i, w i) ≤ b * votes f w S) → pointCover W (g b)

theorem packing_net (g : ℕ → ℕ) (rule : packingLaw D g) : netLaw D g := by
  intro W ok J _ f w pos b heavy
  apply rule W ok b
  intro Q sub dis
  have ctl : (∑ S ∈ Q, votes f w S) ≤ ∑ i, w i := by
    unfold votes
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    have le : (Q.filter fun S => f i ∈ S).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro S hS T hT
      exact dis S (mem_filter.mp hS).1 T (mem_filter.mp hT).1 _ (mem_filter.mp hS).2 (mem_filter.mp hT).2
    rw [← sum_filter (p:=fun S => f i ∈ S) (f:=fun _ => w i),sum_const,nsmul_eq_mul,Nat.cast_id]
    exact (Nat.mul_le_mul_right _ le).trans_eq (one_mul _)
  have need := sum_le_sum (s:=Q) (fun S hs => heavy S (sub hs))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at need
  exact Nat.le_of_mul_le_mul_right (need.trans (Nat.mul_le_mul_left b ctl)) pos

variable [Fintype A] [Fintype D] (F : Table A D)

theorem restrict_net (ok : legal F k p (d+s)) (g : ℕ → ℕ) (net : netLaw D g) :
    weak (sampleParts F) g := by
  intro W src w pos b high
  have origin (T : ↥W) : ∃ S ∈ pieces F, sampleSet F S = T.val := by
    obtain ⟨_,a,ha⟩ := src _ T.property
    obtain ⟨S,hS,eq⟩ := mem_image.mp ha
    exact ⟨S,(mem_pieces _).mpr ⟨a,hS⟩,eq⟩
  choose box inF read using origin
  let H := univ.image box
  have realOk : obligation H := by
    intro S hs
    obtain ⟨T,_,rfl⟩ := mem_image.mp hs
    obtain ⟨x,hx⟩ := (src _ T.property).1
    obtain ⟨a,ha⟩ := (mem_pieces _).mp (inF T)
    exact ⟨⟨sampled F x,(in_sample F).mp ((read T).symm ▸ hx)⟩,ok.shape _ _ ha⟩
  have high' (S) (hs : S ∈ H) : (∑ x, w x) ≤ b * votes (sampled F) w S := by
    obtain ⟨T,_,rfl⟩ := mem_image.mp hs
    have h := high T.val T.property
    rw [← read] at h
    simpa only [mass,in_sample,votes] using h
  obtain ⟨Z,sz,hit⟩ := net H realOk _ _ (sampled F) w pos b high'
  refine ⟨Z.image (unitPoint F),card_image_le.trans sz,fun S hs => ?_⟩
  let T : ↥W := ⟨S,hs⟩
  obtain ⟨z,hz,inS⟩ := hit _ (mem_image_of_mem box (mem_univ T))
  exact ⟨_,mem_image_of_mem (unitPoint F) hz,(read T).subset ((to_sample _ (inF T)).mpr inS)⟩

variable [Nonempty D]
variable (dim : Fintype.card D = d) (hk : 0 < k) (hs : 0 < s) (hp : 0 < p)
variable (ok : legal F k p (d+s))

include dim hk hs hp ok

theorem general (g : ℕ → ℕ) (net : netLaw D g) :
    ∃ n, pierce F (g n) ∧ n^s ≤ upperFactor d s * k^(d+s) * p^(d+s-1) := by
  obtain ⟨parts,live,pq⟩ := restrict F ok
  obtain ⟨n,hit,bound⟩ :=
    scale _ dim parts live pq hk hs hp g (restrict_net F ok g net)
  exact ⟨n,from_grid _ (sampled F) (fun _ _ => (membership _).mp) hit,bound⟩

theorem linear_law (c : ℕ) (rate : packingLaw D (fun n => c*n)) :
    ∃ m, pierce F m ∧ m^s ≤ c^s * upperFactor d s * k^(d+s) * p^(d+s-1) := by
  obtain ⟨n,hit,bound⟩ := general F dim hk hs hp ok _ (packing_net _ rate)
  refine ⟨c*n,hit,?_⟩
  rw [mul_pow,mul_assoc (c^s),mul_assoc (c^s)]
  exact Nat.mul_le_mul_left _ bound

end
end RealBoxes
end

section
namespace RealBoxes
open Finset PairWitness SmallWitness CutBoxes ThresholdWitness
open scoped Classical
noncomputable section

variable {D A : Type} [Fintype D] [Fintype A] (F : Table A D)
variable {d k s p q h : ℕ} (e : D)

theorem projection {S : Set (Space D)} (inF : S ∈ pieces F) (box : closed S) :
    foot (axis F) e (sampleSet F S) = sampleSet F (proj e S) := by
  ext x
  rw [foot,mem_marks,in_sample]
  constructor
  · rintro ⟨y,hy,eq⟩
    exact ⟨sampled F y,(in_sample _).mp hy,eq⟩
  rintro ⟨y,hy,eq⟩
  obtain ⟨w,hw⟩ := complete F (fun i => if i = e then unitPoint F y else x)
  refine ⟨w,(in_sample _).mpr ?_,fun i ne => by simpa [ne] using (hw i).symm⟩
  rcases box with rfl|⟨l,r,ok⟩
  · exact (Set.notMem_empty _ hy).elim
  apply (ok _).mpr
  intro i
  change l i ≤ axis F i w ∧ axis F i w ≤ r i
  rw [hw]
  by_cases ne : i = e
  · simp only [ne,↓reduceIte]
    exact (ok _).mp ((equivalent F y inF).mpr hy) e
  simp only [ne,↓reduceIte,axis,eq i ne]
  exact (ok _).mp hy i

theorem restrict_depth (ok : legal F k p q) (depth : shallow F e h) :
    projection_bound (axis F) e (sampleParts F) h := by
  intro x
  apply le_trans _ (depth (sampled F x))
  apply card_le_card_of_surjOn (sampleSet F)
  intro W hW
  obtain ⟨hit,a,T,hT,eq⟩ := mem_marks.mp hW
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hT
  rw [projection F e ((mem_pieces _).mpr ⟨a,hS⟩) (ok.shape a S hS)] at eq
  refine ⟨proj e S,(mem_faces _ _ _).mpr ⟨?_,a,S,hS,rfl⟩,eq⟩
  exact (in_sample F).mp (eq.symm ▸ hit)

theorem restricted [Nonempty D] (dim : Fintype.card D = d) (hk : 0 < k) (hs : 0 < s)
    (hp : 0 < p) (ok : legal F k p (d+s)) (depth : shallow F e h) :
    ∃ m, pierce F m ∧ m^s ≤ h^s * upperFactor d s * k^(d+s) * p^(d+s-1) := by
  obtain ⟨parts,live,pq⟩ := restrict F ok
  obtain ⟨m,hit,bound⟩ :=
    restricted_scale _ dim parts live pq hk hs hp e (restrict_depth F e ok depth)
  exact ⟨m,from_grid _ (sampled F) (fun _ _ => (membership _).mp) hit,bound⟩

end
end RealBoxes
end

section
namespace RealBoxes
open Finset PairWitness SmallWitness CutBoxes ThresholdWitness
open scoped Classical
noncomputable section

def allowed {A D : Type} [Fintype A] (F : Table A D) (mode : Option ℕ) :=
  ∀ h, mode = some h → ∃ e, shallow F e h

def exact_order (d q : ℕ) (mode : Option ℕ) :=
  ∃ c C : ℕ, 0 < c ∧ 0 < C ∧ ∀ k p : ℕ, q ≤ k → q ≤ p →
    (∀ (A : Type) (_ : Fintype A) (F : Table A (Fin d)), legal F k p q → allowed F mode →
      ∃ m, pierce F m ∧ m^(q-d) ≤ C * k^q * p^(q-1)) ∧
    (∃ (A : Type) (_ : Fintype A) (F : Table A (Fin d)),
      p ≤ Fintype.card A ∧ legal F k p q ∧ allowed F mode ∧
      ∀ n, pierce F n → k^q * p^(q-1) ≤ c * n^(q-d))

variable {d q h : ℕ}

theorem exact_projected (hd : 0 < d) (hq : d < q) (hh : q ≤ h) :
    exact_order d q (some h) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq.le
  have hs : 0 < s := by omega
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  refine ⟨lowerFactor d s,h^s*upperFactor d s,?_,?_,?_⟩
  · unfold lowerFactor; positivity
  · have hp : 0 < h := by omega
    unfold upperFactor baseFactor; positivity
  intro k p hk hp
  rw [Nat.add_sub_cancel_left]
  constructor
  · intro A _ F ok permit
    obtain ⟨e,depth⟩ := permit h rfl
    exact restricted F e (Fintype.card_fin d) (by omega) hs (by omega) ok depth
  obtain ⟨A,fa,F,e,many,ok,depth,cost⟩ := lower hd hs hk hp
  refine ⟨A,fa,F,many,ok,?_,cost⟩
  intro t eq
  cases eq
  exact ⟨e,fun x => (depth x).trans hh⟩

theorem exact_if_linear (hd : 0 < d) (hq : d < q)
    (law : ∃ c : ℕ, 0 < c ∧ packingLaw (Fin d) (fun n => c*n)) :
    exact_order d q none := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq.le
  obtain ⟨c,hc,rule⟩ := law
  have hs : 0 < s := by omega
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  refine ⟨lowerFactor d s,c^s*upperFactor d s,?_,?_,?_⟩
  · unfold lowerFactor; positivity
  · unfold upperFactor baseFactor; positivity
  intro k p hk hp
  rw [Nat.add_sub_cancel_left]
  constructor
  · intro A _ F ok _
    exact linear_law F (Fintype.card_fin d) (by omega) hs (by omega) ok c rule
  obtain ⟨A,fa,F,_,many,ok,_,cost⟩ := lower hd hs hk hp
  exact ⟨A,fa,F,many,ok,by simp [allowed],cost⟩

theorem plane (hq : 2 < q)
    (rectangles : ∃ c : ℕ, 0 < c ∧ packingLaw (Fin 2) (fun n => c*n)) :
    exact_order 2 q none := exact_if_linear (by decide) hq rectangles

end
end RealBoxes
end

section
namespace RealBoxes
open Finset PairWitness SmallWitness CutBoxes ThresholdWitness
open scoped Classical
noncomputable section

abbrev XY := ℝ × ℝ
abbrev Rect := XY × XY

def xy (z : Space (Fin 2)) : XY := (z 0,z 1)
def point (p : XY) : Space (Fin 2) := fun i => if i = 0 then p.1 else p.2
def region (R : Rect) : Set (Space (Fin 2)) := {z | xy z ∈ Set.Icc R.1 R.2}

lemma from_pair (p : XY) : xy (point p) = p := by simp [xy,point]

lemma as_rect {S : Set (Space (Fin 2))} (non : S.Nonempty) (box : closed S) :
    ∃ R : Rect, R.1 ≤ R.2 ∧ region R = S := by
  obtain ⟨z,hz⟩ := non
  rcases box with rfl|⟨l,r,ok⟩
  · exact (Set.notMem_empty _ hz).elim
  have le (i) := ((ok z).mp hz i).1.trans ((ok z).mp hz i).2
  refine ⟨(xy l,xy r),⟨le 0,le 1⟩,?_⟩
  ext x
  rw [ok]
  change ((l 0 ≤ x 0 ∧ l 1 ≤ x 1) ∧ (x 0 ≤ r 0 ∧ x 1 ≤ r 1)) ↔ _
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩ i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact ⟨a,c⟩
    exact ⟨b,d⟩
  exact fun h => ⟨⟨(h 0).1,(h 1).1⟩,(h 0).2,(h 1).2⟩

def apart (Q : Finset Rect) :=
  ∀ R ∈ Q, ∀ T ∈ Q, R ≠ T → Disjoint (Set.Icc R.1 R.2) (Set.Icc T.1 T.2)

def rectangleLaw (c : ℕ) :=
  ∀ b : ℕ, ∀ F : Finset Rect, (∀ R ∈ F, R.1 ≤ R.2) →
    (∀ Q ⊆ F, apart Q → Q.card ≤ b) →
    ∃ N : Finset XY, N.card ≤ c*b ∧ ∀ R ∈ F, ∃ y ∈ N, y ∈ Set.Icc R.1 R.2

lemma apart_image {Q : Finset Rect} (valid : ∀ R ∈ Q, R.1 ≤ R.2) (dis : apart Q) :
    (Q.image region).card = Q.card ∧ separate (Q.image region) := by
  constructor
  · apply card_image_of_injOn
    intro R hR T hT eq
    by_contra ne
    have live : point R.1 ∈ region R := by
      change xy (point R.1) ∈ Set.Icc R.1 R.2
      rw [from_pair]
      exact ⟨le_rfl,valid R hR⟩
    exact Set.disjoint_left.mp (dis R hR T hT ne) live ((congrArg (point R.1 ∈ ·) eq).mp live)
  intro A hA B hB z hz hy
  obtain ⟨R,hR,rfl⟩ := mem_image.mp hA
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hB
  exact congrArg region (by by_contra ne; exact Set.disjoint_left.mp (dis R hR T hT ne) hz hy)

theorem translate {c : ℕ} (law : rectangleLaw c) :
    packingLaw (Fin 2) (fun n => c*n) := by
  intro W ok b bound
  choose rect valid eq using fun S : ↥W => as_rect (ok _ S.property).1 (ok _ S.property).2
  let F := univ.image rect
  have source (R) (hr : R ∈ F) : R.1 ≤ R.2 ∧ region R ∈ W := by
    obtain ⟨S,_,rfl⟩ := mem_image.mp hr
    exact ⟨valid S,(eq S).symm ▸ S.property⟩
  have limit : ∀ Q ⊆ F, apart Q → Q.card ≤ b := by
    intro Q sub dis
    obtain ⟨sz,sep⟩ := apart_image (fun R hR => (source R (sub hR)).1) dis
    rw [← sz]
    apply bound _ _ sep
    intro S hs
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hs
    exact (source R (sub hR)).2
  obtain ⟨N,sz,all⟩ := law b F (fun R hR => (source R hR).1) limit
  refine ⟨N.image point,card_image_le.trans sz,fun S hS => ?_⟩
  let T : ↥W := ⟨S,hS⟩
  obtain ⟨y,hy,hit⟩ := all (rect T) (mem_image_of_mem _ (mem_univ T))
  refine ⟨_,mem_image_of_mem point hy,?_⟩
  change point y ∈ T.val
  rw [← eq]
  change xy (point y) ∈ Set.Icc _ _
  rwa [from_pair]

end
end RealBoxes
end

section
namespace RealBoxes
open Finset PairWitness SmallWitness CutBoxes ThresholdWitness
open scoped Classical
noncomputable section

theorem station_rectangles : rectangleLaw 1452960 :=
  G76.fine_pierce
    (G76.control_of_core (G76.grid_to_core (G76.portions_to_grid G76.portion_estimate)))

theorem packing_rectangles : packingLaw (Fin 2) (fun n => 1452960*n) :=
  translate station_rectangles

theorem plane_order {q : ℕ} (hq : 2 < q) : exact_order 2 q none :=
  plane hq ⟨1452960,by decide,packing_rectangles⟩

theorem three :
    ∃ c C : ℕ, 0 < c ∧ 0 < C ∧ ∀ k p : ℕ, 3 ≤ k → 3 ≤ p →
      (∀ (A : Type) (_ : Fintype A) (F : Table A (Fin 2)), legal F k p 3 →
        ∃ m, pierce F m ∧ m ≤ C * k^3 * p^2) ∧
      (∃ (A : Type) (_ : Fintype A) (F : Table A (Fin 2)), p ≤ Fintype.card A ∧
        legal F k p 3 ∧ ∀ n, pierce F n → k^3 * p^2 ≤ c * n) := by
  obtain ⟨c,C,hc,hC,both⟩ := plane_order (q:=3) (by decide)
  refine ⟨c,C,hc,hC,fun k p hk hp => ?_⟩
  obtain ⟨hi,lo⟩ := both k p hk hp
  obtain ⟨A,fA,F,many,ok,_,low⟩ := lo
  refine ⟨fun I f G good => ?_,A,fA,F,many,ok,?_⟩
  · simpa only [show 3-2=1 by decide,show 3-1=2 by decide,pow_one]
      using hi I f G good (by simp [allowed])
  simpa only [show 3-2=1 by decide,show 3-1=2 by decide,pow_one] using low

end
end RealBoxes
end

set_option maxHeartbeats 4000000 in
theorem Conjectures.ArxivProblems.PlanarRectangleUnionPiercing :
  (by
  classical
  exact ∀ q : ℕ, 2 < q →
    let d := 2
    let X := Fin d → ℝ
    let box := fun S : Set X => S = ∅ ∨ ∃ l r : X, ∀ z, z ∈ S ↔ ∀ i, l i ≤ z i ∧ z i ≤ r i
    let T := fun A : Type => A → Finset (Set X)
    let has := fun (A : Type) (F : T A) (a : A) (z : X) => ∃ S ∈ F a, z ∈ S
    let count := fun (A : Type) (U : Finset A) (P : A → Prop) => (U.filter P).card
    let legal := fun (A : Type) (F : T A) (k p : ℕ) =>
      (∀ a, (F a).card ≤ k) ∧ (∀ a, ∀ S ∈ F a, box S) ∧ (∀ a, ∃ z, has A F a z) ∧
      ∀ U : Finset A, U.card = p → ∃ z, q ≤ count A U (fun a => has A F a z)
    let pierce := fun (A : Type) (F : T A) (m : ℕ) =>
      ∃ Z : Finset X, Z.card ≤ m ∧ ∀ a, ∃ z ∈ Z, has A F a z
    ∃ c C : ℕ, 0 < c ∧ 0 < C ∧ ∀ k p : ℕ, q ≤ k → q ≤ p →
      (∀ (A : Type) [Fintype A] (F : T A), legal A F k p →
        ∃ m, pierce A F m ∧ m^(q-d) ≤ C * k^q * p^(q-1)) ∧
      (∃ (A : Type) (_ : Fintype A) (F : T A), p ≤ Fintype.card A ∧ legal A F k p ∧
        ∀ n, pierce A F n → k^q * p^(q-1) ≤ c * n^(q-d))) := by
  classical
  intro q hq d X box T has count legal pierce
  have eq : ∀ (A : Type) (F : T A) k p, legal A F k p ↔ RealBoxes.legal F k p q := by
    intro A F k p
    constructor
    · rintro ⟨sz,sh,live,meet⟩
      exact ⟨sz,sh,live,meet⟩
    · intro u
      exact ⟨u.budget,u.shape,u.live,u.meet⟩
  obtain ⟨c,C,hc,hC,both⟩ := RealBoxes.plane_order hq
  refine ⟨c,C,hc,hC,?_⟩
  intro k p hk hp
  obtain ⟨hi,A,fin,F,large,good,_,lo⟩ := both k p hk hp
  constructor
  · intro I fi G gl
    exact hi I fi G ((eq _ _ _ _).mp gl) (by simp [RealBoxes.allowed])
  · exact ⟨A,fin,F,large,(eq _ _ _ _).mpr good,lo⟩
