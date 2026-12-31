import Mathlib
import Conjectures.SampleCompression.LocalTraceThreshold.Selection
import Conjectures.SampleCompression.LocalTraceThreshold.Decoder

namespace PairMarks

open Finset
open scoped Classical

variable {X I : Type} {Y : I → Type}

def augment (H : Set (X → Bool)) (c : X → Bool) : Set (X → Bool) :=
  {g | g ∈ H ∨ g = c ∨ ∃ x, g = fun y => if y = x then !c y else c y}

def GoodAt (H : Set (X → Bool)) (c : X → Bool) : Prop :=
  DimensionTwo (augment H c)

def NoFive (H : Set (X → Bool)) : Prop :=
  ∀ a b d e f, Four H a b d e → Adj H f a → Adj H f b → Adj H f d → ¬ Adj H f e

def bouquetCenter (c : ∀ i, Y i → Bool) (x : Sigma Y) : Bool := c x.1 x.2

/-- Vary just block i, with all other blocks at their centers. -/
noncomputable def bouquetRow (c : ∀ i, Y i → Bool) (i : I) (f : Y i → Bool)
    (x : Sigma Y) : Bool :=
  if h : x.1 = i then f (cast (congrArg Y h) x.2) else bouquetCenter c x

/-- Include the center even for an empty index type or a subfamily missing it. -/
def bouquet (H : ∀ i, Set (Y i → Bool)) (c : ∀ i, Y i → Bool) : Set (Sigma Y → Bool) :=
  {g | g = bouquetCenter c ∨ ∃ i, ∃ f ∈ H i, g = bouquetRow c i f}

variable {H K : ∀ i, Set (Y i → Bool)} {c : ∀ i, Y i → Bool}

theorem bouquet_center_mem : bouquetCenter c ∈ bouquet H c := Or.inl rfl

theorem bouquet_mono (c : ∀ i, Y i → Bool) (sub : ∀ i, H i ⊆ K i) :
    bouquet H c ⊆ bouquet K c := by
  rintro g (rfl | ⟨i,f,hf,rfl⟩)
  · exact bouquet_center_mem
  · exact Or.inr ⟨i,f,sub i hf,rfl⟩

theorem bouquet_union :
    bouquet (fun i => H i ∪ K i) c = bouquet H c ∪ bouquet K c := by
  apply Set.Subset.antisymm
  · rintro g (rfl | ⟨i,f,hf,rfl⟩)
    · exact Or.inl bouquet_center_mem
    · rcases hf with h | h
      · exact Or.inl (Or.inr ⟨i,f,h,rfl⟩)
      · exact Or.inr (Or.inr ⟨i,f,h,rfl⟩)
  · exact Set.union_subset (bouquet_mono c fun _ => Set.subset_union_left)
      (bouquet_mono c fun _ => Set.subset_union_right)

theorem bouquet_restrict (hc : ∀ i, c i ∈ H i) {g : Sigma Y → Bool}
    (hg : g ∈ bouquet H c) (i : I) : g ∘ Sigma.mk i ∈ H i := by
  rcases hg with rfl | ⟨j,f,hf,rfl⟩
  · exact hc i
  · by_cases h : i = j
    · subst j
      simpa [Function.comp_def, bouquetRow] using hf
    · simpa [Function.comp_def, bouquetRow, h, bouquetCenter] using hc i

theorem bouquet_project (hc : ∀ i, c i ∈ H i) (i : I) :
    (fun g : Sigma Y → Bool => g ∘ Sigma.mk i) '' bouquet H c = H i := by
  ext f
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact bouquet_restrict hc hg i
  · intro hf
    exact ⟨bouquetRow c i f, Or.inr ⟨i,f,hf,rfl⟩, by funext x; simp [bouquetRow]⟩

theorem bouquet_sample (c : ∀ i, Y i → Bool) (i : I) {S : Finset (Y i × Bool)}
    (fits : ∃ g ∈ H i, ∀ x b, (x,b) ∈ S → g x = b) :
    ∃ h ∈ bouquet H c, ∀ z b,
      (z,b) ∈ S.image (fun p => (Sigma.mk i p.1,p.2)) → h z = b := by
  obtain ⟨g,hg,agree⟩ := fits
  refine ⟨bouquetRow c i g, Or.inr ⟨i,g,hg,rfl⟩, ?_⟩
  intro z b hz
  obtain ⟨⟨x,a⟩,hx,eq⟩ := mem_image.mp hz
  cases eq
  simpa [bouquetRow] using agree x a hx

/-- All deviations of a single row have the same block index. -/
theorem bouquet_block {g : Sigma Y → Bool} (hg : g ∈ bouquet H c) {x y : Sigma Y}
    (hx : g x ≠ bouquetCenter c x) (hy : g y ≠ bouquetCenter c y) : x.1 = y.1 := by
  rcases hg with rfl | ⟨i,f,_,rfl⟩
  · exact (hx rfl).elim
  · have active (z : Sigma Y) (hz : bouquetRow c i f z ≠ bouquetCenter c z) : z.1 = i := by
      by_contra h
      exact hz (by simp [bouquetRow,h])
    exact (active x hx).trans (active y hy).symm

private theorem bouquet_sites (i : I) (U : Finset (Sigma Y)) (same : ∀ x ∈ U, x.1 = i) :
    ∃ T : Finset (Y i), U = T.image (Sigma.mk i : Y i → Sigma Y) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert x U _ ih =>
    obtain ⟨j,a⟩ := x
    have h : j = i := same ⟨j,a⟩ (by simp)
    subst j
    obtain ⟨T,hT⟩ := ih (fun x hx => same x (by simp [hx]))
    exact ⟨insert a T, by rw [image_insert,hT]⟩

/-- Realize the complement of the center on a shattered set. This puts the
entire set in one block, where the local dimension bound applies. -/
theorem bouquet_dimension (hc : ∀ i, c i ∈ H i) (dim : ∀ i, DimensionTwo (H i)) :
    DimensionTwo (bouquet H c) := by
  intro U sh
  rcases U.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  obtain ⟨g,hg,flip⟩ := sh (fun y => !(bouquetCenter c y))
  have active (y) (hy : y ∈ U) : g y ≠ bouquetCenter c y := by
    rw [flip y hy]
    cases bouquetCenter c y <;> decide
  obtain ⟨T,rfl⟩ := bouquet_sites x.1 U
    (fun y hy => bouquet_block hg (active y hy) (active x hx))
  refine card_image_le.trans (dim x.1 T ?_)
  intro f
  obtain ⟨k,hk,fit⟩ := sh (bouquetRow c x.1 f)
  refine ⟨_,bouquet_restrict hc hk x.1,?_⟩
  intro y hy
  simpa [bouquetRow] using fit ⟨x.1,y⟩ (mem_image_of_mem _ hy)

/-- A global flip is the lift of the corresponding local flip. The original
classes need not contain the centers, since augmentation supplies them. -/
theorem bouquet_good (good : ∀ i, GoodAt (H i) (c i)) :
    GoodAt (bouquet H c) (bouquetCenter c) := by
  let K := fun i => augment (H i) (c i)
  have sub : augment (bouquet H c) (bouquetCenter c) ⊆ bouquet K c := by
    rintro g (hg | rfl | ⟨⟨i,x⟩,rfl⟩)
    · exact bouquet_mono (H := H) (K := K) c (fun _ _ h => Or.inl h) hg
    · exact bouquet_center_mem
    · refine Or.inr ⟨i,_,Or.inr (Or.inr ⟨x,rfl⟩),?_⟩
      funext ⟨j,y⟩
      by_cases h : j = i
      · subst j
        simp [bouquetRow,bouquetCenter]
      · have ne : (⟨j,y⟩ : Sigma Y) ≠ ⟨i,x⟩ := fun e => h (congrArg Sigma.fst e)
        simp [bouquetRow,h,ne]
  intro U sh
  apply bouquet_dimension (H := K) (c := c) (fun _ => Or.inr (Or.inl rfl)) good U
  intro f
  obtain ⟨g,hg,fit⟩ := sh f
  exact ⟨g,sub hg,fit⟩

theorem bouquet_adj_block {x y : Sigma Y} (adj : Adj (bouquet H c) x y) : x.1 = y.1 := by
  obtain ⟨g,hg,hx,hy⟩ := adj (!(bouquetCenter c x)) (!(bouquetCenter c y))
  exact bouquet_block hg (by rw [hx]; cases bouquetCenter c x <;> decide)
    (by rw [hy]; cases bouquetCenter c y <;> decide)

theorem bouquet_adj_iff (hc : ∀ i, c i ∈ H i) (i : I) (x y : Y i) :
    Adj (bouquet H c) ⟨i,x⟩ ⟨i,y⟩ ↔ Adj (H i) x y := by
  constructor
  · intro h a b
    obtain ⟨g,hg,hx,hy⟩ := h a b
    exact ⟨_,bouquet_restrict hc hg i,hx,hy⟩
  · intro h a b
    obtain ⟨f,hf,hx,hy⟩ := h a b
    exact ⟨bouquetRow c i f, Or.inr ⟨i,f,hf,rfl⟩,
      by simpa [bouquetRow] using hx, by simpa [bouquetRow] using hy⟩

theorem bouquet_noFive (hc : ∀ i, c i ∈ H i) (sparse : ∀ i, NoFive (H i)) :
    NoFive (bouquet H c) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ ⟨l,d⟩ ⟨m,e⟩ ⟨i,f⟩ four fa fb fd fe
  have hj : i = j := bouquet_adj_block fa
  have hk : i = k := bouquet_adj_block fb
  have hl : i = l := bouquet_adj_block fd
  have hm : i = m := bouquet_adj_block fe
  subst j k l m
  obtain ⟨ab,ad,bd,ea,eb,ed⟩ := four
  have down {x y : Y i} := (bouquet_adj_iff hc i x y).mp
  exact sparse i a b d e f ⟨down ab,down ad,down bd,down ea,down eb,down ed⟩
    (down fa) (down fb) (down fd) (down fe)

end PairMarks

namespace PairMarks

def fiveWord (n : ℕ) (i : Fin 5) : Bool := n.testBit i.val

def fiveClass (rows : List ℕ) : Set (Fin 5 → Bool) :=
  {f | ∃ n ∈ rows, fiveWord n = f}

private def fiveTriples : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4), (0,3,4),
   (1,2,3), (1,2,4), (1,3,4), (2,3,4)]

private def fivePairs : List (Fin 5 × Fin 5) :=
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]

private def fiveMisses (rows : List ℕ) (i j k : Fin 5) (a b c : Bool) : Bool :=
  rows.all fun n => !(fiveWord n i == a && fiveWord n j == b && fiveWord n k == c)

private def fiveSafe (rows : List ℕ) (root : ℕ) (i j k : Fin 5) : Bool :=
  let a := fiveWord root i
  let b := fiveWord root j
  let c := fiveWord root k
  fiveMisses rows i j k (!a) (!b) (!c) ||
    fiveMisses rows i j k (!a) (!b) c ||
    fiveMisses rows i j k (!a) b (!c) ||
    fiveMisses rows i j k a (!b) (!c)

private def fiveMissingPair (rows : List ℕ) (i j : Fin 5) : Bool :=
  let gap := fun a b => rows.all fun n => !(fiveWord n i == a && fiveWord n j == b)
  gap false false || gap false true || gap true false || gap true true

/-- The radius-one ball leaves four patterns to check per triple.
One unshattered pair suffices to rule out a five-clique. -/
def fiveCheck (rows : List ℕ) (root : ℕ) : Bool :=
  (rows.any fun n => n == root) &&
    (fiveTriples.all fun t => fiveSafe rows root t.1 t.2.1 t.2.2) &&
    (fivePairs.any fun p => fiveMissingPair rows p.1 p.2)

private theorem fiveTriples_mem :
    ∀ i j k : Fin 5, i < j → j < k → (i,j,k) ∈ fiveTriples := by decide

private theorem fivePairs_ne : ∀ p ∈ fivePairs, p.1 ≠ p.2 := by decide

private theorem two_changes {H : Set (Fin 5 → Bool)} {g r : Fin 5 → Bool}
    (hg : g ∈ augment H r) {i j : Fin 5} (ne : i ≠ j)
    (hi : g i ≠ r i) (hj : g j ≠ r j) : g ∈ H := by
  rcases hg with h | rfl | ⟨x,rfl⟩
  · exact h
  · exact (hi rfl).elim
  have ix : i = x := by by_contra h; simp [h] at hi
  have jx : j = x := by by_contra h; simp [h] at hj
  exact (ne (ix.trans jx.symm)).elim

private theorem fiveSafe_sound {rows : List ℕ} {root : ℕ} {i j k : Fin 5}
    (ij : i < j) (jk : j < k) (test : fiveSafe rows root i j k = true)
    {S : Finset (Fin 5)} (si : i ∈ S) (sj : j ∈ S) (sk : k ∈ S)
    (sh : ∀ f : Fin 5 → Bool, ∃ g ∈ augment (fiveClass rows) (fiveWord root),
      ∀ x ∈ S, g x = f x) : False := by
  have hit (a b c : Bool) (gap : fiveMisses rows i j k a b c = true)
      (high : (a ≠ fiveWord root i ∧ b ≠ fiveWord root j) ∨
        (a ≠ fiveWord root i ∧ c ≠ fiveWord root k) ∨
        (b ≠ fiveWord root j ∧ c ≠ fiveWord root k)) : False := by
    obtain ⟨g,hg,fit⟩ := sh (fun x => if x = i then a else if x = j then b else c)
    have gi : g i = a := by simpa using fit i si
    have gj : g j = b := by simpa [ij.ne'] using fit j sj
    have gk : g k = c := by simpa [(ij.trans jk).ne', jk.ne'] using fit k sk
    have member : g ∈ fiveClass rows := by
      rw [← gi, ← gj, ← gk] at high
      rcases high with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
      · exact two_changes hg ij.ne p q
      · exact two_changes hg (ij.trans jk).ne p q
      · exact two_changes hg jk.ne p q
    obtain ⟨n,hn,rfl⟩ := member
    have bad := List.all_eq_true.mp gap n hn
    simp [gi, gj, gk] at bad
  simp only [fiveSafe, Bool.or_eq_true] at test
  rcases test with ((h | h) | h) | h <;> exact hit _ _ _ h (by simp)

private theorem fiveGood {rows : List ℕ} {root : ℕ}
    (h : (fiveTriples.all fun t => fiveSafe rows root t.1 t.2.1 t.2.2) = true) :
    GoodAt (fiveClass rows) (fiveWord root) := by
  intro S sh
  by_contra! large
  have size : 3 ≤ S.card := large
  let e := S.orderEmbOfCardLe size
  have ij : e 0 < e 1 := e.strictMono (by decide)
  have jk : e 1 < e 2 := e.strictMono (by decide)
  have test := List.all_eq_true.mp h _ (fiveTriples_mem _ _ _ ij jk)
  exact fiveSafe_sound ij jk test (S.orderEmbOfCardLe_mem size 0)
    (S.orderEmbOfCardLe_mem size 1) (S.orderEmbOfCardLe_mem size 2) sh

private theorem fiveMissingPair_sound {rows : List ℕ} {i j : Fin 5}
    (test : fiveMissingPair rows i j = true) : ¬ Adj (fiveClass rows) i j := by
  intro adj
  have hit (a b : Bool)
      (gap : (rows.all fun n => !(fiveWord n i == a && fiveWord n j == b)) = true) : False := by
    obtain ⟨_,⟨n,hn,rfl⟩,hi,hj⟩ := adj a b
    have bad := List.all_eq_true.mp gap n hn
    simp [hi, hj] at bad
  simp only [fiveMissingPair, Bool.or_eq_true] at test
  rcases test with ((h | h) | h) | h <;> exact hit _ _ h

private theorem fiveSparse {H : Set (Fin 5 → Bool)} {i j : Fin 5}
    (ij : i ≠ j) (gap : ¬ Adj H i j) : NoFive H := by
  rintro a b d e f ⟨ab,ad,bd,ea,eb,ed⟩ fa fb fd fe
  have ne {x y : Fin 5} (h : Adj H x y) : x ≠ y := by
    obtain ⟨g,_,hx,hy⟩ := h true false
    intro eq
    simp [eq, hy] at hx
  let : Std.Symm (Adj H) := by
    constructor
    intro x y h p q
    obtain ⟨g,hg,hy,hx⟩ := h q p
    exact ⟨g,hg,hx,hy⟩
  let T : Finset (Fin 5) := {f,e,a,b,d}
  have full : T = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [T, ne fe, ne fa, ne fb, ne fd, ne ea, ne eb, ne ed, ne ab, ne ad, ne bd]
  have all : (↑T : Set (Fin 5)).Pairwise (Adj H) := by
    simp [T, Set.pairwise_insert_of_symm, fe, fa, fb, fd, ea, eb, ed, ab, ad, bd]
  exact gap (all (by simp [full]) (by simp [full]) ij)

theorem fiveCheck_sound {rows : List ℕ} {root : ℕ} (h : fiveCheck rows root = true) :
    fiveWord root ∈ fiveClass rows ∧ GoodAt (fiveClass rows) (fiveWord root) ∧
      NoFive (fiveClass rows) := by
  simp only [fiveCheck, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨n,hn,eq⟩,good⟩,p,hp,gap⟩ := h
  exact ⟨⟨n,hn,congrArg fiveWord (eq_of_beq eq)⟩, fiveGood good,
    fiveSparse (fivePairs_ne p hp) (fiveMissingPair_sound gap)⟩

end PairMarks

namespace PairMarks

open Finset
open scoped Classical

def FitsOffFive {X : Type} (d : TraceRule) (H : Set (X → Bool)) : Prop :=
  ∀ h ∈ H, ∀ S : Finset X, S.card = 5 →
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∀ k ∈ S, k ≠ i → k ≠ j →
      d (h i) (h j) (Views H i j k) = h k

variable {I : Type} {Y : I → Type} {H : ∀ i, Set (Y i → Bool)} {c : ∀ i, Y i → Bool}

/-- Projection preserves each three-column trace, so the same rule must work
on every block when the entire sample lies in that block. -/
theorem bouquet_fitsFive {d : TraceRule} (hc : ∀ i, c i ∈ H i) (works : FitsOffFive d (bouquet H c))
    (i : I) : FitsOffFive d (H i) := by
  let e : Y i → Sigma Y := Sigma.mk i
  have inj : Function.Injective e := by
    intro x y h
    simpa [e] using h
  have proj : (fun g : Sigma Y → Bool => g ∘ e) '' bouquet H c = H i := bouquet_project hc i
  have view (x y z : Y i) :
      Views (H i) x y z = Views (bouquet H c) (e x) (e y) (e z) := by
    rw [← proj]
    apply Set.ext
    intro t
    constructor
    · rintro ⟨_,⟨g,hg,rfl⟩,eq⟩
      exact ⟨g,hg,eq⟩
    · rintro ⟨g,hg,eq⟩
      exact ⟨g ∘ e,⟨g,hg,rfl⟩,eq⟩
  intro h hh S size
  rw [← proj] at hh
  obtain ⟨g,hg,rfl⟩ := hh
  obtain ⟨a,ha,b,hb,ne,agree⟩ := works g hg (S.image e) (by rwa [card_image_of_injective _ inj])
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  refine ⟨x,hx,y,hy,fun eq => ne (congrArg e eq),?_⟩
  intro z hz zx zy
  rw [view]
  exact agree (e z) (mem_image_of_mem _ hz) (fun h => zx (inj h)) (fun h => zy (inj h))

end PairMarks
