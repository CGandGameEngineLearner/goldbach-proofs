import Mathlib
import Conjectures.Vizing.TwelveVertexRankFourAllPartners
import Conjectures.Vizing.ThirteenVertexFourAllPartners
import Conjectures.Vizing.DiameterTwoDominationFourOrderFloor
import Conjectures.Vizing.TargetDominationFourTwoCenterCore

/- Order bound from sections 2 and 3 of the preprint linked by the desk
   (aiXiv:2612.06628). The two small-order conclusions also use the four
   previously verified Vizing modules imported above. -/
open Finset
noncomputable section
namespace VizOrder
open scoped Classical
variable {V W : Type}
def cover (K : SimpleGraph V) (S : Finset V) (x : V) := ∃ u ∈ S, u = x ∨ K.Adj u x
def cov (K : SimpleGraph V) (S T : Finset V) := ∀ v ∈ T, cover K S v
def minD (K : SimpleGraph V) (T : Finset V) (k : ℕ) :=
  IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ cov K S T} k
def support [Fintype V] (D : Finset (V × W)) (y : W) : Finset V := univ.filter fun x => (x,y) ∈ D
def Perm [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)) (P : W → Finset V) :=
  (∀ y, P y ⊆ support D y) ∧ ∀ x y, cover G (P y) x ∨ ∃ z, (x,z) ∈ D ∧ (z = y ∨ H.Adj z y)
def MainBound : Prop :=
    (∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
        (g h : ℕ) (D : Finset (V × W)),
      4 ≤ g → 4 ≤ h → minD G Finset.univ g → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ →
      min (g * h) (min (Fintype.card V) (Fintype.card W) + 3) ≤ D.card)
def SmallBound : Prop :=
    (∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
        (h : ℕ) (D : Finset (V × W)),
      Fintype.card V ≤ 13 → minD G Finset.univ 4 → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ → 4 * h ≤ D.card)
def BothBound : Prop :=
    (∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
        (g h : ℕ) (D : Finset (V × W)),
      4 ≤ g → 4 ≤ h → minD G Finset.univ g → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ → 16 ≤ D.card)
end VizOrder
end

open Finset
namespace VizOrder
open scoped Classical

lemma support_sum {V W : Type} [Fintype V] [Fintype W] (D : Finset (V × W)) :
    ∑ y : W, (support D y).card = D.card := by
  calc
    _ = ∑ p : V × W, if p ∈ D then 1 else (0 : ℕ) := by
      rw [Fintype.sum_prod_type_right]
      apply sum_congr rfl
      intro y _
      simp [support,sum_boole]
    _ = _ := by simp

end VizOrder

open Finset
noncomputable section
namespace VizOrder
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {P : W → Finset V}
  {A C : Finset V} {g : ℕ} {f : V → V}

private def whole (G : SimpleGraph V) (A : Finset V) (f : V → V) (i : V) (U : Finset V) :=
  ∀ z ∈ A, f z = i → cover G U z

private structure Allowed (G : SimpleGraph V) (P : W → Finset V) (A C : Finset V)
    (f : V → V) : Prop where
  label : ∀ x ∈ A, f x ∈ C
  centers : ∃ b : V → V, ∀ x ∈ A, b (f x) = x ∨ G.Adj (b (f x)) x
  guard : ∀ y, 2 ≤ (P y).card → ∀ x ∈ A, x ∈ P y → ∀ z ∈ A, f z = f x → cover G (P y) z

/-- Replacing the centers of any fully covered classes costs at least one
vertex per such class, by optimality of the original center set. -/
private lemma replaceCenters (ha : Allowed G P A C f) (hg : minD G A g)
    (sz : C.card = g) {T U : Finset V} (tc : T ⊆ C)
    (all : ∀ i ∈ T, whole G A f i U) : T.card ≤ U.card := by
  obtain ⟨b,hb⟩ := ha.centers
  let R := (C \ T).image b ∪ U
  have full : cov G R A := by
    intro x hx
    by_cases m : f x ∈ T
    · obtain ⟨u,hu,hux⟩ := all _ m x hx rfl
      exact ⟨u,mem_union_right _ hu,hux⟩
    exact ⟨b (f x),mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨ha.label x hx,m⟩)),
      hb x hx⟩
  have low : g ≤ R.card := hg.2 ⟨R,rfl,full⟩
  have high : R.card ≤ (C \ T).card + U.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have add := card_sdiff_add_card_eq_card tc
  omega

private def selfs (G : SimpleGraph V) (A : Finset V) (f : V → V) :=
  A.filter fun x => whole G A f (f x) {x}

private def StableLabels (G : SimpleGraph V) (A C : Finset V) (f : V → V) :=
  ∀ x ∈ A, ∀ i ∈ C, whole G A f i {x} → f x = i

private lemma oneCover {x z : V} (h : cover G {x} z) : x = z ∨ G.Adj x z := by
  obtain ⟨y,hy,m⟩ := h
  rwa [← mem_singleton.mp hy]

/-- Move x into the class it covers. The old centers can be kept except
that x now covers the entire receiving class. -/
private lemma stableLabelsExist [Fintype V] (ha : Allowed G P A C f)
    (hg : minD G A g) (sz : C.card = g) :
    ∃ f' : V → V, Allowed G P A C f' ∧ StableLabels G A C f' := by
  let pool := univ.filter (Allowed G P A C)
  have fp : f ∈ pool := mem_filter.mpr ⟨mem_univ _,ha⟩
  obtain ⟨r,rp,best⟩ := exists_max_image pool (fun r => (selfs G A r).card) ⟨f,fp⟩
  have ar : Allowed G P A C r := (mem_filter.mp rp).2
  refine ⟨r,ar,?_⟩
  intro x xa i ic all
  by_contra ne
  have nx : x ∉ selfs G A r := by
    intro m
    have both : ({r x,i} : Finset V) ⊆ C :=
      insert_subset_iff.mpr ⟨ar.label x xa,singleton_subset_iff.mpr ic⟩
    have b := replaceCenters ar hg sz both (U:={x}) (by
      intro j hj
      rcases mem_insert.mp hj with h|h
      · rw [h];exact (mem_filter.mp m).2
      rw [mem_singleton.mp h];exact all)
    simp [ne] at b
  let s : V → V := fun z => if z = x then i else r z
  have sx : s x = i := by simp [s]
  have same {z : V} (nz : z ≠ x) : s z = r z := by simp [s,nz]
  have reach : whole G A s i {x} := by
    intro z za zi
    by_cases zx : z = x
    · exact ⟨x,mem_singleton_self _,.inl zx.symm⟩
    exact all z za ((same zx).symm.trans zi)
  have ok : Allowed G P A C s := by
    refine ⟨?_,?_,?_⟩
    · intro z za
      by_cases zx : z = x
      · rw [zx,sx];exact ic
      rw [same zx]
      exact ar.label z za
    · obtain ⟨b,hb⟩ := ar.centers
      refine ⟨fun j => if j = i then x else b j,?_⟩
      intro z za
      by_cases zi : s z = i
      · simp only [ite_eq_left zi];exact oneCover (reach z za zi)
      have zx : z ≠ x := fun e => zi (e ▸ sx)
      simp only [ite_eq_right zi]
      rw [same zx]
      exact hb z za
    · intro y big u ua uy z za zu
      by_cases ux : u = x
      · rw [ux,sx] at zu
        exact ⟨u,uy,by rw [ux];exact oneCover (reach z za zu)⟩
      by_cases zx : z = x
      · have ui : s u = i := zu.symm.trans ((congrArg s zx).trans sx)
        have h := oneCover (reach u ua ui)
        rw [zx]
        exact ⟨u,uy,h.imp Eq.symm SimpleGraph.Adj.symm⟩
      rw [same zx,same ux] at zu
      exact ar.guard y big u ua uy z za zu
  have sub : selfs G A r ⊆ selfs G A s := by
    intro u hu
    obtain ⟨ua,good⟩ := mem_filter.mp hu
    have ux : u ≠ x := fun e => nx (e ▸ hu)
    refine mem_filter.mpr ⟨ua,?_⟩
    intro z za zu
    by_cases zx : z = x
    · have ui : s u = i := zu.symm.trans ((congrArg s zx).trans sx)
      rw [zx]
      exact ⟨u,mem_singleton_self _,(oneCover (reach u ua ui)).imp Eq.symm SimpleGraph.Adj.symm⟩
    rw [same zx,same ux] at zu
    exact good z za zu
  have gained : x ∈ selfs G A s := mem_filter.mpr ⟨xa,by rw [sx];exact reach⟩
  have le := best s (mem_filter.mpr ⟨mem_univ _,ok⟩)
  exact nx (by rw [eq_of_subset_of_card_le sub le];exact gained)

private def touched (G : SimpleGraph V) (A : Finset V) (f : V → V)
    (U T : Finset V) (i : V) :=
  whole G A f i U ∨ ∃ x ∈ A, x ∈ T ∧ f x = i

/-- On a row, full classes use the protected part of the row. Any further
class met in that row must be witnessed by an unprotected vertex.
For a protected singleton in A, stability charges directly to its label. -/
private lemma rowBound (ha : Allowed G P A C f) (st : StableLabels G A C f)
    (hg : minD G A g) (sz : C.card = g) (y : W) (T : Finset V) (sub : P y ⊆ T) :
    (C.filter (touched G A f (P y) T)).card ≤ T.card := by
  by_cases single : ∃ x ∈ A, P y = {x}
  · obtain ⟨x,xa,e⟩ := single
    apply le_trans _ (card_image_le (s:=T) (f:=f))
    apply card_le_card
    intro i hi
    obtain ⟨ic,w⟩ := mem_filter.mp hi
    rcases w with h|⟨z,_,zt,zi⟩
    · rw [e] at h
      exact mem_image.mpr ⟨x,sub (by rw [e];simp),st x xa i ic h⟩
    exact mem_image.mpr ⟨z,zt,zi⟩
  let full := C.filter (fun i => whole G A f i (P y))
  have b : full.card ≤ (P y).card :=
    replaceCenters ha hg sz (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have inc : C.filter (touched G A f (P y) T) ⊆ full ∪ ((T \ P y).image f) := by
    intro i hi
    obtain ⟨ic,w⟩ := mem_filter.mp hi
    rcases w with h|⟨x,xa,xt,xi⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨ic,h⟩)
    by_cases xp : x ∈ P y
    · have big : 2 ≤ (P y).card := by
        by_contra! small
        have sub' : ({x} : Finset V) ⊆ P y := singleton_subset_iff.mpr xp
        exact single ⟨x,xa,(eq_of_subset_of_card_le sub' (by rw [card_singleton];omega)).symm⟩
      apply mem_union_left
      refine mem_filter.mpr ⟨ic,?_⟩
      intro z za zi
      exact ha.guard y big x xa xp z za (zi.trans xi.symm)
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_sdiff.mpr ⟨xt,xp⟩,xi⟩)
  have high := (card_le_card inc).trans (card_union_le _ _)
  have count := high.trans (Nat.add_le_add b card_image_le)
  have eq := card_sdiff_add_card_eq_card sub
  omega

lemma stableCount {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} {D : Finset (V × W)} {P : W → Finset V}
    {g h : ℕ} {A C : Finset V} (pa : Perm G H D P) (hg : minD G A g)
    (hh : minD H univ h) (sz : C.card = g) (f : V → V)
    (hf : ∀ x ∈ A, f x ∈ C ∧ (f x = x ∨ G.Adj (f x) x))
    (protect : ∀ y, 2 ≤ (P y).card → ∀ x ∈ A, x ∈ P y →
      ∀ z ∈ A, f z = f x → cover G (P y) z) :
    g * h ≤ D.card := by
  have init : Allowed G P A C f :=
    ⟨fun x xa => (hf x xa).1,⟨id,fun x xa => (hf x xa).2⟩,protect⟩
  obtain ⟨r,ha,st⟩ := stableLabelsExist init hg sz
  let useRow := fun (i : V) (y : W) => touched G A r (P y) (support D y) i
  have cols (i : V) : h ≤ (univ.filter (useRow i)).card := by
    refine hh.2 ⟨univ.filter (useRow i),rfl,?_⟩
    intro y _
    by_cases all : whole G A r i (P y)
    · exact ⟨y,mem_filter.mpr ⟨mem_univ _,Or.inl all⟩,Or.inl rfl⟩
    unfold whole at all
    push Not at all
    obtain ⟨x,xa,xi,miss⟩ := all
    obtain ⟨z,xz,zy⟩ := (pa.2 x y).resolve_left miss
    have m : x ∈ support D z := mem_filter.mpr ⟨mem_univ _,xz⟩
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨x,xa,m,xi⟩⟩,zy⟩
  calc
    g * h = ∑ _i ∈ C, h := by rw [sum_const,smul_eq_mul,sz]
    _ ≤ ∑ i ∈ C, (univ.filter (useRow i)).card := sum_le_sum fun i _ => cols i
    _ = ∑ i ∈ C, ∑ y : W, if useRow i y then 1 else (0 : ℕ) := by
      apply sum_congr rfl
      intro i _
      simp only [sum_boole,Nat.cast_id]
    _ = ∑ y : W, ∑ i ∈ C, if useRow i y then 1 else (0 : ℕ) := sum_comm
    _ ≤ ∑ y : W, (support D y).card := by
      apply sum_le_sum
      intro y _
      rw [sum_boole]
      exact rowBound ha st hg sz y _ (pa.1 y)
    _ = D.card := support_sum D

end VizOrder
end

open Finset
namespace VizOrder
open scoped Classical

lemma occupied {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V × W)} {g h : ℕ}
    (hg : minD G univ g) (hh : minD H univ h) (g4 : 4 ≤ g) (h4 : 4 ≤ h)
    (hc : cov (G.boxProd H) D univ) (size : D.card ≤ Fintype.card W + 2)
    (x : V) : ∃ y, (x,y) ∈ D := by
  by_contra empty
  have pick (y : W) : ∃ u, (u,y) ∈ D ∧ G.Adj u x := by
    obtain ⟨⟨u,z⟩,hd,ha⟩ := hc (x,y) (mem_univ _)
    simp only [Prod.mk.injEq, SimpleGraph.boxProd_adj] at ha
    rcases ha with ⟨rfl,rfl⟩ | ⟨ha,rfl⟩ | ⟨_,rfl⟩
    · exact (empty ⟨_,hd⟩).elim
    · exact ⟨u,hd,ha⟩
    · exact (empty ⟨_,hd⟩).elim
  choose f hf using pick
  let B := univ.image (fun z => (f z,z))
  have sub : B ⊆ D := by
    intro p hp
    obtain ⟨z,_,rfl⟩ := mem_image.mp hp
    exact (hf z).1
  have bsize : B.card = Fintype.card W := by
    exact (card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)).trans card_univ
  let T := (D \ B).image Prod.snd
  have small : T.card ≤ 2 := by
    apply card_image_le.trans
    have := card_sdiff_add_card_eq_card sub
    omega
  obtain ⟨y,hy⟩ : ∃ y, ¬cover H T y := by
    by_contra missing
    have ct : cov H T univ := fun y _ => by_contra fun n => missing ⟨y,n⟩
    have : h ≤ T.card := hh.2 ⟨T,rfl,ct⟩
    omega
  have forced (u : V) (z : W) (hd : (u,z) ∈ D) (hz : z = y ∨ H.Adj z y) : u = f z := by
    have mem : (u,z) ∈ B := by
      by_contra n
      exact hy ⟨z,mem_image_of_mem Prod.snd (mem_sdiff.mpr ⟨hd,n⟩),hz⟩
    obtain ⟨w,_,hw⟩ := mem_image.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hw
    rfl
  have cg : cov G {x,f y} univ := by
    intro u _
    obtain ⟨⟨v,z⟩,hd,ha⟩ := hc (u,y) (mem_univ _)
    simp only [Prod.mk.injEq, SimpleGraph.boxProd_adj] at ha
    rcases ha with ⟨hv,hz⟩ | ⟨ha,hz⟩ | ⟨ha,hv⟩
    · subst z
      exact ⟨f y,by simp,Or.inl ((forced v y hd (.inl rfl)).symm.trans hv)⟩
    · subst z
      exact ⟨f y,by simp,Or.inr ((forced v y hd (.inl rfl)) ▸ ha)⟩
    · have hu : u = f z := hv.symm.trans (forced v z hd (.inr ha))
      exact ⟨x,by simp,Or.inr (hu.symm ▸ (hf z).2.symm)⟩
  have lo : g ≤ ({x,f y} : Finset V).card := hg.2 ⟨_,rfl,cg⟩
  have hi := card_insert_le x ({f y} : Finset V)
  rw [card_singleton] at hi
  omega

end VizOrder

noncomputable section
namespace VizOrder
open Finset
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {g h : ℕ} {D : Finset (V × W)} {P : W → Finset V}

def Counting : Prop := ∀ {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {H : SimpleGraph W} {D : Finset (V × W)} {P : W → Finset V} {g h : ℕ} {A C : Finset V},
  Perm G H D P → minD G A g → minD H univ h → C.card = g → ∀ f : V → V,
  (∀ x ∈ A, f x ∈ C ∧ (f x = x ∨ G.Adj (f x) x)) →
  (∀ y, 2 ≤ (P y).card → ∀ x ∈ A, x ∈ P y → ∀ z ∈ A, f z = f x → cover G (P y) z) →
    g*h ≤ D.card

def heavy (P : W → Finset V) : Finset W := univ.filter fun y => 2 ≤ (P y).card
def marked (P : W → Finset V) := (heavy P).biUnion P
omit [Fintype V] in
lemma mark {y : W} (hy : 2 ≤ (P y).card) : P y ⊆ marked P :=
  fun _ hx => mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,hx⟩

omit [Fintype V] in
lemma chooseCover {A C : Finset V} (hc : cov G C A) :
    ∃ f : V → V, ∀ x ∈ A, f x ∈ C ∧ (f x = x ∨ G.Adj (f x) x) := by
  have ex (x : V) : ∃ u, x ∈ A → u ∈ C ∧ (u = x ∨ G.Adj u x) := by
    by_cases a : x ∈ A
    · obtain ⟨u,h,e⟩ := hc x a
      exact ⟨u,fun _ => ⟨h,e⟩⟩
    exact ⟨x,fun hx => (a hx).elim⟩
  exact Classical.axiomOfChoice ex

lemma markedMin (sc : Counting) (pa : Perm G H D P) (hg : minD G univ g)
    (hh : minD H univ h) {C : Finset V} (sz : C.card = g) (dom : cov G C univ)
    (sub : marked P ⊆ C) : g*h ≤ D.card := by
  obtain ⟨f,hf⟩ := chooseCover dom
  let t := fun x => if x ∈ C then x else f x
  have ht (x) (hx : x ∈ (univ : Finset V)) : t x ∈ C ∧ (t x = x ∨ G.Adj (t x) x) := by
    unfold t
    split
    · exact ⟨by assumption,.inl rfl⟩
    exact hf x hx
  apply sc pa hg hh sz t ht
  intro y hy x _ xy z hz e
  have tx : t x = x := by simp [t,sub (mark hy xy)]
  exact ⟨x,xy,(e.trans tx) ▸ (ht z hz).2⟩

lemma markedCommon (sc : Counting) (pa : Perm G H D P) (hg : minD G univ g)
    (hh : minD H univ h) (u : V)
    (hub : ∀ x ∈ marked P, u = x ∨ G.Adj u x)
    (full : ∀ y, 2 ≤ (P y).card → cov G (P y) (marked P)) :
    g*h ≤ D.card := by
  let K : Finset (Finset V) := univ.filter fun X => ∀ B, cov G B X → g ≤ B.card
  have uk : (univ : Finset V) ∈ K :=
    mem_filter.mpr ⟨mem_univ _,fun B hb => hg.2 ⟨B,rfl,hb⟩⟩
  obtain ⟨A,ha,small⟩ := exists_min_image K card ⟨_,uk⟩
  have bound : ∀ B, cov G B A → g ≤ B.card := (mem_filter.mp ha).2
  obtain ⟨C,nC,dC⟩ := hg.1
  have ga : minD G A g := by
    refine ⟨⟨C,nC,fun x _ => dC x (mem_univ _)⟩,?_⟩
    rintro _ ⟨B,rfl,hb⟩
    exact bound B hb
  by_cases cross : ∃ x ∈ A, x ∈ marked P
  · obtain ⟨x,xa,xm⟩ := cross
    have less : (A \ marked P).card < A.card := by
      apply card_lt_card
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h xa)).2 xm⟩
    have ex : ∃ B, cov G B (A \ marked P) ∧ B.card < g := by
      by_contra! no
      exact (not_le.mpr less) (small _ (mem_filter.mpr ⟨mem_univ _,no⟩))
    obtain ⟨B,dB,nB⟩ := ex
    obtain ⟨f,hf⟩ := chooseCover dB
    let t := fun z => if z ∈ marked P then u else f z
    have dt (z) (hz : z ∈ A) : t z ∈ insert u B ∧ (t z = z ∨ G.Adj (t z) z) := by
      unfold t
      split
      · exact ⟨mem_insert_self _ _,hub z (by assumption)⟩
      have l := hf z (mem_sdiff.mpr ⟨hz,by assumption⟩)
      exact ⟨mem_insert_of_mem l.1,l.2⟩
    have e : g ≤ (insert u B).card := bound _ (fun z hz => ⟨t z,dt z hz⟩)
    have l := card_insert_le u B
    have nu : u ∉ B := by intro b;rw [insert_eq_of_mem b] at e;omega
    apply sc pa ga hh (show (insert u B).card = g by omega) t dt
    intro y hy a _ ay z za zt
    apply full y hy z
    by_contra nz
    simp only [t,mark hy ay,nz,ite_true,ite_false] at zt
    exact nu (zt ▸ (hf z (mem_sdiff.mpr ⟨za,nz⟩)).1)
  obtain ⟨f,hf⟩ := chooseCover dC
  apply sc pa ga hh nC f (fun z _ => hf z (mem_univ _))
  intro y hy x xa xy
  exact (cross ⟨x,xa,mark hy xy⟩).elim

lemma markedFew (sc : Counting) (pa : Perm G H D P) (hg : minD G univ g)
    (hh : minD H univ h) (few : (marked P).card ≤ 2) : g*h ≤ D.card := by
  by_cases ex : ∃ C, C.card = g ∧ cov G C univ ∧ marked P ⊆ C
  · obtain ⟨C,n,d,s⟩ := ex
    exact markedMin sc pa hg hh n d s
  obtain ⟨C,n,d⟩ := hg.1
  obtain ⟨x,xm⟩ : (marked P).Nonempty := by
    by_contra! no
    exact ex ⟨C,n,d,by simp [no]⟩
  let K : SimpleGraph V := SimpleGraph.fromRel fun a b =>
    G.Adj a b ∨ a ∈ marked P ∧ b ∈ marked P
  have ext (a b) (hab : G.Adj a b) : K.Adj a b :=
    ⟨hab.ne,.inl (.inl hab)⟩
  have down {T : Finset V} {v : V} (h : cover G T v) : cover K T v := by
    obtain ⟨w,wt,e⟩ := h
    exact ⟨w,wt,e.imp_right (ext w v)⟩
  have pk : Perm K H D P := ⟨pa.1,fun a y => (pa.2 a y).imp_left down⟩
  have cheap : minD K univ g := by
    refine ⟨⟨C,n,fun v m => down (d v m)⟩,?_⟩
    rintro _ ⟨B,rfl,db⟩
    by_contra! bad
    have lift (v : V) : cover G B v ∨ (v ∈ marked P ∧ ∃ z ∈ B, z ∈ marked P) := by
      obtain ⟨z,bz,e|⟨_,e⟩⟩ := db v (mem_univ _)
      · exact .inl ⟨z,bz,.inl e⟩
      rcases e with (a|⟨za,va⟩)|(a|⟨va,za⟩)
      · exact .inl ⟨z,bz,.inr a⟩
      · exact .inr ⟨va,z,bz,za⟩
      · exact .inl ⟨z,bz,.inr a.symm⟩
      · exact .inr ⟨va,z,bz,za⟩
    have de : cov G (B ∪ marked P) univ := by
      intro v _
      rcases lift v with ⟨w,bw,e⟩|⟨vm,_⟩
      · exact ⟨w,mem_union_left _ bw,e⟩
      exact ⟨v,mem_union_right _ vm,.inl rfl⟩
    have inc : (B ∩ marked P).Nonempty := by
      by_contra no
      have bd : cov G B univ := by
        intro v _
        rcases lift v with l|⟨_,z,zb,zm⟩
        · exact l
        exact (no ⟨z,mem_inter.mpr ⟨zb,zm⟩⟩).elim
      exact (not_le.mpr bad) (hg.2 ⟨B,rfl,bd⟩)
    have i := card_pos.mpr inc
    have j := card_union_add_card_inter B (marked P)
    have bnd : g ≤ (B ∪ marked P).card := hg.2 ⟨_,rfl,de⟩
    exact ex ⟨_,by omega,de,subset_union_right⟩
  have near (u v) (um : u ∈ marked P) (vm : v ∈ marked P) : u = v ∨ K.Adj u v := by
    by_cases e : u = v
    · exact .inl e
    exact .inr ⟨e,.inl (.inr ⟨um,vm⟩)⟩
  apply markedCommon sc pk cheap hh x (fun v vm => near _ _ xm vm)
  intro y hy v vm
  obtain ⟨u,uy⟩ := card_pos.mp (show 0 < (P y).card by omega)
  exact ⟨u,uy,near _ _ (mark hy uy) vm⟩
end VizOrder
end

noncomputable section
namespace VizOrder
open Finset
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {g h : ℕ} {D : Finset (V × W)} {P : W → Finset V}

omit [Fintype V] in
lemma excess (occ : ∀ y, 1 ≤ (P y).card) :
    Fintype.card W + (heavy P).card ≤ ∑ y, (P y).card := by
  have a : (∑ y : W, (1 + if y ∈ heavy P then 1 else 0 : ℕ)) ≤ ∑ y, (P y).card := by
    refine sum_le_sum fun y _ => ?_
    split
    · rename_i h
      exact (mem_filter.mp h).2
    simpa using occ y
  simpa only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,sum_boole,
    filter_mem_eq_inter, univ_inter,Nat.cast_id] using a

omit [Fintype V] in
lemma fewOne (occ : ∀ y, 1 ≤ (P y).card)
    (small : ∑ y, (P y).card ≤ Fintype.card W + 1) : (marked P).card ≤ 2 := by
  have v : (marked P).card ≤ ∑ y ∈ heavy P, (P y).card := card_biUnion_le
  have e := excess occ
  have b : (∑ y ∈ heavy P, (P y).card) + Fintype.card W ≤
      (∑ y, (P y).card) + (heavy P).card := by
    have aux : (∑ y, ((if y ∈ heavy P then (P y).card else 0) + 1))
        ≤ ∑ y, ((P y).card + if y ∈ heavy P then 1 else 0) := by
      apply sum_le_sum
      intro y _
      split
      · exact le_rfl
      · simpa using occ y
    simpa only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,sum_boole,
      ← sum_filter,filter_mem_eq_inter,univ_inter,Nat.cast_id] using aux
  omega

lemma supPerm (hc : cov (G.boxProd H) D univ) : Perm G H D (support D) := by
  refine ⟨fun y => Subset.refl _,?_⟩
  intro x y
  obtain ⟨⟨u,z⟩,hd,ha⟩ := hc (x,y) (mem_univ _)
  simp only [Prod.mk.injEq, SimpleGraph.boxProd_adj] at ha
  rcases ha with ⟨rfl,rfl⟩ | ⟨ha,rfl⟩ | ⟨ha,rfl⟩
  · exact .inr ⟨z,hd,.inl rfl⟩
  · exact .inl ⟨u,mem_filter.mpr ⟨mem_univ _,hd⟩,.inr ha⟩
  exact .inr ⟨z,hd,.inr ha⟩

lemma necessary (sc : Counting) (hg : minD G univ g) (hh : minD H univ h)
    (hc : cov (G.boxProd H) D univ) (bad : D.card < g*h) (sz : D.card ≤ Fintype.card W + 2)
    (occ : ∀ y, 1 ≤ (support D y).card)
    {y : W} (hy : y ∈ heavy (support D)) {x : V} (hx : x ∈ support D y) :
    ∃ u, (x = u ∨ G.Adj x u) ∧
      (∀ z ∈ support D y, z ≠ x → ¬ (z = u ∨ G.Adj z u)) ∧
      ∀ r, (u,r) ∈ D → ¬ (r = y ∨ H.Adj r y) := by
  let P := fun j => if j = y then (support D j).erase x else support D j
  have eq : P y = (support D y).erase x := by simp [P]
  have pos (j) : 1 ≤ (P j).card := by
    by_cases e : j = y
    · subst j
      rw [eq,card_erase_of_mem hx]
      have : 2 ≤ (support D y).card := (mem_filter.mp hy).2
      omega
    simpa [P,e] using occ j
  have less : (∑ j, (P j).card) < ∑ j, (support D j).card := by
    apply sum_lt_sum
    · intro j _
      apply card_le_card
      unfold P
      split
      · exact erase_subset _ _
      exact Subset.refl _
    exact ⟨y,mem_univ _,by rw [eq];exact card_erase_lt_of_mem hx⟩
  rw [support_sum] at less
  have thin := fewOne pos (by omega)
  have no : ¬ Perm G H D P := fun hp => (not_le.mpr bad) (markedFew sc hp hg hh thin)
  have fail : ∃ u, ¬ cover G (P y) u ∧ ¬ ∃ r, (u,r) ∈ D ∧ (r = y ∨ H.Adj r y) := by
    by_contra! ok
    apply no
    constructor
    · intro j
      unfold P
      split
      · exact erase_subset _ _
      exact Subset.refl _
    intro a j
    by_cases e : j = y
    · subst j
      exact or_iff_not_imp_left.mpr (ok a)
    simpa only [P,ite_eq_right e] using (supPerm hc).2 a j
  obtain ⟨u,nu,away⟩ := fail
  obtain ⟨w,wy,near⟩ := ((supPerm hc).2 u y).resolve_right away
  rw [eq] at nu
  have wx : w = x := by
    by_contra n
    exact nu ⟨w,mem_erase.mpr ⟨n,wy⟩,near⟩
  subst w
  exact ⟨u,near,fun z m e h => nu ⟨z,mem_erase.mpr ⟨e,m⟩,h⟩,
    fun r m e => away ⟨r,m,e⟩⟩

end VizOrder
end

noncomputable section
namespace VizOrder
open Finset
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {g h : ℕ} {D : Finset (V × W)} {z : V} {y r : W}

def lone (D : Finset (V × W)) (z : V) (y : W) :=
  (z,y) ∈ D ∧ ∀ t, (z,t) ∈ D → t = y

lemma otherCol {α : Type} {B : Finset α} {x y z : α} (bd : B.card ≤ 2)
    (xB : x ∈ B) (yB : y ∈ B) (zB : z ∈ B) (yx : y ≠ x) (zx : z ≠ x) : y = z := by
  by_contra yz
  have sub : ({y,z,x} : Finset α) ⊆ B := by
    simp only [insert_subset_iff,singleton_subset_iff,xB,yB,zB,and_self]
  have hd : ({y,z,x} : Finset α).card = 3 := by simp [yx,zx,yz]
  exact (by omega : ¬ ({y,z,x} : Finset α).card ≤ B.card) (card_le_card sub)

omit [Fintype W] in
lemma singleServe (pa : Perm G H D (support D)) (hz : lone D z y)
    (far : ¬ (r = y ∨ H.Adj r y)) : cover G (support D r) z := by
  rcases pa.2 z r with h|⟨u,hu,m⟩
  · exact h
  rw [hz.2 _ hu] at m
  exact (far (m.imp Eq.symm SimpleGraph.Adj.symm)).elim

lemma witnessCol (sc : Counting) (hg : minD G univ g) (hh : minD H univ h)
    (hc : cov (G.boxProd H) D univ) (bad : D.card < g*h) (sz : D.card ≤ Fintype.card W + 2)
    (occ : ∀ j, 1 ≤ (support D j).card) (rows : ∀ a, ∃ j, (a,j) ∈ D)
    (two : (heavy (support D)).card ≤ 2)
    (hy : y ∈ heavy (support D)) (hz : lone D z y) (x : V) (xy : x ∈ support D y) (xz : x ≠ z) :
    ∃ r ∈ heavy (support D), ¬ (r = y ∨ H.Adj r y) ∧
    (∃ u, lone D u r) ∧ cover G (support D r) x := by
  obtain ⟨u,xu,no,far⟩ := necessary sc hg hh hc bad sz occ hy xy
  have un : ¬ (u = z ∨ G.Adj u z) := fun eq =>
    no z (mem_filter.mpr ⟨mem_univ _,hz.1⟩) xz.symm (eq.imp Eq.symm SimpleGraph.Adj.symm)
  have hr (j) (hj : (u,j) ∈ D) : j ∈ heavy (support D) := by
    obtain ⟨a,ha,az⟩ := singleServe (supPerm hc) hz (far j hj)
    have au : a ≠ u := fun e => un (e ▸ az)
    have sub : ({a,u} : Finset V) ⊆ support D j := by
      exact insert_subset ha (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hj⟩))
    have he : ({a,u} : Finset V).card = 2 := by simp [au]
    exact mem_filter.mpr ⟨mem_univ _,he ▸ card_le_card sub⟩
  obtain ⟨r,ur⟩ := rows u
  refine ⟨r,hr r ur,far r ur,⟨u,ur,?_⟩,u,mem_filter.mpr ⟨mem_univ _,ur⟩,
    xu.imp Eq.symm SimpleGraph.Adj.symm⟩
  intro j uj
  exact otherCol two hy (hr j uj) (hr r ur) (fun e => far _ uj (.inl e)) (fun e => far _ ur (.inl e))

lemma mutualCover (sc : Counting) (hg : minD G univ g) (hh : minD H univ h)
    (hc : cov (G.boxProd H) D univ) (bad : D.card < g*h) (sz : D.card ≤ Fintype.card W + 2)
    (occ : ∀ j, 1 ≤ (support D j).card) (rows : ∀ a, ∃ j, (a,j) ∈ D)
    (two : (heavy (support D)).card ≤ 2)
    (hy : y ∈ heavy (support D)) (hz : lone D z y) :
    ∀ j, 2 ≤ (support D j).card → cov G (support D j) (marked (support D)) := by
  have cross {a b : W} {v : V} (ha : a ∈ heavy (support D)) (hb : b ∈ heavy (support D))
      (lv : lone D v a) (e : ¬ (b = a ∨ H.Adj b a)) :
      cov G (support D b) (support D a) := by
    intro x xa
    by_cases eq : x = v
    · exact eq.symm ▸ singleServe (supPerm hc) lv e
    obtain ⟨r,hr,fr,_,cv⟩ := witnessCol sc hg hh hc bad sz occ rows two ha lv x xa eq
    have rb := otherCol two ha hr hb (fun t => fr (.inl t)) (fun t => e (.inl t))
    rwa [← rb]
  have big : 2 ≤ (support D y).card := (mem_filter.mp hy).2
  obtain ⟨x,xy,xz⟩ : ∃ x ∈ support D y, x ≠ z := by
    by_contra! no
    have m : support D y ⊆ {z} := fun v hv => mem_singleton.mpr (no _ hv)
    have l := card_le_card m
    rw [card_singleton] at l
    omega
  obtain ⟨r,hr,fr,⟨u,hu⟩,_⟩ := witnessCol sc hg hh hc bad sz occ rows two hy hz x xy xz
  have cases (j) (hj : j ∈ heavy (support D)) : j = y ∨ j = r :=
    or_iff_not_imp_left.mpr fun h => otherCol two hy hj hr h (fun e => fr (.inl e))
  intro j hj a ma
  obtain ⟨k,hk,ak⟩ := mem_biUnion.mp ma
  by_cases e : j = k
  · subst j; exact ⟨a,ak,.inl rfl⟩
  have jj := cases j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  rcases jj with rfl | rfl <;> rcases cases k hk with rfl | rfl
  · contradiction
  · exact cross hr hy hu (fun l => fr (l.imp Eq.symm SimpleGraph.Adj.symm)) a ak
  · exact cross hy hr hz fr a ak
  · contradiction
end VizOrder
end

open Finset
namespace VizOrder
open scoped Classical

lemma finalSet {V W : Type} [Fintype V] [Fintype W] {D : Finset (V × W)}
    {T : Finset (W × V)} {Q : Finset V} {F : Finset W}
    (flip : ∀ x y, (y,x) ∈ T ↔ (x,y) ∈ D)
    (size : D.card ≤ Fintype.card V + 2) (allRows : ∀ x, ∃ y, (x,y) ∈ D)
    (hc : (heavy (support D)).card ≤ 2) (q : Q = marked (support D))
    (f : F = Q.biUnion (support T)) (lo : 4 ≤ F.card) :
    F.card = 4 ∧ marked (support T) ⊆ F := by
  have pick (x : V) : ∃ y, (x,y) ∈ D ∧ (x ∈ Q → y ∈ heavy (support D)) := by
    by_cases hx : x ∈ Q
    · rw [q] at hx
      obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
      exact ⟨y,(mem_filter.mp hxy).2,fun _ => hy⟩
    obtain ⟨y,hy⟩ := allRows x
    exact ⟨y,hy,fun h => (hx h).elim⟩
  choose r hr using pick
  let R := univ.image (fun x => (x,r x))
  have sub : R ⊆ D := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact (hr x).1
  have rep {x : V} {y : W} (h : (x,y) ∈ R) : y = r x := by
    obtain ⟨z,_,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  have rs : R.card = Fintype.card V :=
    (card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)).trans card_univ
  have rem : (D \ R).card ≤ 2 := by
    have := card_sdiff_add_card_eq_card sub
    omega
  let E := (D \ R).filter fun p => p.1 ∈ Q
  have es : E ⊆ D \ R := filter_subset _ _
  have fs : F ⊆ heavy (support D) ∪ E.image Prod.snd := by
    rw [f]
    intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp hy
    have hd := (flip x y).mp (mem_filter.mp hxy).2
    by_cases b : (x,y) ∈ R
    · exact mem_union_left _ ((rep b).symm ▸ (hr x).2 hx)
    have he : (x,y) ∈ E := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hd,b⟩,hx⟩
    exact mem_union_right _ (mem_image_of_mem Prod.snd he)
  have bound : F.card ≤ (heavy (support D)).card + E.card :=
    (card_le_card fs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have le := card_le_card es
  have eq : E = D \ R := eq_of_subset_of_card_le es (by omega)
  refine ⟨by omega, ?_⟩
  rw [f]
  apply biUnion_subset_biUnion_of_subset_left
  intro x hx
  have big : 2 ≤ (support T x).card := (mem_filter.mp hx).2
  by_contra n
  have small : support T x ⊆ {r x} := by
    intro y hy
    apply mem_singleton.mpr
    apply rep
    by_contra b
    have hd := (flip x y).mp (mem_filter.mp hy).2
    have he : (x,y) ∈ E := eq.symm ▸ mem_sdiff.mpr ⟨hd,b⟩
    exact n (mem_filter.mp he).2
  have := card_le_card small
  rw [card_singleton] at this
  omega

end VizOrder

noncomputable section
namespace VizOrder
open Finset
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {D : Finset (V × W)}

lemma swapCover {T : Finset (W × V)} (flip : ∀ x y, (y,x) ∈ T ↔ (x,y) ∈ D)
    (hc : cov (G.boxProd H) D univ) : cov (H.boxProd G) T univ := by
  rintro ⟨y,x⟩ _
  obtain ⟨⟨u,v⟩,d,r⟩ := hc (x,y) (mem_univ _)
  refine ⟨(v,u),(flip u v).mpr d,?_⟩
  simp only [Prod.mk.injEq,SimpleGraph.boxProd_adj] at r ⊢
  rcases r with ⟨h,j⟩|t|t
  · exact .inl ⟨j,h⟩
  · exact .inr (.inr t)
  · exact .inr (.inl t)

lemma orderMain : MainBound := by
  intro V W _ _ G H g h D g4 h4 hg hh hc
  by_contra! bad
  have pr : D.card < g * h := lt_of_lt_of_le bad (min_le_left _ _)
  have sizes := lt_of_lt_of_le bad (min_le_right _ _)
  have nw : D.card ≤ Fintype.card W + 2 := by omega
  have nv : D.card ≤ Fintype.card V + 2 := by omega
  let T := D.image Prod.swap
  have flip (x) (y) : (y,x) ∈ T ↔ (x,y) ∈ D := by
    simp [T,mem_image,Prod.swap_prod_mk]
  have ct : T.card = D.card := card_image_of_injective D (Function.LeftInverse.injective (g:=Prod.swap) (by intro p; rfl))
  have sw := swapCover flip hc
  have rows := occupied hg hh g4 h4 hc nw
  have cols := occupied hh hg h4 g4 sw (by omega)
  have occ (y) : 1 ≤ (support D y).card := by
    obtain ⟨x,xt⟩ := cols y
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(flip x y).mp xt⟩⟩
  have occ' (x) : 1 ≤ (support T x).card := by
    obtain ⟨y,yt⟩ := rows x
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,(flip x y).mpr yt⟩⟩
  have sc : Counting := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ pa gg hh' sz f hf prot
    exact stableCount pa gg hh' sz f hf prot
  have two : (heavy (support D)).card ≤ 2 := by
    have h := excess occ
    rw [support_sum] at h
    omega
  have two' : (heavy (support T)).card ≤ 2 := by
    have h := excess occ'
    rw [support_sum] at h
    omega
  let Q := marked (support D)
  let F := Q.biUnion (support T)
  have pa := supPerm hc
  have out : ¬ Q ⊆ heavy (support T) := fun s =>
    (not_le.mpr pr) (markedFew sc pa hg hh ((card_le_card s).trans two'))
  obtain ⟨z,zq,nz⟩ := not_subset.mp out
  obtain ⟨y,hy,zy⟩ := mem_biUnion.mp zq
  have single : lone D z y := by
    have l : (support T z).card ≤ 1 := by
      by_contra! b
      exact nz (mem_filter.mpr ⟨mem_univ _,b⟩)
    refine ⟨(mem_filter.mp zy).2,fun t hz => card_le_one.mp l t ?_ y ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _,(flip z t).mpr hz⟩
    exact mem_filter.mpr ⟨mem_univ _,(flip z y).mpr (mem_filter.mp zy).2⟩
  have both := mutualCover sc hg hh hc pr nw occ rows two hy single
  have no (x : V) : ¬ ∀ u ∈ Q, x = u ∨ G.Adj x u := fun h =>
    (not_le.mpr pr) (markedCommon sc pa hg hh x h both)
  have col (a) (aq : a ∈ Q) (b) (ab : (a,b) ∈ D) : b ∈ F :=
    mem_biUnion.mpr ⟨a,aq,mem_filter.mpr ⟨mem_univ _,(flip a b).mpr ab⟩⟩
  have hf : cov H F univ := by
    intro j _
    by_contra nj
    have ns (x) (xj : x ∈ support D j) : x ∉ Q :=
      fun xq => nj ⟨j,col x xq j (mem_filter.mp xj).2,.inl rfl⟩
    obtain ⟨x,xj⟩ := card_pos.mp (occ j)
    have l : (support D j).card ≤ 1 := by
      by_contra! b
      exact ns x xj (mark b xj)
    apply no x
    intro u uq
    rcases pa.2 u j with ⟨a,aj,au⟩ | ⟨b,ub,near⟩
    · rwa [card_le_one.mp l _ xj _ aj]
    exact (nj ⟨b,col u uq b ub,near⟩).elim
  have lb : h ≤ F.card := hh.2 ⟨F,rfl,hf⟩
  obtain ⟨n,sub⟩ := finalSet flip nv rows two (Q:=Q) (F:=F) rfl rfl (h4.trans lb)
  have eq : F.card = h := by omega
  have bound := markedMin sc (supPerm sw) hh hg eq hf sub
  rw [ct,Nat.mul_comm] at bound
  exact (not_le.mpr pr) bound

end VizOrder
end

open Finset
noncomputable section
namespace VizOrder
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]

/-- Maximize among supergraphs with no dominating triple. Every missing
edge then permits a cover by at most three vertices. Removing that edge
can be repaired with one vertex, so the maximum has domination number four. -/
private theorem fourExtension {G : SimpleGraph V} {g : ℕ}
    (lo : 4 ≤ g) (hg : minD G univ g) :
    ∃ K : SimpleGraph V, G ≤ K ∧ minD K univ 4 ∧
      ∀ x y : V, x ≠ y → ¬ K.Adj x y →
        ∃ S : Finset V, S.card ≤ 3 ∧ cov (K ⊔ SimpleGraph.edge x y) S univ := by
  let L : Set (SimpleGraph V) :=
    {F | G ≤ F ∧ ∀ T : Finset V, cov F T univ → 4 ≤ T.card}
  have start : G ∈ L := ⟨le_rfl, fun T c => lo.trans (hg.2 ⟨T,rfl,c⟩)⟩
  obtain ⟨K,hK,top⟩ := L.toFinite.exists_maximal ⟨G,start⟩
  have dropEdge (x y : V) (ne : x ≠ y) (miss : ¬ K.Adj x y) :
      ∃ S : Finset V, S.card ≤ 3 ∧ cov (K ⊔ SimpleGraph.edge x y) S univ := by
    by_contra absent
    have bigger : K ⊔ SimpleGraph.edge x y ∈ L := by
      refine ⟨hK.1.trans le_sup_left, ?_⟩
      intro S c
      by_contra low
      exact absent ⟨S,by omega,c⟩
    have le : K ⊔ SimpleGraph.edge x y ≤ K := top bigger le_sup_left
    exact miss (le (Or.inr ((SimpleGraph.edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,ne⟩)))
  refine ⟨K,hK.1,⟨?_,?_⟩,dropEdge⟩
  · obtain ⟨P,hP,_⟩ := hg.1
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨y,ne,miss⟩ : ∃ y : V, x ≠ y ∧ ¬ K.Adj x y := by
      by_contra none
      have c : cov K {x} univ := by
        intro z _
        refine ⟨x,mem_singleton_self _,?_⟩
        by_cases e : x = z
        · exact .inl e
        exact .inr (by by_contra h; exact none ⟨z,e,h⟩)
      have := hK.2 _ c
      simp at this
    obtain ⟨S,size,c⟩ := dropEdge x y ne miss
    let z := if x ∈ S then y else x
    have repair : cov K (insert z S) univ := by
      intro v hv
      obtain ⟨u,hu,rel⟩ := c v hv
      rcases rel with eq|edge
      · exact ⟨u,mem_insert_of_mem hu,.inl eq⟩
      rcases (SimpleGraph.sup_adj ..).mp edge with adj|fresh
      · exact ⟨u,mem_insert_of_mem hu,.inr adj⟩
      refine ⟨v,?_,.inl rfl⟩
      rcases ((SimpleGraph.edge_adj ..).mp fresh).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [z,hu]
      · by_cases a : v ∈ S <;> simp [z,a]
    refine ⟨insert z S,?_,repair⟩
    exact le_antisymm ((card_insert_le ..).trans (by omega)) (hK.2 _ repair)
  · rintro _ ⟨S,rfl,c⟩
    exact hK.2 S c

private theorem liftRightAndLeft {G K : SimpleGraph V} {H J : SimpleGraph W}
    {D : Finset (V × W)} (left : G ≤ K) (right : H ≤ J)
    (ds : cov (G.boxProd H) D univ) : cov (K.boxProd J) D univ := by
  intro x hx
  obtain ⟨y,hy,rel⟩ := ds x hx
  refine ⟨y,hy,rel.imp_right ?_⟩
  rintro (⟨a,b⟩|⟨a,b⟩)
  · exact .inl ⟨left a,b⟩
  · exact .inr ⟨right a,b⟩

private theorem unrestrictedMin {G : SimpleGraph V} {k : ℕ} (h : minD G univ k) :
    IsLeast {n : ℕ | ∃ T : Finset V, T.card = n ∧ ∀ v, ∃ u ∈ T, u = v ∨ G.Adj u v} k := by
  simpa only [minD,cov,cover,mem_univ,forall_const] using h

theorem smallBound : SmallBound := by
  intro V W _ _ G H h D size hG hH hd
  by_cases a : Fintype.card V = 12
  · exact Conjectures.Vizing.TwelveVertexRankFourAllPartners V G a hG W H D
      (fun p => hd p (mem_univ _)) h (unrestrictedMin hH)
  by_cases b : Fintype.card V = 13
  · exact Conjectures.Vizing.ThirteenVertexFourAllPartners V G (unrestrictedMin hG)
      b W H h (unrestrictedMin hH) D (fun p => hd p (mem_univ _))
  obtain ⟨K,larger,mn,dropEdge⟩ := fourExtension (le_refl 4) hG
  obtain ⟨x,y,far⟩ : ∃ x y : V, ¬ ∃ z : V,
      (x = z ∨ K.Adj x z) ∧ (y = z ∨ K.Adj y z) := by
    by_contra! near
    have := (Conjectures.Vizing.DiameterTwoDominationFourOrderFloor V K mn near).2.2.2
    omega
  have ne : x ≠ y := by
    rintro rfl
    exact far ⟨x,.inl rfl,.inl rfl⟩
  have miss : ¬ K.Adj x y := fun edge => far ⟨y,.inr edge,.inl rfl⟩
  have sep : Disjoint (Vz.Hood K x) (Vz.Hood K y) := by
    exact disjoint_left.mpr fun z hx hy => far
      ⟨z,(Vz.mem_hood.mp hx).symm,(Vz.mem_hood.mp hy).symm⟩
  exact Vz.distant_drop mn hH (liftRightAndLeft larger le_rfl hd) sep (dropEdge x y ne miss)

theorem bothBound (main : MainBound) (small : SmallBound) : BothBound := by
  intro V W _ _ G H g h D loG loH hG hH hd
  by_cases a : Fintype.card V ≤ 13
  · obtain ⟨K,larger,mn,_⟩ := fourExtension loG hG
    have := small V W K H h D a mn hH (liftRightAndLeft larger le_rfl hd)
    omega
  by_cases b : Fintype.card W ≤ 13
  · obtain ⟨J,larger,mn,_⟩ := fourExtension loH hH
    have ds := liftRightAndLeft le_rfl larger hd
    have swap : cov (J.boxProd G) (D.image Prod.swap) univ := by
      intro x _
      obtain ⟨y,hy,rel⟩ := ds x.swap (mem_univ _)
      refine ⟨y.swap,mem_image_of_mem Prod.swap hy,?_⟩
      rcases rel with e|⟨a,b⟩|⟨a,b⟩
      · exact .inl (by rw [e,Prod.swap_swap])
      · exact .inr (.inr ⟨a,b⟩)
      · exact .inr (.inl ⟨a,b⟩)
    have bound : 4 * g ≤ D.card :=
      (small W V J G g _ b mn hG swap).trans card_image_le
    omega
  have product : 16 ≤ g * h := Nat.mul_le_mul loG loH
  exact le_trans (le_min product (by omega)) (main V W G H g h D loG loH hG hH hd)
end VizOrder
end

theorem Conjectures.Vizing.OrderBoundAndDoubleFourClosure : (by
  classical
  let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
    fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
  let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
    fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
  exact
    (∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
        (g h : ℕ) (D : Finset (V × W)),
      4 ≤ g → 4 ≤ h → minD G Finset.univ g → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ →
      min (g * h) (min (Fintype.card V) (Fintype.card W) + 3) ≤ D.card) ∧
    (∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
        (h : ℕ) (D : Finset (V × W)),
      Fintype.card V ≤ 13 → minD G Finset.univ 4 → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ → 4 * h ≤ D.card) ∧
    (∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
        (g h : ℕ) (D : Finset (V × W)),
      4 ≤ g → 4 ≤ h → minD G Finset.univ g → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ → 16 ≤ D.card)) := by
  classical
  have sm := VizOrder.smallBound
  exact ⟨VizOrder.orderMain, sm, VizOrder.bothBound VizOrder.orderMain sm⟩
