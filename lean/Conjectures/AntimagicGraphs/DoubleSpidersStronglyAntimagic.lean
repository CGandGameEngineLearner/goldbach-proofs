import Mathlib
import Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees.Spiders

/- Strongly antimagic labellings of double spiders.
   The path ordering is inspired by Liu and Lossada (arXiv 2209.08408).
   We use multiplicities of incidence sets to decompose a tree.  A direct
   construction then treats the two branching vertices simultaneously,
   inductively adding leaves only for a side consisting of single edges.
   The already verified spider theorem handles zero or one branching vertex. -/

open scoped Classical
noncomputable section
namespace Spider
open Multiset

/- Incidences of a subdivided edge, in order from a leaf to a branch vertex,
   or from the first branch vertex to the second one. -/
variable {E F : Type}

inductive Wire (E : Type)
| one (i : E)
| push (i : E) (p : Wire E)

namespace Wire

def fst : Wire E → E
| one i => i
| push i _ => i

@[simp] lemma fst_one (i : E) : (one i).fst = i := rfl
@[simp] lemma fst_push (i : E) (p : Wire E) : (push i p).fst = i := rfl

@[simp] def last : Wire E → E
| one i => i
| push _ p => last p

@[simp] def edges : Wire E → Multiset E
| one i => {i}
| push i p => i ::ₘ edges p

@[simp] def inner : Wire E → Multiset (Multiset E)
| one _ => 0
| push i p => {i,p.fst} ::ₘ inner p

def len (p : Wire E) := p.edges.card

@[simp] lemma len_one (i : E) : (one i).len = 1 := by simp [len]
@[simp] lemma len_push (i : E) (p : Wire E) : (push i p).len = p.len+1 := by simp [len]

lemma pos (p : Wire E) : 0 < p.len := by cases p <;> simp

@[simp] def relabel (f : E → F) : Wire E → Wire F
| one i => one (f i)
| push i p => push (f i) (relabel f p)

@[simp] def tailAdd (a : E) : Wire E → Wire E
| one i => push i (one a)
| push i p => push i (tailAdd a p)

@[simp] def rev : Wire E → Wire E
| one i => one i
| push i p => tailAdd i (rev p)

variable (p : Wire E) (a : E) (f : E → F)

@[simp] lemma fst_tail : (p.tailAdd a).fst = p.fst := by cases p <;> simp
@[simp] lemma last_tail : (p.tailAdd a).last = a := by induction p <;> simp_all
@[simp] lemma len_tail : (p.tailAdd a).len = p.len+1 := by induction p <;> simp_all
@[simp] lemma edges_tail : (p.tailAdd a).edges = a ::ₘ p.edges := by
  induction p with
  | one i => exact cons_swap _ _ 0
  | push i p ih => simp only [tailAdd,edges,ih]; exact cons_swap _ _ _
@[simp] lemma inner_tail : (p.tailAdd a).inner = {p.last,a} ::ₘ p.inner := by
  induction p with
  | one => simp
  | push i p ih => simp only [tailAdd,inner,fst_tail,last,ih]; exact cons_swap _ _ _

@[simp] lemma fst_rev : p.rev.fst = p.last := by induction p <;> simp_all
@[simp] lemma last_rev : p.rev.last = p.fst := by cases p <;> simp
@[simp] lemma edges_rev : p.rev.edges = p.edges := by induction p <;> simp_all
@[simp] lemma len_rev : p.rev.len = p.len := by simp [len]
@[simp] lemma inner_rev : p.rev.inner = p.inner := by
  induction p with
  | one => simp
  | push i p ih => simp only [rev,inner_tail,last_rev,inner,ih]; rw [pair_comm]

@[simp] lemma fst_rel : (p.relabel f).fst = f p.fst := by cases p <;> simp
@[simp] lemma last_rel : (p.relabel f).last = f p.last := by induction p <;> simp_all
@[simp] lemma edges_rel : (p.relabel f).edges = p.edges.map f := by induction p <;> simp_all
@[simp] lemma inner_rel : (p.relabel f).inner = p.inner.map (Multiset.map f) := by
  induction p <;> simp_all

end Wire

abbrev Bundle (E : Type) := Multiset (Wire E)
namespace Bundle
def shape (P : Bundle E) := P.map Wire.len
def edges (P : Bundle E) := P.bind Wire.edges
def inner (P : Bundle E) := P.bind Wire.inner
def tips (P : Bundle E) := P.map Wire.fst
def ends (P : Bundle E) := P.map Wire.last
def nodes (P : Bundle E) := P.inner + P.tips.map (fun a => ({a} : Multiset E))

@[simp] lemma card_shape (P : Bundle E) : P.shape.card = P.card := by simp [shape]
@[simp] lemma card_ends (P : Bundle E) : P.ends.card = P.card := by simp [ends]
@[simp] lemma card_tips (P : Bundle E) : P.tips.card = P.card := by simp [tips]
lemma shape_pos {P : Bundle E} {n : ℕ} (h : n ∈ P.shape) : 0 < n := by
  obtain ⟨p,_,rfl⟩ := mem_map.mp h
  exact p.pos

end Bundle

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset

variable {E : Type} {M A B : Multiset E} {R S D : Multiset (Multiset E)} {i : E}

structure IncTree (M : Multiset E) (R : Multiset (Multiset E)) : Prop where
  clean : M.Nodup
  size : R.card = M.card + 1
  balance : R.join = M + M
  conn : ∀ p q, R = p + q → p ≠ 0 → q ≠ 0 → ∃ e, e ∈ p.join ∧ e ∈ q.join

namespace IncTree

lemma nonempty (t : IncTree M (A ::ₘ R)) (h : R ≠ 0) : 0 < A.card := by
  obtain ⟨e,he,_⟩ := t.conn {A} R (by simp) (by simp) h
  simp at he
  exact card_pos.mpr (by rintro rfl; simp at he)

lemma nonempty₂ (t : IncTree M (A ::ₘ B ::ₘ R)) : 0 < A.card ∧ 0 < B.card :=
  ⟨t.nonempty (by simp), (show IncTree M (B ::ₘ A ::ₘ R) by
    rwa [cons_swap B]).nonempty (by simp)⟩

lemma leaf (t : IncTree M ({i} ::ₘ R)) : ∃ N, M = i ::ₘ N ∧ R.join = i ::ₘ (N+N) := by
  have b := t.balance
  have hi : i ∈ M + M := by rw [← b]; simp
  simp at hi
  obtain ⟨N,rfl⟩ := exists_cons_of_mem hi
  exact ⟨N,rfl,by simpa [add_cons,cons_add] using b⟩

private lemma peel_side (t : IncTree (i ::ₘ M) ({i} ::ₘ (i ::ₘ A) ::ₘ D))
    (e : A ::ₘ D = R + S) (h : A ∈ R) (hs : S ≠ 0) : ∃ j, j ∈ R.join ∧ j ∈ S.join := by
  obtain ⟨r,rfl⟩ := exists_cons_of_mem h
  have d : D = r + S := by simpa [cons_add] using e
  subst D
  obtain ⟨j,hj,hj'⟩ := t.conn ({i} ::ₘ (i ::ₘ A) ::ₘ r) S (by simp [cons_add]) (by simp) hs
  have b := t.balance
  have b' : A + (r.join + S.join) = M + M := by
    simpa [join_add,cons_add,add_cons] using b
  have hni : j ≠ i := by
    rintro rfl
    have hm : j ∈ M + M := by rw [← b']; simp [hj']
    exact (nodup_cons.mp t.clean).1 (by simpa using hm)
  exact ⟨j,by simpa [hni] using hj,hj'⟩

lemma peel (t : IncTree (i ::ₘ M) ({i} ::ₘ (i ::ₘ A) ::ₘ D)) :
    IncTree M (A ::ₘ D) := by
  refine ⟨(nodup_cons.mp t.clean).2,by simpa using t.size,?_,?_⟩
  · simpa [cons_add,add_cons] using t.balance
  intro r s e hr hs
  rcases mem_add.mp (show A ∈ r + s by rw [← e];simp) with h|h
  · exact t.peel_side e h hs
  · obtain ⟨j,hj,hj'⟩ := t.peel_side (e.trans (add_comm _ _)) h hr
    exact ⟨j,hj',hj⟩

lemma pair_leaves (t : IncTree (i ::ₘ M) ({i} ::ₘ {i} ::ₘ R)) : R = 0 ∧ M = 0 := by
  have tr : IncTree M ((0 : Multiset E) ::ₘ R) := t.peel
  have e : R = 0 := by
    by_contra h
    simpa using tr.nonempty h
  subst R
  exact ⟨rfl,by simpa using tr.size⟩

lemma degree_lower (t : IncTree M (A ::ₘ B ::ₘ R)) (s : Multiset E) (h : s ∈ R) :
    0 < s.card := by
  obtain ⟨d,rfl⟩ := exists_cons_of_mem h
  have t' : IncTree M (s ::ₘ A ::ₘ B ::ₘ d) := by
    rw [cons_swap s A,cons_swap s B]; exact t
  exact t'.nonempty₂.1

end IncTree

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset

variable {E : Type} {M A B : Multiset E} {R : Multiset (Multiset E)} {i j : E}
open Wire

lemma all_pairs_count {D : Multiset (Multiset E)} (h : ∀ s ∈ D, s.card = 2) :
    D.join.card = 2 * D.card := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons a D ih =>
    have k := h a (by simp)
    have j := ih fun s hs => h s (by simp [hs])
    simp only [join_cons,card_add,k,j,card_cons]
    omega

lemma path_ends (t : IncTree M (A ::ₘ B ::ₘ R)) (h : ∀ s ∈ R, s.card = 2) :
    A.card = 1 ∧ B.card = 1 := by
  have d := t.nonempty₂
  have c := t.size
  have e := congrArg Multiset.card t.balance
  simp only [join_cons,card_add,all_pairs_count h,card_cons] at c e
  omega

lemma edge_of_pair {C : Multiset E} (h : C.card = 2) (hi : i ∈ C) : ∃ j, C = {i,j} := by
  obtain ⟨D,rfl⟩ := exists_cons_of_mem hi
  obtain ⟨j,rfl⟩ := card_eq_one.mp (show D.card = 1 by simp_all)
  exact ⟨j,rfl⟩

lemma lone_path (t : IncTree M ({i} ::ₘ {j} ::ₘ R)) (h : ∀ s ∈ R, s.card = 2) :
    ∃ x : Wire E, M = x.edges ∧ i = x.fst ∧ j = x.last ∧ R = x.inner := by
  induction R using Multiset.strongInductionOn generalizing M i with
  | _ R ih =>
    obtain ⟨N,rfl,es⟩ := t.leaf
    by_cases e : i = j
    · subst i
      obtain ⟨rfl,rfl⟩ := t.pair_leaves
      exact ⟨one j,rfl,rfl,rfl,rfl⟩
    have hi : i ∈ ({j} ::ₘ R).join := by rw [es]; simp
    obtain ⟨s,hs,si⟩ := mem_join.mp (by simpa [e] using hi : i ∈ R.join)
    obtain ⟨k,rfl⟩ := edge_of_pair (h s hs) si
    obtain ⟨D,rfl⟩ := exists_cons_of_mem hs
    have t' : IncTree N ({k} ::ₘ {j} ::ₘ D) := by
      rw [cons_swap ({j} : Multiset E) {i,k}] at t
      exact t.peel
    obtain ⟨x,rfl,rfl',rfl'',rfl'''⟩ := ih D (lt_cons_self _ _) t'
      (fun s hs => h s (by simp [hs]))
    refine ⟨push i x,rfl,rfl,rfl'',?_⟩
    simp [rfl',rfl''']

lemma pair_node {x : Wire E} (s : Multiset E) (hs : s ∈ x.inner) : s.card = 2 := by
  induction x with
  | one => simp at hs
  | push i p ih =>
    rcases mem_cons.mp hs with h|h
    · simp [h]
    · exact ih h

lemma singleton_from_arm (P : Bundle E) (hi : ({i} : Multiset E) ∈ P.nodes) :
    ∃ (p : Wire E) (Q : Bundle E), P = p ::ₘ Q ∧ p.fst = i := by
  rcases mem_add.mp hi with h|h
  · obtain ⟨p,_,hp⟩ := mem_bind.mp h
    simpa using pair_node _ hp
  · obtain ⟨p,hp,eq⟩ := mem_map.mp h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hp
    obtain ⟨Q,rfl⟩ := exists_cons_of_mem hy
    exact ⟨y,Q,rfl,by simpa using eq⟩

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset

variable {E : Type} {M A B : Multiset E} {R : Multiset (Multiset E)} {i j : E}

open Wire

def Assembled (M A B : Multiset E) (R : Multiset (Multiset E)) :=
  ∃ (U V : Bundle E) (x : Wire E),
    M = U.edges + V.edges + x.edges ∧ A = x.fst ::ₘ U.ends ∧ B = x.last ::ₘ V.ends ∧
    R = U.nodes + V.nodes + x.inner

lemma Assembled.turn (h : Assembled M A B R) : Assembled M B A R := by
  obtain ⟨U,V,x,rfl,rfl,rfl,rfl⟩ := h
  exact ⟨V,U,x.rev,by simp [add_comm],by simp,by simp,by simp [add_comm]⟩

lemma Assembled.hub (h : Assembled M A B R) (i : E) :
    Assembled (i ::ₘ M) (i ::ₘ A) B ({i} ::ₘ R) := by
  obtain ⟨U,V,x,rfl,rfl,rfl,rfl⟩ := h
  refine ⟨one i ::ₘ U,V,x,?_,?_,rfl,?_⟩
  · simp [Bundle.edges]
  · simp only [Bundle.ends,map_cons,last];exact cons_swap _ _ _
  · simp [Bundle.nodes,Bundle.inner,Bundle.tips]

lemma nodes_push (U : Bundle E) (p : Wire E) (i : E) :
    Bundle.nodes (push i p ::ₘ U) =
      {i} ::ₘ {i,p.fst} ::ₘ (p.inner+U.inner+U.tips.map (fun a => ({a} : Multiset E))) := by
  simp only [Bundle.nodes,Bundle.inner,Bundle.tips,cons_bind,Wire.inner,cons_add,map_cons,fst_push,add_cons]

lemma separate_arm (U : Bundle E) (i : E) (h : ({i} : Multiset E) ∈ U.nodes) :
    ∃ (D : Multiset (Multiset E)) (W : E → Bundle E), U.nodes = {i} ::ₘ D ∧
    ∀ j, (W j).nodes = {j} ::ₘ {j,i} ::ₘ D ∧ (W j).edges = j ::ₘ U.edges ∧
      (W j).ends = U.ends := by
  obtain ⟨p,Q,rfl,rfl⟩ := singleton_from_arm U h
  refine ⟨p.inner+Q.inner+Q.tips.map (fun a => ({a} : Multiset E)),fun j => push j p ::ₘ Q,?_,?_⟩
  · simp [Bundle.nodes,Bundle.inner,Bundle.tips]
  · intro j
    exact ⟨nodes_push Q p j,by simp [Bundle.edges],by simp [Bundle.ends]⟩

lemma Assembled.extend (h : Assembled M A B ({j} ::ₘ R)) (i : E) :
    Assembled (i ::ₘ M) A B ({i} ::ₘ {i,j} ::ₘ R) := by
  obtain ⟨U,V,x,rfl,rfl,rfl,e⟩ := h
  have hmem : ({j} : Multiset E) ∈ U.nodes+V.nodes+x.inner := by rw [← e];simp
  rcases mem_add.mp hmem with h|h
  · rcases mem_add.mp h with h|h
    · obtain ⟨D,W,hD,hw⟩ := separate_arm U j h
      obtain ⟨n,g,f⟩ := hw i
      rw [hD,cons_add,cons_add,cons_inj_right] at e
      exact ⟨W i,V,x,by rw [g,cons_add,cons_add],by rw [f],rfl,by simp [e,n]⟩
    · obtain ⟨D,W,hD,hw⟩ := separate_arm V j h
      obtain ⟨n,g,f⟩ := hw i
      rw [hD,add_cons,cons_add,cons_inj_right] at e
      exact ⟨U,W i,x,by rw [g,add_cons,cons_add],rfl,by rw [f],by simp [e,n]⟩
  · simpa using pair_node _ h

lemma decompose (M A B : Multiset E) (R : Multiset (Multiset E)) (t : IncTree M (A ::ₘ B ::ₘ R))
    (h : ∀ s ∈ R, s.card ≤ 2) : Assembled M A B R := by
  induction M using Multiset.strongInductionOn generalizing A B R with
  | _ M ih =>
    by_cases hs : ∀ s ∈ R, s.card = 2
    · obtain ⟨ha,hb⟩ := path_ends t hs
      obtain ⟨i,rfl⟩ := card_eq_one.mp ha
      obtain ⟨j,rfl⟩ := card_eq_one.mp hb
      obtain ⟨x,rfl,rfl,rfl,rfl⟩ := lone_path t hs
      exact ⟨0,0,x,by simp [Bundle.edges],rfl,rfl,by simp [Bundle.nodes,Bundle.inner,Bundle.tips]⟩
    push Not at hs
    obtain ⟨s,hs,hn⟩ := hs
    have ho := t.degree_lower s hs
    obtain ⟨i,rfl⟩ := card_eq_one.mp (by specialize h s hs;omega : s.card = 1)
    obtain ⟨D,rfl⟩ := exists_cons_of_mem hs
    have hh : ∀ s ∈ D, s.card ≤ 2 := fun s hs => h s (by simp [hs])
    rw [cons_swap B {i},cons_swap A {i}] at t
    obtain ⟨N,rfl,hi⟩ := t.leaf
    have hi' : i ∈ (A ::ₘ B ::ₘ D).join := by rw [hi];simp
    simp only [join_cons,mem_add] at hi'
    rcases hi' with hA|hB|hD
    · obtain ⟨C,rfl⟩ := exists_cons_of_mem hA
      exact (ih N (lt_cons_self _ _) C B D t.peel hh).hub i
    · obtain ⟨C,rfl⟩ := exists_cons_of_mem hB
      rw [cons_swap A (i ::ₘ C)] at t
      exact ((ih N (lt_cons_self _ _) C A D t.peel hh).hub i).turn
    obtain ⟨s,hs,si⟩ := mem_join.mp hD
    have h2 := hh s hs
    obtain ⟨D',rfl⟩ := exists_cons_of_mem hs
    rw [cons_swap B s,cons_swap A s] at t
    obtain ⟨C,rfl⟩ := exists_cons_of_mem si
    have nt := t.peel
    obtain ⟨j,rfl⟩ := card_eq_one.mp (show C.card = 1 by
      have h1 := nt.nonempty₂.1
      rw [card_cons] at h2;omega)
    rw [cons_swap {j} A,cons_swap {j} B] at nt
    exact (ih N (lt_cons_self _ _) A B _ nt (by
      intro s hs; rcases mem_cons.mp hs with rfl|h'
      · simp
      · exact hh _ (by simp [h']))).extend i

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset

variable {E : Type} {A B : Multiset E} {f g : E → ℕ}

lemma patch (h : (A+B).Nodup) (f g : E → ℕ) :
    ∃ r : E → ℕ, (∀ i ∈ A, r i = f i) ∧ (∀ i ∈ B, r i = g i) := by
  classical
  refine ⟨fun i => if i ∈ A then f i else g i, fun i hi => if_pos hi, fun i hi => if_neg ?_⟩
  intro hi'
  exact disjoint_left.mp (nodup_add.mp h).2.2 hi' hi

lemma Wire.equal_on (p : Wire E) (h : ∀ i ∈ p.edges, f i = g i) :
    p.relabel f = p.relabel g := by
  induction p with
  | one i => simp [h i (by simp)]
  | push i p ih => simp [h i (by simp),ih (fun j hj => h j (by simp [hj]))]

lemma Wire.place (p : Wire E) (q : Wire ℕ) (d : p.edges.Nodup) (e : p.len = q.len) :
    ∃ f : E → ℕ, p.relabel f = q := by
  induction p generalizing q with
  | one i =>
    cases q with
    | one j => exact ⟨fun _ => j,rfl⟩
    | push _ q => have := q.pos;simp at e;omega
  | push i p ih =>
    cases q with
    | one j => have := p.pos;simp at e;omega
    | push j q =>
      obtain ⟨f,hf⟩ := ih q (nodup_cons.mp d).2 (by simpa using e)
      obtain ⟨g,hi,hg⟩ := patch (show (({i} : Multiset E)+p.edges).Nodup by simpa using d)
        (fun _ => j) f
      exact ⟨g,by simp [p.equal_on hg,hf,hi i (by simp)]⟩

namespace Bundle

lemma equal_on (U : Bundle E) (h : ∀ i ∈ U.edges, f i = g i) :
    U.map (Wire.relabel f) = U.map (Wire.relabel g) :=
  map_congr rfl (fun p hp => p.equal_on fun i hi => h i (mem_bind.mpr ⟨p,hp,hi⟩))

lemma place (U : Bundle E) (V : Bundle ℕ) (d : U.edges.Nodup) (e : U.shape = V.shape) :
    ∃ f : E → ℕ, U.map (Wire.relabel f) = V := by
  induction U using Multiset.induction_on generalizing V with
  | empty =>
    have h := congrArg Multiset.card e
    exact ⟨fun _ => 0,by simpa using (show V = 0 by simpa using h.symm).symm⟩
  | cons p U ih =>
    have hp : p.len ∈ V.shape := by rw [← e];simp [shape]
    obtain ⟨q,hq,eq⟩ := mem_map.mp hp
    obtain ⟨W,rfl⟩ := exists_cons_of_mem hq
    have dn : (p.edges + edges U).Nodup := by simpa [edges] using d
    obtain ⟨f,hf⟩ := p.place q (nodup_add.mp dn).1 eq.symm
    obtain ⟨g,hg⟩ := ih W (nodup_add.mp dn).2.1 (by simpa [shape,eq] using e)
    obtain ⟨r,hr,hs⟩ := patch dn f g
    exact ⟨r,by rw [map_cons,p.equal_on hr,equal_on U hs,hf,hg]⟩

lemma place_three (U V : Bundle E) (x : Wire E) (A B : Bundle ℕ) (y : Wire ℕ)
    (d : (U.edges+V.edges+x.edges).Nodup)
    (hu : U.shape = A.shape) (hv : V.shape = B.shape) (hx : x.len = y.len) :
    ∃ f : E → ℕ, U.map (Wire.relabel f) = A ∧ V.map (Wire.relabel f) = B ∧
      x.relabel f = y := by
  have d' := (nodup_add.mp d).1
  obtain ⟨u,eu⟩ := U.place A (nodup_add.mp d').1 hu
  obtain ⟨v,ev⟩ := V.place B (nodup_add.mp d').2.1 hv
  obtain ⟨w,ew⟩ := x.place y (nodup_add.mp d).2.1 hx
  obtain ⟨g,gu,gv⟩ := patch d' u v
  obtain ⟨r,rg,rw⟩ := patch d g w
  exact ⟨r,(U.equal_on (fun i hi => (rg i (mem_add.mpr (.inl hi))).trans (gu i hi))).trans eu,
    (V.equal_on (fun i hi => (rg i (mem_add.mpr (.inr hi))).trans (gv i hi))).trans ev,
    (x.equal_on rw).trans ew⟩

end Bundle

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset

abbrev Bag := Multiset ℕ
abbrev Arms := Bundle ℕ

def Wire.scores (x : Wire ℕ) : Bag := x.inner.map Multiset.sum
def Bundle.scores (U : Arms) : Bag := U.inner.map Multiset.sum

@[simp] lemma scores_one (i : ℕ) : (Wire.one i).scores = 0 := by simp [Wire.scores]
@[simp] lemma scores_push (i : ℕ) (x : Wire ℕ) :
    (Wire.push i x).scores = (i+x.fst) ::ₘ x.scores := by simp [Wire.scores]
@[simp] lemma scores_tail (i : ℕ) (x : Wire ℕ) :
    (x.tailAdd i).scores = (x.last+i) ::ₘ x.scores := by simp [Wire.scores]
@[simp] lemma scores_rev (x : Wire ℕ) : x.rev.scores = x.scores := by simp [Wire.scores]

structure Part where
  u : Arms
  v : Arms
  x : Arms

namespace Part

def leftArm (p : Wire ℕ) : Part := ⟨{p},0,0⟩
def rightArm (p : Wire ℕ) : Part := ⟨0,{p},0⟩
def bridge (p : Wire ℕ) : Part := ⟨0,0,{p}⟩

def blank : Part := ⟨0,0,0⟩
instance : Add Part := ⟨fun A B => ⟨A.u+B.u,A.v+B.v,A.x+B.x⟩⟩

def labels (A : Part) : Bag := A.u.edges + A.v.edges + A.x.edges
def tips (A : Part) : Bag := A.u.tips + A.v.tips
def scores (A : Part) : Bag := A.u.scores + A.v.scores + A.x.scores
def us (A : Part) : Bag := A.u.shape
def vs (A : Part) : Bag := A.v.shape
def xs (A : Part) : Bag := A.x.shape
def a (A : Part) : ℕ := A.u.ends.sum + A.x.tips.sum
def b (A : Part) : ℕ := A.v.ends.sum + A.x.ends.sum

@[simp] lemma add_u (A B : Part) : (A+B).u = A.u+B.u := rfl
@[simp] lemma add_v (A B : Part) : (A+B).v = A.v+B.v := rfl
@[simp] lemma add_x (A B : Part) : (A+B).x = A.x+B.x := rfl

@[simp] lemma add_labels (A B : Part) : (A+B).labels = A.labels+B.labels := by
  simp [labels,Bundle.edges]; ac_rfl
@[simp] lemma add_tips (A B : Part) : (A+B).tips = A.tips+B.tips := by
  simp [tips,Bundle.tips]; ac_rfl
@[simp] lemma add_scores (A B : Part) : (A+B).scores = A.scores+B.scores := by
  simp [scores,Bundle.scores,Bundle.inner]; ac_rfl
@[simp] lemma add_us (A B : Part) : (A+B).us = A.us+B.us := by simp [us,Bundle.shape]
@[simp] lemma add_vs (A B : Part) : (A+B).vs = A.vs+B.vs := by simp [vs,Bundle.shape]
@[simp] lemma add_xs (A B : Part) : (A+B).xs = A.xs+B.xs := by simp [xs,Bundle.shape]
@[simp] lemma add_a (A B : Part) : (A+B).a = A.a+B.a := by
  simp [a,Bundle.tips,Bundle.ends]; omega
@[simp] lemma add_b (A B : Part) : (A+B).b = A.b+B.b := by
  simp [b,Bundle.ends]; omega

end Part

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset

namespace Part

@[simp] lemma leftArm_labels (p : Wire ℕ) : (leftArm p).labels = p.edges := by
  simp [leftArm,labels,Bundle.edges]
@[simp] lemma leftArm_tips (p : Wire ℕ) : (leftArm p).tips = {p.fst} := by
  simp [leftArm,tips,Bundle.tips]
@[simp] lemma leftArm_scores (p : Wire ℕ) : (leftArm p).scores = p.scores := by
  simp [leftArm,scores,Bundle.scores,Bundle.inner,Wire.scores]
@[simp] lemma leftArm_us (p : Wire ℕ) : (leftArm p).us = {p.len} := by
  simp [leftArm,us,Bundle.shape]
@[simp] lemma leftArm_vs (p : Wire ℕ) : (leftArm p).vs = 0 := by
  simp [leftArm,vs,Bundle.shape]
@[simp] lemma leftArm_xs (p : Wire ℕ) : (leftArm p).xs = 0 := by
  simp [leftArm,xs,Bundle.shape]
@[simp] lemma leftArm_a (p : Wire ℕ) : (leftArm p).a = p.last := by
  simp [leftArm,a,Bundle.tips,Bundle.ends]
@[simp] lemma leftArm_b (p : Wire ℕ) : (leftArm p).b = 0 := by
  simp [leftArm,b,Bundle.ends]

@[simp] lemma rightArm_labels (p : Wire ℕ) : (rightArm p).labels = p.edges := by
  simp [rightArm,labels,Bundle.edges]
@[simp] lemma rightArm_tips (p : Wire ℕ) : (rightArm p).tips = {p.fst} := by
  simp [rightArm,tips,Bundle.tips]
@[simp] lemma rightArm_scores (p : Wire ℕ) : (rightArm p).scores = p.scores := by
  simp [rightArm,scores,Bundle.scores,Bundle.inner,Wire.scores]
@[simp] lemma rightArm_us (p : Wire ℕ) : (rightArm p).us = 0 := by
  simp [rightArm,us,Bundle.shape]
@[simp] lemma rightArm_vs (p : Wire ℕ) : (rightArm p).vs = {p.len} := by
  simp [rightArm,vs,Bundle.shape]
@[simp] lemma rightArm_xs (p : Wire ℕ) : (rightArm p).xs = 0 := by
  simp [rightArm,xs,Bundle.shape]
@[simp] lemma rightArm_a (p : Wire ℕ) : (rightArm p).a = 0 := by
  simp [rightArm,a,Bundle.tips,Bundle.ends]
@[simp] lemma rightArm_b (p : Wire ℕ) : (rightArm p).b = p.last := by
  simp [rightArm,b,Bundle.ends]

@[simp] lemma bridge_labels (p : Wire ℕ) : (bridge p).labels = p.edges := by
  simp [bridge,labels,Bundle.edges]
@[simp] lemma bridge_tips (p : Wire ℕ) : (bridge p).tips = 0 := by
  simp [bridge,tips,Bundle.tips]
@[simp] lemma bridge_scores (p : Wire ℕ) : (bridge p).scores = p.scores := by
  simp [bridge,scores,Bundle.scores,Bundle.inner,Wire.scores]
@[simp] lemma bridge_us (p : Wire ℕ) : (bridge p).us = 0 := by
  simp [bridge,us,Bundle.shape]
@[simp] lemma bridge_vs (p : Wire ℕ) : (bridge p).vs = 0 := by
  simp [bridge,vs,Bundle.shape]
@[simp] lemma bridge_xs (p : Wire ℕ) : (bridge p).xs = {p.len} := by
  simp [bridge,xs,Bundle.shape]
@[simp] lemma bridge_a (p : Wire ℕ) : (bridge p).a = p.fst := by
  simp [bridge,a,Bundle.tips,Bundle.ends]
@[simp] lemma bridge_b (p : Wire ℕ) : (bridge p).b = p.last := by
  simp [bridge,b,Bundle.ends]

@[simp] lemma blank_labels : blank.labels = 0 := by
  simp [blank,labels,Bundle.edges]
@[simp] lemma blank_tips : blank.tips = 0 := by
  simp [blank,tips,Bundle.tips]
@[simp] lemma blank_scores : blank.scores = 0 := by
  simp [blank,scores,Bundle.scores,Bundle.inner,Wire.scores]
@[simp] lemma blank_us : blank.us = 0 := by
  simp [blank,us,Bundle.shape]
@[simp] lemma blank_vs : blank.vs = 0 := by
  simp [blank,vs,Bundle.shape]
@[simp] lemma blank_xs : blank.xs = 0 := by
  simp [blank,xs,Bundle.shape]
@[simp] lemma blank_a : blank.a = 0 := by
  simp [blank,a,Bundle.tips,Bundle.ends]
@[simp] lemma blank_b : blank.b = 0 := by
  simp [blank,b,Bundle.ends]

end Part

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset

def numbers (n : ℕ) : Bag := (Multiset.range n).map Nat.succ
@[simp] lemma numbers_zero : numbers 0 = 0 := by simp [numbers]
@[simp] lemma numbers_succ (n : ℕ) : numbers (n+1) = (n+1) ::ₘ numbers n := by
  simp [numbers,range_succ]
@[simp] lemma numbers_card (n : ℕ) : (numbers n).card = n := by simp [numbers]
lemma numbers_dup (n : ℕ) : (numbers n).Nodup := (nodup_range _).map Nat.succ_injective
@[simp] lemma mem_numbers {i n : ℕ} : i ∈ numbers n ↔ 1 ≤ i ∧ i ≤ n := by
  cases i <;> simp [numbers,mem_range] <;> omega

/- A row of four counters.  The labels used at a step come from the
   increments of l, h, z, r.  The three possible sums on internal vertices
   lie in the corresponding increments of l+h, r+z, h+z. -/
structure Post where
  l : ℕ
  h : ℕ
  z : ℕ
  r : ℕ

def Post.stock (w : Post) := numbers w.l + numbers w.h + numbers w.z + numbers w.r

structure Band (a b : ℕ) (L : Bag) : Prop where
  le : a ≤ b
  distinct : L.Nodup
  bound : ∀ i ∈ L, a < i ∧ i ≤ b

namespace Band

variable {a b c d i : ℕ} {L M : Bag}

lemma empty (h : a ≤ b) : Band a b 0 := ⟨h,by simp,by simp⟩
lemma single (h : a < i) (g : i ≤ b) : Band a b {i} := ⟨by omega,by simp,by simpa using And.intro h g⟩
lemma add (h : Band a b L) (k : Band b c M) : Band a c (L+M) := by
  refine ⟨h.le.trans k.le,nodup_add.mpr ⟨h.distinct,k.distinct,disjoint_left.mpr ?_⟩,?_⟩
  · intro i hi hi'
    exact (k.bound _ hi').1.not_ge (h.bound _ hi).2
  intro i hi
  rcases mem_add.mp hi with hi|hi
  · exact ⟨(h.bound _ hi).1,(h.bound _ hi).2.trans k.le⟩
  · exact ⟨h.le.trans_lt (k.bound _ hi).1,(k.bound _ hi).2⟩
lemma widen (h : Band b c L) (l : a ≤ b) (r : c ≤ d) : Band a d L :=
  ⟨l.trans (h.le.trans r),h.distinct,fun i hi =>
    ⟨l.trans_lt (h.bound i hi).1,(h.bound i hi).2.trans r⟩⟩
lemma cons (h : Band a b L) (l : b < i) (r : i ≤ c) : Band a c (i ::ₘ L) := by
  rw [← singleton_add,add_comm]
  exact h.add (single l r)
lemma cons_left (h : Band b c L) (l : a < i) (r : i ≤ b) : Band a c (i ::ₘ L) := by
  simpa using (single l r).add h

end Band

structure Frame (W : Part) (x y : Post) : Prop where
  stock : W.labels + x.stock = y.stock
  cuts : ∃ L M H : Bag, W.scores = L + M + H ∧
    Band (x.l+x.h) (y.l+y.h) L ∧ Band (x.r+x.z) (y.r+y.z) M ∧ Band (x.h+x.z) (y.h+y.z) H

def Clear (W : Part) (t : ℕ) :=
  (∀ i ∈ W.tips, i ≤ t) ∧ ∀ i ∈ W.scores, t < i

namespace Frame
variable {T W : Part} {x y z : Post} {t : ℕ}

lemma empty (x : Post) : Frame Part.blank x x :=
  ⟨by simp,0,0,0,by simp,Band.empty le_rfl,Band.empty le_rfl,Band.empty le_rfl⟩

lemma append (h : Frame T x y) (k : Frame W y z) : Frame (T+W) x z := by
  refine ⟨?_,?_⟩
  · rw [Part.add_labels,add_comm T.labels,add_assoc,h.stock,k.stock]
  obtain ⟨A,B,C,eq,ha,hb,hc⟩ := h.cuts
  obtain ⟨D,E,F,eq',hd,he,hf⟩ := k.cuts
  refine ⟨A+D,B+E,C+F,?_,ha.add hd,hb.add he,hc.add hf⟩
  rw [Part.add_scores,eq,eq'];ac_rfl

lemma merge (h : Frame T x y) (l : y.l+y.h ≤ x.r+x.z) (r : y.r+y.z ≤ x.h+x.z) :
    Band (x.l+x.h) (y.h+y.z) T.scores := by
  obtain ⟨A,B,C,eq,ha,hb,hc⟩ := h.cuts
  rw [eq]
  exact ((ha.widen le_rfl l).add (hb.widen le_rfl r)).add hc

end Frame

lemma Clear.append {T W : Part} {t : ℕ} (h : Clear T t) (k : Clear W t) : Clear (T+W) t := by
  simp only [Clear, Part.add_tips,Part.add_scores,mem_add]
  exact ⟨fun i hi => hi.elim (h.1 i) (k.1 i),fun i hi => hi.elim (h.2 i) (k.2 i)⟩

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset

/-- Bands used for alternating paths with no reversal of the last two labels. -/
structure Strip (T : Part) (x y : Post) : Prop where
  low : x.l ≤ y.l
  high : x.h ≤ y.h
  above : x.z ≤ y.z
  same : x.r = y.r
  stock : T.labels + x.stock = y.stock
  tips : ∀ i ∈ T.tips, i ≤ y.l
  sep : ∃ A B : Bag, T.scores = A + B ∧
    Band (x.l+x.h) (y.l+y.h) A ∧ Band (x.h+x.z) (y.h+y.z) B ∧
    (x.z = y.z → B = 0)

namespace Strip
open Part
variable {T W : Part} {x y z : Post}

lemma empty (x : Post) : Strip blank x x :=
  ⟨le_rfl,le_rfl,le_rfl,rfl,by simp,by simp,0,0,by simp,Band.empty le_rfl,Band.empty le_rfl,
    fun _ => rfl⟩

lemma append (h : Strip T x y) (k : Strip W y z) : Strip (T+W) x z := by
  refine ⟨h.low.trans k.low,h.high.trans k.high,h.above.trans k.above,h.same.trans k.same,
    ?_,?_,?_⟩
  · rw [add_labels, add_comm T.labels,add_assoc,h.stock,k.stock]
  · intro i hi
    rw [add_tips,mem_add] at hi
    exact hi.elim (fun t => (h.tips i t).trans k.low) (k.tips i)
  obtain ⟨A,B,e,ha,hb,h0⟩ := h.sep
  obtain ⟨C,D,f,hc,hd,k0⟩ := k.sep
  refine ⟨A+C,B+D,?_,ha.add hc,hb.add hd,?_⟩
  · rw [add_scores,e,f];ac_rfl
  intro e
  have := h.above
  have := k.above
  rw [h0 (by omega),k0 (by omega),add_zero]

lemma regular (h : Strip T x y) (e : x.z = y.z) :
    Band (x.l+x.h) (y.l+y.h) T.scores := by
  obtain ⟨A,B,ea,ha,_,hb⟩ := h.sep
  rwa [ea,hb e,add_zero]

lemma frame (h : Strip T x y) : Frame T x y := by
  obtain ⟨A,B,e,ha,hb,_⟩ := h.sep
  refine ⟨h.stock,A,0,B,by rw [e,add_zero],ha,Band.empty ?_,hb⟩
  rw [h.same]; exact Nat.add_le_add_left h.above _

end Strip

def cells (x y : Post) := numbers x.l + numbers x.h + numbers y.z + numbers y.r

structure Fits (P : Part) (t k m : ℕ) : Prop where
  labels : P.labels = numbers m
  tips : ∀ i ∈ P.tips, i ≤ t
  sums : Band t k P.scores

def Strong (P : Part) := ∃ t k m, Fits P t k m ∧ k < P.a ∧ k < P.b ∧ P.a ≠ P.b ∧
  (P.us.card < P.vs.card → P.a < P.b) ∧ (P.vs.card < P.us.card → P.b < P.a)

def CanLabel (U V : Bag) (X : ℕ) :=
  ∃ P : Part, P.us = U ∧ P.vs = V ∧ P.xs = {X} ∧ Strong P

lemma solve_order {P : Part} {t k m X : ℕ} {U V : Bag} (s : Fits P t k m)
    (hu : P.us = U) (hv : P.vs = V) (hx : P.xs = {X}) (c : V.card ≤ U.card)
    (b : k < P.b) (a : P.b < P.a) : CanLabel U V X := by
  refine ⟨P,hu,hv,hx,t,k,m,s,lt_trans b a,b,a.ne',?_,fun _ => a⟩
  rw [hu,hv];omega

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset

open Wire

structure Zig (p : Wire ℕ) (a b c d : ℕ) : Prop where
  stock : p.edges + (numbers a + numbers b) = numbers c + numbers d
  len : p.len + (a+b) = c+d
  scores : Band (a+b) (c+d) p.scores

lemma Zig.rev {p : Wire ℕ} {a b c d : ℕ} (h : Zig p a b c d) : Zig p.rev a b c d := by
  exact ⟨by simpa using h.stock,by simpa using h.len,by simpa using h.scores⟩
lemma Zig.swap {p : Wire ℕ} {a b c d : ℕ} (h : Zig p a b c d) : Zig p b a d c := by
  constructor
  · rw [add_comm (numbers b),add_comm (numbers d),h.stock]
  · have := h.len;omega
  · rw [add_comm b,add_comm d];exact h.scores
lemma Zig.next {p : Wire ℕ} {a b c d : ℕ} (h : Zig p a b c d) (e : p.last = c) :
    Zig (p.tailAdd (d+1)) a b c (d+1) := by
  constructor
  · simp [h.stock]
  · have := h.len; rw [len_tail];omega
  · rw [scores_tail,e]; exact h.scores.cons (by omega) le_rfl

lemma zig_odd (a b t : ℕ) : ∃ p : Wire ℕ, Zig p a b (a+t+1) (b+t) ∧
    p.fst = a+1 ∧ p.last = a+t+1 ∧ p.len = 2*t+1 := by
  induction t with
  | zero =>
    exact ⟨one (a+1),⟨by simp,by simp <;> omega,by simp; exact Band.empty (by omega)⟩,
      rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨p,z,h,g,e⟩ := ih
    have k := z.next g
    have k' := (k.swap.next (by simp)).swap
    refine ⟨_,k',by simp [h],by simp <;> omega,by simp [e];omega⟩

lemma zig_even (a b t : ℕ) (ht : 0 < t) :
    ∃ p : Wire ℕ, Zig p a b (a+t) (b+t) ∧ p.fst = a+1 ∧ p.last = b+t ∧ p.len = 2*t := by
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨p,h,u,v,w⟩ := zig_odd a b t
    exact ⟨_,h.next v,by simp [u],by simp <;> omega,by simp [w];omega⟩

variable {l h r z a b : ℕ} {p : Wire ℕ} {P : Part}

lemma stock_eq (e : P.labels = p.edges) (hz : Zig p l h a b) :
    P.labels + (Post.mk l h z r).stock = (Post.mk a b z r).stock := by
  simp only [Post.stock,e,← add_assoc,hz.stock]

lemma plain (e : P.labels = p.edges) (k : P.scores = p.scores)
    (u : ∀ i ∈ P.tips, i ≤ a) (hz : Zig p l h a b) (l' : l ≤ a) (h' : h ≤ b) :
    Strip P ⟨l,h,z,r⟩ ⟨a,b,z,r⟩ :=
  ⟨l',h',le_rfl,rfl,stock_eq e hz,u,p.scores,0,by rw [k,add_zero],hz.scores,
    Band.empty (by dsimp;omega),fun _ => rfl⟩

lemma raised (e : P.labels = (z+1) ::ₘ p.edges)
    (k : P.scores = (p.last + (z+1)) ::ₘ p.scores)
    (u : ∀ i ∈ P.tips, i ≤ a) (hz : Zig p l h a b) (l' : l ≤ a) (h' : h ≤ b)
    (g : p.last = b) : Strip P ⟨l,h,z,r⟩ ⟨a,b,z+1,r⟩ := by
  refine ⟨l',h',Nat.le_succ _,rfl,?_,u,p.scores,{b+(z+1)},?_,hz.scores,?_,?_⟩
  · simp only [Post.stock,e,numbers_succ,cons_add,add_cons,← add_assoc]
    rw [add_assoc p.edges (numbers l),hz.stock]
  · rw [k,g,add_comm p.scores,singleton_add]
  · exact Band.single (by dsimp;omega) le_rfl
  · dsimp;omega

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset

open Part Wire
def ev (s : Bag) := s.map (fun k => 2*k)
def odds (s : Bag) := s.map (fun k => 2*k+1)
def ones (s : ℕ) : Bag := Multiset.replicate s 1
def Pos (s : Bag) := ∀ i ∈ s, 0 < i
@[simp] lemma ev_add (s t : Bag) : ev (s+t) = ev s + ev t := by simp [ev]
@[simp] lemma od_add (s t : Bag) : odds (s+t) = odds s + odds t := by simp [odds]
@[simp] lemma ev_card (s : Bag) : (ev s).card = s.card := card_map _ _
@[simp] lemma od_card (s : Bag) : (odds s).card = s.card := card_map _ _
@[simp] lemma ones_card (n : ℕ) : (ones n).card = n := by simp [ones]
lemma ones_add (i j : ℕ) : ones (i+j) = ones i + ones j := by simp [ones,replicate_add]
@[simp] lemma ones_zero : ones 0 = 0 := rfl
@[simp] lemma odds_zero : odds 0 = 0 := rfl
@[simp] lemma ev_zero : ev 0 = 0 := rfl
lemma Pos.size {s : Bag} (h : Pos s) : s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    have hi := h i (by simp)
    have hh := ih (fun j hj => h _ (by simp [hj]))
    rw [card_cons,sum_cons];omega

lemma one_batch (l h z r n : ℕ) :
    ∃ W, Strip W ⟨l,h,z,r⟩ ⟨l+n,h,z,r⟩ ∧ W.us = ones n ∧ W.vs = 0 ∧ W.xs = 0 ∧
      W.b = 0 ∧ 2*W.a = n*(2*l+n+1) := by
  induction n with
  | zero => exact ⟨blank,Strip.empty _,by simp⟩
  | succ n ih =>
    obtain ⟨T,st,us,vs,xs,b,a⟩ := ih
    let W := leftArm (one (l+n+1))
    have f : Strip W ⟨l+n,h,z,r⟩ ⟨l+n+1,h,z,r⟩ := by
      refine ⟨by simp,le_rfl,le_rfl,rfl,by simp [Post.stock,W],by simp [W],
        0,0,by simp [W],Band.empty ?_,Band.empty le_rfl,fun _ => rfl⟩
      dsimp;omega
    refine ⟨_,st.append f,?_,by simp [W,vs],by simp [W,xs],by simp [W,b],?_⟩
    · simp [W,us,ones_add,ones]; rw [add_comm,singleton_add]
    · simp [W]; nlinarith

lemma v_odd_batch (l h z r : ℕ) (D : Bag) :
    ∃ W, Strip W ⟨l,h,z,r⟩ ⟨l+D.sum+D.card,h+D.sum,z,r⟩ ∧
      W.us = 0 ∧ W.vs = odds D ∧ W.xs = 0 ∧ W.a = 0 ∧
      D.card*(l+1) ≤ W.b ∧ W.b ≤ D.card*(l+D.sum+D.card) ∧
      (D.card = 1 → W.b = l+1) := by
  induction D using Multiset.induction_on generalizing l h with
  | empty => exact ⟨blank,by simpa using Strip.empty ⟨l,h,z,r⟩,by simp⟩
  | cons i D ih =>
    obtain ⟨p,hp,u,v,w⟩ := zig_odd l h i
    let B := rightArm p.rev
    have f : Strip B ⟨l,h,z,r⟩ ⟨l+i+1,h+i,z,r⟩ :=
      plain (rightArm_labels _) (rightArm_scores _) (by simp [v,B]) hp.rev (by omega) (by omega)
    obtain ⟨T,st,a,b,c,e,g,k,_⟩ := ih (l+i+1) (h+i)
    have ff := f.append st
    rw [show l+i+1+D.sum+D.card = l+(i ::ₘ D).sum+(i ::ₘ D).card by
      rw [sum_cons,card_cons];omega,show h+i+D.sum=h+(i ::ₘ D).sum by rw [sum_cons];omega] at ff
    refine ⟨_,ff,by simp [B,a],?_,by simp [B,c],by simp [B,e],?_,?_,?_⟩
    · simp [B,b,odds,w]
    · simp only [add_b,B,rightArm_b,last_rev,u,card_cons];nlinarith
    · simp only [add_b,B,rightArm_b,last_rev,u,card_cons,sum_cons];nlinarith [Nat.zero_le D.sum,Nat.zero_le D.card]
    · intro hh
      have q : D = 0 := by simpa using hh
      subst D
      have eq : T.b = 0 := by simpa using k
      simp [B,u,eq]

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset

open Part Wire

lemma v_even_batch (l h z r : ℕ) (D : Bag) (d : Pos D) :
    ∃ W, Strip W ⟨l,h,z,r⟩ ⟨l+D.sum,h+D.sum,z,r⟩ ∧
      W.us = 0 ∧ W.vs = ev D ∧ W.xs = 0 ∧ W.a = 0 ∧
      D.card*(h+1) ≤ W.b ∧ W.b ≤ D.card*(h+D.sum) := by
  induction D using Multiset.induction_on generalizing l h with
  | empty => exact ⟨blank,by simpa using Strip.empty ⟨l,h,z,r⟩,by simp⟩
  | cons i D ih =>
    have ip := d i (by simp)
    obtain ⟨p,hp,u,v,w⟩ := zig_even h l i ip
    let B := rightArm p.rev
    have f : Strip B ⟨l,h,z,r⟩ ⟨l+i,h+i,z,r⟩ :=
      plain (rightArm_labels _) (rightArm_scores _) (by simp [v,B]) hp.swap.rev
        (by omega) (by omega)
    obtain ⟨T,st,a,b,c,e,g,k⟩ := ih (l+i) (h+i) (fun j hj => d _ (by simp [hj]))
    have ff := f.append st
    rw [show l+i+D.sum=l+(i ::ₘ D).sum by rw [sum_cons];omega,
        show h+i+D.sum=h+(i ::ₘ D).sum by rw [sum_cons];omega] at ff
    refine ⟨_,ff,by simp [B,a],?_,by simp [B,c],by simp [B,e],?_,?_⟩
    · simp [B,b,ev,w]
    · simp only [add_b,B,rightArm_b,last_rev,u,card_cons];nlinarith
    · simp only [add_b,B,rightArm_b,last_rev,u,card_cons,sum_cons]
      nlinarith [Nat.zero_le D.sum]

lemma u_even_batch (l h z r : ℕ) (D : Bag) (d : Pos D) :
    ∃ W, Strip W ⟨l,h,z,r⟩ ⟨l+D.sum,h+D.sum,z,r⟩ ∧
      W.us = ev D ∧ W.vs = 0 ∧ W.xs = 0 ∧ W.b = 0 ∧
      D.card*(h+1) ≤ W.a ∧ W.a ≤ D.card*(h+D.sum) ∧
      (0 < D.card → D.card*(h+1)+D.sum ≤ W.a + 1) := by
  induction D using Multiset.induction_on generalizing l h with
  | empty => exact ⟨blank,by simpa using Strip.empty ⟨l,h,z,r⟩,by simp⟩
  | cons i D ih =>
    have ip := d i (by simp)
    obtain ⟨T,st,a,b,c,e,g,k,_⟩ := ih l h (fun j hj => d _ (by simp [hj]))
    obtain ⟨p,hp,u,v,w⟩ := zig_even (l+D.sum) (h+D.sum) i ip
    let B := leftArm p
    have f : Strip B ⟨l+D.sum,h+D.sum,z,r⟩ ⟨l+D.sum+i,h+D.sum+i,z,r⟩ :=
      plain (leftArm_labels _) (leftArm_scores _) (by simp [B,u];omega) hp
        (by omega) (by omega)
    have ff := st.append f
    rw [show l+D.sum+i=l+(i ::ₘ D).sum by rw [sum_cons];omega,
        show h+D.sum+i=h+(i ::ₘ D).sum by rw [sum_cons];omega] at ff
    refine ⟨_,ff,?_,by simp [B,b],by simp [B,c],by simp [B,e],?_,?_,?_⟩
    · simp [B,a,ev,w]; rw [add_comm,singleton_add]
    · simp only [add_a,B,leftArm_a,v,card_cons];nlinarith [Nat.zero_le D.sum]
    · simp only [add_a,B,leftArm_a,v,card_cons,sum_cons];nlinarith
    · simp only [add_a,B,leftArm_a,v,card_cons,sum_cons];intro;nlinarith

lemma u_odd_batch (l h z r : ℕ) (D : Bag) (d : Pos D) :
    ∃ W, Strip W ⟨l,h,z,r⟩ ⟨l+D.sum,h+D.sum,z+D.card,r⟩ ∧
      W.us = odds D ∧ W.vs = 0 ∧ W.xs = 0 ∧ W.b = 0 ∧
      2*W.a = D.card*(2*z+D.card+1) := by
  induction D using Multiset.induction_on generalizing l h with
  | empty => exact ⟨blank,by simpa using Strip.empty ⟨l,h,z,r⟩,by simp⟩
  | cons i D ih =>
    have ip := d i (by simp)
    obtain ⟨T,st,a,b,c,e,g⟩ := ih l h (fun j hj => d _ (by simp [hj]))
    obtain ⟨p,hp,u,v,w⟩ := zig_even (l+D.sum) (h+D.sum) i ip
    let B := leftArm (p.tailAdd (z+D.card+1))
    have f : Strip B ⟨l+D.sum,h+D.sum,z+D.card,r⟩ ⟨l+D.sum+i,h+D.sum+i,z+D.card+1,r⟩ :=
      raised (by simp [B] : B.labels = (z+D.card+1) ::ₘ p.edges)
        (by simp [B]) (by simp [B,u];omega) hp (by omega) (by omega) v
    have ff := st.append f
    rw [show l+D.sum+i=l+(i ::ₘ D).sum by rw [sum_cons];omega,
        show h+D.sum+i=h+(i ::ₘ D).sum by rw [sum_cons];omega,
        show z+D.card+1=z+(i ::ₘ D).card by rw [card_cons];omega] at ff
    refine ⟨_,ff,?_,by simp [B,b],by simp [B,c],by simp [B,e],?_⟩
    · simp [B,a,odds,w]; rw [add_comm,singleton_add]
    · simp [B];nlinarith

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset

open Wire Part

structure Spine (n : ℕ) where
  m : ℕ
  i : ℕ
  j : ℕ
  eq : n = 2*m+i+j
  kind : (i = 0 ∧ m = 0 ∧ j = 1) ∨ (i = 1 ∧ (j = 1 ∨ j = 2))

lemma spine {n : ℕ} (pos : 0 < n) : Nonempty (Spine n) := by
  by_cases e : n = 1
  · exact ⟨⟨0,0,1,by omega,Or.inl ⟨rfl,rfl,rfl⟩⟩⟩
  by_cases g : n % 2 = 0
  · exact ⟨⟨(n-2)/2,1,1,by omega,Or.inr ⟨rfl,.inl rfl⟩⟩⟩
  · exact ⟨⟨(n-2)/2,1,2,by omega,Or.inr ⟨rfl,.inr rfl⟩⟩⟩

lemma link_pair (l h z r t : ℕ) :
    ∃ W, Strip W ⟨l,h,z,r⟩ ⟨l+t,h+t+1,z+2,r⟩ ∧ W.us = 0 ∧ W.vs = 0 ∧
      W.xs = {2*t+3} ∧ W.a = z+1 ∧ W.b = z+2 := by
  obtain ⟨p,hp,u,v,w⟩ := zig_odd h l t
  let W := bridge (push (z+1) (p.tailAdd (z+2)))
  refine ⟨W,?_,by simp [W],by simp [W],by simp [W,w],by simp [W],by simp [W]⟩
  refine ⟨by simp,by dsimp;omega,by simp,rfl,?_,by simp [W],?_⟩
  · simp only [Post.stock,W,bridge_labels,edges,edges_tail,Nat.reduceAdd,numbers_succ,
      cons_add,add_cons,← add_assoc]
    have hz := hp.swap.stock
    rw [add_assoc p.edges (numbers l), hz]
    simp [cons_swap (z+1)]
  refine ⟨p.scores,{z+1+(h+1),h+t+1+(z+2)},?_,hp.swap.scores,?_,by dsimp;omega⟩
  · simp only [W,bridge_scores,scores_push,scores_tail,fst_tail,u,v]
    rw [add_comm p.scores];simp
  · dsimp
    exact (Band.single (by omega : z+1+(h+1) < h+t+1+(z+2)) le_rfl).cons_left
      (by omega) le_rfl

lemma link {n : ℕ} (x : Spine n) (l h z r : ℕ) :
    ∃ W, Strip W ⟨l,h,z,r⟩ ⟨l+x.m,h+x.m+x.i,z+x.j,r⟩ ∧ W.us = 0 ∧ W.vs = 0 ∧
      W.xs = {n} ∧ W.b = z+x.j ∧
      ((x.i = 1 ∧ x.j = 1 ∧ W.a = h+x.m+x.i) ∨
       ((x.i = 0 ∨ x.j = 2) ∧ W.a = z+1)) := by
  obtain ⟨m,i,j,e,k⟩ := x
  subst n
  dsimp
  rcases k with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩
  · let W := bridge (one (z+1))
    refine ⟨W,?_,by simp [W]⟩
    exact ⟨le_rfl,le_rfl,by simp,rfl,by simp [W,Post.stock],by simp [W],
      0,0,by simp [W],Band.empty le_rfl,Band.empty (by dsimp;omega),fun _ => rfl⟩
  · obtain ⟨p,hp,u,v,w⟩ := zig_odd h l m
    let W := bridge (push (z+1) p).rev
    have f : Strip W ⟨l,h,z,r⟩ ⟨l+m,h+m+1,z+1,r⟩ := by
      refine ⟨by simp,by dsimp;omega,by simp,rfl,?_,by simp [W],p.scores,{z+1+(h+1)},?_,
        hp.swap.scores,Band.single (by dsimp;omega) (by dsimp;omega),by dsimp;omega⟩
      · simp only [W,bridge_labels,edges_rev,edges,Post.stock,numbers_succ,
          cons_add,add_cons,← add_assoc]
        rw [add_assoc p.edges (numbers l), hp.swap.stock]
        simp
      · simp [W,u,add_comm p.scores];omega
    exact ⟨W,f,by simp [W,v,w]⟩
  · obtain ⟨W,f,a,b,c,u,v⟩ := link_pair l h z r m
    exact ⟨W,f,a,b,by simpa [Nat.add_assoc] using c,v,.inr ⟨.inr rfl,u⟩⟩

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part Wire

lemma boost_even (l h z r t : ℕ) (d : 0 < t) :
    ∃ W, Strip W ⟨l,h,z,r⟩ ⟨l+t,h+t,z,r⟩ ∧
      W.us = 0 ∧ W.vs = {2*t} ∧ W.xs = 0 ∧ W.a = 0 ∧ W.b = h+1 := by
  obtain ⟨p,hp,u,v,w⟩ := zig_even h l t d
  let B := rightArm p.rev
  refine ⟨B,?_,by simp [B,u,w]⟩
  exact plain (rightArm_labels _) (rightArm_scores _) (by simp [v,B]) hp.swap.rev
    (by omega) (by omega)

lemma boost_odd (l h z r t : ℕ) (d : 0 < t) :
    ∃ W, Strip W ⟨l,h,z,r⟩ ⟨l+t,h+t,z+1,r⟩ ∧
      W.us = 0 ∧ W.vs = {2*t+1} ∧ W.xs = 0 ∧ W.a = 0 ∧ W.b = z+1 := by
  obtain ⟨p,hp,u,v,w⟩ := zig_even l h t d
  let B := rightArm (p.tailAdd (z+1))
  refine ⟨B,?_,by simp [B,w]⟩
  exact raised (by simp [B] : B.labels = (z+1) ::ₘ p.edges)
    (by simp [B]) (by simp [B,u];omega) hp (by omega) (by omega) v

lemma plain_odd (l h z r t : ℕ) :
    ∃ W, Strip W ⟨l,h,z,r⟩ ⟨l+t+1,h+t,z,r⟩ ∧
      W.us = {2*t+1} ∧ W.vs = 0 ∧ W.xs = 0 ∧ W.b = 0 ∧ W.a = l+t+1 := by
  obtain ⟨p,hp,u,v,w⟩ := zig_odd l h t
  let B := leftArm p
  refine ⟨B,?_,by simp [B,v,w]⟩
  exact plain (leftArm_labels _) (leftArm_scores _) (by simp [u,B]) hp (by omega) (by omega)

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part

lemma plain_fit {S T : Part} {H K L P m : ℕ}
    (s : Strip S ⟨0,H,K,0⟩ ⟨L,P,m,0⟩) (t : Strip T ⟨L,P,m,0⟩ ⟨H,K,m,0⟩) :
    Fits (S+T) H (P+m) m := by
  have h := s.high
  have k := s.above
  dsimp at h k
  refine ⟨?_,(s.append t).tips,?_⟩
  · have r := (s.append t).stock
    simp only [Post.stock,numbers_zero,zero_add,add_zero] at r
    exact add_right_cancel (r.trans (add_comm _ _))
  obtain ⟨A,B,e,a,b,_⟩ := s.sep
  have c := t.regular rfl
  rw [add_scores,e,add_right_comm]
  simpa using ((a.add c).add b)

lemma frame_fit {F S T Y : Part} {H K R γ β L P m d h z : ℕ}
    (f : Frame F ⟨0,H,K,R⟩ ⟨d,h,z,R+γ⟩) (cf : Clear F (H+β))
    (s : Strip S ⟨d,h,z,R+γ⟩ ⟨L,P,m,R+γ⟩)
    (t : Strip T ⟨L,P,m,R+γ⟩ ⟨R,K,m,R+γ⟩)
    (y : Strip Y ⟨R+γ,K,m,R+γ⟩ ⟨H,K,m,R+γ⟩) (ye : Y.scores = 0)
    (lo : H+β ≤ h) (hi : R+γ+z ≤ H+K) (zz : K ≤ z) :
    Fits (F+S+T+Y) (H+β) (P+m) m := by
  have sl := s.low
  have tl := t.low
  have yl := y.low
  have sh := s.high
  have sz := s.above
  dsimp at sl tl yl sh sz
  have tt := s.append t
  refine ⟨?_,?_,?_⟩
  · have a := (f.append tt.frame).stock
    have b := y.stock
    simp only [Post.stock,zero_add,numbers_zero] at a b
    have as' := show (F+(S+T)).labels + (numbers H + numbers K) =
        numbers K + numbers m + numbers (R+γ) by
      apply add_right_cancel (b := numbers R)
      rw [add_assoc,a];ac_rfl
    have bs' : Y.labels + numbers (R+γ) = numbers H := by
      apply add_right_cancel (b := numbers K+numbers m+numbers (R+γ))
      convert b using 1 <;> ac_rfl
    apply add_right_cancel (b := numbers H+numbers K)
    rw [add_labels,add_labels,add_labels]
    calc
      _ = (F+(S+T)).labels + (numbers H+numbers K) + Y.labels := by
          rw [add_labels,add_labels];ac_rfl
      _ = _ := by rw [as',add_assoc,add_comm (numbers (R+γ)),bs'];ac_rfl
  · simp only [add_tips,mem_add]
    rintro i (((iF|iS)|iT)|iY)
    · exact cf.1 i iF
    · exact (s.tips i iS).trans (by dsimp;omega)
    · exact (t.tips i iT).trans (by dsimp;omega)
    · exact (y.tips i iY).trans (by dsimp;omega)
  obtain ⟨A,B,C,e,ha,hb,hc⟩ := f.cuts
  obtain ⟨D,E,r,hd,he,_⟩ := s.sep
  have ta := t.regular rfl
  have a : Band (H+β) (d+h) A := by
    refine ⟨by omega,ha.distinct,fun i hi => ⟨cf.2 i ?_,(ha.bound i hi).2⟩⟩
    rw [e];simp [hi]
  have z' := (((a.add hd).add ta).add (hb.widen le_rfl hi)).add (hc.add he)
  rw [add_scores,ye,add_zero,add_scores,add_scores,e,r]
  convert z' using 1
  ac_rfl

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part Wire

lemma small_flip (n H : ℕ) (hh : 2*n ≤ H) :
    ∃ T : Part, T.labels + numbers H = numbers (2*n+1) + numbers (H+n+1) ∧
    T.us = ones n ∧ T.vs = Multiset.replicate (n+1) 2 ∧ T.xs = 0 ∧ T.a = n*(n+1) ∧
    T.b = (n+1)^2 ∧ Band (H+n+1) (H+n+1+(n+1)) T.scores ∧
    (∀ i ∈ T.tips, i ≤ H+n+1) := by
  induction n generalizing H with
  | zero =>
    refine ⟨rightArm (push (H+1) (one 1)),by simp,by simp,by simp,by simp,
      by simp,by simp,?_,by simp⟩
    simp
    exact Band.single (by omega) le_rfl
  | succ n ih =>
    obtain ⟨T,l,u,v,x,a,b,h,t⟩ := ih (H+1) (by omega)
    have e : H+1+n = H+(n+1) := by omega
    rw [e] at l h t
    let B := leftArm (one (2*n+1+1)) + rightArm (push (H+1) (one (2*n+1+1+1)))
    refine ⟨B+T,?_,?_,?_,by simp [B,x],?_,?_,?_,?_⟩
    · rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,add_labels,numbers_succ (2*n+1+1),
        numbers_succ (2*n+1),cons_add,cons_add,← l,numbers_succ H]
      simp [B]
      simp only [← singleton_add]; ac_rfl
    · simp [B,u,ones]
    · simp [B,v]
    · simp [B,a];ring
    · simp [B,b];ring
    · simp [B]
      exact h.cons (by omega) (by omega)
    · intro i hi
      simp only [B,add_tips,leftArm_tips,rightArm_tips,fst,mem_add,mem_singleton] at hi
      rcases hi with (rfl|rfl)|hi <;> first | omega | exact t _ hi

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part Wire

lemma short_frame (β H K R : ℕ) (hh : 2*(β-1) ≤ H) :
    ∃ W, Frame W ⟨0,H,K,R⟩ ⟨β+(β-1),H+β,K,R⟩ ∧ Clear W (H+β) ∧
      W.us = ones (β-1) ∧ W.vs = Multiset.replicate β 2 ∧ W.xs = 0 ∧ W.a + β = W.b ∧
      W.b = β^2 := by
  cases β with
  | zero => exact ⟨blank,Frame.empty _,by simp [Clear]⟩
  | succ n =>
    obtain ⟨W,l,u,v,x,a,b,h,t⟩ := small_flip n H hh
    rw [add_assoc H n 1] at l h t
    refine ⟨W,?_,⟨t,fun i hi => (h.bound i hi).1⟩,u,v,x,by rw [a,b];ring,b⟩
    refine ⟨?_,W.scores,0,0,by simp, h.widen (by dsimp;omega) (by dsimp;omega),
      Band.empty le_rfl,Band.empty (by dsimp;omega)⟩
    simp only [Post.stock,numbers_zero,zero_add,← add_assoc,l]
    rw [show n+1+(n+1-1)=2*n+1 by omega]

lemma flip_arm (l h z r i : ℕ) (pos : 0 < i) :
    ∃ W, Frame W ⟨l,h,z,r⟩ ⟨l+i,h+i,z+1,r+1⟩ ∧
      W.us = 0 ∧ W.vs = {2*i+2} ∧ W.xs = 0 ∧ W.a = 0 ∧ W.b = r+1 ∧
      (∀ n ∈ W.tips, n ≤ l+i) := by
  obtain ⟨p,hp,u,v,w⟩ := zig_even l h i pos
  let W := rightArm ((p.tailAdd (z+1)).tailAdd (r+1))
  refine ⟨W,?_,by simp [W,w,u] <;> omega⟩
  refine ⟨?_,p.scores,{z+1+(r+1)},{h+i+(z+1)},?_,hp.scores,
    Band.single (by dsimp;omega) (by dsimp;omega), Band.single (by dsimp;omega) le_rfl⟩
  · simp only [W,rightArm_labels,edges_tail,Post.stock,numbers_succ,add_cons,
      cons_add,← add_assoc]
    rw [add_assoc p.edges,hp.stock]
  · simp only [W,rightArm_scores,scores_tail,last_tail,v,← singleton_add]
    ac_rfl

def longer (F : Bag) := F.map (fun i => 2*i+2)
@[simp] lemma longer_card (F : Bag) : (longer F).card = F.card := card_map _ _

lemma long_frame (l h z r : ℕ) (F : Bag) (d : Pos F) :
    ∃ W, Frame W ⟨l,h,z,r⟩ ⟨l+F.sum,h+F.sum,z+F.card,r+F.card⟩ ∧ W.us = 0 ∧
      W.vs = longer F ∧ W.xs = 0 ∧ W.a = 0 ∧ 2*W.b = F.card*(2*r+F.card+1) ∧
      (∀ i ∈ W.tips, i ≤ l+F.sum) := by
  induction F using Multiset.induction_on with
  | empty => exact ⟨blank,by simpa using Frame.empty ⟨l,h,z,r⟩,by simp [longer]⟩
  | cons i F ih =>
    obtain ⟨T,f,u,v,x,a,b,t⟩ := ih (fun j hj => d j (by simp [hj]))
    obtain ⟨W,g,u',v',x',a',b',t'⟩ :=
      flip_arm (l+F.sum) (h+F.sum) (z+F.card) (r+F.card) i (d _ (by simp))
    have ff := f.append g
    rw [show l+F.sum+i=l+(i ::ₘ F).sum by rw [sum_cons];omega,
      show h+F.sum+i=h+(i ::ₘ F).sum by rw [sum_cons];omega,
      show z+F.card+1=z+(i ::ₘ F).card by rw [card_cons];omega,
      show r+F.card+1=r+(i ::ₘ F).card by rw [card_cons];omega] at ff
    refine ⟨_,ff,by simp [u,u'],?_,by simp [x,x'],by simp [a,a'],?_,?_⟩
    · simp [v,v',longer]; rw [add_comm,singleton_add]
    · simp [b'];nlinarith
    · intro j hj
      rw [add_tips,mem_add] at hj
      rw [sum_cons]
      exact hj.elim (fun hj => (t _ hj).trans (by omega)) (fun hj => (t' _ hj).trans (by omega))

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part Wire
lemma singles (l h z r n : ℕ) :
    ∃ W, Strip W ⟨l,h,z,r⟩ ⟨l+n,h,z,r⟩ ∧ W.us = ones n ∧ W.vs = 0 ∧ W.xs = 0 ∧
      W.b = 0 ∧ W.scores = 0 ∧ 2*W.a = n*(2*l+n+1) := by
  induction n with
  | zero => exact ⟨blank,Strip.empty _,by simp⟩
  | succ n ih =>
    obtain ⟨T,st,us,vs,xs,b,sc,a⟩ := ih
    let W := leftArm (one (l+n+1))
    have f : Strip W ⟨l+n,h,z,r⟩ ⟨l+n+1,h,z,r⟩ := by
      refine ⟨by simp,le_rfl,le_rfl,rfl,by simp [Post.stock,W],by simp [W],
        0,0,by simp [W],Band.empty ?_,Band.empty le_rfl,fun _ => rfl⟩
      dsimp;omega
    refine ⟨_,st.append f,?_,by simp [W,vs],by simp [W,xs],by simp [W,b],by simp [W,sc],?_⟩
    · simp [W,us,ones_add,ones]; rw [add_comm,singleton_add]
    · simp [W]; nlinarith


namespace Part
def turn (P : Part) := mk P.v P.u (P.x.map Wire.rev)

@[simp] lemma turn_us (P : Part) : P.turn.us = P.vs := rfl
@[simp] lemma turn_vs (P : Part) : P.turn.vs = P.us := rfl
@[simp] lemma turn_xs (P : Part) : P.turn.xs = P.xs := by
  simp [turn,xs,Bundle.shape,map_map,Function.comp_def]
@[simp] lemma turn_a (P : Part) : P.turn.a = P.b := by
  simp [a,b,turn,Bundle.tips,Bundle.ends,map_map,Function.comp_def]
@[simp] lemma turn_b (P : Part) : P.turn.b = P.a := by
  simp [a,b,turn,Bundle.tips,Bundle.ends,map_map,Function.comp_def]
@[simp] lemma turn_tips (P : Part) : P.turn.tips = P.tips := by simp [turn,tips,add_comm]
@[simp] lemma turn_labels (P : Part) : P.turn.labels = P.labels := by
  simp [labels,turn,Bundle.edges,bind_map,Function.comp_def,add_comm]
@[simp] lemma turn_scores (P : Part) : P.turn.scores = P.scores := by
  simp [scores,turn,Bundle.scores,Bundle.inner,bind_map,Function.comp_def,add_comm]
end Part

lemma CanLabel.turn {U V : Bag} {n : ℕ} (c : CanLabel U V n) : CanLabel V U n := by
  obtain ⟨P,u,v,x,t,k,m,f,a,b,e,g,h⟩ := c
  refine ⟨P.turn,v,u,by simp [x],t,k,m,?_,by simp [b],by simp [a],by simp [Ne.symm e],?_,?_⟩
  · exact (show Fits P.turn t k m from
      ⟨by simp [f.labels],by simpa using f.tips,by simpa using f.sums⟩)
  · simpa using h
  · simpa using g

lemma Strip.turn {P : Part} {x y : Post} (c : Strip P x y) : Strip P.turn x y :=
  ⟨c.low,c.high,c.above,c.same,by simpa using c.stock,by simpa using c.tips,
    by simpa using c.sep⟩

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part

lemma flip_front (H K R β : ℕ) (F : Bag) (pos : Pos F)
    (hh : β+(β-1)+F.sum ≤ H) (hk : H+β+F.sum ≤ K) :
    ∃ W, Frame W ⟨0,H,K,R⟩ ⟨β+(β-1)+F.sum,H+β+F.sum,K+F.card,R+F.card⟩ ∧
      Clear W (H+β) ∧ W.us = ones (β-1) ∧ W.vs = Multiset.replicate β 2 + longer F ∧
      W.xs = 0 ∧ 2*W.b = 2*W.a + 2*β + F.card*(2*R+F.card+1) := by
  obtain ⟨U,f,c,u,v,x,a,_⟩ := short_frame β H K R (by omega)
  obtain ⟨V,g,u',v',x',a',b',t⟩ := long_frame (β+(β-1)) (H+β) K R F pos
  refine ⟨_,f.append g,c.append ⟨fun i hi => (t i hi).trans (by omega),?_⟩,
    by simp [u,u'],by simp [v,v'],by simp [x,x'],by simp only [add_a,add_b,a'];omega⟩
  intro i hi
  obtain ⟨L,M,N,e,l,m,n⟩ := g.cuts
  simp only [e,mem_add] at hi
  rcases hi with (hi|hi)|hi
  · exact lt_of_le_of_lt (by dsimp;omega) (l.bound i hi).1
  · exact lt_of_le_of_lt (by dsimp;omega) (m.bound i hi).1
  · exact lt_of_le_of_lt (by dsimp;omega) (n.bound i hi).1

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


/-- The large arm labels cover the last ordinary high label and
    all but one cover the earlier threshold, with slack. -/
lemma arms_bound (d c p t u k γ a b : ℕ)
    (kdef : k = p+t+u) (tpos : 0 < t) (q : 1 ≤ c+d)
    (av : d*(p+t+1) ≤ a) (top : 0 < d → d*(p+t+1)+u ≤ a+1)
    (bv : 2*b = c*(2*(k+γ)+c+1)) :
    k+(c+d-1)*(p+2) ≤ a+b := by
  cases c with
  | zero =>
    have h := top (by omega)
    have le := Nat.mul_le_mul_left (d-1) (show p+2 ≤ p+t+1 by omega)
    have e : d - 1 + 1 = d := by omega
    nth_rw 1 [← e] at h
    simp only [zero_add]
    linarith only [h,le,kdef,Nat.zero_le b]
  | succ c =>
    have le := Nat.mul_le_mul_left d (show p+2 ≤ p+t+1 by omega)
    have g := Nat.mul_le_mul_left c (show p+2 ≤ k+γ+1 by omega)
    rw [show c+1+d-1 = c+d by omega]
    nlinarith only [av,bv,le,g,Nat.zero_le γ,Nat.zero_le c,Nat.zero_le (c*c)]

lemma late_bound (s γ r a b : ℕ) (e : γ ≤ s)
    (ha : 2*a = s*(2*(r+γ)+s+1)) (hb : 2*b = γ*(2*r+γ+1)) :
    b + γ*γ + (s-γ)*(r+2*γ+1) ≤ a := by
  have he : s = s-γ+γ := by omega
  have g : s-γ ≤ (s-γ)*(s-γ) := Nat.le_mul_self _
  rw [he] at ha
  linarith only [ha,hb,g]

lemma large_match (j e q s γ β A B R P i : ℕ) (qpos : e+1 ≤ q)
    (deg : j+e+β+γ+1 ≤ s+(β-1)+q) (minV : 2 ≤ j+e+β+γ+1)
    (rr : A+2 ≤ R) (small : β ≤ A) (p : B+i ≤ P) (a : R ≤ B) (bi : i ≤ 1)
    (flip : β+γ > 0 → j+γ+1 ≤ s) :
    e*B+j*A+β+γ+1+i < (q-1)*(P+2) + γ*γ + (s-γ)*(R+2*γ+1) := by
  have g := Nat.mul_le_mul_left (q-1) (show B+(2+i) ≤ P+2 by omega)
  have ge : q-1 = e+(q-1-e) := by omega
  have sp : γ ≤ s := by by_cases h : β+γ > 0 <;> [have := flip h;skip] <;> omega
  have v := Nat.mul_le_mul_left (q-1-e) (show A+3 ≤ B+(2+i) by omega)
  have w := Nat.mul_le_mul_left (s-γ) (show A+3 ≤ R+2*γ+1 by omega)
  have uq : j ≤ q-1-e+(s-γ) := by omega
  have ub := Nat.mul_le_mul_right (A+3) uq
  have t : (q-1)*(B+(2+i)) = e*B + e*(2+i) + (q-1-e)*(B+(2+i)) := by
    rw [← mul_add,← add_mul,← ge]
  have gg := Nat.le_mul_self γ
  by_cases f : β+γ > 0
  · have h := flip f
    have b := Nat.mul_le_mul_right (A+3) (show j+1 ≤ q-1-e+(s-γ) by omega)
    linarith only [b,g,t,v,w,gg,small,bi,Nat.zero_le (e*(2+i)),Nat.zero_le j]
  have bz : β = 0 := by omega
  have gz : γ = 0 := by omega
  by_cases h : 0 < e
  · have b := Nat.mul_le_mul_right (2+i) (show 1 ≤ e by omega)
    linarith only [g,t,v,w,ub,b,gg,bz,gz,Nat.zero_le j]
  have jpos : 1 ≤ j := by omega
  linarith only [g,t,v,w,ub,gg,bz,gz,bi,jpos,Nat.zero_le (e*(2+i))]

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


lemma twin_late (s γ r a b : ℕ) (e : γ+2 ≤ s)
    (ha : 2*a = s*(2*(r+γ)+s+1)) (hb : 2*b = γ*(2*r+γ+1)) :
    b + γ*γ + (s-γ-2)*(r+2*γ+1) + 2*(r+γ+s) ≤ a+1 := by
  have he : s = (s-γ-2)+γ+2 := by omega
  have g := Nat.le_mul_self (s-γ-2)
  rw [he] at ha
  linarith only [ha,hb,g,he]

lemma small_match (s β γ j R A H P t i a b : ℕ) (deg : j+β+γ+1 < s+(β-1))
    (minV : 2 ≤ j+β+γ+1) (h : H = R+γ+s)
    (p : P+t+β+(β-1)+j = H+R+β+i) (bi : i ≤ 1)
    (rr : A+1 ≤ R) (small : β ≤ A)
    (ha : 2*a = s*(2*(R+γ)+s+1)) (hb : 2*b = γ*(2*R+γ+1)) :
    b + j*A + P+t+β+γ+2 < a ∨
      (γ = 1 ∧ b + j*A + P+t+β+γ+2 ≤ a) := by
  have le := twin_late s γ R a b (by omega) ha hb
  have u := Nat.mul_le_mul_left j (show A+2 ≤ R+2*γ+1 by omega)
  have w := Nat.mul_le_mul_right (R+2*γ+1) (show j ≤ s-γ-2 by omega)
  have g := Nat.le_mul_self γ
  by_cases z : β = 0
  · simp only [z,Nat.zero_sub,add_zero] at p
    by_cases c : γ = 1
    · right; refine ⟨c,?_⟩
      have k : 3 ≤ s := by omega
      linarith only [z,c,h,p,bi,le,u,w,g,k,Nat.zero_le j]
    left
    by_cases q : 2 ≤ γ
    · have k : 4 ≤ s := by omega
      linarith only [z,h,p,bi,le,u,w,g,k,q,Nat.zero_le j]
    have k : 3 ≤ s := by omega
    have jp : 1 ≤ j := by omega
    linarith only [z,h,p,bi,le,u,w,g,k,jp,Nat.zero_le γ]
  left
  have w' := Nat.mul_le_mul_right (R+2*γ+1) (show j+1 ≤ s-γ-2 by omega)
  have e : β-1+1=β := by omega
  have k : 3 ≤ s := by omega
  have jj : 2 ≤ R := by omega
  linarith only [h,p,bi,le,u,w',g,k,jj,e,Nat.zero_le j,Nat.zero_le γ]

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


lemma strong_side (β γ c d j e s : ℕ) (A B R P t w i z x K m : ℕ)
    (frontU frontV oldV lowV evenU oddU lateU : ℕ)
    (qpos : e+1 ≤ c+d) (deg : j+e+β+γ+1 ≤ s+(β-1)+(c+d))
    (minV : 2 ≤ j+e+β+γ+1) (flip : β+γ > 0 → j+γ+1 ≤ s)
    (rr : A+2 ≤ R) (small : β ≤ A) (p : B+i ≤ P) (a : R ≤ B)
    (bi : i ≤ 1) (xbound : P+z ≤ x+i) (tpos : 0 < t) (kk : K = P+t+w)
    (me : m = K+γ+c+z)
    (fu : 2*frontV = 2*frontU+2*β+γ*(2*R+γ+1))
    (ov : oldV ≤ e*B) (lv : lowV ≤ j*A)
    (eu : d*(P+t+1) ≤ evenU) (eu' : 0 < d → d*(P+t+1)+w ≤ evenU+1)
    (ou : 2*oddU = c*(2*(K+γ)+c+1))
    (lu : 2*lateU = s*(2*(R+γ)+s+1)) :
    frontV+oldV+lowV+m+(P+1) < frontU+oddU+x+evenU+lateU := by
  have sp : γ ≤ s := by by_cases h : β+γ > 0 <;> [have := flip h;skip] <;> omega
  have l := late_bound s γ R lateU (frontV-frontU-β) sp lu (by omega)
  have g := large_match j e (c+d) s γ β A B R P i qpos deg minV rr small p a bi flip
  have ar := arms_bound d c P t w K γ evenU oddU kk tpos (by omega) eu eu' ou
  have ar' : K+c+(c+d-1)*(P+2) ≤ evenU+oddU := by
    cases c with
    | zero => exact ar
    | succ c =>
      have le := Nat.mul_le_mul_left d (show P+2 ≤ P+t+1 by omega)
      have h := Nat.mul_le_mul_left c (show P+2 ≤ K+γ+1 by omega)
      rw [show c+1+d-1 = c+d by omega]
      nlinarith only [eu,ou,le,h,Nat.zero_le γ,Nat.zero_le c,Nat.le_mul_self c]
  omega

lemma weak_side (β γ j s : ℕ) (A H R P t i z x m : ℕ)
    (frontU frontV lowV lateU : ℕ)
    (deg : j+β+γ+1 < s+(β-1)) (minV : 2 ≤ j+β+γ+1)
    (h : H = R+γ+s) (p : P+t+β+(β-1)+j = H+R+β+i)
    (bi : i ≤ 1) (rr : A+t ≤ R) (tpos : 0 < t) (small : β ≤ A)
    (xbound : P+z ≤ x+i) (me : m = P+t+γ+z)
    (fu : 2*frontV = 2*frontU+2*β+γ*(2*R+γ+1))
    (lv : lowV ≤ j*A) (lu : 2*lateU = s*(2*(R+γ)+s+1))
    (long : γ ≤ A) :
    frontV+lowV+m+(P+1) < frontU+x+lateU ∨
      (P+m < frontV+lowV+x+(P+1) ∧ frontV+lowV+x+(P+1) < frontU+m+lateU) := by
  have l := small_match s β γ j R A H P t i lateU (frontV-frontU-β) deg minV
    h p bi (by omega) small lu (by omega)
  rcases l with l|⟨e,l⟩
  · left;omega
  subst γ
  simp only [one_mul] at fu
  by_cases g : x < m
  · right;constructor <;> omega
  left;omega

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part

lemma direction {T : Part} {x y : Post} {n au av k : ℕ}
    (h : Strip T x y) (u : T.us = 0) (v : T.vs = 0) (e : T.xs = {n})
    (s : (k < av+T.b ∧ av+T.b < au+T.a) ∨ (k < av+T.a ∧ av+T.a < au+T.b)) :
    ∃ B, Strip B x y ∧ B.us = 0 ∧ B.vs = 0 ∧ B.xs = {n} ∧
      k < av+B.b ∧ av+B.b < au+B.a := by
  rcases s with s|s
  · exact ⟨T,h,u,v,e,s⟩
  · exact ⟨T.turn,h.turn,v,u,by simpa,by simpa⟩

lemma end_gap {n : ℕ} (x : Spine n) (p k γ c y : ℕ) (pk : p < k)
    (b : (x.i = 1 ∧ x.j = 1 ∧ y = p) ∨ ((x.i = 0 ∨ x.j = 2) ∧ y = k+γ+c+1)) :
    p+x.j ≤ y+x.i := by
  have := x.kind
  omega

lemma choose_I {n : ℕ} (x : Spine n) (F G J C D : Bag)
    (fp : Pos F) (gp : Pos G) (cp : Pos C) (dp : Pos D)
    (β s t A B R H P K m y : ℕ) (tpos : 0 < t)
    (frontU frontV oldV lowV evenU oddU lateU : ℕ)
    (qpos : G.card+1 ≤ C.card+D.card ∨ (C.card+D.card = 0 ∧ G.card = 0))
    (deg : J.card+G.card+β+F.card+1 ≤ s+(β-1)+(C.card+D.card))
    (minV : 2 ≤ J.card+G.card+β+F.card+1)
    (strict : C.card+D.card = 0 → J.card+G.card+β+F.card+1 < s+(β-1))
    (flip : β+F.card > 0 → J.card+F.card+1 ≤ s)
    (adef : A = β+(β-1)+F.sum+G.sum+J.sum+J.card) (bdef : B = H+β+F.sum+G.sum)
    (rdef : R = A+C.sum+x.m+t+D.sum) (hdef : H = R+F.card+s)
    (pdef : P = B+J.sum+C.sum+x.m+x.i) (kk : K = P+t+D.sum) (me : m = K+F.card+C.card+x.j)
    (ydef : (x.i = 1 ∧ x.j = 1 ∧ y = P) ∨
       ((x.i = 0 ∨ x.j = 2) ∧ y = K+F.card+C.card+1))
    (fu : 2*frontV = 2*frontU+2*β+F.card*(2*R+F.card+1))
    (ov : oldV ≤ G.card*B) (lv : lowV ≤ J.card*A)
    (eu : D.card*(P+t+1) ≤ evenU) (eu' : 0 < D.card → D.card*(P+t+1)+D.sum ≤ evenU+1)
    (ou : 2*oddU = C.card*(2*(K+F.card)+C.card+1))
    (lu : 2*lateU = s*(2*(R+F.card)+s+1)) :
    let a := frontU+oddU+evenU+lateU
    let b := frontV+oldV+lowV+(P+1)
    (P+m < b+m ∧ b+m < a+y) ∨ (P+m < b+y ∧ b+y < a+m) := by
  dsimp only
  have yb := end_gap x P K F.card C.card y (by omega) ydef
  have ip : x.i ≤ 1 := by have := x.kind;omega
  rcases qpos with q|⟨q,g⟩
  · have cs := cp.size
    have ds := dp.size
    have h := strong_side β F.card C.card D.card J.card G.card s A B R P t D.sum x.i x.j y K m
      frontU frontV oldV lowV evenU oddU lateU q deg minV flip (by omega) (by omega)
      (by omega) (by omega) ip yb tpos kk me fu ov lv eu eu' ou lu
    left;constructor <;> omega
  have cz : C = 0 := card_eq_zero.mp (by omega)
  have dz : D = 0 := card_eq_zero.mp (by omega)
  have gz : G = 0 := card_eq_zero.mp g
  have ss := strict q
  have fs := fp.size
  simp only [cz,dz,gz,card_zero,sum_zero,zero_mul,add_zero] at *
  have hh := weak_side β F.card J.card s A H R P t x.i x.j y m
    frontU frontV lowV lateU ss minV hdef (by omega) ip (by omega) tpos (by omega)
    yb (by omega) fu lv lu (by omega)
  omega

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part

/- Case I. A distinguished even arm follows the spine.
    Some other even arms may be reversed at their last two positions. -/
set_option maxHeartbeats 2400000 in
lemma case_I {n : ℕ} (x : Spine n) (F G J C D : Bag)
    (fp : Pos F) (gp : Pos G) (cp : Pos C) (dp : Pos D)
    (β s t : ℕ) (tp : 0 < t)
    (qpos : G.card+1 ≤ C.card+D.card ∨ (C.card+D.card = 0 ∧ G.card = 0))
    (deg : J.card+G.card+β+F.card+1 ≤ s+(β-1)+(C.card+D.card))
    (minV : 2 ≤ J.card+G.card+β+F.card+1)
    (strict : C.card+D.card = 0 → J.card+G.card+β+F.card+1 < s+(β-1))
    (flip : β+F.card > 0 → J.card+F.card+1 ≤ s) :
    CanLabel (ones (s+(β-1)) + odds C + ev D)
      (Multiset.replicate β 2 + longer F + ev G + odds J + {2*t}) n := by
  let A := β+(β-1)+F.sum+G.sum+J.sum+J.card
  let L := A+C.sum+x.m
  let R := L+t+D.sum
  let H := R+F.card+s
  let B := H+β+F.sum+G.sum
  let P := B+J.sum+C.sum+x.m+x.i
  let K := P+t+D.sum
  let m := K+F.card+C.card+x.j
  let r := R+F.card
  have fs : F.card ≤ s := by
    by_cases z : 0 < β+F.card
    · have := flip z;omega
    omega
  obtain ⟨W,fw,clear,uw,vw,xw,bw⟩ := flip_front H K R β F fp
    (by unfold H R L A;omega) (by unfold K P B;omega)
  obtain ⟨E,fe,ue,ve,xe,ae,_,be⟩ := v_even_batch (β+(β-1)+F.sum) (H+β+F.sum) (K+F.card) r G gp
  obtain ⟨J₁,fj,uj,vj,xj,aj,_,bj,_⟩ :=
    v_odd_batch (β+(β-1)+F.sum+G.sum) B (K+F.card) r J
  obtain ⟨C₁,fc,uc,vc,xc,bc,ac⟩ := u_odd_batch A (B+J.sum) (K+F.card) r C cp
  obtain ⟨X,fx,ux,vx,xx,bx,ax⟩ := link x (A+C.sum) (B+J.sum+C.sum) (K+F.card+C.card) r
  obtain ⟨T,ft,ut,vt,xt,at',bt⟩ := boost_even L P m r t tp
  obtain ⟨D₁,fd,ud,vd,xd,bd,ad,_,ad'⟩ := u_even_batch (L+t) (P+t) m r D dp
  obtain ⟨Y,fy,uy,vy,xy,by',sy,ay⟩ := singles r K m r s
  have oo := choose_I x F G J C D fp gp cp dp β s t A B R H P K m X.a tp
    W.a W.b E.b J₁.b D₁.a C₁.a Y.a qpos deg minV strict flip rfl rfl rfl rfl rfl rfl rfl
    ax bw be bj ad ad' ac ay
  change X.b = m at bx
  rw [← bx] at oo
  obtain ⟨Z,fz,uz,vz,xz,zh,za⟩ := direction (k := P+X.b)
    (av := W.b+E.b+J₁.b+(P+1)) (au := W.a+C₁.a+D₁.a+Y.a) fx ux vx xx oo
  have fit := frame_fit fw clear (((fe.append fj).append fc).append fz) (ft.append fd)
    fy sy (by omega) (by unfold H;omega) (by omega)
  refine solve_order fit ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [add_us,uw,ue,uj,uc,uz,ut,ud,uy,ones_add,zero_add,add_zero];ac_rfl
  · simp only [add_vs,vw,ve,vj,vc,vz,vt,vd,vy,zero_add,add_zero];ac_rfl
  · simp [xw,xe,xj,xc,xz,xt,xd,xy]
  · simp;omega
  · simp only [add_b,bc,bt,bd,by']
    change P+m < _
    omega
  · simp only [add_b,bc,bt,bd,by',add_a,ae,aj,at']
    omega

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


lemma Pos.insert {i : ℕ} {s : Bag} (hi : 0 < i) (hp : Pos s) : Pos (i ::ₘ s) := by
  intro j hj;rcases mem_cons.mp hj with rfl|h
  · exact hi
  · exact hp j h
lemma Pos.cons_parts {i : ℕ} {s : Bag} (hp : Pos (i ::ₘ s)) : 0 < i ∧ Pos s :=
  ⟨hp i (by simp),fun j hj => hp j (by simp [hj])⟩
lemma Pos.nil : Pos 0 := by simp [Pos]
lemma peel_pos (s : Bag) (h : Pos s) (k : 0 < s.card) :
    ∃ i t, 0 < i ∧ Pos t ∧ s = i ::ₘ t := by
  induction s using Multiset.induction_on with
  | empty => simp at k
  | cons i s => exact ⟨i,s,h.cons_parts.1,h.cons_parts.2,rfl⟩

lemma pos_cut (s : Bag) (h : Pos s) (k : ℕ) (hk : k ≤ s.card) :
    ∃ t u, Pos t ∧ Pos u ∧ t.card = k ∧ s = t+u := by
  induction k generalizing s with
  | zero => exact ⟨0,s,Pos.nil,h,by simp⟩
  | succ k ih =>
    obtain ⟨i,t,p,q,rfl⟩ := peel_pos s h (by omega)
    rw [card_cons] at hk
    obtain ⟨a,b,u,v,e,rfl⟩ := ih t q (by omega)
    exact ⟨i ::ₘ a,b,u.insert p,v,by simp [e]⟩

@[simp] lemma ev_cons (i : ℕ) (s : Bag) : ev (i ::ₘ s) = 2*i ::ₘ ev s := by simp [ev]
@[simp] lemma odd_cons (i : ℕ) (s : Bag) : odds (i ::ₘ s) = (2*i+1) ::ₘ odds s := by simp [odds]

lemma split_short (s : Bag) (h : Pos s) :
    ∃ (β : ℕ) (F : Bag), Pos F ∧ ev s = Multiset.replicate β 2 + longer F := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,0,Pos.nil,by simp [longer]⟩
  | cons i s ih =>
    obtain ⟨β,F,fp,e⟩ := ih h.cons_parts.2
    by_cases one : i = 1
    · exact ⟨β+1,F,fp,by simp [e,one]⟩
    have ip := h.cons_parts.1
    refine ⟨β,(i-1) ::ₘ F,fp.insert (by omega),?_⟩
    simp only [ev_cons,e,longer,map_cons,add_cons]
    rw [show 2*(i-1)+2=2*i by omega]

def arms (s : ℕ) (C D : Bag) := ones s + odds C + ev D
@[simp] lemma arms_card (s : ℕ) (C D : Bag) : (arms s C D).card = s+C.card+D.card := by
  simp [arms]

lemma split_arms (s : Bag) (p : Pos s) : ∃ (a : ℕ) (C D : Bag), Pos C ∧ Pos D ∧ s = arms a C D := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,0,0,Pos.nil,Pos.nil,by simp [arms]⟩
  | cons i s ih =>
    have h := p.cons_parts.1
    obtain ⟨a,C,D,cp,dp,rfl⟩ := ih p.cons_parts.2
    by_cases one : i = 1
    · exact ⟨a+1,C,D,cp,dp,by simp [one,arms,ones]⟩
    by_cases even : i % 2 = 0
    · refine ⟨a,C,i/2 ::ₘ D,cp,dp.insert (by omega),?_⟩
      simp [arms,show 2*(i/2)=i by omega]
    · refine ⟨a,i/2 ::ₘ C,D,cp.insert (by omega),dp,?_⟩
      simp [arms,show 2*(i/2)+1=i by omega]

def all_odd (r : ℕ) (B : Bag) : Bag := Multiset.replicate r 0 + B
@[simp] lemma all_odd_card (r : ℕ) (B : Bag) : (all_odd r B).card = r+B.card := by
  simp [all_odd]
@[simp] lemma all_odd_sum (r : ℕ) (B : Bag) : (all_odd r B).sum = B.sum := by
  simp [all_odd]
@[simp] lemma all_odd_odds (r : ℕ) (B : Bag) : odds (all_odd r B) = ones r + odds B := by
  simp [all_odd,odds,map_replicate,ones]

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


lemma has_even {n : ℕ} (x : Spine n) (a r : ℕ) (C D B E : Bag)
    (cp : Pos C) (dp : Pos D) (ep : Pos E) (he : 0 < E.card)
    (deg : r+B.card+E.card ≤ a+C.card+D.card)
    (minV : 2 ≤ r+B.card+E.card) (tie : r+B.card+E.card = a+C.card+D.card → a ≤ r) :
    CanLabel (arms a C D) (arms r B E) n := by
  obtain ⟨t,T,tp,pp,rfl⟩ := peel_pos E ep he
  obtain ⟨G,S,gp,sp,e,rfl⟩ := pos_cut T pp (min T.card (C.card+D.card-1)) (min_le_left _ _)
  obtain ⟨β,F,fp,w⟩ := split_short S sp
  have ss := congrArg Multiset.card w
  simp only [ev_card,card_add,card_replicate,longer_card] at ss
  simp only [card_cons,card_add,ss] at deg minV tie e
  let s := a-(β-1)
  have hs : a = s+(β-1) := by unfold s;omega
  have h := case_I x F G (all_odd r B) C D fp gp cp dp β s t tp
    (by omega) (by rw [all_odd_card];omega) (by rw [all_odd_card];omega)
    (by rw [all_odd_card];omega) (by rw [all_odd_card];omega)
  rw [← hs,all_odd_odds] at h
  unfold arms
  rw [ev_cons,ev_add,w,← singleton_add]
  convert h using 1
  ac_rfl

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


lemma odd_credit (s d c j A N Z t H K i : ℕ) (tp : 1 ≤ t) (jp : 1 ≤ j)
    (deg : j+1 ≤ s+c+d) (strong : c = 0 → j+1 = s+c+d → 2 ≤ d)
    (Adef : A = N+j) (hz : H = A+Z+s) (kz : K = H+N+Z+i)
    (zz : t+c+d ≤ Z) (bi : i ≤ 1)
    (lateU evenU oddU : ℕ) (lu : 2*lateU = s*(2*(A+Z)+s+1))
    (eu : d*(H+N+t+1) ≤ evenU)
    (eu' : 0 < d → d*(H+N+t+1)+d ≤ evenU+1)
    (ou : 2*oddU = c*(2*(K+1)+c+1)) :
    j*A+K+c+3 < lateU+evenU+oddU := by
  have ll : s*(A+Z+1) ≤ lateU := by linarith only [lu,Nat.le_mul_self s]
  have el := Nat.mul_le_mul_left d (show A+Z+1 ≤ H+N+t+1 by omega)
  by_cases cp : 0 < c
  · have e : c-1+1=c := by omega
    have cc := Nat.mul_le_mul_left (c-1) (show A+Z+1 ≤ K+2 by omega)
    have b : K+1+c+(c-1)*(K+2) ≤ oddU := by
      rw [← e] at ou
      rw [← e]
      have qq : c-1+1-1=c-1 := by omega
      rw [qq]
      linarith only [ou,e,Nat.le_mul_self (c-1)]
    have t0 := Nat.mul_le_mul_right (A+Z+1) (show j ≤ s+d+(c-1) by omega)
    have t1 := Nat.mul_le_mul_left j (show A+3 ≤ A+Z+1 by omega)
    linarith only [jp,t1,t0,b,cc,eu,el,ll]
  have cz : c = 0 := by omega
  subst c
  let a := s+d
  have base : a*(A+Z+1)+d*(s+N+t) ≤ lateU+evenU := by
    rw [hz] at eu
    unfold a;linarith only [ll,eu]
  by_cases eq : j+1 = s+0+d
  · have d2 := strong rfl eq
    have g := eu' (by omega)
    rw [hz] at g
    have x := Nat.mul_le_mul_right (s+N+t) d2
    have z := Nat.mul_le_mul_right Z jp
    have ar := congrArg (fun n => n*(A+Z+1)) eq
    rw [kz,hz]
    linarith only [ar,ll,g,x,d2,tp,bi,eq,z,Nat.zero_le N,Nat.zero_le oddU,Nat.zero_le s]
  have ga : j+2 ≤ a := by unfold a;omega
  have aa : a = s+d := rfl
  have u := Nat.mul_le_mul_right A ga
  have v := Nat.mul_le_mul_right Z ga
  have w := Nat.mul_le_mul_right Z jp
  rw [kz,hz]
  by_cases dp : 0 < d
  · have g := Nat.mul_le_mul_right (s+N+t) dp
    linarith only [base,aa,u,v,w,g,Adef,zz,jp,tp,bi,dp,Nat.zero_le s,Nat.zero_le oddU]
  have dz : d = 0 := by omega
  have e : 3 ≤ s := by omega
  have sq : s*3 ≤ s*s := Nat.mul_le_mul_left s e
  rw [aa,dz,add_zero] at u v
  linarith only [lu,u,v,w,Adef,jp,zz,tp,bi,sq,e,Nat.zero_le d,Nat.zero_le evenU,Nat.zero_le oddU]

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part

/- The distinguished odd arm takes the first label beyond all ordinary
   high labels.  Its twin at the other end of the spine is the last. -/
set_option maxHeartbeats 1800000 in
lemma case_II {n : ℕ} (x : Spine n) (s : ℕ) (C D J : Bag)
    (cp : Pos C) (dp : Pos D) (t : ℕ) (tp : 0 < t)
    (jp : 1 ≤ J.card) (deg : J.card+1 ≤ s+C.card+D.card)
    (tie : C.card = 0 → J.card+1 = s+C.card+D.card → 2 ≤ D.card) :
    CanLabel (arms s C D) (odds J + {2*t+1}) n := by
  let A := 0+J.sum+J.card
  let Z := t+C.sum+D.sum+x.m
  let L := A+t+C.sum+D.sum+x.m
  let H := L+s
  let K := H+J.sum+t+C.sum+D.sum+x.m+x.i
  let m := K+1+C.card+x.j
  obtain ⟨V,fv,uv,vv,xv,av,_,bv,_⟩ := v_odd_batch 0 H K 0 J
  obtain ⟨T,ft,ut,vt,xt,at',bt⟩ := boost_odd A (H+J.sum) K 0 t tp
  obtain ⟨W,fw,uw,vw,xw,bw,aw⟩ := u_odd_batch (A+t) (H+J.sum+t) (K+1) 0 C cp
  obtain ⟨E,fe,ue,ve,xe,be,ae,_,ae'⟩ := u_even_batch (A+t+C.sum) (H+J.sum+t+C.sum)
    (K+1+C.card) 0 D dp
  obtain ⟨X,fx,ux,vx,xx,bx,ax⟩ := link x (A+t+C.sum+D.sum)
    (H+J.sum+t+C.sum+D.sum) (K+1+C.card) 0
  obtain ⟨Y,fy,uy,vy,xy,by',_,ay⟩ := singles L K m 0 s
  have fit := plain_fit ((((fv.append ft).append fw).append fe).append fx) fy
  have b := x.kind
  have ce := cp.size
  have de := dp.size
  have ev : D.card*(H+J.sum+t+1) ≤ E.a := le_trans
    (Nat.mul_le_mul_left D.card (by omega)) ae
  have ev' : 0 < D.card → D.card*(H+J.sum+t+1)+D.card ≤ E.a+1 := fun h =>
    le_trans (Nat.add_le_add (Nat.mul_le_mul_left D.card (by omega)) de) (ae' h)
  have eq : L = A+Z := by unfold L Z;omega
  rw [eq] at ay
  have hj := odd_credit s D.card C.card J.card A J.sum Z t H K x.i tp jp deg tie
    (by unfold A;omega) (by unfold H;omega) (by unfold K Z;omega) (by unfold Z;omega)
    (by omega) Y.a E.a W.a ay ev ev' aw
  change V.b ≤ J.card*A at bv
  change (x.i = 1 ∧ x.j = 1 ∧ X.a = K) ∨ _ at ax
  change X.b = m at bx
  have w : K+x.j ≤ X.a+1 := by omega
  refine solve_order fit ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [add_us,uv,ut,uw,ue,ux,uy,arms,zero_add,add_zero];ac_rfl
  · simp [vv,vt,vw,ve,vx,vy]
  · simp [xv,xt,xw,xe,xx,xy]
  · simp;omega
  · simp only [add_b,bt,bw,be,by',bx]
    change K+m < _
    omega
  · simp only [add_b,bt,bw,be,by',bx,add_a,av,at']
    unfold m
    omega

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part Wire

lemma Wire.shift_scores (w : Wire ℕ) :
    (w.relabel Nat.succ).scores = w.scores.map (· + 2) := by
  induction w with
  | one => simp
  | push i w ih => simp [ih];omega

def rise (P : Part) := Part.mk (P.u.map (Wire.relabel Nat.succ))
  (P.v.map (Wire.relabel Nat.succ)) (P.x.map (Wire.relabel Nat.succ))

lemma Bundle.shift_scores (U : Arms) :
    Bundle.scores (U.map (Wire.relabel Nat.succ)) = U.scores.map (· + 2) := by
  induction U using Multiset.induction_on with
  | empty => simp [Bundle.scores,Bundle.inner]
  | cons p U ih =>
    simp only [map_cons,Bundle.scores,Bundle.inner,cons_bind,map_add] at ih ⊢
    rw [ih];congr 1
    exact p.shift_scores
@[simp] lemma rise_scores (P : Part) : (rise P).scores = P.scores.map (·+2) := by
  simp [rise,Part.scores,Bundle.shift_scores]
@[simp] lemma rise_labels (P : Part) : (rise P).labels = P.labels.map Nat.succ := by
  simp [rise,labels,Bundle.edges,map_bind,bind_map]
@[simp] lemma rise_tips (P : Part) : (rise P).tips = P.tips.map Nat.succ := by
  simp [rise,tips,Bundle.tips,map_map,Function.comp_def]
lemma Wire.length_relabel (w : Wire ℕ) : (w.relabel Nat.succ).len = w.len := by
  simp [len]
@[simp] lemma rise_us (P : Part) : (rise P).us = P.us := by
  simp [rise,us,Bundle.shape,map_map,Function.comp_def,Wire.length_relabel]
@[simp] lemma rise_vs (P : Part) : (rise P).vs = P.vs := by
  simp [rise,vs,Bundle.shape,map_map,Function.comp_def,Wire.length_relabel]
@[simp] lemma rise_xs (P : Part) : (rise P).xs = P.xs := by
  simp [rise,xs,Bundle.shape,map_map,Function.comp_def,Wire.length_relabel]

lemma inc_sum (U : Arms) (f : Wire ℕ → ℕ) :
    (U.map (fun i => f i + 1)).sum = (U.map f).sum + U.card := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons p U ih => simp [ih];omega
@[simp] lemma rise_a (P : Part) : (rise P).a = P.a + P.us.card + P.xs.card := by
  simp [rise,a,us,xs,Bundle.ends,Bundle.tips,map_map,Function.comp_def,inc_sum];omega
@[simp] lemma rise_b (P : Part) : (rise P).b = P.b + P.vs.card + P.xs.card := by
  simp [rise,b,vs,xs,Bundle.ends,Bundle.tips,map_map,Function.comp_def,inc_sum];omega
lemma inc_labels (m : ℕ) : 1 ::ₘ (numbers m).map Nat.succ = numbers (m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [numbers_succ (m+1),numbers_succ m,map_cons,cons_swap,ih,numbers_succ m]

lemma Fits.extra {t k m : ℕ} {P : Part} (h : Fits P t k m) :
    Fits (leftArm (one 1)+rise P) (t+1) (k+2) (m+1) := by
  refine ⟨by simp only [add_labels,leftArm_labels,edges,rise_labels,h.labels,singleton_add,inc_labels],
    ?_,?_⟩
  · simp only [add_tips,leftArm_tips,fst_one,rise_tips,mem_add,mem_singleton,mem_map]
    rintro i (rfl|⟨j,hj,rfl⟩)
    · omega
    exact Nat.succ_le_succ (h.tips j hj)
  simp only [add_scores,leftArm_scores,scores_one,zero_add,rise_scores]
  refine ⟨by have := h.sums.le;omega,h.sums.distinct.map (by intro i j;dsimp;omega),?_⟩
  intro i hi;obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  have := h.sums.bound j hj;omega

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part Wire

lemma Strong.extend {P : Part} (p : Strong P) (h : 2 ≤ P.us.card) (k : 2 ≤ P.vs.card)
    (e : P.xs.card = 1) (r : P.us.card = P.vs.card → P.b < P.a) :
    Strong (leftArm (one 1)+rise P) := by
  obtain ⟨t,m,v,f,a,b,g,u,w⟩ := p
  refine ⟨_,_,_,f.extra,?_⟩
  simp only [add_a,add_b,leftArm_a,leftArm_b,rise_a,rise_b,last,add_us,add_vs,
    leftArm_us,leftArm_vs,rise_us,rise_vs,len_one,card_add,card_zero,card_singleton]
  omega

lemma Strong.turn {P : Part} (s : Strong P) : Strong P.turn := by
  obtain ⟨t,k,m,f,a,b,e,g,h⟩ := s
  refine ⟨t,k,m,?_,by simp [b],by simp [a],by simp [Ne.symm e],?_,?_⟩
  · exact ⟨by simp [f.labels],by simpa using f.tips,by simpa using f.sums⟩
  · simpa using h
  · simpa using g

lemma CanLabel.grow {U V : Bag} {n : ℕ} (c : CanLabel U V n) (u : 2 ≤ U.card)
    (v : 2 ≤ V.card) (e : U.card = V.card → U = V) : CanLabel (1 ::ₘ U) V n := by
  obtain ⟨P,rfl,rfl,x,w⟩ := c
  have y : P.xs.card = 1 := by simp [x]
  by_cases t : P.us.card = P.vs.card → P.b < P.a
  · exact ⟨_,by simp,by simp,by simp [x],w.extend u v y t⟩
  push Not at t
  have q := e t.1
  have h : P.a ≠ P.b := by obtain ⟨_,_,_,_,_,_,w,_⟩ := w;exact w
  have l := w.turn.extend v u (by simpa) (by simp;omega)
  exact ⟨_,by simp [q],by simp [q],by simp [x],l⟩

lemma star_pair {n : ℕ} (h : CanLabel (ones 2) (ones 2) n) (s : ℕ) (hs : 2 ≤ s) :
    CanLabel (ones s) (ones 2) n := by
  induction s,hs using Nat.le_induction with
  | base => exact h
  | succ s hs ih =>
    have k := ih.grow (by simpa) (by simp) (by simp;intro e;rw [e])
    simpa [ones] using k

lemma one_side {U : Bag} {n : ℕ} (h : CanLabel U (ones 2) n) (s : ℕ) (hs : 2 ≤ s)
    (hk : s ≤ U.card) : CanLabel U (ones s) n := by
  induction s,hs using Nat.le_induction with
  | base => exact h
  | succ s hs ih =>
    have k := (ih (by omega)).turn.grow (by simpa) (by omega) (by simp;intro;omega)
    simpa [ones] using k.turn

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part Wire

lemma two_three_one : CanLabel ({3,1} : Bag) (ones 2) 2 := by
  let A := leftArm (push 2 (push 7 (one 1))) + leftArm (one 5)
  let B := rightArm (one 3)+rightArm (one 6)
  let X := bridge (push 8 (one 4))
  have f : Fits (A+B+X) 6 12 8 := by
    constructor
    · simp [A,B,X,numbers,range_succ]
      simp only [← singleton_add];ac_rfl
    · simp [A,B,X]
    · refine ⟨by decide,?_,?_⟩ <;> simp [A,B,X] <;> decide
  apply solve_order f
  all_goals simp [A,B,X,ones] <;> decide

lemma two_three_three : CanLabel ({3,3} : Bag) (ones 2) 2 := by
  let A := leftArm (push 2 (push 7 (one 1))) + leftArm (push 4 (push 3 (one 9)))
  let B := rightArm (one 5)+rightArm (one 6)
  let X := bridge (push 10 (one 8))
  have f : Fits (A+B+X) 6 18 10 := by
    constructor
    · simp [A,B,X,numbers,range_succ]
      simp only [← singleton_add];ac_rfl
    · simp [A,B,X]
    · refine ⟨by decide,?_,?_⟩ <;> simp [A,B,X] <;> decide
  apply solve_order f
  all_goals simp [A,B,X,ones] <;> decide

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part Wire

lemma complete_regular {S T : Part} {H K L : ℕ}
    (h : Strip S ⟨0,H,K,0⟩ ⟨L,K,K,0⟩)
    (g : Strip T ⟨L,K,K,0⟩ ⟨H,K,K,0⟩) (e : T.scores = 0) :
    Fits (S+T) H (L+K) K := by
  have f := plain_fit h g
  refine ⟨f.labels,f.tips,?_⟩
  rw [add_scores,e,add_zero]
  simpa using h.regular rfl

lemma star_bridge (n : ℕ) (p : 0 < n) :
    ∃ (t K : ℕ) (X : Part), Strip X ⟨0,t+2+2,K,0⟩ ⟨t,K,K,0⟩ ∧
      X.us = 0 ∧ X.vs = 0 ∧ X.xs = {n} ∧ X.a = t+5 ∧
      ((K = t+2+2+t ∧ X.b = t) ∨ (K = t+2+2+t+1 ∧ X.b = K)) := by
  let t := n/2
  by_cases g : n % 2 = 0
  · obtain ⟨w,h,u,v,l⟩ := zig_even (t+2+2) 0 t (by unfold t;omega)
    rw [zero_add] at h v
    refine ⟨t,t+2+2+t,bridge w,?_,by simp [u,l,v,show n = 2*t by unfold t;omega]⟩
    exact plain (bridge_labels w) (bridge_scores w) (by simp) h.swap
      (by omega) (by omega)
  obtain ⟨w,h,u,v,l⟩ := zig_odd (t+2+2) 0 t
  rw [zero_add] at h
  refine ⟨t,t+2+2+t+1,bridge w,?_,by simp [u,l,v,show n = 2*t+1 by unfold t;omega]⟩
  exact plain (bridge_labels w) (bridge_scores w) (by simp) h.swap
    (by omega) (by omega)

lemma two_stars {n : ℕ} (p : 0 < n) : CanLabel (ones 2) (ones 2) n := by
  obtain ⟨t,K,X,fx,ux,vx,xx,ax,bx⟩ := star_bridge n p
  obtain ⟨U,fu,uu,vu,xu,bu,su,au⟩ := singles t K K 0 2
  obtain ⟨V,fv,uv,vv,xv,bv,sv,av⟩ := singles (t+2) K K 0 2
  have f := complete_regular fx (fu.append fv.turn) (by simp [su,sv])
  refine ⟨_,by simp [ux,uu,vv],by simp [vx,vu,uv],by simp [xx,xu,xv],_,_,_,f,?_⟩
  simp only [add_a,add_b,turn_a,turn_b,bu,bv,add_us,add_vs,ux,vx,uu,vu,turn_us,turn_vs,uv,vv,add_zero,zero_add]
  omega

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part

lemma last_pairs (L K m s : ℕ) :
    ∃ Y, Strip Y ⟨L,K,m,0⟩ ⟨L+s+2,K,m,0⟩ ∧
      Y.us = ones s ∧ Y.vs = ones 2 ∧ Y.xs = 0 ∧
      Y.b+1+min s 1 = 2*(L+s+2) ∧ s*(L+1)+min s 1 ≤ Y.a := by
  cases s with
  | zero =>
    obtain ⟨U,f,u,v,x,b,_,a⟩ := singles L K m 0 2
    refine ⟨U.turn,f.turn,?_⟩
    simp [u,v,x,b];omega
  | succ s =>
    obtain ⟨U,f,u,v,x,b,_,a⟩ := singles L K m 0 s
    obtain ⟨V,g,u',v',x',b',_,a'⟩ := singles (L+s) K m 0 1
    obtain ⟨W,h,u'',v'',x'',b'',_,a''⟩ := singles (L+s+1) K m 0 1
    obtain ⟨Z,q,uz,vz,xz,bz,_,az⟩ := singles (L+s+1+1) K m 0 1
    refine ⟨_,((f.append g.turn).append h).append q.turn,?_,?_,?_,?_,?_⟩
    · simp [u,v',u'',vz,ones]
      rw [add_comm,singleton_add]
    · simp [v,u',v'',uz,ones]
    · simp [x,x',x'',xz]
    · simp [b,b''];omega
    · simp [b',bz]
      nlinarith [Nat.zero_le s]

lemma late_even (L P m t : ℕ) (tp : 0 < t) :
    ∃ T, Strip T ⟨L,P,m,0⟩ ⟨L+t,P+t,m,0⟩ ∧ T.us = {2*t} ∧ T.vs = 0 ∧ T.xs = 0 ∧
      T.b = 0 ∧ T.a = P+t := by
  obtain ⟨T,f,u,v,x,b,a,g,k⟩ := u_even_batch L P m 0 {t} (by simpa [Pos])
  have := k (by simp)
  simp at f u a g this
  exact ⟨T,f,u,v,x,b,by omega⟩

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part

lemma third_credit (L H t s c d K z w y : ℕ) (tp : 0 < t)
    (hp : H = L+t+s+2) (hk : H ≤ K) (minU : 1 ≤ s+c+d)
    (odd : 2*z = c*(2*K+c+1)) (even : d*(H+1) ≤ w)
    (late : s*(L+t+1)+min s 1 ≤ y) :
    c+t+s+1 < z+w+y+min s 1 := by
  have g : c*(H+1) ≤ z := by
    have u := Nat.mul_le_mul_left c hk
    linarith only [odd,u,Nat.le_mul_self c]
  by_cases p : 1 ≤ c+d
  · have v := Nat.mul_le_mul_right H p
    linarith only [v,hp,g,even,Nat.zero_le L,Nat.zero_le d,Nat.zero_le y,Nat.zero_le (min s 1)]
  have e : min s 1 = 1 := by omega
  have f := Nat.mul_le_mul_right (L+t) (show 1 ≤ s by omega)
  have ce : c = 0 := by omega
  linarith only [late,e,f,ce,Nat.zero_le z,Nat.zero_le w,Nat.zero_le L]

set_option maxHeartbeats 2000000 in
lemma two_tips_even {n : ℕ} (x : Spine n) (C D : Bag) (s t : ℕ) (cp : Pos C)
    (dp : Pos D) (tp : 0 < t) (minU : 1 ≤ s+C.card+D.card) :
    CanLabel (arms s C (t ::ₘ D)) (ones 2) n := by
  let L := 0+C.sum+D.sum+x.m
  let H := L+t+s+2
  let P := H+C.sum+D.sum+x.m+x.i
  let K := P+t
  let m := K+C.card+x.j
  obtain ⟨W,fw,uw,vw,xw,bw,aw⟩ := u_odd_batch 0 H K 0 C cp
  obtain ⟨E,fe,ue,ve,xe,be,ae,_,_⟩ := u_even_batch (0+C.sum) (H+C.sum) (K+C.card) 0 D dp
  obtain ⟨X,fx,ux,vx,xx,bx,ax⟩ := link x (0+C.sum+D.sum) (H+C.sum+D.sum) (K+C.card) 0
  obtain ⟨T,ft,ut,vt,xt,bt,at'⟩ := late_even L P m t tp
  obtain ⟨Y,fy,uy,vy,xy,by',ay⟩ := last_pairs (L+t) K m s
  have f := plain_fit ((fw.append fe).append fx) (ft.append fy)
  have b : D.card*(H+1) ≤ E.a := le_trans (Nat.mul_le_mul_left D.card (by omega)) ae
  have g := third_credit L H t s C.card D.card K W.a E.a Y.a tp rfl
    (by unfold K P;omega) minU aw b ay
  have pp : P = H+L+x.i := by unfold P L;omega
  have h := x.kind
  change X.b = m at bx
  change (x.i = 1 ∧ x.j = 1 ∧ X.a = P) ∨ _ at ax
  have o : P+x.j ≤ X.a+x.i := by unfold K at ax;omega
  refine solve_order f ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [add_us,uw,ue,ux,ut,uy,arms,ev_cons,zero_add,add_zero]
    rw [← singleton_add];ac_rfl
  · simp [vw,ve,vx,vt,vy]
  · simp [xw,xe,xx,xt,xy]
  · simp;omega
  · simp only [add_b,bw,be,bx,bt]
    change P+m < _
    unfold H at pp
    omega
  · simp only [add_b,bw,be,bx,bt,add_a,at']
    unfold m K
    unfold H at pp
    omega

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open Part

lemma end_odd {n : ℕ} (x : Spine n) (C : Bag) (s t : ℕ)
    (cp : Pos C) (pos : 1 ≤ C.card) (least : t ≤ C.sum)
    (tiny : n = 2 → s = 0 → C.sum = 1 → False) :
    CanLabel (ones s + odds C + {2*t+1}) (ones 2) n := by
  let L := 0+C.sum+x.m
  let H := L+t+1+s+2
  let P := H+C.sum+x.m+x.i
  let K := P+t
  let m := K+C.card+x.j
  obtain ⟨W,fw,uw,vw,xw,bw,aw⟩ := u_odd_batch 0 H K 0 C cp
  obtain ⟨X,fx,ux,vx,xx,bx,ax⟩ := link x (0+C.sum) (H+C.sum) (K+C.card) 0
  obtain ⟨T,ft,ut,vt,xt,bt,at'⟩ := plain_odd L P m 0 t
  obtain ⟨Y,fy,uy,vy,xy,by',ay⟩ := last_pairs (L+t+1) K m s
  have f := plain_fit (fw.append fx) (ft.append fy)
  have a : K+C.card ≤ W.a := by
    linarith only [aw,Nat.le_mul_self C.card,Nat.mul_le_mul_right K pos]
  have a' : 2*s ≤ Y.a := by
    have w := Nat.mul_le_mul_left s (show 2 ≤ L+t+1+1 by omega)
    linarith only [w,ay,Nat.zero_le (min s 1)]
  have lk : 0 < C.sum := by have := cp.size;omega
  have pp : P = H+L+x.i := by unfold P L;omega
  have h := x.kind
  have hn := x.eq
  change X.b = m at bx
  change (x.i = 1 ∧ x.j = 1 ∧ X.a = P) ∨ _ at ax
  refine solve_order f ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [add_us,uw,ux,ut,uy,add_zero];ac_rfl
  · simp [vw,vx,vt,vy]
  · simp [xw,xx,xt,xy]
  · simp;omega
  · simp only [add_b,bw,bx,bt]
    change P+m < _
    unfold H at pp;omega
  · simp only [add_b,bw,bx,bt,add_a,at']
    unfold m at *
    unfold K at *
    unfold H at pp
    unfold L at *
    have nq : n ≠ 2 ∨ s ≠ 0 ∨ C.sum ≠ 1 := by tauto
    omega

lemma two_tips_odd {n : ℕ} (x : Spine n) (C : Bag) (s t : ℕ)
    (cp : Pos C) (pos : 1 ≤ C.card) (least : t ≤ C.sum) :
    CanLabel (ones s + odds C + {2*t+1}) (ones 2) n := by
  by_cases e : n = 2 ∧ s = 0 ∧ C.sum = 1
  · obtain ⟨rfl,rfl,eq⟩ := e
    have := cp.size
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show C.card = 1 by omega)
    simp at eq
    simp [eq] at least
    subst i
    interval_cases t
    · simpa [odds] using two_three_one
    · simpa [odds] using two_three_three
  exact end_odd x C s t cp pos least (by tauto)

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


lemma with_tips {n : ℕ} (x : Spine n) (s : ℕ) (C D : Bag) (cp : Pos C) (dp : Pos D)
    (minU : 2 ≤ s+C.card+D.card) : CanLabel (arms s C D) (ones 2) n := by
  by_cases d : 0 < D.card
  · obtain ⟨t,D',tp,d',rfl⟩ := peel_pos D dp d
    rw [card_cons] at minU
    exact two_tips_even x C D' s t cp d' tp (by omega)
  have dz : D = 0 := card_eq_zero.mp (by omega)
  subst D
  simp only [card_zero,add_zero] at minU
  by_cases c : 0 < C.card
  · cases s with
    | zero =>
      obtain ⟨i,hi,g⟩ := exists_min_image id (card_pos.mp c)
      obtain ⟨T,rfl⟩ := exists_cons_of_mem hi
      rw [card_cons] at minU
      obtain ⟨j,b,u,v,f⟩ := peel_pos T cp.cons_parts.2 (by omega)
      have h : j ∈ T := by simp [f]
      have l : i ≤ j := g j (by simp [h])
      have a : i ≤ T.sum := l.trans (single_le_sum (fun n _ => Nat.zero_le n) _ h)
      have k := two_tips_odd x T 0 i cp.cons_parts.2 (by omega) a
      simp only [arms,ev_zero,add_zero,odd_cons,ones_zero,zero_add] at *
      rw [← singleton_add,add_comm]
      exact k
    | succ s =>
      have k := two_tips_odd x C s 0 cp c (Nat.zero_le _)
      simp only [arms,ev_zero,add_zero,ones_add]
      rw [add_right_comm]
      exact k
  have cz : C = 0 := card_eq_zero.mp (by omega)
  subst C
  have p : 0 < n := by have := x.kind;have := x.eq;omega
  simpa [arms] using star_pair (two_stars p) s (by simpa using minU)

lemma asymmetric {n : ℕ} (x : Spine n) (a r : ℕ) (C D B E : Bag)
    (cp : Pos C) (dp : Pos D) (bp : Pos B) (ep : Pos E)
    (deg : r+B.card+E.card ≤ a+C.card+D.card)
    (minV : 2 ≤ r+B.card+E.card) (tie : r+B.card+E.card = a+C.card+D.card → a ≤ r) :
    CanLabel (arms a C D) (arms r B E) n := by
  by_cases e : 0 < E.card
  · exact has_even x a r C D B E cp dp ep e deg minV tie
  have ez : E = 0 := card_eq_zero.mp (by omega)
  subst E
  simp only [card_zero,add_zero] at deg minV tie
  by_cases d : r+B.card = a+C.card+D.card ∧ a = r ∧ 0 < D.card
  · exact (has_even x r a B 0 C D bp Pos.nil dp d.2.2 (by simp;omega) (by omega)
      (by omega)).turn
  by_cases b : 0 < B.card
  · obtain ⟨t,T,tp,_,rfl⟩ := peel_pos B bp b
    simp only [card_cons] at deg minV tie d
    have k := case_II x a C D (all_odd r T) cp dp t tp
      (by rw [all_odd_card];omega) (by rw [all_odd_card];omega) (by rw [all_odd_card];omega)
    rw [all_odd_odds] at k
    simp only [arms,ev_zero,add_zero,odd_cons,add_cons] at *
    rw [← singleton_add,add_comm _ (ones r + odds T)]
    exact k
  have bz : B = 0 := card_eq_zero.mp (by omega)
  subst B
  simp only [card_zero,add_zero] at deg minV
  have h := one_side (with_tips x a C D cp dp (by omega)) r minV (by simpa)
  simpa [arms] using h

theorem label_arms (U V : Bag) (n : ℕ) (up : Pos U) (vp : Pos V) (np : 0 < n)
    (a : 2 ≤ U.card) (b : 2 ≤ V.card) : CanLabel U V n := by
  obtain ⟨x⟩ := spine np
  obtain ⟨s,C,D,cp,dp,rfl⟩ := split_arms U up
  obtain ⟨r,B,E,bp,ep,rfl⟩ := split_arms V vp
  rw [arms_card] at a b
  by_cases h : r+B.card+E.card < s+C.card+D.card ∨
      (r+B.card+E.card = s+C.card+D.card ∧ s ≤ r)
  · exact asymmetric x s r C D B E cp dp bp ep (by omega) b (by omega)
  exact (asymmetric x r s B E C D bp ep cp dp (by omega) a (by omega)).turn

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


lemma tips_subset (U : Arms) : U.tips ≤ U.edges := by
  induction U using Multiset.induction_on with
  | empty => simp [Bundle.tips]
  | cons w U ih =>
    have h : w.fst ∈ w.edges := by cases w <;> simp
    simpa [Bundle.tips,Bundle.edges] using add_le_add (singleton_le.mpr h) ih

lemma two_in_bundle (U : Arms) (s : Bag) (h : s ∈ U.inner) : s.card = 2 := by
  obtain ⟨w,_,q⟩ := mem_bind.mp h
  exact pair_node s q

def Part.small (P : Part) := P.u.inner + P.v.inner + P.x.inner
def Part.aBag (P : Part) := P.u.ends + P.x.tips
def Part.bBag (P : Part) := P.v.ends + P.x.ends
def Part.inc (P : Part) := P.aBag ::ₘ P.bBag ::ₘ
  (P.tips.map (fun i => ({i} : Bag)) + P.small)

@[simp] lemma sum_aBag (P : Part) : P.aBag.sum = P.a := by simp [Part.aBag,Part.a]
@[simp] lemma sum_bBag (P : Part) : P.bBag.sum = P.b := by simp [Part.bBag,Part.b]
@[simp] lemma card_aBag (P : Part) : P.aBag.card = P.us.card+P.xs.card := by
  simp [Part.aBag,Part.us,Part.xs]
@[simp] lemma card_bBag (P : Part) : P.bBag.card = P.vs.card+P.xs.card := by
  simp [Part.bBag,Part.vs,Part.xs]
@[simp] lemma map_small (P : Part) : P.small.map Multiset.sum = P.scores := by
  simp [Part.small,Part.scores,Bundle.scores]

lemma Strong.distinct {P : Part} (s : Strong P) : (P.inc.map Multiset.sum).Nodup := by
  obtain ⟨t,k,m,f,a,b,d,_,_⟩ := s
  have hl := f.labels
  have ht := f.tips
  have hs := f.sums
  have le : P.tips ≤ P.labels := (add_le_add (tips_subset _) (tips_subset _)).trans
    (Multiset.le_add_right _ _)
  rw [hl] at le
  have ct := nodup_of_le le (numbers_dup _)
  have sep : Band 0 t P.tips := by
    refine ⟨Nat.zero_le _,ct,fun i hi => ⟨?_,ht i hi⟩⟩
    exact (mem_numbers.mp (Multiset.mem_of_le le hi)).1
  have y := sep.add hs
  have ex : ∀ i, k < i → i ∉ P.tips+P.scores :=
    fun i hi h => hi.not_ge (y.bound i h).2
  have g : (P.inc.map Multiset.sum) = P.a ::ₘ P.b ::ₘ (P.tips + P.scores) := by
    simp [Part.inc,map_map,Function.comp_def]
  rw [g,nodup_cons,nodup_cons,mem_cons]
  exact ⟨by simp [d,ex P.a a],ex P.b b,y.distinct⟩

lemma Fits.kind {P : Part} {t k m : ℕ} (f : Fits P t k m) (S : Bag) (h : S ∈ P.inc) :
    (S.card = P.us.card+P.xs.card ∧ S.sum = P.a) ∨
    (S.card = P.vs.card+P.xs.card ∧ S.sum = P.b) ∨
    (S.card = 1 ∧ S.sum ≤ t) ∨ (S.card = 2 ∧ t < S.sum ∧ S.sum ≤ k) := by
  simp only [Part.inc,mem_cons,mem_add,mem_map] at h
  rcases h with rfl|rfl|⟨i,hi,rfl⟩|hi
  · exact Or.inl ⟨card_aBag _,sum_aBag _⟩
  · exact Or.inr (Or.inl ⟨card_bBag _,sum_bBag _⟩)
  · exact Or.inr (Or.inr (Or.inl (by simp [f.tips i hi])))
  right;right;right
  refine ⟨?_,f.sums.bound _ ?_⟩
  · simp only [Part.small,mem_add] at hi
    rcases hi with (hi|hi)|hi <;> exact two_in_bundle _ _ hi
  rw [← map_small]
  exact mem_map_of_mem _ hi

lemma Strong.monotone {P : Part} (s : Strong P) (hu : 2 ≤ P.us.card) (hv : 2 ≤ P.vs.card)
    (hx : P.xs.card = 1) (A B : Bag) (ha : A ∈ P.inc) (hb : B ∈ P.inc)
    (h : A.card < B.card) : A.sum < B.sum := by
  obtain ⟨t,k,m,f,a,b,_,l,r⟩ := s
  have := f.sums.le
  have := f.kind A ha
  have := f.kind B hb
  omega

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


variable {E : Type}

@[simp] lemma Bundle.rel_edges (U : Bundle E) (f : E → ℕ) :
    Bundle.edges (U.map (Wire.relabel f)) = U.edges.map f := by simp [edges,Multiset.bind_map,Multiset.map_bind]
@[simp] lemma Bundle.rel_tips (U : Bundle E) (f : E → ℕ) :
    Bundle.tips (U.map (Wire.relabel f)) = U.tips.map f := by simp [tips,map_map,Function.comp_def]
@[simp] lemma Bundle.rel_ends (U : Bundle E) (f : E → ℕ) :
    Bundle.ends (U.map (Wire.relabel f)) = U.ends.map f := by simp [ends,map_map,Function.comp_def]
@[simp] lemma Bundle.rel_inner (U : Bundle E) (f : E → ℕ) :
    Bundle.inner (U.map (Wire.relabel f)) = U.inner.map (Multiset.map f) := by
  simp [inner,Multiset.bind_map,Multiset.map_bind]

lemma transported (U V : Bundle E) (x : Wire E) (P : Part) (f : E → ℕ)
    (u : U.map (Wire.relabel f) = P.u) (v : V.map (Wire.relabel f) = P.v)
    (z : ({x.relabel f} : Arms) = P.x) :
    (U.edges + V.edges + x.edges).map f = P.labels ∧
      ((x.fst ::ₘ U.ends) ::ₘ (x.last ::ₘ V.ends) ::ₘ
        (U.nodes + V.nodes + x.inner)).map (Multiset.map f) = P.inc := by
  constructor
  · simp [Part.labels,← u,← v,← z,show ∀ w : Wire ℕ, Bundle.edges {w} = w.edges by
      intro;simp [Bundle.edges]]
  simp only [Part.inc,Part.aBag,Part.bBag,Part.tips,Part.small,← u,← v,← z,
    Bundle.rel_ends,Bundle.rel_inner,Bundle.rel_tips,Bundle.nodes,Multiset.map_add,map_cons,
    map_map,Function.comp_def,map_singleton]
  simp [Bundle.tips,Bundle.ends,Bundle.inner,map_map,Function.comp_def,← singleton_add]
  ac_rfl

lemma realize (M A B : Multiset E) (R : Multiset (Multiset E))
    (d : M.Nodup) (h : Assembled M A B R) (a : 3 ≤ A.card) (b : 3 ≤ B.card) :
    ∃ (f : E → ℕ) (P : Part), M.map f = numbers M.card ∧
      (A ::ₘ B ::ₘ R).map (Multiset.map f) = P.inc ∧ Strong P ∧
      2 ≤ P.us.card ∧ 2 ≤ P.vs.card ∧ P.xs.card = 1 := by
  obtain ⟨U,V,x,rfl,rfl,rfl,rfl⟩ := h
  have hu : 2 ≤ U.shape.card := by simpa using a
  have hv : 2 ≤ V.shape.card := by simpa using b
  obtain ⟨P,up,vp,xp,s⟩ := label_arms U.shape V.shape x.len (fun _ => Bundle.shape_pos)
    (fun _ => Bundle.shape_pos) x.pos hu hv
  obtain ⟨y,hy,ey⟩ := map_eq_singleton.mp xp
  obtain ⟨f,l,r,w⟩ := Bundle.place_three U V x P.u P.v y d up.symm vp.symm ey.symm
  obtain ⟨fl,ft⟩ := transported U V x P f l r (by rw [w,hy])
  refine ⟨f,P,?_,ft,s,by rw [up];exact hu,by rw [vp];exact hv,by simp [xp]⟩
  obtain ⟨_,_,m,fm,_⟩ := s
  rw [fm.labels] at fl
  have c := congrArg Multiset.card fl
  simp only [card_map,numbers_card] at c
  rw [fl,c]

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def atVertex (v : V) := (G.incidenceFinset v).val
def inventory := (Finset.univ : Finset V).val.map (atVertex G)
@[simp] lemma atVertex_card (v : V) : (atVertex G v).card = G.degree v :=
  G.card_incidenceFinset_eq_degree _
lemma vertex_mem (v : V) : atVertex G v ∈ inventory G :=
  mem_map_of_mem _ (Finset.mem_val.mpr (Finset.mem_univ _))

lemma incidence_count (v : V) (e : Sym2 V) :
    count e (atVertex G v) = if e ∈ G.edgeSet ∧ v ∈ e then 1 else 0 := by
  have m : e ∈ atVertex G v ↔ e ∈ G.edgeSet ∧ v ∈ e := by
    rw [atVertex,Finset.mem_val,mem_incidenceFinset]
    rfl
  split_ifs with h
  · exact count_eq_one_of_mem (G.incidenceFinset v).nodup (m.mpr h)
  · exact count_eq_zero.mpr (mt m.mp h)

lemma balance :
    (inventory G).join = G.edgeFinset.val + G.edgeFinset.val := by
  ext e
  change count e ((Finset.univ : Finset V).val.bind (atVertex G)) = _
  rw [count_bind,Finset.sum_map_val,count_add]
  simp only [incidence_count]
  induction e using Sym2.inductionOn with
  | _ u v =>
    by_cases g : s(u,v) ∈ G.edgeSet
    · have neq : u ≠ v := ((G.mem_edgeSet).mp g).ne
      have c := count_eq_one_of_mem G.edgeFinset.nodup
        (Finset.mem_val.mpr (mem_edgeFinset.mpr g))
      have f : (Finset.univ.filter fun w : V => w = u ∨ w = v) = {u,v} := by
        ext;simp
      simp only [g,true_and,Sym2.mem_iff,c]
      rw [Finset.sum_boole,f,Finset.card_pair neq]
      simp
    · have c := count_eq_zero.mpr (show s(u,v) ∉ G.edgeFinset.val by simpa)
      simp [g,c]

lemma meet (p q : Multiset (Multiset (Sym2 V))) {u v : V} (h : G.Adj u v)
    (hp : atVertex G u ∈ p) (hq : atVertex G v ∈ q) :
    ∃ e, e ∈ p.join ∧ e ∈ q.join := by
  refine ⟨s(u,v),mem_join.mpr ⟨_,hp,?_⟩,mem_join.mpr ⟨_,hq,?_⟩⟩
  · exact Finset.mem_val.mpr (mem_incidenceFinset.mpr ((G.mem_incidenceSet u v).mpr h))
  · rw [Sym2.eq_swap]
    exact Finset.mem_val.mpr (mem_incidenceFinset.mpr ((G.mem_incidenceSet v u).mpr h.symm))

lemma tree_data (g : G.IsTree) (size : 3 ≤ Fintype.card V) :
    IncTree G.edgeFinset.val (inventory G) := by
  refine ⟨G.edgeFinset.nodup,?_,balance G,?_⟩
  · simp [inventory,← g.card_edgeFinset]
  intro p q e hp hq
  obtain ⟨A,a⟩ := exists_mem_of_ne_zero hp
  obtain ⟨B,b⟩ := exists_mem_of_ne_zero hq
  have a' : A ∈ inventory G := by rw [e];simp [a]
  have b' : B ∈ inventory G := by rw [e];simp [b]
  obtain ⟨u,_,rfl⟩ := mem_map.mp a'
  obtain ⟨v,_,rfl⟩ := mem_map.mp b'
  by_cases t : atVertex G v ∈ p
  · haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨z,hz⟩ := exists_ne v
    obtain ⟨w,_⟩ := g.connected.exists_isPath v z
    obtain ⟨d,_,hh,_⟩ := w.exists_boundary_dart {v} (by simp) (by simp [hz])
    have h : G.Adj v d.toProd.2 := by simpa only [show d.toProd.1 = v from hh] using d.adj
    have m : s(v,d.toProd.2) ∈ atVertex G v :=
      Finset.mem_val.mpr (mem_incidenceFinset.mpr ((G.mem_incidenceSet _ _).mpr h))
    exact ⟨_,mem_join.mpr ⟨_,t,m⟩,mem_join.mpr ⟨_,b,m⟩⟩
  obtain ⟨w,_⟩ := g.connected.exists_isPath u v
  obtain ⟨d,_,f,h⟩ := w.exists_boundary_dart {z | atVertex G z ∈ p} a t
  have c := vertex_mem G d.toProd.2
  rw [e,mem_add] at c
  exact meet G p q d.adj f (c.resolve_left h)

end Spider
end

open scoped Classical
noncomputable section
namespace Spider
open Multiset


open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma two_hubs (g : G.IsTree) (size : 3 ≤ Fintype.card V)
    (h : (Finset.univ.filter fun v : V => 3 ≤ G.degree v).card = 2) :
    ∃ (f : Sym2 V → ℕ) (P : Part), G.edgeFinset.val.map f = numbers G.edgeFinset.card ∧
      (inventory G).map (Multiset.map f) = P.inc ∧ Strong P ∧
      2 ≤ P.us.card ∧ 2 ≤ P.vs.card ∧ P.xs.card = 1 := by
  obtain ⟨u,v,hne,hs⟩ := Finset.card_eq_two.mp h
  have eh : ∀ w : V, 3 ≤ G.degree w ↔ w = u ∨ w = v := by
    intro w
    have e : 3 ≤ G.degree w ↔ w ∈ Finset.univ.filter (fun x : V => 3 ≤ G.degree x) := by simp
    rw [e,hs];simp
  obtain ⟨T,ht⟩ := exists_cons_of_mem (Finset.mem_val.mpr (Finset.mem_univ u))
  have hv : v ∈ T := by
    have r : v ∈ (Finset.univ : Finset V).val := by simp
    rw [ht,mem_cons] at r
    exact r.resolve_left hne.symm
  obtain ⟨S,hv⟩ := exists_cons_of_mem hv
  rw [hv] at ht
  have hdup := (Finset.univ : Finset V).nodup
  rw [ht,nodup_cons,nodup_cons,mem_cons] at hdup
  have e : inventory G = atVertex G u ::ₘ atVertex G v ::ₘ S.map (atVertex G) := by
    unfold inventory;rw [ht,map_cons,map_cons]
  have data := tree_data G g size
  rw [e] at data ⊢
  refine realize _ _ _ _ G.edgeFinset.nodup (decompose _ _ _ _ data ?_)
    (by rw [atVertex_card,eh];simp) (by rw [atVertex_card,eh];simp)
  intro s h
  obtain ⟨i,hi,rfl⟩ := mem_map.mp h
  have n : ¬ 3 ≤ G.degree i := by
    rw [eh];rintro (rfl|rfl)
    · exact hdup.1 (.inr hi)
    · exact hdup.2.1 hi
  rw [atVertex_card];omega

lemma bij_on {f : Sym2 V → ℕ} (e : G.edgeFinset.val.map f = numbers G.edgeFinset.card) :
    Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) := by
  have m : ∀ i, i ∈ Set.Icc 1 G.edgeFinset.card ↔ ∃ z ∈ G.edgeSet, f z = i := by
    intro i
    change (1 ≤ i ∧ i ≤ G.edgeFinset.card) ↔ _
    simp only [← mem_numbers,← e,mem_map,Finset.mem_val,mem_edgeFinset]
  have d := (nodup_map_iff_inj_on G.edgeFinset.nodup).mp
    (show (G.edgeFinset.val.map f).Nodup by rw [e];exact numbers_dup _)
  exact ⟨fun i h => (m _).mpr ⟨i,h,rfl⟩,
    fun x hx y hy w => d x (by simpa) y (by simpa) w,fun i h => (m i).mp h⟩

theorem double_spider (g : G.IsTree) (size : 3 ≤ Fintype.card V)
    (h : (Finset.univ.filter fun v : V => 3 ≤ G.degree v).card = 2) :
    ∃ f : Sym2 V → ℕ, Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e) ∧
      ∀ u v : V, G.degree u < G.degree v →
        (∑ e ∈ G.incidenceFinset u, f e) < (∑ e ∈ G.incidenceFinset v, f e) := by
  obtain ⟨f,P,e,l,s,u,v,x⟩ := two_hubs G g size h
  refine ⟨f,bij_on G e,?_,?_⟩
  · have d := s.distinct
    rw [← l,inventory,Multiset.map_map,Multiset.map_map] at d
    have i := (nodup_map_iff_inj_on (Finset.univ : Finset V).nodup).mp d
    intro a b r
    exact i a (by simp) b (by simp) (by simpa [Function.comp_def,atVertex,Finset.sum_map_val] using r)
  · intro a b r
    have m : ∀ w, (atVertex G w).map f ∈ P.inc := fun w => by
      rw [← l];exact mem_map_of_mem _ (vertex_mem G w)
    have j := s.monotone u v x _ _ (m a) (m b) (by simpa)
    simpa [atVertex,Finset.sum_map_val] using j

end Spider
end

theorem Conjectures.AntimagicGraphs.DoubleSpidersStronglyAntimagic : (by
  let IsStronglyAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e) ∧
        (∀ u v : V, G.degree u < G.degree v →
          (∑ e ∈ G.incidenceFinset u, f e) < (∑ e ∈ G.incidenceFinset v, f e))
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsTree → 3 ≤ Fintype.card V →
    (Finset.univ.filter (fun v : V => 3 ≤ G.degree v)).card ≤ 2 →
    IsStronglyAntimagic G) := by
  intro _ V _ _ G _ tree size hubs
  by_cases one : (Finset.univ.filter (fun v : V => 3 ≤ G.degree v)).card ≤ 1
  · exact AntimagicCSE.spider_strongly_antimagic _ V G rfl tree size one
  exact Spider.double_spider G tree size (by omega)
