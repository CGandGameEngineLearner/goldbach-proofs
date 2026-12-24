import Mathlib
import Conjectures.Vizing.OneEdgeDropAndPackingPairCompletion
import Conjectures.Vizing.PackingInMinimumDominatingSetBound
import Conjectures.Vizing.SharpPackingProductCorrection

/- SPDX-License-Identifier: Apache-2.0
The nested signal criterion is from F. Doublet, Vizing's domination
conjecture when both domination numbers are four (2026), section 4,
https://aixiv.online/abs/2612.06628. Here we give a weighted version via
an abstract two-set splitting lemma. For the packing estimate we combine
the three prior Goldbach results imported above. -/
namespace LayerSignals
open Finset
noncomputable section
open scoped Classical

abbrev cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
  fun {_} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
def minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
  fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
def N : {A : Type} → [Fintype A] → SimpleGraph A → A → Finset A :=
  fun {_} _ K v => Finset.univ.filter (fun u => u = v ∨ K.Adj u v)
def pack : {A : Type} → SimpleGraph A → Finset A → Prop :=
  fun {A} K P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
    ¬ ∃ z : A, (u = z ∨ K.Adj u z) ∧ (v = z ∨ K.Adj v z)
def hasFR : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
  fun {A} _ K k => ∃ (a : ℕ) (w : Finset A → ℕ), 0 < a ∧ w ∅ = 0 ∧
    a * k ≤ ∑ T : Finset A, w T ∧
    ∀ X : Finset A,
      (∑ T ∈ Finset.univ.filter (fun T => (∃ v ∈ T, v ∈ X) ∨ cov K X T), w T) ≤ a * X.card
abbrev sig : {A : Type} → [Fintype A] → (A → Finset A) → Finset A → Finset A → Prop :=
  fun {_} _ P S J => ∃ x ∈ S, P x = Finset.univ ∨ (P x ∩ J).Nonempty
def bill : {A : Type} → [Fintype A] → (A → Finset A) → (A → Finset A) → Finset A → Finset A → ℕ :=
  fun {_} _ P Q S J => if sig P S J ∨ ¬ sig Q J S then 1 else 0
def hasSignalCert : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
  fun {A} _ K k => ∃ (q m : ℕ) (P Q : Fin m → A → Finset A) (a : Fin m → ℕ),
    0 < q ∧ (∀ i x, P i x ⊆ Q i x) ∧ k * q ≤ ∑ i, a i ∧
    ∀ S J : Finset A, (Finset.univ \ S.biUnion (N K)) ⊆ J →
      ∑ i, a i * (bill (P i) (Q i) S J + bill (Q i) (P i) S J) ≤ 2 * q * S.card

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {g h k : ℕ} {P : Finset V} {D : Finset (V × W)}

def maxPack (G : SimpleGraph V) (u : ℕ) :=
  IsGreatest {m : ℕ | ∃ S : Finset V, S.card = m ∧ pack G S} u

lemma largest (G : SimpleGraph V) : ∃ u,maxPack G u := by
  let F := univ.filter fun S : Finset V => pack G S
  have ne : F.Nonempty := ⟨∅,by simp [F,pack]⟩
  obtain ⟨U,hu,top⟩ := exists_max_image F card ne
  refine ⟨U.card,⟨U,rfl,(mem_filter.mp hu).2⟩,?_⟩
  rintro _ ⟨S,rfl,hs⟩
  exact top S (mem_filter.mpr ⟨mem_univ _,hs⟩)

lemma packing (G : SimpleGraph V) (S : Finset V) :
    pack G S ↔ ∀ x ∈ S,∀ y ∈ S,x ≠ y → Disjoint (N G x) (N G y) := by
  constructor
  · intro a x hx y hy ne
    refine disjoint_left.mpr fun z hz h => a x hx y hy ne ⟨z,?_,?_⟩
    · rcases (mem_filter.mp hz).2 with b|b
      · exact .inl b.symm
      · exact .inr b.symm
    rcases (mem_filter.mp h).2 with b|b
    · exact .inl b.symm
    · exact .inr b.symm
  rintro a x hx y hy ne ⟨z,u,v⟩
  refine disjoint_left.mp (a x hx y hy ne) (show z ∈ N G x from ?_) ?_
  · exact mem_filter.mpr ⟨mem_univ _,u.imp Eq.symm SimpleGraph.Adj.symm⟩
  exact mem_filter.mpr ⟨mem_univ _,v.imp Eq.symm SimpleGraph.Adj.symm⟩

lemma pack_bound (hg : 3 ≤ g) (mg : minD G univ g) (mh : minD H univ h)
    (dom : cov (G.boxProd H) D univ) (pk : pack G P) (size : P.card = g - 2)
    (rem : minD G (univ \ P.biUnion (N G)) 2) :
    (3*g*g - 4*g + 4)*h ≤ 3*g*D.card := by
  cases isEmpty_or_nonempty W with
  | inl emp =>
    have hz : h ≤ 0 := mh.2 ⟨∅,rfl,fun v => isEmptyElim v⟩
    simp [Nat.eq_zero_of_le_zero hz]
  | inr ne =>
    have nV : Nonempty V := (card_pos.mp (by omega : 0 < P.card)).to_subtype.map Subtype.val
    have c : g - P.card = 2 := by omega
    have e : (univ \ P.biUnion (N G)) = univ.filter (fun v => ¬∃ u ∈ P,u = v ∨ G.Adj u v) := by
      ext v
      simp [N,eq_comm,SimpleGraph.adj_comm]
    rw [e] at rem
    have extn := (Conjectures.Vizing.OneEdgeDropAndPackingPairCompletion V G g (by omega) mg).1 P
      (by omega)
    rw [c] at extn
    obtain ⟨Q,sub,cardQ,covQ⟩ := extn.mp rem
    obtain ⟨u,hu⟩ := largest G
    obtain ⟨v,hv⟩ := largest H
    have l : P.card ≤ u := hu.2 ⟨P,rfl,pk⟩
    have a := Conjectures.Vizing.PackingInMinimumDominatingSetBound V W G H g h v Q P D
      mg mh hv dom cardQ covQ sub pk
    have b := Conjectures.Vizing.SharpPackingProductCorrection V W G H D
      (fun x => dom x (mem_univ _)) g h u v mg mh (by simpa only [maxPack,packing,N] using hu)
        (by simpa only [maxPack,packing,N] using hv)
    rw [c] at a
    have add : g = P.card + 2 := by rw [size, Nat.sub_add_cancel (by omega)]
    rw [add] at b ⊢
    rw [← Nat.sub_add_comm (by nlinarith : 4*(P.card+2) ≤ 3*(P.card+2)*(P.card+2)),
      Nat.sub_mul,Nat.sub_le_iff_le_add]
    linarith only [Nat.mul_le_mul_left P.card a,b,Nat.mul_le_mul_right v l]

lemma connected (mg : minD G univ g)
    (common : ∀ u v : V, ∃ z : V,(u = z ∨ G.Adj u z) ∧ (v = z ∨ G.Adj v z))
    (S A B : Finset V) (lt : S.card < g) (na : A.Nonempty) (nb : B.Nonempty)
    (dis : Disjoint A B) (part : A ∪ B = univ \ S) : ∃ a ∈ A, ∃ b ∈ B,G.Adj a b := by
  by_contra! apart
  have side {x z : V} (hx : x ∈ A) (hz : x = z ∨ G.Adj x z) : z ∉ B := by
    rintro h
    rcases hz with rfl|a
    · exact disjoint_left.mp dis hx h
    exact apart x hx z h a
  have other {x z : V} (hx : x ∈ B) (hz : x = z ∨ G.Adj x z) : z ∉ A :=
    fun h => side h (hz.imp Eq.symm SimpleGraph.Adj.symm) hx
  have linked {x y : V} (hx : x ∈ A) (hy : y ∈ B) :
      ∃ z ∈ S, (x = z ∨ G.Adj x z) ∧ (y = z ∨ G.Adj y z) := by
    obtain ⟨z,u,v⟩ := common x y
    refine ⟨z,?_,u,v⟩
    by_contra no
    have p : z ∈ A ∪ B := part.symm ▸ mem_sdiff.mpr ⟨mem_univ _,no⟩
    exact (mem_union.mp p).elim (other hy v) (side hx u)
  apply lt.not_ge (mg.2 ⟨S,rfl,?_⟩)
  intro x _
  by_cases u : x ∈ S
  · exact ⟨x,u,.inl rfl⟩
  have p : x ∈ A ∪ B := part.symm ▸ mem_sdiff.mpr ⟨mem_univ _,u⟩
  rcases mem_union.mp p with h|h
  · obtain ⟨y,hy⟩ := nb
    obtain ⟨z,hz,v,_⟩ := linked h hy
    exact ⟨z,hz,v.imp Eq.symm SimpleGraph.Adj.symm⟩
  obtain ⟨y,hy⟩ := na
  obtain ⟨z,hz,_,v⟩ := linked hy h
  exact ⟨z,hz,v.imp Eq.symm SimpleGraph.Adj.symm⟩

/- A split lemma with no product graph or signal hypotheses.
A vertex paid twice belongs to A. Every paid vertex belongs to B.
An independent selection from the part not covered by A can move
from B into A without leaving a hole in the second cover. -/
lemma split_covers (H : SimpleGraph W) (A B : Finset W) (inc : A ⊆ B)
    (outside : ∀ y ∉ B, ∃ x ∈ A, H.Adj x y)
    (single : ∀ y ∉ A, ∃ x ∈ B, H.Adj x y) :
    ∃ U R : Finset W, cov H U univ ∧ cov H R univ ∧
      ∀ w : W → ℕ, (∑ y ∈ U,w y) + (∑ y ∈ R,w y) = (∑ y ∈ A,w y) + (∑ y ∈ B,w y) := by
  let F := univ.filter fun T : Finset W =>
    (∀ y ∈ T, ¬∃ x ∈ A,x = y ∨ H.Adj x y) ∧ ∀ x ∈ T,∀ y ∈ T,¬ H.Adj x y
  obtain ⟨I,hi,top⟩ := exists_max_image F card (show F.Nonempty from ⟨∅,by simp [F]⟩)
  obtain ⟨avoid,free⟩ := (mem_filter.mp hi).2
  have dis : Disjoint A I := disjoint_left.mpr fun x ha hx => avoid x hx ⟨x,ha,.inl rfl⟩
  have sub : I ⊆ B := by
    intro y hy
    by_contra m
    obtain ⟨x,hx,adj⟩ := outside y m
    exact avoid y hy ⟨x,hx,.inr adj⟩
  refine ⟨A ∪ I,B \ I,?_,?_,?_⟩
  · intro y _
    by_contra! miss
    have no : y ∉ I := fun e => (miss y (mem_union_right A e)).1 rfl
    have good : insert y I ∈ F := by
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl|h
        · rintro ⟨x,hx,u⟩
          exact u.elim (miss x (mem_union_left _ hx)).1 (miss x (mem_union_left _ hx)).2
        exact avoid z h
      intro x hx z hz
      rcases mem_insert.mp hx with rfl|ha <;> rcases mem_insert.mp hz with rfl|hb
      · exact H.loopless.irrefl _
      · exact fun a => (miss z (mem_union_right A hb)).2 a.symm
      · exact (miss x (mem_union_right A ha)).2
      · exact free x ha z hb
    have c := top _ good
    rw [card_insert_of_notMem no] at c
    omega
  · intro y _
    by_cases h : y ∈ B
    · by_cases m : y ∈ I
      · obtain ⟨x,hx,a⟩ := single y (fun ha => disjoint_left.mp dis ha m)
        exact ⟨x,mem_sdiff.mpr ⟨hx,fun i => free _ i _ m a⟩,.inr a⟩
      exact ⟨y,mem_sdiff.mpr ⟨h,m⟩,.inl rfl⟩
    obtain ⟨x,hx,a⟩ := outside y h
    exact ⟨x,mem_sdiff.mpr ⟨inc hx,disjoint_left.mp dis hx⟩,.inr a⟩
  intro w
  rw [sum_union dis,add_assoc,add_comm (∑ y ∈ I,w y),sum_sdiff sub]

def near (H : SimpleGraph W) (S : W → Finset V) (y : W) :=
  (univ.filter fun x => H.Adj x y).biUnion S

omit [Fintype V] in
lemma mem_near {S : W → Finset V} {u : V} {y : W} :
    u ∈ near H S y ↔ ∃ x,H.Adj x y ∧ u ∈ S x := by simp [near]

lemma relay (H : SimpleGraph W) (S : W → Finset V) (P : V → Finset V) (y : W)
    (h : sig P (near H S y) (S y)) :
    ∃ x,H.Adj x y ∧ sig P (S x) (near H S x) := by
  obtain ⟨v,hv,u⟩ := h
  obtain ⟨x,a,b⟩ := mem_near.mp hv
  refine ⟨x,a,v,b,u.imp_right ?_⟩
  rintro ⟨w,hw⟩
  obtain ⟨p,q⟩ := mem_inter.mp hw
  exact ⟨w,mem_inter.mpr ⟨p,mem_near.mpr ⟨y,a.symm,q⟩⟩⟩

lemma signal_mono {P Q : V → Finset V} (h : ∀ x,P x ⊆ Q x) (S J : Finset V) :
    sig P S J → sig Q S J := by
  rintro ⟨x,hx,e|⟨y,hy⟩⟩
  · exact ⟨x,hx,.inl (eq_univ_of_forall fun z => h x (by rw [e];exact mem_univ _))⟩
  exact ⟨x,hx,.inr ⟨y,inter_subset_inter (h x) Subset.rfl hy⟩⟩

lemma bills (H : SimpleGraph W) (S : W → Finset V) (P Q : V → Finset V) (h : ∀ x,P x ⊆ Q x)
    (w : W → ℕ) (r : ℕ) (lb : ∀ U,cov H U univ → r ≤ ∑ y ∈ U,w y) :
    2*r ≤ ∑ y, (bill P Q (S y) (near H S y) + bill Q P (S y) (near H S y)) * w y := by
  let pay (P Q : V → Finset V) (y : W) :=
    sig P (S y) (near H S y) ∨ ¬ sig Q (near H S y) (S y)
  let A := univ.filter (pay P Q)
  let B := univ.filter (pay Q P)
  have transfer (P Q : V → Finset V) (y : W) (a : y ∉ univ.filter (pay P Q)) :
      ∃ x ∈ univ.filter (pay Q P), H.Adj x y := by
    have s : sig Q (near H S y) (S y) := by_contra fun no =>
      a (mem_filter.mpr ⟨mem_univ _,.inr no⟩)
    obtain ⟨x,u,v⟩ := relay H S Q y s
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,.inl v⟩,u⟩
  have sub : A ⊆ B := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.imp (signal_mono h _ _) (mt (signal_mono h _ _))⟩
  obtain ⟨U,R,a,b,eq⟩ := split_covers H A B sub (transfer Q P) (transfer P Q)
  rw [two_mul]
  apply (Nat.add_le_add (lb U a) (lb R b)).trans
  rw [eq]
  simp only [A,B,sum_filter,pay,← sum_add_distrib,bill,add_mul,ite_mul,one_mul,zero_mul]
  apply le_of_eq
  congr!

def layer (D : Finset (V × W)) (y : W) := univ.filter fun x => (x,y) ∈ D

lemma requests (dom : cov (G.boxProd H) D univ) (y : W) :
    univ \ (layer D y).biUnion (N G) ⊆ near H (layer D) y := by
  intro x hx
  have no (v) (m : (v,y) ∈ D) (a : v = x ∨ G.Adj v x) : False :=
    (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,m⟩,
      mem_filter.mpr ⟨mem_univ _,a.imp Eq.symm SimpleGraph.Adj.symm⟩⟩)
  obtain ⟨⟨v,z⟩,h,r|r⟩ := dom (x,y) (mem_univ _)
  · cases r;exact (no x h (.inl rfl)).elim
  rcases SimpleGraph.boxProd_adj.mp r with ⟨e,rfl⟩|⟨e,rfl⟩
  · exact (no v h (.inr e)).elim
  exact mem_near.mpr ⟨z,e,mem_filter.mpr ⟨mem_univ _,h⟩⟩

lemma weight (D : Finset (V × W)) (w : W → ℕ) :
    ∑ y,(layer D y).card * w y = ∑ p ∈ D,w p.2 := by
  have eq : ∑ p ∈ D,w p.2 = ∑ p : V × W,if p ∈ D then w p.2 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [eq,Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro y _
  rw [← sum_filter]
  exact (sum_const_nat (m:=w y) (fun x _ => rfl)).symm

lemma weighted (w : W → ℕ) (r : ℕ) (cert : hasSignalCert G k) (dom : cov (G.boxProd H) D univ)
    (lb : ∀ U,cov H U univ → r ≤ ∑ y ∈ U,w y) : k*r ≤ ∑ p ∈ D,w p.2 := by
  obtain ⟨q,m,P,Q,a,hq,nest,total,limit⟩ := cert
  let b (i : Fin m) (y : W) :=
    bill (P i) (Q i) (layer D y) (near H (layer D) y) +
      bill (Q i) (P i) (layer D y) (near H (layer D) y)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*q by omega)
  calc
    2*q*(k*r) = k*q*(2*r) := by ring
    _ ≤ (∑ i,a i)*(2*r) := Nat.mul_le_mul_right _ total
    _ = ∑ i,a i*(2*r) := sum_mul ..
    _ ≤ ∑ i,a i*(∑ y,b i y*w y) :=
      sum_le_sum fun i _ => Nat.mul_le_mul_left (a i) (bills H _ _ _ (nest i) w r lb)
    _ = ∑ y,(∑ i,a i*b i y)*w y := by
      simp only [mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]
    _ ≤ ∑ y,2*q*(layer D y).card*w y := sum_le_sum fun y _ =>
      Nat.mul_le_mul_right _ (limit _ _ (requests dom y))
    _ = 2*q*(∑ p ∈ D,w p.2) := by simp only [mul_assoc,← mul_sum,weight]

lemma unit_weight (cert : hasSignalCert G k) (mh : minD H univ h) (dom : cov (G.boxProd H) D univ) :
    k*h ≤ D.card := by
  have lb (U) (c : cov H U univ) : h ≤ ∑ _ ∈ U,(1 : ℕ) := by
    simpa using (show h ≤ U.card from mh.2 ⟨U,rfl,c⟩)
  simpa using weighted (fun _ => 1) h cert dom lb

def signalSet (T : Finset V) (x : V) := if x ∈ T then (univ : Finset V) else ∅

lemma signalSet_iff (T S J : Finset V) :
    sig (signalSet T) S J ↔ ∃ x ∈ T,x ∈ S := by
  constructor
  · rintro ⟨x,hx,e⟩
    refine ⟨x,?_,hx⟩
    by_contra n
    simp only [signalSet,ite_eq_right n,empty_inter,Finset.not_nonempty_empty,or_false] at e
    exact notMem_empty x (e.symm ▸ mem_univ x)
  rintro ⟨x,hx,h⟩
  exact ⟨x,h,.inl (by simp [signalSet,hx])⟩

lemma embed (fr : hasFR G k) : hasSignalCert G k := by
  obtain ⟨a,w,ha,_,hw,lim⟩ := fr
  let e := (Fintype.equivFin (Finset V)).symm
  refine ⟨a,Fintype.card (Finset V),fun i => signalSet (e i),fun i => signalSet (e i),
    fun i => w (e i),ha,fun i x => Subset.rfl,?_,?_⟩
  · rw [e.sum_comp w,mul_comm]
    exact hw
  intro S J incl
  let val (T : Finset V) := w T * (bill (signalSet T) (signalSet T) S J +
    bill (signalSet T) (signalSet T) S J)
  change (∑ i,val (e i)) ≤ _
  rw [e.sum_comp]
  have b := lim S
  rw [sum_filter] at b
  calc
    _ ≤ ∑ T : Finset V, 2 * (if (∃ x ∈ T,x ∈ S) ∨ cov G S T then w T else 0) := by
      apply sum_le_sum
      intro T _
      have help (out : ¬∃ x ∈ T,x ∈ J) : cov G S T := by
        intro x hx
        have e : x ∈ S.biUnion (N G) := by_contra fun n =>
          out ⟨x,hx,incl (mem_sdiff.mpr ⟨mem_univ _,n⟩)⟩
        obtain ⟨u,hu,m⟩ := mem_biUnion.mp e
        exact ⟨u,hu,(mem_filter.mp m).2.imp Eq.symm SimpleGraph.Adj.symm⟩
      simp only [val,bill,signalSet_iff]
      split
      · next hit =>
        rw [ite_eq_left (hit.imp_right help)]
        omega
      simp
    _ ≤ 2*a*S.card := by rw [← mul_sum,mul_assoc];exact Nat.mul_le_mul_left 2 b
end
end LayerSignals

open LayerSignals

theorem Conjectures.Vizing.PackingDeficitTwoConnectivityAndNestedSignals : (by
  classical
  let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
    fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
  let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
    fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
  let N : {A : Type} → [Fintype A] → SimpleGraph A → A → Finset A :=
    fun {A} _ K v => Finset.univ.filter (fun u => u = v ∨ K.Adj u v)
  let pack : {A : Type} → SimpleGraph A → Finset A → Prop :=
    fun {A} K P => ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
      ¬ ∃ z : A, (u = z ∨ K.Adj u z) ∧ (v = z ∨ K.Adj v z)
  let hasFR : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
    fun {A} _ K k => ∃ (a : ℕ) (w : Finset A → ℕ), 0 < a ∧ w ∅ = 0 ∧
      a * k ≤ ∑ T : Finset A, w T ∧
      ∀ X : Finset A,
        (∑ T ∈ Finset.univ.filter (fun T => (∃ v ∈ T, v ∈ X) ∨ cov K X T), w T) ≤ a * X.card
  let sig : {A : Type} → [Fintype A] → (A → Finset A) → Finset A → Finset A → Prop :=
    fun {A} _ P S J => ∃ x ∈ S, P x = Finset.univ ∨ (P x ∩ J).Nonempty
  let bill : {A : Type} → [Fintype A] → (A → Finset A) → (A → Finset A) → Finset A → Finset A → ℕ :=
    fun {A} _ P Q S J => if sig P S J ∨ ¬ sig Q J S then 1 else 0
  let hasSignalCert : {A : Type} → [Fintype A] → SimpleGraph A → ℕ → Prop :=
    fun {A} _ K k => ∃ (q m : ℕ) (P Q : Fin m → A → Finset A) (a : Fin m → ℕ),
      0 < q ∧ (∀ i x, P i x ⊆ Q i x) ∧ k * q ≤ ∑ i, a i ∧
      ∀ S J : Finset A, (Finset.univ \ S.biUnion (N K)) ⊆ J →
        ∑ i, a i * (bill (P i) (Q i) S J + bill (Q i) (P i) S J) ≤ 2 * q * S.card
  exact
    (∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
        (g h : ℕ) (P : Finset V) (D : Finset (V × W)),
      3 ≤ g → minD G Finset.univ g → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ →
      pack G P → P.card = g - 2 → minD G (Finset.univ \ P.biUnion (N G)) 2 →
      (3 * g * g - 4 * g + 4) * h ≤ 3 * g * D.card) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (g : ℕ),
      minD G Finset.univ g →
      (∀ u v : V, ∃ z : V, (u = z ∨ G.Adj u z) ∧ (v = z ∨ G.Adj v z)) →
      ∀ (S A B : Finset V), S.card < g → A.Nonempty → B.Nonempty →
        Disjoint A B → A ∪ B = Finset.univ \ S → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) ∧
    (∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
        (k W_min : ℕ) (w : W → ℕ) (D : Finset (V × W)),
      hasSignalCert G k → cov (G.boxProd H) D Finset.univ →
      (∀ U : Finset W, cov H U Finset.univ → W_min ≤ ∑ y ∈ U, w y) →
      k * W_min ≤ ∑ p ∈ D, w p.2) ∧
    (∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
        (k h : ℕ) (D : Finset (V × W)),
      hasSignalCert G k → minD H Finset.univ h →
      cov (G.boxProd H) D Finset.univ → k * h ≤ D.card) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ),
      hasFR G k → hasSignalCert G k)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro V W _ _ G H g h P D
    exact pack_bound (G:=G) (H:=H) (g:=g) (h:=h) (P:=P) (D:=D)
  · intro V _ G g
    exact connected (G:=G) (g:=g)
  · intro V W _ _ G H k r w D
    exact weighted (G:=G) (H:=H) (D:=D) (k:=k) w r
  · intro V W _ _ G H k h D
    exact unit_weight (G:=G) (H:=H) (D:=D) (k:=k) (h:=h)
  · intro V _ G k
    exact embed (G:=G) (k:=k)
