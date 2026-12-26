import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecShort

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecPrefix
/-!
# Initial positions for unequal profiles

Use only the common monic records at sizes at least three and the
single reciprocal square sum at size two. Vanishing on the restricted
directions is propagated by the Vandermonde equations. The extension
from initial positions to all occupied positions requires rank one.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

structure Weak (W U : Side) : Prop where
  high : ∀ p, 3≤p → (group W p).map N=(group U p).map N
  two : rowMoment (group W 2) reciprocal 2=rowMoment (group U 2) reciprocal 2

def initial (S : Finset ℕ) (d p : ℕ) := (S.filter fun q => q<p).card ≤ d

lemma tests_mono {p q : ℕ} (le : p≤q) : tests p≤tests q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact test_power (i.isLt.trans_le le)

lemma group_add (W U : Side) (p : ℕ) : group (W+U) p=group W p+group U p := by
  simp [group]

lemma group_same {W U : Side} (same : profile W=profile U) (p : ℕ) :
    (group W p).card=(group U p).card := by rw [group_card,group_card,same]

lemma entry_expr (W U : Side) (p h : ℕ) (z : Vector) :
    differences W U h z p =
      scalar h*(rowMoment (group W p) z h-rowMoment (group U p) z h) := rfl

lemma group_below {W U : Side} {h : ℕ} (low : ∀ z, earlier z W U h) (p : ℕ) :
    Below (group W p) (group U p) h :=
  fun z i hi lt => sub_eq_zero.mp (low z i hi lt p)

lemma group_identified {W U : Side} {p h : ℕ} (same : profile W=profile U)
    (low : ∀ z, earlier z W U h) (pos : 0<h)
    (bound : (profile W).count p≤h) (off : p∉moving (profile W) (differences W U h)) :
    group W p=group U p := by
  apply Below.recover (h:=h+1) _ (group_same same p) (by rw [group_card]; omega)
  intro z i hi lt
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with hl|rfl
  · exact group_below low p z i hi hl
  · by_contra hn
    have he : differences W U i z p≠0 :=
      mul_ne_zero (scalar_ne pos) (sub_ne_zero.mpr hn)
    have cost : i≤(profile W).count p := le_of_not_gt (fun h => he (entries_support same (low z) p h))
    exact off (moving_mem.mpr ⟨Multiset.count_pos.mp (pos.trans_le cost),z,he⟩)

lemma group_off {W U : Side} {p h : ℕ} (eq : group W p=group U p) :
    p∉moving (profile W) (differences W U h) := by
  intro hp
  obtain ⟨_,z,ne⟩ := moving_mem.mp hp
  exact ne (by rw [entry_expr,eq,sub_self,mul_zero])

lemma group_strict {W U : Side} {p h : ℕ} (same : profile W=profile U)
    (low : ∀ z, earlier z W U h) (pos : 0<p) (hh : 2≤h)
    (onSize : p∈moving (profile W) (differences W U h))
    (restricted : ∀ z∈tests p, differences W U h z p=0) :
    h<(profile W).count p := by
  have le := moving_cost (fun z => entries_support same (low z)) onSize
  by_contra! small
  apply group_off (h:=h) _ onSize
  apply test_exclusion (group_rows W p) (group_rows U p) (group_same same p)
    ((group_card W p).trans (le_antisymm small le)) pos hh (group_below low p)
  intro z hz
  have he := restricted z hz
  rw [entry_expr] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (scalar_ne (by omega)))

variable {L M : Multiset ℕ} {F G : Directions} {h p : ℕ}

lemma Family.initial_value (e : Family L M h F G) {z : Vector}
    (small : initial (moving (L+M) (F+G)) (L.card-h) p)
    (large : ∀ q ∈ moving (L+M) (F+G), p≤q → (F+G) z q=0) : F z=0 ∧ G z=0 := by
  apply Relation.separate e.sizes (e.valid z)
  funext q
  by_contra hn
  let K := L+M
  have hc : h≤K.count q := le_of_not_gt (fun lt => hn ((e.valid z).support q lt))
  have hm := Multiset.count_pos.mp (e.sizes.pos.trans_le hc)
  have low := support_lower (f:=F z+G z) ⟨q,hm,hn⟩ (Relation.moments e.sizes (e.valid z))
  have sub : active K (F z+G z) ⊆ (moving K (F+G)).filter (fun r => r<p) := by
    intro r hr
    obtain ⟨hs,ne⟩ := active_mem.mp hr
    have mem : r∈moving K (F+G) := moving_mem.mpr ⟨hs,z,ne⟩
    exact Finset.mem_filter.mpr ⟨mem,lt_of_not_ge (fun le => ne (large r mem le))⟩
  exact Nat.not_succ_le_self _ (low.trans ((Finset.card_le_card sub).trans small))

variable {A B U V : Side}

lemma ChangeOrder.total_low (o : ChangeOrder A B U V h) (q : ℕ) :
    Below (group (A+B) q) (group (U+V) q) h := by
  intro z i hi lt
  rw [group_add,group_add,rowMoment_add,rowMoment_add,group_below o.lowA q z i hi lt,
    group_below o.lowB q z i hi lt]

lemma DifferentData.restriction (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) (q : ℕ) (hq : 0<q) {z : Vector} (hz : z∈tests q) :
    (differences A U h+differences B V h) z q=0 := by
  have ht : profile (A+B)=profile (U+V) := by rw [profile_add,profile_add,e.left,e.right]
  have he := weak_restriction o.lower hq (group_rows (A+B) q) (group_rows (U+V) q)
    (group_same ht q) (o.total_low q) (data.high q) (by rintro rfl; exact data.two) z hz
  rw [group_add,group_add,rowMoment_add,rowMoment_add] at he
  rw [Pi.add_apply,Pi.add_apply,entry_expr,entry_expr]
  linear_combination scalar h*he

theorem DifferentData.initial_bound (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) (p : ℕ)
    (onSize : p∈moving (profile A+profile B) (differences A U h+differences B V h))
    (whereAt : initial (moving (profile A+profile B) (differences A U h+differences B V h))
      (A.card-h) p ∨ rho (differences A U h) (differences B V h)=1) :
    (p∈moving (profile A) (differences A U h) → h<(group A p).card) ∧
    (p∈moving (profile B) (differences B V h) → h<(group B p).card) := by
  have pos : 0<p := (Multiset.mem_add.mp (moving_mem.mp onSize).1).elim
    (e.positiveA p) (e.positiveB p)
  have hz (z : Vector) (ht : z∈tests p) : differences A U h z=0 ∧ differences B V h z=0 := by
    rcases whereAt with early|one
    · apply (e.family o).initial_value (p:=p) (by rwa [profile_card])
      exact fun q _ le => e.restriction o data q (pos.trans_le le) (tests_mono le ht)
    · exact (e.family o).rank_one_at one onSize (e.restriction o data p pos ht)
  rw [group_card,group_card]
  exact ⟨fun ha => group_strict e.left o.lowA pos o.lower ha
      (fun z ht => congrFun (hz z ht).1 p),
    fun hb => group_strict e.right o.lowB pos o.lower hb
      (fun z ht => congrFun (hz z ht).2 p)⟩

end D7.RowRec
end

-- Original module D7.RowRecIsolated
/-!
# Removing known groups before counting a change

A short group is reconstructed directly from its moments. At a size
active on only one remaining side, the monic multiset there follows by
cancelling the other group in the auxiliary data.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

variable {L M : Multiset ℕ} {F G : Directions} {p h : ℕ}

lemma Family.moving_left (e : Family L M h F G) : (moving L F).Nonempty := by
  obtain ⟨z,p,hp⟩ := e.nonzero
  by_contra empty
  have zero : F z=0 := by
    funext q
    by_contra hn
    have hm : h≤L.count q := le_of_not_gt fun lt => hn ((e.valid z).left q lt)
    exact empty ⟨q,moving_mem.mpr ⟨Multiset.count_pos.mp (e.sizes.pos.trans_le hm),z,hn⟩⟩
  have hz : (column L h (F z)).divX=0 := by simp [zero,column]
  have hg := (Relation.left_zero e.sizes (e.valid z) hz).2
  exact hp.elim (fun ne => ne (congrFun zero p)) (fun ne => ne (congrFun hg p))

lemma Family.moving_cases (e : Family L M h F G) (hp : p ∈ moving (L+M) (F+G)) :
    p∈moving L F ∨ p∈moving M G := by
  obtain ⟨_,z,hz⟩ := moving_mem.mp hp
  by_cases hf : F z p=0
  · have hn : G z p≠0 := fun h => hz (by simp [hf,h])
    have le : h≤M.count p := le_of_not_gt (fun lt => hn ((e.valid z).right p lt))
    exact Or.inr (moving_mem.mpr ⟨Multiset.count_pos.mp (e.sizes.pos.trans_le le),z,hn⟩)
  · have le : h≤L.count p := le_of_not_gt (fun lt => hf ((e.valid z).left p lt))
    exact Or.inl (moving_mem.mpr ⟨Multiset.count_pos.mp (e.sizes.pos.trans_le le),z,hf⟩)

variable {A B U V : Side}

lemma short_group (same : profile A=profile U) (low : ∀ z, earlier z A U h)
    (lt : (profile A).count p<h) : group A p=group U p :=
  (group_below low p).recover (group_same same p) (by rwa [group_card])

lemma Weak.flip (data : Weak (A+B) (U+V)) : Weak (B+A) (V+U) := by
  rw [add_comm B A,add_comm V U]
  exact data

lemma Weak.residual (data : Weak (A+B) (U+V)) (off : group B p=group V p)
    (hp : 3≤p) : (group A p).map N=(group U p).map N := by
  have he := data.high p hp
  rw [group_add,group_add,Multiset.map_add,Multiset.map_add,off] at he
  exact add_right_cancel he

lemma Weak.residual_two (data : Weak (A+B) (U+V)) (off : group B 2=group V 2) :
    rowMoment (group A 2) reciprocal 2=rowMoment (group U 2) reciprocal 2 := by
  have he := data.two
  rw [group_add,group_add,rowMoment_add,rowMoment_add,off] at he
  exact add_right_cancel he

lemma activated (hh : 2≤h) (pos : ∀ q∈profile A, 0<q) (low : ∀ z, earlier z A U h)
    (onSize : p∈moving (profile A) (differences A U h)) : 2≤p ∧ (3≤h → 3≤p) := by
  have hp := pos p (moving_mem.mp onSize).1
  have ne : group A p≠group U p := fun he => group_off he onSize
  have lower : 2≤p := by
    by_contra! lt
    have e : p=1 := by omega
    subst p
    exact ne ((group_below low 1).singles hh (group_rows A 1) (group_rows U 1))
  refine ⟨lower,?_⟩
  intro high
  by_contra! lt
  have e : p=2 := by omega
  subst p
  exact ne ((group_below low 2).pairs high (group_rows A 2) (group_rows U 2))

lemma isolated (hh : 2≤h) (pos : ∀ q∈profile A, 0<q) (same : profile A=profile U)
    (low : ∀ z, earlier z A U h) (data : Weak (A+B) (U+V)) (off : group B p=group V p)
    (onSize : p∈moving (profile A) (differences A U h)) :
    h<(profile A).count p ∧ 2*h-2≤(profile A).count p := by
  have hp := pos p (moving_mem.mp onSize).1
  have high := (activated hh pos low onSize).2
  have ne : group A p≠group U p := fun he => group_off he onSize
  have large (he : 3≤p) : h<(profile A).count p ∧ 2*h-2≤(profile A).count p := by
    by_contra bad
    apply ne
    apply few_rows hh hp (group_rows A p) (data.residual off he) (group_below low p)
    rw [group_card]
    omega
  by_cases hs : 3≤p
  · exact large hs
  have ht : p=2 := by have := (activated hh pos low onSize).1; omega
  subst p
  have h₂ : h=2 := by omega
  have e : h<(profile A).count 2 := by
    apply group_strict same low hp hh onSize
    intro z hz
    rw [entry_expr,weak_restriction hh hp (group_rows A 2) (group_rows U 2) (group_same same 2)
      (group_below low 2) (data.residual off) (fun _ => data.residual_two off) z hz,sub_self,mul_zero]
  exact ⟨e,by omega⟩

end D7.RowRec
end

-- Original module D7.RowRecCosts
/-!
# Charging arbitrary subsets of the moving positions

The smaller profile pays its full multiplicities. On the larger side,
subtract h once at each moving size. Unchanged positions remain in the
sum whenever they are chosen.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def charge (M : Multiset ℕ) (h : ℕ) (G : Directions) (p : ℕ) :=
  M.count p - if p ∈ moving M G then h else 0

def thin (L M : Multiset ℕ) (h : ℕ) (F G : Directions) :=
  (moving (L+M) (F+G)).filter fun p => L.count p<h

variable {L M : Multiset ℕ} {F G : Directions} {h p : ℕ}

lemma charge_le (M : Multiset ℕ) (h : ℕ) (G : Directions) (p : ℕ) :
    M.count p-h ≤ charge M h G p := by
  unfold charge
  split <;> omega

lemma subset_cost (L : Multiset ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, L.count p ≤ L.card := by
  have h := Multiset.sum_count_eq_card (m:=L) (s:=S∪L.toFinset)
    (fun p hp => Finset.mem_union.mpr (Or.inr (Multiset.mem_toFinset.mpr hp)))
  exact (Finset.sum_le_sum_of_subset Finset.subset_union_left).trans h.le

theorem Family.charges (e : Family L M h F G) (S : Finset ℕ) :
    (∑ p ∈ S, charge M h G p)+rho F G ≤ L.card := by
  let Y := moving M G
  let K := S∪M.toFinset
  have sub : Y ⊆ K := (moving_sub M G).trans Finset.subset_union_right
  have pos (p : ℕ) : (if p ∈ Y then h else 0) ≤ M.count p := by
    split
    · exact moving_cost (fun z => (e.valid z).right) ‹_›
    · exact Nat.zero_le _
  have eq : (∑ p ∈ K, charge M h G p)+h*Y.card = M.card := by
    have hm : ∑ p ∈ K, (if p ∈ Y then h else 0)=h*Y.card := by
      rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr sub,Finset.sum_const,smul_eq_mul,mul_comm]
    rw [←hm,←Finset.sum_add_distrib]
    have total := Multiset.sum_count_eq_card (m:=M) (s:=K)
      (fun p hp => Finset.mem_union.mpr (Or.inr (Multiset.mem_toFinset.mpr hp)))
    apply Eq.trans _ total
    exact Finset.sum_congr rfl (fun p _ => Nat.sub_add_cancel (pos p))
  have le : ∑ p ∈ S, charge M h G p ≤ ∑ p ∈ K, charge M h G p :=
    Finset.sum_le_sum_of_subset Finset.subset_union_left
  have hb : M.card-h*Y.card+rho F G ≤ L.card := e.degree_budget
  omega

lemma Family.thin_count (e : Family L M h F G) :
    L.card-h-(L.card-h)/h ≤ (thin L M h F G).card := by
  let S := moving (L+M) (F+G)
  let B := S.filter (fun p => ¬L.count p<h)
  have bound : B.card≤L.card/h := by
    apply (Nat.le_div_iff_mul_le e.sizes.pos).mpr
    have he : ∑ _p ∈ B, h ≤ ∑ p ∈ B, L.count p := by
      apply Finset.sum_le_sum
      exact fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2
    rw [Finset.sum_const,smul_eq_mul] at he
    exact he.trans (subset_cost L B)
  have hc : (thin L M h F G).card+B.card=S.card :=
    Finset.card_filter_add_card_filter_not (s:=S) (fun p => L.count p<h)
  have lower : L.card-h+rho F G ≤ S.card := e.position_budget
  have pos := e.rank_pos
  rw [Nat.div_eq_sub_div e.sizes.pos e.sizes.upper.le] at bound
  omega

variable {A B U V : Side}

lemma DifferentData.thin_size (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) (hp : p∈thin (profile A) (profile B) h
      (differences A U h) (differences B V h)) : 2*h-2≤(profile B).count p := by
  obtain ⟨hm,lt⟩ := Finset.mem_filter.mp hp
  have h₀ := short_group e.left o.lowA lt
  have onB := ((e.family o).moving_cases hm).resolve_left (group_off h₀)
  exact (isolated o.lower e.positiveB e.right o.lowB data.flip h₀ onB).2

theorem DifferentData.high_cost (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) :
    (h-2)*(A.card-h-(A.card-h)/h) ≤ h+(A.card-h)-1 := by
  let S := thin (profile A) (profile B) h (differences A U h) (differences B V h)
  let G := differences B V h
  have he : ∑ _p ∈ S, (h-2) ≤ ∑ p ∈ S, charge (profile B) h G p := by
    apply Finset.sum_le_sum
    intro p hp
    apply le_trans _ (charge_le _ _ _ _)
    have := e.thin_size o data hp
    omega
  rw [Finset.sum_const,smul_eq_mul,mul_comm] at he
  have w := e.family o
  have hb := w.charges S
  have lower : A.card-h-(A.card-h)/h ≤ S.card := by
    simpa only [profile_card] using w.thin_count
  have pos := w.rank_pos
  rw [profile_card] at hb
  apply (Nat.mul_le_mul_left _ lower).trans
  apply he.trans
  have := o.upper
  unfold G at he ⊢
  omega

end D7.RowRec
end

-- Original module D7.RowRecHigh
/-!
# A genuine first change has order at most four

The high-order budget leaves one active size on the smaller side and
a thin position elsewhere. The latter supplies the degree gap needed
to apply the common-factor Rolle obstruction.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

lemma pair_count_upper (L : Multiset ℕ) {p q : ℕ} (ne : p≠q) :
    L.count p+L.count q ≤ L.card := by
  have h := subset_cost L {p,q}
  rwa [Finset.sum_pair ne] at h

variable {A B U V : Side} {h : ℕ}

theorem DifferentData.exclude_high (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) : h<5 := by
  by_contra! high
  let d := A.card-h
  have hm := o.upper
  have hd : 1≤d := by unfold d; omega
  obtain ⟨lt,_,_,gap,small⟩ := D7.Bounds.high_orders high hd (e.high_cost o data)
  have smallA : A.card<2*h-2 := by unfold d at small; omega
  have w := e.family o
  obtain ⟨p,hp⟩ := w.moving_left
  have hq : h≤(profile B).count p := by
    by_contra! hs
    have h₀ := short_group e.right o.lowB hs
    have cost := (isolated o.lower e.positiveA e.left o.lowA data h₀ hp).2
    have upper := Multiset.count_le_card p (profile A)
    rw [profile_card] at upper
    omega
  have hc := w.thin_count
  rw [profile_card,Nat.div_eq_of_lt lt,Nat.sub_zero] at hc
  obtain ⟨q,hthin⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hc)
  have large := e.thin_size o data hthin
  have hA := moving_cost (fun z => (w.valid z).left) hp
  have ne : p≠q := by
    intro he
    subst q
    exact (not_lt_of_ge hA) (Finset.mem_filter.mp hthin).2
  have bound := pair_count_upper (profile B) ne
  rw [profile_card] at bound
  exact e.common_high o hp (by rw [group_card]; exact hq) gap (by unfold d at gap; omega)

theorem DifferentData.low_alternative (e : DifferentData A B U V)
    (data : Weak (A+B) (U+V)) :
    (G labels A=G labels U ∧ G labels B=G labels V) ∨
      ∃ h, (h=2 ∨ h=3 ∨ h=4) ∧ ChangeOrder A B U V h := by
  rcases e.cases with he | ⟨k,o⟩
  · exact Or.inl he
  · have := e.exclude_high o data
    have := o.lower
    exact Or.inr ⟨k,by omega,o⟩

end D7.RowRec
end

-- Original module D7.RowRecFourBase
/-!
# Four residual pairs: choosing a label

With no common row, every used label occurs in exactly two rows on each
side. Choose a label with unequal positive entries if there is one.
This replaces the ordering of a separating functional.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def four (a b c d : Row) : Side := a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0

def balanced (W : Side) : Prop :=
  ∀ a∈W, ∀ b∈W, ∀ i∈a, i∈b → a.count i=b.count i

structure FourData (p : ℕ) (W U : Side) : Prop where
  card : W.card=4
  rw : rowsOf p W
  ru : rowsOf p U
  same : W.map N=U.map N
  low : Below W U 3
  separate : ∀ c∈W, c∉U

variable {W U : Side} {p : ℕ}

lemma FourData.exact (e : FourData p W U) {a : Row} (ha : a∈W) {i : ℕ} (hi : i∈a) :
    (hits W i).card=2 ∧ (hits U i).card=2 := by
  have high : 2≤(hits W i).card := by
    by_contra! bad
    exact e.separate a ha (e.low.hit_common (by omega) ha hi)
  have right : 2≤(hits U i).card := by
    by_contra! bad
    have same := congrArg Multiset.card (e.low.symm.sparse (a:=i) (by omega))
    rw [mult_card,mult_card] at same
    omega
  have le := disjoint_hits e.same e.separate i
  have hc := e.card
  omega

lemma FourData.choose (e : FourData p W U) (hp : 0<p) :
    ∃ a b c d i, W=four a b c d ∧ i∈a ∧ i∈b ∧ (a.count i=b.count i → balanced W) := by
  have hw := e.card
  by_cases ht : balanced W
  · obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (by omega : 0<W.card))
    obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero
      (Multiset.card_pos.mp (show 0<a.card by rw [e.rw a ha]; exact hp))
    have he := (e.exact ha hi).1
    obtain ⟨V,hV⟩ := Multiset.exists_cons_of_mem ha
    rw [hV,hits_cons,ite_eq_left hi] at he
    obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero
      (Multiset.card_pos.mp (show 0<(hits V i).card by omega))
    obtain ⟨hb',hi'⟩ := hits_mem.mp hb
    obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem hb'
    rw [hV,hR,Multiset.card_cons,Multiset.card_cons] at hw
    obtain ⟨c,d,rfl⟩ := Multiset.card_eq_two.mp (show R.card=2 by omega)
    exact ⟨a,b,c,d,i,by rw [hV,hR]; rfl,hi,hi',fun _ => ht⟩
  · unfold balanced at ht
    push Not at ht
    obtain ⟨a,ha,b,hb,i,hi,hj,ne⟩ := ht
    obtain ⟨V,hV⟩ := Multiset.exists_cons_of_mem ha
    rw [hV,Multiset.mem_cons] at hb
    have hne : b≠a := fun h => ne (by rw [h])
    obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem (hb.resolve_left hne)
    rw [hV,hR,Multiset.card_cons,Multiset.card_cons] at hw
    obtain ⟨c,d,rfl⟩ := Multiset.card_eq_two.mp (show R.card=2 by omega)
    exact ⟨a,b,c,d,i,by rw [hV,hR]; rfl,hi,hj,fun h => False.elim (ne h)⟩

lemma extract_record {a : Row} (h : (a ::ₘ W).map N = U.map N) :
    ∃ b V, U=b ::ₘ V ∧ N a=N b ∧ W.map N=V.map N := by
  have hm : N a ∈ U.map N := by rw [←h]; simp
  obtain ⟨b,hb,hN⟩ := Multiset.mem_map.mp hm
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hb
  rw [Multiset.map_cons,Multiset.map_cons,hN,Multiset.cons_inj_right] at h
  exact ⟨b,V,rfl,hN.symm,h⟩

lemma match_four {a b c d : Row} (same : (four a b c d).map N=U.map N) :
    ∃ r s t u, U=four r s t u ∧ N a=N r ∧ N b=N s ∧ N c=N t ∧ N d=N u := by
  obtain ⟨r,P,rfl,ar,hP⟩ := extract_record same
  obtain ⟨s,Q,rfl,bs,hQ⟩ := extract_record hP
  obtain ⟨t,R,rfl,ct,hR⟩ := extract_record hQ
  obtain ⟨u,S,rfl,du,hS⟩ := extract_record hR
  have h := map_card hS
  rw [Multiset.card_zero] at h
  rw [Multiset.card_eq_zero.mp h.symm]
  exact ⟨r,s,t,u,rfl,ar,bs,ct,du⟩

lemma pair_power {a b c d : ℚ} (sum : a+b=c+d) (sq : a^2+b^2=c^2+d^2) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have h : (a-c)*(a-d)=0 := by
    linear_combination (a-b-c-d)/2*sum + sq/2
  rcases mul_eq_zero.mp h with h|h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

end D7.RowRec
end

-- Original module D7.RowRecFourMatch
/-!
# Four pairs: complementary supports and two moments

All scalar identities below are obtained from the actual coordinate
columns. A common monic record precludes a shared label in that pair.
-/

noncomputable section
open Polynomial
namespace D7.RowRec

def col (a : Row) (i : ℕ) : ℚ := (a.count i:ℚ)

lemma col_pos {a : Row} {i : ℕ} (h : i∈a) : 0<col a i :=
  Nat.cast_pos.mpr (Multiset.count_pos.mpr h)

lemma col_zero {a : Row} {i : ℕ} (h : i∉a) : col a i=0 := by
  rw [col,Multiset.count_eq_zero.mpr h,Nat.cast_zero]

lemma col_nonzero {a : Row} {i : ℕ} (h : col a i ≠ 0) : i∈a :=
  by_contra (fun e => h (col_zero e))

lemma col_form (c : Row) (i : ℕ) : form (coordinate i) c=col c i :=
  form_coordinate i c

structure Square (p : ℕ) (a b c d r s t u : Row) : Prop where
  data : FourData p (four a b c d) (four r s t u)
  ar : N a=N r
  bs : N b=N s
  ct : N c=N t
  du : N d=N u

variable {p i : ℕ} {a b c d r s t u : Row}

lemma four_swap (a b c d : Row) : four a b c d=four a b d c := by
  unfold four
  rw [Multiset.cons_swap c d]

lemma Square.swap (q : Square p a b c d r s t u) : Square p a b d c r s u t :=
  ⟨by rw [←four_swap a b c d,←four_swap r s t u]; exact q.data,q.ar,q.bs,q.du,q.ct⟩

lemma Square.no_share (q : Square p a b c d r s t u)
    {x y : Row} (hx : x∈four a b c d) (hy : y∈four r s t u) (e : N x=N y)
    (hi : i∈x) : i∉y := by
  intro h
  exact q.data.separate x hx ((shared_root e hi h).symm ▸ hy)

lemma Square.forbid (q : Square p a b c d r s t u)
    {x y : Row} (hx : x∈four a b c d) (hy : y∈four r s t u) (e : N x=N y)
    (hi : i∈a) (hj : i∈y) (all : ∀ z∈tests p, form z a=form z x) : False := by
  have ha := q.data.rw a (by simp [four])
  have ne : N a=N x := by
    apply powers_N (ha.trans (q.data.rw x hx).symm)
    intro j _ hlt
    exact all _ (test_power (hlt.trans_eq ha))
  exact q.no_share (by simp [four]) hy (ne.trans e) hi hj

lemma Square.mixed (q : Square p a b c d r s t u) (i : ℕ) (z : Vector) :
    col a i*form z a + (col b i*form z b + (col c i*form z c + col d i*form z d)) =
      col r i*form z r + (col s i*form z s + (col t i*form z t + col u i*form z u)) := by
  have h := q.data.low.mixed (coordinate i) z 1 1 (by decide) (by decide)
  simpa only [RowRec.mixed,four,Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,
    Multiset.sum_zero,add_zero,pow_one,col_form] using h

lemma Square.first (q : Square p a b c d r s t u) (i : ℕ) :
    col a i+(col b i+(col c i+col d i))=col r i+(col s i+(col t i+col u i)) := by
  have h := q.data.low (coordinate i) 1 (by decide) (by decide)
  simpa [rowMoment,moment,four,Multiset.map_map,col_form] using h

lemma Square.second (q : Square p a b c d r s t u) (i : ℕ) :
    col a i^2+(col b i^2+(col c i^2+col d i^2))=col r i^2+(col s i^2+(col t i^2+col u i^2)) := by
  have h := q.data.low (coordinate i) 2 (by decide) (by decide)
  simpa [rowMoment,moment,four,Multiset.map_map,col_form] using h

lemma Square.weighted (q : Square p a b c d r s t u) (i : ℕ) {z : Vector} (hz : z∈tests p) :
    col a i*form z a + (col b i*form z b + (col c i*form z c + col d i*form z d)) =
      col r i*form z a + (col s i*form z b + (col t i*form z c + col u i*form z d)) := by
  have he := q.mixed i z
  have test {x y : Row} (hx : x∈four a b c d) (hy : y∈four r s t u) (h : N x=N y) :
      form z x=form z y := N_test (q.data.rw x hx) (q.data.ru y hy) h hz
  rw [←test (by simp [four]) (by simp [four]) q.ar,←test (by simp [four]) (by simp [four]) q.bs,
    ←test (by simp [four]) (by simp [four]) q.ct,←test (by simp [four]) (by simp [four]) q.du] at he
  exact he

lemma Square.hit_pattern (q : Square p a b c d r s t u) (hi : i∈a) :
    (if i∈b then 1 else 0)+(if i∈c then 1 else 0)+(if i∈d then 1 else 0)=1 := by
  have he := (q.data.exact (by simp [four]) hi).1
  have empty : (hits 0 i).card=0 := by simp [hits]
  simp only [four,hits_cons,empty,ite_eq_left hi] at he
  omega

lemma Square.head_zeros (q : Square p a b c d r s t u) (hi : i∈a) (hb : i∈b) :
    col c i=0 ∧ col d i=0 ∧ col r i=0 ∧ col s i=0 := by
  have he := q.hit_pattern hi
  rw [ite_eq_left hb] at he
  refine ⟨col_zero (fun h => ?_),col_zero (fun h => ?_),
    col_zero (q.no_share (by simp [four]) (by simp [four]) q.ar hi),
    col_zero (q.no_share (by simp [four]) (by simp [four]) q.bs hb)⟩
  · rw [ite_eq_left h] at he; omega
  · rw [ite_eq_left h] at he; omega

lemma Square.head_pair (q : Square p a b c d r s t u) (hi : i∈a) (hb : i∈b) :
    (col a i=col t i ∧ col b i=col u i) ∨ (col a i=col u i ∧ col b i=col t i) := by
  obtain ⟨hc,hd,hr,hs⟩ := q.head_zeros hi hb
  have h₁ := q.first i
  have h₂ := q.second i
  simp only [hc,hd,hr,hs,add_zero,zero_add,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow] at h₁ h₂
  exact pair_power h₁ h₂

end D7.RowRec
end

-- Original module D7.RowRecFourCuts
/-!
# Two different cuts of the four matched pairs are impossible

Fix a label supported on rows 1,2 and orient its counts x,y so that
the opposite rows 3,4 have the same counts in that order. If a second
label uses 1,3 or 1,4 then the mixed second moment and the two weighted
identities force a common record across the first cut. The shared label
then gives a common row. Equal and unequal counts are both allowed.
-/

noncomputable section
namespace D7.RowRec

lemma cross_thirteen {x y t s r w A B C D : ℚ} (hy : 0<y) (ht : 0<t) (hs : 0<s)
    (h₁ : x*A+y*B=x*C+y*D) (h₂ : t*A+s*C=r*B+w*D)
    (mix : x*t=y*w) (sum : t+s=r+w) (sq : t^2+s^2=r^2+w^2) : A=D := by
  rcases pair_power sum sq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply mul_left_cancel₀ (mul_pos hy (add_pos ht hs)).ne'
    linear_combination t*h₁+y*h₂-(A-C)*mix
  · have eq := mul_right_cancel₀ ht.ne' mix
    rw [eq] at h₁
    have first : A+B=C+D := by
      apply mul_left_cancel₀ hy.ne'
      linear_combination h₁
    apply mul_left_cancel₀ (add_pos ht hs).ne'
    linear_combination s*first + h₂

lemma cross_fourteen {x y t s r w A B C D : ℚ} (hx : 0<x) (hy : 0<y) (ht : 0<t) (hs : 0<s)
    (h₁ : x*A+y*B=x*C+y*D) (h₂ : t*A+s*D=r*B+w*C)
    (mix : x*t=x*w) (sum : t+s=r+w) : A=C := by
  have hw : w=t := (mul_left_cancel₀ hx.ne' mix).symm
  have hr : r=s := by linarith
  rw [hw,hr] at h₂
  apply mul_left_cancel₀ (add_pos (mul_pos hs hx) (mul_pos hy ht)).ne'
  linear_combination s*h₁ + y*h₂

variable {p i k : ℕ} {a b c d r s t u : Row}

structure Pivot (p i : ℕ) (a b c d r s t u : Row) : Prop where
  sq : Square p a b c d r s t u
  first : i∈a
  second : i∈b
  x : col a i=col t i
  y : col b i=col u i
  prefer : a.count i=b.count i → balanced (four a b c d)

lemma Pivot.base (q : Pivot p i a b c d r s t u) {z : Vector} (hz : z∈tests p) :
    col a i*form z a+col b i*form z b=col a i*form z c+col b i*form z d := by
  obtain ⟨hc,hd,hr,hs⟩ := q.sq.head_zeros q.first q.second
  simpa only [hc,hd,hr,hs,zero_mul,zero_add,add_zero,←q.x,←q.y] using q.sq.weighted i hz

lemma Pivot.cross (q : Pivot p i a b c d r s t u) (k : ℕ) :
    col a i*col a k+col b i*col b k=col a i*col t k+col b i*col u k := by
  obtain ⟨hc,hd,hr,hs⟩ := q.sq.head_zeros q.first q.second
  simpa only [hc,hd,hr,hs,zero_mul,zero_add,add_zero,←q.x,←q.y,col_form] using
    q.sq.mixed i (coordinate k)

lemma Pivot.forbid13 (q : Pivot p i a b c d r s t u) (ha : k∈a)
    (hb : k∉b) (hc : k∈c) (hd : k∉d) : False := by
  have hr := q.sq.no_share (by simp [four]) (by simp [four]) q.sq.ar ha
  have ht := q.sq.no_share (by simp [four]) (by simp [four]) q.sq.ct hc
  have hu : i∈u := col_nonzero (q.y ▸ (col_pos q.second).ne')
  apply q.sq.forbid (by simp [four]) (by simp [four]) q.sq.du q.first hu
  intro z hz
  have h₁ := q.sq.weighted k hz
  have h₂ := q.cross k
  have h₃ := q.sq.first k
  have h₄ := q.sq.second k
  simp only [col_zero hb,col_zero hd,col_zero hr,col_zero ht,zero_mul,mul_zero,
    zero_add,add_zero,zero_pow (by decide : 2≠0)] at h₁ h₂ h₃ h₄
  exact cross_thirteen (col_pos q.second) (col_pos ha) (col_pos hc)
    (q.base hz) h₁ h₂ h₃ h₄

lemma Pivot.forbid14 (q : Pivot p i a b c d r s t u) (ha : k∈a)
    (hb : k∉b) (hc : k∉c) (hd : k∈d) : False := by
  have hr := q.sq.no_share (by simp [four]) (by simp [four]) q.sq.ar ha
  have hu := q.sq.no_share (by simp [four]) (by simp [four]) q.sq.du hd
  have ht : i∈t := col_nonzero (q.x ▸ (col_pos q.first).ne')
  apply q.sq.forbid (by simp [four]) (by simp [four]) q.sq.ct q.first ht
  intro z hz
  have h₁ := q.sq.weighted k hz
  have h₂ := q.cross k
  have h₃ := q.sq.first k
  simp only [col_zero hb,col_zero hc,col_zero hr,col_zero hu,zero_mul,mul_zero,
    zero_add,add_zero] at h₁ h₂ h₃
  exact cross_fourteen (col_pos q.first) (col_pos q.second) (col_pos ha) (col_pos hd)
    (q.base hz) h₁ h₂ h₃

theorem Pivot.common_cut (q : Pivot p i a b c d r s t u) (ha : k∈a) : k∈b := by
  by_contra hb
  have he := q.sq.hit_pattern ha
  rw [ite_eq_right hb] at he
  by_cases hc : k∈c
  · have hd : k∉d := fun h => by rw [ite_eq_left hc,ite_eq_left h] at he; omega
    exact q.forbid13 ha hb hc hd
  · have hd : k∈d := by by_contra h; rw [ite_eq_right hc,ite_eq_right h] at he; omega
    exact q.forbid14 ha hb hc hd

end D7.RowRec
end

-- Original module D7.RowRecFour
/-!
# Recovery of four rows from their first two moments and monic records

Once all labels use the same two-against-two cut, a preferred label
fixes the orientation of every other column. If it has equal counts,
all other shared entries have equal counts by its choice.
-/

noncomputable section
namespace D7.RowRec

variable {p i k : ℕ} {a b c d r s t u : Row}

lemma Pivot.matches (q : Pivot p i a b c d r s t u) (ha : k∈a) :
    a.count k=t.count k := by
  have hb := q.common_cut ha
  apply Nat.cast_injective (R:=ℚ)
  change col a k=col t k
  rcases q.sq.head_pair ha hb with ⟨h,_⟩|⟨h₁,h₂⟩
  · exact h
  have he := q.cross k
  rw [←h₁,←h₂] at he
  have prod : (col a i-col b i)*(col a k-col b k)=0 := by linear_combination he
  rcases mul_eq_zero.mp prod with hx|hy
  · have eq := q.prefer (Nat.cast_injective (R:=ℚ) (sub_eq_zero.mp hx))
    rw [←h₂,col,col,eq a (by simp [four]) b (by simp [four]) k ha hb]
  · exact (sub_eq_zero.mp hy).trans h₂

lemma Pivot.impossible (q : Pivot p i a b c d r s t u) : False := by
  have he : a=t := by
    apply Multiset.eq_of_le_of_card_le
    · apply Multiset.le_iff_count.mpr
      intro k
      by_cases ha : k∈a
      · exact (q.matches ha).le
      · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _
    · rw [q.sq.data.rw a (by simp [four]),q.sq.data.ru t (by simp [four])]
  exact q.sq.data.separate a (by simp [four]) (by rw [he]; simp [four])

lemma FourData.impossible {W U : Side} (e : FourData p W U) (hp : 0<p) : False := by
  obtain ⟨a,b,c,d,i,rfl,ha,hb,pref⟩ := e.choose hp
  obtain ⟨r,s,t,u,rfl,ar,bs,ct,du⟩ := match_four e.same
  have q : Square p a b c d r s t u := ⟨e,ar,bs,ct,du⟩
  rcases q.head_pair ha hb with ⟨x,y⟩|⟨x,y⟩
  · exact Pivot.impossible ⟨q,ha,hb,x,y,pref⟩
  · exact Pivot.impossible ⟨q.swap,ha,hb,x,y,by rw [←four_swap a b c d]; exact pref⟩

theorem four_rows {W U : Side} (hp : 0<p) (sw : rowsOf p W) (su : rowsOf p U)
    (same : W.map N=U.map N) (low : Below W U 3) (cap : W.card≤4) : W=U := by
  have sr : rowsOf p (W-U) := fun c hc =>
    sw c (Multiset.mem_of_le (Multiset.sub_le_self _ _) hc)
  have st : rowsOf p (U-W) := fun c hc =>
    su c (Multiset.mem_of_le (Multiset.sub_le_self _ _) hc)
  have bound := (Multiset.card_le_card (Multiset.sub_le_self W U)).trans cap
  rcases eq_or_lt_of_le bound with eq|lt
  · exact False.elim (FourData.impossible
      ⟨eq,sr,st,cancel_records same,low.cancel,fun _ h => no_common h⟩ hp)
  · have he := few_rows (by decide : 2≤3) hp sr (cancel_records same) low.cancel
      (Or.inl (by omega))
    have h₁ := Multiset.sub_add_inter W U
    have h₂ := Multiset.sub_add_inter U W
    rw [he,Multiset.inter_comm] at h₁
    exact h₁.symm.trans h₂

def minimumRows (h : ℕ) : ℕ := if h=2 then 3 else if h=3 then 5 else 2*h-2

theorem isolated_minimum {A B U V : Side} {h : ℕ}
    (hh : 2≤h) (pos : ∀ q∈profile A, 0<q) (same : profile A=profile U)
    (low : ∀ z, earlier z A U h) (data : Weak (A+B) (U+V)) (off : group B p=group V p)
    (onSize : p∈moving (profile A) (differences A U h)) :
    minimumRows h≤(profile A).count p := by
  have he := isolated hh pos same low data off onSize
  by_cases h₃ : h=3
  · subst h
    have high := (activated hh pos low onSize).2 (by decide)
    by_contra! small
    apply group_off (h:=3) _ onSize
    apply four_rows (by omega) (group_rows A p) (group_rows U p) (data.residual off high)
      (group_below low p)
    rw [group_card]
    change (profile A).count p<5 at small
    omega
  · unfold minimumRows
    split_ifs <;> omega

end D7.RowRec
end

-- Original module D7.RowRecInitial
/-!
# Choosing the initial positions and bounding their local costs

The smaller side is charged in full. An entry on it with at most h
copies can be removed at an initial position. A larger group costs at
least h+2 together with its opposite group, for orders three and four.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

lemma choose_initial (S : Finset ℕ) (n : ℕ) (hn : 0<n) (card : n≤S.card) :
    ∃ P : Finset ℕ, P ⊆ S ∧ P.card=n ∧ ∀ p ∈ P, initial S (n-1) p := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_or_lt_of_le card with eq|lt
    · refine ⟨S,Finset.Subset.refl S,eq.symm,?_⟩
      intro p hp
      unfold initial
      rw [eq,←Finset.card_erase_of_mem hp]
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_erase.mpr ⟨hlt.ne,hm⟩
    · have ne := Finset.card_pos.mp (hn.trans lt)
      let x := S.max' ne
      have hx : x ∈ S := Finset.max'_mem _ _
      obtain ⟨P,hs,hc,hi⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
        (by rw [Finset.card_erase_of_mem hx]; omega)
      refine ⟨P,hs.trans (Finset.erase_subset _ _),hc,?_⟩
      intro p hp
      have le : p≤x := Finset.le_max' S p (Finset.mem_of_mem_erase (hs hp))
      apply le_trans _ (hi p hp)
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hm,hlt⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(hlt.trans_le le).ne,hm⟩,hlt⟩

def totalSizes (A B U V : Side) (h : ℕ) :=
  moving (profile A+profile B) (differences A U h+differences B V h)

def largerCost (B V : Side) (h p : ℕ) :=
  charge (profile B) h (differences B V h) p

variable {A B U V : Side} {h p : ℕ}

lemma DifferentData.initial_set (e : DifferentData A B U V) (o : ChangeOrder A B U V h) :
    ∃ P : Finset ℕ, P ⊆ totalSizes A B U V h ∧ P.card=A.card-h+1 ∧
      ∀ p ∈ P, initial (totalSizes A B U V h) (A.card-h) p := by
  obtain ⟨pos,hb,_⟩ := e.budgets o
  exact choose_initial _ (A.card-h+1) (by omega) (Nat.add_le_add_left pos _ |>.trans hb)

lemma DifferentData.short_removed (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) (mem : p∈totalSizes A B U V h)
    (whereAt : initial (totalSizes A B U V h) (A.card-h) p ∨
      rho (differences A U h) (differences B V h)=1) :
    ((profile A).count p≤h → group A p=group U p) ∧
    ((profile B).count p≤h → group B p=group V p) := by
  have lim := e.initial_bound o data p mem whereAt
  exact ⟨fun hA => group_identified e.left o.lowA (e.sizes o).pos hA
      (fun onA => not_lt_of_ge hA (by simpa only [group_card] using lim.1 onA)),
    fun hB => group_identified e.right o.lowB (e.sizes o).pos hB
      (fun onB => not_lt_of_ge hB (by simpa only [group_card] using lim.2 onB))⟩

lemma DifferentData.opposite_min (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) (mem : p∈totalSizes A B U V h)
    (atP : initial (totalSizes A B U V h) (A.card-h) p) :
    ((profile A).count p≤h → minimumRows h≤(profile B).count p) ∧
    ((profile B).count p≤h → minimumRows h≤(profile A).count p) := by
  have lim := e.short_removed o data mem (Or.inl atP)
  have cases := (e.family o).moving_cases mem
  exact ⟨fun hs => isolated_minimum o.lower e.positiveB e.right o.lowB data.flip (lim.1 hs)
      (cases.resolve_left (group_off (lim.1 hs))),
    fun hs => isolated_minimum o.lower e.positiveA e.left o.lowA data (lim.2 hs)
      (cases.resolve_right (group_off (lim.2 hs)))⟩

lemma DifferentData.initial_price (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) (ord : h=3 ∨ h=4)
    (mem : p∈totalSizes A B U V h) (atP : initial (totalSizes A B U V h) (A.card-h) p) :
    ((profile A).count p≤h → 2≤largerCost B V h p) ∧
    (h<(profile A).count p → h+2≤(profile A).count p+largerCost B V h p) := by
  have lim := e.opposite_min o data mem atP
  have le : (profile B).count p-h ≤ largerCost B V h p := charge_le _ _ _ _
  have m : minimumRows h=h+2 := by rcases ord with rfl|rfl <;> decide
  omega

end D7.RowRec
end

-- Original module D7.RowRecSmall
/-!
# Orders three and four

Sum the two local cost estimates over the actual initial positions.
The two arithmetic inequalities feed the existing length test. The
resulting bound m<2h forces a unique moving size on the shorter side.
-/

noncomputable section
open scoped Classical
namespace D7.RowRec

def occupied (P : Finset ℕ) (a : ℕ → ℕ) (h : ℕ) := P.filter (fun p => h<a p)

lemma sum_budget (P : Finset ℕ) (a b t : ℕ → ℕ) (h m r : ℕ)
    (ha : ∑ p ∈ P, a p ≤ m) (hb : (∑ p ∈ P, b p)+r≤m)
    (localPrice : ∀ p ∈ P, (a p≤h → 2≤b p+t p) ∧ (h<a p → h+2≤a p+b p+t p)) :
    let j := (occupied P a h).card
    2*P.card+h*j+r≤2*m+∑ p ∈ P, t p ∧ 2*(P.card-j)+r≤m+∑ p ∈ P, t p := by
  have both : ∑ p ∈ P, (2 + if h<a p then h else 0) ≤
      ∑ p ∈ P, (a p+b p+t p) := by
    apply Finset.sum_le_sum
    intro p hp
    have := localPrice p hp
    split <;> omega
  have other : ∑ p ∈ P, (if h<a p then 0 else 2) ≤ ∑ p ∈ P, (b p+t p) := by
    apply Finset.sum_le_sum
    intro p hp
    have := localPrice p hp
    split <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.sum_filter,Finset.sum_const,
    smul_eq_mul,smul_eq_mul,mul_comm _ 2,mul_comm _ h,Finset.sum_add_distrib,
    Finset.sum_add_distrib] at both
  rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const,smul_zero,zero_add,smul_eq_mul,
    Finset.sum_add_distrib] at other
  have hc := Finset.card_filter_add_card_filter_not (s:=P) (fun p => h<a p)
  unfold occupied
  dsimp only
  omega

variable {L M : Multiset ℕ} {F G : Directions} {A B U V : Side} {h : ℕ}

lemma Family.unique_short (e : Family L M h F G) (cap : L.card<2*h) :
    ∃ p, moving L F={p} := by
  obtain ⟨p,hp⟩ := e.moving_left
  have hp' := moving_cost (fun z => (e.valid z).left) hp
  refine ⟨p,Finset.ext (fun q => ?_)⟩
  rw [Finset.mem_singleton]
  constructor
  · intro hq
    have hq' := moving_cost (fun z => (e.valid z).left) hq
    by_contra ne
    have := pair_count_upper L ne
    omega
  · rintro rfl
    exact hp

theorem DifferentData.orders_three_four (e : DifferentData A B U V) (o : ChangeOrder A B U V h)
    (data : Weak (A+B) (U+V)) (ord : h=3 ∨ h=4) :
    A.card≤2*h-1 ∧ (∃ p, moving (profile A) (differences A U h)={p}) ∧
      rho (differences A U h) (differences B V h)=1 := by
  let F := differences A U h
  let G := differences B V h
  let a := fun p => (profile A).count p
  obtain ⟨P,sub,card,init⟩ := e.initial_set o
  have w := e.family o
  have price (p : ℕ) (hp : p ∈ P) :
      (a p≤h → 2≤largerCost B V h p+0) ∧
      (h<a p → h+2≤a p+largerCost B V h p+0) := by
    simpa only [Nat.add_zero] using e.initial_price o data ord (sub hp) (init p hp)
  have bound := sum_budget P a (largerCost B V h) (fun _ => 0) h A.card (rho F G)
    (by simpa only [profile_card] using subset_cost (profile A) P)
    (by simpa only [profile_card,largerCost,F,G] using w.charges P) price
  dsimp only at bound
  rw [card,Finset.sum_const_zero,add_zero,add_zero] at bound
  have subJ : (occupied P a h).card ≤ A.card-h+1 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans card.le
  have lim := (D7.Bounds.orders_three_four ord o.upper w.rank_pos subJ bound.1 bound.2).2.1
  obtain ⟨p,hp⟩ := w.unique_short (by rw [profile_card]; omega)
  exact ⟨lim,⟨p,hp⟩,w.one_active hp⟩

end D7.RowRec
end
