import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StateTypedJet

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.StateTypedEdges
/-!
# The encoded edge table of a wholly positive core

The test at z=1 is constant per edge, so comparing the already
known edge counts supplies the one specialization excluded from
the transverse calculation. Then the separating degree probe
recovers the full encoded multiset.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable (m : ℕ) {s t u w : Side}

lemma free_terminals (hs : freeSide s) :
    terminals s = direct s + ((positive s).map Prod.snd).sum := by
  rw [terminals,tip_split,hs.2,Multiset.sum_zero,zero_add]

lemma encoded_card (hs : freeSide s) :
    (encodedSide m s).card = (terminals s).card + (children s).card := by
  have hw : widths s=0 := by simp [widths,hs.2]
  rw [encodedSide,Multiset.card_add,Multiset.card_map,free_terminals hs,Multiset.card_add,
    zero_child_count,hw,Multiset.card_zero,zero_add]
  generalize positive s = l
  induction l using Multiset.induction_on with
  | empty => simp
  | cons j l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_add,Multiset.card_cons] at *
    rw [encodedBranch,Multiset.card_cons,Multiset.card_map]
    omega

lemma encoded_size (hs : freeSide s) (ht : freeSide t) :
    (encodedEdges m s t).card = exponent s + exponent t + 1 := by
  rw [encodedEdges,Multiset.card_cons,Multiset.card_add,encoded_card m hs,encoded_card m ht,
    exponent_eq,exponent_eq]

lemma score_one (x : ℚ) (s : EdgeList) :
    edgeSum x 1 s = (s.card:ℚ) * (x/(1+x) * (x/(1+x))) := by
  unfold edgeSum edgeScore chance
  simp [Multiset.map_const']

theorem encoded_eq (e : Match s t u w) (hs : freeSide s) (ht : freeSide t)
    (hu : freeSide u) (hw : freeSide w) :
    encodedEdges m s t = encodedEdges m u w := by
  apply edgeSum_injective (encoded_ordered _ _ _) (encoded_ordered _ _ _)
  intro x z hx hz
  by_cases h : z=1
  · rw [h,score_one,score_one,encoded_size m hs ht,encoded_size m hu hw,exponent_total e]
  exact encoded_variation m e hs ht hu hw hx hz h

def retainEnds (p : Ends) : Multiset ℕ :=
  if m ≤ p.1 ∧ m ≤ p.2 then {p.1,p.2} else 0

def endpoints (l : EdgeList) := (l.map (retainEnds m)).sum

lemma retain_high {i j : ℕ} (hi : m ≤ i) (hj : m ≤ j) :
    retainEnds m (ends i j) = {i,j} := by
  by_cases h : i ≤ j
  · simp [retainEnds,ends,h,hi,hj]
  simp [retainEnds,ends,h,hj,hi]
  exact Multiset.cons_swap _ _ 0

lemma retain_low {i j : ℕ} (hj : j < m) : retainEnds m (ends i j) = 0 := by
  by_cases h : i ≤ j <;> simp [retainEnds,ends,h,hj.not_ge]

lemma retain_terms (i : ℕ) {c : Row} (h : ∀ j ∈ c, j < m) :
    endpoints m (c.map (ends i)) = 0 := by
  apply Multiset.sum_eq_zero
  intro g hg
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hg
  obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hp
  exact retain_low m (h j hj)

lemma encoded_high {p : Kind} (hp : 0 < p.1) : m ≤ encodeType m p := by
  unfold encodeType
  exact (Nat.le_mul_of_pos_right m hp).trans (Nat.le_add_right _ _)

lemma endpoints_add (l k : EdgeList) :
    endpoints m (l+k) = endpoints m l + endpoints m k := by simp [endpoints]

lemma endpoints_cons (i j : ℕ) (l : EdgeList) :
    endpoints m (ends i j ::ₘ l) = retainEnds m (ends i j) + endpoints m l := by
  simp [endpoints]

lemma retain_children (i : ℕ) (hi : m ≤ i) (l : Multiset Tag)
    (h : ∀ p ∈ l, 0 < p.2.card ∧ ∀ j ∈ p.2, j < m) :
    endpoints m (l.map (encodedBranch m i)).sum =
      Multiset.replicate l.card i + (l.map childType).map (encodeType m) := by
  induction l using Multiset.induction_on with
  | empty => simp [endpoints]
  | cons p l ih =>
    have hp := h p (Multiset.mem_cons_self _ _)
    have hn : m ≤ encodeType m (childType p) := encoded_high m hp.1
    rw [Multiset.map_cons,Multiset.sum_cons,endpoints_add,encodedBranch,
      endpoints_cons,retain_high m hi hn,retain_terms m _ hp.2,
      ih (fun q hq => h q (Multiset.mem_cons_of_mem hq)),Multiset.card_cons,
      Multiset.replicate_succ,Multiset.map_cons,Multiset.map_cons, add_zero,←Multiset.singleton_add,←Multiset.singleton_add,
      show ({i,encodeType m (childType p)} : Row) = {i}+{encodeType m (childType p)} from
        (Multiset.singleton_add _ _).symm]
    ac_rfl

end D7.State
end

-- Original module D7.StateFree
/-!
# Centres in a wholly positive core

Discard the edges incident with terminals. Count each remaining
endpoint, then subtract one copy of every interior vertex. The excess
is concentrated on the two centres, with multiplicity the number of
their children. Both sides are nonempty at diameter seven.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u w : Side} {m : ℕ}

def largeEnough (m : ℕ) (s : Side) :=
  Trunk.leaves s < m ∧ ∀ i ∈ terminals s, i < m

def excess (m : ℕ) (s : Side) :=
  Multiset.replicate (children s).card (encodeType m (centreType s))

lemma free_children (h : freeSide s) : childData s = positive s := by
  rw [←split_children,h.2,Multiset.map_zero,zero_add]

lemma side_endpoints (hs : Alive s) (hf : freeSide s) (hl : largeEnough m s) :
    endpoints m (encodedSide m s) =
      excess m s + ((childData s).map childType).map (encodeType m) := by
  have hi := encoded_high m (centre_positive hs)
  have bound : ∀ i ∈ direct s + ((positive s).map Prod.snd).sum, i < m := by
    rw [←free_terminals hf]
    exact hl.2
  have small : ∀ i ∈ direct s, i < m := fun i h => bound i (Multiset.mem_add.mpr (.inl h))
  have hb (p : Tag) (hp : p ∈ positive s) : 0 < p.2.card ∧ ∀ j ∈ p.2, j < m := by
    refine ⟨positive_size hp,fun j hj => bound j (Multiset.mem_add.mpr (.inr ?_))⟩
    exact (in_sum_map _ _ _).mpr ⟨p,hp,hj⟩
  have hc : (positive s).card=(children s).card := by
    rw [←free_children hf,childData,Multiset.card_map]
  rw [encodedSide,endpoints_add,retain_terms _ _ small,zero_add,
    retain_children _ _ hi _ hb,hc,free_children hf,excess]

lemma core_endpoints (hs : Alive s) (ht : Alive t) (hf : freeSide s) (hg : freeSide t)
    (hl : largeEnough m s) (hr : largeEnough m t) :
    endpoints m (encodedEdges m s t) =
      (inner s t).map (encodeType m) + (excess m s + excess m t) := by
  rw [encodedEdges,endpoints_cons,retain_high _ (encoded_high m (centre_positive hs))
    (encoded_high m (centre_positive ht)),endpoints_add,side_endpoints hs hf hl,
    side_endpoints ht hg hr,inner,centres,allChildren,Multiset.map_add,Multiset.map_add,
    Multiset.map_add,Multiset.map_add,Multiset.map_singleton,Multiset.map_singleton]
  rw [show ({encodeType m (centreType s),encodeType m (centreType t)} : Row) =
    {encodeType m (centreType s)}+{encodeType m (centreType t)} from (Multiset.singleton_add _ _).symm]
  ac_rfl

lemma code_equal {p q : Kind} (hp : p.2 < m) (hq : q.2 < m)
    (h : encodeType m p = encodeType m q) : p=q := by
  have e := congrArg (· % m) h
  simp only [encodeType,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hq] at e
  unfold encodeType at h
  rw [e] at h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h)) e

lemma excess_mem {p : Kind} (hs : Alive s) (hl : largeEnough m s) (hp : p.2 < m) :
    encodeType m p ∈ excess m s ↔ p = centreType s := by
  rw [excess,Multiset.mem_replicate]
  have h := Multiset.card_pos.mpr hs
  constructor
  · intro he
    exact code_equal hp hl.1 he.2
  rintro rfl
  exact ⟨h.ne',rfl⟩

lemma free_centres_at (e : Match s t u w) (hs : freeSide s) (ht : freeSide t)
    (hu : freeSide u) (hw : freeSide w) (ha : largeEnough m s) (hb : largeEnough m t)
    (hc : largeEnough m u) (hd : largeEnough m w) : centres s t = centres u w := by
  have he := congrArg (endpoints m) (encoded_eq m e hs ht hu hw)
  rw [core_endpoints e.left e.right hs ht ha hb,core_endpoints e.left' e.right' hu hw hc hd,
    e.interior,add_right_inj] at he
  have mem (p : Kind) (hp : p.2 < m) :
      p = centreType s ∨ p = centreType t ↔ p = centreType u ∨ p = centreType w := by
    rw [←excess_mem e.left ha hp,←excess_mem e.right hb hp,
      ←excess_mem e.left' hc hp,←excess_mem e.right' hd hp,
      ←Multiset.mem_add,←Multiset.mem_add,he]
  have a := (mem (centreType s) ha.1).mp (.inl rfl)
  have b := (mem (centreType t) hb.1).mp (.inr rfl)
  have c := (mem (centreType u) hc.1).mpr (.inl rfl)
  have d := (mem (centreType w) hd.1).mpr (.inr rfl)
  unfold centres
  rcases a with a|a <;> rcases b with b|b
  · rw [a,b] at d
    rw [a,b,d.elim id id]
  · rw [a,b]
  · rw [a,b,add_comm]
  rw [a,b] at c
  rw [a,b,c.elim id id]

def boundSide (s : Side) := Trunk.leaves s + (terminals s).sum

lemma large_from (h : boundSide s < m) : largeEnough m s := by
  unfold boundSide at h
  refine ⟨by omega,fun i hi => ?_⟩
  have := Multiset.le_sum_of_mem hi
  omega

theorem free_centres (e : Match s t u w) (hs : freeSide s) (ht : freeSide t) :
    centres s t = centres u w := by
  have h : bothLit s t := ⟨hs.1,ht.1⟩
  obtain ⟨a,b⟩ := (recognize e).mp h
  obtain ⟨c,d⟩ := no_affects e h hs.2 ht.2
  let n := boundSide s + boundSide t + boundSide u + boundSide w + 1
  apply free_centres_at (m:=n) e hs ht ⟨a,c⟩ ⟨b,d⟩ <;> apply large_from <;> unfold n <;> omega

end D7.State
end

-- Original module D7.StatePadding
/-!
# Undoing the single zero at a centre with one child

The ordinary row product supplies N(c), whereas the cut comparison
supplies N(0 :: c) for such a centre. The latter is injective and
has degree one higher. Matching the maximal degree and cancelling
recovers the entire multiset of centre rows.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk
open RowRec (N monicRow)

def padded (c : Row) := N (0 ::ₘ c)

lemma N_size (c : Row) : (N c).natDegree = c.card := by
  rw [N,natDegree_sub_C,RowRec.monicRow_degree]

lemma padded_size (c : Row) : (padded c).natDegree = c.card + 1 := by
  rw [padded,N_size,Multiset.card_cons]

lemma padded_inj : Function.Injective padded := by
  intro c d he
  exact (Multiset.cons_inj_right 0).mp
    (RowRec.shared_root he (Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _))

lemma padding_top {s t : Multiset Row} {c : Row} (hc : c ∈ s)
    (hmax : ∀ d ∈ s, d.card ≤ c.card)
    (e : s.map padded + t.map N = t.map padded + s.map N) : c ∈ t := by
  have hm : padded c ∈ t.map padded + s.map N := by
    rw [←e]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨_,hc,rfl⟩))
  rcases Multiset.mem_add.mp hm with hp|hp
  · obtain ⟨d,hd,he⟩ := Multiset.mem_map.mp hp
    exact padded_inj he ▸ hd
  obtain ⟨d,hd,he⟩ := Multiset.mem_map.mp hp
  have hg := congrArg Polynomial.natDegree he
  rw [N_size,padded_size] at hg
  have := hmax d hd
  omega

theorem padding_injective {s t : Multiset Row}
    (e : s.map padded + t.map N = t.map padded + s.map N) : s=t := by
  induction s using Multiset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hn : s+t=0
    · obtain ⟨hs,ht⟩ : s=0 ∧ t=0 := by simpa using hn
      rw [hs,ht]
    obtain ⟨c,hc,hm⟩ := Multiset.exists_max_image Multiset.card hn
    have h : c ∈ s ∧ c ∈ t := by
      rcases Multiset.mem_add.mp hc with a|a
      · exact ⟨a,padding_top a (fun d hd => hm d (Multiset.mem_add.mpr (.inl hd))) e⟩
      exact ⟨padding_top a (fun d hd => hm d (Multiset.mem_add.mpr (.inr hd))) e.symm,a⟩
    obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem h.1
    obtain ⟨t',rfl⟩ := Multiset.exists_cons_of_mem h.2
    simp only [Multiset.map_cons] at e
    simp only [←Multiset.singleton_add] at e
    rw [add_add_add_comm,add_add_add_comm ({padded c} : Multiset Uni) (t'.map padded)] at e
    exact congrArg (c ::ₘ ·) (ih s' (Multiset.lt_cons_self _ _) (add_left_cancel e))

def unpadded (s : Side) := (positive s).map Prod.snd

lemma packet_sum (s : Side) :
    (packet s).map Prod.snd = {direct s} + unpadded s := by
  rw [packet,Multiset.map_cons,Multiset.map_map,Multiset.singleton_add,unpadded]
  rfl

lemma rows_split (s : Side) :
    rows s = {centralRow s} + zeroRows s + unpadded s := by
  have e : (children s).map row = (childData s).map Prod.snd := by
    rw [childData,Multiset.map_map]
    rfl
  rw [rows,e,←split_children,Multiset.map_add,Multiset.map_map]
  simp [unpadded,Multiset.singleton_add]

lemma one_padding {s u : Side} (hs : Alive s) (e : matchedSide s u) :
    ({N (centralRow s),padded (direct u)} : Multiset Uni) =
      {N (centralRow u),padded (direct s)} := by
  by_cases h : 2 ≤ (children s).card
  · rw [centralRow,centralRow,e.1,e.2 h]
  have a := Multiset.card_pos.mpr hs
  have n : (children s).card=1 := by omega
  rw [centralRow,centralRow,←e.1,n,Multiset.replicate_one,Multiset.singleton_add,
    Multiset.singleton_add,padded,padded]
  exact Multiset.cons_swap _ _ 0

end D7.State
end

-- Original module D7.StateLists
/-!
# Centre terminal lists without their labels

On the regular locus the unpadded packet, the padded monic row and
the recovered zero-row multiset determine the two direct terminal
lists up to interchange. The remaining rows are the positive children
with the original-leaf label temporarily forgotten.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open RowRec (N)

def directPair (s t : Side) := ({direct s} + {direct t} : Multiset Row)
def monicPair (s t : Side) := ({N (centralRow s)} + {N (centralRow t)} : Multiset Uni)

variable {s t u w : Side}

lemma padding_pair (m : Match s t u w) :
    monicPair s t + (directPair u w).map padded = monicPair u w + (directPair s t).map padded := by
  have aux {a b c d : Side} (ha : Alive a) (hb : Alive b)
      (e : matchedSide a c) (f : matchedSide b d) :
      monicPair a b + (directPair c d).map padded =
        monicPair c d + (directPair a b).map padded := by
    simp only [monicPair,directPair,Multiset.map_add,Multiset.map_singleton]
    rw [add_add_add_comm,add_add_add_comm ({N (centralRow c)} : Multiset Uni) {N (centralRow d)}]
    simp only [Multiset.singleton_add]
    exact congrArg₂ (· + ·) (one_padding ha e) (one_padding hb f)
  rcases branching_centres m with ⟨e,f⟩|⟨e,f⟩
  · exact aux m.left m.right e f
  have h := aux m.left m.right e f
  rw [show monicPair w u = monicPair u w from add_comm _ _,
    show directPair w u = directPair u w from add_comm _ _] at h
  exact h

lemma monic_part (s t : Side) :
    (rows s + rows t).map N = (zeroRows s + zeroRows t).map N +
      (monicPair s t + (unpadded s + unpadded t).map N) := by
  simp only [rows_split,Multiset.map_add,Multiset.map_singleton,monicPair]
  ac_rfl

lemma direct_part (s t : Side) :
    (packet s + packet t).map Prod.snd = directPair s t + (unpadded s + unpadded t) := by
  rw [Multiset.map_add,packet_sum,packet_sum,directPair,add_add_add_comm]

lemma cancel_padding {a b c d : Multiset Row} {p q : Multiset Uni}
    (h : a+c=b+d) (k : p+c.map N=q+d.map N)
    (e : p+b.map padded=q+a.map padded) : a=b := by
  have u := congrArg (Multiset.map N) h
  rw [Multiset.map_add,Multiset.map_add] at u
  apply padding_injective
  apply add_left_cancel (a:=q+c.map N)
  calc
    _ = (q+a.map padded)+(c.map N+b.map N) := by ac_rfl
    _ = (p+c.map N)+(b.map padded+b.map N) := by rw [←e]; ac_rfl
    _ = (q+b.map padded)+(b.map N+d.map N) := by rw [k]; ac_rfl
    _ = _ := by rw [←u]; ac_rfl

theorem regular_lists (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t) :
    directPair s t = directPair u w ∧ unpadded s + unpadded t = unpadded u + unpadded w := by
  have e := congrArg (Multiset.map Prod.snd) (positive_packets m h hs ht)
  rw [direct_part,direct_part] at e
  have k := monic_rows m
  rw [monic_part,monic_part,regular_zero_rows m h hs ht] at k
  have r := cancel_padding e (add_left_cancel k) (padding_pair m)
  rw [r] at e
  exact ⟨r,add_left_cancel e⟩

end D7.State
end

-- Original module D7.StateHensel
/-!
# A coefficient comparison for relatively prime groups

In ℚ[Y][T], both factors are normalized to one at Y=0. If their
constant terms in T are coprime and no later coefficient has larger
Y degree, equality of products through any order implies equality of
both factors through that order.
-/

noncomputable section
namespace D7.State
open Polynomial

def bounded (p : Bi) : Prop :=
  (∀ i, (p.coeff i).natDegree ≤ (eval 0 p).natDegree) ∧ collapse p = 1

lemma bounded.constant {p : Bi} (h : bounded p) : eval 0 (eval 0 p) = 1 := by
  have e := collapse_coeff p 0
  rw [h.2,AddMonoidAlgebra.coeff_one_zero,coeff_zero_eq_eval_zero p] at e
  exact e.symm

lemma bounded.ne {p : Bi} (h : bounded p) : eval 0 p ≠ 0 := by
  intro e
  have k := h.constant
  rw [e,eval_zero] at k
  exact zero_ne_one k

lemma bounded_one : bounded 1 := by
  constructor
  · intro i
    simp [coeff_one]
    split <;> simp
  simp [collapse]

lemma bounded.mul {p q : Bi} (hp : bounded p) (hq : bounded q) : bounded (p*q) := by
  constructor
  · intro n
    rw [eval_mul,natDegree_mul hp.ne hq.ne,coeff_mul]
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans (add_le_add (hp.1 _) (hq.1 _))
  rw [collapse,Polynomial.map_mul,←collapse,←collapse,hp.2,hq.2,one_mul]

lemma lowest_product {p : Bi} {n : ℕ} (h : X^n ∣ p) (q : Bi) :
    (p*q).coeff n = p.coeff n * eval 0 q := by
  obtain ⟨w,rfl⟩ := h
  rw [mul_assoc,coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left le_rfl,ite_eq_left le_rfl,
    Nat.sub_self,coeff_zero_eq_eval_zero (w*q),coeff_zero_eq_eval_zero w,eval_mul]

lemma step_dvd {p : Bi} {n : ℕ} (h : X^n ∣ p) (he : p.coeff n=0) : X^(n+1) ∣ p := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rcases (Nat.le_of_lt_succ hk).eq_or_lt with e|e
  · rwa [e]
  exact X_pow_dvd_iff.mp h k e

lemma bounded_cancel {p q : Bi} (hp : bounded p) (hq : bounded q)
    (he : eval 0 p = eval 0 q) {n : ℕ} (hd : eval 0 p ∣ (p-q).coeff n) :
    (p-q).coeff n = 0 := by
  have hz : eval 0 ((p-q).coeff n) = 0 := by
    rw [←collapse_coeff,collapse,Polynomial.map_sub,←collapse,←collapse,hp.2,hq.2,sub_self,
      coeff_zero]
  have hl : ((p-q).coeff n).natDegree ≤ (eval 0 p).natDegree := by
    rw [coeff_sub]
    exact (natDegree_sub_le _ _).trans (max_le (hp.1 _) ((hq.1 _).trans_eq (congrArg _ he.symm)))
  obtain ⟨w,hw⟩ := hd
  rw [hw] at hz hl ⊢
  rw [eval_mul,hp.constant,one_mul] at hz
  by_cases hw' : w=0
  · rw [hw',mul_zero]
  rw [natDegree_mul hp.ne hw'] at hl
  have heq := eq_C_of_natDegree_eq_zero (show w.natDegree=0 by omega)
  rw [coeff_zero_eq_eval_zero,hz,map_zero] at heq
  exact (hw' heq).elim

theorem coprime_lift {p q u v : Bi} (hp : bounded p) (hq : bounded q)
    (h₁ : eval 0 p = eval 0 q)
    (hc : IsCoprime (eval 0 p) (eval 0 u)) {n : ℕ} (h : X^n ∣ p*u-q*v) :
    X^n ∣ p-q ∧ X^n ∣ u-v := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a,b⟩ := ih ((pow_dvd_pow X (Nat.le_succ n)).trans h)
    have e := X_pow_dvd_iff.mp h n (Nat.lt_succ_self _)
    rw [show p*u-q*v=(p-q)*u+(u-v)*q by ring,coeff_add,lowest_product a,lowest_product b,←h₁] at e
    have hd : eval 0 p ∣ (p-q).coeff n := by
      apply hc.dvd_of_dvd_mul_right
      rw [eq_neg_of_add_eq_zero_left e]
      exact dvd_neg.mpr (dvd_mul_left _ _)
    have f := bounded_cancel hp hq h₁ hd
    rw [f,zero_mul,zero_add] at e
    exact ⟨step_dvd a f, step_dvd b ((mul_eq_zero.mp e).resolve_right hp.ne)⟩

end D7.State
end

-- Original module D7.StateSeeds
/-!
# Separating branch types at x=2, z=3

Raising two binomials to the opposite degrees gives a Bézout
obstruction. The 2-adic valuation distinguishes the degrees, and
the powers of three then distinguish the labels.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def seed (h : ℕ) : ℚ := 2*3^h
def block (p : Kind) : Uni := 1+C (seed p.2)*X^p.1

lemma seed_pos (h : ℕ) : 0 < seed h := by unfold seed; positivity

lemma seed_inj : Function.Injective seed := by
  intro i j h
  exact (pow_right_strictMono₀ (show (1:ℚ)<3 by norm_num)).injective
    (mul_left_cancel₀ (show (2:ℚ) ≠ 0 by norm_num) h)

lemma twos (i j : ℕ) : Nat.factorization ((2*3^i)^j) 2 = j := by
  have he := Nat.factorization_eq_zero_of_not_dvd (show ¬(2:ℕ) ∣ 3 by decide)
  simp [Nat.factorization_pow,Nat.factorization_mul (show (2:ℕ) ≠ 0 by decide)
    (show (3:ℕ)^i ≠ 0 by positivity),Nat.prime_two.factorization,he]

lemma seed_power {p q : Kind} (hp : 0 < p.1)
    (h : (-seed p.2)^q.1 = (-seed q.2)^p.1) : p=q := by
  have e := congrArg abs h
  rw [abs_pow,abs_pow,abs_neg,abs_neg,abs_of_pos (seed_pos _),abs_of_pos (seed_pos _)] at e
  have en : ((2:ℕ)*3^p.2)^q.1 = (2*3^q.2)^p.1 := by
    unfold seed at e
    exact_mod_cast e
  have he := congrArg (fun i => Nat.factorization i 2) en
  change Nat.factorization _ 2 = Nat.factorization _ 2 at he
  rw [twos,twos] at he
  rw [he] at e
  exact Prod.ext he.symm (seed_inj (pow_left_inj₀ (seed_pos _).le
    (seed_pos _).le hp.ne' |>.mp e))

lemma block_zero (p : Kind) (hp : 0 < p.1) : eval 0 (block p) = 1 := by
  simp [block,eval_mul,eval_pow,hp.ne']

lemma block_degree (p : Kind) (hp : 0 < p.1) : (block p).natDegree=p.1 := by
  have h : (C (seed p.2)*X^p.1 : Uni).natDegree=p.1 := by
    rw [natDegree_C_mul (seed_pos _).ne',natDegree_X_pow]
  rw [block,natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_one,h]; exact hp),h]

lemma block_divides (p : Kind) (n : ℕ) :
    block p ∣ C ((-seed p.2)^n)*X^(p.1*n)-1 := by
  have h := sub_dvd_pow_sub_pow (C (-seed p.2)*X^p.1) (1:Uni) n
  rw [one_pow,mul_pow,←map_pow,←pow_mul] at h
  refine dvd_trans (dvd_neg.mp ?_) h
  rw [map_neg,block]
  exact dvd_of_eq (by ring)

lemma block_coprime {p q : Kind} (hp : 0 < p.1) (hne : p≠q) :
    IsCoprime (block p) (block q) := by
  have h : block p ≠ 0 := ne_zero_of_natDegree_gt (hp.trans_eq (block_degree p hp).symm)
  apply isCoprime_of_dvd _ _ (fun e => h e.1)
  intro f hf _ a b
  have hn : (-seed p.2)^q.1 - (-seed q.2)^p.1 ≠ 0 := sub_ne_zero.mpr (fun e => hne (seed_power hp e))
  have ha := a.trans (block_divides p q.1)
  have hb := b.trans (block_divides q p.1)
  rw [mul_comm q.1 p.1] at hb
  have he : f ∣ C ((-seed p.2)^q.1 - (-seed q.2)^p.1) := by
    refine (dvd_sub (dvd_mul_of_dvd_left ha (C ((-seed q.2)^p.1)))
      (dvd_mul_of_dvd_left hb (C ((-seed p.2)^q.1)))).trans (dvd_of_eq ?_)
    rw [map_sub]
    ring
  exact hf (isUnit_of_dvd_unit he (isUnit_C.mpr hn.isUnit))

end D7.State
end

-- Original module D7.StateResponse
/-!
# A polynomial response of every positive child

Use v = 2(1+T)^L and divide the terminal product by its nonzero
value at T=0. The two parent states differ by an extra factor
(1+T)^L on the selected term. Within a common size this will be
realized by a change of the independent Y coordinate.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def stretchV (L : ℕ) : Uni := C 2 * (1+X)^L
def sampleZ : Uni := C 3
def terminalUnit (c : Row) : ℚ := terminalProd 2 3 c
def terminalRatio (L : ℕ) (c : Row) :=
  C (terminalUnit c)⁻¹ * terminalProd (stretchV L) sampleZ c
def mark (L : ℕ) (j : Tag) := C (seed j.1) * terminalRatio L j.2
def liftT : Uni →+* Bi := mapRingHom C
def amplitude (L : ℕ) (b : Bool) : Uni := if b then (1+X)^L else 1
def response (L : ℕ) (b : Bool) (j : Tag) :=
  1 + C (X^j.2.card) * liftT (amplitude L b * mark L j)
def responseProd (L : ℕ) (b : Bool) (l : Multiset Tag) := (l.map (response L b)).prod

lemma unit_positive (c : Row) : 0 < terminalUnit c :=
  rational_prod_pos _ _ fun _ _ => by positivity

lemma terminal_eval_at (v : Uni) (r : ℚ) (c : Row) :
    eval r (terminalProd v sampleZ c) = terminalProd (eval r v) 3 c := by
  simp [terminalProd,sampleZ,eval_multiset_prod,Multiset.map_map,eval_mul]

lemma ratio_at_zero (L : ℕ) (c : Row) : eval 0 (terminalRatio L c) = 1 := by
  have h : eval 0 (stretchV L) = 2 := by simp [stretchV,eval_mul,eval_pow]
  rw [terminalRatio,eval_mul,eval_C,terminal_eval_at,h]
  exact inv_mul_cancel₀ (unit_positive _).ne'

lemma mark_zero (L : ℕ) (j : Tag) : eval 0 (mark L j) = seed j.1 := by
  rw [mark,eval_mul,eval_C,ratio_at_zero,mul_one]

lemma lift_zero (f : Uni) : eval 0 (liftT f) = C (eval 0 f) := by
  change eval 0 (f.map C) = _
  rw [←coeff_zero_eq_eval_zero,coeff_map,coeff_zero_eq_eval_zero]

lemma amplitude_zero (L : ℕ) (b : Bool) : eval 0 (amplitude L b) = 1 := by
  cases b <;> simp [amplitude,eval_pow]

lemma response_zero (L : ℕ) (b : Bool) (j : Tag) :
    eval 0 (response L b j) = block (childType j) := by
  rw [response,eval_add,eval_one,eval_mul,eval_C,lift_zero,eval_mul,
    amplitude_zero,mark_zero,one_mul,block,childType]
  rw [mul_comm (X^j.2.card)]

lemma response_bounded (L : ℕ) (b : Bool) {j : Tag} (hj : 0 < j.2.card) :
    bounded (response L b j) := by
  have hn : 0 < (childType j).1 := hj
  constructor
  · intro i
    rw [response_zero,block_degree _ hn,response,coeff_add,coeff_C_mul]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp only [coeff_one]
      split <;> simp
    change (X^j.2.card * ((amplitude L b * mark L j).map C).coeff i).natDegree ≤ j.2.card
    rw [coeff_map]
    exact natDegree_mul_le.trans (by rw [natDegree_X_pow,natDegree_C,add_zero])
  simp [response,collapse,Polynomial.map_add,Polynomial.map_mul,hj.ne']

lemma bounded_resp (L : ℕ) (b : Bool) {l : Multiset Tag} (h : ∀ j ∈ l, 0 < j.2.card) :
    bounded (responseProd L b l) := by
  induction l using Multiset.induction_on with
  | empty =>
    rw [responseProd,Multiset.map_zero,Multiset.prod_zero]
    exact bounded_one
  | cons p l ih =>
    rw [responseProd,Multiset.map_cons,Multiset.prod_cons]
    exact (response_bounded L b (h p (Multiset.mem_cons_self _ _))).mul
      (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

lemma response_base (L : ℕ) (b : Bool) (l : Multiset Tag) :
    eval 0 (responseProd L b l) = ((l.map childType).map block).prod := by
  simp [responseProd,eval_multiset_prod,Multiset.map_map,response_zero]

lemma response_append (L : ℕ) (b : Bool) (k l : Multiset Tag) :
    responseProd L b (k+l) = responseProd L b k * responseProd L b l := by
  simp [responseProd]

end D7.State
end

-- Original module D7.StateTwist
/-!
# Switching the selection of the parent within a type group

For a group of degree p choose L divisible by p. Replacing Y by
Y(1+T)^(L/p) implements the shift of the parent weight. This map
fixes T and reduces to the identity modulo T, so the first unequal
coefficient of a pair of products is unchanged.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def twistBase (k : ℕ) : Uni →+* Bi := eval₂RingHom (C.comp C) (C X * (1+X)^k)
def twist (k : ℕ) : Bi →+* Bi := eval₂RingHom (twistBase k) X

lemma lift_X : liftT X = X := map_X _
lemma lift_C (a : ℚ) : liftT (C a) = C (C a) := map_C _
lemma twist_X (k : ℕ) : twist k X = X := eval₂_X _ _
lemma twist_C (k : ℕ) (p : Uni) : twist k (C p) = twistBase k p := eval₂_C _ _
lemma twistBase_X (k : ℕ) : twistBase k X = C X * (1+X)^k := eval₂_X _ _
lemma twistBase_C (k : ℕ) (a : ℚ) : twistBase k (C a) = C (C a) := eval₂_C _ _

lemma twist_lift (k : ℕ) (p : Uni) : twist k (liftT p) = liftT p := by
  have e : (twist k).comp liftT = liftT :=
    ringHom_ext' (RingHom.ext_rat _ _) (by rw [RingHom.comp_apply,lift_X,twist_X])
  exact DFunLike.congr_fun e p

lemma twist_zero (k : ℕ) (p : Bi) : eval 0 (twist k p) = eval 0 p := by
  have e : (evalRingHom 0).comp (twistBase k) = RingHom.id Uni := by
    apply ringHom_ext' (RingHom.ext_rat _ _)
    rw [RingHom.comp_apply,twistBase_X]
    change eval 0 _ = X
    simp [eval_mul,eval_pow]
  have h : (evalRingHom 0).comp (twist k) = evalRingHom 0 := by
    apply ringHom_ext
    · intro q
      rw [RingHom.comp_apply,twist_C]
      exact (DFunLike.congr_fun e q).trans eval_C.symm
    rw [RingHom.comp_apply,twist_X]
  exact DFunLike.congr_fun h p

lemma twist_step (k : ℕ) {p : Bi} {n : ℕ} (hp : X^n ∣ p) :
    X^(n+1) ∣ twist k p - p := by
  obtain ⟨w,rfl⟩ := hp
  rw [D7.HomRules.map_mul,D7.HomRules.map_pow,twist_X,←mul_sub,pow_succ]
  apply mul_dvd_mul_left
  rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,twist_zero,sub_self]

lemma twist_term {j : Tag} {k L : ℕ} (h : k*j.2.card=L) :
    twist k (response L false j) = response L true j := by
  rw [response,response,D7.HomRules.map_add,D7.HomRules.map_one,D7.HomRules.map_mul,twist_C,twist_lift,
    D7.HomRules.map_pow,twistBase_X,mul_pow,←pow_mul,h,amplitude,amplitude]
  simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,D7.HomRules.map_mul,D7.HomRules.map_pow,
    D7.HomRules.map_add,D7.HomRules.map_one,lift_X,mul_assoc]

lemma twist_group (l : Multiset Tag) {k L : ℕ} (h : ∀ j ∈ l, k*j.2.card=L) :
    twist k (responseProd L false l) = responseProd L true l := by
  rw [responseProd,responseProd,map_multiset_prod,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun j hj => twist_term (h j hj))

end D7.State
end
