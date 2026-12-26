import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Setoid.Partition.Card
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.LexOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.CoreOne

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.Initial
/-!
# An initial term independent of the shift

Monomials are finitely supported exponent vectors. Lex on the order
dual reads indices from largest to smallest. The input is the collected
coefficient table after the change of variables b_i = 1 + y_i.
A slightly larger barrier exponent avoids a tie at the root index.
-/

noncomputable section
open scoped Classical
open OrderDual
namespace D7.Initial

abbrev Mon := ℕᵒᵈ →₀ ℕ
abbrev Entry := ℕ × Mon
abbrev Series := Mon → ℚ

def expAt (m : Mon) (i : ℕ) := m (toDual i)
def bump (p : Entry) (r : ℕ) := p.2 + Finsupp.single (toDual p.1) r
def barrier (j : ℕ) (p : Entry) : Mon :=
  p.2.filter (fun i => p.1 < ofDual i) + Finsupp.single (toDual p.1) (2*j+2)

lemma lex_lt {u v : Mon} (k : ℕ)
    (eq : ∀ i : ℕ, k < i → expAt u i = expAt v i) (lt : expAt u k < expAt v k) :
    toLex u < toLex v := by
  apply Finsupp.Lex.lt_iff.mpr
  exact ⟨toDual k,fun i h => eq (ofDual i) h,lt⟩

lemma bump_exp (p : Entry) (r i : ℕ) :
    expAt (bump p r) i = expAt p.2 i + if p.1=i then r else 0 := by
  simp [expAt,bump,Finsupp.single_apply]

lemma barrier_exp (j : ℕ) (p : Entry) (i : ℕ) :
    expAt (barrier j p) i =
      (if p.1 < i then expAt p.2 i else 0) + if p.1=i then 2*j+2 else 0 := by
  by_cases h : p.1=i <;> by_cases e : p.1 < i <;> simp [barrier,expAt,Finsupp.filter_apply,h,e]

def mu (q : ℕ) : ℚ := (-1)^(q-1)*(q-1).factorial
def coeff (j r : ℕ) : ℚ :=
  ∑ q ∈ Finset.range (j+2), (Nat.stirlingSecond (j+1) q : ℚ) * mu q * q.choose r

lemma highest (j : ℕ) : coeff j (j+1) = (-1:ℚ)^j * j.factorial := by
  unfold coeff
  rw [Finset.sum_eq_single_of_mem (j+1) (Finset.mem_range.mpr (by omega))]
  · simp [mu,Nat.stirlingSecond_self]
  · intro q hq ne
    rw [Finset.mem_range] at hq
    simp [Nat.choose_eq_zero_of_lt (by omega : q < j+1)]

lemma highest_ne (j : ℕ) : coeff j (j+1) ≠ 0 := by
  rw [highest]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

structure Input (j : ℕ) where
  terms : Finset Entry
  exists_term : terms.Nonempty
  coef : Entry → ℚ
  present : ∀ p ∈ terms, coef p ≠ 0
  bounded : ∀ p ∈ terms, ∀ i, expAt p.2 i ≤ j

variable {j : ℕ} (a : Input j)

def Preferred (p : Entry) : Prop :=
  p ∈ a.terms ∧ (∀ q ∈ a.terms, toLex (barrier j p) ≤ toLex (barrier j q)) ∧
    ∀ q ∈ a.terms, barrier j q = barrier j p → expAt q.2 q.1 ≤ expAt p.2 p.1

theorem choose_term : ∃ p, Preferred a p := by
  obtain ⟨r,hr,least⟩ := a.terms.exists_min_image (fun u => toLex (barrier j u)) a.exists_term
  let S := a.terms.filter (fun v => barrier j v = barrier j r)
  obtain ⟨p,hp,best⟩ := S.exists_max_image (fun u => expAt u.2 u.1)
    ⟨r,Finset.mem_filter.mpr ⟨hr,rfl⟩⟩
  obtain ⟨mem,he⟩ := Finset.mem_filter.mp hp
  refine ⟨p,mem,?_,?_⟩
  · rw [he]
    exact least
  · intro q hq eq
    exact best q (Finset.mem_filter.mpr ⟨hq,eq.trans he⟩)

lemma before_barrier {p : Entry} (hp : p ∈ a.terms) :
    toLex (bump p (j+1)) < toLex (barrier j p) := by
  apply lex_lt p.1
  · intro i hi
    simp [bump_exp,barrier_exp,hi,hi.ne]
  · have le := a.bounded p hp p.1
    simp only [bump_exp,barrier_exp,lt_self_iff_false,ite_false,ite_true]
    omega

lemma unique_top {p : Entry} (hp : Preferred a p) {q : Entry} (hq : q ∈ a.terms)
    {r : ℕ} (hr : r ≤ j+1) (hit : bump q r = bump p (j+1)) : q=p ∧ r=j+1 := by
  have h := congrArg (fun x => expAt x p.1) hit
  change expAt (bump q r) p.1 = expAt (bump p (j+1)) p.1 at h
  rw [bump_exp,bump_exp,ite_eq_left rfl] at h
  have root : q.1=p.1 := by
    by_contra ne
    rw [ite_eq_right ne] at h
    have := a.bounded q hq p.1
    omega
  have same : barrier j q = barrier j p := by
    ext u
    let i := ofDual u
    change expAt (barrier j q) i = expAt (barrier j p) i
    rw [barrier_exp,barrier_exp,root]
    by_cases hpi : p.1 < i
    · have hv : expAt (bump q r) i = expAt (bump p (j+1)) i := by rw [hit]
      simp only [bump_exp,root,ite_eq_right hpi.ne,add_zero] at hv
      rw [hv]
    · simp [hpi]
  have he := hp.2.2 _ hq same
  rw [root] at he
  rw [ite_eq_left root] at h
  have rr : r=j+1 := by omega
  unfold bump at hit
  rw [root,rr] at hit
  exact ⟨Prod.ext root (add_right_cancel hit),rr⟩

def base (m : Mon) : ℚ :=
  ∑ p ∈ a.terms, ∑ r ∈ Finset.range (j+2),
    if bump p r = m then a.coef p * coeff j r else 0

lemma witness {p : Entry} (hp : Preferred a p) :
    base a (bump p (j+1)) = a.coef p * coeff j (j+1) := by
  unfold base
  rw [Finset.sum_eq_single_of_mem p hp.1]
  · rw [Finset.sum_eq_single_of_mem (j+1) (Finset.mem_range.mpr (by omega))]
    · simp
    · intro r hr ne
      rw [Finset.mem_range] at hr
      exact ite_eq_right (fun hit => ne (unique_top a hp hp.1 (by omega) hit).2)
  · intro q hq ne
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    exact ite_eq_right (fun hit => ne (unique_top a hp hq (by omega) hit).1)

end D7.Initial
end

-- Original module D7.CommonTerm
/-!
# The first coefficient survives marked numerator corrections

Each changed block contributes a positive power at its new index.
Differentiating the collected input, and multiplying back lower-index
factors, cannot affect that index or any higher index. There is no
bound on the set of possible shifts in the coefficient comparison.
-/

noncomputable section
open scoped Classical
open OrderDual
namespace D7.Initial

variable {j : ℕ} (a : Input j)

def InitialTerm (s : Series) (m : Mon) (c : ℚ) : Prop :=
  s m = c ∧ c ≠ 0 ∧ ∀ u, toLex u < toLex m → s u = 0

def candidates :=
  (a.terms ×ˢ Finset.range (j+2)).image (fun pr => bump pr.1 pr.2)

lemma support {m : Mon} (h : base a m ≠ 0) : m ∈ candidates a := by
  obtain ⟨p,hp,nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨r,hr,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
  have e : bump p r = m := by
    by_contra hn
    exact ne (ite_eq_right hn)
  exact Finset.mem_image.mpr ⟨(p,r),Finset.mem_product.mpr ⟨hp,hr⟩,e⟩

theorem base_initial :
    ∃ m c, InitialTerm (base a) m c ∧ ∀ p ∈ a.terms, toLex m < toLex (barrier j p) := by
  obtain ⟨p,hp⟩ := choose_term a
  let w := bump p (j+1)
  have hw : base a w ≠ 0 := by
    rw [show w=bump p (j+1) from rfl,witness a hp]
    exact mul_ne_zero (a.present p hp.1) (highest_ne j)
  let S := (candidates a).filter (fun u => base a u ≠ 0)
  have mem : w ∈ S := Finset.mem_filter.mpr ⟨support a hw,hw⟩
  obtain ⟨m,hm,hmin⟩ := S.exists_min_image toLex ⟨w,mem⟩
  refine ⟨m,base a m,⟨rfl,(Finset.mem_filter.mp hm).2,?_⟩,?_⟩
  · intro u hu
    by_contra ne
    exact (not_lt_of_ge (hmin u (Finset.mem_filter.mpr ⟨support a ne,ne⟩))) hu
  · intro v hv
    exact lt_of_le_of_lt (hmin w mem) (lt_of_lt_of_le (before_barrier a hp.1) (hp.2.1 v hv))

/-- Index support of one term of a marked-block correction.
Here cut represents the derivative multi-index and low the factors
restored at the former ordinary indices or at the root. -/
def Produced (p : Entry) (m : Mon) : Prop :=
  ∃ (N : ℕ) (cut low high : Mon),
    p.1 < N ∧ m = p.2 - cut + low + high ∧
    (∀ i, N ≤ i → expAt cut i = 0 ∧ expAt low i = 0) ∧
    (∀ i, N < i → expAt high i = 0) ∧ 0 < expAt high N

lemma produced_later (j : ℕ) {p : Entry} {m : Mon} (h : Produced p m) :
    toLex (barrier j p) < toLex m := by
  obtain ⟨N,u,v,w,hn,rfl,low,high,pos⟩ := h
  have compare (i : ℕ) (hi : N ≤ i) :
      expAt (barrier j p) i = expAt p.2 i ∧
      expAt (p.2-u+v+w) i = expAt p.2 i + expAt w i := by
    have lt := lt_of_lt_of_le hn hi
    obtain ⟨hu,hv⟩ := low _ hi
    constructor
    · simp [barrier_exp,lt,lt.ne]
    · unfold expAt at *
      rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.tsub_apply,hu,hv,Nat.sub_zero,add_zero]
  apply lex_lt N
  · intro i hi
    obtain ⟨ha,hb⟩ := compare _ hi.le
    rw [ha,hb,high i hi,add_zero]
  · obtain ⟨ha,hb⟩ := compare N le_rfl
    rw [ha,hb]
    exact Nat.lt_add_of_pos_right pos

/-- A nonempty list of chosen blocks gives precisely the support conditions
needed above. Several blocks can attain the same largest index. -/
lemma marked_blocks {B : Type} [Fintype B] [Nonempty B] (p : Entry)
    (index power : B → ℕ) (cut low : Mon)
    (large : ∀ b, p.1 < index b) (pos : ∀ b, 0 < power b)
    (supp : ∀ i, (∀ b, index b ≤ i) → expAt cut i = 0 ∧ expAt low i = 0) :
    Produced p (p.2-cut+low+∑ b, Finsupp.single (toDual (index b)) (power b)) := by
  obtain ⟨r,hr,gt⟩ := Finset.univ.exists_max_image index Finset.univ_nonempty
  let high : Mon := ∑ b, Finsupp.single (toDual (index b)) (power b)
  refine ⟨index r,cut,low,high,large r,rfl,?_,?_,?_⟩
  · exact fun i hi => supp i (fun b => le_trans (gt b (Finset.mem_univ _)) hi)
  · intro i hi
    unfold expAt high
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    exact Finsupp.single_eq_of_ne (show toDual i ≠ toDual (index b) from
      fun e => (lt_of_le_of_lt (gt b hb) hi).ne' (congrArg ofDual e))
  · unfold expAt high
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨r,hr,by rw [Finsupp.single_eq_same]; exact pos r⟩

/-- A support hypothesis is sufficient even for an infinite family of
coefficient functions. It is imposed on the differences after collecting
ordinary-label coefficients at each root. -/
theorem common_initial {D : Type} (R : D → Series)
    (h : ∀ d m, R d m ≠ base a m → ∃ p ∈ a.terms, Produced p m) :
    ∃ m c, InitialTerm (base a) m c ∧ ∀ d, InitialTerm (R d) m c := by
  obtain ⟨m,c,orig,early⟩ := base_initial a
  have same (d : D) (u : Mon) (le : toLex u ≤ toLex m) : R d u = base a u := by
    by_contra ne
    obtain ⟨p,hp,prod⟩ := h d u ne
    exact (not_lt_of_ge le) ((early p hp).trans (produced_later j prod))
  exact ⟨m,c,orig,fun d => ⟨(same d m le_rfl).trans orig.1,orig.2.1,
    fun u hu => (same d u hu.le).trans (orig.2.2 u hu)⟩⟩

end D7.Initial
end

-- Original module D7.SeriesOps
/-!
# Initial coefficients in the multivariate power series ring

The order dual on the indices gives priority to the largest differing
index. The small lemmas here relate the coefficient formulation used
for the marked partitions to Mathlib's multiplicative lexicographic order.
-/

noncomputable section
open scoped Classical
open OrderDual MvPowerSeries
namespace D7.SeriesOps
open Initial

abbrev PS := MvPowerSeries ℕᵒᵈ ℚ
abbrev MP := MvPolynomial ℕᵒᵈ ℚ
def y (i : ℕ) : PS := X (toDual i)
def Y (i : ℕ) : PS := (1 + y i)⁻¹
def ratio (i : ℕᵒᵈ) : PS := (1 + y (ofDual i)) * Y (ofDual i+1)

variable {a b : PS} {m n : Mon} {c d : ℚ}

lemma at_coeff (ha : InitialTerm a m c) : MvPowerSeries.coeff m a = c := ha.1

lemma order_eq (ha : InitialTerm a m c) : a.lexOrder = ↑(toLex m) := by
  apply le_antisymm
  · exact lexOrder_le_of_coeff_ne_zero (by rw [at_coeff ha]; exact ha.2.1)
  apply le_lexOrder_iff.mpr
  intro n h
  exact ha.2.2 n (WithTop.coe_lt_coe.mp h)

lemma before (ha : InitialTerm a m c) (lt : toLex n < toLex m) :
    MvPowerSeries.coeff n a = 0 := ha.2.2 n lt

theorem times (ha : InitialTerm a m c) (hb : InitialTerm b n d) :
    InitialTerm (a*b : PS) (m+n) (c*d) := by
  refine ⟨?_,mul_ne_zero ha.2.1 hb.2.1,?_⟩
  · change MvPowerSeries.coeff (m+n) (a*b : PS) = c*d
    rw [coeff_mul_of_add_lexOrder (order_eq ha) (order_eq hb),at_coeff ha,at_coeff hb]
  intro r hr
  apply coeff_eq_zero_of_lt_lexOrder (φ:=a*b) (d:=r)
  rw [lexOrder_mul,order_eq ha,order_eq hb,←WithTop.coe_add,←toLex_add]
  exact WithTop.coe_lt_coe.mpr hr

lemma constant (he : constantCoeff a=c) (hc : c≠0) : InitialTerm a 0 c := by
  refine ⟨he,hc,?_⟩
  intro n hn
  obtain ⟨i,_,lt⟩ := Finsupp.Lex.lt_iff.mp hn
  exact False.elim (Nat.not_lt_zero (n i) lt)

lemma start_var (i : ℕ) : InitialTerm (y i) (Finsupp.single (toDual i) 1) 1 := by
  refine ⟨?_,one_ne_zero,?_⟩
  · change MvPowerSeries.coeff _ (X _ : PS) = _
    rw [coeff_X,ite_eq_left rfl]
  intro n hn
  change MvPowerSeries.coeff _ (X _ : PS) = _
  rw [coeff_X,ite_eq_right (fun e => hn.ne (congrArg toLex e))]

lemma start_inv (i : ℕ) : InitialTerm (Y i) 0 1 :=
  constant (by simp [Y,y]) one_ne_zero

lemma subtract_later (ha : InitialTerm a m c) (hb : InitialTerm b n d)
    (lt : toLex m < toLex n) : InitialTerm (a-b : PS) m c := by
  refine ⟨?_,ha.2.1,?_⟩
  · change MvPowerSeries.coeff m (a-b) = _
    rw [map_sub,at_coeff ha,before hb lt,sub_zero]
  intro r hr
  change MvPowerSeries.coeff r (a-b) = _
  rw [map_sub,before ha hr,before hb (hr.trans lt),sub_zero]

lemma start_delta (i : ℕᵒᵈ) :
    InitialTerm (ratio i - 1 : PS) (Finsupp.single i 1) 1 := by
  let k := ofDual i
  have idn : ratio i - 1 = (y k-y (k+1))*Y (k+1) := by
    have e : (1+y (k+1))*Y (k+1) = 1 :=
      MvPowerSeries.mul_inv_cancel _ (by simp [y])
    change (1+y k)*Y (k+1) - 1 = _
    linear_combination e
  have lt : toLex (Finsupp.single (toDual k) 1 : Mon) <
      toLex (Finsupp.single (toDual (k+1)) 1 : Mon) := by
    apply lex_lt (k+1)
    · intro j hj
      have h1 : k≠j := by omega
      unfold expAt
      rw [Finsupp.single_eq_of_ne (show toDual j ≠ toDual k from h1.symm),
        Finsupp.single_eq_of_ne (show toDual j ≠ toDual (k+1) from hj.ne.symm)]
    · simp [expAt]
  rw [idn]
  simpa [k] using times (subtract_later (start_var k) (start_var (k+1)) lt) (start_inv (k+1))

lemma start_power {i : ℕᵒᵈ} (ha : InitialTerm a (Finsupp.single i 1) 1) (r : ℕ) :
    InitialTerm (a^r : PS) (Finsupp.single i r) 1 := by
  induction r with
  | zero =>
    rw [pow_zero,Finsupp.single_zero]
    exact constant (by simp) one_ne_zero
  | succ r ih =>
    rw [pow_succ,Finsupp.single_add]
    simpa using times ih ha

lemma start_product {I : Type} (s : Finset I) (f : I → PS) (r : I → Mon)
    (h : ∀ i, InitialTerm (f i) (r i) 1) :
    InitialTerm (∏ i ∈ s, f i : PS) (∑ i ∈ s, r i) 1 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.sum_empty]
    exact constant (by simp) one_ne_zero
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    simpa using times (h i) ih

lemma start_monomial (p : Mon) :
    InitialTerm (∏ i ∈ p.support, (ratio i - 1)^p i : PS) p 1 := by
  have e := start_product p.support (fun i => (ratio i-1)^p i)
    (fun i => Finsupp.single i (p i)) (fun i => start_power (start_delta i) (p i))
  have eq : ∑ i ∈ p.support, Finsupp.single i (p i) = p := Finsupp.sum_single p
  rwa [eq] at e

end D7.SeriesOps
end

-- Original module D7.Weighted
/-!
# A finite sum with translation-invariant multipliers

This proves the noncancellation after different shifts are combined.
All the products and the final sum are operations on formal series.
The inputs are actual homogeneous polynomials at the ratios of units.
-/

noncomputable section
open scoped Classical
open MvPowerSeries OrderDual
namespace D7.SeriesOps
open Initial

lemma least_sum {I : Type} {s : Finset I} (hs : s.Nonempty)
    (m : I → Mon) (c : I → ℚ) (F : I → PS)
    (hi : ∀ i ∈ s, InitialTerm (F i) (m i) (c i))
    (hd : Set.InjOn m (s:Set I)) :
    ∃ i ∈ s, InitialTerm (∑ j ∈ s, F j : PS) (m i) (c i) := by
  obtain ⟨i,mem,least⟩ := s.exists_min_image (fun i => toLex (m i)) hs
  refine ⟨i,mem,?_,(hi i mem).2.1,?_⟩
  · change MvPowerSeries.coeff (m i) (∑ j ∈ s, F j) = _
    rw [map_sum,Finset.sum_eq_single_of_mem i mem,at_coeff (hi i mem)]
    intro j hj ne
    exact before (hi j hj)
      (lt_of_le_of_ne (least j hj) (fun e => ne (hd mem hj (toLex_inj.mp e)).symm))
  intro r hr
  change MvPowerSeries.coeff r (∑ j ∈ s, F j) = _
  rw [map_sum]
  exact Finset.sum_eq_zero (fun j hj => before (hi j hj) (hr.trans_le (least j hj)))

def evalAt (p : MP) (z : ℕᵒᵈ → PS) := MvPolynomial.eval₂ C z p

def Invariant (p : MP) : Prop :=
  ∀ (z : ℕᵒᵈ → PS) (u : PS), evalAt p (fun i => z i + u) = evalAt p z

def weight : Mon →+ ℕ := Finsupp.weight (1 : ℕᵒᵈ → ℕ)

theorem homogeneous {p : MP} {r : ℕ} (hn : p≠0) (hi : Invariant p)
    (hh : p.IsHomogeneous r) :
    ∃ m c, InitialTerm (evalAt p ratio) m c ∧ weight m = r := by
  have e := hi ratio (-1)
  simp only [←sub_eq_add_neg] at e
  rw [←e,evalAt,MvPolynomial.eval₂_eq]
  let F : Mon → PS := fun n => C (p.coeff n)*∏ i ∈ n.support, (ratio i-1)^n i
  have hs (n : Mon) (h : n ∈ p.support) : InitialTerm (F n) n (p.coeff n) := by
    have hc : InitialTerm (C (p.coeff n) : PS) 0 (p.coeff n) :=
      constant (by simp) (MvPolynomial.mem_support_iff.mp h)
    simpa [F] using times hc (start_monomial n)
  obtain ⟨n,mem,h⟩ := least_sum (MvPolynomial.support_nonempty.mpr hn) id
    (fun n => p.coeff n) F hs (fun _ _ _ _ eq => eq)
  exact ⟨n,p.coeff n,h,hh (MvPolynomial.mem_support_iff.mp mem)⟩

def bracket (R : ℕ → PS) (t : ℚ) (d : ℕ) : PS :=
  R d - C t * (Y d * (1 + y 1)) * R 1

lemma bracket_initial {R : ℕ → PS} {t : ℚ} {m : Mon} {c : ℚ} {d : ℕ} (ht : t ≠ 1)
    (ha : InitialTerm (R d) m c) (hb : InitialTerm (R 1) m c) :
    InitialTerm (bracket R t d) m ((1-t)*c) := by
  by_cases h0 : t=0
  · simpa [bracket,h0] using ha
  have hu : InitialTerm (C t*(Y d*(1+y 1)) : PS) 0 t :=
    constant (by simp [Y,y]) h0
  have hv : InitialTerm (C t * (Y d * (1 + y 1)) * R 1 : PS) m (t*c) := by
    simpa using times hu hb
  refine ⟨?_,mul_ne_zero (sub_ne_zero.mpr ht.symm) ha.2.1,?_⟩
  · change MvPowerSeries.coeff m (bracket R t d) = _
    rw [bracket,map_sub,at_coeff ha,at_coeff hv,sub_mul,one_mul]
  intro n hn
  change MvPowerSeries.coeff n (bracket R t d) = _
  rw [bracket,map_sub,before ha hn,before hv hn,sub_zero]

theorem combine {R : ℕ → PS} {t : ℚ} {m : Mon} {c : ℚ}
    (ht : t ≠ 1) (hr : ∀ d, 0<d → InitialTerm (R d) m c)
    {s : Finset ℕ} (hs : s.Nonempty) (hpos : ∀ d ∈ s, 0<d)
    (p : ℕ → MP) (r : ℕ → ℕ) (hd : Set.InjOn r (s:Set ℕ))
    (hp : ∀ d ∈ s, p d ≠ 0 ∧ Invariant (p d) ∧ (p d).IsHomogeneous (r d)) :
    ∑ d ∈ s, evalAt (p d) ratio * bracket R t d ≠ 0 := by
  have init (d : ℕ) (h : d ∈ s) :
      ∃ u e, InitialTerm (evalAt (p d) ratio) u e ∧ weight u = r d := by
    obtain ⟨ne,inv,hom⟩ := hp d h
    exact homogeneous ne inv hom
  choose! u e h using init
  let n (d : ℕ) := u d + m
  let f (d : ℕ) := e d * ((1-t)*c)
  let F (d : ℕ) := evalAt (p d) ratio * bracket R t d
  have ht' (d : ℕ) (mem : d ∈ s) : InitialTerm (F d) (n d) (f d) :=
    times (h d mem).1 (bracket_initial ht (hr d (hpos d mem)) (hr 1 (by decide)))
  have hinj : Set.InjOn n (s:Set ℕ) := by
    intro i hi j hj eq
    have same : u i = u j := add_right_cancel eq
    exact hd hi hj ((h i hi).2.symm.trans ((congrArg weight same).trans (h j hj).2))
  obtain ⟨i,_,first⟩ := least_sum hs n f F ht' hinj
  intro hz
  have e0 := at_coeff first
  change ∑ d ∈ s, F d = 0 at hz
  rw [hz,map_zero] at e0
  exact first.2.1 e0.symm

end D7.SeriesOps
end

-- Original module D7.Grouped
noncomputable section
open scoped Classical
open MvPowerSeries OrderDual
namespace D7.SeriesOps
open Initial

def mon (u : Mon) : PS := MvPowerSeries.monomial u 1

lemma mon_sum {I : Type} (s : Finset I) (f : I → Mon) :
    mon (∑ i ∈ s, f i) = ∏ i ∈ s, mon (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [mon,monomial_zero_eq_C]
  | @insert a s h ih =>
    rw [Finset.sum_insert h,Finset.prod_insert h,←ih]
    simp [mon,monomial_mul_monomial]

lemma numerator (i : ℕ) : y i ∣ Y i-1 := by
  have e : (1+y i)*Y i = 1 := MvPowerSeries.mul_inv_cancel _ (by simp [y])
  exact ⟨-Y i,by linear_combination e⟩

lemma forced {p : PS} {u v : Mon} (h : mon u ∣ p) (hv : MvPowerSeries.coeff v p ≠ 0) :
    toLex u ≤ toLex v := by
  obtain ⟨q,rfl⟩ := h
  apply Finsupp.toLex_monotone
  by_contra he
  rw [mon,coeff_monomial_mul,ite_eq_right he] at hv
  exact hv rfl

end D7.SeriesOps
end

-- Original module D7.Translated
/-!
# From the multiset coefficient table to the translated input

A monomial at h is the ordinary-label multiset of the corresponding
row. The change of variables is invertible even if different translated
terms cancel. The collected coefficients satisfy the bounds needed for
the initial term of the grouped marked formula.
-/

noncomputable section
open scoped Classical
open OrderDual MvPolynomial
namespace D7.SeriesOps
open Initial

def shift : MP →ₐ[ℚ] MP := bind₁ (fun i => 1+X i)

lemma unshift (P : MP) : bind₁ (fun i => X i-1) (shift P) = P := by
  have e : (bind₁ (fun i => X i-1) : MP →ₐ[ℚ] MP).comp shift = AlgHom.id ℚ MP := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shift,bind₁_X_right]
  exact DFunLike.congr_fun e P

lemma survives {P : MP} (h : P≠0) : shift P ≠ 0 := by
  intro hz
  have e := unshift P
  rw [hz,map_zero] at e
  exact h e.symm

lemma bound_degree (P : MP) : (shift P).totalDegree ≤ P.totalDegree := by
  have e := congrArg shift (MvPolynomial.as_sum P)
  rw [e,map_sum]
  apply totalDegree_finsetSum_le
  intro n hn
  rw [shift,bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hn)
  apply Finset.sum_le_sum
  intro i _
  apply (totalDegree_pow _ _).trans
  have hx : totalDegree (1+X i : MP) ≤ 1 := by
    apply (totalDegree_add _ _).trans
    rw [totalDegree_one,totalDegree_X]
    decide
  simpa using Nat.mul_le_mul_left (n i) hx

structure Table (j : ℕ) where
  roots : Finset ℕ
  poly : ℕ → MP
  pos : ∀ h ∈ roots, 0 < h
  nonzero : ∃ h ∈ roots, poly h ≠ 0
  length : ∀ h ∈ roots, (poly h).IsHomogeneous j

variable {j : ℕ} (T : Table j)

def terms := T.roots.biUnion fun h => (shift (T.poly h)).support.image (fun n => (h,n))

lemma has_terms : (terms T).Nonempty := by
  obtain ⟨h,mem,ne⟩ := T.nonzero
  obtain ⟨n,hm⟩ := MvPolynomial.support_nonempty.mpr (survives ne)
  exact ⟨(h,n),Finset.mem_biUnion.mpr ⟨h,mem,Finset.mem_image.mpr ⟨n,hm,rfl⟩⟩⟩

lemma term_mem (p : Entry) (h : p ∈ terms T) :
    p.1 ∈ T.roots ∧ p.2 ∈ (shift (T.poly p.1)).support := by
  obtain ⟨a,ha,h'⟩ := Finset.mem_biUnion.mp h
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp h'
  exact ⟨ha,hn⟩

def collect : Input j where
  terms := terms T
  exists_term := has_terms T
  coef := fun p => (shift (T.poly p.1)).coeff p.2
  present := fun p h => MvPolynomial.mem_support_iff.mp (term_mem T p h).2
  bounded := by
    intro p h i
    obtain ⟨h0,h1⟩ := term_mem T p h
    have nz : T.poly p.1 ≠ 0 := by
      intro he
      rw [he,map_zero] at h1
      simp at h1
    exact (le_degreeOf_of_mem_support (toDual i) h1).trans
      ((degreeOf_le_totalDegree _ _).trans ((bound_degree _).trans
        ((T.length _ h0).totalDegree nz).le))

end D7.SeriesOps
end

-- Original module D7.Realize
noncomputable section
open scoped Classical
open MvPowerSeries OrderDual
namespace D7.SeriesOps
open Initial

def realize : MP →+* PS := MvPolynomial.eval₂Hom C X

def bs (m : Mon) : PS := ∏ i ∈ m.support, (1+X i)^m i

lemma realize_monomial (n : Mon) (c : ℚ) :
    realize (MvPolynomial.monomial n c) = C c * mon n := by
  rw [realize,MvPolynomial.eval₂Hom_monomial]
  have e : ∏ i ∈ n.support, (X i : PS)^n i = mon n := by
    have h := mon_sum n.support (fun i => Finsupp.single i (n i))
    have h' : ∑ i ∈ n.support, Finsupp.single i (n i) = n := Finsupp.sum_single n
    rw [h'] at h
    rw [h]
    exact Finset.prod_congr rfl (fun i _ => X_pow_eq _ _)
  exact congrArg (C c * ·) e

lemma realize_shift (n : Mon) (c : ℚ) :
    realize (shift (MvPolynomial.monomial n c)) = C c * bs n := by
  rw [shift,MvPolynomial.bind₁_monomial,map_mul,map_prod]
  simp only [map_pow,map_add,map_one,realize,MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X',bs]

lemma shifted_sum (P : MP) :
    (∑ n ∈ P.support, C (P.coeff n) * bs n) =
      ∑ m ∈ (shift P).support, C ((shift P).coeff m) * mon m := by
  have e := congrArg (fun p => realize (shift p)) (MvPolynomial.as_sum P)
  have f := congrArg realize (MvPolynomial.as_sum (shift P))
  simp only [map_sum,realize_shift] at e
  simp only [map_sum,realize_monomial] at f
  exact e.symm.trans f

variable {j : ℕ} (T : Table j)

lemma collect_sum (f : Entry → PS) :
    (∑ p ∈ (collect T).terms, f p) =
    ∑ h ∈ T.roots, ∑ m ∈ (shift (T.poly h)).support, f (h,m) := by
  change (∑ p ∈ terms T, f p) = _
  rw [terms,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro h _
    exact Finset.sum_image (fun _ _ _ _ e => congrArg Prod.snd e)
  intro h _ k _ hne
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨n,_,e⟩ := Finset.mem_image.mp hv'
  exact hne (congrArg Prod.fst e).symm

end D7.SeriesOps
end

-- Original module D7.Cutoff
/-!
# A cutoff argument independent of the derivative formula

A change of level N does not see the values of labels at least N.
The corresponding linear operator on input polynomials carries a
factor at y_N. After translating the input, every exponent of index
at least N is preserved and the factor at y_N is still present.
-/

noncomputable section
open scoped Classical
open OrderDual MvPolynomial
namespace D7.Cutoff
open Initial SeriesOps

def op (K : Mon → PS) : MP →+ PS where
  toFun P := P.coeff.sum (fun n c => MvPowerSeries.C c * bs n * K n)
  map_zero' := by simp
  map_add' P Q := Finsupp.sum_add_index'
    (f:=P.coeff) (g:=Q.coeff) (h:=fun n c => MvPowerSeries.C c * bs n * K n)
    (fun n => by simp) (fun n u v => by simp [add_mul])

variable (K : Mon → PS)

lemma apply_op (P : MP) : op K P =
    ∑ n ∈ P.support, MvPowerSeries.C (P.coeff n) * bs n * K n := rfl

lemma on_monomial (n : Mon) (c : ℚ) :
    op K (monomial n c) = MvPowerSeries.C c * bs n * K n := by
  exact sum_monomial_eq (b:=fun m a => MvPowerSeries.C a * bs m * K m) (by simp)

lemma bs_single (n : Mon) (i : ℕᵒᵈ) :
    bs (n+Finsupp.single i 1) = bs n * (1+MvPowerSeries.X i) := by
  have h := realize_shift (n+Finsupp.single i 1) 1
  rw [monomial_add_single,pow_one,map_mul,shift,bind₁_X_right] at h
  change realize (shift (monomial n 1) * (1+X i)) = _ at h
  rw [map_mul,realize_shift,map_one,one_mul,one_mul,map_add,map_one] at h
  rw [realize,MvPolynomial.eval₂Hom_X'] at h
  exact h.symm

def ignores (N : ℕ) : Prop :=
  ∀ i : ℕᵒᵈ, N ≤ ofDual i → ∀ n, K (n+Finsupp.single i 1) = K n

variable {N : ℕ}

lemma high_factor (hl : ignores K N) (i : ℕᵒᵈ) (hi : N ≤ ofDual i) (P : MP) :
    op K (P * (X i-1)) = op K P * MvPowerSeries.X i := by
  induction P using MvPolynomial.induction_on' with
  | monomial n c =>
    have he : monomial n c * X i = monomial (n+Finsupp.single i 1) c := by
      rw [monomial_add_single,pow_one]
    rw [mul_sub,mul_one,he,map_sub,on_monomial,on_monomial,bs_single,hl i hi]
    ring
  | add p q h j =>
    rw [add_mul,map_add,h,j,map_add,add_mul]

def reverseShift : MP →ₐ[ℚ] MP := bind₁ (fun i => X i-1)

def upper (N : ℕ) (m : Mon) := m.filter (fun i => N≤ofDual i)

lemma extra (hd : ∀ n, y N ∣ K n) (P : MP) : y N ∣ op K P := by
  rw [apply_op]
  exact Finset.dvd_sum (fun n _ => dvd_mul_of_dvd_right (hd n) _)

lemma insert_high (hl : ignores K N) {m : Mon}
    (h : ∀ c : ℚ, ∀ P : MP, mon (upper N m) * y N ∣ op K (reverseShift (monomial m c)*P))
    (i : ℕᵒᵈ) (c : ℚ) (P : MP) :
    mon (upper N (m+Finsupp.single i 1)) * y N ∣
      op K (reverseShift (monomial (m+Finsupp.single i 1) c)*P) := by
  have e : reverseShift (X i)=X i-1 := bind₁_X_right _ _
  rw [monomial_add_single,pow_one,map_mul reverseShift,e,upper,Finsupp.filter_add]
  by_cases hi : N≤ofDual i
  · rw [Finsupp.filter_single_of_pos (fun k : ℕᵒᵈ => N≤ofDual k) (a:=i) hi,mul_right_comm,high_factor K hl i hi]
    have eq (u : Mon) : mon (u+Finsupp.single i 1) = mon u * MvPowerSeries.X i := by
      rw [mon,mon,←pow_one (MvPowerSeries.X i : PS),MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial,one_mul]
    rw [eq,mul_right_comm]
    exact mul_dvd_mul (h c P) (dvd_refl _)
  · rw [Finsupp.filter_single_of_neg (fun k : ℕᵒᵈ => N≤ofDual k) (a:=i) hi,add_zero,mul_assoc]
    exact h c ((X i-1)*P)

theorem higher_divisor (hl : ignores K N) (hd : ∀ n, y N ∣ K n) (m : Mon) :
    ∀ c : ℚ, ∀ P : MP, mon (upper N m) * y N ∣ op K (reverseShift (monomial m c)*P) := by
  induction m using Finsupp.induction₂ with
  | zero =>
    intro c P
    simp only [upper,Finsupp.filter_zero,mon,MvPowerSeries.monomial_zero_eq_C,
      map_one,one_mul]
    exact extra K hd _
  | add_single i r m _ _ ih =>
    suffices step : ∀ k, ∀ c : ℚ, ∀ P : MP,
        mon (upper N (m+Finsupp.single i k)) * y N ∣
          op K (reverseShift (monomial (m+Finsupp.single i k) c)*P) from step r
    intro k
    induction k with
    | zero => simpa using ih
    | succ k hi =>
      rw [Finsupp.single_add,←add_assoc]
      exact insert_high K hl hi i

lemma strict {j h : ℕ} (m : Mon) (hn : h<N) :
    toLex (barrier j (h,m)) < toLex (upper N m + Finsupp.single (toDual N) 1) := by
  apply lex_lt N
  · intro i hi
    have lt := hn.trans hi
    rw [barrier_exp]
    simp only [lt,ite_true,ite_eq_right lt.ne,add_zero,expAt,upper,
      Finsupp.filter_apply,Finsupp.add_apply]
    rw [Finsupp.single_eq_of_ne (show toDual i ≠ toDual N from hi.ne'),add_zero,
        ite_eq_left (show N≤ofDual (toDual i) from hi.le)]
  · rw [barrier_exp]
    simp [expAt,upper,Finsupp.filter_apply,hn,hn.ne]

theorem changed {j h : ℕ} (hn : h<N) (hl : ignores K N) (hd : ∀ n, y N ∣ K n)
    (P : MP) {v : Mon} (hv : MvPowerSeries.coeff v (op K P) ≠ 0) :
    ∃ m ∈ (shift P).support, toLex (barrier j (h,m)) < toLex v := by
  have e : P = reverseShift (shift P) := (unshift P).symm
  rw [e,MvPolynomial.as_sum (shift P),map_sum,map_sum,map_sum] at hv
  obtain ⟨m,hm,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have hh := higher_divisor K hl hd m ((shift P).coeff m) 1
  have div : mon (upper N m + Finsupp.single (toDual N) 1) ∣
      op K (reverseShift (monomial m ((shift P).coeff m))) := by
    rw [mul_one,mon,show y N = MvPowerSeries.monomial (Finsupp.single (toDual N) 1) 1 from rfl,
      MvPowerSeries.monomial_mul_monomial,one_mul] at hh
    exact hh
  exact ⟨m,hm,(strict m hn).trans_le (forced div hv)⟩

end D7.Cutoff
end

-- Original module D7.Positions
/-!
# Labelled positions for a multiset

We use order statistics to index repeated positions separately. At
level N all labels at least N can be replaced by N, and the rule
extends to monomials of lower total degree by padding with N.
-/

noncomputable section
open scoped Classical
open OrderDual
namespace D7.Cutoff
open Initial SeriesOps

def below (n : Mon) (t : ℕ) := n.sum (fun i u => if ofDual i < t then u else 0)

lemma below_mono (n : Mon) : Monotone (below n) := by
  intro a b hab
  apply Finset.sum_le_sum
  intro i _
  by_cases h : ofDual i < a
  · simp [h,h.trans_le hab]
  · simp [h]

lemma below_le (n : Mon) (t : ℕ) : below n t ≤ weight n := by
  rw [weight,Finsupp.weight_apply]
  apply Finset.sum_le_sum
  intro i _
  simp
  split <;> simp

lemma below_next (n : Mon) (t : ℕ) :
    below n (t+1) = below n t + n (toDual t) := by
  have e (i : ℕᵒᵈ) :
      (if ofDual i<t+1 then n i else 0) =
      (if ofDual i<t then n i else 0) + (if i=toDual t then n i else 0) := by
    by_cases h : i=toDual t
    · simp [h]
    have hn : ofDual i ≠ t := h
    rw [ite_eq_right h,add_zero]
    have ht : ofDual i<t+1 ↔ ofDual i<t := by omega
    simp only [ht]
  unfold below Finsupp.sum
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [Finsupp.notMem_support_iff.mp h]

lemma below_high (n : Mon) {t : ℕ} {i : ℕᵒᵈ} (hi : t≤ofDual i) :
    below (n+Finsupp.single i 1) t = below n t := by
  unfold below
  rw [Finsupp.sum_add_index' (by intro; simp) (by intros; split <;> simp),
    Finsupp.sum_single_index (by simp),ite_eq_right (not_lt.mpr hi),add_zero]

def Has (n : Mon) (i : ℕ) := ∃ k, i < below n (k+1)

lemma has_of_lt {n : Mon} {i : ℕ} (h : i<weight n) : Has n i := by
  let u := n.support.sup ofDual
  have e : below n (u+1) = weight n := by
    rw [weight,Finsupp.weight_apply]
    apply Finset.sum_congr rfl
    intro k hk
    have hlt : ofDual k < u+1 := Nat.lt_succ_of_le (Finset.le_sup hk)
    simp [hlt]
  exact ⟨u,by rwa [e]⟩

def value (n : Mon) (i : ℕ) := if h : Has n i then Nat.find h else 0
def cap (n : Mon) (i N : ℕ) := if Has n i then min N (value n i) else N

lemma value_lt {n : Mon} {i : ℕ} (h : Has n i) (q : ℕ) :
    value n i < q ↔ i < below n q := by
  rw [value,dite_eq_left h]
  constructor
  · exact fun lt => (Nat.find_spec h).trans_le (below_mono n lt)
  intro hq
  cases q with
  | zero => simp [below] at hq
  | succ q => exact Nat.lt_succ_of_le (Nat.find_min' h hq)

lemma cap_lt (n : Mon) (i : ℕ) {q N : ℕ} (h : q≤N) :
    cap n i N < q ↔ i < below n q := by
  by_cases hv : Has n i
  · rw [cap,ite_eq_left hv,min_lt_iff,or_iff_right (not_lt.mpr h),value_lt hv]
  rw [cap,ite_eq_right hv,iff_of_false (not_lt.mpr h)]
  intro hi
  exact hv ⟨q,hi.trans_le (below_mono n (Nat.le_succ _))⟩

lemma cap_le (n : Mon) (i N : ℕ) : cap n i N ≤ N := by
  unfold cap
  split
  · apply min_le_left
  · exact le_rfl

lemma cap_high {v : ℕᵒᵈ} {N : ℕ} (h : N≤ofDual v) (n : Mon) (i : ℕ) :
    cap (n+Finsupp.single v 1) i N = cap n i N := by
  have same (q) (hq : q ≤ N) :
      cap (n+Finsupp.single v 1) i N < q ↔ cap n i N < q := by
    rw [cap_lt _ _ hq,below_high n (hq.trans h),cap_lt _ _ hq]
  exact le_antisymm
    (le_of_not_gt fun he => lt_irrefl _ ((same _ (cap_le _ _ _)).mpr he))
    (le_of_not_gt fun he => lt_irrefl _ ((same _ (cap_le _ _ _)).mp he))

lemma cap_down (n : Mon) (i N : ℕ) : min N (cap n i (N+1)) = cap n i N := by
  unfold cap
  split <;> omega

lemma count_lt {n : Mon} {j : ℕ} (h : weight n=j) (q : ℕ) :
    (Finset.univ.filter (fun i : Fin j => value n i.val < q)).card = below n q := by
  have test (i : Fin j) : value n i.val < q ↔ i.val < below n q :=
    value_lt (has_of_lt (h.symm ▸ i.isLt)) _
  have le : below n q ≤ j := (below_le n q).trans h.le
  by_cases eq : below n q=j
  · simp [test,eq]
  let k : Fin j := ⟨below n q,by omega⟩
  have e : Finset.univ.filter (fun i : Fin j => value n i.val < q) = Finset.Iio k := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio,test]
    rfl
  rw [e,Fin.card_Iio]

theorem multiplicity {n : Mon} {j : ℕ} (h : weight n=j) (q : ℕ) :
    (Finset.univ.filter (fun i : Fin j => value n i.val = q)).card = n (toDual q) := by
  have e : Finset.univ.filter (fun i : Fin j => value n i.val < q+1) =
      Finset.univ.filter (fun i : Fin j => value n i.val < q) ∪
      Finset.univ.filter (fun i : Fin j => value n i.val = q) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    omega
  have hd : Disjoint (Finset.univ.filter (fun i : Fin j => value n i.val < q))
      (Finset.univ.filter (fun i : Fin j => value n i.val = q)) := by
    exact Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_filter.mp h1).2.ne (Finset.mem_filter.mp h2).2
  have c := count_lt h (q+1)
  rw [e,Finset.card_union_of_disjoint hd,count_lt h,below_next] at c
  exact Nat.add_left_cancel c

end D7.Cutoff
end

-- Original module D7.Numerators
noncomputable section
open scoped Classical
open OrderDual
namespace D7.Cutoff
open Initial SeriesOps
def useLevel (N t : ℕ) : PS := if t≤N then Y t else 1

lemma level_div (N k : ℕ) : y (N+1) ∣ useLevel (N+1) k - useLevel N k := by
  rcases lt_trichotomy k (N+1) with lt|rfl|gt
  · simp [useLevel,lt.le,Nat.le_of_lt_succ lt]
  · simpa [useLevel] using numerator (N+1)
  · simp [useLevel,not_le.mpr gt,not_le.mpr (show N<k by omega)]

end D7.Cutoff
end

-- Original module D7.RowRecCommon
/-!
# Shift tests used in the equal reciprocal-sum comparison

The ordinary test is needed only for the zeroth layer of the positive
branches. The marked test permits that layer as well.
-/

noncomputable section
namespace D7.RowRec

def CommonLaw : Prop :=
  ∀ {j : ℕ} {A B : Deck.Bag}, Pole.Layer j A → Pole.Layer j B → A ≠ B →
    ∀ {t : ℚ}, t ≠ 1 → ∀ {s : Finset ℕ}, s.Nonempty → (∀ d ∈ s, 0 < d) →
      ∀ (f : ℕ → SeriesOps.MP) (r : ℕ → ℕ), Set.InjOn r (s:Set ℕ) →
        (∀ d ∈ s, f d ≠ 0 ∧ SeriesOps.Invariant (f d) ∧ (f d).IsHomogeneous (r d)) →
          ∑ d ∈ s, MvPolynomial.aeval (fun i : ℕᵒᵈ => Pole.z (OrderDual.ofDual i)) (f d) *
            (Seat.responseAt A B d - t • (Pole.y d * Pole.b 1 * Seat.responseAt A B 1)) ≠ 0

def PlainLaw : Prop :=
  ∀ {s : Finset ℕ}, s.Nonempty → (∀ d ∈ s, 0 < d) →
    ∀ (f : ℕ → SeriesOps.MP) (r : ℕ → ℕ), Set.InjOn r (s:Set ℕ) →
      (∀ d ∈ s, f d ≠ 0 ∧ SeriesOps.Invariant (f d) ∧ (f d).IsHomogeneous (r d)) →
        ∑ d ∈ s, MvPolynomial.aeval (fun i : ℕᵒᵈ => Pole.z (OrderDual.ofDual i)) (f d) *
          Pole.y d ≠ 0

end D7.RowRec
end

-- Original module D7.LawUnits
/-!
# Evaluation at reciprocal series on a finite interval

Laurent exponents are stored as unrestricted sequences. A multiplicative
map on the whole algebra is obtained by retaining a finite interval.
Only finitely many coordinates matter for any instance of the comparison.
-/
noncomputable section
open OrderDual Filter
namespace D7.Arc
open SeriesOps Pole

def seriesUnit (i : ℕ) : PSˣ := Units.mkOfMulEqOne (Y i) (1+SeriesOps.y i)
  (by rw [mul_comm]; exact MvPowerSeries.mul_inv_cancel _ (by simp [SeriesOps.y]))

def weights (N : ℕ) : Multiplicative Pole.Vector →* PSˣ where
  toFun v := ∏ i ∈ Finset.range (N+1), seriesUnit i ^ v.toAdd i
  map_one' := by simp
  map_mul' a b := by
    simp only [show (a*b).toAdd=a.toAdd+b.toAdd from rfl,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

def evaluate (N : ℕ) : Laurent →ₐ[ℚ] PS :=
  AddMonoidAlgebra.lift ℚ PS Pole.Vector ((Units.coeHom PS).comp (weights N))

variable {N i : ℕ}

lemma weight_y (h : i≤N) : weights N (Multiplicative.ofAdd (basis i))=seriesUnit i := by
  change (∏ k ∈ Finset.range (N+1), seriesUnit k ^ basis i k)=_
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · simp [basis]
  intro k _ ne
  simp [basis,ne]

lemma eval_y (h : i≤N) : evaluate N (Pole.y i)=Y i := by
  rw [evaluate,Pole.y,unit,AddMonoidAlgebra.lift_single,one_smul,MonoidHom.comp_apply,weight_y h]
  rfl

lemma eval_b (h : i≤N) : evaluate N (b i)=1+SeriesOps.y i := by
  rw [evaluate,b,unit,AddMonoidAlgebra.lift_single,one_smul,MonoidHom.comp_apply,
    show Multiplicative.ofAdd (-basis i)=(Multiplicative.ofAdd (basis i))⁻¹ from rfl,map_inv,weight_y h]
  rfl

lemma eval_z (h : i+1≤N) : evaluate N (z i)=ratio (toDual i) := by
  rw [z_eq,map_mul,eval_y h,eval_b (by omega),mul_comm];rfl

def atZ : MP →ₐ[ℚ] Laurent := MvPolynomial.aeval (fun i => z (ofDual i))

lemma eval_poly (p : MP) : ∀ᶠ N in atTop, evaluate N (atZ p)=evalAt p ratio := by
  change ∀ᶠ N in atTop, evaluate N (atZ p)=MvPolynomial.eval₂Hom MvPowerSeries.C ratio p
  induction p using MvPolynomial.induction_on with
  | C r =>
    apply Eventually.of_forall
    intro N
    rw [atZ,MvPolynomial.aeval_C,AlgHom.commutes,MvPowerSeries.algebraMap_apply,
      MvPolynomial.eval₂Hom_C];rfl
  | add f g ih jh =>
    filter_upwards [ih,jh] with N a b
    rw [map_add,map_add,map_add,a,b]
  | mul_X f i ih =>
    filter_upwards [ih,eventually_ge_atTop (ofDual i+1)] with N a b
    rw [map_mul,map_mul,map_mul,a,MvPolynomial.eval₂Hom_X',atZ,MvPolynomial.aeval_X,eval_z b]
    rfl

end D7.Arc
end

-- Original module D7.LawPlain
/-! # Passing from a common initial term to the two Laurent tests -/
noncomputable section
open Filter OrderDual
namespace D7.Arc
open Pole SeriesOps Initial Trunk Deck

lemma lift_test {s : Finset ℕ} {f : ℕ → MP} {u : ℕ → Laurent} {v : ℕ → PS}
    (q : ∀ i ∈ s, ∀ᶠ N in atTop, evaluate N (u i)=v i)
    (h : ∑ d ∈ s, evalAt (f d) ratio*v d≠0) :
    ∑ d ∈ s, atZ (f d)*u d≠0 := by
  intro e
  obtain ⟨N,w⟩ := ((eventually_all_finset s
    (p:=fun d N => evaluate N (atZ (f d))=evalAt (f d) ratio ∧ evaluate N (u d)=v d)).mpr
    (fun i hi => (eval_poly (f i)).and (q i hi))).exists
  apply h
  rw [←map_zero (evaluate N),←e,map_sum]
  exact Finset.sum_congr rfl fun d hd => by rw [map_mul,(w d hd).1,(w d hd).2]

theorem plain : RowRec.PlainLaw := by
  intro s hs hp f r hd hf
  have v := combine (R:=Y) (t:=0) zero_ne_one (fun d _ => start_inv d) hs hp f r hd hf
  simp only [bracket,map_zero,zero_mul,sub_zero] at v
  exact lift_test (u:=Pole.y) (fun i _ => by
    filter_upwards [eventually_ge_atTop i] with N h
    exact eval_y h) v

def coherent (w : ℕ → Laurent) :=
  ∃ U : ℕ → PS, (∀ d, 0<d → ∀ᶠ N in atTop, evaluate N (w d)=U d) ∧
    ∃ m c, ∀ d, 0<d → InitialTerm (U d) m c

lemma eval_bracket (w : ℕ → Laurent) (t : ℚ) (U : ℕ → PS)
    (vu : ∀ d, 0<d → ∀ᶠ N in atTop, evaluate N (w d)=U d) {d : ℕ} (hd : 0<d) :
    ∀ᶠ N in atTop, evaluate N (w d-t • (Pole.y d*b 1*w 1))=bracket U t d := by
  filter_upwards [vu d hd,vu 1 (by decide),eventually_ge_atTop d] with N g k m
  rw [map_sub,map_rat_smul,map_mul,map_mul,eval_y m,eval_b (by omega),g,k,
    Algebra.smul_def,MvPowerSeries.algebraMap_apply,bracket,mul_assoc (MvPowerSeries.C t)]
  rfl

theorem law_of (h : ∀ {j : ℕ} {A B : Bag}, Layer j A → Layer j B → A≠B →
    coherent (Seat.responseAt A B)) : RowRec.CommonLaw := by
  intro j A B a b k t ne s hs hp f r hd hf
  obtain ⟨U,q,m,c,e⟩ := h a b k
  have nz := combine ne e hs hp f r hd hf
  exact lift_test (u:=fun d => Seat.responseAt A B d-t •
    (Pole.y d*Pole.b 1*Seat.responseAt A B 1))
    (fun i hi => eval_bracket _ _ _ q (hp i hi)) nz

end D7.Arc
end

-- Original module D7.LawIterate
/-! # The numerator recurrence for an arbitrary number of marked shifts -/
noncomputable section
namespace D7.Arc
open Trunk Pole Symbol

def iterate {T : Type} [CommRing T] (u : T) (F : ℕ → T) (d : ℕ) : ℕ → Row → T
  | 0, _ => 0
  | n+1, L => u*F (L.sum+d) -
      ((only L).map fun p => u*F p.1.sum*iterate u F d n p.2).sum

lemma R_rest (d h : ℕ) (hp : 0<h) (L : Row) :
    R d h L=full h d L-((only L).map fun p => block h p.1*R d h p.2).sum := by
  have m := invert (A h) (responseQ h d) (response h d) (cut_zero h) (responseQ_eq h hp d) L
  have z := head_sum L.card (S:=only L) (f:=fun p => A h p.1*responseQ h d p.2)
    (g:=fun p => block h p.1*R d h p.2) (fun p a => by
      rw [←FD.split_size (Multiset.mem_filter.mp a).1]
      exact (cut_head h hp _).mul (quotient_head h hp d _))
  have b := ((response_head h hp d L).sub z).2
  rw [←m] at b
  exact b

def mapped (f : ℕ → ℕ) (p : Row × Row) := (p.1.map f,p.2.map f)

lemma map_split (f : ℕ → ℕ) (L : Row) :
    (L.map f).antidiagonal=L.antidiagonal.map (mapped f) := by
  induction L using Multiset.induction_on with
  | empty => simp [mapped]
  | cons i L ih =>
    rw [Multiset.map_cons,Multiset.antidiagonal_cons,Multiset.antidiagonal_cons,ih,
      Multiset.map_add,Multiset.map_map,Multiset.map_map,Multiset.map_map,Multiset.map_map]
    simp only [mapped,Function.comp_def,Prod.map,id_eq,Multiset.map_cons]

lemma map_only (f : ℕ → ℕ) (L : Row) :
    only (L.map f)=(only L).map (mapped f) := by
  simp only [only,map_split,Multiset.filter_map]
  apply congrArg (Multiset.map _)
  apply Multiset.filter_congr
  intro p _
  simp [mapped]

lemma only_smaller {p : Row × Row} {L : Row} (h : p∈only L) : p.2.card<L.card := by
  obtain ⟨t,g⟩ := Multiset.mem_filter.mp h
  have := FD.split_size t
  have := Multiset.card_pos.mpr g
  omega

variable {T U : Type} [CommRing T] [CommRing U]

lemma map_iterate (f : T →+* U) (u : T) (F : ℕ → T) (d n : ℕ) (L : Row) :
    f (iterate u F d n L)=iterate (f u) (f ∘ F) d n L := by
  induction n generalizing L with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate,iterate,map_sub,map_multiset_sum,Multiset.map_map]
    simp only [map_mul,Function.comp_def,ih]

lemma same_constant (u : T) (d e n : ℕ) (L : Row) (f : ℕ → ℕ) :
    iterate u (fun _ => 1) d n (L.map f)=iterate u (fun _ => 1) e n L := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [iterate,iterate,map_only,Multiset.map_map]
    simp only [mapped,Function.comp_def,ih]

end D7.Arc
end
