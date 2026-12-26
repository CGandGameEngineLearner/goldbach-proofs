import Conjectures.ChromaticTrees.DiameterSevenReconstruction.PureExpanded

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroShortLabels
/-!
# Aggregate identities when a centre is not a branching row

Removing the padding zeros from the degree-indexed totals gives the
sum of the centre terminals and all child terminals, with arbitrary
weights on the sizes. This identity survives an unmarked centre even
when its size also occurs on the opposite side.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {K : Type} [Field K] (z : K)

def unpadded (r : Row) := (r.map fun i => if i=0 then 0 else z^i).sum

def summedRows (f : ℕ → K) (A : Multiset Row) :=
  (A.map fun c => f c.card * unpadded z c).sum

lemma unpadded_add (c d : Row) : unpadded z (c+d) = unpadded z c + unpadded z d := by
  simp [unpadded]

lemma unpadded_sum (A : Multiset Row) : (A.map (unpadded z)).sum = unpadded z A.sum := by
  induction A using Multiset.induction_on with
  | empty => simp [unpadded]
  | cons c A ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.sum_cons,unpadded_add]

lemma unpadded_positive {c : Row} (h : ∀ i ∈ c, 0 < i) :
    unpadded z c = labelSum z c := by
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro i hi
  exact ite_eq_right (h i hi).ne'

lemma unpadded_centre (s : Trunk.Side) :
    unpadded z (State.centralRow s) = labelSum z (direct s) := by
  rw [State.centralRow,unpadded_add,unpadded_positive z (fun i hi => State.direct_pos s hi)]
  simp [unpadded]

lemma summed_group (A : Multiset Row) (f : ℕ → K) (p : ℕ) :
    summedRows z f (RowRec.group A p) = f p * unpadded z (RowRec.group A p).sum := by
  rw [summedRows,← unpadded_sum,← Multiset.sum_map_mul_left]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c hc
  rw [(Multiset.mem_filter.mp hc).2]

lemma summed_equal {A B : Multiset Row} (f : ℕ → K)
    (h : ∀ p, (RowRec.group A p).sum = (RowRec.group B p).sum) :
    summedRows z f A = summedRows z f B := by
  let S := (RowRec.profile A + RowRec.profile B).toFinset
  have sub (M : Multiset Row) (hm : ∀ i ∈ M, i.card ∈ S) :
      summedRows z f M = ∑ p ∈ S, f p * unpadded z (RowRec.group M p).sum := by
    simp only [← summed_group]
    exact grouped_values M S _ hm
  rw [sub A (fun i hi => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr
      (.inl (Multiset.mem_map.mpr ⟨i,hi,rfl⟩)))),
    sub B (fun i hi => Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr
      (.inr (Multiset.mem_map.mpr ⟨i,hi,rfl⟩))))]
  exact Finset.sum_congr rfl (fun p _ => by rw [h p])

lemma pure_centre (y : K) {s : Trunk.Side} (hs : positive s = 0) :
    centreSum y z s = labelSum z (direct s) := by
  rw [centre_value,neighbours_parts,hs,Multiset.map_zero,add_zero]
  simp [typeValue,labelSum,tipType,Function.comp_def]

lemma pure_sum {s : Trunk.Side} (hs : positive s = 0) (f : ℕ → K) :
    summedRows z f (State.rows s) =
      f (degree s)*labelSum z (direct s) + rowWeight z f s := by
  rw [State.rows,Pure.child_pool hs,summedRows,Multiset.map_cons,Multiset.sum_cons,
    unpadded_centre,State.centre_card]
  congr 1
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c hc
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp hc
  rw [unpadded_positive z (row_pos b)]

lemma summed_add (A B : Multiset Row) (f : ℕ → K) :
    summedRows z f (A+B) = summedRows z f A + summedRows z f B := by
  simp [summedRows]

variable {s t u v : Trunk.Side}

theorem pure_aggregate (m : Pure.Aligned s t u v) (f : ℕ → K) :
    f (degree s)*labelSum z (direct s) + rowWeight z f s +
      (f (degree t)*labelSum z (direct t) + rowWeight z f t) =
    f (degree s)*labelSum z (direct u) + rowWeight z f u +
      (f (degree t)*labelSum z (direct v) + rowWeight z f v) := by
  have e := summed_equal z f (Pure.all_totals m)
  rw [summed_add,summed_add,pure_sum z m.a.2,pure_sum z m.b.2,
    pure_sum z m.c.2,pure_sum z m.d.2,←m.ds,←m.dt] at e
  exact e

lemma weight_single {c : Row} (hs : zeroRows s = {c}) (f : ℕ → K) :
    rowWeight z f s = f c.card * labelSum z c := by simp [rowWeight,hs]

lemma constant_weight (s : Trunk.Side) :
    rowWeight z (fun _ => 1) s = labelSum z (zeroRows s).sum := by
  simp only [rowWeight,one_mul,label_total]

end D7.Zero
end

-- Original module D7.ZeroShortBase
/-!
# A short side and a longer branching side

The divided product for a single row is independent of that row.
Consequently the entire long factor is determined. The unique
branching record also fixes the direct terminals of the long side.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

lemma child_count_pure {s : Trunk.Side} (hs : positive s = 0) :
    (children s).card = (zeroRows s).card := by
  rw [← Pure.child_pool hs,Multiset.card_map]

lemma same_row_count (m : Pure.Aligned s t u v) :
    (zeroRows s).card = (zeroRows u).card ∧ (zeroRows t).card = (zeroRows v).card := by
  rw [← zero_widths,← zero_widths u,← zero_widths t,← zero_widths v,m.leftW,m.rightW]
  exact ⟨rfl,rfl⟩

lemma opposite_direct (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : 2 ≤ (zeroRows t).card) : direct t = direct v := by
  have l : (children s).card = 1 := (child_count_pure m.a.2).trans hs
  have r : 2 ≤ (children t).card := by rw [child_count_pure m.b.2]; exact ht
  rcases State.branching_centres m.toMatch with ⟨_,a⟩|⟨a,_⟩
  · exact a.2 r
  have e := Pure.side_count m.b m.d m.rightW
  have k := a.1
  omega

lemma singleton_G {A B : Multiset Row} (h : A.card = 1) (k : B.card = 1) :
    RowRec.G RowRec.labels A = RowRec.G RowRec.labels B := by
  obtain ⟨c,rfl⟩ := Multiset.card_eq_one.mp h
  obtain ⟨d,rfl⟩ := Multiset.card_eq_one.mp k
  apply (RowRec.G_iff _ _ _).mpr
  refine ⟨RowRec.form RowRec.labels c - RowRec.form RowRec.labels d,?_⟩
  simp [RowRec.full,RowRec.product]

lemma opposite_G (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1) :
    RowRec.G RowRec.labels (zeroRows t) = RowRec.G RowRec.labels (zeroRows v) := by
  have h := Hub.bare_product RowRec.labels m.toMatch m.a.1 m.b.1 m.c.1 m.d.1
  have hu := (same_row_count m).1.symm.trans hs
  rw [← singleton_G hs hu] at h
  exact mul_left_cancel₀ (RowRec.G_nonzero (by omega : 0 < (zeroRows s).card)) h

lemma opposite_sum (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : 2 ≤ (zeroRows t).card) : (zeroRows t).sum = (zeroRows v).sum :=
  Lock.sum_of_G (same_row_count m).2 ht (opposite_G m hs)

lemma short_sum (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : 2 ≤ (zeroRows t).card) :
    direct s + (zeroRows s).sum = direct u + (zeroRows u).sum := by
  have e := pure_aggregate formalZ m (fun _ => 1)
  rw [opposite_direct m hs ht,constant_weight,constant_weight,constant_weight,
    constant_weight,opposite_sum m hs ht] at e
  simp only [one_mul,add_left_inj] at e
  apply label_injective
  rw [label_sum_add,label_sum_add]
  exact e

lemma short_sizes {p : ℕ} {c : Row} (h : zeroRows s = {c}) (hc : c.card=p) :
    widths s = {p} := by simp [widths,h,hc]

structure ShortData (s t u v : Trunk.Side) (c d : Row) : Prop where
  left : zeroRows s = {c}
  right : zeroRows u = {d}
  equal : c.card = d.card
  long : direct t = direct v
  sum : direct s + c = direct u + d

lemma short_data (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : 2 ≤ (zeroRows t).card) : ∃ c d, ShortData s t u v c d := by
  obtain ⟨c,hc⟩ := Multiset.card_eq_one.mp hs
  obtain ⟨d,hd⟩ := Multiset.card_eq_one.mp ((same_row_count m).1.symm.trans hs)
  have k := m.leftW
  rw [short_sizes hc rfl,short_sizes hd rfl,Multiset.singleton_inj] at k
  refine ⟨c,d,hc,hd,k,opposite_direct m hs ht,?_⟩
  simpa [hc,hd] using short_sum m hs ht

end D7.Zero
end

-- Original module D7.ZeroShortRecover
/-!
# Full recovery for a short unmarked side with a longer opposite side

The comparison uses the aggregate over all zero vertices, retaining the
unmarked centre in its size class. A possible transfer then has only one
free scalar. The pole-free coefficient test forces that scalar to vanish.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side} {c d : Row} {K : Type} [Field K] (z : K)

lemma short_difference (a : ShortData s t u v c d) (f : ℕ → K) :
    rowWeight z f s - rowWeight z f u =
      - f c.card * (labelSum z (direct s) - labelSum z (direct u)) := by
  have e := congrArg (labelSum z) a.sum
  rw [label_sum_add,label_sum_add] at e
  rw [weight_single z a.left,weight_single z a.right,←a.equal]
  linear_combination f c.card * e

lemma opposite_difference (m : Pure.Aligned s t u v) (a : ShortData s t u v c d) (f : ℕ → K) :
    rowWeight z f t - rowWeight z f v =
      (f c.card - f (degree s)) * (labelSum z (direct s) - labelSum z (direct u)) := by
  have e := pure_aggregate z m f
  rw [a.long] at e
  linear_combination e - short_difference z a f

lemma child_weight_eq (y g : K) (e : Aligned s t u v) : childW y g s t = childW y g u v := by
  obtain ⟨k,l,_⟩ := weights_align y g e
  funext i
  rw [childW,childW,k,l]

lemma pure_reverse (m : Pure.Aligned s t u v) : Aligned t s v u := Pure.to_zero (Pure.reverse m)

lemma transfer_term (y g : K) (m : Pure.Aligned s t u v) (a : ShortData s t u v c d) :
    incidenceSum y z g s t - incidenceSum y z g u v =
      exchangeTerm y g s t c.card * (labelSum z (direct s) - labelSum z (direct u)) := by
  have e := Pure.to_zero m
  obtain ⟨_,l,r⟩ := weights_align y g e
  rw [incidenceSum,incidenceSum,←l,←r,← child_weight_eq y g e,
    ← child_weight_eq y g (pure_reverse m),pure_centre z y m.a.2,pure_centre z y m.b.2,
    pure_centre z y m.c.2,pure_centre z y m.d.2,a.long,exchangeTerm]
  linear_combination short_difference z a (childW y g s t) +
    opposite_difference z m a (childW y g t s)

lemma labelZ_injective : Function.Injective (labelSum labelZ) := by
  intro c d h
  rw [label_lift,label_lift] at h
  exact label_injective (Polynomial.C_injective (embedY_inj _ h))

theorem recover_short_centre (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : 2 ≤ (zeroRows t).card) : direct s = direct u ∧ zeroRows s = zeroRows u := by
  obtain ⟨c,d,a⟩ := short_data m hs ht
  have k := transfer_term labelZ formalY formalA m a
  have i := first_variation formalY labelZ formalA m.toMatch (Pure.to_zero m) (varY_ne _)
    (varY_ne_one _) (tilt_condition formalZ_ne) (formal_shares formalZ)
  rw [i,sub_self] at k
  have ne := exchange_nonzero t (short_sizes a.left rfl) (centre_positive m.toMatch.left)
  have e := labelZ_injective (sub_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left ne))
  have sum := a.sum
  rw [e] at sum
  exact ⟨e,by rw [a.left,a.right,add_left_cancel sum]⟩

lemma recover_long_rows (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : 2 ≤ (zeroRows t).card) : zeroRows t = zeroRows v := by
  obtain ⟨a,b⟩ := recover_short_centre m hs ht
  have e := opposite_direct m hs ht
  have headS : State.centralRow s = State.centralRow u := by
    rw [State.centralRow,State.centralRow,Pure.side_count m.a m.c m.leftW,a]
  have headT : State.centralRow t = State.centralRow v := by
    rw [State.centralRow,State.centralRow,Pure.side_count m.b m.d m.rightW,e]
  have hn := State.monic_rows m.toMatch
  rw [Pure.split_full m.a m.b,Pure.split_full m.c m.d,headS,headT,Pure.joint,Pure.joint,
    b] at hn
  simp only [Multiset.map_add] at hn
  apply Circle.recover_one m.rightW (by omega : 0 < (zeroRows t).card)
    (widths_positive t) (opposite_G m hs) _ (add_left_cancel (add_left_cancel hn))
  intro p
  have h := Pure.all_totals m p
  rw [Pure.split_full m.a m.b,Pure.split_full m.c m.d,headS,headT,Pure.joint,Pure.joint,b] at h
  simp only [RowRec.group_add,Multiset.sum_add] at h
  exact add_left_cancel (add_left_cancel h)

theorem short_long (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : 2 ≤ (zeroRows t).card) : allChildren s t = allChildren u v := by
  apply Pure.apply_joint m
  rw [Pure.joint,Pure.joint,(recover_short_centre m hs ht).2,recover_long_rows m hs ht]

end D7.Zero
end

-- Original module D7.ZeroPathBalance
/-!
# One comparison for all repeated-weight patterns of a four-vertex path

The vertex aggregates annihilate a constant, a linear and a squared
weight, and also the weight complementary to a vertex. In the first
variation this leaves only the sums on adjacent pairs and the two
connected triples. The largest exponent determines the sum of the
endpoint differences, including the case of four equal weights.
-/

noncomputable section
open Polynomial
namespace D7.Zero

variable {K : Type} [Field K]

def pathTerm (x y z w l c d r : K) :=
  x*y*(l+c) + y*z*(c+d) + z*w*(d+r) + x*y*z*r + y*z*w*l

def pathEquation (p a b q : ℕ) (l c d r : K) : Polynomial K :=
  X^(p+a)*C (l+c) + X^(a+b)*C (c+d) + X^(b+q)*C (d+r) +
  X^(p+a+b)*C r + X^(a+b+q)*C l

lemma reverse_equation (p a b q : ℕ) (l c d r : K) :
    pathEquation q b a p r d c l = pathEquation p a b q l c d r := by
  simp only [pathEquation,pow_add,map_add]
  ring

lemma top_endpoint {p a b q : ℕ} {l c d r : K} (ha : 0<a) (hb : 0<b) (hq : 0<q)
    (h : p ≤ q) (e : pathEquation p a b q l c d r = 0) :
    (if p=q then r else 0) + l = 0 := by
  have k := congrArg (fun f : Polynomial K => f.coeff (a+b+q)) e
  have eq : a+b+q=p+a+b ↔ p=q := by omega
  simp only [pathEquation,coeff_add,coeff_mul_C,coeff_X_pow,coeff_zero,ite_true,
    ite_eq_right (by omega : a+b+q ≠ p+a),ite_eq_right (by omega : a+b+q ≠ a+b),
    ite_eq_right (by omega : a+b+q ≠ b+q),eq,zero_mul,one_mul,zero_add] at k
  simpa [ite_mul] using k

lemma short_end_balance {p a b q : ℕ} {c d r : K}
    (hp : 0<p) (hb : 0<b)
    (h : q < p+a ∨ d+r=0)
    (e : pathEquation p a b q 0 c d r = 0) : r = 0 := by
  have k := congrArg (fun f : Polynomial K => f.coeff (p+a+b)) e
  simp only [pathEquation,coeff_add,coeff_mul_C,coeff_X_pow,coeff_zero,ite_true,
    ite_eq_right (by omega : p+a+b ≠ p+a),ite_eq_right (by omega : p+a+b ≠ a+b),
    zero_mul,mul_zero,one_mul,zero_add,add_zero] at k
  rcases h with h|h
  · rwa [ite_eq_right (by omega : p+a+b ≠ b+q),zero_mul,zero_add] at k
  rwa [h,mul_zero,zero_add] at k

lemma left_endpoint_balance {p a b q : ℕ} {l c d r : K}
    (hp : 0<p) (ha : 0<a) (hb : 0<b) (hq : 0<q) (h : p ≤ q)
    (total : l+c+d+r = 0)
    (weights : ∀ k, (if k=p then l else 0) + (if k=a then c else 0) +
      (if k=b then d else 0) + (if k=q then r else 0) = 0)
    (e : pathEquation p a b q l c d r = 0) : l+r=0 := by
  have k := top_endpoint ha hb hq h e
  rcases h.eq_or_lt with eq|lt
  · rw [ite_eq_left eq] at k
    exact (add_comm _ _).trans k
  rw [ite_eq_right lt.ne,zero_add] at k
  subst l
  rw [zero_add]
  by_cases small : q < p+a
  · exact short_end_balance hp hb (.inl small) e
  have w := weights q
  rw [ite_eq_right lt.ne',ite_eq_right (by omega : q ≠ a),ite_eq_left rfl,zero_add,zero_add] at w
  by_cases eq : q=b
  · rw [ite_eq_left eq] at w
    exact short_end_balance hp hb (.inr w) e
  rwa [ite_eq_right eq,zero_add] at w

lemma endpoint_balance {p a b q : ℕ} {l c d r : K}
    (hp : 0<p) (ha : 0<a) (hb : 0<b) (hq : 0<q)
    (total : l+c+d+r = 0)
    (weights : ∀ k, (if k=p then l else 0) + (if k=a then c else 0) +
      (if k=b then d else 0) + (if k=q then r else 0) = 0)
    (e : pathEquation p a b q l c d r = 0) : l+r=0 := by
  rcases le_total p q with h|h
  · exact left_endpoint_balance hp ha hb hq h total weights e
  rw [add_comm]
  apply left_endpoint_balance hq hb ha hp h _ _ (by rw [reverse_equation,e])
  · linear_combination total
  intro k
  linear_combination weights k

end D7.Zero
end

-- Original module D7.ZeroPathDerivative
/-!
# Incidence coefficients at the four actual positions

After the common type factors are removed, the singleton, all-pair,
all-triple and full-set contributions vanish against the known
weight-class totals. The surviving polynomial is pathTerm.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

variable {K : Type} [Field K]

def hubTerm (g x y z w : K) := g*y*(1-x)*(1+g*w-z*(1-w))

def endTerm (g x y z w : K) :=
  g*x*(1+g*w+g*z*(1-w)) - g*x*y*(1+g*w-z*(1-w))

lemma hub_entry {s t : Trunk.Side} {p q : ℕ} (y a : K) (hs : widths s = {p})
    (ht : widths t = {q}) :
    centreW y a s t = hubTerm a (y^p) (y^degree s) (y^degree t) (y^q) := by
  simp only [centreW,chosen,plain,onWeight,offWeight,hs,ht,hubTerm,onFactor,offFactor,
    Multiset.map_singleton,Multiset.prod_singleton]
  ring

lemma end_formula (g x y z w : K) (fx : 1+g*x ≠ 0) (hx : 1-x ≠ 0) :
    ((1+g*x)*(1+g*w)+g*(y*(1-x)*(1+g*w)+(1+g*x)*(z*(1-w))-y*(1-x)*(z*(1-w)))) *
      (g*x/(1+g*x)) - hubTerm g x y z w * (g*x/(1+g*x) - (-x)/(1-x)) =
    endTerm g x y z w := by
  rw [hubTerm,endTerm]
  field_simp
  ring

lemma end_entry {s t : Trunk.Side} {p q : ℕ} (y a : K) (reg : RegularShares y a)
    (hs : widths s = {p}) (ht : widths t = {q}) :
    childW y a s t p = endTerm a (y^p) (y^degree s) (y^degree t) (y^q) := by
  have hp : 0 < p := widths_positive s p (by simp [hs])
  obtain ⟨fx,hx⟩ := reg p hp
  rw [childW,hub_entry y a hs ht]
  simp only [totalW,plain,chosen,onWeight,offWeight,hs,ht,Multiset.map_singleton,
    Multiset.prod_singleton,gap,psi,phi,offFactor,onFactor]
  exact end_formula a _ _ _ _ fx hx

lemma path_reduce (g x y z w l c d r : K)
    (h0 : l+c+d+r=0) (h1 : x*l+y*c+z*d+w*r=0)
    (h2 : x^2*l+y^2*c+z^2*d+w^2*r=0) (h3 : y*z*w*l+x*z*w*c+x*y*w*d+x*y*z*r=0)
    (h : endTerm g x y z w*l + hubTerm g x y z w*c + hubTerm g w z y x*d +
      endTerm g w z y x*r = 0) :
    g*(1+g)*pathTerm x y z w l c d r = 0 := by
  simp only [endTerm,hubTerm] at h
  unfold pathTerm
  linear_combination
    (-(g^2)*(x*y*z+x*y*w+x*z*w+y*z*w) + g*(1+g)*(x*y*z+y*z*w) - g*x*y*z*w)*h0 +
    (g+g^2*(x+y+z+w))*h1 - g^2*h2 + g^2*h3 - h

lemma reduce_weights {p a b q : ℕ} (g y l c d r : K)
    (agg : ∀ f : ℕ → K, f p*l+f a*c+f b*d+f q*r=0)
    (h : endTerm g (y^p) (y^a) (y^b) (y^q)*l +
      hubTerm g (y^p) (y^a) (y^b) (y^q)*c + hubTerm g (y^q) (y^b) (y^a) (y^p)*d +
      endTerm g (y^q) (y^b) (y^a) (y^p)*r = 0) :
    g*(1+g)*pathTerm (y^p) (y^a) (y^b) (y^q) l c d r = 0 := by
  refine path_reduce _ _ _ _ _ _ _ _ _ ?_ (agg (fun i => y^i)) (agg (fun i => (y^i)^2)) ?_ h
  · simpa using agg (fun _ => 1)
  have e := agg (fun i => y^(p+a+b+q-i))
  rw [show p+a+b+q-p=a+b+q by omega,show p+a+b+q-a=p+b+q by omega,
    show p+a+b+q-b=p+a+q by omega,Nat.add_sub_cancel] at e
  simpa only [pow_add] using e

lemma polynomial_path {p a b q : ℕ} {l c d r : LabelField}
    (h : formalA*(1+formalA) * pathTerm (formalY^p) (formalY^a) (formalY^b) (formalY^q)
      (constY l) (constY c) (constY d) (constY r) = 0) :
    pathEquation p a b q l c d r = 0 := by
  have g : formalA ≠ 0 := embedY_ne (tilt_ne formalZ_ne)
  have f : 1 + formalA ≠ 0 := by
    change 1+embedY LabelField (tiltPoly formalZ) ≠ 0
    rw [←map_one (embedY LabelField),←map_add]
    apply embedY_ne
    intro k
    have e := congrArg (Polynomial.eval formalZ) k
    simp [diagonal_tilt] at e
  have hz := (mul_eq_zero.mp h).resolve_left (mul_ne_zero g f)
  apply embedY_inj LabelField
  rw [map_zero]
  simpa only [pathEquation,map_add,map_mul,map_pow,pow_add,
    pathTerm,formalY,varY,constY] using hz

end D7.Zero
end

-- Original module D7.ZeroPathTotals
/-!
# Recovering the two end rows in aggregate

All four terminal sums are read as polynomials in Z. Equality of their
totals in each weight class is used twice: for the exact incidence
calculation and after extracting the largest coefficient of the path
equation over ℚ(Z).
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

structure PurePath (s t u v : Trunk.Side) (l r L R : Row) : Prop extends Pure.Aligned s t u v where
  lrow : zeroRows s = {l}
  rrow : zeroRows t = {r}
  Lrow : zeroRows u = {L}
  Rrow : zeroRows v = {R}
  left_size : l.card = L.card
  right_size : r.card = R.card

variable {s t u v : Trunk.Side} {l r L D : Row}

lemma pure_path (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : (zeroRows t).card = 1) : ∃ l r L D, PurePath s t u v l r L D := by
  obtain ⟨l,a⟩ := Multiset.card_eq_one.mp hs
  obtain ⟨r,b⟩ := Multiset.card_eq_one.mp ht
  obtain ⟨L,c⟩ := Multiset.card_eq_one.mp ((same_row_count m).1.symm.trans hs)
  obtain ⟨D,d⟩ := Multiset.card_eq_one.mp ((same_row_count m).2.symm.trans ht)
  have hl := m.leftW
  have hr := m.rightW
  rw [short_sizes a rfl,short_sizes c rfl,Multiset.singleton_inj] at hl
  rw [short_sizes b rfl,short_sizes d rfl,Multiset.singleton_inj] at hr
  exact ⟨l,r,L,D,m,a,b,c,d,hl,hr⟩

def drift {K : Type} [Field K] (z : K) (a b : Row) := labelSum z a - labelSum z b

lemma path_aggregate {K : Type} [Field K] (z : K) (m : PurePath s t u v l r L D)
    (f : ℕ → K) :
    f l.card * drift z l L + f (degree s) * drift z (direct s) (direct u) +
      f (degree t) * drift z (direct t) (direct v) + f r.card * drift z r D = 0 := by
  have e := pure_aggregate z m.toAligned f
  rw [weight_single z m.lrow,weight_single z m.rrow,weight_single z m.Lrow,
      weight_single z m.Rrow,← m.left_size,← m.right_size] at e
  unfold drift
  linear_combination e

lemma path_incidence {K : Type} [Field K] (y z a : K) (hy : y ≠ 0) (hy' : y ≠ 1)
    (reg : RegularShares y a) (relation : y+a=z*(1+a)) (m : PurePath s t u v l r L D) :
    endTerm a (y^l.card) (y^degree s) (y^degree t) (y^r.card)*drift z l L +
      hubTerm a (y^l.card) (y^degree s) (y^degree t) (y^r.card)*drift z (direct s) (direct u) +
      hubTerm a (y^r.card) (y^degree t) (y^degree s) (y^l.card)*drift z (direct t) (direct v) +
      endTerm a (y^r.card) (y^degree t) (y^degree s) (y^l.card)*drift z r D = 0 := by
  have e := Pure.to_zero m.toAligned
  have h := first_variation y z a m.toMatch e hy hy' relation reg
  have sl := short_sizes m.lrow rfl
  have sr := short_sizes m.rrow rfl
  obtain ⟨_,b,c⟩ := weights_align y a e
  rw [incidenceSum,incidenceSum,←b,←c,← child_weight_eq y a e,
    ← child_weight_eq y a (pure_reverse m.toAligned),
    pure_centre z y m.a.2,pure_centre z y m.b.2,pure_centre z y m.c.2,pure_centre z y m.d.2,
    weight_single z m.lrow,weight_single z m.rrow,weight_single z m.Lrow,weight_single z m.Rrow,
    ← m.left_size,← m.right_size,hub_entry y a sl sr,hub_entry y a sr sl,
    end_entry y a reg sl sr,end_entry y a reg sr sl] at h
  unfold drift
  linear_combination h

lemma drift_lift (a b : Row) : drift labelZ a b = constY (drift formalZ a b) := by
  rw [drift,drift,label_lift,label_lift]
  simp [constY]

lemma path_balance (m : PurePath s t u v l r L D) :
    pathEquation l.card (degree s) (degree t) r.card
      (drift formalZ l L) (drift formalZ (direct s) (direct u))
      (drift formalZ (direct t) (direct v)) (drift formalZ r D) = 0 := by
  have h := path_incidence formalY labelZ formalA (varY_ne _) (varY_ne_one _)
    (formal_shares formalZ) (tilt_condition formalZ_ne) m
  have e := reduce_weights formalA formalY _ _ _ _ (path_aggregate labelZ m) h
  simp only [drift_lift] at e
  exact polynomial_path e

theorem path_totals (m : PurePath s t u v l r L D) :
    l+r=L+D ∧ direct s + direct t = direct u + direct v := by
  have hp : 0 < l.card := zero_row_positive (s:=s) (by rw [m.lrow];simp)
  have hq : 0 < r.card := zero_row_positive (s:=t) (by rw [m.rrow];simp)
  have ha : 0 < degree s := centre_positive m.toMatch.left
  have hb : 0 < degree t := centre_positive m.toMatch.right
  have h := path_aggregate formalZ m (fun _ => 1)
  simp only [one_mul] at h
  have k := endpoint_balance hp ha hb hq h (fun i => by
    simpa only [ite_mul,one_mul,zero_mul] using path_aggregate formalZ m
      (fun j => if i=j then 1 else 0)) (path_balance m)
  unfold drift at k h
  constructor
  · apply label_injective
    rw [label_sum_add,label_sum_add]
    linear_combination k
  apply label_injective
  rw [label_sum_add,label_sum_add]
  linear_combination h - k

end D7.Zero
end

-- Original module D7.ZeroPathProducts
/-!
# Two products suffice for the two end rows

The direct-terminal sum determines the product of the two padded
centre records: their missing constants are already zero. Cancelling
that product reveals the product of the two deleted-constant end
records. Along with the product of the full end records it determines
the unordered pair, with no equal-size hypothesis.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk
open D7.RowRec (monicRow monicRow_monic monicRow_add monicRow_injective N)

lemma positive_constant {c : Row} (h : Positive c) : (monicRow c).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero,RowRec.monicRow,eval_multiset_prod]
  apply Multiset.prod_ne_zero
  intro hz
  obtain ⟨f,hf,he⟩ := Multiset.mem_map.mp hz
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hf
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hu
  have hn : (i:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (h i hi).ne'
  simp [RowRec.reciprocal,hn] at he

lemma scaled_monic {p q : R} {a b : ℚ} (hp : p.Monic) (hq : q.Monic) (ha : a≠0)
    (h : C a * p = C b * q) : p = q := by
  have k := congrArg leadingCoeff h
  rw [leadingCoeff_mul,leadingCoeff_mul,hp.leadingCoeff,hq.leadingCoeff,mul_one,mul_one,
    leadingCoeff_C,leadingCoeff_C] at k
  rw [← k] at h
  exact mul_left_cancel₀ (C_ne_zero.mpr ha) h

lemma two_product_pair {p q r s : R} (hp : p.Monic) (hq : q.Monic)
    (hr : r.Monic) (hs : s.Monic) (ha : p.coeff 0 ≠ 0) (hb : q.coeff 0 ≠ 0)
    (full : p*q = r*s)
    (trim : (p-C (p.coeff 0))*(q-C (q.coeff 0)) = (r-C (r.coeff 0))*(s-C (s.coeff 0))) :
    (p=r ∧ q=s) ∨ (p=s ∧ q=r) := by
  have k := congrArg (fun f : R => C (f.coeff 0) : R → R) full
  simp only [zero_product_coeff,map_mul] at k
  have sum : C (q.coeff 0)*p + C (p.coeff 0)*q = C (s.coeff 0)*r + C (r.coeff 0)*s := by
    linear_combination full - trim + k
  have prod : C (q.coeff 0)*p * (C (p.coeff 0)*q) =
      C (s.coeff 0)*r * (C (r.coeff 0)*s) := by
    linear_combination (p*q)*k + C (r.coeff 0)*C (s.coeff 0)*full
  rcases D7.Edges.pair_eq sum prod with ⟨l,t⟩|⟨l,t⟩
  · exact .inl ⟨scaled_monic hp hr hb l,scaled_monic hq hs ha t⟩
  exact .inr ⟨scaled_monic hp hs hb l,scaled_monic hq hr ha t⟩

variable {s t u v : Trunk.Side} {l r L D : Row}

lemma central_record (s : Trunk.Side) (hs : Alive s) :
    N (State.centralRow s) = monicRow (State.centralRow s) := by
  have hz : 0 ∈ State.centralRow s := Multiset.mem_add.mpr
    (.inl (Multiset.mem_replicate.mpr ⟨mt Multiset.card_eq_zero.mp hs,rfl⟩))
  have e : eval 0 (monicRow (State.centralRow s)) = 0 := by
    simpa [RowRec.reciprocal] using RowRec.row_root hz
  rw [N, coeff_zero_eq_eval_zero, e, map_zero,sub_zero]

lemma centre_records_product (m : PurePath s t u v l r L D) :
    N (State.centralRow s) * N (State.centralRow t) =
    N (State.centralRow u) * N (State.centralRow v) := by
  rw [central_record s m.toMatch.left,central_record t m.toMatch.right,
    central_record u m.toMatch.left',central_record v m.toMatch.right',← monicRow_add,← monicRow_add]
  apply congrArg monicRow
  rw [State.centralRow,State.centralRow,State.centralRow,State.centralRow,
    Pure.side_count m.a m.c m.leftW,Pure.side_count m.b m.d m.rightW, add_add_add_comm,add_add_add_comm (b:=direct u),(path_totals m).2]

lemma end_records_product (m : PurePath s t u v l r L D) : N l * N r = N L * N D := by
  have e := congrArg Multiset.prod (State.monic_rows m.toMatch)
  rw [Pure.split_full m.a m.b,Pure.split_full m.c m.d,Pure.joint,Pure.joint,
    m.lrow,m.rrow,m.Lrow,m.Rrow] at e
  simp only [Multiset.map_add,Multiset.prod_add,Multiset.map_singleton,Multiset.prod_singleton] at e
  rw [← centre_records_product m,central_record s m.toMatch.left,central_record t m.toMatch.right] at e
  exact mul_left_cancel₀ (mul_ne_zero (monicRow_monic _).ne_zero (monicRow_monic _).ne_zero) e

lemma end_positive {c : Row} (e : zeroRows s = {c}) : Positive c := by
  have h : c ∈ zeroRows s := by rw [e];simp
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp h
  exact row_pos b

theorem pure_end_rows (m : PurePath s t u v l r L D) :
    (l=L ∧ r=D) ∨ (l=D ∧ r=L) := by
  have e := congrArg monicRow (path_totals m).1
  rw [monicRow_add,monicRow_add] at e
  simpa only [monicRow_injective.eq_iff] using
    two_product_pair (monicRow_monic _) (monicRow_monic _) (monicRow_monic _) (monicRow_monic _)
      (positive_constant (end_positive m.lrow)) (positive_constant (end_positive m.rrow)) e
      (end_records_product m)

theorem short_short (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1)
    (ht : (zeroRows t).card = 1) : allChildren s t = allChildren u v := by
  obtain ⟨l,r,L,D,w⟩ := pure_path m hs ht
  apply Pure.apply_joint m
  rw [Pure.joint,Pure.joint,w.lrow,w.rrow,w.Lrow,w.Rrow]
  rcases pure_end_rows w with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  rw [a,b,add_comm]

end D7.Zero
end

-- Original module D7.ZeroPureShort
/-!
# The pure double star with a short side

If either side has a single zero child no visibility hypothesis on a
centre is needed. Consequently the previous admissible graph families
also no longer require separate assumptions about the centre records.
-/

noncomputable section
open SimpleGraph
namespace D7.Zero
open D7.Trunk

variable {s t u v : Trunk.Side}

def ShortSide (s t : Trunk.Side) :=
  (zeroRows s).card = 1 ∨ (zeroRows t).card = 1

lemma pure_side_pos {w : Trunk.Side} (h : Pure.Bare w) (live : Alive w) :
    0 < (zeroRows w).card := by
  rw [←child_count_pure h.2]
  exact Multiset.card_pos.mpr live

lemma short_left (m : Pure.Aligned s t u v) (hs : (zeroRows s).card = 1) :
    allChildren s t = allChildren u v := by
  have ht := pure_side_pos m.b m.toMatch.right
  by_cases h : (zeroRows t).card = 1
  · exact short_short m hs h
  exact short_long m hs (by omega)

theorem pure_short_aligned (m : Pure.Aligned s t u v) (h : ShortSide s t) :
    allChildren s t = allChildren u v := by
  rcases h with h|h
  · exact short_left m h
  exact (add_comm _ _).trans ((short_left (Pure.reverse m) h).trans (add_comm _ _))

theorem pure_short (m : Trunk.Match s t u v) (n : nu s t = 2) (hp : positive s + positive t = 0)
    (h : ShortSide s t) : allChildren s t = allChildren u v := by
  rcases Pure.align m n hp with e|e
  · exact pure_short_aligned e h
  exact (pure_short_aligned e h).trans (add_comm _ _)

theorem pure_larger (m : Trunk.Match s t u v) (n : nu s t = 2)
    (hp : positive s + positive t = 0) (h : Pure.Admissible s t ∨ ShortSide s t) :
    allChildren s t = allChildren u v := by
  by_cases sh : ShortSide s t
  · exact pure_short m n hp sh
  have k := h.resolve_right sh
  obtain ⟨a,b⟩ : positive s = 0 ∧ positive t = 0 := by simpa using hp
  obtain ⟨sa,tb,_⟩ := (nu_two s t).mp n
  have l := pure_side_pos (w:=s) ⟨sa,a⟩ m.left
  have r := pure_side_pos (w:=t) ⟨tb,b⟩ m.right
  unfold ShortSide at sh
  have aa : Pure.Marked s := .inl (by rw [child_count_pure a];omega)
  have bb : Pure.Marked t := .inl (by rw [child_count_pure b];omega)
  exact Pure.extended_match m ⟨n,hp,aa,bb,k⟩

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

theorem pure_short_graph (hg : G.IsTree) (hh : H.IsTree) (hd : G.diam=7)
    (e : OrdinaryCSFEq G H)
    (h : ∃ p : Geometry.Presentation G 2, nu p.s p.t=2 ∧ positive p.s+positive p.t=0 ∧
      (Pure.Admissible p.s p.t ∨ ShortSide p.s p.t)) :
    Nonempty (G ≃g H) := by
  obtain ⟨p,n,hp,k⟩ := h
  obtain ⟨q⟩ := (Geometry.diameter_seven hh ((Distance.diameter hg hh e).symm.trans hd)).2
  rw [graph_criterion hg hh hd e,childPool_eq p,childPool_eq q]
  exact pure_larger (observations hg hh hd e p q) n hp k

end D7.Zero
end
