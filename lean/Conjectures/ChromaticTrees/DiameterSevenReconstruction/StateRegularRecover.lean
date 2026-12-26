import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StateArcFresh

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.StateArcSeparate
/-!
# Independence and unequal centre shares

For independent parameters a normalized row equality forces equality
of two monic polynomials. Equality of the exchanged centre shares
would identify a full-degree polynomial with a difference of monic
polynomials of the same degree.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K L : Type} [Field K] [Field L] {x : Arc K} {y : Arc L} {c : Row}
  {p : Tag} {s t u w : Side} (f : Fresh K y)

lemma Fresh.distinct [CharZero K] (hx : x.Generic) (a : x.hit c) (b : y.hit c)
    (hc : validRow c) (d : Row) (n : ℕ)
    (h : (f.lift x).A d * y.b^n = y.A d * (f.lift x).b^n) :
    d.card = n ∧ d.card • c = c.card • d := by
  have q : C (x.A d ^ c.card) * axes K (n • c) =
      axes K (c.card • d) * C (x.A c ^ n) := by
    apply f.inj
    rw [D7.HomRules.map_mul,D7.HomRules.map_mul,f.constant,f.constant,f.read,f.read,
      Arc.row_pow,Arc.row_pow,show y.A c = _ from b,show x.A c = _ from a,
      D7.HomRules.map_pow,D7.HomRules.map_pow,←f.lift_A,D7.HomRules.map_pow,←pow_mul,
      ←pow_mul,mul_comm c.card n,pow_mul,pow_mul,←mul_pow,←mul_pow]
    exact congrArg (fun z => z^c.card) h
  have hr := congrArg Polynomial.leadingCoeff q
  simp only [leadingCoeff_mul,leadingCoeff_C,(axes_monic _ _).leadingCoeff,
    one_mul,mul_one] at hr
  rw [hr,mul_comm (axes K _)] at q
  have e := axes_inj K (mul_left_cancel₀ (C_ne_zero.mpr
    (pow_ne_zero n (x.A_nonzero hx.away _))) q)
  have m := congrArg Multiset.card e
  rw [Multiset.card_nsmul,Multiset.card_nsmul,mul_comm n] at m
  have hn := Nat.eq_of_mul_eq_mul_left hc.1 m
  exact ⟨hn.symm,by rw [hn] at e; exact e⟩

lemma Fresh.cross [CharZero K] (hx : x.Generic) (a : x.hit c) (b : y.hit c)
    (hc : validRow c) : Cross (f.lift x) y c :=
  ⟨hc,f.lift_generic hx,f.generic,f.lift_hit a,b,f.distinct hx a b hc⟩

def leafColumn (s : Side) := (positive s).map Prod.fst

lemma push_zero (y : Arc K) (s : Side) : y.push 0 s = y.A (leafColumn s) := by
  simp [Arc.push,Arc.A,leafColumn,Multiset.map_map]

lemma monic_gap (K : Type) [Field K] {c d : Row} (e : c.card = d.card)
    (hn : axes K c-axes K d ≠ 0) : (axes K c-axes K d).natDegree < c.card := by
  have g : (axes K c).degree = (axes K d).degree := by
    rw [degree_eq_natDegree (axes_monic _ _).ne_zero,
      degree_eq_natDegree (axes_monic _ _).ne_zero,axes_degree,axes_degree,e]
  have h := natDegree_lt_natDegree hn (degree_sub_lt_left g (axes_monic _ _).ne_zero
    ((axes_monic _ _).leadingCoeff.trans (axes_monic _ _).leadingCoeff.symm))
  rwa [axes_degree] at h

lemma Fresh.lower (a : K) (ha : a ≠ 0) (b : y.hit c) (hc : validRow c)
    (v : (positive s).card = (positive u).card)
    (e : y.A (leafColumn s)-y.A (leafColumn u) = f.up a * y.cost s)
    (ne : y.A (leafColumn s)-y.A (leafColumn u) ≠ 0) : False := by
  let P := axes K (leafColumn s)-axes K (leafColumn u)
  have t : f.poly P = y.A (leafColumn s)-y.A (leafColumn u) := by
    unfold P
    rw [D7.HomRules.map_sub,f.read,f.read]
  have hp : P ≠ 0 := fun h => ne (by rw [←t,h,map_zero])
  have hn := monic_gap K (by simpa only [leafColumn,Multiset.card_map] using v) hp
  change P.natDegree < (leafColumn s).card at hn
  rw [show (leafColumn s).card = (positive s).card from Multiset.card_map _ _] at hn
  have hg : y.A (direct s) ≠ 0 := by
    rw [←f.read]
    exact fun h => (axes_monic K _).ne_zero (f.inj (h.trans (map_zero _).symm))
  have k : (P * axes K (direct s))^c.card = C (a^c.card) * axes K (effective s • c) := by
    apply f.inj
    rw [D7.HomRules.map_pow,D7.HomRules.map_mul,t,e,f.read,D7.HomRules.map_mul,f.constant,f.read,
      Arc.row_pow,show y.A c = _ from b,D7.HomRules.map_pow,Arc.cost,mul_assoc,
      div_mul_cancel₀ _ hg,mul_pow,←pow_mul,←pow_mul,mul_comm (effective s)]
  have i := congrArg Polynomial.natDegree k
  rw [natDegree_pow,natDegree_mul hp (axes_monic _ _).ne_zero,axes_degree,
    natDegree_C_mul (pow_ne_zero _ ha),axes_degree,Multiset.card_nsmul,mul_comm (effective s)] at i
  have m := Nat.eq_of_mul_eq_mul_left hc.1 i
  unfold effective at m
  omega

lemma normal_gaps {a b A B : L} (ha : a ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (h : a/A=b/B) : A-B = ((a-b)/a)*A := by
  field_simp at h ⊢
  linear_combination -h

lemma Fresh.unequal [CharZero L] (m : Split p s t u w) (hx : x.Generic)
    (a : x.hit p.2) (k : Cross (f.lift x) y p.2) :
    transferCost (f.lift x) y s ≠ transferCost (f.lift x) y u := by
  intro e
  let b := (x.cost s-x.cost u)/x.cost s
  have h : x.cost s ≠ 0 := hx.cost m.change.valid a _
  have hb : b ≠ 0 := by
    have i : (f.lift x).cost s ≠ (f.lift x).cost u := m.cost_ne k.first k.left
    rw [f.lift_cost,f.lift_cost] at i
    exact div_ne_zero (sub_ne_zero.mpr (fun he => i (congrArg f.up he))) h
  have eq := m.diff k.other k.right 0
  rw [push_zero,push_zero] at eq
  apply f.lower b hb k.right k.valid m.card.1
  · unfold b
    rw [eq,map_div₀,D7.HomRules.map_sub,←f.lift_cost,←f.lift_cost]
    exact normal_gaps (k.cost_left s) (k.cost_right s) (k.cost_right u) e
  rw [eq]
  exact sub_ne_zero.mpr (m.cost_ne k.other k.right)

end D7.State
end

-- Original module D7.StateArcConstant
/-!
# Constancy at independent parameters

The transfer equation and the two separate moving-root equations
force the corrected factor to have identical values at independent
parameters. Its variation from z = 0 to z = 1 is therefore constant.
The next coefficient is the sum of all positive row sizes on the
side, so the side can have only one positive child.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K L : Type} [Field K] [Field L] {x : Arc K} {y : Arc L} {c : Row}
  {p : Tag} {s t u w : Side}

lemma force_constant {a b u v u' v' g h : K} (ab : a ≠ b)
    (ea : u-a*g=u'-b*h) (eb : v-g=v'-h)
    (e : (u-a*v)*(1-b)=(u'-b*v')*(1-a)) : u-a*g=v-g := by
  apply sub_eq_zero.mp
  apply (mul_left_cancel₀ (sub_ne_zero.mpr ab))
  rw [mul_zero]
  linear_combination e - (1-a)*ea + (1-a)*b*eb

lemma Cross.constant [CharZero K] {y : Arc K} (k : Cross x y p.2)
    (m : Split p s t u w) (e : transferCost x y s ≠ transferCost x y u) (z : K) :
    x.push z s-x.cost s = y.push z s-y.cost s := by
  have eg (v : Side) : transferCost x y v * y.cost v = x.cost v :=
    div_mul_cancel₀ _ (k.cost_right _)
  have a := m.raw k.first k.left z
  rw [←eg s,←eg u] at a
  have h := m.cross z k
  have i : transferCost x y t = transferCost x y u := by
    rw [transferCost,transferCost,m.exchange.2.cost x,m.exchange.2.cost y]
  have j : transferCost x y w = transferCost x y s := by
    rw [transferCost,transferCost,m.exchange.1.cost x,m.exchange.1.cost y]
  rw [i,j] at h
  rw [←eg s]
  exact force_constant e a (m.raw k.other k.right z) h

def combo (s : Side) := (positive s).map fun j => j.2.card + j.1

lemma push_one (x : Arc K) (s : Side) : x.push 1 s = x.A (combo s) := by
  simp [Arc.push,Arc.A,combo,Multiset.map_map,sub_add_eq_sub_sub]

lemma combo_larger (h : positive s ≠ 0) : (leafColumn s).sum < (combo s).sum := by
  obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero h
  have k : 0 < ((positive s).map fun j => j.2.card).sum :=
    (positive_size hp).trans_le (Multiset.le_sum_of_mem
      (show p.2.card ∈ (positive s).map (fun j => j.2.card) from
        Multiset.mem_map.mpr ⟨p,hp,rfl⟩))
  rw [combo,Multiset.sum_map_add,leafColumn]
  exact Nat.lt_add_of_pos_left k

lemma axes_second (K : Type) [Field K] {c : Row} (hc : 0 < c.card) :
    (axes K c).coeff (c.card-1) = -(c.sum:K) := by
  have h := multiset_prod_X_sub_C_coeff_card_pred (c.map (Nat.cast : ℕ → K))
    (by rw [Multiset.card_map]; exact hc)
  rw [Multiset.card_map,←Nat.cast_multiset_sum] at h
  exact h

lemma combo_constant [CharZero K] (h : positive s ≠ 0) (a : K)
    (e : axes K (leafColumn s)-axes K (combo s) = C a) :
    (positive s).card = 1 := by
  have g := Multiset.card_pos.mpr h
  by_contra ne
  have hl : (leafColumn s).card = (positive s).card := Multiset.card_map _ _
  have hc : (combo s).card = (positive s).card := Multiset.card_map _ _
  have l := axes_second K (hl.symm ▸ g : 0 < (leafColumn s).card)
  have k := axes_second K (hc.symm ▸ g : 0 < (combo s).card)
  rw [hl] at l
  rw [hc] at k
  have t := congrArg (fun p : K[X] => p.coeff ((positive s).card-1)) e
  rw [coeff_sub,l,k,coeff_C,ite_eq_right (by omega)] at t
  have u := neg_injective (sub_eq_zero.mp t)
  exact (combo_larger h).ne (Nat.cast_injective (R:=K) u)

variable (f : Fresh K y)

lemma Fresh.constancy [CharZero L] (m : Split p s t u w) (hx : x.Generic)
    (a : x.hit p.2) (k : Cross (f.lift x) y p.2) (z : K) :
    f.up (x.push z s-x.cost s) = y.push (f.up z) s-y.cost s := by
  rw [D7.HomRules.map_sub,←f.lift_cost,←f.lift_push]
  exact k.constant m (f.unequal m hx a k) _

lemma Fresh.only_one [CharZero K] [CharZero L] (m : Split p s t u w) (hx : x.Generic)
    (a : x.hit p.2) (k : Cross (f.lift x) y p.2) :
    (positive s).card = 1 := by
  apply combo_constant m.hs (x.push 0 s-x.push 1 s)
  apply f.inj
  rw [D7.HomRules.map_sub,f.read,f.read,f.constant,←push_zero,←push_one]
  have i := f.constancy m hx a k 0
  have j := f.constancy m hx a k 1
  rw [D7.HomRules.map_sub,map_zero] at i
  rw [D7.HomRules.map_sub,map_one] at j
  rw [D7.HomRules.map_sub]
  linear_combination j-i

theorem Split.singleton (m : Split p s t u w) : (positive s).card = 1 := by
  obtain ⟨x,h,a⟩ := moving_root m.change.valid
  obtain ⟨y,⟨f⟩,b⟩ := fresh_root MovingField m.change.valid
  exact f.only_one m h a (f.cross h a b m.change.valid)

end D7.State
end

-- Original module D7.StateArcMissing
/-!
# The missing label at a singleton centre

When one positive child fills a side, constancy forces its centre
share to be a monic linear polynomial. Its unique root must be a
terminal label. Thus the normalized row at that child, multiplied by
the centre's effective degree, differs from the direct terminal row
by exactly one label.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {K L : Type} [Field K] [Field L] {x : Arc K} {y : Arc L}
  {p : Tag} {s t u w : Side} (f : Fresh K y)

lemma Fresh.linear [CharZero L] (m : Split p s t u w) (hx : x.Generic)
    (a : x.hit p.2) (k : Cross (f.lift x) y p.2) :
    f.up (x.a-x.cost s) = y.a-y.cost s := by
  have h := f.constancy m hx a k 0
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp m.singleton
  simp only [map_zero,push_zero,leafColumn,hj,Multiset.map_singleton,Arc.A,
    Multiset.map_singleton,Multiset.prod_singleton,D7.HomRules.map_sub,D7.HomRules.map_natCast] at h
  rw [D7.HomRules.map_sub]
  linear_combination h

lemma Fresh.linear_form [CharZero L] (m : Split p s t u w) (hx : x.Generic)
    (a : x.hit p.2) (k : Cross (f.lift x) y p.2) :
    rootForm (p.2.card • ((x.a-x.cost s) ::ₘ ((direct s).map (Nat.cast : ℕ → K)))) =
      axes K (effective s • p.2) := by
  rw [rootForm_mul,rootForm_cons,←axes,axes_nsmul]
  apply f.inj
  have hn := y.A_nonzero k.other.away (direct s)
  rw [D7.HomRules.map_pow,D7.HomRules.map_mul,D7.HomRules.map_sub,f.axis,f.constant,
    f.linear m hx a k,sub_sub_cancel,f.read,D7.HomRules.map_pow,f.read,
    show y.A p.2 = y.b ^ p.2.card from k.right,Arc.cost,div_mul_cancel₀ _ hn,
    ←pow_mul,←pow_mul,mul_comm]

def Missing (c : Row) (s : Side) (i : ℕ) :=
  c.card • (i ::ₘ direct s) = effective s • c

lemma Fresh.missing [CharZero K] [CharZero L] (m : Split p s t u w) (hx : x.Generic)
    (a : x.hit p.2) (k : Cross (f.lift x) y p.2) :
    ∃ i : ℕ, x.a-x.cost s = i ∧ Missing p.2 s i := by
  have h := rootForm_inj (f.linear_form m hx a k)
  have hm : x.a-x.cost s ∈ (effective s • p.2).map (Nat.cast : ℕ → K) := by
    rw [←h]
    exact Multiset.mem_nsmul.mpr ⟨m.change.valid.1.ne',Multiset.mem_cons_self _ _⟩
  obtain ⟨i,_,he⟩ := Multiset.mem_map.mp hm
  refine ⟨i,he.symm,Multiset.map_injective (Nat.cast_injective (R:=K)) ?_⟩
  rw [Multiset.map_nsmul,Multiset.map_cons,he]
  exact h

lemma Missing.same_head {c : Row} {i : ℕ} (h : Missing c s i) (e : SameHead t s) :
    Missing c t i := by
  unfold Missing
  rw [e.1,e.2]
  exact h

theorem Split.indices (m : Split p s t u w) :
    ∃ i j : ℕ, Missing p.2 s i ∧ Missing p.2 t j ∧ i ≠ j := by
  obtain ⟨x,h,a⟩ := moving_root m.change.valid
  obtain ⟨y,⟨g⟩,b⟩ := fresh_root MovingField m.change.valid
  have k := g.cross h a b m.change.valid
  obtain ⟨i,hi,ei⟩ := g.missing m h a k
  obtain ⟨j,hj,ej⟩ := g.missing m.inverse h a k
  refine ⟨i,j,ei,ej.same_head m.exchange.2,?_⟩
  intro e
  rw [e] at hi
  exact m.cost_ne h a (sub_right_injective (hi.trans hj.symm))

end D7.State
end

-- Original module D7.StateArcActive
/-!
# Positive children on both sides: recovered centre types

If two changed rows of equal width differ, one must fill each side.
The missing-label equations then give opposite inequalities at a
single terminal label. This proves uniqueness whenever both centre
types have already been recovered.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {p q : Tag} {c d : Row} {i j l : ℕ} {s t u w : Side}

lemma Missing.count (h : Missing c s j) (i : ℕ) :
    c.card * ((if i=j then 1 else 0) + (direct s).count i) =
      effective s * c.count i := by
  have e := congrArg (Multiset.count i) h
  rw [Multiset.count_nsmul,Multiset.count_nsmul,Multiset.count_cons] at e
  simpa only [eq_comm,add_comm] using e

lemma Missing.more (h : Missing c s i) (k : Missing d s l)
    (n : c.card=d.card) (e : c ≠ d) (hc : 0 < c.card) (hs : 0 < effective s) :
    d.count i < c.count i := by
  have hi : i ≠ l := by
    rintro rfl
    apply e
    apply row_cancel hs
    rw [←h,←k,n]
  apply Nat.lt_of_mul_lt_mul_left (a:=effective s)
  rw [←h.count,←k.count,←n,ite_eq_left rfl,ite_eq_right hi]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hc

lemma Missing.less (h : Missing c t j) (k : Missing d t l)
    (n : c.card=d.card) (e : i ≠ j) (ht : 0 < effective t) :
    c.count i ≤ d.count i := by
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [←h.count,←k.count,n,ite_eq_right e]
  exact Nat.mul_le_mul_left _ (by split <;> omega)

lemma Split.conflict (a : Split p s t u w) (b : Split q t s w u)
    (n : p.2.card=q.2.card) (e : p.2 ≠ q.2) : False := by
  obtain ⟨i,j,h,k,he⟩ := a.indices
  obtain ⟨l,v,h',k',_⟩ := b.indices
  exact (h.more k' n e a.change.valid.1 a.win.es).not_ge (k.less h' n he a.win.et)

lemma Window.orient (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (a : Changes s t u w p) (b : Changes s t u w q)
    (n : p.2.card=q.2.card) (e : p.2 ≠ q.2) :
    (Avoids p.2 t ∧ Avoids q.2 s) ∨ (Avoids p.2 s ∧ Avoids q.2 t) := by
  rcases m.covers a with h|h <;> rcases m.covers b with k|k
  · exact (e (h.unique k hs n)).elim
  · exact .inl ⟨k.avoids n.symm e.symm,h.avoids n e⟩
  · exact .inr ⟨k.avoids n.symm e.symm,h.avoids n e⟩
  exact (e (h.unique k ht n)).elim

lemma Window.no_pair_aux (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (a : Changes s t u w p) (b : Changes s t u w q)
    (n : p.2.card=q.2.card) (e : p.2 ≠ q.2)
    (f : Avoids p.2 t ∧ Avoids q.2 s) : False := by
  obtain ⟨hu,hw⟩ := m.active hs ht
  rcases m.inverse.orient hu hw a.symm b.symm n e with g|g
  · exact Split.conflict ⟨m,a,hs,ht,f.1,g.1⟩ ⟨m.turn,b.turn,ht,hs,f.2,g.2⟩ n e
  have a' : Changes s t w u p := by unfold Changes at *; rwa [add_comm (positive w)]
  have b' : Changes s t w u q := by unfold Changes at *; rwa [add_comm (positive w)]
  exact Split.conflict ⟨m.swap,a',hs,ht,f.1,g.1⟩
    ⟨m.swap.turn,b'.turn,ht,hs,f.2,g.2⟩ n e

theorem Window.same_row (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (a : Changes s t u w p) (b : Changes s t u w q)
    (n : p.2.card=q.2.card) : p.2=q.2 := by
  by_contra e
  rcases m.orient hs ht a b n e with f|f
  · exact m.no_pair_aux hs ht a b n e f
  exact m.turn.no_pair_aux ht hs a.turn b.turn n e f

theorem Window.known (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (c : centres s t = centres u w) : allChildren s t = allChildren u w := by
  by_contra h
  obtain ⟨p,hp⟩ := m.changed h
  obtain ⟨q,hq,n,k⟩ := changes_in_fibre hp (m.compare.positive_types c)
  exact k (m.same_row hs ht hp hq n)

theorem active_balanced (m : Match s t u w) (h : bothLit s t)
    (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (e : zeroRows s=0 ↔ zeroRows t=0) :
    allChildren s t = allChildren u w := by
  apply Window.known ⟨m,h,active_rate hs,active_rate ht⟩ hs ht
  by_cases a : zeroRows s=0
  · exact free_centres m ⟨h.1,a⟩ ⟨h.2,e.mp a⟩
  exact affected_centres m h a (mt e.mpr a)

end D7.State
end

-- Original module D7.StateTraceCore
/-!
# A polynomial comparison over arbitrary coefficient rings

The perturbation used to remove the original leaves has a monic
common factor. Its regularity holds even with nilpotent coefficients.
We use a dual coefficient to vary the two terminal parameters while
keeping the deformation variable polynomial.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable {s t u w : Side}

theorem core_comm (m : Match s t u w) {R : Type} [CommRing R]
    (x v y z g : R) (he : y*(1+v)+g = z*(1+x+g)) :
    scaledCore (n:=2) x v y z g s t = scaledCore (n:=2) x v y z g u w := by
  have e := fiber_identity x v y z g m.cuts he
  rw [leaves_eq (n:=2) (deep_nonzero m.left).1 (deep_nonzero m.right).1
    (deep_nonzero m.left').1 (deep_nonzero m.right').1 m.cuts] at e
  have hn : (C (1+x+g) + X).Monic := by rw [add_comm]; exact monic_X_add_C _
  have k := (mul_cancel_left_mem_nonZeroDivisors (hn.pow _).mem_nonZeroDivisors).mp e
  exact ((fiber_zero (n:=2) x v y z g (s:=s) (t:=t)).symm.trans
    (congrArg (eval 0) k)).trans (fiber_zero (n:=2) x v y z g u w)

abbrev TracePoly := Polynomial Jet
def needle (a : Jet) : TracePoly := C a * X - 1

def needleTerm (a : Jet) : ℕ → TracePoly
  | 0 => C a
  | i+1 => needleTerm a i * (1+X)-1

def needleRow (a : Jet) (c : Row) := (c.map (needleTerm a)).prod
def needleGas (a b : Jet) := C (2*b)-C a*(1+X)

variable (a b : Jet)

lemma needle_rule :
    2*(1+needle b)+needleGas a b = (1+X)*(1+needle a+needleGas a b) := by
  simp only [needleGas,needle,map_mul,map_ofNat]
  ring

lemma needle_term (i : ℕ) : 1+needle a*(1+X)^i = X*needleTerm a i := by
  induction i with
  | zero => simp [needle,needleTerm]
  | succ i ih =>
    rw [pow_succ,needleTerm]
    linear_combination (1+X)*ih

lemma needle_row (c : Row) :
    terminalProd (needle a) (1+X) c = X^c.card*needleRow a c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,needleRow]
  | cons i c ih =>
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,
      needle_term,ih,Multiset.card_cons,pow_succ]
    simp only [needleRow,Multiset.map_cons,Multiset.prod_cons]
    ring

def testLit (w : Jet) (j : Tag) :=
  needleRow a j.2 + needle w * 2^j.2.card * (1+X)^j.1 * needleRow b j.2

def testDark (k : TracePoly) (w : Jet) (c : Row) :=
  darkTerm (needle a) (needle b) 2 (1+X) (needleGas a b) k (needle w) c

def testOrdinary (k : TracePoly) (w : Jet) (s : Side) :=
  needleRow w (direct s) * ((positive s).map (testLit a b w)).prod *
    ((zeroRows s).map (testDark a b k w)).prod

def testLow (s : Side) := testOrdinary a b 1 a s
def testHigh (s : Side) :=
  2^effective s * (1+X)^Trunk.leaves s * testOrdinary a b 2 b s
def testSum (w : Jet) (s : Side) := testLow a b s + needle w * testHigh a b s

def testTotal (s t : Side) :=
  testLow a b s * testSum a b a t + needle a * testHigh a b s * testSum a b b t

lemma test_lit_reduce (w : Jet) (j : Tag) :
    litTerm (needle a) (needle b) 2 (1+X) (needle w) j = X^j.2.card * testLit a b w j := by
  rw [litTerm,needle_row,needle_row,testLit]
  ring

lemma test_reduce (k : TracePoly) (w : Jet) (s : Side) :
    ordinaryTerm (needle a) (needle b) 2 (1+X) (needleGas a b) k (needle w) s =
      X^litCount s * testOrdinary a b k w s := by
  rw [ordinaryTerm,needle_row,funext (test_lit_reduce a b w),Multiset.prod_map_mul,
    product_powers (positive s) (X : TracePoly) (fun j => j.2.card),testOrdinary,litCount,pow_add]
  unfold testDark
  ring

lemma test_tree (h : bothLit s t) :
    scaledCore (n:=2) (needle a) (needle b) 2 (1+X) (needleGas a b) s t =
      X^(litCount s+litCount t) * (C (2:Jet) * testTotal a b s t) := by
  rw [positive_centres _ _ _ _ _ h.1 h.2,twoJoin,testTotal,testSum,testSum,
    testLow,testLow,testHigh,testHigh,pow_add,map_ofNat]
  simp only [leftState,rightState,test_reduce]
  ring

theorem test_eq (m : Match s t u w) (h : bothLit s t) :
    testTotal a b s t = testTotal a b u w := by
  have eq := core_comm (R:=TracePoly) m (needle a) (needle b) 2 (1+X) (needleGas a b) (needle_rule a b)
  rw [test_tree a b h,test_tree a b ((recognize m).mp h),lit_count_eq m h] at eq
  have hn : IsUnit (2:Jet) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr <|
    isUnit_iff_ne_zero.mpr (show (2:ℚ) ≠ 0 by norm_num)
  exact (hn.map C).mul_left_cancel
    ((mul_cancel_left_mem_nonZeroDivisors (monic_X_pow _).mem_nonZeroDivisors).mp eq)

end D7.State
end

-- Original module D7.StateTraceScore
/-!
# Logarithmic first coefficients over the dual numbers

A score consists of the constant term, its invertibility, and the
first coefficient divided by the constant. Only the score of a zero
row requires the abstract inverse of a unit.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def Scored (p : TracePoly) (u d : Jet) : Prop :=
  eval 0 p = u ∧ IsUnit u ∧ p.coeff 1 = u*d

def score (p : TracePoly) := Ring.inverse (eval 0 p) * p.coeff 1

variable {p q : TracePoly} {u v a b d : Jet}

lemma Scored.unit (h : Scored p u a) : IsUnit u := h.2.1

lemma scored (h : eval 0 p = u) (hu : IsUnit u) : Scored p u (score p) := by
  refine ⟨h,hu,?_⟩
  rw [score,h,←mul_assoc,Ring.mul_inverse_cancel _ hu,one_mul]

lemma Scored.unique (h : Scored p u a) (k : Scored p v b) : a=b := by
  have e := h.1.symm.trans k.1
  exact h.unit.mul_left_cancel (h.2.2.symm.trans (k.2.2.trans (by rw [e])))

lemma Scored.of_eq (h : Scored p u a) (k : Scored q v b) (he : p=q) : a=b :=
  h.unique (he.symm ▸ k)

lemma first_mul_coeff (p q : TracePoly) :
    (p*q).coeff 1 = eval 0 p * q.coeff 1 + p.coeff 1 * eval 0 q := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp only [zero_add,coeff_zero_eq_eval_zero]

lemma Scored.mul (h : Scored p u a) (k : Scored q v b) : Scored (p*q) (u*v) (a+b) := by
  refine ⟨by rw [eval_mul,h.1,k.1],h.unit.mul k.unit,?_⟩
  rw [first_mul_coeff,h.1,k.1,h.2.2,k.2.2]
  ring

lemma Scored.mix (h : Scored p u a) (k : Scored q v b) (hd : IsUnit (u+v))
    (e : (u+v)*d = v) : Scored (p+q) (u+v) (a+d*(b-a)) := by
  refine ⟨by rw [eval_add,h.1,k.1],hd,?_⟩
  rw [coeff_add,h.2.2,k.2.2]
  linear_combination -(b-a)*e

lemma scored_const (h : IsUnit u) : Scored (C u) u 0 := by
  exact ⟨eval_C,h,by simp⟩

lemma scored_one : Scored 1 1 0 := by simpa using scored_const (isUnit_one (M:=Jet))

lemma scored_needle (a : Jet) : Scored (needle a) (-1) (-a) :=
  ⟨by simp [needle],isUnit_one.neg,by rw [needle,coeff_sub,coeff_C_mul,coeff_one,coeff_X]; simp⟩

lemma scored_pow (n : ℕ) : Scored ((1+X)^n) 1 (n:Jet) := by
  induction n with
  | zero => simpa using scored_one
  | succ n ih =>
    have g : Scored (1+X) 1 1 :=
      ⟨by simp,isUnit_one,by rw [coeff_add,coeff_one,coeff_X]; simp⟩
    rw [pow_succ]
    simpa using ih.mul g

lemma unit_two : IsUnit (2:Jet) :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (show (2:ℚ) ≠ 0 by norm_num))

lemma scored_two (n : ℕ) : Scored (2^n) (2^n) 0 := by
  simpa only [map_pow,map_ofNat] using scored_const (unit_two.pow n)

lemma scored_prod {ι : Type} (l : Multiset ι)
    (f : ι → TracePoly) (u d : ι → Jet) (h : ∀ i ∈ l, Scored (f i) (u i) (d i)) :
    Scored (l.map f).prod (l.map u).prod (l.map d).sum := by
  induction l using Multiset.induction_on with
  | empty => simpa using scored_one
  | cons i l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons]
    exact (h i (Multiset.mem_cons_self _ _)).mul
      (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

end D7.State
end

-- Original module D7.StateTraceShare
/-!
# A terminal row and its selected share

The first parameter a is negative. At b = a + ε the normalized
terminal product changes by the sum of 1/(a−ℓ). Thus the selected
share has a derivative equal to that sum times Q(1−Q).
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def south (a : ℚ) : Jet := ⟨a,0⟩
def north (a : ℚ) : Jet := ⟨a,1⟩
def sigmaRow (a : ℚ) (c : Row) := (c.map fun i : ℕ => (a-i)⁻¹).sum
def Frow (a : ℚ) (c : Row) := flow (residue a c) 0
def Grow (a : ℚ) (c : Row) := flow (residue a c) (sigmaRow a c)

def share (n : ℕ) : ℚ := -(2:ℚ)^n/(1-2^n)
def weightSlope (n : ℕ) := share n * (1-share n)
def signedShare (a : ℚ) (p : Tag) : Jet :=
  ⟨share p.1,weightSlope p.1 * sigmaRow a p.2⟩

def normalized (a : ℚ) (p : Tag) := Frow a p.2 + (-1)*2^p.1*Grow a p.2

variable {a : ℚ}

lemma pole_avoid (h : a < 0) (i : ℕ) : a-(i:ℚ) ≠ 0 := by
  have : (0:ℚ) ≤ i := by positivity
  linarith

lemma residue_ne (h : a < 0) (c : Row) : residue a c ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro e
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp e
  exact pole_avoid h i hi

lemma unit_jet {x : Jet} (h : x.fst ≠ 0) : IsUnit x :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)

lemma needle_zero (w : Jet) (i : ℕ) : eval 0 (needleTerm w i) = w-i := by
  induction i with
  | zero => simp [needleTerm]
  | succ i ih =>
    simp [needleTerm,ih]
    ring

lemma south_zero (a : ℚ) (c : Row) : eval 0 (needleRow (south a) c) = Frow a c := by
  induction c using Multiset.induction_on with
  | empty => simp [needleRow,Frow,residue,flow_one]
  | cons i c ih =>
    rw [needleRow,Multiset.map_cons,Multiset.prod_cons,eval_mul,←needleRow,ih,needle_zero]
    have e : south a - i = flow (a-i) 0 := by
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_natCast,flow_fst]; rfl
      rw [TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_natCast,flow_snd,mul_zero,sub_zero]; rfl
    rw [e,Frow,Frow,flow_mul,zero_add]
    simp [residue]

lemma north_zero (h : a < 0) (c : Row) : eval 0 (needleRow (north a) c) = Grow a c := by
  induction c using Multiset.induction_on with
  | empty => simp [needleRow,Grow,residue,sigmaRow,flow_one]
  | cons i c ih =>
    rw [needleRow,Multiset.map_cons,Multiset.prod_cons,eval_mul,←needleRow,ih,needle_zero]
    have e : north a - i = flow (a-i) (a-i)⁻¹ := by
      apply TrivSqZeroExt.ext
      · rw [TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_natCast,flow_fst]; rfl
      rw [TrivSqZeroExt.snd_sub,TrivSqZeroExt.snd_natCast,flow_snd,
        mul_inv_cancel₀ (pole_avoid h i),sub_zero]; rfl
    rw [e,Grow,Grow,flow_mul]
    simp [residue,sigmaRow]

lemma south_scored (h : a < 0) (c : Row) :
    Scored (needleRow (south a) c) (Frow a c) (score (needleRow (south a) c)) :=
  scored (south_zero _ _) (unit_jet (residue_ne h _))

lemma north_scored (h : a < 0) (c : Row) :
    Scored (needleRow (north a) c) (Grow a c) (score (needleRow (north a) c)) :=
  scored (north_zero h _) (unit_jet (residue_ne h _))

lemma two_jet (n : ℕ) : (2:Jet)^n = flow (2^n) 0 := by
  have h : (2:Jet) = fixed 2 := by
    apply TrivSqZeroExt.ext
    · rfl
    rw [fixed_snd]; rfl
  rw [h,fixed_pow]
  rfl

lemma signed_fst (a : ℚ) (p : Tag) : (signedShare a p).fst = share p.1 := rfl
lemma signed_snd (a : ℚ) (p : Tag) :
    (signedShare a p).snd = weightSlope p.1 * sigmaRow a p.2 := rfl

lemma normalized_fst (a : ℚ) (p : Tag) :
    (normalized a p).fst = (1-2^p.1)*residue a p.2 := by
  rw [normalized,two_jet]
  simp [Grow,Frow,flow_fst]
  ring

lemma normalized_snd (a : ℚ) (p : Tag) :
    (normalized a p).snd = -2^p.1*residue a p.2*sigmaRow a p.2 := by
  rw [normalized,two_jet]
  simp [Grow,Frow,flow_fst,flow_snd]
  ring

lemma share_ne {n : ℕ} (hn : 0<n) : (1:ℚ)-2^n ≠ 0 :=
  sub_ne_zero.mpr (one_lt_pow₀ (by norm_num : (1:ℚ)<2) hn.ne').ne

lemma normalized_unit (h : a < 0) {p : Tag} (hp : 0 < p.1) : IsUnit (normalized a p) := by
  apply unit_jet
  rw [normalized_fst]
  exact mul_ne_zero (share_ne hp) (residue_ne h _)

lemma share_eq {p : Tag} (hp : 0 < p.1) (a : ℚ) :
    normalized a p * signedShare a p = (-1)*2^p.1*Grow a p.2 := by
  have hn := share_ne hp
  have he := two_jet p.1
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul,normalized_fst,signed_fst,he]
    simp [Grow,flow_fst,share]
    field_simp
  rw [DualNumber.snd_mul,normalized_fst,normalized_snd,signed_fst,signed_snd,he]
  simp [Grow,flow_fst,flow_snd,weightSlope,share]
  field_simp
  ring

lemma weightSlope_ne {n : ℕ} (hn : 0<n) : weightSlope n ≠ 0 := by
  have h := share_ne hn
  unfold weightSlope share
  apply mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (by positivity)) h)
  intro e
  field_simp at e
  linarith

end D7.State
end

-- Original module D7.StateTraceShade
/-!
# The correction from a zero child

The common third state drops out in the difference of the two
scores. The ordinary terms contain one deformation parameter for
every terminal, so only singleton rows contribute to that difference.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def shade (a : ℚ) (k : TracePoly) (w : Jet) (c : Row) :=
  testDark (south a) (north a) k w c
def shadeBase (a : ℚ) := 2*north a - south a
def shadeLow (a : ℚ) (c : Row) := score (shade a 1 (south a) c)
def shadeDiff (a : ℚ) (c : Row) := score (shade a 2 (north a) c) - shadeLow a c
def shadeDelta (a : ℚ) (s : Side) := ((zeroRows s).map (shadeDiff a)).sum

variable {a : ℚ} {c : Row}

lemma south_fst (a : ℚ) : (south a).fst = a := rfl
lemma north_fst (a : ℚ) : (north a).fst = a := rfl
lemma south_snd (a : ℚ) : (south a).snd = 0 := rfl
lemma north_snd (a : ℚ) : (north a).snd = 1 := rfl
lemma two_fst : (2:Jet).fst = 2 := rfl
lemma two_snd : (2:Jet).snd = 0 := rfl

lemma shadeBase_fst (a : ℚ) : (shadeBase a).fst = a := by
  rw [shadeBase,TrivSqZeroExt.fst_sub,TrivSqZeroExt.fst_mul,two_fst,north_fst,south_fst]
  ring

def shadePart (a : ℚ) (w : Jet) (c : Row) :=
  needleRow (south a) c + needle w * 2^c.card * needleRow (north a) c

lemma shade_rule (a : ℚ) (k : TracePoly) (w : Jet) (c : Row) :
    shade a k w c = X^c.card*(k*shadePart a w c) +
      needleGas (south a) (north a) * starProd (needle (south a)) 2 (1+X) c := by
  rw [shade,testDark,darkTerm,needle_row,needle_row,shadePart]
  ring

lemma shade_zero (a : ℚ) (k : TracePoly) (w : Jet) (hc : 0<c.card) :
    eval 0 (shade a k w c) = shadeBase a := by
  have g : eval 0 (starProd (needle (south a)) 2 (1+X) c) = 1 := by
    rw [starProd,eval_multiset_prod,Multiset.map_map]
    apply Multiset.prod_eq_one
    intro p hp
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hp
    simp [needle]
    norm_num
  rw [shade_rule,eval_add,eval_mul,eval_pow,eval_X,zero_pow hc.ne',zero_mul,zero_add,
    eval_mul,g,mul_one,needleGas,shadeBase]
  simp

lemma shade_scored (ha : a < 0) (k : TracePoly) (w : Jet) (hc : 0<c.card) :
    Scored (shade a k w c) (shadeBase a) (score (shade a k w c)) :=
  scored (shade_zero a k w hc) (unit_jet (by rw [shadeBase_fst];exact ha.ne))

lemma shade_part_fst (ha : a < 0) (c : Row) (w : Jet) :
    (eval 0 (shadePart a w c)).fst = (1-2^c.card)*residue a c := by
  rw [shadePart,eval_add,eval_mul,eval_mul,south_zero,north_zero ha,
    (scored_needle _).1,(scored_two _).1]
  exact normalized_fst a (c.card,c)

lemma shade_difference (ha : a < 0) (hc : 0<c.card) :
    (shadeDiff a c).fst = if c.card=1 then -(residue a c)/a else 0 := by
  have e : shadeBase a * shadeDiff a c =
      (X^c.card * (2*shadePart a (north a) c - 1*shadePart a (south a) c)).coeff 1 := by
    rw [shadeDiff,shadeLow,mul_sub,←(shade_scored ha 2 (north a) hc).2.2,
      ←(shade_scored ha 1 (south a) hc).2.2,←coeff_sub,shade_rule,shade_rule, add_sub_add_right_eq_sub,mul_sub]
  have f := congrArg TrivSqZeroExt.fst e
  rw [TrivSqZeroExt.fst_mul,shadeBase_fst,coeff_X_pow_mul'] at f
  by_cases h : c.card=1
  · rw [ite_eq_left h]
    rw [ite_eq_left h.le,Nat.sub_eq_zero_of_le h.ge,coeff_zero_eq_eval_zero,
      eval_sub,eval_mul,eval_mul,eval_one,TrivSqZeroExt.fst_sub,
      TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_mul,TrivSqZeroExt.fst_one,
      show eval 0 (2:TracePoly) = 2 by simp,two_fst,
      shade_part_fst ha,shade_part_fst ha,h] at f
    rw [eq_div_iff ha.ne]
    linear_combination f
  rw [ite_eq_right h]
  rw [ite_eq_right (by omega),TrivSqZeroExt.fst_zero] at f
  exact (mul_eq_zero.mp f).resolve_left ha.ne

end D7.State
end

-- Original module D7.StateTraceBranches
/-!
# The two positive branch scores

The score common to every recorded packet is independent of its
original-leaf label. Changing the parent state adds a multiple of
the selected share. This keeps the unknown incidence information
in a single sum of products of shares.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def strip (j : Tag) : Tag := (j.2.card,j.2)
def mainPacket (s : Side) : Tag := (effective s,direct s)
def shiftCost (a : ℚ) (p : Tag) :=
  score (needleRow (south a) p.2) + signedShare a p *
    (score (needleRow (north a) p.2) - south a - score (needleRow (south a) p.2))
def traceChild (a : ℚ) (j : Tag) :=
  shiftCost a (strip j) + signedShare a (strip j)*j.1

def childCost (a : ℚ) (s : Side) := ((positive s).map (traceChild a)).sum
def childShare (a : ℚ) (s : Side) := ((positive s).map (signedShare a ∘ strip)).sum
def childBase (a : ℚ) (s : Side) := ((positive s).map (normalized a ∘ strip)).prod
def backCost (a : ℚ) (s : Side) := ((zeroRows s).map (shadeLow a)).sum
def backBase (a : ℚ) (s : Side) := ((zeroRows s).map fun _ => shadeBase a).prod

variable {a : ℚ} {j : Tag}

lemma normalized_eq (a : ℚ) (p : Tag) :
    normalized a p = Frow a p.2 + (-1)*2^p.1*Grow a p.2 := rfl

lemma trace_child (ha : a < 0) (w : Jet) (hj : 0 < j.2.card) :
    Scored (testLit (south a) (north a) w j) (normalized a (strip j))
      (traceChild a j + (south a-w)*signedShare a (strip j)) := by
  have g := (((scored_needle w).mul (scored_two j.2.card)).mul
    (scored_pow j.1)).mul (north_scored ha j.2)
  rw [mul_one] at g
  have m := (south_scored ha j.2).mix g
    (normalized_unit ha (p:=strip j) hj) (share_eq (p:=strip j) hj a)
  unfold traceChild shiftCost strip normalized testLit
  unfold strip at m
  convert m using 1; ring

lemma multiset_map_mul_sum {ι : Type} {R : Type} [CommRing R] (f : ι → R)
    (l : Multiset ι) (w : R) :
    (l.map (fun j => w*f j)).sum = w*(l.map f).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons i l ih => rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.map_cons,
      Multiset.sum_cons,mul_add]

lemma child_trace (ha : a < 0) (w : Jet) (s : Side) :
    Scored ((positive s).map (testLit (south a) (north a) w)).prod (childBase a s)
      (childCost a s + (south a-w)*childShare a s) := by
  have g := scored_prod (positive s) (testLit (south a) (north a) w)
    (normalized a ∘ strip) (fun j => traceChild a j + (south a-w)*signedShare a (strip j))
    (fun _ hj => trace_child ha w (positive_size hj))
  rw [Multiset.sum_map_add,multiset_map_mul_sum (fun j => signedShare a (strip j))] at g
  exact g

lemma dark_low (ha : a < 0) (s : Side) :
    Scored ((zeroRows s).map (shade a 1 (south a))).prod (backBase a s) (backCost a s) :=
  scored_prod _ _ (fun _ => shadeBase a) (shadeLow a)
    (fun _ hc => shade_scored ha 1 (south a) (zero_size hc))

lemma dark_high (ha : a < 0) (s : Side) :
    Scored ((zeroRows s).map (shade a 2 (north a))).prod (backBase a s)
      (backCost a s+shadeDelta a s) := by
  have g := scored_prod (zeroRows s) (shade a 2 (north a)) (fun _ => shadeBase a)
    (fun c => shadeLow a c + shadeDiff a c) (by
      intro c hc
      rw [shadeDiff,add_sub_cancel]
      exact shade_scored ha 2 (north a) (zero_size hc))
  rw [Multiset.sum_map_add] at g
  exact g

def belowBase (a : ℚ) (s : Side) := childBase a s*backBase a s
def belowCost (a : ℚ) (s : Side) := childCost a s+backCost a s
def belowExtra (a : ℚ) (s : Side) := (south a-north a)*childShare a s+shadeDelta a s

lemma trace_low (ha : a < 0) (s : Side) :
    Scored (testLow (south a) (north a) s) (Frow a (direct s)*belowBase a s)
      (score (needleRow (south a) (direct s))+belowCost a s) := by
  have e := ((south_scored ha (direct s)).mul (child_trace ha (south a) s)).mul (dark_low ha s)
  rw [sub_self,zero_mul,add_zero,mul_assoc (Frow _ _),add_assoc] at e
  exact e

lemma trace_high (ha : a < 0) (s : Side) (w : Jet) :
    Scored (needle w * testHigh (south a) (north a) s)
      ((-1)*2^effective s*Grow a (direct s)*belowBase a s)
      (score (needleRow (north a) (direct s)) - w + Trunk.leaves s +
        belowCost a s + belowExtra a s) := by
  have e := (scored_needle w).mul (((scored_two (effective s)).mul
    (scored_pow (Trunk.leaves s))).mul (((north_scored ha (direct s)).mul
      (child_trace ha (north a) s)).mul (dark_high ha s)))
  unfold belowBase belowCost belowExtra
  unfold testHigh testOrdinary
  unfold shade at e
  convert e using 1 <;> ring

end D7.State
end

-- Original module D7.StateTraceTree
/-!
# The mixed variation at two positive centres

The centre introduces its own share and the contributions on the
incident edges. We keep the correction from its zero rows separately,
since the positive packets do not record those rows.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def headQ (a : ℚ) (s : Side) := signedShare a (mainPacket s)
def headBase (a : ℚ) (s : Side) := normalized a (mainPacket s) * belowBase a s
def headTrace (a : ℚ) (s : Side) :=
  shiftCost a (mainPacket s) + headQ a s * Trunk.leaves s +
    belowCost a s + headQ a s * belowExtra a s

def treeTrace (a : ℚ) (s t : Side) :=
  headTrace a s + headTrace a t + (south a-north a)*headQ a s*headQ a t

variable {a : ℚ} {s t u w : Side}

lemma below_unit (ha : a < 0) (s : Side) : IsUnit (belowBase a s) :=
  (child_trace ha (south a) s).unit.mul (dark_low ha s).unit

lemma side_mass (a : ℚ) (s : Side) :
    Frow a (direct s)*belowBase a s +
      (-1)*2^effective s*Grow a (direct s)*belowBase a s = headBase a s := by
  rw [←add_mul]
  rfl

lemma mass_weight (a : ℚ) (hs : 0 < effective s) :
    headBase a s * headQ a s = (-1)*2^effective s*Grow a (direct s)*belowBase a s := by
  rw [headBase,headQ,mul_right_comm,share_eq (p:=mainPacket s) hs]
  rfl

lemma mass_unit (ha : a < 0) (hs : 0 < effective s) : IsUnit (headBase a s) :=
  (normalized_unit (p:=mainPacket s) ha hs).mul (below_unit ha s)

lemma trace_head (ha : a < 0) (hs : 0 < effective s) (w : Jet) :
    Scored (testSum (south a) (north a) w s) (headBase a s)
      (headTrace a s+(south a-w)*headQ a s) := by
  have e := (trace_low ha s).mix (trace_high ha s w) (d:=headQ a s)
    (by rw [side_mass]; exact mass_unit ha hs) (by rw [side_mass,mass_weight a hs])
  rw [side_mass] at e
  unfold testSum headTrace shiftCost headQ mainPacket
  unfold headQ mainPacket at e
  convert e using 1
  ring

lemma trace_tree (ha : a < 0) (hs : 0 < effective s) (ht : 0 < effective t) :
    Scored (testTotal (south a) (north a) s t) (headBase a s*headBase a t)
      (treeTrace a s t) := by
  have l := (trace_low ha s).mul (trace_head ha ht (south a))
  have r := (trace_high ha s (south a)).mul (trace_head ha ht (north a))
  have e := l.mix r (d:=headQ a s)
    (by rw [←add_mul,side_mass];exact (mass_unit ha hs).mul (mass_unit ha ht))
    (by rw [←add_mul,side_mass,mul_right_comm,mass_weight a hs])
  rw [←add_mul,side_mass] at e
  unfold testTotal treeTrace headTrace shiftCost headQ mainPacket
  unfold headTrace shiftCost headQ mainPacket at e
  convert e using 1
  ring

lemma Window.trace (m : Window s t u w) (ha : a < 0) :
    treeTrace a s t = treeTrace a u w :=
  (trace_tree ha m.es m.et).of_eq (trace_tree ha m.inverse.es m.inverse.et)
    (test_eq _ _ m.compare m.lit)

def tagTrace (a : ℚ) (j : Tag) := signedShare a (strip j)*j.1
def labelTrace (a : ℚ) (s : Side) :=
  headQ a s * Trunk.leaves s + ((positive s).map (tagTrace a)).sum
def rowTrace (a : ℚ) (s : Side) :=
  ((packet s).map (shiftCost a)).sum + backCost a s
def edgeTrace (a : ℚ) (s t : Side) :=
  (south a-north a) * (headQ a s*childShare a s + headQ a t*childShare a t + headQ a s*headQ a t)
def adjustTrace (a : ℚ) (s : Side) := headQ a s * shadeDelta a s

lemma head_split (a : ℚ) (s : Side) :
    headTrace a s = rowTrace a s + labelTrace a s + adjustTrace a s +
      (south a-north a)*headQ a s*childShare a s := by
  unfold headTrace rowTrace belowCost belowExtra childCost traceChild labelTrace adjustTrace
  rw [Multiset.sum_map_add,packet,Multiset.map_cons,Multiset.sum_cons,Multiset.map_map]
  unfold tagTrace
  simp only [mainPacket,Function.comp_def,strip]
  ring

lemma tree_split (a : ℚ) (s t : Side) :
    treeTrace a s t = rowTrace a s+rowTrace a t+
      (labelTrace a s+labelTrace a t+adjustTrace a s+adjustTrace a t+edgeTrace a s t) := by
  rw [treeTrace,head_split,head_split,edgeTrace]
  ring

lemma Window.rows_trace (m : Window s t u w) (a : ℚ) :
    rowTrace a s+rowTrace a t = rowTrace a u+rowTrace a w := by
  have e := congrArg (fun l => (l.map (shiftCost a)).sum)
    (positive_packets m.compare m.lit m.es m.et)
  have h := congrArg (fun l => (l.map (shadeLow a)).sum)
    (regular_zero_rows m.compare m.lit m.es m.et)
  simp only [Multiset.map_add,Multiset.sum_add] at e h
  unfold rowTrace backCost
  rw [add_add_add_comm,e,h,add_add_add_comm]

theorem Window.variation (m : Window s t u w) (ha : a < 0) :
    labelTrace a s+labelTrace a t+adjustTrace a s+adjustTrace a t+edgeTrace a s t =
    labelTrace a u+labelTrace a w+adjustTrace a u+adjustTrace a w+edgeTrace a u w := by
  have h := m.trace ha
  rw [tree_split,tree_split,m.rows_trace,add_right_inj] at h
  exact h

end D7.State
end

-- Original module D7.StateTraceLimit
/-!
# Extracting the inverse-parameter coefficient

We use negative rational samples a = −(n+1). The share variation at
a row has first coefficient equal to its cardinality. This procedure
also removes the constant contribution from the internal edges.
-/

noncomputable section
namespace D7.State
open D7.Trunk Filter Topology

def sampleAt (n : ℕ) : ℚ := -(n+1:ℚ)
def FirstAt (f : ℚ → ℚ) (v : ℚ) :=
  Tendsto (fun n => sampleAt n*f (sampleAt n)) atTop (𝓝 v)

lemma sampleAt_neg (n : ℕ) : sampleAt n < 0 := by unfold sampleAt; exact neg_neg_of_pos (by positivity)

lemma sampleAt_inv : Tendsto (fun n => (sampleAt n)⁻¹) atTop (𝓝 0) := by
  simpa only [sampleAt,one_div,inv_neg,neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℚ)).neg

variable {f g : ℚ → ℚ} {u v : ℚ}

lemma FirstAt.zero (h : FirstAt f u) : Tendsto (fun n => f (sampleAt n)) atTop (𝓝 0) := by
  have e := sampleAt_inv.mul (show Tendsto _ _ _ from h)
  rw [zero_mul] at e
  apply e.congr'
  exact Eventually.of_forall fun i => inv_mul_cancel_left₀ (sampleAt_neg i).ne _

lemma FirstAt.add (h : FirstAt f u) (k : FirstAt g v) : FirstAt (fun a => f a + g a) (u+v) := by
  unfold FirstAt at *
  simpa only [mul_add] using h.add k

lemma FirstAt.sub (h : FirstAt f u) (k : FirstAt g v) : FirstAt (fun a => f a - g a) (u-v) := by
  unfold FirstAt at *
  simpa only [mul_sub] using h.sub k

lemma FirstAt.const_mul (h : FirstAt f u) (k : ℚ) : FirstAt (fun a => k*f a) (k*u) := by
  unfold FirstAt at *
  simpa only [mul_left_comm k] using h.const_mul k

lemma FirstAt.mul_const (h : FirstAt f u) (k : ℚ) : FirstAt (fun a => f a*k) (u*k) := by
  unfold FirstAt at *
  simpa only [mul_assoc] using h.mul_const k

lemma FirstAt.bounded (h : FirstAt f 0) (k : Tendsto (fun n => g (sampleAt n)) atTop (𝓝 v)) :
    FirstAt (fun a => f a*g a) 0 := by
  unfold FirstAt at *
  simpa only [mul_assoc,zero_mul] using h.mul k

lemma FirstAt.congr (h : FirstAt f u) (k : ∀ a : ℚ, a < 0 → f a = g a) : FirstAt g u :=
  Tendsto.congr' (Eventually.of_forall fun n => congrArg (sampleAt n * ·)
    (k _ (sampleAt_neg n))) h

lemma FirstAt.constant (h : FirstAt f u) {k : ℚ} (e : ∀ a : ℚ, a < 0 → f a = k) : u = 0 := by
  have t : Tendsto (fun _ : ℕ => k) atTop (𝓝 0) :=
    h.zero.congr' (Eventually.of_forall fun n => e _ (sampleAt_neg n))
  have hk := tendsto_const_nhds_iff.mp t
  have g : FirstAt (fun _ => 0) u := h.congr (fun a ha => (e a ha).trans hk)
  symm
  simpa [FirstAt] using g

lemma first_at_sum {ι : Type} (s : Multiset ι) (f : ι → ℚ → ℚ) (u : ι → ℚ)
    (h : ∀ i ∈ s, FirstAt (f i) (u i)) :
    FirstAt (fun a => (s.map (fun i => f i a)).sum) (s.map u).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [FirstAt]
  | cons i s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact (h i (Multiset.mem_cons_self _ _)).add
      (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

lemma first_reciprocal (i : ℕ) : FirstAt (fun a : ℚ => (a-i)⁻¹) 1 := by
  have l := (sampleAt_inv.const_mul (i:ℚ)).const_sub 1
  rw [mul_zero,sub_zero] at l
  have h := l.inv₀ one_ne_zero
  rw [inv_one] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  have hn := (sampleAt_neg n).ne
  have hi := pole_avoid (sampleAt_neg n) i
  field_simp

lemma first_sigma (c : Row) : FirstAt (fun a => sigmaRow a c) c.card := by
  have h := first_at_sum c (fun i a => (a-i)⁻¹) (fun _ => 1)
    (fun i _ => first_reciprocal i)
  simpa [Multiset.map_const',sigmaRow] using h

lemma shade_limit {c : Row} (h : 0 < c.card) :
    Tendsto (fun n => (shadeDiff (sampleAt n) c).fst) atTop (𝓝 (if c.card=1 then -1 else 0)) := by
  by_cases hc : c.card=1
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp hc
    rw [ite_eq_left hc]
    have e := (sampleAt_inv.const_mul (i:ℚ)).const_sub 1
    rw [mul_zero,sub_zero] at e
    apply e.neg.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    rw [shade_difference (sampleAt_neg _) h,ite_eq_left hc]
    simp only [residue,Multiset.map_singleton,Multiset.prod_singleton]
    have hn := (sampleAt_neg n).ne
    field_simp
  rw [ite_eq_right hc]
  apply tendsto_const_nhds.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [shade_difference (sampleAt_neg _) h,ite_eq_right hc]

end D7.State
end

-- Original module D7.StateTraceWeight
/-!
# The terminal-size weighted label sum

The internal-edge term is constant in a. When the zero rows, the
effective degrees and direct terminal counts agree by side, the
difference of the zero corrections has zero first coefficient.
-/

noncomputable section
namespace D7.State
open D7.Trunk Filter Topology

structure Parallel (s u : Side) : Prop where
  rate : effective s = effective u
  size : (direct s).card = (direct u).card
  dark : zeroRows s = zeroRows u

def typeWeight (k : Kind) := weightSlope k.1*k.1*k.2
def sideWeight (s : Side) := weightSlope (effective s)*(direct s).card*Trunk.leaves s +
  ((positive s).map (typeWeight ∘ childType)).sum

variable {s t u w : Side}

lemma sum_first {ι : Type} (l : Multiset ι) (f : ι → Jet) :
    (l.map f).sum.fst = (l.map fun j => (f j).fst).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons i l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,TrivSqZeroExt.fst_add,ih,
      Multiset.map_cons,Multiset.sum_cons]

lemma sum_second {ι : Type} (l : Multiset ι) (f : ι → Jet) :
    (l.map f).sum.snd = (l.map fun j => (f j).snd).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons i l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,TrivSqZeroExt.snd_add,ih,
      Multiset.map_cons,Multiset.sum_cons]

lemma child_first (a : ℚ) (s : Side) :
    (childShare a s).fst = ((positive s).map fun j => share j.2.card).sum := by
  rw [childShare,sum_first]
  rfl

lemma head_first (a : ℚ) (s : Side) : (headQ a s).fst = share (effective s) := rfl
lemma head_second (a : ℚ) (s : Side) :
    (headQ a s).snd = weightSlope (effective s)*sigmaRow a (direct s) := rfl

lemma edges_constant (a : ℚ) (s t : Side) : (edgeTrace a s t).snd = (edgeTrace 0 s t).snd := by
  simp only [edgeTrace,DualNumber.snd_mul,TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.snd_sub,south_fst,north_fst,south_snd,north_snd,sub_self,zero_mul,
    TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_mul,head_first,child_first]

lemma shade_bounded (s : Side) : ∃ v : ℚ,
    Tendsto (fun n => (shadeDelta (sampleAt n) s).fst) atTop (𝓝 v) := by
  refine ⟨((zeroRows s).map fun c => if c.card=1 then (-1:ℚ) else 0).sum,?_⟩
  simp only [shadeDelta,sum_first]
  exact tendsto_multiset_sum (f:=fun c n => (shadeDiff (sampleAt n) c).fst)
    (a:=fun c => if c.card=1 then -1 else 0) (zeroRows s)
    (fun _ h => shade_limit (zero_size h))

lemma Parallel.adjust (k : Parallel s u) :
    FirstAt (fun a => (adjustTrace a s).snd-(adjustTrace a u).snd) 0 := by
  obtain ⟨v,hv⟩ := shade_bounded u
  have e := ((first_sigma (direct s)).sub (first_sigma (direct u))).const_mul
    (weightSlope (effective u))
  rw [k.size,sub_self,mul_zero] at e
  apply (e.bounded (g:=fun a => (shadeDelta a u).fst) hv).congr
  intro a _
  simp only [adjustTrace,DualNumber.snd_mul,head_first,head_second,k.rate,shadeDelta,k.dark]
  ring

lemma weighted_child_limit (j : Tag) :
    FirstAt (fun a => (tagTrace a j).snd) (typeWeight (childType j)) := by
  apply (((first_sigma j.2).const_mul (weightSlope j.2.card)).mul_const (j.1:ℚ)).congr
  intro a _
  rw [tagTrace,DualNumber.snd_mul,TrivSqZeroExt.snd_natCast,TrivSqZeroExt.fst_natCast,
    mul_zero,zero_add,signed_snd]
  rfl

lemma weighted_label_limit (s : Side) :
    FirstAt (fun a => (labelTrace a s).snd) (sideWeight s) := by
  have h := ((first_sigma (direct s)).const_mul (weightSlope (effective s))).mul_const
    (Trunk.leaves s:ℚ)
  have k := first_at_sum (positive s) (fun j a => (tagTrace a j).snd)
    (typeWeight ∘ childType) (fun j _ => weighted_child_limit j)
  apply (h.add k).congr
  intro a _
  rw [labelTrace,TrivSqZeroExt.snd_add,DualNumber.snd_mul,
    TrivSqZeroExt.snd_natCast,TrivSqZeroExt.fst_natCast,mul_zero,zero_add,head_second,sum_second]

theorem Window.weight (m : Window s t u w) (a : Parallel s u) (b : Parallel t w) :
    sideWeight s + sideWeight t = sideWeight u + sideWeight w := by
  have h := (((weighted_label_limit s).add (weighted_label_limit t)).sub
    ((weighted_label_limit u).add (weighted_label_limit w))).add (a.adjust.add b.adjust)
  rw [add_zero,add_zero] at h
  apply sub_eq_zero.mp
  apply h.constant (k:=(edgeTrace 0 u w).snd-(edgeTrace 0 s t).snd)
  intro r hr
  have e := congrArg TrivSqZeroExt.snd (m.variation hr)
  simp only [TrivSqZeroExt.snd_add,edges_constant r] at e
  linear_combination e

end D7.State
end

-- Original module D7.StateBothActive
/-!
# Both centres have positive children

Only the case of one affected centre needs an extra label. Subtract
the terminal-size weighted sum from the effective-degree weighted sum
of the ordinary types. The unmarked centre has a nonzero multiplier,
namely its positive child count times the selected-share derivative.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {s t u w : Side}

lemma SameHead.count (h : SameHead s u) : (positive s).card = (positive u).card := by
  have k := h.1
  rw [effective,effective,h.2] at k
  exact Nat.add_left_cancel k

lemma SameHead.parallel (h : SameHead s u) (e : zeroRows s = zeroRows u) : Parallel s u :=
  ⟨h.1,congrArg Multiset.card h.2,e⟩

lemma Window.parallel (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (k : Matched s u) (d : zeroRows s ≠ 0) (b : zeroRows t = 0) (c : zeroRows w = 0) :
    Parallel s u ∧ Parallel t w := by
  rcases m.heads hs ht with ⟨a,f⟩|⟨a,f⟩
  · exact ⟨a.parallel k.dark,f.parallel (b.trans c.symm)⟩
  have e : (positive s).card = (positive u).card := by
    have hd := Multiset.card_pos.mpr d
    have i := a.count
    have j := f.count
    rcases branching_centres m.compare with ⟨l,_⟩|⟨l,_⟩
    · have r := l.1
      rw [zero_child_count,zero_child_count,zero_widths,zero_widths,k.dark] at r
      omega
    have r := l.1
    rw [zero_child_count,zero_child_count,zero_widths,zero_widths,c,Multiset.card_zero] at r
    omega
  have g := k.rate
  have i := a.count
  have j := f.count
  have h := f.1.trans (g.symm.trans a.1)
  refine ⟨⟨g,?_,k.dark⟩,⟨h,?_,b.trans c.symm⟩⟩ <;> unfold effective at * <;> omega

def ordinaryWeight (s : Side) := ((ordinaryTypes s).map typeWeight).sum

lemma ordinary_weight_pair (m : Window s t u w) :
    ordinaryWeight s + ordinaryWeight t = ordinaryWeight u + ordinaryWeight w := by
  have e := congrArg (fun l => (l.map typeWeight).sum) (ordinary_eq m.compare m.lit)
  simpa only [twoSides,Multiset.map_add,Multiset.sum_add,ordinaryWeight] using e

lemma free_rate (h : zeroRows s = 0) : Trunk.degree s = effective s := by
  rw [direct_total,zero_widths,h,Multiset.card_zero,zero_add,effective,add_comm]

lemma free_difference (h : zeroRows s = 0) :
    ordinaryWeight s - sideWeight s =
      weightSlope (effective s) * (positive s).card * Trunk.leaves s := by
  rw [ordinaryWeight,ordinaryTypes,ite_eq_left h,Multiset.map_add,Multiset.sum_add,
    Multiset.map_singleton,Multiset.sum_singleton,Multiset.map_map,typeWeight,
    show centreType s = (Trunk.degree s,Trunk.leaves s) from rfl,free_rate h,sideWeight]
  simp only [effective,Nat.cast_add]
  ring

lemma affected_difference (h : zeroRows s ≠ 0) :
    ordinaryWeight s - sideWeight s =
      -(weightSlope (effective s) * (direct s).card * Trunk.leaves s) := by
  rw [ordinaryWeight,ordinaryTypes,ite_eq_right h,zero_add,Multiset.map_map,sideWeight]
  ring

lemma Window.unmarked_label (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (k : Matched s u) (d : zeroRows s ≠ 0) (b : zeroRows t = 0) (c : zeroRows w = 0) :
    Trunk.leaves t = Trunk.leaves w := by
  obtain ⟨a,g⟩ := m.parallel hs ht k d b c
  have eq : ordinaryWeight s - sideWeight s + (ordinaryWeight t - sideWeight t) =
      ordinaryWeight u - sideWeight u + (ordinaryWeight w - sideWeight w) := by
    linear_combination ordinary_weight_pair m - m.weight a g
  have n : (positive t).card = (positive w).card := by
    have e := g.rate
    rw [effective,effective,g.size] at e
    exact Nat.add_left_cancel e
  have de : zeroRows u ≠ 0 := by rw [←k.dark]; exact d
  rw [affected_difference d,affected_difference de,free_difference b,free_difference c,
    k.head,k.rate,a.size,←g.rate,←n,add_right_inj] at eq
  exact Nat.cast_injective (R:=ℚ) (mul_left_cancel₀ (mul_ne_zero (weightSlope_ne m.et)
    (Nat.cast_ne_zero.mpr (Multiset.card_pos.mpr ht).ne')) eq)

lemma Window.single_active_pair (m : Window s t u w) (hs : positive s ≠ 0) (ht : positive t ≠ 0)
    (k : Matched s u) (d : zeroRows s ≠ 0) (b : zeroRows t = 0) (c : zeroRows w = 0) :
    allChildren s t = allChildren u w := by
  have e := (m.parallel hs ht k d b c).2
  have g : Matched t w := ⟨m.unmarked_label hs ht k d b c,e.rate,e.dark⟩
  apply m.known hs ht
  rw [centres,centres,k.centre,g.centre]

lemma active_asymmetric (m : Match s t u w) (h : bothLit s t)
    (hs : positive s ≠ 0) (ht : positive t ≠ 0) (d : zeroRows s ≠ 0) (b : zeroRows t = 0) :
    allChildren s t = allChildren u w := by
  have g : Window s t u w := ⟨m,h,active_rate hs,active_rate ht⟩
  rcases single_match m h d b with ⟨a,c⟩|⟨a,c⟩
  · exact g.single_active_pair hs ht a d b c
  exact (g.swap.single_active_pair hs ht a d b c).trans (add_comm _ _)

theorem both_active (m : Match s t u w) (h : bothLit s t)
    (hs : positive s ≠ 0) (ht : positive t ≠ 0) :
    allChildren s t = allChildren u w := by
  by_cases d : zeroRows s=0 <;> by_cases b : zeroRows t=0
  · exact active_balanced m h hs ht (by simp [d,b])
  · exact (add_comm _ _).trans
      (active_asymmetric (Zero.exchange_left m) ⟨h.2,h.1⟩ ht hs b d)
  · exact active_asymmetric m h hs ht d b
  exact active_balanced m h hs ht (by simp [d,b])

end D7.State
end

-- Original module D7.StateRegularRecover
/-!
# The regular case with a quiet centre

Once the direct terminal lists have been recovered, the only moving
roots at which cancellation by the quiet centre can fail are roots
of its own row. All such rows have the same proportions. Equal
child types then rule out a discrepancy there as well.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open scoped Classical

variable {K : Type} [Field K] {r : Arc K} {s t u w : Side} {p : Tag}

lemma Arc.quiet (r : Arc K) (z : K) (e : positive s=0) :
    r.test z s = 1-r.b^(direct s).card/r.A (direct s) := by
  simp [Arc.test,Arc.back,Arc.flags,Arc.lines,e]

lemma Arc.quiet_ne (h : r.Generic) (a : ¬r.hit (direct s)) :
    1-r.b^(direct s).card/r.A (direct s) ≠ 0 := by
  exact sub_ne_zero.mpr fun hq => a ((div_eq_one_iff_eq
    (r.A_nonzero h.away _)).mp hq.symm).symm

lemma Arc.Focus.quiet_lines [CharZero K] (h : r.Focus) (m : Window s t u w)
    (a : positive s=0) (b : positive t≠0) (k : positive u=0)
    (e : ¬r.hit (direct s)) (z : K) : r.lines z t = r.lines z w := by
  obtain ⟨i,j,n⟩ := one_aligned m.compare m.lit m.es m.et a b k
  have eq := h.read m z
  rw [r.quiet z a,r.quiet z k,←i] at eq
  have g := mul_left_cancel₀ (Arc.quiet_ne h.gen e) eq
  have r0 := m.lists.2
  rw [show unpadded s = 0 by simp [unpadded,a],show unpadded u = 0 by simp [unpadded,k],
    zero_add,zero_add] at r0
  have wh : r.whole t ↔ r.whole w := by rw [r.whole_rows,r.whole_rows,r0]
  rw [Arc.test,Arc.test,r.back_eq,r.back_eq,propext wh,n,j] at g
  exact sub_left_injective g

lemma Window.quiet_ratio (m : Window s t u w)
    (a : positive s=0) (b : positive t≠0) (k : positive u=0) (e : Changes s t u w p) :
    (direct s).card • p.2 = p.2.card • direct s := by
  obtain ⟨r,h,i⟩ := moving_root e.valid
  have f : r.Focus := ⟨h,_,e.valid,i⟩
  apply h.ratio i
  by_contra hn
  have hr : r.rays (r.group t) = r.rays (r.group w) := by
    apply Polynomial.funext
    intro z
    rw [r.one_ray,r.one_ray]
    exact f.quiet_lines m a b k hn z
  have good (x : Side) : ∀ j ∈ r.group x, 0 < j.2.card ∧ r.hit j.2 :=
    fun _ hj => ⟨positive_size (Multiset.mem_filter.mp hj).1,(Multiset.mem_filter.mp hj).2⟩
  have he := le_antisymm (h.rays_le (good t) (fun j hj => (good w j hj).2) hr)
    (h.rays_le (good w) (fun j hj => (good t j hj).2) hr.symm)
  apply e
  simpa only [a,k,zero_add,Arc.group,Multiset.count_filter,ite_eq_left i] using
    congrArg (Multiset.count p) he

lemma Window.quiet_one (m : Window s t u w)
    (a : positive s=0) (b : positive t≠0) (k : positive u=0)
    (c : centres s t = centres u w) : allChildren s t = allChildren u w := by
  by_contra he
  obtain ⟨p,hp⟩ := m.changed he
  obtain ⟨q,hq,n,e⟩ := changes_in_fibre hp (m.compare.positive_types c)
  have g := m.es
  rw [effective,a,Multiset.card_zero,add_zero] at g
  apply e
  apply row_cancel g
  rw [m.quiet_ratio a b k hp,m.quiet_ratio a b k hq,n]

lemma Window.quiet (m : Window s t u w)
    (a : positive s=0) (b : positive t≠0) : allChildren s t = allChildren u w := by
  by_cases d : zeroRows t=0
  · exact opposite_children m.compare m.lit a d
  have i : zeroRows s ≠ 0 := fun e => active_free m.compare.left e a
  have k := affected_centres m.compare m.lit i d
  rcases one_direct_pair m.compare m.lit m.es m.et a b with ⟨hu,_⟩|⟨hw,_⟩
  · exact m.quiet_one a b hu k
  exact (m.swap.quiet_one a b hw (k.trans (add_comm _ _))).trans (add_comm _ _)

theorem Window.recover (m : Window s t u w) : allChildren s t = allChildren u w := by
  by_cases a : positive s = 0 <;> by_cases b : positive t = 0
  · exact regular_no_children m.compare m.lit m.es m.et (by rw [a,b,zero_add])
  · exact m.quiet a b
  · exact (add_comm _ _).trans ((m.turn.quiet b a).trans (add_comm _ _))
  exact both_active m.compare m.lit a b

theorem regular_recover (m : Match s t u w) (h : bothLit s t)
    (a : 0 < effective s) (b : 0 < effective t) : allChildren s t = allChildren u w :=
  Window.recover ⟨m,h,a,b⟩

end D7.State
end
