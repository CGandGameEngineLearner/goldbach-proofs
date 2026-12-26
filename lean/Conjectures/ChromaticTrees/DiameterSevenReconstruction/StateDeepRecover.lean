import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StateSizeRead

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.StateSizeThreshold
/-!
# Detecting the first size of the bare side

At marker one a bare side contributes zero exactly below its
minimum. An active opposite side contributes positively everywhere.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open RowRec (group)

variable {p : ℕ} {s t u v : Side} {l : ℚ}

lemma bare_bright (h : effective s=0) (l : ℚ) : brightLoss l s = 1 := by
  simp [brightLoss,unpadded,(bare_parts h).1,(bare_parts h).2,residue]

lemma piece_pos (p : ℕ) {c : Row} (h : 0<cutLoss l c) : 0<piece p l 1 c := by
  unfold piece
  split <;> [exact h;split <;> positivity]

lemma visible_pos (p : ℕ) (h : rich l s) : 0<visibleR p l 1 s :=
  mul_pos h.positive (rational_prod_pos _ _ fun _ hc => piece_pos p (h.loss hc))

lemma visible_full (h : above (p+1) s) (l w : ℚ) :
    visibleR p l w s = brightLoss l s*w^(zeroRows s).card := by
  have e : (zeroRows s).map (piece p l w) = (zeroRows s).map (fun _ => w) := by
    apply Multiset.map_congr rfl
    intro c hc
    have k := h c hc
    simp [piece,show ¬ c.card<p by omega,show c.card≠p by omega]
  rw [visibleR,e,Multiset.map_const',Multiset.prod_replicate]

lemma above.weaken (h : above (p+1) s) : above p s :=
  fun i hi => le_trans (Nat.le_succ p) (h i hi)

lemma reaches (a : above p s) (b : ¬above (p+1) s) :
    ∃ c ∈ zeroRows s, c.card=p := by
  unfold above at b
  push Not at b
  obtain ⟨c,hc,g⟩ := b
  exact ⟨c,hc,le_antisymm (by omega) (a c hc)⟩

lemma active_short (b : positive t≠0) (p : ℕ) : ¬tall p t := fun k => b k.1

lemma Singular.regular_width (m : Singular s t u v) (hp : 0<p)
    (a : ¬tall p s) (b : ¬tall p t) (c : ¬tall p u) (d : ¬tall p v) :
    group (zeroRows s+zeroRows t) p = group (zeroRows u+zeroRows v) p := by
  obtain ⟨l,hs,ht,hu,hv,k⟩ := sampling s t u v
  have e := ((reads_short hs a).mul (reads_short ht b)).equal
    ((reads_short hu c).mul (reads_short hv d)) (fun w => m.width_value p l w hp hs.1)
  rw [←payload_add,←payload_add] at e
  exact sample_rows k e

lemma bare_value_eq (k : effective s=0) (h : rich l s) :
    visibleR p l 1 s-visibleL p l 1 s=0 ↔ above (p+1) s := by
  constructor
  · intro e
    have a : above p s := by
      by_contra g
      have x : ¬tall p s := fun i => g i.2
      rw [visibleL,ite_eq_right x,sub_zero] at e
      exact (visible_pos p h).ne' e
    by_contra b
    obtain ⟨c,hc,n⟩ := reaches a b
    have i : 1<piece p l 1 c := by simpa [piece,n] using h.loss hc
    have j : ∀ d ∈ zeroRows s, 1≤piece p l 1 d := by
      intro d hd
      have g := a d hd
      rw [piece,ite_eq_right g.not_gt]
      split
      · exact le_add_of_nonneg_right (h.loss hd).le
      exact le_refl _
    have p1 : 1<((zeroRows s).map (piece p l 1)).prod := by
      obtain ⟨A,g⟩ := Multiset.exists_cons_of_mem hc
      rw [g] at j ⊢
      rw [Multiset.map_cons,Multiset.prod_cons]
      apply lt_of_lt_of_le i
      apply le_mul_of_one_le_right (zero_le_one.trans i.le)
      apply Multiset.one_le_prod
      intro a ha
      obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp ha
      exact j d (Multiset.mem_cons_of_mem hd)
    rw [visibleL,ite_eq_left (show tall p s from ⟨(bare_parts k).2,a⟩),(bare_parts k).1,
      Multiset.card_zero,pow_zero,one_mul,one_pow,visibleR,bare_bright k,one_mul] at e
    exact p1.ne (sub_eq_zero.mp e).symm
  intro g
  rw [visible_full g,visibleL,ite_eq_left (show tall p s from ⟨(bare_parts k).2,g.weaken⟩),
    bare_bright k,(bare_parts k).1,Multiset.card_zero,pow_zero,sub_self]

lemma Singular.above (m : Singular s t u v) (a : positive t ≠ 0) (p : ℕ) :
    State.above p s ↔ State.above p u := by
  have one (t : Side) : State.above 1 t := fun _ hc => zero_size hc
  by_cases hp : p≤1
  · exact iff_of_true (fun _ hc => hp.trans (one s _ hc)) (fun _ hc => hp.trans (one u _ hc))
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p≠0 by omega)
  obtain ⟨l,hs,ht,hu,hv,_⟩ := sampling s t u v
  have e := m.width_value p l 1 (by omega) hs.1
  have h {x : Side} (g : positive x ≠ 0) : visibleL p l 1 x = 0 := ite_eq_right (active_short g _)
  rw [h a,h (m.bright a),sub_zero,sub_zero] at e
  rw [←bare_value_eq m.es hs,←bare_value_eq m.eu hu]
  exact (mul_eq_zero_iff_right (visible_pos p ht).ne').symm.trans
    ((congrArg (· = 0) e).to_iff.trans (mul_eq_zero_iff_right (visible_pos p hv).ne'))

lemma Singular.larger (m : Singular s t u v) (a : positive t ≠ 0) (hp : 0<p)
    (b : ¬State.above p s) :
    group (zeroRows s+zeroRows t) p = group (zeroRows u+zeroRows v) p :=
  m.regular_width hp (fun h => b h.2) (active_short a p)
    (fun h => b ((m.above a p).mpr h.2)) (active_short (m.bright a) p)

end D7.State
end

-- Original module D7.StateSizeDelay
/-!
# First correction below the bare minimum

Multiplication by the marker avoids division at zero. The common
third-state derivative cancels, leaving the sum of the losses of
exactly the rows one size above the selected width.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def nextLoss (p : ℕ) (l : ℚ) (c : Row) := if c.card=p+1 then cutLoss l c else 0
def nextCharge (p : ℕ) (l : ℚ) (s : Side) := ((zeroRows s).map (nextLoss p l)).sum
def fall (p : ℕ) (l w : ℚ) (s : Side) :=
  (l-Trunk.leaves s)*w-nextCharge p l s

variable (l w : ℚ) {p : ℕ} {s t : Side} {c : Row}

lemma next_nonnegative (p : ℕ) (h : rich l s) : 0≤nextCharge p l s := by
  apply Multiset.sum_nonneg
  intro i hi
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hi
  rw [nextLoss]
  split
  · exact (h.loss hc).le
  exact le_rfl

lemma next_absent (a : above (p+2) s) : nextCharge p l s=0 := by
  apply Multiset.sum_eq_zero
  intro i hi
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hi
  have := a c hc
  exact ite_eq_right (by omega : c.card ≠ p+1)

lemma higher_zero (h : p+1≤c.card) (hp : 0<p) :
    eval 0 (markLeft p l w c) = w ∧ eval 0 (markRight p l w c) = w := by
  rw [left_zero,right_zero _ _ _ hp,piece]
  simp [show p≤c.card by omega,show ¬c.card<p by omega,show c.card ≠ p by omega]

lemma higher_gap (h : p+1≤c.card) (hp : 0<p) :
    (markRight p l w c).coeff 1 - (markLeft p l w c).coeff 1 = nextLoss p l c := by
  rw [←coeff_sub,markRight,markLeft,add_sub_add_right_eq_sub,←mul_sub,coeff_X_pow_mul']
  by_cases e : c.card=p+1
  · rw [show c.card-p=1 by omega,ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero,
      eval_sub,mark_ord_at _ _ _ hp,nextLoss,ite_eq_left e]
    simp
  rw [ite_eq_right (by omega : ¬ c.card-p≤1),nextLoss,ite_eq_right e]

lemma higher_products (a : above (p+1) s) (hp : 0<p) :
    eval 0 ((zeroRows s).map (markLeft p l w)).prod = w^(zeroRows s).card ∧
    eval 0 ((zeroRows s).map (markRight p l w)).prod = w^(zeroRows s).card ∧
    w * (((zeroRows s).map (markRight p l w)).prod.coeff 1 -
      ((zeroRows s).map (markLeft p l w)).prod.coeff 1) =
      nextCharge p l s * w^(zeroRows s).card := by
  have k := product_slopes w (markRight p l w) (markLeft p l w) (nextLoss p l) (zeroRows s)
    (fun i hi => ((higher_zero l w (a i hi) hp).2).trans (higher_zero l w (a i hi) hp).1.symm)
    (fun i hi => by rw [higher_gap l w (a i hi) hp,(higher_zero l w (a i hi) hp).2,mul_comm])
  have e : eval 0 ((zeroRows s).map (markRight p l w)).prod = w^(zeroRows s).card := by
    rw [eval_multiset_prod,Multiset.map_map]
    have g : (zeroRows s).map (eval 0 ∘ markRight p l w) = (zeroRows s).map (fun _ => w) :=
      Multiset.map_congr rfl fun i hi => (higher_zero l w (a i hi) hp).2
    rw [g,Multiset.map_const',Multiset.prod_replicate]
  exact ⟨k.1.symm.trans e,e,k.2.trans (congrArg (_ * ·) e)⟩

lemma bare_sum (a : above (p+1) s) (hp : 0<p) (b : effective s=0) :
    eval 0 (markSum p l w s) = 0 ∧
    eval 0 (markSideR p l w s) = w^(zeroRows s).card ∧
    w*(markSum p l w s).coeff 1 = fall p l w s * w^(zeroRows s).card := by
  obtain ⟨i,j,g⟩ := higher_products l w a hp
  have v : eval 0 (markV l) = -1 := by simp [markV]
  have q : (markV l).coeff 1 = l := by
    rw [markV,coeff_sub,linear_product,coeff_one]
    simp
  simp only [markSum,markSideL,markSideR,(bare_parts b).1,(bare_parts b).2,
    Multiset.card_zero,Multiset.sum_zero,pow_zero,Multiset.map_zero,
    Multiset.prod_zero,lensRow,one_mul,mul_one]
  rw [eval_add,eval_mul,eval_mul,eval_pow,eval_add,eval_one,eval_X,add_zero,one_pow,
    one_mul,i,j,v,coeff_add,linear_product,linear_product,v,eval_pow,eval_add,eval_one,
    eval_X,add_zero,one_pow,j,q,coeff_one_add_X_pow,Nat.choose_one_right]
  unfold fall
  refine ⟨by ring,rfl,?_⟩
  rw [eval_mul,eval_pow,eval_add,eval_one,eval_X,add_zero,one_pow,j]
  linear_combination -g

lemma lower_roof (a : above (p+1) s) (hp : 0<p) (b : effective s=0)
    (t : Side) (h : ¬tall p t) :
    w*(markRoof p l w s t).coeff 1 =
      fall p l w s * w^(zeroRows s).card * visibleR p l w t +
      w*w^(zeroRows s).card*(markSideL p l w t).coeff 1 := by
  obtain ⟨i,j,g⟩ := bare_sum l w a hp b
  rw [markRoof,coeff_add,linear_product,linear_product,i,j,mark_side_high _ _ _ hp,
    mark_side_low _ _ _ hp,visibleL,ite_eq_right h]
  linear_combination visibleR p l w t*g

end D7.State
end

-- Original module D7.StateSizeTie
/-!
# The tied term on an active side

Two positive children already kill the first coefficient of the
unselected side. With one positive child it can survive, but its
value times the bare marker power depends only on the aggregate
width multiset, the direct row and that one positive child.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (group)
open scoped Classical

variable (l w : ℚ) {p : ℕ} {s t u v : Side}

def delayTerm (p : ℕ) (l w : ℚ) (A : Multiset Tag) :=
  ((A.map (markLit p l w)).prod).coeff 1
def indicator (p : ℕ) (w : ℚ) (i : ℕ) := if p ≤ i then w else 0
def delayWeight (p : ℕ) (w : ℚ) (s : Side) := ((widths s).map (indicator p w)).prod

lemma bright_zero (p : ℕ) {A : Multiset Tag} (h : A ≠ 0) :
    eval 0 ((A.map (markLit p l w)).prod) = 0 := by
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨A',rfl⟩ := Multiset.exists_cons_of_mem ha
  simp [markLit]

lemma dark_weight (p : ℕ) (s : Side) :
    eval 0 ((zeroRows s).map (markLeft p l w)).prod = delayWeight p w s := by
  rw [eval_multiset_prod,Multiset.map_map,delayWeight,widths,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun _ _ => left_zero _ _ _ _)

lemma high_delay (p : ℕ) (h : above p s) : delayWeight p w s = w^(zeroRows s).card := by
  have e : (widths s).map (indicator p w) = (widths s).map (fun _ => w) := by
    apply Multiset.map_congr rfl
    intro n hn
    obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hn
    exact ite_eq_left (h _ hc)
  rw [delayWeight,e,Multiset.map_const',Multiset.prod_replicate,zero_widths]

lemma active_delay (hp : 0<p) (h : positive t ≠ 0) :
    (markSideL p l w t).coeff 1 =
      l^(direct t).card*delayTerm p l w (positive t)*delayWeight p w t := by
  rw [markSideL,linear_product,linear_product,eval_mul,eval_mul,eval_pow,eval_pow,
    eval_add,eval_one,eval_X,add_zero,one_pow,bright_zero l w p h,dark_weight]
  simp [selector,hp.ne',delayTerm]

lemma Singular.delay_equal (m : Singular s t u v) (hp : 0<p) (h : positive t ≠ 0)
    (a : State.above p s) (b : State.above p u) (c : positive t=positive v) :
    w*w^(zeroRows s).card*(markSideL p l w t).coeff 1 =
      w*w^(zeroRows u).card*(markSideL p l w v).coeff 1 := by
  have e := congrArg (fun l => (l.map (indicator p w)).prod) (packet_weights m.compare m.lit)
  simp only [Multiset.map_add,Multiset.prod_add] at e
  change delayWeight p w s * delayWeight p w t = delayWeight p w u * delayWeight p w v at e
  rw [high_delay w p a,high_delay w p b] at e
  rw [active_delay l w hp h,active_delay l w hp (m.bright h),c,m.direct_size]
  linear_combination w*l^(direct v).card*delayTerm p l w (positive v)*e

lemma bare_payload (a : above (p+1) s) :
    payload p l (zeroRows s)=0 := by
  apply Multiset.map_eq_zero.mpr
  apply Multiset.eq_zero_of_forall_notMem
  intro c hc
  obtain ⟨hc,e⟩ := Multiset.mem_filter.mp hc
  have := a c hc
  omega

lemma fall_read (a : above (p+1) s) (h : rich l s) (k : rich l t) :
    Reads (fun w => fall p l w s*w^(zeroRows s).card*visibleR p l w t)
      (payload p l (zeroRows s+zeroRows t)) := by
  rw [payload_add,bare_payload l a]
  simpa only [add_zero,fall] using
    ((reads_linear (sub_pos.mpr h.hi) (next_nonnegative l p h)).mul
      (reads_power (zeroRows s).card)).mul (reads_selected p k)

lemma Singular.smaller (m : Singular s t u v) (hp : 0<p) (h : positive t ≠ 0)
    (a : State.above (p+1) s) (c : positive t=positive v) :
    group (zeroRows s+zeroRows t) p = group (zeroRows u+zeroRows v) p := by
  have b := (m.above h _).mp a
  obtain ⟨l,hs,ht,hu,hv,k⟩ := sampling s t u v
  apply sample_rows k
  apply (fall_read l a hs ht).equal (fall_read l b hu hv)
  intro w
  have e := congrArg (fun f : Uni => w*f.coeff 1) (filter_eq p l w m.compare m.lit hp hs.1)
  rw [lower_roof l w a hp m.es _ (active_short h _),
    lower_roof l w b hp m.eu _ (active_short (m.bright h) _),
    m.delay_equal l w hp h a.weaken b.weaken c] at e
  exact add_right_cancel e

end D7.State
end

-- Original module D7.StateDeepLayer
/-!
# The next coefficient two widths below a minimum

When no zero row on the bare side has width p or p+1, the two dark
products there agree through first order. The remaining part of the
unselected product can be taken over the union of the zero rows.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def allLeft (p : ℕ) (l w : ℚ) (A : Multiset Row) := (A.map (markLeft p l w)).prod
def allRight (p : ℕ) (l w : ℚ) (A : Multiset Row) := (A.map (piece p l w)).prod
def lowHead (p : ℕ) (l w : ℚ) (d : Row) :=
  selector p l w ^ d.card * (1+X)^d.sum

variable {p : ℕ} (l w : ℚ) {s t u v : Side}

lemma deep_side (hp : 0<p) (hw : w ≠ 0) (a : above (p+2) s) (b : effective s=0) :
    eval 0 (markSum p l w s)=0 ∧
    eval 0 (markSideR p l w s)=eval 0 (markSideL p l w s) ∧
    (markSum p l w s).coeff 1 =
      (l-Trunk.leaves s)*eval 0 (markSideR p l w s) ∧
    (markSideR p l w s).coeff 1 =
      (markSideL p l w s).coeff 1+Trunk.leaves s*eval 0 (markSideL p l w s) := by
  obtain ⟨i,j,g⟩ := bare_sum l w a.weaken hp b
  have z : eval 0 (markSideL p l w s) = w^(zeroRows s).card := by
    rw [mark_side_low _ _ _ hp,visibleL,ite_eq_left
      (show tall p s from ⟨(bare_parts b).2,a.weaken.weaken⟩),
      (bare_parts b).1,Multiset.card_zero,pow_zero,one_mul]
  rw [fall,next_absent l a,sub_zero,mul_comm (l-Trunk.leaves s),mul_assoc] at g
  have k := mul_left_cancel₀ hw g
  have q : (markV l).coeff 1 = l := by
    rw [markV,coeff_sub,linear_product,coeff_one]
    simp
  refine ⟨i,j.trans z.symm,by rw [j,k],?_⟩
  rw [markSum,coeff_add,linear_product,q,j,show eval 0 (markV l)= -1 by simp [markV]] at k
  rw [z]
  linear_combination -k

lemma deep_left (p : ℕ) (b : effective s=0) (q : positive t=0) :
    markSideL p l w s*markSideL p l w t =
      lowHead p l w (direct t) * allLeft p l w (zeroRows s+zeroRows t) := by
  simp only [markSideL,(bare_parts b).1,(bare_parts b).2,q,Multiset.map_zero,
    Multiset.prod_zero,Multiset.card_zero,Multiset.sum_zero,pow_zero,one_mul,mul_one,
    lowHead,allLeft,Multiset.map_add,Multiset.prod_add]
  ring

lemma deep_right (p : ℕ) (b : effective s=0) (q : positive t=0) :
    visibleR p l w s*visibleR p l w t =
      residue l (direct t)*allRight p l w (zeroRows s+zeroRows t) := by
  rw [visibleR,visibleR,bare_bright b]
  simp only [brightLoss,unpadded,q,Multiset.map_zero,Multiset.prod_zero,one_mul,mul_one,
    allRight,Multiset.map_add,Multiset.prod_add]
  ring

lemma deep_roof (hp : 0<p) (hw : w ≠ 0) (a : above (p+2) s)
    (b : effective s=0) (q : positive t=0) :
    (markRoof p l w s t).coeff 1 =
      (l-Trunk.leaves s)*residue l (direct t)*allRight p l w (zeroRows s+zeroRows t) +
      Trunk.leaves s*eval 0 (lowHead p l w (direct t)*allLeft p l w (zeroRows s+zeroRows t)) +
      (lowHead p l w (direct t)*allLeft p l w (zeroRows s+zeroRows t)).coeff 1 := by
  obtain ⟨i,j,g,k⟩ := deep_side l w hp hw a b
  rw [mul_assoc (l-Trunk.leaves s),←deep_right l w p b q,←deep_left l w p b q,
    ←mark_side_high _ _ _ hp,←mark_side_high _ _ _ hp,markRoof,coeff_add,
    linear_product,linear_product,linear_product,eval_mul,i,g,j,k]
  ring

end D7.State
end

-- Original module D7.StateDeepPairs
/-!
# Comparing the first coefficients of the unselected products

Pair equal smaller rows and pair all remaining rows by width.
The shape-dependent first coefficient at width p is minus λ times
the loss. A smaller row makes the entire correction vanish.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (group)

def pairedAt (p : ℕ) (c d : Row) := c.card=d.card ∧ (c.card<p → c=d)
def atLoss (p : ℕ) (l : ℚ) (c : Row) := if c.card=p then cutLoss l c else 0
def sumLoss (p : ℕ) (l : ℚ) (A : Multiset Row) := (A.map (atLoss p l)).sum

variable (l w : ℚ) {p : ℕ} {c d : Row} {A B : Multiset Row}

lemma base_terminal (hp : 0<p) (c : Row) :
    eval 0 (terminalProd (markB p l w) (1+X) c) = 1 ∧
      (terminalProd (markB p l w) (1+X) c).coeff 1 = c.card*l := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,coeff_one]
  | cons i c ih =>
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,
      eval_mul,linear_product,ih.1,ih.2,coeff_add,coeff_one,linear_product,
      markB,coeff_X_mul _ 0,coeff_zero_eq_eval_zero,Multiset.card_cons]
    simp [selector,hp.ne']
    ring

lemma star_first (hp : 0<p) (c : Row) :
    (markStar p l w c).coeff 1 = w*(1+c.card*l) := by
  rw [markStar,linear_product,linear_product,(base_terminal l w hp c).1,
    (base_terminal l w hp c).2,coeff_add,coeff_one,coeff_C,coeff_X]
  simp
  ring

lemma low_first (hp : 0<p) (h : p≤c.card) :
    (markLeft p l w c).coeff 1 = w*(1+c.card*l)+
      (if c.card=p then l^(p+1) else 0) - l*atLoss p l c := by
  rw [markLeft,Nat.sub_eq_zero_of_le h,pow_zero,one_mul,coeff_add,star_first _ _ hp,
    coeff_X_pow_mul',atLoss]
  have zero : eval 0 (selector p l w) = l := by simp [selector,hp.ne']
  by_cases e : c.card=p
  · rw [ite_eq_left e,ite_eq_left e,e,Nat.sub_self,ite_eq_left (by decide : 0≤1),
      Nat.sub_zero,mul_assoc,coeff_X_mul _ 0,coeff_zero_eq_eval_zero,eval_mul,zero,
      lens_at,cutLoss,e,pow_succ]
    ring
  rw [ite_eq_right e,ite_eq_right e]
  by_cases g : c.card-p≤1
  · rw [ite_eq_left g,show 1-(c.card-p)=0 by omega,coeff_zero_eq_eval_zero]
    simp
  rw [ite_eq_right g]
  ring

lemma paired_low (hp : 0<p) (h : pairedAt p c d) :
    eval 0 (markLeft p l w c)=eval 0 (markLeft p l w d) ∧
    w*((markLeft p l w c).coeff 1-(markLeft p l w d).coeff 1) =
      l*(atLoss p l d-atLoss p l c)*eval 0 (markLeft p l w c) := by
  refine ⟨by rw [left_zero,left_zero,h.1],?_⟩
  by_cases e : p≤c.card
  · rw [low_first _ _ hp e,low_first _ _ hp (e.trans_eq h.1),
      left_zero,ite_eq_left e,h.1]
    ring
  rw [h.2 (lt_of_not_ge e)]
  ring

lemma paired_first (hp : 0<p) (h : Multiset.Rel (pairedAt p) A B) :
    eval 0 (allLeft p l w A)=eval 0 (allLeft p l w B) ∧
    w*((allLeft p l w A).coeff 1-(allLeft p l w B).coeff 1) =
      l*(sumLoss p l B-sumLoss p l A)*eval 0 (allLeft p l w A) := by
  induction h with
  | zero => simp [allLeft,sumLoss]
  | @cons c d A B e _ ih =>
    obtain ⟨j,k⟩ := paired_low l w hp e
    simp only [allLeft,sumLoss,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,
      linear_product,eval_mul] at ih ⊢
    rw [←j,←ih.1]
    refine ⟨rfl,?_⟩
    linear_combination eval 0 (markLeft p l w c)*ih.2 +
      eval 0 ((A.map (markLeft p l w)).prod)*k

lemma pair_sizes (e : A.map Multiset.card = B.map Multiset.card)
    (lo : ∀ q, q<p → group A q=group B q) : Multiset.Rel (pairedAt p) A B := by
  let q := fun c : Row => c.card<p
  have small : A.filter q=B.filter q := by
    apply Multiset.ext.mpr
    intro c
    rw [Multiset.count_filter,Multiset.count_filter]
    split
    next h =>
      have k := congrArg (Multiset.count c) (lo c.card h)
      simpa only [group,Multiset.count_filter,ite_true] using k
    rfl
  have big : ((A.filter fun c => ¬q c).map Multiset.card) =
      ((B.filter fun c => ¬q c).map Multiset.card) := by
    rw [←Multiset.filter_add_not q A,←Multiset.filter_add_not q B,
      Multiset.map_add,Multiset.map_add,small] at e
    exact add_left_cancel e
  rw [←Multiset.rel_eq,Multiset.rel_map_left,Multiset.rel_map_right] at big
  rw [←Multiset.filter_add_not q A,←Multiset.filter_add_not q B]
  exact ((Multiset.rel_eq.mpr small).mono (fun _ _ _ _ h => ⟨congrArg _ h,fun _ => h⟩)).add
    (big.mono fun _ hi _ _ h => ⟨h,fun t => ((Multiset.mem_filter.mp hi).2 t).elim⟩)

end D7.State
end

-- Original module D7.StateDeepMarker
/-!
# The marker comparison for smaller widths

At a width with no smaller child, compare the next-to-leading
coefficients of the monic marker products. Their multiplier is
strictly smaller than λ^(d+1). This forces equality of the sums of
losses before any of the individual losses are known.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (group)

variable {l w : ℚ} {p : ℕ} {A B : Multiset Row} {s t u v : Side}

lemma lowHead_at (hp : 0<p) (l w : ℚ) (d : Row) :
    eval 0 (lowHead p l w d) = l^d.card := by simp [lowHead,selector,hp.ne']

lemma Singular.zero_profile (m : Singular s t u v) :
    (zeroRows s+zeroRows t).map Multiset.card = (zeroRows u+zeroRows v).map Multiset.card := by
  rw [Multiset.map_add,Multiset.map_add]
  exact packet_weights m.compare m.lit

lemma deep_multiplier (a : rich l s) (b : rich l t) (hs : Trunk.leaves s≠0) :
    0 < (l-Trunk.leaves s)*residue l (direct t) ∧
      (l-Trunk.leaves s)*residue l (direct t) < l^((direct t).card+1) := by
  have h : 0<residue l (direct t) :=
    rational_prod_pos _ _ (fun i hi => sub_pos.mpr (b.2.2.1 i hi))
  have k : residue l (direct t) ≤ l^(direct t).card := by
    by_cases d : direct t=0
    · simp [residue,d]
    exact (b.direct d).2.le
  exact ⟨mul_pos (sub_pos.mpr a.hi) h,by
    rw [pow_succ']
    exact (mul_lt_mul_of_pos_right (sub_lt_self _
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs))) h).trans_le
        (mul_le_mul_of_nonneg_left k a.1.le)⟩

lemma Singular.deep_value (m : Singular s t u v) (h : positive t=0)
    (d : direct t=direct v) (g : Trunk.leaves s=Trunk.leaves u)
    (hp : 0<p) (a : State.above (p+2) s) (b : State.above (p+2) u)
    (k : Multiset.Rel (pairedAt p) (zeroRows s+zeroRows t) (zeroRows u+zeroRows v))
    (hl : 0<l) (hw : w ≠ 0) :
    (l-Trunk.leaves s)*residue l (direct t)*
      (w*(allRight p l w (zeroRows s+zeroRows t)-allRight p l w (zeroRows u+zeroRows v))) =
      l^((direct t).card+1)*
        (sumLoss p l (zeroRows s+zeroRows t)-sumLoss p l (zeroRows u+zeroRows v))*
          eval 0 (allLeft p l w (zeroRows s+zeroRows t)) := by
  obtain ⟨i,j⟩ := paired_first l w hp k
  have e := congrArg (fun f : Uni => f.coeff 1) (filter_eq p l w m.compare m.lit hp hl)
  rw [deep_roof l w hp hw a m.es h,deep_roof l w hp hw b m.eu (m.quiet h),←d,←g,
    eval_mul,eval_mul,linear_product,linear_product,lowHead_at hp,←i] at e
  rw [pow_succ]
  linear_combination w*e - l^(direct t).card*j

lemma mark_high_all (a : ∀ c ∈ A, p≤c.card) (l w : ℚ) :
    eval 0 (allLeft p l w A)=w^A.card ∧
    allRight p l w A=eval w (RowRec.product (A.map (atLoss p l))) := by
  have g : A.map (eval 0 ∘ markLeft p l w) = A.map (fun _ => w) :=
    Multiset.map_congr rfl fun c hc => (left_zero _ _ _ c).trans (ite_eq_left (a c hc))
  rw [allLeft,eval_multiset_prod,Multiset.map_map,g,Multiset.map_const',Multiset.prod_replicate]
  refine ⟨rfl,?_⟩
  rw [allRight,RowRec.product,eval_multiset_prod,Multiset.map_map,Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro c hc
  simp only [Function.comp_apply,eval_add,eval_X,eval_C,piece,ite_eq_right (a c hc).not_gt,
    atLoss]
  split <;> simp

lemma mark_low_some (a : ¬∀ c ∈ A, p≤c.card) (l w : ℚ) :
    eval 0 (allLeft p l w A) = 0 := by
  push Not at a
  obtain ⟨c,hc,g⟩ := a
  rw [allLeft,eval_multiset_prod,Multiset.map_map]
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr
    ⟨c,hc,(left_zero p l w _).trans (ite_eq_right g.not_ge)⟩)

lemma marker_second (l : ℚ) (p : ℕ) (A : Multiset Row) (a : 0<A.card) :
    (X*RowRec.product (A.map (atLoss p l))).coeff A.card = sumLoss p l A := by
  let m := A.map (atLoss p l)
  have e : m.card=A.card := Multiset.card_map _ _
  have k := RowRec.product_coeff m (A.card-1) (by omega)
  rw [show m.card-(A.card-1)=1 by omega] at k
  have i := coeff_X_mul (RowRec.product m) (A.card-1)
  rw [Nat.sub_add_cancel a,k] at i
  rw [i]
  simp [m,sumLoss,Multiset.esymm,Multiset.powersetCard_one,Multiset.map_map]

lemma marker_equal {x y : ℚ} (xy : x < y) (ha : 0<A.card)
    (a : ∀ c ∈ A, p≤c.card) (b : ∀ c ∈ B, p≤c.card)
    (n : A.card=B.card)
    (e : ∀ w : ℚ, w≠0 → x*(w*(allRight p l w A-allRight p l w B)) =
      y*(sumLoss p l A-sumLoss p l B)*eval 0 (allLeft p l w A)) :
    sumLoss p l A=sumLoss p l B := by
  have g : C x*(X*RowRec.product (A.map (atLoss p l))-X*RowRec.product (B.map (atLoss p l))) =
      C (y*(sumLoss p l A-sumLoss p l B))*X^A.card := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro w hw
    have k := e w (show 0<w from hw).ne'
    rw [(mark_high_all a _ _).1,(mark_high_all a _ _).2,(mark_high_all b _ _).2,mul_sub w] at k
    change eval w _ = eval w _
    rw [eval_mul,eval_mul,eval_C,eval_C,eval_X_pow,eval_sub,eval_mul,eval_mul,eval_X]
    exact k
  have i := congrArg (fun f : Uni => f.coeff A.card) g
  rw [coeff_C_mul,coeff_sub,marker_second _ _ A ha,
    coeff_C_mul_X_pow,ite_eq_left rfl,n,marker_second _ _ B (ha.trans_eq n)] at i
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (x-y)*(sumLoss p l A-sumLoss p l B)=0 by
    linear_combination i)).resolve_left (sub_ne_zero.mpr xy.ne))

end D7.State
end

-- Original module D7.StateDeepRecover
/-!
# Recovering all smaller widths on a quiet opposite side

Induct in increasing width. For a nonminimal width, a smaller row
kills the unmatched first coefficient. For the minimum use the
next-to-leading marker coefficient instead.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial
open RowRec (group)

variable {s t u v : Side} {l : ℚ} {p : ℕ} {A B : Multiset Row}

lemma Reads.equal_pos {f g : ℚ → ℚ} {a b : Multiset ℚ} (h : Reads f a) (k : Reads g b)
    (e : ∀ w, 0<w → f w=g w) : a=b := by
  apply h.equal k
  obtain ⟨x,U,_,_,hi⟩ := h
  obtain ⟨y,V,_,_,hj⟩ := k
  have q : C x * RowRec.product U = C y * RowRec.product V := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro w hw
    change eval w _ = eval w _
    rw [eval_mul,eval_mul,eval_C,eval_C,←hi,←hj,e w hw]
  intro w
  have u := congrArg (eval w) q
  rw [eval_mul,eval_mul,eval_C,eval_C] at u
  exact (hi w).trans (u.trans (hj w).symm)

lemma no_width_zero (s t : Side) : group (zeroRows s+zeroRows t) 0=0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro c h
  obtain ⟨hc,g⟩ := Multiset.mem_filter.mp h
  exact (valid_joint _ _ _ hc).1.ne g

lemma above_all {s t : Side} (h : ∀ c ∈ zeroRows s+zeroRows t, p≤c.card) :
    above p s ∧ above p t :=
  ⟨fun _ e => h _ (Multiset.mem_add.mpr (.inl e)),fun _ e => h _ (Multiset.mem_add.mpr (.inr e))⟩

lemma all_large (e : A.map Multiset.card=B.map Multiset.card)
    (h : ∀ c ∈ A, p≤c.card) : ∀ c ∈ B, p≤c.card := by
  intro c hc
  have k : c.card ∈ A.map Multiset.card := by rw [e];exact Multiset.mem_map.mpr ⟨_,hc,rfl⟩
  obtain ⟨d,hd,n⟩ := Multiset.mem_map.mp k
  rw [←n]
  exact h d hd

lemma Singular.deep_step (m : Singular s t u v) (h : positive t=0)
    (d : direct t=direct v) (g : Trunk.leaves s=Trunk.leaves u)
    (hp : 0<p) (a : State.above (p+2) s) (b : State.above (p+2) u)
    (k : Multiset.Rel (pairedAt p) (zeroRows s+zeroRows t) (zeroRows u+zeroRows v)) :
    group (zeroRows s+zeroRows t) p=group (zeroRows u+zeroRows v) p := by
  obtain ⟨l,hs,ht,hu,hv,sep⟩ := sampling s t u v
  apply sample_rows sep
  have left (c : Row) (hc : c ∈ zeroRows s+zeroRows t) :=
    (Multiset.mem_add.mp hc).elim hs.loss ht.loss
  have right (c : Row) (hc : c ∈ zeroRows u+zeroRows v) :=
    (Multiset.mem_add.mp hc).elim hu.loss hv.loss
  apply (reads_pieces p left).equal_pos (reads_pieces p right)
  intro w hw
  have e := m.deep_value h d g hp a b k hs.1 hw.ne'
  obtain ⟨nz,lt⟩ := deep_multiplier hs ht m.lit.1
  have z : (sumLoss p l (zeroRows s+zeroRows t)-sumLoss p l (zeroRows u+zeroRows v))*
      eval 0 (allLeft p l w (zeroRows s+zeroRows t)) = 0 := by
    by_cases f : ∀ c ∈ zeroRows s+zeroRows t, p≤c.card
    · have n : (zeroRows s+zeroRows t).card=(zeroRows u+zeroRows v).card := by
        simpa only [Multiset.card_map] using congrArg Multiset.card m.zero_profile
      have pos : 0<(zeroRows s+zeroRows t).card := by
        rw [Multiset.card_add]
        exact Nat.add_pos_left (Multiset.card_pos.mpr m.ds) _
      have q := marker_equal lt pos f (all_large m.zero_profile f) n
        (fun _ h0 => m.deep_value h d g hp a b k hs.1 h0)
      rw [q,sub_self,zero_mul]
    rw [mark_low_some f,mul_zero]
  rw [mul_assoc (l^_),z,mul_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left nz.ne')).resolve_left hw.ne')

theorem Singular.deep_recover (m : Singular s t u v) (h : positive t=0)
    (d : direct t=direct v) (g : Trunk.leaves s=Trunk.leaves u)
    (p : ℕ) (hp : 0<p) (a : State.above (p+2) s) (b : State.above (p+2) u) :
    group (zeroRows s+zeroRows t) p=group (zeroRows u+zeroRows v) p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    apply m.deep_step h d g hp a b
    apply pair_sizes m.zero_profile
    intro q hq
    by_cases k : q=0
    · rw [k,no_width_zero,no_width_zero]
    exact ih q hq (Nat.pos_of_ne_zero k)
      (fun c hc => (Nat.add_le_add_right hq.le 2).trans (a c hc))
      (fun c hc => (Nat.add_le_add_right hq.le 2).trans (b c hc))

end D7.State
end
