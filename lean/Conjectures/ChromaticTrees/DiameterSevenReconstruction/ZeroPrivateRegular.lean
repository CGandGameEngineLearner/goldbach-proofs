import Conjectures.ChromaticTrees.DiameterSevenReconstruction.SingleAt
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroPairRecover

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroPrivateArm
/-!
# The first surviving term of an isolated zero centre

The ordinary leading closure is zero. Keep its exact factor of the
scale, and read the quotient at the origin. Every positive neighbour
then contributes the coordinate of its own label, whether it is a
direct terminal or carries a row of terminals.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.Hub

def privateList (s : Trunk.Side) : Row := s.map label

variable {K : Type} [CommRing K] (x : ℕ → K)

def scaleMoments := (C : Polynomial K →+* Polynomial (Polynomial K)) ∘ ladder x
def scaledArm (s : Trunk.Side) := arm X (C X) (scaleMoments x) s
def scaledLimb (b : Limb) := sitting X (C X) (scaleMoments x) (tag b)
def scaledClose := Hub.phi X (C X) (scaleMoments x)

lemma scale_drop : dropScale ∘ scaleMoments x = ladder x := drop_y x

lemma scaled_down (b : Limb) :
    (scaledLimb x b).map dropScale = X^label b * C (base (ladder x) (row b)) := by
  rw [scaledLimb,sitting,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    base_term _ _ _ _ drop_X,scale_drop]
  rfl

lemma drop_limb {b : Limb} (hb : label b ≠ 0) :
    dropScale (scaledClose x (scaledLimb x b)) = localMass (ladder x) b := by
  rw [scaledClose,kill_t _ _ _ _ drop_X,scaled_down,scale_drop,mul_comm,Hub.scalar,Hub.psi,
    phi_power _ _ _ hb,localMass,rate,ite_eq_right hb,mul_comm]

lemma drop_arm {s : Trunk.Side} (h : Seat.Isolated s) :
    (scaledArm x s).map dropScale = C (unheaded (ladder x) s) := by
  change (arm X (C X) (C ∘ ladder x) s).map dropScale = _
  rw [rising_arm,peak,h.1,h.2]
  simp [RowRec.full,RowRec.product]

lemma scale_arm_cons {b : Limb} (hb : label b ≠ 0) (s : Trunk.Side) :
    scaledArm x (b ::ₘ s) = (C (scaledClose x (scaledLimb x b)) +
      C (X : K[X][X]) * edgeVar (C (X : Polynomial K)) * scaledLimb x b) * scaledArm x s := by
  rw [scaledArm,arm,Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,attached,
    ite_eq_right (show (tag b).1 ≠ 0 from hb)]
  rfl

lemma drop_extra {b : Limb} (hb : label b ≠ 0) {s : Trunk.Side} (h : Seat.Isolated s) :
    dropScale (scaledClose x (edgeVar (C (X : Polynomial K)) * scaledLimb x b * scaledArm x s)) =
      localMass (ladder x) b * unheaded (ladder x) s * C (x (label b)) := by
  rw [scaledClose,kill_t _ _ _ _ drop_X,Polynomial.map_mul,Polynomial.map_mul,scaled_down,
    drop_arm x h,scale_drop]
  have ev : (edgeVar (C (X : Polynomial K))).map dropScale = edgeVar (X:Polynomial K) := by
    rw [edgeVar,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,drop_C]
    rfl
  rw [ev,show edgeVar (X:Polynomial K)*(X^label b*C (base (ladder x) (row b))) *
      C (unheaded (ladder x) s) =
      C (base (ladder x) (row b)*unheaded (ladder x) s)*shifted X (label b) by
        rw [map_mul,shifted]; ring,
    Hub.scalar,psi_shift _ _ _ (follow_ladder x) (Nat.pos_of_ne_zero hb),
    localMass,rate,ite_eq_right hb,Function.comp_apply]
  ring

lemma isolated_tail {b : Limb} {s : Trunk.Side} (h : Seat.Isolated (b ::ₘ s)) :
    Seat.Isolated s := by
  have hb := all_bright h b (Multiset.mem_cons_self ..)
  obtain ⟨a,e⟩ := h
  have hn : b≠0 := by intro k;subst b;exact hb (by simp [label])
  refine ⟨by simpa [leaves,hn,Ne.symm hn] using a,?_⟩
  by_cases k : row b=0 <;> simpa [zeroRows,children,k,hb] using e

end D7.Zero
end

-- Original module D7.ZeroPrivateHead
/-!
# A positive head shared by every isolated zero

When the central edge is cut the new row contributes its shifted
linear form. The retained edge supplies the missing open variable.
Together these give the ordinary single-head transform on the new
row and all the zero children of the opposite centre.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.Hub

variable {K : Type} [CommRing K] (x : ℕ → K) {s t u v : Trunk.Side}

lemma private_close (h : Seat.Isolated s) :
    ∃ p : K[X][X], scaledClose x (scaledArm x s) = X*p ∧
      dropScale p = unheaded (ladder x) s * (X+C (RowRec.form x (privateList s))) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨C X,?_,?_⟩
    · simp [scaledArm,arm,scaledClose,phi_one]
    simp [drop_C,privateList,RowRec.form,unheaded]
  | cons b s ih =>
    have hb := all_bright h b (Multiset.mem_cons_self ..)
    have hs := isolated_tail h
    obtain ⟨p,hp,he⟩ := ih hs
    refine ⟨scaledClose x (scaledLimb x b)*p +
      scaledClose x (edgeVar (C (X:K[X]))*scaledLimb x b*scaledArm x s),?_,?_⟩
    · rw [scale_arm_cons x hb,add_mul,map_add,Hub.scalar,hp,
        mul_assoc (C (X : K[X][X])) (edgeVar (C (X:K[X]))),
        mul_assoc (C (X : K[X][X])) (_ * _),Hub.scalar]
      ring
    rw [map_add,map_mul,drop_limb x hb,he,drop_extra x hb hs]
    simp only [unheaded,Multiset.map_cons,Multiset.prod_cons,privateList,RowRec.form,
      Multiset.sum_cons,map_add]
    ring

def jointRows (s t : Trunk.Side) := privateList s ::ₘ zeroRows t

lemma private_peak (s t : Trunk.Side) :
    (X+C (C (RowRec.form x (privateList s)))) * peak (C ∘ x) t =
      X^leaves t * (RowRec.full x (jointRows s t)).map C := by
  rw [Hub.map_full]
  simp only [peak,jointRows,RowRec.full,Multiset.map_cons,RowRec.product_cons,map_form]
  ring

lemma private_eval (s : Trunk.Side) (h : leaves t≠0) :
    Hub.psi (ladder x) ((X+C (C (RowRec.form x (privateList s)))) * peak (C ∘ x) t) =
      rate (ladder x) (leaves t) * RowRec.F (leaves t) x (jointRows s t) := by
  rw [private_peak,positive_eval _ (Nat.pos_of_ne_zero h),rate,ite_eq_right h,RowRec.F]

lemma private_combination (a : K) (B : K[X][X]) :
    (X+C a) * Hub.psi (ladder x) B + Hub.psi (ladder x) (edgeVar X*B) =
      Hub.psi (ladder x) ((X+C (C a))*B) := by
  rw [←Hub.scalar,←map_add]
  apply congrArg
  rw [edgeVar,map_add]
  ring

lemma private_order (hs : Seat.Isolated s) (ht : leaves t ≠ 0) :
    ∃ w : K[X][X], ordered x s t = X*w ∧
      dropScale w = mass (ladder x) s * mass (ladder x) t *
        RowRec.F (leaves t) x (jointRows s t) := by
  obtain ⟨p,hp,he⟩ := private_close x hs
  refine ⟨p * scaledClose x (scaledArm x t) +
    scaledClose x (edgeVar (C (X:K[X])) * scaledArm x s * scaledArm x t),?_,?_⟩
  · change scaledClose x (scaledArm x s)*scaledClose x (scaledArm x t)+X*_ = _
    rw [hp,mul_add,mul_assoc]
    rfl
  rw [map_add,map_mul,he,scaledClose,kill_t _ _ _ _ drop_X,kill_t _ _ _ _ drop_X,
    scale_drop,Polynomial.map_mul,Polynomial.map_mul,drop_arm x hs,
    show (scaledArm x t).map dropScale = _ from rising_arm x t,
    show (edgeVar (C (X:K[X]))).map dropScale = edgeVar (X:K[X]) by
      rw [edgeVar,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,drop_C];rfl,
    Hub.scalar]
  let U := unheaded (ladder x) s
  let V := unheaded (ladder x) t
  have a : edgeVar (X:K[X]) * C U * (C V * peak (C ∘ x) t) =
      C (U*V) * (edgeVar X * peak (C ∘ x) t) := by rw [map_mul];ring
  rw [a,Hub.scalar,mass,mass,rate,ite_eq_left hs.1]
  have eq := (private_combination x (RowRec.form x (privateList s)) (peak (C ∘ x) t)).trans
    (private_eval x s ht)
  unfold U V
  linear_combination unheaded (ladder x) s * unheaded (ladder x) t * eq

end D7.Zero
end

-- Original module D7.ZeroPrivateRows
/-!
# Recovering the marked head and the unmarked row multiset

The zero centre contributes one private row even though it has no
zero neighbour. The unknown-head theorem applies as soon as the
positive centre also has a zero child. With just one zero vertex the
positive centre and the private neighbours occur together instead.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

structure Quiet (s t u v : Trunk.Side) : Prop extends Single.One s t u v where
  empty : zeroRows s=0
  empty' : zeroRows u=0

variable {s t u v : Trunk.Side}

lemma quiet_from (e : Single.One s t u v) (hs : zeroRows s=0) : Quiet s t u v := by
  have n : nu s t=0 := (nu_zero s t).mpr
    ⟨.inr e.lit,fun _ => by simp [widths,hs],fun h => (e.lit h).elim⟩
  have hw := ((nu_zero u v).mp (e.trees.nu_eq.symm.trans n)).2.1 e.bare'
  exact ⟨e,hs,State.width_empty hw⟩

lemma Quiet.left (m : Quiet s t u v) : Seat.Isolated s := ⟨m.bare,m.empty⟩
lemma Quiet.symm (m : Quiet s t u v) : Quiet u v s t := ⟨m.toOne.symm,m.empty',m.empty⟩

lemma Quiet.widths (m : Quiet s t u v) :
    degree s ::ₘ Trunk.widths t = degree u ::ₘ Trunk.widths v := by
  have h := m.trees.weights
  rw [config_pool,config_pool] at h
  simpa [zside,zhead,m.bare,m.bare',m.lit,m.lit',Trunk.widths,m.empty,m.empty',
    Multiset.singleton_add] using h

lemma Quiet.counts (m : Quiet s t u v) :
    (zeroRows t).card=(zeroRows v).card := by
  have h := congrArg Multiset.card m.widths
  simpa only [Multiset.card_cons,Nat.succ.injEq,zero_widths] using h

lemma Quiet.full_eq (m : Quiet s t u v) (x : ℕ → RowRec.Poly) :
    RowRec.F (leaves t) x (jointRows s t) = RowRec.F (leaves v) x (jointRows u v) := by
  have h : Hub.bareCount s t=Hub.bareCount u v := by
    simp [Hub.bareCount,Hub.nullity,m.bare,m.bare',m.lit,m.lit']
  obtain ⟨p,hp,he⟩ := private_order x m.left m.lit
  obtain ⟨q,hq,hk⟩ := private_order x m.symm.left m.lit'
  have e := Hub.ordered_eq x m.trees h
  rw [hp,hq] at e
  have k := congrArg Hub.dropScale (mul_left_cancel₀ Polynomial.X_ne_zero e)
  rw [he,hk,Hub.mass_invariant _ m.trees] at k
  have hn := Hub.mass_ne (Hub.ladder x) (Hub.nonzero_ladder x)
  exact mul_left_cancel₀ (mul_ne_zero (hn u) (hn v)) k

lemma private_size (s : Trunk.Side) (h : leaves s=0) : (privateList s).card = degree s := by
  rw [privateList,Multiset.card_map,Pure.card_full h]

lemma private_parts (s : Trunk.Side) (h : leaves s=0) :
    privateList s = direct s + (positive s).map Prod.fst + Multiset.replicate (zeroRows s).card 0 := by
  conv => lhs; rw [privateList,←Pure.active_full h,←split_active s,Multiset.map_add]
  have k : ((children s).map label) = (childData s).map Prod.fst := by
    rw [childData,Multiset.map_map];rfl
  rw [k,←split_children,Multiset.map_add,Multiset.map_map]
  simp [direct,Multiset.map_const',add_comm,add_left_comm]

lemma private_split (a : Seat.Isolated s) :
    privateList s = direct s + (positive s).map Prod.fst := by
  simp [private_parts s a.1,a.2]

lemma Quiet.read (m : Quiet s t u v) (h : zeroRows t ≠ 0) :
    leaves t=leaves v ∧ jointRows s t=jointRows u v := by
  apply RowRec.unknown_head _ _ m.full_eq
  · rw [jointRows,Multiset.card_cons]
    have := Multiset.card_pos.mpr h
    omega
  intro c hc
  rw [jointRows,Multiset.mem_cons] at hc
  rcases hc with rfl|hc
  · rw [private_size s m.bare]
    exact centre_positive m.trees.left
  exact zero_row_positive hc

end D7.Zero
end

-- Original module D7.ZeroPrivateScore
/-!
# The first variation at all the independent zero vertices

The ordinary positive type terms, the terminal labels and the zero
biases are removed using the actual comparison data. The remaining
score records the positive neighbours of the isolated centre and
the contributions of the other zero rows.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

def litKinds (s : Trunk.Side) := (positive s).map childType
def allLit (s t : Trunk.Side) := centreType t ::ₘ (litKinds s + litKinds t)
def allZero (s t : Trunk.Side) := degree s ::ₘ widths t

variable {s t u v : Trunk.Side}

lemma private_interior (hs : leaves s=0) (ht : leaves t≠0) :
    ((inner s t).filter fun p => p.2 ≠ 0) = allLit s t := by
  rw [inner,Multiset.filter_add,allChildren,Multiset.map_add,Multiset.filter_add,
    Trunk.positive_types,Trunk.positive_types]
  simp [centres,centreType,hs,ht,allLit,litKinds,Multiset.singleton_add,Multiset.filter_singleton]

lemma Quiet.all_lit (m : Quiet s t u v) : allLit s t=allLit u v := by
  rw [←private_interior m.bare m.lit,←private_interior m.bare' m.lit',m.trees.interior]

variable (y z g : ℚ)

def rateRatio (p : ℕ) := ratio y g p / y

def plainTerms (s : Trunk.Side) :=
  labelSum z (terminals s) + typeValue y z (litKinds s)

def darkCorrection (r : ℕ → ℚ) (c : Row) := (r c.card-1)*labelSum z c

def jointCorrection (r : ℕ → ℚ) (l : Multiset Row) :=
  (l.map (darkCorrection z r)).sum

def weightTerm (t : Trunk.Side) := y^degree t * z^leaves t

def dataScore (r : ℕ → ℚ) (s t : Trunk.Side) :=
  (r (degree s)-1)*centreSum y z s + jointCorrection z r (zeroRows t) +
    (((allZero s t).map r).prod-1) * weightTerm y z t

lemma lit_scores (l : Deck.Bag) :
    (l.map (litScore y z)).sum =
      labelSum z (l.map Prod.snd).sum + typeValue y z (l.map childType) := by
  induction l using Multiset.induction_on with
  | empty => simp [litScore,labelSum,typeValue]
  | cons a l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.map_cons,Multiset.sum_cons,
      label_sum_add,Multiset.map_cons,typeValue,typeValue,Multiset.map_cons,Multiset.sum_cons]
    unfold litScore State.labelsAt labelSum childType
    ring

lemma dark_scores (l : Multiset Row) :
    (l.map (darkScore y z g)).sum =
      labelSum z l.sum + biases y g (l.map Multiset.card) +
        jointCorrection z (rateRatio y g) l := by
  induction l using Multiset.induction_on with
  | empty => simp [labelSum,biases,jointCorrection]
  | cons c l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.sum_cons,label_sum_add,
      Multiset.map_cons,biases,biases,jointCorrection,jointCorrection,
      Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons]
    unfold darkScore darkCorrection rateRatio State.labelsAt labelSum
    ring

lemma regular_cost (s : Trunk.Side) :
    costs y z g s = plainTerms y z s + biases y g (widths s) +
      jointCorrection z (rateRatio y g) (zeroRows s) := by
  rw [costs,lit_scores,dark_scores,plainTerms,terminals,tip_split,label_sum_add,
    label_sum_add,litKinds,widths]
  unfold State.labelsAt labelSum
  ring

lemma centre_explicit (s : Trunk.Side) :
    centreSum y z s = labelSum z (direct s) + typeValue y z (litKinds s) := by
  rw [centre_value,neighbours_parts]
  simp [typeValue,litKinds,labelSum,Multiset.map_map,Function.comp_def,tipType]

lemma star_terms (l : Deck.Bag) :
    (l.map (starLit y z)).sum =
      labelSum z (l.map Prod.snd).sum + typeValue y z (l.map childType)/y := by
  induction l using Multiset.induction_on with
  | empty => simp [labelSum,typeValue]
  | cons a l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.map_cons,Multiset.sum_cons,
      label_sum_add,Multiset.map_cons,typeValue,typeValue,Multiset.map_cons,Multiset.sum_cons]
    unfold starLit State.labelsAt labelSum childType
    ring

lemma star_cost (h : zeroRows s=0) :
    State.thirdCost y z s =
      plainTerms y z s + (1/y-1) * centreSum y z s := by
  rw [State.thirdCost,star_terms,centre_explicit,plainTerms,terminals,tip_split,h,
    Multiset.sum_zero,zero_add,label_sum_add,litKinds]
  unfold State.labelsAt labelSum
  ring

end D7.Zero
end

-- Original module D7.ZeroPrivateVariation
/-!
# The first variation with one common positive neighbour

The independent zero vertices have the private rows just recovered by
the single-head transform. Treating all private neighbours as terminals
leaves only two terms: the selected positive head and the excess weight
of the actual positive children at the zero centre.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} (y z g : ℚ)

lemma isolated_cost (hy : 0<y) (hg : 0<g) (h : zeroRows s=0) :
    zeroContribution y z g s = bias y g (degree s) + plainTerms y z s +
      (rateRatio y g (degree s)-1)*centreSum y z s := by
  have hw : widths s=0 := by simp [widths,h]
  have hn := (normal_pos hy hg (degree s)).ne'
  rw [zeroContribution,regular_cost,star_cost y z h,h,hw,rateRatio,ratio]
  simp only [biases,jointCorrection,Multiset.map_zero,Multiset.sum_zero,add_zero]
  unfold normal at hn ⊢
  field_simp
  ring

lemma head_choice (hy : 0<y) (s t : Trunk.Side) :
    ratio y g (degree s)*choiceWeight y z g t/y =
      ((allZero s t).map (rateRatio y g)).prod*weightTerm y z t := by
  have e : degree t=effective t+(widths t).card := by rw [direct_total,effective];omega
  rw [allZero,Multiset.map_cons,Multiset.prod_cons,weightTerm,choiceWeight,e,pow_add,
    ratios,rateRatio]
  have k : ((widths t).map (rateRatio y g)).prod =
      ((widths t).map (ratio y g)).prod * (y⁻¹)^(widths t).card := by
    unfold rateRatio
    simp only [div_eq_mul_inv,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate]
  rw [k,inv_pow]
  field_simp

def commonPrivate (s t : Trunk.Side) :=
  labelSum z (terminals s + terminals t) + typeValue y z (allLit s t) + biases y g (allZero s t)

lemma score_total (hy : 0<y) (hg : 0<g) (h : zeroRows s=0) (t : Trunk.Side) :
    zeroContribution y z g s + oppositeContribution y z g s t =
      commonPrivate y z g s t + dataScore y z (rateRatio y g) s t := by
  rw [isolated_cost y z g hy hg h,oppositeContribution,regular_cost,head_choice y z g hy,
    commonPrivate,label_sum_add,allLit,allZero,dataScore,plainTerms,plainTerms]
  have e : (centreType t).1=degree t := rfl
  simp only [typeValue,biases,Multiset.map_cons,Multiset.sum_cons,Multiset.map_add,
    Multiset.sum_add,weightTerm,e,show (centreType t).2=leaves t from rfl,allZero]
  ring

lemma Quiet.data_score (m : Quiet s t u v) (hy : 0<y) (hg : 0<g)
    (he : y+g=z*(1+g)) :
    dataScore y z (rateRatio y g) s t = dataScore y z (rateRatio y g) u v := by
  have a : Trunk.widths s=0 := by simp [Trunk.widths,m.empty]
  have b : Trunk.widths u=0 := by simp [Trunk.widths,m.empty']
  have e := perturbed_eq m.trees y z g hg he
  rw [zero_variation y z g hy hg m.bare a m.lit,zero_variation y z g hy hg m.bare' b m.lit',
    score_total y z g hy hg m.empty,score_total y z g hy hg m.empty',m.widths] at e
  have f := flow_inj (mul_pos hy (denoms_pos hy hg _)) e
  have h : commonPrivate y z g s t = commonPrivate y z g u v := by
    rw [commonPrivate,commonPrivate,m.trees.tips,m.all_lit,allZero,allZero,m.widths]
  rw [h] at f
  exact add_left_cancel f

def excessTypes (s : Trunk.Side) :=
  ((positive s).map fun j => (y^j.2.card-1)*z^j.1).sum

lemma centre_excessTypes (h : Seat.Isolated s) :
    centreSum y z s = labelSum z (privateList s) + excessTypes y z s := by
  rw [centre_explicit,private_split h,label_sum_add,add_assoc]
  apply congrArg
  unfold typeValue litKinds excessTypes labelSum
  rw [Multiset.map_map,Multiset.map_map,←Multiset.sum_map_add]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro i _
  simp [childType]
  ring

def visibleScore (r : ℕ → ℚ) (s t : Trunk.Side) :=
  (r (degree s)-1)*excessTypes y z s + (((allZero s t).map r).prod-1) * weightTerm y z t

lemma private_split_score (r : ℕ → ℚ) (h : Seat.Isolated s) (t : Trunk.Side) :
    dataScore y z r s t = jointCorrection z r (jointRows s t) + visibleScore y z r s t := by
  rw [dataScore,centre_excessTypes y z h,visibleScore,jointRows,jointCorrection,jointCorrection,
    Multiset.map_cons,Multiset.sum_cons,darkCorrection,private_size s h.1]
  ring

lemma Quiet.visible_score (m : Quiet s t u v) (ht : zeroRows t≠0) (hy : 0<y) (hg : 0<g)
    (he : y+g=z*(1+g)) :
    visibleScore y z (rateRatio y g) s t = visibleScore y z (rateRatio y g) u v := by
  have k := m.data_score y z g hy hg he
  rw [private_split_score y z _ m.left,private_split_score y z _ m.symm.left,
    (m.read ht).2] at k
  exact add_left_cancel k

end D7.Zero
end

-- Original module D7.ZeroPrivateFree
/-!
# The case of a unique zero vertex

The incidence weight at the unique zero is nonzero. Its neighbours
include the opposite centre, without distinguishing that centre from
a positive child of the same type. This is precisely the input needed
by the marked-centre reconstruction.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

def kindGrid (l : Multiset Kind) : B := (l.map fun k => X^k.1*C ((X:R)^k.2)).sum

lemma grid_sample (l : Multiset Kind) (y z : ℚ) :
    atPair z y (kindGrid l) = typeValue y z l := by
  have h : atPair z y X=y := eval₂_X _ _
  have k (p : R) : atPair z y (C p)=eval z p := eval₂_C _ _
  simp [kindGrid,typeValue,map_multiset_sum,Multiset.map_map,h,k]

lemma grid_map (l : Multiset Kind) : (kindGrid l).map (embedY ℚ) = neighbourPoly l := by
  change (mapRingHom (embedY ℚ)) (kindGrid l) = _
  simp [kindGrid,neighbourPoly,map_multiset_sum,Multiset.map_map,formalZ,varY]

lemma kind_grid_inj {l k : Multiset Kind}
    (h : ∀ y z : ℚ, 1<z → z<y → typeValue y z l=typeValue y z k) : l=k := by
  have eq : kindGrid l=kindGrid k := by
    ext i : 2
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (1:ℚ)).mono
    intro z hz
    have he : (kindGrid l).map (evalRingHom z)=(kindGrid k).map (evalRingHom z) := by
      apply eq_of_infinite_eval_eq
      apply (Set.Ioi_infinite z).mono
      intro y hy
      change eval y _=eval y _
      rw [eval_map,eval_map]
      exact (grid_sample l y z).trans ((h y z hz hy).trans (grid_sample k y z).symm)
    change evalRingHom z _ = evalRingHom z _
    rw [←coeff_map,←coeff_map,he]
  exact neighbour_injective (by rw [←grid_map,←grid_map,eq])

lemma rate_ne_one {y g : ℚ} (hy : 1<y) (hg : 0<g) (p : ℕ) : rateRatio y g p≠1 := by
  have hp := zero_lt_one.trans hy
  have hn := (normal_pos hp hg p).ne'
  intro h
  rw [rateRatio,ratio,div_eq_one_iff_eq hp.ne',div_eq_iff hn,normal] at h
  have e : g*y^p*(y-1)=0 := by linear_combination -h
  exact (mul_pos (mul_pos hg (pow_pos hp p)) (sub_pos.mpr hy)).ne' e

lemma incidence_parameter {y z : ℚ} (hz : 1<z) (hy : z<y) :
    ∃ g : ℚ, 0<g ∧ y+g=z*(1+g) := by
  refine ⟨(y-z)/(z-1),div_pos (sub_pos.mpr hy) (sub_pos.mpr hz),?_⟩
  have h := sub_ne_zero.mpr hz.ne'
  field_simp
  ring

variable {s t u v : Trunk.Side}

lemma no_row_score (ht : zeroRows t=0) (y z g : ℚ) (s : Trunk.Side) :
    dataScore y z (rateRatio y g) s t =
      (rateRatio y g (degree s)-1)*typeValue y z (centreType t ::ₘ neighbours s) := by
  simp [dataScore,allZero,widths,ht,jointCorrection,centre_value,typeValue,weightTerm,centreType,
    Trunk.degree]
  ring

lemma near_kinds (h : Seat.Isolated s) (e : Seat.Isolated u) (ht : Alive t) (hv : Alive v)
    (k : centreType t ::ₘ neighbours s = centreType v ::ₘ neighbours u) :
    centreType t ::ₘ childKinds s = centreType v ::ₘ childKinds u ∧ direct s=direct u := by
  have a := congrArg (Multiset.filter fun i : Kind => i.1≠0) k
  rw [Multiset.filter_cons,Multiset.filter_cons,actual_neighbours,actual_neighbours] at a
  have b : centreType t ::ₘ litKinds s = centreType v ::ₘ litKinds u := by
    simpa only [ite_eq_left (centre_positive ht).ne',ite_eq_left (centre_positive hv).ne',
      Multiset.singleton_add,litKinds] using a
  constructor
  · simpa only [child_kinds_split,widths,h.2,e.2,Multiset.map_zero,zero_add,litKinds] using b
  rw [neighbours_parts,neighbours_parts,add_comm,add_comm ((direct u).map tipType),
    ←Multiset.cons_add,←Multiset.cons_add] at k
  change centreType t ::ₘ litKinds s + _ = centreType v ::ₘ litKinds u + _ at k
  rw [b] at k
  exact Multiset.map_injective tipType_inj (add_left_cancel k)

theorem Quiet.unique_zero (m : Quiet s t u v) (ht : zeroRows t=0) : Single.Prepared s t u v := by
  have hv : zeroRows v=0 := Multiset.card_eq_zero.mp (m.counts.symm.trans (by rw [ht];rfl))
  have d := m.widths
  simp only [Trunk.widths,ht,hv,Multiset.map_zero,Multiset.cons_zero,Multiset.singleton_inj] at d
  have k : centreType t ::ₘ neighbours s=centreType v ::ₘ neighbours u := by
    apply kind_grid_inj
    intro y z hz hy
    obtain ⟨g,hg,he⟩ := incidence_parameter hz hy
    have a := m.data_score y z g (zero_lt_one.trans (hz.trans hy)) hg he
    rw [no_row_score ht,no_row_score hv,←d] at a
    exact mul_left_cancel₀ (sub_ne_zero.mpr (rate_ne_one (hz.trans hy) hg _)) a
  obtain ⟨near,tips⟩ := near_kinds m.left m.symm.left m.trees.right m.trees.right' k
  have c : centreType s=centreType u := Prod.ext d (m.bare.trans m.bare'.symm)
  have e := m.trees.interior
  rw [inner,inner,centres,centres,c,allChildren,allChildren,Multiset.map_add,
    Multiset.map_add] at e
  have q : childKinds t=childKinds v := by
    have he := add_left_cancel (a:={centreType u}) (by
      rw [←add_assoc,←add_assoc (b:=({centreType v}:Multiset Kind))]
      exact e : ({centreType u}:Multiset Kind) + ({centreType t}+(childKinds s+childKinds t)) =
        {centreType u}+({centreType v}+(childKinds u+childKinds v)))
    rw [←add_assoc,←add_assoc,Multiset.singleton_add,Multiset.singleton_add,near] at he
    exact add_left_cancel he
  exact ⟨m.empty.trans m.empty'.symm,ht.trans hv.symm,tips,near,q,fun h => (h ht).elim⟩

end D7.Zero
end

-- Original module D7.ZeroPrivateFlip
/-!
# Leading reversal at an isolated zero centre opposite a positive centre

The positive centre has no third entry. The reversed third contribution
from the zero centre loses one order for every positive child there.
This construction does not require knowing the positive centre degree.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma Quiet.active (e : Quiet s t u v) : positive s≠0 :=
  empty_width_lit e.trees.left (by simp [Trunk.widths,e.empty])

lemma Quiet.child_total (e : Quiet s t u v) : countBright s t=countBright u v := by
  have h := congrArg Multiset.card e.all_lit
  simpa only [countBright,allLit,litKinds,Multiset.card_cons,Multiset.card_add,
    Multiset.card_map,Nat.succ.injEq] using h

lemma Quiet.lead_sizes (e : Quiet s t u v) :
    0<(positive s).card ∧ 0<(positive s).card+effective t :=
  ⟨Multiset.card_pos.mpr e.active,Nat.add_pos_left (Multiset.card_pos.mpr e.active) _⟩

variable {K : Type} [CommRing K] (x z a r : K)

def mixedReversal (s t : Trunk.Side) :=
  flipped x z a r s * flipped x z a r t +
    a * (r^((positive s).card+effective t-1) * (reversedThird x z r s * revZero x z a r t) +
      x * r^(positive s).card * reversedThird x z r s * (z^leaves t * revOne x z a r t))

lemma rev_lit_states (y g : K) (h : r*y=1) (t : Trunk.Side) :
    r^effective t * revZero x z (r*g) r t = r^exponent t * leftState x x y z g t ∧
    z^leaves t * revOne x z (r*g) r t = r^exponent t * rightState x x y z g t := by
  have e := term_reverse x z r y g h t 1
  have f := term_reverse x z r y g h t y
  rw [mul_one] at e
  rw [h] at f
  have k : r^effective t * y^effective t=1 := by rw [←mul_pow,h,one_pow]
  constructor
  · rw [revZero,←e,exponent,pow_add,leftState]
    ring
  rw [revOne,←f,exponent,pow_add,rightState]
  linear_combination -z^leaves t * r^(lightCount t + dimCount t) * ordinaryTerm x x y z g y x t * k

lemma mixed_reverse (y g : K) (h : r*y=1) (hs : leaves s=0) (ht : leaves t≠0)
    (hp : 0 < (positive s).card+effective t) :
    r * mixedReversal x z (r*g) r s t =
      r^(exponent s + exponent t + 2) * scaledCore (n:=2) x x y z g s t := by
  have q : r*r^((positive s).card+effective t-1) = r^(positive s).card*r^effective t := by
    rw [←pow_succ',Nat.sub_add_cancel hp,pow_add]
  have k := (reversed_entries x z r y g h hs).2.2
  obtain ⟨l,w⟩ := rev_lit_states x z r y g h t
  have expand : r * mixedReversal x z (r*g) r s t =
      r * (flipped x z (r*g) r s * flipped x z (r*g) r t) +
      r*g * ((r^(positive s).card*reversedThird x z r s) *
        (r^effective t*revZero x z (r*g) r t) +
        r*x*(r^(positive s).card*reversedThird x z r s)*(z^leaves t*revOne x z (r*g) r t)) := by
    rw [mixedReversal]
    linear_combination r*g*(reversedThird x z r s * revZero x z (r*g) r t) * q
  rw [expand,k,l,w,←side_reverse x z r y g h,←side_reverse x z r y g h,
    core_join_three,no_third _ _ _ _ _ ht,pow_add,pow_add]
  linear_combination -(r^exponent s*r^exponent t*r*
    ((leftState x x y z g s+x*rightState x x y z g s) *
      (leftState x x y z g t+x*rightState x x y z g t) +
      g*upperThree x x y z g s 2 * leftState x x y z g t)) * h

end D7.Zero
end

-- Original module D7.ZeroPrivateLeading
/-!
# Detecting an empty effective degree before any reorientation

For at least two positive children in total, divide the leading
coefficient by the common power of x. At x = 0 only an opposite
centre having no direct terminal and no positive child can survive.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma mixed_evaluation (x z a r : ℚ) (s t : Trunk.Side) :
    eval r (mixedReversal (C x) (C z) (C a*(1-C z*X)) X s t) =
      mixedReversal x z (a*(1-z*r)) r s t := by
  unfold mixedReversal revZero revOne reversedThird topDark topLit flipped flippedBase
    flippedLit flippedDark terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map,mul_comm x r]

lemma Quiet.reversed (e : Quiet s t u v) (x z a r : ℚ)
    (ha : (z-1)*a=1+x) (hr : r ≠ 0) :
    mixedReversal x z (a*(1-z*r)) r s t = mixedReversal x z (a*(1-z*r)) r u v := by
  let g := a*(r⁻¹-z)
  have he : r⁻¹*(1+x)+g=z*(1+x+g) := by
    unfold g
    linear_combination (z-r⁻¹)*ha
  have k := e.trees.core x x r⁻¹ z g he
  have hg : r*g = a*(1-z*r) := by
    unfold g
    rw [←mul_assoc,mul_comm r a,mul_assoc,mul_sub,mul_inv_cancel₀ hr]
    ring
  apply mul_left_cancel₀ hr
  rw [←hg,mixed_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr) e.bare e.lit e.lead_sizes.2,
    mixed_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr) e.bare' e.lit' e.symm.lead_sizes.2,
    exponent_total e.trees,k]

lemma Quiet.high (e : Quiet s t u v) (x z a : ℚ) (ha : (z-1)*a=1+x) :
    mixedReversal x z a 0 s t = mixedReversal x z a 0 u v := by
  have k : mixedReversal (C x) (C z) (C a*(1-C z*X)) X s t =
      mixedReversal (C x) (C z) (C a*(1-C z*X)) X u v := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro r hr
    change 0 < r at hr
    change eval r _ = eval r _
    rw [mixed_evaluation,mixed_evaluation]
    exact e.reversed _ _ _ _ ha hr.ne'
  simpa only [mixed_evaluation,mul_zero,sub_zero,mul_one] using congrArg (eval 0) k

variable {K : Type} [CommRing K]

def singleCorrection (a : K) (t : Trunk.Side) :=
  if effective t=0 then a^(zeroRows t).card else 0

def singleTest (x z a : K) (s t : Trunk.Side) :=
  selectedMass x z a s * (singleCorrection a t + x*z^leaves t * selectedMass x z a t)

lemma lit_limit (x z a : ℚ) (t : Trunk.Side) :
    flipped x z a 0 t = singleCorrection a t + x*z^leaves t*revOne x z a 0 t := by
  have e : flipped x z a 0 t = 0^effective t * revZero x z a 0 t + x*z^leaves t*revOne x z a 0 t := by
    rw [flipped,revZero,revOne]
    ring
  rw [e,singleCorrection]
  by_cases h : effective t=0
  · rw [rev_zero_zero _ _ _ h,ite_eq_left h,h,pow_zero,one_mul]
  rw [ite_eq_right h,zero_pow h,zero_mul]

lemma single_scale (x a : ℚ) (t : Trunk.Side) :
    x^(positive t).card * singleCorrection a t = singleCorrection a t := by
  by_cases h : effective t=0
  · rw [(effective_zero h).1,Multiset.card_zero,pow_zero,one_mul]
  simp [singleCorrection,h]

lemma Quiet.large_limit (e : Quiet s t u v) (h : 2≤countBright s t ∨ effective t≠0) (x z a : ℚ) :
    mixedReversal x z a 0 s t = x^(countBright s t+1)*singleTest x z a s t := by
  have hp := e.lead_sizes.1
  have he : effective s≠0 := by unfold effective;omega
  have hg : 1<(positive s).card+effective t := by
    rcases h with h|h
    · unfold countBright at h
      unfold effective
      omega
    omega
  rw [mixedReversal,zero_pow (by omega : (positive s).card+effective t-1≠0),
    zero_pow hp.ne',zero_mul,mul_zero,zero_mul,zero_mul,zero_add,mul_zero,add_zero,
    flip_limit _ _ _ e.bare,ite_eq_right he,zero_add,lit_limit,selected_factor,selected_factor,
    singleTest,countBright,pow_succ,pow_add]
  linear_combination -(x*x^(positive s).card*selectedMass x z a s)*single_scale x a t

lemma Quiet.test (e : Quiet s t u v) (h : 2≤countBright s t ∨ (effective t≠0 ∧ effective v≠0))
    (x z a : ℚ)
    (hx : x≠0) (ha : (z-1)*a=1+x) :
    singleTest x z a s t = singleTest x z a u v := by
  have k := e.high x z a ha
  rw [e.large_limit (h.imp_right And.left),
    e.symm.large_limit (h.imp (fun k => k.trans_eq e.child_total) And.right),e.child_total] at k
  exact mul_left_cancel₀ (pow_ne_zero _ hx) k

end D7.Zero
end

-- Original module D7.ZeroPrivateRegular
/-!
# Identifying the opposite zero rows at positive effective degree

All root labels, including that of the positive centre, enter only
through their joint product. The observed zero-child count and total
terminal count are enough to clear the remaining factors, independently
of the two centre degrees.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

def singleSample (s t : Trunk.Side) : R := singleTest X (C 3) (C (1/2)*(1+X)) s t

lemma single_eval (x : ℚ) (s t : Trunk.Side) :
    eval x (singleSample s t) = singleTest x 3 ((1/2)*(1+x)) s t := by
  have e : eval x (singleCorrection (C (1/2)*(1+X) : R) t) = singleCorrection ((1/2)*(1+x)) t := by
    unfold singleCorrection
    split_ifs <;> simp [eval_mul,eval_pow]
  simp only [singleSample,singleTest,eval_add,eval_mul,eval_X,e]
  unfold selectedMass terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

lemma single_detect (s t : Trunk.Side) :
    singleTest 0 3 (1/2:ℚ) s t = 0 ↔ effective t ≠ 0 := by
  rw [singleTest,zero_mul,zero_mul,add_zero,mul_eq_zero,or_iff_right (mass_zero_pos s).ne']
  by_cases h : effective t=0
  · simp [singleCorrection,h]
  simp [singleCorrection,h]

lemma Quiet.effective (e : Quiet s t u v) (h : 2≤countBright s t) :
    State.effective t ≠ 0 ↔ State.effective v ≠ 0 := by
  have k : singleSample s t = singleSample u v := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro x hx
    change 0<x at hx
    change eval x _ = eval x _
    rw [single_eval,single_eval]
    exact e.test (.inl h) _ _ _ hx.ne' (by ring)
  have he := congrArg (eval 0) k
  simp only [single_eval,add_zero,mul_one] at he
  rw [←single_detect s,←single_detect u,he]

def totalRootCode (z : ℚ) (s t : Trunk.Side) := z^leaves t * (rootCode z s * rootCode z t)

lemma Quiet.total_root (e : Quiet s t u v) (z : ℚ) :
    totalRootCode z s t = totalRootCode z u v := by
  have k := congrArg (fun l => (l.map fun p : Kind => z^p.2).prod) e.all_lit
  simpa only [allLit,litKinds,Multiset.map_cons,Multiset.prod_cons,Multiset.map_add,
    Multiset.prod_add,Multiset.map_map,Function.comp_def,childType,totalRootCode,rootCode,
    centreType] using k

lemma Quiet.scales (e : Quiet s t u v) (d b : ℚ) :
    scaleCode d b s * scaleCode d b t = scaleCode d b u * scaleCode d b v := by
  have k := congrArg Multiset.card e.trees.tips
  rw [Multiset.card_add,Multiset.card_add] at k
  simp only [scaleCode,e.empty,e.empty',Multiset.card_zero,pow_zero,one_mul,add_zero,e.counts]
  rw [mul_left_comm,mul_left_comm (b^(terminals u).card),pow_add,pow_add,
    ←mul_assoc (b^(terminals s).card),←mul_assoc (b^(terminals u).card),←pow_add,←pow_add,k,pow_add,pow_add]

lemma single_code_sample {d b : ℚ} (hd : 0<d) (hb : 0<b) (ht : effective t≠0) :
    b⁻¹ * totalRootCode (1+d) s t * atPair d b (codeTerms s t) =
      (scaleCode d b s * scaleCode d b t) * singleTest b⁻¹ (1+d) ((1+b⁻¹)/d) s t := by
  rw [←active_joint,D7.HomRules.map_mul,totalRootCode,
    show ∀ x y a b c d : ℚ, x*(y*(a*b))*(c*d)=x*y*((a*c)*(b*d)) by intros;ring,
    selected_scale hb hd,selected_scale hb hd,singleTest,singleCorrection,ite_eq_right ht]
  ring

theorem Quiet.regular_rows (e : Quiet s t u v) (ht : State.effective t≠0) (hv : State.effective v≠0) :
    zeroRows t=zeroRows v := by
  have H : codeTerms s t = codeTerms u v := by
    apply positive_ext
    intro d b hd hb
    have h0 := zero_lt_one.trans hb
    have he : (1+d-1)*((1+b⁻¹)/d) = 1+b⁻¹ := by
      rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
    have hn (s : Trunk.Side) : 0 < rootCode (1+d) s :=
      rational_prod_pos _ _ (by intros;positivity)
    have hl : 0 < totalRootCode (1+d) s t :=
      mul_pos (by positivity) (mul_pos (hn s) (hn t))
    apply mul_left_cancel₀ (mul_pos (inv_pos.mpr h0) hl).ne'
    rw [single_code_sample hd h0 ht,e.total_root,single_code_sample hd h0 hv,e.scales,
      e.test (.inr ⟨ht,hv⟩) _ _ _ (inv_ne_zero h0.ne') he]
  unfold codeTerms at H
  have k := le_antisymm (crest_compare_linear _ _ (valid_joint s t) (valid_joint u v) H)
    (crest_compare_linear _ _ (valid_joint u v) (valid_joint s t) H.symm)
  simpa only [e.empty,e.empty',zero_add] using k

end D7.Zero
end
