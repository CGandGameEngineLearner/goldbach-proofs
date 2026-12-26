import Conjectures.ChromaticTrees.DiameterSevenReconstruction.RowRecStarValue

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.RowRecStarLabel
/-!
# The positive head label in a long star

The possible two-spoke correction has a double zero, and its marked
neighbour difference contributes one further zero. The finite geometric
sum attached to the head has strictly positive slope at one.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (formalZ posStars centreSum)
open Trunk (zeroRows widths degree leaves centreType)

variable {s t u v : Trunk.Side}

def powerSlope (k r : ℕ) := ∑ i∈Finset.range r, geo formalZ (k+1+i)
def slopeSize (k r : ℕ) := ∑ i∈Finset.range r, ((k+1+i:ℕ):ℚ)

lemma powerSlope_at (k r : ℕ) : AtValue 1 (powerSlope k r) (slopeSize k r) :=
  at_fin_sum _ _ _ fun _ _ => at_geo _

lemma slopeSize_pos (k : ℕ) {r : ℕ} (hr : 0<r) : 0<slopeSize k r :=
  Finset.sum_pos (fun _ _ => Nat.cast_pos.mpr (by omega))
    ⟨0,Finset.mem_range.mpr hr⟩

lemma powerSlope_eq (k r : ℕ) :
    formalZ^(k+1)*geo formalZ r-(r:HeadField)=(formalZ-1)*powerSlope k r := by
  rw [powerSlope,Finset.mul_sum,geo,Finset.mul_sum]
  simp only [geo_identity,pow_add formalZ (k+1),Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_range,nsmul_one]

lemma at_load (s t u v : Trunk.Side) :
    AtValue (1:ℚ) (loadGap HeadField s t u v) (loadGap ℚ s t u v) :=
  ((at_natural _).add (at_natural _)).sub ((at_natural _).add (at_natural _))

lemma kill_at {x : HeadField} {a : ℚ} (h : AtValue 1 x a) (e : (formalZ-1)*x=0) : a=0 := by
  rw [(mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr D7.Zero.formalZ_ne)] at h
  exact h.unique (at_zero _)

lemma value_on_long (e : StarData s t u v) (ht : zeroRows t≠0)
    (big : 2≤(zeroRows s).card) :
    ∃ f : HeadField, ∃ a : ℚ, AtValue 1 f a ∧
      formalZ^(widths s).sum*(loadGap HeadField s t u v +
        (leaves t-leaves v:HeadField)*formalZ^((posStars t).card+1)*geo formalZ (widths t).card)+
      (formalZ-1)*f*(centreSum formalZ 1 s-centreSum formalZ 1 u)=0 := by
  have h := label_test formalZ e (D7.Zero.varY_ne _) formal_powers big (e.head_count ht)
  obtain ⟨f,a,hf,w⟩ := pick_div s ((zeroRows s).card-2) 2 big
  rw [secondPick,hf] at h
  refine ⟨f,a,w,?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr D7.Zero.formalZ_ne)
  linear_combination h

theorem StarData.long_label (e : StarData s t u v) (ht : zeroRows t≠0)
    (big : 2≤(zeroRows s).card) : leaves t=leaves v := by
  obtain ⟨f,a,hf,h⟩ := value_on_long e ht big
  let r := (widths t).card
  let k := (posStars t).card
  have dm := (at_natural (leaves t)).sub (at_natural (leaves v))
  have p := degree_base.pow (widths s).sum
  have q := head_difference e
  have z := (p.mul ((at_load s t u v).add
    ((dm.mul (degree_base.pow (k+1))).mul (at_geo r)))).add
    (((degree_base.sub (at_one 1)).mul hf).mul q)
  have e₀ := z.unique (by rw [h]; exact at_zero 1)
  simp only [one_pow,one_mul,mul_one,mul_zero,add_zero] at e₀
  have e₁ : loadGap HeadField s t u v+(leaves t-leaves v:HeadField)*r=0 := by
    have j := congrArg (algebraMap ℚ HeadField) e₀
    simpa only [loadGap,map_add,map_mul,map_sub,map_natCast,map_zero] using j
  have z₂ := (p.mul (dm.mul (powerSlope_at k r))).add (hf.mul q)
  have h₂ := kill_at z₂ (by
    rw [show (formalZ-1)*(_+_)=_ from mul_add _ _ _]
    rw [mul_left_comm (formalZ-1),mul_left_comm (formalZ-1),←powerSlope_eq]
    unfold k r
    linear_combination h - formalZ^(widths s).sum * e₁)
  rw [one_pow,one_mul,mul_zero,add_zero] at h₂
  have hr : 0<r := by unfold r;rw [Trunk.zero_widths];exact Multiset.card_pos.mpr ht
  exact Nat.cast_injective (R:=ℚ) (sub_eq_zero.mp
    ((mul_eq_zero.mp h₂).resolve_right (slopeSize_pos _ hr).ne'))

theorem StarData.long_head (e : StarData s t u v) (ht : zeroRows t≠0)
    (big : 2≤(zeroRows s).card) : centreType t=centreType v :=
  Prod.ext (e.head_degree ht) (e.long_label ht big)

end D7.RowRec
end

-- Original module D7.RowRecStarCorner
/-!
# A single spoke and one isolate

The unrecovered part of the leading product records the isolate's
row with the head label adjoined. The first variation determines
which label was adjoined.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.RowRec
open Trunk (widths degree leaves zeroRows)
open D7.Zero (posStars labelSum)

structure EdgePoint (s t u v : Trunk.Side) : Prop extends StarData s t u v where
  edge : (zeroRows s).card=1
  single : (zeroRows t).card=1

def oneRow (s : Trunk.Side) := (zeroRows s).sum
def spoke (s : Trunk.Side) := (oneRow s).card

variable {s t u v : Trunk.Side} {K : Type} [Field K]

lemma one_row (h : (zeroRows s).card=1) : zeroRows s={oneRow s} := by
  obtain ⟨a,e⟩ := Multiset.card_eq_one.mp h
  rw [oneRow,e,Multiset.sum_singleton]

lemma one_width (h : (zeroRows s).card=1) : widths s={spoke s} := by
  rw [widths,one_row h,Multiset.map_singleton]
  rfl

lemma spoke_positive (h : (zeroRows s).card=1) : 0<spoke s :=
  Trunk.widths_positive s _ (by rw [one_width h];simp)

lemma simple_head (b : ℕ) (c : Row) (x : ℕ → K) :
    (F b x {c}).coeff 0=x b+form x c := by
  rw [F_formula]
  have he : ({form x c}: Multiset K).esymm 1=form x c := by
    simpa [product] using (product_coeff ({form x c}:Multiset K) 0 (by simp)).symm
  simp [rising,coeff_zero_eq_eval_zero,Finset.sum_range_succ,he,add_comm]

lemma EdgePoint.fst (e : EdgePoint s t u v) : (zeroRows u).card=1 := e.count.symm.trans e.edge

lemma EdgePoint.snd (e : EdgePoint s t u v) : (zeroRows v).card=1 := e.other_count.symm.trans e.single

lemma EdgePoint.leftWidth (e : EdgePoint s t u v) : spoke s=spoke u := by
  have h := e.spokes
  rwa [one_width e.edge,one_width e.fst,Multiset.singleton_inj] at h

lemma EdgePoint.rightWidth (e : EdgePoint s t u v) : spoke t=spoke v := by
  have h := e.isolates
  rwa [one_width e.single,one_width e.snd,Multiset.singleton_inj] at h

lemma EdgePoint.other_degree (e : EdgePoint s t u v) : degree t=degree v :=
  e.head_degree (Multiset.card_pos.mp (by rw [e.single];decide))

lemma EdgePoint.neighbours (e : EdgePoint s t u v) :
    (posStars t).card=(posStars v).card :=
  e.head_count (Multiset.card_pos.mp (by rw [e.single];decide))

lemma EdgePoint.far (e : EdgePoint s t u v) : degree t=(posStars t).card+1 := by
  rw [D7.Zero.active_count,one_width e.single,Multiset.card_singleton]

lemma EdgePoint.augmented [Algebra ℚ K] (e : EdgePoint s t u v) (z : K) :
    labelSum z (oneRow t)-labelSum z (oneRow v)= -(z^leaves t-z^leaves v) := by
  have h := star_single_factor e.toOne e.edge e.fst
  rw [one_row e.single,one_row e.snd] at h
  let φ := MvPolynomial.eval₂Hom (algebraMap ℚ K) (fun i : ℕ => z^i)
  have he : φ ∘ labels=fun i => z^i := funext fun _ => MvPolynomial.eval₂Hom_X' _ _ _
  have k := congrArg (Polynomial.map φ) h
  rw [specialize_F,specialize_F,he] at k
  have a := congrArg (fun P : K[X] => P.coeff 0) k
  rw [simple_head,simple_head] at a
  change z^leaves t+labelSum z (oneRow t)=z^leaves v+labelSum z (oneRow v) at a
  linear_combination a

end D7.RowRec
end

-- Original module D7.RowRecStarEquation
/-!
# The first variation for the single edge and one isolate

After removal of the augmented row the unknown head enters with a
single scalar multiplier. It is affine in the third-state weight.
-/

noncomputable section
namespace D7.RowRec
open Trunk (widths degree leaves zeroRows)
open D7.Zero (plain chosen phi rowWeight centreSum residualSum labelSum posStars)

variable {K : Type} [Field K] (y z a : K) {s t u v : Trunk.Side}

def tipCharge (s : Trunk.Side) := labelSum z (oneRow s)

def edgeValue (A P a : K) := 1+a*(P+A-A*P)

def edgeInfo (A P T C : K) := A*(1-P)*T+P*(1-A)*C

def headCoefficient (y a A P T k : K) :=
  edgeValue A P a*T*(y*k-1)+k*A*(1-P)*(y+a*T)

lemma tip_extract (h : (zeroRows s).card=1) (f : ℕ → K) :
    rowWeight z f s=f (spoke s)*tipCharge z s := by
  rw [rowWeight,one_row h,Multiset.map_singleton,Multiset.sum_singleton];rfl

lemma plain_spoke (h : (zeroRows s).card=1) :
    plain y a s=1+a*y^spoke s := by
  rw [plain,D7.Zero.offWeight,one_width h,Multiset.map_singleton,Multiset.prod_singleton];rfl

lemma chosen_spoke (h : (zeroRows s).card=1) :
    chosen y s=y^degree s*(1-y^spoke s) := by
  rw [chosen,D7.Zero.onWeight,one_width h,Multiset.map_singleton,Multiset.prod_singleton];rfl

lemma edge_weight (h : (zeroRows s).card=1) :
    starWeight y a s=edgeValue (y^degree s) (y^spoke s) a := by
  rw [starWeight,plain_spoke _ _ h,chosen_spoke _ h,edgeValue]
  ring

lemma edge_labels (reg : D7.Zero.RegularShares y a) (h : (zeroRows s).card=1) :
    starLabels y z a s=a*edgeInfo (y^degree s) (y^spoke s) (centreSum y z s) (tipCharge z s) := by
  obtain ⟨b,c⟩ := reg _ (spoke_positive h)
  unfold D7.Zero.offFactor at b
  unfold D7.Zero.onFactor at c
  rw [starLabels,starWeight,residualSum,tip_extract _ h,tip_extract _ h,
    plain_spoke _ _ h,chosen_spoke _ h,D7.Zero.gap,phi,D7.Zero.psi,edgeInfo]
  unfold D7.Zero.offFactor D7.Zero.onFactor
  field_simp
  ring

lemma edge_surcharge (h : (zeroRows s).card=1) (ht : (zeroRows t).card=1) :
    litSurcharge y z a s t=(1-y)*a*z^leaves t*y^(posStars t).card *
      (y*edgeValue (y^degree s) (y^spoke s) a*y^spoke t+
        y^degree s*(1-y^spoke s)*(y+a*y^spoke t)) := by
  rw [litSurcharge,rootLoad,litWeight,D7.Zero.active_count t,one_width ht,Multiset.card_singleton,
    pow_succ,Multiset.map_singleton,Multiset.prod_singleton,edge_weight _ _ h,
    plain_spoke _ _ h,chosen_spoke _ h,plain_spoke _ _ ht,edgeValue]
  ring

lemma edge_read (hy : y≠0) (reg : D7.Zero.RegularShares y a)
    (h : (zeroRows s).card=1) (ht : (zeroRows t).card=1) :
    starRead y z a s t =
      (1-y)*a*((1+a*y^spoke t)*edgeInfo (y^degree s) (y^spoke s) (centreSum y z s)
        (tipCharge z s) + edgeValue (y^degree s) (y^spoke s) a*y^spoke t*tipCharge z t +
        z^leaves t*y^(posStars t).card *
          (y*edgeValue (y^degree s) (y^spoke s) a*y^spoke t+
            y^degree s*(1-y^spoke s)*(y+a*y^spoke t))) := by
  have b : (1+a*y^spoke t)≠0 := (reg _ (spoke_positive ht)).1
  have d : y*D7.Zero.delta y=1-y := by rw [D7.Zero.delta,mul_sub,mul_inv_cancel₀ hy,mul_one]
  rw [starRead,d,starTotal,edge_surcharge _ _ _ h ht,edge_weight _ _ h,
    plain_spoke _ _ ht,edge_labels _ _ _ reg h,tip_extract _ ht,phi,D7.Zero.offFactor]
  field_simp

theorem EdgePoint.equation [Algebra ℚ K] (e : EdgePoint s t u v) (hy : y≠0)
    (hy' : y≠1) (ha : a≠0) (rule : y+a=z*(1+a)) (reg : D7.Zero.RegularShares y a) :
    (1+a*y^spoke t)*edgeInfo (y^degree s) (y^spoke s)
      (centreSum y z s-centreSum y z u) (tipCharge z s-tipCharge z u) +
    (z^leaves t-z^leaves v)*headCoefficient y a (y^degree s) (y^spoke s)
      (y^spoke t) (y^(posStars t).card)=0 := by
  have h := e.read y z a hy rule reg
  rw [edge_read _ _ _ hy reg e.edge e.single,edge_read _ _ _ hy reg e.fst e.snd,
    ←e.radius,←e.leftWidth,←e.rightWidth,←e.neighbours] at h
  have eq : tipCharge z t-tipCharge z v= -(z^leaves t-z^leaves v) := e.augmented z
  have k := mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hy'.symm) ha) h
  unfold edgeInfo at k ⊢
  unfold headCoefficient
  linear_combination k - edgeValue (y^degree s) (y^spoke s) a * y^spoke t * eq

end D7.RowRec
end

-- Original module D7.RowRecStarPole
/-!
# A regular form of the isolate pole for one edge

First work with an independent terminal variable z. The ordinary
variation is multiplied by the isolate denominator. All remaining
terms are regular at its zero, where the head label powers separate.
-/

noncomputable section
namespace D7.RowRec
open D7.Zero (varY constY RatY posStars labelSum centreSum)
open Trunk (degree leaves)

variable {K : Type} [Field K]

def starTilt (y : K) := (constY y-varY K)/(varY K-1)

lemma tilt_rule (y : K) : constY y+starTilt y=varY K*(1+starTilt y) := by
  have h := sub_ne_zero.mpr (D7.Zero.varY_ne_one K)
  unfold starTilt
  field_simp
  ring

lemma starTilt_ne (y : K) : starTilt y≠0 :=
  div_ne_zero (sub_ne_zero.mpr (D7.Zero.variable_constant_ne y).symm)
    (sub_ne_zero.mpr (D7.Zero.varY_ne_one _))

lemma tilt_at (y r : K) (hr : r≠1) :
    AtValue r (starTilt y) ((y-r)/(r-1)) :=
  ((at_literal _ _).sub (at_var _)).div ((at_var _).sub (at_one _)) (sub_ne_zero.mpr hr)

lemma tilt_regular {y : K} (hy : y≠1) (reg : ∀ n : ℕ, 0<n → y^n≠1) :
    D7.Zero.RegularShares (constY y) (starTilt y) := by
  have v := tilt_at y y hy
  rw [sub_self,zero_div] at v
  intro p hp
  have k := (at_literal y y).pow p
  exact ⟨((at_one y).add (v.mul k)).nonzero (by simp),
    ((at_one y).sub k).nonzero (sub_ne_zero.mpr (reg p hp).symm)⟩

lemma tilt_labels (y r : K) (s : Trunk.Side) :
    AtValue r (centreSum (constY y) (varY K) s) (centreSum y r s) := by
  rw [D7.Zero.centre_value,D7.Zero.centre_value]
  exact at_sum _ _ _ fun i _ => ((at_literal _ _).pow i.1).mul ((at_var _).pow i.2)

lemma tilt_tips (r : K) (s : Trunk.Side) :
    AtValue r (tipCharge (varY K) s) (tipCharge r s) :=
  at_sum _ _ _ fun _ _ => (at_var _).pow _

lemma AtValue.head_coeff {r : K} {y a A P T k : RatY K} {y' a' A' P' T' k' : K}
    (h : AtValue r y y') (w : AtValue r a a') (u : AtValue r A A')
    (v : AtValue r P P') (q : AtValue r T T') (m : AtValue r k k') :
    AtValue r (headCoefficient y a A P T k) (headCoefficient y' a' A' P' T' k') := by
  have g := (at_one r).add (w.mul ((v.add u).sub (u.mul v)))
  exact ((g.mul q).mul ((h.mul m).sub (at_one r))).add
    (((m.mul u).mul ((at_one r).sub v)).mul (h.add (w.mul q)))

variable {s t u v : Trunk.Side}

lemma EdgePoint.cleared [Algebra ℚ (RatY K)] (e : EdgePoint s t u v)
    {y r : K} (hy : y≠0) (hy' : y≠1) (reg : ∀ n : ℕ, 0<n → y^n≠1)
    (hr : r≠1) (hp : (y-r)/(r-1)*y^spoke t= -1) (ne : r^leaves t≠r^leaves v) :
    (y^spoke t-y^spoke s)*(y*y^(posStars t).card-1)=
      y^degree s*(1-y^spoke s)*(y^(posStars t).card-1) := by
  have k := at_literal r y
  have b := tilt_at y r hr
  have l := (tilt_labels y r s).sub (tilt_labels y r u)
  have c := (tilt_tips r s).sub (tilt_tips r u)
  have x := k.pow (degree s)
  have p := k.pow (spoke s)
  have q := k.pow (spoke t)
  have m := k.pow (posStars t).card
  have f := ((at_one r).add (b.mul q)).mul
    (((x.mul ((at_one r).sub p)).mul l).add ((p.mul ((at_one r).sub x)).mul c))
  have z := f.add ((((at_var r).pow (leaves t)).sub ((at_var r).pow (leaves v))).mul
    (k.head_coeff b x p q m))
  have hn : constY y≠1 := by
    intro eq
    rw [eq] at k
    exact hy' (k.unique (at_one _))
  have he := e.equation (constY y) (varY K) (starTilt y) (constY_ne hy) hn
    (starTilt_ne _) (tilt_rule _) (tilt_regular hy' reg)
  unfold edgeInfo at he
  rw [he] at z
  have g := z.unique (at_zero _)
  rw [hp,add_neg_cancel,zero_mul,zero_add] at g
  have h := (mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr ne)
  unfold headCoefficient edgeValue at h
  linear_combination h -
    ((y^spoke s+y^degree s-y^degree s*y^spoke s)*(y*y^(posStars t).card-1)+
      y^(posStars t).card*y^degree s*(1-y^spoke s)) * hp

lemma isolate_point {y : ℚ} (hy : 0<y) (hy' : y≠1) {n : ℕ} (hn : 0<n) :
    ∃ r : ℚ, 1<r ∧ (y-r)/(r-1)*y^n= -1 := by
  have sub : 0<(1-y)/(1-y^n) := by
    rcases lt_or_gt_of_ne hy' with h|h
    · exact div_pos (sub_pos.mpr h) (sub_pos.mpr (pow_lt_one₀ hy.le h hn.ne'))
    exact div_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (one_lt_pow₀ h hn.ne'))
  let r := 1+(1-y)/(1-y^n)*y^n
  have hr : 1<r := lt_add_of_pos_right _ (mul_pos sub (pow_pos hy _))
  refine ⟨r,hr,?_⟩
  rw [div_mul_eq_mul_div,div_eq_iff (sub_ne_zero.mpr hr.ne')]
  have nz : 1-y^n≠0 := by intro h;rw [h,div_zero] at sub;exact lt_irrefl _ sub
  have hw := div_mul_cancel₀ (1-y) nz
  unfold r
  linear_combination y^n*hw

lemma EdgePoint.test (e : EdgePoint s t u v) (diff : leaves t≠leaves v)
    {y : ℚ} (hy : 0<y) (hy' : y≠1) :
    (y^spoke t-y^spoke s)*(y*y^(posStars t).card-1)=
      y^degree s*(1-y^spoke s)*(y^(posStars t).card-1) := by
  obtain ⟨r,hr,h⟩ := isolate_point hy hy' (spoke_positive e.single)
  apply e.cleared hy.ne' hy' _ hr.ne' h ((pow_right_strictMono₀ hr).injective.ne diff)
  intro n hn
  rcases lt_or_gt_of_ne hy' with k|k
  · exact (pow_lt_one₀ hy.le k hn.ne').ne
  exact (one_lt_pow₀ k hn.ne').ne'

end D7.RowRec
end

-- Original module D7.RowRecStarBounds
/-!
# Two rational tests for the exceptional isolate

At y=2 the sign orders the widths. If the positive centre has
another neighbour then the star has degree one. The second test
at y=1/4 forces the isolate to have width one.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves)
open D7.Zero (posStars)

lemma large_test {P T Q A : ℚ} (hp : 1<P) (ht : 1<T) (hq : 2≤Q)
    (ha : 1<A) (eq : (T-P)*(2*Q-1)=A*(1-P)*(Q-1)) :
    T<P ∧ A<4 := by
  have d : 0<2*Q-1 := by linarith
  have g : 0<Q-1 := by linarith
  have f : 0<P-1 := by linarith
  have k : (P-T)*(2*Q-1)=A*(P-1)*(Q-1) := by linear_combination -eq
  have pos : 0<P-T := pos_of_mul_pos_left (k.trans_gt (by positivity)) d.le
  refine ⟨sub_pos.mp pos,?_⟩
  by_contra! high
  have a : 4*(P-1)*(Q-1)≤A*(P-1)*(Q-1) := by gcongr
  have b : (P-T)*(2*Q-1)<(P-1)*(2*Q-1) :=
    mul_lt_mul_of_pos_right (by linarith) d
  have c : 2*Q-1<4*(Q-1) := by linarith
  linarith [mul_lt_mul_of_pos_left c f]

lemma small_test {P T Q : ℚ} (hp : 0<P) (hp' : P≤1/4) (ht : 0<T)
    (hq : 0<Q) (hq' : Q≤1/4)
    (eq : (T-P)*(1/4*Q-1)=1/4*(1-P)*(Q-1)) : 1/16<T := by
  have a : 1/4*(3/4)*(3/4)≤1/4*(1-P)*(1-Q) := by
    have x : 3/4≤1-P := by linarith
    have y : 3/4≤1-Q := by linarith
    gcongr
  have b : (T-P)*(1-1/4*Q)≤T := by
    have c : 0<1-1/4*Q := by linarith
    nlinarith [mul_pos hp c,mul_pos ht hq]
  linarith

lemma high_pow {m : ℕ} (hm : 0<m) : (2:ℚ)≤2^m := by
  simpa using (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).monotone
    (show 1≤m by omega)

lemma small_pow {m : ℕ} (hm : 0<m) : (1/4:ℚ)^m≤1/4 := by
  simpa using (pow_right_strictAnti₀ (by norm_num : (0:ℚ)<1/4)
    (by norm_num : (1/4:ℚ)<1)).antitone (show 1≤m by omega)

variable {s t u v : Trunk.Side}

lemma EdgePoint.small_cases (e : EdgePoint s t u v) (diff : leaves t≠leaves v) :
    ((posStars t).card=0 ∧ spoke t=spoke s) ∨
    (degree s=1 ∧ spoke t=1 ∧ 2≤spoke s ∧ 0<(posStars t).card) := by
  have a := e.test diff (by norm_num : (0:ℚ)<2) (by norm_num)
  have hs := spoke_positive e.edge
  have ht := spoke_positive e.single
  have hd : 0<degree s := Trunk.centre_positive e.trees.left
  rcases eq_zero_or_pos (posStars t).card with none|pos
  · left
    rw [none,pow_zero] at a
    refine ⟨none,(pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).injective ?_⟩
    linarith
  obtain ⟨lt,small⟩ := large_test (one_lt_pow₀ (by norm_num) hs.ne')
    (one_lt_pow₀ (by norm_num) ht.ne') (high_pow pos) (one_lt_pow₀ (by norm_num) hd.ne') a
  have d : degree s=1 := by
    by_contra ne
    have k := (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).monotone
      (show 2≤degree s by omega)
    linarith
  have h := e.test diff (by norm_num : (0:ℚ)<1/4) (by norm_num)
  rw [d,pow_one] at h
  have b := small_test (by positivity) (small_pow hs) (by positivity)
    (by positivity) (small_pow pos) h
  have t1 : spoke t=1 := by
    by_contra ne
    have k := (pow_right_strictAnti₀ (by norm_num : (0:ℚ)<1/4)
      (by norm_num : (1/4:ℚ)<1)).antitone (show 2≤spoke t by omega)
    linarith
  have ts := (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).lt_iff_lt.mp lt
  exact .inr ⟨d,t1,by omega,pos⟩

end D7.RowRec
end

-- Original module D7.RowRecStarEnds
/-! # The possible neighbour lists at the exceptional isolate -/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves widths zeroRows positive direct centreType childType children)
open D7.Zero (posStars centreSum typeValue neighbours)

variable {s t u v : Trunk.Side}

lemma no_others {s : Trunk.Side} (hs : (zeroRows s).card=1) (d : degree s=1) :
    (posStars s).card=0 := by
  rw [D7.Zero.active_count,Trunk.zero_widths,hs] at d
  omega

lemma empty_neighbour (y z : ℚ) (h : (posStars s).card=0) : centreSum y z s=0 := by
  have e : (neighbours s).card=0 := by
    rw [D7.Zero.neighbours_card,D7.Zero.active_count,h,zero_add,Nat.sub_self]
  rw [D7.Zero.centre_value,Multiset.card_eq_zero.mp e]
  simp [typeValue]

lemma EdgePoint.short_bare (e : EdgePoint s t u v) (d : degree s=1) (y z : ℚ) :
    centreSum y z s-centreSum y z u=0 := by
  rw [empty_neighbour _ _ (no_others e.edge d),
    empty_neighbour _ _ (no_others e.fst (e.radius.symm.trans d)),sub_self]

lemma EdgePoint.short_lit (e : EdgePoint s t u v) (diff : leaves t≠leaves v)
    (none : (posStars t).card=0) :
    direct s=direct u ∧ 2≤degree s ∧
      centreType t ::ₘ ((positive s).map childType)=centreType v ::ₘ ((positive u).map childType) := by
  have a := (D7.Zero.no_posStars none).1
  have b := (D7.Zero.no_posStars (e.neighbours.symm.trans none)).1
  have h := marked_inner e.toOne
  rw [a,b,add_zero,add_zero] at h
  have nz : positive s≠0 := by
    intro z
    have q : centreType v∈centreType t ::ₘ ((positive s).map childType) := by rw [h];simp
    rw [z,Multiset.map_zero,Multiset.cons_zero,Multiset.mem_singleton] at q
    exact diff (congrArg Prod.snd q.symm)
  have n : 2≤(children s).card := by
    rw [Trunk.zero_child_count,Trunk.zero_widths,e.edge]
    have := Multiset.card_pos.mpr nz
    omega
  refine ⟨?_,by rw [Trunk.degree_eq];omega,h⟩
  rcases State.branching_centres e.trees with ⟨l,_⟩|⟨l,_⟩
  · exact l.2 n
  rw [l.1,Trunk.zero_child_count,b,Trunk.zero_widths,e.snd,Multiset.card_zero] at n
  omega

lemma EdgePoint.lit_charge (e : EdgePoint s t u v) (diff : leaves t≠leaves v)
    (none : (posStars t).card=0) (y z : ℚ) :
    centreSum y z s-centreSum y z u= -y*(z^leaves t-z^leaves v) := by
  obtain ⟨d,_,h⟩ := e.short_lit diff none
  have he := congrArg (typeValue y z) h
  have wt : degree t=1 := by rw [e.far,none]
  have wv := e.other_degree.symm.trans wt
  have k (t : Trunk.Side) (ht : degree t=1) : (centreType t).1=1 := ht
  have l (t : Trunk.Side) : (centreType t).2=leaves t := rfl
  simp only [typeValue,Multiset.map_cons,Multiset.sum_cons,k t wt,k v wv,l,pow_one] at he
  rw [D7.Zero.centre_value,D7.Zero.centre_value,D7.Zero.neighbours_parts,D7.Zero.neighbours_parts,d]
  simp only [typeValue,Multiset.map_add,Multiset.sum_add]
  linear_combination he

lemma regular_two : D7.Zero.RegularShares (2:ℚ) 1 := by
  intro n hn
  exact ⟨by unfold D7.Zero.offFactor;positivity,
    sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) hn.ne').ne⟩

lemma regular_quarter : D7.Zero.RegularShares (1/4:ℚ) (-5/2) := by
  intro n hn
  have p := small_pow hn
  unfold D7.Zero.offFactor D7.Zero.onFactor
  constructor <;> linarith

lemma two_label_ne (diff : leaves t≠leaves v) :
    (3/2:ℚ)^leaves t-(3/2:ℚ)^leaves v≠0 :=
  sub_ne_zero.mpr ((pow_right_strictMono₀ (by norm_num : (1:ℚ)<3/2)).injective.ne diff)

end D7.RowRec
end

-- Original module D7.RowRecStarHead
/-! # The positive head is fixed whenever its side has an isolate -/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves widths zeroRows centreType)
open D7.Zero (posStars)

variable {s t u v : Trunk.Side}

lemma EdgePoint.lit_identity (e : EdgePoint s t u v) (diff : leaves t≠leaves v)
    (none : (posStars t).card=0) (same : spoke t=spoke s) {y a : ℚ}
    (hy : y≠0) (hy' : y≠1) (ha : a≠0) (rule : y+a=3/2*(1+a))
    (reg : D7.Zero.RegularShares y a) :
    (1-y^degree s)*(tipCharge (3/2:ℚ) s-tipCharge (3/2:ℚ) u) +
    (y-1)*((3/2:ℚ)^leaves t-(3/2:ℚ)^leaves v)=0 := by
  have k := e.equation y (3/2) a hy hy' ha rule reg
  rw [e.lit_charge diff none,none,pow_zero,same] at k
  have regS : 1+a*y^spoke s≠0 := (reg _ (spoke_positive e.edge)).1
  apply mul_left_cancel₀ (mul_ne_zero regS (pow_ne_zero (spoke s) hy))
  unfold edgeInfo headCoefficient edgeValue at k
  linear_combination k

lemma EdgePoint.lit_impossible (e : EdgePoint s t u v) (diff : leaves t≠leaves v)
    (none : (posStars t).card=0) (same : spoke t=spoke s) : False := by
  have d := (e.short_lit diff none).2.1
  have l := e.lit_identity diff none same (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) regular_two
  have r := e.lit_identity diff none same (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) regular_quarter
  have big : (4:ℚ)≤2^degree s := by
    have high := (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).monotone d
    norm_num at high
    exact high
  have k : (1-(1/4:ℚ)^degree s) - (1-(2:ℚ)^degree s)*(1/4-1)≠0 :=
    ne_of_lt (by have : (0:ℚ)<(1/4:ℚ)^degree s := by positivity
                 linarith)
  apply mul_ne_zero k (two_label_ne diff)
  linear_combination (1-(1/4:ℚ)^degree s)*l-(1-(2:ℚ)^degree s)*r

lemma charge_large {p k : ℕ} (hp : 2≤p) (hk : 0<k) :
    headCoefficient (2:ℚ) 1 2 (2^p) 2 (2^k)<0 := by
  have big : (4:ℚ)≤2^p := by
    have high := (pow_right_strictMono₀ (by norm_num : (1:ℚ)<2)).monotone hp
    norm_num at high
    exact high
  have high := high_pow hk
  have h : edgeValue (2:ℚ) (2^p) 1<0 := by unfold edgeValue;linarith
  rw [headCoefficient]
  exact add_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h (by norm_num)) (by linarith))
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by norm_num))

lemma charge_small {p k : ℕ} (hp : 2≤p) (hk : 0<k) :
    headCoefficient (1/4:ℚ) (-5/2) (1/4) ((1/4)^p) (1/4) ((1/4)^k)<0 := by
  have small : (1/4:ℚ)^p≤1/16 := by
    have r := (pow_right_strictAnti₀ (by norm_num : (0:ℚ)<1/4) (by norm_num)).antitone hp
    norm_num at r
    exact r
  have low := small_pow hk
  have h : 0<edgeValue (1/4:ℚ) ((1/4)^p) (-5/2) := by unfold edgeValue;linarith
  rw [headCoefficient]
  exact add_neg (mul_neg_of_pos_of_neg (mul_pos h (by norm_num)) (by linarith))
    (mul_neg_of_pos_of_neg (mul_pos (by positivity) (by linarith)) (by norm_num))

lemma opposite_equations {a b x y c d : ℚ} (ha : a<0) (hb : 0<b) (hx : x<0) (hy : y<0)
    (hd : d≠0) (l : a*c+d*x=0) (r : b*c+d*y=0) : False := by
  have h : b*x-a*y<0 := sub_neg.mpr ((mul_neg_of_pos_of_neg hb hx).trans
    (mul_pos_of_neg_of_neg ha hy))
  apply mul_ne_zero hd h.ne
  linear_combination b*l-a*r

lemma EdgePoint.bare_impossible (e : EdgePoint s t u v) (diff : leaves t≠leaves v)
    (d : degree s=1) (r : spoke t=1) (hp : 2≤spoke s) (hk : 0<(posStars t).card) : False := by
  have h := e.equation 2 (3/2) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) regular_two
  have g := e.equation (1/4) (3/2) (-5/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) regular_quarter
  rw [e.short_bare d,d,r,pow_one,edgeInfo,mul_zero,zero_add,←mul_assoc] at h g
  exact opposite_equations (by apply mul_neg_of_pos_of_neg (by norm_num)
                               exact mul_neg_of_pos_of_neg (by positivity) (by norm_num))
    (by apply mul_pos (by norm_num);positivity) (charge_large hp hk) (charge_small hp hk)
    (two_label_ne diff) h g

theorem EdgePoint.head_label (e : EdgePoint s t u v) : leaves t=leaves v := by
  by_contra diff
  rcases e.small_cases diff with ⟨n,h⟩|⟨d,r,p,k⟩
  · exact e.lit_impossible diff n h
  exact e.bare_impossible diff d r p k

theorem StarData.mark (e : StarData s t u v) (ht : zeroRows t≠0) : centreType t=centreType v := by
  by_cases big : 2≤(zeroRows s).card
  · exact e.long_head ht big
  have ne := Multiset.card_pos.mpr e.present
  have edge : (zeroRows s).card=1 := by omega
  refine Prod.ext (e.head_degree ht) ?_
  change leaves t=leaves v
  by_cases many : 2≤(zeroRows t).card
  · exact (formal_unknown many (fun _ h => D7.Zero.zero_row_positive h)
      (star_single_factor e.toOne edge (e.count.symm.trans edge))).1
  have p := Multiset.card_pos.mpr ht
  exact EdgePoint.head_label ⟨e,edge,by omega⟩

end D7.RowRec
end

-- Original module D7.RowRecStarCharge
/-!
# Marking the positive centre when there are no isolated rows

With an isolated row the positive head has already been determined.
Otherwise its contribution to the first variation is a single extra
term in the list of neighbours of the zero centre.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree leaves widths zeroRows centreType)
open D7.Zero (plain chosen rowWeight phi psi centreSum typeValue neighbours residualSum)

variable {K : Type} [Field K] (y z a : K) {s t u v : Trunk.Side}

def markedHeads (s t : Trunk.Side) :=
  if zeroRows t=0 then centreType t ::ₘ neighbours s else neighbours s

def starLoad (s t : Trunk.Side) :=
  typeValue y z (markedHeads s t) + rowWeight z (psi y) s

def rawStar (s t : Trunk.Side) :=
  plain y a s * rowWeight z (phi y a) s + a*chosen y s*starLoad y z s t

def rawPole (s t : Trunk.Side) :=
  rawStar y z a s t + starWeight y a s*rowWeight z (phi y a) t

lemma regular_plain (reg : D7.Zero.RegularShares y a) (s : Trunk.Side) :
    plain y a s ≠ 0 := by
  rw [plain,D7.Zero.offWeight,Ne,Multiset.prod_eq_zero_iff]
  intro h
  obtain ⟨p,hp,e⟩ := Multiset.mem_map.mp h
  exact (reg _ (Trunk.widths_positive s _ hp)).1 e

lemma star_extra (s t : Trunk.Side) :
    starLoad y z s t = rowWeight z (phi y a) s+residualSum y z a s+
      if zeroRows t=0 then headEntry y z t else 0 := by
  rw [starLoad,←D7.Zero.split_sum,D7.Zero.centre_value,markedHeads]
  split
  · next h =>
      have hw : widths t=0 := by simp [widths,h]
      rw [typeValue,Multiset.map_cons,Multiset.sum_cons,←D7.Zero.typeValue,
        headEntry,show (centreType t).1=degree t from rfl,show (centreType t).2=leaves t from rfl,
        D7.Zero.active_count,hw,Multiset.card_zero,add_zero]
      ring
  rw [add_zero]

lemma star_charge (s t : Trunk.Side) :
    rawPole y z a s t =
      (plain y a s+a*chosen y s)*summedLabels y z a s t +
      a*chosen y s*residualSum y z a s + a*chosen y s*
        (if zeroRows t=0 then headEntry y z t else 0) := by
  rw [rawPole,rawStar,star_extra y z a,starWeight,summedLabels]
  ring

lemma StarData.no_other (e : StarData s t u v) (ht : zeroRows t=0) : zeroRows v=0 := by
  rw [←Multiset.card_eq_zero,←e.other_count,ht,Multiset.card_zero]

lemma StarData.raw_eq (e : StarData s t u v) (hy : y≠0) (hy' : y≠1) (rule : y+a=z*(1+a))
    (reg : D7.Zero.RegularShares y a) : rawPole y z a s t=rawPole y z a u v := by
  have k := raw_comparison y z a e hy rule reg
  have ps : plain y a s=plain y a u := by rw [plain,plain,e.spokes]
  have cs : chosen y s=chosen y u := by rw [chosen,chosen,e.radius,e.spokes]
  rw [star_charge,star_charge,←ps,←cs]
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hy'.symm) (regular_plain y a reg t))
  by_cases ht : zeroRows t=0
  · have hw : widths t=0 := by simp [widths,ht]
    have sp : slotValue y (plain y a s) (a*chosen y s) (plain y a t) (isoProduct y a t)
        (widths t).card = (1-y)*plain y a t*(a*chosen y s) := by
      simp only [slotValue,plain,D7.Zero.offWeight,isoProduct,hw,Multiset.map_zero,Multiset.prod_zero,
        Multiset.card_zero,pow_zero]
      ring
    rw [sp] at k
    rw [ite_eq_left ht,ite_eq_left (e.no_other ht)]
    linear_combination k
  have hv : zeroRows v≠0 := fun h => ht (e.reversed.no_other h)
  have eq : headEntry y z t=headEntry y z v := by
    rw [headEntry,headEntry,e.head_count ht,show leaves t=leaves v from congrArg Prod.snd (e.mark ht)]
  rw [eq,sub_self,zero_mul,add_zero] at k
  rw [ite_eq_right ht,ite_eq_right hv]
  linear_combination k

end D7.RowRec
end

-- Original module D7.RowRecStarSite
/-!
# Reading terminal labels at the pole of an isolate

The substitution z = y + (y-1)/(y^p-1) is unbounded on rational
arguments y>1 and hence still distinguishes all label multisets.
At that substitution the star component does not vanish.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.RowRec
open Trunk (degree widths zeroRows)
open D7.Zero (formalZ LabelField labelSum embedY varY constY)

variable {p : ℕ} {s t u v : Trunk.Side}

def slotRoot {K : Type} [Field K] (y : K) (p : ℕ) := y+(y-1)/(y^p-1)

lemma slotRoot_gt (hp : 0<p) {y : ℚ} (hy : 1<y) : y<slotRoot y p :=
  lt_add_of_pos_right _ (div_pos (sub_pos.mpr hy) (sub_pos.mpr (one_lt_pow₀ hy hp.ne')))

lemma slotRoot_at (hp : 0<p) {y : ℚ} (hy : 1<y) :
    AtValue y (slotRoot formalZ p) (slotRoot y p) :=
  (at_var y).add (((at_var y).sub (at_one _)).div (((at_var y).pow p).sub (at_one _))
    (sub_ne_zero.mpr (one_lt_pow₀ hy hp.ne').ne'))

lemma slotRoot_ne (hp : 0<p) : slotRoot formalZ p≠1 := by
  intro h
  have e : 1<(2:ℚ) := by norm_num
  have a := slotRoot_at hp e
  rw [h] at a
  exact (e.trans (slotRoot_gt hp e)).ne' (a.unique (at_one _))

lemma slotRoot_tilt (hp : 0<p) :
    (formalZ-slotRoot formalZ p)/(slotRoot formalZ p-1)= -(formalZ^p)⁻¹ := by
  have e := div_mul_cancel₀ (formalZ-1) (sub_ne_zero.mpr (formal_powers p hp))
  rw [div_eq_iff (sub_ne_zero.mpr (slotRoot_ne hp))]
  have hz : formalZ≠0 := D7.Zero.varY_ne ℚ
  apply mul_right_cancel₀ (pow_ne_zero p hz)
  rw [mul_right_comm _ _ (formalZ^p),neg_mul,inv_mul_cancel₀ (pow_ne_zero _ hz)]
  unfold slotRoot
  linear_combination -e

lemma slotRoot_inj (hp : 0<p) : Function.Injective (labelSum (slotRoot formalZ p)) := by
  intro c d h
  apply curve_injective
  apply eq_of_infinite_eval_eq
  apply Set.infinite_of_forall_exists_gt
  intro x
  obtain ⟨y,hy⟩ := exists_gt (max 1 x)
  have u := (le_max_left _ _).trans_lt hy
  refine ⟨slotRoot y p,?_,((le_max_right _ _).trans_lt hy).trans (slotRoot_gt hp u)⟩
  have a (k : Row) : AtValue y (labelSum (slotRoot formalZ p) k) (labelSum (slotRoot y p) k) :=
    at_sum _ _ _ (fun _ _ => (slotRoot_at hp u).pow _)
  change eval _ _=eval _ _
  rw [curve_at,curve_at]
  exact (a c).unique (h.symm ▸ a d)

lemma star_eval (s : Trunk.Side) (a : LabelField) :
    eval₂ (embedY ℚ) a (D7.Zero.star (degree s) (widths s))=starWeight formalZ a s := by
  have q (M : D7.Zero.Weights) : eval₂ (embedY ℚ) a (D7.Zero.P M) =
      D7.Zero.offWeight formalZ a M := by
    induction M using Multiset.induction_on with
    | empty => simp [D7.Zero.offWeight]
    | cons p M ih =>
      rw [D7.Zero.P_cons,eval₂_mul,ih,D7.Zero.factor,eval₂_add,eval₂_one,eval₂_mul,eval₂_X,
        eval₂_C,map_pow,D7.Zero.offWeight,D7.Zero.offWeight,Multiset.map_cons,Multiset.prod_cons]
      rfl
  rw [D7.Zero.star,eval₂_add,q,eval₂_mul,eval₂_X,eval₂_C]
  simp [starWeight,D7.Zero.plain,D7.Zero.chosen,D7.Zero.onWeight,D7.Zero.head,D7.Zero.Q,
    map_multiset_prod,formalZ,varY]
  exact .inl (.inl rfl)

lemma StarData.star_root (e : StarData s t u v) (p : ℕ) :
    starWeight formalZ (-(formalZ^p)⁻¹) s≠0 := by
  rw [←star_eval]
  exact D7.Zero.star_nonvanishing _ (D7.Zero.embedY_inj _) (Trunk.centre_positive e.trees.left)
    (Trunk.widths_positive s) (by simpa [widths] using e.present) p

end D7.RowRec
end

-- Original module D7.RowRecStarResidue
/-!
# The residue of each family of rows

Only an isolate contributes a pole. The same width on a spoke
contributes no residue, since the unselected product then vanishes.
-/

noncomputable section
namespace D7.RowRec
open Trunk (degree widths zeroRows)
open D7.Zero (formalZ LabelField labelSum varY constY RatY plain chosen phi psi offFactor
  rowWeight bucket)

variable {K : Type} [Field K] {r z y a : K} {Z Y A : RatY K}

lemma AtValue.plain_at (hy : AtValue r Y y) (ha : AtValue r A a) (s : Trunk.Side) :
    AtValue r (plain Y A s) (plain y a s) :=
  at_product _ _ _ fun p _ => (at_one _).add (ha.mul (hy.pow p))

lemma AtValue.chosen_at (hy : AtValue r Y y) (s : Trunk.Side) :
    AtValue r (chosen Y s) (chosen y s) :=
  (hy.pow _).mul (at_product _ _ _ fun p _ => (at_one _).sub (hy.pow p))

lemma AtValue.types_at (hy : AtValue r Y y) (hz : AtValue r Z z) (m : Multiset Trunk.Kind) :
    AtValue r (D7.Zero.typeValue Y Z m) (D7.Zero.typeValue y z m) :=
  at_sum _ _ _ fun i _ => (hy.pow i.1).mul (hz.pow i.2)

lemma AtValue.row_at (hz : AtValue r Z z) (f : ℕ → RatY K) (g : ℕ → K)
    (h : ∀ p : ℕ, 0<p → AtValue r (f p) (g p)) (s : Trunk.Side) :
    AtValue r (rowWeight Z f s) (rowWeight z g s) :=
  at_sum _ _ _ fun _ hc => (h _ (D7.Zero.zero_row_positive hc)).mul
    (at_sum _ _ _ fun _ _ => hz.pow _)

lemma AtValue.load_at (hy : AtValue r Y y) (hz : AtValue r Z z)
    (h : ∀ p : ℕ, 0<p → y^p≠1) (s t : Trunk.Side) :
    AtValue r (starLoad Y Z s t) (starLoad y z s t) :=
  (hy.types_at hz _).add (hz.row_at _ _ (fun p hp => (hy.pow p).neg.div
    ((at_one _).sub (hy.pow p)) (sub_ne_zero.mpr (h p hp).symm)) s)

def poleRow (p k : ℕ) : K := if p=k then -1 else 0

lemma pole_row (p : ℕ) (s : Trunk.Side) (z : K) :
    rowWeight z (poleRow p) s= -labelSum z (bucket s p) := by
  have e (B : Side) : (B.map (fun c => poleRow p c.card*labelSum z c)).sum =
      -labelSum z (group B p).sum := by
    induction B using Multiset.induction_on with
    | empty => simp [labelSum,group]
    | cons c B ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,ih]
      by_cases h : p=c.card <;> simp [poleRow,group,h,D7.Zero.label_sum_add,add_comm]
  exact e _

lemma off_root {p : ℕ} (hp : 0 < p) :
    AtValue (slotRoot formalZ p) (starTilt formalZ) (-(formalZ^p)⁻¹) := by
  rw [←slotRoot_tilt hp]
  exact tilt_at _ _ (slotRoot_ne hp)

lemma off_zero (p : ℕ) : offFactor formalZ (-(formalZ^p)⁻¹) p=0 := by
  rw [offFactor,neg_mul,inv_mul_cancel₀ (pow_ne_zero _ (show formalZ≠0 from D7.Zero.varY_ne _)), add_neg_cancel]

lemma off_other {p k : ℕ} (h : p≠k) : offFactor formalZ (-(formalZ^p)⁻¹) k≠0 := by
  intro eq
  have nz : formalZ≠0 := D7.Zero.varY_ne _
  apply h
  apply D7.Zero.independent_powers ℚ
  change formalZ^p=formalZ^k
  rw [offFactor,neg_mul,←sub_eq_add_neg,sub_eq_zero] at eq
  rw [←mul_inv_cancel_left₀ (pow_ne_zero p nz) (formalZ^k),←eq,mul_one]

def slotDen (p : ℕ) := offFactor (constY formalZ) (starTilt formalZ) p

lemma slotDen_zero {p : ℕ} (hp : 0<p) :
    AtValue (slotRoot formalZ p) (slotDen p) 0 := by
  rw [←off_zero p]
  exact (at_one _).add ((off_root hp).mul ((at_literal _ _).pow p))

lemma slotDen_phi {p : ℕ} (hp : 0<p) (k : ℕ) :
    AtValue (slotRoot formalZ p) (slotDen p*phi (constY formalZ) (starTilt formalZ) k)
      (poleRow p k) := by
  have x := (off_root hp).mul ((at_literal _ formalZ).pow k)
  by_cases h : p=k
  · subst k
    rw [poleRow,ite_eq_left rfl,phi,slotDen,mul_div_cancel₀ _
      ((tilt_regular D7.Zero.formalZ_ne formal_powers p hp).1)]
    rwa [neg_mul,inv_mul_cancel₀ (pow_ne_zero _ (show formalZ≠0 from D7.Zero.varY_ne _))] at x
  have w := (slotDen_zero hp).mul (x.div ((at_one _).add x) (off_other h))
  rw [zero_mul] at w
  rw [poleRow,ite_eq_right h]
  exact w

lemma slotDen_rows {p : ℕ} (hp : 0<p) (s : Trunk.Side) :
    AtValue (slotRoot formalZ p)
      (slotDen p*rowWeight (varY LabelField) (phi (constY formalZ) (starTilt formalZ)) s)
      (-labelSum (slotRoot formalZ p) (bucket s p)) := by
  rw [←D7.Zero.row_weight_scale,←pole_row]
  exact (at_var _).row_at _ _ (fun k _ => slotDen_phi hp k) s

end D7.RowRec
end
