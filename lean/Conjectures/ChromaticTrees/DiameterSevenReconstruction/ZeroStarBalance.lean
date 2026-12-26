import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroStarPassive

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroStarSquare
/-!
# First coefficients and the logarithmic second coefficient

The unselected product is compared through order two, keeping the
row-dependent part of its logarithmic second coefficient explicit.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {K : Type} [Field K] (y z a : K) {s t u v : Trunk.Side}

def rowSecond (s : Trunk.Side) :=
  ((zeroRows s).map (mixSecond y z (mixLeft y 0) (mixRight y a 0))).sum

lemma linear_sum (i : Fin 3) (h : widths s=widths u)
    (hs : ∀ p, bucket s p=bucket u p) :
    ((zeroRows s).map (mixFirst y z (mixLeft y i) (mixRight y a i))).sum =
    ((zeroRows u).map (mixFirst y z (mixLeft y i) (mixRight y a i))).sum := by
  let f := mixLeft y i
  let g := mixRight y a i
  let S := (widths s).toFinset
  have inc (s : Trunk.Side) : ∀ c ∈ zeroRows s, c.card ∈ (widths s).toFinset :=
    fun c hc => Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨c,hc,rfl⟩)
  rw [grouped_values _ S _ (inc s),grouped_values (zeroRows u) S _ (by unfold S;rw [h];exact inc u)]
  apply Finset.sum_congr rfl
  intro p _
  have k (w : Trunk.Side) :
      ((RowRec.group (zeroRows w) p).map (mixFirst y z f g)).sum =
      (widths w).count p • (mixA y f g p / mixBase y f g p) +
        (mixB y f g p / mixBase y f g p)*labelSum z (bucket w p) := by
    let l := mixA y f g p / mixBase y f g p
    let r := mixB y f g p / mixBase y f g p
    have e : (RowRec.group (zeroRows w) p).map (mixFirst y z f g) =
        (RowRec.group (zeroRows w) p).map fun c =>
          l+r*labelSum z c+0*labelSum (z^2) c+0*labelSum z c^2 := by
      apply Multiset.map_congr rfl
      intro c hc
      rw [mixFirst,←(Multiset.mem_filter.mp hc).2]
      unfold l r
      ring
    rw [e,row_series_total,zero_mul,zero_mul,add_zero,add_zero]
    rfl
  exact (k s).trans (by rw [h,hs];exact (k u).symm)

lemma dark_terms (h : AllRegular y a) (s : Trunk.Side) (i : Fin 3) :
    TwoTerms (darkPart y z a (zeroRows s) i)
      (((widths s).map (mixBase y (mixLeft y i) (mixRight y a i))).prod)
      (((zeroRows s).map (mixFirst y z (mixLeft y i) (mixRight y a i))).sum)
      (((zeroRows s).map (mixSecond y z (mixLeft y i) (mixRight y a i))).sum) := by
  rw [widths,Multiset.map_map]
  exact two_terms_prod _ (b:=fun c : Row => mixBase y (mixLeft y i) (mixRight y a i) c.card)
    (fun c hc => terms_mixture y z _ _ h.1 c (mix_base_ne _ _ h i _ (zero_row_positive hc)))

lemma dark_initial (h : AllRegular y a) (w : widths s=widths u)
    (hs : ∀ p, bucket s p=bucket u p) (i : Fin 3) :
    firstJet (darkPart y z a (zeroRows s) i) =
      firstJet (darkPart y z a (zeroRows u) i) := by
  have l := dark_terms y z a h s i
  have r := dark_terms y z a h u i
  rw [w,linear_sum y z a i w hs] at l
  ext
  · rw [(firstJet_coeff _).1,(firstJet_coeff _).1,l.base,r.base]
  rw [(firstJet_coeff _).2,(firstJet_coeff _).2,l.slope,r.slope]

lemma dark_log_change (h : AllRegular y a) (w : widths s=widths u)
    (hs : ∀ p, bucket s p=bucket u p) :
    2*((darkPart y z a (zeroRows s) 0).coeff 2-(darkPart y z a (zeroRows u) 0).coeff 2) =
      (darkPart y z a (zeroRows s) 0).coeff 0*(rowSecond y z a s-rowSecond y z a u) := by
  have l := dark_terms y z a h s 0
  have r := dark_terms y z a h u 0
  rw [w,linear_sum y z a 0 w hs] at l
  rw [l.base,rowSecond,rowSecond]
  linear_combination l.twice-r.twice

lemma only_dark (ht : effective t=0) :
    leftState X X (C y) (C z) ((1+X)*C a) t = darkPart y z a (zeroRows t) 0 ∧
    rightState X X (C y) (C z) ((1+X)*C a) t = (C z)^leaves t*darkPart y z a (zeroRows t) 1 := by
  obtain ⟨p,d⟩ := effective_zero ht
  have k (c : Row) :
      darkTerm X X (C y) (C z) ((1+X)*C a) 1 X c =
        mixture y z (mixLeft y 0) (mixRight y a 0) c := by
    simp [darkTerm,mixture,mixLeft,mixRight,regular_series,dark_series]
    ring
  have l (c : Row) :
      darkTerm X X (C y) (C z) ((1+X)*C a) (C y) X c =
        mixture y z (mixLeft y 1) (mixRight y a 1) c := by
    simp [darkTerm,mixture,mixLeft,mixRight,regular_series,dark_series]
    ring
  simp only [leftState,rightState,ordinaryTerm,ht,p,d,pow_zero,Multiset.map_zero,
    Multiset.prod_zero,terminalProd,one_mul,darkPart,funext k,funext l,and_self]

end D7.Zero
end

-- Original module D7.ZeroStarJoin
/-!
# Removing terms that select the marked centre

They have an explicit factor X, so their second coefficient uses only
the already observed first coefficients. The factor remaining on the
side of the isolates is the ordinary unselected row product.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {K : Type} [Field K] (y z a : K) {s t u v : Trunk.Side}

def starPoly (s : Trunk.Side) :=
  statePoly y z a s 0 + X*statePoly y z a s 1 + (1+X)*C a*statePoly y z a s 2

def litPoly (s t : Trunk.Side) :=
  (C y*(statePoly y z a s 0 + X*statePoly y z a s 1) +
    (1+X)*C a*statePoly y z a s 2) * ((C z)^leaves t * darkPart y z a (zeroRows t) 1)

lemma star_polynomial (ht : effective t=0) (hl : leaves t≠0) :
    scaledCore (n:=2) X X (C y) (C z) ((1+X)*C a) s t =
      C y*(starPoly y z a s * darkPart y z a (zeroRows t) 0) + X*litPoly y z a s t := by
  have k := upper_states X X (C y) (C z) ((1+X)*C a) s
  rw [core_join_three,no_third _ _ _ _ _ hl,(only_dark y z a ht).1,
    (only_dark y z a ht).2,starPoly,litPoly]
  unfold statePoly
  rw [k.1,k.2]
  ring

lemma star_poly_base (hy : y≠0) (hs : leaves s=0) :
    (starPoly y z a s).coeff 0=RowRec.starWeight y a s := by
  have l (p : ℕ) : mixBase y (mixLeft y 0) (mixRight y a 0) p=offFactor y a p :=
    mix_at_zero y a 0 p
  have d (p : ℕ) : mixBase y (mixLeft y 2) (mixRight y a 2) p=y*onFactor y p :=
    mix_at_zero y a 2 p
  have w : (widths s).card≤Trunk.degree s := by rw [active_count];omega
  rw [starPoly,coeff_add,coeff_add,zero_product_coeff,zero_product_coeff,zero_product_coeff,
    coeff_add,show (1:Polynomial K).coeff 0=1 by simp,coeff_X_zero,coeff_C_zero,add_zero,one_mul,zero_mul,add_zero,
    state_zero _ _ _ hy hs,state_zero _ _ _ hy hs,RowRec.starWeight,stateBase,stateBase,
    funext l,funext d,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,
    show brightBase y 0=1 from rfl,show brightBase y 2=y from rfl,one_pow,one_mul,
    ←mul_assoc (y^_),←pow_add,Nat.sub_add_cancel w]
  rfl

lemma bright_empty_labels (h : positive s=0) : brightLabels s=0 := by
  have k := tip_split s
  rw [bright_all,h,Multiset.map_zero,Multiset.sum_zero,add_zero] at k
  exact add_right_cancel (k.trans (zero_add _).symm)

lemma Spoked.star_coeff (e : Spoked s t u v) (hs : positive s=0)
    (h : AllRegular y a) (i : Fin 3) : firstJet (statePoly y z a s i)=firstJet (statePoly y z a u i) := by
  have hu := e.left_empty hs
  rw [state_formula y z a e.bare,state_formula y z a e.bare',map_mul,map_mul,
    dark_initial y z a h e.spokes e.close,brightPart,brightPart,bright_empty_labels hs,
    bright_empty_labels hu,neighbours_parts,neighbours_parts,hs,hu,e.tips]

lemma Spoked.star_first (e : Spoked s t u v) (hs : positive s=0)
    (h : AllRegular y a) : firstJet (starPoly y z a s)=firstJet (starPoly y z a u) := by
  simp only [starPoly,map_add,map_mul,e.star_coeff y z a hs h]

lemma Spoked.lit_first (e : Spoked s t u v) (hs : positive s=0) (ht : effective t=0)
    (h : AllRegular y a) : firstJet (litPoly y z a s t)=firstJet (litPoly y z a u v) := by
  have hc : leaves t=leaves v := congrArg Prod.snd (e.head ht)
  simp only [litPoly,map_add,map_mul,e.star_coeff y z a hs h,hc,dark_initial y z a h e.isolates e.away]

lemma first_coeff_eq {p q : Polynomial K} (e : firstJet p=firstJet q) :
    p.coeff 0=q.coeff 0 ∧ p.coeff 1=q.coeff 1 := by
  rw [←(firstJet_coeff p).1,←(firstJet_coeff p).2,←(firstJet_coeff q).1,←(firstJet_coeff q).2,e]
  exact ⟨rfl,rfl⟩

lemma Spoked.second_coeff (e : Spoked s t u v) (hs : positive s=0) (ht : effective t=0)
    (h : AllRegular y a) (ha : y+a=z*(1+a)) :
    (starPoly y z a s * darkPart y z a (zeroRows t) 0).coeff 2 =
    (starPoly y z a u * darkPart y z a (zeroRows v) 0).coeff 2 := by
  have hk : C y*(1+X)+(1+X)*C a=C z*(1+X+(1+X)*C a) := by
    have hh := congrArg (C : K →+* Polynomial K) ha
    rw [map_add,map_mul,map_add,map_one] at hh
    linear_combination (1+X)*hh
  have k := e.trees.core X X (C y) (C z) ((1+X)*C a) hk
  rw [star_polynomial y z a ht e.lit,star_polynomial y z a (e.right_empty ht) e.lit'] at k
  have r := congrArg (fun p : Polynomial K => p.coeff 2) k
  rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_mul,coeff_X_mul,
    (first_coeff_eq (e.lit_first y z a hs ht h)).2] at r
  exact mul_left_cancel₀ h.1 (add_right_cancel r)

theorem Spoked.second_balance (e : Spoked s t u v) (hs : positive s=0) (ht : effective t=0)
    (h : AllRegular y a) (ha : y+a=z*(1+a)) :
    RowRec.starWeight y a s*(rowSecond y z a t-rowSecond y z a v) +
      2*((starPoly y z a s).coeff 2-(starPoly y z a u).coeff 2)=0 := by
  have hz : (darkPart y z a (zeroRows t) 0).coeff 0≠0 := by
    rw [dark_zero _ _ _ h.1]
    apply Multiset.prod_ne_zero
    intro e
    obtain ⟨p,hp,hp'⟩ := Multiset.mem_map.mp e
    exact mix_base_ne y a h _ _ (widths_positive t p hp) hp'
  have r := e.second_coeff y z a hs ht h ha
  obtain ⟨l,o⟩ := first_coeff_eq (e.star_first y z a hs h)
  obtain ⟨b,c⟩ := first_coeff_eq (dark_initial y z a h e.isolates e.away 0)
  rw [two_product_coeff,two_product_coeff,←l,←o,←b,←c,star_poly_base _ _ _ h.1 e.bare] at r
  apply mul_left_cancel₀ hz
  linear_combination 2*r - RowRec.starWeight y a s*dark_log_change y z a h e.isolates e.away

end D7.Zero
end

-- Original module D7.ZeroStarFinite
/-!
# Regularity of the three-state products at a specified pole

Evaluating their coefficients uses only the ring operations. In
particular this is valid even when an individual spoke factor vanishes.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State D7.Edges
open D7.RowRec (AtValue at_zero)

variable {K : Type} [Field K] {r : K} {P Q : Polynomial (RatY K)} {p q : Polynomial K}

structure AtThree (r : K) (P : Polynomial (RatY K)) (p : Polynomial K) : Prop where
  base : AtValue r (P.coeff 0) (p.coeff 0)
  next : AtValue r (P.coeff 1) (p.coeff 1)
  last : AtValue r (P.coeff 2) (p.coeff 2)

lemma AtThree.add (a : AtThree r P p) (b : AtThree r Q q) : AtThree r (P+Q) (p+q) := by
  constructor <;> rw [coeff_add,coeff_add]
  · exact a.base.add b.base
  · exact a.next.add b.next
  exact a.last.add b.last

lemma AtThree.sub (a : AtThree r P p) (b : AtThree r Q q) : AtThree r (P-Q) (p-q) := by
  constructor <;> rw [coeff_sub,coeff_sub]
  · exact a.base.sub b.base
  · exact a.next.sub b.next
  exact a.last.sub b.last

lemma AtThree.mul (a : AtThree r P p) (b : AtThree r Q q) : AtThree r (P*Q) (p*q) := by
  constructor
  · rw [zero_product_coeff,zero_product_coeff]
    exact a.base.mul b.base
  · rw [one_product_coeff,one_product_coeff]
    exact (a.base.mul b.next).add (a.next.mul b.base)
  rw [two_product_coeff,two_product_coeff]
  exact (a.base.mul b.last).add ((a.next.mul b.next).add (a.last.mul b.base))

lemma at_three_C {a : RatY K} {b : K} (h : AtValue r a b) : AtThree r (C a) (C b) := by
  constructor <;> simp [coeff_C,h,at_zero]

lemma at_three_zero (r : K) : AtThree r 0 0 := by simpa using at_three_C (at_zero r)

lemma at_three_one (r : K) : AtThree r 1 1 := by simpa using at_three_C (RowRec.at_one r)

lemma at_three_X (r : K) : AtThree r X X := by
  constructor <;> simp [coeff_X,at_zero,RowRec.at_one]

lemma at_three_prod {I : Type} (s : Multiset I)
    (u : I → Polynomial (RatY K)) (v : I → Polynomial K)
    (h : ∀ i ∈ s, AtThree r (u i) (v i)) : AtThree r (s.map u).prod (s.map v).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using at_three_one r
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons]
    exact (h i (Multiset.mem_cons_self ..)).mul (ih (fun j hj => h j (Multiset.mem_cons_of_mem hj)))

lemma at_three_message {Y Z G : Polynomial (RatY K)} {y z g : Polynomial K}
    (hy : AtThree r Y y) (hz : AtThree r Z z) (hg : AtThree r G g)
    (n : ℕ) (s : Shape n) (i : Fin 3) :
    AtThree r (message X X Y Z G n s i) (message X X y z g n s i) := by
  have tipAt (i : Fin 3) : AtThree r (tip Z i) (tip z i) := by
    rcases states i with rfl|rfl|rfl
    · exact at_three_one r
    · exact hz
    exact at_three_zero r
  induction n generalizing i with
  | zero => exact tipAt i
  | succ n ih =>
    let m : Multiset (Shape n) := s
    have e (j : Fin 3) := at_three_prod m (fun b => message X X Y Z G n b j)
      (fun b => message X X y z g n b j) (fun b _ => ih b j)
    rw [message,message]
    split
    · exact tipAt i
    rcases states i with rfl|rfl|rfl
    · exact ((e 0).add ((at_three_X r).mul (e 1))).add (hg.mul (e 2))
    · exact ((hy.mul (e 0)).add (((at_three_X r).mul hy).mul (e 1))).add (hg.mul (e 2))
    exact ((hy.mul (e 0)).add ((at_three_X r).mul (e 1))).sub ((hy.add (at_three_X r)).mul (e 2))

lemma at_three_star {Y Z A : RatY K} {y z a : K}
    (hy : AtValue r Y y) (hz : AtValue r Z z) (ha : AtValue r A a) (s : Trunk.Side) :
    AtThree r (starPoly Y Z A s) (starPoly y z a s) := by
  have g := ((at_three_one r).add (at_three_X r)).mul (at_three_C ha)
  have h (i : Fin 3) : AtThree r (statePoly Y Z A s i) (statePoly y z a s i) :=
    at_three_prod s _ _ (fun b _ => at_three_message (at_three_C hy) (at_three_C hz) g 2 b i)
  exact ((h 0).add ((at_three_X r).mul (h 1))).add (g.mul (h 2))

end D7.Zero
end

-- Original module D7.ZeroStarPole
/-!
# The double pole of an isolate

After multiplying the logarithmic second coefficient by the square
of the vanishing factor, only the negative square of the first
coefficient remains. No assumption on the spoke sizes is needed.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.RowRec
open D7.Trunk (zeroRows)

variable {K : Type} [Field K] {r y z a : K} {Y Z A : RatY K}

lemma scaled_second_at {P : Polynomial (RatY K)} {p : Polynomial K}
    {L b l q : RatY K} {w : K} (h : AtThree r P p)
    (t : TwoTerms P b l q) (hb : b≠0) (hl : AtValue r L 0) (hw : AtValue r (L/b) w) :
    AtValue r (L^2*q) (-(w*p.coeff 1)^2) := by
  have e : L^2*q=L*(L/b)*(2*P.coeff 2)-((L/b)*P.coeff 1)^2 := by
    rw [t.twice,t.slope]
    field_simp
    ring
  have hn : AtValue r 2 (2:K) := by simpa [one_add_one_eq_two] using (at_one r).add (at_one r)
  rw [e]
  simpa only [zero_mul,zero_sub] using
    ((hl.mul hw).mul (hn.mul h.last)).sub ((hw.mul h.next).pow 2)

lemma at_three_terminal (hy : AtValue r Y y) (hz : AtValue r Z z) (c : Row) :
    AtThree r (terminalSeries Y Z c) (terminalSeries y z c) :=
  at_three_prod c _ _ (fun i _ =>
    (at_three_C hy).add ((at_three_X r).mul (at_three_C (hz.pow i))))

lemma at_three_mixture (hy : AtValue r Y y) (hz : AtValue r Z z) (ha : AtValue r A a)
    (c : Row) :
    AtThree r (mixture Y Z (mixLeft Y 0) (mixRight Y A 0) c)
      (mixture y z (mixLeft y 0) (mixRight y a 0) c) :=
  (((at_three_one r).add ((at_three_X r).mul (at_three_C (hy.pow _)))).mul
    (at_three_terminal (at_one r) hz c)).add
  ((((at_three_one r).add (at_three_X r)).mul (at_three_C ha)).mul
    (at_three_terminal hy hz c))

lemma slot_regular : AllRegular labelZ (starTilt formalZ) := by
  have h : formalZ≠0 := varY_ne _
  refine ⟨constY_ne h,starTilt_ne _,tilt_regular formalZ_ne formal_powers,?_⟩
  intro p _
  have v := tilt_at formalZ formalZ formalZ_ne
  rw [sub_self,zero_div] at v
  exact ((at_literal formalZ formalZ).add (v.mul ((at_literal _ formalZ).pow p))).nonzero
    (by simpa using h)

lemma slot_ratio {p : ℕ} (hp : 0<p) (k : ℕ) :
    AtValue (slotRoot formalZ p)
      (slotDen p/mixBase labelZ (mixLeft labelZ 0) (mixRight labelZ (starTilt formalZ) 0) k)
      (if p=k then 1 else 0) := by
  rw [mix_at_zero]
  change AtValue _ (slotDen p/slotDen k) _
  by_cases h : p=k
  · subst k
    have hn : slotDen p≠0 := (slot_regular.2.2.1 p hp).1
    rw [div_self hn,ite_eq_left rfl]
    exact at_one _
  have w := (slotDen_zero hp).div ((at_one _).add ((off_root hp).mul
    ((at_literal _ formalZ).pow k))) (off_other h)
  rw [zero_div] at w
  rw [ite_eq_right h]
  exact w

lemma slot_slope {p : ℕ} {c : Row} (hc : p=c.card) :
    (mixture formalZ (slotRoot formalZ p) (mixLeft formalZ 0)
      (mixRight formalZ (-(formalZ^p)⁻¹) 0) c).coeff 1 =
    (formalZ^p-1)+(1-formalZ⁻¹)*labelSum (slotRoot formalZ p) c := by
  have h : formalZ≠0 := varY_ne _
  rw [mixture_one _ _ _ _ h,←hc]
  simp [mixA,mixB,mixLeft,mixRight,one_product_coeff,coeff_one,coeff_zero_eq_eval_zero,eval_pow,
    inv_mul_cancel₀ (pow_ne_zero _ h),sub_eq_add_neg]

def slotSquare (p : ℕ) (c : Row) : LabelField :=
  if p=c.card then -((formalZ^p-1)+(1-formalZ⁻¹)*labelSum (slotRoot formalZ p) c)^2 else 0

lemma slot_square {p : ℕ} (hp : 0<p) {c : Row} (hc : 0<c.card) :
    AtValue (slotRoot formalZ p)
      (slotDen p^2*mixSecond labelZ formalY (mixLeft labelZ 0)
        (mixRight labelZ (starTilt formalZ) 0) c) (slotSquare p c) := by
  have hb := mix_base_ne _ _ slot_regular 0 _ hc
  have t := terms_mixture labelZ formalY _ _ slot_regular.1 c hb
  have h := scaled_second_at (at_three_mixture (at_literal _ formalZ) (at_var _) (off_root hp) c)
    t hb (slotDen_zero hp) (slot_ratio hp c.card)
  unfold slotSquare
  by_cases e : p=c.card
  · rw [ite_eq_left e,one_mul,slot_slope e] at h
    rw [ite_eq_left e]
    exact h
  rw [ite_eq_right e,zero_mul,zero_pow (by decide : 2≠0),neg_zero] at h
  rw [ite_eq_right e]
  exact h

lemma slot_square_rows {p : ℕ} (hp : 0<p) (s : Trunk.Side) :
    AtValue (slotRoot formalZ p)
      (slotDen p^2*rowSecond labelZ formalY (starTilt formalZ) s)
      (((zeroRows s).map (slotSquare p)).sum) := by
  rw [rowSecond,←Multiset.sum_map_mul_left]
  apply at_sum
  intro c h
  exact slot_square hp (zero_row_positive h)

end D7.Zero
end

-- Original module D7.ZeroStarIsolates
/-!
# Square sums of the isolates from the actual comparison

The star weight does not vanish at the isolate pole, even in the
presence of a spoke of the same width. The lower terms of the square
are already determined by the grouped labels.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.RowRec
open D7.Trunk (zeroRows widths positive)
open D7.State (effective)

variable {s t u v : Trunk.Side} {p : ℕ}

lemma Spoked.pole_sum (e : Spoked s t u v) (hs : positive s=0) (ht : effective t=0)
    (hp : 0<p) :
    ((zeroRows t).map (slotSquare p)).sum=((zeroRows v).map (slotSquare p)).sum := by
  let r := slotRoot formalZ p
  have hy : AtValue r labelZ formalZ := at_literal r _
  have hz : AtValue r formalY r := at_var r
  have ha := off_root hp
  have hw := (hy.plain_at ha s).add (ha.mul (hy.chosen_at s))
  have h := (slot_square_rows hp t).sub (slot_square_rows hp v)
  rw [←mul_sub] at h
  have q := (at_three_star hy hz ha s).last.sub (at_three_star hy hz ha u).last
  have hn : AtValue r (2:JointField) 2 := by simpa [one_add_one_eq_two] using (at_one r).add (at_one r)
  have k := (hw.mul h).add (((slotDen_zero hp).pow 2).mul (hn.mul q))
  rw [mul_left_comm _ (slotDen p^2),←mul_add,←starWeight,
    e.second_balance labelZ formalY _ hs ht slot_regular (tilt_rule formalZ),mul_zero,
    zero_pow (by decide : 2≠0),zero_mul,add_zero] at k
  exact sub_eq_zero.mp ((mul_eq_zero.mp (k.unique (at_zero r))).resolve_left
    (e.toStarData.star_root p))

lemma slot_square_sum (p : ℕ) (A : RowRec.Side) :
    (A.map (slotSquare p)).sum =
      (profile A).count p • (-((formalZ^p-1)^2)) +
      (-2*(formalZ^p-1)*(1-formalZ⁻¹))*labelSum (slotRoot formalZ p) (group A p).sum +
      (-((1-formalZ⁻¹)^2))*squareTotal (slotRoot formalZ p) A p := by
  let l := formalZ^p-1
  let k := 1-formalZ⁻¹
  let z := slotRoot formalZ p
  have e : (A.map (slotSquare p)).sum = ((group A p).map fun c =>
      -(l^2) + (-2*l*k)*labelSum z c + 0*labelSum (z^2) c + (-(k^2))*labelSum z c^2).sum := by
    induction A using Multiset.induction_on with
    | empty => simp [group]
    | cons c A ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,ih,slotSquare]
      by_cases h : p=c.card
      · simp only [h,ite_true,group,Multiset.filter_cons,Multiset.singleton_add,
          Multiset.map_cons,Multiset.sum_cons]
        unfold l k z
        rw [←h]
        ring
      simp [group,h]
  rw [e,row_series_total,zero_mul,add_zero]

lemma Spoked.square_at (e : Spoked s t u v) (hs : positive s=0) (ht : effective t=0)
    (hp : 0<p) :
    squareTotal (slotRoot formalZ p) (zeroRows t) p =
      squareTotal (slotRoot formalZ p) (zeroRows v) p := by
  have h := e.pole_sum hs ht hp
  have k : 1-formalZ⁻¹≠0 := sub_ne_zero.mpr (Ne.symm (mt inv_eq_one.mp formalZ_ne))
  have eq : profile (zeroRows t)=profile (zeroRows v) := e.isolates
  have he : (group (zeroRows t) p).sum=(group (zeroRows v) p).sum := e.away p
  rw [slot_square_sum,slot_square_sum,eq,he] at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero _ k)) (add_left_cancel h)

lemma square_rows_at (r : ℚ) (A : RowRec.Side) (p : ℕ) :
    eval r (squareRows A p)=squareTotal r A p := by
  change evalRingHom r (squareRows A p)=_
  rw [squareRows,map_multiset_sum,Multiset.map_map,squareTotal]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro c _
  change eval r (form curve c ^ 2)=_
  rw [eval_pow,curve_at]
  rfl

lemma square_slot_inj {A B : RowRec.Side} (hp : 0<p)
    (h : squareTotal (slotRoot formalZ p) A p=squareTotal (slotRoot formalZ p) B p) :
    squareRows A p=squareRows B p := by
  apply eq_of_infinite_eval_eq
  apply Set.infinite_of_forall_exists_gt
  intro x
  obtain ⟨y,hy⟩ := exists_gt (max 1 x)
  have u := (le_max_left _ _).trans_lt hy
  refine ⟨slotRoot y p,?_,((le_max_right _ _).trans_lt hy).trans (slotRoot_gt hp u)⟩
  have a (L : RowRec.Side) : AtValue y (squareTotal (slotRoot formalZ p) L p)
      (squareTotal (slotRoot y p) L p) := by
    apply at_sum
    intro c _
    apply AtValue.pow
    exact at_sum _ _ _ fun i _ => (slotRoot_at hp u).pow i
  change eval _ _=eval _ _
  rw [square_rows_at,square_rows_at]
  exact (a A).unique (h.symm ▸ a B)

theorem Spoked.squares (e : Spoked s t u v) (hs : positive s=0) (ht : effective t=0)
    (p : ℕ) : squareRows (zeroRows t) p=squareRows (zeroRows v) p := by
  by_cases hp : 0<p
  · exact square_slot_inj hp (e.square_at hs ht hp)
  have empty (s : Trunk.Side) : group (zeroRows s) p=0 := by
    apply Multiset.card_eq_zero.mp
    rw [group_card]
    exact Multiset.count_eq_zero.mpr (fun k => hp (Trunk.widths_positive s p k))
  rw [squareRows,squareRows,empty,empty]

end D7.Zero
end

-- Original module D7.ZeroStarStill
/-!
# Reversal when the third entry has one extra order

The marked centre has only isolates, and the star has no positive
child. Retain an extra power of the reversed coordinate before taking
the difference. The entire opposite side is now fixed.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} {K : Type} [CommRing K] (x z a r : K)

def stillWeight (t : Trunk.Side) :=
  revZero x z a r t + r*x*(z^leaves t*revOne x z a r t)

def stillPair (s t : Trunk.Side) :=
  r*(flipped x z a r s*flipped x z a r t) + a*reversedThird x z r s*stillWeight x z a r t

lemma still_reverse (y g : K) (h : r*y=1) (hs : leaves s=0) (hl : leaves t≠0)
    (hp : positive s=0) (ht : effective t=0) :
    stillPair x z (r*g) r s t =
      r^(exponent s+exponent t+2)*scaledCore (n:=2) x x y z g s t := by
  have k := (reversed_entries x z r y g h hs).2.2
  rw [hp,Multiset.card_zero,pow_zero,one_mul] at k
  obtain ⟨l,w⟩ := rev_lit_states x z r y g h t
  rw [ht,pow_zero,one_mul] at l
  rw [stillPair,stillWeight,k,l,w,←side_reverse x z r y g h,←side_reverse x z r y g h,
    core_join_three,no_third _ _ _ _ _ hl,pow_add,pow_add]
  linear_combination -(r^exponent s*r^exponent t*r*
    ((leftState x x y z g s+x*rightState x x y z g s) *
      (leftState x x y z g t+x*rightState x x y z g t) +
      g*upperThree x x y z g s 2 * leftState x x y z g t)) * h

lemma Spoked.still_right (e : Spoked s t u v) (ht : effective t=0) (eq : zeroRows t=zeroRows v) :
    stillPair x z a r u t=stillPair x z a r u v := by
  obtain ⟨p,d⟩ := effective_zero ht
  have hv := e.right_empty ht
  obtain ⟨p',d'⟩ := effective_zero hv
  have b : leaves t=leaves v := congrArg Prod.snd (e.head ht)
  simp only [stillPair,stillWeight,flipped,flippedBase,revZero,revOne,ht,hv,p,d,p',d',b,eq]

variable (x z a r : ℚ)

lemma still_eval (s t : Trunk.Side) :
    eval r (stillPair (C x) (C z) (C a*(1-C z*X)) X s t) =
      stillPair x z (a*(1-z*r)) r s t := by
  unfold stillPair stillWeight revZero revOne reversedThird topDark topLit flipped flippedBase
    flippedLit flippedDark terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map,mul_comm x r]

lemma Spoked.still_identity (e : Spoked s t u v) (hp : positive s=0) (ht : effective t=0)
    (eq : zeroRows t=zeroRows v) (ha : (z-1)*a=1+x) :
    stillPair (C x) (C z) (C a*(1-C z*X)) X s t =
    stillPair (C x) (C z) (C a*(1-C z*X)) X u t := by
  rw [e.still_right _ _ _ _ ht eq]
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (0:ℚ)).mono
  intro r hr
  change 0<r at hr
  change eval r _=eval r _
  rw [still_eval,still_eval]
  let g := a*(r⁻¹-z)
  have he : r⁻¹*(1+x)+g=z*(1+x+g) := by
    unfold g
    linear_combination (z-r⁻¹)*ha
  have hg : r*g = a*(1-z*r) := by
    unfold g
    rw [←mul_assoc,mul_comm r a,mul_assoc,mul_sub,mul_inv_cancel₀ hr.ne']
    ring
  rw [←hg,still_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr.ne') e.bare e.lit hp ht,
    still_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr.ne') e.bare' e.lit' (e.left_empty hp)
      (e.right_empty ht),exponent_total e.trees,e.trees.core _ _ _ _ _ he]

end D7.Zero
end

-- Original module D7.ZeroStarSlope
/-!
# First reversed coefficient of the star's third entry

Every zero row contributes the same constant, namely -1. In its
linear coefficient the terms involving singleton rows and individual
labels are known. Only the sum of the terminal products remains.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} (x z : ℚ)

lemma r_terminal (c : Row) :
    (terminalProd (C x*X) (C z) c).coeff 0=1 ∧
    (terminalProd (C x*X) (C z) c).coeff 1=x*labelSum z c := by
  induction c using Multiset.induction_on with
  | empty => simp [terminalProd,labelSum,coeff_one]
  | cons i c ih =>
    rw [terminalProd,Multiset.map_cons,Multiset.prod_cons,←terminalProd,←map_pow,
      zero_product_coeff,one_product_coeff,ih.1,ih.2]
    simp [coeff_one,one_product_coeff,labelSum,coeff_zero_eq_eval_zero,eval_pow]
    ring

def smallRow (c : Row) := if c.card=1 then terminalProd x z c else 0

lemma top_coeff {c : Row} (hc : 0<c.card) :
    (topDark (C x) (C z) X c).coeff 0= -1 ∧
    (topDark (C x) (C z) X c).coeff 1=
      smallRow x z c + x*terminalProd x z c-x-x*labelSum z c := by
  have e : terminalProd (C x) (C z) c=C (terminalProd x z c) := by
    simp [terminalProd,map_multiset_prod,Multiset.map_map]
  rw [topDark,e,coeff_sub,coeff_sub,zero_product_coeff,one_product_coeff,
    one_product_coeff,zero_product_coeff,(r_terminal x z c).1,(r_terminal x z c).2]
  simp [coeff_one,one_product_coeff,coeff_X_pow,hc.ne',smallRow,eq_comm]
  split_ifs <;> ring

lemma small_linear (c : Row) :
    smallRow x z c=(if 1=c.card then 1+x*labelSum z c else 0) := by
  by_cases h : c.card=1
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp h
    simp [smallRow,terminalProd,labelSum]
  simp [smallRow,h,Ne.symm h]

lemma small_sum (A : Multiset Row) :
    (A.map (smallRow x z)).sum =
      ((RowRec.profile A).count 1:ℚ)+x*labelSum z (RowRec.group A 1).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [RowRec.profile,RowRec.group,labelSum]
  | cons c A ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,small_linear,ih,RowRec.profile_cons,Multiset.count_cons]
    by_cases h : 1=c.card
    · simp [RowRec.group,←h,label_sum_add]
      ring
    simp [RowRec.group,h]

def slopeSum (A : Multiset Row) :=
  (A.map fun c => (topDark (C x) (C z) X c).coeff 1).sum

def termSum (A : Multiset Row) := (A.map (terminalProd x z)).sum

lemma slope_sum (s : Trunk.Side) :
    slopeSum x z (zeroRows s) =
      ((widths s).count 1:ℚ)+x*labelSum z (bucket s 1)+x*termSum x z (zeroRows s)
        -(zeroRows s).card • x-x*labelSum z (zeroRows s).sum := by
  have h : slopeSum x z (zeroRows s) = ((zeroRows s).map fun c =>
      smallRow x z c + x*terminalProd x z c-x-x*labelSum z c).sum := by
    apply congrArg Multiset.sum
    exact Multiset.map_congr rfl fun _ hc => (top_coeff x z (zero_row_positive hc)).2
  rw [h,Multiset.sum_map_sub,Multiset.sum_map_sub,Multiset.sum_map_add,
    Multiset.map_const',Multiset.sum_replicate,Multiset.sum_map_mul_left,
    Multiset.sum_map_mul_left,label_total,small_sum]
  rfl

lemma top_product (A : Multiset Row) (ha : ∀ c ∈ A, 0<c.card) :
    ((A.map (topDark (C x) (C z) X)).prod).coeff 0=(-1:ℚ)^A.card ∧
    ((A.map (topDark (C x) (C z) X)).prod).coeff 1= -(-1:ℚ)^A.card*slopeSum x z A := by
  induction A using Multiset.induction_on with
  | empty => simp [slopeSum,coeff_one]
  | cons c A ih =>
    obtain ⟨b,l⟩ := top_coeff x z (ha c (Multiset.mem_cons_self ..))
    obtain ⟨m,n⟩ := ih (fun i hi => ha i (Multiset.mem_cons_of_mem hi))
    rw [Multiset.map_cons,Multiset.prod_cons,zero_product_coeff,one_product_coeff,b,m,n,
      Multiset.card_cons,pow_succ,slopeSum,slopeSum,Multiset.map_cons,Multiset.sum_cons]
    constructor <;> ring

lemma third_first (hp : positive s=0) :
    (reversedThird (C x) (C z) X s).coeff 0=(-1:ℚ)^(zeroRows s).card ∧
    (reversedThird (C x) (C z) X s).coeff 1=
      -(-1:ℚ)^(zeroRows s).card*slopeSum x z (zeroRows s)+
        x*labelSum z (direct s)*(-1:ℚ)^(zeroRows s).card := by
  obtain ⟨b,l⟩ := top_product x z (zeroRows s) (fun _ h => zero_row_positive h)
  rw [reversedThird,hp,Multiset.map_zero,Multiset.prod_zero,mul_one,zero_product_coeff,
    one_product_coeff,b,l,(r_terminal x z _).1,(r_terminal x z _).2,one_mul,one_mul]
  exact ⟨rfl,rfl⟩

lemma Spoked.third_change (e : Spoked s t u v) (hp : positive s=0) :
    (reversedThird (C x) (C z) X s - reversedThird (C x) (C z) X u).coeff 0=0 ∧
    (reversedThird (C x) (C z) X s - reversedThird (C x) (C z) X u).coeff 1=
      -(-1:ℚ)^(zeroRows s).card*x*(termSum x z (zeroRows s)-termSum x z (zeroRows u)) := by
  obtain ⟨b,l⟩ := third_first x z hp
  obtain ⟨c,m⟩ := third_first x z (e.left_empty hp)
  rw [coeff_sub,coeff_sub,b,c,l,m,slope_sum,slope_sum,e.count,e.tips,e.close,
    e.spokes,bucket_total_eq e.spokes e.close]
  constructor <;> ring

end D7.Zero
end

-- Original module D7.ZeroStarBalance
/-!
# The terminal sum from the first nontrivial reversed coefficient

The remaining difference of terminal sums is multiplied by a unit
at x = 0. The other term contains the difference of the selected
row products and hence starts one order later.
-/

noncomputable section
open Polynomial hiding degree
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side} (x z a : ℚ)

lemma still_weight_base (ht : effective t=0) :
    (stillWeight (C x) (C z) (C a*(1-C z*X)) X t).coeff 0 = a^(zeroRows t).card := by
  rw [coeff_zero_eq_eval_zero,stillWeight,eval_add,eval_mul,eval_mul,eval_X,
    zero_mul,zero_mul,add_zero,←rev_zero_zero x z a ht]
  unfold revZero flippedBase flippedLit flippedDark terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

lemma still_flip_base (s : Trunk.Side) :
    (flipPoly x z a s).coeff 0=flipped x z a 0 s := by
  rw [coeff_zero_eq_eval_zero,eval_flip,mul_zero,sub_zero,mul_one]

lemma still_selected (hp : positive s=0) :
    revOne x z a 0 s=terminalProd x z (direct s)*darkFactors x z a (zeroRows s) := by
  rw [rev_one_zero,terminalMass,packet_terminals,←packetLabels,labels_passive hp,
    hp,Multiset.map_zero,Multiset.prod_zero,one_mul]

lemma Spoked.still_change (e : Spoked s t u v) (hp : positive s=0) :
    flipped x z a 0 s-flipped x z a 0 u =
      x*terminalProd x z (direct s)*(darkFactors x z a (zeroRows s)-darkFactors x z a (zeroRows u)) := by
  have w : effective s=effective u := by rw [effective,effective,e.left_count,e.tips]
  rw [flip_limit _ _ _ e.bare,flip_limit _ _ _ e.bare',still_selected _ _ _ hp,
    still_selected _ _ _ (e.left_empty hp),e.tips,w,e.count]
  ring

lemma Spoked.still_zero (e : Spoked s t u v) (hp : positive s=0) (ht : effective t=0)
    (eq : zeroRows t=zeroRows v) (ha : (z-1)*a=1+x) :
    X*((flipPoly x z a s-flipPoly x z a u)*flipPoly x z a t) +
      (C a*(1-C z*X))*(reversedThird (C x) (C z) X s-reversedThird (C x) (C z) X u)*
        stillWeight (C x) (C z) (C a*(1-C z*X)) X t = 0 := by
  have h := e.still_identity x z a hp ht eq ha
  unfold stillPair at h
  unfold flipPoly
  linear_combination h

theorem Spoked.still_point (e : Spoked s t u v) (hp : positive s=0) (ht : effective t=0)
    (eq : zeroRows t=zeroRows v) (ha : (z-1)*a=1+x) (hx : x≠0) :
    terminalProd x z (direct s)*(darkFactors x z a (zeroRows s)-darkFactors x z a (zeroRows u))*
      (a^(zeroRows t).card+x*z^leaves t*darkFactors x z a (zeroRows t)) =
    (a*(-1)^(zeroRows s).card*a^(zeroRows t).card)*
      (termSum x z (zeroRows s)-termSum x z (zeroRows u)) := by
  have k := congrArg (fun p : R => p.coeff 1) (e.still_zero x z a hp ht eq ha)
  obtain ⟨l,r⟩ := e.third_change x z hp
  have w : (C a*(1-C z*X)).coeff 0=a := by simp [coeff_zero_eq_eval_zero]
  rw [coeff_add,coeff_X_mul,zero_product_coeff,coeff_sub,still_flip_base,still_flip_base,
    still_flip_base,one_product_coeff,zero_product_coeff,one_product_coeff,l,r,w,
    still_weight_base x z a ht,coeff_zero,e.still_change x z a hp,
    lit_limit,singleCorrection,ite_eq_left ht,empty_selected _ _ _ ht] at k
  apply mul_left_cancel₀ hx
  linear_combination k

end D7.Zero
end
