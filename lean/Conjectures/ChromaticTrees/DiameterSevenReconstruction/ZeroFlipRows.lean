import Mathlib.Algebra.Polynomial.Reverse
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.CentralMachine
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StateTypedJet
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.ZeroPureShort

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroFlipThird
/-!
# Reversing the third state at two zero centres

With r = 1/Y the third-state entry needs one fewer power of r
for each positive child, while a direct terminal still costs one.
The reversed product is polynomial in r.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable {K : Type} [CommRing K] (x z r y g : K)

def darkThird (c : Row) :=
  (y + x*y^c.card) * terminalProd x z c - (y+x) * starProd x y z c

def topLit (p : Tag) := (r^(p.2.card-1) + x*z^p.1) * terminalProd x z p.2

def topDark (c : Row) :=
  (r^c.card+x*r) * terminalProd x z c - (1+r*x) * terminalProd (x*r) z c

def reversedThird (s : Trunk.Side) :=
  terminalProd (x*r) z (direct s) * ((positive s).map (topLit x z r)).prod *
    ((zeroRows s).map (topDark x z r)).prod

def thirdCost (s : Trunk.Side) := (lightCount s + dimCount s) + (direct s).card

lemma cost_exponent (s : Trunk.Side) :
    thirdCost s + (positive s).card = exponent s := by
  rw [thirdCost,exponent,effective,add_assoc]

lemma dark_third_message {b : Limb} (hb : b ≠ 0) (hl : Trunk.label b = 0) :
    message x x y z g 2 b 2 = darkThird x z y (row b) := by
  obtain ⟨a,c,d⟩ := three_below x x y z g b
  rw [three_limb _ _ _ _ _ hb]
  simp [transfer,a,c,d,hl,darkThird]
  ring

lemma third_formula {s : Trunk.Side} (hs : Trunk.leaves s = 0) :
    upperThree x x y z g s 2 =
      starProd x y z (direct s) * ((positive s).map (thirdChild x x y z)).prod *
        ((zeroRows s).map (darkThird x z y)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [upperThree,starProd,direct,active,positive,zeroRows,children]
  | cons b s ih =>
    have hb : b ≠ 0 := by rintro rfl; simp [Trunk.leaves] at hs
    have hs' : Trunk.leaves s = 0 := by simpa [Trunk.leaves,hb,Ne.symm hb] using hs
    rw [upper_cons,ih hs']
    by_cases hl : Trunk.label b = 0
    · have hr : row b ≠ 0 := by
        intro e
        apply hb
        rw [simple_eq e,hl,Multiset.replicate_zero]
      rw [dark_third_message x z y g hb hl]
      simp [direct,active,positive,zeroRows,children,hb,hl,hr]
      ring
    rw [third_message _ _ _ _ _ hl]
    by_cases hr : row b=0 <;>
      simp [direct,active,positive,zeroRows,children,hb,hl,hr,thirdChild,tag,starProd,terminalProd] <;>
      ring

variable (hr : r*y=1)

include hr in
lemma reverse_third_lit {p : Tag} (hp : 0 < p.2.card) :
    r^p.2.card * thirdChild x x y z p = topLit x z r p := by
  have k : r^p.2.card*y^p.2.card=1 := by rw [← mul_pow,hr,one_pow]
  have l : r^p.2.card*y=r^(p.2.card-1) := by
    conv => lhs; lhs; rw [← Nat.sub_add_cancel hp,pow_succ]
    rw [mul_assoc,hr,mul_one]
  rw [thirdChild,topLit]
  linear_combination terminalProd x z p.2 * l + x*z^p.1*terminalProd x z p.2 * k

include hr in
lemma reverse_third_dark (c : Row) :
    r^(c.card+1) * darkThird x z y c = topDark x z r c := by
  have k : r^c.card*y^c.card = 1 := by rw [←mul_pow,hr,one_pow]
  rw [darkThird,topDark,pow_succ,←star_reverse x z r y hr]
  linear_combination (r^c.card*terminalProd x z c-r^c.card*starProd x y z c)*hr +
    x*r*terminalProd x z c*k

include hr in
lemma third_reverse {s : Trunk.Side} (hs : Trunk.leaves s = 0) :
    r^thirdCost s * upperThree x x y z g s 2 = reversedThird x z r s := by
  have h : (positive s).map (topLit x z r) =
      (positive s).map fun p => r^p.2.card * thirdChild x x y z p := by
    exact Multiset.map_congr rfl (fun _ hp => (reverse_third_lit x z r y hr (positive_size hp)).symm)
  have k := funext (reverse_third_dark x z r y hr)
  rw [third_formula x z y g hs,reversedThird,h,← k,Multiset.prod_map_mul,
    Multiset.prod_map_mul,product_powers,product_powers,dim_sum,
    ← star_reverse x z r y hr,thirdCost,lightCount,pow_add,pow_add]
  ring

lemma third_empty {s : Trunk.Side} (h : positive s=0) :
    reversedThird x z 0 s = (-1:K)^(zeroRows s).card := by
  have e : (zeroRows s).map (topDark x z 0) = (zeroRows s).map (fun _ => (-1:K)) := by
    apply Multiset.map_congr rfl
    intro c hc
    simp [topDark,zero_pow (zero_size hc).ne',terminalProd,Multiset.map_const']
  simp [reversedThird,e,h,terminalProd,Multiset.map_const']

end D7.Zero
end

-- Original module D7.ZeroFlipPair
/-!
# Complete reversed specialization of the joined three-state sum

The two selected ordinary entries have the full degree. The other
ordinary entry loses the effective degree. With at least two positive
children in total, the terms involving two losses vanish at r = 0.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk D7.State

variable {K : Type} [CommRing K] (x z a r : K)

def revZero (s : Trunk.Side) :=
  flippedBase x z r s * ((zeroRows s).map (flippedDark x z a r r)).prod

def revOne (s : Trunk.Side) :=
  flippedBase x z r s * ((zeroRows s).map (flippedDark x z a r 1)).prod

def barPair (s t : Trunk.Side) :=
  flipped x z a r s * flipped x z a r t +
    a * (r^(effective s+(positive t).card-1) * (revZero x z a r s * reversedThird x z r t) +
      r^((positive s).card+effective t-1) * (reversedThird x z r s * revZero x z a r t) +
      x * (r^(positive t).card * (revOne x z a r s * reversedThird x z r t) +
        r^(positive s).card * (reversedThird x z r s * revOne x z a r t)) -
      (1+r*x)*r^((positive s).card+(positive t).card-1) *
        (reversedThird x z r s * reversedThird x z r t))

def countBright (s t : Trunk.Side) := (positive s).card + (positive t).card

lemma exponent_gaps {s t : Trunk.Side} (h : 2 ≤ countBright s t) :
    1 < effective s+(positive t).card ∧ 1 < (positive s).card+effective t ∧
    1 < (positive s).card+(positive t).card := by
  unfold countBright at h
  unfold effective
  omega

lemma positive_gaps {s t : Trunk.Side} (h : 0 < countBright s t) :
    0 < effective s+(positive t).card ∧ 0 < (positive s).card+effective t ∧
    0 < (positive s).card+(positive t).card := by
  unfold countBright at h
  unfold effective
  omega

lemma bar_expand {s t : Trunk.Side} (h : 0 < countBright s t) :
    r * barPair x z a r s t =
    r * flipped x z a r s * flipped x z a r t +
      a * ((r^effective s * revZero x z a r s) * (r^(positive t).card * reversedThird x z r t) +
        (r^(positive s).card * reversedThird x z r s) * (r^effective t * revZero x z a r t) +
        r*x * (revOne x z a r s * (r^(positive t).card * reversedThird x z r t) +
          (r^(positive s).card * reversedThird x z r s) * revOne x z a r t) -
        (1+r*x)*((r^(positive s).card * reversedThird x z r s) *
          (r^(positive t).card * reversedThird x z r t))) := by
  obtain ⟨l,k,n⟩ := positive_gaps h
  have e {i j : ℕ} (p : 0 < i+j) : r * r^(i+j-1) = r^i*r^j := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega),pow_add]
  rw [barPair]
  linear_combination a * (revZero x z a r s * reversedThird x z r t) * e l +
    a * (reversedThird x z r s * revZero x z a r t) * e k -
    a * (1+r*x) * (reversedThird x z r s * reversedThird x z r t) * e n

variable (y g : K) (hr : r*y=1)

include hr in
lemma reversed_entries {s : Trunk.Side} (hs : Trunk.leaves s = 0) :
    r^effective s * revZero x z (r*g) r s = r^exponent s * leftState x x y z g s ∧
    revOne x z (r*g) r s = r^exponent s * rightState x x y z g s ∧
    r^(positive s).card * reversedThird x z r s = r^exponent s * upperThree x x y z g s 2 := by
  have e := term_reverse x z r y g hr s 1
  have f := term_reverse x z r y g hr s y
  rw [mul_one] at e
  rw [hr] at f
  have k : r^effective s * y^effective s=1 := by rw [←mul_pow,hr,one_pow]
  refine ⟨?_,?_,?_⟩
  · rw [revZero,←e,exponent,pow_add,leftState]
    ring
  · rw [revOne,←f,exponent,pow_add,rightState,hs,pow_zero,mul_one]
    linear_combination -r^(lightCount s + dimCount s) * ordinaryTerm x x y z g y x s * k
  rw [←third_reverse x z r y g hr hs,←cost_exponent s,pow_add]
  ring

lemma core_join_three (s t : Trunk.Side) :
    scaledCore (n:=2) x x y z g s t =
    y * ((leftState x x y z g s + x*rightState x x y z g s) *
      (leftState x x y z g t + x*rightState x x y z g t)) +
    g * (y * (leftState x x y z g s * upperThree x x y z g t 2 +
      upperThree x x y z g s 2 * leftState x x y z g t) +
      x * (rightState x x y z g s * upperThree x x y z g t 2 +
        upperThree x x y z g s 2 * rightState x x y z g t) -
      (y+x) * (upperThree x x y z g s 2 * upperThree x x y z g t 2)) := by
  change joined x x y g (upperThree x x y z g s) (upperThree x x y z g t) = _
  simp [joined,vertex,transfer,Fin.sum_univ_three,(upper_states x x y z g s).1,
    (upper_states x x y z g s).2,(upper_states x x y z g t).1,(upper_states x x y z g t).2]
  ring

include hr in
theorem bar_reverse {s t : Trunk.Side} (hs : BarePair s t) (h : 0 < countBright s t) :
    r*barPair x z (r*g) r s t = r^(exponent s+exponent t+2) *
      scaledCore (n:=2) x x y z g s t := by
  obtain ⟨l₀,l₁,l₂⟩ := reversed_entries x z r y g hr hs.1
  obtain ⟨k₀,k₁,k₂⟩ := reversed_entries x z r y g hr hs.2
  rw [bar_expand _ _ _ _ h,l₀,l₁,l₂,k₀,k₁,k₂,
    ←side_reverse x z r y g hr,←side_reverse x z r y g hr,core_join_three,pow_add,pow_add]
  let A := leftState x x y z g s
  let B := rightState x x y z g s
  let D := upperThree x x y z g s 2
  let U := leftState x x y z g t
  let V := rightState x x y z g t
  let W := upperThree x x y z g t 2
  linear_combination -(r^exponent s * r^exponent t * r *
    ((A+x*B)*(U+x*V)+g*(A*W+D*U-D*W))) * hr

end D7.Zero
end

-- Original module D7.ZeroFlipLead
/-!
# The leading coefficient at Y = ∞

Besides the product of selected ordinary entries there is a correction
only at a side with no positive children. An empty effective side of
width one has identically zero correction and is treated as regular.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

lemma count_bright_eq (m : Trunk.Match s t u v) (e : Aligned s t u v) :
    countBright s t = countBright u v := by
  have h := congrArg Multiset.card (m.positive_types (aligned_centres e))
  simpa only [countBright,Multiset.card_map,Multiset.card_add] using h

lemma pair_evaluation (x z a r : ℚ) (s t : Trunk.Side) :
    eval r (barPair (C x) (C z) (C a*(1-C z*X)) X s t) =
      barPair x z (a*(1-z*r)) r s t := by
  unfold barPair revZero revOne reversedThird topDark topLit flipped flippedBase
    flippedLit flippedDark terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map,mul_comm x r]

lemma flipped_bare_eq (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : 0 < countBright s t) (x z a r : ℚ) (ha : (z-1)*a=1+x) (hr : r ≠ 0) :
    barPair x z (a*(1-z*r)) r s t = barPair x z (a*(1-z*r)) r u v := by
  let g := a*(r⁻¹-z)
  have he : r⁻¹*(1+x)+g=z*(1+x+g) := by
    unfold g
    linear_combination (z-r⁻¹)*ha
  have k := m.core x x r⁻¹ z g he
  have hg : r*g = a*(1-z*r) := by
    unfold g
    rw [←mul_assoc,mul_comm r a,mul_assoc,mul_sub,mul_inv_cancel₀ hr]
    ring
  have hh := h.trans_eq (count_bright_eq m e)
  apply mul_left_cancel₀ hr
  rw [←hg,bar_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr) e.left h,
    bar_reverse x z r r⁻¹ g (mul_inv_cancel₀ hr) e.right hh,exponent_total m,k]

theorem high_bare (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : 0 < countBright s t) (x z a : ℚ) (ha : (z-1)*a=1+x) :
    barPair x z a 0 s t = barPair x z a 0 u v := by
  have k : barPair (C x) (C z) (C a*(1-C z*X)) X s t =
      barPair (C x) (C z) (C a*(1-C z*X)) X u v := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro r hr
    change 0 < r at hr
    change eval r _ = eval r _
    rw [pair_evaluation,pair_evaluation]
    exact flipped_bare_eq m e h _ _ _ _ ha hr.ne'
  simpa only [pair_evaluation,mul_zero,sub_zero,mul_one] using congrArg (eval 0) k

variable (x z a : ℚ)

lemma rev_one_zero (s : Trunk.Side) :
    revOne x z a 0 s = (((positive s).map fun p => x*z^p.1).prod *
      terminalMass x z (packet s)) * darkFactors x z a (zeroRows s) := by
  rw [revOne,flipped_base_zero,dark_selected_zero]

lemma effective_zero {s : Trunk.Side} (h : effective s = 0) :
    positive s = 0 ∧ direct s = 0 := by
  rw [effective,Nat.add_eq_zero_iff,Multiset.card_eq_zero,Multiset.card_eq_zero] at h
  exact h.symm

lemma rev_zero_zero {s : Trunk.Side} (h : effective s = 0) :
    revZero x z a 0 s = a^(zeroRows s).card := by
  obtain ⟨l,r⟩ := effective_zero h
  have k : flippedDark x z a 0 0 = fun _ => a := by
    funext c
    simp [flippedDark,terminalProd,Multiset.map_const']
  simp [revZero,flippedBase,l,r,terminalProd,k,Multiset.map_const']

lemma flip_limit {s : Trunk.Side} (hs : Trunk.leaves s = 0) :
    flipped x z a 0 s =
      (if effective s = 0 then a^(zeroRows s).card else 0) + x*revOne x z a 0 s := by
  have e : flipped x z a 0 s =
      0^effective s * revZero x z a 0 s + x * revOne x z a 0 s := by
    rw [flipped,hs,pow_zero,revZero,revOne]
    ring
  rw [e]
  by_cases h : effective s = 0
  · rw [rev_zero_zero _ _ _ h,ite_eq_left h,h,pow_zero,one_mul]
  rw [ite_eq_right h,zero_pow h,zero_mul]

def adjustment {K : Type} [CommRing K] (a : K) (s : Trunk.Side) :=
  if positive s = 0 then
    (if effective s = 0 then a^(zeroRows s).card else 0) + a*(-1)^(zeroRows s).card
  else 0

lemma sum_adjustment (s : Trunk.Side) :
    (if effective s = 0 then a^(zeroRows s).card else 0) +
    a * (0:ℚ)^(positive s).card * reversedThird x z 0 s = adjustment a s := by
  by_cases h : positive s=0
  · simp [adjustment,h,third_empty x z h]
  have he : effective s ≠ 0 := fun e => h (effective_zero e).1
  simp [adjustment,h,he,zero_pow (mt Multiset.card_eq_zero.mp h)]

lemma pair_limit (hs : BarePair s t) (h : 2 ≤ countBright s t) :
    barPair x z a 0 s t =
      x*x*(revOne x z a 0 s * revOne x z a 0 t) +
      x*(revOne x z a 0 s * adjustment a t + adjustment a s * revOne x z a 0 t) := by
  obtain ⟨l,k,n⟩ := exponent_gaps h
  have e : (if effective s = 0 then a^(zeroRows s).card else 0) *
      (if effective t = 0 then a^(zeroRows t).card else 0) = 0 := by
    unfold effective
    split_ifs <;> first | exact zero_mul _ | exact mul_zero _ | omega
  rw [barPair,zero_pow (by omega : effective s+(positive t).card-1 ≠ 0),
    zero_pow (by omega : (positive s).card+effective t-1 ≠ 0),
    zero_pow (by omega : (positive s).card+(positive t).card-1 ≠ 0),
    flip_limit _ _ _ hs.1, flip_limit _ _ _ hs.2,
    ← sum_adjustment x z a t,← sum_adjustment x z a s]
  linear_combination e

end D7.Zero
end

-- Original module D7.ZeroFlipCheck
/-!
# Detecting the exceptional contribution of an empty positive side

After removing the known common power of x, specialize z to three
and then set x to zero. At most one side can contribute a correction.
That contribution vanishes only when it vanishes identically.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

variable {K : Type} [CommRing K] (x z a : K)

def selectedMass (s : Trunk.Side) :=
  ((positive s).map fun p => z^p.1).prod *
    ((packet s).map fun p => terminalProd x z p.2).prod *
    ((zeroRows s).map fun c => x * terminalProd x z c + a).prod

def testMass (s t : Trunk.Side) :=
  x * (selectedMass x z a s * selectedMass x z a t) +
    (selectedMass x z a s * adjustment a t + adjustment a s * selectedMass x z a t)

def CleanSide (s : Trunk.Side) := ∀ w : ℚ, adjustment w s = 0

def CleanPair (s t : Trunk.Side) := CleanSide s ∧ CleanSide t

lemma clean_lit {s : Trunk.Side} (h : positive s ≠ 0) : CleanSide s := by
  intro a
  rw [adjustment,ite_eq_right h]

lemma selected_factor (x z a : ℚ) (s : Trunk.Side) :
    revOne x z a 0 s = x^(positive s).card * selectedMass x z a s := by
  rw [rev_one_zero,selectedMass,Multiset.prod_map_mul,Multiset.map_const',
    Multiset.prod_replicate]
  unfold terminalMass darkFactors darkMass
  ring

lemma adjustment_scale (s : Trunk.Side) : x^(positive s).card * adjustment a s = adjustment a s := by
  by_cases h : positive s=0
  · rw [h,Multiset.card_zero,pow_zero,one_mul]
  simp [adjustment,h]

variable {s t u v : Trunk.Side}

lemma mass_limit (x z a : ℚ) (hs : BarePair s t) (h : 2 ≤ countBright s t) :
    barPair x z a 0 s t = x^(countBright s t+1)*testMass x z a s t := by
  rw [pair_limit x z a hs h,selected_factor,selected_factor,testMass,countBright,pow_succ,pow_add]
  linear_combination -(x*x^(positive s).card*selectedMass x z a s)*adjustment_scale x a t -
    (x*x^(positive t).card*selectedMass x z a t)*adjustment_scale x a s

lemma mass_equation (m : Trunk.Match s t u v) (e : Aligned s t u v) (h : 2 ≤ countBright s t)
    (x z a : ℚ) (hx : x ≠ 0) (ha : (z-1)*a=1+x) :
    testMass x z a s t = testMass x z a u v := by
  have k := high_bare m e (by omega) x z a ha
  have hc := count_bright_eq m e
  rw [mass_limit _ _ _ e.left h,mass_limit _ _ _ e.right (h.trans_eq hc),hc] at k
  exact mul_left_cancel₀ (pow_ne_zero _ hx) k

def sampleMass (s t : Trunk.Side) : R := testMass X (C 3) (C (1/2)*(1+X)) s t

lemma mass_sample (x : ℚ) (s t : Trunk.Side) :
    eval x (sampleMass s t) = testMass x 3 ((1/2)*(1+x)) s t := by
  have e (s : Trunk.Side) :
      eval x (adjustment (C (1/2)*(1+X) : R) s) = adjustment ((1/2)*(1+x)) s := by
    unfold adjustment
    split_ifs <;> simp [eval_mul,eval_pow]
  simp only [sampleMass,testMass,eval_add,eval_mul,eval_X,e]
  unfold selectedMass terminalProd
  simp [eval_multiset_prod,eval_mul,eval_pow,Multiset.map_map]

lemma at_zero_match (m : Trunk.Match s t u v) (e : Aligned s t u v) (h : 2 ≤ countBright s t) :
    testMass 0 3 (1/2:ℚ) s t = testMass 0 3 (1/2:ℚ) u v := by
  have k : sampleMass s t = sampleMass u v := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0:ℚ)).mono
    intro x hx
    change 0 < x at hx
    change eval x _ = eval x _
    rw [mass_sample,mass_sample]
    exact mass_equation m e h _ _ _ hx.ne' (by ring)
  simpa only [mass_sample,add_zero,mul_one] using congrArg (eval 0) k

lemma mass_zero_pos (s : Trunk.Side) : 0 < selectedMass 0 3 (1/2:ℚ) s := by
  unfold selectedMass
  apply mul_pos
  · apply mul_pos
    · exact rational_prod_pos _ _ (by intros;positivity)
    exact rational_prod_pos _ _ (by intros;simp [terminalProd])
  exact rational_prod_pos _ _ (by intros;norm_num)

lemma clean_test {s : Trunk.Side} (h : adjustment (1/2:ℚ) s = 0) : CleanSide s := by
  by_cases h₁ : positive s=0
  · rw [adjustment,ite_eq_left h₁] at h
    by_cases h₂ : effective s=0
    · rw [ite_eq_left h₂] at h
      have e : ((1/2:ℚ)^(zeroRows s).card)^2 = (1/2:ℚ)^2 := by
        rw [eq_neg_of_add_eq_zero_left h,neg_sq,mul_pow,←pow_mul,mul_comm (zeroRows s).card,
          pow_mul]
        norm_num
      have k : (zeroRows s).card = 1 := by
        have w : (1/2:ℚ)^((zeroRows s).card*2) = (1/2:ℚ)^2 := by rwa [pow_mul]
        have q := (pow_right_strictAnti₀ (by norm_num : (0:ℚ)<1/2) (by norm_num)).injective w
        omega
      intro a
      simp [adjustment,h₁,h₂,k]
    rw [ite_eq_right h₂,zero_add] at h
    exact (mul_ne_zero (by norm_num : (1/2:ℚ) ≠ 0) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h).elim
  exact clean_lit h₁

lemma clean_converse (hc : 2 ≤ countBright s t)
    (h : testMass 0 3 (1/2:ℚ) s t = 0) : CleanPair s t := by
  rw [testMass,zero_mul,zero_add] at h
  by_cases hs : positive s = 0
  · have ht : positive t ≠ 0 := by
      intro k
      simp [countBright,hs,k] at hc
    have clean := clean_lit ht
    rw [clean _,mul_zero,zero_add] at h
    exact ⟨clean_test ((mul_eq_zero.mp h).resolve_right (mass_zero_pos t).ne'),clean⟩
  have clean := clean_lit hs
  rw [clean _,zero_mul,add_zero] at h
  exact ⟨clean,clean_test ((mul_eq_zero.mp h).resolve_left (mass_zero_pos s).ne')⟩

lemma clean_transfer (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : 2 ≤ countBright s t) (hp : CleanPair s t) : CleanPair u v := by
  apply clean_converse (h.trans_eq (count_bright_eq m e))
  rw [← at_zero_match m e h,testMass,hp.1 _,hp.2 _]
  ring

end D7.Zero
end

-- Original module D7.ZeroFlipRead
/-!
# Removing the terminal labels in a double-centre leading coefficient

At a clean pair the product has three kinds of factors. The labels of
positive children contribute a known power of z. The remaining ordinary
terminal factors and zero-row factors can be distinguished by degree.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

variable {s t u v : Trunk.Side}

def packetLabels (s : Trunk.Side) : Row := ((packet s).map Prod.snd).sum

lemma packet_parts (s : Trunk.Side) : terminals s = (zeroRows s).sum + packetLabels s := by
  rw [terminals,tip_split,packetLabels,packet,Multiset.map_cons,Multiset.sum_cons,
    Multiset.map_map]
  simp only [Function.comp_def]
  ac_rfl

lemma packet_labels_card (m : Trunk.Match s t u v) (e : Aligned s t u v) :
    (packetLabels s + packetLabels t).card = (packetLabels u + packetLabels v).card := by
  have k := congrArg Multiset.card m.tips
  simp only [packet_parts,Multiset.card_add,State.dark_size,e.sizesA,e.sizesB] at k
  rw [Multiset.card_add,Multiset.card_add]
  omega

lemma terminal_join (x z : ℚ) (l k : Row) :
    terminalProd x z (l+k) = terminalProd x z l * terminalProd x z k := by
  simp [terminalProd]

lemma packet_terminals (x z : ℚ) (l : Multiset Tag) :
    ((l.map fun p => terminalProd x z p.2).prod) = terminalProd x z ((l.map Prod.snd).sum) := by
  induction l using Multiset.induction_on with
  | empty => simp [terminalProd]
  | cons p l ih => simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,ih,terminal_join]

lemma selected_joint (x z a : ℚ) (s t : Trunk.Side) :
    selectedMass x z a s * selectedMass x z a t =
      (((positive s+positive t).map fun p => z^p.1).prod) *
        (darkFactors x z a (zeroRows s+zeroRows t) *
          terminalProd x z (packetLabels s+packetLabels t)) := by
  simp only [selectedMass,packet_terminals,terminal_join,packetLabels,darkFactors,
    Multiset.map_add,Multiset.prod_add]
  unfold darkMass
  ring

lemma clean_terms (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : 2 ≤ countBright s t) (hp : CleanPair s t)
    (x z a : ℚ) (hx : 0 < x) (hz : 0 < z) (ha : (z-1)*a=1+x) :
    darkFactors x z a (zeroRows s+zeroRows t) * terminalProd x z (packetLabels s+packetLabels t) =
      darkFactors x z a (zeroRows u+zeroRows v) * terminalProd x z (packetLabels u+packetLabels v) := by
  have hk := clean_transfer m e h hp
  have k := mass_equation m e h _ _ _ hx.ne' ha
  have hl := congrArg (fun l => (l.map fun p => z^p.2).prod) (m.positive_types (aligned_centres e))
  simp only [Multiset.map_map,Function.comp_def,childType] at hl
  simp only [testMass,hp.1 _,hp.2 _,hk.1 _,hk.2 _,mul_zero,zero_mul,add_zero,selected_joint,hl] at k
  exact mul_left_cancel₀ (rational_prod_pos _ _ (by intros; positivity)).ne' (mul_left_cancel₀ hx.ne' k)

def codeTerms (s t : Trunk.Side) :=
  crests (zeroRows s+zeroRows t) * RowRec.product (powers (packetLabels s+packetLabels t))

theorem clean_code (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : 2 ≤ countBright s t) (hp : CleanPair s t) :
    codeTerms s t = codeTerms u v := by
  apply positive_ext
  intro d b hd hb
  have h0 := zero_lt_one.trans hb
  have he : (1+d-1)*((1+b⁻¹)/d) = 1+b⁻¹ := by
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
  have eq := clean_terms m e h hp _ _ _ (inv_pos.mpr h0) (by positivity) he
  have hw := congrArg₂ (·+·) e.sizesA e.sizesB
  unfold widths at hw
  rw [←Multiset.map_add,←Multiset.map_add] at hw
  rw [codeTerms,codeTerms,D7.HomRules.map_mul,D7.HomRules.map_mul,crests_sample h0 hd,crests_sample h0 hd,
    powers_sample,powers_sample,clear_terminals h0,clear_terminals h0,hw,packet_labels_card m e,
    mul_mul_mul_comm,mul_mul_mul_comm _ (darkFactors _ _ _ (zeroRows u+zeroRows v)),eq]

end D7.Zero
end

-- Original module D7.ZeroFlipRows
/-!
# Recovering all zero rows at two zero centres with positive children

The competing tree need not be known to have positive children on both
sides. Detection of the vanishing correction is enough. All evidence
comes from the original cut-table comparison.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk D7.State

lemma crest_not_linear {c : Row} (hc : validRow c) (l : Multiset Uni) :
    ¬ crest c ∣ RowRec.product l := by
  have hp := (crest_irreducible hc).prime
  have hd := (crest_monic c).2
  have hs := hc.1
  induction l using Multiset.induction_on with
  | empty => simpa [RowRec.product] using hp.not_dvd_one
  | cons b l ih =>
    rw [RowRec.product_cons]
    intro e
    have h := (hp.dvd_or_dvd e).resolve_right ih
    have hl := natDegree_le_of_dvd h (monic_X_add_C b).ne_zero
    rw [natDegree_X_add_C] at hl
    omega

lemma crest_compare_linear {l k : Multiset Row} (a b : Multiset Uni)
    (hl : ∀ c ∈ l, validRow c) (hk : ∀ c ∈ k, validRow c)
    (he : crests l * RowRec.product a = crests k * RowRec.product b) : l ≤ k := by
  induction l using Multiset.induction_on generalizing k with
  | empty => exact Multiset.zero_le _
  | cons c l ih =>
    have h := hl c (Multiset.mem_cons_self _ _)
    have p := (crest_irreducible h).prime
    have hd : crest c ∣ crests k * RowRec.product b := by
      rw [←he,crests,Multiset.map_cons,Multiset.prod_cons,mul_assoc]
      exact dvd_mul_right _ _
    have hm := crest_hit h hk ((p.dvd_or_dvd hd).resolve_right (crest_not_linear h _))
    obtain ⟨k',rfl⟩ := Multiset.exists_cons_of_mem hm
    simp only [crests,Multiset.map_cons,Multiset.prod_cons,mul_assoc] at he
    exact Multiset.cons_le_cons c (ih (fun i hi => hl i (Multiset.mem_cons_of_mem hi))
      (fun i hi => hk i (Multiset.mem_cons_of_mem hi)) (mul_left_cancel₀ p.ne_zero he))

variable {s t u v : Trunk.Side}

theorem clean_zero_rows (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (h : 2 ≤ countBright s t) (hp : CleanPair s t) :
    zeroRows s + zeroRows t = zeroRows u + zeroRows v := by
  have H := clean_code m e h hp
  unfold codeTerms at H
  exact le_antisymm (crest_compare_linear _ _ (valid_joint s t) (valid_joint u v) H)
    (crest_compare_linear _ _ (valid_joint u v) (valid_joint s t) H.symm)

theorem double_mixed_rows (m : Trunk.Match s t u v) (e : Aligned s t u v)
    (hs : positive s ≠ 0) (ht : positive t ≠ 0) :
    zeroRows s + zeroRows t = zeroRows u + zeroRows v := by
  have ks := Multiset.card_pos.mpr hs
  have kt := Multiset.card_pos.mpr ht
  exact clean_zero_rows m e (by unfold countBright;omega) ⟨clean_lit hs,clean_lit ht⟩

theorem mixed_zero_rows (m : Trunk.Match s t u v) (n : nu s t = 2)
    (hs : positive s ≠ 0) (ht : positive t ≠ 0) :
    zeroRows s + zeroRows t = zeroRows u + zeroRows v := by
  rcases align_from_double m n with e|e
  · exact double_mixed_rows m e hs ht
  rw [add_comm (zeroRows u)]
  exact double_mixed_rows (exchange_right m) e hs ht

theorem mixed_combined (m : Trunk.Match s t u v) (n : nu s t = 2)
    (hs : positive s ≠ 0) (ht : positive t ≠ 0) : Combined s t u v := by
  intro p
  rw [mixed_zero_rows m n hs ht]

end D7.Zero
end
