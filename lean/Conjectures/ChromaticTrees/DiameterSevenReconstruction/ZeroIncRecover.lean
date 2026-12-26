import Conjectures.ChromaticTrees.DiameterSevenReconstruction.PeelLink
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StateVanishing

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.ZeroIncidence
/-!
# A pole test for the second zero centre in a star

At x = v = 1, y = 2 and z = 1+t the auxiliary weight equals
2(1−t)/t. The ordinary entries of a zero child have one pole in t.
Its third entry has none. The following normalization clears these
poles before taking a constant coefficient.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def pole (t : ℚ) := (2-2*t)/t
def poleFactor : R := 2-2*X

def ordinaryTip (b : Limb) : R := State.terminalProd 1 (1+X) (row b)
def markedTip (b : Limb) : R := 2^(row b).card * (1+X)^label b * ordinaryTip b
def thirdTip (b : Limb) : R := 0^label b * State.starProd 1 2 (1+X) (row b)

def clearBranch (b : Limb) : Fin 3 → R :=
  if b = 0 then State.tip (1+X) else
    ![X^zeroChild b * (ordinaryTip b + markedTip b) + poleFactor * thirdTip b,
      2*X^zeroChild b * (ordinaryTip b + markedTip b) + poleFactor * thirdTip b,
      2*ordinaryTip b + markedTip b - 3*thirdTip b]

def clearSide (s : Trunk.Side) (i : Fin 3) : R := (s.map fun b => clearBranch b i).prod

def atSide (t : ℚ) (s : Trunk.Side) := State.upperThree 1 1 2 (1+t) (pole t) s

lemma pole_rule {t : ℚ} (ht : t ≠ 0) : t * pole t = 2-2*t := by
  rw [pole, mul_div_cancel₀ _ ht]

lemma pole_condition {t : ℚ} (ht : t ≠ 0) :
    (2:ℚ)*(1+1) + pole t = (1+t) * (1+1+pole t) := by
  linear_combination -(pole_rule ht)

lemma eval_tips (t : ℚ) (b : Limb) :
    eval t (ordinaryTip b) = State.lowThree 1 1 2 (1+t) (pole t) b 0 ∧
    eval t (markedTip b) = State.lowThree 1 1 2 (1+t) (pole t) b 1 ∧
    eval t (thirdTip b) = State.lowThree 1 1 2 (1+t) (pole t) b 2 := by
  obtain ⟨a,c,d⟩ := State.three_below 1 1 2 (1+t) (pole t) b
  rw [a,c,d]
  simp [ordinaryTip,markedTip,thirdTip,State.terminalProd,State.starProd,
    eval_multiset_prod,eval_mul,eval_pow]

lemma eval_pole_term {t : ℚ} (ht : t ≠ 0) {b : Limb} (hb : b ≠ 0) :
    eval t (poleFactor * thirdTip b) = t^zeroChild b * pole t * eval t (thirdTip b) := by
  by_cases h : label b=0
  · simp [zeroChild,hb,h,poleFactor,eval_mul,pole_rule ht]
  simp [thirdTip,zero_pow h]

lemma eval_branch {t : ℚ} (ht : t ≠ 0) (b : Limb) (i : Fin 3) :
    eval t (clearBranch b i) =
      (if i=2 then 1 else t^zeroChild b) * State.message 1 1 2 (1+t) (pole t) 2 b i := by
  by_cases hb : b=0
  · subst b
    have k : State.message 1 1 2 (1+t) (pole t) 2 (0:Limb) = State.tip (1+t) := rfl
    rw [k]
    rcases State.states i with rfl|rfl|rfl <;> simp [clearBranch,zeroChild,State.tip]
  have e := eval_pole_term ht hb
  rw [eval_mul] at e
  obtain ⟨a,c,d⟩ := eval_tips t b
  rw [d] at e
  rw [clearBranch,ite_eq_right hb,State.three_limb 1 1 2 (1+t) (pole t) hb]
  rcases State.states i with rfl|rfl|rfl <;>
    norm_num [State.transfer,eval_mul,eval_pow,e,a,c,d] <;> ring

lemma eval_side {t : ℚ} (ht : t ≠ 0) (s : Trunk.Side) (i : Fin 3) :
    eval t (clearSide s i) =
      (if i=2 then 1 else t^(widths s).card) * atSide t s i := by
  induction s using Multiset.induction_on with
  | empty => simp [clearSide,atSide,State.upperThree,widths,zeroRows,children]
  | cons b s ih =>
    rw [clearSide,Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_branch ht,← clearSide,ih,
      atSide,atSide,State.upper_cons,← count_zeroChild,← count_zeroChild,Multiset.map_cons,
      Multiset.sum_cons,pow_add]
    split <;> ring

end D7.Zero
end

-- Original module D7.ZeroIncPole
/-!
# Clearing the pole of a star with no isolated vertices

Only the first side is allowed to have zero children. If both centres
are zero the second centre is itself one leaf of the star, contributing
one additional pole. The identity uses only nonzero rational parameters;
polynomial identity then permits evaluation at zero.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def spokeWeights (s t : Trunk.Side) : Weights :=
  if leaves t = 0 then degree t ::ₘ widths s else widths s

def ordinaryJoin (s t : Trunk.Side) :=
  2 * (clearSide s 0 + clearSide s 1) * (clearSide t 0 + clearSide t 1)

def extraJoin (s t : Trunk.Side) :=
  poleFactor * (2 * clearSide s 0 + clearSide s 1) * clearSide t 2

def lastJoin (s t : Trunk.Side) :=
  poleFactor * clearSide s 2 * (2 * clearSide t 0 + clearSide t 1 - 3 * clearSide t 2)

def poleTest (s t : Trunk.Side) : R :=
  (if leaves t = 0 then X * ordinaryJoin s t + extraJoin s t else ordinaryJoin s t) +
    X^((spokeWeights s t).card-1) * lastJoin s t

def measured (r : ℚ) (s t : Trunk.Side) :=
  State.scaledCore (n:=2) 1 1 2 (1+r) (pole r) s t

lemma measured_formula (r : ℚ) (s t : Trunk.Side) :
    measured r s t = 2 * (atSide r s 0 + atSide r s 1) * (atSide r t 0 + atSide r t 1) +
      pole r * (2 * atSide r s 0 + atSide r s 1) * atSide r t 2 +
      pole r * atSide r s 2 * (2 * atSide r t 0 + atSide r t 1 - 3 * atSide r t 2) := by
  change State.joined 1 1 2 (pole r) (atSide r s) (atSide r t) = _
  simp [State.joined, State.vertex, State.transfer, Fin.sum_univ_three]
  ring

lemma eval_clear_entries {r : ℚ} (hr : r ≠ 0) (s : Trunk.Side) :
    eval r (clearSide s 0) = r^(widths s).card * atSide r s 0 ∧
    eval r (clearSide s 1) = r^(widths s).card * atSide r s 1 ∧
    eval r (clearSide s 2) = atSide r s 2 := by
  simp [eval_side hr]

lemma eval_last_join {r : ℚ} (hr : r ≠ 0) {s t : Trunk.Side} (hn : widths t = 0)
    {n : ℕ} (h : 0 < n) :
    eval r (X^(n-1) * lastJoin s t) =
      r^n * (pole r * atSide r s 2 * (2*atSide r t 0 + atSide r t 1 - 3*atSide r t 2)) := by
  obtain ⟨_,_,a⟩ := eval_clear_entries hr s
  obtain ⟨b,c,d⟩ := eval_clear_entries hr t
  have hp : eval r poleFactor = r * pole r := by simp [poleFactor,eval_mul,pole_rule hr]
  simp only [lastJoin,eval_mul,eval_pow,eval_X,eval_sub,eval_add,hp,a,b,c,d,hn,
    Multiset.card_zero,pow_zero,one_mul]
  have e : r^(n-1) * r = r^n := by rw [← pow_succ,Nat.sub_add_cancel h]
  norm_num
  rw [← e]
  ring

lemma eval_pole_test {r : ℚ} (hr : r ≠ 0) {s t : Trunk.Side} (hn : widths t = 0)
    (big : 2 ≤ (spokeWeights s t).card) :
    eval r (poleTest s t) = r^(spokeWeights s t).card * measured r s t := by
  rw [poleTest,eval_add,eval_last_join hr hn (by omega),measured_formula,mul_add]
  congr 1
  obtain ⟨a,b,_⟩ := eval_clear_entries hr s
  obtain ⟨c,d,e⟩ := eval_clear_entries hr t
  have hp : eval r poleFactor = r * pole r := by simp [poleFactor,eval_mul,pole_rule hr]
  by_cases ht : leaves t = 0
  · norm_num [ht,spokeWeights,ordinaryJoin,extraJoin,eval_mul,a,b,c,d,e,hp,hn,pow_succ]
    ring
  have hz : atSide r t 2 = 0 := State.no_third _ _ _ _ _ ht
  norm_num [ht,spokeWeights,ordinaryJoin,eval_mul,a,b,c,d,hn,hz]
  ring

lemma pole_test_equal {s t u v : Trunk.Side} (m : Trunk.Match s t u v)
    (hn : widths t = 0) (hn' : widths v = 0)
    (big : 2 ≤ (spokeWeights s t).card) (eq : spokeWeights s t = spokeWeights u v) :
    poleTest s t = poleTest u v := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℚ)))
  intro r hr
  have ne : r ≠ 0 := hr.2
  have big' : 2 ≤ (spokeWeights u v).card := eq ▸ big
  change eval r (poleTest s t) = eval r (poleTest u v)
  rw [eval_pole_test ne hn big, eval_pole_test ne hn' big',eq,measured,measured,
      m.core 1 1 2 (1+r) (pole r) (pole_condition ne)]

lemma start_pole_test {s t : Trunk.Side} (big : 2 ≤ (spokeWeights s t).card) :
    start (poleTest s t) = if leaves t = 0 then start (extraJoin s t)
      else start (ordinaryJoin s t) := by
  have h : (spokeWeights s t).card-1 ≠ 0 := by omega
  rw [poleTest]
  split <;> simp [zero_pow h]

end D7.Zero
end

-- Original module D7.ZeroIncMass
/-!
# Normalizing the leading evaluation by known type data

Each positive type of internal degree d contributes 1+2^d. A terminal
of any label therefore contributes two. An ordinary zero spoke of
weight p adds the factor 2(3/2)^p.
-/

noncomputable section
open Polynomial
namespace D7.Zero
open D7.Trunk

def typeMass (k : Kind) : ℚ := if k.2=0 then 1 else 1+2^k.1
def profileMass (m : Multiset Kind) : ℚ := (m.map typeMass).prod

def limbMass (b : Limb) : ℚ := 2^(row b).card *
  if label b = 0 then 1 else 1 + 2^(row b).card

def lowerMass (s : Trunk.Side) := (s.map limbMass).prod

def sideMass (s : Trunk.Side) : ℚ :=
  lowerMass s * (if leaves s = 0 then 1 else 1+2^degree s)

def boost (p : ℕ) : ℚ := 2*(3/2)^p

def boosts (M : Weights) : ℚ := (M.map boost).prod

lemma mass_tips (b : Limb) : profileMass ((row b).map tipType) = 2^(row b).card := by
  rw [profileMass, Multiset.map_map]
  have e : (row b).map (typeMass ∘ tipType) = (row b).map fun _ => (2:ℚ) := by
    apply Multiset.map_congr rfl
    intro i hi
    norm_num [typeMass,tipType,(row_pos b i hi).ne']
  rw [e,Multiset.map_const',Multiset.prod_replicate]

lemma profile_add (m n : Multiset Kind) : profileMass (m+n) = profileMass m * profileMass n := by
  simp [profileMass]

lemma mass_limb (b : Limb) : profileMass (State.below 2 b) = limbMass b := by
  rw [branch_level,profile_add,mass_tips]
  by_cases hb : b=0
  · subst b
    simp [limbMass,profileMass,label]
  simp [hb,profileMass,typeMass,childType,tag,limbMass,mul_comm]

lemma mass_below (s : Trunk.Side) :
    profileMass (s.map fun b : Limb => State.below 2 b).sum = lowerMass s := by
  induction s using Multiset.induction_on with
  | empty => simp [profileMass,lowerMass]
  | cons b s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,profile_add,mass_limb,ih]
    simp [lowerMass]

lemma mass_side (s : Trunk.Side) : profileMass (State.types (n:=2) s) = sideMass s := by
  change profileMass (State.label (n:=2) s ::ₘ (s.map fun b : Limb => State.below 2 b).sum) = _
  rw [side_level s,← Multiset.singleton_add,profile_add,mass_below,mul_comm]
  simp [sideMass,profileMass,centreType,typeMass,Trunk.degree]

lemma mass_match {s t u v : Trunk.Side} (m : Trunk.Match s t u v) :
    sideMass s * sideMass t = sideMass u * sideMass v := by
  have e := congrArg profileMass m.types
  rw [profile_add,profile_add,mass_side s,mass_side t,mass_side u,mass_side v] at e
  exact e

lemma lower_pos (s : Trunk.Side) : 0 < lowerMass s := by
  apply Multiset.prod_pos
  intro a ha
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ha
  unfold limbMass
  split <;> positivity

lemma boosts_pos (M : Weights) : 0 < boosts M := by
  apply Multiset.prod_pos
  intro a ha
  obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ha
  unfold boost
  positivity

@[simp] lemma start_two : start 2 = 2 := map_ofNat _ _
@[simp] lemma start_three : start 3 = 3 := map_ofNat _ _

lemma tips_zero (b : Limb) :
    start (ordinaryTip b) = 2^(row b).card ∧
    start (markedTip b) = 2^(row b).card * 2^(row b).card ∧
    start (thirdTip b) = 0^label b * 3^(row b).card := by
  norm_num [ordinaryTip,markedTip,thirdTip,State.terminalProd,State.starProd,
    map_multiset_prod,Multiset.map_map,Multiset.map_const']

lemma branch_lit {b : Limb} (hl : label b ≠ 0) :
    start (clearBranch b 0) = limbMass b ∧
    start (clearBranch b 1) = 2 * limbMass b ∧
    start (clearBranch b 2) = 2^(row b).card * (2+2^(row b).card) := by
  have hb : b ≠ 0 := by rintro rfl; exact hl (by simp [label])
  obtain ⟨a,c,d⟩ := tips_zero b
  norm_num [clearBranch,hb,zeroChild,hl,limbMass,a,c,d,zero_pow hl]
  constructor <;> ring

lemma branch_dark {b : Limb} (hb : b ≠ 0) (hl : label b = 0) :
    start (clearBranch b 0) = limbMass b * boost (row b).card ∧
    start (clearBranch b 1) = limbMass b * boost (row b).card := by
  have e : (2:ℚ)^(row b).card * (3/2)^(row b).card = 3^(row b).card := by
    rw [← mul_pow]
    norm_num
  obtain ⟨_,_,d⟩ := tips_zero b
  norm_num [clearBranch,hb,zeroChild,hl,limbMass,boost,poleFactor,d]
  linear_combination -2*e

lemma ordinary_entries (s : Trunk.Side) :
    start (clearSide s 0) = lowerMass s * boosts (widths s) ∧
    start (clearSide s 1) = 2^((posStars s).card) * start (clearSide s 0) := by
  induction s using Multiset.induction_on with
  | empty => simp [clearSide,lowerMass,boosts,widths,zeroRows,children,posStars]
  | cons b s ih =>
    have e (i : Fin 3) : start (clearSide (b ::ₘ s) i) =
        start (clearBranch b i) * start (clearSide s i) := by simp [clearSide]
    have m : lowerMass (b ::ₘ s) = limbMass b * lowerMass s := by simp [lowerMass]
    rw [e,e,ih.2,ih.1,m,widths_cons,posStars_cons]
    by_cases hb : b=0
    · subst b
      simp [clearBranch,State.tip,limbMass,label,row]
    by_cases hl : label b=0
    · obtain ⟨a,c⟩ := branch_dark hb hl
      simp [hb,hl,a,c,boosts]
      constructor <;> ring
    obtain ⟨a,c,_⟩ := branch_lit hl
    simp [hl,a,c,pow_succ]
    constructor <;> ring

end D7.Zero
end

-- Original module D7.ZeroIncStrict
/-!
# Strict loss at an additional zero centre

The extra-colour entry at a positive child of weight p carries the
factor 2+2^p instead of (3/2)(1+2^p). Equality is possible only for a
terminal. A live side without zero children has a nonterminal child,
giving a strict product inequality.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

lemma third_branch {b : Limb} (hl : label b ≠ 0) :
    0 < start (clearBranch b 2) ∧
    start (clearBranch b 2) ≤ (3/2) * limbMass b ∧
    (row b ≠ 0 → start (clearBranch b 2) < (3/2) * limbMass b) := by
  rw [(branch_lit hl).2.2,limbMass,ite_eq_right hl]
  have h : 1 ≤ (2:ℚ)^(row b).card := one_le_pow₀ (by norm_num)
  constructor
  · positivity
  rw [mul_left_comm (3/2:ℚ)]
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  intro ne
  have e : 1 < (2:ℚ)^(row b).card := one_lt_pow₀ (by norm_num) (mt Multiset.card_eq_zero.mp ne)
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

def thirdCap (s : Trunk.Side) := (3/2:ℚ)^degree s * lowerMass s

lemma cap_cons {b : Limb} (hb : b ≠ 0) (s : Trunk.Side) :
    thirdCap (b ::ₘ s) = (3/2) * limbMass b * thirdCap s := by
  simp [thirdCap,degree,active,hb,lowerMass,pow_succ]
  ring

lemma third_bound {s : Trunk.Side} (hs : leaves s = 0) (hm : widths s = 0) :
    0 < start (clearSide s 2) ∧
    start (clearSide s 2) ≤ thirdCap s ∧
    (Alive s → start (clearSide s 2) < thirdCap s) := by
  induction s using Multiset.induction_on with
  | empty => simp [clearSide,thirdCap,lowerMass,degree,active,Alive,children]
  | cons b s ih =>
    have hb : b ≠ 0 := by rintro rfl; simp [leaves] at hs
    have hs' : leaves s = 0 := by simpa [leaves,hb,Ne.symm hb] using hs
    have hl : label b ≠ 0 := by
      intro h
      simp [widths_cons,hb,h] at hm
    have hm' : widths s = 0 := by simpa [widths_cons,hl] using hm
    obtain ⟨p,le,lt⟩ := ih hs' hm'
    obtain ⟨q,le',lt'⟩ := third_branch hl
    have e : start (clearSide (b ::ₘ s) 2) =
        start (clearBranch b 2) * start (clearSide s 2) := by simp [clearSide]
    rw [e,cap_cons hb]
    have pos := q.trans_le le'
    refine ⟨mul_pos q p, mul_le_mul le' le p.le pos.le,?_⟩
    intro live
    by_cases hr : row b = 0
    · have h : Alive s := by simpa [Alive,children,hr] using live
      exact (mul_le_mul_of_nonneg_right le' p.le).trans_lt (mul_lt_mul_of_pos_left (lt h) pos)
    exact (mul_lt_mul_of_pos_right (lt' hr) p).trans_le (mul_le_mul_of_nonneg_left le pos.le)

def benchmark (d : ℕ) (M : Weights) (mass : ℚ) : ℚ :=
  2*(1 + 2^d / 2^M.card) * boosts M * mass

lemma one_centre_value {s t : Trunk.Side}
    (hs : leaves s = 0) (ht : leaves t ≠ 0) (hn : widths t = 0)
    (big : 2 ≤ (spokeWeights s t).card) :
    start (poleTest s t) = benchmark (degree s) (spokeWeights s t) (sideMass s * sideMass t) := by
  have e : (2:ℚ)^degree s / 2^(spokeWeights s t).card = 2^(posStars s).card := by
    rw [spokeWeights,ite_eq_right ht,active_count,pow_add]
    field_simp
  have d : (posStars t).card = degree t := by rw [active_count,hn,Multiset.card_zero,add_zero]
  rw [start_pole_test big,ite_eq_right ht,benchmark,e,spokeWeights,ite_eq_right ht]
  obtain ⟨a,b⟩ := ordinary_entries s
  obtain ⟨c,f⟩ := ordinary_entries t
  have k : boosts (widths t) = 1 := by simp [hn,boosts]
  simp only [ordinaryJoin,map_mul,map_add,start_two,b,f,a,c,k,d,sideMass,
    ite_eq_left hs,ite_eq_right ht]
  ring

lemma two_centre_value {s t : Trunk.Side}
    (hs : leaves s = 0) (ht : leaves t = 0) (hn : widths t = 0)
    (live : Alive t) (big : 2 ≤ (spokeWeights s t).card) :
    start (poleTest s t) < benchmark (degree s) (spokeWeights s t) (sideMass s * sideMass t) := by
  have e : (2:ℚ)^degree s / 2^(spokeWeights s t).card = 2^(posStars s).card / 2 := by
    rw [spokeWeights,ite_eq_left ht,Multiset.card_cons,active_count,pow_add,pow_succ]
    field_simp
  have mass : benchmark (degree s) (spokeWeights s t) (sideMass s * sideMass t) =
      2 * (2 + 2^(posStars s).card) * (lowerMass s * boosts (widths s)) * thirdCap t := by
    rw [benchmark,e]
    simp only [spokeWeights,ite_eq_left ht,boosts,Multiset.map_cons,Multiset.prod_cons,
      sideMass,ite_eq_left hs,thirdCap,boost]
    ring
  rw [mass,start_pole_test big,ite_eq_left ht,extraJoin,map_mul,map_mul,
      map_add,map_mul,(ordinary_entries s).2,(ordinary_entries s).1,start_two]
  have pf : start poleFactor = 2 := by simp [poleFactor]
  rw [pf,← add_mul,← mul_assoc]
  exact mul_lt_mul_of_pos_left ((third_bound ht hn).2.2 live)
    (mul_pos (by positivity) (mul_pos (lower_pos s) (boosts_pos _)))

end D7.Zero
end

-- Original module D7.ZeroIncRecover
/-!
# Counting zero centres at matching number one

The edge case is decided by the peeled coefficient. With an isolated
zero there can be only one zero centre. For a larger star without
isolates the pole test decides whether the second centre is a leaf.
-/

noncomputable section
namespace D7.Zero
open D7.Trunk

def BarePair (s t : Trunk.Side) := leaves s = 0 ∧ leaves t = 0

structure StarForm (s t : Trunk.Side) (d : ℕ) (M : Weights) : Prop where
  first : leaves s = 0
  sparse : widths t = 0
  centre : degree s = d
  spokes : spokeWeights s t = M

variable {s t u v : Trunk.Side} {d : ℕ} {M : Weights}

lemma pole_compare (m : Trunk.Match s t u v) (a : StarForm s t d M) (b : StarForm u v d M)
    (big : 2 ≤ M.card) : BarePair s t ↔ BarePair u v := by
  have eq := a.spokes.trans b.spokes.symm
  have lhs : 2 ≤ (spokeWeights s t).card := by rw [a.spokes]; exact big
  have rhs : 2 ≤ (spokeWeights u v).card := by rw [b.spokes]; exact big
  have h := congrArg start (pole_test_equal m a.sparse b.sparse lhs eq)
  have bound : benchmark (degree s) (spokeWeights s t) (sideMass s * sideMass t) =
      benchmark (degree u) (spokeWeights u v) (sideMass u * sideMass v) := by
    rw [eq,a.centre,b.centre,mass_match m]
  constructor
  · rintro ⟨_,ht⟩
    refine ⟨b.first,?_⟩
    by_contra hv
    have k := two_centre_value a.first ht a.sparse m.right lhs
    rw [h,bound,one_centre_value b.first hv b.sparse rhs] at k
    exact (lt_irrefl _ k)
  rintro ⟨_,hv⟩
  refine ⟨a.first,?_⟩
  by_contra ht
  have k := two_centre_value b.first hv b.sparse m.right' rhs
  rw [← h,← bound,one_centre_value a.first ht a.sparse lhs] at k
  exact (lt_irrefl _ k)

lemma reverse_cuts (s t : Trunk.Side) :
    Cuts.cutTable (n:=2) s t = Cuts.cutTable (n:=2) t s := by
  rw [← Graph.all_subgraphs (n:=2) s t, ← Graph.all_subgraphs (n:=2) t s]
  let P := Graph.half (n:=2) s
  let Q := Graph.half (n:=2) t
  exact Graph.iso_invariant (Graph.flip P.graph Q.graph P.root Q.root true)

lemma exchange_left (m : Trunk.Match s t u v) : Trunk.Match t s u v :=
  ⟨m.right,m.left,m.left',m.right',(reverse_cuts t s).trans m.cuts⟩

lemma exchange_right (m : Trunk.Match s t u v) : Trunk.Match s t v u :=
  ⟨m.left,m.right,m.right',m.left',m.cuts.trans (reverse_cuts u v)⟩

lemma star_form (h : configuration s t = .single 0 d M) :
    StarForm s t d M ∨ StarForm t s d M := by
  unfold configuration twoHeads onlyStar at h
  split_ifs at h with hs ht hm hn hw ht hw
  · obtain ⟨_,e,k⟩ := Forest.single.inj h
    exact .inr ⟨ht,hm,e,by rw [spokeWeights,ite_eq_left hs,k]⟩
  · obtain ⟨_,e,k⟩ := Forest.single.inj h
    exact .inl ⟨hs,hn,e,by rw [spokeWeights,ite_eq_left ht,k]⟩
  · obtain ⟨w,e,k⟩ := Forest.single.inj h
    exact .inl ⟨hs,w,e,by rw [spokeWeights,ite_eq_right ht,k]⟩
  · obtain ⟨w,e,k⟩ := Forest.single.inj h
    exact .inr ⟨ht,w,e,by rw [spokeWeights,ite_eq_right hs,k]⟩

lemma bare_swap (s t : Trunk.Side) : BarePair s t ↔ BarePair t s := and_comm

lemma large_star_compare (m : Trunk.Match s t u v) (a : configuration s t = .single 0 d M)
    (b : configuration u v = .single 0 d M) (big : 2 ≤ M.card) :
    BarePair s t ↔ BarePair u v := by
  rcases star_form a with a|a <;> rcases star_form b with b|b
  · exact pole_compare m a b big
  · exact (pole_compare (exchange_right m) a b big).trans (bare_swap v u)
  · exact (bare_swap s t).trans (pole_compare (exchange_left m) a b big)
  exact (bare_swap s t).trans
    ((pole_compare (exchange_right (exchange_left m)) a b big).trans (bare_swap v u))

lemma no_bare_isolates {I : Weights} (hn : I ≠ 0) (h : configuration s t = .single I d M) :
    ¬ BarePair s t := by
  rintro ⟨hs,ht⟩
  rw [configuration,ite_eq_left hs,ite_eq_left ht,twoHeads] at h
  split_ifs at h
  · exact hn (Forest.single.inj h).1.symm
  · exact hn (Forest.single.inj h).1.symm

lemma location_flag {e : Placement} (h : OneZeroEdge s t e) : central e ↔ BarePair s t := by
  cases h with
  | central hs ht _ _ => simp [central,BarePair,hs,ht]
  | left _ _ ht => simp [central,BarePair,ht]
  | right _ _ ht => simp [central,BarePair,ht]

lemma star_edge_compare {I : Weights} {p : ℕ} (m : Trunk.Match s t u v)
    (h : configuration s t = .single I d {p}) : BarePair s t ↔ BarePair u v := by
  obtain ⟨e,he,_,_⟩ := config_edge h
  obtain ⟨f,hf,_,_,_,eq,_⟩ := single_edge_recover m he
  exact (location_flag he).symm.trans (eq.trans (location_flag hf))

theorem star_centre_count (m : Trunk.Match s t u v) (h : nu s t = 1) :
    BarePair s t ↔ BarePair u v := by
  obtain ⟨I,a,L,e⟩ : ∃ I a L, configuration s t = .single I a L := by
    unfold nu at h
    generalize configuration s t = F at h ⊢
    cases F <;> simp only [matching] at h <;> try contradiction
    exact ⟨_,_,_,rfl⟩
  have ha := configuration_regular m.left m.right
  rw [e] at ha
  have hn : L ≠ 0 := ha.2.nonempty
  have k := m.nonpaired (by omega)
  rw [e] at k
  by_cases hc : L.card = 1
  · obtain ⟨p,rfl⟩ := Multiset.card_eq_one.mp hc
    exact star_edge_compare m e
  have hl : L.card ≠ 0 := mt Multiset.card_eq_zero.mp hn
  obtain ⟨J,b,N,f⟩ : ∃ J b N, configuration u v = .single J b N := by
    generalize configuration u v = G at k ⊢
    cases G <;> try contradiction
    exact ⟨_,_,_,rfl⟩
  rw [f] at k
  rcases k with ⟨rfl,⟨rfl,rfl⟩|⟨eq,_⟩⟩
  · by_cases hi : I=0
    · subst I
      exact large_star_compare m e f (by omega)
    exact iff_of_false (no_bare_isolates hi e) (no_bare_isolates hi f)
  exact (hc (Multiset.card_eq_one.mpr ⟨_,eq⟩)).elim

end D7.Zero
end
