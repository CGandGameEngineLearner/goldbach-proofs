import Mathlib
import Conjectures.ArxivProblems.PaleyJointWeights.Projective

/-!
# Simultaneous omissions by parallel affine lines

Apply PowerLimit.Kummer.upper with index two for each complete pattern.
The same estimate will also realize double crossings in the main file.
The threshold is uniform in all fields, supports and projection parameters.
-/

/-!
# Simultaneous strict sign patterns

Apply the verified simultaneous Kummer estimate to each possible pattern.
Remove all roots before filling the other fibers. The result applies to
linear and quadratic constraints together, with constants independent
of their coefficients.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

open Polynomial PowerLimit.Kummer

variable {ι : Type*} [Fintype ι] {F : ι → E[X]} {y : ι → E} {s b : ℕ}

def Room (p s b : ℕ) : Prop :=
  scale (2^s) (4*s) ≤ p.sqrt ∧
  2^s * b + 2^s * (loss (2^s) (4*s) * p.sqrt + 2*s) + 2*s < p

variable (D : OrderData E p)
include D

omit [DecidableEq E] in
lemma half_exp : 2*((p-1)/2) = p-1 := by
  obtain ⟨m,hm⟩ := D.odd
  omega

omit [DecidableEq E] in
lemma half_sign {v : E} (h : v^p = v) (hv : v ≠ 0) :
    v^((p-1)/2) = 1 ∨ v^((p-1)/2) = -1 := by
  rw [← sq_eq_one_iff,← pow_mul,mul_comm,half_exp D]
  apply mul_right_cancel₀ hv
  rw [pow_sub_one_mul D.power.one_lt.ne_zero,h,one_mul]

variable [Fact p.Prime] [CharP E p]

omit [DecidableEq E] [Fact p.Prime] in
lemma two_ne : (2:E) ≠ 0 := by
  rw [Ne,← Nat.cast_ofNat,CharP.cast_eq_zero_iff E p]
  exact Nat.not_dvd_of_pos_of_lt (by decide) D.large

omit [DecidableEq E] in
lemma power_upper [DecidableEq ι] (hf : Exclusive F y)
    (hd : ∀ i, (F i).natDegree ≤ 2) (hs : Fintype.card ι = s)
    (h : Room p s b) (e : ι → E) {T : Finset E}
    (ht : ∀ x ∈ T, x^p = x ∧ ∀ i, (F i).eval x ≠ 0 ∧
      (F i).eval x ^ ((p-1)/2) = e i) :
    2^s * T.card ≤ p + loss (2^s) (4*s)*p.sqrt := by
  let A (i : ι) := C (e i) * F i
  have hd' : 2 * ∑ i, (F i).natDegree ≤ 4*s := by
    have he := sum_le_sum (s := univ) (fun i _ => hd i)
    rw [sum_const,card_univ,hs,smul_eq_mul] at he
    omega
  have hA : 2 * ∑ i, (A i).natDegree ≤ 4*s :=
    le_trans (Nat.mul_le_mul_left _ (sum_le_sum fun i _ => natDegree_C_mul_le _ _)) hd'
  have hp := D.large
  refine upper (A := A) hf (IsPrimitiveRoot.neg_one p (by omega))
    (by simpa only [Nat.cast_ofNat] using two_ne D) (pow_one p).symm D.half (by omega)
    hd' hA (by rw [hs]) h.1 ?_
  intro x hx
  obtain ⟨hx',he⟩ := ht x hx
  refine ⟨hx',fun i => ⟨(he i).1,?_⟩⟩
  rw [show (p+1)/2 = (p-1)/2+1 by omega,pow_succ,(he i).2,eval_mul,eval_C]

omit D [Fact p.Prime] [CharP E p] [DecidableEq E] [Fintype E] in
lemma choose_sign {v : E} (hv : v = 1 ∨ v = -1) : ∃ t : Bool, v = if t then 1 else -1 := by
  rcases hv with h|h
  · exact ⟨true,h⟩
  exact ⟨false,h⟩

lemma pattern (hf : Exclusive F y) (hd : ∀ i, (F i).natDegree ≤ 2)
    (h : Room p (Fintype.card ι) b)
    (ht : ∀ x ∈ base E p, ∀ i, (F i).eval x ^ p = (F i).eval x)
    (e : ι → E) (he : ∀ i, e i = 1 ∨ e i = -1) :
    ∃ T : Finset E, b < T.card ∧ ∀ x ∈ T, x^p = x ∧
      ∀ i, (F i).eval x ≠ 0 ∧ (F i).eval x ^ ((p-1)/2) = e i := by
  classical
  let s := Fintype.card ι
  let B := univ.biUnion (fun i => (F i).roots.toFinset)
  let U := base E p \ B
  have hb : B.card ≤ 2*s := by
    refine le_trans card_biUnion_le ?_
    calc
      _ ≤ ∑ _i : ι, 2 := sum_le_sum fun i _ =>
        (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hd i))
      _ = _ := by simp [s,mul_comm]
  have hu : p ≤ U.card + 2*s := by
    have := card_le_card_sdiff_add_card (s := base E p) (t := B)
    rw [base_size D] at this
    exact this.trans (Nat.add_le_add_left hb _)
  have ht' (x : E) (hx : x ∈ U) (i : ι) : (F i).eval x ≠ 0 := by
    intro h₀
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
      ⟨i,mem_univ _,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hf.nonzero i)).mpr h₀)⟩)
  let sign (g : ι → Bool) (i : ι) : E := if g i then 1 else -1
  let L (g : ι → Bool) := U.filter fun x => ∀ i, (F i).eval x ^ ((p-1)/2) = sign g i
  have cover (x : E) (hx : x ∈ U) : ∃ g, x ∈ L g := by
    choose g hg using fun i => choose_sign (half_sign D (ht x (mem_sdiff.mp hx).1 i) (ht' x hx i))
    exact ⟨g,mem_filter.mpr ⟨hx,hg⟩⟩
  have hall (g : ι → Bool) (x : E) (hx : x ∈ L g) : x^p = x ∧
      ∀ i, (F i).eval x ≠ 0 ∧ (F i).eval x ^ ((p-1)/2) = sign g i := by
    obtain ⟨hx',he'⟩ := mem_filter.mp hx
    exact ⟨fixed.mp (mem_sdiff.mp hx').1,fun i => ⟨ht' x hx' i,he' i⟩⟩
  have h₀ (g : ι → Bool) : 2^s * (L g).card ≤
      U.card + (loss (2^s) (4*s)*p.sqrt + 2*s) := by
    have h₁ := power_upper D hf hd rfl h (sign g) (T := L g) (hall g)
    dsimp [s] at *
    omega
  choose g hg using fun i => choose_sign (he i)
  refine ⟨L g,?_,?_⟩
  · have h₁ := PowerLimit.fill L U rfl cover (by simp [s]) h₀ g
    by_contra! hn
    have h₂ := Nat.mul_le_mul_left (2^s) hn
    have h₃ := h.2
    dsimp [s] at *
    omega
  rw [show e = sign g from funext hg]
  exact hall g


end PaleyJoint
end

/-!
# Norms, signs and projections

A trace and norm realized by a non-fixed element have nonsquare
discriminant in the fixed field.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {x y z c u v : E} (D : OrderData E p)

lemma negate_pm (h : PM e) : PM (-e) := by
  rcases h with rfl|rfl <;> unfold PM <;> decide

def tr (p : ℕ) (z : E) := z+z^p

include D

omit [DecidableEq E] in
lemma tr_fixed (x : E) : (tr p x)^p = tr p x := by
  obtain ⟨σ,hσ⟩ := D.conj
  rw [tr,← hσ,map_add,hσ,hσ (x^p),D.twice,add_comm]

omit [DecidableEq E] in
lemma norm_fixed (x : E) : (x^(p+1))^p = x^(p+1) := by
  rw [pow_succ,mul_pow,D.twice,mul_comm]

omit [DecidableEq E] in
lemma one_dir (h : x^p = x) (hx : x ≠ 0) : x^(p-1) = 1 := by
  apply mul_right_cancel₀ hx
  rw [pow_sub_one_mul D.power.one_lt.ne_zero,h,one_mul]

lemma one_sign (h : x^p = x) (hx : x ≠ 0) : quadraticChar E x = 1 := by
  rw [D.chi hx,one_dir D h hx]
  simp [parity]

lemma square (h : x^p = x) (hx : x ≠ 0) : ∃ t : E, t^2 = x := by
  obtain ⟨t,ht⟩ := IsSquare.exists_sq _ ((quadraticChar_one_iff_isSquare hx).mp
    (one_sign D h hx))
  exact ⟨t,ht.symm⟩

lemma skew (h : x^p = x) (hx : x ≠ 0) (he : x^((p-1)/2) = -1) :
    ∃ t : E, t ≠ 0 ∧ t^2 = x ∧ t^p = -t := by
  obtain ⟨t,ht⟩ := square D h hx
  refine ⟨t,by intro h; simp [h,← ht] at hx,ht,?_⟩
  rw [← pow_sub_one_mul D.power.one_lt.ne_zero,← half_exp D,pow_mul,ht,he,neg_one_mul]

omit [DecidableEq E] in
lemma prescribe (h : x^p = x) (hx : x ≠ 0) : ∃ t : E, t ≠ 0 ∧ t^(p+1) = x := by
  let g := Units.mk0 x hx
  have he : Nat.card Eˣ = (p+1)*(p-1) := D.units.trans (mul_comm _ _)
  obtain ⟨v,hv⟩ := (SquareSupport.cyclic_root he g).mpr (by
    apply Units.ext
    simpa [g] using one_dir D h hx)
  exact ⟨v.val,v.ne_zero,by simpa [g] using congrArg Units.val hv⟩

omit [DecidableEq E] in
lemma exponents : (p-1)*((p+1)/2) = (p+1)*((p-1)/2) := by
    nlinarith [congrArg ((p-1)*·) D.half,congrArg ((p+1)*·) (half_exp D)]

lemma equal_sign (hx : x ≠ 0) (hy : y ≠ 0) (he : x^(p+1) = y^(p+1)) :
    quadraticChar E x = quadraticChar E y := by
  rw [D.chi hx,D.chi hy]
  unfold parity
  have hp := exponents D
  simp only [← pow_mul,hp]
  rw [pow_mul,pow_mul,he]

omit D in
lemma character_exists (D : OrderData E p) (he : PM e) :
    ∃ v : E, v ≠ 0 ∧ quadraticChar E v = e := by
  rcases he with rfl|rfl
  · exact ⟨1,one_ne_zero,map_one _⟩
  obtain ⟨v,hv⟩ := quadraticChar_exists_neg_one (F := E) D.odd_char
  exact ⟨v,by intro h; simp [h] at hv,hv⟩

variable [Fact p.Prime] [CharP E p]

omit [DecidableEq E] [Fact p.Prime] in
lemma projection_exclusion {r : E} (x : E) (hr : x^(p+1) = r)
    (hd : (tr p x)^2-4*r ≠ 0) :
    ((tr p x)^2-4*r)^((p-1)/2) ≠ 1 := by
  have ht : (tr p x)^2-4*r = (x-x^p)^2 := by rw [tr,← hr,pow_succ];ring
  rw [ht] at hd ⊢
  have hn : x-x^p ≠ 0 := by intro he; exact hd (by rw [he,zero_pow (by decide)])
  rw [← pow_mul,half_exp D]
  intro h
  have hne := two_ne D
  have h₀ := pow_sub_one_mul D.power.one_lt.ne_zero (x-x^p)
  rw [h,one_mul,D.sub,D.twice] at h₀
  apply mul_ne_zero hne hn
  linear_combination h₀

omit [Fact p.Prime] in
lemma scaled_sign (h : x^(p+1) = -u)
    (he : u^((p-1)/2) = 1) :
    parity p (-(x^(p-1))) = -1 := by
  have hp := D.large
  have he' := exponents D
  have hn : (-(x^(p-1)))^((p+1)/2) = -1 := by
    rw [← neg_one_mul,mul_pow,← pow_mul,he',pow_mul,h,← neg_one_mul u,mul_pow,he,mul_one,
      ← pow_add,show (p+1)/2+(p-1)/2 = p by have := D.half;omega]
    exact D.odd.neg_one_pow
  have ht : (-1:E) ≠ 1 := by
    intro he''
    apply two_ne D
    linear_combination -he''
  rw [parity,hn,ite_eq_right ht]

omit D [Fact p.Prime] [CharP E p] [DecidableEq E] [Fintype E] in
lemma conjugate_pair {x y : E} (ht : tr p x = tr p y) (hn : x^(p+1) = y^(p+1)) :
    x = y ∨ x = y^p := by
  rw [tr,tr] at ht
  rw [pow_succ,pow_succ] at hn
  rw [← sub_eq_zero,← sub_eq_zero (a := x) (b := y^p),← mul_eq_zero]
  linear_combination x*ht-hn


end PaleyJoint
end

/-!
# Choosing a projection

Vary the divisor in a fixed nonzero norm class. For each prescribed
nonzero numerator a given trace is attained at most twice.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {x y z c u v u₀ : E} {ι : Type*} [Fintype ι]

def proj (p : ℕ) (u x : E) := tr p (x/u)

variable (D : OrderData E p)
include D

omit [DecidableEq E] in
lemma proj_sub (u x y : E) : proj p u (x-y) = proj p u x-proj p u y := by
  simp only [proj,tr,sub_div,D.sub]; ring

omit [DecidableEq E] in
lemma proj_linear (h : z^p = z) (u x y : E) :
    proj p u (x+y*z) = proj p u x + proj p u y*z := by
  obtain ⟨σ,hσ⟩ := D.conj
  simp only [proj,tr,add_div,mul_div_right_comm y z u,← hσ,map_add,map_mul]
  rw [hσ z,h]
  ring

omit D in
lemma on_zero (hu : u₀ ≠ 0) (h : u ∈ oval p 0 u₀) :
    u ≠ 0 ∧ u^(p+1) = u₀^(p+1) := by
  rw [on_oval hu,sub_zero] at h
  refine ⟨?_,h⟩
  intro he
  exact pow_ne_zero (p+1) hu (by rw [← h,he,zero_pow (by omega)])

omit D in
lemma proj_two (hu : u₀ ≠ 0) (x z : E) :
    ((oval p 0 u₀).filter fun u => x ≠ 0 ∧ proj p u x = z).card ≤ 2 := by
  by_contra! hn
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp hn
  obtain ⟨ha₀,hx,ha⟩ := mem_filter.mp ha
  obtain ⟨hb₀,_,hb⟩ := mem_filter.mp hb
  obtain ⟨hc₀,_,hc⟩ := mem_filter.mp hc
  have inj : Function.Injective (fun t => x/t) := by
    intro i j h
    simp only [div_eq_mul_inv,mul_right_inj' hx,inv_inj] at h
    exact h
  have he (u : E) (h : u ∈ oval p 0 u₀) (ht : proj p u x = z) (hne : a ≠ u) :
      x/u = (x/a)^p := by
    have hf := conjugate_pair (x := x/u) (y := x/a) (ht.trans ha.symm)
      (by rw [div_pow,div_pow,(on_zero hu h).2,(on_zero hu ha₀).2])
    exact hf.resolve_left fun h' => hne (inj h'.symm)
  exact hbc (inj ((he b hb₀ hb hab).trans (he c hc₀ hc hac).symm))

/-- A prescribed direction and the collisions of the chosen positive roots
with either root of another quadratic cost at most 2+4s² choices. -/
lemma generic_projection (hu : u₀ ≠ 0)
    {s : ℕ} (hs : Fintype.card ι = s) (hp : 2+4*s^2 < p+1)
    (hv : v ≠ 0) (c d : ι → E) :
    ∃ u ∈ oval p 0 u₀, proj p u v ≠ 0 ∧
      ∀ i j, c i ≠ c j → ((proj p u (c i)+d i)-proj p u (c j))^2 ≠ (d j)^2 := by
  classical
  let cut (x z : E) := (oval p 0 u₀).filter fun u => x ≠ 0 ∧ proj p u x = z
  let pair (t : ι × ι) :=
    cut (c t.1-c t.2) (d t.2-d t.1) ∪ cut (c t.1-c t.2) (-d t.2-d t.1)
  have hpair (t : ι × ι) : (pair t).card ≤ 4 :=
    (card_union_le _ _).trans (Nat.add_le_add (proj_two hu _ _) (proj_two hu _ _))
  have hbad : (cut v 0 ∪ univ.biUnion pair).card ≤ 2+4*s^2 := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add (proj_two hu _ _)
    apply card_biUnion_le.trans
    apply (sum_le_sum (s := univ) fun t _ => hpair t).trans
    simp [hs,sq,mul_comm]
  obtain ⟨u,hu',hb⟩ := exists_mem_notMem_of_card_lt_card
    (hbad.trans_lt (hp.trans_eq (D.oval_card 0 hu).symm))
  refine ⟨u,hu',fun h => hb (mem_union_left _ (mem_filter.mpr ⟨hu',hv,h⟩)),?_⟩
  intro i j hne he
  apply hb
  apply mem_union_right
  refine mem_biUnion.mpr ⟨(i,j),mem_univ _,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · apply mem_union_left
    refine mem_filter.mpr ⟨hu',sub_ne_zero.mpr hne,?_⟩
    rw [proj_sub D]
    linear_combination he
  apply mem_union_right
  refine mem_filter.mpr ⟨hu',sub_ne_zero.mpr hne,?_⟩
  rw [proj_sub D]
  linear_combination he

end PaleyJoint
end

/-!
# Missing a prescribed family of circles

Select a projection with simple private roots and ask that every
discriminant be a nonzero square. This excludes every selected circle
from a positive proportion of the parallel lines.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

open Polynomial PowerLimit.Kummer

variable {ι : Type*} [Fintype ι] {v u u₀ : E} {b : ℕ}

def discr (a d : E) : E[X] := (X-C a)^2-C (d^2)

omit [Fintype E] [DecidableEq E] in
lemma discr_apply (a d x : E) : (discr a d).eval x = (x-a)^2-d^2 := by simp [discr]

omit [Fintype E] [DecidableEq E] in
lemma discr_small (a d : E) : (discr a d).natDegree ≤ 2 := by
  unfold discr
  exact (natDegree_sub_le _ _).trans (by simp)

omit [Fintype E] [DecidableEq E] in
lemma discr_simple {a d : E} (h : 2*d ≠ 0) :
    discr a d ≠ 0 ∧ (discr a d).rootMultiplicity (a+d) = 1 := by
  classical
  have he : discr a d = (X-C (a+d))*(X-C (a-d)) := by
    rw [discr,map_add,map_sub,map_pow]
    ring
  rw [he]
  have h₀ := mul_ne_zero (X_sub_C_ne_zero (a+d)) (X_sub_C_ne_zero (a-d))
  refine ⟨h₀,?_⟩
  have h₁ : ¬ (X-C (a-d)).IsRoot (a+d) := by
    rw [IsRoot.def,eval_sub,eval_X,eval_C,show a+d-(a-d) = 2*d by ring]
    exact h
  rw [rootMultiplicity_mul h₀,rootMultiplicity_X_sub_C,ite_eq_left rfl,
    rootMultiplicity_eq_zero h₁,add_zero]

variable [Fact p.Prime] [CharP E p] (D : OrderData E p)
include D

omit [Fact p.Prime] in
lemma radius {r : E} (hu : u₀ ≠ 0) (hr : r ≠ 0) :
    ∃ d : E, d ≠ 0 ∧ d^2 = 4*(r^(p+1)/u₀^(p+1)) := by
  have hn : (4:E) ≠ 0 := by rw [show (4:E) = 2^2 by ring]; exact pow_ne_zero _ (two_ne D)
  let t := 4*(r^(p+1)/u₀^(p+1))
  have h : t ≠ 0 := mul_ne_zero hn (div_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ hu))
  have ht : t^p = t := by
    obtain ⟨σ,hσ⟩ := D.conj
    unfold t
    rw [← hσ,map_mul,map_ofNat,map_div₀,hσ,hσ (u₀^(p+1)),norm_fixed D,norm_fixed D]
  obtain ⟨d,hd⟩ := square D ht h
  exact ⟨d,fun e => h (by rw [← hd,e,zero_pow (by decide)]),hd⟩

/-- Simultaneous omission of affine norm circles. -/
lemma omit_ovals (hv : v ≠ 0) (hu : u₀ ≠ 0) (c r : ι → E) (hr : ∀ i, r i ≠ 0)
    (hdist : Function.Injective fun i => oval p (c i) (r i))
    (hp : 2+4*(Fintype.card ι)^2 < p+1) (h : Room p (Fintype.card ι) b) :
    ∃ u ∈ oval p 0 u₀, proj p u v ≠ 0 ∧
      ∃ T : Finset E, b < T.card ∧ ∀ x ∈ T, x^p = x ∧
        ∀ i, ∀ y ∈ oval p (c i) (r i), proj p u y ≠ x := by
  choose d hd hd' using fun i => radius D hu (hr i)
  obtain ⟨u,hu',hne,hs⟩ := generic_projection D hu rfl hp hv c d
  have hu₁ := on_zero hu hu'
  let a (i : ι) := proj p u (c i)
  let F (i : ι) := discr (a i) (d i)
  have hx : Exclusive F (fun i => a i+d i) := by
    refine ⟨fun i => (discr_simple (a := a i) (mul_ne_zero (two_ne D) (hd i))).1,
      fun i => (discr_simple (mul_ne_zero (two_ne D) (hd i))).2,?_⟩
    intro i j hn
    rw [discr_apply,sub_ne_zero]
    by_cases hc : c i = c j
    · have he : a i = a j := by simp only [a,hc]
      rw [he,add_sub_cancel_left,hd',hd']
      intro ht
      have h₄ : (4:E) ≠ 0 := by rw [show (4:E) = 2^2 by ring];exact pow_ne_zero _ (two_ne D)
      have he' := (div_left_inj₀ (pow_ne_zero (p+1) hu)).mp (mul_left_cancel₀ h₄ ht)
      apply hn
      apply hdist
      ext y
      rw [on_oval (hr j),on_oval (hr i),hc,he']
    exact hs i j hc
  have hfix (x : E) (ht : x ∈ base E p) (i : ι) : (F i).eval x ^ p = (F i).eval x := by
    obtain ⟨σ,hσ⟩ := D.conj
    have hf : (d i ^ 2)^p = d i ^ 2 := by
      rw [hd',← hσ,map_mul,map_ofNat,map_div₀,hσ,hσ (u₀^(p+1)),norm_fixed D,norm_fixed D]
    rw [discr_apply,D.sub,← pow_mul,mul_comm 2 p,pow_mul,D.sub,fixed.mp ht,hf]
    rw [show a i ^ p = a i from tr_fixed D _]
  obtain ⟨T,ht,hh⟩ := pattern D hx (fun _ => discr_small _ _) h hfix
    (fun _ => 1) (fun _ => Or.inl rfl)
  refine ⟨u,hu',hne,T,ht,fun x hxt => ⟨(hh x hxt).1,?_⟩⟩
  intro i y hy he
  have hf : (F i).eval x = (tr p ((y-c i)/u))^2 - 4*((r i)^(p+1)/u^(p+1)) := by
    change _ = (proj p u (y-c i))^2-_
    rw [proj_sub D,he,hu₁.2,discr_apply,hd']
  have hh' := (hh x hxt).2 i
  rw [hf] at hh'
  exact projection_exclusion D _ (by rw [div_pow,(on_oval (hr i)).mp hy]) hh'.1 hh'.2

end PaleyJoint
end

/-!
# Transverse parallels

For an arbitrary family missing infinity we get many points of a given
line at which an opposite-sign transverse line avoids the family.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

variable {x y z c u v : E} (D : OrderData E p)

include D

lemma proj_zero (h : proj p u v = 0)
    (hc : x ∈ flat p c v) : proj p u x = proj p u c := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
  rw [proj_linear D (fixed.mp ht),h,zero_mul,add_zero]

lemma proj_inj (h : proj p u v ≠ 0) (hx : x ∈ flat p c v) (hy : y ∈ flat p c v)
    (he : proj p u x = proj p u y) : x = y := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  rw [proj_linear D (fixed.mp ht),proj_linear D (fixed.mp hs)] at he
  rw [mul_left_cancel₀ h (add_left_cancel he)]

lemma proj_point (h : proj p u v ≠ 0) (c : E) {x : E} (hx : x^p = x) :
    ∃ y ∈ flat p c v, proj p u y = x := by
  let t := (x-proj p u c)/proj p u v
  have ht : t^p = t := by
    simp only [t,proj,div_pow,D.sub,hx,tr_fixed D]
  exact ⟨_,mem_image.mpr ⟨t,fixed.mpr ht,rfl⟩,by
    rw [proj_linear D ht]
    unfold t
    rw [mul_div_cancel₀ _ h,add_sub_cancel]⟩

lemma perpendicular (hu : u ≠ 0) :
    ∃ d : E, d ≠ 0 ∧ proj p u d = 0 ∧ quadraticChar E d = parity p (-(u^(p-1))) := by
  obtain ⟨a,ha,he⟩ := D.direction D.neg_root
  refine ⟨u*a,mul_ne_zero hu ha,?_,?_⟩
  · rw [proj,tr,mul_div_cancel_left₀ _ hu,← pow_sub_one_mul D.power.one_lt.ne_zero a,
      he,neg_one_mul,add_neg_cancel]
  rw [map_mul,D.chi ha,he,D.sign_eq hu,mul_comm]

variable [Fact p.Prime] [CharP E p]

theorem avoiding {s : ℕ} {F : Finset (Finset (Option E))}
    (hc : ∀ A ∈ F, Circle p A) (hf : ∀ A ∈ F, none ∉ A)
    (c : E) (hv : v ≠ 0) (he : PM e) (hp : 2+4*F.card^2 < p+1)
    (h : Room p F.card s) :
    ∃ d : E, d ≠ 0 ∧ quadraticChar E d = -e ∧
      ∃ T ⊆ flat p c v, s < T.card ∧ ∀ x ∈ T, ∀ y ∈ flat p x d,
        (y ∈ flat p c v → x = y) ∧ ∀ A ∈ F, some y ∉ A := by
  classical
  choose a r hr hr' using fun i : F => (hc i i.property).ordinary D (hf i i.property)
  have hi : Function.Injective fun i : F => oval p (a i) (r i) := by
    intro i j heq
    exact Subtype.ext ((hr' i).trans ((congrArg affine heq).trans (hr' j).symm))
  obtain ⟨u₀,hu₀,hsg⟩ := D.sign_exists (negate_pm he)
  obtain ⟨u,hu,hn,T,hT,ht⟩ := omit_ovals D hv hu₀ a r hr hi (by rwa [Fintype.card_coe])
    (by rwa [Fintype.card_coe] : Room p (Fintype.card F) s)
  have hu' := on_zero hu₀ hu
  obtain ⟨d,hd,hd₀,hd₁⟩ := perpendicular D hu'.1
  have hs : quadraticChar E d = -e := by
    rw [hd₁,D.sign_eq hu'.1,equal_sign D hu'.1 hu₀ hu'.2,← D.sign_eq hu₀,hsg]
  choose y hy hy' using fun x : T => proj_point D hn c (ht x x.property).1
  have hj : Function.Injective y := by
    intro x z h
    apply Subtype.ext
    rw [← hy' x,← hy' z,h]
  refine ⟨d,hd,hs,univ.image y,?_,by rwa [card_image_of_injective _ hj,card_univ,Fintype.card_coe],?_⟩
  · intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact hy t
  intro x hx z hz
  obtain ⟨t,_,rfl⟩ := mem_image.mp hx
  have h₁ := proj_zero D hd₀ hz
  refine ⟨fun hz' => proj_inj D hn (hy t) hz' h₁.symm,?_⟩
  intro A hA hz'
  have heq := hr' ⟨A,hA⟩
  change A = _ at heq
  rw [heq,mem_affine] at hz'
  exact (ht t t.property).2 ⟨A,hA⟩ z hz' (h₁.trans (hy' t))

end PaleyJoint
end

/-!
# Uniform room for all ranks and both signs

Only the number of generators is held fixed. The same constants handle
the square-root error, the changed support after pivoting and every sign
pattern required for the construction.
-/

noncomputable section

namespace PaleyJoint

open Finset PaleyModes

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {p : ℕ} {e : ℤ} {h : Option E → ℤ} {A B : Finset (Option E)}

def scaleBound (k p : ℕ) := (k+1)*(p.sqrt+1)
def slack (k p : ℕ) := 6*scaleBound k p + 2*k

structure Plenty (k p : ℕ) : Prop where
  size : 100*(k+1)*scaleBound k p < p
  patterns : ∀ s ≤ (k+1)^2, Room p s (6*scaleBound k p)

namespace Plenty

open PowerLimit.Kummer Filter

lemma linear (n : ℕ) : ∀ᶠ p : ℕ in atTop, n*(p.sqrt+1) < p := by
  filter_upwards [eventually_ge_atTop ((n+1)*(n+1))] with p hp
  have h := Nat.le_sqrt.mpr hp
  have h' := Nat.mul_le_mul_right (p.sqrt+1) h
  nlinarith [Nat.sqrt_le p]

lemma eventual (k : ℕ) : ∀ᶠ p : ℕ in atTop, Plenty k p := by
  have hi : ∀ᶠ p : ℕ in atTop, ∀ s ∈ range ((k+1)^2+1), Room p s (6*scaleBound k p) := by
    rw [eventually_all_finset]
    intro s _
    let a := scale (2^s) (4*s)
    let n := loss (2^s) (4*s)
    filter_upwards [eventually_ge_atTop (a*a),
      linear (2^s*(6*(k+1)) + 2^s*(n+2*s) + 2*s)] with p hp hn
    refine ⟨Nat.le_sqrt.mpr hp,lt_of_le_of_lt ?_ hn⟩
    change 2^s * _ + 2^s * (n * _ + _) + _ ≤ _
    unfold scaleBound
    ring_nf
    omega
  filter_upwards [linear (100*(k+1)*(k+1)),hi] with p hp h
  exact ⟨by simpa only [scaleBound,mul_assoc] using hp,
    fun s hs => h s (mem_range.mpr (Nat.lt_succ_of_le hs))⟩

variable {k p : ℕ} (H : Plenty k p)
include H

lemma rough : 100*scaleBound k p < p ∧ k+1 ≤ scaleBound k p := by
  exact ⟨(Nat.mul_le_mul_right _ (by omega : 100 ≤ 100*(k+1))).trans_lt H.size,
    Nat.le_mul_of_pos_right _ (by omega)⟩

lemma small : 100*(k+1)^2 < p := by
  rw [pow_two,← mul_assoc]
  exact (Nat.mul_le_mul_left _ H.rough.2).trans_lt H.size

omit H in
lemma support (k p : ℕ) : (k+1)*(p+1) < (scaleBound k p + 1)^2 := by
  have hh : p+1 ≤ (p.sqrt+1)^2 := by
    rw [sq];exact Nat.lt_succ_sqrt p
  have he : (k+1)*(p+1) ≤ (scaleBound k p)^2 := by
    rw [scaleBound,mul_pow]
    exact Nat.mul_le_mul (by nlinarith) hh
  exact he.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))

lemma allowance : (k+1)*(slack k p + 2*k) < p := by
  have h : slack k p + 2*k ≤ 100*scaleBound k p := by
    have := H.rough;unfold slack;omega
  nlinarith [Nat.mul_le_mul_left (k+1) h,H.size]

lemma projection {s : ℕ} (hs : s ≤ k) :
    2+4*s^2 < p+1 ∧ Room p s (6*scaleBound k p) :=
  ⟨by nlinarith [H.small], H.patterns s (by nlinarith)⟩

end Plenty

end PaleyJoint
end
