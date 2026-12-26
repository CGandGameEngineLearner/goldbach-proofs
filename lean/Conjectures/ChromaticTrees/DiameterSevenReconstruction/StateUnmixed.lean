import Mathlib.Algebra.Polynomial.Reverse
import Conjectures.ChromaticTrees.DiameterSevenReconstruction.StateTwist

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.StateSwitch
/-!
# Simultaneously switching all positive branches

At the first order of change, the coprime factors can be compared
one size at a time. Each size uses its own change of coordinate.
Consequently the entire product has the same first difference
whether its parent is selected or unselected.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def admissible (L : ℕ) (s : Multiset Tag) := ∀ j ∈ s, 0 < j.2.card ∧ j.2.card ∣ L

def atSize (d : ℕ) (s : Multiset Tag) := s.filter fun j => j.2.card=d
def withoutSize (d : ℕ) (s : Multiset Tag) := s.filter fun j => j.2.card≠d

lemma size_parts (d : ℕ) (s : Multiset Tag) : atSize d s + withoutSize d s = s :=
  Multiset.filter_add_not _ _

lemma size_types {s t : Multiset Tag} (h : s.map childType=t.map childType) (d : ℕ) :
    (atSize d s).map childType=(atSize d t).map childType ∧
    (withoutSize d s).map childType=(withoutSize d t).map childType := by
  have e := congrArg (Multiset.filter fun p : Kind => p.1=d) h
  have f := congrArg (Multiset.filter fun p : Kind => p.1≠d) h
  rw [Multiset.filter_map,Multiset.filter_map] at e f
  exact ⟨e,f⟩

lemma blocks_separate {s t : Multiset Tag}
    (h : ∀ p ∈ s, ∀ q ∈ t, 0 < p.2.card ∧ p.2.card ≠ q.2.card) :
    IsCoprime ((s.map childType).map block).prod ((t.map childType).map block).prod := by
  induction s using Multiset.induction_on with
  | empty => simp; exact isCoprime_one_left
  | cons p s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons]
    refine IsCoprime.mul_left ?_ (ih fun i hi => h i (Multiset.mem_cons_of_mem hi))
    have hp := h p (Multiset.mem_cons_self _ _)
    clear h ih
    induction t using Multiset.induction_on with
    | empty => simp; exact isCoprime_one_right
    | cons q t ih =>
      obtain ⟨a,b⟩ := hp q (Multiset.mem_cons_self _ _)
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons]
      exact (block_coprime a (fun he => b (congrArg Prod.fst he))).mul_right
        (ih fun i hi => hp i (Multiset.mem_cons_of_mem hi))

lemma toggled_zero (L : ℕ) (s : Multiset Tag) :
    (X:Bi) ∣ responseProd L true s - responseProd L false s := by
  rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,response_base,response_base,sub_self]

lemma switch_combine {p q u v p' q' u' v' : Bi} {n : ℕ}
    (ha : X^n ∣ p-q) (hb : X^n ∣ u-v)
    (hx : X ∣ u'-u) (hy : X ∣ q'-q)
    (h : X^(n+1) ∣ (p'-q')-(p-q)) (k : X^(n+1) ∣ (u'-v')-(u-v)) :
    X^(n+1) ∣ (p'*u'-q'*v')-(p*u-q*v) := by
  have h₁ : X^(n+1) ∣ (p-q)*(u'-u) := by rw [pow_succ]; exact mul_dvd_mul ha hx
  have h₂ : X^(n+1) ∣ (u-v)*(q'-q) := by rw [pow_succ]; exact mul_dvd_mul hb hy
  refine (dvd_add (dvd_add h₁ h₂)
    (dvd_add (dvd_mul_of_dvd_left h u') (dvd_mul_of_dvd_left k q'))).trans (dvd_of_eq ?_)
  ring

lemma admissible_sub {L : ℕ} {s t : Multiset Tag} (h : admissible L s) (k : t ≤ s) :
    admissible L t := fun _ e => h _ (Multiset.mem_of_le k e)

theorem switch_order {L : ℕ} {s t : Multiset Tag}
    (hs : admissible L s) (ht : admissible L t) (he : s.map childType=t.map childType)
    {n : ℕ} (h : X^n ∣ responseProd L false s - responseProd L false t) :
    X^(n+1) ∣ (responseProd L true s-responseProd L true t) -
      (responseProd L false s-responseProd L false t) := by
  induction s using Multiset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hz : s=0
    · subst s
      have ht0 : t=0 := Multiset.map_eq_zero.mp (by rw [←he,Multiset.map_zero])
      simp [ht0]
    obtain ⟨j,hj⟩ := Multiset.exists_mem_of_ne_zero hz
    let d := j.2.card
    obtain ⟨k,hk⟩ := (hs j hj).2
    have e := size_types he d
    have lo (l : Multiset Tag) : atSize d l ≤ l := (Multiset.le_add_right _ (withoutSize d l)).trans_eq
      (size_parts _ _)
    have hi (l : Multiset Tag) : withoutSize d l ≤ l :=
      (Multiset.le_add_left _ (atSize d l)).trans_eq (size_parts _ _)
    have hlt : withoutSize d s < s := by
      apply lt_of_le_of_ne (hi s)
      intro ho
      have hm : j ∈ withoutSize d s := ho.symm ▸ hj
      exact (Multiset.mem_filter.mp hm).2 rfl
    have hc : IsCoprime (eval 0 (responseProd L false (atSize d s)))
        (eval 0 (responseProd L false (withoutSize d s))) := by
      rw [response_base,response_base]
      apply blocks_separate
      intro p hp q hq
      exact ⟨(admissible_sub hs (lo s) p hp).1,fun eq =>
        (Multiset.mem_filter.mp hq).2 (eq.symm.trans (Multiset.mem_filter.mp hp).2)⟩
    have base : eval 0 (responseProd L false (atSize d s)) =
        eval 0 (responseProd L false (atSize d t)) := by rw [response_base,response_base,e.1]
    have lf (l : Multiset Tag) (b : Bool) :
        responseProd L b l =
          responseProd L b (atSize d l)*responseProd L b (withoutSize d l) := by
      rw [←response_append,size_parts]
    rw [lf s,lf t] at h
    obtain ⟨a,b⟩ := coprime_lift
      (bounded_resp _ _ (fun i hi => (admissible_sub hs (lo s) i hi).1))
      (bounded_resp _ _ (fun i hi => (admissible_sub ht (lo t) i hi).1)) base hc h
    have g (l : Multiset Tag) : twist k (responseProd L false (atSize d l)) =
        responseProd L true (atSize d l) := by
      apply twist_group
      intro i hi
      rw [(Multiset.mem_filter.mp hi).2,mul_comm]
      exact hk.symm
    have z := twist_step k a
    rw [D7.HomRules.map_sub,g,g] at z
    rw [lf s true,lf t true,lf s false,lf t false]
    exact switch_combine a b (toggled_zero _ _) (toggled_zero _ _) z
      (ih _ hlt (admissible_sub hs (hi s)) (admissible_sub ht (hi t)) e.2 b)

end D7.State
end

-- Original module D7.StateMarks
/-!
# Reading the terminal rows from their marked factors

Reflection turns a product of 1+Xc into a monic product of X+c.
The value at T=0 determines the original leaf label. The value
at T=-1 then removes the terminal normalization.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def linearList {K : Type} [CommRing K] (l : Multiset K) := (l.map fun c => 1+X*C c).prod

lemma reflect_product {K : Type} [CommRing K] [IsDomain K] (l : Multiset K) :
    reflect l.card (RowRec.product l) = linearList l := by
  induction l using Multiset.induction_on with
  | empty => simp [linearList,RowRec.product,reflect_one]
  | cons c l ih =>
    have h : reflect 1 (X+C c) = 1+X*C c := by
      have e : reflect 1 (X:K[X]) = 1 := by
        simp
      rw [reflect_add,e,reflect_C,pow_one,mul_comm]
    rw [Multiset.card_cons,add_comm l.card,RowRec.product_cons,
      reflect_mul _ _ (natDegree_X_add_C _).le (RowRec.product_degree _).le,h,ih]
    simp [linearList]

lemma linearList_inj {K : Type} [CommRing K] [IsDomain K] {s t : Multiset K}
    (hc : s.card=t.card) (he : linearList s=linearList t) : s=t := by
  rw [←reflect_product,←reflect_product,hc] at he
  apply RowRec.product_injective
  have h := congrArg (reflect t.card) he
  rwa [reflect_reflect,reflect_reflect] at h

lemma comp_inj {K : Type} [CommRing K] [IsDomain K] (r : K[X]) (hr : 0 < r.natDegree) :
    Function.Injective (compRingHom r) := by
  intro f g h
  have e : (f-g).comp r = 0 := by
    change compRingHom r (f-g) = _
    rw [D7.HomRules.map_sub,h,sub_self]
  rcases comp_eq_zero_iff.mp e with h0|⟨_,he⟩
  · exact sub_eq_zero.mp h0
  have k := congrArg Polynomial.natDegree he
  rw [natDegree_C] at k
  omega

def power3 (i : ℕ) : ℚ := 3^i

lemma term_as_comp (r : Uni) (c : Row) :
    terminalProd r sampleZ c = compRingHom r (linearList (c.map power3)) := by
  have e : compRingHom r X = X.comp r := rfl
  have f (a : ℚ) : compRingHom r (C a) = C a := C_comp
  simp only [terminalProd,sampleZ,linearList,map_multiset_prod,Multiset.map_map,
    Function.comp_def,D7.HomRules.map_add,D7.HomRules.map_one,D7.HomRules.map_mul,power3,f,
    D7.HomRules.map_pow,e,X_comp]

lemma residue_mark {L : ℕ} (hL : 0 < L) (j : Tag) :
    eval (-1) (terminalRatio L j.2) = (terminalUnit j.2)⁻¹ := by
  have he : eval (-1) (stretchV L) = 0 := by simp [stretchV,eval_mul,eval_pow,hL.ne']
  rw [terminalRatio,eval_mul,eval_C,terminal_eval_at,he]
  simp [terminalProd,Multiset.map_const']

lemma mark_inj {L : ℕ} (hL : 0 < L) {j k : Tag} (hc : j.2.card=k.2.card)
    (h : mark L j=mark L k) : j=k := by
  have e := congrArg (eval 0) h
  rw [mark_zero,mark_zero] at e
  have h1 := seed_inj e
  rw [mark,mark,h1] at h
  have eq := mul_left_cancel₀ (C_ne_zero.mpr (seed_pos _).ne') h
  have h2 := congrArg (eval (-1)) eq
  rw [residue_mark hL j,residue_mark hL k,inv_inj] at h2
  rw [terminalRatio,terminalRatio,h2,term_as_comp,term_as_comp] at eq
  have hp : 0 < (stretchV L).natDegree := by
    rw [stretchV,natDegree_C_mul (by norm_num : (2:ℚ)≠0),natDegree_pow]
    rw [show (1+X:Uni).natDegree=1 by rw [add_comm]; simp,mul_one]
    exact hL
  have h3 := comp_inj _ hp (mul_left_cancel₀ (C_ne_zero.mpr
    (inv_ne_zero (unit_positive _).ne')) eq)
  have he := linearList_inj (by rw [Multiset.card_map,Multiset.card_map,hc]) h3
  exact Prod.ext h1 (Multiset.map_injective (f:=power3)
    (pow_right_strictMono₀ (show (1:ℚ)<3 by norm_num)).injective he)

end D7.State
end

-- Original module D7.StateResponseRead
/-!
# Inverting the unselected branch product

Coprime lifting separates each fixed size. After swapping the two
variables, the product at that size is a composition of a product
of linear polynomials with the power map Y ↦ Y^p.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def swapVariables : Bi →+* Bi := eval₂RingHom liftT (C X)

lemma swap_C (p : Uni) : swapVariables (C p) = liftT p := eval₂_C _ _
lemma swap_X : swapVariables X = C X := eval₂_X _ _

lemma swap_lift (p : Uni) : swapVariables (liftT p) = C p := by
  have e : swapVariables.comp liftT = C :=
    ringHom_ext' (RingHom.ext_rat _ _) (by rw [RingHom.comp_apply,lift_X,swap_X])
  exact DFunLike.congr_fun e p

lemma swap_response (L d : ℕ) (j : Tag) (h : j.2.card=d) :
    swapVariables (response L false j) = compRingHom (X^d) (1+X*C (mark L j)) := by
  have hx : compRingHom (X^d) X = (X^d : Bi) := X_comp
  have hc (p : Uni) : compRingHom (X^d) (C p) = C p := C_comp
  simp only [response,amplitude,Bool.false_eq_true,ite_false,one_mul,D7.HomRules.map_add,
    D7.HomRules.map_one,D7.HomRules.map_mul,swap_C,swap_lift,D7.HomRules.map_pow,lift_X,h,hx,hc]

lemma swap_group (L d : ℕ) {s : Multiset Tag} (hs : ∀ j ∈ s, j.2.card=d) :
    swapVariables (responseProd L false s) =
      compRingHom (X^d) (linearList (s.map (mark L))) := by
  rw [responseProd,map_multiset_prod,linearList,map_multiset_prod,
    Multiset.map_map,Multiset.map_map,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun j hj => swap_response L d j (hs j hj))

lemma fixed_size_recover {L d : ℕ} (hL : 0 < L) (hd : 0 < d)
    {s t : Multiset Tag} (hs : ∀ j ∈ s, j.2.card=d) (ht : ∀ j ∈ t, j.2.card=d)
    (hc : s.card=t.card) (h : responseProd L false s = responseProd L false t) :
    s=t := by
  have e := congrArg swapVariables h
  rw [swap_group L d hs,swap_group L d ht] at e
  have hp : 0 < (X^d:Bi).natDegree := by rw [natDegree_X_pow]; exact hd
  have he := linearList_inj (by rw [Multiset.card_map,Multiset.card_map,hc]) (comp_inj _ hp e)
  rw [←Multiset.rel_eq,Multiset.rel_map_left,Multiset.rel_map_right] at he
  apply Multiset.rel_eq.mp
  exact he.mono fun a ha b hb he => mark_inj hL ((hs a ha).trans (ht b hb).symm) he

lemma isolate_group {L : ℕ} {s t : Multiset Tag}
    (hs : admissible L s) (ht : admissible L t) (he : s.map childType=t.map childType)
    (h : responseProd L false s = responseProd L false t) (d : ℕ) :
    responseProd L false (atSize d s) = responseProd L false (atSize d t) := by
  have alo (l : Multiset Tag) : atSize d l ≤ l :=
    (Multiset.le_add_right _ (withoutSize d l)).trans_eq (size_parts _ _)
  have e := (size_types he d).1
  have base : eval 0 (responseProd L false (atSize d s)) =
      eval 0 (responseProd L false (atSize d t)) := by rw [response_base,response_base,e]
  have hc : IsCoprime (eval 0 (responseProd L false (atSize d s)))
      (eval 0 (responseProd L false (withoutSize d s))) := by
    rw [response_base,response_base]
    apply blocks_separate
    intro p hp q hq
    exact ⟨(admissible_sub hs (alo s) p hp).1,fun eq =>
      (Multiset.mem_filter.mp hq).2 (eq.symm.trans (Multiset.mem_filter.mp hp).2)⟩
  have eq (l : Multiset Tag) : responseProd L false (atSize d l) *
      responseProd L false (withoutSize d l) = responseProd L false l := by
    rw [←response_append,size_parts]
  apply sub_eq_zero.mp
  ext i : 2
  have hh := coprime_lift (n:=i+1)
    (bounded_resp _ _ (fun a ha => (admissible_sub hs (alo s) a ha).1))
    (bounded_resp _ _ (fun a ha => (admissible_sub ht (alo t) a ha).1)) base hc
    (u:=responseProd L false (withoutSize d s)) (v:=responseProd L false (withoutSize d t))
    (by rw [eq,eq,h,sub_self]; exact dvd_zero _)
  rw [coeff_zero]
  exact X_pow_dvd_iff.mp hh.1 i (Nat.lt_succ_self _)

theorem response_recover {L : ℕ} (hL : 0 < L) {s t : Multiset Tag}
    (hs : admissible L s) (ht : admissible L t) (he : s.map childType=t.map childType)
    (h : responseProd L false s = responseProd L false t) : s=t := by
  apply Multiset.ext.mpr
  intro j
  by_cases hz : j.2.card=0
  · rw [Multiset.count_eq_zero.mpr (fun hj => (hs j hj).1.ne' hz),
      Multiset.count_eq_zero.mpr (fun hj => (ht j hj).1.ne' hz)]
  have a := isolate_group hs ht he h j.2.card
  have hc := congrArg Multiset.card (size_types he j.2.card).1
  rw [Multiset.card_map,Multiset.card_map] at hc
  have e := fixed_size_recover hL (Nat.pos_of_ne_zero hz)
    (fun _ hj => (Multiset.mem_filter.mp hj).2)
    (fun _ hj => (Multiset.mem_filter.mp hj).2) hc a
  simpa [atSize,Multiset.count_filter] using congrArg (Multiset.count j) e

end D7.State
end

-- Original module D7.StateMixRead
/-!
# Identifying one list of positive branches from two parent states

The outside weights can be arbitrary polynomials. Only their sum
at T=0 must be nonzero. A first difference of the branch products
survives both choices of parent state with the same coefficient.
-/

noncomputable section
namespace D7.State
open Polynomial D7.Trunk

def mixResponse (L : ℕ) (a b : Bi) (s : Multiset Tag) :=
  a*responseProd L false s + b*responseProd L true s

lemma mixture_vanish {L : ℕ} {s t : Multiset Tag}
    (hs : admissible L s) (ht : admissible L t) (he : s.map childType=t.map childType)
    {a b : Bi} (hab : eval 0 (a+b) ≠ 0) (h : mixResponse L a b s=mixResponse L a b t) (n : ℕ) :
    X^n ∣ responseProd L false s - responseProd L false t := by
  induction n with
  | zero => simp
  | succ n ih =>
    let p := responseProd L false s - responseProd L false t
    let q := responseProd L true s - responseProd L true t
    have ht' : X^(n+1) ∣ q-p := switch_order hs ht he ih
    have e : X^(n+1) ∣ p*(a+b) := by
      refine (dvd_mul_of_dvd_left ht' (-b)).trans (dvd_of_eq ?_)
      unfold p q
      unfold mixResponse at h
      linear_combination -h
    have k := X_pow_dvd_iff.mp e n (Nat.lt_succ_self n)
    change X^n ∣ p at ih
    rw [lowest_product ih] at k
    exact step_dvd ih ((mul_eq_zero.mp k).resolve_right hab)

theorem mixture_recover {L : ℕ} (hL : 0 < L) {s t : Multiset Tag}
    (hs : admissible L s) (ht : admissible L t) (he : s.map childType=t.map childType)
    {a b : Bi} (hab : eval 0 (a+b) ≠ 0) (h : mixResponse L a b s=mixResponse L a b t) : s=t := by
  apply response_recover hL hs ht he
  apply sub_eq_zero.mp
  ext i : 2
  rw [coeff_zero]
  exact X_pow_dvd_iff.mp (mixture_vanish hs ht he hab h (i+1)) i (Nat.lt_succ_self _)

def commonOrder (s t : Multiset Tag) :=
  Nat.factorial ((s+t).map fun j => j.2.card).sum

lemma order_ok {s t : Multiset Tag} (h : ∀ j ∈ s+t, 0 < j.2.card) :
    0 < commonOrder s t ∧ admissible (commonOrder s t) s ∧ admissible (commonOrder s t) t := by
  have e (j : Tag) (hj : j ∈ s+t) : 0 < j.2.card ∧ j.2.card ∣ commonOrder s t :=
    ⟨h j hj,Nat.dvd_factorial (h j hj)
      (Multiset.le_sum_of_mem ((Multiset.mem_map (f:=fun j : Tag => j.2.card)).mpr ⟨j,hj,rfl⟩))⟩
  exact ⟨Nat.factorial_pos _,fun j hj => e j (Multiset.mem_add.mpr (.inl hj)),
    fun j hj => e j (Multiset.mem_add.mpr (.inr hj))⟩

end D7.State
end

-- Original module D7.StateGrid
/-!
# The actual two-centre equation on the transverse curve

Here the independent variables of ℚ[Y][T] are Y and T. Take
x = 2, z = 3 and v = 2(1+T)^L. The three-state relation fixes g.
The unsuppressed weights of the two parent states are explicit.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def constBi : ℚ →+* Bi := C.comp C
def gridX : Bi := constBi 2
def gridZ : Bi := constBi 3
def gridY : Bi := C X
def gridV (L : ℕ) := liftT (stretchV L)
def gridG (L : ℕ) :=
  (gridY*(1+gridV L)-gridZ*(1+gridX))*constBi (1/2)

lemma gridX_eq : gridX = 2 := by rw [gridX,map_ofNat]
lemma gridZ_eq : gridZ = 3 := by rw [gridZ,map_ofNat]

lemma grid_relation (L : ℕ) :
    gridY*(1+gridV L)+gridG L = gridZ*(1+gridX+gridG L) := by
  have e : (2:Bi)*constBi (1/2)=1 := by
    simpa only [D7.HomRules.map_ofNat,D7.HomRules.map_mul,D7.HomRules.map_one] using
      congrArg constBi (show (2:ℚ)*(1/2)=1 by norm_num)
  rw [gridG,gridZ_eq]
  linear_combination -(gridY*(1+gridV L)-3*(1+gridX))*e

def branchUnit (l : Multiset Tag) : ℚ := (l.map fun j => terminalUnit j.2).prod
def gridWeight (L : ℕ) (b : Bool) := if b then gridV L else gridX

lemma grid_rewrite (L : ℕ) (b : Bool) :
    gridWeight L b = gridX * liftT (amplitude L b) := by
  cases b
  · simp [gridWeight,amplitude]
  simp only [gridWeight,amplitude,ite_true,gridV,stretchV,D7.HomRules.map_mul,lift_C]
  rfl

lemma grid_terminal_x (c : Row) :
    terminalProd gridX gridZ c = constBi (terminalUnit c) := by
  simp only [terminalUnit,terminalProd,map_multiset_prod,Multiset.map_map,Function.comp_def,
    D7.HomRules.map_add,D7.HomRules.map_one,D7.HomRules.map_mul,D7.HomRules.map_pow]
  rfl

lemma grid_terminal_v (L : ℕ) (c : Row) :
    terminalProd (gridV L) gridZ c = liftT (terminalProd (stretchV L) sampleZ c) := by
  simp only [terminalProd,map_multiset_prod,Multiset.map_map,Function.comp_def,
    D7.HomRules.map_add,D7.HomRules.map_one,D7.HomRules.map_mul,D7.HomRules.map_pow,sampleZ,lift_C,gridV]
  rfl

lemma grid_child (L : ℕ) (b : Bool) (j : Tag) :
    litTerm gridX (gridV L) gridY gridZ (gridWeight L b) j =
      constBi (terminalUnit j.2) * response L b j := by
  have h : constBi (terminalUnit j.2) * constBi (terminalUnit j.2)⁻¹ = 1 := by
    rw [←D7.HomRules.map_mul,mul_inv_cancel₀ (unit_positive _).ne',D7.HomRules.map_one]
  have hs : liftT (C (seed j.1)) = gridX * gridZ^j.1 := by
    rw [lift_C]
    change constBi (2*3^j.1) = _
    rw [D7.HomRules.map_mul,D7.HomRules.map_pow]
    rfl
  have hi : liftT (C (terminalUnit j.2)⁻¹) = constBi (terminalUnit j.2)⁻¹ := lift_C _
  have he : C (X^j.2.card) = gridY^j.2.card := D7.HomRules.map_pow C X _
  rw [litTerm,grid_terminal_x,grid_terminal_v,grid_rewrite,response,mark,terminalRatio,
    D7.HomRules.map_mul liftT,D7.HomRules.map_mul liftT,D7.HomRules.map_mul liftT,hs,hi,he]
  linear_combination -(gridX * liftT (amplitude L b) * gridY^j.2.card * gridZ^j.1 *
    liftT (terminalProd (stretchV L) sampleZ j.2))*h

lemma grid_child_product (L : ℕ) (b : Bool) (l : Multiset Tag) :
    (l.map (litTerm gridX (gridV L) gridY gridZ (gridWeight L b))).prod =
      constBi (branchUnit l) * responseProd L b l := by
  rw [funext (grid_child L b),Multiset.prod_map_mul,branchUnit,
    map_multiset_prod,Multiset.map_map,responseProd]
  rfl

def gridLeft (L : ℕ) (s : Side) :=
  terminalProd gridX gridZ (direct s) *
    ((zeroRows s).map (darkTerm gridX (gridV L) gridY gridZ (gridG L) 1 gridX)).prod

def gridRight (L : ℕ) (s : Side) :=
  gridY^effective s * gridZ^Trunk.leaves s * terminalProd (gridV L) gridZ (direct s) *
    ((zeroRows s).map (darkTerm gridX (gridV L) gridY gridZ (gridG L) gridY (gridV L))).prod

lemma grid_open (L : ℕ) (s : Side) :
    leftState gridX (gridV L) gridY gridZ (gridG L) s =
      constBi (branchUnit (positive s)) * gridLeft L s * responseProd L false (positive s) ∧
    rightState gridX (gridV L) gridY gridZ (gridG L) s =
      constBi (branchUnit (positive s)) * gridRight L s * responseProd L true (positive s) := by
  have h₀ := grid_child_product L false (positive s)
  have h₁ := grid_child_product L true (positive s)
  simp only [gridWeight,Bool.false_eq_true,ite_false,ite_true] at h₀ h₁
  rw [leftState,rightState,ordinaryTerm,ordinaryTerm,h₀,h₁,gridLeft,gridRight]
  constructor <;> ring

end D7.State
end

-- Original module D7.StateSupply
/-!
# Outside weights of the single-side response

At T=0 and Y=3 all zero-child and terminal factors are strictly
positive. This verifies the only noncancellation condition used
by the coefficient comparison.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

def supply₀ (L : ℕ) (s t : Side) :=
  (gridLeft L s + gridX*gridRight L s) * gridLeft L t
def supply₁ (L : ℕ) (s t : Side) :=
  gridX * (gridLeft L s + gridV L * gridRight L s) * gridRight L t

def checkpoint : Bi →+* ℚ := (evalRingHom 3).comp (evalRingHom 0)

lemma checkpoint_const (a : ℚ) : checkpoint (constBi a) = a := by
  change eval 3 (eval 0 (C (C a))) = a
  rw [eval_C,eval_C]

lemma checkpoint_x : checkpoint gridX = 2 := checkpoint_const _
lemma checkpoint_z : checkpoint gridZ = 3 := checkpoint_const _
lemma checkpoint_y : checkpoint gridY = 3 := by
  change eval 3 (eval 0 (C X)) = 3
  rw [eval_C,eval_X]

lemma checkpoint_v (L : ℕ) : checkpoint (gridV L) = 2 := by
  change eval 3 (eval 0 (liftT (stretchV L))) = 2
  rw [lift_zero,eval_C,stretchV]
  simp [eval_mul,eval_pow]

lemma checkpoint_g (L : ℕ) : checkpoint (gridG L) = 0 := by
  rw [gridG,D7.HomRules.map_mul,D7.HomRules.map_sub,D7.HomRules.map_mul,D7.HomRules.map_mul,
    D7.HomRules.map_add,D7.HomRules.map_add,D7.HomRules.map_one,checkpoint_x,checkpoint_y,
    checkpoint_z,checkpoint_v]
  ring

lemma terminal_checkpoint {x : Bi} (hx : checkpoint x = 2) (c : Row) :
    checkpoint (terminalProd x gridZ c) = terminalUnit c := by
  simp only [terminalProd,terminalUnit,map_multiset_prod,Multiset.map_map,Function.comp_def,
    D7.HomRules.map_add,D7.HomRules.map_one,D7.HomRules.map_mul,D7.HomRules.map_pow,hx,checkpoint_z]

lemma dark_checkpoint (L : ℕ) {k : Bi} (hk : 0 < checkpoint k) {w : Bi}
    (hw : checkpoint w = 2) (s : Side) :
    0 < checkpoint ((zeroRows s).map (darkTerm gridX (gridV L) gridY gridZ (gridG L) k w)).prod := by
  rw [map_multiset_prod,Multiset.map_map]
  apply rational_prod_pos
  intro c _
  simp only [Function.comp_def,darkTerm,D7.HomRules.map_add,D7.HomRules.map_mul,D7.HomRules.map_pow,
    terminal_checkpoint checkpoint_x,terminal_checkpoint (checkpoint_v L),checkpoint_g,
    hw,checkpoint_y,zero_mul,add_zero]
  have := unit_positive c
  positivity

lemma checkpoint_left (L : ℕ) (s : Side) : 0 < checkpoint (gridLeft L s) := by
  rw [gridLeft,D7.HomRules.map_mul,terminal_checkpoint checkpoint_x]
  exact mul_pos (unit_positive _) (dark_checkpoint _ (by simp) checkpoint_x s)

lemma checkpoint_right (L : ℕ) (s : Side) : 0 < checkpoint (gridRight L s) := by
  rw [gridRight,D7.HomRules.map_mul,D7.HomRules.map_mul,D7.HomRules.map_mul,
    terminal_checkpoint (checkpoint_v L),D7.HomRules.map_pow,D7.HomRules.map_pow,checkpoint_y,checkpoint_z]
  exact mul_pos (mul_pos (by positivity) (unit_positive _))
    (dark_checkpoint _ (by rw [checkpoint_y]; norm_num) (checkpoint_v L) s)

lemma supplies_nonzero (L : ℕ) (s t : Side) :
    eval 0 (supply₀ L s t + supply₁ L s t) ≠ 0 := by
  have h : 0 < checkpoint (supply₀ L s t + supply₁ L s t) := by
    simp only [supply₀,supply₁,D7.HomRules.map_add,D7.HomRules.map_mul,checkpoint_x,checkpoint_v]
    have := checkpoint_left L s
    have := checkpoint_right L s
    have := checkpoint_left L t
    have := checkpoint_right L t
    positivity
  intro e
  change 0 < eval 3 (eval 0 _) at h
  rw [e,eval_zero] at h
  exact (lt_irrefl _ h)

theorem single_formula (L : ℕ) {s t : Side} (h : bothLit s t) (hs : positive s = 0) :
    scaledCore (n:=2) gridX (gridV L) gridY gridZ (gridG L) s t =
    gridY * (constBi (branchUnit (positive t)) *
      mixResponse L (supply₀ L s t) (supply₁ L s t) (positive t)) := by
  obtain ⟨l,r⟩ := grid_open L s
  obtain ⟨a,b⟩ := grid_open L t
  rw [positive_centres _ _ _ _ _ h.1 h.2,twoJoin,l,r,a,b,hs,mixResponse,supply₀,supply₁]
  simp only [branchUnit,responseProd,Multiset.map_zero,Multiset.prod_zero,D7.HomRules.map_one]
  ring

end D7.State
end

-- Original module D7.StateOne
/-!
# Completion when only one centre has positive children

Given the centre labels, the direct lists and the zero rows on
each side, the ordinary cut table recovers the positive children.
The proof needs no ratios of terminal multisets or a separation
criterion for proportional rows.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

structure Fixed (s u : Side) : Prop extends Matched s u where
  directEq : direct s=direct u

variable {s t u w : Side}

lemma Fixed.grid (e : Fixed s u) (L : ℕ) :
    gridLeft L s = gridLeft L u ∧ gridRight L s = gridRight L u := by
  simp only [gridLeft,gridRight,e.directEq,e.head,e.rate,e.dark,and_self]

lemma Fixed.lit_types (a : Fixed s u) (b : Fixed t w) (m : Match s t u w) :
    (positive s + positive t).map childType = (positive u + positive w).map childType := by
  apply m.positive_types
  rw [centres,centres,a.toMatched.centre,b.toMatched.centre]

lemma Fixed.count (a : Fixed s u) : (positive s).card = (positive u).card := by
  have h := a.rate
  rw [effective,effective,a.directEq] at h
  exact Nat.add_left_cancel h

lemma unit_by_total (l : Multiset Tag) : branchUnit l = terminalUnit (l.map Prod.snd).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [branchUnit,terminalUnit,terminalProd]
  | cons j l ih =>
    rw [branchUnit,Multiset.map_cons,Multiset.prod_cons,←branchUnit,ih,
      Multiset.map_cons,Multiset.sum_cons]
    simp [terminalUnit,terminalProd]

lemma Fixed.total (a : Fixed s u) (b : Fixed t w) (m : Match s t u w)
    (hs : positive s=0) : ((positive t).map Prod.snd).sum = ((positive w).map Prod.snd).sum := by
  have h := m.tips
  have hu : positive u=0 := Multiset.card_eq_zero.mp (by rw [←a.count,hs,Multiset.card_zero])
  simp only [terminals,tip_split,hs,hu,a.directEq,a.dark,b.directEq,b.dark,add_right_inj] at h
  exact h

theorem one_positive_recover (m : Match s t u w) (h : bothLit s t)
    (a : Fixed s u) (b : Fixed t w) (hs : positive s = 0) : positive t = positive w := by
  have hu : positive u=0 := Multiset.card_eq_zero.mp (by rw [←a.count,hs,Multiset.card_zero])
  have htypes := a.lit_types b m
  rw [hs,hu,zero_add,zero_add] at htypes
  have hunit : branchUnit (positive t) = branchUnit (positive w) := by
    rw [unit_by_total,unit_by_total,a.total b m hs]
  let L := commonOrder (positive t) (positive w)
  have hall : ∀ j ∈ positive t + positive w, 0 < j.2.card :=
    fun _ hj => (Multiset.mem_add.mp hj).elim positive_size positive_size
  obtain ⟨hl,ht,hw⟩ := order_ok hall
  have e := m.core _ _ _ _ _ (grid_relation L)
  have f (k : ℕ) : supply₀ k s t = supply₀ k u w ∧ supply₁ k s t = supply₁ k u w := by
    simp only [supply₀,supply₁,(a.grid k).1,(a.grid k).2,(b.grid k).1,(b.grid k).2,and_self]
  rw [single_formula L h hs,single_formula L ((recognize m).mp h) hu,
    (f L).1,(f L).2,hunit] at e
  have hn : gridY ≠ 0 := C_ne_zero.mpr X_ne_zero
  have hp : constBi (branchUnit (positive w)) ≠ 0 := by
    rw [unit_by_total]
    exact C_ne_zero.mpr (C_ne_zero.mpr (unit_positive _).ne')
  exact mixture_recover hl ht hw htypes (supplies_nonzero L u w)
    (mul_left_cancel₀ hp (mul_left_cancel₀ hn e))

theorem one_positive_pool (m : Match s t u w) (h : bothLit s t)
    (a : Fixed s u) (b : Fixed t w) (hs : positive s = 0) :
    allChildren s t = allChildren u w := by
  have hu : positive u=0 := Multiset.card_eq_zero.mp (by rw [←a.count,hs,Multiset.card_zero])
  exact combine (by rw [a.dark,b.dark]) (by rw [hs,hu,one_positive_recover m h a b hs])

end D7.State
end

-- Original module D7.StateActive
/-!
# Reading the active centre from the positive packets

A positive child always has row length equal to its effective
degree. A positive centre with positive children has strictly
shorter row. If only one centre has such a row, it is identified
without a choice of ordering for the two trees.
-/

noncomputable section
namespace D7.State
open D7.Trunk

def shorter (p : Tag) := p.2.card < p.1
def activePacket (s : Side) : Multiset Tag :=
  if positive s = 0 then 0 else {(effective s,direct s)}

lemma detect_packet (s : Side) :
    ((packet s).filter fun p => p.2.card < p.1) = activePacket s := by
  have e : (((positive s).map fun j => (j.2.card,j.2)).filter
      fun p => p.2.card < p.1) = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro p hp
    obtain ⟨hm,hh⟩ := Multiset.mem_filter.mp hp
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hm
    exact Nat.lt_irrefl _ hh
  rw [packet,Multiset.filter_cons,e,activePacket]
  by_cases h : positive s = 0
  · simp [effective,h]
  simp [effective,h,Multiset.card_pos.mpr h]

variable {s t u w : Side}

lemma active_packets (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t) :
    activePacket s + activePacket t = activePacket u + activePacket w := by
  have e := congrArg (Multiset.filter fun p : Tag => p.2.card < p.1) (positive_packets m h hs ht)
  simp only [Multiset.filter_add,detect_packet] at e
  exact e

lemma one_direct_pair (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t)
    (a : positive s = 0) (b : positive t ≠ 0) :
    (positive u=0 ∧ positive w≠0 ∧ effective t=effective w ∧ direct t=direct w) ∨
    (positive w=0 ∧ positive u≠0 ∧ effective t=effective u ∧ direct t=direct u) := by
  have e := active_packets m h hs ht
  by_cases c : positive u=0 <;> by_cases d : positive w=0 <;>
    simp [activePacket,a,b,c,d] at e ⊢
  · exact e
  · exact e

lemma one_aligned (m : Match s t u w) (h : bothLit s t)
    (hs : 0 < effective s) (ht : 0 < effective t)
    (a : positive s=0) (b : positive t≠0) (c : positive u=0) :
    direct s = direct u ∧ direct t = direct w ∧ effective t=effective w := by
  have e := (one_direct_pair m h hs ht a b).resolve_right (fun p => p.2.1 c)
  have eq := (regular_lists m h hs ht).1
  rw [directPair,directPair,e.2.2.2] at eq
  exact ⟨Multiset.singleton_inj.mp (add_right_cancel eq),e.2.2.2,e.2.2.1⟩

end D7.State
end

-- Original module D7.StateUnmixed
/-!
# The remaining direct row with one affected centre

When the unaffected side branches its padded row is already known.
For a single positive child, use the two monic records together with
their combined list of roots. Only the centre row contains zero.
-/

noncomputable section
namespace D7.State
open D7.Trunk
open RowRec (N)

structure Unmixed (s t u w : Side) : Prop where
  compare : Match s t u w
  lit : bothLit s t
  fixed : Fixed s u
  quiet : positive s=0
  dark : zeroRows s≠0
  leftFree : zeroRows t=0
  rightFree : zeroRows w=0

variable {s t u w : Side}

lemma empty_children {s : Side} (hs : zeroRows s=0) :
    (positive s).card=(children s).card := by
  rw [zero_child_count,zero_widths,hs,Multiset.card_zero,zero_add]

lemma active_free {s : Side} (hs : Alive s) (hz : zeroRows s=0) : positive s≠0 :=
  Multiset.card_pos.mp (by rw [empty_children hz]; exact Multiset.card_pos.mpr hs)

lemma single_fixed (m : Match s t u w) (h : bothLit s t)
    (a : Matched s u) (b : positive s=0) (ds : zeroRows s ≠ 0)
    (dt : zeroRows t=0) (dw : zeroRows w=0) : Unmixed s t u w := by
  have ht := active_free m.right dt
  have hw := active_free m.right' dw
  have e : direct s = direct u := by
    by_cases hn : effective s = 0
    · rw [(bare_parts hn).1,(bare_parts (a.rate.symm.trans hn)).1]
    have hp : 0 < effective t := Nat.add_pos_right _ (Multiset.card_pos.mpr ht)
    have hu := (one_direct_pair m h (Nat.pos_of_ne_zero hn) hp b ht).resolve_right (fun k => hw k.1)
    exact (one_aligned m h (Nat.pos_of_ne_zero hn) hp b ht hu.1).1
  exact ⟨m,h,⟨a,e⟩,b,ds,dt,dw⟩

lemma Unmixed.silent (h : Unmixed s t u w) : positive u = 0 :=
  Multiset.card_eq_zero.mp (by rw [←h.fixed.count,h.quiet,Multiset.card_zero])

lemma Unmixed.child_counts (h : Unmixed s t u w) :
    (Trunk.children s).card=(Trunk.children u).card ∧
    (Trunk.children t).card=(Trunk.children w).card := by
  have e : (Trunk.children s).card=(Trunk.children u).card := by
    rw [zero_child_count,zero_child_count,zero_widths,zero_widths,h.fixed.dark,h.fixed.count]
  have k := h.compare.count
  simp only [allChildren,childData,Multiset.card_add,Multiset.card_map,e] at k
  exact ⟨e,Nat.add_left_cancel k⟩

lemma Unmixed.branching (h : Unmixed s t u w) (ht : 2 ≤ (children t).card) :
    direct t = direct w := by
  rcases branching_centres h.compare with ⟨_,a⟩|⟨b,a⟩
  · exact a.2 ht
  have hs : 2 ≤ (children s).card := ht.trans_eq (a.1.trans h.child_counts.1.symm)
  exact (a.2 ht).trans (h.fixed.directEq.symm.trans (b.2 hs))

lemma Unmixed.first_rows (h : Unmixed s t u w) : rows s=rows u := by
  rw [rows_split,rows_split,centralRow,centralRow,h.child_counts.1,h.fixed.directEq,h.fixed.dark,
    unpadded,unpadded,h.quiet,h.silent]

lemma Unmixed.second_data (h : Unmixed s t u w) :
    (rows t).map N = (rows w).map N ∧ (rows t).sum = (rows w).sum := by
  have e := monic_rows h.compare
  have a := equal_row_sum h.compare
  rw [Multiset.map_add,Multiset.map_add,h.first_rows] at e
  rw [Multiset.sum_add,Multiset.sum_add,h.first_rows] at a
  exact ⟨add_left_cancel e,add_left_cancel a⟩

lemma paired_card_match {a b c d : Row} (ha : 0 < a.card)
    (hz : 0 ∈ a) (hd : 0 ∉ d) (he : ({N a,N b} : Multiset Uni) = {N c,N d})
    (hs : a+b=c+d) : a=c := by
  have hc : 0 ∈ c := (Multiset.mem_add.mp (hs ▸ Multiset.mem_add.mpr (.inl hz) :
      (0:ℕ) ∈ c+d)).resolve_right hd
  have hm : N a ∈ ({N c,N d}:Multiset Uni) := by rw [←he]; simp
  rcases (show N a=N c ∨ N a=N d by simpa using hm) with h|h
  · exact RowRec.shared_root h hz hc
  have hp : N b=N c := by
    rw [h,show ({N c,N d}:Multiset Uni)={N d,N c} from Multiset.cons_swap _ _ 0] at he
    exact Multiset.singleton_inj.mp ((Multiset.cons_inj_right _).mp he)
  have hd' := congrArg Polynomial.natDegree h
  rw [N_size,N_size] at hd'
  by_cases hn : a.card=b.card
  · have e := RowRec.two_rows ha hn hs he
    have k : a ∈ ({c,d}:Multiset Row) := by rw [←e]; simp
    exact (show a=c ∨ a=d by simpa using k).resolve_right fun e => hd (e ▸ hz)
  obtain ⟨x,hx⟩ := RowRec.N_difference h
  obtain ⟨y,hy⟩ := RowRec.N_difference hp
  have ex : x ≠ 0 := by
    intro e
    rw [e,map_zero] at hx
    exact hd (RowRec.monicRow_injective (sub_eq_zero.mp hx) ▸ hz)
  have ep := congrArg RowRec.monicRow hs
  rw [RowRec.monicRow_add,RowRec.monicRow_add] at ep
  have e : Polynomial.C x * RowRec.monicRow b = Polynomial.C (-y) * RowRec.monicRow d := by
    rw [map_neg]
    linear_combination ep - RowRec.monicRow b * hx - RowRec.monicRow d * hy
  have ey : y ≠ 0 := by
    intro r
    rw [r,neg_zero,map_zero,zero_mul] at e
    exact (mul_ne_zero (Polynomial.C_ne_zero.mpr ex) (RowRec.monicRow_monic b).ne_zero) e
  have k := congrArg Polynomial.natDegree e
  rw [Polynomial.natDegree_C_mul ex,Polynomial.natDegree_C_mul (neg_ne_zero.mpr ey),
    RowRec.monicRow_degree,RowRec.monicRow_degree] at k
  exact (hn (hd'.trans k.symm)).elim

lemma Unmixed.direct (h : Unmixed s t u w) : direct t = direct w := by
  have hp := Multiset.card_pos.mpr h.compare.right
  by_cases hb : 2 ≤ (children t).card
  · exact h.branching hb
  have hc : (children t).card = 1 := by omega
  have hw := h.child_counts.2.symm.trans hc
  obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp hc
  obtain ⟨b,hb⟩ := Multiset.card_eq_one.mp hw
  have he := h.second_data.1
  have hs := h.second_data.2
  rw [rows,rows,ha,hb] at he hs
  simp only [Multiset.map_singleton,Multiset.map_cons,Multiset.sum_cons,
    Multiset.sum_singleton] at he hs
  have hpos : 0 < (centralRow t).card := by rw [centre_card]; exact centre_positive h.compare.right
  have hz : 0 ∈ centralRow t := by simp [centralRow,hc]
  have hd : 0 ∉ row b := fun k => Nat.lt_irrefl _ (row_pos b 0 k)
  have hm := paired_card_match hpos hz hd he hs
  rw [centralRow,centralRow,hc,hw] at hm
  exact add_left_cancel hm

lemma Unmixed.rate (h : Unmixed s t u w) : effective t = effective w := by
  rw [effective,effective,h.direct,empty_children h.leftFree,empty_children h.rightFree,
    h.child_counts.2]

end D7.State
end
