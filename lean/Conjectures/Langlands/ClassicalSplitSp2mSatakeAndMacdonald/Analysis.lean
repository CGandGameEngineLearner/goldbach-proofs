import Conjectures.Langlands.ClassicalSplitSp2mSatakeAndMacdonald.Cartan

/- The signed interpolation identity. We reuse the ordinary interpolation
   argument of GlnSatakeMacdonaldCasselmanShalika and calculate the correction
   for replacing the opposite letter by the short coroot. -/
noncomputable section
open scoped Classical
open Finset Equiv SpLocal SpSpectral
namespace SpNorm
variable {n : ℕ} {t : ℂ} {z : Fin n → ℂ}

def c (t x y : ℂ) := (x - t*y) / (x-y)

theorem prod_ne {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (f : ι → ℂ) :
    ∏ j ∈ univ.erase i, f j = ∏ j, if j = i then 1 else f j := by
  have h : univ.erase i = univ.filter (fun j => j ≠ i) := by ext; simp
  rw [h,prod_filter]; simp only [ne_eq,ite_not]

set_option maxHeartbeats 2400000 in
theorem lagrange (ht : t ≠ 1) (hi : Function.Injective z) (hz : ∀ i, z i ≠ 0) :
    (∑ i, ∏ j ∈ univ.erase i, c t (z i) (z j)) = ∑ i : Fin n, t ^ i.val := by
  let v : Fin (n+1) → ℂ := Fin.cons 0 z
  have hv : Function.Injective v := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [v,hi.eq_iff,hz,Ne.symm (hz _)]
  let p := Lagrange.nodal univ (fun i => t*z i)
  have h := Lagrange.leadingCoeff_eq_sum (s := univ) hv.injOn (P := p)
    (by simp [p, Nat.cast_add])
  have hp : p.leadingCoeff = 1 := Lagrange.nodal_monic
  rw [hp,Fin.sum_univ_succ] at h
  have h0 : p.eval (v 0) / (∏ j ∈ univ.erase 0, (v 0 - v j)) = t ^ n := by
    rw [prod_ne,Fin.prod_univ_succ]
    simp only [p,Lagrange.eval_nodal,v,Fin.cons_zero,Fin.cons_succ,ite_true,one_mul,
      Fin.succ_ne_zero,ite_false,zero_sub,← mul_neg,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    exact mul_div_cancel_right₀ _ (prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (hz i))
  have hs (i : Fin n) : p.eval (v i.succ) / (∏ j ∈ univ.erase i.succ, (v i.succ - v j)) =
      (1-t) * ∏ j ∈ univ.erase i, c t (z i) (z j) := by
    have he : (∏ j ∈ univ.erase i.succ, (v i.succ - v j)) =
        z i * ∏ j ∈ univ.erase i, (z i - z j) := by
      rw [prod_ne,Fin.prod_univ_succ,prod_ne]
      simp [v, (Fin.succ_ne_zero i).symm]
    rw [he,show v i.succ = z i from Fin.cons_succ _ _ _, Lagrange.eval_nodal,
      ← mul_prod_erase _ (fun j => z i - t*z j) (mem_univ i)]
    simp only [c,prod_div_distrib]
    rw [show z i - t*z i = (1-t)*z i by ring, mul_assoc, mul_div_assoc,
      mul_div_mul_left _ _ (hz i)]
  simp only [h0,hs,← mul_sum] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm ht))
  rw [← Fin.sum_univ_eq_sum_range (fun i => t ^ i) n |>.symm]
  have hh := geom_sum_mul_neg t n
  rw [mul_comm (1-t) (∑ i ∈ range n, t^i),hh]
  exact (eq_sub_of_add_eq' h.symm)

theorem lagrange' {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → ℂ}
    (ht : t ≠ 1) (hi : Function.Injective v) (hz : ∀ i, v i ≠ 0) :
    (∑ i, ∏ j ∈ univ.erase i, c t (v i) (v j)) = ∑ i ∈ range (Fintype.card ι), t ^ i := by
  let e := (Fintype.equivFin ι).symm
  rw [← Equiv.sum_comp e,← Fin.sum_univ_eq_sum_range,← lagrange ht (hi.comp e.injective) (fun i => hz _)]
  refine sum_congr rfl fun i _ => ?_
  rw [prod_ne,prod_ne,← Equiv.prod_comp e]
  simp only [Function.comp_apply,Equiv.apply_eq_iff_eq]

abbrev node (z : Z n) (a : Bool × Fin n) : ℂ := (letter z a : ℂ)
def pairP (z : Z n) (t : ℂ) (i : Fin n) (x : ℂ) :=
  (x - t * (z i : ℂ)) * (x - t * (z i : ℂ)⁻¹)
def rowP (z : Z n) (t : ℂ) (s : Finset (Fin n)) (x : ℂ) :=
  ∏ i ∈ s, pairP z t i x

variable {x : Z n}
set_option maxHeartbeats 2400000 in
lemma pair_at (a : Bool × Fin n) :
    pairP x t a.2 (node x a) = (1-t)*(node x a ^ 2 - t) := by
  rcases a with ⟨b,i⟩
  have h := (x i).ne_zero
  cases b <;> simp [pairP,node,letter] <;> field_simp

set_option maxHeartbeats 2400000 in
lemma pair_eq (i : Fin n) (y : ℂ) :
    pairP x t i y = t * pairP x 1 i y + (1-t)*(y^2-t) := by
  unfold pairP
  have h := (x i).ne_zero
  field_simp
  ring

lemma row_insert {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s) (y : ℂ) :
    rowP x t (insert i s) y = pairP x t i y * rowP x t s y := prod_insert hi

lemma row_zero (a : Bool × Fin n) (s : Finset (Fin n)) (ha : a.2 ∈ s) :
    rowP x 1 s (node x a) = 0 := by
  unfold rowP
  rw [← mul_prod_erase _ _ ha,pair_at]
  ring

open Polynomial in
def two (x : Z n) (t : ℂ) (i : Fin n) : ℂ[X] :=
  (X - C (t * (x i : ℂ))) * (X - C (t * (x i : ℂ)⁻¹))

open Polynomial in
lemma row_poly (x : Z n) (t : ℂ) (s : Finset (Fin n)) :
    ∃ P : ℂ[X], P.natDegree ≤ 2 * s.card ∧ ∀ y, P.eval y = rowP x t s y := by
  refine ⟨∏ i ∈ s, two x t i, ?_, fun y => by simp [two,eval_prod,rowP,pairP]⟩
  apply le_trans (natDegree_prod_le _ _)
  have h : 2 * s.card = ∑ _i ∈ s, 2 := by simp [mul_comm]
  rw [h]
  refine sum_le_sum fun i _ => ?_
  unfold two
  exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C,natDegree_X_sub_C])

/- Polynomial divided difference for the involution y ↦ 1/y.  The
    interpolation values are obtained without cancelling y² - t. -/
open Polynomial in
set_option maxHeartbeats 2400000 in
lemma interpolate_pairs (x : Z n) (t : ℂ) (s : Finset (Fin n)) :
    ∃ P : ℂ[X], (P = 0 ∨ P.natDegree + 2 ≤ 2 * s.card) ∧
      (∀ y, rowP x t s y = t^s.card * rowP x 1 s y + (1-t)*(y^2-t)*P.eval y) ∧
      ∀ a : Bool × Fin n, a.2 ∈ s → P.eval (node x a) = rowP x t (s.erase a.2) (node x a) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Or.inl rfl,by simp [rowP],by simp⟩
  | @insert i s hi ih =>
    obtain ⟨P,hP,he,ha⟩ := ih
    obtain ⟨Q,hQ,hq⟩ := row_poly x 1 s
    obtain ⟨R,hR,hr⟩ := row_poly x t {i}
    have hr' (y) : R.eval y = pairP x t i y := by simp [hr,rowP]
    refine ⟨P * R + C (t^s.card) * Q, Or.inr ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hi]
      simp only [card_singleton] at hR
      have h₁ : (P * R).natDegree ≤ 2*s.card := by
        rcases hP with hp|hp
        · simp [hp]
        exact (natDegree_mul_le).trans (by omega)
      have h₂ : (C (t^s.card) * Q).natDegree ≤ 2*s.card :=
        (natDegree_C_mul_le _ _).trans hQ
      have h := natDegree_add_le (P * R) (C (t^s.card) * Q)
      omega
    · intro y
      rw [row_insert hi,row_insert hi,card_insert_of_notMem hi,pow_succ,he y,eval_add,
        eval_mul,eval_mul,eval_C,hr',hq,pair_eq (t := t)]
      ring
    · intro a h
      rw [eval_add,eval_mul,eval_mul,eval_C,hr',hq]
      rcases mem_insert.mp h with h|h
      · subst i
        rw [erase_insert hi,pair_at,he]
        ring
      have ne : a.2 ≠ i := fun e => hi (e ▸ h)
      rw [ha a h,row_zero a s h,erase_insert_of_ne ne.symm,row_insert (fun h => hi (mem_of_mem_erase h))]
      ring

lemma inj_node (hx : goodZ x) : Function.Injective (node x) :=
  fun _ _ h => letters hx (Units.ext h)
lemma ne_one (hx : goodZ x) (a : Bool × Fin n) : node x a ≠ 1 := by
  rcases a with ⟨b,i⟩
  cases b <;> simp [node,letter,(hx.1 i).1]
lemma ne_op (hx : goodZ x) (a : Bool × Fin n) : node x a ≠ (node x a)⁻¹ := by
  rcases a with ⟨b,i⟩
  have h : node x (false,i) ≠ node x (true,i) := (inj_node hx).ne (by simp)
  have he : (x i : ℂ) ≠ (x i : ℂ)⁻¹ := by simpa [node,letter] using h
  cases b <;> simp [node,letter,he,Ne.symm he]

lemma strip (x : Z n) (a : Bool × Fin n) (f : ℂ → ℂ) :
    ∏ d ∈ univ.erase a, f (node x d) =
      f (node x a)⁻¹ * ∏ j ∈ univ.erase a.2, f (x j) * f (x j : ℂ)⁻¹ := by
  rw [prod_ne,Fintype.prod_prod_type_right,← mul_prod_erase _ _ (mem_univ a.2)]
  congr 1
  · rcases a with ⟨b,i⟩
    cases b <;> simp [node,letter]
  refine prod_congr rfl fun j hj => ?_
  have hn := (mem_erase.mp hj).1
  rcases a with ⟨b,i⟩
  simp only at hn
  simp [hn,node,letter,mul_comm]

set_option maxHeartbeats 2400000 in
lemma correction {y : ℂ} (hy : y ≠ 1) (hn : y ≠ 0) (hop : y ≠ y⁻¹) :
    c t y 1 = c t y y⁻¹ + (1-t)/(y-y⁻¹) := by
  unfold c
  have h1 := sub_ne_zero.mpr hy
  have h2 := sub_ne_zero.mpr hop
  rw [← add_div]
  apply (div_eq_div_iff h1 h2).2
  field_simp
  ring

def front (x : Z n) (t : ℂ) (a : Bool × Fin n) :=
  c t (node x a) 1 * ∏ j ∈ univ.erase a.2,
    c t (node x a) (x j) * c t (node x a) (x j : ℂ)⁻¹

lemma expand_front (hx : goodZ x) (a : Bool × Fin n) :
    front x t a =
    (∏ d ∈ univ.erase a, c t (node x a) (node x d)) +
    (1-t) * (rowP x t (univ.erase a.2) (node x a) /
      ∏ d ∈ univ.erase a, (node x a - node x d)) := by
  rw [strip x a (c t (node x a)),strip x a (fun y => node x a - y)]
  unfold front
  rw [correction (ne_one hx a) (Units.ne_zero _) (ne_op hx a),add_mul]
  congr 1
  simp only [c,div_mul_div_comm,prod_div_distrib,rowP,pairP]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

open Polynomial in
set_option maxHeartbeats 2400000 in
lemma residue (hx : goodZ x) (hn : 0 < n) (t : ℂ) :
    (∑ a : Bool × Fin n, rowP x t (univ.erase a.2) (node x a) /
      ∏ d ∈ univ.erase a, (node x a - node x d)) = 0 := by
  obtain ⟨P,hP,_,he⟩ := interpolate_pairs x t univ
  have hd : P.natDegree < (univ : Finset (Bool × Fin n)).card - 1 := by
    simp only [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hP ⊢
    rcases hP with h|h
    · subst P
      simp only [natDegree_zero]
      omega
    omega
  have hlt : P.degree < ↑(univ : Finset (Bool × Fin n)).card :=
    degree_le_natDegree.trans_lt (by exact_mod_cast (show P.natDegree < (univ : Finset (Bool × Fin n)).card by omega))
  have H := Lagrange.coeff_eq_sum (inj_node hx).injOn hlt
  simp only [coeff_eq_zero_of_natDegree_lt hd,he _ (mem_univ _)] at H
  exact H.symm

theorem front_sum (ht : t ≠ 1) (hx : goodZ x) (hn : 0 < n) :
    (∑ a : Bool × Fin n, front x t a) = ∑ i ∈ range (2*n), t ^ i := by
  simp only [expand_front hx,sum_add_distrib,← mul_sum,residue hx hn,mul_zero,add_zero]
  rw [lagrange' ht (inj_node hx) (fun i => (letter x i).ne_zero)]
  simp

end SpNorm
end


/- Computing the Weyl normalizing factor by deleting the first signed letter.
   The same recursion works for the coroot product and for the length weights. -/
noncomputable section
open scoped Classical
open Finset Equiv SpLocal SpSpectral
namespace SpNorm
variable {n : ℕ} {t : ℂ} {x : Z n}
def pair (f : Fin n → Fin n → ℂ) := ∏ i, ∏ j, if i < j then f i j else 1

theorem pair_rec (f : Fin (n+1) → Fin (n+1) → ℂ) :
    pair f = (∏ j : Fin n, f 0 j.succ) * pair (fun i j : Fin n => f i.succ j.succ) := by
  unfold pair
  rw [Fin.prod_univ_succ]
  simp [Fin.prod_univ_succ (n := n),Fin.succ_pos]

theorem erase_succ (i : Fin (n+1)) (f : Fin (n+1) → ℂ) :
    ∏ j : Fin n, f (i.succAbove j) = ∏ j ∈ univ.erase i, f j := by
  have he : (univ : Finset (Fin n)).image i.succAbove = univ.erase i := by
    rw [Fin.image_succAbove_univ];ext; simp
  rw [← he,prod_image i.succAbove_right_injective.injOn]

abbrev Label (n : ℕ) := Bool × Fin n
abbrev lab (w : Weyl n) (i : Fin n) : Label n := (w.1 i,w.2 i)
def cost (f : Label n → ℂ) (g : Label n → Fin n → ℂ) (w : Weyl n) :=
  (∏ i, f (lab w i)) * pair (fun i j => g (lab w i) (w.2 j))
def first (f : Label n → ℂ) (g : Label n → Fin n → ℂ) (a : Label n) :=
  f a * ∏ j ∈ univ.erase a.2, g a j
def skip (i : Fin (n+1)) (a : Label n) : Label (n+1) := (a.1,i.succAbove a.2)

set_option maxHeartbeats 2400000 in
lemma split_cost (f : Label (n+2) → ℂ) (g : Label (n+2) → Fin (n+2) → ℂ) :
    (∑ w, cost f g w) = ∑ a : Label (n+2), first f g a *
      ∑ v, cost (fun b => f (skip a.2 b)) (fun b j => g (skip a.2 b) (a.2.succAbove j)) v := by
  let e : (Label (n+2) × Weyl (n+1)) ≃ Weyl (n+2) :=
    (Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr (Fin.consEquiv fun _ : Fin (n+2) => Bool) Perm.decomposeFin'.symm)
  rw [← e.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  change cost f g (Fin.cons a.1 v.1, Perm.decomposeFin'Symm a.2 v.2) = _
  unfold cost first
  rw [Fin.prod_univ_succ,pair_rec]
  simp only [lab,Fin.cons_zero,Fin.cons_succ,Perm.decomposeFin'Symm_zero,
    Perm.decomposeFin'Symm_succ,skip]
  have hp := Equiv.prod_comp v.2 (fun j => g a (a.2.succAbove j))
  rw [erase_succ] at hp
  rw [hp]
  ring

def signCost (t : ℂ) (a : Label n) : ℂ := if a.1 then t else 1
def cmpCost (t : ℂ) (a : Label n) (j : Fin n) : ℂ :=
  (if j < a.2 then t else 1) * (if a.2 < j then signCost t a ^ 2 else 1)

def length (w : Weyl n) : ℕ :=
  (univ.filter (fun i => w.1 i = true)).card +
  (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨
    (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = false)))).card +
  (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨
    (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = true)))).card

set_option maxHeartbeats 2400000 in
lemma len_cost (t : ℂ) (w : Weyl n) :
    t ^ length w = cost (signCost t) (cmpCost t) w := by
  rw [length,pow_add,pow_add,mul_assoc]
  simp only [← prod_const,prod_filter,Fintype.prod_prod_type]
  unfold cost pair
  apply congrArg₂ (· * ·)
  · rfl
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rcases lt_or_gt_of_ne (w.2.injective.ne h.ne) with h'|h'
    · cases hb : w.1 i <;> simp [h,h',not_lt.mpr h'.le,cmpCost,signCost,hb,sq]
    cases hb : w.1 j <;> simp [h,h',not_lt.mpr h'.le,cmpCost]
  simp [h]

set_option maxHeartbeats 2400000 in
lemma leading_len (t : ℂ) (a : Label n) :
    first (signCost t) (cmpCost t) a =
      if a.1 then t ^ (n + (n - 1 - a.2.val)) else t ^ a.2.val := by
  have h1 : (∏ j ∈ univ.erase a.2, if j < a.2 then t else 1) = t ^ a.2.val := by
    rw [prod_erase _ (by simp), ← prod_filter, show univ.filter (fun j => j < a.2) = Iio a.2 by ext;simp,
      prod_const,Fin.card_Iio]
  have h2 : (∏ j ∈ univ.erase a.2, if a.2 < j then signCost t a ^ 2 else 1) =
      (signCost t a ^ 2) ^ (n - 1 - a.2.val) := by
    rw [prod_erase _ (by simp), ← prod_filter, show univ.filter (fun j => a.2 < j) = Ioi a.2 by ext;simp,
      prod_const,Fin.card_Ioi]
  unfold first cmpCost
  rw [prod_mul_distrib,h1,h2]
  cases hb : a.1
  · simp [signCost,hb]
  simp only [signCost,hb,ite_true]
  rw [← pow_mul,← pow_add,← pow_succ']
  congr 1
  omega

lemma len_sum (t : ℂ) (n : ℕ) :
    (∑ a : Label n, first (signCost t) (cmpCost t) a) = ∑ i ∈ range (2*n), t ^ i := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,two_mul,sum_range_add,add_comm]
  simp only [leading_len,ite_true,Bool.false_eq_true,ite_false]
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin n => t ^ (n + i.val))]
  refine sum_congr rfl fun i _ => ?_
  change t ^ (n + (n - 1 - i.val)) = t ^ (n + (n - (i.val+1)))
  congr 1
  omega

def P (t : ℂ) (n : ℕ) := ∑ w : Weyl n, t ^ length w

lemma P_step (t : ℂ) (n : ℕ) :
    P t (n+2) = (∑ i ∈ range (2*(n+2)), t ^ i) * P t (n+1) := by
  simp only [P,len_cost]
  rw [split_cost,← len_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [cmpCost,signCost,skip,Fin.succAbove_lt_succAbove_iff]
  rfl

def cf (t : ℂ) (x : Z n) :=
  (∏ i, c t (x i) 1) *
    pair (fun i j => c t (x i) (x j) * c t (x i) (x j : ℂ)⁻¹)

def singleF (t : ℂ) (x : Z n) (a : Label n) := c t (node x a) 1
def pairF (t : ℂ) (x : Z n) (a : Label n) (j : Fin n) :=
  c t (node x a) (x j) * c t (node x a) (x j : ℂ)⁻¹

lemma cf_cost (t : ℂ) (x : Z n) (w : Weyl n) :
    cf t (zact w x) = cost (singleF t x) (pairF t x) w := by
  unfold cf cost
  apply congrArg₂ (· * ·)
  · rfl
  unfold pair
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  apply if_congr Iff.rfl _ rfl
  change _ = c t (zact w x i) (x (w.2 j)) * c t (zact w x i) (x (w.2 j) : ℂ)⁻¹
  cases h : w.1 j <;> simp [zact,h,mul_comm]

lemma remove_good {x : Z (n+1)} (hx : goodZ x) (i : Fin (n+1)) :
    goodZ (x ∘ i.succAbove) :=
  ⟨fun _ => hx.1 _, fun _ _ h => hx.2 _ _ ((Fin.strictMono_succAbove i).injective.ne h)⟩

set_option maxHeartbeats 2400000 in
theorem normalize (ht : t ≠ 1) (hx : goodZ x) :
    (∑ w : Weyl n, cf t (zact w x)) = P t n := by
  induction n with
  | zero => simp [P,cf,pair,length,Weyl]
  | succ n ih =>
    cases n with
    | zero =>
      have h : ∀ i j : Fin 1, ¬i < j := fun i j => not_lt.mpr (le_of_eq (Subsingleton.elim j i))
      have he : (∑ w : Weyl 1, cf t (zact w x)) = ∑ a : Label 1, front x t a := by
        rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
        let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
        rw [← e.sum_comp (fun b => ∑ i, front x t (b,i))]
        refine sum_congr rfl fun b _ => ?_
        simp [cf,pair,h,front,Finset.univ_unique]
        rfl
      rw [he,front_sum ht hx (by decide),← len_sum]
      unfold P
      simp only [len_cost]
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
      let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
      rw [← e.sum_comp (fun b => ∑ i, first (signCost t) (cmpCost t) (b,i))]
      refine sum_congr rfl fun b _ => ?_
      simp [cost,pair,h,first,Finset.univ_unique]
      rfl
    | succ n =>
      simp only [cf_cost]
      rw [split_cost,P_step,← front_sum ht hx (by omega),sum_mul]
      refine sum_congr rfl fun a _ => ?_
      have hh := ih (remove_good hx a.2)
      simp only [cf_cost] at hh
      exact congrArg (front x t a * ·) hh

set_option maxHeartbeats 2400000 in
lemma cf_form (t : ℂ) (x : Z n) :
    cf t x = ∏ i : Fin n,
      ((1 - t * (x i : ℂ)⁻¹) / (1 - (x i : ℂ)⁻¹)) *
      ∏ j ∈ univ.filter (fun j => i < j),
        ((1 - t * (x j : ℂ) * (x i : ℂ)⁻¹) / (1 - (x j : ℂ) * (x i : ℂ)⁻¹)) *
        ((1 - t * (x i : ℂ)⁻¹ * (x j : ℂ)⁻¹) / (1 - (x i : ℂ)⁻¹ * (x j : ℂ)⁻¹)) := by
  have he (i : Fin n) (y : ℂ) : c t (x i) y =
      (1 - t * y * (x i : ℂ)⁻¹) / (1 - y * (x i : ℂ)⁻¹) := by
    have hh := (x i).ne_zero
    conv_rhs => rw [← mul_div_mul_right _ _ hh]
    unfold c
    simp [sub_mul,mul_assoc,hh]
  unfold cf pair
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  apply congrArg₂ (· * ·)
  · simp [he]
  rw [prod_filter]
  refine prod_congr rfl fun j _ => ?_
  simp only [he]
  split <;> ring

theorem normalize_form (ht : t ≠ 1) (hx : goodZ x) :
    (∑ w : Weyl n, cf t (zact w x)) = ∑ w : Weyl n, t^length w := normalize ht hx

end SpNorm
end


/- Averaging functions on a finite orbit.  All subgroups below can be
   images of infinite compact groups in the permutation group of the orbit. -/
noncomputable section
open scoped Classical
open Finset Equiv
namespace SpMean
variable {α β : Type} [Fintype α] [Fintype β]

def mean (f : α → ℂ) := (∑ i, f i) / Fintype.card α
lemma mean_const [Nonempty α] (c : ℂ) : mean (fun _ : α => c) = c := by
  have h : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := α)).ne'
  simp only [mean,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ h
lemma mean_perm (e : Perm α) (f : α → ℂ) : mean (fun i => f (e i)) = mean f :=
  congrArg (· / (Fintype.card α : ℂ)) (Equiv.sum_comp e f)
lemma mean_swap (f : α → β → ℂ) :
    mean (fun i => mean (f i)) = mean (fun j => mean (fun i => f i j)) := by
  simp only [mean,← sum_div]
  rw [sum_comm,div_right_comm]
lemma mean_add (f g : α → ℂ) : mean (fun i => f i + g i) = mean f + mean g := by
  rw [mean,mean,mean,sum_add_distrib,add_div]
lemma mean_mul (c : ℂ) (f : α → ℂ) : mean (fun i => c * f i) = c * mean f := by
  rw [mean,mean,← mul_sum,mul_div_assoc]
lemma mean_sum (f : β → α → ℂ) :
    mean (fun i => ∑ j, f j i) = ∑ j, mean (f j) := by
  simp only [mean,← sum_div]
  rw [sum_comm]

variable (R D : Subgroup (Perm α))
def av (f : α → ℂ) (x : α) := mean fun r : R => f (r.val x)

lemma inv (f : α → ℂ) (x : α) {r : Perm α} (hr : r ∈ R) :
    av R f (r x) = av R f x := mean_perm (Equiv.mulRight (⟨r,hr⟩ : R)) (fun u : R => f (u.val x))

lemma mean_av (f : α → ℂ) : mean (av R f) = mean f := by
  unfold av
  rw [mean_swap (fun i (r : R) => f (r.val i))]
  simp only [mean_perm,mean_const]

lemma av_absorb (hD : D ≤ R) (f : α → ℂ) (x : α) :
    av R (av D f) x = av R f x := by
  unfold av
  rw [mean_swap (fun (r : R) (d : D) => f (d.val (r.val x)))]
  have h (d : D) : mean (fun r : R => f (d.val (r.val x))) = av R f x :=
    mean_perm (Equiv.mulLeft (⟨d.val,hD d.property⟩ : R)) (fun u : R => f (u.val x))
  rw [show (fun d : D => mean fun r : R => f (d.val (r.val x))) = fun _ => av R f x from funext h,
    mean_const]
  rfl

lemma av_fixed {f : α → ℂ} (x : α) (h : ∀ r ∈ R, f (r x) = f x) : av R f x = f x := by
  unfold av
  rw [show (fun r : R => f (r.val x)) = fun _ => f x from funext fun r => h r r.property,
    mean_const]

/-- Move a normalizing permutation across the average. A single inclusion
    suffices because the group of permutations is finite. -/
lemma normal (s : Perm α) (hs : ∀ d ∈ D, s⁻¹ * d * s ∈ D) (f : α → ℂ) (x : α) :
    av D f (s x) = av D (fun y => f (s y)) x := by
  let e : D → D := fun d => ⟨_,hs _ d.property⟩
  have he : Function.Injective e := by
    intro a b h
    exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val h :
      s⁻¹ * a.val * s = s⁻¹ * b.val * s)))
  let E := Equiv.ofBijective e (Finite.injective_iff_bijective.mp he)
  unfold av
  rw [← mean_perm E (fun d : D => f (s (d.val x)))]
  apply congrArg mean
  funext d
  change f (d.val (s x)) = f (s ((s⁻¹ * d.val * s) x))
  simp

lemma av_normal (s : Perm α) (hs : ∀ d ∈ D, s⁻¹ * d * s ∈ D) (f : α → ℂ)
    (hf : ∀ y, f (s y) = f y) (x : α) : av D f (s x) = av D f x := by
  rw [normal D s hs f x,show (fun y => f (s y)) = f from funext hf]

lemma av_linear (f g : α → ℂ) (a b : ℂ) (x : α) :
    av R (fun y => a * f y + b * g y) x = a * av R f x + b * av R g x := by
  simp only [av,mean_add,mean_mul]

/-- The quotient of R by D has representatives preserving the rank-one average.
    Consequently every symmetry of that average normalizing D survives. -/
theorem lift_symmetry (s : Perm α) (hD : D ≤ R) (hs : ∀ d ∈ D, s⁻¹ * d * s ∈ D)
    (f A : α → ℂ) (ha : av R A = av R f) (hf : ∀ y, A (s y) = A y)
    (rep : ∀ r ∈ R, ∃ d ∈ D, ∃ u : Perm α, r = d * u ∧
      (∀ v ∈ D, u⁻¹ * v * u ∈ D) ∧ ∀ y, A (u y) = A y) (x : α) :
    av R f (s x) = av R f x := by
  have e : av D A = av R A := by
    funext y
    rw [← av_absorb R D hD A y]
    symm
    apply av_fixed
    intro r hr
    obtain ⟨d,hd,u,rfl,hu,hu'⟩ := rep r hr
    rw [Perm.mul_apply,inv D _ _ hd,av_normal D u hu A hu']
  rw [← ha,← e,av_normal D s hs A hf]

end SpMean
end

noncomputable section
open scoped Classical
open Equiv
namespace SpMean
variable {α : Type} [Fintype α]

/-- A rank-one pair. The two averages are over the whole integer ring
    and over its maximal ideal, both with the first ring of mass one. -/
structure TwoRows (s : Perm α) (F G : α → ℂ) (a b t : ℂ) where
  level : α → ℤ
  reverse : ∀ x, level (s x) = -level x
  squareF : ∀ x, F (s (s x)) = F x
  squareG : ∀ x, G (s (s x)) = G x
  mirror : a + b = 1 + t
  wallF : ∀ x, level x = 0 → F (s x) = F x
  wallG : ∀ x, level x = 0 → G (s x) = G x
  B : α → ℂ
  C : α → ℂ
  U : α → ℂ
  V : α → ℂ
  Bval : ∀ x, B x = if level x ≤ 0 then a * G x + (1-a)*F x else F (s x)
  Cval : ∀ x, C x = if level x ≤ 0 then b * F x + (1-b)*G x else G (s x)
  Uval : ∀ x, U x = if level x < 0 then a * G x + (t-a)*F x else t*F (s x)
  Vval : ∀ x, V x = if level x < 0 then b * F x + (t-b)*G x else t*G (s x)
  Bmean : mean B = mean F
  Cmean : mean C = mean G
  Umean : mean U = t * mean F
  Vmean : mean V = t * mean G

namespace TwoRows
variable {s : Perm α} {F G : α → ℂ} {a b t : ℂ} (P : TwoRows s F G a b t)
include P
lemma compare (x : α) : P.B x + P.U (s x) = P.C x + P.V (s x) := by
  have e : b = 1+t-a := by rw [← P.mirror, add_sub_cancel_left]
  rw [P.Bval,P.Cval,P.Uval,P.Vval,P.reverse,P.squareF,P.squareG]
  simp only [e]
  by_cases h : P.level x ≤ 0
  · rw [ite_eq_left h, ite_eq_left h,ite_eq_right (show ¬ -P.level x < 0 by omega),ite_eq_right (show ¬ -P.level x < 0 by omega)]
    ring
  rw [ite_eq_right h,ite_eq_right h,ite_eq_left (show -P.level x < 0 by omega),ite_eq_left (show -P.level x < 0 by omega)]
  ring

lemma same_mean (ht : 1+t ≠ 0) : mean F = mean G := by
  have h := congrArg mean (funext P.compare)
  rw [mean_add,mean_add,mean_perm,mean_perm,P.Bmean,P.Cmean,P.Umean,P.Vmean] at h
  apply mul_left_cancel₀ ht
  simpa only [add_mul,one_mul] using h

lemma paired (x : α) :
    b * P.B (s (s x)) + a * P.C (s (s x)) = b * P.B (s x) + a * P.C (s x) := by
  simp only [P.Bval,P.Cval,P.reverse,P.squareF,P.squareG,neg_neg]
  rcases lt_trichotomy (P.level x) 0 with h|h|h
  · rw [ite_eq_left h.le,ite_eq_left h.le,ite_eq_right (show ¬ -P.level x ≤ 0 by omega),
      ite_eq_right (show ¬ -P.level x ≤ 0 by omega)]
    ring
  · have eF : F (s x) = F x := by
      exact P.wallF x h
    have eG : G (s x) = G x := by
      exact P.wallG x h
    simp [h,eF,eG]
  rw [ite_eq_right (not_le.mpr h),ite_eq_right (not_le.mpr h),ite_eq_left (show -P.level x ≤ 0 by omega),
    ite_eq_left (show -P.level x ≤ 0 by omega)]
  ring
end TwoRows
end SpMean
end


/- Simple reflections, with the factors in the order used by the frozen
   coroot product. The pair-swap calculation is from our GL proof. -/
noncomputable section
open scoped Classical
open Finset Equiv SpLocal SpSpectral SpNorm
namespace SpRef
variable {n : ℕ} {t : ℂ} {x : Z n}

variable {i j : Fin n}
set_option maxHeartbeats 2400000 in
theorem swap_lt (h : i.val + 1 = j.val) {a b : Fin n} (h₁ : (a,b) ≠ (i,j))
    (h₂ : (a,b) ≠ (j,i)) : swap i j a < swap i j b ↔ a < b := by
  have l : a = i → b ≠ j := fun ha hb => h₁ (by rw [ha,hb])
  have r : a = j → b ≠ i := fun ha hb => h₂ (by rw [ha,hb])
  rw [swap_apply_def,swap_apply_def]
  split_ifs <;> omega

set_option maxHeartbeats 2400000 in
theorem pair_swap (h : i.val + 1 = j.val) (f : Fin n → Fin n → ℂ) :
    ∃ d : ℂ, pair f = f i j * d ∧
      pair (fun a b => f (swap i j a) (swap i j b)) = f j i * d := by
  let s := swap i j
  let A (p : Fin n × Fin n) := if p.1 < p.2 then f p.1 p.2 else 1
  let B (p : Fin n × Fin n) := if s p.1 < s p.2 then f p.1 p.2 else 1
  have H : pair (fun a b => f (s a) (s b)) = ∏ p, B p := by
    rw [← Equiv.prod_comp (Equiv.prodCongr s s) B, Fintype.prod_prod_type]
    simp [pair,B,s]
  have hi : i < j := by omega
  have hn : (j,i) ≠ (i,j) := by simp [hi.ne,hi.ne']
  let T := (univ.erase (i,j)).erase (j,i)
  have g (C : Fin n × Fin n → ℂ) : (∏ p, C p) = C (i,j) * (C (j,i) * ∏ p ∈ T, C p) := by
    rw [← mul_prod_erase univ C (mem_univ (i,j)),
      ← mul_prod_erase (univ.erase (i,j)) C (mem_erase.mpr ⟨hn,mem_univ _⟩)]
  have he : (∏ p ∈ T, B p) = ∏ p ∈ T, A p := by
    apply prod_congr rfl
    rintro ⟨a,b⟩ hp
    obtain ⟨h₂,hp⟩ := mem_erase.mp hp
    exact if_congr (swap_lt h (mem_erase.mp hp).1 h₂) rfl rfl
  refine ⟨∏ p ∈ T, A p,?_,?_⟩
  · have e : pair f = ∏ p, A p := (Fintype.prod_prod_type A).symm
    rw [e,g]
    simp [A,hi,not_lt.mpr hi.le]
  · rw [H,g,he]
    simp [B,s,hi,not_lt.mpr hi.le]

inductive Step (n : ℕ) where
  | adj (i j : Fin n) (h : i.val+1 = j.val)
  | last (i : Fin n) (h : i.val+1 = n)

def flip (i : Fin n) : Weyl n := (fun a => decide (a = i),1)
def refl : Step n → Weyl n
  | .adj i j _ => (fun _ => false,swap i j)
  | .last i _ => flip i

lemma act_adj (h : i.val+1 = j.val) (x : Z n) :
    zact (refl (.adj i j h)) x = x ∘ swap i j := by funext r; simp [refl,zact]
lemma act_flip (i : Fin n) (x : Z n) (r : Fin n) :
    zact (flip i) x r = if r = i then (x r)⁻¹ else x r := by simp [flip,zact]

def ratio : Step n → Z n → ℂ
  | .adj i j _, x => (x i : ℂ) / (x j : ℂ)
  | .last i _, x => (x i : ℂ)

def fac (t a : ℂ) : ℂ := (1 - t*a) / (1-a)

lemma twice (s : Step n) (x : Z n) :
    zact (refl s) (zact (refl s) x) = x := by
  cases s with
  | adj i j h => rw [act_adj,act_adj];funext a;simp
  | last i h =>
    funext a
    simp only [refl,act_flip]
    split <;> simp

lemma ratio_ne (s : Step n) (hx : goodZ x) : ratio s x ≠ 1 := by
  cases s with
  | adj i j h => exact fun e => (hx.2 i j (by omega)).1 ((div_eq_one_iff_eq (x j).ne_zero).mp e)
  | last i h => exact (hx.1 i).1

lemma ratio_nz (s : Step n) (x : Z n) : ratio s x ≠ 0 := by
  cases s with
  | adj i j h => exact div_ne_zero (x i).ne_zero (x j).ne_zero
  | last i h => exact (x i).ne_zero

lemma ratio_mirror (s : Step n) (x : Z n) :
    ratio s (zact (refl s) x) = (ratio s x)⁻¹ := by
  cases s with
  | adj i j h => simp [act_adj,ratio,inv_div]
  | last i h => simp [refl,act_flip,ratio]

set_option maxHeartbeats 2400000 in
lemma mirror (s : Step n) (t : ℂ) (hx : goodZ x) :
    fac t (ratio s x) + fac t (ratio s x)⁻¹ = 1+t := by
  have h := ratio_ne s hx
  have hn := ratio_nz s x
  have hu := sub_ne_zero.mpr (Ne.symm h)
  have hv : 1 - (ratio s x)⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using h))
  unfold fac
  field_simp
  ring

lemma c_fac (t : ℂ) (a b : ℂˣ) : c t a b = fac t ((b : ℂ)/(a : ℂ)) := by
  have ha := a.ne_zero
  unfold c fac
  conv_rhs => rw [← mul_div_mul_right _ _ ha]
  simp [sub_mul,mul_assoc,ha]

lemma c_dual (t : ℂ) (a b : ℂˣ) : c t a (b : ℂ)⁻¹ = c t b (a : ℂ)⁻¹ := by
  have e := c_fac t a b⁻¹
  have d := c_fac t b a⁻¹
  rw [show ((b⁻¹ : ℂˣ) : ℂ) = (b : ℂ)⁻¹ by simp] at e
  rw [show ((a⁻¹ : ℂˣ) : ℂ) = (a : ℂ)⁻¹ by simp] at d
  rw [e,d,div_eq_mul_inv,div_eq_mul_inv,mul_comm (b : ℂ)⁻¹]

set_option maxHeartbeats 2400000 in
lemma factor (s : Step n) (t : ℂ) (x : Z n) :
    ∃ d : ℂ, cf t x = fac t (ratio s x)⁻¹ * d ∧ cf t (zact (refl s) x) = fac t (ratio s x) * d := by
  cases s with
  | adj i j h =>
    obtain ⟨d,he,he'⟩ := pair_swap h
      (fun a b => c t (x a) (x b) * c t (x a) (x b : ℂ)⁻¹)
    rw [act_adj]
    refine ⟨(∏ a, c t (x a) 1) * c t (x i) (x j : ℂ)⁻¹ * d,?_,?_⟩
    · rw [cf,he,ratio,inv_div,c_fac t (x i) (x j)]
      ring
    · simp only [cf,Function.comp_apply,ratio]
      rw [Equiv.prod_comp (swap i j) (fun a => c t (x a) 1),he',
        c_fac t (x j) (x i), c_dual t (x j) (x i)]
      ring
  | last i h =>
    let y := zact (flip i) x
    have hp : pair (fun a b => c t (y a) (y b) * c t (y a) (y b : ℂ)⁻¹) =
        pair (fun a b => c t (x a) (x b) * c t (x a) (x b : ℂ)⁻¹) := by
      unfold pair
      refine prod_congr rfl fun a _ => prod_congr rfl fun b _ => ?_
      by_cases hab : a < b
      · have ha : a ≠ i := by omega
        by_cases hb : b = i <;> simp [y,act_flip,hab,ha,hb,mul_comm]
      simp [hab]
    have ho : (∏ a ∈ univ.erase i, c t (y a) 1) = ∏ a ∈ univ.erase i, c t (x a) 1 :=
      prod_congr rfl fun a ha => by simp [y,act_flip,(mem_erase.mp ha).1]
    have one (a : ℂˣ) : c t a 1 = fac t (a : ℂ)⁻¹ := by simpa using c_fac t a 1
    refine ⟨(∏ a ∈ univ.erase i, c t (x a) 1) *
      pair (fun a b => c t (x a) (x b) * c t (x a) (x b : ℂ)⁻¹),?_,?_⟩
    · rw [cf,← mul_prod_erase _ _ (mem_univ i),ratio,one,mul_assoc]
    · change cf t y = fac t (x i) * _
      rw [cf,hp,← mul_prod_erase _ _ (mem_univ i),ho,one,mul_assoc]
      simp [y,act_flip]

lemma swap_path (M : Submonoid (Perm (Fin n)))
    (h : ∀ i j : Fin n, i.val+1 = j.val → swap i j ∈ M)
    (a b : Fin n) (hl : a ≤ b) : swap a b ∈ M := by
  by_cases hab : a = b
  · rw [hab,swap_self];exact M.one_mem
  let d : Fin n := ⟨b.val - 1,by omega⟩
  have hd : d.val + 1 = b.val := by unfold d;dsimp;omega
  exact SubmonoidClass.swap_mem_trans M (swap_path M h a d (by omega)) (h d b hd)
termination_by b.val
decreasing_by omega

set_option maxHeartbeats 2400000 in
lemma permuted (H : Z n → ℂ)
    (ha : ∀ s : Step n, ∀ z, goodZ z → H (zact (refl s) z) = H z)
    (p : Perm (Fin n)) (x : Z n) (hx : goodZ x) : H (x ∘ p) = H x := by
  let M : Submonoid (Perm (Fin n)) := {
    carrier := {v | ∀ z, goodZ z → H (z ∘ v) = H z}
    one_mem' := fun _ _ => rfl
    mul_mem' := by
      intro a b h g z hz
      have h' : goodZ (z ∘ a) :=
        ⟨fun i => hz.1 _,fun i j hij => hz.2 _ _ (a.injective.ne hij)⟩
      exact (g (z ∘ a) h').trans (h z hz) }
  have hh (i j : Fin n) (h : i.val+1 = j.val) : swap i j ∈ M := by
    intro z hz
    rw [← act_adj h]
    exact ha _ z hz
  have Hh (i j : Fin n) : swap i j ∈ M := by
    rcases le_total i j with h|h
    · exact swap_path M hh i j h
    rw [swap_comm]
    exact swap_path M hh j i h
  have hp : p ∈ M := p.swap_induction_on M.one_mem (fun u i j _ hu => M.mul_mem (Hh i j) hu)
  exact hp x hx

lemma any_flip (H : Z n → ℂ)
    (ha : ∀ s : Step n, ∀ z, goodZ z → H (zact (refl s) z) = H z)
    (x : Z n) (hx : goodZ x) (i : Fin n) : H (zact (flip i) x) = H x := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  let l : Fin n := ⟨n-1,by omega⟩
  let p := swap i l
  have hp : goodZ (x ∘ p) :=
      ⟨fun j => hx.1 _,fun r s h => hx.2 _ _ (p.injective.ne h)⟩
  have he : zact (flip i) x ∘ p = zact (flip l) (x ∘ p) := by
    funext j
    simp [act_flip,p,swap_apply_eq_iff]
  rw [← permuted H ha p _ (preserve hx (flip i)),he]
  exact (ha (.last l (by unfold l;dsimp;omega)) _ hp).trans (permuted H ha p x hx)

set_option maxHeartbeats 2400000 in
lemma invariant (H : Z n → ℂ)
    (ha : ∀ s : Step n, ∀ z, goodZ z → H (zact (refl s) z) = H z)
    (x : Z n) (hx : goodZ x) (w : Weyl n) : H (zact w x) = H x := by
  let e (s : Finset (Fin n)) : Weyl n := (fun i => decide (i ∈ s),w.2)
  have he (s : Finset (Fin n)) : H (zact (e s) x) = H x := by
    induction s using Finset.induction_on with
    | empty =>
      have h : zact (e ∅) x = x ∘ w.2 := by funext i;simp [e,zact]
      rw [h,permuted H ha _ _ hx]
    | @insert i s hi ih =>
      have h : zact (e (insert i s)) x = zact (flip i) (zact (e s) x) := by
        funext j
        rw [act_flip]
        by_cases hj : j = i
        · subst j; simp [e,zact,hi]
        simp [e,zact,hj]
      rw [h,any_flip H ha _ (preserve hx _) _,ih]
  have hw : e (univ.filter (fun i => w.1 i = true)) = w := by
    refine Prod.ext ?_ rfl
    funext i
    simp [e]
  have hh := he (univ.filter (fun i => w.1 i = true))
  rwa [hw] at hh

end SpRef
end


/- Finite orbit version of the lower unipotent averaging argument. -/
noncomputable section
open scoped Classical
open Finset Equiv SpLocal SpSpectral SpNorm SpRef SpMean
namespace SpSolve
variable {α : Type} [Fintype α] {n : ℕ} {t : ℂ} {μ : Wt n} {δ₀ : ℂ}
variable {F : Z n → α → ℂ}
structure Wall (R : Subgroup (Perm α)) (u : Perm α) (f g : α → ℂ) (a b t : ℂ)
    extends TwoRows u f g a b t where
  D : Subgroup (Perm α)
  sub : D ≤ R
  stable : ∀ d ∈ D, u⁻¹ * d * u ∈ D
  fav : av R (fun y => B (u y)) = av R f
  gav : av R (fun y => C (u y)) = av R g
  rep : ∀ r ∈ R, ∃ d ∈ D, ∃ v : Perm α, r = d * v ∧
    (∀ l ∈ D, v⁻¹ * l * v ∈ D) ∧ ∀ y, B (u (v y)) = B (u y) ∧ C (u (v y)) = C (u y)

theorem Wall.balance {R : Subgroup (Perm α)} {u : Perm α} {f g : α → ℂ} {a b : ℂ}
    (W : Wall R u f g a b t) (x : α) :
    b * av R f (u x) + a * av R g (u x) = b * av R f x + a * av R g x := by
  let H := fun y => b * W.B (u y) + a * W.C (u y)
  have e : av R H = av R (fun y => b * f y + a * g y) := by
    funext y
    unfold H
    rw [av_linear R (fun z => W.B (u z)) (fun z => W.C (u z)),W.fav,W.gav,av_linear]
  rw [← av_linear,← av_linear]
  refine lift_symmetry R W.D u W.sub W.stable _ H e W.toTwoRows.paired ?_ x
  intro r hr
  obtain ⟨d,hd,v,hv,hv',hy⟩ := W.rep r hr
  refine ⟨d,hd,v,hv,hv',fun y => ?_⟩
  unfold H
  rw [(hy y).1,(hy y).2]

structure Orbit (F : Z n → α → ℂ) (t δ₀ : ℂ) (μ : Wt n) where
  R : Subgroup (Perm α)
  point : α
  move : Step n → Perm α
  base : ∀ r ∈ R, ∀ z, F z (r point) = δ₀ * mon z μ
  connected : ∀ h : α → ℂ, (∀ r ∈ R, ∀ y, h (r y) = h y) →
    (∀ s y, h (move s y) = h y) → ∀ y, h y = h point
  wall : ∀ s z, goodZ z →
    Nonempty (Wall R (move s) (F z) (F (zact (refl s) z))
      (fac t (ratio s z)) (fac t (ratio s z)⁻¹) t)

namespace Orbit
variable (O : Orbit F t δ₀ μ)

include O
theorem spectral (h₁ : 1+t ≠ 0) {z : Z n} (hz : goodZ z) (w : Weyl n) :
    mean (F (zact w z)) = mean (F z) := by
  refine invariant (fun v => mean (F v)) ?_ z hz w
  intro s v hv
  obtain ⟨W⟩ := O.wall s v hv
  exact (W.toTwoRows.same_mean h₁).symm

def mix (z : Z n) (y : α) :=
  ∑ w : Weyl n, cf t (zact w z) * av O.R (F (zact w z)) y

set_option maxHeartbeats 2400000 in
theorem simple (s : Step n) {z : Z n} (hz : goodZ z) (y : α) :
    O.mix z (O.move s y) = O.mix z y := by
  let u := refl s
  let H (x : α) (v : Z n) := cf t v * av O.R (F v) x
  have h (x : α) : 2 * O.mix z x = ∑ w : Weyl n,
      (H x (zact w z) + H x (zact u (zact w z))) := by
    have hi : Function.Involutive (fun w : Weyl n => chain u w) := by
      intro w
      apply regular hz
      change zact (chain u (chain u w)) z = zact w z
      rw [← chain_apply,← chain_apply]
      exact SpRef.twice s _
    rw [two_mul,sum_add_distrib]
    apply congrArg (O.mix z x + ·)
    simp only [chain_apply]
    exact (Equiv.sum_comp (Equiv.ofBijective _ hi.bijective) (fun w => H x (zact w z))).symm
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  rw [h,h]
  refine sum_congr rfl fun w _ => ?_
  obtain ⟨W⟩ := O.wall s _ (preserve hz w)
  obtain ⟨d,hf,hg⟩ := factor s t (zact w z)
  unfold H u
  rw [hf,hg]
  linear_combination d * W.balance y

set_option maxHeartbeats 2400000 in
theorem formula (ht : t ≠ 1) (h₁ : 1+t ≠ 0) {z : Z n} (hz : goodZ z) :
    mean (F z) * P t n = δ₀ * ∑ w : Weyl n, cf t (zact w z) * mon (zact w z) μ := by
  let _ : Nonempty α := ⟨O.point⟩
  have hm (y) : O.mix z y = O.mix z O.point := by
    apply O.connected _ _ (fun s => O.simple s hz) y
    intro r hr v
    unfold mix
    exact sum_congr rfl fun w _ => by rw [SpMean.inv O.R _ v hr]
  have mean_eq : mean (O.mix z) = mean (F z) * P t n := by
    unfold mix
    rw [mean_sum (fun w y => cf t (zact w z) * av O.R (F (zact w z)) y),
      ← normalize ht hz,mul_sum]
    exact sum_congr rfl fun w _ => by rw [mean_mul,mean_av,O.spectral h₁ hz w,mul_comm]
  rw [← mean_eq,show O.mix z = (fun _ => O.mix z O.point) from funext hm,mean_const]
  unfold mix
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have he (v : Z n) : av O.R (F v) O.point = δ₀ * mon v μ := by
    unfold av
    rw [show (fun r : O.R => F v (r.val O.point)) = (fun _ => δ₀ * mon v μ) from
      funext fun r => O.base _ r.property v, mean_const]
  rw [he]
  ring

end Orbit
end SpSolve
end

noncomputable section
open scoped Classical
open Finset Equiv SpLocal SpSpectral SpNorm SpRef SpMean SpFlag SatakeGen
namespace SpSolve
variable {n : ℕ} {k : Type} [Field k] [Fintype k] {d : Wt n → symp k n}

structure Diag (d : Wt n → symp k n) : Prop where
  pow : ∀ μ, A (d μ) = tor k (expand μ)
  inv : ∀ μ, A (d μ)⁻¹ = tor k (-(expand μ))

namespace Diag
variable (D : Diag d) (μ : Wt n)

theorem sub (D : Diag d) (μ : Wt n) : bi (K (symp k n)) (SpLocal.char (K (symp k n)) (d μ)) := bi_of_hecke D.pow D.inv
    (char_hecke (SpCartan.cartan D.pow D.inv) (d μ))
def points (D : Diag d) (μ : Wt n) := supp _ _ (D.sub μ)
abbrev X (D : Diag d) (μ : Wt n) := ↥(D.points μ)
def wave (D : Diag d) (μ : Wt n) (z : Z n) (a : D.X μ) :=
  ch (SpFlag.iwasawa D.inv) z (Quotient.out a.val)

lemma char_one (a : symp k n ⧸ K (symp k n)) (ha : a ∈ D.points μ) :
    SpLocal.char (K (symp k n)) (d μ) (Quotient.out a) = 1 := by
  have h := (SatakeGen.mem (D.sub μ) (Quotient.out a)).mp (by rwa [qr])
  by_cases hx : cell (K (symp k n)) (d μ) (Quotient.out a)
  · exact ite_eq_left hx
  exact (h (ite_eq_right hx)).elim

lemma avg_eq (z : Z n) : mean (D.wave μ z) = sph d z (d μ) := by
  have em : mass (K (symp k n)) (d μ) = (Fintype.card (D.X μ) : ℂ) := by
    rw [mass,basic (D.sub μ)]
    have e (a) (ha : a ∈ D.points μ) :
        SpLocal.char (K (symp k n)) (d μ) (Quotient.out a) • (1 : ℂ) = 1 := by rw [D.char_one μ a ha,one_smul]
    change (∑ a ∈ D.points μ, SpLocal.char (K (symp k n)) (d μ) (Quotient.out a) • (1 : ℂ)) =
      (Fintype.card ↥(D.points μ) : ℂ)
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,mul_one,Fintype.card_coe]
  rw [sph,em,ev_total D.pow D.inv (SpFlag.iwasawa D.inv) (D.sub μ),basic (D.sub μ),mean]
  congr 1
  unfold wave
  refine (Finset.sum_coe_sort (D.points μ) (fun a => ch (SpFlag.iwasawa D.inv) z (Quotient.out a))).trans ?_
  refine sum_congr rfl fun a ha => ?_
  rw [D.char_one μ a ha,one_smul]

def needed (D : Diag d) := ∀ μ, Dom μ →
  Nonempty (Orbit (D.wave μ) (Fintype.card k : ℂ)⁻¹ (δ k μ) μ)

set_option maxHeartbeats 2400000 in
lemma normalized (z : Z n) (hz : goodZ z) (hμ : Dom μ)
    (hn : D.needed) :
    sph d z (d μ) * P (Fintype.card k : ℂ)⁻¹ n =
      δ k μ * ∑ w : Weyl n, cf (Fintype.card k : ℂ)⁻¹ (zact w z) * mon (zact w z) μ := by
  obtain ⟨o⟩ := hn μ hμ
  have ht : (Fintype.card k : ℂ)⁻¹ ≠ 1 := by
    have h : (Fintype.card k : ℂ) ≠ 1 := by exact_mod_cast (Fintype.one_lt_card (α := k)).ne'
    simpa using h
  have hn' : 1+(Fintype.card k : ℂ)⁻¹ ≠ 0 := by
    have hp := Fintype.card_pos (α := k)
    have h : (Fintype.card k : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    intro he
    have hv := congrArg (fun y => y * (Fintype.card k : ℂ)) he
    simp only [add_mul,one_mul,inv_mul_cancel₀ h,zero_mul] at hv
    exact (show (Fintype.card k : ℂ) + 1 ≠ 0 by exact_mod_cast (Nat.succ_ne_zero (Fintype.card k))) hv
  rw [← D.avg_eq μ z]
  exact o.formula ht hn' hz

end Diag
end SpSolve
end

open scoped Classical
namespace SpResults
theorem fromOrbit (ho : ∀ (k : Type) [Field k] [Fintype k] (n : ℕ), 1 ≤ n →
    ∀ {d : SpLocal.Wt n → SpFlag.symp k n}, ∀ D : SpSolve.Diag d, D.needed) :
∀ (k : Type) [Field k] [Fintype k] (m : ℕ), 1 ≤ m →
let F := LaurentSeries k
let O : Subring F := LaurentSeries.powerSeries_as_subring k
let J : Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
  Matrix.of fun i j => if i.1 + j.1 + 1 = 2 * m then (if i.1 < m then (1 : F) else -1) else 0
let G : Subgroup (Matrix.GeneralLinearGroup (Fin (2 * m)) F) :=
  Subgroup.closure { g | g.val.transpose * J * g.val = J }
let K : Subgroup G := ((Matrix.GeneralLinearGroup.map O.subtype).range).comap G.subtype
let N : Subgroup G := Subgroup.closure { g : G | (∀ i : Fin (2 * m), g.1.val i i = 1) ∧ (∀ i j : Fin (2 * m), j < i → g.1.val i j = 0) }
let N_O : Subgroup N := K.comap N.subtype
let diagPow : (Fin m → ℤ) → G := fun μ =>
  let expAt : Fin (2 * m) → ℤ := fun i =>
    if h : i.1 < m then μ ⟨i.1, h⟩ else -(μ ⟨2 * m - 1 - i.1, by omega⟩)
  ⟨Units.mk
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (expAt i) (1 : k) : F)))
    (Matrix.diagonal (fun i : Fin (2 * m) => (HahnSeries.single (-(expAt i)) (1 : k) : F)))
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl)
    (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one
      ext i
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      rfl),
   Subgroup.subset_closure (by
     apply Matrix.ext
     intro i j
     change ((Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))).transpose * J *
       Matrix.diagonal (fun r : Fin (2 * m) => (HahnSeries.single (expAt r) (1 : k) : F))) i j = J i j
     rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
     by_cases hij : i.1 + j.1 + 1 = 2 * m
     · have hsum : expAt i + expAt j = 0 := by
         by_cases hi : i.1 < m
         · have hj : ¬ j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - j.1, by omega⟩ : Fin m) = ⟨i.1, hi⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
         · have hj : j.1 < m := by omega
           have hidx : (⟨2 * m - 1 - i.1, by omega⟩ : Fin m) = ⟨j.1, hj⟩ := by apply Fin.ext; dsimp only; omega
           simp [expAt, hi, hj, hidx]
       have hprod : (HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F) = 1 := by
         rw [HahnSeries.single_mul_single, hsum, mul_one]; rfl
       calc
         (HahnSeries.single (expAt i) (1 : k) : F) * J i j * (HahnSeries.single (expAt j) (1 : k) : F)
             = ((HahnSeries.single (expAt i) (1 : k) : F) * (HahnSeries.single (expAt j) (1 : k) : F)) * J i j := by ring
         _ = J i j := by rw [hprod, one_mul]
     · simp [J, hij])⟩
let Dom : (Fin m → ℤ) → Prop := fun μ => (∀ i j : Fin m, i ≤ j → μ j ≤ μ i) ∧ (∀ i : Fin m, 0 ≤ μ i)
let W := (Fin m → Bool) × Equiv.Perm (Fin m)
let wActMu : W → (Fin m → ℤ) → (Fin m → ℤ) := fun w μ i => if w.1 i then -(μ (w.2 i)) else μ (w.2 i)
let wActZ : W → (Fin m → ℂˣ) → (Fin m → ℂˣ) := fun w z i => if w.1 i then (z (w.2 i))⁻¹ else z (w.2 i)
let wLen : W → ℕ := fun w =>
  Finset.card (Finset.filter (fun i : Fin m => w.1 i = true) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = false))) Finset.univ) +
  Finset.card (Finset.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ ((w.2 p.1 < w.2 p.2 ∧ w.1 p.1 = true) ∨ (w.2 p.2 < w.2 p.1 ∧ w.1 p.2 = true))) Finset.univ)
let deltaHalf : (Fin m → ℤ) → ℂ := fun μ =>
  ((Fintype.card k : ℂ) ^ (-(Finset.sum Finset.univ (fun i : Fin m => ((m - i.1 : ℕ) : ℤ) * μ i))))
let HeckeFn : (G → ℂ) → Prop := fun f =>
  (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, f (k₁ * g * k₂) = f g) ∧
  (∃ S : Finset (Fin m → ℤ), ∀ g : G, f g ≠ 0 → ∃ μ ∈ S, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂)
let conv : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f₁ f₂ g =>
  ∑' x : G ⧸ K, f₁ (Quotient.out x) * f₂ ((Quotient.out x)⁻¹ * g)
let act : (G → ℂ) → (G → ℂ) → (G → ℂ) := fun f φ g =>
  ∑' x : G ⧸ K, f (Quotient.out x) * φ (g * Quotient.out x)
let satCoeff : (G → ℂ) → (Fin m → ℤ) → ℂ := fun f μ =>
  deltaHalf μ * (∑' u : N ⧸ N_O, f (diagPow μ * (Quotient.out u).1))
let satEval : (G → ℂ) → (Fin m → ℂˣ) → ℂ := fun f z =>
  ∑' μ : Fin m → ℤ, satCoeff f μ * Finset.prod Finset.univ (fun i : Fin m => (z i : ℂ) ^ (μ i))
(∀ g : G, ∃! μ : Fin m → ℤ, Dom μ ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K, g = k₁ * diagPow μ * k₂) ∧
(∀ μ : Fin m → ℤ, Set.Finite { x : G ⧸ K | ∃ k₁ ∈ K, ∃ k₂ ∈ K, x = QuotientGroup.mk (k₁ * diagPow μ * k₂) }) ∧
(∀ f₁ f₂ : G → ℂ, HeckeFn f₁ → HeckeFn f₂ →
  HeckeFn (conv f₁ f₂) ∧
  (∀ z : Fin m → ℂˣ, satEval (conv f₁ f₂) z = satEval f₁ z * satEval f₂ z)) ∧
(∀ f : G → ℂ, HeckeFn f →
  Set.Finite { μ : Fin m → ℤ | satCoeff f μ ≠ 0 } ∧
  (∀ w : W, ∀ μ : Fin m → ℤ, satCoeff f (wActMu w μ) = satCoeff f μ)) ∧
(∀ c : (Fin m → ℤ) → ℂ, Set.Finite { μ : Fin m → ℤ | c μ ≠ 0 } →
  (∀ w : W, ∀ μ : Fin m → ℤ, c (wActMu w μ) = c μ) →
  ∃! f : G → ℂ, HeckeFn f ∧ ∀ μ : Fin m → ℤ, satCoeff f μ = c μ) ∧
(∀ z : Fin m → ℂˣ,
  (∀ i : Fin m, (z i : ℂ) ≠ 1 ∧ (z i : ℂ) ≠ -1) →
  (∀ i j : Fin m, i ≠ j → (z i : ℂ) ≠ (z j : ℂ) ∧ (z i : ℂ) * (z j : ℂ) ≠ 1) →
  ∃! ω : G → ℂ,
    ω 1 = 1 ∧
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g : G, ω (k₁ * g * k₂) = ω g) ∧
    (∀ f : G → ℂ, HeckeFn f → ∀ g : G, act f ω g = satEval f z * ω g) ∧
    (∀ μ : Fin m → ℤ, Dom μ →
      ω (diagPow μ) * (Finset.sum Finset.univ (fun w : W => ((Fintype.card k : ℂ)⁻¹) ^ (wLen w))) =
      deltaHalf μ * Finset.sum Finset.univ (fun w : W =>
        let wz := wActZ w z
        (Finset.prod Finset.univ (fun i : Fin m =>
          ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹)) *
          Finset.prod (Finset.filter (fun j : Fin m => i < j) Finset.univ) (fun j =>
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz j : ℂ) * (wz i : ℂ)⁻¹) / (1 - (wz j : ℂ) * (wz i : ℂ)⁻¹)) *
            ((1 - (Fintype.card k : ℂ)⁻¹ * (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹) / (1 - (wz i : ℂ)⁻¹ * (wz j : ℂ)⁻¹))))) *
        Finset.prod Finset.univ (fun i : Fin m => (wz i : ℂ) ^ (μ i))))) := by
  intro k _ _ m hm F O J G K N N_O d Dom W wActMu wActZ wLen deltaHalf HeckeFn conv act satCoeff satEval
  have D : SpSolve.Diag d := ⟨fun μ => rfl, fun μ => rfl⟩
  apply SpResults.fromMacdonaldFormula k m hm
  intro z h₁ h₂ μ hμ
  have h := D.normalized μ z ⟨h₁,h₂⟩ hμ (ho k m hm D)
  simp only [SpNorm.cf_form] at h
  exact h
end SpResults


/- Rank-one calculations use finite strings of residue digits only.
   The lower truncation is allowed to be finer than any of the test functions. -/
noncomputable section
namespace SpShell
open SpLocal
open scoped Classical
variable {k : Type} [Field k]
abbrev F (k : Type) [Field k] := LaurentSeries k
def ball (b : ℤ) (x : F k) := t k b * x ∈ O k
lemma grow {b c : ℤ} {x : F k} (h : ball b x) (hc : b ≤ c) : ball c x := by
  have hh := (O k).mul_mem (tmem.mpr (sub_nonneg.mpr hc)) h
  rwa [← mul_assoc,tm,sub_add_cancel] at hh
lemma down {b : ℤ} {x y : F k} (hx : ball b x) (hy : ball b y) : ball b (x - y) := by
  unfold ball
  rw [mul_sub]
  exact (O k).sub_mem hx hy
lemma add {b : ℤ} {x y : F k} (hx : ball b x) (hy : ball b y) : ball b (x + y) := by
  unfold ball
  rw [mul_add]
  exact (O k).add_mem hx hy
lemma bound (x : F k) : ∃ b, ball b x := by
  have h : SpFlag.X k ∈ O k := tmem.mpr (by norm_num : (0 : ℤ) ≤ 1)
  obtain ⟨b,hb⟩ := SpFlag.clear_denominators SpFlag.Xne h SpFlag.ps_disc (fun _ : Unit => x)
  have e := hb ()
  rw [← RatFunc.single_zpow] at e
  exact ⟨b,e⟩
lemma has_level (p : ℤ) (x : F k) :
    ∃ l, p ≤ l ∧ ball l x ∧ ∀ i, p ≤ i → ball i x → l ≤ i := by
  obtain ⟨b,hb⟩ := bound x
  let P := fun i => p ≤ i ∧ ball i x
  obtain ⟨l,⟨h1,h2⟩,h3⟩ := Int.exists_least_of_bdd (P := P) ⟨p,fun _ h => h.1⟩
    ⟨max p b,le_max_left _ _,grow hb (le_max_right _ _)⟩
  exact ⟨l,h1,h2,fun _ hp h => h3 _ ⟨hp,h⟩⟩
def level (p : ℤ) (x : F k) := Classical.choose (has_level p x)
lemma le_level (p : ℤ) (x : F k) : p ≤ level p x := (Classical.choose_spec (has_level p x)).1
lemma inside (p : ℤ) (x : F k) : ball (level p x) x := (Classical.choose_spec (has_level p x)).2.1
lemma cutoff {p b : ℤ} {x : F k} (hp : p ≤ b) (hb : ball b x) : level p x ≤ b :=
  (Classical.choose_spec (has_level p x)).2.2 _ hp hb
lemma level_base {p : ℤ} {x : F k} (h : ball p x) : level p x = p :=
  le_antisymm (cutoff le_rfl h) (le_level p x)

def residue (c : k) : F k := inc k (PowerSeries.C c)
lemma res_mem (c : k) : residue c ∈ O k := SpFlag.image_mem _
lemma res_at (c : k) : (residue c).coeff 0 = c := by
  rw [residue,inc,HahnSeries.ofPowerSeries_C]
  change (HahnSeries.single (0 : ℤ) c).coeff 0 = c
  simp
def digit (b : ℤ) (c : k) : F k := t k (-b) * residue c
lemma digit_in (b : ℤ) (c : k) : ball b (digit b c) := by
  rw [ball,digit,← mul_assoc,tm,add_neg_cancel,show t k 0 = 1 from rfl,one_mul]
  exact res_mem c
set_option maxHeartbeats 2400000 in
lemma unique_digit {b : ℤ} {x : F k} (hx : ball b x) :
    ∃! c : k, ball (b-1) (x - digit b c) := by
  let c := (t k b * x).coeff 0
  have hc : ball (b-1) (x - digit b c) := by
    have H := SpLocal.reduce (b := 1) hx (res_mem c) (fun i => by
      rw [show i.val = 0 by omega,Nat.cast_zero,res_at]) (d := -1) (by omega)
    have e : t k (-1) * (t k b * x - residue c) = t k (b-1) * (x - digit b c) := by
      rw [mul_sub,mul_sub,digit,← mul_assoc,← mul_assoc (t k (b-1)),tm,tm,
        show -1+b = b-1 by omega,show b-1+ -b = -1 by omega]
    rwa [e] at H
  refine ⟨c,hc,?_⟩
  intro d hd
  by_contra hn
  have h := down hc hd
  rw [sub_sub_sub_cancel_left,ball,digit,digit,← mul_sub,← mul_assoc,tm,
    show b-1+ -b = -1 by omega] at h
  have he : residue d - residue c = residue (d-c) := by simp [residue]
  rw [he] at h
  have hinv : (residue (d-c))⁻¹ ∈ O k := by
    exact SpFlag.inv_integral (PowerSeries.C (d-c))
      ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map PowerSeries.C)
  have hne : residue (d-c) ≠ 0 := by
    intro e
    have h' := res_at (d-c)
    rw [e,HahnSeries.coeff_zero] at h'
    exact hn (sub_eq_zero.mp h'.symm)
  have ht := (O k).mul_mem h hinv
  rw [mul_assoc,mul_inv_cancel₀ hne,mul_one,tmem] at ht
  omega

variable [Fintype k]
/-- Sum over all digits at positions -(b+n), ..., -(b+1). -/
def total (b : ℤ) (f : F k → ℂ) : ℕ → F k → ℂ
  | 0, x => f x
  | n+1, x => ∑ c : k, total b f n (x - digit (b + ↑(n+1 : ℕ)) c)

abbrev Q (k : Type) [Fintype k] : ℂ := Fintype.card k
lemma qne : Q k ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := k)).ne'

set_option maxHeartbeats 2400000 in
lemma fixed_sum (b : ℤ) (f : F k → ℂ) (a : ℂ)
    (P : F k → Prop) (hp : ∀ y, P y → f y = a) (B : ℤ)
    (step : ∀ v d, P v → ball B d → P (v-d))
    (n : ℕ) (hn : b + n ≤ B) (x : F k) (hx : P x) :
    total b f n x = Q k ^ n * a := by
  induction n generalizing x with
  | zero => rw [total,pow_zero,one_mul];exact hp x hx
  | succ n ih =>
    have hl : b + ↑(n+1 : ℕ) ≤ B := hn
    have hn' : b + n ≤ B := by omega
    have small (d : F k) (hd : ball B d) : total b f n (x-d) = Q k ^ n * a :=
      ih hn' (x-d) (step x d hx hd)
    have all_digits (z : ℤ) (hz : z ≤ B) :
        (∑ c : k, total b f n (x-digit z c)) = Q k ^ (n+1) * a := by
      have hc (c : k) : total b f n (x-digit z c) = Q k ^ n * a := by
        have h1 : ball z (digit z c) := digit_in z c
        have h2 : ball B (digit z c) := grow h1 hz
        exact small _ h2
      rw [Finset.sum_congr rfl (fun c _ => hc c),Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        pow_succ',mul_assoc]
    rw [total]
    exact all_digits _ hl

lemma same (b : ℤ) (f : F k → ℂ) (n : ℕ) (x : F k) (a : ℂ)
    (h : ∀ y, ball (b+n) (x-y) → f y = a) :
    total b f n x = Q k ^ n * a := by
  refine fixed_sum b f a (fun v => ball (b+n) (x-v)) h (b+n) ?_ n le_rfl x (by simp [ball])
  intro v d hv hd
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  exact add hv hd

set_option maxHeartbeats 2400000 in
lemma outer (b : ℤ) (f : F k → ℂ) (n : ℕ) (x : F k) (hx : ball (b+↑(n+1 : ℕ)) x)
    (a : ℂ) (h : ∀ y, ball (b+↑(n+1 : ℕ)) y → ¬ball (b+n) y → f y = a) :
    ∃ y, ball (b+n) y ∧
      total b f (n+1) x = total b f n y + (Q k - 1) * Q k ^ n * a := by
  let u := b+↑(n+1 : ℕ)
  have eu : u-1 = b+n := by unfold u;omega
  obtain ⟨d,hd,hu⟩ := unique_digit hx
  change ball (u-1) (x-digit u d) at hd
  rw [eu] at hd
  let g := fun c => total b f n (x-digit u c)
  have ho (c) (hc : c ≠ d) : g c = Q k ^ n * a := by
    apply same
    intro y hy
    have he := down hx (digit_in u c)
    refine h y ?_ ?_
    · have hh := down he (grow hy (by omega))
      rwa [sub_sub_cancel] at hh
    intro h'
    apply hc
    apply hu
    have hh := add hy h'
    rw [sub_add_cancel] at hh
    rwa [eu]
  refine ⟨_,hd,?_⟩
  change ∑ c, g c = g d + _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ d),add_comm]
  apply congrArg (g d + ·)
  rw [Finset.sum_congr rfl (fun c hc => ho c (Finset.mem_erase.mp hc).1),
    Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Nat.cast_sub (Fintype.card_pos (α := k)),Nat.cast_one,mul_assoc]

end SpShell
end

/- The rank-one identity from finite averages on Laurent series. -/
noncomputable section
namespace SpShell
open scoped Classical
variable {k : Type} [Field k] [Fintype k]

def fac (q a : ℂ) := (1 - q⁻¹ * a) / (1 - a)
lemma fac_mul {a q : ℂ} (ha : a ≠ 1) : (fac q a - 1) * (1 - a) = (1 - q⁻¹) * a := by
  rw [sub_mul,fac,div_mul_cancel₀ _ (sub_ne_zero.mpr ha.symm)]
  ring
set_option maxHeartbeats 2400000 in
lemma fac_mirror {a q : ℂ} (ha : a ≠ 1) (h0 : a ≠ 0) :
    fac q a + fac q a⁻¹ = 1 + q⁻¹ := by
  have e : 1 - a⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using ha))
  have e' := sub_ne_zero.mpr ha.symm
  unfold fac
  field_simp
  ring

omit [Fintype k] in
lemma at_boundary {x : F k} {b p : ℤ} (h : ball b x) (hp : p < b)
    (hn : ¬ball (b-1) x) : level p x = b := by
  refine le_antisymm (cutoff hp.le h) ?_
  by_contra! lt
  exact hn (grow (inside p x) (by omega))

set_option maxHeartbeats 2400000 in
lemma arithmetic {a q : ℂ} (ha : a ≠ 1) (h0 : a ≠ 0) (hq : q ≠ 0) (b p : ℤ) (n : ℕ) :
    q ^ (-b) * (fac q a * a^p - (fac q a - 1) * a^(b+n)) +
      (q - 1) * q^n * (a/q)^(b+↑(n+1 : ℕ)) =
    q ^ (-b) * (fac q a * a^p - (fac q a - 1) * a^(b+↑(n+1 : ℕ))) := by
  have eq : (q - 1) * q^n * (a/q)^(b+↑(n+1 : ℕ)) =
      q ^ (-b) * ((1 - q⁻¹) * a) * a^(b+n) := by
    rw [div_zpow, Nat.cast_succ,← add_assoc b, zpow_add₀ h0 _ 1,zpow_one,
      zpow_add₀ hq _ 1,zpow_one,zpow_add₀ hq b,zpow_natCast,zpow_neg]
    have hv := zpow_ne_zero b hq
    have hh := pow_ne_zero n hq
    field_simp
  rw [eq,← fac_mul ha,Nat.cast_succ,← add_assoc b,zpow_add₀ h0 _ 1,zpow_one]
  ring

set_option maxHeartbeats 2400000 in
/-- Finite uniform average, including the boundary contribution. -/
theorem sum_level {a : ℂ} (h0 : a ≠ 0) (ha : a ≠ 1) {b p : ℤ} (hb : b ≤ p)
    (n : ℕ) (hp : p ≤ b+n) (x : F k) (hx : ball (b+n) x) :
    total b (fun y : F k => (a/Q k)^level p y) n x =
    (Q k) ^ (-b) * (fac (Q k) a * a^p - (fac (Q k) a - 1) * a^(b+n)) := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at hp hx ⊢
    have e := le_antisymm hb hp
    subst p
    rw [total,level_base hx,div_zpow,zpow_neg,div_eq_mul_inv]
    ring
  | succ n ih =>
    by_cases hl : p ≤ b+n
    · have he (y : F k) (h : ball (b+↑(n+1 : ℕ)) y) (hn : ¬ball (b+n) y) :
          (a/Q k)^level p y = (a/Q k)^(b+↑(n+1 : ℕ)) := by
        rw [at_boundary h (show p < b+↑(n+1 : ℕ) by omega) (by
          rwa [show b+↑(n+1 : ℕ)-1 = b+n by omega])]
      obtain ⟨y,hy,e⟩ := outer b (fun y : F k => (a/Q k)^level p y) n x hx _ he
      rw [e,ih hl y hy]
      exact arithmetic ha h0 qne _ _ _
    have he : p = b+↑(n+1 : ℕ) := by omega
    rw [same b (fun y : F k => (a/Q k)^level p y) (n+1) x ((a/Q k)^p) (by
      intro y hy
      have hy' := down hx hy
      rw [sub_sub_cancel,← he] at hy'
      rw [level_base hy']),← he,div_zpow,zpow_neg]
    have H : (Q k)^p = (Q k)^b * (Q k)^(n+1) := by rw [he,zpow_add₀ qne,zpow_natCast]
    rw [H]
    have hq := zpow_ne_zero b (qne (k := k))
    have hr := pow_ne_zero (n+1) (qne (k := k))
    field_simp
    ring

lemma total_shift (b : ℤ) (n : ℕ) (f : F k → ℂ) (x r : F k) :
    total b (fun y => f (r+y)) n x = total b f n (r+x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [total,total]
    exact Finset.sum_congr rfl fun c _ => by rw [ih,add_sub_assoc]

lemma total_const (b : ℤ) (n : ℕ) (f : F k → ℂ) (x : F k) (a : ℂ) :
    total b (fun y => a * f y) n x = a * total b f n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [total,total,Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => ih _

lemma total_all {ι : Type} (s : Finset ι) (b : ℤ) (n : ℕ) (f : ι → F k → ℂ) (x : F k) :
    total b (fun y => ∑ i ∈ s, f i y) n x = ∑ i ∈ s, total b (f i) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [total,ih]
    rw [Finset.sum_comm]


end SpShell
end


noncomputable section
open scoped Classical
namespace SpShell
open SpLocal
variable {k : Type} [Field k] {α : Type} [Fintype α]

lemma level_cut {p u : ℤ} {x : F k} :
    level p x ≤ u ↔ p ≤ u ∧ ball u x :=
  ⟨fun h => ⟨(le_level p x).trans h,grow (inside p x) h⟩,fun h => cutoff h.1 h.2⟩

lemma same_level {x y : F k} {p u : ℤ} (h : u < level p x) (hy : ball u (x-y)) :
    level p y = level p x := by
  have h₁ (r : ℤ) (hr : u ≤ r) : level p y ≤ r ↔ level p x ≤ r := by
    rw [level_cut,level_cut]
    refine and_congr_right fun _ => ⟨fun h => ?_,fun h => ?_⟩
    · have e := add (grow hy hr) h
      rwa [sub_add_cancel] at e
    have e := down h (grow hy hr)
    rwa [sub_sub_cancel] at e
  have le := (h₁ _ h.le).mpr le_rfl
  have low : u < level p y := lt_of_not_ge fun e => not_le.mpr h ((h₁ _ le_rfl).mp e)
  exact le_antisymm le ((h₁ _ low.le).mp le_rfl)

variable [Fintype k]

def value (a : ℂ) (p : ℤ) (x : F k) (u : ℤ) : ℂ :=
  if level p x ≤ u then fac (Q k) a * a^p + (1-fac (Q k) a) * a^u
  else Q k ^ u * (a / Q k)^level p x

lemma value_shift {a : ℂ} {p u : ℤ} {x y : F k} (h : ball u (x-y)) :
    value a p x u = value a p y u := by
  unfold value
  by_cases hx : level p x ≤ u
  · have he := down (level_cut.mp hx).2 h
    rw [sub_sub_cancel] at he
    rw [ite_eq_left hx,ite_eq_left (cutoff (level_cut.mp hx).1 he)]
  rw [same_level (lt_of_not_ge hx) h]

lemma sum_value {a : ℂ} (h0 : a ≠ 0) (ha : a ≠ 1) {b p : ℤ} (hb : b ≤ p)
    (n : ℕ) (x : F k) :
    total b (fun y : F k => (a/Q k)^level p y) n x =
    Q k ^ (-b) * value a p x (b+n) := by
  unfold value
  split
  · next h =>
    rw [sum_level h0 ha hb n (level_cut.mp h).1 x (level_cut.mp h).2]
    ring
  next h =>
    rw [same b _ n x ((a/Q k)^level p x) (fun y hy => by
      rw [same_level (lt_of_not_ge h) hy])]
    rw [← mul_assoc,← zpow_add₀ qne,neg_add_cancel_left,zpow_natCast]

lemma total_congr (b : ℤ) (n : ℕ) (f g : F k → ℂ) (x : F k)
    (h : ∀ y, ball (b+n) (x-y) → f y = g y) : total b f n x = total b g n x := by
  induction n generalizing x with
  | zero => exact h x (by simp [ball])
  | succ n ih =>
    rw [total,total]
    refine Finset.sum_congr rfl fun c _ => ih _ (fun y hy => h y ?_)
    have e := add (digit_in (b+↑(n+1 : ℕ)) c) (grow hy (by omega))
    rwa [show digit (b+↑(n+1 : ℕ)) c + (x-digit (b+↑(n+1 : ℕ)) c-y) = x-y by abel] at e

lemma total_small (b : ℤ) (n : ℕ) (hn : b+n ≤ 0) (f g : F k → ℂ)
    (h : ∀ y ∈ O k, f y = g y) : total b f n 0 = total b g n 0 := by
  apply total_congr
  intro y hy
  have e := grow hy hn
  rw [ball,zero_sub,show t k 0 = 1 from rfl,one_mul,neg_mem_iff] at e
  exact h y e

def sensor (a : ℂ) (p : ℤ) (r : F k) (c : ℂ) (y : F k) :=
  c * (a/Q k)^level p (r+y)

lemma shifted (a : ℂ) (ha : a ≠ 1) (h0 : a ≠ 0) (p : ℤ) (r : F k) (c : ℂ)
    (b : ℤ) (hb : b ≤ p) (n : ℕ) (f : F k → ℂ) (hn : b+n ≤ 0)
    (hf : ∀ y ∈ O k, f y = sensor a p r c y) :
    total b f n 0 / Q k ^ (-b) = c * value a p r (b+n) := by
  rw [total_small b n hn f (sensor a p r c) hf]
  unfold sensor
  rw [total_const,total_shift b n (fun y : F k => (a/Q k)^level p y),add_zero,
    sum_value h0 ha hb,mul_left_comm,mul_div_cancel_left₀ _ (zpow_ne_zero _ qne)]

lemma value_zero {a : ℂ} {p : ℤ} {r : F k} {c d e : ℂ}
    (hd : d = c * a^p) (he : e = c * (a/Q k)^level p r) :
    c * value a p r 0 =
    if level p r ≤ 0 then fac (Q k) a * d + (1-fac (Q k) a) * c else e := by
  rw [hd,he,value]
  split <;> rw [zpow_zero] <;> ring

lemma value_neg {a : ℂ} {p : ℤ} {r : F k} {c d e : ℂ}
    (h0 : a ≠ 0) (ha : a ≠ 1)
    (hd : d = c * a^p) (he : e = c * (a/Q k)^level p r) :
    c * value a p r (-1) = if level p r < 0 then
      fac (Q k) a * d + ((Q k)⁻¹-fac (Q k) a) * c else (Q k)⁻¹ * e := by
  have id : (1-fac (Q k) a) * a⁻¹ = (Q k)⁻¹ - fac (Q k) a := by
    apply mul_right_cancel₀ h0
    rw [mul_assoc,inv_mul_cancel₀ h0,mul_one]
    linear_combination -fac_mul (q := Q k) ha
  rw [hd,he,value]
  simp only [show level p r ≤ -1 ↔ level p r < 0 by omega]
  split
  · rw [zpow_neg_one,id];ring
  rw [zpow_neg_one];ring

end SpShell
end

noncomputable section
open scoped Classical
open SpLocal SpMean Finset Equiv
namespace SpShell
variable {k : Type} [Field k] [Fintype k] {α : Type} [Fintype α]

set_option maxHeartbeats 2400000 in
lemma average_count {p : α → ℤ} {r : α → F k} {f : α → ℂ}
    (a : ℂ) (ha : a ≠ 1) (h0 : a ≠ 0)
    (g : F k → α → ℂ) (h : ∀ y ∈ O k, ∀ i, g y i = sensor a (p i) (r i) (f i) y)
    (c : ℂ) (hc : ∀ y ∈ O k, ∑ i, g y i = c)
    (u : ℤ) (hu : u ≤ 0) :
    (∑ i, f i * value a (p i) (r i) u) = (Q k)^u * c := by
  obtain ⟨d,hd⟩ := (Set.finite_range p).bddBelow
  let b := min d u
  let n := (u-b).toNat
  have e : b+n = u := by unfold n b;omega
  have hb (i) : b ≤ p i := (min_le_left d u).trans (hd (Set.mem_range_self i))
  have eq (i) : f i * value a (p i) (r i) u = total b (fun y => g y i) n 0 / Q k ^ (-b) := by
    rw [shifted a ha h0 _ _ _ b (hb i) n _ (by omega) (fun y hy => h y hy i),e]
  rw [Finset.sum_congr rfl (fun i _ => eq i),← Finset.sum_div,
    ← total_all univ b n (fun i y => g y i) 0,
    total_small b n (by omega) _ (fun _ => c) hc,
    same b (fun _ : F k => c) n 0 c (fun _ _ => rfl)]
  rw [div_eq_iff (zpow_ne_zero _ qne),mul_right_comm,← zpow_add₀ qne,show u + -b = n by omega,zpow_natCast]

/-- Only the change of the two diagonal exponents and the translation law for
    an elementary lower root are needed from the matrix calculation. -/
structure Chart (k : Type) [Field k] [Fintype k] (R : Subgroup (Perm α))
    (s : Perm α) (f g : α → ℂ) (a : ℂ) where
  p : α → ℤ
  r : α → F k
  L : F k → Perm α
  mem : ∀ y ∈ O k, L y ∈ R
  law : ∀ y ∈ O k, ∀ z ∈ O k, L y * L z = L (y+z)
  zero : L 0 = 1
  rev : ∀ x, level (p (s x)) (r (s x)) = -level (p x) (r x)
  st : ∀ x, g x = f x * a^(p x)
  calcF : ∀ x, ∀ y ∈ O k, f (L y (s x)) = sensor a (p x) (r x) (f x) y
  calcG : ∀ x, ∀ y ∈ O k, g (L y (s x)) = sensor a⁻¹ (p x) (r x) (g x) y
  diagF : ∀ x, ∀ y ∈ O k, f (L y (s (s x))) = f (L y x)
  diagG : ∀ x, ∀ y ∈ O k, g (L y (s (s x))) = g (L y x)
  D : Subgroup (Perm α)
  sub : D ≤ R
  stable : ∀ d ∈ D, s⁻¹ * d * s ∈ D
  reps : ∀ v ∈ R, ∃ d ∈ D, ∃ y ∈ O k, v = d * L y ∧ ∀ l ∈ D, (L y)⁻¹ * l * L y ∈ D

end SpShell
end


noncomputable section
open scoped Classical
open SpLocal SpMean SpSolve Finset Equiv
namespace SpShell
namespace Chart
variable {k : Type} [Field k] [Fintype k] {α : Type} [Fintype α]
    {R : Subgroup (Perm α)} {s : Perm α} {f g : α → ℂ} {a : ℂ}

variable (P : Chart k R s f g a)

def view (h : α → ℂ) (b : ℂ) (u : ℤ) (x : α) :=
  h x * value b (P.p x) (P.r x) u

def Reads (h : α → ℂ) (b : ℂ) :=
  ∀ x, ∀ y ∈ O k, h (P.L y (s x)) = sensor b (P.p x) (P.r x) (h x) y

def Twice (h : α → ℂ) := ∀ x, ∀ y ∈ O k, h (P.L y (s (s x))) = h (P.L y x)

variable {h : α → ℂ} {b : ℂ}
omit [Fintype α] in
lemma read_zero (hr : P.Reads h b) (x : α) :
    h (s x) = h x * (b/Q k)^level (P.p x) (P.r x) := by
  simpa only [P.zero,Perm.one_apply,sensor,add_zero] using hr x 0 (O k).zero_mem
omit [Fintype α] in
lemma twice (hd : P.Twice h) (x : α) : h (s (s x)) = h x := by
  simpa only [P.zero,Perm.one_apply] using hd x 0 (O k).zero_mem
omit [Fintype α] in
lemma wall (hr : P.Reads h b) (x : α) (he : level (P.p x) (P.r x) = 0) :
    h (s x) = h x := by rw [P.read_zero hr,he,zpow_zero,mul_one]

lemma global (hr : P.Reads h b) (hb : b ≠ 1) (h0 : b ≠ 0) (u : ℤ) (hu : u ≤ 0) :
    mean (P.view h b u) = Q k ^ u * mean h := by
  have hh (y : F k) (_hy : y ∈ O k) : (∑ i, h (P.L y (s i))) = ∑ i, h i :=
    Equiv.sum_comp (P.L y * s) h
  unfold view mean
  rw [average_count b hb h0 (fun y i => h (P.L y (s i))) (fun y hy i => hr i y hy) _ hh u hu,
    mul_div_assoc]

lemma absorb (hr : P.Reads h b) (hd : P.Twice h) (hb : b ≠ 1) (h0 : b ≠ 0) :
    av R (fun x => P.view h b 0 (s x)) = av R h := by
  funext x
  have hh (y : F k) (hy : y ∈ O k) :
      (∑ i : R, h (P.L y (s (s (i.val x))))) = ∑ i : R, h (i.val x) := by
    simp only [show ∀ z, h (P.L y (s (s z))) = h (P.L y z) from fun z => hd z y hy]
    exact Equiv.sum_comp (Equiv.mulLeft (⟨P.L y,P.mem y hy⟩ : R)) (fun i : R => h (i.val x))
  unfold av mean view
  have e := average_count (p := fun i : R => P.p (s (i.val x))) (r := fun i : R => P.r (s (i.val x)))
      (f := fun i : R => h (s (i.val x))) b hb h0 (fun y (i : R) => h (P.L y (s (s (i.val x)))))
      (fun y hy i => hr _ y hy) _ hh 0 le_rfl
  rw [e,zpow_zero,one_mul]

omit [Fintype α] in
set_option maxHeartbeats 2400000 in
lemma stable_view (hr : P.Reads h b) (hd : P.Twice h) (hb : b ≠ 1) (h0 : b ≠ 0)
    (y : F k) (hy : y ∈ O k) (x : α) :
    P.view h b 0 (s (P.L y x)) = P.view h b 0 (s x) := by
  let d := min 0 (min (P.p (s x)) (P.p (s (P.L y x))))
  let n := (-d).toNat
  have e : d+n = 0 := by unfold n d;omega
  have h₁ : d ≤ P.p (s (P.L y x)) := by unfold d;omega
  have h₂ : d ≤ P.p (s x) := by unfold d;omega
  let W := fun z => h (P.L z (s (s (P.L y x))))
  have hw (z : F k) (hz : z ∈ O k) :
      W z = sensor b (P.p (s x)) (P.r (s x) + y) (h (s x)) z := by
    have hzy := (O k).add_mem hz hy
    unfold W
    rw [hd _ z hz,← Perm.mul_apply,P.law z hz y hy,← hd x _ hzy,hr _ _ hzy]
    unfold sensor
    rw [show P.r (s x) + (z+y) = P.r (s x) + y + z by abel]
  have l := shifted b hb h0 _ _ _ d h₁ n W e.le (fun z hz => hr _ z hz)
  have r := shifted b hb h0 _ _ _ d h₂ n W e.le hw
  rw [e] at l r
  have hb' : ball 0 (P.r (s x) + y - P.r (s x)) := by
    rw [add_sub_cancel_left,ball,show t k 0 = 1 from rfl,one_mul]
    exact hy
  rw [value_shift (p := P.p (s x)) (a := b) hb'] at r
  exact l.symm.trans r

set_option maxHeartbeats 2400000 in
def twoRows (P : Chart k R s f g a) (ha : a ≠ 1) (h0 : a ≠ 0) :
    TwoRows s f g (fac (Q k) a) (fac (Q k) a⁻¹) (Q k)⁻¹ := by
  have hi : a⁻¹ ≠ 1 := by simpa using ha
  have hn := inv_ne_zero h0
  have hs (x) : f x = g x * (a⁻¹)^P.p x := by
    rw [P.st,inv_zpow,mul_assoc,mul_inv_cancel₀ (zpow_ne_zero _ h0),mul_one]
  exact {
    level := fun x => level (P.p x) (P.r x)
    reverse := P.rev
    squareF := P.twice P.diagF
    squareG := P.twice P.diagG
    mirror := fac_mirror ha h0
    wallF := P.wall P.calcF
    wallG := P.wall P.calcG
    B := P.view f a 0
    C := P.view g a⁻¹ 0
    U := P.view f a (-1)
    V := P.view g a⁻¹ (-1)
    Bval := fun x => value_zero (P.st x) (P.read_zero P.calcF x)
    Cval := fun x => value_zero (hs x) (P.read_zero P.calcG x)
    Uval := fun x => value_neg h0 ha (P.st x) (P.read_zero P.calcF x)
    Vval := fun x => value_neg hn hi (hs x) (P.read_zero P.calcG x)
    Bmean := by rw [P.global P.calcF ha h0 _ le_rfl,zpow_zero,one_mul]
    Cmean := by rw [P.global P.calcG hi hn _ le_rfl,zpow_zero,one_mul]
    Umean := by rw [P.global P.calcF ha h0 _ (by norm_num),zpow_neg_one]
    Vmean := by rw [P.global P.calcG hi hn _ (by norm_num),zpow_neg_one] }

set_option maxHeartbeats 2400000 in
def toWall (P : Chart k R s f g a) (ha : a ≠ 1) (h0 : a ≠ 0) :
    Wall R s f g (fac (Q k) a) (fac (Q k) a⁻¹) (Q k)⁻¹ := by
  have hi : a⁻¹ ≠ 1 := by simpa using ha
  have hn := inv_ne_zero h0
  refine { P.twoRows ha h0 with
    D := P.D
    sub := P.sub
    stable := P.stable
    fav := P.absorb P.calcF P.diagF ha h0
    gav := P.absorb P.calcG P.diagG hi hn
    rep := ?_ }
  intro v hv
  obtain ⟨d,hd,y,hy,hv',hm⟩ := P.reps v hv
  exact ⟨d,hd,P.L y,hv',hm,fun x =>
    ⟨P.stable_view P.calcF P.diagF ha h0 y hy x,
     P.stable_view P.calcG P.diagG hi hn y hy x⟩⟩

end Chart
end SpShell
end
