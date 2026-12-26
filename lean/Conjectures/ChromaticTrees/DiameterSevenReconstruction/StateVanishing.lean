import Conjectures.ChromaticTrees.DiameterSevenReconstruction.WeightedForest

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v2.0.0, doi:10.5281/zenodo.25654164. See the entry file for the license.

-- Original module D7.StateChild
/-!
# Exact child messages to a positive centre

To avoid division by y, the state-1 branch of a zero child keeps
the incidence factor y inside the sum, while the corresponding
factor of a positive child is collected at its centre.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {K : Type} [CommRing K] (x v y z g : K)

def starProd (x y z : K) (c : Row) := (c.map fun j => y+x*z^j).prod

def litTerm (w : K) (a : Tag) :=
  terminalProd x z a.2 + w*y^a.2.card*z^a.1 * terminalProd v z a.2

def darkTerm (k w : K) (c : Row) :=
  k * (terminalProd x z c + w*y^c.card * terminalProd v z c) + g * starProd x y z c

def ordinaryTerm (k w : K) (s : Side) :=
  terminalProd w z (direct s) *
  ((positive s).map (litTerm x v y z w)).prod *
  ((zeroRows s).map (darkTerm x v y z g k w)).prod

def effective (s : Side) := (direct s).card + (positive s).card

def lowThree (b : Limb) (i : Fin 3) :=
  (b.map fun a : Trunk.Star => message x v y z g 1 a i).prod
def upperThree (s : Side) (i : Fin 3) :=
  (s.map fun b : Limb => message x v y z g 2 b i).prod

lemma three_tip (a : Trunk.Star) :
    message x v y z g 1 a 0 = (if a=0 then 1 else 1 + x*z^a.card) ∧
    message x v y z g 1 a 1 = (if a=0 then z else y * (1+v*z^a.card)) ∧
    message x v y z g 1 a 2 = (if a=0 then 0 else y+x*z^a.card) := by
  let w : Vector3 K := fun i => (a.map fun _ => tip z i).prod
  have he : message x v y z g 1 a = if a.card=0 then tip z else transfer x v y g w := rfl
  rw [he]
  by_cases ha : a=0
  · subst a
    simp [tip]
  have hh : a.card ≠ 0 := mt Multiset.card_eq_zero.mp ha
  simp [ha,transfer,w,tip,Multiset.map_const',zero_pow hh]
  ring

lemma three_below (b : Limb) :
    lowThree x v y z g b 0 = terminalProd x z (row b) ∧
    lowThree x v y z g b 1 = y^(row b).card*z^Trunk.label b * terminalProd v z (row b) ∧
    lowThree x v y z g b 2 = (0:K)^Trunk.label b * starProd x y z (row b) := by
  induction b using Multiset.induction_on with
  | empty => simp [lowThree,terminalProd,starProd,row,Trunk.label]
  | cons a b ih =>
    have e (i : Fin 3) : lowThree x v y z g (a ::ₘ b) i =
        message x v y z g 1 a i * lowThree x v y z g b i := by simp [lowThree]
    obtain ⟨h0,h1,h2⟩ := three_tip x v y z g a
    rw [e,e,e,h0,h1,h2,ih.1,ih.2.1,ih.2.2]
    by_cases ha : a=0
    · subst a
      simp [row,Trunk.label,pow_succ]
      ring
    simp [row,Trunk.label,ha,Ne.symm ha,terminalProd,starProd,pow_succ]
    constructor <;> ring

lemma three_limb {b : Limb} (hb : b ≠ 0) :
    message x v y z g 2 b = transfer x v y g (lowThree x v y z g b) := by
  have he : message x v y z g 2 b =
      if b.card=0 then tip z else transfer x v y g (lowThree x v y z g b) := rfl
  rw [he,ite_eq_right (mt Multiset.card_eq_zero.mp hb)]

lemma lit_limb {b : Limb} (hl : Trunk.label b ≠ 0) :
    message x v y z g 2 b 0 = litTerm x v y z x (tag b) ∧
    message x v y z g 2 b 1 = y * litTerm x v y z v (tag b) := by
  have hb : b ≠ 0 := by rintro rfl; exact hl (by simp [Trunk.label])
  obtain ⟨a,c,d⟩ := three_below x v y z g b
  rw [three_limb x v y z g hb]
  simp [transfer,a,c,d,zero_pow hl,litTerm,tag]
  constructor <;> ring

lemma dark_limb {b : Limb} (hb : b ≠ 0) (hl : Trunk.label b = 0) :
    message x v y z g 2 b 0 = darkTerm x v y z g 1 x (row b) ∧
    message x v y z g 2 b 1 = darkTerm x v y z g y v (row b) := by
  obtain ⟨a,c,d⟩ := three_below x v y z g b
  rw [three_limb x v y z g hb]
  simp [transfer,a,c,d,hl,darkTerm]
  constructor <;> ring

end D7.State
end

-- Original module D7.StatePositive
/-!
# Two positive centres

The exact formula below is valid over any commutative ring. Its
second product is the selected-centre weight with x withheld, so
joining the two half-trees uses no inverse at x = 0.
-/

noncomputable section
namespace D7.State
open D7.Trunk

variable {K : Type} [CommRing K] (x v y z g : K)

lemma term_leaf (k w : K) (s : Side) :
    ordinaryTerm x v y z g k w (0 ::ₘ s) = ordinaryTerm x v y z g k w s := by
  simp [ordinaryTerm,direct,active,positive,zeroRows,children,nil_row]

lemma term_dark (k w : K) {b : Limb} (hb : b ≠ 0) (hl : Trunk.label b = 0) (s : Side) :
    ordinaryTerm x v y z g k w (b ::ₘ s) =
      darkTerm x v y z g k w (row b) * ordinaryTerm x v y z g k w s := by
  have hr : row b ≠ 0 := by
    intro e
    apply hb
    rw [simple_eq e,hl,Multiset.replicate_zero]
  simp [ordinaryTerm,direct,active,positive,zeroRows,children,hb,hl,hr]
  ring

lemma term_lit (k w : K) {b : Limb} (hl : Trunk.label b ≠ 0) (s : Side) :
    ordinaryTerm x v y z g k w (b ::ₘ s) =
      litTerm x v y z w (tag b) * ordinaryTerm x v y z g k w s := by
  have hb : b ≠ 0 := by rintro rfl; exact hl (by simp [Trunk.label])
  by_cases hr : row b=0
  · simp [ordinaryTerm,direct,active,positive,zeroRows,children,hb,hr,litTerm,tag,terminalProd]
    ring
  simp [ordinaryTerm,direct,active,positive,zeroRows,children,hb,hl,hr]
  ring

lemma effective_cons (b : Limb) (s : Side) :
    effective (b ::ₘ s) = if Trunk.label b = 0 then effective s else effective s+1 := by
  by_cases hb : b=0
  · subst b
    simp [effective,direct,active,positive,children,nil_row,Trunk.label]
  by_cases hr : row b=0
  · have hl : Trunk.label b ≠ 0 := by
      intro e
      apply hb
      rw [simple_eq hr,e,Multiset.replicate_zero]
    simp [effective,direct,active,positive,children,hb,hr,hl]
    omega
  by_cases hl : Trunk.label b=0 <;> simp [effective,direct,active,positive,children,hb,hr,hl,add_assoc]

lemma upper_cons (b : Limb) (s : Side) (i : Fin 3) :
    upperThree x v y z g (b ::ₘ s) i = message x v y z g 2 b i * upperThree x v y z g s i := by
  simp [upperThree]

def leftState (s : Side) := ordinaryTerm x v y z g 1 x s
def rightState (s : Side) := y^effective s * z^Trunk.leaves s * ordinaryTerm x v y z g y v s

lemma upper_states (s : Side) :
    upperThree x v y z g s 0 = leftState x v y z g s ∧
    upperThree x v y z g s 1 = rightState x v y z g s := by
  unfold leftState rightState
  induction s using Multiset.induction_on with
  | empty =>
    simp [upperThree,ordinaryTerm,terminalProd,direct,active,children,positive,
      zeroRows,Trunk.leaves,effective]
  | cons b s ih =>
    rw [upper_cons,upper_cons,ih.1,ih.2,effective_cons]
    by_cases hb : b=0
    · subst b
      have h0 : message x v y z g 2 (0 : Limb) = tip z := rfl
      simp [h0,tip,term_leaf,Trunk.label,Trunk.leaves,pow_succ]
      ring
    have he : Trunk.leaves (b ::ₘ s) = Trunk.leaves s := by simp [Trunk.leaves,Ne.symm hb]
    rw [he]
    by_cases hl : Trunk.label b = 0
    · rw [(dark_limb x v y z g hb hl).1,(dark_limb x v y z g hb hl).2,
        term_dark x v y z g 1 x hb hl,term_dark x v y z g y v hb hl,ite_eq_left hl]
      exact ⟨rfl,by ring⟩
    rw [(lit_limb x v y z g hl).1,(lit_limb x v y z g hl).2,
      term_lit x v y z g 1 x hl,term_lit x v y z g y v hl,ite_eq_right hl,pow_succ]
    exact ⟨rfl,by ring⟩

lemma no_third {s : Side} (h : Trunk.leaves s ≠ 0) : upperThree x v y z g s 2 = 0 := by
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (Nat.pos_of_ne_zero h))
  have h0 : message x v y z g 2 (0 : Limb) = tip z := rfl
  rw [upper_cons,h0]
  simp [tip]

theorem positive_centres {s t : Side} (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0) :
    scaledCore (n:=2) x v y z g s t = twoJoin x v y
      (leftState x v y z g s) (rightState x v y z g s)
      (leftState x v y z g t) (rightState x v y z g t) := by
  change joined x v y g (upperThree x v y z g s) (upperThree x v y z g t) = _
  simp [joined,Fin.sum_univ_three,vertex,transfer,twoJoin,
    (upper_states x v y z g s).1,(upper_states x v y z g s).2,
    (upper_states x v y z g t).1,(upper_states x v y z g t).2,
    no_third x v y z g hs,no_third x v y z g ht]
  ring

end D7.State
end

-- Original module D7.StateDeform
/-!
# The exact deformation at two positive centres

Factor out one power of T at every terminal whose parent is positive.
A zero child remains inside the product, with both of its parent-state
contributions having the same constant term.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable (a b y : ℚ)

def shiftG : ℚ[X] := C (y*b) - C a * (1+X)

lemma shift_rule : C y * (1+pulse b) + shiftG a b y =
    (1+X) * (1+pulse a+shiftG a b y) := by
  simp only [pulse,shiftG,map_mul]
  ring

def litCount (s : Side) :=
  (direct s).card + ((positive s).map fun p => p.2.card).sum

def darkCount (s : Side) := ((zeroRows s).map Multiset.card).sum

def litPulse (w : ℚ) (p : Tag) : ℚ[X] :=
  shrunk a p.2 + pulse w * (C y)^p.2.card * (1+X)^p.1 * shrunk b p.2

def darkPulse (k w : ℚ) (c : Row) :=
  darkTerm (pulse a) (pulse b) (C y) (1+X) (shiftG a b y) (C k) (pulse w) c

def darkProduct (k w : ℚ) (s : Side) :=
  ((zeroRows s).map (darkPulse a b y k w)).prod

def reducedTerm (k w : ℚ) (s : Side) :=
  shrunk w (direct s) * ((positive s).map (litPulse a b y w)).prod * darkProduct a b y k w s

def unselected (s : Side) := reducedTerm a b y 1 a s
def selected (s : Side) :=
  (C y)^effective s * (1+X)^Trunk.leaves s * reducedTerm a b y y b s
def centrePulse (w : ℚ) (s : Side) := unselected a b y s + pulse w * selected a b y s
def treePulse (s t : Side) :=
  centrePulse a b y a s * unselected a b y t +
    pulse a * centrePulse a b y b s * selected a b y t

def deformation (s t : Side) :=
  scaledCore (n:=2) (pulse a) (pulse b) (C y) (1+X) (shiftG a b y) s t

lemma lit_reduce (w : ℚ) (p : Tag) :
    litTerm (pulse a) (pulse b) (C y) (1+X) (pulse w) p = X^p.2.card * litPulse a b y w p := by
  rw [litTerm,shrink,shrink,litPulse]
  ring

lemma term_reduce (k w : ℚ) (s : Side) :
    ordinaryTerm (pulse a) (pulse b) (C y) (1+X) (shiftG a b y) (C k) (pulse w) s =
      X^litCount s * reducedTerm a b y k w s := by
  rw [ordinaryTerm,shrink,funext (lit_reduce a b y w),Multiset.prod_map_mul,product_powers,
    reducedTerm,darkProduct,litCount,pow_add]
  unfold darkPulse
  ring

lemma unselected_reduce (s : Side) :
    leftState (pulse a) (pulse b) (C y) (1+X) (shiftG a b y) s =
      X^litCount s * unselected a b y s := by
  simpa only [leftState,map_one,unselected] using term_reduce a b y 1 a s

lemma selected_reduce (s : Side) :
    rightState (pulse a) (pulse b) (C y) (1+X) (shiftG a b y) s =
      X^litCount s * selected a b y s := by
  rw [rightState,term_reduce,selected]
  ring

theorem deformation_factor {s t : Side} (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0) :
    deformation a b y s t =
      X^(litCount s + litCount t) * (C y * treePulse a b y s t) := by
  rw [deformation,positive_centres _ _ _ _ _ hs ht,unselected_reduce,unselected_reduce,
    selected_reduce,selected_reduce,twoJoin,treePulse,centrePulse,centrePulse,pow_add]
  ring

theorem deformation_eq {s t u w : Side} (m : Match s t u w) :
    deformation a b y s t = deformation a b y u w :=
  m.core _ _ _ _ _ (shift_rule a b y)

end D7.State
end

-- Original module D7.StateRegular
/-!
# The leading coefficient at two positive centres

The effective exponent of a centre excludes its zero children.
The common factor is retained, so the statement remains valid
at parameter values where that factor vanishes.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable (a b y : ℚ)

def darkScale (s : Side) :=
  (y*b-a)^(zeroRows s).card * (y-1)^darkCount s

def litScale (s : Side) := ((positive s).map fun p => leadRow a b y p.2).prod

def sideScale (s : Side) := litScale a b y s * darkScale a b y s

def centreFactor (s : Side) :=
  residue a (direct s) - y^effective s * residue b (direct s)

lemma zero_size {s : Side} {c : Row} (hc : c ∈ zeroRows s) : 0 < c.card := by
  obtain ⟨l,hl,rfl⟩ := Multiset.mem_map.mp hc
  exact Multiset.card_pos.mpr (Multiset.mem_filter.mp (Multiset.mem_filter.mp hl).1).2

lemma lit_at_zero (w : ℚ) (p : Tag) : eval 0 (litPulse a b y w p) = leadRow a b y p.2 := by
  simp [litPulse,leadRow,pulse,eval_mul,eval_pow,shrunk_zero]
  ring

lemma star_at_zero (c : Row) :
    eval 0 (starProd (pulse a) (C y) (1+X) c) = (y-1)^c.card := by
  simp [starProd,eval_multiset_prod,Multiset.map_map,pulse,eval_mul,eval_pow,
    Multiset.map_const',sub_eq_add_neg]

lemma dark_at_zero (k w : ℚ) {c : Row} (hc : 0 < c.card) :
    eval 0 (darkPulse a b y k w c) = (y*b-a) * (y-1)^c.card := by
  rw [darkPulse,darkTerm,shrink,shrink]
  simp [shiftG,eval_mul,eval_pow,hc.ne',star_at_zero]

lemma darkProduct_zero (k w : ℚ) (s : Side) :
    eval 0 (darkProduct a b y k w s) = darkScale a b y s := by
  rw [darkProduct,eval_multiset_prod,Multiset.map_map]
  have e : (zeroRows s).map (eval 0 ∘ darkPulse a b y k w) =
      (zeroRows s).map (fun c => (y*b-a) * (y-1)^c.card) :=
    Multiset.map_congr rfl fun _ hc => dark_at_zero a b y k w (zero_size hc)
  rw [e,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,
    product_powers,darkScale,darkCount]

lemma reducedTerm_zero (k w : ℚ) (s : Side) :
    eval 0 (reducedTerm a b y k w s) = residue w (direct s) * sideScale a b y s := by
  simp only [reducedTerm,eval_mul,shrunk_zero,darkProduct_zero,eval_multiset_prod,
    Multiset.map_map,Function.comp_def,lit_at_zero,sideScale,litScale,mul_assoc]

lemma unselected_zero (s : Side) :
    eval 0 (unselected a b y s) = residue a (direct s) * sideScale a b y s :=
  reducedTerm_zero _ _ _ _ _ _

lemma selected_zero (s : Side) :
    eval 0 (selected a b y s) =
      y^effective s * residue b (direct s) * sideScale a b y s := by
  simp [selected,eval_mul,eval_pow,reducedTerm_zero,mul_assoc]

lemma centrePulse_zero (w : ℚ) (s : Side) :
    eval 0 (centrePulse a b y w s) = centreFactor a b y s * sideScale a b y s := by
  rw [centrePulse,eval_add,eval_mul,unselected_zero,selected_zero,centreFactor]
  simp only [pulse,eval_sub,eval_mul,eval_C,eval_X,eval_one]
  ring

lemma treePulse_zero (s t : Side) :
    eval 0 (treePulse a b y s t) =
      sideScale a b y s * sideScale a b y t *
      centreFactor a b y s * centreFactor a b y t := by
  simp only [treePulse,eval_add,eval_mul,unselected_zero,selected_zero,centrePulse_zero,
    pulse,eval_sub,eval_C,eval_X,eval_one,centreFactor]
  ring

theorem positive_leading {s t : Side} (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0) :
    (deformation a b y s t).coeff (litCount s + litCount t) =
      y * (sideScale a b y s * sideScale a b y t *
      centreFactor a b y s * centreFactor a b y t) := by
  rw [deformation_factor a b y hs ht,coeff_X_pow_mul',ite_eq_left le_rfl,
    Nat.sub_self,coeff_C_mul,coeff_zero_eq_eval_zero,treePulse_zero]

end D7.State
end

-- Original module D7.StateDarkSlope
/-!
# Linear correction from singleton zero children

Subtract the two parent-state polynomials before taking the linear
coefficient. The common third-state term disappears. Multiplying
by yb-a keeps the resulting identity valid even on its zero locus.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

lemma linear_product (p q : ℚ[X]) :
    (p*q).coeff 1 = eval 0 p * q.coeff 1 + p.coeff 1 * eval 0 q := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  simp only [coeff_zero_eq_eval_zero]

lemma product_slopes {α : Type} (r : ℚ) (f g : α → ℚ[X]) (d : α → ℚ)
    (s : Multiset α) (h₀ : ∀ i ∈ s, eval 0 (f i) = eval 0 (g i))
    (h₁ : ∀ i ∈ s, r * ((f i).coeff 1 - (g i).coeff 1) = d i * eval 0 (f i)) :
    eval 0 (s.map f).prod = eval 0 (s.map g).prod ∧
    r * ((s.map f).prod.coeff 1 - (s.map g).prod.coeff 1) =
      (s.map d).sum * eval 0 (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    obtain ⟨e,k⟩ := ih (fun j hj => h₀ j (Multiset.mem_cons_of_mem hj))
      (fun j hj => h₁ j (Multiset.mem_cons_of_mem hj))
    have a := h₀ i (Multiset.mem_cons_self _ _)
    have b := h₁ i (Multiset.mem_cons_self _ _)
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,
      linear_product,eval_mul,←a,←e]
    refine ⟨trivial,?_⟩
    linear_combination eval 0 (f i)*k + eval 0 (s.map f).prod*b

variable (a b y : ℚ)

def adjustment (c : Row) :=
  if c.card=1 then (y*b-a) - (y-1)*(c.sum:ℚ) else 0

lemma dark_difference (c : Row) :
    darkPulse a b y 1 a c - darkPulse a b y y b c =
      X^c.card * ((1-C y)*shrunk a c +
        (pulse a-C y*pulse b)*(C y)^c.card*shrunk b c) := by
  rw [darkPulse,darkPulse,darkTerm,darkTerm,shrink,shrink,map_one]
  ring

lemma dark_slope {c : Row} (hc : 0 < c.card) :
    (y*b-a) * ((darkPulse a b y 1 a c).coeff 1 - (darkPulse a b y y b c).coeff 1) =
      adjustment a b y c * eval 0 (darkPulse a b y 1 a c) := by
  rw [←coeff_sub,dark_difference,coeff_X_pow_mul',dark_at_zero a b y 1 a hc]
  by_cases h : c.card=1
  · obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp h
    simp only [h,le_refl,ite_true,Nat.sub_self,coeff_zero_eq_eval_zero,
      eval_add,eval_mul,eval_sub,eval_one,eval_C,shrunk_zero,
      adjustment,pow_one,residue,pulse,eval_X,Multiset.sum_singleton,
      Multiset.map_singleton,Multiset.prod_singleton]
    ring
  rw [ite_eq_right (by omega : ¬c.card ≤ 1),adjustment,ite_eq_right h,zero_mul,mul_zero]

def singleRows (s : Side) := (zeroRows s).filter fun c => c.card=1
def singleLabels (s : Side) := ((singleRows s).map Multiset.sum).sum

def correction (s : Side) :=
  ((singleRows s).card:ℚ) * (y*b-a) - (y-1)*(singleLabels s:ℚ)

lemma adjustment_sum (s : Side) :
    ((zeroRows s).map (adjustment a b y)).sum = correction a b y s := by
  unfold correction singleLabels singleRows
  generalize zeroRows s = l
  induction l using Multiset.induction_on with
  | empty => simp
  | cons c l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih]
    by_cases h : c.card=1 <;> simp [adjustment,h]
    ring

theorem dark_product_slope (s : Side) :
    (y*b-a) * ((darkProduct a b y 1 a s).coeff 1 - (darkProduct a b y y b s).coeff 1) =
      correction a b y s * darkScale a b y s := by
  rw [←adjustment_sum,←darkProduct_zero a b y 1 a]
  exact (product_slopes (y*b-a) (darkPulse a b y 1 a) (darkPulse a b y y b)
    (adjustment a b y) (zeroRows s)
    (fun c hc => (dark_at_zero a b y 1 a (zero_size hc)).trans
      (dark_at_zero a b y y b (zero_size hc)).symm)
    (fun c hc => dark_slope a b y (zero_size hc))).2

end D7.State
end

-- Original module D7.StateVanishing
/-!
# The vanished leading centre factor

If the first centre has no direct terminals and no positive children,
the coefficient at the nominal order is zero. At the following order
only one linear correction survives. The cleared version also covers
yb = a, where the rational expression has a pole.
-/

noncomputable section
namespace D7.State
open D7.Trunk Polynomial

variable (a b y : ℚ) {s t : Side}

lemma bare_parts (h : effective s = 0) : direct s = 0 ∧ positive s = 0 := by
  unfold effective at h
  exact ⟨Multiset.card_eq_zero.mp (by omega), Multiset.card_eq_zero.mp (by omega)⟩

lemma bare_reduced (h : effective s = 0) (k w : ℚ) :
    reducedTerm a b y k w s = darkProduct a b y k w s := by
  obtain ⟨e,d⟩ := bare_parts h
  simp [reducedTerm,e,d,shrunk]

lemma bare_pulse (h : effective s = 0) (w : ℚ) :
    centrePulse a b y w s = darkProduct a b y 1 a s +
      pulse w * ((1+X)^Trunk.leaves s * darkProduct a b y y b s) := by
  rw [centrePulse,unselected,selected,bare_reduced a b y h,bare_reduced a b y h,
    h,pow_zero,one_mul]

lemma bare_zero (h : effective s = 0) (w : ℚ) : eval 0 (centrePulse a b y w s) = 0 := by
  rw [centrePulse_zero,centreFactor,h,(bare_parts h).1]
  simp [residue]

def numerator (w : ℚ) (s : Side) := (y*b-a)*(w-Trunk.leaves s) + correction a b y s

lemma centre_slope (h : effective s = 0) (w : ℚ) :
    (y*b-a) * (centrePulse a b y w s).coeff 1 =
      numerator a b y w s * darkScale a b y s := by
  rw [bare_pulse a b y h,coeff_add,linear_product,linear_product,
    coeff_one_add_X_pow,Nat.choose_one_right,eval_mul,eval_pow,eval_add,
    eval_one,eval_X,add_zero,one_pow,one_mul,darkProduct_zero,pulse,eval_sub,eval_mul,
    eval_C,eval_X,eval_one,coeff_sub,coeff_C_mul,coeff_X,coeff_one,numerator]
  simp only [ite_true,ite_eq_right one_ne_zero]
  linear_combination dark_product_slope a b y s

def nextFactor (s t : Side) :=
  numerator a b y a s * residue a (direct t) -
    numerator a b y b s * y^effective t * residue b (direct t)

lemma tree_slope (h : effective s = 0) (t : Side) :
    (y*b-a) * (treePulse a b y s t).coeff 1 =
      darkScale a b y s * sideScale a b y t * nextFactor a b y s t := by
  rw [treePulse,coeff_add,linear_product,linear_product,linear_product,eval_mul,
    bare_zero a b y h,bare_zero a b y h,selected_zero,unselected_zero,
    pulse,eval_sub,eval_mul,eval_C,eval_X,eval_one,nextFactor,sideScale]
  simp only [zero_mul,mul_zero,zero_add,add_zero]
  linear_combination
    (residue a (direct t) * (litScale a b y t * darkScale a b y t)) * centre_slope a b y h a -
    (y^effective t * residue b (direct t) * (litScale a b y t * darkScale a b y t)) *
      centre_slope a b y h b

theorem vanishing_centre (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0)
    (h : effective s = 0) :
    (deformation a b y s t).coeff (litCount s + litCount t) = 0 := by
  rw [positive_leading a b y hs ht,centreFactor,h,(bare_parts h).1]
  simp [residue]

theorem next_coefficient (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0)
    (h : effective s = 0) :
    (y*b-a) * (deformation a b y s t).coeff (litCount s + litCount t + 1) =
      y * (darkScale a b y s * sideScale a b y t * nextFactor a b y s t) := by
  rw [deformation_factor a b y hs ht,add_comm _ 1,coeff_X_pow_mul,coeff_C_mul,
    mul_left_comm,tree_slope a b y h]

def corrected (w : ℚ) (s : Side) :=
  w - Trunk.leaves s + (singleRows s).card - (y-1)*(singleLabels s:ℚ)/(y*b-a)

lemma clear_correction (hg : y*b-a ≠ 0) (w : ℚ) :
    numerator a b y w s = (y*b-a) * corrected a b y w s := by
  unfold numerator correction corrected
  field_simp
  ring

theorem cancellation_formula (hs : Trunk.leaves s ≠ 0) (ht : Trunk.leaves t ≠ 0)
    (h : effective s = 0) (hg : y*b-a ≠ 0) :
    (deformation a b y s t).coeff (litCount s + litCount t + 1) =
      y * darkScale a b y s * sideScale a b y t *
      (corrected a b y a s * residue a (direct t) -
        corrected a b y b s * y^effective t * residue b (direct t)) := by
  apply mul_left_cancel₀ hg
  rw [next_coefficient a b y hs ht h,nextFactor,clear_correction a b y hg,
    clear_correction a b y hg]
  ring

end D7.State
end
