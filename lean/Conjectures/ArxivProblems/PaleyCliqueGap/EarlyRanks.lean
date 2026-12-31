import Mathlib
import Conjectures.ArxivProblems.PaleyCliqueGap.DigitShifts
import Conjectures.ArxivProblems.PaleyCliqueGap.Specialization

/-! Evaluation of a block polynomial at a power of its first variable. -/

namespace PaleyMixed
open Polynomial Polynomial.Bivariate
variable {K : Type*} [Field K]

lemma eval_diagonal (P : K[X][Y]) (z : K) (a : ℕ) :
    P.evalEval z (z^a) = eval z (eval (X^a) P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [evalEval_add, eval_add, eval_add, hp, hq]
  | monomial i a => simp [evalEval,eval_monomial]

end PaleyMixed

/-! Contact with a rational graph, by clearing the leading coefficient
    in the coordinate of the graph. Here X stands for the argument and
    Y for its image, after swapping the original pair of variables. -/

noncomputable section
namespace PaleyMixed

open Polynomial Polynomial.Bivariate Finset

variable {K : Type*} [Field K] {A B : K[X]} {P : K[X][Y]} {a m : ℕ} {t u : K}

/-- Homogeneous evaluation of a bivariate polynomial on a graph. -/
def clearGraph (a : ℕ) (A B : K[X]) (P : K[X][Y]) : K[X] :=
  ∑ i ∈ P.support, P.coeff i * A^i * B^(a-i)

lemma clearGraph_mod (hP : P.natDegree ≤ a) (A B : K[X]) :
    C B * Y - C A ∣ C B ^ a * P - C (clearGraph a A B P) := by
  unfold clearGraph
  conv_rhs => lhs; rhs; rw [P.as_sum_support_C_mul_X_pow]
  rw [Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  have hi' := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hP
  have hc := dvd_mul_of_dvd_left (sub_dvd_pow_sub_pow (C B * Y) (C A) i)
    (C (P.coeff i) * C B^(a-i))
  rw [mul_pow, sub_mul] at hc
  rw [map_mul, map_mul, map_pow, map_pow]
  convert hc using 1
  rw [show C B ^ a * (C (P.coeff i) * Y ^ i) =
      (C B ^ i * Y ^ i) * (C (P.coeff i) * C B ^ (a-i)) by
    conv_lhs => rw [← Nat.add_sub_of_le hi',pow_add]
    ring]
  ring

lemma clearGraph_eval (hP : P.natDegree ≤ a) (h : A.eval u = t*B.eval u) :
    (clearGraph a A B P).eval u = eval u (eval (C t) P) * B.eval u ^ a := by
  conv_rhs => lhs; rhs; rw [eval_eq_sum, Polynomial.sum_def]
  rw [clearGraph, eval_finsetSum, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := (le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans hP
  simp only [eval_mul, eval_C, eval_pow, h, mul_pow, mul_assoc, ← pow_add,
    Nat.add_sub_of_le hi']

lemma graph_result (hB : B ≠ 0) (hP : P.natDegree ≤ a)
    (hdiv : C B * Y - C A ∣ C ((X-C u)^(m+1))*P - (Y-C (C t))^a) :
    (X-C u)^(m+1) * clearGraph a A B P = (A-C t*B)^a := by
  have hh : C B * Y - C A ∣ C B ^ a * (Y-C (C t))^a - C ((A-C t*B)^a) := by
    rw [← mul_pow, map_pow]
    have hap : C B * (Y-C (C t)) - C (A-C t * B) = C B * Y - C A := by
      rw [map_sub, map_mul]
      ring
    exact hap ▸ sub_dvd_pow_sub_pow (C B * (Y-C (C t))) (C (A-C t*B)) a
  have hd : C B * Y - C A ∣ C ((X-C u)^(m+1) * clearGraph a A B P - (A-C t*B)^a) := by
    rw [map_sub,map_mul]
    have h := dvd_sub (dvd_add (dvd_mul_of_dvd_right hdiv (C B^a)) hh)
      (dvd_mul_of_dvd_right (clearGraph_mod hP A B) (C ((X-C u)^(m+1))))
    convert h using 1
    ring
  by_contra hne
  have hl := natDegree_le_of_dvd hd (C_ne_zero.mpr (sub_ne_zero.mpr hne))
  rw [natDegree_C, natDegree_sub_eq_left_of_natDegree_lt (by
    rw [natDegree_C, natDegree_C_mul_X _ hB]
    decide), natDegree_C_mul_X _ hB] at hl
  omega


/-- One extra order of contact of the a-th powers already forces the
    first derivative to vanish. -/
lemma derivative_from_contact {G : K[X]}
    (hg : G.eval u = 0) (hd : (X-C u)^(a+1) ∣ G^a) :
    G.derivative.eval u = 0 := by
  obtain ⟨H,hH⟩ := (dvd_iff_isRoot.mpr hg : X-C u ∣ G)
  rw [hH,mul_pow,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero _))] at hd
  have hz : (H^a).eval u = 0 := dvd_iff_isRoot.mp hd
  rw [eval_pow] at hz
  have hh : H.eval u = 0 := by
    by_contra hne
    exact pow_ne_zero _ hne hz
  rw [hH, derivative_mul, eval_add, eval_mul, hh, mul_zero, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, zero_add]

/-- If the marked outer exponent is at least the inner exponent and
    the pointed multiplier vanishes at its center, the graph is horizontal
    at that mark. -/
theorem graph_contact (hB : B ≠ 0) (hc : IsCoprime A B)
    (ham : a ≤ m+1) (hP : P.natDegree ≤ a)
    (hz : eval u (eval (C t) P) = 0)
    (hdiv : C B * Y - C A ∣ C ((X-C u)^(m+1))*P - (Y-C (C t))^a) :
    B.eval u ≠ 0 ∧ A.eval u = t * B.eval u ∧
      A.derivative.eval u = t * B.derivative.eval u := by
  have h := graph_result hB hP hdiv
  have hv : (A-C t*B).eval u = 0 := by
    by_contra hn
    apply pow_ne_zero a hn
    rw [← eval_pow, ← h, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
      zero_pow (by omega), zero_mul]
  have hAB : A.eval u = t * B.eval u := by
    rwa [eval_sub, eval_mul, eval_C, sub_eq_zero] at hv
  have hb : B.eval u ≠ 0 := by
    intro h0
    obtain ⟨F,G,hFG⟩ := hc
    have hh := congrArg (eval u) hFG
    simp [hAB,h0] at hh
  have hclear : X-C u ∣ clearGraph a A B P := by
    apply dvd_iff_isRoot.mpr
    change (clearGraph a A B P).eval u = 0
    rw [clearGraph_eval hP hAB,hz,zero_mul]
  have hd : (X-C u)^(a+1) ∣ (A-C t*B)^a := by
    rw [← h,pow_succ]
    exact mul_dvd_mul (pow_dvd_pow _ ham) hclear
  have hder := derivative_from_contact hv hd
  rw [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C, sub_eq_zero] at hder
  exact ⟨hb,hAB,hder⟩


/-- A coprime graph with vanishing derivative at many distinct
    arguments has both formal derivatives zero. -/
lemma graph_derivatives {ι : Type*} [Fintype ι] {x w : ι → K} {d : ℕ}
    (hw : Function.Injective w) (hd : 2*d < Fintype.card ι)
    (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d) (hc : IsCoprime A B)
    (ha : ∀ i, A.eval (w i) = x i*B.eval (w i))
    (ha' : ∀ i, A.derivative.eval (w i) = x i*B.derivative.eval (w i)) :
    A.derivative = 0 ∧ B.derivative = 0 := by
  have hW : A.derivative * B = A * B.derivative := by
    apply sub_eq_zero.mp
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hw ?_ ?_
    · intro i
      rw [eval_sub, eval_mul, eval_mul, ha, ha']
      ring
    · apply lt_of_le_of_lt _ hd
      apply (natDegree_sub_le _ _).trans
      have hda := natDegree_derivative_le A
      have hdb := natDegree_derivative_le B
      exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
  constructor
  · apply dvd_derivative_iff.mp
    apply hc.dvd_of_dvd_mul_right
    rw [hW]
    exact dvd_mul_right _ _
  · apply dvd_derivative_iff.mp
    apply hc.symm.dvd_of_dvd_mul_left
    rw [← hW]
    exact dvd_mul_left _ _

lemma contract_graph {p d : ℕ} [CharP K p] [Fact p.Prime]
    (hd : A.natDegree ≤ d) (hA : A.derivative = 0) :
    (contract p A).natDegree ≤ d / p ∧ ∀ w : K, (contract p A).eval (w^p) = A.eval w := by
  have hp := (Fact.out : p.Prime).pos
  have he := expand_contract p hA hp.ne'
  constructor
  · rw [Nat.le_div_iff_mul_le hp, ← natDegree_expand, he]
    exact hd
  intro w
  rw [← eval_X_pow, ← eval_comp, ← expand_eq_comp_X_pow, he]

end PaleyMixed

/-! An irreducible component with inner degree one gives a rational graph.
    The vanishing of each pointed multiplier forces derivative contact. -/

noncomputable section
namespace PaleyMixed

open Polynomial Polynomial.Bivariate PaleyRows

variable {K ι : Type*} [Field K] {A B : K[X]} {F : K[X][Y]}
  {V : Submodule K K[X][Y]} {x w : ι → K} {a m d : ℕ}

lemma coprime_graph (hb : B ≠ 0) (hF : Irreducible (C B * Y - C A)) :
    IsCoprime A B := by
  apply IsRelPrime.isCoprime
  rintro G ⟨P,hP⟩ ⟨Q,hQ⟩
  have he : C B * Y - C A = C G * (C Q * Y - C P) := by
    rw [hQ, hP, map_mul, map_mul]
    ring
  rcases hF.isUnit_or_isUnit he with h | h
  · exact isUnit_C.mp h
  have hq : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hb)
  have hn := natDegree_eq_zero_of_isUnit h
  rw [natDegree_sub_eq_left_of_natDegree_lt (by
    rw [natDegree_C, natDegree_C_mul_X _ hq]
    decide), natDegree_C_mul_X _ hq] at hn
  omega

lemma graph_equation (hF : Irreducible F) (hf : xdeg F = 1) (hu : F.natDegree ≤ d) :
    ∃ A B : K[X], swap F = C B * Y - C A ∧ B ≠ 0 ∧ IsCoprime A B ∧
      A.natDegree ≤ d ∧ B.natDegree ≤ d := by
  let B := (swap F).coeff 1
  let A := -((swap F).coeff 0)
  have he : swap F = C B * Y - C A := by
    have h : (swap F).natDegree < 2 := Nat.lt_succ_of_le hf.le
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      pow_one, mul_one, A, B, map_neg, sub_neg_eq_add, add_comm] using
      (swap F).as_sum_range_C_mul_X_pow' h
  have hb : B ≠ 0 := by
    intro h
    rw [xdeg,he,h,map_zero,zero_mul,zero_sub,natDegree_neg,natDegree_C] at hf
    omega
  have hc : IsCoprime A B := by
    apply coprime_graph hb
    rw [← he]
    exact Irreducible.map swap hF
  have hd : xdeg (swap F) ≤ d := by rw [xdeg,swap_swap_apply]; exact hu
  refine ⟨A,B,he,hb,hc,?_,(xdeg_le_iff.mp hd) 1⟩
  rw [show A = -((swap F).coeff 0) from rfl, natDegree_neg]
  exact (xdeg_le_iff.mp hd) 0

/-- Stronger pointed data, including the multiplier and its vanishing. -/
def HasContact (V : Submodule K K[X][Y]) (x w : ι → K) (a m : ℕ) : Prop :=
  ∀ i, ∃ L : K[X][Y], xdeg L ≤ a ∧ L.evalEval (x i) (w i) = 0 ∧
    (Y-CC (w i))^m * ((Y-CC (w i))^(m+1) * L - C ((X-C (x i))^a)) ∈ V

lemma swapped_eval (L : K[X][Y]) (t u : K) :
    eval u (eval (C t) (swap L)) = L.evalEval t u := by
  have h := aevalAeval_swap u t L
  rw [coe_aevalAeval_eq_evalEval, coe_aevalAeval_eq_evalEval] at h
  exact h

lemma swapped_pointed {L : K[X][Y]} {u t : K}
    (he : swap F = C B * Y - C A) (hF : Irreducible F) (hf : xdeg F = 1)
    (hd : F ∣ (Y-CC u)^m * ((Y-CC u)^(m+1)*L - C ((X-C t)^a))) :
    C B * Y - C A ∣ C ((X-C u)^(m+1))*swap L - (Y-C (C t))^a := by
  have hn : ¬ F ∣ (Y-CC u)^m := by
    intro h
    have hdiv := map_dvd swap (hF.prime.dvd_of_dvd_pow h)
    rw [map_sub, swap_Y, CC, swap_C_C, ← map_sub C] at hdiv
    have hl := natDegree_le_of_dvd hdiv (C_ne_zero.mpr (X_sub_C_ne_zero _))
    rw [natDegree_C] at hl
    rw [xdeg] at hf
    omega
  have h := map_dvd swap ((hF.prime.dvd_or_dvd hd).resolve_left hn)
  rw [he, map_sub, map_mul, map_pow, map_sub, swap_Y, CC, swap_C_C,
    ← map_sub C, ← map_pow C, swap_C, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C] at h
  exact h


/-- The graph contained in every row has horizontal tangent at every mark. -/
theorem horizontal_graph [Fintype ι] (hF : Irreducible F) (hf : xdeg F = 1)
    (hD : F.natDegree ≤ d) (hw : Function.Injective w) (hN : 2*d < Fintype.card ι)
    (hpt : HasContact V x w a m) (ham : a ≤ m+1)
    (hdiv : ∀ P ∈ V, F ∣ P) :
    ∃ A B : K[X], A.natDegree ≤ d ∧ B.natDegree ≤ d ∧
      (∀ i, B.eval (w i) ≠ 0) ∧ (∀ i, A.eval (w i) = x i * B.eval (w i)) ∧
      A.derivative = 0 ∧ B.derivative = 0 := by
  obtain ⟨A,B,he,hb,hc,hA,hB⟩ := graph_equation hF hf hD
  have hh (i : ι) : B.eval (w i) ≠ 0 ∧ A.eval (w i) = x i * B.eval (w i) ∧
      A.derivative.eval (w i) = x i * B.derivative.eval (w i) := by
    obtain ⟨L,hl,hl',hr⟩ := hpt i
    exact graph_contact hb hc ham (P := swap L) hl ((swapped_eval _ _ _).trans hl')
      (swapped_pointed he hF hf (hdiv _ hr))
  exact ⟨A,B,hA,hB,fun i ↦ (hh i).1,fun i ↦ (hh i).2.1,
    graph_derivatives hw hN hA hB hc (fun i ↦ (hh i).2.1) (fun i ↦ (hh i).2.2)⟩

/-- Contract a horizontal graph by one digit in characteristic p. -/
theorem contracted_graph {p : ℕ} [CharP K p] [Fact p.Prime] [Fintype ι]
    (hF : Irreducible F) (hf : xdeg F = 1)
    (hD : F.natDegree ≤ d) (hw : Function.Injective w) (hN : 2*d < Fintype.card ι)
    (hpt : HasContact V x w a m) (ham : a ≤ m+1)
    (hdiv : ∀ P ∈ V, F ∣ P) :
    ∃ A B : K[X], A.natDegree ≤ d/p ∧ B.natDegree ≤ d/p ∧
      (∀ i, B.eval (w i^p) ≠ 0) ∧ (∀ i, A.eval (w i^p) = x i * B.eval (w i^p)) := by
  obtain ⟨A,B,hA,hB,hb,he,ha',hb'⟩ := horizontal_graph hF hf hD hw hN hpt ham hdiv
  obtain ⟨hdA,hA'⟩ := contract_graph (p := p) hA ha'
  obtain ⟨hdB,hB'⟩ := contract_graph (p := p) hB hb'
  refine ⟨_,_,hdA,hdB,fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [hB']
    exact hb i
  · rw [hA',hB']
    exact he i

end PaleyMixed

/-! Extracting the unique positive-inner-degree component of a linear row. -/

noncomputable section
namespace PaleyMixed

open Polynomial Polynomial.Bivariate Finset PaleyRows

variable {K ι : Type*} [Field K] {A : K[X][Y]}

lemma linear_component (hA : xdeg A = 1) :
    ∃ F : K[X][Y], Irreducible F ∧ xdeg F = 1 ∧ F ∣ A := by
  classical
  induction A using WfDvdMonoid.induction_on_irreducible with
  | zero => simp [xdeg] at hA
  | unit U hu =>
    have h : xdeg U = 0 := natDegree_eq_zero_of_isUnit (hu.map swap)
    omega
  | mul A F ha hf ih =>
    rw [xdeg_mul hf.ne_zero ha] at hA
    by_cases h : xdeg F = 1
    · exact ⟨F,hf,h,dvd_mul_right _ _⟩
    obtain ⟨P,hp,hdeg,hd⟩ := ih (by omega)
    exact ⟨P,hp,hdeg,dvd_mul_of_dvd_right hd _⟩

theorem degree_one_factor [Fintype ι] {x y : ι → K} {D : ℕ}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hN : D+1 < Fintype.card ι) (hne : A ≠ 0) (hA : xdeg A = 1)
    (hd : A.natDegree ≤ D) (hv : ∀ i, A.evalEval (x i) (y i) = 0) :
    ∃ F : K[X][Y], Irreducible F ∧ xdeg F = 1 ∧ 0 < F.natDegree ∧ F ∣ A ∧
      Fintype.card ι + F.natDegree ≤ (rowZeros univ x y F).card + D := by
  classical
  obtain ⟨F,hF,hxF,G,rfl⟩ := linear_component hA
  have hG : G ≠ 0 := right_ne_zero_of_mul hne
  rw [xdeg_mul hF.ne_zero hG] at hA
  rw [natDegree_mul hF.ne_zero hG] at hd
  have hsub : univ ⊆ rowZeros univ x y F ∪ rowZeros univ x y G := by
    intro i hi
    have h := hv i
    rw [evalEval_mul, mul_eq_zero] at h
    exact mem_union.mpr (h.imp (fun h ↦ mem_rowZeros.mpr ⟨hi,h⟩)
      (fun h ↦ mem_rowZeros.mpr ⟨hi,h⟩))
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_univ] at hc
  have hcG := card_rowZeros_y (S := univ) (x := x) hy.injOn hG (by omega)
  refine ⟨F,hF,hxF,?_,dvd_mul_right _ _,by omega⟩
  by_contra! h0
  have hcF := card_rowZeros_x (S := univ) (y := y) hx.injOn hF.ne_zero (by omega)
  omega

end PaleyMixed

/-! A linear element of the reduced basis forces a common graph when
    the remaining degrees are small enough. -/

noncomputable section
namespace PaleyMixed

open Polynomial Polynomial.Bivariate Finset Module PaleyRows

variable {K ι : Type*} [Field K] [Fintype ι]
  {x y : ι → K} {V : Submodule K K[X][Y]} {r M D E : ℕ}

lemma short_degrees {f : Fin r → ℕ} (hpos : ∀ i, 0 < f i)
    (hs : ∑ i, f i < 2*r) (he : (∑ i, f i)+1 ≤ r+E) :
    (∃ i, f i = 1) ∧ ∀ i, f i ≤ E := by
  constructor
  · by_contra! h
    have hh : ∀ i, 2 ≤ f i := fun i ↦ by have := h i; have := hpos i; omega
    have hlo := sum_le_sum (s := univ) (fun i _ ↦ hh i)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlo
    omega
  intro i
  have hh := sum_le_sum (s := univ.erase i) (f := fun _ ↦ 1) (g := f) (fun j _ ↦ hpos j)
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    smul_eq_mul,mul_one] at hh
  rw [← add_sum_erase univ f (mem_univ i)] at he
  omega

lemma no_constant_marked (hy : Function.Injective y) (hN : D < Fintype.card ι)
    {P : K[X][Y]} (hd : P.natDegree ≤ D)
    (hv : ∀ i, P.evalEval (x i) (y i) = 0) (hc : xdeg P = 0) : P = 0 := by
  by_contra hn
  have hh := card_rowZeros_y (S := univ) (x := x) hy.injOn hn hc
  have he : univ ⊆ rowZeros univ x y P := fun i hi ↦ mem_rowZeros.mpr ⟨hi,hv i⟩
  have ht := (card_le_card he).trans hh
  rw [card_univ] at ht
  omega

lemma graph_divides_short {F R : K[X][Y]}
    (hx : Function.Injective x) (hF : Irreducible F)
    (hf : xdeg F = 1) (hu : 0 < F.natDegree) (hud : F.natDegree ≤ D)
    (hcnt : Fintype.card ι + F.natDegree ≤ (rowZeros univ x y F).card + D)
    (hE : 0 < E) (hN : (E+1)*D < Fintype.card ι)
    (hr : xdeg R ≤ E) (hd : R.natDegree ≤ D)
    (hv : ∀ i, R.evalEval (x i) (y i) = 0) : F ∣ R := by
  apply PaleyCurve.divides_of_many (s := rowZeros univ x y F) (x := x) (y := y)
    hF hu.ne' hx.injOn (fun _ hi ↦ (mem_rowZeros.mp hi).2) (fun i _ ↦ hv i)
  change F.natDegree * xdeg R + R.natDegree * xdeg F < _
  rw [hf, mul_one]
  have hmul := Nat.mul_le_mul_left F.natDegree hr
  have hinc : F.natDegree * E + D ≤ F.natDegree + D * E := by
    nlinarith [Nat.mul_le_mul_right (E-1) hud]
  rw [Nat.add_mul,one_mul,Nat.mul_comm E] at hN
  omega


/-- The low height forces an irreducible graph in every generator.
    Dividing all basis rows by the same graph improves its degree bound. -/
theorem common_graph [Module.Finite K V] (hx : Function.Injective x)
    (hy : Function.Injective y) (hN : D+1 < Fintype.card ι)
    (hM : ∀ P ∈ V, xdeg P ≤ M)
    (hD : ∀ P ∈ rowModule V, P.natDegree ≤ D ∧ ∀ i, P.evalEval (x i) (y i) = 0)
    (hsmall : (M+1)*rowRank V < finrank K V + 2*rowRank V)
    (he : (M+1)*rowRank V + 1 ≤ finrank K V + rowRank V + E)
    (hE : 0 < E) (hN' : (E+1)*D < Fintype.card ι) :
    ∃ F : K[X][Y], Irreducible F ∧ xdeg F = 1 ∧
      F.natDegree + rowRank V ≤ D+1 ∧ (∀ P ∈ V, F ∣ P) := by
  obtain ⟨b,hli,_,hs,_,hh⟩ := reduced_rows V hM
  have hdb (i) := hD _ (row_mem hs i)
  have hpos (i) : 0 < xdeg (b i) := Nat.pos_of_ne_zero fun hc ↦
    hli.ne_zero i (no_constant_marked hy (by omega) (hdb i).1 (hdb i).2 hc)
  obtain ⟨⟨i,hi⟩,hE'⟩ := short_degrees (E := E) hpos (by omega) (by omega)
  obtain ⟨F,hF,hf,hu,hdiv,hcnt⟩ :=
    degree_one_factor hx hy hN (hli.ne_zero i) hi (hdb i).1 (hdb i).2
  have hud := (natDegree_le_of_dvd hdiv (hli.ne_zero i)).trans (hdb i).1
  have hd (j) : F ∣ b j :=
    graph_divides_short hx hF hf hu hud hcnt hE hN' (hE' j) (hdb j).1 (hdb j).2
  have hr := Nat.zero_lt_of_lt i.isLt
  refine ⟨F,hF,hf,factor_rank_bound hr hli (fun j ↦ (hdb j).1) hF.ne_zero hd,?_⟩
  intro P hP
  apply dvd_span hd
  rw [hs]
  exact Submodule.subset_span hP

end PaleyMixed

/-! Concentration of reduced degrees at one gives a graph with
    derivative contact, and hence a fractional linear agreement. -/

noncomputable section
namespace PaleyMixed

open Polynomial Polynomial.Bivariate Module PaleyRows

variable {K ι : Type*} [Field K] [Fintype ι] {x : ι → K} {p j e a m M D E u : ℕ}
  [Fact p.Prime] [CharP K p] {V : Submodule K K[X][Y]} [Module.Finite K V]

/-- ShiftProof §3. The short rows force a fractional linear relation
    on all marks. -/
theorem short_implies_mobius (hje : j+1 ≤ e) (hx : Function.Injective x)
    (hfix : ∀ i, x i^(p^(e+e)) = x i)
    (hpt : HasContact V x (fun i ↦ x i^(p^j)) a m) (ham : a ≤ m+1)
    (hN : D+1 < Fintype.card ι) (hM : ∀ P ∈ V, xdeg P ≤ M)
    (hD : ∀ P ∈ rowModule V, P.natDegree ≤ D ∧ ∀ i, P.evalEval (x i) (x i^(p^j)) = 0)
    (hsmall : (M+1)*rowRank V < finrank K V + 2*rowRank V)
    (he : (M+1)*rowRank V + 1 ≤ finrank K V + rowRank V + E)
    (hE : 0 < E) (hN' : (E+1)*D < Fintype.card ι)
    (hu : D+1 ≤ rowRank V + u) (hU : 2*u < Fintype.card ι)
    (hub : u/p < p^(e-(j+1)+1))
    (hN'' : u/p*(u/p) + p^(e-(j+1))*p^(e-(j+1)) < Fintype.card ι) :
    HasMobius x (p^e) := by
  have hw : Function.Injective fun i ↦ x i^(p^j) :=
    (iterateFrobenius K p j).injective.comp hx
  obtain ⟨F,hF,hf,hd,hdiv⟩ := common_graph hx hw hN hM hD hsmall he hE hN'
  obtain ⟨A,B,hA,hB,hb,h⟩ :=
    contracted_graph (p := p) hF hf (by omega : F.natDegree ≤ u) hw hU hpt ham hdiv
  apply inverse_power hje hx hfix hA hB _ _ hub hN''
  · intro i
    rw [pow_succ, pow_mul]
    exact hb i
  · intro i
    rw [pow_succ, pow_mul]
    exact h i

end PaleyMixed

/-! Strong pointed data for the actual shifted space of signed digit pairs. -/

noncomputable section
namespace PaleyMixed

open Polynomial Polynomial.Bivariate PaleyRows PaleyShift PaleyDigits

variable {K : Type*} [Field K] {p j e d : ℕ} [CharP K p] [Fact p.Prime]

theorem contact_stage {ι : Type*} [Fintype ι] {x ε : ι → K} {A B : I p d → K[X]}
    (hp : 3 ≤ p) (hd : 2*d = p^e+1) (hj : 1 ≤ j) (hje : j ≤ e)
    (hx : Function.Injective x) (hs : d < Fintype.card ι)
    (hxy : ∀ i j, (x i - x j)^d = ε i * ε j * (x i^(p^e) - x j^(p^e))^d)
    (hA : ∀ i, (A i).support ⊆ J p d) (hB : ∀ i, (B i).support ⊆ J p d)
    (ha : ∀ i z, (A i).eval (x z) = ε z * (x z^(p^e)) ^ i.val)
    (hab : ∀ i z, (B i).eval (x z) = x z^(p^e) * (A i).eval (x z)) :
    HasContact (stage (pairs (p^e) A B) p j) x (fun i ↦ x i^(p^j))
      ((p^j+1)/2) ((p^(e-j)-1)/2) := by
  intro t
  obtain ⟨L,hL,heL,hr,_,_,_,_⟩ := pointed_factors hp hd hj hje hx hs hxy hA hB ha hab t
  have hm := mem_shifts hr (Nat.zero_le (budget p j))
  rw [mulX_zero, LinearMap.id_apply] at hm
  refine ⟨blocks (p^j) L,?_,?_,hm⟩
  · exact xdeg_blocks_le (fun i hi ↦ (slot_bounds hp hd hj hje (Or.inl (hL hi))).1)
  · have hq : 3 ≤ p^e := hp.trans (Nat.le_self_pow (by omega) _)
    rw [eval_diagonal, blocks_eval, heL, sub_self, zero_pow (by omega), mul_zero]

end PaleyMixed

/-! The rank gains at 81, 625 and 343 from the degree-one obstruction. -/

noncomputable section
namespace PaleyMixed

open Polynomial Polynomial.Bivariate Module PaleyRows PaleyDigits PaleyShift

variable {K ι : Type*} [Field K] [Fintype ι] {x : ι → K}
  {p e j d a m r s E u : ℕ} {W : Submodule K K[X]} [Module.Finite K W]

/-- The common numeric interface for the three exceptional penultimate ranks. -/
theorem graph_rank_gain [Fact p.Prime] [CharP K p] (hp : 3 ≤ p)
    (hd : 2*d = p^e+1) (hj : 1 ≤ j) (hje : j+1 ≤ e)
    (hx : Function.Injective x) (hfix : ∀ i, x i^(p^(e+e)) = x i)
    (hS : Supported W p e d) (hv : ∀ P ∈ W, ∀ i, P.eval (x i) = 0)
    (hpt : HasContact (stage W p j) x (fun i ↦ x i^(p^j)) a m) (ham : a ≤ m+1)
    (hnm : ¬ HasMobius x (p^e))
    (hr : r ≤ rowRank (stage W p j)) (hs : s ≤ finrank K (stage W p j))
    (hsmall : (bound p j+1)*r < s + 2*r)
    (he : (bound p j+1)*r+1 ≤ s+r+E) (hE : 0 < E)
    (hN : cap (p^(e-j))+1 < Fintype.card ι)
    (hN' : (E+1)*cap (p^(e-j)) < Fintype.card ι)
    (hu : cap (p^(e-j))+1 ≤ r+u) (hU : 2*u < Fintype.card ι)
    (hub : u/p < p^(e-(j+1)+1))
    (hN'' : u/p*(u/p) + p^(e-(j+1))*p^(e-(j+1)) < Fintype.card ι) :
    r+1 ≤ rowRank (stage W p j) := by
  by_contra! hlow
  have heq : rowRank (stage W p j) = r := by omega
  apply hnm
  have hM := stage_xdeg hp hd hS hj (show j ≤ e by omega)
  refine short_implies_mobius hje hx hfix hpt ham hN hM ?_ ?_ ?_ hE hN' ?_ hU hub hN''
  · intro P hP
    obtain ⟨hy,hv'⟩ := stage_row hp hd hS hv hj (by omega : j ≤ e) hP
    refine ⟨hy,fun i ↦ ?_⟩
    rw [eval_diagonal]
    exact hv' i
  · rw [heq]
    omega
  · rw [heq]
    omega
  · rwa [heq]


theorem rank_81 [CharP K 3] (hd : 2*d = 3^4+1)
    (hx : Function.Injective x) (hfix : ∀ i, x i^(3^(4+4)) = x i)
    (hS : Supported W 3 4 d) (hv : ∀ P ∈ W, ∀ i, P.eval (x i) = 0)
    (hpt : HasContact (stage W 3 2) x (fun i ↦ x i^(3^2)) ((3^2+1)/2) ((3^(4-2)-1)/2))
    (L : Ladder 3 4 (fun j ↦ finrank K (stage W 3 j)) (fun j ↦ rowRank (stage W 3 j)))
    (h1 : 20 ≤ finrank K (stage W 3 1))
    (hN : 43 ≤ Fintype.card ι) (hnm : ¬ HasMobius x (3^4)) :
    5 ≤ rowRank (stage W 3 2) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hs : 20 ≤ finrank K (stage W 3 2) := by
    have hg := L.grow 1 le_rfl (by decide)
    norm_num [spare,bound,budget] at hg
    exact h1.trans hg
  have hr : 4 ≤ rowRank (stage W 3 2) := by
    have h := L.rank 2 (by decide) (by decide)
    norm_num [bound,budget] at h
    omega
  apply graph_rank_gain (E := 1) (u := 10) (by decide) hd (by decide) (by decide)
    hx hfix hS hv hpt (by decide) hnm hr hs
  all_goals norm_num [bound,budget,cap]
  all_goals omega

theorem rank_625 [CharP K 5] (hd : 2*d = 5^4+1)
    (hx : Function.Injective x) (hfix : ∀ i, x i^(5^(4+4)) = x i)
    (hS : Supported W 5 4 d) (hv : ∀ P ∈ W, ∀ i, P.eval (x i) = 0)
    (hpt : HasContact (stage W 5 2) x (fun i ↦ x i^(5^2)) ((5^2+1)/2) ((5^(4-2)-1)/2))
    (L : Ladder 5 4 (fun j ↦ finrank K (stage W 5 j)) (fun j ↦ rowRank (stage W 5 j)))
    (hN : 315 ≤ Fintype.card ι) (hnm : ¬ HasMobius x (5^4)) :
    9 ≤ rowRank (stage W 5 2) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hs : 108 ≤ finrank K (stage W 5 2) := by
    exact L.second (by decide) (by decide)
  have hr : 8 ≤ rowRank (stage W 5 2) := by
    have h := L.rank 2 (by decide) (by decide)
    norm_num [bound,budget] at h
    omega
  apply graph_rank_gain (E := 5) (u := 30) (by decide) hd (by decide) (by decide)
    hx hfix hS hv hpt (by decide) hnm hr hs
  all_goals norm_num [bound,budget,cap]
  all_goals omega

theorem rank_343 [CharP K 7] (hd : 2*d = 7^3+1)
    (hx : Function.Injective x) (hfix : ∀ i, x i^(7^(3+3)) = x i)
    (hS : Supported W 7 3 d) (hv : ∀ P ∈ W, ∀ i, P.eval (x i) = 0)
    (hpt : HasContact (stage W 7 1) x (fun i ↦ x i^(7^1)) ((7^1+1)/2) ((7^(3-1)-1)/2))
    (L : Ladder 7 3 (fun j ↦ finrank K (stage W 7 j)) (fun j ↦ rowRank (stage W 7 j)))
    (hN : 175 ≤ Fintype.card ι) (hnm : ¬ HasMobius x (7^3)) :
    17 ≤ rowRank (stage W 7 1) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hs : 64 ≤ finrank K (stage W 7 1) := by
    exact L.first
  have hr : 16 ≤ rowRank (stage W 7 1) := by
    have h := L.rank 1 (by decide) (by decide)
    norm_num [bound,budget] at h
    omega
  apply graph_rank_gain (E := 1) (u := 58) (by decide) hd (by decide) (by decide)
    hx hfix hS hv hpt (by decide) hnm hr hs
  all_goals norm_num [bound,budget,cap]
  all_goals omega

end PaleyMixed

/-! The penultimate mixed-factor bound and the rank gain at p = 5. -/

noncomputable section
namespace PaleyMixed

open Polynomial Polynomial.Bivariate Finset Module PaleyRows PaleyDigits PaleyShift

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
  {x : ι → K} {p j e d M D u b m n : ℕ}

/-- The height bound after ruling out mixed factors at one stage. -/
theorem mixed_penultimate [Fact p.Prime] [CharP K p]
    {V : Submodule K K[X][Y]} [Module.Finite K V] (hje : j ≤ e)
    (hx : Function.Injective x) (hfix : ∀ i, x i^(p^(e+e)) = x i)
    (hpt : HasPointed V x (p^j) b m)
    (hr : 2 ≤ rowRank V) (hM : ∀ P ∈ V, xdeg P ≤ M)
    (hD : ∀ P ∈ V, P.natDegree ≤ D ∧ ∀ i, eval (x i) (eval (X^(p^j)) P) = 0)
    (hDN : D < Fintype.card ι) (hMj : M < p^j) (hDu : D+1 ≤ rowRank V + u)
    (hub : u < p^(e-j+1))
    (hN : u*u + p^(e-j)*p^(e-j) + u < Fintype.card ι)
    (hN' : u*p^(j-1)+1 + u < Fintype.card ι)
    (hnm : ∀ T : Finset ι, Fintype.card ι ≤ T.card+u →
      ¬ HasMobius (fun i : T ↦ x i.val) (p^e)) :
    Fintype.card ι + D * finrank K V ≤ D * ((M+1)*rowRank V) := by
  classical
  let S := univ.image x
  have hc : S.card = Fintype.card ι := (card_image_of_injective _ hx).trans card_univ
  have h0 := no_mixed hje hx hfix hpt (by omega) hM
    (fun P hP ↦ (hD P hP).1) hMj hDu hub hN hN' hnm
  have hg : Function.Injective fun z : K ↦ z^(p^j) := (iterateFrobenius K p j).injective
  rw [← hc]
  apply mixed_height_bound V S (by omega) _ hg hr hM (fun P hP ↦ (hD P hP).1) _ h0
  rintro _ hz P hP
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  rw [eval_diagonal]
  exact (hD P hP).2 i


variable [CharP K 5] {W : Submodule K K[X]} [Module.Finite K W]

/-- The dimension ladder at p=5, e≥5 gains its ninth independent
    penultimate row. -/
theorem five_rank_gain (hd : 2*d = 5^(n+5)+1)
    (hx : Function.Injective x) (hfix : ∀ i, x i^(5^((n+5)+(n+5))) = x i)
    (hS : Supported W 5 (n+5) d) (hv : ∀ P ∈ W, ∀ i, P.eval (x i) = 0)
    (hpt : HasPointed (stage W 5 (n+3)) x (5^(n+3)) b m)
    (L : Ladder 5 (n+5) (fun j ↦ finrank K (stage W 5 j)) (fun j ↦ rowRank (stage W 5 j)))
    (hN : 5^(n+5) < 2*Fintype.card ι)
    (hnm : ∀ T : Finset ι, Fintype.card ι ≤ T.card+30 →
      ¬ HasMobius (fun i : T ↦ x i.val) (5^(n+5))) :
    9 ≤ rowRank (stage W 5 (n+3)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp : 3 ≤ 5 := by decide
  have hj : 1 ≤ n+3 := by omega
  have hje : n+3 ≤ n+5 := by omega
  apply L.five_rank hN
  intro hr
  have hY (P) (hP : P ∈ stage W 5 (n+3)) :=
    stage_row hp hd hS hv hj hje (P := P) (Submodule.subset_span hP)
  rw [pow_add] at hN
  have hpos : 0 < 5^n := by positivity
  have he : n+5-(n+3) = 2 := by omega
  have hM := stage_xdeg hp hd hS hj hje
  refine mixed_penultimate (u := 30) (D := 37) hje hx hfix hpt (by omega)
    hM ?_ (by norm_num at hN; omega) (bound_lt hp hj) (by omega)
    (by rw [he]; decide) ?_ ?_ hnm
  · intro P hP
    have hh := hY P hP
    rw [he] at hh
    exact hh
  · rw [he]
    norm_num at hN ⊢
    omega
  · rw [show n+3-1 = n+2 by omega,pow_add]
    norm_num at hN ⊢
    omega

end PaleyMixed

/-! Consolidating the height budgets at the last digit. -/

namespace PaleyMixed

open PaleyShift

variable {p e N : ℕ} [Fact p.Prime] {D R : ℕ → ℕ}

theorem select_bound (hp : 3 ≤ p) (he : 3 ≤ e)
    (hq : 81 ≤ p^e) (hq' : p^e ≠ 125)
    (hN : p^e+5 ≤ 2*N) (hN' : p^e % 4 = 3 → p^e+7 ≤ 2*N)
    (L : Ladder p e D R) (hthree : p=3 → 5*2^(e-2) ≤ D 1)
    (h81 : p=3 → e=4 → 5 ≤ R 2) (h343 : p=7 → e=3 → 17 ≤ R 1)
    (h625 : p=5 → e=4 → 9 ≤ R 2)
    (hfive : p=5 → ∀ n, e=n+5 → 9 ≤ R (n+3)) :
    ∃ H₀, GoodBound ((p+1)/2) (p^(e-1)) N (D (e-1)) (bound p (e-1)+1) H₀ ∧
      (p^e=81 → H₀≤1) ∧ (p^e=343 → H₀≤14) := by
  have hhalf : p^e < 2*N := by omega
  have hp' : p = 3 ∨ p = 5 ∨ p = 7 ∨ 11 ≤ p := by
    by_cases h : 11 ≤ p
    · exact Or.inr (Or.inr (Or.inr h))
    have hh : p.Prime := Fact.out
    interval_cases p <;> first | decide | norm_num at hh
  rcases hp' with rfl|rfl|rfl|hlarge
  · have h4 : 4 ≤ e := by
      by_contra! h
      have he3 : e=3 := by omega
      norm_num [he3] at hq
    by_cases he4 : e=4
    · subst e
      exact ⟨1,L.good_3_4 (by norm_num at hN; omega) (hthree rfl) (h81 rfl rfl),
        fun _ ↦ le_rfl,fun _ ↦ by decide⟩
    by_cases he5 : e=5
    · subst e
      have h := hN' (by decide)
      exact ⟨8,L.good_3_5 (by norm_num at h; omega) (hthree rfl),
        by decide,by decide⟩
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 6 ≤ e by omega)
    rw [Nat.add_comm] at hn
    subst e
    have hbig : 343 < 3^(n+6) := (show 343 < 3^6 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨16*3^n,L.good_3_6 hhalf (hthree rfl),by omega,by omega⟩
  · have h4 : 4 ≤ e := by
      by_contra! h
      have he3 : e=3 := by omega
      norm_num [he3] at hq'
    have hbig : 343 < 5^e := (show 343 < 5^4 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) h4)
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h4
    rw [Nat.add_comm] at hn
    subst e
    have h9 : 9 ≤ R (n+2) := by
      cases n with
      | zero => exact h625 rfl rfl
      | succ n => exact hfive rfl n rfl
    exact ⟨27*5^n,L.good_5_4 hhalf h9,by omega,by omega⟩
  · by_cases he3 : e=3
    · subst e
      have h := hN' (by decide)
      exact ⟨14,L.good_7_3 (by norm_num at h; omega) (h343 rfl rfl),by decide,by decide⟩
    have h4 : 4 ≤ e := by omega
    have hbig : 343 < 7^e := (show 343 < 7^4 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) h4)
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h4
    rw [Nat.add_comm] at hn
    subst e
    exact ⟨102*7^n,L.good_7_4 hhalf,by omega,by omega⟩
  · have hbig : 343 < p^e := (show 343 < 11^3 by decide).trans_le
      ((Nat.pow_le_pow_left hlarge _).trans (Nat.pow_le_pow_right (by omega) he))
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le he
    rw [Nat.add_comm] at hn
    subst e
    exact ⟨((p+1)/2)^2 * p^n,L.large hlarge hhalf,by omega,by omega⟩

end PaleyMixed

/-! The complete last-stage height budget for signed marked digit pairs. -/

noncomputable section
namespace PaleyMixed

open Polynomial Module PaleyDigits PaleyRows PaleyShift

variable {K ι : Type*} [Field K] [Fintype ι]
  {p e d : ℕ} [Fact p.Prime] [CharP K p] {x ε : ι → K} {A B : I p d → K[X]}

/-- Uniform aggregate, including the two tighter height allowances at
    81 and 343. The larger exceptional base-five powers use the
    no-agreement hypothesis after losing at most thirty marks. -/
theorem aggregate_bound (hp : 3 ≤ p) (he : 3 ≤ e)
    (hq : 81 ≤ p^e) (hq' : p^e ≠ 125) (hd : 2*d = p^e+1)
    (hN : p^e+5 ≤ 2*Fintype.card ι)
    (hN' : p^e % 4 = 3 → p^e+7 ≤ 2*Fintype.card ι)
    (hx : Function.Injective x) (hfix : ∀ i, x i^(p^(e+e)) = x i)
    (hxy : ∀ i j, (x i - x j)^d = ε i * ε j * (x i^(p^e) - x j^(p^e))^d)
    (hA : ∀ i, (A i).support ⊆ J p d) (hB : ∀ i, (B i).support ⊆ J p d)
    (ha : ∀ i z, (A i).eval (x z) = ε z * (x z^(p^e)) ^ i.val)
    (hab : ∀ i z, (B i).eval (x z) = x z^(p^e) * (A i).eval (x z))
    (L : Ladder p e (fun j ↦ finrank K (stage (pairs (p^e) A B) p j))
      (fun j ↦ rowRank (stage (pairs (p^e) A B) p j)))
    (hthree : p=3 → 5*2^(e-2) ≤ finrank K (stage (pairs (p^e) A B) p 1))
    (hnm : ¬ HasMobius x (p^e))
    (hnm' : p=5 → 5 ≤ e → ∀ T : Finset ι, Fintype.card ι ≤ T.card+30 →
      ¬ HasMobius (fun i : T ↦ x i.val) (p^e)) :
    ∃ H₀, GoodBound ((p+1)/2) (p^(e-1)) (Fintype.card ι)
      (finrank K (stage (pairs (p^e) A B) p (e-1))) (bound p (e-1)+1) H₀ ∧
      (p^e=81 → H₀≤1) ∧ (p^e=343 → H₀≤14) := by
  have hS := pairs_supported (e := e) hA hB
  have hv := pairs_vanish hab
  have hs : d < Fintype.card ι := by omega
  have hct (j : ℕ) (hj : 1 ≤ j) (hje : j ≤ e) :=
    contact_stage hp hd hj hje hx hs hxy hA hB ha hab
  refine select_bound hp he hq hq' hN hN' L hthree ?_ ?_ ?_ ?_
  · rintro rfl rfl
    apply rank_81 hd hx hfix hS hv (hct 2 (by decide) (by decide)) L (hthree rfl) _ hnm
    norm_num at hN
    omega
  · rintro rfl rfl
    apply rank_343 hd hx hfix hS hv (hct 1 (by decide) (by decide)) L _ hnm
    have h := hN' (by decide)
    norm_num at h
    omega
  · rintro rfl rfl
    apply rank_625 hd hx hfix hS hv (hct 2 (by decide) (by decide)) L _ hnm
    norm_num at hN
    omega
  · rintro rfl n rfl
    have hpt := pointed_shifts hp hd (by omega : 1 ≤ n+3) (by omega)
      hx hs hxy hA hB ha hab (budget 5 (n+3))
    exact five_rank_gain hd hx hfix hS hv hpt L (by omega) (hnm' rfl (by omega))

end PaleyMixed
