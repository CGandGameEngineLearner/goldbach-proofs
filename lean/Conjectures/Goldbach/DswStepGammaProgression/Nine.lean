import Conjectures.Goldbach.DswStepGammaProgression.Characters
import Conjectures.Goldbach.DswStepGammaProgression.FactorSieve

/- Data -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical

namespace GammaProg
open RH

variable {K : Type} [Field K]

def mu (F : K[X]) : ℝ :=
  if Squarefree F then (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0

variable [Fintype K] [DecidableEq K]

def G (d : ℕ) (Y : K[X]) := ∑ J ∈ (mon d).filter (fun J => J ∣ Y), mu (Y / J)

def unitsAt (g : K[X]) := (mon g.natDegree).filter (fun Y => IsCoprime Y g)

def phi (g : K[X]) := (unitsAt g).card

def total (n d : ℕ) (g : K[X]) :=
  ∑ Y ∈ (mon n).filter (fun Y => IsCoprime Y g), G d Y

def mean (n d : ℕ) (g : K[X]) := total n d g / (phi g : ℝ)

def prog (n d : ℕ) (g a : K[X]) :=
  ∑ Y ∈ (mon n).filter (fun Y => g ∣ Y - a), G d Y

def budget (q : ℝ) (n m d : ℕ) := 2 * ((m.choose d : ℝ) * (n+m-2).choose (2*m-2) +
  Real.sqrt q * (m-1).choose d * (n+m-2).choose (2*m-3)) * Real.sqrt (q ^ (n-m))

lemma mon_eq (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    @mon K _ _ _ = fun n : ℕ => (univ : Finset (Fin n → K)).image
      (fun a => (X : K[X])^n + ∑ i : Fin n, C (a i) * X ^ i.val) := by
  funext n
  rw [mon,low,image_image]
  rfl

variable {g a : K[X]} {n m d : ℕ}

def unitEquiv (hg : g.Monic) : ↥(unitsAt g) ≃ (AdjoinRoot g)ˣ :=
  Equiv.ofBijective (fun x =>
    (mk_unit_iff.mpr (mem_filter.mp x.property).2).unit) (by
      constructor
      · intro a b he
        exact Subtype.ext (mk_monic_inj hg (mem_filter.mp a.property).1
          (mem_filter.mp b.property).1 (congrArg Units.val he))
      · intro u
        obtain ⟨x,hx⟩ := (mk_monic_equiv hg).surjective (u : AdjoinRoot g)
        change AdjoinRoot.mk g x.val = ↑u at hx
        have hu := mk_unit_iff.mp (hx ▸ u.isUnit : IsUnit (AdjoinRoot.mk g x.val))
        exact ⟨⟨x.val,mem_filter.mpr ⟨x.property,hu⟩⟩,Units.ext hx⟩)

lemma phi_eq_card (hg : g.Monic) [Fintype (AdjoinRoot g)]
    [Fintype (MulChar (AdjoinRoot g) ℂ)] :
    phi g = Fintype.card (MulChar (AdjoinRoot g) ℂ) := by
  rw [← Nat.card_eq_fintype_card,MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
    ← Nat.card_congr (unitEquiv hg),Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

lemma phi_pos (hg : g.Monic) : 0 < phi g := by
  let _ := quotientFintype hg
  let _ := Fintype.ofFinite (MulChar (AdjoinRoot g) ℂ)
  rw [phi_eq_card hg]
  exact Fintype.card_pos

lemma sum_prog (hg : g.Monic) (n d : ℕ) :
    (∑ a ∈ unitsAt g, prog n d g a) = total n d g := by
  unfold prog total
  simp_rw [sum_filter (s := mon n)]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  by_cases h : IsCoprime y g
  · rw [ite_eq_left h]
    obtain ⟨a,ha⟩ := (mk_monic_equiv hg).surjective (AdjoinRoot.mk g y)
    change AdjoinRoot.mk g a.val = AdjoinRoot.mk g y at ha
    have hu := mk_unit_iff.mp (ha ▸ mk_unit_iff.mpr h : IsUnit (AdjoinRoot.mk g a.val))
    rw [sum_eq_single_of_mem a.val (show a.val ∈ unitsAt g from mem_filter.mpr ⟨a.property,hu⟩),
      ite_eq_left (AdjoinRoot.mk_eq_mk.mp ha.symm)]
    intro b hb hne
    exact ite_eq_right fun hd => hne (mk_monic_inj hg (mem_filter.mp hb).1 a.property
      ((AdjoinRoot.mk_eq_mk.mpr hd).symm.trans ha.symm))
  rw [ite_eq_right h]
  refine sum_eq_zero fun b hb => ite_eq_right fun hd => h (mk_unit_iff.mp ?_)
  rw [AdjoinRoot.mk_eq_mk.mpr hd]
  exact mk_unit_iff.mpr (mem_filter.mp hb).2
end GammaProg
end
end

/- Reduction -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n d : ℕ} {B : ℝ}

lemma centered_range (hg : g.Monic) (ha : IsCoprime a g)
    (h : ∀ a : K[X], IsCoprime a g → |prog n d g a| ≤ B) :
    |prog n d g a - mean n d g| ≤ 2*B := by
  have hp : 0 < (phi g : ℝ) := Nat.cast_pos.mpr (phi_pos hg)
  have ht : |mean n d g| ≤ B := by
    rw [mean,abs_div,abs_of_pos hp,div_le_iff₀ hp,← sum_prog hg,mul_comm]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold phi
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun b hb => h _ (mem_filter.mp hb).2
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (h a ha) ht)

def tw (χ : MulChar (AdjoinRoot g) ℂ) (n d : ℕ) :=
  ∑ y ∈ mon n, (G d y : ℂ)*χ (AdjoinRoot.mk g y)

def phase (χ : MulChar (AdjoinRoot g) ℂ) (a : K[X]) :=
  χ (Ring.inverse (AdjoinRoot.mk g a))

-- Orthogonality in the form used by the logarithmic derivative estimate in Progressions.
lemma invert [Fintype (AdjoinRoot g)] [Fintype (MulChar (AdjoinRoot g) ℂ)]
    (hg : g.Monic) (ha : IsCoprime a g) (n d : ℕ) :
    (∑ χ : MulChar (AdjoinRoot g) ℂ, phase χ a * tw χ n d) =
      (phi g : ℂ) * (prog n d g a : ℂ) := by
  unfold phase tw prog
  rw [phi_eq_card hg]
  simp only [Finset.mul_sum,Finset.sum_filter,Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_left_comm _ (G d y : ℂ),← Finset.mul_sum,
    orthogonal (mk_unit_iff.mpr ha),AdjoinRoot.mk_eq_mk]
  split <;> simp [mul_comm]

lemma trivial_char (ha : IsCoprime a g) (n d : ℕ) :
    phase (1 : MulChar (AdjoinRoot g) ℂ) a * tw (g := g) 1 n d = (total n d g : ℂ) := by
  have h : IsUnit (Ring.inverse (AdjoinRoot.mk g a)) :=
    isUnit_iff_exists_inv.mpr ⟨_,Ring.inverse_mul_cancel _ (mk_unit_iff.mpr ha)⟩
  rw [phase,MulChar.one_apply h,one_mul,tw,total,sum_filter,Complex.ofReal_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hc : IsCoprime y g
  · rw [ite_eq_left hc,MulChar.one_apply (mk_unit_iff.mpr hc),mul_one]
  rw [ite_eq_right hc,MulChar.map_nonunit _ (mt mk_unit_iff.mp hc),mul_zero,Complex.ofReal_zero]

lemma center_tw [Fintype (AdjoinRoot g)] [Fintype (MulChar (AdjoinRoot g) ℂ)]
    (hg : g.Monic) (ha : IsCoprime a g) (n d : ℕ) :
    (∑ χ ∈ (univ : Finset (MulChar (AdjoinRoot g) ℂ)).erase 1, phase χ a * tw χ n d) =
       (phi g : ℂ) * ((prog n d g a - mean n d g : ℝ) : ℂ) := by
  have hp : (phi g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (phi_pos hg).ne'
  rw [sum_erase_eq_sub (mem_univ _),invert hg ha,trivial_char ha,
    mean,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,
    mul_sub,mul_div_cancel₀ _ hp]

theorem reduction (hg : g.Monic) (ha : IsCoprime a g) (hB : 0 ≤ B)
    (hb : ∀ χ : MulChar (AdjoinRoot g) ℂ, χ ≠ 1 → ‖tw χ n d‖ ≤ B) :
    |prog n d g a - mean n d g| ≤ B := by
  let _ := quotientFintype hg
  let _ := Fintype.ofFinite (MulChar (AdjoinRoot g) ℂ)
  let U := (univ : Finset (MulChar (AdjoinRoot g) ℂ)).erase 1
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (phi_pos hg) : 0 < (phi g : ℝ))
  rw [← Real.norm_eq_abs,← Complex.norm_real,← Complex.norm_natCast,← norm_mul,
    ← center_tw hg ha]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _χ ∈ U, B := by
      refine sum_le_sum fun χ hχ => ?_
      rw [norm_mul]
      exact (mul_le_mul (character_norm χ _) (hb χ (mem_erase.mp hχ).1)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,phi_eq_card hg,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ U)) hB
end GammaProg
end
end

/- Rows -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux UniqueFactorizationMonoid
open scoped Classical
namespace GammaProg
open RH

variable {K : Type} [Field K] [Fintype K] [decK : DecidableEq K] {g : K[X]} {n d : ℕ}

def coeffSum (χ : MulChar (AdjoinRoot g) ℂ) (W : K[X] → ℂ) (n : ℕ) :=
  ∑ y ∈ mon n, W y * χ (AdjoinRoot.mk g y)

def mob (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) :=
  coeffSum χ (fun y => mu y) n

lemma one_row (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) :
    coeffSum χ (fun _ => 1) n = charCoeff χ n := by simp [coeffSum,charCoeff]

-- Weighted form of the monic multiple enumeration in Characters.
lemma product_row (χ : MulChar (AdjoinRoot g) ℂ) (U V : K[X] → ℂ) (hd : d ≤ n) :
    (∑ y ∈ mon n, ∑ t ∈ (mon d).filter (fun t => t ∣ y),
       U t * V (y/t) * χ (AdjoinRoot.mk g y)) =
        coeffSum χ U d * coeffSum χ V (n-d) := by
  simp_rw [sum_filter]
  rw [sum_comm,coeffSum,sum_mul]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hm,hd'⟩ := mem_mon_iff.mp ht
  rw [← sum_filter,coeffSum,mul_sum]
  symm
  refine sum_bij (fun b _ => t*b) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb,hbd⟩ := mem_mon_iff.mp hb
    rw [mem_filter,mem_mon_iff]
    refine ⟨⟨hm.mul hb,?_⟩,dvd_mul_right t b⟩
    rw [natDegree_mul hm.ne_zero hb.ne_zero,hd',hbd,Nat.add_sub_of_le hd]
  · exact fun _ _ _ _ he => mul_left_cancel₀ hm.ne_zero he
  · intro y hy
    rw [mem_filter,mem_mon_iff] at hy
    obtain ⟨⟨hy,hn⟩,b,rfl⟩ := hy
    have hb := hm.of_mul_monic_left hy
    rw [natDegree_mul hm.ne_zero hb.ne_zero,hd'] at hn
    exact ⟨b,mem_mon_iff.mpr ⟨hb,by omega⟩,rfl⟩
  · intro b _
    rw [mul_div_cancel_left₀ _ hm.ne_zero,map_mul,map_mul,mul_mul_mul_comm]

lemma tw_eq (χ : MulChar (AdjoinRoot g) ℂ) (hd : d ≤ n) :
    tw χ n d = charCoeff χ d * mob χ (n-d) := by
  rw [mob,← one_row,← product_row _ _ _ hd]
  simp only [tw,G,Complex.ofReal_sum,sum_mul,one_mul]

omit [Fintype K] [DecidableEq K] in
lemma mu_eq (y : K[X]) : (mu y : ℂ) = (moebius y : ℤ) := by
  by_cases h : Squarefree y
  · rw [mu,ite_eq_left h,h.moebius_eq]
    push_cast
    simp [normalizedFactors]
  simp [mu,h]

lemma cancel_mu {y : K[X]} (hy : y.Monic) :
    (∑ d ∈ range (y.natDegree+1), ∑ t ∈ (mon d).filter (fun t => t ∣ y), (mu t : ℂ)) =
      if y = 1 then 1 else 0 := by
  have hdis : Set.PairwiseDisjoint ↑(range (y.natDegree+1))
      (fun d => (mon d).filter (fun t => t ∣ y)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro f hi hj
    exact hij ((mem_mon_iff.mp (mem_filter.mp hi).1).2.symm.trans
      (mem_mon_iff.mp (mem_filter.mp hj).1).2)
  rw [← sum_biUnion hdis,mon_eq]
  simp only [mu_eq,← Int.cast_sum]
  rw [show decK = Classical.decEq K from Subsingleton.elim _ _,FactorSieve.sum_moebius_divs hy]
  split <;> simp

lemma convolution (χ : MulChar (AdjoinRoot g) ℂ) (n : ℕ) :
    (∑ d ∈ range (n+1), mob χ d * charCoeff χ (n-d)) = if n = 0 then 1 else 0 := by
  have h (d : ℕ) (hd : d ∈ range (n+1)) :
      mob χ d * charCoeff χ (n-d) =
      ∑ y ∈ mon n, (∑ t ∈ (mon d).filter (fun t => t ∣ y), (mu t : ℂ)) *
        χ (AdjoinRoot.mk g y) := by
    rw [mob,← one_row,← product_row _ _ _ (Nat.le_of_lt_succ (mem_range.mp hd))]
    simp only [mul_one,sum_mul]
  rw [sum_congr rfl h,sum_comm]
  have h2 (y : K[X]) (hy : y ∈ mon n) :
      (∑ d ∈ range (n+1), (∑ t ∈ (mon d).filter (fun t => t ∣ y), (mu t : ℂ)) *
        χ (AdjoinRoot.mk g y)) = if y = 1 then 1 else 0 := by
    obtain ⟨hm,he⟩ := mem_mon_iff.mp hy
    rw [← sum_mul,← he,cancel_mu hm]
    split
    · next h1 => rw [h1,map_one,map_one,one_mul]
    rw [zero_mul]
  rw [sum_congr rfl h2,sum_ite_eq']
  simp [mem_mon_iff,eq_comm]
end GammaProg
end
end

/- Euler -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g : K[X]}

lemma inverse_twist (hg : g.Monic) {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) :
    PowerSeries.mk (mob χ) * (twistPoly χ : PowerSeries ℂ) = 1 := by
  ext n
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_mk,Polynomial.coeff_coe,twist_coeff hg hχ,convolution]

lemma factor_step (f : PowerSeries ℂ) (z : ℂ) (n : ℕ) :
    PowerSeries.coeff (n+1) (f * (eulerFactor z : PowerSeries ℂ)) =
      PowerSeries.coeff (n+1) f - PowerSeries.coeff n f * z := by
  rw [eulerFactor,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,
    Polynomial.coe_C,Polynomial.coe_X,mul_sub,mul_one,← mul_assoc,map_sub,
    PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mul_C]

variable {I : Type} {R : ℝ}

lemma factors_zero (α : I → ℂ) (s : Finset I) :
    (∏ i ∈ s, eulerFactor (α i)).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero,eval_prod]
  simp [eulerFactor]

lemma factor_bound (α : I → ℂ) (hr : 0 ≤ R) (hα : ∀ i, ‖α i‖ ≤ R)
    (s : Finset I) (k : ℕ) :
    ‖(∏ i ∈ s, eulerFactor (α i)).coeff k‖ ≤ (s.card.choose k : ℝ)*R^k := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [prod_empty,Polynomial.coeff_one]
    cases k <;> simp
  | @insert i s hi ih =>
    cases k with
    | zero => simp [factors_zero]
    | succ k =>
      rw [prod_insert hi,mul_comm,euler_prod_succ,card_insert_of_notMem hi,Nat.choose_succ_succ,
        Nat.cast_add,add_mul,add_comm (_ : ℝ)]
      refine (norm_sub_le _ _).trans (add_le_add (ih (k+1)) ?_)
      rw [norm_mul,pow_succ]
      exact (mul_le_mul (ih k) (hα i) (norm_nonneg _) (by positivity)).trans_eq (mul_assoc _ _ _)

lemma reciprocal_bound (α : I → ℂ) (hr : 0 ≤ R) (hα : ∀ i, ‖α i‖ ≤ R)
    (s : Finset I) (f : PowerSeries ℂ)
    (hf : f * ((∏ i ∈ s, eulerFactor (α i) : ℂ[X]) : PowerSeries ℂ) = 1) (k : ℕ) :
    ‖PowerSeries.coeff k f‖ ≤ (Nat.multichoose s.card k : ℝ)*R^k := by
  induction s using Finset.induction_on generalizing f k with
  | empty =>
    simp only [prod_empty,Polynomial.coe_one,mul_one] at hf
    subst f
    cases k <;> simp
  | @insert i s hi ih =>
    rw [prod_insert hi,Polynomial.coe_mul,← mul_assoc] at hf
    have step := ih _ hf
    rw [card_insert_of_notMem hi]
    induction k with
    | zero =>
      have h := step 0
      simpa [eulerFactor,Polynomial.coe_sub,Polynomial.coe_mul,mul_sub,← mul_assoc] using h
    | succ k ihk =>
      have eq := sub_eq_iff_eq_add.mp (factor_step f (α i) k).symm
      rw [eq,Nat.multichoose_succ_succ,Nat.cast_add,add_mul]
      refine (norm_add_le _ _).trans (add_le_add (step _) ?_)
      rw [norm_mul,pow_succ,← mul_assoc]
      exact mul_le_mul ihk (hα i) (norm_nonneg _) (by positivity)

-- Retain the factorization in psi_powers by @lovelytoady, 354e3d8172.
theorem both_factors (hg : g.Monic) {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) :
    ∃ r ≤ g.natDegree - 1, ∃ α : Fin r → ℂ,
      twistPoly χ = (∏ i, eulerFactor (α i)) ∧ ∀ n : ℕ, 1 ≤ n → psi χ n = powers α n := by
  have h0 : (twistPoly χ).coeff 0 = 1 := (twist_coeff hg hχ 0).trans (coeff_zero χ)
  obtain ⟨r, hr, α, hα⟩ := factor_polynomial h0
  have hb : r ≤ g.natDegree - 1 := by
    rw [hr, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [twist_coeff hg hχ, coeff_vanish hg hχ (by omega)]
  refine ⟨r, hb, α, hα, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ n =>
      have hm := newton_identity hα n
      simp only [twist_coeff hg hχ] at hm
      rw [← tw_log_derivative, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), Nat.sub_self, RH.coeff_zero, mul_one, mul_one] at hm
      have ht (k : ℕ) (hk : k ∈ Icc 1 n) :
          psi χ k * charCoeff χ (n+1-k) = powers α k * charCoeff χ (n+1-k) := by
        rw [mem_Icc] at hk
        rw [ih k (by omega) hk.1]
      rw [Finset.sum_congr rfl ht] at hm
      exact (add_left_cancel hm).symm

lemma multi_le {a b : ℕ} (hab : a ≤ b) (i : ℕ) :
    Nat.multichoose a i ≤ Nat.multichoose b i := by
  rw [Nat.multichoose_eq,Nat.multichoose_eq]
  exact Nat.choose_le_choose _ (by omega)

theorem sharp_coeffs (hg : g.Monic) (hs : Squarefree g)
    {χ : MulChar (AdjoinRoot g) ℂ} (hχ : χ ≠ 1) (d k : ℕ) :
    ‖charCoeff χ d‖ ≤ ((g.natDegree-1).choose d : ℝ)*Real.sqrt (Fintype.card K)^d ∧
    ‖mob χ k‖ ≤ (Nat.multichoose (g.natDegree-1) k : ℝ)*Real.sqrt (Fintype.card K)^k := by
  obtain ⟨r,hr,α,he,ha⟩ := both_factors hg hχ
  have hq : 0 < Real.sqrt (Fintype.card K) := by positivity
  have hadd (i : ℕ) (hi : 1 ≤ i) : ‖powers α (1*i)‖ ≤
      ((g.natDegree-1:ℕ):ℝ)*Real.sqrt (Fintype.card K)^(1*i) := by
    rw [one_mul,← ha i hi]
    exact weil_psi hg hs hχ hi
  have hα := ray_poles le_rfl (Nat.cast_nonneg _) hq hadd
  have hcard : (univ : Finset (Fin r)).card ≤ g.natDegree-1 := by simpa
  constructor
  · rw [← twist_coeff hg hχ,he]
    exact (factor_bound α hq.le hα univ d).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose _ hcard)) (by positivity))
  have hinv := inverse_twist hg hχ
  rw [he] at hinv
  have h := reciprocal_bound α hq.le hα univ _ hinv k
  rw [PowerSeries.coeff_mk] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (multi_le hcard _)) (by positivity))

def charBudget (q : ℝ) (n m d : ℕ) :=
  ((m-1).choose d : ℝ) * Nat.multichoose (m-1) (n-d) * Real.sqrt q ^ n

theorem via_chars {a : K[X]} {n d : ℕ} (hg : g.Monic) (hs : Squarefree g)
    (ha : IsCoprime a g) (hd : d ≤ n) :
    |prog n d g a - mean n d g| ≤ charBudget (Fintype.card K) n g.natDegree d := by
  refine reduction hg ha (by unfold charBudget; positivity) fun χ hχ => ?_
  obtain ⟨h1,h2⟩ := sharp_coeffs hg hs hχ d (n-d)
  rw [tw_eq χ hd,norm_mul,charBudget]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hd]
end GammaProg
end
end

/- Fibers -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a Y : K[X]} {n m d : ℕ}

lemma divisor_count (hy : Y.Monic) (d : ℕ) :
    ((mon d).filter (fun J => J ∣ Y)).card ≤ Y.natDegree.choose d := by
  let f := algebraMap K Y.SplittingField
  have h : (Y.map f).Splits := SplittingField.splits Y
  let r := fun J : K[X] => (J.map f).roots
  have ne := (hy.map f).ne_zero
  have hc : ((r Y).powersetCard d).toFinset.card ≤ Y.natDegree.choose d := by
    refine (Multiset.toFinset_card_le _).trans ?_
    rw [Multiset.card_powersetCard]
    unfold r
    rw [← h.natDegree_eq_card_roots,natDegree_map]
  refine le_trans (card_le_card_of_injOn r ?_ ?_) hc
  · intro J hJ
    obtain ⟨hm,he⟩ := mem_mon_iff.mp (mem_filter.mp hJ).1
    have hv := map_dvd f (mem_filter.mp hJ).2
    refine Multiset.mem_toFinset.mpr (Multiset.mem_powersetCard.mpr
      ⟨roots.le_of_dvd ne hv,?_⟩)
    unfold r
    rw [← (h.of_dvd ne hv).natDegree_eq_card_roots,natDegree_map,he]
  intro i hi j hj he
  have hp (t : K[X]) (ht : t ∈ (mon d).filter (fun J => J ∣ Y)) :
      t.map f = ((r t).map fun x => X-C x).prod :=
    (h.of_dvd ne (map_dvd f (mem_filter.mp ht).2)).eq_prod_roots_of_monic
      ((mem_mon_iff.mp (mem_filter.mp ht).1).1.map f)
  apply Polynomial.map_injective f f.injective
  rw [hp i hi,hp j hj,he]

omit [Fintype K] [DecidableEq K] in
lemma mu_le_one (Y : K[X]) : |mu Y| ≤ 1 := by
  unfold mu
  split <;> simp

lemma G_le (hy : Y ∈ mon n) (d : ℕ) : |G d Y| ≤ n.choose d := by
  obtain ⟨hm,he⟩ := mem_mon_iff.mp hy
  unfold G
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (1:ℝ) (fun _ _ => mu_le_one _)).trans ?_
  rw [nsmul_eq_mul,mul_one,← he]
  exact Nat.cast_le.mpr (divisor_count hm d)

lemma card_fiber (hg : g.Monic) (hm : g.natDegree ≤ n) (a : K[X]) :
    ((mon n).filter (fun Y => g ∣ Y-a)).card = Fintype.card K^(n-g.natDegree) := by
  simpa only [progression,sel] using progression_card hg hm a

lemma prog_trivial (hg : g.Monic) (hm : g.natDegree ≤ n) (a : K[X]) (d : ℕ) :
    |prog n d g a| ≤ (Fintype.card K : ℝ)^(n-g.natDegree) * n.choose d := by
  unfold prog
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (n.choose d : ℝ)
    (fun y hy => G_le (mem_filter.mp hy).1 d)).trans ?_
  rw [nsmul_eq_mul,card_fiber hg hm,Nat.cast_pow]

theorem via_trivial (hg : g.Monic) (ha : IsCoprime a g)
    (hm : g.natDegree ≤ n) (d : ℕ) :
    |prog n d g a - mean n d g| ≤ 2 * ((Fintype.card K : ℝ)^(n-g.natDegree) * n.choose d) :=
  centered_range hg ha (fun b _ => prog_trivial hg hm b d)
end GammaProg
end
end

/- Products -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]} {n m d k : ℕ}

lemma fiber_le (hg : g.Monic) (a : K[X]) (k : ℕ) :
    ((mon k).filter (fun y => g ∣ y-a)).card ≤ Fintype.card K^(k-g.natDegree) := by
  rcases le_or_gt g.natDegree k with h|h
  · exact (card_fiber hg h a).le
  rw [Nat.sub_eq_zero_of_le h.le,pow_zero]
  apply card_le_one.mpr
  intro x hx y hy
  have hb (x : K[X]) (hx : x ∈ mon k) : X^g.natDegree+x ∈ mon g.natDegree := by
    obtain ⟨hm,he⟩ := mem_mon_iff.mp hx
    have hd : x.degree < (X^g.natDegree : K[X]).degree := by
      rw [degree_eq_natDegree hm.ne_zero,he,degree_X_pow]
      exact_mod_cast h
    exact mem_mon_iff.mpr ⟨(monic_X_pow _).add_of_left hd,by
      rw [natDegree_add_eq_left_of_degree_lt hd,natDegree_X_pow]⟩
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  refine add_left_cancel (mk_monic_inj hg (hb x hx) (hb y hy) ?_)
  rw [map_add,map_add,AdjoinRoot.mk_eq_mk.mpr hx',AdjoinRoot.mk_eq_mk.mpr hy']

lemma product_fiber (hg : g.Monic) (ha : IsCoprime a g) (b : K[X]) (k : ℕ) :
    ((mon k).filter (fun y => g ∣ b*y-a)).card ≤ Fintype.card K^(k-g.natDegree) := by
  rcases ((mon k).filter (fun y => g ∣ b*y-a)).eq_empty_or_nonempty with h|h
  · rw [h,card_empty]; exact Nat.zero_le _
  obtain ⟨x,hx⟩ := h
  have he := AdjoinRoot.mk_eq_mk.mpr (mem_filter.mp hx).2
  rw [map_mul] at he
  have hu : IsUnit (AdjoinRoot.mk g b) :=
    isUnit_of_dvd_unit ⟨_,he.symm⟩ (mk_unit_iff.mpr ha)
  refine (card_le_card ?_).trans (fiber_le hg x k)
  intro y hy
  obtain ⟨hy,hd⟩ := mem_filter.mp hy
  have he' := AdjoinRoot.mk_eq_mk.mpr hd
  rw [map_mul] at he'
  exact mem_filter.mpr ⟨hy,AdjoinRoot.mk_eq_mk.mp (hu.mul_left_cancel (he'.trans he.symm))⟩

def pairs (d k : ℕ) (g a : K[X]) :=
  ∑ t ∈ mon d, ∑ b ∈ mon k, if g ∣ t*b-a then (1 : ℝ) else 0

lemma pairs_flip (d k : ℕ) (g a : K[X]) : pairs d k g a = pairs k d g a := by
  unfold pairs
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm j i]

lemma pairs_left (hg : g.Monic) (ha : IsCoprime a g) (d k : ℕ) :
    pairs d k g a ≤ (Fintype.card K : ℝ)^(d+(k-g.natDegree)) := by
  rw [pow_add,← Nat.cast_pow,← card_mon (F := K),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast product_fiber hg ha t k

lemma prog_pair (hd : d ≤ n) (g a : K[X]) :
    prog n d g a = ∑ t ∈ mon d, ∑ b ∈ mon (n-d), if g ∣ t*b-a then mu b else 0 := by
  unfold prog G
  rw [sum_filter]
  have h (y : K[X]) :
      (if g ∣ y-a then ∑ t ∈ (mon d).filter (fun t => t ∣ y), mu (y/t) else 0) =
      ∑ t ∈ mon d, if t ∣ y then (if g ∣ y-a then mu (y/t) else 0) else 0 := by
    by_cases h : g ∣ y-a <;> simp [h,sum_filter]
  rw [sum_congr rfl (fun y _ => h y),sum_comm]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hm,hd'⟩ := mem_mon_iff.mp ht
  rw [← sum_filter]
  symm
  refine sum_bij (fun b _ => t*b) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb,hbd⟩ := mem_mon_iff.mp hb
    rw [mem_filter,mem_mon_iff]
    refine ⟨⟨hm.mul hb,?_⟩,dvd_mul_right t b⟩
    rw [natDegree_mul hm.ne_zero hb.ne_zero,hd',hbd,Nat.add_sub_of_le hd]
  · exact fun _ _ _ _ he => mul_left_cancel₀ hm.ne_zero he
  · intro y hy
    rw [mem_filter,mem_mon_iff] at hy
    obtain ⟨⟨hy,hn⟩,b,rfl⟩ := hy
    have hb := hm.of_mul_monic_left hy
    rw [natDegree_mul hm.ne_zero hb.ne_zero,hd'] at hn
    exact ⟨b,mem_mon_iff.mpr ⟨hb,by omega⟩,rfl⟩
  · intro b _
    rw [mul_div_cancel_left₀ _ hm.ne_zero]

lemma prog_count (hd : d ≤ n) (g a : K[X]) :
    |prog n d g a| ≤ pairs d (n-d) g a := by
  rw [prog_pair hd]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  split
  · exact mu_le_one b
  simp

theorem via_pairs (hg : g.Monic) (ha : IsCoprime a g) (hd : d ≤ n) :
    |prog n d g a - mean n d g| ≤
      2 * (Fintype.card K : ℝ)^(max (n-g.natDegree) (min d (n-d))) := by
  apply centered_range hg ha
  intro b hb
  refine (prog_count hd g b).trans ?_
  rcases le_total d (n-d) with h|h
  · rw [show max (n-g.natDegree) (min d (n-d)) = d+(n-d-g.natDegree) by omega]
    exact pairs_left hg hb _ _
  rw [show max (n-g.natDegree) (min d (n-d)) = n-d+(d-g.natDegree) by omega,pairs_flip]
  exact pairs_left hg hb _ _
end GammaProg
end
end

/- Thresholds -/
section
noncomputable section
open Finset
open scoped Classical
namespace GammaProg.Small
variable {t s u : ℕ} {S : ℝ}

def B (t s : ℕ) := (2*t+s).choose (s+1)

lemma merge (a b i j : ℕ) : a.choose i * b.choose j ≤ (a+b).choose (i+j) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _) (show (i,j) ∈ antidiagonal (i+j) from mem_antidiagonal.mpr rfl)

lemma B_step (t s a b : ℕ) :
    B t s * (2*a+b).choose b ≤ B (t+a) (s+b) := by
  unfold B
  rw [show 2*(t+a)+(s+b)=2*t+s+(2*a+b) by omega,show s+b+1=s+1+b by omega]
  exact merge _ _ _ _

lemma B_mono_t (h : t ≤ u) (s : ℕ) : B t s ≤ B u s :=
  Nat.choose_le_choose _ (by omega)

lemma B_mono_s (h : 1 ≤ t) (hs : s ≤ u) : B t s ≤ B t u := by
  unfold B
  rw [Nat.choose_symm_of_eq_add (show 2*t+s = (s+1)+(2*t-1) by omega),
    Nat.choose_symm_of_eq_add (show 2*t+u = (u+1)+(2*t-1) by omega)]
  exact Nat.choose_le_choose _ (by omega)

lemma B_ratio (ht : 1 ≤ t) (s : ℕ) :
    (B t (s+1) : ℝ)*(s+2) = (B t s : ℝ)*(2*t+s+1) := by
  unfold B
  rw [← add_assoc (2*t) s 1]
  exact_mod_cast Nat.add_one_mul_choose_eq (2*t+s) (s+1) |>.symm.trans (Nat.mul_comm _ _)

lemma up (hS : 1 ≤ S) (ht : 1 ≤ t) (s : ℕ)
    (h : S*(s+2) ≤ 2*(t:ℝ)+s+1) :
    S^s ≤ S*B t s := by
  induction s with
  | zero =>
    rw [pow_zero]
    have hp : 0 < B t 0 := Nat.choose_pos (by omega)
    exact one_le_mul_of_one_le_of_one_le hS (Nat.one_le_cast.mpr hp)
  | succ s ih =>
    push_cast at h
    have hi := ih (by linarith)
    have hb : S * B t s ≤ (B t (s+1) : ℝ) := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < s+2 by positivity)
      rw [B_ratio ht,mul_comm S,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    rw [pow_succ',mul_le_mul_iff_right₀ (by linarith : 0 < S)]
    exact hi.trans hb

lemma down (hS : 1 ≤ S) (ht : 1 ≤ t) (s u : ℕ) (hs : s ≤ u)
    (h : 2*(t:ℝ)+s+1 ≤ S*(s+2))
    (hu : S^u ≤ S*B t u) : S^s ≤ S*B t s := by
  induction u,hs using Nat.le_induction with
  | base => exact hu
  | succ u hs ih =>
    have hsu : (s:ℝ) ≤ u := by exact_mod_cast hs
    have hb : (B t (u+1) : ℝ) ≤ S * B t u := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < u+2 by positivity)
      rw [B_ratio ht,mul_comm S,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
    rw [pow_succ',mul_le_mul_iff_right₀ (by linarith : 0 < S)] at hu
    exact ih (hu.trans hb)
end Small
end GammaProg
end
end

/- Wider -/
section
noncomputable section
open Finset
open scoped Classical Nat
namespace GammaProg.Small
variable {t s d : ℕ} {S : ℝ}

lemma wide_start (t : ℕ) (ht : 1 ≤ t) : 3^t ≤ B t ((t+1)/2) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t ≤ 12
    · unfold B
      interval_cases t <;> rw [Nat.choose_eq_factorial_div_factorial (by decide)] <;> decide
    have hi := ih (t-12) (by omega) (by omega)
    have hx : 3^12 ≤ ((2*12+6).choose 6) := by
      rw [Nat.choose_eq_factorial_div_factorial (by decide)]
      decide
    have hu := B_step (t-12) ((t-12+1)/2) 12 6
    rw [show (t-12+1)/2+6=(t+1)/2 by omega,show t-12+12=t by omega] at hu
    refine le_trans ?_ hu
    conv_lhs => rw [← Nat.sub_add_cancel (show 12 ≤ t by omega),pow_add]
    exact Nat.mul_le_mul hi hx

lemma choose_shift (n k a b : ℕ) (h : k ≤ n) :
    n.choose k * (n+1).ascFactorial (a+b) =
      (n+(a+b)).choose (k+a) * ((k+1).ascFactorial a * (n-k+1).ascFactorial b) := by
  apply mul_right_cancel₀ (Nat.mul_ne_zero (Nat.factorial_ne_zero k)
    (Nat.factorial_ne_zero (n-k)))
  calc
    _ = n.choose k * k ! * (n-k)! * (n+1).ascFactorial (a+b) := by ring
    _ = (n+(a+b))! := by
      rw [Nat.choose_mul_factorial_mul_factorial h,Nat.factorial_mul_ascFactorial]
    _ = (n+(a+b)).choose (k+a) * (k ! * (k+1).ascFactorial a) *
      ((n-k)! * (n-k+1).ascFactorial b) := by
      rw [Nat.factorial_mul_ascFactorial,Nat.factorial_mul_ascFactorial,
        show n-k+b=n+(a+b)-(k+a) by omega,Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = _ := by ring

lemma wide_step_nat (t : ℕ) (ht : 8 ≤ t) :
    27 * ((3*t).ascFactorial 3 * (2*t).ascFactorial 2) ≤ (5*t-1).ascFactorial 5 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show 5*(8+u)-1=5*u+39 by omega]
  norm_num [Nat.ascFactorial]
  ring_nf
  gcongr <;> omega

lemma wide_step (t : ℕ) (ht : 8 ≤ t) :
    B t (3*t-2) * 27 ≤ B (t+1) (3*(t+1)-2) := by
  have h := choose_shift (2*t+(3*t-2)) (3*t-2+1) 3 2 (by omega)
  rw [show 2*t+(3*t-2)+1 = 5*t-1 by omega,show 3*t-2+1+1 = 3*t by omega,
    show 2*t+(3*t-2)-(3*t-2+1)+1=2*t by omega,
    show 2*t+(3*t-2)+(3+2)=2*(t+1)+(3*(t+1)-2) by omega,
    show 3*t-2+1+3=3*(t+1)-2+1 by omega] at h
  have hp (n k : ℕ) (hn : 0 < n) : 0 < n.ascFactorial k := by
    cases n with
    | zero => omega
    | succ n => exact Nat.ascFactorial_pos n k
  apply le_of_mul_le_mul_right _ (Nat.mul_pos (hp (3*t) 3 (by omega)) (hp (2*t) 2 (by omega)))
  rw [mul_assoc,B,B,← h]
  exact Nat.mul_le_mul_left _ (wide_step_nat t ht)

lemma wide_last (ht : 1 ≤ t) : 3^(3*t-3) ≤ B t (3*t-2) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t ≤ 8
    · unfold B
      interval_cases t <;> rw [Nat.choose_eq_factorial_div_factorial (by decide)] <;> decide
    have hi := ih (t-1) (by omega) (by omega)
    have hw := wide_step (t-1) (by omega)
    rw [show t-1+1=t by omega] at hw
    rw [show 3*t-3=(3*(t-1)-3)+3 by omega,pow_add]
    exact (Nat.mul_le_mul_right 27 hi).trans hw

lemma wide_middle (hS : 1 ≤ S) (hq : S ≤ 3) (ht : 1 ≤ t) (hs : s+2 ≤ 3*t) :
    S^s ≤ S*B t s := by
  rcases le_total (S*(s+2)) (2*(t:ℝ)+s+1) with h|h
  · exact up hS ht s h
  apply down hS ht s (3*t-2) (by omega) h
  have hu : S^(3*t-3) ≤ (B t (3*t-2):ℝ) := (pow_le_pow_left₀ (zero_le_one.trans hS) hq
    _).trans (by exact_mod_cast wide_last ht)
  exact (show S^(3*t-2) = S*S^(3*t-3) by
    rw [← pow_succ',show 3*t-3+1=3*t-2 by omega]).le.trans
    (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hS))

lemma wide_lower (hS : 1 ≤ S) (hq : S ≤ 3) (ht : 1 ≤ t) (hs : t ≤ 2*s) :
    S^t ≤ (B t s:ℝ) := by
  refine (pow_le_pow_left₀ (zero_le_one.trans hS) hq t).trans ?_
  exact_mod_cast (wide_start t ht).trans (B_mono_s ht (by omega : (t+1)/2 ≤ s))
end Small
end GammaProg
end
end

/- Cover -/
section
noncomputable section
open Finset
open scoped Classical
namespace GammaProg.Small
variable {t s u d : ℕ} {S : ℝ}

lemma central (k : ℕ) : 3^k ≤ (2*k+2).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let n := 2*k+2
    have h : n.choose k ≤ n.choose (k+1) := Nat.choose_le_succ_of_lt_half_left
      (by unfold n; omega)
    have h' : n.choose k ≤ (n+1).choose k := Nat.choose_le_succ n k
    rw [show 2*(k+1)+2 = n+1+1 by unfold n; omega,Nat.choose_succ_succ',
      Nat.choose_succ_succ',pow_succ]
    change 3^k ≤ n.choose k at ih
    omega

def shorter (t s d : ℕ) := max s (min d (t+1+s-d))

lemma short_1 (hS : 1 ≤ S) (hq : S ≤ 3) (ht : 1 ≤ t) (hd : d ≤ t)
    (hs : s+2 ≤ 3*t) (h : t ≤ 2*s ∨ t+1-d ≤ s) :
    S^(2*shorter t s d) ≤ (t.choose d : ℝ) * B t s * S^(s+1) := by
  have hs0 := zero_le_one.trans hS
  have hb : 1 ≤ (t.choose d : ℝ) := Nat.one_le_cast.mpr (Nat.choose_pos hd)
  have hinc : (B t s : ℝ) ≤ (t.choose d : ℝ) * B t s :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) hb
  by_cases he : shorter t s d = s
  · rw [he,two_mul,pow_add,pow_succ,← mul_assoc,mul_right_comm _ (S^s),mul_comm _ S]
    exact mul_le_mul_of_nonneg_right ((wide_middle hS hq ht hs).trans
      (mul_le_mul_of_nonneg_left hinc hs0)) (by positivity)
  by_cases hu : t ≤ 2*s
  · have he' : 2*shorter t s d ≤ t+(s+1) := by unfold shorter at *; omega
    refine (pow_le_pow_right₀ hS he').trans ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right ((wide_lower hS hq ht hu).trans hinc) (by positivity)
  have hl := h.resolve_left hu
  have hk : 1 ≤ s := by omega
  have h1 : S^(2*s) ≤ (B t s : ℝ) :=
    (wide_lower hS hq (by omega) (le_refl (2*s))).trans (Nat.cast_le.mpr (B_mono_t (by omega) _))
  have h2 : S^(t-d) ≤ (t.choose d : ℝ) := by
    have h3 : S ≤ 3 := hq
    refine (pow_le_pow_left₀ hs0 h3 (t-d)).trans ?_
    rw [← Nat.choose_symm hd]
    exact_mod_cast (central (t-d)).trans (Nat.choose_le_choose _ (by omega : 2*(t-d)+2 ≤ t))
  have he' : 2*shorter t s d ≤ t-d+2*s+(s+1) := by unfold shorter; omega
  refine (pow_le_pow_right₀ hS he').trans ?_
  rw [pow_add,pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity))
    (by positivity)

lemma propagation {x y a b c e X Y : ℝ} (hs : 0 ≤ S) (hx : 0 ≤ x)
    (hb : 0 < b) (hc : 0 ≤ c) (he : 0 < e)
    (hxy : x ≤ y) (hl : X*b = x*a) (hr : Y*e = y*c)
    (h : S*a*e ≤ b*c) : S*X ≤ Y := by
  apply le_of_mul_le_mul_right _ (mul_pos hb he)
  calc
    _ = S*(X*b)*e := by ring
    _ = x*(S*a*e) := by rw [hl]; ring
    _ ≤ x*(b*c) := mul_le_mul_of_nonneg_left h hx
    _ ≤ y*(b*c) := mul_le_mul_of_nonneg_right hxy (by positivity)
    _ = Y*(b*e) := by rw [mul_left_comm,← hr]; ring

def A (t s : ℕ) := (2*t+s).choose s

lemma short_2 (hS : 1 ≤ S) (hq : S ≤ 3) (ht : 1 ≤ t)
    (hs : 2*s < t) (hu : s < t+1-d) :
    S^s * (t+1+s).choose d ≤ ((t+1).choose d : ℝ) * A t s := by
  induction s with
  | zero => simp [A]
  | succ s ih =>
    have hi := ih (by omega) (by omega)
    have hs0 := zero_le_one.trans hS
    let b : ℝ := ((t+1+s+1-d : ℕ) : ℝ)
    let e : ℝ := ((s+1 : ℕ) : ℝ)
    let a : ℝ := ((t+1+s+1 : ℕ) : ℝ)
    let c : ℝ := ((2*t+s+1 : ℕ) : ℝ)
    have hbc : 2*e+1 ≤ b := by unfold b e; exact_mod_cast (by omega : 2*(s+1)+1 ≤ t+1+s+1-d)
    have ha : 0 ≤ a := by unfold a; positivity
    have hc : 0 ≤ c := by unfold c; positivity
    have he : 0 < e := by unfold e; positivity
    have h : S*a*e ≤ b*c := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq ha) he.le).trans
        (le_trans ?_ (mul_le_mul_of_nonneg_right hbc hc))
      unfold a c e
      push_cast
      have hte : (s:ℝ)+1 ≤ t := by exact_mod_cast (by omega : s+1 ≤ t)
      nlinarith
    rw [pow_succ',mul_assoc]
    refine propagation hs0 (by positivity) (show 0 < b by linarith) hc he hi ?_ ?_ h
    · rw [mul_assoc,mul_assoc,← Nat.add_assoc]
      congr 1
      unfold a b
      exact_mod_cast (Nat.choose_mul_succ_eq (t+1+s) d).symm
    · rw [mul_assoc,mul_assoc]
      congr 1
      unfold A
      rw [← Nat.add_assoc]
      unfold e c
      exact_mod_cast (Nat.add_one_mul_choose_eq (2*t+s) s).symm.trans (Nat.mul_comm _ _)
end Small
end GammaProg
end
end

/- Long -/
section
noncomputable section
open Finset
open scoped Classical Nat
namespace GammaProg.Small
variable {s t d : ℕ} {S : ℝ}

lemma paired {a b i j : ℝ} (ha : 0 ≤ a) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hS : 1 ≤ S) (h : S*(2*a+i+j) ≤ 2*b+i+j) :
    (S*(a+i))*(S*(a+j)) ≤ (b+i)*(b+j) := by
  have hs := zero_le_one.trans hS
  have hx := pow_le_pow_left₀ (by positivity) h 2
  have hy : 0 ≤ (S^2-1)*(i-j)^2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  nlinarith only [hx,hy]

lemma reflect_sq (f : ℕ → ℝ) (t : ℕ) :
    (∏ i ∈ range t, f i)^2 = ∏ i ∈ range t, f i * f (t-1-i) := by
  rw [prod_mul_distrib,prod_range_reflect,sq]

lemma ratio (hS : 1 ≤ S) (ht : 1 ≤ t)
    (h : S*(3*(t:ℝ)-1) ≤ 2*s+t+3) :
    S^t * (t.ascFactorial t : ℝ) ≤ (s+2).ascFactorial t := by
  let f := fun i : ℕ => S*((t:ℝ)+i)
  let r := fun i : ℕ => ((s:ℝ)+2+i)
  have hs0 := zero_le_one.trans hS
  have hf : S^t * (t.ascFactorial t : ℝ) = ∏ i ∈ range t, f i := by
    simp [f,Nat.ascFactorial_eq_prod_range,prod_mul_distrib]
  have hr : ((s+2).ascFactorial t : ℝ) = ∏ i ∈ range t, r i := by
    simp [r,Nat.ascFactorial_eq_prod_range]
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [hf,hr,reflect_sq,reflect_sq]
  refine Finset.prod_le_prod₀ (fun i _ => by unfold f; positivity) fun i hi => ?_
  have he : (i:ℝ)+((t-1-i:ℕ):ℝ)+1 = t := by exact_mod_cast
    (show i+(t-1-i)+1=t by have := mem_range.mp hi; omega)
  exact paired (Nat.cast_nonneg t) (Nat.cast_nonneg i) (Nat.cast_nonneg _) hS
    (by change S*(2*(t:ℝ)+i+((t-1-i:ℕ):ℝ)) ≤ 2*(s+2)+i+((t-1-i:ℕ):ℝ); nlinarith)

lemma ratio_id (ht : 1 ≤ t) (s : ℕ) :
    (2*t+s).choose (t-1)*(s+2).ascFactorial t = B t s * t.ascFactorial t := by
  apply mul_right_cancel₀ (Nat.mul_ne_zero (Nat.factorial_ne_zero (t-1))
    (Nat.factorial_ne_zero (s+1)))
  calc
    _ = (2*t+s).choose (t-1) * (t-1)! * ((s+1)! * (s+2).ascFactorial t) := by ring
    _ = (2*t+s)! := by
      rw [show (s+1)! * (s+2).ascFactorial t = (s+1+t)! from Nat.factorial_mul_ascFactorial _ _,
        show s+1+t=2*t+s-(t-1) by omega,
        Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = B t s * (s+1)! * ((t-1)! * t.ascFactorial t) := by
      unfold B
      rw [Nat.factorial_mul_ascFactorial' t t (by omega),show t+t-1=2*t+s-(s+1) by omega,
        Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = _ := by ring

lemma long (hS : 1 ≤ S) (ht : 1 ≤ t) (h : S*(3*(t:ℝ)-1) ≤ 2*s+t+3) :
    S^t * ((2*t+s).choose (t-1) : ℝ) ≤ B t s := by
  have ha : 0 < (t.ascFactorial t : ℝ) := by
    cases t with
    | zero => omega
    | succ t => exact_mod_cast Nat.ascFactorial_pos t (t+1)
  apply le_of_mul_le_mul_right _ ha
  rw [mul_comm (S^t),mul_assoc,← Nat.cast_mul,← ratio_id ht,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (ratio hS ht h) (Nat.cast_nonneg _)
end Small
end GammaProg
end
end

/- Small -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Small
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ} {q S : ℝ}

lemma budget_split (hq : 0 ≤ q) (ht : 1 ≤ t) (s d : ℕ) :
    budget q (t+1+s) (t+1) d =
      2*(((t+1).choose d : ℝ)*A t s*Real.sqrt q^s +
        (t.choose d : ℝ)*B t s*Real.sqrt q^(s+1)) := by
  have hr : Real.sqrt (q^s) = Real.sqrt q ^ s := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt hq]
  rw [budget,Nat.add_sub_cancel_left,Nat.add_sub_cancel,hr,
    show t+1+s+(t+1)-2=2*t+s by omega,show 2*(t+1)-2=2*t by omega,
    show 2*(t+1)-3=2*t-1 by omega,
    Nat.choose_symm_of_eq_add (show 2*t+s=(2*t-1)+(s+1) by omega),
    Nat.choose_symm_of_eq_add (show 2*t+s=2*t+s by rfl)]
  unfold A B
  ring

lemma multi_le_long (ht : 1 ≤ t) (s d : ℕ) :
    Nat.multichoose t (t+1+s-d) ≤ (2*t+s).choose (t-1) := by
  rw [Nat.multichoose_eq,
    Nat.choose_symm_of_eq_add (show t+(t+1+s-d)-1=(t+1+s-d)+(t-1) by omega)]
  exact Nat.choose_le_choose _ (by omega)

lemma long_budget (hq : 1 ≤ q) (ht : 1 ≤ t)
    (h : Real.sqrt q*(3*(t:ℝ)-1) ≤ 2*s+t+3) (d : ℕ) :
    charBudget q (t+1+s) (t+1) d ≤ budget q (t+1+s) (t+1) d := by
  have hs := Real.one_le_sqrt.mpr hq
  have hl := long hs ht h
  have he := (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (multi_le_long ht s d))
    (pow_nonneg (Real.sqrt_nonneg q) t)).trans hl
  rw [charBudget,Nat.add_sub_cancel,budget_split (zero_le_one.trans hq) ht]
  calc
    _ = t.choose d * (Real.sqrt q^t * Nat.multichoose t (t+1+s-d)) *
        Real.sqrt q^(s+1) := by
      rw [show t+1+s=t+(s+1) by omega,pow_add]
      ring_nf
    _ ≤ (t.choose d : ℝ) * B t s * Real.sqrt q^(s+1) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
        (by positivity)
    _ ≤ _ := by
      have h0 : 0 ≤ ((t+1).choose d : ℝ)*A t s*Real.sqrt q^s := by positivity
      have h1 : 0 ≤ (t.choose d : ℝ)*B t s*Real.sqrt q^(s+1) := by positivity
      linarith

lemma long_range (ht : 1 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (hs : Squarefree g) (ha : IsCoprime a g)
    (h : Real.sqrt (Fintype.card K)*(3*(t:ℝ)-1) ≤ 2*s+t+3) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      budget (Fintype.card K) (t+1+s) (t+1) d := by
  have hw := via_chars hg hs ha (show d ≤ t+1+s by omega)
  rw [he] at hw
  exact hw.trans (long_budget (Nat.one_le_cast.mpr Fintype.card_pos) ht h _)

lemma short_pair (ht : 1 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (ha : IsCoprime a g) (h : Fintype.card K ≤ 9)
    (hs : s+2 ≤ 3*t) (hu : t ≤ 2*s ∨ t+1-d ≤ s) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      budget (Fintype.card K) (t+1+s) (t+1) d := by
  let q : ℝ := Fintype.card K
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hr := Real.sq_sqrt (zero_le_one.trans hq)
  have hh := short_1 (Real.one_le_sqrt.mpr hq)
    (show Real.sqrt q ≤ 3 from Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; unfold q; exact_mod_cast h⟩) ht hd hs hu
  rw [pow_mul,hr,shorter] at hh
  have h0 := via_pairs hg ha (show d ≤ t+1+s by omega)
  rw [he,Nat.add_sub_cancel_left] at h0
  rw [budget_split (by positivity) ht]
  exact h0.trans (mul_le_mul_of_nonneg_left (hh.trans (le_add_of_nonneg_left
    (by positivity))) (by norm_num))

lemma short_trivial (ht : 1 ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (ha : IsCoprime a g) (h : Fintype.card K ≤ 9)
    (hs : 2*s < t) (hu : s < t+1-d) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      budget (Fintype.card K) (t+1+s) (t+1) d := by
  let q : ℝ := Fintype.card K
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hr := Real.sq_sqrt (zero_le_one.trans hq)
  have hh := short_2 (Real.one_le_sqrt.mpr hq)
    (show Real.sqrt q ≤ 3 from Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; unfold q; exact_mod_cast h⟩) ht hs hu
  have hw := mul_le_mul_of_nonneg_right hh (pow_nonneg (Real.sqrt_nonneg q) s)
  rw [mul_right_comm,← pow_two,← pow_mul,
    Nat.mul_comm,pow_mul,hr] at hw
  have h0 := via_trivial hg ha (show g.natDegree ≤ t+1+s by omega) d
  rw [he,Nat.add_sub_cancel_left] at h0
  rw [budget_split (by positivity) ht]
  exact h0.trans (mul_le_mul_of_nonneg_left (hw.trans (le_add_of_nonneg_right
    (by positivity))) (by norm_num))
end Small
end GammaProg
end
end

/- Edges -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Small
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ} {q : ℝ}

lemma select (ht : 1 ≤ t) (hd : d ≤ t) (s : ℕ) :
    (t+1+s-d).choose (s+1) * (t+1+s).choose d ≤ t.choose d * B t s := by
  rw [mul_comm,Nat.choose_symm_of_eq_add (show t+1+s-d=(s+1)+(t-d) by omega),
    ← Nat.choose_mul hd,mul_comm,
    Nat.choose_symm_of_eq_add (show t+1+s=t+(s+1) by omega)]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega : t+1+s ≤ 2*t+s))

lemma short_budget (hq : 0 ≤ q) (ht : 1 ≤ t) (hd : d ≤ t)
    (h : Real.sqrt q^s ≤ Real.sqrt q * (t+1+s-d).choose (s+1)) :
    2 * (q^s*(t+1+s).choose d) ≤ budget q (t+1+s) (t+1) d := by
  rw [budget_split hq ht]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)
  have he : q^s = Real.sqrt q^s * Real.sqrt q^s := by
    rw [← pow_two,← pow_mul,mul_comm s,pow_mul,Real.sq_sqrt hq]
  rw [he,mul_right_comm]
  calc
    _ ≤ Real.sqrt q * (t+1+s-d).choose (s+1) * (t+1+s).choose d * Real.sqrt q^s := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
        (by positivity)
    _ = ((t+1+s-d).choose (s+1) * (t+1+s).choose d : ℕ) * Real.sqrt q^(s+1) := by
      rw [Nat.cast_mul,pow_succ]
      ring
    _ ≤ _ := by
      rw [← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (select ht hd s)) (by positivity)

theorem short_range (ht : 1 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (ha : IsCoprime a g)
    (h : Real.sqrt (Fintype.card K)^s ≤ Real.sqrt (Fintype.card K) * (t+1+s-d).choose (s+1)) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      budget (Fintype.card K) (t+1+s) (t+1) d := by
  have hw := via_trivial hg ha (show g.natDegree ≤ t+1+s by omega) d
  rw [he,Nat.add_sub_cancel_left] at hw
  exact hw.trans (short_budget (by positivity) ht hd h)

theorem endpoints (hm : 2 ≤ m) (hn : m ≤ n) (hd : d < m) (hg : g ∈ mon m)
    (ha : IsCoprime a g) (hs : n ≤ m+1) :
    |prog n d g a - mean n d g| ≤ budget (Fintype.card K) n m d := by
  obtain ⟨hmon,he⟩ := mem_mon_iff.mp hg
  obtain _|t := m
  · omega
  let s := n-(t+1)
  have he' : t+1+s = n := Nat.add_sub_of_le hn
  rw [← he']
  apply short_range (by omega) (by omega) hmon he ha
  have h1 : 1 ≤ Real.sqrt (Fintype.card K) := Real.one_le_sqrt.mpr
    (Nat.one_le_cast.mpr Fintype.card_pos)
  refine (pow_le_pow_right₀ h1 (show s ≤ 1 by unfold s; omega)).trans ?_
  rw [pow_one]
  exact le_mul_of_one_le_right (by positivity)
    (Nat.one_le_cast.mpr (Nat.choose_pos (by omega)))
end Small
end GammaProg
end
end

/- Cauchy -/
section
noncomputable section
open Polynomial Finset Filter Metric
open scoped Classical Topology
namespace GammaProg.Analytic

def expand (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

lemma expanded {f : ℂ → ℂ} (k : ℕ) :
    PowerSeries.coeff k (expand f) = iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [expand,PowerSeries.coeff_mk]

lemma expand_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    expand (f*g) = expand f * expand g := by
  ext n
  rw [expanded,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_div]
  refine sum_congr rfl fun i hi => ?_
  have he := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  simp only [expanded]
  have a : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have b : ((n-i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have c : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h : (n.choose i : ℂ)*i.factorial*(n-i).factorial = n.factorial := by exact_mod_cast he
  field_simp
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0)*h

lemma poly_iter (p : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z => p.eval z) 0 = (derivative^[n] p).eval 0 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',show deriv (fun z => p.eval z) =
      (fun z => p.derivative.eval z) by funext z; exact p.deriv,
      ih,Function.iterate_succ_apply]

lemma expand_poly (p : ℂ[X]) : expand (fun z => p.eval z) = (p : PowerSeries ℂ) := by
  ext n
  rw [expanded,poly_iter,← coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,
    Nat.descFactorial_self,nsmul_eq_mul,Polynomial.coeff_coe,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

lemma expand_one {f : ℂ → ℂ} (h : f =ᶠ[𝓝 0] (fun _ => (1:ℂ))) : expand f = 1 := by
  ext n
  rw [expanded,(h.iteratedDeriv n).eq_of_nhds,iteratedDeriv_const,PowerSeries.coeff_one]
  split
  · subst n; simp
  simp

lemma expand_inv (p : ℂ[X]) (h : p.eval 0 ≠ 0) :
    expand (fun z => (p.eval z)⁻¹) * (p : PowerSeries ℂ) = 1 := by
  have hp : AnalyticAt ℂ (fun z => p.eval z) 0 :=
    p.differentiable.analyticAt _
  rw [← expand_poly]
  refine (expand_mul (hp.inv h) hp).symm.trans ?_
  apply expand_one
  filter_upwards [hp.continuousAt.eventually_ne h] with z hz
  exact inv_mul_cancel₀ hz

theorem reciprocal_cauchy {p : ℂ[X]} {f : PowerSeries ℂ} {r M : ℝ}
    (hf : f * (p : PowerSeries ℂ) = 1) (hr : 0 < r)
    (hn : ∀ z : ℂ, ‖z‖ ≤ r → p.eval z ≠ 0)
    (hm : ∀ z : ℂ, ‖z‖ = r → ‖(p.eval z)⁻¹‖ ≤ M) (k : ℕ) :
    ‖PowerSeries.coeff k f‖ ≤ M / r^k := by
  have h₀ := hn 0 (by simpa using hr.le)
  have hx := expand_inv p h₀
  have he : f = expand (fun z => (p.eval z)⁻¹) := by
    calc
      f = f * (expand (fun z => (p.eval z)⁻¹) * (p : PowerSeries ℂ)) := by rw [hx,mul_one]
      _ = _ := by rw [mul_left_comm,hf,mul_one]
  have hd : DiffContOnCl ℂ (fun z => (p.eval z)⁻¹) (ball (0:ℂ) r) := by
    refine DifferentiableOn.diffContOnCl_ball ?_ (Set.Subset.refl _)
    intro z hz
    exact (p.differentiable z).differentiableWithinAt.inv (hn z (by simpa using hz))
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hd
    (fun z hz => hm z (by simpa using hz))
  rw [he,expanded,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  rwa [div_mul_eq_mul_div,mul_comm M]
end Analytic
end GammaProg
end
end

/- Chord -/
section
noncomputable section
open Polynomial Finset Real
open scoped Classical
namespace GammaProg.Analytic

lemma chord {r x : ℝ} (hr : 0 < r) (hr' : r < 1) (hx : |x| ≤ r) :
    -(2 * log (1-x)) ≤ log (1/(1-r^2)) + x/r * log ((1+r)/(1-r)) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have h₁ : 0 < 1-r := sub_pos.mpr hr'
  have h₂ : 0 < 1+r := by positivity
  have hr₂ : 0 < 1-r^2 := by nlinarith
  have h : -1 ≤ x/r := by rw [le_div_iff₀ hr]; linarith
  have h' : x/r ≤ 1 := (div_le_one hr).mpr hu
  have hh := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1-r ∈ Set.Ioi (0:ℝ) from h₁) (show 1+r ∈ Set.Ioi (0:ℝ) from h₂)
    (show 0 ≤ (1+x/r)/2 by linarith) (show 0 ≤ (1-x/r)/2 by linarith)
    (by ring)
  simp only [smul_eq_mul] at hh
  rw [show (1+x/r)/2*(1-r)+(1-x/r)/2*(1+r) = 1-x by field_simp; ring] at hh
  rw [one_div,log_inv,show 1-r^2=(1-r)*(1+r) by ring,log_mul h₁.ne' h₂.ne',
    log_div h₂.ne' h₁.ne']
  linarith

lemma single {z : ℂ} {r : ℝ} (hr : 0 < r) (hr' : r < 1) (hz : ‖z‖ ≤ r) :
    2 * log ‖(1-z)⁻¹‖ ≤ log (1/(1-r^2)) + z.re/r * log ((1+r)/(1-r)) := by
  have h := (Complex.abs_re_le_norm z).trans hz
  have ha : 1-z.re ≤ ‖1-z‖ := by simpa using Complex.re_le_norm (1-z)
  have h₀ : 0 < 1-z.re := by linarith [(le_abs_self z.re).trans h]
  rw [norm_inv,log_inv]
  linarith [chord hr hr' h,Real.log_le_log h₀ ha]

variable {I : Type} [Fintype I]

lemma chord_sum {r : ℝ} {z : I → ℂ} (hr : 0 < r) (hr' : r < 1)
    (hz : ∀ i, ‖z i‖ ≤ r) :
    2 * log ‖(∏ i, (1-z i))⁻¹‖ ≤
      Fintype.card I * log (1/(1-r^2)) + (∑ i, z i).re/r * log ((1+r)/(1-r)) := by
  have hn (i : I) (_ : i ∈ univ) : ‖(1-z i)⁻¹‖ ≠ 0 := by
    have hi : z i ≠ 1 := fun he => by simpa [he] using (hz i).trans_lt hr'
    exact norm_ne_zero_iff.mpr (inv_ne_zero (sub_ne_zero.mpr (Ne.symm hi)))
  rw [← prod_inv_distrib,norm_prod,log_prod hn,mul_sum]
  refine (sum_le_sum fun i _ => single hr hr' (hz i)).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,← sum_div,Complex.re_sum]

lemma log_consts :
    log (100/19) ≤ 2*log (23/10) ∧ 3*log 19 ≤ 2*log 83 := by
  have h1 := log_le_log (by norm_num : (0:ℝ) < 100/19)
    (by norm_num : (100:ℝ)/19 ≤ (23/10)^2)
  have h2 := log_le_log (by norm_num : 0 < (19:ℝ)^3) (by norm_num : (19:ℝ)^3 ≤ 83^2)
  rw [log_pow] at h1
  rw [log_pow,log_pow] at h2
  norm_num at h1 h2
  exact ⟨h1,h2⟩

lemma product_nine {z : I → ℂ} {t : ℕ} (ht : Fintype.card I ≤ t)
    (hz : ∀ i, ‖z i‖ ≤ 9/10) (hs : ‖∑ i, z i‖ ≤ (9/10)*3) :
    ‖(∏ i, (1-z i))⁻¹‖ ≤ 83*(23/10:ℝ)^t := by
  rcases (norm_nonneg ((∏ i, (1-z i))⁻¹)).eq_or_lt with h|h
  · rw [← h]; positivity
  apply (log_le_log_iff h (by positivity)).mp
  have hc := chord_sum (by norm_num : (0:ℝ) < 9/10) (by norm_num) hz
  rw [show 1/(1-(9/10:ℝ)^2) = 100/19 by norm_num,
    show (1+(9/10:ℝ))/(1-9/10) = 19 by norm_num] at hc
  have he : (∑ i, z i).re/(9/10) ≤ 3 := by
    linarith [(Complex.re_le_norm _).trans hs]
  have h1 := mul_le_mul (Nat.cast_le.mpr ht) log_consts.1
    (log_nonneg (by norm_num)) (Nat.cast_nonneg _)
  have h2 := (mul_le_mul_of_nonneg_right he (log_nonneg (by norm_num : (1:ℝ) ≤ 19))).trans
    log_consts.2
  rw [log_mul (by norm_num) (by positivity),log_pow]
  linarith
end Analytic
end GammaProg
end
end

/- Radius -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Analytic
open RH
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g : K[X]}
variable {χ : MulChar (AdjoinRoot g) ℂ} {t r : ℕ}

lemma psi_one (χ : MulChar (AdjoinRoot g) ℂ) : psi χ 1 = charCoeff χ 1 := by
  have he := tw_log_derivative χ 1
  simpa [RH.coeff_zero] using he

lemma first_sum (hg : g.Monic) {α : Fin r → ℂ}
    (ha : ∀ n : ℕ, 1 ≤ n → psi χ n = powers α n) :
    ‖∑ i, α i‖ ≤ (Fintype.card K : ℝ) := by
  have hh := ha 1 le_rfl
  simp only [powers,pow_one,sum_neg_distrib,psi_one] at hh
  rw [← norm_neg,← hh,charCoeff]
  let _ := quotientFintype hg
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (1:ℝ) (fun i _ => character_norm χ _)).trans ?_
  rw [card_mon,pow_one,nsmul_eq_mul,mul_one]

lemma certified_roots (hg : g.Monic) (hs : Squarefree g) (hχ : χ ≠ 1) :
    ∃ r ≤ g.natDegree-1, ∃ α : Fin r → ℂ,
      twistPoly χ = (∏ i, eulerFactor (α i)) ∧
      (∀ i, ‖α i‖ ≤ Real.sqrt (Fintype.card K)) ∧
      ‖∑ i, α i‖ ≤ (Fintype.card K : ℝ) := by
  obtain ⟨r,hr,α,he,ha⟩ := both_factors hg hχ
  obtain ⟨d,hd,B,hB,h⟩ := psi_ray hχ hg hs
  have hh (i : ℕ) (hi : 1 ≤ i) : ‖powers α (d*i)‖ ≤ B*Real.sqrt (Fintype.card K)^(d*i) := by
    rw [← ha _ (Nat.mul_pos hd hi)]
    exact h i hi
  exact ⟨r,hr,α,he,ray_poles hd hB (by positivity) hh,first_sum hg ha⟩

lemma radial {S : ℝ} (hs : 0 < S) (hS : S ≤ 3) {α : Fin r → ℂ}
    (hr : r ≤ t) (hα : ∀ i, ‖α i‖ ≤ S) (ha : ‖∑ i, α i‖ ≤ S^2)
    {f : PowerSeries ℂ}
    (hf : f * ((∏ i, eulerFactor (α i) : ℂ[X]) : PowerSeries ℂ) = 1) (k : ℕ) :
    ‖PowerSeries.coeff k f‖ ≤ 83 * (23/10:ℝ)^t * (10/9:ℝ)^k * S^k := by
  let ρ := (9/10)/S
  have hp : 0 < ρ := by unfold ρ; positivity
  have hz : ρ*S = 9/10 := div_mul_cancel₀ _ hs.ne'
  have hd (z : ℂ) (h : ‖z‖ ≤ ρ) (i : Fin r) : ‖α i*z‖ ≤ 9/10 := by
    rw [norm_mul,mul_comm]
    exact (mul_le_mul h (hα i) (norm_nonneg _) hp.le).trans_eq hz
  have ht : Fintype.card (Fin r) ≤ t := by simpa
  refine (reciprocal_cauchy (M := 83*(23/10:ℝ)^t) hf hp ?_ ?_ k).trans ?_
  · intro z h
    simp only [eval_prod,eulerFactor,eval_sub,eval_one,eval_mul,eval_C,eval_X]
    apply prod_ne_zero_iff.mpr
    intro i _
    have hx : ‖α i*z‖ < 1 := (hd z h i).trans_lt (by norm_num)
    exact sub_ne_zero.mpr (fun h' => by rw [← h',norm_one] at hx; exact (lt_irrefl _ hx))
  · intro z h
    simp only [eval_prod,eulerFactor,eval_sub,eval_one,eval_mul,eval_C,eval_X]
    refine product_nine (z := fun i => α i*z) ht (hd z h.le) ?_
    rw [← sum_mul,norm_mul,h,mul_comm]
    refine (mul_le_mul_of_nonneg_left ha hp.le).trans ?_
    rw [pow_two,← mul_assoc,hz]
    gcongr
  · rw [div_eq_mul_inv,← inv_pow,show ρ⁻¹=10/9*S by unfold ρ; rw [inv_div]; ring,
      mul_pow,← mul_assoc]

lemma mob_nine (hg : g.Monic) (hs : Squarefree g) (hχ : χ ≠ 1)
    (hq : Fintype.card K ≤ 9) (k : ℕ) :
    ‖mob χ k‖ ≤ 83 * (23/10:ℝ)^(g.natDegree-1) * (10/9:ℝ)^k *
      Real.sqrt (Fintype.card K)^k := by
  obtain ⟨r,hr,α,he,hα,ha⟩ := certified_roots hg hs hχ
  have hf := inverse_twist hg hχ
  rw [he] at hf
  have hv : Real.sqrt (Fintype.card K) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast hq⟩
  have hn : ‖∑ i, α i‖ ≤ Real.sqrt (Fintype.card K)^2 := by
    rwa [Real.sq_sqrt (by positivity)]
  simpa only [PowerSeries.coeff_mk] using radial (by positivity) hv hr hα hn hf k
end Analytic
end GammaProg
end
end

/- Bridge -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Small
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ} {q S : ℝ}

lemma six (ht : 1 ≤ t) (he : t ≤ 6) (hs : 3*t ≤ s+1) :
    3^t * (2*t+s).choose (t-1) ≤ 3 * B t s := by
  have hu : 3^t * t.ascFactorial t ≤ 3 * (3*t+1).ascFactorial t := by
    interval_cases t <;> decide
  have hh := hu.trans (Nat.mul_le_mul_left 3 (Nat.ascFactorial_le t (by omega : 3*t+1 ≤ s+2)))
  have hp : 0 < t.ascFactorial t := by
    cases t with
    | zero => omega
    | succ t => exact Nat.ascFactorial_pos t (t+1)
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc 3 (B t s),← ratio_id ht]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    Nat.mul_le_mul_left ((2*t+s).choose (t-1)) hh

lemma allowance (ht : 1 ≤ t) (hs : 3*t ≤ s+1) :
    3 * B t s ≤ 2 * A t s := by
  apply le_of_mul_le_mul_right _ (show 0 < 2*t by omega)
  calc
    _ = B t s * (3*(2*t)) := by ring
    _ ≤ B t s * (2*(s+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (B t s * (s+1)) := by ring
    _ = _ := by
      unfold A B
      rw [Nat.choose_succ_right_eq,Nat.add_sub_cancel,mul_assoc]

lemma combine (hS : 0 ≤ S) (hq : S ≤ 3) (ht : 1 ≤ t) (hs : 3*t ≤ s+1) (d : ℕ) :
    (t.choose d : ℝ) * (3 * B t s) * S^(s+1) ≤
    2*(((t+1).choose d : ℝ)*A t s*S^s + (t.choose d : ℝ)*B t s*S^(s+1)) := by
  have hc : (t.choose d : ℝ) ≤ (t+1).choose d :=
    Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
  have ha : (B t s : ℝ)*S ≤ 2 * A t s := by
    refine (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans ?_
    rw [mul_comm]
    exact_mod_cast allowance ht hs
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul hc ha (by positivity) (by positivity))
    (pow_nonneg hS s)
  rw [pow_succ]
  linarith

lemma six_budget (hq : 0 ≤ q) (hr : Real.sqrt q ≤ 3) (ht : 1 ≤ t)
    (he : t ≤ 6) (hs : 3*t ≤ s+1) (d : ℕ) :
    charBudget q (t+1+s) (t+1) d ≤ budget q (t+1+s) (t+1) d := by
  have hh : Real.sqrt q ^ t * Nat.multichoose t (t+1+s-d) ≤ 3 * (B t s : ℝ) := by
    refine (mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg q) hr _)
      (Nat.cast_le.mpr (multi_le_long ht s d)) (by positivity) (by positivity)).trans ?_
    exact_mod_cast six ht he hs
  rw [charBudget,Nat.add_sub_cancel,budget_split hq ht]
  calc
    _ = t.choose d * (Real.sqrt q^t * Nat.multichoose t (t+1+s-d)) *
        Real.sqrt q^(s+1) := by
      rw [show t+1+s=t+(s+1) by omega,pow_add]
      ring_nf
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (Nat.cast_nonneg _)) (by positivity)).trans (combine (Real.sqrt_nonneg _) hr ht hs d)
end Small
end GammaProg
end
end

/- Growth -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Small
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ} {q S : ℝ}

lemma margin (ht : 7 ≤ t) : 83 * 11^t ≤ 2 * B t (3*t-1) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t ≤ 8
    · unfold B
      interval_cases t <;> rw [Nat.choose_eq_factorial_div_factorial (by decide)] <;> decide
    have hi := ih (t-2) (by omega) (by omega)
    have hw := B_step (t-2) (3*(t-2)-1) 2 6
    rw [show t-2+2=t by omega,show 3*(t-2)-1+6=3*t-1 by omega] at hw
    calc
      _ = 83 * 11^(t-2) * 11^2 := by rw [mul_assoc,← pow_add,show t-2+2=t by omega]
      _ ≤ 2 * B (t-2) (3*(t-2)-1) * (2*2+6).choose 6 := Nat.mul_le_mul hi (by decide)
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hw

def cost (t s : ℕ) : ℝ := 83 * (23/10:ℝ)^t * (10/9:ℝ)^(t+1+s) * 3^t

lemma cost_initial (ht : 7 ≤ t) : cost t (3*t-1) ≤ 2 * (B t (3*t-1) : ℝ) := by
  unfold cost
  rw [show t+1+(3*t-1)=4*t by omega,pow_mul]
  calc
    _ = 83 * ((23/10:ℝ) * (10/9:ℝ)^4 * 3)^t := by rw [mul_pow,mul_pow]; ring
    _ ≤ 83 * (11:ℝ)^t := by gcongr; norm_num
    _ ≤ _ := by exact_mod_cast margin ht

lemma cost_le (ht : 7 ≤ t) (hs : 3*t ≤ s+1) (hu : s ≤ 4*t) :
    cost t s ≤ 2 * (B t s : ℝ) := by
  induction s, (show 3*t-1 ≤ s by omega) using Nat.le_induction with
  | base => exact cost_initial ht
  | succ s h ih =>
    have hc := ih (by omega) (by omega)
    have hr : (10/9:ℝ)*(s+2) ≤ 2*t+s+1 := by
      have h1 : (7:ℝ) ≤ t := by exact_mod_cast ht
      have h2 : (s:ℝ)+1 ≤ 4*t := by exact_mod_cast hu
      linarith
    have he : cost t (s+1) = cost t s * (10/9:ℝ) := by
      unfold cost
      rw [← add_assoc (t+1) s,pow_succ]
      ring
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < s+2 by positivity)
    rw [he,mul_assoc,mul_assoc,B_ratio (by omega)]
    exact (mul_le_mul hc hr (by positivity) (by positivity)).trans_eq (mul_assoc _ _ _)

lemma cost_general (hS : 0 ≤ S) (hr : S ≤ 3) (ht : 7 ≤ t) (hs : 3*t ≤ s+1)
    (hu : s ≤ 4*t) (d : ℕ) :
    83 * (23/10:ℝ)^t * (10/9:ℝ)^(t+1+s-d) * S^t ≤ 2 * (B t s : ℝ) := by
  refine le_trans ?_ (cost_le ht hs hu)
  unfold cost
  gcongr
  · norm_num
  · omega
end Small
end GammaProg
end
end

/- Nine -/
section
noncomputable section
open Polynomial Finset GammaBezoutAux
open scoped Classical
namespace GammaProg.Small
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]}
variable {n m t s d : ℕ} {q S : ℝ}

lemma middle_nine (ht : 7 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (hsq : Squarefree g) (ha : IsCoprime a g) (h : Fintype.card K ≤ 9)
    (hs : 3*t ≤ s+1) (hu : s ≤ 4*t) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      budget (Fintype.card K) (t+1+s) (t+1) d := by
  let S := Real.sqrt (Fintype.card K)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hr : S ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast h⟩
  rw [budget_split (by positivity) (by omega : 1 ≤ t)]
  refine reduction hg ha (by positivity) fun χ hχ => ?_
  have h1 := (sharp_coeffs hg hsq hχ d (t+1+s-d)).1
  have h2 := Analytic.mob_nine hg hsq hχ h (t+1+s-d)
  rw [he,Nat.add_sub_cancel] at h1 h2
  have hdn : d ≤ t+1+s := by omega
  rw [tw_eq χ hdn,norm_mul]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = (t.choose d : ℝ) * (83 * (23/10:ℝ)^t * (10/9:ℝ)^(t+1+s-d) * S^t) * S^(s+1) := by
      have hpow : S^d * S^(t+1+s-d) = S^t * S^(s+1) := by
        rw [← pow_add,← pow_add,Nat.add_sub_of_le hdn,Nat.add_assoc,Nat.add_comm 1 s]
      dsimp only [S] at *
      linear_combination (t.choose d : ℝ) * (83 * (23/10:ℝ)^t * (10/9:ℝ)^(t+1+s-d)) * hpow
    _ ≤ (t.choose d : ℝ) * (2*B t s) * S^(s+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cost_general hS hr ht hs hu d)
        (Nat.cast_nonneg _)) (by positivity)
    _ ≤ _ := by
      unfold S
      have ht' : 0 ≤ ((t+1).choose d : ℝ)*A t s*Real.sqrt (Fintype.card K)^s := by positivity
      linarith

lemma split (ht : 1 ≤ t) (hd : d ≤ t) (hg : g.Monic) (he : g.natDegree = t+1)
    (hsq : Squarefree g) (ha : IsCoprime a g) (h : Fintype.card K ≤ 9) (s : ℕ) :
    |prog (t+1+s) d g a - mean (t+1+s) d g| ≤
      budget (Fintype.card K) (t+1+s) (t+1) d := by
  by_cases hs : s+2 ≤ 3*t
  · by_cases hu : t ≤ 2*s ∨ t+1-d ≤ s
    · exact short_pair ht hd hg he ha h hs hu
    exact short_trivial ht hg he ha h (by omega) (by omega)
  have hS : Real.sqrt (Fintype.card K) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast h⟩
  by_cases hu : 4*t ≤ s
  · apply long_range ht hd hg he hsq ha
    have hx : (4:ℝ)*t ≤ s := by exact_mod_cast hu
    have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
    nlinarith
  by_cases he' : t ≤ 6
  · have hw := via_chars hg hsq ha (show d ≤ t+1+s by omega)
    rw [he] at hw
    exact hw.trans (six_budget (by positivity) hS ht he' (by omega) _)
  exact middle_nine (by omega) hd hg he hsq ha h (by omega) (by omega)

theorem small_fields (h : Fintype.card K ≤ 9) (hm : 2 ≤ m) (hn : m ≤ n) (hd : d < m)
    (hg : g ∈ mon m) (hsq : Squarefree g) (ha : IsCoprime a g) :
    |prog n d g a - mean n d g| ≤ budget (Fintype.card K) n m d := by
  obtain ⟨hmon,he⟩ := mem_mon_iff.mp hg
  obtain _|t := m
  · omega
  simpa only [Nat.add_sub_of_le hn] using split (t := t) (d := d) (by omega) (by omega)
    hmon he hsq ha h (n-(t+1))
end Small
end GammaProg
end
end
