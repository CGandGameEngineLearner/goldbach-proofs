import Mathlib

/-!
# A common integer window for two estimates of Ω(|p-b|)

Karalis–Cleveland, v4, Corollary 1.15 uses distinct hypotheses for the
bounded Gaussian window and the upper tail. The two registered propositions
below use overlapping windows. The main theorem is
`KcTransitionAudit.frozen_clt_tail_incompatible`. The last lemma gives
the sequential meaning of a displacement cutoff that can depend on accuracy.
-/

namespace KcTransitionAudit

section Frozen

/-- Literal frozen proposition for `L-goldbach-kc-omega-beyond-pb-clt`. -/
noncomputable def FrozenClt : Prop := by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sb : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let P : ℤ → ℕ := fun b => sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}
    let gP : ℤ → ℝ := fun b => ((P b : ℝ) - 1)/((P b : ℝ) - 2)
    let Phi : ℤ → ℝ → ℕ → ℝ := fun b ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*((p:ℝ)-ξ)) else 1
    let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
    let w : ℤ → ℕ → ℝ := fun b h => if h = 0 then 1 else gP b
    let Sr : ℤ → ℕ → ℕ → ℝ := fun b x r => ∑ h ∈ Finset.range (r+1), w b h * ((P b : ℝ)^h)⁻¹ * (Real.log (Real.log (x:ℝ)))^(r-h) / ((Nat.factorial (r-h) : ℝ))
    ∀ b : ℤ, b ≠ 0 → Even b → ∀ C : ℝ, (P b : ℝ) < C → ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 ≤ j →
      let L2 : ℝ := Real.log (Real.log (x:ℝ))
      let r : ℕ := j - 1
      |(r : ℝ) - (P b : ℝ) * L2| ≤ M * Real.sqrt ((P b : ℝ) * L2) → (r : ℝ) ≤ C * L2 →
      let u : ℝ := ((r : ℝ) - (P b : ℝ) * L2) / Real.sqrt ((P b : ℝ) * L2)
      let PhiU : ℝ := (1 / Real.sqrt (2 * Real.pi)) * MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Iic u)) (fun t : ℝ => Real.exp (-(t^2)/2))
      ∃ G : ℝ, Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter (fun p => Nat.Prime p ∧ p ≠ P b), Real.exp ((P b : ℝ) * Real.log (1 - 1/(p:ℝ))) * Phi b (P b : ℝ) p) Filter.atTop (nhds G) ∧
      let main : ℝ := gP b * (Sb b / Real.Gamma (1 + (P b:ℝ)) * Real.exp ((P b:ℝ) * Real.log (1 - 1/(P b:ℝ))) * G) * (x:ℝ) * (Real.log (x:ℝ))^((P b) - 2) / ((P b : ℝ)^(r)) * PhiU
      |(pib b j x : ℝ) - main| ≤ ε * main

/-- Literal frozen proposition for `L-goldbach-kc-omega-beyond-pb-tail`. -/
noncomputable def FrozenTail : Prop := by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sb : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let P : ℤ → ℕ := fun b => sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}
    let gP : ℤ → ℝ := fun b => ((P b : ℝ) - 1)/((P b : ℝ) - 2)
    let Phi : ℤ → ℝ → ℕ → ℝ := fun b ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*((p:ℝ)-ξ)) else 1
    let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
    let w : ℤ → ℕ → ℝ := fun b h => if h = 0 then 1 else gP b
    let Sr : ℤ → ℕ → ℕ → ℝ := fun b x r => ∑ h ∈ Finset.range (r+1), w b h * ((P b : ℝ)^h)⁻¹ * (Real.log (Real.log (x:ℝ)))^(r-h) / ((Nat.factorial (r-h) : ℝ))
    ∀ b : ℤ, b ≠ 0 → Even b → ∀ C : ℝ, (P b : ℝ) < C → ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 2 ≤ j →
      let L2 : ℝ := Real.log (Real.log (x:ℝ))
      let r : ℕ := j - 1
      K * Real.sqrt L2 ≤ (r : ℝ) - (P b : ℝ) * L2 → (r : ℝ) ≤ C * L2 →
      ∃ G : ℝ, Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter (fun p => Nat.Prime p ∧ p ≠ P b), Real.exp ((P b : ℝ) * Real.log (1 - 1/(p:ℝ))) * Phi b (P b : ℝ) p) Filter.atTop (nhds G) ∧
      let M : ℝ := gP b * (Sb b / Real.Gamma (1 + (P b:ℝ)) * Real.exp ((P b:ℝ) * Real.log (1 - 1/(P b:ℝ))) * G) * (x:ℝ) * (Real.log (x:ℝ))^((P b) - 2) / ((P b : ℝ)^(r))
      |(pib b j x : ℝ) - M| ≤ ε * M ∧
      (1/(P b:ℝ) - ε) * (pib b j x : ℝ) ≤ (pib b (j+1) x : ℝ) ∧ (pib b (j+1) x : ℝ) ≤ (1/(P b:ℝ) + ε) * (pib b j x : ℝ)

end Frozen

section Parameters

open Filter

/-- Integer witnesses for the common range of the two frozen estimates. -/
theorem rounded_parameters (L : ℝ) (hL : 4 ≤ L) :
    ∃ r : ℕ, 1 ≤ r ∧ Real.sqrt L ≤ (r : ℝ) - 3 * L ∧
      (r : ℝ) ≤ 4 * L ∧ |(r : ℝ) - 3 * L| ≤ 2 * Real.sqrt (3 * L) ∧
      ((r : ℝ) - 3 * L) / Real.sqrt (3 * L) ≤ 1 := by
  let r := ⌈3 * L + Real.sqrt L⌉₊
  have hLpos : 0 < L := by linarith
  have hL3 : 0 < 3 * L := by positivity
  have hs := Real.sqrt_nonneg L
  have hsq := Real.sq_sqrt hLpos.le
  have htwo : 2 ≤ Real.sqrt L := (Real.le_sqrt (by norm_num) hLpos.le).2 (by linarith)
  have hs1 : Real.sqrt L + 1 ≤ L := by nlinarith [sq_nonneg (Real.sqrt L - 1)]
  have hs2 : Real.sqrt L + 1 ≤ Real.sqrt (3 * L) := by
    apply (Real.le_sqrt (by positivity) hL3.le).2
    nlinarith
  have hround : 3 * L + Real.sqrt L ≤ (r : ℝ) := Nat.le_ceil _
  have hround' : (r : ℝ) < 3 * L + Real.sqrt L + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hrpos : 0 < r := Nat.lt_ceil.mpr (by simp only [Nat.cast_zero]; positivity)
  have hleft : Real.sqrt L ≤ (r : ℝ) - 3 * L := by linarith
  have hright : (r : ℝ) - 3 * L ≤ Real.sqrt (3 * L) := by linarith
  refine ⟨r, hrpos, hleft, by linarith, ?_, (div_le_one (Real.sqrt_pos.2 hL3)).2 hright⟩
  rw [abs_of_nonneg (hs.trans hleft)]
  linarith [Real.sqrt_nonneg (3 * L)]

theorem common_cutoffs (a b : ℕ) :
    ∃ x : ℕ, a ≤ x ∧ b ≤ x ∧ 2 ≤ x ∧ 4 ≤ Real.log (Real.log (x : ℝ)) := by
  have ht : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hx : ∀ᶠ x : ℕ in atTop, a ≤ x ∧ b ≤ x ∧ 2 ≤ x ∧
      4 ≤ Real.log (Real.log (x : ℝ)) := by
    filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b, eventually_ge_atTop 2,
      ht.eventually_ge_atTop 4] with x ha hb hx hl
    exact ⟨ha, hb, hx, hl⟩
  exact hx.exists

/-- A positive main term cannot satisfy both relative errors at a fixed Gaussian cutoff. -/
theorem incompatible_errors (A p c h : ℝ) (hA : 0 < A) (hc : c ≤ h) (hh : h < 1)
    (ht : |p - A| ≤ ((1-h)/4) * A)
    (hg : |p - A*c| ≤ ((1-h)/4) * (A*c)) : False := by
  let ε : ℝ := (1-h)/4
  have he : 0 < ε := by dsimp [ε]; linarith
  have ht' : (1 - ε) * A ≤ p := by
    change |p - A| ≤ ε * A at ht
    linarith [(abs_le.mp ht).1]
  have hg' : p ≤ (1 + ε) * (A*c) := by
    change |p - A*c| ≤ ε * (A*c) at hg
    linarith [(abs_le.mp hg).2]
  have hcap : (1 + ε) * (A*c) ≤ ((1 + ε) * h) * A := by
    calc
      (1 + ε) * (A*c) = ((1 + ε)*A)*c := by ring
      _ ≤ ((1 + ε)*A)*h := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = ((1 + ε)*h)*A := by ring
  have hsep : (1 + ε)*h < 1 - ε := by
    have h4 : 0 < (1-h)*(3-h) := mul_pos (by linarith) (by linarith)
    dsimp [ε]
    nlinarith
  exact (not_lt_of_ge (ht'.trans (hg'.trans hcap))) (mul_lt_mul_of_pos_right hsep hA)

end Parameters

section Gaussian

open Set MeasureTheory

noncomputable def normalCdf (u : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) *
    MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Iic u))
      (fun t : ℝ => Real.exp (-(t^2)/2))

private lemma cdf_kernel_eq :
    (fun t : ℝ => Real.exp (-(t^2)/2)) =
      (fun t : ℝ => Real.exp (-(1/2 : ℝ)*t^2)) := by
  funext t
  congr 1
  ring

private lemma cdf_kernel_integrable :
    Integrable (fun t : ℝ => Real.exp (-(t^2)/2)) := by
  rw [cdf_kernel_eq]
  exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)

theorem normalCdf_mono : Monotone normalCdf := by
  intro a b hab
  unfold normalCdf
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact setIntegral_mono_set cdf_kernel_integrable.integrableOn
    (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)
    (Iic_subset_Iic.mpr hab).eventuallySubset

theorem normalCdf_one_lt : normalCdf 1 < 1 := by
  have htotal : (∫ t : ℝ, Real.exp (-(t^2)/2)) = Real.sqrt (2 * Real.pi) := by
    rw [cdf_kernel_eq, integral_gaussian]
    congr 1
    ring
  have htail : 0 < ∫ t in Ioi (1 : ℝ), Real.exp (-(t^2)/2) := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)
      cdf_kernel_integrable.integrableOn).2
    simp [Function.support, Real.exp_ne_zero]
  have hsplit := integral_add_compl (measurableSet_Iic (a := (1 : ℝ))) cdf_kernel_integrable
  rw [compl_Iic, htotal] at hsplit
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  unfold normalCdf
  rw [one_div, mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hs, one_mul]
  linarith

end Gaussian

section Euler

open Filter Finset
open scoped BigOperators Topology

theorem firstPrime_two :
    sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ (2 : ℤ))} = 3 := by
  let S : Set ℕ := {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ (2 : ℤ))}
  change sInf S = 3
  have h3 : 3 ∈ S := by
    change Nat.Prime 3 ∧ ¬ ((3 : ℤ) ∣ 2)
    decide
  have hmem : Nat.Prime (sInf S) ∧ ¬ (((sInf S : ℕ) : ℤ) ∣ 2) :=
    Nat.sInf_mem (s := S) ⟨3, h3⟩
  have hlo := hmem.1.two_le
  have hhi := Nat.sInf_le (s := S) h3
  have hne : sInf S ≠ 2 := by
    intro h
    exact hmem.2 (by rw [h]; decide)
  omega

private noncomputable def twinTerm (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1

/-- The product over all indices from 3 to n+2 is a telescoping minorant. -/
private theorem twin_range_bound (n : ℕ) :
    ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) ≤ ∏ p ∈ range (n + 3), twinTerm p := by
  induction n with
  | zero => norm_num [prod_range_succ, twinTerm]
  | succ n ih =>
    have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hc : (1 : ℝ) ≤ ((n : ℝ) + 2)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hd : 0 ≤ (1 : ℝ) - 1 / ((n : ℝ) + 2)^2 := by
      apply sub_nonneg.mpr
      exact (div_le_iff₀ (sq_pos_of_pos hb)).mpr (by simpa using hc)
    have hfactor : 1 - 1 / ((n : ℝ) + 2)^2 ≤ twinTerm (n + 3) := by
      unfold twinTerm
      split_ifs
      · push_cast
        ring_nf
        exact le_rfl
      · have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2)^2 := by positivity
        linarith
    have hprod : 0 ≤ ∏ p ∈ range (n + 3), twinTerm p :=
      le_trans (by positivity) ih
    calc
      _ = (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) * (1 - 1 / ((n : ℝ) + 2)^2) := by
        push_cast
        have hc' : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
        rw [hc']
        field_simp [ha.ne', hb.ne']
        ring
      _ ≤ (∏ p ∈ range (n + 3), twinTerm p) * twinTerm (n + 3) :=
        mul_le_mul ih hfactor hd hprod
      _ = _ := by
        rw [show n.succ + 3 = (n + 3) + 1 by omega]
        exact (prod_range_succ twinTerm (n + 3)).symm

private theorem twinTerm_bounds (p : ℕ) : 0 ≤ twinTerm p ∧ twinTerm p ≤ 1 := by
  unfold twinTerm
  split_ifs with hp
  · have hp' : (3 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (show 3 ≤ p from hp.2)
    have hsq : 1 ≤ ((p : ℝ) - 1)^2 := by
      nlinarith [sq_nonneg ((p : ℝ) - 2)]
    constructor
    · apply sub_nonneg.mpr
      exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hsq)).mpr (by simpa using hsq)
    · exact sub_le_self 1 (by positivity)
  · exact ⟨zero_le_one, le_rfl⟩

/-- The finite products indexed by arbitrary finite sets decrease and are bounded below. -/
theorem twin_factor_product_multipliable :
    Multipliable (fun p : ℕ =>
      if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) := by
  change Multipliable twinTerm
  let F (s : Finset ℕ) : ℝ := ∏ p ∈ s, twinTerm p
  have ha : Antitone F := Finset.prod_anti_set_of_le_one₀
    (fun p => (twinTerm_bounds p).1) (fun p => (twinTerm_bounds p).2)
  have hb : BddBelow (Set.range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact Finset.prod_nonneg (fun p _ => (twinTerm_bounds p).1)
  exact ⟨(⨅ s, F s), tendsto_atTop_ciInf ha hb⟩

theorem twin_factor_product_ge_half :
    (1 / 2 : ℝ) ≤ ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1 := by
  change (1 / 2 : ℝ) ≤ ∏' p, twinTerm p
  have hm : Multipliable twinTerm := twin_factor_product_multipliable
  apply ge_of_tendsto hm.hasProd.tendsto_prod_nat
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  let k := n - 3
  have heq : n = k + 3 := by dsimp [k]; omega
  calc
    (1 / 2 : ℝ) ≤ ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    _ ≤ ∏ p ∈ range (k + 3), twinTerm p := twin_range_bound k
    _ = _ := by rw [← heq]

theorem twin_factor_product_pos :
    0 < (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) :=
  lt_of_lt_of_le (by norm_num) twin_factor_product_ge_half

theorem local_singular_two_pos :
    0 < 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) *
      ∏ p ∈ (Int.natAbs (2 : ℤ)).primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have h : (Int.natAbs (2 : ℤ)).primeFactors.filter (fun p => 2 < p) = ∅ := by
    change (2 : ℕ).primeFactors.filter (fun p => 2 < p) = ∅
    simp [Nat.prime_two.primeFactors]
  rw [h, prod_empty, mul_one]
  exact mul_pos (by norm_num) twin_factor_product_pos

private noncomputable def eulerFactorTwo (p : ℕ) : ℝ :=
  Real.exp (3 * Real.log (1 - 1/(p : ℝ))) *
    (if Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ (2 : ℤ)) then
      1 + ((p : ℝ) - 1) * 3 / (((p : ℝ) - 2) * ((p : ℝ) - 3)) else 1)

noncomputable def eulerPartialTwo (y : ℕ) : ℝ :=
  ∏ p ∈ (range y).filter (fun p => Nat.Prime p ∧ p ≠ 3), eulerFactorTwo p

private theorem exp_triple_log {x : ℝ} (hx : 0 < x) :
    Real.exp (3 * Real.log x) = x^3 := by
  simpa only [Nat.cast_ofNat, Real.exp_log hx] using Real.exp_nat_mul (Real.log x) 3

private theorem eulerFactorTwo_two : eulerFactorTwo 2 = 1/8 := by
  unfold eulerFactorTwo
  rw [ite_eq_right (by rintro ⟨_, h, _⟩; omega), exp_triple_log (by norm_num)]
  norm_num

private theorem eulerFactorTwo_ge_one {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    1 ≤ eulerFactorTwo p := by
  have hp4 : 4 ≤ p := by have := hp.two_le; omega
  have hnd : ¬ ((p : ℤ) ∣ (2 : ℤ)) := by
    intro h
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 2) h
    omega
  unfold eulerFactorTwo
  rw [ite_eq_left ⟨hp, by omega, hnd⟩]
  let x : ℝ := p
  change 1 ≤ Real.exp (3 * Real.log (1 - 1/x)) *
    (1 + (x - 1)*3 / ((x - 2)*(x - 3)))
  have hx4 : 4 ≤ x := by
    change (4 : ℝ) ≤ (p : ℝ)
    exact_mod_cast hp4
  have hx : 0 < x := by linarith
  have hx2 : 0 < x - 2 := by linarith
  have hx3 : 0 < x - 3 := by linarith
  have hbase : 0 < 1 - 1/x := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ hx).mpr (by linarith)
  rw [exp_triple_log hbase]
  have identity : (1 - 1/x)^3 * (1 + (x-1)*3 / ((x-2)*(x-3))) - 1 =
      (6*x^3 - 16*x^2 + 11*x - 3) / (x^3 * (x-2) * (x-3)) := by
    field_simp [hx.ne', hx2.ne', hx3.ne']
    ring
  have hnum : 0 ≤ 6*x^3 - 16*x^2 + 11*x - 3 := by
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 6*x - 16 by linarith)]
  apply sub_nonneg.mp
  rw [identity]
  exact div_nonneg hnum (by positivity)

private theorem eulerPartialTwo_lower (y : ℕ) (hy : 3 ≤ y) :
    (1 / 8 : ℝ) ≤ eulerPartialTwo y := by
  let s := (range y).filter (fun p => Nat.Prime p ∧ p ≠ 3)
  have hs : 2 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two, by decide⟩
  have he : 1 ≤ ∏ p ∈ s.erase 2, eulerFactorTwo p := by
    apply one_le_prod₀
    intro p hp
    obtain ⟨h2, hmem⟩ := mem_erase.mp hp
    obtain ⟨_, hprime, h3⟩ := mem_filter.mp hmem
    exact eulerFactorTwo_ge_one hprime h2 h3
  change _ ≤ ∏ p ∈ s, eulerFactorTwo p
  rw [← prod_erase_mul _ _ hs, eulerFactorTwo_two]
  linarith

theorem pos_of_tendsto_eulerPartialTwo {G : ℝ} (h : Tendsto eulerPartialTwo atTop (𝓝 G)) :
    0 < G := by
  have hlow : (1 / 8 : ℝ) ≤ G := ge_of_tendsto h (by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with y hy
    exact eulerPartialTwo_lower y hy)
  exact lt_of_lt_of_le (by norm_num) hlow

end Euler

section Contradiction

open Filter

/-- The fixed-precision tail bound and the bounded-window Gaussian asymptotic
    cannot both hold for the literal frozen counting functions. -/
theorem frozen_clt_tail_incompatible : ¬ (FrozenClt ∧ FrozenTail) := by
  classical
  rintro ⟨clt, tail⟩
  let ε := (1 - normalCdf 1) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith [normalCdf_one_lt]
  have hP : ((sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ (2 : ℤ))} : ℕ) : ℝ) < 4 := by
    rw [firstPrime_two]
    norm_num
  have hb : Even (2 : ℤ) := ⟨1, by norm_num⟩
  obtain ⟨a, ha⟩ := clt (2 : ℤ) (by norm_num) hb 4 hP 2 (by norm_num) ε hε
  obtain ⟨b, hb⟩ := tail (2 : ℤ) (by norm_num) hb 4 hP 1 (by norm_num) ε hε
  obtain ⟨x, hxa, hxb, hx2, hL⟩ := common_cutoffs a b
  let L := Real.log (Real.log (x : ℝ))
  obtain ⟨r, hr, hleft, hcap, hwindow, hu⟩ := rounded_parameters L hL
  have cltAt := ha x hxa (r + 1) (by omega)
  have tailAt := hb x hxb (r + 1) (by omega)
  simp only [firstPrime_two, Nat.add_sub_cancel, Nat.cast_ofNat, one_mul] at cltAt tailAt
  obtain ⟨G, hG, hClt⟩ := cltAt hwindow hcap
  obtain ⟨G', hG', hTail, _⟩ := tailAt hleft hcap
  change Tendsto eulerPartialTwo atTop (nhds G) at hG
  change Tendsto eulerPartialTwo atTop (nhds G') at hG'
  have heq : G' = G := tendsto_nhds_unique hG' hG
  subst G'
  have hGpos := pos_of_tendsto_eulerPartialTwo hG
  let S : ℝ := 2 *
    (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) *
    ∏ p ∈ (Int.natAbs (2 : ℤ)).primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2)
  let A : ℝ := ((3 : ℝ) - 1) / (3 - 2) *
    (S / Real.Gamma (1 + 3) * Real.exp (3 * Real.log (1 - 1 / 3)) * G) *
    (x : ℝ) * (Real.log (x : ℝ))^((3 : ℕ) - 2) / (3 : ℝ)^r
  let q : ℝ := (((Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧
    ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - 2)) = r + 1)).card : ℝ)
  let u : ℝ := ((r : ℝ) - 3 * L) / Real.sqrt (3 * L)
  change |q - A| ≤ ε * A at hTail
  change |q - A * normalCdf u| ≤ ε * (A * normalCdf u) at hClt
  have hS : 0 < S := local_singular_two_pos
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hratio : 0 < ((3 : ℝ) - 1) / (3 - 2) := by norm_num
  have hgamma : 0 < Real.Gamma (1 + (3 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
  have hA : 0 < A := by
    dsimp only [A]
    positivity
  exact incompatible_errors A q (normalCdf u) (normalCdf 1) hA
    (normalCdf_mono hu) normalCdf_one_lt hTail hClt

end Contradiction

section Uniformity

open Filter

/-- At any fixed requested accuracy, a sufficiently large displacement cutoff
    exactly captures convergence along every sequence going to infinity in both
    sample size and displacement. -/
theorem uniform_tail_iff_all_sequences {α : Type*}
    (sample : α → ℕ) (displacement : α → ℝ) (good : α → Prop) :
    (∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ a : α,
      n₀ ≤ sample a → K ≤ displacement a → good a) ↔
    (∀ a : ℕ → α, Tendsto (fun n => sample (a n)) atTop atTop →
      Tendsto (fun n => displacement (a n)) atTop atTop →
      ∀ᶠ n in atTop, good (a n)) := by
  classical
  constructor
  · rintro ⟨K, _, n₀, H⟩ a hs hd
    filter_upwards [hs.eventually_ge_atTop n₀, hd.eventually_ge_atTop K] with n hsn hdn
    exact H _ hsn hdn
  · intro h
    by_contra hbad
    push Not at hbad
    have hex (n : ℕ) : ∃ z : α,
        n ≤ sample z ∧ (n : ℝ) + 1 ≤ displacement z ∧ ¬ good z :=
      hbad ((n : ℝ) + 1) (by positivity) n
    choose a ha hdisp hfail using hex
    have hs : Tendsto (fun n => sample (a n)) atTop atTop := by
      apply tendsto_atTop.mpr
      intro m
      filter_upwards [eventually_ge_atTop m] with n hn
      exact hn.trans (ha n)
    have hd : Tendsto (fun n => displacement (a n)) atTop atTop := by
      apply tendsto_atTop.mpr
      intro B
      have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      filter_upwards [hnat.eventually_ge_atTop B] with n hn
      linarith [hdisp n]
    obtain ⟨n, hn⟩ := (h a hs hd).exists
    exact hfail n hn

end Uniformity

end KcTransitionAudit
