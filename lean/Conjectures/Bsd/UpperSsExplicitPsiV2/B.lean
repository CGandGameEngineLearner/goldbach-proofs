import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaB
import Conjectures.Bsd.ClosureErZetaZeroFreeTheory

/-!
Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
OAI/NumberTheory/RankCircuits/Analytic/Zeta/{Growth,Peel,Decay,Partial}.
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaB.Zeta

/-! Order-one growth from factorial moments. -/

section GrowthSec

open Real
variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

def bill (j : ℕ) : ℝ := (j+1 : ℝ) * 2^j

lemma le_bill (j : ℕ) : (2 : ℝ)^j ≤ bill j := by
  unfold bill
  exact le_mul_of_one_le_left (by positivity) (by have := Nat.cast_nonneg (α := ℝ) j; linarith)

lemma one_le_bill (j : ℕ) : 1 ≤ bill j :=
  (one_le_pow₀ (by norm_num)).trans (le_bill j)

private lemma fac (j : ℕ) :
    Gamma (((2 : ℝ)^(j+2)) + 1) ≤ exp (8 * bill j) := by
  let n := 2^(j+2)
  have hn : (n : ℝ) = 2^(j+2) := by simp [n]
  rw [← hn, Gamma_nat_eq_factorial]
  calc
    _ ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    _ ≤ exp (j+2) ^ n := by
      gcongr
      rw [hn, ← Nat.cast_ofNat (R := ℝ) (n := 2)]
      simpa [← exp_nat_mul] using
        pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
          (show 2 ≤ exp 1 by linarith [Real.add_one_le_exp 1]) (j+2)
    _ ≤ _ := by
      rw [← exp_nat_mul, hn, exp_le_exp]
      unfold bill
      rw [pow_add]
      have := pow_pos (two_pos (α := ℝ)) j
      have hj := Nat.cast_nonneg (α := ℝ) j
      nlinarith

private lemma moment_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j : ℕ, ∃ x : ℝ, 4 * 2^j + 1 ≤ x ∧
      (moment K x).toReal ≤ exp (A * bill j) := by
  refine ⟨|C K| * 10 + copies K * 8 + |(logits K 2).re|, by positivity, fun j ↦ ?_⟩
  have hj : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
  have hb1 := one_le_bill j
  have hb2 := le_bill j
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = ((2 : ℝ)^(j+2) + 1) * k K := ⟨_, rfl⟩
  have h4 : (2:ℝ)^(j+2) = 4 * 2^j := by rw [pow_add]; ring
  have hlo : 4 * 2^j + 1 ≤ x := by
    rw [hxdef, h4]; rcases k_cases K with h | h <;> rw [h] <;> push_cast <;> nlinarith
  have hhi : x ≤ 10 * bill j := by
    rw [hxdef, h4]; rcases k_cases K with h | h <;> rw [h] <;> push_cast <;> nlinarith
  refine ⟨x,hlo,?_⟩
  have hx1 : 1 < x := by linarith
  rw [moment_real K hx1, infFactor,
    show x / k K = 2^(j+2)+1 by rw [hxdef]; exact mul_div_cancel_right₀ _ (k_pos K).ne']
  have hp : 0 < Gamma (((2 : ℝ)^(j+2)) + 1) := Gamma_pos_of_pos (by positivity)
  have e1 : exp (C K * x) ≤ exp (|C K| * (10 * bill j)) := by
    rw [exp_le_exp]
    have hx0 : 0 ≤ x := by linarith
    nlinarith [le_abs_self (C K), abs_nonneg (C K), mul_le_mul_of_nonneg_left hhi (abs_nonneg (C K)),
      mul_le_mul_of_nonneg_right (le_abs_self (C K)) hx0]
  have e2 : (Gamma (((2 : ℝ)^(j+2)) + 1) / 2) ^ copies K ≤ exp (8 * bill j) ^ copies K := by
    apply pow_le_pow_left₀ (by positivity)
    linarith [fac j]
  have e3 : exp (logits K x).re ≤ exp (|(logits K 2).re| * bill j) := by
    rw [exp_le_exp]
    have h := logits_anti K (σ := 2) (by norm_num) (show 2 ≤ x by linarith)
    have h' : (logits K 2).re ≤ |(logits K 2).re| * bill j := by
      nlinarith [le_abs_self (logits K 2).re, abs_nonneg (logits K 2).re]
    norm_num at h
    linarith
  calc
    _ ≤ exp (|C K| * (10 * bill j)) * exp (8 * bill j)^copies K *
        exp (|(logits K 2).re| * bill j) := by
      gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
      exact le_of_eq (by ring)

lemma growth : ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (s : ℂ), ‖s‖ ≤ 4 * 2^j →
    ‖xi K s‖ ≤ exp (C * bill j) := by
  obtain ⟨A,hA,h⟩ := moment_bound K
  have hp := pole_positive K
  refine ⟨A + 8 + (pole K + 2), by positivity, fun j s hs ↦ ?_⟩
  obtain ⟨x,hx,hm⟩ := h j
  have hj := one_le_bill j
  have hi := le_bill j
  have hs' : ‖s-1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s 1
  have hB := Real.add_one_le_exp (4*bill j)
  have hpj : (0:ℝ) < 2^j := by positivity
  have he := core_bound K s (x := x) (by linarith)
    (by linarith [Complex.re_le_norm s]) (by linarith [neg_abs_le s.re, Complex.abs_re_le_norm s])
  have hm0 : 0 ≤ (moment K x).toReal := ENNReal.toReal_nonneg
  have he' : ‖xi K s - pole K‖ ≤ 2 * exp ((A+8)*bill j) := by
    calc
      _ ≤ exp (4*bill j) * exp (4*bill j) * (exp (A*bill j) + exp (A*bill j)) :=
        he.trans (by gcongr <;> linarith)
      _ = _ := by
        have : Real.exp ((A+8)*bill j) =
            Real.exp (4*bill j) * Real.exp (4*bill j) * Real.exp (A*bill j) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [this]; ring
  have h1 : 1 ≤ exp ((A+8)*bill j) := Real.one_le_exp_iff.mpr (by positivity)
  have h2 : pole K + 2 ≤ exp ((pole K + 2) * bill j) := by
    nlinarith [Real.add_one_le_exp ((pole K + 2) * bill j)]
  have ht := norm_add_le (xi K s - pole K) (pole K)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hp.le] at ht
  rw [add_mul, exp_add]
  have hE1 : 0 ≤ exp ((A+8)*bill j) := (exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left h2 hE1, mul_le_mul_of_nonneg_right h1 hp.le]

end GrowthSec

/-! Peeling zeros on dyadic disks. -/

section PeelSec

open Complex Metric Filter Set
open scoped Topology

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

lemma pole_ne : (pole K : ℂ) ≠ 0 := by exact_mod_cast (pole_positive K).ne'

lemma normxi_entire : Differentiable ℂ (normxi K) :=
  (xi_entire K).div_const _

lemma normxi_zero : normxi K 0 = 1 := by
  rw [normxi, ← xi_symm, sub_zero, xi_one, div_self (pole_ne K)]

lemma order_cast (z : ℂ) :
    (analyticOrderNatAt (normxi K) z : ℕ∞) = analyticOrderAt (normxi K) z := by
  apply ENat.natCast_toNat
  intro h
  have h0 := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
    (normxi_entire K).analyticAt).mp h
  have h1 := normxi_zero K
  rw [h0] at h1
  simp at h1

variable {K}

namespace Spectrum
variable (w : Spectrum K)
abbrev z := w.1

lemma root : xi K w.z = 0 := by
  have h : analyticOrderAt (normxi K) w.z ≠ 0 := by
    rw [← order_cast]
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) w.2.isLt).ne'
  have hz := (analyticOrderAt_ne_zero.mp h).2
  exact (div_eq_zero_iff.mp hz).resolve_right (pole_ne K)

lemma strip : w.z.re ∈ Ioo (0 : ℝ) 1 := zeros_strip K w.root

lemma ne : w.z ≠ 0 := fun e ↦ (by simpa [e] using w.strip.1)

def sheet (s : ℂ) := (s - w.z) / (-w.z)

omit [IsGalois ℚ K] in
lemma sheet_diff (s : ℂ) : HasDerivAt w.sheet (1 / -w.z) s :=
  ((hasDerivAt_id' s).sub_const w.z).div_const _

omit [IsGalois ℚ K] in
lemma sheet_entire : Differentiable ℂ w.sheet := fun s ↦ (w.sheet_diff s).differentiableAt

lemma sheet_nz {s : ℂ} (h : s ≠ w.z) : w.sheet s ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr h) (neg_ne_zero.mpr w.ne)

lemma sheet_order (s : ℂ) : analyticOrderAt w.sheet s = if s = w.z then 1 else 0 := by
  split
  · apply (w.sheet_entire.analyticAt s).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    · simp [sheet, *]
    · rw [(w.sheet_diff s).deriv]
      exact div_ne_zero one_ne_zero (neg_ne_zero.mpr w.ne)
  · exact analyticOrderAt_eq_zero.mpr (.inr (w.sheet_nz ‹_›))

end Spectrum

def missing (S : Finset (Spectrum K)) (s : ℂ) : ℕ∞ :=
  ∑ n, if (⟨s,n⟩ : Spectrum K) ∈ S then 0 else 1

omit [IsGalois ℚ K] in
lemma missing_step {S : Finset (Spectrum K)} {w : Spectrum K}
    (h : w ∉ S) (s : ℂ) :
    missing S s = (if s = w.z then 1 else 0) + missing (insert w S) s := by
  have h1 : (if s = w.z then 1 else 0 : ℕ∞) = ∑ n, if (⟨s,n⟩ : Spectrum K) = w then 1 else 0 := by
    split
    · obtain ⟨z,n⟩ := w
      obtain rfl : s = z := ‹_›
      simp
    · symm; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (fun e ↦ ‹¬ s = w.z› (congrArg Sigma.fst e))
  rw [h1, missing, missing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases e : (⟨s,n⟩ : Spectrum K) = w <;> simp [e,h]

structure Residual (S : Finset (Spectrum K)) (g : ℂ → ℂ) : Prop where
  hd : Differentiable ℂ g
  factor (s) : normxi K s = (∏ w ∈ S, w.sheet s) * g s
  ord (s) : analyticOrderAt g s = missing S s

lemma peel (S : Finset (Spectrum K)) : ∃ g, Residual S g := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨normxi K, normxi_entire K, by simp, by simp [missing, order_cast]⟩
  | @insert w S hw ih =>
    obtain ⟨g,hg⟩ := ih
    have hz : g w.z = 0 := by
      apply apply_eq_zero_of_analyticOrderAt_ne_zero
      rw [hg.ord, missing_step hw]; simp
    let f (s) := -w.z * dslope g w.z s
    have hd : Differentiable ℂ f :=
      (differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr
        hg.hd.differentiableOn)).const_mul _
    have he : g = w.sheet * f := by
      funext s
      unfold f
      rw [Pi.mul_apply, Spectrum.sheet, ← mul_assoc, div_mul_cancel₀ _ (neg_ne_zero.mpr w.ne)]
      exact (show _ from (sub_smul_dslope g w.z s).trans (by rw [hz, sub_zero])).symm
    refine ⟨f, hd, fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [hg.factor, Finset.prod_insert hw, he, Pi.mul_apply]; ac_rfl
    · have h := (hg.ord s).trans (missing_step hw s)
      rw [he, analyticOrderAt_mul (w.sheet_entire.analyticAt s) (hd.analyticAt s), w.sheet_order] at h
      split at h <;> simpa using h

variable {S : Finset (Spectrum K)} {g : ℂ → ℂ}

lemma Residual.zero (h : Residual S g) : g 0 = 1 := by
  rw [← normxi_zero K, h.factor, Finset.prod_eq_one, one_mul]
  intro w _
  rw [Spectrum.sheet, zero_sub, div_self (neg_ne_zero.mpr w.ne)]

variable (K)

lemma peel_bound : ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (S : Finset (Spectrum K)) (g : ℂ → ℂ),
    (∀ w ∈ S, ‖w.z‖ ≤ 2^j) → Residual S g →
    (S.card : ℝ) ≤ C * bill j ∧
      ∀ s, ‖s‖ ≤ 2^j → ‖g s‖ ≤ Real.exp (C * bill j) := by
  obtain ⟨A,hA,h⟩ := growth K
  let D := |Real.log (pole K)|
  let C := A+D
  have hp := pole_positive K
  have hD : 0 ≤ D := abs_nonneg _
  refine ⟨C, add_pos_of_pos_of_nonneg hA hD, fun j S g hS hg ↦ ?_⟩
  have hj := one_le_bill j
  have hx : 0 < (2 : ℝ)^j := by positivity
  have hnorm (z) (hz : ‖z‖ = 4 * 2^j) : ‖normxi K z‖ ≤ Real.exp (C * bill j) := by
    rw [normxi, norm_div, norm_real, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
    refine (h j z hz.le).trans ?_
    rw [← Real.exp_log hp, ← Real.exp_add, Real.exp_le_exp]
    have h1 : -Real.log (pole K) ≤ D := neg_le_abs _
    have h2 : D ≤ D * bill j := le_mul_of_one_le_right hD hj
    simp only [C, add_mul]
    linarith
  have hb (s : ℂ) (hs : ‖s‖ ≤ 2^j) :
      ‖g s‖ ≤ Real.exp (C * bill j - S.card) := by
    refine norm_le_of_forall_mem_frontier_norm_le (U := ball 0 (4 * 2^j)) isBounded_ball
      hg.hd.diffContOnCl ?_ (subset_closure (mem_ball_zero_iff.mpr (by linarith)))
    rw [frontier_ball _ (by positivity)]
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
    refine le_trans ?_ (hnorm z hz)
    rw [hg.factor, norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← mul_one (S.card : ℝ), Real.exp_nat_mul, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun w hw ↦ ?_
    refine Real.exp_one_lt_d9.le.trans ?_
    rw [Spectrum.sheet, norm_div, norm_neg, le_div_iff₀ (norm_pos_iff.mpr w.ne)]
    linarith [norm_sub_norm_le z w.z, hS w hw, norm_nonneg w.z]
  constructor
  · have h0 := hb 0 (by simp)
    rw [hg.zero, norm_one, Real.one_le_exp_iff] at h0
    exact sub_nonneg.mp h0
  · intro s hs
    exact (hb s hs).trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) S.card]))

lemma spectrum_finite (j : ℕ) : {w : Spectrum K | ‖w.z‖ ≤ 2^j}.Finite := by
  by_contra hinf
  obtain ⟨C,_,h⟩ := peel_bound K
  obtain ⟨n,hn⟩ := exists_nat_gt (C * bill j)
  obtain ⟨S,hS,rfl⟩ := Set.Infinite.exists_subset_card_eq hinf n
  obtain ⟨g,hg⟩ := peel S
  exact hn.not_ge (h j S g (fun _ hw ↦ hS hw) hg).1

def packet (j : ℕ) := (spectrum_finite K j).toFinset

variable {K}

@[simp] lemma mem_packet {j : ℕ} {w : Spectrum K} :
    w ∈ packet K j ↔ ‖w.z‖ ≤ 2^j := Finite.mem_toFinset _

lemma Residual.nz {j : ℕ} (h : Residual (packet K j) g) (s : ℂ) (hs : ‖s‖ ≤ 2^j) :
    g s ≠ 0 := by
  intro he
  have ho := analyticOrderAt_ne_zero.mpr ⟨h.hd.analyticAt s, he⟩
  rw [h.ord] at ho
  simp [missing, Spectrum.z, hs] at ho

variable (K)

lemma packet_mono : Monotone (packet K) := by
  intro i j h w hw
  exact mem_packet.mpr ((mem_packet.mp hw).trans (pow_le_pow_right₀ (by norm_num) h))

lemma packet_top : Tendsto (packet K) atTop atTop := by
  refine tendsto_atTop.mpr fun S ↦ ?_
  exact S.eventually_all.mpr fun w _ ↦ by
    simp only [mem_packet]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually (eventually_ge_atTop _)

lemma packet_card : ∃ C : ℝ, 0 < C ∧ ∀ j, ((packet K j).card : ℝ) ≤ C * bill j := by
  obtain ⟨C,hC,h⟩ := peel_bound K
  refine ⟨C,hC,fun j ↦ ?_⟩
  obtain ⟨g,hg⟩ := peel (packet K j)
  exact (h _ _ _ (fun _ hw ↦ mem_packet.mp hw) hg).1

lemma countable_spectrum : Countable (Spectrum K) := by
  have : (Set.univ : Set (Spectrum K)).Countable := by
    refine (Set.countable_iUnion (fun j ↦ (spectrum_finite K j).countable)).mono ?_
    intro w _
    obtain ⟨j,h⟩ := pow_unbounded_of_one_lt ‖w.z‖ (show (1 : ℝ) < 2 by norm_num)
    exact mem_iUnion.mpr ⟨j,h.le⟩
  exact Set.countable_univ_iff.mp this

end PeelSec

/-! Dyadic decay bounds. -/

section DecaySec

open Real Set Filter

variable {K : Type*} [Field K] [NumberField K]

namespace Spectrum

variable (w : Spectrum K)

def h := 1 + ‖w.z‖
def mass := 1 / (‖w.z‖ * ‖1-w.z‖)

lemma h_one : 1 ≤ w.h := by unfold h; simp
lemma h_pos : 0 < w.h := lt_of_lt_of_le zero_lt_one w.h_one

variable [IsGalois ℚ K]

lemma one_sub_ne : 1 - w.z ≠ 0 :=
  sub_ne_zero.mpr (fun e ↦ (by simpa [← e] using w.strip.2))

lemma mass_pos : 0 < w.mass :=
  one_div_pos.mpr (mul_pos (norm_pos_iff.mpr w.ne) (norm_pos_iff.mpr w.one_sub_ne))

end Spectrum

variable (K) [IsGalois ℚ K]

lemma mass_bound : ∃ B : ℝ, 0 < B ∧ ∀ w : Spectrum K, w.mass * w.h ^ 2 ≤ B := by
  obtain ⟨B,hB⟩ := ((spectrum_finite K 1).image (fun w ↦ w.mass * w.h ^ 2)).bddAbove
  refine ⟨max B 8, lt_max_of_lt_right (by norm_num), fun w ↦ ?_⟩
  by_cases hw : ‖w.z‖ ≤ 2^1
  · exact (hB ⟨w,hw,rfl⟩).trans (le_max_left ..)
  apply le_sup_of_le_right
  rw [Spectrum.mass, one_div, inv_mul_le_iff₀ (by have := w.ne; have := w.one_sub_ne; positivity)]
  have ht := norm_sub_norm_le w.z 1
  rw [norm_sub_rev, norm_one] at ht
  unfold Spectrum.h
  push_neg at hw
  norm_num at hw
  have ha := norm_nonneg w.z
  nlinarith [mul_le_mul_of_nonneg_left ht ha]

private lemma gap {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    a ≤ 4 * (1 - (2:ℝ)^(-a)) := by
  rw [rpow_neg (by norm_num)]
  have h₁ : (2:ℝ)^a ≤ 2 := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha').trans
    (rpow_one _).le
  have h₂ : log 2 * a + 1 ≤ (2:ℝ)^a := by
    rw [rpow_def_of_pos (by norm_num)]
    exact add_one_le_exp _
  have h₃ : a * 2^a ≤ 4 * (2^a - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha.le, Real.log_two_gt_d9]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^a)
  rwa [mul_assoc, sub_mul, one_mul, inv_mul_cancel₀ (by positivity)]

lemma weighted_mass :
    ∃ D : ℝ, 0 < D ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∀ S : Finset (Spectrum K), ∑ w ∈ S, w.mass * w.h ^ (1-a) ≤ D / a^2 := by
  obtain ⟨B,hB,hb⟩ := mass_bound K
  obtain ⟨C,hC,hc⟩ := packet_card K
  let F := 4 * C * B
  have hF : 0 < F := by unfold F; positivity
  refine ⟨F * 16, by positivity, fun a ha ha' S ↦ ?_⟩
  let r := (2:ℝ)^(-a)
  have hr : 0 < r := by unfold r; positivity
  have hg : a ≤ 4*(1-r) := gap ha ha'
  have block (n : ℕ) (T : Finset (Spectrum K)) (lo : ∀ w ∈ T, 2^n ≤ w.h)
      (hi : ∀ w ∈ T, w.h < 2^(n+1)) :
      ∑ w ∈ T, w.mass * w.h ^ (1-a) ≤ F * ((n+1 : ℝ)*r^n) := by
    have hT : T ⊆ packet K (n+1) := by
      intro w hw
      refine mem_packet.mpr ?_
      have := hi w hw
      simp only [Spectrum.h] at this
      linarith
    have hcard := (Nat.cast_le.mpr (Finset.card_le_card hT)).trans (hc (n+1))
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^n)
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _w ∈ T, B * r^n := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have hrw : w.h ^ (-a) ≤ r^n := by
          rw [show r^n = ((2:ℝ)^n)^(-a) by
            rw [← rpow_natCast_mul (by norm_num), mul_comm, rpow_mul_natCast (by norm_num)]]
          exact rpow_le_rpow_of_nonpos (by positivity) (lo w hw) (by linarith)
        rw [sub_eq_add_neg, rpow_add w.h_pos, rpow_one]
        have hm := w.mass_pos
        have hhp := w.h_pos
        have hra : 0 < w.h ^ (-a) := rpow_pos_of_pos w.h_pos _
        calc w.mass * (w.h * w.h ^ (-a)) * 2^n ≤ w.mass * (w.h * w.h ^ (-a)) * w.h := by
              gcongr; exact lo w hw
          _ = (w.mass * w.h ^ 2) * w.h ^ (-a) := by ring
          _ ≤ B * r^n := mul_le_mul (hb w) hrw hra.le hB.le
      _ = (T.card:ℝ) * (B * r^n) := by simp
      _ ≤ _ := by
        have hh : (T.card:ℝ) ≤ 4*C*(n+1)*2^n := by
          refine hcard.trans ?_
          unfold bill
          push_cast
          rw [pow_succ]
          have := pow_pos (two_pos (α := ℝ)) n
          have hn := Nat.cast_nonneg (α := ℝ) n
          nlinarith [mul_nonneg (mul_nonneg hC.le hn) this.le]
        exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans
          (le_of_eq (by simp only [F]; ring))
  have blocks (n : ℕ) (T : Finset (Spectrum K)) (hi : ∀ w ∈ T, w.h < 2^n) :
      ∑ w ∈ T, w.mass * w.h ^ (1-a) ≤ F * ∑ j ∈ Finset.range n, (j+1 : ℝ)*r^j := by
    induction n generalizing T with
    | zero =>
      have : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        (hi w hw).not_ge (by simpa using w.h_one)
      simp [this]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add,
        ← Finset.sum_filter_add_sum_filter_not T (fun w ↦ w.h < 2^n)]
      exact add_le_add (ih _ fun _ hw ↦ (Finset.mem_filter.mp hw).2)
        (block _ _ (fun _ hw ↦ not_lt.mp (Finset.mem_filter.mp hw).2)
          (fun w hw ↦ hi w (Finset.mem_filter.mp hw).1))
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ∀ w ∈ S, w.h < 2^n :=
    (S.eventually_all.mpr fun w _ ↦
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually (eventually_gt_atTop w.h)).exists
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs : HasSum (fun j : ℕ ↦ (j+1 : ℝ) * r^j) (1/(1-r)^2) := by
    simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 hr1
  refine (blocks n S hn).trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hF.le
  refine (hs.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans ?_
  have h1r : 0 < 1 - r := by linarith
  rw [hs.tsum_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma summable_weighted_mass {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Summable (fun w : Spectrum K ↦ w.mass * w.h ^ (1-a)) :=
  let ⟨_,_,h⟩ := weighted_mass K
  summable_of_sum_le (fun w ↦ mul_nonneg w.mass_pos.le (rpow_nonneg w.h_pos.le _)) (h a ha ha')

lemma summable_mass : Summable (Spectrum.mass (K := K)) := by
  simpa using summable_weighted_mass K zero_lt_one le_rfl

end DecaySec

/-! Hadamard log derivative identity. -/

section PartialSec

open Complex Metric Filter Set
open scoped Topology

lemma anchored {U : Set ℂ} (ho : IsOpen U) (hp : IsPreconnected U)
    {L g : ℂ → ℂ} {b : ℂ} (hb : b ∈ U)
    (h0 : exp (L b) = g b)
    (hl : ∀ z ∈ U, HasDerivAt L (logDeriv g z) z)
    (hg : ∀ z ∈ U, DifferentiableAt ℂ g z)
    (hn : ∀ z ∈ U, g z ≠ 0) {z} (hz : z ∈ U) : exp (L z) = g z := by
  have hd (w) (hw : w ∈ U) : HasDerivAt (fun w ↦ exp (L w) / g w) 0 w := by
    refine ((hl w hw).cexp.div (hg w hw).hasDerivAt (hn w hw)).congr_deriv ?_
    rw [logDeriv_apply, mul_assoc, div_mul_cancel₀ _ (hn w hw), sub_self, zero_div]
  have h := ho.is_const_of_deriv_eq_zero hp
    (fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt) (fun w hw ↦ (hd w hw).deriv)
    hz hb
  rw [h0, div_self (hn b hb)] at h
  exact (div_eq_one_iff_eq (hn z hz)).mp h

private lemma slope {R M : ℝ} (hr : 0 < R) (hm : 0 < M)
    {g : ℂ → ℂ} (h0 : g 0 = 1) (hd : Differentiable ℂ g)
    (hn : ∀ z ∈ ball 0 R, g z ≠ 0)
    (hb : ∀ z ∈ ball 0 R, ‖g z‖ ≤ Real.exp M)
    {z : ℂ} (hz : ‖z‖ < R/4) :
    ‖logDeriv g z - logDeriv g 0‖ ≤
      (2 * (4*M/(R/4))) / (R/4) * ‖z‖ := by
  have hd' : DifferentiableOn ℂ (logDeriv g) (ball 0 R) :=
    hd.deriv.differentiableOn.div hd.differentiableOn hn
  obtain ⟨L,h0L,hl⟩ := hd'.isExactOn_ball.with_val_at 0 0
  have hdL : DifferentiableOn ℂ L (ball 0 R) :=
    fun w hw ↦ (hl w hw).differentiableAt.differentiableWithinAt
  have hmL : MapsTo L (ball 0 R) {x | x.re ≤ M} := by
    intro w hw
    have he := anchored isOpen_ball (convex_ball _ _).isPreconnected (mem_ball_self hr)
      (by simp [h0L,h0]) hl (fun w _ ↦ hd w) hn hw
    exact Real.exp_le_exp.mp (by rw [← norm_exp, he]; exact hb w hw)
  have hbL {w : ℂ} (hw : ‖w‖ < R/2) : ‖L w‖ ≤ 2*M := by
    have hw0 := norm_nonneg w
    refine (borelCaratheodory_zero hm hdL hmL hr
      (mem_ball_zero_iff.mpr (by linarith)) h0L).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hb' {w : ℂ} (hw : ‖w‖ < R/4) : ‖logDeriv g w‖ ≤ 4*M/(R/4) := by
    have hw0 := norm_nonneg w
    have hs {x} (hx : x ∈ ball w (R/4)) : ‖x‖ < R/2 := by
      rw [mem_ball, dist_eq_norm] at hx
      linarith [norm_sub_norm_le x w]
    rw [← (hl w (mem_ball_zero_iff.mpr (by linarith))).deriv]
    refine norm_deriv_le_div_of_mapsTo_ball (hdL.mono ?_) ?_ (by positivity)
    · exact fun x hx ↦ mem_ball_zero_iff.mpr (by linarith [hs hx])
    · intro x hx
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le (L x) (L w), hbL (hs hx), hbL (w := w) (by linarith)]
  rw [← dist_eq_norm, ← dist_zero_right z]
  refine dist_le_div_mul_dist_of_mapsTo_ball
    (hd'.mono (ball_subset_ball (by linarith))) ?_ (mem_ball_zero_iff.mpr hz)
  intro w hw
  rw [mem_closedBall, dist_eq_norm, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hb' (mem_ball_zero_iff.mp hw)) (hb' (by simp; linarith)))

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

lemma Residual.xi_pitch {S : Finset (Spectrum K)} {g : ℂ → ℂ} (h : Residual S g)
    {s : ℂ} (hz : xi K s ≠ 0) :
    logDeriv (xi K) s = (∑ w ∈ S, 1/(s - w.z)) + logDeriv g s := by
  have hx (t) : xi K t = ((∏ w ∈ S, w.sheet t) * g t) * pole K := by
    rw [← h.factor, normxi, div_mul_cancel₀ _ (pole_ne K)]
  have hg : Jet g (logDeriv g s) s := by
    rw [logDeriv_apply]
    refine Jet.of_deriv (h.hd s).hasDerivAt (fun e ↦ hz ?_)
    rw [hx, e, mul_zero, zero_mul]
  have hs (w : Spectrum K) : Jet w.sheet (1/(s - w.z)) s := by
    have hn : s ≠ w.z := fun e ↦ hz (e ▸ w.root)
    have he : 1/(s - w.z) = (1 / -w.z) / w.sheet s := by
      rw [Spectrum.sheet, div_div_div_cancel_right₀ (neg_ne_zero.mpr w.ne)]
    rw [he]
    exact Jet.of_deriv (w.sheet_diff _) (w.sheet_nz hn)
  have hp (T : Finset (Spectrum K)) : Jet (fun t ↦ ∏ w ∈ T, w.sheet t)
      (∑ w ∈ T, 1/(s - w.z)) s := by
    induction T using Finset.induction_on with
    | empty => simp; exact Jet.const _ one_ne_zero
    | @insert w T hw ih =>
      simp only [Finset.sum_insert hw, Finset.prod_insert hw]
      exact (hs w).mul ih
  have hj := ((hp S).mul hg).mul (Jet.const _ (pole_ne K))
  rw [add_zero] at hj
  exact (hj.congr (Eventually.of_forall hx)).logDeriv_eq

lemma summable_geo' {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1) :
    Summable (fun n : ℕ ↦ (n+1 : ℝ)*r^n) := by
  have h : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr]; exact hlt
  simpa [add_mul] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 h).add (summable_geometric_of_lt_one hr hlt)

private lemma residual_diff {g : ℕ → ℂ → ℂ}
    (hg : ∀ j, Residual (packet K j) (g j)) (s : ℂ) :
    Tendsto (fun j ↦ logDeriv (g j) s - logDeriv (g j) 0) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := peel_bound K
  refine squeeze_zero_norm' ?_
    ((summable_geo' (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      (128*C*‖s‖)).tendsto_atTop_zero
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_gt_atTop (4*‖s‖))] with j hj
  have hb := (h _ _ _ (fun _ hw ↦ mem_packet.mp hw) (hg j)).2
  refine (slope (by positivity) (mul_pos hC (by linarith [one_le_bill j]))
    (hg j).zero (hg j).hd
    (fun z hz ↦ (hg j).nz _ (mem_ball_zero_iff.mp hz).le)
    (fun z hz ↦ hb _ (mem_ball_zero_iff.mp hz).le) (by linarith)).trans (le_of_eq ?_)
  rw [bill, inv_pow]
  field_simp
  ring

def Spectrum.fraction (w : Spectrum K) (s : ℂ) :=
  (1/(s-w.z) - 1/(1-s-w.z))/2

variable (K)

lemma pitch_symm (s : ℂ) : logDeriv (xi K) (1-s) = -logDeriv (xi K) s := by
  have h := (xi_entire K (1-s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub 1)
  simp only [Function.comp_def, xi_symm] at h
  rw [logDeriv_apply, logDeriv_apply, h.deriv, xi_symm]
  ring

lemma partial_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun j ↦ ∑ w ∈ packet K j, w.fraction s) atTop (𝓝 (formGrad K s)) := by
  choose g hg using fun j ↦ peel (packet K j)
  have h := (tendsto_const_nhds (x := formGrad K s)).sub
    (((residual_diff hg s).sub (residual_diff hg (1-s))).div_const 2)
  rw [sub_zero, zero_div, sub_zero] at h
  refine h.congr fun j ↦ ?_
  have jet := xi_jet K hs
  simp only [Spectrum.fraction, ← Finset.sum_div, Finset.sum_sub_distrib, sub_sub_sub_cancel_right]
  rw [eq_sub_of_add_eq ((hg j).xi_pitch jet.nz).symm,
    eq_sub_of_add_eq ((hg j).xi_pitch ((xi_symm K _).trans_ne jet.nz)).symm, pitch_symm, jet.logDeriv_eq]
  ring

end PartialSec

end Conjectures.Bsd.ErUpperMegaB.Zeta
