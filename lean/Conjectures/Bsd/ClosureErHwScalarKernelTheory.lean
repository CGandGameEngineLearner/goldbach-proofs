import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaB
import Conjectures.Bsd.ClosureErZetaXiFormulaTheory
import Conjectures.Bsd.ClosureHwKernelFactsOfPnt

/- SPDX-License-Identifier: Apache-2.0
   Adapted in part from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   lean/OAI/NumberTheory/RankCircuits/Analytic/HW/{Table,Scalar,Lap}.lean.
   We identify the discrete windows with the finite patches of SeedTests
   and use LapZAux.Z_transform for the low part. The log derivative is
   obtained from the verified ErXi formula. Continuation only uses the
   cleared equation and thus does not divide by a potentially vanishing xi. -/

noncomputable section
namespace Conjectures.Bsd.ErUpperMegaB.HW
open Filter Set MeasureTheory ErXi.DirSeries Window
open scoped Topology Classical

/- Reduction to the verified finite window estimates. -/

section
lemma patch_as_finset (S : Set Nat.Primes) (x : ℝ) (f : PPIdx → ℝ) :
    (∑' q : PPIdx, if q.1 ∈ S ∧ |x - shift q| ≤ 1 then f q else 0) =
      ∑ q ∈ SeedTests.Window.patch S x, f q := by
  have H (q : PPIdx) : q ∈ SeedTests.Window.patch S x ↔ q.1 ∈ S ∧ |x - shift q| ≤ 1 :=
    (Set.Finite.mem_toFinset (SeedTests.Window.patch_finite S x))
  rw [tsum_eq_sum (s := SeedTests.Window.patch S x) (fun q h => if_neg (mt (H q).mpr h))]
  exact Finset.sum_congr rfl (fun q h => if_pos ((H q).mp h))

lemma scalar_Z (S : Set Nat.Primes) : Z S = SeedTests.Window.Z S := by
  funext x
  unfold Z SeedTests.Window.Z
  exact congrArg (· - tentMoment * (Real.exp (x/2) + Real.exp (-x/2)))
    (patch_as_finset S x (fun q => weight q * tent (x - shift q) * 1))

lemma from_seed_tests (S : Set Nat.Primes) (hp : PNT.Effective) (hS : Sᶜ.Finite) :
    KernelFacts S := by
  have h := ClosureHwKernelFactsOfPnt S hp hS
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, hC, h⟩ := h.patch_mass
    refine ⟨C, hC, fun x => ?_⟩
    unfold patchMass
    rw [patch_as_finset S x weight]
    exact h x
  · rw [scalar_Z]
    exact h.poly_Z
  · rw [scalar_Z]
    exact h.lap_Z

lemma scalar_lap (S : Set Nat.Primes) (hS : Sᶜ.Finite) (h : polyBound (Z S)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ σ in 𝓝[>] (0 : ℝ), |lap (Z S) σ| ≤ C := by
  rw [scalar_Z] at h ⊢
  exact ClosureHwKernelLapZ S hS h
end

/- Separation of low frequencies from the holomorphic tail. -/

section
namespace Table

variable (T : Table)
lemma coeff_norm (q : PP) : ‖T.coeff q‖ ≤ 2 := by
  have hp : (1:ℝ) ≤ q.k := by exact_mod_cast q.k_pos
  simp [coeff]
  exact (div_le_self (abs_nonneg _) hp).trans (T.bound q)

lemma coeff_diff (q : PP) : diff T.coeff q = (T.a q : ℂ) * (ErXi.PNT.logp q.p : ℂ) := by
  unfold diff coeff PP.y
  change _ * ((q.k * ErXi.PNT.logp q.p : ℝ) : ℂ) = _
  push_cast
  have hp : (q.k : ℂ) ≠ 0 := by exact_mod_cast q.k_pos.ne'
  field_simp

lemma coeff_abs {σ : ℝ} (h : 1 < σ) : Abs T.coeff σ :=
  abs_of_bound h 2 (by norm_num) T.coeff_norm

variable (S : Set Nat.Primes)

lemma split (q : PP) : (T.lo S).a q + (T.hi S).a q = T.a q := by
  simp [lo, hi]

lemma hi_abs (hS : Sᶜ.Finite) : Abs (T.hi S).coeff (2/5) := by
  have hf : {q : PP | q.p ∈ Sᶜ ∧ q.k ≤ 2}.Finite :=
    hS.prod ((Set.finite_Iic 2).preimage (Subtype.val_injective (p := fun n : ℕ => 0 < n)).injOn)
  have h : Abs (T.hi univ).coeff (2/5) := by
    refine abs_of_power_bound 3 (by norm_num) (by norm_num) 2 (by norm_num) (fun q hq => ⟨?_, coeff_norm _ _⟩)
    have hnot : ¬ q.k ≤ 2 := fun h => hq (by simp [coeff, hi, h])
    exact_mod_cast Nat.lt_of_not_ge hnot
  unfold Abs at h ⊢
  refine h.congr_cofinite ?_
  refine hf.subset ?_
  intro q hq
  contrapose! hq
  by_cases hp : q.p ∈ S
  · simp [coeff, hi, indicator, hp]
  · have hk : ¬ q.k ≤ 2 := fun hk => hq ⟨hp,hk⟩
    simp [coeff, hi, indicator, hk, not_le.mp hk]

lemma tone_abs {s : ℂ} (hs : 1/2 < s.re) : Abs (diff T.coeff) (s+1/2).re := by
  obtain ⟨u,hu,h⟩ := exists_between (show 1 < (s+1/2).re by simp; linarith)
  exact (T.coeff_abs hu).diff h

lemma tone_split {s : ℂ} (hs : 1/2 < s.re) :
    (T.lo S).tone s + (T.hi S).tone s = T.tone s := by
  refine (((T.lo S).tone_abs hs).hasSum.add ((T.hi S).tone_abs hs).hasSum).unique ?_
  refine ((T.tone_abs hs).hasSum).congr_fun (fun q => ?_)
  simp only [term, coeff_diff, ← add_mul, ← Complex.ofReal_add, split]

lemma hi_tone_diff (hS : Sᶜ.Finite) {s : ℂ} (hs : 0 ≤ s.re) :
    DifferentiableAt ℂ (T.hi S).tone s := by
  have ha := (T.hi_abs S hS).diff (show (2:ℝ)/5 < 9/20 by norm_num)
  have h : 9/20 < (s+1/2).re := by simp; linarith
  exact (ha.hasDerivAt h).differentiableAt.comp s (differentiableAt_id.add_const _)

end Table
lemma inc_inj : Function.Injective inc := by
  rintro ⟨p,_|_⟩ ⟨q,_|_⟩ <;> simp [inc, ppow]

lemma inc_small (i : PPIdx) : (inc i).k ≤ 2 := by
  change ppow i ≤ 2
  unfold ppow; split <;> decide

lemma inc_exists (q : PP) (h : q.k ≤ 2) : ∃ i, inc i = q := by
  obtain h₁ | h₂ : q.k = 1 ∨ q.k = 2 := by have := q.k_pos; omega
  · exact ⟨(q.p,false), Prod.ext rfl (Subtype.ext h₁.symm)⟩
  · exact ⟨(q.p,true), Prod.ext rfl (Subtype.ext h₂.symm)⟩
end

/- Differentiability and the denominator identity. -/

section
namespace Scalar
local instance : IsGalois ℚ ℚ := ErXi.Zeta.ratGal

lemma tone (s : ℂ) : one.tone s = ErXi.Zeta.pitch ℚ (s+1/2) := by
  have h : diff one.coeff = fun q => (ErXi.Zeta.von ℚ q : ℂ) := by
    ext q : 1
    rw [one.coeff_diff]
    simp [one, ErXi.Zeta.von, ErXi.Zeta.coeff_rat]
  change total (diff one.coeff) (s+1/2) = _
  rw [h]
  rfl

lemma X_diff : Differentiable ℂ X :=
  (ErXi.Zeta.xi_entire ℚ).comp (differentiable_id.add_const _)

lemma D_diff : Differentiable ℂ D :=
  X_diff.mul (differentiable_id.sub_const _)

variable {s : ℂ}

lemma xiQ_diff : Differentiable ℂ (Zeta.xi ℚ) := ErXi.Zeta.xi_entire ℚ

lemma g_diff (hs : 0 ≤ s.re) : DifferentiableAt ℂ g (s+1/2) := by
  have hpos : 0 < (s+1/2).re := by simp; linarith
  have hd : DifferentiableOn ℂ (ErXi.Zeta.regular ℚ) {z | 0 < z.re} :=
    fun z hz => (ErXi.Zeta.regular_jet ℚ hz).hd.differentiableAt.differentiableWithinAt
  have ha := hd.analyticOnNhd (half_open 0) (s+1/2) hpos
  exact (ha.deriv.div ha (ErXi.Zeta.regular_jet ℚ hpos).nz).differentiableAt

lemma numerator_rule (F G H : ℂ → ℂ) (hF : DifferentiableAt ℂ F s)
    (hG : DifferentiableAt ℂ G (s+1/2)) (hH : DifferentiableAt ℂ H (s+1/2)) :
    DifferentiableAt ℂ (fun t => (F t * G (t+1/2) - H (t+1/2)) * (t-1/2) + F t) s :=
  (((hF.mul (hG.comp s (differentiableAt_id.add_const _))).sub
    (hH.comp s (differentiableAt_id.add_const _))).mul
    (differentiableAt_id.sub_const _)).add hF

lemma num_diff (hs : 0 ≤ s.re) : DifferentiableAt ℂ num s :=
  numerator_rule X g (deriv (Zeta.xi ℚ)) (X_diff s) (g_diff hs) (xiQ_diff.deriv _)

lemma den_tone (hs : 1/2 < s.re) : D s * one.tone s = num s := by
  have h : 1 < (s+1/2).re := by simp; linarith
  have hn : s-1/2 ≠ 0 := by
    rw [sub_ne_zero]
    intro he; rw [he] at hs; norm_num at hs
  rw [tone, D, num, X, g]
  change ErXi.Zeta.xi ℚ (s+1/2) * (s-1/2) * ErXi.Zeta.pitch ℚ (s+1/2) =
    (ErXi.Zeta.xi ℚ (s+1/2) * (deriv (ErXi.Zeta.regular ℚ) (s+1/2) / ErXi.Zeta.regular ℚ (s+1/2)) -
     deriv (ErXi.Zeta.xi ℚ) (s+1/2)) * (s-1/2) + ErXi.Zeta.xi ℚ (s+1/2)
  have hr := ErXi.Zeta.regular_jet ℚ (lt_trans zero_lt_one h)
  rw [hr.hd.deriv, mul_div_cancel_left₀ _ hr.nz, (ErXi.Zeta.xi_jet ℚ h).hd.deriv,
    ErXi.Zeta.formGrad, show s+1/2-1 = s-1/2 by ring]
  linear_combination ErXi.Zeta.xi ℚ (s+1/2) * div_mul_cancel₀ (1:ℂ) hn

variable {S : Set Nat.Primes}

lemma a_diff (hS : Sᶜ.Finite) (hs : 0 ≤ s.re) : DifferentiableAt ℂ (a S) s :=
  (num_diff hs).sub ((D_diff s).mul (one.hi_tone_diff S hS hs))

lemma b_diff (hs : 0 ≤ s.re) : DifferentiableAt ℂ b s := by
  have hn : s+1/2 ≠ 0 := by
    intro e
    have : 0 < (s+1/2).re := by simp; linarith
    rw [e] at this; exact lt_irrefl _ this
  exact (differentiableAt_const _).mul ((X_diff s).add
    ((D_diff s).div (differentiableAt_id.add_const _) hn))

end Scalar
end

/- The truncated Dirichlet series is the window transform's prime sum. -/

section
lemma lo_eq_psum (S : Set Nat.Primes) (s : ℂ) :
    (Scalar.one.lo S).tone s = LapZAux.psum S s := by
  change (∑' q : PP, term (diff (Scalar.one.lo S).coeff) (s+1/2) q) = _
  rw [← inc_inj.tsum_eq]
  · refine tsum_congr (fun i => ?_)
    rw [term, Table.coeff_diff]
    have hm : (Scalar.one.lo S).a (inc i) = if i.1 ∈ S then 1 else 0 := by
      simp [Table.lo, indicator, inc_small, Scalar.one, show (inc i).p = i.1 from rfl]
    rw [hm]
    change ((if i.1 ∈ S then 1 else 0 : ℝ) : ℂ) * (logp i.1 : ℂ) *
      Complex.exp (-(s+1/2) * (shift i : ℂ)) = _
    by_cases hi : i.1 ∈ S
    · rw [if_pos hi, if_pos hi]
      change ((1 : ℝ) : ℂ) * (logp i.1 : ℂ) * _ =
        ((logp i.1 * Real.exp (-shift i / 2) : ℝ) : ℂ) * Complex.exp (-s * (shift i : ℂ))
      push_cast
      rw [one_mul, mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    · simp [hi]
  · intro q hq
    apply inc_exists
    by_contra hn
    exact hq (by rw [term, Table.coeff_diff]; simp [Table.lo, indicator, hn, not_le.mp hn])

lemma moment_eq_Tc {s : ℂ} (hs : s ≠ 0) : moment s = LapZAux.Tc s := by
  have eq (z : ℂ) (hz : z ≠ 0) : boxC z = (Complex.exp (z*width) - 1) / z := by
    simp [boxC, integral_exp_mul_complex hz]
  rw [moment, eq s hs, eq (-s) (neg_ne_zero.mpr hs), LapZAux.Tc]
  change _ = (Complex.exp (s * (width : ℂ)) - 1) * (1 - Complex.exp (-s * (width : ℂ))) / s ^ 2
  ring
end

/- Clear the denominator on the half-plane of absolute convergence. -/

section
namespace Scalar

lemma cleared_right (S : Set Nat.Primes) {s : ℂ} (hs : 1/2 < s.re) :
    D s * xlap (Z S) s = rhs S s := by
  have hn : s-1/2 ≠ 0 := sub_ne_zero.mpr fun e => by rw [e] at hs; norm_num at hs
  have h0 : s ≠ 0 := fun e => by rw [e] at hs; norm_num at hs
  have ht : xlap (Z S) s = moment s * (one.lo S).tone s -
      (tentMoment : ℂ) * (1 / (s - 1 / 2) + 1 / (s + 1 / 2)) := by
    rw [scalar_Z, moment_eq_Tc h0, lo_eq_psum]
    exact LapZAux.Z_transform S s hs
  have hd : a S s = D s * (one.lo S).tone s := by
    rw [a, ← den_tone hs, ← one.tone_split S hs, mul_add, add_sub_cancel_right]
  have he : D s * (1 / (s - 1/2)) = X s := by
    rw [mul_one_div, D, mul_div_cancel_right₀ _ hn]
  rw [rhs, hd, ht, b]
  linear_combination -(tentMoment : ℂ) * he

end Scalar
end

/- Extend the identity on the connected right half-plane. -/

section
lemma xlap_diff {S : Set Nat.Primes} (hz : polyBound (Z S)) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (xlap (Z S)) s := by
  rw [scalar_Z] at hz ⊢
  obtain ⟨C,n,_,h⟩ := hz
  exact (LapZAux.lapC_differentiableOn _ (LapZAux.Z_measurable S) C n h).differentiableAt
    (LapZAux.halfplane_open.mem_nhds hs)

lemma moment_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ moment s := by
  have h : s ≠ 0 := fun e => by simp [e] at hs
  exact (LapZAux.Tc_differentiableAt s h).congr_of_eventuallyEq
    ((eventually_ne_nhds h).mono fun _ h' => moment_eq_Tc h')

namespace Scalar

variable {S : Set Nat.Primes} {s : ℂ}

lemma cleared (hS : Sᶜ.Finite) (hz : polyBound (Z S)) (hs : 0 < s.re) :
    D s * xlap (Z S) s = rhs S s := by
  let U := {z : ℂ | 0 < z.re}
  have hl : DifferentiableOn ℂ (fun z => D z * xlap (Z S) z) U :=
    fun z h => ((D_diff z).mul (xlap_diff hz h)).differentiableWithinAt
  have hr : DifferentiableOn ℂ (rhs S) U :=
    fun z h => (((a_diff hS (le_of_lt h)).mul (moment_diff h)).sub (b_diff (le_of_lt h))).differentiableWithinAt

  refine (hl.analyticOnNhd (half_open 0)).eqOn_of_preconnected_of_eventuallyEq
    (hr.analyticOnNhd (half_open 0)) (half_conn 0) (by simp [U] : (1:ℂ) ∈ U) ?_ hs
  filter_upwards [(half_open (1/2)).eventually_mem (by norm_num)] with z h
  exact cleared_right S h

end Scalar

lemma scalar_kernel : ScalarKernelTheory where
  patch_bound S hS hp := (from_seed_tests S hp hS).patch_mass
  z_poly S hS hp := (from_seed_tests S hp hS).poly_Z
  cleared _ hS hz _ hs := Scalar.cleared hS hz hs
  lap_bounded := scalar_lap
  kernel_facts := from_seed_tests
end

end Conjectures.Bsd.ErUpperMegaB.HW
end

theorem Conjectures.Bsd.ClosureErHwScalarKernelTheory : (Conjectures.Bsd.ErUpperMegaB.HW.ScalarKernelTheory) := by
  exact Conjectures.Bsd.ErUpperMegaB.HW.scalar_kernel
