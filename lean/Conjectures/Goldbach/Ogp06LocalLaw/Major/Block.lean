import Conjectures.Goldbach.Ogp06SquareLiouville.Correlation

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach-Proofs contributors, revision
00747d4e7d08e05139c4c9d2d3a0bf8208786d99.
Sources include ChowlaLiouvilleUniformShifts.CuWave, CuPwr and CuResidueInt.
Here the short column is an arbitrary bounded sequence.
-/

noncomputable section
namespace OGP.Gain

structure Column where
  value : ℕ → ℂ
  bound : ∀ m : ℕ, ‖value m‖ ≤ 1

def shortPoly (M h : ℕ) (Z : Column) (v0 : ℝ) (Q : ℕ)
    (χ : DirichletCharacter ℂ Q) (t : ℝ) : ℂ :=
  (M:ℂ)⁻¹ * ∑ m ∈ Finset.Ioc M (2*M),
    χ (m : ZMod Q) * (if m.Coprime h then (1 : ℂ) else 0) *
    Z.value m * (m:ℂ)^(((t+v0:ℝ):ℂ)*Complex.I)

def coeff (h : ℕ) (Z : Column) (m : ℕ) : ℂ :=
  (if m.Coprime h then (1:ℂ) else 0) * Z.value m

lemma coeff_bd (h : ℕ) (Z : Column) (m : ℕ) : ‖coeff h Z m‖ ≤ 1 := by
  unfold coeff
  split <;> simp [Z.bound m]

end OGP.Gain
end

section
open Finset ArithmeticFunction ChowlaMajor
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace OGP.Gain
open CU.MA

-- Multiplicative version of ChowlaMajor.G_dyad.
def G {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (h Q M N' : ℕ) (Z : Column)
    (j : ℤ) (q : ℕ) (j_arc : ℤ) (ω t : ℝ) (β' : ℕ → ℂ) (r'' : ℕ) : ℂ :=
  ∑ b ∈ prodSet P, ∑ m ∈ Ioc M (2 * M), ∑ n' ∈ Ioc N' (2 * N'),
    if (b * m * n') % Q = r'' then
      (GoldbachVaughan.jv j b : ℂ) *
        GoldbachVaughan.eC (((j_arc : ℝ) / (q : ℝ) + ω / (2 : ℝ) ^ j) * (b : ℝ)) *
        ((if m.Coprime h then (1 : ℂ) else 0) * Z.value m) *
        β' n' *
        ((b : ℂ) * (m : ℂ) * (n' : ℂ)) ^ ((t : ℂ) * Complex.I)
    else 0

def Pwr {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (h Q M N' : ℕ) (Z : Column)
    (j : ℤ) (q : ℕ) (j_arc : ℤ) (ω t : ℝ) (β' : ℕ → ℂ) : ℝ :=
  ∑ r ∈ range Q, ‖G P h Q M N' Z j q j_arc ω t β' r‖ ^ 2

def UnitPwr {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (h Q M N' : ℕ) (Z : Column)
    (j : ℤ) (q : ℕ) (j_arc : ℤ) (ω t : ℝ) (β' : ℕ → ℂ) : ℝ :=
  ∑ r ∈ (range Q).filter (fun r => r.Coprime Q), ‖G P h Q M N' Z j q j_arc ω t β' r‖ ^ 2

def BChar {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (h Q M N' : ℕ) (Z : Column)
    (j : ℤ) (q : ℕ) (j_arc : ℤ) (ω t : ℝ) (β' : ℕ → ℂ) : ℝ :=
  (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q,
    ‖Anorm P (∏ i : Fin k, P.V i) j q j_arc ω Q χ t‖ ^ 2 *
      ‖shortPoly M h Z 0 Q χ t * GoldbachQuasiRh.q30 N' β' Q χ t‖ ^ 2

end OGP.Gain

end

end

section
/-!
Continuity and a uniform bound in the real frequency variable.
All active bases in the imaginary powers are strictly positive.
-/

open Finset ChowlaMajor
noncomputable section
namespace OGP.Gain
open CU.MA

private def Regular {E : Type} [NormedAddCommGroup E] (f : ℝ → E) : Prop :=
  Continuous f ∧ ∃ b : ℝ, ∀ t : ℝ, ‖f t‖ ≤ b

private theorem regular_sum {E ι : Type} [NormedAddCommGroup E] (s : Finset ι)
    (f : ℝ → ι → E) (hf : ∀ i ∈ s, Regular (fun t => f t i)) :
    Regular (fun t => ∑ i ∈ s, f t i) := by
  classical
  refine ⟨continuous_finsetSum _ fun i hi => (hf i hi).1, ?_⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha⟩ := (hf i (mem_insert_self i s)).2
    obtain ⟨b,hb⟩ := ih (fun j hj => hf j (mem_insert_of_mem hj))
    refine ⟨a+b, fun t => ?_⟩
    dsimp only
    rw [sum_insert hi]
    exact (norm_add_le _ _).trans (add_le_add (ha t) (hb t))

private theorem regular_term (A : ℂ) {b m n : ℕ} (hb : 0 < b) (hm : 0 < m) (hn : 0 < n) :
    Regular (fun t : ℝ => A * ((b:ℂ) * (m:ℂ) * (n:ℂ)) ^ ((t:ℂ) * Complex.I)) := by
  have hp : 0 < (b:ℝ) * m * n := by positivity
  have he : (b:ℂ) * (m:ℂ) * (n:ℂ) = (((b:ℝ) * m * n : ℝ) : ℂ) := by push_cast; rfl
  rw [he]
  constructor
  · refine continuous_const.mul (Continuous.const_cpow ?_ (Or.inl (by exact_mod_cast hp.ne')))
    fun_prop
  · refine ⟨‖A‖, fun t => ?_⟩
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hp]
    simp

variable {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k) (h Q M N : ℕ) (Z : Column)
    (j : ℤ) (q : ℕ) (j_arc : ℤ) (ω : ℝ) (β : ℕ → ℂ)

private theorem wave_regular (r : ℕ) :
    Regular (fun t => G P h Q M N Z j q j_arc ω t β r) := by
  unfold G
  refine regular_sum _ _ fun b hb => regular_sum _ _ fun m hm => regular_sum _ _ fun n hn => ?_
  by_cases he : (b * m * n) % Q = r
  · simp only [ite_eq_left he]
    have hb' := (prodSet_mem_props P (M := 1) (fun _ _ _ => Nat.coprime_one_right _) hb).1
    exact regular_term _ hb' ((Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1)
      ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1)
  · simp only [ite_eq_right he]
    exact ⟨continuous_const,0,fun _ => (norm_zero).le⟩

theorem wave_continuous (r : ℕ) :
    Continuous (fun t => G P h Q M N Z j q j_arc ω t β r) :=
  (wave_regular P h Q M N Z j q j_arc ω β r).1

private theorem pwr_regular :
    Regular (fun t => Pwr P h Q M N Z j q j_arc ω t β) := by
  unfold Pwr
  refine regular_sum _ _ fun r _ => ?_
  obtain ⟨hc,b,hb⟩ := wave_regular P h Q M N Z j q j_arc ω β r
  refine ⟨hc.norm.pow 2,b^2,fun t => ?_⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb t) 2

theorem pwr_continuous : Continuous (fun t : ℝ => Pwr P h Q M N Z j q j_arc ω t β) :=
  (pwr_regular P h Q M N Z j q j_arc ω β).1

theorem pwr_bounded : ∃ b : ℝ, ∀ t : ℝ, Pwr P h Q M N Z j q j_arc ω t β ≤ b := by
  obtain ⟨b,hb⟩ := (pwr_regular P h Q M N Z j q j_arc ω β).2
  exact ⟨b,fun t => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb t)⟩

theorem pwr_nonneg : ∀ t : ℝ, 0 ≤ Pwr P h Q M N Z j q j_arc ω t β :=
  fun _ => sum_nonneg fun _ _ => sq_nonneg _

end OGP.Gain
end

end

section
/-!
Both translated power sums are dominated by the same constant. The
integrable product of the two weights then controls the iterated integral.
-/

open MeasureTheory Filter
noncomputable section
namespace OGP.Gain
open CU.MA

private theorem weighted_pair_integrable {F : ℝ → ℝ} (hc : Continuous F)
    (hn : ∀ t, 0 ≤ F t) (hb : ∃ b : ℝ, ∀ t, F t ≤ b) {R : ℝ} (hR : 1 ≤ R) :
    (∀ u : ℝ, Integrable (fun t : ℝ => w R t * w 1 u * (F t + F (t-u))) volume) ∧
    Integrable (fun u : ℝ => ∫ t : ℝ, w R t * w 1 u * (F t + F (t-u))) volume := by
  obtain ⟨b,hb⟩ := hb
  let f := fun u t : ℝ => w R t * w 1 u * (F t + F (t-u))
  have hdom (u t : ℝ) : ‖f u t‖ ≤ w R t * w 1 u * (b+b) := by
    have h := mul_nonneg (w_nonneg hR t) (w_nonneg le_rfl u)
    unfold f
    rw [Real.norm_of_nonneg (mul_nonneg h (add_nonneg (hn t) (hn (t-u))))]
    exact mul_le_mul_of_nonneg_left (add_le_add (hb _) (hb _)) h
  have hw := w_continuous hR
  have hw' := w_continuous (R := 1) le_rfl
  constructor
  · intro u
    refine (((w_integrable hR).mul_const (w 1 u)).mul_const (b+b)).mono'
      (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall (hdom u))
    fun_prop
  · have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
      refine (((w_integrable (R := 1) le_rfl).mul_prod (w_integrable hR)).mul_const
        (b+b)).mono' (Continuous.aestronglyMeasurable ?_) ?_
      · change Continuous (fun p : ℝ × ℝ => f p.1 p.2)
        unfold f
        fun_prop
      · filter_upwards with p
        rw [mul_comm (w 1 p.1)]
        exact hdom p.1 p.2
    exact hi.integral_prod_left

theorem residue_integrable {k : ℕ} (P : GoldbachQuasiRh.PrimePoolData k)
    (h Q M N : ℕ) (Z : Column) (j : ℤ) (q : ℕ) (j_arc : ℤ) (ω : ℝ) (β : ℕ → ℂ) {R : ℝ} (hR : 1 ≤ R) :
    (∀ u : ℝ, Integrable (fun t : ℝ => w R t * w 1 u *
      (Pwr P h Q M N Z j q j_arc ω t β + Pwr P h Q M N Z j q j_arc ω (t-u) β)) volume) ∧
    Integrable (fun u : ℝ => ∫ t : ℝ, w R t * w 1 u *
      (Pwr P h Q M N Z j q j_arc ω t β + Pwr P h Q M N Z j q j_arc ω (t-u) β)) volume :=
  weighted_pair_integrable (pwr_continuous P h Q M N Z j q j_arc ω β)
    (pwr_nonneg P h Q M N Z j q j_arc ω β) (pwr_bounded P h Q M N Z j q j_arc ω β) hR

end OGP.Gain
end

end
