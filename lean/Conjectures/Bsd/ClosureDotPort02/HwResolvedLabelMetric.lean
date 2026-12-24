import Conjectures.Bsd.ClosureDotPort02.HwSeedLabels
import Conjectures.Bsd.ClosureEcExistence.EcQuadratic

-- Adapted from EC/Height (116285b3), Freeze/Label (6c2144f2),
-- Freeze/Swell (7389f183), Freeze/Watch (99ba6580), MW/Breeze/Kiwi (2cd2a8ff),
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
-- Standard finite rank metric and label cost, before the large-scale carrier.
noncomputable section

namespace Conjectures.Bsd.SeedEc.HwSeedLabels

variable {E : Env}

private theorem heightQuad (E : Env) :
    OAI.NumberTheory.RankCircuits.EC.Quadratic E.height := by
  intro P Q
  simp only [Base.height,map_add,map_sub]
  exact parallelogram_law_with_norm ℝ (E.vec P) (E.vec Q)

private theorem logQuad (E : Env) (w : World) :
    OAI.NumberTheory.RankCircuits.EC.Quadratic (E.logN w) := E.quadratic w

theorem logN_inf_level {n : ℕ} (hn : 0 < n) (g : ℂ ≃+* ℂ)
    {P : Pt} (hp : P ∈ E.level n) :
    E.logN (.inf g) P = E.height P := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply mul_left_cancel₀ (pow_ne_zero 2 hnR)
  rw [← (logQuad E (.inf g)).nsmul n P, ← (heightQuad E).nsmul n P]
  exact E.arch_seed g _ hp

theorem logN_fin_level {n : ℕ} (hn : 0 < n) {p : Nat.Primes}
    (g : ℂ ≃+* Conjectures.Bsd.SeedPlace.Cp p) {P : Pt} (hp : P ∈ E.level n) :
    E.logN (World.fin (p := p) g) P = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply mul_left_cancel₀ (pow_ne_zero 2 hnR)
  rw [← (logQuad E (World.fin (p := p) g)).nsmul n P, mul_zero]
  exact E.fin_seed g _ hp

theorem resolution_mem (J : Job E) {c : ℕ} (hc : c ∣ J.d) (y : Z)
    (hy : pr y ∈ E.level J.d) :
    pr (resolution J c y) ∈ E.level c := by
  change c • pr (resolution J c y) ∈ E.seed
  rw [resolution, map_nsmul, ← mul_smul, Nat.mul_div_cancel' hc]
  exact hy

theorem resolution_sigma_inf (J : Job E) {c : ℕ} (hc : c ∣ J.d) (y : Z)
    (hy : pr y ∈ E.level J.d) (g : ℂ ≃+* ℂ) :
    (World.inf g).v (E.T.sigma (resolution J c y)) =
      E.delta (.inf g) (pr (resolution J c y)) *
        Real.exp (E.height (pr (resolution J c y))) := by
  rw [E.metric, logN_inf_level (Nat.pos_of_dvd_of_pos hc J.d_pos) g
    (resolution_mem J hc y hy)]

theorem resolution_sigma_fin (J : Job E) {c : ℕ} (hc : c ∣ J.d) (y : Z)
    (hy : pr y ∈ E.level J.d) {p : Nat.Primes} (g : ℂ ≃+* Conjectures.Bsd.SeedPlace.Cp p) :
    (World.fin (p := p) g).v (E.T.sigma (resolution J c y)) =
      E.delta (World.fin (p := p) g) (pr (resolution J c y)) := by
  rw [E.metric, logN_fin_level (Nat.pos_of_dvd_of_pos hc J.d_pos) g
    (resolution_mem J hc y hy),Real.exp_zero,mul_one]

theorem resolution_pad_height (J : Job E) (c : ℕ) (y : Z) (t : Grid J.d) :
    E.height (pr (resolution J c (y + (t : Pt).up))) =
      E.height (pr (resolution J c y)) := by
  have ht : J.d • (t : Pt) = 0 := t.prop
  have tor : IsOfFinAddOrder (t : Pt) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨J.d,J.d_pos,ht⟩
  simp only [resolution,smul_add,map_add]
  apply (heightQuad E).add_tors
  rw [map_nsmul,Transfer.up_pr]
  exact tor.nsmul

theorem resolved_gram (J : Job E) {c : ℕ} (hc : c ∣ J.d)
    {s : ℝ} (hs : E.r * (E.C : ℝ) ≤ s) (v : Fin E.r → ℤ) :
    |E.height (pr (resolution J c (burst E v (seedLabel J s)))) -
      shots E v * s^2 / (c : ℝ)^2| ≤
      3 * (E.r * (E.C : ℝ)) * s * shots E v / (c : ℝ)^2 := by
  rw [height_resolution J hc, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (c : ℝ))]
  exact div_le_div_of_nonneg_right (seedLabel_height J hs v) (sq_nonneg _)

theorem resolved_gram_single (J : Job E) {c : ℕ} (hc : c ∣ J.d)
    {s : ℝ} (hs : E.r * (E.C : ℝ) ≤ s) (i : Fin E.r) (j : ℤ) :
    |E.height (pr (resolution J c (j • seedLabel J s i))) -
      (j : ℝ)^2 * s^2 / (c : ℝ)^2| ≤
      3 * (E.r * (E.C : ℝ)) * s * (j : ℝ)^2 / (c : ℝ)^2 := by
  classical
  let v : Fin E.r → ℤ := Pi.single i j
  have hb : burst E v (seedLabel J s) = j • seedLabel J s i := by
    simp [burst,v,Pi.single_apply]
  have ht : shots E v = (j : ℝ)^2 := by simp [shots,v,Pi.single_apply]
  have h := resolved_gram J hc hs v
  rw [hb,ht] at h
  exact h

theorem resolved_rank_ticket (J : Job E) {c : ℕ} (hc : c ∣ J.d)
    {s : ℝ} (hs : E.r * (E.C : ℝ) ≤ s) (j : ℤ) (t : Fin E.r → Grid J.d) :
    (∑ i, E.height (pr (resolution J c (j • seedLabel J s i + (t i : Pt).up)))) ≤
      (E.r : ℝ) * ((j : ℝ)^2 * s^2 / (c : ℝ)^2 +
        3 * (E.r * (E.C : ℝ)) * s * (j : ℝ)^2 / (c : ℝ)^2) := by
  calc
    _ ≤ ∑ _i : Fin E.r, ((j : ℝ)^2 * s^2 / (c : ℝ)^2 +
        3 * (E.r * (E.C : ℝ)) * s * (j : ℝ)^2 / (c : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [resolution_pad_height]
      linarith only [(abs_le.mp (resolved_gram_single J hc hs i j)).2]
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Conjectures.Bsd.SeedEc.HwSeedLabels
