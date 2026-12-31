-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Nullstellensatz.MeanField.SeveralUnknowns
import GaussianModel.Foundations.Nullstellensatz.MeanField.Hilbert

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Set Filter Topology Lin.Sub Mean

section
variable {L : Lin} [Tensor L] [Complete L] {P : Spins} {Y V : L.Sub Unit} {d : ℕ}

theorem Mean.le_meanOn_uniform (o : On (P.sites {0}) Y) (n : 0 < rk Y) (l : P.power Y d ≤ V) : 1 ≤ (P.statePower (uniform Y) d).meanOn V := by
  have w := (isState_uniform o n.ne').bounded
  have h := Shadow.le_meanOn_sub bot_le (P.power_le_statePower w (inv_pos.2 n).le d)
  have e : uniform Y (rk Y)⁻¹ = Y := by rw [uniform, Flag.smul_apply _ (inv_pos.2 n), div_self (inv_pos.2 n).ne']; simp [Flag.ind_apply, zero_lt_one.not_ge]
  simp only [e, rk_bot, Flag.meanOn_bot, sub_zero, P.rk_power o, ← mul_pow, inv_mul_cancel₀ n.ne', one_pow] at h
  linarith [(supermodular_meanOn (P.isWeight_statePower w d).choose_spec).ge l]

theorem Mean.power_le_of_meanOn {ρ : RankOneConstantFlag L} {t} (s : IsState (P.sites {0}) ρ) (t0 : 0 < t) (h : 1 ≤ (P.statePower ρ d).meanOn V) : P.power (ρ t) d ≤ V :=
  excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_mul_le_mul_left (by
    linarith [mul_exc_le_mean_sub_meanOn (P.power_le_statePower s.bounded t0.le d) (P.isWeight_statePower s.bounded d) V, (P.isState_statePower s d).mean]) (pow_pos t0 d)))

end

theorem Mean.exists_flat_sub (H : ExistsFlatSpecialisation) {K : Lin} [Tensor K] [Complete K] (rich : Rich K) {P : Spins} {E : Extension K} {Y : E.Ω.Sub Unit}
    (o : On (P.sites {0}) Y) (n : 0 < rk Y) : ∃ (E' : Extension K) (Y' : E'.Ω.Sub Unit), E'.IsFlat ∧ On (P.sites {0}) Y' ∧
      (∀ W, On (P.sites {0}) W → rk (Y ⊓ E.j W) ≤ rk (Y' ⊓ E'.j W)) ∧ ∀ d Z, P.power Y d ≤ E.j Z → P.power Y' d ≤ E'.j Z := by
  have u := isState_uniform o n.ne'
  obtain ⟨E', ρ, f, s, b, -, p⟩ := H K rich P E _ u
  replace b : ρ.LawSupportedIn (Icc 0 (rk Y)⁻¹) := (IsWeight.ae s.bounded).and (b _ ((lawSupportedIn_uniform Y).mono Icc_subset_Iic_self))
  refine ⟨E', ρ.above 0, f, Flag.In.above s.on (On.closed _ _) 0, fun W w => ?_, fun d Z l => ?_⟩
  · have h := p 1 _ (P.isTest_ind (P.on_compl w))
    have h₁ := Shadow.meanOn_sub_le_mul (y := ρ) (inf_le_right (a := ρ.above 0) (b := E'.j W)) fun _ l => inf_le_inf_right _ (ρ.le_above l)
    have h₂ := (supermodular_meanOn b).le (bot_le (a := ρ.above 0 ⊓ E'.j W))
    simp only [P.statePower_one u.bounded, P.statePower_one s.bounded, Flag.map_ind, Flag.pair_ind, meanOn_uniform, Flag.meanOn_bot, rk_bot,
      Flag.Map.ofEmb_apply] at h h₂
    exact le_of_mul_le_mul_left (by linarith) (inv_pos.2 n)
  obtain ⟨V, v, l', least⟩ := exists_hull E.j (P.countable_sites _) (P.on_power o d) (empty_subset _)
  refine le_of_tendsto (Tendsto.finset_inf_nhds_apply fun n _ => ((P.copy n).continuous.tendsto _).comp (ρ.tendsto_above 0))
    (eventually_nhdsWithin_of_forall fun t t0 => (power_le_of_meanOn s t0 ((le_meanOn_uniform o n l').trans ?_)).trans (E'.j.mono (least Z (by simp) l)))
  simpa using p d _ (P.isTest_ind (P.on_compl (On.mono v sdiff_subset)))

theorem theoremA_of (H : FlatVariationalPrinciple) (H' : ExistsFlatSpecialisation) : MaximalRankOfSolutions := by
  intro K _ _ rich P Z o
  obtain ⟨E, X, -, s, t, most⟩ := exists_largest H rich P o
  suffices ∃ (F : Extension K) (Y : _), F.IsFlat ∧ P.Solves Z F.j Y ∧ rk X ≤ rk Y from
    let ⟨F, Y, f, y, l⟩ := this; ⟨F, Y, f, y, l.antisymm (most F Y y) ▸ ⟨t, most⟩⟩
  obtain l | p := le_or_gt (rk X) 0
  · exact ⟨⟨K, .id K⟩, ⊥, .refl rich, ⟨Class.bot _, fun d l => (P.power_le _ l).trans (by simp)⟩, l.trans (rk_nonneg _)⟩
  obtain ⟨F, Y, f, y, r, e⟩ := exists_flat_sub H' rich s.1 p
  exact ⟨F, Y, f, ⟨y, fun d l => e d _ (s.2 d l)⟩, by simpa using r ⊤ (Class.top _)⟩

end GaussianFoundations.Nullstellensatz
