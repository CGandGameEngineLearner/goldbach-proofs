import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.AdjPoint

noncomputable section
namespace HC10.Adj
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology Finset Air495
open scoped Classical ENNReal
variable {d l m : ℕ} {β : ℝ} {q : E d l × ℝ → Fin m}
variable {f g : Air495.Y → ℝ}

private lemma mark_mean {A : Type} [MeasurableSpace A] (μ : Fin m → Measure A)
    [∀ j, IsProbabilityMeasure (μ j)] {e : A} (he : MeasurableSet ({e} : Set A))
    {D : ℝ} (hp : 0 < D) (ho : ∑ j, occ μ e j ≤ D) :
    (∫ x, W (fun _ => 1) D (mark e) x ∂Measure.pi μ) ≤ 1 := by
  have h := (total_bounds μ (fun _ => 1) D e hp (fun _ => ⟨zero_le_one, le_rfl⟩)
    ho zero_le_one).2
  unfold W
  rw [integral_finsetSum _ (fun j _ => ((mark_bd he j).it _).const_mul _)]
  simp_rw [integral_const_mul, flag_int μ he]
  exact h

lemma insert_L1 (hd : 3 ≤ d) (hb : 0 < β) (hq : Measurable q)
    {u : Fin m → ℝ} {M δ : ℝ} (hM : 0 ≤ M) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ M)
    (hδ : ∀ j, mass (Air495.mark d l β) (vol d l β) q j ≤ δ)
    (bf : ∀ y, |f y| ≤ 1) (bg : ∀ y, |g y| ≤ 1) (t : ℝ) :
    let ν := Air495.mark d l β
    let D := vol d l β
    let μ := cells ν D q
    (∫ x, |W u D (up μ [] (liftF f)) x - t * liftF g x| ∂Measure.pi μ) ≤
      (∫ w, |rate ν (fun y => u (q y)) (fun z => f (score z)) w - t * g (score w)|
        ∂clocks d l β) + 4*M*δ := by
  intro ν D μ
  let _ : IsProbabilityMeasure ν := markProb d l hd hb
  let _ := clockProb d l hd hb
  let _ : NeZero d := ⟨by omega⟩
  have hp : 0 < D := markVolPos d l hd hb
  have hδ₀ : 0 ≤ δ := (mass_nonneg ν D q hp (q 0)).trans (hδ _)
  have hm : (clocks d l β).map (block q) = Measure.pi μ := split_law ν D q hp hq
  let K := W (fun _ => 1) D (mark ([] : Z d l) (m := m))
  let a := 2*M*δ
  have ha : 0 ≤ a := by unfold a; positivity
  have hk : Bd K := W_bd _ _ (mark_bd empty_meas)
  have ho : ∑ j, occ μ [] j ≤ D :=
    (sum_le_sum (s := univ) fun j _ => (occ_mass ν D q hp j).1).trans_eq (mass_sum ν D q hp hq)
  have hi : (∫ w, K (block q w) ∂clocks d l β) ≤ 1 := by
    rw [← integral_map (block_meas q hq).aemeasurable hk.meas.aestronglyMeasurable, hm]
    exact mark_mean μ empty_meas hp ho
  have hf : Bd (liftF (d := d) (l := l) (m := m) f) := ⟨lift_meas d l m f,1,fun _ => bf _⟩
  have hg : Bd (liftF (d := d) (l := l) (m := m) g) := ⟨lift_meas d l m g,1,fun _ => bg _⟩
  have hL := ((W_bd u D (up_bd μ empty_meas hf)).sub (hg.cm t)).ab
  have hg' : Bd (fun w : Z d l => g (score w)) := ⟨scoreAny g,1,fun _ => bg _⟩
  have hR := ((rate_bd hd hb hq hu bf).sub (hg'.cm t)).ab
  let E := fun w => a + a*K (block q w)
  have hk' := (hk.pull (block_meas q hq)).it (clocks d l β)
  have hE : Integrable E (clocks d l β) := (integrable_const a).add (hk'.const_mul a)
  have hE' : (∫ w, E w ∂clocks d l β) ≤ 4*M*δ := by
    unfold E
    rw [integral_add (integrable_const _) (hk'.const_mul a), integral_const, integral_const_mul,
      probReal_univ,one_smul]
    have ht := mul_le_of_le_one_right ha hi
    calc
      _ ≤ a+a := add_le_add le_rfl ht
      _ = 4*M*δ := by unfold a; ring
  rw [← hm, integral_map (block_meas q hq).aemeasurable hL.meas.aestronglyMeasurable]
  refine le_trans ?_ (add_le_add le_rfl hE')
  rw [← integral_add (hR.it _) hE]
  refine integral_mono_ae ((hL.pull (block_meas q hq)).it _) ((hR.it _).add hE) ?_
  filter_upwards [clocks_valid d l hd hb] with w hw
  have he : liftF g (block q w) = g (score w) :=
    congrArg g (scorePerm _ _ (flat_perm q w).symm hw).symm
  rw [he, add_comm _ (E w)]
  exact (abs_sub_le _ _ _).trans (add_le_add (insert_estimate hd hb hq hM hu hδ bf w hw) le_rfl)

end HC10.Adj
end
