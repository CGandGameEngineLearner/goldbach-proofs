import Conjectures.EdgePublic.TothConditionedGraphPathLimit.TVRight
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.RealDefs

noncomputable section
open MeasureTheory TothPTL Filter Topology GPath GPathBridge
open scoped Classical
namespace GPathTV

variable {d r : ℕ}

def recover (t : ℝ) (p : ℚ → Lat d) : Lat d :=
  limUnder atTop (fun n => p (nextRat t n))

lemma recover_meas (t : ℝ) : Measurable (recover (d:=d) t) :=
  (StronglyMeasurable.limUnder (l:=atTop)
    (f := fun n : ℕ => fun p : ℚ → Lat d => p (nextRat t n))
    (fun _ => (measurable_pi_apply _).stronglyMeasurable)).measurable

lemma recover_eq {p : ℚ → Lat d} {t : ℝ} {z : Lat d}
    (h : ∀ᶠ n in atTop, p (nextRat t n) = z) : recover t p = z :=
  (tendsto_const_nhds.congr' (h.mono fun _ he => he.symm)).limUnder_eq

private lemma clock_gap (R : RWData d) (c : Fin d × Bool) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ξ ∂R.ν, ∃ u : ℝ, t < u ∧ R.N c u ξ = R.N c t ξ := by
  let s (n : ℕ) := (nextRat t n:ℝ)
  let A (n : ℕ) := {ξ | R.N c (s n) ξ = R.N c t ξ}
  have hp (n) : R.ν.real (A n) = Real.exp (-(s n - t)) := by
    have hu := (nextRat_bounds t n).1
    have hh := R.hN_law 1 (fun _ => c) (fun _ => t) (fun _ => s n) (fun _ => 0)
      (fun _ => ⟨ht,hu⟩) (fun i j hij _ => (hij (Subsingleton.elim i j)).elim)
    have hA : A n = {ξ | ∀ _ : Fin 1, R.N c (s n) ξ - R.N c t ξ = 0} := by
      ext ξ
      simp only [A,Set.mem_ofPred_eq,forall_const,Nat.sub_eq_zero_iff_le]
      exact ⟨fun h => h.le,fun h => le_antisymm h (R.hN_mono c ξ hu.le)⟩
    simpa [Measure.real,hA] using hh
  have hlim : Tendsto (fun n => R.ν.real (A n)) atTop (𝓝 1) := by
    simp_rw [hp]
    simpa [s,Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp ((nextRat_lim t).sub_const t).neg
  have hm : MeasurableSet (⋃ n, A n) := MeasurableSet.iUnion fun n =>
    measurableSet_eq_fun (R.hN_meas c (s n)) (R.hN_meas c t)
  have h : 1 ≤ R.ν.real (⋃ n, A n) :=
    le_of_tendsto hlim (Eventually.of_forall fun n => measureReal_mono (Set.subset_iUnion A n))
  have hu : (⋃ n, A n) ∈ ae R.ν := by
    rw [mem_ae_iff_prob_eq_one hm]
    apply le_antisymm prob_le_one
    simpa [Measure.real] using (ENNReal.ofReal_le_of_le_toReal h)
  filter_upwards [hu] with ξ hξ
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hξ
  exact ⟨s n,(nextRat_bounds t n).1,hn⟩

lemma right_rw (R : RWData d) {t : ℝ} {s : ℕ → ℝ} (ht : 0 ≤ t)
    (h : Tendsto s atTop (𝓝 t)) (hlo : ∀ᶠ n in atTop, t ≤ s n) :
    ∀ᵐ ξ ∂R.ν, ∀ x, ∀ᶠ n in atTop, rwPos R x ξ (s n) = rwPos R x ξ t := by
  have hw : ∀ᵐ ξ ∂R.ν, ∀ c, ∃ u : ℝ, t < u ∧ R.N c u ξ = R.N c t ξ :=
    ae_all_iff.mpr fun c => clock_gap R c ht
  filter_upwards [hw] with ξ hξ
  intro x
  have he : ∀ᶠ n in atTop, ∀ c, R.N c (s n) ξ = R.N c t ξ := by
    refine eventually_all.mpr fun c => ?_
    obtain ⟨u,hu,he⟩ := hξ c
    filter_upwards [hlo,h.eventually (gt_mem_nhds hu)] with n hn hn'
    exact le_antisymm ((R.hN_mono c ξ hn'.le).trans_eq he) (R.hN_mono c ξ hn)
  filter_upwards [he] with n hn
  ext i
  simp only [rwPos,hn]

abbrev Raw (d r : ℕ) := Fin r → ℚ → Lat d

def readOut (s : Scene d r) (j : J r) (p : Raw d r) : U d r := fun i u k =>
  ((recover ((u.val:ℝ) * s.tm j i) (p i) k:ℝ) - s.a i k) / Real.sqrt s.β

lemma read_meas (s : Scene d r) (j : J r) : Measurable (readOut s j) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun u =>
    measurable_pi_iff.mpr fun k => ?_
  have hi : Measurable (fun p : Raw d r => p i) := measurable_pi_apply i
  have hk : Measurable (fun z : Lat d => z k) := measurable_pi_apply k
  have h := hk.comp ((recover_meas (d:=d) ((u.val:ℝ)*s.tm j i)).comp hi)
  exact (((measurable_of_countable (Int.cast : ℤ → ℝ)).comp h).sub measurable_const).div_const _

def test (s : Scene d r) (F : J r → U d r → ℝ) (z : J r × Raw d r) : ℝ :=
  F z.1 (readOut s z.1 z.2)

lemma test_meas (s : Scene d r) {F : J r → U d r → ℝ} (hF : ∀ j, Test (F j)) :
    Measurable (test s F) :=
  measurable_from_prod_countable_right fun j => (hF j).1.comp (read_meas s j)

end GPathTV
end
