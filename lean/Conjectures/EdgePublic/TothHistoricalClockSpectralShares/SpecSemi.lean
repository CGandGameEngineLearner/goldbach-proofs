import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SpecFlow

noncomputable section
namespace HC10.Sp
open MeasureTheory Finset

variable {m : ℕ} {A : Type} [MeasurableSpace A]
variable (μ : Fin m → Measure A) [∀ j, IsProbabilityMeasure (μ j)]
variable {G F H : Vec m A → ℝ}

def pair (G F : Vec m A → ℝ) (B : Finset (Fin m)) :=
  ∫ x, proj μ B G x * F x ∂Measure.pi μ

lemma prodInt {G F : Vec m A → ℝ} {M N : ℝ} (hG : Measurable G) (hF : Measurable F)
    (hb : ∀ x, |G x| ≤ M) (hf : ∀ x, |F x| ≤ N) :
    Integrable (fun x => G x * F x) (Measure.pi μ) := by
  refine Integrable.of_bound (hG.mul hF).aestronglyMeasurable (M*N) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (hb _) (hf _) (abs_nonneg _) ((abs_nonneg _).trans (hb x))

lemma pair_bd (B : Finset (Fin m)) (hb : ∀ x, |G x| ≤ 2) (hf : ∀ x, |F x| ≤ 1) :
    |pair μ G F B| ≤ 2 := by
  have hh : ∀ x, ‖proj μ B G x * F x‖ ≤ 2 := by
    intro x
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf x)).trans (bp μ B hb x)
  have hi := norm_integral_le_of_norm_le_const (μ := Measure.pi μ)
    (f := fun x => proj μ B G x * F x) (Filter.Eventually.of_forall hh)
  simpa [pair] using hi

lemma pair_all (G F : Vec m A → ℝ) :
    pair μ G F univ = ∫ x, G x * F x ∂Measure.pi μ := by
  simp [pair,proj]

lemma pair_gen (u : Fin m → ℝ) (D : ℝ) (B : Finset (Fin m))
    (hG : Measurable G) (hb : ∀ x, |G x| ≤ 2)
    (hF : Measurable F) (hf : ∀ x, |F x| ≤ 1) :
    Integrable (fun x => proj μ B G x * gen μ u D F x) (Measure.pi μ) ∧
    pair μ G (gen μ u D F) B = -fd univ (fun j => u j / D) (pair μ G F) B := by
  have hm := mp μ B hG
  have hn := bp μ B hb
  have hi := prodInt μ hm hF hn hf
  have hai (j : Fin m) : Integrable (fun x => proj μ B G x * av μ j F x) (Measure.pi μ) := by
    rw [ap μ j hF]
    exact prodInt μ hm (mp μ _ hF) hn (bp μ _ hf)
  let J := fun (j : Fin m) x => (u j / D) * (proj μ B G x * F x - proj μ B G x * av μ j F x)
  have hj (j) : Integrable (J j) (Measure.pi μ) := (hi.sub (hai j)).const_mul _
  have heq (x) : proj μ B G x * gen μ u D F x = ∑ j, J j x := by
    unfold gen J
    rw [sum_div, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  simp_rw [pair, heq]
  refine ⟨integrable_finsetSum _ fun j _ => hj j, ?_⟩
  rw [integral_finsetSum _ (fun j _ => hj j), fd, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  dsimp only [J]
  rw [integral_const_mul, integral_sub hi (hai j), av_dual μ j hm hF hn hf,
    ap_erase μ j B hG hb]
  unfold pair
  ring

variable (u : Fin m → ℝ) (D a : ℝ)

def err (F H : Vec m A → ℝ) :=
  2 * ∫ x, |gen μ u D F x - a * (F x - H x)| ∂Measure.pi μ

lemma pair_err (B : Finset (Fin m)) (hG : Measurable G) (hb : ∀ x, |G x| ≤ 2)
    (hF : Measurable F) (hf : ∀ x, |F x| ≤ 1)
    (hH : Measurable H) (hh : ∀ x, |H x| ≤ 1) :
    |fd univ (fun j => u j / D) (pair μ G F) B + a * (pair μ G F B - pair μ G H B)| ≤
    err μ u D a F H := by
  obtain ⟨hgi,hg⟩ := pair_gen μ u D B hG hb hF hf
  have hi := prodInt μ (mp μ B hG) hF (bp μ B hb) hf
  have hj := prodInt μ (mp μ B hG) hH (bp μ B hb) hh
  let E x := gen μ u D F x - a * (F x - H x)
  have hiE : Integrable E (Measure.pi μ) := by
    have hav (j : Fin m) : Integrable (av μ j F) (Measure.pi μ) := by
      rw [ap μ j hF]
      exact Integrable.of_bound (mp μ _ hF).aestronglyMeasurable 1
        (.of_forall fun x => by rw [Real.norm_eq_abs]; exact bp μ _ hf x)
    have iF : Integrable F (Measure.pi μ) := Integrable.of_bound hF.aestronglyMeasurable 1
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf x)
    have iH : Integrable H (Measure.pi μ) := Integrable.of_bound hH.aestronglyMeasurable 1
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hh x)
    have iG : Integrable (gen μ u D F) (Measure.pi μ) :=
      (integrable_finsetSum _ fun j _ => (iF.sub (hav j)).const_mul (u j)).div_const D
    exact iG.sub ((iF.sub iH).const_mul a)
  have he : (∫ x, proj μ B G x * E x ∂Measure.pi μ) =
      -(fd univ (fun j => u j / D) (pair μ G F) B + a * (pair μ G F B - pair μ G H B)) := by
    have ht (x) : proj μ B G x * E x = proj μ B G x * gen μ u D F x -
        a * (proj μ B G x * F x - proj μ B G x * H x) := by unfold E; ring
    simp_rw [ht]
    rw [integral_sub hgi ((hi.sub' hj).const_mul a), integral_const_mul, integral_sub hi hj]
    change pair μ G (gen μ u D F) B - a * (pair μ G F B - pair μ G H B) = _
    rw [hg]
    ring
  rw [← abs_neg, ← he, err, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _) (hiE.abs.const_mul 2) ?_
  filter_upwards with x
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (bp μ _ hb x) (abs_nonneg _)

def covar (G F : Vec m A → ℝ) :=
  flow univ (fun j => u j / D) (pair μ G F)

lemma covar_bound (hu : ∀ i, 0 ≤ u i) (hd : 0 < D) (hb : ∀ x, |G x| ≤ 2)
    (hf : ∀ x, |F x| ≤ 1) {z : ℝ} (hz : 0 ≤ z) : |covar μ u D G F z| ≤ 2 :=
  flow_bd _ _ _ _ (fun i => div_nonneg (hu i) hd.le) hz (fun B => pair_bd μ B hb hf)

lemma covar_der (hu : ∀ i, 0 ≤ u i) (hd : 0 < D)
    (hG : Measurable G) (hb : ∀ x, |G x| ≤ 2)
    (hF : Measurable F) (hf : ∀ x, |F x| ≤ 1)
    (hH : Measurable H) (hh : ∀ x, |H x| ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivAt (covar μ u D G F) (deriv (covar μ u D G F) z) z ∧
    |deriv (covar μ u D G F) z + a * (covar μ u D G F z - covar μ u D G H z)|
      ≤ err μ u D a F H := by
  have ht := flow_diff univ (fun j => u j / D) (pair μ G F) z
  unfold covar
  rw [ht.deriv]
  refine ⟨ht, ?_⟩
  have h := flow_bd univ (fun j => u j / D) _ z (fun i => div_nonneg (hu i) hd.le) hz
    (fun B => pair_err μ u D a B hG hb hF hf hH hh)
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  unfold flow
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  dsimp only
  ring

end HC10.Sp
end
