import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Graph33
import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Smooth33

noncomputable section
namespace ShortPhase.TileLift
open Conjectures.Bsd.SeedTests.Window
open FlipHarm.Conductor.ZeroSquare hiding signal signal_cont
open DirectBank MeasureTheory Finset Filter Topology
open Cumulative hiding wave
open scoped ComplexConjugate Convolution

variable {ι : Type*} (P : Palette) (a : ι → Style) (M : ℕ)
  (f : Vertex P ι → ℝ) (i j : ι)

lemma profile_meas : Measurable (profile P a M i f) := by
  simp_rw [funext (profile_sum P a M i f)]
  exact Finset.measurable_fun_sum _ fun p _ => (basis_meas P a M i p).mul_const _

lemma profile_bdd : ∃ C : ℝ, ∀ y, ‖profile P a M i f y‖ ≤ C := by
  refine ⟨∑ p ∈ slots P M, 2 * ‖f (node P i p)‖,fun y => ?_⟩
  rw [profile_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (basis_le ..) (norm_nonneg _)

lemma profile_int : Integrable (profile P a M i f) := by
  obtain ⟨C,hC⟩ := profile_bdd P a M f i
  have hi : Integrable (band.indicator (fun _ => C)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  refine hi.mono' (profile_meas P a M f i).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ band
  · rw [Set.indicator_of_mem hx]
    exact hC x
  simp [profile_out P a M i hx,Set.indicator_of_notMem hx]

lemma profile_cont (d : ℝ) :
    ∀ᵐ x : ℝ, ContinuousAt (fun t => profile P a M i f (x+t)) d := by
  have one (p : Slot P) : ∀ᵐ x : ℝ, ContinuousAt (fun t => basis P a M i p (x+t)) d := by
    let l := start33 P (a i) p.1 M p.2.1
    let r := tileHi P (a i) p.1
    filter_upwards [volume.ae_ne (l-d),volume.ae_ne (r-d)] with x hl hr
    have hl' : x+d ≠ l := by intro h; apply hl; linarith
    have hr' : x+d ≠ r := by intro h; apply hr; linarith
    let g := fun y => Real.exp (tileBase P (a i) p.1-y)/P.norm *
      (if p.2.2 then (1:ℝ) else -1)
    change ContinuousAt (fun t => (Set.Ioc l r).indicator g (x+t)) d
    have lim : Tendsto (fun t => x+t) (𝓝 d) (𝓝 (x+d)) :=
      tendsto_const_nhds.add tendsto_id
    rcases hl'.lt_or_gt with h|h
    · apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [lim.eventually (gt_mem_nhds h)] with t ht
      exact (Set.indicator_of_notMem (fun hp : x+t ∈ Set.Ioc l r => (not_lt.mpr ht.le) hp.1) g).symm
    rcases hr'.lt_or_gt with k|k
    · apply (show ContinuousAt (fun t => g (x+t)) d by unfold g; fun_prop).congr
      filter_upwards [lim.eventually (lt_mem_nhds h),lim.eventually (gt_mem_nhds k)] with t ht kt
      exact (Set.indicator_of_mem (show x+t ∈ Set.Ioc l r from ⟨ht,kt.le⟩) g).symm
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [lim.eventually (lt_mem_nhds k)] with t ht
    exact (Set.indicator_of_notMem (fun hp : x+t ∈ Set.Ioc l r => (not_le.mpr ht) hp.2) g).symm
  filter_upwards [ae_all_iff.mpr one] with x hx
  simp_rw [profile_sum]
  exact tendsto_finsetSum _ fun p _ => (hx p).tendsto.mul tendsto_const_nhds

def corr (d : ℝ) :=
  ∫ y, profile P a M i f y * profile P a M j f (y+d)

lemma corr_cont : Continuous (corr P a M f i j) := by
  obtain ⟨C,hC⟩ := profile_bdd P a M f j
  refine continuous_iff_continuousAt.mpr fun d => ?_
  unfold corr
  apply continuousAt_of_dominated (bound := fun y => ‖profile P a M i f y‖ * C)
  · exact Eventually.of_forall fun u => ((profile_meas P a M f i).mul
      ((profile_meas P a M f j).comp (measurable_id.add_const u))).aestronglyMeasurable
  · exact Eventually.of_forall fun u => Eventually.of_forall fun y => by
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · exact (profile_int P a M f i).norm.mul_const _
  · filter_upwards [profile_cont P a M f j d] with y hy
    exact continuousAt_const.mul hy

lemma corr_zero {d : ℝ} (hd : d < -width ∨ width < d) : corr P a M f i j d = 0 := by
  unfold corr
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun y => ?_
  by_cases hy : y ∈ band
  · have hy' : y+d ∉ band := by
      intro hm
      obtain ⟨hl,hu⟩ := hy
      obtain ⟨hl',hu'⟩ := hm
      rcases hd with hd|hd <;> linarith
    simp [profile_out P a M j hy']
  simp [profile_out P a M i hy]

variable (x m : ι → ℝ) (σ : ι → Bool)

def signed (i : ι) := if σ i then -m i else m i

def signal (P : Palette) (a : ι → Style) (M : ℕ) (f : Vertex P ι → ℝ)
    (x m : ι → ℝ) (σ : ι → Bool) (i j : ι) (ξ : ℝ) :=
  signed m σ i * signed m σ j * corr P a M f i j (ξ - (x j - x i))

lemma signal_cont : Continuous (signal P a M f x m σ i j) :=
  continuous_const.mul ((corr_cont P a M f i j).comp (continuous_id.sub continuous_const))

lemma signal_support (hgap : 100 < x j - x i) :
    Function.support (signal P a M f x m σ i j) ⊆ Set.Icc 2 (x j - x i + width) := by
  intro ξ hξ
  have hw : width = 1/10 := rfl
  constructor
  · by_contra! h
    exact hξ (by rw [signal,corr_zero P a M f i j (d := ξ - (x j - x i)) (Or.inl (by linarith)),mul_zero])
  · by_contra! h
    exact hξ (by rw [signal,corr_zero P a M f i j (d := ξ - (x j - x i)) (Or.inr (by linarith)),mul_zero])

lemma corr_shift (t : ℝ) (q : PPIdx) :
    corr P a M f i j (shift q - (x j - x i)) = crossProfile P a M x t i j q f := by
  unfold crossProfile corr
  rw [← integral_indicator (show MeasurableSet (stripe (x i) (x j) q t) from measurableSet_Ioc)]
  symm
  rw [← integral_add_right_eq_self _ (t+x i)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y + (t+x i) ∈ stripe (x i) (x j) q t
  · simp only [Set.indicator_of_mem hy,add_sub_cancel_right,
      show y+(t+x i)+shift q-(t+x j) = y+(shift q-(x j-x i)) by ring]
  simp only [Set.indicator_of_notMem hy]
  by_cases hi : y ∈ band
  · have hj : y+(shift q-(x j-x i)) ∉ band := by
      intro hj
      apply hy
      obtain ⟨hl,hu⟩ := hi
      obtain ⟨hl',hu'⟩ := hj
      unfold stripe
      rw [Set.mem_Ioc]
      constructor
      · rcases le_total (x i) (x j - shift q) with h|h
        · rw [max_eq_right h]; linarith
        rw [max_eq_left h]; linarith
      · rcases le_total (x i) (x j - shift q) with h|h
        · rw [min_eq_left h]; linarith
        rw [min_eq_right h]; linarith
    simp [profile_out P a M j hj]
  simp [profile_out P a M i hi]

set_option maxHeartbeats 1200000 in
lemma corr_fourier (t : ℝ) :
    (∫ ξ, modulate (corr P a M f i j) t ξ) =
      conj (∫ y, modulate (profile P a M i f) t y) *
        (∫ y, modulate (profile P a M j f) t y) := by
  let F := profile P a M i f
  let G := profile P a M j f
  have hc : corr P a M f i j =
      ((fun z => F (-z)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) := by
    funext d
    unfold MeasureTheory.convolution corr
    symm
    rw [← integral_neg_eq_self _ volume]
    simp only [ContinuousLinearMap.lsmul_apply,smul_eq_mul,neg_neg,sub_neg_eq_add,add_comm d,F,G]
  rw [hc,wave_product _ _ (profile_int P a M f i).comp_neg (profile_int P a M f j)]
  refine congrArg (fun z : ℂ => z * ∫ y, modulate G t y) ?_
  rw [← integral_neg_eq_self _ volume,← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [modulate,F,neg_neg,wave,map_mul,← Complex.exp_conj,
    Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  ring_nf

lemma signal_fourier (t : ℝ) :
    (∫ ξ, modulate (signal P a M f x m σ i j) t ξ) =
      ((wave t (x j) * (signed m σ j:ℂ)) * (∫ y, modulate (profile P a M j f) t y)) *
      conj ((wave t (x i) * (signed m σ i:ℂ)) * (∫ y, modulate (profile P a M i f) t y)) := by
  let c := (signed m σ i:ℂ) * signed m σ j * wave t (x j-x i)
  have hw (z u : ℝ) : wave t (z+u) = wave t z * wave t u := by
    rw [wave,wave,wave,Complex.ofReal_add,mul_add,Complex.exp_add]
  have hs : (∫ ξ, modulate (signal P a M f x m σ i j) t ξ) =
      c * ∫ ξ, modulate (corr P a M f i j) t ξ := by
    rw [← integral_add_right_eq_self _ (x j-x i),← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [signal,modulate,add_sub_cancel_right,Complex.ofReal_mul,hw,c]
    ring
  have hw' : wave t (x j-x i) = wave t (x j)*conj (wave t (x i)) := by
    rw [sub_eq_add_neg,hw]
    simp only [wave,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      Complex.ofReal_neg,mul_neg,neg_mul]
  rw [hs,corr_fourier]
  unfold c
  rw [hw']
  simp only [map_mul,Complex.conj_ofReal]
  ring

lemma profile_transform (hM : 0 < M) (t : ℝ) :
    amplitude univ (tiles P a M m σ hM) (phase P x) f i t =
      wave t (x i) * (signed m σ i:ℂ) * (∫ y, modulate (profile P a M i f) t y) := by
  have hi (k : Slice P) : Integrable (modulate (part P a M i k f) t) := by
    have he : part P a M i k f =
        (Set.Ioc (tileLo P (a i) k) (tileHi P (a i) k)).indicator (profile P a M i f) := by
      funext y
      by_cases hy : y ∈ Set.Ioc (tileLo P (a i) k) (tileHi P (a i) k)
      · rw [Set.indicator_of_mem hy,profile_here P a M i k hy]
      rw [Set.indicator_of_notMem hy,part_zero P a M i k hy]
    have hp : Integrable (part P a M i k f) := he.symm ▸
      (profile_int P a M f i).indicator measurableSet_Ioc
    refine hp.norm.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      hp.aestronglyMeasurable).mul (show Continuous (wave t) by unfold wave; fun_prop).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y => by simp [modulate,norm_mul,wave_norm]
  have he (y : ℝ) : modulate (profile P a M i f) t y =
      ∑ k, modulate (part P a M i k f) t y := by
    simp only [modulate,profile,Complex.ofReal_sum,sum_mul]
  simp_rw [he]
  rw [integral_finsetSum _ (fun k _ => hi k),mul_sum]
  unfold amplitude
  refine sum_congr rfl fun k _ => ?_
  have hw : phase P x i k t = wave t (x i) := by
    unfold phase wave
    rw [Complex.ofReal_mul,mul_right_comm]
  rw [hw]
  unfold tiles
  rw [part_fourier] <;> rfl

private lemma tile_bound {κ : Type*} (p : Tile κ) (g : κ → ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t, ‖p.F g t‖ ≤ D/(1+|t|) := by
  refine ⟨∑ j ∈ range p.M, 8 * ‖g (p.k (j+1)) - g (p.k j)‖,
    sum_nonneg (fun j _ => by positivity),fun t => ?_⟩
  unfold Tile.F ShortPhase.Cumulative.sample
  rw [sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul,Complex.norm_real]
  exact (mul_le_mul_of_nonneg_right
    (coeff_le p.P p.B p.b p.a (p.lo j (mem_range.mp hj)) (p.hi j (mem_range.mp hj)) t)
    (norm_nonneg _)).trans_eq (by simp only [Function.comp_apply]; ring)

lemma amplitude_bound (hM : 0 < M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t,
      ‖amplitude univ (tiles P a M m σ hM) (phase P x) f i t‖ ≤ D/(1+|t|) := by
  let p := tiles P a M m σ hM i
  choose D hD hE using fun k => tile_bound (p k) f
  refine ⟨∑ k, ‖(p k).m‖ * D k,
    sum_nonneg (fun k _ => mul_nonneg (norm_nonneg _) (hD _)),fun t => ?_⟩
  unfold amplitude
  rw [sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  have hw : ‖phase P x i k t‖ = 1 := by simp [phase,Complex.norm_exp]
  rw [norm_mul,norm_mul,hw,one_mul,Complex.norm_real,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hE k t) (norm_nonneg _)

open Conjectures.Bsd.SeedEc (Env)
variable {e : Env} (H : Family e) {n : ℕ}

theorem signal_matches (hn : Odd n) (hM : 0 < M) (hgap : 100 < x j - x i) :
    Matches H (amplitude univ (tiles P a M m σ hM) (phase P x) f i)
      (amplitude univ (tiles P a M m σ hM) (phase P x) f j)
      (action H n (damp (signal P a M f x m σ i j))) n := by
  apply matches_of_wave H hn (signal_cont P a M f i j x m σ)
    (signal_support P a M f i j x m σ hgap)
  · intro t
    rw [signal_fourier,← profile_transform P a M f j x m σ hM,
      ← profile_transform P a M f i x m σ hM]
    exact FlipHarm.Conductor.ZeroSquare.reverse _ _
  obtain ⟨D,hD,h₁⟩ := amplitude_bound P a M f i x m σ hM
  obtain ⟨E,hE,h₂⟩ := amplitude_bound P a M f j x m σ hM
  refine ⟨E*D,fun t => ?_⟩
  rw [signal_fourier,← profile_transform P a M f j x m σ hM,
    ← profile_transform P a M f i x m σ hM,norm_mul,Complex.norm_conj]
  refine (mul_le_mul (h₂ t) (h₁ t) (norm_nonneg _) (by positivity)).trans ?_
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith [sq_abs t,abs_nonneg t])

end ShortPhase.TileLift
end
