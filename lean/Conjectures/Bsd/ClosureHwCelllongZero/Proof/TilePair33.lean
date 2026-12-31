import Conjectures.Bsd.ClosureHwCelllongZero.Proof.Edge33

noncomputable section
namespace ShortPhase.TileLift
open Conjectures.Bsd.SeedTests.Window
open DirectBank Cumulative MeasureTheory Finset Filter Topology FlipReduction FlipBank

variable {ι : Type*} (P : Palette) (a : ι → Style) (M : ℕ) (i j : ι)
  (q : PPIdx) (x : ι → ℝ) (t : ℝ) (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)

theorem echoStrip33 (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (q : PPIdx)
    (s : Set ℝ) (hp : q.1 ∈ S) :
    (echoTracks S θ).strip q.1 s = (volume.restrict s).prod (gauss.prod gauss) := by
  rw [Tracks.strip,dite_eq_left hp,Rail.strip]
  change (volume.prod (gauss.prod gauss)).restrict (Prod.fst ⁻¹' s) = _
  rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (ℝ × ℝ)) by ext; simp,
    ← Measure.prod_restrict,Measure.restrict_univ]

lemma measurable_profile33 {Ω : Type*} [MeasurableSpace Ω] {u y : Ω → ℝ}
    (hu : Measurable u) (hy : Measurable y) :
    Measurable (fun z => profile P a M i (fun p => clip (radius P a M p) (u z)) (y z)) := by
  simp_rw [profile_sum]
  refine Finset.measurable_fun_sum (slots P M) fun p _ => ?_
  exact ((basis_meas P a M i p).comp hy).mul (by unfold clip; fun_prop)

lemma profile_bound33 (u y : ℝ) :
    |profile P a M i (fun p => clip (radius P a M p) u) y| ≤ 6 * P.cap := by
  have cap : 0 ≤ P.cap := (P.mem 0).1.le.trans (P.mem 0).2
  by_cases hy : y ∈ band
  · by_cases h : M = 0
    · subst M
      simpa [profile,part,stair] using (show 0 ≤ 6 * P.cap by positivity)
    have hm : 0 < M := Nat.pos_of_ne_zero h
    have h1 : (1:ℝ) ≤ M := by exact_mod_cast hm
    have hw : width / M ≤ 1 := by
      rw [div_le_iff₀ (by linarith : 0 < (M:ℝ))]
      linarith [width_lt_half]
    have he : err33 P M ≤ P.cap := mul_le_of_le_one_right cap hw
    have hclip : |clip (P.C (P.atStyle y (a i))) u| ≤ 2 * P.cap := by
      refine (clip_le_left _ _).trans ?_
      rw [abs_of_pos (P.C_pos _)]
      exact P.C_le _
    have hb : |P.f (P.wrap (y+(a i).1)) * clip (P.C (P.atStyle y (a i))) u| ≤
        2 * (2 * P.cap) := by
      rw [abs_mul,abs_of_pos (P.f_pos _)]
      exact mul_le_mul (P.f_le _) hclip (abs_nonneg _) (by norm_num)
    have ha := abs_le.mp (profile_clip P a M i hm hy u)
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,(abs_le.mp hb).1,(abs_le.mp hb).2,he]
  rw [profile_out P a M i hy,abs_zero]
  positivity

def pairApprox :=
  ∫ z : RailPoint,
    profile P a M i (fun p => clip (radius P a M p) z.2.1) (z.1-(t+x i)) *
    profile P a M j (fun p => clip (radius P a M p) (rot (ppAngle θ q) z.2).1)
      (z.1+shift q-(t+x j))
    ∂(echoTracks S θ).strip q.1 (stripe (x i) (x j) q t)

lemma stripe33 {u v y : ℝ} (h : y ∈ stripe u v q t) :
    y-(t+u) ∈ band ∧ y+shift q-(t+v) ∈ band := by
  have h₁ : t + max u (v-shift q) < y := h.1
  have h₂ : y ≤ t + min u (v-shift q) + width := h.2
  have l := le_max_left u (v-shift q)
  have r := le_max_right u (v-shift q)
  have s := min_le_left u (v-shift q)
  have w := min_le_right u (v-shift q)
  change (0 < y-(t+u) ∧ y-(t+u) ≤ width) ∧
    (0 < y+shift q-(t+v) ∧ y+shift q-(t+v) ≤ width)
  constructor <;> constructor <;> linarith only [h₁,h₂,l,r,s,w]

theorem pairApprox_limit :
    Tendsto (fun N => pairApprox P a N i j q x t S θ) atTop
      (𝓝 (clipReward P (echoTracks S θ) q (x i) (x j) t (a i,a j) 1)) := by
  by_cases hp : q.1 ∈ S
  case neg =>
    simp only [pairApprox,clipReward,Tracks.strip,dite_eq_right hp,integral_zero_measure]
    exact tendsto_const_nhds
  let μ := (echoTracks S θ).strip q.1 (stripe (x i) (x j) q t)
  haveI : IsFiniteMeasure μ := by
    unfold μ
    rw [Tracks.strip,dite_eq_left hp,stripe]
    infer_instance
  have mem : ∀ᵐ z : RailPoint ∂μ, z.1 ∈ stripe (x i) (x j) q t := by
    unfold μ
    rw [Tracks.strip,dite_eq_left hp,Rail.strip]
    exact ae_restrict_mem (measurable_fst (show MeasurableSet (stripe (x i) (x j) q t)
      from measurableSet_Ioc))
  unfold pairApprox clipReward
  apply tendsto_integral_of_dominated_convergence (fun _ => (6 * P.cap)^2)
  · intro N
    refine (Measurable.mul ?_ ?_).aestronglyMeasurable
    · exact measurable_profile33 P a N i (u := fun z : RailPoint => z.2.1)
        (y := fun z => z.1-(t+x i)) (by fun_prop) (by fun_prop)
    · exact measurable_profile33 P a N j
        (u := fun z : RailPoint => (rot (ppAngle θ q) z.2).1)
        (y := fun z => z.1+shift q-(t+x j)) (by unfold rot; fun_prop) (by fun_prop)
  · exact integrable_const _
  · intro N
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs,abs_mul,pow_two]
    have cap : 0 ≤ P.cap := (P.mem 0).1.le.trans (P.mem 0).2
    exact mul_le_mul (profile_bound33 P a N i _ _) (profile_bound33 P a N j _ _)
      (abs_nonneg _) (by positivity)
  · filter_upwards [mem] with z hz
    obtain ⟨l,r⟩ := stripe33 q t hz
    have h := (profile_limit P a i (z.1-(t+x i)) z.2.1).mul
      (profile_limit P a j (z.1+shift q-(t+x j)) (rot (ppAngle θ q) z.2).1)
    have eq : clipped P a i z.2.1 (z.1-(t+x i)) *
        clipped P a j (rot (ppAngle θ q) z.2).1 (z.1+shift q-(t+x j)) =
        pairClip P q (x i) (x j) t (a i,a j) θ 1 z := by
      simp only [clipped,Set.indicator_of_mem l,Set.indicator_of_mem r,
        pairClip,pairStyle,Palette.ff,div_one]
      exact mul_mul_mul_comm _ _ _ _
    rw [eq] at h
    exact h

theorem pair_limit33 (hp : q.1 ∈ S) :
    Tendsto (fun N => pair P a N x t i j q (ppAngle θ q)) atTop
      (𝓝 (clipReward P (echoTracks S θ) q (x i) (x j) t (a i,a j) 1)) := by
  have h := pairApprox_limit P a i j q x t S θ
  simp only [pairApprox, echoStrip33 S θ q (stripe (x i) (x j) q t) hp] at h
  exact h

end ShortPhase.TileLift
end
