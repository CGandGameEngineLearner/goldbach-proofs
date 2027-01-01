import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.StereographicChart
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.LocalRigidity
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.PeriodicBeurling

noncomputable section
namespace GeoCD
open scoped Classical

def strain (n : ℕ) (x : Fin n → X) (D : X → Prop) :=
  ∑ i, ∑ j, if edge x i j ∧ D (x i) then (H n * chord (x i) (x j) - 1)^2 else (0:ℝ)

def defects {n : ℕ} (x : Fin n → X) :=
  (Finset.univ.filter (fun i => (Finset.univ.filter (edge x i)).card ≠ 6)).card

variable {n : ℕ} {x : Fin n → X} {q Q : ℝ}

theorem strain_nonneg (n : ℕ) (x : Fin n → X) (D : X → Prop) : 0 ≤ strain n x D := by
  unfold strain
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split <;> positivity

theorem strain_lower (hx : good n x) (hn : 3 ≤ n) {b : ℝ}
    (hb : ∀ i j, edge x i j → b ≤ (H n * chord (x i) (x j) - 1)^2) :
    (n : ℝ) * b ≤ strain n x (fun _ => True) := by
  unfold strain
  rw [show (n : ℝ) * b = ∑ _i : Fin n, b by simp]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨j, he⟩ := hx.exists_edge hn i
  simp only [and_true]
  refine le_trans ?_ (Finset.single_le_sum (f := fun k =>
    if edge x i k then (H n * chord (x i) (x k) - 1)^2 else (0:ℝ))
    (fun _ _ => by split <;> positivity) (Finset.mem_univ j))
  rw [ite_eq_left he]
  exact hb i j he

def ResultFor (q Q : ℝ) : Prop :=
  ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ n ≥ N, ∀ x, net q Q n x → noFour x →
    c * H n ^ 2 ≤ (1 + (defects x : ℝ)) * (strain n x (fun _ => True) + 1 / H n ^ 2)

theorem H_sq_le (n : ℕ) : H n ^ 2 ≤ (n : ℝ) := by
  rw [H, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
  have hs : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [mul_comm (Real.sqrt 3 / 2)]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) (by positivity)

theorem outside_interval (h : 1 < q ∨ 2 * Q < 1) : ResultFor q Q := by
  let b := max (q - 1) (1 - 2 * Q)
  have hb : 0 < b := by
    unfold b
    rcases h with h | h
    · exact lt_max_of_lt_left (by linarith)
    · exact lt_max_of_lt_right (by linarith)
  refine ⟨b^2, 3, by positivity, ?_⟩
  intro n hn x hx _
  have hS : (n:ℝ) * b^2 ≤ strain n x (fun _ => True) := by
    apply strain_lower hx.1 hn
    intro i j hij
    obtain ⟨h₁,h₂⟩ := hij.bounds hx
    have hle : b ≤ |H n * chord (x i) (x j) - 1| :=
      max_le (by linarith [le_abs_self (H n * chord (x i) (x j) - 1)])
        (by linarith [neg_le_abs (H n * chord (x i) (x j) - 1)])
    simpa only [sq_abs] using pow_le_pow_left₀ hb.le hle 2
  have hs := strain_nonneg n x (fun _ => True)
  calc
    _ ≤ b^2 * n := mul_le_mul_of_nonneg_left (H_sq_le n) (sq_nonneg _)
    _ ≤ strain n x (fun _ => True) := by rwa [mul_comm]
    _ ≤ strain n x (fun _ => True) + 1 / H n ^ 2 := le_add_of_nonneg_right (by positivity)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by simp)


def omegaA (p : ℂ) : ℂ := p^6
def omegaB (p q : ℂ) : ℂ := 6 * p^5 * q
def linearA (a p : ℂ) : ℂ := 6 * a^5 * p - 5 * a^6

theorem marker_invariant {u : ℂ} (hu : u^6 = 1) (p q : ℂ) :
    omegaA (u*p) = omegaA p ∧ omegaB (u*p) (u*q) = omegaB p q := by
  constructor
  · rw [omegaA, omegaA, mul_pow, hu, one_mul]
  · unfold omegaB
    linear_combination 6 * p^5 * q * hu

private lemma pow_lipschitz {M : ℝ} {p a : ℂ} (hp : ‖p‖ ≤ M) (ha : ‖a‖ ≤ M)
    (n : ℕ) : ‖p^(n+1)-a^(n+1)‖ ≤ (n+1 : ℝ)*M^n*‖p-a‖ := by
  have hm := (norm_nonneg _).trans hp
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ‖(p^(n+1)-a^(n+1))*p + a^(n+1)*(p-a)‖ := by congr 1; ring
      _ ≤ ‖(p^(n+1)-a^(n+1))*p‖ + ‖a^(n+1)*(p-a)‖ := norm_add_le _ _
      _ ≤ ((n+1:ℝ) * M^n * ‖p-a‖)*M + M^(n+1)*‖p-a‖ := by
        rw [norm_mul, norm_mul, norm_pow]
        gcongr
      _ = _ := by push_cast; ring

private lemma taylor_residual {M : ℝ} {p a : ℂ} (hp : ‖p‖ ≤ M) (ha : ‖a‖ ≤ M) (n : ℕ) :
    ‖p^(n+2) - ((n+2:ℂ)*a^(n+1)*p - (n+1:ℂ)*a^(n+2))‖ ≤
      ((n+1:ℝ)*(n+2)/2)*M^n*‖p-a‖^2 := by
  have hm := (norm_nonneg _).trans hp
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, one_mul]
    rw [show p^2 - (2*a*p - a^2) = (p-a)^2 by ring, norm_pow]
    norm_num
  | succ n ih =>
    calc
      _ = ‖a*(p^(n+2) - ((n+2:ℂ)*a^(n+1)*p - (n+1:ℂ)*a^(n+2))) +
          (p^(n+2)-a^(n+2))*(p-a)‖ := by congr 1; push_cast; ring
      _ ≤ ‖a*(p^(n+2) - ((n+2:ℂ)*a^(n+1)*p - (n+1:ℂ)*a^(n+2)))‖ +
          ‖(p^(n+2)-a^(n+2))*(p-a)‖ := norm_add_le _ _
      _ ≤ M * (((n+1:ℝ)*(n+2)/2)*M^n*‖p-a‖^2) +
          (((n+1:ℕ)+1:ℝ)*M^(n+1)*‖p-a‖)*‖p-a‖ := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul ha ih (norm_nonneg _) hm)
          (mul_le_mul_of_nonneg_right (pow_lipschitz hp ha (n+1)) (norm_nonneg _))
      _ = _ := by push_cast; ring

theorem taylor_bound {M : ℝ} {p a : ℂ} (hp : ‖p‖ ≤ M) (ha : ‖a‖ ≤ M) (q : ℂ) :
    ‖linearA a p - omegaA p‖ + ‖omegaB a q - omegaB p q‖ ≤
      30 * M^4 * (‖p-a‖^2 + ‖q‖^2) := by
  have hA : ‖linearA a p - omegaA p‖ ≤ 15*M^4*‖p-a‖^2 := by
    rw [norm_sub_rev]
    have h := taylor_residual hp ha 4
    norm_num at h
    exact h
  have hB : ‖omegaB a q - omegaB p q‖ ≤ 30*M^4*‖p-a‖*‖q‖ := by
    have h := pow_lipschitz hp ha 4
    norm_num at h
    rw [norm_sub_rev, omegaB, omegaB, ← sub_mul, ← mul_sub, norm_mul, norm_mul]
    norm_num
    calc
      _ ≤ (6:ℝ)*(5*M^4*‖p-a‖)*‖q‖ := by gcongr
      _ = _ := by ring
  linarith only [hA,hB,mul_nonneg (by positivity : 0 ≤ M^4)
    (sq_nonneg (‖p-a‖ - ‖q‖)),mul_nonneg (by positivity : 0 ≤ M^4) (sq_nonneg ‖q‖)]

theorem omega_norm_bound {M : ℝ} {p : ℂ} {z : ℂ} (hp : ‖p‖ ≤ M) (hM : 2 ≤ M) :
    |‖omegaA p‖ - lam z^6| ≤ 6*M^5*|‖p‖ - lam z| := by
  have ha : ‖(lam z:ℂ)‖ ≤ M := by
    rw [Complex.norm_real, Real.norm_of_nonneg (lam_pos z).le]
    exact (lam_le_two z).trans hM
  have hp' : ‖(‖p‖:ℂ)‖ ≤ M := by simpa using hp
  have h := pow_lipschitz hp' ha 5
  rw [omegaA, norm_pow]
  norm_num [← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

def loss (E d t : ℝ) : ℝ := E + t^2 * (1+d)

def errorBound (E d t : ℝ) : ℝ :=
  Real.sqrt E + loss E d t + Real.sqrt (loss E d t) + loss E d t / t

theorem optimize {r b K : ℝ} (hr : 0 < r) (hb : 0 < b) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ E d : ℝ, 0 < E → 0 ≤ d →
      (∀ t : ℝ, 0 < t → t < r → b ≤ K * errorBound E d t) → c ≤ (1+d)*E := by
  let s := min (min r 1) (b / (8 * K))
  have hs : 0 < s := by unfold s; positivity
  have hsr : s ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hsb : s * (8 * K) ≤ b := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨s^2, by positivity, ?_⟩
  intro E d hE hd he
  by_contra! h
  let t := Real.sqrt (E / (1+d))
  have ht : 0 < t := by unfold t; positivity
  have hte : t ^ 2 * (1+d) = E := by
    unfold t
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have he1 : E < s ^ 2 := lt_of_le_of_lt (le_mul_of_one_le_left hE.le (by linarith)) h
  have hts : t < s := by nlinarith [mul_nonneg (sq_nonneg t) hd]
  have hl : loss E d t = 2 * E := by unfold loss; linarith
  have hdiv : 2 * E / t < 2 * s := by
    have hts' : t * (1 + d) < s := by
      have hsq : (t * (1+d)) ^ 2 = (1+d)*E := by rw [← hte]; ring
      nlinarith
    rw [div_lt_iff₀ ht]
    nlinarith [mul_lt_mul_of_pos_right hts' ht]
  have h₁ : Real.sqrt E < s := (Real.sqrt_lt hE.le hs.le).mpr he1
  have h₂ : Real.sqrt (2 * E) < 2 * s := (Real.sqrt_lt (by positivity) (by positivity)).mpr (by nlinarith)
  have he' := he t ht (hts.trans_le hsr)
  unfold errorBound at he'
  rw [hl] at he'
  have hlt : Real.sqrt E + 2 * E + Real.sqrt (2 * E) + 2 * E / t < 8 * s := by
    nlinarith
  nlinarith [mul_lt_mul_of_pos_left hlt hK]


open MeasureTheory Metric

def innerDisk : Set ℂ := ball 0 (1/4)
def outerDisk : Set ℂ := ball 0 (1/2)

def rescaledEnergy (x : Fin n → X) : ℝ :=
  (strain n x (fun _ => True) + 1 / H n ^ 2) / H n ^ 2

theorem energy_pos (x : Fin n → X) (hn : 0 < n) : 0 < rescaledEnergy x := by
  have h := H_pos hn
  have hs := strain_nonneg n x (fun _ => True)
  unfold rescaledEnergy
  positivity

theorem rescaledEnergy_eq (x : Fin n → X) :
    rescaledEnergy x = (1 / H n)^2 * strain n x (fun _ => True) + (1 / H n)^4 := by
  unfold rescaledEnergy
  ring

def profileError (A : ℂ → ℂ) (z : ℂ) := |‖A z‖ - lam z ^ 6|

theorem lOne_disk {u : ℂ → ℂ} (hu : MemLp u 2 volume) {s : ℝ} (hs : 0 < s)
    (hb : (∫ z, ‖u z‖ ^ 2) ≤ s ^ 2) :
    (∫ z in innerDisk, ‖u z‖) ≤ (1 + volume.real innerDisk) * s := by
  have hfin : volume innerDisk ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict innerDisk) := ⟨by simpa using hfin.lt_top⟩
  have hu' : IntegrableOn u innerDisk :=
    (hu.mono_measure (Measure.restrict_le_self)).integrable (by norm_num)
  have hi := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have he : (∫ z in innerDisk, ‖u z‖ ^ 2) ≤ s ^ 2 :=
    le_trans (setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)) hb
  have hc : IntegrableOn (fun _ : ℂ => s ^ 2) innerDisk := integrableOn_const hfin
  have h : (∫ z in innerDisk, s * ‖u z‖) ≤ ∫ z in innerDisk, ‖u z‖ ^ 2 + s ^ 2 :=
    integral_mono (hu'.norm.const_mul s) (hi.integrableOn.add hc)
      (fun z => by dsimp; nlinarith [sq_nonneg (s - ‖u z‖), sq_nonneg s, sq_nonneg ‖u z‖])
  rw [integral_const_mul, integral_add hi.integrableOn hc, setIntegral_const, smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hs
  nlinarith

theorem lTwo_on_disk {u : ℂ → ℂ} (hu : MemLp u 2 volume) (r : ℝ) :
    IntegrableOn u (ball (0 : ℂ) r) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact (hu.mono_measure Measure.restrict_le_self).integrable (by norm_num)

def ClosedApproximation (s : ℝ) : Prop :=
  ∃ A B : ℂ → ℂ, MemLp A 2 volume ∧ MemLp B 2 volume ∧
    (∫ z in innerDisk, profileError A z) ≤ s ∧
    (∫ z, ‖B z‖ ^ 2) ≤ s ^ 2 ∧
    ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ outerDisk →
      (∫ z, A z * dbar ψ z) = ∫ z, B z * dz ψ z

theorem disk_comparison {A u g : ℂ → ℂ} (hA : MemLp A 2 volume)
    (hu : MemLp u 2 volume) (hg : Integrable g volume) :
    (∫ z in innerDisk, profileError g z) ≤ (∫ z in innerDisk, profileError A z)
      + (∫ z in innerDisk, ‖u z‖) + (∫ z in innerDisk, ‖g z - (A z - u z)‖) := by
  have h₁ : IntegrableOn A innerDisk := lTwo_on_disk hA _
  have h₂ : IntegrableOn u innerDisk := lTwo_on_disk hu _
  have h₃ : IntegrableOn (fun z => ‖g z - (A z - u z)‖) innerDisk :=
    (hg.integrableOn.sub (h₁.sub h₂)).norm
  have hc : Continuous (fun z => lam z ^ 6) := by
    unfold lam
    exact (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      (fun z : ℂ => by change 1 + ‖z‖ ^ 2 ≠ 0; positivity)).pow 6
  have hi : IntegrableOn (profileError A) innerDisk :=
    (h₁.norm.sub ((hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall)).abs
  have hi' : IntegrableOn (fun z => profileError A z + ‖u z‖) innerDisk := hi.add h₂.norm
  rw [← integral_add hi h₂.norm, ← integral_add hi' h₃]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (hi'.add h₃) (Filter.Eventually.of_forall fun z => ?_)
  change |‖g z‖ - lam z ^ 6| ≤ |‖A z‖ - lam z ^ 6| + ‖u z‖ + ‖g z - (A z - u z)‖
  have h := abs_norm_sub_norm_le (g z) (A z - u z)
  have h' := abs_norm_sub_norm_le (A z) (A z - u z)
  rw [sub_sub_cancel] at h'
  obtain ⟨hl,hr⟩ := abs_le.mp h
  obtain ⟨hl',hr'⟩ := abs_le.mp h'
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (‖A z‖ - lam z ^ 6), neg_le_abs (‖A z‖ - lam z ^ 6)]

def MeshEstimate (q Q : ℝ) : Prop :=
  ∃ (K r : ℝ) (N : ℕ), 0 < K ∧ 0 < r ∧ ∀ n ≥ N, ∀ x, net q Q n x → noFour x →
    ∀ t : ℝ, 0 < t → t < r →
      ClosedApproximation (K * errorBound (rescaledEnergy x) (defects x) t)

theorem conclude (hmesh : MeshEstimate q Q)
    (hgap : ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ s > 0, ClosedApproximation s → b ≤ C * s) :
    ResultFor q Q := by
  obtain ⟨K,r,N,hK,hr,hm⟩ := hmesh
  obtain ⟨b,C,hb,hC,hg⟩ := hgap
  obtain ⟨c,hc,ho⟩ := optimize hr hb (mul_pos hC hK)
  refine ⟨c, max 1 N, hc, ?_⟩
  intro n hn x hx h4
  obtain ⟨hn1,hnN⟩ := max_le_iff.mp hn
  have hE := energy_pos x hn1
  have hl : c ≤ (1 + (defects x : ℝ)) * rescaledEnergy x := by
    apply ho _ _ hE (by positivity)
    intro t ht ht'
    rw [mul_assoc]
    refine hg _ ?_ (hm n hnN x hx h4 t ht ht')
    unfold errorBound loss
    positivity
  rw [rescaledEnergy, ← mul_div_assoc, le_div_iff₀ (pow_pos (H_pos hn1) 2)] at hl
  exact hl


theorem closed_gap : ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
    ∀ s > 0, ClosedApproximation s → b ≤ C * s := by
  obtain ⟨c,hc,hgap⟩ := diskGap
  have hvol : 0 ≤ volume.real innerDisk := ENNReal.toReal_nonneg
  refine ⟨c/2, 2 + volume.real innerDisk, by positivity, by positivity, ?_⟩
  rintro s hs ⟨A,B,hA,hB,ha,hb,hd⟩
  obtain ⟨u,hu,hb',hd'⟩ := beurling hB
  have hw : weakHolomorphic (fun z => A z - u z) outerDisk := by
    intro ψ hψ hψc hψs
    simp only [sub_mul]
    rw [integral_sub (integrable_mul_dbar hA hψ hψc) (integrable_mul_dbar hu hψ hψc),
      hd ψ hψ hψc hψs, hd' ψ hψ hψc, sub_self]
  have hsub : ∀ z ∈ innerDisk, closedBall z (1/8) ⊆ outerDisk := by
    intro z hz
    apply closedBall_subset_ball'
    linarith [mem_ball.mp hz]
  have hi : IntegrableOn (fun z => A z - u z) outerDisk :=
    (lTwo_on_disk hA _).sub (lTwo_on_disk hu _)
  obtain ⟨g,hg,gi,gerr⟩ := hw.approxL1On hi (by norm_num) hsub (half_pos hc)
  have hlow : c ≤ ∫ z in innerDisk, profileError g z := hgap g hg gi.integrableOn
  have hcomp := disk_comparison hA hu gi
  have hhi := lOne_disk hu hs (hb'.trans hb)
  linarith

theorem result_of_mesh (hm : MeshEstimate q Q) : ResultFor q Q := conclude hm closed_gap

theorem result_of_interior_mesh (hm : q ≤ 1 → 1 ≤ 2*Q → MeshEstimate q Q) : ResultFor q Q := by
  by_cases hq : 1 < q
  · exact outside_interval (.inl hq)
  by_cases hQ : 2 * Q < 1
  · exact outside_interval (.inr hQ)
  exact result_of_mesh (hm (le_of_not_gt hq) (le_of_not_gt hQ))


def ArealCorrection (m : ℝ) : Prop :=
  ∀ F : ℂ → ℂ, Integrable F volume → Function.support F ⊆ outerDisk →
    ∀ L : ℝ, (∀ z, ‖F z‖ ≤ L) →
    ∃ v : ℂ → ℂ, MemLp v 2 volume ∧ Integrable v volume ∧
      (∫ z, ‖v z‖) ≤ m * (∫ z, ‖F z‖) ∧
      ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ outerDisk →
        (∫ z, v z * dbar ψ z) = - ∫ z, F z * ψ z

def GluedForm (K E d t : ℝ) : Prop :=
  ∃ A B F : ℂ → ℂ, MemLp A 2 volume ∧ MemLp B 2 volume ∧ Integrable F volume ∧
    Function.support F ⊆ outerDisk ∧ (∃ L : ℝ, ∀ z, ‖F z‖ ≤ L) ∧
    (∫ z in innerDisk, profileError A z) ≤ K * (Real.sqrt E + loss E d t) ∧
    (∫ z, ‖B z‖ ^ 2) ≤ (K * (Real.sqrt E + Real.sqrt (loss E d t)))^2 ∧
    (∫ z, ‖F z‖) ≤ K * (loss E d t / t) ∧
    ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ outerDisk →
      (∫ z, A z * dbar ψ z) = (∫ z, B z * dz ψ z) - ∫ z, F z * ψ z

theorem GluedForm.correct {m K E d t : ℝ} (hm : 0 ≤ m) (ht : 0 < t) (hK : 0 < K)
    (hE : 0 < E) (hd : 0 ≤ d) (hc : ArealCorrection m) (h : GluedForm K E d t) :
    ClosedApproximation ((1+m) * K * errorBound E d t) := by
  obtain ⟨A,B,F,hA,hB,hF,hs,⟨L,hL⟩,ha,hb,hf,hw⟩ := h
  obtain ⟨v,hv,hvi,hv1,hvw⟩ := hc F hF hs L hL
  have hX : 0 ≤ loss E d t := by unfold loss; positivity
  have hT : 0 ≤ loss E d t / t := by positivity
  have hK' : K ≤ (1+m)*K := le_mul_of_one_le_left hK.le (by linarith)
  refine ⟨fun z => A z - v z,B,hA.sub hv,hB,?_,?_,?_⟩
  · have h₁ : IntegrableOn A innerDisk := lTwo_on_disk hA _
    have hlam : Continuous (fun z => lam z ^ 6) := by
      unfold lam
      exact (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
        (fun z : ℂ => by change 1 + ‖z‖ ^ 2 ≠ 0; positivity)).pow 6
    have hi : IntegrableOn (profileError A) innerDisk :=
      (h₁.norm.sub ((hlam.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall)).abs
    have he : (∫ z in innerDisk, profileError (fun z => A z - v z) z) ≤
        ∫ z in innerDisk, profileError A z + ‖v z‖ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hi.add hvi.norm.integrableOn)
      filter_upwards with z
      change |‖A z - v z‖ - lam z ^ 6| ≤ |‖A z‖ - lam z ^ 6| + ‖v z‖
      have h' := abs_norm_sub_norm_le (A z) (A z - v z)
      rw [sub_sub_cancel] at h'
      obtain ⟨hl,hr⟩ := abs_le.mp h'
      apply abs_le.mpr
      constructor <;> linarith [le_abs_self (‖A z‖ - lam z ^ 6), neg_le_abs (‖A z‖ - lam z ^ 6)]
    rw [integral_add hi hvi.norm.integrableOn] at he
    have hv₂ := (setIntegral_le_integral (s := innerDisk) hvi.norm
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans
        (hv1.trans (mul_le_mul_of_nonneg_left hf hm))
    refine he.trans ((add_le_add ha hv₂).trans ?_)
    have hK'' : m*K ≤ (1+m)*K := by nlinarith
    calc
      _ = K * (Real.sqrt E + loss E d t) + m*K * (loss E d t / t) := by ring
      _ ≤ (1+m)*K*(Real.sqrt E + loss E d t + Real.sqrt (loss E d t)) +
          (1+m)*K*(loss E d t / t) := by
        apply add_le_add
        · exact mul_le_mul hK' (le_add_of_nonneg_right (Real.sqrt_nonneg _))
            (by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_right hK'' hT
      _ = _ := by unfold errorBound; ring
  · refine hb.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    apply mul_le_mul hK' _ (by positivity) (by positivity)
    unfold errorBound
    linarith
  · intro ψ hψ hψc hψs
    simp only [sub_mul]
    rw [integral_sub (integrable_mul_dbar hA hψ hψc) (integrable_mul_dbar hv hψ hψc),
      hw ψ hψ hψc hψs, hvw ψ hψ hψc hψs]
    ring

def GluingEstimate (q Q : ℝ) : Prop :=
  ∃ (K r : ℝ) (N : ℕ), 0 < K ∧ 0 < r ∧ ∀ n ≥ N, ∀ x, net q Q n x → noFour x →
    ∀ t : ℝ, 0 < t → t < r → GluedForm K (rescaledEnergy x) (defects x) t

theorem GluingEstimate.toMesh {m : ℝ} (h : GluingEstimate q Q) (hm : 0 ≤ m)
    (hc : ArealCorrection m) : MeshEstimate q Q := by
  obtain ⟨K,r,N,hK,hr,hh⟩ := h
  refine ⟨(1+m)*K,r,max 1 N,by positivity,hr,?_⟩
  intro n hn x hx h4 t ht ht'
  obtain ⟨hn1,hnN⟩ := max_le_iff.mp hn
  exact (hh n hnN x hx h4 t ht ht').correct hm ht hK (energy_pos x hn1) (by positivity) hc


def coefficientError (p b : ℂ → ℂ) (z : ℂ) : ℝ :=
  (‖p z‖ - lam z)^2 + ‖b z‖^2

def energyFactor (Q C : ℝ) : ℝ :=
  volume.real (ball (0 : ℂ) 1) * C + volume.real (closedBall (0 : ℂ) (2*Q)) * C * 6

theorem GN2 {p b : ℂ → ℂ} (hx : net q Q n x) (hn : 0 < n) (hQ : Q < H n)
    (h4 : noFour x) (hQ' : 0 < Q) {C : ℝ} (hC : 0 ≤ C)
    (hi : IntegrableOn (coefficientError p b) (ball 0 1))
    (hp : ∀ᵐ z ∂volume.restrict (ball (0:ℂ) 1), ∃ i j k, RadialCell x i j k (invStereo z) ∧
      coefficientError p b z ≤ C * ((1/H n)^4 + faceStrain x i j k)) :
    (∫ z in ball (0:ℂ) 1, coefficientError p b z) ≤ energyFactor Q C * rescaledEnergy x := by
  let f := fun i j => (H n * chord (x i) (x j) - 1)^2
  have h := chart_integral hx hn hQ h4 f (fun _ _ => sq_nonneg _) hi hC
    (A := C*(1/H n)^4) (by
      filter_upwards [hp] with z hz
      obtain ⟨i,j,k,hcell,he⟩ := hz
      refine ⟨i,j,k,hcell,?_⟩
      rw [mul_add] at he
      exact he)
  have hs : (∑ i, ∑ j, if edge x i j then f i j else 0) = strain n x (fun _ => True) := by
    simp [strain, f]
  have hp' := H_pos hn
  have hvol : volume.real (closedBall (0 : ℂ) (2*Q/H n)) =
      volume.real (closedBall (0 : ℂ) (2*Q)) * (1/H n)^2 := by
    simp only [Measure.real_def, Complex.volume_closedBall, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*Q/H n),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*Q)]
    ring
  rw [hs, hvol] at h
  refine h.trans ?_
  rw [rescaledEnergy_eq, energyFactor]
  have hv : 0 ≤ volume.real (ball (0:ℂ) 1) := ENNReal.toReal_nonneg
  have hw : 0 ≤ volume.real (closedBall (0:ℂ) (2*Q)) := ENNReal.toReal_nonneg
  have hs' := strain_nonneg n x (fun _ => True)
  linarith only [show 0 ≤ volume.real (ball (0:ℂ) 1) * C * (1/H n)^2 * strain n x (fun _ => True)
      by positivity,
    show 0 ≤ volume.real (closedBall (0:ℂ) (2*Q)) * C * (1/H n)^4 by positivity]


section Gluing
variable {m : ℕ} {t C M E : ℝ} {c : Fin m → ℂ}

def Overlap (c : Fin m → ℂ) (t C : ℝ) : Prop :=
  ∀ z : ℂ, ((Finset.univ.filter (fun i => dist z (c i) ≤ 4*t)).card : ℝ) ≤ C

def charges (x : Fin n → X) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (Finset.univ.filter (edge x i)).card ≠ 6)

def badCount (x : Fin n → X) (y : ℂ) (t : ℝ) : ℝ :=
  ∑ i ∈ charges x, if dist (stereo (x i)) y ≤ 4*t then (1 : ℝ) else 0

lemma badCount_nonneg (x : Fin n → X) (y : ℂ) (t : ℝ) : 0 ≤ badCount x y t :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

lemma Overlap.badCount_sum (h : Overlap c t C) (x : Fin n → X) :
    (∑ i, badCount x (c i) t) ≤ C * (defects x : ℝ) := by
  unfold badCount
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i ∈ charges x, C := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact h _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

lemma Overlap.sum_le (h : Overlap c t C) (z : ℂ) (f : Fin m → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h₁ : ∀ i, f i ≤ b) (h₂ : ∀ i, 4*t < dist z (c i) → f i = 0) :
    ∑ i, f i ≤ C * b := by
  let s := Finset.univ.filter (fun i => dist z (c i) ≤ 4*t)
  calc
    _ = ∑ i ∈ s, f i := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hh
      exact h₂ i (lt_of_not_ge fun hl => hh (Finset.mem_filter.mpr ⟨hi,hl⟩))
    _ ≤ ∑ _i ∈ s, b := Finset.sum_le_sum (fun i _ => h₁ i)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h z) hb

lemma Overlap.integral (h : Overlap c t C) (hc : ∀ i, ‖c i‖ + 4*t ≤ 1)
    {e : ℂ → ℝ} (hi : IntegrableOn e (ball 0 1)) (he : ∀ z, 0 ≤ e z) :
    (∑ i, ∫ z in ball (c i) (4*t), e z) ≤ C * ∫ z in ball (0:ℂ) 1, e z := by
  let D := ball (0:ℂ) 1
  let U i := ball (c i) (4*t)
  let f i := (U i).indicator e
  have hU (i) : U i ⊆ D := by
    apply ball_subset_ball'
    rw [dist_zero_right, add_comm]
    exact hc _
  have hfi (i) : IntegrableOn (f i) D := hi.indicator measurableSet_ball
  have hf (i) : (∫ z in U i, e z) = ∫ z in D, f i z := by
    rw [show f i = (U i).indicator e from rfl, setIntegral_indicator measurableSet_ball,
      Set.inter_eq_self_of_subset_right (hU i)]
  change (∑ i, ∫ z in U i, e z) ≤ _
  simp_rw [hf]
  rw [← integral_finsetSum _ (fun i _ => hfi i), ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ (fun i _ => hfi i)) (hi.const_mul C)
  intro z
  apply h.sum_le z (fun i => f i z) (he z)
  · intro i
    unfold f
    rw [Set.indicator_apply]
    split
    · exact le_rfl
    · exact he _
  · intro i hz
    exact Set.indicator_of_notMem (show z ∉ U i from fun hz' => hz.asymm (mem_ball.mp hz')) _

def localCost (x : Fin n → X) (e : ℂ → ℝ) (y : ℂ) (t : ℝ) :=
  (∫ z in ball y (4*t), e z) + t^4 + t^2 * badCount x y t

lemma Overlap.localCost_sum (ho : Overlap c t C) (hc : ∀ i, ‖c i‖ + 4*t ≤ 1)
    (hC : 1 ≤ C) (hm : (m:ℝ)*t^2 ≤ C) (hM : 1 ≤ M)
    {e : ℂ → ℝ} (hi : IntegrableOn e (ball 0 1)) (he : ∀ z, 0 ≤ e z)
    (h : (∫ z in ball (0:ℂ) 1, e z) ≤ M*E) (x : Fin n → X) :
    ∑ i, localCost x e (c i) t ≤ C * M * loss E (defects x) t := by
  have h1 := (ho.integral hc hi he).trans (mul_le_mul_of_nonneg_left h (by linarith))
  have h2 := mul_le_mul_of_nonneg_left (ho.badCount_sum x) (sq_nonneg t)
  have h3 := mul_le_mul_of_nonneg_right hm (sq_nonneg t)
  have hC' : 0 < C := by linarith
  have h4 := mul_le_mul_of_nonneg_left hM (show 0 ≤ C*t^2*(1+(defects x:ℝ)) by positivity)
  simp only [localCost, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, loss]
  linarith only [h1,h2,h3,h4]

end Gluing


section Local
variable {t M : ℝ} {c : ℂ} {p b : ℂ → ℂ}

def Develops (p b : ℂ → ℂ) (c : ℂ) (t : ℝ) : Prop :=
  let D := ball c (4*t)
  ∃ P B : ℂ → ℂ, MemLp P 2 (volume.restrict D) ∧ MemLp B 2 (volume.restrict D) ∧
    (∀ z ∈ D, ∃ u : ℂ, u^6 = 1 ∧ ‖u‖ = 1 ∧ P z = u * p z ∧ B z = u * b z) ∧
    ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      (∫ z in D, P z * dbar ψ z) = ∫ z in D, B z * dz ψ z

structure ChartData (M : ℝ) (x : Fin n → X) (p b : ℂ → ℂ) : Prop where
  large : 2 ≤ M
  size : ∀ z, ‖p z‖ ≤ M ∧ ‖b z‖ ≤ M
  integrable : IntegrableOn (coefficientError p b) (ball 0 1)
  energy : (∫ z in ball (0:ℂ) 1, coefficientError p b z) ≤ M * rescaledEnergy x
  unfoldDisk : ∀ c : ℂ, ∀ t : ℝ, 0 < t → t < 1/32 → ‖c‖ + 4*t ≤ 1 →
    (∀ i ∈ charges x, 4*t < dist (stereo (x i)) c) → Develops p b c t

def fitFactor (M : ℝ) : ℝ :=
  30*M^4*(1000000000000000+1) + 7*M^6*volume.real (ball (0:ℂ) 1)

structure PatchFit (x : Fin n → X) (p b : ℂ → ℂ) (c : ℂ) (t M : ℝ)
    (A B : ℂ → ℂ) (g : ℂ → ℝ) : Prop where
  memA : MemLp A 2 volume
  memB : MemLp B 2 volume
  closed : ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball c (4*t) →
    (∫ z, A z * dbar ψ z) = ∫ z, B z * dz ψ z
  sizeB : ∀ z ∈ ball c t, ‖B z‖ ≤ 6*M^5*‖b z‖
  majorizes : ∀ z ∈ ball c t,
    ‖A z - omegaA (p z)‖ + ‖B z - omegaB (p z) (b z)‖ ≤ g z
  nonneg : ∀ z, 0 ≤ g z
  bounded : ∃ L, ∀ z ∈ ball c t, g z ≤ L
  integrable : IntegrableOn g (ball c t)
  cost : (∫ z in ball c t, g z) ≤ fitFactor M * localCost x (coefficientError p b) c t

lemma coefficientError_nonneg (p b : ℂ → ℂ) (z : ℂ) : 0 ≤ coefficientError p b z := by
  unfold coefficientError
  positivity

lemma fitFactor_nonneg (M : ℝ) : 0 ≤ fitFactor M := by
  have : 0 ≤ volume.real (ball (0:ℂ) 1) := ENNReal.toReal_nonneg
  unfold fitFactor
  positivity

lemma omegaB_bound {a : ℂ} (ha : ‖a‖ ≤ M) (v : ℂ) : ‖omegaB a v‖ ≤ 6*M^5*‖v‖ := by
  rw [omegaB, norm_mul, norm_mul, norm_pow]
  norm_num
  gcongr

lemma ChartData.badPatch (d : ChartData M x p b) (ht : 0 < t)
    (hbad : 1 ≤ badCount x c t) : ∃ A B g, PatchFit x p b c t M A B g := by
  have hM : 0 < M := by linarith [d.large]
  refine ⟨0,0,(fun _ => 7*M^6),MemLp.zero,MemLp.zero,?_,?_,?_,fun _ => by positivity,
    ⟨_, fun _ _ => le_rfl⟩,integrableOn_const measure_ball_lt_top.ne,?_⟩
  · intro ψ _ _ _
    simp
  · intro z _
    simp only [Pi.zero_apply, norm_zero]
    positivity
  · intro z _
    simp only [Pi.zero_apply, zero_sub, norm_neg, omegaA, norm_pow]
    obtain ⟨h1,h2⟩ := d.size z
    calc
      _ ≤ M^6 + 6*M^5*M := add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 6)
        ((omegaB_bound h1 _).trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      _ = _ := by ring
  · have hvol : volume.real (ball c t) = volume.real (ball (0:ℂ) 1) * t^2 := by
      simp only [Measure.real_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal zero_le_one]
      ring
    have hvc : 0 ≤ volume.real (ball (0:ℂ) 1) := ENNReal.toReal_nonneg
    have hfit : 7*M^6*volume.real (ball (0:ℂ) 1) ≤ fitFactor M :=
      le_add_of_nonneg_left (by positivity)
    have hcost : t^2 ≤ localCost x (coefficientError p b) c t := by
      unfold localCost
      exact (le_mul_of_one_le_right (sq_nonneg _) hbad).trans (le_add_of_nonneg_left
        (add_nonneg (integral_nonneg (coefficientError_nonneg _ _)) (by positivity)))
    rw [setIntegral_const, smul_eq_mul, hvol]
    exact le_trans (le_of_eq (by ring :
      volume.real (ball (0:ℂ) 1)*t^2*(7*M^6) = 7*M^6*volume.real (ball (0:ℂ) 1)*t^2))
      (mul_le_mul hfit hcost (sq_nonneg _) (fitFactor_nonneg M))

lemma ChartData.patch (d : ChartData M x p b) (ht : 0 < t) (ht' : t < 1/32)
    (hc : ‖c‖ + 4*t ≤ 1) : ∃ A B g, PatchFit x p b c t M A B g := by
  by_cases h : ∀ i ∈ charges x, 4*t < dist (stereo (x i)) c
  case neg =>
    push Not at h
    obtain ⟨i,hi,hd⟩ := h
    apply d.badPatch ht
    let f (j : Fin n) := if dist (stereo (x j)) c ≤ 4*t then (1:ℝ) else 0
    have hle := Finset.single_le_sum (f := f)
      (fun j _ => by unfold f; split <;> norm_num) hi
    exact le_trans (by simp [f,hd] : 1 ≤ f i) hle
  have hM : 0 < M := by linarith [d.large]
  obtain ⟨P,B,hP,hB,hu,hw⟩ := d.unfoldDisk c t ht ht' hc h
  obtain ⟨a,ha,hs⟩ := GN3_scaled ht hc hP hB hw
  have ha' : ‖a‖ ≤ M := ha.le.trans ((lam_le_two _).trans d.large)
  let D := ball c (4*t)
  let U := ball c t
  have hD : volume D ≠ ⊤ := measure_ball_lt_top.ne
  have hUD : U ⊆ D := ball_subset_ball (by linarith)
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD.lt_top⟩
  have hn (z) (hz : z ∈ D) : ‖P z‖ = ‖p z‖ ∧ ‖B z‖ = ‖b z‖ := by
    obtain ⟨u,_,hr,hp,hb⟩ := hu z hz
    simp [hp,hb,hr]
  have hpa : MemLp (fun z => P z - a) 2 (volume.restrict D) := hP.sub (memLp_const a)
  have ipa : IntegrableOn (fun z => ‖P z - a‖^2) U :=
    IntegrableOn.mono_set ((memLp_two_iff_integrable_sq_norm hpa.aestronglyMeasurable).mp hpa) hUD
  have ib : IntegrableOn (fun z => ‖B z‖^2) D :=
    (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mp hB
  have ie : IntegrableOn (coefficientError p b) D := by
    apply d.integrable.mono_set
    apply ball_subset_ball'
    rw [dist_zero_right, add_comm]
    exact hc
  have iab : IntegrableOn (fun z => ‖P z - a‖^2 + ‖B z‖^2) (ball c t) :=
    ipa.add (ib.mono_set hUD)
  obtain ⟨hi₁,hi₂,hclosed⟩ := linearClosed measurableSet_ball hD hP hB hw a
  refine ⟨D.indicator (fun z => linearA a (P z)), D.indicator (fun z => omegaB a (B z)),
    fun z => 30*M^4*(‖P z - a‖^2 + ‖B z‖^2),hi₁,hi₂,hclosed,?_,?_,fun _ => by positivity,
    ?_,iab.const_mul (30*M^4),?_⟩
  · intro z hz
    rw [Set.indicator_of_mem (hUD hz)]
    exact (omegaB_bound ha' _).trans_eq (by rw [(hn z (hUD hz)).2])
  · intro z hz
    rw [Set.indicator_of_mem (hUD hz), Set.indicator_of_mem (hUD hz)]
    obtain ⟨u,hr,_,hp,hb⟩ := hu z (hUD hz)
    have ha₁ : omegaA (P z) = omegaA (p z) := by rw [hp]; exact (marker_invariant hr _ (b z)).1
    have ha₂ : omegaB (P z) (B z) = omegaB (p z) (b z) := by
      rw [hp,hb]; exact (marker_invariant hr _ _).2
    rw [← ha₁, ← ha₂]
    exact taylor_bound ((hn z (hUD hz)).1.le.trans (d.size z).1) ha' _
  · refine ⟨30*M^4*((M+M)^2+M^2), ?_⟩
    intro z hz
    obtain ⟨h₁,h₂⟩ := hn z (hUD hz)
    have h₃ := (norm_sub_le (P z) a).trans (add_le_add (h₁.le.trans (d.size z).1) ha')
    have h₄ := h₂.le.trans (d.size z).2
    gcongr
  · have heq : (∫ z in D, (‖P z‖ - lam z)^2 + ‖B z‖^2) =
        ∫ z in D, coefficientError p b z := by
      apply setIntegral_congr_fun measurableSet_ball
      intro z hz
      dsimp only
      rw [(hn z hz).1, (hn z hz).2]
      rfl
    rw [heq] at hs
    have hbb : (∫ z in U, ‖B z‖^2) ≤ ∫ z in D, coefficientError p b z := by
      refine (setIntegral_mono_set ib (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        hUD.eventuallySubset).trans ?_
      apply setIntegral_mono_on ib ie measurableSet_ball
      intro z hz
      rw [(hn z hz).2]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [integral_const_mul, integral_add ipa (ib.mono_set hUD)]
    have hvol : 0 ≤ volume.real (ball (0:ℂ) 1) := ENNReal.toReal_nonneg
    have hfit : 30*M^4*(1000000000000000+1) ≤ fitFactor M :=
      le_add_of_nonneg_right (by positivity)
    have hbad := badCount_nonneg x c t
    calc
      _ ≤ 30*M^4*((1000000000000000+1)*localCost x (coefficientError p b) c t) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold localCost
        dsimp only [U,D] at hbb hs ⊢
        linarith only [hbb,hs,pow_nonneg ht.le 4,mul_nonneg (sq_nonneg t) hbad]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hfit (add_nonneg
          (add_nonneg (integral_nonneg (coefficientError_nonneg _ _)) (by positivity))
          (by positivity))

end Local


section PatchSums
variable {m : ℕ} {t C M : ℝ} {c : Fin m → ℂ} {p b : ℂ → ℂ}
  {w A B : Fin m → ℂ → ℂ} {g : Fin m → ℂ → ℝ}

structure Weights (c : Fin m → ℂ) (w : Fin m → ℂ → ℂ) (t C : ℝ) : Prop where
  pos : 0 < t
  large : 1 ≤ C
  number : (m:ℝ)*t^2 ≤ C
  center : ∀ i, ‖c i‖ + 4*t ≤ 1
  overlap : Overlap c t C
  smooth : ∀ i, ContDiff ℝ 2 (w i)
  compact : ∀ i, HasCompactSupport (w i)
  supported : ∀ i, tsupport (w i) ⊆ ball (c i) t
  size : ∀ i z, ‖w i z‖ ≤ 1
  gradient : ∀ i z, ‖fderiv ℝ (w i) z‖ ≤ C/t
  partition : ∀ z ∈ outerDisk, ∑ i, w i z = 1

def patchSum (c : Fin m → ℂ) (t : ℝ) (g : Fin m → ℂ → ℝ) (z : ℂ) :=
  ∑ i, (ball (c i) t).indicator (g i) z

lemma patchSum_nonneg (h : ∀ i, PatchFit x p b (c i) t M (A i) (B i) (g i)) (z : ℂ) :
    0 ≤ patchSum c t g z := Finset.sum_nonneg fun i _ =>
  Set.indicator_nonneg (fun z _ => (h i).nonneg z) _

lemma patchSum_bounded (h : ∀ i, PatchFit x p b (c i) t M (A i) (B i) (g i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z, patchSum c t g z ≤ L := by
  choose L hL using fun i => (h i).bounded
  refine ⟨∑ i, |L i|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun z => ?_⟩
  apply Finset.sum_le_sum
  intro i _
  rw [Set.indicator_apply]
  split
  · exact (hL i z ‹_›).trans (le_abs_self _)
  · exact abs_nonneg _

lemma patchSum_cost (d : ChartData M x p b) (hw : Weights c w t C)
    (h : ∀ i, PatchFit x p b (c i) t M (A i) (B i) (g i)) :
    Integrable (patchSum c t g) volume ∧
    (∫ z, patchSum c t g z) ≤ fitFactor M * (C * M) * loss (rescaledEnergy x) (defects x) t := by
  have hi (i : Fin m) : Integrable ((ball (c i) t).indicator (g i)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (h i).integrable
  unfold patchSum
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have hh := hw.overlap.localCost_sum hw.center hw.large hw.number (by linarith [d.large])
    d.integrable (coefficientError_nonneg _ _) d.energy x
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (fitFactor_nonneg M))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_indicator measurableSet_ball]
  exact (h i).cost

lemma Weights.weight_zero (hw : Weights c w t C) {i : Fin m} {z : ℂ}
    (hz : z ∉ ball (c i) t) : w i z = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hz (hw.supported i h))

lemma Weights.glueA_le (hw : Weights c w t C)
    (h : ∀ i, PatchFit x p b (c i) t M (A i) (B i) (g i))
    {z : ℂ} (hz : z ∈ outerDisk) :
    ‖glue outerDisk w A z - omegaA (p z)‖ ≤ patchSum c t g z := by
  have e : glue outerDisk w A z - omegaA (p z) =
      ∑ i, w i z * (A i z - omegaA (p z)) := by
    rw [glue, Set.indicator_of_mem hz]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.partition z hz, one_mul]
  rw [e]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases ha : z ∈ ball (c i) t
  · rw [Set.indicator_of_mem ha, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw.size i z)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans ((h i).majorizes z ha))
  rw [Set.indicator_of_notMem ha, hw.weight_zero ha, zero_mul, norm_zero]

lemma Weights.glueB_le (hw : Weights c w t C) (hM : 0 ≤ M)
    (h : ∀ i, PatchFit x p b (c i) t M (A i) (B i) (g i))
    {z : ℂ} (hz : z ∈ outerDisk) :
    ‖glue outerDisk w B z‖ ≤ C * (6*M^5*‖b z‖) := by
  rw [glue, Set.indicator_of_mem hz]
  apply (norm_sum_le _ _).trans
  apply hw.overlap.sum_le z _ (by positivity)
  · intro i
    by_cases ha : z ∈ ball (c i) t
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw.size i z)).trans ((h i).sizeB z ha)
    rw [hw.weight_zero ha, zero_mul, norm_zero]
    positivity
  · intro i hi
    have ha : z ∉ ball (c i) t := fun h' => by linarith [mem_ball.mp h', hw.pos]
    rw [hw.weight_zero ha, zero_mul, norm_zero]

private lemma test_wirtinger_bound (ψ : ℂ → ℂ) (z : ℂ) :
    ‖dbar ψ z‖ ≤ ‖fderiv ℝ ψ z‖ ∧ ‖dz ψ z‖ ≤ ‖fderiv ℝ ψ z‖ := by
  let L := fderiv ℝ ψ z
  have h1 : ‖L 1‖ ≤ ‖L‖ := by simpa using L.le_opNorm 1
  have h2 : ‖Complex.I * L Complex.I‖ ≤ ‖L‖ := by simpa using L.le_opNorm Complex.I
  unfold dbar dz
  rw [norm_div, norm_div]
  norm_num
  constructor
  · rw [div_le_iff₀ (by norm_num)]
    exact (norm_add_le _ _).trans (by change ‖L 1‖ + ‖Complex.I * L Complex.I‖ ≤ ‖L‖ * 2; linarith)
  · rw [div_le_iff₀ (by norm_num)]
    exact (norm_sub_le _ _).trans (by change ‖L 1‖ + ‖Complex.I * L Complex.I‖ ≤ ‖L‖ * 2; linarith)

lemma Weights.glueError_le (hw : Weights c w t C)
    (h : ∀ i, PatchFit x p b (c i) t M (A i) (B i) (g i)) (z : ℂ) :
    ‖glueError outerDisk w A B z‖ ≤ (C/t) * patchSum c t g z := by
  have ht := hw.pos
  have hC : 0 < C := by linarith [hw.large]
  by_cases hz : z ∈ outerDisk
  · rw [glueError_eq_sub (D := outerDisk) isOpen_ball hw.smooth hw.partition A B (omegaA (p z))
        (omegaB (p z) (b z)) hz, patchSum, Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    by_cases ha : z ∈ ball (c i) t
    · rw [Set.indicator_of_mem ha]
      apply (norm_sub_le _ _).trans
      rw [norm_mul, norm_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ((h i).majorizes z ha) (by positivity))
      rw [mul_add]
      obtain ⟨h₁,h₂⟩ := test_wirtinger_bound (w i) z
      exact add_le_add (mul_le_mul_of_nonneg_right (h₁.trans (hw.gradient _ _)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (h₂.trans (hw.gradient _ _)) (norm_nonneg _))
    have hd : fderiv ℝ (w i) z = 0 := image_eq_zero_of_notMem_tsupport
      (fun he => ha (hw.supported i (tsupport_fderiv_subset ℝ he)))
    simp [Set.indicator_of_notMem ha, dbar, dz, hd]
  rw [glueError, Set.indicator_of_notMem hz, norm_zero]
  exact mul_nonneg (by positivity) (patchSum_nonneg h z)

end PatchSums


section Quantitative

variable {m : ℕ} {t C M : ℝ} {c : Fin m → ℂ} {p b : ℂ → ℂ}
  {w A B : Fin m → ℂ → ℂ} {g : Fin m → ℂ → ℝ}

def meshConstant (C M : ℝ) : ℝ :=
  1 + (1+C)*(fitFactor M*(C*M)) + 6*M^5*(M + volume.real innerDisk) + (C*(6*M^5))*M

private lemma meshConstant_bounds (hC : 1 ≤ C) (hM : 2 ≤ M) :
    0 < meshConstant C M ∧ fitFactor M * (C*M) ≤ meshConstant C M ∧
    C*(fitFactor M*(C*M)) ≤ meshConstant C M ∧
    6*M^5*(M + volume.real innerDisk) ≤ meshConstant C M ∧
    C*(6*M^5)*M ≤ meshConstant C M := by
  have hc : 0 < C := by linarith
  have hm : 0 < M := by linarith
  have hv : 0 ≤ volume.real innerDisk := ENNReal.toReal_nonneg
  have hf := fitFactor_nonneg M
  have h₁ : 0 ≤ fitFactor M * (C*M) := by positivity
  have h₂ : 0 ≤ C*(fitFactor M*(C*M)) := by positivity
  have h₃ : 0 ≤ 6*M^5*(M+volume.real innerDisk) := by positivity
  have h₄ : 0 ≤ C*(6*M^5)*M := by positivity
  unfold meshConstant
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]

private lemma inner_outer : innerDisk ⊆ outerDisk := ball_subset_ball (by norm_num)
private lemma outer_unit : outerDisk ⊆ ball (0:ℂ) 1 := ball_subset_ball (by norm_num)

lemma ChartData.sub_energy (d : ChartData M x p b) {D : Set ℂ} (hD : D ⊆ ball 0 1) :
    (∫ z in D, coefficientError p b z) ≤ M * rescaledEnergy x :=
  (setIntegral_mono_set d.integrable
    (Filter.Eventually.of_forall (coefficientError_nonneg _ _)) hD.eventuallySubset).trans d.energy

lemma Weights.estimateB (hw : Weights c w t C) (d : ChartData M x p b) (hn : 0 < n)
    (h : ∀ i, PatchFit x p b (c i) t M (A i) (B i) (g i)) :
    (∫ z, ‖glue outerDisk w B z‖ ^ 2) ≤ (meshConstant C M *
      (Real.sqrt (rescaledEnergy x) + Real.sqrt (loss (rescaledEnergy x) (defects x) t)))^2 := by
  let L := C*(6*M^5)
  have hC : 0 < C := by linarith [hw.large]
  have hM : 0 < M := by linarith [d.large]
  have hE := energy_pos x hn
  have hL : 0 < L := by unfold L; positivity
  have hz : ∀ z, z ∉ outerDisk → ‖glue outerDisk w B z‖ ^ 2 = 0 := by
    intro z h'
    simp [glue, h']
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hi := (d.integrable.mono_set outer_unit).const_mul (L^2)
  calc
    _ ≤ ∫ z in outerDisk, L^2 * coefficientError p b z := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
      filter_upwards [ae_restrict_mem (show MeasurableSet outerDisk from measurableSet_ball)]
        with z hzz
      have hb := hw.glueB_le hM.le h hzz
      rw [← mul_assoc] at hb
      refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
    _ ≤ L^2 * (M * rescaledEnergy x) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (d.sub_energy outer_unit) (sq_nonneg _)
    _ ≤ (L*M * Real.sqrt (rescaledEnergy x))^2 := by
      rw [mul_pow (L*M) (Real.sqrt (rescaledEnergy x)), Real.sq_sqrt hE.le, mul_pow L M]
      have ht : M ≤ M^2 := by nlinarith [d.large]
      rw [mul_assoc (L^2) (M^2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hE.le) (sq_nonneg _)
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul (meshConstant_bounds hw.large d.large).2.2.2.2
        (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        (meshConstant_bounds hw.large d.large).1.le

lemma Weights.estimateA (hw : Weights c w t C) (d : ChartData M x p b) (hn : 0 < n)
    (h : ∀ i, PatchFit x p b (c i) t M (A i) (B i) (g i)) :
    (∫ z in innerDisk, profileError (glue outerDisk w A) z) ≤
      meshConstant C M * (Real.sqrt (rescaledEnergy x) + loss (rescaledEnergy x) (defects x) t) := by
  let s := Real.sqrt (rescaledEnergy x)
  let R := 6*M^5
  have hM : 0 < M := by linarith [d.large]
  have hs : 0 < s := Real.sqrt_pos.mpr (energy_pos x hn)
  have hs2 : s^2 = rescaledEnergy x := Real.sq_sqrt (energy_pos x hn).le
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨hi,hcost⟩ := patchSum_cost d hw h
  have hgn := patchSum_nonneg h
  have hsub := inner_outer.trans outer_unit
  have hie := d.integrable.mono_set hsub
  have hconst : IntegrableOn (fun _ : ℂ => rescaledEnergy x) innerDisk :=
    integrableOn_const measure_ball_lt_top.ne
  have hip : IntegrableOn (fun z => coefficientError p b z + rescaledEnergy x) innerDisk :=
    hie.add hconst
  have hmajor : (∫ z in innerDisk, profileError (glue outerDisk w A) z) ≤
      ∫ z in innerDisk, patchSum c t g z + R/s * (coefficientError p b z + rescaledEnergy x) := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hi.integrableOn.add (hip.const_mul (R/s)))
    filter_upwards [ae_restrict_mem (show MeasurableSet innerDisk from measurableSet_ball)] with z hz
    have ha := (abs_norm_sub_norm_le (glue outerDisk w A z) (omegaA (p z))).trans
      (hw.glueA_le h (inner_outer hz))
    have hl : |‖omegaA (p z)‖ - lam z^6| ≤ R * |‖p z‖ - lam z| :=
      omega_norm_bound (d.size z).1 d.large
    have hsq : s * |‖p z‖ - lam z| ≤ coefficientError p b z + rescaledEnergy x := by
      unfold coefficientError
      nlinarith [sq_abs (‖p z‖ - lam z), sq_nonneg (s - |‖p z‖ - lam z|), sq_nonneg ‖b z‖]
    have h₁ := mul_le_mul_of_nonneg_left hsq (show 0 ≤ R/s by positivity)
    rw [← mul_assoc, div_mul_cancel₀ _ hs.ne'] at h₁
    exact (abs_sub_le _ ‖omegaA (p z)‖ _).trans (add_le_add ha (hl.trans h₁))
  rw [integral_add hi.integrableOn (hip.const_mul (R/s)), integral_const_mul,
    integral_add hie hconst, setIntegral_const, smul_eq_mul] at hmajor
  obtain ⟨_,hK,_,hr,_⟩ := meshConstant_bounds hw.large d.large
  have hX : 0 ≤ loss (rescaledEnergy x) (defects x) t := by
    have hE := energy_pos x hn
    unfold loss
    positivity
  rw [mul_add, add_comm]
  refine hmajor.trans (add_le_add ?_ ?_)
  · exact ((setIntegral_le_integral hi (Filter.Eventually.of_forall hgn)).trans hcost).trans
      (mul_le_mul_of_nonneg_right hK hX)
  · refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (d.sub_energy hsub) le_rfl)
      (show 0 ≤ R/s by positivity)) ?_
    calc
      _ = R * (M + volume.real innerDisk) * s := by rw [← hs2]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hr hs.le

lemma Weights.estimateF (hw : Weights c w t C) (d : ChartData M x p b)
    (h : ∀ i, PatchFit x p b (c i) t M (A i) (B i) (g i)) :
    (∃ L, ∀ z, ‖glueError outerDisk w A B z‖ ≤ L) ∧
    (∫ z, ‖glueError outerDisk w A B z‖) ≤
      meshConstant C M * (loss (rescaledEnergy x) (defects x) t / t) := by
  have ht := hw.pos
  have hC : 0 < C := by linarith [hw.large]
  have hCt : 0 ≤ C/t := by positivity
  obtain ⟨L,_,hL⟩ := patchSum_bounded h
  refine ⟨⟨C/t*L,fun z => (hw.glueError_le h z).trans (mul_le_mul_of_nonneg_left (hL z) hCt)⟩,?_⟩
  obtain ⟨hi,hcost⟩ := patchSum_cost d hw h
  have hlow : 0 ≤ rescaledEnergy x := by
    have := strain_nonneg n x (fun _ => True)
    unfold rescaledEnergy
    positivity
  have hX : 0 ≤ loss (rescaledEnergy x) (defects x) t / t := by unfold loss; positivity
  calc
    _ ≤ ∫ z, C/t * patchSum c t g z :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hi.const_mul _) (Filter.Eventually.of_forall (hw.glueError_le h))
    _ ≤ C/t * (fitFactor M * (C*M) * loss (rescaledEnergy x) (defects x) t) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hcost hCt
    _ = C*(fitFactor M*(C*M)) * (loss (rescaledEnergy x) (defects x) t / t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (meshConstant_bounds hw.large d.large).2.2.1 hX

end Quantitative

theorem GN4 {p b : ℂ → ℂ} {M C t : ℝ} {m : ℕ}
    {c : Fin m → ℂ} {w : Fin m → ℂ → ℂ} (hw : Weights c w t C)
    (d : ChartData M x p b) (hn : 0 < n) (ht' : t < 1/32) :
    GluedForm (meshConstant C M) (rescaledEnergy x) (defects x) t := by
  choose A B g h using fun i => d.patch hw.pos ht' (hw.center i)
  have hs (i) : tsupport (w i) ⊆ ball (c i) (4*t) :=
    (hw.supported i).trans (ball_subset_ball (by linarith [hw.pos]))
  obtain ⟨hA,hB,hF,hclosed⟩ := weakGlue (D := outerDisk) measurableSet_ball hw.smooth
    hw.compact hs (fun i => (h i).memA) (fun i => (h i).memB) (fun i => (h i).closed)
  obtain ⟨hb,hf⟩ := hw.estimateF d h
  exact ⟨_,_,_,hA,hB,hF,Set.support_indicator_subset,hb,
    hw.estimateA d hn h,hw.estimateB d hn h,hf,hclosed⟩

def ChartEstimate (q Q : ℝ) : Prop :=
  ∃ (M : ℝ) (N : ℕ), 2 ≤ M ∧ ∀ n ≥ N, ∀ x, net q Q n x → noFour x →
    ∃ p b : ℂ → ℂ, ChartData M x p b

theorem ChartEstimate.toGluing (h : ChartEstimate q Q) : GluingEstimate q Q := by
  obtain ⟨M,N,hM,h⟩ := h
  obtain ⟨C,hC,hgrid⟩ := grid_partition
  refine ⟨meshConstant C M,1/32,max 1 N,(meshConstant_bounds hC hM).1,by norm_num,?_⟩
  intro n hn x hx h4 t ht ht'
  obtain ⟨hn1,hnN⟩ := max_le_iff.mp hn
  obtain ⟨p,b,d⟩ := h n hnN x hx h4
  obtain ⟨m,c,w,hm,hc,ho,hw,hp⟩ := hgrid t ht ht'
  have hh : Weights c w t C :=
    ⟨ht,hC,hm,hc,ho,fun i => (hw i).1,fun i => (hw i).2.1,
      fun i => (hw i).2.2.1,fun i => (hw i).2.2.2.1,fun i => (hw i).2.2.2.2,hp⟩
  exact GN4 hh d hn1 ht'

theorem result_of_chart (h : ChartEstimate q Q) : ResultFor q Q := by
  apply result_of_mesh
  refine h.toGluing.toMesh cauchyMass_nonneg ?_
  intro F hF hs L hL
  exact cauchyCorrection hF hs hL

end GeoCD
end
