import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Lattice
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Kernel
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.RawLimit

noncomputable section
namespace GLim.Power
open MeasureTheory Set Real Filter Topology

variable {d p M : ℝ} {n : ℕ}

/-- A uniform upper bound for the positive logarithm is enough. -/
def Upper (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ n ≥ N, ∃ x : Fin n → Y,
    (∀ᵐ y ∂μ, V x y ≤ M) ∧ Integrable (fun y => V x y ^ 2) μ ∧
    (∫ y, V x y ^ 2 ∂μ) ≤ d + ε

/-- Polynomial sections before normalization to geometric mean one. -/
def Sections (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (A : ℝ), ∀ n ≥ N, ∃ S : Y → ℂ,
    Chart n S ∧ (∀ y, ‖S y‖ ≤ A) ∧ (∀ᵐ y ∂μ, 0 < ‖S y‖) ∧
    Integrable (fun y => log ‖S y‖ ^ 2) μ ∧ (∫ y, log ‖S y‖ ^ 2 ∂μ) ≤ d + ε

/-- Robust lower bound, uniform in the number of roots. -/
def Lower (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (η : ℝ), 0 < η ∧ ∀ n ≥ N, ∀ (x : Fin n → Y) (u : Y → ℝ),
    Integrable u μ → Integrable (fun y => u y ^ 2) μ →
    (∫ y, |V x y - u y| ∂μ) ≤ η → d - ε ≤ ∫ y, u y ^ 2 ∂μ

lemma center {S : Y → ℂ} (hs : Chart n S) (hnz : ∀ᵐ y ∂μ, 0 < ‖S y‖)
    (hi : Integrable (fun y => log ‖S y‖ ^ 2) μ) :
    ∃ (x : Fin n → Y) (c : ℝ), (∀ᵐ y ∂μ, log ‖S y‖ = c + V x y) ∧
      Integrable (fun y => V x y ^ 2) μ ∧
      (∫ y, V x y ^ 2 ∂μ) + c ^ 2 = ∫ y, log ‖S y‖ ^ 2 ∂μ := by
  obtain ⟨a,x,hx⟩ := hs.factor
  obtain ⟨z,hz,he⟩ := (hnz.and hx).exists
  have ha : 0 < a := pos_of_mul_pos_left (he ▸ hz : 0 < a * amp x z) (amp_nn x z)
  let c := log (a / A n)
  have heq : ∀ᵐ y ∂μ, log ‖S y‖ = c + V x y := by
    filter_upwards [hx,Fae x] with y hy hf
    have h : ‖S y‖ = a/A n * F x y := by rw [hy,F,← mul_assoc,div_mul_cancel₀ _ (Ap n).ne']
    rw [h,log_mul (div_pos ha (Ap n)).ne' hf.ne']
    rfl
  have hv : Integrable (V x) μ := log_F_int _
  have heq' : (fun y => V x y ^ 2) =ᵐ[μ] fun y => log ‖S y‖ ^ 2 - 2*c*V x y - c^2 :=
    heq.mono fun y hy => by dsimp only; rw [hy]; ring
  have hh : Integrable (fun y => log ‖S y‖ ^ 2 - 2*c*V x y) μ := hi.sub (hv.const_mul _)
  refine ⟨x,c,heq,(hh.sub (integrable_const _)).congr heq'.symm,?_⟩
  rw [integral_congr_ae heq',integral_sub hh (integrable_const _),
    integral_sub hi (hv.const_mul _),integral_const_mul]
  simp [V,log_F_mean]

theorem Sections.upper (h : Sections d) : Upper d := by
  intro ε he
  obtain ⟨N,A₀,hN⟩ := h ε he
  refine ⟨N,max 0 (log A₀ + (d+ε) + 1),le_max_left _ _,fun n hn => ?_⟩
  obtain ⟨S,hs,hb,hz,hi,hl⟩ := hN n hn
  obtain ⟨x,c,hc,hv,heq⟩ := center hs hz hi
  have hv0 : 0 ≤ ∫ y, V x y ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine ⟨x,?_,hv,by linarith [sq_nonneg c]⟩
  filter_upwards [hc,hz] with y hy hz'
  have hh := Real.log_le_log hz' (hb y)
  apply le_trans _ (le_max_right _ _)
  nlinarith [sq_nonneg (c + 1/2)]

lemma small_interval {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (hb : f 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, 0 < p → p < δ → f p ≤ b := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt.preimage_mem_nhds (gt_mem_nhds hb))
  refine ⟨δ,hδ,fun p hp hpδ => le_of_lt (h ?_ : f p < b)⟩
  simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hp] using hpδ

lemma Raw_best (hp : 0 < p) (n : ℕ) :
    ∃ x : Fin n → Y, (RawLimit.theta₀ p n - 1)/p^2 = energy p x ∧
    ∀ z : Fin n → Y, energy p x ≤ energy p z := by
  obtain ⟨x,hx,h⟩ := attained hp.le n
  simp only [fee,ite_eq_right hp.ne'] at hx h
  rw [RawLimit.theta_val hp.le, ← hx]
  exact ⟨x,rfl,fun z => div_le_div_of_nonneg_right (sub_le_sub_right (h z) 1) (sq_nonneg _)⟩

theorem Upper.bound (h : Upper d) {ε : ℝ} (he : 0 < ε) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n ≥ N, ∀ p : ℝ, 0 < p → p < δ →
      (RawLimit.theta₀ p n - 1)/p^2 ≤ d/2 + ε := by
  obtain ⟨N,M,hM,hN⟩ := h ε he
  obtain ⟨δ,hδ,hd⟩ := small_interval (f := fun p => exp (p*M)/2*(d+ε))
    (by fun_prop) (b := d/2+ε) (by simp; linarith)
  refine ⟨N,δ,hδ,fun n hn p hp hpδ => ?_⟩
  obtain ⟨x,hu,hi,hx⟩ := hN n hn
  obtain ⟨_,eq,hl⟩ := Raw_best hp n
  rw [eq]
  exact (hl x).trans ((energy_upper hp hM x hu hi).trans
    ((mul_le_mul_of_nonneg_left hx (by positivity)).trans (hd p hp hpδ)))

theorem Lower.bound (h : Lower d) {ε : ℝ} (he : 0 < ε) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n ≥ N, ∀ p : ℝ, 0 < p → p < δ →
      d/2 - ε ≤ (RawLimit.theta₀ p n - 1)/p^2 := by
  obtain ⟨N,η,hη,hN⟩ := h ε he
  let C := |d| + 1
  have hC : 0 < C := by unfold C; positivity
  let M := 3*C/η
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨δ,hδ,hd⟩ := small_interval (f := fun p => -(exp (-p*M)/2*(d-ε)))
    (by fun_prop) (b := -(d/2-ε)) (by simp; linarith)
  refine ⟨N,min δ (1/M),lt_min hδ (by positivity),fun n hn p hp hpδ => ?_⟩
  obtain ⟨x,eq,_⟩ := Raw_best hp n
  rw [eq]
  by_cases hE : energy p x ≤ C
  · obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hpδ
    have herr := clip_error hp hM (lt_div_iff₀ hM |>.mp h₂).le x
    have hb : 3/M * energy p x ≤ η := by
      apply (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 3/M)).trans
      unfold M
      exact le_of_eq (by field_simp)
    have hv := hN n hn x (clip M x) (clip_integrable M x) (clip_sq_integrable hp hM x)
      (herr.trans hb)
    exact (neg_le_neg_iff.mp (hd p hp h₁)).trans
      ((mul_le_mul_of_nonneg_left hv (by positivity)).trans (energy_lower hp hM x))
  unfold C at hE
  linarith [le_abs_self d,abs_nonneg d]

theorem joint (h₁ : Upper d) (h₂ : Lower d) :
    ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ n ≥ N, ∀ p : ℝ, 0 < p → p < δ →
      |(RawLimit.theta₀ p n-1)/p^2-d/2| ≤ ε := by
  intro ε he
  obtain ⟨N,δ,hδ,hu⟩ := h₁.bound he
  obtain ⟨L,r,hr,hl⟩ := h₂.bound he
  refine ⟨max N L,min δ r,lt_min hδ hr,fun n hn p hp hpδ => ?_⟩
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  obtain ⟨hp₁,hp₂⟩ := lt_min_iff.mp hpδ
  exact abs_le.mpr ⟨by linarith [hl n hn₂ p hp hp₂],by linarith [hu n hn₁ p hp hp₁]⟩

end GLim.Power
end
