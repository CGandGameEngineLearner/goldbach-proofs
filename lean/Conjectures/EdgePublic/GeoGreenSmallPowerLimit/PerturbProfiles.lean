import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PerturbLimit
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PerturbTransplant
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PerturbWeights

noncomputable section
namespace GLim.Perturbation
open MeasureTheory Set

variable {A d B R η K β : ℝ} {n m : ℕ}
variable {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
variable {V : X → ℝ} {shift : X × ℂ → X}

def Profiles (V : X → ℝ) (shift : X × ℂ → X) (A : ℝ) : Prop :=
  ∀ R δ : ℝ, 0 < R → 0 < δ → ∃ (m : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ a : X,
    ∃ p : Polynomial ℂ, p.natDegree ≤ m ∧ (∀ z : ℂ, 1 ≤ ‖z‖ → ‖p.eval z‖ ≤ B*‖z‖^m) ∧
      (∀ z, ‖p.eval z‖*Real.exp (-‖z‖^2/2) ≤ A) ∧
      ∀ z, ‖z‖ ≤ R → |‖p.eval z‖*Real.exp (-‖z‖^2/2) - V (shift (a,z))| ≤ δ

omit [MeasurableSpace X] in
lemma profile_patch (hn : m+1 ≤ n) (hR : 2*R ≤ n)
    (hb : cutoff m B R ^ 2 ≤ 2*tolerance A η*n) (hA : 0 ≤ A)
    (hη : 0 < η) (hη₁ : η ≤ 1) (z : Y)
    {p : Polynomial ℂ} (hp : p.natDegree ≤ m)
    (h₁ : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖p.eval w‖ ≤ B*‖w‖^m)
    (h₂ : ∀ w, ‖p.eval w‖*Real.exp (-‖w‖^2/2) ≤ A)
    {a : X} (h₃ : ∀ w, ‖w‖ ≤ Real.sqrt (2*R) →
      |‖p.eval w‖*Real.exp (-‖w‖^2/2) - V (shift (a,w))| ≤ η) :
    ∃ f : Y → ℂ, BddM f ∧ (∀ y, proj n f y = f y) ∧ (∀ y, ‖f y‖ ≤ A+2) ∧
      ∀ y, n*(dist z y/2)^2 ≤ R → |‖f y‖ - V (shift (a,coord n z y))| ≤ 2*η := by
  have hn₁ : 1 ≤ n := by omega
  obtain ⟨f,hf,hr,he⟩ := transplant hn z p hp
  have hg (w : ℂ) (hw : 1 ≤ ‖w‖^2) : ‖p.eval w‖^2 ≤ B^2*(‖w‖^2)^m := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (h₁ w (by nlinarith [norm_nonneg w])) 2
    rwa [mul_pow,← pow_mul,mul_comm m,pow_mul] at h
  have hw (y : Y) (ha : 0 < ‖aa z y‖) := all_weight hn (sq_nonneg (‖coord n z y‖)) ha
    (coord_relation hn₁ ha) hA hη (norm_nonneg _) (h₂ _) (hg _) hb
  refine ⟨f,hf,hr,fun y => ?_,fun y hy => ?_⟩
  · rw [he]
    rcases (norm_nonneg (aa z y)).eq_or_lt with h|h
    · rw [← h,zero_pow (by omega : n ≠ 0),zero_mul]
      linarith
    exact (hw y h).1.trans (by linarith)
  obtain ⟨ha,hw'⟩ := coord_near hn₁ hR hy
  rw [he]
  have h := h₃ (coord n z y) (Real.le_sqrt_of_sq_le hw')
  exact (abs_sub_le _ _ _).trans ((add_le_add ((hw y ha).2 hw') h).trans_eq (two_mul _).symm)

lemma patch_projection (D : Mosaic n K R β) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hA : 0 ≤ A) (hη₁ : η ≤ 1) (hk : H/K*(2*(A+2)) ≤ η)
    {W : Y → ℝ} {f : Y → Y → ℂ} (hf : ∀ z, BddM (f z))
    (hr : ∀ z y, proj n (f z) y = f z y)
    (hb : ∀ z y, ‖f z y‖ ≤ A+2) (hw : ∀ y, |‖f (D.c y) y‖ - W y| ≤ 2*η) :
    ∃ g : Y → ℂ, Chart n g ∧ Measurable g ∧ (∀ y, ‖g y‖ ≤ A+3) ∧
      ∀ y, D.w y = 1 → |‖g y‖ - W y| ≤ 3*η := by
  obtain ⟨hg,hm⟩ := proj_ok (glue_bm D hf hb) n
  have he (y : Y) : |‖proj n (glue D f) y‖ - D.w y*‖f (D.c y) y‖| ≤ η := by
    have h := (abs_norm_sub_norm_le _ _).trans
      ((glue_error D hn hK (by positivity) hf hb hr y).trans hk)
    rwa [glue,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (D.wb y).1] at h
  refine ⟨_,hg,hm.1,fun y => ?_,fun y hy => ?_⟩
  · have hh := mul_le_of_le_one_left (norm_nonneg (f (D.c y) y)) (D.wb y).2
    linarith only [hh,(abs_le.mp (he y)).2,hb (D.c y) y,hη₁]
  have h := he y
  rw [hy,one_mul] at h
  exact (abs_sub_le _ _ _).trans ((add_le_add h (hw y)).trans_eq (by ring))

omit [IsProbabilityMeasure ρ] in
lemma profiles_patchable (hA : 0 ≤ A) (hm : Measurable shift)
    (hs : ∀ z : ℂ, MeasurePreserving (fun a => shift (a,z)) ρ ρ)
    (h : Profiles V shift A) : Patchable ρ V (A+3) := by
  intro r β hr hβ
  let η := min 1 (r/3)
  have hη : 0 < η := by unfold η; positivity
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hη₂ : 3*η ≤ r := by linarith [show η ≤ r/3 from min_le_right _ _]
  let K := max 1 (H*(2*(A+2))/η)
  have hK : 1 ≤ K := le_max_left _ _
  have hk : H/K*(2*(A+2)) ≤ η := by
    have hp : 0 < K := by linarith
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    rw [mul_comm η]
    exact (div_le_iff₀ hη).mp (le_max_right _ _)
  obtain ⟨R,hR,ht⟩ := tile hK hβ
  obtain ⟨m,B,_,hp⟩ := h (Real.sqrt (2*R)) η (by positivity) hη
  have hu := tolerance_pos hA hη
  obtain ⟨N,hN⟩ := exists_nat_ge (max (2*R) (cutoff m B R ^ 2 / (2*tolerance A η)))
  refine ⟨max (m+1) N,fun n hn => ?_⟩
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  obtain ⟨hr',hb⟩ := max_le_iff.mp (hN.trans (by exact_mod_cast hn₂ : (N:ℝ) ≤ n))
  have hb' := (div_le_iff₀' (by positivity : 0 < 2*tolerance A η)).mp hb
  obtain ⟨D⟩ := ht n (by linarith)
  let u := fun y => coord n (D.c y) y
  have hum : Measurable u := meas_patch D.cm D.cs (coord_meas n)
  have hbad : MeasurableSet {y | D.w y ≠ 1} :=
    (measurableSet_eq_fun D.wc.measurable measurable_const).compl
  refine ⟨fun p => shift (p.1,u p.2),hm.comp (measurable_fst.prodMk (hum.comp measurable_snd)),
    fun y => hs (u y),_,hbad,D.bad,fun a => ?_⟩
  obtain ⟨p,hpd,hpg,hpu,hpa⟩ := hp a
  choose f hf hrep hfb hfa using fun z =>
    profile_patch (shift := shift) (V := V) (a := a) hn₁ hr' hb' hA hη hη₁ z hpd hpg hpu hpa
  obtain ⟨g,hg,hgm,hgb,hga⟩ := patch_projection (W := fun y => V (shift (a,u y)))
    D (by omega) hK hA hη₁ hk hf hrep hfb (fun y => hfa (D.c y) y (D.near y))
  exact ⟨g,hg,hgm,hgb,fun y hy => (hga y (not_not.mp hy)).trans hη₂⟩

theorem profiles_sections (hA : 0 ≤ A) (hm : Measurable V) (hp : ∀ᵐ x ∂ρ, 0 < V x)
    (hi : Integrable (fun x => Real.log (V x)^2) ρ)
    (hd : (∫ x, Real.log (V x)^2 ∂ρ) ≤ d) (hm' : Measurable shift)
    (hs : ∀ z : ℂ, MeasurePreserving (fun a => shift (a,z)) ρ ρ)
    (h : Profiles V shift A) : Power.Sections d :=
  sections (by positivity : 0 ≤ A+3) hm hp hi hd (profiles_patchable hA hm' hs h)

end GLim.Perturbation
end
