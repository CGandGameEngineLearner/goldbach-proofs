import Mathlib

noncomputable section
namespace FTOD.Pulse

open Finset
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rays (S : Set E) : Set (E × ℝ) :=
  {z | ∃ x : E, ∃ t : ℝ, x ∈ S ∧ 0 ≤ t ∧ z = t • (x,‖x‖^2)}

def Polar (S : Set E) (f : E →L[ℝ] ℝ) (b : ℝ) : Prop :=
  ∀ x ∈ S, 0 ≤ f x + b * ‖x‖^2

def Reach (S : Set E) (v : E) : Prop :=
  ∀ (f : E →L[ℝ] ℝ) (b : ℝ), Polar S f b → 0 ≤ f v

theorem reach_closed {S : Set E} (h0 : (0:E) ∈ S) {v : E} (hv : Reach S v) :
    (v,(0:ℝ)) ∈ closure (convexHull ℝ (rays S)) := by
  by_contra hx
  obtain ⟨F,a,ha,hF⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (rays S)).closure isClosed_closure hx
  have h (x : E) (hs : x ∈ S) (t : ℝ) (ht : 0 ≤ t) :
      a < t * F (x,‖x‖^2) := by
    have hh := hF _ (subset_closure (subset_convexHull ℝ (rays S)
      (show t • (x,‖x‖^2) ∈ rays S from ⟨x,t,hs,ht,rfl⟩)))
    rw [map_smul, smul_eq_mul] at hh
    exact hh
  have hn : a < 0 := by simpa using h 0 h0 0 le_rfl
  let f : E →L[ℝ] ℝ := F.comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hp : Polar S f (F (0,1)) := by
    intro x hs
    have eq : f x + F (0,1) * ‖x‖^2 = F (x,‖x‖^2) := by
      change F (x,0) + _ = _
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_add]
      simp
    rw [eq]
    by_contra! hneg
    have hp' := h x hs (a / F (x,‖x‖^2)) (div_nonneg_of_nonpos hn.le hneg.le)
    rw [div_mul_cancel₀ _ hneg.ne] at hp'
    exact (lt_irrefl _) hp'
  exact (not_lt.mpr (hv f _ hp)) (ha.trans hn)

theorem finite_cone {S : Set E} (h0 : (0:E) ∈ S) {v : E} (hv : Reach S v)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (u : ι → E),
      (∀ i, 0 ≤ w i) ∧ (∀ i, u i ∈ S) ∧
      ‖(∑ i, w i • u i) - v‖ < ε ∧ (∑ i, w i * ‖u i‖^2) < ε := by
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp (reach_closed h0 hv) ε he
  obtain ⟨ι,I,a,z,ha,_,hz,eq⟩ := mem_convexHull_iff_exists_fintype.mp hy
  change ∀ i, ∃ x : E, ∃ t : ℝ, x ∈ S ∧ 0 ≤ t ∧ z i = t • (x,‖x‖^2) at hz
  choose u t hu ht heq using hz
  rw [dist_comm, dist_eq_norm, ← eq, Prod.norm_def, max_lt_iff] at hd
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
    Prod.smul_snd, heq, sub_zero, smul_smul, smul_eq_mul, Real.norm_eq_abs] at hd
  refine ⟨ι,I,fun i => a i * t i,u,fun i => mul_nonneg (ha i) (ht i),hu,hd.1,?_⟩
  simpa only [mul_assoc] using (abs_lt.mp hd.2).2

structure Mixture (S : Set E) (v : E) (ε : ℝ) where
  ι : Type
  index : Fintype ι
  w : ι → ℝ
  u : ι → E
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ ε
  nn : ∀ i, 0 ≤ w i
  prob : letI := index; ∑ i, w i = 1
  valid : ∀ i, u i ∈ S
  bias : letI := index; ‖(∑ i, w i • u i) - δ • v‖ < δ*ε
  loss : letI := index; (∑ i, w i * ‖u i‖^2) < δ*ε

theorem randomize {S : Set E} (h0 : (0:E) ∈ S) {v : E} (hv : Reach S v)
    {ε : ℝ} (he : 0 < ε) : Nonempty (Mixture S v ε) := by
  obtain ⟨ι,I,a,u,ha,hu,hb,hc⟩ := finite_cone h0 hv he
  let z := ∑ i, a i
  have hz : 0 ≤ z := sum_nonneg fun _ _ => ha _
  let δ := min ε (1 / (z + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : δ * z ≤ 1 := by
    have hle := (le_div_iff₀ (by positivity : 0 < z + 1)).mp
      (show δ ≤ 1 / (z + 1) from min_le_right _ _)
    linarith
  let W : Option ι → ℝ := fun i => Option.elim i (1 - δ * z) fun j => δ * a j
  let U : Option ι → E := fun i => Option.elim i 0 u
  refine ⟨⟨Option ι,inferInstance,W,U,δ,hδ,min_le_left _ _,?_,?_,?_,?_,?_⟩⟩
  · rintro (_|i)
    · exact sub_nonneg.mpr ht
    · exact mul_nonneg hδ.le (ha i)
  · rw [Fintype.sum_option]
    change 1 - δ * z + (∑ i, δ * a i) = 1
    rw [← mul_sum]
    exact sub_add_cancel _ _
  · rintro (_|i)
    · exact h0
    · exact hu i
  · rw [Fintype.sum_option]
    change ‖W none • (0:E) + (∑ i, (δ*a i) • u i) - δ • v‖ < δ*ε
    simp only [smul_zero, zero_add, ← smul_smul, ← Finset.smul_sum, ← smul_sub]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    exact mul_lt_mul_of_pos_left hb hδ
  · rw [Fintype.sum_option]
    change W none * ‖(0:E)‖^2 + (∑ i, δ*a i * ‖u i‖^2) < δ*ε
    simpa [mul_assoc, Finset.mul_sum] using mul_lt_mul_of_pos_left hc hδ

theorem reach_span {S : Set E} {ι : Type} {u : ι → E}
    (h : ∀ f b, Polar S f b → ∀ i, f (u i) = 0)
    (s : Finset ι) (a : ι → ℝ) : Reach S (∑ i ∈ s, a i • u i) := by
  intro f b hf
  simp only [map_sum, map_smul, h f b hf, smul_zero, sum_const_zero, le_refl]

end FTOD.Pulse
