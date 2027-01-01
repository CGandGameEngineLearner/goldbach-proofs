import Conjectures.EdgePublic.FerroTrueOrbitDensity.Thermo
import Conjectures.EdgePublic.FerroTrueOrbitDensity.CylWindow
import Conjectures.EdgePublic.FerroTrueOrbitDensity.CubeMean

noncomputable section
namespace FTOD
open Filter MeasureTheory
open scoped Classical Topology

variable {Ω ι : Type} [MeasurableSpace Ω] {β m : ℝ}

lemma eventually_esc {A : Type} (σ : Equiv.Perm A) (x : A) :
    ∀ᶠ k : ℕ in atTop, Alive σ x k ↔ Esc σ x := by
  by_cases h : Esc σ x
  · exact Eventually.of_forall fun _ => iff_of_true (fun i hi _ => h i hi) h
  · have he := h
    unfold Esc at h
    push Not at h
    obtain ⟨j,hj,hp⟩ := h
    filter_upwards [eventually_ge_atTop j] with k hk
    exact iff_of_false (fun ha => ha _ hj hk hp) he

lemma window_stable [Fintype ι] (σ : Equiv.Perm Z) (u : ι → Z)
    (P : (ι → Prop) → Prop) :
    ∀ᶠ k : ℕ in atTop, P (fun i => Alive σ (u i) k) ↔ P (fun i => Esc σ (u i)) := by
  filter_upwards [eventually_all.mpr (fun i => eventually_esc σ (u i))] with k hk
  rw [show (fun i => Alive σ (u i) k) = (fun i => Esc σ (u i))
    from funext fun i => propext (hk i)]

theorem measurable_esc_window {π : Ω → Equiv.Perm Z}
    (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) [Fintype ι]
    (u : ι → Z) (P : (ι → Prop) → Prop) :
    MeasurableSet {ω | P (fun i => Esc (π ω) (u i))} := by
  have he : {ω | P (fun i => Esc (π ω) (u i))} =
      ⋃ n : ℕ, ⋂ k : ℕ, ⋂ (_ : n ≤ k), {ω | P (fun i => Alive (π ω) (u i) k)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    obtain ⟨N,hN⟩ := eventually_atTop.1 (window_stable (π ω) u P)
    exact ⟨fun h => ⟨N,fun k hk => (hN k hk).mpr h⟩,fun ⟨n,hn⟩ =>
      (hN _ (le_max_left N n)).mp (hn _ (le_max_right N n))⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => measurable_alive_window hm u k P

theorem tendsto_esc_window (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : Ω → Equiv.Perm Z) (hm : ∀ x y, MeasurableSet {ω | π ω x = y})
    [Fintype ι] (u : ι → Z) (P : (ι → Prop) → Prop) :
    Tendsto (fun k : ℕ => (μ {ω | P (fun i => Alive (π ω) (u i) k)}).toReal) atTop
      (𝓝 (μ {ω | P (fun i => Esc (π ω) (u i))}).toReal) := by
  apply (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
  exact tendsto_measure_of_ae_tendsto_indicator atTop (measurable_esc_window hm u P)
    (fun k => measurable_alive_window hm u k P) MeasurableSet.univ (measure_ne_top μ _)
    (Eventually.of_forall fun _ => Set.subset_univ _)
    (ae_of_all _ fun ω => window_stable (π ω) u P)

theorem tendsto_longProb (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hb : 0 < β) (hm : ∀ x y, MeasurableSet {ω | π ω x = y})
    (hc : Cyl μ π β) (z : Z) (k : ℕ) :
    Tendsto (fun l => longProb l β k) atTop (𝓝 (μ {ω | Alive (π ω) z k}).toReal) := by
  simpa only [av_alive] using tendsto_alive μ π hb hm hc z k

theorem orbit_upper (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hb : 0 < β) (hg : Mag β m) (hm : ∀ x y, MeasurableSet {ω | π ω x = y})
    (hc : Cyl μ π β) (z : Z) :
    (μ {ω | Esc (π ω) z}).toReal ≤ 2 * m :=
  cutoff_limit hb hg _ _ (tendsto_longProb μ π hb hm hc z)
    (tendsto_esc_window μ π hm (fun _ : Unit => z) (fun v => v ()))

end FTOD

end

noncomputable section
namespace FTOD
open Filter MeasureTheory
open scoped Classical Topology

variable {Ω ι : Type} [MeasurableSpace Ω] {β : ℝ}

lemma md_add (l : ℕ) (x z : Z) : md l (x + z) = md l x + md l z := by
  ext i
  simp only [md, FSM.md, Pi.add_apply, Int.cast_add]

theorem alive_av_shift (l k : ℕ) (β : ℝ) (u : ι → Z) (P : (ι → Prop) → Prop) (z : Z) :
    av l β (fun σ => if P (fun i => Alive σ (md l (u i + z)) k) then 1 else 0) =
    av l β (fun σ => if P (fun i => Alive σ (md l (u i)) k) then 1 else 0) := by
  rw [av_shift l β (md l z)]
  refine congrArg (av l β) (funext fun σ => ?_)
  have e : (fun i => Alive (Equiv.addRight (md l z) * σ * (Equiv.addRight (md l z))⁻¹)
      (md l (u i + z)) k) = (fun i => Alive σ (md l (u i)) k) := by
    funext i
    rw [md_add]
    exact propext (alive_shift σ (Equiv.addRight (md l z)) (md l (u i)) k)
  rw [e]

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hb : 0 < β) (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) (hc : Cyl μ π β)

include hb hm hc in
theorem esc_window_shift [Fintype ι] (u : ι → Z) (P : (ι → Prop) → Prop) (z : Z) :
    (μ {ω | P (fun i => Esc (π ω) (u i + z))}).toReal =
    (μ {ω | P (fun i => Esc (π ω) (u i))}).toReal := by
  apply tendsto_nhds_unique (tendsto_esc_window μ π hm (fun i => u i + z) P)
  refine (tendsto_esc_window μ π hm u P).congr' (Eventually.of_forall fun k => ?_)
  apply tendsto_nhds_unique (tendsto_alive_window μ π hb hm hc u k P)
  exact (tendsto_alive_window μ π hb hm hc (fun i => u i + z) k P).congr'
    (Eventually.of_forall fun l => alive_av_shift l k β u P z)

def occ (ω : Ω) (z : Z) : ℝ := if Esc (π ω) z then 1 else 0

include hm in
theorem measurable_occ (z : Z) : Measurable (fun ω => occ π ω z) :=
  Measurable.ite (measurable_esc hm z) measurable_const measurable_const

include hm in
theorem occ_shift_meas (z : Z) : Measurable (fun ω t => occ π ω (t + z)) :=
  Measurable.of_eval fun t => measurable_occ π hm (t + z)

include hm in
theorem occ_meas : Measurable (occ π) :=
  Measurable.of_eval fun t => measurable_occ π hm t

include hb hm hc in
theorem stationary (z : Z) :
    μ.map (fun ω t => occ π ω (t + z)) = μ.map (occ π) := by
  have h₀ := occ_meas π hm
  have h₁ := occ_shift_meas π hm z
  apply (ProbabilityTheory.map_eq_iff_forall_finset_map_restrict_eq
    (T := Z) (𝓧 := fun _ => ℝ) (X := fun t ω => occ π ω (t + z))
    (Y := fun t ω => occ π ω t) h₁.aemeasurable h₀.aemeasurable).mpr
  intro I
  have hr := Finset.measurable_restrict (X := fun _ : Z => ℝ) I
  refine Measure.ext fun s hs => ?_
  refine (Measure.map_apply (μ := μ) (hr.comp h₁) hs).trans (Eq.trans ?_
    (Measure.map_apply (μ := μ) (hr.comp h₀) hs).symm)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top μ _)).mp
  exact esc_window_shift μ π hb hm hc (fun i : I => i.val)
    (fun g => (fun i => if g i then (1 : ℝ) else 0) ∈ s) z

end FTOD

end

noncomputable section
namespace FTOD
open Filter MeasureTheory
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {β : ℝ}

def translate (f : Z → ℝ) (z : Z) (t : Z) := f (t + z)

lemma avg_translate (f : Z → ℝ) (M : ℕ) (t z : Z) :
    avg (translate f z) M t = avg f M (t + z) := by
  unfold avg translate
  simp only [add_right_comm t _ z]

theorem dev_translate (f : Z → ℝ) (x : ℝ) (M : ℕ) (z : Z) :
    cubeDeviation id x M (translate f z) = translate (cubeDeviation id x M f) z := by
  funext t
  exact congrArg (fun u => |u - x|) (avg_translate f M t z)

theorem event_translate (f : Z → ℝ) (x a : ℝ) (M R : ℕ) (z : Z) :
    translate f z ∈ cubeEventUpTo (cubeDeviation id x M) a R 0 ↔
    f ∈ cubeEventUpTo (cubeDeviation id x M) a R z := by
  simp only [cubeEventUpTo, Set.mem_ofPred_eq, dev_translate, avg_translate, zero_add]

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hb : 0 < β) (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) (hc : Cyl μ π β)

include hb hm hc in
theorem dev_mean_shift (x : ℝ) (M : ℕ) (z : Z) :
    (∫ ω, cubeDeviation (occ π) x M ω z ∂μ) =
    ∫ ω, cubeDeviation (occ π) x M ω 0 ∂μ := by
  let D (f : Z → ℝ) := cubeDeviation id x M f 0
  have hD : Measurable D :=
    cube_dev_measurable (f := id) (fun t => measurable_pi_apply t) x M 0
  have he (ω : Ω) : cubeDeviation (occ π) x M ω z = D (translate (occ π ω) z) := by
    unfold D
    rw [dev_translate]
    simp only [translate, zero_add]
    rfl
  simp_rw [he]
  have h1 : Measurable (fun ω => translate (occ π ω) z) := occ_shift_meas π hm z
  have heq : μ.map (fun ω => translate (occ π ω) z) = μ.map (occ π) :=
    stationary μ π hb hm hc z
  rw [← integral_map h1.aemeasurable hD.aestronglyMeasurable, heq,
    integral_map (occ_meas π hm).aemeasurable hD.aestronglyMeasurable]
  rfl

include hb hm hc in
theorem dev_prob_shift (x : ℝ) (M : ℕ) (a : ℝ) (R : ℕ) (z : Z) :
    μ (cubeEventUpTo (cubeDeviation (occ π) x M) a R z) =
      μ (cubeEventUpTo (cubeDeviation (occ π) x M) a R 0) := by
  let B := cubeEventUpTo (cubeDeviation (id : (Z → ℝ) → Z → ℝ) x M) a R 0
  have hB : MeasurableSet B :=
    cubeEventUpTo_measurable
      (fun v => cube_dev_measurable (f := id) (fun t => measurable_pi_apply t) x M v)
      a R 0
  have h1 : Measurable (fun ω => translate (occ π ω) z) := occ_shift_meas π hm z
  have h2 : μ.map (fun ω => translate (occ π ω) z) = μ.map (occ π) :=
    stationary μ π hb hm hc z
  have eq := congrArg (fun ν : Measure (Z → ℝ) => ν B) h2
  rw [Measure.map_apply h1 hB, Measure.map_apply (occ_meas π hm) hB] at eq
  have he : (fun ω => translate (occ π ω) z) ⁻¹' B =
      cubeEventUpTo (cubeDeviation (occ π) x M) a R z := by
    ext ω
    exact event_translate (occ π ω) x a M R z
  rw [he] at eq
  exact eq

end FTOD

end

noncomputable section
namespace FTOD

open Filter MeasureTheory Finset
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {β m : ℝ}

def WindowTail (μ : Measure Ω) (π : Ω → Equiv.Perm Z) (m : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (a : ℝ), 0 < a ∧
    ∀ᶠ R : ℕ in atTop, (μ {ω | 2*m+ε <
      avg (fun z => if Alive (π ω) z k then 1 else 0) R 0}).toReal ≤
        Real.exp (-a * ((R:ℝ)+1)^3)

def Density (μ : Measure Ω) (π : Ω → Equiv.Perm Z) (m : ℝ) : Prop :=
  (μ {ω | Esc (π ω) 0}).toReal = 2*m ∧
   μ {ω | ¬ Tendsto (fun r : ℕ =>
    ((univ.filter (fun x : Fin 3 → Fin (r+1) => Esc (π ω) (Cub r x))).card : ℝ) /
      ((r : ℝ)+1)^3) atTop (nhds (2*m))} = 0

omit [MeasurableSpace Ω] in
lemma occ_range (π : Ω → Equiv.Perm Z) (ω : Ω) (z : Z) :
    0 ≤ occ π ω z ∧ occ π ω z ≤ 1 := by
  unfold occ
  split <;> norm_num

lemma occ_integrable (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) (z : Z) :
    Integrable (fun ω => occ π ω z) μ := by
  exact (integrable_const (1 : ℝ)).indicator (measurable_esc hm z)

theorem occ_mean (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hb : 0 < β) (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) (hc : Cyl μ π β) (z : Z) :
    (∫ ω, occ π ω z ∂μ) = (μ {ω | Esc (π ω) 0}).toReal := by
  have ht := esc_window_shift μ π hb hm hc (fun _ : Unit => 0) (fun f => f ()) z
  simp only [zero_add] at ht
  change (∫ ω, Set.indicator {w | Esc (π w) z} (fun _ => (1 : ℝ)) ω ∂μ) = _
  rw [integral_indicator_const _ (measurable_esc hm z), smul_eq_mul, mul_one]
  exact ht

omit [MeasurableSpace Ω] in
lemma occ_avg (π : Ω → Equiv.Perm Z) (ω : Ω) (r : ℕ) :
    avg (occ π ω) r 0 =
    ((univ.filter (fun x : Fin 3 → Fin (r+1) => Esc (π ω) (Cub r x))).card : ℝ) /
      ((r : ℝ)+1)^3 := by
  simp only [avg, occ, zero_add, sum_boole]

theorem density_of_tail (μ : Measure Ω) [IsProbabilityMeasure μ] (π : Ω → Equiv.Perm Z)
    (hb : 0 < β) (hg : Mag β m) (hm : ∀ x y, MeasurableSet {ω | π ω x = y})
    (hc : Cyl μ π β) (hl : 2*m ≤ (μ {ω | Esc (π ω) 0}).toReal)
    (ht : WindowTail μ π m) : Density μ π m := by
  have he := le_antisymm (orbit_upper μ π hb hg hm hc 0) hl
  have hs := measurable_occ π hm
  have hi := occ_integrable μ π hm
  have hv := cubeMean μ (occ π) (2*m) (occ_range π) hi hs
    (fun z => (occ_mean μ π hb hm hc z).trans he) (esc_ae_upper μ π hm ht)
  have ha := cubeLimit μ (occ π) (2*m) (occ_range π) hi hs
    (dev_mean_shift μ π hb hm hc _) (dev_prob_shift μ π hb hm hc _) hv
  refine ⟨he,?_⟩
  simp only [occ_avg] at ha
  exact ha

end FTOD

end
