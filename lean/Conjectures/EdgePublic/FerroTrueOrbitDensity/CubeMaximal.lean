import Conjectures.EdgePublic.FerroTrueOrbitDensity.Basic

noncomputable section
namespace FTOD

open Finset
open scoped Classical

def cube (r : ℕ) (z : Z) : Finset Z :=
  univ.image (fun x => z + Cub r x)

lemma cube_injective (r : ℕ) (z : Z) : Function.Injective (fun x => z + Cub r x) := by
  intro x y h
  have he := add_left_cancel h
  funext i
  apply Fin.ext
  have hi := congrFun he i
  simpa only [Cub, Int.ofNat_inj] using hi

lemma cube_card (r : ℕ) (z : Z) : (cube r z).card = (r+1)^3 := by
  rw [cube, card_image_of_injective _ (cube_injective r z), card_univ]
  simp

lemma cube_mem {r : ℕ} {z w : Z} :
    w ∈ cube r z ↔ ∀ i, z i ≤ w i ∧ w i ≤ z i + (r:ℤ) := by
  constructor
  · intro h i
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    have hi := (x i).isLt
    simp only [Pi.add_apply,Cub]
    omega
  · intro h
    let x : Fin 3 → Fin (r+1) :=
      fun i => ⟨(w i-z i).toNat, by have := h i; omega⟩
    refine mem_image.mpr ⟨x,mem_univ _,?_⟩
    funext i
    simp only [Pi.add_apply,Cub,x]
    have := h i
    omega

lemma cube_center (z : Z) (r : ℕ) : z ∈ cube r z := by
  exact cube_mem.mpr (fun _ => ⟨le_rfl,le_add_of_nonneg_right (Int.natCast_nonneg _)⟩)

lemma cube_avg_eq (f : Z → ℝ) (r : ℕ) (z : Z) :
    avg f r z = (∑ w ∈ cube r z, f w) / ((r:ℝ)+1)^3 := by
  rw [avg,cube,sum_image (cube_injective r z).injOn]

lemma cube_inside {r M N : ℕ} {z : Z} (hz : z ∈ cube N 0) (hr : r ≤ M) :
    cube r z ⊆ cube (N+M) 0 := by
  intro w hw
  refine cube_mem.mpr fun i => ?_
  have h := cube_mem.mp hz i
  have hi := cube_mem.mp hw i
  omega

def cubeShadow (r : ℕ) (z : Z) : Finset Z :=
  cube (2*r) (fun i => z i - r)

lemma cube_shadow_center (z : Z) (r : ℕ) : z ∈ cubeShadow r z := by
  refine cube_mem.mpr fun i => ?_
  omega

lemma cube_shadow {r t : ℕ} {x z w : Z} (h : t ≤ r)
    (hx : w ∈ cube t x) (hz : w ∈ cube r z) : x ∈ cubeShadow r z := by
  refine cube_mem.mpr fun i => ?_
  have hi := cube_mem.mp hx i
  have hj := cube_mem.mp hz i
  omega

lemma cube_shadow_mass (f : Z → ℝ) {r : ℕ} {z : Z} {a : ℝ} (ha : 0 < a)
    (hb : a < avg f r z) :
    ((cubeShadow r z).card:ℝ) * a ≤ 27 * ∑ w ∈ cube r z, f w := by
  rw [cube_avg_eq, lt_div_iff₀ (by positivity)] at hb
  rw [cubeShadow,cube_card]
  push_cast
  calc
    _ ≤ (3*((r:ℝ)+1))^3 * a := by gcongr; linarith
    _ = 27 * (a * ((r:ℝ)+1)^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb.le (by norm_num)

end FTOD

end

noncomputable section
namespace FTOD

open Finset
open scoped Classical

theorem cube_cover (f : Z → ℝ) (hf : ∀ z, 0 ≤ f z) {a : ℝ} (ha : 0 < a)
    (r : Z → ℕ) (S D : Finset Z)
    (h : ∀ x ∈ S, cube (r x) x ⊆ D ∧ a < avg f (r x) x) :
    (S.card:ℝ) * a ≤ 27 * ∑ x ∈ D, f x := by
  induction S using Finset.strongInductionOn generalizing D with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simpa only [card_empty, Nat.cast_zero, zero_mul] using
        (show 0 ≤ 27 * ∑ x ∈ D, f x from mul_nonneg (by norm_num)
          (sum_nonneg (fun x _ => hf x)))
    obtain ⟨z,hz,hmax⟩ := exists_max_image S r hne
    let U := cube (r z) z
    let V := cubeShadow (r z) z
    have hsub : S \ V ⊂ S :=
      ⟨sdiff_subset,fun hle => (mem_sdiff.mp (hle hz)).2 (cube_shadow_center z (r z))⟩
    have hrest : ∀ x ∈ S \ V, cube (r x) x ⊆ D \ U ∧ a < avg f (r x) x := by
      intro x hx
      obtain ⟨hx,hout⟩ := mem_sdiff.mp hx
      refine ⟨?_,(h x hx).2⟩
      intro w hw
      exact mem_sdiff.mpr ⟨(h x hx).1 hw,fun hm => hout (cube_shadow (hmax x hx) hw hm)⟩
    have hmass := ih _ hsub _ hrest
    have hv : ((S ∩ V).card:ℝ) * a ≤ 27 * ∑ w ∈ U, f w := by
      refine le_trans ?_ (cube_shadow_mass f ha (h z hz).2)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) ha.le
    have hc : ((S \ V).card:ℝ) + ((S ∩ V).card:ℝ) = S.card := by
      exact_mod_cast card_sdiff_add_card_inter S V
    have hu : (∑ x ∈ D \ U, f x) + (∑ x ∈ U, f x) = ∑ x ∈ D, f x :=
      sum_sdiff (h z hz).1
    rw [← hc,add_mul,← hu,mul_add]
    exact add_le_add hmass hv

def cubeBad (f : Z → ℝ) (a : ℝ) (M N : ℕ) :=
  (cube N 0).filter fun z => ∃ r ≤ M, a < avg f r z

theorem cube_finite (f : Z → ℝ) (hf : ∀ z, 0 ≤ f z) {a : ℝ} (ha : 0 < a)
    (M N : ℕ) :
    ((cubeBad f a M N).card:ℝ) * a ≤ 27 * ∑ z ∈ cube (N+M) 0, f z := by
  have hx : ∀ z ∈ cubeBad f a M N, ∃ r ≤ M, a < avg f r z :=
    fun _ h => (mem_filter.mp h).2
  choose! r hr hb using hx
  exact cube_cover f hf ha r _ _ (fun z hz =>
    ⟨cube_inside (mem_filter.mp hz).1 (hr z hz), hb z hz⟩)

end FTOD

end

noncomputable section
namespace FTOD
open Filter Finset MeasureTheory
open scoped Classical

variable {Ω : Type*}

def cubeEventUpTo (f : Ω → Z → ℝ) (a : ℝ) (M : ℕ) (z : Z) : Set Ω :=
  {ω | ∃ r ≤ M, a < avg (f ω) r z}

def cubeEvent (f : Ω → Z → ℝ) (a : ℝ) (z : Z) : Set Ω :=
  {ω | ∃ r : ℕ, a < avg (f ω) r z}

lemma cubeEvent_mono (f : Ω → Z → ℝ) (a : ℝ) (z : Z) :
    Monotone (fun M => cubeEventUpTo f a M z) := by
  intro M N h ω hw
  obtain ⟨r,hr,ha⟩ := hw
  exact ⟨r,hr.trans h,ha⟩

lemma cubeEvent_union (f : Ω → Z → ℝ) (a : ℝ) (z : Z) :
    (⋃ M : ℕ, cubeEventUpTo f a M z) = cubeEvent f a z := by
  ext ω
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨_,r,_,hr⟩
    exact ⟨r,hr⟩
  · rintro ⟨r,hr⟩
    exact ⟨r,r,le_rfl,hr⟩

variable [MeasurableSpace Ω]

lemma cube_avg_measurable {f : Ω → Z → ℝ} (h : ∀ z, Measurable (fun ω => f ω z))
    (r : ℕ) (z : Z) : Measurable (fun ω => avg (f ω) r z) := by
  unfold avg
  exact (Finset.measurable_sum _ (fun x _ => h (z + Cub r x))).div_const _

lemma cubeEventUpTo_measurable {f : Ω → Z → ℝ} (h : ∀ z, Measurable (fun ω => f ω z))
    (a : ℝ) (M : ℕ) (z : Z) : MeasurableSet (cubeEventUpTo f a M z) := by
  have he : cubeEventUpTo f a M z =
      ⋃ (r : ℕ) (_ : r ≤ M), {ω | a < avg (f ω) r z} := by
    ext ω
    simp [cubeEventUpTo]
  rw [he]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const (cube_avg_measurable h r z)

lemma cubeEvent_measurable {f : Ω → Z → ℝ} (h : ∀ z, Measurable (fun ω => f ω z))
    (a : ℝ) (z : Z) : MeasurableSet (cubeEvent f a z) := by
  rw [← cubeEvent_union]
  exact MeasurableSet.iUnion fun M => cubeEventUpTo_measurable h a M z

theorem cube_mean_count (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → Z → ℝ)
    (a : ℝ) (ha : 0 < a) (hpos : ∀ ω z, 0 ≤ f ω z)
    (hint : ∀ z, Integrable (fun ω => f ω z) μ)
    (hmeas : ∀ z, Measurable (fun ω => f ω z))
    (hmean : ∀ z, (∫ ω, f ω z ∂μ) = ∫ ω, f ω 0 ∂μ)
    (M : ℕ) (hprob : ∀ z, μ (cubeEventUpTo f a M z) = μ (cubeEventUpTo f a M 0))
    (N : ℕ) :
    ((N:ℝ)+1)^3 * (μ (cubeEventUpTo f a M 0)).toReal * a ≤
      27 * (((N:ℝ)+M+1)^3 * ∫ ω, f ω 0 ∂μ) := by
  let b (z : Z) : Ω → ℝ := (cubeEventUpTo f a M z).indicator 1
  have hb (z : Z) : Integrable (b z) μ :=
    (integrable_const (1:ℝ)).indicator (cubeEventUpTo_measurable hmeas a M z)
  have he (z : Z) : (∫ ω, b z ω ∂μ) = (μ (cubeEventUpTo f a M 0)).toReal := by
    unfold b
    rw [integral_indicator_one (cubeEventUpTo_measurable hmeas a M z),
      measureReal_def,hprob z]
  have hc (ω : Ω) : (∑ z ∈ cube N 0, b z ω) = ((cubeBad (f ω) a M N).card:ℝ) := by
    unfold b
    simp only [Set.indicator_apply,Pi.one_apply]
    rw [sum_boole]
    congr 2
    ext z
    rw [mem_filter, cubeBad, mem_filter]
    rfl
  have hb' := integrable_finsetSum (cube N 0) (fun z _ => hb z)
  have hf' := integrable_finsetSum (cube (N+M) 0) (fun z _ => hint z)
  have h := integral_mono (hb'.mul_const a) (hf'.const_mul (27:ℝ)) (by
    intro ω
    simp only [hc]
    exact cube_finite (f ω) (hpos ω) ha M N)
  rw [integral_mul_const,integral_const_mul,integral_finsetSum _ (fun z _ => hb z),
    integral_finsetSum _ (fun z _ => hint z)] at h
  simp only [he,hmean,sum_const,nsmul_eq_mul,cube_card] at h
  push_cast at h
  exact h

end FTOD

end

noncomputable section
namespace FTOD

open Filter MeasureTheory
open scoped Classical

private lemma cube_boundary_limit {p a b : ℝ} (ha : 0 < a) (M : ℕ)
    (h : ∀ N : ℕ, ((N:ℝ)+1)^3 * p * a ≤ 27 * (((N:ℝ)+M+1)^3 * b)) :
    p ≤ 27 * b / a := by
  have hs : Tendsto (fun N : ℕ => (M:ℝ) / ((N:ℝ)+1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hl : Tendsto (fun N : ℕ => 27 * b * (1 + (M:ℝ) / ((N:ℝ)+1))^3)
      atTop (nhds (27*b)) := by
    simpa using ((hs.const_add 1).pow 3).const_mul (27*b)
  rw [le_div_iff₀ ha]
  refine ge_of_tendsto' hl fun N => ?_
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((N:ℝ)+1)^3)).mp
  calc
    _ = ((N:ℝ)+1)^3 * p * a := by ring
    _ ≤ _ := h N
    _ = _ := by field_simp; ring

variable {Ω : Type*} [MeasurableSpace Ω]

theorem cubeMaximalUpTo (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → Z → ℝ)
    (a : ℝ) (ha : 0 < a) (hpos : ∀ ω z, 0 ≤ f ω z)
    (hint : ∀ z, Integrable (fun ω => f ω z) μ)
    (hmeas : ∀ z, Measurable (fun ω => f ω z))
    (hmean : ∀ z, (∫ ω, f ω z ∂μ) = ∫ ω, f ω 0 ∂μ)
    (M : ℕ) (hprob : ∀ z, μ (cubeEventUpTo f a M z) = μ (cubeEventUpTo f a M 0)) :
    (μ (cubeEventUpTo f a M 0)).toReal ≤ 27 * (∫ ω, f ω 0 ∂μ) / a :=
  cube_boundary_limit ha M (cube_mean_count μ f a ha hpos hint hmeas hmean M hprob)

theorem cubeMaximal (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → Z → ℝ)
    (a : ℝ) (ha : 0 < a) (hpos : ∀ ω z, 0 ≤ f ω z)
    (hint : ∀ z, Integrable (fun ω => f ω z) μ)
    (hmeas : ∀ z, Measurable (fun ω => f ω z))
    (hmean : ∀ z, (∫ ω, f ω z ∂μ) = ∫ ω, f ω 0 ∂μ)
    (hprob : ∀ M z, μ (cubeEventUpTo f a M z) = μ (cubeEventUpTo f a M 0)) :
    (μ (cubeEvent f a 0)).toReal ≤ 27 * (∫ ω, f ω 0 ∂μ) / a := by
  have hlim := tendsto_measure_iUnion_atTop (μ:=μ) (cubeEvent_mono f a 0)
  rw [cubeEvent_union] at hlim
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hlim)
    (fun M => cubeMaximalUpTo μ f a ha hpos hint hmeas hmean M (hprob M))

end FTOD

end
