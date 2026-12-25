import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.B04eBoseFormula

noncomputable section

namespace Conjectures.Bsd.SgCapacityScreenV1.Bose

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits
open Conjectures.Bsd.SgCapacityScreenV1
open Conjectures.Bsd.SgCapacityScreenV1.P
open Conjectures.Bsd.SgCapacityScreenV1.ScoreSector
open Conjectures.Bsd.SgCapacityScreenV1.Mom
open Conjectures.Bsd.SgCapacityScreenV1.Joint
open Filter Topology MeasureTheory
open scoped Classical

-- === RankCircuits/Bose/Doubling.lean ===



open Conjectures.Bsd.SgCapacityScreenV1.Mom OAI.NumberTheory.ExtendedRiemannHypothesis

def Doubles (f : ℝ → ℝ) (w c : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → |f (2*t) - f t - w * Real.log 2| ≤ c / t

variable {f g : ℝ → ℝ} {w v c d : ℝ}

lemma Doubles.sub (hf : Doubles f w c) (hg : Doubles g v d) :
    Doubles (f - g) (w-v) (c+d) := by
  intro t ht
  dsimp
  rw [add_div]
  convert! (abs_sub _ _).trans (add_le_add (hf t ht) (hg t ht)) using 2
  ring

lemma Doubles.nonneg (hf : Doubles f w c) : 0 ≤ c := by
  simpa only [div_one] using (abs_nonneg _).trans (hf 1 zero_lt_one)

lemma Doubles.iter (hf : Doubles f w c) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    |f (2^n*t) - f t - w * (n * Real.log 2)| ≤ 2*c / t := by
  induction n generalizing t with
  | zero => simpa using div_nonneg (mul_nonneg zero_le_two hf.nonneg) ht.le
  | succ n ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]

    convert! (abs_add_le _ _).trans (add_le_add (ih (2*t) (by positivity)) (hf t ht)) using 1
    · congr 1; ring
    · field_simp; ring

open scoped Classical

def sites {X : Type} (r : Pair X) (F : Finset (Pair X)) :=
  (insert r F).image Pair.site

def Doubling (S K : Type) [Field K] : Prop :=
  ∀ {X : Type} (r : Pair X) (F : Finset (Pair X)), Good r F →
    ∃ c, ∀ {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v) (σ : X → S),
      Doubles (fun t => thermal p σ t r F) (W ((sites r F).image σ)) c


-- === RankCircuits/Bose/Echo.lean ===



open MeasureTheory Momentum Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} {K S : Type} [Field K]

structure Air.Echo (A : Air ι E K S) (f : ι → ℝ → ℝ) (w : ι → ℝ) (g : E → ℝ) :
    Prop where
  doubles : ∃ c, ∀ i, Doubles (f i) (w i) c
  continuous : Continuous g
  integrable (T : ℝ) : 0 < T → Integrable g (ν E T)
  fixed (t : ι → ℝ) {T : ℝ} : 0 < T → Tendsto t A.u (𝓝 T) →
    Tendsto (fun i => f i (t i)) A.u (𝓝 (∫ k, g k ∂ν E T))

open scoped Classical

variable (A : Air ι E K S)

lemma Air.echo [PgInst] (hd : Doubling S K) {r : Pair E} {F} (h : Good r F) :
    A.Echo (fun i t => thermal (A.price i) (A.site i) t r F)
      (fun i => A.width i ((sites r F).image (A.site i))) (gain r F) where
  doubles :=
    let ⟨c,hc⟩ := hd r F h
    ⟨c,fun _ => hc _ _⟩

  continuous := gain_continuous ..
  integrable _ hp := (A.formula hp tendsto_const_nhds h).1
  fixed _ _ hp ht := (A.formula hp ht h).2

variable {A} {f f' : ι → ℝ → ℝ} {w w' : ι → ℝ} {g g' : E → ℝ}

namespace Air.Echo

omit [BorelSpace E] in
lemma sub (h : A.Echo f w g) (h' : A.Echo f' w' g') :
    A.Echo (f-f') (w-w') (g-g') where
  doubles :=
    let ⟨_,h⟩ := h.doubles
    let ⟨_,h'⟩ := h'.doubles
    ⟨_,fun i => (h i).sub (h' i)⟩
  continuous := h.continuous.sub h'.continuous
  integrable T hp := (h.integrable T hp).sub (h'.integrable T hp)
  fixed t _ hp ht := by
    change Tendsto _ _ (𝓝 (∫ k, g k - g' k ∂ν E _))
    rw [integral_sub (h.integrable _ hp) (h'.integrable _ hp)]
    exact (h.fixed t hp ht).sub (h'.fixed t hp ht)

lemma defect_bound (h : A.Echo f w g) {M} (hb : ∀ k, |g k| ≤ M)
    (T : ℝ) (hp : 0 < T) :
    Integrable g (Λ E) ∧ |(∫ k, g k ∂ν E T) - (∫ k, g k ∂Λ E)| ≤ M/T := by
  have hm := defect_univ_le E T

  have : IsFiniteMeasure (defect E T) := ⟨hm.trans_lt ENNReal.ofReal_lt_top⟩
  have hi : Integrable g (defect E T) :=
    .of_bound h.continuous.aestronglyMeasurable M (.of_forall hb)
  rw [Λ_eq _ hp, integral_add_measure (h.integrable T hp) hi, sub_add_cancel_left,abs_neg]
  refine ⟨(h.integrable T hp).add_measure hi, ?_⟩
  rw [div_eq_mul_inv]
  refine (norm_integral_le_of_norm_le_const (f:=g) (μ:=defect E T) (.of_forall hb)).trans
    (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hb 0)))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal (by positivity))


lemma hot (h : A.Echo f w g) (hb : ∃ M, ∀ k, |g k| ≤ M)
    (hw : ∀ᶠ i in A.u, w i = 0)
    {t : ι → ℝ} (ht : Tendsto t A.u atTop) :
    Integrable g (Λ E) ∧ Tendsto (fun i => f i (t i)) A.u (𝓝 (∫ k, g k ∂Λ E)) := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨c,hc⟩ := h.doubles
  refine ⟨(h.defect_bound hM 1 zero_lt_one).1, Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  obtain ⟨R,hR,hsmall⟩ : ∃ R, 0 < R ∧ (2*c+M)/R < ε/2 :=
    ((eventually_gt_atTop _).and ((tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const
      (half_pos hε))).exists
  have split t (h : R ≤ t) : ∃ s ∈ Set.Icc R (2*R), ∃ n : ℕ, t = 2^n * s := by
    obtain ⟨n,h1,h2⟩ := exists_nat_pow_near ((le_div_iff₀ hR).mpr (by simpa)) one_lt_two
      (x:=t/R)
    rw [pow_succ] at h2
    refine ⟨t/2^n, ⟨?_,?_⟩, n,by field_simp⟩ <;> field_simp at * <;> linarith

  choose! s hs he using fun i (h : R ≤ t i) => split (t i) h
  have hevent := ht.eventually (eventually_ge_atTop R)
  obtain ⟨T,hT,hlim⟩ := (isCompact_Icc (a:=R) (b:=2*R)).ultrafilter_le_nhds
    (A.u.map s) (le_principal_iff.mpr (hevent.mono hs))
  have hp := hR.trans_le hT.1
  have tend := Metric.tendsto_nhds.mp (h.fixed s hp hlim) _ (half_pos hε)
  filter_upwards [tend,hevent,hw] with i hi hti hwi
  obtain ⟨n,en⟩ := he i hti
  have hv := ((hc i).iter n _ (hR.trans_le (hs i hti).1)).trans
    (div_le_div_of_nonneg_left (mul_nonneg zero_le_two (hc i).nonneg) hR (hs i hti).1)
  rw [← en,hwi,zero_mul,sub_zero,← Real.dist_eq] at hv
  have hu := (h.defect_bound hM T hp).2.trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans (hM 0)) hR hT.1)
  rw [← Real.dist_eq] at hu
  refine (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hv hi) hu).trans ?_)
  rw [add_div] at hsmall
  linarith

end Air.Echo

lemma Air.Echo.pin (h : A.Echo f w g) (hb : ∃ M, ∀ k, |g k| ≤ M)
    {v : ι → ℝ} (c : ℝ)
    (hfv : ∀ T : ℝ, 0 < T → ∀ᶠ i in A.u, |f i T - v i| ≤ c/T) :
    Tendsto v A.u (𝓝 (∫ k, g k ∂Λ E)) := by
  obtain ⟨M,hM⟩ := hb
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨T,hT,hsmall⟩ : ∃ T, 0 < T ∧ (c+M)/T < ε/2 :=
    ((eventually_gt_atTop _).and ((tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const
      (half_pos hε))).exists
  have tend := Metric.tendsto_nhds.mp (h.fixed _ hT tendsto_const_nhds) _ (half_pos hε)
  filter_upwards [tend,hfv T hT] with i hi hv
  have hu := (h.defect_bound hM T hT).2
  rw [← Real.dist_eq] at hu hv
  rw [dist_comm] at hv
  refine (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hv hi) hu).trans ?_)
  rw [add_div] at hsmall
  linarith


-- === RankCircuits/Bose/Width.lean ===




open Conjectures.Bsd.SgCapacityScreenV1.Mom Momentum MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def ridge (o : E) (s : Finset E) (k : E) :=
  ⨆ x : s, ⟪(x:E)-o,k⟫

variable {o : E} {s : Finset E}

private lemma ridge_le (ho : o ∈ s) (k : E) (r : ℝ) :
    ridge o s k ≤ r ↔ ∀ x ∈ s, ⟪x-o,k⟫ ≤ r := by
  let : Nonempty s := ⟨⟨_,ho⟩⟩
  simp [ridge, ciSup_le_iff (Set.finite_range _).bddAbove]

private lemma ridge_nn (ho : o ∈ s) (k : E) : 0 ≤ ridge o s k := by
  simpa using (ridge_le ho k _).mp le_rfl o ho

private lemma ridge_smul (ho : o ∈ s) (k : E) {a : ℝ} (ha : 0 < a) :
    ridge o s (a • k) = a * ridge o s k := by
  apply eq_of_forall_ge_iff
  intro r
  rw [ridge_le ho, ← le_div_iff₀' ha,ridge_le ho]
  simp_rw [real_inner_smul_right,le_div_iff₀' ha]

private def cap (x : ℝ) : ℝ := max (x-1) 0 - max (x-2) 0

private lemma cap_small (x : ℝ) : |cap x| ≤ 1 := by
  rw [cap,abs_le]
  constructor <;> grind

private lemma cap_nonneg (x : ℝ) : 0 ≤ cap x :=
  sub_nonneg.mpr (max_le_max (by linarith) le_rfl)

private def row0 (o : E) : Pair E := ⟨o,0⟩

private def probes (s : Finset E) (a : ℝ) : Finset (Pair E) :=
  s.image (fun x => ⟨x,-a⟩)

private lemma probes_gain (ho : o ∈ s) (a : ℝ) (k : E) :
    gain (row0 o) (probes s a) k = max (ridge o s k-a) 0 := by
  apply eq_of_forall_ge_iff
  intro r
  rw [gain_le_iff,max_le_iff,and_comm,sub_le_iff_le_add,ridge_le ho]
  simp [row0,probes,← sub_eq_add_neg]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma probes_good (o : E) (s : Finset E) {a : ℝ} (ha : 0 < a) :
    Good (row0 o) (probes s a) := by simp [Good,row0,probes,ha]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private lemma ridge_meas (o : E) (s : Finset E) : Measurable (ridge o s) := by
  unfold ridge
  fun_prop

private lemma ridge_integrable (ho : o ∈ s) :
    Integrable (ridge o s) (stdGaussian E) := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun x : s => ‖(x:E)-o‖)).bddAbove
  refine (IsGaussian.integrable_id.norm.const_mul C).mono'
    (ridge_meas o s).aestronglyMeasurable (.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (ridge_nn ho k),ridge_le ho]
  intro x hx
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hC ⟨⟨x,hx⟩,rfl⟩) (norm_nonneg _))

private lemma ridge_gwidth (ho : o ∈ s) :
    Real.sqrt (2 * Real.pi) * (∫ k, ridge o s k ∂stdGaussian E) = gwidth s := by
  have e k : (⨆ x : s, ⟪(x:E),k⟫) = ridge o s k + ⟪o,k⟫ := by
    let : Nonempty s := ⟨⟨_,ho⟩⟩
    apply eq_of_forall_ge_iff
    intro r
    rw [ciSup_le_iff (Set.finite_range _).bddAbove,← le_sub_iff_add_le, ridge_le ho]
    simp [inner_sub_left]
  have hi : Integrable (fun x => x) (stdGaussian E) := IsGaussian.integrable_id
  unfold gwidth
  simp_rw [e]
  rw [integral_add (ridge_integrable ho) (hi.const_inner o),integral_inner hi o,
    integral_id_stdGaussian,inner_zero_right,add_zero]

open Set


private lemma ridge_tail (ho : o ∈ s) {a : ℝ} (ha : 0 < a) :
    Λ E {k | a < ridge o s k} = ENNReal.ofReal (gwidth s / a) := by
  have hm := measurableSet_lt (measurable_const (a:=a)) (ridge_meas o s)
  have hn : {k | a < ridge o s k} ⊆ {(0:E)}ᶜ := by
    rintro k hk (e : k = 0)
    subst k
    exact ha.not_ge ((show a < ridge o s 0 from hk).le.trans
      ((ridge_le ho _ _).mpr (by simp)))
  have hm_sc : Measurable (fun p : E × ℝ => scaleInv p.2 • p.1) :=
    (measurable_scaleInv.comp measurable_snd).smul measurable_fst
  rw [Λ,Measure.restrict_apply hm,Set.inter_eq_self_of_subset_left hn,
    Measure.map_apply hm_sc hm,
    Measure.prod_apply (hm.preimage hm_sc)]
  have eq : gwidth s / a = ∫ k, scaleInv a * ridge o s k ∂stdGaussian E := by
    rw [← ridge_gwidth ho,integral_const_mul]
    unfold scaleInv
    ring
  rw [eq,ofReal_integral_eq_lintegral_ofReal
    ((ridge_integrable ho).const_mul _)
    (.of_forall fun k => mul_nonneg (scaleInv_pos ha).le (ridge_nn ho _))]
  apply lintegral_congr_ae
  refine .of_forall (fun k => ?_)
  beta_reduce
  rw [Measure.restrict_apply ((hm.preimage hm_sc).preimage (by fun_prop))]

  have interval : volume (Ioo (0:ℝ) (scaleInv a * ridge o s k)) = _ :=
    (Real.volume_Ioo).trans (congrArg ENNReal.ofReal (sub_zero _))
  rw [← interval]
  congr 1
  ext r
  change (a < ridge o s (scaleInv r • k) ∧ 0 < r) ↔ 0 < r ∧ r < scaleInv a * ridge o s k
  rw [and_comm]
  refine and_congr_right fun hr => ?_
  rw [ridge_smul ho k (scaleInv_pos hr)]
  unfold scaleInv
  field_simp


private lemma integral_cap (ho : o ∈ s)
    (hi : Integrable (fun k => cap (ridge o s k)) (Λ E)) :
    (∫ k, cap (ridge o s k) ∂Λ E) = gwidth s * Real.log 2 := by
  have hg : 0 ≤ gwidth s := by
    rw [← ridge_gwidth ho]
    exact mul_nonneg (by positivity) (integral_nonneg (ridge_nn ho))
  rw [hi.integral_eq_integral_meas_lt (.of_forall fun _ => cap_nonneg _),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from Ioo_subset_Ioi_self) ?_]
  · trans ∫ x in Ioo (0:ℝ) 1, gwidth s * (1/(1+x))
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have e : {k | x < cap (ridge o s k)} = {k | 1+x < ridge o s k} := by
        obtain ⟨a,b⟩ := hx
        ext k
        simp only [mem_ofPred_eq,cap]
        grind
      have hp : 0 < 1+x := add_pos zero_lt_one hx.1
      simp only [measureReal_def,e,ridge_tail ho hp,ENNReal.toReal_ofReal (div_nonneg hg hp.le)]
      ring

    · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_add_left (fun x : ℝ => 1/x) 1,
        integral_one_div]
      · norm_num
      · norm_num [uIcc]
  · intro x hx
    have hx' : 1 ≤ x := le_of_not_gt (fun h => hx.2 ⟨hx.1,h⟩)
    have e : {k | x < cap (ridge o s k)} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ => not_lt.mpr (((le_abs_self _).trans (cap_small _)).trans hx')
    rw [e]; simp

variable {ι : Type*} {K S : Type} [Field K]

lemma Air.width_of_doubling [PgInst] (hd : Doubling S K) (A : Air ι E K S)
    (s : Finset E) (hs : s.Nonempty) :
    Tendsto (fun i => A.width i (s.image (A.site i))) A.u (𝓝 (gwidth s)) := by
  obtain ⟨o,ho⟩ := hs
  let w i := A.width i (s.image (A.site i))
  let f a i T := thermal (A.price i) (A.site i) T (row0 o) (probes s a)
  have hf a (ha : 0 < a) : A.Echo (f a) w (fun k => max (ridge o s k - a) 0) := by
    have he : sites (row0 o) (probes s a) = s := by
      simp [sites,row0,probes,Finset.image_image,Function.comp_def,ho]
    simpa only [w,he,show gain (row0 o) (probes s a) = _ from funext (probes_gain ho a)]
      using A.echo hd (probes_good o s ha)

  have hh : A.Echo (f 1 - f 2) (w-w) (fun k => cap (ridge o s k)) :=
    (hf _ zero_lt_one).sub (hf _ zero_lt_two)
  have hb := fun k => cap_small (ridge o s k)
  have hi := (hh.defect_bound hb 1 zero_lt_one).1
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  suffices h : Tendsto (fun i => w i * Real.log 2) A.u (𝓝 (gwidth s * Real.log 2)) by
    simpa only [mul_div_cancel_right₀ _ hl] using h.div_const (Real.log 2)
  obtain ⟨c,hc⟩ := (hf _ zero_lt_two).doubles
  rw [← integral_cap ho hi]
  apply hh.pin ⟨_,hb⟩ c
  intro T hT
  refine .of_forall fun i => ?_
  have e : f 1 i T = f 2 i (2*T) := by
    have e : (-1:ℝ)/T = (-2)/(2*T) := by field_simp
    simp [f,thermal,probes,row0,Finset.image_image,Function.comp_def,billPair,e]
  change |f 1 i T - _ - _| ≤ _
  rw [e]
  exact hc i T hT


-- === RankCircuits/Bose/Digit.lean ===




open Polynomial OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Device hiding X

variable {S K I : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v) [Fintype I]

lemma Device.bill_pi_le {A : Type} [CommSemiring A] [Algebra K A]
    (r : Reader S K A)
    (D E : I → Device S A) (c : I → ℝ) (h : ∀ i, Le P (D i) ((E i).bonus (c i))) :
    bill P r (pi D) ≤ bill P r (pi E) + (↑(∑ i, c i) : EReal) := by
  rw [← bill_bonus]
  refine ((pi_le_pi h).test r).trans_eq (Same.test ?_ _)
  exact same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => rfl)
    (fun _ => Finset.sum_add_distrib)

namespace Jet

variable (row : S) (site : I → S)

def thin (d : ℝ) (a : I → ℝ) :=
  bill P (fine row (-d) (lcoeff K))
    (pi fun i => fine (site i) (a i) (fun n => X ^ n))

def thick (d : ℝ) (a : I → ℝ) :=
  bill P (coarse row (-d) Jet.read)
    (pi fun i => coarse (site i) (a i) (pulse (K:=K)))


private lemma deg {B : Type} {L : Layout S B} {u t : B → K} {w d : B → ℝ}
    (hd : (ScoreSector.IsScore L) d) (he : ∀ b, d b ≤ 0 → u b = t b)
    (hz : ∀ b, d b ≠ 0 → u b = 0) :
    (ScoreSector.sector P) L w u ≤ (ScoreSector.sector P) L w t :=
  (ScoreSector.sector_le_deg_zero P) hd w (fun b h => (he b h.le).symm.trans (hz b h.ne))
    (fun b h => he b h.le) (fun b h => not_not.mp (mt (hz b) h))

lemma thick_le (a : I → ℝ) (ha : ∀ i, a i ≤ 0) :
    thick P row site 0 a ≤ thin P row site 0 a + (↑(∑ i, -a i) : EReal) := by
  unfold thick thin
  rw [neg_zero]
  have h := Device.bill_pi_le P (fine row 0 (lcoeff K)) _ _ _
    (fun i => encode_le P (site i) (ha i))
  refine le_trans ?_ ((bill_pair_le P row _).trans h)
  unfold bill price
  refine deg P ((ScoreSector.isScore_atom row (fun r : Slot => (r.1:ℝ))).prod
    (.pi (fun i => ScoreSector.isScore_atom (site i) (fun r : Slot => -(r.1:ℝ))))) ?_ ?_

  · rintro ⟨r,b⟩ d
    rw [Finset.sum_neg_distrib,← sub_eq_add_neg,sub_nonpos] at d
    exact (prod_pulse b r).trans (prod_encode b r (by exact_mod_cast d)).symm
  · rintro ⟨r,b⟩ d
    rw [Finset.sum_neg_distrib,← sub_eq_add_neg,Ne,sub_eq_zero] at d
    exact (prod_pulse b r).trans (ite_eq_right (by exact_mod_cast d))

lemma thin_le (d : ℝ) (a : I → ℝ) (hd : 0 ≤ d) (ha : ∀ i, 0 ≤ a i) :
    thin P row site d a ≤ thick P row site d a + (↑(∑ i, a i) : EReal) := by
  obtain ⟨r,he,hr⟩ := bill_radix P row (neg_nonpos.mpr hd)
  have h := Device.bill_pi_le P (fine row (-d) r) _ _ _
    (fun i => radix_le P (site i) (ha i))
  refine le_trans ?_ (h.trans (add_le_add (hr _) le_rfl))
  unfold thin bill price
  refine deg P ((ScoreSector.isScore_atom row (fun r : ℕ => -(r:ℝ))).prod
    (.pi (fun i => ScoreSector.isScore_atom (site i) (fun r : ℕ => (r:ℝ))))) ?_ ?_
  · rintro ⟨e,n⟩ hv
    rw [neg_add_eq_sub,sub_nonpos] at hv
    have hv' : ∑ i, n i ≤ e := by exact_mod_cast hv
    change (∏ i, X ^ n i).coeff e = r e (∏ i, atPair (radix (n i)))
    rw [← map_prod,he _ _ (by rwa [prod_radix_degree]),
      prod_radix_coeff _ hv', Finset.prod_pow_eq_pow_sum, coeff_X_pow]

  · rintro ⟨e,n⟩ hv
    rw [neg_add_eq_sub,Ne,sub_eq_zero] at hv
    have he : ∑ i, n i ≠ e := by exact_mod_cast hv
    change (∏ i, X ^ n i : K[X]).coeff e = 0
    rw [Finset.prod_pow_eq_pow_sum, coeff_X_pow, ite_eq_right he.symm]


open scoped Classical

private abbrev bit (row : S) (site : I → S) : Device S K where
  X := Bool × (I → Bool)
  loc := (Layout.atom row Bool).prod (.pi (fun i => .atom (site i) Bool))
  w := fun _ => 0
  isScore := .const _ _
  val := ∑ b, fun p => if p = (b,fun _ => b) then 1 else 0

private lemma bit_val (b : Bool) (u : I → Bool) :
    (bit (K:=K) row site).val (b,u) = ∏ i, (if u i = b then 1 else 0) := by
  unfold bit
  dsimp
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · by_cases h : u = fun _ => b
    · simp [h]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
      simp [h]
  · intro c _ h; simp [Ne.symm h]
  · simp

private lemma bit_cost :
    (bit row site).price P =
      (↑(W (insert row (Finset.univ.image site)) * Real.log 2) : EReal) := by
  have hn : (bit (K:=K) row site).val ≠ 0 := fun h => by
    have := congrFun h (true,fun _ => true)
    rw [bit_val] at this
    simp at this
  unfold price
  rw [show (bit (K:=K) row site).w = fun _ => 0 from rfl, (ScoreSector.sector_zero_score P) _ hn]

  unfold FlexPrice.real
  dsimp only [bit]
  rw [pr_val_label_soft P (s:=insert row (Finset.univ.image site)) (by simp),soft_const]
  · simp
  · exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
        (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))))
  · intro s hs b c h
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact h.1 rfl
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hs
    exact h.2 i rfl

lemma thick_eq (d : ℝ) (a : I → ℝ) :
    thick P row site d a = thin P row site (2*d) (fun i => 2*a i) +
      (↑(W (insert row (Finset.univ.image site)) * Real.log 2) : EReal) := by
  unfold thick thin bill
  rw [← bit_cost P, ← price_prod]
  let e : Slot × (I → Slot) ≃ (ℕ × (I → ℕ)) × (Bool × (I → Bool)) :=
    { toFun := fun p => ((p.1.1,fun i => (p.2 i).1),p.1.2,fun i => (p.2 i).2)
      invFun := fun p => ((p.1.1,p.2.1),fun i => (p.1.2 i,p.2.2 i))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply price_eq P e
  · exact fun _ _ _ h => ⟨⟨fun g => (congrArg (fun p : Slot => p.1)) (h.1 g),
      fun i g => (congrArg (fun p : Slot => p.1)) (h.2 i g)⟩, ⟨fun g => (congrArg (fun p : Slot => p.2)) (h.1 g),
      fun i g => (congrArg (fun p : Slot => p.2)) (h.2 i g)⟩⟩
  · rintro ⟨r,b⟩
    change Jet.read r (∏ i, pulse (b i)) =
      (∏ i, X^(b i).1).coeff r.1 * (bit row site).val (r.2,fun i => (b i).2)
    rw [prod_pulse, Finset.prod_pow_eq_pow_sum,coeff_X_pow,bit_val]
    split <;> simp
  · rintro ⟨r,b⟩
    change 2 * -d * r.1 + _ = (-(2*d) * r.1 + _) + 0
    rw [mul_neg,add_zero]
    rfl


-- === RankCircuits/Bose/Assembly.lean ===




open Conjectures.Bsd.SgCapacityScreenV1.Mom OAI.NumberTheory.ExtendedRiemannHypothesis Jet
open scoped Classical

variable {S K X : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v) (σ : X → S)

private lemma shifted {t : ℝ} (ht : 0 < t) {r : Pair X} {F} (h : Good r F) (c : ℝ) :
    thin P (σ r.site) (fun p : F => σ p.val.site)
      ((r.score-c)/t) (fun p => (p.val.score-c)/t)
      = (thermal P σ t r F : EReal) := by
  rw [coe_thermal _ h _ ht]

  rw [← model_adjust _ _ _ (-(c/t)), Finset.image_image,
    model_index _ _ _ (fun p : F => adjust (-(c/t)) (billPair σ t p)) (by intro; simp)]
  unfold thin Device.bill Device.price
  apply (ScoreSector.sector_equiv P) (.prodComm ..)
  · exact (fun _ _ _ h => ⟨h.2,h.1⟩)
  · rintro ⟨e,d⟩
    change (∏ i, Polynomial.X ^ d i).coeff e = if ∑ i, d i = e then 1 else 0
    rw [Finset.prod_pow_eq_pow_sum,Polynomial.coeff_X_pow]
    exact if_congr eq_comm rfl rfl
  · rintro ⟨e,d⟩
    change -((r.score-c)/t)*e + ∑ i : F, ((i.val.score-c)/t) * d i =
      ∑ i : F, (i.val.score/t + -(c/t))*d i - (r.score/t + -(c/t))*e
    simp_rw [sub_div,sub_eq_add_neg]
    ring

end Jet

open Jet

theorem doubling (S K : Type) [Field K] : Doubling S K := by
  intro X r F h
  obtain ⟨b,hb⟩ := ((insert r F).finite_toSet.image Pair.score).bddBelow
  refine ⟨(max (∑ p : F, (p.val.score - b)) (∑ p : F, -(p.val.score-r.score))) / 2, ?_⟩
  intro W v P σ t ht
  let site := fun p : F => σ p.val.site
  let row := σ r.site
  let d c := (r.score - c) / (2*t)
  let a c (p : F) := (p.val.score - c) / (2*t)
  let fee := W ((sites r F).image σ) * Real.log 2
  let f u := thermal P σ u r F
  have ht' := mul_pos zero_lt_two ht
  have e c : thin P row site (d c) (a c) = (f (2*t) : EReal) :=
    shifted P σ ht' h c
  have e' c : thick P row site (d c) (a c) = (↑(f t + fee) : EReal) := by
    have ht2 x : 2 * (x / (2*t)) = x / t := by ring
    have es : insert row (Finset.univ.image site) = (sites r F).image σ := by
      ext
      simp [sites,row,site]
    rw [thick_eq,es,EReal.coe_add]
    unfold d a
    simp_rw [ht2]
    exact congrArg (· + (fee : EReal)) (shifted P σ ht h c)

  change |f (2*t) - f t - fee| ≤ _
  rw [show ∀ x : ℝ, x/2/t=x/(2*t) from fun _ => by ring,abs_le]
  constructor
  · have hh := thick_le P row site (a r.score) (fun p =>
      div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((h p.val p.property).elim (·.le) (fun h => le_of_eq (congrArg _ h))))
        ht'.le)
    rw [← show d r.score = 0 by simp [d], e',e, ← EReal.coe_add,EReal.coe_le_coe_iff] at hh
    unfold a at hh
    simp_rw [← neg_div, ← Finset.sum_div] at hh
    exact (neg_le_neg (div_le_div_of_nonneg_right (le_max_right ..) ht'.le)).trans
      (show -((∑ p : F, -(p.val.score-r.score)) / (2*t)) ≤ _ by linarith)
  · have hn (p) (hp : p ∈ insert r F) := div_nonneg (sub_nonneg.mpr (hb ⟨p,hp,rfl⟩)) ht'.le
    have hh := thin_le P row site (d b) (a b) (hn _ (by simp))
      (fun p => hn _ (Finset.mem_insert_of_mem p.property))
    rw [e',e,← EReal.coe_add,EReal.coe_le_coe_iff] at hh
    unfold a at hh
    rw [← Finset.sum_div] at hh
    exact le_trans (by linarith)
      (div_le_div_of_nonneg_right (le_max_left ..) ht'.le)


open MeasureTheory Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem Air.width_limit [PgInst] {ι : Type*} (A : Air ι E K S)
    (s : Finset E) (hs : s.Nonempty) :
    Tendsto (fun i => A.width i (s.image (A.site i))) A.u (𝓝 (gwidth s)) :=
  A.width_of_doubling (doubling S K) s hs

theorem width_formula [PgInst] (σ : E → S) (h : ∀ x y, P.d (σ x) (σ y) = dist x y)
    (s : Finset E) (hs : s.Nonempty) : W (s.image σ) = gwidth s :=
  tendsto_nhds_unique tendsto_const_nhds ((Air.const P σ h).width_limit s hs)

end Conjectures.Bsd.SgCapacityScreenV1.Bose
