import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage09

section ArchiveWorldTranslation
section PartShiftLaw

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Push
variable {f v : ℂ → ℝ} {D : ℝ}

def decode (z : I × Bool → ℝ) : Sample I := fun i => (z (i,true),z (i,false))
def values (z : Extra I) (i : I × Bool) := feed i z

theorem decode_meas : Measurable (decode (I := I)) := by unfold decode; fun_prop

theorem decode_values : decode ∘ values (I := I) = forget := rfl

def changeBy (f : ℂ → ℝ) (F : I → Profile B) (t : ℝ) (z : Sample I) : Sample I :=
  fun i => ((z i).1 + t * effect f (F i), (z i).2)

theorem change_meas (f : ℂ → ℝ) (F : I → Profile B) (t : ℝ) : Measurable (changeBy f F t) := by
  unfold changeBy
  fun_prop

theorem decode_slide (f : ℂ → ℝ) (F : I → Profile B) (t : ℝ) :
    decode ∘ slide (signal f F) t = changeBy f F t ∘ decode := by
  funext z i
  simp [decode,slide,signal,changeBy]

theorem ac (hi : ∀ i, Interior b 120 (F i)) (hB : 0 < B) (hb : 40 ≤ b)
    (hf : Bump f) {ν : ProbabilityMeasure (Sample I)} (hj : Joint b F ν) (t : ℝ) :
    (ν : Measure (Sample I)).map (changeBy f F t) ≪ (ν : Measure (Sample I)) := by
  obtain ⟨D,hs⟩ := scaling hf b hB
  obtain ⟨ξ,ht,hξ⟩ := extend hi hB hb hf hs hj
  let μ := (ξ : Measure (Extra I))
  have hm (i : I × Bool) : Measurable (feed i) := pick_meas forget_meas _ _
  have ha := scalar_ac (drive_meas D) hm (drive_joint ht) t
  change (μ.map values).map (slide (fun i => cov[drive D,feed i;μ]) t) ≪ μ.map values at ha
  have he : (fun i => cov[drive D,feed i;μ]) = signal f F := funext (drive_cov hi hb ht)
  rw [he] at ha
  have hd : (μ.map values).map decode = (ν : Measure (Sample I)) := by
    rw [Measure.map_map decode_meas (show Measurable (values (I := I)) from feed_meas),decode_values]
    exact hξ.map_eq
  have hr := ha.map decode_meas
  rw [Measure.map_map decode_meas (slide_meas _ _),decode_slide,
    ←Measure.map_map (change_meas _ _ _) decode_meas,hd] at hr
  exact hr

theorem sample_ac (g : Geometry 4 b N 1) (h : Kernel φ B) (hb : 40 ≤ b)
    (hf : Bump f) (hj : Full b h g.start P) (t : ℝ) :
    ((P : Measure (World N)).map allRead).map (changeBy f (testsAt h g.start) t) ≪
      (P : Measure (World N)).map allRead := by
  have he := ac (enlarged g h hb) h.positive hb hf (ν := P.map allRead) hj t
  rw [ProbabilityMeasure.toMeasure_map] at he
  exact he

end Push

end Center
end PeresOne.Lattice
end
end PartShiftLaw

section PartReadRecovery

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Push
variable {f v : ℂ → ℝ} {D : ℝ}

open TopologicalSpace

theorem recover_fixed (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (hj : Full b h g.start P) (i : Total N) :
    ∀ᵐ z ∂(P : Measure (World N)).map allRead, allRead (mkWorld z) i = z i := by
  cases i with
  | inl p =>
    have ht := same_point (ν := (P.map allRead).map (restrictData Sum.inl)) g h hl (pull_joint hj Sum.inl) p
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map] at ht
    exact ae_of_ae_map (restrict_meas Sum.inl).aemeasurable ht
  | inr p =>
    have ht := Growth.point_ae (aux_bound g h hl p.1) (pull_joint hj (aux p.1))
      (Chart.Layout.baseSlot N) p.2
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map] at ht
    exact ae_of_ae_map (restrict_meas (aux p.1)).aemeasurable ht

omit [IsProbabilityMeasure μ] in
theorem world_ext_ae {X Y : Ω → World N}
    (he : ∀ i, ∀ᵐ ω ∂μ, allRead (X ω) i = allRead (Y ω) i) :
    X =ᵐ[μ] Y := by
  let _ : Nonempty (Domain 4) := ⟨clip 4 0⟩
  have ha (j : ℕ) (s : Slot N) : ∀ᵐ ω ∂μ, (X ω).1 j s = (Y ω).1 j s := by
    have hh := ae_all_iff.mpr fun n => he (.inl (j,s,denseSeq (Domain 4) n))
    filter_upwards [hh] with ω hω
    exact DFunLike.coe_injective ((denseRange_denseSeq (Domain 4)).equalizer
      ((X ω).1 j s).continuous ((Y ω).1 j s).continuous (funext hω))
  have hb (i : Tag) : ∀ᵐ ω ∂μ, (X ω).2 i = (Y ω).2 i := by
    have hh := ae_all_iff.mpr fun n => he (.inr (i,denseSeq (Domain 4) n))
    filter_upwards [hh] with ω hω
    exact DFunLike.coe_injective ((denseRange_denseSeq (Domain 4)).equalizer
      ((X ω).2 i).continuous ((Y ω).2 i).continuous (funext hω))
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (ha j),ae_all_iff.mpr hb] with ω h₁ h₂
  exact Prod.ext (funext fun j => funext (h₁ j)) (funext h₂)

theorem recover (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (hj : Full b h g.start P) :
    mkWorld ∘ allRead =ᵐ[(P : Measure (World N))] id :=
  world_ext_ae fun i => ae_of_ae_map all_meas.aemeasurable (recover_fixed g h hl hj i)

end Push

end Center
end PeresOne.Lattice
end
end PartReadRecovery

section PartWorldShift

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Push
variable {f v : ℂ → ℝ} {D : ℝ}

def translate (h : Kernel φ B) (hN : 0 < N) (f : ℂ → ℝ) (t : ℝ) (v : World N) :=
  mkWorld (changeBy f (testsAt h hN) t (allRead v))

theorem translate_meas (h : Kernel φ B) (hN : 0 < N) (f : ℂ → ℝ) (t : ℝ) :
    Measurable (translate h hN f t) :=
  world_meas.comp ((change_meas _ _ _).comp all_meas)

theorem translate_ac (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (hb : 40 ≤ b) (hf : Bump f) (hj : Full b h g.start P) (t : ℝ) :
    (P : Measure (World N)).map (translate h g.start f t) ≪ (P : Measure (World N)) := by
  have ha := (sample_ac g h hb hf hj t).map world_meas
  have he : ((P : Measure (World N)).map allRead).map mkWorld = (P : Measure (World N)) := by
    rw [Measure.map_map world_meas all_meas,Measure.map_congr (recover g h hl hj),Measure.map_id]
  rw [he,Measure.map_map (change_meas _ _ _) all_meas,
    Measure.map_map world_meas ((change_meas _ _ _).comp all_meas)] at ha
  exact ha

theorem translate_fixed (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (hb : 40 ≤ b) (hf : Bump f) (hj : Full b h g.start P) (t : ℝ) (i : Total N) :
    ∀ᵐ v ∂(P : Measure (World N)), allRead (translate h g.start f t v) i =
      ((allRead v i).1 + t * effect f (testsAt h g.start i), (allRead v i).2) := by
  have he := (sample_ac g h hb hf hj t).ae_le (recover_fixed g h hl hj i)
  exact ae_of_ae_map all_meas.aemeasurable
    (ae_of_ae_map (change_meas _ _ _).aemeasurable he)

end Push

end Center
end PeresOne.Lattice
end
end PartWorldShift
end ArchiveWorldTranslation

section ArchiveCenterNets
section PartCenterUniform

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

theorem gram_bound (g : Geometry 4 b N 1) (h : Kernel density B)
    (i p : Tag) (x y : Domain 4) :
    |gram b N i p x.val y.val| ≤ B / width N p ^ 2 * (2 * limitBound b) := by
  obtain ⟨r,hr,hf,hv⟩ := (eventually_mem_nhdsWithin.and
    ((single_int g h i x).small.and (single_int g h p y).small)).exists
  rw [gram_eq h]
  apply le_of_tendsto (Sine.probe_limit hf hv hr).abs
  filter_upwards [Sine.probe_bound hf hr] with n hn
  have hp := h.positive
  refine hn (by positivity) _ (fun z _ => ?_)
  rw [abs_of_nonneg (Profile.mean_nonneg _ _),single_mean]
  exact div_le_div_of_nonneg_right (h.height _) (sq_nonneg _)

def cap (b N : ℕ) (B u : ℝ) :=
  B / width N one ^ 2 * (2 * limitBound b) + |u * offsetAt true|

theorem cap_nonneg (b N : ℕ) (h : Kernel density B) (u : ℝ) : 0 ≤ cap b N B u := by
  have hp := h.positive
  unfold cap limitBound
  positivity

theorem upper (g : Geometry 4 b N 1) (h : Kernel density B) (u : ℝ) (x : Domain 4) :
    intercept b N x.val + u * offsetAt true ≤ cap b N B u := add_le_add ((le_abs_self _).trans (gram_bound g h start one x x)) (le_abs_self _)

theorem gram_diff (g : Geometry 4 b N 1) (h : Kernel density B) (hl : Regular density M)
    (i p : Tag) (x y z : Domain 4) :
    |gram b N i p x.val y.val - gram b N i p x.val z.val| ≤
      M * dist y.val z.val / width N p ^ 3 * (2 * limitBound b) := by
  obtain ⟨r,hr,hf,hy,hz⟩ := (eventually_mem_nhdsWithin.and
    ((single_int g h i x).small.and ((single_int g h p y).small.and
      (single_int g h p z).small))).exists
  rw [gram_eq h,gram_eq h]
  have hp := hl.1
  have hw := width_pos N p
  apply green_diff hf hy hz hr (by positivity)
  rw [single_mean,single_mean]
  exact scaled_diff hl hw _ _

end Center
end PeresOne.Lattice
end
end PartCenterUniform

section PartCenterChain

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

def singleIndex (c : Bool) (p : Index 4 N) : Total N :=
  Sum.inr ((p.1.val.1,c),p.2)

def singleEnv (c : Bool) (v : World N) : Env 4 N :=
  fun s => v.2 (s.val.1,c)

theorem family_growth (g : Geometry 4 b N 1) (h : Kernel density B)
    (hl : Regular density M) (c : Bool) :
    Growth.Bound (testsAt h g.start ∘ singleIndex c) b 1 (M / width N (0,c) ^ 3) := by
  have hp := width_pos N (0,c)
  have hm := hl.1
  refine ⟨g.start,by positivity,fun p => tests_interior g h _,?_⟩
  intro s x y z
  let n := s.val.1
  change |(single h N (n,c) x.val).mean z - (single h N (n,c) y.val).mean z| ≤ _
  rw [single_mean,single_mean]
  refine (scaled_diff hl (width_pos N (n,c)) _ _ _).trans ?_
  have hs : width N (n,c) = stepSize n * width N (0,c) := by simp [width,stepSize]
  have hw : stepSize n ^ 3 = ((2:ℝ)^(3*n))⁻¹ := by
    rw [stepSize,one_div,inv_pow,inv_pow,←pow_mul,Nat.mul_comm]
  rw [hs,mul_pow,hw,mul_comm _ (width N (0,c)^3),←div_div,div_inv_eq_mul]
  have he : (2:ℝ)^(3*n) ≤ 2^(9*n) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ M * dist x.val y.val /
    width N (0,c)^3)).trans_eq (by unfold n; ring)

theorem env_stable (g : Geometry 4 b N 1) (h : Kernel density B)
    (hl : Regular density M) (hj : Full b h g.start P) (c : Bool) :
    ∀ᵐ v ∂(P : Measure (World N)), Stable (readout (singleEnv c v)) := by
  have ht := Growth.stable (family_growth g h hl c) (pull_joint hj (singleIndex c))
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (restrict_meas _) all_meas] at ht
  exact ae_of_ae_map ((restrict_meas (singleIndex c)).comp all_meas).aemeasurable ht

theorem env_modulus {v : World N} {L J : ℕ} (ht : After (readout (singleEnv c v)) L)
    (hL : L ≤ J) (hn : N ≤ j) (hj : j ≤ 2*J) (he : dist x.val y.val ≤ stepSize (28*J)) :
    dist (v.2 (j,c) x) (v.2 (j,c) y) ≤ 5*stepSize J := by
  let s : Slot N := ⟨(j,0),hn,(Chart.Layout.baseSlot j).property.2⟩
  have hu := ht.modulus s x y (j := J) (by omega) (he.trans (step_anti
    (show depth j J ≤ 28*J by unfold depth; omega)))
  have hb := build_readout (singleEnv c v) ⟨L,ht⟩
  change dist (build _ s x) (build _ s y) ≤ _ at hu
  rw [hb] at hu
  exact hu

end Center
end PeresOne.Lattice
end
end PartCenterChain

section PartCenterNet

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

theorem component_bound (c : Bool) (x y : ℝ × ℝ) :
    |Window.select c x - Window.select c y| ≤ dist x y := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  cases c
  · exact le_max_right _ _
  · exact le_max_left _ _

def costOf (u : ℝ) := ∑ d, |weights u d| * 5

theorem obs_modulus {v : World N} {J : ℕ}
    (ht : ∀ c, ∃ L ≤ J, After (readout (singleEnv c v)) L)
    (hn : N ≤ j) (hj : j ≤ 2*J) (he : dist x.val y.val ≤ stepSize (28*J))
    (u : ℝ) (c : Bool) : |observe allRead u c x j v - observe allRead u c y j v| ≤
      costOf u * stepSize J := by
  unfold observe linear costOf
  rw [←sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [←mul_sub,abs_mul,mul_assoc]
  obtain ⟨L,hL,h⟩ := ht d
  exact mul_le_mul_of_nonneg_left ((component_bound c _ _).trans
    (env_modulus h hL hn hj he)) (abs_nonneg _)

theorem obs_uniform (g : Geometry 4 b N 1) (h : Kernel density B)
    (hl : Regular density M) (hj : Full b h g.start P) (u : ℝ) :
    ∀ᵐ v ∂(P : Measure (World N)), ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
      ∀ j, N ≤ j → j ≤ 2*J → ∀ x y : Domain 4, dist x.val y.val ≤ stepSize (28*J) →
      ∀ c : Bool, |observe allRead u c x j v - observe allRead u c y j v| ≤ ε := by
  filter_upwards [env_stable g h hl hj false,env_stable g h hl hj true] with v ht hu
  obtain ⟨L,hL⟩ := ht
  obtain ⟨K,hK⟩ := hu
  intro ε hε
  have he := (tendsto_const_nhds (x := costOf u)).mul step_limit
  rw [mul_zero] at he
  filter_upwards [he.eventually_lt_const hε,eventually_ge_atTop L,eventually_ge_atTop K]
    with J hJ hl' hk'
  intro j hn hi x y hxy c
  refine (obs_modulus ?_ hn hi hxy u c).trans hJ.le
  intro d
  cases d
  · exact ⟨L,hl',hL⟩
  · exact ⟨K,hk',hK⟩

def net (J : ℕ) := nodes 4 (28*J+1)
def entropy : ℝ := 324 * 2^56

theorem entropy_ge : 1 ≤ entropy := by norm_num [entropy]

theorem net_card (J : ℕ) (hJ : 1 ≤ J) : ((net J).card : ℝ) ≤ entropy^J := by
  refine (nodes_card 4 _).trans ?_
  rw [show 2*(28*J+1) = 2+56*J by omega,pow_add,pow_mul,entropy,mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right ((show (2*((4:ℕ):ℝ)+1)^2 * 2^2 ≤ 324^1 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) hJ)) (by positivity)

theorem cover (x : Domain 4) (J : ℕ) :
    ∃ y ∈ net J, dist x.val y.val ≤ stepSize (28*J) := by
  refine ⟨_,snap_mem (28*J+1) x,(snap_dist _ x).trans_eq ?_⟩
  rw [stepSize,pow_succ,stepSize]
  ring

theorem net_radius (J : ℕ) : stepSize (28*J) ≤ 1 / 64 ^ J := by
  refine (step_anti (show 6*J ≤ 28*J by omega)).trans_eq ?_
  rw [stepSize,one_div,inv_pow,pow_mul,one_div]
  norm_num

end Center
end PeresOne.Lattice
end
end PartCenterNet
end ArchiveCenterNets

section ArchivePixelModulus
section PartMeshTranslate

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Pixel

def zeroSlot (hn : N ≤ j) : Slot N :=
  ⟨(j,0),hn,(Chart.Layout.baseSlot j).property.2⟩

def advance (q : ℕ) (s : Slot N) : Slot N :=
  zeroSlot (s.property.1.trans (Nat.le_add_right _ q))

def locate (q : ℕ) (i : Index 4 N) : Total N := Sum.inl (0,advance q i.1,i.2)

def view (q : ℕ) (v : World N) : Env 4 N := fun s => v.1 0 (advance q s)

theorem translated_bound (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (q : ℕ) : Growth.Bound (testsAt h g.start ∘ locate q) b 1 (M * 2^(9*q)) := by
  refine ⟨g.start,mul_pos hl.1 (by positivity),fun _ => tests_interior g h _,?_⟩
  intro s x y z
  refine (diff_layer h hl g.start 0 (advance q s) x y z).trans_eq ?_
  simp only [advance,zeroSlot,stepSize,pow_zero,one_pow,div_one,mul_add,pow_add]
  ring

theorem shifted_stable (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (hj : Full b h g.start P) (q : ℕ) :
    ∀ᵐ v ∂(P : Measure (World N)), Stable (readout (view q v)) := by
  have ht := Growth.stable (translated_bound g h hl q) (pull_joint hj (locate q))
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (restrict_meas _) all_meas] at ht
  exact ae_of_ae_map ((restrict_meas (locate q)).comp all_meas).aemeasurable ht

theorem shift_modulus (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (hj : Full b h g.start P) (q : ℕ) :
    ∀ᵐ v ∂(P : Measure (World N)), ∀ᶠ n in atTop, ∀ x y : Domain 4,
      dist x.val y.val ≤ stepSize (12*n) →
      dist (field (main v.1) n 0 x.val) (field (main v.1) n 0 y.val) ≤ 5*stepSize q := by
  filter_upwards [shifted_stable g h hl hj q] with v hv
  obtain ⟨L,hL⟩ := hv
  filter_upwards [eventually_ge_atTop (N+L+q)] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ n by omega)
  rw [Nat.add_comm q m] at *
  intro x y he
  let s := zeroSlot (show N ≤ m by omega)
  have he' : dist x.val y.val ≤ stepSize (depth s.val.1 q) :=
    he.trans (step_anti (by change 12*m + 4*q ≤ 12*(m+q); omega))
  have hm := After.modulus hL s x y (j := q) (by change L ≤ m + q; omega) he'
  have hb := build_readout (view q v) ⟨L,hL⟩
  change dist (build _ s x) (build _ s y) ≤ _ at hm
  rw [hb] at hm
  change dist (field (main v.1) (advance q s).val.1 (advance q s).val.2 x.val)
    (field (main v.1) (advance q s).val.1 (advance q s).val.2 y.val) ≤ _
  rw [field_eq,field_eq]
  exact hm

end Pixel

end Center
end PeresOne.Lattice
end
end PartMeshTranslate

section PartPixelLimit

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Pixel

def Vanishes (v : World N) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x y : Domain 4, dist x.val y.val ≤ stepSize (12*n) →
    dist (field (main v.1) n 0 x.val) (field (main v.1) n 0 y.val) ≤ ε

theorem vanishes (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (hj : Full b h g.start P) : ∀ᵐ v ∂(P : Measure (World N)), Vanishes v := by
  filter_upwards [ae_all_iff.mpr (shift_modulus g h hl hj)] with v hv
  intro ε hε
  obtain ⟨q,hq⟩ := (step_limit.eventually_lt_const
    (show (0:ℝ) < ε / 5 by positivity)).exists
  filter_upwards [hv q] with n hn
  exact fun x y he => (hn x y he).trans (by linarith only [hq])

end Pixel

end Center
end PeresOne.Lattice
end
end PartPixelLimit
end ArchivePixelModulus

section ArchiveSpatialShifts
section PartBumpMean

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Push
variable {f v : ℂ → ℝ} {D : ℝ}

open Pixel
variable {n : ℕ}

def plain (h : Kernel φ B) (hn : 0 < n) (x : ℂ) := Window.profile h hn 0 x

theorem plain_mass (h : Kernel φ B) (hn : 0 < n) (x : ℂ) :
    (∫ z, (plain h hn x).mean z) = 1 := by
  have hm (i : ℕ) := h.scaled_mass x (rad_pos n 0 i)
  have hi (i : ℕ) := Integrable.of_integral_ne_zero ((hm i).trans_ne one_ne_zero)
  simp only [plain,Window.profile,Profile.mean,integral_div,
    integral_finsetSum _ (fun i _ => hi i),hm,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact div_self (by positivity)

theorem plain_support (g : Geometry 4 b N 1) (h : Kernel φ B) (hn : N ≤ n)
    (x z : ℂ) (hz : (plain h (g.start.trans_le hn) x).mean z ≠ 0) : dist x z ≤ 1/12 := by
  by_contra! hdist
  apply hz
  simp only [plain,Window.profile,Profile.mean]
  rw [sum_eq_zero,zero_div]
  intro i _
  by_contra hh
  exact hdist.not_ge ((h.scaled_support _ (rad_pos _ _ _) _ hh).trans
    (g.small n hn 0 (zeroSlot hn).property.2 i))

theorem plain_center (h : Kernel φ B) (hn : 0 < n) (x z : ℂ) :
    (plain h hn x).mean (x+z) = (plain h hn 0).mean z := by
  simp [plain,Window.profile,Profile.mean,scaled]

theorem shifted_mean (f : ℂ → ℝ) (h : Kernel φ B) (hn : 0 < n) (x : ℂ) :
    effect f (plain h hn x) = ∫ z, f (x+z) * (plain h hn 0).mean z := by
  unfold effect
  rw [←integral_add_left_eq_self (fun z => f z * (plain h hn x).mean z) x]
  simp only [plain_center]

theorem mean_cont (hf : Bump f) (h : Kernel φ B) (hn : 0 < n) :
    Continuous (fun x => effect f (plain h hn x)) := by
  obtain ⟨C,hC⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  let V := plain h hn 0
  have hi : Integrable V.mean := Integrable.of_integral_ne_zero ((plain_mass h hn 0).trans_ne one_ne_zero)
  simp_rw [shifted_mean]
  refine continuous_of_dominated (bound := fun z => C * ‖V.mean z‖) ?_ ?_ (hi.norm.const_mul C) ?_
  · intro x
    exact ((hf.smooth.continuous.comp (continuous_const.add continuous_id)).mul
      V.mean_cont).aestronglyMeasurable
  · intro x
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · filter_upwards with z
    exact (hf.smooth.continuous.comp (continuous_id.add continuous_const)).mul continuous_const

theorem constant_mean (g : Geometry 4 b N 1) (h : Kernel φ B) (hn : N ≤ n)
    {x : ℂ} {a : ℝ} (he : ∀ z, dist x z ≤ 1/12 → f z = a) :
    effect f (plain h (g.start.trans_le hn) x) = a := by
  let V := plain h (g.start.trans_le hn) x
  have hz (z : ℂ) : f z * V.mean z = a * V.mean z := by
    by_cases h₀ : V.mean z = 0
    · simp [h₀]
    · rw [he z (plain_support g h hn x z h₀)]
  change (∫ z, f z * V.mean z) = a
  simp only [hz,integral_const_mul]
  rw [show (∫ z, V.mean z) = 1 from plain_mass _ _ _,mul_one]

end Push

end Center
end PeresOne.Lattice
end
end PartBumpMean

section PartAllShifts

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Push
variable {f v : ℂ → ℝ} {D : ℝ}

open Pixel
variable {n : ℕ}

open TopologicalSpace

theorem plain_eq (h : Kernel φ B) (hN : 0 < N) (hn : N ≤ n) (x : Domain 4) :
    (testsAt h hN (.inl (0,zeroSlot hn,x))).mean =
      (plain h (hN.trans_le hn) x.val).mean := by
  change (Rings.layer h hN 0 (zeroSlot hn,x)).mean = _
  rw [layer_zero]
  rfl

theorem plain_eval (h : Kernel φ B) (hN : 0 < N) (hn : N ≤ n) (x : Domain 4) (f : ℂ → ℝ) :
    effect f (testsAt h hN (.inl (0,zeroSlot hn,x))) =
      effect f (plain h (hN.trans_le hn) x.val) := by
  simp only [effect,plain_eq]

theorem all_shifts (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (hb : 40 ≤ b) (hf : Bump f) (hj : Full b h g.start P) (t : ℝ) :
    ∀ᵐ v ∂(P : Measure (World N)), ∀ (n : ℕ) (hn : N ≤ n) (x : Domain 4),
      main (translate h g.start f t v).1 (zeroSlot hn) x =
        ((main v.1 (zeroSlot hn) x).1 + t * effect f (plain h (g.start.trans_le hn) x.val),
         (main v.1 (zeroSlot hn) x).2) := by
  let _ : Nonempty (Domain 4) := ⟨clip 4 0⟩
  simp only [ae_all_iff (ι := ℕ)]
  intro n
  rw [ae_all_iff]
  intro hn
  have hh (x : Domain 4) := translate_fixed g h hl hb hf hj t (.inl (0,zeroSlot hn,x))
  have hd := ae_all_iff.mpr fun k => hh (denseSeq (Domain 4) k)
  filter_upwards [hd] with v hv
  have hc := (main v.1 (zeroSlot hn)).continuous
  have ha := (main (translate h g.start f t v).1 (zeroSlot hn)).continuous
  have ht : Continuous (fun x : Domain 4 => effect f (plain h (g.start.trans_le hn) x.val)) :=
    (mean_cont hf h (g.start.trans_le hn)).comp continuous_subtype_val
  have he := (hc.fst.add (continuous_const.mul ht : Continuous
    (fun x : Domain 4 => t * effect f (plain h (g.start.trans_le hn) x.val)))).prodMk hc.snd
  refine congrFun ((denseRange_denseSeq (Domain 4)).equalizer ha he ?_)
  funext k
  specialize hv k
  rw [plain_eval] at hv
  exact hv

theorem field_shift (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (hb : 40 ≤ b) (hf : Bump f) (hj : Full b h g.start P) (t : ℝ) :
    ∀ᵐ v ∂(P : Measure (World N)), ∀ (n : ℕ) (hn : N ≤ n) (x : ℂ),
      field (main (translate h g.start f t v).1) n 0 x =
        ((field (main v.1) n 0 x).1 +
            t * effect f (plain h (g.start.trans_le hn) (clip 4 x).val),
         (field (main v.1) n 0 x).2) := by
  filter_upwards [all_shifts g h hl hb hf hj t] with v hv
  intro n hn x
  have hs : N ≤ n ∧ (0:ℤ) ∈ shifts n := (zeroSlot hn).property
  simp only [field,dite_eq_left hs]
  exact hv n hn (clip 4 x)

end Push

end Center
end PeresOne.Lattice
end
end PartAllShifts
end ArchiveSpatialShifts

section ArchiveDiffuseWindows
section PartShieldBump

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Push
variable {f v : ℂ → ℝ} {D : ℝ}

open Pixel
variable {n : ℕ}

def shield (z : ℂ) := Real.smoothTransition (100-‖z‖^2)
def belt (z : ℂ) := shield z * Real.smoothTransition (‖z‖^2-9/2)
def ramp (p : ℂ →L[ℝ] ℝ) (z : ℂ) := shield z * p z

theorem shield_bump : Bump shield := by
  refine ⟨Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_norm_sq ℝ)),?_⟩
  intro z hz
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith only [hz])

theorem shield_one {z : ℂ} (hz : ‖z‖ ≤ 9) : shield z = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith only [hz,norm_nonneg z])

theorem belt_bump : Bump belt := by
  refine ⟨shield_bump.smooth.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_norm_sq ℝ).sub contDiff_const)),?_⟩
  intro z hz
  rw [belt,shield_bump.vanish z hz,zero_mul]

theorem ramp_bump (p : ℂ →L[ℝ] ℝ) : Bump (ramp p) := by
  refine ⟨shield_bump.smooth.mul p.contDiff,?_⟩
  intro z hz
  rw [ramp,shield_bump.vanish z hz,zero_mul]

theorem belt_core (g : Geometry 4 b N 1) (h : Kernel φ B) (hn : N ≤ n)
    {x : ℂ} (hx : ‖x‖ ≤ 2) : effect belt (plain h (g.start.trans_le hn) x) = 0 := by
  apply constant_mean g h hn
  intro z hd
  have hz : ‖z‖ ≤ 2 + 1/12 := (norm_center x z).trans (add_le_add hx hd)
  rw [belt,Real.smoothTransition.zero_of_nonpos (by nlinarith only [hz,norm_nonneg z]),mul_zero]

theorem belt_band (g : Geometry 4 b N 1) (h : Kernel φ B) (hn : N ≤ n)
    {x : ℂ} (hu : 5/2 ≤ ‖x‖) (hx : ‖x‖ ≤ 3) :
    effect belt (plain h (g.start.trans_le hn) x) = 1 := by
  apply constant_mean g h hn
  intro z hd
  have hz : ‖z‖ ≤ 9 := (norm_center x z).trans ((add_le_add hx hd).trans (by norm_num))
  have hl : 5/2-1/12 ≤ ‖z‖ := by
    have hh := norm_center z x
    rw [dist_comm] at hh
    linarith only [hu,hh,hd]
  rw [belt,shield_one hz,one_mul]
  exact Real.smoothTransition.one_of_one_le (by nlinarith only [hl])

end Push

end Center
end PeresOne.Lattice
end
end PartShieldBump

section PartRampDifference

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Push
variable {f v : ℂ → ℝ} {D : ℝ}

open Pixel
variable {n : ℕ}

theorem plain_small (g : Geometry 4 b N 1) (h : Kernel φ B) (hn : N ≤ n)
    (z : ℂ) (hz : (plain h (g.start.trans_le hn) 0).mean z ≠ 0) : ‖z‖ ≤ 1/12 := by
  simpa only [dist_zero_left] using plain_support g h hn 0 z hz

theorem ramp_diff (g : Geometry 4 b N 1) (h : Kernel φ B) (hn : N ≤ n)
    (p : ℂ →L[ℝ] ℝ) (x y : Domain 4) :
    effect (ramp p) (plain h (g.start.trans_le hn) x.val) -
    effect (ramp p) (plain h (g.start.trans_le hn) y.val) = p x.val - p y.val := by
  let V := plain h (g.start.trans_le hn) 0
  have hc : HasCompactSupport V.mean :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) (1/12))
      fun z hz => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact plain_small g h hn z hz)
  have he (v : Domain 4) :
      Integrable (fun z => ramp p (v.val+z) * V.mean z) := by
    have hu : Continuous (fun z => ramp p (v.val+z)) :=
      (ramp_bump p).smooth.continuous.comp (continuous_const.add continuous_id)
    exact (hu.mul V.mean_cont).integrable_of_hasCompactSupport hc.mul_left
  rw [shifted_mean,shifted_mean,←integral_sub (he x) (he y)]
  have heq : ∀ z, ramp p (x.val+z) * V.mean z - ramp p (y.val+z) * V.mean z =
      (p x.val - p y.val) * V.mean z := by
    intro z
    by_cases hz : V.mean z = 0
    · simp [hz]
    have hi (v : Domain 4) : ‖v.val + z‖ ≤ 9 := by
      have hh := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add v.property.1 v.property.2)
      norm_num at hh
      exact (norm_add_le _ _).trans ((add_le_add hh (plain_small g h hn z hz)).trans (by norm_num))
    rw [ramp,ramp,shield_one (hi x),shield_one (hi y),map_add,map_add]
    ring
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall heq)) ?_
  rw [integral_const_mul,show (∫ z, V.mean z) = 1 from plain_mass _ _ _,mul_one]

theorem separates {x y : Domain 4} (h : x ≠ y) : ∃ p : ℂ →L[ℝ] ℝ, p x.val - p y.val ≠ 0 := by
  by_contra! he
  exact h (Subtype.ext (Complex.ext (sub_eq_zero.mp (he Complex.reCLM))
    (sub_eq_zero.mp (he Complex.imCLM))))

end Push

end Center
end PeresOne.Lattice
end
end PartRampDifference

section PartNoAtom

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Push
variable {f v : ℂ → ℝ} {D : ℝ}

open Pixel
variable {n : ℕ}

theorem diffuse_of_translate {W : Ω → ℝ} (hw : Measurable W)
    (ht : ∀ t : ℝ, ∃ T : Ω → Ω, Measurable T ∧ μ.map T ≪ μ ∧ ∀ᵐ ω ∂μ, W (T ω) = W ω + t) :
    NullSingletonClass (μ.map W) := by
  obtain ⟨y,hy⟩ : ∃ y : ℝ, μ {ω | W ω = y} = 0 := by
    by_contra! h
    exact Set.not_countable_univ ((Measure.countable_meas_level_set_pos (μ := μ) hw).mono
      fun t _ => pos_iff_ne_zero.mpr (h t))
  constructor
  intro x
  obtain ⟨T,hm,ha,he⟩ := ht (y-x)
  have hz : ∀ᵐ ω ∂μ, W (T ω) ≠ y :=
    ae_of_ae_map hm.aemeasurable (ha.ae_le (measure_eq_zero_iff_ae_notMem.mp hy))
  rw [Measure.map_apply hw (measurableSet_singleton x),measure_eq_zero_iff_ae_notMem]
  filter_upwards [hz,he] with ω hω h₀
  intro heq
  change W ω = x at heq
  exact hω (by rw [h₀,heq]; ring)

def difference (n : ℕ) (x y : Domain 4) (v : World N) :=
  (field (main v.1) n 0 x.val).1 - (field (main v.1) n 0 y.val).1

theorem difference_meas (n : ℕ) (x y : Domain 4) : Measurable (difference (N := N) n x y) := by
  have he (z : ℂ) : Measurable (fun v : World N => (field (main v.1) n 0 z).1) :=
    (field_cont n 0).measurable.fst.comp ((main_meas.comp measurable_fst).prodMk measurable_const)
  exact (he _).sub (he _)

theorem diffuse (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (hb : 40 ≤ b) (hj : Full b h g.start P) (hn : N ≤ n) (hne : x ≠ y) :
    NullSingletonClass ((P : Measure (World N)).map (difference n x y)) := by
  obtain ⟨p,hp⟩ := separates hne
  apply diffuse_of_translate (difference_meas n x y)
  intro t
  let c := t / (p x.val - p y.val)
  refine ⟨_,translate_meas h g.start (ramp p) c,translate_ac g h hl hb (ramp_bump p) hj c,?_⟩
  filter_upwards [field_shift g h hl hb (ramp_bump p) hj c] with v hv
  rw [difference,difference,hv n hn,hv n hn,clip_eq,clip_eq]
  have he := ramp_diff g h hn p x y
  have ht : c * (p x.val - p y.val) = t := div_mul_cancel₀ _ hp
  rw [←he] at ht
  dsimp only
  linarith only [ht]

end Push

end Center
end PeresOne.Lattice
end
end PartNoAtom
end ArchiveDiffuseWindows

section ArchivePotentialEstimate
section PartPotSpeed

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings

namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {x y z : ℂ}

open Radial
variable {r s : ℝ} {c d : Bool}

theorem radial_speed (t : ℝ) :
    ‖Radial.rate (t^2) * (2*t)‖ ≤ 4 := by
  by_cases ht : t^2 ≤ 1/2
  · rw [Radial.rate,cutoff_zero ht,zero_div,zero_mul,norm_zero]
    norm_num
  have hp : 0 < t^2 := by linarith
  have hn : 0 ≤ cutoff (t^2) := Real.smoothTransition.nonneg _
  have hu : cutoff (t^2) ≤ 1 := Real.smoothTransition.le_one _
  rw [Radial.rate,Real.norm_eq_abs,abs_mul,abs_mul,abs_div,abs_of_nonneg hn,
    abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div,
    div_le_iff₀ hp]
  refine (mul_le_of_le_one_left (by positivity) hu).trans ?_
  have hs : |t|^2 = t^2 := sq_abs t
  nlinarith only [sq_nonneg (|t|-1/2),hs,show 1/2 < t^2 from lt_of_not_ge ht]

theorem primitive_bound (a b : ℝ) :
    |primitive (a^2) - primitive (b^2)| ≤ 4*|a-b| := by
  let f (t : ℝ) := primitive (t^2)
  have he (t : ℝ) : HasDerivAt f (Radial.rate (t^2) * (2*t)) t := by
    have hq : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
      simpa using! (hasDerivAt_id' t).pow 2
    exact (primitive_der (t^2)).comp t hq
  simpa only [Real.norm_eq_abs] using! (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun t _ => (he t).differentiableAt) (fun t _ => by
      rw [(he t).deriv]; exact radial_speed t) (Set.mem_univ b) (Set.mem_univ a)

theorem pot_bound (hr : 0 < r) (x y z : ℂ) :
    |pot r x y - pot r x z| ≤ (1 / (Radial.mass * r)) * dist y z := by
  have hm := mass_pos
  have he := primitive_bound (‖y-x‖/r) (‖z-x‖/r)
  rw [div_pow,div_pow,←sub_div,abs_div,abs_of_pos hr] at he
  have hf := (abs_norm_sub_norm_le (y-x) (z-x))
  rw [sub_sub_sub_cancel_right,←dist_eq_norm y z] at hf
  unfold pot Radial.profile
  rw [←sub_div,neg_sub_neg,add_sub_add_right_eq_sub,abs_div,
    abs_of_pos (by positivity : 0 < 4*Radial.mass),abs_sub_comm]
  refine (div_le_div_of_nonneg_right he (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hf hr.le)
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ 4*Radial.mass)).trans_eq ?_
  field_simp

theorem gap_bound {R : ℝ} (hr : 0 < r) (hs : 0 < s) (h₁ : R ≤ r) (h₂ : R ≤ s)
    (hR : 0 < R) (x y z : ℂ) :
    |gapPot r s x y - gapPot r s x z| ≤ (2/(Radial.mass * R)) * dist y z := by
  have hm := mass_pos
  have he (a : ℝ) (ha : 0 < a) (hv : R ≤ a) : |pot a x y - pot a x z| ≤
      (1 / (Radial.mass * R)) * dist y z :=
    (pot_bound ha x y z).trans (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hv hm.le)) dist_nonneg)
  rw [gapPot,gapPot,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (he r hr h₁) (he s hs h₂)).trans_eq (by ring))

end Center
end PeresOne.Lattice
end
end PartPotSpeed

section PartPotMove

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings

namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {x y z : ℂ}

open Radial
variable {r s : ℝ} {c d : Bool}

theorem scale_integral (f : ℂ → ℝ) (x : ℂ) (hr : 0 < r) :
    (∫ z, f z * scaled Radial.density x r z) = ∫ w, Radial.density w * f (x-r • w) := by
  let g (z : ℂ) := f z * scaled Radial.density x r z
  have he := Measure.integral_comp_smul_of_nonneg volume (fun z => g (x-z)) r (hR := hr.le)
  have ht (w : ℂ) : g (x-r • w) = Radial.density w * f (x-r • w) / r^2 := by
    unfold g
    rw [scaled,sub_sub_cancel,inv_smul_smul₀ hr.ne',
      ←mul_div_assoc,mul_comm]
  change (∫ w, g (x-r • w)) = _ at he
  simp only [ht,integral_div,Complex.finrank_real_complex,smul_eq_mul,integral_sub_left_eq_self g volume x] at he
  rw [←div_eq_inv_mul] at he
  exact (div_left_inj₀ (by positivity : r^2 ≠ 0)).mp he.symm

theorem move_dist (x y w : ℂ) (r s : ℝ) (hw : ‖w‖ ≤ 1) :
    dist (x-r • w) (y-s • w) ≤ dist x y + |r-s| := by
  rw [dist_eq_norm,sub_sub_sub_comm,←sub_smul,dist_eq_norm]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hw

theorem scale_error {f : ℂ → ℝ} {D : ℝ} (hf : Continuous f) (hd : 0 ≤ D)
    (he : ∀ x y, |f x - f y| ≤ D * dist x y) (x y : ℂ) (hr : 0 < r) (hs : 0 < s) :
    |(∫ z, f z * scaled Radial.density x r z) - (∫ z, f z * scaled Radial.density y s z)| ≤
      D * (dist x y + |r-s|) := by
  obtain ⟨_,hk⟩ := density_kernel
  have hc : HasCompactSupport Radial.density := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:ℂ) 1) fun z hz => Metric.mem_closedBall.mpr
      (by rw [dist_zero_right]; exact hk.support z hz)
  have hi (x : ℂ) (r : ℝ) : Integrable (fun z => Radial.density z * f (x-r • z)) :=
    pair_int hk.cont hc (hf.comp (by fun_prop))
  let C := D * (dist x y + |r-s|)
  have ht : Integrable Radial.density := hk.cont.integrable_of_hasCompactSupport hc
  rw [scale_integral f x hr,scale_integral f y hs,←integral_sub (hi x r) (hi y s)]
  refine abs_integral_le_integral_abs.trans ((integral_mono ((hi x r).sub (hi y s)).abs
    (ht.mul_const C) ?_).trans_eq (by rw [integral_mul_const,hk.mass,one_mul]))
  intro w
  change |Radial.density w * f (x-r • w) - Radial.density w * f (y-s • w)| ≤ Radial.density w * C
  rw [←mul_sub,abs_mul,abs_of_nonneg (hk.nn w)]
  by_cases hw : Radial.density w = 0
  · simp [hw]
  exact mul_le_mul_of_nonneg_left ((he _ _).trans (mul_le_mul_of_nonneg_left
    (move_dist _ _ w _ _ (hk.support w hw)) hd)) (hk.nn _)

end Center
end PeresOne.Lattice
end
end PartPotMove
end ArchivePotentialEstimate

section ArchiveScaleRates
section PartGramLocal

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings

namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {x y z : ℂ}

open Radial
variable {r s : ℝ} {c d : Bool}

variable {i p t : Tag} {X Y Z : Domain 4}

theorem upper_width (N : ℕ) {p : Tag} (hp : 0 < p.1) :
    width N p ≤ stepSize N / 2 := by
  have he : stepSize p.1 ≤ 1/2 := (step_anti hp).trans_eq (by simp [stepSize])
  rw [width,←mul_assoc]
  refine (mul_le_of_le_one_right (mul_pos (step_pos _) (step_pos _)).le
    (factor_range _).2).trans ?_
  exact (mul_le_mul_of_nonneg_right he (step_pos _).le).trans_eq (by ring)

theorem ref_near (g : Geometry 4 b N 1) (ht : 0 < t.1)
    (hd : dist X.val Y.val ≤ stepSize N / 8) :
    gram b N start t X.val Y.val = gram b N start one X.val Y.val := by
  rw [gram_comm g start t,gram_comm g start one]
  apply sub_eq_zero.mp
  rw [gram_gap g]
  have he (z : ℂ) : gapPot (width N t) (width N one) Y.val z *
      scaled density X.val (width N start) z = 0 := by
    by_cases hz : scaled density X.val (width N start) z = 0
    · exact mul_eq_zero_of_right _ hz
    have hu := empty_core (width_pos _ _) hz
    rw [start_size] at hu
    have hw : stepSize N * (5/8) ≤ ‖z-X.val‖ := by
      exact le_of_sq_le_sq (by nlinarith only [hu,sq_nonneg (stepSize N)]) (norm_nonneg _)
    have hm := dist_triangle z Y.val X.val
    rw [dist_comm Y.val X.val,dist_eq_norm z X.val,dist_eq_norm z Y.val] at hm
    have hv (r : Tag) (hr : 0 < r.1) : width N r ≤ ‖z-Y.val‖ := by
      linarith only [hm,hw,hd,upper_width N hr]
    exact mul_eq_zero_of_left (gap_zero (width_pos _ _) (width_pos _ _) (hv t ht)
      (hv one (by decide))) _
  simp only [he,integral_zero]

def fixedSpeed (b N : ℕ) (M : ℝ) :=
  M / width N one ^ 3 * (2 * limitBound b)

theorem fixedSpeed_nn (b N : ℕ) (hm : 0 < M) : 0 ≤ fixedSpeed b N M := by
  have hw := width_pos N one
  unfold fixedSpeed limitBound
  positivity

theorem gram_local (g : Geometry 4 b N 1) (h : Kernel density B) (hl : Regular density M)
    (i : Tag) (hp : 0 < p.1) (ht : 0 < t.1) (hy : dist X.val Y.val ≤ stepSize N / 8)
    (hz : dist X.val Z.val ≤ stepSize N / 8) :
    |gram b N i p X.val Y.val - gram b N i t X.val Z.val| ≤
      (fixedSpeed b N M + 2/(Radial.mass * width N i)) *
        (dist Y.val Z.val + |width N p - width N t|) := by
  have hm := mass_pos
  have hi := width_pos N i
  have hs : width N i ≤ width N start := (width_le N i).trans_eq (start_size N).symm
  have hab := scale_error (f := gapPot (width N i) (width N start) X.val)
    ((pot_c _ _).continuous.sub (pot_c _ _).continuous)
    (by positivity : 0 ≤ 2/(Radial.mass * width N i))
    (gap_bound hi (width_pos _ _) le_rfl hs hi X.val) Y.val Z.val
    (width_pos N p) (width_pos N t)
  rw [←gram_gap g i start p X Y,←gram_gap g i start t X Z,ref_near g hp hy,ref_near g ht hz] at hab
  have ha := gram_diff g h hl start one X Y Z
  have hb : |gram b N start one X.val Y.val - gram b N start one X.val Z.val| ≤
      fixedSpeed b N M * (dist Y.val Z.val + |width N p - width N t|) := by
    exact ha.trans ((show _ = fixedSpeed b N M * dist Y.val Z.val by unfold fixedSpeed; ring).trans_le
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (fixedSpeed_nn _ _ hl.1)))
  rw [add_mul]
  rw [abs_le] at hb hab ⊢
  constructor <;> linarith only [hb,hab]

end Center
end PeresOne.Lattice
end
end PartGramLocal

section PartGramRate

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings

namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {x y z : ℂ}

open Radial
variable {r s : ℝ} {c d : Bool}

variable {i p t : Tag} {X Y Z : Domain 4}

def minimum (N : ℕ) := stepSize N * stepSize N * (3/4)

theorem minimum_pos (N : ℕ) : 0 < minimum N := by
  have hp := step_pos N
  unfold minimum
  positivity

theorem lower_width (N : ℕ) {i : Tag} (hi : i.1 ≤ j+N) :
    stepSize j * minimum N ≤ width N i := by
  have hn := step_pos N
  have hj := step_pos j
  have he : stepSize j * stepSize N ≤ stepSize i.1 := by
    simpa only [stepSize,pow_add] using step_anti hi
  rw [width,minimum]
  refine Eq.trans_le (by ring)
    (mul_le_mul he (mul_le_mul_of_nonneg_left (factor_range i.2).1 hn.le)
      (by positivity) (step_pos _).le)

def speed (b N : ℕ) (M : ℝ) :=
  fixedSpeed b N M + 2 / (Radial.mass * minimum N)

theorem speed_nn (b N : ℕ) (hm : 0 < M) : 0 ≤ speed b N M := add_nonneg (fixedSpeed_nn _ _ hm) (div_nonneg (by norm_num)
    (mul_pos mass_pos (minimum_pos N)).le)

theorem speed_at (b : ℕ) (hm : 0 < M) (hi : i.1 ≤ j+N) :
    fixedSpeed b N M + 2 / (Radial.mass * width N i) ≤ speed b N M * 2^j := by
  have hn := minimum_pos N
  have hj := step_pos j
  have hp := mass_pos
  rw [speed,add_mul]
  refine add_le_add (le_mul_of_one_le_right (fixedSpeed_nn _ _ hm)
    (one_le_pow₀ (by norm_num))) ?_
  refine (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (lower_width N hi) hp.le)).trans_eq ?_
  rw [stepSize,one_div,inv_pow]
  field_simp

theorem ratio_eq (h : j ≤ k) : (2:ℝ)^j * stepSize k = stepSize (k-j) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,stepSize,pow_add,←mul_assoc]
  exact (congrArg (fun z : ℝ => z * stepSize m) ((mul_comm _ _).trans (step_scale j))).trans
    (one_mul _)

theorem gram_rate (g : Geometry 4 b N 1) (h : Kernel density B) (hl : Regular density M)
    (hjk : j ≤ k) (hi : i.1 ≤ j+N) (hp : 0 < p.1) (ht : 0 < t.1)
    (hy : dist X.val Y.val ≤ stepSize N / 8) (hz : dist X.val Z.val ≤ stepSize N / 8)
    {l : ℕ} (hd : dist Y.val Z.val + |width N p - width N t| ≤ 12*stepSize k*stepSize l) :
    |gram b N i p X.val Y.val - gram b N i t X.val Z.val| ≤
      12 * speed b N M * stepSize (k-j) * stepSize l := by
  refine (gram_local g h hl i hp ht hy hz).trans ?_
  have hn := speed_nn b N hl.1
  refine (mul_le_mul (speed_at b hl.1 hi) hd (by positivity) (by positivity)).trans_eq ?_
  rw [←ratio_eq hjk]
  ring

end Center
end PeresOne.Lattice
end
end PartGramRate
end ArchiveScaleRates

section ArchiveLinkVariance
section PartSignedLink

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Energy

variable {l : ℕ} {v : World N} {r : Domain 4} {y₀ : ℂ}

structure Link where
  start : Spot
  finish : Spot
  color : Bool
  sign : Bool

def direction (s : Bool) : ℝ := if s then 1 else -1

theorem abs_direction (s : Bool) : |direction s| = 1 := by cases s <;> simp [direction]

def Link.label (L : Link) (i : Bool) : Total N := Sum.inr (if i then L.start else L.finish)

def Link.coeff (L : Link) (i : Bool) : ℝ := if i then direction L.sign else -direction L.sign

def term (Z : Ω → Sample (Total N)) (L : Link) :=
  linear Z L.label L.coeff L.color

omit [MeasurableSpace Ω] in
theorem term_eq (Z : Ω → Sample (Total N)) (L : Link) (ω : Ω) :
    term Z L ω = direction L.sign *
      (pick Z (.inr L.start) L.color ω - pick Z (.inr L.finish) L.color ω) := by
  simp only [term,linear,Fintype.sum_bool,Link.label,Link.coeff,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem term_process (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Realizes μ b (testsAt h g.start) Z) :
    IsGaussianProcess (term Z) μ :=
  linear_process hj Link.label Link.coeff Link.color

theorem term_mean (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Realizes μ b (testsAt h g.start) Z) (L : Link) :
    (∫ ω, term Z L ω ∂μ) = 0 := linear_mean hj _ _ _

def entry (b N : ℕ) (X Y : Spot) := gram b N X.1 Y.1 X.2.val Y.2.val

theorem entry_eq (g : Geometry 4 b N 1) (h : Kernel density B) (X Y : Spot) :
    greenMatrix b (testsAt h g.start) (.inr X) (.inr Y) = entry b N X Y := by
  rw [entry,gram_eq h]
  rfl

theorem term_cov (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Realizes μ b (testsAt h g.start) Z) (L R : Link) :
    cov[term Z L, term Z R; μ] = if L.color = R.color then
      direction L.sign * direction R.sign *
        ((entry b N L.start R.start - entry b N L.start R.finish) -
        (entry b N L.finish R.start - entry b N L.finish R.finish)) else 0 := by
  rw [term,term,linear_cov hj (tests_interior g h)]
  split
  · simp only [Fintype.sum_bool,Link.label,Link.coeff,ite_true,Bool.false_eq_true,ite_false,
      entry_eq g h]
    ring
  · rfl

end Energy

end Center
end PeresOne.Lattice
end
end PartSignedLink

section PartLinkRows

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Energy

variable {l : ℕ} {v : World N} {r : Domain 4} {y₀ : ℂ}

structure Near (N j : ℕ) (x : ℂ) (X : Spot) : Prop where
  lower : j ≤ X.1.1
  upper : X.1.1 ≤ j+N
  close : dist X.2.val x ≤ 9 * stepSize j

structure Valid (N l j : ℕ) (x : ℂ) (L : Link) : Prop where
  first : Near N j x L.start
  second : Near N j x L.finish
  small : dist L.start.2.val L.finish.2.val +
    |width N L.start.1 - width N L.finish.1| ≤ 12 * stepSize j * stepSize l

def Late (N J : ℕ) := 0 < J ∧ 18 * stepSize J ≤ stepSize N / 8

theorem late_eventually (N : ℕ) : ∀ᶠ J in atTop, Late N J := by
  have hd := step_pos N
  filter_upwards [eventually_gt_atTop 0,step_limit.eventually (gt_mem_nhds
    (show (0:ℝ) < stepSize N / 144 by positivity))] with J hJ h
  exact ⟨hJ,by linarith only [show stepSize J < stepSize N / 144 from h]⟩

variable {J₀ : ℕ} {X₀ Y₀ : Spot} {L R₀ : Link}

theorem close_pair (hlate : Late N J₀) (hj : J₀ ≤ j) (hk : J₀ ≤ k)
    (hx : Near N j y₀ X₀) (hy : Near N k y₀ Y₀) :
    dist X₀.2.val Y₀.2.val ≤ stepSize N / 8 := by
  refine (dist_triangle _ y₀ _).trans ?_
  rw [dist_comm y₀ _]
  linarith only [hlate.2,hx.close,hy.close,step_anti hj,step_anti hk]

theorem entry_rate (g : Geometry 4 b N 1) (h : Kernel density B) (hl : Regular density M)
    (hlate : Late N J₀) (hj : J₀ ≤ j) (hk : j ≤ k) (hx : Near N j y₀ X₀)
    (hr : Valid N l k y₀ R₀) :
    |entry b N X₀ R₀.start - entry b N X₀ R₀.finish| ≤
      12 * speed b N M * stepSize (k-j) * stepSize l := by
  have hp := hlate.1.trans_le (hj.trans hk)
  exact gram_rate g h hl hk hx.upper (hp.trans_le hr.first.lower) (hp.trans_le hr.second.lower)
    (close_pair hlate hj (hj.trans hk) hx hr.first)
    (close_pair hlate hj (hj.trans hk) hx hr.second) hr.small

def lag (j k : ℕ) := (j-k)+(k-j)

theorem lag_comm (j k : ℕ) : lag j k = lag k j := Nat.add_comm _ _

theorem link_rate_le (g : Geometry 4 b N 1) (h : Kernel density B) (hl : Regular density M)
    (hz : Realizes μ b (testsAt h g.start) Z) (hlate : Late N J₀) (hj : J₀ ≤ j) (hk : j ≤ k)
    (ha : Valid N l j y₀ L) (hr : Valid N l k y₀ R₀) :
    |cov[term Z L, term Z R₀; μ]| ≤ 24 * speed b N M * stepSize l * stepSize (lag j k) := by
  rw [term_cov g h hz,show lag j k = k-j by unfold lag; omega]
  split
  · rw [abs_mul,abs_mul,abs_direction,abs_direction,one_mul,one_mul]
    refine (abs_sub _ _).trans ?_
    exact (add_le_add (entry_rate g h hl hlate hj hk ha.first hr)
      (entry_rate g h hl hlate hj hk ha.second hr)).trans_eq (by ring)
  · rw [abs_zero]
    have hs := speed_nn b N hl.1
    have hl' := step_pos l
    have hk' := step_pos (k-j)
    positivity

theorem link_rate (g : Geometry 4 b N 1) (h : Kernel density B) (hl : Regular density M)
    (hz : Realizes μ b (testsAt h g.start) Z) (hlate : Late N J₀) (hj : J₀ ≤ j) (hk : J₀ ≤ k)
    (ha : Valid N l j y₀ L) (hr : Valid N l k y₀ R₀) :
    |cov[term Z L, term Z R₀; μ]| ≤ 24 * speed b N M * stepSize l * stepSize (lag j k) := by
  rcases le_total j k with he | he
  · exact link_rate_le g h hl hz hlate hj he ha hr
  · rw [covariance_comm,lag_comm]
    exact link_rate_le g h hl hz hlate hk he hr ha

end Energy

end Center
end PeresOne.Lattice
end
end PartLinkRows

section PartLagSum

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Energy

variable {l : ℕ} {v : World N} {r : Domain 4} {y₀ : ℂ}

theorem sum_step (s : Finset I) (f : I → ℕ) (hin : Set.InjOn f ↑s) :
    ∑ i ∈ s, stepSize (f i) ≤ 2 := by
  rw [←sum_image hin]
  have hs : Summable stepSize := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (hs.sum_le_tsum _ (fun i _ => (step_pos i).le)).trans_eq ?_
  unfold stepSize
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

variable [Fintype I] {f : I → ℕ}

theorem sum_lag (hf : Function.Injective f) (j : ℕ) :
    ∑ i, stepSize (lag j (f i)) ≤ 4 := by
  rw [←sum_filter_add_sum_filter_not univ (fun i => j ≤ f i)]
  refine (add_le_add (sum_step _ (fun i => lag j (f i)) ?_)
    (sum_step _ (fun i => lag j (f i)) ?_)).trans_eq (by norm_num)
  all_goals
    intro x hx y hy he
    have hu := (mem_filter.mp hx).2
    have hv := (mem_filter.mp hy).2
    apply hf
    dsimp only [lag] at *
    omega

theorem row_majorant (hf : Function.Injective f) (w : I → ℝ) :
    (∑ i, ∑ j, (w i)^2 * stepSize (lag (f i) (f j))) ≤ 4 * ∑ i, (w i)^2 := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_sum,mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_lag hf _) (sq_nonneg _)

theorem weighted_lag (hf : Function.Injective f) (w : I → ℝ) :
    (∑ i, ∑ j, w i * w j * stepSize (lag (f i) (f j))) ≤ 4 * ∑ i, (w i)^2 := by
  have he (i j : I) : 2 * (w i * w j * stepSize (lag (f i) (f j))) ≤
      (w i)^2 * stepSize (lag (f i) (f j)) + (w j)^2 * stepSize (lag (f j) (f i)) := by
    rw [lag_comm (f j),←add_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (w i - w j)])
      (step_pos _).le
  have hh := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => he i j))
  simp only [←mul_sum,sum_add_distrib] at hh
  have hw : (∑ i, ∑ j, (w j)^2 * stepSize (lag (f j) (f i))) =
      ∑ i, ∑ j, (w i)^2 * stepSize (lag (f i) (f j)) := sum_comm
  have hr := row_majorant hf w
  simp only [←mul_sum] at hw hr
  linarith only [hh,hw,hr]

end Energy

end Center
end PeresOne.Lattice
end
end PartLagSum

section PartLinkTest

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Energy

variable {l : ℕ} {v : World N} {r : Domain 4} {y₀ : ℂ}

variable [Fintype I] {f : I → ℕ} {J₀ : ℕ}

def test (Z : Ω → Sample (Total N)) (w : I → ℝ) (p : I → Link) (ω : Ω) :=
  ∑ i, w i * term Z (p i) ω

theorem test_gaussian (g : Geometry 4 b N 1) (h : Kernel density B)
    (hz : Realizes μ b (testsAt h g.start) Z) (w : I → ℝ) (p : I → Link) :
    HasGaussianLaw (test Z w p) μ :=
  (gaussian_combination (term_process g h hz) (fun _ : Unit => p)
    (fun _ => w)).hasGaussianLaw_eval ()

theorem test_mean (g : Geometry 4 b N 1) (h : Kernel density B)
    (hz : Realizes μ b (testsAt h g.start) Z) (w : I → ℝ) (p : I → Link) :
    (∫ ω, test Z w p ω ∂μ) = 0 := by
  unfold test
  rw [integral_finsetSum _ (fun i _ =>
    (((term_process g h hz).hasGaussianLaw_eval (p i)).memLp_two.const_mul (w i)).integrable
      (by norm_num))]
  simp only [integral_const_mul,term_mean g h hz,mul_zero,sum_const_zero]

theorem test_variance (g : Geometry 4 b N 1) (h : Kernel density B)
    (hz : Realizes μ b (testsAt h g.start) Z) (w : I → ℝ) (p : I → Link) :
    Var[test Z w p; μ] = ∑ i, ∑ j, w i * w j * cov[term Z (p i),term Z (p j); μ] := by
  have he : test Z w p = ∑ i, fun ω => w i * term Z (p i) ω := by
    ext ω
    simp [test,Finset.sum_apply]
  have hl (i : I) := ((term_process g h hz).hasGaussianLaw_eval (p i)).memLp_two.const_mul (w i)
  rw [←covariance_self (test_gaussian g h hz w p).memLp_two.aestronglyMeasurable.aemeasurable,
    he,covariance_sum_sum hl hl]
  simp only [covariance_const_mul_left,covariance_const_mul_right,mul_assoc,mul_left_comm]

def budget (b N : ℕ) (M : ℝ) := 384 * speed b N M

theorem budget_nn (b N : ℕ) (hm : 0 < M) : 0 ≤ budget b N M :=
  mul_nonneg (by norm_num) (speed_nn _ _ hm)

theorem depth_le (l : ℕ) : stepSize l ≤ ((3/4:ℝ)^l)^2 := by
  rw [←pow_mul,mul_comm l,pow_mul,stepSize]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem test_bound (g : Geometry 4 b N 1) (h : Kernel density B) (hl : Regular density M)
    (hz : Realizes μ b (testsAt h g.start) Z) (hlate : Late N J₀)
    (hf : Function.Injective f) (hj : ∀ i, J₀ ≤ f i) {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, (w i)^2 ≤ 4 * (J₀:ℝ))
    {p : I → Link} (hp : ∀ i, Valid N l (f i) y₀ (p i)) :
    Var[test Z w p; μ] ≤ budget b N M * J₀ * ((3/4:ℝ)^l)^2 := by
  rw [test_variance g h hz]
  let D := 24 * speed b N M * stepSize l
  have hd : 0 ≤ D := mul_nonneg (mul_nonneg (by norm_num) (speed_nn _ _ hl.1)) (step_pos _).le
  have h₀ : D * (4 * ∑ i, (w i)^2) ≤ budget b N M * J₀ * ((3/4:ℝ)^l)^2 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num)) hd).trans ?_
    have hb := budget_nn b N hl.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (depth_le l) (mul_nonneg hb (Nat.cast_nonneg _)))
    unfold D budget
    exact le_of_eq (by ring)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (weighted_lag hf w) hd).trans h₀)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun t _ => ?_
  have hcov := link_rate g h hl hz hlate (hj i) (hj t) (hp i) (hp t)
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcov)
    (mul_nonneg (hw i) (hw t))).trans_eq (by unfold D; ring)

end Energy

end Center
end PeresOne.Lattice
end
end PartLinkTest
end ArchiveLinkVariance

section ArchiveCoarseIdentity
section PartZeroRows

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

variable [Fintype J]

theorem probe_converges {U V : Profile B} (hu : Interior b a U) (hv : Interior b a V) :
    Tendsto (fun n => Sine.probe U b n V.mean) atTop
      (𝓝 (Sine.green ((b:ℝ)+1) U.mean V.mean)) := by
  obtain ⟨r,hr,h₁,h₂⟩ :=
    (eventually_mem_nhdsWithin.and (hu.small.and hv.small)).exists
  exact Sine.probe_limit h₁ h₂ hr

theorem row_zero (hi : ∀ i, Interior b a (F i))
    (e : J → I) (v : J → ℝ) (he : ∑ j, v j • (F (e j)).mean = 0) (i : I) :
    ∑ j, v j * greenMatrix b F i (e j) = 0 := by
  have ht : Tendsto (fun n => ∑ j, v j * Sine.probe (F i) b n (F (e j)).mean)
      atTop (𝓝 (∑ j, v j * greenMatrix b F i (e j))) :=
    tendsto_finsetSum _ fun j _ => (probe_converges (hi i) (hi (e j))).const_mul (v j)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards with n
  have hh := congrArg (Sine.probe (F i) b n) he
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using hh.symm

theorem linear_zero (hj : Realizes μ b F X) (hi : ∀ i, Interior b a (F i))
    (e : J → I) (v : J → ℝ) (he : ∑ j, v j • (F (e j)).mean = 0) (c : Bool) :
    ∀ᵐ ω ∂μ, linear X e v c ω = 0 := by
  have hm := linear_meas hj.meas e v c
  have hl : MemLp (linear X e v c) 2 μ :=
    ((linear_process hj (fun _ : Unit => e) (fun _ => v) (fun _ => c)).hasGaussianLaw_eval ()).memLp_two
  have hz : Var[linear X e v c; μ] = 0 := by
    rw [←covariance_self hm.aemeasurable,linear_cov hj hi,ite_eq_left rfl]
    refine sum_eq_zero fun i _ => ?_
    simp only [mul_assoc,←mul_sum,row_zero hi e v he,mul_zero]
  simpa only [linear_mean hj] using ae_eq_integral_of_variance_eq_zero hl hz

end Center
end PeresOne.Lattice
end
end PartZeroRows

section PartCoarseSum

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

def coarseAt (x : Domain 4) (j : ℕ) : Total N :=
  Sum.inl (j,Chart.Layout.baseSlot N,x)

def scaleLabel (x : Domain 4) (j : ℕ) : Option (Fin N) → Total N
  | none => coarseAt x j
  | some i => whereAt x (j + i.val) false

def scaleWt (N : ℕ) : Option (Fin N) → ℝ
  | none => 1
  | some _ => - (N:ℝ)⁻¹

theorem scaled_coarse (h : Kernel φ B) (hN : 0 < N) (x : Domain 4) (j : ℕ) :
    ∑ i, scaleWt N i • (testsAt h hN (scaleLabel x j i)).mean = 0 := by
  ext z
  rw [Fintype.sum_option,Pi.add_apply,Finset.sum_apply]
  have hw (i : ℕ) : width N (j+i,false) = rad N (0-j) i := by
    rw [shrink_rad (n := N) (t := 0) (Chart.Layout.baseSlot N).property.2 j i]
    simp only [width,factor,Bool.false_eq_true,ite_false,stepSize,rad,sub_zero,Int.toNat_natCast,pow_add]
    ring
  change 1 * (((∑ i ∈ range N, scaled φ x.val (rad N (0-j) i) z)) / (N:ℝ)) +
    (∑ i : Fin N, -(N:ℝ)⁻¹ * (single h N (j+i.val,false) x.val).mean z) = 0
  simp only [single_mean,hw,←mul_sum,
    Fin.sum_univ_eq_sum_range (fun i => scaled φ x.val (rad N (0-j) i) z)]
  ring

theorem avg_fixed (g : Geometry 4 b N 1) (h : Kernel φ B)
    (hj : Realizes μ b (testsAt h g.start) Z) (x : Domain 4) (c : Bool) (j : ℕ) :
    ∀ᵐ ω ∂μ, pick Z (coarseAt x j) c ω =
      (∑ i : Fin N, pick Z (whereAt x (j+i.val) false) c ω) / (N:ℝ) := by
  filter_upwards [linear_zero hj (tests_interior g h) _ _ (scaled_coarse h g.start x j) c]
    with ω hω
  simp only [linear,Fintype.sum_option,scaleWt,scaleLabel,one_mul,←mul_sum] at hω
  rw [div_eq_mul_inv]
  linarith only [hω]

end Center
end PeresOne.Lattice
end
end PartCoarseSum

section PartCoarseAll

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

open TopologicalSpace

def sensor (v : World N) (c : Bool) (x : Domain 4) (p : Tag) :=
  Window.select c (v.2 p x)

theorem sensor_cont (c : Bool) (p : Tag) :
    Continuous (fun t : World N × Domain 4 => sensor t.1 c t.2 p) := by
  have hc : Continuous (fun t : World N × Domain 4 => t.1.2 p t.2) := by fun_prop
  cases c
  · exact hc.snd
  · exact hc.fst

theorem avg_world (g : Geometry 4 b N 1) (h : Kernel φ B) (hj : Full b h g.start P) :
    ∀ᵐ v ∂(P : Measure (World N)), ∀ (j : ℕ) (c : Bool) (x : Domain 4),
      Window.select c (v.1 j (Chart.Layout.baseSlot N) x) =
        (∑ i : Fin N, sensor v c x (j+i.val,false)) / (N:ℝ) := by
  have hp : Realizes (P : Measure (World N)) b (testsAt h g.start) allRead := ⟨all_meas,hj⟩
  let _ : Nonempty (Domain 4) := ⟨clip 4 0⟩
  rw [ae_all_iff]
  intro j
  rw [ae_all_iff]
  intro c
  have hb := ae_all_iff.mpr fun n => avg_fixed g h hp (denseSeq (Domain 4) n) c j
  filter_upwards [hb] with v hv
  have hc : Continuous (fun x => Window.select c (v.1 j (Chart.Layout.baseSlot N) x)) := by
    cases c
    · exact (v.1 j (Chart.Layout.baseSlot N)).continuous.snd
    · exact (v.1 j (Chart.Layout.baseSlot N)).continuous.fst
  have hd : Continuous (fun x => (∑ i : Fin N, sensor v c x (j+i.val,false)) / (N:ℝ)) :=
    (continuous_finsetSum _ (fun i _ =>
      (sensor_cont c (j+i.val,false)).comp (continuous_const.prodMk continuous_id))).div_const _
  exact congrFun ((denseRange_denseSeq (Domain 4)).equalizer hc hd (funext hv))

end Center
end PeresOne.Lattice
end
end PartCoarseAll
end ArchiveCoarseIdentity

section ArchiveMaximumError
section PartPeakMap

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Energy

variable {l : ℕ} {v : World N} {r : Domain 4} {y₀ : ℂ}

abbrev Aim (N : ℕ) := Fin (N+1) × Bool × Bool
abbrev Target (N : ℕ) := Aim N × Domain 4

def offset (j : ℕ) (s : Aim N) : Tag := (j+s.1.val,s.2.1)

def placeIn (j : ℕ) (y : ℂ) (r : Domain 4) := clip 4 (place j y r.val)

theorem placeIn_cont (j : ℕ) (y : ℂ) : Continuous (placeIn j y) :=
  (clip_cont 4).comp ((place_cont j y).comp continuous_subtype_val)

def value (v : World N) (j : ℕ) (y : ℂ) (s : Aim N) (r : Domain 4) : ℝ :=
  sensor v s.2.2 (placeIn j y r) (offset j s) - sensor v s.2.2 (clip 4 y) (j,false)

theorem value_cont (v : World N) (j : ℕ) (y : ℂ) (s : Aim N) :
    Continuous (value v j y s) :=
  ((sensor_cont s.2.2 (offset j s)).comp
    (continuous_const.prodMk (placeIn_cont j y))).sub continuous_const

def curve (j : ℕ) (y : ℂ) (v : World N) : C(Target N,ℝ) :=
  ⟨fun p => value v j y p.1 p.2,continuous_prod_of_discrete_left.mpr (value_cont v j y)⟩

def peak (v : World N) (j : ℕ) (y : ℂ) := ‖curve j y v‖

theorem peak_meas (j : ℕ) (y : ℂ) : Measurable (fun v : World N => peak v j y) := by
  have hc : Measurable (curve (N := N) j y) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    have hc (x : Domain 4) (q : Tag) : Measurable (fun v : World N => sensor v p.1.2.2 x q) :=
      (show Continuous _ from (sensor_cont p.1.2.2 q).comp
        (continuous_id.prodMk continuous_const)).measurable
    exact (hc _ _).sub (hc _ _)
  exact hc.norm

theorem peak_nn (v : World N) (j : ℕ) (y : ℂ) : 0 ≤ peak v j y := norm_nonneg _

theorem value_le (v : World N) (j : ℕ) (y : ℂ) (s : Aim N) (r : Domain 4) :
    |value v j y s r| ≤ peak v j y :=
  (Real.norm_eq_abs _).symm.trans_le ((curve j y v).norm_coe_le_norm (s,r))

theorem peak_at (v : World N) (j : ℕ) (y : ℂ) :
    ∃ (s : Aim N) (r : Domain 4), peak v j y = |value v j y s r| := by
  let f := curve j y v
  let _ : Nonempty (Domain 4) := ⟨clip 4 0⟩
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.norm.continuousOn
  refine ⟨p.1,p.2,le_antisymm ?_ (value_le _ _ _ _ _)⟩
  change ‖f‖ ≤ |f p|
  rw [←Real.norm_eq_abs,f.norm_le (norm_nonneg _)]
  exact fun q => hp (Set.mem_univ q)

end Energy

end Center
end PeresOne.Lattice
end
end PartPeakMap

section PartPeakControl

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Energy

variable {l : ℕ} {v : World N} {r : Domain 4} {y₀ : ℂ}

def anchor (v : World N) (j : ℕ) (y : ℂ) (c : Bool) :=
  sensor v c (clip 4 y) (j,false)

def weightCost (u : ℝ) := ∑ d, |weights u d|

theorem reach {z y : ℂ} (ht : dist z y ≤ 4*stepSize j) :
    ∃ r : Domain 4, placeIn j y r = clip 4 z := by
  let w := (stepSize j)⁻¹ • (z-y)
  have hj := step_pos j
  have hw : ‖w‖ ≤ ((4:ℕ):ℝ) := by
    rw [show w = _ from rfl, norm_smul,Real.norm_of_nonneg (by positivity),←dist_eq_norm]
    norm_num
    exact (inv_mul_le_iff₀ hj).mpr (ht.trans_eq (by ring))
  refine ⟨⟨w,(Complex.abs_re_le_norm _).trans hw,(Complex.abs_im_le_norm _).trans hw⟩,?_⟩
  apply congrArg (clip 4)
  change y + stepSize j • w = z
  rw [show w = _ from rfl,smul_inv_smul₀ hj.ne',add_sub_cancel]

theorem test_error (v : World N) (c d : Bool) {i : ℕ} (hi : i ≤ N)
    {z y : ℂ} (ht : dist z y ≤ 4*stepSize j) :
    |sensor v c (clip 4 z) (j+i,d) - anchor v j y c| ≤ peak v j y := by
  obtain ⟨r,hr⟩ := reach ht
  rw [←hr]
  exact value_le v j y (⟨i,Nat.lt_succ_iff.mpr hi⟩,d,c) r

theorem weighted (u : ℝ) (a : Bool → ℝ) (b t : ℝ) (h : ∀ d, |a d - b| ≤ t) :
    |(∑ d, weights u d * a d) - b| ≤ weightCost u * t := by
  have hn : ∑ d, weights u d = 1 := by
    simp [weights]
  have he : (∑ d, weights u d * a d) - b = ∑ d, weights u d * (a d - b) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hn,one_mul]
  rw [he,weightCost,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h d) (abs_nonneg _)

theorem obs_error (v : World N) (u : ℝ) (c : Bool) {z y : ℂ}
    (ht : dist z y ≤ 4*stepSize j) :
    |observe allRead u c (clip 4 z) j v - anchor v j y c| ≤ weightCost u * peak v j y :=
  weighted u (fun d => sensor v c (clip 4 z) (j,d)) _ _
    (fun d => test_error v c d (Nat.zero_le N) ht)

def multiplier (u : ℝ) := 1 + 2 * weightCost u

theorem diff_control (v : World N) (u : ℝ) (c : Bool) {z y : ℂ}
    (ht : dist z y ≤ 4*stepSize j) :
    |observe allRead u c (clip 4 z) j v - observe allRead u c (clip 4 y) j v| ≤
      multiplier u * peak v j y := by
  have hs : dist y y ≤ 4*stepSize j := by rw [dist_self]; exact mul_nonneg (by norm_num) (step_pos _).le
  refine (abs_sub_le _ (anchor v j y c) _).trans ?_
  rw [abs_sub_comm (anchor v j y c)]
  unfold multiplier
  linarith only [obs_error v u c ht,obs_error v u c hs,peak_nn v j y]

end Energy

end Center
end PeresOne.Lattice
end
end PartPeakControl

section PartPeakAverage

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J R Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Energy

variable {l : ℕ} {v : World N} {r : Domain 4} {y₀ : ℂ}

theorem mean_bound (hN : 0 < N) (f : Fin N → ℝ) (b t : ℝ)
    (h : ∀ i, |f i - b| ≤ t) : |(∑ i, f i) / (N:ℝ) - b| ≤ t := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [div_sub' hn.ne',abs_div,abs_of_pos hn,div_le_iff₀ hn]
  have he : (∑ i : Fin N, b) = (N:ℝ) * b := by simp
  rw [←he,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => h i)).trans_eq (by simp [mul_comm]))

theorem avg_control (g : Geometry 4 b N 1) (h : Kernel φ B) (hj : Full b h g.start P) (u : ℝ) :
    ∀ᵐ v ∂(P : Measure (World N)), ∀ (j : ℕ) (c : Bool) (z y : ℂ), dist z y ≤ 4*stepSize j →
      |Window.select c (coarse v.1 j z) - observe allRead u c (clip 4 y) j v| ≤
        multiplier u * peak v j y := by
  filter_upwards [avg_world g h hj] with v hv
  intro j c z y ht
  have h₁ : |Window.select c (coarse v.1 j z) - anchor v j y c| ≤ peak v j y := by
    rw [coarse,hv]
    exact mean_bound g.start _ _ _ (fun i => test_error v c false (Nat.le_of_lt i.isLt) ht)
  have hs : dist y y ≤ 4*stepSize j := by rw [dist_self]; exact mul_nonneg (by norm_num) (step_pos _).le
  refine (abs_sub_le _ (anchor v j y c) _).trans ?_
  rw [abs_sub_comm (anchor v j y c)]
  have hw : 0 ≤ weightCost u := sum_nonneg fun _ _ => abs_nonneg _
  unfold multiplier
  linarith only [h₁,obs_error v u c hs,mul_nonneg hw (peak_nn v j y)]

end Energy

end Center
end PeresOne.Lattice
end
end PartPeakAverage
end ArchiveMaximumError
