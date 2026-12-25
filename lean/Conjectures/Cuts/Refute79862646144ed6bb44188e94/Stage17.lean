import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage16
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage15

section ArchiveDiskReduction
section PartSoftFormula
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

namespace Soft
open Splines
variable {k k' : Splines.Label}

variable {hw : Wide A.N m} {W : Extra E m} {i : ℕ}

open scoped Topology

variable {R : Pre E} {hL : 0 ≤ L} {hc : Compatible W} {T : Response E m}

set_option maxRecDepth 3500 in
theorem Compatible.rep (hc : Compatible W) (hw : Wide A.N m) :
    ∃ p : E.Ω → ℝ, Measurable p ∧
      slopeLimit (attach E).ν (filtration hw W) (attach E).sample.q =ᵐ[(attach E).ν]
        p ∘ Prod.fst := by
  have he := hc.erase hw
  obtain ⟨p,hp,ht⟩ := Measurable.exists_eq_measurable_comp (f := @Prod.fst E.Ω (ℕ → Label))
    he.stronglyMeasurable_mk.measurable
  exact ⟨p,hp,he.ae_eq_mk.trans (EventuallyEq.of_eq ht)⟩

set_option maxRecDepth 3500 in
def Compatible.target (hc : Compatible W) (hw : Wide A.N m) := (hc.rep hw).choose

set_option maxRecDepth 3500 in
theorem Compatible.target_eq (hc : Compatible W) (hw : Wide A.N m) :
    slopeLimit (attach E).ν (filtration hw W) (attach E).sample.q =ᵐ[(attach E).ν]
      hc.target hw ∘ Prod.fst :=
  (hc.rep hw).choose_spec.2

set_option maxRecDepth 3500 in
theorem Compatible.target_unit (hc : Compatible W) (hw : Wide A.N m) :
    Projection.UnitVar E.ν (hc.target hw) := by
  have he : ∀ᵐ v ∂E.ν, |hc.target hw v| ≤ 1 := by
    have hu : Measurable (hc.target hw) := (hc.rep hw).choose_spec.1
    rw [←(forget E).map_eq]
    apply (ae_map_iff (forget E).measurable.aemeasurable
      (measurableSet_le (continuous_abs.measurable.comp hu) measurable_const)).2
    filter_upwards [end_bound hw W,hc.target_eq hw] with w hb ht
    exact (congrArg (fun x : ℝ => |x|) ht).symm.trans_le hb
  exact ⟨Integrable.of_bound (hc.rep hw).choose_spec.1.aestronglyMeasurable 1
    (he.mono fun _ h => (Real.norm_eq_abs _).trans_le h),he⟩

set_option maxRecDepth 3500 in
def Response.combo (T : Response E m) (d : E.Ω → ℝ) (j : ℕ) (k : Label) (v : E.Ω) :=
  T.r true j k v + d v * T.r false j k v

set_option maxRecDepth 3500 in
def Response.formula (T : Response E m) (p d : E.Ω → ℝ) (j : ℕ) (k : Label) (v : E.Ω) :=
  Rotation.test 1 (weight j k (mark E v)) (p v) (d v)
    (localField E m true j k v) (localField E m false j k v) (T.combo d j k v)

set_option maxRecDepth 3500 in
def Laws.Fits (U : Laws R hw W) (hc : Compatible W) (T : Response E m) (j : ℕ) : Prop :=
  ∀ (hj : start m ≤ j) (k : Label) (hk : k ∈ labelsAt j),
    (U.main j hj k hk).value =ᵐ[E.ν] T.formula (hc.target hw) (hc.angle hw j k) j k

set_option maxRecDepth 3500 in
theorem converge_one (hL : 0 ≤ L) (U : Laws R hw W) (hj : start m ≤ j)
    (hk : k ∈ labelsAt j) (Y : E.Ω → ℝ) (hY : Measurable[(scheme hw W).ext j k] Y)
    (hb : ∀ v, |Y v| ≤ 1) :
    Tendsto (fun n => ∫ w : Augmented E.Ω, Y w.1 * weight j k (mark E w.1) *
        quantity E n w.1 ∂liftedLaws R n) atTop
      (𝓝 (∫ w : Augmented E.Ω, Y w.1 * (U.main j hj k hk).value w.1 ∂(attach E).ν)) := by
  have hy : Measurable Y := hY.mono (((scheme hw W).ext_le j k).trans (scheme hw W).base_le) le_rfl
  have hv := hy.aestronglyMeasurable.fun_mul (U.main j hj k hk).integrable.aestronglyMeasurable
  rw [forget_integral E hv]
  refine ((U.main j hj k hk).limit Y hY ⟨1,hb⟩).congr' (Eventually.of_forall fun n => ?_)
  have hf : AEStronglyMeasurable (fun v => weight j k (mark E v) * (Y v * quantity E n v))
      (R.seq n) := by
    exact ((weight_contDiff j k).continuous.measurable.comp (mark_meas E)).aestronglyMeasurable.fun_mul
      (hy.aestronglyMeasurable.fun_mul ((R.moment hL n).1.aestronglyMeasurable))
  have hf' := Splines.measurePreserving_fst (R.seq n) (mark_meas E)
  have he := integral_map hf'.measurable.aemeasurable
    (f := fun v => weight j k (mark E v) * (Y v * quantity E n v))
    (by rw [hf'.map_eq]; exact hf)
  rw [hf'.map_eq] at he
  refine he.trans (integral_congr_ae (Eventually.of_forall fun v => ?_))
  dsimp
  ring

end Soft

end Setup
end Smooth
end Peres.Direct
end
end PartSoftFormula

section PartSoftLift
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

namespace Soft
open Splines
variable {k k' : Splines.Label}

variable {hw : Wide A.N m} {W : Extra E m} {i : ℕ}

open scoped Topology

variable {R : Pre E} {hL : 0 ≤ L} {hc : Compatible W} {T : Response E m}

variable {U : Laws R hw W}

set_option maxRecDepth 3500 in
theorem Laws.Fits.test (hf : U.Fits hc T j) (hL : 0 ≤ L) (hj : start m ≤ j)
    (hk : k ∈ labelsAt j) (Y : Augmented E.Ω → ℝ)
    (hm : StronglyMeasurable[((scheme hw W).ext j k).comap Prod.fst] Y)
    (hb : ∀ w, |Y w| ≤ 1) :
    Tendsto (fun n => ∫ w : Augmented E.Ω, Y w * weight j k (mark E w.1) *
        quantity E n w.1 ∂liftedLaws R n) atTop
      (𝓝 (∫ w : Augmented E.Ω, Rotation.test (Y w) (weight j k (mark E w.1))
        (slopeLimit (attach E).ν (filtration hw W) (attach E).sample.q w)
        (hc.angle hw j k w.1) (localField E m true j k w.1) (localField E m false j k w.1)
        (T.combo (hc.angle hw j k) j k w.1) ∂(attach E).ν)) := by
  obtain ⟨f,hfm,rfl⟩ := Measurable.exists_eq_measurable_comp
    (mY := (scheme hw W).ext j k) hm.measurable
  have hb' (v : E.Ω) : |f v| ≤ 1 := hb (v,fun _ => (0,0))
  have hl := converge_one hL U hj hk f hfm hb'
  convert! hl using 2
  apply integral_congr_ae
  filter_upwards [(forget E).quasiMeasurePreserving.ae (hf hj k hk),hc.target_eq hw] with w he hp
  erw [he,hp]
  simp [Response.formula,Rotation.test]
  rfl

set_option maxRecDepth 3500 in
theorem Laws.Fits.all_tests (hf : U.Fits hc T j) (hL : 0 ≤ L) (hj : start m ≤ j) :
    Projection.GoodTests (U.view hL T hc j hj)
      (fun k => ((scheme hw W).ext (level m j) k).comap Prod.fst) := by
  intro k hk Y hm hb
  change k ∈ labelsAt (level m j) at hk
  change StronglyMeasurable[((scheme hw W).ext (level m j) k).comap Prod.fst] Y at hm
  rw [level_eq hj] at hm hk
  have ht := hf.test hL hj hk Y hm hb
  have hw' : (T.correction hc hw).labels.w j k =
      (fun w : Augmented E.Ω => weight j k (mark E w.1)) := by
    change (fun w : Augmented E.Ω => weight (level m j) k (mark E w.1)) = _
    rw [level_eq hj]
  unfold HistoryExpansion.R
  erw [hw',T.angle_eq hc hw j k]
  exact ht

set_option maxRecDepth 3500 in
theorem Laws.Fits.weak (hf : U.Fits hc T j) (hL : 0 ≤ L) (hj : start m ≤ j) :
    (U.step hL j).Weak ((T.correction hc hw).cost j) := by
  let V := U.view hL T hc j hj
  apply V.weak
  · intro k _
    exact ((forget E).integrable_comp_of_integrable (T.square j k)).integrableOn
  · intro φ hm hb
    exact U.limit_test hL j hm hb
  · exact Projection.lift_tests V (H := fun k =>
      ((scheme hw W).ext (level m j) k).comap Prod.fst)
      (fun k => (sections hw W j).exterior_le k) (hc.raw hw j) (hf.all_tests hL hj)

end Soft

end Setup
end Smooth
end Peres.Direct
end
end PartSoftLift

section PartSoftGoal
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open Transverse Center.Motion Travel
namespace Setup
variable {A : Setup} {L : ℝ} {D : A.Mark L} {E : Extension D} {m j : ℕ}

namespace Soft
open Splines
variable {k k' : Splines.Label}

variable {hw : Wide A.N m} {W : Extra E m} {i : ℕ}

open scoped Topology

variable {R : Pre E} {hL : 0 ≤ L} {hc : Compatible W} {T : Response E m}

variable {U : Laws R hw W}

set_option maxRecDepth 3500 in
structure Tables (E : Extension D) (m : ℕ) where
  wide : Wide A.N m
  pre : Pre E
  extra : Extra E m
  compatible : Compatible extra
  law : Laws pre wide extra
  response : Response E m
  formula : ∀ᶠ j in atTop, law.Fits compatible response j
  B : ℝ
  pos : 0 < B
  energy : ∀ᶠ J in atTop, Transverse.block response.total J ≤ B

set_option maxRecDepth 3500 in
def Tables.dynamics (V : Tables E m) (hL : 0 ≤ L) : Dynamics (attach E) m where
  trace := route E
  filtration := filtration V.wide V.extra
  visible := aperture_visible _ _ _
  seen := visible _ _
  signed := V.law.signed hL
  corr := V.response.correction V.compatible V.wide
  B := V.B
  budget := V.pos
  energy := by
    refine ((Transverse.eventually_block_mono (f :=
      (V.response.correction V.compatible V.wide).fieldEnergy) (g := V.response.total)
      ?_).and V.energy).mono fun _ h => h.1.trans h.2
    filter_upwards [eventually_ge_atTop (start m)] with j hj
    exact (V.response.energy V.compatible V.wide hj).le
  rotation := by
    filter_upwards [V.formula,eventually_ge_atTop (start m)] with j hf hj
    exact hf.weak hL hj

end Soft

set_option maxRecDepth 3500 in
def DiskGoal (A : Setup) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∀ D : A.Mark L, 0 < A.mass D →
    ∃ᶠ m in atTop, ∃ E : Extension D, Nonempty (Soft.Tables E m)

set_option maxRecDepth 3500 in
theorem rotation_of_disks (A : Setup) (h : A.DiskGoal) : A.RotationGoal := by
  intro L hL D hp
  refine (h L hL D hp).mono ?_
  rintro m ⟨E,⟨V⟩⟩
  exact ⟨Soft.attach E,⟨V.dynamics hL⟩⟩

end Setup

set_option maxRecDepth 3500 in
theorem refute_of_disks (h : fixed.DiskGoal) : ¬ Peres.Problem :=
  refute_of_dynamics (fixed.rotation_of_disks h)

end Smooth
end Peres.Direct
end
end PartSoftGoal
end ArchiveDiskReduction

section ArchiveEnlargedLaw
section PartLiftRows
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

def record (W : Ω → World N) (z : Raw Ω) : Raw (World N) := ((W z.1.1,z.1.2),z.2)

theorem record_meas (hw : Measurable W) : Measurable (record W) :=
  ((hw.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd

abbrev mesh (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → World N) (L : ℝ) (n : ℕ) :=
  (Frame.Grid.paths n).marked μ (GridMark.site n) (values (H N) n ∘ W)
    (values (G N) n ∘ W) (L+2)

theorem dominated (μ : Measure Ω) [IsProbabilityMeasure μ] (hw : Measurable W) (L : ℝ) (n : ℕ) :
    (mesh μ W L n : Measure (Raw Ω)).map Prod.fst ≤ μ.prod apertureLaw :=
  (Frame.Grid.paths n).marked_dominated μ (GridMark.site n)
    ((observable_H _ _).comp hw) ((observable_G _ _).comp hw) _

theorem project (hW : MeasurePreserving W μ (π A.P)) (L : ℝ) (n : ℕ) :
    (mesh μ W L n : Measure (Raw Ω)).map (record W) =
      (GridMark.sequence (π A.P) (H A.N) (G A.N) L n : Measure (Raw (World A.N))) := by
  let f := Prod.map W (@id ℝ)
  let P := Frame.Grid.paths n
  let x := values (H A.N) n
  let y := values (G A.N) n
  let s := P.inBand x y (L+2)
  let g (v : World A.N × ℝ) := (v,P.criticalMark (GridMark.site n) x y v)
  let b (z : Ω × ℝ) := (z,P.criticalMark (GridMark.site n) (x ∘ W) (y ∘ W) z)
  have hx : Measurable x := observable_H _ _
  have hy : Measurable y := observable_G _ _
  have hf : Measurable f := hW.measurable.prodMap measurable_id
  have hs : MeasurableSet s := P.measurableSet_inBand hx hy _
  have hg : Measurable g := measurable_id.prodMk (P.measurable_criticalMark _ hx hy)
  have hb : Measurable b := measurable_id.prodMk (P.measurable_criticalMark _
    (hx.comp hW.measurable) (hy.comp hW.measurable))
  have he : (μ.prod apertureLaw).map f = (π A.P).prod apertureLaw := by
    unfold f
    rw [←Measure.map_prod_map μ apertureLaw hW.measurable measurable_id,
      hW.map_eq,Measure.map_id]
  change (((μ.prod apertureLaw).restrict (f ⁻¹' s)).map b).map (record W) =
    (((π A.P).prod apertureLaw).restrict s).map g
  rw [←he,Measure.restrict_map hf hs,Measure.map_map hg hf,Measure.map_map (record_meas
    (A := A) hW.measurable) hb]
  rfl

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartLiftRows

section PartLiftLimit
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]

def refineMark (D : A.Mark L) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) : A.Mark L where
  law := D.law
  φ := D.φ ∘ ψ
  mono := D.mono.comp hψ
  weak := D.weak.comp hψ.tendsto_atTop
  marginal := D.marginal
  tilt := D.tilt
  tests f hf := (D.tests f hf).comp hψ.tendsto_atTop

structure Coupling (D : A.Mark L) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → World A.N) where
  original : MeasurePreserving W μ (π A.P)
  law : FiniteMeasure (Raw Ω)
  weak : Tendsto (mesh μ W L ∘ D.φ) atTop (𝓝 law)
  projected : (law : Measure (Raw Ω)).map (record W) = (D.law : Measure (Raw (World A.N)))

set_option synthInstance.maxSize 1024 in
theorem exists_coupling (D : A.Mark L) (hW : MeasurePreserving W μ (π A.P))
    (hw : Continuous W) :
    ∃ ψ : ℕ → ℕ, ∃ hψ : StrictMono ψ, Nonempty (Coupling (refineMark D ψ hψ) μ W) := by
  let ν := mesh μ W L ∘ D.φ
  have hd (n) : (ν n : Measure (Raw Ω)).map Prod.fst ≤ μ.prod apertureLaw :=
    dominated μ (A := A) hW.measurable L _
  obtain ⟨ξ,ψ,hψ,hξ⟩ := MarkedLaw.weak_subsequence hd
  refine ⟨ψ,hψ,⟨⟨hW,ξ,hξ,?_⟩⟩⟩
  have hr : Continuous (record W) := by unfold record; fun_prop
  have hl := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hξ hr
  have he (n) : (ν n).map (record W) =
      GridMark.sequence (π A.P) (H A.N) (G A.N) L (D.φ n) := by
    apply Subtype.ext
    exact project hW L _
  simp only [Function.comp_apply,he] at hl
  have eq : ξ.map (record W) = D.law :=
    tendsto_nhds_unique hl (D.weak.comp hψ.tendsto_atTop)
  exact congrArg (fun u : FiniteMeasure (Raw (World A.N)) => (u : Measure (Raw (World A.N)))) eq

namespace Coupling

variable (R : Coupling D μ W)

include R in
omit [PolishSpace Ω] in
theorem dominates (n : ℕ) :
    (mesh μ W L (D.φ n) : Measure (Raw Ω)).map Prod.fst ≤ μ.prod apertureLaw :=
  dominated μ (A := A) R.original.measurable L _

theorem marginal : (R.law : Measure (Raw Ω)).map Prod.fst ≤ μ.prod apertureLaw :=
  MarkedLaw.dominated_limit R.dominates R.weak

def ext : Extension D where
  Ω := Raw Ω
  meas := inferInstance
  ν := R.law
  finite := inferInstance
  raw := record W
  measurable := record_meas (A := A) R.original.measurable
  projected := R.projected

def pre : Soft.Pre R.ext where
  seq n := (mesh μ W L (D.φ n) : Measure (Raw Ω))
  finite n := inferInstanceAs (IsFiniteMeasure (mesh μ W L (D.φ n) : Measure (Raw Ω)))
  proj n := project R.original L (D.φ n)

end Coupling

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartLiftLimit

section PartLiftClose
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]

open Center.Motion Travel
namespace Coupling

variable (R : Coupling D μ W)

omit [PolishSpace Ω] in
set_option maxRecDepth 3500 in
set_option maxHeartbeats 650000 in
theorem refute (hL : 0 ≤ L) (hp : 0 < A.mass D)
    (ht : ∃ᶠ m in atTop, Nonempty (Soft.Tables R.ext m)) :
    ¬ Peres.Problem := by
  intro hev
  obtain ⟨m,⟨V⟩,hc⟩ := (ht.and_eventually
    (cheap 40 A.N A.M A.u (A.tolerance_pos D hp))).exists
  obtain ⟨F⟩ := A.frames hev hL D (Soft.attach R.ext)
  exact (A.no_resolution D hp (Soft.attach R.ext) F (Motion.pad m)).false
    ((V.dynamics hL).resolution hc)

end Coupling

set_option maxRecDepth 3500 in
set_option maxHeartbeats 650000 in
theorem refute_from_extensions (hW : MeasurePreserving W μ (π A.P)) (hw : Continuous W)
    (ht : ∀ L, 0 ≤ L → ∀ D : A.Mark L, 0 < A.mass D → ∀ R : Coupling D μ W,
      ∃ᶠ m in atTop, Nonempty (Soft.Tables R.ext m)) :
    ¬ Peres.Problem := by
  intro hev
  obtain ⟨L,hL,D,hp⟩ := A.positive_limit hev
  obtain ⟨ψ,hψ,⟨R⟩⟩ := exists_coupling D hW hw
  exact R.refute hL hp (ht L hL (refineMark D ψ hψ) hp R) hev

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartLiftClose
end ArchiveEnlargedLaw

section ArchiveRotationPass
section PartSpatialSignal
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne.Lattice.Mirror
open scoped NNReal Topology
namespace Peres.Direct.Smooth.Setup.Lift
open GridMark

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Raw Ω → ℝ} {Y d : Ω × ℝ → ℝ} {w : ℂ → ℝ}

abbrev spatial (Ω : Type) [MeasurableSpace Ω] := (Rotation.spatialInfo Ω Site).val

def base (Y : Ω × ℝ → ℝ) (z : Raw Ω) := Y z.1

def spatialWeight (w : ℂ → ℝ) (z : Raw Ω) := w z.2.1.val

theorem base_known (hy : Measurable Y) : Measurable[spatial Ω] (base Y) :=
  (hy.comp (show Measurable (@Prod.fst (Ω × ℝ) Site) from measurable_fst)).comp
    (Measurable.of_comap_le (f := fun z : Raw Ω => (z.1,z.2.1)) le_rfl)

theorem weight_known (hw : Continuous w) : Measurable[spatial Ω] (spatialWeight w) :=
  ((hw.measurable.comp measurable_subtype_coe).comp
    (show Measurable (@Prod.snd (Ω × ℝ) Site) from measurable_snd)).comp
      (Measurable.of_comap_le (f := fun z : Raw Ω => (z.1,z.2.1)) le_rfl)

theorem weight_bound (hw : Continuous w) : ∃ K : ℝ, ∀ z : Site, |w z.val| ≤ K := by
  let c : C(Site,ℝ) := ⟨fun z => w z.val,hw.comp continuous_subtype_val⟩
  exact ⟨‖c‖,fun z => (Real.norm_eq_abs _).symm.trans_le (c.norm_coe_le_norm z)⟩

structure Signal (μ : Measure Ω) (f : Raw Ω → ℝ) : Prop where
  regular : Rotation.Admissible (μ.prod apertureLaw) f
  known : Measurable[spatial Ω] f

namespace Signal

theorem add (hf : Signal μ f) (hg : Signal μ g) :
    Signal μ (fun z => f z + g z) := ⟨hf.regular.add hg.regular,hf.known.add hg.known⟩

theorem multiply (hf : Signal μ f) (hg : Measurable[spatial Ω] g)
    (hc : ∀ x, Continuous (fun k => g (x,k)))
    {M : ℝ} (hb : ∀ z, |g z| ≤ M) :
    Signal μ (fun z => g z * f z) := by
  have hm := hg.mono (Rotation.spatialInfo Ω Site).property le_rfl
  refine ⟨⟨fun k => (hm.comp (measurable_id.prodMk measurable_const)).mul
    (hf.regular.measurable _),fun x => (hc x).mul (hf.regular.continuous x),?_⟩,
    hg.mul hf.known⟩
  obtain ⟨b,hi,he⟩ := hf.regular.envelope
  refine ⟨fun x => M * |b x|, hi.abs.const_mul _,?_⟩
  filter_upwards [he] with x hx k
  rw [abs_mul]
  exact mul_le_mul (hb _) ((hx k).trans (le_abs_self _)) (abs_nonneg _)
    ((abs_nonneg _).trans (hb (x,k)))

theorem test (hf : Signal μ f) (hy : Measurable Y) {M : ℝ} (hb : ∀ z, |Y z| ≤ M) :
    Signal μ (fun z => Y z.1 * f z) :=
  hf.multiply (base_known hy) (fun v => continuous_const (y := Y v)) (fun z => hb z.1)

theorem weight (hf : Signal μ f) (hw : Continuous w) :
    Signal μ (fun z => w z.2.1.val * f z) := by
  obtain ⟨K,hK⟩ := weight_bound hw
  exact hf.multiply (weight_known hw)
    (fun _ => hw.comp (continuous_subtype_val.comp continuous_fst)) (fun z => hK z.2.1)

theorem neg (hf : Signal μ f) : Signal μ (fun z => -f z) := by
  simpa only [neg_one_mul] using hf.test (Y := fun _ => -1) measurable_const
    (M := 1) (fun _ => by norm_num)

end Signal
end Peres.Direct.Smooth.Setup.Lift
end
end PartSpatialSignal

section PartSignalAffine
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne.Lattice.Mirror
open scoped NNReal Topology
namespace Peres.Direct.Smooth.Setup.Lift
open GridMark

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Raw Ω → ℝ} {Y d : Ω × ℝ → ℝ} {w : ℂ → ℝ}

variable {R : Raw Ω → ℝ} {M : ℝ}

namespace Signal

theorem sub (hf : Signal μ f) (hg : Signal μ g) : Signal μ (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem over (hR : Signal μ R) (hd : Measurable d) :
    Signal μ (fun z => R z / (1+d z.1 ^ 2)) := by
  have he : Signal μ (fun z => (1+d z.1^2)⁻¹ * R z) :=
    hR.test (Y := fun x => (1+d x^2)⁻¹) (by fun_prop) (M := 1) (by
      intro x
      rw [abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
  simpa only [division_def,mul_comm] using he

theorem intercept (hg : Signal μ g) (hR : Signal μ R) (hw : Continuous w)
    (hy : Measurable Y) (hb : ∀ z, |Y z| ≤ M) (hd : Measurable d) (hu : ∀ z, |d z| ≤ 1) :
    Signal μ (fun z => Rotation.intercept (Y z.1) (w z.2.1.val) (d z.1) (g z) (R z)) := by
  have he := ((hg.weight hw).sub ((hR.over hd).test hd hu)).test hy hb
  convert he using 1
  funext z
  exact congrArg (fun t => Y z.1 * (w z.2.1.val * g z - t)) (div_mul_eq_mul_div _ _ _ |>.trans
    (mul_div_assoc _ _ _))

theorem coefficient (hf : Signal μ f) (hR : Signal μ R) (hw : Continuous w)
    (hy : Measurable Y) (hb : ∀ z, |Y z| ≤ M) (hd : Measurable d) :
    Signal μ (fun z => Rotation.coefficient (Y z.1) (w z.2.1.val) (d z.1) (f z) (R z)) :=
  ((hR.over hd).sub (hf.weight hw)).test hy hb

end Signal

def formula (w : ℂ → ℝ) (p : Raw Ω → ℝ) (d : Ω × ℝ → ℝ) (f g R : Raw Ω → ℝ) (z : Raw Ω) :=
  Rotation.test 1 (w z.2.1.val) (p z) (d z.1) (f z) (g z) (R z)

theorem formula_int {ξ : Measure (Raw Ω)} (hdom : ξ.map Prod.fst ≤ μ.prod apertureLaw)
    (hf : Signal μ f) (hg : Signal μ g) (hR : Signal μ R) (hw : Continuous w)
    (hd : Measurable d) (hu : ∀ z, |d z| ≤ 1)
    {p : Raw Ω → ℝ} (hp : Projection.UnitVar ξ p) :
    Integrable (formula w p d f g R) ξ := by
  have hb : ∀ _ : Ω × ℝ, |(1 : ℝ)| ≤ 1 := fun _ => by norm_num
  have i₀ := (hg.intercept hR hw measurable_const hb hd hu).regular.integrable hdom
  have i₁ := (hf.coefficient hR hw measurable_const hb hd).regular.integrable hdom
  unfold formula
  simp only [Rotation.test_affine]
  exact i₀.add (i₁.mul_bdd hp.int.aestronglyMeasurable
    (hp.bound.mono fun _ h => (Real.norm_eq_abs _).trans_le h))

end Peres.Direct.Smooth.Setup.Lift
end
end PartSignalAffine

section PartMeshTestData
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

variable {U : J → Ω → ℝ} {Y d : Ω × ℝ → ℝ} {w : ℂ → ℝ}
    {f g R : Raw Ω → ℝ} {u : ℝ≥0}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
abbrev Entry (Ω : Type) (n : ℕ) := Bool × Nodes n → Ω → ℝ

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
def observeChoice (W : Ω → World N) (d : Ω × ℝ → ℝ) (n : ℕ)
    (a r : Entry Ω n) : Rotation.Sample (Raw Ω) :=
  Active.sample Site (Frame.Grid.paths n) (pullGrid W n) a r d

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
def tested (W : Ω → World N) (n : ℕ) (z : Raw Ω) :=
  (Frame.Grid.paths n).markedTransverse (values (H N) n ∘ W) (values (G N) n ∘ W) z

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
def error (W : Ω → World N) (w : ℂ → ℝ) (d : Ω × ℝ → ℝ) (f g R : Raw Ω → ℝ)
    (n : ℕ) (a r : Entry Ω n) :=
  (observeChoice W d n a r).error (spatialWeight w) f g R

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
def Paired (μ : Measure Ω) (W : Ω → World N) (U : J → Ω → ℝ)
    (n : ℕ) (a r : Entry Ω n) :=
  ∃ (I : Type) (Z : I → Ω → ℝ) (C : Nodes n → Nodes n → ℝ),
    Pairings μ Z U (pullGrid W n) a r C

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
structure Approx (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → World N)
    (U : J → Ω → ℝ) (L : ℝ) (w : ℂ → ℝ) (d : Ω × ℝ → ℝ) (f g R : Raw Ω → ℝ) where
  a : ∀ n : ℕ, Entry Ω n
  r : ∀ n : ℕ, Entry Ω n
  pair : ∀ᶠ n in atTop, Paired μ W U n (a n) (r n)
  finite : ∀ᶠ n in atTop, Integrable (error W w d f g R n (a n) (r n)) (mesh μ W L n)
  small : Tendsto (fun n => ∫ z, error W w d f g R n (a n) (r n) z
    ∂(mesh μ W L n : Measure (Raw Ω))) atTop (𝓝 0)

omit [IsProbabilityMeasure μ] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
theorem Paired.le {a r : Entry Ω n} (hp : Paired μ W U n a r) :
    info U ≤ (inferInstance : MeasurableSpace (Ω × ℝ)) := by
  obtain ⟨_,_,_,h⟩ := hp
  exact h.info_le

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
theorem Paired.stationary {a r : Entry Ω n} (hp : Paired μ W U n a r)
    (hW : MeasurePreserving W μ (π A.P)) (hn : A.N ≤ n) (hL : 0 ≤ L)
    (hy : Measurable[info U] Y) (hd : Measurable[info U] d)
    (hY : ∀ z, |Y z| ≤ (u:ℝ)) :
    let V := (observeChoice W d n a r).drift (base Y) Rotation.readTilt (base d)
    Integrable V (mesh μ W L n) ∧ (∫ z, V z ∂(mesh μ W L n : Measure (Raw Ω))) = 0 := by
  obtain ⟨_,_,_,h⟩ := hp
  exact Active.stationary_marked h (Frame.Grid.paths n) (GridMark.site n)
    (show 0 ≤ L+2 by linarith) (pull_good hW hn) hy hd hY

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
theorem Paired.identity {a r : Entry Ω n} (hp : Paired μ W U n a r)
    (d : Ω × ℝ → ℝ) (L : ℝ) :
    ∀ᵐ z ∂(mesh μ W L n : Measure (Raw Ω)),
      tested W n z = (observeChoice W d n a r).g z -
        Rotation.readTilt z * (observeChoice W d n a r).h z := by
  obtain ⟨_,_,_,h⟩ := hp
  exact Active.transverse h (Frame.Grid.paths n) (GridMark.site n) (L+2) d

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartMeshTestData

section PartMeshTestTail
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

variable {U : J → Ω → ℝ} {Y d : Ω × ℝ → ℝ} {w : ℂ → ℝ}
    {f g R : Raw Ω → ℝ} {u : ℝ≥0}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
theorem tested_int (hW : Measurable W) (hL : 0 ≤ L)
    (hy : Measurable Y) (hY : ∀ z, |Y z| ≤ (u:ℝ)) (hw : Continuous w)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) :
    Integrable (fun z => base Y z * spatialWeight w z * tested W n z)
      (mesh μ W L n : Measure (Raw Ω)) := by
  obtain ⟨C,hC⟩ := weight_bound hw
  have hm : Measurable (fun z : Raw Ω => base Y z * spatialWeight w z) :=
    ((base_known hy).mul (weight_known hw)).mono (Rotation.spatialInfo _ _).property le_rfl
  have ht : Integrable (tested W n) (mesh μ W L n : Measure (Raw Ω)) :=
    ((Frame.Grid.paths n).marked_first_moment μ (GridMark.site n)
      ((observable_H _ _).comp hW) ((observable_G _ _).comp hW) (by linarith)).1
  apply ht.bdd_mul hm.aestronglyMeasurable (c := (u:ℝ)*C)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (hY z.1) (hC z.2.1) (abs_nonneg _) u.2

omit [MeasurableSpace Ω] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
theorem tilt_small (z : Raw Ω) : |Rotation.readTilt z| ≤ 1 := abs_le.mpr z.2.2.property

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
theorem Approx.info (T : Approx μ W U L w d f g R) :
    Mirror.info U ≤ (inferInstance : MeasurableSpace (Ω × ℝ)) := by
  obtain ⟨_,he⟩ := T.pair.exists
  exact he.le

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
theorem Approx.tail (T : Approx μ W U L w d f g R)
    (D : A.Mark L) (hW : MeasurePreserving W μ (π A.P)) (hL : 0 ≤ L)
    (hy : Measurable[Mirror.info U] Y) (hd : Measurable[Mirror.info U] d)
    (hY : ∀ z, |Y z| ≤ (u:ℝ)) (hd' : ∀ z, |d z| ≤ 1) (hw : Continuous w) :
    ∃ k : ℕ, Nonempty (Rotation.Approximation
      (fun n => (mesh μ W L (D.φ (n+k)) : Measure (Raw Ω)))
      (base Y) (spatialWeight w) Rotation.readTilt (base d) f g R
      (fun n => tested W (D.φ (n+k)))) := by
  have hl := D.mono.tendsto_atTop.eventually
    ((eventually_ge_atTop A.N).and (T.pair.and T.finite))
  obtain ⟨k,hk⟩ := eventually_atTop.mp hl
  have he (n : ℕ) := hk (n+k) (Nat.le_add_left _ _)
  have ss (n : ℕ) := (he n).2.1.stationary hW (he n).1 hL hy hd hY
  refine ⟨k,⟨{
    sample := fun n => observeChoice W d (D.φ (n+k)) (T.a _) (T.r _)
    C := u
    bounds := fun n => Eventually.of_forall fun z => ⟨hY z.1,tilt_small z,hd' z.1⟩
    transverse := fun n => (he n).2.1.identity d L
    integrable := fun n => tested_int (A := A) hW.measurable hL (hy.mono T.info le_rfl) hY hw μ _
    drift_integrable := fun n => (ss n).1
    stationary := fun n => (ss n).2
    error_integrable := fun n => (he n).2.2
    error_zero := T.small.comp (D.mono.tendsto_atTop.comp (tendsto_add_atTop_nat k)) }⟩⟩

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartMeshTestTail

section PartMeshTestLimit
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

variable {U : J → Ω → ℝ} {Y d : Ω × ℝ → ℝ} {w : ℂ → ℝ}
    {f g R : Raw Ω → ℝ} {u : ℝ≥0}

variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
    {ξ : Coupling D μ W}

variable {p : Raw Ω → ℝ}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
def projected (ξ : Coupling D μ W) :=
  (ξ.law : Measure (Raw Ω))[Rotation.readTilt | spatial Ω]

omit [PolishSpace Ω] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
theorem projected_unit (ξ : Coupling D μ W) : Projection.UnitVar (ξ.law : Measure (Raw Ω))
    (projected ξ) := by
  have hm : Measurable (Rotation.readTilt (X := Ω) (T := Site)) :=
    measurable_subtype_coe.comp measurable_snd.snd
  have hu : Projection.UnitVar (ξ.law : Measure (Raw Ω)) Rotation.readTilt :=
    ⟨Integrable.of_bound hm.aestronglyMeasurable 1
      (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (tilt_small z)),
      Eventually.of_forall tilt_small⟩
  exact hu.project (Rotation.spatialInfo _ _).property

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
theorem Approx.limit (T : Approx μ W U L w d f g R)
    (ξ : Coupling D μ W) (hL : 0 ≤ L)
    (hy : Measurable[Mirror.info U] Y) (hd : Measurable[Mirror.info U] d)
    (hY : ∀ z, |Y z| ≤ (u:ℝ)) (hd' : ∀ z, |d z| ≤ 1) (hw : Continuous w)
    (hf : Signal μ f) (hg : Signal μ g) (hR : Signal μ R)
    (hp : p =ᵐ[(ξ.law : Measure (Raw Ω))] projected ξ) :
    Tendsto (fun n => ∫ z, w z.2.1.val * (Y z.1 * tested W (D.φ n) z)
      ∂(mesh μ W L (D.φ n) : Measure (Raw Ω))) atTop
      (𝓝 (∫ z, Y z.1 * formula w p d f g R z ∂(ξ.law : Measure (Raw Ω)))) := by
  obtain ⟨k,⟨B⟩⟩ := T.tail D ξ.original hL hy hd hY hd' hw
  have hm := hy.mono T.info le_rfl
  have hn := hd.mono T.info le_rfl
  have ha := hg.intercept hR hw hm hY hn hd'
  have hu := hf.coefficient hR hw hm hY hn
  have hq : Measurable (Rotation.readTilt (X := Ω) (T := Site)) :=
    measurable_subtype_coe.comp measurable_snd.snd
  have hl := Rotation.weak_identity_of_domination (νn := fun n => mesh μ W L (D.φ (n+k)))
    (fun n => ξ.dominates (n+k)) (ξ.weak.comp (tendsto_add_atTop_nat k)) B
    (Rotation.spatialInfo Ω Site) hp hq (fun _ => continuous_subtype_val.comp continuous_snd)
    tilt_small hu.known.stronglyMeasurable ha.regular hu.regular
  apply (tendsto_add_atTop_iff_nat k).mp
  convert! hl using 2
  · exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [base,spatialWeight]
      ring)
  · exact integral_congr_ae (Eventually.of_forall fun z => (Rotation.test_scalar _ _ _ _ _ _ _).symm)

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartMeshTestLimit

section PartMeshTestLaw
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

variable {U : J → Ω → ℝ} {Y d : Ω × ℝ → ℝ} {w : ℂ → ℝ}
    {f g R : Raw Ω → ℝ} {u : ℝ≥0}

variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
    {ξ : Coupling D μ W}

variable {p : Raw Ω → ℝ}

open Peres.Localization

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
def Approx.law (T : Approx μ W U L w d f g R)
    (ξ : Coupling D μ W) (hL : 0 ≤ L)
    {H : MeasurableSpace (Raw Ω)} (hh : H ≤ (Mirror.info U).comap Prod.fst)
    (hd : Measurable[Mirror.info U] d) (hd' : ∀ z, |d z| ≤ 1) (hw : Continuous w)
    (hf : Signal μ f) (hg : Signal μ g) (hR : Signal μ R) :
    RotationLaw ξ.ext.ν ξ.pre.seq (mark ξ.ext) (Soft.quantity ξ.ext) H w where
  value := formula w (projected ξ) d f g R
  integrable := formula_int ξ.marginal hf hg hR hw (hd.mono T.info le_rfl) hd'
    (projected_unit ξ)
  limit := by
    intro V hV hb
    obtain ⟨Q,hQ⟩ := hb
    obtain ⟨Z,hZ,rfl⟩ := Measurable.exists_eq_measurable_comp
      (mY := Mirror.info U) (f := @Prod.fst (Ω × ℝ) (Site × ApertureTilt)) (hV.mono hh le_rfl)
    have hZ' (z) : |Z z| ≤ (‖Q‖₊:ℝ) := by
      let x : Site := GridMark.site 0 (Classical.arbitrary (Nodes 0))
      let b : ApertureTilt := ⟨0,by norm_num⟩
      exact (hQ (z,x,b)).trans ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)
    exact T.limit ξ hL hZ hd hZ' hd' hw hf hg hR EventuallyEq.rfl

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartMeshTestLaw
end ArchiveRotationPass

section ArchiveSpatialSlope
section PartSightRecord
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

variable {U : J → Ω → ℝ} {Y d : Ω × ℝ → ℝ} {w : ℂ → ℝ}
    {f g R : Raw Ω → ℝ} {u : ℝ≥0}

variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
    {ξ : Coupling D μ W}

variable {p : Raw Ω → ℝ}

open Soft Splines
variable {m j : ℕ} {k : Label} {hw : Wide A.N m} {V : Extra ξ.ext m}

omit [PolishSpace Ω] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem whole_le (ξ : Coupling D μ W) : unmarked ξ.ext ≤ spatial Ω := by
  have he : Measurable[spatial Ω] (fun z : Raw Ω => (z.1,z.2.1)) :=
    Measurable.of_comap_le le_rfl
  exact sup_le (measurable_subtype_coe.comp he.snd).comap_le
    ((ξ.original.measurable.comp he.fst.fst).prodMk he.fst.snd).comap_le

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def view (hw : Wide A.N m) (hv : V.base ≤ spatial Ω) :
    LabelObservation (attach ξ.ext).ν (filtration hw V)
      ((spatial Ω).comap Prod.fst) (beforeLabels (Raw Ω)) := by
  have hb : Measurable[(scheme hw V).base] (mark ξ.ext) :=
    Measurable.of_comap_le (le_sup_of_le_left le_sup_left)
  let F := (scheme hw V).observation ξ.ext.ν (mark_meas ξ.ext) hb
  have hs : (scheme hw V).base ≤ spatial Ω := sup_le (whole_le ξ) hv
  have hd := MeasurableSpace.comap_mono (g := @Prod.fst (Raw Ω) (ℕ → Label)) hs
  exact {
    base_le := MeasurableSpace.comap_mono (Rotation.spatialInfo _ _).property
    hidden_le := beforeLabels_le
    ι := fun i => F.ι (i-start m)
    countable := fun i => F.countable (i-start m)
    L := fun i => F.L (i-start m)
    measurable := fun i => F.measurable (i-start m)
    observed := fun i => (F.observed (i-start m)).trans (sup_le_sup hd le_rfl)
    probabilities := fun i t => (F.probabilities (i-start m) t).mono hd
  }

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartSightRecord

section PartSightProjection
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

variable {U : J → Ω → ℝ} {Y d : Ω × ℝ → ℝ} {w : ℂ → ℝ}
    {f g R : Raw Ω → ℝ} {u : ℝ≥0}

variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
    {ξ : Coupling D μ W}

variable {p : Raw Ω → ℝ}

open Soft Splines
variable {m j : ℕ} {k : Label} {hw : Wide A.N m} {V : Extra ξ.ext m}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def Seen (hw : Wide A.N m) (V : Extra ξ.ext m) : Prop :=
  AEStronglyMeasurable[⨆ i, filtration hw V i]
    (fun z : Augmented (Raw Ω) => z.1.1.1) (attach ξ.ext).ν

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem Seen.reveal (hs : Seen hw V) {p : Raw Ω → ℝ} (hp : Measurable[spatial Ω] p) :
    AEStronglyMeasurable[⨆ i, filtration hw V i] (p ∘ Prod.fst) (attach ξ.ext).ν := by
  obtain ⟨f,hf,rfl⟩ := Measurable.exists_eq_measurable_comp
    (f := fun z : Raw Ω => (z.1,z.2.1)) hp
  have : Nonempty Site := ⟨GridMark.site 0 (Classical.arbitrary (Nodes 0))⟩
  obtain ⟨g,hg,hg'⟩ := Measurable.exists_eq_measurable_comp (f := fun v : Site => v.val)
    (show Measurable[MeasurableSpace.comap (fun v : Site => v.val) inferInstance] (@id Site) from
      measurable_id)
  have ht := ((aperture_visible hw V 0).mono (le_iSup (filtration hw V) 0)).aestronglyMeasurable
    (μ := (attach ξ.ext).ν)
  have hq := (hs.prodMk ht).prodMk (mark_visible hw V)
  have hy : Measurable (fun z : (Ω × ℝ) × ℂ => f (z.1,g z.2)) :=
    hf.comp (measurable_fst.prodMk (hg.comp measurable_snd))
  refine ⟨_,(hy.comp hq.measurable_mk).stronglyMeasurable,?_⟩
  filter_upwards [hq.ae_eq_mk] with z hz
  change _ = f ((hq.mk _ z).1,g (hq.mk _ z).2)
  rw [←hz]
  exact congrArg (fun y : Site => f (z.1.1,y)) (congrFun hg' z.1.2.1)

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartSightProjection

section PartSightEquality
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

variable {U : J → Ω → ℝ} {Y d : Ω × ℝ → ℝ} {w : ℂ → ℝ}
    {f g R : Raw Ω → ℝ} {u : ℝ≥0}

variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
    {ξ : Coupling D μ W}

variable {p : Raw Ω → ℝ}

open Soft Splines
variable {m j : ℕ} {k : Label} {hw : Wide A.N m} {V : Extra ξ.ext m}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem Seen.equal (hs : Seen hw V) (hv : V.base ≤ spatial Ω) (hc : Compatible V) :
    hc.target hw =ᵐ[ξ.ext.ν] projected ξ := by
  have hp : Measurable[spatial Ω] (projected ξ) := stronglyMeasurable_condExp.measurable
  have he := condExp_pullback (Ω := (attach ξ.ext).Ω) (m0 := (attach ξ.ext).meas)
    (Ξ := ξ.ext.Ω) (mΞ := ξ.ext.meas) (μ := (attach ξ.ext).ν) (ν := ξ.ext.ν)
    (forget ξ.ext).measurable (forget ξ.ext).map_eq
    (Rotation.spatialInfo Ω Site).property (tilt_unit ξ.ext).int
  have hh := (view hw hv).slopeLimit_eq (tilt_unit (attach ξ.ext)).int (tilt_base ξ.ext)
    ((hs.reveal hp).congr he.symm)
  have ht := ((hc.target_eq hw).symm.trans hh).trans he
  rw [←(forget ξ.ext).map_eq]
  exact (ae_map_iff (forget ξ.ext).measurable.aemeasurable
    (measurableSet_eq_fun (hc.rep hw).choose_spec.1
      (hp.mono (Rotation.spatialInfo Ω Site).property le_rfl))).mpr ht

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartSightEquality

section PartSightSignal
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

variable {U : J → Ω → ℝ} {Y d : Ω × ℝ → ℝ} {w : ℂ → ℝ}
    {f g R : Raw Ω → ℝ} {u : ℝ≥0}

variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
    {ξ : Coupling D μ W}

variable {p : Raw Ω → ℝ}

open Soft Splines
variable {m j : ℕ} {k : Label} {hw : Wide A.N m} {V : Extra ξ.ext m}

open Center.Motion Travel Center.Energy

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def worldBase (W : Ω → World N) (v : Ω × ℝ) : Omega N := (W v.1,v.2)

omit [PolishSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem preserve_world (h : MeasurePreserving W μ (π A.P)) :
    MeasurePreserving (worldBase W) (μ.prod apertureLaw) (law A.P) :=
  h.prod (MeasurePreserving.id apertureLaw)

omit [PolishSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem Signal.fixed {Y : Ω × ℝ → ℝ} (hm : Measurable Y)
    (hi : Integrable Y (μ.prod apertureLaw)) : Signal μ (base Y) :=
  ⟨⟨fun _ => hm,fun v => continuous_const (y := Y v), ⟨fun v => |Y v|,
    hi.abs,Eventually.of_forall fun _ _ => le_rfl⟩⟩,base_known hm⟩

omit [PolishSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem Signal.sensorAt (h : MeasurePreserving W μ (π A.P)) (c : Bool) (i : Tag) :
    Signal μ (fun z : Raw Ω => sensor (W z.1.1) c (clip 4 z.2.1.val) i) := by
  obtain ⟨T,_,hi,he⟩ := FixedDepth.sensor_envelope A.g A.h A.hl A.hj i c
  have hh := preserve_world h
  have hm : Measurable[spatial Ω] (fun z : Raw Ω => (z.1,z.2.1)) :=
    Measurable.of_comap_le le_rfl
  refine ⟨⟨fun k => (sensor_cont c i).measurable.comp
      (show Measurable (fun v : Ω × ℝ => (W v.1,clip 4 k.1.val)) from
        (h.measurable.comp measurable_fst).prodMk measurable_const),
    fun v => (sensor_cont c i).comp (show Continuous (fun k : Site × ApertureTilt =>
      (W v.1,clip 4 k.1.val)) from continuous_const.prodMk
        ((clip_cont 4).comp (continuous_subtype_val.comp continuous_fst))),
    ⟨_,(hh.integrable_comp_of_integrable hi),?_⟩⟩,
    (sensor_cont c i).measurable.comp ((h.measurable.comp hm.fst.fst).prodMk
      ((clip_cont 4).measurable.comp (measurable_subtype_coe.comp hm.snd)))⟩
  exact (hh.quasiMeasurePreserving.ae he).mono fun _ hv _ => hv _

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartSightSignal

section PartSightWindow
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

variable {U : J → Ω → ℝ} {Y d : Ω × ℝ → ℝ} {w : ℂ → ℝ}
    {f g R : Raw Ω → ℝ} {u : ℝ≥0}

variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
    {ξ : Coupling D μ W}

variable {p : Raw Ω → ℝ}

open Soft Splines
variable {m j : ℕ} {k : Label} {hw : Wide A.N m} {V : Extra ξ.ext m}

open Center.Motion Travel Center.Energy

omit [PolishSpace Ω] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem window_signal (ξ : Coupling D μ W) (m : ℕ) (c : Bool) (j : ℕ) (k : Label) :
    Signal μ (localField ξ.ext m c j k) := by
  let a := Splines.center j k
  let T := Shell.inside (earlier m j)
  let Y (v : Ω × ℝ) := centerValue A.u c (worldBase W v) m j a
  let Z (v : Ω × ℝ) := sensor (W v.1) c (clip 4 a) T
  have hh := preserve_world ξ.original
  have hi : Integrable Y (μ.prod apertureLaw) :=
    FixedDepth.center_integrable A.g A.h A.hl A.hj hh.measurable hh.map_eq.le A.u c m j
      measurable_const
  have ht : Integrable Z (μ.prod apertureLaw) :=
    FixedDepth.sensor_integrable A.g A.h A.hl A.hj hh.measurable hh.map_eq.le c T
      (X := fun _ => a) measurable_const
  have hm (i : Tag) : Measurable (fun v : Ω × ℝ => sensor (W v.1) c (clip 4 a) i) :=
    (sensor_cont c i).measurable.comp
      ((ξ.original.measurable.comp measurable_fst).prodMk (measurable_const (a := clip 4 a)))
  have hy : Measurable Y := by
    simp only [Y,outer_expand]
    exact (measurable_const.mul (hm _)).add (measurable_const.mul (hm _))
  have hs := (Signal.fixed hy hi).add
    ((Signal.sensorAt ξ.original c T).add (Signal.fixed (hm T) ht).neg)
  simp only [←sub_eq_add_neg] at hs
  exact hs

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartSightWindow
end ArchiveSpatialSlope

section ArchiveArrayReduction
section PartStageField
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

variable {U : J → Ω → ℝ} {Y d : Ω × ℝ → ℝ} {w : ℂ → ℝ}
    {f g R : Raw Ω → ℝ} {u : ℝ≥0}

variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
    {ξ : Coupling D μ W}

variable {p : Raw Ω → ℝ}

open Soft Splines
variable {m j : ℕ} {k : Label} {hw : Wide A.N m} {V : Extra ξ.ext m}

open Peres.Localization
variable {H : MeasurableSpace (Raw Ω)} {a b' : Raw Ω → ℝ}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def joint (a b : Raw Ω → ℝ) (d : Ω × ℝ → ℝ) (z : Raw Ω) := a z + d z.1 * b z

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
structure Trial (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → World N)
    (L : ℝ) (H : MeasurableSpace (Raw Ω)) (w : ℂ → ℝ)
    (f g a b : Raw Ω → ℝ) where
  J : Type
  U : J → Ω → ℝ
  visible : H ≤ (Mirror.info U).comap Prod.fst
  meas : Mirror.info U ≤ (inferInstance : MeasurableSpace (Ω × ℝ))
  first : Signal μ a
  second : Signal μ b
  move : ∀ d : Ω × ℝ → ℝ, Measurable[Mirror.info U] d → (∀ v, |d v| ≤ 1) →
    Approx μ W U L w d f g (joint a b d)

namespace Trial

variable (T : Trial μ W L H w f g a b')

include T in
omit [PolishSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem factor {e : Raw Ω → ℝ} (he : Measurable[H] e) (hb : ∀ v, |e v| ≤ 1) :
    ∃ d : Ω × ℝ → ℝ, Measurable[Mirror.info T.U] d ∧ (∀ v, |d v| ≤ 1) ∧ e = d ∘ Prod.fst := by
  obtain ⟨d,hd,rfl⟩ := Measurable.exists_eq_measurable_comp
    (mY := Mirror.info T.U) (f := @Prod.fst (Ω × ℝ) (Site × ApertureTilt))
    (he.mono T.visible le_rfl)
  let x := GridMark.site 0 (Classical.arbitrary (Nodes 0))
  exact ⟨d,hd,fun v => hb (v,x,⟨0,by norm_num⟩),rfl⟩

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def identity (ξ : Coupling D μ W) (hL : 0 ≤ L)
    (hw : Continuous w) (hf : Signal μ f) (hg : Signal μ g)
    {e : Raw Ω → ℝ} (he : Measurable[H] e) (hb : ∀ v, |e v| ≤ 1) :
    RotationLaw ξ.ext.ν ξ.pre.seq (mark ξ.ext) (quantity ξ.ext) H w :=
  let hv := (T.factor he hb).choose_spec
  (T.move _ hv.1 hv.2.1).law ξ hL T.visible hv.1 hv.2.1 hw hf hg
    (T.first.add (T.second.test (hv.1.mono T.meas le_rfl) hv.2.1))

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem value (ξ : Coupling D μ W) (hL : 0 ≤ L)
    (hw : Continuous w) (hf : Signal μ f) (hg : Signal μ g)
    {e : Raw Ω → ℝ} (he : Measurable[H] e) (hb : ∀ v, |e v| ≤ 1) (z : Raw Ω) :
    (T.identity ξ hL hw hf hg he hb).value z =
      Rotation.test 1 (w z.2.1.val) (projected ξ z) (e z) (f z) (g z) (a z + e z * b' z) := by
  conv => rhs; rw [congrFun (T.factor he hb).choose_spec.2.2 z]
  rfl

end Trial

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartStageField

section PartStageSub
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

variable {U : J → Ω → ℝ} {Y d : Ω × ℝ → ℝ} {w : ℂ → ℝ}
    {f g R : Raw Ω → ℝ} {u : ℝ≥0}

variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
    {ξ : Coupling D μ W}

variable {p : Raw Ω → ℝ}

open Soft Splines
variable {m j : ℕ} {k : Label} {hw : Wide A.N m} {V : Extra ξ.ext m}

open Peres.Localization
variable {H : MeasurableSpace (Raw Ω)} {a b' : Raw Ω → ℝ}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
structure Subtrial (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → World N)
    (L : ℝ) (H : MeasurableSpace (Raw Ω)) (t : DiskTest w) where
  left : Raw Ω → ℝ
  right : Raw Ω → ℝ
  a : Raw Ω → ℝ
  b : Raw Ω → ℝ
  first : Signal μ left
  second : Signal μ right
  T : Trial μ W L H t.weight left right a b
  supp : ∀ z, z.2.1.val ∉ closedBall t.center t.radius → a z = 0

namespace Subtrial

variable {t : DiskTest w} (T : Subtrial μ W L H t)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def identity (ξ : Coupling D μ W) (hL : 0 ≤ L) :
    RotationLaw ξ.ext.ν ξ.pre.seq (mark ξ.ext) (quantity ξ.ext) H t.weight :=
  T.T.identity ξ hL t.smooth.continuous T.first T.second
    (e := fun _ => 0) measurable_const (fun _ => by norm_num)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem localized (ξ : Coupling D μ W) (hL : 0 ≤ L) :
    ∀ᵐ z ∂ξ.ext.ν, mark ξ.ext z ∉ closedBall t.center t.radius →
      (T.identity ξ hL).value z = 0 := by
  refine Eventually.of_forall fun z hz => ?_
  have hw : t.weight z.2.1.val = 0 := by
    by_contra ht
    exact hz (ball_subset_closedBall (t.supported (subset_tsupport _ ht)))
  refine (T.T.value ξ hL t.smooth.continuous T.first T.second
    (e := fun _ => 0) measurable_const (fun _ => by norm_num) z).trans ?_
  rw [hw,T.supp z hz]
  simp [Rotation.test]

end Subtrial

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartStageSub

section PartStageArray
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

variable {U : J → Ω → ℝ} {Y d : Ω × ℝ → ℝ} {w : ℂ → ℝ}
    {f g R : Raw Ω → ℝ} {u : ℝ≥0}

variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
    {ξ : Coupling D μ W}

variable {p : Raw Ω → ℝ}

open Soft Splines
variable {m j : ℕ} {k : Label} {hw : Wide A.N m} {V : Extra ξ.ext m}

open Peres.Localization
variable {H : MeasurableSpace (Raw Ω)} {a b' : Raw Ω → ℝ}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
structure ArrayData (ξ : Coupling D μ W) (m : ℕ) where
  wide : Wide A.N m
  extra : Extra ξ.ext m
  compatible : Compatible extra
  base_le : extra.base ≤ spatial Ω
  seen : Seen wide extra
  response : Response ξ.ext m
  main : ∀ j, start m ≤ j → ∀ k ∈ labelsAt j,
    Trial μ W L ((scheme wide extra).ext j k) (weight j k)
      (localField ξ.ext m true j k) (localField ξ.ext m false j k)
      (response.r true j k) (response.r false j k)
  sub : ∀ j, start m ≤ j → ∀ k ∈ labelsAt j, ∀ t : DiskTest (weight j k),
    Subtrial μ W L ((scheme wide extra).ext j k) t
  B : ℝ
  pos : 0 < B
  energy : ∀ᶠ n in atTop, Transverse.block response.total n ≤ B

namespace ArrayData

variable (T : ArrayData ξ m)

open scoped Classical in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def slopeAt (j : ℕ) (k : Label) : ξ.ext.Ω → ℝ :=
  if Ready m j then T.compatible.angle T.wide j k else fun _ => 0

omit [PolishSpace Ω] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem slopeAt_meas (j : ℕ) (k : Label) :
    Measurable[(scheme T.wide T.extra).ext j k] (T.slopeAt j k) := by
  unfold slopeAt
  split
  · exact T.compatible.angle_meas T.wide ‹_› k
  · exact measurable_const

omit [PolishSpace Ω] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem slopeAt_bound (j : ℕ) (k : Label) (z : Raw Ω) : |T.slopeAt j k z| ≤ 1 := by
  unfold slopeAt
  split
  · exact T.compatible.angle_bound T.wide j k z
  · norm_num

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def laws (hL : 0 ≤ L) : Laws ξ.pre T.wide T.extra where
  main j hj k hk := (T.main j hj k hk).identity ξ hL (weight_contDiff j k).continuous
    (window_signal ξ m true j k) (window_signal ξ m false j k)
    (T.slopeAt_meas j k) (T.slopeAt_bound j k)
  sub j hj k hk t := (T.sub j hj k hk t).identity ξ hL
  localized j hj k hk t := (T.sub j hj k hk t).localized ξ hL

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem fit (hL : 0 ≤ L) (hj : Ready m j) :
    (T.laws hL).Fits T.compatible T.response j := by
  intro hi k hk
  filter_upwards [T.seen.equal T.base_le T.compatible] with z hz
  refine ((T.main j hi k hk).value ξ hL (weight_contDiff j k).continuous
    (window_signal ξ m true j k) (window_signal ξ m false j k)
    (T.slopeAt_meas j k) (T.slopeAt_bound j k) z).trans ?_
  erw [←hz,slopeAt,ite_eq_left hj]
  rfl

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def tables (hL : 0 ≤ L) : Tables ξ.ext m where
  wide := T.wide
  pre := ξ.pre
  extra := T.extra
  compatible := T.compatible
  law := T.laws hL
  response := T.response
  formula := (ready_late m).mono fun _ hj => T.fit hL hj
  B := T.B
  pos := T.pos
  energy := T.energy

end ArrayData

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartStageArray

section PartStageExit
noncomputable section
open Filter MeasureTheory ProbabilityTheory PeresOne PeresOne.Lattice PeresOne.Lattice.Window
open PeresOne.Lattice.Local PeresOne.Lattice.Rings PeresOne.Lattice.Center Set Metric
namespace Peres.Direct
open Frame.Grid GridMark
namespace Smooth
variable {b N : ℕ} {P : ProbabilityMeasure (World N)} {B M u : ℝ}

open scoped NNReal
open Center.Pixel

open PeresOne.Lattice.Mirror hiding grid
namespace Setup
variable {A : Setup} {n : ℕ} {Ω K J : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Ω → World A.N}

open scoped Topology
variable {L : ℝ} {D : A.Mark L}

namespace Lift

variable {U : J → Ω → ℝ} {Y d : Ω × ℝ → ℝ} {w : ℂ → ℝ}
    {f g R : Raw Ω → ℝ} {u : ℝ≥0}

variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
    {ξ : Coupling D μ W}

variable {p : Raw Ω → ℝ}

open Soft Splines
variable {m j : ℕ} {k : Label} {hw : Wide A.N m} {V : Extra ξ.ext m}

open Peres.Localization
variable {H : MeasurableSpace (Raw Ω)} {a b' : Raw Ω → ℝ}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
structure Family (A : Setup) (L : ℝ) (m : ℕ) where
  S : Type
  [meas : MeasurableSpace S]
  [top : TopologicalSpace S]
  [polish : PolishSpace S]
  [borel : BorelSpace S]
  law : Measure S
  [prob : IsProbabilityMeasure law]
  field : S → World A.N
  preserve : MeasurePreserving field law (π A.P)
  continuous : Continuous field
  data : ∀ D : A.Mark L, 0 < A.mass D → ∀ ξ : Coupling D law field, Nonempty (ArrayData ξ m)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
instance Family.sampleSpace {A₀ : Setup} {L₀ : ℝ} {m₀ : ℕ} (a₀ : Family A₀ L₀ m₀) : MeasurableSpace a₀.S := a₀.meas
instance Family.topology {A₀ : Setup} {L₀ : ℝ} {m₀ : ℕ} (a₀ : Family A₀ L₀ m₀) : TopologicalSpace a₀.S := a₀.top
instance Family.isPolish {A₀ : Setup} {L₀ : ℝ} {m₀ : ℕ} (a₀ : Family A₀ L₀ m₀) : PolishSpace a₀.S := a₀.polish
instance Family.isBorel {A₀ : Setup} {L₀ : ℝ} {m₀ : ℕ} (a₀ : Family A₀ L₀ m₀) : BorelSpace a₀.S := a₀.borel
instance Family.probability {A₀ : Setup} {L₀ : ℝ} {m₀ : ℕ} (a₀ : Family A₀ L₀ m₀) : IsProbabilityMeasure a₀.law := a₀.prob

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def Goal (A : Setup) : Prop :=
  ∀ L : ℝ, 0 ≤ L → ∃ᶠ m in atTop, Nonempty (Family A L m)

open Center.Motion Travel in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem reduce (h : Goal A) : ¬ Peres.Problem := by
  intro hev
  obtain ⟨L,hL,D,hp⟩ := A.positive_limit hev
  obtain ⟨m,⟨F⟩,hc⟩ := ((h L hL).and_eventually
    (cheap 40 A.N A.M A.u (A.tolerance_pos D hp))).exists
  obtain ⟨ψ,hψ,⟨ξ⟩⟩ := exists_coupling D F.preserve F.continuous
  obtain ⟨T⟩ := F.data (refineMark D ψ hψ) hp ξ
  obtain ⟨R⟩ := A.frames hev hL (refineMark D ψ hψ) (attach ξ.ext)
  exact (A.no_resolution (refineMark D ψ hψ) hp (attach ξ.ext) R (Motion.pad m)).false
    (((T.tables hL).dynamics hL).resolution hc)

end Lift
end Setup

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem refute_of_arrays (h : Setup.Lift.Goal fixed) : ¬ Peres.Problem :=
  Setup.Lift.reduce h

end Smooth
end Peres.Direct
end
end PartStageExit
end ArchiveArrayReduction
