import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage11
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage17
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage12
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage13

section ArchiveProbeComparison
section PartRadialGrid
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

variable {m j : ℕ} {x : Domain 4}
open Soft Splines

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def probe (hn : N ≤ n) (q : Nodes n) : Total N :=
  Shell.windowAt (clip 4 (GridMark.site n q).val) hn

omit [MeasurableSpace Ω] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem grid_reader (W : Ω → World N) (hn : N ≤ n) :
    pullGrid W n = Shell.reader (allRead ∘ W) (probe hn) := by
  funext p v
  have hs : N ≤ n ∧ (0:ℤ) ∈ shifts n := (zeroSlot hn).property
  change (if p.1 then (field (main (W v).1) n 0 (GridMark.site n p.2).val).1
    else (field (main (W v).1) n 0 (GridMark.site n p.2).val).2) = _
  rw [field,dite_eq_left hs]
  rfl

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
abbrev outside (A : Setup) (W : Ω → World A.N) (j : ℕ) (x : Domain 4)
    (t : Shell.Visible A.h A.g.start j x) : Ω → ℝ :=
  Shell.history (allRead ∘ W) A.u t

omit [MeasurableSpace Ω] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem exterior_subset (A : Setup) (W : Ω → World A.N) (j : ℕ) (x : Domain 4) :
    (Shell.info A.h A.g.start A.u j x).comap (fun z : Ω × ℝ => W z.1) ⊔
      MeasurableSpace.comap Prod.snd inferInstance ≤ Mirror.info (outside A W j x) := by
  have hs : Measurable[Mirror.info (outside A W j x)] (side (outside A W j x)) :=
    Measurable.of_comap_le le_rfl
  refine sup_le ?_ hs.snd.comap_le
  unfold Shell.info
  rw [MeasurableSpace.comap_comp]
  have hh : (Shell.record A.h A.g.start A.u j x ∘ fun z : Ω × ℝ => W z.1) =
      fun z => (side (outside A W j x) z).1 := by
    funext z t
    cases t <;> rfl
  rw [hh]
  exact hs.fst.comap_le

variable [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
    {ξ : Coupling D μ W}

omit [PolishSpace Ω] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem plain_exterior (ξ : Coupling D μ W) (hw : Wide A.N m) (j : ℕ) (k : Label) :
    (scheme hw (plain ξ.ext m)).ext j k ≤
      (Mirror.info (outside A W (Motion.earlier m j) (ctr j k))).comap Prod.fst := by
  refine sup_le ?_ bot_le
  have he := MeasurableSpace.comap_mono (g := @Prod.fst (Ω × ℝ) (Site × ApertureTilt))
    (exterior_subset A W (Motion.earlier m j) (ctr j k))
  simp only [MeasurableSpace.comap_sup,MeasurableSpace.comap_comp,exterior,Shell.info] at he ⊢
  exact he

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartRadialGrid

section PartRadialRule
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

variable {m j : ℕ} {x : Domain 4}
open Soft Splines

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
structure ProbeRule (A : Setup) (j : ℕ) (x : Domain 4) where
  size : ℕ
  y : Fin size → Domain 4
  near : ∀ t, Shell.Close A.N j x (y t)
  coeff : Fin size → ℝ
  source : Tag
  deep : j+2 ≤ source.1
  inner : Option Tag
  inside : ∀ t, inner = some t → j+2 ≤ t.1
  fine : Tag
  start : j+2 ≤ fine.1
  coarse : Tag
  stop : j+2 ≤ coarse.1

namespace ProbeRule

variable (T : ProbeRule A j x)
open Center.Shell

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def raw (W : Ω → World A.N) (t : Fin T.size) (c : Bool) :=
  match T.inner with
  | none => residual (allRead ∘ W) A.u c x (T.y t) j T.source
  | some p => detail (allRead ∘ W) (T.y t) T.source p c

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def potential (t : Fin T.size) : ℂ → ℝ :=
  match T.inner with
  | none => response A.N A.u x (T.y t) j T.source
  | some p => gap A.N (T.y t) T.source p

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def atom (W : Ω → World A.N) (t : Fin T.size) :=
  detail (allRead ∘ W) (T.y t) T.fine T.coarse

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def forward (hn : A.N ≤ n) (t : Fin T.size) (v : Nodes n) :=
  Push.effect (T.potential t) (testsAt A.h A.g.start (probe hn v))

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def backward (hn : A.N ≤ n) (t : Fin T.size) (v : Nodes n) :=
  Push.effect (gap A.N (T.y t) T.fine T.coarse) (testsAt A.h A.g.start (probe hn v))

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def mult (W : Ω → World A.N) (hn : A.N ≤ n) : Entry Ω n :=
  action T.coeff (T.backward hn) (T.raw W)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def comm (W : Ω → World A.N) (hn : A.N ≤ n) : Entry Ω n :=
  remainder T.coeff (T.forward hn) (T.backward hn) (T.raw W) (T.atom W)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem first (hW : MeasurePreserving W μ (π A.P)) (hj : 0 < j) (hn : A.N ≤ n)
    (t : Fin T.size) :
    Direction μ (atoms (allRead ∘ W)) (outside A W j x) (pullGrid W n)
      (T.raw W t) (T.forward hn t) := by
  rw [grid_reader W hn]
  have hr := (all_law A.hj).pull hW.measurable hW.map_eq
  unfold raw forward potential
  cases h : T.inner with
  | none => exact direction A.g A.h hr A.hu hj (T.near t) T.deep (probe hn)
  | some p =>
    exact detail_direction A.g A.h hr A.hu hj (T.near t) T.deep (T.inside _ h) (probe hn)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem paired (hW : MeasurePreserving W μ (π A.P)) (hj : 0 < j) (hn : A.N ≤ n) :
    Paired μ W (outside A W j x) n (T.mult W hn) (T.comm W hn) := by
  have hr := (all_law A.hj).pull hW.measurable hW.map_eq
  have hb : BaseLaw μ (atoms (allRead ∘ W)) (outside A W j x) (pullGrid W n) := by
    rw [grid_reader W hn]
    exact basic A.g A.h hr _ j A.u x
  have ht (t : Fin T.size) : Direction μ (atoms (allRead ∘ W))
      (outside A W j x) (pullGrid W n) (T.atom W t) (T.backward hn t) := by
    rw [grid_reader W hn]
    exact detail_direction A.g A.h hr A.hu hj (T.near t) T.start T.stop (probe hn)
  exact ⟨_,_,_,hb.pair (T.first hW hj hn) ht T.coeff⟩

end ProbeRule

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartRadialRule

section PartRadialError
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

variable {m j : ℕ} {x : Domain 4}
open Soft Splines

variable {a r : Entry Ω n} {F G : Raw Ω → ℝ}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def discrepancy (W : Ω → World N) (w : ℂ → ℝ) (f g F G : Raw Ω → ℝ)
    (n : ℕ) (a r : Entry Ω n) (z : Raw Ω) (q : Nodes n) : ℝ :=
  |w z.2.1.val * (pullGrid W n (false,q) z.1.1 - g z) - a (false,q) z.1.1| +
  |w z.2.1.val * (pullGrid W n (true,q) z.1.1 - f z) - a (true,q) z.1.1| +
  2 * (|r (true,q) z.1.1 - F z| + |r (false,q) z.1.1 - G z|)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def selected (W : Ω → World N) (n : ℕ) (v : Ω × ℝ) :=
  (Frame.Grid.paths n).critical (values (H N) n (W v.1)) (values (Smooth.G N) n (W v.1)) v.2

omit [MeasurableSpace Ω] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem error_pair (W : Ω → World N) (hd : ∀ v, |d v| ≤ 1) (z : Raw Ω) :
    0 ≤ error W w d f g (joint F G d) n a r z ∧
    error W w d f g (joint F G d) n a r z ≤
      discrepancy W w f g F G n a r z (selected W n z.1) := by
  let q := selected W n z.1
  let v := r (true,q) z.1.1
  let t := r (false,q) z.1.1
  have he : |v + d z.1 * t - (F z + d z.1 * G z)| ≤ |v - F z| + |t - G z| := by
    rw [show v + d z.1 * t - (F z + d z.1 * G z) = (v-F z) + d z.1 * (t-G z) by ring]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hd _)
  constructor
  · unfold error Rotation.Sample.error Rotation.approximationError
    positivity
  · exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))

omit [IsProbabilityMeasure μ] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem error_meas (hp : Paired μ W U n a r) (hw : Continuous w)
    (hf : Signal μ f) (hg : Signal μ g) (hF : Signal μ F) (hG : Signal μ G)
    (hd : Measurable[Mirror.info U] d) :
    Measurable (error W w d f g (joint F G d) n a r) := by
  obtain ⟨_,_,_,hp⟩ := hp
  have hc := (Rotation.spatialInfo Ω Site).property
  have hu := (weight_known hw).mono hc le_rfl
  have h₁ := hf.known.mono hc le_rfl
  have h₂ := hg.known.mono hc le_rfl
  have h₃ := hF.known.mono hc le_rfl
  have h₄ := hG.known.mono hc le_rfl
  have h₅ := hd.mono hp.info_le le_rfl
  have ha (b) := Active.choice_meas hp (Frame.Grid.paths n) hp.act b
  have hr (b) := Active.choice_meas hp (Frame.Grid.paths n) hp.comm b
  have hx (b) := Active.choice_meas hp (Frame.Grid.paths n) hp.field b
  unfold error Rotation.Sample.error observeChoice Active.sample
  dsimp only [Rotation.approximationError,joint]
  fun_prop

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartRadialError

section PartRadialMajorant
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

variable {m j : ℕ} {x : Domain 4}
open Soft Splines

variable {a r : Entry Ω n} {F G : Raw Ω → ℝ}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
abbrev atSample (z : Raw Ω) := z.1.1

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem sample_dom (μ : Measure Ω) [IsProbabilityMeasure μ] (hW : Measurable W)
    (L : ℝ) (n : ℕ) :
    (mesh μ W L n : Measure (Raw Ω)).map atSample ≤ μ := by
  have he := Measure.map_mono_of_aemeasurable (dominated μ (A := A) hW L n)
    measurable_fst.aemeasurable
  rw [Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,
    measure_univ,one_smul] at he
  exact he

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem mesh_site (μ : Measure Ω) [IsProbabilityMeasure μ] (hW : Measurable W)
    (L : ℝ) (n : ℕ) : ∀ᵐ z ∂(mesh μ W L n : Measure (Raw Ω)),
      z.2.1 = GridMark.site n (selected W n z.1) :=
  ((Frame.Grid.paths n).ae_marked_spec μ (GridMark.site n)
    ((observable_H _ _).comp hW) ((observable_G _ _).comp hW) (L+2)).mono
      fun _ h => h.2.1

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
structure Dominates (μ : Measure Ω) (W : Ω → World N)
    (w : ℂ → ℝ) (f g F G : Raw Ω → ℝ) (n : ℕ) (a r : Entry Ω n)
    (K : Ω → ℝ) : Prop where
  int : Integrable K μ
  pos : 0 ≤ᵐ[μ] K
  controls : ∀ᵐ v ∂μ, ∀ (β : ℝ) (q : Nodes n) (t : ApertureTilt),
    discrepancy W w f g F G n a r ((v,β),GridMark.site n q,t) q ≤ K v

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
theorem Dominates.cost {K : Ω → ℝ} (hc : Dominates μ W w f g F G n a r K)
    (hW : Measurable W) (hp : Paired μ W U n a r) (hw : Continuous w)
    (hf : Signal μ f) (hg : Signal μ g) (hF : Signal μ F) (hG : Signal μ G)
    (hd : Measurable[Mirror.info U] d) (hd' : ∀ v, |d v| ≤ 1) (L : ℝ) :
    let E := error W w d f g (joint F G d) n a r
    let ν := (mesh μ W L n : Measure (Raw Ω))
    Integrable E ν ∧ 0 ≤ ∫ z, E z ∂ν ∧ (∫ z, E z ∂ν) ≤ ∫ v, K v ∂μ := by
  intro E ν
  have hm : Measurable (@atSample Ω) := measurable_fst.fst
  have hl : ν.map atSample ≤ μ := sample_dom μ (A := A) hW L n
  have hi := hc.int.mono_measure hl
  have ht := hi.comp_measurable hm
  have h0 (z : Raw Ω) : 0 ≤ E z := (error_pair W hd' z).1
  have he : ∀ᵐ z ∂ν, E z ≤ K (atSample z) := by
    filter_upwards [mesh_site μ (A := A) hW L n,
      ae_of_ae_map hm.aemeasurable (ae_mono hl hc.controls)] with z hz hv
    refine (error_pair W hd' z).2.trans ?_
    have hq := hv z.1.2 (selected W n z.1) z.2.2
    rw [←hz] at hq
    exact hq
  have hk : Integrable E ν :=
    ht.mono' (error_meas hp hw hf hg hF hG hd).aestronglyMeasurable
      (he.mono fun z hz => by rw [Real.norm_eq_abs,abs_of_nonneg (h0 z)]; exact hz)
  refine ⟨hk,integral_nonneg h0,(integral_mono_ae hk ht he).trans ?_⟩
  exact (integral_map hm.aemeasurable hi.aestronglyMeasurable).symm.trans_le
    (integral_mono_measure hl hc.pos hc.int)

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartRadialMajorant

section PartRadialTrial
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

variable {m j : ℕ} {x : Domain 4}
open Soft Splines

variable {a r : Entry Ω n} {F G : Raw Ω → ℝ}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
structure UniformRule (μ : Measure Ω) (W : Ω → World A.N) (j : ℕ) (x : Domain 4)
    (w : ℂ → ℝ) (f g F G : Raw Ω → ℝ) where
  T : ℕ → ProbeRule A j x
  K : ℕ → Ω → ℝ
  estimate : ∀ᶠ n in atTop, ∀ hn : A.N ≤ n,
    Dominates μ W w f g F G n ((T n).mult W hn) ((T n).comm W hn) (K n)
  small : Tendsto (fun n => ∫ v, K n v ∂μ) atTop (𝓝 0)

namespace UniformRule

variable (T : UniformRule (A := A) μ W j x w f g F G)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def mult (n : ℕ) : Entry Ω n := if hn : A.N ≤ n then (T.T n).mult W hn else 0
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def comm (n : ℕ) : Entry Ω n := if hn : A.N ≤ n then (T.T n).comm W hn else 0

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 650000 in
def trial (hW : MeasurePreserving W μ (π A.P)) (hj : 0 < j) (L : ℝ)
    (hw : Continuous w) (hf : Signal μ f) (hg : Signal μ g) (hF : Signal μ F) (hG : Signal μ G)
    {H : MeasurableSpace (Raw Ω)} (hh : H ≤ (Mirror.info (outside A W j x)).comap Prod.fst) :
    Trial μ W L H w f g F G := by
  letI : MeasurableSpace (Raw Ω) := Prod.instMeasurableSpace
  have hp : ∀ᶠ n in atTop, Paired μ W (outside A W j x) n (T.mult n) (T.comm n) := by
    filter_upwards [eventually_ge_atTop A.N] with n hn
    rw [mult,comm,dite_eq_left hn,dite_eq_left hn]
    exact (T.T n).paired hW hj hn
  have h := hp.exists.choose_spec
  refine ⟨_,outside A W j x,hh,h.le,hF,hG,?_⟩
  intro d hd hu
  have he : ∀ᶠ n : ℕ in atTop,
      let E := error W w d f g (joint F G d) n (T.mult n) (T.comm n)
      let ν := (mesh μ W L n).toMeasure
      Integrable E ν ∧ 0 ≤ ∫ z, E z ∂ν ∧ (∫ z, E z ∂ν) ≤ ∫ v, T.K n v ∂μ := by
    filter_upwards [eventually_ge_atTop A.N,T.estimate] with n hn ha
    rw [mult,comm,dite_eq_left hn,dite_eq_left hn]
    exact (ha hn).cost hW.measurable ((T.T n).paired hW hj hn) hw hf hg hF hG hd hu L
  exact ⟨T.mult,T.comm,hp,he.mono fun _ h => h.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T.small
      (he.mono fun _ h => h.2.1) (he.mono fun _ h => h.2.2)⟩

end UniformRule

end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartRadialTrial
end ArchiveProbeComparison

section ArchiveRecoveredSlope
section PartExpandedFilter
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

open Soft Splines Center.Motion
namespace Expanded

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
abbrev Model (A : Setup) := Rich.Universe 40 A.h A.g.start A.P
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
abbrev SampleSpace (A : Setup) := Rich.Space A.N
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
abbrev Keys (A : Setup) := Rich.Keys A.N 40 A.B
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
abbrev Refined (D : A.Mark L) (T : Model A) :=
  Coupling D (Rich.Law T) (@Prod.fst (World A.N) (ScaleProcess.Sample ℕ))

variable {T : Model A} {m i j : ℕ} {k k' : Label} {x : Domain 4}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem exists_model (A : Setup) : Nonempty (Model A) :=
  Rich.universal A.g A.h le_rfl A.hj

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
abbrev sectionAt (T : Model A) (m j : ℕ) (k : Label) :=
  Rich.info A.g A.h T (Motion.earlier m j) (ctr j k)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem nesting (T : Model A) (hw : Wide A.N m) (hi : start m ≤ i)
    (hij : i < j) (hn : Nearby i k j k') :
    sectionAt T m i k ≤ sectionAt T m j k' := by
  have he : Motion.pad m ≤ i := le_trans (Nat.le_succ _) hi
  have hs : Motion.earlier m i < Motion.earlier m j := by unfold Motion.earlier; omega
  apply Rich.info_mono A.g A.h T hs
  have ht := clip_dist 4 (Splines.center i k) (Splines.center j k')
  change dist (ctr i k).val (ctr j k').val ≤ 2 *
    dist (Splines.center i k) (Splines.center j k') at ht
  unfold Nearby at hn
  linarith only [ht,hn,magnified hw he,magnified hw (he.trans hij.le),step_pos i,step_pos j]

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem near_succ (j : ℕ) (hb : 0 < beta k k') : Nearby j k (j+1) k' := by
  have he := center_step j hb
  rw [dist_comm,div_eq_mul_inv,←inv_pow,←one_div] at he
  change dist _ _ ≤ 8 * stepSize (j+1) at he
  unfold Nearby
  exact he.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (step_pos j).le))

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
def extra (ξ : Refined D T) (hw : Wide A.N m) : Extra ξ.ext m where
  base := spatial (SampleSpace A)
  ext := fun j k => (sectionAt T m j k).comap atSample
  le := (Rotation.spatialInfo _ _).property
  observed j k := by
    have hm : Measurable[spatial (SampleSpace A)] (fun z : Raw (SampleSpace A) =>
        (z.1,z.2.1)) := Measurable.of_comap_le le_rfl
    exact (MeasurableSpace.comap_mono (g := atSample)
      (Rich.screen_meas A.g A.h T (Motion.earlier m j) (ctr j k)).comap_le).trans hm.fst.fst.comap_le
  nested j hj k _ k' _ hb :=
    MeasurableSpace.comap_mono (nesting T hw hj (Nat.lt_succ_self j) (near_succ j hb))

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem compatible (ξ : Refined D T) (hw : Wide A.N m) : Compatible (extra ξ hw) :=
  fun _ _ hi hij _ _ hn => MeasurableSpace.comap_mono (nesting T hw hi hij hn)

end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartExpandedFilter

section PartExpandedReveal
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

open Soft Splines Center.Motion
namespace Expanded

variable {T : Model A} {m i j : ℕ} {k k' : Label} {x : Domain 4}

variable (ξ : Refined D T) (hw : Wide A.N m)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem visible (j : ℕ) (p : Keys A) (c : Bool) :
    Measurable[⨆ i, filtration hw (extra ξ hw) i]
      (fun z : Augmented (Raw (SampleSpace A)) =>
        Rich.value T (Rich.exterior A.g A.h le_rfl p j (ctr (j+start m) (z.2 (j+start m))))
          c z.1.1.1) := by
  let l := j + start m
  have hl : j < Motion.earlier m l := by unfold Motion.earlier l Soft.start; omega
  let V := extra ξ hw
  refine Measurable.mono ?_ (le_iSup (filtration hw V) l) le_rfl
  rw [filter_late hw V (Nat.le_add_left _ _)]
  let f (k : Label) (w : Raw (SampleSpace A)) :=
    Rich.value T (Rich.exterior A.g A.h le_rfl p j (ctr l k)) c w.1.1
  apply (scheme hw V).measurable_selected l f
  intro k
  have hm : Measurable[(scheme hw V).ext l k,sectionAt T m l k] atSample :=
    Measurable.of_comap_le le_sup_right
  have he := Rich.exterior_seen A.g A.h le_rfl T p j (ctr l k) c
  have hs : Rich.info A.g A.h T j (ctr l k) ≤ sectionAt T m l k := by
    apply Rich.info_mono A.g A.h T hl
    rw [dist_self]
    have := Shell.radius_pos A.N j
    have := Shell.radius_pos A.N (Motion.earlier m l)
    positivity
  exact (he.mono hs le_rfl).comp hm

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
abbrev source (A : Setup) (z : Augmented (Raw (SampleSpace A))) := z.1.1.1

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem domination :
    (attach ξ.ext).ν.map (source A) ≤ Rich.Law T := by
  have hl := Measure.map_mono_of_aemeasurable ξ.marginal measurable_fst.aemeasurable
  rw [Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,
    measure_univ,one_smul] at hl
  have he := (forget ξ.ext).map_eq
  have hm : Measurable (@atSample (SampleSpace A)) := measurable_fst.fst
  change (attach ξ.ext).ν.map (atSample ∘ Prod.fst) ≤ Rich.Law T
  erw [←Measure.map_map hm (forget ξ.ext).measurable,he]
  exact hl

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem size (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ j, ((labelsAt (j+start m)).card : ℝ) ≤ C * 4^j := by
  obtain ⟨C,hC⟩ := relevant_card bounded 9
  refine ⟨(C:ℝ) * 4^start m,by positivity,?_⟩
  intro j
  have he : ((labelsAt (j+start m)).card : ℝ) ≤ (C:ℝ) * 4^(j+start m) := by
    exact_mod_cast hC (j+start m)
  rw [pow_add,mul_comm ((4:ℝ)^j),←mul_assoc] at he
  exact he

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem seen : Seen hw (extra ξ hw) := by
  obtain ⟨C,hC,hS⟩ := size m
  have hk : ∀ᵐ z ∂(attach ξ.ext).ν, ∀ j, z.2 (j+start m) ∈ labelsAt (j+start m) := by
    have hr := ae_relevant ξ.ext.ν (mark_meas ξ.ext) bounded (by norm_num : (8:ℝ) < 9)
      (Eventually.of_forall fun z => (ξ.ext.sample.x z).property)
    exact hr.mono fun _ h j => h _
  exact Rich.recover A.g A.h le_rfl T (S := fun j => labelsAt (j+start m))
    (v := source A) (k := fun z j => z.2 (j+start m)) (fun j => ctr (j+start m)) hC hS
    measurable_fst.fst.fst (domination ξ) hk _ (visible ξ hw)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem slope :
    (compatible ξ hw).target hw =ᵐ[ξ.ext.ν] projected ξ :=
  (seen ξ hw).equal le_rfl (compatible ξ hw)

end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartExpandedReveal
end ArchiveRecoveredSlope

section ArchiveAnalyticReduction
section PartExpandedPair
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

open Soft Splines Center.Motion
namespace Expanded

variable {T : Model A} {m i j : ℕ} {k k' : Label} {x : Domain 4}

variable (ξ : Refined D T) (hw : Wide A.N m)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
abbrev O (T : Model A) (j : ℕ) (x : Domain 4) := Rich.history A.g A.h T A.u j x

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
abbrev W₀ (A : Setup) := Rich.copied A.N

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem includes_old (T : Model A) (j : ℕ) (x : Domain 4) :
    Mirror.info (outside A (W₀ A) j x) ≤ Mirror.info (O T j x) := by
  let R (p : (Rich.Signals A.g A.h j x → ℝ) × ℝ) :=
    ((fun t : Shell.Visible A.h A.g.start j x => p.1 (.inl t)),p.2)
  have hm : Measurable R :=
    (measurable_pi_iff.mpr fun t => (measurable_pi_apply (.inl t : Rich.Signals A.g A.h j x)).comp measurable_fst).prodMk
      measurable_snd
  exact (hm.comp (show Measurable[Mirror.info (O T j x)] (side (O T j x)) from
    Measurable.of_comap_le le_rfl)).comap_le

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem includes_new (T : Model A) (j : ℕ) (x : Domain 4) :
    (Rich.info A.g A.h T j x).comap atSample ≤ (Mirror.info (O T j x)).comap Prod.fst := by
  let R (p : (Rich.Signals A.g A.h j x → ℝ) × ℝ) :=
    fun t : Rich.Visible A.g A.h j x => p.1 (.inr t)
  have hm : Measurable R :=
    measurable_pi_iff.mpr fun t => (measurable_pi_apply (.inr t : Rich.Signals A.g A.h j x)).comp measurable_fst
  have he : Measurable[(Mirror.info (O T j x)).comap Prod.fst,Mirror.info (O T j x)]
      (@Prod.fst (SampleSpace A × ℝ) (Site × ApertureTilt)) := Measurable.of_comap_le le_rfl
  have ht := (hm.comp (show Measurable[Mirror.info (O T j x)] (side (O T j x)) from
    Measurable.of_comap_le le_rfl)).comp he
  unfold Rich.info
  rw [MeasurableSpace.comap_comp]
  exact ht.comap_le

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem contains (j : ℕ) (k : Label) :
    (scheme hw (extra ξ hw)).ext j k ≤
      (Mirror.info (O T (Motion.earlier m j) (ctr j k))).comap Prod.fst := by
  refine sup_le ?_ (includes_new T _ _)
  exact (le_sup_left.trans (plain_exterior ξ hw j k)).trans
    (MeasurableSpace.comap_mono (includes_old T _ _))

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem paired (T : Model A) (R : ProbeRule A j x) (hj : 0 < j) (hn : A.N ≤ n) :
    Paired (Rich.Law T) (W₀ A) (O T j x) n (R.mult (W₀ A) hn) (R.comm (W₀ A) hn) := by
  have hb : BaseLaw (Rich.Law T) (Rich.raw A.g A.h T) (O T j x) (pullGrid (W₀ A) n) := by
    rw [grid_reader (W₀ A) hn]
    exact Rich.base A.g A.h T A.hj _ A.u j x
  have hf (t : Fin R.size) : Direction (Rich.Law T) (Rich.raw A.g A.h T)
      (O T j x) (pullGrid (W₀ A) n) (R.raw (W₀ A) t) (R.forward hn t) := by
    rw [grid_reader (W₀ A) hn]
    unfold ProbeRule.raw ProbeRule.forward ProbeRule.potential
    cases h : R.inner with
    | none => exact Rich.response_direction A.g A.h le_rfl T A.hj A.hu hj (R.near t) R.deep (probe hn)
    | some p =>
      exact Rich.detail_direction A.g A.h le_rfl T A.hj A.hu hj (R.near t)
        R.deep (R.inside _ h) (probe hn)
  have ht (t : Fin R.size) : Direction (Rich.Law T) (Rich.raw A.g A.h T)
      (O T j x) (pullGrid (W₀ A) n) (R.atom (W₀ A) t) (R.backward hn t) := by
    rw [grid_reader (W₀ A) hn]
    exact Rich.detail_direction A.g A.h le_rfl T A.hj A.hu hj (R.near t) R.start R.stop (probe hn)
  exact ⟨_,_,_,hb.pair hf ht R.coeff⟩

end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartExpandedPair

section PartExpandedTrial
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

open Soft Splines Center.Motion
namespace Expanded

variable {T : Model A} {m i j : ℕ} {k k' : Label} {x : Domain 4}

variable (ξ : Refined D T) (hw : Wide A.N m)

open Peres.Localization
variable {w : ℂ → ℝ} {f g F G : Raw (SampleSpace A) → ℝ}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
structure Approximation (T : Model A) (j : ℕ) (x : Domain 4) (w : ℂ → ℝ)
    (f g F G : Raw (SampleSpace A) → ℝ) where
  a : ∀ n, Entry (SampleSpace A) n
  r : ∀ n, Entry (SampleSpace A) n
  K : ℕ → SampleSpace A → ℝ
  pairs : ∀ᶠ n in atTop, Paired (Rich.Law T) (W₀ A) (O T j x) n (a n) (r n)
  estimate : ∀ᶠ n in atTop, Dominates (Rich.Law T) (W₀ A) w f g F G n (a n) (r n) (K n)
  small : Tendsto (fun n => ∫ v, K n v ∂Rich.Law T) atTop (𝓝 0)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
def radial (S : UniformRule (A := A) (Rich.Law T) (W₀ A) j x w f g F G) (hj : 0 < j) :
    Approximation T j x w f g F G where
  a := S.mult
  r := S.comm
  K := S.K
  pairs := by
    filter_upwards [eventually_ge_atTop A.N] with n hn
    rw [UniformRule.mult,UniformRule.comm,dite_eq_left hn,dite_eq_left hn]
    exact paired T (S.T n) hj hn
  estimate := by
    filter_upwards [eventually_ge_atTop A.N,S.estimate] with n hn he
    rw [UniformRule.mult,UniformRule.comm,dite_eq_left hn,dite_eq_left hn]
    exact he hn
  small := S.small

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
def Approximation.trial
    (S : Approximation T (Motion.earlier m j) (ctr j k) w f g F G)
    (hc : Continuous w) (hf : Signal (Rich.Law T) f) (hg : Signal (Rich.Law T) g)
    (hF : Signal (Rich.Law T) F) (hG : Signal (Rich.Law T) G) :
    Trial (Rich.Law T) (W₀ A) L ((scheme hw (extra ξ hw)).ext j k) w f g F G := by
  refine ⟨_,O T _ _,contains ξ hw j k,S.pairs.exists.choose_spec.le,hF,hG,?_⟩
  intro d hd hu
  have he : ∀ᶠ n : ℕ in atTop,
      let E := error (W₀ A) w d f g (joint F G d) n (S.a n) (S.r n)
      let ν := (mesh (Rich.Law T) (W₀ A) L n).toMeasure
      Integrable E ν ∧ 0 ≤ ∫ z, E z ∂ν ∧ (∫ z, E z ∂ν) ≤ ∫ v, S.K n v ∂Rich.Law T := by
    filter_upwards [S.pairs,S.estimate] with n hp ha
    exact ha.cost (A := A) T.preserve.measurable hp hc hf hg hF hG hd hu L
  exact ⟨S.a,S.r,S.pairs,he.mono fun _ h => h.1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds S.small
      (he.mono fun _ h => h.2.1) (he.mono fun _ h => h.2.2)⟩

end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartExpandedTrial

section PartExpandedBudget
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

open Soft Splines Center.Motion
namespace Expanded

variable {T : Model A} {m i j : ℕ} {k k' : Label} {x : Domain 4}

variable (ξ : Refined D T) (hw : Wide A.N m)

open Peres.Localization
variable {w : ℂ → ℝ} {f g F G : Raw (SampleSpace A) → ℝ}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
abbrev Variation (A : Setup) := Bool → ℕ → Label → Raw (SampleSpace A) → ℝ

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
def power (r : Variation A) (j : ℕ) (k : Label) (z : Raw (SampleSpace A)) :=
  r true j k z ^ 2 + r false j k z ^ 2

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
def sumPower (r : Variation A) (J : ℕ) (z : Raw (SampleSpace A)) :=
  ∑ j ∈ Finset.range J, ∑ k ∈ labelsAt j, power r j k z

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
structure Budget (T : Model A) (m : ℕ) (r : Variation A) where
  regular : ∀ c j k, Signal (Rich.Law T) (r c j k)
  support : ∀ c j k z, z.2.1.val ∉ Soft.region m j k → r c j k z = 0
  unused : ∀ c j k, k ∉ labelsAt j → ∀ z, r c j k z = 0
  H : ℕ → SampleSpace A → ℝ
  int : ∀ J, Integrable (H J) (Rich.Law T)
  pos : ∀ J, 0 ≤ᵐ[Rich.Law T] H J
  controls : ∀ J, ∀ᵐ v ∂Rich.Law T, ∀ (β : ℝ) (x : Site) (t : ApertureTilt),
    sumPower r J ((v,β),x,t) ≤ H J v
  C : ℝ
  hC : 0 < C
  bound : ∀ᶠ J in atTop, (∫ v, H J v ∂Rich.Law T) ≤ C * J

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem unmarked_dom : ξ.ext.ν.map atSample ≤ Rich.Law T := by
  have hl := Measure.map_mono_of_aemeasurable ξ.marginal measurable_fst.aemeasurable
  rw [Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,
    measure_univ,one_smul] at hl
  exact hl

namespace Budget
variable {r : Variation A} (V : Budget T m r)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem power_nonneg (r : Variation A) (j : ℕ) (k : Label) (z : Raw (SampleSpace A)) :
    0 ≤ power r j k z := add_nonneg (sq_nonneg _) (sq_nonneg _)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem at_level (j : ℕ) (z : Raw (SampleSpace A)) :
    0 ≤ ∑ k ∈ labelsAt j, power r j k z :=
  Finset.sum_nonneg fun k _ => power_nonneg r j k z

include V in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem le_total (j : ℕ) (k : Label) (z : Raw (SampleSpace A)) :
    power r j k z ≤ sumPower r (j+1) z := by
  have h : power r j k z ≤ ∑ l ∈ labelsAt j, power r j l z := by
    by_cases hk : k ∈ labelsAt j
    · exact Finset.single_le_sum (f := fun l => power r j l z)
        (fun l _ => power_nonneg r j l z) hk
    have hz : power r j k z = 0 := by simp [power,V.unused _ j k hk]
    rw [hz]
    exact at_level j z
  exact h.trans (Finset.single_le_sum (f := fun i => ∑ l ∈ labelsAt i, power r i l z)
    (fun i _ => at_level i z) (Finset.mem_range.mpr (Nat.lt_succ_self j)))

include V in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem dominates (J : ℕ) : ∀ᵐ z ∂ξ.ext.ν, sumPower r J z ≤ V.H J (atSample z) := by
  have hm : Measurable (@atSample (SampleSpace A)) := measurable_fst.fst
  filter_upwards [ae_of_ae_map hm.aemeasurable (ae_mono (unmarked_dom ξ) (V.controls J))]
    with z hz
  exact hz _ _ _

include V in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem integrable (j : ℕ) (k : Label) : Integrable (power r j k) ξ.ext.ν := by
  have hm : Measurable (@atSample (SampleSpace A)) := measurable_fst.fst
  have hi := ((V.int (j+1)).mono_measure (unmarked_dom ξ)).comp_measurable hm
  have hr (c) := (V.regular c j k).known.mono (Rotation.spatialInfo _ _).property le_rfl
  refine hi.mono' (((hr true).pow_const (2:ℕ)).add
    ((hr false).pow_const (2:ℕ))).aestronglyMeasurable ?_
  filter_upwards [V.dominates ξ (j+1)] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg (power_nonneg r j k z)]
  exact (V.le_total j k z).trans hz

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
def response : Response ξ.ext m where
  r := r
  measurable c j k := (V.regular c j k).known.mono (Rotation.spatialInfo _ _).property le_rfl
  support := V.support
  square := V.integrable ξ

end Budget
end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartExpandedBudget

section PartExpandedEnergy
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

open Soft Splines Center.Motion
namespace Expanded

variable {T : Model A} {m i j : ℕ} {k k' : Label} {x : Domain 4}

variable (ξ : Refined D T) (hw : Wide A.N m)

open Peres.Localization
variable {w : ℂ → ℝ} {f g F G : Raw (SampleSpace A) → ℝ}

namespace Budget
variable {r : Variation A} (V : Budget T m r)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem accumulated (J : ℕ) :
    (∑ j ∈ Finset.range J, (V.response ξ).total j) ≤ ∫ v, V.H J v ∂Rich.Law T := by
  have hm : Measurable (@atSample (SampleSpace A)) := measurable_fst.fst
  have hi := (V.int J).mono_measure (unmarked_dom ξ)
  have he (j : ℕ) : Integrable
      (fun z => ∑ k ∈ labelsAt j, power r j k z) ξ.ext.ν :=
    integrable_finsetSum _ (fun k _ => V.integrable ξ j k)
  have ht : Integrable (sumPower r J) ξ.ext.ν :=
    integrable_finsetSum _ (fun j _ => he j)
  have hb : (∑ j ∈ Finset.range J, (V.response ξ).total j) =
      ∫ z, sumPower r J z ∂ξ.ext.ν := by
    unfold sumPower
    erw [integral_finsetSum (Finset.range J) (fun j _ => he j)]
    exact Finset.sum_congr rfl fun j _ =>
      (integral_finsetSum (labelsAt j) (fun k _ => V.integrable ξ j k)).symm
  rw [hb]
  refine (integral_mono_ae ht (hi.comp_measurable hm) (V.dominates ξ J)).trans ?_
  exact (integral_map hm.aemeasurable hi.aestronglyMeasurable).symm.trans_le
    (integral_mono_measure (unmarked_dom ξ) (V.pos J) (V.int J))

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem energy : ∀ᶠ J in atTop, Transverse.block (V.response ξ).total J ≤ 2 * V.C := by
  have hd : Tendsto (fun J : ℕ => 2 * J) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  filter_upwards [hd.eventually V.bound,eventually_gt_atTop 0] with J hJ hpos
  have hi : Finset.Ico J (2*J) ⊆ Finset.range (2*J) :=
    fun _ hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have hp (j) : 0 ≤ (V.response ξ).total j :=
    Finset.sum_nonneg fun k _ => integral_nonneg (power_nonneg r j k)
  rw [Transverse.block, div_le_iff₀ (by positivity : 0 < (J:ℝ))]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hi (fun j _ _ => hp j)).trans
    ((V.accumulated ξ (2*J)).trans (hJ.trans ?_))
  push_cast
  exact le_of_eq (by ring)
end Budget
end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartExpandedEnergy

section PartExpandedData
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

open Soft Splines Center.Motion
namespace Expanded

variable {T : Model A} {m i j : ℕ} {k k' : Label} {x : Domain 4}

variable (ξ : Refined D T) (hw : Wide A.N m)

open Peres.Localization
variable {w : ℂ → ℝ} {f g F G : Raw (SampleSpace A) → ℝ}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
def retained (A : Setup) (m : ℕ) (c : Bool) (j : ℕ) (k : Label) (z : Raw (SampleSpace A)) :=
  Travel.retainedValue A.u c (z.1.1.1,z.1.2) m j z.2.1.val (Splines.center j k)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
structure Small (T : Model A) (m j : ℕ) (k : Label) (t : DiskTest (weight j k)) where
  left : Raw (SampleSpace A) → ℝ
  right : Raw (SampleSpace A) → ℝ
  a : Raw (SampleSpace A) → ℝ
  b : Raw (SampleSpace A) → ℝ
  first : Signal (Rich.Law T) left
  second : Signal (Rich.Law T) right
  sigA : Signal (Rich.Law T) a
  sigB : Signal (Rich.Law T) b
  test : Approximation T (Motion.earlier m j) (ctr j k) t.weight left right a b
  supp : ∀ z, z.2.1.val ∉ closedBall t.center t.radius → a z = 0

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
def Small.subtrial {t : DiskTest (weight j k)} (V : Small T m j k t) :
    Subtrial (Rich.Law T) (W₀ A) L ((scheme hw (extra ξ hw)).ext j k) t where
  left := V.left
  right := V.right
  a := V.a
  b := V.b
  first := V.first
  second := V.second
  T := V.test.trial ξ hw t.smooth.continuous V.first V.second V.sigA V.sigB
  supp := V.supp

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
structure Estimates (T : Model A) (m : ℕ) where
  r : Variation A
  budget : Budget T m r
  main : ∀ j, start m ≤ j → ∀ k ∈ labelsAt j,
    Approximation T (Motion.earlier m j) (ctr j k) (weight j k)
      (retained A m true j k) (retained A m false j k) (r true j k) (r false j k)
  sub : ∀ j, start m ≤ j → ∀ k ∈ labelsAt j, ∀ t : DiskTest (weight j k), Small T m j k t

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
def Estimates.data (V : Estimates T m) : ArrayData ξ m where
  wide := hw
  extra := extra ξ hw
  compatible := compatible ξ hw
  base_le := le_rfl
  seen := seen ξ hw
  response := V.budget.response ξ
  main j hj k hk := (V.main j hj k hk).trial ξ hw (weight_contDiff j k).continuous
    (window_signal ξ m true j k) (window_signal ξ m false j k)
    (V.budget.regular true j k) (V.budget.regular false j k)
  sub j hj k hk t := (V.sub j hj k hk t).subtrial ξ hw
  B := 2 * V.budget.C
  pos := mul_pos (by norm_num) V.budget.hC
  energy := V.budget.energy ξ

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
def Estimates.family (V : Estimates T m) (L : ℝ) : Family A L m where
  S := SampleSpace A
  law := Rich.Law T
  field := W₀ A
  preserve := T.preserve
  continuous := continuous_fst
  data _ _ ψ := ⟨V.data ψ hw⟩

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem reduce (h : ∀ T : Model A, ∃ᶠ m in atTop, Nonempty (Estimates T m)) :
    ¬ Peres.Problem := by
  obtain ⟨T⟩ := exists_model A
  apply Lift.reduce (A := A)
  intro L _
  exact ((h T).and_eventually (wide_eventually A.N)).mono
    fun _ e => e.1.elim fun V => ⟨V.family e.2 L⟩

end Expanded
end Lift
end Setup

open Setup.Lift.Expanded in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 850000 in
theorem refute_of_estimates
    (h : ∀ T : Model fixed, ∃ᶠ m in atTop, Nonempty (Estimates T m)) :
    ¬ Peres.Problem := Setup.Lift.Expanded.reduce h

end Smooth
end Peres.Direct
end
end PartExpandedData
end ArchiveAnalyticReduction

section ArchiveCommutatorReduction
section PartMarkDisks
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

open Soft Splines Center.Motion
namespace Expanded

variable {T : Model A} {m i j : ℕ} {k k' : Label} {x : Domain 4}

open Peres.Localization
variable {w : ℂ → ℝ} {f g F G : Raw (SampleSpace A) → ℝ}

open Center.Averaging
variable {a : ℝ} {t : Tag}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem clipped_center (hk : k ∈ labelsAt j) :
    dist (Splines.center j k) (ctr j k).val ≤ 27 * stepSize j := by
  obtain ⟨z,hz,hk'⟩ := (mem_relevant bounded).mp hk
  let v : Site := ⟨z,hz⟩
  have he := clip_dist 4 v.val (Splines.center j k)
  rw [clip_site] at he
  change dist z (ctr j k).val ≤ 2 * dist z (Splines.center j k) at he
  rw [div_eq_mul_inv,←inv_pow,←one_div] at hk'
  change dist z (Splines.center j k) ≤ 9 * stepSize j at hk'
  have ht := dist_triangle (Splines.center j k) z (ctr j k).val
  rw [dist_comm (Splines.center j k) z] at ht
  linarith only [hk',he,ht]

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem supported_weight (hw : Wide N m) (hj : start m ≤ j) (hk : k ∈ labelsAt j) :
    Weight N (Motion.earlier m j) (ctr j k) (weight j k) := by
  refine ⟨(weight_contDiff j k).of_le (by norm_num),fun y hy => ?_⟩
  have hp := dist_center_le (lt_of_le_of_ne (weight_nonneg j k y) (Ne.symm hy))
  rw [div_eq_mul_inv,←inv_pow,←one_div] at hp
  change dist y (Splines.center j k) ≤ 8 * stepSize j at hp
  have h₁ := magnified hw (show Motion.pad m ≤ j from (Nat.le_succ _).trans hj)
  linarith only [dist_triangle y (Splines.center j k) (ctr j k).val,
    clipped_center hk,hp,h₁,step_pos j]

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem supported_test (hw : Wide N m) (hj : start m ≤ j) (hk : k ∈ labelsAt j)
    (V : DiskTest (weight j k)) :
    Weight N (Motion.earlier m j) (ctr j k) V.weight := by
  refine ⟨V.smooth.of_le (by simp),fun y hy => ?_⟩
  have hp : 0 < weight j k y := V.inside (ball_subset_closedBall
    (V.supported (subset_tsupport _ hy)))
  exact (supported_weight hw hj hk).near _ hp.ne'

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def loc (n : ℕ) (q : Nodes n) := enter (GridMark.site n q)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem size_grid (n : ℕ) :
    (Fintype.card (Nodes n) : ℝ) ≤ 81 * ((2:ℝ)^24)^n := by
  rw [←Nat.card_eq_fintype_card]
  simp only [Nodes,Vertex,Axis,Nat.card_prod,Nat.card_fin,resolution]
  push_cast
  have he : (1:ℝ) ≤ 2^(12*n) := one_le_pow₀ (by norm_num)
  rw [←pow_mul,show 24*n = 12*n + 12*n by omega,pow_add]
  nlinarith [mul_self_le_mul_self (show (0:ℝ) ≤ 8*2^(12*n)+1 by positivity)
    (show (8:ℝ)*2^(12*n)+1 ≤ 9*2^(12*n) by linarith only [he])]

end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartMarkDisks

section PartMarkTest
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

open Soft Splines Center.Motion
namespace Expanded

variable {T : Model A} {m i j : ℕ} {k k' : Label} {x : Domain 4}

open Peres.Localization
variable {w : ℂ → ℝ} {f g F G : Raw (SampleSpace A) → ℝ}

open Center.Averaging
variable {a : ℝ} {t : Tag}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
structure Test (A : Setup) (j : ℕ) (x : Domain 4) (w : ℂ → ℝ) (t : Tag) (a : ℝ) : Prop where
  start : 0 < j
  fit : Weight A.N j x w
  pos : 0 < t.1
  small : width A.N t ≤ Shell.radius A.N j / 4

namespace Test
variable (T : Model A) (H : Test A j x w t a)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def rule (H : Test A j x w t a) (hn : A.N ≤ n) :
    Diagram A.N 40 A.h A.g.start A.u x j w a (width A.N t) A.M (loc n) hn :=
  Classical.choice (diagram A.g A.h (loc n) hn A.hl H.fit a (width A.N t) A.u)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def mult (H : Test A j x w t a) (n : ℕ) : Entry (SampleSpace A) n :=
  if hn : A.N ≤ n then entries A.g A.h (loc n) hn (H.rule hn) le_rfl T else 0

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def comm (H : Test A j x w t a) (n : ℕ) : Entry (SampleSpace A) n :=
  if hn : A.N ≤ n then Quadrature.adjust (H.rule hn).rows
    (forward A.g A.h le_rfl T A.u x j w a (Averaging.scale n) (width A.N t))
    (reverseRow A.g A.h le_rfl T A.u x j w a (Averaging.scale n) (width A.N t)) else 0

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def signal (_H : Test A j x w t a) (c : Bool) (z : Raw (SampleSpace A)) : ℝ :=
  rest A.N A.u x j a t c (enter z.2.1) z.1.1

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem late (A : Setup) (j : ℕ) :
    ∀ᶠ n in atTop, A.N ≤ n ∧ Averaging.scale n ≤ Shell.radius A.N j / 4 := by
  have ht := step_limit.eventually (gt_mem_nhds
    (div_pos (Shell.radius_pos A.N j) (by norm_num : (0:ℝ) < 4)))
  filter_upwards [eventually_ge_atTop A.N,ht] with n hn hv
  exact ⟨hn,(step_anti (show n ≤ 21*n by omega)).trans (le_of_lt hv)⟩

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem reader (hn : A.N ≤ n) :
    pullGrid (W₀ A) n = Shell.reader (Rich.originalRead A.N) (entry (loc n) hn) := by
  rw [grid_reader (W₀ A) hn]
  have he : probe hn = entry (loc n) hn := by
    funext q
    rw [probe,clip_site]
    rfl
  rw [he]

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem pairs : ∀ᶠ n in atTop, Paired (Rich.Law T) (W₀ A)
    (O T j x) n (H.mult T n) (H.comm T n) := by
  filter_upwards [late A j] with n hv
  obtain ⟨hn,hs⟩ := hv
  rw [mult,comm,dite_eq_left hn,dite_eq_left hn]
  unfold Paired
  rw [reader hn]
  exact ⟨_,_,_,grid_pair A.g A.h le_rfl T A.hj (loc n) hn A.hu H.start H.fit
    (width_pos _ _) hs H.small (H.rule hn)⟩

end Test
end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartMarkTest

section PartMarkSmall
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

open Soft Splines Center.Motion
namespace Expanded

variable {T : Model A} {m i j : ℕ} {k k' : Label} {x : Domain 4}

open Peres.Localization
variable {w : ℂ → ℝ} {f g F G : Raw (SampleSpace A) → ℝ}

open Center.Averaging
variable {a : ℝ} {t : Tag}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
abbrev ErrorField (Ω : Type) := ∀ n : ℕ, Ω → Nodes n → ℝ → ApertureTilt → ℝ

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def Covers (μ : Measure Ω) (R : ErrorField Ω) (n : ℕ) (H : Ω → ℝ) :=
  Integrable H μ ∧ (∀ v, 0 ≤ H v) ∧ ∀ᵐ v ∂μ, ∀ q β θ, R n v q β θ ≤ H v

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def Negligible (μ : Measure Ω) (R : ErrorField Ω) :=
  ∃ H : ℕ → Ω → ℝ, (∀ᶠ n in atTop, Covers μ R n (H n)) ∧
    Tendsto (fun n => ∫ v, H n v ∂μ) atTop (𝓝 0)

namespace Negligible
variable {R S : ErrorField Ω}

omit [IsProbabilityMeasure μ] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem of_bound {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, ∃ H, Covers μ R n H ∧ (∫ v, H v ∂μ) ≤ f n) :
    Negligible μ R := by
  classical
  let H (n : ℕ) := Classical.epsilon (fun H => Covers μ R n H ∧ (∫ v, H v ∂μ) ≤ f n)
  have he : ∀ᶠ n in atTop, Covers μ R n (H n) ∧ (∫ v, H n v ∂μ) ≤ f n :=
    hr.mono fun _ h => Classical.epsilon_spec h
  exact ⟨H,he.mono fun _ h => h.1,tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hf (he.mono fun _ h => integral_nonneg h.1.2.1) (he.mono fun _ h => h.2)⟩

omit [IsProbabilityMeasure μ] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem add (hR : Negligible μ R) (hS : Negligible μ S) :
    Negligible μ (fun n v q β θ => R n v q β θ + S n v q β θ) := by
  obtain ⟨H,hH,hh⟩ := hR
  obtain ⟨K,hK,hk⟩ := hS
  refine ⟨fun n v => H n v + K n v,?_,?_⟩
  · filter_upwards [hH,hK] with n hn kn
    refine ⟨hn.1.add kn.1,fun v => add_nonneg (hn.2.1 v) (kn.2.1 v),?_⟩
    filter_upwards [hn.2.2,kn.2.2] with v hv kv
    exact fun q β θ => add_le_add (hv q β θ) (kv q β θ)
  · have he := hh.add hk
    rw [add_zero] at he
    exact he.congr' ((hH.and hK).mono fun n e => (integral_add e.1.1 e.2.1).symm)

omit [IsProbabilityMeasure μ] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem twice (hr : Negligible μ R) :
    Negligible μ (fun n v q β θ => 2 * R n v q β θ) := by
  simp only [two_mul]
  exact hr.add hr

end Negligible
end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartMarkSmall

section PartMarkMultiply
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

open Soft Splines Center.Motion
namespace Expanded

variable {T : Model A} {m i j : ℕ} {k k' : Label} {x : Domain 4}

open Peres.Localization
variable {w : ℂ → ℝ} {f g F G : Raw (SampleSpace A) → ℝ}

open Center.Averaging
variable {a : ℝ} {t : Tag}

namespace Test
variable (T : Model A) (H : Test A j x w t a)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def principal (c : Bool) : ErrorField (SampleSpace A) :=
  fun n v q β θ => |w (GridMark.site n q).val *
    (pullGrid (W₀ A) n (c,q) v - H.signal c ((v,β),GridMark.site n q,θ)) -
      H.mult T n (c,q) v|

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def difference (c : Bool) (R : Raw (SampleSpace A) → ℝ) : ErrorField (SampleSpace A) :=
  fun n v q β θ => |H.comm T n (c,q) v - R ((v,β),GridMark.site n q,θ)|

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem principal_small (c : Bool) : Negligible (Rich.Law T) (H.principal T c) := by
  obtain ⟨L,hL⟩ := H.fit.regular
  let K := Averaging.budget A.g A.h T A.u x j a t c A.M L
  apply Negligible.of_bound (Averaging.small_error K 81 ((2:ℝ)^24))
  filter_upwards [late A j] with n hn
  obtain ⟨hn,hs⟩ := hn
  obtain ⟨E,hi,hp,he,hb⟩ :=
    Averaging.uniform A.g A.h le_rfl T (loc n) hn (H.rule hn) (by norm_num : (1:ℝ) ≤ 81)
      (by norm_num : (1:ℝ) ≤ 2^24) (size_grid n) A.hl H.fit hL H.pos hs H.small c
  refine ⟨E,⟨hi,hp,?_⟩,hb⟩
  filter_upwards [he] with v hv
  intro q β θ
  rw [principal,mult,dite_eq_left hn,reader hn]
  exact hv q

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def approximation
    (hF : Negligible (Rich.Law T) (H.difference T true F))
    (hG : Negligible (Rich.Law T) (H.difference T false G)) :
    Approximation T j x w (H.signal true) (H.signal false) F G := by
  let R := ((H.principal_small T false).add (H.principal_small T true)).add (hF.add hG).twice
  let K := R.choose
  refine ⟨H.mult T,H.comm T,K,H.pairs T,?_,R.choose_spec.2⟩
  filter_upwards [R.choose_spec.1] with n hn
  refine ⟨hn.1,Eventually.of_forall hn.2.1,?_⟩
  filter_upwards [hn.2.2] with v hv
  exact fun β q θ => hv q β θ

end Test
end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartMarkMultiply

section PartMarkWeights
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

open Soft Splines Center.Motion
namespace Expanded

variable {T : Model A} {m i j : ℕ} {k k' : Label} {x : Domain 4}

open Peres.Localization
variable {w : ℂ → ℝ} {f g F G : Raw (SampleSpace A) → ℝ}

open Center.Averaging
variable {a : ℝ} {t : Tag}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem early_pos (hj : start m ≤ j) : 0 < Motion.earlier m j := by
  unfold Motion.earlier
  unfold Soft.start at hj
  omega

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem primary (hw : Wide A.N m) (hj : start m ≤ j) (hk : k ∈ labelsAt j) :
    Test A (Motion.earlier m j) (ctr j k) (weight j k) (Shell.inside (Motion.earlier m j)) 1 :=
  ⟨early_pos hj,supported_weight hw hj hk,by simp [Shell.inside],Shell.tiny le_rfl _⟩

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem secondary (hw : Wide A.N m) (hj : start m ≤ j) (hk : k ∈ labelsAt j)
    (V : DiskTest (weight j k)) (ht : Motion.earlier m j + 2 ≤ t.1) :
    Test A (Motion.earlier m j) (ctr j k) V.weight t 0 :=
  ⟨early_pos hj,supported_test hw hj hk V,by omega,Shell.tiny ht _⟩

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem primary_signal (hw : Wide A.N m) (hj : start m ≤ j) (hk : k ∈ labelsAt j)
    (c : Bool) : (primary hw hj hk).signal c = retained A m c j k := by
  ext z
  unfold Test.signal Averaging.rest pin retained Travel.retainedValue Shell.retained Shell.anchor
  rw [clip_site,one_smul,Pi.sub_apply,Pi.sub_apply,Pi.add_apply,Pi.sub_apply]
  have he (y z t : ℝ) : y - (z - t) = t + (y-z) := by ring
  exact he _ _ _

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem zero_signal (T : Model A) (H : Test A j x w t 0) (c : Bool) :
    Signal (Rich.Law T) (H.signal c) := by
  have he : H.signal c = fun z : Raw (SampleSpace A) =>
      Center.sensor (W₀ A z.1.1) c (clip 4 z.2.1.val) t := by
    funext z
    rw [Test.signal,Averaging.rest,pin,zero_smul,sub_zero,clip_site]
    rfl
  rw [he]
  exact Signal.sensorAt (A := A) T.preserve c t

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem buffer {w : ℂ → ℝ} (V : DiskTest w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, V.weight y ≠ 0 → dist y V.center + δ ≤ V.radius := by
  by_cases h : (tsupport V.weight).Nonempty
  · obtain ⟨z,hz,hmax⟩ := V.compact.exists_isMaxOn h
      (continuous_id.dist (continuous_const (y := V.center))).continuousOn
    have hu := Metric.mem_ball.mp (V.supported hz)
    refine ⟨V.radius - dist z V.center,sub_pos.mpr hu,fun y hy => ?_⟩
    have ht : dist y V.center ≤ dist z V.center := hmax (subset_tsupport _ hy)
    linarith
  exact ⟨1,one_pos,fun y hy => (h ⟨y,subset_tsupport _ hy⟩).elim⟩

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem fits_disk (N j : ℕ) {w : ℂ → ℝ} (V : DiskTest w) :
    ∃ t : Tag, j+2 ≤ t.1 ∧ ∀ y, V.weight y ≠ 0 →
      dist y V.center + width N t ≤ V.radius := by
  obtain ⟨δ,hδ,he⟩ := buffer V
  obtain ⟨l,hl,hk⟩ :=
    ((eventually_ge_atTop (j+2)).and (step_limit.eventually (gt_mem_nhds hδ))).exists
  have h : width N (l,false) ≤ stepSize l := by
    have hh := step_anti (Nat.zero_le N)
    rw [show stepSize 0 = 1 by simp [stepSize]] at hh
    simp only [Center.width,Center.factor,Bool.false_eq_true,ite_false,mul_one]
    exact mul_le_of_le_one_right (step_pos _).le hh
  exact ⟨(l,false),hl,fun y hy => (add_le_add le_rfl (h.trans (le_of_lt hk))).trans (he y hy)⟩

end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartMarkWeights

section PartMarkReduction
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

open Soft Splines Center.Motion
namespace Expanded

variable {T : Model A} {m i j : ℕ} {k k' : Label} {x : Domain 4}

open Peres.Localization
variable {w : ℂ → ℝ} {f g F G : Raw (SampleSpace A) → ℝ}

open Center.Averaging
variable {a : ℝ} {t : Tag}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
structure Minor (T : Model A) (H : Test A j x w t 0) (z : ℂ) (r : ℝ) where
  R : Bool → Raw (SampleSpace A) → ℝ
  regular : ∀ c, Signal (Rich.Law T) (R c)
  supported : ∀ u, u.2.1.val ∉ closedBall z r → R true u = 0
  limit : ∀ c, Negligible (Rich.Law T) (H.difference T c (R c))

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
structure Corrections (T : Model A) (m : ℕ) (hw : Wide A.N m) where
  r : Variation A
  budget : Budget T m r
  main : ∀ j (hj : start m ≤ j) k (hk : k ∈ labelsAt j) c,
    Negligible (Rich.Law T) ((primary hw hj hk).difference T c (r c j k))
  sub : ∀ j (hj : start m ≤ j) k (hk : k ∈ labelsAt j) (V : DiskTest (weight j k)),
    ∀ t : Tag, ∀ ht : Motion.earlier m j + 2 ≤ t.1,
    (∀ y, V.weight y ≠ 0 → dist y V.center + width A.N t ≤ V.radius) →
    Nonempty (Minor T (secondary hw hj hk V ht) V.center V.radius)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def Corrections.estimates {hw : Wide A.N m} (C : Corrections T m hw) : Estimates T m where
  r := C.r
  budget := C.budget
  main j hj k hk := by
    have H := (primary hw hj hk).approximation T (C.main j hj k hk true) (C.main j hj k hk false)
    rw [primary_signal hw hj hk true,primary_signal hw hj hk false] at H
    exact H
  sub j hj k hk V := by
    let fit := fits_disk A.N (Motion.earlier m j) V
    let H := secondary hw hj hk V fit.choose_spec.1
    let M := Classical.choice (C.sub j hj k hk V fit.choose fit.choose_spec.1 fit.choose_spec.2)
    exact ⟨H.signal true,H.signal false,M.R true,M.R false,
      zero_signal T H true,zero_signal T H false,M.regular true,M.regular false,
      H.approximation T (M.limit true) (M.limit false),M.supported⟩

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def CommutatorGoal (A : Setup) : Prop :=
  ∀ T : Model A, ∃ᶠ m in atTop, ∀ hw : Wide A.N m, Nonempty (Corrections T m hw)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem reduce_correction (h : CommutatorGoal A) : ¬ Peres.Problem := by
  apply reduce (A := A)
  intro T
  exact ((h T).and_eventually (wide_eventually A.N)).mono fun _ e =>
    (e.1 e.2).elim fun C => ⟨C.estimates⟩

end Expanded
end Lift
end Setup

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem refute_of_commutators (h : Setup.Lift.Expanded.CommutatorGoal fixed) :
    ¬ Peres.Problem := Setup.Lift.Expanded.reduce_correction h

end Smooth
end Peres.Direct
end
end PartMarkReduction
end ArchiveCommutatorReduction
