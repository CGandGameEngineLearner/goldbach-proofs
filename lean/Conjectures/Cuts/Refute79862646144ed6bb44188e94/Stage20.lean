import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage19
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage18

section ArchiveContinuousCorrection
section PartPatchEdges
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

namespace Patch
variable {R K L t : ℝ} {f v : ℂ → ℝ} {z : ℂ}

variable {S D E δ : ℝ} {F G : ℂ → ℂ → ℝ}
open Rich Metric

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
variable {U V : ℕ → ℂ → ℂ → ℝ} {a₁ a₂ : ℝ} {X₁ X₂ : Ω → ℝ}

variable {f₁ f₂ : ℂ → ℝ} {Y₁ Y₂ : Rich.Space N → ℝ}

open Envelope
variable {A : Set ℂ}

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
abbrev Edge (n : ℕ) := ↥(nodes 4 (n+1)) × ↥(nodes 4 n)

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem edge_count (n : ℕ) : (Fintype.card (Edge n) : ℝ) ≤ 26244 * 16^n := by
  have hn (k : ℕ) : (Fintype.card ↥(nodes 4 k) : ℝ) ≤ 81*4^k := by
    rw [Fintype.card_coe]
    refine (nodes_card 4 k).trans_eq ?_
    rw [pow_mul];norm_num
  rw [Fintype.card_prod,Nat.cast_mul]
  refine (mul_le_mul (hn (n+1)) (hn n) (by positivity) (by positivity)).trans_eq ?_
  rw [pow_succ,show (16:ℝ) = 4^2 by norm_num,←pow_mul,mul_comm 2 n,pow_mul]
  ring

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def edge (U : ℕ → ℂ → ℂ → ℝ) (c : Bool) (n : ℕ) (e : Edge n) :=
  if dist e.1.val.val e.2.val.val ≤ 6*stepSize n then
    block g h hb T U c (n+1) e.1.val.val - block g h hb T U c n e.2.val.val
  else 0

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def fee (hf : Series R t K U) (c : Bool) (n : ℕ) :
    Envelope.Bound (Rich.Law T) (edge g h hb T U c n)
      (ceiling (coeff R K+1) 26244 16 shrinkRatio n) := by
  apply costs g h T (by norm_num) (by norm_num) (coeff_nn hf.pos K) (edge_count n)
  · intro e
    unfold edge
    split
    · exact (block_combo g h hb T _ _ _ _).sub (block_combo g h hb T _ _ _ _)
    · exact Combo.zero _
  · intro e
    unfold edge
    split
    · rename_i he
      exact short_var g h hb T hf c (Nat.le_succ n) _ _ he
    · rw [variance_zero]
      exact mul_nonneg (coeff_nn hf.pos _) (step_strict _).le

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def seen (U : ℕ → ℂ → ℂ → ℝ) (c : Bool) (n : ℕ) (p : Domain 4) :=
  block g h hb T U c n (snap n p).val

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem seen_zero (U : ℕ → ℂ → ℂ → ℝ) (c : Bool) (p : Domain 4) (z : Rich.Space N) :
    seen g h hb T U c 0 p z = 0 := by simp [seen,block]

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem seen_meas (U : ℕ → ℂ → ℂ → ℝ) (c : Bool) (n : ℕ) (p : Domain 4) :
    Measurable (seen g h hb T U c n p) :=
  (block_combo g h hb T _ _ _ _).measurable (fun _ => pick_meas T.process.meas _ _)

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem seen_steps (hf : Series R t K U) (c : Bool) (z : Rich.Space N) :
    Nearby (seen g h hb T U c) (fun n => (fee g h hb T hf c n).cost) z := by
  intro n p q hpq
  let e : Edge n := (⟨_,snap_mem (n+1) p⟩,⟨_,snap_mem n q⟩)
  have he : dist (snap (n+1) p).val (snap n q).val ≤ 6*stepSize n := by
    refine (dist_triangle4 _ p.val q.val _).trans ?_
    change dist p.val q.val ≤ stepSize n at hpq
    have hh := snap_dist (n+1) p
    rw [step_next] at hh
    rw [dist_comm _ p.val]
    linarith only [hh,hpq,snap_dist n q,step_strict n]
  have hl := (fee g h hb T hf c n).le z e
  rw [edge,ite_eq_left he,Pi.sub_apply] at hl
  rw [Real.dist_eq]
  exact hl

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchEdges

section PartPatchBuild
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

namespace Patch
variable {R K L t : ℝ} {f v : ℂ → ℝ} {z : ℂ}

variable {S D E δ : ℝ} {F G : ℂ → ℂ → ℝ}
open Rich Metric

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
variable {U V : ℕ → ℂ → ℂ → ℝ} {a₁ a₂ : ℝ} {X₁ X₂ : Ω → ℝ}

variable {f₁ f₂ : ℂ → ℝ} {Y₁ Y₂ : Rich.Space N → ℝ}

open Envelope
variable {A : Set ℂ}

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def Within (U : ℕ → ℂ → ℂ → ℝ) (A : Set ℂ) : Prop :=
  ∀ n p, p ∉ A → ∀ z, U n p z = 0

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem block_zero (hf : Series R t K U) (ha : Within U A) (c : Bool)
    (n : ℕ) (p : ℂ) (hp : p ∉ A) :
    block g h hb T U c n p =ᵐ[Rich.Law T] 0 := by
  have he (l : ℕ) : force g h hb T (U l p) c =ᵐ[Rich.Law T] 0 := by
    apply same g h T _ _ (force_combo g h hb T _ _) (Combo.zero _)
    intro q d
    rw [force_cov g h hb T q ((hf.pieces l).smooth p)]
    simp [effect,ha l p hp]
  filter_upwards [ae_all_iff.mpr he] with z hz
  simp only [block,Finset.sum_apply,Pi.zero_apply] at *
  exact sum_eq_zero fun l _ => hz l

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem seen_out (hf : Series R t K U) (ha : Within U A) (hA : IsClosed A) (c : Bool) :
    ∀ᵐ z ∂Rich.Law T, ∀ p : Domain 4, p.val ∉ A → ∀ᶠ n in atTop, seen g h hb T U c n p z = 0 := by
  have hh (n : ℕ) :
      ∀ᵐ z ∂Rich.Law T, ∀ p : ↥(nodes 4 n), p.val.val ∉ A →
        block g h hb T U c n p.val.val z = 0 := by
    refine ae_all_iff.mpr fun p => ?_
    by_cases hp : p.val.val ∈ A
    · simp [hp]
    filter_upwards [block_zero g h hb T hf ha c n _ hp] with z hz
    exact fun _ => hz
  filter_upwards [ae_all_iff.mpr hh] with z hz
  intro p hp
  have ht : Tendsto (fun n => (snap n p).val) atTop (𝓝 p.val) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [step_limit.eventually_lt_const (show 0 < ε/2 by positivity)] with n hn
    rw [dist_comm]
    exact (snap_dist n p).trans_lt (by linarith)
  filter_upwards [ht (hA.isOpen_compl.mem_nhds hp)] with n hn
  exact hz n ⟨_,snap_mem n p⟩ hn

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem build (hf : Series R t K U) (ha : Within U A) (hA : IsClosed A) (c : Bool) :
    Nonempty (Version (Rich.Law T) A (seen g h hb T U c)) := by
  let F := fee g h hb T hf c
  have hh : Account (Rich.Law T) (fun n => (F n).cost) :=
    Account.of_bound (fun n => (F n).int) (fun n => (F n).pos)
      (fun n => (F n).bill) (summable_ceiling _ _ _)
  exact Envelope.create hh (seen_meas g h hb T U c)
    (seen_steps g h hb T hf c) (seen_out g h hb T hf ha hA c)

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchBuild

section PartPatchSupport
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

namespace Patch
variable {R K L t : ℝ} {f v : ℂ → ℝ} {z : ℂ}

variable {S D E δ : ℝ} {F G : ℂ → ℂ → ℝ}
open Rich Metric

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
variable {U V : ℕ → ℂ → ℂ → ℝ} {a₁ a₂ : ℝ} {X₁ X₂ : Ω → ℝ}

variable {f₁ f₂ : ℂ → ℝ} {Y₁ Y₂ : Rich.Space N → ℝ}

open Envelope
variable {A : Set ℂ}

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem within_disk {p : ℂ} (hs : 0 < s)
    (hw : ∀ z, w z ≠ 0 → dist z p + s ≤ r)
    (hv : ∀ z, v z ≠ 0 → dist z p ≤ r) :
    Within (term w v s) (closedBall p r) := by
  intro n y hy z
  have hh : r < dist y p := lt_of_not_ge hy
  have he : w y = 0 := by_contra fun h => by linarith [hw y h]
  cases n with
  | zero =>
    have hd : v y = 0 := by_contra fun h => hy (hv y h)
    simp [term,low,hd,he]
  | succ n =>
    rw [term]
    by_contra hn
    have hc := cut_near (mul_pos hs (step_strict n)) y z hn
    have hd : w z ≠ 0 := fun h => hn (by simp [cut,h,he])
    rw [dist_comm] at hc
    linarith only [hh,hc,hw z hd,dist_triangle y z p,
      mul_le_of_le_one_right hs.le (step_small n)]

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem within_main (hw : Weight N j x w) (hs : 0 < s)
    (hR : s ≤ Shell.radius N j/4) (u a : ℝ) :
    Within (term w (offset N u x j a) s) (closedBall x.val (Shell.radius N j)) := by
  refine within_disk hs (fun z hz => ?_) (fun z hz => ?_)
  · linarith [hw.near z hz]
  · exact base_near N u x j z (right_ne_zero_of_mul hz)

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem within_minor {p : ℂ} (hs : 0 < s) (hw : ∀ z, w z ≠ 0 → dist z p + s ≤ r)
    (N : ℕ) (u : ℝ) (x : Domain 4) (j : ℕ) :
    Within (term w (offset N u x j 0) s) (closedBall p r) := by
  exact within_disk hs hw fun z hz => (hz (by simp [offset])).elim

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem construct (hW : Weight N j x w) (hs : 0 < s) (hR : s ≤ Shell.radius N j/4)
    (ha : Within (term w (offset N u x j a) s) A) (hA : IsClosed A) (c : Bool) :
    Nonempty (Version (Rich.Law T) A (seen g h hb T (term w (offset N u x j a) s) c)) := by
  have hp := Shell.radius_pos N j
  obtain ⟨K,hK⟩ := compact_shape hW.smooth hW.bump.compact hp
  have ht : s/Shell.radius N j ≤ 1/4 :=
    (div_le_iff₀ hp).mpr (by linarith)
  exact build g h hb T (series h hW hK u a (div_pos hs hp) ht
    (mul_div_cancel₀ _ hp.ne').symm) ha hA c

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchSupport
end ArchiveContinuousCorrection

section ArchiveEnergyReduction
section PartPatchSignal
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

open Center.Averaging.Patch
variable {c : Bool} {S : Set ℂ}

variable {X : ℕ → Domain 4 → Ω → ℝ}
namespace Test
variable (T : Model A) (H : Test A j x w t a)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def path (V : Envelope.Version μ S X) (z : Raw Ω) := V.value z.1.1 (enter z.2.1)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem enter_continuous : Continuous enter :=
  continuous_subtype_val.subtype_mk _

omit [IsProbabilityMeasure μ] in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem path_signal (V : Envelope.Version μ S X) (h₀ : ∀ p z, X 0 p z = 0) :
    Signal μ (path V) := by
  have hp : MeasurePreserving Prod.fst (μ.prod apertureLaw) μ := measurePreserving_fst
  have hm : Measurable[spatial Ω] (fun z : Raw Ω => (z.1,z.2.1)) :=
    Measurable.of_comap_le le_rfl
  refine ⟨⟨fun k => (V.meas (enter k.1)).comp measurable_fst,
    fun v => (V.cont v.1).comp (enter_continuous.comp continuous_fst),
    ⟨_,hp.integrable_comp_of_integrable (V.int 0),?_⟩⟩,
    V.joint.comp ((enter_continuous.measurable.comp hm.snd).prodMk hm.fst.fst)⟩
  exact (hp.quasiMeasurePreserving.ae (V.cap h₀)).mono fun _ hv _ => hv _

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def pieces (A : Setup) (j : ℕ) (x : Domain 4) (w : ℂ → ℝ) (t : Tag) (a : ℝ) :=
  Patch.term w (Patch.offset A.N A.u x j a) (width A.N t)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
abbrev Choice (j : ℕ) (x : Domain 4) (w : ℂ → ℝ) (t : Tag) (a : ℝ)
    (S : Set ℂ) (c : Bool) :=
  Envelope.Version (Rich.Law T) S
    (Patch.seen A.g A.h le_rfl T (pieces A j x w t a) c)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem regular (V : Choice T j x w t a S c) : Signal (Rich.Law T) (path V) :=
  path_signal V (Patch.seen_zero A.g A.h le_rfl T _ _)

include H in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem possible (hs : Patch.Within (pieces A j x w t a) S) (hS : IsClosed S) (c : Bool) :
    Nonempty (Choice T j x w t a S c) :=
  Patch.construct A.g A.h le_rfl T H.fit (width_pos _ _) H.small hs hS c

include H in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem cost_exists :
    ∃ (K t' : ℝ), Patch.Series (Shell.radius A.N j) t' K (pieces A j x w t a) := by
  have hp := Shell.radius_pos A.N j
  obtain ⟨K,hK⟩ := compact_shape H.fit.smooth H.fit.bump.compact hp
  have ht : width A.N t/Shell.radius A.N j ≤ 1/4 :=
    (div_le_iff₀ hp).mpr (by linarith [H.small])
  exact ⟨_,_,Patch.series A.h H.fit hK A.u a (div_pos (width_pos _ _) hp) ht
    (mul_div_cancel₀ _ hp.ne').symm⟩

end Test
end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartPatchSignal

section PartPatchNegligible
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

open Center.Averaging.Patch
variable {c : Bool} {S : Set ℂ}

variable {X : ℕ → Domain 4 → Ω → ℝ}
namespace Test
variable (T : Model A) (H : Test A j x w t a)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem negligible {l : ℕ} (H : Test A j x w (l,false) a)
    (V : Choice T j x w (l,false) a S c) :
    Negligible (Rich.Law T) (H.difference T c (path V)) := by
  obtain ⟨K,t',hf⟩ := H.cost_exists
  have he := Envelope.decay (Patch.coeff (Shell.radius A.N j) K+1)
    81 ((2:ℝ)^24) shrink_pos.le shrink_lt
  have hl := he.add V.bill
  rw [zero_add] at hl
  apply Negligible.of_bound hl
  filter_upwards [eventually_ge_atTop A.N,Patch.length_late A.N l] with n hn hm
  let G := Patch.grid_cost A.g A.h le_rfl T (by norm_num : (1:ℝ) ≤ 81)
    (by norm_num : (1:ℝ) ≤ 2^24) (size_grid n) hf c (loc n) (H.rule hn).rows
    (hm.1.trans (Nat.le_succ _))
  have hg (q : Nodes n) := Patch.rows_eq A.g A.h le_rfl T A.hj (H.rule hn).rows
    H.fit (width_pos _ _) H.small hm.2 A.u a q c
  refine ⟨fun v => G.cost v + V.cost n v,
    ⟨G.int.add (V.int n),fun v => add_nonneg (G.pos v) (V.pos n v),?_⟩,?_⟩
  · filter_upwards [ae_all_iff.mpr hg,V.error] with v hv hE
    intro q β θ
    rw [difference,comm,dite_eq_left hn,hv q]
    have hh := G.le v q
    have hu := hE n (loc n q)
    exact (abs_sub_le _ _ _).trans (add_le_add hh hu)
  · rw [integral_add G.int (V.int n)]
    exact add_le_add_left G.bill _

end Test
end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartPatchNegligible

section PartPatchMinor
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

open Center.Averaging.Patch
variable {c : Bool} {S : Set ℂ}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem fits_dyadic (N j : ℕ) {w : ℂ → ℝ} (V : DiskTest w) :
    ∃ l : ℕ, j+2 ≤ l ∧ ∀ y, V.weight y ≠ 0 →
      dist y V.center + width N (l,false) ≤ V.radius := by
  obtain ⟨δ,hδ,he⟩ := buffer V
  obtain ⟨l,hl,hk⟩ :=
    ((eventually_ge_atTop (j+2)).and (step_limit.eventually (gt_mem_nhds hδ))).exists
  have h : width N (l,false) ≤ stepSize l := by
    have hh := step_anti (Nat.zero_le N)
    rw [show stepSize 0 = 1 by simp [stepSize]] at hh
    simp only [Center.width,Center.factor,Bool.false_eq_true,ite_false,mul_one]
    exact mul_le_of_le_one_right (step_pos _).le hh
  exact ⟨l,hl,fun y hy => (add_le_add le_rfl (h.trans (le_of_lt hk))).trans (he y hy)⟩

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def small (T : Model A) (hw : Wide A.N m) (hj : start m ≤ j) (hk : k ∈ labelsAt j)
    (V : DiskTest (weight j k)) : Small T m j k V := by
  let fit := fits_dyadic A.N (Motion.earlier m j) V
  let H := secondary (t := (fit.choose,false)) hw hj hk V fit.choose_spec.1
  let hs := Patch.within_minor (width_pos A.N (fit.choose,false)) fit.choose_spec.2
    A.N A.u (ctr j k) (Motion.earlier m j)
  let R (c : Bool) := Classical.choice (H.possible T hs isClosed_closedBall c)
  exact ⟨H.signal true,H.signal false,Test.path (R true),Test.path (R false),
    zero_signal T H true,zero_signal T H false,Test.regular T (R true),Test.regular T (R false),
    H.approximation T (H.negligible T (R true)) (H.negligible T (R false)),
    fun z hz => (R true).zero z.1.1 (enter z.2.1) hz⟩

namespace Main
variable (T : Model A) (hw : Wide A.N m)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def disk (N m j : ℕ) (k : Label) :=
  closedBall (ctr j k).val (Shell.radius N (Motion.earlier m j))

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def spread (N m : ℕ) := (2:ℝ)^Motion.pad m * stepSize N

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem spread_pos (N m : ℕ) : 0 < spread N m := by
  unfold spread; exact mul_pos (by positivity) (step_pos _)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem radius_eq (N : ℕ) (hj : start m ≤ j) :
    Shell.radius N (Motion.earlier m j) = spread N m * stepSize j := by
  have hh : Motion.pad m ≤ j := (Nat.le_succ _).trans hj
  have he : stepSize j = stepSize (Motion.earlier m j) * stepSize (Motion.pad m) := by
    rw [stepSize,stepSize,stepSize,←pow_add,Motion.earlier,Nat.sub_add_cancel hh]
  rw [Shell.radius,spread,he,show stepSize (Motion.pad m) = (2^Motion.pad m:ℝ)⁻¹ by rw [stepSize,one_div,inv_pow]]
  field_simp

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem contained (hN : 0 < N) (hw : Wide N m)
    (hj : start m ≤ j) (hk : k ∈ labelsAt j) : disk N m j k ⊆ Soft.region m j k := by
  intro z hz
  change dist z (ctr j k).val ≤ Shell.radius N (Motion.earlier m j) at hz
  rw [Soft.region,mem_closedBall,div_eq_mul_inv,←inv_pow,←one_div]
  change dist z (Splines.center j k) ≤ 2^Motion.pad m * stepSize j
  have ha := magnified hw (show Motion.pad m ≤ j from (Nat.le_succ _).trans hj)
  have he : Shell.radius N (Motion.earlier m j) ≤ (2:ℝ)^Motion.pad m * stepSize j / 2 := by
    have hu : stepSize N ≤ 1/2 := by simpa [stepSize] using step_anti (show 1 ≤ N from hN)
    rw [radius_eq _ hj,spread,mul_right_comm]
    exact (mul_le_mul_of_nonneg_left hu
      (mul_nonneg (by positivity) (step_pos _).le)).trans_eq (by ring)
  have ht := clipped_center hk
  rw [dist_comm] at ht
  linarith only [ha,he,hz,ht,step_pos j,dist_triangle z (ctr j k).val (Splines.center j k)]

end Main
end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartPatchMinor

section PartPatchChoice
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

open Center.Averaging.Patch
variable {c : Bool} {S : Set ℂ}

namespace Main
variable (T : Model A) (hw : Wide A.N m)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
abbrev Family (A : Setup) (m j : ℕ) (k : Label) :=
  Test.pieces A (Motion.earlier m j) (ctr j k) (weight j k)
    (Shell.inside (Motion.earlier m j)) 1

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
abbrev VersionAt (m j : ℕ) (k : Label) (c : Bool) :=
  Test.Choice T (Motion.earlier m j) (ctr j k) (weight j k)
    (Shell.inside (Motion.earlier m j)) 1 (disk A.N m j k) c

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def chosen (hw : Wide A.N m) (hj : start m ≤ j) (hk : k ∈ labelsAt j) (c : Bool) :
    VersionAt T m j k c :=
  let H := primary hw hj hk
  let hs := Patch.within_main H.fit (width_pos _ _) H.small A.u 1
  Classical.choice (H.possible T hs isClosed_closedBall c)

open scoped Classical in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def r (hw : Wide A.N m) : Variation A :=
  fun c j k => if h : start m ≤ j ∧ k ∈ labelsAt j
    then Test.path (chosen T hw h.1 h.2 c)
    else fun _ => 0

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem on_label (hj : start m ≤ j) (hk : k ∈ labelsAt j) (c : Bool) :
    r T hw c j k = Test.path (chosen T hw hj hk c) := by
  rw [r,dite_eq_left (And.intro hj hk)]

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem off_label (he : ¬ (start m ≤ j ∧ k ∈ labelsAt j)) (c : Bool) :
    r T hw c j k = fun _ => 0 := by
  rw [r,dite_eq_right he]

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem regular (c : Bool) (j : ℕ) (k : Label) : Signal (Rich.Law T) (r T hw c j k) := by
  by_cases h : start m ≤ j ∧ k ∈ labelsAt j
  · rw [on_label T hw h.1 h.2]
    exact Test.regular T _
  · rw [off_label T hw h]
    exact Signal.fixed (Y := fun _ => 0) measurable_const (integrable_const _)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem support (c : Bool) (j : ℕ) (k : Label) (z : Raw (SampleSpace A))
    (hz : z.2.1.val ∉ Soft.region m j k) : r T hw c j k z = 0 := by
  by_cases h : start m ≤ j ∧ k ∈ labelsAt j
  · rw [on_label T hw h.1 h.2]
    exact (chosen T hw h.1 h.2 c).zero z.1.1 (enter z.2.1)
      (fun he => hz (contained A.g.start hw h.1 h.2 he))
  · rw [off_label T hw h]

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem unused (c : Bool) (j : ℕ) (k : Label) (hk : k ∉ labelsAt j)
    (z : Raw (SampleSpace A)) : r T hw c j k z = 0 := by
  rw [off_label T hw (fun h => hk h.2)]

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def approximation (hj : start m ≤ j) (hk : k ∈ labelsAt j) :
    Approximation T (Motion.earlier m j) (ctr j k) (weight j k)
      (retained A m true j k) (retained A m false j k)
      (r T hw true j k) (r T hw false j k) := by
  let H := primary hw hj hk
  have he (c : Bool) : Negligible (Rich.Law T) (H.difference T c (r T hw c j k)) := by
    rw [on_label T hw hj hk]
    exact H.negligible T (chosen T hw hj hk c)
  have hc := H.approximation T (he true) (he false)
  rw [primary_signal hw hj hk true,primary_signal hw hj hk false] at hc
  exact hc

end Main
end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartPatchChoice

section PartPatchLast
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

open Center.Averaging.Patch
variable {c : Bool} {S : Set ℂ}

namespace Main
variable (T : Model A) (hw : Wide A.N m)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def PowerBound (hw : Wide A.N m) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, ∃ H : SampleSpace A → ℝ,
    Integrable H (Rich.Law T) ∧ (∀ v, 0 ≤ H v) ∧
    (∫ v, H v ∂Rich.Law T) ≤ C * J ∧
    ∀ᵐ v ∂Rich.Law T, ∀ (β : ℝ) (x : Site) (t : ApertureTilt),
      sumPower (r T hw) J ((v,β),x,t) ≤ H v

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem sufficient (h : PowerBound T hw) : Nonempty (Estimates T m) := by
  obtain ⟨C,hC,hh⟩ := h
  choose H hi hp hb he using hh
  have B : Budget T m (r T hw) :=
    ⟨regular T hw,support T hw,unused T hw,H,hi,fun J => Eventually.of_forall (hp J),
      he,C,hC,Eventually.of_forall hb⟩
  exact ⟨r T hw,B,fun _ hj _ hk => approximation T hw hj hk,
    fun _ hj _ hk V => small T hw hj hk V⟩

end Main

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
def EnergyGoal (A : Setup) : Prop :=
  ∀ T : Model A, ∃ᶠ m in atTop, ∀ hw : Wide A.N m, Main.PowerBound T hw

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem reduce_energy (h : EnergyGoal A) : ¬ Peres.Problem := by
  apply reduce (A := A)
  intro T
  exact ((h T).and_eventually (wide_eventually A.N)).mono fun _ e =>
    Main.sufficient T e.2 (e.1 e.2)

end Expanded
end Lift
end Setup

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 960000 in
theorem refute_of_energy (h : Setup.Lift.Expanded.EnergyGoal fixed) :
    ¬ Peres.Problem := Setup.Lift.Expanded.reduce_energy h

end Smooth
end Peres.Direct
end
end PartPatchLast
end ArchiveEnergyReduction

section ArchiveLocalProjection
section PartPatchAffine
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

namespace Patch
variable {R K L t : ℝ} {f v : ℂ → ℝ} {z : ℂ}

variable {S D E δ : ℝ} {F G : ℂ → ℂ → ℝ}
open Rich Metric

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
variable {U V : ℕ → ℂ → ℂ → ℝ} {a₁ a₂ : ℝ} {X₁ X₂ : Ω → ℝ}

variable {f₁ f₂ : ℂ → ℝ} {Y₁ Y₂ : Rich.Space N → ℝ}

open Envelope
variable {A : Set ℂ}

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def dilate (a : ℝ) (p z : ℂ) := a • z - p

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem affine_der (a : ℝ) (p z : ℂ) :
    HasFDerivAt (dilate a p) (a • ContinuousLinearMap.id ℝ ℂ) z :=
  ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul a).sub_const p

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem affine_dir (hf : Differentiable ℝ f) (a : ℝ) (p e : ℂ) :
    dir e (f ∘ dilate a p) = fun z => a * dir e f (dilate a p z) := by
  ext z
  have he := (hf _).hasFDerivAt.comp z (affine_der a p z)
  rw [dir,he.fderiv]
  simp [dir]

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem affine_second (hf : ContDiff ℝ 2 f) (a : ℝ) (p e z : ℂ) :
    dir e (dir e (f ∘ dilate a p)) z =
      a * (a * dir e (dir e f) (dilate a p z)) := by
  have hd := (dir_c1 hf e).differentiable one_ne_zero
  have he : DifferentiableAt ℝ (dir e f ∘ dilate a p) z :=
    (hd _).comp z (affine_der a p z).differentiableAt
  rw [affine_dir (hf.differentiable (by norm_num))]
  change dir e (fun x => a * (dir e f ∘ dilate a p) x) z = _
  rw [dir_mul (differentiableAt_const a) he,affine_dir hd]
  simp [dir]

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem affine_lap (hf : ContDiff ℝ 2 f) (a : ℝ) (p z : ℂ) :
    lap (f ∘ dilate a p) z = a^2 * lap f (dilate a p z) := by
  rw [lap,affine_second hf,affine_second hf,lap];ring

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem affine_dist (ha : 0 < a) (p y z : ℂ) :
    dist (dilate a p y) (dilate a p z) = a * dist y z := by
  rw [dilate,dilate,dist_sub_right,dist_smul₀,Real.norm_eq_abs,abs_of_pos ha]

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem Shape.affine (hf : Shape R K f) (ha : 0 < a) (p : ℂ) :
    Shape (R/a) K (f ∘ dilate a p) := by
  have hr := hf.pos
  have hc : ContDiff ℝ 2 (dilate a p) := by unfold dilate;fun_prop
  refine ⟨div_pos hr ha,hf.nn,hf.smooth.comp hc,fun _ => hf.size _,?_,?_⟩
  · intro y z
    refine (hf.slope (dilate a p y) (dilate a p z)).trans_eq ?_
    rw [affine_dist ha]
    field_simp
  · intro z
    rw [affine_lap hf.smooth,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hf.decay _) (sq_nonneg _)).trans_eq (by field_simp)

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem series_zero (hR : 0 < R) (hK : 0 ≤ K) :
    Series R (1/4) K (fun _ _ _ => 0) := by
  refine ⟨hR,by norm_num,le_rfl,hK,fun n => ?_⟩
  have hr : 0 < ratio (1/4) n := by
    cases n with
    | zero => rw [ratio];norm_num
    | succ k => rw [ratio];exact mul_pos (by norm_num) (step_strict _)
  have he := (ratio_le le_rfl n).trans (step_small n)
  refine ⟨hR,mul_pos hR hr,mul_le_of_le_one_right hR.le he,hK,
    fun _ => ⟨contDiff_const,fun _ _ => rfl⟩,
    fun _ => ⟨0,fun _ he => (he rfl).elim⟩,?_,?_,?_⟩
  · intro p z; rw [abs_zero]; positivity
  · intro p q z; rw [sub_self,abs_zero]; positivity
  · intro p z; rw [lap_const,abs_zero]; positivity

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchAffine

section PartPatchBridge
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

namespace Patch
variable {R K L t : ℝ} {f v : ℂ → ℝ} {z : ℂ}

variable {S D E δ : ℝ} {F G : ℂ → ℂ → ℝ}
open Rich Metric

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
variable {U V : ℕ → ℂ → ℂ → ℝ} {a₁ a₂ : ℝ} {X₁ X₂ : Ω → ℝ}

variable {f₁ f₂ : ℂ → ℝ} {Y₁ Y₂ : Rich.Space N → ℝ}

open Envelope
variable {A : Set ℂ}

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def bridge (L : Domain 4 → ℂ) (U : ℕ → ℂ → ℂ → ℝ) (c : Bool) (n : ℕ) (e : Edge n) :=
  if dist (L e.1.val) e.2.val.val ≤ 6*stepSize n then
    block g h hb T U c (n+1) (L e.1.val) - block g h hb T U c n e.2.val.val
  else 0

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def bridgeFee (L : Domain 4 → ℂ) (hf : Series R t K U) (c : Bool) (n : ℕ) :
    Envelope.Bound (Rich.Law T) (bridge g h hb T L U c n)
      (ceiling (coeff R K+1) 26244 16 shrinkRatio n) := by
  apply costs g h T (by norm_num) (by norm_num) (coeff_nn hf.pos K) (edge_count n)
  · intro e
    unfold bridge
    split
    · exact (block_combo g h hb T _ _ _ _).sub (block_combo g h hb T _ _ _ _)
    · exact Combo.zero _
  · intro e
    unfold bridge
    split
    · rename_i he
      exact short_var g h hb T hf c (Nat.le_succ n) _ _ he
    · rw [variance_zero]
      exact mul_nonneg (coeff_nn hf.pos _) (step_strict _).le

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def inspectAt (U : ℕ → ℂ → ℂ → ℝ) (c : Bool) (L : Domain 4 → ℂ)
    (n : ℕ) (u : Domain 4) :=
  block g h hb T U c n (L (snap n u))

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem local_limit (hf : Series R t K U) (c : Bool)
    (V : Envelope.Version (Rich.Law T) A (seen g h hb T U c))
    (L : Domain 4 → ℂ) (hL : ∀ u v, dist (L u) (L v) ≤ dist u v) :
    ∀ᵐ z ∂Rich.Law T, ∀ p u : Domain 4, L u = p.val →
      Tendsto (fun n => inspectAt g h hb T U c L n u z) atTop (𝓝 (V.value z p)) := by
  let F := bridgeFee g h hb T L hf c
  have hh : Account (Rich.Law T) (fun n => (F n).cost) :=
    Account.of_bound (fun n => (F n).int) (fun n => (F n).pos)
      (fun n => (F n).bill) (summable_ceiling _ _ _)
  filter_upwards [hh.total.1,V.limit] with z hz hv
  intro p u he
  have hd (n : ℕ) : dist (inspectAt g h hb T U c L (n+1) u z)
      (seen g h hb T U c n p z) ≤ (F n).cost z := by
    let e : Edge n := (⟨_,snap_mem (n+1) u⟩,⟨_,snap_mem n p⟩)
    have h₀ : dist (L (snap (n+1) u)) (snap n p).val ≤ 6*stepSize n := by
      refine (dist_triangle _ p.val _).trans ?_
      have hx := hL (snap (n+1) u) u
      rw [he,dist_comm (snap _ _) u] at hx
      have hy : dist u (snap (n+1) u) ≤ _ := snap_dist (n+1) u
      rw [step_next] at hy
      linarith only [hx,hy,snap_dist n p,step_strict n]
    have hu := (F n).le z e
    rw [bridge,ite_eq_left h₀,Pi.sub_apply] at hu
    rw [Real.dist_eq]
    exact hu
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ha := hz.tendsto_atTop_zero.add (tendsto_iff_dist_tendsto_zero.mp (hv p))
  rw [zero_add] at ha
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
    (fun _ => dist_nonneg) fun n => (dist_triangle _ (seen g h hb T U c n p z) _).trans
      (add_le_add (hd n) le_rfl)

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchBridge

section PartPatchChart
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

namespace Patch
variable {R K L t : ℝ} {f v : ℂ → ℝ} {z : ℂ}

variable {S D E δ : ℝ} {F G : ℂ → ℂ → ℝ}
open Rich Metric

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
variable {U V : ℕ → ℂ → ℂ → ℝ} {a₁ a₂ : ℝ} {X₁ X₂ : Ω → ℝ}

variable {f₁ f₂ : ℂ → ℝ} {Y₁ Y₂ : Rich.Space N → ℝ}

open Envelope
variable {A : Set ℂ}

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def chart (j : ℕ) (z : ℂ) (u : Domain 4) := z + stepSize j • u.val

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem chart_dist (j : ℕ) (z : ℂ) (p q : Domain 4) :
    dist (chart j z p) (chart j z q) = stepSize j * dist p q := by
  rw [chart,chart,dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos (step_strict j)]
  rfl

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem chart_short (j : ℕ) (z : ℂ) (p q : Domain 4) :
    dist (chart j z p) (chart j z q) ≤ dist p q := by
  rw [chart_dist]
  exact mul_le_of_le_one_left dist_nonneg (step_small j)

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem chart_covers (j : ℕ) (p z : ℂ) (hp : dist p z ≤ 2*stepSize j) :
    ∃ u, chart j z u = p := by
  let v := (stepSize j)⁻¹ • (p-z)
  have he : ‖v‖ ≤ 4 := by
    have hh := step_strict j
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),
      ←dist_eq_norm,inv_mul_le_iff₀ hh]
    linarith
  have hm : |v.re| ≤ (4:ℝ) ∧ |v.im| ≤ (4:ℝ) :=
    ⟨(Complex.abs_re_le_norm v).trans he,(Complex.abs_im_le_norm v).trans he⟩
  refine ⟨⟨v,by simpa [solid] using hm⟩,?_⟩
  change z + stepSize j • ((stepSize j)⁻¹ • (p-z)) = p
  rw [smul_inv_smul₀ (step_strict j).ne',add_sub_cancel]

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem near_snaps (d : ℕ) (u : Domain 4) :
    dist (snap (d+1) u) (snap d u) ≤ 6*stepSize d := by
  refine (dist_triangle_left _ _ u).trans ?_
  have h₁ : dist u (snap (d+1) u) ≤ _ := snap_dist (d+1) u
  have h₂ : dist u (snap d u) ≤ _ := snap_dist d u
  rw [step_next] at h₁
  linarith only [h₁,h₂,step_strict d]

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem chart_limit (hf : Series R t K U) (c : Bool)
    (V : Envelope.Version (Rich.Law T) A (seen g h hb T U c))
    (j : ℕ) :
    ∀ᵐ v ∂Rich.Law T, ∀ J : ℕ, ∀ z : ↥(nodes 4 J),
      ∀ p u : Domain 4, chart j z.val.val u = p.val →
      Tendsto (fun n => inspectAt g h hb T U c (chart j z.val.val) n u v)
        atTop (𝓝 (V.value v p)) := by
  refine ae_all_iff.mpr fun J => ae_all_iff.mpr fun z => ?_
  exact local_limit g h hb T hf c V _ (chart_short j z.val.val)

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchChart

section PartPatchProjection
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings
namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ}
    {I J Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : I → Profile B} {X : Ω → Sample I}

open Radial
variable {Z : Ω → Sample (Total N)} {P : ProbabilityMeasure (World N)}
    {u : ℝ} {c d : Bool} {x y : Domain 4}

namespace Averaging
open Mirror Quadrature Push Sine Shell
variable {n : ℕ} {r : ℝ} {w : ℂ → ℝ}

variable {s : ℝ} {Y : ℂ} {i l : Tag}

namespace Patch
variable {R K L t : ℝ} {f v : ℂ → ℝ} {z : ℂ}

variable {S D E δ : ℝ} {F G : ℂ → ℂ → ℝ}
open Rich Metric

variable (g : Geometry 4 b N 1) (h : Kernel density B) (hb : 40 ≤ b)
    (T : Rich.Universe b h g.start P) (hj : Full b h g.start P)
variable {U V : ℕ → ℂ → ℂ → ℝ} {a₁ a₂ : ℝ} {X₁ X₂ : Ω → ℝ}

variable {f₁ f₂ : ℂ → ℝ} {Y₁ Y₂ : Rich.Space N → ℝ}

open Envelope
variable {A : Set ℂ}

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def priceRows (L K : ℝ) := 256 * factorCost K * mult L

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem priceRows_nn (hL : 0 < L) (K : ℝ) : 0 ≤ priceRows L K :=
  mul_nonneg (mul_nonneg (by norm_num) (factorCost_nn _)) (zero_le_one.trans (mult_ge hL))

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def shift (U : ℕ → ℂ → ℂ → ℝ) (c : Bool) (n j : ℕ) (z : ℂ)
    (a : ℝ) (p q : Domain 4) :=
  a • (block g h hb T U c (n+1) (chart j z p) -
    block g h hb T U c n (chart j z q))

variable [Fintype I] {seq : I → ℕ} {W : I → ℕ → ℂ → ℂ → ℝ}
    {p q : I → Domain 4} {e : I → ℝ} {w₀ : I → ℕ} {J₀ : ℕ}

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def total (W : I → ℕ → ℂ → ℂ → ℝ) (c : Bool) (n : ℕ) (seq : I → ℕ)
    (z : I → ℂ) (e : I → ℝ) (p q : I → Domain 4) (w₀ : I → ℕ) :=
  ∑ i, (w₀ i:ℝ) • shift g h hb T (W i) c n (seq i) (z i) (e i) (p i) (q i)

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem shift_dist (hL : 0 < L) (j : ℕ) (z : ℂ) {p q : Domain 4}
    (hd : dist p q ≤ 6*stepSize n) :
    dist (chart j z p) (chart j z q) ≤ L*stepSize j*(mult L*stepSize n) := by
  rw [chart_dist,mul_comm L,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd.trans (eps_size hL _)) (step_strict _).le

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem actual_weights (he : ∀ i, |e i| ≤ 1) (hw : ∑ i, (w₀ i)^2 ≤ 4*J₀) :
    ∑ i, ((w₀ i:ℝ)*e i)^2 ≤ 4*(J₀:ℝ) := by
  have hh : ∑ i, (w₀ i:ℝ)^2 ≤ 4*(J₀:ℝ) := by exact_mod_cast hw
  refine le_trans (sum_le_sum fun i _ => ?_) hh
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _)
    ((sq_le_sq.mpr ((he i).trans_eq (abs_one.symm))).trans_eq (one_pow 2))

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem total_var (hL : 0 < L) (hs : Function.Injective seq)
    (hf : ∀ i, Series (L*stepSize (seq i)) t K (W i))
    (c : Bool) (z : I → ℂ) (he : ∀ i, |e i| ≤ 1)
    (hd : ∀ i, dist (p i) (q i) ≤ 6*stepSize n) (hw : ∑ i, (w₀ i)^2 ≤ 4*J₀) :
    Var[total g h hb T W c n seq z e p q w₀;Rich.Law T] ≤
      priceRows L K * J₀ * ((3/4:ℝ)^n)^2 := by
  have hv := blocks_var g h hb T hL hs hf c (Nat.le_succ n)
    (fun i => shift_dist hL (seq i) (z i) (hd i)) (eps_ge hL _)
    (fun i => (w₀ i:ℝ)*e i)
  have hk := factorCost_nn K
  have hm := zero_le_one.trans (mult_ge hL)
  have hn := step_strict n
  simp only [total,shift,smul_smul]
  refine hv.trans ((mul_le_mul_of_nonneg_left (actual_weights he hw) (by positivity)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Energy.depth_le n)
    (mul_nonneg (priceRows_nn hL K) (Nat.cast_nonneg _)))
  exact le_of_eq (by unfold priceRows;ring)

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem total_bound (hL : 0 < L) (hs : Function.Injective seq)
    (hf : ∀ i, Series (L*stepSize (seq i)) t K (W i))
    (c : Bool) (z : I → ℂ) (he : ∀ i, |e i| ≤ 1)
    (hd : ∀ i, dist (p i) (q i) ≤ 6*stepSize n) (hw : ∑ i, (w₀ i)^2 ≤ 4*J₀) :
    let Y := total g h hb T W c n seq z e p q w₀
    HasGaussianLaw Y (Rich.Law T) ∧ (∫ v, Y v ∂Rich.Law T) = 0 ∧
      Var[Y;Rich.Law T] ≤ priceRows L K * J₀ * ((3/4:ℝ)^n)^2 := by
  intro Y
  have hh : Combo (Rich.raw g h T) Y := Combo.sum _ fun _ _ =>
    (((block_combo g h hb T _ _ _ _).sub (block_combo g h hb T _ _ _ _)).smul _).smul _
  have hg := atom_process T.process
  have hu := Combo.gaussian (F := fun _ : Unit => Y) hg (fun _ => hh)
  exact ⟨hu.hasGaussianLaw_eval (),hh.centered hg (fun _ => pick_centered T.process _ _),
    total_var g h hb T hL hs hf c z he hd hw⟩

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchProjection
end ArchiveLocalProjection

section ArchiveSplineProjections
section PartPatchUniform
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
variable {A : Setup} {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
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

open Center.Averaging.Patch
variable {c : Bool} {S : Set ℂ}

namespace Main
variable (T : Model A) (hw : Wide A.N m)

open Peres.Annuli
open Finset
variable {K : ℝ} {J d : ℕ}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def mother := weight 0 (0,0)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem weight_dilate (j : ℕ) (k : Label) :
    weight j k = mother ∘ dilate ((2:ℝ)^j) (⟨k.1,k.2⟩ : ℂ) := by
  ext z
  simp only [Function.comp_apply,weight,mother,lineWeight,dilate,Complex.sub_re,
    Complex.sub_im,Complex.smul_re,Complex.smul_im]
  simp

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem shapes (N m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j k, Shape (spread N m * stepSize j) K (weight j k) := by
  have hh : ContDiff ℝ 2 mother := (weight_contDiff _ _).of_le (by norm_num)
  obtain ⟨K,hK⟩ := compact_shape hh (weight_compactSupport _ _) (spread_pos N m)
  refine ⟨K,hK.nn,fun j k => ?_⟩
  rw [weight_dilate,stepSize,one_div,inv_pow,←div_eq_mul_inv]
  exact hK.affine (by positivity) _

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def active (m j : ℕ) (k : Label) := start m ≤ j ∧ k ∈ labelsAt j

open scoped Classical in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def line (A : Setup) (m j : ℕ) (k : Label) :=
  if active m j k then Family A m j k else fun _ _ _ => 0

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def Lines (A : Setup) (m : ℕ) (K : ℝ) : Prop :=
  ∀ j k, Patch.Series (spread A.N m * stepSize j) (1/4) K (line A m j k)

include hw in
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem lines : ∃ K, Lines A m K := by
  obtain ⟨K,hK,hs⟩ := shapes A.N m
  refine ⟨Patch.price A.B A.u 1 K,fun j k => ?_⟩
  by_cases hk : active m j k
  · rw [line,ite_eq_left hk,←radius_eq _ hk.1]
    have he := hs j k
    rw [←radius_eq _ hk.1] at he
    exact Patch.series A.h (supported_weight hw hk.1 hk.2) he A.u 1 (by norm_num) le_rfl
      ((inside_radius _ _).trans (by ring))
  · rw [line,ite_eq_right hk]
    refine series_zero (mul_pos (spread_pos _ _) (step_pos _)) ?_
    have hb := Patch.cost_pos A.h
    exact le_trans (by positivity) (le_max_right _ (6*K*gapCost A.B))

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem active_series (hl : Lines A m K) (hj : start m ≤ j) (hk : k ∈ labelsAt j) :
    Patch.Series (spread A.N m * stepSize j) (1/4) K (Family A m j k) := by
  have he := hl j k
  rw [line,ite_eq_left (show active m j k from ⟨hj,hk⟩)] at he
  exact he

end Main
end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartPatchUniform

section PartPatchOptions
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
variable {A : Setup} {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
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

open Center.Averaging.Patch
variable {c : Bool} {S : Set ℂ}

namespace Main
variable (T : Model A) (hw : Wide A.N m)

open Peres.Annuli
open Finset
variable {K : ℝ} {J d : ℕ}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
abbrev State := ℕ × Domain 4
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
abbrev Pick := Label × Bool × Domain 4 × Domain 4

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def traceAt (J : ℕ) (y : Domain 4) (i : ℕ) : State := (i-J,y)

open scoped Classical

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def paths (J : ℕ) : Finset (ℕ → State) :=
  (nodes 4 J).image (traceAt J)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem path_mem (J : ℕ) (x : Domain 4) : traceAt J (snap J x) ∈ paths J :=
  mem_image.mpr ⟨_,snap_mem J x,rfl⟩

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem path_count (hJ : 1 ≤ J) : ((paths J).card : ℝ) ≤ 324^J := by
  have hh : ((paths J).card : ℝ) ≤ ((nodes 4 J).card : ℝ) := by
    exact_mod_cast (show (paths J).card ≤ (nodes 4 J).card from card_image_le)
  refine (hh.trans (nodes_card 4 J)).trans ?_
  rw [pow_mul,show (324:ℝ) = 81*2^2 by norm_num,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 81) hJ
  norm_num at he ⊢
  exact he

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def widthCount (m : ℕ) : ℕ := 2^Motion.pad m + 2
set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def count (m : ℕ) : ℕ := (2*widthCount m+1)^2 + 1

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def band (m j : ℕ) (z : ℂ) : Finset Label :=
  insert (0,0) ((labelsAt j).filter (fun k => dist z (Splines.center j k) ≤
    (widthCount m:ℝ) / 2^j))

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem band_count (m j : ℕ) (z : ℂ) : (band m j z).card ≤ count m :=
  card_insert_le _ _ |>.trans (Nat.add_le_add_right
    (Splines.overlap (N := widthCount m) le_rfl j z (labelsAt j)) 1)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem band_capture (hk : k ∈ labelsAt j) {p z : ℂ} (hp : p ∈ Soft.region m j k)
    (hz : dist p z ≤ 2*stepSize j) : k ∈ band m j z := by
  refine mem_insert_of_mem (mem_filter.mpr ⟨hk,?_⟩)
  change dist p (Splines.center j k) ≤ 2^Motion.pad m / 2^j at hp
  have hd : dist z (Splines.center j k) ≤ dist p z + dist p (Splines.center j k) :=
    dist_triangle_left _ _ _
  rw [stepSize,one_div,inv_pow,←div_eq_mul_inv] at hz
  simp only [widthCount,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_div]
  exact hd.trans ((add_le_add hz hp).trans_eq (add_comm _ _))

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def pairs (d : ℕ) :=
  ((nodes 4 (d+1)) ×ˢ (nodes 4 d)).filter fun e => dist e.1 e.2 ≤ 6*stepSize d

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def options (m d : ℕ) (_i : ℕ) (s : State) : Finset Pick :=
  band m s.1 s.2.val ×ˢ ((univ : Finset Bool) ×ˢ pairs d)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem options_mem {s : State} {u : Pick} :
    u ∈ options m d i s ↔ u.1 ∈ band m s.1 s.2.val ∧ u.2.2 ∈ pairs d := by
  simp [options]

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem snaps_mem (d : ℕ) (u : Domain 4) :
    (snap (d+1) u,snap d u) ∈ pairs d :=
  mem_filter.mpr ⟨mem_product.mpr ⟨snap_mem _ _,snap_mem _ _⟩,Patch.near_snaps _ _⟩

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem pair_count (d : ℕ) : ((pairs d).card : ℝ) ≤ 26244 * 16^d := by
  refine le_trans ?_ (Patch.edge_count d)
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,←card_product]
  exact_mod_cast (card_filter_le _ _)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def Q (m : ℕ) := (count m:ℝ) * (2*26244)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem Q_ge (m : ℕ) : 16 ≤ Q m := by
  have he : (1:ℝ) ≤ (count m:ℝ) := by exact_mod_cast (show 1 ≤ count m by unfold count;omega)
  unfold Q;linarith

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem options_count (m d i : ℕ) (s : State) :
    ((options m d i s).card : ℝ) ≤ (Q m)^(d+1) := by
  have hc : ((band m s.1 s.2.val).card : ℝ) ≤ count m := by exact_mod_cast band_count _ _ _
  simp only [options,card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul hc (mul_le_mul_of_nonneg_left (pair_count d) (by norm_num))
      (by positivity) (by positivity)).trans ?_
  rw [pow_succ']
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (Q_ge m) d) (by linarith [Q_ge m] : 0 ≤ Q m))
  exact le_of_eq (by unfold Q;ring)

end Main
end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartPatchOptions

section PartPatchRowsLaw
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
variable {A : Setup} {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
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

open Center.Averaging.Patch
variable {c : Bool} {S : Set ℂ}

namespace Main
variable (T : Model A) (hw : Wide A.N m)

open Peres.Annuli
open Finset
variable {K : ℝ} {J d : ℕ}

open scoped Classical

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def coeffAt (m j : ℕ) (k : Label) (s : Bool) :=
  if active m j k then Energy.direction s else 0

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def observation (m : ℕ) (c : Bool) (d : ℕ) (_i : ℕ) (s : State) (p : Pick) :=
  Patch.shift A.g A.h le_rfl T (line A m s.1 p.1) c d s.1 s.2.val
    (coeffAt m s.1 p.1 p.2.1) p.2.2.1 p.2.2.2

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem coeffAt_le (m j : ℕ) (k : Label) (s : Bool) :
    |coeffAt m j k s| ≤ 1 := by
  unfold coeffAt;split <;> simp [Energy.abs_direction]

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem path_injective {z : ℕ → State} (hz : z ∈ paths J) :
    Function.Injective (fun i : Chains.Level J => (z i).1) := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hz
  intro i l he
  change i.val - J = l.val - J at he
  have hi := (mem_Ico.mp i.property).1
  have hl := (mem_Ico.mp l.property).1
  exact Subtype.ext (by omega)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem projection (hl : Lines A m K) (c : Bool) {z : ℕ → State} (hz : z ∈ paths J)
    {w : Chains.Level J → ℕ} (hw : w ∈ Chains.weights (Chains.Level J))
    {p : Chains.Level J → Pick} (hp : p ∈ Chains.choices (options m) J d z) :
    let Y := Chains.projection (observation T m c) d z w p
    HasGaussianLaw Y (Rich.Law T) ∧ (∫ v, Y v ∂Rich.Law T) = 0 ∧
      Var[Y;Rich.Law T] ≤ Patch.priceRows (spread A.N m) K * J * ((3/4:ℝ)^d)^2 := by
  intro Y
  let seq (i : Chains.Level J) := (z i).1
  let W (i : Chains.Level J) := line A m (seq i) (p i).1
  let y (i : Chains.Level J) := (z i).2.val
  let e (i : Chains.Level J) := coeffAt m (seq i) (p i).1 (p i).2.1
  let a (i : Chains.Level J) := (p i).2.2.1
  let b (i : Chains.Level J) := (p i).2.2.2
  have he (i) : |e i| ≤ 1 := coeffAt_le _ _ _ _
  have hd (i) : dist (a i) (b i) ≤ 6*stepSize d := by
    have hu : p i ∈ options m d i (z i) := Fintype.mem_piFinset.mp hp i
    exact (mem_filter.mp (options_mem.mp hu).2).2
  have hs : ∑ i, (w i)^2 ≤ 4*J := by simpa only [Chains.level_card] using Chains.mem_weights.mp hw
  have hW (i) : Patch.Series (spread A.N m * stepSize (seq i)) (1/4) K (W i) := hl _ _
  have ht := Patch.total_bound A.g A.h le_rfl T (spread_pos _ _) (path_injective hz)
    hW c y he hd hs
  have hid : Y = Patch.total A.g A.h le_rfl T W c d seq y e a b w := by
    funext v
    simp only [Y,Chains.projection,Patch.total,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rfl
  rw [hid]
  exact ht

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem gaussian_rows (hl : Lines A m K) (c : Bool) (hJ : 1 ≤ J) :
    Chains.GaussianRows (Rich.Law T) paths (options m) (observation T m c)
      324 (Q m) (Patch.priceRows (spread A.N m) K) (3/4) J := by
  refine ⟨path_count hJ,fun z hz d => ⟨fun i => options_count _ _ _ _,?_⟩⟩
  exact fun _ hw _ hp => projection T hl c hz hw hp

end Main
end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartPatchRowsLaw
end ArchiveSplineProjections
