import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage20

section ArchiveCommonContinuum
section PartPatchPeak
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
variable {v : SampleSpace A}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem band_nonempty (m j : ℕ) (y : ℂ) : (band m j y).Nonempty :=
  ⟨(0,0),mem_insert_self _ _⟩

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def peak (c : Bool) (z : Raw (SampleSpace A)) (j : ℕ) (y : ℂ) : Label :=
  (exists_max_image (band m j y) (fun k => r T hw c j k z ^ 2)
    (band_nonempty m j y)).choose

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem peak_mem (c : Bool) (z : Raw (SampleSpace A)) (j : ℕ) (y : ℂ) :
    peak T hw c z j y ∈ band m j y :=
  (exists_max_image (band m j y) (fun k => r T hw c j k z ^ 2)
    (band_nonempty m j y)).choose_spec.1

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem peak_ge (c : Bool) (z : Raw (SampleSpace A)) (j : ℕ) (y : ℂ) :
    ∀ k ∈ band m j y, r T hw c j k z ^ 2 ≤ r T hw c j (peak T hw c z j y) z ^ 2 :=
  (exists_max_image (band m j y) (fun k => r T hw c j k z ^ 2)
    (band_nonempty m j y)).choose_spec.2

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def score (c : Bool) (z : Raw (SampleSpace A)) (j : ℕ) (y : ℂ) :=
  r T hw c j (peak T hw c z j y) z

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem compare_peak (c : Bool) (z : Raw (SampleSpace A)) (j : ℕ) {y : ℂ}
    (hy : dist z.2.1.val y ≤ 2*stepSize j) :
    ∑ k ∈ labelsAt j, r T hw c j k z ^ 2 ≤ (count m:ℝ) * score T hw c z j y ^ 2 := by
  let S := (labelsAt j).filter (fun k => k ∈ band m j y)
  have he : ∑ k ∈ S, r T hw c j k z ^ 2 = ∑ k ∈ labelsAt j, r T hw c j k z ^ 2 := by
    refine sum_filter_of_ne fun k hk hn => ?_
    have hp : z.2.1.val ∈ Soft.region m j k := by
      by_contra ht
      exact hn (by rw [support T hw c j k z ht];norm_num)
    exact band_capture hk hp hy
  have hc : S.card ≤ count m :=
    (Finset.card_le_card (show S ⊆ band m j y from fun _ h => (mem_filter.mp h).2)).trans (band_count _ _ _)
  rw [←he]
  refine (sum_le_card_nsmul S _ (score T hw c z j y ^ 2)
    (fun k hk => peak_ge T hw c z j y k (mem_filter.mp hk).2)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def scoreAt (c : Bool) (β : ℝ) (x : Site) (t : ApertureTilt)
    (v : SampleSpace A) (_i : ℕ) (s : State) :=
  score T hw c ((v,β),x,t) s.1 s.2.val

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def amount (c : Bool) (z : Raw (SampleSpace A)) (J : ℕ) :=
  ∑ j ∈ Finset.range J, ∑ k ∈ labelsAt j, r T hw c j k z ^ 2

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem to_levels (c : Bool) (v : SampleSpace A) (β : ℝ) (x : Site) (t : ApertureTilt) (J : ℕ) :
    amount T hw c ((v,β),x,t) J ≤ (count m:ℝ) *
      ∑ i ∈ Finset.Ico J (2*J),
        scoreAt T hw c β x t v i (traceAt J (snap J (enter x)) i) ^ 2 := by
  rw [sum_Ico_eq_sum_range,show 2*J-J = J by omega,mul_sum]
  refine sum_le_sum fun j hj => ?_
  simp only [scoreAt,traceAt,Nat.add_sub_cancel_left]
  refine compare_peak T hw c _ j ?_
  exact (snap_dist J (enter x)).trans (mul_le_mul_of_nonneg_left
    (step_anti (le_of_lt (mem_range.mp hj))) (by norm_num))

end Main
end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartPatchPeak

section PartPatchFollow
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
variable {v : SampleSpace A}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def follow (k : Label) (s : Bool) (u : Domain 4) (d : ℕ) : Pick :=
  (k,s,snap (d+1) u,snap d u)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def Ready (hw : Wide A.N m) (c : Bool) (v : SampleSpace A) : Prop :=
  ∀ j k (β : ℝ) (x : Site) (t : ApertureTilt) (J : ℕ) (y : ↥(nodes 4 J))
    (u : Domain 4) (s : Bool), chart j y.val.val u = x.val →
    Tendsto (fun n => coeffAt m j k s *
      inspectAt A.g A.h le_rfl T (line A m j k) c (chart j y.val.val) n u v)
      atTop (𝓝 (Energy.direction s * r T hw c j k ((v,β),x,t)))

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem ready (hl : Lines A m K) (c : Bool) :
    ∀ᵐ v ∂Rich.Law T, Ready T hw c v := by
  unfold Ready
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
  by_cases hk : active m j k
  · have hh := chart_limit A.g A.h le_rfl T (active_series hl hk.1 hk.2) c
      (chosen T hw hk.1 hk.2 c) j
    filter_upwards [hh] with v hv
    intro β x t J y u s he
    simp only [coeffAt,line,ite_eq_left hk,on_label T hw hk.1 hk.2]
    exact (hv J y (enter x) u he).const_mul _
  · filter_upwards with v
    intro β x t J y u s _
    simp [coeffAt,hk,off_label T hw hk]

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem follow_sum (c : Bool) (d i j : ℕ) (y : Domain 4)
    (k : Label) (s : Bool) (u : Domain 4) (v : SampleSpace A) :
    ∑ n ∈ Finset.range d, observation T m c n i (j,y) (follow k s u n) v =
    coeffAt m j k s * inspectAt A.g A.h le_rfl T (line A m j k) c (chart j y.val) d u v := by
  let f (n : ℕ) := inspectAt A.g A.h le_rfl T (line A m j k) c (chart j y.val) n u v
  have he (n : ℕ) : observation T m c n i (j,y) (follow k s u n) v =
      coeffAt m j k s * (f (n+1) - f n) := rfl
  have h₀ : f 0 = 0 := by simp [f,inspectAt,Patch.block]
  simp_rw [he]
  rw [←mul_sum,sum_range_sub,h₀,sub_zero]

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem choose_dir (a : ℝ) : ∃ s, Energy.direction s * a = |a| := by
  rcases le_total 0 a with ha|ha
  · exact ⟨true,by simp [Energy.direction,abs_of_nonneg ha]⟩
  · exact ⟨false,by simp [Energy.direction,abs_of_nonpos ha]⟩

end Main
end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartPatchFollow

section PartPatchCover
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
variable {v : SampleSpace A}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem choose_links (hv : Ready T hw c v) (β : ℝ) (x : Site) (t : ApertureTilt)
    (J : ℕ) (i : Chains.Level J) :
    let a := traceAt J (snap J (enter x)) i
    ∃ p : ℕ → Pick, (∀ d, p d ∈ options m d i a) ∧
      ∀ᶠ n in atTop, |scoreAt T hw c β x t v i a| ≤ 1 +
        ∑ d ∈ Finset.range n, observation T m c d i a (p d) v := by
  intro a
  let z : Raw (SampleSpace A) := ((v,β),x,t)
  let k := peak T hw c z a.1 a.2.val
  have hj : a.1 ≤ J := by
    change i.val - J ≤ J
    have := (mem_Ico.mp i.property).2
    omega
  have hh : dist x.val a.2.val ≤ 2*stepSize a.1 :=
    (snap_dist J (enter x)).trans (mul_le_mul_of_nonneg_left (step_anti hj) (by norm_num))
  obtain ⟨u,hu⟩ := chart_covers a.1 x.val a.2.val hh
  obtain ⟨s,hs⟩ := choose_dir (r T hw c a.1 k z)
  have he := hv a.1 k β x t J ⟨a.2,snap_mem J (enter x)⟩ u s hu
  refine ⟨follow k s u,fun d => options_mem.mpr ⟨peak_mem _ _ _ _ _ _,snaps_mem d u⟩,?_⟩
  have ht : |scoreAt T hw c β x t v i a| - 1 <
      Energy.direction s * r T hw c a.1 k z := by
    rw [hs]
    exact sub_lt_self _ one_pos
  filter_upwards [he.eventually (lt_mem_nhds ht)] with n hn
  change |scoreAt T hw c β x t v i a| ≤
    1 + ∑ d ∈ Finset.range n, observation T m c d i (a.1,a.2) (follow k s u d) v
  rw [follow_sum]
  exact (sub_le_iff_le_add'.mp (le_of_lt hn))

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem covered (hv : Ready T hw c v) (β : ℝ) (x : Site) (t : ApertureTilt) (J : ℕ) :
    Chains.Covered (options m) (observation T m c) (scoreAt T hw c β x t) v J
      (traceAt J (snap J (enter x))) := by
  let z := traceAt J (snap J (enter x))
  have he (i : Chains.Level J) :
      ∃ p : ℕ → Pick, (∀ d, p d ∈ options m d i (z i)) ∧ ∀ᶠ n in atTop,
        |scoreAt T hw c β x t v i (z i)| ≤ 1 +
          ∑ d ∈ Finset.range n, observation T m c d i (z i) (p d) v :=
    choose_links T hw hv β x t J i
  choose p hp hh using he
  obtain ⟨n,hn⟩ := (Filter.eventually_all.mpr hh).exists
  exact ⟨n,(fun d i => p i d),fun d _ => Fintype.mem_piFinset.mpr fun i => hp i d,hn⟩

end Main
end Expanded
end Lift
end Setup
end Smooth
end Peres.Direct
end
end PartPatchCover

section PartPatchPower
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
variable {v : SampleSpace A}

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
def expense (A : Setup) (m : ℕ) (K : ℝ) :=
  (count m:ℝ) * Moment.budget 324 (Q m) (Patch.priceRows (spread A.N m) K) (3/4)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem expense_nn (A : Setup) (m : ℕ) (K : ℝ) : 0 ≤ expense A m K :=
  mul_nonneg (Nat.cast_nonneg _) (Moment.budget_nn _ _ _ _)

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem one_color (hl : Lines A m K) (c : Bool) (J : ℕ) :
    ∃ H : SampleSpace A → ℝ, Integrable H (Rich.Law T) ∧ (∀ v, 0 ≤ H v) ∧
      (∫ v, H v ∂Rich.Law T) ≤ expense A m K * J ∧
      ∀ᵐ v ∂Rich.Law T, ∀ (β : ℝ) (x : Site) (t : ApertureTilt),
        amount T hw c ((v,β),x,t) J ≤ H v := by
  by_cases hJ : 1 ≤ J
  · have hg := gaussian_rows T hl c hJ
    obtain ⟨H,_,hi,hp,hb,he⟩ :=
      Moment.majorant (by norm_num : (1:ℝ) ≤ 324) (by linarith [Q_ge m] : 1 ≤ Q m)
        (Patch.priceRows_nn (spread_pos _ _) _) (by norm_num) (by norm_num) hJ hg
    refine ⟨fun v => (count m:ℝ) * (H v * J), (hi.mul_const _).const_mul _,
      fun v => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hp _) (Nat.cast_nonneg _)),?_,?_⟩
    · rw [integral_const_mul,integral_mul_const,expense,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · filter_upwards [he,ready T hw hl c] with v hv hr
      intro β x t
      exact (to_levels T hw c v β x t J).trans
        (mul_le_mul_of_nonneg_left (hv _ _ (path_mem J (enter x))
          (covered T hw hr β x t J)) (Nat.cast_nonneg _))
  · have : J = 0 := by omega
    subst J
    exact ⟨fun _ => 0,integrable_const _,fun _ => le_rfl,by simp,
      Eventually.of_forall fun _ _ _ _ => by simp [amount]⟩

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem power_bound : PowerBound T hw := by
  obtain ⟨K,hK⟩ := lines (A := A) hw
  have hn := expense_nn A m K
  refine ⟨2 * expense A m K + 1,by positivity,fun J => ?_⟩
  obtain ⟨H,hi,hp,hb,he⟩ := one_color T hw hK true J
  obtain ⟨G,gi,gp,gb,ge⟩ := one_color T hw hK false J
  refine ⟨fun v => H v + G v,hi.add gi,fun v => add_nonneg (hp v) (gp v),?_,?_⟩
  · rw [integral_add hi gi]
    linarith only [hb,gb,Nat.cast_nonneg (α := ℝ) J]
  · filter_upwards [he,ge] with v hv gv
    intro β x t
    simp only [sumPower,power,Finset.sum_add_distrib]
    exact add_le_add (hv β x t) (gv β x t)

end Main

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem energy (A : Setup) : EnergyGoal A :=
  fun T => (Eventually.of_forall (fun _ hw => Main.power_bound T hw)).frequently

end Expanded
end Lift
end Setup

set_option maxRecDepth 3500 in
set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1300000 in
theorem refute : ¬ Peres.Problem :=
  refute_of_energy (Setup.Lift.Expanded.energy fixed)

end Smooth
end Peres.Direct
end
end PartPatchPower
end ArchiveCommonContinuum
