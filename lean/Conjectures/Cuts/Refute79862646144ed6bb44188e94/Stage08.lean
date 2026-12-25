import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage07
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

section ArchiveTileTransfer
section PartGrowthBound

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

namespace Growth
open ScaleProcess Window
variable {K N b : ℕ} {a B M : ℝ} {ν : ProbabilityMeasure (Data K N)}
    {F : Index K N → Profile B} {z : Data K N}

structure Bound (F : Index K N → Profile B) (b : ℕ) (a M : ℝ) : Prop where
  start : 0 < N
  positive : 0 < M
  interior : ∀ i, Interior b a (F i)
  growth : ∀ (s : Slot N) (x y : Domain K) (z : ℂ),
    |(F (s,x)).mean z - (F (s,y)).mean z| ≤
      M * (2:ℝ)^(9*s.val.1) * dist x.val y.val

theorem variance (g : Bound F b a M) (s : Slot N) (x y : Domain K) :
    let A := greenMatrix b F
    let i := (s,x)
    let j := (s,y)
    A i i - A i j - (A j i - A j j) ≤
      varianceCap b M * (2:ℝ)^(9*s.val.1) * dist x.val y.val := by
  let i := (s,x)
  let j := (s,y)
  let ε := M * (2:ℝ)^(9*s.val.1) * dist x.val y.val
  have hp := g.positive
  have hn : 0 ≤ ε := by unfold ε; positivity
  obtain ⟨r,hr,hf,hg⟩ :=
    (eventually_mem_nhdsWithin.and ((g.interior i).small.and (g.interior j).small)).exists
  have hi := (abs_le.mp (green_diff hf hf hg hr hn (g.growth s x y))).2
  have hj := (abs_le.mp (green_diff hg hf hg hr hn (g.growth s x y))).1
  exact (sub_le_sub hi hj).trans_eq (by unfold ε varianceCap; ring)

theorem power (g : Bound F b a M) (hj : Joint b F ν)
    (s : Slot N) (x y : Domain K) {d t : ℝ} (hd : 0 < d)
    (he : dist x.val y.val ≤ d) (ht : 0 < t) (p : ℕ) :
    (ν : Measure (Data K N)).real {z | t < dist (z (s,x)) (z (s,y))} ≤
      4 * p.factorial * (2*(varianceCap b M * (2:ℝ)^(9*s.val.1) * d)/t^2)^p := by
  have hM := g.positive
  have hu : 0 < varianceCap b M := by unfold varianceCap limitBound; positivity
  exact increment_power hj (s,x) (s,y) ht (by positivity)
    ((variance g s x y).trans (mul_le_mul_of_nonneg_left he (by positivity))) p

theorem net_tail (g : Bound F b a M) (hj : Joint b F ν) (n j : ℕ) :
    (ν : Measure (Data K N)).real (badNet K N n j) ≤
      (netCost K * penalty (varianceCap b M)) * ((1/2:ℝ)^n * (1/2:ℝ)^j) := by
  let V := varianceCap b M
  let D := 6*stepSize (depth n j)
  let c := 4 * (Nat.factorial 20:ℝ) * (2*(V * 2^(9*n) * D)/stepSize j ^ 2)^20
  have hc : 0 ≤ c := by unfold c; positivity
  have he (u : Edge K N) (hu : u ∈ edges K N n j) :
      (ν : Measure (Data K N)).real (badEdge n j u) ≤ c := by
    obtain ⟨s,x,y⟩ := u
    have hs : s.val.1 = n := mem_slots.mp (mem_product.mp hu).1
    by_cases hn : dist x.val y.val ≤ D
    · have hp := power g hj s x y (show 0 < D from mul_pos (by norm_num) (step_pos _)) hn (step_pos j) 20
      rw [hs] at hp
      exact (measureReal_mono (μ := (ν : Measure (Data K N))) (s₁ := badEdge n j (s,x,y))
        (s₂ := {z | stepSize j < dist (z (s,x)) (z (s,y))}) (fun _ hz => hz.2)).trans hp
    · have hm : badEdge n j (s,x,y) = ∅ := Set.eq_empty_of_forall_notMem
        fun _ hz => hn hz.1
      rw [hm,measureReal_empty]
      exact hc
  refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum he).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (edges_card K g.start n j) hc).trans (decay V K n j)

theorem stable (g : Bound F b a M) (hj : Joint b F ν) :
    ∀ᵐ z ∂(ν : Measure (Data K N)), Stable z := by
  let X := netCost K * penalty (varianceCap b M)
  let u := fun p : ℕ × ℕ => X * ((1/2:ℝ)^p.1 * (1/2:ℝ)^p.2)
  let bad := fun p : ℕ × ℕ => badNet K N p.1 p.2
  have ht := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  have hn : ∀ p, 0 ≤ u p := by intro p; unfold u X netCost Window.penalty; positivity
  have hu : Summable u := (ht.mul_of_nonneg ht (fun _ => by positivity)
    (fun _ => by positivity)).mul_left X
  have hs : ∑' p, (ν : Measure (Data K N)) (bad p) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (tsum_le_tsum (g := fun p => ENNReal.ofReal (u p))
      (fun p => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hn p)).mpr
        (net_tail g hj p.1 p.2))) ?_
    rw [←ENNReal.ofReal_tsum_of_nonneg hn hu]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_finite_setOfPred_mem (s := bad) hs] with z hz
  obtain ⟨L,hL⟩ := (hz.image (fun p => p.1 + p.2)).bddAbove
  refine ⟨L+1,fun n j hnj => control_of_not_bad ?_⟩
  intro he
  exact (not_le_of_gt hnj) (hL ⟨(n,j),he,rfl⟩)

end Growth
end Local
end PeresOne.Lattice
end
end PartGrowthBound

section PartCoarse

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

namespace Growth
open ScaleProcess Window
variable {K N b : ℕ} {a B M : ℝ} {ν : ProbabilityMeasure (Data K N)}
    {F : Index K N → Profile B} {z : Data K N}

theorem node_error {L : ℕ} (h : After z L) (s : Slot N) (j : ℕ)
    (hj : L ≤ s.val.1+j) (x : Domain K) (hx : x ∈ nodes K (depth s.val.1 j)) :
    dist (z (s,x)) (interpolate z s x) ≤ 3 := by
  classical
  have he : x ∈ pool K s.val.1 j := mem_union_left _ hx
  have ht := h _ _ hj s (mem_slots.mpr rfl) x he _ (snap_pool _ _ x)
    ((snap_dist _ _).trans (mul_le_mul_of_nonneg_right (by norm_num) (step_pos _).le))
  have hs : stepSize j ≤ 1 := (step_anti (Nat.zero_le j)).trans_eq (by simp [stepSize])
  refine (dist_triangle _ (series z s x j) _).trans ?_
  exact (add_le_add ht (h.error s x hj)).trans (by linarith only [hs])

theorem coarse_bound (hz : Stable z) (s : Slot N) :
    ∃ (R : ℝ) (L : ℕ), 0 ≤ R ∧
      ∀ n ≥ L, ∀ x ∈ nodes K (depth n 0), ‖z (s,x)‖ ≤ R := by
  obtain ⟨L,hL⟩ := hz
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_interpolate z s).continuousOn
  refine ⟨3+max 0 C,max L s.val.1,by positivity,?_⟩
  intro n hn x hx
  let j := 3*(n-s.val.1)
  have he : depth n 0 = depth s.val.1 j := by unfold depth j; omega
  rw [he] at hx
  have ht := node_error hL s j (by unfold j; omega) x hx
  have hc := (hC x (Set.mem_univ _)).trans (le_max_right 0 C)
  have hu := dist_triangle (z (s,x)) (interpolate z s x) 0
  rw [dist_zero_right,dist_zero_right] at hu
  exact hu.trans (add_le_add ht hc)

end Growth
open Metric Set
variable {K : ℕ}

namespace Chart
variable {c : Chart K} {x : Point K} {r : ℝ} {z : ℂ}

open Window
variable {B a M : ℝ} {n N b : ℕ} {t : ℤ}

open ScaleProcess
variable {d T : ℕ}

namespace Layout
variable (w : c.Layout a b d N T r)

def amount (c : Chart K) (M : ℝ) := c.cap * M * (c.hi * 2)

theorem bound (h : Kernel Radial.density B) (hl : Regular Radial.density M) :
    Growth.Bound (w.src h) b a (amount c M) := by
  have hp := c.positive.trans_le c.ordered
  have hc := c.cap_pos
  have hm := hl.1
  refine ⟨w.start,by unfold amount; positivity,(w.plan h).interior,?_⟩
  intro s x y z
  have he := c.test_diff (project K x.val) (project K y.val) h hl
    (w.start.trans_le s.property.1) s.property.2 (w.small s) z
  refine he.trans ?_
  refine (mul_le_mul_of_nonneg_left (c.locate_bound x y) (by positivity :
    0 ≤ c.cap*M*(2:ℝ)^(9*s.val.1))).trans_eq ?_
  unfold amount
  ring

theorem stability (h : Kernel Radial.density B) (hl : Regular Radial.density M)
    {ν : ProbabilityMeasure (Data K N)} (hj : Joint b (w.src h) ν) :
    ∀ᵐ z ∂(ν : Measure (Data K N)), Stable z := Growth.stable (w.bound h hl) hj

end Layout
end Chart
end Local
end PeresOne.Lattice
end
end PartCoarse

section PartMoveCone

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

open ScaleProcess Window
namespace Shift
variable {I : Type} {B : ℝ} {F : I → Profile B} {W : ℕ → Finset I}
    {D : Set (Set ℂ)} {σ L R : ℝ}

def axes (σ : ℝ) (z : Sample I) : Sample I :=
  fun i => (σ*(z i).1+(z i).2,σ*(z i).1-(z i).2)

theorem axes_meas (σ : ℝ) : Measurable (axes (I := I) σ) := by
  unfold axes
  fun_prop

theorem cone_meas (hc : CompactFamily D) (F : I → Profile B) (W : ℕ → Finset I) (σ : ℝ) :
    MeasurableSet {z | cone F W D σ z} := by
  have he : {z | cone F W D σ z} =
      ⋃ k : ℕ, axes σ ⁻¹' simultaneous F W k k D := by
    ext z
    constructor
    · rintro ⟨L,N,_,A,hA,h⟩
      obtain ⟨m,hm⟩ := exists_nat_gt L
      have hk : L ≤ ((max m N : ℕ):ℝ) := hm.le.trans (Nat.cast_le.mpr (le_max_left _ _))
      refine Set.mem_iUnion.mpr ⟨max m N,A,hA,?_⟩
      intro n hn x hx i hi hw
      have ht := h n ((le_max_right _ _).trans hn) x hx i hi hw
      rw [sub_le_iff_le_add,abs_le] at ht
      simp only [axes]
      constructor <;> linarith only [ht,hk]
    · intro hz
      obtain ⟨k,A,hA,h⟩ := Set.mem_iUnion.mp hz
      refine ⟨k,k,Nat.cast_nonneg _,A,hA,?_⟩
      intro n hn x hx i hi hw
      have ht := h n hn hx i hi hw
      simp only [axes] at ht
      rw [sub_le_iff_le_add,abs_le]
      constructor <;> linarith only [ht]
  rw [he]
  exact MeasurableSet.iUnion fun _ =>
    (simultaneous_measurable hc F W _ _).preimage (axes_meas _)

theorem shift_le {p q : ℝ × ℝ} (hd : σ = 1 ∨ σ = -1)
    (hp : |p.2| - L ≤ σ*p.1) (he : dist p q ≤ R) :
    |q.2| - (L+2*R) ≤ σ*q.1 := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le] at he
  rw [sub_le_iff_le_add,abs_le] at hp ⊢
  rcases hd with rfl|rfl <;> constructor <;> linarith only [hp,he]

theorem move_cone {z y : Sample I} (hd : σ = 1 ∨ σ = -1)
    (hz : cone F W D σ z) (hr : 0 ≤ R) {l : ℕ}
    (he : ∀ n ≥ l, ∀ i ∈ W n, dist (z i) (y i) ≤ R) :
    cone F W D σ y := by
  obtain ⟨L,N,hL,A,hA,h⟩ := hz
  refine ⟨L+2*R,max N l,by positivity,A,hA,?_⟩
  intro n hn x hx i hi hw
  exact shift_le hd (h n (by omega) x hx i hi hw) (he n (by omega) i hi)

theorem sub_coarse {K N : ℕ} {Y : Index K N → Profile B} {z : Data K N}
    (hd : σ = 1 ∨ σ = -1) (hs : Stable z) (hz : cone Y (windowsAt K N) D σ z) :
    cone Y (windowsAt K N) D σ (relative id Chart.Layout.base z) := by
  obtain ⟨R,k,hr,hk⟩ := Growth.coarse_bound hs (Chart.Layout.baseSlot N)
  apply move_cone hd hz hr (l := k)
  intro n hn i hi
  change dist (z i) (z i - z (Chart.Layout.base i)) ≤ R
  rw [dist_eq_norm,sub_sub_cancel]
  exact hk n hn i.2 (mem_product.mp hi).2

end Shift

end Local
end PeresOne.Lattice
end
end PartMoveCone

section PartTransferZero

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

open Metric Set
variable {K : ℕ}

namespace Chart
variable {c : Chart K} {x : Point K} {r : ℝ} {z : ℂ}

open Window
variable {B a M : ℝ} {n N b : ℕ} {t : ℤ}

open ScaleProcess
variable {d T : ℕ}

namespace Layout
variable (w : c.Layout a b d N T r)

open Shift
variable {D : Set (Set ℂ)} {σ p R : ℝ} {π : ProbabilityMeasure (Env 4 T)}

theorem centered_cone (h : Kernel Radial.density B) (hl : Regular Radial.density M)
    (ht : Law d h w.target.start π) (hc : CompactFamily D)
    (he : Brownian.Evidence D a R p) (hb : 1+R ≤ (b:ℝ))
    (hd : σ = 1 ∨ σ = -1) :
    ∀ᵐ y ∂(π : Measure (Env 4 T)), cone (w.src h) (windowsAt K N) D σ
      (relative w.place (w.place ∘ base) (readout y)) := by
  obtain ⟨ν,hj,_⟩ := joint_exists (c.height_pos h) he.1 (w.plan h).interior
  have hh : ∀ᵐ z ∂(ν : Measure (Data K N)),
      cone (w.src h) (windowsAt K N) D σ (relative id base z) := by
    filter_upwards [w.stability h hl hj,cone_ae (w.plan h) hj hc he hb hd] with z hz hx
    exact sub_coarse hd hz hx
  have hmap : ∀ᵐ z ∂(ν.map (relative id base) : Measure (Data K N)),
      cone (w.src h) (windowsAt K N) D σ z := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (relative_meas _ _).aemeasurable (cone_meas hc _ _ _)).mpr hh
  rw [w.same_law h hj ht,ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map] at hmap
  exact ae_of_ae_map readout_meas.aemeasurable
    (ae_of_ae_map (relative_meas _ _).aemeasurable hmap)

theorem restore {y : Env 4 T} (h : Kernel Radial.density B)
    (hd : σ = 1 ∨ σ = -1) (hz : cone (w.src h) (windowsAt K N) D σ
      (relative w.place (w.place ∘ base) (readout y))) :
    cone (w.src h) (windowsAt K N) D σ (readout y ∘ w.place) := by
  let s : Slot T := ⟨(N,0),w.levels,(baseSlot N).property.2⟩
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (y s).continuous.continuousOn
  apply move_cone hd hz (le_max_left 0 C) (l := 0)
  intro n hn i _
  change dist (readout y (w.place i) - y s (c.locate i.2)) (readout y (w.place i)) ≤ _
  rw [dist_comm,dist_eq_norm,sub_sub_cancel]
  exact (hC _ (Set.mem_univ _)).trans (le_max_right _ _)

theorem stable_readout (h : Kernel Radial.density B) (hl : Regular Radial.density M)
    (ht : Law d h w.target.start π) :
    ∀ᵐ y ∂(π : Measure (Env 4 T)), Stable (readout y) := by
  have he := ae_stable w.target h hl ht
  rw [ProbabilityMeasure.toMeasure_map] at he
  exact ae_of_ae_map readout_meas.aemeasurable he

theorem snaps_close (h : Kernel Radial.density B) (s : Slot N) (x : Point K) :
    (w.src h (s,snap (depth s.val.1 0) (asSquare x))).watches x.val := by
  let n := s.val.1
  let v := snap (depth n 0) (asSquare x)
  change dist (project K v.val).val x.val < 2 * tol n
  have he := project_bound K v.val x.val
  rw [project_same] at he
  refine he.trans_lt (mul_lt_mul_of_pos_left ?_ (by norm_num))
  rw [dist_comm]
  exact (snap_dist (depth n 0) (asSquare x)).trans_lt (by
    simp only [depth,mul_zero,add_zero,tol,stepSize]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity))

theorem images_close (hu : c.hi ≤ 1/4) (n : ℕ) (u : Domain K) :
    dist (c.locate (snap (depth n 0) u)).val (c.locate u).val ≤ stepSize (depth n 0) := by
  rw [dist_comm]
  refine (c.locate_bound _ _).trans ?_
  have hd := snap_dist (depth n 0) u
  exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans (by linarith only [hd])

end Layout
end Chart
end Local
end PeresOne.Lattice
end
end PartTransferZero

section PartOneTile

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

open Metric Set
variable {K : ℕ}

namespace Chart
variable {c : Chart K} {x : Point K} {r : ℝ} {z : ℂ}

open Window
variable {B a M : ℝ} {n N b : ℕ} {t : ℤ}

open ScaleProcess
variable {d T : ℕ}

namespace Layout
variable (w : c.Layout a b d N T r)

open Shift
variable {D : Set (Set ℂ)} {σ p R : ℝ} {π : ProbabilityMeasure (Env 4 T)}

theorem modulus {y : Env 4 T} {L : ℕ} (hy : After (readout y) L)
    (hu : c.hi ≤ 1/4) (s : Slot N) (hs : L ≤ s.val.1) (u : Domain K) :
    dist (readout y (w.place (s,snap (depth s.val.1 0) u)))
      (y (w.place (s,u)).1 (c.locate u)) ≤ 5 := by
  let t := (w.place (s,u)).1
  have he := hy.modulus t _ _ (j := 0) (by change L ≤ s.val.1+0; omega)
    (images_close hu s.val.1 u)
  have heq : interpolate (readout y) = fun v z => y v z := by
    funext v z
    exact congrArg (fun p : Env 4 T => p v z)
      (build_readout y ⟨L,hy⟩)
  rw [heq,stepSize,pow_zero,mul_one] at he
  exact he

theorem placed {y : Env 4 T} (h : Kernel Radial.density B)
    (hu : c.hi ≤ 1/4) (hD : ∀ A ∈ D, A ⊆ core K) (hd : σ = 1 ∨ σ = -1)
    (hy : Stable (readout y))
    (hz : cone (w.src h) (windowsAt K N) D σ (readout y ∘ w.place)) :
    ∃ (L : ℝ) (l : ℕ), 0 ≤ L ∧ Holds (Set.image c.map '' D) σ L l y := by
  obtain ⟨L,k,hL,A,hA,hv⟩ := hz
  obtain ⟨j,hj⟩ := hy
  refine ⟨L+2*5,max N (max k j),by positivity,_,Set.mem_image_of_mem _ hA,?_⟩
  rintro n hn t ht _ ⟨x,hx,rfl⟩
  let s : Slot N := ⟨(n,t),by change N ≤ n; omega,ht⟩
  let p : Point K := ⟨x,hD A hA hx⟩
  let u := asSquare p
  let i : Index K N := (s,snap (depth n 0) u)
  have hi : i ∈ windowsAt K N n := mem_product.mpr ⟨mem_slots.mpr rfl,snap_mem _ _⟩
  have h₁ := hv n (by omega) x hx i hi (w.snaps_close h s p)
  have h₂ := w.modulus hj hu s (by change j ≤ n; omega) u
  have he : field y n t (c.map x) = y (w.place (s,u)).1 (c.locate u) := by
    have eq : (c.locate u).val = c.map x := c.locate_same p
    rw [←eq]
    exact field_eq y (w.place (s,u)).1 (c.locate u)
  rw [he]
  exact shift_le hd h₁ h₂

end Layout

open Shift
variable {D : Set (Set ℂ)} {σ p R : ℝ} {π : ProbabilityMeasure (Env 4 T)}

theorem one_copy (c : Chart K) (hu : c.hi ≤ 1/4) (gt : Geometry 4 d T 1)
    (h : Kernel Radial.density B) (hl : Regular Radial.density M)
    (ht : Law d h gt.start π) (hc : CompactFamily D) (hD : ∀ A ∈ D, A ⊆ core K)
    (he : Brownian.Evidence D a R p) (hd : σ = 1 ∨ σ = -1) :
    ∀ᵐ y ∂(π : Measure (Env 4 T)), ∃ (L : ℝ) (l : ℕ), 0 ≤ L ∧
      Holds (Set.image c.map '' D) σ L l y := by
  obtain ⟨b,N,r,hb,w⟩ := c.layout_exists he.1 R gt
  filter_upwards [w.centered_cone h hl ht hc he hb hd,w.stable_readout h hl ht] with y hz hy
  exact w.placed h hu hD hd hy (w.restore h hd hz)

end Chart
end Local
end PeresOne.Lattice
end
end PartOneTile
end ArchiveTileTransfer

section ArchiveAnnularWindows
section PartMask

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local

namespace Rings

variable {N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {π : ProbabilityMeasure (Env 4 N)}

def mask (x : ℂ) : ℝ :=
  min 1 (max 0 (4 * (‖x‖ - 7/4))) * min 1 (max 0 (4 * (13/4 - ‖x‖)))

theorem mask_cont : Continuous mask := by unfold mask; fun_prop

theorem mask_eq {x : ℂ} (hl : 2 ≤ ‖x‖) (hu : ‖x‖ ≤ 3) : mask x = 1 := by
  unfold mask
  rw [min_eq_left (le_max_of_le_right (by linarith only [hl])),
    min_eq_left (le_max_of_le_right (by linarith only [hu])),mul_one]

theorem mask_bound {x : ℂ} (h : mask x ≠ 0) : 7/4 < ‖x‖ ∧ ‖x‖ < 13/4 := by
  constructor
  · by_contra! h'
    apply h
    unfold mask
    rw [max_eq_left (by linarith only [h']),min_eq_right zero_le_one,zero_mul]
  · by_contra! h'
    apply h
    unfold mask
    rw [max_eq_left (show 4*(13/4-‖x‖) ≤ 0 by linarith only [h']),
      min_eq_right zero_le_one,mul_zero]

open Chart.Layout

def cut (y : Env 4 N) : Env 4 N := fun s =>
  ⟨fun x => mask x.val • (y s x - y (baseSlot N) x),
   (mask_cont.comp continuous_subtype_val).smul ((y s).continuous.sub (y _).continuous)⟩

theorem cut_meas : Measurable (cut (N := N)) := by
  apply Measurable.of_eval
  intro s
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  have hm (r : Slot N) : Measurable (fun y : Env 4 N => y r x) :=
    (ContinuousMap.measurable_eval x).comp (measurable_pi_apply r)
  exact (measurable_const (a := mask x.val)).smul ((hm s).sub (hm (baseSlot N)))

theorem cut_on {x : ℂ} (hl : 2 ≤ ‖x‖) (hu : ‖x‖ ≤ 3) (y : Env 4 N) (s : Slot N) :
    cut y s (clip 4 x) = y s (clip 4 x) - y (baseSlot N) (clip 4 x) := by
  have hx : (clip 4 x).val = x := congrArg Subtype.val
    (clip_eq (K := 4) ⟨x,(Complex.abs_re_le_norm x).trans (by norm_num; linarith),
      (Complex.abs_im_le_norm x).trans (by norm_num; linarith)⟩)
  change mask (clip 4 x).val • (y s (clip 4 x) - y (baseSlot N) (clip 4 x)) = _
  rw [hx,mask_eq hl hu,one_smul]

def localLaw (π : ProbabilityMeasure (Env 4 N)) : ProbabilityMeasure (Env 4 N) := π.map cut

end Rings

end PeresOne.Lattice
end
end PartMask

section PartMaskHolds

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local

namespace Rings

variable {N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {π : ProbabilityMeasure (Env 4 N)}

open Chart.Layout
variable {D : Set (Set ℂ)} {y : Env 4 N} {d c : ℝ} {l : ℕ}

def Middle (D : Set (Set ℂ)) :=
  ∀ A ∈ D, ∀ x ∈ A, 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3

theorem cut_holds (hD : Middle D) (hd : d = 1 ∨ d = -1) (h : Holds D d c l y) :
    Holds D d (c+2*‖y (baseSlot N)‖) (max l N) (cut y) := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A,hA,fun n hn t ht x hx => Shift.shift_le hd (h n (le_trans (le_max_left _ _) hn) t ht x hx) ?_⟩
  have he : N ≤ n ∧ t ∈ shifts n := ⟨le_trans (le_max_right _ _) hn,ht⟩
  simp only [field,dite_eq_left he]
  obtain ⟨hl,hu⟩ := hD A hA x hx
  rw [cut_on hl hu,dist_eq_norm,sub_sub_cancel]
  exact ContinuousMap.norm_coe_le_norm _ _

theorem cut_both (hD : Middle D) (h : y ∈ both D l) :
    ∃ r, cut y ∈ both D r := by
  obtain ⟨r,hr⟩ := exists_nat_ge ((l:ℝ)+2*‖y (baseSlot N)‖)
  have he := hr.trans (Nat.cast_le.mpr (le_max_left r (max l N)))
  exact ⟨max r (max l N),
    (cut_holds hD (Or.inl rfl) h.1).mono he (le_max_right _ _),
    (cut_holds hD (Or.inr rfl) h.2).mono he (le_max_right _ _)⟩

theorem cut_certain (hc : CompactFamily D) (hD : Middle D) (h : Certain D π) :
    Certain D (localLaw π) := by
  unfold Certain localLaw
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff cut_meas.aemeasurable ?_).mpr
  · exact h.mono fun _ ⟨_,hy⟩ => cut_both hD hy
  · rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun l => (both_closed hc l).measurableSet

end Rings

end PeresOne.Lattice
end
end PartMaskHolds
end ArchiveAnnularWindows

section ArchiveScaledLayers
section PartVaryGrowth

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk

namespace Local
open Sine
variable {u v f g : ℂ → ℝ} {D : ℝ} {k l : ℤ}

namespace Growth
open ScaleProcess Window
variable {K N b : ℕ} {a B M : ℝ} {ν : ProbabilityMeasure (Data K N)}
    {F : Index K N → Profile B} {z : Data K N}

theorem point_error (g : Bound F b a M)
    (hj : Joint b F ν) (s : Slot N) (x : Domain K) (j : ℕ) :
    (ν : Measure (Data K N)).real {z | stepSize j < dist (z (s,x)) (series z s x j)} ≤
      (48 * varianceCap b M) * stepSize j := by
  let q := depth s.val.1 j
  have he : dist x.val (snap q x).val ≤ 6 * stepSize q :=
    (snap_dist q x).trans (mul_le_mul_of_nonneg_right (by norm_num) (step_pos q).le)
  refine (power g hj s x _ (mul_pos (by norm_num) (step_pos q)) he (step_pos j) 1).trans ?_
  unfold q
  rw [shrink,pow_one,Nat.factorial_one,Nat.cast_one]
  have hM := g.positive
  have hv : 0 ≤ varianceCap b M := by unfold varianceCap limitBound; positivity
  have hu := mul_le_mul_of_nonneg_left (step_anti (show j ≤ 3*s.val.1+2*j by omega)) hv
  unfold stepSize at *
  linarith only [hu]

theorem point_tendsto (g : Bound F b a M)
    (hj : Joint b F ν) (s : Slot N) (x : Domain K) :
    ∀ᵐ z ∂(ν : Measure (Data K N)), Tendsto (series z s x) atTop (𝓝 (z (s,x))) := by
  let bad (j : ℕ) := {z : Data K N | stepSize j < dist (z (s,x)) (series z s x j)}
  let u := fun j => (48 * varianceCap b M) * stepSize j
  have hM := g.positive
  have hn : ∀ j, 0 ≤ u j := by intro j; unfold u stepSize varianceCap limitBound; positivity
  have hu : Summable u := (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).mul_left _
  have hs : ∑' j, (ν : Measure (Data K N)) (bad j) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (tsum_le_tsum (g := fun j => ENNReal.ofReal (u j))
      (fun j => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hn j)).mpr
        (point_error g hj s x j))) ?_
    rw [←ENNReal.ofReal_tsum_of_nonneg hn hu]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem (s := bad) hs] with z hz
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hz.mono fun _ he => (dist_comm _ _).trans_le (le_of_not_gt he)) step_limit

theorem point_ae (g : Bound F b a M)
    (hj : Joint b F ν) (s : Slot N) (x : Domain K) :
    ∀ᵐ z ∂(ν : Measure (Data K N)), interpolate z s x = z (s,x) := by
  filter_upwards [stable g hj,point_tendsto g hj s x] with z hz he
  exact tendsto_nhds_unique (hz.tendsto s x) he

end Growth
end Local
end PeresOne.Lattice
end
end PartVaryGrowth

section PartLayer

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local

namespace Rings

variable {N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {π : ProbabilityMeasure (Env 4 N)}

abbrev Labels (N : ℕ) := ℕ × Index 4 N
abbrev Layers (N : ℕ) := ℕ → Env 4 N

theorem shrink_rad {n : ℕ} {t : ℤ} (ht : t ∈ shifts n) (j i : ℕ) :
    rad n (t-j) i = stepSize j * rad n t i := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  unfold rad stepSize
  rw [←pow_add]
  congr 1
  omega

def layer (h : Kernel φ B) (hN : 0 < N) (j : ℕ) (i : Index 4 N) : Profile B :=
  { profile h (hN.trans_le i.1.property.1) (i.1.val.2-j) i.2.val with
    tol := stepSize j * tol i.1.val.1 }

def labels (h : Kernel φ B) (hN : 0 < N) (i : Labels N) : Profile B :=
  layer h hN i.1 i.2

theorem layer_zero (h : Kernel φ B) (hN : 0 < N) :
    layer h hN 0 = profiles 4 h hN := by
  ext i : 1
  simp only [layer,profiles,stepSize,pow_zero,one_mul,Nat.cast_zero,sub_zero]
  rfl

theorem layer_interior (g : Geometry 4 b N 1) (h : Kernel φ B)
    (j : ℕ) (i : Index 4 N) : Interior b 1 (layer h g.start j i) := by
  let n := i.1.val.1
  let t := i.1.val.2
  have hn : 0 < n := g.start.trans_le i.1.property.1
  have ht : t ∈ shifts n := i.1.property.2
  have hp := step_pos j
  have hs : stepSize j ≤ 1 := (step_anti (Nat.zero_le j)).trans_eq (by simp [stepSize])
  have hu (k : ℕ) : rad n (t-j) k ≤ 1/12 := by
    rw [shrink_rad ht]
    exact (mul_le_of_le_one_left (rad_pos _ _ _).le hs).trans
      (g.small n i.1.property.1 t ht k)
  have he (k : ℕ) (hk : k < n) : 2*(stepSize j * tol n) ≤ rad n (t-j) k := by
    rw [shrink_rad ht,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (tol_le ht hk) hp.le
  refine ⟨stepSize j * tol n,mul_pos hp (tol_pos _),le_rfl,he,fun k _ => hu k,?_,
    fun k _ => h.area_le _ (rad_pos _ _ _) (by positivity)⟩
  have hx := (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add i.2.property.1 i.2.property.2)
  change ‖i.2.val‖ + 2*(stepSize j * tol n) + 1/4 ≤ (b:ℝ)
  have hm := g.margin
  norm_num at hm hx
  linarith only [he 0 hn,hu 0,hx,hm]

end Rings

end PeresOne.Lattice
end
end PartLayer

section PartLayerBound

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local

namespace Rings

variable {N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {π : ProbabilityMeasure (Env 4 N)}

theorem diff_layer (h : Kernel φ B) (hl : Regular φ M) (hN : 0 < N)
    (j : ℕ) (s : Slot N) (x y : Domain 4) (z : ℂ) :
    |(layer h hN j (s,x)).mean z - (layer h hN j (s,y)).mean z| ≤
      (M / stepSize j ^ 3) * (2:ℝ)^(9*s.val.1) * dist x.val y.val := by
  let n := s.val.1
  let t := s.val.2
  have hn : 0 < n := hN.trans_le s.property.1
  have ht : t ∈ shifts n := s.property.2
  simp only [Profile.mean,layer,profile,←sub_div,←sum_sub_distrib,abs_div,
    abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _)]
  rw [div_le_iff₀ (by positivity)]
  let d := (M / stepSize j ^ 3) * (2:ℝ)^(9*n) * dist x.val y.val
  have he (i : ℕ) (hi : i ∈ range n) :
      |scaled φ x.val (rad n (t-j) i) z - scaled φ y.val (rad n (t-j) i) z| ≤ d := by
    refine (scaled_diff hl (rad_pos n (t-j) i) _ _ _).trans ?_
    have hp := hl.1
    have hj := step_pos j
    rw [shrink_rad ht]
    refine (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < (stepSize j * (1/2:ℝ)^(3*n))^3)
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (rad_lower ht (mem_range.mp hi)) hj.le) 3)).trans_eq ?_
    rw [mul_pow,←pow_mul,show 3*n*3 = 9*n by omega,one_div,inv_pow,←div_div,
      div_inv_eq_mul]
    unfold d
    ring
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul,mul_comm]))

theorem bound (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (j : ℕ) : Growth.Bound (layer h g.start j) b 1 (M / stepSize j ^ 3) :=
  ⟨g.start,div_pos hl.1 (pow_pos (step_pos j) _),layer_interior g h j,diff_layer h hl _ j⟩

end Rings

end PeresOne.Lattice
end
end PartLayerBound

section PartLayerSample

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local

namespace Rings

variable {N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {π : ProbabilityMeasure (Env 4 N)}

variable {ν : ProbabilityMeasure (Sample (Labels N))} {P : ProbabilityMeasure (Layers N)}

def plane (j : ℕ) (z : Sample (Labels N)) : Data 4 N := fun i => z (j,i)

theorem plane_meas (j : ℕ) : Measurable (plane (N := N) j) := by
  unfold plane
  fun_prop

theorem plane_joint (h : Kernel φ B) (hN : 0 < N)
    (hj : Joint b (labels h hN) ν) (j : ℕ) :
    Joint b (layer h hN j) (ν.map (plane j)) := by
  intro s
  let e (i : s) : Labels N := (j,i.val)
  have he : (ν.map (plane j)).map (ScaleProcess.eval (fun i : s => i.val)) = ν.map (ScaleProcess.eval e) := by
    apply Subtype.ext
    change ((ν.map (plane j)).map (ScaleProcess.eval (fun i : s => i.val)) : Measure (Twin s)) =
      (ν.map (ScaleProcess.eval e) : Measure (Twin s))
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map (eval_meas _) (plane_meas _)]
    rfl
  rw [he]
  exact hj.apply e

def assemble (z : Sample (Labels N)) : Layers N := fun j => build (plane j z)

theorem assemble_meas : Measurable (assemble (N := N)) :=
  measurable_pi_iff.mpr fun j => build_meas.comp (plane_meas j)

def read (u : Layers N) : Sample (Labels N) := fun i => readout (u i.1) i.2

theorem read_meas : Measurable (read (N := N)) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_pi_apply i.2).comp (readout_meas.comp (measurable_pi_apply i.1))

theorem same_point (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (hj : Joint b (labels h g.start) ν) (i : Labels N) :
    ∀ᵐ z ∂(ν : Measure (Sample (Labels N))), read (assemble z) i = z i := by
  have he := Growth.point_ae (bound g h hl i.1) (plane_joint h _ hj i.1) i.2.1 i.2.2
  rw [ProbabilityMeasure.toMeasure_map] at he
  exact ae_of_ae_map (plane_meas i.1).aemeasurable he

def JointLayers (b : ℕ) (h : Kernel φ B) (hN : 0 < N) (P : ProbabilityMeasure (Layers N)) :=
  Joint b (labels h hN) (P.map read)

theorem realize (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (hj : Joint b (labels h g.start) ν) :
    JointLayers b h g.start (ν.map assemble) := by
  intro s
  let e := fun i : s => i.val
  have he : ScaleProcess.eval e ∘ read ∘ assemble =ᵐ[(ν : Measure (Sample (Labels N)))] ScaleProcess.eval e := by
    have hu : ∀ᵐ z ∂(ν : Measure (Sample (Labels N))), ∀ i : s,
        read (assemble z) (e i) = z (e i) :=
      ae_all_iff.mpr fun i => same_point g h hl hj (e i)
    filter_upwards [hu] with z hz
    exact Prod.ext (funext fun i => congrArg Prod.fst (hz i))
      (funext fun i => congrArg Prod.snd (hz i))
  have hm : ((ν.map assemble).map read).map (ScaleProcess.eval e) = ν.map (ScaleProcess.eval e) := by
    apply Subtype.ext
    change (((ν.map assemble).map read).map (ScaleProcess.eval e) : Measure (Twin s)) =
      (ν.map (ScaleProcess.eval e) : Measure (Twin s))
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map read_meas assemble_meas,
      Measure.map_map (eval_meas _) (read_meas.comp assemble_meas)]
    exact Measure.map_congr he
  rw [hm]
  exact hj s

theorem layers_exist (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M) :
    ∃ P, JointLayers b h g.start P := by
  obtain ⟨ν,hj,_⟩ := joint_exists (F := labels h g.start) h.positive zero_lt_one
    (fun i => layer_interior g h i.1 i.2)
  exact ⟨ν.map assemble,realize g h hl hj⟩

end Rings

end PeresOne.Lattice
end
end PartLayerSample

section PartLayerZero

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local

namespace Rings

variable {N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {π : ProbabilityMeasure (Env 4 N)}

variable {ν : ProbabilityMeasure (Sample (Labels N))} {P : ProbabilityMeasure (Layers N)}

def main (u : Layers N) : Env 4 N := u 0

theorem main_meas : Measurable (main (N := N)) := measurable_pi_apply _

theorem JointLayers.main_law {h : Kernel φ B} {hN : 0 < N}
    (hj : JointLayers b h hN P) : Law b h hN (P.map main) := by
  have he : (P.map main).map readout = (P.map read).map (plane 0) := by
    apply Subtype.ext
    change ((P.map main).map readout : Measure (Data 4 N)) =
      ((P.map read).map (plane 0) : Measure (Data 4 N))
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map readout_meas main_meas,
      Measure.map_map (plane_meas _) read_meas]
    rfl
  unfold Law
  rw [he,←layer_zero h hN]
  exact plane_joint h hN hj 0

theorem with_main (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (ht : Law b h g.start π) :
    ∃ P, JointLayers b h g.start P ∧ P.map main = π := by
  obtain ⟨P,hP⟩ := layers_exist g h hl
  obtain ⟨_,_,hu⟩ := law_exists g zero_lt_one h hl
  exact ⟨P,hP,(hu _ hP.main_law).trans (hu _ ht).symm⟩

end Rings

end PeresOne.Lattice
end
end PartLayerZero
end ArchiveScaledLayers

section ArchiveIndependentBlocks
section PartSeparateLaw

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window
namespace Local.Shift
variable {I J R S : Type} {B : ℝ} {F : I → Profile B} {b : ℕ}
    {ν : ProbabilityMeasure (Sample I)}

def pick (e f : J → I) (c : J → Bool) (i : J) (z : Sample I) :=
  Window.select (c i) (relative e f z i)

theorem pick_meas (e f : J → I) (c : J → Bool) (i : J) : Measurable (pick e f c i) := by
  unfold pick Window.select relative
  split <;> fun_prop

def divide (c : J → Bool) (v : J → ℝ) : Twin J :=
  (fun i => if c i then v i else 0,fun i => if c i then 0 else v i)

section Finite
variable [Fintype J]

theorem pick_sum (e f : J → I) (c : J → Bool) (v : J → ℝ) :
    projection (divide c v) ∘ ScaleProcess.eval (id : J → J) ∘ relative e f =
      fun z => ∑ i, pick e f c i z * v i := by
  ext z
  simp only [Function.comp_apply,projection,pair,ScaleProcess.eval,divide,id_eq,
    ←sum_add_distrib,pick,Window.select]
  refine sum_congr rfl fun i _ => ?_
  cases c i <;> simp

theorem pick_law (hj : Joint b F ν) (e f : J → I) (c : J → Bool) (v : J → ℝ) :
    ∃ r : ℝ≥0, (r:ℝ) = twinQuad (diff (greenMatrix b F) e f) (divide c v) ∧
      (ν : Measure (Sample I)).map (fun z => ∑ i, pick e f c i z * v i) = gaussianReal 0 r := by
  obtain ⟨hp,he⟩ := shifted hj e f (divide c v)
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map (eval_meas _) (relative_meas _ _),
    Measure.map_map (projection_continuous _).measurable
      ((eval_meas _).comp (relative_meas _ _)),pick_sum] at he
  exact ⟨⟨_,hp⟩,rfl,he⟩

theorem linear_form (L : (J → ℝ) →L[ℝ] ℝ) : ∃ v : J → ℝ, ∀ x, L x = ∑ i, x i * v i := by
  classical
  refine ⟨fun i => L (Pi.single i 1),fun x => ?_⟩
  have he (i : J) : Pi.single i (x i) = x i • (Pi.single i 1 : J → ℝ) := by
    ext k
    simp [Pi.single_apply,mul_ite]
  calc
    _ = L (∑ i, Pi.single i (x i)) := congrArg L (univ_sum_single x).symm
    _ = _ := by simp only [map_sum,he,map_smul,smul_eq_mul]

theorem pick_gaussian (hj : Joint b F ν) (e f : J → I) (c : J → Bool) :
    HasGaussianLaw (fun z i => pick e f c i z) (ν : Measure (Sample I)) := by
  have hm := measurable_pi_iff.mpr (pick_meas e f c)
  refine ⟨hm.aemeasurable,isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
  obtain ⟨v,hv⟩ := linear_form L
  obtain ⟨r,_,hr⟩ := pick_law hj e f c v
  refine ⟨0,r,?_⟩
  rw [Measure.map_map L.continuous.measurable hm]
  simpa only [Function.comp_def,hv] using! hr

end Finite

theorem process_gaussian (hj : Joint b F ν) (e f : J → I) (c : J → Bool) :
    IsGaussianProcess (pick e f c) (ν : Measure (Sample I)) := by
  constructor
  intro s
  exact pick_gaussian hj (fun i : s => e i.val) (fun i => f i.val) fun i => c i.val

end Local.Shift
end PeresOne.Lattice
end
end PartSeparateLaw

section PartSeparateCov

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window
namespace Local.Shift
variable {I J R S : Type} {B : ℝ} {F : I → Profile B} {b : ℕ}
    {ν : ProbabilityMeasure (Sample I)}

theorem pick_variance [Fintype J] (hj : Joint b F ν) (e f : J → I) (c : J → Bool)
    (v : J → ℝ) :
    Var[fun z => ∑ i, pick e f c i z * v i; (ν : Measure (Sample I))] =
      twinQuad (diff (greenMatrix b F) e f) (divide c v) := by
  obtain ⟨r,hr,he⟩ := pick_law hj e f c v
  have hm : Measurable (fun z => ∑ i, pick e f c i z * v i) :=
    Finset.measurable_fun_sum _ fun i _ => (pick_meas _ _ _ i).mul measurable_const
  have hu := variance_map (X := id) measurable_id.aemeasurable
    (hm.aemeasurable (μ := (ν : Measure (Sample I))))
  rw [he,variance_id_gaussianReal,hr] at hu
  exact hu.symm

def flipWeight (i : Bool) : ℝ := if i then 1 else -1

theorem flip_invariant {A : Bool → Bool → ℝ} (h : A true false = 0)
    (k : A false true = 0) (c : Bool → Bool) :
    twinQuad A (divide c 1) = twinQuad A (divide c flipWeight) := by
  simp only [twinQuad,quadratic,Fintype.sum_bool,divide,Pi.one_apply,flipWeight,h,k]
  cases c true <;> cases c false <;> simp

theorem covariance_two (hj : Joint b F ν) (e f : Bool → I) (c : Bool → Bool)
    (h : diff (greenMatrix b F) e f true false = 0)
    (k : diff (greenMatrix b F) e f false true = 0) :
    cov[pick e f c true,pick e f c false; (ν : Measure (Sample I))] = 0 := by
  have hp := pick_variance hj e f c 1
  have hm := pick_variance hj e f c flipWeight
  rw [flip_invariant h k] at hp
  have ha := hp.trans hm.symm
  have hg (i : Bool) := ((process_gaussian hj e f c).hasGaussianLaw_eval i).memLp_two
  simp only [Fintype.sum_bool,Pi.one_apply,flipWeight,ite_true,Bool.false_eq_true,
    ite_false,mul_one,mul_neg_one,←sub_eq_add_neg] at ha
  rw [variance_fun_add (hg _) (hg _),variance_fun_sub (hg _) (hg _)] at ha
  linarith

theorem pick_cov_zero (hj : Joint b F ν) (e f : J → I) (c : J → Bool) (x y : J)
    (h : diff (greenMatrix b F) e f x y = 0)
    (k : diff (greenMatrix b F) e f y x = 0) :
    cov[pick e f c x,pick e f c y; (ν : Measure (Sample I))] = 0 := by
  let d (u : Bool) := if u then x else y
  exact covariance_two hj (e ∘ d) (f ∘ d) (c ∘ d) h k

end Local.Shift
end PeresOne.Lattice
end
end PartSeparateCov

section PartSeparateGroups

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window
namespace Local.Shift
variable {I J R S : Type} {B : ℝ} {F : I → Profile B} {b : ℕ}
    {ν : ProbabilityMeasure (Sample I)}

def rejoin (w : J × Bool → ℝ) : Sample J := fun i => (w (i,true),w (i,false))

theorem rejoin_meas : Measurable (rejoin (J := J)) := by
  unfold rejoin
  fun_prop

theorem independent (hj : Joint b F ν) (e f : R → J → I)
    (h : ∀ r s, r ≠ s → ∀ i j,
      (greenMatrix b F (e r i) (e s j) - greenMatrix b F (f r i) (e s j)) -
      (greenMatrix b F (e r i) (f s j) - greenMatrix b F (f r i) (f s j)) = 0) :
    iIndepFun (fun r => relative (e r) (f r)) (ν : Measure (Sample I)) := by
  let T := (r : R) × J × Bool
  let E (p : T) := e p.1 p.2.1
  let G (p : T) := f p.1 p.2.1
  let C (p : T) := p.2.2
  let X (r : R) (i : J × Bool) := pick E G C ⟨r,i⟩
  have ha : iIndepFun (fun r z i => X r i z) (ν : Measure (Sample I)) := by
    refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (X := X)
      (process_gaussian hj E G C) (fun _ _ => (pick_meas _ _ _ _).aemeasurable) ?_
    intro r s hrs i j
    exact pick_cov_zero hj E G C ⟨r,i⟩ ⟨s,j⟩ (h r s hrs _ _) (h s r hrs.symm _ _)
  exact ha.comp (fun _ => rejoin) fun _ => rejoin_meas

theorem independent_pull {Ω Ξ U : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace U] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype R]
    {g : Ω → Ξ} (hg : Measurable g) {v : R → Ξ → U} (hv : ∀ r, Measurable (v r))
    (h : iIndepFun v (μ.map g)) : iIndepFun (fun r => v r ∘ g) μ := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun r => (hv r).aemeasurable)] at h
  have hm := measurable_pi_iff.mpr hv
  simp only [Measure.map_map hm hg,Measure.map_map (hv _) hg] at h
  exact (iIndepFun_iff_map_fun_eq_pi_map
    (fun r => ((hv r).comp hg).aemeasurable)).mpr h

end Local.Shift
end PeresOne.Lattice
end
end PartSeparateGroups
end ArchiveIndependentBlocks

section ArchiveIndependentAnnuli
section PartLayerOverlap

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local

namespace Rings

variable {N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {π : ProbabilityMeasure (Env 4 N)}

variable {ν : ProbabilityMeasure (Sample (Labels N))} {P : ProbabilityMeasure (Layers N)}

open Shift TopologicalSpace

theorem same_mean {I : Type} {v : ProbabilityMeasure (Sample I)}
    {F : I → Profile B} (hj : Joint b F v) {i j : I} (he : (F i).mean = (F j).mean) :
    ∀ᵐ z ∂(v : Measure (Sample I)), z i = z j := by
  let e := fun _ : Unit => i
  let f := fun _ : Unit => j
  have hd := process_equal hj hj e f e e (by
    intro x y
    simp only [diff,e,f,greenMatrix,he])
  have ht : ∀ᵐ z ∂(v.map (relative e f) : Measure (Sample Unit)), z () = 0 := by
    rw [hd,ProbabilityMeasure.toMeasure_map]
    apply (ae_map_iff (relative_meas e e).aemeasurable ?_).mpr
    · exact Eventually.of_forall fun z => sub_self _
    · exact measurableSet_eq_fun (measurable_pi_apply ()) measurable_const
  rw [ProbabilityMeasure.toMeasure_map] at ht
  exact (ae_of_ae_map (relative_meas e f).aemeasurable ht).mono fun _ hz => sub_eq_zero.mp hz

theorem JointLayers.equal {h : Kernel φ B} {hN : 0 < N} (hj : JointLayers b h hN P)
    {j k : ℕ} {s t : Slot N} (hn : s.val.1 = t.val.1)
    (ht : s.val.2-j = t.val.2-k) :
    ∀ᵐ u ∂(P : Measure (Layers N)), u j s = u k t := by
  have ha (x : Domain 4) : ∀ᵐ u ∂(P : Measure (Layers N)), u j s x = u k t x := by
    have hc := same_mean (i := (j,s,x)) (j := (k,t,x)) hj (by
      ext z
      simp only [labels,layer,Profile.mean,profile,hn,ht])
    rw [ProbabilityMeasure.toMeasure_map] at hc
    exact ae_of_ae_map read_meas.aemeasurable hc
  let _ : Nonempty (Domain 4) := ⟨clip 4 0⟩
  have hb := ae_all_iff.mpr fun n => ha (denseSeq (Domain 4) n)
  filter_upwards [hb] with u hu
  exact DFunLike.coe_injective ((denseRange_denseSeq (Domain 4)).equalizer
    (u j s).continuous (u k t).continuous (funext hu))

theorem JointLayers.simultaneous {h : Kernel φ B} {hN : 0 < N} (hj : JointLayers b h hN P) :
    ∀ᵐ u ∂(P : Measure (Layers N)), ∀ (j k : ℕ) (s t : Slot N),
      s.val.1 = t.val.1 → s.val.2-j = t.val.2-k → u j s = u k t := by
  simp only [ae_all_iff]
  exact fun _ _ _ _ hn ht => hj.equal hn ht

end Rings

end PeresOne.Lattice
end
end PartLayerOverlap

section PartSite

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local

namespace Rings

variable {N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {π : ProbabilityMeasure (Env 4 N)}

variable {ν : ProbabilityMeasure (Sample (Labels N))} {P : ProbabilityMeasure (Layers N)}

open Chart Chart.Layout
variable {j k : ℕ} {y w z : ℂ}

def good (j : ℕ) (y : ℂ) := ‖y‖ + 4*stepSize j ≤ 4

theorem origin : good 0 0 := by norm_num [good,stepSize]

def place (j : ℕ) (y x : ℂ) : ℂ := y + stepSize j • x

theorem place_cont (j : ℕ) (y : ℂ) : Continuous (place j y) := by
  unfold place
  fun_prop

theorem place_sub (j : ℕ) (y x v : ℂ) :
    place j y x - place j y v = stepSize j • (x-v) := by
  rw [place,place,add_sub_add_left_eq_sub,smul_sub]

theorem place_dist (j : ℕ) (y x : ℂ) :
    dist (place j y x) y = stepSize j * ‖x‖ := by
  rw [dist_eq_norm,place,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (step_pos j).le]

def active (x : Domain 4) : ℂ :=
  if mask x.val = 0 then 2 else x.val

theorem active_bound (x : Domain 4) : 7/4 < ‖active x‖ ∧ ‖active x‖ < 13/4 := by
  unfold active
  split
  · norm_num
  · next h => exact mask_bound h

def address (j : ℕ) (y : ℂ) (i : Index 4 N) : Labels N :=
  (j,i.1,clip 4 (place j y (active i.2)))

theorem unclip (hg : good j y) (x : Domain 4) :
    (clip 4 (place j y (active x))).val = place j y (active x) := by
  have he : ‖place j y (active x)‖ ≤ ((4:ℕ):ℝ) := by
    refine (norm_add_le y _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg (step_pos j).le]
    have h := mul_le_mul_of_nonneg_left (show ‖active x‖ ≤ 4 by
      linarith only [(active_bound x).2]) (step_pos j).le
    unfold good at hg
    norm_num
    linarith only [h,hg]
  exact congrArg Subtype.val (clip_eq (K := 4) ⟨_,(Complex.abs_re_le_norm _).trans he,
    (Complex.abs_im_le_norm _).trans he⟩)

def move (j : ℕ) (y : ℂ) (u : Layers N) : Env 4 N :=
  fun s => ⟨fun x => u j s (clip 4 (place j y x.val)),(u j s).continuous.comp
    ((clip_cont 4).comp ((place_cont j y).comp continuous_subtype_val))⟩

def draw (j : ℕ) (y : ℂ) (u : Layers N) := cut (move j y u)

theorem move_meas (j : ℕ) (y : ℂ) : Measurable (move (N := N) j y) := by
  apply Measurable.of_eval
  intro s
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  change Measurable (fun u : Layers N => u j s (clip 4 (place j y x.val)))
  exact (ContinuousMap.measurable_eval (clip 4 (place j y x.val))).comp
    ((measurable_pi_apply s).comp (measurable_pi_apply j))

theorem draw_meas (j : ℕ) (y : ℂ) : Measurable (draw (N := N) j y) :=
  cut_meas.comp (move_meas j y)

def color (v : Data 4 N) : Data 4 N := fun i => mask i.2.val • v i

theorem color_meas : Measurable (color (N := N)) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_const (a := mask i.2.val)).smul (measurable_pi_apply _)

def relativeAt (j : ℕ) (y : ℂ) :=
  Shift.relative (address (N := N) j y) (address j y ∘ base)

theorem draw_eq (j : ℕ) (y : ℂ) :
    readout ∘ draw (N := N) j y = color ∘ relativeAt j y ∘ read := by
  funext u i
  by_cases h : mask i.2.val = 0 <;>
    simp [draw,readout,cut,move,color,relativeAt,Shift.relative,read,address,active,h,base]

theorem draw_zero : draw (N := N) 0 0 = cut ∘ main := by
  funext u
  have hm : move 0 0 u = main u := by
    ext s x <;> simp [move,main,place,stepSize,clip_eq]
  rw [draw,hm,Function.comp_apply]

end Rings

end PeresOne.Lattice
end
end PartSite

section PartRingDelta

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local

namespace Rings

variable {N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {π : ProbabilityMeasure (Env 4 N)}

variable {ν : ProbabilityMeasure (Sample (Labels N))} {P : ProbabilityMeasure (Layers N)}

open Chart Chart.Layout
variable {j k : ℕ} {y w z : ℂ}

def zone (j : ℕ) (y : ℂ) : Set ℂ :=
  {z | stepSize j < dist z y ∧ dist z y < 4*stepSize j}

def ref (i : Labels N) : Labels N := (i.1,base i.2)

def delta (i : Labels N) :=
  rel i.2.2.val i.2.1.val.1 (i.2.1.val.2-i.1) N (0-i.1)

theorem tiny (g : Geometry 4 b N 1) (i : Labels N) (l : ℕ) :
    rad i.2.1.val.1 (i.2.1.val.2-i.1) l ≤ stepSize i.1 / 12 := by
  rw [shrink_rad i.2.1.property.2,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (g.small _ i.2.1.property.1 _ i.2.1.property.2 l) (step_pos _).le

theorem delta_support (g : Geometry 4 b N 1) (i : Labels N) (hz : delta i z ≠ 0) :
    dist i.2.2.val z ≤ stepSize i.1 / 12 := by
  by_contra! h
  exact hz (sub_eq_zero.mpr ((Radial.pot_outside (g.start.trans_le i.2.1.property.1)
    _ _ (fun l => (tiny g i l).trans h.le)).trans
    (Radial.pot_outside g.start _ _ (fun l => (tiny g (ref i) l).trans h.le)).symm))

theorem test_support (g : Geometry 4 b N 1) (h : Kernel φ B) (i : Labels N)
    (hz : (labels h g.start i).mean z ≠ 0) :
    dist i.2.2.val z ≤ stepSize i.1 / 12 := by
  by_contra! hgt
  apply hz
  rw [Profile.mean,sum_eq_zero,zero_div]
  intro l _
  exact not_ne_iff.mp fun h' => hgt.not_ge
    ((h.scaled_support _ (rad_pos _ _ l) _ h').trans (tiny g i l))

theorem delta_solves (g : Geometry 4 b N 1) (h : Kernel Radial.density B) (i : Labels N) :
    Solves b (delta i) (labels h g.start i).mean (labels h g.start (ref i)).mean := by
  refine ⟨rel_c2 _ _ _ _ _,fun z hz => ?_,fun z => ?_⟩
  · have hm := g.margin
    have hu := (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add i.2.2.property.1 i.2.2.property.2)
    have hs : stepSize i.1 ≤ 1 := (step_anti (Nat.zero_le _)).trans_eq (by simp [stepSize])
    norm_num at hm hu
    linarith only [norm_center i.2.2.val z,delta_support g i hz,hs,hm,hu]
  · simpa only [deriv_id,norm_one,one_pow,one_mul,id_eq,Function.comp_id] using!
      rel_lap (F := id) differentiable_id h (g.start.trans_le i.2.1.property.1) g.start
        (i.2.1.val.2-i.1) (0-i.1) i.2.2.val z

theorem in_zone (hg : good j y) (i : Index 4 N)
    (he : dist (address j y i).2.2.val z ≤ stepSize j / 12) : z ∈ zone j y := by
  rw [show (address j y i).2.2.val = _ from unclip hg i.2] at he
  let v := place j y (active i.2)
  have h₁ := dist_triangle v z y
  have h₂ := dist_triangle z v y
  rw [dist_comm z v] at h₂
  have hp := step_pos j
  have hl := mul_lt_mul_of_pos_left (active_bound i.2).1 hp
  have hu := mul_lt_mul_of_pos_left (active_bound i.2).2 hp
  exact ⟨by linarith only [hl,h₁,he,place_dist j y (active i.2),hp],
    by linarith only [hu,h₂,he,place_dist j y (active i.2),hp]⟩

end Rings

end PeresOne.Lattice
end
end PartRingDelta

section PartSeparate

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local

namespace Rings

variable {N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {π : ProbabilityMeasure (Env 4 N)}

variable {ν : ProbabilityMeasure (Sample (Labels N))} {P : ProbabilityMeasure (Layers N)}

open Chart Chart.Layout
variable {j k : ℕ} {y w z : ℂ}

abbrev matrix (b : ℕ) (h : Kernel Radial.density B) (hN : 0 < N) :=
  greenMatrix b (labels h hN)

def row (A : Labels N → Labels N → ℝ) (i p : Labels N) :=
  A i p - A (ref i) p

theorem row_eval (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (i p : Labels N) : row (matrix b h g.start) i p =
      ∫ z, delta i z * (labels h g.start p).mean z := by
  have he (m : Labels N) : Interior b 1 (labels h g.start m) := layer_interior g h _ _
  exact (delta_solves g h i).interior_response (he i) (he _) (he p)

theorem row_zero (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hg : good j y) (hk : good k w) (hd : Disjoint (zone j y) (zone k w))
    (i p : Index 4 N) : row (matrix b h g.start) (address j y i) (address k w p) = 0 := by
  rw [row_eval g h]
  have hz (z : ℂ) : delta (address j y i) z * (labels h g.start (address k w p)).mean z = 0 := by
    by_contra ht
    exact Set.disjoint_left.mp hd (in_zone hg i (delta_support g _ (left_ne_zero_of_mul ht)))
      (in_zone hk p (test_support g h _ (right_ne_zero_of_mul ht)))
  simp only [hz,integral_zero]

theorem separated (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hg : good j y) (hk : good k w) (hd : Disjoint (zone j y) (zone k w))
    (i p : Index 4 N) :
    row (matrix b h g.start) (address j y i) (address k w p) -
      row (matrix b h g.start) (address j y i) (address k w (base p)) = 0 :=
  sub_eq_zero.mpr ((row_zero g h hg hk hd i p).trans (row_zero g h hg hk hd i (base p)).symm)

end Rings

end PeresOne.Lattice
end
end PartSeparate

section PartDilate

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local

namespace Rings

variable {N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {π : ProbabilityMeasure (Env 4 N)}

variable {ν : ProbabilityMeasure (Sample (Labels N))} {P : ProbabilityMeasure (Layers N)}

open Chart Chart.Layout
variable {j k : ℕ} {y w z : ℂ}

theorem scaled_at (φ : ℂ → ℝ) (j : ℕ) (y x z : ℂ) (r : ℝ) :
    scaled φ (place j y x) (stepSize j * r) (place j y z) =
      scaled φ x r z / stepSize j ^ 2 := by
  have hp := step_pos j
  rw [scaled,scaled,place_sub,smul_smul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ hp.ne',
    mul_one,mul_pow,mul_comm (stepSize j ^ 2),div_div]

def charge (j : ℕ) := Real.log (stepSize j ^ 2) / (4*Radial.mass)

theorem profile_at (j : ℕ) {r : ℝ} (hr : 0 < r) (x : ℂ) :
    Radial.profile (stepSize j * r) (stepSize j • x) = Radial.profile r x - charge j := by
  have hp := step_pos j
  rw [Radial.profile,Radial.profile,charge,norm_smul,Real.norm_of_nonneg hp.le,
    mul_pow,mul_pow,mul_div_mul_left _ _ (by positivity : stepSize j ^ 2 ≠ 0),
    Real.log_mul (by positivity) (by positivity)]
  ring

theorem potential_at {n : ℕ} {t : ℤ} (hn : 0 < n) (ht : t ∈ shifts n)
    (j : ℕ) (y x z : ℂ) :
    Radial.potential n (t-j) (place j y x) (place j y z) =
      Radial.potential n t x z - charge j := by
  simp only [Radial.potential,place_sub,shrink_rad ht,profile_at j (rad_pos _ _ _),
    sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div]
  rw [mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem test_at (h : Kernel φ B) (hN : 0 < N) (hg : good j y)
    (i : Index 4 N) (z : ℂ) :
    (labels h hN (address j y i)).mean (place j y z) =
      (labels h hN (address 0 0 i)).mean z / stepSize j ^ 2 := by
  simp only [Profile.mean,labels,layer,profile,address,unclip hg,unclip origin,
    shrink_rad i.1.property.2,scaled_at]
  simp only [place,stepSize,pow_zero,one_smul,zero_add,one_mul,←Finset.sum_div]
  ring

theorem delta_at (hN : 0 < N) (hg : good j y) (i : Index 4 N) (z : ℂ) :
    delta (address j y i) (place j y z) = delta (address 0 0 i) z := by
  have h0 : (0:ℤ) ∈ shifts N := (baseSlot N).property.2
  simp only [delta,address,unclip hg,unclip origin,rel,
    potential_at (hN.trans_le i.1.property.1) i.1.property.2 j,
    potential_at hN h0 j,sub_sub_sub_cancel_right]
  simp only [place,stepSize,pow_zero,one_smul,zero_add,Nat.cast_zero,sub_zero]

end Rings

end PeresOne.Lattice
end
end PartDilate

section PartRowScale

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local

namespace Rings

variable {N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {π : ProbabilityMeasure (Env 4 N)}

variable {ν : ProbabilityMeasure (Sample (Labels N))} {P : ProbabilityMeasure (Layers N)}

open Chart Chart.Layout
variable {j k : ℕ} {y w z : ℂ}

theorem change_area {f v : ℂ → ℝ} (j : ℕ) (y : ℂ)
    (he : ∀ z, f (place j y z) = v z / stepSize j ^ 2) :
    (∫ z, f z) = ∫ z, v z := by
  have hp := step_pos j
  have hu := Measure.integral_comp_smul_of_nonneg volume (fun z => f (y+z)) (stepSize j)
    (hR := hp.le)
  change (∫ z, f (place j y z)) = _ at hu
  simp only [he,integral_div,Complex.finrank_real_complex,smul_eq_mul,
    integral_add_left_eq_self f y] at hu
  rw [←div_eq_inv_mul] at hu
  exact (div_left_inj₀ (by positivity : stepSize j ^ 2 ≠ 0)).mp hu.symm

theorem row_match (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hg : good j y) (i p : Index 4 N) :
    row (matrix b h g.start) (address j y i) (address j y p) =
      row (matrix b h g.start) (address 0 0 i) (address 0 0 p) := by
  rw [row_eval g h,row_eval g h]
  apply change_area j y
  intro z
  rw [delta_at g.start hg,test_at h g.start hg,←mul_div_assoc]

theorem same_relative (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hj : Joint b (labels h g.start) ν) (hg : good j y) :
    ν.map (relativeAt j y) = ν.map (relativeAt 0 0) := by
  apply Shift.process_equal hj hj
  intro i p
  exact congrArg₂ (· - ·) (row_match g h hg i p) (row_match g h hg i (base p))

end Rings

end PeresOne.Lattice
end
end PartRowScale

section PartRingBorel

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local

namespace Rings

variable {N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {π : ProbabilityMeasure (Env 4 N)}

variable {ν : ProbabilityMeasure (Sample (Labels N))} {P : ProbabilityMeasure (Layers N)}

open Chart Chart.Layout
variable {j k : ℕ} {y w z : ℂ}

theorem measurable_env {Ω : Type} [MeasurableSpace Ω] {f : Ω → Env 4 N}
    (hf : Measurable (readout ∘ f)) : Measurable f := by
  apply Measurable.of_eval
  intro s
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact (measurable_pi_apply (s,x)).comp hf

theorem read_space :
    (inferInstance : MeasurableSpace (Env 4 N)) =
      MeasurableSpace.comap readout inferInstance := by
  apply le_antisymm _ (measurable_iff_comap_le.mp readout_meas)
  have he := @measurable_env N (Env 4 N)
    (MeasurableSpace.comap readout inferInstance) id (comap_measurable readout)
  simpa only [MeasurableSpace.comap_id] using measurable_iff_comap_le.mp he

theorem read_ext {μ ξ : Measure (Env 4 N)} (he : μ.map readout = ξ.map readout) : μ = ξ := by
  ext s hs
  obtain ⟨t,ht,rfl⟩ := (read_space (N := N)).le s hs
  rw [←Measure.map_apply readout_meas ht,he,Measure.map_apply readout_meas ht]

theorem draw_law (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hj : JointLayers b h g.start P) (hg : good j y) :
    P.map (draw j y) = localLaw (P.map main) := by
  have he := congrArg (fun u : ProbabilityMeasure (Data 4 N) =>
    (u : Measure (Data 4 N)).map color) (same_relative g h hj hg)
  have hm (r : ℕ) (x : ℂ) : Measurable (relativeAt (N := N) r x) :=
    Shift.relative_meas _ _
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map color_meas (hm _ _),
    Measure.map_map (color_meas.comp (hm _ _)) read_meas,Function.comp_assoc] at he
  apply Subtype.ext
  change (P.map (draw j y) : Measure (Env 4 N)) =
    (localLaw (P.map main) : Measure (Env 4 N))
  apply read_ext
  simp only [localLaw,ProbabilityMeasure.toMeasure_map,Measure.map_map cut_meas main_meas,
    ←draw_zero,Measure.map_map readout_meas (draw_meas _ _),draw_eq]
  exact he

end Rings

end PeresOne.Lattice
end
end PartRingBorel

section PartRingIndep

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local

namespace Rings

variable {N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {π : ProbabilityMeasure (Env 4 N)}

variable {ν : ProbabilityMeasure (Sample (Labels N))} {P : ProbabilityMeasure (Layers N)}

open Chart Chart.Layout
variable {j k : ℕ} {y w z : ℂ}

open ProbabilityTheory
variable {R : Type}

theorem independent_env {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {v : R → Ω → Env 4 N} (h : iIndepFun (fun r => readout ∘ v r) μ) :
    iIndepFun v μ := by
  change iIndep (fun r => MeasurableSpace.comap (v r) inferInstance) μ
  rw [read_space]
  simp only [MeasurableSpace.comap_comp]
  exact h

theorem independent_data (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hj : Joint b (labels h g.start) ν)
    (d : R → ℕ) (u : R → ℂ) (hg : ∀ r, good (d r) (u r))
    (hd : Pairwise fun r s => Disjoint (zone (d r) (u r)) (zone (d s) (u s))) :
    iIndepFun (fun r => relativeAt (d r) (u r)) (ν : Measure (Sample (Labels N))) := by
  refine Shift.independent hj (fun r => address (d r) (u r))
    (fun r => address (d r) (u r) ∘ base) ?_
  intro r s hrs i p
  exact separated g h (hg r) (hg s) (hd hrs) i p

theorem draw_independent [Fintype R] (g : Geometry 4 b N 1) (h : Kernel Radial.density B)
    (hj : JointLayers b h g.start P)
    (d : R → ℕ) (u : R → ℂ) (hg : ∀ r, good (d r) (u r))
    (hd : Pairwise fun r s => Disjoint (zone (d r) (u r)) (zone (d s) (u s))) :
    iIndepFun (fun r => draw (d r) (u r)) (P : Measure (Layers N)) := by
  have ha := independent_data g h hj d u hg hd
  rw [ProbabilityMeasure.toMeasure_map] at ha
  have hm (r : R) : Measurable (relativeAt (N := N) (d r) (u r)) := Shift.relative_meas _ _
  have hb := Shift.independent_pull read_meas hm ha
  apply independent_env
  simp only [draw_eq]
  exact hb.comp (fun _ => color) fun _ => color_meas

end Rings

end PeresOne.Lattice
end
end PartRingIndep
end ArchiveIndependentAnnuli

section ArchiveExteriorIdentity
section PartRemainder

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local

namespace Rings

variable {N b : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {π : ProbabilityMeasure (Env 4 N)}

variable {ν : ProbabilityMeasure (Sample (Labels N))} {P : ProbabilityMeasure (Layers N)}

open Chart Chart.Layout
variable {j k : ℕ} {y w z : ℂ}

def coarse (u : Layers N) (j : ℕ) (x : ℂ) := u j (baseSlot N) (clip 4 x)

theorem coarse_cont (j : ℕ) :
    Continuous (fun p : Layers N × ℂ => coarse p.1 j p.2) := by
  have hm : Continuous (fun p : Layers N × ℂ => p.1 j (baseSlot N)) := by fun_prop
  exact hm.eval ((clip_cont 4).comp continuous_snd)

def Aligned (u : Layers N) :=
  ∀ (j k : ℕ) (s t : Slot N),
    s.val.1 = t.val.1 → s.val.2-j = t.val.2-k → u j s = u k t

theorem remainder_eq {u : Layers N} (hu : Aligned u) {n : ℕ}
    (hn : N ≤ n) (hj : 4*j ≤ n) (y : ℂ) (hl : 2 ≤ ‖z‖) (hz : ‖z‖ ≤ 3) :
    field (main u) n 0 (place j y z) - field (draw j y u) n j z =
      coarse u j (place j y z) := by
  have he : N ≤ n ∧ (0:ℤ) ∈ shifts n := ⟨hn,(baseSlot n).property.2⟩
  have ht : N ≤ n ∧ (j:ℤ) ∈ shifts n := ⟨hn,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have hp := hu 0 j ⟨(n,0),he⟩ ⟨(n,j),ht⟩ rfl (by dsimp; omega)
  have hc : (clip 4 z).val = z := congrArg Subtype.val
    (clip_eq (K := 4) ⟨z,(Complex.abs_re_le_norm z).trans (by norm_num; linarith),
      (Complex.abs_im_le_norm z).trans (by norm_num; linarith)⟩)
  simp only [main,field,dite_eq_left he,dite_eq_left ht,draw,cut_on hl hz,move,ContinuousMap.coe_mk,coarse,hc,hp,
    sub_sub_cancel]

theorem remainder_ae {h : Kernel φ B} {hN : 0 < N} (hj : JointLayers b h hN P) :
    ∀ᵐ u ∂(P : Measure (Layers N)), ∀ (j : ℕ) (y : ℂ), ∀ᶠ n in atTop,
      ∀ z : ℂ, 2 ≤ ‖z‖ → ‖z‖ ≤ 3 →
      field (main u) n 0 (place j y z) - field (draw j y u) n j z =
        coarse u j (place j y z) := by
  filter_upwards [hj.simultaneous] with u hu
  intro j y
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (4*j)] with n hn ht
  exact fun _ hl hz => remainder_eq hu hn ht y hl hz

end Rings

end PeresOne.Lattice
end
end PartRemainder
end ArchiveExteriorIdentity

section ArchiveRadialProbes
section PartCenterProbe

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings

namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {x y z : ℂ}

abbrev Tag := ℕ × Bool
abbrev Spot := Tag × Domain 4
abbrev Total (N : ℕ) := Labels N ⊕ Spot
abbrev CenterField := Tag → C(Domain 4, ℝ × ℝ)
abbrev World (N : ℕ) := Layers N × CenterField

def factor (c : Bool) : ℝ := if c then 3/4 else 1

theorem factor_range (c : Bool) : 3/4 ≤ factor c ∧ factor c ≤ 1 := by
  cases c <;> norm_num [factor]

theorem factor_pos (c : Bool) : 0 < factor c :=
  lt_of_lt_of_le (by norm_num) (factor_range c).1

def width (N : ℕ) (i : Tag) : ℝ := stepSize i.1 * (stepSize N * factor i.2)

theorem width_pos (N : ℕ) (i : Tag) : 0 < width N i :=
  mul_pos (step_pos _) (mul_pos (step_pos _) (factor_pos _))

theorem width_le (N : ℕ) (i : Tag) : width N i ≤ stepSize N :=
  (mul_le_of_le_one_left (mul_pos (step_pos _) (factor_pos _)).le
    (show stepSize i.1 ≤ 1 from (step_anti (Nat.zero_le _)).trans_eq (by simp [stepSize]))).trans
    (mul_le_of_le_one_right (step_pos _).le (factor_range _).2)

theorem step_small (g : Geometry 4 b N 1) : stepSize N ≤ 1/12 := by
  have he := g.small N le_rfl 0 (Chart.Layout.baseSlot N).property.2 0
  simpa only [stepSize,rad,sub_zero,Int.toNat_natCast,add_zero] using he

def single (h : Kernel φ B) (N : ℕ) (i : Tag) (x : ℂ) : Profile B where
  n := 1
  hn := one_pos
  center := x
  tol := width N i / 2
  R := fun k => width N i * stepSize k
  pos := fun k => mul_pos (width_pos _ _) (step_pos _)
  half := fun k => by unfold stepSize; rw [pow_succ]; ring
  f := fun k => scaled φ x (width N i * stepSize k)
  cont := fun _ _ => (h.cont.comp (by fun_prop)).div_const _
  nn := fun _ _ _ => div_nonneg (h.nn _) (sq_nonneg _)
  height := fun _ _ _ => div_le_div_of_nonneg_right (h.height _) (sq_nonneg _)
  support := fun k _ => h.scaled_support x (mul_pos (width_pos _ _) (step_pos _))

theorem single_mean (h : Kernel φ B) (N : ℕ) (i : Tag) (x : ℂ) :
    (single h N i x).mean = scaled φ x (width N i) := by
  ext z
  simp [single,Profile.mean,stepSize]

theorem single_int (g : Geometry 4 b N 1) (h : Kernel φ B) (i : Tag) (x : Domain 4) :
    Interior b 1 (single h N i x.val) := by
  have hu := (width_le N i).trans (step_small g)
  refine ⟨width N i / 2,half_pos (width_pos _ _),le_rfl,?_,?_,?_,
    fun k _ => h.area_le _ (mul_pos (width_pos _ _) (step_pos k)) (by positivity)⟩
  · intro l hl
    have hl' : l = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl)
    simp [single,stepSize,hl']
    linarith
  · intro l _
    exact (mul_le_of_le_one_right (width_pos _ _).le
      ((step_anti (Nat.zero_le l)).trans_eq (by simp [stepSize]))).trans hu
  · have hx := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add x.property.1 x.property.2)
    have hm := g.margin
    change ‖x.val‖ + 2 * (width N i / 2) + 1/4 ≤ (b:ℝ)
    norm_num at hm hx
    linarith only [hu,hx,hm]

def testsAt (h : Kernel φ B) (hN : 0 < N) : Total N → Profile B :=
  Sum.elim (labels h hN) (fun p => single h N p.1 p.2.val)

theorem tests_interior (g : Geometry 4 b N 1) (h : Kernel φ B) (i : Total N) :
    Interior b 1 (testsAt h g.start i) := by
  cases i with
  | inl p => exact layer_interior g h _ _
  | inr p => exact single_int g h _ _

end Center
end PeresOne.Lattice
end
end PartCenterProbe

section PartCenterPull

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings

namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {x y z : ℂ}

variable {ν : ProbabilityMeasure (Sample (Total N))} {P : ProbabilityMeasure (World N)}

section Pull
variable {I J : Type} {ν' : ProbabilityMeasure (Sample I)} {F : I → Profile B}

def restrictData (f : J → I) (z : Sample I) : Sample J := fun i => z (f i)

theorem restrict_meas (f : J → I) : Measurable (restrictData f) := by
  unfold restrictData
  fun_prop

theorem pull_joint (hj : Joint b F ν') (f : J → I) :
    Joint b (F ∘ f) (ν'.map (restrictData f)) := by
  intro s
  let e (i : s) := f i.val
  have he : (ν'.map (restrictData f)).map (ScaleProcess.eval (fun i : s => i.val)) =
      ν'.map (ScaleProcess.eval e) := by
    apply Subtype.ext
    change ((ν'.map (restrictData f)).map (ScaleProcess.eval (fun i : s => i.val)) : Measure (Twin s)) =
      (ν'.map (ScaleProcess.eval e) : Measure (Twin s))
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map (eval_meas _) (restrict_meas _)]
    rfl
  rw [he]
  exact hj.apply e

theorem agree_joint (hj : Joint b F ν') {X : Type} [MeasurableSpace X]
    {f : Sample I → X} {g : X → Sample I} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ i, ∀ᵐ z ∂(ν' : Measure (Sample I)), g (f z) i = z i) :
    Joint b F ((ν'.map f).map g) := by
  intro s
  let e := fun i : s => i.val
  have ha : ScaleProcess.eval e ∘ g ∘ f =ᵐ[(ν' : Measure (Sample I))] ScaleProcess.eval e := by
    have hu := ae_all_iff.mpr fun i : s => he (e i)
    filter_upwards [hu] with z hz
    exact Prod.ext (funext fun i => congrArg Prod.fst (hz i))
      (funext fun i => congrArg Prod.snd (hz i))
  have hm : ((ν'.map f).map g).map (ScaleProcess.eval e) = ν'.map (ScaleProcess.eval e) := by
    apply Subtype.ext
    change (((ν'.map f).map g).map (ScaleProcess.eval e) : Measure (Twin s)) =
      (ν'.map (ScaleProcess.eval e) : Measure (Twin s))
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map hg hf,
      Measure.map_map (eval_meas _) (hg.comp hf)]
    exact Measure.map_congr ha
  rw [hm]
  exact hj s

end Pull

def aux (i : Tag) (p : Index 4 N) : Total N := Sum.inr (i,p.2)

theorem aux_bound (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M)
    (i : Tag) : Growth.Bound (testsAt h g.start ∘ aux i) b 1 (M / width N i ^ 3) := by
  have hp := width_pos N i
  have hm := hl.1
  refine ⟨g.start,by positivity,fun p => tests_interior g h _,?_⟩
  intro s x y z
  change |(single h N i x.val).mean z - (single h N i y.val).mean z| ≤ _
  rw [single_mean,single_mean]
  refine (scaled_diff hl hp _ _ _).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))) dist_nonneg

end Center
end PeresOne.Lattice
end
end PartCenterPull

section PartCenterWorld

noncomputable section
open Finset Filter Topology MeasureTheory
namespace PeresOne.Lattice
open Network Walk ScaleProcess Window Local Rings

namespace Center

variable {N b j k : ℕ} {a B M : ℝ} {φ : ℂ → ℝ} {x y z : ℂ}

variable {ν : ProbabilityMeasure (Sample (Total N))} {P : ProbabilityMeasure (World N)}

def mkWorld (z : Sample (Total N)) : World N :=
  (assemble (restrictData Sum.inl z),
   fun i => build (restrictData (aux i) z) (Chart.Layout.baseSlot N))

theorem world_meas : Measurable (mkWorld (N := N)) := by
  apply Measurable.prodMk (assemble_meas.comp (restrict_meas _))
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_pi_apply (Chart.Layout.baseSlot N)).comp (build_meas.comp (restrict_meas (aux i)))

def allRead (u : World N) : Sample (Total N) :=
  Sum.elim (Rings.read u.1) (fun p => u.2 p.1 p.2)

theorem all_meas : Measurable (allRead (N := N)) := by
  apply measurable_pi_iff.mpr
  intro i
  cases i with
  | inl p => exact (measurable_pi_apply p).comp (read_meas.comp measurable_fst)
  | inr p =>
    change Measurable (fun u : World N => u.2 p.1 p.2)
    exact (ContinuousMap.measurable_eval p.2).comp ((measurable_pi_apply p.1).comp measurable_snd)

def Full (b : ℕ) (h : Kernel φ B) (hN : 0 < N) (P : ProbabilityMeasure (World N)) :=
  Joint b (testsAt h hN) (P.map allRead)

theorem world_exists (g : Geometry 4 b N 1) (h : Kernel φ B) (hl : Regular φ M) :
    ∃ P, Full b h g.start P := by
  obtain ⟨ν,hj,_⟩ := joint_exists h.positive zero_lt_one (tests_interior g h)
  refine ⟨ν.map mkWorld,agree_joint hj world_meas all_meas ?_⟩
  intro i
  cases i with
  | inl p =>
    have ht := same_point (ν := ν.map (restrictData Sum.inl)) g h hl (pull_joint hj Sum.inl) p
    rw [ProbabilityMeasure.toMeasure_map] at ht
    exact ae_of_ae_map (restrict_meas Sum.inl).aemeasurable ht
  | inr p =>
    have ht := Growth.point_ae (aux_bound g h hl p.1) (pull_joint hj (aux p.1))
      (Chart.Layout.baseSlot N) p.2
    rw [ProbabilityMeasure.toMeasure_map] at ht
    exact ae_of_ae_map (restrict_meas (aux p.1)).aemeasurable ht

theorem Full.layers {h : Kernel φ B} {hN : 0 < N} (hj : Full b h hN P) :
    JointLayers b h hN (P.map Prod.fst) := by
  have he : (P.map Prod.fst).map Rings.read = (P.map allRead).map (restrictData Sum.inl) := by
    apply Subtype.ext
    change ((P.map Prod.fst).map Rings.read : Measure (Sample (Labels N))) =
      ((P.map allRead).map (restrictData Sum.inl) : Measure (Sample (Labels N)))
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map read_meas measurable_fst,
      Measure.map_map (restrict_meas _) all_meas]
    rfl
  unfold JointLayers
  rw [he]
  exact pull_joint hj Sum.inl

instance world_polish (N : ℕ) : PolishSpace (World N) := PolishSpace.mk

end Center
end PeresOne.Lattice
end
end PartCenterWorld
end ArchiveRadialProbes
