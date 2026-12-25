import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage10
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage09
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral

section ArchiveIncrementNets
section PartLinkSpace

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

variable {x₀ : ℂ} {J₀ : ℕ}

theorem domain_norm (r : Domain 4) : ‖r.val‖ ≤ 8 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  exact (add_le_add r.property.1 r.property.2).trans_eq (by norm_num)

theorem close_place (r : Domain 4) (hy : dist x₀ y₀ ≤ stepSize j / 4) :
    dist (place j y₀ r.val) x₀ ≤ 9 * stepSize j := by
  refine (dist_triangle _ y₀ x₀).trans ?_
  rw [place_dist,dist_comm y₀ x₀]
  linarith only [mul_le_mul_of_nonneg_left (domain_norm r) (step_pos j).le,hy,step_pos j]

theorem clipped {z : ℂ} (hlate : Late N J₀) (hj : J₀ ≤ j) (hx : ‖x₀‖ ≤ 16/5)
    (hz : dist z x₀ ≤ 9*stepSize j) : (clip 4 z).val = z := by
  have he : stepSize N ≤ 1 := (step_anti (Nat.zero_le _)).trans_eq (by simp [stepSize])
  have hh : ‖z‖ ≤ ((4:ℕ):ℝ) := by
    have hu := dist_triangle z x₀ 0
    rw [dist_zero_right,dist_zero_right] at hu
    norm_num
    linarith only [he,step_anti hj,hz,hx,hlate.2,hu]
  exact congrArg Subtype.val (clip_eq (K := 4) ⟨_,(Complex.abs_re_le_norm _).trans hh,
    (Complex.abs_im_le_norm _).trans hh⟩)

theorem near_place (hlate : Late N J₀) (hj : J₀ ≤ j) (hx : ‖x₀‖ ≤ 16/5)
    (hy : dist x₀ y₀ ≤ stepSize j/4) (s : Aim N) (r : Domain 4) :
    Near N j x₀ (offset j s,placeIn j y₀ r) := by
  refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.le_of_lt_succ s.1.isLt) _,?_⟩
  have he := close_place r hy
  change dist (clip 4 _).val x₀ ≤ _
  rw [clipped hlate hj hx he]
  exact he

theorem near_anchor (hlate : Late N J₀) (hj : J₀ ≤ j) (hx : ‖x₀‖ ≤ 16/5)
    (hy : dist x₀ y₀ ≤ stepSize j/4) :
    Near N j x₀ ((j,false),clip 4 y₀) := by
  refine ⟨le_rfl, Nat.le_add_right _ _,?_⟩
  have he : dist y₀ x₀ ≤ 9*stepSize j := by rw [dist_comm]; linarith only [hy,step_pos j]
  change dist (clip 4 y₀).val x₀ ≤ _
  rw [clipped hlate hj hx he]
  exact he

theorem pair_dist (j : ℕ) (y : ℂ) (r t : Domain 4) :
    dist (place j y r.val) (place j y t.val) = stepSize j * dist r.val t.val := by
  rw [dist_eq_norm,place_sub,norm_smul,Real.norm_of_nonneg (step_pos j).le,dist_eq_norm]

theorem width_layer {i : Tag} (hi : j ≤ i.1) : width N i ≤ stepSize j := by
  have hm := step_pos N
  have hf := factor_pos i.2
  rw [width]
  exact (mul_le_of_le_one_right (step_pos _).le
    ((mul_le_of_le_one_right hm.le (factor_range _).2).trans
      ((step_anti (Nat.zero_le _)).trans_eq (by simp [stepSize])))).trans (step_anti hi)

end Energy

end Center
end PeresOne.Lattice
end
end PartLinkSpace

section PartLinkNet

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

variable {x₀ : ℂ} {J₀ : ℕ}

def make (l j : ℕ) (y : ℂ) (s : Aim N) (e : Bool) (r t : Domain 4) : Link :=
  ⟨(offset j s,placeIn j y r),if l = 0 then ((j,false),clip 4 y) else
    (offset j s,placeIn j y t),s.2.2,e⟩

theorem make_valid (hlate : Late N J₀) (hj : J₀ ≤ j) (hx : ‖x₀‖ ≤ 16/5)
    (hy : dist x₀ y₀ ≤ stepSize j/4) (s : Aim N) (e : Bool) (r t : Domain 4)
    (hd : dist r.val t.val ≤ 6*stepSize l) :
    Valid N l j x₀ (make l j y₀ s e r t) := by
  have ha := near_place hlate hj hx hy s r
  by_cases h : l = 0
  · subst l
    simp only [make,ite_true]
    have hb := near_anchor hlate hj hx hy
    refine ⟨ha,hb,?_⟩
    change dist (clip 4 _).val (clip 4 y₀).val +
      |width N (offset j s) - width N (j,false)| ≤ _
    have he : dist y₀ x₀ ≤ 9 * stepSize j := by rw [dist_comm]; linarith only [hy,step_pos j]
    rw [clipped hlate hj hx (close_place r hy),clipped hlate hj hx he,place_dist,
      show stepSize 0 = 1 by simp [stepSize]]
    have hw : |width N (offset j s) - width N (j,false)| ≤ stepSize j := by
      rw [abs_le]
      have h₁ : width N (offset j s) ≤ stepSize j := width_layer ha.lower
      have h₂ : width N (j,false) ≤ stepSize j := width_layer hb.lower
      constructor <;> linarith only [h₁,h₂,width_pos N (offset j s),width_pos N (j,false)]
    linarith only [hw,step_pos j,mul_le_mul_of_nonneg_left (domain_norm r) (step_pos j).le]
  · simp only [make,h,ite_false]
    refine ⟨ha,near_place hlate hj hx hy s t,?_⟩
    change dist (clip 4 _).val (clip 4 _).val + |width N (offset j s) - width N (offset j s)| ≤ _
    rw [clipped hlate hj hx (close_place r hy),clipped hlate hj hx (close_place t hy),
      pair_dist,sub_self,abs_zero,add_zero]
    linarith only [mul_le_mul_of_nonneg_left hd (step_pos j).le,mul_pos (step_pos j) (step_pos l)]

def pairs (l : ℕ) := (nodes 4 l ×ˢ nodes 4 (l-1)).filter fun p =>
  dist p.1.val p.2.val ≤ 6 * stepSize l

open scoped Classical in
def options (N l j : ℕ) (y : ℂ) : Finset Link :=
  ((univ : Finset (Aim N × Bool)) ×ˢ pairs l).image fun t =>
    make l j y t.1.1 t.1.2 t.2.1 t.2.2

theorem valid_of_mem (hlate : Late N J₀) (hj : J₀ ≤ j) (hx : ‖x₀‖ ≤ 16/5)
    (hy : dist x₀ y₀ ≤ stepSize j/4) {L : Link} (hL : L ∈ options N l j y₀) :
    Valid N l j x₀ L := by
  classical
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hL
  exact make_valid hlate hj hx hy _ _ _ _ (mem_filter.mp (mem_product.mp hp).2).2

theorem make_mem (s : Aim N) (e : Bool) {r t : Domain 4}
    (hr : r ∈ nodes 4 l) (ht : t ∈ nodes 4 (l-1)) (hd : dist r.val t.val ≤ 6*stepSize l) :
    make l j y₀ s e r t ∈ options N l j y₀ := by
  classical
  exact mem_image.mpr ⟨((s,e),(r,t)),mem_product.mpr ⟨mem_univ _,mem_filter.mpr
    ⟨mem_product.mpr ⟨hr,ht⟩,hd⟩⟩,rfl⟩

end Energy

end Center
end PeresOne.Lattice
end
end PartLinkNet

section PartLinkCount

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

def capacity (N : ℕ) := ((Fintype.card (Aim N × Bool) : ℝ) + 1) * (81*81)

theorem capacity_ge (N : ℕ) : 1 ≤ capacity N := by
  unfold capacity
  linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card (Aim N × Bool))]

theorem node_count (hl : k ≤ l) : ((nodes 4 k).card : ℝ) ≤ 81^(l+1) := by
  refine (nodes_card 4 k).trans ?_
  rw [pow_mul,pow_succ' (81:ℝ) l,show (2*((4:ℕ):ℝ)+1)^2 = 81 by norm_num]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num)
    (show (2:ℝ)^2 ≤ 81 by norm_num) _).trans (pow_le_pow_right₀ (by norm_num) hl)) (by norm_num)

theorem pair_count (l : ℕ) : ((pairs l).card : ℝ) ≤ (81*81)^(l+1) := by
  unfold pairs
  refine ((Nat.cast_le (α := ℝ)).mpr (card_filter_le _ _)).trans ?_
  rw [card_product,Nat.cast_mul,mul_pow]
  exact mul_le_mul (node_count le_rfl) (node_count (Nat.sub_le _ _))
    (Nat.cast_nonneg _) (by positivity)

theorem option_count (N l j : ℕ) (y : ℂ) :
    ((options N l j y).card : ℝ) ≤ capacity N ^ (l+1) := by
  classical
  unfold options
  refine ((Nat.cast_le (α := ℝ)).mpr card_image_le).trans ?_
  rw [card_product,Nat.cast_mul,card_univ,capacity,mul_pow]
  refine mul_le_mul ?_ (pair_count l) (Nat.cast_nonneg _) (by positivity)
  have hc := Nat.cast_nonneg (α := ℝ) (Fintype.card (Aim N × Bool))
  exact (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by linarith only [hc]) (by omega))

end Energy

end Center
end PeresOne.Lattice
end
end PartLinkCount

section PartLinkChain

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

theorem snap_limit (r : Domain 4) : Tendsto (fun l => snap l r) atTop (𝓝 r) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have he : Tendsto (fun l => 2 * stepSize l) atTop (𝓝 0) := by
    simpa only [mul_zero] using step_limit.const_mul (2:ℝ)
  refine squeeze_zero (fun _ => dist_nonneg) (fun l => ?_) he
  rw [dist_comm]
  exact snap_dist l r

theorem snap_pair (l : ℕ) (r : Domain 4) :
    dist (snap (l+1) r).val (snap l r).val ≤ 6 * stepSize (l+1) := by
  refine (dist_triangle _ r.val _).trans ?_
  rw [dist_comm _ r.val]
  refine (add_le_add (snap_dist (l+1) r) (snap_dist l r)).trans_eq ?_
  rw [stepSize,pow_succ,stepSize]
  ring

theorem orient (v : World N) (j : ℕ) (y : ℂ) :
    ∃ (s : Aim N) (e : Bool) (r : Domain 4),
      peak v j y = direction e * value v j y s r := by
  obtain ⟨s,r,he⟩ := peak_at v j y
  rcases le_total 0 (value v j y s r) with h | h
  · exact ⟨s,true,r,by rw [he,abs_of_nonneg h]; simp [direction]⟩
  · exact ⟨s,false,r,by rw [he,abs_of_nonpos h]; simp [direction]⟩

theorem chain_start (v : World N) (j : ℕ) (y : ℂ) (s : Aim N) (e : Bool) (r : Domain 4) :
    ∃ i ∈ options N 0 j y, term allRead i v = direction e * value v j y s (snap 0 r) := by
  refine ⟨_,make_mem s e (snap_mem 0 r) (snap_mem 0 r) (by simp [stepSize]),?_⟩
  rw [term_eq]
  rfl

theorem chain_step (v : World N) (l j : ℕ) (y : ℂ) (s : Aim N) (e : Bool) (r : Domain 4) :
    ∃ i ∈ options N (l+1) j y, term allRead i v =
      direction e * value v j y s (snap (l+1) r) - direction e * value v j y s (snap l r) := by
  refine ⟨_,make_mem s e (snap_mem (l+1) r) (snap_mem l r) (snap_pair l r),?_⟩
  rw [term_eq]
  change direction e * (sensor v s.2.2 (placeIn j y (snap (l+1) r)) (offset j s) -
    sensor v s.2.2 (placeIn j y (snap l r)) (offset j s)) = _
  unfold value
  ring

end Energy

end Center
end PeresOne.Lattice
end
end PartLinkChain
end ArchiveIncrementNets

section ArchiveLocalResidual
section PartShellGeometry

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

namespace Shell
variable {i p t : Tag} {z : ℂ} {m : ℕ}

def radius (N j : ℕ) := stepSize j * stepSize N

theorem radius_pos (N j : ℕ) : 0 < radius N j := mul_pos (step_pos _) (step_pos _)

theorem radius_mono (N : ℕ) (h : j ≤ k) : radius N k ≤ radius N j :=
  mul_le_mul_of_nonneg_right (step_anti h) (step_pos _).le

theorem radius_add (N j k : ℕ) : radius N (j+k) = radius N j * stepSize k := by
  simp only [radius,stepSize,pow_add]
  ring

theorem width_bounds (N j : ℕ) (c : Bool) :
    3/4 * radius N j ≤ width N (j,c) ∧ width N (j,c) ≤ radius N j := by
  rw [width,←mul_assoc]
  have h := factor_range c
  rw [mul_comm (3/4)]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (radius_pos _ _).le,
    mul_le_of_le_one_right (radius_pos _ _).le h.2⟩

theorem support_ring (hz : scaled density x.val (width N (j,c)) z ≠ 0) :
    53/100 * radius N j ≤ dist z x.val ∧ dist z x.val ≤ radius N j := by
  obtain ⟨_,h⟩ := density_kernel
  have ht := h.scaled_support _ (width_pos _ _) _ hz
  have hb := width_bounds N j c
  rw [dist_comm] at ht
  refine ⟨?_,ht.trans hb.2⟩
  have hs := empty_core (width_pos _ _) hz
  rw [dist_eq_norm]
  have ha := pow_le_pow_left₀ (by have := radius_pos N j; positivity) hb.1 2
  exact le_of_sq_le_sq (by nlinarith only [ha,hs,sq_nonneg (radius N j)]) (norm_nonneg _)

def Close (N j : ℕ) (x y : Domain 4) := dist x.val y.val ≤ radius N j / 100

def Away (N j : ℕ) (x : Domain 4) (f : ℂ → ℝ) :=
  ∀ z, f z ≠ 0 → 51/50 * radius N j ≤ dist z x.val

theorem previous_away (hj : m < j)
    (hd : dist y.val x.val ≤ radius N m / 100 + radius N j / 100) (c : Bool) :
    Away N j x (scaled density y.val (width N (m,c))) := by
  intro z hz
  have hs := (support_ring hz).1
  have ht := dist_triangle z x.val y.val
  rw [dist_comm x.val y.val] at ht
  have hr := radius_mono N hj
  rw [Nat.succ_eq_add_one,radius_add] at hr
  norm_num [stepSize] at hr
  linarith only [hs,hd,ht,hr,radius_pos N j]

theorem tiny (hi : j+2 ≤ i.1) (N : ℕ) : width N i ≤ radius N j / 4 := by
  have he := (width_bounds N i.1 i.2).2.trans (radius_mono N hi)
  rw [radius_add] at he
  norm_num [stepSize] at he
  linarith only [he]

theorem cancel_center (hd : Close N j x y) (hi : j+2 ≤ i.1) (hp : j+2 ≤ p.1)
    (hz : scaled density x.val (width N (j,c)) z ≠ 0) :
    gapPot (width N i) (width N p) y.val z = 0 := by
  have he := (support_ring hz).1
  have ht := dist_triangle z y.val x.val
  rw [dist_comm y.val x.val,dist_eq_norm z y.val] at ht
  unfold Close at hd
  refine gap_zero (width_pos _ _) (width_pos _ _) ?_ ?_ <;>
    linarith only [hd,ht,he,tiny hi N,tiny hp N,radius_pos N j]

theorem cancel_away {f : ℂ → ℝ} (hd : Close N j x y) (hi : j ≤ i.1) (hp : j ≤ p.1)
    (hf : Away N j x f) (hz : f z ≠ 0) :
    gapPot (width N i) (width N p) y.val z = 0 := by
  have he := hf z hz
  have ht := dist_triangle z y.val x.val
  rw [dist_comm y.val x.val,dist_eq_norm z y.val] at ht
  have hu := (width_bounds N i.1 i.2).2.trans (radius_mono N hi)
  have hv := (width_bounds N p.1 p.2).2.trans (radius_mono N hp)
  unfold Close at hd
  refine gap_zero (width_pos _ _) (width_pos _ _) ?_ ?_ <;>
    linarith only [hd,ht,he,hu,hv,radius_pos N j]

end Shell

end Center
end PeresOne.Lattice
end
end PartShellGeometry

section PartShellOrthogonal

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

namespace Shell
variable {i p t : Tag} {z : ℂ} {m : ℕ}

def point (Z : Ω → Sample (Total N)) (c : Bool) (x : Domain 4) (i : Tag) :=
  pick Z (.inr (i,x)) c

def inside (j : ℕ) : Tag := (j+2,false)

def moving (Z : Ω → Sample (Total N)) (c : Bool) (y : Domain 4) (j : ℕ) (i : Tag) :=
  point Z c y i - point Z c y (inside j)

def anchor (Z : Ω → Sample (Total N)) (u : ℝ) (c : Bool) (x : Domain 4) (j : ℕ) :=
  point Z c x (inside j) - observe Z u c x j

def residual (Z : Ω → Sample (Total N)) (u : ℝ) (c : Bool) (x y : Domain 4)
    (j : ℕ) (i : Tag) := moving Z c y j i + anchor Z u c x j

def retained (Z : Ω → Sample (Total N)) (u : ℝ) (c : Bool) (x y : Domain 4) (j : ℕ) :=
  observe Z u c x j + (point Z c y (inside j) - point Z c x (inside j))

omit [MeasurableSpace Ω] in
theorem split (Z : Ω → Sample (Total N)) (u : ℝ) (c : Bool) (x y : Domain 4)
    (j : ℕ) (i : Tag) :
    point Z c y i = residual Z u c x y j i + retained Z u c x y j := by
  unfold residual moving anchor retained
  abel

variable (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Realizes μ b (testsAt h g.start) Z)
include hj

theorem point_lp (c : Bool) (x : Domain 4) (i : Tag) : MemLp (point Z c x i) 2 μ :=
  pick_lp hj _ _

theorem obs_lp (u : ℝ) (c : Bool) (x : Domain 4) (j : ℕ) :
    MemLp (observe Z u c x j) 2 μ :=
  ((observe_joint g h hj u).hasGaussianLaw_eval ((x,j),c)).memLp_two

theorem point_cov (c d : Bool) (x y : Domain 4) (i p : Tag) :
    cov[point Z c x i,point Z d y p; μ] =
      if c = d then gram b N i p x.val y.val else 0 := by
  unfold point
  rw [atom_cov hj (tests_interior g h),gram_eq h]
  rfl

theorem obs_right {V : Ω → ℝ} (hv : MemLp V 2 μ) (u : ℝ) (c : Bool) (x : Domain 4)
    (j : ℕ) : cov[V,observe Z u c x j; μ] =
      ∑ r, weights u r * cov[V,point Z c x (j,r); μ] := by
  have he : observe Z u c x j = ∑ r, fun v => weights u r * point Z c x (j,r) v := by
    ext v
    rw [Finset.sum_apply]
    rfl
  rw [he,covariance_sum_right
    (fun r => (point_lp g h hj c x (j,r)).const_mul (weights u r)) hv]
  simp only [covariance_const_mul_right]

theorem moving_center (hd : Close N j x y) (hi : j+2 ≤ i.1) (c d r : Bool) :
    cov[moving Z c y j i,point Z d x (j,r); μ] = 0 := by
  unfold moving
  rw [covariance_sub_left (point_lp g h hj _ _ _) (point_lp g h hj _ _ _)
    (point_lp g h hj _ _ _),point_cov g h hj,point_cov g h hj]
  split_ifs
  · rw [gram_gap g]
    have hz (z : ℂ) : gapPot (width N i) (width N (inside j)) y.val z *
        scaled density x.val (width N (j,r)) z = 0 := by
      by_cases hw : scaled density x.val (width N (j,r)) z = 0
      · exact mul_eq_zero_of_right _ hw
      exact mul_eq_zero_of_left (cancel_center hd hi (p := inside j) le_rfl hw) _
    simp only [hz,integral_zero]
  · exact sub_self _

theorem anchor_center (hu : deviation N u = 0) (hx : 0 < j) (c d : Bool) (x : Domain 4) :
    cov[anchor Z u c x j,observe Z u d x j; μ] = 0 := by
  unfold anchor
  rw [covariance_sub_left (point_lp g h hj _ _ _) (obs_lp g h hj _ _ _ _)
    (obs_lp g h hj _ _ _ _),obs_right g h hj (point_lp g h hj _ _ _),
    observe_cov g h hj]
  have he (r : Bool) : gram b N (inside j) (j,r) x.val x.val =
      intercept b N x.val + walkStep * j + offsetAt r := by
    rw [gram_comm g]
    exact off g x (by simp [inside])
  by_cases hc : c = d
  · have ha : mixed b N u j j x x = _ := adjusted_cov g hu x hx le_rfl
    simp only [point_cov g h hj,hc,ite_true,ha,Fintype.sum_bool,weights,he,
      Bool.false_eq_true,ite_false,offsetAt_zero]
    ring
  · simp [point_cov g h hj,hc]

theorem residual_center (hu : deviation N u = 0) (hx : 0 < j)
    (hd : Close N j x y) (hi : j+2 ≤ i.1) (c d : Bool) :
    cov[residual Z u c x y j i,observe Z u d x j; μ] = 0 := by
  have hm : MemLp (moving Z c y j i) 2 μ := (point_lp g h hj c y i).sub (point_lp g h hj c y (inside j))
  have ha : MemLp (anchor Z u c x j) 2 μ := (point_lp g h hj c x (inside j)).sub (obs_lp g h hj u c x j)
  unfold residual
  rw [covariance_add_left hm ha (obs_lp g h hj _ _ _ _),
    anchor_center g h hj hu hx,obs_right g h hj hm]
  simp only [moving_center g h hj hd hi,mul_zero,sum_const_zero,add_zero]

end Shell

end Center
end PeresOne.Lattice
end
end PartShellOrthogonal

section PartShellExterior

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

namespace Shell
variable {i p t : Tag} {z : ℂ} {m : ℕ}

def gap (N : ℕ) (x : Domain 4) (i p : Tag) :=
  gapPot (width N i) (width N p) x.val

def core (N : ℕ) (u : ℝ) (x : Domain 4) (j : ℕ) (z : ℂ) :=
  ∑ r, weights u r * gap N x (inside j) (j,r) z

def response (N : ℕ) (u : ℝ) (x y : Domain 4) (j : ℕ) (i : Tag) (z : ℂ) :=
  gap N y i (inside j) z + core N u x j z

theorem close_self (N j : ℕ) (x : Domain 4) : Close N j x x := by
  rw [Close,dist_self]
  exact div_nonneg (radius_pos _ _).le (by norm_num)

theorem weight_sum (u : ℝ) : ∑ r, weights u r = 1 := by
  simp [weights]

theorem gap_cont (N : ℕ) (x : Domain 4) (i p : Tag) : ContDiff ℝ 2 (gap N x i p) :=
  (pot_c _ _).sub (pot_c _ _)

theorem response_away (hd : Close N j x y) (hi : j+2 ≤ i.1) (u : ℝ)
    (hz : 51/50 * radius N j ≤ dist z x.val) : response N u x y j i z = 0 := by
  let f : ℂ → ℝ := fun w => if z = w then 1 else 0
  have hf : Away N j x f := by
    intro w hw
    by_cases hw' : z = w
    · exact hw' ▸ hz
    · exact (hw (ite_eq_right hw')).elim
  have ht : f z ≠ 0 := by simp [f]
  have ha (r : Bool) : gap N x (inside j) (j,r) z = 0 :=
    cancel_away (close_self N j x) (i := inside j) (p := (j,r))
      (by simp [inside]) le_rfl hf ht
  have hm : gap N y i (inside j) z = 0 :=
    cancel_away hd (i := i) (p := inside j) (by omega) (by simp [inside]) hf ht
  simp only [response,core,hm,ha,mul_zero,sum_const_zero,add_zero]

variable (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Realizes μ b (testsAt h g.start) Z)
include hj

theorem gap_cov (c d : Bool) (x : Domain 4) (i p : Tag) (q : Total N) :
    cov[point Z c x i,pick Z q d; μ] - cov[point Z c x p,pick Z q d; μ] =
      if c = d then Push.effect (gap N x i p) (testsAt h g.start q) else 0 := by
  unfold point
  rw [atom_cov hj (tests_interior g h),atom_cov hj (tests_interior g h)]
  split_ifs
  · exact (solved g h i p x).interior_response
      (single_int g h _ _) (single_int g h _ _) (tests_interior g h q)
  · exact sub_self _

theorem anchor_cov (u : ℝ) (c d : Bool) (x : Domain 4) (j : ℕ) (q : Total N) :
    cov[anchor Z u c x j,pick Z q d; μ] =
      ∑ r, weights u r * (if c = d then Push.effect (gap N x (inside j) (j,r))
        (testsAt h g.start q) else 0) := by
  unfold anchor
  rw [covariance_sub_left (point_lp g h hj _ _ _) (obs_lp g h hj _ _ _ _) (pick_lp hj _ _),
    covariance_comm (observe _ _ _ _ _),obs_right g h hj (pick_lp hj _ _)]
  simp only [←gap_cov g h hj c d x (inside j) _ q,mul_sub,sum_sub_distrib,
    ←sum_mul,weight_sum,one_mul,covariance_comm (pick Z q d)]

theorem residual_lp (u : ℝ) (c : Bool) (x y : Domain 4) (j : ℕ) (i : Tag) :
    MemLp (residual Z u c x y j i) 2 μ :=
  ((point_lp g h hj _ _ _).sub (point_lp g h hj _ _ _)).add
    ((point_lp g h hj _ _ _).sub (obs_lp g h hj _ _ _ _))

theorem residual_away (u : ℝ) (hd : Close N j x y) (hi : j+2 ≤ i.1)
    {q : Total N} (hf : Away N j x (testsAt h g.start q).mean) (c d : Bool) :
    cov[residual Z u c x y j i,pick Z q d; μ] = 0 := by
  have he {t p : Tag} {w : Domain 4} (hw : Close N j x w) (ht : j ≤ t.1) (hp : j ≤ p.1) :
      Push.effect (gap N w t p) (testsAt h g.start q) = 0 := by
    have hz (z : ℂ) : gap N w t p z * (testsAt h g.start q).mean z = 0 := by
      by_cases hq : (testsAt h g.start q).mean z = 0
      · exact mul_eq_zero_of_right _ hq
      exact mul_eq_zero_of_left (cancel_away hw ht hp hf hq) _
    simp only [Push.effect,hz,integral_zero]
  have hm : MemLp (moving Z c y j i) 2 μ := (point_lp g h hj _ _ _).sub (point_lp g h hj _ _ _)
  have ha : MemLp (anchor Z u c x j) 2 μ := (point_lp g h hj _ _ _).sub (obs_lp g h hj _ _ _ _)
  have hk : j ≤ (inside j).1 := by simp [inside]
  have hg (r : Bool) := he (p := (j,r)) (close_self N j x) hk le_rfl
  unfold residual
  rw [covariance_add_left hm ha (pick_lp hj _ _),anchor_cov g h hj,moving,
    covariance_sub_left (point_lp g h hj _ _ _) (point_lp g h hj _ _ _) (pick_lp hj _ _),
    gap_cov g h hj,he hd (t := i) (by omega) hk]
  simp only [hg,ite_self,mul_zero,sum_const_zero,add_zero]

theorem residual_earlier (u : ℝ) (hd : Close N j x y) (hi : j+2 ≤ i.1)
    {w : Domain 4} (hm : m < j)
    (hw : dist w.val x.val ≤ radius N m / 100 + radius N j / 100) (c d : Bool) :
    cov[residual Z u c x y j i,observe Z u d w m; μ] = 0 := by
  rw [obs_right g h hj (residual_lp g h hj _ _ _ _ _ _)]
  refine sum_eq_zero fun r _ => mul_eq_zero_of_right _ ?_
  have hf : Away N j x (testsAt h g.start (whereAt w m r)).mean := by
    change Away N j x (single h N (m,r) w.val).mean
    rw [single_mean]
    exact previous_away hm hw _
  exact residual_away g h hj u hd hi hf c d

end Shell

end Center
end PeresOne.Lattice
end
end PartShellExterior

section PartShellHistory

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

namespace Shell
variable {i p t : Tag} {z : ℂ} {m : ℕ}

structure Fine (N j : ℕ) (x : Domain 4) where
  loc : Domain 4
  tag : Tag
  col : Bool
  near : Close N j x loc
  size : j+2 ≤ tag.1

abbrev Visible (h : Kernel density B) (hN : 0 < N) (j : ℕ) (x : Domain 4) :=
  Bool ⊕ ({q : Total N // Away N j x (testsAt h hN q).mean} × Bool)

def fineField (Z : Ω → Sample (Total N)) (u : ℝ) (s : Fine N j x) :=
  residual Z u s.col x s.loc j s.tag

def history (Z : Ω → Sample (Total N)) (u : ℝ) {h : Kernel density B} {hN : 0 < N}
    (t : Visible h hN j x) : Ω → ℝ :=
  Sum.elim (fun d => observe Z u d x j) (fun q => pick Z q.1.val q.2) t

abbrev Five := Option (Option (Option Bool))

def basis (s : Fine N j x) : Five → Total N
  | none => .inr (s.tag,s.loc)
  | some none => .inr (inside j,s.loc)
  | some (some none) => .inr (inside j,x)
  | some (some (some r)) => whereAt x j r

def factors (u : ℝ) : Five → ℝ
  | none => 1
  | some none => -1
  | some (some none) => 1
  | some (some (some r)) => -weights u r

def table (N j : ℕ) (x : Domain 4) : Five → Total N
  | some (some (some r)) => whereAt x j r
  | _ => whereAt x j false

def coeff (u : ℝ) : Five → ℝ
  | some (some (some r)) => weights u r
  | _ => 0

def dirac : Five → ℝ
  | none => 1
  | _ => 0

variable (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Realizes μ b (testsAt h g.start) Z)
include hj

theorem fields_joint (u : ℝ) (x : Domain 4) (j : ℕ) :
    IsGaussianProcess (Sum.elim (fineField Z u : Fine N j x → Ω → ℝ)
      (history Z u : Visible h g.start j x → Ω → ℝ)) μ := by
  let L := Fine N j x ⊕ Visible h g.start j x
  let e : L → Five → Total N := Sum.elim basis
    (Sum.elim (fun _ => table N j x) (fun q _ => q.1.val))
  let v : L → Five → ℝ := Sum.elim (fun _ => factors u)
    (Sum.elim (fun _ => coeff u) (fun _ => dirac))
  let col : L → Bool := Sum.elim Fine.col (Sum.elim id Prod.snd)
  convert linear_process hj e v col using 1
  funext l ω
  rcases l with s | d | q
  · simp only [fineField,residual,moving,anchor,point,observe,linear,e,col,v,
      Sum.elim_inl,Fintype.sum_option,factors,basis,Pi.add_apply,Pi.sub_apply,neg_mul,
      Finset.sum_neg_distrib,one_mul]
    ring
  · simp [history,e,col,v,linear,observe,coeff,table]
  · simp [history,e,col,v,linear,dirac]

theorem fields_independent (hu : deviation N u = 0) (hx : 0 < j) (x : Domain 4) :
    IndepFun (fun ω (s : Fine N j x) => fineField Z u s ω)
      (fun ω (t : Visible h g.start j x) => history Z u t ω) μ := by
  have he := fields_joint g h hj u x j
  apply he.indepFun_of_covariance_eq_zero (fun s => he.aemeasurable (.inl s))
    (fun t => he.aemeasurable (.inr t))
  intro s t
  cases t with
  | inl d => exact residual_center g h hj hu hx s.near s.size s.col d
  | inr q => exact residual_away g h hj u s.near s.size q.1.property s.col q.2

end Shell

end Center
end PeresOne.Lattice
end
end PartShellHistory
end ArchiveLocalResidual

section ArchiveRadialArrays
section PartTensorLaw

noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror

variable {Ω I J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y V : I → Ω → ℝ}

variable {K : Type} {Z : K → Ω → ℝ} {U : J → Ω → ℝ}
    {x a r : Bool × I → Ω → ℝ} {C : I → I → ℝ}

variable {S : Type} [Fintype S] {Y₁ Y₂ : S → Bool → Ω → ℝ}
    {h₁ h₂ : S → I → ℝ} {w : S → ℝ}

structure BaseLaw (μ : Measure Ω) (Z : K → Ω → ℝ) (U : J → Ω → ℝ)
    (x : Bool × I → Ω → ℝ) : Prop where
  joint : IsGaussianProcess Z μ
  meas : ∀ i, Measurable (Z i)
  zero : ∀ i, (∫ ω, Z i ω ∂μ) = 0
  ext : ∀ j, Combo Z (U j)
  field : ∀ i, Combo Z (x i)

structure Direction (μ : Measure Ω) (Z : K → Ω → ℝ) (U : J → Ω → ℝ)
    (x : Bool × I → Ω → ℝ) (Y : Bool → Ω → ℝ) (h : I → ℝ) : Prop where
  row : ∀ b, Combo Z (Y b)
  outside : ∀ b j, cov[Y b,U j;μ] = 0
  value : ∀ b c i, cov[Y b,x (c,i);μ] = if b = c then h i else 0

def action (w : S → ℝ) (h : S → I → ℝ) (Y : S → Bool → Ω → ℝ) (p : Bool × I) :=
  ∑ t, (w t * h t p.2) • Y t p.1

def moment (w : S → ℝ) (h g : S → I → ℝ) (i j : I) := ∑ t, w t * h t i * g t j

def remainder (w : S → ℝ) (h₁ h₂ : S → I → ℝ)
    (Y₁ Y₂ : S → Bool → Ω → ℝ) (p : Bool × I) :=
  action w h₁ Y₂ p - action w h₂ Y₁ p

omit [MeasurableSpace Ω] in
theorem action_apply (w : S → ℝ) (h : S → I → ℝ) (Y : S → Bool → Ω → ℝ)
    (p : Bool × I) (ω : Ω) : action w h Y p ω = ∑ t, w t * h t p.2 * Y t p.1 ω := by
  simp only [action,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

namespace BaseLaw

variable (B : BaseLaw μ Z U x)
    (hY : ∀ t, Direction μ Z U x (Y₁ t) (h₁ t)) (w : S → ℝ) (h : S → I → ℝ)

include hY in
omit [IsProbabilityMeasure μ] in
theorem combo (p : Bool × I) : Combo Z (action w h Y₁ p) :=
  Combo.sum _ fun t _ => ((hY t).row p.1).smul _

include B hY in
theorem act_ext (p : Bool × I) (j : J) : cov[action w h Y₁ p,U j;μ] = 0 := by
  unfold action
  rw [covariance_sum_left (fun t => (((hY t).row p.1).lp B.joint).const_smul _)
    ((B.ext j).lp B.joint)]
  exact sum_eq_zero fun t _ => by rw [covariance_smul_left,(hY t).outside,mul_zero]

include B hY in
theorem act_cov (b c : Bool) (i j : I) :
    cov[action w h Y₁ (b,i),x (c,j);μ] = if b = c then moment w h h₁ i j else 0 := by
  unfold action
  rw [covariance_sum_left (fun t => (((hY t).row b).lp B.joint).const_smul _)
    ((B.field _).lp B.joint)]
  by_cases he : b = c
  · rw [ite_eq_left he]
    exact sum_congr rfl fun t _ => by
      rw [covariance_smul_left,(hY t).value,ite_eq_left he]
  · rw [ite_eq_right he]
    exact sum_eq_zero fun t _ => by
      rw [covariance_smul_left,(hY t).value,ite_eq_right he,mul_zero]

end BaseLaw

end PeresOne.Lattice.Mirror
end
end PartTensorLaw

section PartTensorCheck
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror

variable {Ω I J : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y V : I → Ω → ℝ}

variable {K : Type} {Z : K → Ω → ℝ} {U : J → Ω → ℝ}
    {x a r : Bool × I → Ω → ℝ} {C : I → I → ℝ}

variable {S : Type} [Fintype S] {Y₁ Y₂ : S → Bool → Ω → ℝ}
    {h₁ h₂ : S → I → ℝ} {w : S → ℝ}

theorem BaseLaw.pair (B : BaseLaw μ Z U x)
    (hP : ∀ t, Direction μ Z U x (Y₁ t) (h₁ t))
    (hQ : ∀ t, Direction μ Z U x (Y₂ t) (h₂ t))
    (w : S → ℝ) :
    Pairings μ Z U x (action w h₂ Y₁) (remainder w h₁ h₂ Y₁ Y₂) (moment w h₂ h₁) where
  joint := B.joint
  meas := B.meas
  zero := B.zero
  ext := B.ext
  field := B.field
  act := combo hP w h₂
  comm p := (combo hQ w h₁ p).sub (combo hP w h₂ p)
  exterior_a := B.act_ext hP w h₂
  exterior_r p j := by
    unfold remainder
    rw [covariance_sub_left ((combo hQ w h₁ p).lp B.joint)
      ((combo hP w h₂ p).lp B.joint) ((B.ext j).lp B.joint),
      B.act_ext hQ,B.act_ext hP,sub_zero]
  eval_a := B.act_cov hP w h₂
  eval_r b c i j := by
    have he : moment w h₁ h₂ i j = moment w h₂ h₁ j i :=
      sum_congr rfl fun _ _ => mul_right_comm _ _ _
    unfold remainder
    rw [covariance_sub_left ((combo hQ w h₁ _).lp B.joint)
      ((combo hP w h₂ _).lp B.joint) ((B.field _).lp B.joint),
      B.act_cov hQ,B.act_cov hP,he]
    split <;> simp

theorem Pairings.add {a' r' : Bool × I → Ω → ℝ} {C' : I → I → ℝ}
    (h : Pairings μ Z U x a r C) (k : Pairings μ Z U x a' r' C') :
    Pairings μ Z U x (a+a') (r+r') (C+C') where
  joint := h.joint
  meas := h.meas
  zero := h.zero
  ext := h.ext
  field := h.field
  act p := (h.act p).add (k.act p)
  comm p := (h.comm p).add (k.comm p)
  exterior_a p j := by
    rw [Pi.add_apply,covariance_add_left ((h.act p).lp h.joint)
      ((k.act p).lp h.joint) ((h.ext j).lp h.joint),h.exterior_a,k.exterior_a,add_zero]
  exterior_r p j := by
    rw [Pi.add_apply,covariance_add_left ((h.comm p).lp h.joint)
      ((k.comm p).lp h.joint) ((h.ext j).lp h.joint),h.exterior_r,k.exterior_r,add_zero]
  eval_a b c i j := by
    rw [Pi.add_apply,covariance_add_left ((h.act _).lp h.joint)
      ((k.act _).lp h.joint) ((h.field _).lp h.joint),h.eval_a,k.eval_a]
    split <;> simp
  eval_r b c i j := by
    rw [Pi.add_apply,covariance_add_left ((h.comm _).lp h.joint)
      ((k.comm _).lp h.joint) ((h.field _).lp h.joint),h.eval_r,k.eval_r]
    split <;> simp
    ring

end PeresOne.Lattice.Mirror
end
end PartTensorCheck

section PartTensorShell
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

namespace Shell
variable {i p t : Tag} {z : ℂ} {m : ℕ}

open Mirror

def atoms (Z : Ω → Sample (Total N)) (q : Total N × Bool) := pick Z q.1 q.2

def reader (Z : Ω → Sample (Total N)) (e : I → Total N) (q : Bool × I) :=
  pick Z (e q.2) q.1

omit [MeasurableSpace Ω] in
theorem combo_pick (Z : Ω → Sample (Total N)) (q : Total N) (c : Bool) :
    Combo (atoms Z) (pick Z q c) := Combo.atom (atoms Z) (q,c)

omit [MeasurableSpace Ω] in
theorem combo_obs (Z : Ω → Sample (Total N)) (u : ℝ) (c : Bool) (x : Domain 4) (j : ℕ) :
    Combo (atoms Z) (observe Z u c x j) := by
  have he : observe Z u c x j = ∑ r, weights u r • pick Z (whereAt x j r) c := by
    funext v
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact Combo.sum _ fun _ _ => (combo_pick _ _ _).smul _

omit [MeasurableSpace Ω] in
theorem combo_res (Z : Ω → Sample (Total N)) (u : ℝ) (c : Bool) (x y : Domain 4)
    (j : ℕ) (i : Tag) : Combo (atoms Z) (residual Z u c x y j i) :=
  ((combo_pick _ _ _).sub (combo_pick _ _ _)).add
    ((combo_pick _ _ _).sub (combo_obs _ _ _ _ _))

variable (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Realizes μ b (testsAt h g.start) Z)

include hj in
theorem basic (e : I → Total N) (j : ℕ) (u : ℝ) (x : Domain 4) :
    BaseLaw μ (atoms Z) (history Z u : Visible h g.start j x → Ω → ℝ) (reader Z e) where
  joint := atom_process hj
  meas p := pick_meas hj.meas _ _
  zero p := pick_centered hj _ _
  ext t := by
    cases t with
    | inl c => exact combo_obs _ _ _ _ _
    | inr q => exact combo_pick _ _ _
  field p := combo_pick _ _ _

end Shell
end Center
end PeresOne.Lattice
end
end PartTensorShell

section PartTensorPotential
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

namespace Shell
variable {i p t : Tag} {z : ℂ} {m : ℕ}

open Mirror

variable (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Realizes μ b (testsAt h g.start) Z)

theorem integrable_effect {V : Profile B} (hi : Interior b a V)
    {f : ℂ → ℝ} (hf : Continuous f) : Integrable (fun z => f z * V.mean z) := by
  obtain ⟨r,hr,hs⟩ := hi
  exact (hf.mul V.mean_cont).integrable_of_hasCompactSupport
    ((mean_compact hs hr).mul_left)

theorem core_cont (N : ℕ) (u : ℝ) (x : Domain 4) (j : ℕ) :
    Continuous (core N u x j) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (gap_cont _ _ _ _).continuous

theorem effect_response {V : Profile B} (hv : Interior b a V) (N : ℕ) (u : ℝ)
    (x y : Domain 4) (j : ℕ) (i : Tag) :
    Push.effect (response N u x y j i) V =
      Push.effect (gap N y i (inside j)) V +
        ∑ r, weights u r * Push.effect (gap N x (inside j) (j,r)) V := by
  simp only [Push.effect,response,add_mul]
  rw [integral_add (integrable_effect hv (gap_cont _ _ _ _).continuous)
    (integrable_effect hv (core_cont _ _ _ _))]
  congr 1
  simp only [core,sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun r _ => (integrable_effect hv
      (gap_cont N x (inside j) (j,r)).continuous).const_mul (weights u r))]
  simp only [integral_const_mul]

include hj in
theorem residual_cov (u : ℝ) (c d : Bool) (x y : Domain 4) (j : ℕ) (i : Tag) (q : Total N) :
    cov[residual Z u c x y j i,pick Z q d;μ] =
      if c = d then Push.effect (response N u x y j i) (testsAt h g.start q) else 0 := by
  have hm : MemLp (moving Z c y j i) 2 μ := (point_lp g h hj _ _ _).sub (point_lp g h hj _ _ _)
  have ha : MemLp (anchor Z u c x j) 2 μ := (point_lp g h hj _ _ _).sub (obs_lp g h hj _ _ _ _)
  unfold residual
  rw [covariance_add_left hm ha (pick_lp hj _ _),anchor_cov g h hj,moving,
    covariance_sub_left (point_lp g h hj _ _ _) (point_lp g h hj _ _ _) (pick_lp hj _ _),
    gap_cov g h hj,effect_response (tests_interior g h q)]
  by_cases hc : c = d <;> simp [hc]

include hj in
theorem direction (hu : deviation N u = 0) (hx : 0 < j) (hd : Close N j x y)
    (hi : j+2 ≤ i.1) (e : I → Total N) :
    Direction μ (atoms Z) (history Z u : Visible h g.start j x → Ω → ℝ) (reader Z e)
      (fun c => residual Z u c x y j i)
      (fun q => Push.effect (response N u x y j i) (testsAt h g.start (e q))) where
  row c := combo_res _ _ _ _ _ _ _
  outside c v := by
    cases v with
    | inl d => exact residual_center g h hj hu hx hd hi c d
    | inr q => exact residual_away g h hj u hd hi q.1.property c q.2
  value c d q := residual_cov g h hj u c d x y j i (e q)

end Shell
end Center
end PeresOne.Lattice
end
end PartTensorPotential

section PartTensorGap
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

namespace Shell
variable {i p t : Tag} {z : ℂ} {m : ℕ}

open Mirror

variable (g : Geometry 4 b N 1) (h : Kernel density B)
    (hj : Realizes μ b (testsAt h g.start) Z)

def detail (Z : Ω → Sample (Total N)) (y : Domain 4) (i p : Tag) (c : Bool) :=
  point Z c y i - point Z c y p

omit [MeasurableSpace Ω] in
theorem detail_eq (Z : Ω → Sample (Total N)) (u : ℝ) (x y : Domain 4) (j : ℕ)
    (i p : Tag) (c : Bool) :
    detail Z y i p c = residual Z u c x y j i - residual Z u c x y j p := by
  unfold detail residual moving
  abel

include hj in
theorem detail_direction (hu : deviation N u = 0) (hx : 0 < j) (hd : Close N j x y)
    (hi : j+2 ≤ i.1) (hp : j+2 ≤ p.1) (e : I → Total N) :
    Direction μ (atoms Z) (history Z u : Visible h g.start j x → Ω → ℝ) (reader Z e)
      (detail Z y i p)
      (fun q => Push.effect (gap N y i p) (testsAt h g.start (e q))) where
  row c := (combo_pick _ _ _).sub (combo_pick _ _ _)
  outside c v := by
    have hl := ((basic g h hj e j u x).ext v).lp (atom_process hj)
    rw [detail_eq Z u x y j,covariance_sub_left
      (residual_lp g h hj _ _ _ _ _ _) (residual_lp g h hj _ _ _ _ _ _) hl,
      (direction g h hj hu hx hd hi e).outside,
      (direction g h hj hu hx hd hp e).outside,sub_zero]
  value c d q := by
    unfold detail reader
    rw [covariance_sub_left (point_lp g h hj _ _ _) (point_lp g h hj _ _ _)
      (pick_lp hj _ _)]
    exact gap_cov g h hj c d y i p (e q)

variable {S : Type} [Fintype S]

include hj in

theorem pair_probes (hu : deviation N u = 0) (hx : 0 < j) (e : I → Total N)
    (y : S → Domain 4) (hd : ∀ t, Close N j x (y t)) (w : S → ℝ)
    {l : Tag} (hl : j+2 ≤ l.1) (hi : j+2 ≤ i.1) (hp : j+2 ≤ p.1) :
    let O := (history Z u : Visible h g.start j x → Ω → ℝ)
    let P := fun t c => residual Z u c x (y t) j l
    let Q := fun t => detail Z (y t) i p
    let H := fun t q => Push.effect (response N u x (y t) j l) (testsAt h g.start (e q))
    let G := fun t q => Push.effect (gap N (y t) i p) (testsAt h g.start (e q))
    Pairings μ (atoms Z) O (reader Z e)
      (action w G P) (remainder w H G P Q) (moment w G H) :=
  (basic g h hj e j u x).pair (fun t => direction g h hj hu hx (hd t) hl e)
    (fun t => detail_direction g h hj hu hx (hd t) hi hp e) w

end Shell
end Center
end PeresOne.Lattice
end
end PartTensorGap
end ArchiveRadialArrays

section ArchiveExactQuadrature
section PartCompactHull
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror
namespace Quadrature
variable {α E I J K Ω : Type}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {x : E}

def simplex (n : ℕ) := Set.Icc (0 : Fin n → ℝ) 1 ∩ {w | ∑ i, w i = 1}

theorem compact_simplex (n : ℕ) : IsCompact (simplex n) :=
  isCompact_Icc.inter_right (isClosed_eq (continuous_finsetSum _ fun i _ =>
    continuous_apply i) continuous_const)

def blends (s : Set E) (n : ℕ) :=
  Set.range (fun p : (simplex n) × (Fin n → s) =>
    ∑ i, p.1.val i • (p.2 i).val)

omit [FiniteDimensional ℝ E] in
theorem compact_blends (hs : IsCompact s) (n : ℕ) : IsCompact (blends s n) := by
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let _ : CompactSpace (simplex n) :=
    isCompact_iff_compactSpace.mp (compact_simplex n)
  apply isCompact_range
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

omit [FiniteDimensional ℝ E] in
theorem blend_in {n : ℕ} (hx : x ∈ blends s n) : x ∈ convexHull ℝ s := by
  obtain ⟨⟨w,z⟩,rfl⟩ := hx
  exact (convex_convexHull ℝ s).sum_mem (fun i _ => w.property.1.1 i)
    w.property.2 fun i _ => subset_convexHull ℝ _ (z i).property

theorem finite_blend (hx : x ∈ convexHull ℝ s) :
    ∃ n ∈ Finset.range (Module.finrank ℝ E + 2), x ∈ blends s n := by
  obtain ⟨ι,hi,z,w,hz,hind,hw,h1,hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
  let e := (Fintype.equivFin ι).symm
  have hn := hind.card_le_finrank_succ
  have hle : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
    hn.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let a : simplex (Fintype.card ι) :=
    ⟨w ∘ e,⟨fun i => (hw _).le,fun i =>
      (Finset.single_le_sum (f := w) (fun j _ => (hw j).le) (Finset.mem_univ (e i))).trans_eq h1⟩,
      (e.sum_comp w).trans h1⟩
  let v (i : Fin (Fintype.card ι)) : s := ⟨z (e i),hz (Set.mem_range_self _)⟩
  exact ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
    ⟨(a,v),(e.sum_comp fun i => w i • z i).trans hx⟩⟩

theorem compact_hull (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  have he : convexHull ℝ s = ⋃ n ∈ Finset.range (Module.finrank ℝ E + 2), blends s n := by
    ext x
    simp only [Set.mem_iUnion,exists_prop]
    exact ⟨finite_blend,fun ⟨_,_,hx⟩ => blend_in hx⟩
  rw [he]
  exact Finset.isCompact_biUnion _ fun n _ => compact_blends hs n

end Quadrature
end PeresOne.Lattice.Mirror
end
end PartCompactHull

section PartRowCoefficients
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror
namespace Quadrature
variable {α E I J K Ω : Type}

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : K → Ω → ℝ} {U : J → Ω → ℝ} {x : Bool × I → Ω → ℝ}
    {Y P Q : α → Bool → Ω → ℝ} {h p q : α → I → ℝ}
    {s : I → Set α}

structure Formula (s : Set α) where
  size : ℕ
  node : Fin size → α
  weight : Fin size → ℝ
  mem : ∀ t, node t ∈ s
  pos : ∀ t, 0 ≤ weight t
  unit : ∑ t, weight t = 1

def Formula.avg {S : Set α} (F : Formula S) (f : α → ℝ) :=
  ∑ t, F.weight t * f (F.node t)

abbrev Rows (s : I → Set α) := ∀ i, Formula (s i)

def operator (D : Rows s) (Y : α → Bool → Ω → ℝ) (p : Bool × I) :=
  ∑ t, (D p.2).weight t • Y ((D p.2).node t) p.1

def adjust (D : Rows s) (P Q : α → Bool → Ω → ℝ) (b : Bool × I) :=
  operator D Q b - operator D P b

def matrix (D : Rows s) (h : α → I → ℝ) (i j : I) := (D i).avg fun z => h z j

variable (B : BaseLaw μ Z U x) (D : Rows s)
    (hy : ∀ i, ∀ z ∈ s i, Direction μ Z U x (Y z) (h z))

omit [MeasurableSpace Ω] in
theorem evaluate (p : Bool × I) (ω : Ω) :
    operator D Y p ω = (D p.2).avg fun z => Y z p.1 ω := by
  simp only [operator,Formula.avg,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

include hy in
omit [IsProbabilityMeasure μ] in
theorem sum_combo (p : Bool × I) : Combo Z (operator D Y p) :=
  Combo.sum _ fun t _ => ((hy p.2 _ ((D p.2).mem t)).row _).smul _

include hy B in
theorem sum_out (p : Bool × I) (j : J) : cov[operator D Y p,U j;μ] = 0 := by
  unfold operator
  rw [covariance_sum_left (fun t =>
    (((hy p.2 _ ((D p.2).mem t)).row p.1).lp B.joint).const_smul _)
    ((B.ext j).lp B.joint)]
  exact Finset.sum_eq_zero fun t _ => by
    rw [covariance_smul_left,(hy p.2 _ ((D p.2).mem t)).outside,mul_zero]

include hy B in
theorem sum_cov (c d : Bool) (i j : I) :
    cov[operator D Y (c,i),x (d,j);μ] = if c = d then matrix D h i j else 0 := by
  unfold operator
  rw [covariance_sum_left (fun t =>
    (((hy i _ ((D i).mem t)).row c).lp B.joint).const_smul _)
    ((B.field _).lp B.joint)]
  by_cases he : c = d
  · rw [ite_eq_left he]
    exact Finset.sum_congr rfl fun t _ => by
      rw [covariance_smul_left,(hy i _ ((D i).mem t)).value,ite_eq_left he]
  · rw [ite_eq_right he]
    exact Finset.sum_eq_zero fun t _ => by
      rw [covariance_smul_left,(hy i _ ((D i).mem t)).value,ite_eq_right he,mul_zero]

end Quadrature
end PeresOne.Lattice.Mirror
end
end PartRowCoefficients

section PartExactRule
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror
namespace Quadrature
variable {α E I J K Ω : Type}

variable [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    {S : Set α} {ν : Measure α} [IsProbabilityMeasure ν]

theorem integrable (hs : IsCompact S) (hν : ∀ᵐ y ∂ν, y ∈ S)
    {f : α → ℝ} (hf : Continuous f) : Integrable f ν := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (hν.mono hC)

theorem exact_rule [Fintype I] (hs : IsCompact S) (hν : ∀ᵐ y ∂ν, y ∈ S)
    (F : I → α → ℝ) (hf : ∀ i, Continuous (F i)) :
    ∃ D : Formula S, ∀ i, D.avg (F i) = ∫ y, F i y ∂ν := by
  let f (z : α) (i : I) := F i z
  have hc : Continuous f := continuous_pi hf
  have hi (i : I) : Integrable (fun z => f z i) ν := integrable hs hν (hf i)
  have he : (∫ y, f y ∂ν) ∈ convexHull ℝ (f '' S) :=
    (convex_convexHull ℝ _).integral_mem (compact_hull (hs.image hc)).isClosed
      (hν.mono fun y hy => subset_convexHull ℝ _ (Set.mem_image_of_mem f hy))
      (integrable_pi_iff.mpr hi)
  obtain ⟨n,_,⟨w,z⟩,hm⟩ := finite_blend he
  have hn (i : Fin n) : ∃ t ∈ S, f t = (z i).val := (z i).property
  choose t ht ht' using hn
  refine ⟨⟨n,t,w.val,ht,w.property.1.1,w.property.2⟩,?_⟩
  intro i
  have h := congrFun hm i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,←ht'] at h
  exact h.trans (eval_integral (f := f) hi i)

end Quadrature
end PeresOne.Lattice.Mirror
end
end PartExactRule

section PartExactRows
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror
namespace Quadrature
variable {α E I J K Ω : Type}

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : K → Ω → ℝ} {U : J → Ω → ℝ} {x : Bool × I → Ω → ℝ}
    {Y P Q : α → Bool → Ω → ℝ} {h p q : α → I → ℝ}
    {s : I → Set α}

theorem pairs (B : BaseLaw μ Z U x) (D : Rows s)
    (hp : ∀ i, ∀ z ∈ s i, Direction μ Z U x (P z) (p z))
    (hq : ∀ i, ∀ z ∈ s i, Direction μ Z U x (Q z) (q z))
    (ht : ∀ i j, matrix D q i j = matrix D p j i) :
    Pairings μ Z U x (operator D P) (adjust D P Q) (matrix D p) where
  joint := B.joint
  meas := B.meas
  zero := B.zero
  ext := B.ext
  field := B.field
  act := sum_combo D hp
  comm v := (sum_combo D hq v).sub (sum_combo D hp v)
  exterior_a := sum_out B D hp
  exterior_r v j := by
    unfold adjust
    rw [covariance_sub_left ((sum_combo D hq v).lp B.joint)
      ((sum_combo D hp v).lp B.joint) ((B.ext j).lp B.joint),
      sum_out B D hq,sum_out B D hp,sub_zero]
  eval_a := sum_cov B D hp
  eval_r c d i j := by
    unfold adjust
    rw [covariance_sub_left ((sum_combo D hq _).lp B.joint)
      ((sum_combo D hp _).lp B.joint) ((B.field _).lp B.joint),
      sum_cov B D hq,sum_cov B D hp,ht]
    split <;> simp

variable [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [Fintype I]
    {ν : I → Measure α} [∀ i, IsProbabilityMeasure (ν i)]

theorem transpose_rule {L : Type} [Fintype L] (hs : ∀ i, IsCompact (s i))
    (hν : ∀ i, ∀ᵐ y ∂ν i, y ∈ s i)
    (hp : ∀ j, Continuous fun z => p z j) (hq : ∀ j, Continuous fun z => q z j)
    (hc : ∀ i j, (∫ z, q z j ∂ν i) = ∫ z, p z i ∂ν j)
    (F : I → L → α → ℝ) (hf : ∀ i l, Continuous (F i l)) :
    ∃ D : Rows s, (∀ i j, matrix D q i j = matrix D p j i) ∧
      ∀ i l, (D i).avg (F i l) = ∫ z, F i l z ∂ν i := by
  let f (i : I) := Sum.elim (fun j z => p z j)
    (Sum.elim (fun j z => q z j) (F i))
  have hm (i : I) (l : I ⊕ I ⊕ L) : Continuous (f i l) := by
    rcases l with (j|j|l)
    · exact hp j
    · exact hq j
    · exact hf i l
  choose D hD using fun i => exact_rule (hs i) (hν i) (f i) (hm i)
  exact ⟨D,fun i j => (hD i (.inr (.inl j))).trans
    ((hc i j).trans (hD j (.inl i)).symm),fun i l => hD i (.inr (.inr l))⟩

theorem exact_pair {L : Type} [Fintype L] (B : BaseLaw μ Z U x)
    (hp : ∀ i, ∀ z ∈ s i, Direction μ Z U x (P z) (p z))
    (hq : ∀ i, ∀ z ∈ s i, Direction μ Z U x (Q z) (q z))
    (hs : ∀ i, IsCompact (s i)) (hν : ∀ i, ∀ᵐ y ∂ν i, y ∈ s i)
    (h₁ : ∀ j, Continuous fun z => p z j) (h₂ : ∀ j, Continuous fun z => q z j)
    (hc : ∀ i j, (∫ z, q z j ∂ν i) = ∫ z, p z i ∂ν j)
    (F : I → L → α → ℝ) (hf : ∀ i l, Continuous (F i l)) :
    ∃ D : Rows s, Pairings μ Z U x (operator D P) (adjust D P Q) (matrix D p) ∧
      ∀ i l, (D i).avg (F i l) = ∫ z, F i l z ∂ν i := by
  obtain ⟨D,h₃,h₄⟩ := transpose_rule hs hν h₁ h₂ hc F hf
  exact ⟨D,pairs B D hp hq h₃,h₄⟩

end Quadrature
end PeresOne.Lattice.Mirror
end
end PartExactRows

section PartRowKernel
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror
namespace Quadrature
variable {α E I J K Ω : Type}

variable {S T : Set ℂ} {ν ρ : Measure ℂ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {W : ℂ → ℂ → ℝ} {a : ℝ} {f g : ℂ → ℝ}

theorem kernel_cont (hs : IsCompact S) (hν : ∀ᵐ y ∂ν, y ∈ S)
    (hw : Continuous (Function.uncurry W)) :
    Continuous (fun z => ∫ y, W z y ∂ν) := by
  have hc := continuous_parametric_integral_of_continuous (μ := ν) hw hs
  rwa [Measure.restrict_eq_self_of_ae_mem hν] at hc

theorem kernel_swap (hs : IsCompact S) (ht : IsCompact T)
    (hν : ∀ᵐ y ∂ν, y ∈ S) (hρ : ∀ᵐ y ∂ρ, y ∈ T)
    (hw : Continuous (Function.uncurry W)) :
    (∫ z, ∫ y, W y z ∂ρ ∂ν) = ∫ y, ∫ z, W y z ∂ν ∂ρ := by
  have h : ∀ᵐ p ∂ρ.prod ν, p ∈ T ×ˢ S := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hρ,
      Measure.quasiMeasurePreserving_snd.ae hν] with p hp hq
    exact ⟨hp,hq⟩
  exact (integral_integral_swap (f := W) (integrable (ht.prod hs) h hw)).symm

theorem Formula.lip (D : Formula S) (ha : ∀ z ∈ S, |f z - g z| ≤ a) :
    |D.avg f - D.avg g| ≤ a := by
  unfold Formula.avg
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ t, D.weight t * a := Finset.sum_le_sum fun t _ => by
      rw [←mul_sub,abs_mul,abs_of_nonneg (D.pos t)]
      exact mul_le_mul_of_nonneg_left (ha _ (D.mem t)) (D.pos t)
    _ = a := by rw [←Finset.sum_mul,D.unit,one_mul]

theorem discrepancy_bound (D : Formula S) (hs : IsCompact S) (hν : ∀ᵐ y ∂ν, y ∈ S)
    (hf : Continuous f) (hg : Continuous g) (ha : ∀ z ∈ S, |f z - g z| ≤ a)
    (he : D.avg g = ∫ z, g z ∂ν) :
    |D.avg f - ∫ z, f z ∂ν| ≤ a+a := by
  have hi := integrable hs hν hf
  have hj := integrable hs hν hg
  refine (abs_sub_le (D.avg f) (D.avg g) _).trans (add_le_add (D.lip ha) ?_)
  rw [he,abs_sub_comm,←integral_sub hi hj]
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae
    (hi.sub hj).abs (integrable_const a) (hν.mono ha)).trans_eq ?_)
  simp

end Quadrature
end PeresOne.Lattice.Mirror
end
end PartRowKernel

section PartRowNet
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror
namespace Quadrature
variable {α E I J K Ω : Type}

variable (s : I → Set ℂ) (ν : I → Measure ℂ) [∀ i, IsProbabilityMeasure (ν i)]
    [Fintype I] {W F : ℂ → ℂ → ℝ} {a : ℝ} {T : Set ℂ}
    {P Q : ℂ → Bool → Ω → ℝ}

def left (ν : I → Measure ℂ) (W : ℂ → ℂ → ℝ) (z : ℂ) (j : I) := ∫ y, W z y ∂ν j
def right (ν : I → Measure ℂ) (W : ℂ → ℂ → ℝ) (z : ℂ) (j : I) := ∫ y, W y z ∂ν j

theorem flip_cont (hf : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry fun y z => F z y) :=
  hf.comp continuous_swap

theorem slice_cont (hf : Continuous (Function.uncurry F)) (z : ℂ) :
    Continuous (F z) :=
  hf.comp (continuous_const.prodMk continuous_id)

theorem net (hs : ∀ i, IsCompact (s i)) (ht : IsCompact T)
    (hf : Continuous (Function.uncurry F)) (ha : 0 < a) :
    ∃ (L : Set ℂ), L.Finite ∧ ∀ z ∈ T, ∃ l : L,
      ∀ i, ∀ y ∈ s i, |F z y - F l.val y| ≤ a := by
  let S := ⋃ i, s i
  have hc : IsCompact S := isCompact_iUnion hs
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((ht.prod hc).uniformContinuousOn_of_continuous hf.continuousOn) a ha
  obtain ⟨L,hL,hfin,hcover⟩ := ht.finite_cover_balls hδ
  refine ⟨L,hfin,fun z hz => ?_⟩
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp (hcover hz)
  obtain ⟨hl,hdist⟩ := Set.mem_iUnion.mp hl
  refine ⟨⟨l,hl⟩,fun i y hy => ?_⟩
  have he : y ∈ S := Set.mem_iUnion.mpr ⟨i,hy⟩
  have hlt : dist (z,y) (l,y) < δ := by
    simpa [Prod.dist_eq] using (Metric.mem_ball.mp hdist)
  have := hd (z,y) ⟨hz,he⟩ (l,y) ⟨hL hl,he⟩ hlt
  rw [Real.dist_eq] at this
  exact this.le

theorem uniform_rule (hs : ∀ i, IsCompact (s i))
    (hν : ∀ i, ∀ᵐ y ∂ν i, y ∈ s i)
    (hw : Continuous (Function.uncurry W))
    (ht : IsCompact T) (hf : Continuous (Function.uncurry F)) (ha : 0 < a) :
    ∃ D : Rows s, (∀ i j, matrix D (right ν W) i j = matrix D (left ν W) j i) ∧
      ∀ i, ∀ z ∈ T, |(D i).avg (F z) - ∫ y, F z y ∂ν i| ≤ a := by
  obtain ⟨L,hL,he⟩ := net s hs ht hf (half_pos ha)
  let _ := hL.fintype
  obtain ⟨D,h₁,h₂⟩ := transpose_rule (p := left ν W) (q := right ν W) hs hν
    (fun j => kernel_cont (hs j) (hν j) hw)
    (fun j => kernel_cont (hs j) (hν j) (flip_cont hw))
    (fun i j => kernel_swap (hs i) (hs j) (hν i) (hν j) hw)
    (fun _ (l : L) => F l.val) (fun _ _ => slice_cont hf _)
  refine ⟨D,h₁,fun i z hz => ?_⟩
  obtain ⟨l,hl⟩ := he z hz
  exact (discrepancy_bound (D i) (hs i) (hν i) (slice_cont hf z) (slice_cont hf l)
    (hl i) (h₂ i l)).trans_eq (add_halves _)

end Quadrature
end PeresOne.Lattice.Mirror
end
end PartRowNet
end ArchiveExactQuadrature

section ArchiveUniversalLaw
section PartRichUniform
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

namespace Rich
open Sine

theorem row_difference {V F G : Profile B} (hv : Interior b a V)
    (hf : Interior b a F) (hg : Interior b a G) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : ∀ z ∈ solid ((b:ℝ)+1), |F.mean z - G.mean z| ≤ ε) :
    |Sine.green ((b:ℝ)+1) V.mean F.mean - Sine.green ((b:ℝ)+1) V.mean G.mean| ≤
      ε * (2 * limitBound b) := by
  obtain ⟨r,hv',hf',hg',hr⟩ :=
    (hv.small.and (hf.small.and (hg.small.and self_mem_nhdsWithin))).exists
  have hp : 0 < r := hr
  exact le_of_tendsto
    ((probe_limit hv' hf' hp).sub (probe_limit hv' hg' hp)).abs (probe_sub hv' hp hε hs)

def restricted (b : ℕ) (F : Profile B) : C(Domain (b+1),ℝ) :=
  ⟨fun z => F.mean z.val,F.mean_cont.comp continuous_subtype_val⟩

theorem point_difference (b : ℕ) (F G : Profile B) (z : ℂ) (hz : z ∈ solid ((b:ℝ)+1)) :
    |F.mean z - G.mean z| ≤ dist (restricted b F) (restricted b G) := by
  have hw : z ∈ solid ((b+1:ℕ):ℝ) := by simpa using hz
  rw [←Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist (f := restricted b F) (g := restricted b G) ⟨z,hw⟩

theorem variance_bound (hj : Realizes μ b F X) (hi : ∀ i, Interior b a (F i))
    (p q : I) (c : Bool) :
    Var[pick X p c - pick X q c;μ] ≤
      dist (restricted b (F p)) (restricted b (F q)) * (4 * limitBound b) := by
  have hl := pick_lp hj p c
  have hr := pick_lp hj q c
  have he (v : I) := (le_abs_self _).trans (row_difference (hi v) (hi p) (hi q)
    dist_nonneg (point_difference b (F p) (F q)))
  have ht := (le_abs_self _).trans (row_difference (hi q) (hi q) (hi p)
    dist_nonneg (point_difference b (F q) (F p)))
  rw [dist_comm] at ht
  rw [variance_sub hl hr,←covariance_self hl.aemeasurable,←covariance_self hr.aemeasurable,
    atom_cov hj hi,atom_cov hj hi,atom_cov hj hi]
  simp only [ite_true,greenMatrix]
  rw [symmetric (hi q) (hi p)] at ht
  linarith only [he p,ht]

end Rich
end Center
end PeresOne.Lattice
end
end PartRichUniform

section PartRichLimit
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

namespace Rich
open Sine

open TopologicalSpace

theorem continuous_test (hj : Realizes μ b F X) (hi : ∀ i, Interior b a (F i))
    {seq : ℕ → I} {q : I}
    (ht : Tendsto (fun n => restricted b (F (seq n))) atTop (𝓝 (restricted b (F q))))
    (c : Bool) :
    TendstoInMeasure μ (fun n => pick X (seq n) c) atTop (pick X q c) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have he := ((tendsto_iff_dist_tendsto_zero.mp ht).mul_const (4 * limitBound b)).div_const (ε^2)
  rw [zero_mul,zero_div] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => measureReal_nonneg) ?_
  intro n
  have hl := pick_lp hj (seq n) c
  have hr := pick_lp hj q c
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq (hl.sub hr) hε)
  simp only [Pi.sub_apply] at hm
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),
    integral_sub (hl.integrable (by norm_num)) (hr.integrable (by norm_num)),
    pick_centered hj,pick_centered hj,sub_zero] at hm
  simp only [sub_zero] at hm
  simp only [Real.norm_eq_abs,measureReal_def]
  exact hm.trans (div_le_div_of_nonneg_right (variance_bound hj hi _ _ _) (sq_nonneg _))

def DenseTests (b : ℕ) (F : I → Profile B) (d : ℕ → I) : Prop :=
  ∀ i, ∃ seq : ℕ → ℕ, Tendsto (fun n => restricted b (F (d (seq n)))) atTop
    (𝓝 (restricted b (F i)))

theorem dense_tests [Nonempty I] (b : ℕ) (F : I → Profile B) :
    ∃ d : ℕ → I, DenseTests b F d := by
  let T := Set.range (restricted b ∘ F)
  have : Nonempty T := ⟨⟨_,Classical.arbitrary I,rfl⟩⟩
  let Y := denseSeq T
  choose d hd using (fun n => (Y n).property)
  refine ⟨d,fun i => ?_⟩
  let p : T := ⟨_,i,rfl⟩
  obtain ⟨s,hs,he⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq T p)
  choose seq hseq using hs
  refine ⟨seq,?_⟩
  have hm := (continuous_subtype_val.tendsto p).comp he
  convert! hm using 1
  funext n
  exact (hd (seq n)).trans (congrArg Subtype.val (hseq n))

end Rich
end Center
end PeresOne.Lattice
end
end PartRichLimit

section PartRichDecode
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

namespace Rich
open Sine

open TopologicalSpace

variable {d₀ : ℕ → I}

theorem scalar_version (hj : Realizes μ b F X) (hi : ∀ i, Interior b a (F i))
    (hd : DenseTests b F d₀) (i : I) (c : Bool) :
    ∃ h : Sample ℕ → ℝ, Measurable h ∧
      ∀ᵐ v ∂μ, h (restrictData d₀ (X v)) = pick X i c v := by
  obtain ⟨seq,ht⟩ := hd i
  obtain ⟨ns,_,ha⟩ := (continuous_test hj hi ht c).exists_seq_tendsto_ae
  have hm (n : ℕ) : Measurable (pick (I := ℕ) id (seq (ns n)) c) :=
    pick_meas measurable_id _ _
  exact ⟨_,Measurable.limsup hm,ha.mono fun _ hv => hv.limsup_eq⟩

theorem decoded (hj : Realizes μ b F X) (hi : ∀ i, Interior b a (F i))
    (hd : DenseTests b F d₀) :
    ∃ H : Sample ℕ → Sample I, Measurable H ∧
      ∀ i, ∀ᵐ v ∂μ, H (restrictData d₀ (X v)) i = X v i := by
  choose h hm he using scalar_version hj hi hd
  refine ⟨fun z i => (h i true z,h i false z),
    measurable_pi_iff.mpr (fun i => (hm i true).prodMk (hm i false)),?_⟩
  intro i
  filter_upwards [he i true,he i false] with v h₁ h₂
  exact Prod.ext h₁ h₂

end Rich
end Center
end PeresOne.Lattice
end
end PartRichDecode

section PartRichWorld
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

namespace Rich
open Sine

open TopologicalSpace

abbrev Points (N : ℕ) := (ℕ × Slot N × ℕ) ⊕ Tag × ℕ

def positions : Points N → Total N := by
  let _ : Nonempty (Domain 4) := ⟨clip 4 0⟩
  exact Sum.map (fun p => (p.1,p.2.1,denseSeq (Domain 4) p.2.2))
    (fun p => (p.1,denseSeq (Domain 4) p.2))

def panel (v : World N) := restrictData positions (allRead v)

theorem panel_meas : Measurable (panel (N := N)) := (restrict_meas _).comp all_meas

theorem panel_inj : Function.Injective (panel (N := N)) := by
  let _ : Nonempty (Domain 4) := ⟨clip 4 0⟩
  intro v w h
  apply Prod.ext
  · funext i s
    apply ContinuousMap.coe_injective
    refine (denseRange_denseSeq (Domain 4)).equalizer (v.1 i s).continuous
      (w.1 i s).continuous (funext fun n => ?_)
    exact congrFun h (.inl (i,s,n))
  · funext t
    apply ContinuousMap.coe_injective
    refine (denseRange_denseSeq (Domain 4)).equalizer (v.2 t).continuous
      (w.2 t).continuous (funext fun n => ?_)
    exact congrFun h (.inr (t,n))

theorem inverse (N : ℕ) : ∃ f : Sample (Total N) → World N, Measurable f ∧
    ∀ v, f (allRead v) = v := by
  have he := (panel_meas (N := N)).measurableEmbedding panel_inj
  obtain ⟨g,hg,hg'⟩ := he.exists_measurable_extend (g := id) measurable_id
    (fun _ => ⟨0⟩)
  exact ⟨g ∘ restrictData positions,hg.comp (restrict_meas _),congrFun hg'⟩

end Rich
end Center
end PeresOne.Lattice
end
end PartRichWorld

section PartRichPush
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

namespace Rich
open Sine

open TopologicalSpace

variable {h : Kernel φ B} {hN : 0 < N}
abbrev Space (N : ℕ) := World N × Sample ℕ
abbrev Inputs (N : ℕ) (I : Type) := Total N ⊕ I

def family (h : Kernel φ B) (hN : 0 < N) (F : I → Profile B) : Inputs N I → Profile B :=
  Sum.elim (testsAt h hN) F

def combine (H : Sample ℕ → Sample I) (w : Space N) : Sample (Inputs N I) :=
  Sum.elim (allRead w.1) (H w.2)

theorem combine_meas {H : Sample ℕ → Sample I} (hm : Measurable H) :
    Measurable (combine (N := N) H) := by
  apply measurable_pi_iff.mpr
  rintro (q | i)
  · exact (measurable_pi_apply q).comp (all_meas.comp measurable_fst)
  · exact (measurable_pi_apply i).comp (hm.comp measurable_snd)

structure Realization (b : ℕ) (h : Kernel φ B) (hN : 0 < N)
    (P : ProbabilityMeasure (World N)) (F : I → Profile B) where
  law : ProbabilityMeasure (Space N)
  decode : Sample ℕ → Sample I
  names : ℕ → I
  preserve : MeasurePreserving Prod.fst (law : Measure (Space N)) (P : Measure (World N))
  process : Realizes (law : Measure (Space N)) b (family h hN F) (combine decode)
  same : ∀ᵐ w ∂(law : Measure (Space N)), ∀ n, decode w.2 (names n) = w.2 n

variable {ν : ProbabilityMeasure (Sample (Inputs N I))}

theorem original (g : Geometry 4 b N 1) (h : Kernel φ B) (hb : 40 ≤ b)
    (hj : Full b h g.start P) (hν : Joint b (family h g.start F) ν) :
    ν.map (restrictData Sum.inl) = P.map allRead :=
  (joint_exists h.positive (by norm_num : (0:ℝ) < 120) (Push.enlarged g h hb)).unique
    (pull_joint hν Sum.inl) hj

theorem extract {V : Sample (Total N) → World N} (hm : Measurable V)
    (hv : ∀ w, V (allRead w) = w) (he : ν.map (restrictData Sum.inl) = P.map allRead) :
    MeasurePreserving (V ∘ restrictData Sum.inl) (ν : Measure (Sample (Inputs N I)))
        (P : Measure (World N)) ∧
      ∀ q : Total N, ∀ᵐ z ∂(ν : Measure (Sample (Inputs N I))),
        allRead (V (restrictData Sum.inl z)) q = z (.inl q) := by
  have he' : (ν : Measure (Sample (Inputs N I))).map (restrictData Sum.inl) =
      (P : Measure (World N)).map allRead :=
    congrArg (fun p : ProbabilityMeasure (Sample (Total N)) => p.toMeasure) he
  constructor
  · refine ⟨hm.comp (restrict_meas _),?_⟩
    rw [←Measure.map_map hm (restrict_meas _),he',Measure.map_map hm all_meas,
      show V ∘ allRead = id from funext hv,Measure.map_id]
  · intro q
    have hg : ∀ᵐ z ∂((P : Measure (World N)).map allRead), allRead (V z) q = z q := by
      apply (ae_map_iff all_meas.aemeasurable (measurableSet_eq_fun
        ((measurable_pi_apply q).comp (all_meas.comp hm)) (measurable_pi_apply q))).2
      exact Eventually.of_forall fun w => congrArg (fun v => allRead v q) (hv w)
    rw [←he'] at hg
    exact ae_of_ae_map (restrict_meas Sum.inl).aemeasurable hg

end Rich
end Center
end PeresOne.Lattice
end
end PartRichPush

section PartRichExtend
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

namespace Rich
open Sine

open TopologicalSpace

theorem realize [Nonempty I] (g : Geometry 4 b N 1) (h : Kernel φ B) (hb : 40 ≤ b)
    (hj : Full b h g.start P) (hi : ∀ i, Interior b 120 (F i)) :
    Nonempty (Realization b h g.start P F) := by
  have hh (q) : Interior b 120 (family h g.start F q) := by
    cases q with
    | inl t => exact Push.enlarged g h hb t
    | inr i => exact hi i
  obtain ⟨ν,hν,_⟩ := joint_exists h.positive (by norm_num : (0:ℝ) < 120) hh
  obtain ⟨V,hm,hv⟩ := inverse N
  obtain ⟨hp,he⟩ := extract hm hv (original g h hb hj hν)
  let Y : Sample (Inputs N I) → Sample I := restrictData Sum.inr
  have hy : Realizes (ν : Measure (Sample (Inputs N I))) b F Y :=
    ⟨restrict_meas _,pull_joint hν Sum.inr⟩
  obtain ⟨d,hd⟩ := dense_tests b F
  obtain ⟨H,hH,hE⟩ := decoded hy hi hd
  let T (z : Sample (Inputs N I)) : Space N :=
    (V (restrictData Sum.inl z),restrictData d (Y z))
  have ht : Measurable T := hp.measurable.prodMk ((restrict_meas _).comp hy.meas)
  refine ⟨⟨ν.map T,H,d,⟨measurable_fst,?_⟩,⟨combine_meas hH,?_⟩,?_⟩⟩
  · rw [ProbabilityMeasure.toMeasure_map,Measure.map_map measurable_fst ht]
    exact hp.map_eq
  · change Joint b (family h g.start F) ((ν.map T).map (combine H))
    apply agree_joint hν ht (combine_meas hH)
    rintro (q | i)
    · exact he q
    · exact hE i
  · rw [ProbabilityMeasure.toMeasure_map,ae_all_iff]
    intro n
    apply (ae_map_iff ht.aemeasurable (measurableSet_eq_fun
      ((measurable_pi_apply (d n)).comp (hH.comp measurable_snd))
      ((measurable_pi_apply n).comp measurable_snd))).2
    exact hE (d n)

end Rich
end Center
end PeresOne.Lattice
end
end PartRichExtend

section PartRichAll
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

namespace Rich
open Sine

open TopologicalSpace

abbrev Test (b : ℕ) (B : ℝ) := {V : Profile B // Interior b 120 V}

abbrev Universe (b : ℕ) (h : Kernel φ B) (hN : 0 < N) (P : ProbabilityMeasure (World N)) :=
  Realization b h hN P (fun t : Test b B => t.val)

theorem universal (g : Geometry 4 b N 1) (h : Kernel φ B) (hb : 40 ≤ b)
    (hj : Full b h g.start P) : Nonempty (Universe b h g.start P) := by
  let i : Total N := Sum.inr ((0,false),clip 4 0)
  have : Nonempty (Test b B) := ⟨⟨_,Push.enlarged g h hb i⟩⟩
  exact realize g h hb hj (fun t : Test b B => t.property)

variable {h : Kernel φ B} {hN : 0 < N}

abbrev Law (T : Universe b h hN P) : Measure (Space N) := T.law

abbrev probeAt (h : Kernel φ B) (hN : 0 < N) (b : ℕ) :=
  family h hN (fun t : Test b B => t.val)

abbrev Keys (N b : ℕ) (B : ℝ) := Inputs N (Test b B)

abbrev value (T : Universe b h hN P) (i : Keys N b B) (c : Bool) :=
  pick (combine T.decode) i c

theorem interior (g : Geometry 4 b N 1) (h : Kernel φ B) (hb : 40 ≤ b)
    (p : Keys N b B) : Interior b 120 (probeAt h g.start b p) := by
  cases p with
  | inl t => exact Push.enlarged g h hb t
  | inr i => exact i.property

theorem cov (g : Geometry 4 b N 1) (h : Kernel φ B) (hb : 40 ≤ b)
    (T : Universe b h g.start P) (p q : Keys N b B) (c d : Bool) :
    cov[value T p c,value T q d;Law T] =
      if c = d then greenMatrix b (probeAt h g.start b) p q else 0 :=
  atom_cov T.process (interior g h hb) p q c d

end Rich
end Center
end PeresOne.Lattice
end
end PartRichAll
end ArchiveUniversalLaw
