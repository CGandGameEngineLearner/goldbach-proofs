import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage12
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage10
import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Stage13

section ArchiveSmallScales
section PartPatchRule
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

set_option maxHeartbeats 850000 in
theorem lap_product (hf : ContDiff ℝ 2 f) (hv : ContDiff ℝ 2 v) (z : ℂ) :
    lap (fun p => f p * v p) z = f z * lap v z + v z * lap f z +
    2 * dir 1 f z * dir 1 v z + 2 * dir Complex.I f z * dir Complex.I v z := by
  have hf' := hf.differentiable (by norm_num)
  have hv' := hv.differentiable (by norm_num)
  have he (e : ℂ) : dir e (fun x => f x * v x) =
      fun x => f x * dir e v x + v x * dir e f x :=
    funext fun p => dir_mul (hf' p) (hv' p) e
  have hd (e : ℂ) : dir e (dir e (fun x => f x * v x)) z =
      f z * dir e (dir e v) z + dir e v z * dir e f z +
        (v z * dir e (dir e f) z + dir e f z * dir e v z) := by
    have hu := (dir_c1 hf e).differentiable one_ne_zero z
    have hw := (dir_c1 hv e).differentiable one_ne_zero z
    rw [he,dir_add (u := fun x => f x * dir e v x) (v := fun x => v x * dir e f x) ((hf' z).mul hw) ((hv' z).mul hu),dir_mul (hf' z) hw,dir_mul (hv' z) hu]
  rw [lap,hd,hd,lap,lap]
  ring

set_option maxHeartbeats 850000 in
theorem lap_const (c : ℝ) (z : ℂ) : lap (fun _ => c) z = 0 := by
  have hd (e : ℂ) : dir e (fun _ => c) = fun _ => 0 := by ext; simp [dir]
  rw [lap,hd,hd]
  simp [dir]

set_option maxHeartbeats 850000 in
theorem lap_far {y : ℂ} (h : ∀ p, f p ≠ 0 → dist p y ≤ r) (hz : r < dist z y) :
    lap f z = 0 := by
  apply (lap_local (v := fun _ => 0) _).trans (lap_const _ _)
  have hd : Tendsto (fun p => dist p y) (𝓝 z) (𝓝 (dist z y)) :=
    (continuous_id.dist continuous_const).continuousAt
  filter_upwards [hd.eventually (eventually_gt_nhds hz)] with p hp
  exact by_contra fun he => (not_lt.mpr (h p he)) hp

set_option maxHeartbeats 850000 in
theorem dir_le (hL : 0 ≤ L) (hl : ∀ a b, |f a - f b| ≤ L * dist a b)
    {e : ℂ} (he : ‖e‖ = 1) (z : ℂ) : |dir e f z| ≤ L := by
  have hw : LipschitzWith ⟨L,hL⟩ f :=
    LipschitzWith.of_dist_le_mul fun a b => by rw [Real.dist_eq]; exact hl a b
  rw [dir,←Real.norm_eq_abs]
  exact ((fderiv ℝ f z).le_opNorm _).trans (by rw [he,mul_one]; exact norm_fderiv_le_of_lipschitz ℝ hw)

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchRule

section PartPatchShape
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

set_option maxHeartbeats 850000 in
structure Shape (R K : ℝ) (w : ℂ → ℝ) : Prop where
  pos : 0 < R
  nn : 0 ≤ K
  smooth : ContDiff ℝ 2 w
  size : ∀ z, |w z| ≤ K
  slope : ∀ y z, |w y - w z| ≤ K / R * dist y z
  decay : ∀ z, |lap w z| ≤ K / R^2

set_option maxHeartbeats 850000 in
theorem Shape.der (h : Shape R K f) {e : ℂ} (he : ‖e‖ = 1) (z : ℂ) :
    |dir e f z| ≤ K/R := dir_le (div_nonneg h.nn h.pos.le) h.slope he z

set_option maxHeartbeats 850000 in
theorem Shape.weaken (h : Shape R K f) (hkl : K ≤ L) : Shape R L f :=
  ⟨h.pos,h.nn.trans hkl,h.smooth,fun z => (h.size z).trans hkl,
    fun y z => (h.slope y z).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hkl h.pos.le) dist_nonneg),
    fun z => (h.decay z).trans (div_le_div_of_nonneg_right hkl (sq_nonneg _))⟩

set_option maxHeartbeats 850000 in
theorem compact_shape (h : ContDiff ℝ 2 w) (hc : HasCompactSupport w) (hr : 0 < R) :
    ∃ K, Shape R K w := by
  obtain ⟨u,hu⟩ := hc.exists_bound_of_continuous h.continuous
  obtain ⟨v,hv⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (h.continuous_fderiv (by norm_num))
  obtain ⟨d,hd⟩ := (lap_compact hc).exists_bound_of_continuous (lap_cont h)
  let K := max (max 0 u) (max (v*R) (d*R^2))
  refine ⟨K,hr,(le_max_left _ _).trans (le_max_left _ _),h,?_,?_,?_⟩
  · intro z
    rw [←Real.norm_eq_abs]
    exact (hu z).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro a b
    rw [←Real.norm_eq_abs,dist_eq_norm]
    have he : v ≤ K / R := (le_div_iff₀ hr).2 ((le_max_left _ _).trans (le_max_right _ _))
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => h.differentiable (by norm_num) z) (fun z _ => (hv z).trans he)
      convex_univ (Set.mem_univ b) (Set.mem_univ a)
  · intro z
    rw [←Real.norm_eq_abs]
    exact (hd z).trans ((le_div_iff₀ (sq_pos_of_pos hr)).2
      ((le_max_right _ _).trans (le_max_right _ _)))

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchShape

section PartPatchGap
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

set_option maxHeartbeats 850000 in
def gapCost (B : ℝ) := 16/Radial.mass + 32*B

set_option maxHeartbeats 850000 in
theorem cost_pos (h : Kernel density B) : 0 < gapCost B := by
  have hm := mass_pos
  have hb := h.positive
  unfold gapCost
  positivity

set_option maxHeartbeats 850000 in
theorem scaled_le (h : Kernel density B) (hR : 0 < R)
    (hr : R/4 ≤ r) (y z : ℂ) : |scaled density y r z| ≤ (16*B)/R^2 := by
  have hp : 0 < r := by linarith
  rw [scaled,abs_of_nonneg (div_nonneg (h.nn _) (sq_nonneg _))]
  refine (div_le_div_of_nonneg_right (h.height _) (sq_nonneg _)).trans ?_
  have hd : (R/4)^2 ≤ r^2 := pow_le_pow_left₀ (by positivity) hr 2
  exact (div_le_div_of_nonneg_left h.positive.le (by positivity) hd).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem gap_near (hr : 0 < r) (hs : 0 < s) (h₁ : r ≤ R) (h₂ : s ≤ R)
    (y z : ℂ) (hne : gapPot r s y z ≠ 0) : dist z y ≤ R := by
  rw [dist_eq_norm]
  exact le_of_not_gt fun h => hne (gap_zero hr hs (h₁.trans h.le) (h₂.trans h.le))

set_option maxHeartbeats 850000 in
theorem gap_shape (h : Kernel density B) (hR : 0 < R)
    (hr : R/4 ≤ r) (hs : R/4 ≤ s) (h₁ : r ≤ R) (h₂ : s ≤ R)
    (y : ℂ) : Shape R (gapCost B) (gapPot r s y) := by
  have hm := mass_pos
  have hb := h.positive
  have hp : 0 < r := by linarith
  have hq : 0 < s := by linarith
  have hl (z w : ℂ) : |gapPot r s y z - gapPot r s y w| ≤
      8/Radial.mass/R * dist z w := by
    refine (gap_bound hp hq hr hs (by positivity) y z w).trans_eq ?_
    ring
  refine ⟨hR,(cost_pos h).le,gap_smooth _ _ _,?_,?_,?_⟩
  · intro z
    by_cases hz : gapPot r s y z = 0
    · rw [hz,abs_zero]
      exact (cost_pos h).le
    have hd : dist (y + (R:ℂ)) y = R := by
      rw [dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    have hn : R ≤ ‖y + (R:ℂ) - y‖ := by rw [←dist_eq_norm,hd]
    have dz := gap_near hp hq h₁ h₂ _ _ hz
    have H := hl z (y + (R:ℂ))
    rw [gap_zero hp hq (h₁.trans hn) (h₂.trans hn),sub_zero] at H
    have hd' : dist z (y + (R:ℂ)) ≤ 2*R := by
      have := dist_triangle_right z (y + (R:ℂ)) y
      linarith
    refine (H.trans (mul_le_mul_of_nonneg_left hd' (by positivity))).trans ?_
    rw [show 8/Radial.mass/R*(2*R) = 16/Radial.mass by field_simp; ring,gapCost]
    linarith
  · intro z w
    refine (hl z w).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ?_ hR.le) dist_nonneg)
    unfold gapCost
    rw [show 16 / Radial.mass = 8 / Radial.mass + 8 / Radial.mass by ring]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  · intro z
    change |lap (fun v => pot r y v - pot s y v) z| ≤ _
    rw [lap_sub (pot_c _ _) (pot_c _ _),←abs_neg,show ∀ a b : ℝ, -(a-b) = -a - -b by intros;ring,pot_eq hp,pot_eq hq]
    exact (abs_sub _ _).trans ((add_le_add (scaled_le h hR hr y z)
      (scaled_le h hR hs y z)).trans <| by
        rw [←add_div]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        unfold gapCost
        have : 0 < 16/Radial.mass := by positivity
        linarith)

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchGap

section PartPatchProduct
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

set_option maxHeartbeats 850000 in
theorem Shape.translated (h : Shape R K f) (p z : ℂ) :
    |lap (fun v => f v - f p) z| ≤ K/R^2 := by
  rw [lap_sub h.smooth contDiff_const,lap_const,sub_zero]
  exact h.decay z

set_option maxHeartbeats 850000 in
theorem Shape.cross (h : Shape R K f) (g : Shape r L v)
    (p z : ℂ) {e : ℂ} (he : ‖e‖ = 1) :
    |2 * dir e (fun x => f x - f p) z * dir e v z| ≤ 2 * (K/R) * (L/r) := by
  rw [dir_sub (h.smooth.differentiable (by norm_num) z) (differentiableAt_const (f p)),
    show dir e (fun _ => f p) z = 0 by simp [dir],sub_zero,
    abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h.der he z) (by norm_num)) (g.der he z)
    (abs_nonneg _) (mul_nonneg (by norm_num) (div_nonneg h.nn h.pos.le))

set_option maxHeartbeats 850000 in
theorem Shape.product (h : Shape R K f) (g : Shape r L v) (hr : r ≤ R)
    (p z : ℂ) (hz : dist z p ≤ r) :
    |lap (fun u => (f u - f p) * v u) z| ≤ (6*K*L)/(R*r) := by
  have hp := h.pos
  have hq := g.pos
  have hk := h.nn
  have hl := g.nn
  have hw := (h.slope z p).trans (mul_le_mul_of_nonneg_left hz (div_nonneg hk hp.le))
  have he : |v z * lap (fun u => f u - f p) z| ≤ L*(K/(R*r)) := by
    rw [abs_mul]
    exact mul_le_mul (g.size z) ((h.translated p z).trans
      (div_le_div_of_nonneg_left hk (by positivity) (by rw [sq];gcongr)))
        (abs_nonneg _) hl
  have hd : |(f z - f p) * lap v z| ≤ (K/R*r)*(L/r^2) := by
    rw [abs_mul]
    exact mul_le_mul hw (g.decay z) (abs_nonneg _) (by positivity)
  have hc : ContDiff ℝ 2 (fun u => f u - f p) := h.smooth.sub contDiff_const
  rw [lap_product hc g.smooth]
  refine (abs_add_le _ _).trans <| (add_le_add
    ((abs_add_le _ _).trans <| add_le_add
      ((abs_add_le _ _).trans (add_le_add hd he)) (h.cross g p z norm_one))
    (h.cross g p z Complex.norm_I)).trans_eq ?_
  field_simp
  ring

set_option maxHeartbeats 850000 in
def cut (w : ℂ → ℝ) (r : ℝ) (p z : ℂ) := (w z - w p) * gapPot (r/2) r p z

set_option maxHeartbeats 850000 in
theorem cut_near (hr : 0 < r) (p z : ℂ) (hz : cut w r p z ≠ 0) : dist z p ≤ r :=
  gap_near (half_pos hr) hr (half_le_self hr.le) le_rfl _ _ (right_ne_zero_of_mul hz)

set_option maxHeartbeats 850000 in
theorem cut_bump (hw : Weight N j x w) (hr : 0 < r) (hR : r ≤ Shell.radius N j/4)
    (p : ℂ) : Bump (cut w r p) := by
  apply to_bump (N := N) (j := j) (x := x)
    ((hw.smooth.sub contDiff_const).mul (gap_smooth _ _ _))
  intro z hz
  have ht := cut_near hr p z hz
  have hne : w z - w p ≠ 0 := left_ne_zero_of_mul hz
  by_cases hv : w z = 0
  · have hp : w p ≠ 0 := by intro h; simp [h,hv] at hne
    exact (dist_triangle z p x.val).trans (by linarith [hw.near p hp])
  · linarith [hw.near z hv,Shell.radius_pos N j]

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchProduct

section PartPatchLayer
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

set_option maxHeartbeats 850000 in
structure Piece (R r K : ℝ) (F : ℂ → ℂ → ℝ) : Prop where
  pos : 0 < R
  fine : 0 < r
  le : r ≤ R
  nn : 0 ≤ K
  smooth : ∀ p, Bump (F p)
  near : ∀ p, ∃ y, ∀ z, F p z ≠ 0 → dist z y ≤ r
  size : ∀ p z, |F p z| ≤ K*r/R
  slope : ∀ p q z, |F p z - F q z| ≤ K/R * dist p q
  decay : ∀ p z, |lap (F p) z| ≤ K/(R*r)

set_option maxHeartbeats 850000 in
theorem half_shape (h : Kernel density B) (hr : 0 < r) (y : ℂ) :
    Shape r (gapCost B) (gapPot (r/2) r y) :=
  gap_shape h hr (by linarith) (by linarith) (half_le_self hr.le) le_rfl _

set_option maxHeartbeats 850000 in
theorem cut_lip_near (h : Kernel density B) (hw : Shape R K w) (hr : 0 < r)
    (p q z : ℂ) (hz : dist z p ≤ r) :
    |cut w r p z - cut w r q z| ≤ (2*K*gapCost B)/R * dist p q := by
  have hp := hw.pos
  have hk := hw.nn
  have hb := cost_pos h
  have H := (hw.slope z p).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have hd : |gapPot (r/2) r p z - gapPot (r/2) r q z| ≤ gapCost B/r*dist p q := by
    rw [gap_symm _ _ p z,gap_symm _ _ q z]
    exact (half_shape h hr z).slope p q
  have hv := (half_shape h hr q).size z
  have he := hw.slope q p
  rw [dist_comm q p] at he
  rw [show cut w r p z - cut w r q z = (w z - w p) *
      (gapPot (r/2) r p z - gapPot (r/2) r q z) +
      (w q - w p)*gapPot (r/2) r q z by unfold cut;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul H hd (abs_nonneg _) (by positivity))
    (mul_le_mul he hv (abs_nonneg _) (by positivity))).trans_eq ?_
  field_simp
  ring

set_option maxHeartbeats 850000 in
theorem cut_lip (h : Kernel density B) (hw : Shape R K w) (hr : 0 < r)
    (p q z : ℂ) : |cut w r p z - cut w r q z| ≤ (2*K*gapCost B)/R * dist p q := by
  by_cases hp : cut w r p z = 0
  · by_cases hq : cut w r q z = 0
    · have h₁ := hw.pos
      have h₂ := hw.nn
      have h₃ := cost_pos h
      rw [hp,hq,sub_self,abs_zero]
      positivity
    · rw [abs_sub_comm,dist_comm]
      exact cut_lip_near h hw hr q p z (cut_near hr _ _ hq)
  · exact cut_lip_near h hw hr p q z (cut_near hr _ _ hp)

set_option maxHeartbeats 850000 in
theorem cut_piece (h : Kernel density B) (hw : Weight N j x w)
    (hs : Shape (Shell.radius N j) K w) (hr : 0 < r)
    (hR : r ≤ Shell.radius N j/4) :
    Piece (Shell.radius N j) r (6*K*gapCost B) (cut w r) := by
  have hp := hs.pos
  have hk := hs.nn
  have hb := cost_pos h
  have he : r ≤ Shell.radius N j := by linarith
  refine ⟨hp,hr,he,by positivity,cut_bump hw hr hR,fun p => ⟨p,cut_near hr p⟩,?_,?_,?_⟩
  · intro p z
    by_cases hz : cut w r p z = 0
    · rw [hz,abs_zero]
      positivity
    have H := (hs.slope z p).trans (mul_le_mul_of_nonneg_left (cut_near hr p z hz)
      (div_nonneg hk hp.le))
    rw [cut,abs_mul]
    refine (mul_le_mul H ((half_shape h hr p).size z) (abs_nonneg _) (by positivity)).trans ?_
    rw [show K / Shell.radius N j * r * gapCost B = 1*K*gapCost B*r/Shell.radius N j by ring]
    gcongr;norm_num
  · intro p q z
    refine (cut_lip h hs hr p q z).trans ?_
    gcongr;norm_num
  · intro p z
    rcases le_or_gt (dist z p) r with hz|hz
    · exact hs.product (half_shape h hr p) he p z hz
    · rw [lap_far (cut_near hr p) hz,abs_zero]
      positivity

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchLayer
end ArchiveSmallScales

section ArchiveKernelPairs
section PartPatchLinear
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

set_option maxHeartbeats 850000 in
theorem lap_coeff (a : ℝ) (hf : ContDiff ℝ 2 f) (z : ℂ) :
    lap (fun u => a * f u) z = a * lap f z := by
  rw [lap_product contDiff_const hf,lap_const]
  simp [dir]

set_option maxHeartbeats 850000 in
theorem Shape.coeff (h : Shape R K f) (a : ℝ) :
    Shape R (|a| * K) (fun u => a*f u) := by
  refine ⟨h.pos,mul_nonneg (abs_nonneg _) h.nn,contDiff_const.mul h.smooth,?_,?_,?_⟩
  · intro z
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.size z) (abs_nonneg _)
  · intro x y
    rw [←mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.slope x y) (abs_nonneg a)).trans_eq (by ring)
  · intro z
    rw [lap_coeff a h.smooth,abs_mul]
    exact (mul_le_mul_of_nonneg_left (h.decay z) (abs_nonneg a)).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem Shape.plus (h : Shape R K f) (g : Shape R L v) :
    Shape R (K+L) (fun u => f u + v u) := by
  refine ⟨h.pos,add_nonneg h.nn g.nn,h.smooth.add g.smooth,?_,?_,?_⟩
  · intro z
    exact (abs_add_le _ _).trans (add_le_add (h.size z) (g.size z))
  · intro x y
    rw [add_sub_add_comm,add_div,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.slope x y) (g.slope x y))
  · intro z
    rw [lap_add h.smooth g.smooth,add_div]
    exact (abs_add_le _ _).trans (add_le_add (h.decay z) (g.decay z))

set_option maxHeartbeats 850000 in
theorem inside_radius (N j : ℕ) :
    width N (inside j) = Shell.radius N j/4 := by
  simp only [inside,width,Shell.radius,stepSize,factor,Bool.false_eq_true,ite_false,pow_add]
  ring

set_option maxHeartbeats 850000 in
theorem outer_radius (N j : ℕ) (c : Bool) :
    Shell.radius N j/4 ≤ width N (j,c) ∧ width N (j,c) ≤ Shell.radius N j := by
  have hp := Shell.radius_pos N j
  rw [width,←mul_assoc]
  change Shell.radius N j/4 ≤ Shell.radius N j * factor c ∧
    Shell.radius N j * factor c ≤ Shell.radius N j
  cases c <;> norm_num [factor] <;> constructor! <;> linarith

set_option maxHeartbeats 850000 in
def baseCost (B u : ℝ) :=
  |weights u false| * gapCost B + |weights u true| * gapCost B

set_option maxHeartbeats 850000 in
theorem base_shape (h : Kernel density B) (u : ℝ) (x : Domain 4) (j : ℕ) :
    Shape (Shell.radius N j) (baseCost B u) (Shell.core N u x j) := by
  have hp := Shell.radius_pos N j
  have hh (c : Bool) : Shape (Shell.radius N j) (gapCost B)
      (Shell.gap N x (inside j) (j,c)) := by
    unfold Shell.gap
    rw [inside_radius]
    exact gap_shape h hp le_rfl (outer_radius N j c).1 (by linarith)
      (outer_radius N j c).2 _
  have he := ((hh false).coeff (weights u false)).plus ((hh true).coeff (weights u true))
  have hid : Shell.core N u x j = fun z =>
      weights u false * Shell.gap N x (inside j) (j,false) z +
      weights u true * Shell.gap N x (inside j) (j,true) z := by
    funext z
    rw [Shell.core,Fintype.sum_bool,add_comm]
  rw [hid]
  exact he

set_option maxHeartbeats 850000 in
theorem base_near (N : ℕ) (u : ℝ) (x : Domain 4) (j : ℕ) (z : ℂ)
    (hz : Shell.core N u x j z ≠ 0) : dist z x.val ≤ Shell.radius N j := by
  by_contra ht
  apply hz
  refine sum_eq_zero fun c _ => mul_eq_zero_of_right _ ?_
  by_contra hd
  apply ht
  exact gap_near (width_pos N (inside j)) (width_pos N (j,c))
    (by rw [inside_radius]; linarith [Shell.radius_pos N j])
    (outer_radius N j c).2 _ _ hd

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchLinear

section PartPatchBase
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

set_option maxHeartbeats 850000 in
def low (w v : ℂ → ℝ) (p z : ℂ) := v p * w z - w p * v z

set_option maxHeartbeats 850000 in
theorem low_shape (hw : Shape R K w) (hv : Shape R L v) (p : ℂ) :
    Shape R (2*K*L) (low w v p) := by
  have he := (hw.coeff (v p)).plus (hv.coeff (-w p))
  have hid : low w v p = fun z => v p*w z + (-w p)*v z := by
    funext z;rw [low,neg_mul,sub_eq_add_neg]
  rw [hid]
  apply he.weaken
  rw [abs_neg]
  exact (add_le_add (mul_le_mul_of_nonneg_right (hv.size p) hw.nn)
    (mul_le_mul_of_nonneg_right (hw.size p) hv.nn)).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem low_slope (hw : Shape R K w) (hv : Shape R L v) (p q z : ℂ) :
    |low w v p z - low w v q z| ≤ (2*K*L)/R * dist p q := by
  rw [show low w v p z - low w v q z =
      (v p-v q)*w z - (w p-w q)*v z by unfold low;ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hk := hw.nn
  have hl := hv.nn
  have hr := hw.pos
  exact (add_le_add (mul_le_mul (hv.slope p q) (hw.size z) (abs_nonneg _) (by positivity))
    (mul_le_mul (hw.slope p q) (hv.size z) (abs_nonneg _) (by positivity))).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem near_bump (hf : ContDiff ℝ 2 f)
    (hi : ∀ z, f z ≠ 0 → dist z x.val ≤ Shell.radius N j) : Bump f := by
  refine ⟨hf,fun z hz => ?_⟩
  by_contra ht
  have hx := (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add x.property.1 x.property.2)
  norm_num at hx
  have hc := hi z ht
  rw [dist_eq_norm] at hc
  linarith only [hx,hz,hc,norm_sub_norm_le z x.val,small_radius N j]

set_option maxHeartbeats 850000 in
theorem low_piece (hw : Weight N j x w) (hs : Shape (Shell.radius N j) K w)
    (hv : Shape (Shell.radius N j) L v)
    (hn : ∀ z, v z ≠ 0 → dist z x.val ≤ Shell.radius N j) :
    Piece (Shell.radius N j) (Shell.radius N j) (2*K*L) (low w v) := by
  have he (p : ℂ) := low_shape hs hv p
  have hp := hs.pos
  have ht (p z : ℂ) (hz : low w v p z ≠ 0) : dist z x.val ≤ Shell.radius N j := by
    by_cases h : w z = 0
    · exact hn z fun hv => hz (by simp [low,h,hv])
    · linarith [hw.near z h]
  refine ⟨hp,hp,le_rfl,(he 0).nn,fun p => near_bump (he p).smooth (ht p),
    fun p => ⟨_,ht p⟩,?_,low_slope hs hv,?_⟩
  · intro p z
    rw [mul_div_cancel_right₀ _ hp.ne']
    exact (he p).size z
  · intro p z
    rw [←sq]
    exact (he p).decay z

set_option maxHeartbeats 850000 in
def offset (N : ℕ) (u : ℝ) (x : Domain 4) (j : ℕ) (a : ℝ) (z : ℂ) :=
  a * Shell.core N u x j z

set_option maxHeartbeats 850000 in
theorem offset_piece (h : Kernel density B) (hw : Weight N j x w)
    (hs : Shape (Shell.radius N j) K w) (u a : ℝ) :
    Piece (Shell.radius N j) (Shell.radius N j)
      (2*K*(|a| * baseCost B u)) (low w (offset N u x j a)) :=
  low_piece hw hs ((base_shape h u x j).coeff a)
    (fun z hz => base_near N u x j z (right_ne_zero_of_mul hz))

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchBase

section PartPatchSeries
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

set_option maxHeartbeats 850000 in
theorem Piece.weaken {F : ℂ → ℂ → ℝ} (h : Piece R r K F) (hk : K ≤ L) :
    Piece R r L F := by
  have hp := h.pos
  have hq := h.fine
  refine ⟨hp,hq,h.le,h.nn.trans hk,h.smooth,h.near,?_,?_,?_⟩
  · intro p z
    exact (h.size p z).trans (by gcongr)
  · intro p q z
    exact (h.slope p q z).trans (by gcongr)
  · intro p z
    exact (h.decay p z).trans (by gcongr)

set_option maxHeartbeats 850000 in
def ratio (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => t * stepSize n

set_option maxHeartbeats 850000 in
def term (w v : ℂ → ℝ) (s : ℝ) : ℕ → ℂ → ℂ → ℝ
  | 0 => low w v
  | n+1 => cut w (s*stepSize n)

set_option maxHeartbeats 850000 in
theorem step_small (n : ℕ) : stepSize n ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
set_option maxHeartbeats 850000 in
theorem step_strict (n : ℕ) : 0 < stepSize n := by unfold stepSize;positivity
set_option maxHeartbeats 850000 in
theorem step_next (n : ℕ) : stepSize (n+1) = stepSize n / 2 := by
  rw [stepSize,stepSize,pow_succ];ring

set_option maxHeartbeats 850000 in
theorem ratio_le (ht : t ≤ 1/4) (n : ℕ) : ratio t n ≤ stepSize n := by
  cases n with
  | zero => simp [ratio,stepSize]
  | succ n =>
    rw [ratio,step_next]
    have := mul_le_mul_of_nonneg_right ht (step_strict n).le
    linarith [step_strict n]

set_option maxHeartbeats 850000 in
structure Series (R t K : ℝ) (F : ℕ → ℂ → ℂ → ℝ) : Prop where
  pos : 0 < R
  fine : 0 < t
  small : t ≤ 1/4
  nn : 0 ≤ K
  pieces : ∀ n, Piece R (R*ratio t n) K (F n)

set_option maxHeartbeats 850000 in
def price (B u a K : ℝ) :=
  max (2*K*(|a| * baseCost B u)) (6*K*gapCost B)

set_option maxHeartbeats 850000 in
theorem series (h : Kernel density B) (hw : Weight N j x w)
    (hs : Shape (Shell.radius N j) K w) (u a : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1/4) (he : s = Shell.radius N j*t) :
    Series (Shell.radius N j) t (price B u a K) (term w (offset N u x j a) s) := by
  have hp := hs.pos
  have hq := offset_piece h hw hs u a
  refine ⟨hp,ht,ht',hq.nn.trans (le_max_left _ _),?_⟩
  intro n
  cases n with
  | zero =>
    rw [ratio,mul_one,term]
    exact hq.weaken (le_max_left _ _)
  | succ l =>
    rw [term,ratio,←mul_assoc,←he]
    have hs' : 0 < s := by rw [he];positivity
    have hr : s*stepSize l ≤ Shell.radius N j/4 := by
      refine (mul_le_of_le_one_right hs'.le (step_small l)).trans ?_
      rw [he,div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left ht' hp.le
    exact (cut_piece h hw hs (mul_pos hs' (step_strict l)) hr).weaken (le_max_right _ _)

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchSeries

section PartPatchArea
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

set_option maxHeartbeats 850000 in
theorem volume_disk (hr : 0 < r) (y : ℂ) :
    volume.real (closedBall y r) = r^2 * Real.pi := by
  rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le,ENNReal.coe_toReal]
  rfl

set_option maxHeartbeats 850000 in
theorem pair_le (hp : 0 < r) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (x y : ℂ) (hs : ∀ z, f z ≠ 0 → dist z x ≤ r ∨ dist z y ≤ r)
    (hf : ∀ z, |f z| ≤ D) (hv : ∀ z, |lap v z| ≤ E) :
    |bilinear f v| ≤ D*E*(2*r^2*Real.pi) := by
  let A := closedBall x r ∪ closedBall y r
  let g (z : ℂ) := f z * (-lap v z)
  have he : ∫ z in A, g z = ∫ z, g z := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have ht : f z = 0 := by_contra fun hn => hz (hs z hn)
    simp [g,ht]
  have ha : volume A < ⊤ := ((isCompact_closedBall x r).union
    (isCompact_closedBall y r)).measure_lt_top
  have hm : volume.real A ≤ 2*r^2*Real.pi := by
    refine (measureReal_union_le _ _).trans_eq ?_
    rw [volume_disk hp,volume_disk hp]
    ring
  change |∫ z, g z| ≤ _
  rw [←he,←Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const ha (C := D*E) ?_).trans
    (mul_le_mul_of_nonneg_left hm (mul_nonneg hD hE))
  intro z _
  unfold g
  rw [Real.norm_eq_abs,abs_mul,abs_neg]
  exact mul_le_mul (hf z) (hv z) (abs_nonneg _) hD

set_option maxHeartbeats 850000 in
theorem pair_sub (hf : Bump f) (hw : Bump w) (hv : Bump v) :
    bilinear f v - bilinear w v = bilinear (fun z => f z - w z) v := by
  unfold bilinear
  rw [←integral_sub (bilinear_int hf.smooth.continuous hv)
    (bilinear_int hw.smooth.continuous hv)]
  simp only [sub_mul]

set_option maxHeartbeats 850000 in
theorem pair_raw (hf : Piece S (S*δ) K F) (hv : Piece R (R*δ) K G)
    (p q : ℂ) :
    |bilinear (F p) (G q)| ≤ 2*Real.pi*K^2 * δ^2 * (S/R)^2 := by
  obtain ⟨x,hx⟩ := hf.near p
  have hp := hf.pos
  have hq := hv.pos
  have ht := hf.fine
  have hδ : 0 < δ := pos_of_mul_pos_right ht hp.le
  have hk := hf.nn
  refine (pair_le ht (by positivity : 0 ≤ K*(S*δ)/S)
    (by positivity : 0 ≤ K/(R*(R*δ))) x x
    (fun z h => Or.inl (hx z h)) (hf.size p) (hv.decay q)).trans_eq ?_
  field_simp

set_option maxHeartbeats 850000 in
theorem pair_move (hf : Piece S (S*δ) K F) (hv : Piece R (R*δ) K G)
    (p p' q : ℂ) (hd : dist p p' ≤ S*D) :
    |bilinear (F p) (G q) - bilinear (F p') (G q)| ≤
      2*Real.pi*K^2 * δ * D * (S/R)^2 := by
  obtain ⟨x,hx⟩ := hf.near p
  obtain ⟨y,hy⟩ := hf.near p'
  have hp := hf.pos
  have hq := hv.pos
  have ht := hf.fine
  have hδ : 0 < δ := pos_of_mul_pos_right ht hp.le
  have hk := hf.nn
  have hD := dist_nonneg.trans hd
  rw [pair_sub (hf.smooth p) (hf.smooth p') (hv.smooth q)]
  refine (pair_le ht (by positivity : 0 ≤ K/S*(S*D))
    (by positivity : 0 ≤ K/(R*(R*δ))) x y ?_ ?_ (hv.decay q)).trans_eq ?_
  · intro z hz
    by_cases h : F p z = 0
    · exact Or.inr (hy z fun h' => hz (by rw [h,h',sub_self]))
    exact Or.inl (hx z h)
  · intro z
    exact (hf.slope p p' z).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  · field_simp

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchArea
end ArchiveKernelPairs

section ArchiveBlockVariance
section PartPatchSum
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

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem var_add (h₁ : MemLp X₁ 2 μ) (h₂ : MemLp X₂ 2 μ)
    (ha : 0 < a₁) (hb' : 0 < a₂)
    (hv : Var[X₁;μ] ≤ D*a₁^2) (hw : Var[X₂;μ] ≤ D*a₂^2) :
    Var[X₁ + X₂;μ] ≤ D*(a₁+a₂)^2 := by
  have he := variance_nonneg (a₂ • X₁ - a₁ • X₂) μ
  rw [variance_sub (h₁.const_smul a₂) (h₂.const_smul a₁),variance_smul,variance_smul,
    covariance_smul_left,covariance_smul_right] at he
  have hx : cov[X₁,X₂;μ] ≤ D*a₁*a₂ := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hb')
    linarith only [he,mul_le_mul_of_nonneg_left hv (sq_nonneg a₂),
      mul_le_mul_of_nonneg_left hw (sq_nonneg a₁)]
  rw [variance_add h₁ h₂]
  linarith only [hv,hw,hx]

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem var_series {Y : ℕ → Ω → ℝ} (hD : 0 ≤ D)
    (hl : ∀ l, MemLp (Y l) 2 μ) (hv : ∀ l, Var[Y l;μ] ≤ D*stepSize l) (m : ℕ) :
    Var[∑ l ∈ range m, Y l;μ] ≤ 16 * D := by
  let a (l : ℕ) := (3/4:ℝ)^l
  have ha (l : ℕ) : 0 < a l := by unfold a;positivity
  have hi (l : ℕ) : Var[Y l;μ] ≤ D*(a l)^2 :=
    (hv l).trans (mul_le_mul_of_nonneg_left (Energy.depth_le l) hD)
  have he (k : ℕ) : Var[∑ l ∈ range k, Y l;μ] ≤ D*(∑ l ∈ range k, a l)^2 := by
    induction k with
    | zero => simp [variance_zero]
    | succ k ih =>
      rw [sum_range_succ,sum_range_succ]
      by_cases h : k = 0
      · subst k
        simpa using hi 0
      have hp := sum_pos (s := range k) (fun l _ => ha l)
        (nonempty_range_iff.mpr h)
      exact var_add (memLp_finsetSum' _ fun i _ => hl i) (hl k) hp (ha k) ih (hi k)
  have hu : ∑ l ∈ range m, a l ≤ 4 := by
    have H := geom_sum_mul (3/4:ℝ) m
    change (∑ l ∈ range m, a l) * _ = a m - 1 at H
    linarith only [H,ha m]
  have hn := sum_nonneg (s := range m) (fun l _ => (ha l).le)
  exact (he m).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hn hu 2) hD).trans_eq (by ring))

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem var_lag [Fintype I] {Y : I → Ω → ℝ} {d : I → ℕ}
    (hd : Function.Injective d) (hD : 0 ≤ D)
    (hl : ∀ i, MemLp (Y i) 2 μ)
    (hv : ∀ i j, |cov[Y i,Y j;μ]| ≤ D*stepSize (Energy.lag (d i) (d j)))
    (w : I → ℝ) :
    Var[∑ i, w i • Y i;μ] ≤ D*(4*∑ i, (w i)^2) := by
  have he := Energy.weighted_lag hd (fun i => |w i|)
  simp only [sq_abs] at he
  rw [variance_sum (fun i => (hl i).const_smul (w i))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hD)
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [covariance_smul_left,covariance_smul_right]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hv i j) (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchSum

section PartPatchJump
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

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def block (U : ℕ → ℂ → ℂ → ℝ) (c : Bool) (m : ℕ) (p : ℂ) :=
  ∑ l ∈ range m, force g h hb T (U l p) c

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def jump (U : ℕ → ℂ → ℂ → ℝ) (c : Bool) (n : ℕ) (p q : ℂ) (l : ℕ) :=
  if l < n then force g h hb T (U l p) c - force g h hb T (U l q) c
  else force g h hb T (U l p) c

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem block_combo (U : ℕ → ℂ → ℂ → ℝ) (c : Bool) (m : ℕ) (p : ℂ) :
    Combo (Rich.raw g h T) (block g h hb T U c m p) :=
  Combo.sum _ fun _ _ => force_combo g h hb T _ _

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem jump_combo (U : ℕ → ℂ → ℂ → ℝ) (c : Bool) (n : ℕ) (p q : ℂ) (l : ℕ) :
    Combo (Rich.raw g h T) (jump g h hb T U c n p q l) := by
  unfold jump
  split
  · exact (force_combo g h hb T _ _).sub (force_combo g h hb T _ _)
  · exact force_combo g h hb T _ _

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem jump_sum (U : ℕ → ℂ → ℂ → ℝ) (c : Bool) {m : ℕ} (hm : n ≤ m) (p q : ℂ) :
    block g h hb T U c m p - block g h hb T U c n q =
      ∑ l ∈ range m, jump g h hb T U c n p q l := by
  have he : (range m).filter (fun l => l < n) = range n := by
    ext a; simp only [mem_filter,mem_range];omega
  have H (l : ℕ) : jump g h hb T U c n p q l =
      force g h hb T (U l p) c - (if l < n then force g h hb T (U l q) c else 0) := by
    unfold jump;split <;> simp
  simp_rw [H]
  rw [sum_sub_distrib,←sum_filter,he,block,block]

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def factorCost (K : ℝ) := 4*Real.pi*K^2
set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem factorCost_nn (K : ℝ) : 0 ≤ factorCost K := by unfold factorCost;positivity

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem move_cov (hf : Piece S (S*δ) K F) (hv : Piece R (R*δ) K G)
    (c : Bool) (p p' q q' : ℂ) (hd : dist p p' ≤ S*D) :
    |cov[force g h hb T (F p) c - force g h hb T (F p') c,
        force g h hb T (G q) c - force g h hb T (G q') c;Rich.Law T]| ≤
      factorCost K * δ * D * (S/R)^2 := by
  have hl := force_lp g h hb T
  rw [covariance_sub_right ((hl _ _).sub (hl _ _)) (hl _ _) (hl _ _),
    covariance_sub_left (hl _ _) (hl _ _) (hl _ _),
    covariance_sub_left (hl _ _) (hl _ _) (hl _ _)]
  simp only [force_pair g h hb T (hf.smooth _) (hv.smooth _),ite_true]
  exact (abs_sub _ _).trans ((add_le_add (pair_move hf hv p p' q hd)
    (pair_move hf hv p p' q' hd)).trans_eq (by unfold factorCost;ring))

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem jump_cov (hf : Series S t K U) (hv : Series R t K V)
    (c : Bool) (p p' q q' : ℂ) (hd : dist p p' ≤ S*D) (hn : stepSize n ≤ D) (l : ℕ) :
    |cov[jump g h hb T U c n p p' l,jump g h hb T V c n q q' l;Rich.Law T]| ≤
      factorCost K * stepSize l * D * (S/R)^2 := by
  have hD := (step_strict n).trans_le hn
  have ha := hf.pieces l
  have hb' := hv.pieces l
  have hδ := ratio_le hf.small l
  have hδ' := pos_of_mul_pos_right ha.fine hf.pos.le
  have hk := factorCost_nn K
  unfold jump
  split
  · refine (move_cov g h hb T ha hb' c p p' q q' hd).trans ?_
    gcongr
  · rename_i hnl
    have hu : ratio t l ≤ D := hδ.trans (le_trans
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (le_of_not_gt hnl)) hn)
    rw [force_pair g h hb T (ha.smooth p) (hb'.smooth q),ite_eq_left rfl]
    refine (pair_raw ha hb' p q).trans ?_
    rw [sq (ratio t l),←mul_assoc,factorCost]
    have := step_strict l
    gcongr;norm_num

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchJump

section PartPatchVariance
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

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem block_var (hf : Series R t K U) (c : Bool) {m : ℕ} (hm : n ≤ m)
    (p q : ℂ) (hd : dist p q ≤ R*D) (hn : stepSize n ≤ D) :
    Var[block g h hb T U c m p - block g h hb T U c n q;Rich.Law T] ≤
      16 * (factorCost K * D) := by
  rw [jump_sum g h hb T _ _ hm]
  have hD := (step_strict n).trans_le hn
  have hl (l : ℕ) := (jump_combo g h hb T U c n p q l).lp (atom_process T.process)
  apply var_series (mul_nonneg (factorCost_nn K) hD.le) hl
  intro l
  have he := jump_cov g h hb T hf hf c p q p q hd hn l
  rw [covariance_self (hl l).aemeasurable,div_self hf.pos.ne',one_pow,mul_one] at he
  exact ((le_abs_self _).trans he).trans_eq (by ring)

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem ratio_lag {i j : ℕ} (hij : j ≤ i) (hL : 0 < L) :
    ((L*stepSize i)/(L*stepSize j))^2 ≤ stepSize (Energy.lag i j) := by
  have he : stepSize i = stepSize (i-j)*stepSize j := by
    simp only [stepSize,←pow_add,Nat.sub_add_cancel hij]
  rw [Energy.lag,Nat.sub_eq_zero_of_le hij,Nat.add_zero,he,
    show L * (stepSize (i-j) * stepSize j) = stepSize (i-j) * (L*stepSize j) by ring,
    mul_div_cancel_right₀ _ (mul_pos hL (step_strict j)).ne',sq]
  exact mul_le_of_le_one_right (step_strict _).le (step_small _)

variable {seq : I → ℕ} {W : I → ℕ → ℂ → ℂ → ℝ} {p q : I → ℂ}

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem jumps_lag (hL : 0 < L) (hf : ∀ i, Series (L*stepSize (seq i)) t K (W i))
    (c : Bool) (hd : ∀ i, dist (p i) (q i) ≤ L*stepSize (seq i)*D)
    (hn : stepSize n ≤ D) (l : ℕ) (i j : I) :
    |cov[jump g h hb T (W i) c n (p i) (q i) l,
      jump g h hb T (W j) c n (p j) (q j) l;Rich.Law T]| ≤
    (factorCost K * stepSize l * D)*stepSize (Energy.lag (seq i) (seq j)) := by
  have hh : 0 ≤ factorCost K * stepSize l * D :=
    mul_nonneg (mul_nonneg (factorCost_nn _) (step_strict _).le) ((step_strict n).le.trans hn)
  rcases le_total (seq j) (seq i) with hij|hij
  · exact (jump_cov g h hb T (hf i) (hf j) c _ _ _ _ (hd i) hn l).trans
      (mul_le_mul_of_nonneg_left (ratio_lag hij hL) hh)
  · rw [covariance_comm,Energy.lag_comm]
    exact (jump_cov g h hb T (hf j) (hf i) c _ _ _ _ (hd j) hn l).trans
      (mul_le_mul_of_nonneg_left (ratio_lag hij hL) hh)

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem blocks_var [Fintype I] (hL : 0 < L) (hs : Function.Injective seq)
    (hf : ∀ i, Series (L*stepSize (seq i)) t K (W i)) (c : Bool)
    {m : ℕ} (hm : n ≤ m) (hd : ∀ i, dist (p i) (q i) ≤ L*stepSize (seq i)*D)
    (hn : stepSize n ≤ D) (w : I → ℝ) :
    Var[∑ i, w i • (block g h hb T (W i) c m (p i) -
      block g h hb T (W i) c n (q i));Rich.Law T] ≤
      64 * factorCost K * D * (∑ i, (w i)^2) := by
  have hD := (step_strict n).trans_le hn
  have hk := factorCost_nn K
  let Y (l : ℕ) (i : I) := jump g h hb T (W i) c n (p i) (q i) l
  have hl (l : ℕ) (i : I) : MemLp (Y l i) 2 (Rich.Law T) :=
    (jump_combo g h hb T _ _ _ _ _ _).lp (atom_process T.process)
  have he (l : ℕ) : Var[∑ i, w i • Y l i;Rich.Law T] ≤
      (4 * factorCost K * D * (∑ i, (w i)^2)) * stepSize l := by
    have hh := step_strict l
    exact (var_lag hs (by positivity : 0 ≤ factorCost K * stepSize l * D) (hl l)
      (jumps_lag g h hb T hL hf c hd hn l) w).trans_eq (by ring)
  have hi (l : ℕ) : MemLp (∑ i, w i • Y l i) 2 (Rich.Law T) :=
    memLp_finsetSum' _ fun i _ => (hl l i).const_smul _
  simp_rw [jump_sum g h hb T _ c hm,Finset.smul_sum]
  rw [sum_comm]
  exact (var_series (by positivity) hi he m).trans_eq (by ring)

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchVariance
end ArchiveBlockVariance

section ArchiveCorrectionRows
section PartPatchRepresent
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

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
structure Rep (c : Bool) (f : ℂ → ℝ) (Y : Rich.Space N → ℝ) : Prop where
  cont : Continuous f
  combo : Combo (Rich.raw g h T) Y
  effect_eq : ∀ p d, cov[Y,Rich.value T p d;Rich.Law T] =
    if c = d then effect f (probeAt h g.start b p) else 0

section
variable {g h T}

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem Rep.ae (h₁ : Rep g h T c f₁ Y₁) (h₂ : Rep g h T c f₂ Y₂) (he : f₁ = f₂) :
    Y₁ =ᵐ[Rich.Law T] Y₂ := by
  apply same g h T _ _ h₁.combo h₂.combo
  intro p d
  rw [h₁.effect_eq,h₂.effect_eq,he]

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem Rep.mul (h₁ : Rep g h T c f₁ Y₁) (a : ℝ) :
    Rep g h T c (fun z => a*f₁ z) (a • Y₁) := by
  refine ⟨continuous_const.mul h₁.cont,h₁.combo.smul _,?_⟩
  intro p d
  rw [covariance_smul_left,h₁.effect_eq]
  simp only [effect,mul_assoc,integral_const_mul]
  split <;> simp

include hb in
set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem Rep.add (h₁ : Rep g h T c f₁ Y₁) (h₂ : Rep g h T c f₂ Y₂) :
    Rep g h T c (fun z => f₁ z + f₂ z) (Y₁ + Y₂) := by
  refine ⟨h₁.cont.add h₂.cont,h₁.combo.add h₂.combo,?_⟩
  intro p d
  have hi := Rich.interior g h hb p
  rw [covariance_add_left (h₁.combo.lp (atom_process T.process))
    (h₂.combo.lp (atom_process T.process)) (pick_lp T.process _ _),
    h₁.effect_eq,h₂.effect_eq]
  simp only [effect,add_mul,integral_add (integrable_effect hi h₁.cont)
    (integrable_effect hi h₂.cont)]
  split <;> simp

include hb in
set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem Rep.sub (h₁ : Rep g h T c f₁ Y₁) (h₂ : Rep g h T c f₂ Y₂) :
    Rep g h T c (fun z => f₁ z - f₂ z) (Y₁ - Y₂) := by
  simpa only [neg_one_smul,neg_one_mul,sub_eq_add_neg] using Rep.add hb h₁ (h₂.mul (-1))
end

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem force_rep (c : Bool) (hf : Bump f) : Rep g h T c f (force g h hb T f c) :=
  ⟨hf.smooth.continuous,force_combo g h hb T f c,fun p d => force_cov g h hb T p hf c d⟩

include hj hb in
set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem anchor_rep (u : ℝ) (x : Domain 4) (j : ℕ) (c : Bool) :
    Rep g h T c (Shell.core N u x j) (anchor (originalRead N) u c x j) := by
  have heq : response N u x x j (inside j) = Shell.core N u x j := by
    ext z; simp [response,Shell.gap,gapPot]
  have hid : Shell.residual (originalRead N) u c x x j (inside j) =
      anchor (originalRead N) u c x j := by simp [Shell.residual,moving]
  rw [←hid]
  refine ⟨core_cont _ _ _ _,lift_combo g h T (combo_res _ _ _ _ _ _ _),?_⟩
  intro p d
  rw [response_cov g h hb T hj,heq]

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchRepresent

section PartPatchIdentify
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

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def finite (w v : ℂ → ℝ) (s : ℝ) (m : ℕ) (p z : ℂ) :=
  low w v p z + (w z-w p) * gapPot (s*stepSize m) s p z

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem finite_succ (w v : ℂ → ℝ) (s : ℝ) (m : ℕ) (p : ℂ) :
    finite w v s (m+1) p =
      fun z => finite w v s m p z + cut w (s*stepSize m) p z := by
  ext z
  simp only [finite,cut,gapPot,step_next,←mul_div_assoc]
  ring

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem block_rep (hw : Weight N j x w) (hs : 0 < s) (hR : s ≤ Shell.radius N j/4)
    (u a : ℝ) (p : ℂ) (c : Bool) (m : ℕ) :
    Rep g h T c (finite w (offset N u x j a) s m p)
      (block g h hb T (term w (offset N u x j a) s) c (m+1) p) := by
  induction m with
  | zero =>
    have H := compact_shape hw.smooth hw.bump.compact (Shell.radius_pos N j)
    obtain ⟨K,hK⟩ := H
    have H₀ := (offset_piece h hw hK u a).smooth p
    have he : finite w (offset N u x j a) s 0 p = low w (offset N u x j a) p := by
      ext z; simp [finite,gapPot,stepSize]
    rw [he,block,sum_range_one,term]
    exact force_rep g h hb T c H₀
  | succ m ih =>
    have hl := (mul_le_of_le_one_right hs.le (step_small m)).trans hR
    have hp := cut_bump hw (mul_pos hs (step_strict m)) hl p
    rw [finite_succ,block,sum_range_succ,term]
    exact Rep.add hb ih (force_rep g h hb T c hp)

include hj in
set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem forward_rep (hw : Weight N j x w) (hr : 0 < r) (hs : 0 < s)
    (hr' : r ≤ Shell.radius N j/4) (hs' : s ≤ Shell.radius N j/4)
    (u a : ℝ) (p : ℂ) (c : Bool) :
    Rep g h T c (kernel N u x j w a r s p) (forward g h hb T u x j w a r s p c) := by
  by_cases hp : w p = 0
  · have he : kernel N u x j w a r s p = (fun _ => 0) := by ext; simp [kernel,hp]
    rw [he,forward,hp,zero_smul]
    exact ⟨continuous_const,Combo.zero _,fun q d => by simp [effect]⟩
  have H := to_bump (gap_smooth _ _ _) (local_gap (hw.near p hp) hr hs hr' hs')
  exact (Rep.add hb (force_rep g h hb T c H) ((anchor_rep g h hb T hj u x j c).mul a)).mul (w p)

include hj in
set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem exact_row (hw : Weight N j x w) (hs : 0 < s) (hR : s ≤ Shell.radius N j/4)
    {m : ℕ} (he : r = s*stepSize m) (u a : ℝ) (p : ℂ) (c : Bool) :
    reverseRow g h hb T u x j w a r s p c - forward g h hb T u x j w a r s p c
      =ᵐ[Rich.Law T] block g h hb T (term w (offset N u x j a) s) c (m+1) p := by
  have hr : 0 < r := he.symm ▸ mul_pos hs (step_strict m)
  have hh : r ≤ Shell.radius N j/4 :=
    he.trans_le ((mul_le_of_le_one_right hs.le (step_small m)).trans hR)
  have h₁ := forward_rep g h hb T hj hw hr hs hh hR u a p c
  have h₂ := force_rep g h hb T c (back_bump hw u a r s p)
  apply (Rep.sub hb h₂ h₁).ae (block_rep g h hb T hw hs hR u a p c m)
  ext z
  rw [backward,kernel,finite,low,offset,offset,he]
  ring

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchIdentify

section PartPatchRows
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

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def lengthAt (N k n : ℕ) := 21*n - (N+k)

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem length_late (N k : ℕ) :
    ∀ᶠ n in atTop, n ≤ lengthAt N k n ∧
      scale n = width N (k,false) * stepSize (lengthAt N k n) := by
  filter_upwards [eventually_ge_atTop (N+k)] with n hn
  constructor
  · unfold lengthAt; omega
  · simp only [scale,width,factor,Bool.false_eq_true,ite_false,mul_one,stepSize,←pow_add]
    rw [show k + N + lengthAt N k n = 21*n by unfold lengthAt;omega]

include hj in
set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem rows_eq {A : I → Set ℂ} (D : Rows A) (hw : Weight N j x w)
    (hs : 0 < s) (hR : s ≤ Shell.radius N j/4)
    {m : ℕ} (he : r = s*stepSize m) (u a : ℝ) (i : I) (c : Bool) :
    adjust D (forward g h hb T u x j w a r s)
      (reverseRow g h hb T u x j w a r s) (c,i) =ᵐ[Rich.Law T]
      mixRow (D i) (block g h hb T (term w (offset N u x j a) s) c (m+1)) := by
  have H (l : Fin (D i).size) := exact_row g h hb T hj hw hs hR he u a ((D i).node l) c
  filter_upwards [ae_all_iff.mpr H] with z hz
  simp only [adjust,Quadrature.operator,mixRow,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    ←sum_sub_distrib,←mul_sub]
  exact sum_congr rfl fun l _ => congrArg (fun y => (D i).weight l * y) (hz l)

omit [MeasurableSpace Ω] in
set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem mix_diff {A : Set ℂ} (D : Formula A) (Y : ℂ → Ω → ℝ) (X : Ω → ℝ) :
    mixRow D Y - X = mixRow D (fun p => Y p - X) := by
  simp only [mixRow,smul_sub,sum_sub_distrib,←sum_smul,D.unit,one_smul]

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem mix_var (hf : Series R t K U) (c : Bool) {m : ℕ} (hm : n ≤ m)
    {A : Set ℂ} (M : Formula A) (q : ℂ) (hd : ∀ p ∈ A, dist p q ≤ R*D)
    (hn : stepSize n ≤ D) :
    Var[mixRow M (block g h hb T U c m) - block g h hb T U c n q;Rich.Law T] ≤
      16 * (factorCost K * D) := by
  rw [mix_diff]
  exact mix_bound M (fun p _ => ((block_combo g h hb T U c m p).sub
    (block_combo g h hb T U c n q)).lp (atom_process T.process))
      (fun p h => block_var g _ hb T hf c hm p q (hd p h) hn)

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchRows

section PartPatchCost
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

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def mult (R : ℝ) := 1 + 6/R
set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def coeff (R K : ℝ) := 16 * factorCost K * mult R

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem mult_ge (hp : 0 < R) : 1 ≤ mult R := by
  unfold mult;exact le_add_of_nonneg_right (by positivity)
set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem coeff_nn (hp : 0 < R) (K : ℝ) : 0 ≤ coeff R K :=
  mul_nonneg (mul_nonneg (by norm_num) (factorCost_nn _)) (zero_le_one.trans (mult_ge hp))
set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem eps_ge (hp : 0 < R) (n : ℕ) : stepSize n ≤ mult R * stepSize n :=
  le_mul_of_one_le_left (step_strict n).le (mult_ge hp)
set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem eps_size (hp : 0 < R) (n : ℕ) : 6*stepSize n ≤ R*(mult R*stepSize n) := by
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (step_strict n).le
  rw [mult,mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
  linarith

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem short_var (hf : Series R t K U) (c : Bool) {m : ℕ} (hm : n ≤ m)
    (p q : ℂ) (hd : dist p q ≤ 6*stepSize n) :
    Var[block g h hb T U c m p - block g h hb T U c n q;Rich.Law T] ≤
      coeff R K * stepSize n :=
  (block_var g h hb T hf c hm p q (hd.trans (eps_size hf.pos n)) (eps_ge hf.pos n)).trans_eq
    (by unfold coeff;ring)

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def costs [Fintype I] {Y : I → Rich.Space N → ℝ} {C H : ℝ}
    (hC : 1 ≤ C) (hH : 1 ≤ H) (hD : 0 ≤ D)
    (hsize : (Fintype.card I : ℝ) ≤ C * H^n)
    (he : ∀ i, Combo (Rich.raw g h T) (Y i))
    (hv : ∀ i, Var[Y i;Rich.Law T] ≤ D*stepSize n) :
    Envelope.Bound (Rich.Law T) Y (Envelope.ceiling (D+1) C H shrinkRatio n) := by
  have hg := atom_process T.process
  have hp := Combo.gaussian hg he
  exact Envelope.maximum (by positivity) hC hH shrink_pos hsize
    (fun q => hp.hasGaussianLaw_eval q)
    (fun q => (he q).centered hg (fun _ => pick_centered T.process _ _))
    (fun q => (hv q).trans (maximum_cost hD n))

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
theorem summable_ceiling (L C H : ℝ) :
    Summable (Envelope.ceiling L C H shrinkRatio) := by
  have he := (summable_geometric_of_lt_one shrink_pos.le shrink_lt).mul_left
    (L * (Real.log C + 2 * Real.exp (1/2)))
  have ht := (summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖shrinkRatio‖ < 1 by rw [Real.norm_eq_abs,abs_of_pos shrink_pos];exact shrink_lt)).mul_left
    (L * Real.log H)
  exact (he.add ht).congr fun n => by unfold Envelope.ceiling Envelope.level; ring

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def mixed (U : ℕ → ℂ → ℂ → ℝ) (c : Bool)
    (loc : I → Domain 4) (D : Rows (cell n (positions loc))) (m : ℕ) (i : I) :=
  mixRow (D i) (block g h hb T U c m) - block g h hb T U c n (snap n (loc i)).val

set_option maxHeartbeats 960000 in
set_option synthInstance.maxSize 1024 in
def grid_cost [Fintype I] {C H : ℝ} (hC : 1 ≤ C) (hH : 1 ≤ H)
    (hsize : (Fintype.card I : ℝ) ≤ C * H^n)
    (hf : Series R t K U) (c : Bool) (loc : I → Domain 4)
    (D : Rows (cell n (positions loc))) {m : ℕ} (hm : n ≤ m) :
    Envelope.Bound (Rich.Law T) (mixed g h hb T U c loc D m)
      (Envelope.ceiling (coeff R K+1) C H shrinkRatio n) := by
  apply costs g h T hC hH (coeff_nn hf.pos K) hsize
  · intro i
    exact (mix_combo (D i) fun p _ => block_combo g h hb T _ _ _ p).sub
      (block_combo g h hb T _ _ _ _)
  · intro i
    have hd (p : ℂ) (hp : p ∈ cell n (positions loc) i) :
        dist p (snap n (loc i)).val ≤ R*(mult R * stepSize n) := by
      change dist p (loc i).val ≤ stepSize n at hp
      refine (dist_triangle p (loc i).val _).trans (le_trans ?_ (eps_size hf.pos n))
      linarith only [hp,snap_dist n (loc i),step_strict n]
    exact (mix_var g h hb T hf c hm (D i) _ hd (eps_ge hf.pos n)).trans_eq
      (by unfold coeff;ring)

end Patch
end Averaging
end Center
end PeresOne.Lattice
end
end PartPatchCost
end ArchiveCorrectionRows

section ArchiveNetLimit
section PartPatchBill
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror.Envelope
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : ℕ → Ω → ℝ} {a : ℕ → ℝ}

set_option maxHeartbeats 650000 in
structure Account (μ : Measure Ω) (H : ℕ → Ω → ℝ) : Prop where
  pos : ∀ n z, 0 ≤ H n z
  int : ∀ n, Integrable (H n) μ
  finite : Summable (fun n => ∫ z, H n z ∂μ)

set_option maxHeartbeats 650000 in
theorem Account.of_bound (hi : ∀ n, Integrable (H n) μ) (hp : ∀ n z, 0 ≤ H n z)
    (he : ∀ n, (∫ z, H n z ∂μ) ≤ a n) (ha : Summable a) : Account μ H :=
  ⟨hp,hi,Summable.of_nonneg_of_le (fun n => integral_nonneg (hp n)) he ha⟩

set_option maxHeartbeats 650000 in
theorem Account.shift (h : Account μ H) (n : ℕ) :
    Account μ (fun k => H (k+n)) :=
  ⟨fun _ => h.pos _,fun _ => h.int _,(summable_nat_add_iff n).mpr h.finite⟩

set_option maxHeartbeats 650000 in
theorem Account.total (h : Account μ H) :
    (∀ᵐ z ∂μ, Summable (fun n => H n z)) ∧ Integrable (fun z => ∑' n, H n z) μ := by
  let F (n : ℕ) (z : Ω) := ENNReal.ofReal (H n z)
  have hm (n : ℕ) : AEMeasurable (F n) μ := (h.int n).aemeasurable.ennreal_ofReal
  have he (n : ℕ) : ∫⁻ z, F n z ∂μ = ENNReal.ofReal (∫ z, H n z ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (h.int n) (Eventually.of_forall (h.pos n))).symm
  have hi : ∫⁻ z, ∑' n, F n z ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hm]
    simp_rw [he]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (h.pos n)) h.finite]
    exact ENNReal.ofReal_ne_top
  have hs : ∀ᵐ z ∂μ, Summable (fun n => H n z) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hi] with z hz
    simpa only [F,ENNReal.toReal_ofReal (h.pos _ _)] using ENNReal.summable_toReal hz.ne
  refine ⟨hs,(integrable_toReal_of_lintegral_ne_top (AEMeasurable.tsum hm) hi).congr ?_⟩
  filter_upwards [hs] with z hz
  change (∑' n, ENNReal.ofReal (H n z)).toReal = _
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n => h.pos n z) hz,
    ENNReal.toReal_ofReal (tsum_nonneg fun n => h.pos n z)]

set_option maxHeartbeats 650000 in
def tail (H : ℕ → Ω → ℝ) (n : ℕ) (z : Ω) := ∑' k, H (k+n) z

set_option maxHeartbeats 650000 in
theorem Account.tail_pos (h : Account μ H) (n : ℕ) (z : Ω) : 0 ≤ tail H n z :=
  tsum_nonneg fun _ => h.pos _ _

set_option maxHeartbeats 650000 in
theorem Account.tail_int (h : Account μ H) (n : ℕ) : Integrable (tail H n) μ :=
  (h.shift n).total.2

set_option maxHeartbeats 650000 in
theorem Account.tail_zero (h : Account μ H) :
    Tendsto (fun n => ∫ z, tail H n z ∂μ) atTop (𝓝 0) := by
  refine (tendsto_sum_nat_add (fun n => ∫ z, H n z ∂μ)).congr (fun n => ?_)
  have ha := h.shift n
  apply integral_tsum_of_summable_integral_norm ha.int
  simpa only [Real.norm_eq_abs,abs_of_nonneg (h.pos _ _)] using ha.finite

end PeresOne.Lattice.Mirror.Envelope
end
end PartPatchBill

section PartPatchPoint
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror.Envelope
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : ℕ → Ω → ℝ} {a : ℕ → ℝ}

open Window
variable {X : ℕ → Domain 4 → Ω → ℝ} {S : Set Ω} {z : Ω}

set_option maxHeartbeats 650000 in
def Nearby (X : ℕ → Domain 4 → Ω → ℝ) (H : ℕ → Ω → ℝ) (z : Ω) : Prop :=
  ∀ n p q, dist p q ≤ stepSize n → dist (X (n+1) p z) (X n q z) ≤ H n z

set_option maxHeartbeats 650000 in
def point (X : ℕ → Domain 4 → Ω → ℝ) (z : Ω) (p : Domain 4) :=
  limUnder atTop (fun n => X n p z)

omit [MeasurableSpace Ω]

set_option maxHeartbeats 650000 in
theorem Nearby.at_point (h : Nearby X H z) (n : ℕ) (p : Domain 4) :
    dist (X n p z) (X (n+1) p z) ≤ H n z := by
  rw [dist_comm]
  exact h n p p (by rw [dist_self];exact (step_pos n).le)

set_option maxHeartbeats 650000 in
theorem Nearby.limit (h : Nearby X H z) (hs : Summable (fun n => H n z))
    (p : Domain 4) : Tendsto (fun n => X n p z) atTop (𝓝 (point X z p)) := by
  have hc : CauchySeq (fun n => X n p z) :=
    cauchySeq_of_summable_dist (Summable.of_nonneg_of_le
      (fun _ => dist_nonneg) (fun n => h.at_point n p) hs)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  rw [point,hv.limUnder_eq]
  exact hv

set_option maxHeartbeats 650000 in
theorem Nearby.error (h : Nearby X H z) (hs : Summable (fun n => H n z))
    (n : ℕ) (p : Domain 4) : dist (X n p z) (point X z p) ≤ tail H n z := by
  have he := dist_le_tsum_of_dist_le_of_tendsto _ (fun n => h.at_point n p) hs
    (h.limit hs p) n
  simpa only [tail,add_comm n] using he

set_option maxHeartbeats 650000 in
theorem Nearby.cont (h : Nearby X H z) (hs : Summable (fun n => H n z)) :
    Continuous (point X z) := by
  rw [Metric.continuous_iff]
  intro q ε hε
  have ht : Tendsto (fun n => tail H n z) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun n => H n z)
  have he : Tendsto (fun n => tail H (n+1) z + H n z + tail H n z) atTop (𝓝 0) := by
    simpa only [zero_add,Function.comp_def] using
      (((ht.comp (tendsto_add_atTop_nat 1)).add hs.tendsto_atTop_zero).add ht)
  obtain ⟨n,hn⟩ := (he.eventually_lt_const hε).exists
  refine ⟨stepSize n,step_pos n,fun p hp => ?_⟩
  apply lt_of_le_of_lt (dist_triangle4 _ (X (n+1) p z) (X n q z) _) _
  rw [dist_comm _ (X (n+1) p z)]
  exact (add_le_add (add_le_add (h.error hs _ p) (h n p q hp.le))
    (h.error hs _ q)).trans_lt hn

end PeresOne.Lattice.Mirror.Envelope
end
end PartPatchPoint

section PartPatchVersion
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
namespace PeresOne.Lattice.Mirror.Envelope
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : ℕ → Ω → ℝ} {a : ℕ → ℝ}

open Window
variable {X : ℕ → Domain 4 → Ω → ℝ} {S : Set Ω} {z : Ω} {D : Set ℂ}

set_option maxHeartbeats 650000 in
structure Version (μ : Measure Ω) (D : Set ℂ) (X : ℕ → Domain 4 → Ω → ℝ) where
  value : Ω → Domain 4 → ℝ
  cont : ∀ z, Continuous (value z)
  meas : ∀ p, Measurable (fun z => value z p)
  zero : ∀ z p, p.val ∉ D → value z p = 0
  limit : ∀ᵐ z ∂μ, ∀ p, Tendsto (fun n => X n p z) atTop (𝓝 (value z p))
  cost : ℕ → Ω → ℝ
  pos : ∀ n z, 0 ≤ cost n z
  int : ∀ n, Integrable (cost n) μ
  bill : Tendsto (fun n => ∫ z, cost n z ∂μ) atTop (𝓝 0)
  error : ∀ᵐ z ∂μ, ∀ n p, |X n p z - value z p| ≤ cost n z

set_option maxHeartbeats 650000 in
theorem Version.joint (v : Version μ D X) :
    Measurable (fun z : Domain 4 × Ω => v.value z.2 z.1) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun p z => v.value z p) v.cont v.meas

set_option maxHeartbeats 650000 in
theorem Version.cap (v : Version μ D X) (h₀ : ∀ p z, X 0 p z = 0) :
    ∀ᵐ z ∂μ, ∀ p, |v.value z p| ≤ v.cost 0 z := by
  filter_upwards [v.error] with z hz
  exact fun p => by simpa [h₀] using hz 0 p

set_option maxHeartbeats 650000 in
theorem create (h : Account μ H) (hm : ∀ n p, Measurable (X n p))
    (hne : ∀ z, Nearby X H z)
    (hz : ∀ᵐ z ∂μ, ∀ p : Domain 4, p.val ∉ D → ∀ᶠ n in atTop, X n p z = 0) :
    Nonempty (Version μ D X) := by
  classical
  obtain ⟨E,he,hE,hnull⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (h.total.1.and hz))
  have hs (z) (h : z ∉ E) :
      Summable (fun n => H n z) ∧ ∀ p : Domain 4, p.val ∉ D → ∀ᶠ n in atTop, X n p z = 0 :=
    by_contra fun hn => h (he hn)
  have hg : ∀ᵐ z ∂μ, z ∉ E := by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hnull
  let f (z : Ω) : Domain 4 → ℝ := if z ∈ E then fun _ => 0 else point X z
  refine ⟨f,?_,?_,?_,?_,tail H,h.tail_pos,h.tail_int,h.tail_zero,?_⟩
  · intro z
    by_cases h : z ∈ E
    · simp only [f,ite_eq_left h]; exact continuous_const
    · simp only [f,ite_eq_right h]; exact (hne z).cont (hs z h).1
  · intro p
    have hu (n : ℕ) : Measurable (fun z => if z ∈ E then (0:ℝ) else X n p z) :=
      Measurable.ite hE measurable_const (hm _ _)
    apply measurable_of_tendsto_metrizable hu
    apply tendsto_pi_nhds.mpr
    intro z
    by_cases h : z ∈ E
    · simp [f,h]
    · simpa only [f,ite_eq_right h] using (hne z).limit (hs z h).1 p
  · intro z p hD
    by_cases h : z ∈ E
    · simp [f,h]
    simp only [f,ite_eq_right h]
    exact tendsto_nhds_unique ((hne z).limit (hs z h).1 p)
      (tendsto_const_nhds.congr' (((hs z h).2 p hD).mono fun _ e => e.symm))
  · filter_upwards [hg] with z h
    simp only [f,ite_eq_right h]
    exact (hne z).limit (hs z h).1
  · filter_upwards [hg] with z h
    intro n p
    simp only [f,ite_eq_right h,←Real.dist_eq]
    exact (hne z).error (hs z h).1 n p

end PeresOne.Lattice.Mirror.Envelope
end
end PartPatchVersion
end ArchiveNetLimit
