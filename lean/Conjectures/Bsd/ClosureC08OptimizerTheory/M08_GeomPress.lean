import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC03ext5e
import Conjectures.Bsd.ClosureC08OptimizerTheory.M01_Foundation
import Conjectures.Bsd.ClosureC08OptimizerTheory.M03_SlopePure
import Conjectures.Bsd.ClosureC08OptimizerTheory.M06_SlopeTopo
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07a_PressureCore
import Conjectures.Bsd.ClosureC08OptimizerTheory.M07b_PressureSliced

/-!
Auto-ported bundle `M08_GeomPress` for `ClosureC08OptimizerTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C05.Energy.Indic --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L : Type*} [RankLat L] (U V : L)

lemma indic_inf : indic (U ⊓ V) = indic U ⊓ indic V := ind_inf ..

lemma indic_sup : indic (U ⊔ V) = indic U ⊔ indic V := ind_sup ..

lemma indic_bot : indic (⊥ : L) = 0 := ind_bot

lemma indic_top : indic (⊤ : L) = anchor 1 := ind_top

lemma indic_inj : indic U = indic V ↔ U = V := ind_inj

lemma indic_mono : Monotone (indic (L := L)) := ind_mono

lemma indic_le_iff : indic U ≤ indic V ↔ U ≤ V := by
  rw [← inf_eq_left, ← indic_inf, indic_inj, inf_eq_left]

lemma indic_nonneg : 0 ≤ indic U := ind_nonneg _

lemma indic_le_one : indic U ≤ anchor 1 := ind_le_one _

lemma len_indic : len (indic U) = len U := len_ind _

lemma size_sq_indic : size (indic U) ^ 2 = len U := size_sq_ind _

lemma size_indic : size (indic U) = √(len U) := by
  rw [← size_sq_indic, Real.sqrt_sq (size_nonneg _)]

lemma size_indic_le : size (indic U) ≤ √(total L) := by
  rw [size_indic]
  exact Real.sqrt_le_sqrt (len_le_total _)

lemma dist_sq_indic : dist (indic U) (indic V) ^ 2 = dist U V := dist_sq_ind ..

lemma pair_indic : pair (indic U) (indic V) = len (U ⊓ V) := pair_ind ..

lemma gap_indic : gap (indic U) (indic V) = gap U V := gap_ind ..

lemma isInd_indic : IsInd (indic U) := isInd_ind _

lemma continuous_indic : Continuous (indic (L := L)) := continuous_ind

lemma cut_indic (t : ℝ) :
    (cut (indic U) t : L) = if t ≤ 0 then ⊤ else if t ≤ 1 then U else ⊥ :=
  cut_ind ..

lemma cut_indic_of_mem {t : ℝ} (h : 0 < t) (h' : t ≤ 1) :
    (cut (indic U) t : L) = U :=
  cut_ind_of_mem _ h h'

end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C03.Slope.Tilt --- -/
namespace Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Sheet Conjectures.Bsd.SeedC03.ShaFiniteness Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology DistRank

variable {C : Sheet} [C.Length] [C.Complete] {U : C.Cut} {ι κ : Type*}
  [Fintype ι] [Fintype κ]

variable (D : Deg C.Cut ℝ) (x y : ι → U.Flag)

@[simp] lemma tilt_zero : D.tilt (fun _ : ι => (0 : U.Flag)) = D :=
  _deg_ext (fun _ => Iff.rfl) (by simp [deg_tilt])

lemma tilt_equiv (e : κ ≃ ι) : D.tilt (fun j => x (e j)) = D.tilt x :=
  _deg_ext (fun _ => Iff.rfl) fun X => by
    simp only [deg_tilt]
    exact congrArg _ (e.sum_comp (fun i => pair (x i) (indic (U.bound X))))

lemma tilt_sum (z : κ → U.Flag) :
    D.tilt (Sum.elim x z) = (D.tilt x).tilt z :=
  _deg_ext (fun _ => Iff.rfl) (by simp [deg_tilt, Fintype.sum_sum_type, add_assoc])

lemma deg_tilt_of_le {X : C.Cut} (h : X ≤ U) :
    (D.tilt x).deg X = D.deg X + ∑ i, pair (x i) (indic ⟨X,h⟩) := by
  have e : U.bound X = ⟨X,h⟩ := Subtype.ext (inf_eq_left.mpr h)
  simp only [deg_tilt, e]

lemma deg_tilt_host :
    (D.tilt x).deg U = D.deg U + ∑ i, len (x i) := by
  rw [deg_tilt_of_le _ _ le_rfl]
  change _ + ∑ i, pair (x i) (indic ⊤) = _
  simp [indic_top]

lemma dist_deg_tilt (X : C.Cut) :
    dist ((D.tilt x).deg X) ((D.tilt y).deg X) ≤
      (∑ i, dist (x i) (y i)) * √(len U) := by
  rw [Real.dist_eq, deg_tilt, deg_tilt, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs ..).trans <| Finset.sum_le_sum fun i _ =>
    (abs_pair_sub_left ..).trans <| mul_le_mul_of_nonneg_left (size_indic_le _) dist_nonneg

private lemma continuous_pair_apply {L : Type*} [TopologicalSpace L]
    {f g : L → U.Flag} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun u => pair (f u) (g u)) := by
  refine continuous_iff_continuousAt.mpr fun u => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have N_pos : (0 : ℝ) < size (f u) + 2 := by linarith [size_nonneg (f u)]
  have M_pos : (0 : ℝ) < size (g u) + 1 := by linarith [size_nonneg (g u)]
  have δ1 : ∀ᶠ v in 𝓝 u, dist (f v) (f u) < min 1 (ε / (2 * (size (g u) + 1))) :=
    (Metric.tendsto_nhds.mp (hf.tendsto u)) _ (lt_min one_pos (by positivity))
  have δ2 : ∀ᶠ v in 𝓝 u, dist (g v) (g u) < ε / (2 * (size (f u) + 2)) :=
    (Metric.tendsto_nhds.mp (hg.tendsto u)) _ (by positivity)
  filter_upwards [δ1, δ2] with v h1 h2
  have hsf : size (f v) ≤ size (f u) + 1 := by
    have : |size (f v) - size (f u)| ≤ dist (f v) (f u) := abs_dist_sub_le (f v) (f u) 0
    linarith [(lt_of_lt_of_le h1 (min_le_left ..)).le, (le_abs_self _).trans this]
  rw [Real.dist_eq]
  have e1 : |pair (f v) (g v) - pair (f v) (g u)| ≤ dist (g v) (g u) * size (f v) := by
    rw [pair_comm (f v) (g v), pair_comm (f v) (g u)]
    exact abs_pair_sub_left ..
  have e2 : |pair (f v) (g u) - pair (f u) (g u)| ≤ dist (f v) (f u) * size (g u) :=
    abs_pair_sub_left ..
  have t1 : |pair (f v) (g v) - pair (f v) (g u)| < ε / 2 := by
    have : dist (g v) (g u) * (size (f u) + 2) < ε / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * (size (f u) + 2))).mp h2; linarith
    nlinarith [size_nonneg (f v), dist_nonneg (x := g v) (y := g u)]
  have t2 : |pair (f v) (g u) - pair (f u) (g u)| < ε / 2 := by
    have h1' : dist (f v) (f u) < ε / (2 * (size (g u) + 1)) := lt_of_lt_of_le h1 (min_le_right ..)
    have := (lt_div_iff₀ (by positivity : 0 < 2 * (size (g u) + 1))).mp h1'
    nlinarith [size_nonneg (g u), dist_nonneg (x := f v) (y := f u)]
  linarith [abs_sub_le (pair (f v) (g v)) (pair (f v) (g u)) (pair (f u) (g u))]

lemma continuous_deg_tilt (X : C.Cut) :
    Continuous (fun x : ι → U.Flag => (D.tilt x).deg X) := by
  simp only [deg_tilt]
  exact continuous_const.add <| continuous_finsetSum _ fun i _ =>
    continuous_pair_apply (continuous_apply i) continuous_const

variable {D x y}

lemma Same.tilt {D' : Deg C.Cut ℝ} (h : D.Same D') (x : ι → U.Flag) :
    (D.tilt x).Same (D'.tilt x) := h.plus _

lemma Law.tilt (h : D.Law) (le : ∀ ⦃X⦄, D.Reg X → X ≤ U) (x : ι → U.Flag) :
    (D.tilt x).Law where
  bot := h.bot
  deg_bot := by
    rw [deg_tilt_of_le _ _ bot_le, h.deg_bot]
    change _ + ∑ i, pair (x i) (indic ⊥) = _
    simp [indic_bot]
  inf := h.inf
  sup := h.sup
  supermod {X Y} hx hy := by
    let p : Set.Iic U := ⟨X, le hx⟩
    let q : Set.Iic U := ⟨Y, le hy⟩
    rw [deg_tilt_of_le _ _ p.property, deg_tilt_of_le _ _ q.property,
      deg_tilt_of_le _ _ (le (h.inf hx hy)), deg_tilt_of_le _ _ (le (h.sup hx hy)), add_add_add_comm]
    conv_rhs => rw [add_add_add_comm]
    simp only [← Finset.sum_add_distrib]
    refine add_le_add (h.supermod hx hy) (Finset.sum_le_sum fun i _ => ?_)
    change pair (x i) (indic p) + pair (x i) (indic q) ≤
      pair (x i) (indic (p ⊓ q)) + pair (x i) (indic (p ⊔ q))
    simp only [indic_inf, indic_sup, pair_comm (x i)]
    exact pair_supermod ..

lemma Good.tilt (h : D.Good) (le : ∀ ⦃X⦄, D.Reg X → X ≤ U) (x : ι → U.Flag) :
    (D.tilt x).Good where
  toLaw := h.toLaw.tilt le x
  host := h.host
  closed := by
    have hcont : Continuous U.bound := by unfold Cut.bound; fun_prop
    exact h.usc.plus <| continuous_finsetSum _ fun i _ =>
      continuous_pair_apply continuous_const (continuous_indic.comp hcont)
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    refine ⟨c + (∑ i, dist (x i) 0) * √(len U), fun X hx => ?_⟩
    have H := D.dist_deg_tilt x (fun _ => 0) X
    rw [tilt_zero, Real.dist_eq] at H
    exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans H)).trans
      (add_le_add_left (hc hx) _)

namespace FullOn
variable (h : D.FullOn U)
include h

lemma tilt (x : ι → U.Flag) : (D.tilt x).FullOn U :=
  ⟨h.toGood.tilt (fun _ => h.le) x, h.top, h.le⟩

private lemma H_tilt_le (x y : ι → U.Flag) (t : ℝ) :
    (D.tilt x).H t - (D.tilt y).H t ≤ (∑ i, dist (x i) (y i)) * √(len U) := by
  rw [sub_le_iff_le_add, (h.tilt x).H_le_iff]
  intro X hx
  refine le_trans ?_ (add_le_add_right ((h.tilt y).score_le_H t hx) _)
  rw [← sub_le_iff_le_add, score, score, sub_sub_sub_cancel_right]
  exact (le_abs_self _).trans (by rw [← Real.dist_eq]; exact D.dist_deg_tilt x y X)

lemma dist_H_tilt (x y : ι → U.Flag) (t : ℝ) :
    dist ((D.tilt x).H t) ((D.tilt y).H t) ≤
      (∑ i, dist (x i) (y i)) * √(len U) := by
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨H_tilt_le h x y t, by simpa only [dist_comm] using H_tilt_le h y x t⟩

lemma continuous_H_tilt (t : ℝ) :
    Continuous (fun x : ι → U.Flag => (D.tilt x).H t) := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun y => h.dist_H_tilt y x t) ?_)
  have hc : Continuous (fun y : ι → U.Flag =>
      (∑ i, dist (y i) (x i)) * √(len U)) := by fun_prop
  simpa using hc.tendsto x

lemma continuous_slope_tilt :
    Continuous (fun x : ι → U.Flag => (D.tilt x).slope) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply SLaw.tendsto_of_call
  · simp only [(h.tilt _).mass]
    exact tendsto_const_nhds
  · simp only [(h.tilt _).moment]
    exact (D.continuous_deg_tilt U).tendsto x
  · intro t
    simp only [(h.tilt _).call]
    exact (h.continuous_H_tilt t).tendsto x

end FullOn
end Conjectures.Bsd.SeedC03.Deg

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C05.Geom.Push --- -/
namespace Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

open scoped unitInterval ENNReal
variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]
variable {f : L → M} {c d : ℝ}

namespace Push
variable (p : Push c f)
include p

lemma cut_pushF (x : F L) (t : ℝ) : cut (pushF f x) t = f (cut x t) :=
  p.cut_push (X := F L) (Y := F M) x t

lemma pushF_mono : Monotone (pushF f) :=
  p.push_mono (X := F L) (Y := F M)

lemma pushF_zero : pushF f 0 = 0 :=
  p.push_zero (X := F L) (Y := F M)

lemma pushF_shift (x : F L) (s : ℝ) : pushF f (shift x s) = shift (pushF f x) s :=
  p.push_shift (X := F L) (Y := F M) x s

lemma pushF_anchor (s : ℝ) : pushF f (anchor s) = anchor s :=
  p.push_anchor (X := F L) (Y := F M) s

lemma pushF_indic (U : L) : pushF f (indic U) = indic (f U) :=
  p.push_ind (X := F L) (Y := F M) U

lemma pushF_dil (s : ℝ) (x : F L) : pushF f (dil s x) = dil s (pushF f x) :=
  p.push_dil (X := F L) (Y := F M) s x

lemma pushF_clip (x : F L) (a b : ℝ) : pushF f (clip x a b) = clip (pushF f x) a b :=
  p.push_clip (X := F L) (Y := F M) x a b

lemma gap_pushF_le (x y : F L) : gap (pushF f x) (pushF f y) ≤ c * gap x y :=
  p.gap_push_le (X := F L) (Y := F M) x y

lemma d1_pushF_le (x y : F L) : d1 (pushF f x) (pushF f y) ≤ c * d1 x y :=
  p.d1_push_le (X := F L) (Y := F M) x y

lemma call_pushF_le (x y : F L) (s : ℝ) :
    call (pushF f x) (pushF f y) s ≤ c * call x y s :=
  p.call_push_le (X := F L) (Y := F M) x y s

lemma dist_pushF_sq_le (x y : F L) : dist (pushF f x) (pushF f y) ^ 2 ≤ c * dist x y ^ 2 :=
  p.dist_push_sq_le (X := F L) (Y := F M) x y

lemma size_pushF_sq_le (x : F L) : size (pushF f x) ^ 2 ≤ c * size x ^ 2 :=
  p.size_push_sq_le (X := F L) (Y := F M) x

lemma lipschitz_pushF : LipschitzWith (Real.sqrt c).toNNReal (pushF f) :=
  p.lipschitz_push (X := F L) (Y := F M)

lemma continuous_pushF : Continuous (pushF f) :=
  p.continuous_push (X := F L) (Y := F M)

lemma pushF_comp {g : M → N} (q : Push d g) (x : F L) :
    pushF (g ∘ f) x = pushF g (pushF f x) :=
  p.push_comp (X := F L) (Y := F M) (Z := F N) q x

lemma pushF_chord {x y : F L}
    (h : dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2) (t : I) :
    pushF f (chord x y t) = chord (pushF f x) (pushF f y) t :=
  p.push_chord (X := F L) (Y := F M) h t

lemma pushF_cadd {x y : F L}
    (h : dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2) :
    pushF f (cadd x y) = cadd (pushF f x) (pushF f y) :=
  p.push_cadd (X := F L) (Y := F M) h

end Push

namespace Grade
variable (p : Grade c f)
include p

lemma marginal_pushF (x : F L) :
    displ 0 (pushF f x) = ENNReal.ofReal c • displ 0 x :=
  p.marginal_push (X := F L) (Y := F M) x

lemma len_pushF (x : F L) : len (pushF f x) = c * len x :=
  p.len_push (X := F L) (Y := F M) x

lemma size_pushF_sq (x : F L) : size (pushF f x) ^ 2 = c * size x ^ 2 :=
  p.size_push_sq (X := F L) (Y := F M) x

lemma le_pair_pushF (x y : F L) :
    c * pair x y ≤ pair (pushF f x) (pushF f y) :=
  p.le_pair_push (X := F L) (Y := F M) x y

lemma displ_pushF_of_dist {x y : F L}
    (h : dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2) :
    displ (pushF f x) (pushF f y) = ENNReal.ofReal c • displ x y :=
  p.displ_push_of_dist (X := F L) (Y := F M) h

end Grade

namespace Embed
variable (p : Embed c f)
include p

lemma gap_pushF (x y : F L) :
    gap (pushF f x) (pushF f y) = c * gap x y :=
  p.gap_push (X := F L) (Y := F M) x y

lemma call_pushF (x y : F L) (s : ℝ) :
    call (pushF f x) (pushF f y) s = c * call x y s :=
  p.call_push (X := F L) (Y := F M) x y s

lemma displ_pushF (x y : F L) :
    displ (pushF f x) (pushF f y) = ENNReal.ofReal c • displ x y :=
  p.displ_push (X := F L) (Y := F M) x y

lemma dist_pushF_sq (x y : F L) :
    dist (pushF f x) (pushF f y) ^ 2 = c * dist x y ^ 2 :=
  p.dist_push_sq (X := F L) (Y := F M) x y

lemma pair_pushF (x y : F L) :
    pair (pushF f x) (pushF f y) = c * pair x y :=
  p.pair_push (X := F L) (Y := F M) x y

lemma pushF_chord (x y : F L) (t : I) :
    pushF f (chord x y t) = chord (pushF f x) (pushF f y) t :=
  p.push_chord (X := F L) (Y := F M) x y t

lemma pushF_cadd (x y : F L) :
    pushF f (cadd x y) = cadd (pushF f x) (pushF f y) :=
  p.push_cadd (X := F L) (Y := F M) x y

lemma pushF_inf (x y : F L) :
    pushF f (x ⊓ y) = pushF f x ⊓ pushF f y :=
  p.push_inf (X := F L) (Y := F M) x y

lemma pushF_sup (x y : F L) :
    pushF f (x ⊔ y) = pushF f x ⊔ pushF f y :=
  p.push_sup (X := F L) (Y := F M) x y

end Embed

namespace RIso
variable (e : RIso L M)

lemma isometry_pushF : Isometry (pushF e) :=
  e.isometry_push (X := F L) (Y := F M)

lemma symm_pushF_pushF (x : F L) : pushF e.symm (pushF e x) = x :=
  e.symm_push_push (X := F L) (Y := F M) x

lemma pushF_symm_pushF (y : F M) : pushF e (pushF e.symm y) = y :=
  e.push_symm_push (X := F L) (Y := F M) y

end RIso

lemma pushF_id (x : F L) : pushF id x = x := push_id x

lemma Push.pushF_congr {g : L → M} (p : Push c f) (q : Push d g) {x y : F L}
    (h : ∀ t, f (cut x t) = g (cut y t)) : pushF f x = pushF g y :=
  cut_ext fun t => by rw [p.cut_pushF, q.cut_pushF, h]

lemma Simple.pushF {x : F L} (hx : Simple x) (p : Push c f) : Simple (pushF f x) :=
  hx.push p

lemma Levels.Supports.pushF {g : Levels} {x : F L}
    (hx : g.Supports x) (p : Push c f) : g.Supports (pushF f x) :=
  hx.push p

lemma Push.pushF_round (p : Push c f) (g : Levels) (x : F L) :
    pushF f (g.round x) = g.round (pushF f x) :=
  p.push_round (Y := F M) g x

variable {X : Type*} [Flags X]

 
def canonical (x : X) : F (Obj X) := push (X := X) id x

theorem cut_canonical (x : X) (t : ℝ) : cut (canonical x) t = cut x t :=
  Push.id.cut_push (X := X) (Y := F (Obj X)) x t

def canonicalEquiv (X : Type*) [Flags X] : X ≃o F (Obj X) where
  toFun := canonical
  invFun := push id
  left_inv := fun x => cut_ext fun t =>
    (Push.id.cut_push (X := F (Obj X)) (Y := X) (canonical x) t).trans (cut_canonical x t)
  right_inv := fun y => cut_ext fun t =>
    (cut_canonical (push (X := F (Obj X)) id y : X) t).trans
      (Push.id.cut_push (X := F (Obj X)) (Y := X) y t)
  map_rel_iff' := fun {x y} => by
    change canonical x ≤ canonical y ↔ _
    rw [le_iff_cut, le_iff_cut]
    simp only [cut_canonical]

theorem canonical_surjective : Function.Surjective (canonical (X := X)) :=
  (canonicalEquiv X).surjective

theorem canonical_injective : Function.Injective (canonical (X := X)) :=
  (canonicalEquiv X).injective

theorem isometry_canonical : Isometry (canonical (X := X)) :=
  RIso.isometry_push (X := X) (Y := F (Obj X)) (RIso.refl _)

theorem canonical_le_canonical {x y : X} : canonical x ≤ canonical y ↔ x ≤ y :=
  (canonicalEquiv X).le_iff_le

theorem canonical_zero :
    canonical (0 : X) = 0 :=
  Push.id.push_zero (X := X) (Y := F (Obj X))

theorem canonical_anchor (s : ℝ) :
    canonical (anchor s : X) = anchor s :=
  Push.id.push_anchor (X := X) (Y := F (Obj X)) s

theorem canonical_shift (x : X) (s : ℝ) :
    canonical (shift x s) = shift (canonical x) s :=
  Push.id.push_shift (X := X) (Y := F (Obj X)) x s

theorem canonical_clip (x : X) (a b : ℝ) :
    canonical (clip x a b) = clip (canonical x) a b :=
  Push.id.push_clip (X := X) (Y := F (Obj X)) x a b

theorem canonical_dil (s : ℝ) (x : X) :
    canonical (dil s x) = dil s (canonical x) :=
  Push.id.push_dil (X := X) (Y := F (Obj X)) s x

theorem canonical_ind (U : Obj X) :
    canonical (ind U : X) = indic U :=
  Push.id.push_ind (X := X) (Y := F (Obj X)) U

theorem canonical_inf (x y : X) :
    canonical (x ⊓ y) = canonical x ⊓ canonical y :=
  Embed.id.push_inf (X := X) (Y := F (Obj X)) x y

theorem canonical_sup (x y : X) :
    canonical (x ⊔ y) = canonical x ⊔ canonical y :=
  Embed.id.push_sup (X := X) (Y := F (Obj X)) x y

theorem canonical_cadd (x y : X) :
    canonical (cadd x y) = cadd (canonical x) (canonical y) :=
  Embed.id.push_cadd (X := X) (Y := F (Obj X)) x y

theorem canonical_chord (x y : X) (t : I) :
    canonical (chord x y t) = chord (canonical x) (canonical y) t :=
  Embed.id.push_chord (X := X) (Y := F (Obj X)) x y t

theorem gap_canonical (x y : X) :
    gap (canonical x) (canonical y) = gap x y :=
  (Embed.id.gap_push (X := X) (Y := F (Obj X)) x y).trans (one_mul _)

theorem pair_canonical (x y : X) :
    pair (canonical x) (canonical y) = pair x y :=
  (Embed.id.pair_push (X := X) (Y := F (Obj X)) x y).trans (one_mul _)

theorem len_canonical (x : X) :
    len (canonical x) = len x :=
  (Embed.id.toGrade.len_push (X := X) (Y := F (Obj X)) x).trans (one_mul _)

theorem displ_canonical (x y : X) :
    displ (canonical x) (canonical y) = displ x y := by
  simpa only [canonical, ENNReal.ofReal_one, one_smul] using
    Embed.id.displ_push (X := X) (Y := F (Obj X)) x y

theorem simple_canonical {x : X} : Simple (canonical x) ↔ Simple x := by
  unfold Simple
  rw [funext (cut_canonical x)]

end Conjectures.Bsd.SeedC03.ShaFiniteness

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C05.Geom.AtCut --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

variable {C : Sheet} [C.Length] [C.Complete] {U : C.Cut} {X : C.Ob}

theorem Cut.rate_flag (U : C.Cut) : rate U.Flag = len U := rate_F (Set.Iic U)

theorem Ob.rate_flag (X : C.Ob) : rate X.Flag = X.rk := X.full.rate_flag

theorem atCut_zero (t : ℝ) : (0 : U.Flag).atCut t = if t ≤ 0 then U else ⊥ := by
  rw [F.atCut, cut_zero]; split <;> rfl

theorem atCut_anchor (a t : ℝ) :
    (anchor a : U.Flag).atCut t = if t ≤ a then U else ⊥ := by
  rw [F.atCut, cut_anchor]; split <;> rfl

theorem atCut_indic (A : Set.Iic U) (t : ℝ) :
    (indic A).atCut t = if t ≤ 0 then U else if t ≤ 1 then (A : C.Cut) else ⊥ := by
  rw [F.atCut, indic, cut_ind]
  split
  · rfl
  · split <;> rfl

theorem atCut_shift (x : U.Flag) (s t : ℝ) :
    (shift x s).atCut t = x.atCut (t - s) :=
  congrArg Subtype.val (cut_shift ..)

theorem atCut_clip (x : U.Flag) (a b t : ℝ) :
    (clip x a b).atCut t = if t ≤ a then U else if t ≤ b then x.atCut t else ⊥ := by
  rw [F.atCut, cut_clip]
  split
  · rfl
  · split <;> rfl

theorem atCut_dil {a : ℝ} (ha : 0 < a) (x : U.Flag) (t : ℝ) :
    (dil a x).atCut t = x.atCut (t / a) :=
  congrArg Subtype.val (cut_dil ha ..)

theorem atCut_inf (x y : U.Flag) (t : ℝ) :
    (x ⊓ y).atCut t = x.atCut t ⊓ y.atCut t :=
  congrArg Subtype.val (cut_inf x y t)

theorem atCut_sup (x y : U.Flag) (t : ℝ) :
    (x ⊔ y).atCut t = x.atCut t ⊔ y.atCut t :=
  congrArg Subtype.val (cut_sup x y t)

theorem Cut.ofCuts_eq {g : ℝ → C.Cut} {x : U.Flag} (h : ∀ t, g t = x.atCut t) :
    U.ofCuts g = x := by
  rw [funext h, ofCuts_atCut]

theorem Ob.ofCuts_eq {g : ℝ → C.Cut} {x : X.Flag} (h : ∀ t, g t = x.atCut t) :
    X.ofCuts g = x := Cut.ofCuts_eq h

theorem simple_iff_atCut {x : U.Flag} :
    Simple x ↔ (Set.range x.atCut).Finite := by
  have h : Set.range x.atCut = Subtype.val '' (Set.range (cut x) : Set (Set.Iic U)) :=
    Set.range_comp _ _
  rw [h, Set.finite_image_iff Subtype.val_injective.injOn]
  rfl

theorem atCut_pushF {M : Type*} [RankLat M] {f : M → Set.Iic U} {c : ℝ}
    (h : Push c f) (x : F M) (t : ℝ) :
    (pushF f x).atCut t = f (cut x t) :=
  congrArg Subtype.val (h.cut_pushF x t)

end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C05.Geom.Via --- -/
namespace Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

variable {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete] {U : C.Cut} {V : D.Cut}

open scoped unitInterval

 
structure Via (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop where
  nonneg : 0 ≤ c
  bot : f ⊥ = ⊥
  top : f U = V
  gap_f {A B} : A ≤ U → B ≤ U → Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap (f A) (f B) ≤ c * Conjectures.Bsd.SeedC03.HeckeWeil.AR.gap A B
  eq (x) : F x = V.ofCuts fun t => f (x.atCut t)

 
structure ViaGrade (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop
    extends Via c f F where
  len_f {A} : A ≤ U → Conjectures.Bsd.SeedC03.HeckeWeil.AR.len (f A) = c * Conjectures.Bsd.SeedC03.HeckeWeil.AR.len A

 
structure ViaEmbed (c : ℝ) (f : C.Cut → D.Cut) (F : U.Flag → V.Flag) : Prop
    extends ViaGrade c f F where
  inf_f {A B} : A ≤ U → B ≤ U → f (A ⊓ B) = f A ⊓ f B

variable {c : ℝ} {f : C.Cut → D.Cut} {F : U.Flag → V.Flag}

namespace Via

variable (h : Via c f F)
include h

theorem mono_f {A B} (ab : A ≤ B) (b : B ≤ U) : f A ≤ f B := by
  have k := h.gap_f (ab.trans b) b
  rw [gap_eq_zero.mpr ab, mul_zero] at k
  exact gap_eq_zero.mp (k.antisymm (gap_nonneg ..))

theorem le {A} (a : A ≤ U) : f A ≤ V :=
  (h.mono_f a le_rfl).trans h.top.le

def cutMap (A : Set.Iic U) : Set.Iic V :=
  ⟨f A, h.le A.2⟩

theorem push : Push c h.cutMap where
  nonneg := h.nonneg
  bot := Subtype.ext h.bot
  top := Subtype.ext h.top
  gap_le A B := h.gap_f A.2 B.2

theorem function_eq : F = pushF h.cutMap :=
  funext fun x => (h.eq x).trans <| Cut.ofCuts_eq fun t => by
    rw [atCut_pushF h.push]; rfl

theorem cut (x : U.Flag) (t : ℝ) : (F x).atCut t = f (x.atCut t) := by
  rw [h.function_eq, atCut_pushF h.push]
  rfl

theorem map_mono : Monotone F := by
  rw [h.function_eq]
  apply h.push.pushF_mono

theorem map_zero : F 0 = 0 := by
  rw [h.function_eq]
  apply h.push.pushF_zero

theorem map_shift (x : U.Flag) (s : ℝ) : F (shift x s) = shift (F x) s := by
  rw [h.function_eq]
  apply h.push.pushF_shift

theorem map_anchor (s : ℝ) : F (anchor s) = anchor s := by
  rw [h.function_eq]
  apply h.push.pushF_anchor

theorem map_dil (s : ℝ) (x : U.Flag) : F (dil s x) = dil s (F x) := by
  rw [h.function_eq]
  apply h.push.pushF_dil

theorem map_clip (x : U.Flag) (a b : ℝ) : F (clip x a b) = clip (F x) a b := by
  rw [h.function_eq]
  apply h.push.pushF_clip

theorem gap_map_le (x y : U.Flag) : gap (F x) (F y) ≤ c * gap x y := by
  rw [h.function_eq]
  apply h.push.gap_pushF_le

theorem d1_map_le (x y : U.Flag) : d1 (F x) (F y) ≤ c * d1 x y := by
  rw [h.function_eq]
  apply h.push.d1_pushF_le

theorem call_map_le (x y : U.Flag) (s : ℝ) :
    call (F x) (F y) s ≤ c * call x y s := by
  rw [h.function_eq]
  apply h.push.call_pushF_le

theorem dist_map_sq_le (x y : U.Flag) : dist (F x) (F y) ^ 2 ≤ c * dist x y ^ 2 := by
  rw [h.function_eq]
  apply h.push.dist_pushF_sq_le

theorem size_map_sq_le (x : U.Flag) : size (F x) ^ 2 ≤ c * size x ^ 2 := by
  rw [h.function_eq]
  apply h.push.size_pushF_sq_le

theorem lipschitz_map : LipschitzWith (Real.sqrt c).toNNReal F := by
  rw [h.function_eq]
  apply h.push.lipschitz_pushF

theorem continuous_map : Continuous F := by
  rw [h.function_eq]
  apply h.push.continuous_pushF

theorem map_chord {x y : U.Flag}
    (e : dist (F x) (F y) ^ 2 = c * dist x y ^ 2) (t : I) :
    F (chord x y t) = chord (F x) (F y) t := by
  rw [h.function_eq] at e ⊢
  apply h.push.pushF_chord e

theorem map_cadd {x y : U.Flag}
    (e : dist (F x) (F y) ^ 2 = c * dist x y ^ 2) :
    F (cadd x y) = cadd (F x) (F y) := by
  rw [h.function_eq] at e ⊢
  apply h.push.pushF_cadd e

theorem simple {x : U.Flag} (hx : Simple x) : Simple (F x) := by
  rw [h.function_eq]; exact hx.pushF h.push

theorem inCap {x : U.Flag} {a b : ℝ} (hx : InCap a b x) : InCap a b (F x) :=
  ⟨(h.map_anchor _).symm.le.trans (h.map_mono hx.1),
    (h.map_mono hx.2).trans (h.map_anchor _).le⟩

theorem map_indic {A : Set.Iic U} {B : Set.Iic V} (he : f A = B) :
    F (indic A) = indic B := by
  rw [h.function_eq, h.push.pushF_indic]
  exact congrArg indic (Subtype.ext he)

end Via

namespace ViaGrade

variable (h : ViaGrade c f F)
include h

theorem grade : Grade c h.cutMap where
  nonneg := h.nonneg
  top := h.push.top
  mono := fun _ B e => h.mono_f e B.2
  len_eq A := h.len_f A.2

theorem marginal_map (x : U.Flag) :
    displ 0 (F x) = ENNReal.ofReal c • displ 0 x := by
  rw [h.function_eq]
  apply h.grade.marginal_pushF

theorem len_map (x : U.Flag) : len (F x) = c * len x := by
  rw [h.function_eq]
  apply h.grade.len_pushF

theorem size_map_sq (x : U.Flag) : size (F x) ^ 2 = c * size x ^ 2 := by
  rw [h.function_eq]
  apply h.grade.size_pushF_sq

theorem le_pair_map (x y : U.Flag) :
    c * pair x y ≤ pair (F x) (F y) := by
  rw [h.function_eq]
  apply h.grade.le_pair_pushF

theorem displ_map_of_dist {x y : U.Flag}
    (e : dist (F x) (F y) ^ 2 = c * dist x y ^ 2) :
    displ (F x) (F y) = ENNReal.ofReal c • displ x y := by
  rw [h.function_eq] at e ⊢
  apply h.grade.displ_pushF_of_dist e

end ViaGrade

namespace ViaEmbed

variable (h : ViaEmbed c f F)
include h

theorem embed : Embed c h.cutMap where
  toGrade := h.grade
  inf A B := Subtype.ext (h.inf_f A.2 B.2)

theorem gap_map (x y : U.Flag) :
    gap (F x) (F y) = c * gap x y := by
  rw [h.function_eq]
  apply h.embed.gap_pushF

theorem call_map (x y : U.Flag) (s : ℝ) :
    call (F x) (F y) s = c * call x y s := by
  rw [h.function_eq]
  apply h.embed.call_pushF

theorem displ_map (x y : U.Flag) :
    displ (F x) (F y) = ENNReal.ofReal c • displ x y := by
  rw [h.function_eq]
  apply h.embed.displ_pushF

theorem dist_map_sq (x y : U.Flag) :
    dist (F x) (F y) ^ 2 = c * dist x y ^ 2 := by
  rw [h.function_eq]
  apply h.embed.dist_pushF_sq

theorem pair_map (x y : U.Flag) :
    pair (F x) (F y) = c * pair x y := by
  rw [h.function_eq]
  apply h.embed.pair_pushF

theorem map_chord (x y : U.Flag) (t : I) :
    F (chord x y t) = chord (F x) (F y) t := by
  rw [h.function_eq]
  apply h.embed.pushF_chord

theorem map_cadd (x y : U.Flag) :
    F (cadd x y) = cadd (F x) (F y) := by
  rw [h.function_eq]
  apply h.embed.pushF_cadd

theorem map_inf (x y : U.Flag) :
    F (x ⊓ y) = F x ⊓ F y := by
  rw [h.function_eq]
  apply h.embed.pushF_inf

theorem map_sup (x y : U.Flag) :
    F (x ⊔ y) = F x ⊔ F y := by
  rw [h.function_eq]
  apply h.embed.pushF_sup

end ViaEmbed

theorem Via.dist_map_le (h : Via 1 f F) (x y : U.Flag) : dist (F x) (F y) ≤ dist x y :=
  le_of_sq_le_sq (by simpa only [one_mul] using h.dist_map_sq_le x y) dist_nonneg

theorem ViaEmbed.dist_map (h : ViaEmbed 1 f F) (x y : U.Flag) : dist (F x) (F y) = dist x y :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((h.dist_map_sq x y).trans (one_mul _))

theorem ViaEmbed.isometry (h : ViaEmbed 1 f F) : Isometry F :=
  Isometry.of_dist_eq h.dist_map

variable {E : Sheet} [E.Length] [E.Complete] {W : E.Cut}
variable {d : ℝ} {g : D.Cut → E.Cut} {G : V.Flag → W.Flag}

theorem Via.comp (hg : Via d g G) (hf : Via c f F) :
    Via (d * c) (g ∘ f) (G ∘ F) where
  nonneg := mul_nonneg hg.nonneg hf.nonneg
  bot := (congrArg g hf.bot).trans hg.bot
  top := (congrArg g hf.top).trans hg.top
  gap_f a b := by
    rw [mul_assoc]
    exact (hg.gap_f (hf.le a) (hf.le b)).trans
      (mul_le_mul_of_nonneg_left (hf.gap_f a b) hg.nonneg)
  eq x := Eq.symm (Cut.ofCuts_eq fun t => by
    rw [Function.comp_apply, Function.comp_apply, hg.cut, hf.cut])

theorem ViaGrade.comp (hg : ViaGrade d g G) (hf : ViaGrade c f F) :
    ViaGrade (d * c) (g ∘ f) (G ∘ F) where
  toVia := hg.toVia.comp hf.toVia
  len_f a := by rw [Function.comp_apply, hg.len_f (hf.le a), hf.len_f a, mul_assoc]

theorem ViaEmbed.comp (hg : ViaEmbed d g G) (hf : ViaEmbed c f F) :
    ViaEmbed (d * c) (g ∘ f) (G ∘ F) where
  toViaGrade := hg.toViaGrade.comp hf.toViaGrade
  inf_f a b := (congrArg g (hf.inf_f a b)).trans (hg.inf_f (hf.le a) (hf.le b))

theorem viaEmbed_id (U : C.Cut) : ViaEmbed 1 (fun x => x) (fun x : U.Flag => x) where
  nonneg := zero_le_one
  bot := rfl
  top := rfl
  gap_f _ _ := by simp
  eq x := (Cut.ofCuts_atCut x).symm
  len_f _ := by simp
  inf_f _ _ := rfl

theorem Ob.Flag.via_rebase {X Y : C.Ob} (e : X = Y) :
    ViaEmbed 1 (fun x => x) (fun x : X.Flag => x.rebase Y) := by
  subst Y
  have h : (fun x : X.Flag => x.rebase X) = (fun x => x) :=
    funext fun x => Cut.ofCuts_atCut x
  rw [h]
  exact viaEmbed_id _

end Conjectures.Bsd.SeedC03.Sheet

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C05.Geom.Rect --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]

 
structure IsRect (r : L → M → N) : Prop where
  top : r ⊤ ⊤ = ⊤
  inf (u v : L) (x y : M) : r (u ⊓ v) (x ⊓ y) = r u x ⊓ r v y
  len (u : L) (v : M) : len (r u v) = len u * len v

 
def rectF (r : L → M → N) (x : F L) (y : F M) : F N :=
  cadd (pushF (r · ⊤) x) (pushF (r ⊤) y)

end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.C05.Geom.RectAPI --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]

namespace IsRect
variable {r : L → M → N} (h : IsRect r)
include h

theorem total_eq : total N = total L * total M := by
  simpa only [h.top, total] using h.len ⊤ ⊤

theorem mono {a a' : L} {b b' : M} (ha : a ≤ a') (hb : b ≤ b') : r a b ≤ r a' b' := by
  rw [← inf_eq_left, ← h.inf, inf_eq_left.mpr ha, inf_eq_left.mpr hb]

theorem cross (a : L) (b : M) : r a ⊤ ⊓ r ⊤ b = r a b := by
  rw [← h.inf, inf_top_eq, top_inf_eq]

theorem flip : IsRect (fun b a => r a b) where
  top := h.top
  inf _ _ _ _ := h.inf ..
  len _ _ := (h.len ..).trans (mul_comm ..)

 
theorem embed_left : Embed (total M) (r · ⊤) where
  nonneg := total_nonneg _
  top := h.top
  mono _ _ ha := h.mono ha le_rfl
  len_eq a := (h.len ..).trans (mul_comm ..)
  inf a a' := by rw [← h.inf, inf_idem]

theorem embed_right : Embed (total L) (r ⊤) :=
  h.flip.embed_left

open MeasureTheory in
private theorem pair_left (x : F L) (z : F N) (c : ℝ)
    (hz : ∀ a : L, pair (indic (r a ⊤)) z = (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) a * c) :
    pair ((pushF (r · ⊤)) x) z = (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) x * c := by
  have ht : pair (indic ⊤) z = total L * c := by
    rw [← h.top]
    exact hz ⊤
  rw [← integral_layer_pair, len_eq_cut, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  rw [layer, h.embed_left.toPush.cut_pushF]
  dsimp only
  rw [hz, ht, tailLen, sub_mul, ite_mul, zero_mul]
  rfl

theorem pair_push_push (x : F L) (y : F M) :
    pair ((pushF (r · ⊤)) x) ((pushF (r ⊤)) y) = (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) x * (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) y := by
  apply h.pair_left
  intro a
  rw [pair_comm, mul_comm]
  apply h.flip.pair_left
  intro b
  rw [pair_comm, pair_ind, h.cross, h.len, mul_comm]

theorem rotates_left (x x' : F L) (y : F M) :
    Rotates ((pushF (r · ⊤)) x) ((pushF (r · ⊤)) x') ((pushF (r ⊤)) y) := by
  rw [Rotates, ← h.embed_left.pushF_cadd, h.pair_push_push, h.pair_push_push,
    h.pair_push_push, len_cadd, add_mul]

theorem rotates_right (y y' : F M) (x : F L) :
    Rotates ((pushF (r ⊤)) y) ((pushF (r ⊤)) y') ((pushF (r · ⊤)) x) :=
  h.flip.rotates_left y y' x

theorem rotates_rectF (x x' : F L) (y y' : F M) :
    Rotates (rectF r x y) ((pushF (r · ⊤)) x') ((pushF (r ⊤)) y') := by
  have h₁ := (h.rotates_right y y' (cadd x x')).cycle.cycle
  rw [h.embed_left.pushF_cadd] at h₁
  rw [rectF, Rotates, move_cadd (h.rotates_left x x' y), h₁,
    h.rotates_left x x' y', (h.rotates_right y y' x).cycle.cycle]
  ring

theorem rectF_cadd (x x' : F L) (y y' : F M) :
    rectF r (cadd x x') (cadd y y') =
      cadd (rectF r x y) (rectF r x' y') := by
  rw [rectF, h.embed_left.pushF_cadd, h.embed_right.pushF_cadd]
  have h₁ := (h.rotates_right y y' (cadd x x')).cycle.cycle.assoc
  rw [h.embed_left.pushF_cadd] at h₁
  rw [← h₁, ← move_cadd (h.rotates_left x x' y)]
  exact (h.rotates_rectF x x' y y').assoc

theorem pair_rectF (x x' : F L) (y y' : F M) :
    pair (rectF r x y) (rectF r x' y') =
      total M * pair x x' + total L * pair y y' + (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) x * (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) y' + (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) x' * (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) y := by
  have hh := (h.rotates_rectF x x' y y').cycle
  rw [rectF] at hh
  rw [rectF, rectF, pair_comm, hh,
    pair_comm ((pushF (r · ⊤)) x'), pair_comm ((pushF (r ⊤)) y'), (h.rotates_left x' x y).cycle,
    (h.rotates_right y y' x).cycle.cycle, pair_comm ((pushF (r ⊤)) y),
    h.pair_push_push, h.pair_push_push, h.embed_left.pair_pushF, h.embed_right.pair_pushF]
  ring

theorem len_rectF (x : F L) (y : F M) :
    (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) (rectF r x y) = total M * (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) x + total L * (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) y := by
  rw [rectF, len_cadd, h.embed_left.len_pushF, h.embed_right.len_pushF]

theorem rectF_zero_right (x : F L) : rectF r x 0 = (pushF (r · ⊤)) x := by
  rw [rectF, h.embed_right.toPush.pushF_zero, cadd_zero]

theorem rectF_zero_left (y : F M) : rectF r 0 y = (pushF (r ⊤)) y := by
  rw [rectF, h.embed_left.toPush.pushF_zero, zero_cadd]

theorem rectF_zero : rectF r 0 0 = 0 := by
  rw [h.rectF_zero_left, h.embed_right.toPush.pushF_zero]

theorem dil_rectF (t : ℝ) (x : F L) (y : F M) :
    dil t (rectF r x y) = rectF r (dil t x) (dil t y) := by
  rw [rectF, dil_cadd, rectF, h.embed_left.toPush.pushF_dil, h.embed_right.toPush.pushF_dil]

theorem chord_rectF (x x' : F L) (y y' : F M) (t : unitInterval) :
    chord (rectF r x y) (rectF r x' y') t =
      rectF r (chord x x' t) (chord y y' t) := by
  rw [chord_eq_cadd, chord_eq_cadd, chord_eq_cadd, h.dil_rectF, h.dil_rectF, h.rectF_cadd]

theorem size_rectF_sq (x : F L) (y : F M) :
    size (rectF r x y) ^ 2 =
      total M * size x ^ 2 + total L * size y ^ 2 + 2 * ((Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) x * (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) y) := by
  rw [rectF, size_sq_cadd, h.embed_left.size_pushF_sq, h.embed_right.size_pushF_sq,
    h.pair_push_push]

theorem dist_rectF_sq (x x' : F L) (y y' : F M) :
    dist (rectF r x y) (rectF r x' y') ^ 2 =
      total M * dist x x' ^ 2 + total L * dist y y' ^ 2 +
        2 * (((Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) x - (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) x') * ((Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) y - (Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) y')) := by
  rw [dist_sq_eq, h.size_rectF_sq, h.size_rectF_sq, h.pair_rectF, dist_sq_eq, dist_sq_eq]
  ring

section
variable {L' M' N' : Type*} [RankLat L'] [RankLat M'] [RankLat N']
  {r' : L' → M' → N'} (h' : IsRect r')
include h'

 
theorem pushF_rectF {f : L → L'} {g : M → M'} {k : N → N'} {a b : ℝ}
    (hf : Grade a f) (hg : Grade b g) (hk : Grade (a*b) k)
    (sq : ∀ A B, k (r A B) = r' (f A) (g B)) (x : F L) (y : F M) :
    pushF k (rectF r x y) = rectF r' (pushF f x) (pushF g y) := by
  have hx : pushF k ((pushF (r · ⊤)) x) = pushF (r' · ⊤) (pushF f x) := by
    refine cut_ext fun t => ?_
    rw [hk.toPush.cut_pushF, h.embed_left.toPush.cut_pushF, sq,
      h'.embed_left.toPush.cut_pushF, hf.toPush.cut_pushF, hg.top]
  have hy : pushF k ((pushF (r ⊤)) y) = pushF (r' ⊤) (pushF g y) := by
    refine cut_ext fun t => ?_
    rw [hk.toPush.cut_pushF, h.embed_right.toPush.cut_pushF, sq,
      h'.embed_right.toPush.cut_pushF, hg.toPush.cut_pushF, hf.top]
  rw [rectF, rectF, ← hx, ← hy]
  apply hk.toPush.pushF_cadd
  rw [dist_sq_eq, dist_sq_eq, hk.size_pushF_sq, hk.size_pushF_sq, hx, hy,
    h'.pair_push_push, h.pair_push_push, hf.len_pushF, hg.len_pushF]
  ring

end

section

variable {K R S : Type*} [RankLat K] [RankLat R] [RankLat S]
  {s : N → K → R} {r' : M → K → S} {s' : L → S → R}

theorem rectF_assoc (hs : IsRect s) (hr' : IsRect r') (hs' : IsRect s')
    (ha : ∀ U V W, s (r U V) W = s' U (r' V W))
    (x : F L) (y : F M) (z : F K) :
    rectF s (rectF r x y) z = rectF s' x (rectF r' y z) := by
  unfold rectF
  rw [hs.embed_left.pushF_cadd, hs'.embed_right.pushF_cadd,
    (hs.rotates_left _ _ _).assoc]
  congr 1
  · refine cut_ext fun t => ?_
    rw [hs.embed_left.toPush.cut_pushF, h.embed_left.toPush.cut_pushF, ha, hr'.top,
      hs'.embed_left.toPush.cut_pushF]
  · congr 1
    · refine cut_ext fun t => ?_
      rw [hs.embed_left.toPush.cut_pushF, h.embed_right.toPush.cut_pushF, ha,
        hs'.embed_right.toPush.cut_pushF, hr'.embed_left.toPush.cut_pushF]
    · refine cut_ext fun t => ?_
      rw [hs.embed_right.toPush.cut_pushF, hs'.embed_right.toPush.cut_pushF,
        hr'.embed_right.toPush.cut_pushF, ← ha, h.top]

end

theorem exists_maxFlat {X : Set (F L)} {Y : Set (F M)}
    (hX : ConeFlat X) (hY : ConeFlat Y) :
    ∃ Z : Set (F N), MaxFlat Z ∧ (∀ x ∈ X, (pushF (r · ⊤)) x ∈ Z) ∧ (∀ y ∈ Y, (pushF (r ⊤)) y ∈ Z) := by
  let W := {z | ∃ x ∈ X, ∃ y ∈ Y, rectF r x y = z}
  suffices hw : ConeFlat W by
    obtain ⟨Z,hsub,hZ⟩ := hw.exists_max
    exact ⟨Z,hZ, fun x hx => hsub ⟨x,hx,0,hY.zero_mem,h.rectF_zero_right _⟩,
      fun y hy => hsub ⟨0,hX.zero_mem,y,hy,h.rectF_zero_left _⟩⟩
  constructor
  · exact ⟨0,hX.zero_mem,0,hY.zero_mem,h.rectF_zero⟩
  · rintro _ ⟨x,hx,y,hy,rfl⟩ t
    exact ⟨_,hX.dil_mem hx t,_,hY.dil_mem hy t,(h.dil_rectF ..).symm⟩
  · rintro _ _ ⟨x,hx,y,hy,rfl⟩ ⟨x',hx',y',hy',rfl⟩
    exact ⟨_,hX.cadd_mem hx hx',_,hY.cadd_mem hy hy',h.rectF_cadd ..⟩
  · rintro _ _ _ ⟨x,hx,y,hy,rfl⟩ ⟨x',hx',y',hy',rfl⟩ ⟨u,hu,v,hv,rfl⟩
    rw [← h.rectF_cadd,h.pair_rectF,h.pair_rectF,h.pair_rectF,hX.linear hx hx' hu,
      hY.linear hy hy' hv,len_cadd,len_cadd]
    ring

open MeasureTheory MeasurableSpace Set

section
omit h

private theorem pair_prod {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {κ : Measure ((ℝ × ℝ) × (ℝ × ℝ))}
    (he : ∀ a b c d : ℝ, κ ((Ici a ×ˢ Ici b) ×ˢ (Ici c ×ˢ Ici d)) =
        μ (Ici a ×ˢ Ici b) * ν (Ici c ×ˢ Ici d)) : κ = μ.prod ν := by
  let C : Set (Set ℝ) := range Ici
  let D := image2 (· ×ˢ ·) C C
  have s : IsCountablySpanning C := by
    refine ⟨fun n => Ici (-(n:ℝ)), fun _ => ⟨_,rfl⟩, eq_univ_of_forall fun x => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (-x)
    exact mem_iUnion_of_mem n (mem_Ici.mpr (neg_le.mp hn.le))
  have g := (borel_eq_generateFrom_Ici ℝ).symm
  have gd : generateFrom D = _ := generateFrom_eq_prod g g s s
  have pd : IsPiSystem D := isPiSystem_Ici.prod isPiSystem_Ici
  let span (u : Measure (ℝ × ℝ)) [IsFiniteMeasure u] : u.FiniteSpanningSetsIn D :=
    ⟨fun n => Ici (-(n:ℝ)) ×ˢ Ici (-(n:ℝ)), fun _ => mem_image2_of_mem ⟨_,rfl⟩ ⟨_,rfl⟩,
      fun _ => measure_lt_top .., eq_univ_of_forall fun x => by
        obtain ⟨n,hn⟩ := exists_nat_gt (-min x.1 x.2)
        exact mem_iUnion_of_mem n (le_min_iff.mp (neg_le.mp hn.le))⟩
  symm
  apply Measure.prod_eq_generateFrom gd gd pd pd (span μ) (span ν)
  rintro _ ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ _ ⟨_,⟨c,rfl⟩,_,⟨d,rfl⟩,rfl⟩
  exact he ..

private def scores (x x' : F L) (ω : F L → ℝ) : ℝ × ℝ := (ω x, ω x')

private theorem mscores (x x' : F L) : Measurable (scores x x') :=
  (measurable_pi_apply x).prodMk (measurable_pi_apply x')

open Filter

private theorem pair_box {X : Set (F L)} {μ} (hX : MaxFlat X) (hμ : ScoreLaw X μ)
    {x x'} (hx : x ∈ X) (hx' : x' ∈ X) (a b : ℝ) :
    ind (X := F L) (cut x a ⊓ cut x' b) ∈ X ∧
    seen (cut x a ⊓ cut x' b) =ᵐ[μ] scores x x' ⁻¹' (Ici a ×ˢ Ici b) := by
  have hu := hX.cut_mem hx a
  have hv := hX.cut_mem hx' b
  exact ⟨hX.patch.inf_mem hu hv, (hμ.seen_inf hu hv).trans
    ((hμ.seen_cut hx a).inter (hμ.seen_cut hx' b))⟩

private theorem mass_box {X : Set (F L)} {μ} (hX : MaxFlat X) (hμ : ScoreLaw X μ)
    {x x'} (hx : x ∈ X) (hx' : x' ∈ X) (a b : ℝ) :
    μ.map (scores x x') (Ici a ×ˢ Ici b) =
      ENNReal.ofReal ((Conjectures.Bsd.SeedC03.HeckeWeil.AR.len) (cut x a ⊓ cut x' b)) := by
  have := hμ.finite
  obtain ⟨hi,he⟩ := pair_box hX hμ hx hx' a b
  rw [Measure.map_apply (mscores ..) (measurableSet_Ici.prod measurableSet_Ici),
    ← measure_congr he, ← ofReal_measureReal, hμ.measure_seen hi, one_mul]

end

 
theorem quad_scores {X : Set (F L)} {μ} (hX : MaxFlat X) (hμ : ScoreLaw X μ)
    {Y : Set (F M)} {ν} (hY : MaxFlat Y) (hν : ScoreLaw Y ν)
    {Z : Set (F N)} {κ} (hZ : MaxFlat Z) (hκ : ScoreLaw Z κ)
    {x x'} (hx : x ∈ X) (hx' : x' ∈ X) (hl : (pushF (r · ⊤)) x ∈ Z) (hl' : (pushF (r · ⊤)) x' ∈ Z)
    {y y'} (hy : y ∈ Y) (hy' : y' ∈ Y) (hr : (pushF (r ⊤)) y ∈ Z) (hr' : (pushF (r ⊤)) y' ∈ Z) :
    κ.map (fun ω => ((ω ((pushF (r · ⊤)) x), ω ((pushF (r · ⊤)) x')), (ω ((pushF (r ⊤)) y), ω ((pushF (r ⊤)) y')))) =
      (μ.map (fun ω => (ω x, ω x'))).prod (ν.map (fun ω => (ω y, ω y'))) := by
  have := hμ.finite
  have := hν.finite
  have := hκ.finite
  let p := scores ((pushF (r · ⊤)) x) ((pushF (r · ⊤)) x')
  let q := scores ((pushF (r ⊤)) y) ((pushF (r ⊤)) y')
  change κ.map (fun ω => (p ω, q ω)) = (μ.map (scores x x')).prod (ν.map (scores y y'))
  apply pair_prod
  intro a b c d
  rw [Measure.map_apply ((mscores ..).prodMk (mscores ..))
      ((measurableSet_Ici.prod measurableSet_Ici).prod (measurableSet_Ici.prod measurableSet_Ici)),
    mass_box hX hμ hx hx', mass_box hY hν hy hy', ← ENNReal.ofReal_mul (len_nonneg _)]
  change κ (p ⁻¹' (Ici a ×ˢ Ici b) ∩ q ⁻¹' (Ici c ×ˢ Ici d)) = _
  obtain ⟨hlm,hle⟩ := pair_box hZ hκ hl hl' a b
  obtain ⟨hrm,hre⟩ := pair_box hZ hκ hr hr' c d
  rw [← measure_congr ((hκ.seen_inf hlm hrm).trans (hle.inter hre)), ← ofReal_measureReal,
    hκ.measure_seen (hZ.patch.inf_mem hlm hrm), one_mul]
  rw [h.embed_left.toPush.cut_pushF, h.embed_left.toPush.cut_pushF,
    h.embed_right.toPush.cut_pushF, h.embed_right.toPush.cut_pushF,
    ← h.embed_left.inf, ← h.embed_right.inf, h.cross, h.len]

omit h in
private theorem diff_map {X : Set (F L)} {μ} (hμ : ScoreLaw X μ)
    {x x'} (hx : x ∈ X) (hx' : x' ∈ X) :
    (μ.map (scores x x')).map (fun z => z.2 - z.1) = displ x x' := by
  rw [Measure.map_map (by fun_prop) (mscores ..)]
  simpa [Function.comp_def, scores] using hμ.map_diff hx hx'

theorem displ_rectF (x x' : F L) (y y' : F M) :
    displ (rectF r x y) (rectF r x' y') = (displ x x').conv (displ y y') := by
  obtain ⟨X,hX,hx,hx'⟩ := exists_maxFlat_pair x x'
  obtain ⟨Y,hY,hy,hy'⟩ := exists_maxFlat_pair y y'
  obtain ⟨Z,hZ,hL,hR⟩ := h.exists_maxFlat hX.flat hY.flat
  obtain ⟨μ,hμ⟩ := hX.scores
  obtain ⟨ν,hν⟩ := hY.scores
  obtain ⟨κ,hκ⟩ := hZ.scores
  have := hμ.finite
  have := hν.finite
  let f := fun ω => (scores ((pushF (r · ⊤)) x) ((pushF (r · ⊤)) x') ω, scores ((pushF (r ⊤)) y) ((pushF (r ⊤)) y') ω)
  have hf : Measurable f := (mscores ..).prodMk (mscores ..)
  have hfq : κ.map f = (μ.map (scores x x')).prod (ν.map (scores y y')) :=
    h.quad_scores hX hμ hY hν hZ hκ hx hx' (hL _ hx) (hL _ hx')
      hy hy' (hR _ hy) (hR _ hy')
  have he : κ.map (fun ω => ω (rectF r x' y') - ω (rectF r x y)) =
      displ (rectF r x y) (rectF r x' y') := by
    simpa [rectF] using hκ.map_diff (hZ.flat.cadd_mem (hL _ hx) (hR _ hy))
      (hZ.flat.cadd_mem (hL _ hx') (hR _ hy'))
  rw [← he, ← diff_map hμ hx hx', ← diff_map hν hy hy', Measure.conv,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← hfq, Measure.map_map (by fun_prop) hf, Measure.map_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [hκ.ae_cadd (hL _ hx) (hR _ hy), hκ.ae_cadd (hL _ hx') (hR _ hy')] with ω e e'
  change ω _ - ω _ = (ω ((pushF (r · ⊤)) x') - ω ((pushF (r · ⊤)) x)) + (ω ((pushF (r ⊤)) y') - ω ((pushF (r ⊤)) y))
  rw [rectF, rectF, e, e']
  ring

theorem marginal_rectF (x : F L) (y : F M) :
    displ 0 (rectF r x y) = (displ 0 x).conv (displ 0 y) := by
  rw [← h.rectF_zero, h.displ_rectF]

end IsRect
end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet MeasureTheory

def Deg.cap {L : Type*} [LE L] [Len L] (D : Deg L ℝ) (x : L) (t : ℝ) : ℝ :=
  (D.restrict (· ≤ x)).H (-t)

abbrev Coh.cap (W : Coh) (A : W.C.Ob) : W.G.Cut → ℝ → ℝ :=
  (W.D A).cap

namespace Coh

 
structure PFormula (W : Coh) (S A B : W.C.Ob) (f : W.G.Cut → W.G.Cut)
    {ι : Type*} [Fintype ι] (p : Pens ι W.G.Cut) : Prop where
  slope :
    ((W.D B).penalize (p.map f)).slope = W.slope S * ((W.D A).penalize p).slope
  whole (t : ℝ) :
    (W.D B).P (p.map f) t = ∫ z, (W.D A).P p (t + z) ∂(W.slope S).μ
  neutral (h : W.Neutral S) (t : ℝ) :
    (W.D B).P (p.map f) t = W.r S * (W.D A).P p t
  le (t u : ℝ) :
    (W.D B).P (p.map f) (t + u) ≤ W.r S * (W.D A).P p u + W.r A * (W.D S).H (-t)
  dev (t x : ℝ) :
    |(W.D B).P (p.map f) t - W.r S * (W.D A).P p (t + x)| ≤ W.r A * (W.slope S).dev x
  hard {X} (hx : X ≤ (W.η.ob A).full) (t : ℝ) :
    ((W.D B).restrict (· ≤ f X)).P (p.map f) t =
      ∫ z, ((W.D A).restrict (· ≤ X)).P p (t + z) ∂(W.slope S).μ
  hard_neutral (h : W.Neutral S) {X} (hx : X ≤ (W.η.ob A).full) (t : ℝ) :
    ((W.D B).restrict (· ≤ f X)).P (p.map f) t =
      W.r S * ((W.D A).restrict (· ≤ X)).P p t

 
structure CylinderFacts (W : Coh) (S A B : W.C.Ob) (f : W.G.Cut → W.G.Cut)
    (X : W.G.Cut) : Prop where
  pinCost (h : W.Neutral S) {t s : ℝ} (hts : 0 ≤ t + s) :
    (W.D B).pinCost (f X) t s = W.r S * (W.D A).pinCost X t s
  reg_iff (h : 0 < W.r S) : W.Reg B (f X) ↔ W.Reg A X
  cap (t : ℝ) :
    W.cap B (f X) t = ∫ z, W.cap A X (t + z) ∂(W.slope S).μ
  cap_neutral (h : W.Neutral S) (t : ℝ) :
    W.cap B (f X) t = W.r S * W.cap A X t

 
structure PCylinder (W : Coh) (S A B : W.C.Ob) (f : W.G.Cut → W.G.Cut) : Prop where
  formula_fin {n : ℕ} {p : Pens (Fin n) W.G.Cut} (hp : p.Nonneg)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) : W.PFormula S A B f p
  facts {X} (hx : X ≤ (W.η.ob A).full) : W.CylinderFacts S A B f X

end Coh

class TensorPressureTheory : Prop where
  full_mul {W : Coh} [W.Strict] [W.Metric] [W.TiltCompat] {S A : W.C.Ob}
    (hS : W.Bundle S) (hA : W.Bundle A) :
    W.PCylinder S A (S * A) ((W.η.ob S).full * ·)
  mul_full {W : Coh} [W.Strict] [W.Metric] [W.TiltCompat] {A S : W.C.Ob}
    (hA : W.Bundle A) (hS : W.Bundle S) :
    W.PCylinder S A (A * S) (· * (W.η.ob S).full)

namespace Coh

variable {W : Coh} {S A B : W.C.Ob} {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}

theorem PCylinder.formula {f} (c : W.PCylinder S A B f) (hp : p.Nonneg)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) : W.PFormula S A B f p := by
  have := c.formula_fin (hp.reindex (Fintype.equivFin ι).symm) (fun _ => hle _)
  rcases this with ⟨s, w, n, l, d, h, hn⟩
  simp only [Pens.map_reindex, Deg.penalize_reindex_equiv, Deg.P_reindex_equiv] at s w n l d h hn
  exact ⟨s, w, n, l, d, h, hn⟩

namespace Bundle
variable [TensorPressureTheory] [W.Strict] [W.Metric] [W.TiltCompat] {X : W.G.Cut}

theorem P_full_mul (hS : W.Bundle S) (hA : W.Bundle A) (hp : p.Nonneg)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    W.PFormula S A (S * A) ((W.η.ob S).full * ·) p :=
  (TensorPressureTheory.full_mul hS hA).formula hp hle

theorem P_mul_full (hA : W.Bundle A) (hS : W.Bundle S) (hp : p.Nonneg)
    (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full) :
    W.PFormula S A (A * S) (· * (W.η.ob S).full) p :=
  (TensorPressureTheory.mul_full hA hS).formula hp hle

theorem facts_full_mul (hS : W.Bundle S) (hA : W.Bundle A) (hx : X ≤ (W.η.ob A).full) :
    W.CylinderFacts S A (S * A) ((W.η.ob S).full * ·) X :=
  (TensorPressureTheory.full_mul hS hA).facts hx

theorem facts_mul_full (hA : W.Bundle A) (hS : W.Bundle S) (hx : X ≤ (W.η.ob A).full) :
    W.CylinderFacts S A (A * S) (· * (W.η.ob S).full) X :=
  (TensorPressureTheory.mul_full hA hS).facts hx

end Bundle
end Coh
end Conjectures.Bsd.SeedC03

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.Hard --- -/
namespace Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter
open scoped Topology

variable {L ι : Type*} [ValLat L] [Fintype ι]
variable {D : Deg L ℝ} {p : Pens ι L} {a : L}

section Algebra

lemma pObj_push' (D : Deg L ℝ) (p : Pens ι L) (w : ℝ) (a : L) (t : ℝ) (x : L) :
    D.pObj (p.push w a) (t+w) x =
      D.pObj p t x - w * gap a x + w * len a := by
  rw [pObj_push,pObj_add_width,gap,gap,inf_comm a x]
  ring

lemma deg_penalize_push (D : Deg L ℝ) (p : Pens ι L) (w : ℝ) (a x : L) :
    (D.penalize (p.push w a)).deg x = (D.penalize p).deg x - w * gap x a := by
  rw [deg_penalize, deg_penalize, Pens.loss_push]
  abel

namespace Sortable
variable (h : D.Sortable) (hp : p.Nonneg) {v w : ℝ}
include h hp

lemma sortLe_push (hw : 0 ≤ w) (l : v ≤ w) (a : L) :
    (D.penalize (p.push w a)).SortLe (D.penalize (p.push v a)) 0 := by
  refine SortLe.of_increment (h.penalize (hp.push hw a)) (fun _ => .rfl) ?_
  intro x y _ _ lxy
  simp only [deg_penalize_push]
  linear_combination mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (gap_mono_left lxy a))

lemma sortLe_push' (hv : 0 ≤ v) (l : v ≤ w) (a : L) :
    (D.penalize (p.push v a)).SortLe (D.penalize (p.push w a)) (v-w) := by
  refine SortLe.of_increment (h.penalize (hp.push hv a)) (fun _ => .rfl) ?_
  intro x y _ _ lxy
  have lab : gap y a - gap x a ≤ len y - len x := by
    rw [← gap_of_ge lxy]
    exact sub_le_iff_le_add.mpr (gap_triangle ..)
  simp only [deg_penalize_push]
  linear_combination mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr lab)

lemma sortLe_hard (a : L) (w : ℝ) :
    (((D.restrict (· ≤ a)).penalize p)).SortLe (D.penalize (p.push w a)) 0 where
  inf hx hy := ⟨h.inf hx.1 hy,inf_le_left.trans hx.2⟩
  sup hx hy := h.sup hx.1 hy
  le {x y} hx hy := by
    have e : gap (x ⊔ y) a = gap y a := by
      rw [gap_eq_sup, gap_eq_sup y, sup_comm x, sup_assoc, sup_eq_right.mpr hx.2]
    rw [deg_penalize_push,deg_penalize_push,e]
    change (D.penalize p).deg x + _ + _ ≤ (D.penalize p).deg (x ⊓ y) + _
    linear_combination (h.penalize hp).supermod (x := x) (y := y) hx.1 hy

lemma sortLe_hard' (a : L) (w : ℝ) :
    (D.penalize (p.push w a)).SortLe ((D.restrict (a ≤ ·)).penalize p) w where
  inf hx hy := h.inf hx hy.1
  sup hx hy := ⟨h.sup hx hy.1,hy.2.trans le_sup_right⟩
  le {x y} hx hy := by
    have e : gap (x ⊓ y) a = gap x a - gap x y := by
      rw [gap,gap,gap,inf_assoc,inf_eq_right.mpr hy.2]
      abel
    rw [deg_penalize_push,deg_penalize_push,e]
    change _ + (D.penalize p).deg y + _ ≤ _ + (D.penalize p).deg (x ⊔ y)
    linear_combination (h.penalize hp).supermod (x := x) (y := y) hx hy.1

end Sortable

end Algebra

variable [OrderBot L] [LenZero L]

namespace Feasible
variable (h : D.Feasible)
include h

lemma hard_le (ne : ∃ x, D.Reg x ∧ x ≤ a) (p : Pens ι L) (t w : ℝ) :
    (D.restrict (· ≤ a)).P p t ≤ D.P (p.push w a) t := by
  rw [h.P_restrict_le_iff ne]
  intro x hx l
  simpa [pObj_push,gap_of_le l] using h.pObj_le_P (p.push w a) t hx

lemma hard_le' (ne : ∃ x, D.Reg x ∧ a ≤ x) (p : Pens ι L) (t w : ℝ) :
    (D.restrict (a ≤ ·)).P p t ≤ D.P (p.push w a) (t+w) - w * len a := by
  rw [h.P_restrict_le_iff ne]
  intro x hx l
  rw [le_sub_iff_add_le]
  simpa [pObj_push',gap_of_le l] using h.pObj_le_P (p.push w a) (t+w) hx

end Feasible

open scoped DistRank
variable [MetricSpace L] [DistRank L]

namespace ClosedLaw
variable (h : D.ClosedLaw) (hp : p.Nonneg)
include h hp

private lemma limit_constraint {r : L → Prop} (δ : L → ℝ) (δc : Continuous δ)
    (δnn : ∀ x, 0 ≤ δ x) (δr : ∀ x, δ x = 0 → r x)
    {f : ℝ → L} {x : L} (tf : Tendsto f atTop (𝓝 x)) {v : ℝ → ℝ} {t : ℝ}
    (lb : ∀ w, (D.restrict r).P p t ≤ v w)
    (ub : ∀ w, 0 ≤ w → D.Reg (f w) ∧ v w ≤ D.pObj p t (f w) - w * δ (f w)) :
    (D.restrict r).POpt p t x ∧ Tendsto v atTop (𝓝 ((D.restrict r).P p t)) := by
  let c := (D.restrict r).P p t
  have k (a : ℝ) : D.Reg x ∧ c + a * δ x ≤ D.pObj p t x := by
    rw [pObj_eq_score]
    refine (h.penalize hp).usc_score tf tendsto_const_nhds
      (tendsto_const_nhds.add (tendsto_const_nhds.mul (δc.continuousAt.tendsto.comp tf))) ?_
    filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (0 : ℝ)] with w hw hw0
    obtain ⟨hr, le⟩ := ub w hw0
    refine ⟨hr,?_⟩
    rw [← pObj_eq_score]
    exact (add_le_add (lb w) (mul_le_mul_of_nonneg_right hw (δnn (f w)))).trans
      (le_sub_iff_add_le.mp le)
  have hx := (k 0).1
  have hr : r x := by
    apply δr
    by_contra ne
    have le := (k ((D.pObj p t x - c + 1) / δ x)).2
    rw [div_mul_cancel₀ _ ne] at le
    linarith
  have e : D.pObj p t x = c := le_antisymm (h.pObj_le_P_restrict p t hx hr)
    (by simpa using (k 0).2)
  refine ⟨⟨⟨hx,hr⟩,e⟩, tendsto_order.mpr ⟨fun b hb =>
    Eventually.of_forall fun w => hb.trans_le (lb w), fun b hb => ?_⟩⟩
  have eq (z) : ((D.penalize p).shift t).deg z = D.pObj p t z := by
    simp [Deg.shift,pObj,deg_penalize]; ring
  filter_upwards [tf.eventually (((h.penalize hp).shift t).usc.eventually
    (t := b) (x := x) (fun _ => by rw [eq, e]; exact hb)), eventually_ge_atTop (0 : ℝ)]
    with w hw hw0
  obtain ⟨hfw,le⟩ := ub w hw0
  exact (le.trans (sub_le_self _ (mul_nonneg hw0 (δnn _)))).trans_lt
    (by simpa only [eq] using hw hfw)

variable [IicComplete L]

lemma antitoneOn_PHi_push (a : L) (t : ℝ) :
    AntitoneOn (fun w => D.PHi (p.push w a) t) (Ici 0) := by
  intro v hv w hw l
  unfold PHi
  exact (h.sortLe_push hp hw l a).hi (h.penalize (hp.push hw a))
    (h.penalize (hp.push hv a)) (by linarith)

lemma monotoneOn_PHi_push (a : L) (t : ℝ) :
    MonotoneOn (fun w => D.PHi (p.push w a) (t+w)) (Ici 0) := by
  intro v hv w hw l
  unfold PHi
  exact (h.sortLe_push' hp hv l a).hi (h.penalize (hp.push hv a))
    (h.penalize (hp.push hw a)) (by linarith)

lemma hard_le_PHi (ne : ∃ x, D.Reg x ∧ x ≤ a) (t : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (D.restrict (· ≤ a)).PHi p t ≤ D.PHi (p.push w a) t := by
  unfold PHi
  exact (h.sortLe_hard hp a w).hi ((h.restrict_le ne).penalize hp)
    (h.penalize (hp.push hw a)) (by linarith)

lemma PHi_le_hard (ne : ∃ x, D.Reg x ∧ a ≤ x) (t : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    D.PHi (p.push w a) (t+w) ≤ (D.restrict (a ≤ ·)).PHi p t := by
  unfold PHi
  exact (h.sortLe_hard' hp a w).hi (h.penalize (hp.push hw a))
    ((h.restrict_ge ne).penalize hp) (by linarith)

lemma antitoneOn_PLo_push (a : L) (t : ℝ) :
    AntitoneOn (fun w => D.PLo (p.push w a) t) (Ici 0) := by
  intro v hv w hw l
  unfold PLo
  exact (h.sortLe_push hp hw l a).lo (h.penalize (hp.push hw a))
    (h.penalize (hp.push hv a)) (by linarith)

lemma monotoneOn_PLo_push (a : L) (t : ℝ) :
    MonotoneOn (fun w => D.PLo (p.push w a) (t+w)) (Ici 0) := by
  intro v hv w hw l
  unfold PLo
  exact (h.sortLe_push' hp hv l a).lo (h.penalize (hp.push hv a))
    (h.penalize (hp.push hw a)) (by linarith)

lemma hard_le_PLo (ne : ∃ x, D.Reg x ∧ x ≤ a) (t : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (D.restrict (· ≤ a)).PLo p t ≤ D.PLo (p.push w a) t := by
  unfold PLo
  exact (h.sortLe_hard hp a w).lo ((h.restrict_le ne).penalize hp)
    (h.penalize (hp.push hw a)) (by linarith)

lemma PLo_le_hard (ne : ∃ x, D.Reg x ∧ a ≤ x) (t : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    D.PLo (p.push w a) (t+w) ≤ (D.restrict (a ≤ ·)).PLo p t := by
  unfold PLo
  exact (h.sortLe_hard' hp a w).lo (h.penalize (hp.push hw a))
    ((h.restrict_ge ne).penalize hp) (by linarith)

section
variable (ne : ∃ x, D.Reg x ∧ x ≤ a)
include ne

private lemma upper (t : ℝ) :
    Tendsto (fun w => D.PHi (p.push w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).PHi p t)) ∧
    Tendsto (fun w => D.P (p.push w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).P p t)) := by
  let f w := D.PHi (p.push w a) t
  have mono : Antitone (fun w => f (max 0 w)) := fun _ _ l =>
    h.antitoneOn_PHi_push hp a t (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _)) (max_le_max le_rfl l)
  obtain ⟨x,tx⟩ := IicComplete.antitone mono
  have tf : Tendsto f atTop (𝓝 x) :=
    tx.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun w hw => congrArg f (max_eq_right hw))
  obtain ⟨hx,tp⟩ := h.limit_constraint hp (fun y => gap y a) (continuous_id.gap continuous_const)
    (fun y => gap_nonneg y a) (fun _ => gap_eq_zero.mp) tf (h.hard_le ne p t)
    (fun w hw => by
      have k := h.PHi_opt (hp.push hw a) t
      refine ⟨k.reg, ?_⟩
      rw [← pObj_push]
      exact k.eq.ge)
  have e := ((h.restrict_le ne).le_PHi hp hx).antisymm
    (ge_of_tendsto tf ((eventually_ge_atTop (0 : ℝ)).mono fun _ hw => h.hard_le_PHi hp ne t hw))
  exact ⟨e ▸ tf,tp⟩

lemma tendsto_PHi_push (t : ℝ) :
    Tendsto (fun w => D.PHi (p.push w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).PHi p t)) :=
  (h.upper hp ne t).1

lemma tendsto_P_push (t : ℝ) :
    Tendsto (fun w => D.P (p.push w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).P p t)) :=
  (h.upper hp ne t).2

end

section
variable (ne : ∃ x, D.Reg x ∧ a ≤ x)
include ne

private lemma lower (t : ℝ) :
    Tendsto (fun w => D.PLo (p.push w a) (t+w)) atTop (𝓝 ((D.restrict (a ≤ ·)).PLo p t)) ∧
    Tendsto (fun w => D.P (p.push w a) (t+w) - w * len a) atTop
      (𝓝 ((D.restrict (a ≤ ·)).P p t)) := by
  let f w := D.PLo (p.push w a) (t+w)
  have mono : Monotone (fun w => f (max 0 w)) := fun _ _ l =>
    h.monotoneOn_PLo_push hp a t (mem_Ici.mpr (le_max_left _ _))
      (mem_Ici.mpr (le_max_left _ _)) (max_le_max le_rfl l)
  have bdd : BddAbove (range fun w => f (max 0 w)) := by
    refine ⟨(D.restrict (a ≤ ·)).PLo p t, ?_⟩
    rintro _ ⟨w,rfl⟩
    exact h.PLo_le_hard hp ne t (le_max_left _ _)
  obtain ⟨x,tx⟩ := IicComplete.monotone mono bdd
  have tf : Tendsto f atTop (𝓝 x) :=
    tx.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun w hw => congrArg f (max_eq_right hw))
  obtain ⟨hx,tp⟩ := h.limit_constraint hp (gap a) (continuous_const.gap continuous_id)
    (gap_nonneg a) (fun _ => gap_eq_zero.mp) tf (h.hard_le' ne p t)
    (fun w hw => by
      have k := h.PLo_opt (hp.push hw a) (t+w)
      refine ⟨k.reg, ?_⟩
      rw [sub_le_iff_le_add, ← pObj_push']
      exact k.eq.ge)
  have e := ((h.restrict_ge ne).PLo_le hp hx).antisymm
    (le_of_tendsto tf ((eventually_ge_atTop (0 : ℝ)).mono fun _ hw => h.PLo_le_hard hp ne t hw))
  exact ⟨e.symm ▸ tf,tp⟩

lemma tendsto_PLo_push (t : ℝ) :
    Tendsto (fun w => D.PLo (p.push w a) (t+w)) atTop (𝓝 ((D.restrict (a ≤ ·)).PLo p t)) :=
  (h.lower hp ne t).1

lemma tendsto_P_push' (t : ℝ) :
    Tendsto (fun w => D.P (p.push w a) (t+w) - w * len a) atTop
      (𝓝 ((D.restrict (a ≤ ·)).P p t)) :=
  (h.lower hp ne t).2

end

omit hp

lemma tendsto_P_single (ne : ∃ x, D.Reg x ∧ x ≤ a) (t : ℝ) :
    Tendsto (fun w => D.P (.single w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).H (-t))) := by
  simpa [Pens.push,P_append] using h.tendsto_P_push Pens.empty_nonneg ne t

lemma tendsto_PHi_single (ne : ∃ x, D.Reg x ∧ x ≤ a) (t : ℝ) :
    Tendsto (fun w => D.PHi (.single w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).hi (-t))) := by
  simpa [Pens.push,PHi,penalize_append] using h.tendsto_PHi_push Pens.empty_nonneg ne t

lemma tendsto_P_single' (ne : ∃ x, D.Reg x ∧ a ≤ x) (t : ℝ) :
    Tendsto (fun w => D.P (.single w a) (t+w) - w * len a) atTop
      (𝓝 ((D.restrict (a ≤ ·)).H (-t))) := by
  simpa [Pens.push,P_append] using h.tendsto_P_push' Pens.empty_nonneg ne t

lemma tendsto_PLo_single (ne : ∃ x, D.Reg x ∧ a ≤ x) (t : ℝ) :
    Tendsto (fun w => D.PLo (.single w a) (t+w)) atTop (𝓝 ((D.restrict (a ≤ ·)).lo (-t))) := by
  simpa [Pens.push,PLo,penalize_append] using h.tendsto_PLo_push Pens.empty_nonneg ne t

 

variable {α : Type*} [TopologicalSpace α] {f : α → Pens ι L} {g : α → L} {t : α → ℝ}

lemma usc_P_le (ne : ∀ i, ∃ x, D.Reg x ∧ x ≤ g i)
    (nn : ∀ i, (f i).Nonneg) (hf : Continuous f) (hg : Continuous g) (ht : Continuous t) :
    UpperSemicontinuous fun i => (D.restrict (· ≤ g i)).P (f i) (t i) := by
  intro i b hb
  obtain ⟨w, hw⟩ := ((h.tendsto_P_push (nn i) (ne i) (t i)).eventually (gt_mem_nhds hb)).exists
  have c : Continuous fun i => D.P ((f i).push w (g i)) (t i) :=
    h.continuous_P' (Pens.continuous_push hf continuous_const hg) ht
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds hw)] with j hj
  exact (h.hard_le (ne j) _ _ w).trans_lt hj

lemma usc_P_ge (ne : ∀ i, ∃ x, D.Reg x ∧ g i ≤ x)
    (nn : ∀ i, (f i).Nonneg) (hf : Continuous f) (hg : Continuous g) (ht : Continuous t) :
    UpperSemicontinuous fun i => (D.restrict (g i ≤ ·)).P (f i) (t i) := by
  intro i b hb
  obtain ⟨w, hw⟩ := ((h.tendsto_P_push' (nn i) (ne i) (t i)).eventually (gt_mem_nhds hb)).exists
  have c : Continuous fun i => D.P ((f i).push w (g i)) (t i+w) - w * len (g i) :=
    (h.continuous_P' (Pens.continuous_push hf continuous_const hg) (ht.add continuous_const)).sub
      (continuous_const.mul hg.len)
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds hw)] with j hj
  exact (h.hard_le' (ne j) _ _ w).trans_lt hj

lemma usc_P_Icc {a b : α → L} (ne : ∀ i, ∃ x, D.Reg x ∧ x ∈ Icc (a i) (b i))
    (nn : ∀ i, (f i).Nonneg) (hf : Continuous f)
    (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) :
    UpperSemicontinuous fun i => (D.restrict (· ∈ Icc (a i) (b i))).P (f i) (t i) := by
  have ne₁ i : ∃ x, D.Reg x ∧ a i ≤ x := (ne i).imp fun _ hx => ⟨hx.1,hx.2.1⟩
  have ne₂ i : ∃ x, (D.restrict (a i ≤ ·)).Reg x ∧ x ≤ b i :=
    (ne i).imp fun _ hx => ⟨⟨hx.1,hx.2.1⟩,hx.2.2⟩
  have eq i : D.restrict (· ∈ Icc (a i) (b i)) =
      (D.restrict (a i ≤ ·)).restrict (· ≤ b i) :=
    Deg.ext (fun _ => and_assoc.symm) (fun _ => rfl)
  simp_rw [eq]
  intro i c hc
  have k i := h.restrict_ge (ne₁ i)
  obtain ⟨w,hw,hl⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (((k i).tendsto_P_push (nn i) (ne₂ i) (t i)).eventually (gt_mem_nhds hc))).exists
  filter_upwards [h.usc_P_ge ne₁ (fun j => (nn j).push hw (b j))
    (Pens.continuous_push hf continuous_const hb) ha ht i c hl] with j hj
  exact ((k j).hard_le (ne₂ j) _ _ w).trans_lt hj

end ClosedLaw

namespace Good
variable [IicComplete L] (h : D.Good)
include h

lemma tendsto_P_push (hp : p.Nonneg) (a : L) (t : ℝ) :
    Tendsto (fun w => D.P (p.push w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).P p t)) :=
  h.closedLaw.tendsto_P_push hp ⟨_,h.bot,bot_le⟩ t

lemma tendsto_PHi_push (hp : p.Nonneg) (a : L) (t : ℝ) :
    Tendsto (fun w => D.PHi (p.push w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).PHi p t)) :=
  h.closedLaw.tendsto_PHi_push hp ⟨_,h.bot,bot_le⟩ t

lemma tendsto_P_single (a : L) (t : ℝ) :
    Tendsto (fun w => D.P (.single w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).H (-t))) :=
  h.closedLaw.tendsto_P_single ⟨_,h.bot,bot_le⟩ t

lemma tendsto_PHi_single (a : L) (t : ℝ) :
    Tendsto (fun w => D.PHi (.single w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).hi (-t))) :=
  h.closedLaw.tendsto_PHi_single ⟨_,h.bot,bot_le⟩ t

end Good
end Conjectures.Bsd.SeedC03.Deg

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.Clamped --- -/
namespace Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Set Filter
open scoped Topology

variable {L ι : Type*} [ValLat L] [Fintype ι] {D : Deg L ℝ}
  {a b x : L} {p : Pens ι L} {R t : ℝ}

lemma clampedObj_diag (D : Deg L ℝ) (p : Pens ι L) (t : ℝ) (a : L) (R : ℝ) (x : L) :
    D.clampedObj p t a a R x = D.pObj p t x - R * d1 x a := by
  rw [clampedObj_eq, add_comm, ← d1_eq]

lemma clampedObj_mem (D : Deg L ℝ) (p : Pens ι L) (t R : ℝ) (hx : x ∈ Icc a b) :
    D.clampedObj p t a b R x = D.pObj p t x := by
  rw [clampedObj_eq, gap_of_le hx.1, gap_of_le hx.2, zero_add, mul_zero, sub_zero]

lemma clamped_diag_pin (D : Deg L ℝ) (p : Pens ι L) (t : ℝ) (a : L) (R : ℝ) :
    D.clamped p t a a R = -((D.penalize p).shift t).pinCost a R R := by
  rw [clamped, pinCost, neg_sub, P_shift, ← P_append]
  have h : D.P ((p.push R a).push R a) (t + R) =
      D.P (p.append (.single (R + R) a)) (t + R) := by
    refine D.P_loss_congr fun _ _ => ?_
    simp [add_mul, add_assoc]
  rw [h, add_comm t]

variable [OrderBot L] [LenZero L]

namespace Feasible
variable (h : D.Feasible) {c : ℝ}
include h

lemma clamped_le_iff :
    D.clamped p t a b R ≤ c ↔ ∀ x, D.Reg x → D.clampedObj p t a b R x ≤ c := by
  simp only [clamped, clampedObj, sub_le_iff_le_add, h.P_le_iff]

lemma clampedObj_le (p : Pens ι L) (t : ℝ) (a b : L) (R : ℝ) (hx : D.Reg x) :
    D.clampedObj p t a b R x ≤ D.clamped p t a b R :=
  h.clamped_le_iff.mp le_rfl x hx

lemma lt_clamped_iff :
    c < D.clamped p t a b R ↔ ∃ x, D.Reg x ∧ c < D.clampedObj p t a b R x := by
  simp [← not_le, h.clamped_le_iff]

lemma antitone_clamped (p : Pens ι L) (t : ℝ) (a b : L) : Antitone (D.clamped p t a b) := by
  intro r s hrs
  refine h.clamped_le_iff.mpr fun x hx => ?_
  refine le_trans ?_ (h.clampedObj_le p t a b r hx)
  rw [clampedObj_eq, clampedObj_eq]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hrs
    (add_nonneg (gap_nonneg ..) (gap_nonneg ..))) _

lemma restrict_le_clamped (ne : ∃ x, D.Reg x ∧ x ∈ Icc a b)
    (p : Pens ι L) (t R : ℝ) :
    (D.restrict (· ∈ Icc a b)).P p t ≤ D.clamped p t a b R := by
  refine (h.P_restrict_le_iff ne).mpr fun x hx hx' => ?_
  rw [← clampedObj_mem D p t R hx']
  exact h.clampedObj_le p t a b R hx

end Feasible

namespace Sortable
variable (h : D.Sortable) (hp : p.Nonneg)
include h hp

omit [OrderBot L] [LenZero L] in
lemma supermod_pObj (t : ℝ) {x y : L} (hx : D.Reg x) (hy : D.Reg y) :
    D.pObj p t x + D.pObj p t y ≤ D.pObj p t (x ⊓ y) + D.pObj p t (x ⊔ y) := by
  simp only [pObj]
  linarith only [h.supermod hx hy, hp.loss_submod x y, congrArg (t * ·) (len_val x y)]

 
lemma clampedObj_bound (ha : D.Reg a) (hb : D.Reg b) (hab : a ≤ b) (t R : ℝ)
    (hx : D.Reg x) :
    D.clampedObj p t a b R x ≤
      D.pObj p t ((a ⊔ x) ⊓ b) +
        (D.clamped p t a a R - D.pObj p t a) +
        (D.clamped p t b b R - D.pObj p t b) := by
  have lower := h.clampedObj_le p t a a R (h.inf ha hx)
  have upper := h.clampedObj_le p t b b R (h.sup hx hb)
  rw [clampedObj_diag, d1_of_le inf_le_left, ← gap_eq] at lower
  have hd : len (x ⊔ b) - len b = gap x b := by rw [gap_eq]; linarith only [len_val x b]
  rw [clampedObj_diag, d1_of_ge le_sup_right, hd] at upper
  have hu := h.supermod_pObj hp t (h.sup ha hx) hb
  rw [sup_assoc, sup_eq_right.mpr (hab.trans le_sup_right)] at hu
  rw [clampedObj_eq]
  linear_combination h.supermod_pObj hp t ha hx + hu + lower + upper

lemma clamped_bound (ha : D.Reg a) (hb : D.Reg b) (hab : a ≤ b) (t R : ℝ) :
    D.clamped p t a b R ≤
      (D.restrict (· ∈ Icc a b)).P p t +
        (D.clamped p t a a R - D.pObj p t a) +
        (D.clamped p t b b R - D.pObj p t b) := by
  refine h.clamped_le_iff.mpr fun _ hx => ?_
  refine (h.clampedObj_bound hp ha hb hab t R hx).trans ?_
  exact add_le_add (add_le_add (h.pObj_le_P_restrict p t (h.inf (h.sup ha hx) hb)
    ⟨le_inf le_sup_left hab, inf_le_right⟩) le_rfl) le_rfl

end Sortable

open scoped DistRank
variable [PseudoMetricSpace L] [DistRank L]

lemma RelativeLaw.tendsto_clamped_diag (h : D.RelativeLaw) (ha : D.Reg a)
    (hp : p.Nonneg) (t : ℝ) :
    Tendsto (D.clamped p t a a) atTop (𝓝 (D.pObj p t a)) := by
  have he : ((D.penalize p).shift t).deg a = D.pObj p t a := by
    simp only [Deg.shift, Deg.plus, deg_penalize, pObj]
    ring
  rw [funext (D.clamped_diag_pin p t a)]
  simpa only [neg_neg, he] using
    (((h.penalize hp).shift t).tendsto_pinCost_diag (x := a) ha).neg

 
lemma RelativeLaw.tendsto_clamped (h : D.RelativeLaw) (ha : D.Reg a) (hb : D.Reg b)
    (hab : a ≤ b) (hp : p.Nonneg) (t : ℝ) :
    Tendsto (D.clamped p t a b) atTop (𝓝 ((D.restrict (· ∈ Icc a b)).P p t)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (h.restrict_le_clamped ⟨a, ha, le_rfl, hab⟩ p t)
    (h.clamped_bound hp ha hb hab t)
  have he {x} (hx : D.Reg x) :
      Tendsto (fun R => D.clamped p t x x R - D.pObj p t x) atTop (𝓝 0) := by
    simpa using (h.tendsto_clamped_diag hx hp t).sub_const (D.pObj p t x)
  simpa only [add_zero] using
    ((he ha).const_add ((D.restrict (· ∈ Icc a b)).P p t)).add (he hb)

lemma Weak.tendsto_clamped (h : D.Weak) (ha : D.Reg a) (hb : D.Reg b)
    (hab : a ≤ b) (hp : p.Nonneg) (t : ℝ) :
    Tendsto (D.clamped p t a b) atTop (𝓝 ((D.restrict (· ∈ Icc a b)).P p t)) :=
  h.relativeLaw.tendsto_clamped ha hb hab hp t

lemma Good.tendsto_clamped (h : D.Good) (ha : D.Reg a) (hb : D.Reg b)
    (hab : a ≤ b) (hp : p.Nonneg) (t : ℝ) :
    Tendsto (D.clamped p t a b) atTop (𝓝 ((D.restrict (· ∈ Icc a b)).P p t)) :=
  h.relativeLaw.tendsto_clamped ha hb hab hp t

lemma ClosedLaw.tendsto_clamped (h : D.ClosedLaw) (ha : D.Reg a) (hb : D.Reg b)
    (hab : a ≤ b) (hp : p.Nonneg) (t : ℝ) :
    Tendsto (D.clamped p t a b) atTop (𝓝 ((D.restrict (· ∈ Icc a b)).P p t)) :=
  h.relativeLaw.tendsto_clamped ha hb hab hp t

end Conjectures.Bsd.SeedC03.Deg

/-! --- SOURCE: OAI.NumberTheory.BSD.RADCOM.Pressure.TensorEst --- -/
namespace Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.Coh Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08 Conjectures.Bsd.RadcomC08Spine
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR MeasureTheory Filter
open scoped NNReal Topology

namespace SLaw
variable (a : SLaw) {f : ℝ → ℝ} {K : ℝ≥0}

lemma lip_shift_integrable (h : LipschitzWith K f) (t : ℝ) :
    Integrable (fun z => f (t + z)) a.μ := by
  refine ((a.integrable.norm.const_mul (K : ℝ)).add (integrable_const ‖f t‖)).mono'
    ((h.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  simpa using (norm_le_norm_sub_add (f (t+z)) (f t)).trans
    (add_le_add_left (h.norm_sub_le (t+z) t) _)

lemma lip_shift_dev (h : LipschitzWith K f) (t x : ℝ) :
    |(∫ z, f (t + z) ∂a.μ) - a.mass * f (t + x)| ≤ K * a.dev x := by
  rw [mass, ← smul_eq_mul, ← integral_const,
    ← integral_sub (a.lip_shift_integrable h t) (integrable_const _), ← Real.norm_eq_abs,
    dev, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((a.dev_int x).const_mul _) (Eventually.of_forall fun z => ?_)
  simpa using h.norm_sub_le (t + z) (t + x)

lemma lip_shift_le (h : LipschitzWith K f) (m : Monotone f) (t u : ℝ) :
    ∫ z, f (t + u + z) ∂a.μ ≤ a.mass * f u + K * a.call (-t) := by
  have int := (a.call_int (-t)).const_mul (K : ℝ)
  rw [mass, ← smul_eq_mul, ← integral_const, call, ← integral_const_mul,
    ← integral_add (integrable_const _) int]
  refine integral_mono (a.lip_shift_integrable h _) ((integrable_const _).add int) fun z => ?_
  change f (t + u + z) ≤ f u + K * max (z - -t) 0
  rcases le_total (z - -t) 0 with l|l
  · rw [max_eq_right l, mul_zero, add_zero]
    exact m (by linarith)
  · have e := h.norm_sub_le (t+u+z) u
    rw [show t+u+z-u = z - -t by ring, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg l] at e
    rw [max_eq_left l]
    linarith [(abs_le.mp e).2]

end SLaw

namespace Deg
variable {L ι : Type*} [ValLat L] [OrderBot L] [LenZero L] [Fintype ι]
  {D : Deg L ℝ}

namespace Feasible
variable (h : D.Feasible) {x : L} (l : ∀ y, D.Reg y → y ≤ x)
include h

lemma integrable_P (a : SLaw) (p : Pens ι L) (t : ℝ) :
    Integrable (fun z => D.P p (t + z)) a.μ := by
  obtain ⟨_,l⟩ := h.host
  exact a.lip_shift_integrable (h.lipschitz_P p l) t

include l

lemma dev_integral_P (a : SLaw) (p : Pens ι L) (t s : ℝ) :
    |(∫ z, D.P p (t + z) ∂a.μ) - a.mass * D.P p (t + s)| ≤ len x * a.dev s := by
  simpa only [Real.coe_toNNReal _ (LenZero.nonneg x)] using
    a.lip_shift_dev (h.lipschitz_P p l) t s

lemma integral_P_le (a : SLaw) (p : Pens ι L) (t u : ℝ) :
    ∫ z, D.P p (t + u + z) ∂a.μ ≤ a.mass * D.P p u + len x * a.call (-t) := by
  simpa only [Real.coe_toNNReal _ (LenZero.nonneg x)] using
    a.lip_shift_le (h.lipschitz_P p l) (h.monotone_P p) t u

end Feasible

lemma Good.tendsto_integral_P_push [MetricSpace L] [DistRank L] [IicComplete L]
    (h : D.Good) (a : SLaw) {p : Pens ι L} (hp : p.Nonneg) (x : L) (t : ℝ) :
    Tendsto (fun w => ∫ z, D.P (p.push w x) (t + z) ∂a.μ) atTop
      (𝓝 (∫ z, (D.restrict (· ≤ x)).P p (t + z) ∂a.μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun _ => (h.feasible.integrable_P ..).aestronglyMeasurable)
    ?_ (h.feasible.integrable_P a p t)
    (Eventually.of_forall fun z => h.closedLaw.tendsto_P_push hp ⟨_,h.bot,bot_le⟩ _)
  filter_upwards [eventually_ge_atTop 0] with w hw
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_of_nonneg (h.P_nonneg ..)]
  exact h.feasible.P_push_le p hw x _

end Deg
end Conjectures.Bsd.SeedC03

end
