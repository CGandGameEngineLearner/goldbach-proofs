import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1FlagTheory.M11Edge

/-!
ShaAV FlagTheory.{1} port part 1/2 (6 new upstream modules).
Self-contained alongside `M01Edge..M11Edge` inside `Conjectures.Bsd.ShaAvImpossibleV1FlagTheory`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1FlagTheory
-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.AreaCat ===
/-!
# Area metric curvature

For bounded pairs the midpoint CN inequality follows by repeated
opposite shifting and sorting, halving the difference range.
The CN quadratic upper bound functional is invariant under the
shifts and decreases on sorting; follow down to a single point.
Then use completeness for the full CN condition.

Uses the `Fold.thin` algorithm. The other application in `Fold`
is for costs on an already-established complete BT geometry.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Topology unitInterval

namespace CN

variable {X : Type*} [MetricSpace X]

/-- Right side of the CN inequality for weight `t` (as a function of test point `z`). -/
def penalty (x y : X) (t : I) (z : X) :=
  (1 - (t : ℝ)) * dist z x ^ 2 + t * dist z y ^ 2 - (1 - (t : ℝ)) * t * dist x y ^ 2

/-- Solution of the CN inequality. -/
def Sol (x y : X) (t : I) (a : X) : Prop := ∀ z, dist z a ^ 2 ≤ penalty x y t z
def Has (x y : X) (t : I) : Prop := ∃ a, Sol x y t a

/-- Upper bound on squared distance between solutions of two CN problems. -/
def mixed (x y : X) (t : I) (u v : X) (s : I) :=
  (1 - (s : ℝ)) * penalty x y t u + s * penalty x y t v - (1 - (s : ℝ)) * s * dist u v ^ 2

lemma mixed_self (x y : X) (t : I) : mixed x y t x y t = 0 := by
  unfold mixed penalty
  rw [dist_self, dist_self, dist_comm y]; ring

lemma mixed_sym (x y : X) (t : I) (u v : X) (s : I) :
    mixed x y t u v s = mixed u v s x y t := by
  unfold mixed penalty
  rw [dist_comm u x, dist_comm u y, dist_comm v x, dist_comm v y]
  ring

lemma mixed_mono {x y x' y' : X} {t t' : I}
    (h : penalty x y t ≤ penalty x' y' t') (u v : X) (s : I) :
    mixed x y t u v s ≤ mixed x' y' t' u v s :=
  sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr s.2.2))
    (mul_le_mul_of_nonneg_left (h _) s.2.1)) le_rfl

lemma mixed_half (x y u v : X) :
    dist x u ≤ √(4 * mixed x y halfTime u v halfTime + dist x y ^ 2 + dist u v ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  simp only [mixed, penalty, coe_halfTime, dist_comm x u]
  linarith [sq_nonneg (dist u y), sq_nonneg (dist v x), sq_nonneg (dist v y)]

lemma cn_penalty {ι : Type*} {l : Filter ι} {x y z : ι → X}
    {t : ι → I} {u v w : X} {s : I}
    (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 v)) (ht : Tendsto t l (𝓝 s))
    (hz : Tendsto z l (𝓝 w)) :
    Tendsto (fun i => penalty (x i) (y i) (t i) (z i)) l (𝓝 (penalty u v s w)) := by
  have h := (continuous_subtype_val.tendsto _).comp ht
  exact (((h.const_sub 1).mul ((hz.dist hx).pow 2)).add
    (h.mul ((hz.dist hy).pow 2))).sub (((h.const_sub 1).mul h).mul ((hx.dist hy).pow 2))

lemma penalty_diag (x z : X) : penalty x x halfTime z = dist z x ^ 2 := by
  rw [penalty, dist_self]; ring

variable {x y : X} {t : I}

/-- Produce a solution in the limit from approximate solutions of approximating
problems. Indeed `mixed` on the approximate solutions (pairs with distance tending
to zero) has asymptotic upper bound zero by comparison with `mixed` for the
approximating problems. Thus Cauchy. -/
lemma approx [CompleteSpace X] {u v p q : ℕ → X} {s : ℕ → I}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) (hs : Tendsto s atTop (𝓝 t))
    (he : Tendsto (fun n => dist (p n) (q n)) atTop (𝓝 0))
    (h : ∀ n, penalty (p n) (q n) halfTime ≤ penalty (u n) (v n) (s n)) :
    Has x y t := by
  have hp : CauchySeq p := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    let l := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)
    have i : Tendsto Prod.fst l atTop := tendsto_fst
    have j : Tendsto Prod.snd l atTop := tendsto_snd
    have r := (continuous_subtype_val.tendsto _).comp (hs.comp j)
    have g : Tendsto (fun n : ℕ × ℕ => mixed (u n.1) (v n.1) (s n.1)
        (u n.2) (v n.2) (s n.2)) l (𝓝 (mixed x y t x y t)) :=
      (((r.const_sub 1).mul (cn_penalty (hu.comp i) (hv.comp i) (hs.comp i) (hu.comp j))).add
        (r.mul (cn_penalty (hu.comp i) (hv.comp i) (hs.comp i) (hv.comp j)))).sub
        (((r.const_sub 1).mul r).mul (((hu.dist hv).comp j).pow 2))
    have k := (((g.const_mul 4).add ((he.comp i).pow 2)).add ((he.comp j).pow 2)).sqrt
    rw [mixed_self, mul_zero, zero_pow (by decide), zero_add, zero_add, Real.sqrt_zero] at k
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) k
    apply (mixed_half _ (q n.1) _ (q n.2)).trans
    apply Real.sqrt_le_sqrt (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left _ (by norm_num)) le_rfl) le_rfl)
    apply (mixed_mono (h n.1) ..).trans
    rw [mixed_sym, mixed_sym (u _)]
    exact mixed_mono (h n.2) ..
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hp
  refine ⟨a, fun z => ?_⟩
  rw [← penalty_diag]
  exact le_of_tendsto_of_tendsto'
    (cn_penalty ha (ha.congr_dist he) tendsto_const_nhds tendsto_const_nhds)
    (cn_penalty hu hv hs tendsto_const_nhds) fun n => h n z

lemma stable [CompleteSpace X] {ι : Type*} [TopologicalSpace ι]
    [FirstCountableTopology ι] {u v : ι → X} {s : ι → I}
    (hu : Continuous u) (hv : Continuous v) (hs : Continuous s) :
    IsClosed {i | Has (u i) (v i) (s i)} := by
  rw [isClosed_iff_frequently]
  intro i hi
  obtain ⟨f, hf, h⟩ := exists_seq_forall_of_frequently hi
  choose p hp using (show ∀ n, Has (u (f n)) (v (f n)) (s (f n)) from h)
  exact approx (p := p) (q := p) ((hu.tendsto _).comp hf) ((hv.tendsto _).comp hf)
    ((hs.tendsto _).comp hf) (by simp) fun n z => (penalty_diag ..).le.trans (hp n z)

lemma Sol.left {a : X} (ha : Sol x y t a) :
    dist x a = t * dist x y := by
  have h : dist x a ≤ t * dist x y := le_of_sq_le_sq (by
    apply (ha x).trans_eq; rw [penalty, dist_self]; ring)
    (mul_nonneg t.2.1 dist_nonneg)
  have k : dist y a ≤ (1 - (t : ℝ)) * dist x y := le_of_sq_le_sq (by
    apply (ha y).trans_eq; rw [penalty, dist_self, dist_comm]; ring)
    (mul_nonneg (sub_nonneg.mpr t.2.2) dist_nonneg)
  linarith [dist_triangle_right x y a]

/-- Midpoint solutions suffice: use stability and midpoint induction. -/
lemma of_mid [CompleteSpace X] (m : ∀ x y : X, Has x y halfTime) : Space X := by
  refine ⟨fun x y t => show Has x y t from halfTime_induction _ (stable
    continuous_const continuous_const continuous_id) ⟨x, fun _ => by simp [penalty]⟩
    ⟨y, fun _ => by simp [penalty]⟩ ?_ t⟩
  rintro s u ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨c, hc⟩ := m a b
  have h : (dist x a - dist x b) ^ 2 ≤ dist a b ^ 2 := by
    rw [← sq_abs]
    gcongr
    rw [dist_comm x a, dist_comm x b]
    exact abs_dist_sub_le ..
  rw [ha.left, hb.left] at h
  refine ⟨c, fun z => (hc z).trans ?_⟩
  have i := ha z
  have j := hb z
  simp only [penalty, Set.Icc.coe_convexComb, coe_halfTime, id_eq] at h i j ⊢
  linarith

end CN

namespace AreaMetric
open CN

variable {X : Type*} [ShiftLat X] [MetricSpace X]
    (H : AreaMetric X)

include H

lemma penalty_sort (x y : X) :
    penalty (x ⊓ y) (x ⊔ y) halfTime ≤ penalty x y halfTime := by
  intro z
  have h := H.sort z z x y
  rw [inf_idem, sup_idem] at h
  rw [penalty, penalty, coe_halfTime, H.diagonal]
  linarith

lemma penalty_shift (x y : X) (s : ℝ) :
    penalty (shift x s) (shift y (-s)) halfTime = penalty x y halfTime := by
  funext z
  rw [penalty, penalty, dist_comm z, dist_comm z (shift ..), dist_comm z x, dist_comm z y,
    H.axial, H.axial, H.axial, dist_comm x (shift ..), H.axial, len_shift, dist_comm y x,
    coe_halfTime]
  ring

lemma penalty_run (l) (p : X × X) :
    penalty (Fold.run l p).1 (Fold.run l p).2 halfTime ≤ penalty p.1 p.2 halfTime := by
  induction l with
  | nil => exact le_rfl
  | cons r _ ih => exact (H.penalty_sort _ _).trans ((H.penalty_shift _ _ r).trans_le ih)

lemma dist_chain_le {x y z : X} (h : x ≤ y) (g : y ≤ z) :
    dist x y ≤ dist x z := by
  have w := H.sort x y z y
  rw [inf_eq_left.mpr h, inf_eq_right.mpr g, dist_self] at w
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  linarith [sq_nonneg (dist (x ⊔ y) (z ⊔ y))]

variable [CompleteSpace X]

private lemma bounded_mid {x y : X} (hx : Capped x) (hy : Capped y) :
    Has x y halfTime := by
  obtain ⟨l, e⟩ := Fold.thin hx hy (fun _ _ _ hr h k =>
    (H.dist_chain_le h k).trans_eq (by rw [dist_comm, H.dist_moved, abs_of_nonneg hr]))
  exact approx (p := fun n => (Fold.run (l n) (x, y)).1) (q := fun n => (Fold.run (l n) (x, y)).2)
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds e
    (fun n => H.penalty_run (l n) (x, y))

lemma comparison : Space X := by
  apply of_mid
  intro x y
  apply closure_minimal (t := {p : X × X | Has p.1 p.2 halfTime}) _
    (stable continuous_fst continuous_snd continuous_const) (H.dense.prod H.dense (x, y))
  exact fun _ h => H.bounded_mid h.1 h.2

/-- Complete area metric gives BT. -/
abbrev bt : BT X where
  toShiftLat := inferInstance
  comparison := H.comparison
  complete := inferInstance
  dist_sq_shift := H.axial
  dist_sq_sort := H.sort
  tight := H.dense

end AreaMetric

end OAI.NumberTheory.HeckeWeil.AR
end
end
-- === END OAI.NumberTheory.HeckeWeil.AR.AreaCat ===


-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.Extended ===
section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Shifted lattice with compatible extended directed gap. -/
class ELat (X : Type*) extends Lattice X where
  eGap : X → X → ℝ≥0∞
  move : X → ℝ → X
  mass : ℝ
  mass_nonneg : 0 ≤ mass
  eGap_zero {x y} : eGap x y = 0 ↔ x ≤ y
  eGap_chain {x y z} : x ≤ y → y ≤ z → eGap z x = eGap z y + eGap y x
  eGap_inf (x y) : eGap x (x ⊓ y) = eGap x y
  eGap_sup (x y) : eGap (x ⊔ y) y = eGap x y
  move_zero (x) : move x 0 = x
  move_move (x s t) : move (move x s) t = move x (s + t)
  monotone_move (x) : Monotone (move x)
  eGap_move (x y s) : eGap (move x s) (move y s) = eGap x y
  eGap_move_self (x) {s} : 0 ≤ s → eGap (move x s) x = ENNReal.ofReal (mass * s)
export ELat (eGap move)

namespace ELat

variable {X : Type*} [ELat X]

def eCall (x y : X) (s : ℝ) : ℝ≥0∞ := eGap y (move x s)

def eD1 (x y : X) : ℝ≥0∞ := eGap x y + eGap y x

def eDsq (x y : X) : ℝ≥0∞ :=
  2 * ∫⁻ s in Ioi 0, eCall x y s + eCall y x s

def eD (x y : X) : ℝ≥0∞ := eDsq x y ^ (2⁻¹ : ℝ)

/-- Sequential completeness of the quadratic metric. -/
class Full (X : Type*) [ELat X] : Prop where
  complete (u : ℕ → X)
    (h : Tendsto (fun p : ℕ × ℕ => eD (u p.1) (u p.2)) atTop (𝓝 0)) :
    ∃ x, Tendsto (fun n => eD (u n) x) atTop (𝓝 0)

/-- Stronger but elementary condition. -/
def Full1 (X : Type*) [ELat X] : Prop :=
  ∀ u : ℕ → X, Tendsto (fun p : ℕ × ℕ => eD1 (u p.1) (u p.2)) atTop (𝓝 0) →
    ∃ x, Tendsto (fun n => eD1 (u n) x) atTop (𝓝 0)

/-- Finite-distance component. -/
structure Part (o : X) where
  val : X
  near : eD val o < ⊤
lemma Part.ext {o : X} {a b : Part o} (h : a.val = b.val) : a = b := by cases a; cases b; cases h; rfl
instance (o : X) : CoeOut (Part o) X := ⟨Part.val⟩

end OAI.NumberTheory.HeckeWeil.AR.ELat
end
end
-- === END OAI.NumberTheory.HeckeWeil.AR.Extended ===


-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.EGap ===
/-!
# Extended gaps and distance

Elementary arithmetic on an `ELat`, like `Gap` and `Shift` for ordinary gaps.
Also symmetry of distance and zero on the diagonal; next `ExtendedAPI`.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

namespace ELat
open scoped ENNReal

variable {X : Type*} [ELat X]

lemma eGap_self (x : X) : eGap x x = 0 := eGap_zero.mpr le_rfl

lemma eGap_mono_left {x y : X} (h : x ≤ y) (z : X) : eGap x z ≤ eGap y z := by
  rw [← eGap_sup x, ← eGap_sup y, eGap_chain le_sup_right (sup_le_sup h le_rfl)]
  exact le_add_self

lemma eGap_anti_right (x : X) {y z : X} (h : y ≤ z) : eGap x z ≤ eGap x y := by
  rw [← eGap_inf x, ← eGap_inf x y, eGap_chain (inf_le_inf le_rfl h) inf_le_left]
  exact le_self_add

lemma eGap_mono {x y z w : X} (hx : x ≤ y) (hz : w ≤ z) : eGap x z ≤ eGap y w :=
  (eGap_mono_left hx z).trans (eGap_anti_right y hz)

lemma eGap_triangle (x y z : X) : eGap x z ≤ eGap x y + eGap y z := by
  calc
    _ ≤ eGap x (x ⊓ y ⊓ z) := eGap_anti_right _ inf_le_right
    _ = eGap x y + eGap (x ⊓ y) z := by
      rw [eGap_chain (show x ⊓ y ⊓ z ≤ x ⊓ y from inf_le_left) inf_le_left,
        eGap_inf, eGap_inf]
    _ ≤ _ := add_le_add le_rfl (eGap_mono_left inf_le_right _)

lemma eGap_inf_right_le (x y z : X) : eGap (x ⊓ z) (y ⊓ z) ≤ eGap x y := by
  rw [← eGap_inf]
  have : x ⊓ z ⊓ (y ⊓ z) = x ⊓ z ⊓ y := by
    rw [inf_comm y, ← inf_assoc, inf_right_idem]
  rw [this, eGap_inf]
  exact eGap_mono_left inf_le_left _

lemma eGap_sup_right_le (x y z : X) : eGap (x ⊔ z) (y ⊔ z) ≤ eGap x y := by
  rw [← eGap_sup, sup_assoc, sup_comm y, sup_left_idem, eGap_sup]
  exact eGap_anti_right _ le_sup_right

lemma eD1_comm (x y : X) : eD1 x y = eD1 y x := add_comm ..

lemma eD1_self (x : X) : eD1 x x = 0 := by simp [eD1, eGap_self]

lemma eD1_zero {x y : X} : eD1 x y = 0 ↔ x = y := by
  simp [eD1, eGap_zero, ← le_antisymm_iff]

lemma eGap_le_eD1 (x y : X) : eGap x y ≤ eD1 x y := le_self_add

lemma eD1_triangle (x y z : X) : eD1 x z ≤ eD1 x y + eD1 y z := by
  unfold eD1
  refine (add_le_add (eGap_triangle x y z) (eGap_triangle z y x)).trans ?_
  exact le_of_eq (by ac_rfl)

lemma move_le_move_iff {x y : X} {s : ℝ} : move x s ≤ move y s ↔ x ≤ y := by
  rw [← eGap_zero, eGap_move, eGap_zero]

lemma move_mono (s : ℝ) : Monotone (fun x : X => move x s) :=
  fun _ _ h => move_le_move_iff.mpr h

lemma move_move_neg (x : X) (s : ℝ) : move (move x s) (-s) = x := by
  rw [move_move, add_neg_cancel, move_zero]

lemma move_neg_move (x : X) (s : ℝ) : move (move x (-s)) s = x := by
  rw [move_move, neg_add_cancel, move_zero]

def moveIso (s : ℝ) : X ≃o X where
  toFun x := move x s
  invFun x := move x (-s)
  left_inv _ := move_move_neg ..
  right_inv _ := move_neg_move ..
  map_rel_iff' := move_le_move_iff

lemma move_inf (x y : X) (s : ℝ) : move (x ⊓ y) s = move x s ⊓ move y s :=
  (moveIso s).map_inf ..

lemma move_sup (x y : X) (s : ℝ) : move (x ⊔ y) s = move x s ⊔ move y s :=
  (moveIso s).map_sup ..

lemma eGap_move_left (x y : X) (s : ℝ) :
    eGap (move x s) y = eGap x (move y (-s)) := by
  rw [← eGap_move _ _ (-s), move_move_neg]

lemma eGap_move_self_eq (x : X) (s : ℝ) :
    eGap (move x s) x = ENNReal.ofReal (mass X * s) := by
  rcases le_total 0 s with hs | hs
  · exact eGap_move_self x hs
  · rw [ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos mass_nonneg hs), eGap_zero]
    exact (monotone_move x hs).trans_eq (move_zero x)

lemma antitone_eCall (x y : X) : Antitone (eCall x y) :=
  fun _ _ h => eGap_anti_right _ (monotone_move x h)

open MeasureTheory Set

lemma eD_comm (x y : X) : eD x y = eD y x := by
  unfold eD eDsq
  simp_rw [add_comm (eCall x y _)]

lemma eD_self (x : X) : eD x x = 0 := by
  have hzero : ∀ᵐ s ∂(volume.restrict (Ioi 0)), eCall x x s + eCall x x s = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h : x ≤ move x s := (move_zero x).symm.trans_le (monotone_move x (le_of_lt hs))
    simp [eCall, eGap_zero.mpr h]
  simp [eD, eDsq, lintegral_congr_ae hzero]

lemma sq_eD (x y : X) : eD x y ^ 2 = eDsq x y := by
  rw [eD, ← ENNReal.rpow_mul_natCast]
  norm_num

end OAI.NumberTheory.HeckeWeil.AR.ELat
end
end
-- === END OAI.NumberTheory.HeckeWeil.AR.EGap ===


-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.ExtendedAPI ===
/-!
# Extended-distance lattices: interfaces

Assuming `ExtendedAPI`, in particular we have:

* extended metric theory (`ELat.Theory`);
* finite-distance components `Part o` as BT spaces under `Full X`, including
  compatibility lemmas in `Part` (`PartSpec`).

Proof in `ExtendedProof`, using the area metric construction.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

universe u
open Filter Set
open scoped Topology ENNReal

namespace ELat

/-- Metric theory. -/
class Theory (X : Type*) [ELat X] : Prop where
  eD_triangle (x y z : X) : eD x z ≤ eD x y + eD y z
  eD_zero {x y : X} : eD x y = 0 ↔ x = y
  eD1_le {x y : X} (h : eD x y < ⊤) :
    eD1 x y ≤ ENNReal.ofReal (Real.sqrt (mass X)) * eD x y
  eD_inf_right_le (x y z : X) : eD (x ⊓ z) (y ⊓ z) ≤ eD x y
  eD_sup_right_le (x y z : X) : eD (x ⊔ z) (y ⊔ z) ≤ eD x y
  eD_move (x y : X) (s : ℝ) : eD (move x s) (move y s) = eD x y
  eD_move_self (x : X) (s : ℝ) :
    eD (move x s) x = ENNReal.ofReal (Real.sqrt (mass X) * |s|)
  continuous_eCall (x y : X) : Continuous (eCall x y)
  /-- A comparison via both oriented calls (rescaling allowed). -/
  eD_le_of_calls {x y z w : X} {c : ℝ} (hc : 0 < c)
      (h₁ : ∀ s : ℝ, 0 < s → eCall x y (c * s) ≤ ENNReal.ofReal c * eCall z w s)
      (h₂ : ∀ s : ℝ, 0 < s → eCall y x (c * s) ≤ ENNReal.ofReal c * eCall w z s) :
    eD x y ≤ ENNReal.ofReal c * eD z w
  eD_le_liminf {u v : ℕ → X} {x y : X}
      (hu : Tendsto (fun n => eD1 (u n) x) atTop (𝓝 0))
      (hv : Tendsto (fun n => eD1 (v n) y) atTop (𝓝 0)) :
    eD x y ≤ liminf (fun n => eD (u n) (v n)) atTop
  full_of_full1 : Full1 X → Full X

export Theory (eD_triangle eD_zero eD1_le eD_inf_right_le eD_sup_right_le
  eD_move eD_move_self continuous_eCall eD_le_of_calls eD_le_liminf full_of_full1)

variable {X : Type*} [ELat X]

structure PartSpec (o : X) [BT (Part o)] : Prop where
  le_iff_val {x y : Part o} : x ≤ y ↔ x.val ≤ y.val
  val_inf (x y : Part o) : (x ⊓ y).val = x.val ⊓ y.val
  val_sup (x y : Part o) : (x ⊔ y).val = x.val ⊔ y.val
  val_zero : (0 : Part o).val = o
  val_shift (x : Part o) (s : ℝ) : (shift x s).val = move x.val s
  rate : AR.rate (Part o) = mass X
  eGap_val (x y : Part o) : eGap x.val y.val = ENNReal.ofReal (gap x y)
  eD_val (x y : Part o) : eD x.val y.val = edist x y

end ELat

open ELat in
/-- Extended distances and geometry on components. -/
class ExtendedAPI : Prop where
  theory (X : Type u) [ELat X] : Theory X
  geometry {X : Type u} [ELat X] [Full X] (o : X) : ∃ _ : BT (Part o), PartSpec o

instance instExtendedAPITheory {X : Type u} [ELat X] [ExtendedAPI.{u}] : ELat.Theory X := ExtendedAPI.theory X

namespace ELat.Part

variable [ExtendedAPI.{u}] {X : Type u} [ELat X] [Full X] {o : X}

instance : BT (Part o) := (ExtendedAPI.geometry o).choose

lemma spec (o : X) : PartSpec o := (ExtendedAPI.geometry o).choose_spec

lemma le_iff_val {x y : Part o} : x ≤ y ↔ x.val ≤ y.val := (spec o).le_iff_val

lemma val_inf (x y : Part o) : (x ⊓ y).val = x.val ⊓ y.val := (spec o).val_inf ..

lemma val_sup (x y : Part o) : (x ⊔ y).val = x.val ⊔ y.val := (spec o).val_sup ..

lemma val_zero : (0 : Part o).val = o := (spec o).val_zero

lemma val_shift (x : Part o) (s : ℝ) : (shift x s).val = move x.val s :=
  (spec o).val_shift ..

lemma val_anchor (o : X) (s : ℝ) : (anchor s : Part o).val = move o s := by
  simp [anchor, val_shift, val_zero]

lemma rate_part (o : X) : rate (Part o) = mass X := (spec o).rate

lemma eGap_val (x y : Part o) : eGap x.val y.val = ENNReal.ofReal (gap x y) :=
  (spec o).eGap_val ..

lemma eD_val (x y : Part o) : eD x.val y.val = edist x y := (spec o).eD_val ..

end ELat.Part

namespace ELat

variable (X : Type*) [ELat X] [Theory X]

/-- To make an instance if desired on a concrete type. -/
abbrev emetric : EMetricSpace X where
  edist := eD
  edist_self := eD_self
  edist_comm := eD_comm
  edist_triangle := eD_triangle
  eq_of_edist_eq_zero := eD_zero.mp

end OAI.NumberTheory.HeckeWeil.AR.ELat
end
end
-- === END OAI.NumberTheory.HeckeWeil.AR.ExtendedAPI ===


-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.ECall ===
/-!
# Extended calls define a distance

Steps toward `ExtendedAPI`, in particular the extended metric (triangle by
splitting strikes in proportion to distances) and lower semicontinuity in `eD1`.
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ELat.Raw

variable {X : Type*} [ELat X]

lemma eD1_move (x y : X) (s : ℝ) : eD1 (move x s) (move y s) = eD1 x y := by
  rw [eD1, eD1, eGap_move, eGap_move]

lemma gap_shift (x : X) (s t : ℝ) :
    eGap (move x s) (move x t) = ENNReal.ofReal (mass X * (s - t)) := by
  rw [← eGap_move _ _ (-t), move_move_neg, move_move, eGap_move_self_eq, sub_eq_add_neg]

lemma eCall_triangle (x y z : X) (s t : ℝ) :
    eCall x z (s + t) ≤ eCall x y s + eCall y z t := by
  rw [eCall, eCall, add_comm (eGap y _), ← move_move, ← eGap_move y _ t]
  exact eGap_triangle ..

lemma eGap_change (x y z w : X) :
    eGap x y ≤ eGap z w + (eD1 x z + eD1 y w) := by
  apply (eGap_triangle x z y).trans
  rw [add_left_comm, eD1_comm y w]
  exact add_le_add (eGap_le_eD1 ..)
    ((eGap_triangle ..).trans (add_le_add le_rfl (eGap_le_eD1 ..)))

section
variable {ι : Type*} {l : Filter ι} {u v : ι → X} {x y : X}

lemma tendsto_eGap (hu : Tendsto (fun i => eD1 (u i) x) l (𝓝 0))
    (hv : Tendsto (fun i => eD1 (v i) y) l (𝓝 0)) :
    Tendsto (fun i => eGap (u i) (v i)) l (𝓝 (eGap x y)) := by
  have h := hu.add hv
  rw [zero_add] at h
  have k := h.const_add (eGap x y)
  have k' := ENNReal.Tendsto.sub (tendsto_const_nhds (x := eGap x y)) h (by simp)
  rw [add_zero] at k; rw [tsub_zero] at k'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le k' k (fun i => ?_) (fun _ => eGap_change ..)
  rw [eD1_comm, eD1_comm (v _)]
  exact tsub_le_iff_right.mpr (eGap_change ..)

lemma tendsto_eCall (hu : Tendsto (fun i => eD1 (u i) x) l (𝓝 0))
    (hv : Tendsto (fun i => eD1 (v i) y) l (𝓝 0)) (s : ℝ) :
    Tendsto (fun i => eCall (u i) (v i) s) l (𝓝 (eCall x y s)) :=
  tendsto_eGap hv (by simpa only [eD1_move])

lemma eCall_cont (x y : X) : Continuous (eCall x y) := by
  refine continuous_iff_continuousAt.mpr fun s => tendsto_eGap (by simp [eD1_self]) ?_
  have h : Continuous (fun t => eD1 (move x t) (move x s)) := by
    simp only [eD1, gap_shift]
    have := ENNReal.continuous_ofReal
    exact (this.comp (continuous_const.mul (continuous_id.sub continuous_const))).add
      (this.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  simpa only [eD1_self] using h.tendsto s
end

lemma eCall_bound (x y : X) (s : ℝ) :
    eCall x y s * ENNReal.ofReal s ≤ eD x y ^ 2 := by
  rw [sq_eD, eDsq]
  apply le_trans _ (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  rw [show ENNReal.ofReal s = volume (Ioc 0 s) by simp, ← setLIntegral_const]
  exact le_trans (setLIntegral_mono' measurableSet_Ioc fun _ ht =>
    (antitone_eCall x y ht.2).trans le_self_add) (lintegral_mono_set Ioc_subset_Ioi_self)

lemma eGap_lt {x y : X} (h : eD x y < ⊤) : eGap y x < ⊤ := by
  apply (eGap_triangle y (move x 1) x).trans_lt
  rw [eGap_move_self_eq, ENNReal.add_lt_top]
  refine ⟨?_, ENNReal.ofReal_lt_top⟩
  simpa only [ENNReal.ofReal_one, mul_one, eCall] using
    (eCall_bound x y 1).trans_lt (ENNReal.pow_lt_top h)

lemma le_of_zero {x y : X} (h : eD x y = 0) : y ≤ x := by
  have k (s : ℝ) (hs : 0 < s) : eCall x y s ≤ 0 := by
    have g := eCall_bound x y s
    simpa [h, hs.not_ge] using g
  have g := le_of_tendsto (((eCall_cont x y).tendsto 0).mono_left (nhdsWithin_le_nhds
    (s := Ioi 0))) (eventually_nhdsWithin_of_forall k)
  simpa [eCall, move_zero, eGap_zero] using g

lemma zero_iff {x y : X} : eD x y = 0 ↔ x = y :=
  ⟨fun h => le_antisymm (le_of_zero ((eD_comm y x).trans h)) (le_of_zero h), by rintro rfl; simp [eD_self]⟩

def density (x y : X) (s : ℝ) := 2 * (eCall x y s + eCall y x s)

lemma measurable_density (x y : X) : Measurable (density x y) :=
  measurable_const.mul ((eCall_cont ..).measurable.add (eCall_cont ..).measurable)

lemma sq_density (x y : X) : eD x y ^ 2 = ∫⁻ s in Ioi 0, density x y s := by
  rw [sq_eD, eDsq]
  exact (lintegral_const_mul _ ((eCall_cont ..).measurable.add (eCall_cont ..).measurable)).symm

lemma sq_scaled (x y : X) {a : ℝ} (ha : 0 < a) :
    eD x y ^ 2 = ENNReal.ofReal a * ∫⁻ s in Ioi 0, density x y (a * s) := by
  rw [sq_density]
  conv_lhs => rw [← Real.smul_map_volume_mul_left ha.ne']
  rw [abs_of_pos ha, Measure.restrict_smul, lintegral_smul_measure,
    setLIntegral_map (g := fun s => a * s) measurableSet_Ioi (measurable_density ..)
      (by fun_prop),
    show (fun s => a * s) ⁻¹' Ioi 0 = Ioi 0 from Set.ext fun _ => mul_pos_iff_of_pos_left ha]
  rfl

/-- After rescaling the integration variable by the distance,
the density integrates to the distance itself. -/
lemma scaled_eq {x y : X} {a : ℝ} (ha : 0 < a) (he : ENNReal.ofReal a = eD x y) :
    ∫⁻ s in Ioi 0, density x y (a * s) = eD x y := by
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top).mp
  rw [← sq_scaled x y ha, he, sq]

lemma density_triangle (x y z : X) (s t : ℝ) :
    density x z (s + t) ≤ density x y s + density y z t := by
  rw [density, density, density, ← mul_add, add_add_add_comm]
  apply mul_le_mul_right
  apply add_le_add (eCall_triangle ..)
  rw [add_comm s, add_comm (eCall y x s)]
  exact eCall_triangle ..

lemma triangle (x y z : X) : eD x z ≤ eD x y + eD y z := by
  rcases eq_or_ne x y with rfl | hx
  · simp
  rcases eq_or_ne y z with rfl | hy
  · simp
  rcases eq_or_ne (eD x y) ⊤ with h | h
  · simp [h]
  rcases eq_or_ne (eD y z) ⊤ with k | k
  · simp [k]
  let a := (eD x y).toReal
  let b := (eD y z).toReal
  have ha : 0 < a := ENNReal.toReal_pos (mt zero_iff.mp hx) h
  have hb : 0 < b := ENNReal.toReal_pos (mt zero_iff.mp hy) k
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).mp
  rw [sq_scaled x z (add_pos ha hb), ENNReal.ofReal_add ha.le hb.le,
    ENNReal.ofReal_toReal h, ENNReal.ofReal_toReal k, sq]
  apply mul_le_mul_right
  rw [← scaled_eq ha (ENNReal.ofReal_toReal h), ← scaled_eq hb (ENNReal.ofReal_toReal k),
    ← lintegral_add_left (f := fun s => density x y (a * s))
      ((measurable_density ..).comp (measurable_const.mul measurable_id'))]
  exact lintegral_mono fun s => by simp only [add_mul]; exact density_triangle ..

lemma compare {x y z w : X} {c : ℝ} (hc : 0 < c)
    (h₁ : ∀ s : ℝ, 0 < s → eCall x y (c * s) ≤ ENNReal.ofReal c * eCall z w s)
    (h₂ : ∀ s : ℝ, 0 < s → eCall y x (c * s) ≤ ENNReal.ofReal c * eCall w z s) :
    eD x y ≤ ENNReal.ofReal c * eD z w := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).mp
  rw [sq_scaled x y hc, mul_pow, sq_density, sq, mul_assoc,
    ← lintegral_const_mul _ (measurable_density ..)]
  apply mul_le_mul_right
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  simp only [density]
  rw [mul_left_comm (ENNReal.ofReal _), mul_add (ENNReal.ofReal _)]
  exact mul_le_mul_right (add_le_add (h₁ s hs) (h₂ s hs)) _

lemma liminf_bound {u v : ℕ → X} {x y : X}
    (hu : Tendsto (fun n => eD1 (u n) x) atTop (𝓝 0))
    (hv : Tendsto (fun n => eD1 (v n) y) atTop (𝓝 0)) :
    eD x y ≤ liminf (fun n => eD (u n) (v n)) atTop := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).mp
  have mono : Monotone (fun a : ℝ≥0∞ => a ^ 2) := fun _ _ h => pow_le_pow_left₀ bot_le h _
  rw [mono.map_liminf_of_continuousAt _ ((ENNReal.continuous_pow 2).continuousAt)]
  simp only [Function.comp_def, sq_density]
  refine le_trans ?_ (lintegral_liminf_le fun i => measurable_density ..)
  refine lintegral_mono fun s => ge_of_eq (Tendsto.liminf_eq ?_)
  exact ((ENNReal.continuous_const_mul (by simp)).tendsto _).comp
    ((tendsto_eCall hu hv s).add (tendsto_eCall hv hu s))

end OAI.NumberTheory.HeckeWeil.AR.ELat.Raw
end
end
-- === END OAI.NumberTheory.HeckeWeil.AR.ECall ===


-- === BEGIN OAI.NumberTheory.HeckeWeil.AR.ExtendedProof ===
/-!
# Extended distance geometry

Proof of ExtendedAPI. See ECall for extended-distance estimates;
we pass to components, then apply Area and AreaCat.

We use local *concrete* instances on components, whereas the final API via
`ExtendedAPI` uses choice (the desired compatibility results are made available
as lemmas).
-/

section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ELat.Raw

variable {X : Type*} [ELat X]

lemma compare' (x y z w : X)
    (h : ∀ s, 0 ≤ s → eCall x y s ≤ eCall z w s)
    (k : ∀ s, 0 ≤ s → eCall y x s ≤ eCall w z s) :
    eD x y ≤ eD z w := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).mp
  rw [sq_density, sq_density]
  exact setLIntegral_mono' measurableSet_Ioi fun s hs =>
    mul_le_mul_right (add_le_add (h s (le_of_lt hs)) (k s (le_of_lt hs))) _

lemma self_le_move (x : X) {s : ℝ} (hs : 0 ≤ s) : x ≤ move x s :=
  (move_zero _).symm.trans_le (monotone_move _ hs)

lemma inf_le (x y z : X) : eD (x ⊓ z) (y ⊓ z) ≤ eD x y := by
  apply compare' <;> intro s hs <;> rw [eCall, eCall, move_inf] <;>
    exact (eGap_anti_right _ (inf_le_inf le_rfl (self_le_move z hs))).trans (eGap_inf_right_le ..)

lemma sup_le' (x y z : X) : eD (x ⊔ z) (y ⊔ z) ≤ eD x y := by
  apply compare' <;> intro s hs <;> rw [eCall, eCall, move_sup] <;>
    exact (eGap_anti_right _ (sup_le_sup le_rfl (self_le_move z hs))).trans (eGap_sup_right_le ..)

lemma move_both (x y : X) (t : ℝ) : eD (move x t) (move y t) = eD x y := by
  have h (x y : X) (s : ℝ) : eCall (move x t) (move y t) s = eCall x y s := by
    rw [eCall, eCall, move_move, add_comm, ← move_move, eGap_move]
  simp only [eD, eDsq, h]

lemma near_move_pos (x : X) {t : ℝ} (ht : 0 ≤ t) : eD x (move x t) < ⊤ := by
  let c := eGap (move x t) x
  have hc : c < ⊤ := (eGap_move_self_eq x t).trans_lt ENNReal.ofReal_lt_top
  classical
  let f := (Ioc 0 t).indicator (fun _ => c)
  have k : ∫⁻ s, f s < ⊤ := by
    rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_lt_top hc ENNReal.ofReal_lt_top
  suffices h : eD x (move x t) ^ 2 < ⊤ by
    by_contra! g
    simp [top_unique g] at h
  rw [sq_eD, eDsq]
  apply ENNReal.mul_lt_top (by simp)
  refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (setLIntegral_le_lintegral (Ioi 0) _) k)
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  simp only [eCall, eGap_zero.mpr ((self_le_move x ht).trans
    (self_le_move _ (le_of_lt hs))), add_zero]
  rcases le_total s t with h | h
  · rw [show f s = c from Set.indicator_of_mem (show s ∈ Ioc 0 t from ⟨hs, h⟩) _]
    exact eGap_anti_right _ (self_le_move x (le_of_lt hs))
  · rw [eGap_zero.mpr (monotone_move x h)]
    exact bot_le

lemma near_move (x : X) (s : ℝ) : eD (move x s) x < ⊤ := by
  rcases le_total 0 s with h | h
  · rw [eD_comm]
    exact near_move_pos x h
  · rw [← move_both _ _ (-s), move_move_neg]
    exact near_move_pos x (neg_nonneg.mpr h)

lemma trans {x y z : X} (h : eD x y < ⊤) (k : eD y z < ⊤) : eD x z < ⊤ :=
  (triangle x y z).trans_lt (ENNReal.add_lt_top.mpr ⟨h, k⟩)

/-! ## Finite-distance components -/

variable {o : X}

lemma near (x y : Part o) : eD x.val y.val < ⊤ :=
  trans x.near ((eD_comm ..).trans_lt y.near)

lemma val_inj : Function.Injective (Part.val (o := o)) := fun a b h => by cases a; cases b; cases h; rfl

local instance metric : MetricSpace (Part o) where
  dist x y := (eD x.val y.val).toReal
  dist_self x := by simp [eD_self]
  dist_comm x y := by rw [eD_comm]
  dist_triangle x y z := by
    rw [← ENNReal.toReal_add (near ..).ne (near ..).ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(near ..).ne, (near ..).ne⟩) (triangle ..)
  edist x y := eD x.val y.val
  edist_dist x y := (ENNReal.ofReal_toReal (near ..).ne).symm
  eq_of_dist_eq_zero h := val_inj (zero_iff.mp ((ENNReal.toReal_eq_zero_iff ..).mp h
    |>.resolve_right (near ..).ne))

lemma ed (x y : Part o) : ENNReal.ofReal (dist x y) = eD x.val y.val :=
  ENNReal.ofReal_toReal (near ..).ne

local instance : Zero (Part o) := ⟨⟨o, by simp [eD_self]⟩⟩

local instance : LE (Part o) := ⟨fun x y => x.val ≤ y.val⟩
local instance : LT (Part o) := ⟨fun x y => x.val < y.val⟩

local instance : Min (Part o) := ⟨fun x y => ⟨x.val ⊓ y.val, by
  refine trans ?_ y.near
  simpa using (inf_le x.val y.val y.val).trans_lt (near ..)⟩⟩
local instance : Max (Part o) := ⟨fun x y => ⟨x.val ⊔ y.val, by
  refine trans ?_ y.near
  simpa using (sup_le' x.val y.val y.val).trans_lt (near ..)⟩⟩

local instance : Lattice (Part o) :=
  Function.Injective.lattice Part.val val_inj Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

/-- Real value of the gap on this component (finite by `eGap_lt`). -/
def g (x y : Part o) : ℝ := (eGap x.val y.val).toReal

lemma g_inf (x y : Part o) : g x (x ⊓ y) = g x y :=
  congrArg ENNReal.toReal (eGap_inf ..)

lemma g_sup (x y : Part o) : g (x ⊔ y) y = g x y :=
  congrArg ENNReal.toReal (eGap_sup ..)

lemma g_chain {x y z : Part o} (h : x ≤ y) (k : y ≤ z) :
    g z x = g z y + g y x := by
  unfold g
  rw [eGap_chain h k, ENNReal.toReal_add (eGap_lt (near ..)).ne (eGap_lt (near ..)).ne]

local instance : Len (Part o) := ⟨fun x => g x 0 - g 0 x⟩

lemma len_via {x z : Part o} (h : z ≤ x) (k : z ≤ 0) :
    len x = g x z - g 0 z := by
  change g x 0 - g 0 x = _
  rw [g_chain (le_inf h k) inf_le_left, g_chain (le_inf h k) inf_le_right,
    g_inf, inf_comm x, g_inf]
  ring

lemma g_of_le {x y : Part o} (h : x ≤ y) :
    g y x = len y - len x := by
  rw [len_via ((@inf_le_left _ _ x 0).trans h) inf_le_right,
    len_via inf_le_left inf_le_right, g_chain inf_le_left h]
  ring

local instance : ValLat (Part o) where
  len_mono _ _ h := sub_nonneg.mp ((g_of_le h).symm ▸ ENNReal.toReal_nonneg)
  len_val x y := by
    have k := (g_inf x y).trans (g_sup x y).symm
    rw [g_of_le inf_le_left, g_of_le le_sup_right] at k
    linarith

lemma g_gap (x y : Part o) : g x y = gap x y :=
  (g_inf ..).symm.trans (g_of_le inf_le_left)

lemma eg (x y : Part o) : eGap x.val y.val = ENNReal.ofReal (gap x y) := by
  rw [← g_gap, g, ENNReal.ofReal_toReal (eGap_lt (near ..)).ne]

local instance : Shift (Part o) where
  shift x s := ⟨move x.val s, trans (near_move ..) x.near⟩
  rate := mass X

local instance : ShiftLat (Part o) where
  shift_zero _ := val_inj (move_zero _)
  shift_shift _ _ _ := val_inj (move_move ..)
  rate_nonneg := mass_nonneg
  len_zero := sub_self _
  len_shift x s := by
    rw [← sub_eq_iff_eq_add', ← gap_sub_rev, ← g_gap, ← g_gap]
    change (eGap (move x.val s) x.val).toReal - (eGap x.val (move x.val s)).toReal = mass X * s
    rw [eGap_move_self_eq, ← eGap_move _ _ (-s), move_move_neg, eGap_move_self_eq, mul_neg]
    simp only [ENNReal.toReal_ofReal']
    cases le_total 0 (mass X * s) with
    | inl h => rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    | inr h => rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  shift_mono s _ _ h := move_mono s h
  monotone_shift x := monotone_move x.val

lemma ec (x y : Part o) (s : ℝ) :
    ENNReal.ofReal (call x y s) = eCall x.val y.val s :=
  (eg y (shift x s)).symm

/-- Thus can now view the metric on the component as a regular area metric,
even before imposing completeness. Gives the exact translation formula
and `eD1` ≤ (square root mass) × `eD`. -/
lemma area (o : X) : AreaMetric (Part o) := AreaMetric.of_ennreal fun x y => by
  simp only [ENNReal.ofReal_pow dist_nonneg, ed, sq_eD, eDsq, ec]

lemma move_self (x : X) (s : ℝ) :
    eD (move x s) x = ENNReal.ofReal (Real.sqrt (mass X) * |s|) :=
  (ed (shift (0 : Part x) s) 0).symm.trans
    (congrArg ENNReal.ofReal ((area x).dist_moved ..))

lemma linear_bound {x y : X} (h : eD x y < ⊤) :
    eD1 x y ≤ ENNReal.ofReal (Real.sqrt (mass X)) * eD x y := by
  have aux (p q : Part y) :
      eD1 p.val q.val ≤ ENNReal.ofReal (Real.sqrt (mass X)) * eD p.val q.val := by
    rw [eD1, eg, eg, ← ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..),
      ← ed, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((area y).d1_bound p q)
  exact aux ⟨x, h⟩ 0

/-- `eD1` completeness suffices by lower semicontinuity. -/
lemma full1 (h : Full1 X) : Full X := by
  refine ⟨fun u hu => ?_⟩
  have hu₁ : Tendsto (fun p : ℕ × ℕ => eD1 (u p.1) (u p.2)) atTop (𝓝 0) := by
    have k := ((ENNReal.continuous_const_mul (ENNReal.ofReal_ne_top
      (r := Real.sqrt (mass X)))).tendsto _).comp hu
    rw [mul_zero] at k
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k
      (.of_forall fun _ => bot_le) ((hu.eventually_lt_const ENNReal.zero_lt_top).mono
        fun _ => linear_bound)
  obtain ⟨x, hx⟩ := h u hu₁
  refine ⟨x, ENNReal.tendsto_nhds_zero.mpr (fun ε hε => ?_)⟩
  obtain ⟨⟨a, b⟩, k⟩ := eventually_atTop.mp (hu.eventually_lt_const hε)
  filter_upwards [eventually_ge_atTop a] with n hn
  apply (liminf_bound (u := fun _ => u n) (by simp [eD1_self]) hx).trans
  exact liminf_le_of_frequently_le ((eventually_ge_atTop b).mono fun m hm =>
    (k (n, m) ⟨hn, hm⟩).le).frequently

local instance [Full X] : CompleteSpace (Part o) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at hu
  have h := (ENNReal.continuous_ofReal.tendsto _).comp hu
  simp only [Function.comp_def, ed, ENNReal.ofReal_zero] at h
  obtain ⟨x, hx⟩ := Full.complete (fun n => (u n).val) h
  obtain ⟨n, hn⟩ := (hx.eventually_lt_const ENNReal.zero_lt_top).exists
  refine ⟨⟨x, trans ((eD_comm ..).trans_lt hn) (u n).near⟩, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hx
  rw [ENNReal.toReal_zero] at hh
  exact hh

lemma geometry [Full X] (o : X) : ∃ _ : BT (Part o), PartSpec o :=
  letI inst := (area o).bt
  ⟨inst,
    { le_iff_val := Iff.rfl
      val_inf := fun _ _ => rfl
      val_sup := fun _ _ => rfl
      val_zero := rfl
      val_shift := fun _ _ => rfl
      rate := rfl
      eGap_val := eg
      eD_val := fun _ _ => rfl }⟩

lemma theory (X : Type*) [ELat X] : Theory X where
  eD_triangle := triangle
  eD_zero := zero_iff
  eD1_le := linear_bound
  eD_inf_right_le := inf_le
  eD_sup_right_le := sup_le'
  eD_move := move_both
  eD_move_self := move_self
  continuous_eCall := eCall_cont
  eD_le_of_calls := compare
  eD_le_liminf := liminf_bound
  full_of_full1 := full1

end ELat.Raw

theorem extendedAPI : ExtendedAPI where
  theory := ELat.Raw.theory
  geometry := ELat.Raw.geometry

end OAI.NumberTheory.HeckeWeil.AR
end
end
-- === END OAI.NumberTheory.HeckeWeil.AR.ExtendedProof ===


end Conjectures.Bsd.ShaAvImpossibleV1FlagTheory
