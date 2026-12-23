import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book012
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Smooth.Field
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Filter
open scoped Topology

private theorem log_growth {x y p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r)
    (h : r ≤ Real.exp (y / p) - Real.exp (x / p)) :
    p * r / (Real.exp (x / p) + r) ≤ y - x ∧ p * r / Real.exp (y / p) ≤ y - x := by
  let a := Real.exp (x / p)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < a + r := by positivity
  have hc : a + r ≤ Real.exp (y / p) := by unfold a; linarith
  have hd := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne', show Real.log a = x / p from Real.log_exp _] at hd
  have he := Real.log_le_log hb hc
  rw [Real.log_exp] at he
  have heq : a / (a + r) - 1 = -r / (a + r) := by field_simp; ring
  rw [heq, neg_div] at hd
  have hlo : p * r / (a + r) ≤ y - x := by
    rw [mul_div_assoc, mul_comm, ← le_div_iff₀ hp, sub_div]
    linarith
  exact ⟨hlo, (div_le_div_of_nonneg_left (by positivity) hb hc).trans hlo⟩

theorem pair_growth (P : ℝ → ℝ → ℝ) {x y a b L M D : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (hL : 0 < L) (hM : 0 < M) (hD : 0 ≤ D)
    (hscale : ∀ u : ℝ, 1 < u → P x (u * y) = P (x / u) y + D * Real.log u)
    (h₁ : ∀ t, y ≤ t → L * (t - y) ≤ Real.exp (P x t / a) - Real.exp (P x y / a))
    (h₂ : ∀ s, 0 < s → s ≤ x → M * (x - s) ≤ Real.exp (P x y / b) - Real.exp (P s y / b)) :
    a * y * (L / Real.exp (P x y / a)) + b * x * (M / Real.exp (P x y / b)) ≤ D := by
  let F (t : ℝ) := a * y * L / (Real.exp (P x y / a) + L * t * y) +
    b * x * M / ((1 + t) * Real.exp (P x y / b))
  have hbound (t : ℝ) (ht : 0 < t) : F t ≤ D := by
    have hu : 1 < 1 + t := by linarith
    have hx' : x / (1 + t) ≤ x := div_le_self hx.le hu.le
    have hy' : y ≤ (1 + t) * y := le_mul_of_one_le_left hy.le hu.le
    have hl := (log_growth ha (mul_nonneg hL.le (sub_nonneg.mpr hy')) (h₁ _ hy')).1
    have hr := (log_growth hb (mul_nonneg hM.le (sub_nonneg.mpr hx'))
      (h₂ _ (by positivity) hx')).2
    rw [show L * ((1 + t) * y - y) = L * t * y by ring, hscale (1 + t) hu] at hl
    have hh : Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t)]
    apply le_of_mul_le_mul_right _ ht
    calc
      F t * t = a * (L * t * y) / (Real.exp (P x y / a) + L * t * y) +
          b * (M * (x - x / (1 + t))) / Real.exp (P x y / b) := by
        unfold F
        rw [show x - x / (1 + t) = x * t / (1 + t) by field_simp; ring]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ D * Real.log (1 + t) := by linarith only [hl, hr]
      _ ≤ D * t := mul_le_mul_of_nonneg_left hh hD
  have hc : ContinuousAt F 0 := by unfold F; fun_prop (disch := positivity)
  have hh : F 0 ≤ D := le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0))
    (Filter.Eventually.mono self_mem_nhdsWithin hbound)
  simpa [F, mul_div_assoc] using hh

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

structure Scaling (M : (ι → ℕ) → ℝ) : Prop where
  nonneg : ∀ L, 0 ≤ M L
  mono : Monotone M
  bound : ∀ L, M L ≤ ∑ i, (L i : ℝ)
  dilate : ∀ (k : ℕ) L, (k : ℝ) * M L ≤ M (fun i => k * L i)

private def candidates (M : (ι → ℕ) → ℝ) (t : ι → ℝ) : Set ℝ :=
  {v | ∃ L : ι → ℕ, ∃ c : ℝ, 0 < c ∧ (∀ i, c * L i < t i) ∧ v = c * M L}

def scale (M : (ι → ℕ) → ℝ) (t : ι → ℝ) := sSup (candidates M t)

namespace Scaling

variable {M : (ι → ℕ) → ℝ} (h : Scaling M) {t u : ι → ℝ} {c : ℝ}

omit [Fintype ι] in
private theorem inhabited (ht : ∀ i, 0 < t i) : (candidates M t).Nonempty :=
  ⟨1 * M 0, 0, 1, zero_lt_one, by simpa using ht, rfl⟩

include h

private theorem upper : ∑ i, t i ∈ upperBounds (candidates M t) := by
  rintro _ ⟨L, c, hc, hL, rfl⟩
  calc
    _ ≤ c * ∑ i, (L i : ℝ) := mul_le_mul_of_nonneg_left (h.bound L) hc.le
    _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ => (hL i).le)

theorem scale_bound (ht : ∀ i, 0 < t i) : scale M t ≤ ∑ i, t i :=
  csSup_le (inhabited ht) h.upper

theorem le_scale {L : ι → ℕ} (hc : 0 < c) (hL : ∀ i, c * L i < t i) : c * M L ≤ scale M t :=
  le_csSup ⟨_, h.upper⟩ ⟨L, c, hc, hL, rfl⟩

theorem scale_nonneg (ht : ∀ i, 0 < t i) : 0 ≤ scale M t := by
  have := h.le_scale (L := 0) (t := t) zero_lt_one (by simpa using ht)
  simpa using (mul_nonneg zero_le_one (h.nonneg 0)).trans this

theorem scale_pos (ht : ∀ i, 0 < t i) {L : ι → ℕ} (hL : 0 < M L) : 0 < scale M t := by
  have he : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, c * L i < t i := by
    apply eventually_all.mpr
    intro i
    have hd : Tendsto (fun c : ℝ => c * L i) (𝓝[>] 0) (𝓝 0) := by
      have h₀ : Tendsto (fun c : ℝ => c) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h₀.mul_const (L i : ℝ)
    exact hd.eventually_lt_const (ht i)
  obtain ⟨c, hc, hc'⟩ := (he.and self_mem_nhdsWithin).exists
  exact (mul_pos hc' hL).trans_le (h.le_scale hc' hc)

theorem scale_mono (ht : ∀ i, 0 < t i) (htu : t ≤ u) : scale M t ≤ scale M u := by
  apply csSup_le (inhabited ht)
  rintro _ ⟨L, c, hc, hL, rfl⟩
  exact h.le_scale hc (fun i => (hL i).trans_le (htu i))

theorem scale_smul (ht : ∀ i, 0 < t i) (hc : 0 < c) : scale M (c • t) = c * scale M t := by
  have hu : ∀ i, 0 < (c • t) i := fun i => mul_pos hc (ht i)
  apply le_antisymm
  · apply csSup_le (inhabited hu)
    rintro _ ⟨L, a, ha, hL, rfl⟩
    have he : ∀ i, (a / c) * L i < t i := by
      intro i
      rw [div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm (t i)]
      exact hL i
    have hh := h.le_scale (div_pos ha hc) he
    rwa [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm (scale M t)] at hh
  · rw [mul_comm, ← le_div_iff₀ hc]
    apply csSup_le (inhabited ht)
    rintro _ ⟨L, a, ha, hL, rfl⟩
    rw [le_div_iff₀ hc, mul_comm _ c, ← mul_assoc]
    apply h.le_scale (mul_pos hc ha)
    intro i
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (hL i) hc

private theorem enlarge (ht : ∀ i, 0 < t i) {b : ℝ} (hb : scale M t < b) :
    ∃ u : ι → ℝ, (∀ i, t i < u i) ∧ scale M u < b := by
  have he : ∀ᶠ c in 𝓝[>] (1 : ℝ), c * scale M t < b :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _).eventually_lt_const (by simpa using hb)
  obtain ⟨c, hc, hc'⟩ := (he.and self_mem_nhdsWithin).exists
  refine ⟨c • t, fun i => lt_mul_of_one_lt_left (ht i) hc', ?_⟩
  rwa [h.scale_smul ht (zero_lt_one.trans hc')]

theorem scale_continuous (ht : ∀ i, 0 < t i) : ContinuousAt (scale M) t := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_, ⟨L, c, hc, hL, rfl⟩, ha'⟩ := exists_lt_of_lt_csSup (inhabited ht) ha
    have he : ∀ᶠ u in 𝓝 t, ∀ i, c * L i < u i := eventually_all.mpr
      (fun i => (continuous_apply i).continuousAt.tendsto.eventually_const_lt (hL i))
    exact he.mono fun _ hu => ha'.trans_le (h.le_scale hc hu)
  · intro b hb
    obtain ⟨u, hu, hu'⟩ := h.enlarge ht hb
    have he : ∀ᶠ v in 𝓝 t, ∀ i, 0 < v i ∧ v i < u i := eventually_all.mpr (fun i =>
      (continuous_apply i).continuousAt.tendsto.eventually (Ioo_mem_nhds (ht i) (hu i)))
    exact he.mono fun _ hv => (h.scale_mono (fun i => (hv i).1) (fun i => (hv i).2.le)).trans_lt hu'

theorem limit (ht : ∀ i, 0 < t i) {α : Type*} {l : Filter α} {N : α → ℝ}
    (hN : Tendsto N l atTop) {L : α → ι → ℕ}
    (hL : ∀ i, Tendsto (fun n => (L n i : ℝ) / N n) l (𝓝 (t i))) :
    Tendsto (fun n => M (L n) / N n) l (𝓝 (scale M t)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_, ⟨W, c, hc, hW, rfl⟩, ha'⟩ := exists_lt_of_lt_csSup (inhabited ht) ha
    let k n := ⌈c * N n⌉₊
    have hk : Tendsto (fun n => (k n : ℝ) / N n) l (𝓝 c) :=
      (tendsto_nat_ceil_mul_div_atTop hc.le).comp hN
    have he : ∀ᶠ n in l, ∀ i, (k n : ℝ) / N n * W i < L n i / N n :=
      eventually_all.mpr (fun i => (hk.mul_const _).eventually_lt (hL i) (hW i))
    filter_upwards [hN.eventually_gt_atTop 0, he] with n hn he
    have hw : (fun i => k n * W i) ≤ L n := by
      intro i
      specialize he i
      rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hn] at he
      exact_mod_cast he.le
    refine ha'.trans_le ((le_div_iff₀ hn).mpr ?_)
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (h.nonneg W)).trans
      ((h.dilate _ _).trans (h.mono hw))
  · intro b hb
    obtain ⟨u, hu, hu'⟩ := h.enlarge ht hb
    have he := eventually_all.mpr (fun i => (hL i).eventually_lt_const (hu i))
    filter_upwards [hN.eventually_gt_atTop 0, he] with n hn he
    refine lt_of_le_of_lt ?_ hu'
    rw [div_eq_inv_mul]
    apply h.le_scale (inv_pos.mpr hn)
    simpa only [← div_eq_inv_mul] using he

theorem floor_limit (ht : ∀ i, 0 < t i) :
    Tendsto (fun N : ℝ => M (fun i => ⌊N * t i⌋₊) / N) atTop (𝓝 (scale M t)) := by
  apply h.limit ht tendsto_id
  intro i
  simpa only [id_eq, mul_comm (t i)] using tendsto_nat_floor_mul_div_atTop (ht i).le

end Scaling
end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Set

structure Curve (f g : ℝ → ℝ) (a : ℝ) : Prop where
  pos : ∀ x, 0 < x → 0 < f x
  concave : ConcaveOn ℝ (Ioi 0) f
  trip : ∀ x, 0 < x → 2 * f x + g x ≤ f (3 * x + a)

variable {f g : ℝ → ℝ} {a L x y z s t N : ℝ}

private theorem Curve.advance (h : Curve f g a) (ha : 0 < a) (hs : 0 < s) (ht : s < t)
    (hN : t ≤ N) (hL : L * (2 * N + a) = f N + g N) : L * (t - s) ≤ f t - f s := by
  have hN' : 0 < N := (hs.trans ht).trans_le hN
  have hz : N < 3 * N + a := by linarith
  have lo : L ≤ (f (3 * N + a) - f N) / (3 * N + a - N) :=
    (le_div_iff₀ (sub_pos.mpr hz)).2 (by linarith [h.trip N hN'])
  apply (le_div_iff₀ (sub_pos.mpr ht)).mp
  rcases eq_or_lt_of_le hN with rfl | hN
  · exact lo.trans (h.concave.slope_anti_adjacent hs (hs.trans (ht.trans hz)) ht hz)
  · exact lo.trans ((h.concave.slope_anti_adjacent (hs.trans ht) (hN'.trans hz) hN hz).trans
      (h.concave.slope_anti_adjacent hs hN' ht hN))

private def ratios (f g : ℝ → ℝ) (a : ℝ) : Set ℝ :=
  {v | ∃ y z : ℝ, 0 < y ∧ 0 < z ∧ v = (f y + g z) / (y + z + a)}

def common (f g : ℝ → ℝ) (a : ℝ) := sSup (ratios f g a)

theorem common_comm (f g : ℝ → ℝ) (a : ℝ) : common f g a = common g f a := by
  unfold common
  congr 1
  ext v
  constructor <;> rintro ⟨y, z, hy, hz, rfl⟩ <;> exact ⟨z, y, hz, hy, by ring⟩

private theorem upper (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a)
    (hs : 0 < s) (ht : s < t) : (f t - f s) / (t - s) ∈ upperBounds (ratios f g a) := by
  rintro _ ⟨y, z, hy, hz, rfl⟩
  let N := t + y + z
  have hN : 0 < N := by unfold N; linarith
  let L := (f N + g N) / (2 * N + a)
  have he : L * (2 * N + a) = f N + g N := div_mul_cancel₀ _ (by positivity)
  have h₁ := hf.advance ha hy (by unfold N; linarith : y < N) le_rfl he
  have h₂ := hg.advance ha hz (by unfold N; linarith : z < N) le_rfl (he.trans (add_comm _ _))
  have h₃ := hf.advance ha hs ht (by unfold N; linarith : t ≤ N) he
  refine le_trans ?_ ((le_div_iff₀ (sub_pos.mpr ht)).mpr h₃)
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h₁, h₂, he])

theorem common_bound (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a)
    (hy : 0 < y) (hz : 0 < z) : f y + g z ≤ common f g a * (y + z + a) := by
  apply (div_le_iff₀ (by positivity)).mp
  exact le_csSup ⟨_, upper ha hf hg zero_lt_one (by norm_num : (1 : ℝ) < 2)⟩ ⟨y, z, hy, hz, rfl⟩

theorem common_pos (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a) : 0 < common f g a :=
  pos_of_mul_pos_left ((add_pos (hf.pos 1 zero_lt_one) (hg.pos 1 zero_lt_one)).trans_le
    (common_bound ha hf hg zero_lt_one zero_lt_one)) (by positivity)

theorem common_step (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a)
    (hs : 0 < s) (ht : s ≤ t) : common f g a * (t - s) ≤ f t - f s := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp
  apply (le_div_iff₀ (sub_pos.mpr ht)).mp
  exact csSup_le ⟨_, 1, 1, zero_lt_one, zero_lt_one, rfl⟩ (upper ha hf hg hs ht)

theorem common_lower (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a) (hx : 0 < x) :
    common f g a * x ≤ f x := by
  by_contra! he
  let L := common f g a
  have hL := common_pos ha hf hg
  let s := x - f x / L
  have hs : 0 < s := sub_pos.mpr ((div_lt_iff₀ hL).2 (by linarith))
  have hs' : s ≤ x := sub_le_self _ (div_nonneg (hf.pos _ hx).le hL.le)
  have h := common_step ha hf hg hs hs'
  have hh : L * (x - s) = f x := by unfold s; rw [sub_sub_cancel, mul_div_cancel₀ _ hL.ne']
  rw [hh] at h
  linarith [hf.pos _ hs]

theorem common_upper (ha : 0 < a) (hf : Curve f g a) (hg : Curve g f a) (hx : 0 < x) :
    f x ≤ common f g a * (x + a) := by
  have he := common_lower ha hg hf hx
  rw [common_comm g f] at he
  linarith only [he, common_bound ha hf hg hx hx]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
open Filter Set

variable {D : Vec → ℝ} {v w : Vec}

private theorem ray_vanishes (h : Regular D) (hc : Comparison D)
    (hv : Positive v) (hz : D v = 0) (k : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    D (move v k t) = 0 := by
  change ray D v k t = 0
  rcases eq_or_lt_of_le ht with rfl | ht
  · simpa
  have hn : ∀ u, 0 ≤ u → 0 ≤ ray D v k u := fun _ hu => h.nonneg _ (hv.move k hu)
  by_contra hne
  obtain ⟨B, hB, hdrop⟩ := dilation (h.continuous _ hv k) hn (by simpa)
    ⟨t, ht, (hn t ht.le).lt_of_ne' hne⟩
  obtain ⟨C, hC, hconv⟩ := h.convex v hv
  obtain ⟨E, hE, hswitch⟩ := hc v hv
  let S := v 0 + v 1 + v 2
  have hS : 0 < S := add_pos (add_pos (hv _) (hv _)) (hv _)
  have hmax (i : Fin 3) : v i ≤ S := by
    unfold S
    rw [← Fin.sum_univ_three]
    exact Finset.single_le_sum (fun j _ => (hv j).le) (Finset.mem_univ i)
  let R := B / (8 * (C * S + 1))
  have hR : 0 < R := by unfold R; positivity
  have hcost : 2 * C * S * R ≤ B / 4 := by
    have he : R * (8 * (C * S + 1)) = B := div_mul_cancel₀ _ (by positivity)
    linarith
  let r := R / (2 * Real.exp (2 * E + 4))
  have hr : 0 < r := by unfold r; positivity
  have hr' : 2 * r ≤ R := by
    have he : r * (2 * Real.exp (2 * E + 4)) = R := div_mul_cancel₀ _ (by positivity)
    have he' : 1 ≤ Real.exp (2 * E + 4) := Real.one_le_exp (by linarith)
    nlinarith only [he, he', hr]
  have hlog : Real.log (R / (2 * r)) = 2 * E + 4 := by
    have he : R / (2 * r) = Real.exp (2 * E + 4) := by unfold r; field_simp
    rw [he, Real.log_exp]
  let ε := min 1 (r / (S * (2 * E + 6)))
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1 := min_le_left _ _
  have hstep (i : Fin 3) : ε * v i * (2 * E + 6) ≤ r := calc
    _ ≤ ε * S * (2 * E + 6) := by gcongr; apply hmax
    _ ≤ r := by
      rw [mul_assoc]
      exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let ζ := ε * B / 16
  have hζ : 0 < ζ := by unfold ζ; positivity
  have hl := telescope h hv hz hC hE hconv
    (fun w hw i j => hswitch w hw i j ζ hζ) hε hε' hr hr' hlog hstep k
  obtain ⟨T, hT, hu, hl⟩ := ((eventually_ge_atTop 1).and ((hdrop ε hε hε').and hl)).exists
  have he : J D ((1 + ε) • v) k T =
      price (fun t => ray D v k (t / (1 + ε)) / (1 + ε)) (1 / T) T := by
    unfold J price
    apply intervalIntegral.integral_congr
    intro u hu
    have hu₀ : 0 ≤ u := (le_min (by positivity) (by positivity)).trans hu.1
    exact congrArg (· / u) (h.scale hv k (by positivity : 0 < 1 + ε) hu₀)
  rw [he] at hl
  change -2 * C * ε * S * R - 4 * ζ ≤ _ - price (ray D v k) (1 / T) T at hl
  unfold ζ at hl
  linarith only [hu, hl, mul_le_mul_of_nonneg_left hcost hε.le, mul_pos hε hB]

private theorem vanishes_above (h : Regular D) (hc : Comparison D)
    (hv : Positive v) (hz : D v = 0) (hvw : v ≤ w) : D w = 0 := by
  let p (n : ℕ) (i : Fin 3) := if i.val < n then w i else v i
  have hp (n : ℕ) : Positive (p n) := by
    intro i
    unfold p
    split_ifs
    · exact (hv i).trans_le (hvw i)
    · exact hv i
  have hh (i : Fin 3) (hi : D (p i.val) = 0) : D (p (i.val + 1)) = 0 := by
    have he : p (i.val + 1) = move (p i.val) i (w i - v i) := by
      funext j
      by_cases he : j = i
      · subst j; simp [move, p]
      · have hj : j.val < i.val + 1 ↔ j.val < i.val := by omega
        simp only [move, Function.update_of_ne he, p, hj]
    rw [he]
    exact ray_vanishes h hc (hp _) hi i (sub_nonneg.mpr (hvw i))
  have h₀ : p 0 = v := by funext i; simp [p]
  have h₃ : p 3 = w := by funext i; simp [p, i.isLt]
  rw [← h₃]
  exact hh 2 (hh 1 (hh 0 (h₀.symm ▸ hz)))

theorem vanishes (h : Regular D) (hc : Comparison D)
    (hv : Positive v) (hz : D v = 0) (hw : Positive w) : D w = 0 := by
  let s := ∑ i, v i / w i
  have hp (i) : 0 < v i / w i := div_pos (hv i) (hw i)
  have hs : 0 < s := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have hvw : v ≤ s • w := by
    intro i
    exact (div_le_iff₀ (hw i)).mp
      (Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i))
  have he := vanishes_above h hc hv hz hvw
  rw [h.homogeneous w hw s hs, div_eq_zero_iff] at he
  exact he.resolve_right hs.ne'

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Minimum
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Minimum

variable {u c d : Vec} {p : Fin 3 → Fin 3 → ℝ} {ε Δ : ℝ}

private theorem third (i j : Fin 3) (h : i ≠ j) : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

structure Critical (u c d : Vec) (p : Fin 3 → Fin 3 → ℝ) (Δ : ℝ) : Prop where
  symm : ∀ i j, p i j = p j i
  row : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → p i j + p i k ≤ 2 * c i
  edge : ∀ i j, i ≠ j →
    d i * u j * Real.exp ((c i - p i j) / d i) + d j * u i * Real.exp ((c j - p j i) / d j) ≤
      d i * u j + d j * u i + Δ

private theorem linearize {d u c p : ℝ} (hd : 0 < d) (hu : 0 ≤ u) :
    d * u + u * (c - p) ≤ d * u * Real.exp ((c - p) / d) := by
  calc
    _ = d * u * ((c - p) / d + 1) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_nonneg hd.le hu)

private theorem cycle_bound {w : Fin 3 → Fin 3 → ℝ} {c : Vec} {B : ℝ}
    (hB : 0 ≤ B) (he : ∀ i j, i ≠ j → -B ≤ w i j + w j i)
    (hr : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → w i j + w i k ≤ 0)
    (hc : ∀ i j, 0 < w i j → w j i < 0 → c i < c j)
    (i j : Fin 3) (h : i ≠ j) : w i j ≤ 2 * B := by
  by_contra! hh
  obtain ⟨k, hik, hjk⟩ := third i j h
  have h₁ := hr i j k h hik hjk
  have h₂ := he i k hik
  have h₃ := hr k i j hik.symm hjk.symm h
  have h₄ := he k j hjk.symm
  have h₅ := hr j k i hjk h.symm hik.symm
  have e₁ := hc i j (by linarith) (by linarith)
  have e₂ := hc j k (by linarith) (by linarith)
  have e₃ := hc k i (by linarith) (by linarith)
  exact (e₁.trans (e₂.trans e₃)).false

theorem Critical.error (h : Critical u c d p Δ) (hd : Positive d) (hΔ : 0 ≤ Δ)
    (hε : 0 < ε) (hlo : ∀ i, ε ≤ u i) (hhi : ∀ i, u i ≤ 1) {i j : Fin 3} (hij : i ≠ j) :
    -3 * (Δ / ε ^ 2) ≤ p i j - c i ∧ p i j - c i ≤ 2 * (Δ / ε ^ 2) := by
  let w i j := (p i j - c i) / u i
  let B := Δ / ε ^ 2
  have hu i := hε.trans_le (hlo i)
  have hB : 0 ≤ B := by unfold B; positivity
  have heq i j : w i j * u i = p i j - c i := div_mul_cancel₀ _ (hu i).ne'
  have he i j (hij : i ≠ j) : -B ≤ w i j + w j i := by
    have hi := linearize (c := c i) (p := p i j) (hd i) (hu j).le
    have hj := linearize (c := c j) (p := p j i) (hd j) (hu i).le
    have hlow : -Δ ≤ (w i j + w j i) * (u i * u j) := by
      rw [show (w i j + w j i) * (u i * u j) = (w i j * u i) * u j + (w j i * u j) * u i by ring,
        heq, heq]
      linarith only [hi, hj, h.edge i j hij]
    apply le_of_mul_le_mul_right _ (mul_pos (hu i) (hu j))
    refine le_trans ?_ hlow
    have he : ε ^ 2 ≤ u i * u j := by rw [pow_two]; exact mul_le_mul (hlo i) (hlo j) hε.le (hu i).le
    have := mul_le_mul_of_nonneg_left he hB
    rw [show B * ε ^ 2 = Δ from div_mul_cancel₀ _ (by positivity)] at this
    linarith
  have hr i j k (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : w i j + w i k ≤ 0 := by
    unfold w
    rw [← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [h.row i j k hij hik hjk]) (hu i).le
  have hc i j (hi : 0 < w i j) (hj : w j i < 0) : c i < c j := by
    have h₁ := mul_pos hi (hu i)
    have h₂ := mul_neg_of_neg_of_pos hj (hu j)
    rw [heq] at h₁ h₂
    linarith [h.symm i j]
  have h₁ := cycle_bound hB he hr hc i j hij
  have h₂ : -3 * B ≤ w i j := by linarith [cycle_bound hB he hr hc j i hij.symm, he i j hij]
  rw [← heq]
  have h₃ := mul_le_of_le_one_right hB (hhi i)
  constructor
  · exact (by linarith : -3 * B ≤ -3 * B * u i).trans (mul_le_mul_of_nonneg_right h₂ (hu i).le)
  · exact (mul_le_mul_of_nonneg_right h₁ (hu i).le).trans (by linarith : 2 * B * u i ≤ 2 * B)

theorem Critical.intercepts (h : Critical u c d p Δ) (hd : Positive d) (hΔ : 0 ≤ Δ)
    (hε : 0 < ε) (hlo : ∀ i, ε ≤ u i) (hhi : ∀ i, u i ≤ 1) (i j : Fin 3) :
    c i - c j ≤ 5 * (Δ / ε ^ 2) := by
  by_cases he : i = j
  · subst j; rw [sub_self]; positivity
  linarith only [(h.error hd hΔ hε hlo hhi he).1, (h.error hd hΔ hε hlo hhi (Ne.symm he)).2,
    h.symm i j]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Minimum

abbrev PairPrices := Fin 3 → Fin 3 → ℝ → ℝ → ℝ

def row (P : PairPrices) (d u : Vec) (i j : Fin 3) (t : ℝ) : ℝ :=
  Real.exp (P i j (u i) t / d i)

structure Family (P : PairPrices) (d u : Vec) (D : ℝ) : Prop where
  symm : ∀ i j x y, P i j x y = P j i y x
  scale : ∀ i j, i ≠ j → ∀ s x y : ℝ, 0 < s → 0 < x → 0 < y →
    P i j (s * x) (s * y) = P i j x y + D * Real.log s
  curve : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Curve (row P d u i j) (row P d u i k) (u i)

def rate (P : PairPrices) (d u : Vec) (i : Fin 3) : ℝ :=
  common (row P d u i (i + 1)) (row P d u i (i + 2)) (u i)

def intercept (P : PairPrices) (d u : Vec) (i : Fin 3) : ℝ :=
  d i * Real.log (rate P d u i)

variable {P : PairPrices} {d u : Vec} {D Δ : ℝ} {i j k : Fin 3}

theorem rate_eq (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rate P d u i = common (row P d u i j) (row P d u i k) (u i) := by
  have he : (i + 1 = j ∧ i + 2 = k) ∨ (i + 1 = k ∧ i + 2 = j) := by omega
  unfold rate
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, common_comm]

theorem Family.rate_pos (h : Family P d u D) (hu : Positive u) (i : Fin 3) :
    0 < rate P d u i :=
  common_pos (hu i) (h.curve i (i + 1) (i + 2) (by omega) (by omega) (by omega))
    (h.curve i (i + 2) (i + 1) (by omega) (by omega) (by omega))

theorem other (_hij : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by
  by_cases he : i + 1 = j
  · exact ⟨i + 2, by omega, by omega⟩
  · exact ⟨i + 1, by omega, Ne.symm he⟩

theorem Family.step (h : Family P d u D) (hu : Positive u) (hij : i ≠ j)
    {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    rate P d u i * (y - x) ≤ row P d u i j y - row P d u i j x := by
  obtain ⟨k, hik, hjk⟩ := other hij
  rw [rate_eq hij hik hjk]
  exact common_step (hu i) (h.curve i j k hij hik hjk) (h.curve i k j hik hij hjk.symm) hx hy

private theorem log_pair {x y u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : Real.exp (x / u) + Real.exp (y / u) ≤ 2 * v) : x + y ≤ 2 * (u * Real.log v) := by
  have he (z : ℝ) : z / u - Real.log v + 1 ≤ Real.exp (z / u) / v := by
    simpa [Real.exp_sub, Real.exp_log hv] using Real.add_one_le_exp (z / u - Real.log v)
  have hh := add_le_add (he x) (he y)
  rw [← add_div (Real.exp _)] at hh
  have hv' := (div_le_iff₀ hv).mpr h
  have he' : (x + y) / u ≤ 2 * Real.log v := by rw [add_div]; linarith only [hh, hv']
  linarith only [(div_le_iff₀ hu).mp he']

theorem Family.critical (h : Family P d u D) (hu : Positive u) (hd : Positive d)
    (hD : 0 ≤ D) (hs : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → u i + u j + u k = 2)
    (hg : ∀ i j, i ≠ j → D = d i * u j + d j * u i + Δ) :
    Critical u (intercept P d u) d (fun i j => P i j (u i) (u j)) Δ := by
  refine ⟨fun i j => h.symm _ _ _ _, ?_, ?_⟩
  · intro i j k hij hik hjk
    apply log_pair (hd i) (h.rate_pos hu i)
    have hb := common_bound (hu i) (h.curve i j k hij hik hjk) (h.curve i k j hik hij hjk.symm)
      (hu j) (hu k)
    rw [← rate_eq hij hik hjk, hs j k i hjk hij.symm hik.symm, mul_comm] at hb
    exact hb
  · intro i j hij
    have he (i j : Fin 3) :
        Real.exp ((intercept P d u i - P i j (u i) (u j)) / d i) =
          rate P d u i / Real.exp (P i j (u i) (u j) / d i) := by
      rw [intercept, sub_div, mul_div_cancel_left₀ _ (hd i).ne', Real.exp_sub,
        Real.exp_log (h.rate_pos hu i)]
    rw [he, he, h.symm j i, ← hg i j hij]
    apply pair_growth (P i j) (hu i) (hu j) (hd i) (hd j)
      (h.rate_pos hu i) (h.rate_pos hu j) hD
    · intro t ht
      have he := h.scale i j hij t (u i / t) (u j) (by linarith)
        (div_pos (hu i) (by linarith)) (hu j)
      rwa [mul_div_cancel₀ _ (by linarith : t ≠ 0)] at he
    · intro t ht
      exact h.step hu hij (hu j) ht
    · intro t ht ht'
      have hs := h.step hu hij.symm ht ht'
      simpa only [row, h.symm j i] using hs

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
open Minimum

variable {P : PairPrices} {d u : Vec} {D : ℝ} (h : Family P d u D)
  (hu : Positive u) (hd : Positive d) {i j k : Fin 3}

def ratio (P : PairPrices) (d u : Vec) (i j : Fin 3) (y : ℝ) : ℝ :=
  row P d u i j y / rate P d u i

def model (P : PairPrices) (d u : Vec) (D : ℝ) (i : Fin 3) (x y : ℝ) : ℝ :=
  intercept P d u i + (D - d i) * Real.log (x / u i) + d i * Real.log y

include h hu in
theorem Family.ratio_pos (i j) (y : ℝ) : 0 < ratio P d u i j y :=
  div_pos (Real.exp_pos _) (h.rate_pos hu i)

include h hu hd in
theorem Family.ratio_eq (i j) (y : ℝ) :
    ratio P d u i j y = Real.exp ((P i j (u i) y - intercept P d u i) / d i) := by
  rw [intercept, sub_div, mul_div_cancel_left₀ _ (hd i).ne', Real.exp_sub,
    Real.exp_log (h.rate_pos hu i)]
  rfl

include h hu in
theorem Family.ratio_bounds (hij : i ≠ j) {y : ℝ} (hy : 0 < y) :
    y ≤ ratio P d u i j y ∧ ratio P d u i j y ≤ y + u i := by
  obtain ⟨k, hik, hjk⟩ := other hij
  unfold ratio
  rw [le_div_iff₀ (h.rate_pos hu i), div_le_iff₀ (h.rate_pos hu i), rate_eq hij hik hjk]
  have h₁ := h.curve i j k hij hik hjk
  have h₂ := h.curve i k j hik hij hjk.symm
  exact ⟨by rw [mul_comm]; exact common_lower (hu i) h₁ h₂ hy,
    by rw [mul_comm]; exact common_upper (hu i) h₁ h₂ hy⟩

include h hu hd in
theorem Family.price_eq (hij : i ≠ j) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    P i j x y = model P d u D i x ((x / u i) * ratio P d u i j (y / (x / u i))) := by
  let t := x / u i
  have ht : 0 < t := div_pos hx (hu i)
  have he := h.scale i j hij t (u i) (y / t) ht (hu i) (div_pos hy ht)
  rw [show t * u i = x from div_mul_cancel₀ _ (hu i).ne', mul_div_cancel₀ _ ht.ne'] at he
  rw [he, model, Real.log_mul ht.ne' (h.ratio_pos hu i j _).ne',
    h.ratio_eq hu hd, Real.log_exp, mul_add, mul_div_cancel₀ _ (hd i).ne']
  unfold t
  ring

private theorem model_mono (hp : 0 ≤ d i) {x s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    model P d u D i x s ≤ model P d u D i x t := by
  unfold model
  gcongr

include h hu hd in
theorem Family.envelope (hij : i ≠ j) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    model P d u D i x y ≤ P i j x y ∧ P i j x y ≤ model P d u D i x (y + x) := by
  rw [h.price_eq hu hd hij hx hy]
  let t := x / u i
  have ht : 0 < t := div_pos hx (hu i)
  obtain ⟨hl, hr⟩ := h.ratio_bounds hu hij (div_pos hy ht)
  have he : t * (y / t) = y := mul_div_cancel₀ _ ht.ne'
  have he' : t * u i = x := div_mul_cancel₀ _ (hu i).ne'
  have hlo := mul_le_mul_of_nonneg_left hl ht.le
  have hhi := mul_le_mul_of_nonneg_left hr ht.le
  rw [he] at hlo
  rw [mul_add, he, he'] at hhi
  exact ⟨model_mono (hd i).le hy hlo, model_mono (hd i).le (hy.trans_le hlo) hhi⟩

include h hu in
theorem Family.ratio_sum (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ratio P d u i j x + ratio P d u i k y ≤ x + y + u i := by
  unfold ratio
  rw [← add_div, div_le_iff₀ (h.rate_pos hu i), mul_comm, rate_eq hij hik hjk]
  exact common_bound (hu i) (h.curve i j k hij hik hjk) (h.curve i k j hik hij hjk.symm) hx hy

include h hu in
theorem Family.ratio_step (hij : i ≠ j) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    y - x ≤ ratio P d u i j y - ratio P d u i j x := by
  rw [ratio, ratio, ← sub_div, le_div_iff₀ (h.rate_pos hu i), mul_comm]
  exact h.step hu hij hx hy

include h hu hd in

theorem Family.ratio_contact {E : ℝ} (hE : 0 ≤ E)
    (hs : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → u i + u j + u k = 2)
    (herr : ∀ i j, i ≠ j → -E ≤ P i j (u i) (u j) - intercept P d u i)
    (hij : i ≠ j) {y : ℝ} (hy : 0 < y) :
    ratio P d u i j y ≤ y + 1 - u j + E / d i ∧
      (u j ≤ y → Real.exp (-E / d i) * (y + 1 - u j) ≤ ratio P d u i j y) := by
  obtain ⟨k, hik, hjk⟩ := other hij
  have hlo {j : Fin 3} (hij : i ≠ j) : Real.exp (-E / d i) ≤ ratio P d u i j (u j) := by
    rw [h.ratio_eq hu hd]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (herr i j hij) (hd i).le)
  constructor
  · have he := (Real.add_one_le_exp (-E / d i)).trans (hlo hik)
    rw [neg_div] at he
    linarith only [he, hs i j k hij hik hjk, h.ratio_sum hu hij hik hjk hy (hu k)]
  · intro h'
    have he : Real.exp (-E / d i) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hE) (hd i).le)
    linarith only [hlo hij, h.ratio_step hu hij (hu j) h',
      mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h')]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Profile
end
end

section
universe u w

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open Finset
variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  (A : Subalgebra K E) (hA : ∀ x : E, x ∈ A ∨ x⁻¹ ∈ A)
  {I : Type} [Fintype I] [DecidableEq I]

include hA in

private theorem pivot (v : I → E) {k : I} (hk : v k ≠ 0) :
    ∃ m, v m ≠ 0 ∧ ∀ i, v i / v m ∈ A := by
  have aux (s : Finset I) : ∃ m, v m ≠ 0 ∧ ∀ i ∈ s, v i / v m ∈ A := by
    induction s using Finset.induction_on with
    | empty => exact ⟨k, hk, by simp⟩
    | insert j _ _ ih =>
      obtain ⟨m, hm, hr⟩ := ih
      simp only [mem_insert, forall_eq_or_imp]
      by_cases h : v j / v m ∈ A
      · exact ⟨m, hm, h, hr⟩
      have hj : v j ≠ 0 := fun e => h (by simp [e])
      have h' : v m / v j ∈ A := by simpa using (hA _).resolve_left h
      refine ⟨j, hj, by simp [hj], fun i hi => ?_⟩
      rw [← div_mul_div_cancel₀ hm]
      exact A.mul_mem (hr i hi) h'
  simpa using aux univ

include hA in

theorem eliminate {d : ℕ} (w : Fin d → I → E) :
    ∃ (S : Finset I) (P : Matrix I I A), Fintype.card I - d ≤ S.card ∧
      (∀ i ∈ S, ∀ j ∈ S, P i j = if i = j then 1 else 0) ∧
      ∀ i l, ∑ j, (P i j : E) * w l j = 0 := by
  suffices ∃ (S : Finset I) (P : Matrix I I A), Fintype.card I - d ≤ S.card ∧
      (∀ i j, j ∈ S → P i j = if i = j then 1 else 0) ∧
      ∀ i l, ∑ j, (P i j : E) * w l j = 0 by
    obtain ⟨S, P, hS, hP, h⟩ := this
    exact ⟨S, P, hS, fun i _ => hP i, h⟩
  induction d with
  | zero => exact ⟨univ, 1, by simp, fun _ _ _ => rfl, fun _ l => Fin.elim0 l⟩
  | succ d ih =>
    obtain ⟨S, P, hS, hP, h⟩ := ih (fun l => w l.succ)
    let v i := ∑ j, (P i j : E) * w 0 j
    by_cases hz : ∀ i, v i = 0
    · exact ⟨S, P, by omega, hP, fun i => Fin.cases (hz i) (h i)⟩
    obtain ⟨k, hk⟩ := not_forall.mp hz
    obtain ⟨m, hm, hr⟩ := pivot A hA v hk
    let r (i : I) : A := ⟨v i / v m, hr i⟩
    let Q : Matrix I I A := fun i j => P i j - r i * P m j
    refine ⟨S.erase m, Q, ?_, ?_, ?_⟩
    · exact (Nat.sub_le_sub_right hS 1).trans pred_card_le_card_erase
    · intro i j hj
      obtain ⟨hne, hj⟩ := mem_erase.mp hj
      simp only [Q, hP m j hj, ite_eq_right hne.symm, mul_zero, sub_zero, hP i j hj]
    · intro i l
      change ∑ j, ((P i j : E) - (v i / v m) * (P m j : E)) * w l j = 0
      simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
      induction l using Fin.cases with
      | zero => exact sub_eq_zero.mpr (div_mul_cancel₀ (v i) hm).symm
      | succ l => rw [h i l, h m l, mul_zero, sub_zero]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

open MvPolynomial

theorem point_of_proper {k K : Type*} [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
    {I : Type*} [Finite I] (s : Set (MvPolynomial I k)) (h : Ideal.span s ≠ ⊤) :
    ∃ x : I → K, ∀ p ∈ s, aeval x p = 0 := by
  obtain ⟨J, hJ, hs⟩ := Ideal.exists_le_maximal (Ideal.span s) h
  obtain ⟨x, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJ
  exact ⟨x, fun p hp => (mem_vanishingIdeal_singleton_iff x p).mp (hs (Ideal.subset_span hp))⟩

theorem descend_point {F K : Type*} [Field F] [Field K] [IsAlgClosed F] [Algebra F K]
    {I : Type*} [Finite I] (s : Set (MvPolynomial I F)) (z : I → K)
    (h : ∀ p ∈ s, aeval z p = 0) :
    ∃ v : I → F, ∀ p ∈ s, eval v p = 0 := by
  have hz : z ∈ zeroLocus K (Ideal.span s) := by rw [zeroLocus_span]; exact h
  have hs : Ideal.span s ≠ ⊤ := by
    intro he
    rw [he, zeroLocus_top] at hz
    exact hz
  obtain ⟨v, hv⟩ := point_of_proper (K:=F) s hs
  exact ⟨v, hv⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
open scoped Classical
variable {F K P J : Type*} [Field F] [Field K] [Algebra F K]

private def curry : MvPolynomial (P ⊕ J) F →+* MvPolynomial J (MvPolynomial P F) :=
  eval₂Hom (C.comp C) (Sum.elim (C ∘ X) X)

private theorem curry_eval (x : P → K) (y : J → K) (p : MvPolynomial (P ⊕ J) F) :
    eval₂ (aeval x).toRingHom y (curry p) = aeval (Sum.elim x y) p := by
  have h : (eval₂Hom (aeval (R:=F) x).toRingHom y).comp curry = (aeval (Sum.elim x y)).toRingHom := by
    apply ringHom_ext
    · intro a; simp [curry]
    · rintro (i|i) <;> simp [curry]
  exact DFunLike.congr_fun h p

local instance proofInstance043_1 : ProjectionType (@algebraMvPolynomial) := @algebraMvPolynomial

private theorem solve_localized {R : Type*} [CommRing R] [IsDomain R] [IsAlgClosed K]
    [Finite J] (f : R →+* K) (hf : Function.Injective f) (s : Set (MvPolynomial J R))
    (h : ∀ a : R, C a ∈ Ideal.span s → a = 0) : ∃ y : J → K, ∀ p ∈ s, eval₂ f y p = 0 := by
  let L := FractionRing R
  let g : L →+* K := IsFractionRing.lift hf
  let _ : Algebra L K := g.toAlgebra
  have hg : (algebraMap L K).comp (algebraMap R L) = f :=
    RingHom.ext fun a => IsFractionRing.lift_algebraMap hf a
  have hs : Ideal.span (map (algebraMap R L) '' s) ≠ ⊤ := by
    rw [← Ideal.map_span, ← MvPolynomial.algebraMap_def]
    apply (IsLocalization.map_algebraMap_ne_top_iff_disjoint
      ((nonZeroDivisors R).map (C (σ:=J))) (MvPolynomial J L) (Ideal.span s)).mpr
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ hm
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) (h a hm)
  obtain ⟨y, hy⟩ := point_of_proper (K:=K) _ hs
  refine ⟨y, fun p hp => ?_⟩
  simpa only [aeval_def, eval₂_map, hg] using hy _ ⟨p, hp, rfl⟩

private theorem obstruction [Finite J] [IsAlgClosed K] {x : P → K} (hx : AlgebraicIndependent F x)
    (s : Set (MvPolynomial (P ⊕ J) F)) (h : ¬ ∃ y : J → K, ∀ p ∈ s, aeval (Sum.elim x y) p = 0) :
    ∃ q : MvPolynomial P F, q ≠ 0 ∧ ∀ (v : P → F) (y : J → F),
      (∀ p ∈ s, eval (Sum.elim v y) p = 0) → eval v q = 0 := by
  have ex : ∃ q : MvPolynomial P F, C q ∈ Ideal.span (curry '' s) ∧ q ≠ 0 := by
    by_contra! hn
    obtain ⟨y, hy⟩ := solve_localized (aeval (R:=F) x).toRingHom hx (curry '' s) hn
    exact h ⟨y, fun p hp => (curry_eval x y p).symm.trans (hy _ ⟨p, hp, rfl⟩)⟩
  obtain ⟨q, hq, hn⟩ := ex
  refine ⟨q, hn, fun v y he => ?_⟩
  have hold : Ideal.span (curry '' s) ≤ RingHom.ker (eval₂Hom (aeval v).toRingHom y) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p, hp, rfl⟩
    exact (curry_eval v y p).trans (he p hp)
  have hc : eval₂ (aeval v).toRingHom y (C q) = 0 := hold hq
  rw [eval₂_C] at hc
  exact hc

theorem generic_point [IsAlgClosed F] [IsAlgClosed K] {X A : Type*} [Fintype A]
    {x : X → K} (hx : AlgebraicIndependent F x) (J : A → Type*) [∀ i, Finite (J i)]
    (S : (i : A) → Set (MvPolynomial (X ⊕ J i) F))
    (h : ∀ v : X → F, ∃ i, ∃ w : J i → F, ∀ p ∈ S i, eval (Sum.elim v w) p = 0) :
    ∃ i, ∃ w : J i → K, ∀ p ∈ S i, aeval (Sum.elim x w) p = 0 := by
  by_contra hn
  have fails (i : A) : ¬ ∃ w : J i → K, ∀ p ∈ S i, aeval (Sum.elim x w) p = 0 :=
    fun a => hn ⟨i, a⟩
  choose q hq hzero using fun i => obstruction hx (S i) (fails i)
  have ne : ∏ i, q i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  apply ne
  apply MvPolynomial.funext
  intro v
  obtain ⟨i, w, hw⟩ := h v
  rw [map_zero, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero i v w hw)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

structure Branch (K E : Type*) [Field K] [Field E] [Algebra K E] (t : E) where
  ring : Subalgebra K E
  res : ring →ₐ[K] K
  val : ∀ x : E, x ∈ ring ∨ x⁻¹ ∈ ring
  π : ring
  nonzero : (π : E) ≠ 0
  zero : res π = 0
  residue : ∀ x : ring, ∃ b : ring, (x : E) = algebraMap K E (res x) + (π : E) * b
  factor : ∃ e : ℕ, ∃ u : ringˣ, t = (π : E) ^ (e + 1) * (u.val : E)
  clear : ∀ x : E, ∃ m : ℕ, (π : E) ^ m * x ∈ ring
  generated : ∃ B : Subalgebra K E, B.FG ∧ B ≤ ring ∧
    ∀ x : ring, ∃ a b : B, (b : E)⁻¹ ∈ ring ∧ (x : E) = (a : E) / (b : E)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

variable {R S : Type*} [CommRing R] [CommRing S]

inductive Chain : Ideal R → Ideal R → ℕ → Prop
  | nil {p m} : p.IsPrime → p ≤ m → Chain p m 0
  | cons {p q m n} : p.IsPrime → p < q → Chain q m n → Chain p m (n + 1)

namespace Chain
variable {p q m : Ideal R} {n : ℕ}

theorem prime (h : Chain p m n) : p.IsPrime := by cases h <;> assumption

theorem le (h : Chain p m n) : p ≤ m := by
  induction h with
  | nil _ e => exact e
  | cons _ h _ ih => exact h.le.trans ih

theorem lt (h : Chain p m (n + 1)) : p < m := by
  cases h with | cons _ h t => exact h.trans_le t.le

theorem weaken (h : Chain p q n) (hm : q ≤ m) : Chain p m n := by
  induction h with
  | nil hp he => exact .nil hp (he.trans hm)
  | cons hp he _ ih => exact .cons hp he (ih hm)

theorem start (h : Chain q m n) (hp : p.IsPrime) (hsub : p ≤ q) : Chain p m n := by
  cases h with
  | nil _ he => exact .nil hp (hsub.trans he)
  | cons _ he h => exact .cons hp (hsub.trans_lt he) h

theorem append {k : ℕ} (h : Chain p q n) (g : Chain q m k) : Chain p m (k + n) := by
  induction h with
  | nil hp he => exact g.start hp he
  | cons hp he _ ih => exact .cons hp he (ih g)

theorem bound (h : Chain p m n) : p.height + n ≤ m.height := by
  induction h with
  | nil _ e => simpa using Ideal.height_mono e
  | cons hp e h ih =>
    have := hp
    have := h.prime
    rw [Nat.cast_add, Nat.cast_one, add_comm _ 1, ← add_assoc]
    exact (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime e) _).trans ih

theorem length_le (h : Chain p m n) : (n : ℕ∞) ≤ m.height := le_add_self.trans h.bound

theorem transport (f : Ideal R → Ideal S) (hf : Monotone f)
    (hp : ∀ i, i.IsPrime → (f i).IsPrime)
    (he : ∀ i j, i.IsPrime → j.IsPrime → f i = f j → i = j)
    (h : Chain p m n) : Chain (f p) (f m) n := by
  induction h with
  | nil e hm => exact .nil (hp _ e) (hf hm)
  | cons e hi g ih =>
    exact .cons (hp _ e) (lt_of_le_of_ne (hf hi.le) (fun hu => hi.ne (he _ _ e g.prime hu))) ih

variable {I : Ideal R}

private theorem quotient (h : Chain p m n) (hi : I ≤ p) :
    Chain (p.map (Ideal.Quotient.mk I)) (m.map (Ideal.Quotient.mk I)) n := by
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hp (j : Ideal R) (h : j.IsPrime) (e : I ≤ j) : (j.map f).IsPrime := by
    have := h
    exact Ideal.map_isPrime_of_surjective hf (I.mk_ker.trans_le e)
  have he (j : Ideal R) (e : I ≤ j) : (j.map f).comap f = j := by
    rw [Ideal.comap_map_of_surjective' _ hf, I.mk_ker, sup_eq_left.mpr e]
  induction h with
  | nil h e => exact .nil (hp _ h hi) (Ideal.map_mono e)
  | cons h e _ ih =>
    refine .cons (hp _ h hi) (lt_of_le_of_ne (Ideal.map_mono e.le) ?_) (ih (hi.trans e.le))
    intro eq
    exact e.ne ((he _ hi).symm.trans ((congrArg (Ideal.comap f) eq).trans (he _ (hi.trans e.le))))

theorem equations [IsNoetherianRing R] {σ : Type} [Fintype σ] (y : σ → R)
    (hm : m ∈ (I ⊔ Ideal.span (Set.range y)).minimalPrimes) (h : Chain p m n) (hi : I ≤ p) :
    n ≤ Fintype.card σ := by
  classical
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  let s := Finset.univ.image (f ∘ y)
  have he : Ideal.span (s : Set (R ⧸ I)) = (Ideal.span (Set.range y)).map f := by
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp, Ideal.map_span]
  have hk : m.map f ∈ (Ideal.span (s : Set (R ⧸ I))).minimalPrimes := by
    rw [he, Ideal.minimalPrimes_map_of_surjective hf, I.mk_ker, sup_comm]
    exact ⟨m, hm, rfl⟩
  have hb := (h.quotient hi).length_le.trans (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hk)
  exact (ENat.natCast_le_natCast.mp hb).trans Finset.card_image_le

end Chain
end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification.Branch

variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra F K] [Algebra F E]
  [Algebra K E] {t : E} (b : Branch K E t) (D : Derivation F E E)
  (d : Derivation F K K) (he : ∀ x, D (algebraMap K E x) = algebraMap K E (d x))

def bounded (m : ℕ) := ∀ x ∈ b.ring, (b.π : E) ^ m * D x ∈ b.ring

include he in
theorem pole_bound : ∃ m, b.bounded D m := by
  classical
  obtain ⟨B, ⟨s, rfl⟩, hB, hfrac⟩ := b.generated
  choose l hl using fun x : E => b.clear (D x)
  let m := s.sup l
  let c := (b.π : E) ^ m
  have hc : c ∈ b.ring := b.ring.pow_mem b.π.property _
  have ha {x : E} (hx : x ∈ Algebra.adjoin K (↑s : Set E)) : c * D x ∈ b.ring := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := l) hx)
      change (b.π : E) ^ m * D x ∈ b.ring
      rw [show m = l x + k from hk, add_comm, pow_add, mul_assoc]
      exact b.ring.mul_mem (b.ring.pow_mem b.π.property _) (hl x)
    | algebraMap x => rw [he]; exact b.ring.mul_mem hc (b.ring.algebraMap_mem _)
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact b.ring.add_mem hx hy
    | mul x y hx hy ex ey =>
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm c x, mul_left_comm c y]
      exact b.ring.add_mem (b.ring.mul_mem (hB hx) ey) (b.ring.mul_mem (hB hy) ex)
  refine ⟨m, fun x hx => ?_⟩
  obtain ⟨p, q, hi, hr⟩ := hfrac ⟨x, hx⟩
  change x = (p : E) / (q : E) at hr
  change c * D x ∈ b.ring
  rw [hr, D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm c, mul_sub,
    mul_left_comm c (q : E), mul_left_comm c (p : E)]
  exact b.ring.mul_mem (b.ring.pow_mem hi _) (b.ring.sub_mem
    (b.ring.mul_mem (hB q.property) (ha p.property)) (b.ring.mul_mem (hB p.property) (ha q.property)))

variable [CharZero K] (ht : D t = 0)

omit [Algebra F K] in
include ht in
private theorem uniformizer : ∃ c x : b.ring, D (b.π : E) = (b.π : E) * c * D (x : E) := by
  obtain ⟨e, u, hu⟩ := b.factor
  let v : E := u.val
  let q : E := b.π
  have hh : D (q ^ (e + 1) * v) = 0 := by rw [← hu]; exact ht
  rw [D.leibniz, D.leibniz_pow] at hh
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ] at hh
  have hv : q * D v + (↑(e + 1) : E) * v * D q = 0 := by
    apply (mul_eq_zero.mp (show q ^ e * (q * D v + (↑(e + 1) : E) * v * D q) = 0 from ?_)).resolve_left
      (pow_ne_zero _ b.nonzero)
    calc
      _ = q ^ e * q * D v + v * ((↑(e + 1) : E) * (q ^ e * D q)) := by ring
      _ = _ := hh
  let k := ((↑(e + 1) : K))⁻¹
  let c : b.ring := -(algebraMap K b.ring k) * (u⁻¹).val
  have eqn : (c : E) * ((↑(e + 1) : E) * v) = -1 := by
    have hk : k * (↑(e + 1) : K) = 1 := inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero e)
    have hu' : ((u⁻¹).val : E) * v = 1 := congrArg Subtype.val (Units.inv_mul u)
    calc
      _ = -(algebraMap K E k * (↑(e + 1) : E)) * (((u⁻¹).val : E) * v) := by
        change (-(algebraMap K E k) * _) * _ = _
        ring
      _ = -1 := by rw [← map_natCast (algebraMap K E), ← map_mul, hk, map_one, hu', mul_one]
  refine ⟨c, u.val, ?_⟩
  change D q = q * (c : E) * D v
  calc
    _ = -((c : E) * ((↑(e + 1) : E) * v)) * D q := by rw [eqn, neg_neg, one_mul]
    _ = (c : E) * (-((↑(e + 1) : E) * v * D q)) := by ring
    _ = _ := by rw [neg_eq_of_add_eq_zero_left hv]; ring

include he ht in
theorem regular (a : b.ring) : D (a : E) ∈ b.ring := by
  obtain ⟨c, x, hu⟩ := b.uniformizer D ht
  have step (m : ℕ) (h : b.bounded D (m + 1)) : b.bounded D m := by
    intro y hy
    obtain ⟨z, hz⟩ := b.residue ⟨y, hy⟩
    let s := b.res ⟨y, hy⟩
    change y = algebraMap K E s + (b.π : E) * z at hz
    rw [hz, map_add, he, D.leibniz, smul_eq_mul, smul_eq_mul, hu]
    rw [show (b.π : E) ^ m * (algebraMap K E (d s) + ((b.π : E) * D (z : E) + (z : E) * ((b.π : E) * c * D (x : E)))) =
      (b.π : E) ^ m * algebraMap K E (d s) + ((b.π : E) ^ (m + 1) * D (z : E) + (z : E) * c * ((b.π : E) ^ (m + 1) * D (x : E))) by ring]
    exact b.ring.add_mem (b.ring.mul_mem (b.ring.pow_mem b.π.property _) (b.ring.algebraMap_mem _))
      (b.ring.add_mem (h _ z.property) (b.ring.mul_mem (b.ring.mul_mem z.property c.property) (h _ x.property)))
  obtain ⟨m, hm⟩ := b.pole_bound D d he
  induction m with
  | zero => simpa using hm _ a.property
  | succ m ih => exact ih (step m hm)

def lift (a : b.ring) : b.ring := ⟨D (a : E), b.regular D d he ht a⟩

theorem specialize (a : b.ring) : b.res (b.lift D d he ht a) = d (b.res a) := by
  obtain ⟨c, x, hu⟩ := b.uniformizer D ht
  obtain ⟨z, hz⟩ := b.residue a
  let g := b.lift D d he ht
  have h : g a = algebraMap K b.ring (d (b.res a)) + b.π * (g z + z * c * g x) := by
    apply Subtype.ext
    change D (a : E) = algebraMap K E _ + (b.π : E) * (D (z : E) + (z : E) * c * D (x : E))
    conv_lhs => rw [hz, map_add, he, D.leibniz, smul_eq_mul, smul_eq_mul, hu]
    ring
  change b.res (g a) = _
  rw [h, map_add, b.res.commutes, map_mul, b.zero, zero_mul, add_zero]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification.Branch
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

variable {F K E : Type u} [Field F] [Field K] [Field E]

def prolong [Algebra F K] [Algebra K E] (D : Derivation F K K) :
    K →+* TrivSqZeroExt E E where
  toFun x := (algebraMap K E x, algebraMap K E (D x))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by
    simp only [map_add]
    rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap K E) x y
    · change algebraMap K E (D (x * y)) =
        algebraMap K E x * algebraMap K E (D y) + algebraMap K E (D x) * algebraMap K E y
      simp [Derivation.leibniz, smul_eq_mul, mul_comm]

def extract [Algebra F E] (f : E →+* TrivSqZeroExt E E) (fst : ∀ x, (f x).fst = x)
    (zero : ∀ a : F, (f (algebraMap F E a)).snd = 0) : Derivation F E E where
  toFun x := (f x).snd
  map_add' x y := by simp
  map_smul' c x := by simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, fst, zero]
  map_one_eq_zero' := by change (f 1).snd = 0; simp
  leibniz' x y := by
    change (f (x * y)).snd = x • (f y).snd + y • (f x).snd
    simp [TrivSqZeroExt.snd_mul, fst, smul_eq_mul, mul_comm]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification.Chain
open Finset
open scoped Classical

variable {J : Type} [Fintype J] {R : J → Type*} [∀ j, CommRing (R j)] {S : Type*} [CommRing S]

theorem product (D : (∀ j, Ideal (R j)) → Ideal S) (hm : Monotone D)
    (hp : ∀ I, (∀ j, (I j).IsPrime) → (D I).IsPrime)
    (he : ∀ I I', (∀ j, (I j).IsPrime) → (∀ j, (I' j).IsPrime) → D I = D I' → I = I')
    {P Q : ∀ j, Ideal (R j)} (hq : ∀ j, (Q j).IsPrime) {n : ℕ} (h : ∀ j, Chain (P j) (Q j) n) :
    Chain (D P) (D Q) (Fintype.card J * n) := by
  let g (s : Finset J) j := if j ∈ s then Q j else P j
  have hg (s : Finset J) (j : J) : (g s j).IsPrime := by
    unfold g
    split
    · exact hq j
    · exact (h j).prime
  have step (s : Finset J) (j : J) (hj : j ∉ s) : Chain (D (g s)) (D (g (insert j s))) n := by
    let f (P : Ideal (R j)) := Function.update (g s) j P
    have hf (a : Ideal (R j)) (ha : a.IsPrime) (k : J) : (f a k).IsPrime := by
      by_cases e : k = j
      · subst k; simpa [f] using ha
      · simpa [f, e] using hg s k
    have hmono : Monotone f := by
      intro a b hab k
      by_cases e : k = j
      · subst k; simpa [f] using hab
      · simp [f, e]
    have hleft : f (P j) = g s := by
      funext k
      by_cases e : k = j
      · subst k; simp [f, g, hj]
      · simp [f, e]
    have hright : f (Q j) = g (insert j s) := by
      funext k
      by_cases e : k = j
      · subst k; simp [f, g]
      · simp [f, g, e]
    rw [← hleft, ← hright]
    apply (h j).transport (D ∘ f) (hm.comp hmono) (fun a ha => hp _ (hf a ha))
    intro a b ha hb heq
    simpa only [f, Function.update_self] using congrFun (he _ _ (hf a ha) (hf b hb) heq) j
  have aux (s : Finset J) : Chain (D (g ∅)) (D (g s)) (s.card * n) := by
    induction s using Finset.induction with
    | empty => rw [card_empty, zero_mul]; exact .nil (hp _ (hg _)) le_rfl
    | @insert j s hj ih =>
      rw [card_insert_of_notMem hj, Nat.succ_mul, add_comm]
      exact ih.append (step s j hj)
  simpa [g] using aux univ

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification.Chain
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
private theorem smooth (K E : Type u) [Field K] [Field E] [Algebra K E] [CharZero E] :
    Algebra.FormallySmooth K E := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K E
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1

private theorem section_of_smooth {A E : Type u} [CommRing A] [Field E] [Algebra A E]
    [Algebra.FormallySmooth A E] (q : A →+* TrivSqZeroExt E E)
    (hq : ∀ a, (q a).fst = algebraMap A E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      ∀ a : A, f (algebraMap A E a) = q a := by
  let : Algebra A (TrivSqZeroExt E E) := q.toAlgebra
  let π : TrivSqZeroExt E E →ₐ[A] E :=
    { (TrivSqZeroExt.fstHom E E E).toRingHom with commutes' := hq }
  have ep : Function.Surjective π := fun x => ⟨(x, 0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, TrivSqZeroExt.kerIdeal_sq E E⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) π ep hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π ep hn, f.commutes⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem lift_independent {K E : Type u} [Field K] [Field E] [Algebra K E] [CharZero E]
    {ι : Type w} {x : ι → E} (hx : AlgebraicIndependent K x) (v : ι → E)
    (d : K →+* TrivSqZeroExt E E) (hd : ∀ a, (d a).fst = algebraMap K E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      (∀ a : K, f (algebraMap K E a) = d a) ∧ ∀ i, (f (x i)).snd = v i := by
  let A := Algebra.adjoin K (Set.range x)
  let L := IntermediateField.adjoin K (Set.range x)
  have : Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth L E := smooth L E
  have : Algebra.FormallySmooth A E := .comp A L E
  let y : ι → TrivSqZeroExt E E := fun i => (x i, v i)
  let φ := MvPolynomial.eval₂Hom d y
  have hC (r : K) : φ (MvPolynomial.C r) = d r := MvPolynomial.eval₂Hom_C d y r
  have hX (i : ι) : φ (MvPolynomial.X i) = y i := MvPolynomial.eval₂Hom_X' d y i
  let π := (TrivSqZeroExt.fstHom E E E).toRingHom
  have hh : π.comp φ = (MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [hC, π] using hd a
    · intro i
      simp [hX, π, y]
      rfl
  let q : A →+* TrivSqZeroExt E E := φ.comp hx.aevalEquiv.symm.toRingHom
  have eval (p : MvPolynomial ι K) : q (hx.aevalEquiv p) = φ p := by
    change φ (hx.aevalEquiv.symm (hx.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hq (a : A) : (q a).fst = algebraMap A E a := by
    obtain ⟨p, rfl⟩ := hx.aevalEquiv.surjective a
    rw [eval, hx.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hh p
  obtain ⟨f, hf, hf'⟩ := section_of_smooth q hq
  have hp (p : MvPolynomial ι K) : f (MvPolynomial.aeval x p) = φ p := by
    rw [← hx.algebraMap_aevalEquiv, hf', eval]
  refine ⟨f, hf, ?_, ?_⟩
  · intro a
    simpa [hC] using hp (MvPolynomial.C a)
  · intro i
    simpa [hX, y] using congrArg TrivSqZeroExt.snd (hp (MvPolynomial.X i))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
variable {F K E : Type u} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]

theorem extend_derivation [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {ι : Type w} {x : ι → E} (h : AlgebraicIndependent K x) (D : Derivation F K K) (v : ι → E) :
    ∃ D' : Derivation F E E, (∀ a, D' (algebraMap K E a) = algebraMap K E (D a)) ∧
      ∀ i, D' (x i) = v i := by
  obtain ⟨f, hf, hc, hi⟩ := lift_independent h v (prolong D) (fun _ => rfl)
  have extend (x : K) : (f (algebraMap K E x)).snd = algebraMap K E (D x) := by rw [hc]; rfl
  have hz (a : F) : (f (algebraMap F E a)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply F K E, extend, D.map_algebraMap, map_zero]
  exact ⟨extract f hf hz, extend, hi⟩

theorem derivation_of_independent {ι : Type w} {x : ι → E}
    (hx : AlgebraicIndependent K x) (v : ι → E) :
    ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  obtain ⟨D, _, h⟩ := extend_derivation hx (0 : Derivation K K K) v
  exact ⟨D, h⟩

theorem exists_derivation_extension [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {t : E} (ht : Transcendental K t) (D : Derivation F K K) :
    ∃ D' : Derivation F E E,
      (∀ x, D' (algebraMap K E x) = algebraMap K E (D x)) ∧ D' t = 0 := by
  have h : AlgebraicIndependent K (fun _ : Unit => t) := algebraicIndependent_unique_type_iff.mpr ht
  obtain ⟨D', he, hzero⟩ := extend_derivation h D (fun _ => 0)
  exact ⟨D', he, hzero ()⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
abbrev Free (K : Type u) [Field K] (σ : Type) := AlgebraicClosure (FractionRing (MvPolynomial σ K))

namespace Free

variable (K : Type u) [Field K] (σ : Type)

private abbrev P := MvPolynomial σ K
private abbrev R := FractionRing (P K σ)

def point (i : σ) : Free K σ :=
  algebraMap (R K σ) (Free K σ) (algebraMap (P K σ) (R K σ) (MvPolynomial.X i))

private theorem injective_map {A B : Type u} [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] [Algebra A B] [IsScalarTower K A B] {x : σ → A}
    (h : AlgebraicIndependent K x) (hf : Function.Injective (algebraMap A B)) :
    AlgebraicIndependent K (fun i => algebraMap A B (x i)) :=
  h.map' (f := IsScalarTower.toAlgHom K A B) hf

theorem independent : AlgebraicIndependent K (point K σ) := by
  have hr := injective_map K σ (MvPolynomial.algebraicIndependent_X σ K)
    (IsFractionRing.injective (P K σ) (R K σ))
  exact injective_map K σ hr (algebraMap (R K σ) (Free K σ)).injective

variable {K} {F : Type u} [Field F] [Algebra F K] [CharZero K]

theorem derivation (D : Derivation F K K) :
    ∃ D' : Derivation F (Free K σ) (Free K σ),
      (∀ a, D' (algebraMap K (Free K σ) a) = algebraMap K (Free K σ) (D a)) ∧
      ∀ i, D' (point K σ i) = 0 :=
  extend_derivation (independent K σ) D (fun _ => 0)

end Free
end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial

variable {F K : Type u} [Field F] [Field K] [Algebra F K] {ι : Type}

theorem derivation_aeval [Fintype ι] (D : Derivation F K K) (a : ι → K)
    (p : MvPolynomial ι F) :
    D (aeval a p) = ∑ j, aeval a (pderiv j p) * D (a j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Pi.single_apply, apply_ite]

noncomputable def jacobian (G : ι → MvPolynomial ι F) (a : ι → K) : Matrix ι ι K :=
  fun i j => aeval a (pderiv j (G i))

theorem isUnit_jacobian [CharZero K] [Fintype ι] [DecidableEq ι]
    (G : ι → MvPolynomial ι F) (a : ι → K)
    (ha : AlgebraicIndependent F (fun i => aeval a (G i))) :
    IsUnit (jacobian G a) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro v
  obtain ⟨D, hD⟩ := derivation_of_independent ha v
  refine ⟨fun j => D (a j), funext fun i => ?_⟩
  exact (derivation_aeval D a (G i)).symm.trans (hD i)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

open scoped IntermediateField.algebraAdjoinAdjoin

theorem curve {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero K]
    (R : Subalgebra K E) [IsFractionRing R E] (fg : R.FG) (t : R)
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin K {(t : E)}) E) :
    ∃ B : Subalgebra K E, B.FG ∧ B ≤ (integralClosure R E).restrictScalars K ∧
      (t : E) ∈ B ∧ IsFractionRing B E ∧ IsDedekindDomain B := by
  classical
  let A := Algebra.adjoin K {(t : E)}
  let F := IntermediateField.adjoin K {(t : E)}
  have : IsPrincipalIdealRing A := by
    unfold A
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    let f := Polynomial.aeval (R := K) (t : E)
    exact IsPrincipalIdealRing.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : Algebra.FiniteType K R := R.fg_iff_finiteType.mp fg
  have : Algebra.EssFiniteType R E := .of_isLocalization E (nonZeroDivisors R)
  have : Algebra.EssFiniteType K E := .comp K R E
  have : Algebra.EssFiniteType F E := .of_comp K F E
  have : Algebra.IsAlgebraic F E := alg
  have : Module.Finite F E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let C := integralClosure A E
  let : SMul A C := @Algebra.toSMul A C _ _ C.algebra
  have _ : IsScalarTower A C E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite A C := IsIntegralClosure.finite A F E C
  have ft : Algebra.FiniteType K C :=
    (Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton (t : E))).trans
      (inferInstance : Algebra.FiniteType A C)
  refine ⟨C.restrictScalars K, (Subalgebra.fg_iff_finiteType _).mpr ft, ?_, ?_,
    IsIntegralClosure.isFractionRing_of_finite_extension A F E C,
    integralClosure.isDedekindDomain A F E⟩
  · have h : A ≤ R := Algebra.adjoin_le (Set.singleton_subset_iff.mpr t.property)
    let _ := (Subalgebra.inclusion h).toAlgebra
    have : IsScalarTower A R E := Subalgebra.inclusion.isScalarTower_right h E
    exact fun x hx => (show IsIntegral A x from hx).tower_top
  · exact isIntegral_algebraMap (R := A) (A := E)
      (x := ⟨(t : E), Algebra.self_mem_adjoin_singleton K (t : E)⟩)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open IsDiscreteValuationRing

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
    (O : Subalgebra K E) [IsFractionRing O E] [IsDiscreteValuationRing O]

theorem mem_or_inv (x : E) : x ∈ O ∨ x⁻¹ ∈ O := by
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact Or.inl (hy ▸ y.property)
  · exact Or.inr (hy ▸ y.property)

private theorem clear_denominator (π : O) (hirr : Irreducible π) (x : E) :
    ∃ m : ℕ, (π : E) ^ m * x ∈ O := by
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective O x
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨m, u, hu⟩ := eq_unit_mul_pow_irreducible hb' hirr
  have hf : π ^ m = (u⁻¹ : Oˣ).val * b := by rw [hu]; simp
  have ht : (π : E) ^ m = ((u⁻¹ : Oˣ).val : E) * (b : E) := congrArg Subtype.val hf
  refine ⟨m, ?_⟩
  change (a : E) / (b : E) = x at he
  rw [ht, ← he, mul_assoc, mul_div_cancel₀ _ (show (b : E) ≠ 0 by simpa)]
  exact O.mul_mem (u⁻¹ : Oˣ).val.property a.property

def discreteBranch (φ : O →ₐ[K] K) (t : O) (hne : t ≠ 0) (hz : φ t = 0)
    (gen : ∃ B : Subalgebra K E, B.FG ∧ B ≤ O ∧
      ∀ x : O, ∃ a b : B, (b : E)⁻¹ ∈ O ∧ (x : E) = (a : E) / (b : E)) : Branch K E (t : E) := by
  let π := (exists_irreducible O).choose
  have hirr : Irreducible π := (exists_irreducible O).choose_spec
  have hker : RingHom.ker φ = Ideal.span {π} :=
    (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ
      (fun x => ⟨algebraMap K O x, by simp⟩))).trans ((irreducible_iff_uniformizer π).mp hirr)
  refine ⟨O, φ, mem_or_inv O, π, by simpa using hirr.ne_zero, ?_, ?_, ?_, clear_denominator O π hirr, gen⟩
  · change π ∈ RingHom.ker φ
    rw [hker, Ideal.mem_span_singleton]
  · intro x
    have hx : x - algebraMap K O (φ x) ∈ RingHom.ker φ := by simp
    rw [hker, Ideal.mem_span_singleton] at hx
    obtain ⟨b, hb⟩ := hx
    exact ⟨b, congrArg Subtype.val (sub_eq_iff_eq_add'.mp hb)⟩
  · obtain ⟨m, u, hu⟩ := eq_unit_mul_pow_irreducible hne hirr
    cases m with
    | zero =>
      have ht : IsUnit t := by rw [hu, pow_zero, mul_one]; exact u.isUnit
      exact ((ht.map φ).ne_zero hz).elim
    | succ m =>
      rw [mul_comm] at hu
      exact ⟨m, u, congrArg Subtype.val hu⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end
end

section
universe u

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  (B D : Subalgebra K E) [IsFractionRing B E] [IsDedekindDomain B]

theorem local_branch (fg : B.FG) (h : B ≤ D) (δ : D →ₐ[K] K)
    (t : B) (hne : t ≠ 0) (hz : δ (Subalgebra.inclusion h t) = 0) :
    ∃ b : Branch K E (t : E), ∃ l : D ≤ b.ring, ∀ x : D, b.res ⟨x.val, l x.property⟩ = δ x := by
  let f := Subalgebra.inclusion h
  let ψ := δ.comp f
  let P := RingHom.ker ψ
  have : P.IsPrime := RingHom.ker_isPrime _
  have hP : P ≠ ⊥ := by
    intro hh
    have ht : t ∈ P := hz
    rw [hh] at ht
    exact hne ht
  let A := Localization.subalgebra.ofField E P.primeCompl P.primeCompl_le_nonZeroDivisors
  let O := A.restrictScalars K
  have : IsFractionRing O E := inferInstanceAs (IsFractionRing A E)
  have : IsDiscreteValuationRing O := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP A
  have lift : B ≤ O := fun x hx => A.algebraMap_mem (⟨x, hx⟩ : B)
  let g := Subalgebra.inclusion lift
  have units : ∀ x : P.primeCompl, IsUnit (ψ x.val) := fun x => isUnit_iff_ne_zero.mpr x.property
  let φ : O →ₐ[K] K := (IsLocalization.liftAlgHom units : A →ₐ[K] K)
  have restrict (x : B) : φ (g x) = ψ x := IsLocalization.lift_eq (S := A) units x
  have ne (b : B) (hb : ψ b ≠ 0) : (b : E) ≠ 0 := by
    intro he
    exact hb (by rw [show b = 0 from Subtype.ext he, map_zero])
  have inv (b : B) (hb : ψ b ≠ 0) : (b : E)⁻¹ ∈ O :=
    ⟨1, b, hb, by simp⟩
  have fraction (x : E) (hx : x ∈ O) : ∃ a b : B, ψ b ≠ 0 ∧ x = (a : E) / (b : E) := by
    obtain ⟨a, b, hb, he⟩ := hx
    exact ⟨a, b, hb, he.trans (div_eq_mul_inv ..).symm⟩
  have gen : ∃ S : Subalgebra K E, S.FG ∧ S ≤ O ∧
      ∀ x : O, ∃ a b : S, (b : E)⁻¹ ∈ O ∧ (x : E) = (a : E) / (b : E) := by
    refine ⟨B, fg, lift, fun x => ?_⟩
    obtain ⟨a, b, hb, he⟩ := fraction x.val x.property
    exact ⟨a, b, inv b hb, he⟩
  have le : D ≤ O := by
    intro x hx
    by_cases he : x = 0
    · rw [he]; exact O.zero_mem
    rcases mem_or_inv O x with hin | hin
    · exact hin
    obtain ⟨a, b, hb, hfrac⟩ := fraction _ hin
    have heq : x * (a : E) = b := by
      rw [← (eq_div_iff (ne b hb)).mp hfrac, ← mul_assoc, mul_inv_cancel₀ he, one_mul]
    have eq : (⟨x, hx⟩ : D) * f a = f b := Subtype.ext heq
    have hg : ψ a ≠ 0 := by
      intro hn
      apply hb
      change δ (f b) = 0
      rw [← eq, map_mul, show δ (f a) = 0 from hn, mul_zero]
    rw [(eq_div_iff (ne a hg)).mpr heq, div_eq_mul_inv]
    exact O.mul_mem (lift b.property) (inv a hg)
  have he (x : D) : φ ⟨x.val, le x.property⟩ = δ x := by
    obtain ⟨a, b, hb, hx⟩ := fraction _ (le x.property)
    have eq := (eq_div_iff (ne b hb)).mp hx
    have hx₁ : (⟨x.val, le x.property⟩ : O) * g b = g a := Subtype.ext eq
    have hx₂ : x * f b = f a := Subtype.ext eq
    apply mul_right_cancel₀ hb
    calc
      _ = ψ a := by rw [← restrict, ← map_mul, hx₁, restrict]
      _ = _ := by change δ (f a) = δ x * δ (f b); rw [← map_mul, hx₂]
  have ht : g t ≠ 0 := fun he => hne (Subtype.ext (congrArg (fun x : O => x.val) he))
  exact ⟨discreteBranch O φ (g t) ht ((restrict t).trans hz) gen, le, he⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

private theorem extend_integral {K R S : Type*} [Field K] [IsAlgClosed K]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S]
    [IsScalarTower K R S] [FaithfulSMul R S] [Algebra.IsIntegral R S]
    (δ : R →ₐ[K] K) : ∃ φ : S →ₐ[K] K, ∀ x, φ (algebraMap R S x) = δ x := by
  have : (RingHom.ker δ).IsMaximal := RingHom.ker_isMaximal_of_surjective δ
    (fun a => ⟨algebraMap K R a, δ.commutes a⟩)
  obtain ⟨I, hI, ho⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) (RingHom.ker δ)
  let q := Ideal.Quotient.mkₐ K I
  have h (x : R) : algebraMap K (S ⧸ I) (δ x) = q (algebraMap R S x) := by
    rw [← q.commutes, IsScalarTower.algebraMap_apply K R S]
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    change _ ∈ Ideal.under R I
    rw [← (Ideal.liesOver_iff _ _).mp ho]
    simp
  have : Algebra.IsIntegral K (S ⧸ I) := ⟨by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact IsIntegral.map_of_comp_eq δ.toRingHom q.toRingHom (RingHom.ext h)
      (Algebra.IsIntegral.isIntegral x)⟩
  let f : (S ⧸ I) →ₐ[K] K := IsAlgClosed.lift
  exact ⟨f.comp q, fun x => by rw [AlgHom.comp_apply, ← h, f.commutes]; rfl⟩

theorem extend_point {K E : Type*} [Field K] [Field E] [Algebra K E] [IsAlgClosed K]
    (R : Subalgebra K E) (δ : R →ₐ[K] K) :
    ∃ φ : ((integralClosure R E).restrictScalars K) →ₐ[K] K,
      ∀ (x : R) (hx : (x : E) ∈ integralClosure R E), φ ⟨x.val, hx⟩ = δ x := by
  let : SMul R (integralClosure R E) :=
    @Algebra.toSMul R _ _ _ (integralClosure R E).algebra
  let : SMul K (integralClosure R E) :=
    @Algebra.toSMul K _ _ _ (integralClosure R E).algebra'
  have _ : IsScalarTower K R (integralClosure R E) := inferInstance
  have _ : FaithfulSMul R (integralClosure R E) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
      intro x y h
      exact Subtype.ext (congrArg (fun z : integralClosure R E => (z : E)) h))
  obtain ⟨φ, hφ⟩ := extend_integral (S := integralClosure R E) δ
  exact ⟨φ, fun x _ => hφ x⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification

theorem exists_branch {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero K] [IsAlgClosed K]
    (R : Subalgebra K E) [IsFractionRing R E] (fg : R.FG) (δ : R →ₐ[K] K)
    (t : R) (ht : t ≠ 0) (hδ : δ t = 0)
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin K {(t : E)}) E) :
    ∃ b : Branch K E (t : E), ∃ h : R ≤ b.ring, ∀ a : R, b.res ⟨a.val, h a.property⟩ = δ a := by
  let D := (integralClosure R E).restrictScalars K
  have hR : R ≤ D := fun x hx => isIntegral_algebraMap (R := R) (A := E) (x := ⟨x, hx⟩)
  obtain ⟨B, hB, inc, mem, frac, ded⟩ := curve R fg t alg
  obtain ⟨φ, hφ⟩ := extend_point R δ
  let x : B := ⟨t.val, mem⟩
  have hx : x ≠ 0 := fun hn => ht (Subtype.ext (congrArg (fun x : B => x.val) hn))
  have hz : φ (Subalgebra.inclusion inc x) = 0 := (hφ t _).trans hδ
  obtain ⟨b, hb, h⟩ := local_branch B D hB inc φ x hx hz
  exact ⟨b, hR.trans hb, fun a => (h ⟨a.val, hR a.property⟩).trans (hφ a _)⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial

variable {K : Type*} {σ : Type} [Field K]

abbrev maxPoint (x : σ → K) : Ideal (MvPolynomial σ K) := RingHom.ker (eval x)

def Isolated (x : σ → K) (I : Ideal (MvPolynomial σ K)) : Prop := maxPoint x ∈ I.minimalPrimes

def comb [CharZero K] {B : Type} [Fintype B] (y : B → MvPolynomial σ K) (a : B → ℚ) :=
  ∑ i, C (a i : K) * y i

def offset {Z W : Type} (β : Z → K) (i : Z) : MvPolynomial (Z ⊕ W) K := X (.inl i) - C (β i)

def diagonalIdeal {J Z : Type} {W : J → Type} (I : ∀ j, Ideal (MvPolynomial (Z ⊕ W j) K)) :
    Ideal (MvPolynomial (Z ⊕ (Σ j, W j)) K) :=
  ⨆ j, (I j).map (rename (Sum.map id (Sigma.mk j)))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {B σ : Type} [Fintype B]
    (y : B → MvPolynomial σ K)

theorem comb_mem (a : B → ℚ) : comb y a ∈ Ideal.span (Set.range y) := by
  exact Submodule.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))

private def bad (P : Ideal (MvPolynomial σ K)) : Submodule ℚ (B → ℚ) where
  carrier := {a | comb y a ∈ P}
  zero_mem' := (by simp [comb]); add_mem' := by
    intro a b ha hb
    change comb y (a + b) ∈ P
    simpa only [comb, Pi.add_apply, Rat.cast_add, map_add, add_mul, Finset.sum_add_distrib] using P.add_mem ha hb
  smul_mem' := by
    intro c a ha
    change comb y (c • a) ∈ P
    simpa only [comb, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, map_mul, mul_assoc, Finset.mul_sum]
      using P.mul_mem_left (C (c : K)) ha

private theorem coeff_one (i : B) : comb y (fun j => if j = i then 1 else 0) = y i := by
  unfold comb
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem avoid [Finite σ] {I m : Ideal (MvPolynomial σ K)}
    (h : m ∈ (I ⊔ Ideal.span (Set.range y)).minimalPrimes) :
    ∃ a, ∀ P ∈ I.minimalPrimes, P < m → comb y a ∉ P := by
  let t := {P | P ∈ I.minimalPrimes ∧ P < m}
  have : Finite ↥t := (I.finite_minimalPrimes_of_isNoetherianRing.subset (fun P (h : P ∈ t) => h.1)).to_subtype
  have hb (P : t) : bad y P.val ≠ ⊤ := by
    intro e
    have hs : Ideal.span (Set.range y) ≤ P.val := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [← coeff_one y i]
      change (fun j => if j = i then 1 else 0) ∈ bad y P.val
      rw [e]; exact Submodule.mem_top
    exact P.2.2.not_ge (h.2 ⟨P.2.1.1.1, sup_le P.2.1.1.2 hs⟩ P.2.2.le)
  have : Infinite ℚ := Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun P : t => bad y P.val) hb
  exact ⟨a, fun P hp hm => ha ⟨P, hp, hm⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {σ B : Type} [Fintype σ] [Fintype B]
    (x : σ → K) (y : B → MvPolynomial σ K)

private theorem span_cons {A R : Type*} [CommRing R] {d : ℕ} (f : A → R) (a : A) (b : Fin d → A) :
    Ideal.span (Set.range (f ∘ Fin.cons a b)) = Ideal.span {f a} ⊔ Ideal.span (Set.range (f ∘ b)) := by
  rw [Set.range_comp, Set.range_comp, Fin.range_cons, Set.image_insert_eq, Ideal.span_insert]

theorem cut {I : Ideal (MvPolynomial σ K)} (h : Isolated x (I ⊔ (Ideal.span (Set.range y)))) {d : ℕ}
    (hd : ∀ p, I ≤ p → ¬Chain p (maxPoint x) (d + 1)) :
    ∃ A : Fin d → B → ℚ, Isolated x (I ⊔ Ideal.span (Set.range (fun t => comb y (A t)))) := by
  induction d generalizing I with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [Set.range_eq_empty, Ideal.span_empty, sup_bot_eq]
    refine ⟨⟨h.1.1, le_sup_left.trans h.1.2⟩, ?_⟩
    intro p hp hm
    by_contra hn
    exact hd p hp.2 (.cons hp.1 (lt_of_le_not_ge hm hn) (.nil h.1.1 le_rfl))
  | succ d ih =>
    obtain ⟨a, ha⟩ := avoid y h
    let J := I ⊔ Ideal.span {comb y a}
    have he : J ⊔ (Ideal.span (Set.range y)) = I ⊔ (Ideal.span (Set.range y)) := by
      rw [show J = _ from rfl, sup_assoc, sup_eq_right.mpr (Ideal.span_singleton_le_iff_mem _ |>.mpr (comb_mem y a))]
    have short (p : Ideal (MvPolynomial σ K)) (hp : J ≤ p) (hc : Chain p (maxPoint x) (d + 1)) : False := by
      have := hc.prime
      obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hp : I ≤ p)
      have hlt : q < p := lt_of_le_of_ne hle fun eq =>
        ha q hq (hle.trans_lt hc.lt) (by
          rw [eq]
          exact (le_sup_right.trans hp : Ideal.span {comb y a} ≤ p) (Ideal.subset_span rfl))
      exact hd q hq.1.2 (.cons hq.1.1 hlt hc)
    obtain ⟨A, hA⟩ := ih (he.symm ▸ h) short
    refine ⟨Fin.cons a A, ?_⟩
    change Isolated x (I ⊔ Ideal.span (Set.range (comb y ∘ Fin.cons a A)))
    rw [span_cons, ← sup_assoc]
    exact hA

omit [CharZero K] in
theorem point_height_le : ((maxPoint x)).height ≤ Fintype.card σ := by
  have : ((maxPoint x)).IsPrime := RingHom.ker_isPrime _
  have h := Ideal.height_le_ringKrullDim_of_isPrime (I := (maxPoint x))
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    ENat.card_eq_coe_fintype_card] at h
  exact_mod_cast h

theorem square_system (h : Isolated x (Ideal.span (Set.range y))) :
    ∃ A : σ → B → ℚ, Isolated x (Ideal.span (Set.range (fun j => comb y (A j)))) := by
  have short (p : Ideal (MvPolynomial σ K)) (_ : ⊥ ≤ p) (hc : Chain p (maxPoint x) (Fintype.card σ + 1)) : False := by
    have ht := hc.length_le.trans (point_height_le x)
    exact Nat.not_succ_le_self _ (ENat.natCast_le_natCast.mp ht)
  obtain ⟨A, hA⟩ := cut x y (I := ⊥) (by rwa [bot_sup_eq]) short
  let e := Fintype.equivFin σ
  refine ⟨A ∘ e, ?_⟩
  rw [bot_sup_eq] at hA
  change Isolated x (Ideal.span (Set.range ((fun j => comb y (A j)) ∘ e)))
  rwa [Set.range_comp, e.surjective.range_eq, Set.image_univ]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial

variable {K : Type*} {σ : Type} [Field K]

theorem point_le (x : σ → K) (P : Ideal (MvPolynomial σ K))
    (h : ∀ i, X i - C (x i) ∈ P) : maxPoint x ≤ P := by
  let q := Ideal.Quotient.mk P
  have e : q = (q.comp C).comp (eval x) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp only [RingHom.comp_apply, eval_X]
      exact Ideal.Quotient.eq.mpr (h i)
  intro p hp
  change eval x p = 0 at hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p = 0
  rw [e, RingHom.comp_apply, hp, map_zero]

theorem Isolated.map {L : Type*} [Field L] {x : σ → K} {I : Ideal (MvPolynomial σ K)}
    (h : Isolated x I) (f : K →+* L) : Isolated (f ∘ x) (I.map (MvPolynomial.map f)) := by
  refine ⟨⟨RingHom.ker_isPrime _, Ideal.map_le_iff_le_comap.mpr ?_⟩, ?_⟩
  · intro p hp
    change eval (f ∘ x) (MvPolynomial.map f p) = 0
    have hx : eval x p = 0 := h.1.2 hp
    rw [← map_eval, hx, map_zero]
  · intro P hP hle
    have : P.IsPrime := hP.1
    have hp : maxPoint x ≤ P.comap (MvPolynomial.map f) := by
      apply h.2 ⟨Ideal.comap_isPrime _ _, Ideal.map_le_iff_le_comap.mp hP.2⟩
      intro p hm
      have hz : eval (f ∘ x) (MvPolynomial.map f p) = 0 := hle hm
      change eval x p = 0
      apply f.injective
      rw [map_eval, hz, map_zero]
    apply point_le
    intro i
    have hm : X i - C (x i) ∈ maxPoint x := by simp [maxPoint]
    have hz : MvPolynomial.map f (X i - C (x i)) ∈ P := hp hm
    simpa using hz

variable {J Z : Type} {W : J → Type}

def difference (j₀ : J) (p : {j // j ≠ j₀} × Z) : MvPolynomial (Σ j, Z ⊕ W j) K :=
  X ⟨p.1.1, Sum.inl p.2⟩ - X ⟨j₀, Sum.inl p.2⟩

theorem Isolated.separate {β : Z → K} {w : ∀ j, W j → K}
    {I : ∀ j, Ideal (MvPolynomial (Z ⊕ W j) K)}
    (h : Isolated (Sum.elim β (fun x => w x.1 x.2)) (diagonalIdeal I)) (j₀ : J) :
    Isolated (fun x : (Σ j, Z ⊕ W j) => Sum.elim β (w x.1) x.2)
      ((⨆ j, (I j).map (rename (@Sigma.mk J (fun k => Z ⊕ W k) j))) ⊔
        Ideal.span (Set.range (difference j₀))) := by
  let x : Z ⊕ (Σ j, W j) → K := Sum.elim β (fun a => w a.1 a.2)
  let y : (Σ j, Z ⊕ W j) → K := fun a => Sum.elim β (w a.1) a.2
  let s : Z ⊕ (Σ j, W j) → (Σ j, Z ⊕ W j) :=
    Sum.elim (fun z => ⟨j₀, .inl z⟩) (fun a => ⟨a.1, .inr a.2⟩)
  have he : y ∘ s = x := by funext a; cases a <;> rfl
  refine ⟨⟨RingHom.ker_isPrime _, sup_le (iSup_le fun j => ?_) (Ideal.span_le.mpr ?_)⟩, ?_⟩
  · apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    have hblock : (I j).map (rename (Sum.map id (Sigma.mk j))) ≤ diagonalIdeal I :=
      le_iSup (fun k => (I k).map (rename (Sum.map id (Sigma.mk k)))) j
    have hz : eval x (rename (Sum.map id (Sigma.mk j)) p) = 0 :=
      h.1.2 (hblock (Ideal.mem_map_of_mem _ hp))
    have hem : y ∘ Sigma.mk j = x ∘ Sum.map id (Sigma.mk j) := by
      funext a; cases a <;> rfl
    change eval y (rename (Sigma.mk j) p) = 0
    rwa [eval_rename, hem, ← eval_rename]
  · rintro _ ⟨a, rfl⟩
    change eval y (difference j₀ a) = 0
    simp [difference, y]
  · intro P hP hle
    have : P.IsPrime := hP.1
    have hd (j : J) (z : Z) :
        X ⟨j, Sum.inl z⟩ - X ⟨j₀, Sum.inl z⟩ ∈ P := by
      by_cases hj : j = j₀
      · subst j; simp
      · exact (le_sup_right.trans hP.2) (Ideal.subset_span ⟨(⟨j, hj⟩, z), rfl⟩)
    have hs : diagonalIdeal I ≤ P.comap (rename s) := by
      refine iSup_le fun j => Ideal.map_le_iff_le_comap.mpr ?_
      intro p hp
      let q := Ideal.Quotient.mk P
      have heq : (q.comp (rename s).toRingHom).comp
          (rename (Sum.map id (Sigma.mk j))).toRingHom =
          q.comp (rename (Sigma.mk j)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · rintro (z | v)
          · simpa [s] using (Ideal.Quotient.eq.mpr (hd j z)).symm
          · simp [s]
      have hj : (I j).map (rename (@Sigma.mk J (fun k => Z ⊕ W k) j)) ≤ P :=
        (iSup_le_iff.mp (le_sup_left.trans hP.2)) j
      change rename s (rename (Sum.map id (Sigma.mk j)) p) ∈ P
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact (RingHom.congr_fun heq p).trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (hj (Ideal.mem_map_of_mem _ hp)))
    have hm : maxPoint x ≤ P.comap (rename s) := by
      apply h.2 ⟨Ideal.comap_isPrime _ _, hs⟩
      intro p hp
      have hz : eval y (rename s p) = 0 := hle hp
      rwa [eval_rename, he] at hz
    have hh (i : Z ⊕ (Σ j, W j)) : X (s i) - C (x i) ∈ P := by
      have hz : rename s (X i - C (x i)) ∈ P := hm (by simp [maxPoint])
      simpa using hz
    apply point_le
    rintro ⟨j, z | v⟩
    · simpa [s, x] using P.add_mem (hd j z) (hh (.inl z))
    · exact hh (.inr ⟨j, v⟩)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial Finset
open scoped Classical

variable {K : Type*} [Field K] {σ : Type} (x : σ → K)

private def fixAt (s : Finset σ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun j => if j ∈ s then C (x j) else X j)

private theorem fix_insert (s : Finset σ) (i : σ) (hi : i ∉ s) :
    RingHom.ker (fixAt x s) < RingHom.ker (fixAt x (insert i s)) := by
  let a := fixAt x s
  let b := fixAt x (insert i s)
  have he : b.comp a = b := by
    apply algHom_ext
    intro j
    by_cases h : j ∈ s <;> simp [a, b, fixAt, h]
  refine lt_of_le_of_ne ?_ ?_
  · intro z hz
    change a z = 0 at hz
    change b z = 0
    rw [← he, AlgHom.comp_apply, hz, map_zero]
  · intro h
    have hz : X i - C (x i) ∈ RingHom.ker b := by simp [b, fixAt]
    rw [show RingHom.ker b = RingHom.ker a from h.symm] at hz
    have ha : X i - C (x i) = (0 : MvPolynomial σ K) := by simpa [a, fixAt, hi] using hz
    have := congrArg (eval (fun _ => x i + 1)) ha
    simp at this

theorem height_maxPoint [Fintype σ] : (Fintype.card σ : ℕ∞) ≤ (maxPoint x).height := by
  have bound (s : Finset σ) : (s.card : ℕ∞) ≤ (RingHom.ker (fixAt x s)).height := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have lt := fix_insert x s i hi
      let _ := RingHom.ker_isPrime (fixAt x s)
      let _ := RingHom.ker_isPrime (fixAt x (insert i s))
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact (add_le_add_left ih _).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)
  have eq : (aeval x).comp (fixAt x univ) = aeval x := by
    apply algHom_ext
    intro i
    simp [fixAt]
  refine (bound univ).trans (Ideal.height_mono ?_)
  intro z hz
  change fixAt x univ z = 0 at hz
  change aeval x z = 0
  rw [← eq, AlgHom.comp_apply, hz, map_zero]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
open scoped Classical
variable {K : Type*} [Field K] {σ : Type} (G : σ → MvPolynomial σ K) (c : σ → K)

def perturb (i : σ) : MvPolynomial (Option σ) K :=
  rename some (G i) - X none * C (c i)

def fixedZero (x : σ → K) (i : Option σ) := i.elim 0 x

theorem perturb_prime [Fintype σ] {x : σ → K} (hx : Isolated x (Ideal.span (Set.range G))) :
    ∃ P : Ideal (MvPolynomial (Option σ) K), P.IsPrime ∧ P ≤ maxPoint (fixedZero x) ∧
      (∀ i, perturb G c i ∈ P) ∧ X none ∉ P := by
  let z := fixedZero x
  let M := maxPoint z
  let I := Ideal.span (Set.range (perturb G c))
  have h : I ≤ M := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hg : eval x (G i) = 0 := hx.1.2 (Ideal.subset_span ⟨i, rfl⟩)
    change eval z (perturb G c i) = 0
    simp [perturb, eval_rename, z, fixedZero, Function.comp_def, hg]
  have : M.IsPrime := RingHom.ker_isPrime _
  obtain ⟨P, hP, hm⟩ := Ideal.exists_minimalPrimes_le h
  have : P.IsPrime := hP.1.1
  have hs i : perturb G c i ∈ P := hP.1.2 (Ideal.subset_span ⟨i, rfl⟩)
  refine ⟨P, hP.1.1, hm, hs, fun ht => ?_⟩
  let Q := P.comap (rename some)
  have he : Ideal.span (Set.range G) ≤ Q := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change rename some (G i) ∈ P
    simpa [perturb] using P.add_mem (hs i) (P.mul_mem_right (C (c i)) ht)
  have hle : Q ≤ maxPoint x := by
    intro q hq
    have hh : eval z (rename some q) = 0 := hm hq
    rw [eval_rename] at hh
    exact hh
  have inv := hx.2 ⟨Ideal.comap_isPrime _ _, he⟩ hle
  have eq : M ≤ P := by
    apply point_le
    rintro (_|i)
    · simpa [z, fixedZero] using ht
    · have hp : rename some (X i - C (x i)) ∈ P := inv (by simp [maxPoint])
      simpa [z, fixedZero] using hp
  have lower := (height_maxPoint z).trans (Ideal.height_mono eq)
  have upper := Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_range _) hP
  have small : (Set.range (perturb G c)).ncard ≤ Fintype.card σ := by
    simpa using Set.ncard_image_le (f := perturb G c) (s := Set.univ)
  have le : Fintype.card (Option σ) ≤ Fintype.card σ := by
    exact_mod_cast (lower.trans upper).trans (show (_ : ℕ∞) ≤ Fintype.card σ by exact_mod_cast small)
  rw [Fintype.card_option] at le
  omega

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
open scoped Classical
variable {K E : Type u} [Field K] [Field E] [Algebra K E] {σ : Type}

theorem transcendental_of_residue (R : Subalgebra K E) (f : R →ₐ[K] K)
    (t : R) (hn : t ≠ 0) (hz : f t = 0) : Transcendental K (t : E) := by
  intro h
  let p := minpoly K (t : E)
  have ht : Polynomial.aeval t p = 0 := by
    apply Subtype.ext
    change R.val (Polynomial.aeval t p) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact minpoly.aeval _ _
  have hp := congrArg f ht
  rw [← Polynomial.aeval_algHom_apply, hz, map_zero] at hp
  have he : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa using hp
  exact minpoly.coeff_zero_ne_zero h.isIntegral (fun h => hn (Subtype.ext h)) he

structure Deformation (G : σ → MvPolynomial σ K) (c x : σ → K) where
  E : Type u
  [field : Field E]
  [alg : Algebra K E]
  ring : Subalgebra K E
  [fraction : IsFractionRing ring E]
  fg : ring.FG
  res : ring →ₐ[K] K
  t : ring
  nonzero : t ≠ 0
  zero : res t = 0
  y : σ → ring
  point : ∀ i, res (y i) = x i
  ray : ∀ i, aeval (fun j => (y j : E)) (G i) = (t : E) * algebraMap K E (c i)
  generates : IntermediateField.adjoin K (insert (t : E) (Set.range (fun i => (y i : E)))) = ⊤

instance proofInstance043_2 : ProjectionType (@Deformation.field) := @Deformation.field
instance proofInstance043_3 : ProjectionType (@Deformation.alg) := @Deformation.alg
instance proofInstance043_4 : ProjectionType (@Deformation.fraction) := @Deformation.fraction

private theorem generates {ι : Type} (f : MvPolynomial ι K →ₐ[K] E) [IsFractionRing f.range E] :
    IntermediateField.adjoin K (Set.range (f ∘ X)) = ⊤ := by
  have h : f.range ≤ (IntermediateField.adjoin K (Set.range (f ∘ X))).toSubalgebra := by
    have := IntermediateField.algebra_adjoin_le_adjoin K (Set.range (f ∘ X))
    rwa [Algebra.adjoin_range_eq_range_aeval, ← aeval_unique f] at this
  apply top_unique
  intro z _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective f.range z
  exact IntermediateField.div_mem _ (h a.property) (h b.property)

private theorem generated {ι : Type} [Finite ι] (f : MvPolynomial ι K →ₐ[K] E) : f.range.FG := by
  let s := Set.range (f ∘ X)
  have hs : s.Finite := Set.finite_range _
  refine ⟨hs.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, show s = Set.range (f ∘ X) from rfl,
    Algebra.adjoin_range_eq_range_aeval, ← aeval_unique f]

theorem exists_deformation [Fintype σ] (G : σ → MvPolynomial σ K) (c x : σ → K)
    (h : Isolated x (Ideal.span (Set.range G))) : Nonempty (Deformation G c x) := by
  classical
  obtain ⟨P, hP, hm, hs, ht⟩ := perturb_prime G c h
  have : P.IsPrime := hP
  let A := MvPolynomial (Option σ) K ⧸ P
  let E := FractionRing A
  let f := (IsScalarTower.toAlgHom K A E).comp (Ideal.Quotient.mkₐ K P)
  have ker (z : MvPolynomial (Option σ) K) : f z = 0 ↔ z ∈ P := by
    change algebraMap A E (Ideal.Quotient.mk P z) = 0 ↔ _
    rw [← map_zero (algebraMap A E), (IsFractionRing.injective A E).eq_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have hf : IsFractionRing f.range E := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective K P a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective K P b
    exact ⟨f.rangeRestrict a, f.rangeRestrict b, rfl⟩
  let _ := hf
  let z := fixedZero x
  have he : RingHom.ker f.rangeRestrict.toRingHom ≤ RingHom.ker (aeval z).toRingHom := by
    intro g hg
    exact hm ((ker g).mp (congrArg Subtype.val hg))
  let δ := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective (aeval z) he
  let y (i : Option σ) := f.rangeRestrict (X i)
  have hd i : δ (y i) = z i := by simp [δ, y]
  refine ⟨{ E := E
            ring := f.range
            fg := generated f
            res := δ
            t := y none
            nonzero := fun he => ht ((ker _).mp (congrArg Subtype.val he))
            zero := hd none
            y := y ∘ some
            point := fun i => hd (some i)
            ray := ?_
            generates := ?_ }⟩
  · intro i
    have hi := (ker _).mpr (hs i)
    rw [aeval_unique f, perturb, map_sub, map_mul, aeval_X, aeval_C, aeval_rename, sub_eq_zero] at hi
    exact hi
  · have eq : Set.range (f ∘ X) = insert (y none : E) (Set.range (fun i => (y (some i) : E))) := by
      ext t
      constructor
      · rintro ⟨_|i, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨i, rfl⟩
      · rintro (rfl|⟨i, rfl⟩)
        · exact ⟨none, rfl⟩
        · exact ⟨some i, rfl⟩
    exact eq ▸ generates f

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
open MvPolynomial
open scoped Classical
variable {K : Type*} [Field K]

private theorem isolate_coordinates [IsAlgClosed K] {σ : Type} [Finite σ]
    {I : Ideal (MvPolynomial σ K)} {x : σ → K} (hx : I ≤ maxPoint x)
    (h : ∀ i, ∃ s : Finset K, ∀ y : σ → K, I ≤ maxPoint y → y i ∈ s) :
    Isolated x I := by
  refine ⟨⟨RingHom.ker_isPrime _, hx⟩, fun P hP hle => point_le x P fun i => ?_⟩
  have : P.IsPrime := hP.1
  obtain ⟨s, hs⟩ := h i
  have hp : ∏ a ∈ s, (X i - C a) ∈ P := by
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=K) P]
    intro y hy
    have ht : I ≤ maxPoint y := fun p hm => hy p (hP.2 hm)
    rw [map_prod]
    exact Finset.prod_eq_zero (hs y ht) (by simp)
  obtain ⟨a, _, ha⟩ := Ideal.IsPrime.prod_mem_iff.mp hp
  have he : x i = a := by simpa [maxPoint, sub_eq_zero] using hle ha
  rwa [he]

variable {J Z : Type} {W : J → Type}
    (I : ∀ j, Ideal (MvPolynomial (Z ⊕ W j) K))

private theorem diagonal_eval (y : Z ⊕ (Σ j, W j) → K) :
    diagonalIdeal I ≤ maxPoint y ↔ ∀ j, I j ≤
      maxPoint (Sum.elim (y ∘ Sum.inl) (fun a => y (.inr ⟨j, a⟩))) := by
  have he (j : J) : (maxPoint y).comap (rename (Sum.map id (Sigma.mk j))) =
      maxPoint (Sum.elim (y ∘ Sum.inl) (fun a => y (.inr ⟨j, a⟩))) := by
    have e : y ∘ Sum.map id (Sigma.mk j) = Sum.elim (y ∘ Sum.inl) (fun a => y (.inr ⟨j, a⟩)) := by
      funext i; cases i <;> rfl
    ext p
    change eval y (rename _ p) = 0 ↔ eval _ p = 0
    rw [eval_rename, e]
  simp only [diagonalIdeal, iSup_le_iff, Ideal.map_le_iff_le_comap, he]

theorem isolate_family [IsAlgClosed K] [Fintype J] [Fintype Z] [∀ j, Fintype (W j)]
    (β : Z → K) (w : ∀ j, W j → K) (hw : ∀ j, I j ≤ maxPoint (Sum.elim β (w j)))
    (hf : ∀ j, Set.Finite {y : W j → K | I j ≤ maxPoint (Sum.elim β y)})
    (hu : ∀ z, (∀ j, ∃ y : W j → K, I j ≤ maxPoint (Sum.elim z y)) → z = β) :
    Isolated (Sum.elim β (fun x => w x.1 x.2)) (diagonalIdeal I) ∧
      ∀ j, Isolated (Sum.elim β (w j)) (I j ⊔ Ideal.span (Set.range (offset β))) := by
  have witness (j : J) (a : W j) :
      ∃ s : Finset K, ∀ y, I j ≤ maxPoint (Sum.elim β y) → y a ∈ s :=
    ⟨(hf j).toFinset.image (fun y => y a), fun y hy =>
      Finset.mem_image.mpr ⟨y, (hf j).mem_toFinset.mpr hy, rfl⟩⟩
  constructor
  · have out (y : Z ⊕ (Σ j, W j) → K) (hy : diagonalIdeal I ≤ maxPoint y) :
        y ∘ Sum.inl = β :=
      hu _ (fun j => ⟨_, (diagonal_eval I y).mp hy j⟩)
    let x : Z ⊕ (Σ j, W j) → K := Sum.elim β (fun x => w x.1 x.2)
    have he : diagonalIdeal I ≤ maxPoint x := (diagonal_eval I x).mpr hw
    refine isolate_coordinates he ?_
    rintro (i | ⟨j, a⟩)
    · exact ⟨{β i}, fun y hy => Finset.mem_singleton.mpr (congrFun (out y hy) i)⟩
    · obtain ⟨s, hs⟩ := witness j a
      refine ⟨s, fun y hy => hs (fun b => y (.inr ⟨j, b⟩)) ?_⟩
      rw [← out y hy]
      exact (diagonal_eval I y).mp hy j
  · intro j
    let A := I j ⊔ Ideal.span (Set.range (offset β))
    have hit : A ≤ maxPoint (Sum.elim β (w j)) := by
      refine sup_le (hw j) (Ideal.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩
      simp [maxPoint, offset]
    have out (y : Z ⊕ W j → K) (hy : A ≤ maxPoint y) (i : Z) : y (.inl i) = β i := by
      have he := (le_sup_right.trans hy) (Ideal.subset_span ⟨i, rfl⟩)
      simpa [maxPoint, offset, sub_eq_zero] using he
    apply isolate_coordinates hit
    rintro (i|a)
    · exact ⟨{β i}, fun y hy => Finset.mem_singleton.mpr (out y hy i)⟩
    · obtain ⟨s, hs⟩ := witness j a
      refine ⟨s, fun y hy => hs (y ∘ Sum.inr) ?_⟩
      have he : Sum.elim β (y ∘ Sum.inr) = y := by
        funext b
        cases b with
        | inl i => exact (out y hy i).symm
        | inr v => rfl
      rw [he]
      exact le_sup_left.trans hy

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Verification
end
end
