import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book015
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book017
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book019
import Mathlib.Topology.Instances.Real.Lemmas
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Sphere Real Filter Finset
open scoped Topology

private theorem probe_bound (U C η : ℝ) (hU : 0 ≤ U) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ w δ : ℝ, 0 ≤ w → w ≤ U → 0 ≤ δ →
      (∀ g ≤ n, δ * log (Fintype.card (Level 1 g)) ≤ w * entropy * sqrt g + C * log n) →
      δ ≤ w + η := by
  have hc := entropy_pos
  let b := entropy * η / 2
  have hb : 0 < b := by unfold b; positivity
  let a := b / (U + η)
  have ha : 0 < a := div_pos hb (by positivity)
  have hprod : a * (U + η) = b := div_mul_cancel₀ _ (by positivity)
  have ha' : a < entropy := by
    apply (div_lt_iff₀ (show 0 < U + η by positivity)).mpr
    unfold b
    nlinarith
  have hlev := (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (entropy_attained ha)
  have herr := ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 2)).const_mul_left C).bound hb
  filter_upwards [hlev, tendsto_natCast_atTop_atTop.eventually herr, eventually_gt_atTop 0]
    with n hn hl hn₀
  intro w δ hw hw' hd h
  obtain ⟨g, hg, ht⟩ := hn
  simp only [Function.comp_apply, sq_sqrt (Nat.cast_nonneg n), Nat.cast_le] at hg ht
  have he : C * log n ≤ b * sqrt n := by
    apply le_trans (le_abs_self _)
    simpa only [norm_eq_abs, ← sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg _)] using hl
  have hk : δ * (entropy - a) ≤ w * entropy + b := by
    apply (mul_le_mul_iff_left₀ (show 0 < sqrt (n : ℝ) by positivity)).mp
    calc
      _ ≤ δ * log (Fintype.card (Level 1 g)) := by rw [mul_assoc]; gcongr
      _ ≤ w * entropy * sqrt g + C * log n := h g hg
      _ ≤ w * entropy * sqrt n + b * sqrt n := by gcongr
      _ = _ := (add_mul _ _ _).symm
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr ha')).mp
  have := mul_le_mul_of_nonneg_left hw' ha.le
  unfold b at hprod hk
  linarith

variable {I : Type*} [Fintype I]

theorem uniform_gap (D₀ U C : ℝ) (hU : 0 ≤ U) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (D : ℝ) (w : ℕ → I → ℝ) (B : ℕ → ℝ), D ≤ D₀ →
      (∀ m ≥ N, 0 ≤ B m) → (∀ m ≥ N, ∀ i, 0 ≤ w m i ∧ w m i ≤ U) →
      (∀ m ≥ N, ∃ δ : I → ℝ, (∀ i, 0 ≤ δ i) ∧ D ≤ ∑ i, δ i ^ 2 ∧
        ∀ i g, g ≤ m → δ i * log (Fintype.card (Level 1 g)) ≤
          w m i * entropy * sqrt g + C * log m) →
      (∀ m ≥ N, (∑ i, w m i ^ 2) * ((m : ℝ) / (m + 1)) ≤ 2 * (B (m + 1) - B m)) →
      D < 2 * (B n / n) + ε := by
  let L := (Fintype.card I : ℝ) * (2 * U + 1)
  have hL : 0 ≤ L := by unfold L; positivity
  let η := min 1 ((ε / 4) / (L + 1))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη' : η ≤ 1 := min_le_left _ _
  have hLη : L * η < ε / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < L + 1)).mp (show η ≤ _ from min_le_right _ _)
    linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((eventually_ge_atTop N).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (D₀ / (ε / 4))).and (probe_bound U C η hU hη)))
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (D₀ * M / (ε / 2))] with n hn hn₀ hlarge
  intro D w B hD₀ hB hw ht hstep
  have step (m : ℕ) (hm : M ≤ m) : D - ε / 2 ≤ 2 * (B (m + 1) - B m) := by
    obtain ⟨hN, hm', hb⟩ := hM m hm
    obtain ⟨δ, hδ, hD, hprobe⟩ := ht m hN
    have hi (i : I) : δ i ^ 2 ≤ w m i ^ 2 + (2 * U + 1) * η := by
      have hh := hb _ _ (hw m hN i).1 (hw m hN i).2 (hδ i) (hprobe i)
      have := pow_le_pow_left₀ (hδ i) hh 2
      nlinarith only [this, mul_le_mul_of_nonneg_right (hw m hN i).2 hη.le,
        mul_le_mul_of_nonneg_right hη' hη.le]
    have hh := hD.trans (sum_le_sum (fun i _ => hi i))
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at hh
    have hb' : D - ε / 4 ≤ ∑ i, w m i ^ 2 := by unfold L at hLη; linarith
    refine le_trans ?_ (hstep m hN)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity : 0 < ε / 4)] at hm'
    linarith only [mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg m), hε, hm', hD₀]
  have accum (k : ℕ) (hk : M ≤ k) : (D - ε / 2) * (k : ℝ) - D₀ * M ≤ 2 * B k := by
    induction k, hk using Nat.le_induction with
    | base =>
      have := mul_le_mul_of_nonneg_right (show D - ε / 2 ≤ D₀ by linarith) (Nat.cast_nonneg M)
      linarith only [this, hB M (hM M le_rfl).1]
    | succ k hk ih => push_cast; linarith only [ih, step k hk]
  rw [div_lt_iff₀ (half_pos hε)] at hlarge
  rw [← mul_div_assoc, ← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)]
  linarith only [hlarge, accum n hn]

theorem optimizer_limits {D U C : ℝ} (hU : 0 ≤ U) (r : I → ℝ)
    (w : ℕ → I → ℝ) (B : ℕ → ℝ)
    (hpos : ∀ᶠ n in atTop, 0 ≤ B n)
    (hw : ∀ᶠ n in atTop, ∀ i, 0 ≤ w n i ∧ w n i ≤ U)
    (ht : ∀ᶠ n : ℕ in atTop, ∃ δ : I → ℝ, (∀ i, 0 ≤ δ i) ∧ D ≤ ∑ i, δ i ^ 2 ∧
      ∀ i g, g ≤ n → δ i * log (Fintype.card (Level 1 g)) ≤
        w n i * entropy * sqrt g + C * log n)
    (hu : ∀ᶠ n : ℕ in atTop, 2 * (B n / n) + ∑ i, (w n i - r i) ^ 2 ≤ D)
    (hl : ∀ᶠ n : ℕ in atTop, (∑ i, w n i ^ 2) * ((n : ℝ) / (n + 1)) ≤ 2 * (B (n + 1) - B n)) :
    (∀ i, Tendsto (fun n => w n i) atTop (𝓝 (r i))) ∧
      Tendsto (fun n => B n / n) atTop (𝓝 (D / 2)) := by
  have hB : Tendsto (fun n => B n / n) atTop (𝓝 (D / 2)) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hpos.and (hw.and (ht.and hl)))
      filter_upwards [uniform_gap (I := I) D U C hU N (D - 2 * a) (by linarith)] with n hn
      have := hn D w B le_rfl (fun m hm => (hN m hm).1) (fun m hm => (hN m hm).2.1)
        (fun m hm => (hN m hm).2.2.1) (fun m hm => (hN m hm).2.2.2)
      linarith
    · intro a ha
      filter_upwards [hu] with n hn
      have : 0 ≤ ∑ i, (w n i - r i) ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
      linarith
  refine ⟨fun i => ?_, hB⟩
  have h₀ : Tendsto (fun n => D - 2 * (B n / n)) atTop (𝓝 0) := by
    convert (hB.const_mul 2).const_sub D using 1
    congr 1; ring
  have hsq : Tendsto (fun n => (w n i - r i) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ h₀
    filter_upwards [hu] with n hn
    have := single_le_sum (fun j (_ : j ∈ univ) => sq_nonneg (w n j - r j)) (mem_univ i)
    linarith
  apply tendsto_sub_nhds_zero_iff.mp
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_eq_abs, sqrt_sq_eq_abs, sqrt_zero] using hsq.sqrt

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral
open scoped Classical

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]
variable {Y : Type*} [MetricSpace Y] {x : A → Y} {P : Tensor F A → ℝ}

def ExtendsAt (P : Tensor F A → ℝ) (x : A → Y) : Prop :=
  ∀ D : ℝ, 0 < D → (∀ a b, dist (x a) (x b) ≤ D) → Realized x P D

theorem ExtendsAt.prices (h : ExtendsAt P x) {U : Type} [Fintype U]
    [DecidableEq U] [Nonempty U] (z : U → Y) :
    ∃ d : ℝ, 0 ≤ d ∧ ∃ f : Tensor F (A ⊕ U) →+* ℝ, Monotone f ∧
      (∀ T, P T * Real.log 2 = d * Real.log (f (Tensor.pad U T))) ∧
      ∀ i j, d * Tensor.dist f i j = dist (Sum.elim x z i) (Sum.elim x z j) := by
  let r (i : (A ⊕ U) × (A ⊕ U)) := dist (Sum.elim x z i.1) (Sum.elim x z i.2)
  obtain ⟨B, hB⟩ := (Set.finite_range r).bddAbove
  let D := max B 1
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb (i j : A ⊕ U) : dist (Sum.elim x z i) (Sum.elim x z j) ≤ D :=
    (hB ⟨(i, j), rfl⟩).trans (le_max_left _ _)
  have hh := h D hd (fun i j => hb (.inl i) (.inl j))
  obtain ⟨_, ⟨d, h₀, f, hf, rfl⟩, he, he'⟩ := hh.2 U z
    (fun i j => (hb i j).trans (by linarith))
  refine ⟨d, h₀.1, f, hf, ?_, he'⟩
  intro T
  rw [← he, Tensor.values, mul_assoc, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']

variable (X : A → Type) [∀ i, Fintype (X i)]

def tablePrice (P : Tensor F A → ℝ) (T : (∀ i, X i) → F) : ℝ :=
  P (Tensor.ofRaw (Raw.ofTable X T)) * Real.log 2

theorem ExtendsAt.cut (h : ExtendsAt P x) (T : (∀ i, X i) → F) (B : Finset A)
    {J : Type} [Fintype J] (L R : J → (∀ i, X i) → F)
    (hs : ∀ v, T v = ∑ j, L j v * R j v)
    (hl : ∀ j v w, (∀ i ∈ B, v i = w i) → L j v = L j w)
    (hr : ∀ j v w, (∀ i ∉ B, v i = w i) → R j v = R j w) (m o : Y) :
    tablePrice X P T ≤ dist o m * Real.log (Fintype.card J) +
      ∑ i, dist (if i ∈ B then m else o) (x i) * Real.log (Fintype.card (X i)) := by
  let z (b : Bool) := if b then m else o
  obtain ⟨d, hd, f, hf, he, hw⟩ := h.prices z
  let U := Raw.ofTable X T
  unfold tablePrice
  rw [he]
  by_cases hU : Tensor.ofRaw U = 0
  · rw [show Tensor.ofRaw (Raw.ofTable X T) = 0 from hU, (Tensor.padding Bool).zero,
      map_zero, Real.log_zero, mul_zero]
    positivity
  have hJ : 0 < Fintype.card J := by
    by_contra! hj
    have : IsEmpty J := Fintype.card_eq_zero_iff.mp (by omega)
    apply hU
    refine (Tensor.ofRaw_eq_zero _).mpr ?_
    change ∀ v : (∀ i, X i), (Raw.ofTable X T).coeff v = 0
    simp [hs]
  let a : A ⊕ Bool := .inr true
  let b : A ⊕ Bool := .inr false
  let p (i : A) := if i ∈ B then a else b
  have hm : Tensor.place p (Tensor.ofRaw U) ≤ Tensor.wire F a b (Fintype.card J) :=
    Tensor.separated_le X T (· ∈ B) L R hs hl hr a b
  have hcut := Real.log_le_log (Tensor.price_place_pos f hf p hU) (hf hm)
  rw [Tensor.price_wire f hf _ _ hJ, Real.log_rpow (Nat.cast_pos.mpr hJ)] at hcut
  have hc := mul_le_mul_of_nonneg_left hcut hd
  rw [← mul_assoc, hw, show Sum.elim x z a = m from rfl, show Sum.elim x z b = o from rfl,
    dist_comm m o] at hc
  have ht := (abs_sub_le_iff.mp (Tensor.price_transport f hf U hU p Sum.inl)).2
  rw [Tensor.place_inl] at ht
  have hh := mul_le_mul_of_nonneg_left ht hd
  simp only [mul_sub, Finset.mul_sum, ← mul_assoc, hw, Sum.elim_inl] at hh
  have hp (i : A) : Sum.elim x z (p i) = if i ∈ B then m else o := by
    by_cases hi : i ∈ B <;> simp [p, hi, z, a, b]
  simp only [hp] at hh
  change _ ≤ ∑ i, dist (if i ∈ B then m else o) (x i) * Real.log (Fintype.card (X i)) at hh
  change d * Real.log (f (Tensor.pad Bool (Tensor.ofRaw U))) ≤ _
  linarith only [hc, hh]

theorem ExtendsAt.span (h : ExtendsAt P x) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ (X : A → Type) [∀ i, Fintype (X i)]
      (T : (∀ i, X i) → F) (s : Finset ((∀ i, X i) → F)),
      0 < tablePrice X P T → T ∈ Submodule.span F (s : Set _) →
      ∃ v ∈ s, tablePrice X P T ≤ tablePrice X P v + d * Real.log s.card := by
  obtain ⟨d, hd, f, hf, he, _⟩ := h.prices x
  refine ⟨d, hd, fun X _ T s hp ht => ?_⟩
  let V (v : (∀ i, X i) → F) := Tensor.ofRaw (Raw.ofTable X v)
  let val (v : (∀ i, X i) → F) := f (Tensor.pad A (V v))
  have hprice (v) : tablePrice X P v = d * Real.log (val v) := he _
  have hpos : 0 < val T := by
    have hn : 0 ≤ val T := by simpa using hf (Tensor.zero_le (Tensor.pad A (V T)))
    refine lt_of_le_of_ne hn (fun hz => ?_)
    simp [hprice, ← hz] at hp
  obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp ht
  have hrel : V T ≤ ∑ v ∈ s, V v := by
    rw [← Finset.sum_coe_sort]
    apply Tensor.span_le X T Subtype.val (fun v => c v.val)
    intro z
    have hh := congrFun hc z
    rw [Finset.sum_coe_sort s (fun v => c v * v z)]
    simpa [Finset.sum_apply] using hh.symm
  have subadd (u : Finset ((∀ i, X i) → F)) :
      f (Tensor.pad A (∑ v ∈ u, V v)) ≤ ∑ v ∈ u, val v := by
    induction u using Finset.induction with
    | empty => simp [(Tensor.padding A).zero]
    | @insert v u hv ih =>
      rw [Finset.sum_insert hv, Finset.sum_insert hv]
      have ha := hf ((Tensor.padding A).pad_add_le (V v) (∑ w ∈ u, V w))
      rw [map_add] at ha
      exact ha.trans (add_le_add_right ih _)
  have hsum : val T ≤ ∑ v ∈ s, val v :=
    (hf (((Tensor.padding A).le_iff _ _).mpr hrel)).trans (subadd s)
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he => by
    rw [he, Finset.sum_empty] at hsum
    exact hpos.not_ge hsum
  obtain ⟨v, hv, hm⟩ := Finset.exists_max_image s val hne
  have hh : val T ≤ s.card * val v := calc
    _ ≤ ∑ u ∈ s, val u := hsum
    _ ≤ ∑ _u ∈ s, val v := Finset.sum_le_sum hm
    _ = _ := by simp
  have hsc : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hv' : 0 < val v := (mul_pos_iff_of_pos_left hsc).mp (hpos.trans_le hh)
  have hl := Real.log_le_log hpos hh
  rw [Real.log_mul hsc.ne' hv'.ne'] at hl
  refine ⟨v, hv, ?_⟩
  rw [hprice, hprice, ← mul_add, add_comm]
  exact mul_le_mul_of_nonneg_left hl hd

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Sphere Spectral Filter
open scoped Topology

def width (e : ℕ) := Sphere.entropy * Real.sqrt e

theorem width_nonneg (e : ℕ) : 0 ≤ width e :=
  mul_nonneg entropy_pos.le (Real.sqrt_nonneg _)

theorem width_sq (e : ℕ) : width e ^ 2 = entropy ^ 2 * e := by
  rw [width, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

def sphereForm (z : A → F) (e : A → ℕ) (x : States 1 e) : F :=
  wick (fun i j => fieldKernel (z i.1, i.2) (z j.1, j.2)) (inputs x)

def sphereTensor (z : A → F) (e : A → ℕ) : Tensor F A :=
  Tensor.ofRaw (Raw.ofTable (fun i => Level 1 (e i)) (sphereForm z e))

def spherePrice (P : Tensor F A → ℝ) (z : A → F) (e : A → ℕ) : ℝ :=
  tablePrice (fun i => Level 1 (e i)) P (sphereForm z e)

def Saturation (F : Type) [Field F] (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (x : A → Y) (o : Y), Bary x o →
    ∀ z : A → F, Function.Injective z →
    ∃ P : Tensor F A → ℝ, ExtendsAt P x ∧ ∃ e : ℕ → A → ℕ,
      (∀ i, Tendsto (fun n => width (e n i) / (n : ℝ)) atTop (𝓝 (dist o (x i)))) ∧
      Tendsto (fun n => spherePrice P z (e n) / (n : ℝ)) atTop (𝓝 (∑ i, dist o (x i) ^ 2))

variable {Y : Type*} [MetricSpace Y] {x : A → Y} {P : Tensor F A → ℝ}

theorem ExtendsAt.spherePrice_nonneg (h : ExtendsAt P x) (z : A → F) (e : A → ℕ) :
    0 ≤ spherePrice P z e := by
  obtain ⟨d, hd, f, hf, he, _⟩ := h.prices x
  unfold spherePrice tablePrice
  rw [he]
  apply mul_nonneg hd
  generalize Tensor.pad (K := F) (S := A) A _ = T
  by_cases hT : T = 0
  · simp [hT]
  exact Real.log_nonneg (Tensor.value_one_le hf hT)

theorem ExtendsAt.spherePrice_le (h : ExtendsAt P x) (z : A → F) (e : A → ℕ) (o : Y) :
    spherePrice P z e ≤ ∑ i, dist o (x i) * width (e i) := by
  have hc := h.cut (fun i => Level 1 (e i)) (sphereForm z e) ∅
    (fun (_ : Unit) _ => 1) (fun _ v => sphereForm z e v)
    (by simp) (by simp) (fun _ v w he => congrArg _ (funext (fun i => he i (by simp)))) o o
  simp only [dist_self, zero_mul, zero_add, ite_self] at hc
  exact hc.trans (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (entropy_bound _) dist_nonneg))

theorem ExtendsAt.spherePrice_zero (h : ExtendsAt P x) {z : A → F} {e : A → ℕ}
    (he : sphereForm z e = 0) : spherePrice P z e = 0 := by
  have ht : Tensor.ofRaw (Raw.ofTable (fun i => Level 1 (e i)) (sphereForm z e)) = 0 := by
    refine (Tensor.ofRaw_eq_zero _).mpr ?_
    change ∀ v : States 1 e, (Raw.ofTable (fun i => Level 1 (e i)) (sphereForm z e)).coeff v = 0
    simp [he]
  obtain ⟨d, hd, f, hf, hp, _⟩ := h.prices x
  rw [spherePrice, tablePrice, ht, hp, (Tensor.padding A).zero, map_zero, Real.log_zero, mul_zero]

omit [DecidableEq A] [Nonempty A] in
theorem sphereForm_vacuum (z : A → F) : sphereForm z (fun _ => 0) ≠ 0 := by
  let w : States 1 (fun _ : A => 0) := fun _ => ⟨⟨[], by simp⟩, rfl⟩
  intro h
  have he := congrFun h w
  have hw : marksAt w = fun _ => [] := rfl
  have hf (l : List A) : l.flatMap (marksAt w) = [] := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.flatMap_cons, ih, hw]; rfl
  simp [sphereForm, inputs, hf] at he

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Sphere Spectral Filter

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

def objective (P : Tensor F A → ℝ) (z : A → F) (n : ℕ) (e : A → ℕ) : ℝ :=
  spherePrice P z e - (∑ i, width (e i) ^ 2) / (2 * n)

def Controlled (F : Type) [Field F] (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (x : A → Y) (o : Y), Bary x o →
    ∀ z : A → F, Function.Injective z →
    ∃ P : Tensor F A → ℝ, ExtendsAt P x ∧ ∀ R : ℝ, 0 < R → ∃ C : ℝ,
      ∀ᶠ n : ℕ in atTop, ∀ e : A → ℕ, (∀ h, objective P z n h ≤ objective P z n e) →
        (∀ i, (e i : ℝ) ≤ R * (n : ℝ) ^ 2) → sphereForm z e ≠ 0 →
        ∃ δ : A → ℝ, (∀ i, 0 ≤ δ i) ∧ (∑ i, dist o (x i) ^ 2) ≤ ∑ i, δ i ^ 2 ∧
          ∀ i g, g ≤ n → δ i * Real.log (Fintype.card (Level 1 g)) ≤
            width (e i) * width g / n + C * Real.log n

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral

def BoundedForms (F : Type) [Field F] : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (f : Tensor F A →+* ℝ),
    Monotone f → ∀ z : A → F, Function.Injective z →
    ∀ (B : ℝ) (t : A ⊕ Unit → ℝ), (∀ i, 0 ≤ t i ∧ t i ≤ t (.inr ())) →
    (∀ e, f (sphereTensor z e) ≤ Real.exp (B + ∑ i, t (.inl i) * (e i : ℝ))) →
    ∀ s : F, s ∉ Set.range z → ∀ (M : ℕ) (w : List (A ⊕ Unit → ℕ)),
    (∀ e ∈ w, ∀ i, e i ≤ M) → ∀ T, Tensor.pad Unit T ≤
      (w.map (sphereTensor (Sum.elim z (fun _ => s)))).prod →
    f T ≤ (w.map (fun e => ((M : ℝ) + 2) ^ (Fintype.card A + 8) *
      Real.exp (B + ∑ i, t i * (e i : ℝ)))).prod

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral

def VarianceTest (F : Type) [Field F] (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nontrivial A] (x : A → Y) (o : Y),
    Bary x o → ∃ d : ℝ, 0 ≤ d ∧ ∃ f : Tensor F A →+* ℝ, Monotone f ∧
      ExtendsAt (Tensor.values d f) x ∧
      ∀ g : Tensor F (A ⊕ Unit) →+* ℝ, Monotone g →
        (∀ T, g (Tensor.pad Unit T) = f T) →
        (∑ i, dist o (x i) ^ 2) ≤ ∑ i, (d * Tensor.dist g (.inl i) (.inr ())) ^ 2

def BoundedExtension (F : Type) [Field F] : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (f : Tensor F A →+* ℝ),
    Monotone f → ∀ z : A → F, Function.Injective z →
    ∀ (B t : ℝ), 0 ≤ t →
    (∀ e, f (sphereTensor z e) ≤ Real.exp (B + ∑ i, t * (e i : ℝ))) →
    ∀ M : ℕ, ∃ g : Tensor F (A ⊕ Unit) →+* ℝ, Monotone g ∧
      (∀ T, g (Tensor.pad Unit T) = f T) ∧
      ∀ (s : F), s ∉ Set.range z → ∀ e : A ⊕ Unit → ℕ, (∀ i, e i ≤ M) →
        g (sphereTensor (Sum.elim z (fun _ => s)) e) ≤
          ((M : ℝ) + 2) ^ (Fintype.card A + 8) * Real.exp (B + ∑ i, t * (e i : ℝ))

def WireProbe (F : Type) [Field F] : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (z : A → F), Function.Injective z →
    ∀ (e : A → ℕ) (i : A) (q : ℕ),
      let H := ⌊Sphere.width q (e i)⌋₊
      ∃ T : Finset F, (∀ s ∈ T, s ∉ Set.range z) ∧
        T.card ≤ 1 + Fintype.card A * ((∑ j, e j) + H + q) ∧
        Tensor.pad Unit (sphereTensor z e) * Tensor.wire F (.inl i) (.inr ())
          (Fintype.card (Sphere.Level 1 q)) ≤
          ∑ h ∈ Finset.range (H + 1), ∑ s ∈ T,
            sphereTensor (Sum.elim z (fun _ => s)) (Sum.elim (Function.update e i h) (fun _ => q))

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Insertion

open Finset Sphere Sphere.Motion
open scoped Classical

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A]

def marks (z : A → F) : Finset F := univ.image z
def mark (z : A → F) (i : A) : ↥(marks z) := ⟨z i, mem_image_of_mem _ (mem_univ i)⟩

abbrev energy (e : A → ℕ) (g : ℕ) : A ⊕ Unit → ℕ := Sum.elim e (fun _ => g)

def add {e : A → ℕ} (x : States 1 e) {g : ℕ} (w : Level 1 g) : States 1 (energy e g)
  | .inl i => x i
  | .inr _ => w

def changeAt {e : A → ℕ} (i : A) (x : States 1 e) {h : ℕ} (w : Level 1 h) :
    States 1 (Function.update e i h) := fun j =>
  ⟨Function.update (fun l => (x l).val) i w.val j, by
    by_cases hj : j = i
    · subst j
      simpa using w.2
    · simpa [hj] using (x j).2⟩

omit [Fintype A] in
@[simp] theorem changeAt_val {e : A → ℕ} (i : A) (x : States 1 e) {h : ℕ} (w : Level 1 h) (j : A) :
    (changeAt i x w j).val = if j = i then w.val else (x j).val := by
  simp [changeAt, Function.update_apply]

def rest (z : A → F) (i : A) {e : A → ℕ} (x : States 1 e) : List (↥(marks z) × Mode 1) :=
  (univ.erase i).toList.flatMap (fun j => (x j).val.val.map (mark z j, ·))

omit [Field F] in
theorem rest_avoids (z : A → F) (hz : Function.Injective z) (i : A) {e : A → ℕ} (x : States 1 e) :
    ∀ y ∈ rest z i x, y.1 ≠ mark z i := by
  intro y hy eq
  obtain ⟨j, hj, hm⟩ := List.mem_flatMap.mp hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
  exact (mem_erase.mp (mem_toList.mp hj)).1 (hz (congrArg Subtype.val eq))

omit [Field F] in
theorem weight_rest (z : A → F) (i : A) {e : A → ℕ} (x : States 1 e) :
    weight (rest z i x) = ∑ j ∈ univ.erase i, e j := by
  have h := weight_list x (univ.erase i).toList
  rw [← List.sum_toFinset e (nodup_toList _), toList_toFinset] at h
  rw [← h]
  simp [weight, rest, List.map_flatMap, marksAt, Function.comp_def]

omit [Field F] in
@[simp] theorem rest_changeAt (z : A → F) (i : A) {e : A → ℕ}
    (x : States 1 e) {h : ℕ} (w : Level 1 h) : rest z i (changeAt i x w) = rest z i x := by
  apply List.flatMap_congr
  intro j hj
  rw [changeAt_val, ite_eq_right (mem_erase.mp (mem_toList.mp hj)).1]

omit [DecidableEq A] in
private theorem order (e : A → ℕ) (l : List A) (hl : univ.toList.Perm l) :
    ∃ c : F, c ≠ 0 ∧ ∀ (z : A → F) (x : States 1 e),
      sphereForm z e x = c * wick fieldKernel
        (l.flatMap fun j => (x j).val.val.map (z j, ·)) := by
  obtain ⟨n, hn⟩ := wick_perm_sites (R := F) (r := 1) e hl
  refine ⟨(-1) ^ n, by simp, fun z x => ?_⟩
  let u (i : A × Mode 1) := (z i.1, i.2)
  have h := hn (fun i j => fieldKernel (u i) (u j))
    (fun i j => fieldKernel_skew _ _) x []
  simp only [List.nil_append] at h
  change sphereForm z e x = _ at h
  rw [h, ← wick_map fieldKernel u]
  simp [u, List.map_flatMap, marksAt, Function.comp_def]

theorem order_base (z : A → F) (i : A) (e : A → ℕ) :
    ∃ c : F, c ≠ 0 ∧ ∀ x : States 1 e, sphereForm z e x = c *
      wick fieldKernel ((x i).val.val.map (z i, ·) ++ spectators (rest z i x)) := by
  have hp : univ.toList.Perm (i :: (univ.erase i).toList) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) (by simp [nodup_toList])).mpr
    simp [eq_or_ne]
  obtain ⟨c, hc, h⟩ := order (F := F) e _ hp
  refine ⟨c, hc, fun x => ?_⟩
  rw [h]
  simp [spectators, rest, mark, List.map_flatMap, Function.comp_def]

private theorem added_perm (i : A) :
    (univ : Finset (A ⊕ Unit)).toList.Perm (.inl i :: .inr () :: (univ.erase i).toList.map Sum.inl) := by
  let l : List (A ⊕ Unit) := .inl i :: .inr () :: (univ.erase i).toList.map Sum.inl
  have hp : univ.toList.Perm l := by
    have hn : l.Nodup := by
      simp [l, nodup_toList, List.nodup_map_iff Sum.inl_injective]
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) hn).mpr
    rintro (j | ⟨⟩) <;> simp [l, eq_or_ne]
  exact hp

theorem order_added (z : A → F) (i : A) (e : A → ℕ) (g : ℕ) :
    ∃ c : F, c ≠ 0 ∧ ∀ (s : F) (x : States 1 e) (w : Level 1 g),
      sphereForm (Sum.elim z (fun _ => s)) (energy e g) (add x w) = c *
        wick fieldKernel ((triple (mark z i) (x i).val.val w.val.val (rest z i x)).map (atPoint s)) := by
  let l : List (A ⊕ Unit) := .inl i :: .inr () :: (univ.erase i).toList.map Sum.inl
  have hp : univ.toList.Perm l := added_perm i
  obtain ⟨c, hc, h⟩ := order (F := F) (energy e g) _ hp
  refine ⟨c, hc, fun s x w => ?_⟩
  rw [h]
  simp [triple, rest, mark, List.map_flatMap, Function.comp_def, l, List.flatMap_map, add, atPoint]

theorem order_polynomial (z : A → F) (e : A ⊕ Unit → ℕ) :
    ∃ P : States 1 e → Polynomial F, ∀ i : A, ∃ t : F, t ≠ 0 ∧
      ∀ x : States 1 e, P x = Polynomial.C t * numerator (marks z)
        (triple (mark z i) (x (.inl i)).val.val (x (.inr ())).val.val
          (rest z i (fun j => x (.inl j)))) := by
  let u (x : (A ⊕ Unit) × Mode 1) : Option ↥(marks z) × Mode 1 :=
    (Sum.elim (fun i => some (mark z i)) (fun _ => none) x.1, x.2)
  let k := polynomialKernel (r := 1) (trajectories (marks z)) (Polynomial.X : Polynomial F) 1
  refine ⟨fun x => wick (fun i j => k (u i) (u j)) (inputs x), fun i => ?_⟩
  let l : List (A ⊕ Unit) := .inl i :: .inr () :: (univ.erase i).toList.map Sum.inl
  have hp : univ.toList.Perm l := added_perm i
  obtain ⟨n, hn⟩ := wick_perm_sites (R := Polynomial F) (r := 1) e hp
  refine ⟨(-1) ^ n, by simp, fun x => ?_⟩
  have h := hn (fun i j => k (u i) (u j)) (fun i j => polynomial_skew _ (u i) (u j)) x []
  simp only [List.nil_append] at h
  change wick (fun i j => k (u i) (u j)) (univ.toList.flatMap (marksAt x)) = _
  rw [h, ← wick_map k u, map_pow, map_neg, map_one]
  simp [numerator, correlatorPoly, k, triple, rest, marksAt, u, List.map_flatMap,
    Function.comp_def, l, List.flatMap_map]

end OAI.LinearAlgebra.MatrixExponent.Routing.Insertion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Insertion

open Finset Sphere Sphere.Motion
open scoped Classical

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A]

private theorem units {q e : ℕ} (a : Level 1 q) (b : Level 1 e) :
    ∃ v : Wedge 1 → F, ∀ (x : Level 1 q) (y : Level 1 e),
      (∑ h ∈ range (⌊Sphere.width q e⌋₊ + 1), ∑ t : Level 1 h,
        v t.val * fusion F t.val.val x.val.val y.val.val) =
          if a = x ∧ b = y then 1 else 0 := by
  obtain ⟨v, hv, he⟩ := fusion_width F a.val b.val
  have hs (t : Wedge 1) (ht : t ∈ v.support) :
      Sphere.energy t.val ∈ range (⌊Sphere.width q e⌋₊ + 1) := by
    refine mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
    simpa only [a.2, b.2] using hv t ht
  refine ⟨v, fun x y => ?_⟩
  have hh := he x.val y.val (x.2.trans a.2.symm) (y.2.trans b.2.symm)
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, ← Subtype.ext_iff] at hh
  rw [← hh, ← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun h _ => ?_
  symm
  refine sum_bij_ne_zero (fun t ht _ => ⟨t, (mem_filter.mp ht).2⟩)
    (fun _ _ _ => mem_univ _) (fun _ _ _ _ _ _ he => congrArg Subtype.val he)
    ?_ (fun _ _ _ => rfl)
  intro t _ ht
  have hv' : t.val ∈ v.support := Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul ht)
  exact ⟨t.val, mem_filter.mpr ⟨hv', t.2⟩, ht, rfl⟩

variable (z : A → F) (i : A) (e : A → ℕ) (q : ℕ)

private theorem coefficient (hz : Function.Injective z) (T : Finset F) (hd : Disjoint T (marks z))
    (h : ℕ) (hT : (marks z).card * ((h + q + ∑ j ∈ univ.erase i, e j) / 2) < T.card) :
    ∃ f : T → F, ∀ (x : States 1 e) (a : Level 1 h) (w : Level 1 q),
      (∑ b : Level 1 (e i), fusion F a.val.val w.val.val b.val.val *
        stationary (mark z i) b.val (rest z i x)) =
      ∑ s : T, f s * sphereForm (Sum.elim z (fun _ => s.val))
        (energy (Function.update e i h) q) (add (changeAt i x a) w) := by
  obtain ⟨f, hf⟩ := recover_level (r := 1) (mark z i) T hd h q (e i) _ hT
  obtain ⟨c, hc, hc'⟩ := order_added z i (Function.update e i h) q
  refine ⟨fun s => f s / c, fun x a w => ?_⟩
  rw [hf a w.val _ w.2 (rest_avoids z hz i x) (weight_rest _ _ _)]
  refine sum_congr rfl fun s _ => ?_
  rw [hc', changeAt_val, ite_eq_left rfl, rest_changeAt, ← mul_assoc, div_mul_cancel₀ _ hc]
  rfl

private theorem eval_units (q e : ℕ) (w : Level 1 q) (b : Level 1 e)
    (f : Level 1 e → F) (v : Wedge 1 → F)
    (hv : ∀ (t : Level 1 q) (y : Level 1 e),
      (∑ h ∈ range (⌊Sphere.width q e⌋₊ + 1), ∑ a : Level 1 h,
        v a.val * fusion F a.val.val t.val.val y.val.val) =
          if w = t ∧ b = y then 1 else 0) (t : Level 1 q) :
    (∑ h ∈ range (⌊Sphere.width q e⌋₊ + 1), ∑ a : Level 1 h, v a.val *
      ∑ y, fusion F a.val.val t.val.val y.val.val * f y) =
        if w = t then f b else 0 := by
  have hh (h : ℕ) :
      (∑ a : Level 1 h, v a.val * ∑ y, fusion F a.val.val t.val.val y.val.val * f y) =
      ∑ y, (∑ a : Level 1 h, v a.val * fusion F a.val.val t.val.val y.val.val) * f y := by
    simp only [mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  simp_rw [hh]
  rw [sum_comm]
  simp_rw [← sum_mul, hv]
  by_cases he : w = t <;> simp [he]

theorem recover_wire (hz : Function.Injective z) (T : Finset F) (hd : Disjoint T (marks z))
    (hT : Fintype.card A * ((∑ j, e j) + ⌊Sphere.width q (e i)⌋₊ + q) < T.card) :
    ∃ k : ∀ h : ℕ, T → Level 1 h → Level 1 (e i) → Level 1 q → F,
      ∀ (x : States 1 e) (w t : Level 1 q),
        (if w = t then sphereForm z e x else 0) =
        ∑ h ∈ range (⌊Sphere.width q (e i)⌋₊ + 1), ∑ s : T, ∑ a : Level 1 h,
          k h s a (x i) w * sphereForm (Sum.elim z (fun _ => s.val))
            (energy (Function.update e i h) q) (add (changeAt i x a) t) := by
  let H := ⌊Sphere.width q (e i)⌋₊
  have he (h : ℕ) (hh : h ∈ range (H + 1)) :
      (marks z).card * ((h + q+∑ j ∈ univ.erase i, e j) / 2) < T.card := by
    refine lt_of_le_of_lt (Nat.mul_le_mul card_image_le ?_) hT
    have := mem_range.mp hh
    have := sum_erase_add univ e (mem_univ i)
    omega
  choose! f hf using fun h hh => coefficient z i e q hz T hd h (he h hh)
  choose v hv using fun (w : Level 1 q) (b : Level 1 (e i)) => units (F := F) w b
  obtain ⟨c, _, hc⟩ := order_base z i e
  refine ⟨fun h s a b w => c * v w b a.val * f h s, fun x w t => ?_⟩
  let g (y : Level 1 (e i)) := stationary (mark z i) y.val (rest z i x)
  rw [show sphereForm z e x = c * g (x i) from hc x, show (if w = t then c * g (x i) else 0) = c * (if w = t then g (x i) else 0) by simp]
  rw [← eval_units _ _ w (x i) g (v w (x i)) (hv w (x i)) t, mul_sum]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  dsimp only [g]
  rw [hf h hh x a t, mul_sum, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

end OAI.LinearAlgebra.MatrixExponent.Routing.Insertion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral Sphere Finset
open scoped Classical

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A]

private theorem mix_at {J : Type} [Fintype J] (U V : Raw F A) (i : A)
    (k : J → V.leg i → F) (f : J → ∀ a, V.leg a → U.leg a)
    (h : ∀ u v a, a ≠ i → f u a = f v a) (scale : ∀ a, V.leg a → F) :
    ∃ M : Raw.Local U V, ∀ x, U.applyLocal M x =
      (∏ a, scale a (x a)) * ∑ j, k j (x i) * U.coeff (fun a => f j a (x a)) := by
  let base : Raw.Local U V := if hJ : Nonempty J then
    fun a x z => if z = f hJ.some a x then 1 else 0 else fun _ _ _ => 0
  let N := Function.update base i (fun x z => ∑ j, if z = f j i x then k j x else 0)
  refine ⟨fun a x z => scale a x * N a x z, fun x => ?_⟩
  have hv (t : U.term) :
      ∑ z, N i (x i) z * U.factor t i z = ∑ j, k j (x i) * U.factor t i (f j i (x i)) := by
    simp only [N, Function.update_self, sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  have hu (t : U.term) (j : J) (a : A) (ha : a ∈ univ.erase i) :
      ∑ z, N a (x a) z * U.factor t a z = U.factor t a (f j a (x a)) := by
    have hai := (mem_erase.mp ha).1
    have hJ : Nonempty J := ⟨j⟩
    simp [N, hai, base, hJ, h hJ.some j a hai, ite_mul]
  have step (t : U.term) :
      (∏ a, ∑ z, N a (x a) z * U.factor t a z) =
      ∑ j, k j (x i) * ∏ a, U.factor t a (f j a (x a)) := by
    rw [← mul_prod_erase _ _ (mem_univ i), hv, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [prod_congr rfl (hu t j), mul_assoc, mul_prod_erase _ (fun a => U.factor t a (f j a (x a))) (mem_univ i)]
  simp only [Raw.applyLocal, mul_assoc, ← mul_sum, prod_mul_distrib, step]
  rw [sum_comm]
  simp only [Raw.coeff, ← mul_sum]

private theorem wire_coeff (i : A) (n : ℕ) [NeZero n] (x : A ⊕ Unit → Fin n) :
    (Raw.wire F (.inl i) (.inr ()) n).coeff x =
      (∏ a, if a ∈ ({.inl i, .inr ()} : Finset (A ⊕ Unit)) ∨ x a = 0 then (1 : F) else 0) *
        (if x (.inl i) = x (.inr ()) then 1 else 0) := by
  let U : Finset (A ⊕ Unit) := {.inl i, .inr ()}
  change (∑ j : Fin n, ∏ a, if x a = Raw.port U a j then (1 : F) else 0) = _
  rw [Fintype.sum_eq_single (x (.inr ()))]
  · have eqn (a : A ⊕ Unit) :
        (if x a = Raw.port U a (x (.inr ())) then (1 : F) else 0) =
          (if a ∈ U ∨ x a = 0 then 1 else 0) *
          (if a = .inl i then if x (.inl i) = x (.inr ()) then 1 else 0 else 1) := by
      rcases a with j | ⟨⟩
      · by_cases h : j = i <;> simp [Raw.port, U, h]
      · simp [Raw.port, U]
    simp only [eqn, prod_mul_distrib]
    simp [U]
  · intro j hj
    exact prod_eq_zero (mem_univ (.inr ())) (by simp [Raw.port, U, Ne.symm hj])

open Insertion

variable [Nonempty A]

private def selectWord {e : A → ℕ} (i j : A) {h : ℕ} (v : Level 1 h) (w : Level 1 (e j)) :
    Level 1 (Function.update e i h j) :=
  ⟨if j = i then v.val else w.val, by
    by_cases hj : j = i
    · simpa [hj] using v.2
    · simpa [hj] using w.2⟩

private theorem probe (z : A → F) (hz : Function.Injective z) (e : A → ℕ) (i : A) (q : ℕ)
    (T : Finset F) (hd : Disjoint T (Insertion.marks z))
    (hT : Fintype.card A * ((∑ j, e j) + ⌊Sphere.width q (e i)⌋₊ + q) < T.card) :
    Tensor.pad Unit (sphereTensor z e) * Tensor.wire F (.inl i) (.inr ())
        (Fintype.card (Level 1 q)) ≤
      ∑ h ∈ range (⌊Sphere.width q (e i)⌋₊+1), ∑ s ∈ T,
        sphereTensor (Sum.elim z (fun _ => s)) (Insertion.energy (Function.update e i h) q) := by
  obtain ⟨k, hk⟩ := recover_wire z i e q hz T hd hT
  let n := Fintype.card (Level 1 q)
  let V₀ := Raw.ofTable (fun j => Level 1 (e j)) (sphereForm z e)
  let V := V₀.pad Unit * Raw.wire F (.inl i) (.inr ()) n
  let J := ℕ × ↥T
  let E (h : ℕ) := Insertion.energy (Function.update e i h) q
  let U (j : J) := Raw.ofTable (fun l => Level 1 (E j.1 l))
    (sphereForm (Sum.elim z (fun _ => j.2.val)) (E j.1))
  let D := range (⌊Sphere.width q (e i)⌋₊+1)
  suffices h : Tensor.ofRaw V ≤ ∑ j ∈ D ×ˢ univ, Tensor.ofRaw (U j) by
    rw [sum_product] at h
    simp only [U, E] at h
    refine h.trans_eq (sum_congr rfl fun j _ => ?_)
    exact sum_coe_sort T (fun s => sphereTensor (Sum.elim z (fun _ => s)) (E j))
  apply (Raw.restriction_sum_iff U V _).mpr
  by_cases h : n = 0
  · refine ⟨fun _ _ _ _ => 0, fun x => ?_⟩
    have hx := ((x (.inr ())).2 : Fin n).isLt
    omega
  have : NeZero n := ⟨h⟩
  let w : Fin n ≃ Level 1 q := (Fintype.equivFin _).symm
  let α (l : A ⊕ Unit) (v : V.leg l) :=
    let t : Fin n := v.2
    if l ∈ ({.inl i, .inr ()} : Finset (A ⊕ Unit)) ∨ t = 0 then (1 : F) else 0
  let f (j : J) (t : Level 1 j.1) : ∀ l, V.leg l → (U j).leg l
    | .inl a, v => selectWord i a t v.1
    | .inr _, v => w v.2
  have hf (j : J) (a b : Level 1 j.1) (l : A ⊕ Unit) (hl : l ≠ .inl i) :
      f j a l = f j b l := by
    cases l with
    | inr _ => rfl
    | inl l =>
      have hn : l ≠ i := fun h => hl (congrArg Sum.inl h)
      funext v
      apply Subtype.ext
      simp [f, selectWord, hn]
  let c (j : J) (t : Level 1 j.1) (v : V.leg (.inl i)) := k j.1 j.2 t v.1 (w v.2)
  choose M hM using fun j => mix_at (U j) V (.inl i) (c j) (f j) (hf j) α
  refine ⟨M, fun x => ?_⟩
  let v : States 1 e := fun j => (x (.inl j)).1
  let b : A ⊕ Unit → Fin n := fun j => (x j).2
  have hV : V.coeff x = (∏ l, α l (x l)) *
      (if w (b (.inl i)) = w (b (.inr ())) then sphereForm z e v else 0) := by
    rw [show V.coeff x = _ from Raw.coeff_mul _ _ x, Raw.pad_coeff]
    change V₀.coeff v * (Raw.wire F (.inl i) (.inr ()) n).coeff b = _
    rw [show V₀.coeff v = _ from Raw.coeff_ofTable _ _ _, wire_coeff]
    change sphereForm z e v * ((∏ l, α l (x l)) * _) = _
    simp only [w.injective.eq_iff, mul_ite, mul_one, mul_zero]
    rw [mul_comm (sphereForm z e v)]
  have hU (j : J) (t : Level 1 j.1) :
      (U j).coeff (fun l => f j t l (x l)) =
        sphereForm (Sum.elim z (fun _ => j.2.val)) (E j.1)
          (Insertion.add (changeAt i v t) (w (b (.inr ())))) := by
    have hl : (fun l => f j t l (x l)) = Insertion.add (changeAt i v t) (w (b (.inr ()))) := by
      funext l
      cases l with
      | inr u => cases u; rfl
      | inl a =>
        change selectWord i a t (v a) = changeAt i v t a
        exact Subtype.ext (changeAt_val i v t a).symm
    rw [hl]
    exact Raw.coeff_ofTable _ _ _
  simp only [hM, hU, ← mul_sum]
  rw [hV, hk, sum_product]

theorem wireProbe (F : Type) [Field F] [Infinite F] : WireProbe F := by
  intro A _ _ _ z hz e i q H
  let N := Fintype.card A * ((∑ j, e j) + H + q)
  obtain ⟨T, ht, hcard⟩ := (Set.finite_range z).infinite_compl.exists_subset_card_eq (1 + N)
  have hd : Disjoint T (Insertion.marks z) := by
    refine disjoint_left.mpr fun s hs he => ht hs ?_
    simpa [Insertion.marks] using he
  exact ⟨T, fun _ h => ht h, hcard.le, probe z hz e i q T hd (show N < T.card by omega)⟩

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Center
open Real Spectral Finset

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

abbrev Extended (F A : Type) [Field F] [Fintype A] := Tensor F (A ⊕ Unit)

def radius (g : Extended F A →+* ℝ) (i : A) := Tensor.dist g (.inl i) (.inr ())

private theorem minimize (f : Tensor F A →+* ℝ) (hf : Monotone f) (a : A → ℝ) (τ : ℝ) :
    ∃ g : Extended F A →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
      ∀ h : Extended F A →+* ℝ, Monotone h → (∀ T, h (Tensor.pad Unit T) = f T) →
        (∑ i, a i * sqrt (radius g i ^ 2 + τ ^ 2)) ≤ ∑ i, a i * sqrt (radius h i ^ 2 + τ ^ 2) := by
  let T := Extended F A
  let S : Set (T → ℝ) :=
    {v | ∃ g : T →+* ℝ, Monotone g ∧ (∀ t, g (Tensor.pad Unit t) = f t) ∧ ⇑g = v}
  have closed : IsClosed S := by
    have eq : S = {v | v 0 = 0 ∧ v 1 = 1 ∧ (∀ x y, v (x + y) = v x + v y) ∧
        (∀ x y, v (x * y) = v x * v y) ∧ Monotone v ∧ (∀ t, v (Tensor.pad Unit t) = f t)} := by
      ext v
      constructor
      · rintro ⟨g, hg, he, rfl⟩
        exact ⟨g.map_zero, g.map_one, g.map_add, g.map_mul, hg, he⟩
      · rintro ⟨h₀, h₁, ha, hm, hg, he⟩
        exact ⟨{toFun := v, map_zero' := h₀, map_one' := h₁, map_add' := ha, map_mul' := hm},
          hg, he, rfl⟩
    rw [eq]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter <|
      (isClosed_eq (continuous_apply 1) continuous_const).inter <|
        IsClosed.inter ?_ (IsClosed.inter ?_ (isClosed_monotone.inter ?_))
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  have comp : IsCompact S := by
    choose N hN using fun t : T => Tensor.exists_bound t
    have hc : IsCompact {v : T → ℝ | ∀ t, v t ∈ Set.Icc 0 (N t : ℝ)} :=
      isCompact_pi_infinite fun _ => isCompact_Icc
    refine hc.of_isClosed_subset closed ?_
    rintro v ⟨g, hg, _, rfl⟩ t
    exact ⟨by simpa using hg (Tensor.zero_le t), by simpa using hg (hN t)⟩
  have ne : S.Nonempty := by
    let y (_ : Unit) := Classical.arbitrary A
    exact ⟨_, f.comp (Tensor.foldSites y), hf.comp (Tensor.foldSites_mono y),
      fun t => congrArg f (Tensor.foldSites_pad y t), rfl⟩
  let wire (i : A) : T := Tensor.wire F (.inl i) (.inr ()) 2
  let J (v : T → ℝ) := ∑ i, a i * sqrt ((log (max 1 (v (wire i))) / log 2) ^ 2 + τ ^ 2)
  have cont : Continuous J := by
    apply continuous_finsetSum
    intro i _
    have h : Continuous (fun v : T → ℝ => max 1 (v (wire i))) := by fun_prop
    have hl := h.log (fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')
    exact continuous_const.mul (((hl.div_const _).pow 2).add continuous_const).sqrt
  have eval (g : T →+* ℝ) (hg : Monotone g) : J g = ∑ i, a i * sqrt (radius g i ^ 2 + τ ^ 2) := by
    apply sum_congr rfl
    intro i _
    have hw : 1 ≤ g (wire i) := by simpa using hg (Tensor.one_le_wire F (.inl i) (.inr ()) (by decide : 0 < 2))
    rw [max_eq_right hw]
    rfl
  obtain ⟨_, ⟨g, hg, he, rfl⟩, hm⟩ := comp.exists_isMinOn ne cont.continuousOn
  refine ⟨g, hg, he, fun h hh he' => ?_⟩
  rw [← eval g hg, ← eval h hh]
  exact hm ⟨h, hh, he', rfl⟩

private def smooth (τ d : ℝ) := sqrt (d ^ 2 + τ ^ 2)

private theorem smooth_sq (τ d : ℝ) : smooth τ d ^ 2 = d ^ 2 + τ ^ 2 := sq_sqrt (by positivity)

private theorem smooth_bounds {τ d : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    τ ≤ smooth τ d ∧ smooth τ d ≤ 2 ∧ d + τ ^ 2 / 3 ≤ smooth τ d := by
  have hs : 0 ≤ smooth τ d := sqrt_nonneg _
  have h := smooth_sq τ d
  have hu : smooth τ d ≤ 2 := by nlinarith
  have hl : d ≤ smooth τ d := by nlinarith
  refine ⟨by nlinarith, hu, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3 - (smooth τ d + d) by linarith)]

private theorem tangent {a τ d μ : ℝ} (hp : 0 < μ) (hμ : a * μ ^ 2 = smooth τ d) (x : ℝ) :
    2 * (a * smooth τ x - a * smooth τ d) ≤ (x / μ) ^ 2 - (d / μ) ^ 2 := by
  rw [div_pow, div_pow, ← sub_div, le_div_iff₀ (sq_pos_of_pos hp)]
  have he : 2 * (a * smooth τ x - a * smooth τ d) * μ ^ 2 =
      2 * smooth τ d * (smooth τ x - smooth τ d) := by rw [← hμ]; ring
  rw [he]
  nlinarith only [sq_nonneg (smooth τ x - smooth τ d), smooth_sq τ x, smooth_sq τ d]

private theorem lower {a τ d μ : ℝ} (hp : 0 < μ) (hμ : a * μ ^ 2 = smooth τ d)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    a * d - τ * a ≤ (d / μ) ^ 2 := by
  obtain ⟨h₁, _, h₂⟩ := smooth_bounds ht ht' hd hd'
  have hs : d ≤ smooth τ d := by nlinarith
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos hp)]
  have he : (a * d - τ * a) * μ ^ 2 = (d - τ) * smooth τ d := by rw [← hμ]; ring
  rw [he]
  nlinarith only [smooth_sq τ d, mul_le_mul_of_nonneg_left h₁ ht.le,
    mul_le_mul_of_nonneg_right hs (ht.le.trans h₁)]

theorem choose_weights (a : A → ℝ) (ha : ∀ i, 0 < a i) {τ : ℝ} (ht : 0 < τ) (ht' : τ ≤ 1) :
    ∃ l U : ℝ, 0 < l ∧ 0 < U ∧ ∀ f : Tensor F A →+* ℝ, Monotone f →
      ∃ g : Extended F A →+* ℝ, Monotone g ∧ (∀ t, g (Tensor.pad Unit t) = f t) ∧
        ∃ μ : A → ℝ, (∀ i, l ≤ μ i ∧ μ i ≤ U) ∧
          (∀ i, radius g i + τ ^ 2 / 3 ≤ a i * μ i ^ 2) ∧
          (∑ i, a i * radius g i) - τ * (∑ i, a i) ≤ ∑ i, (radius g i / μ i) ^ 2 ∧
          ∀ h : Extended F A →+* ℝ, Monotone h → (∀ t, h (Tensor.pad Unit t) = f t) →
            (∑ i, (radius g i / μ i) ^ 2) ≤ ∑ i, (radius h i / μ i) ^ 2 := by
  obtain ⟨j, _, hj⟩ := univ.exists_min_image a univ_nonempty
  obtain ⟨k, _, hk⟩ := univ.exists_max_image a univ_nonempty
  refine ⟨sqrt (τ / a k), sqrt (2 / a j), sqrt_pos.mpr (div_pos ht (ha k)),
    sqrt_pos.mpr (div_pos (by norm_num) (ha j)), fun f hf => ?_⟩
  obtain ⟨g, hg, he, hm⟩ := minimize f hf a τ
  let d := radius g
  have h₀ (i : A) : 0 ≤ d i := Tensor.dist_nonneg g hg _ _
  have h₁ (i : A) : d i ≤ 1 := Tensor.dist_le_one g hg _ _
  have hs (i : A) := smooth_bounds ht ht' (h₀ i) (h₁ i)
  let μ (i : A) := sqrt (smooth τ (d i) / a i)
  have hp (i : A) : 0 < smooth τ (d i) / a i := div_pos (ht.trans_le (hs i).1) (ha i)
  have hμ (i : A) : a i * μ i ^ 2 = smooth τ (d i) := by
    unfold μ
    rw [sq_sqrt (hp i).le, mul_div_cancel₀ _ (ha i).ne']
  refine ⟨g, hg, he, μ, fun i => ?_, fun i => ?_, ?_, fun h hh he' => ?_⟩
  · constructor
    · exact sqrt_le_sqrt (div_le_div₀ (ht.le.trans (hs i).1) (hs i).1 (ha i) (hk i (mem_univ i)))
    · exact sqrt_le_sqrt (div_le_div₀ (by norm_num) (hs i).2.1 (ha j) (hj i (mem_univ i)))
  · rw [hμ]
    exact (hs i).2.2
  · rw [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun i _ => lower (sqrt_pos.mpr (hp i)) (hμ i) ht ht' (h₀ i) (h₁ i)
  · have hi := sum_le_sum (fun i (_ : i ∈ univ) =>
      tangent (sqrt_pos.mpr (hp i)) (hμ i) (radius h i))
    rw [← mul_sum, sum_sub_distrib, sum_sub_distrib] at hi
    have hmin : (∑ i, a i * smooth τ (d i)) ≤ ∑ i, a i * smooth τ (radius h i) := hm h hh he'
    exact sub_nonneg.mp ((mul_nonneg (by norm_num) (sub_nonneg.mpr hmin)).trans hi)

end OAI.LinearAlgebra.MatrixExponent.Routing.Center
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Budget
open Sphere Spectral Filter Finset

variable {A F : Type} [Fintype A] [Field F]

def value (p : (A → ℕ) → ℝ) (μ : A → ℝ) (n : ℕ) (e : A → ℕ) : ℝ :=
  p e - (∑ i, (μ i * Routing.width (e i)) ^ 2) / (2 * n)

variable {p : (A → ℕ) → ℝ} {μ r : A → ℝ}

theorem normalize (n : ℕ) (e : A → ℕ) :
    value p μ n e / n = p e / n - (∑ i, (μ i * Routing.width (e i) / n) ^ 2) / 2 := by
  unfold value
  simp only [div_pow, ← sum_div]
  ring

theorem increment (e : A → ℕ) (n : ℕ) (hn : 0 < n) :
    (∑ i, (μ i * Routing.width (e i) / n) ^ 2) * ((n : ℝ) / (n + 1)) =
      2 * (value p μ (n + 1) e - value p μ n e) := by
  simp only [value, div_pow, ← sum_div, Nat.cast_add, Nat.cast_one]
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

variable (ht : ∀ e, p e ≤ ∑ i, r i * (μ i * Routing.width (e i)))
include ht

theorem squares (n : ℕ) (e : A → ℕ) :
    2 * (value p μ n e / n) + ∑ i, (μ i * Routing.width (e i) / n - r i) ^ 2 ≤ ∑ i, r i ^ 2 := by
  rw [normalize]
  have hb : p e / n ≤ ∑ i, r i * (μ i * Routing.width (e i) / n) := by
    simp only [← mul_div_assoc, ← sum_div]
    exact div_le_div_of_nonneg_right (ht e) (by positivity)
  have he : (∑ i, (μ i * Routing.width (e i) / n - r i) ^ 2) =
      (∑ i, (μ i * Routing.width (e i) / n) ^ 2) -
        2 * (∑ i, r i * (μ i * Routing.width (e i) / n)) + ∑ i, r i ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  linarith only [he, hb]

variable {D l : ℝ} (hD : ∑ i, r i ^ 2 ≤ D) (hl : 0 < l) (hμ : ∀ i, l ≤ μ i)
include hD hl hμ

theorem bounds (n : ℕ) (hn : 0 < n) (e : A → ℕ) (he : 0 ≤ value p μ n e) (i : A) :
    μ i * Routing.width (e i) / n ≤ 2 * (D + 1) ∧
      (e i : ℝ) ≤ (4 * (D + 1) / (l * entropy) ^ 2) * (n : ℝ) ^ 2 := by
  have hs := (squares ht n e).trans hD
  have hp : 0 ≤ value p μ n e / n := div_nonneg he (by positivity)
  have hd := (single_le_sum (fun j (_ : j ∈ univ) => sq_nonneg (r j)) (mem_univ i)).trans hD
  have hw := single_le_sum (fun j (_ : j ∈ univ) => sq_nonneg (μ j * Routing.width (e j) / n - r j))
    (mem_univ i)
  have hb : (μ i * Routing.width (e i) / (n : ℝ)) ^ 2 ≤ 4 * D := by
    nlinarith only [hs, hp, hd, hw, sq_nonneg (μ i * Routing.width (e i) / n - 2 * r i)]
  constructor
  · nlinarith only [hb, sq_nonneg (μ i * Routing.width (e i) / n - 1)]
  · rw [div_pow, mul_pow, width_sq, div_le_iff₀ (by positivity)] at hb
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos (mul_pos hl entropy_pos))]
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le (hμ i) 2)
      (show 0 ≤ entropy ^ 2 * (e i : ℝ) by positivity)
    nlinarith only [hb, h, sq_nonneg (n : ℝ)]

theorem maximizer (z : A → F) (hp : 0 ≤ p (fun _ => 0))
    (hzero : ∀ e, sphereForm z e = 0 → p e = 0) (n : ℕ) :
    ∃ e : A → ℕ, 0 < n → 0 ≤ value p μ n e ∧ sphereForm z e ≠ 0 ∧
      ∀ a, value p μ n a ≤ value p μ n e := by
  by_cases hn : 0 < n
  swap
  · exact ⟨fun _ => 0, fun hh => (hn hh).elim⟩
  let N := ⌊(4 * (D + 1) / (l * entropy) ^ 2) * (n : ℝ) ^ 2⌋₊
  let S := {e | 0 ≤ value p μ n e ∧ sphereForm z e ≠ 0}
  have hS : S.Finite := by
    apply (Set.Finite.pi' (fun _ : A => Set.finite_Iic N)).subset
    exact fun e he i => Nat.le_floor (bounds ht hD hl hμ n hn e he.1 i).2
  have he : S.Nonempty := by
    refine ⟨fun _ => 0, ?_, sphereForm_vacuum z⟩
    simpa [value, Routing.width] using hp
  obtain ⟨e, ⟨hpos, hne⟩, hmax⟩ := S.exists_max_image (value p μ n) hS he
  refine ⟨e, fun _ => ⟨hpos, hne, fun a => ?_⟩⟩
  by_cases ha : 0 ≤ value p μ n a
  swap
  · exact (le_of_not_ge ha).trans hpos
  by_cases hz : sphereForm z a = 0
  · refine le_trans ?_ hpos
    rw [value, hzero a hz, zero_sub, neg_nonpos]
    exact div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  · exact hmax _ ⟨ha, hz⟩

end OAI.LinearAlgebra.MatrixExponent.Routing.Budget
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Sphere Spectral Real Filter Finset

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]
  {Y : Type*} [MetricSpace Y]

theorem probe_cost (R : ℝ) (hR : 0 < R) {n a q : ℕ} (hn : 1 ≤ (n : ℝ))
    (ha : (a : ℝ) ≤ R * n ^ 2) (hq : q ≤ n) :
    Sphere.width q a ≤ (sqrt R + 2) ^ 2 * (n : ℝ) ^ 2 ∧
      entropy ^ 2 * (Sphere.width q a + q - a) ≤
        2 * width a * width q + entropy ^ 2 * (sqrt R + 3) * n := by
  have hnq : (q : ℝ) ≤ n := by exact_mod_cast hq
  have hs : sqrt (a : ℝ) ≤ sqrt R * n :=
    sqrt_le_iff.mpr ⟨by positivity, by rwa [mul_pow, sq_sqrt hR.le]⟩
  have ht : sqrt (q : ℝ) ≤ (n : ℝ) := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hh := pow_le_pow_left₀ (show 0 ≤ sqrt (q : ℝ) + sqrt (a : ℝ) + 1 by positivity)
    (show sqrt (q : ℝ) + sqrt (a : ℝ) + 1 ≤ (sqrt R + 2) * n by linarith) 2
  unfold Sphere.width
  constructor
  · nlinarith only [hh, sqrt_nonneg q, sqrt_nonneg a]
  · have hk : (sqrt q + sqrt a) ^ 2 + (sqrt q + sqrt a) + q - a ≤
        2 * sqrt a * sqrt q + (sqrt R + 3) * n := by
      nlinarith only [sq_sqrt (Nat.cast_nonneg q), sq_sqrt (Nat.cast_nonneg a), hnq, hs, ht]
    unfold width
    linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg entropy)]

omit [DecidableEq A] in
private theorem value_pos {f : Tensor F A →+* ℝ} (hf : Monotone f) {z : A → F} {e : A → ℕ}
    (he : sphereForm z e ≠ 0) : 0 < f (sphereTensor z e) := by
  refine zero_lt_one.trans_le (Tensor.value_one_le hf ?_)
  intro ht
  apply he
  funext v
  simpa using (Tensor.ofRaw_eq_zero _).mp ht v

omit [DecidableEq A] in
private theorem objective_eq (f : Tensor F A →+* ℝ) (d : ℝ) (z : A → F) (n : ℕ) (e : A → ℕ) :
    objective (Tensor.values d f) z n e =
      d * log (f (sphereTensor z e)) - entropy ^ 2 / (2 * n) * ∑ i, (e i : ℝ) := by
  simp only [objective, spherePrice, tablePrice, Tensor.values, width_sq, ← mul_sum]
  rw [mul_assoc, div_mul_cancel₀ _ (log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  unfold sphereTensor
  ring

omit [Nonempty A] in
private theorem sum_added (t : A ⊕ Unit → ℝ) (e : A → ℕ) (i : A) (h q : ℕ) :
    ∑ j : A ⊕ Unit, t j * ((Sum.elim (Function.update e i h) (fun _ => q) j : ℕ) : ℝ) =
      (∑ j, t (.inl j) * (e j : ℝ)) - t (.inl i) * e i + t (.inl i) * h + t (.inr ()) * q := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => t (.inl j) * (e j : ℝ)) (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, t (.inl j) * ((Function.update e i h j : ℕ) : ℝ) = ∑ j ∈ univ.erase i, t (.inl j) * (e j : ℝ) :=
    sum_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1])
  rw [he, Function.update_self, add_sub_cancel_right]

theorem probe_log (hW : WireProbe F) {f : Tensor F A →+* ℝ} (hf : Monotone f)
    {g : Tensor F (A ⊕ Unit) →+* ℝ} (hg : Monotone g) (hgf : ∀ T, g (Tensor.pad Unit T) = f T)
    {z : A → F} (hz : Function.Injective z) (B : ℝ) (t : A ⊕ Unit → ℝ) (ht : ∀ i, 0 ≤ t i) (M : ℕ)
    (hg' : ∀ s ∉ Set.range z, ∀ e : A ⊕ Unit → ℕ, (∀ j, e j ≤ M) →
      g (sphereTensor (Sum.elim z (fun _ => s)) e) ≤
        ((M : ℝ) + 2) ^ (Fintype.card A + 8) * exp (B + ∑ j, t j * (e j : ℝ)))
    (e : A → ℕ) (he : sphereForm z e ≠ 0) (i : A) (q : ℕ)
    (hA : Fintype.card A ≤ M) (heM : ∀ j, e j ≤ M)
    (hH : ⌊Sphere.width q (e i)⌋₊ ≤ M) (hq : q ≤ M) (hq' : 0 < Fintype.card (Level 1 q)) :
    log (f (sphereTensor z e)) + Tensor.dist g (.inl i) (.inr ()) * log (Fintype.card (Level 1 q)) ≤
      (Fintype.card A + 12) * log (M + 2) + B + ((∑ j, t (.inl j) * (e j : ℝ)) - t (.inl i) * e i +
        t (.inl i) * Sphere.width q (e i) + t (.inr ()) * q) := by
  let H := ⌊Sphere.width q (e i)⌋₊
  let p := (M : ℝ) + 2
  let b := B + ((∑ j, t (.inl j) * (e j : ℝ)) - t (.inl i) * e i +
        t (.inl i) * Sphere.width q (e i) + t (.inr ()) * q)
  let D := Fintype.card A + 8
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨T, hT, hcard, hw⟩ := hW A z hz e i q
  have hTC : (T.card : ℝ) ≤ p ^ 3 := by
    have hs : (∑ j, e j) ≤ M * M := calc
      _ ≤ Fintype.card A * M := by simpa using sum_le_card_nsmul univ e M (fun j _ => heM j)
      _ ≤ M * M := Nat.mul_le_mul_right M hA
    have hc : T.card ≤ (M + 2) ^ 3 := calc
      _ ≤ 1 + M * (M * M + M + M) := hcard.trans (by gcongr)
      _ ≤ _ := by ring_nf; omega
    unfold p
    exact_mod_cast hc
  let X (h : ℕ) (s : F) : Tensor F (A ⊕ Unit) := sphereTensor (Sum.elim z (fun _ => s))
    (Sum.elim (Function.update e i h) (fun _ => q))
  have hs (h : ℕ) (hh : h ∈ range (H + 1)) (s : F) (hs : s ∈ T) : g (X h s) ≤ p ^ D * exp b := by
    have hle := Nat.le_of_lt_succ (mem_range.mp hh)
    have hle' : (h : ℝ) ≤ Sphere.width q (e i) :=
      (Nat.cast_le.mpr hle).trans (Nat.floor_le (by unfold Sphere.width; positivity))
    apply (hg' s (hT s hs) _ ?_).trans
    · rw [sum_added]
      unfold p D b
      gcongr
      exact ht _
    · rintro (j | _)
      · change Function.update e i h j ≤ M
        by_cases hji : j = i
        · simpa [hji] using hle.trans hH
        · simpa [hji] using heM j
      · exact hq
  have hh : (H : ℝ) + 1 ≤ p := by unfold p; exact_mod_cast (show H + 1 ≤ M + 2 by omega)
  have hw' : f (sphereTensor z e) * (Fintype.card (Level 1 q) : ℝ) ^ Tensor.dist g (.inl i) (.inr ()) ≤
      p ^ (D + 4) * exp b := by
    calc
      _ ≤ ∑ h ∈ range (H + 1), ∑ s ∈ T, g (X h s) := by
        have hb := hg hw
        rw [g.map_mul, hgf, Tensor.price_wire g hg _ _ hq'] at hb
        simpa only [map_sum] using hb
      _ ≤ ∑ _ ∈ range (H + 1), ∑ _ ∈ T, p ^ D * exp b :=
        sum_le_sum (fun h hh => sum_le_sum (hs h hh))
      _ = ((H : ℝ) + 1) * (T.card * (p ^ D * exp b)) := by simp
      _ ≤ p * (p ^ 3 * (p ^ D * exp b)) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have h₁ := value_pos hf he
  have h₂ : (0 : ℝ) < Fintype.card (Level 1 q) := by exact_mod_cast hq'
  have h := log_le_log (by positivity) hw'
  rw [log_mul (by positivity) (by positivity), log_rpow h₂, log_mul (by positivity) (by positivity),
    log_pow, log_exp] at h
  unfold p D b at h
  push_cast at h
  linarith only [h]

theorem probe_window (R : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) ∧ 1 ≤ log n ∧ ∃ M : ℕ, n ≤ M ∧ k ≤ M ∧
      (sqrt R + 2) ^ 2 * (n : ℝ) ^ 2 ≤ M ∧ log ((M : ℝ) + 2) ≤ 4 * log n := by
  filter_upwards [eventually_ge_atTop (k), eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((sqrt R + 2) ^ 2),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hnA hn₂ hnR hnlog
  have hn : 0 < (n : ℝ) := by positivity
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn₂
  let M := n ^ 3
  have hnM : n ≤ M := Nat.le_self_pow (by decide) _
  have hcap : (sqrt R + 2) ^ 2 * (n : ℝ) ^ 2 ≤ M := by
    unfold M
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hnR (sq_nonneg (n : ℝ))]
  have hlog : log ((M : ℝ) + 2) ≤ 4 * log n := by
    have h : (M : ℝ) + 2 ≤ (n : ℝ) ^ 4 := by
      have := (Nat.cast_le (α := ℝ)).mpr hnM
      unfold M at this ⊢
      push_cast at this ⊢
      nlinarith only [mul_le_mul_of_nonneg_right hn' (pow_nonneg hn.le 3), hn', this]
    simpa using log_le_log (by positivity) h
  exact ⟨by linarith, hnlog, M, hnM, hnA.trans hnM, hcap, hlog⟩

theorem controlled_of_probes (hV : VarianceTest F Y) (hE : BoundedExtension F)
    (hW : WireProbe F) (hS : SpectralSpace F Y) : Controlled F Y := by
  intro A _ _ _ x o ho z hz
  by_cases hzero : (∑ i, dist o (x i) ^ 2) ≤ 0
  · obtain ⟨P, _, hp⟩ := hS A x
    refine ⟨P, hp, fun _ _ => ⟨0, ?_⟩⟩
    filter_upwards with n
    intro e _ _ _
    refine ⟨fun _ => 0, fun _ => le_rfl, by simpa using hzero, fun i g _ => ?_⟩
    simp only [zero_mul, add_zero]
    exact div_nonneg (mul_nonneg (width_nonneg _) (width_nonneg _)) (by positivity)
  let i₀ : A := Classical.arbitrary A
  have : Nontrivial A := by
    by_contra hn
    have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hn
    have hx (i : A) : x i = x i₀ := congrArg x (Subsingleton.elim _ _)
    have hy := ho (x i₀)
    simp [hx] at hy
    exact hzero (by simp [hx, hy])
  obtain ⟨d, hd, f, hf, hP, hvar⟩ := hV A x o ho
  have hd' : 0 < d := by
    rcases hd.eq_or_lt with hd | hd
    · let y (_ : Unit) := i₀
      have hh := hvar (f.comp (Tensor.foldSites y)) (hf.comp (Tensor.foldSites_mono y))
        (fun T => congrArg f (Tensor.foldSites_pad y T))
      exact (hzero (by simpa [← hd] using hh)).elim
    · exact hd
  refine ⟨Tensor.values d f, hP, fun R hR => ?_⟩
  let c := entropy ^ 2 * (sqrt R + 3) / 2
  let C := d * (Fintype.card A + 12) * 4 + c
  have hc : 0 ≤ c := by unfold c; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, ?_⟩
  filter_upwards [probe_window R (Fintype.card A)] with n hn
  intro e he hbudget hne
  obtain ⟨hn', hnlog, M, hnM, hA, hcap, hlog⟩ := hn
  have hn : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have heM (i : A) : e i ≤ M := by
    have h : R ≤ (sqrt R + 2) ^ 2 := by nlinarith [sq_sqrt hR.le, sqrt_nonneg R]
    exact Nat.cast_le.mp ((hbudget i).trans ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans hcap))
  let B := objective (Tensor.values d f) z n e / d
  let t := entropy ^ 2 / (2 * n) / d
  have ht : 0 ≤ t := by unfold t; positivity
  have hdt : d * t = entropy ^ 2 / (2 * n) := mul_div_cancel₀ _ hd'.ne'
  have hB : d * B = objective (Tensor.values d f) z n e := mul_div_cancel₀ _ hd'.ne'
  have hbase (a : A → ℕ) : f (sphereTensor z a) ≤ exp (B + ∑ i, t * (a i : ℝ)) := by
    apply le_exp_of_log_le
    apply (mul_le_mul_iff_right₀ hd').mp
    rw [← mul_sum, mul_add, hB, ← mul_assoc, hdt]
    have := he a
    rw [objective_eq] at this
    linarith only [this]
  obtain ⟨g, hg, hgf, htest⟩ := hE A f hf z hz B t ht hbase M
  refine ⟨fun i => d * Tensor.dist g (.inl i) (.inr ()),
    fun i => mul_nonneg hd (Tensor.dist_nonneg g hg _ _), hvar g hg hgf, fun i q hq => ?_⟩
  by_cases hq' : 0 < Fintype.card (Level 1 q)
  swap
  · rw [Nat.eq_zero_of_not_pos hq', Nat.cast_zero, log_zero, mul_zero]
    exact add_nonneg (div_nonneg (mul_nonneg (width_nonneg _) (width_nonneg _)) hn.le)
      (mul_nonneg hC (zero_le_one.trans hnlog))
  obtain ⟨hlim, hw⟩ := probe_cost R hR (by linarith : 1 ≤ (n : ℝ)) (hbudget i) hq
  have hH : ⌊Sphere.width q (e i)⌋₊ ≤ M := by
    exact Nat.cast_le.mp ((Nat.floor_le (by unfold Sphere.width; positivity)).trans (hlim.trans hcap))
  have hp := probe_log hW hf hg hgf hz B (fun _ => t) (fun _ => ht) M htest e hne i q hA heM hH
    (hq.trans hnM) hq'
  simp only [← mul_sum, ← mul_sub, ← mul_add] at hp
  have hp' := mul_le_mul_of_nonneg_left hp hd
  rw [mul_add, mul_add, mul_add, hB, objective_eq, ← mul_assoc d t, hdt] at hp'
  have hh : entropy ^ 2 / (2 * n) * (Sphere.width q (e i) + q - e i) ≤
      width (e i) * width q / n + c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    unfold c
    refine hw.trans_eq ?_
    field_simp
  have hl := mul_le_mul_of_nonneg_left hlog (show 0 ≤ d * (Fintype.card A + 12) by positivity)
  have he' := mul_le_mul_of_nonneg_left hnlog hc
  unfold C
  linarith only [hp', hh, hl, he']

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral

def WeightedExtension (F : Type) [Field F] : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (f : Tensor F A →+* ℝ),
    Monotone f → ∀ z : A → F, Function.Injective z →
    ∀ (B : ℝ) (t : A ⊕ Unit → ℝ), (∀ i, 0 ≤ t i ∧ t i ≤ t (.inr ())) →
    (∀ e, f (sphereTensor z e) ≤ Real.exp (B + ∑ i, t (.inl i) * (e i : ℝ))) →
    ∀ M : ℕ, ∃ g : Tensor F (A ⊕ Unit) →+* ℝ, Monotone g ∧
      (∀ T, g (Tensor.pad Unit T) = f T) ∧
      ∀ (s : F), s ∉ Set.range z → ∀ e : A ⊕ Unit → ℕ, (∀ i, e i ≤ M) →
        g (sphereTensor (Sum.elim z (fun _ => s)) e) ≤
          ((M : ℝ) + 2) ^ (Fintype.card A + 8) * Real.exp (B + ∑ i, t i * (e i : ℝ))

theorem WeightedExtension.uniform {F : Type} [Field F] (h : WeightedExtension F) :
    BoundedExtension F := by
  intro A _ _ _ f hf z hz B t ht
  exact h A f hf z hz B (fun _ => t) (fun _ => ⟨ht, le_rfl⟩)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Center
open Spectral Real Filter Finset Sphere

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

def price (f : Tensor F A →+* ℝ) (z : A → F) (e : A → ℕ) := log (f (sphereTensor z e))

private def penalty (μ : A → ℝ) (U : ℝ) (n : ℕ) (i : A ⊕ Unit) :=
  (Sum.elim μ (fun _ => U) i) ^ 2 * entropy ^ 2 / (2 * n)

omit [DecidableEq A] in
private theorem value_eq (f : Tensor F A →+* ℝ) (z : A → F) (μ : A → ℝ)
    (U : ℝ) (n : ℕ) (e : A → ℕ) :
    Budget.value (price f z) μ n e =
      log (f (sphereTensor z e)) - ∑ i, penalty μ U n (.inl i) * (e i : ℝ) := by
  unfold Budget.value price
  rw [sum_div]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [penalty, Sum.elim_inl, mul_pow, width_sq]
  ring

private theorem weighted_cost (R U v : ℝ) (hR : 0 < R) (hv : 0 < v) (hU : v ≤ U)
    {n a q : ℕ} (hn : 1 ≤ (n : ℝ)) (ha : (a : ℝ) ≤ R * n ^ 2) (hq : q ≤ n) :
    v ^ 2 * entropy ^ 2 / (2 * n) * (Sphere.width q a - a) + U ^ 2 * entropy ^ 2 / (2 * n) * q ≤
      v ^ 2 * Routing.width a * Routing.width q / n + U ^ 2 * entropy ^ 2 * (sqrt R + 4) := by
  have hc := (probe_cost R hR hn ha hq).2
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn
  have h₁ := mul_le_mul_of_nonneg_left hc (sq_nonneg v)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le hU 2)
    (show 0 ≤ entropy ^ 2 * (sqrt R + 3) * n by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (show (q : ℝ) ≤ n by exact_mod_cast hq)
    (show 0 ≤ U ^ 2 * entropy ^ 2 by positivity)
  have h₄ : 0 ≤ v ^ 2 * entropy ^ 2 * q := by positivity
  have h₅ : 0 ≤ U ^ 2 * entropy ^ 2 * (sqrt R + 4) * n := by positivity
  field_simp
  linarith only [h₁, h₂, h₃, h₄, h₅]

theorem weighted_control (hE : WeightedExtension F) (hW : WireProbe F)
    (z : A → F) (hz : Function.Injective z) {l U R : ℝ} (hl : 0 < l) (hR : 0 < R) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (f : Tensor F A →+* ℝ), Monotone f →
      ∀ μ : A → ℝ, (∀ i, l ≤ μ i ∧ μ i ≤ U) → ∀ e : A → ℕ,
      (∀ a, Budget.value (price f z) μ n a ≤ Budget.value (price f z) μ n e) →
      (∀ i, (e i : ℝ) ≤ R * (n : ℝ) ^ 2) → sphereForm z e ≠ 0 →
      ∃ g : Extended F A →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
        ∀ i q, q ≤ n → radius g i / μ i * log (Fintype.card (Level 1 q)) ≤
          μ i * Routing.width (e i) / n * entropy * sqrt q + C * log n := by
  let c := U ^ 2 * entropy ^ 2 * (sqrt R + 4)
  let C := ((Fintype.card A + 12) * 4 + c) / l
  have hc : 0 ≤ c := by unfold c; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, ?_⟩
  filter_upwards [probe_window R (Fintype.card A)] with n hn
  obtain ⟨hn, hnlog, M, hnM, hA, hcap, hlog⟩ := hn
  intro f hf μ hμ e he hbudget hne
  have hμpos i := hl.trans_le (hμ i).1
  let t := penalty μ U n
  have ht (i) : 0 ≤ t i ∧ t i ≤ t (.inr ()) := by
    refine ⟨by unfold t penalty; positivity, ?_⟩
    cases i with
    | inr i => rfl
    | inl i =>
      simp only [t, penalty, Sum.elim_inl, Sum.elim_inr]
      have := hμpos i
      gcongr
      exact (hμ i).2
  let B := Budget.value (price f z) μ n e
  have hbase (a : A → ℕ) : f (sphereTensor z a) ≤ exp (B + ∑ i, t (.inl i) * (a i : ℝ)) := by
    apply le_exp_of_log_le
    apply sub_le_iff_le_add.mp
    rw [← value_eq f z μ U n a]
    exact he a
  obtain ⟨g, hg, hgf, htest⟩ := hE A f hf z hz B t ht hbase M
  refine ⟨g, hg, hgf, fun i q hq => ?_⟩
  have hw := width_nonneg (e i)
  have hm := hμpos i
  have h₀ := entropy_pos
  by_cases hq' : 0 < Fintype.card (Level 1 q)
  swap
  · rw [Nat.eq_zero_of_not_pos hq', Nat.cast_zero, log_zero, mul_zero]
    positivity
  have heM (j : A) : e j ≤ M := by
    have h : R ≤ (sqrt R + 2) ^ 2 := by nlinarith [sq_sqrt hR.le, sqrt_nonneg R]
    exact Nat.cast_le.mp ((hbudget j).trans ((mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans hcap))
  have hlim := (probe_cost R hR hn (hbudget i) hq).1
  have hH : ⌊Sphere.width q (e i)⌋₊ ≤ M :=
    Nat.cast_le.mp ((Nat.floor_le (by unfold Sphere.width; positivity)).trans (hlim.trans hcap))
  have hp := probe_log hW hf hg hgf hz B t (fun i => (ht i).1) M htest e hne i q hA heM hH
    (hq.trans hnM) hq'
  unfold B at hp
  rw [value_eq f z μ U n e] at hp
  have hh := weighted_cost R U (μ i) hR hm (hμ i).2 hn (hbudget i) hq
  have hcoeff : (Fintype.card A + 12) * 4 + c ≤ μ i * C :=
    (mul_div_cancel₀ _ hl.ne').symm.le.trans (mul_le_mul_of_nonneg_right (hμ i).1 hC)
  have hk := mul_le_mul_of_nonneg_right hcoeff (zero_le_one.trans hnlog)
  have hcost := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (Fintype.card A : ℝ) + 12 by positivity)
  have herr := mul_le_mul_of_nonneg_left hnlog hc
  rw [div_mul_eq_mul_div, div_le_iff₀ hm, mul_assoc _ entropy, ← Routing.width]
  unfold radius
  simp only [t, penalty, Sum.elim_inl, Sum.elim_inr] at hp
  unfold c at herr hk
  simp only [div_eq_mul_inv] at hp hh ⊢
  linarith only [hp, hh, hk, hcost, herr]

end OAI.LinearAlgebra.MatrixExponent.Routing.Center
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Sphere Spectral Filter Finset Center

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

private theorem transport_bound (f : Tensor F A →+* ℝ) (g : Extended F A →+* ℝ)
    (hg : Monotone g) (hgf : ∀ T, g (Tensor.pad Unit T) = f T)
    (z : A → F) (μ : A → ℝ) (hμ : ∀ i, 0 < μ i) (e : A → ℕ) :
    Center.price f z e ≤ ∑ i, (radius g i / μ i) * (μ i * width (e i)) := by
  have h := Tensor.preparation hg (Raw.ofTable (fun i => Level 1 (e i)) (sphereForm z e))
  rw [hgf] at h
  apply h.trans
  apply sum_le_sum
  intro i _
  rw [← mul_assoc, div_mul_cancel₀ _ (hμ i).ne']
  exact mul_le_mul_of_nonneg_left (entropy_bound _) (Tensor.dist_nonneg g hg _ _)

omit [DecidableEq A] in
private theorem cost_zero (f : Tensor F A →+* ℝ) (z : A → F) (e : A → ℕ)
    (h : sphereForm z e = 0) : Center.price f z e = 0 := by
  have ht : sphereTensor z e = 0 := by
    refine (Tensor.ofRaw_eq_zero _).mpr ?_
    change ∀ v : States 1 e, (Raw.ofTable (fun i => Level 1 (e i)) (sphereForm z e)).coeff v = 0
    simp [h]
  simp [Center.price, ht]

private theorem profile (hE : WeightedExtension F) (hW : WireProbe F) (z : A → F)
    (hz : Function.Injective z) {l U η : ℝ} (hl : 0 < l) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (f : Tensor F A →+* ℝ), Monotone f →
      ∀ (g : Extended F A →+* ℝ), Monotone g → (∀ T, g (Tensor.pad Unit T) = f T) →
      ∀ μ : A → ℝ, (∀ i, l ≤ μ i ∧ μ i ≤ U) →
        (∀ h : Extended F A →+* ℝ, Monotone h → (∀ T, h (Tensor.pad Unit T) = f T) →
          (∑ i, (radius g i / μ i) ^ 2) ≤ ∑ i, (radius h i / μ i) ^ 2) →
        ∃ e : A → ℕ, (∀ i, μ i * width (e i) / n ≤ radius g i / μ i + η) ∧
          ∑ i, (radius g i / μ i) ^ 2 ≤ Center.price f z e / n + η ^ 2 + Fintype.card A * (1 / l) * η := by
  let D₀ := Fintype.card A * (1 / l) ^ 2
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  let R := 4 * (D₀ + 1) / (l * entropy) ^ 2
  have hR : 0 < R := div_pos (by positivity) (sq_pos_of_pos (mul_pos hl entropy_pos))
  obtain ⟨C, ht⟩ := weighted_control (U := U) hE hW z hz hl hR
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and ht)
  filter_upwards [uniform_gap (I := A) D₀ (2 * (D₀ + 1)) C (by positivity) N (η ^ 2) (by positivity)]
    with n hn
  intro f hf g hg hgf μ hμ hvar
  let r i := radius g i / μ i
  let D := ∑ i, r i ^ 2
  have hp i := hl.trans_le (hμ i).1
  have hr (i : A) : 0 ≤ r i ∧ r i ≤ 1 / l :=
    ⟨div_nonneg (Tensor.dist_nonneg g hg _ _) (hp i).le,
      div_le_div₀ zero_le_one (Tensor.dist_le_one g hg _ _) hl (hμ i).1⟩
  have hD : D ≤ D₀ := by
    simpa [D, D₀] using sum_le_card_nsmul univ (fun i => r i ^ 2) ((1 / l) ^ 2)
      (fun i _ => pow_le_pow_left₀ (hr i).1 (hr i).2 2)
  have hprice : 0 ≤ Center.price f z (fun _ => 0) := by
    unfold Center.price
    generalize sphereTensor z (fun _ => 0) = T
    by_cases hT : T = 0
    · simp [hT]
    exact Real.log_nonneg (Tensor.value_one_le hf hT)
  have trans := transport_bound f g hg hgf z μ hp
  choose e he using Budget.maximizer trans hD hl (fun i => (hμ i).1) z hprice (cost_zero f z)
  let w (m : ℕ) i := μ i * width (e m i) / m
  let B (m : ℕ) := Budget.value (Center.price f z) μ m (e m)
  have bound (m : ℕ) (hm : 0 < m) (i : A) :
      w m i ≤ 2 * (D₀ + 1) ∧ (e m i : ℝ) ≤ R * (m : ℝ) ^ 2 :=
    Budget.bounds trans hD hl (fun j => (hμ j).1) m hm (e m) (he m hm).1 i
  have hb : D < 2 * (B n / n) + η ^ 2 := by
    refine hn D w B hD (fun m hm => (he m (hN m hm).1).1) ?_ ?_ ?_
    · intro m hm i
      exact ⟨div_nonneg (mul_nonneg (hp i).le (width_nonneg _)) (by positivity),
        (bound m (hN m hm).1 i).1⟩
    · intro m hm
      obtain ⟨hpos, htest⟩ := hN m hm
      obtain ⟨_, hne, hmax⟩ := he m hpos
      obtain ⟨q, hq, hqf, hdist⟩ := htest f hf μ hμ (e m) hmax (fun i => (bound m hpos i).2) hne
      exact ⟨fun i => radius q i / μ i, fun i => div_nonneg (Tensor.dist_nonneg q hq _ _) (hp i).le,
        hvar q hq hqf, hdist⟩
    · intro m hm
      unfold w B
      rw [Budget.increment (p := Center.price f z) _ _ (hN m hm).1]
      gcongr
      exact (he (m + 1) (by omega)).2.2 _
  have hs : 2 * (B n / n) + ∑ i, (w n i - r i) ^ 2 ≤ D := Budget.squares trans n (e n)
  have hi (i : A) : w n i ≤ r i + η ∧ r i ≤ w n i + η := by
    have := single_le_sum (fun j (_ : j ∈ univ) => sq_nonneg (w n j - r j)) (mem_univ i)
    constructor <;> nlinarith only [this, hs, hb, hη]
  refine ⟨e n, fun i => (hi i).1, ?_⟩
  have hi' (i : A) : r i ^ 2 ≤ w n i ^ 2 + 2 * (1 / l) * η := by
    nlinarith only [mul_le_mul_of_nonneg_left (hi i).2 (hr i).1,
      mul_le_mul_of_nonneg_right (hr i).2 hη.le, sq_nonneg (w n i - r i)]
  have hh := sum_le_sum (fun i (_ : i ∈ univ) => hi' i)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hh
  have heq : B n / n = Center.price f z (e n) / n - (∑ i, w n i ^ 2) / 2 := Budget.normalize n (e n)
  change D ≤ _
  unfold D at hb ⊢
  linarith only [hh, heq, hb, sq_nonneg η]

theorem prescribed_widths (hE : WeightedExtension F) (hW : WireProbe F)
    (z : A → F) (hz : Function.Injective z) (a : A → ℝ) (ha : ∀ i, 0 < a i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Tensor F A →+* ℝ, Monotone f →
      ∃ g : Tensor F (A ⊕ Unit) →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
        ∃ e : A → ℕ, (∀ i, width (e i) ≤ n * a i) ∧
          n * ((∑ i, a i * Tensor.dist g (.inl i) (.inr ())) - ε) ≤ Real.log (f (sphereTensor z e)) := by
  let S := ∑ i, a i
  have hS : 0 ≤ S := sum_nonneg fun i _ => (ha i).le
  let τ := min 1 (ε / 2 / (S + 1))
  have ht : 0 < τ := lt_min zero_lt_one (by positivity)
  have ht' : τ * S ≤ ε / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < S + 1)).mp (show τ ≤ ε / 2 / (S + 1) from min_le_right _ _)
    linarith
  obtain ⟨l, U, hl, hU, weights⟩ := choose_weights (F := F) a ha ht (min_le_left _ _)
  let B := Fintype.card A * (1 / l)
  have hB : 0 ≤ B := by unfold B; positivity
  let η := min 1 (min (τ ^ 2 / 3 / U) (ε / 2 / (B + 1)))
  have hη : 0 < η := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hslack : η * U ≤ τ ^ 2 / 3 :=
    (le_div_iff₀ hU).mp ((min_le_right _ _).trans (min_le_left _ _))
  have herr : η ^ 2 + B * η ≤ ε / 2 := by
    have hm : η ≤ 1 := min_le_left _ _
    have hh : η * (B + 1) ≤ ε / 2 :=
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    nlinarith
  filter_upwards [profile (U := U) hE hW z hz hl hη, eventually_gt_atTop 0] with n hp hn
  intro f hf
  obtain ⟨g, hg, he, μ, hμ, hs, hlow, hvar⟩ := weights f hf
  obtain ⟨e, hw, hc⟩ := hp f hf g hg he μ hμ hvar
  have hn' : 0 < (n : ℝ) := by positivity
  refine ⟨g, hg, he, e, fun i => ?_, ?_⟩
  · have hm := hl.trans_le (hμ i).1
    have hi := mul_le_mul_of_nonneg_right (hw i) hm.le
    rw [add_mul, div_mul_cancel₀ _ hm.ne'] at hi
    rw [mul_comm, ← div_le_iff₀ hn']
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm)).mp
    calc
      _ = μ i * width (e i) / n * μ i := by ring
      _ ≤ radius g i + η * μ i := hi
      _ ≤ radius g i + τ ^ 2 / 3 := add_le_add_right ((mul_le_mul_of_nonneg_left (hμ i).2 hη.le).trans hslack) _
      _ ≤ _ := hs i
  · rw [mul_comm, ← le_div_iff₀ hn']
    change (∑ i, a i * radius g i) - ε ≤ Center.price f z e / n
    unfold S at ht'
    unfold B at herr
    linarith only [hc, hlow, ht', herr]

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral Sphere Finset Polynomial
open scoped Classical

variable {A F : Type} [Field F] [Fintype A]

private theorem regular_denominator (a : A → Fin 2 → F) (s : F)
    (h : Function.Injective (fun i => position (a i) s 1)) :
    denominator (directions a) s 1 ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun d hd => ?_
  rcases mem_insert.mp hd with hnone | hm
  · simp [linearFactor, hnone]
  obtain ⟨_, hk, rfl⟩ := mem_image.mp hm
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hk
  have hi := through_left (a i) (a j)
  have hj := through_right (a i) (a j)
  generalize through (a i) (a j) = k at *
  obtain ⟨_ | d, t⟩ := k
  · exact one_ne_zero
  intro he
  have hs : s = -d := by simpa [linearFactor, add_eq_zero_iff_eq_neg] using he
  apply (mem_filter.mp hij).2
  apply h
  simpa [projection, position, hs, sub_eq_add_neg, add_comm, mul_comm] using hi.trans hj.symm

variable [Nonempty A]

private theorem scalar_le (X : A → Type) [∀ i, Fintype (X i)]
    (T U : (∀ i, X i) → F) (c : F) (h : ∀ v, T v = c * U v) :
    Tensor.ofRaw (Raw.ofTable X T) ≤ Tensor.ofRaw (Raw.ofTable X U) := by
  simpa using Tensor.span_le X T (fun _ : Unit => U) (fun _ => c) (by simp [h])

omit [Nonempty A] in
private theorem movingFamily (z : A → F) (hz : Function.Injective z) (e : A ⊕ Unit → ℕ) :
    ∃ p : States 1 e → F[X], ∀ s ∉ Set.range z,
      Prices.evalFamily (fun i => Level 1 (e i)) p s = sphereTensor (Sum.elim z (fun _ => s)) e := by
  let a : A ⊕ Unit → Fin 2 → F := Sum.elim (fun i => ![0, z i]) (fun _ => ![1, 0])
  refine ⟨fun v => correlatorPoly a (X : F[X]) 1 (inputs v), fun s hs => ?_⟩
  let t := Sum.elim z (fun _ : Unit => s)
  have he (i) : position (a i) s 1 = t i := by cases i <;> simp [a, position, t]
  have hi : Function.Injective t := by
    rintro (i|⟨⟩) (j|⟨⟩) h
    · exact congrArg Sum.inl (hz h)
    · exact (hs ⟨i, h⟩).elim
    · exact (hs ⟨j, h.symm⟩).elim
    · rfl
  have hd := regular_denominator a s (by simpa only [he] using hi)
  let c := denominator (directions a) s 1 ^ ((∑ i, e i) / 2)
  have hc : c ≠ 0 := pow_ne_zero _ hd
  have eqn (v : States 1 e) :
      (correlatorPoly a (X : F[X]) 1 (inputs v)).eval s = c * sphereForm t e v := by
    have h := correlator_map (aeval s) a (X : F[X]) 1 (inputs v)
    simp only [aeval_X, map_one, correlator_specialize _ _ _ hd, he, weight_inputs] at h
    simpa [c, sphereForm] using h
  refine le_antisymm (scalar_le _ _ _ c eqn) (scalar_le _ _ _ c⁻¹ fun v => ?_)
  change sphereForm t e v = c⁻¹ * (correlatorPoly a (X : F[X]) 1 (inputs v)).eval s
  rw [eqn, inv_mul_cancel_left₀ hc]

theorem BoundedForms.weighted (h : BoundedForms F) (sync : Prices.SharedPrice F) :
    WeightedExtension F := by
  intro A _ _ _ f hf z hz B t ht he M
  let I := {e : A ⊕ Unit → ℕ // ∀ i, e i ≤ M}
  let X (e : I) (i) := Level 1 (e.1 i)
  let p (e : I) := ((M : ℝ) + 2) ^ (Fintype.card A + 8) * Real.exp (B + ∑ i, t i * (e.1 i : ℝ))
  choose P hP using fun i : I => movingFamily z hz i.1
  obtain ⟨g, hg, hext, hbound⟩ := sync A I f hf (univ.image z) X P p (by
    intro s hs w T hT
    have hs' : s ∉ Set.range z := by simpa using hs
    have hh := h A f hf z hz B t ht he s hs' M
      (w.map Subtype.val) (by
        intro e he
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
        exact v.2) T
    simp only [List.map_map, Function.comp_def] at hh
    apply hh
    simpa only [X, hP _ s hs'] using hT)
  refine ⟨g, hg, hext, fun s hs e he => ?_⟩
  have eq := hP ⟨e, he⟩ s hs
  change Prices.evalFamily (X ⟨e, he⟩) (P ⟨e, he⟩) s = sphereTensor _ e at eq
  rw [← eq]
  exact hbound ⟨e, he⟩ s (by simpa using hs)

theorem BoundedForms.extension (h : BoundedForms F) (sync : Prices.SharedPrice F) :
    BoundedExtension F := (h.weighted sync).uniform

end OAI.LinearAlgebra.MatrixExponent.Routing
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Prices.Motion

open Filter Set
open scoped Topology

def RationalSecants (R : ℝ → ℝ) : Prop :=
  ∀ a b c : ℚ, 0 < a → a < b → b < c →
    ((c : ℝ) - a) * R b ≤ ((c : ℝ) - b) * R a + ((b : ℝ) - a) * R c

theorem RationalSecants.real {R : ℝ → ℝ} (h : RationalSecants R)
    (hm : AntitoneOn R (Ioi 0)) {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (c - a) * R b ≤ (c - b) * R a + (b - a) * R c := by
  obtain ⟨x, _, hx, lx⟩ := Real.exists_seq_rat_strictAnti_tendsto a
  obtain ⟨y, _, hy, ly⟩ := Real.exists_seq_rat_strictMono_tendsto b
  obtain ⟨z, _, hz, lz⟩ := Real.exists_seq_rat_strictAnti_tendsto c
  apply le_of_tendsto_of_tendsto ((lz.sub lx).mul_const (R b))
    (((lz.sub ly).mul_const (R a)).add ((ly.sub lx).mul_const (R c)))
  filter_upwards [lx.eventually_lt ly hab] with n hxy
  have hyz := (hy n).trans (hbc.trans (hz n))
  have hx0 := ha.trans (hx n)
  have hy0 := hx0.trans hxy
  have hc0 := (ha.trans hab).trans hbc
  have huv := h (x n) (y n) (z n) (by exact_mod_cast hx0)
    (by exact_mod_cast hxy) (by exact_mod_cast hyz)
  have h₁ := hm hy0 (ha.trans hab) (hy n).le
  have h₂ := hm ha hx0 (hx n).le
  have h₃ := hm hc0 (hc0.trans (hz n)) (hz n).le
  exact (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (hxy.trans hyz).le)).trans
    (huv.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hyz.le))
      (mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hxy.le))))

def Kink (R : ℝ → ℝ) (r k : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, |h| < δ →
    |R (r + h) - k * max (-h) 0| ≤ ε * |h|

private theorem kink_of_support {R : ℝ → ℝ} (h : RationalSecants R)
    (hm : AntitoneOn R (Ioi 0)) {a r c : ℝ} (ha : 0 < a) (har : a < r) (hc : 0 < c)
    (hs : ∀ x ∈ Ico a r, c * (r - x) ≤ R x) (hz : ∀ x, r ≤ x → R x = 0) :
    ∃ k, 0 < k ∧ Kink R r k := by
  let q (x : ℝ) := R x / (r - x)
  let S := q '' Ico a r
  have hn : S.Nonempty := ⟨_, a, ⟨le_rfl, har⟩, rfl⟩
  have hb : c ∈ lowerBounds S := by
    rintro _ ⟨x, hx, rfl⟩
    exact (le_div_iff₀ (sub_pos.mpr hx.2)).mpr (hs x hx)
  let k := sInf S
  refine ⟨k, hc.trans_le (le_csInf hn hb), fun ε hε => ?_⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := exists_lt_of_csInf_lt hn (show k < k + ε by linarith)
  refine ⟨r - x, sub_pos.mpr hx.2, fun v hv => ?_⟩
  rcases lt_or_ge v 0 with hv' | hv'
  · have hl : x < r + v := by linarith [(abs_lt.mp hv).1]
    have hu : r + v < r := by linarith
    have hlow := csInf_le (show BddBelow S from ⟨c, hb⟩)
      (show q (r + v) ∈ S from ⟨r + v, ⟨hx.1.trans hl.le, hu⟩, rfl⟩)
    have hhi : q (r + v) ≤ q x := by
      apply (div_le_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hx.2)).mpr
      have hd := h.real hm (ha.trans_le hx.1) hl hu
      rw [hz r le_rfl] at hd
      linarith only [hd]
    have lo := (le_div_iff₀ (sub_pos.mpr hu)).mp hlow
    have hi := (div_le_iff₀ (sub_pos.mpr hu)).mp (hhi.trans he.le)
    rw [abs_of_neg hv', max_eq_left (neg_nonneg.mpr hv'.le), abs_of_nonneg (by linarith)]
    linarith
  · rw [hz _ (by linarith), max_eq_right (neg_nonpos.mpr hv'), mul_zero, sub_zero, abs_zero]
    positivity

theorem first_displacement {R : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b M : ℝ}
    (ha : 0 < a) (hab : a < b) (hf : f b < f a)
    (hs : ∀ t ∈ Icc a b, RationalSecants (R t))
    (hm : ∀ t ∈ Icc a b, AntitoneOn (R t) (Ioi 0))
    (hz : ∀ t ∈ Icc a b, ∀ x, t ≤ x → R t x = 0)
    (hM : ∀ t ∈ Icc a b, R t (a / 2) ≤ M)
    (hp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      f t ≤ f s ∧ f s - f t ≤ R t s) :
    ∃ r ∈ Ioc a b, ∃ k : ℝ, 0 < k ∧ Kink (R r) r k := by
  let L := (|M| + 1) / (a / 2)
  have hL : 0 < L := by unfold L; positivity
  have bound {s t : ℝ} (hs' : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      f s - f t ≤ L * (t - s) := by
    rcases hst.eq_or_lt with rfl | hst
    · simp
    have H := (hs t ht).real (hm t ht) (half_pos ha) (by linarith [hs'.1]) hst
    rw [hz t ht t le_rfl, mul_zero, add_zero] at H
    obtain ⟨h₁, h₂⟩ := hp s hs' t ht hst.le
    have h₃ := mul_le_mul (show a / 2 ≤ t - a / 2 by linarith [ht.1]) h₂
      (sub_nonneg.mpr h₁) (show 0 ≤ t - a / 2 by linarith [ht.1])
    have h₄ := mul_le_mul_of_nonneg_left ((hM t ht).trans
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) (sub_nonneg.mpr hst.le)
    unfold L
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos ha)]
    linarith only [H, h₃, h₄]
  have cont : ContinuousOn f (Icc a b) := by
    apply Metric.continuousOn_iff.mpr
    intro t ht ε hε
    refine ⟨ε / L, div_pos hε hL, fun s hs' hst => ?_⟩
    rw [Real.dist_eq, lt_div_iff₀ hL] at hst
    rw [Real.dist_eq]
    rcases le_total s t with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hst
      rw [abs_of_nonneg (sub_nonneg.mpr (hp s hs' t ht h).1)]
      linarith only [bound hs' ht h, hst]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hst
      rw [abs_of_nonpos (sub_nonpos.mpr (hp t ht s hs' h).1)]
      linarith only [bound ht hs' h, hst]
  let c := (f a - f b) / (2 * (b - a))
  have hc : 0 < c := div_pos (by linarith) (by linarith)
  have he : c * (2 * (b - a)) = f a - f b := div_mul_cancel₀ _ (by linarith)
  obtain ⟨r, hr, hr'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
    (show ContinuousOn (fun t => f t + c * t) _ from cont.add (continuousOn_const.mul continuousOn_id))
  have har : a < r := by
    rcases hr.1.eq_or_lt with rfl | h
    · have h : f a + c * a ≤ f b + c * b := hr' ⟨hab.le, le_rfl⟩
      linarith
    · exact h
  refine ⟨r, ⟨har, hr.2⟩, kink_of_support (hs r hr) (hm r hr) ha har hc ?_ (hz r hr)⟩
  intro x hx
  have hx' : x ∈ Icc a b := ⟨hx.1, hx.2.le.trans hr.2⟩
  have hl : f r + c * r ≤ f x + c * x := hr' hx'
  linarith only [hl, (hp x hx' r hr hx.2.le).2]

end OAI.LinearAlgebra.MatrixExponent.Prices.Motion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Tensor

def SpectralComparison (K : Type) [Field K] : Prop :=
  ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S] (f : Tensor K S →+* ℝ),
    Monotone f → ∀ (a m b : S) (u : Fraction), Between f a m b u →
      ∀ z : S, Tensor.dist f m z ^ 2 ≤ (1 - u.val) * Tensor.dist f a z ^ 2 +
        u.val * Tensor.dist f b z ^ 2 - u.val * (1 - u.val) * Tensor.dist f a b ^ 2

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]

structure TermModel (f : Tensor K S →+* ℝ) where
  Site : Type
  [finiteSites : Fintype Site]
  [decEq : DecidableEq Site]
  [inh : Nonempty Site]
  g : Tensor K Site →+* ℝ
  mono : Monotone g
  point : Term S → Site
  initial : ∀ A, g (place (point ∘ Term.mark) A) = f A

instance proofInstance022_1 : ProjectionType (@TermModel.finiteSites) := @TermModel.finiteSites
instance proofInstance022_2 : ProjectionType (@TermModel.decEq) := @TermModel.decEq
instance proofInstance022_3 : ProjectionType (@TermModel.inh) := @TermModel.inh

namespace TermModel
variable {f : Tensor K S →+* ℝ}

def start (hf : Monotone f) : TermModel f where
  Site := S
  g := f
  mono := hf
  point
    | .mark i => i
    | .seg .. => Classical.arbitrary S
  initial A := congrArg f (place_id A)

def Valid (M : TermModel f) : Term S → Prop := Fits (values 1 M.g) M.point

omit [Nonempty S] in
theorem valid_iff (M : TermModel f) (t : Fraction) (a b : Term S) :
    M.Valid (.seg t a b) ↔ M.Valid a ∧ M.Valid b ∧
      Between M.g (M.point a) (M.point (.seg t a b)) (M.point b) t := by
  simp only [Valid, Fits, AtFraction, Between, gap, values, Tensor.dist, one_mul]

omit [Nonempty S] in
private theorem append (M : TermModel f) (t : Fraction) (a b : Term S)
    (ha : M.Valid a) (hb : M.Valid b) :
    ∃ N : TermModel f, N.Valid (.seg t a b) ∧ ∀ c, M.Valid c → N.Valid c := by
  classical
  let d := Term.seg t a b
  by_cases h : M.Valid d
  · exact ⟨M, h, fun _ h => h⟩
  obtain ⟨g, hg, he, hd, _⟩ := geodesic M.g M.mono
    (fun _ : Unit => M.point a) (fun _ => M.point b) t.2.1 t.2.2
  let p (c : Term S) : M.Site ⊕ Unit := if c = d then .inr () else .inl (M.point c)
  have pm : p ∘ Term.mark = Sum.inl ∘ (M.point ∘ Term.mark) := by
    funext i
    simp [p, d]
  let N : TermModel f :=
    { Site := M.Site ⊕ Unit, g := g, mono := hg, point := p
      initial := fun A => by rw [pm, place_comp, place_inl, he, M.initial] }
  have keep (c : Term S) (hc : M.Valid c) : N.point c = .inl (M.point c) :=
    ite_eq_right (fun hcd : c = d => h (hcd ▸ hc))
  have preserve (c : Term S) (hc : M.Valid c) : N.Valid c := by
    induction c with
    | mark => trivial
    | seg v s r ih ik =>
      obtain ⟨hs, hr, hu⟩ := (M.valid_iff v s r).mp hc
      refine (N.valid_iff v s r).mpr ⟨ih hs, ik hr, ?_⟩
      rw [keep _ hc, keep s hs, keep r hr]
      change Between g _ _ _ _
      simpa only [Between, dist_pad he] using hu
  refine ⟨N, (N.valid_iff t a b).mpr ⟨preserve a ha, preserve b hb, ?_⟩, preserve⟩
  rw [keep a ha, keep b hb]
  have hp : N.point d = .inr () := ite_eq_left rfl
  rw [hp]
  exact hd ()

omit [Nonempty S] in
private theorem add_term (a : Term S) (M : TermModel f) :
    ∃ N : TermModel f, N.Valid a ∧ ∀ b, M.Valid b → N.Valid b := by
  induction a generalizing M with
  | mark => exact ⟨M, trivial, fun _ h => h⟩
  | seg u a b ha hb =>
    obtain ⟨L, hL, hl⟩ := ha M
    obtain ⟨N, hN, hn⟩ := hb L
    obtain ⟨P, hp, keep⟩ := N.append u a b (hn a hL) hN
    exact ⟨P, hp, fun i hi => keep i (hn i (hl i hi))⟩

theorem exists_model (hf : Monotone f) (w : Finset (Term S)) :
    ∃ M : TermModel f, ∀ a ∈ w, M.Valid a := by
  classical
  induction w using Finset.induction_on with
  | empty => exact ⟨start hf, by simp⟩
  | insert a w _ ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨N, hN, hn⟩ := add_term a M
    refine ⟨N, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hN
    · exact hn b (hM b hb)

theorem same_distance (M N : TermModel f) {a b : Term S}
    (ha : M.Valid a) (hb : M.Valid b) (ha' : N.Valid a) (hb' : N.Valid b) :
    Tensor.dist M.g (M.point a) (M.point b) = Tensor.dist N.g (N.point a) (N.point b) := by
  have h : Agree (values 1 M.g) (values 1 N.g) (M.point ∘ Term.mark) (N.point ∘ Term.mark) :=
    fun A => by rw [values, values, M.initial, N.initial]
  have e := terms_determine (D := 1) (E := 1)
    ⟨1, ⟨zero_le_one, le_rfl⟩, M.g, M.mono, rfl⟩
    ⟨1, ⟨zero_le_one, le_rfl⟩, N.g, N.mono, rfl⟩ a b ha hb ha' hb' h
  simpa only [gap, values, one_mul, Tensor.dist] using e

end TermModel
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.TermModel
open Spectral UniformSpace

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  {f : Tensor K S →+* ℝ}

open Classical in
def length (hf : Monotone f) (a b : Term S) : ℝ :=
  let M := (exists_model hf {a, b}).choose
  Tensor.dist M.g (M.point a) (M.point b)

theorem length_eq (hf : Monotone f) (M : TermModel f) {a b : Term S}
    (ha : M.Valid a) (hb : M.Valid b) : length hf a b = Tensor.dist M.g (M.point a) (M.point b) := by
  classical
  have h := (exists_model hf {a, b}).choose_spec
  exact same_distance _ M (h a (by simp)) (h b (by simp)) ha hb

abbrev termMetric (hf : Monotone f) (d : ℝ) (hd : 0 ≤ d) : PseudoMetricSpace (Term S) where
  dist a b := d * length hf a b
  dist_self a := by
    classical
    obtain ⟨M, hM⟩ := exists_model hf {a}
    have ha := hM a (by simp)
    rw [length_eq hf M ha ha, Tensor.dist_self, mul_zero]
  dist_comm a b := by
    classical
    obtain ⟨M, hM⟩ := exists_model hf {a, b}
    have ha := hM a (by simp)
    have hb := hM b (by simp)
    rw [length_eq hf M ha hb, length_eq hf M hb ha, Tensor.dist_comm]
  dist_triangle a b c := by
    classical
    obtain ⟨M, hM⟩ := exists_model hf {a, b, c}
    have ha := hM a (by simp)
    have hb := hM b (by simp)
    have hc := hM c (by simp)
    rw [length_eq hf M ha hb, length_eq hf M hb hc, length_eq hf M ha hc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (Tensor.dist_triangle _ M.mono _ _ _) hd

theorem complete (hc : SpectralComparison K) (hf : Monotone f) (d : ℝ) (hd : 0 ≤ d) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompleteSpace Y) (p : Term S → Y),
      Comparison Y ∧ DenseRange p ∧
        ∀ (M : TermModel f) (a b), M.Valid a → M.Valid b →
          dist (p a) (p b) = d * Tensor.dist M.g (M.point a) (M.point b) := by
  classical
  let _ := termMetric hf d hd
  have e (M : TermModel f) (a b : Term S) (ha : M.Valid a) (hb : M.Valid b) :
      dist a b = d * Tensor.dist M.g (M.point a) (M.point b) :=
    congrArg (d * ·) (length_eq hf M ha hb)
  have hs (u : Fraction) (a b : Term S) : Along u a b (.seg u a b) := by
    intro z
    obtain ⟨M, hM⟩ := exists_model hf {Term.seg u a b, z}
    have hw := hM (.seg u a b) (by simp)
    have hz := hM z (by simp)
    obtain ⟨ha, hb, hh⟩ := (M.valid_iff u a b).mp hw
    have H := hc _ M.g M.mono _ _ _ u hh (M.point z)
    rw [e M _ _ hw hz, e M _ _ ha hz, e M _ _ hb hz, e M _ _ ha hb]
    linarith only [mul_le_mul_of_nonneg_left H (sq_nonneg d)]
  have cmp : Comparison (Completion (Term S)) := by
    intro a b t ht ht'
    have h := completion_along (hs ⟨t, ht, ht'⟩) a b
    exact ⟨_, h.start, h⟩
  exact ⟨_, inferInstance, inferInstance, Completion.coe', cmp, Completion.denseRange_coe,
    fun M a b ha hb => (Completion.dist_eq a b).trans (e M a b ha hb)⟩

end OAI.LinearAlgebra.MatrixExponent.Routing.TermModel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.TermModel
open Spectral

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  {f : Tensor K S →+* ℝ} (hf : Monotone f)

theorem length_mark (a b : S) :
    length hf (.mark a) (.mark b) = Tensor.dist f a b :=
  length_eq hf (start hf) trivial trivial

theorem length_seg (u : Fraction) (a b : Term S) :
    length hf a (.seg u a b) = u.val * length hf a b ∧
    length hf (.seg u a b) b = (1 - u.val) * length hf a b := by
  classical
  obtain ⟨M, hM⟩ := exists_model hf {Term.seg u a b}
  have hz := hM (.seg u a b) (by simp)
  obtain ⟨ha, hb, h⟩ := (M.valid_iff u a b).mp hz
  rw [length_eq hf M ha hz, length_eq hf M hz hb, length_eq hf M ha hb]
  exact h

theorem length_ordinary (B : Type) [Fintype B] [DecidableEq B] [Nonempty B]
    (z : B → Term S) (D : ℝ) (_hD : 0 < D) (h : ∀ i j, length hf (z i) (z j) ≤ D) :
    ∃ P : Tensor K B → ℝ, (P = 0 ∨ P ∈ Tensor.ordinary K B (D * Fintype.card B)) ∧
      ∀ i j, P (Tensor.wire K i j 2) = length hf (z i) (z j) := by
  classical
  obtain ⟨M, hM⟩ := exists_model hf (Finset.univ.image z)
  have hv (i : B) := hM (z i) (Finset.mem_image_of_mem z (Finset.mem_univ i))
  have hd (i j : B) := length_eq hf M (hv i) (hv j)
  rcases subsingleton_or_nontrivial B with hh | hh
  · refine ⟨0, .inl rfl, fun i j => ?_⟩
    rw [hd, Subsingleton.elim i j, Tensor.dist_self]
    rfl
  · let Q := Tensor.values 1 M.g
    let x := M.point ∘ z
    have hQ : Q ∈ Tensor.ordinary K M.Site 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, M.g, M.mono, rfl⟩
    have hw (i j) : Q (Tensor.wire K (x i) (x j) 2) = length hf (z i) (z j) := by
      rw [hd]
      exact one_mul _
    refine ⟨Q ∘ Tensor.place x, .inr (Tensor.ordinary_restrict hQ x fun i j => (hw i j).le.trans (h i j)),
      fun i j => ?_⟩
    rw [Function.comp_apply, Tensor.place_wire, hw]

end OAI.LinearAlgebra.MatrixExponent.Routing.TermModel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.WireModels
open Filter Topology

theorem zoom {K X Y : Type} [Field K] [PseudoMetricSpace Y] (h : WireModels K Y)
    (s : Segments Y) (o : Y) (f : ℕ → X → Y)
    (hb : ∀ x, ∃ D : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * dist (f n x) o ≤ D) (v : Ultrafilter ℕ) :
    ∃ (Z : Type) (_ : PseudoMetricSpace Z) (g : X → Z),
      WireModels K Z ∧ Segments Z ∧ ∀ a b, Tendsto
        (fun n : ℕ => ((n : ℝ) + 1) * dist (f n a) (f n b)) (v : Filter ℕ) (𝓝 (dist (g a) (g b))) := by
  let Z := {z : ℕ → Y // ∃ D : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) * dist (z n) o ≤ D}
  let q (x y : Z) (n : ℕ) := ((n : ℝ) + 1) * dist (x.val n) (y.val n)
  have pos (n : ℕ) : 0 ≤ (n : ℝ) + 1 := by positivity
  have lim (x y : Z) : ∃ d : ℝ, Tendsto (q x y) (v : Filter ℕ) (𝓝 d) := by
    obtain ⟨A, hA⟩ := x.property
    obtain ⟨B, hB⟩ := y.property
    have hh (n : ℕ) : q x y n ∈ Set.Icc 0 (A + B) := by
      refine ⟨mul_nonneg (pos n) dist_nonneg, ?_⟩
      exact (mul_le_mul_of_nonneg_left (dist_triangle_right _ _ o) (pos n)).trans
        ((mul_add _ _ _).le.trans (add_le_add (hA n) (hB n)))
    obtain ⟨d, _, hd⟩ := isCompact_Icc.ultrafilter_le_nhds' (v.map (q x y))
      (Filter.mem_map.mpr (Eventually.of_forall hh))
    exact ⟨d, hd⟩
  choose d hd using lim
  let _ : PseudoMetricSpace Z :=
    { dist := d
      dist_self := fun x => tendsto_nhds_unique (hd x x) (by simp [q])
      dist_comm := fun x y => tendsto_nhds_unique (hd x y)
        ((hd y x).congr' (Eventually.of_forall fun n => by simp [q, dist_comm]))
      dist_triangle := fun x y z => le_of_tendsto_of_tendsto (hd x z) ((hd x y).add (hd y z))
        (Eventually.of_forall fun n =>
          (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (pos n)).trans_eq (mul_add _ _ _)) }
  let g (x : X) : Z := ⟨fun n => f n x, hb x⟩
  refine ⟨Z, inferInstance, g, h.limit v (fun n z => z.val n) hd, ?_, fun a b => hd (g a) (g b)⟩
  intro t x y
  choose m hm using fun n => s t (x.val n) (y.val n)
  obtain ⟨A, hA⟩ := x.property
  obtain ⟨B, hB⟩ := y.property
  have hm' (n : ℕ) : ((n : ℝ) + 1) * dist (m n) o ≤ (1 - t.val) * A + t.val * B := by
    have e := h.busemann t _ _ _ _ _ _ (hm n) (Divides.same t o)
    linarith only [mul_le_mul_of_nonneg_left e (pos n),
      mul_le_mul_of_nonneg_left (hA n) (sub_nonneg.mpr t.2.2), mul_le_mul_of_nonneg_left (hB n) t.2.1]
  let z : Z := ⟨m, _, hm'⟩
  have aux (a b : Z) (u : ℝ) (hh : ∀ n, dist (a.val n) (b.val n) = u * dist (x.val n) (y.val n)) :
      dist a b = u * dist x y := by
    refine tendsto_nhds_unique (hd a b) ((tendsto_const_nhds.mul (hd x y)).congr' ?_)
    exact Eventually.of_forall fun n => by unfold q; rw [hh, mul_left_comm]
  exact ⟨z, aux x z _ (fun n => (hm n).1), aux z y _ (fun n => (hm n).2)⟩

end OAI.LinearAlgebra.MatrixExponent.Routing.WireModels
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

private def Multiplies (F K : Type*) [CommRing F] [CommRing K] [Algebra F K]
    (i j k cost : ℕ) : Prop :=
  ∀ (S : Set K) (X : Pos i k → K) (Y : Pos k j → K), (∀ x, algebraMap F K x ∈ S) →
    (∀ p, X p ∈ S) → (∀ p, Y p ∈ S) → CanMake S cost (Set.range (mm X Y))

variable {F K : Type*} [CommRing F] [CommRing K] [Algebra F K]

private lemma multiplies_one : Multiplies F K 1 1 1 1 := by
  intro S X Y _ hX hY
  refine (CanMake.mul (hX (0, 0)) (hY (0, 0))).mono_output ?_
  rintro _ ⟨p, rfl⟩
  rw [Subsingleton.elim p (0, 0)]
  simp [mm]

private lemma joinPos_surj {i j d e : ℕ} (u : Pos (i * d) (j * e)) :
    ∃ z p, joinPos z p = u := by
  obtain ⟨⟨x, x'⟩, hx⟩ := finProdFinEquiv.surjective u.1
  obtain ⟨⟨y, y'⟩, hy⟩ := finProdFinEquiv.surjective u.2
  exact ⟨(x, y), (x', y'), Prod.ext hx hy⟩

private lemma multiplies_step {i j k r d e f cost : ℕ} (h : Integral.Rank F i j k r)
    (ih : Multiplies F K d e f cost) :
    Multiplies F K (i * d) (j * e) (k * f)
      (r * cost + 2 * r * (i * j * (d * e) + i * k * (d * f) + j * k * (e * f))) := by
  intro S X Y hS hX hY
  obtain ⟨a, b, c, hc⟩ := block_formula (K := K) (d := d) (e := e) (f := f) h
  have h0 : (0 : K) ∈ S := by simpa using hS 0
  let A l := linBlock (a l) X
  let B l := linBlock (b l) Y
  have prep {n m u v : ℕ} (g : Fin r → Pos n m → F) (Z : Pos (n * u) (m * v) → K)
      (hZ : ∀ p, Z p ∈ S) :
      CanMake S (r * (u * v * (n * m * 2))) (⋃ l, Set.range (linBlock (g l) Z)) := by
    have entry (l : Fin r) (p : Pos u v) :
        CanMake S (Fintype.card (Pos n m) * 2) {linBlock (g l) Z p} :=
      CanMake.linear h0 (fun z => hS (g l z)) (fun z => hZ (joinPos z p))
    simpa only [Pos, Fintype.card_prod, Fintype.card_fin] using
      CanMake.iUnion (fun l => CanMake.range (entry l))
  let T := S ∪ ((⋃ l, Set.range (A l)) ∪ (⋃ l, Set.range (B l)))
  have prod (l : Fin r) : CanMake T cost (Set.range (mm (A l) (B l))) :=
    ih T (A l) (B l) (fun x => Or.inl (hS x))
      (fun p => Or.inr (Or.inl (Set.mem_iUnion_of_mem l ⟨p, rfl⟩)))
      (fun p => Or.inr (Or.inr (Set.mem_iUnion_of_mem l ⟨p, rfl⟩)))
  let U := T ∪ (⋃ l, Set.range (mm (A l) (B l)))
  have finish (u : Pos (i * d) (j * e)) : CanMake U (Fintype.card (Fin r) * 2) {mm X Y u} := by
    obtain ⟨z, p, rfl⟩ := joinPos_surj u
    rw [hc]
    exact CanMake.linear (Or.inl (Or.inl h0)) (fun l => Or.inl (Or.inl (hS (c l z))))
      (fun l => Or.inr (Set.mem_iUnion_of_mem l ⟨p, rfl⟩))
  have start := ((prep a X hX).union (prep b Y hY)).keep
  have whole := (start.trans (CanMake.iUnion prod).keep).trans (CanMake.range finish)
  refine whole.mono_cost ?_
  simp only [Pos, Fintype.card_prod, Fintype.card_fin]
  exact le_of_eq (by ring)

private def pad {i j : ℕ} (d e : ℕ) (X : Pos i j → K) (p : Pos (i + d) (j + e)) : K :=
  if h : p.1.val < i ∧ p.2.val < j then X (⟨p.1.val, h.1⟩, ⟨p.2.val, h.2⟩) else 0

private lemma multiplies_smaller {i j k u v w cost : ℕ} (hi : i ≤ u) (hj : j ≤ v) (hk : k ≤ w)
    (h : Multiplies F K u v w cost) : Multiplies F K i j k cost := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le hk
  intro S X Y hS hX hY
  have hpad {m n a b : ℕ} (Z : Pos m n → K) (hZ : ∀ p, Z p ∈ S) (p : Pos (m + a) (n + b)) :
      pad a b Z p ∈ S := by
    unfold pad
    split
    · exact hZ _
    · simpa using hS 0
  refine (h S (pad d f X) (pad f e Y) hS (hpad X hX) (hpad Y hY)).mono_output ?_
  rintro _ ⟨⟨x, y⟩, rfl⟩
  refine ⟨(Fin.castAdd d x, Fin.castAdd e y), ?_⟩
  simp [mm, Fin.sum_univ_add, pad]

private def powerCost (i j k r : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => r * powerCost i j k r t + 2 * r * (i * j * (i * j) ^ t + i * k * (i * k) ^ t + j * k * (j * k) ^ t)

private lemma multiplies_power {i j k r : ℕ} (h : Integral.Rank F i j k r) (t : ℕ) :
    Multiplies F K (i ^ t) (j ^ t) (k ^ t) (powerCost i j k r t) := by
  induction t with
  | zero => simpa only [pow_zero, powerCost] using (multiplies_one (F := F) (K := K))
  | succ t ih => simpa only [powerCost, pow_succ', mul_pow] using multiplies_step h ih

theorem integral_power_cost {i j k r : ℕ} (h : Integral.Rank F i j k r) :
    ∃ D : ℕ, ∃ a : ℕ → ℕ, (∀ t, a (t + 1) ≤ r * a t + D * (max (i * j) (max (i * k) (j * k))) ^ t) ∧
      ∀ t I J K : ℕ, I ≤ i ^ t → J ≤ j ^ t → K ≤ k ^ t → ∃ m, Integral.Computes F I J K m ∧ m ≤ a t := by
  refine ⟨2 * r * (i * j + i * k + j * k), powerCost i j k r, ?_, ?_⟩
  · intro t
    rw [powerCost, mul_assoc (2 * r), add_mul, add_mul]
    gcongr <;> omega
  · intro t I J K hI hJ hK
    have hmul := multiplies_smaller hI hJ hK (multiplies_power (K := Integral.Poly F I J K) h t)
    obtain ⟨m, hm, T, hT, hout⟩ :=
      hmul (Integral.initial F I J K) (fun p => Integral.input F (.inl p)) (fun p => Integral.input F (.inr p))
        (fun x => Or.inl ⟨x, rfl⟩) (fun p => Or.inr ⟨.inl p, rfl⟩)
        (fun p => Or.inr ⟨.inr p, rfl⟩)
    exact ⟨m, ⟨T, hT, fun p => hout ⟨p, rfl⟩⟩, hm⟩

theorem power_cost {F : Type*} [Field F] {i j k r : ℕ} (h : RankLE F i j k r) :
    ∃ D : ℕ, ∃ a : ℕ → ℕ, (∀ t, a (t + 1) ≤ r * a t + D * (max (i * j) (max (i * k) (j * k))) ^ t) ∧
      ∀ t I J K : ℕ, I ≤ i ^ t → J ≤ j ^ t → K ≤ k ^ t → ∃ m, Computes F I J K m ∧ m ≤ a t := by
  obtain ⟨D, a, hstep, hpad⟩ := integral_power_cost h
  refine ⟨D, a, hstep, fun t I J K hI hJ hK => ?_⟩
  obtain ⟨m, hm, hcost⟩ := hpad t I J K hI hJ hK
  exact ⟨m, hm.field (RingHom.id F), hcost⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle

namespace OAI.LinearAlgebra.MatrixExponent

theorem power_cost {F : Type*} [Field F] {n r : ℕ} (h : RankLE F n r) :
    ∃ D : ℕ, ∃ a : ℕ → ℕ, (∀ j, a (j + 1) ≤ r * a j + D * (n ^ j) ^ 2) ∧
      ∀ j m : ℕ, m ≤ n ^ j → ∃ t, Computes F m t ∧ t ≤ a j := by
  obtain ⟨D, a, hstep, hpad⟩ := Rectangle.power_cost h
  refine ⟨D, a, ?_, fun j m hm => hpad j m m m hm hm hm⟩
  simpa only [max_self, mul_pow, pow_two] using hstep

end OAI.LinearAlgebra.MatrixExponent
end
end
