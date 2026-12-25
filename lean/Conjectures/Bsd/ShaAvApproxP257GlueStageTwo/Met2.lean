import Mathlib
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met1
import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M03PoincareDescent

/-!
Quadratic canonical height on the platform abelian-variety type
`Conjectures.Bsd.ShaAvCoarseV1.SAV.AV`: nonnegativity, quadraticity, Galois invariance.

Port of OAI `ShaAV/Metric/{Rat,Height}`, `RankCircuits/EC/Quadratic` and the
quadratic lemma of `ShaFiniteness/Green/Local`.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open PVX AVX Filter Real

/-! ## World-level summation lemmas (from the merged shadow port) -/

section Sum

theorem asum_congr' {f g : World → ℝ} (h : ∀ w, f w = g w) : asum f = asum g :=
  congrArg _ (funext h)

theorem asum_add' (f g : World → ℝ) :
    asum (fun w => f w + g w) = asum f + asum g := map_add asum f g

theorem asum_const_mul' (a : ℝ) (f : World → ℝ) :
    asum (fun w => a * f w) = a * asum f :=
  map_smul asum a f

theorem asum_mono' {f g : World → ℝ} (hf : WFinite f) (hg : WFinite g)
    (h : ∀ w, f w ≤ g w) : asum f ≤ asum g :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum_mono hf hg h

theorem asum_wact' {f : World → ℝ} (hf : WFinite f) (e : AutC) :
    asum (fun w => f (wact w e)) = asum f :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum_wact hf e

theorem asum_log_v' {z : ℂ} (hz : z ∈ alg) : asum (fun w => Real.log (w.v z)) = 0 :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.asum_log_v hz

theorem over_v' {K : Amb} {z : ℂ} (hz : z ∈ K) : Over K (fun w => w.v z) :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.over_v hz

theorem over_iff' {K : Amb} {α : Type*} {f : World → α} :
    Over K f ↔ ∀ w g, Fixes g K → f (wact w g) = f w :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.over_iff

theorem cofinite_v_le_one' {z : ℂ} (hz : z ∈ alg) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, (World.fin e).v z ≤ 1 :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.cofinite_v_le_one hz

theorem numberField_adjoin' {s : Set ℂ} (hs : s.Finite) (h : ∀ z ∈ s, z ∈ alg) :
    NumberField (IntermediateField.adjoin ℚ s) :=
  Conjectures.Bsd.ShaAvCoarsePoincareDescent.OAI.NumberTheory.ShaFiniteness.numberField_adjoin
    hs h

theorem numberField_sup (K L : Amb) [NumberField K] [NumberField L] :
    NumberField ↥(K ⊔ L) :=
  NumberField.of_module_finite ℚ _

theorem numberField_bot : NumberField (⊥ : Amb) :=
  NumberField.of_module_finite ℚ _

theorem slack_wFinite_log (c : Slack) : WFinite (fun w => Real.log (c.toFun w)) := by
  refine ⟨⟨⊥, numberField_bot, fun _ _ h => congrArg _ ?_⟩, ?_⟩
  · exact (over_iff'.mpr fun w g _ => Sl.wact c w g) h
  · filter_upwards [Sl.cofinite c] with p hp e
    rw [hp, Real.log_one]

end Sum

/-! ## Real quadratic functions on abelian groups (OAI `RankCircuits/EC/Quadratic`) -/

section Quad

variable {G : Type*} [AddCommGroup G]

/-- Parallelogram law. -/
def Quadratic (f : G → ℝ) : Prop :=
  ∀ x y, f (x + y) + f (x - y) = 2 * (f x + f y)

variable {f : G → ℝ}

theorem Quadratic.zero (h : Quadratic f) : f 0 = 0 := by
  have := h 0 0
  simp only [add_zero, sub_zero] at this
  linarith

theorem Quadratic.neg (h : Quadratic f) (x : G) : f (-x) = f x := by
  have := h 0 x
  rw [zero_add, zero_sub, h.zero] at this
  linarith

theorem Quadratic.nsmul (h : Quadratic f) (n : ℕ) (x : G) : f (n • x) = n ^ 2 * f x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h.zero]
  | one => simp
  | more n ih ih' =>
    have := h ((n + 1) • x) x
    rw [ih', show (n + 1) • x - x = n • x by simp [add_smul], ih, ← succ_nsmul] at this
    push_cast at *
    linarith

theorem nonpos_of_quadratic (hq : Quadratic f) {c : ℝ} (h : ∀ x, f x ≤ c) (x : G) :
    f x ≤ 0 := by
  by_contra! e
  obtain ⟨n, hn⟩ := exists_nat_gt (c / f x)
  have hn2 : (n : ℝ) ≤ n ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  exact ((div_lt_iff₀ e).mp (hn.trans_le hn2)).not_ge (by rw [← hq.nsmul]; exact h _)

end Quad

/-! ## Algebraic points (OAI `Metric/Rat`) -/

theorem Rat.exists_numberField {X : PV} {x : X.pts} (hx : X.Rat alg x) :
    ∃ K : Amb, NumberField K ∧ X.Rat K x :=
  ⟨IntermediateField.adjoin ℚ (Set.range (X.coord x)),
    numberField_adjoin' (Set.finite_range _) (by rintro _ ⟨i, rfl⟩; exact hx i),
    fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

theorem defined_alg (X : AV) [X.Algebraic] : X.Defined alg :=
  Gal.av_defined_alg X

/-- Group of `alg`-rational points. -/
def ratGroup (X : AV) [X.Algebraic] : AddSubgroup X.pts :=
  { carrier := {x | X.toPV.Rat alg x}, zero_mem' := Defined.rat_zero (defined_alg X),
    neg_mem' := Defined.rat_neg (defined_alg X), add_mem' := Defined.rat_add (defined_alg X) }

/-! ## Quadratic height (OAI `Metric/Height`) -/

theorem cofinite_size (X : PV) {x : X.pts} (hx : X.Rat alg x) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, X.size (.fin e) x = 1 := by
  filter_upwards [eventually_all.mpr fun i => cofinite_v_le_one' (hx i)] with p hp e
  refine le_antisymm ?_ (one_le_size X _ x)
  exact W.sup_le (World.fin e) zero_le_one fun i => hp i e

section Height

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic] {x y : X.pts}

theorem cofinite_weight (hx : X.toPV.Rat alg x) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, X.weight (.fin e) x = 1 := by
  filter_upwards [Sl.cofinite X.slack, cofinite_size X.toPV hx] with p hs h e
  rw [weight_eq X (hs e), h e, inv_one]

theorem Defined.over_log_weight {K : Amb} (hX : X.Defined K) (hx : X.toPV.Rat K x) :
    Over K (fun w => Real.log (X.weight w x)) :=
  fun _ _ h => congrArg _ (Defined.weight_eq hX hx fun _ hz => over_v' hz h)

theorem wFinite_log_weight (hx : X.toPV.Rat alg x) :
    WFinite (fun w => Real.log (X.weight w x)) := by
  obtain ⟨K, hK0, hK⟩ := AV.Algebraic.exists_defined (X := X)
  obtain ⟨L, hL0, hL⟩ := Rat.exists_numberField hx
  refine ⟨⟨K ⊔ L, numberField_sup K L, Defined.over_log_weight X
    (fun _ hg => hK (Gal.fixes_mono hg le_sup_left)) (Rat.mono hL le_sup_right)⟩, ?_⟩
  filter_upwards [cofinite_weight X hx] with p hp e
  rw [hp, Real.log_one]

theorem log_weight_para (w : World) (x y : X.pts) :
    Real.log (w.v (X.para x y)) + 2 * (Real.log (X.weight w x) + Real.log (X.weight w y)) =
      Real.log (X.weight w (x + y)) + Real.log (X.weight w (x - y)) := by
  have hv : 0 < w.v (X.para x y) := w.v.pos (AVX.para_ne_zero X x y)
  have hx := weight_pos X w x
  have hy := weight_pos X w y
  symm
  rw [← Real.log_mul (weight_pos X w _).ne' (weight_pos X w _).ne', ← weight_para,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem height_parallelogram (hx : X.toPV.Rat alg x) (hy : X.toPV.Rat alg y) :
    X.height (x + y) + X.height (x - y) = 2 * (X.height x + X.height y) := by
  unfold AV.height
  have h := asum_congr' fun w => log_weight_para X w x y
  rw [asum_add', asum_add', asum_const_mul', asum_add',
    asum_log_v' (Defined.para_mem (defined_alg X) hx hy)] at h
  linarith

theorem quadratic_height : Quadratic (fun x : ratGroup X => X.height x) :=
  fun x y => height_parallelogram X x.property y.property

theorem height_nonneg (hx : X.toPV.Rat alg x) : 0 ≤ X.height x := by
  have hq : Quadratic (fun x : ratGroup X => -X.height x) :=
    fun x y => by linarith [quadratic_height X x y]
  apply neg_nonpos.mp
  exact nonpos_of_quadratic hq (fun x => by
    rw [AV.height, neg_neg]
    exact asum_mono' (wFinite_log_weight X x.property) (slack_wFinite_log X.slack) fun _ =>
      Real.log_le_log (weight_pos X _ _) (weight_le X _ _)) ⟨x, hx⟩

theorem height_zero : X.height 0 = 0 := (quadratic_height X).zero

theorem height_neg (hx : X.toPV.Rat alg x) : X.height (-x) = X.height x :=
  (quadratic_height X).neg ⟨x, hx⟩

theorem height_nsmul (n : ℕ) (hx : X.toPV.Rat alg x) :
    X.height (n • x) = n ^ 2 * X.height x :=
  (quadratic_height X).nsmul n ⟨x, hx⟩

theorem height_add_le (hx : X.toPV.Rat alg x) (hy : X.toPV.Rat alg y) :
    X.height (x + y) ≤ 2 * (X.height x + X.height y) := by
  linarith [height_parallelogram X hx hy,
    height_nonneg X (Defined.rat_sub (defined_alg X) hx hy)]

theorem height_sub_le (hx : X.toPV.Rat alg x) (hy : X.toPV.Rat alg y) :
    X.height (x - y) ≤ 2 * (X.height x + X.height y) := by
  linarith [height_parallelogram X hx hy,
    height_nonneg X (Defined.rat_add (defined_alg X) hx hy)]

variable {X} in
theorem Stable.height_act {g : AutC} (hg : X.Stable g) (hx : X.toPV.Rat alg x) :
    X.height (X.toPV.act g x) = X.height x := by
  unfold AV.height
  simp_rw [Stable.weight_act hg]
  exact congrArg (fun t => -t) (asum_wact' (wFinite_log_weight X hx) g)

end Height

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met
