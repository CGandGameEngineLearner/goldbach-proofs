import Mathlib

/-!
Pure signature-only interfaces for `OAI/NumberTheory/RankCircuits/Por/`
(53 files, 5,712 lines) decomposed into 5 independent `≤ 100 pt` public tasks:
1. `PePorRatioZoom` (`Por/Ratio.lean`)
2. `PePorSlopeFloor` (`Por/Slope.lean`)
3. `PePorRefundDiamond` (`Por/Refund.lean`, `Por/Diamond.lean`)
4. `PePorBrakeFuel` (`Por/Brake.lean`, `Por/Oath.lean`, `Por/Recur.lean`)
5. `PePorColdHotMotion` (`Por/ColdLaw.lean`, `Por/Take.lean`, `Por/Motion.lean`)

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero proofs, zero instances, and zero banned tokens are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.UpperPorEchoV1.Por

open Filter
open scoped Topology

/-! ## Task 1: `Por/Ratio.lean` -/

/-- Prime ratio `(p : ℝ) ^ (-j)` matching `Por.Grove.ratio`. -/
def groveRatio (p : ℕ) (j : ℤ) : ℝ :=
  (p : ℝ) ^ (-j)

/-- Zoomed span `s * (p : ℝ) ^ (-j)` matching `Por.Grove.distill`. -/
def zoomSpan (s : ℝ) (p : ℕ) (j : ℤ) : ℝ :=
  s * groveRatio p j

/-- Asymptotic upper bound predicate matching `Por.AtMost`. -/
def AtMost {ι : Type*} (m : Filter ι) (f : ι → ℝ) (b : ℝ) : Prop :=
  ∃ g : ι → ℝ, (∀ j, f j ≤ g j) ∧ Tendsto g m (𝓝 b)

/-- Public task 1 (`75 pt`): positivity, vanishing limits, and `AtMost` rules. -/
def PePorRatioZoom : Prop :=
  (∀ (p : ℕ), 1 < p →
    (∀ j : ℤ, 0 < groveRatio p j) ∧
    Tendsto (groveRatio p) atTop (𝓝 0) ∧
    (∀ s : ℝ, Tendsto (zoomSpan s p) atTop (𝓝 0))) ∧
  (∀ {ι : Type*} (m : Filter ι) (f g h : ι → ℝ) (b : ℝ),
    ((∀ j, f j ≤ g j) → Tendsto g m (𝓝 b) → AtMost m f b) ∧
    (AtMost m f b → (∀ j, h j ≤ f j) → AtMost m h b))

/-! ## Task 2: `Por/Slope.lean` -/

/-- Nonnegative rate function with superadditive total matching `Por.Slope`. -/
structure SuperSlope where
  f : {x : ℝ // 0 < x} → ℝ
  nn : ∀ x, 0 ≤ f x
  add : ∀ x y : {x : ℝ // 0 < x},
    x.1 * f x + y.1 * f y ≤ (x.1 + y.1) * f ⟨x.1 + y.1, add_pos x.2 y.2⟩

/-- Infimum of the rate matching `Por.Slope.floor`. -/
def SuperSlope.floor (s : SuperSlope) : ℝ :=
  sInf {v : ℝ | ∃ x : {x : ℝ // 0 < x}, s.f x = v}

/-- Public task 2 (`95 pt`): `floor_le`, `pack`, `slope_bound`, `small`, `limit_small`,
and `const` under doubling equality. -/
def PePorSlopeFloor : Prop :=
  ∀ s : SuperSlope,
    (∀ x, s.floor ≤ s.f x) ∧
    (∀ x y : {x : ℝ // 0 < x}, (y.1 - x.1) * s.f x ≤ y.1 * s.f y) ∧
    (∀ (C D : ℝ), (∀ y : {x : ℝ // 0 < x}, y.1 * s.f y ≤ y.1 * C + D) →
      ∀ x, s.f x ≤ C) ∧
    (∀ a : ℝ, s.floor < a →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : {x : ℝ // 0 < x}, x.1 < δ → s.f x < a) ∧
    (∀ {ι : Type*} (l : Filter ι) (z : ι → {x : ℝ // 0 < x}),
      Tendsto (fun i => (z i).1) l (𝓝 0) →
      Tendsto (fun i => s.f (z i)) l (𝓝 s.floor)) ∧
    ((∀ x : {x : ℝ // 0 < x},
        (x.1 + x.1) * s.f ⟨x.1 + x.1, add_pos x.2 x.2⟩ = x.1 * s.f x + x.1 * s.f x) →
      ∀ x, s.f x = s.floor)

/-! ## Task 3: `Por/Refund.lean` + `Por/Diamond.lean` -/

/-- Leakage function on a lattice with dimension functional matching `Sub.leak`. -/
def latLeak {L : Type*} [Lattice L] (dim : L → ℝ) (U V : L) : ℝ :=
  dim U - dim (U ⊓ V)

/-- Kernel refund matching `Por.refund`. -/
def latRefund {L : Type*} [Lattice L] (dim : L → ℝ) (K U V : L) : ℝ :=
  latLeak dim (U ⊓ K) V

/-- Submodular dimension lattice laws for exact kernel-image pairs. -/
structure DimMap {L M : Type*} [Lattice L] [Lattice M]
    (dimL : L → ℝ) (dimM : M → ℝ) where
  img : L → M
  ker : L
  mono : Monotone img
  dim_eq : ∀ U : L, dimL (U ⊓ ker) + dimM (img U) = dimL U

/-- Public task 3 (`85 pt`): `refund_both`, `refund_left`, `map_inf_le`, `refund_le`,
`refund_comp_le`, `refund_le_comp`, `refund_mono`, and `diamond` rebate inequality. -/
def PePorRefundDiamond : Prop :=
  (∀ {L M N : Type*} [Lattice L] [Lattice M] [Lattice N]
    (dimL : L → ℝ) (dimM : M → ℝ) (dimN : N → ℝ),
    Monotone dimL → Monotone dimM → Monotone dimN →
    (∀ A B : L, dimL (A ⊔ B) + dimL (A ⊓ B) = dimL A + dimL B) →
    ∀ (f : DimMap dimL dimM) (g : DimMap dimM dimN) (Kcomp : L),
      (∀ U : L, dimL (U ⊓ Kcomp) + dimN (g.img (f.img U)) = dimL U) →
      ∀ (U V K₁ K₂ : L),
    latRefund dimL f.ker U V = latRefund dimL f.ker U (V ⊓ f.ker) ∧
    latLeak dimL U V - latRefund dimL f.ker U V =
      dimM (f.img U) - dimM (f.img (U ⊓ V)) ∧
    f.img (U ⊓ V) ≤ f.img U ⊓ f.img V ∧
    latLeak dimM (f.img U) (f.img V) + latRefund dimL f.ker U V ≤ latLeak dimL U V ∧
    latLeak dimM (f.img U) (f.img V) - latRefund dimM g.ker (f.img U) (f.img V) ≤
      latLeak dimL U V - latRefund dimL Kcomp U V ∧
    latRefund dimL f.ker U V + latRefund dimM g.ker (f.img U) (f.img V) ≤
      latRefund dimL Kcomp U V ∧
    (K₁ ≤ K₂ → latRefund dimL K₁ U V ≤ latRefund dimL K₂ U V)) ∧
  (∀ (lb lr lq lv lB eL eB eR eQ eV : ℝ),
    lb + lr + lq ≤ lB + lv →
    (lb + lr + lq ≤ lB + lv → eL + eR + eQ ≤ eB + eV) →
    eL - eV ≤ eB - eR - eQ)

/-! ## Task 4: `Por/Brake.lean` + `Por/Oath.lean` + `Por/Recur.lean` -/

/-- Fuel functional matching `Por.Body.fuel`. -/
def bodyFuel (mass pace : ℝ) : ℝ :=
  mass * pace

/-- Pointer lower bound polynomial matching `Por.Oath.lower`. -/
def oathLower (x : ℝ) : ℝ :=
  2 * x ^ 2 - 4 * |x| ^ 3

/-- Public task 4 (`80 pt`): `Brake` fuel finiteness/monotonicity/superadditivity
and `Oath.lower` quantitative positivity bounds. -/
def PePorBrakeFuel : Prop :=
  (∀ (m₁ m₂ m₃ s₁ s₂ s₃ : ℝ),
    0 < m₁ → 0 ≤ m₂ → 0 ≤ m₃ → 0 ≤ s₁ → 0 ≤ s₂ → 0 ≤ s₃ →
    (s₁ ≤ 1 → bodyFuel m₁ s₁ ≤ m₁) ∧
    (bodyFuel m₂ s₂ ≤ bodyFuel m₁ s₁ → bodyFuel m₂ s₂ ≤ bodyFuel m₁ s₁) ∧
    (bodyFuel m₂ s₂ + bodyFuel m₃ s₃ ≤ bodyFuel m₁ s₁ →
      0 ≤ bodyFuel m₁ s₁ - bodyFuel m₂ s₂ - bodyFuel m₃ s₃) ∧
    (m₂ * s₂ ≤ m₁ * s₁ → s₁ ≤ 1 → m₁ ≤ m₂ → s₂ ≤ 1)) ∧
  (∀ x : ℝ,
    (0 < |x| → |x| < (1 / 2 : ℝ) → 0 < oathLower x) ∧
    (|x| ≤ (1 / 2 : ℝ) → 0 ≤ oathLower x) ∧
    (|x| ≤ (1 / 3 : ℝ) → (2 / 3 : ℝ) * x ^ 2 ≤ oathLower x) ∧
    oathLower x ≤ 2 * x ^ 2)

/-! ## Task 5: `Por/ColdLaw.lean` + `Por/Take.lean` + `Por/Motion.lean` -/

/-- Abstract bridge-passing relation matching `Por.Bridge.passes`. -/
structure Passes (Epi : Prop) (P Q : ℝ → Prop) : Prop where
  epi : Epi
  seen : ∀ h : ℝ, P h → Q h

/-- Abstract motion table combining cold and hot passes matching `Por.Table`. -/
structure MotionTable (ColdOK HotOK : ℝ → ℝ → ℕ → Prop) (ξ ε : ℝ) (m : ℕ) : Prop where
  cold : ColdOK ξ ε m
  hot : HotOK ξ ε m

/-- Public task 5 (`95 pt`): `Passes` identity/composition closure, `winter`/`summer`/`table`
assembly, and eventual simultaneous angle-coverage theorem mirroring `Por.motion`. -/
def PePorColdHotMotion : Prop :=
  (∀ (E₁ E₂ : Prop) (P Q R : ℝ → Prop),
    Passes True P P ∧
    (Passes E₁ P Q → Passes E₂ Q R → Passes (E₁ ∧ E₂) P R)) ∧
  (∀ (Slow : Filter ℝ) (ColdOK HotOK : ℝ → ℝ → ℕ → Prop),
    (∀ ξ ε m, ColdOK ξ ε m → HotOK ξ ε m) →
    (∀ᶠ ξ in Slow, ∀ᶠ ε in Slow, ∃ m : ℕ, ColdOK ξ ε m) →
    ∀ᶠ ξ in Slow, ∀ᶠ ε in Slow, ∃ m : ℕ, MotionTable ColdOK HotOK ξ ε m) ∧
  (∀ (x : ℝ) (v : ℝ × ℝ), x * v.1 = (x * v.1 + 0 * v.2))

end Conjectures.Bsd.UpperPorEchoV1.Por
