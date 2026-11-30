import New.OneLift.ComparisonOperator.FirstFactors
import New.UpperBound.Divisibility.ChainValuation

/-!
# The lift of a character: denominators, and one group ring element for all twists

Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `ϑ` be a tame character with set of places
(modulus) `Q`, and let `New.Data.CriticalPair.trivialLift` be the lift of `ν ϑ`, a normalised theta
lift from `U(1)` to `U(2 z)`. The number `New.Data.CriticalPair.integralAlgebraicPart` is an integer
multiple of its normalised squared norm `New.Data.CriticalPair.algPart`.

* `New.Data.CriticalPair.trivialLift_apply`: the lift as a finite sum of values of the kernel
  `New.Data.CriticalPair.pointKernel`.
* `New.Data.CriticalPair.weylGauge_denomBound_smul_pointKernel_le_one`:
  `New.Data.CriticalPair.denomBound` times each kernel value is integral at primes prime to the norm
  of `Q`, in terms of the gauge `New.weylGauge`.
* `New.Data.CriticalPair.denomBound_smul_trivialLift_mem_integralForms`,
  `New.Data.CriticalPair.integralAlgebraicPart_mem_integralAway`: so
  `New.Data.CriticalPair.denomBound` times the lift is an integral form away from `Q`, and
  `New.Data.CriticalPair.integralAlgebraicPart` is an integral number away from `Q`.
* `New.Data.CriticalPair.norm_sq_trivialLift_eq_sum`: the squared norm of the lift as a double sum
  of values of the tame character times pairings `New.Data.CriticalPair.kernelPairing` that depend
  on `Q` only.
* `New.Data.TameChar.IsIntegralMeasure`: functions of `ϑ` given, on the tame characters with set
  `Q`, by one element of the group ring of `U(1)(𝔸)` that is integral away from `Q`.
* `New.Data.CriticalPair.isIntegralMeasure_integralAlgebraicPart`: the multiple
  `New.Data.CriticalPair.integralAlgebraicPart` is such a function.

Notions from other files:
* `New.Data.TameChar`: a character of `U(1)(𝔸)` of weight 0 with tame part supported on a finite set
  `Q` of places of norm prime to `D.M * D.N`, `Q` disjoint from its conjugate.
* `New.Data.CriticalPair`: a critical pair, that is, an integer `1 ≤ z ≤ t` and a character `ν` of
  `U(1)(𝔸)` of weight `-c`, with `z ≤ c(v) ≤ 4b` and tame part supported on the chosen places.
* `New.Data.CriticalPair.HasLiftRank`: the index set `n` has `2 z` elements and `z ≥ 2`, for the
  pair `p = (ν, z)`.

## Relation to the literature

This file proves, for this data, versions of known results: integral group-ring elements that
interpolate twisted values of Hecke L-functions (see `New.Congruences.Selmer.ClassSums`), which are
squared norms of theta lifts from U(1) (see `Lib.SiegelWeil.RallisInner.SharpData`). Here only the
side of the squared norms is treated.
-/

noncomputable section

/-!
## Arbitrary-CM per-place lift integrality and group-ring measures

Generalises the point-kernel expansion, form integrality, and group-ring measure theorem to any CM
field `E` with `[CMType E] [WeilData E]` and per-place jet scales `b : InfinitePlace E → ℂ`
(scaling `X.trivialLift` by `a ^ card n * ∏ τ, b τ ^ X.rowLength τ`, matching R9 §4/§6 & DATUM Z7).
-/

namespace New.LValueData

open Matrix Fintype LevelPlaces Complex Circle Finset Exchange Rows

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  (X : LValueData E n)

/-- The point datum of `X` with vacuum scale `a`: `a ^ card (n × Unit)` times the vacuum off the
places of `X` and `identityBlockIndicator` modulo `levelModulus 1`. -/
def pointDatum (a : ℂ) : ((stdSpace E Unit).hom (stdSpace E n)).finitePart :=
  a ^ Fintype.card (n × Unit) •
    vacuumDatum (stdSpace E Unit) (stdSpace E n) (X.descentPair.levelModulus 1)
      X.descentPair.identityBlockIndicator

/-- The per-place rescaled point kernel of `X` at vacuum scale `a` and per-place jet scales
`b : InfinitePlace E → ℂ`. At constant `b = fun _ ↦ c`, this equals
`X.kernelValue c (X.pointDatum a)`. -/
def pointKernel (a : ℂ) (b : NumberField.InfinitePlace E → ℂ) (g : Gf E Unit) (h : Gf E n) :
    WeylIndexFamily (fun _ : NumberField.InfinitePlace E ↦ n) X.descentPair.columnCount → ℂ :=
  schurJet X.descentPair.columnCount
      (MvPowerSeries.rescale (fun x : NumberField.InfinitePlace E × n × Unit ↦ b x.1)
        (Space.jetSeries ((stdSpace E Unit).hom (stdSpace E n)) 1
          (X.descentPair.pairThetaKernel.ω ((1, g), 1, h) (X.pointDatum a)))) *ᵥ 1

/-- At a constant jet scale `b = fun _ ↦ c`, `X.pointKernel a (fun _ ↦ c)` is `X.kernelValue c`
applied to `X.pointDatum a`. -/
lemma pointKernel_const (a c : ℂ) (g : Gf E Unit) (h : Gf E n) :
    X.pointKernel a (fun _ ↦ c) g h = X.kernelValue c (X.pointDatum a) g h := by
  have h_res :
      MvPowerSeries.rescale (fun _ : NumberField.InfinitePlace E × n × Unit ↦ c)
          (Space.jetSeries ((stdSpace E Unit).hom (stdSpace E n)) 1
            (X.descentPair.pairThetaKernel.ω ((1, g), 1, h) (X.pointDatum a))) =
        Space.jetSeries ((stdSpace E Unit).hom (stdSpace E n)) c
          (X.descentPair.pairThetaKernel.ω ((1, g), 1, h) (X.pointDatum a)) := by
    rw [← Space.jetSeries_mul_eq_rescale, mul_one]
  simpa only [pointKernel, kernelValue] using congrArg (fun F ↦ schurJet X.descentPair.columnCount F *ᵥ 1) h_res

/-- Per-place scaling of `X.kernelForm g h`: multiplying by `a ^ card n * ∏ τ, b τ ^ X.rowLength τ`
equals the sum of `X.pointKernel a b (g * X.twistResidueLift A) h` over `A : TwistGL`. -/
lemma smul_kernelForm_apply (a : ℂ) (b : NumberField.InfinitePlace E → ℂ) (g : Gf E Unit)
    (h : Gf E n) :
    (a ^ card n * ∏ τ : NumberField.InfinitePlace E, b τ ^ X.rowLength τ) • X.kernelForm g h =
      ∑ A : TwistGL X.toLevelPlaces Unit, X.pointKernel a b (g * X.twistResidueLift A) h := by
  have h_sum_omega :
      ∑ A : TwistGL X.toLevelPlaces Unit,
          X.descentPair.pairThetaKernel.ω ((1, g * X.twistResidueLift A), 1, h)
            (vacuumDatum (stdSpace E Unit) (stdSpace E n) (X.descentPair.levelModulus 1)
              X.descentPair.identityBlockIndicator) =
        X.descentPair.pairThetaKernel.ω ((1, g), 1, h) X.descentPair.blockDatum := by
    simp [vacuumDatum, DescentPair.blockDatum_eq_sum_modDatum, rep_apply_apply]
  ext i
  have h_rescale :
      (∑ A : TwistGL X.toLevelPlaces Unit, X.pointKernel a b (g * X.twistResidueLift A) h) i =
        a ^ card n *
          (schurJet X.descentPair.columnCount
            (MvPowerSeries.rescale (fun x : NumberField.InfinitePlace E × n × Unit ↦ b x.1)
              (Space.jetSeries ((stdSpace E Unit).hom (stdSpace E n)) 1
                (X.descentPair.pairThetaKernel.ω ((1, g), 1, h) X.descentPair.blockDatum))) *ᵥ 1)
            i := by
    have h_res_smul (c : ℂ) (F : MvPowerSeries (NumberField.InfinitePlace E × n × Unit) ℂ) :
        MvPowerSeries.rescale (fun x : NumberField.InfinitePlace E × n × Unit ↦ b x.1) (c • F) =
          c • MvPowerSeries.rescale (fun x : NumberField.InfinitePlace E × n × Unit ↦ b x.1) F := by
      ext d
      simp only [MvPowerSeries.coeff_rescale, map_smul, smul_eq_mul]
      ring
    have h_res_sum {ι : Type} (s : Finset ι)
        (F : ι → MvPowerSeries (NumberField.InfinitePlace E × n × Unit) ℂ) :
        MvPowerSeries.rescale (fun x : NumberField.InfinitePlace E × n × Unit ↦ b x.1)
            (∑ x ∈ s, F x) =
          ∑ x ∈ s, MvPowerSeries.rescale (fun x : NumberField.InfinitePlace E × n × Unit ↦ b x.1)
            (F x) := by
      ext d
      simp [MvPowerSeries.coeff_rescale]
    have h_term (A : TwistGL X.toLevelPlaces Unit) :
        X.pointKernel a b (g * X.twistResidueLift A) h =
          a ^ card n •
            (schurJet X.descentPair.columnCount
              (MvPowerSeries.rescale (fun x : NumberField.InfinitePlace E × n × Unit ↦ b x.1)
                (Space.jetSeries ((stdSpace E Unit).hom (stdSpace E n)) 1
                  (X.descentPair.pairThetaKernel.ω ((1, g * X.twistResidueLift A), 1, h)
                    (vacuumDatum (stdSpace E Unit) (stdSpace E n) (X.descentPair.levelModulus 1)
                      X.descentPair.identityBlockIndicator)))) *ᵥ 1) := by
      simp only [pointKernel, pointDatum, Fintype.card_prod, Fintype.card_unit, mul_one,
        SetLike.val_smul, map_smul, h_res_smul, smul_mulVec]
    rw [← h_sum_omega, map_sum, h_res_sum, map_sum, sum_mulVec]
    simp only [h_term, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [h_rescale, X.schurJet_rescale_jetSeries_eq_kernelForm b g h i]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Per-place scaled lift expansion over an arbitrary CM field `E`: when `U(1)` classes at
`X.chosenLevel` have trivial stabilisers, `((a ^ card n * ∏ τ, b τ ^ X.rowLength τ) • X.trivialLift) h`
is the sum of `X.pointKernel a b (c.1.out * X.twistResidueLift c.2) h`. -/
lemma scaledLift_apply (a : ℂ) (b : NumberField.InfinitePlace E → ℂ)
    (h_aut : ∀ g : Gf E Unit, classAut (stdSpace E Unit).Γf X.chosenLevel g = ⊥) (h : Gf E n) :
    ((a ^ card n * ∏ τ : NumberField.InfinitePlace E, b τ ^ X.rowLength τ) • X.trivialLift) h =
      ∑ c : StdClasses (n := Unit) X.chosenLevel × TwistGL X.toLevelPlaces Unit,
        X.pointKernel a b (c.1.out * X.twistResidueLift c.2) h := by
  have lift_eq : X.trivialLift = ∑ c : StdClasses (n := Unit) X.chosenLevel, X.kernelForm c.out := by
    change classSum (stdSpace E Unit).Γf X.chosenLevel X.kernelForm = _
    rw [classSum, ← finsum_eq_sum_of_fintype]
    exact finsum_congr fun c ↦ by simp [h_aut]
  rw [sum_prod_type, lift_eq]
  simp only [← X.smul_kernelForm_apply a b, apply_eq_evalForm, map_smul, map_sum, smul_sum]

/-- Per-place scaled lift integrality over an arbitrary CM field `E`: if `d` times every point
kernel value has gauge at most `1` at `j`, then `d` times the per-place scaled lift is an integral
form at `j`. -/
lemma smul_scaledLift_mem_integralForms {l : ℕ} [Fact l.Prime] (j : PadicPlace l)
    (a : ℂ) (b : NumberField.InfinitePlace E → ℂ) {d : ℕ}
    (h_aut : ∀ g : Gf E Unit, classAut (stdSpace E Unit).Γf X.chosenLevel g = ⊥)
    (h_gauge : ∀ (g : Gf E Unit) (h : Gf E n),
      weylGauge (ι := j) X.descentPair.columnCount 0 h ((d : ℂ) • X.pointKernel a b g h) ≤ 1) :
    (d : ℂ) • ((a ^ card n * ∏ τ : NumberField.InfinitePlace E, b τ ^ X.rowLength τ) •
        X.trivialLift) ∈ LevelForm.integralForms j := by
  intro h
  change weylGauge X.descentPair.columnCount X.descentPair.detExp h
    ((d : ℂ) • ((a ^ card n * ∏ τ : NumberField.InfinitePlace E, b τ ^ X.rowLength τ) •
      X.trivialLift) h) ≤ 1
  rw [X.scaledLift_apply a b h_aut, Finset.smul_sum,
    show X.descentPair.detExp = 0 from funext fun τ ↦ by simp]
  exact weylGauge_sum_le h zero_le_one fun c _ ↦ h_gauge _ h

/-- Away-from-`N` integrality of the squared norm of a per-place scaled lift over an arbitrary CM
field `E`. -/
lemma norm_sq_scaledLift_mem_integralAway (a : ℂ) (b : NumberField.InfinitePlace E → ℂ)
    {A d N : ℕ}
    (h_aut : ∀ g : Gf E Unit, classAut (stdSpace E Unit).Γf X.chosenLevel g = ⊥)
    (hA : ∀ k : Gf E n, Nat.card (classAut stdRatPoints X.descentPair.levelGroup k) ∣ A)
    (h_gauge : ∀ (l : ℕ) [Fact l.Prime] (j : PadicPlace l), l.Coprime N →
      ∀ (g : Gf E Unit) (h : Gf E n),
        weylGauge (ι := j) X.descentPair.columnCount 0 h ((d : ℂ) • X.pointKernel a b g h) ≤ 1) :
    ((A * d ^ 2 : ℕ) : ℂ) *
      ((‖(a ^ card n * ∏ τ : NumberField.InfinitePlace E, b τ ^ X.rowLength τ) •
        X.trivialLift‖ : ℂ) ^ 2 / (N : ℂ) ^ (card n - 1)) ∈ Seesaw.integralAway N := by
  intro l _ hl j
  let φ : X.descentPair.FormV :=
    (d : ℂ) • ((a ^ card n * ∏ τ : NumberField.InfinitePlace E, b τ ^ X.rowLength τ) •
      X.trivialLift)
  have h_inner : ‖j (A • inner ℂ φ φ)‖ ≤ 1 :=
    LevelForm.norm_nsmul_inner_le_one φ φ ⟨j⟩ hA
      (X.smul_scaledLift_mem_integralForms ⟨j.comp (starRingEnd ℂ)⟩ a b h_aut
        (h_gauge l ⟨j.comp (starRingEnd ℂ)⟩ hl))
      (X.smul_scaledLift_mem_integralForms ⟨j⟩ a b h_aut (h_gauge l ⟨j⟩ hl))
  have h_value :
      ((A * d ^ 2 : ℕ) : ℂ) *
          ((‖(a ^ card n * ∏ τ : NumberField.InfinitePlace E, b τ ^ X.rowLength τ) •
            X.trivialLift‖ : ℂ) ^ 2 / (N : ℂ) ^ (card n - 1)) =
        A • inner ℂ φ φ / (N : ℂ) ^ (card n - 1) := by
    simp [φ, inner_self_eq_norm_sq_to_K, norm_smul, mul_pow, mul_assoc, mul_div_assoc]
  rwa [h_value, map_div₀, map_pow, map_natCast, norm_div, norm_pow, hl.norm_natCast_eq_one, one_pow,
    div_one]

/-- The class-sum pairing of two per-place point kernels of `X` at `(g b, k)` and `(g a, k)`. -/
def kernelPairing (a : ℂ) (b : NumberField.InfinitePlace E → ℂ)
    (x y : StdClasses (n := Unit) X.chosenLevel × TwistGL X.toLevelPlaces Unit) : ℂ :=
  classSum stdRatPoints X.descentPair.levelGroup fun k : Gf E n ↦
    gramForm (X.pointKernel a b (y.1.out * X.twistResidueLift y.2) k)
      (X.pointKernel a b (x.1.out * X.twistResidueLift x.2) k)

private lemma mul_classSum_gramForm_mem_embValRing {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {κ : NumberField.InfinitePlace E → ℕ → ℕ}
    {K : Subgroup (Gf E n)} [HasFiniteType stdRatPoints K]
    {A d l : ℕ} [Fact l.Prime] (j : PadicPlace l)
    (hA : ∀ k : Gf E n, Nat.card (classAut stdRatPoints K k) ∣ A)
    {f₁ f₂ : Gf E n → WeylIndex n κ → ℂ}
    (hf₁ : ∀ k : Gf E n,
      weylGauge (ι := ⟨j.ιₚ.comp (starRingEnd ℂ)⟩) κ 0 k ((d : ℂ) • f₁ k) ≤ 1)
    (hf₂ : ∀ k : Gf E n, weylGauge (ι := j) κ 0 k ((d : ℂ) • f₂ k) ≤ 1) :
    (A * d ^ 2 : ℕ) * classSum stdRatPoints K (fun k ↦ gramForm (f₁ k) (f₂ k)) ∈
      embValRing (ι := j) := by
  have scaled_eq :
      (A * d ^ 2 : ℕ) * classSum stdRatPoints K (fun k ↦ gramForm (f₁ k) (f₂ k)) =
        A • classSum stdRatPoints K fun k ↦ gramForm ((d : ℂ) • f₁ k) ((d : ℂ) • f₂ k) := by
    simp [← mul_classSum, sq, mul_assoc]
  rw [scaled_eq]
  refine smul_classSum_mem _ hA fun k ↦ ?_
  exact gramForm_mem_embValRing j (hf₁ k) (hf₂ k)

/-- Integrality of `(A * d ^ 2) * X.kernelPairing a b x y` at an `l`-adic place `j` when `d` times
every point kernel value has gauge at most `1` at `j` and at `j ∘ conj`. -/
lemma mul_kernelPairing_mem_embValRing (a : ℂ) (b : NumberField.InfinitePlace E → ℂ)
    {A d : ℕ} {l : ℕ} [Fact l.Prime] (j : PadicPlace l)
    (hA : ∀ k : Gf E n, Nat.card (classAut stdRatPoints X.descentPair.levelGroup k) ∣ A)
    (h_gauge : ∀ (g : Gf E Unit) (h : Gf E n),
      weylGauge (ι := j) X.descentPair.columnCount 0 h ((d : ℂ) • X.pointKernel a b g h) ≤ 1)
    (h_gauge' : ∀ (g : Gf E Unit) (h : Gf E n),
      weylGauge (ι := ⟨j.ιₚ.comp (starRingEnd ℂ)⟩) X.descentPair.columnCount 0 h
        ((d : ℂ) • X.pointKernel a b g h) ≤ 1)
    (x y : StdClasses (n := Unit) X.chosenLevel × TwistGL X.toLevelPlaces Unit) :
    (A * d ^ 2 : ℕ) * X.kernelPairing a b x y ∈ embValRing (ι := j) :=
  mul_classSum_gramForm_mem_embValRing j hA (fun k ↦ h_gauge' _ k) (fun k ↦ h_gauge _ k)

/-- Twist lift data `X` by a weight-`0` character `χ` of `U(1)(𝔸_E)` whose tame part `ψ` is
trivial off `X.places`, keeping `toLevelPlaces` and `rowLength` unchanged. -/
def twistBy (χ : AutChar E) (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (hχ : χ.HasWeight 0 ψ) (hψ : ∀ w ∉ X.places, ψ w = 1) : LValueData E n where
  toLevelPlaces := X.toLevelPlaces
  rowLength := X.rowLength
  u1Char := X.u1Char * χ
  tamePart := X.tamePart * ψ
  hasWeight := by simpa using X.hasWeight.mul hχ
  one_lt_card := X.one_lt_card
  unramified w hw := by simp [X.unramified w hw, hψ w hw]

/-- Per-place scaled lift of `X.twistBy χ ψ hχ hψ` expanded as a sum of `χ(det (1, g))⁻¹` times
`X.pointKernel a b g h`. -/
lemma scaledLift_twistBy_apply_eq_sum_smul (a : ℂ) (b : NumberField.InfinitePlace E → ℂ)
    (h_aut : ∀ g : Gf E Unit, classAut (stdSpace E Unit).Γf X.chosenLevel g = ⊥)
    (χ : AutChar E) (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (hχ : χ.HasWeight 0 ψ) (hψ : ∀ w ∉ X.places, ψ w = 1) (h : Gf E n) :
    ((a ^ card n * ∏ τ : NumberField.InfinitePlace E, b τ ^ X.rowLength τ) •
        (X.twistBy χ ψ hχ hψ).trivialLift) h =
      ∑ x : StdClasses (n := Unit) X.chosenLevel × TwistGL X.toLevelPlaces Unit,
        (χ.1 (G.det (s := 1) (1, x.1.out * (X.twistResidueLift x.2 : Gf E Unit))) : ℂ)⁻¹ •
          X.pointKernel a b (x.1.out * X.twistResidueLift x.2) h := by
  have h_res_smul (c : ℂ) (F : MvPowerSeries (NumberField.InfinitePlace E × n × Unit) ℂ) :
      MvPowerSeries.rescale (fun x : NumberField.InfinitePlace E × n × Unit ↦ b x.1) (c • F) =
        c • MvPowerSeries.rescale (fun x : NumberField.InfinitePlace E × n × Unit ↦ b x.1) F := by
    ext d
    simp only [MvPowerSeries.coeff_rescale, map_smul, smul_eq_mul]
    ring
  have h_step := (X.twistBy χ ψ hχ hψ).scaledLift_apply a b h_aut h
  refine h_step.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  have h_omega :
      (X.twistBy χ ψ hχ hψ).descentPair.pairThetaKernel.ω
          ((1, x.1.out * X.twistResidueLift x.2), 1, h)
          ((X.twistBy χ ψ hχ hψ).pointDatum a) =
        (χ.1 (G.det (s := 1) (1, x.1.out * (X.twistResidueLift x.2 : Gf E Unit))) : ℂ)⁻¹ •
          X.descentPair.pairThetaKernel.ω ((1, x.1.out * X.twistResidueLift x.2), 1, h)
            (X.pointDatum a) := by
    have h_charV : (X.twistBy χ ψ hχ hψ).descentPair.charV = X.descentPair.charV * χ := by
      simp only [twistBy, DescentPair.charV, rankTwist]
      ac_rfl
    change pairWeil (stdSpace E Unit) (stdSpace E n) X.descentPair.charW
        (X.twistBy χ ψ hχ hψ).descentPair.charV
        ((1, x.1.out * X.twistResidueLift x.2), 1, h) (X.pointDatum a) = _
    rw [h_charV]
    simp only [pairWeil_apply, smul_smul]
    congr 1
    simp only [pairChar_apply]
    change (X.descentPair.charW.1 (G.det (1, h)) : ℂ) *
        ((X.descentPair.charV.1 (G.det (1, x.1.out * (X.twistResidueLift x.2 : Gf E Unit))) : ℂ) *
          (χ.1 (G.det (1, x.1.out * (X.twistResidueLift x.2 : Gf E Unit))) : ℂ))⁻¹ = _
    rw [mul_inv]
    ring
  change schurJet X.descentPair.columnCount
      (MvPowerSeries.rescale (fun x : NumberField.InfinitePlace E × n × Unit ↦ b x.1)
        (Space.jetSeries ((stdSpace E Unit).hom (stdSpace E n)) 1
          ((X.twistBy χ ψ hχ hψ).descentPair.pairThetaKernel.ω
            ((1, x.1.out * X.twistResidueLift x.2), 1, h)
            ((X.twistBy χ ψ hχ hψ).pointDatum a)))) *ᵥ 1 = _
  rw [h_omega, map_smul, h_res_smul, map_smul, smul_mulVec]
  rfl

/-- Squared norm of a per-place scaled twisted lift as a double sum of `χ(det (g y / g x))` times
`X.kernelPairing a b x y`, over an arbitrary CM field `E`. -/
lemma norm_sq_scaledLift_twistBy_eq_sum (a : ℂ) (b : NumberField.InfinitePlace E → ℂ)
    (h_aut : ∀ g : Gf E Unit, classAut (stdSpace E Unit).Γf X.chosenLevel g = ⊥)
    (χ : AutChar E) (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (hχ : χ.HasWeight 0 ψ) (hψ : ∀ w ∉ X.places, ψ w = 1) :
    (‖(a ^ card n * ∏ τ : NumberField.InfinitePlace E, b τ ^ X.rowLength τ) •
        (X.twistBy χ ψ hχ hψ).trivialLift‖ : ℂ) ^ 2 =
      ∑ x : StdClasses (n := Unit) X.chosenLevel × TwistGL X.toLevelPlaces Unit,
        ∑ y : StdClasses (n := Unit) X.chosenLevel × TwistGL X.toLevelPlaces Unit,
          χ.1 (G.det (s := 1)
              ((1, y.1.out * (X.twistResidueLift y.2 : Gf E Unit)) /
                (1, x.1.out * (X.twistResidueLift x.2 : Gf E Unit)))) *
            X.kernelPairing a b x y := by
  let S := StdClasses (n := Unit) X.chosenLevel × TwistGL X.toLevelPlaces Unit
  let c (x : S) : Circle :=
    χ.1 (G.det (s := 1) (1, x.1.out * (X.twistResidueLift x.2 : Gf E Unit)))
  let φ : (X.twistBy χ ψ hχ hψ).descentPair.FormV :=
    (a ^ card n * ∏ τ : NumberField.InfinitePlace E, b τ ^ X.rowLength τ) •
      (X.twistBy χ ψ hχ hψ).trivialLift
  have h_apply (k : Gf E n) :
      φ k = ∑ x : S, (c x : ℂ)⁻¹ • X.pointKernel a b (x.1.out * X.twistResidueLift x.2) k :=
    X.scaledLift_twistBy_apply_eq_sum_smul a b h_aut χ ψ hχ hψ k
  calc (‖φ‖ : ℂ) ^ 2
      = classSum stdRatPoints X.descentPair.levelGroup fun k : Gf E n ↦
          gramForm (φ k) (φ k) :=
        (inner_self_eq_norm_sq_to_K φ).symm.trans
          (LevelForm.innerAt_eq_stdClassSum (RingEquiv.refl ℂ) φ φ)
    _ = ∑ x : S, ∑ y : S, (c x : ℂ)⁻¹ * (c y * X.kernelPairing a b x y) := by
        have h_gram_aux (f : S → WeylIndex n X.descentPair.columnCount → ℂ) :
            gramForm (∑ x : S, (c x : ℂ)⁻¹ • f x) (∑ x : S, (c x : ℂ)⁻¹ • f x) =
              ∑ x : S, ∑ y : S, (c x : ℂ)⁻¹ * (c y * gramForm (f y) (f x)) := by
          simp [mul_sum, ← coe_inv_eq_conj]
        have h_gram (k : Gf E n) :
            gramForm (φ k) (φ k) =
              ∑ x : S, ∑ y : S,
                (c x : ℂ)⁻¹ * (c y *
                  gramForm (X.pointKernel a b (y.1.out * X.twistResidueLift y.2) k)
                    (X.pointKernel a b (x.1.out * X.twistResidueLift x.2) k)) := by
          rw [h_apply k]
          exact h_gram_aux fun x ↦ X.pointKernel a b (x.1.out * X.twistResidueLift x.2) k
        simp_rw [h_gram, classSum_sum, ← mul_classSum, kernelPairing]
    _ = _ := by
        simp_rw [c, map_div, Circle.coe_div, div_eq_inv_mul, mul_assoc]
        rfl

/-- **Arbitrary-CM per-place Stickelberger group-ring integral measure (`z ≥ 2`)**: for any lift
data `X` over a CM field `E`, vacuum scale `a`, per-place jet scales `b : InfinitePlace E → ℂ`, and
integers `A, d, N`, assuming `U(1)` classes have trivial stabilisers, `A` clears `U(n)` class
automorphism orders, and `d • X.pointKernel a b` has gauge at most `1` away from `N`, there is a
finite `Seesaw.integralAway N`-valued group-ring element `∑ c_i [u_i]` whose evaluation on every
weight-`0` twist `χ` supported on `X.places` equals
`A * d ^ 2 * ‖scaledLift (X.twistBy χ)‖ ^ 2 / N ^ (card n - 1)`. -/
theorem exists_integralMeasure_norm_sq_scaledLift (a : ℂ) (b : NumberField.InfinitePlace E → ℂ)
    {A d N : ℕ}
    (h_aut : ∀ g : Gf E Unit, classAut (stdSpace E Unit).Γf X.chosenLevel g = ⊥)
    (hA : ∀ k : Gf E n, Nat.card (classAut stdRatPoints X.descentPair.levelGroup k) ∣ A)
    (h_gauge : ∀ (l : ℕ) [Fact l.Prime] (j : PadicPlace l), l.Coprime N →
      ∀ (g : Gf E Unit) (h : Gf E n),
        weylGauge (ι := j) X.descentPair.columnCount 0 h ((d : ℂ) • X.pointKernel a b g h) ≤ 1) :
    ∃ (α : Type) (_ : Fintype α) (u : α → unitary (𝔸 E)) (c : α → ℂ),
      (∀ i : α, c i ∈ Seesaw.integralAway N) ∧
      ∀ (χ : AutChar E) (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ)
        (hχ : χ.HasWeight 0 ψ) (hψ : ∀ w ∉ X.places, ψ w = 1),
        ((A * d ^ 2 : ℕ) : ℂ) *
            ((‖(a ^ card n * ∏ τ : NumberField.InfinitePlace E, b τ ^ X.rowLength τ) •
              (X.twistBy χ ψ hχ hψ).trivialLift‖ : ℂ) ^ 2 / (N : ℂ) ^ (card n - 1)) =
          ∑ i : α, c i * χ.1 (u i) := by
  let S := StdClasses (n := Unit) X.chosenLevel × TwistGL X.toLevelPlaces Unit
  let u (p : S × S) : unitary (𝔸 E) :=
    G.det (s := 1) ((1, p.2.1.out * (X.twistResidueLift p.2.2 : Gf E Unit)) /
      (1, p.1.1.out * (X.twistResidueLift p.1.2 : Gf E Unit)))
  let c (p : S × S) : ℂ :=
    (A * d ^ 2 : ℕ) * X.kernelPairing a b p.1 p.2 * ((N : ℂ) ^ (card n - 1))⁻¹
  refine ⟨S × S, inferInstance, u, c, ?_, ?_⟩
  · rintro ⟨x, y⟩ l _ hl j
    have norm_inv_mem : ((N : ℂ) ^ (card n - 1))⁻¹ ∈ embValRing (ι := ⟨j⟩) :=
      show ‖j _‖ ≤ 1 by
        rw [map_inv₀, map_pow, map_natCast, norm_inv, norm_pow, hl.norm_natCast_eq_one, one_pow,
          inv_one]
    exact mul_mem (X.mul_kernelPairing_mem_embValRing a b ⟨j⟩ hA (h_gauge l ⟨j⟩ hl)
      (h_gauge l ⟨j.comp (starRingEnd ℂ)⟩ hl) x y) norm_inv_mem
  · intro χ ψ hχ hψ
    rw [X.norm_sq_scaledLift_twistBy_eq_sum a b h_aut χ ψ hχ hψ, ← sum_prod_type', sum_div,
      mul_sum]
    exact sum_congr rfl fun p _ ↦ by
      simp only [c, u]
      ring

end New.LValueData

namespace New.Data

open Matrix Fintype LValueData LevelPlaces Parameters Complex Circle Finset Exchange Rows

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P} {p : CriticalPair (P := P) D} {n : Type} [Fintype n]
  [DecidableEq n] (H : p.HasLiftRank n) (ϑ : D.TameChar)

/-- `F` is an integral measure at the modulus `Q` of `ϑ`, that is, evaluation on a group ring
element that is integral away from `Q`: there are finitely many points `u a` of `U(1)(𝔸)` and
complex numbers `c a` such that (a) `‖j (c a)‖ ≤ 1` for every prime `l` prime to the norms of the
places in `Q` and every ring map `j : ℂ →+* ℂ_[l]`, and (b) `F ϑ' = ∑ a, c a * ϑ' (u a)` for all
tame `ϑ'` of modulus `Q`. -/
def TameChar.IsIntegralMeasure (F : D.TameChar → ℂ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (u : α → unitary (𝔸 D.E)) (c : α → ℂ),
    -- (a) the coefficients are integral at every prime that does not divide the norm `ϑ.normQ`
    (∀ a : α, c a ∈ Seesaw.integralAway ϑ.normQ) ∧
    -- (b) on characters of the same modulus, `F` is evaluation on `∑ a, c a [u a]`
    ∀ ϑ' : D.TameChar, ϑ'.Q = ϑ.Q → F ϑ' = ∑ a : α, c a * ϑ'.toAutChar.1 (u a)

/-- If `F` is an integral measure at the modulus `Q` of the tame character `ϑ`, that is, given on
the characters of modulus `Q` by an element of the group ring of `U(1)(𝔸)` that is integral away
from `Q`, then so is `ϑ' ↦ ‖F ϑ'‖ ^ 2`. Its element is the product of that of `F` and the image of
it under the conjugate-linear map with `[u] ↦ [u⁻¹]`. -/
lemma TameChar.IsIntegralMeasure.norm_sq {F : D.TameChar → ℂ} (hF : ϑ.IsIntegralMeasure F) :
    ϑ.IsIntegralMeasure fun ϑ' : D.TameChar ↦ (‖F ϑ'‖ : ℂ) ^ 2 := by
  obtain ⟨α, _, u, c, h_int, eq_sum⟩ := hF
  -- `‖F ϑ'‖² = F ϑ' * conj (F ϑ')` is a double sum, and `conj (ϑ'.toAutChar u) = ϑ'.toAutChar u⁻¹`
  -- the conjugate of `c y` is integral at `j` since `c y` is integral at `j ∘ conj`
  refine ⟨α × α, inferInstance, fun (x, y) ↦ u x * (u y)⁻¹, fun (x, y) ↦ c x * star (c y),
    fun (x, y) ↦ mul_mem (h_int x) fun l _ hl j ↦ h_int y l hl (j.comp (starRingEnd ℂ)),
    fun ϑ' hQ ↦ ?_⟩
  calc (‖F ϑ'‖ : ℂ) ^ 2 = F ϑ' * starRingEnd ℂ (F ϑ') := (mul_conj' _).symm
    _ = ∑ x : α, ∑ y : α, c x * ϑ'.toAutChar.1 (u x) *
          starRingEnd ℂ (c y * ϑ'.toAutChar.1 (u y)) := by
      rw [eq_sum ϑ' hQ, map_sum, univ.sum_mul_sum]
    _ = _ := by
      rw [sum_prod_type]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      simp only [map_mul, map_inv, Circle.coe_mul, coe_inv_eq_conj, RCLike.star_def]
      ring

namespace CriticalPair

/-- For a critical pair `p = (ν, z)`, a bound `D.t ≤ exp l` on the number `D.t`, which bounds `z`,
is also the bound `z ≤ exp l`. -/
instance {l : ℝ} [D.HasLogUpper D.t l] : D.HasLogUpper p.z l := D.hasLogUpper_of_le p.z_mem.2

/-! ### The lift as a sum of kernel values, and its integrality -/

/-- The point datum of the pair `p` at the modulus `Q` of `ϑ`, a Schwartz function on the finite
adelic points of `Hom(E, E^n)`. It is the vacuum off the chosen places (the places of the two level
primes of `D`) and the places of `Q`; at these places it is the indicator `identityBlockIndicator`,
taken modulo `levelModulus 1` (the product of all of them), of the columns that reduce to one fixed
basis vector at the chosen places and have the entry `1` in that position at the places of `Q`. The
factor `P.vacuumScale D.towerExp ^ card n` makes the vacuum integral; here `lValueData H ϑ` is the
lift data of `p` twisted by `ϑ`. -/
def pointDatum : ((stdSpace D.E Unit).hom (stdSpace D.E n)).finitePart :=
  (lValueData H ϑ).pointDatum (P.vacuumScale D.towerExp)

/-- The kernel of the pair `p` twisted by `ϑ`: for finite points `g` of `U(1)` and `h` of `U(2 z)`,
the vector of derivatives at zero (jet) of the theta function of `pointDatum H ϑ` at `(g, h)`, in
the weight `κ` of the lift, with one coordinate for each index in the basis `WeylIndexFamily` of
that weight. The variables are scaled by `star D.piMBar * P.jetScale D.towerExp`: the period scale
of the Taylor series at the exponent `D.towerExp` that picks the field `D.E` in its tower, times the
conjugate of `D.piMBar`, an integer of `P.F` of norm the product of the two level primes. -/
abbrev pointKernel :
    Gf D.E Unit → Gf D.E n → WeylIndexFamily (fun _ ↦ n) (lValueData H ϑ).descentPair.columnCount →
      ℂ :=
  (lValueData H ϑ).pointKernel (P.vacuumScale D.towerExp) D.periodProfile

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
let `ϑ` be a tame character, and let `g`, `h` be finite adelic points of `U(1)` and `U(n)` over
`D.E`. For `X = lValueData H ϑ`, the lift data of `ν ϑ`, the form `X.kernelForm g` on `U(n)` is the
theta kernel at `g` of the block datum `X.descentPair.blockDatum`, with unscaled derivatives. Its
value at `h`, times the normalising factor, is the sum of the values of the scaled theta kernel
`pointKernel H ϑ` at `(g * twistResidueLift A, h)`. -/
lemma smul_kernelForm_apply (H : p.HasLiftRank n) (ϑ : D.TameChar) (g : Gf D.E Unit)
    (h : Gf D.E n) :
    (P.vacuumScale D.towerExp ^ card n * ∏ τ : D.Φ, D.periodProfile τ ^ (p.negWeight τ - p.z)) •
        (lValueData H ϑ).kernelForm g h =
      ∑ A : TwistGL (D.levelPlaces ϑ) Unit,
        pointKernel H ϑ (g * (D.levelPlaces ϑ).twistResidueLift A) h :=
  (lValueData H ϑ).smul_kernelForm_apply (P.vacuumScale D.towerExp) D.periodProfile g h

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ` be a tame character. The form `trivialLift H ϑ` is the normalised theta lift of `ν ϑ`
from `U(1)` to `U(n)`. -/
lemma trivialLift_apply (H : p.HasLiftRank n) (ϑ : D.TameChar) (h : Gf D.E n) :
    trivialLift H ϑ h =
      ∑ c : StdClasses (n := Unit) D.chosenLevel × TwistGL (D.levelPlaces ϑ) Unit,
        pointKernel H ϑ (c.1.out * (D.levelPlaces ϑ).twistResidueLift c.2) h := by
  have classAut_eq (g : Gf D.E Unit) : classAut (stdSpace D.E Unit).Γf D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (by simpa using D.nat_le_of_hasLogBound) g
  exact (lValueData H ϑ).scaledLift_apply (P.vacuumScale D.towerExp) D.periodProfile classAut_eq h

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
let `ϑ` be a tame character, `l` a prime that does not divide the norm of the modulus of `ϑ`, `j` an
embedding of `ℂ` into `ℂ_[l]`, and `g`, `h` finite adelic points of `U(1)` and `U(n)`. Then
`p.denomBound` times the value at `(g, h)` of `pointKernel H ϑ` has gauge at most `1` at `h` with
respect to `j`. -/
lemma weylGauge_denomBound_smul_pointKernel_le_one (h_div : P.HasStandardDataIntegrality D.src)
    (H : p.HasLiftRank n) (ϑ : D.TameChar) {l : ℕ}
    [Fact l.Prime] {j : PadicPlace l} (g : Gf D.E Unit) (h : Gf D.E n) (hl : l.Coprime ϑ.normQ) :
    weylGauge (ι := j) (lValueData H ϑ).descentPair.columnCount 0 h
      ((p.denomBound : ℂ) • pointKernel H ϑ g h) ≤ 1 := by
  let _ : PadicPlace l := j
  let X : LValueData D.E n := lValueData H ϑ
  let datumDenom : ℕ := (D.M ^ 1) ^ (2 * Core.numInfPlaces (P.E D.towerExp) * card (n × Unit))
  have h_std : (datumDenom : ℂ) • (pointDatum H ϑ).1 ∈
      Parameters.standardData _ (D.M ^ 1 : ℕ) :=
    smul_vacuumDatum_mem_standardData normQ_mul_M_pow_mem_modulus
      (by grind [DescentPair.identityBlockIndicator, one_mem, zero_mem]) hl
  have h_den : datumDenom * (D.M ^ 1 * P.markedDiscrClearer) ^ boxes X.descentPair.columnCount (card n) ∣
      p.denomBound := by
    have h_datum : datumDenom = D.M ^ (2 * D.f * (2 * p.z)) := by
      simp [datumDenom, H.1, Data.f, Core.numInfPlaces]
    have h_boxes : boxes X.descentPair.columnCount (card n) = p.rowLengthSum := by
      simp [X, boxes, DescentPair.columnCount, mixedWeight, (lValueData H ϑ).one_lt_card,
        Pi.single_apply]
    have h_base : D.M * P.markedDiscrClearer ∣
        D.M * P.d * (P.q₁ D.towerExp * (NumberField.discr kBase).natAbs) := by
      calc D.M * P.markedDiscrClearer
          ∣ D.M * (P.d * (NumberField.discr kBase).natAbs) :=
            mul_dvd_mul_left D.M P.markedDiscrClearer_dvd_d_mul_natAbs_discr
        _ = D.M * P.d * (NumberField.discr kBase).natAbs := by ring
        _ ∣ D.M * P.d * (P.q₁ D.towerExp * (NumberField.discr kBase).natAbs) :=
            mul_dvd_mul_left _ (dvd_mul_left _ _)
    rw [h_datum, h_boxes, pow_one, denomBound]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd h_base _)
  have h_raises : (p.denomBound : ℂ) • pointDatum H ϑ ∈
      (thetaKernel X.isLiftWeight D.periodProfile X.charW_hasWeight
        X.charV_hasWeight ⊤).raises 1 1 1 :=
    smul_mem_raises_of_dvd h_div _ h_std D.norm_iota_phi_star_piMBar_le_one h_den
  have h_pk : pointKernel H ϑ g h =
      (thetaKernel X.isLiftWeight D.periodProfile X.charW_hasWeight
        X.charV_hasWeight ⊤).jetMap
        ((thetaKernel X.isLiftWeight D.periodProfile X.charW_hasWeight
          X.charV_hasWeight ⊤).ω (g, h) (pointDatum H ϑ)) 1 := by
    change schurJet X.descentPair.columnCount
        (MvPowerSeries.rescale (fun x : NumberField.InfinitePlace D.E × n × Unit ↦ D.periodProfile x.1)
          (Space.jetSeries ((stdSpace D.E Unit).hom (stdSpace D.E n)) 1
            (X.descentPair.pairThetaKernel.ω ((1, g), 1, h) (pointDatum H ϑ)))) *ᵥ 1 =
      schurJet X.descentPair.columnCount
        (Space.jetSeriesPi ((stdSpace D.E Unit).hom (stdSpace D.E n)) D.periodProfile
          (X.descentPair.pairThetaKernel.ω ((1, g), 1, h) (pointDatum H ϑ))) *ᵥ 1
    congr 2
    rw [Space.jetSeries_eq_jetSeriesPi, ← Space.jetSeriesPi_mul_eq_rescale]
    simp only [mul_one]
  rw [h_pk]
  simpa +contextual [weylGauge, weylRep, schur_eq_one] using! h_raises g h 1

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
let `ϑ` be a tame character, `l` a prime that does not divide the norm of the modulus of `ϑ`, and
`j` an embedding of `ℂ` into `ℂ_[l]`. Then the theta lift `trivialLift H ϑ` of `ν ϑ` to `U(n)`,
times the natural number `p.denomBound`, is a form integral at `j`. -/
lemma denomBound_smul_trivialLift_mem_integralForms (h_div : P.HasStandardDataIntegrality D.src)
    (H : p.HasLiftRank n) (ϑ : D.TameChar) {l : ℕ}
    [Fact l.Prime] (j : PadicPlace l) (hl : l.Coprime ϑ.normQ) :
    (p.denomBound : ℂ) • trivialLift H ϑ ∈ LevelForm.integralForms j := by
  have classAut_eq (g : Gf D.E Unit) : classAut (stdSpace D.E Unit).Γf D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (by simpa using D.nat_le_of_hasLogBound) g
  exact (lValueData H ϑ).smul_scaledLift_mem_integralForms j (P.vacuumScale D.towerExp)
    D.periodProfile (d := p.denomBound) classAut_eq
    fun g h ↦ weylGauge_denomBound_smul_pointKernel_le_one h_div H ϑ g h hl

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ` be a tame character whose modulus has norm `N = ϑ.normQ`. The number
`integralAlgebraicPart H ϑ = D.chosenGroupOrder * p.denomBound ^ 2 * ‖φ‖ ^ 2 / N ^ (2 z - 1)`, where
`φ = trivialLift H ϑ` is the normalised theta lift of `ν ϑ` to `U(n)`, is integral at every prime
that does not divide `N`. -/
lemma integralAlgebraicPart_mem_integralAway (h_div : P.HasStandardDataIntegrality D.src)
    (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    integralAlgebraicPart H ϑ ∈ Seesaw.integralAway ϑ.normQ := by
  have classAut_eq (g : Gf D.E Unit) : classAut (stdSpace D.E Unit).Γf D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (by simpa using D.nat_le_of_hasLogBound) g
  exact (lValueData H ϑ).norm_sq_scaledLift_mem_integralAway (P.vacuumScale D.towerExp)
    D.periodProfile (A := D.chosenGroupOrder) (d := p.denomBound) (N := ϑ.normQ) classAut_eq
    (D.card_classAut_dvd_chosenGroupOrder (H.1.trans_le D.nat_le_of_hasLogBound)
      levelOf_le_stdLevel)
    fun l _ j hl g h ↦ weylGauge_denomBound_smul_pointKernel_le_one h_div H ϑ g h hl

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `φ = trivialLift H TameChar.one` be the normalised theta lift of `ν` to `U(n)`, with no
twist. The number `integralAlgebraicPart H TameChar.one`, the squared norm `‖φ‖ ^ 2` times the
natural number `D.chosenGroupOrder * p.denomBound ^ 2`, is integral at every prime `l`: its image
under every field isomorphism `ι : ℂ ≃+* PadicAlgCl l` has norm at most one. -/
lemma norm_integralAlgebraicPart_one_le_one (h_div : P.HasStandardDataIntegrality D.src)
    (H : p.HasLiftRank n) {l : ℕ} [Fact l.Prime]
    (ι : ℂ ≃+* PadicAlgCl l) :
    ‖ι (integralAlgebraicPart H TameChar.one)‖ ≤ 1 := by
  -- The modulus of the trivial character is empty, so every prime `l` is allowed.
  have h_coprime : l.Coprime (TameChar.one : D.TameChar).normQ := by
    simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
  calc ‖ι (integralAlgebraicPart H TameChar.one)‖
      = ‖complexToCp ι (integralAlgebraicPart H TameChar.one)‖ :=
        (PadicComplex.norm_extends l _).symm
    _ ≤ 1 := integralAlgebraicPart_mem_integralAway h_div H TameChar.one l h_coprime (complexToCp ι)

/-! ### One group ring element for all twists -/

/-- The index set of the sum in `trivialLift_apply`: pairs of a class of `U(1)` at the principal
level at the chosen places and a family of units of the residue fields at the modulus of `ϑ`. -/
abbrev TrivialLiftIndex : Type :=
  StdClasses (n := Unit) D.chosenLevel × TwistGL (D.levelPlaces ϑ) Unit

/-- The finite point of `U(1)` attached to an index: the representative of the class times
`twistResidueLift` of the family of units, a lift of the inverse family. -/
abbrev liftPoint (a : TrivialLiftIndex ϑ) : Gf D.E Unit :=
  a.1.out * (D.levelPlaces ϑ).twistResidueLift a.2

/-- Let `p = (ν, z)` be a pair with `z ≥ 2`, let `n` have `2 z` elements, and let `ϑ`, `ϑ'` be tame
characters with the same modulus. The value of the lift of `ν ϑ'` at a finite point `h` of `U(n)` is
the sum over `a` of `ϑ'(det (1, g))⁻¹` times the value at `(g, h)` of the theta kernel of `p`
twisted by `ϑ.pow 0`, the trivial character regarded as tame of modulus `ϑ.Q`. Here `a` is a class
of `U(1)` at the principal level at the chosen places with a family of units of the residue fields
at the modulus, `g = liftPoint ϑ a` is the finite point of `U(1)` attached to `a`, and `(1, g)` is
the adelic point with component `1` at the infinite places and finite part `g`. -/
lemma trivialLift_apply_eq_sum_smul (H : p.HasLiftRank n) (ϑ : D.TameChar) {ϑ' : D.TameChar}
    (hQ : ϑ'.Q = ϑ.Q) (h : Gf D.E n) :
    trivialLift H ϑ' h = ∑ a : TrivialLiftIndex ϑ,
      (ϑ'.toAutChar.1 (G.det (s := 1) (1, liftPoint ϑ a)) : ℂ)⁻¹ •
        pointKernel H (ϑ.pow 0) (liftPoint ϑ a) h := by
  obtain ⟨χ, Q, ψ, hasWeight, ψ_eq_one, star_notMem, coprime⟩ := ϑ'
  obtain rfl : Q = ϑ.Q := hQ
  -- the character is a scalar factor of the Weil action (`pairWeil_apply`); the point datum and
  -- the points `liftPoint` depend on the modulus only
  have h_res_smul (c : ℂ) (F : MvPowerSeries (NumberField.InfinitePlace D.E × n × Unit) ℂ) :
      MvPowerSeries.rescale (fun x : NumberField.InfinitePlace D.E × n × Unit ↦ D.periodProfile x.1)
          (c • F) =
        c • MvPowerSeries.rescale
          (fun x : NumberField.InfinitePlace D.E × n × Unit ↦ D.periodProfile x.1) F := by
    ext α
    simp [MvPowerSeries.coeff_rescale]
    ring
  simp [trivialLift_apply, TameChar.pow, pointKernel, LValueData.pointKernel,
    pairWeil_apply, rankTwist, h_res_smul, smul_smul, smul_mulVec]
  ac_rfl

/-- The class sum over `U(2 z)`, at the level of the lift, of the Gram pairing of the values at
`liftPoint ϑ b` and `liftPoint ϑ a` of the kernel of the trivial character of modulus `ϑ.Q`. A
single term of the lift need not have this level; the sum is taken at fixed representatives of the
classes. -/
def kernelPairing (a b : TrivialLiftIndex ϑ) : ℂ :=
  classSum stdRatPoints (lValueData H ϑ).descentPair.levelGroup fun k : Gf D.E n ↦
    gramForm (pointKernel H (ϑ.pow 0) (liftPoint ϑ b) k) (pointKernel H (ϑ.pow 0) (liftPoint ϑ a) k)

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ`, `ϑ'` be tame characters with the same modulus. The squared norm of the theta lift
`trivialLift H ϑ'` of `ν ϑ'` to `U(n)` (the class sum, at the level of the lift, of the Gram
pairings of its values with themselves) is the sum of the numbers
`ϑ'(det (g b / g a)) * kernelPairing H ϑ a b`, where `g a` is the adelic point of `U(1)` with
component `1` at the infinite places and finite part `liftPoint ϑ a`. Here `a`, `b` run over
`TrivialLiftIndex ϑ`, and `kernelPairing H ϑ a b` is the same class sum for the kernels of `p`
twisted by the trivial character of that modulus, taken at `g b` and `g a`. -/
lemma norm_sq_trivialLift_eq_sum (H : p.HasLiftRank n) (ϑ : D.TameChar) {ϑ' : D.TameChar}
    (hQ : ϑ'.Q = ϑ.Q) :
    (‖trivialLift H ϑ'‖ : ℂ) ^ 2 =
      ∑ a : TrivialLiftIndex ϑ, ∑ b : TrivialLiftIndex ϑ,
        ϑ'.toAutChar.1 (G.det (s := 1) ((1, liftPoint ϑ b) / (1, liftPoint ϑ a))) *
          kernelPairing H ϑ a b := by
  -- the level depends on the modulus only
  have levelGroup_eq : (lValueData H ϑ').descentPair.levelGroup =
      (lValueData H ϑ).descentPair.levelGroup := by
    obtain ⟨⟩ := ϑ'
    cases hQ
    rfl
  let c (a : TrivialLiftIndex ϑ) : Circle := ϑ'.toAutChar.1 (G.det (s := 1) (1, liftPoint ϑ a))
  calc (‖trivialLift H ϑ'‖ : ℂ) ^ 2
      = classSum stdRatPoints (lValueData H ϑ).descentPair.levelGroup fun k : Gf D.E n ↦
          gramForm (trivialLift H ϑ' k) (trivialLift H ϑ' k) := by
        simp [← coe_algebraMap, ← inner_self_eq_norm_sq_to_K, inner, levelGroup_eq,
          LevelForm.innerAt_eq_stdClassSum]
    -- expand both arguments of the sesquilinear form; `conj (c b)⁻¹ = c b`
    _ = ∑ a : TrivialLiftIndex ϑ, ∑ b : TrivialLiftIndex ϑ,
          (c a : ℂ)⁻¹ * (c b * kernelPairing H ϑ a b) := by
        simp [c, trivialLift_apply_eq_sum_smul H ϑ hQ, mul_sum, classSum_sum, ← coe_inv_eq_conj,
          ← mul_classSum, kernelPairing]
    _ = _ := by simp_rw [c, map_div, Circle.coe_div, div_eq_inv_mul, mul_assoc]

/-- The number `kernelPairing H ϑ a b` is the class sum over the unitary group `U(n)` of the pairing
of the kernel values at `liftPoint ϑ b` and `liftPoint ϑ a`. Times
`D.chosenGroupOrder * p.denomBound ^ 2` it is integral at every prime `l` that does not divide the
norm of the modulus: its image under an embedding `j` of `ℂ` into `ℂ_[l]` has norm at most `1`. -/
lemma mul_kernelPairing_mem_embValRing (h_div : P.HasStandardDataIntegrality D.src)
    (H : p.HasLiftRank n) (ϑ : D.TameChar)
    (a b : TrivialLiftIndex ϑ) {l : ℕ} [Fact l.Prime] (hl : l.Coprime ϑ.normQ) (j : PadicPlace l) :
    (D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) * kernelPairing H ϑ a b ∈ embValRing (ι := j) :=
  (lValueData H (ϑ.pow 0)).mul_kernelPairing_mem_embValRing (P.vacuumScale D.towerExp)
    D.periodProfile j
    (D.card_classAut_dvd_chosenGroupOrder (H.1.trans_le D.nat_le_of_hasLogBound)
      levelOf_le_stdLevel)
    (fun g k ↦ weylGauge_denomBound_smul_pointKernel_le_one h_div H (ϑ.pow 0) g k hl)
    (fun g k ↦ weylGauge_denomBound_smul_pointKernel_le_one h_div H (ϑ.pow 0) g k hl) a b

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ` be a tame character of modulus `Q`. -/
lemma isIntegralMeasure_integralAlgebraicPart (h_div : P.HasStandardDataIntegrality D.src)
    (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    ϑ.IsIntegralMeasure (integralAlgebraicPart H) := by
  have classAut_eq (g : Gf D.E Unit) : classAut (stdSpace D.E Unit).Γf D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (by simpa using D.nat_le_of_hasLogBound) g
  obtain ⟨α, _, u, c, h_int, h_eval⟩ :=
    (lValueData H (ϑ.pow 0)).exists_integralMeasure_norm_sq_scaledLift (P.vacuumScale D.towerExp)
      D.periodProfile (A := D.chosenGroupOrder) (d := p.denomBound) (N := ϑ.normQ) classAut_eq
      (D.card_classAut_dvd_chosenGroupOrder (H.1.trans_le D.nat_le_of_hasLogBound)
        levelOf_le_stdLevel)
      fun l _ j hl g h ↦ weylGauge_denomBound_smul_pointKernel_le_one h_div H (ϑ.pow 0) g h hl
  refine ⟨α, inferInstance, u, c, h_int, fun ϑ' hQ ↦ ?_⟩
  have hψ : ∀ w ∉ (lValueData H (ϑ.pow 0)).places, ϑ'.tamePart w = 1 := fun w hw ↦
    ϑ'.tamePart_eq_one w fun hwQ ↦ hw (by simp [levelPlaces, TameChar.pow, ← hQ, hwQ])
  have h_eq_data : (lValueData H (ϑ.pow 0)).twistBy ϑ'.toAutChar ϑ'.tamePart ϑ'.hasWeight hψ =
      lValueData H ϑ' := by
    obtain ⟨χ, Q, ψ, hw, hψ1, hst, hcop⟩ := ϑ'
    obtain rfl : Q = ϑ.Q := hQ
    simp [LValueData.twistBy, TameChar.pow, pow_zero, mul_one, levelPlaces]
  have h_val := h_eval ϑ'.toAutChar ϑ'.tamePart ϑ'.hasWeight hψ
  rw [h_eq_data] at h_val
  simpa only [CriticalPair.integralAlgebraicPart, algPart, CriticalPair.trivialLift,
    show ϑ'.normQ = ϑ.normQ by rw [TameChar.normQ, hQ]] using h_val

end CriticalPair

end New.Data

end
