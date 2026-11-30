import New.Congruences.GaloisRepresentations.SelmerHypotheses
import New.Derivatives.Sharpness.BoundAttained
import New.OneLift.ComparisonOperator.ThreeExchanges
import New.OneLift.FalseLifts.PeriodsOfFalseLifts
import New.OneLift.HeckeValues.AlgebraicPartSize
import New.OneLift.HeckeValues.CentralAction

/-!
# Heights of ratios of twisted to untwisted Hecke values via rank-one theta lifts

This file builds a test form (`New.DescentPair.IsTestForm`: integral above `ℓ` and orthogonal to the
false lifts) from class sums on four blocks of indices. Its pairing with the lift of a main pair has
small valuation at `ℓ`. With the bound for the denominators of the projections to the line of the
lift, this bounds the valuation of the squared norm of the twisted lift from above. Here
`New.HeightLe c y` says that the family `y ι`, one number for each `ι : ℂ ≃ ℚ̄_ℓ`, has height at
most `c`; the file bounds the heights of inverse ratios of twisted to untwisted Hecke values, with
twists along a family `θ` with `New.Data.IsRegularFamily`.

## Main definitions and results

* `New.Data.exists_isTestForm_le_norm_inner_trivialLift`: at every prime `l` coprime to `ϑ.normQ` of
  a twist `ϑ`, some test form has a pairing of small valuation with the lift
  `New.Data.CriticalPair.trivialLift` of a main pair.
* `New.Data.heightLe_inv_ratio`: the inverse ratios of a main pair have height at most
  `6 denominatorBudget - directionAmount`.
* `New.Data.exists_heckeValueProd_eq_mul_prod_ratio`: the quotient of the Hecke values
  `New.Data.heckeValueProd j` at a twist and at `1` as a product of ratios of L-values.
* `New.Data.heightLe_inv_heckeValueProd_div`: a bound for the height of the inverse of this
  quotient.

Notions from other files:
* `New.Data.CriticalPair`: An integer 1 ≤ z ≤ t and a character ν of U(1)(𝔸) of weight −c,
  z ≤ c(v) ≤ 4b, with tame part supported on the chosen places.
* `New.Data.CriticalPair.integralAlgebraicPart`: The product of
  `n_L = chosenGroupOrder * denomBound ^ 2` and the algebraic part `‖φ‖² / N(Q) ^ (2 z - 1)`
  (`New.Data.CriticalPair.algPart`); the first factor of `n_L` clears the orders of automorphism
  groups, the second the denominators of `φ`.
* `New.Data.CriticalPair.ratio`: The ratio |L(z, (νϑ^s)⁻¹)| / |L(z, ν⁻¹)| for a sign s (by default
  1), without the Euler factors at the level.

The data `D` over the parameters `P` supply the CM field `D.E`, with `f` infinite places and
`D.towerExp` its index in the tower over the intrinsic CM host `P.F = kBase(√-δ)`, the natural numbers `m`, `k`, `r`, `t`, `M`
and `a`, and the reals `b`, `x`, `x₁` of the bounds. Here `M ^ f` is the norm of the product of the
chosen places, `x` the length of the prime sum, `denominatorBudget = f a log³ b / (m k)` and
`directionAmount` the sum over the infinite places `σ` of `jetSize (κ σ) - primeSum (κ σ) σ`, where
`κ = D.weight`, `jetSize` is the size of a derivative and `primeSum` measures its guaranteed
divisibility.

`P.vacuumScale D.towerExp` scales the vacuum of rank one to integral values, `P.jetScale D.towerExp`
scales Taylor series of theta functions, `modKernel` is the theta kernel given by a function on
matrices modulo an ideal and a polynomial, and `p.rowLengthSum` is `∑ τ, (p.negWeight τ - p.z)`.

## Relation to the literature

Norms of lifts of Hecke characters as L-values, their divisibility via congruences, and divisibility
at inert primes are known from the literature. Related work: Prasanna, Integrality of a ratio of
Petersson norms, 2006; Coates–Liang–Sujatha, Tate–Shafarevich group for elliptic curves with CM II,
2010 (after Katz, 1977); Y.-S. Lee, Hida family of theta lift from U(1) to definite U(2), 2024.
-/

noncomputable section

namespace New.Data

open Matrix Fintype Real Finset IsUltrametricDist Rows LValueData Submodule CriticalPair Exchange
  AutChar

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P}

/-- Let `u` be a norm-one adele, rational or with integral finite part congruent to `1` at the
places of `S`, or a product of such. Let `Γ` contain the rational points of `U(1)`, and let `K`
contain the principal level at places `w i ∈ S`. Then the finite part of `u`, as a `1 × 1` matrix,
lies in `Γ ⊔ K`. -/
lemma _root_.New.rationalU1_sup_integralU1_le_comap {E κ : Type} [Field E] [CMType E]
    {w : κ → FinPlace E} {S : Finset (FinPlace E)} (hS : ∀ i : κ, w i ∈ S)
    {Γ K : Subgroup (Gf E Unit)} (hΓ : stdRatPoints ≤ Γ) (hK : levelOf w ⊥ ≤ K)
    {fin : unitary (𝔸 E) →* Gf E Unit}
    (h_entry : ∀ (u : unitary (𝔸 E)) (i j : Unit), (fin u).val i j = (u : 𝔸 E).2) :
    rationalU1 ⊔ integralU1 S ≤ (Γ ⊔ K).comap fin := by
  refine sup_le ?_ ?_
  · rintro u ⟨γ, hγ⟩
    refine Γ.mem_sup_left (hΓ (mem_stdRatPoints_iff.2 fun i j ↦ ⟨γ, ?_⟩))
    exact (congrArg Prod.snd hγ).trans (h_entry u i j).symm
  · rintro u ⟨h_int, h_one⟩
    have h_mem : fin u ∈ stdLevel E Unit := mem_stdLevel.2 fun i j ↦ by rwa [h_entry]
    refine Γ.mem_sup_right (hK (mem_levelOf.2 ⟨h_mem, ?_⟩))
    have h_red (i : κ) : reduceAt (w i) ⟨(fin u).val () (), mem_stdLevel.1 h_mem () ()⟩ = 1 := by
      simpa only [h_entry] using h_one (w i) (hS i)
    ext i
    simpa using! h_red i

open QuotientGroup DoubleCoset IsMulCommutative in
/-- Orthogonality of characters on the classes of `U(1)(𝔸_f) = Gf E Unit`. Let `Γ` contain the
rational points, let `K` contain the principal level at the places `w i ∈ S`, let `K` be compact
open and `Γ \ U(1)(𝔸_f) / K` finite (`HasFiniteType`), and let all stabilisers be trivial, so that
`classSum Γ K` is the sum over chosen representatives of the classes. Let `l` be a prime and
`ι : ℂ → ℂ_l` an embedding. Then for every function `s` there are a translation `z` and a character
`χ` of weight zero, with tame part trivial off `S`, such that the class sum of
`g ↦ χ(det(g z)) · s(g z)`, divided by the class sum of `1`, has norm under `ι` at least that of
`s 1`. -/
theorem _root_.New.exists_norm_le_norm_twisted_classSum {l : ℕ} [Fact l.Prime] {E κ : Type}
    [Field E] [CMType E] (w : κ → FinPlace E)
    (S : Finset (FinPlace E)) (hS : ∀ i : κ, w i ∈ S) (ι : ℂ →+* ℂ_[l]) (s : Gf E Unit → ℂ)
    {Γ K : Subgroup (Gf E Unit)} (hΓ : stdRatPoints ≤ Γ) (hK : levelOf w ⊥ ≤ K) [HasFiniteType Γ K]
    (h_aut : ∀ g : Gf E Unit, classAut Γ K g = ⊥) :
    ∃ z : Gf E Unit, ∃ χ : tameChars S,
      ‖ι (s 1)‖ ≤ ‖ι
          (classSum Γ K (fun g : Gf E Unit ↦ χ.val.1.val (detFin 1 (g * z)) * s (g * z)) /
            classSum Γ K 1)‖ := by
  classical
  -- The group is commutative, so the double cosets are the cosets of `Γ ⊔ K`.
  have h_setoid : setoid Γ K = leftRel (Γ ⊔ K) := by
    ext x
    simp only [rel_iff, eq_comm, leftRel_apply, Γ.mem_sup, mul_left_comm x, eq_inv_mul_iff_mul_eq,
      mul_assoc]
  have : Finite (_root_.Quotient (leftRel (Γ ⊔ K))) := by
    rw [← h_setoid]
    exact HasFiniteType.finite_classes
  have : Fintype (Gf E Unit ⧸ Γ ⊔ K) := ofFinite (_root_.Quotient _)
  have h_sum (f : Gf E Unit → ℂ) : classSum Γ K f = ∑ o : Gf E Unit ⧸ Γ ⊔ K, f o.out :=
    calc classSum Γ K f = ∑ᶠ c : _root_.Quotient (setoid Γ K), f c.out := by
          simp only [classSum, h_aut, Subgroup.card_bot, Nat.cast_one, inv_one, one_smul]
          rfl
      _ = ∑ᶠ c : _root_.Quotient (leftRel (Γ ⊔ K)), f c.out := by rw [h_setoid]
      _ = ∑ o : Gf E Unit ⧸ Γ ⊔ K, f o.out := finsum_eq_sum_of_fintype _
  -- The finite part `fin` of a norm-one adele maps the rational points and the units of tame
  -- level `S` into `Γ ⊔ K`, so every character of the classes comes from a tame character.
  let fin : unitary (𝔸 E) →* Gf E Unit :=
    (scalarFin Unit).comp (Unitary.map ⟨MonoidHom.snd _ _, by simp⟩).toMonoidHom
  have h_entry (u : unitary (𝔸 E)) (i j : Unit) : (fin u).val i j = (u : 𝔸 E).2 := rfl
  have h_le : rationalU1 ⊔ integralU1 S ≤ (Γ ⊔ K).comap fin :=
    rationalU1_sup_integralU1_le_comap hS hΓ hK h_entry
  have h_det (g : Gf E Unit) : fin (detFin 1 g) = g := by
    ext
    simp [G.det, U.det, Gf.atPlace, h_entry]
    rfl
  have h_lift (ψ : AddChar (Additive (Gf E Unit ⧸ Γ ⊔ K)) ℂ) :
      ∃ χ : tameChars S, ∀ g : Gf E Unit, χ.val.1.val (detFin 1 g) = ψ (.ofMul ⟦g⟧) := by
    obtain ⟨χ, hχ⟩ : ∃ χ : tameChars S, ∀ u : unitary (𝔸 E), χ.val.1.val u = ψ (.ofMul ⟦fin u⟧) :=
      AutChar.exists_mem_tameChars (ψ.toMonoidHom.comp (QuotientGroup.map _ _ fin h_le))
    exact ⟨χ, fun g ↦ by rw [hχ, h_det]⟩
  choose χ hχ using h_lift
  -- Translate so that the representative of the trivial class becomes 1. By orthogonality the
  -- normalised class sums add up to `s 1`, and an ultrametric norm of a sum is at most one term's.
  let z : Gf E Unit := (1 : Gf E Unit ⧸ Γ ⊔ K).out⁻¹
  let term (ψ : AddChar (Additive (Gf E Unit ⧸ Γ ⊔ K)) ℂ) : ℂ :=
    classSum Γ K (fun g ↦ (χ ψ).val.1.val (detFin 1 (g * z)) * s (g * z)) / classSum Γ K 1
  have h_orth : ∑ ψ, term ψ = s 1 := by
    simp only [term, hχ, h_sum, ← sum_div]
    rw [sum_comm]
    simp [z, ← sum_mul, AddChar.sum_apply_eq_ite]
  obtain ⟨ψ, -, hψ⟩ : ∃ ψ ∈ univ, ‖∑ ψ', ι (term ψ')‖ ≤ ‖ι (term ψ)‖ :=
    exists_norm_finsetSum_le_of_nonempty univ_nonempty fun ψ ↦ ι (term ψ)
  rw [← map_sum, h_orth] at hψ
  exact ⟨z, χ ψ, hψ⟩

/-- Multiplicative pigeonhole. Let `V^{|G|} = ∏_χ a(χ)b(χ)` over a finite group `G`, and let `ι` be
a ring homomorphism into a normed field. Then every `ψ` has a factorisation `ψ = φχ` with
`‖ι V‖ ≤ ‖ι(a(φ)b(χ))‖`. -/
theorem exists_mul_eq_norm_map_le_norm_map_mul {G F : Type*} [Group G] [Fintype G] [NormedField F]
    (ι : ℂ →+* F) {a b : G → ℂ} {V : ℂ} (hV : V ^ Fintype.card G = ∏ χ : G, a χ * b χ) (ψ : G) :
    ∃ φ χ : G, φ * χ = ψ ∧ ‖ι V‖ ≤ ‖ι (a φ * b χ)‖ := by
  -- Take `χ` with `‖ι (a (ψ / χ) * b χ)‖` largest; `χ ↦ ψ / χ` permutes `G`, so the product of
  -- these sizes is `‖ι V‖ ^ card G`.
  obtain ⟨χ, -, h_max⟩ :=
    exists_max_image univ (fun χ ↦ ‖ι (a (ψ / χ) * b χ)‖) univ_nonempty
  refine ⟨ψ / χ, χ, div_mul_cancel ..,
    le_of_pow_le_pow_left₀ (n := card G) card_ne_zero (norm_nonneg _) ?_⟩
  calc ‖ι V‖ ^ card G = ∏ χ, ‖ι (a (ψ / χ) * b χ)‖ := by
        simp [← norm_pow, ← map_pow, hV, ← (Equiv.divLeft ψ).prod_comp a, prod_mul_distrib]
    _ ≤ ∏ _, ‖ι (a (ψ / χ) * b χ)‖ := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) h_max
    _ = ‖ι (a (ψ / χ) * b χ)‖ ^ card G := prod_const _

/-- The point form with vector `v`, supported on one class next to the point `h`, is integral at
`j : ℂ → ℂ_l`, for a prime `l`, if `v` has gauge at most one at `h`. The gauge `weylGauge` is the
largest `l`-adic norm of a coordinate of `h⁻¹ v`, in the representation of weight `O.columnCount`
twisted by the determinant powers `O.detExp`, with coordinates indexed by
`WeylIndex n O.columnCount`. -/
theorem pointForm_mem_integralForms {l : ℕ} [Fact l.Prime] {E r n : Type} [Field E] [CMType E]
    [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] (j : PadicPlace l) {O : DescentPair E r n}
    {h : Gf E n} {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (.inl i)))}
    {hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective} {e : r ↪ n}
    {v : WeylIndex n O.columnCount → ℂ} (hv : weylGauge (p := l) O.columnCount O.detExp h v ≤ 1) :
    pointForm h hY e v ∈ LevelPlaces.LevelForm.integralForms j := by
  -- The form is supported on the class of `h * k` with `k` integral, which keeps the gauge.
  let k : stdLevel E n := pointLift hY e
  change deltaForm stdEmbFin _ O.levelChar (h * k) v ∈ _
  intro g
  refine (weylGauge_deltaForm_le LevelPlaces.isOfFinOrder_level_char).trans ?_
  rwa [weylGauge_mul_of_mem_integralAbove h (stdLevel_le_localLevel k.2)]

/-- The theta kernel `modKernel` of the datum given by a function `Ψ` modulo `𝔪` and a polynomial
`Q`, with the characters `a` and `b` that twist the action, is multiplied at `(g, h)` by
`ψ (det g)` when `b`, the character of the first group, is divided by `ψ`. -/
lemma modKernel_div_apply {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {s : r → ℤˣ} {s' : n → ℤˣ} (S : Space E r s)
    (T : Space E n s') (a b ψ : AutChar E) (𝔪 : Modulus E) (Ψ : Matrix n r 𝔪.ResidueRing → ℂ)
    (Q : MvPolynomial (NumberField.InfinitePlace E × n × r) ℂ) (g : G E s) (h : G E s') :
    modKernel S T a (b / ψ) 𝔪 Ψ Q g h = ψ.val g.det * modKernel S T a b 𝔪 Ψ Q g h := by
  simp [modKernel, pairTheta, pairWeil, division_def]
  ring

end New.Data

/-!
## Arbitrary-CM seesaw test forms on four blocks (`r₀`, `4`, `4`, `2 z - (r₀ + 8)`)

Generalises the four-block seesaw test-form construction (`trivialLiftClassSum`, `testColumn`,
`inner_pointForm_kernelForm`, `isTestForm_flatLiftClassSum_pointForm`,
`exists_isTestForm_inner_kernelForm_eq`) to any CM field `E` with `[CMType E] [WeilData E]` and
any first-block copy count `r₀ : ℕ` (covering `r₀ = 12`, `9`, `6` for O6 / R7 / R9).
-/

namespace New.LValueData

open Matrix Fintype Real Finset IsUltrametricDist Rows Submodule Exchange AutChar

/-- The index set of the lift, split into blocks of sizes `r₀`, `4`, `4`, and `2 z - (r₀ + 8)`.
For `r₀ = 12` this is `New.Data.RankOneIndex z`. -/
abbrev BlockIndex (r₀ z : ℕ) : Type := (Fin r₀ ⊕ Fin 4 ⊕ Fin 4) ⊕ Fin (2 * z - (r₀ + 8))

/-- The chosen row of the second of the four blocks of `BlockIndex r₀ z`, carrying the twist. -/
def blockTwistRow (r₀ z : ℕ) : Unit ↪ BlockIndex r₀ z :=
  arbitraryIndexEmbedding.trans (.trans .inl (.trans .inr .inl))

variable {E : Type} [Field E] [CMType E] [WeilData E]

section CMClassSum

variable {n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] (Y : LValueData E r)
  {X : LValueData E n}

omit [WeilData E] in
/-- The product of the norms of the twist places of `Y`. -/
def twistNorm : ℕ := ∏ i : Y.TwistIndex, (Y.twistPlace i).q

/-- The integral algebraic part of flat lift data `Y` with vacuum scale `a` and clearing integers
`A, d`: `(A * d ^ 2) * (‖a ^ card r • Y.trivialLift‖ ^ 2 / Y.twistNorm ^ (card r - 1))`. -/
def flatIntegralPart (a : ℂ) (A d : ℕ) : ℂ :=
  (A * d ^ 2 : ℕ) * ((‖a ^ card r • Y.trivialLift‖ : ℂ) ^ 2 / (Y.twistNorm : ℂ) ^ (card r - 1))

/-- For flat lift data `Y` on `r` and `F : Gf E r → X.descentPair.FormV`, `A` times the class sum
over `h` at the level of `Y` of `d / N(Q) ^ (card r - 1) * ⟨1, d • (a ^ card r • Y.trivialLift) h⟩ • F h`. -/
def flatLiftClassSum (a : ℂ) (A d : ℕ) (F : Gf E r → X.descentPair.FormV) : X.descentPair.FormV :=
  A • stdClassSum Y.descentPair.levelGroup fun h ↦
    ((d : ℂ) / (Y.twistNorm : ℂ) ^ (card r - 1) *
      gramForm 1 ((d : ℂ) • (a ^ card r • Y.trivialLift) h)) • F h

/-- The class sum `flatLiftClassSum` keeps every `embValRing`-submodule of forms at an `l`-adic
place, `l` prime to `Y.twistNorm`, whenever `d • (a ^ card r • Y.trivialLift)` is integral there. -/
theorem flatLiftClassSum_mem {l : ℕ} [Fact l.Prime] [inst : PadicPlace l] (hflat : Y.rowLength = 0)
    (hl : l.Coprime Y.twistNorm) {a : ℂ} {A d : ℕ}
    (hA : ∀ k : Gf E r, Nat.card (classAut stdRatPoints Y.descentPair.levelGroup k) ∣ A)
    (h_int : (d : ℂ) • (a ^ card r • Y.trivialLift) ∈ LevelPlaces.LevelForm.integralForms inst)
    {F : Gf E r → X.descentPair.FormV} {N : Submodule embValRing X.descentPair.FormV}
    (hF : ∀ g : Gf E r, F g ∈ N) : Y.flatLiftClassSum a A d F ∈ N := by
  have h_unit := hl.norm_natCast_eq_one ℂ_[l]
  have h_quot : ((d : ℂ) / (Y.twistNorm : ℂ) ^ (card r - 1)) ∈ embValRing := by
    generalize Y.twistNorm = Nm at h_unit
    simp [← NNReal.coe_le_coe, norm_natCast_le_one, h_unit]
  have h_gram (g : Gf E r) :
      gramForm 1 ((d : ℂ) • (a ^ card r • Y.trivialLift) g) ∈ embValRing :=
    gramForm_mem_embValRing _ (by simp [weylGauge, weylRep, schur_eq_one, hflat]) (h_int g)
  exact smul_classSum_mem N hA fun g ↦ N.smul_mem ⟨_, mul_mem h_quot (h_gram g)⟩ (hF g)

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Evaluating a conjugate-linear form `L` on `Y.flatLiftClassSum a A d F` when
`L (F h) = B * (C * Y.kernelForm g h i)` multiplies by `Y.flatIntegralPart a A d`. -/
theorem smul_apply_flatLiftClassSum {a : ℂ} {A d : ℕ}
    {F : Gf E r → X.descentPair.FormV} (g : Gf E Unit) {B C : ℂ}
    {L : X.descentPair.FormV →L⋆[ℂ] ℂ}
    (h_pair : ∀ (h : Gf E r) (i : WeylIndex r Y.descentPair.columnCount),
      L (F h) = B * (C * Y.kernelForm g h i)) :
    ((stdClassSum Y.chosenLevel 1 * a ^ card r) • L) (Y.flatLiftClassSum a A d F) =
      B * Y.flatIntegralPart a A d * C := by
  have h_const (k : Gf E Unit) :
      inner ℂ (Y.kernelForm (k * g)) Y.trivialLift = inner ℂ (Y.kernelForm g) Y.trivialLift := by
    rw [mul_comm' k g, ← normalizedCentralOp_kernelForm, ← inner_normalizedCentralOp,
      normalizedCentralOp_trivialLift]
  have h_norm : (‖Y.trivialLift‖ : ℂ) ^ 2 = stdClassSum Y.chosenLevel fun _ ↦
      starRingEnd ℂ (inner ℂ (Y.kernelForm g) Y.trivialLift) := by
    simpa [map_classSum, normalizedDescent_eq_inner_kernelForm, h_const] using
      congrArg (starRingEnd ℂ) (Y.inner_trivialLift g Y.trivialLift)
  simp [inner, LevelPlaces.LevelForm.innerAt_eq_stdClassSum, flatLiftClassSum, flatIntegralPart,
    norm_smul, mul_pow, h_norm, ← Complex.mul_conj', apply_eq_evalForm, map_classSum,
    ↓classSum_mul, mul_classSum, division_def, gramForm_apply, mul_sum, sum_mul,
    dot_mulVec_eq_sum_sum, -norm_pow]
  congr! 6 with h j _ i _
  rw [h_pair h i, apply_eq_evalForm]
  ring!

end CMClassSum

/-- The level places with the chosen places of `S` and twist places `t`. -/
def _root_.New.LevelPlaces.withTwist {E : Type} [Field E] [NumberField E]
    [NumberField.IsCMField E] (S : LevelPlaces E) (T : Type) [Fintype T]
    (t : T → FinPlace E) (h : IsConjApart (S.chosenPlace ⊕ᵥ t)) : LevelPlaces E where
  ChosenIndex := S.ChosenIndex
  TwistIndex := T
  fintypeChosen := S.fintypeChosen
  chosenPlace := S.chosenPlace
  twistPlace := t
  apart := h

/-- `S₀` has the chosen places of `S` and no twist places. -/
def _root_.New.LevelPlaces.IsUntwistOf {E : Type} [Field E] [NumberField E]
    [NumberField.IsCMField E] (S₀ S : LevelPlaces E) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (t : T → FinPlace E) (h : IsConjApart (S.chosenPlace ⊕ᵥ t)),
    IsEmpty T ∧ S₀ = S.withTwist T t h

/-- Canonical flat lift data (`rowLength = 0`) on `S` with character `χ` of weight `0` on `U(r)`. -/
def flat {r : Type} [Fintype r] (S : LevelPlaces E) (hr : 1 < card r) (χ : AutChar E)
    (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ) (hχ : χ.HasWeight 0 ψ)
    (hψ : ∀ w ∉ S.places, ψ w = 1) : LValueData E r where
  toLevelPlaces := S
  rowLength := 0
  u1Char := χ / WeilData.upsilonU1 ^ (card r / 2)
  tamePart := ψ
  hasWeight := by
    simpa [div_eq_mul_inv] using (hχ.mul (WeilData.hasWeight_upsilonU1_pow (card r / 2)).inv).of_weight_eq
      (funext fun _ ↦ by simp)
  one_lt_card := hr
  unramified := hψ

/-- Flat lift data on `S` are canonically `flat S` of their character on `U(r)`. -/
lemma exists_eq_flat {r : Type} [Fintype r] (Y : LValueData E r)
    {S : LevelPlaces E} (hS : Y.toLevelPlaces = S) (hY : Y.rowLength = 0) :
    ∃ (hr : 1 < card r) (χ : AutChar E) (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ)
      (hχ : χ.HasWeight 0 ψ) (hψ : ∀ w ∉ S.places, ψ w = 1), Y = flat S hr χ ψ hχ hψ := by
  subst hS
  obtain ⟨S, l, u, t, hw, h1, hu⟩ := Y
  obtain rfl : l = 0 := hY
  exact ⟨h1, _, t,
    (LValueData.charV_hasWeight ⟨S, 0, u, t, hw, h1, hu⟩).of_weight_eq (funext fun τ ↦ by simp),
    hu, by simp [flat, DescentPair.charV, rankTwist]⟩

/-- Every coordinate of the kernel of flat lift data on `Fin m` at `(g, h)` is `modKernelStdSpace`
with polynomial `1` and `residueBlockDatum`, modulo any multiple `𝔪` of `levelModulus 2`. -/
lemma kernelForm_eq_modKernelStdSpace_of_flat {m : ℕ} (Y : LValueData E (Fin m))
    (hY : Y.rowLength = 0) {𝔪 : Modulus E} (h_le : 𝔪.ideal ≤ (Y.levelModulus 2).ideal)
    (g : Gf E Unit) (h : Gf E (Fin m)) (i : WeylIndex (Fin m) Y.descentPair.columnCount) :
    Y.kernelForm g h i =
      modKernelStdSpace (stdSpace E Unit) 1 Y.descentPair.charV 𝔪
        (fun T : Matrix (Fin m) Unit 𝔪.ResidueRing ↦
          Y.descentPair.residueBlockDatum fun w : Y.ChosenIndex ⊕ Y.TwistIndex ↦
            (T.map (Ideal.Quotient.factor h_le)).map (levelResidueAt w)) 1 (1, g) h := by
  rw [kernelForm_of_rowLength_eq_zero _ _ _ hY, ← modKernel_factor h_le]

omit [WeilData E] in
/-- Lift data on level places without twist places have `twistNorm = 1`. -/
lemma twistNorm_eq_one_of_isUntwistOf {r : Type} [Fintype r] {Y : LValueData E r}
    {S₀ S : LevelPlaces E} (hS₀ : S₀.IsUntwistOf S) (hY : Y.toLevelPlaces = S₀) :
    Y.twistNorm = 1 := by
  obtain ⟨T, _, t, hT, h_empty, rfl⟩ := hS₀
  obtain ⟨S', l, u, t', hw, h1, hu⟩ := Y
  subst hY
  exact Finset.prod_of_isEmpty (ι := T) _

section CMSeesaw

variable {r₀ z : ℕ} (X : LValueData E (BlockIndex r₀ z))

open LevelPlaces in
/-- For lift data `X` on `BlockIndex r₀ z` and a chosen place `i`, the column over the residue
field at `i` made of the residue of `x₀` on the first block (`Fin r₀`) and of a standard basis
vector on each of the other three blocks. -/
def testColumn (hne : Nonempty (Fin (2 * z - (r₀ + 8))))
    (x₀ : Matrix (Fin r₀) Unit (X.levelModulus 1 false).ResidueRing) (i : X.ChosenIndex) :
    Matrix (BlockIndex r₀ z) Unit (ResField (X.descentPair.placeAt (.inl i))) :=
  fromRows
    (fromRows (x₀.map (modulusResidue _ (places_levelModulus_false.ge ⟨_, rfl⟩)))
      (fromRows (inclMatrix _ arbitraryIndexEmbedding) (inclMatrix _ arbitraryIndexEmbedding)))
    (inclMatrix _ (arbitraryIndexEmbedding (h := hne)))

omit [WeilData E] in
/-- `X.testColumn` is injective as a linear map, since its last block is a standard basis vector. -/
lemma testColumn_injective (hne : Nonempty (Fin (2 * z - (r₀ + 8))))
    (x₀ : Matrix (Fin r₀) Unit (X.levelModulus 1 false).ResidueRing) (i : X.ChosenIndex) :
    (X.testColumn hne x₀ i).mulVec.Injective := by
  intro v v' h_eq
  simp only [testColumn, fromRows_mulVec] at h_eq
  exact inclMatrix_mulVecLin_injective _ _ (funext fun k ↦ congrFun h_eq (.inr k))

variable {X} {X₂ X₃ : LValueData E (Fin 4)} {X₁ : LValueData E (Fin (2 * z - (r₀ + 8)))}
  {S₀ : LevelPlaces E}

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- Seesaw factorisation at one point on an arbitrary CM field `E` with `[WeilData E]` and
arbitrary first-block copy count `r₀`. -/
theorem inner_pointForm_kernelForm (hS₀ : S₀.IsUntwistOf X.toLevelPlaces)
    (hX₂ : X₂.toLevelPlaces = X.toLevelPlaces) (hX₃ : X₃.toLevelPlaces = S₀)
    (hX₁ : X₁.toLevelPlaces = S₀) (h₂ : X₂.rowLength = 0) (h₃ : X₃.rowLength = 0)
    (h₁ : X₁.rowLength = 0)
    (h_tame : ∀ i : X.TwistIndex, X₂.tamePart (X.twistPlace i) = X.tamePart (X.twistPlace i))
    {α : NumberField.InfinitePlace E × Fin r₀ × Unit →₀ ℕ} {χ : AutChar E}
    (x₀ : Matrix (Fin r₀) Unit (X.levelModulus 1 false).ResidueRing)
    {c : WeylIndex (BlockIndex r₀ z) X.descentPair.columnCount → ℤ} {a : ℂ}
    (h_pol : X.descentPair.fockPoly (star ((↑) ∘ c)) =
      a • renameRowsCols (Function.Embedding.trans .inl .inl : Fin r₀ ↪ BlockIndex r₀ z) id
        (monomial α 1))
    (h_char : χ * (X₂.descentPair.charV * X₃.descentPair.charV) * X₁.descentPair.charV =
      X.descentPair.charV)
    (g : Gf E Unit) (k₁ : Gf E (Fin (2 * z - (r₀ + 8)))) (k₂ k₃ : Gf E (Fin 4))
    (i₁ : WeylIndex (Fin (2 * z - (r₀ + 8))) X₁.descentPair.columnCount)
    (i₂ : WeylIndex (Fin 4) X₂.descentPair.columnCount)
    (i₃ : WeylIndex (Fin 4) X₃.descentPair.columnCount) :
    innerSLFlip ℂ (X.kernelForm g)
        (pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (k₂, k₃)), k₁))
          (X.testColumn_injective (card_pos_iff.1 X₁.one_lt_card.le) x₀) (blockTwistRow r₀ z)
          ((↑) ∘ c)) =
      a * (modKernel (stdSpace E Unit) (stdSpace E (Fin r₀)) 1 χ (X.levelModulus 1 false)
          (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1) *
        X₂.kernelForm g k₂ i₂ * X₃.kernelForm g k₃ i₃ * X₁.kernelForm g k₁ i₁) := by
  classical
  obtain ⟨T, _, t, hT, h_no_twist, rfl⟩ := hS₀
  obtain ⟨hr₂, χ₂, ψ₂, hχ₂, hψ₂, rfl⟩ := X₂.exists_eq_flat hX₂ h₂
  obtain ⟨hr₃, χ₃, ψ₃, hχ₃, hψ₃, rfl⟩ := X₃.exists_eq_flat hX₃ h₃
  obtain ⟨hr₁, χ₁, ψ₁, hχ₁, hψ₁, rfl⟩ := X₁.exists_eq_flat hX₁ h₁
  have h_tame' : ∀ i : X.TwistIndex, ψ₂ (X.twistPlace i) = X.tamePart (X.twistPlace i) := h_tame
  let 𝔪 : Modulus E := X.levelModulus 2
  have h_first : 𝔪.ideal ≤ (X.levelModulus 1 false).ideal := by
    simp [𝔪, New.LevelPlaces.levelModulus, sq, Ideal.mul_le_left.trans]
  have h_untwisted : 𝔪.ideal ≤ ((X.toLevelPlaces.withTwist T t hT).levelModulus 2).ideal := by
    simp +instances [𝔪, New.LevelPlaces.levelModulus, LevelPlaces.withTwist, ↓prod_of_isEmpty,
      Ideal.mul_le_left.trans]
  set X₂ : LValueData E (Fin 4) := flat X.toLevelPlaces hr₂ χ₂ ψ₂ hχ₂ hψ₂
  set X₃ : LValueData E (Fin 4) := flat (X.toLevelPlaces.withTwist T t hT) hr₃ χ₃ ψ₃ hχ₃ hψ₃
  set X₁ : LValueData E (Fin (2 * z - (r₀ + 8))) :=
    flat (X.toLevelPlaces.withTwist T t hT) hr₁ χ₁ ψ₁ hχ₁ hψ₁
  let Ψ₀ (T : Matrix (Fin r₀) Unit 𝔪.ResidueRing) : ℂ :=
    Pi.single (M := fun _ ↦ ℂ) x₀ 1 (T.map (Ideal.Quotient.factor h_first))
  let Ψ₂ (T : Matrix (Fin 4) Unit 𝔪.ResidueRing) : ℂ :=
    X₂.descentPair.residueBlockDatum fun w ↦
      (T.map (Ideal.Quotient.factor (le_refl 𝔪.ideal))).map (levelResidueAt w)
  let Ψ₃ (T : Matrix (Fin 4) Unit 𝔪.ResidueRing) : ℂ :=
    X₃.descentPair.residueBlockDatum fun w ↦
      (T.map (Ideal.Quotient.factor h_untwisted)).map (levelResidueAt w)
  let Ψ₁ (T : Matrix (Fin (2 * z - (r₀ + 8))) Unit 𝔪.ResidueRing) : ℂ :=
    X₁.descentPair.residueBlockDatum fun w ↦
      (T.map (Ideal.Quotient.factor h_untwisted)).map (levelResidueAt w)
  have h_datum (T : Matrix (BlockIndex r₀ z) Unit 𝔪.ResidueRing) :
      pointFormDatum (O := X.descentPair) (X.testColumn (card_pos_iff.1 hr₁.le) x₀)
          (blockTwistRow r₀ z) (fun i ↦ T.map (levelResidueAt i)) =
        Ψ₀ (T.submatrix (.inl ∘ .inl) id) *
          (Ψ₂ (T.submatrix ((.inl ∘ .inr) ∘ .inl) id) *
            Ψ₃ (T.submatrix ((.inl ∘ .inr) ∘ .inr) id)) *
          Ψ₁ (T.submatrix .inr id) := by
    obtain ⟨T, rfl⟩ := mk_surjective.comp_left.comp_left T
    simp [Modulus.matrix_eq_iff_map_modulusResidue_eq X.isConjApart_chosenPlace.injective
      X.ideal_levelModulus_one_false, ← ext_iff, DescentPair.residueBlockDatum, pointFormDatum,
      X₂, X₃, X₁, flat, LevelPlaces.withTwist, 𝔪, Ψ₀, Ψ₁, Ψ₂, Ψ₃, Pi.single_apply, testColumn,
      blockTwistRow, h_tame', forall_and, ← ite_and]
    congr! 1
    · tauto
    · simp only [Finset.prod_of_isEmpty, mul_one]
      rfl
  rw [innerSLFlip_apply_apply, ← inner_conj_symm, ← X.normalizedDescent_eq_inner_kernelForm 1]
  erw [normalizedDescent_pointForm, h_pol, ← modKernelBilin_apply]
  rw [mul_assoc (modKernel ..), ← h_char, ← modKernel_factor h_first,
    kernelForm_eq_modKernelStdSpace_of_flat X₂ rfl (𝔪 := 𝔪) le_rfl,
    kernelForm_eq_modKernelStdSpace_of_flat X₃ rfl h_untwisted,
    kernelForm_eq_modKernelStdSpace_of_flat X₁ rfl h_untwisted]
  simp_rw [← modKernelStdSpace_block (.refl _)]
  rw [Complex.conj_conj, map_smul, smul_eq_mul, modKernelBilin_apply]
  congr! 3
  · simp [DescentPair.charW]
  · exact h_datum _
  · simp only [map_one, mul_one, rename_rename]
    rfl

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- Test-form criterion for `flatLiftClassSum` of point forms on an arbitrary CM field `E` with
`[WeilData E]` and arbitrary first-block copy count `r₀` (`2 * r₀ + 21 < 2 * z`). -/
theorem isTestForm_flatLiftClassSum_pointForm {l : ℕ} [Fact l.Prime]
    (hS₀ : S₀.IsUntwistOf X.toLevelPlaces) (hX₁ : X₁.toLevelPlaces = S₀) (h₁ : X₁.rowLength = 0)
    (hz : 2 * r₀ + 21 < 2 * z)
    (h_chosen : ∀ i : X.ChosenIndex, X.tamePart (X.chosenPlace i) ≠ 1)
    (h_twist : ∀ i : X.TwistIndex, X.tamePart (X.twistPlace i) ≠ 1) {a : ℂ} {A d : ℕ}
    (hA : ∀ k : Gf E (Fin (2 * z - (r₀ + 8))),
      Nat.card (classAut stdRatPoints X₁.descentPair.levelGroup k) ∣ A)
    (h_int₁ : ∀ v : PadicPlace l,
      (d : ℂ) • (a ^ card (Fin (2 * z - (r₀ + 8))) • X₁.trivialLift) ∈ LevelForm.integralForms v)
    (x₀ : Matrix (Fin r₀) Unit (X.levelModulus 1 false).ResidueRing)
    {c : WeylIndex (BlockIndex r₀ z) X.descentPair.columnCount → ℤ}
    (h_fix : ∀ {R : Type} [Field R] [CharZero R]
        {g : NumberField.InfinitePlace E → GL (BlockIndex r₀ z) R},
      (∀ (τ : NumberField.InfinitePlace E) (a : Fin r₀) (b : BlockIndex r₀ z),
        (g τ).val b (.inl (.inl a)) = if b = .inl (.inl a) then 1 else 0) →
      weylRep X.descentPair.columnCount X.descentPair.detExp g *ᵥ ((↑) ∘ c) = (↑) ∘ c)
    (k₂ k₃ : Gf E (Fin 4)) :
    X.descentPair.IsTestForm l
      (X₁.flatLiftClassSum a A d fun k₁ : Gf E (Fin (2 * z - (r₀ + 8))) ↦
        pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (k₂, k₃)), k₁))
          (X.testColumn_injective (card_pos_iff.1 X₁.one_lt_card.le) x₀) (blockTwistRow r₀ z)
          ((↑) ∘ c)) := by
  classical
  obtain ⟨T, _, t, hT, h_no_twist, rfl⟩ := hS₀
  obtain ⟨hr₁, χ₁, ψ₁, hχ₁, hψ₁, rfl⟩ := X₁.exists_eq_flat hX₁ h₁
  set X₁ : LValueData E (Fin (2 * z - (r₀ + 8))) :=
    flat (X.toLevelPlaces.withTwist T t hT) hr₁ χ₁ ψ₁ hχ₁ hψ₁
  have h_no_twist' : IsEmpty X₁.descentPair.TwistIndex := h_no_twist
  have hu : l.Coprime X₁.twistNorm := by
    have h_one : X₁.twistNorm = 1 := Finset.prod_of_isEmpty (ι := T) _
    simp [h_one]
  have h_inj (i : X.ChosenIndex) : (X.testColumn (card_pos_iff.1 hr₁.le) x₀ i).mulVec.Injective :=
    X.testColumn_injective _ x₀ i
  let e : Unit ↪ BlockIndex r₀ z := blockTwistRow r₀ z
  let F (k₁ : Gf E (Fin (2 * z - (r₀ + 8)))) : X.descentPair.FormV :=
    pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (k₂, k₃)), k₁)) h_inj e ((↑) ∘ c)
  change X.descentPair.IsTestForm l (X₁.flatLiftClassSum a A d F)
  have h_int (v : PadicPlace l) (k₁ : Gf E (Fin (2 * z - (r₀ + 8)))) :
      F k₁ ∈ LevelForm.integralForms v := by
    refine Data.pointForm_mem_integralForms v ?_
    have h_cast : v.ιₚ ∘ Int.cast ∘ c = Int.cast ∘ c := funext fun i ↦ map_intCast v.ιₚ (c i)
    erw [weylGauge, h_cast, h_fix]
    · simp [pi_norm_le_iff_of_nonneg, norm_intCast_le_one]
    · simp [← map_inv, U.sum, Matrix.one_apply]
  refine ⟨fun v ↦ X₁.flatLiftClassSum_mem (inst := v) h₁ hu hA (h_int₁ v) (h_int v),
    fun w hw hS y hy ↦ inner_eq_zero_symm.1 ?_⟩
  obtain ⟨⟨⟨y₀, h_good⟩, h_hecke⟩, h_theta⟩ := hy
  have h_period (g : Gf E Unit) :
      stdClassSum X₁.descentPair.levelGroup (fun x ↦
        starRingEnd ℂ (gramForm 1 (evalForm x (X₁.kernelForm g))) *
          innerSLFlip ℂ y (F x)) = 0 := by
    refine stdClassSum_period_eq_zero X.fitsParams_descentPair h_twist (fun i v hv ↦ ?_)
        h_theta h_hecke (by simpa using by omega) (.refl _) h_inj
      (.toSpanSingleton _ _ ((↑) ∘ c) ∘ₛₗ (gramForm (κ := X₁.descentPair.columnCount)).flip 1)
      (fun g g' ζ hg ↦ ?_) (b := X₁.descentPair.charV) (𝔪 := X₁.levelModulus 2) ?_ (e' := e)
      (Ψ := fun T ↦ X₁.descentPair.residueBlockDatum fun i ↦ T.map (Rows.levelResidueAt i))
        (g := (1, g))
      (h₁ := U.blockSumOne (1, U.blockSumOne (k₂, k₃))) (one_mem _) (fun x ↦ ?_) rfl fun k hk ↦ ?_
    · exact hyperplaneSum_apply_eq_zero_of_rank_one h_chosen ⟨y₀, h_good⟩ i v hv
    · suffices h_triv : gramForm ζ 1 = gramForm (conjWeylRep X₁.descentPair.columnCount 0 g' ζ) 1 by
        simp [conjWeylRep, h_fix, hg, Matrix.one_apply, h_triv]
      simp [conjWeylRep, weylRep, schur_eq_one, h₁]
    · rw [places_levelModulus]
      rintro _ ⟨i | i, rfl⟩
      · exact ⟨.inl i, rfl⟩
      · exact (h_no_twist.false i).elim
    · simp [h₁, kernelForm_of_rowLength_eq_zero, kernelVector, nablaBasis_eq_one, gramForm_apply,
        ← apply_eq_evalForm, dot_mulVec_eq_sum_sum, ← mul_sum, ← sum_mul, DescentPair.charW]
      have h_block (a : Gf E (Fin r₀ ⊕ Fin 4 ⊕ Fin 4)) :
          U.blockSumOne (a, x) = U.block (.refl _) (a, x) := rfl
      unfold F
      rw [h_block]
      ring
    · have h_col (i : X₁.descentPair.ChosenIndex) :
          (stdLevel.reduceFamily X₁.descentPair.placeAt k (.inl i)).1 * inclMatrix _
            X₁.descentPair.incl =
            inclMatrix _ X₁.descentPair.incl :=
        mem_stabilizer_col_iff.1 ((mem_levelOf.1 hk).2 (.inl i) ⟨⟩)
      refine ⟨?_, by simpa using (map_block_eq_blockGL (reduceAt w) _ 1 k).1, fun i ↦ ?_⟩
      · simp [DescentPair.residueBlockDatum, ↓Matrix.map_mul, ↓reductionGL_map_modulusResidue,
          inv_mul_eq_iff_eq_mul_of_invertible, univ_eq_empty, -Sum.elim_inl]
        intro T
        congr! 3
        exact h_col _
      · simp
        erw [(map_block_eq_blockGL _ _ 1 k).2, fromBlocks_mul_fromRows]
        simpa +instances [testColumn, fromRows_ext_iff] using! h_col i
  simp [flatLiftClassSum, apply_eq_evalForm, LValueData.trivialLift, map_classSum, mul_assoc,
    ← mul_classSum, classSum_comm (K' := levelOf _ ⊥), ← innerSLFlip_apply_apply]
  simp only [h_period]
  simp [classSum]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- **Four-block seesaw test-form factorisation on an arbitrary CM field `E` with `[WeilData E]`
and arbitrary first-block copy count `r₀` (`2 * r₀ + 21 < 2 * z`, covering `r₀ = 12, 9, 6`).** -/
theorem exists_isTestForm_inner_kernelForm_eq {l : ℕ} [Fact l.Prime] [inst : PadicPlace l]
    (hS₀ : S₀.IsUntwistOf X.toLevelPlaces) (hX₂ : X₂.toLevelPlaces = X.toLevelPlaces)
    (hX₃ : X₃.toLevelPlaces = S₀) (hX₁ : X₁.toLevelPlaces = S₀)
    (h₂ : X₂.rowLength = 0) (h₃ : X₃.rowLength = 0) (h₁ : X₁.rowLength = 0)
    (h_tame : ∀ i : X.TwistIndex, X₂.tamePart (X.twistPlace i) = X.tamePart (X.twistPlace i))
    (hz : 2 * r₀ + 21 < 2 * z)
    (h_chosen : ∀ i : X.ChosenIndex, X.tamePart (X.chosenPlace i) ≠ 1)
    (h_twist : ∀ i : X.TwistIndex, X.tamePart (X.twistPlace i) ≠ 1) {a : ℂ} {A d₂ d₃ d₁ : ℕ}
    (hl : l.Coprime X₂.twistNorm)
    (hA₂ : ∀ k : Gf E (Fin 4), Nat.card (classAut stdRatPoints X₂.descentPair.levelGroup k) ∣ A)
    (hA₃ : ∀ k : Gf E (Fin 4), Nat.card (classAut stdRatPoints X₃.descentPair.levelGroup k) ∣ A)
    (hA₁ : ∀ k : Gf E (Fin (2 * z - (r₀ + 8))),
      Nat.card (classAut stdRatPoints X₁.descentPair.levelGroup k) ∣ A)
    (h_int₂ : ∀ v : PadicPlace l,
      (d₂ : ℂ) • (a ^ card (Fin 4) • X₂.trivialLift) ∈ LevelForm.integralForms v)
    (h_int₃ : ∀ v : PadicPlace l,
      (d₃ : ℂ) • (a ^ card (Fin 4) • X₃.trivialLift) ∈ LevelForm.integralForms v)
    (h_int₁ : ∀ v : PadicPlace l,
      (d₁ : ℂ) • (a ^ card (Fin (2 * z - (r₀ + 8))) • X₁.trivialLift) ∈ LevelForm.integralForms v)
    {α : NumberField.InfinitePlace E × Fin r₀ × Unit →₀ ℕ} {χ : AutChar E}
    (x₀ : Matrix (Fin r₀) Unit (X.levelModulus 1 false).ResidueRing)
    (hα : ∀ τ : NumberField.InfinitePlace E, ∑ i : Fin r₀, α (τ, i, ()) = X.rowLength τ)
    (h_char : χ * (X₂.descentPair.charV * X₃.descentPair.charV) * X₁.descentPair.charV =
      X.descentPair.charV) :
    ∃ Ξ : X.descentPair.FormV,
      (∀ g : Gf E Unit,
        inner ℂ Ξ (X.kernelForm g) *
            (stdClassSum X.chosenLevel 1 ^ 3 * a ^ (2 * z - (r₀ + 8) + 8)) =
          (∏ τ : NumberField.InfinitePlace E, (X.rowLength τ)! : ℕ) /
            α.prod (fun _ (k : ℕ) ↦ (k ! : ℂ)) * X₁.flatIntegralPart a A d₁ *
            X₃.flatIntegralPart a A d₃ * X₂.flatIntegralPart a A d₂ *
            modKernel (stdSpace E Unit) (stdSpace E (Fin r₀)) 1 χ (X.levelModulus 1 false)
              (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1)) ∧
      X.descentPair.IsTestForm l Ξ := by
  classical
  have hu₃ : l.Coprime X₃.twistNorm := by simp [twistNorm_eq_one_of_isUntwistOf hS₀ hX₃]
  obtain ⟨c, h_pol, h_fix⟩ :=
    exists_int_weylRep_invariant_fockPoly_eq_smul_monomial X (.trans .inl .inl) hα
  let F (k₁ : Gf E (Fin (2 * z - (r₀ + 8)))) (k₂ k₃ : Gf E (Fin 4)) : X.descentPair.FormV :=
    pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (k₂, k₃)), k₁))
      (X.testColumn_injective (card_pos_iff.1 X₁.one_lt_card.le) x₀) (blockTwistRow r₀ z) ((↑) ∘ c)
  have h_pair (g : Gf E Unit) (k₁ : Gf E (Fin (2 * z - (r₀ + 8)))) (k₂ k₃ : Gf E (Fin 4))
      (i₁ : WeylIndex (Fin (2 * z - (r₀ + 8))) X₁.descentPair.columnCount)
      (i₂ : WeylIndex (Fin 4) X₂.descentPair.columnCount)
      (i₃ : WeylIndex (Fin 4) X₃.descentPair.columnCount) :
      innerSLFlip ℂ (X.kernelForm g) (F k₁ k₂ k₃) =
        (∏ τ, (X.rowLength τ)! : ℕ) / α.prod (fun _ k ↦ (k ! : ℂ)) *
          (modKernel (stdSpace E Unit) (stdSpace E (Fin r₀)) 1 χ (X.levelModulus 1 false)
              (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1) *
            X₂.kernelForm g k₂ i₂ * X₃.kernelForm g k₃ i₃ * X₁.kernelForm g k₁ i₁) := by
    unfold F
    exact inner_pointForm_kernelForm hS₀ hX₂ hX₃ hX₁ h₂ h₃ h₁ h_tame x₀ h_pol h_char g k₁ k₂ k₃
      i₁ i₂ i₃
  have h_test (k₂ k₃ : Gf E (Fin 4)) :
      X.descentPair.IsTestForm l (X₁.flatLiftClassSum a A d₁ fun k₁ ↦ F k₁ k₂ k₃) :=
    isTestForm_flatLiftClassSum_pointForm hS₀ hX₁ h₁ hz h_chosen h_twist hA₁ h_int₁ x₀ h_fix k₂ k₃
  have h_lev₂ : X₂.chosenLevel = X.chosenLevel :=
    congrArg (fun S : LevelPlaces E ↦ levelOf (n := Unit) S.chosenPlace ⊥) hX₂
  have h_lev₃ : X₃.chosenLevel = X.chosenLevel := by
    obtain ⟨T, _, t, hT, -, rfl⟩ := hS₀
    have h := congrArg (fun S : LevelPlaces E ↦ levelOf (n := Unit) S.chosenPlace ⊥) hX₃
    exact h
  have h_lev₁ : X₁.chosenLevel = X.chosenLevel := by
    obtain ⟨T, _, t, hT, -, rfl⟩ := hS₀
    have h := congrArg (fun S : LevelPlaces E ↦ levelOf (n := Unit) S.chosenPlace ⊥) hX₁
    exact h
  refine ⟨X₂.flatLiftClassSum a A d₂ fun k₂ ↦ X₃.flatLiftClassSum a A d₃ fun k₃ ↦
    X₁.flatLiftClassSum a A d₁ fun k₁ ↦ F k₁ k₂ k₃, fun g ↦ ?_,
    fun v ↦ X₂.flatLiftClassSum_mem (inst := v) h₂ hl hA₂ (h_int₂ v) fun k₂ ↦
      X₃.flatLiftClassSum_mem (inst := v) h₃ hu₃ hA₃ (h_int₃ v) fun k₃ ↦ (h_test k₂ k₃).1 v,
    fun w hw hS ↦ (restrictScalars_mem embValRing ..).1 <|
      X₂.flatLiftClassSum_mem (inst := inst) h₂ hl hA₂ (h_int₂ inst) fun k₂ ↦
        X₃.flatLiftClassSum_mem (inst := inst) h₃ hu₃ hA₃ (h_int₃ inst) fun k₃ ↦
          (h_test k₂ k₃).2 w hw hS⟩
  have h_chain := X₂.smul_apply_flatLiftClassSum g (a := a) (A := A) (d := d₂) fun k₂ i₂ ↦
    X₃.smul_apply_flatLiftClassSum g (a := a) (A := A) (d := d₃) fun k₃ i₃ ↦
    X₁.smul_apply_flatLiftClassSum g (a := a) (A := A) (d := d₁) fun k₁ i₁ ↦
      h_pair g k₁ k₂ k₃ i₁ i₂ i₃
  rw [h_lev₂, h_lev₃, h_lev₁] at h_chain
  refine .trans ?_ h_chain
  simp [-classSum_mul]
  ring!

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- **Arbitrary-CM, arbitrary-`r₀`, profilewise-scale test form with small pairing** (Contract #4 /
R9 / O6): for lift data `X` on `BlockIndex r₀ z` (`2 * r₀ + 21 < 2 * z`, covering `r₀ = 12, 9, 6`),
flat `X₂` on `Fin 4`, families of flat `X₁ χ` and `X₃ χ` over `tameChars S`, their geometric mean
`L`, vacuum scale `a : ℂ`, ANY profilewise jet scalar `J : ℂ` (e.g. `∏ τ, s_τ ^ l_τ`, no
common-scale assumption across profiles), `t ≠ 0`, and a lower-witness bound `B` at `ιₚ` on the
`r₀`-copy `modKernel` coefficient at `(α, x₀)`: there exists a test form `Ξ` for `X` at `l` with
`‖ιₚ (t * L * X₂.flatIntegralPart a A d₂)‖ * B ≤ ‖ιₚ (⟪Ξ, (a ^ card (BlockIndex r₀ z) * J) • X.trivialLift⟫)‖`. -/
theorem exists_isTestForm_le_norm_inner_scaledLift {l : ℕ} [Fact l.Prime] [inst : PadicPlace l]
    {S : Finset (FinPlace E)} [Fintype (tameChars S)]
    (hS : ∀ i : X.ChosenIndex, X.chosenPlace i ∈ S)
    (hS₀ : S₀.IsUntwistOf X.toLevelPlaces) (hX₂ : X₂.toLevelPlaces = X.toLevelPlaces)
    (h₂ : X₂.rowLength = 0)
    (h_tame : ∀ i : X.TwistIndex, X₂.tamePart (X.twistPlace i) = X.tamePart (X.twistPlace i))
    (hz : 2 * r₀ + 21 < 2 * z)
    (h_chosen : ∀ i : X.ChosenIndex, X.tamePart (X.chosenPlace i) ≠ 1)
    (h_twist : ∀ i : X.TwistIndex, X.tamePart (X.twistPlace i) ≠ 1)
    {a J t L : ℂ} {A d₂ d₃ d₁ : ℕ} (ht_ne : t ≠ 0) (hl : l.Coprime X₂.twistNorm)
    (h_free : ∀ g : Gf E Unit, classAut stdRatPoints X.chosenLevel g = ⊥)
    {X₁ : tameChars S → LValueData E (Fin (2 * z - (r₀ + 8)))}
    {X₃ : tameChars S → LValueData E (Fin 4)}
    (hX₁_places : ∀ χ, (X₁ χ).toLevelPlaces = S₀) (hX₃_places : ∀ χ, (X₃ χ).toLevelPlaces = S₀)
    (h₁ : ∀ χ, (X₁ χ).rowLength = 0) (h₃ : ∀ χ, (X₃ χ).rowLength = 0)
    (h_char₁ : ∀ χ, (X₁ χ).descentPair.charV = χ.1.1)
    (h_char₃ : ∀ χ, (X₃ χ).descentPair.charV = χ.1.1)
    (hL_pow : L ^ card (tameChars S) =
      ∏ χ : tameChars S, (X₃ χ).flatIntegralPart a A d₃ * (X₁ χ).flatIntegralPart a A d₁)
    (hA₂ : ∀ k : Gf E (Fin 4), Nat.card (classAut stdRatPoints X₂.descentPair.levelGroup k) ∣ A)
    (hA₃ : ∀ χ (k : Gf E (Fin 4)),
      Nat.card (classAut stdRatPoints (X₃ χ).descentPair.levelGroup k) ∣ A)
    (hA₁ : ∀ χ (k : Gf E (Fin (2 * z - (r₀ + 8)))),
      Nat.card (classAut stdRatPoints (X₁ χ).descentPair.levelGroup k) ∣ A)
    (h_int₂ : ∀ v : PadicPlace l,
      (d₂ : ℂ) • (a ^ card (Fin 4) • X₂.trivialLift) ∈ LevelPlaces.LevelForm.integralForms v)
    (h_int₃ : ∀ χ (v : PadicPlace l),
      (d₃ : ℂ) • (a ^ card (Fin 4) • (X₃ χ).trivialLift) ∈ LevelPlaces.LevelForm.integralForms v)
    (h_int₁ : ∀ χ (v : PadicPlace l),
      (d₁ : ℂ) • (a ^ card (Fin (2 * z - (r₀ + 8))) • (X₁ χ).trivialLift) ∈
        LevelPlaces.LevelForm.integralForms v)
    {α : NumberField.InfinitePlace E × Fin r₀ × Unit →₀ ℕ}
    (x₀ : Matrix (Fin r₀) Unit (X.levelModulus 1 false).ResidueRing)
    (hα : ∀ τ : NumberField.InfinitePlace E, ∑ i : Fin r₀, α (τ, i, ()) = X.rowLength τ)
    {B : ℝ}
    (h_coeff : B ≤ ‖ιₚ (a ^ r₀ / t *
      ((∏ τ : NumberField.InfinitePlace E, ((X.rowLength τ).factorial : ℂ)) /
        α.prod fun _ k ↦ (k.factorial : ℂ)) * J *
      modKernel (stdSpace E Unit) (stdSpace E (Fin r₀)) 1 1 (X.levelModulus 1 false)
        (Pi.single x₀ 1) (.monomial α 1) (1, 1) 1)‖) :
    ∃ Ξ : X.descentPair.FormV,
      X.descentPair.IsTestForm l Ξ ∧
      ‖ιₚ (t * L * X₂.flatIntegralPart a A d₂)‖ * B ≤
        ‖ιₚ (inner ℂ Ξ ((a ^ card (BlockIndex r₀ z) * J) • X.trivialLift))‖ := by
  let N : ℕ := Nat.card (StdClasses (n := Unit) X.chosenLevel)
  let χ₀ : AutChar E := X.descentPair.charV / X₂.descentPair.charV
  let s (g : Gf E Unit) : ℂ :=
    modKernel (stdSpace E Unit) (stdSpace E (Fin r₀)) 1 χ₀ (X.levelModulus 1 false)
      (Pi.single x₀ 1) (.monomial α 1) (1, g) 1
  obtain ⟨z₀, ψ, h_avg⟩ := exists_norm_le_norm_twisted_classSum X.chosenPlace S hS ιₚ s
    le_rfl le_rfl h_free
  obtain ⟨ψ₃, ψ₁, hψ, hL_l⟩ := Data.exists_mul_eq_norm_map_le_norm_map_mul ιₚ hL_pow ψ
  have h_char : (χ₀ / ψ.1.1) * (X₂.descentPair.charV * (X₃ ψ₃).descentPair.charV) *
      (X₁ ψ₁).descentPair.charV = X.descentPair.charV := by
    rw [h_char₃ ψ₃, h_char₁ ψ₁]
    have hψ_eq : ψ₃.1.1 * ψ₁.1.1 = ψ.1.1 := congrArg (fun u : tameChars S ↦ u.1.1) hψ
    calc (χ₀ / ψ.1.1) * (X₂.descentPair.charV * ψ₃.1.1) * ψ₁.1.1
        = X.descentPair.charV * (X₂.descentPair.charV⁻¹ * X₂.descentPair.charV) *
            (ψ.1.1⁻¹ * (ψ₃.1.1 * ψ₁.1.1)) := by simp only [χ₀, div_eq_mul_inv]; ac_rfl
      _ = X.descentPair.charV := by rw [hψ_eq, inv_mul_cancel, inv_mul_cancel, mul_one, mul_one]
  obtain ⟨Ξ, h_pair, h_test⟩ := exists_isTestForm_inner_kernelForm_eq (X := X) (X₂ := X₂)
    (X₃ := X₃ ψ₃) (X₁ := X₁ ψ₁) hS₀ hX₂ (hX₃_places ψ₃) (hX₁_places ψ₁) h₂ (h₃ ψ₃) (h₁ ψ₁)
    h_tame hz h_chosen h_twist hl hA₂ (hA₃ ψ₃) (hA₁ ψ₁) h_int₂ (h_int₃ ψ₃) (h_int₁ ψ₁)
    x₀ hα h_char
  refine ⟨Ξ, h_test, ?_⟩
  have hN : stdClassSum X.chosenLevel 1 = (N : ℂ) := by
    simp [classSum, h_free, N, ↓ finsum_eq_sum_of_fintype]
    rfl
  let T : ℂ := (∏ τ : NumberField.InfinitePlace E, ((X.rowLength τ).factorial : ℂ)) /
    α.prod fun _ k ↦ (k.factorial : ℂ)
  let c : ℂ := a ^ r₀ / t * T * J
  have h_lower : B ≤ ‖ιₚ c‖ * ‖ιₚ (s 1)‖ := by
    have h_s1 : s 1 =
        modKernel (stdSpace E Unit) (stdSpace E (Fin r₀)) 1 1 (X.levelModulus 1 false)
          (Pi.single x₀ 1) (.monomial α 1) (1, 1) 1 := by
      simp [s, modKernel, pairTheta, pairWeil, Prod.mk_one_one]
    rw [← norm_mul, ← map_mul, h_s1]
    exact h_coeff
  set W : ℂ := (X₃ ψ₃).flatIntegralPart a A d₃ * (X₁ ψ₁).flatIntegralPart a A d₁
  set A_avg : ℂ :=
    stdClassSum X.chosenLevel (fun g ↦ ψ.1.1.1 (detFin 1 (g * z₀)) * s (g * z₀)) /
      stdClassSum X.chosenLevel 1
  have h_inner : t * W * X₂.flatIntegralPart a A d₂ * (c * A_avg) =
      N ^ 2 * inner ℂ Ξ ((a ^ card (BlockIndex r₀ z) * J) • X.trivialLift) := by
    let I : ℂ := inner ℂ Ξ X.trivialLift
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    have h_term (g : Gf E Unit) :
        inner ℂ Ξ (X.kernelForm g) * (N ^ 3 * a ^ (2 * z - (r₀ + 8) + 8)) =
          T * W * X₂.flatIntegralPart a A d₂ * (ψ.1.1.1 (detFin 1 g) * s g) := by
      rw [← hN, h_pair, Data.modKernel_div_apply]
      simp only [T, W, s, Nat.cast_prod, Prod.mk_one_one]
      ring
    have h_sum : I * (N ^ 3 * a ^ (2 * z - (r₀ + 8) + 8)) =
        T * W * X₂.flatIntegralPart a A d₂ * (A_avg * N) := by
      have h_adjoint : I = stdClassSum X.chosenLevel fun g ↦
          inner ℂ Ξ (X.kernelForm (g * z₀)) := by
        unfold I
        rw [X.trivialLift_eq_stdClassSum_translate z₀]
        exact map_classSum (innerSL ℂ Ξ) _
      rw [← hN, div_mul_cancel₀ _ (hN.trans_ne hN_ne), hN, h_adjoint, classSum_mul, mul_classSum]
      simp only [h_term]
    have h_lift : inner ℂ Ξ ((a ^ card (BlockIndex r₀ z) * J) • X.trivialLift) =
        a ^ r₀ * a ^ (2 * z - (r₀ + 8) + 8) * J * I := by
      have h_card : card (BlockIndex r₀ z) = r₀ + (2 * z - (r₀ + 8) + 8) := by
        simp only [card_sum, Fintype.card_fin]
        omega
      rw [inner_smul_right, h_card, pow_add]
    rw [h_lift]
    dsimp only [c]
    apply mul_left_cancel₀ hN_ne
    linear_combination -(a ^ r₀ * J) * h_sum +
      N * W * X₂.flatIntegralPart a A d₂ * a ^ r₀ * T * J * A_avg * mul_inv_cancel₀ ht_ne
  calc ‖ιₚ (t * L * X₂.flatIntegralPart a A d₂)‖ * B
      ≤ ‖ιₚ t‖ * ‖ιₚ W‖ * ‖ιₚ (X₂.flatIntegralPart a A d₂)‖ * (‖ιₚ c‖ * ‖ιₚ A_avg‖) := by
        grw [map_mul, map_mul, norm_mul, norm_mul, h_lower, hL_l, h_avg]
    _ = ‖ιₚ (N ^ 2 * inner ℂ Ξ ((a ^ card (BlockIndex r₀ z) * J) • X.trivialLift))‖ := by
        simp only [← h_inner, map_mul, norm_mul]
    _ ≤ ‖ιₚ (inner ℂ Ξ ((a ^ card (BlockIndex r₀ z) * J) • X.trivialLift))‖ := by
        rw [← Nat.cast_pow, map_mul, norm_mul, map_natCast]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one ..)

end CMSeesaw

end New.LValueData

namespace New.Data

open Matrix Fintype Real Finset IsUltrametricDist Rows LValueData Submodule CriticalPair Exchange
  AutChar

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P}

private lemma twistNorm_lValueData {r : Type} [Fintype r] [DecidableEq r] {p : D.CriticalPair}
    (H : p.HasLiftRank r) (ϑ : D.TameChar) :
    (lValueData H ϑ).twistNorm = ϑ.normQ := by
  simp only [LValueData.twistNorm, TameChar.normQ, levelPlaces]
  exact ϑ.Q.prod_coe_sort fun w ↦ w.q

private lemma trivialLift_eq_of_hasEmptyRow {r : Type} [Fintype r] [DecidableEq r]
    {p : D.CriticalPair} (H : p.HasEmptyRow r) (ϑ : D.TameChar) :
    CriticalPair.trivialLift H.hasLiftRank ϑ =
      P.vacuumScale D.towerExp ^ card r • (lValueData H.hasLiftRank ϑ).trivialLift := by
  have h_prod : ∏ τ : D.Φ, D.periodProfile τ ^ (p.negWeight τ - p.z) = 1 :=
    Finset.prod_eq_one fun τ _ ↦ by simp [H.1 τ]
  simp [CriticalPair.trivialLift, h_prod]

private lemma integralAlgebraicPart_eq_flatIntegralPart {r : Type} [Fintype r] [DecidableEq r]
    {p : D.CriticalPair} (H : p.HasEmptyRow r) (ϑ : D.TameChar) :
    p.integralAlgebraicPart H.hasLiftRank ϑ =
      (lValueData H.hasLiftRank ϑ).flatIntegralPart (P.vacuumScale D.towerExp)
        D.chosenGroupOrder p.denomBound := by
  simp [CriticalPair.integralAlgebraicPart, LValueData.flatIntegralPart,
    trivialLift_eq_of_hasEmptyRow H ϑ, twistNorm_lValueData H.hasLiftRank ϑ]

private lemma isUntwistOf_levelPlaces (ϑ : D.TameChar) :
    (D.levelPlaces .one).IsUntwistOf (D.levelPlaces ϑ) :=
  ⟨(D.levelPlaces .one).TwistIndex, inferInstance, (D.levelPlaces .one).twistPlace,
    (D.levelPlaces .one).apart, ⟨nofun⟩, rfl⟩

/-- For an embedding `ι` of `ℂ` in a normed field and `ρ ≠ 0`, the bound
`‖ι (V * ρ)‖ * a ≤ ‖ι y‖` is the bound `‖ι V‖ * a ≤ ‖ι (y / ρ)‖`. -/
lemma norm_map_mul_le_iff_le_div {F : Type*} [NormedField F] (ι : ℂ →+* F) {V y ρ : ℂ} {a : ℝ}
    (hρ : ρ ≠ 0) : ‖ι (V * ρ)‖ * a ≤ ‖ι y‖ ↔ ‖ι V‖ * a ≤ ‖ι (y / ρ)‖ := by
  have h_pos : 0 < ‖ι ρ‖ := norm_pos_iff.2 ((map_ne_zero ι).2 hρ)
  rw [map_mul, map_div₀, norm_mul, norm_div, le_div_iff₀ h_pos, mul_right_comm]

/-- Let `χ` run over the finite group `tameChars` of characters of `U(1)(𝔸)` of weight zero whose
tame part is trivial off the chosen places. Let the critical pairs `q₁ χ` and `q₃ χ` have empty row
(`HasEmptyRow`) on `n` and on `Fin 4`. Some geometric mean `L` over `χ` of the products of their
untwisted values `integralAlgebraicPart` is not zero, and its conjugates are bounded by an
embedding-indexed table `a` over a number field `F ⊆ ℂ` with mean at most `2 * x ^ 34`. -/
lemma exists_root_prod_integralAlgebraicPart {s₀ : D.Φ → ℂ} (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp s₀) {n : Type} [Fintype n] [DecidableEq n]
    [Fintype (tameChars D.finite_isChosen.toFinset)]
    {q₁ q₃ : tameChars D.finite_isChosen.toFinset → D.CriticalPair}
    (hq₁ : ∀ χ : tameChars D.finite_isChosen.toFinset, (q₁ χ).HasEmptyRow n)
    (hq₃ : ∀ χ : tameChars D.finite_isChosen.toFinset, (q₃ χ).HasEmptyRow (Fin 4)) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (L : ℂ) (a : (F →ₐ[ℚ] ℂ) → ℝ),
      L ≠ 0 ∧
      L ^ card (tameChars D.finite_isChosen.toFinset) =
        ∏ χ : tameChars D.finite_isChosen.toFinset,
          (q₃ χ).integralAlgebraicPart (hq₃ χ).hasLiftRank .one *
            (q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one ∧
      avgOverComplexEmbs F a ≤ 2 * D.x ^ 34 ∧
      ∀ σ : ℂ ≃+* ℂ,
        ‖σ L‖ ≤ exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom) := by
  obtain ⟨F₃, hF₃, a₃, ha₃_mean, ha₃⟩ :=
    norm_map_integralAlgebraicPart_le h_vac h_conj (Fin 4)
  obtain ⟨F₁, hF₁, a₁, ha₁_mean, ha₁⟩ :=
    norm_map_integralAlgebraicPart_le h_vac h_conj n
  let F : IntermediateField ℚ ℂ := F₃ ⊔ F₁
  have hF : NumberField F := { to_finiteDimensional := IntermediateField.finiteDimensional_sup F₃ F₁ }
  obtain ⟨L, hL_pow⟩ : ∃ L : ℂ, L ^ card (tameChars D.finite_isChosen.toFinset) =
      ∏ χ, (q₃ χ).integralAlgebraicPart (hq₃ χ).hasLiftRank .one *
        (q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one :=
    IsAlgClosed.exists_pow_nat_eq _ card_pos
  have h_pow_ne : L ^ card (tameChars D.finite_isChosen.toFinset) ≠ 0 := by
    simp [hL_pow, prod_eq_zero_iff]
  let a (emb : F →ₐ[ℚ] ℂ) : ℝ :=
    a₃ (emb.comp (IntermediateField.inclusion le_sup_left)) +
      a₁ (emb.comp (IntermediateField.inclusion le_sup_right))
  refine ⟨F, hF, L, a, ne_zero_pow card_ne_zero h_pow_ne, hL_pow, ?_, fun σ ↦ ?_⟩
  · have h_avg : avgOverComplexEmbs F a =
        avgOverComplexEmbs F₃ a₃ + avgOverComplexEmbs F₁ a₁ := by
      change avgOverComplexEmbs F
        ((fun emb : F →ₐ[ℚ] ℂ ↦ a₃ (emb.comp (IntermediateField.inclusion le_sup_left))) +
          fun emb : F →ₐ[ℚ] ℂ ↦ a₁ (emb.comp (IntermediateField.inclusion le_sup_right))) = _
      rw [avgOverComplexEmbs_add, avgOverComplexEmbs_comap le_sup_left a₃,
        avgOverComplexEmbs_comap le_sup_right a₁]
    linarith
  · -- By the pigeonhole principle `‖σ L‖` is bounded by a product of values at two characters.
    obtain ⟨φ, χ, -, h_le : ‖σ L‖ ≤
        ‖σ ((q₃ φ).integralAlgebraicPart (hq₃ φ).hasLiftRank .one *
          (q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one)‖⟩ :=
      exists_mul_eq_norm_map_le_norm_map_mul (σ : ℂ →+* ℂ) hL_pow 1
    have h_comp₃ :
        (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom.comp
          (IntermediateField.inclusion (le_sup_left : F₃ ≤ F)) =
          (σ.toRingHom.comp F₃.val.toRingHom).toRatAlgHom := AlgHom.ext fun _ ↦ rfl
    have h_comp₁ :
        (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom.comp
          (IntermediateField.inclusion (le_sup_right : F₁ ≤ F)) =
          (σ.toRingHom.comp F₁.val.toRingHom).toRatAlgHom := AlgHom.ext fun _ ↦ rfl
    calc ‖σ L‖
        ≤ ‖σ ((q₃ φ).integralAlgebraicPart (hq₃ φ).hasLiftRank .one)‖ *
            ‖σ ((q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one)‖ := by
          simpa [map_mul, norm_mul] using h_le
      _ ≤ exp (a₃ (σ.toRingHom.comp F₃.val.toRingHom).toRatAlgHom) *
            exp (a₁ (σ.toRingHom.comp F₁.val.toRingHom).toRatAlgHom) :=
          mul_le_mul (ha₃ (hq₃ φ) σ) (ha₁ (hq₁ χ) σ) (norm_nonneg _) (exp_pos _).le
      _ = exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom) := by
          rw [← exp_add]
          dsimp only [a]
          rw [h_comp₃, h_comp₁]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- A form with small pairing. Let `1 ≤ j ≤ m`, let `p` be a main pair for `j` (`IsMainPair`) and
`q₂ = (ν₂, 2)` a pair with empty row on `Fin 4`. There is a number `c₀ ≠ 0` whose conjugates have
size at most `exp (f m b / k + 3 x ^ 34)` such that, for every prime `l`, every embedding
`ιₚ : ℂ → ℂ_l` (`PadicPlace l`) and every twist `ϑ` with modulus prime to `l`, some test form `Ξ` on
`U(2 p.z)` has `v ⟪Ξ, φ⟫ ≤ v(c₀ · q₂.ratio ϑ) + localPrimeSumTotal l`. Here `φ` is the normalised
lift of the character of `p` times `ϑ`, `q₂.ratio ϑ = |L(2, (ν₂ ϑ)⁻¹)| / |L(2, ν₂⁻¹)|` without the
Euler factors at the level, `localPrimeSumTotal l` is the exponent of `l` that is forced on
derivatives of order `D.weight`, summed over the infinite places, and the valuation `v` of `ιₚ` is
written with norms. -/
theorem exists_isTestForm_le_norm_inner_trivialLift (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp D.sourceProfile) (h_div : P.HasStandardDataIntegrality D.src)
    {S : ∀ P : Parameters kBase, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P)
    {j : D.LiftIndex} {p q₂ : D.CriticalPair}
    (hp : p.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4)) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (c₀ : ℂ)
        (a_c : (F →ₐ[ℚ] ℂ) → ℝ) (h : FinPlace F → ℝ),
      c₀ ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ,
        ‖σ c₀‖ ≤ exp (a_c (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom)) ∧
      (∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) →
        2 * avgOverComplexEmbs F a_c + 2 * ∑ l ∈ T, avgOverPrimesAbove F l h * log l ≤
          ∑ τ : D.Φ, D.primeSum (D.weight τ) τ + 2 * (D.denominatorBudget / D.logB + 3 * D.x ^ 34)) ∧
      ∀ (ι : PrimePadicIso) (ϑ : D.Twist), (ι.1 : ℕ).Coprime ϑ.normQ →
        letI : Fact (ι.1 : ℕ).Prime := ⟨ι.1.2⟩
        letI : PadicPlace ι.1 := ⟨complexToCp ι.2⟩
        ∃ Ξ : (lValueData hp.hasLiftRank ϑ).descentPair.FormV,
          (lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ι.1 Ξ ∧
          ‖ι.2 (c₀ * q₂.ratio ϑ)‖ * ((ι.1 : ℝ) ^ (-h (ι.placeBelow F))) ≤
            ‖ι.2 (inner ℂ Ξ (CriticalPair.trivialLift hp.hasLiftRank ϑ))‖ := by
  -- Split the `2 z` indices of `p` into blocks of sizes 12 (the derivative), 4 (the twist), 4 and
  -- `2 z - 20` (the two factors of a character `ψ` of the classes of `U(1)`). A test form built on
  -- these blocks pairs with `trivialLift` to a sum of derivatives on the first block, weighted by
  -- `ψ`, times values of pairs with empty row on the other three. `c₀` is the product of the
  -- number `t` of `ERH.LowerWitness`, the untwisted value `L_twist` of the second block and the
  -- geometric mean `L` of the values of the last two blocks.
  have fin : Fintype (tameChars D.finite_isChosen.toFinset) := ofFinite _
  have h_large : 10000 ≤ D.m := D.ten_thousand_le_m
  have h_free : ∀ g : Gf D.E Unit, classAut stdRatPoints D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (card_unit.trans_le D.nat_le_of_hasLogBound)
  obtain ⟨hz_gt : D.m < p.z, hz_le : p.z ≤ D.r⟩ := hp.z_mem
  -- Pairs with empty row for the last two blocks, one over every tame character.
  have h_card : card (Fin (2 * p.z - 20)) = 2 * (p.z - 10) := by
    rw [Fintype.card_fin]
    lia
  have h_card_le : card (Fin (2 * p.z - 20)) ≤ D.t := by
    rw [h_card, Data.t]
    lia
  have h_four_le : card (Fin 4) ≤ D.t := (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  have exists_last (χ : tameChars D.finite_isChosen.toFinset) : ∃ q : D.CriticalPair,
      (rankTwist q.character (Fin (2 * p.z - 20)) = χ.val.1 ∧ q.tamePart = χ.val.2) ∧
        q.HasEmptyRow (Fin (2 * p.z - 20)) :=
    D.exists_hasEmptyRow (Fin (2 * p.z - 20)) (by lia) h_card_le ⟨p.z - 10, h_card⟩ χ
  have exists_third (χ : tameChars D.finite_isChosen.toFinset) : ∃ q : D.CriticalPair,
      (rankTwist q.character (Fin 4) = χ.val.1 ∧ q.tamePart = χ.val.2) ∧ q.HasEmptyRow (Fin 4) :=
    D.exists_hasEmptyRow (Fin 4) (by simp) h_four_le (by simp) χ
  choose q₁ hχ₁ hq₁ using exists_last
  choose q₃ hχ₃ hq₃ using exists_third
  -- The jet degrees `p.negWeight τ - p.z` of `p` lie in the range where `h_lw` applies.
  obtain ⟨F_t, hF_t, t, a_t, h_fin_t, ht_ne, ht, h_bud_t, h_depth⟩ := h_lw D hsrc
    (fun τ ↦ p.negWeight τ - p.z)
    fun τ ↦ Set.mem_Icc.1 (hp.negWeight_sub_z_mem_Icc τ)
  obtain ⟨F₂, hF₂, a₂, ha₂_mean, ha₂⟩ :=
    norm_map_integralAlgebraicPart_le h_vac h_conj (Fin 4)
  obtain ⟨F_L, hF_L, L, a_L, hL_ne, hL_pow, haL_mean, hL_le⟩ :=
    exists_root_prod_integralAlgebraicPart h_vac h_conj hq₁ hq₃
  let F₁₂ : IntermediateField ℚ ℂ := F_t ⊔ F₂
  have hF₁₂ : NumberField F₁₂ :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_sup F_t F₂ }
  let F : IntermediateField ℚ ℂ := F₁₂ ⊔ F_L
  have hF : NumberField F :=
    { to_finiteDimensional := IntermediateField.finiteDimensional_sup F₁₂ F_L }
  have hFt_le : F_t ≤ F := le_trans le_sup_left le_sup_left
  have hF₂_le : F₂ ≤ F := le_trans le_sup_right le_sup_left
  have hFL_le : F_L ≤ F := le_sup_right
  let L_twist : ℂ := q₂.integralAlgebraicPart hq₂.2 .one
  let a_c (φ : F →ₐ[ℚ] ℂ) : ℝ :=
    a_t (φ.comp (IntermediateField.inclusion hFt_le)) +
      a₂ (φ.comp (IntermediateField.inclusion hF₂_le)) +
      a_L (φ.comp (IntermediateField.inclusion hFL_le))
  let h_fin (v : FinPlace F) : ℝ :=
    h_fin_t (FinPlace.comap (IntermediateField.inclusion hFt_le).toRingHom v)
  refine ⟨F, hF, t * L_twist * L, a_c, h_fin,
    by simp [L_twist, ht_ne, hL_ne], fun σ ↦ ?_, fun T hT ↦ ?_, ?_⟩
  · have h_comp_t :
        (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom.comp
          (IntermediateField.inclusion hFt_le) =
          (σ.toRingHom.comp F_t.val.toRingHom).toRatAlgHom := AlgHom.ext fun _ ↦ rfl
    have h_comp_2 :
        (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom.comp
          (IntermediateField.inclusion hF₂_le) =
          (σ.toRingHom.comp F₂.val.toRingHom).toRatAlgHom := AlgHom.ext fun _ ↦ rfl
    have h_comp_L :
        (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom.comp
          (IntermediateField.inclusion hFL_le) =
          (σ.toRingHom.comp F_L.val.toRingHom).toRatAlgHom := AlgHom.ext fun _ ↦ rfl
    calc ‖σ (t * L_twist * L)‖ = ‖σ t‖ * ‖σ L_twist‖ * ‖σ L‖ := by
          simp only [map_mul, norm_mul]
      _ ≤ exp (a_t (σ.toRingHom.comp F_t.val.toRingHom).toRatAlgHom) *
            exp (a₂ (σ.toRingHom.comp F₂.val.toRingHom).toRatAlgHom) *
            exp (a_L (σ.toRingHom.comp F_L.val.toRingHom).toRatAlgHom) := by
          gcongr
          exacts [ht σ, ha₂ hq₂ σ, hL_le σ]
      _ = exp (a_c (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom) := by
          simp only [a_c, h_comp_t, h_comp_2, h_comp_L, ← exp_add]
  · have h_avg : avgOverComplexEmbs F a_c =
        avgOverComplexEmbs F_t a_t + avgOverComplexEmbs F₂ a₂ + avgOverComplexEmbs F_L a_L := by
      change avgOverComplexEmbs F
        (((fun φ : F →ₐ[ℚ] ℂ ↦ a_t (φ.comp (IntermediateField.inclusion hFt_le))) +
          fun φ : F →ₐ[ℚ] ℂ ↦ a₂ (φ.comp (IntermediateField.inclusion hF₂_le))) +
          fun φ : F →ₐ[ℚ] ℂ ↦ a_L (φ.comp (IntermediateField.inclusion hFL_le))) = _
      rw [avgOverComplexEmbs_add, avgOverComplexEmbs_add,
        avgOverComplexEmbs_comap hFt_le a_t, avgOverComplexEmbs_comap hF₂_le a₂,
        avgOverComplexEmbs_comap hFL_le a_L]
    have h_avg_fin (l : ℕ) : avgOverPrimesAbove F l h_fin = avgOverPrimesAbove F_t l h_fin_t :=
      avgOverPrimesAbove_comap (IntermediateField.inclusion hFt_le).toRingHom l h_fin_t
    have h_bud := h_bud_t T hT
    simp_rw [h_avg_fin]
    change 2 * avgOverComplexEmbs F a_c + 2 * ∑ l ∈ T, avgOverPrimesAbove F_t l h_fin_t * log l ≤
      ∑ τ : D.Φ, D.primeSum (D.weight τ) τ +
        2 * (D.errorUnit / (D.m * D.k) / D.logB + 3 * D.x ^ 34)
    linarith
  intro ι ϑ hl
  have h_place_eq : h_fin (ι.placeBelow F) = h_fin_t (ι.placeBelow F_t) := by
    simp only [h_fin, ι.comap_placeBelow hFt_le]
  rw [h_place_eq]
  have : Fact (ι.1 : ℕ).Prime := ⟨ι.1.2⟩
  let : PadicPlace ι.1 := ⟨complexToCp ι.2⟩
  have h_norm_eq (z : ℂ) : ‖ιₚ z‖ = ‖ι.2 z‖ := PadicComplex.norm_extends ι.1 (ι.2 z)
  obtain ⟨α, x₀, hα, h_coeff⟩ :=
    h_depth (D.twistModulus ϑ 1 false) (D.ideal_untwistedModulus_eq_span.trans (by simp)) ι
  have h_large_z : 2 * 12 + 21 < 2 * p.z := by omega
  have hu : (ι.1 : ℕ).Coprime (TameChar.one : D.TameChar).normQ := .prod_right nofun
  have h_r₂ : card (Fin 4) ≤ 2 * D.n D.m := hq₂.2.1.trans_le D.nat_le_of_hasLogBound
  have h_r₃ (χ : tameChars D.finite_isChosen.toFinset) : card (Fin 4) ≤ 2 * D.n D.m :=
    (hq₃ χ).2.1.trans_le D.nat_le_of_hasLogBound
  have h_r₁ (χ : tameChars D.finite_isChosen.toFinset) :
      card (Fin (2 * p.z - 20)) ≤ 2 * D.n D.m := (hq₁ χ).2.1.trans_le D.nat_le_of_hasLogBound
  have h_d3 (χ : tameChars D.finite_isChosen.toFinset) :
      (q₃ χ).denomBound = (q₃ ⟨(1, 1), .one, fun _ _ ↦ rfl⟩).denomBound := by
    have hz_eq : (q₃ χ).z = (q₃ ⟨(1, 1), .one, fun _ _ ↦ rfl⟩).z := by
      have h1 := (hq₃ χ).2.1
      have h2 := (hq₃ ⟨(1, 1), .one, fun _ _ ↦ rfl⟩).2.1
      omega
    simp [denomBound, (hq₃ χ).1, (hq₃ ⟨(1, 1), .one, fun _ _ ↦ rfl⟩).1, hz_eq]
  have h_d1 (χ : tameChars D.finite_isChosen.toFinset) :
      (q₁ χ).denomBound = (q₁ ⟨(1, 1), .one, fun _ _ ↦ rfl⟩).denomBound := by
    have hz_eq : (q₁ χ).z = (q₁ ⟨(1, 1), .one, fun _ _ ↦ rfl⟩).z := by
      have h1 := (hq₁ χ).2.1
      have h2 := (hq₁ ⟨(1, 1), .one, fun _ _ ↦ rfl⟩).2.1
      omega
    simp [denomBound, (hq₁ χ).1, (hq₁ ⟨(1, 1), .one, fun _ _ ↦ rfl⟩).1, hz_eq]
  obtain ⟨Ξ, h_test, h_le⟩ :=
    LValueData.exists_isTestForm_le_norm_inner_scaledLift (r₀ := 12) (z := p.z)
      (X := lValueData hp.hasLiftRank ϑ) (X₂ := lValueData hq₂.hasLiftRank ϑ)
      (X₁ := fun χ ↦ lValueData (hq₁ χ).hasLiftRank .one)
      (X₃ := fun χ ↦ lValueData (hq₃ χ).hasLiftRank .one)
      (S := D.finite_isChosen.toFinset)
      (fun i ↦ D.finite_isChosen.mem_toFinset.2 (D.isChosen_levelPlaces_chosenPlace ϑ i))
      (isUntwistOf_levelPlaces ϑ) rfl (funext fun τ ↦ by simp [hq₂.1 τ])
      (fun i ↦ by
        have h_not : ¬D.IsChosen ((lValueData hp.hasLiftRank ϑ).twistPlace i) :=
          (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl i.2)).2.1
        simp [tamePart_eq_one, h_not])
      h_large_z
      (fun i ↦ by
        have h_place : D.IsChosen ((lValueData hp.hasLiftRank ϑ).chosenPlace i) :=
          D.isChosen_levelPlaces_chosenPlace ϑ i
        simpa [ϑ.toTameChar.tamePart_eq_one_of_isChosen h_place] using (hp.isRamified _).2 h_place)
      (fun i ↦ by
        have h_not : ¬D.IsChosen i.1 := (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl i.2)).2.1
        change p.tamePart i.1 * ϑ.tamePart i.1 ≠ 1
        rw [p.tamePart_eq_one i.1 h_not, one_mul]
        exact ϑ.tamePart_ne_one i.1 i.2)
      (a := P.vacuumScale D.towerExp)
      (J := ∏ τ : D.Φ, D.periodProfile τ ^ (p.negWeight τ - p.z))
      (A := D.chosenGroupOrder) (d₂ := q₂.denomBound)
      (d₃ := (q₃ ⟨(1, 1), .one, fun _ _ ↦ rfl⟩).denomBound)
      (d₁ := (q₁ ⟨(1, 1), .one, fun _ _ ↦ rfl⟩).denomBound)
      ht_ne (by rwa [twistNorm_lValueData]) h_free
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun χ ↦ funext fun τ ↦ by simp [(hq₁ χ).1 τ])
      (fun χ ↦ funext fun τ ↦ by simp [(hq₃ χ).1 τ])
      (fun χ ↦ by simp [DescentPair.charV, hχ₁, toAutChar_one_and_toTwist_one_and_Q_one])
      (fun χ ↦ by simp [DescentPair.charV, hχ₃, toAutChar_one_and_toTwist_one_and_Q_one])
      (hL_pow.trans (Finset.prod_congr rfl fun χ _ ↦ by
        rw [integralAlgebraicPart_eq_flatIntegralPart (hq₃ χ) .one,
          integralAlgebraicPart_eq_flatIntegralPart (hq₁ χ) .one, h_d3 χ, h_d1 χ]))
      (D.card_classAut_dvd_chosenGroupOrder h_r₂ levelOf_le_stdLevel)
      (fun χ ↦ D.card_classAut_dvd_chosenGroupOrder (h_r₃ χ) levelOf_le_stdLevel)
      (fun χ ↦ D.card_classAut_dvd_chosenGroupOrder (h_r₁ χ) levelOf_le_stdLevel)
      (fun v ↦ by
        rw [← trivialLift_eq_of_hasEmptyRow hq₂ ϑ]
        exact denomBound_smul_trivialLift_mem_integralForms h_div hq₂.2 ϑ v hl)
      (fun χ v ↦ by
        rw [← h_d3 χ, ← trivialLift_eq_of_hasEmptyRow (hq₃ χ) .one]
        exact denomBound_smul_trivialLift_mem_integralForms h_div (hq₃ χ).2 .one v hu)
      (fun χ v ↦ by
        rw [← h_d1 χ, ← trivialLift_eq_of_hasEmptyRow (hq₁ χ) .one]
        exact denomBound_smul_trivialLift_mem_integralForms h_div (hq₁ χ).2 .one v hu)
      x₀ hα (by simpa only [h_norm_eq] using h_coeff)
  refine ⟨Ξ, h_test, ?_⟩
  have h_eq₂ : (lValueData hq₂.hasLiftRank ϑ).flatIntegralPart (P.vacuumScale D.towerExp)
      D.chosenGroupOrder q₂.denomBound = L_twist * q₂.ratio ϑ := by
    rw [← integralAlgebraicPart_eq_flatIntegralPart hq₂ ϑ, ratio_eq_integralAlgebraicPart_div hq₂.2,
      mul_div_cancel₀ _ (by simp [L_twist])]
  rw [h_eq₂, show t * L * (L_twist * q₂.ratio ϑ) = t * L_twist * L * q₂.ratio ϑ by ring] at h_le
  rw [← h_norm_eq, ← h_norm_eq, CriticalPair.trivialLift]
  exact h_le

/-- **Contract #4 four-factor mean-height bound** (R9 / `intrinsic-hecke-height-join.md` §§2–4
eqs. (6)–(11)): over any number field `F ⊆ ℂ`, given vectors `u ι`, `Ξ ι`, `Ξ' ι` in complex inner
product spaces, `y₁ : ℂ`, `r ι ≠ 0`, and `c₀ ≠ 0` whose archimedean conjugates satisfy
`‖σ c₀‖ ≤ exp (a (σ|_F))` and whose finite-place pairings satisfy
`‖ι.2 (c₀ * r ι)‖ * exp (-e (ι.placeBelow F)) ≤ ‖ι.2 (⟪Ξ ι, u ι⟫ * ⟪u ι, Ξ' ι⟫)‖` with signed
exponents `e : FinPlace F → ℝ` (preserving negative content credits without positive-part
truncation, and allowing asymmetric two-conjugate accounting) satisfying the combined height bound
`avgOverComplexEmbs F a + ∑ l ∈ T, avgOverPrimesAbove F l e ≤ B` for every finite set `T` of
primes: if `y₁`, `⟪pr_{u ι} (Ξ ι), pr_{u ι} (Ξ' ι)⟫`, and `(r ι)⁻¹` have heights at most
`c₁, c₂, c₃`, then `y₁ / ‖u ι‖ ^ 2` has height at most `c₁ + c₂ + c₃ + B`. -/
theorem _root_.New.HeightLe.div_norm_sq_of_tests {V : PrimePadicIso → Type*}
    [∀ ι, NormedAddCommGroup (V ι)] [∀ ι, InnerProductSpace ℂ (V ι)]
    (F : IntermediateField ℚ ℂ) [NumberField F] {y₁ : ℂ} {u Ξ Ξ' : ∀ ι, V ι}
    {r : PrimePadicIso → ℂ} {c₀ : ℂ} {c₁ c₂ c₃ B : ℝ} {a : (F →ₐ[ℚ] ℂ) → ℝ}
    {e : FinPlace F → ℝ}
    (h₁ : HeightLe c₁ fun _ : PrimePadicIso ↦ y₁)
    (h₂ : HeightLe c₂ fun ι ↦
      inner ℂ ((ℂ ∙ u ι).starProjection (Ξ ι)) ((ℂ ∙ u ι).starProjection (Ξ' ι)))
    (hr : ∀ ι, r ι ≠ 0) (h₃ : HeightLe c₃ fun ι ↦ (r ι)⁻¹)
    (hc₀_ne : c₀ ≠ 0)
    (ha : ∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom))
    (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) →
      avgOverComplexEmbs F a + ∑ l ∈ T, avgOverPrimesAbove F l e ≤ B)
    (h_tests : ∀ ι : PrimePadicIso,
      ‖ι.2 (c₀ * r ι)‖ * exp (-e (ι.placeBelow F)) ≤
        ‖ι.2 (inner ℂ (Ξ ι) (u ι) * inner ℂ (u ι) (Ξ' ι))‖) :
    HeightLe (c₁ + c₂ + c₃ + B) fun ι ↦ y₁ / (‖u ι‖ : ℂ) ^ 2 := by
  have h_pos (ι : PrimePadicIso) : 0 < ‖ι.2 (inner ℂ (Ξ ι) (u ι) * inner ℂ (u ι) (Ξ' ι))‖ := by
    have h_ne : ι.2 (c₀ * r ι) ≠ 0 := by simp [hc₀_ne, hr]
    exact lt_of_lt_of_le (by positivity) (h_tests ι)
  have h_pair : HeightLe B fun ι ↦ r ι / (inner ℂ (Ξ ι) (u ι) * inner ℂ (u ι) (Ξ' ι)) := by
    refine .of_mul_mean_le_over F (H := c₀) (α := avgOverComplexEmbs F a) (a := a) (e := e)
      hc₀_ne ha le_rfl (fun ι ↦ ?_) h_sum
    rw [← mul_div_assoc, map_div₀, norm_div, div_le_iff₀' (h_pos ι), ← div_le_iff₀ (exp_pos _),
      div_eq_mul_inv, ← Real.exp_neg]
    exact h_tests ι
  refine (((h₁.mul h₂).mul h₃).mul h_pair).mono (by linarith) fun ι ↦ le_of_eq ?_
  have h_ne : inner ℂ (Ξ ι) (u ι) * inner ℂ (u ι) (Ξ' ι) ≠ 0 := fun h ↦ by simpa [h] using h_pos ι
  have hu : (‖u ι‖ : ℂ) ≠ 0 := by
    have : u ι ≠ 0 := fun h ↦ h_ne (by simp [h])
    simpa using this
  have h_norm : inner ℂ ((ℂ ∙ u ι).starProjection (Ξ ι)) ((ℂ ∙ u ι).starProjection (Ξ' ι)) =
      inner ℂ (Ξ ι) (u ι) * inner ℂ (u ι) (Ξ' ι) / (‖u ι‖ : ℂ) ^ 2 := by
    rw [inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.2 (starProjection_apply_mem ..), starProjection_singleton,
      inner_smul_right]
    simp [field]
  have hrι : r ι ≠ 0 := hr ι
  refine congrArg (‖ι.2 ·‖) ?_
  simp only [Pi.mul_apply]
  rw [h_norm]
  generalize inner ℂ (Ξ ι) (u ι) * inner ℂ (u ι) (Ξ' ι) = pairings at h_ne
  field_simp

/-- **Contract #4 H1 inverse-ratio mean-height bound on an arbitrary CM field `E` with `[WeilData E]`**
(R9 / `intrinsic-hecke-height-join.md` §§4–6 eqs. (10)–(11), (14)): for lift data `X₁` and `X ι` of
even rank `card n = 2 * k` (`k ≥ 2`) with matching row lengths `X₁.rowLength` and chosen-place
product `∏ (q - 1)`, and ANY nonzero profilewise scalar `s : ℂ` (e.g. `∏ τ, s_τ ^ l_τ` for fixed
profile `l = X₁.rowLength`, without requiring a single common scale across profiles), given
combined archimedean-mean and signed-exponent test-form bounds `avgOverComplexEmbs F a + ∑ avg e ≤ B`,
the inverse ratio of partial `L`-values `N(Q₁) ^ (2 k - 1) * L(k, X₁) / L(k, X ι)` has height at
most `c₁ + c₂ + c₃ + B`. -/
theorem _root_.New.LValueData.heightLe_L_div_of_tests {E n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] (F : IntermediateField ℚ ℂ) [NumberField F]
    (X₁ : LValueData E n) (X : PrimePadicIso → LValueData E n) {k : ℕ}
    (h_rank : 2 * k = card n) (hk : 1 < k)
    (h_rows : ∀ ι, (X ι).rowLength = X₁.rowLength)
    (h_chosen : ∀ ι, (∏ i : (X ι).ChosenIndex, (((X ι).chosenPlace i).q - 1)) =
      ∏ i : X₁.ChosenIndex, ((X₁.chosenPlace i).q - 1))
    (s : ℂ) {Ξ Ξ' : ∀ ι, (X ι).descentPair.FormV} {r : PrimePadicIso → ℂ} {c₀ : ℂ}
    {c₁ c₂ c₃ B : ℝ} {a : (F →ₐ[ℚ] ℂ) → ℝ} {e : FinPlace F → ℝ}
    (h₁ : HeightLe c₁ fun _ : PrimePadicIso ↦ (‖s • X₁.trivialLift‖ : ℂ) ^ 2)
    (h₂ : HeightLe c₂ fun ι ↦
      inner ℂ ((ℂ ∙ (X ι).trivialLift).starProjection (Ξ ι))
        ((ℂ ∙ (X ι).trivialLift).starProjection (Ξ' ι)))
    (hr : ∀ ι, r ι ≠ 0) (h₃ : HeightLe c₃ fun ι ↦ (r ι)⁻¹)
    (hc₀_ne : c₀ ≠ 0)
    (ha : ∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ exp (a (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom))
    (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) →
      avgOverComplexEmbs F a + ∑ l ∈ T, avgOverPrimesAbove F l e ≤ B)
    (h_tests : ∀ ι : PrimePadicIso,
      ‖ι.2 (c₀ * r ι)‖ * exp (-e (ι.placeBelow F)) ≤
        ‖ι.2 (inner ℂ (Ξ ι) (s • (X ι).trivialLift) *
          inner ℂ (s • (X ι).trivialLift) (Ξ' ι))‖) :
    HeightLe (c₁ + c₂ + c₃ + B) fun ι ↦
      ((∏ i : X₁.TwistIndex, (X₁.twistPlace i).q : ℕ) ^ (card n - 1) : ℂ) *
        X₁.u1Char⁻¹.L X₁.places k / (X ι).u1Char⁻¹.L (X ι).places k := by
  have h_pair_ne (ι : PrimePadicIso) :
      inner ℂ (Ξ ι) (s • (X ι).trivialLift) * inner ℂ (s • (X ι).trivialLift) (Ξ' ι) ≠ 0 := by
    intro h
    have h_le := h_tests ι
    rw [h, map_zero, norm_zero] at h_le
    have h_ne : ι.2 (c₀ * r ι) ≠ 0 := by simp [hc₀_ne, hr]
    exact absurd h_le (not_le.2 (by positivity))
  have hs (ι : PrimePadicIso) : s ≠ 0 := fun h ↦ h_pair_ne ι (by simp [h])
  have hφ (ι : PrimePadicIso) : (X ι).trivialLift ≠ 0 := fun h ↦ h_pair_ne ι (by simp [h])
  have h_line (ι : PrimePadicIso) : (ℂ ∙ (X ι).trivialLift) = ℂ ∙ (s • (X ι).trivialLift) :=
    (span_singleton_smul_eq (hs ι).isUnit _).symm
  have h₂' : HeightLe c₂ fun ι ↦
      inner ℂ ((ℂ ∙ (s • (X ι).trivialLift)).starProjection (Ξ ι))
        ((ℂ ∙ (s • (X ι).trivialLift)).starProjection (Ξ' ι)) := by
    simpa only [← h_line] using h₂
  refine (HeightLe.div_norm_sq_of_tests F (u := fun ι ↦ s • (X ι).trivialLift) h₁ h₂' hr h₃
    hc₀_ne ha h_sum h_tests).mono le_rfl fun ι ↦ ?_
  have h_const : X₁.levelConstant = (X ι).levelConstant := by
    have h_col : X₁.descentPair.columnCount = (X ι).descentPair.columnCount := by
      ext τ h
      simp [DescentPair.columnCount, mixedWeight, h_rows ι]
    unfold LValueData.levelConstant
    rw [h_chosen ι]
    have h_w :
        (hookNumber X₁.descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) : ℂ) *
            card (WeylIndex n X₁.descentPair.columnCount) =
          (hookNumber (X ι).descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) : ℂ) *
            card (WeylIndex n (X ι).descentPair.columnCount) :=
      congrArg
        (fun κ : NumberField.InfinitePlace E → ℕ → ℕ ↦
          (hookNumber κ (rankAt fun _ : NumberField.InfinitePlace E ↦ n) : ℂ) *
            card (WeylIndex n κ)) h_col
    rw [mul_assoc _ (hookNumber _ _ : ℂ), mul_assoc _ (hookNumber _ _ : ℂ), h_w]
  have h_div := X₁.norm_sq_trivialLift_div (X ι) h_rank hk h_const
  have hN_ne : (((∏ i : (X ι).TwistIndex, ((X ι).twistPlace i).q : ℕ) ^ (card n - 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ ↦ ((X ι).twistPlace i).q_pos.ne'))
  have hL_ne : (X ι).u1Char⁻¹.L (X ι).places k ≠ 0 := by
    intro h0
    have h_sq := (X ι).norm_sq_trivialLift_eq h_rank hk
    rw [h0, mul_zero, zero_mul] at h_sq
    have h_norm : (‖(X ι).trivialLift‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hφ ι))
    exact pow_ne_zero 2 h_norm h_sq
  have hs_norm : (‖s‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hs ι)))
  have h_scale_div :
      (‖s • X₁.trivialLift‖ : ℂ) ^ 2 / (‖s • (X ι).trivialLift‖ : ℂ) ^ 2 =
        (‖X₁.trivialLift‖ : ℂ) ^ 2 / (‖(X ι).trivialLift‖ : ℂ) ^ 2 := by
    simp only [norm_smul, Complex.ofReal_mul, mul_pow]
    exact mul_div_mul_left _ _ hs_norm
  have h_eq :
      ((∏ i : X₁.TwistIndex, (X₁.twistPlace i).q : ℕ) ^ (card n - 1) : ℂ) *
          X₁.u1Char⁻¹.L X₁.places k / (X ι).u1Char⁻¹.L (X ι).places k =
        (((∏ i : (X ι).TwistIndex, ((X ι).twistPlace i).q : ℕ) ^ (card n - 1) : ℕ) : ℂ) *
          ((‖s • X₁.trivialLift‖ : ℂ) ^ 2 / (‖s • (X ι).trivialLift‖ : ℂ) ^ 2) := by
    rw [h_scale_div, h_div]
    push_cast at hN_ne ⊢
    field_simp [hN_ne, hL_ne]
  rw [h_eq, map_mul, norm_mul, map_natCast]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one ..)

/-- **Contract #4 two-conjugate `conjClosure F` H1 substitution on an arbitrary CM field `E` with
`[WeilData E]`** (R9 §§2–4 eqs. (6)–(7), (10)–(11), `intrinsic-hecke-height-join.md`):
given untwisted lift `X₁`, twisted family `X ι` of even rank `card n = 2 * k` (`k ≥ 2`) with
matching row lengths and chosen-place product, ANY nonzero profilewise scalar `s : ℂ`, a companion
ratio `ρ ι ≠ 0` with inverse height `c₃`, projection height `c₂` for all `P_test`-admissible pairs
`(Ξ, Ξ')`, untwisted lift height `c₁`, and an unsymmetrised witness `(c₀, a_c, h_fin)` over any
number field `F ⊆ ℂ` (neither `a_c` nor `h_fin` required to be conjugation-invariant!) satisfying
```
2 * avgOverComplexEmbs F a_c + 2 * ∑ l ∈ T, avgOverPrimesAbove F l h_fin * log l ≤ B
```
with same-twist pairings at `ι` and its conjugate `ιconj ι`, averaging over `conjClosure F`
symmetrises both archimedean and finite-place bounds and yields
`HeightLe (c₁ + c₂ + 2 * c₃ + B)` for `N(Q₁) ^ (2 k - 1) * L(k, X₁) / L(k, X ι)`. -/
theorem _root_.New.LValueData.heightLe_L_div_of_conjugate_tests {E n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] (F : IntermediateField ℚ ℂ) [NumberField F]
    (X₁ : LValueData E n) (X : PrimePadicIso → LValueData E n) {k : ℕ}
    (h_rank : 2 * k = card n) (hk : 1 < k)
    (h_rows : ∀ ι, (X ι).rowLength = X₁.rowLength)
    (h_chosen : ∀ ι, (∏ i : (X ι).ChosenIndex, (((X ι).chosenPlace i).q - 1)) =
      ∏ i : X₁.ChosenIndex, ((X₁.chosenPlace i).q - 1))
    (s : ℂ) (P_test : ∀ ι : PrimePadicIso, (X ι).descentPair.FormV → Prop)
    {ρ : PrimePadicIso → ℂ} {c₀ : ℂ} {c₁ c₂ c₃ B : ℝ} {a_c : (F →ₐ[ℚ] ℂ) → ℝ}
    {h_fin : FinPlace F → ℝ}
    (h₁ : HeightLe c₁ fun _ : PrimePadicIso ↦ (‖s • X₁.trivialLift‖ : ℂ) ^ 2)
    (h₂ : ∀ (Ξ Ξ' : ∀ ι, (X ι).descentPair.FormV),
      (∀ ι, P_test ι (Ξ ι)) → (∀ ι, P_test ι (Ξ' ι)) →
      HeightLe c₂ fun ι ↦
        inner ℂ ((ℂ ∙ (X ι).trivialLift).starProjection (Ξ ι))
          ((ℂ ∙ (X ι).trivialLift).starProjection (Ξ' ι)))
    (hρ : ∀ ι, ρ ι ≠ 0) (h₃ : HeightLe c₃ fun ι ↦ (ρ ι)⁻¹)
    (hc₀_ne : c₀ ≠ 0)
    (hc₀_le : ∀ σ : ℂ ≃+* ℂ,
      ‖σ c₀‖ ≤ exp (a_c (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom))
    (h_bud : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) →
      2 * avgOverComplexEmbs F a_c + 2 * ∑ l ∈ T, avgOverPrimesAbove F l h_fin * log l ≤ B)
    (h_test : ∀ ι : PrimePadicIso,
      ∃ Ξ : (X ι).descentPair.FormV, P_test ι Ξ ∧
        ‖ι.2 (c₀ * ρ ι)‖ * ((ι.1 : ℝ) ^ (-h_fin (ι.placeBelow F))) ≤
          ‖ι.2 (inner ℂ Ξ (s • (X ι).trivialLift))‖)
    (h_test_conj : ∀ ι : PrimePadicIso,
      ∃ Ξ' : (X ι).descentPair.FormV, P_test ι Ξ' ∧
        ‖ι.2 (star c₀ * ρ ι)‖ *
            ((ι.1 : ℝ) ^ (-h_fin ((⟨ι.1, starRingAut.trans ι.2⟩ : PrimePadicIso).placeBelow F))) ≤
          ‖ι.2 (inner ℂ (s • (X ι).trivialLift) Ξ')‖) :
    HeightLe (c₁ + c₂ + 2 * c₃ + B) fun ι ↦
      ((∏ i : X₁.TwistIndex, (X₁.twistPlace i).q : ℕ) ^ (card n - 1) : ℂ) *
        X₁.u1Char⁻¹.L X₁.places k / (X ι).u1Char⁻¹.L (X ι).places k := by
  let ιconj (ι : PrimePadicIso) : PrimePadicIso := ⟨ι.1, starRingAut.trans ι.2⟩
  let φ (ι : PrimePadicIso) := s • (X ι).trivialLift
  have exists_tests (ι : PrimePadicIso) :
      ∃ Ξ Ξ', P_test ι Ξ ∧ P_test ι Ξ' ∧
        ‖ι.2 (c₀ * star c₀ * ρ ι ^ 2)‖ *
            ((ι.1 : ℝ) ^ (-(h_fin (ι.placeBelow F) + h_fin ((ιconj ι).placeBelow F)))) ≤
          ‖ι.2 (inner ℂ Ξ (φ ι) * inner ℂ (φ ι) Ξ')‖ := by
    obtain ⟨Ξ, hΞ, h_le⟩ := h_test ι
    obtain ⟨Ξ', hΞ', h_le'⟩ := h_test_conj ι
    refine ⟨Ξ, Ξ', hΞ, hΞ', ?_⟩
    have h_mul : ‖ι.2 (c₀ * ρ ι)‖ * (ι.1 : ℝ) ^ (-h_fin (ι.placeBelow F)) *
        (‖ι.2 (star c₀ * ρ ι)‖ * (ι.1 : ℝ) ^ (-h_fin ((ιconj ι).placeBelow F))) ≤
        ‖ι.2 (inner ℂ Ξ (φ ι))‖ * ‖ι.2 (inner ℂ (φ ι) Ξ')‖ :=
      mul_le_mul h_le h_le' (by positivity) (norm_nonneg _)
    have h_rpow :
        (ι.1 : ℝ) ^ (-h_fin (ι.placeBelow F)) * (ι.1 : ℝ) ^ (-h_fin ((ιconj ι).placeBelow F)) =
          (ι.1 : ℝ) ^ (-(h_fin (ι.placeBelow F) + h_fin ((ιconj ι).placeBelow F))) := by
      rw [← Real.rpow_add (Nat.cast_pos.2 ι.1.2.pos)]
      congr 1
      ring
    calc ‖ι.2 (c₀ * star c₀ * ρ ι ^ 2)‖ *
            ((ι.1 : ℝ) ^ (-(h_fin (ι.placeBelow F) + h_fin ((ιconj ι).placeBelow F))))
        = ‖ι.2 (c₀ * ρ ι)‖ * (ι.1 : ℝ) ^ (-h_fin (ι.placeBelow F)) *
            (‖ι.2 (star c₀ * ρ ι)‖ * (ι.1 : ℝ) ^ (-h_fin ((ιconj ι).placeBelow F))) := by
          rw [← h_rpow]
          simp only [map_mul, map_pow, norm_mul, norm_pow]
          ring
      _ ≤ ‖ι.2 (inner ℂ Ξ (φ ι))‖ * ‖ι.2 (inner ℂ (φ ι) Ξ')‖ := h_mul
      _ = ‖ι.2 (inner ℂ Ξ (φ ι) * inner ℂ (φ ι) Ξ')‖ := by rw [map_mul, norm_mul]
  choose Ξ Ξ' hΞ hΞ' h_both using exists_tests
  let F' : IntermediateField ℚ ℂ := conjClosure F
  have hF_le : F ≤ F' := le_conjClosure F
  let pOf (w : FinPlace F') : ℕ :=
    Ideal.absNorm (w.asIdeal.comap (algebraMap ℤ (NumberField.RingOfIntegers F')))
  let h' (w : FinPlace F') : ℝ :=
    h_fin (FinPlace.comap (IntermediateField.inclusion hF_le).toRingHom w)
  let eF' (w : FinPlace F') : ℝ := (h' w + h' (conjClosurePlace F w)) * log (pOf w)
  let a' (ψ : F' →ₐ[ℚ] ℂ) : ℝ := a_c (ψ.comp (IntermediateField.inclusion hF_le))
  let aF' (ψ : F' →ₐ[ℚ] ℂ) : ℝ := a' ψ + a' (ψ.comp (conjClosureEquiv F).toAlgHom)
  have h_aF'_avg : avgOverComplexEmbs F' aF' = 2 * avgOverComplexEmbs F a_c := by
    have h_conj_avg :
        avgOverComplexEmbs F' (fun ψ ↦ a' (ψ.comp (conjClosureEquiv F).toAlgHom)) =
          avgOverComplexEmbs F' a' := by
      let e_alg : (F' →ₐ[ℚ] ℂ) ≃ (F' →ₐ[ℚ] ℂ) :=
        { toFun ψ := ψ.comp (conjClosureEquiv F).toAlgHom
          invFun ψ := ψ.comp (conjClosureEquiv F).symm.toAlgHom
          left_inv ψ := AlgHom.ext fun x ↦ by simp
          right_inv ψ := AlgHom.ext fun x ↦ by simp }
      rw [avgOverComplexEmbs, avgOverComplexEmbs]
      congr 1
      exact Fintype.sum_equiv e_alg _ _ fun _ ↦ rfl
    rw [show aF' = a' + fun ψ ↦ a' (ψ.comp (conjClosureEquiv F).toAlgHom) from rfl,
      avgOverComplexEmbs_add, h_conj_avg, avgOverComplexEmbs_comap hF_le a_c]
    ring
  have h_eF'_avg (l : ℕ) (hl : l.Prime) :
      avgOverPrimesAbove F' l eF' = 2 * (avgOverPrimesAbove F l h_fin * log l) := by
    let g₂ (w : FinPlace F') : ℝ := log l * (h' w + h' (conjClosurePlace F w))
    have h_congr : avgOverPrimesAbove F' l eF' = avgOverPrimesAbove F' l g₂ := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      congr 1
      dsimp only [eF', g₂, pOf]
      rw [absNorm_comap_of_mem_finPlacesAbove hl hw]
      ring
    rw [h_congr,
      show g₂ = fun w ↦ log l * (h' + fun v ↦ h' (conjClosurePlace F v)) w from rfl,
      avgOverPrimesAbove_const_mul, avgOverPrimesAbove_add,
      avgOverPrimesAbove_conjClosurePlace,
      show avgOverPrimesAbove F' l h' = avgOverPrimesAbove F l h_fin from
        avgOverPrimesAbove_comap (IntermediateField.inclusion hF_le).toRingHom l h_fin]
    ring
  have h_sum_F' : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) →
      avgOverComplexEmbs F' aF' + ∑ l ∈ T, avgOverPrimesAbove F' l eF' ≤ B := by
    intro T hT
    rw [h_aF'_avg, Finset.sum_congr rfl fun l hl ↦ h_eF'_avg l (hT l hl), ← mul_sum]
    exact h_bud T hT
  have h_arch_F' (σ : ℂ ≃+* ℂ) :
      ‖σ (c₀ * star c₀)‖ ≤ exp (aF' (σ.toRingHom.comp F'.val.toRingHom).toRatAlgHom) := by
    let ψ : F' →ₐ[ℚ] ℂ := (σ.toRingHom.comp F'.val.toRingHom).toRatAlgHom
    have h1 : (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom =
        ψ.comp (IntermediateField.inclusion hF_le) := AlgHom.ext fun _ ↦ rfl
    have h2 : ((starRingAut.trans σ).toRingHom.comp F.val.toRingHom).toRatAlgHom =
        (ψ.comp (conjClosureEquiv F).toAlgHom).comp (IntermediateField.inclusion hF_le) :=
      AlgHom.ext fun _ ↦ rfl
    have hb1 : ‖σ c₀‖ ≤ exp (a' ψ) := by simpa only [a', ← h1] using hc₀_le σ
    have hb2 : ‖σ (star c₀)‖ ≤ exp (a' (ψ.comp (conjClosureEquiv F).toAlgHom)) := by
      simpa only [a', ← h2, RingEquiv.trans_apply, starRingAut_apply] using
        hc₀_le (starRingAut.trans σ)
    rw [map_mul, norm_mul, show aF' ψ = a' ψ + a' (ψ.comp (conjClosureEquiv F).toAlgHom) from rfl,
      exp_add]
    exact mul_le_mul hb1 hb2 (norm_nonneg _) (exp_pos _).le
  have h_tests_exp (ι : PrimePadicIso) :
      ‖ι.2 (c₀ * star c₀ * ρ ι ^ 2)‖ * exp (-eF' (ι.placeBelow F')) ≤
        ‖ι.2 (inner ℂ (Ξ ι) (s • (X ι).trivialLift) *
          inner ℂ (s • (X ι).trivialLift) (Ξ' ι))‖ := by
    have : Fact (ι.1 : ℕ).Prime := ⟨ι.1.2⟩
    have h_pOf : pOf (ι.placeBelow F') = ι.1 := absNorm_comap_placeOfEmb (ι.emb F')
    have h_err1 : h' (ι.placeBelow F') = h_fin (ι.placeBelow F) :=
      congrArg h_fin (ι.comap_placeBelow hF_le)
    have h_err2 : h' (conjClosurePlace F (ι.placeBelow F')) = h_fin ((ιconj ι).placeBelow F) := by
      have h_conj_pb : conjClosurePlace F (ι.placeBelow F') = (ιconj ι).placeBelow F' :=
        (ι.placeBelow_conj F).symm
      rw [h_conj_pb]
      exact congrArg h_fin ((ιconj ι).comap_placeBelow hF_le)
    have h_eF' : eF' (ι.placeBelow F') =
        (h_fin (ι.placeBelow F) + h_fin ((ιconj ι).placeBelow F)) * log ι.1 := by
      dsimp only [eF']
      rw [h_pOf, h_err1, h_err2]
    have h_exp : exp (-eF' (ι.placeBelow F')) =
        (ι.1 : ℝ) ^ (-(h_fin (ι.placeBelow F) + h_fin ((ιconj ι).placeBelow F))) := by
      rw [h_eF', rpow_def_of_pos (mod_cast ι.1.2.pos)]
      congr 1
      ring
    rw [h_exp]
    exact h_both ι
  refine (LValueData.heightLe_L_div_of_tests F' X₁ X h_rank hk h_rows h_chosen s
    (Ξ := Ξ) (Ξ' := Ξ') (r := fun ι ↦ ρ ι ^ 2) (c₀ := c₀ * star c₀) (a := aF') (e := eF')
    h₁ (h₂ Ξ Ξ' hΞ hΞ') (fun ι ↦ pow_ne_zero 2 (hρ ι))
    ((h₃.pow 2).mono le_rfl (fun ι ↦ by simp [inv_pow]))
    (mul_ne_zero hc₀_ne (star_ne_zero.2 hc₀_ne)) h_arch_F' h_sum_F' h_tests_exp).mono
    (by push_cast; linarith) (fun _ ↦ le_rfl)

/-- **Contract #4 / R9 canonical Hecke-consumer H1 substitution on an arbitrary CM field `E` with
`[WeilData E]`** (`ERH-RESULTS.md` R9 & `intrinsic-hecke-height-join.md` §§2–5 eqs. (6)–(14)):
given untwisted lift `X₁`, twisted family `X ι` of even rank `card n = 2 * k` (`k ≥ 2`) with
matching row profile `l = X₁.rowLength` and chosen-place product, per-place mean squared native
marked heights `μ : InfinitePlace E → ℝ` (e.g. `μ τ = avgOverComplexEmbs F_j (μ_emb · τ)` from
`LValueData.heightLe_norm_sq_of_jetConjugations`, with NO equal-partial-height assumption across
places `τ`), target weight profile `κ : InfinitePlace E → ℕ`, finite prime sum `P_κ : ℝ`, ANY
nonzero profilewise scalar `s : ℂ`, untwisted lift height `C_flat - J_μ(l)` (`h₁`), regular-family
projection height `c₂` (`h₂`), companion ratio inverse height `c₃` (`h₃`), and an unsymmetrised
two-conjugate witness `(c₀, a_c, h_fin)` over any number field `F ⊆ ℂ` whose combined archimedean
and signed finite-place cost is bounded by `P_κ + B_err` (carrying `24 deg 𝔳 - 12 f log M +
2 ε(x) ℬ` with negative credits preserved, no positive-part truncation, and no conjugation
invariance assumed on `a_c` or `h_fin`):
the inverse ratio of partial `L`-values satisfies the exact R9 eq. (11) mean-height bound
```
HeightLe (C_flat + c₂ + 2 * c₃ + B_err - h_{dir,μ} - R_μ(l, κ))
  (fun ι ↦ N(Q₁) ^ (2 k - 1) * L(k, X₁) / L(k, X ι))
```
where `h_{dir,μ} = perPlaceDirectionAmount μ κ P_κ = J_μ(κ) - P_κ` and
`R_μ(l, κ) = perPlaceRemainder μ X₁.rowLength κ = J_μ(l) - J_μ(κ)`.
H1 produces this combined mean height `X - mean(h_dir) - R_μ(l, κ)`, NOT an independent finite gain. -/
theorem _root_.New.LValueData.heightLe_L_div_of_perPlaceWitness {E n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] (F : IntermediateField ℚ ℂ) [NumberField F]
    (X₁ : LValueData E n) (X : PrimePadicIso → LValueData E n) {k : ℕ}
    (h_rank : 2 * k = card n) (hk : 1 < k)
    (h_rows : ∀ ι, (X ι).rowLength = X₁.rowLength)
    (h_chosen : ∀ ι, (∏ i : (X ι).ChosenIndex, (((X ι).chosenPlace i).q - 1)) =
      ∏ i : X₁.ChosenIndex, ((X₁.chosenPlace i).q - 1))
    (s : ℂ) (P_test : ∀ ι : PrimePadicIso, (X ι).descentPair.FormV → Prop)
    (μ : NumberField.InfinitePlace E → ℝ) (κ : NumberField.InfinitePlace E → ℕ) (P_κ : ℝ)
    {ρ : PrimePadicIso → ℂ} {c₀ : ℂ} {C_flat c₂ c₃ B_err : ℝ}
    {a_c : (F →ₐ[ℚ] ℂ) → ℝ} {h_fin : FinPlace F → ℝ}
    (h₁ : HeightLe (C_flat - LValueData.perPlaceJetSize μ X₁.rowLength)
      fun _ : PrimePadicIso ↦ (‖s • X₁.trivialLift‖ : ℂ) ^ 2)
    (h₂ : ∀ (Ξ Ξ' : ∀ ι, (X ι).descentPair.FormV),
      (∀ ι, P_test ι (Ξ ι)) → (∀ ι, P_test ι (Ξ' ι)) →
      HeightLe c₂ fun ι ↦
        inner ℂ ((ℂ ∙ (X ι).trivialLift).starProjection (Ξ ι))
          ((ℂ ∙ (X ι).trivialLift).starProjection (Ξ' ι)))
    (hρ : ∀ ι, ρ ι ≠ 0) (h₃ : HeightLe c₃ fun ι ↦ (ρ ι)⁻¹)
    (hc₀_ne : c₀ ≠ 0)
    (hc₀_le : ∀ σ : ℂ ≃+* ℂ,
      ‖σ c₀‖ ≤ exp (a_c (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom))
    (h_bud : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) →
      2 * avgOverComplexEmbs F a_c + 2 * ∑ l ∈ T, avgOverPrimesAbove F l h_fin * log l ≤
        P_κ + B_err)
    (h_test : ∀ ι : PrimePadicIso,
      ∃ Ξ : (X ι).descentPair.FormV, P_test ι Ξ ∧
        ‖ι.2 (c₀ * ρ ι)‖ * ((ι.1 : ℝ) ^ (-h_fin (ι.placeBelow F))) ≤
          ‖ι.2 (inner ℂ Ξ (s • (X ι).trivialLift))‖)
    (h_test_conj : ∀ ι : PrimePadicIso,
      ∃ Ξ' : (X ι).descentPair.FormV, P_test ι Ξ' ∧
        ‖ι.2 (star c₀ * ρ ι)‖ *
            ((ι.1 : ℝ) ^ (-h_fin ((⟨ι.1, starRingAut.trans ι.2⟩ : PrimePadicIso).placeBelow F))) ≤
          ‖ι.2 (inner ℂ (s • (X ι).trivialLift) Ξ')‖) :
    HeightLe (C_flat + c₂ + 2 * c₃ + B_err -
        LValueData.perPlaceDirectionAmount μ κ P_κ -
        LValueData.perPlaceRemainder μ X₁.rowLength κ)
      fun ι ↦
        ((∏ i : X₁.TwistIndex, (X₁.twistPlace i).q : ℕ) ^ (card n - 1) : ℂ) *
          X₁.u1Char⁻¹.L X₁.places k / (X ι).u1Char⁻¹.L (X ι).places k := by
  refine (LValueData.heightLe_L_div_of_conjugate_tests F X₁ X h_rank hk h_rows h_chosen s P_test
    h₁ h₂ hρ h₃ hc₀_ne hc₀_le h_bud h_test h_test_conj).mono ?_ (fun _ ↦ le_rfl)
  simp only [LValueData.perPlaceDirectionAmount, LValueData.perPlaceRemainder]
  linarith

/-- Let `θ ι` be `m`-fold twists (characters of weight zero whose first `m` powers are ramified at
every place of the modulus), one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. Let them form a
regular family (`IsRegularFamily`): the modulus is prime to `l`, the inverse ratios of `L`-values of
ramified pairs have height at most the second cut-off `x₁ = D.x₁`, and the logarithmic denominators
of projections to lifts add up over `l` to at most `denominatorBudget`. Let `p = (ν, z)` be a main
pair for `j` (`IsMainPair`) and `p.ratio ϑ = |L(z, (ν ϑ)⁻¹)| / |L(z, ν⁻¹)|`, without the Euler
factors at the level. Then the family over `ι` of the inverse ratios at `ϑ = (θ ι) ^ j` has height
(`New.HeightLe`) at most `β - h_dir + o(β)` (R9 eq. (14), fitting inside
`6 denominatorBudget - directionAmount`). Here `denominatorBudget = f a log³ b / (m k)`. -/
theorem heightLe_inv_ratio (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp D.sourceProfile) (h_div : P.HasStandardDataIntegrality D.src)
    {S : ∀ P : Parameters kBase, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P)
    {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.IsRegularFamily θ) (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j) :
    HeightLe (D.denominatorBudget +
        (D.x ^ 33 + 8 * D.f + 2 * D.x₁ + 2 * (D.denominatorBudget / D.logB + 3 * D.x ^ 34)) -
        D.directionAmount -
        ∑ τ : D.Φ, (D.jetSize (p.negWeight τ - p.z) - D.jetSize (D.weight τ)))
      fun ι : PrimePadicIso ↦ (p.ratio ((θ ι).powTwist j))⁻¹ := by
  -- Specialise Contract #4's general-CM `LValueData.heightLe_L_div_of_conjugate_tests`.
  have h_large : 10000 ≤ D.m := D.ten_thousand_le_m
  have h_rank : p.HasLiftRank (RankOneIndex p.z) := hp.hasLiftRank
  have h_tame (w : FinPlace D.E) (hw : w ∉ D.finite_isChosen.toFinset) : D.chiMLocal w = 1 :=
    D.chiMLocal_eq_one_of_not_isChosen (by simpa using hw)
  have h_four_le : card (Fin 4) ≤ D.t := (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  obtain ⟨q₂, hχ₂, hq₂⟩ := D.exists_hasEmptyRow (Fin 4) (by simp) h_four_le (by simp)
    ⟨(D.chiM, D.chiMLocal), D.chiM_hasWeight, h_tame⟩
  have h_ram : q₂.IsRamified := by
    simpa [CriticalPair.IsRamified, hχ₂] using
      D.chiMLocal_zpow_ne_one_iff_isChosen 1 one_ne_zero (by omega)
  obtain ⟨F_w, hF_w, c₀, a_c, h_fin, hc₀_ne, hc₀_le, h_bud_c, h_test⟩ :=
    exists_isTestForm_le_norm_inner_trivialLift h_vac h_conj h_div h_lw hsrc hp hq₂
  obtain ⟨γ, hγ⟩ := hθ.exists_denominator_bound j
  let s : ℂ := P.vacuumScale D.towerExp ^ card (RankOneIndex p.z) *
    ∏ τ : D.Φ, D.periodProfile τ ^ (p.negWeight τ - p.z)
  let ρ (ι : PrimePadicIso) : ℂ := q₂.ratio ((θ ι).powTwist j)
  have h_le_t : card (RankOneIndex p.z) ≤ D.t := by
    rw [h_rank.1]
    linarith [hp.z_mem.2, D.t_eq_five_mul_r]
  let μ_D : NumberField.InfinitePlace D.E → ℝ := fun _ ↦ log (D.M / P.bigOmega D.towerExp)
  let P_κ : ℝ := ∑ τ : D.Φ, D.primeSum (D.weight τ) τ
  have h₁ : HeightLe ((D.x ^ 33 + 8 * D.f) -
      LValueData.perPlaceJetSize μ_D (lValueData h_rank .one).rowLength)
      fun _ : PrimePadicIso ↦ (‖s • (lValueData h_rank .one).trivialLift‖ : ℂ) ^ 2 := by
    simpa only [LValueData.perPlaceJetSize, μ_D, Data.jetSize, Data.periodProfile,
      Data.sourceProfile, s] using
      heightLe_norm_trivialLift_sq (D.src.ne_zero D.towerExp) h_conj h_div h_rank h_le_t
  have h_cm := LValueData.heightLe_L_div_of_perPlaceWitness F_w (lValueData h_rank .one)
    (fun ι ↦ lValueData h_rank ((θ ι).powTwist j)) h_rank.1.symm h_rank.2
    (fun _ ↦ rfl) (fun _ ↦ rfl) s
    (fun ι Ξ ↦ (lValueData h_rank ((θ ι).powTwist j)).descentPair.IsTestForm ι.1 Ξ)
    μ_D D.weight P_κ
    (ρ := ρ) (c₀ := c₀) (a_c := a_c) (h_fin := h_fin)
    h₁
    (fun Ξ Ξ' hΞ hΞ' ↦ .of_le hγ.sum_le fun ι ↦ (hγ.hasDenominatorsLe ι).mainPair p hp (hΞ ι) (hΞ' ι))
    (fun ι ↦ q₂.ratio_ne_zero ((θ ι).powTwist j) 1)
    (hθ.height_le j q₂ 1 h_ram)
    hc₀_ne hc₀_le h_bud_c
    (fun ι ↦ h_test ι ((θ ι).powTwist j) (hθ.coprime ι))
    (fun ι ↦ by
      obtain ⟨Ξ', hΞ', h_le'⟩ := h_test ⟨ι.1, starRingAut.trans ι.2⟩ ((θ ι).powTwist j) (hθ.coprime ι)
      refine ⟨Ξ', hΞ', ?_⟩
      have h_lhs : (starRingAut.trans ι.2) (c₀ * q₂.ratio ((θ ι).powTwist j)) =
          ι.2 (star c₀ * ρ ι) := by
        change ι.2 (star (c₀ * q₂.ratio ((θ ι).powTwist j))) = _
        rw [star_mul, star_ratio, mul_comm]
      have h_rhs :
          (starRingAut.trans ι.2) (inner ℂ Ξ' (CriticalPair.trivialLift h_rank ((θ ι).powTwist j))) =
            ι.2 (inner ℂ (s • (lValueData h_rank ((θ ι).powTwist j)).trivialLift) Ξ') :=
        congrArg ι.2 (inner_conj_symm (s • (lValueData h_rank ((θ ι).powTwist j)).trivialLift) Ξ')
      rwa [h_lhs, h_rhs] at h_le')
  refine h_cm.mono ?_ fun ι ↦ le_of_eq (congrArg (‖ι.2 ·‖) ?_)
  · have h_dir : LValueData.perPlaceDirectionAmount μ_D D.weight P_κ = D.directionAmount := by
      simp [LValueData.perPlaceDirectionAmount, LValueData.perPlaceJetSize, μ_D, P_κ,
        directionAmount, jetSize, Finset.sum_sub_distrib]
    have h_rem : LValueData.perPlaceRemainder μ_D (lValueData h_rank .one).rowLength D.weight =
        ∑ τ : D.Φ, (D.jetSize (p.negWeight τ - p.z) - D.jetSize (D.weight τ)) := by
      simp [LValueData.perPlaceRemainder, LValueData.perPlaceJetSize, μ_D, jetSize,
        Finset.sum_sub_distrib]
    rw [h_dir, h_rem]
    linarith
  · -- Identify `L(z, X₁) / L(z, X ι)` with `(p.ratio ((θ ι).powTwist j))⁻¹`.
    obtain ⟨A, hA_ne, hA⟩ := exists_ne_zero_algPart_eq_mul_L h_rank
    have h_ratio_eq : p.ratio ((θ ι).powTwist j) =
        (lValueData h_rank ((θ ι).powTwist j)).u1Char⁻¹.L
            (lValueData h_rank ((θ ι).powTwist j)).places p.z /
          (lValueData h_rank .one).u1Char⁻¹.L (lValueData h_rank .one).places p.z := by
      have h1 : (lValueData h_rank .one).places = {w | D.IsChosen w} := by
        simp [levelPlaces, range_chosenPlace, toAutChar_one_and_toTwist_one_and_Q_one]
      have h2 : (lValueData h_rank ((θ ι).powTwist j)).places =
          {w | D.IsChosen w} ∪ ((θ ι).powTwist j).Q := by
        simp [levelPlaces, range_chosenPlace]
      rw [ratio_eq_algPart_div h_rank, hA, hA, mul_div_mul_left _ _ hA_ne, h1, h2,
        ← L_inv_mul, ← L_inv_mul]
      simp [toAutChar_one_and_toTwist_one_and_Q_one]
    have h_one_twist : IsEmpty (lValueData h_rank .one).TwistIndex := ⟨nofun⟩
    rw [h_ratio_eq, inv_div, prod_of_isEmpty, Nat.cast_one, one_pow, one_mul]

/-- Let `1 ≤ j ≤ m`, and let `exchangePair j none = (ν_j, z_*)` be the pair made from the character
of the `j`-th lift, of tame part `D.chiMLocal ^ j`, at the point
`z_* = mainPairPoint = 7 (m / 2) + k / 2`, where `m = D.m` and `k = D.r + 1 - m`. For
`7 (m / 2) < z ≤ z_*` the pair `lowerPoint z = (ν_j, z)` is a main pair for `j`. -/
lemma isMainPair_lowerPoint_exchangePair_none (j : D.LiftIndex) {z : ℕ}
    (hz : z ∈ Ioc (7 * (D.m / 2)) D.mainPairPoint) :
      ((exchangePair j none).lowerPoint z).IsMainPair j := by
  set p : D.CriticalPair := (exchangePair j none).lowerPoint z
  have hz_mem : z ∈ Set.Ioc D.m D.r := by grind [mainPairPoint, ten_thousand_le_m]
  have h_point : p.z = z := by
    change 1 ⊔ z ⊓ D.mainPairPoint = z
    grind
  have h_card : card (RankOneIndex p.z) = 20 + (2 * p.z - 20) := by simp
  have h_weight (v : D.Φ) : p.negWeight v = D.liftWeight j v - (j + (D.t - 11 * D.m - 1) / 2) := rfl
  exact
    { hasLiftRank := by grind [ten_thousand_le_m]
      z_mem := by rwa [h_point]
      j_mem := j.2
      tamePart_eq := rfl
      negWeight_le v := by grind [ten_thousand_le_m]
      le_negWeight v := by grind [ten_thousand_le_m] }

/-- For every `z`, the pair `(exchangePair j i).lowerPoint z`, which has the same character as
`exchangePair j i`, is ramified: its tame part is non-trivial exactly at the chosen places. -/
lemma isRamified_lowerPoint_exchangePair (j : D.LiftIndex) (i : Option ℤˣ) (z : ℕ) :
    ((exchangePair j i).lowerPoint z).IsRamified := by
  obtain ⟨hj_pos : 1 ≤ j.val, hj_le : j.val ≤ D.m⟩ := j.2
  cases i with
  | none => exact chiMLocal_zpow_ne_one_iff_isChosen j (by omega) (by omega)
  | some s =>
    have h_abs : ((s : ℤ) * j).natAbs = j := by simp [Int.natAbs_mul]
    exact chiMLocal_zpow_ne_one_iff_isChosen (s * j) (by omega) (by omega)

/-- The Hecke value `heckeValueProd j ϑ` is the product, over the three pairs
`(ν_i, z_i) = exchangePair j i` for `i = none, 1, -1`, of `∏_{w ∈ S} q_w ^ (z_i ^ 2) ∏_{1 ≤ z ≤ z_i}
|L^S(z, (ν_i ϑ ^ s_i)⁻¹)|²`. Here `s_i = i.getD 1` is a sign, and `S` consists of the chosen places
and the places `ϑ.Q` of the twist `ϑ`. It equals the untwisted value `heckeValueProd j 1`, times
`ϑ.normQ ^ ∑ z_i ^ 2` (the product of the norms of the places of `ϑ.Q`), times the square of the
product of the ratios `ratio ϑ s_i = |L(z, (ν_i ϑ ^ s_i)⁻¹)| / |L(z, ν_i⁻¹)|`. These ratios are
taken for the pairs `lowerPoint z = (ν_i, z)` with `1 ≤ z ≤ z_i`. -/
lemma heckeValueProd_eq_mul_prod_ratio_sq (j : D.LiftIndex) (ϑ : D.Twist) :
    heckeValueProd j ϑ = ϑ.normQ ^ (∑ i : Option ℤˣ, (exchangePair j i).z ^ 2) *
      (∏ i : Option ℤˣ, ∏ z ∈ Icc 1 (exchangePair j i).z,
        ((exchangePair j i).lowerPoint z).ratio ϑ (i.getD 1)) ^ 2 * heckeValueProd j 1 := by
  have h_one : heckeValueProd j 1 = ∏ i : Option ℤˣ,
      (lValueProd {w : FinPlace D.E | D.IsChosen w} (exchangePair j i).character⁻¹
        (exchangePair j i).z : ℂ) := by
    simp [heckeValueProd, toAutChar_one_and_toTwist_one_and_Q_one]
  rw [h_one, heckeValueProd]
  simp only [lValueProd_eq_mul_prod_ratio_sq, prod_mul_distrib, prod_pow_eq_pow_sum, ← prod_pow]
  ring

/-- Let `heckeValueProd j ϑ` be the product of the squared `L`-values at `1 ≤ z ≤ z_i` of the three
pairs `(ν_i, z_i) = exchangePair j i`, twisted by `ϑ` or its inverse, with powers of the norms of
the omitted places. It is the untwisted value times a power `e` of the norm `ϑ.normQ` of the modulus
of `ϑ` and the square of a product of ratios `(ν, z).ratio ϑ s = |L(z, (ν ϑ ^ s)⁻¹)| / |L(z, ν⁻¹)|`.
Of these `k / 2` belong to main pairs `p a` for `j` (`IsMainPair`), with `s = 1`, and `5 m` to
ramified pairs `q b`, with signs `s b`. Here `m = D.m` is the number of lifts and `k = D.r + 1 - m`.
The exponent, the pairs and the signs do not depend on `ϑ`. -/
lemma exists_heckeValueProd_eq_mul_prod_ratio (j : D.LiftIndex) :
    ∃ (e : ℕ) (A : Finset ℕ) (B : Finset (Σ _ : Option ℤˣ, ℕ)) (p : ℕ → D.CriticalPair)
      (q : (Σ _ : Option ℤˣ, ℕ) → D.CriticalPair) (s : (Σ _ : Option ℤˣ, ℕ) → ℤˣ),
      2 * #A = D.k ∧
      #B = 5 * D.m ∧
      (∀ a ∈ A, (p a).IsMainPair j) ∧
      (∀ b : Σ _ : Option ℤˣ, ℕ, (q b).IsRamified) ∧
      ∀ ϑ : D.Twist, heckeValueProd j ϑ = ϑ.normQ ^ e *
        ((∏ a ∈ A, (p a).ratio ϑ) * ∏ b ∈ B, (q b).ratio ϑ (s b)) ^ 2 * heckeValueProd j 1 := by
  -- The factors of `exchangePair j none` with `7 (m / 2) < z ≤ mainPairPoint` are main pairs; `B`
  -- indexes the remaining factors.
  let B : Finset (Σ _ : Option ℤˣ, ℕ) :=
    univ.sigma fun i ↦ Ioc 0 (i.elim (7 * (D.m / 2)) D.signPoint)
  refine ⟨∑ i, (exchangePair j i).z ^ 2, Ioc (7 * (D.m / 2)) D.mainPairPoint, B,
    (exchangePair j none).lowerPoint, fun ⟨i, z⟩ ↦ (exchangePair j i).lowerPoint z, fun ⟨i, _⟩ ↦
      i.getD 1,
    ?_, ?_, fun z ↦ isMainPair_lowerPoint_exchangePair_none j,
    fun ⟨i, z⟩ ↦ isRamified_lowerPoint_exchangePair j i z, fun ϑ ↦ ?_⟩
  · simp [mainPairPoint, Nat.mul_div_cancel' D.k_even.two_dvd]
  · have h_card : #B = 7 * (D.m / 2) + (D.m + D.m / 2) := by simp [B, signPoint]
    obtain ⟨m', hm' : D.m = m' + m'⟩ := D.m_even
    omega
  · -- The two products together run over `1 ≤ z ≤ (exchangePair j i).z` for the three `i`.
    have range_eq (i : Option ℤˣ) :
        Icc 1 (exchangePair j i).z = Ioc 0 (i.elim D.mainPairPoint D.signPoint) := by
      cases i <;> rfl
    rw [heckeValueProd_eq_mul_prod_ratio_sq]
    congr 3
    simp only [B, Finset.prod_sigma, range_eq, mainPairPoint, Fintype.prod_option, Option.elim,
      Option.getD, ← prod_Ioc_consecutive _ zero_le le_self_add]
    ring

/-- Let `θ ι` be `m`-fold twists, one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. Let them
form a regular family (`IsRegularFamily`): the modulus is prime to `l`, the inverse ratios of
`L`-values of ramified pairs have height at most the second cut-off `x₁ = D.x₁`, and the logarithmic
denominators of projections to lifts add up over `l` to at most `denominatorBudget`. Let
`1 ≤ j ≤ m`, and let `heckeValueProd j ϑ` be the product of the Hecke values `lValueProd` of the
three pairs `exchangePair j i`, twisted by `ϑ` or its inverse: the pair made from the character of
the `j`-th lift, and two flat pairs of tame parts `D.chiMLocal ^ (± j)` at the points `m` and
`m / 2`. Then the family over `ι` of the inverse ratios of its value at `(θ ι) ^ j` to its value at
`1` has height (`New.HeightLe`) at most `10 m x₁ + k (β + o(β) - directionAmount)` (R9 eq. (14),
fitting inside `10 m x₁ + k (6 denominatorBudget - directionAmount)`). -/
theorem heightLe_inv_heckeValueProd_div (h_vac : P.HasIntegralVacuum)
    (h_conj : ERH.HasConjugateDatum P D.towerExp D.sourceProfile) (h_div : P.HasStandardDataIntegrality D.src)
    {S : ∀ P : Parameters kBase, P.SourceProfile} (h_lw : ERH.LowerWitness S) (hsrc : D.src = S P)
    {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.IsRegularFamily θ) (j : D.LiftIndex) :
    HeightLe (10 * D.m * D.x₁ + D.k * (D.denominatorBudget +
        (D.x ^ 33 + 8 * D.f + 2 * D.x₁ + 2 * (D.denominatorBudget / D.logB + 3 * D.x ^ 34)) -
        D.directionAmount))
      fun ι : PrimePadicIso ↦ (heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1)⁻¹ := by
  -- A main pair costs `β - h_dir + o(β)` (R9 eq. (14)), and a ramified pair costs `x₁`.
  obtain ⟨e, A, B, p, q, s, hA : 2 * #A = D.k, hB : #B = 5 * D.m,
      h_main : ∀ a ∈ A, (p a).IsMainPair j, h_ram : ∀ b, (q b).IsRamified, h_eq⟩ :=
    exists_heckeValueProd_eq_mul_prod_ratio j
  have h_height_main :
      HeightLe (∑ _a ∈ A, (D.denominatorBudget +
          (D.x ^ 33 + 8 * D.f + 2 * D.x₁ + 2 * (D.denominatorBudget / D.logB + 3 * D.x ^ 34)) -
          D.directionAmount))
        (∏ a ∈ A, fun ι ↦ ((p a).ratio ((θ ι).powTwist j))⁻¹) :=
    HeightLe.prod fun a ha ↦ (heightLe_inv_ratio h_vac h_conj h_div h_lw hsrc hθ j _ (h_main a ha)).mono (by
      have h_rem : 0 ≤ ∑ τ : D.Φ, (D.jetSize ((p a).negWeight τ - (p a).z) -
          D.jetSize (D.weight τ)) := by
        simpa [LValueData.perPlaceRemainder, LValueData.perPlaceJetSize, jetSize,
          Finset.sum_sub_distrib] using
          LValueData.perPlaceRemainder_nonneg (E := D.E)
            (μ := fun _ ↦ log (D.M / P.bigOmega D.towerExp))
            (l := fun τ ↦ (p a).negWeight τ - (p a).z) (κ := D.weight)
            (fun τ ↦ Nat.cast_le.1 ((h_main a ha).negWeight_sub_z_mem_Icc τ).1)
            (fun _ ↦ (mul_nonneg (by norm_num) (HasLogBound.pos D).le).trans
              D.log_M_div_bigOmega_mem_Icc.1)
      linarith) fun _ ↦ le_rfl
  have h_height_ram : HeightLe (∑ _b ∈ B, D.x₁)
      (∏ b ∈ B, fun ι ↦ ((q b).ratio ((θ ι).powTwist j) (s b))⁻¹) :=
    HeightLe.prod fun b _ ↦ hθ.height_le j _ _ (h_ram b)
  refine hθ.heightLe_of_eq_zpow_mul ((h_height_main.mul h_height_ram).pow 2) (le_of_eq ?_)
    fun ι h_ne ↦ ⟨-e, ?_⟩
  · simp [← hA, hB]
    ring
  · have h_one : heckeValueProd j 1 ≠ 0 := fun h ↦ h_ne (by simp [h])
    rw [h_eq, mul_div_cancel_right₀ _ h_one,
      show ((θ ι).powTwist j).normQ = (θ ι).normQ from rfl]
    simp [mul_pow, mul_comm]

end New.Data

end
