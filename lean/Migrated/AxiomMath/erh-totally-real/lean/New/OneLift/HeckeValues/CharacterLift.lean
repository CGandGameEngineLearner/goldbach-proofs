import Lib.General.Algebra.IntegralPowerSeries
import Lib.General.Algebra.LevelModulus
import Lib.Weil.CompactLift.DefiniteThetaLift
import Lib.Weil.DualPair.GaloisLawTo
import New.Determinant.Norms.VectorKernel

/-!
# The lift of a character from U(1): kernel, descent and Galois conjugates

Let `χ` be a character of `U(1)` over the adeles. Its lift is the algebraic form `φ` on the standard
definite space `V` of rank `card n` that is the sum, over the classes of `U(1)` at the level of
the chosen places, of the theta kernel formed with `χ` and the block datum. It is a multiple of the
theta lift of the constant function `1`. This file defines `φ`, computes its inner products through
the descent from `V` to the line, and shows that a Galois conjugate of `φ` is, up to simple factors,
the lift of the conjugate character.

## Main definitions and results

* `New.LValueData`: the chosen places and the places of the twist, the row lengths `rowLength τ`
  and the character `u1Char` of `U(1)`. `New.LValueData.descentPair` is the descent datum
  (`New.DescentPair`) whose source `W` is the definite line and whose weight has one row of length
  `rowLength τ` at `τ`.
* `New.LValueData.kernelForm`: the theta kernel at a finite point `g` of `U(1)`, as a form on `V`;
  the lift `New.LValueData.trivialLift` is its class sum over `U(1)`.
* `New.LValueData.theta_pairThetaKernel_omega_fockDatum`: the pairings of the kernel with vectors of
  the weight are theta values of Fock vectors.
* `New.LValueData.normalizedDescent_eq_inner_kernelForm`, `New.LValueData.inner_trivialLift`: the
  descent `New.DescentPair.normalizedDescent` of a form is its inner product with the kernel, so the
  inner product with the lift is the class sum of the descent.
* `New.DescentPair.heckePolyOnForms_liftHeckeRoot_eq_zero`: the Hecke polynomial
  `New.DescentPair.heckePolyOnForms`, evaluated at the number `New.DescentPair.liftHeckeRoot`,
  annihilates every form with the Hecke polynomials of a lift
  (`New.DescentPair.HasLiftHeckePolynomial`).
* `New.LValueData.map_trivialLift`: the Galois conjugates of the lift.

Notions from other files:

* `New.DescentPair`: a descent datum, that is places, a hermitian space `W` of rank less than
  `card n`, two weights and a character; `New.DescentPair.FormV` is the space of algebraic forms on
  `V` of its weight and level, and `New.DescentPair.blockDatum` is the block datum on `Hom(W, V)`
  times the vacuum.
* `Gf E n`, `stdLevel E n`: the finite adelic points of the unitary group of `V` and their integral
  subgroup; `levelOf w H` is the level of elements of `stdLevel` that reduce into `H` at the places
  `w`.
* `classSum Γ K f`: the weighted sum of `f` over `Γ \ G / K`; `stdClassSum` takes `Γ` rational.
* `schurJet κ`: the jets of a power series along the Schur matrix of the weight `κ`.

## Relation to the literature

Known; see `Lib.SiegelWeil.RallisInner.SharpData` for sources.

The sections "The lift and the descent" and "The parameter of the line and a Hecke operator" set
up, for the data `New.LValueData`, steps of the known expression of critical Hecke L-values of CM
fields as squared norms of theta lifts from U(1).
-/

noncomputable section

namespace New

open NumberField (InfinitePlace)

/-!
## The lift and the descent

The lemmas `New.LevelPlaces.LevelForm.inner_eq_petersson` and
`New.LValueData.hookNumber_eq_prod_factorial` give constants in the norm of the lift.
-/

section CharacterLift

open «GL» MvPolynomial Matrix Fintype Space Exchange Rows DescentPair

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- On a standard space `V` with signs `s`, let `l` be twice the Harish-Chandra parameter of the
weight `(κ, e)`. Let the residue group `H` be a group of families of invertible matrices over the
residue fields at the places `placeAt i`, for `i` in the index set `ChosenIndex ⊕ TwistIndex` of
the chosen places and the places of the twist; the level `levelOf S.placeAt H` is the group of
elements of `stdLevel E n`, the stabilizer of the standard lattice in the finite adelic unitary
group, that reduce into `H`. Let `φ`, `φ'` be algebraic forms of weight `(κ, e)` on which the level
acts by `χ`. Their inner product is the weighted sum, over the double cosets of the rational points
and the level, of the Gram pairings of their values. It equals the index of the level in
`stdLevel E n`, times the dimension `card (WeylIndex n κ)` of the weight, times the Petersson
product of `ofAlgForm l s φ` and `ofAlgForm l s φ'`, the functions on the adelic unitary group that
belong to the forms. -/
lemma LevelPlaces.LevelForm.inner_eq_petersson {s : n → ℤˣ} (V : Space E n s)
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n → ℤ} [V.IsStd] (h_param : IsHCParam κ e l)
    {S : LevelPlaces E}
    {H : Subgroup ((i : S.ChosenIndex ⊕ S.TwistIndex) → GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
    (φ φ' : S.LevelForm H χ κ e) :
    inner ℂ φ φ' =
      (levelOf S.placeAt H).relIndex (stdLevel E n) * card (WeylIndex n κ) *
        V.petersson (ofAlgForm l s φ.val) (ofAlgForm l s φ'.val) := by
  -- The inner product is the class sum of the Gram pairings at the level; the character factors
  -- through a finite group.
  rw [show inner ℂ φ φ' = classSum stdRatPoints (levelOf S.placeAt H)
      fun g : Gf E n ↦ gramForm (φ.val.val g) (φ'.val.val g) from
    innerAt_eq_stdClassSum (RingEquiv.refl ℂ) φ φ']
  exact V.classSum_gramForm_eq_mul_petersson h_param _ (χ.comp (levelOf.reduction S.placeAt H))
    (fun _ ↦ χ.isOfFinOrder (isMulTorsion_of_finite _)) φ.prop φ'.prop

variable [WeilData E]

/-- The one-point type `Unit` embeds in every non-empty type. -/
lemma nonempty_unit_embedding {α : Type} [h : Nonempty α] : Nonempty (Unit ↪ α) :=
  h.map Function.Embedding.punit

/-- For non-empty `n`, an arbitrary embedding of the one-point type `Unit` into `n`, that is, an
arbitrary index. -/
def arbitraryIndexEmbedding [h : Nonempty n] : Unit ↪ n := (nonempty_unit_embedding (h := h)).some

/-! ### The data and the theta kernel -/

variable (E n) in
/-- Data for a lift from `U(1)` to the definite unitary group of rank `card n > 1`: two finite
families of finite places (`New.LevelPlaces`), the chosen places, which give the level, and the
places of the twist; row lengths `rowLength τ`; and a character of weight
`-(rowLength τ + ⌊card n / 2⌋)` whose tame part is trivial off these places. -/
structure LValueData extends LevelPlaces E where
  /-- The length of the one row of the weight at `τ`; it is the order of the derivatives taken. -/
  rowLength : NumberField.InfinitePlace E → ℕ
  /-- The character of `U(1)` over the adeles that enters the lift. -/
  u1Char : AutChar E
  /-- The tame part of `u1Char`: a character of the residue field at each finite place. -/
  tamePart : (w : FinPlace E) → MulChar (ResField w) ℂ
  /-- `u1Char` has weight `-(rowLength τ + ⌊card n / 2⌋)` at `τ` and tame part `tamePart`. -/
  hasWeight : u1Char.HasWeight (fun τ : NumberField.InfinitePlace E ↦
    -(rowLength τ + card n / 2 : ℕ)) tamePart
  /-- The rank `card n` is at least `2`. -/
  one_lt_card : 1 < card n
  /-- The tame part is trivial off `toLevelPlaces.places`, the places of the two families. -/
  unramified : ∀ w ∉ toLevelPlaces.places, tamePart w = 1

namespace LValueData

section Definitions

variable (X : LValueData E n)

/-- The descent datum (`New.DescentPair`) attached to `X`: the source `W` is the standard definite
line, and the weight has one row of length `rowLength τ` at each `τ`. -/
abbrev descentPair : DescentPair E Unit n :=
  DescentPair.mk X.toLevelPlaces (signs := 1) (W := stdSpace E Unit)
    (incl := arbitraryIndexEmbedding (h := card_pos_iff.1 X.one_lt_card.le)) (numbering := 0)
    (colsPlus := fun τ ↦ Pi.single 1 (X.rowLength τ)) (colsMinus := 0) (u1Char := X.u1Char)
    (weight := fun τ ↦ -(X.rowLength τ + card n / 2 : ℕ)) (tamePart := X.tamePart)
      (hasWeight := X.hasWeight)
    (tame_eq_one := X.unramified) (rank_lt := X.one_lt_card)

section

omit [WeilData E]

omit [DecidableEq n] in
/-- At the place `τ` the weight `colsPlus` of `X.descentPair` has `rowLength τ` columns of height
one and no column of any other height. -/
lemma descentPair_colsPlus_apply (τ : NumberField.InfinitePlace E) (k : ℕ) :
    X.descentPair.colsPlus τ k = if k = 1 then X.rowLength τ else 0 :=
      Pi.single_apply 1 (X.rowLength τ) k

/-- The vector of derivatives, for the one-row weight of `X` and with variables scaled by `c`, of
the theta function of the datum `ω(g, h) f`, for a finite point `(g, h)` of `U(1) × U(n)`. -/
def kernelValue (c : ℂ) (f : 𝒮 (X.descentPair.W.hom (stdSpace E n))) (g : Gf E Unit) (h : Gf E n) :
    WeylIndexFamily (fun _ : NumberField.InfinitePlace E ↦ n) X.descentPair.columnCount → ℂ :=
  schurJet X.descentPair.columnCount (jetSeries (X.descentPair.W.hom (stdSpace E n)) c
    (X.descentPair.pairThetaKernel.ω ((1, g), 1, h) f)) *ᵥ 1

omit [DecidableEq n] in
/-- The weight `X.descentPair.columnCount` with exponent `0` in rank `1` goes up to rank `card n`
along the exponent `-rowLength τ` (`New.IsLiftWeight`): it has no column of height strictly between
`1` and `card n`, `1 < card n`, and its `rowLength τ` columns of height `1` make up the difference
of the two exponents. -/
lemma isLiftWeight : IsLiftWeight Unit n X.descentPair.columnCount (-X.rowLength ·) 0 := by
  have h_one_lt : 1 < card n := X.one_lt_card
  refine ⟨?_, by simpa using h_one_lt, ?_⟩
  · simp_all [FitsRanks, le_of_lt, ne_of_gt]
  · simp [funext_iff, DescentPair.columnCount, mixedWeight]

/-- The character `X.descentPair.charW`, the power of the splitting character of the Weil
representation whose exponent is the number of negative signs of the source, has trivial tame part
and weight `X.descentPair.detExp`, the exponent of the determinant in the weight on `V`. The source
is definite and the weight has no `colsMinus`, so both exponents are `0`. -/
instance charW_hasWeight : X.descentPair.charW.HasWeight X.descentPair.detExp 1 :=
  (WeilData.hasWeight_upsilonU1_pow _).of_weight_eq (by simp [funext_iff])

/-- The character `X.descentPair.charV`, which is `X.u1Char` times the power `⌊card n / 2⌋` of
`WeilData.upsilonU1`, has weight `-rowLength τ` at each infinite place `τ` and tame part
`X.tamePart`. -/
instance charV_hasWeight : X.descentPair.charV.HasWeight (-X.rowLength ·) X.tamePart :=
  X.hasWeight.hasWeight_rankTwist.of_weight_eq (by simp)

/-- The theta kernel `New.thetaKernel` between the standard spaces of ranks `1` and `card n`, for
the weight and the characters of `X`, with derivatives scaled by `1`. As a `New.Kernel` it is an
action of the finite points of both groups on Schwartz functions, with a jet map to vectors of the
weight, of exponent `0` in rank `1` and `detExp` in rank `card n`. The subgroup `⊤` is the level
at which its lifts would integrate. -/
abbrev liftKernel :
    Kernel Unit n X.descentPair.columnCount 0 X.descentPair.detExp ⊤
      ↥((stdSpace E Unit).hom (stdSpace E n)).finitePart :=
  thetaKernel X.isLiftWeight (fun _ ↦ 1) X.charW_hasWeight X.charV_hasWeight ⊤

omit [DecidableEq n] in
/-- Every point `x` of the archimedean unitary group `GInf E X.descentPair.signs` of the definite
line acts trivially: `conjWeylRep` of the weight `X.descentPair.columnCount` with exponent `0` sends
`x` to `1`. -/
@[simp]
lemma conjWeylRep_eq_one (x : GInf E X.descentPair.signs) :
    conjWeylRep X.descentPair.columnCount 0 x = 1 := by
  simp_all [conjWeylRep, schur_eq_one, weylRep]

end

/-! ### The kernel as a form on `V`, and the lift -/

/-- For a finite point `g` of `U(1)`, the function `h ↦ X.kernelValue 1 f g h` as an algebraic
form on the standard space `V` of rank `card n`. Here `f = X.descentPair.blockDatum` is the block
datum at the places of `X` times the vacuum. -/
def kernelForm (g : Gf E Unit) : X.descentPair.FormV :=
  -- The level acts through its character, by the law `DescentPair.omega_blockDatum_eq_smul`; so the
  -- function is smooth.
  have h_level (k : X.descentPair.levelGroup) :
      rightRegular ℂ (Gf E n) _ k.1 (X.kernelValue 1 X.descentPair.blockDatum g) =
        X.descentPair.residueLevelChar.comp (levelOf.reduction ..) k •
          X.kernelValue 1 X.descentPair.blockDatum g := by
    ext h' i
    have h_omega : X.descentPair.pairThetaKernel.ω ((1, 1), 1, k.val) X.descentPair.blockDatum.val =
        X.descentPair.residueLevelChar.comp (levelOf.reduction ..) k •
          X.descentPair.blockDatum.val := by
      simpa using X.descentPair.omega_blockDatum_eq_smul 1 ⟨k, levelOf_le_stdLevel k.2⟩
        (levelOf.reduction _ _ k) (by simp [levelOf.reduction]; rfl)
    -- The jets are linear in the datum, and `ω` is multiplicative.
    simpa [kernelValue, rep_apply_apply, smul_mulVec] using
      congr_fun (congr_fun (congr_arg (X.kernelValue 1 · g) h_omega) h') i
  -- Equivariance under the rational points of `V` is that of the theta kernel.
  ⟨⟨X.kernelValue 1 X.descentPair.blockDatum g,
    mem_smoothFunctions_of_eigen _ isOpen_levelOf h_level,
      fun γ h ↦ by simpa [Kernel.omega_omega] using!
        X.liftKernel.equivariant 1 γ (X.liftKernel.ω (g, h) X.descentPair.blockDatum) 1⟩,
    fun k ↦ Subtype.ext (h_level k)⟩

/-- The principal level of the finite adelic U(1) at the places `chosenPlace`: integral elements
that reduce to 1 at each of these places. -/
abbrev chosenLevel : Subgroup (Gf E Unit) := levelOf (n := Unit) X.chosenPlace ⊥

/-- The lift of the character of `X`: the class sum of the kernel `New.LValueData.kernelForm` over
`U(1)` at the principal level at the chosen places. It is a multiple of the theta lift of the
constant function `1`. -/
def trivialLift : X.descentPair.FormV := stdClassSum X.chosenLevel X.kernelForm

end Definitions

/-- Let `X` be data for a lift from `U(1)`. The theta kernel `X.kernelForm` is a function from the
finite adelic points `g` of `U(1)` to algebraic forms on the definite space of rank `card n`. It is
invariant under rational points on the left and, on the right, under `X.chosenLevel`, the integral
points that reduce to `1` at the places `X.chosenPlace`, one of the two finite families of places
in `X`. -/
lemma kernelForm_invariant (X : LValueData E n) :
    stdRatPoints.FixesLeft X.kernelForm ∧ X.chosenLevel ≤ rightStabilizer X.kernelForm := by
  constructor
  · -- Left invariance is the equivariance of the theta kernel; `U(1)` acts trivially on the weight.
    rintro _ ⟨γ, hγ⟩ g
    refine Subtype.ext (Subtype.ext (funext fun h ↦ ?_))
    simpa [kernelForm, hγ, weightRep, Kernel.omega_omega] using!
      X.liftKernel.equivariant γ 1 (X.liftKernel.ω (g, h) X.descentPair.blockDatum) 1
  · -- By `omega_blockDatum_eq_smul` at `(k, 1)`, `k` multiplies `blockDatum` by a character of its
    -- reduction at the places `chosenPlace`, and that is `1`.
    rintro _ ⟨k, hk : stdLevel.reduceFamily _ k = 1, rfl⟩ g
    refine Subtype.ext (Subtype.ext (funext fun h ↦ ?_))
    have h_omega : X.descentPair.pairThetaKernel.ω ((1, k.val), 1, 1) X.descentPair.blockDatum.val =
        X.descentPair.blockDatum.val := by
      simpa [hk] using X.descentPair.omega_blockDatum_eq_smul k 1 1 (by simp [hk])
    simpa [kernelForm, kernelValue, rep_apply_apply] using
      congr_fun (congr_arg (X.kernelValue 1 · g) h_omega) h

/-- Let `X` be data for a lift from `U(1)`, and let `z` be a finite adelic point of `U(1)`. The lift
`X.trivialLift` is the weighted sum (`stdClassSum`) of the theta kernel `g ↦ X.kernelForm g` over
the double cosets of the rational points and `X.chosenLevel`, the group of integral points that
reduce to `1` at the chosen places. It is also the weighted sum of the translated kernel
`g ↦ X.kernelForm (g * z)` over the same double cosets. -/
lemma trivialLift_eq_stdClassSum_translate (X : LValueData E n) (z : Gf E Unit) :
    X.trivialLift = stdClassSum X.chosenLevel fun g : Gf E Unit ↦ X.kernelForm (g * z) := by
  -- The group is commutative, so conjugation by `z` fixes the level, and translation by `z` only
  -- permutes the classes.
  obtain ⟨h_left : stdRatPoints.FixesLeft X.kernelForm,
    h_right : X.chosenLevel ≤ rightStabilizer X.kernelForm⟩ := X.kernelForm_invariant
  have h_out (g : Gf E Unit) :
      X.kernelForm (DoubleCoset.mk stdRatPoints X.chosenLevel (g * z)).out =
        X.kernelForm (g * z) :=
    apply_doubleCoset_out h_left h_right (g * z)
  have h_conj : X.chosenLevel.comap (MulAut.conj z : Gf E Unit →* Gf E Unit) = X.chosenLevel := by
    simp [SetLike.ext_iff, mul_comm' z]
  have h_translate :
      classSum stdRatPoints X.chosenLevel (fun g : Gf E Unit ↦ X.kernelForm (g * z)) =
        (X.chosenLevel.relIndex X.chosenLevel : ℚ) •
          classSum stdRatPoints X.chosenLevel X.kernelForm :=
    classSum_eq_relIndex_smul le_rfl z h_conj h_out
  -- The index of the level in itself is `1`.
  rw [Subgroup.relIndex_self, Nat.cast_one, one_smul] at h_translate
  exact h_translate.symm

/-! ### Adjointness of the lift and the descent -/

omit [WeilData E] in
/-- Let `X` be data for a lift from `U(1)`, and let `η` be a coordinate vector of the Weyl module
whose weight, that of the descent datum `X.descentPair`, has one row of length `X.rowLength τ` at
each infinite place `τ`. The polynomial `toPoly (fun _ ↦ n) _ η`, with rows indexed by `n` at every
place, is `∑ i, (G η) i • b i`, for the Gram matrix `G` and the basis `b` of products of minors. It
is obtained from the Fock polynomial `X.descentPair.fockPoly η` by renaming the variable at the
place `τ`, row `a` and the one column `u` to the variable with row index `⟨τ, a⟩` and column `0`. -/
lemma toPoly_eq_rename_fockPoly (X : LValueData E n)
    (η : WeylIndex n (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) → ℂ) :
    toPoly (fun _ : NumberField.InfinitePlace E ↦ n)
        (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) η =
      rename (fun ((τ, a, _) : NumberField.InfinitePlace E × n × Unit) ↦ (⟨τ, a⟩, 0))
        (X.descentPair.fockPoly η) := by
  -- Both sides are linear in `η`, so it suffices to compare them on the translates of the
  -- evaluation vector (`ext_schur_weylEval`), where the laws `top` and `intertwines` of the matrix
  -- `mixedCartan` compute `fockPoly`.
  refine LinearMap.congr_fun (g := (rename _).toLinearMap ∘ₗ X.descentPair.fockPoly)
    (ext_schur_weylEval (rowEquivFin _) fun g : InfinitePlace E → GL n ℂ ↦ ?_) η
  have h_intertwines := (mixedCartan n X.descentPair.colsPlus 0).intertwines g
  -- `↓rowSubst_highestPoly` has to rewrite before `rowSubst` and `highestPoly` are unfolded.
  simp_all [DescentPair.fockPoly, -mulVec_mulVec, MixedCartanEmbedding.top, letterPoly, weylKernel,
    ↓rowSubst_highestPoly, rowSubst, fockLetters, X.one_lt_card, weylRep, mixedWeight,
    Pi.single_apply, kronecker_mulVec_vec, mul_vecMulVec, vecMul_transpose, vecMulVec_mul]

omit [WeilData E] in
/-- The Fock polynomial of a coordinate vector `η` for the weight `κ` of `X.descentPair` is the
matrix coefficient `z ↦ (ηᵀ G) S_κ(z) 1` (`New.schurCoeffPoly`) of the Schur matrix `S_κ`, where
`G = weylGramOver` is the Gram matrix of the weight. -/
lemma fockPoly_eq_schurCoeffPoly (X : LValueData E n)
    (η : WeylIndex n (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) → ℂ) :
    X.descentPair.fockPoly η = schurCoeffPoly (η ᵥ* weylGramOver) 1 := by
  -- Compare values at `z`. By `toPoly_eq_rename_fockPoly` the left side is the value of
  -- `toPoly η` at an array `y` whose evaluation vector is the translate by `z` of the evaluation
  -- vector of rank one (`schur_mulVec_weylEval`), which is `1`.
  refine funext fun z : InfinitePlace E × n × Unit → ℂ ↦ ?_
  let y : (Σ _ : InfinitePlace E, n) × ℕ → ℂ := fun x ↦ ∑ a : Unit, z (x.1.fst, x.1.snd, a) * 1
  have h_eval_fock : eval z (X.descentPair.fockPoly η) =
      eval y (toPoly _ (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) η) := by
    simp [y, toPoly_eq_rename_fockPoly, eval_rename, Function.comp_def]
  have h_minor (I : Fin 1 → Σ _ : InfinitePlace E, Unit) : minor ℂ I = MvPolynomial.X (I 0, 0) :=
    det_unique _
  have h_one :
      weylEval (fun _ ↦ Unit) X.descentPair.columnCount (1 : (Σ _ : InfinitePlace E, Unit) × ℕ → ℂ)
        = 1 := by
    ext
    simp +contextual [weylEval, nablaBasis_eq_one, columnCount, mixedWeight]
  -- The left side is the pairing of the translated evaluation vector with `G η`.
  rw [h_eval_fock, eval_toPoly, eval_schurCoeffPoly X.isLiftWeight.1]
  erw [← schur_mulVec_weylEval X.isLiftWeight.1 (fun τ a b ↦ z (τ, a, b)) 1]
  have h_gram : η ᵥ* weylGramOver = weylGramOver *ᵥ η :=
    funext fun _ ↦ by simp [mulVec, vecMul, dotProduct, weylGram_isSymm.apply, mul_comm]
  rw [h_one, dotProduct_comm, h_gram]
  simp [detPow, h_minor]
  rfl

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `X` be data for a lift from `U(1)`. The space `X.descentPair.W.hom (stdSpace E n)` is
`Hom(W, V)`, for the standard definite spaces `W` of rank `1` and `V` of rank `card n`; `Space.θ` is
its theta functional and `ω` the Weil action of `U(W) × U(V)` on its Schwartz space. The vector
`X.descentPair.fockDatum η` is the Fock vector of the polynomial `fockPoly η` at the infinite
places, tensored with the finite datum `blockDatum`: the function `residueBlockDatum` of the
residues at the places of `X`, and the vacuum at the other finite places. The theta value of its
image under `ω((x, g), (y, h))` is the bilinear pairing, by the Gram matrix, of `η` with the vector
`X.kernelForm g h` moved by `y⁻¹`. The value does not depend on the real point `x` of `U(1)`. -/
lemma theta_pairThetaKernel_omega_fockDatum (X : LValueData E n) (x : GInf E X.descentPair.signs)
    (η : WeylIndex n (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) → ℂ)
    (y : GInf E (1 : n → ℤˣ)) (g : Gf E Unit) (h : Gf E n) :
    Space.θ (X.descentPair.W.hom (stdSpace E n))
        (X.descentPair.pairThetaKernel.ω ((x, g), y, h) (X.descentPair.fockDatum η)) =
      gramForm (star η)
        (conjWeylRep (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus)
          X.descentPair.detExp y⁻¹
          (X.kernelForm g h)) := by
  -- Both sides are `θ` of a Fock vector tensored with `ω((1, g), (1, h)) blockDatum`: on the left
  -- the real points act on the Fock vector alone (`pairWeil_integrated_all`); on the right the
  -- pairing is the jet along a polynomial `schurCoeffPoly` (`dotProduct_schurJet_mulVec`).
  -- `erw`, since `fockDatum`, `kernelForm` and `gramForm` have to be unfolded for these rewrites.
  erw [pairWeil_integrated_all, gramForm_apply, mulVec_mulVec, dotProduct_mulVec,
    dotProduct_schurJet_mulVec]
  -- The simp lemma `jet_jetSeries_eq_theta` turns the jet into a theta value. Then compare the
  -- vectors: `y⁻¹` moves the covector, and `x` acts trivially.
  simp [fockPoly_eq_schurCoeffPoly, realPairWeil_schurCoeffPoly X.isLiftWeight]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `X` be data for a lift from `U(1)` with all row lengths `0`, so that the weight is trivial
and no derivative is taken. Then every coordinate of the vector valued theta kernel
`X.kernelForm g h` is the value of the scalar theta kernel `modKernel W V a b 𝔪 Ψ P`, the function
`(g, h) ↦ θ (ω(g, h) f)` for the datum `f` made of a function `Ψ` on matrices modulo `𝔪` and the
Fock vector of a polynomial `P`, at the adelic points `(1, g)` and `(1, h)` with trivial real parts.
The characters that twist `ω` are `a = 1` and `b = X.descentPair.charV`, which is `X.u1Char` times
the power `⌊card n / 2⌋` of the character `WeilData.upsilonU1`, and `P = 1`. The modulus
`𝔪 = X.levelModulus 2` is the square of the product of the chosen places times the product of the
places of the twist. The function `Ψ` reduces a matrix at each of these places (`levelResidueAt`)
and applies `residueBlockDatum`: this is `0` unless the reductions at the chosen places are the
basis vector `incl ()`, and then the product, over the places of the twist, of the tame characters
at the entry in the row `incl ()`. -/
lemma kernelForm_of_rowLength_eq_zero (X : LValueData E n) (g : Gf E Unit) (h : Gf E n)
    (h_rowLength : X.rowLength = 0) (i : WeylIndex n X.descentPair.columnCount) :
    X.kernelForm g h i = modKernel (stdSpace E Unit) (stdSpace E n) 1
      X.descentPair.charV (X.levelModulus 2) (fun Y : Matrix n Unit (X.levelModulus 2).ResidueRing ↦
        X.descentPair.residueBlockDatum fun j :
          X.descentPair.ChosenIndex ⊕ X.descentPair.TwistIndex ↦
          Y.map (levelResidueAt j)) 1 (1, g) (1, h) := by
  -- The coordinate `i` is the jet along the sum of row `i` of the Schur matrix, so it is the theta
  -- value of the datum with that polynomial (`jet_jetSeries_eq_theta`).
  have h_charW : X.descentPair.charW = 1 := by simp [charW]
  simp only [kernelForm, kernelValue, columnCount, mulVec_apply_eq_sum, Pi.one_apply, mul_one]
  -- `erw`, since `schurJet` has to be unfolded to a linear map in each entry.
  erw [← LinearMap.sum_apply, ← map_sum, jet_jetSeries_eq_theta, ← pairWeil_integrated_fin, h_charW]
  congr
  -- In degree zero all basis polynomials are `1`, so `sum_schur_smul_nablaBasis` says that the
  -- row sums to `1`.
  apply C_injective ((Σ _ : InfinitePlace E, Unit) × ℕ)
  simpa [nablaBasis_eq_one, schurDetExp, h_rowLength, smul_eq_C_mul, columnCount, mixedWeight,
    detPow] using sum_schur_smul_nablaBasis X.isLiftWeight.1 _ i

/-- The form `X.kernelForm g` is the kernel `New.DescentPair.vectorKernelForm` of the pair
`X.descentPair` at the point `(x, g)` of `U(1)`, for every real component `x`. -/
lemma kernelForm_eq_vectorKernelForm (X : LValueData E n) (x : GInf E X.descentPair.signs)
    (g : Gf E Unit) :
    X.kernelForm g = X.descentPair.vectorKernelForm (x, g) := by
  refine Subtype.ext (Subtype.ext (funext fun h ↦ ext_gramForm_left fun ζ ↦ ?_))
  change gramForm ζ (X.kernelForm g h) = gramForm ζ (X.descentPair.vectorKernel (x, g) h)
  rw [gramForm_vectorKernel, pairTheta]
  simpa using (X.theta_pairThetaKernel_omega_fockDatum x (star ζ) 1 g h).symm

/-- The descent `New.DescentPair.normalizedDescent` of a form `y` on `V`, at the point `(x, g)` of
`U(1)`, is the inner product of the kernel `X.kernelForm g` with `y`. -/
lemma normalizedDescent_eq_inner_kernelForm (X : LValueData E n) (x : GInf E X.descentPair.signs)
    (y : X.descentPair.FormV) (g : Gf E Unit) :
    X.descentPair.normalizedDescent y (x, g) = inner ℂ (X.kernelForm g) y := by
  rw [X.kernelForm_eq_vectorKernelForm x, normalizedDescent_eq_inner_vectorKernelForm]

/-- For a form `y` on `V` and a finite point `z` of `U(1)`, the inner product of the lift
`X.trivialLift` with `y` is the class sum over `U(1)`, at the principal level at the chosen places,
of `g ↦ θ y (g z)`, where `θ` is the descent `New.DescentPair.normalizedDescent`. -/
lemma inner_trivialLift (X : LValueData E n) (z : Gf E Unit) (y : X.descentPair.FormV) :
    inner ℂ X.trivialLift y =
      stdClassSum X.chosenLevel fun g : Gf E Unit ↦
        X.descentPair.normalizedDescent y (1, g * z) := by
  simp_rw [X.trivialLift_eq_stdClassSum_translate z, X.normalizedDescent_eq_inner_kernelForm]
  -- The inner product with `y` is additive in its first argument, so commutes with class sums.
  simpa using map_classSum (innerSLFlip ℂ y) fun g : Gf E Unit ↦ X.kernelForm (g * z)

/-! ### The hook number of the weight -/

omit [DecidableEq n] [WeilData E] in
/-- The hook number (the Fock pairing of the highest weight polynomial with itself) of the weight
`κ` of `X.descentPair`, in rank `card n` at every place, is the product of the `(rowLength τ)!`. -/
lemma hookNumber_eq_prod_factorial (X : LValueData E n) :
    hookNumber X.descentPair.columnCount (rankAt fun _ ↦ n) =
      ∏ τ : NumberField.InfinitePlace E, (X.rowLength τ).factorial := by
  -- The weight has one row at each place, of length `rowLength`.
  have h_weight (τ : InfinitePlace E) (j : ℕ) :
      X.descentPair.columnCount τ j = if j = 1 then X.rowLength τ else 0 := by
        simp [columnCount, mixedWeight, Pi.single_apply]
  rw [hookNumber_one_row (fun _ ↦ X.one_lt_card) fun τ j hj _ ↦ by simp [h_weight, hj.ne']]
  simp [h_weight]

/-- Per-place rescaling of `X`'s Schur jet series (`DATUM Z7`, R9 §4): rescaling the variables at
each infinite place `τ` of `jetSeries _ 1 (pairWeil ...)` by a place-dependent scalar `c τ : ℂ`
multiplies the row sums of `schurJet X.descentPair.columnCount` by `∏ τ, c τ ^ X.rowLength τ`. -/
lemma schurJet_rescale_jetSeries_eq_kernelForm (X : LValueData E n)
    (c : NumberField.InfinitePlace E → ℂ) (g : Gf E Unit) (h : Gf E n)
    (i : WeylIndex n X.descentPair.columnCount) :
    (schurJet X.descentPair.columnCount
        (MvPowerSeries.rescale (fun x : NumberField.InfinitePlace E × n × Unit ↦ c x.1)
          (jetSeries ((stdSpace E Unit).hom (stdSpace E n)) 1
            (pairWeil (stdSpace E Unit) (stdSpace E n) X.descentPair.charW X.descentPair.charV
              ((1, g), 1, h) X.descentPair.blockDatum))) *ᵥ 1) i =
      (∏ τ : NumberField.InfinitePlace E, c τ ^ X.rowLength τ) * X.kernelForm g h i := by
  set F : MvPowerSeries (InfinitePlace E × n × Unit) ℂ :=
    jetSeries ((stdSpace E Unit).hom (stdSpace E n)) 1
      (pairWeil (stdSpace E Unit) (stdSpace E n) X.descentPair.charW X.descentPair.charV
        ((1, g), 1, h) X.descentPair.blockDatum)
  let r : InfinitePlace E × n × Unit → ℂ := fun x ↦ c x.1
  have h_jet_rescale (P : MvPolynomial (InfinitePlace E × n × Unit) ℂ) :
      jet ℂ P (MvPowerSeries.rescale r F) =
        jet ℂ (MvPolynomial.aeval (fun x ↦ r x • MvPolynomial.X x) P) F := by
    induction P using MvPolynomial.induction_on' with
    | monomial d a =>
      have h_rhs :
          MvPolynomial.aeval (fun x ↦ r x • MvPolynomial.X x) (MvPolynomial.monomial d a) =
            MvPolynomial.monomial d (a * d.prod fun i k ↦ r i ^ k) := by
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
        simp only [MvPolynomial.smul_eq_C_mul, mul_pow, Finsupp.prod_mul, ← map_pow,
          ← map_finsuppProd, ← MvPolynomial.monomial_eq, MvPolynomial.C_mul_monomial]
      rw [h_rhs, jet_monomial, jet_monomial, MvPowerSeries.coeff_rescale]
      ring
    | add P Q hP hQ =>
      simp only [map_add, LinearMap.add_apply, hP, hQ]
  have h_schur_rescale :
      schurJet X.descentPair.columnCount (MvPowerSeries.rescale r F) =
        (∏ τ : InfinitePlace E, c τ ^ X.rowLength τ) • schurJet X.descentPair.columnCount F := by
    ext i' j'
    simp only [schurJet, LinearMap.flip_apply, LinearMap.comp_apply,
      LinearMap.mapMatrixLinear_apply, LinearMap.mapMatrix_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [h_jet_rescale]
    let φ : MvPolynomial (InfinitePlace E × n × Unit) ℂ →+*
        MvPolynomial (InfinitePlace E × n × Unit) ℂ :=
      (MvPolynomial.aeval fun x ↦ r x • MvPolynomial.X x).toRingHom
    have h_smul_mat :
        (fun τ : InfinitePlace E ↦ Matrix.of fun (b : n) (d : Unit) ↦
          φ (MvPolynomial.X (τ, b, d))) =
        (fun τ : InfinitePlace E ↦ MvPolynomial.C (σ := InfinitePlace E × n × Unit) (c τ) •
          Matrix.of fun (b : n) (d : Unit) ↦ MvPolynomial.X (τ, b, d)) := by
      ext τ b d
      simp [φ, r, MvPolynomial.C_mul']
    have h_entry := map_schur (φ := φ) X.isLiftWeight.1
      (fun τ : InfinitePlace E ↦ Matrix.of fun (b : n) (d : Unit) ↦ MvPolynomial.X (τ, b, d)) i' j'
    have h_entry' :
        φ (schur X.descentPair.columnCount
          (fun τ : InfinitePlace E ↦ Matrix.of fun (b : n) (d : Unit) ↦
            MvPolynomial.X (τ, b, d)) i' j') =
          MvPolynomial.C (∏ τ : InfinitePlace E, c τ ^ X.rowLength τ) *
            schur X.descentPair.columnCount
              (fun τ : InfinitePlace E ↦ Matrix.of fun (b : n) (d : Unit) ↦
                MvPolynomial.X (τ, b, d)) i' j' := by
      have h1 :
          φ (schur X.descentPair.columnCount
            (fun τ : InfinitePlace E ↦ Matrix.of fun (b : n) (d : Unit) ↦
              MvPolynomial.X (τ, b, d)) i' j') =
          schur X.descentPair.columnCount
            (fun τ : InfinitePlace E ↦ MvPolynomial.C (σ := InfinitePlace E × n × Unit) (c τ) •
              Matrix.of fun (b : n) (d : Unit) ↦ MvPolynomial.X (τ, b, d)) i' j' := by
        simpa only [Matrix.of_apply, h_smul_mat] using h_entry
      have h_deg (τ : InfinitePlace E) :
          ∑ h ∈ Finset.range (card n), h * X.descentPair.columnCount τ h = X.rowLength τ := by
        simp [DescentPair.columnCount, mixedWeight, Pi.single_apply, X.one_lt_card]
      rw [h1, schur_smul X.isLiftWeight.1, Matrix.smul_apply, smul_eq_mul]
      simp [map_prod, map_pow, rankAt, h_deg]
    change jet ℂ (φ _) F = _
    rw [h_entry', ← MvPolynomial.smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [h_schur_rescale, smul_mulVec]
  rfl

end LValueData

end CharacterLift

/-! ## The parameter of the line and a Hecke operator -/

section DescentPairHecke

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]

omit [WeilData E] in
/-- On a line, the weight of `X.descentPair` with determinant exponent `0` has the Harish-Chandra
parameter `0`. -/
lemma LValueData.isHCParam_zero (X : LValueData E n) :
    IsHCParam X.descentPair.columnCount 0 (0 : NumberField.InfinitePlace E → Unit → ℤ) := by
  have h_empty : Finset.Ioo 0 1 = (∅ : Finset ℕ) := rfl
  exact fun w ↦ ⟨Function.injective_of_subsingleton _, fun _ ↦
    ⟨0, by simp, by simp [hcParameter, diagramWeight_apply, h_empty]⟩⟩

omit [WeilData E] in
/-- Let `X` be data for a lift from `U(1)`. Its descent datum `X.descentPair` goes from the standard
positive definite space `W` of rank `1` to the standard space `V` of rank `card n`, with a weight
that has one row at each infinite place. The parameter `0` on `W` fits this datum. It corresponds
under the block rule to `paramV`, twice the Harish-Chandra parameter of the weight of the forms on
`V`. The index `numbering` of the one basis vector of `W` is `0`, its position in the order by the
parameter. The partitions `colsPlus` and `colsMinus` have no column higher than the number of basis
vectors of `W` with sign `1` and `-1`. -/
lemma LValueData.fitsParams_descentPair (X : LValueData E n) : X.descentPair.FitsParams 0 := by
  classical
  -- Both spaces are definite, and the weight `0` on the line goes up to the weight on `V`.
  have h_correspond :
      ParamsCorrespond X.descentPair.detExp (-X.rowLength ·) 0 X.descentPair.paramV 1 1 :=
    (X.isHCParam_zero.paramsCorrespond_iff X.isLiftWeight).2 X.descentPair.isHCParam_paramV
  have h_detExp : (fun _ : InfinitePlace E ↦ (Exchange.negCount X.descentPair.signs : ℤ)) =
      X.descentPair.detExp := by simp [funext_iff, DescentPair.detExp, Exchange.negCount]
  -- The other conditions are clear on a line (only columns of height `1` occur).
  exact
    { paramsCorrespond := by simpa [← h_detExp] using h_correspond
      numbering_eq := by simp
      colsPlus_eq_zero τ i h_gt := by
        have h_ne : i ≠ 1 := by simpa using h_gt.ne'
        rw [X.descentPair_colsPlus_apply, ite_eq_right h_ne]
      colsMinus_eq_zero := by simp }

/-- Let `O` be a descent datum from a space `W` of rank `card r` to the standard space `V` of rank
`card n`, and let `w` be a split place of norm `q` with `w` and `star w` off the places of `O`. Let
`y` be an algebraic form on `V` of the weight and level of `O` (`O.FormV`) with the Hecke
polynomials of a lift of the eigensystem `z`: at such places `y` is spherical, and its Hecke
polynomial is `∏_{l < t} (1 - q ^ l ν T)` times a rescaled Hecke polynomial of rank `card r` with
eigenvalues `z w`, where `t = card n - card r` and `ν = O.charW.frobValue r w`. Then the operator
`O.heckePolyOnForms hw hw_level T = ∑_i (-T) ^ i q ^ (i (i - 1) / 2) T_{w,i}` annihilates `y` at
`T = O.liftHeckeRoot w = (ν q ^ (t - 1))⁻¹`, the zero of the factor with `l = t - 1`. -/
lemma DescentPair.heckePolyOnForms_liftHeckeRoot_eq_zero {O : DescentPair E r n} {w : FinPlace E}
    (hw : star w ≠ w) (hw_level : w ∉ O.places.conjClosure) [DecidableEq n] {y : O.FormV}
    {z : FinPlace E → ℕ → ℂ} (h_lifts : O.HasLiftHeckePolynomial y z) :
    O.heckePolyOnForms hw hw_level (O.liftHeckeRoot w) y = 0 := by
  -- `O.heckePolyOnForms` acts on `y` by the value of its Hecke polynomial, and `O.liftHeckeRoot w`
  -- is the zero of the last factor `1 - q ^ k * ν * X` of `SiegelWeil.qPochhammer`, where
  -- `O.rankDiff = k + 1`.
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt O.rank_lt
  have h_zero : SiegelWeil.qPochhammer w.q O.rankDiff (O.charW.frobValue r w * O.liftHeckeRoot w) =
      0 := by
    rw [SiegelWeil.qPochhammer, rankDiff, hk, add_assoc, add_tsub_cancel_left,
      Finset.prod_range_succ, mul_eq_zero]
    refine Or.inr ?_
    have hq : (w.q : ℂ) ≠ 0 := mod_cast w.q_ne_zero
    have hsq : (√(w.q : ℝ) : ℂ) ≠ 0 := mod_cast (Real.sqrt_pos.2 (mod_cast w.q_pos)).ne'
    simp only [liftHeckeRoot, rankDiff, hk, add_assoc, add_tsub_cancel_left, add_tsub_cancel_right,
      AutChar.frobValue, HeckeChar.atUniformizer]
    field_simp [hq, hsq]
    ring
  rw [O.heckePolyOnForms_eq_smul _ _ (h_lifts w hw hw_level), h_zero, zero_mul, zero_smul]

end DescentPairHecke

/-!
## Galois conjugates of the lift

With no places of the twist and even rank, a conjugate of the lift is, up to simple factors, the
lift of the conjugate character. The semilinear map that conjugates Taylor series of theta
functions is moved past the Weil operators; on the block datum it acts by a central element, which
only permutes the classes of `U(1)`.
-/

section CharacterLiftGalois

open Matrix Finset Fintype Space Prod G Rows

/-- Let `κ τ j` be the number of columns of height `j` of a partition at the index `τ : Φ`, and let
this weight `κ` fit the ranks `1` and `card n`. For a power series `F` in the entries of columns
`z τ` of size `n`, the matrix `schurJet κ F` has the entries `P(∂) F` at `0`, for `P` the entries of
the Schur matrix `schur κ z`. Let `e` be a permutation of `Φ`. If the variables of `F` are renamed
along `e.symm`, this matrix for `κ` is that of `F` for the weight `κ ∘ e.symm`, with rows and
columns permuted by `e`. -/
lemma schurJet_rename_perm {Φ Φ' n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype Φ']
    [DecidableEq Φ'] [Fintype n] [DecidableEq n]
    {κ : Φ → ℕ → ℕ} (hκ : FitsRanks (fun _ : Φ ↦ Unit) (fun _ : Φ ↦ n) κ) (e : Φ ≃ Φ')
    (F : MvPowerSeries (Φ' × n × Unit) ℂ) :
    schurJet κ (F.rename (Prod.map e.symm id)) =
      (schurJet (fun τ : Φ' ↦ κ (e.symm τ)) F).submatrix (e.piCongrLeft' _) (e.piCongrLeft' _) := by
  have hκ_perm : FitsRanks (fun _ : Φ' ↦ Unit) _ (fun τ : Φ' ↦ κ (e.symm τ)) := (hκ <| e.symm ·)
  ext i j
  -- It suffices that the polynomials at `(i, j)` correspond under the renaming of the variables.
  apply jet_rename (Equiv.prodCongr e.symm 1).toEmbedding
  rw [map_schur hκ_perm, schur_apply_eq_prod hκ, ← e.symm.prod_comp, schur_apply_eq_prod hκ_perm]
  simp
  rfl

section TwoSpaceFieldTransport

open NumberField stdLattice

section NumberFieldTransport

variable {E E' : Type} [Field E] [NumberField E] [Field E'] [NumberField E']

/-- The finite-adele ring isomorphism `𝔸f E ≃+* 𝔸f E'` induced by a field isomorphism
`φE : E ≃+* E'`. -/
def adeleEquiv (φE : E ≃+* E') : 𝔸f E ≃+* 𝔸f E' where
  toFun := adeleMap φE.toRingHom
  invFun := adeleMap φE.symm.toRingHom
  left_inv x := by
    rw [adeleMap_adeleMap]
    simp
  right_inv y := by
    rw [adeleMap_adeleMap]
    simp
  map_mul' := map_mul (adeleMap φE.toRingHom)
  map_add' := map_add (adeleMap φE.toRingHom)

@[simp] lemma adeleEquiv_apply (φE : E ≃+* E') (x : 𝔸f E) :
    adeleEquiv φE x = adeleMap φE.toRingHom x := rfl

@[simp] lemma adeleEquiv_symm_apply (φE : E ≃+* E') (y : 𝔸f E') :
    (adeleEquiv φE).symm y = adeleMap φE.symm.toRingHom y := rfl

@[simp] lemma adeleEquiv_refl : adeleEquiv (RingEquiv.refl E) = RingEquiv.refl (𝔸f E) := by
  ext1 x; exact adeleMap_id x

lemma adeleEquiv_mem_Ô (φE : E ≃+* E') (x : 𝔸f E) : adeleEquiv φE x ∈ Ô E' ↔ x ∈ Ô E :=
  adeleMap_mem_Ô (f := φE.toRingHom)

lemma adeleEquiv_algebraMap (φE : E ≃+* E') (x : E) :
    adeleEquiv φE (algebraMap E (𝔸f E) x) = algebraMap E' (𝔸f E') (φE x) := by
  simp [adeleEquiv_apply]

/-- The bijection `FinPlace E ≃ FinPlace E'` induced by `φE : E ≃+* E'`. -/
def placeEquiv (φE : E ≃+* E') : FinPlace E ≃ FinPlace E' where
  toFun u := FinPlace.comap φE.symm.toRingHom u
  invFun w := FinPlace.comap φE.toRingHom w
  left_inv u := by
    ext x
    have h : RingOfIntegers.mapRingHom (φE.symm : E' →+* E)
        (RingOfIntegers.mapRingHom (φE : E →+* E') x) = x :=
      RingOfIntegers.ext (φE.symm_apply_apply x)
    change RingOfIntegers.mapRingHom (φE.symm : E' →+* E)
      (RingOfIntegers.mapRingHom (φE : E →+* E') x) ∈ u.asIdeal ↔ x ∈ u.asIdeal
    rw [h]
  right_inv w := by
    ext y
    have h : RingOfIntegers.mapRingHom (φE : E →+* E')
        (RingOfIntegers.mapRingHom (φE.symm : E' →+* E) y) = y :=
      RingOfIntegers.ext (φE.apply_symm_apply y)
    change RingOfIntegers.mapRingHom (φE : E →+* E')
      (RingOfIntegers.mapRingHom (φE.symm : E' →+* E) y) ∈ w.asIdeal ↔ y ∈ w.asIdeal
    rw [h]

lemma adeleEquiv_idem (φE : E ≃+* E') (R : Set (FinPlace E)) :
    adeleEquiv φE (idem R) = idem (placeEquiv φE '' R) := by
  ext1 w
  rw [adeleEquiv_apply, adeleMap_apply (f := φE.toRingHom) (u := (placeEquiv φE).symm w) (w := w) rfl]
  by_cases hw : w ∈ placeEquiv φE '' R
  · have hu : (placeEquiv φE).symm w ∈ R := by
      rcases hw with ⟨u, hu, rfl⟩
      simpa using hu
    rw [idem_of_mem hw, idem_of_mem hu, map_one]
  · have hu : (placeEquiv φE).symm w ∉ R := fun h ↦ hw ⟨(placeEquiv φE).symm w, h, by simp⟩
    rw [idem_of_notMem hw, idem_of_notMem hu, map_zero]

/-- The local ring isomorphism `LocInt u ≃+* LocInt (placeEquiv φE u)` induced by `φE : E ≃+* E'`. -/
def locIntEquiv (φE : E ≃+* E') (u : FinPlace E) :
    LocInt u ≃+* LocInt (placeEquiv φE u) :=
  let hw : (placeEquiv φE u).comap φE.toRingHom = u := (placeEquiv φE).left_inv u
  let hu : u.comap φE.symm.toRingHom = placeEquiv φE u := rfl
  { toFun x := ⟨locMap φE.toRingHom hw x.val, (v_locMap_le_one_iff φE.toRingHom hw).2 x.2⟩
    invFun y := ⟨locMap φE.symm.toRingHom hu y.val, (v_locMap_le_one_iff φE.symm.toRingHom hu).2 y.2⟩
    left_inv x := Subtype.ext <| by
      dsimp only
      have h1 : (adeleEquiv φE (singleAdele u x.val)) (placeEquiv φE u) =
          locMap φE.toRingHom hw x.val := by
        simpa using adeleMap_apply (f := φE.toRingHom) (u := u) (w := placeEquiv φE u) hw
          (singleAdele u x.val)
      have h2 : ((adeleEquiv φE).symm (adeleEquiv φE (singleAdele u x.val))) u =
          locMap φE.symm.toRingHom hu ((adeleEquiv φE (singleAdele u x.val)) (placeEquiv φE u)) :=
        adeleMap_apply (f := φE.symm.toRingHom) (u := placeEquiv φE u) (w := u) hu _
      rw [← h1, ← h2, (adeleEquiv φE).symm_apply_apply]
      simp
    right_inv y := Subtype.ext <| by
      dsimp only
      have h1 : ((adeleEquiv φE).symm (singleAdele (placeEquiv φE u) y.val)) u =
          locMap φE.symm.toRingHom hu y.val := by
        simpa using adeleMap_apply (f := φE.symm.toRingHom) (u := placeEquiv φE u) (w := u) hu
          (singleAdele (placeEquiv φE u) y.val)
      have h2 : (adeleEquiv φE ((adeleEquiv φE).symm (singleAdele (placeEquiv φE u) y.val)))
            (placeEquiv φE u) =
          locMap φE.toRingHom hw
            (((adeleEquiv φE).symm (singleAdele (placeEquiv φE u) y.val)) u) :=
        adeleMap_apply (f := φE.toRingHom) (u := u) (w := placeEquiv φE u) hw _
      rw [← h1, ← h2, (adeleEquiv φE).apply_symm_apply]
      simp
    map_mul' x y := Subtype.ext (map_mul _ x.val y.val)
    map_add' x y := Subtype.ext (map_add _ x.val y.val) }

/-- The residue-field isomorphism `ResField u ≃+* ResField (placeEquiv φE u)` induced by `φE`. -/
def resFieldEquiv (φE : E ≃+* E') (u : FinPlace E) :
    ResField u ≃+* ResField (placeEquiv φE u) :=
  let f := locIntEquiv φE u
  have hf_loc : IsLocalHom f.toRingHom :=
    IsLocalHom.of_surjective f.toRingHom f.surjective
  have hg_loc : IsLocalHom f.symm.toRingHom :=
    IsLocalHom.of_surjective f.symm.toRingHom f.symm.surjective
  { toFun := IsLocalRing.ResidueField.map f.toRingHom
    invFun := IsLocalRing.ResidueField.map f.symm.toRingHom
    left_inv x := by
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
      change IsLocalRing.ResidueField.map f.symm.toRingHom
        (IsLocalRing.ResidueField.map f.toRingHom (IsLocalRing.residue _ a)) = _
      rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
      exact congrArg (IsLocalRing.residue _) (f.symm_apply_apply a)
    right_inv y := by
      obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
      change IsLocalRing.ResidueField.map f.toRingHom
        (IsLocalRing.ResidueField.map f.symm.toRingHom (IsLocalRing.residue _ b)) = _
      rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
      exact congrArg (IsLocalRing.residue _) (f.apply_symm_apply b)
    map_mul' := map_mul _
    map_add' := map_add _ }

lemma resFieldEquiv_reduceAt (φE : E ≃+* E') (u : FinPlace E) (x : Ô E) :
    resFieldEquiv φE u (reduceAt u x) =
      reduceAt (placeEquiv φE u) ⟨adeleEquiv φE x.val, (adeleEquiv_mem_Ô φE x.val).2 x.2⟩ := by
  let f := locIntEquiv φE u
  have hf_loc : IsLocalHom f.toRingHom := IsLocalHom.of_surjective f.toRingHom f.surjective
  change IsLocalRing.ResidueField.map f.toRingHom (IsLocalRing.residue _ _) =
    IsLocalRing.residue _ _
  rw [IsLocalRing.ResidueField.map_residue]
  congr 1
  apply Subtype.ext
  exact (adeleMap_apply (f := φE.toRingHom) (u := u) (w := placeEquiv φE u)
    ((placeEquiv φE).left_inv u) x.val).symm

lemma resFieldEquiv_residueOrZero (φE : E ≃+* E') (u : FinPlace E) (x : 𝔸f E) :
    resFieldEquiv φE u (residueOrZero (x u)) =
      residueOrZero ((adeleEquiv φE x) (placeEquiv φE u)) := by
  have hval : (adeleEquiv φE x) (placeEquiv φE u) =
      locMap φE.toRingHom ((placeEquiv φE).left_inv u) (x u) :=
    adeleMap_apply (f := φE.toRingHom) (u := u) (w := placeEquiv φE u)
      ((placeEquiv φE).left_inv u) x
  have hiff : Valued.v ((adeleEquiv φE x) (placeEquiv φE u)) ≤ 1 ↔ Valued.v (x u) ≤ 1 := by
    rw [hval]
    exact v_locMap_le_one_iff φE.toRingHom ((placeEquiv φE).left_inv u)
  by_cases hx : Valued.v (x u) ≤ 1
  · have hx' : Valued.v ((adeleEquiv φE x) (placeEquiv φE u)) ≤ 1 := hiff.2 hx
    rw [residueOrZero, dite_eq_left hx, residueOrZero, dite_eq_left hx']
    let f := locIntEquiv φE u
    have hf_loc : IsLocalHom f.toRingHom := IsLocalHom.of_surjective f.toRingHom f.surjective
    change IsLocalRing.ResidueField.map f.toRingHom (IsLocalRing.residue _ ⟨x u, hx⟩) =
      IsLocalRing.residue _ ⟨(adeleEquiv φE x) (placeEquiv φE u), hx'⟩
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1
    exact Subtype.ext hval.symm
  · have hx' : ¬Valued.v ((adeleEquiv φE x) (placeEquiv φE u)) ≤ 1 := mt hiff.1 hx
    rw [residueOrZero, dite_eq_right hx, residueOrZero, dite_eq_right hx', map_zero]

end NumberFieldTransport

section CMFieldTransport

variable {E E' : Type} [Field E] [NumberField E] [IsCMField E]
  [Field E'] [NumberField E'] [IsCMField E']

lemma adeleEquiv_star (φE : E ≃+* E') (x : 𝔸f E) :
    adeleEquiv φE (star x) = star (adeleEquiv φE x) :=
  adeleMap_star (f := φE.toRingHom) x

lemma placeEquiv_star (φE : E ≃+* E') (u : FinPlace E) :
    placeEquiv φE (star u) = star (placeEquiv φE u) := by
  ext y
  have hstar : RingOfIntegers.mapRingHom φE.symm.toRingHom (star y) =
      star (RingOfIntegers.mapRingHom φE.symm.toRingHom y) :=
    RingOfIntegers.ext (map_star_CM φE.symm.toRingHom y)
  change star (RingOfIntegers.mapRingHom φE.symm.toRingHom y) ∈ u.asIdeal ↔
    RingOfIntegers.mapRingHom φE.symm.toRingHom (star y) ∈ u.asIdeal
  rw [hstar]

lemma placeEquiv_isConjDisjoint (φE : E ≃+* E') {R : Set (FinPlace E)} (hR : R.IsConjDisjoint) :
    (placeEquiv φE '' R).IsConjDisjoint := by
  refine Set.disjoint_left.2 ?_
  rintro w ⟨u, hu, rfl⟩ hmem
  rcases hmem with ⟨v, hv, hstar⟩
  have h1 : placeEquiv φE (star u) = placeEquiv φE v := by
    rw [placeEquiv_star, ← hstar]
  have h_eq : star u = v := (placeEquiv φE).injective h1
  exact Set.disjoint_left.1 hR hu (show star u ∈ R from h_eq.symm ▸ hv)

lemma placeEquiv_isConjApart (φE : E ≃+* E') {ι : Type*} {w : ι → FinPlace E}
    (h : IsConjApart w) : IsConjApart (placeEquiv φE ∘ w) where
  injective := (placeEquiv φE).injective.comp h.injective
  star_ne i j hEq := by
    apply h.star_ne i j
    apply (placeEquiv φE).injective
    rw [placeEquiv_star]
    exact hEq

/-- Push forward a `LevelPlaces E` along `φE : E ≃+* E'`. -/
abbrev LevelPlaces.map (φE : E ≃+* E') (S : LevelPlaces E) : LevelPlaces E' where
  ChosenIndex := S.ChosenIndex
  TwistIndex := S.TwistIndex
  fintypeChosen := S.fintypeChosen
  fintypeTwist := S.fintypeTwist
  chosenPlace := placeEquiv φE ∘ S.chosenPlace
  twistPlace := placeEquiv φE ∘ S.twistPlace
  apart := by
    have hcomp : (placeEquiv φE ∘ S.chosenPlace) ⊕ᵥ (placeEquiv φE ∘ S.twistPlace) =
        placeEquiv φE ∘ (S.chosenPlace ⊕ᵥ S.twistPlace) := by
      ext (i | j) <;> rfl
    rw [hcomp]
    exact placeEquiv_isConjApart φE S.apart

@[simp] lemma LevelPlaces.map_places (φE : E ≃+* E') (S : LevelPlaces E) :
    (S.map φE).places = placeEquiv φE '' S.places := by
  ext w
  simp only [LevelPlaces.places, LevelPlaces.map, LevelPlaces.placeAt, Set.mem_range,
    Set.mem_image]
  constructor
  · rintro ⟨i | j, rfl⟩
    · exact ⟨S.chosenPlace i, ⟨Sum.inl i, rfl⟩, rfl⟩
    · exact ⟨S.twistPlace j, ⟨Sum.inr j, rfl⟩, rfl⟩
  · rintro ⟨u, ⟨i | j, rfl⟩, rfl⟩
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr j, rfl⟩

/-- The finite unitary group isomorphism `Gf E n ≃* Gf E' n` induced entrywise by `φE : E ≃+* E'`. -/
def gfEquiv (φE : E ≃+* E') (n : Type) [Fintype n] [DecidableEq n] : Gf E n ≃* Gf E' n :=
  let mapMat (g : Gf E n) : Gf E' n :=
    ⟨GeneralLinearGroup.map (adeleEquiv φE).toRingHom g.val, by
      have hmem : g.val.valᴴ * 1 * g.val.val = 1 := g.2
      change (g.val.val.map (adeleEquiv φE))ᴴ * 1 * g.val.val.map (adeleEquiv φE) = 1
      have hstar_map (M : Matrix n n (𝔸f E)) :
          (M.map (adeleEquiv φE))ᴴ = (Mᴴ).map (adeleEquiv φE) :=
        Matrix.ext fun i j ↦ by
          change star (adeleEquiv φE (M j i)) = adeleEquiv φE (star (M j i))
          exact (adeleEquiv_star φE (M j i)).symm
      rw [hstar_map, Matrix.mul_one, ← Matrix.map_mul, show g.val.valᴴ * g.val.val = 1 from by
        simpa using hmem, Matrix.map_one (adeleEquiv φE) (map_zero _) (map_one _)]⟩
  let invMat (g' : Gf E' n) : Gf E n :=
    ⟨GeneralLinearGroup.map (adeleEquiv φE).symm.toRingHom g'.val, by
      have hmem : g'.val.valᴴ * 1 * g'.val.val = 1 := g'.2
      change (g'.val.val.map (adeleEquiv φE).symm)ᴴ * 1 * g'.val.val.map (adeleEquiv φE).symm = 1
      have hstar_map (M : Matrix n n (𝔸f E')) :
          (M.map (adeleEquiv φE).symm)ᴴ = (Mᴴ).map (adeleEquiv φE).symm :=
        Matrix.ext fun i j ↦ by
          change star (adeleEquiv φE.symm (M j i)) = adeleEquiv φE.symm (star (M j i))
          exact (adeleEquiv_star φE.symm (M j i)).symm
      rw [hstar_map, Matrix.mul_one, ← Matrix.map_mul, show g'.val.valᴴ * g'.val.val = 1 from by
        simpa using hmem, Matrix.map_one (adeleEquiv φE).symm (map_zero _) (map_one _)]⟩
  { toFun := mapMat
    invFun := invMat
    left_inv g := by
      apply Gf.val_ext; apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      exact (adeleEquiv φE).symm_apply_apply (g.val.val i j)
    right_inv g' := by
      apply Gf.val_ext; apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      exact (adeleEquiv φE).apply_symm_apply (g'.val.val i j)
    map_mul' g₁ g₂ := by
      apply Gf.val_ext
      exact map_mul (GeneralLinearGroup.map (adeleEquiv φE).toRingHom) g₁.val g₂.val }

@[simp] lemma gfEquiv_entry (φE : E ≃+* E') {n : Type} [Fintype n] [DecidableEq n]
    (g : Gf E n) (i j : n) :
    (gfEquiv φE n g).val.val i j = adeleEquiv φE (g.val.val i j) := rfl

lemma gfEquiv_mulVec (φE : E ≃+* E') {n : Type} [Fintype n] [DecidableEq n]
    (g : Gf E n) (x : n → 𝔸f E) :
    adeleEquiv φE ∘ (g.val.val *ᵥ x) = (gfEquiv φE n g).val.val *ᵥ (adeleEquiv φE ∘ x) := by
  funext i
  simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul, gfEquiv_entry]

lemma gfEquiv_scalarFin (φE : E ≃+* E') (n : Type) [Fintype n] [DecidableEq n]
    (u : unitary (𝔸f E)) :
    gfEquiv φE n (scalarFin n u) =
      scalarFin n ⟨adeleEquiv φE u.val, by
        rw [Unitary.mem_iff, ← adeleEquiv_star, ← map_mul, ← map_mul,
          (Unitary.mem_iff.1 u.2).1, (Unitary.mem_iff.1 u.2).2, map_one]
        exact ⟨rfl, rfl⟩⟩ := by
  apply Gf.val_ext; apply Units.ext; refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j <;> simp [gfEquiv_entry, scalarFin, hij]

lemma gfEquiv_onHom (φE : E ≃+* E') {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] (g : Gf E r) (h : Gf E n) :
    gfEquiv φE (n × r) (G.onHom (s := 1) (s' := 1) ((1, g), 1, h)).snd =
      (G.onHom (s := 1) (s' := 1) ((1, gfEquiv φE r g), 1, gfEquiv φE n h)).snd := by
  apply Gf.val_ext; apply Units.ext; refine Matrix.ext fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_
  have h1 : ((G.onHom (s := 1) (s' := 1) ((1, g), 1, h)).snd.val.val) (i₁, j₁) (i₂, j₂) =
      h.val.val i₁ i₂ * (g⁻¹).val.val j₂ j₁ := rfl
  have h2 : ((G.onHom (s := 1) (s' := 1) ((1, gfEquiv φE r g), 1, gfEquiv φE n h)).snd.val.val)
      (i₁, j₁) (i₂, j₂) =
      (gfEquiv φE n h).val.val i₁ i₂ * ((gfEquiv φE r g)⁻¹).val.val j₂ j₁ := rfl
  rw [gfEquiv_entry, h1, h2, map_mul, ← map_inv (gfEquiv φE r) g, gfEquiv_entry, gfEquiv_entry]

lemma gfEquiv_mem_stdLevel (φE : E ≃+* E') {n : Type} [Fintype n] [DecidableEq n]
    (g : Gf E n) : gfEquiv φE n g ∈ stdLevel E' n ↔ g ∈ stdLevel E n := by
  simp only [mem_stdLevel, gfEquiv_entry, adeleEquiv_mem_Ô]

lemma gfEquiv_mem_chosenLevel (φE : E ≃+* E') (S : LevelPlaces E) (g : Gf E Unit) :
    gfEquiv φE Unit g ∈ levelOf (n := Unit) (S.map φE).chosenPlace ⊥ ↔
      g ∈ levelOf (n := Unit) S.chosenPlace ⊥ := by
  have h_char {K : Type} [Field K] [NumberField K] [IsCMField K] {ι : Type}
      (w : ι → FinPlace K) (x : Gf K Unit) :
      x ∈ levelOf (n := Unit) w ⊥ ↔
        ∃ hx : x ∈ stdLevel K Unit, ∀ (i : ι) (a b : Unit),
          reduceAt (w i) ⟨x.val.val a b, mem_stdLevel.1 hx a b⟩ = (1 : Matrix Unit Unit _) a b := by
    simp only [mem_levelOf, Subgroup.mem_bot, funext_iff, Pi.one_apply]
    refine exists_congr fun hx ↦ forall_congr' fun i ↦ ?_
    rw [Units.ext_iff, ← Matrix.ext_iff]
    rfl
  rw [h_char, h_char]
  simp only [gfEquiv_mem_stdLevel]
  refine exists_congr fun hg ↦ forall_congr' fun i ↦ forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  change reduceAt (placeEquiv φE (S.chosenPlace i))
      ⟨adeleEquiv φE (g.val.val a b), (adeleEquiv_mem_Ô φE _).2 (mem_stdLevel.1 hg a b)⟩ =
      (1 : Matrix Unit Unit _) a b ↔
    reduceAt (S.chosenPlace i) ⟨g.val.val a b, mem_stdLevel.1 hg a b⟩ =
      (1 : Matrix Unit Unit _) a b
  rw [← resFieldEquiv_reduceAt φE (S.chosenPlace i) ⟨g.val.val a b, mem_stdLevel.1 hg a b⟩]
  have h1 : ((1 : Matrix Unit Unit (ResField (placeEquiv φE (S.chosenPlace i)))) a b) =
      resFieldEquiv φE (S.chosenPlace i) ((1 : Matrix Unit Unit (ResField (S.chosenPlace i))) a b) := by
    by_cases hab : a = b <;> simp
  rw [h1]
  exact (resFieldEquiv φE (S.chosenPlace i)).injective.eq_iff

end CMFieldTransport

lemma classSum_map_mulEquiv {G₁ G₂ W : Type*} [Group G₁] [Group G₂] [AddCommMonoid W] [Module ℚ W]
    (φ : G₁ ≃* G₂) (Γ₁ K₁ : Subgroup G₁) (Γ₂ K₂ : Subgroup G₂)
    (hΓ : ∀ g : G₁, φ g ∈ Γ₂ ↔ g ∈ Γ₁) (hK : ∀ g : G₁, φ g ∈ K₂ ↔ g ∈ K₁)
    (f₁ : G₁ → W) (f₂ : G₂ → W)
    (hf₂_left : ∀ γ ∈ Γ₂, ∀ g : G₂, f₂ (γ * g) = f₂ g)
    (hf₂_right : ∀ k ∈ K₂, ∀ g : G₂, f₂ (g * k) = f₂ g)
    (hf : ∀ g : G₁, f₂ (φ g) = f₁ g) :
    classSum Γ₂ K₂ f₂ = classSum Γ₁ K₁ f₁ := by
  let eDC : DoubleCoset.Quotient (Γ₁ : Set G₁) K₁ ≃ DoubleCoset.Quotient (Γ₂ : Set G₂) K₂ :=
    { toFun c := DoubleCoset.mk Γ₂ K₂ (φ c.out)
      invFun d := DoubleCoset.mk Γ₁ K₁ (φ.symm d.out)
      left_inv c := by
        obtain ⟨γ₂, hγ₂, k₂, hk₂, h_eq⟩ :=
          (DoubleCoset.eq ..).1 (DoubleCoset.mk Γ₂ K₂ (φ c.out)).out_eq'
        conv_rhs => rw [← c.out_eq']
        refine DoubleCoset.eq.2 ⟨φ.symm γ₂, (hΓ _).1 (by simpa using hγ₂),
          φ.symm k₂, (hK _).1 (by simpa using hk₂), ?_⟩
        simpa [map_mul] using congrArg φ.symm h_eq
      right_inv d := by
        obtain ⟨γ₁, hγ₁, k₁, hk₁, h_eq⟩ :=
          (DoubleCoset.eq ..).1 (DoubleCoset.mk Γ₁ K₁ (φ.symm d.out)).out_eq'
        conv_rhs => rw [← d.out_eq']
        refine DoubleCoset.eq.2 ⟨φ γ₁, (hΓ _).2 hγ₁, φ k₁, (hK _).2 hk₁, ?_⟩
        simpa [map_mul] using congrArg φ h_eq }
  have hr (d : DoubleCoset.Quotient (Γ₂ : Set G₂) K₂) :
      DoubleCoset.mk Γ₂ K₂ (φ (eDC.symm d).out) = d := by
    change eDC (eDC.symm d) = d
    exact eDC.apply_symm_apply d
  rw [classSum_eq_finsum_of_rep hf₂_left hf₂_right hr, classSum]
  refine finsum_eq_of_bijective eDC.symm eDC.symm.bijective fun d ↦ ?_
  have hcard : Nat.card (classAut Γ₂ K₂ (φ (eDC.symm d).out)) =
      Nat.card (classAut Γ₁ K₁ (eDC.symm d).out) := by
    refine (Nat.card_congr (φ.toEquiv.subtypeEquiv fun γ ↦ ?_)).symm
    rw [mem_classAut, mem_classAut]
    change γ ∈ Γ₁ ∧ (eDC.symm d).out⁻¹ * γ * (eDC.symm d).out ∈ K₁ ↔
      φ γ ∈ Γ₂ ∧ (φ (eDC.symm d).out)⁻¹ * φ γ * φ (eDC.symm d).out ∈ K₂
    rw [← hΓ γ, ← map_inv φ, ← map_mul φ, ← map_mul φ, hK]
  rw [hcard, hf]

section WeilDataTransport

variable {E E' : Type} [Field E] [CMType E] [Field E'] [CMType E']

lemma gfEquiv_mem_stdRatPoints (φE : E ≃+* E')
    {n : Type} [Fintype n] [DecidableEq n]
    (g : Gf E n) : gfEquiv φE n g ∈ (stdRatPoints : Subgroup (Gf E' n)) ↔ g ∈ stdRatPoints := by
  have h_dir {K L : Type} [Field K] [CMType K] [Field L] [CMType L]
      (ψ : K ≃+* L) (x : Gf K n)
      (hx : x ∈ (stdRatPoints : Subgroup (Gf K n))) :
      gfEquiv ψ n x ∈ (stdRatPoints : Subgroup (Gf L n)) := by
    rcases hx with ⟨γ, hγ⟩
    refine ⟨⟨GeneralLinearGroup.map ψ.toRingHom γ.val, by
      have hmem : γ.val.valᴴ * 1 * γ.val.val = 1 := γ.2
      change (γ.val.val.map ψ)ᴴ * 1 * γ.val.val.map ψ = 1
      have hstar_map (M : Matrix n n K) : (M.map ψ)ᴴ = (Mᴴ).map ψ :=
        Matrix.ext fun i j ↦ by
          change star (ψ (M j i)) = ψ (star (M j i))
          exact (map_star_CM ψ.toRingHom (M j i)).symm
      rw [hstar_map, Matrix.mul_one, ← Matrix.map_mul, show γ.val.valᴴ * γ.val.val = 1 from by
        simpa using hmem, Matrix.map_one ψ (map_zero _) (map_one _)]⟩, ?_⟩
    apply Gf.val_ext; apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    have h_emb {F : Type} [Field F] [CMType F] (δ : U (stdSpace F n).J) :
        ((stdSpace F n).embFin δ).val.val i j = algebraMap F (𝔸f F) (δ.val.val i j) := by
      rw [stdSpace_embFin]
      rfl
    have hγij : algebraMap K (𝔸f K) (γ.val.val i j) = x.val.val i j := by
      rw [← h_emb γ, hγ]
    rw [h_emb]
    change algebraMap L (𝔸f L) (ψ (γ.val.val i j)) = adeleEquiv ψ (x.val.val i j)
    rw [← hγij, adeleEquiv_algebraMap]
  refine ⟨fun h ↦ ?_, h_dir φE g⟩
  have h' := h_dir φE.symm (gfEquiv φE n g) h
  have heq : gfEquiv φE.symm n (gfEquiv φE n g) = g := by
    apply Gf.val_ext; apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    exact (adeleEquiv φE).symm_apply_apply (g.val.val i j)
  rwa [heq] at h'

variable [WeilData E] [WeilData E']

lemma norm_finMultiplier_gfEquiv (φE : E ≃+* E') {n : Type} [Fintype n] [DecidableEq n] (g : Gf E n) :
    ‖finMultiplier g‖ = ‖finMultiplier (gfEquiv φE n g)‖ :=
  norm_finMultiplier_eq_of_comp_mulVec (β := (adeleEquiv φE).toAddMonoidHom)
    (fun x hx i ↦ (adeleEquiv_mem_Ô φE (x i)).2 (hx i))
    (fun y hy ↦ ⟨(adeleEquiv φE).symm ∘ y,
      fun i ↦ (adeleEquiv_mem_Ô φE _).1 (by simpa using hy i),
      funext fun i ↦ (adeleEquiv φE).apply_symm_apply (y i)⟩)
    (fun x hx i ↦ (adeleEquiv_mem_Ô φE (x i)).1 (hx i))
    (gfEquiv_mulVec φE g)

/-- When `‖finMultiplier g‖ = ‖finMultiplier g'‖`, `multiplierRatioTo σ g g'` simplifies to
`σ (finMultiplier g) / finMultiplier g'`. -/
lemma multiplierRatioTo_eq_div_of_norm_eq
    {n : Type} [Fintype n] [DecidableEq n]
    (σ : ℂ →+* ℂ) {g : Gf E n} {g' : Gf E' n} (hnorm : ‖finMultiplier g‖ = ‖finMultiplier g'‖) :
    multiplierRatioTo σ g g' = σ (finMultiplier g) / finMultiplier g' := by
  have h_idx : σ ((‖finMultiplier g‖ : ℂ) ^ 2) = (‖finMultiplier g'‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, norm_finMultiplier_sq, Complex.ofReal_natCast, map_natCast,
      ← Complex.ofReal_natCast, ← norm_finMultiplier_sq, hnorm, Complex.ofReal_pow]
  have hne : (‖finMultiplier g'‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (finMultiplier_ne_zero g')))
  rw [multiplierRatioTo, map_div₀, h_idx, div_div_div_cancel_right₀ hne]

/-- Two-space square identity for `multiplierRatioTo`. -/
lemma multiplierRatioTo_sq
    {n : Type} [Fintype n] [DecidableEq n]
    (σ : ℂ →+* ℂ) {g : Gf E n} {g' : Gf E' n} (hnorm : ‖finMultiplier g‖ = ‖finMultiplier g'‖) :
    multiplierRatioTo σ g g' ^ 2 =
      (WeilData.upsilonU1 (E := E')).val (detFin 1 g') /
        σ ((WeilData.upsilonU1 (E := E)).val (detFin 1 g)) := by
  have h_det : Unitary.toUnits (detFin 1 g) = finIdeleIncl g.val.det := by
    refine Units.ext (Prod.ext ?_ (G.det_snd (1, g)))
    exact (det_fst (1, g)).trans (funext fun _ ↦ by simp)
  have h_det' : Unitary.toUnits (detFin 1 g') = finIdeleIncl g'.val.det := by
    refine Units.ext (Prod.ext ?_ (G.det_snd (1, g')))
    exact (det_fst (1, g')).trans (funext fun _ ↦ by simp)
  have h_ratio : starRingEnd ℂ (finMultiplier g) =
      (WeilData.upsilonU1 (E := E)).val (detFin 1 g) * finMultiplier g := by
    rw [WeilData.upsilonU1_apply, h_det, upsilon_mul_finMultiplier]
  have h_ratio' : starRingEnd ℂ (finMultiplier g') =
      (WeilData.upsilonU1 (E := E')).val (detFin 1 g') * finMultiplier g' := by
    rw [WeilData.upsilonU1_apply, h_det', upsilon_mul_finMultiplier]
  have h_fixed : σ (finMultiplier g) * σ (starRingEnd ℂ (finMultiplier g)) =
      finMultiplier g' * starRingEnd ℂ (finMultiplier g') := by
    rw [← map_mul, Complex.mul_conj', ← Complex.ofReal_pow, norm_finMultiplier_sq,
      Complex.ofReal_natCast, map_natCast, ← Complex.ofReal_natCast, ← norm_finMultiplier_sq,
      hnorm, Complex.ofReal_pow, ← Complex.mul_conj']
  have h_sq_eq : σ (finMultiplier g) ^ 2 * σ ((WeilData.upsilonU1 (E := E)).val (detFin 1 g)) =
      (WeilData.upsilonU1 (E := E')).val (detFin 1 g') * finMultiplier g' ^ 2 := by
    rw [h_ratio, h_ratio', map_mul] at h_fixed
    linear_combination h_fixed
  rw [multiplierRatioTo_eq_div_of_norm_eq σ hnorm, div_pow,
    div_eq_div_iff (pow_ne_zero 2 (finMultiplier_ne_zero g')) (by simp)]
  exact h_sq_eq

/-- Two-space conjugate-multiplier cancellation:
`multiplierRatioTo σ g g' * star (multiplierRatioTo σ' g g') = 1`. -/
lemma multiplierRatioTo_mul_star_conj
    {n : Type} [Fintype n] [DecidableEq n]
    {σ σ' : ℂ ≃+* ℂ} (hσ' : ∀ x : ℂ, σ' x = star (σ (star x)))
    {g : Gf E n} {g' : Gf E' n} (hnorm : ‖finMultiplier g‖ = ‖finMultiplier g'‖) :
    multiplierRatioTo σ g g' * star (multiplierRatioTo σ' g g') = 1 := by
  rw [multiplierRatioTo_eq_div_of_norm_eq σ hnorm, multiplierRatioTo_eq_div_of_norm_eq σ' hnorm,
    star_div₀, div_mul_div_comm]
  have h_num : (σ : ℂ →+* ℂ) (finMultiplier g) * star ((σ' : ℂ →+* ℂ) (finMultiplier g)) =
      finMultiplier g' * star (finMultiplier g') := by
    change σ (finMultiplier g) * star (σ' (finMultiplier g)) = _
    rw [hσ', star_star, ← map_mul σ, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      norm_finMultiplier_sq, Complex.ofReal_natCast, map_natCast, ← Complex.ofReal_natCast,
      ← norm_finMultiplier_sq, hnorm, Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def]
  rw [h_num, div_self]
  exact mul_ne_zero (finMultiplier_ne_zero g') (star_ne_zero.2 (finMultiplier_ne_zero g'))

lemma v_eq_one_of_map_selfDualAddChar_to
    {σ : ℂ →+* ℂ} (φE : E ≃+* E') {t : 𝔸f E'}
    (hψ : ∀ z : 𝔸f E, σ (selfDualAddChar E z) = selfDualAddChar E' (t * adeleEquiv φE z))
    (w : FinPlace E') : Valued.v (t w) = 1 := by
  have hψ' (z' : 𝔸f E') : σ (selfDualAddChar E ((adeleEquiv φE).symm z')) =
      selfDualAddChar E' (t * z') := by
    simpa using hψ ((adeleEquiv φE).symm z')
  have h_dual (z' : 𝔸f E') : t * z' ∈ Ô E' ↔ z' ∈ Ô E' := by
    rw [← forall_selfDualAddChar_mul_eq_one_iff (t * z')]
    have h_symm : (adeleEquiv φE).symm z' ∈ Ô E ↔
        ∀ u ∈ Ô E, selfDualAddChar E ((adeleEquiv φE).symm z' * u) = 1 :=
      (forall_selfDualAddChar_mul_eq_one_iff _).symm
    constructor
    · intro h
      have h_all : ∀ u ∈ Ô E, selfDualAddChar E ((adeleEquiv φE).symm z' * u) = 1 := by
        intro u hu
        have h1 := h (adeleEquiv φE u) ((adeleEquiv_mem_Ô φE u).2 hu)
        rw [mul_assoc, ← hψ', map_mul, (adeleEquiv φE).symm_apply_apply] at h1
        exact (map_eq_one_iff σ σ.injective).1 h1
      have hz_mem : (adeleEquiv φE).symm z' ∈ Ô E := h_symm.2 h_all
      simpa using (adeleEquiv_mem_Ô φE _).2 hz_mem
    · intro hz' u' hu'
      have hu_mem : (adeleEquiv φE).symm u' ∈ Ô E :=
        (adeleEquiv_mem_Ô φE _).1 (by simpa using hu')
      have hz_mem : (adeleEquiv φE).symm z' ∈ Ô E :=
        (adeleEquiv_mem_Ô φE _).1 (by simpa using hz')
      have h1 : selfDualAddChar E ((adeleEquiv φE).symm (z' * u')) = 1 := by
        rw [map_mul]
        exact (forall_selfDualAddChar_mul_eq_one_iff _).2 hz_mem _ hu_mem
      rw [mul_assoc, ← hψ', h1, map_one]
  have h_single (z' : 𝔸f E') (x : LocField w) :
      z' * singleAdele w x ∈ Ô E' ↔ Valued.v (x * z' w) ≤ 1 := by
    rw [mem_Ô, ← and_forall_ne w]
    simp +contextual [mul_comm x, -map_mul]
  have h_local (x : LocField w) : Valued.v (x * t w) ≤ 1 ↔ Valued.v x ≤ 1 := by
    rw [← h_single, h_dual, ← one_mul (singleAdele w x), h_single]
    simp
  refine LE.le.eq_of_not_lt (by simpa using (h_local 1).2 (by simp)) ?_
  rw [← v_uniformizer_inv_mul_le_one_iff, h_local, ← mul_one (uniformizer w).val⁻¹,
    v_uniformizer_inv_mul_le_one_iff]
  simp

/-- Two-space Schrödinger-operator Galois law for `Space.ScalesTranslationsTo` along
`β = b • adeleEquiv φE`. -/
lemma Space.ScalesTranslationsTo.exists_map_schrodingerOp_to
    {n : Type} [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {V : Space E n s} {V' : Space E' n s} {σ : ℂ →+* ℂ} (φE : E ≃+* E')
    {b : 𝔸f E'} {L : 𝒮 V →ₛₗ[σ] 𝒮 V'}
    (hL : V.ScalesTranslationsTo V' σ
      ((AddMonoidHom.mulLeft b).comp (adeleEquiv φE).toAddMonoidHom) L)
    (hψ : ∀ z : 𝔸f E, σ (selfDualAddChar E z) =
      selfDualAddChar E' (b * star b * adeleEquiv φE z))
    {R : Set (FinPlace E)} (hR : R.IsConjDisjoint) :
    let R' : Set (FinPlace E') := placeEquiv φE '' R
    ∃ (c : ℂ) (u : unitary (𝔸f E')),
      L V.vacElem = c • V'.ω (1, scalarFin n u) V'.vacElem ∧
      ∀ Ψ : (n → 𝔸f E) → ℂ, IsSchwartzBruhat R Ψ →
        L (V.schrodingerOp R Ψ V.vacElem) = c • V'.ω (1, scalarFin n u)
          (V'.schrodingerOp R' (fun y ↦ σ (Ψ ((adeleEquiv φE).symm ∘ y))) V'.vacElem) := by
  intro R'
  have hR' : R'.IsConjDisjoint := placeEquiv_isConjDisjoint φE hR
  obtain ⟨u, a, rfl, ha⟩ := exists_unitary_mul_unit hR' (v_eq_one_of_map_selfDualAddChar_to φE hψ)
  have hL_u := hL.omega_inv_comp u
  have hβ_eq : (AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp
      ((AddMonoidHom.mulLeft (u.val * a.val)).comp (adeleEquiv φE).toAddMonoidHom) =
      (AddMonoidHom.mulLeft (a.val : 𝔸f E')).comp (adeleEquiv φE).toAddMonoidHom := by
    apply AddMonoidHom.ext; intro z
    change u⁻¹.val * (u.val * a.val * adeleEquiv φE z) = a.val * adeleEquiv φE z
    have hu_inv : u⁻¹.val * u.val = 1 := congrArg Subtype.val (inv_mul_cancel u)
    rw [← mul_assoc, ← mul_assoc, hu_inv, one_mul]
  have hβ_surj : ∀ y ∈ stdLattice E' n, ∃ x ∈ stdLattice E n,
      ⇑((AddMonoidHom.mulLeft (u⁻¹ : unitary (𝔸f E')).val).comp
        ((AddMonoidHom.mulLeft (u.val * a.val)).comp (adeleEquiv φE).toAddMonoidHom)) ∘ x = y := by
    rw [hβ_eq]
    intro y hy
    refine ⟨fun i ↦ (adeleEquiv φE).symm ((a⁻¹ : (Ô E')ˣ).val.val * y i), fun i ↦ ?_, ?_⟩
    · exact (adeleEquiv_mem_Ô φE _).1 (by simpa using (Ô E').mul_mem (a⁻¹ : (Ô E')ˣ).val.2 (hy i))
    · funext i
      change (a.val : 𝔸f E') *
        adeleEquiv φE ((adeleEquiv φE).symm ((a⁻¹ : (Ô E')ˣ).val.val * y i)) = y i
      have ha_inv : (a.val : 𝔸f E') * (a⁻¹ : (Ô E')ˣ).val.val = 1 :=
        congrArg (fun t : Ô E' ↦ t.val) a.mul_inv
      rw [(adeleEquiv φE).apply_symm_apply, ← mul_assoc, ha_inv, one_mul]
  obtain ⟨c, hc⟩ := hL_u.exists_map_vacElem hβ_surj
  have h_move {f : 𝒮 V} {f' : 𝒮 V'} (h : V'.ω (1, (scalarFin n u)⁻¹) (L f) = c • f') :
      L f = c • V'.ω (1, scalarFin n u) f' := by
    simpa [rep_apply_apply, Prod.mk_one_one] using congrArg (V'.ω (1, scalarFin n u)) h
  refine ⟨c, u, h_move hc, fun Ψ hΨ ↦ h_move ?_⟩
  have hψ_a (z : 𝔸f E) : σ (selfDualAddChar E z) =
      selfDualAddChar E' ((a.val : 𝔸f E') * star (a.val : 𝔸f E') * adeleEquiv φE z) := by
    have hu_unit : u.val * star u.val = 1 := (Unitary.mem_iff.1 u.2).2
    have h1 : (u.val * (a.val : 𝔸f E')) * star (u.val * (a.val : 𝔸f E')) =
        (a.val : 𝔸f E') * star (a.val : 𝔸f E') := by
      rw [star_mul', mul_mul_mul_comm, hu_unit, one_mul]
    rw [← h1]
    exact hψ z
  have h_box_ind (y : n → 𝔸f E) :
      (fun x' : n → 𝔸f E' ↦ σ (schrodingerAct R y (boxIndicator n R) ((adeleEquiv φE).symm ∘ x'))) =
        schrodingerAct R' ((a.val : 𝔸f E') • (adeleEquiv φE ∘ y)) (boxIndicator n R') := by
    funext x'
    have h_cut (z' : n → 𝔸f E') :
        idem R' • (z' + (a.val : 𝔸f E') • (adeleEquiv φE ∘ y)) =
          idem R' • (z' + adeleEquiv φE ∘ y) := by
      funext i
      change idem R' * (z' i + (a.val : 𝔸f E') * adeleEquiv φE (y i)) =
        idem R' * (z' i + adeleEquiv φE (y i))
      rw [mul_add, mul_add, ← mul_assoc, ha]
    have h_box : σ (boxIndicator n R ((adeleEquiv φE).symm ∘ x' + y)) =
        boxIndicator n R' (x' + (a.val : 𝔸f E') • (adeleEquiv φE ∘ y)) := by
      classical
      have h_iff : ((adeleEquiv φE).symm ∘ x' + y) ∈ integralBox n R ↔
          (x' + (a.val : 𝔸f E') • (adeleEquiv φE ∘ y)) ∈ integralBox n R' := by
        change (∀ i, idem R * ((adeleEquiv φE).symm (x' i) + y i) ∈ Ô E) ↔
          ∀ i, idem R' * (x' i + (a.val : 𝔸f E') * adeleEquiv φE (y i)) ∈ Ô E'
        refine forall_congr' fun i ↦ ?_
        rw [← adeleEquiv_mem_Ô φE, map_mul, map_add, adeleEquiv_idem,
          (adeleEquiv φE).apply_symm_apply]
        have h_eq : idem R' * (x' i + (a.val : 𝔸f E') * adeleEquiv φE (y i)) =
            idem R' * (x' i + adeleEquiv φE (y i)) := by
          rw [mul_add, mul_add, ← mul_assoc, ha]
        rw [h_eq]
      simp only [boxIndicator, apply_ite σ, map_one, map_zero, h_iff]
    have h_phase :
        (a.val : 𝔸f E') * star (a.val : 𝔸f E') *
            adeleEquiv φE (half * star y ⬝ᵥ idem R • ((adeleEquiv φE).symm ∘ x' +
              ((adeleEquiv φE).symm ∘ x' + y))) =
          half * star ((a.val : 𝔸f E') • (adeleEquiv φE ∘ y)) ⬝ᵥ
            idem R' • (x' + (x' + (a.val : 𝔸f E') • (adeleEquiv φE ∘ y))) := by
      have h_adele :
          adeleEquiv φE (half * star y ⬝ᵥ idem R • ((adeleEquiv φE).symm ∘ x' +
              ((adeleEquiv φE).symm ∘ x' + y))) =
            half * star (adeleEquiv φE ∘ y) ⬝ᵥ idem R' • (x' + (x' + adeleEquiv φE ∘ y)) := by
        rw [dotProduct, dotProduct, map_mul, map_sum]
        have h_half : adeleEquiv φE (half : 𝔸f E) = (half : 𝔸f E') := by
          simp only [half, map_inv₀, adeleEquiv_algebraMap, map_ofNat]
        rw [h_half, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, Pi.add_apply, Pi.star_apply, Function.comp_apply, smul_eq_mul,
          map_mul, map_add, adeleEquiv_star, adeleEquiv_idem, (adeleEquiv φE).apply_symm_apply]
        rfl
      rw [h_adele]
      rw [← add_assoc x' x' ((a.val : 𝔸f E') • (adeleEquiv φE ∘ y)), h_cut, add_assoc x' x',
        star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      set D : 𝔸f E' := star (adeleEquiv φE ∘ y) ⬝ᵥ (x' + (x' + adeleEquiv φE ∘ y))
      calc (a.val : 𝔸f E') * star (a.val : 𝔸f E') * (half * (idem R' * D))
          = star (a.val : 𝔸f E') * half * (idem R' * (a.val : 𝔸f E')) * D := by ring
        _ = star (a.val : 𝔸f E') * half * idem R' * D := by rw [ha]
        _ = half * (star (a.val : 𝔸f E') * (idem R' * D)) := by ring
    simp only [schrodingerAct, LinearMap.pi_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul]
    rw [map_mul, hψ_a, h_phase, h_box]
  obtain ⟨d, rfl : ∑ y ∈ d.support, d y • schrodingerAct R y (boxIndicator n R) = Ψ⟩ :=
    mem_range_schrodingerCombination hR hΨ
  have h_conjCl : placeEquiv φE '' R.conjClosure = R'.conjClosure := by
    ext w
    simp only [Set.conjClosure, Set.mem_union, Set.mem_image, Set.mem_preimage, R']
    constructor
    · rintro ⟨u, hu | hu, rfl⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨star u, hu, by rw [placeEquiv_star]⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, hstar⟩)
      · exact ⟨u, Or.inl hu, rfl⟩
      · refine ⟨star u, Or.inr (by simpa using hu), ?_⟩
        rw [placeEquiv_star, hstar, star_star]
  have h_term (y : n → 𝔸f E) :
      V'.ω (1, (scalarFin n u)⁻¹) (L (V.schrodingerOp R (schrodingerAct R y (boxIndicator n R)) V.vacElem)) =
        c • V'.schrodingerOp R'
          (schrodingerAct R' ((a.val : 𝔸f E') • (adeleEquiv φE ∘ y)) (boxIndicator n R')) V'.vacElem := by
    have h_rho := hL_u.map_rho vacElem_mem_finitePart (idem R.conjClosure • y)
    rw [hβ_eq] at h_rho
    have h_comp : ⇑((AddMonoidHom.mulLeft (a.val : 𝔸f E')).comp (adeleEquiv φE).toAddMonoidHom) ∘
        (idem R.conjClosure • y) =
        idem R'.conjClosure • ((a.val : 𝔸f E') • (adeleEquiv φE ∘ y)) := by
      funext i
      change (a.val : 𝔸f E') * adeleEquiv φE (idem R.conjClosure * y i) =
        idem R'.conjClosure * ((a.val : 𝔸f E') * adeleEquiv φE (y i))
      rw [map_mul, adeleEquiv_idem, h_conjCl]
      ring
    rw [h_comp] at h_rho
    change V'.ω (1, (scalarFin n u)⁻¹) (L (V.ϱ (finVec (idem R.conjClosure • y)) V.vacElem)) =
      V'.ϱ (finVec (idem R'.conjClosure • ((a.val : 𝔸f E') • (adeleEquiv φE ∘ y))))
        (V'.ω (1, (scalarFin n u)⁻¹) (L V.vacElem)) at h_rho
    have hc' : V'.ω (1, (scalarFin n u)⁻¹) (L V.vacElem) = c • V'.vacElem := hc
    rw [schrodingerOp_schrodingerAct_boxIndicator hR,
      schrodingerOp_schrodingerAct_boxIndicator hR', projOn_vacElem, projOn_vacElem,
      h_rho, hc', map_smul]
  have h_sum :
      (fun x' : n → 𝔸f E' ↦
          σ ((∑ y ∈ d.support, d y • schrodingerAct R y (boxIndicator n R))
            ((adeleEquiv φE).symm ∘ x'))) =
        ∑ y ∈ d.support, σ (d y) •
          schrodingerAct R' ((a.val : 𝔸f E') • (adeleEquiv φE ∘ y)) (boxIndicator n R') := by
    funext x'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← congrFun (h_box_ind y) x']
  rw [h_sum, map_sum, map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, map_smul, _root_.smul_apply, _root_.smul_apply,
    map_smulₛₗ, map_smul, h_term y, smul_comm]

end WeilDataTransport

end TwoSpaceFieldTransport

/-- In `U(1) × U(n)` acting on matrices `n × 1` (`G.onHom`), right translation of `g` by the scalar
`z⁻¹` of `U(1)` is right translation of the image of `(g, h)` by the scalar `z`. -/
lemma onHom_mul_scalarFin_inv {E n : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
    [Fintype n]
    [DecidableEq n]
    (g : Gf E Unit) (h : Gf E n) (z : unitary (𝔸f E)) :
    G.onHom (s := 1) (s' := 1) ((1, g * scalarFin Unit z⁻¹), 1, h) =
      G.onHom ((1, g), 1, h) * (1, scalarFin (n × Unit) z) := by
  have h_scalar : G.onHom (s := 1) (s' := 1) ((1, scalarFin Unit z⁻¹), 1, scalarFin n 1) =
      (1, scalarFin (n × Unit) z) := by rw [onHom_scalarFin, one_div, inv_inv]
  simp [← h_scalar, ← map_mul]

/-- The space `Hom(W, V)` from the standard line `W` to the standard space `V` of rank `card n`;
its signs `homSigns 1 1`, the products of those of `W` and `V`, are all `1`. -/
abbrev stdLineHom (E n : Type) [Field E] [CMType E] [Fintype n] [DecidableEq n] :
    Space E (n × Unit) (homSigns 1 1) := (stdSpace E Unit).hom (stdSpace E n)

/-- **Two-space block-datum Galois law:** for any two CM fields `(E, Φ, W)` and `(E', Φ', W')`
linked by `φE : E ≃+* E'`, a `σ`-semilinear map `L : 𝒮 (stdLineHom E n) →ₛₗ[σ] 𝒮 (stdLineHom E' n)`
satisfying `ScalesTranslationsTo` along `β = b • adeleEquiv φE` and `hψ`, untwisted lift data `X`
on `E`, and conjugate data `Y` on `E'` with `Y.toLevelPlaces = X.toLevelPlaces.map φE`, `L` maps
`pairWeilFinite ... (g, h) X.descentPair.blockDatum` to an explicit scalar multiple of
`pairWeil ... ((1, gfEquiv φE Unit g * scalarFin Unit z⁻¹), 1, gfEquiv φE n h) Y.descentPair.blockDatum`. -/
lemma LValueData.map_pairWeilFinite_blockDatum {E E' n : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E'] [Fintype n] [DecidableEq n]
    {σ : ℂ ≃+* ℂ} (φE : E ≃+* E') {b : 𝔸f E'} {l : ℂ} {z : unitary (𝔸f E')}
    {L : 𝒮 (stdLineHom E n) →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 (stdLineHom E' n)}
    (hL_scale : (stdLineHom E n).ScalesTranslationsTo (stdLineHom E' n) σ
      ((AddMonoidHom.mulLeft b).comp (adeleEquiv φE).toAddMonoidHom) L)
    (hψ : ∀ t : 𝔸f E, σ (stdLattice.selfDualAddChar E t) =
      stdLattice.selfDualAddChar E' (b * star b * adeleEquiv φE t))
    (X : LValueData E n) (h_no_twist : IsEmpty X.TwistIndex)
    (hL_schrodinger : ∀ Ψ : (n × Unit → 𝔸f E) → ℂ, IsSchwartzBruhat X.places Ψ →
      L ((stdLineHom E n).schrodingerOp X.places Ψ (stdLineHom E n).vacElem) =
        l • (stdLineHom E' n).ω (1, scalarFin (n × Unit) z)
          ((stdLineHom E' n).schrodingerOp (placeEquiv φE '' X.places)
            (fun y ↦ σ (Ψ ((adeleEquiv φE).symm ∘ y))) (stdLineHom E' n).vacElem))
    {m : ℕ} (hm : Fintype.card n = 2 * m)
    (Y : LValueData E' n) (hY_places : Y.toLevelPlaces = X.toLevelPlaces.map φE)
    (hY_char : ∀ u : Gf E Unit,
      Y.u1Char.val (detFin 1 (gfEquiv φE Unit u)) = σ (X.u1Char.val (detFin 1 u)))
    (g : Gf E Unit) (h : Gf E n) :
    L (pairWeilFinite X.descentPair.W (stdSpace E n) X.descentPair.charW X.descentPair.charV
        (g, h) X.descentPair.blockDatum) =
      (l * Y.descentPair.charV.val (detFin 1 (scalarFin Unit z⁻¹)) *
          multiplierRatioTo σ (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).snd
            (G.onHom (s := Y.descentPair.signs) (s' := 1) (1, 1, gfEquiv φE n h)).snd) •
        pairWeil (stdSpace E' Unit) (stdSpace E' n) Y.descentPair.charW
          Y.descentPair.charV
          ((1, gfEquiv φE Unit g * scalarFin Unit z⁻¹), 1, gfEquiv φE n h)
          Y.descentPair.blockDatum := by
  classical
  let V : Space E (n × Unit) (homSigns 1 1) := stdLineHom E n
  let V' : Space E' (n × Unit) (homSigns 1 1) := stdLineHom E' n
  let ΨX : (n × Unit → 𝔸f E) → ℂ := residueDatum X.placeAt X.descentPair.residueBlockDatum
  let ΨY : (n × Unit → 𝔸f E') → ℂ := residueDatum Y.placeAt Y.descentPair.residueBlockDatum
  have hX_block : X.descentPair.blockDatum.val = V.schrodingerOp X.places ΨX V.vacElem := by
    simp only [DescentPair.blockDatum, places_levelModulus, liftFn_eq_residueDatum, V, ΨX]
  have hY_places' : Y.places = placeEquiv φE '' X.places := by
    rw [hY_places, LevelPlaces.map_places]
  have hY_block : Y.descentPair.blockDatum.val =
      V'.schrodingerOp (placeEquiv φE '' X.places) ΨY V'.vacElem := by
    rw [← hY_places']
    simp only [DescentPair.blockDatum, places_levelModulus, liftFn_eq_residueDatum, V', ΨY]
  have hΨ_conj : (fun y : n × Unit → 𝔸f E' ↦ σ (ΨX ((adeleEquiv φE).symm ∘ y))) = ΨY := by
    obtain ⟨S', d', μ', ψ', hμ'_weight, h_card', hψ'_unramified⟩ := Y
    obtain rfl : S' = X.toLevelPlaces.map φE := hY_places
    funext y
    have h_placeAt (i : X.ChosenIndex ⊕ X.TwistIndex) :
        (X.toLevelPlaces.map φE).placeAt i = placeEquiv φE (X.placeAt i) := by
      cases i <;> rfl
    have h_int_iff : (∀ (i : X.ChosenIndex ⊕ X.TwistIndex) (p : n × Unit),
        ((adeleEquiv φE).symm (y p)) (X.placeAt i) ∈ LocInt (X.placeAt i)) ↔
        (∀ (i : (X.toLevelPlaces.map φE).ChosenIndex ⊕ (X.toLevelPlaces.map φE).TwistIndex)
            (p : n × Unit),
          y p ((X.toLevelPlaces.map φE).placeAt i) ∈
            LocInt ((X.toLevelPlaces.map φE).placeAt i)) := by
      refine forall_congr' fun i ↦ forall_congr' fun p ↦ ?_
      rw [h_placeAt i]
      have hval : y p (placeEquiv φE (X.placeAt i)) =
          locMap φE.toRingHom ((placeEquiv φE).left_inv (X.placeAt i))
            ((adeleEquiv φE).symm (y p) (X.placeAt i)) := by
        simpa using adeleMap_apply (f := φE.toRingHom) (u := X.placeAt i)
          (w := placeEquiv φE (X.placeAt i)) ((placeEquiv φE).left_inv (X.placeAt i))
          ((adeleEquiv φE).symm (y p))
      rw [hval]
      exact (v_locMap_le_one_iff φE.toRingHom ((placeEquiv φE).left_inv (X.placeAt i))).symm
    have h_incl_iff :
        (∀ i : X.ChosenIndex,
          (vecToMatrix ((adeleEquiv φE).symm ∘ y) : Matrix n Unit (𝔸f E)).map
              (residueOrZero ∘ evalAt (X.chosenPlace i)) =
            inclMatrix (ResField (X.chosenPlace i))
              (arbitraryIndexEmbedding (h := card_pos_iff.1 X.one_lt_card.le))) ↔
        (∀ i : (X.toLevelPlaces.map φE).ChosenIndex,
          (vecToMatrix y : Matrix n Unit (𝔸f E')).map
              (residueOrZero ∘ evalAt ((X.toLevelPlaces.map φE).chosenPlace i)) =
            inclMatrix (ResField ((X.toLevelPlaces.map φE).chosenPlace i))
              (arbitraryIndexEmbedding (h := card_pos_iff.1 h_card'.le))) := by
      refine forall_congr' fun (i : X.ChosenIndex) ↦ ?_
      rw [← Matrix.ext_iff, ← Matrix.ext_iff]
      refine forall_congr' fun r ↦ forall_congr' fun c ↦ ?_
      have h_res : resFieldEquiv φE (X.chosenPlace i)
          (residueOrZero (((adeleEquiv φE).symm (y (r, c))) (X.chosenPlace i))) =
          residueOrZero (y (r, c) (placeEquiv φE (X.chosenPlace i))) := by
        simpa using resFieldEquiv_residueOrZero φE (X.chosenPlace i) ((adeleEquiv φE).symm (y (r, c)))
      have h_inc : resFieldEquiv φE (X.chosenPlace i)
          (inclMatrix (ResField (X.chosenPlace i))
            (arbitraryIndexEmbedding (h := card_pos_iff.1 X.one_lt_card.le)) r c) =
          inclMatrix (ResField (placeEquiv φE (X.chosenPlace i)))
            (arbitraryIndexEmbedding (h := card_pos_iff.1 h_card'.le)) r c := by
        simp only [inclMatrix, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
          apply_ite (resFieldEquiv φE (X.chosenPlace i)), map_one, map_zero]
      change residueOrZero (((adeleEquiv φE).symm (y (r, c))) (X.chosenPlace i)) = _ ↔
        residueOrZero (y (r, c) (placeEquiv φE (X.chosenPlace i))) =
          inclMatrix (ResField (placeEquiv φE (X.chosenPlace i)))
            (arbitraryIndexEmbedding (h := card_pos_iff.1 h_card'.le)) r c
      rw [← h_res, ← h_inc]
      exact (resFieldEquiv φE (X.chosenPlace i)).injective.eq_iff.symm
    let : IsEmpty (X.toLevelPlaces.map φE).TwistIndex := h_no_twist
    dsimp only [ΨX, ΨY, residueDatum, DescentPair.residueBlockDatum]
    simp only [univ_eq_empty, Finset.prod_empty, apply_ite σ, map_one, map_zero]
    exact if_congr h_int_iff (if_congr h_incl_iff rfl rfl) rfl
  have h_datum : L X.descentPair.blockDatum.val =
      l • V'.ω (1, scalarFin (n × Unit) z) Y.descentPair.blockDatum.val := by
    rw [hX_block, hY_block, ← hΨ_conj]
    exact hL_schrodinger ΨX (isSchwartzBruhat_residueDatum _ X.apart.star_ne)
  -- Factor `b = u_b * a_b` with `u_b : unitary (𝔸f E')` and `a_b : (Ô E')ˣ` to apply `map_omega_of_unitary`.
  obtain ⟨u_b, a_b, hb_eq, -⟩ := exists_unitary_mul_unit (R := (∅ : Set (FinPlace E')))
    disjoint_bot_left (v_eq_one_of_map_selfDualAddChar_to (σ := (σ : ℂ →+* ℂ)) φE hψ)
  have hβ_mem : ∀ x ∈ stdLattice E (n × Unit),
      ⇑((AddMonoidHom.mulLeft (u_b⁻¹ : unitary (𝔸f E')).val).comp
        ((AddMonoidHom.mulLeft b).comp (adeleEquiv φE).toAddMonoidHom)) ∘ x ∈
      stdLattice E' (n × Unit) := by
    intro x hx i
    change u_b⁻¹.val * (b * adeleEquiv φE (x i)) ∈ Ô E'
    have hu_inv : u_b⁻¹.val * u_b.val = 1 := congrArg Subtype.val (inv_mul_cancel u_b)
    rw [hb_eq, ← mul_assoc, ← mul_assoc, hu_inv, one_mul]
    exact (Ô E').mul_mem a_b.val.2 ((adeleEquiv_mem_Ô φE (x i)).2 (hx i))
  have hβ_surj : ∀ y ∈ stdLattice E' (n × Unit), ∃ x ∈ stdLattice E (n × Unit),
      ⇑((AddMonoidHom.mulLeft (u_b⁻¹ : unitary (𝔸f E')).val).comp
        ((AddMonoidHom.mulLeft b).comp (adeleEquiv φE).toAddMonoidHom)) ∘ x = y := by
    intro y hy
    refine ⟨fun i ↦ (adeleEquiv φE).symm ((a_b⁻¹ : (Ô E')ˣ).val.val * y i), fun i ↦ ?_, ?_⟩
    · exact (adeleEquiv_mem_Ô φE _).1 (by simpa using (Ô E').mul_mem (a_b⁻¹ : (Ô E')ˣ).val.2 (hy i))
    · funext i
      change u_b⁻¹.val * (b * adeleEquiv φE ((adeleEquiv φE).symm ((a_b⁻¹ : (Ô E')ˣ).val.val * y i))) = y i
      have hu_inv : u_b⁻¹.val * u_b.val = 1 := congrArg Subtype.val (inv_mul_cancel u_b)
      have ha_inv : (a_b.val : 𝔸f E') * (a_b⁻¹ : (Ô E')ˣ).val.val = 1 :=
        congrArg (fun t : Ô E' ↦ t.val) a_b.mul_inv
      rw [hb_eq, (adeleEquiv φE).apply_symm_apply, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        hu_inv, one_mul, ha_inv, one_mul]
  have hβ_refl : ∀ x : n × Unit → 𝔸f E,
      ⇑((AddMonoidHom.mulLeft (u_b⁻¹ : unitary (𝔸f E')).val).comp
        ((AddMonoidHom.mulLeft b).comp (adeleEquiv φE).toAddMonoidHom)) ∘ x ∈
      stdLattice E' (n × Unit) → x ∈ stdLattice E (n × Unit) := by
    intro x hx i
    have hxi : u_b⁻¹.val * (b * adeleEquiv φE (x i)) ∈ Ô E' := hx i
    have hu_inv : u_b⁻¹.val * u_b.val = 1 := congrArg Subtype.val (inv_mul_cancel u_b)
    rw [hb_eq, ← mul_assoc, ← mul_assoc, hu_inv, one_mul] at hxi
    have hmul : (a_b⁻¹ : (Ô E')ˣ).val.val * ((a_b.val : 𝔸f E') * adeleEquiv φE (x i)) ∈ Ô E' :=
      (Ô E').mul_mem (a_b⁻¹ : (Ô E')ˣ).val.2 hxi
    have ha_inv : (a_b⁻¹ : (Ô E')ˣ).val.val * (a_b.val : 𝔸f E') = 1 :=
      congrArg (fun t : Ô E' ↦ t.val) a_b.inv_mul
    rw [← mul_assoc, ha_inv, one_mul, adeleEquiv_mem_Ô] at hmul
    exact hmul
  have hβ_intertwine (k : Gf E (n × Unit)) (x : n × Unit → 𝔸f E) :
      ⇑((AddMonoidHom.mulLeft b).comp (adeleEquiv φE).toAddMonoidHom) ∘ (k.val.val *ᵥ x) =
        (gfEquiv φE (n × Unit) k).val.val *ᵥ
          (⇑((AddMonoidHom.mulLeft b).comp (adeleEquiv φE).toAddMonoidHom) ∘ x) := by
    change b • (adeleEquiv φE ∘ (k.val.val *ᵥ x)) =
      (gfEquiv φE (n × Unit) k).val.val *ᵥ (b • (adeleEquiv φE ∘ x))
    rw [gfEquiv_mulVec φE k x, mulVec_smul]
  -- Move `L` past `ω(g')` and `ω(h')`.
  let g₁ : Gf E' Unit := gfEquiv φE Unit g
  let h₁ : Gf E' n := gfEquiv φE n h
  let g' : Gf E (n × Unit) := (G.onHom (s := 1) (s' := 1) ((1, g), 1)).snd
  let h' : Gf E (n × Unit) := (G.onHom (s := 1) (s' := 1) (1, 1, h)).snd
  let g'' : Gf E' (n × Unit) := (G.onHom (s := 1) (s' := 1) ((1, g₁), 1)).snd
  let h'' : Gf E' (n × Unit) := (G.onHom (s := 1) (s' := 1) (1, 1, h₁)).snd
  have hg_eq : gfEquiv φE (n × Unit) g' = g'' := by
    simpa [g', g'', g₁, Prod.mk_one_one] using gfEquiv_onHom φE g (1 : Gf E n)
  have hh_eq : gfEquiv φE (n × Unit) h' = h'' := by
    simpa [h', h'', h₁, Prod.mk_one_one] using gfEquiv_onHom φE (1 : Gf E Unit) h
  have hg' : G.onHom (s := 1) (s' := 1) ((1, g), 1) = (1, g') := onHom_fin g 1
  have hh' : G.onHom (s := 1) (s' := 1) (1, 1, h) = (1, h') := onHom_fin 1 h
  have hg'' : G.onHom (s := 1) (s' := 1) ((1, g₁), 1) = (1, g'') := onHom_fin g₁ 1
  have hh'' : G.onHom (s := 1) (s' := 1) (1, 1, h₁) = (1, h'') := onHom_fin 1 h₁
  have h_onHom : G.onHom (s := 1) (s' := 1) ((1, g), 1, h) = (1, g') * (1, h') := by
    rw [← hg', ← hh', ← map_mul, mk_mul_mk, mul_one, one_mul]
  have h_onHom' : G.onHom (s := 1) (s' := 1) ((1, g₁), 1, h₁) = (1, g'') * (1, h'') := by
    rw [← hg'', ← hh'', ← map_mul, mk_mul_mk, mul_one, one_mul]
  let fY : 𝒮 V' :=
    V'.ω (G.onHom ((1, g₁ * scalarFin Unit z⁻¹), 1, h₁)) Y.descentPair.blockDatum.val
  have h_omega : L (V.ω (G.onHom ((1, g), 1, h)) X.descentPair.blockDatum.val) =
      (multiplierRatioTo σ g' g'' * multiplierRatioTo σ h' h'' * l) • fY := by
    have h_mem : X.descentPair.blockDatum.val ∈ V.finitePart := X.descentPair.blockDatum.prop
    have hfY : fY = V'.ω (1, g'') (V'.ω (1, h'')
        (V'.ω (1, scalarFin (n × Unit) z) Y.descentPair.blockDatum.val)) := by
      simp only [fY, onHom_mul_scalarFin_inv, h_onHom', map_mul, mul_apply_eq_comp]
    rw [hfY, h_onHom, map_mul, mul_apply_eq_comp,
      hL_scale.map_omega_of_unitary u_b hβ_mem hβ_surj hβ_refl
        (hg_eq ▸ hβ_intertwine g') (omega_mem_finitePart h' h_mem),
      hL_scale.map_omega_of_unitary u_b hβ_mem hβ_surj hβ_refl
        (hh_eq ▸ hβ_intertwine h') h_mem,
      h_datum]
    simp only [V', map_smul, smul_smul, mul_assoc]
  -- Two-space multiplier ratio identity: `multiplierRatioTo σ g' g'' = (σ(υ(u)) / υ'(u')) ^ m`.
  let u : unitary (𝔸 E) := detFin 1 g
  let u' : unitary (𝔸 E') := detFin 1 g₁
  let v' : unitary (𝔸 E') := detFin 1 (scalarFin Unit z⁻¹)
  have h_norm_g' : ‖finMultiplier g'‖ = ‖finMultiplier g''‖ :=
    hg_eq ▸ norm_finMultiplier_gfEquiv φE g'
  have h_norm_ginv : ‖finMultiplier g⁻¹‖ = ‖finMultiplier g₁⁻¹‖ := by
    simpa [g₁, map_inv] using norm_finMultiplier_gfEquiv φE g⁻¹
  have h_ratio : multiplierRatioTo σ g' g'' =
      (σ ((WeilData.upsilonU1 (E := E)).val u) / (WeilData.upsilonU1 (E := E')).val u') ^ m := by
    have h_pow : multiplierRatioTo σ g' g'' = (multiplierRatioTo σ g⁻¹ g₁⁻¹ ^ 2) ^ m := by
      rw [← pow_mul, ← hm, multiplierRatioTo_eq_div_of_norm_eq σ h_norm_g',
        multiplierRatioTo_eq_div_of_norm_eq σ h_norm_ginv,
        finMultiplier_onHom_left, finMultiplier_onHom_left, map_pow, div_pow]
    have h_det : detFin 1 g⁻¹ = u⁻¹ := map_inv G.det (1, g)
    have h_det' : detFin 1 g₁⁻¹ = u'⁻¹ := map_inv G.det (1, g₁)
    rw [h_pow, multiplierRatioTo_sq σ h_norm_ginv, h_det, h_det']
    simp [div_eq_mul_inv, mul_comm]
  have h_charV_conj :
      σ (X.descentPair.charV.val u) = Y.descentPair.charV.val u' * multiplierRatioTo σ g' g'' := by
    have h_char_u : Y.u1Char.val u' = σ (X.u1Char.val u) := hY_char g
    simp [h_ratio, rankTwist, hm, h_char_u, div_pow, field]
  let χX : ℂ := pairChar (s := 1) (s' := 1) X.descentPair.charW X.descentPair.charV ((1, g), 1, h)
  let χY : ℂ :=
    pairChar (s := 1) (s' := 1) Y.descentPair.charW Y.descentPair.charV
      ((1, g₁ * scalarFin Unit z⁻¹), 1, h₁)
  have hχX : χX = (X.descentPair.charV.val u : ℂ)⁻¹ := by simp [χX, DescentPair.charW, u]
  have hχY : χY = (Y.descentPair.charV.val u' * Y.descentPair.charV.val v' : ℂ)⁻¹ := by
    simp only [χY, pairChar_apply, ← one_mk_mul_one_mk g₁, map_mul]
    simp [DescentPair.charW, u', v']
  have h_char : σ χX * multiplierRatioTo σ g' g'' = Y.descentPair.charV.val v' * χY := by
    have h_ratio_ne : multiplierRatioTo σ g' g'' ≠ 0 := by simp [h_ratio]
    rw [hχX, hχY, map_inv₀, h_charV_conj]
    field_simp
  calc L (χX • V.ω (G.onHom ((1, g), 1, h)) X.descentPair.blockDatum.val)
    _ = (σ χX * multiplierRatioTo σ g' g'' * (multiplierRatioTo σ h' h'' * l)) • fY := by
      rw [map_smulₛₗ, h_omega, smul_smul, mul_assoc, mul_assoc]
      rfl
    _ = (l * Y.descentPair.charV.val v' * multiplierRatioTo σ h' h'') • χY • fY := by
      rw [h_char, smul_smul]
      ring_nf

/-- **Two-space, per-place conjugates of the lift over arbitrary CM fields `(E, Φ, W)` and
`(E', Φ', W')`** (no `PreservesCMType`): given `φE : E ≃+* E'`, `e : InfinitePlace E ≃ InfinitePlace E'`,
per-place jet scales `s₀ : InfinitePlace E → ℂ`, `t : InfinitePlace E' → ℂ`, finite-adelic scale
`b : 𝔸f E'` satisfying `hψ`, and a `σ`-semilinear map `L` satisfying `Space.IsJetConjugationToPi`
along `β = b • adeleEquiv φE` with `L vacElem ≠ 0`, there exist `l ≠ 0` and `u' : unitary (𝔸 E')`
such that for every untwisted `X : LValueData E n` on `S` of even rank `2 * m` and conjugate data
`Y : LValueData E' n` on `S.map φE`, the `σ`-conjugate of the `i`-th coordinate of
`(∏ τ, s₀ τ ^ X.rowLength τ) • X.trivialLift` at `h` equals
`(∏ τ, t (e τ) ^ X.rowLength τ) * (l * Y.descentPair.charV.val u') *
multiplierRatioTo σ (G.onHom (1, 1, h)).2 (G.onHom (1, 1, gfEquiv φE n h)).2` times the
`i ∘ e⁻¹`-th coordinate of `Y.trivialLift (gfEquiv φE n h)`. -/
lemma LValueData.map_trivialLift {E E' : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E']
    (n : Type) [Fintype n] [DecidableEq n]
    (S : LevelPlaces E) (h_no_twist : IsEmpty S.TwistIndex)
    {σ : ℂ ≃+* ℂ} (φE : E ≃+* E') {e : NumberField.InfinitePlace E ≃ NumberField.InfinitePlace E'}
    {s₀ : NumberField.InfinitePlace E → ℂ} {t : NumberField.InfinitePlace E' → ℂ} {b : 𝔸f E'}
    {L : 𝒮 (stdLineHom E n) →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 (stdLineHom E' n)}
    (hL_vac_ne : L (stdLineHom E n).vacElem ≠ 0)
    (hψ : ∀ z : 𝔸f E, σ (stdLattice.selfDualAddChar E z) =
      stdLattice.selfDualAddChar E' (b * star b * adeleEquiv φE z))
    (hL : (stdLineHom E n).IsJetConjugationToPi (stdLineHom E' n) σ e s₀ t
      ((AddMonoidHom.mulLeft b).comp (adeleEquiv φE).toAddMonoidHom) L) :
    ∃ (l : ℂ) (u : unitary (𝔸 E')),
      l ≠ 0 ∧
      ∀ {X : LValueData E n}
        {μ : AutChar E'} {ψ : (w : FinPlace E') → MulChar (ResField w) ℂ} {m : ℕ}
        (hμ_weight : μ.HasWeight
          (fun τ : NumberField.InfinitePlace E' ↦
            -(X.rowLength (e.symm τ) + Fintype.card n / 2 : ℕ)) ψ)
        (hψ_unramified : ∀ w : FinPlace E', w ∉ (X.toLevelPlaces.map φE).places → ψ w = 1)
        (_hX_places : X.toLevelPlaces = S),
        let Y : LValueData E' n :=
          { toLevelPlaces := X.toLevelPlaces.map φE
            rowLength := fun τ : NumberField.InfinitePlace E' ↦ X.rowLength (e.symm τ)
            u1Char := μ
            tamePart := ψ
            hasWeight := hμ_weight
            one_lt_card := X.one_lt_card
            unramified := hψ_unramified }
        ∀ (_hm : Fintype.card n = 2 * m)
          (_hμ : ∀ g : Gf E Unit,
            μ.val (detFin 1 (gfEquiv φE Unit g)) = σ (X.u1Char.val (detFin 1 g)))
          (h : Gf E n) (i : WeylIndex n X.descentPair.columnCount),
          σ (((∏ τ : NumberField.InfinitePlace E, s₀ τ ^ X.rowLength τ) •
              X.trivialLift) h i) =
            (∏ τ : NumberField.InfinitePlace E, t (e τ) ^ X.rowLength τ) *
              (l * Y.descentPair.charV.val u) *
              multiplierRatioTo σ (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).snd
                (G.onHom (s := Y.descentPair.signs) (s' := 1) (1, 1, gfEquiv φE n h)).snd *
              Y.trivialLift (gfEquiv φE n h) fun τ : NumberField.InfinitePlace E' ↦ i (e.symm τ) := by
  have hS_disjoint : S.places.IsConjDisjoint := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact S.apart.star_ne i j hj.symm
  obtain ⟨l, z, h_vac, hL_schrodinger⟩ :=
    hL.scalesTranslations.exists_map_schrodingerOp_to φE hψ hS_disjoint
  have hl : l ≠ 0 := fun hl0 ↦ hL_vac_ne (by rw [h_vac, hl0, zero_smul])
  refine ⟨l, detFin 1 (scalarFin Unit z⁻¹), hl, ?_⟩
  rintro X μ ψ m hμ_weight hψ_unramified rfl Y hm hμ h i
  set sProd : ℂ := ∏ τ : InfinitePlace E, s₀ τ ^ X.rowLength τ
  set tProd : ℂ := ∏ τ : InfinitePlace E, t (e τ) ^ X.rowLength τ
  set h₁ : Gf E' n := gfEquiv φE n h
  set c : ℂ := tProd * (l * Y.descentPair.charV.val (detFin 1 (scalarFin Unit z⁻¹))) *
    multiplierRatioTo σ (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).snd
      (G.onHom (s := Y.descentPair.signs) (s' := 1) (1, 1, h₁)).snd
  set i' : WeylIndex n Y.descentPair.columnCount := fun τ : InfinitePlace E' ↦ i (e.symm τ)
  suffices h_term : ∀ g : Gf E Unit, σ sProd * σ (X.kernelForm g h i) =
      c * Y.kernelForm (gfEquiv φE Unit g * scalarFin Unit z⁻¹) h₁ i' by
    have hX_sum : (sProd • X.trivialLift) h i =
        sProd * stdClassSum X.chosenLevel fun g ↦ X.kernelForm g h i :=
      congrArg (sProd * ·) (map_classSum (LinearMap.proj i ∘ₗ evalForm h) X.kernelForm)
    have hY_sum : Y.trivialLift h₁ i' =
        stdClassSum Y.chosenLevel fun g' ↦ Y.kernelForm (g' * scalarFin Unit z⁻¹) h₁ i' := by
      rw [Y.trivialLift_eq_stdClassSum_translate (scalarFin Unit z⁻¹)]
      exact map_classSum (LinearMap.proj i' ∘ₗ evalForm h₁) _
    have h_cs : stdClassSum Y.chosenLevel (fun g' ↦ c * Y.kernelForm (g' * scalarFin Unit z⁻¹) h₁ i') =
        stdClassSum X.chosenLevel (fun g ↦ c * Y.kernelForm (gfEquiv φE Unit g * scalarFin Unit z⁻¹) h₁ i') := by
      obtain ⟨hY_left, hY_right⟩ := Y.kernelForm_invariant
      have h_left_Y (γ : Gf E' Unit) (hγ : γ ∈ stdRatPoints) (g' : Gf E' Unit) :
          c * Y.kernelForm (γ * g') h₁ i' = c * Y.kernelForm g' h₁ i' :=
        congrArg (fun F : Y.descentPair.FormV ↦ c * F h₁ i') (hY_left γ hγ g')
      have h_right_Y (k : Gf E' Unit) (hk : k ∈ Y.chosenLevel) (g' : Gf E' Unit) :
          c * Y.kernelForm (g' * k) h₁ i' = c * Y.kernelForm g' h₁ i' :=
        congrArg (fun F : Y.descentPair.FormV ↦ c * F h₁ i') (hY_right hk g')
      refine classSum_map_mulEquiv (gfEquiv φE Unit) stdRatPoints X.chosenLevel
        stdRatPoints Y.chosenLevel
        (gfEquiv_mem_stdRatPoints φE) (gfEquiv_mem_chosenLevel φE X.toLevelPlaces) _ _
        (fun γ hγ g' ↦ by
          rw [mul_assoc γ g']
          exact h_left_Y γ hγ (g' * scalarFin Unit z⁻¹))
        (fun k hk g' ↦ by
          have h2 : g' * k * scalarFin Unit z⁻¹ = (g' * scalarFin Unit z⁻¹) * k := by
            rw [mul_assoc, (Seesaw.commute_scalarFin k).eq.symm, ← mul_assoc]
          rw [h2]
          exact h_right_Y k hk (g' * scalarFin Unit z⁻¹))
        (fun _ ↦ rfl)
    rw [hX_sum, hY_sum, map_mul, map_classSum, mul_classSum, mul_classSum]
    change stdClassSum X.chosenLevel (fun g ↦ σ sProd * σ (X.kernelForm g h i)) =
      stdClassSum Y.chosenLevel (fun g' ↦ c * Y.kernelForm (g' * scalarFin Unit z⁻¹) h₁ i')
    rw [h_cs]
    exact congrArg (stdClassSum X.chosenLevel) (funext h_term)
  intro g
  let V : Space E (n × Unit) (homSigns 1 1) := stdLineHom E n
  let V' : Space E' (n × Unit) (homSigns 1 1) := stdLineHom E' n
  let f : V.finitePart := pairWeilFinite (stdSpace E Unit) (stdSpace E n)
    X.descentPair.charW X.descentPair.charV (g, h) X.descentPair.blockDatum
  calc σ sProd * σ (X.kernelForm g h i)
    _ = σ ((schurJet X.descentPair.columnCount (V.jetSeriesPi s₀ f) *ᵥ 1) i) := by
      rw [← map_mul, V.jetSeriesPi_eq_rescale_jetSeries_one,
        ← X.schurJet_rescale_jetSeries_eq_kernelForm]
      rfl
    _ = (schurJet X.descentPair.columnCount ((V.jetSeriesPi s₀ f).map (σ : ℂ →+* ℂ)) *ᵥ 1) i := by
      simp [mulVec, dotProduct, ← map_schurJet X.isLiftWeight]
    _ = (schurJet Y.descentPair.columnCount (V'.jetSeriesPi t (L f)) *ᵥ 1) i' := by
      rw [hL.isJetConjugate f f.prop, schurJet_rename_perm X.isLiftWeight.1 e, submatrix_mulVec_equiv]
      rfl
    _ = c * Y.kernelForm (gfEquiv φE Unit g * scalarFin Unit z⁻¹) h₁ i' := by
      have h_Lf : L f.val =
          (l * Y.descentPair.charV.val (detFin 1 (scalarFin Unit z⁻¹)) *
              multiplierRatioTo σ (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).snd
                (G.onHom (s := Y.descentPair.signs) (s' := 1) (1, 1, h₁)).snd) •
            pairWeil (stdSpace E' Unit) (stdSpace E' n) Y.descentPair.charW
              Y.descentPair.charV ((1, gfEquiv φE Unit g * scalarFin Unit z⁻¹), 1, h₁)
              Y.descentPair.blockDatum :=
        X.map_pairWeilFinite_blockDatum φE hL.scalesTranslations hψ h_no_twist hL_schrodinger
          hm Y rfl hμ g h
      rw [h_Lf, map_smul, map_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul,
        V'.jetSeriesPi_eq_rescale_jetSeries_one, Y.schurJet_rescale_jetSeries_eq_kernelForm]
      have h_prod_eq : ∏ τ : InfinitePlace E', t τ ^ Y.rowLength τ = tProd := by
        simpa [tProd, Y] using (Equiv.prod_comp e fun τ : InfinitePlace E' ↦
          t τ ^ X.rowLength (e.symm τ)).symm
      rw [h_prod_eq]
      ring

end CharacterLiftGalois

end New

end
