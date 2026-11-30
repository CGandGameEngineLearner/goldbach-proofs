import Lib.DiscreteSeries.Character.FormalDegree
import New.Determinant.AuxiliaryForms.DeepLevelPoincarePeriod
import New.Spanning.Bessel.CutTailBound
import New.Spanning.Bessel.SchurBound
import New.Spanning.Frames.RealBandLimits
import New.Spanning.Unfolding.Climbing
import New.UpperBound.Objects.Rows

/-!
# Filling data from admissible data, with Bessel systems at the real places

The filling theorem is stated for abstract data (`New.Filling`). This file builds such data from
admissible data D (`New.Data`). At each real place it constructs a Bessel system of the type fixed
by D. It then assembles these systems, the relevant primes and places, and the level `D.levelX 0`
into the filling data. It identifies that level with the preimage of the level K(M) of
`New.Filling.principalLevel`: here M = p₀ p₁, and K(M) includes a congruence modulo π.

## Main definitions and results

* `New.Data.exists_besselSystem`: the Bessel function at a real place, with its normalisation,
  Schur's bound, decay, cut and local bounds. That its coordinates are orthonormal is
  `New.BesselSystem.orthonormal`, in `New.Spanning.Bessel.Orthonormality`.
* `New.Data.filling`: the prime `New.Data.N`, the primes p₀, p₁ (field `levelPrime`) with their
  chosen places, the level `D.levelX 0` and a Bessel system at each infinite place.
* `New.Data.levelX_zero_eq_comap`: the level `D.levelX 0` is the preimage of the principal
  congruence subgroup K(M), that is `New.Filling.principalLevel`.

Notions from other files:
* `New.Data.piNIdele`: the principal finite idele of `π`, where `N = π π̄`; `New.Data.piNPlaces` is
  the set of places dividing `π`.
* `New.Data.piM`: the conjugate of the integer `D.piMBar` of norm `p₀ p₁`; the chosen places are its
  prime divisors.

## Relation to the literature

At a real place, integrals of a Bessel function on an indefinite unitary group against its
translates have Fourier transforms decaying beyond a band; the bounds themselves are proved in the
imported files. These integrals replace Petersson's J-Bessel kernel in showing that few translates
almost span the target forms. Rank one is classical, and Bessel kernels are studied for GL(n) and
GSp(4).

Related work: Petersson, Über die Entwicklungskoeffizienten der automorphen Formen, 1932; NIST DLMF
§10.22; Baruch, Bessel distributions on the open cell, 2001–2004; Comtat et al., Effective Kuznetsov
trace formula for GSp(4), 2025.
-/

namespace New.Data

/-!
## Bessel systems at the real places

The Bessel function at each real place is built at a stationary point given by
`New.DiscreteSeries.IsSteep.exists_stationary_point`.
-/

section BesselSystemExists

open MeasureTheory Matrix Finset Fintype Filling RealPlace DiscreteSeries Norms.L2Operator CStarRing
  MatrixOrder ConjAct

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

lemma card_X₀ : Fintype.card (D.X 0) = D.k := by grind [card_X, n]

/-- An orthonormal frame with the signs of `Y₀`. -/
noncomputable instance unitarySignFrameY : UnitarySignFrame D.shape (D.signsY 0 ·) :=
  Nonempty.some <|
  -- For a string of length `2 ϱ + 1`, `exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix` asks
  -- for `ϱ + 1` minus signs.
  have ⟨p, hp_form, hp_unitary⟩ := Seesaw.exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix
    D.shape.besselIndexEquiv (.id ℂ)
    one_pos ((D.negCount_gridSigns false 0 0).trans (by grind))
  ⟨{ matrix := (.mkOfMulEqOne _ _ (hp_unitary rfl))⁻¹
     gram_eq := by
       -- The two Gram matrices agree entry by entry.
       convert! hp_form
       simp [← ext_iff, gradedGram, Shape.besselIndexEquiv, splitGram, middleGram, Fin.rev,
         Matrix.one_apply]
       lia
     mem_unitary := ⟨hp_unitary rfl, Units.inv_mul _⟩ }⟩

/-- The Schur matrices of weight `w`, written in an orthonormal basis for their Gram form, give a
continuous unitary representation of U(n), with n = `𝔰.κ`, which is conjugate to the transposed
Schur matrices of transposes and is irreducible: only scalars commute with it. If `u` is the
Harish-Chandra parameter of the weight `w`, then `dsCoeff`, the coefficient attached to `u`, is a
diagonal matrix coefficient of it, seen as operators by `besselValueRep`. -/
lemma exists_unitary_schur_rep {𝔰 : Shape} {w : Unit → ℕ → ℕ} {u : Unit → HCParam (n := 𝔰.κ) 1}
    (hu : IsHCParam w 0 u) :
    ∃ rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup (WeylIndex 𝔰.κ w) ℂ,
      -- (a) `rep` is conjugate to the transposed Schur matrices of the transposes
      (∃ C : (Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ)ˣ, ∀ h : U 1,
        C.val * (rep h).val = (schur w fun _ : Unit ↦ h.val.valᵀ)ᵀ * C.val) ∧
      -- (b) only scalars commute with `rep`
      (∀ M : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ,
        (∀ h : U 1, Commute M (rep h).val) → M ∈ Set.range (scalar (WeylIndex 𝔰.κ w))) ∧
      -- (c) continuity
      Continuous rep ∧
      -- (d) `dsCoeff` is a diagonal matrix coefficient
      ∃ v : EuclideanSpace ℂ (WeylIndex 𝔰.κ w), ∀ k : U 1,
        inner ℂ v ((besselValueRep rep k).val v) = (u ()).dsCoeff k := by
  -- Write the positive definite Gram matrix as `star B * B` and conjugate the Schur matrices by
  -- `B`: adjointness for the Gram form becomes adjointness for the standard form.
  obtain ⟨_, ⟨B, rfl⟩, h_gram⟩ : ∃ b : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ,
      IsUnit b ∧ weylGramOver = star b * b :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp weylGramOver_posDef.isStrictlyPositive
  let φ :=
    MulSemiringAction.toAlgEquiv ℂ (Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ) (toConjAct B)
  have hφ (A : Matrix (WeylIndex 𝔰.κ w) (WeylIndex 𝔰.κ w) ℂ) : φ A = B.val * A * B.val⁻¹ := by
    simp [φ, units_smul_def]
  have h_unitary (g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      φ (schur w fun _ : Unit ↦ g.val.val) ∈ unitaryGroup (WeylIndex 𝔰.κ w) ℂ := by
    -- The Schur matrix of a unitary `g` keeps the Gram form.
    have h_form : (schur w fun _ : Unit ↦ g.val.val)ᴴ *
        (weylGramOver * schur w fun _ : Unit ↦ g.val.val) = weylGramOver (R := ℂ) := by
      simpa [← U.inv_val_eq_conjTranspose] using GL.schur_conjTranspose_weylGram_schur .refl
        (κ := w) (fun _ : Unit ↦ g.val.val) (fun _ : Unit ↦ g.val.val)
    rw [mem_unitaryGroup_iff', hφ]
    simpa [h_gram, star_eq_conjTranspose, conjTranspose_nonsing_inv, mul_assoc] using
      congrArg (fun A ↦ B.valᴴ⁻¹ * A * B.val⁻¹) h_form
  let rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup (WeylIndex 𝔰.κ w) ℂ :=
    .mk' (fun g ↦ ⟨φ (schur w fun _ : Unit ↦ g.val.val), h_unitary g⟩) (by simp [schur_mul_left])
  refine ⟨rep, ⟨star B, fun g ↦ ?_⟩, fun M hM ↦ ?_, ?_,
    .toLp 2 (B.val *ᵥ highestVector w u), fun k ↦ ?_⟩
  · -- `star B = weylGramOver * B⁻¹`, so this is adjointness for the Gram form.
    have h_adjoint : (weylGramOver * schur w fun _ : Unit ↦ g.val.val) =
        (schur w fun _ : Unit ↦ g.val.valᵀ)ᵀ * weylGramOver := weylGramOver_mul_schur (R := ℂ) _
    rw [h_gram] at h_adjoint
    simp [rep, hφ, ← mul_assoc, h_adjoint]
  · -- Schur's lemma for `φ.symm M`.
    obtain ⟨c, hc⟩ : φ.symm M ∈ Set.range (scalar (WeylIndex 𝔰.κ w)) :=
      mem_range_scalar_of_commute_schur fun g hg ↦ by
        simpa [rep] using! (hM (U.of isUnit_one (g ()) (by simp [hg]))).map φ.symm
    exact ⟨c, (φ.commutes c).symm.trans (φ.eq_symm_apply.mp hc)⟩
  · refine Continuous.subtype_mk ?_ h_unitary
    simp only [hφ]
    fun_prop
  · -- The coefficient at `B x`, with `x` the highest vector, is that of `x` for the Gram form: a
    -- product of principal minors of `k` in the decreasing order `p` of `u ()`, as is `dsCoeff` on
    -- this group.
    obtain ⟨p, hp⟩ := exists_equiv_decreasingPosition (hu ()).1
    set x : WeylIndex 𝔰.κ w → ℂ := highestVector w u with hx
    calc _ = star (B.val *ᵥ x) ⬝ᵥ φ (schur w fun _ : Unit ↦ k.val.val) *ᵥ B.val *ᵥ x :=
          dotProduct_comm _ _
      _ = x ⬝ᵥ weylGramOver *ᵥ (schur w fun _ : Unit ↦ k.val.val) *ᵥ x := by
          simp [hx, hφ, h_gram, star_mulVec, star_highestVector, dotProduct_mulVec, mul_assoc,
            star_eq_conjTranspose]
      _ = (u ()).dsCoeff k := by
          simpa [hx, weylRep, hp, highestVector, funext (hu.lowestKType_eq _),
            dsCoeff_of_mem_maxCompactU (hu.hasGap () 0) (k := ⟨k, _⟩) k.prop] using!
            weylRep_coeff_eq_prod_weightMinors (κ := w) (e := 0) (fun _ : Unit ↦ p) _

/-- If every positive root difference `(l i - l j) / 2` (for `l j < l i`) is at most `M ≥ 1`, then
Weyl's dimension polynomial at `l` is at most `M ^ (card n).choose 2 / ∏ i < card n, i!`. -/
lemma _root_.New.weylDimensionPoly_le {n : Type} [Fintype n]
    {l : n → ℤ} {M : ℝ} (hM : 1 ≤ M)
    (h_diff : ∀ i j : n, l j < l i → (l i - l j : ℝ) / 2 ≤ M) :
    weylDimensionPoly l ≤ M ^ (Fintype.card n).choose 2 /
      ∏ i ∈ Finset.range (Fintype.card n), (i.factorial : ℝ) := by
  classical
  let S : Finset (n × n) := univ.filter fun p : n × n ↦ l p.2 < l p.1
  have h_prod : ∏ i : n, ∏ j : n with l j < l i, (l i - l j : ℝ) / 2 =
      ∏ p ∈ S, (l p.1 - l p.2 : ℝ) / 2 := by
    simp only [S, Finset.prod_filter]
    exact (Fintype.prod_prod_type' _).symm
  have h_card : S.card ≤ (Fintype.card n).choose 2 := by
    have h_disj : Disjoint S (S.map (Equiv.prodComm n n).toEmbedding) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Finset.mem_map] at hp'
      obtain ⟨q, hq, rfl⟩ := hp'
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
        Equiv.prodComm_apply, Prod.swap] at hp hq
      omega
    have h_sub : S ∪ S.map (Equiv.prodComm n n).toEmbedding ⊆ (univ : Finset n).offDiag := by
      intro p hp
      rw [Finset.mem_union, Finset.mem_map] at hp
      rw [Finset.mem_offDiag]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      rcases hp with hp | ⟨q, hq, rfl⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rintro h; rw [h] at hp; exact lt_irrefl _ hp
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.swap]
        rintro h; rw [h] at hq; exact lt_irrefl _ hq
    have h_two : 2 * S.card ≤ Fintype.card n * (Fintype.card n - 1) := by
      calc 2 * S.card = S.card + (S.map (Equiv.prodComm n n).toEmbedding).card := by
            rw [Finset.card_map, two_mul]
        _ = (S ∪ S.map (Equiv.prodComm n n).toEmbedding).card :=
            (Finset.card_union_of_disjoint h_disj).symm
        _ ≤ (univ : Finset n).offDiag.card := Finset.card_le_card h_sub
        _ = Fintype.card n * Fintype.card n - Fintype.card n := by
            rw [Finset.offDiag_card, Finset.card_univ]
        _ = Fintype.card n * (Fintype.card n - 1) := by rw [Nat.mul_sub_one]
    rw [Nat.choose_two_right]
    omega
  have h_num : ∏ p ∈ S, (l p.1 - l p.2 : ℝ) / 2 ≤ M ^ (Fintype.card n).choose 2 := by
    calc ∏ p ∈ S, (l p.1 - l p.2 : ℝ) / 2
        ≤ ∏ _ ∈ S, M := Finset.prod_le_prod₀
          (fun p hp ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have : (l p.2 : ℝ) < (l p.1 : ℝ) := Int.cast_lt.2 hp
            linarith)
          (fun p hp ↦ h_diff p.1 p.2 (Finset.mem_filter.1 hp).2)
      _ = M ^ S.card := Finset.prod_const M
      _ ≤ M ^ (Fintype.card n).choose 2 := pow_le_pow_right₀ hM h_card
  rw [weylDimensionPoly, h_prod]
  exact div_le_div_of_nonneg_right h_num (Finset.prod_nonneg fun i _ ↦ by positivity)

/-- If the parameter `D.paramW v` of the discrete series at the place `v` has entries of size at
most `3 a`, then Weyl's dimension polynomial at it is at most `(3 a) ^ r.choose 2 / ∏ i < r, i!`,
where `a` is the size parameter of D and `r` is the number of its row indices. -/
lemma weylDimensionPoly_paramW_le (v : D.Φ)
    (h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a)) :
    weylDimensionPoly (D.paramW v) ≤
      (3 * D.a : ℝ) ^ (D.r.choose 2) / ∏ i ∈ Finset.range D.r, (i.factorial : ℝ) := by
  have hM : (1 : ℝ) ≤ (3 * D.a : ℝ) := by
    have ha : 1 ≤ D.a := D.nat_le_of_hasLogBound
    have : (1 : ℝ) ≤ D.a := mod_cast ha
    linarith
  have h_diff : ∀ i j : D.RowIndex, D.paramW v j < D.paramW v i →
      (D.paramW v i - D.paramW v j : ℝ) / 2 ≤ (3 * D.a : ℝ) := fun i j _ ↦ by
    have hi := h_abs i
    have hj := h_abs j
    rify at hi hj
    have h1 := (abs_le.1 hi).2
    have h2 := (abs_le.1 hj).1
    linarith
  simpa [D.card_rowIndex] using weylDimensionPoly_le hM h_diff

/-- Exact formula for the quotient of the volumes of `U(k)` and `U(r)` for `k ≤ r`:
`volU k / volU r = (∏_{k ≤ i < r} i!) / (2 ^ (r - k) * π ^ (∑_{k ≤ i < r} (i + 1)))`. -/
lemma _root_.New.volU_div_volU_eq {k r : ℕ} (hkr : k ≤ r) :
    volU k / volU r =
      (∏ i ∈ Ico k r, (i.factorial : ℝ)) /
        (2 ^ (r - k) * Real.pi ^ (∑ i ∈ Ico k r, (i + 1))) := by
  calc volU k / volU r = ∏ i ∈ Ico k r, (sphereDensity (i + 1) 1)⁻¹ := by
        rw [volU.eq_1 r, ← prod_range_mul_prod_Ico _ hkr, ← volU, prod_inv_distrib,
          div_mul_cancel_left₀ (volU_pos _).ne']
    _ = ∏ i ∈ Ico k r, (i.factorial : ℝ) / (2 * Real.pi ^ (i + 1)) :=
        prod_congr rfl fun i _ ↦ by simp [sphereDensity, div_eq_mul_inv]
    _ = (∏ i ∈ Ico k r, (i.factorial : ℝ)) /
          (2 ^ (r - k) * Real.pi ^ (∑ i ∈ Ico k r, (i + 1))) := by
        rw [prod_div_distrib, prod_mul_distrib, prod_const, Nat.card_Ico, prod_pow_eq_pow_sum]

/-- Exact formula for `𝔰.scaledVolumeRatio`: the factor `π ^ ((2 ϱ + 1) k)` cancels identically
against the denominator of `volU k / volU r`, leaving
`(∏_{k ≤ i < r} i!) / (2 ^ (2 ϱ + 1) * π ^ ((ϱ + 1) * (2 ϱ + 1)))`. -/
lemma _root_.New.Shape.scaledVolumeRatio_eq (𝔰 : Shape) :
    𝔰.scaledVolumeRatio =
      (∏ i ∈ Ico 𝔰.k 𝔰.r, (i.factorial : ℝ)) /
        (2 ^ (2 * 𝔰.ϱ + 1) * Real.pi ^ ((𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1))) := by
  have h_r : 𝔰.r = 𝔰.k + (2 * 𝔰.ϱ + 1) := by
    change Fintype.card 𝔰.BesselIndex = Fintype.card 𝔰.κ + (2 * 𝔰.ϱ + 1)
    simp +arith
  have hkr : 𝔰.k ≤ 𝔰.r := by omega
  have h_sub : 𝔰.r - 𝔰.k = 2 * 𝔰.ϱ + 1 := by omega
  have h_sum : ∑ i ∈ Ico 𝔰.k 𝔰.r, (i + 1) =
      (2 * 𝔰.ϱ + 1) * 𝔰.k + (𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1) := by
    rw [Finset.sum_Ico_eq_sum_range, h_sub]
    have h_tri : ∑ x ∈ Finset.range (2 * 𝔰.ϱ + 1), (x + 1) = (𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one, Nat.add_sub_cancel]
      have h_div : (2 * 𝔰.ϱ + 1) * (2 * 𝔰.ϱ) / 2 = (2 * 𝔰.ϱ + 1) * 𝔰.ϱ := by
        rw [← mul_assoc, mul_right_comm, Nat.mul_div_cancel _ two_pos]
      rw [h_div]
      ring
    calc ∑ x ∈ Finset.range (2 * 𝔰.ϱ + 1), (𝔰.k + x + 1)
        = ∑ x ∈ Finset.range (2 * 𝔰.ϱ + 1), (𝔰.k + (x + 1)) := by
          refine Finset.sum_congr rfl fun x _ ↦ by omega
      _ = (2 * 𝔰.ϱ + 1) * 𝔰.k + ∑ x ∈ Finset.range (2 * 𝔰.ϱ + 1), (x + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = (2 * 𝔰.ϱ + 1) * 𝔰.k + (𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1) := by rw [h_tri]
  rw [Shape.scaledVolumeRatio, volU_div_volU_eq hkr, h_sub, h_sum, pow_add]
  have h_pi : Real.pi ^ ((2 * 𝔰.ϱ + 1) * 𝔰.k) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  field_simp [h_pi]
  ring

/-- Generic Weyl dimension × scaled volume ratio bound for ANY shape `𝔰` and ANY discrete-series
parameter `param : 𝔰.BesselIndex → ℤ` bounded by `L₀ ≥ 1` (zero `Data P` or `D.paramW` dependence;
`actual-bessel-fit.md` §4). The upper superfactorial `∏_{k ≤ i < r} i!` cancels identically between
`weylDimensionPoly` and `scaledVolumeRatio`. -/
lemma _root_.New.weylDimensionPoly_mul_scaledVolumeRatio_le {𝔰 : Shape}
    {param : 𝔰.BesselIndex → ℤ} {L₀ : ℕ} (hL₀ : 1 ≤ L₀)
    (h_abs : ∀ i : 𝔰.BesselIndex, |param i| ≤ (L₀ : ℤ)) :
    weylDimensionPoly param * 𝔰.scaledVolumeRatio ≤
      (L₀ : ℝ) ^ (𝔰.r.choose 2) /
        (2 ^ (2 * 𝔰.ϱ + 1) * Real.pi ^ ((𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1)) *
          ∏ i ∈ Finset.range 𝔰.k, (i.factorial : ℝ)) := by
  have hM : (1 : ℝ) ≤ (L₀ : ℝ) := mod_cast hL₀
  have h_diff : ∀ i j : 𝔰.BesselIndex, param j < param i →
      (param i - param j : ℝ) / 2 ≤ (L₀ : ℝ) := fun i j _ ↦ by
    have hi := h_abs i
    have hj := h_abs j
    rify at hi hj
    have h1 := (abs_le.1 hi).2
    have h2 := (abs_le.1 hj).1
    linarith
  have h_weyl : weylDimensionPoly param ≤
      (L₀ : ℝ) ^ (𝔰.r.choose 2) / ∏ i ∈ Finset.range 𝔰.r, (i.factorial : ℝ) :=
    weylDimensionPoly_le hM h_diff
  have h_nonneg : 0 ≤ 𝔰.scaledVolumeRatio :=
    mul_nonneg (div_pos (volU_pos _) (volU_pos _)).le (by positivity)
  have hkr : 𝔰.k ≤ 𝔰.r := by
    change Fintype.card 𝔰.κ ≤ Fintype.card 𝔰.BesselIndex
    simp +arith
  have h_ico_ne : (∏ i ∈ Ico 𝔰.k 𝔰.r, (i.factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 i.factorial_ne_zero
  calc weylDimensionPoly param * 𝔰.scaledVolumeRatio
      ≤ ((L₀ : ℝ) ^ (𝔰.r.choose 2) /
          ∏ i ∈ Finset.range 𝔰.r, (i.factorial : ℝ)) * 𝔰.scaledVolumeRatio :=
        mul_le_mul_of_nonneg_right h_weyl h_nonneg
    _ = ((L₀ : ℝ) ^ (𝔰.r.choose 2) /
          ((∏ i ∈ Finset.range 𝔰.k, (i.factorial : ℝ)) *
            ∏ i ∈ Ico 𝔰.k 𝔰.r, (i.factorial : ℝ))) *
          ((∏ i ∈ Ico 𝔰.k 𝔰.r, (i.factorial : ℝ)) /
            (2 ^ (2 * 𝔰.ϱ + 1) * Real.pi ^ ((𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1)))) := by
        rw [Finset.prod_range_mul_prod_Ico _ hkr, Shape.scaledVolumeRatio_eq]
    _ = (L₀ : ℝ) ^ (𝔰.r.choose 2) /
          (2 ^ (2 * 𝔰.ϱ + 1) * Real.pi ^ ((𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1)) *
            ∏ i ∈ Finset.range 𝔰.k, (i.factorial : ℝ)) := by
        field_simp [h_ico_ne]

/-- If every entry `D.paramW v i` has absolute value at most `3 * D.a`, then Weyl's dimension
polynomial at `D.paramW v`, times the constant `D.shape.scaledVolumeRatio` of the local bounds, is
at most `(3 * D.a) ^ r.choose 2 / (2 ^ (2 ϱ + 1) * π ^ ((ϱ + 1) * (2 ϱ + 1)) * ∏ i < k, i!)`,
where `r = D.shape.r`, `k = D.shape.k`, and `ϱ = D.shape.ϱ`. -/
lemma weylDimensionPoly_mul_scaledVolumeRatio_le (v : D.Φ)
    (h_abs : ∀ i : D.RowIndex, |D.paramW v i| ≤ ↑(3 * D.a)) :
    weylDimensionPoly (D.paramW v) * D.shape.scaledVolumeRatio ≤
      (3 * D.a : ℝ) ^ (D.shape.r.choose 2) /
        (2 ^ (2 * D.shape.ϱ + 1) * Real.pi ^ ((D.shape.ϱ + 1) * (2 * D.shape.ϱ + 1)) *
          ∏ i ∈ Finset.range D.shape.k, (i.factorial : ℝ)) := by
  have ha : 1 ≤ 3 * D.a := by have := (D.nat_le_of_hasLogBound : 1 ≤ D.a); omega
  simpa using New.weylDimensionPoly_mul_scaledVolumeRatio_le (𝔰 := D.shape) ha h_abs

/-- The entries of `D.paramW v`, twice the Harish-Chandra parameter at the place `v` of the discrete
series on G₁, have absolute value at most `3 a`, where `a = D.a` is a size parameter of D. -/
lemma abs_paramW_le (v : D.Φ) (i : D.RowIndex) : |D.paramW v i| ≤ ↑(3 * D.a) :=
  (D.abs_gridParam_le (z := false) v bot_le bot_le i).trans (mod_cast D.nat_le_of_hasLogBound)

/-- Let `u ()`, indexed by the basis `D.shape.κ` of X₀, list twice the Harish-Chandra parameter of
the weight on the compact group U(X₀) that has `D.columnCount v h` columns of height `h` for each
`h` below the rank. Then the highest weight `lowestKType` attached to `u ()` is `D.columnCount v 1`
at one index `i` and `0` at the others, and the entries of `u ()` have absolute value at most
`3 * D.a`. Here the natural number `D.a` is a size parameter of the data D, the product
`D.natX * D.natB`. -/
lemma exists_lowestKType_eq_ite (v : D.Φ) {u : Unit → D.shape.κ → ℤ}
    (hu : IsHCParam (fun _ : Unit ↦ D.columnCount v) 0 u) :
    ∃ i : D.shape.κ,
      (∀ j : D.shape.κ, (toHCParam 1 (u ())).lowestKType j =
        ↑(if j = i then D.columnCount v 1 else 0 : ℕ)) ∧
      ∀ j : D.shape.κ, |u () j| ≤ ↑(3 * D.a) := by
  have h_card : card D.shape.κ = D.k := D.card_X₀
  -- The index `i` is the one at which `u` is largest.
  obtain ⟨i, hi⟩ := hu.exists_decreasingPosition_eq () card_pos
  have hk : D.k ≤ D.a := D.nat_le_of_hasLogBound
  -- Of the heights above `p` and below `k`, only height 1 has columns; so the sum vanishes
  -- unless `p = 0`.
  have h_column (p : ℕ) :
      ∑ q ∈ Ioo p (card D.shape.κ), D.columnCount v q = if p = 0 then D.columnCount v 1 else 0 := by
    rw [sum_eq_ite 1] <;> grind [columnCount]
  refine ⟨i, fun j ↦ ?_, fun j ↦ ?_⟩
  · have h_position : decreasingPosition (u ()) j = 0 ↔ j = i := by
      grind [(hu ()).1, hu.eq_hcParameter () j]
    rw [hu.lowestKType_eq, diagramWeight_apply, rankAt, h_column]
    simp [h_position]
  · -- The entry at `j` is the Harish-Chandra value at the position of `j`.
    rw [hu.eq_hcParameter () j, hcParameter, diagramWeight_apply, h_column, Pi.zero_apply]
    grind [columnCount, decreasingPosition]

/-- The size inequalities `Floors.RealPlaceSizes`, under which cut Bessel functions have local
bounds, hold for `D.shape` with box radius `b ^ (6 n + 2)`, exponent `k - (3 n + 6)` and base
`b = D.b`. Here `D.shape` describes the hermitian space Y₀, the sum of some hyperbolic planes, a
space X₀ and a line; `n = D.shape.n` is the number of planes plus one and `k = D.shape.k` is the
rank of X₀. -/
lemma realPlaceSizes : Floors.RealPlaceSizes D.shape (D.b ^ (6 * D.shape.n + 2))
    (D.shape.k - (3 * D.shape.n + 6)) D.b := by
  have h_card : D.shape.k = D.k := D.card_X₀
  have h_room : 10 ^ 9 * D.shape.n ^ 3 + (3 * D.shape.n + 6) < D.shape.k :=
    h_card.ge.trans_lt' D.nat_lt_of_hasLogBound
  exact {
    rho_eq := rfl, k_eq := by omega, mul_cube_lt_s := by omega
    eight_mul_r_le_rho := D.le_of_hasLogBound.trans (le_self_pow₀ D.le_of_hasLogBound nofun)
    pow_seven_le_k := h_card.ge.trans' D.nat_le_of_hasLogBound
    ten_pow_le_varrho := D.nat_le_of_hasLogBound
    two_le_b := D.le_of_hasLogBound }

/-- An inequality of exponents of `b = D.b`, where `r` and `k` are the ranks of G₁ and U(X₀): the
loss `3 * (17 * (r + k) ^ 2)` in the lower bound for the period and the further `61 r ^ 2` allowed
for cutting the Bessel function add up to at most `265 r ^ 2`. -/
lemma exponent_add_le_mul_sq_r :
    3 * (17 * (D.shape.r + D.shape.k) ^ 2) + 61 * D.shape.r ^ 2 ≤ 265 * D.shape.r ^ 2 := by
  have hk : D.shape.k ≤ D.shape.r := D.card_X₀.trans_le (D.k_le_r.trans D.card_rowIndex.ge)
  nlinarith

/-- At an infinite place `v`, three times `D.liftWeight 0 v`, which is the weight of the character
of the lift of index `0` (the first one), plus the number `D.columnCount v 1` of columns of height 1
in the weight on X₀ is at most `b ^ 2`, where `b = D.b` is the size parameter of D. -/
lemma liftWeight_add_columnCount_le (v : D.Φ) :
    3 * (D.liftWeight 0 v : ℝ) + D.columnCount v 1 ≤ D.b ^ 2 := by
  have h_count : D.columnCount v 1 ≤ D.a := by grind [columnCount]
  grw [h_count]
  exact D.le_of_hasLogBound

/-- The ranks `r` of G₁ and `k` of U(X₀) and the bound `3 a` on the entries of the parameters
`D.paramW v` add up to at most `b ^ 3`, where `a` and `b` are the size parameters of D. -/
lemma rank_add_le_cube : D.shape.r + D.shape.k + (3 * D.a : ℕ) ≤ D.b ^ 3 := by
  have h_card : D.shape.k = D.k := D.card_X₀
  rw [h_card]
  exact D.le_of_hasLogBound

/-- For the ranks `r` of G₁ and `k` of U(X₀) and the size parameter `b` of D, the number `r ^ 7`,
which bounds from below the gaps of the Harish-Chandra parameters at the real places, is at least
`10 ^ 21` times the cube of `(r + k) ^ 2 log (b ^ 3)`. -/
lemma rank_sq_mul_log_le :
    10 ^ 21 * ((D.shape.r + D.shape.k) ^ 2 * (D.b ^ 3).log) ^ 3 ≤ (D.r ^ 7 : ℕ) := by
  have h_card : D.shape.k = D.k := D.card_X₀
  rw [h_card]
  exact D.le_of_hasLogBound

/-- Let `l` be a parameter of large gap, with coefficient `c_l` on G₁ and formal degree `deg`. If a
Bessel function `F` is fixed by convolution with `deg * c_l`, then each coordinate of `F` is fixed
by right convolution with the kernel `l.dsKernel`, carried over from `USign ε` by the frame. -/
lemma _root_.New.IsBesselFunction.integral_dsKernel_mul_eq_of_convolve_eq {𝔰 : Shape}
    {ε : 𝔰.BesselIndex → ℤˣ} [SignFrame 𝔰.J₁ ε] [IsHermitianInvolution 𝔰.J₁] {I : Type}
    [Fintype I] [DecidableEq I] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {F : 𝔰.G₁ → EuclideanSpace ℂ I} (hF : IsBesselFunction rep F) {l : HCParam ε} {A : ℕ}
    (h_gap : l.HasLargeGap A)
    (hF_fix : convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F)
    (y : 𝔰.G₁) (j : I) :
    ∫ g : USign ε, l.dsKernel g * F (y * frameEquiv.symm g) j = F y j := by
  have h_ker : IsIdempotentKernel fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g :=
    isIdempotentKernel_dsCoeffInFrame h_gap
  have h_inv (g : 𝔰.G₁) :
      l.formalDegree * l.dsCoeffInFrame g⁻¹ = l.dsKernel (frameEquiv g) :=
    (h_ker.apply_inv g).trans (by simp [HCParam.dsKernel, HCParam.dsCoeffInFrame])
  calc ∫ g : USign ε, l.dsKernel g * F (y * frameEquiv.symm g) j
      = ∫ g : 𝔰.G₁, ((l.formalDegree * l.dsCoeffInFrame g⁻¹) • F (y * g)) j := by
        simp [← integral_comp_frameEquiv (J := 𝔰.J₁), h_inv]
    _ = convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) y j :=
        (eval_integral_piLp (hF.integrable_smul h_ker.integrable.comp_inv y).eval_piLp j).symm
    _ = F y j := by rw [hF_fix]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- **Generic Bessel-system construction at a real place (`actual-bessel-fit.md` §§1–5, Endpoint Test
T3):** for ANY shape `𝔰`, ANY sign frame `[UnitarySignFrame 𝔰 ε]`, ANY steep regular parameter
`l : HCParam ε` with arbitrary excess `A` (e.g. the common paper excess `A = R^7 + 3 R^3 f_U`), and
ANY height-1 compact weight `kw` (`kw h = 0` for `h ≠ 1`), constructs a full `BesselSystem 𝔰 b f`
satisfying all 4 fields of `IsDiscreteSeriesBessel B l kw` directly from the explicit finite
numerical tests — with ZERO dependence on `Data P` or `D.paramW`. -/
lemma _root_.New.exists_besselSystem_of_isSteep
    {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} [UnitarySignFrame 𝔰 ε]
    {X : Type} [Fintype X] {l : HCParam ε} {kw : ℕ → ℕ}
    {b B_steep : ℝ} {f A L₀ : ℕ} [NeZero f]
    {e_idx : X ⊕ Fin (2 * 𝔰.ϱ + 2) ≃ 𝔰.BesselIndex}
    (h_steep : IsSteep l B_steep e_idx)
    (h_gap : l.HasLargeGap A) (h_deg_gap : 10 * 𝔰.r ^ 5 ≤ A)
    (h_abs : ∀ i : 𝔰.BesselIndex, |l i| ≤ (L₀ : ℤ))
    (h_u : ∀ u : Unit → 𝔰.κ → ℤ, IsHCParam (fun _ : Unit ↦ kw) 0 u →
      ∃ τ : X ⊕ Unit ≃ 𝔰.κ,
        (∀ j : 𝔰.κ, (toHCParam 1 (u ())).lowestKType j =
          if j = τ (Sum.inr ()) then (kw 1 : ℤ) else 0) ∧
        ∀ j : 𝔰.κ, |u () j| ≤ (L₀ : ℤ))
    (hB : 1 ≤ B_steep) (hb_steep : 3 * B_steep + (kw 1 : ℕ) ≤ b ^ 2)
    (hb_rank : 8 * 𝔰.n * 𝔰.r ≤ b) (h_rank_add : 𝔰.r + 𝔰.k + L₀ ≤ b ^ 3)
    (h_excess : 10 ^ 21 * ((𝔰.r + 𝔰.k) ^ 2 * (b ^ 3).log) ^ 3 ≤ A)
    (hb_large : 72 ≤ b) (hr : 67 ≤ 𝔰.r) (hL_le : 𝔰.r + L₀ + 1 ≤ b ^ 4)
    (hf : 3 * 𝔰.r ^ 3 * f ≤ A) (hL₀_pos : 1 ≤ L₀) (hL₀_le_sq : (L₀ : ℝ) ≤ b ^ 2)
    (h_schur_bnd : (𝔰.r + 1) ^ 4 * (L₀ + 𝔰.r + 1 + (2 * 𝔰.n ^ 2 : ℕ)) ≤ b ^ 5)
    (h_sizes : Floors.RealPlaceSizes 𝔰 (b ^ (6 * 𝔰.n + 2)) (𝔰.k - (3 * 𝔰.n + 6)) b)
    (h_f_ge : 4000 * 𝔰.n ≤ f) :
    ∃ B : BesselSystem 𝔰 b f, IsDiscreteSeriesBessel B l kw := by
  have : IsHermitianInvolution 𝔰.J₁ := isHermitianInvolution_J₁
  have hb_one : 1 ≤ b := by linarith
  have hβ_large : 80 ≤ b ^ 3 := by nlinarith
  have h_eight_mul_r : 8 * (𝔰.r : ℝ) ≤ b := by
    have hn1 : (1 : ℝ) ≤ 𝔰.n := mod_cast 𝔰.ϱ.succ_pos
    calc 8 * (𝔰.r : ℝ) = 8 * 1 * 𝔰.r := by ring
      _ ≤ 8 * 𝔰.n * 𝔰.r := by gcongr
      _ ≤ b := hb_rank
  have hkr : 𝔰.k ≤ 𝔰.r := by
    change Fintype.card 𝔰.κ ≤ Fintype.card 𝔰.BesselIndex
    simp +arith
  have h_exp_add : 3 * (17 * (𝔰.r + 𝔰.k) ^ 2) + 61 * 𝔰.r ^ 2 ≤ 265 * 𝔰.r ^ 2 := by nlinarith
  have h_deg_pos : 0 < l.formalDegree := formalDegree_pos h_gap
  have h_deg : l.formalDegree = weylDimensionPoly l :=
    (Orbital.harish_chandra_degree_and_orbital
      (h_gap.mono (Nat.add_le_add_left h_deg_gap _))).1
  obtain ⟨u, hu⟩ : ∃ u : Unit → 𝔰.κ → ℤ, IsHCParam (fun _ : Unit ↦ kw) 0 u :=
    ⟨_, isHCParam_hcParameter 𝔰.κ _ 0⟩
  obtain ⟨rep, ⟨C, hC⟩, h_irred, h_cont, e, h_coef⟩ := exists_unitary_schur_rep hu
  have he : ‖e‖ = 1 := by
    have h_sq : ‖e‖ ^ 2 = 1 := by simpa using congrArg norm (h_coef 1)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg e) two_ne_zero).1 h_sq
  obtain ⟨x, hx, h_volume⟩ : ∃ x : 𝔰.G₁, besselLength x ≤ b ^ (5 * 𝔰.n) ∧
      besselBallVolume (ε := ε) x ≤
        .ofReal (b ^ (3 * (17 * (𝔰.r + 𝔰.k) ^ 2))) * (.ofReal l.formalDegree *
          ∫⁻ y : 𝔰.G₁, ‖besselAverage l rep x e y‖ₑ ^ 2 ∂besselQuotMeasure) := by
    obtain ⟨τ, h_weight, h_abs_u⟩ := h_u u hu
    have hu_gap : (toHCParam 1 (u ())).HasLargeGap A := hu.hasGap () _
    obtain ⟨x, hx, h_period⟩ := h_steep.exists_stationary_point τ
      (ha := h_weight) (hB := hB) (hb := hb_steep) (hb_rank := hb_rank) (hl := h_gap)
      (hu := hu_gap) (hL := h_abs) (hK := h_abs_u) (hβ := hβ_large)
      (h_rank := h_rank_add) (h_excess := h_excess)
    refine ⟨x, hx, ?_⟩
    rw [pow_mul]
    exact besselBallVolume_le_of_period x h_cont.measurable h_gap (by positivity) h_coef h_period
  let I : Type := WeylIndex 𝔰.κ fun _ : Unit ↦ kw
  obtain ⟨c, F, hF_eq, hF_fix, h_tail⟩ : ∃ (c : ℝ) (F : C(𝔰.G₁, EuclideanSpace ℂ I)),
      (∀ y : 𝔰.G₁, F y = c • besselAverage l rep x e y) ∧
      convolve F (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) = F ∧
      IsCutPair b f rep (FullOrCut.select F (besselCut b F)) :=
    exists_isCutPair_besselAverage h_gap h_abs f h_cont.measurable he.le h_volume hx
      (hb_large := hb_large) (hr := hr) (hm := h_exp_add) (hL_le := hL_le) (hf := hf)
  have hF : IsBesselFunction rep F := h_tail.isBesselFunction .full
  have hF_norm : ∫⁻ y : 𝔰.G₁, ‖F y‖ₑ ^ 2 ∂besselQuotMeasure = card I :=
    h_tail.lintegral_sq_full_eq
  have h_schur (P_b : ℝ) (hP : b ^ 5 ≤ P_b) :
      HasSchurBound F rep P_b (.ofReal l.formalDegree⁻¹ * card I) := by
    rw [← hF_norm]
    exact hF.hasSchurBound_of_convolve_eq h_gap h_abs h_tail.integrable P_b hF_fix
      (h_schur_bnd.trans hP)
  have h_const : l.formalDegree * 𝔰.scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2) := by
    have h_denom : (1 : ℝ) ≤ 2 ^ (2 * 𝔰.ϱ + 1) *
        Real.pi ^ ((𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1)) *
        ∏ i ∈ Finset.range 𝔰.k, (i.factorial : ℝ) := by
      have h1 : (1 : ℝ) ≤ 2 ^ (2 * 𝔰.ϱ + 1) := one_le_pow₀ one_le_two
      have h2 : (1 : ℝ) ≤ Real.pi ^ ((𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1)) :=
        one_le_pow₀ (one_le_two.trans Real.two_le_pi)
      have h3 : (1 : ℝ) ≤ ∏ i ∈ Finset.range 𝔰.k, (i.factorial : ℝ) :=
        Finset.one_le_prod₀ fun i _ ↦ mod_cast i.factorial_pos
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    have h_exp : 2 * 𝔰.r.choose 2 ≤ 4 * 𝔰.r ^ 2 := by
      rw [Nat.choose_two_right]
      have h_half : 2 * (𝔰.r * (𝔰.r - 1) / 2) ≤ 𝔰.r * (𝔰.r - 1) := Nat.mul_div_le _ 2
      have h_sq : 𝔰.r * (𝔰.r - 1) ≤ 𝔰.r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    calc l.formalDegree * 𝔰.scaledVolumeRatio
        ≤ (L₀ : ℝ) ^ (𝔰.r.choose 2) /
            (2 ^ (2 * 𝔰.ϱ + 1) * Real.pi ^ ((𝔰.ϱ + 1) * (2 * 𝔰.ϱ + 1)) *
              ∏ i ∈ Finset.range 𝔰.k, (i.factorial : ℝ)) := by
          rw [h_deg]; exact New.weylDimensionPoly_mul_scaledVolumeRatio_le hL₀_pos h_abs
      _ ≤ (b ^ 2) ^ (𝔰.r.choose 2) := by
          grw [← h_denom, div_one, hL₀_le_sq]
      _ ≤ b ^ (4 * 𝔰.r ^ 2) := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hb_one h_exp
  obtain ⟨J, h_band⟩ : ∃ J : ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ,
      HasLocalBounds b (besselCut b F) l.formalDegree J := by
    have h_coeff : ∫⁻ g : 𝔰.G₁, ‖Floors.quotientPairing F F g‖ₑ ^ 2 =
        .ofReal l.formalDegree⁻¹ * card I ^ 2 := by
      rw [← hF_norm]
      exact hF.lintegral_enorm_sq_integral_inner_translate h_gap h_tail.integrable hF_fix
    exact Floors.exists_hasLocalBounds_of_isCutBessel ⟨h_tail, h_sizes, h_irred⟩ h_deg_pos
      h_coeff.le h_const (fun _ hT ↦ (formalDegree_mul_volume_ball_le (b := b) h_gap h_abs
        hb_large hL_le hT).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hb_one
              (by have : 0 < 𝔰.r ^ 2 := sq_pos_of_pos (by simp [Shape.r]); omega))
            (by positivity))))
      h_f_ge
  refine ⟨{
      Index := I, besselFn := FullOrCut.select F (besselCut b F),
      deg := l.formalDegree, deg_pos := h_deg_pos, rep := rep, isCutPair := h_tail,
      irreducible := h_irred, hasSchurBound := h_schur, eight_mul_rank_le := h_eight_mul_r,
      bandLimit := J, hasLocalBounds := h_band }, {
      deg_eq := h_deg, exists_conj_rep_eq_schur := ⟨C.val, C⁻¹.val, C.mul_inv, C.inv_mul, hC⟩,
      exists_eq_besselAverage :=
        ⟨c, x, e, fun y ↦ ⟨integrable_besselIntegrand x h_cont.measurable h_gap y, hF_eq y⟩⟩,
      integral_dsKernel_mul := hF.integral_dsKernel_mul_eq_of_convolve_eq h_gap hF_fix }⟩

/-- **Bessel functions at a real place**: for each infinite place `v : D.Φ` of the field of `D`
there is a Bessel system `B : BesselSystem D.shape D.b D.f` of type `(D.paramW v, D.columnCount v)`,
obtained directly by instantiating the generic `New.exists_besselSystem_of_isSteep`. -/
lemma exists_besselSystem (v : D.Φ) :
    ∃ B : BesselSystem D.shape D.b D.f, IsDiscreteSeriesBessel B (D.paramW v)
      (D.columnCount v) := by
  let ε : D.shape.BesselIndex → ℤˣ := (D.signsY 0 ·)
  let l : HCParam ε := toHCParam ε (D.paramW v)
  obtain ⟨numbering, h_steep⟩ := D.exists_isSteep false
  have h_gap : l.HasLargeGap (D.r ^ 7) := (D.hasGap_signsY_paramW v).mono D.nat_le_of_hasLogBound
  have h_u : ∀ u : Unit → D.shape.κ → ℤ, IsHCParam (fun _ : Unit ↦ D.columnCount v) 0 u →
      ∃ τ : D.InitIndex 0 ⊕ Unit ≃ D.shape.κ,
        (∀ j : D.shape.κ, (toHCParam 1 (u ())).lowestKType j =
          if j = τ (Sum.inr ()) then (D.columnCount v 1 : ℤ) else 0) ∧
        ∀ j : D.shape.κ, |u () j| ≤ ((3 * D.a : ℕ) : ℤ) := fun u hu ↦ by
    obtain ⟨i, h_weight, h_abs_u⟩ := D.exists_lowestKType_eq_ite v hu
    exact ⟨.swap (.inr ()) i, by simpa using h_weight, h_abs_u⟩
  exact New.exists_besselSystem_of_isSteep (h_steep v) h_gap
    (by rw [show D.shape.r = D.r from D.card_rowIndex]; exact D.nat_le_of_hasLogBound)
    (D.abs_paramW_le v) h_u
    D.le_of_hasLogBound (D.liftWeight_add_columnCount_le v) D.le_of_hasLogBound
    D.rank_add_le_cube D.rank_sq_mul_log_le D.le_of_hasLogBound D.nat_le_of_hasLogBound
    D.le_of_hasLogBound D.nat_le_of_hasLogBound
    (by have := (D.nat_le_of_hasLogBound : 1 ≤ D.a); omega)
    (by simpa using (D.le_of_hasLogBound : (3 * D.a : ℝ) ≤ D.b ^ 2))
    (by simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow] using
      (D.le_of_hasLogBound : ((D.shape.r + 1 : ℕ) : ℝ) ^ 4 *
        ((3 * D.a : ℕ) + D.shape.r + 1 + (2 * D.shape.n ^ 2 : ℕ)) ≤ D.b ^ 5))
    D.realPlaceSizes D.nat_le_of_hasLogBound

end BesselSystemExists

section FillingData

open Real Parameters Nat

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-- The prime `D.levelPrime i` divides an integral finite adele `r` (an element of `Ô D.E`) iff the
component of `r` has valuation less than 1 at each chosen place `w` above that prime (the type
`D.ChosenPlace i`) and at the conjugate place `star w`. -/
lemma natCast_levelPrime_dvd_iff (i : Fin 2) (r : Ô D.E) :
    ↑(D.levelPrime i) ∣ r ↔
      ∀ w : D.ChosenPlace i, Valued.v (r.1 w) < 1 ∧ Valued.v (r.1 (star w.1)) < 1 := by
  -- As the prime splits completely in `D.E`, it is unramified and divides `r` iff `r` vanishes
  -- modulo every place above it.
  have h_red : ↑(D.levelPrime i) ∣ r ↔ ∀ w : FinPlace D.E,
    ↑(D.levelPrime i) ∈ w.1 → Valued.v (r.1 w) < 1 := by
    simpa using dvd_iff_reduceAt_eq_zero (D.levelPrime_splitsCompletely i).intValuation_natCast r
  refine h_red.trans ⟨fun h_vanish ⟨w, _, hw⟩ ↦ ⟨h_vanish w hw, h_vanish (star w) (by simpa)⟩,
    fun h_pairs w hw ↦ ?_⟩
  -- A place above the prime is chosen or is the conjugate of a chosen place.
  by_cases h_chosen : D.IsChosen w
  · exact (h_pairs ⟨w, h_chosen, hw⟩).1
  · have h_conj := (h_pairs ⟨star w, (isChosen_star_iff hw).2 h_chosen, by simpa⟩).2
    rwa [star_star] at h_conj

instance : D.HasLogLower (ofNat(2) ^ D.ϱ) (10 * D.logB) where
  out := by
    -- Take logarithms and replace log 2 by a rational lower bound, which `D.le_of_hasLogBound` can
    -- compare.
    suffices h : 10 * D.logB ≤ D.ϱ * Real.log 2 by simpa [← le_log_iff_exp_le] using h
    grw [← log_two_gt_d9]
    norm_num
    exact D.le_of_hasLogBound

end FillingData

section FillingDataAll

open Real Parameters Nat

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-- The filling data `New.Filling` attached to the admissible data `D`. They record the prime `N`,
the idele of `π` (in the field `piN`), the primes `p₀`, `p₁` with chosen places, the skew different
multiple `D.skewDiffElem`, the finite different idele `D.diffIdele`, and Bessel systems chosen from
`New.Data.exists_besselSystem`. -/
noncomputable def filling : Filling D.E D.shape where
  N := D.N
  levelPrime := D.levelPrime
  piN := D.piNIdele
  skewDatum := D.skewDefectDatum
  b := D.b
  chosenPlaces i := {w | D.piM ∈ w.1 ∧ ↑(D.levelPrime i) ∈ w.1}
  fintypeChosen i := inferInstanceAs (Fintype (D.ChosenPlace i))
  sourceLevel := D.levelX 0
  classAut_eq_bot := D.classAut_levelX_zero_eq_bot
  besselSystem v := (D.exists_besselSystem v).choose
  piN_mul_star := mod_cast D.isSplitSquarefree_piNIdele.algebraMap_eq_mul_star.symm
  N_prime := D.N_prime
  N_split w := by
    by_cases hw : w ∈ D.piNPlaces
    · refine .inr ⟨D.isSplitLevel_piNPlaces.q_eq w hw, ?_⟩
      rw [D.isSplitSquarefree_piNIdele.v_apply,
        ite_eq_right (D.isSplitSquarefree_piNIdele.star_notMem w hw)]
    · exact .inl (by rw [D.isSplitSquarefree_piNIdele.v_apply, ite_eq_right hw])
  piN_mem := coe_mem_Ô D.piN
  levelPrime_prime_and_ne i := ⟨D.levelPrime_prime i, D.nat_lt_of_hasLogBound.ne⟩
  le_levelPrime i := (D.levelPrime_mem i).1
  levelPrime_le i := (D.levelPrime_mem i).2
  chosenPlaces_q i w hw := D.q_eq_levelPrime hw.2
  chosenPlaces_injective := D.isConjApart_chosenPlace.1
  star_notMem_chosenPlaces hw hw' := IsChosen.not_star hw.1 hw'.1
  M_dvd_iff r := by
    -- The primes `D.levelPrime 0` and `D.levelPrime 1` are distinct, so their product divides `r`
    -- iff both do.
    have h_prod : ↑(D.levelPrime 0 * D.levelPrime 1) ∣ r ↔ ∀ i : Fin 2, ↑(D.levelPrime i) ∣ r := by
      have h_cop : (D.levelPrime 0).Coprime (D.levelPrime 1) := by grind [coprime_primes, Data]
      simpa using ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
        fun ⟨h₀, h₁⟩ ↦ h_cop.cast.mul_dvd h₀ h₁⟩
    rw [h_prod, Sigma.forall]
    exact forall_congr' fun i ↦ (D.natCast_levelPrime_dvd_iff i r).trans
      (forall_congr' fun w ↦ by simp)
  card_chosenPlaces := D.card_chosenPlace
  -- Each size inequality is compared on the logarithmic scale; `D.card_X₀` identifies the rank.
  ten_pow_five_le_varrho := D.nat_le_of_hasLogBound
  half_pow_le_inv_pow_six := by
                 rify [inv_pow]
                 exact D.le_of_hasLogBound
  mul_finrank_le_pow := by
             rify [finrank_eq_two_mul_card_infinitePlace, pow_mul']
             exact D.le_of_hasLogBound
  pow_le_k := D.nat_le_of_hasLogBound.trans D.card_X₀.ge
  thousand_mul_le_k := D.nat_le_of_hasLogBound.trans D.card_X₀.ge
  k_le_f := D.card_X₀.trans_le D.nat_le_of_hasLogBound
  mul_rootDiscr_pow_le := by
                 rify [Shape.k, card_X₀]
                 exact D.le_of_hasLogBound
  numInfPlaces_le_div := D.le_of_hasLogBound
  k_le_b := (Nat.cast_le.2 D.card_X₀.le).trans D.le_of_hasLogBound
  rootDiscr_le_b := D.le_of_hasLogBound
  succ_le_b := D.le_of_hasLogBound
  thousand_le_b := D.le_of_hasLogBound
  one_le_b := D.le_of_hasLogBound
  M_le_b_pow := D.le_of_hasLogBound
  le_M := D.le_of_hasLogBound
  five_le_N := D.le_of_hasLogBound
  pow_chain := ⟨D.nat_le_of_hasLogBound, D.nat_le_of_hasLogBound,
    D.nat_le_of_hasLogBound.trans D.card_X₀.ge⟩

/-- The defect idele `D.filling.defectIdele` equals `D.defectIdele` definitionally. -/
lemma filling_defectIdele : D.filling.defectIdele = D.defectIdele := rfl

/-- The Bessel system of `D.filling` at the infinite place `v` has type
`(D.paramW v, D.columnCount v)`: its full function is the Bessel function of the discrete series of
parameter `D.paramW v`, with values in the representation of U(X₀) of weight `D.columnCount v`. -/
lemma isDiscreteSeriesBessel_filling_besselSystem (v : D.Φ) :
    Filling.IsDiscreteSeriesBessel (D.filling.besselSystem v) (D.paramW v) (D.columnCount v) :=
  (D.exists_besselSystem v).choose_spec

/-- The level of index `0`, `D.levelX 0`, is a level on the first hermitian space X₀ of the sequence
X_j of D. It is the preimage, under the embedding `inclHFin` of the finite adelic points of U(X₀) in
those of U(Y₀), of `New.Filling.principalLevel`, the level K(M) of the elements that satisfy the
congruence modulo π and reduce to 1 at the chosen places. -/
lemma levelX_zero_eq_comap :
    D.levelX 0 = D.filling.principalLevel.comap D.filling.inclHFin := by
  -- Both sides say that `k` satisfies the congruence modulo `piN` and reduces to `1` at the chosen
  -- places; the left side also asks for `k ∈ stdLevel` (integrality), which the congruence
  -- contains.
  ext k
  -- The chosen places stay subtypes (`-Subtype.forall`), as the lemma on reductions is stated.
  simp [levelX, Filling.principalLevel, levelOf, Subgroup.mem_comap, funext_iff, Sigma.forall,
    D.filling.reduction_inclHFin_eq_one_iff, D.filling.inclHFin_mem_latticeStabilizer_iff,
      -Subtype.forall]
  exact ⟨fun ⟨⟨_, h_red⟩, h_cong⟩ ↦ ⟨h_cong, h_red⟩,
    fun ⟨h_cong, h_red⟩ ↦ ⟨⟨h_cong.1, h_red⟩, h_cong⟩⟩

end FillingDataAll

end New.Data
