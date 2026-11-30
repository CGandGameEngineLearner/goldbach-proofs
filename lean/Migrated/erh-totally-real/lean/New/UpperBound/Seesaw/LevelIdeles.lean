import New.OneLift.ComparisonOperator.ExchangeData
import New.UpperBound.Seesaw.EdgePairEvaluation

/-!
# Valuations of the chosen ideles, and lattices and levels at the chosen places

Facts at the finite places about the chosen data `D : New.Data P` and a tame character `ϑ`. The
notions used:
* `New.Data.piM` is the integer `π̄₀ π̄₁` of `E`, whose product with its conjugate is `M = p₀ p₁`
  (`New.Data.M`). The chosen places are the prime divisors of `π̄₀ π̄₁`.
* `New.Data.chosenIdele` is a finite idele that generates the ideal `(π̄₀ π̄₁)` and is `1` away from
  the chosen places.
* `New.Data.ideleA` is the idele `a = α / star chosenIdele`, with `α` the idele of the Weil data.
* `New.Data.gradingY k` presents the hermitian space `Y_k = New.Data.spaceY k` as an orthonormal
  part plus a string of `2 ϱ + 1 - k` vectors.
* `New.levelOf w H` is the group of integral elements of the finite adelic unitary group whose
  reductions at the places `w i` form an element of `H`.

## Main definitions and results

* `New.Data.v_chosenIdele`: `New.Data.chosenIdele` has the valuations of `π̄₀ π̄₁` at every finite
  place.
* `New.Data.v_gradingY_genericConst_eq`: the valuation of the constant of `New.Data.gradingY`
  equals that of `β⁻¹ a ā` with `β = D.defectIdele`.
* `New.Data.spansLattice_gradingY`: the graded space `Y_k` carries the lattice with basis
  `New.gradedLatticeBasis`.
* `New.Data.chosenLevel_inf_trivialOn_le`: elements of principal level `π̄₀ π̄₁` that are `1` at the
  places `ϑ.Q` lie in the trivial level at the places `New.Data.levelPlaces`.

## Relation to the literature

These are auxiliary facts about the data `New.Data`; no external source is cited.
-/

namespace New.Data

open Rows Ideal WeilData Valued Parameters Gf stdLevel
open scoped NumberField

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P)

/-- The ideal of `E` spanned by `D.piM`, an integer of `K` of norm `p₀ p₁` viewed in `E`, has norm
`M ^ f`, where `M = D.M = p₀ p₁` and `f = D.f` is the number of infinite places of `E`. -/
lemma absNorm_piM : absNorm (span {D.piM}) = D.M ^ D.f := by
  simp [span_piM, prod_q_chosenPlace]

/-- At each finite place `w` of `E`, the finite idele `D.chosenIdele` has the same valuation `v` as
`D.piM`, an integer of `K` of norm `p₀ p₁` viewed in `E`, whose ideal the idele generates. -/
lemma v_chosenIdele (w : FinPlace D.E) :
    v (D.chosenIdele.val w) = v ((algebraMap (𝓞 D.E) (Ô D.E) D.piM).val w) :=
  calc v (D.chosenIdele.val w) = .exp (-multiplicity w.asIdeal (span {D.piM})) :=
        D.valued_chosenIdele w
    _ = w.intValuation D.piM := (w.intValuation_eq_exp_neg_multiplicity D.piM_ne_zero).symm
    _ = v (algebraMap D.E (LocField w) D.piM) := (v_algebraMap_eq_intValuation D.piM).symm
    _ = v ((algebraMap (𝓞 D.E) (Ô D.E) D.piM).val w) := rfl

/-- Let `D` be admissible data, with field `E = D.E` and level `M = D.M = p₀ p₁`, a natural number.
At each finite place `w` of `E`, with `v` the valuation of the completion of `E` at `w`, the norm
`α ᾱ` of the finite idele `α = WeilData.α` in the Weil data of `E` has the valuation of `a ā M`.
Here `a = D.ideleA = α / star D.chosenIdele`, and `D.chosenIdele` generates an ideal whose product
with its conjugate is `(M)`. -/
lemma v_alpha_mul_star_eq_ideleA_norm_mul_M (w : FinPlace D.E) :
    v (((WeilData.α (E := D.E)).val * star (WeilData.α (E := D.E)).val) w) =
      v ((D.ideleA.val * star D.ideleA.val) w) * w.valuation D.E (D.M : D.E) := by
  have h_α : D.ideleA.val * (star D.chosenIdele).val = (WeilData.α (E := D.E)).val := by
    rw [← Units.val_mul, ideleA, div_mul_cancel]
  have h_piM_mul_star : ((D.piM * star D.piM : 𝓞 D.E) : D.E) = D.M := by
    rw [D.piM_mul_star]
    rfl
  -- `D.chosenIdele` has the valuations of `D.piM`, whose norm is `M`.
  have h_norm : v ((D.chosenIdele * star D.chosenIdele.val) w) =
      w.valuation D.E (D.M : D.E) := by
    simp [← h_piM_mul_star, v_chosenIdele]
  rw [← h_α, ← h_norm]
  simp [mul_assoc, mul_comm, mul_left_comm]

/-- Exact valuation identity `v (Y.genericConst) = v (β⁻¹ * a * ā)` for `D.gradingY` with
`β = D.defectIdele`, specialising `New.SkewDefectDatum.v_genericConst_eq` to `D.skewDefectDatum`
unconditionally at every finite place `w` for every totally real base field `kBase`. -/
lemma v_gradingY_genericConst_eq {k : ℕ} {hk : k ≤ 2 * D.ϱ + 1} (w : FinPlace D.E) :
    v (algebraMap D.E (𝔸f D.E) (D.gradingY k hk).genericConst.val w) =
      v ((D.defectIdele⁻¹.val * (D.ideleA.val * star D.ideleA.val)) w) :=
  D.skewDefectDatum.v_genericConst_eq D.v_alpha_mul_star_eq_ideleA_norm_mul_M w

/-- Let `k ≤ 2 ϱ + 1`, where `ϱ = D.ϱ`. The grading `D.gradingY k` presents the hermitian space
`Y_k = D.spaceY k` over `E` as an orthonormal part, with last vector `y`, plus a string of
`s = 2 ϱ + 1 - k` vectors. Let `a = D.ideleA`, let `π = D.piNIdele` be the principal idele of the
integer `D.piN` of `E` with `π π̄ = D.N`, let `u = D.latticeScale k = (a / ā) ^ ⌈(2 ϱ + 2 - k) / 2⌉`,
and let `β = D.defectIdele`. Then the finite adelic basis `xFin` of `Y_k` spans the same lattice
over `Ô` as the `h_β`-twisted basis `New.gradedLatticeBasis`. -/
lemma spansLattice_gradingY (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) :
    (D.gradingY k hk).SpansLattice D.ideleA D.piNIdele (D.latticeScale k) D.defectIdele := by
  have hk_lt : k < D.m := by grind
  -- By definition of `SpansLattice` and of the index equivalence of `D.gradingY k`:
  change ∃ g ∈ intGL (D.Y k) (Ô D.E), (D.spaceY k).xFin.val =
    gradedLatticeBasis (D.indexEquivY k hk_lt) D.ideleA D.piNIdele (D.latticeScale k)
      D.defectIdele * g.val
  obtain ⟨g, -, h_xFin⟩ := D.exists_spaceY_xFin_eq k hk_lt
  exact ⟨g, g.property, h_xFin⟩

/-- Let `ϑ` be a tame character: an automorphic character of `U(1)` of weight `0` whose tame part, a
family of characters of the residue fields, is trivial outside the finite set of places `ϑ.Q`. Let
`g` in the finite adelic unitary group indexed by `n` be integral with reduction `1` at the chosen
places (`D.chosenLevel`) and have component `1` at the places of `ϑ.Q` (`trivialOn`). Then `g` is
integral with reduction `1` at all places of `D.levelPlaces ϑ`, which are the chosen places and
those of `ϑ.Q`: it lies in `levelOf` at these places for the trivial group `⊥` of reductions. -/
lemma chosenLevel_inf_trivialOn_le (ϑ : D.TameChar) {n : Type} [Fintype n] [DecidableEq n] :
    D.chosenLevel (n := n) ⊓ trivialOn n ϑ.Q ≤ levelOf (n := n) (D.levelPlaces ϑ).placeAt ⊥ := by
  rintro g ⟨hg_level, hg_trivial⟩
  obtain ⟨hg_integral, h_red⟩ : ∃ hg_integral : g ∈ stdLevel D.E n,
      reduceFamily D.chosenPlace ⟨g, hg_integral⟩ ∈ (⊥ : Subgroup _) :=
    mem_levelOf.1 hg_level
  rw [Subgroup.mem_bot] at h_red
  refine mem_levelOf.2 ⟨hg_integral, Subgroup.mem_bot.2 ?_⟩
  ext1 (w | w)
  · -- At the chosen places the reduction is `1`, as `g` lies in `D.chosenLevel`.
    exact congrFun h_red w
  · -- At the places of `ϑ.Q` the component itself is `1`.
    exact reduceAt_eq_one_of_atPlace (mem_trivialOn.1 hg_trivial w.val w.property)

end New.Data
