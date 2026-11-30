import Lib.Weil.Periods.Unfolding
import New.UpperBound.Seesaw.Frequency
import New.UpperBound.Seesaw.Sandwich

/-!
# The row of the lower chain as an object over any CM field, and the support lemma on it

The support lemma `New.Data.hasLatticeBounds_of_unfoldStage_ne_zero` is stated for admissible data
`D : New.Data P`, whose field is a fixed stage `P.E s` of one tower. Its proof reads only the row of
the lower chain: the graded spaces `Y_k` with their lattice frames, the data of the lifts, and a few
ideles. This file makes that row an object `New.Seesaw.StageRow E` over an arbitrary CM field `E`
with Weil data and proves the support lemma on it, so that the lemma is available at a stage that is
not `P.E s` (a field `F(μ_n)` with another modulus `n`). The row of `D` is the instance
`New.Data.stageRow` in `New.UpperBound.Seesaw.UnfoldingStages`, where the statement for `D` is
deduced from the general one.

## Main definitions and results

* `New.Seesaw.StageRow`: graded spaces `Y_k = X_k ⊕ (string of len - k vectors)`, `k ≤ len`, with
  `Λ_k = (space k).lattice 1` spanned by the graded basis with parameters `a`, `π` and an
  arbitrary defect idele `β` (`New.Grading.SpansLattice`; with `β` not a unit this is the
  root-dilated frame); characters and data of the lifts `Y_k → Y_{k+1}`, the finite data fixed by
  the Heisenberg operators of `gen Ô`; an idele `q` with `q̄ / a = gen‾ / α`, a unit at the places
  of `π`; the function `source` on the Bessel group of `Y_0`.
* `New.Seesaw.StageRow.unfoldStage`: the function `𝒲_{k+1}` that `k + 1` unfolding steps leave.
* `New.Seesaw.StageRow.VanishesAtSplit`: the functions `𝒲_{k+1}` on odd strings vanish on the
  Bessel orbit of a point whose lattice splits along `X_{k+1}` at a place of `π`.
* `New.Seesaw.StageRow.hasLatticeBounds_of_unfoldStage_ne_zero`: **support**. If `𝒲_{k+1}` does not
  vanish at `(a, x)` and the lattice `Λ'` of `r' x` is graded, then `q̄ ^ (k+1) Λ⁻ ⊆ Λ'⁻` and
  `q ^ (k+1) Λ'⁻ ⊆ Λ⁻`.

Notions from other files:
* `New.Grading`: A presentation of a hermitian space as a definite part `X` (grade 0) plus a string
  of `s` graded basis vectors.
* `New.Grading.unfoldStep`: One unfolding step: the integral over the Bessel group of `W` times the
  constant term at the string map.
* `New.Grading.HasLatticeBounds`: `q̄ ^ k Λ⁻ ⊆ Λ'⁻` and `q ^ k Λ'⁻ ⊆ Λ⁻` for the lattice `Λ'` of a
  finite point.
* `New.Grading.LatticeSplitsAt`: At the place `w` the projection of the lattice to the span of the
  string lies in the lattice.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

namespace New.Seesaw

open scoped Pointwise

open MeasureTheory Function IsDedekindDomain.HeightOneSpectrum Space Grading stdLattice Prod

/-- The row of a chain of theta lifts `U(Y_0) → U(Y_1) → ⋯ → U(Y_len)` over a CM field `E` with Weil
data: what the support of the unfolded functions depends on. -/
structure StageRow (E : Type) [Field E] [CMType E] [WeilData E] where
  /-- The number of unfolding steps; the string of `Y_k` has `len - k` vectors. -/
  len : ℕ
  /-- The norm `N = π π̄` of the middle string vector. -/
  N : E
  /-- The index type of a basis of `Y_k`. -/
  Y : ℕ → Type
  /-- The index type of the definite part of `Y_k`, without its last vector. -/
  X : ℕ → Type
  [fintypeY : ∀ k, Fintype (Y k)]
  [decEqY : ∀ k, DecidableEq (Y k)]
  [fintypeX : ∀ k, Fintype (X k)]
  [decEqX : ∀ k, DecidableEq (X k)]
  /-- The signs of `Y_k` at the infinite places. -/
  signs : ∀ k, Y k → ℤˣ
  /-- The hermitian space `Y_k` with its point. -/
  space : ∀ k, Space E (Y k) (signs k)
  /-- `Y_k` as a definite part plus a string of `len - k` graded vectors. -/
  grading : ∀ k, k ≤ len → Grading (space k) N (X k ⊕ Unit) (len - k)
  /-- The splitting characters of the lift `Y_k → Y_{k+1}`, by rank. -/
  char : ℕ → (n : Type) → [Fintype n] → AutChar E
  /-- The real part of the datum of the lift `Y_k → Y_{k+1}`. -/
  realDatum : ∀ k, Heisenberg.IsVacuum.Model
    (Fock.realHeisenberg (realSigns E (homSigns (signs k) (signs (k + 1)))))
  /-- The finite part of the datum of the lift `Y_k → Y_{k+1}`. -/
  finDatum : ∀ k, 𝒮 ((space k).hom (space (k + 1)))
  /-- The idele `a` of the graded lattice bases. -/
  a : (𝔸f E)ˣ
  /-- The idele `π` with `N = π π̄`. -/
  piN : (𝔸f E)ˣ
  /-- The defect idele `β` of the graded lattice bases; no integrality is asked of it. -/
  β : (𝔸f E)ˣ
  /-- A generator of the modulus of the finite data. -/
  gen : (𝔸f E)ˣ
  /-- The twist idele `q`. -/
  q : (𝔸f E)ˣ
  /-- The places where `π` is a uniformiser. -/
  P : Finset (FinPlace E)
  /-- The lattice of `1` in `Y_k` has the graded basis with parameters `a`, `π`, `β`. -/
  spans : ∀ k (hk : k ≤ len),
    (grading k hk).SpansLattice a piN (divStar a ^ ((len - k + 2) / 2)) β
  isSplitSquarefree : IsSplitSquarefree P N piN
  /-- All gradings have the same constant of the generic character. -/
  genericConst_eq : ∀ k (hk : k + 1 ≤ len),
    (grading (k + 1) hk).genericConst = (grading k (by omega)).genericConst
  /-- The constant of the generic character has the valuations of `β⁻¹ a ā`. -/
  v_genericConst : ∀ k (hk : k ≤ len) (w : FinPlace E),
    Valued.v (algebraMap E (𝔸f E) (grading k hk).genericConst.val w) =
      Valued.v ((β⁻¹.val * (a.val * star a.val)) w)
  /-- The finite datum is fixed by the Heisenberg operators of `gen Ô`. -/
  finDatum_fixed : ∀ k, ∀ y ∈ stdLattice E (Y (k + 1) × Y k),
    finHeisenbergOp ((space k).hom (space (k + 1))) (gen.val • y) (finDatum k) = finDatum k
  star_q_div : star q / a = star gen / WeilData.α
  /-- The twist idele is a unit at the places of `π` and their conjugates. -/
  q_unit : ∀ w : FinPlace E, w ∈ P ∨ star w ∈ P → Valued.v (q.val w) = 1
  /-- The function on the Bessel group of `Y_0` that enters the first unfolding step. -/
  source : (grading 0 (Nat.zero_le len)).besselGroup → ℂ

namespace StageRow

attribute [instance] fintypeY decEqY fintypeX decEqX

variable {E : Type} [Field E] [CMType E] [WeilData E] (R : StageRow E)
  (ξ : ∀ k : ℕ, GInf E (R.signs k)) (y : ∀ k : ℕ, Gf E (R.Y k))

/-- The datum of the lift `Y_k → Y_{k+1}`: the real part and the finite part together. -/
noncomputable def datum (k : ℕ) : 𝒮 ((R.space k).hom (R.space (k + 1))) :=
  ((R.space k).hom (R.space (k + 1))).integrated (R.realDatum k) (R.finDatum k)

/-- The datum of the lift `Y_k → Y_{k+1}` moved by the outer variable `g_k = (ξ k, y k)`, which acts
on `Y_k`. -/
noncomputable def movedDatum (k : ℕ) : 𝒮 ((R.space k).hom (R.space (k + 1))) :=
  twistedPairWeil (R.char k) ((ξ k, y k), 1) (R.datum k)

/-- The action of `(g, h)` on the moved datum is that of `(g * g_k, h)` on the datum. -/
lemma twistedPairWeil_movedDatum (k : ℕ) (g : New.G E (R.signs k))
    (h : New.G E (R.signs (k + 1))) :
    twistedPairWeil (R.char k) (g, h) (R.movedDatum ξ y k) =
      twistedPairWeil (R.char k) (g * (ξ k, y k), h) (R.datum k) := by
  rw [movedDatum, rep_apply_apply, mk_mul_mk, mul_one]

/-- The function on the Bessel group `R_k` that enters step `k + 1` of the unfolding: `source` for
`k = 0`, and `γ ↦ 𝒲_k (γ g_k)` with `g_k = (ξ k, y k)` for `k > 0`. -/
noncomputable def unfoldStageOn :
    ∀ (k : ℕ) (hk : k ≤ R.len), (R.grading k hk).besselGroup → ℂ
  | 0, _ => R.source
  | k + 1, hk => fun γ ↦
    (R.grading k (by omega)).unfoldStep (R.grading (k + 1) hk) (R.char k)
      (R.movedDatum ξ y k) (unfoldStageOn k (by omega)) (γ.1 * (ξ (k + 1), y (k + 1)))

/-- The function `𝒲_{k+1}` on `U(Y_{k+1})` that the first `k + 1` unfolding steps leave. -/
noncomputable def unfoldStage (k : ℕ) (hk : k ≤ R.len) {X' : Type} {s : ℕ} [DecidableEq X']
    (Y' : Grading (R.space (k + 1)) R.N X' s) : New.G E (R.signs (k + 1)) → ℂ :=
  (R.grading k hk).unfoldStep Y' (R.char k) (R.movedDatum ξ y k) (R.unfoldStageOn ξ y k hk)

/-- `sh Λ⁺ = a Λ'⁻` for consecutive stages of the row. -/
lemma map_stringMapFin_latticePlus (k : ℕ) (hk : k + 1 ≤ R.len) :
    ((R.grading k (by omega)).latticePlus 1).map
        (((R.grading k (by omega)).stringMapFin (R.grading (k + 1) hk)).restrictScalars (Ô E)) =
      R.a.val • (R.grading (k + 1) hk).latticeMinus 1 :=
  (R.spans k (by omega)).map_stringMapFin_latticePlus (R.spans (k + 1) hk) R.isSplitSquarefree
    (R.genericConst_eq k hk) (R.v_genericConst k (by omega))

/-- The functions `𝒲_{k+1}` on the stages with an odd string vanish on the Bessel orbit of every
point whose lattice splits along `X_{k+1}` at a place of `π`. For the row of admissible data this
holds when the source form is ramified. -/
def VanishesAtSplit : Prop :=
  ∀ (ξ : ∀ k : ℕ, GInf E (R.signs k)) (y : ∀ k : ℕ, Gf E (R.Y k)) (k : ℕ) (hk : k + 1 ≤ R.len),
    Odd (R.len - (k + 1)) → ∀ w ∈ R.P, ∀ (γ : (R.grading (k + 1) hk).besselGroup)
      (a : GInf E (R.signs (k + 1))) (x : Gf E (R.Y (k + 1))),
      (R.grading (k + 1) hk).LatticeSplitsAt w x →
        R.unfoldStage ξ y k (by omega) (R.grading (k + 1) hk) (γ.val * (a, x)) = 0

/-- **Support**. Let `𝒲_{k+1}` be the function `unfoldStage` on `U(Y_{k+1})` that `k + 1` unfolding
steps leave, built from the outer points `(ξ i, y i)` with `y 0` integral. Suppose that the row
vanishes at split lattices (`VanishesAtSplit`), that `𝒲_{k+1} (a, x) ≠ 0`, and that `r'` is a finite
point of the Bessel subgroup such that the lattice `Λ'` of `r' x` is graded. Then
`q̄ ^ (k+1) Λ⁻ ⊆ Λ'⁻` and `q ^ (k+1) Λ'⁻ ⊆ Λ⁻`, where `Λ` is the lattice of `1` in `Y_{k+1}` and
`Λ⁻`, `Λ'⁻` are the intersections with the span of the string. -/
theorem hasLatticeBounds_of_unfoldStage_ne_zero (h_split : R.VanishesAtSplit)
    (hy₀ : y 0 ∈ stdLevel E (R.Y 0)) (k : ℕ) (hk : k + 1 ≤ R.len)
    (a : GInf E (R.signs (k + 1))) (x : Gf E (R.Y (k + 1)))
    (h_ne : R.unfoldStage ξ y k (by omega) (R.grading (k + 1) hk) (a, x) ≠ 0)
    {r' : Gf E (R.Y (k + 1))} (hr' : r' ∈ (R.grading (k + 1) hk).besselFin)
    (h_graded' : (R.grading (k + 1) hk).IsGraded ((R.space (k + 1)).lattice (r' * x))) :
    (R.grading (k + 1) hk).HasLatticeBounds R.q.val (k + 1) (r' * x) := by
  induction k using Nat.strongRec with | ind k ih =>
  -- At some point `γ g_k` the function of the previous stage and the partial theta sum are both
  -- non-zero. The orbit of this point has a graded lattice with the bounds for `k`.
  obtain ⟨γ, hγ⟩ : ∃ γ : (R.grading k (by omega)).besselGroup,
      R.unfoldStageOn ξ y k (by omega) γ *
        (R.grading k (by omega)).constTermAtStringMap (R.grading (k + 1) hk) (R.char k)
          (R.movedDatum ξ y k) γ.1 (a, x) ≠ 0 :=
    exists_ne_zero_of_integral_ne_zero h_ne
  obtain ⟨r, hr, h_graded, h_bounds⟩ :
      (R.grading k (by omega)).HasBoundedOrbit R.q.val k (γ.1 * (ξ k, y k)).2 := by
    cases k with
    | zero =>
      exact (R.spans 0 _).hasBoundedOrbit_zero _ (snd_mem_besselFin _ γ⁻¹.2) (by simpa using hy₀)
    | succ k =>
      -- `unfoldStageOn` at stage `k + 1` is a value of `𝒲_{k+1}`, so the induction hypothesis
      -- applies to every graded lattice in the orbit.
      let g : New.G E (R.signs (k + 1)) := γ.1 * (ξ (k + 1), y (k + 1))
      have h_prev : R.unfoldStage ξ y k (by omega) (R.grading (k + 1) (by omega)) g ≠ 0 :=
        left_ne_zero_of_mul hγ
      exact .of_forall fun r ↦ ih k .refl _ g.1 g.2 h_prev
  have term_ne : (R.grading k (by omega)).constTermAtStringMap (R.grading (k + 1) hk) (R.char k)
      (R.datum k) (γ.1 * (ξ k, y k)) (a, x) ≠ 0 := by
    simpa only [constTermAtStringMap, twistedPairWeil_movedDatum] using right_ne_zero_of_mul hγ
  -- Frequency: a non-zero term forces the shifted projection `Λ⁺`, scaled by `q̄ / a`, of the
  -- lattice at stage `k` into `latticeMinus` at stage `k + 1`.
  have h_freq : (star R.q / R.a).val •
      ((R.grading k (by omega)).latticePlus (r * (γ.1 * (ξ k, y k)).2)).map
        (((R.grading k (by omega)).stringMapFin (R.grading (k + 1) hk)).restrictScalars (Ô E)) ≤
      (R.grading (k + 1) hk).latticeMinus (r' * x) := by
    rw [R.star_q_div]
    exact smul_map_stringMapFin_latticePlus_le term_ne R.gen (R.finDatum_fixed k) hr h_graded hr'
      h_graded'
  -- Sandwich: with the upper bound at stage `k` this gives the lower bound at stage `k + 1`.
  have h_lower : star R.q.val ^ (k + 1) • (R.grading (k + 1) hk).latticeMinus 1 ≤
      (R.grading (k + 1) hk).latticeMinus (r' * x) :=
    smul_latticeMinus_le_of_map_latticePlus (R.map_stringMapFin_latticePlus k hk).ge
      h_bounds.upper h_freq
  obtain h_bounds' | ⟨h_odd, w, hw, h_splits⟩ :=
    (R.spans (k + 1) hk).hasLatticeBounds_or_latticeSplitsAt R.isSplitSquarefree R.q_unit h_lower
  · exact h_bounds'
  -- Otherwise the lattice splits at a place of `π`, where `𝒲_{k+1}` vanishes.
  let r₀ : (R.grading (k + 1) hk).besselGroup := ⟨(1, r'), hr'⟩
  have h_zero : R.unfoldStage ξ y k (by omega) (R.grading (k + 1) hk) (a, x) = 0 := by
    simpa [r₀] using h_split ξ y k hk h_odd w hw r₀⁻¹ a _ h_splits
  exact absurd h_zero h_ne

end StageRow

end New.Seesaw
