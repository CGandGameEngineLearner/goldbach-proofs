import New.UpperBound.Divisibility.MarkedPrimes
import New.UpperBound.Kernels.ThetaLiftGauge

/-!
# p-adic gauge bounds for chains of theta lifts and restrictions to `Y_m`

This file proves that the value of a chain of theta lifts is a sum over classes. It deduces a
general p-adic gauge bound for the chain. It then gives gauge and norm bounds for the restriction
`New.Data.restrictToY` to `Y_m`, and describes the values of source forms. `New.weylGauge` is the
gauge of a vector at a finite point `g`: a maximum of p-adic absolute values read through the
embedding ι of `[PadicPlace p]`. `New.GaugeLe d c φ` says that `φ g` has gauge at most `c` at
`g * d` for all `g`.

## Main definitions and results

* `New.Data.chainCombination_eq_sum`: take a chain that is jointly invariant for the kernels
  `D.liftKernel ϑ`. Its value at `g D.m` is a sum over tuples of classes for the levels
  `D.levelX j`, `j < D.m`, and over the tuples x in the support of Ψ. The terms are the kernel
  products times Ψ x.
* `New.Data.IsWeakChainDatum.gaugeLe_chain`: let `Ψ` be a weak chain datum for the twist `ϑ`, and
  let the places of `ϑ` have norm prime to `p`. Suppose every datum of the chain, changed by an
  operator `t j` that commutes with the levels, multiplies gauges by at most `p ^ r j` from the base
  point `d j` to `d (j + 1)`. Then the `Ψ`-combination of the chains sends a source form of gauge at
  most 1 at `d 0` to a form of gauge at most `p ^ ∑ r j` at `d D.m`.

Throughout, `D : Data P` fixes a CM field `E = D.E`, primes `p₀`, `p₁`, `N = D.N`, an integer
`π = D.piN` of `E` with `π π̄ = N`, and a length `m = D.m`. The type `D.X j` indexes a basis of a
definite hermitian space `X_j` over `E`, and `Gf D.E (D.X j)` is the group of finite adelic points
of its unitary group. Forms on `X_j` (`D.FormX j`) are algebraic automorphic forms on this group.
The level of `X_j` is `D.levelX j`, the elements of the integral subgroup `D.chosenLevel` whose last
row is `(0, …, 0, 1)` modulo `π`. Source forms are the forms on `X_0` fixed by `D.levelX 0`.

Notions from other files:
* `New.Data.Twist`: A twist: a tame character (`New.Data.TameChar`) whose tame part is non-trivial
  at every place of its set Q.
* `New.Data.Translations`: Tuples (x_j) of finite adelic matrices with rows X_{j+1} and columns X_j,
  the translations that define the data of a chain.
* `New.IsJointlyInvariant`: the tensor ∑_x L_x ⊗ Φ_{x,m−1} ⊗ ⋯ ⊗ Φ_{x,0} is unchanged by the joint
  action of the levels K_j, j < m.
* `New.Data.translateDatum`: The j-th datum of the tuple x: the normalised vacuum of Hom(X_j,
  X_{j+1}) translated by the finite Heisenberg operator of x_j.
* `New.Data.piNPlaces`: the set of primes dividing `π`, where `π π̄ = N`.
-/

noncomputable section

namespace New.Data

/-!
## Standard data at p and the chain value as a sum over classes

Ψ is a finitely supported function on tuples x of translations, and `New.Data.IsWeakChainDatum`
records where these are integral, that the coefficients Ψ x are integral away from the twist, and
that the combination is jointly invariant under the levels.
-/

section StandardData

open Finset Parameters Space

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P) {p : ℕ} [Fact p.Prime]

/-- A place of E above a prime p ≠ N does not lie above N, and its conjugate does not divide π. -/
lemma natCast_notMem_and_star_notMem_piNPlaces_of_ne (hp : p ≠ D.N) {w : FinPlace D.E}
    (hw : ↑p ∈ w.asIdeal) :
    ↑D.N ∉ w.asIdeal ∧ star w ∉ D.piNPlaces := by
  -- A place of `piNPlaces` contains `N`, and `N` is fixed by conjugation.
  suffices hN : ↑D.N ∉ w.asIdeal from
    ⟨hN, fun h ↦ hN (by simpa using D.isSplitLevel_piNPlaces.natCast_level_mem _ h)⟩
  simp [w.natCast_mem_iff_dvd hw, Nat.prime_dvd_prime_iff_eq, Fact.out, hp]

/-- Let x be an admissible tuple of translations for q (the `x_j` become integral at the places
prime to q after multiplication by the image of `New.Data.piMBar`), and S a set of places such that
at each w in S, q is not in w, and δ is `New.Data.piMBar` or the conjugate of w is not chosen. Then
x_j lies in `integralAfter δ S`. -/
lemma mem_integralAfter_of_mem_admissibleTranslations {q : ℕ} {x : D.Translations} {j : ℕ}
    {δ : NumberField.RingOfIntegers D.E}
    {S : FinPlace (P.E D.towerExp) → Prop} (hx : x ∈ D.admissibleTranslations q)
    (hS : ∀ w : FinPlace D.E, S w → ↑q ∉ w.asIdeal ∧ (δ = star D.piM ∨ ¬D.IsChosen (star w))) :
    x j ∈ integralAfter δ S := by
  intro i w hw
  obtain ⟨hq, hδ⟩ := hS w hw
  -- `star piM * x j i` is integral at `w`, so it is enough that `δ * x j i` is at most as large.
  rcases hδ with rfl | not_chosen
  · simpa using hx j i w hq
  -- if `star w` is not chosen, `star piM` is a unit at `w`, while `δ` is integral
  have h_unit : w.valuation D.E ((star D.piM : NumberField.RingOfIntegers D.E) : D.E) = 1 :=
    w.valuation_eq_one_iff_notMem.2 (by simpa [IsChosen, mem_star_place] using not_chosen)
  have h_val :
      Valued.v (evalAt w (algebraMap D.E (𝔸f D.E) ((star D.piM : NumberField.RingOfIntegers D.E) : D.E))) = 1 := by
    simpa [v_algebraMap_eq_valuation] using h_unit
  have hx' : Valued.v (evalAt w (x j i)) ≤ 1 := by
    have h0 : Valued.v (evalAt w (((star D.piM : NumberField.RingOfIntegers D.E) : D.E) * x j i)) ≤ 1 := by
      simpa [coe_star_ringOfIntegers] using hx j i w hq
    rw [map_mul, map_mul, h_val, one_mul] at h0
    exact h0
  rw [map_mul, map_mul]
  exact mul_le_one' (by simpa using w.valuation_le_one (K := D.E) δ) hx'

/-- Let S be a set of finite places, and let x_j be integral at the places of `Set.conjClosure S`,
those in S and their conjugates. Then the datum of x at j, the integral vacuum of the space
Hom(X_j, X_{j+1}) (`homX j`) translated by x_j, is fixed by `projOn (homX j) S`. This operator is
the mean, over integral vectors y, of the Heisenberg translations by the part of y at S and the
conjugate places. -/
lemma projOn_translateDatum {x : D.Translations} {j : ℕ} {S : Set (FinPlace (P.E D.towerExp))}
    (h_int : x j ∈ integralAfter 1 (· ∈ Set.conjClosure S)) :
    projOn (homX j) S (D.translateDatum x j).val = (D.translateDatum x j).val := by
  simp_all [translateDatum, projOn_finHeisenbergOp, intVacuum, mem_integralBox, idem_mul_mem_Ô,
    integralAfter]

/-- If `x` lies in `D.admissibleTranslations q`, then some `x'` in `D.admissibleTranslations q` that
vanishes at all places prime to `D.M * q` (where `D.M = p₀ p₁`) has the same data:
`D.translateDatum x = D.translateDatum x'`. -/
lemma exists_supported_translateDatum_eq {q : ℕ} {x : D.Translations}
    (hx : x ∈ D.admissibleTranslations q) :
    ∃ x' ∈ D.admissibleTranslations q ∩ D.supportedTranslations (D.M * q),
      D.translateDatum x = D.translateDatum x' := by
  -- The part of `x` at the places prime to `M * q` is integral and fixes the vacuum, so it can
  -- be dropped.
  let S : Set (FinPlace D.E) := {w | ↑(D.M * q) ∈ w.asIdeal}
  refine ⟨fun j ↦ idem S • x j, ⟨fun j i w hw ↦ ?_,
    fun j i w (hw : w ∉ S) ↦ by simp [hw]⟩, funext fun j ↦ ?_⟩
  · by_cases h_mem : w ∈ S
    · simpa [h_mem] using hx j i w hw
    · simp [h_mem]
  -- the hypothesis of `mem_integralAfter_of_mem_admissibleTranslations` for `δ = 1`; outside `S`,
  -- both `q` and `M = piM * star piM` are units
  have h_unit_outside (w : FinPlace D.E) (hw : w ∈ Sᶜ) :
      ↑q ∉ w.asIdeal ∧ ((1 : NumberField.RingOfIntegers D.E) = star D.piM ∨ ¬D.IsChosen (star w)) := by
    simp_all [S, ← piM_mul_star, IsChosen, w.2.mul_mem_iff_mem_or_mem]
  have h_int : idem Sᶜ • x j ∈ stdLattice D.E (D.X (j + 1) × D.X j) := fun i ↦
    idem_mul_mem_Ô.2 fun w hw ↦ by simpa using D.mem_integralAfter_of_mem_admissibleTranslations hx
                                     h_unit_outside i w hw
  -- The set `S` is stable under conjugation, so the two parts compose with no phase.
  have h_orth : star (idem Sᶜ : 𝔸f D.E) * idem S = 0 := by
    ext w
    by_cases h_mem : w ∈ S <;> simp_all [S, star_idem]
  -- The two parts of `x j` add up to `x j`, and the integral part fixes the vacuum.
  have h_comp := (D.homX j).finHeisenbergOp_finHeisenbergOp (x := idem S • x j) (y := idem Sᶜ • x j)
    (f := (D.homX j).vacElem)
  rw [finHeisenbergOp_vacElem h_int, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, h_orth,
    ← add_smul, idem_compl, add_sub_cancel, one_smul] at h_comp
  have h_datum : (D.homX j).finHeisenbergOp (x j) (D.homX j).vacElem =
      (D.homX j).finHeisenbergOp (idem S • x j) (D.homX j).vacElem := by simpa using h_comp.symm
  ext1
  simp [translateDatum, Parameters.intVacuum, h_datum]

variable {D} {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

/-- **A chain of lifts is a plain sum.** Let `D.liftKernel ϑ j` be the theta kernel from forms on
`X_j` to forms on `X_{j+1}` for the twist `ϑ`, and let the tensor `∑ x, Ψ x • ⊗ⱼ Φ x j` of data be
jointly invariant under the levels `D.levelX j`, `j < D.m`. Let `φ` be a source form, a form on
`X_0` fixed by its level. The form `chainCombination ϑ Ψ Φ D.m φ` is the sum over `x` of `Ψ x` times
the result of `D.m` successive lifts of `φ` with data `Φ x`. Its value at `g D.m` is the sum, over
tuples `c` of classes for these levels and over `x` in the support of `Ψ`, of `Ψ x` times
`kernelProduct`: the kernels at the points `classPoints c g`, applied in turn to the value of `φ` at
the first point. -/
theorem chainCombination_eq_sum {Φ : D.Translations → ∀ j : ℕ, (D.homX j).finitePart}
    (h_inv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) Φ)
    (φ : D.SourceForm) (g : ∀ j : ℕ, Gf D.E (D.X j)) :
    (chainCombination ϑ Ψ Φ D.m φ).val (g D.m) =
      ∑ c : ∀ j : Fin D.m, StdClasses (D.levelX j), ∑ x ∈ Ψ.support,
        Ψ x • kernelProduct (D.liftKernel ϑ) (Φ x) φ (classPoints c g) D.m := by
  -- The classes for the levels below `D.m` have trivial automorphism groups.
  have free (j : ℕ) (hj : j < D.m) : ∀ g, classAut stdRatPoints (D.levelX j) g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel inf_le_left (by grind [card_X, D.n_mono hj.le])
  simpa [Finsupp.sum] using h_inv.sum_chain_eq_sum_kernelProduct _ free φ.prop g

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`; only the support condition is used: each tuple
`x` in the support of `Ψ` is integral, up to the factor `star D.piM`, at the places prime to
`ϑ.normQ * N`. For a prime `p ≠ N` coprime to `ϑ.normQ`, the datum of `x` at `j` lies in
`New.Parameters.standardData` (the span of the translates of the integral vacuum by points that `δ`
makes integral above `p`) for `δ = D.piMBar`, and for every `δ` if `p` does not divide
`D.M = p₀ p₁`. -/
lemma IsWeakChainDatum.translateDatum_mem_standardData (h_weak : IsWeakChainDatum ϑ Ψ)
    [PadicPlace p] (hQ : p.Coprime ϑ.normQ) (hp : p ≠ D.N) {x : D.Translations}
    (hx : x ∈ Ψ.support) (j : ℕ) {δ : NumberField.RingOfIntegers D.E}
    (hδ : δ = star D.piM ∨ ¬p ∣ D.M) :
    (D.translateDatum x j).val ∈ Parameters.standardData (homX j) δ := by
  -- The datum is the translate of the vacuum by `x j`, which `δ` has to make integral above `p`.
  suffices h_int : x j ∈ Parameters.integralAfter δ fun w ↦ ↑p ∈ w.asIdeal from
    Submodule.subset_span ⟨x j, h_int, rfl⟩
  refine D.mem_integralAfter_of_mem_admissibleTranslations (h_weak.support_subset x hx) fun w hw ↦
    ⟨?_, ?_⟩
  · -- `w` lies above `p`, which is prime to `ϑ.normQ` and to `N`
    rw [Nat.cast_mul, w.2.mul_mem_iff_mem_or_mem, not_or]
    exact ⟨w.2.notMem_of_isCoprime_of_mem hQ.cast hw,
      (D.natCast_notMem_and_star_notMem_piNPlaces_of_ne hp hw).1⟩
  -- as `M = piM * star piM`, a chosen `star w` above `p` forces `p ∣ M`
  refine hδ.imp_right fun h ↦ ?_
  simp_all [← piM_mul_star, IsChosen, ← w.natCast_mem_iff_dvd, w.2.mul_mem_iff_mem_or_mem]

end StandardData

/-!
## Valuation bound for chains with data changed by commuting operators

`New.Kernel.raises` collects the data whose kernel multiplies gauges by at most a constant.
-/

section ChainValuation

open Finset Real

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P}
  {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}

/-- Let the tensor of data `∑ x, Ψ x • ⊗ⱼ Φ x j` be jointly invariant: it is unchanged when `Φ x j`
is moved by `(D.liftKernel ϑ j).ω (a j, a (j + 1))`, for `a j` in the level `D.levelX j` and
`a j = 1` for `j ≥ m = D.m`. Let the `Ψ x` be integral at `p`, and let the kernel of each `Φ x j`
send vectors of gauge `c` at `g * d j` to vectors of gauge at most `p ^ r j * c` at `g' * d (j + 1)`
(`raises`). Then the `Ψ`-combination of the chains of `m` lifts sends a source form of gauge at most
`1` at `d 0` to a form of gauge at most `p ^ ∑ j < m, r j` at `d m`. -/
lemma gaugeLe_chainCombination {Φ : D.Translations → ∀ j : ℕ, (D.homX j).finitePart}
    (h_inv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) Φ)
    (h_int : ∀ x : D.Translations, ‖ιₚ (Ψ x)‖ ≤ 1) (d : ∀ j : ℕ, Gf D.E (D.X j)) {r : ℕ → ℝ}
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < D.m,
      Φ x j ∈ (D.liftKernel ϑ j).raises (d j) (d (j + 1)) (p ^ r j))
    {φ : D.SourceForm} (hφ : GaugeLe (d 0) 1 φ.val) :
    GaugeLe (d D.m) (p ^ ∑ j ∈ range D.m, r j) (chainCombination ϑ Ψ Φ D.m φ) := by
  -- The value at `h` is a plain sum of products of kernels, each of gauge at most `∏ p ^ r j`. The
  -- gauge is ultrametric, so the whole sum obeys the same bound.
  intro h
  obtain ⟨g, rfl⟩ : ∃ g : ∀ j : ℕ, Gf D.E (D.X j), g D.m = h := ⟨Pi.mulSingle D.m h, by simp⟩
  rw [chainCombination_eq_sum h_inv]
  refine weylGauge_sum_le _ (by positivity) fun c _ ↦
    weylGauge_sum_le _ (by positivity) fun x hx ↦ ?_
  have h_term : weylGauge D.columnCount (D.lastEntry D.m) (g D.m * d D.m)
      (kernelProduct (D.liftKernel ϑ) (Φ x) φ.val (classPoints c g) D.m) ≤
      (∏ j ∈ range D.m, max ((p : ℝ) ^ r j) 0) * 1 := by
    simpa only [classPoints_of_le c g le_rfl] using apply_kernelProduct_le_prod_mul (D.liftKernel ϑ)
      (fun j g ↦ weylGauge D.columnCount (D.lastEntry j) (g * d j)) (by simp) (h_raise x hx) hφ
      (classPoints c g)
  grw [weylGauge_smul, h_term, h_int]
  simp [rpow_nonneg, rpow_sum_of_pos, NeZero.pos]

/-- Let `Ψ` be a weak chain datum for the twist `ϑ`: the tensor `∑ x, Ψ x • ⊗ⱼ D.translateDatum x j`
is invariant under the joint action of the levels `D.levelX j`, `j < m = D.m`, and the `Ψ x` are
integral at the primes that do not divide `ϑ.normQ`, such as `p` (`hQ`). Let `t j` be linear
operators on the finite part of `D.homX j`, and let `d j` be base points. Suppose that (a) the `t j`
commute with the action of `D.levelX j × D.levelX (j + 1)` on the data `D.translateDatum x j`, `x`
in the support of `Ψ`; (b) the theta kernel of each `t j (D.translateDatum x j)` sends vectors of
gauge at most `c` at `g * d j` to vectors of gauge at most `p ^ r j * c` at `g' * d (j + 1)`
(`raises`); (c) the source form `φ` has gauge at most `1` at `d 0`. Then the `Ψ`-combination of the
chains of `m` lifts with data `t j (D.translateDatum x j)` sends `φ` to a form of gauge at most
`p ^ ∑ j < m, r j` at `d m`. -/
lemma IsWeakChainDatum.gaugeLe_chain (h_weak : IsWeakChainDatum ϑ Ψ) (hQ : p.Coprime ϑ.normQ)
    (t : ∀ j : ℕ, Module.End ℂ (D.homX j).finitePart)
    (ht : ∀ j : ℕ, ∀ x ∈ Ψ.support, ∀ a : D.levelX j, ∀ b ∈ D.levelX (j + 1),
      (D.liftKernel ϑ j).ω (a, b) (t j (D.translateDatum x j)) =
        t j ((D.liftKernel ϑ j).ω (a, b) (D.translateDatum x j)))
    (d : ∀ j : ℕ, Gf D.E (D.X j)) {r : ℕ → ℝ}
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < D.m,
      t j (D.translateDatum x j) ∈ (D.liftKernel ϑ j).raises (d j) (d (j + 1)) (p ^ r j))
    {φ : D.SourceForm} (hφ : GaugeLe (d 0) 1 φ.val) :
    GaugeLe (d D.m) (p ^ ∑ j ∈ range D.m, r j)
      (chainCombination ϑ Ψ (fun (x : D.Translations) (j : ℕ) ↦ t j (D.translateDatum x j))
        D.m φ) := by
  -- The changed data are still jointly invariant, as the `t j` commute with the levels.
  have h_inv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x ↦ Ψ x • LinearMap.id) fun x j ↦ t j (D.translateDatum x j) := fun a ha β ↦ by
    -- apply the invariance of the original data to `β` composed with the tensor of the `t j`
    simpa +contextual [*] using
      h_weak.isJointlyInvariant a ha (β ∘ₗ TensorChain.map (fun j ↦ t j) D.m)
  exact gaugeLe_chainCombination h_inv (fun x ↦ by simpa using h_weak.integral x p hQ ιₚ) d h_raise
    hφ

lemma norm_star_piMBar_le_one : ‖ιₚ (star D.piMBar)‖ ≤ 1 :=
  norm_le_one_of_isIntegral (ιₚ.comp (starRingEnd _)) D.piMBar.prop.algebraMap

end ChainValuation

end New.Data

/-! ## Gauge and norm bounds for the restriction of forms -/

section RestrictionGauge

open Matrix Finset Valued WithZero New IsSplitLevel Gf NeZero Fintype

namespace New.Data

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
open scoped Classical in
/-- Let `φ : D.FormX D.m` be an algebraic automorphic form on the unitary group of the hermitian
space `X_m`, and `D.restrictToY φ` its restriction to the subspace `Y_m` orthogonal to the last
basis vector. For each infinite place `τ : D.Φ` of `E`, let `w = inducedPlace τ` be the place above
`p` that `ιₚ ∘ τ` induces; the map `adeleExtension (weightEmbedding ιₚ τ)` reads an adele in `ℂ_[p]`
through its component at the conjugate place `w̄`. Suppose that this component of `d` is
`diag (1, …, 1, N)` if `w̄` lies in `D.piNPlaces`, the primes dividing `π = D.piN` (where
`π π̄ = N`), and `1` otherwise. Then `GaugeLe d c φ` implies the bound `c` for the restriction, with
base point `1`. -/
lemma GaugeLe.restrictToY_of_diag {d : Gf D.E (D.X D.m)}
    (hd : ∀ τ : D.Φ, GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val =
      diagGL fun i : D.X D.m ↦ if i.isLeft then 1 else
        if star (inducedPlace τ) ∈ D.piNPlaces then Units.mk0 ↑D.N NeZero.out else 1)
    {c : ℝ} {φ : D.FormX D.m} (hφ : GaugeLe d c φ) : GaugeLe 1 c (D.restrictToY φ) := by
  -- The branching map turns the action of `d⁻¹` into a scalar with the absolute value of the scalar
  -- in `restrictToY`; and it has integer entries, so it does not increase norms.
  have h_integral (ξ : WeylIndex (D.X D.m) D.columnCount → ℂ_[p]) :
    ‖D.branching.map (↑) *ᵥ ξ‖ ≤ ‖ξ‖ := by
    simpa using norm_mulVec_le (c := 1) (by simp [IsUltrametricDist.norm_intCast_le_one]) ξ
  intro g
  suffices h_eq : weylGauge D.columnsY (D.lastEntry D.m) (g * 1) ((D.restrictToY φ).1 g) =
      ‖D.branching.map (↑) *ᵥ weylRep D.columnCount (D.lastEntry D.m) (fun τ ↦
          GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (D.borderU g * d)⁻¹.1) *ᵥ
        (ιₚ ∘ φ.1 (D.borderU g))‖ from
    h_eq.trans_le ((h_integral _).trans (hφ (D.borderU g)))
  -- At `τ`, `(diag (g, 1) * d)⁻¹` is the block matrix `diag (g⁻¹, s τ)`.
  let s (τ : D.Φ) : ℂ_[p]ˣ := (d.1.map (adeleExtension (weightEmbedding ιₚ τ))).det⁻¹
  have h_block (τ : D.Φ) : ((D.borderU g * d)⁻¹.1.map (adeleExtension (weightEmbedding ιₚ τ))).1 =
      GL.blockScalar (fun _ ↦ D.lastIndexEquiv.sumCongr (.refl _))
        (fun τ ↦ ((g * 1)⁻¹.1.map (adeleExtension (weightEmbedding ιₚ τ))).1) (fun τ ↦ s τ) τ := by
    simp [s, ← map_inv, ← ext_iff, borderU, GL.blockScalar, map_inv _ d.1, hd]
  let a : ℂ := ∏ τ : D.Φ, Φ τ (star (D.piN : D.E)) ^ (-D.branchExponent τ)
  have h_restrict : (D.restrictToY φ).1 g = a • D.branching.map (↑) *ᵥ φ.1 (D.borderU g) := rfl
  have h_intertwine : D.branching.map (↑) * weylRep D.columnCount (D.lastEntry D.m) (fun τ ↦
        GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (D.borderU g * d)⁻¹.1) =
      (∏ τ, s τ ^ D.branchExponent τ) • (weylRep D.columnsY (D.lastEntry D.m) (fun τ ↦
          GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (g * 1)⁻¹.1) *
        D.branching.map (↑)) :=
    D.isBranchingMap_branching.mul_weylRep _ _ s _ h_block
  -- The scalars: `weightEmbedding ιₚ τ π = ιₚ (Φ τ π̄)` has the absolute value of `N` if
  -- `star (inducedPlace τ)` divides `π`, and is a unit if not.
  have h_norm (τ : D.Φ) : NormedField.valuation.comap (weightEmbedding ιₚ τ) D.piN =
      NormedField.valuation.comap (weightEmbedding ιₚ τ)
        (if star (inducedPlace τ) ∈ D.piNPlaces then D.N else 1) := by
    rw [(isEquiv_placeOfEmb (weightEmbedding ιₚ τ)).eq_iff]
    split <;> simp_all [inducedPlace, placeOfEmb_comp_star, ← v_algebraMap_eq_valuation,
      v_algebraMap_eq_intValuation, intValuation_piN, D.isSplitLevel_piNPlaces.v_natCast, piNPlaces]
  have h_scalar : ‖ιₚ a‖ = ‖((∏ τ, s τ ^ D.branchExponent τ : ℂ_[p]ˣ) : ℂ_[p])‖ := by
    have h_prod : ∏ τ, ‖weightEmbedding ιₚ τ (D.piN : D.E)‖ ^ D.branchExponent τ =
        ∏ τ, ‖weightEmbedding ιₚ τ (if star (inducedPlace τ) ∈ D.piNPlaces then (D.N : D.E) else 1)‖
          ^ D.branchExponent τ :=
      prod_congr rfl fun τ _ ↦ congrArg (· ^ D.branchExponent τ) (congrArg NNReal.toReal (h_norm τ))
    simpa [a, s, hd, apply_ite, starRingEnd_apply (R := D.E)] using h_prod
  have h_comp : ιₚ ∘ (D.branching.map (↑) *ᵥ φ.1 (D.borderU g)) =
      D.branching.map (↑) *ᵥ (ιₚ ∘ φ.1 (D.borderU g)) := funext (by simp [mulVec_eq_sum])
  rw [h_restrict, weylGauge_smul, mulVec_mulVec]
  -- `erw`, as `D.X D.m` and `InitIndex ⊕ Unit` agree only after unfolding
  erw [h_intertwine, smul_mulVec, ← mulVec_mulVec, Units.smul_def, norm_smul]
  rw [h_scalar, weylGauge, h_comp]

/-- For `p ≠ N`, a form that has gauge at most `c` at every point has a restriction to `Y_m` with
the same bound. -/
lemma GaugeLe.restrictToY (hp : p ≠ D.N) {c : ℝ} {φ : D.FormX D.m} (hφ : GaugeLe 1 c φ) :
    GaugeLe 1 c (D.restrictToY φ) :=
  restrictToY_of_diag D
    (by simp [D.natCast_notMem_and_star_notMem_piNPlaces_of_ne hp, p_mem_inducedPlace,
      Units.ext_iff]) hφ

/-- For every embedding `σ` of `ℂ`, the squared norm of `σ` of the value at `h` of the restriction
of `φ` to `Y_m` is at most `exp (x ^ 70) N ^ (-∑ τ, n_τ)` times that of `σ` of the value of `φ` at
`D.borderU h = diag (h, 1)`. Here `weylNormSq` is the squared norm for the Gram matrix of the Weyl
module, `x = D.x` is the large integer `D.natX` that sets the scale of the data `D`, and
`n_τ = D.branchExponent τ` is the sum of the entries of the weight on `X_m` at `τ` minus that of the
weight on `Y_m`. -/
lemma weylNormSq_restrictToY_le (σ : ℂ →+* ℂ) (φ : D.FormX D.m) (h : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (D.restrictToY φ).val h) ≤
      Real.exp (D.x ^ 70 - (∑ τ : D.Φ, D.branchExponent τ : ℝ) * Real.log D.N) *
        weylNormSq (σ ∘ φ.val (D.borderU h)) := by
  -- As `|σ τ π̄|² = N`, the scalar `c` in `restrictToY` has squared modulus `N ^ (-∑ τ, n_τ)`.
  -- The matrix `branching` has integer entries, so it commutes with `σ`, and it multiplies
  -- `weylNormSq` by at most `exp (x ^ 70)`.
  let c : ℂ := ∏ τ : D.Φ, Φ τ (star (D.piN : D.E)) ^ (-D.branchExponent τ)
  have log_π (τ : D.Φ) : 2 * Real.log ‖weightEmbedding σ τ D.piN‖ = Real.log D.N := by
    have h_pi : (D.piN : D.E) * star (D.piN : D.E) = D.N := by exact_mod_cast D.piN_mul_star
    have h_mul : ‖weightEmbedding σ τ ((D.piN : D.E) * star (D.piN : D.E))‖ = (D.N : ℝ) := by
      rw [h_pi, map_natCast, Complex.norm_natCast]
    -- the embeddings commute with conjugation, so the left side is `‖π‖ ^ 2`
    have h_sq : ‖weightEmbedding σ τ D.piN‖ ^ 2 = (D.N : ℝ) := by
      simpa [← sq, -RingHom.coe_comp] using h_mul
    simpa [Real.log_pow] using congrArg Real.log h_sq
  have res_eq : weylNormSq (σ ∘ (D.restrictToY φ).val h) =
      ‖σ c‖ ^ 2 * weylNormSq (D.branching.map (↑) *ᵥ σ ∘ φ.val (D.borderU h)) :=
    (weylNormSq_comp_smul _ σ c).trans (by simp [c, Function.comp_def, σ.map_mulVec])
  have log_c : Real.log (‖σ c‖ ^ 2) = -((∑ τ, D.branchExponent τ : ℝ) * Real.log D.N) := by
    have h_norm_c : ‖σ c‖ = ∏ τ : D.Φ, ‖weightEmbedding σ τ D.piN‖ ^ (-D.branchExponent τ) := by
      simp [c, starRingEnd_apply (R := D.E)]
    rw [h_norm_c, Real.log_pow, Real.log_prod fun τ _ ↦ zpow_ne_zero _ (by simp), mul_sum,
      sum_mul, ← sum_neg_distrib]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [Real.log_zpow, mul_left_comm, Nat.cast_ofNat, log_π τ, Int.cast_neg, neg_mul]
  calc
    _ = ‖σ c‖ ^ 2 * weylNormSq (D.branching.map (↑) *ᵥ σ ∘ φ.val (D.borderU h)) := res_eq
    _ ≤ ‖σ c‖ ^ 2 * (Real.exp (D.x ^ 70) * weylNormSq (σ ∘ φ.val (D.borderU h))) := by
      grw [D.isBranchingMap_branching.weylNormSq_le]
    _ ≤ _ := by
      grw [← mul_assoc, Real.le_exp_of_log_le log_c.le, ← Real.exp_add, neg_add_eq_sub]
      exact weylNormSq_nonneg _

end New.Data

end RestrictionGauge

/-! ## Values of source forms -/

section SourceValues

open Matrix

namespace New.Data

/-- The weight on the hermitian space `X₀` has `D.columnCount τ h` columns of height `h` in its
Young diagram at the infinite place `τ`, and last entry `D.lastEntry 0 = 0`. Let `ζ` be a vector of
its Weyl module, `toPoly` of `ιₚ ∘ ζ` its polynomial, and `z_τ` the first column of variables at
`τ`, indexed by the basis of `X₀`. Then `ζ` has gauge at most `1` at `g` if and only if this
polynomial, after the substitution `rowSubst` of `g z_τ` for `z_τ`, is a combination of the
`∏_τ (a_τ! / α_τ!) z_τ ^ α_τ` with `|α_τ| = a_τ` and coefficients in the unit ball `valRingCp p` of
`ℂ_[p]`. Here `g` is read at the place induced by `ιₚ` and the complex embedding `New.Φ τ` chosen at
`τ`, and `a_τ`, the length of the one row of the weight at `τ`, is `D.a` at the places in
`D.aPlaces` and `0` at the others. -/
lemma weylGauge_le_one_iff_mem_span {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P) {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (g : Gf D.E (D.X 0)) (ζ : WeylIndex (D.X 0) D.columnCount → ℂ) :
    weylGauge D.columnCount (D.lastEntry 0) g ζ ≤ 1 ↔
      rowSubst (fun τ : D.Φ ↦ (g : Matrix (D.X 0) (D.X 0) (𝔸f D.E)).map
          (adeleExtension (ιₚ.comp (New.Φ τ))))
          (toPoly (fun _ : D.Φ ↦ D.X 0) D.columnCount (ιₚ ∘ ζ)) ∈
        Submodule.span (valRingCp p) (multinomialMonomial ℂ_[p] ''
          {α | ∀ τ : D.Φ, ∑ b : D.X 0, α τ b = if τ ∈ D.aPlaces then D.a else 0}) := by
  classical
  -- The gauge at `g` is the norm of `ζ` moved by the Schur matrix of the conjugate `z` of `g⁻¹`. On
  -- polynomials this substitutes `zᵀ`, and the weight of `X₀` has one row at each place.
  let z (τ : D.Φ) : Matrix (D.X 0) (D.X 0) ℂ_[p] :=
    g⁻¹.val.val.map (adeleExtension (weightEmbedding ιₚ τ))
  have h_card : Fintype.card (D.X 0) = D.k := by simp [D.card_X, Data.n]
  have h_gauge :
      weylGauge D.columnCount (D.lastEntry 0) g ζ = ‖schur D.columnCount z *ᵥ ιₚ ∘ ζ‖ := by
    simp [weylGauge, weylRep, Data.lastEntry, z, -map_inv, -coe_units_inv]
  -- As `g` is unitary, the transpose of the conjugate of `g⁻¹` is `g`.
  have h_transpose (τ : D.Φ) : (z τ)ᵀ =
      (g : Matrix (D.X 0) (D.X 0) (𝔸f D.E)).map (adeleExtension (ιₚ.comp (New.Φ τ))) := by
    ext a b
    simp only [z, U.inv_val_eq_conjTranspose g, transpose_apply, map_apply, conjTranspose_apply,
      ← adeleExtension_star, star_star]
  have h_poly : toPoly (fun _ : D.Φ ↦ D.X 0) D.columnCount (schur D.columnCount z *ᵥ ιₚ ∘ ζ) =
      rowSubst (fun τ : D.Φ ↦ (z τ)ᵀ) (toPoly (fun _ : D.Φ ↦ D.X 0) D.columnCount (ιₚ ∘ ζ)) := by
    simp [toPoly_schur, detPow, schurDetExp]
  have h_row (τ : D.Φ) : D.columnCount τ 1 = if τ ∈ D.aPlaces then D.a else 0 := ite_eq_left rfl
  have h_rank (τ : D.Φ) : 1 < rankAt (fun _ : D.Φ ↦ D.X 0) τ := by grind [D.ten_thousand_le_m]
  have h_one_row (τ : D.Φ) (h : ℕ) (h_one : 1 < h) (h_lt : h < rankAt (fun _ : D.Φ ↦ D.X 0) τ) :
      D.columnCount τ h = 0 := by grind [Data.columnCount]
  simp only [← h_transpose, ← h_poly, ← h_row, h_gauge]
  -- The gauge is the largest norm of a coordinate, and `valRingCp p` is the unit ball.
  rw [toPoly_mem_span_multinomialMonomial_iff h_rank h_one_row,
    pi_norm_le_iff_of_nonneg zero_le_one]
  rfl

end New.Data

end SourceValues

/-! ## Split wild chain gauge and global ramification budget (R1, PR `#1236`) -/

section SplitWildChain

open Finset Real New New.Data New.Parameters

/-- **R1 chain consumer — `m`-lift split wild gauge bound on `D.restrictedChain ϑ Ψ`
(`GoldbachResearch` PR `#1236`, `upper-per-place-gauge.md`, `lead-c 20:25 D` & `21:11 UTC`):**

For any totally real number field `kBase`, admissible datum `D : Data P`, prime `p ≠ D.N` prime to
`ϑ.normQ` (including `p = 2` and arbitrary wild ramification in `D.E`), split wild theta model
`M : ERH.SplitWildThetaModel D.E p` (certified by any of the 5 PR `#1236` routes in
`ERH.SplitWildCert`), ANY native per-place upper scale `t_scale : D.Φ → ℂ` (e.g.
`Φ τ (D.piM : D.E) * M_θ.s_upper τ`), and lift-wise translated-section row-product uniformity
`M.HasRowProducts t_scale` on `P.standardData` of each lift `j < D.m`: the
`t_scale / D.periodProfile`-rescaled restricted chain sends every integral source form `φ` to a
form of `p`-adic gauge at most
`p ^ ∑ j < D.m, (diagramDigitSumLoss_j - CartierGain_j + boxes_j * M.Δ)`. -/
theorem _root_.ERH.gaugeLe_restrictedChain_of_splitWild {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (hΨ : IsWeakChainDatum ϑ Ψ)
    (hQ : p.Coprime ϑ.normQ) (hN : p ≠ D.N)
    (M : ERH.SplitWildThetaModel D.E p)
    (t_scale : D.Φ → ℂ)
    (h_rep : ∀ j < D.m,
      M.HasRowProducts (n := D.X j) (n' := D.X (j + 1))
        t_scale (P.standardData (D.homX j) (star D.piM) : Set _))
    {φ : D.SourceForm} (hφ : φ ∈ D.integralSourceForms) :
    GaugeLe 1 ((p : ℝ) ^ ∑ j ∈ range D.m,
      (diagramDigitSumLoss p D.columnCount (D.n (j + 1)) -
        ∑ τ : D.Φ, M.gain (M.row τ) * boxesAt D.columnCount (D.n (j + 1)) τ +
        (boxes D.columnCount (D.n (j + 1)) : ℝ) * M.Δ))
      ((∏ j ∈ range D.m, ∏ τ : D.Φ,
          (t_scale τ / D.periodProfile τ) ^
            boxesAt D.columnCount (D.n (j + 1)) τ) •
        D.restrictedChain ϑ Ψ φ) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp_ne1 : (p : ℝ) ≠ 1 := by exact_mod_cast (Fact.out : p.Prime).ne_one
  let s_rel (τ : D.Φ) : ℂ := t_scale τ / D.periodProfile τ
  let s_lift (j : ℕ) : ℂ :=
    ∏ τ : D.Φ, s_rel τ ^ boxesAt D.columnCount (D.n (j + 1)) τ
  by_cases hs0 : ∃ j ∈ range D.m, s_lift j = 0
  · have hprod0 : ∏ j ∈ range D.m, s_lift j = 0 := Finset.prod_eq_zero_iff.2 hs0
    change GaugeLe 1 _ ((∏ j ∈ range D.m, s_lift j) • D.restrictedChain ϑ Ψ φ)
    rw [hprod0, zero_smul]
    intro g
    simp only [Submodule.coe_zero, Pi.zero_apply, weylGauge]
    have h0 : (ιₚ ∘ (0 : WeylIndex (D.Y D.m) D.columnsY → ℂ)) = 0 := funext fun _ ↦ map_zero ιₚ
    rw [h0, Matrix.mulVec_zero, norm_zero]
    exact Real.rpow_nonneg hp_pos.le _
  push Not at hs0
  let r (j : ℕ) : ℝ :=
    diagramDigitSumLoss p D.columnCount (D.n (j + 1)) -
      ∑ τ : D.Φ, M.gain (M.row τ) * boxesAt D.columnCount (D.n (j + 1)) τ +
      (boxes D.columnCount (D.n (j + 1)) : ℝ) * M.Δ
  let u (j : ℕ) : ℝ := Real.logb p ‖ιₚ (s_lift j)‖
  have hu_pow (j : ℕ) (hj : j < D.m) : (p : ℝ) ^ u j = ‖ιₚ (s_lift j)‖ :=
    Real.rpow_logb hp_pos hp_ne1 (norm_pos_iff.2 ((map_ne_zero ιₚ).2 (hs0 j (mem_range.2 hj))))
  have h_raises (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) (hj : j < D.m) :
      D.translateDatum x j ∈ (D.liftKernel ϑ j).raises 1 1 ((p : ℝ) ^ (r j - u j)) := by
    have h_std : (D.translateDatum x j).val ∈ P.standardData (D.homX j) (star D.piM) :=
      hΨ.translateDatum_mem_standardData hQ hN hx j (.inl rfl)
    obtain weight : (D.chainChar ϑ j.succ).HasWeight (-D.liftWeight j.succ ·)
        (D.liftTamePart (ϑ.pow j.succ) j.succ) := D.hasWeight_liftChar
    have ha : (rankTwist (n := D.X j) (D.chainChar ϑ j.succ)).HasWeight (D.lastEntry (j + 1))
        (D.liftTamePart (ϑ.pow j.succ) j.succ) := by
      convert weight.hasWeight_rankTwist (n := D.X j)
      grind [lastEntry, card_X]
    have hb := weight.hasWeight_rankTwist (n := D.X (j + 1))
    have h_mem := M.omega_mem_raises (hκ := D.isLiftWeight_columnCount j)
      (ha := ha) (hb := hb) (K := D.levelX j)
      (fun _ hf _ hg _ hh ↦ pairWeil_mem_standardData ha hb hf hg hh)
      (h_rep j hj) h_std (x := 1) (d := 1) (y := 1) (one_mem _) (one_mem _) (ud := 1)
      (fun τ ↦ by simp) (M_diag := 1) (fun i' ↦ by rw [diagonalWeight_one])
    have h_one : (New.thetaKernel (D.isLiftWeight_columnCount j)
        t_scale ha hb (D.levelX j)).ω (1, 1 * 1 * 1) (D.translateDatum x j) =
          D.translateDatum x j := by
      simp [Prod.mk_one_one]
    dsimp only at h_mem
    rw [h_one, one_mul] at h_mem
    have h_fn :
        t_scale = (fun τ : NumberField.InfinitePlace D.E ↦ s_rel τ * D.periodProfile τ) :=
      funext fun τ ↦ (div_mul_cancel₀ (t_scale τ) (D.periodProfile_ne_zero τ)).symm
    rw [h_fn] at h_mem
    have h_mem' := New.smul_mem_raises_thetaKernel_of_mul
      (D.isLiftWeight_columnCount j) D.periodProfile s_rel h_mem
    have h_exp :
        diagramDigitSumLoss p D.columnCount (Fintype.card (D.X (j + 1))) -
          ∑ τ : NumberField.InfinitePlace D.E,
            M.gain (M.row τ) * boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ +
          (boxes D.columnCount (Fintype.card (D.X (j + 1))) : ℝ) * M.Δ = r j := by
      simp only [r, card_X]
    have h_s : (∏ τ : NumberField.InfinitePlace D.E,
        s_rel τ ^ boxesAt D.columnCount (Fintype.card (D.X (j + 1))) τ) = s_lift j := by
      simp only [s_lift, card_X]
    rw [h_exp, h_s] at h_mem'
    have h_unsmul := (D.liftKernel ϑ j).smul_mem_raises (z := (s_lift j)⁻¹) h_mem'
      (B' := (p : ℝ) ^ (r j - u j)) (by
        rw [map_inv₀, norm_inv, ← hu_pow j hj, Real.rpow_sub hp_pos, div_eq_inv_mul])
    rwa [inv_smul_smul₀ (hs0 j (mem_range.2 hj))] at h_unsmul
  have h_chain : GaugeLe 1 ((p : ℝ) ^ ∑ j ∈ range D.m, (r j - u j))
      (D.restrictedChain ϑ Ψ φ) :=
    GaugeLe.restrictToY D hN (hΨ.gaugeLe_chain hQ (t := 1) (by simp) (d := 1) h_raises hφ.2)
  have h_smul : GaugeLe 1
      (‖ιₚ (∏ j ∈ range D.m, s_lift j)‖ * (p : ℝ) ^ ∑ j ∈ range D.m, (r j - u j))
      ((∏ j ∈ range D.m, s_lift j) • D.restrictedChain ϑ Ψ φ) := fun g ↦ by
    rw [Submodule.coe_smul, Pi.smul_apply, weylGauge_smul]
    exact mul_le_mul_of_nonneg_left (h_chain g) (norm_nonneg _)
  have h_bd : ‖ιₚ (∏ j ∈ range D.m, s_lift j)‖ * (p : ℝ) ^ ∑ j ∈ range D.m, (r j - u j) =
      (p : ℝ) ^ ∑ j ∈ range D.m, r j := by
    rw [map_prod, norm_prod,
      Finset.prod_congr rfl (fun j hj ↦ (hu_pow j (mem_range.1 hj)).symm),
      ← Real.rpow_sum_of_pos hp_pos, ← Real.rpow_add hp_pos, Finset.sum_sub_distrib,
      add_sub_cancel]
  rw [h_bd] at h_smul
  exact h_smul

private lemma n_m_le {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P) :
    (D.n D.m : ℝ) ≤ 21 * (D.m : ℝ) ^ 11 := by
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have hx_le : D.x ≤ (D.m : ℝ) ^ 2 := by
    have hm1 : Real.exp (D.logX / 2) ≤ (D.m : ℝ) := D.m_mem.1
    have hsq : Real.exp (D.logX / 2) ^ 2 = D.x := by
      rw [← Real.exp_nat_mul, Data.x]
      congr 1
      ring
    rw [← hsq]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) hm1 2
  have hr_le : (D.r : ℝ) ≤ 3 * (D.m : ℝ) ^ 10 := by
    have hr2 : (D.r : ℝ) ≤ 3 * Real.exp (5 * D.logX) := D.r_mem.2
    have hexp : Real.exp (5 * D.logX) = D.x ^ 5 := by
      rw [Data.x, ← Real.exp_nat_mul]
      congr 1
    rw [hexp] at hr2
    calc
      (D.r : ℝ) ≤ 3 * D.x ^ 5 := hr2
      _ ≤ 3 * ((D.m : ℝ) ^ 2) ^ 5 := by gcongr
      _ = 3 * (D.m : ℝ) ^ 10 := by ring
  have hm_ge1 : (1 : ℝ) ≤ (D.m : ℝ) := by
    exact_mod_cast (show 1 ≤ D.m by grind [D.ten_thousand_le_m])
  have hr_ge1 : (1 : ℝ) ≤ (D.r : ℝ) := by
    have hkr : 1 ≤ D.r := (show 1 ≤ D.k by grind [D.ten_thousand_le_m]).trans D.k_le_r
    exact_mod_cast hkr
  have hk_le : (D.k : ℝ) ≤ (D.r : ℝ) := by exact_mod_cast D.k_le_r
  have hn_eq : (D.n D.m : ℝ) = (D.k : ℝ) + (D.m : ℝ) * (5 * (D.r : ℝ) + 1) := by
    simp [Data.n, Data.t]
  rw [hn_eq]
  nlinarith [mul_le_mul_of_nonneg_left hr_le hm_pos.le]

/-- **Total derivative weight of the `m`-lift chain (`ramification-budget.md` §1, eq. (2)):**
for every totally real `kBase` and admissible datum `D : Data P`, the total box count
`W = ∑ j < D.m, boxes D.columnCount (D.n (j + 1))` satisfies
`W ≤ 2 * D.m * D.f * D.n D.m * D.a` and `W ≤ 42 * D.f * D.a * D.m ^ 12`. -/
theorem _root_.ERH.totalChainBoxes_le {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P) :
    (∑ j ∈ range D.m, (boxes D.columnCount (D.n (j + 1)) : ℝ)) ≤
      2 * (D.m : ℝ) * D.f * (D.n D.m : ℝ) * D.a ∧
    (∑ j ∈ range D.m, (boxes D.columnCount (D.n (j + 1)) : ℝ)) ≤
      42 * D.f * D.a * (D.m : ℝ) ^ 12 := by
  have ha_pos : (0 : ℝ) < D.a := HasLogBound.pos D
  have hf_pos : (0 : ℝ) < D.f := HasLogBound.pos D
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have hnm_ge1 : (1 : ℝ) ≤ (D.n D.m : ℝ) := by
    have hk : 1 ≤ D.k := by grind [D.ten_thousand_le_m]
    exact_mod_cast hk.trans (D.k_le_n D.m)
  have hbox_j (j : ℕ) (hj : j < D.m) :
      (boxes D.columnCount (D.n (j + 1)) : ℝ) ≤ 2 * D.f * (D.n D.m : ℝ) * D.a := by
    rw [D.boxes_eq_aPlaces_add_low (j := j)]
    have haPlaces_le : (#D.aPlaces : ℝ) ≤ D.f := by
      have hcard : #D.aPlaces ≤ Fintype.card D.Φ := card_le_univ _
      exact_mod_cast hcard
    have hfirst : (#D.aPlaces : ℝ) * D.a ≤ D.f * (D.n D.m : ℝ) * D.a :=
      calc
        (#D.aPlaces : ℝ) * D.a ≤ D.f * D.a := mul_le_mul_of_nonneg_right haPlaces_le ha_pos.le
        _ = D.f * 1 * D.a := by ring
        _ ≤ D.f * (D.n D.m : ℝ) * D.a := by gcongr
    have hlow_each (σ : D.Φ) : (D.lowBoxes j σ : ℝ) ≤ (D.n D.m : ℝ) * D.a := by
      have h1 : (D.lowBoxes j σ : ℝ) ≤ D.k * (D.weight σ : ℝ) + D.x ^ 60 := D.lowBoxes_le hj σ
      have hw_le_half : (D.weight σ : ℝ) ≤ D.a / 2 := by
        have hx_ge2 : (2 : ℝ) ≤ D.x := D.le_of_hasLogBound
        have hx₁_ge2 : (2 : ℝ) ≤ D.x₁ := D.le_of_hasLogBound
        rw [D.cast_weight]
        split_ifs
        · exact div_le_div_of_nonneg_left ha_pos.le two_pos hx_ge2
        · exact div_le_div_of_nonneg_left ha_pos.le two_pos hx₁_ge2
      have hx60_le_half : D.x ^ 60 ≤ D.a / 2 := D.le_of_hasLogBound
      have hk_le : (D.k : ℝ) ≤ (D.n D.m : ℝ) := by exact_mod_cast D.k_le_n D.m
      have hk_nn : (0 : ℝ) ≤ D.k := Nat.cast_nonneg _
      have hkb : (D.k : ℝ) * (D.weight σ : ℝ) ≤ (D.n D.m : ℝ) * (D.a / 2) :=
        (mul_le_mul_of_nonneg_left hw_le_half hk_nn).trans
          (mul_le_mul_of_nonneg_right hk_le (by positivity))
      have hx60_le : D.x ^ 60 ≤ (D.n D.m : ℝ) * (D.a / 2) :=
        hx60_le_half.trans (le_mul_of_one_le_left (by positivity) hnm_ge1)
      linarith
    have hsum_low : ∑ σ : D.Φ, (D.lowBoxes j σ : ℝ) ≤ D.f * (D.n D.m : ℝ) * D.a := by
      calc
        ∑ σ : D.Φ, (D.lowBoxes j σ : ℝ) ≤ ∑ _σ : D.Φ, (D.n D.m : ℝ) * D.a :=
          sum_le_sum fun σ _ ↦ hlow_each σ
        _ = D.f * ((D.n D.m : ℝ) * D.a) := by
          simp [Finset.sum_const, nsmul_eq_mul, Data.f, Core.numInfPlaces]
        _ = D.f * (D.n D.m : ℝ) * D.a := by ring
    linarith
  have hW_one : (∑ j ∈ range D.m, (boxes D.columnCount (D.n (j + 1)) : ℝ)) ≤
      2 * (D.m : ℝ) * D.f * (D.n D.m : ℝ) * D.a := by
    calc
      ∑ j ∈ range D.m, (boxes D.columnCount (D.n (j + 1)) : ℝ)
        ≤ ∑ _j ∈ range D.m, (2 * D.f * (D.n D.m : ℝ) * D.a) :=
          sum_le_sum fun j hj ↦ hbox_j j (mem_range.mp hj)
      _ = (D.m : ℝ) * (2 * D.f * (D.n D.m : ℝ) * D.a) := by simp [nsmul_eq_mul]
      _ = 2 * (D.m : ℝ) * D.f * (D.n D.m : ℝ) * D.a := by ring
  have hnm_le : (D.n D.m : ℝ) ≤ 21 * (D.m : ℝ) ^ 11 := n_m_le D
  refine ⟨hW_one, hW_one.trans ?_⟩
  calc
    2 * (D.m : ℝ) * D.f * (D.n D.m : ℝ) * D.a
      ≤ 2 * (D.m : ℝ) * D.f * (21 * (D.m : ℝ) ^ 11) * D.a := by gcongr
    _ = 42 * D.f * D.a * (D.m : ℝ) ^ 12 := by ring

/-- **Global split-wild squared-norm error budget (`ramification-budget.md` §1 eqs. (1)–(3) &
`wild-split-theta-theorem.md` eq. (4)):** across any finite split support `S : Finset ℕ` of primes
with primitive Herbrand separation constants `C p ≥ 0` and deepened cyclotomic tower ramification
scales `er p ≥ c_p * D.m ^ 22` (`0 < c_p`), the total squared-norm extra valuation cost
`2 * W * ∑ p ∈ S, (C p / (2 * er p)) * log p` is at most
`(42 * ∑ p ∈ S, C p * log p / c_p) * D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ)` (`O_S(f a m⁻¹⁰)`). -/
theorem _root_.ERH.splitWild_chainCost_le {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    (S : Finset ℕ) (C c_p er : ℕ → ℝ)
    (hS_ge1 : ∀ p ∈ S, 1 ≤ p)
    (hC_nn : ∀ p ∈ S, 0 ≤ C p)
    (hc_pos : ∀ p ∈ S, 0 < c_p p)
    (her : ∀ p ∈ S, c_p p * (D.m : ℝ) ^ 22 ≤ er p) :
    let W : ℝ := ∑ j ∈ range D.m, (boxes D.columnCount (D.n (j + 1)) : ℝ)
    2 * W * ∑ p ∈ S, (C p / (2 * er p)) * Real.log p ≤
      (42 * ∑ p ∈ S, C p * Real.log p / c_p p) * D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ) := by
  intro W
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have hW_nn : 0 ≤ W :=
    show 0 ≤ ∑ j ∈ range D.m, (boxes D.columnCount (D.n (j + 1)) : ℝ) from
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hW_le : W ≤ 42 * D.f * D.a * (D.m : ℝ) ^ 12 := (ERH.totalChainBoxes_le D).2
  have hsum_eq :
      2 * W * ∑ p ∈ S, (C p / (2 * er p)) * Real.log p =
        W * ∑ p ∈ S, C p * Real.log p / er p := by
    rw [Finset.mul_sum S _ (2 * W), Finset.mul_sum S _ W]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hsum_le :
      ∑ p ∈ S, C p * Real.log p / er p ≤
        (∑ p ∈ S, C p * Real.log p / c_p p) / (D.m : ℝ) ^ 22 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hS_ge1 p hp)
    have hnum_nn : 0 ≤ C p * Real.log p := mul_nonneg (hC_nn p hp) hlog_nn
    have hden_pos : 0 < c_p p * (D.m : ℝ) ^ 22 := mul_pos (hc_pos p hp) (by positivity)
    rw [div_div]
    exact div_le_div_of_nonneg_left hnum_nn hden_pos (her p hp)
  have hsum_nn : 0 ≤ ∑ p ∈ S, C p * Real.log p / c_p p :=
    Finset.sum_nonneg fun p hp ↦
      div_nonneg (mul_nonneg (hC_nn p hp) (Real.log_nonneg (by exact_mod_cast hS_ge1 p hp)))
        (hc_pos p hp).le
  rw [hsum_eq]
  calc
    W * ∑ p ∈ S, C p * Real.log p / er p
      ≤ W * ((∑ p ∈ S, C p * Real.log p / c_p p) / (D.m : ℝ) ^ 22) :=
        mul_le_mul_of_nonneg_left hsum_le hW_nn
    _ ≤ (42 * D.f * D.a * (D.m : ℝ) ^ 12) *
          ((∑ p ∈ S, C p * Real.log p / c_p p) / (D.m : ℝ) ^ 22) :=
        mul_le_mul_of_nonneg_right hW_le (div_nonneg hsum_nn (by positivity))
    _ = (42 * ∑ p ∈ S, C p * Real.log p / c_p p) * D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ) := by
        rw [zpow_neg, show ((10 : ℤ) : ℤ) = (10 : ℕ) from rfl, zpow_natCast]
        field_simp [hm_pos.ne']

/-- **Legendre-error contribution of the `m`-lift split-wild gauge bound:** for every totally real
`kBase`, admissible datum `D : Data P`, and prime `p`, the total exact Legendre digit-sum loss
`diagramDigitSumLoss p D.columnCount (D.n (j + 1))` across all `D.m` lifts weighted by `log p` is
bounded unconditionally by `(1 + log p) * D.f * D.a * D.m⁻¹⁰`. -/
theorem _root_.ERH.splitWild_legendreError_mul_log_le {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    {p : ℕ} (hp : p.Prime) :
    (∑ j ∈ range D.m, diagramDigitSumLoss p D.columnCount (D.n (j + 1))) * Real.log p ≤
      (1 + Real.log p) * D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hlogp_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  refine (mul_le_mul_of_nonneg_right
    (Finset.sum_le_sum fun j _ ↦ by
      simpa [Data.f, Core.numInfPlaces] using diagramDigitSumLoss_le (p := p) D.columnCount (D.n (j + 1)))
    hlogp_nn).trans ?_
  have hf_pos : (0 : ℝ) < D.f := HasLogBound.pos D
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have hW_le : (∑ j ∈ range D.m, (boxes D.columnCount (D.n (j + 1)) : ℝ)) ≤
      42 * D.f * D.a * (D.m : ℝ) ^ 12 := (ERH.totalChainBoxes_le D).2
  have hbox_exp : 42 * D.f * D.a * (D.m : ℝ) ^ 12 + 1 ≤ D.b ^ 2 := D.le_of_hasLogBound
  have hlog_box_max : Real.log (42 * D.f * D.a * (D.m : ℝ) ^ 12 + 1) ≤ 2 * D.logB := by
    have hpos : 0 < 42 * D.f * D.a * (D.m : ℝ) ^ 12 + 1 := by
      have ha_pos : (0 : ℝ) < D.a := HasLogBound.pos D
      positivity
    calc
      Real.log (42 * D.f * D.a * (D.m : ℝ) ^ 12 + 1) ≤ Real.log (D.b ^ 2) :=
        Real.log_le_log hpos hbox_exp
      _ = 2 * D.logB := by
        rw [Real.log_pow, Data.b, Real.log_exp]
        ring
  have hterm (j : ℕ) (hj : j ∈ range D.m) :
      (D.f : ℝ) * (D.n (j + 1) : ℝ) ^ 3 *
          ((p.log (boxes D.columnCount (D.n (j + 1))) : ℝ) + 1) * Real.log p ≤
        (D.f : ℝ) * (21 * (D.m : ℝ) ^ 11) ^ 3 * (2 * D.logB + Real.log p) := by
    have hn_le : (D.n (j + 1) : ℝ) ≤ 21 * (D.m : ℝ) ^ 11 :=
      (Nat.cast_le.2 (D.n_mono (Nat.succ_le_of_lt (mem_range.mp hj)))).trans (n_m_le D)
    set B : ℕ := boxes D.columnCount (D.n (j + 1))
    have hB_le : (B : ℝ) ≤ 42 * D.f * D.a * (D.m : ℝ) ^ 12 :=
      (single_le_sum (f := fun i ↦ (boxes D.columnCount (D.n (i + 1)) : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) hj).trans hW_le
    have hplog : ((p.log B : ℝ) + 1) * Real.log p ≤ Real.log ((B : ℝ) + 1) + Real.log p := by
      by_cases hB0 : B = 0
      · simp [hB0]
      · have hpow : ((p : ℝ) ^ p.log B) ≤ (B : ℝ) + 1 := by
          exact_mod_cast (Nat.pow_log_le_self p hB0).trans (Nat.le_succ B)
        have hlp : (p.log B : ℝ) * Real.log p ≤ Real.log ((B : ℝ) + 1) := by
          rw [← Real.log_pow]
          exact Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) hpow
        linarith
    have hlogB_le : Real.log ((B : ℝ) + 1) ≤ 2 * D.logB :=
      (Real.log_le_log (by positivity) (by linarith)).trans hlog_box_max
    have hfac : ((p.log B : ℝ) + 1) * Real.log p ≤ 2 * D.logB + Real.log p := by linarith
    calc
      (D.f : ℝ) * (D.n (j + 1) : ℝ) ^ 3 * ((p.log B : ℝ) + 1) * Real.log p
        = (D.f : ℝ) * (D.n (j + 1) : ℝ) ^ 3 * (((p.log B : ℝ) + 1) * Real.log p) := by ring
      _ ≤ (D.f : ℝ) * (21 * (D.m : ℝ) ^ 11) ^ 3 * (2 * D.logB + Real.log p) := by
          gcongr
  have hsum_le :
      (∑ j ∈ range D.m, (D.f : ℝ) * (D.n (j + 1) : ℝ) ^ 3 *
          ((p.log (boxes D.columnCount (D.n (j + 1))) : ℝ) + 1)) * Real.log p ≤
        (D.m : ℝ) * ((D.f : ℝ) * (21 * (D.m : ℝ) ^ 11) ^ 3 * (2 * D.logB + Real.log p)) := by
    rw [Finset.sum_mul]
    calc
      ∑ j ∈ range D.m, (D.f : ℝ) * (D.n (j + 1) : ℝ) ^ 3 *
          ((p.log (boxes D.columnCount (D.n (j + 1))) : ℝ) + 1) * Real.log p
        ≤ ∑ _j ∈ range D.m, ((D.f : ℝ) * (21 * (D.m : ℝ) ^ 11) ^ 3 * (2 * D.logB + Real.log p)) :=
          sum_le_sum hterm
      _ = (D.m : ℝ) * ((D.f : ℝ) * (21 * (D.m : ℝ) ^ 11) ^ 3 * (2 * D.logB + Real.log p)) := by
          simp [nsmul_eq_mul]
  have hm44_logB : (21 : ℝ) ^ 3 * (D.m : ℝ) ^ 44 * (2 * D.logB) ≤ D.a := D.le_of_hasLogBound
  have hm44_le : (21 : ℝ) ^ 3 * (D.m : ℝ) ^ 44 ≤ D.a := by
    have h1_le : (1 : ℝ) ≤ 2 * D.logB := D.le_of_hasLogBound
    have hnn : (0 : ℝ) ≤ (21 : ℝ) ^ 3 * (D.m : ℝ) ^ 44 := by positivity
    nlinarith
  have hcomb : (21 : ℝ) ^ 3 * (D.m : ℝ) ^ 44 * (2 * D.logB + Real.log p) ≤
      (1 + Real.log p) * D.a := by
    have h2 : (21 : ℝ) ^ 3 * (D.m : ℝ) ^ 44 * Real.log p ≤ D.a * Real.log p :=
      mul_le_mul_of_nonneg_right hm44_le hlogp_nn
    linarith
  refine hsum_le.trans ?_
  calc
    (D.m : ℝ) * ((D.f : ℝ) * (21 * (D.m : ℝ) ^ 11) ^ 3 * (2 * D.logB + Real.log p))
      = D.f * ((21 : ℝ) ^ 3 * (D.m : ℝ) ^ 44 * (2 * D.logB + Real.log p)) *
          (D.m : ℝ) ^ (-10 : ℤ) := by
          rw [zpow_neg, show ((10 : ℤ) : ℤ) = (10 : ℕ) from rfl, zpow_natCast]
          field_simp [hm_pos.ne']
    _ ≤ D.f * ((1 + Real.log p) * D.a) * (D.m : ℝ) ^ (-10 : ℤ) := by
          have hm10_nn : 0 ≤ (D.m : ℝ) ^ (-10 : ℤ) := by positivity
          gcongr
    _ = (1 + Real.log p) * D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ) := by ring

/-- Abstract unit-group sparsity condition matching `New.Parameters.IsSparse` verbatim on
`(ℤ / Q ℤ)ˣ` (`ramification-budget.md` §3). -/
def _root_.ERH.IsSparseUnits (Q L h : ℕ) (B : Finset (ZMod Q)ˣ) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ L → ∀ i j : ℕ, 0 < i → i < j → j < h →
    let hm : ordCompl[ℓ] Q ∣ Q := Nat.ordCompl_dvd Q ℓ
    ¬∃ σ ∈ B, ∃ τ ∈ B, ∃ ρ ∈ B, ∃ ε ε' : ℤˣ,
      (ZMod.unitsMap hm (τ / σ)).val = (ε : ℤ) * ℓ ^ i ∧
      (ZMod.unitsMap hm (ρ / σ)).val = (ε' : ℤ) * ℓ ^ j

/-- Exact equivalence between `New.Parameters.IsSparse` on infinite places `T ⊆ P.Φ s` and
`ERH.IsSparseUnits` on its cyclotomic coordinate image `T.image (P.placeCoord s) ⊆ (ℤ / q₁ ℤ)ˣ`. -/
lemma _root_.New.Parameters.isSparse_iff_isSparseUnits {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] (P : Parameters kBase)
    (s L : ℕ) (T : Finset (P.Φ s)) :
    P.IsSparse s L T ↔
      ERH.IsSparseUnits (P.q₁ s) L (l₀ s) (T.image (P.placeCoord s)) := by
  classical
  constructor
  · intro h ℓ hℓ hℓL i j hi hij hjh hm
    rintro ⟨u, hu, v, hv, w, hw, ε, ε', h1, h2⟩
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
    exact h ℓ hℓ hℓL i j hi hij hjh ⟨σ, hσ, τ, hτ, ρ, hρ, ε, ε', h1, h2⟩
  · intro h ℓ hℓ hℓL i j hi hij hjh hm
    rintro ⟨σ, hσ, τ, hτ, ρ, hρ, ε, ε', h1, h2⟩
    exact h ℓ hℓ hℓL i j hi hij hjh
      ⟨_, Finset.mem_image_of_mem _ hσ, _, Finset.mem_image_of_mem _ hτ,
        _, Finset.mem_image_of_mem _ hρ, ε, ε', h1, h2⟩

private lemma ordCompl_dvd_ordCompl_of_dvd {Q Q' ℓ : ℕ} (hQ' : Q' ≠ 0) (hQQ' : Q ∣ Q') :
    ordCompl[ℓ] Q ∣ ordCompl[ℓ] Q' := by
  have hQ : Q ≠ 0 := ne_zero_of_dvd_ne_zero hQ' hQQ'
  have h1 : ordCompl[ℓ] Q ≠ 0 := Nat.ordCompl_pos ℓ hQ |>.ne'
  have h2 : ordCompl[ℓ] Q' ≠ 0 := Nat.ordCompl_pos ℓ hQ' |>.ne'
  rw [← Nat.factorization_le_iff_dvd h1 h2]
  intro q
  by_cases hq : q = ℓ
  · subst hq
    simp [Nat.factorization_ordCompl]
  · rw [Nat.factorization_ordCompl, Nat.factorization_ordCompl, Finsupp.erase_ne hq,
      Finsupp.erase_ne hq]
    exact (Nat.factorization_le_iff_dvd hQ hQ').2 hQQ' q

private lemma isSparseUnits_pullback {Q Q' L h : ℕ} [NeZero Q] [NeZero Q'] (hQQ' : Q ∣ Q')
    {B : Finset (ZMod Q)ˣ} (hB : ERH.IsSparseUnits Q L h B) :
    let B' : Finset (ZMod Q')ˣ := Finset.univ.filter fun u ↦ ZMod.unitsMap hQQ' u ∈ B
    ERH.IsSparseUnits Q' L h B' ∧ #B' * Nat.totient Q = #B * Nat.totient Q' := by
  classical
  intro B'
  refine ⟨?_, ?_⟩
  · intro ℓ hℓ hℓL i j hi hij hjh hm
    rintro ⟨σ, hσ, τ, hτ, ρ, hρ, ε, ε', h1, h2⟩
    have hσB : ZMod.unitsMap hQQ' σ ∈ B := (Finset.mem_filter.mp hσ).2
    have hτB : ZMod.unitsMap hQQ' τ ∈ B := (Finset.mem_filter.mp hτ).2
    have hρB : ZMod.unitsMap hQQ' ρ ∈ B := (Finset.mem_filter.mp hρ).2
    have hord : ordCompl[ℓ] Q ∣ ordCompl[ℓ] Q' :=
      ordCompl_dvd_ordCompl_of_dvd (NeZero.ne Q') hQQ'
    have hcast (u : (ZMod Q')ˣ) :
        ZMod.castHom hord (ZMod (ordCompl[ℓ] Q))
          (ZMod.unitsMap (Nat.ordCompl_dvd Q' ℓ) u).val =
        (ZMod.unitsMap (Nat.ordCompl_dvd Q ℓ) (ZMod.unitsMap hQQ' u)).val := by
      have heq :
          (ZMod.castHom hord (ZMod (ordCompl[ℓ] Q))).comp
            (ZMod.castHom (Nat.ordCompl_dvd Q' ℓ) (ZMod (ordCompl[ℓ] Q'))) =
          (ZMod.castHom (Nat.ordCompl_dvd Q ℓ) (ZMod (ordCompl[ℓ] Q))).comp
            (ZMod.castHom hQQ' (ZMod Q)) :=
        Subsingleton.elim _ _
      exact RingHom.congr_fun heq u.val
    have h1' : (ZMod.unitsMap (Nat.ordCompl_dvd Q ℓ)
        (ZMod.unitsMap hQQ' τ / ZMod.unitsMap hQQ' σ)).val = (ε : ℤ) * ℓ ^ i := by
      have hc := congrArg (ZMod.castHom hord (ZMod (ordCompl[ℓ] Q))) h1
      rw [hcast, map_div, map_mul, map_intCast, map_pow, map_natCast] at hc
      exact hc
    have h2' : (ZMod.unitsMap (Nat.ordCompl_dvd Q ℓ)
        (ZMod.unitsMap hQQ' ρ / ZMod.unitsMap hQQ' σ)).val = (ε' : ℤ) * ℓ ^ j := by
      have hc := congrArg (ZMod.castHom hord (ZMod (ordCompl[ℓ] Q))) h2
      rw [hcast, map_div, map_mul, map_intCast, map_pow, map_natCast] at hc
      exact hc
    exact hB ℓ hℓ hℓL i j hi hij hjh ⟨_, hσB, _, hτB, _, hρB, ε, ε', h1', h2'⟩
  · let φ : (ZMod Q')ˣ →* (ZMod Q)ˣ := ZMod.unitsMap hQQ'
    have hsurj : Function.Surjective φ := ZMod.unitsMap_surjective hQQ'
    have hfibre (v : (ZMod Q)ˣ) :
        #(Finset.univ.filter fun u : (ZMod Q')ˣ ↦ φ u = v) = Nat.card φ.ker := by
      obtain ⟨u₀, rfl⟩ := hsurj v
      have hbij : #(Finset.univ.filter fun u : (ZMod Q')ˣ ↦ φ u = φ u₀) =
          Fintype.card φ.ker := by
        refine Finset.card_bij (fun u hu ↦ (⟨u * u₀⁻¹, ?_⟩ : φ.ker)) ?_ ?_ ?_
        · simp [MonoidHom.mem_ker, (Finset.mem_filter.mp hu).2]
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab
          have h' : a * u₀⁻¹ = b * u₀⁻¹ := congrArg Subtype.val hab
          exact mul_right_cancel h'
        · intro k _
          refine ⟨k.1 * u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [MonoidHom.mem_ker.mp k.2]
          · exact Subtype.ext (by simp [mul_assoc])
      rw [hbij, Nat.card_eq_fintype_card]
    have hB'_card : #B' = #B * Nat.card φ.ker := by
      have hpart : #B' = ∑ v ∈ B, #(Finset.univ.filter fun u : (ZMod Q')ˣ ↦ φ u = v) := by
        rw [Finset.card_eq_sum_card_fiberwise (s := B') (f := φ) (t := B)
          (fun u hu ↦ (Finset.mem_filter.mp hu).2)]
        refine Finset.sum_congr rfl fun v hv ↦ congrArg Finset.card ?_
        ext u
        simp only [B', φ, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro h
        exact h.symm ▸ hv
      simp_rw [hpart, hfibre, Finset.sum_const, smul_eq_mul]
    have htot_card : Nat.totient Q' = Nat.totient Q * Nat.card φ.ker := by
      rw [← ZMod.card_units_eq_totient, ← ZMod.card_units_eq_totient]
      have hpart : Fintype.card (ZMod Q')ˣ =
          ∑ v : (ZMod Q)ˣ, #(Finset.univ.filter fun u : (ZMod Q')ˣ ↦ φ u = v) := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
      simp_rw [hpart, hfibre, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hB'_card, htot_card]
    ring

/-- **Deepened cyclotomic conductor (`ramification-budget.md` §2 & `global-conductor-assembly.md`
§2 eq. (2)):** `lcm(Q, ∏ p ∈ S, p ^ (Nat.log p (2 * D.m ^ 22) + 1))`. -/
def _root_.ERH.splitWildDeepenedConductor {kBase : Type} [Field kBase] [NumberField kBase]
    [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    (Q : ℕ) (S : Finset ℕ) : ℕ :=
  Nat.lcm Q (∏ p ∈ S, p ^ (Nat.log p (2 * D.m ^ 22) + 1))

/-- **Deepened cyclotomic conductor preserving sparsity, exact density, and global R1 error budget
(`ramification-budget.md` §§1–3, eqs. (1)–(4)).**

Given any positive conductor `Q`, any finite split support `S` of primes dividing `Q`, any sparse
unit set `B ⊆ (ℤ / Q ℤ)ˣ`, primitive Herbrand separation constants `C p ≥ 0`, and tower
ramification lower factors `c_p p > 0` (`er_of Q' p ≥ c_p p * φ(p^{v_p(Q')})`), proves for the
explicit deepened conductor `Q' = ERH.splitWildDeepenedConductor D Q S`:
1. `Q ∣ Q'`, identical prime support (`q ∣ Q' → q ∣ Q`), and polynomial growth
   `Q' ≤ Q * (∏ p ∈ S, (2 * p)) * (D.m ^ 22) ^ #S` (eq. (4));
2. full pullback `B' ⊆ (ℤ / Q' ℤ)ˣ` preserving `ERH.IsSparseUnits` AND exact normalized density
   `#B' * φ(Q) = #B * φ(Q')` (§3); and
3. total split-wild squared-norm error budget
   `2 * W * ∑ p ∈ S, (C p / (2 * er_of Q' p)) * log p ≤ (42 * ∑ p ∈ S, C p * log p / c_p p) * D.f * D.a * D.m⁻¹⁰`
   (eqs. (1)–(3)). -/
theorem _root_.ERH.splitWild_deepened_conductor_and_budget {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    {Q L h : ℕ} (hQ : 0 < Q)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ∣ Q)
    (B : Finset (ZMod Q)ˣ) (hB : ERH.IsSparseUnits Q L h B)
    (C c_p : ℕ → ℝ) (er_of : ℕ → ℕ → ℕ)
    (hC_nn : ∀ p ∈ S, 0 ≤ C p) (hc_pos : ∀ p ∈ S, 0 < c_p p)
    (her_of : ∀ Q' : ℕ, Q ∣ Q' → ∀ p ∈ S,
      c_p p * (Nat.totient (p ^ (Q'.factorization p)) : ℝ) ≤ (er_of Q' p : ℝ)) :
    let Q' := ERH.splitWildDeepenedConductor D Q S
    ∃ (hQQ' : Q ∣ Q'),
      0 < Q' ∧
      (∀ q : ℕ, q.Prime → q ∣ Q' → q ∣ Q) ∧
      Q' ≤ Q * (∏ p ∈ S, (2 * p)) * (D.m ^ 22) ^ #S ∧
      (∃ B' : Finset (ZMod Q')ˣ,
        (∀ u : (ZMod Q')ˣ, u ∈ B' ↔ ZMod.unitsMap hQQ' u ∈ B) ∧
        ERH.IsSparseUnits Q' L h B' ∧ #B' * Nat.totient Q = #B * Nat.totient Q') ∧
      (2 * (∑ j ∈ range D.m, (boxes D.columnCount (D.n (j + 1)) : ℝ)) *
          ∑ p ∈ S, (C p / (2 * (er_of Q' p : ℝ))) * Real.log p ≤
        (42 * ∑ p ∈ S, C p * Real.log p / c_p p) * D.f * D.a * (D.m : ℝ) ^ (-10 : ℤ)) := by
  classical
  let T : ℕ := D.m ^ 22
  have hT_pos : 1 ≤ T := Nat.one_le_pow 22 D.m (by grind [D.ten_thousand_le_m])
  let k (p : ℕ) : ℕ := Nat.log p (2 * T) + 1
  let P_prod : ℕ := ∏ p ∈ S, p ^ k p
  let Q' : ℕ := ERH.splitWildDeepenedConductor D Q S
  have hQ'_eq : Q' = Nat.lcm Q P_prod := rfl
  have hQQ' : Q ∣ Q' := Nat.dvd_lcm_left Q P_prod
  have hPQ' : P_prod ∣ Q' := Nat.dvd_lcm_right Q P_prod
  have hprod_pos : 0 < P_prod :=
    Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).1.pos _
  have hQ'_pos : 0 < Q' := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hQ.ne' hprod_pos.ne')
  have hQ'_dvd_mul : Q' ∣ Q * P_prod := Nat.lcm_dvd (dvd_mul_right Q P_prod) (dvd_mul_left P_prod Q)
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero Q' := ⟨hQ'_pos.ne'⟩
  have hprime_supp : ∀ q : ℕ, q.Prime → q ∣ Q' → q ∣ Q := by
    intro q hq hqQ'
    rcases hq.dvd_mul.mp (hqQ'.trans hQ'_dvd_mul) with hqQ | hqP
    · exact hqQ
    · obtain ⟨p, hpS, hqp⟩ := Prime.exists_mem_finset_dvd hq.prime hqP
      have hq_eq : q = p := ((Nat.prime_dvd_prime_iff_eq hq (hS p hpS).1).mp
        (hq.dvd_of_dvd_pow hqp))
      exact hq_eq ▸ (hS p hpS).2
  have hQ'_le : Q' ≤ Q * (∏ p ∈ S, (2 * p)) * T ^ #S := by
    have hprod_le : P_prod ≤ ∏ p ∈ S, (2 * p * T) := by
      refine Finset.prod_le_prod fun p hpS ↦ ?_
      have hlog : p ^ Nat.log p (2 * T) ≤ 2 * T :=
        Nat.pow_log_le_self p (by omega)
      calc
        p ^ k p = p * p ^ Nat.log p (2 * T) := by simp [k, pow_succ']
        _ ≤ p * (2 * T) := Nat.mul_le_mul_left p hlog
        _ = 2 * p * T := by ring
    calc
      Q' ≤ Q * P_prod := Nat.le_of_dvd (Nat.mul_pos hQ hprod_pos) hQ'_dvd_mul
      _ ≤ Q * ∏ p ∈ S, (2 * p * T) := Nat.mul_le_mul_left Q hprod_le
      _ = Q * ((∏ p ∈ S, (2 * p)) * T ^ #S) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = Q * (∏ p ∈ S, (2 * p)) * T ^ #S := by ring
  have htot_ge (p : ℕ) (hpS : p ∈ S) : T ≤ Nat.totient (p ^ (Q'.factorization p)) := by
    have hp : p.Prime := (hS p hpS).1
    have hpk_dvd : p ^ k p ∣ Q' :=
      (Finset.dvd_prod_of_mem (fun r ↦ r ^ k r) hpS).trans hPQ'
    have hk_le : k p ≤ Q'.factorization p :=
      (hp.pow_dvd_iff_le_factorization hQ'_pos.ne').mp hpk_dvd
    have hT_le_kp : T ≤ Nat.totient (p ^ k p) := by
      have hlt : 2 * T < p ^ (Nat.log p (2 * T) + 1) := Nat.lt_pow_succ_log_self hp.one_lt (2 * T)
      have h2p : p ≤ 2 * (p - 1) := by have := hp.two_le; omega
      have htot : Nat.totient (p ^ k p) = p ^ Nat.log p (2 * T) * (p - 1) := by
        simpa [k] using Nat.totient_prime_pow hp (Nat.succ_pos _)
      have h2tot : 2 * T ≤ 2 * Nat.totient (p ^ k p) := by
        calc
          2 * T ≤ p ^ (Nat.log p (2 * T) + 1) := hlt.le
          _ = p ^ Nat.log p (2 * T) * p := by rw [pow_succ]
          _ ≤ p ^ Nat.log p (2 * T) * (2 * (p - 1)) := Nat.mul_le_mul_left _ h2p
          _ = 2 * Nat.totient (p ^ k p) := by rw [htot]; ring
      omega
    have htot_mono : Nat.totient (p ^ k p) ≤ Nat.totient (p ^ (Q'.factorization p)) := by
      have hk_pos : 0 < k p := Nat.succ_pos _
      rw [Nat.totient_prime_pow hp hk_pos, Nat.totient_prime_pow hp (lt_of_lt_of_le hk_pos hk_le)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (Nat.sub_le_sub_right hk_le 1))
    exact hT_le_kp.trans htot_mono
  have hpull := isSparseUnits_pullback hQQ' hB
  refine ⟨hQQ', hQ'_pos, hprime_supp, hQ'_le,
    ⟨Finset.univ.filter fun u ↦ ZMod.unitsMap hQQ' u ∈ B,
      fun u ↦ by simp, hpull.1, hpull.2⟩, ?_⟩
  refine ERH.splitWild_chainCost_le D S C c_p (fun p ↦ (er_of Q' p : ℝ))
    (fun p hp ↦ (hS p hp).1.one_le) hC_nn hc_pos fun p hp ↦ ?_
  calc
    c_p p * (D.m : ℝ) ^ 22 = c_p p * (T : ℝ) := by simp [T]
    _ ≤ c_p p * (Nat.totient (p ^ (Q'.factorization p)) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast htot_ge p hp) (hc_pos p hp).le
    _ ≤ (er_of Q' p : ℝ) := her_of Q' hQQ' p hp

/-- **Conductor compatibility inside the existing level modulus (`global-conductor-assembly.md`
§2, eq. (3)):**
for every totally real `kBase`, admissible datum `D : Data P`, and finite split-wild support `S`
of primes dividing `D.q₁ = P.q₁ D.towerExp` (including every `p ∣ discrRad kBase`), the deepened
conductor `Q' = ERH.splitWildDeepenedConductor D D.q₁ S` satisfies
`D.q₁ ∣ Q' ∧ Q' ∣ P.q₂ D.towerExp` unconditionally (zero asymptotic threshold, zero change to the
physical congruence modulus `q₂(s)²`). -/
theorem _root_.ERH.splitWildDeepenedConductor_dvd_q₂ {kBase : Type} [Field kBase]
    [NumberField kBase] [NumberField.IsTotallyReal kBase] {P : Parameters kBase} (D : Data P)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ∣ D.q₁) :
    D.q₁ ∣ ERH.splitWildDeepenedConductor D D.q₁ S ∧
      ERH.splitWildDeepenedConductor D D.q₁ S ∣ P.q₂ D.towerExp := by
  refine ⟨Nat.dvd_lcm_left _ _, Nat.lcm_dvd
    ((dvd_mul_right D.q₁ P.d).trans P.q₁_mul_d_dvd_q₂) ?_⟩
  obtain ⟨e, hm_eq, hs_eq⟩ := D.exists_m_eq_two_pow
  have h2T : 2 * D.m ^ 22 = 2 ^ (D.towerExp + 1) := by
    rw [hm_eq, ← pow_mul, hs_eq, pow_succ']
  have h18480_dvd : 18480 ∣ P.q₀ :=
    ((dvd_mul_right 18480 (discrRad kBase)).trans (dvd_mul_right _ (abelianConductor kBase))).trans
      P.dvd_q₀
  have h_each (p : ℕ) (hp : p.Prime) (hp_q₁ : p ∣ D.q₁) :
      p ^ (Nat.log p (2 * D.m ^ 22) + 1) ∣ P.q₂ D.towerExp := by
    have hp_q₀ : p ∣ P.q₀ := by
      rcases hp.dvd_mul.mp hp_q₁ with hq₀ | ht
      · exact hq₀
      · rcases hp.dvd_mul.mp ht with h3 | h2
        · have h3eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h3)
          exact h3eq ▸ (show 3 ∣ 18480 by decide).trans h18480_dvd
        · have h2eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
          exact h2eq ▸ (show 2 ∣ 18480 by decide).trans h18480_dvd
    have hlog_le : Nat.log p (2 * D.m ^ 22) + 1 ≤ D.towerExp + 6 := by
      have hlt : Nat.log p (2 ^ (D.towerExp + 1)) < D.towerExp + 2 := by
        rw [Nat.log_lt_iff_lt_pow hp.one_lt (pow_ne_zero _ two_ne_zero)]
        calc
          2 ^ (D.towerExp + 1) < 2 ^ (D.towerExp + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
          _ ≤ p ^ (D.towerExp + 2) := Nat.pow_le_pow_left hp.two_le _
      rw [h2T]
      omega
    exact (pow_dvd_pow p hlog_le).trans
      (pow_dvd_pow_of_dvd (hp_q₀.trans (dvd_mul_right P.q₀ P.d)) (D.towerExp + 6))
  have hprod_dvd : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∣ D.q₁) →
      (∏ p ∈ T, p ^ (Nat.log p (2 * D.m ^ 22) + 1)) ∣ P.q₂ D.towerExp := fun T hT ↦ by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps]
      have hp : p.Prime := (hT p (Finset.mem_insert_self p s)).1
      have hs : ∀ q ∈ s, q.Prime ∧ q ∣ D.q₁ := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime (p ^ (Nat.log p (2 * D.m ^ 22) + 1))
          (∏ q ∈ s, q ^ (Nat.log q (2 * D.m ^ 22) + 1)) := by
        refine Nat.Coprime.prod_right fun q hq ↦ ?_
        have hne : p ≠ q := fun h ↦ hps (h ▸ hq)
        exact ((Nat.coprime_primes hp (hs q hq).1).2 hne).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd (h_each p hp (hT p (Finset.mem_insert_self p s)).2) (ih hs)
  exact hprod_dvd S hS

end SplitWildChain

end
