import Lib.CM.Colmez.HodgeDualPeriods
import Lib.CM.Colmez.FaltingsHeight

/-!
# Yuan–Zhang, Lemma 2.1, for period data: the scalars of a Hodge dual pair multiply to one

A period datum of a group scheme `A` over `Spec 𝓞 K` at an embedding `σ` (`IsPeriodDatum`)
consists of a uniformising family `e` with kernel a lattice `Λ`, a period matrix `P` and the
scalar `κ` with `κ ^ g = π ^ g / covol Λ`. Here the family and the lattice are named
(`IsPeriodDatumOn`), and:

* `IsPeriodDatumOn.kappa_pow_eq`: `κ ^ g = π ^ g / ZLattice.covolume Λ`;
* `kappa_mul_kappa_eq_one`: if `(A, z)` and `(A', z')` have period data at `σ` whose lattices are
  dual for the Hodge pairing `(w, z) ↦ (∑ Im (w i * conj (z i))) / π`
  (`ERH.Colmez.hodgePeriodPairing`, erh-1) — the complex torus of `A'` is the dual of the complex
  torus of `A` — then `κ * κ' = 1`.

This is the archimedean content of Lemma 2.1 of Yuan–Zhang in the form used for heights: for a
dual pair the product of the two Faltings metrics on `ω(A) ⊗ ω(A')` is the metric of the Hodge
pairing, with no scalar. The covolume identity is erh-1's `ERH.Colmez.hodge_dual_covolume`.
See `erh/designs/t4-p1-dual-model-and-hodge-pairing-erh-14.md`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat NumberField MeasureTheory

variable {K : Type} [Field K] [NumberField K] (A : Over (Spec (of (𝓞 K)))) [AddObj A]
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : A.left.Opens} (z : ι → Γ(A.left, V))

/-- **A period datum with its uniformising family and its lattice named.** -/
def IsPeriodDatumOn (σ : K →+* ℂ) (e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A))
    (Λ : Submodule ℤ (ι → ℂ)) (P : Matrix ι ι ℂ) (κ : ℝ) : Prop :=
  ∃ D : Set (ι → ℂ),
    (∀ w, e w = 0 ↔ w ∈ Λ) ∧ Function.Surjective e ∧
    (∀ w, HolomorphicAt (fun v ↦ (e v).left) w) ∧
    IsAddFundamentalDomain Λ.toAddSubgroup D volume ∧
    κ ^ Fintype.card ι = Real.pi ^ Fintype.card ι / (volume D).toReal ∧
    (∀ (w : ι → ℂ) (i : ι),
      fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 (P.mulVec w) = w i) ∧
    DiscreteTopology Λ ∧
    ∀ {W : Type} [FinComplexSpace W] (γ : W →+ (Over.mk (complexBase σ) ⟶ A)),
      HolomorphicAt (fun v ↦ (γ v).left) 0 → ∃ F : W →L[ℂ] (ι → ℂ), ∀ v, e (F v) = γ v

omit [NumberField K] [DecidableEq ι] in
/-- A period datum is a period datum on some family and lattice. -/
theorem isPeriodDatum_iff_exists_on {σ : K →+* ℂ} {P : Matrix ι ι ℂ} {κ : ℝ} :
    IsPeriodDatum A z σ P κ ↔ ∃ e Λ, IsPeriodDatumOn A z σ e Λ P κ := by
  constructor
  · rintro ⟨e, Λ, D, h⟩
    exact ⟨e, Λ, D, h⟩
  · rintro ⟨e, Λ, D, h⟩
    exact ⟨e, Λ, D, h⟩

variable {A z}

omit [NumberField K] [DecidableEq ι] in
/-- The scalar of a period datum in terms of the covolume of its lattice. -/
theorem IsPeriodDatumOn.kappa_pow_eq {σ : K →+* ℂ}
    {e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)} {Λ : Submodule ℤ (ι → ℂ)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] {P : Matrix ι ι ℂ} {κ : ℝ}
    (h : IsPeriodDatumOn A z σ e Λ P κ) :
    κ ^ Fintype.card ι = Real.pi ^ Fintype.card ι / ZLattice.covolume Λ := by
  obtain ⟨D, -, -, -, h_fund, h_κ, -⟩ := h
  rw [h_κ, ZLattice.covolume_eq_measure_fundamentalDomain Λ volume h_fund]
  rfl

/-- The dual of a lattice for a nondegenerate bilinear form is a lattice. -/
lemma isZLattice_dualSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology (B.dualSubmodule L)] : IsZLattice ℝ (B.dualSubmodule L) := by
  classical
  let b := Module.finBasisOfFinrankEq ℤ L (ZLattice.rank ℝ L)
  let e := b.ofZLatticeBasis ℝ
  have hd : B.dualSubmodule L = Submodule.span ℤ (Set.range (B.dualBasis hB e)) := by
    conv_lhs => rw [← b.ofZLatticeBasis_span ℝ]
    exact LinearMap.BilinForm.dualSubmodule_span_of_basis B hB e
  refine ⟨?_⟩
  rw [hd, Submodule.span_span_of_tower, (B.dualBasis hB e).span_eq]

omit [NumberField K] [DecidableEq ι] in
/-- **Lemma 2.1 for period data: `κ · κ' = 1` for a Hodge dual pair.** -/
theorem kappa_mul_kappa_eq_one [Nonempty ι] {A' : Over (Spec (of (𝓞 K)))} [AddObj A']
    {V' : A'.left.Opens} {z' : ι → Γ(A'.left, V')} {σ : K →+* ℂ}
    {e : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A)}
    {e' : (ι → ℂ) →+ (Over.mk (complexBase σ) ⟶ A')}
    {Λ : Submodule ℤ (ι → ℂ)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {P P' : Matrix ι ι ℂ} {κ κ' : ℝ} (hκ : 0 < κ) (hκ' : 0 < κ')
    (h : IsPeriodDatumOn A z σ e Λ P κ)
    (h' : IsPeriodDatumOn A' z' σ e' ((ERH.Colmez.hodgePeriodPairing ι).dualSubmodule Λ) P' κ') :
    κ * κ' = 1 := by
  have : DiscreteTopology ((ERH.Colmez.hodgePeriodPairing ι).dualSubmodule Λ) := by
    obtain ⟨D', -, -, -, -, -, -, hdisc, -⟩ := h'
    exact hdisc
  have : IsZLattice ℝ ((ERH.Colmez.hodgePeriodPairing ι).dualSubmodule Λ) :=
    isZLattice_dualSubmodule _ (ERH.Colmez.hodgePeriodPairing_nondegenerate ι) Λ
  have h1 := h.kappa_pow_eq
  have h2 := h'.kappa_pow_eq
  have h3 : ZLattice.covolume Λ *
      ZLattice.covolume ((ERH.Colmez.hodgePeriodPairing ι).dualSubmodule Λ) =
      Real.pi ^ (2 * Fintype.card ι) := by
    rw [mul_comm]
    exact ERH.Colmez.hodge_dual_covolume ι Λ
  have h4 : (κ * κ') ^ Fintype.card ι = 1 := by
    rw [mul_pow, h1, h2, div_mul_div_comm, ← pow_add, ← two_mul, h3]
    exact div_self (pow_ne_zero _ Real.pi_ne_zero)
  exact (pow_eq_one_iff_of_nonneg (mul_pos hκ hκ').le Fintype.card_ne_zero).1 h4

end New.Arakelov
