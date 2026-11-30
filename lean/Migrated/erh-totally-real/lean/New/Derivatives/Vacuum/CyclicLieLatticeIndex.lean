import Lib.General.NumberTheory.HermitianLattices
import New.Derivatives.Vacuum.MarkedCotangentHeight
import New.Derivatives.Vacuum.YuanZhangDiscriminant
import New.Derivatives.Vacuum.YuanZhangMarkedBridge

/-!
# Exact Cyclic CM Lie-Lattice Index Formula (`h_idx = stageDiscrCorrection P s`)

This file proves the exact cyclic CM Lie-lattice index identity (`erh-31` Check Record 74 /
Compatibility Certificate Part 5, `C/END-22` `h_idx` in `YuanZhangMarkedBridge.lean`) unconditionally
for **every** totally real number field `k`, **every** `P : Parameters k`, **every** stage `s : ℕ`,
and **every** number field `L ⊆ ℂ` containing `Φ τ (P.E s)` for all `τ : P.Φ s`:

1. **Local Vandermonde–Gorenstein duality (§1):** over `O_M := 𝓞 L ⧸ 𝔓^M`, the Newton basis
   `p_j(X) = ∏_{k < j} (X - x_k)` converts the Vandermonde image `V_M` into a lower-triangular matrix
   whose quotient has cardinality `(Nm 𝔓)^{∑_{k < j} v_𝔓(x_j - x_k)}`, while Lagrange interpolation's
   leading-coefficient identity identifies each `i`-eigenline `{ c | Pi.single i c ∈ V_M }` with
   `𝔓^{∑_{j ≠ i} v_𝔓(x_i - x_j)}` — proving `[O_M^m : E_M] = [O_M^m : V_M]^2` and hence
   `[V_M : E_M] = [O_M^m : V_M]` pointwise at every prime `𝔓`.
2. **Global prime-by-prime factorization (§2):** via CRT over `𝔓 ∣ p` and local monogenic generators
   `α_q` of `𝓞 (P.E s)` (`YuanZhangDiscriminant.exists_local_monogenic_gen`), proves the exact
   natural-number equality `[R_Φ : E_Φ] = [A_Φ : R_Φ]` and expresses its `p`-part via the product
   over `emb : L →ₐ[ℚ] ℂ` and `embFiber (P.E s) p q`.
3. **Relative `E/F` discriminant split & Galois sign-flip average (§3–§4):** evaluates the coset
   average over `P.BottomCMType` (`HeckeThetaFold.exists_signFlipAut_map_bottomCMType`) and proves
   the exact natural-number identity
   `[R_Φ : E_Φ]^4 * ((|discr k| * P.d)^[P.E s : P.F])^[L:ℚ] = |discr (P.E s)|^[L:ℚ]`.
4. **Consumer theorem for `YuanZhangMarkedBridge` (§5):** discharges BOTH `h_int` AND `h_idx`
   (`2 * log [lieLattice A_s z : 𝓞_L^{Φ × Unit}] / [L : ℚ] = stageDiscrCorrection P s`) from
   cyclicity of `lieLattice A_s z` + integral-eigenline normalization of `Pi.single i 1`.
-/

noncomputable section

open NumberField Finset Polynomial
open scoped Classical Matrix

namespace ERH.CyclicLieLattice

/-! ## §1. Core Definitions and Local Vandermonde–Gorenstein Duality -/

section LatticeDefs

variable {S E L : Type*} [Fintype S] [DecidableEq S]
  [Field E] [NumberField E] [Field L] [NumberField L]

/-- The cyclic `𝓞 E`-order lattice `R_Φ = span_{𝓞 L} { (Φ_L τ x)_τ | x ∈ 𝓞 E }` inside `S → L`. -/
def cyclicLieLattice (Φ_L : S → (E →+* L)) : Submodule (𝓞 L) (S → L) :=
  Submodule.span (𝓞 L) (Set.range fun x : 𝓞 E ↦ fun τ : S ↦ Φ_L τ (x : E))

/-- The direct sum of the integral eigenlines inside an `𝓞 L`-submodule `M ≤ (S → L)`:
`v ∈ eigenlineSubmodule M ↔ ∀ τ, Pi.single τ (v τ) ∈ M`. -/
def eigenlineSubmodule (M : Submodule (𝓞 L) (S → L)) : Submodule (𝓞 L) (S → L) where
  carrier := { v : S → L | ∀ τ : S, Pi.single τ (v τ) ∈ M }
  zero_mem' := fun τ ↦ by simp
  add_mem' := fun {u v} hu hv τ ↦ by
    simpa only [Pi.add_apply, Pi.single_add] using M.add_mem (hu τ) (hv τ)
  smul_mem' := fun c {v} hv τ ↦ by
    simpa only [Pi.smul_apply, Pi.single_smul] using M.smul_mem c (hv τ)

omit [NumberField L] in
/-- Every vector in `eigenlineSubmodule M` lies in `M`. -/
lemma eigenlineSubmodule_le (M : Submodule (𝓞 L) (S → L)) : eigenlineSubmodule M ≤ M := by
  intro v hv
  have hsum : v = ∑ τ : S, Pi.single τ (v τ) := by
    ext τ
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  exact M.sum_mem fun τ _ ↦ hv τ

/-- The standard integral coordinate lattice `span_{𝓞 L} { Pi.single τ 1 | τ : S }` inside `S → L`. -/
def stdEigenLattice (S : Type*) [Fintype S] [DecidableEq S]
    (L : Type*) [Field L] [NumberField L] : Submodule (𝓞 L) (S → L) :=
  Submodule.span (𝓞 L) (Set.range fun τ : S ↦ (Pi.single τ (1 : L) : S → L))

/-- Membership in `stdEigenLattice S L` is coordinatewise integrality. -/
lemma mem_stdEigenLattice_iff (v : S → L) :
    v ∈ stdEigenLattice S L ↔ ∀ τ : S, v τ ∈ Set.range (algebraMap (𝓞 L) L) := by
  constructor
  · intro hv
    refine Submodule.span_induction (p := fun w _ ↦ ∀ τ, w τ ∈ Set.range (algebraMap (𝓞 L) L))
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨σ, rfl⟩ τ
      by_cases h : τ = σ
      · subst h; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Pi.single_eq_of_ne h]⟩
    · intro τ; exact ⟨0, by simp⟩
    · intro x y _ _ hx hy τ
      obtain ⟨a, ha⟩ := hx τ
      obtain ⟨b, hb⟩ := hy τ
      exact ⟨a + b, by simp [ha, hb]⟩
    · intro c x _ hx τ
      obtain ⟨a, ha⟩ := hx τ
      exact ⟨c * a, by simp [Algebra.smul_def, ha]⟩
  · intro hv
    choose c hc using hv
    have hsum : v = ∑ τ : S, c τ • (Pi.single τ (1 : L) : S → L) := by
      ext τ
      simp [Finset.sum_apply, Pi.single_apply, Algebra.smul_def, hc]
    rw [hsum]
    exact Submodule.sum_mem _ fun τ _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨τ, rfl⟩)

omit [NumberField E] in
/-- `cyclicLieLattice Φ_L ≤ stdEigenLattice S L`. -/
lemma cyclicLieLattice_le_stdEigenLattice (Φ_L : S → (E →+* L)) :
    cyclicLieLattice Φ_L ≤ stdEigenLattice S L := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, mem_stdEigenLattice_iff]
  intro τ
  have hint : IsIntegral ℤ (Φ_L τ (x : E)) :=
    x.isIntegral_coe.map (Φ_L τ).toIntAlgHom
  exact ⟨⟨Φ_L τ (x : E), hint⟩, rfl⟩

/-- Diagonal coordinate scaling equivalence on `S → L` by `v₀ : S → Lˣ`. -/
def diagonalScale (v₀ : S → Lˣ) : (S → L) ≃ₗ[𝓞 L] (S → L) where
  toFun := fun w τ ↦ (v₀ τ : L) * w τ
  invFun := fun w τ ↦ ((v₀ τ)⁻¹ : L) * w τ
  map_add' := fun u v ↦ funext fun τ ↦ by simp [mul_add]
  map_smul' := fun c v ↦ funext fun τ ↦ by simp [Algebra.smul_def]; ring
  left_inv := fun w ↦ funext fun τ ↦ by simp
  right_inv := fun w ↦ funext fun τ ↦ by simp

omit [Fintype S] [NumberField L] in
/-- Diagonal scaling preserves `eigenlineSubmodule`. -/
lemma eigenlineSubmodule_map_diagonalScale (v₀ : S → Lˣ) (M : Submodule (𝓞 L) (S → L)) :
    eigenlineSubmodule (M.map (diagonalScale v₀).toLinearMap) =
      (eigenlineSubmodule M).map (diagonalScale v₀).toLinearMap := by
  ext w
  constructor
  · intro hw
    refine ⟨(diagonalScale v₀).symm w, fun τ ↦ ?_, (diagonalScale v₀).apply_symm_apply w⟩
    obtain ⟨u, hu, hwu⟩ := hw τ
    have hu_eq : u = Pi.single τ ((diagonalScale v₀).symm w τ) := by
      ext σ
      have h1 := congrFun hwu σ
      dsimp only [diagonalScale, LinearEquiv.coe_coe, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, LinearEquiv.symm_mk] at h1 ⊢
      by_cases hστ : σ = τ
      · subst hστ
        simp only [Pi.single_eq_same] at h1 ⊢
        calc u σ = ((v₀ σ)⁻¹ : L) * ((v₀ σ : L) * u σ) := by simp
          _ = ((v₀ σ)⁻¹ : L) * w σ := by rw [h1]
      · simp only [Pi.single_eq_of_ne hστ] at h1 ⊢
        exact (mul_eq_zero.1 h1).resolve_left (v₀ σ).ne_zero
    rwa [← hu_eq]
  · rintro ⟨u, hu, rfl⟩ τ
    refine ⟨Pi.single τ (u τ), hu τ, ?_⟩
    ext σ
    by_cases hστ : σ = τ
    · subst hστ; simp [diagonalScale]
    · simp [diagonalScale, Pi.single_eq_of_ne hστ]

omit [Fintype S] [DecidableEq S] [NumberField L] in
/-- Diagonal scaling preserves `relIndex` between submodules. -/
lemma relIndex_map_diagonalScale (v₀ : S → Lˣ) (M₁ M₂ : Submodule (𝓞 L) (S → L)) :
    (M₁.map (diagonalScale v₀).toLinearMap).toAddSubgroup.relIndex
      (M₂.map (diagonalScale v₀).toLinearMap).toAddSubgroup =
      M₁.toAddSubgroup.relIndex M₂.toAddSubgroup := by
  let f : (S → L) →+ (S → L) := (diagonalScale v₀).toLinearMap.toAddMonoidHom
  have hmap (M : Submodule (𝓞 L) (S → L)) :
      (M.map (diagonalScale v₀).toLinearMap).toAddSubgroup = M.toAddSubgroup.map f := rfl
  rw [hmap M₁, hmap M₂]
  exact AddSubgroup.relIndex_map_map_of_injective M₁.toAddSubgroup M₂.toAddSubgroup
    (diagonalScale v₀).injective

end LatticeDefs

section LocalAlgebra

variable {L : Type*} [Field L] [NumberField L]

/-- The `𝔓`-adic valuation of a nonzero element `a : 𝓞 L`, defined as the ideal multiplicity of
`𝔓.asIdeal` in `Ideal.span {a}`. -/
def placeVal (𝔓 : New.FinPlace L) (a : 𝓞 L) : ℕ :=
  multiplicity 𝔓.asIdeal (Ideal.span {a})

lemma finiteMultiplicity_span_singleton (𝔓 : New.FinPlace L) {a : 𝓞 L} (ha : a ≠ 0) :
    FiniteMultiplicity 𝔓.asIdeal (Ideal.span {a}) := by
  have hI_ne : Ideal.span {a} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hP_irr : Irreducible 𝔓.asIdeal := (Ideal.prime_of_isPrime 𝔓.ne_bot 𝔓.isPrime).irreducible
  exact finiteMultiplicity_iff_emultiplicity_ne_top.2 (by
    rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hP_irr hI_ne]
    exact WithTop.coe_ne_top)

lemma pow_dvd_span_singleton_iff (𝔓 : New.FinPlace L) {a : 𝓞 L} (ha : a ≠ 0) (k : ℕ) :
    𝔓.asIdeal ^ k ∣ Ideal.span {a} ↔ k ≤ placeVal 𝔓 a :=
  (finiteMultiplicity_span_singleton 𝔓 ha).pow_dvd_iff_le_multiplicity

lemma mem_pow_iff_le_placeVal (𝔓 : New.FinPlace L) {a : 𝓞 L} (ha : a ≠ 0) (k : ℕ) :
    a ∈ 𝔓.asIdeal ^ k ↔ k ≤ placeVal 𝔓 a := by
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
  exact pow_dvd_span_singleton_iff 𝔓 ha k

lemma placeVal_mul (𝔓 : New.FinPlace L) {a b : 𝓞 L} (ha : a ≠ 0) (hb : b ≠ 0) :
    placeVal 𝔓 (a * b) = placeVal 𝔓 a + placeVal 𝔓 b := by
  have hP : Prime 𝔓.asIdeal := Ideal.prime_of_isPrime 𝔓.ne_bot 𝔓.isPrime
  have hfa := finiteMultiplicity_span_singleton 𝔓 ha
  have hfb := finiteMultiplicity_span_singleton 𝔓 hb
  have hfab := finiteMultiplicity_span_singleton 𝔓 (mul_ne_zero ha hb)
  have h1 : emultiplicity 𝔓.asIdeal (Ideal.span {a * b}) =
      emultiplicity 𝔓.asIdeal (Ideal.span {a}) + emultiplicity 𝔓.asIdeal (Ideal.span {b}) := by
    rw [← Ideal.span_singleton_mul_span_singleton, emultiplicity_mul hP]
  have h2 : ((placeVal 𝔓 (a * b) : ℕ) : ℕ∞) = ((placeVal 𝔓 a + placeVal 𝔓 b : ℕ) : ℕ∞) := by
    unfold placeVal
    rw [Nat.cast_add, ← hfa.emultiplicity_eq_multiplicity, ← hfb.emultiplicity_eq_multiplicity,
      ← hfab.emultiplicity_eq_multiplicity, h1]
  exact Nat.cast_injective h2

lemma placeVal_prod {ι : Type*} (𝔓 : New.FinPlace L) (s : Finset ι) (f : ι → 𝓞 L)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    placeVal 𝔓 (∏ i ∈ s, f i) = ∑ i ∈ s, placeVal 𝔓 (f i) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    have h1 : ¬𝔓.asIdeal ^ 1 ∣ Ideal.span {(1 : 𝓞 L)} := by
      rw [pow_one, Ideal.span_singleton_one, Ideal.dvd_iff_le, top_le_iff]
      exact 𝔓.isPrime.ne_top
    have hle := (pow_dvd_span_singleton_iff 𝔓 one_ne_zero 1).not.1 h1
    omega
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      placeVal_mul 𝔓 (hf i (Finset.mem_insert_self i s))
        (Finset.prod_ne_zero_iff.2 fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

omit [NumberField L] in
lemma placeVal_sub_comm (𝔓 : New.FinPlace L) (a b : 𝓞 L) :
    placeVal 𝔓 (a - b) = placeVal 𝔓 (b - a) := by
  unfold placeVal
  have h : Ideal.span {a - b} = Ideal.span {b - a} := by
    rw [← neg_sub a b, Ideal.span_singleton_neg]
  rw [h]

/-- Exact ideal supremum of `(a)` and `𝔓^M` in `𝓞 L`. -/
lemma span_sup_pow_eq (𝔓 : New.FinPlace L) {a : 𝓞 L} (ha : a ≠ 0) (M : ℕ) :
    Ideal.span {a} ⊔ 𝔓.asIdeal ^ M = 𝔓.asIdeal ^ min (placeVal 𝔓 a) M := by
  set v := placeVal 𝔓 a
  have hle : Ideal.span {a} ⊔ 𝔓.asIdeal ^ M ≤ 𝔓.asIdeal ^ min v M := by
    refine sup_le ?_ (Ideal.pow_le_pow_right (min_le_right v M))
    rw [Ideal.span_singleton_le_iff_mem, mem_pow_iff_le_placeVal 𝔓 ha]
    exact min_le_left v M
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.2 ((pow_dvd_span_singleton_iff 𝔓 ha v).2 le_rfl |> Ideal.dvd_iff_le.1)
  have hP_max : 𝔓.asIdeal.IsMaximal := 𝔓.isPrime.isMaximal 𝔓.ne_bot
  have hK_not : ¬𝔓.asIdeal ∣ K := by
    intro ⟨J, hJ⟩
    have hsucc : 𝔓.asIdeal ^ (v + 1) ∣ Ideal.span {a} := by
      rw [hK, hJ, ← mul_assoc, ← pow_succ]
      exact dvd_mul_right _ _
    have hle' := (pow_dvd_span_singleton_iff 𝔓 ha (v + 1)).1 hsucc
    omega
  have hK_cop : IsCoprime K 𝔓.asIdeal := by
    refine Ideal.isCoprime_iff_sup_eq.2 ?_
    by_contra hne
    have hK_le : K ≤ 𝔓.asIdeal := by
      have h_eq := hP_max.eq_of_le hne le_sup_right
      exact le_sup_left.trans h_eq.symm.le
    exact hK_not (Ideal.dvd_iff_le.2 hK_le)
  rcases le_total v M with hvM | hMv
  · rw [min_eq_left hvM]
    have hM_split : 𝔓.asIdeal ^ M = 𝔓.asIdeal ^ v * 𝔓.asIdeal ^ (M - v) := by
      rw [← pow_add, Nat.add_sub_of_le hvM]
    rw [hK, hM_split, ← Ideal.mul_sup, Ideal.isCoprime_iff_sup_eq.1 hK_cop.pow_right, Ideal.mul_top]
  · rw [min_eq_right hMv]
    exact le_antisymm (by rwa [min_eq_right hMv] at hle) le_sup_right

/-- Cardinality of `𝓞 L ⧸ 𝔓^M` equals `(Ideal.absNorm 𝔓.asIdeal) ^ M`. -/
lemma card_quotient_pow (𝔓 : New.FinPlace L) (M : ℕ) :
    Nat.card (𝓞 L ⧸ 𝔓.asIdeal ^ M) = (Ideal.absNorm 𝔓.asIdeal) ^ M := by
  rw [← map_pow, Ideal.absNorm_apply]
  rfl

/-- Cardinality of the kernel of multiplication by `mk a` on `𝓞 L ⧸ 𝔓^M` for `a ≠ 0` with
`placeVal 𝔓 a ≤ M`. -/
lemma card_ker_mulLeft_quotient_pow (𝔓 : New.FinPlace L) {a : 𝓞 L} (ha : a ≠ 0) {M : ℕ}
    (hvM : placeVal 𝔓 a ≤ M) :
    Nat.card (LinearMap.ker (LinearMap.mulLeft (𝓞 L ⧸ 𝔓.asIdeal ^ M)
      (Ideal.Quotient.mk (𝔓.asIdeal ^ M) a))) =
      (Ideal.absNorm 𝔓.asIdeal) ^ (placeVal 𝔓 a) := by
  set π := Ideal.Quotient.mk (𝔓.asIdeal ^ M)
  set v := placeVal 𝔓 a
  have hP_ne : 𝔓.asIdeal ^ M ≠ ⊥ := pow_ne_zero M 𝔓.ne_bot
  have : Finite (𝓞 L ⧸ 𝔓.asIdeal ^ M) := Ideal.finiteQuotientOfFreeOfNeBot (𝔓.asIdeal ^ M) hP_ne
  have hP_fin : Finite (𝓞 L ⧸ 𝔓.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓.asIdeal 𝔓.ne_bot
  let f : (𝓞 L ⧸ 𝔓.asIdeal ^ M) →ₗ[𝓞 L ⧸ 𝔓.asIdeal ^ M] (𝓞 L ⧸ 𝔓.asIdeal ^ M) :=
    LinearMap.mulLeft _ (π a)
  have hcard_mul : Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) =
      Nat.card (𝓞 L ⧸ 𝔓.asIdeal ^ M) := by
    have h1 : Nat.card ((𝓞 L ⧸ 𝔓.asIdeal ^ M) ⧸ (LinearMap.ker f).toAddSubgroup) =
        Nat.card (LinearMap.range f) :=
      Nat.card_congr (LinearMap.quotKerEquivRange f).toEquiv
    have h2 : Nat.card (LinearMap.ker f).toAddSubgroup *
        (LinearMap.ker f).toAddSubgroup.index = Nat.card (𝓞 L ⧸ 𝔓.asIdeal ^ M) :=
      AddSubgroup.card_mul_index (LinearMap.ker f).toAddSubgroup
    rw [AddSubgroup.index_eq_card, h1] at h2
    exact h2
  have hrange_eq : Nat.card (LinearMap.range f) = (Ideal.absNorm 𝔓.asIdeal) ^ (M - v) := by
    let I : Ideal (𝓞 L) := 𝔓.asIdeal ^ M
    let J : Ideal (𝓞 L) := 𝔓.asIdeal ^ v
    have hsup : Ideal.span {a} ⊔ I = J := by
      simpa [I, J, v, min_eq_left hvM] using span_sup_pow_eq 𝔓 ha M
    have h_range_map : (LinearMap.range f).toAddSubgroup =
        J.toAddSubgroup.map (Ideal.Quotient.mk I).toAddMonoidHom := by
      ext y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_range, AddSubgroup.mem_map]
      constructor
      · rintro ⟨z, hz⟩
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective z
        refine ⟨a * u, ?_, by simpa [f, π] using hz⟩
        rw [← hsup]
        exact Ideal.mem_sup_left (Ideal.mem_span_singleton.2 ⟨u, rfl⟩)
      · rintro ⟨w, hw, hwx⟩
        rw [← hsup, Submodule.mem_sup] at hw
        obtain ⟨u, hu, t, ht, rfl⟩ := hw
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hu
        refine ⟨π c, ?_⟩
        change π a * π c = Ideal.Quotient.mk I x
        have hwx' : π (a * c + t) = Ideal.Quotient.mk I x := hwx
        have h1 : π (a * c + t) = π a * π c := by
          rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 ht, add_zero]
        rw [← h1]
        exact hwx'
    have hcard_J : Nat.card (J.toAddSubgroup.map (Ideal.Quotient.mk I).toAddMonoidHom) *
        Nat.card (𝓞 L ⧸ J) = Nat.card (𝓞 L ⧸ I) := by
      have hIJ : I ≤ J := Ideal.pow_le_pow_right hvM
      let q : (𝓞 L ⧸ I) →+* (𝓞 L ⧸ J) := Ideal.Quotient.factor hIJ
      have hq_surj : Function.Surjective q := Ideal.Quotient.factor_surjective hIJ
      have hq_ker : q.toAddMonoidHom.ker = J.toAddSubgroup.map (Ideal.Quotient.mk I).toAddMonoidHom := by
        ext y
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_map]
        constructor
        · intro hx
          have hxJ : x ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 hx
          exact ⟨x, hxJ, rfl⟩
        · rintro ⟨w, hw, hwx⟩
          have hsub : w - x ∈ I := Ideal.Quotient.eq.1 hwx
          have hxJ : x ∈ J := by
            have := J.sub_mem hw (hIJ hsub)
            simpa using this
          exact Ideal.Quotient.eq_zero_iff_mem.2 hxJ
      have h1 : Nat.card ((𝓞 L ⧸ I) ⧸ q.toAddMonoidHom.ker) = Nat.card (𝓞 L ⧸ J) :=
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q.toAddMonoidHom hq_surj).toEquiv
      have h2 : Nat.card q.toAddMonoidHom.ker * q.toAddMonoidHom.ker.index = Nat.card (𝓞 L ⧸ I) :=
        AddSubgroup.card_mul_index q.toAddMonoidHom.ker
      rw [AddSubgroup.index_eq_card, h1, hq_ker] at h2
      exact h2
    have hcard_eq : Nat.card (LinearMap.range f) =
        Nat.card (J.toAddSubgroup.map (Ideal.Quotient.mk I).toAddMonoidHom) := by
      change Nat.card (LinearMap.range f).toAddSubgroup = _
      rw [h_range_map]
    rw [hcard_eq]
    have hpos : 0 < (Ideal.absNorm 𝔓.asIdeal) ^ v :=
      pow_pos (Nat.pos_of_ne_zero ((Ideal.absNorm_ne_zero_iff 𝔓.asIdeal).2 hP_fin)) v
    have h_eq : Nat.card (J.toAddSubgroup.map (Ideal.Quotient.mk I).toAddMonoidHom) *
        (Ideal.absNorm 𝔓.asIdeal) ^ v = (Ideal.absNorm 𝔓.asIdeal) ^ M := by
      simpa [I, J, card_quotient_pow] using hcard_J
    have h_rhs : (Ideal.absNorm 𝔓.asIdeal) ^ M =
        (Ideal.absNorm 𝔓.asIdeal) ^ (M - v) * (Ideal.absNorm 𝔓.asIdeal) ^ v := by
      rw [← pow_add, Nat.sub_add_cancel hvM]
    exact Nat.eq_of_mul_eq_mul_right hpos (h_eq.trans h_rhs)
  have hpos2 : 0 < (Ideal.absNorm 𝔓.asIdeal) ^ (M - v) :=
    pow_pos (Nat.pos_of_ne_zero ((Ideal.absNorm_ne_zero_iff 𝔓.asIdeal).2 hP_fin)) (M - v)
  rw [hrange_eq, card_quotient_pow] at hcard_mul
  have h_rhs : (Ideal.absNorm 𝔓.asIdeal) ^ M =
      (Ideal.absNorm 𝔓.asIdeal) ^ v * (Ideal.absNorm 𝔓.asIdeal) ^ (M - v) := by
    rw [← pow_add, Nat.add_sub_of_le hvM]
  exact Nat.eq_of_mul_eq_mul_right hpos2 (hcard_mul.trans h_rhs)

/-- **Exact kernel & quotient cardinality for any lower-triangular matrix over `𝓞 L` modulo `𝔓^M`**
when `∑ j, placeVal 𝔓 (T j j) ≤ M`. -/
theorem card_ker_lowerTriangular_mod_pow (𝔓 : New.FinPlace L) {m : ℕ}
    (T : Matrix (Fin m) (Fin m) (𝓞 L))
    (hlow : ∀ i j : Fin m, i < j → T i j = 0)
    (hdiag : ∀ j : Fin m, T j j ≠ 0)
    {M : ℕ} (hM : ∑ j : Fin m, placeVal 𝔓 (T j j) ≤ M) :
    Nat.card (LinearMap.ker (T.map (Ideal.Quotient.mk (𝔓.asIdeal ^ M))).mulVecLin) =
      (Ideal.absNorm 𝔓.asIdeal) ^ (∑ j : Fin m, placeVal 𝔓 (T j j)) := by
  set I : Ideal (𝓞 L) := 𝔓.asIdeal ^ M
  set π : 𝓞 L →+* 𝓞 L ⧸ I := Ideal.Quotient.mk I
  have : Finite (𝓞 L ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I (pow_ne_zero M 𝔓.ne_bot)
  -- Prove by induction on `m` (peeling off `Fin.last n` at each step) the stronger statement that
  -- every kernel vector `w` also satisfies `w i ∈ π(𝔓^(M - ∑_{k ≤ i} v_𝔓(T k k)))`.
  have hmain : ∀ (m : ℕ) (T : Matrix (Fin m) (Fin m) (𝓞 L)),
      (∀ i j : Fin m, i < j → T i j = 0) →
      (∀ j : Fin m, T j j ≠ 0) →
      ∑ j : Fin m, placeVal 𝔓 (T j j) ≤ M →
      Nat.card (LinearMap.ker (T.map π).mulVecLin) =
        (Ideal.absNorm 𝔓.asIdeal) ^ (∑ j : Fin m, placeVal 𝔓 (T j j)) ∧
      ∀ (w : Fin m → 𝓞 L ⧸ I), (T.map π) *ᵥ w = 0 →
        ∀ i : Fin m, ∃ u : 𝓞 L,
          u ∈ 𝔓.asIdeal ^ (M - ∑ k ∈ Finset.univ.filter (· ≤ i), placeVal 𝔓 (T k k)) ∧
          π u = w i := by
    intro m
    induction m with
    | zero =>
      intro T _ _ _
      refine ⟨by simp [Finset.univ_eq_empty], fun _ _ i ↦ Fin.elim0 i⟩
    | succ n ih =>
      intro T hlow hdiag hM
      let T' : Matrix (Fin n) (Fin n) (𝓞 L) := fun i j ↦ T i.castSucc j.castSucc
      have hlow' : ∀ i j : Fin n, i < j → T' i j = 0 := fun i j hij ↦
        hlow i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hij)
      have hdiag' : ∀ j : Fin n, T' j j ≠ 0 := fun j ↦ hdiag j.castSucc
      have hsum_split : ∑ j : Fin (n + 1), placeVal 𝔓 (T j j) =
          (∑ j : Fin n, placeVal 𝔓 (T' j j)) + placeVal 𝔓 (T (Fin.last n) (Fin.last n)) :=
        Fin.sum_univ_castSucc (fun j ↦ placeVal 𝔓 (T j j))
      have hM' : ∑ j : Fin n, placeVal 𝔓 (T' j j) ≤ M := by omega
      obtain ⟨hcard', hdiv'⟩ := ih T' hlow' hdiag' hM'
      set S_prev : ℕ := ∑ j : Fin n, placeVal 𝔓 (T' j j)
      set v_last : ℕ := placeVal 𝔓 (T (Fin.last n) (Fin.last n))
      have hv_last_le : v_last ≤ M - S_prev := by omega
      have h_last_mul (w : Fin (n + 1) → 𝓞 L ⧸ I) :
          ((T.map π) *ᵥ w) (Fin.last n) =
            (∑ j : Fin n, π (T (Fin.last n) j.castSucc) * w j.castSucc) +
              π (T (Fin.last n) (Fin.last n)) * w (Fin.last n) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      have h_init_mul (w : Fin (n + 1) → 𝓞 L ⧸ I) (i : Fin n) :
          ((T.map π) *ᵥ w) i.castSucc = ((T'.map π) *ᵥ (fun j ↦ w j.castSucc)) i := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.map_apply]
        have hzero : T i.castSucc (Fin.last n) = 0 := hlow i.castSucc (Fin.last n) i.castSucc_lt_last
        simp [T', hzero]
      -- Define restriction `proj : ker T → ker T'`
      let proj : LinearMap.ker (T.map π).mulVecLin → LinearMap.ker (T'.map π).mulVecLin :=
        fun w ↦ ⟨fun j ↦ w.1 j.castSucc, by
          ext i
          have hw : ((T.map π) *ᵥ w.1) i.castSucc = 0 := congrFun w.2 i.castSucc
          rw [h_init_mul] at hw
          exact hw⟩
      -- Show every `w' ∈ ker T'` has a lift `w ∈ ker T` (and its last-entry lift lies in `𝔓^(M - S_prev - v_last)`).
      have h_rhs_div (w' : LinearMap.ker (T'.map π).mulVecLin) :
          ∃ b : 𝓞 L, b ∈ 𝔓.asIdeal ^ (M - S_prev) ∧
            π b = -(∑ j : Fin n, π (T (Fin.last n) j.castSucc) * w'.1 j) := by
        choose u hu_mem hu_eq using hdiv' w'.1 w'.2
        refine ⟨-(∑ j : Fin n, T (Fin.last n) j.castSucc * u j), ?_, ?_⟩
        · refine (𝔓.asIdeal ^ (M - S_prev)).neg_mem ?_
          refine (𝔓.asIdeal ^ (M - S_prev)).sum_mem fun j _ ↦ ?_
          have hsub : Finset.univ.filter (· ≤ j) ⊆ (Finset.univ : Finset (Fin n)) :=
            Finset.subset_univ _
          have hle_sum : ∑ k ∈ Finset.univ.filter (· ≤ j), placeVal 𝔓 (T' k k) ≤ S_prev :=
            Finset.sum_le_sum_of_subset hsub
          have hpow_le : 𝔓.asIdeal ^ (M - ∑ k ∈ Finset.univ.filter (· ≤ j), placeVal 𝔓 (T' k k)) ≤
              𝔓.asIdeal ^ (M - S_prev) :=
            Ideal.pow_le_pow_right (Nat.sub_le_sub_left hle_sum M)
          exact (𝔓.asIdeal ^ (M - S_prev)).mul_mem_left _ (hpow_le (hu_mem j))
        · simp [map_neg, map_sum, map_mul, hu_eq]
      have h_solve (b : 𝓞 L) (hb : b ∈ 𝔓.asIdeal ^ (M - S_prev)) :
          ∃ x : 𝓞 L, x ∈ 𝔓.asIdeal ^ (M - S_prev - v_last) ∧
            π (T (Fin.last n) (Fin.last n)) * π x = π b := by
        -- `Ideal.span {T_last} ⊔ 𝔓^M = 𝔓^v_last`; write `b ∈ 𝔓^(M - S_prev) = 𝔓^v_last * 𝔓^(M - S_prev - v_last)`.
        have hsplit : 𝔓.asIdeal ^ (M - S_prev) =
            𝔓.asIdeal ^ v_last * 𝔓.asIdeal ^ (M - S_prev - v_last) := by
          rw [← pow_add, Nat.add_sub_of_le hv_last_le]
        have hsup : Ideal.span {T (Fin.last n) (Fin.last n)} ⊔ 𝔓.asIdeal ^ M = 𝔓.asIdeal ^ v_last := by
          simpa [v_last, min_eq_left (by omega : v_last ≤ M)] using
            span_sup_pow_eq 𝔓 (hdiag (Fin.last n)) M
        rw [hsplit, ← hsup, Ideal.sup_mul, Submodule.mem_sup] at hb
        obtain ⟨u₁, hu₁, u₂, hu₂, hsum_u⟩ := hb
        have hu₂_I : u₂ ∈ I := Ideal.mul_le_left hu₂
        -- `u₁ ∈ Ideal.span {T_last} * 𝔓^(M - S_prev - v_last)` ⇒ `u₁ = T_last * x`
        have hu₁_ex : ∃ x ∈ 𝔓.asIdeal ^ (M - S_prev - v_last),
            u₁ = T (Fin.last n) (Fin.last n) * x := by
          refine Submodule.mul_induction_on hu₁ (fun r hr j hj ↦ ?_) (fun a b ha hb ↦ ?_)
          · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hr
            exact ⟨c * j, (𝔓.asIdeal ^ (M - S_prev - v_last)).mul_mem_left c hj, by ring⟩
          · obtain ⟨x₁, hx₁, rfl⟩ := ha
            obtain ⟨x₂, hx₂, rfl⟩ := hb
            exact ⟨x₁ + x₂, (𝔓.asIdeal ^ (M - S_prev - v_last)).add_mem hx₁ hx₂, by ring⟩
        obtain ⟨x, hx_mem, rfl⟩ := hu₁_ex
        refine ⟨x, hx_mem, ?_⟩
        rw [← hsum_u, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hu₂_I, add_zero]
      -- `proj` as an additive homomorphism, surjective onto `ker T'`
      let projHom : LinearMap.ker (T.map π).mulVecLin →+ LinearMap.ker (T'.map π).mulVecLin :=
        { toFun := proj
          map_zero' := Subtype.ext (funext fun _ ↦ rfl)
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
      have hproj_surj : Function.Surjective projHom := by
        intro w'
        obtain ⟨b, hb_mem, hb_eq⟩ := h_rhs_div w'
        obtain ⟨x, -, hx_eq⟩ := h_solve b hb_mem
        let w : Fin (n + 1) → 𝓞 L ⧸ I := Fin.snoc (α := fun _ ↦ 𝓞 L ⧸ I) w'.1 (π x)
        refine ⟨⟨w, ?_⟩, Subtype.ext (funext fun j ↦ by simp [projHom, proj, w])⟩
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · change ((T.map π) *ᵥ w) (Fin.last n) = 0
          rw [h_last_mul]
          have h1 : (∑ j : Fin n, π (T (Fin.last n) j.castSucc) * w j.castSucc) =
              ∑ j : Fin n, π (T (Fin.last n) j.castSucc) * w'.1 j :=
            Finset.sum_congr rfl fun j _ ↦ by simp [w]
          rw [h1, show w (Fin.last n) = π x by simp [w], hx_eq, hb_eq, add_neg_cancel]
        · change ((T.map π) *ᵥ w) j.castSucc = 0
          rw [h_init_mul]
          have h1 : (fun k : Fin n ↦ w k.castSucc) = w'.1 :=
            funext fun k ↦ by simp [w]
          rw [h1]
          exact congrFun w'.2 j
      -- `ker projHom ≃ ker (mulLeft (π T_last))`
      let kerEquiv : projHom.ker ≃
          LinearMap.ker (LinearMap.mulLeft (𝓞 L ⧸ I) (π (T (Fin.last n) (Fin.last n)))) :=
        { toFun := fun w ↦ ⟨w.1.1 (Fin.last n), by
            have h0 : ∀ j : Fin n, w.1.1 j.castSucc = 0 := fun j ↦ congrFun (congrArg Subtype.val w.2) j
            have hlast : ((T.map π) *ᵥ w.1.1) (Fin.last n) = 0 := congrFun w.1.2 (Fin.last n)
            rw [h_last_mul] at hlast
            simp [h0] at hlast
            exact hlast⟩
          invFun := fun z ↦
            let w : Fin (n + 1) → 𝓞 L ⧸ I := Fin.snoc (α := fun _ ↦ 𝓞 L ⧸ I) (fun _ ↦ 0) z.1
            ⟨⟨w, by
              ext i
              refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · change ((T.map π) *ᵥ w) (Fin.last n) = 0
                rw [h_last_mul]
                simp only [w, Fin.snoc_castSucc, mul_zero, Finset.sum_const_zero, zero_add,
                  Fin.snoc_last]
                exact z.2
              · change ((T.map π) *ᵥ w) j.castSucc = 0
                rw [h_init_mul]
                have h1 : (fun k : Fin n ↦ w k.castSucc) = 0 :=
                  funext fun k ↦ by simp [w]
                rw [h1, Matrix.mulVec_zero]
                rfl⟩, Subtype.ext (funext fun j ↦ by simp [projHom, proj, w])⟩
          left_inv := fun w ↦ by
            have h0 : ∀ j : Fin n, w.1.1 j.castSucc = 0 := fun j ↦ congrFun (congrArg Subtype.val w.2) j
            ext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp
            · simp [h0 j]
          right_inv := fun z ↦ Subtype.ext (by simp) }
      have hcard_ker_last : Nat.card projHom.ker = (Ideal.absNorm 𝔓.asIdeal) ^ v_last := by
        rw [Nat.card_congr kerEquiv]
        exact card_ker_mulLeft_quotient_pow 𝔓 (hdiag (Fin.last n)) (by omega)
      have hcard_total : Nat.card (LinearMap.ker (T.map π).mulVecLin) =
          (Ideal.absNorm 𝔓.asIdeal) ^ (∑ j : Fin (n + 1), placeVal 𝔓 (T j j)) := by
        have h1 : Nat.card (LinearMap.ker (T.map π).mulVecLin ⧸ projHom.ker) =
            Nat.card (LinearMap.ker (T'.map π).mulVecLin) :=
          Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective projHom hproj_surj).toEquiv
        have h2 : Nat.card projHom.ker * projHom.ker.index =
            Nat.card (LinearMap.ker (T.map π).mulVecLin) :=
          AddSubgroup.card_mul_index projHom.ker
        rw [AddSubgroup.index_eq_card, h1, hcard', hcard_ker_last] at h2
        rw [hsum_split, pow_add, ← h2, mul_comm]
      refine ⟨hcard_total, fun w hw i ↦ ?_⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hw' : (T'.map π) *ᵥ (fun j ↦ w j.castSucc) = 0 := by
          ext j
          have h1 := congrFun hw j.castSucc
          rwa [h_init_mul] at h1
        obtain ⟨b, hb_mem, hb_eq⟩ := h_rhs_div ⟨fun j ↦ w j.castSucc, hw'⟩
        obtain ⟨x, hx_mem, hx_eq⟩ := h_solve b hb_mem
        obtain ⟨y, hy_eq⟩ := Ideal.Quotient.mk_surjective (w (Fin.last n) - π x)
        have h_ann : T (Fin.last n) (Fin.last n) * y ∈ I := by
          have hlast := congrFun hw (Fin.last n)
          rw [h_last_mul] at hlast
          have hmul : π (T (Fin.last n) (Fin.last n)) * (w (Fin.last n) - π x) = 0 := by
            rw [mul_sub, hx_eq, hb_eq]
            calc π (T (Fin.last n) (Fin.last n)) * w (Fin.last n) -
                  -(∑ j : Fin n, π (T (Fin.last n) j.castSucc) * w j.castSucc)
                = (∑ j : Fin n, π (T (Fin.last n) j.castSucc) * w j.castSucc) +
                    π (T (Fin.last n) (Fin.last n)) * w (Fin.last n) := by ring
              _ = 0 := hlast
          rw [← hy_eq, ← map_mul] at hmul
          exact Ideal.Quotient.eq_zero_iff_mem.1 hmul
        have hy_mem : y ∈ 𝔓.asIdeal ^ (M - S_prev - v_last) := by
          by_cases hy0 : y = 0
          · subst hy0; exact Submodule.zero_mem _
          · rw [mem_pow_iff_le_placeVal 𝔓 hy0]
            have h1 := (mem_pow_iff_le_placeVal 𝔓 (mul_ne_zero (hdiag (Fin.last n)) hy0) M).1 h_ann
            rw [placeVal_mul 𝔓 (hdiag (Fin.last n)) hy0] at h1
            omega
        have hfilt : Finset.univ.filter (· ≤ Fin.last n) = Finset.univ := by
          ext k; simp [Fin.le_last]
        have hsum_eq : M - ∑ k ∈ Finset.univ.filter (· ≤ Fin.last n), placeVal 𝔓 (T k k) =
            M - S_prev - v_last := by
          rw [hfilt, hsum_split]
          omega
        refine ⟨x + y, ?_, ?_⟩
        · rw [hsum_eq]
          exact (𝔓.asIdeal ^ (M - S_prev - v_last)).add_mem hx_mem hy_mem
        · rw [map_add, hy_eq, add_sub_cancel]
      · have hw' : (T'.map π) *ᵥ (fun k ↦ w k.castSucc) = 0 := by
          ext k
          have h1 := congrFun hw k.castSucc
          rwa [h_init_mul] at h1
        obtain ⟨u, hu_mem, hu_eq⟩ := hdiv' (fun k ↦ w k.castSucc) hw' j
        have hsum_le : ∑ k ∈ Finset.univ.filter (· ≤ j.castSucc), placeVal 𝔓 (T k k) =
            ∑ k ∈ Finset.univ.filter (· ≤ j), placeVal 𝔓 (T' k k) := by
          refine Finset.sum_bij (fun k hk ↦ ⟨k.1, by
            have hk_le : k ≤ j.castSucc := (Finset.mem_filter.1 hk).2
            exact Nat.lt_of_le_of_lt hk_le j.2⟩) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact (Finset.mem_filter.1 hk).2
          · intro a _ b _ hab
            exact Fin.ext (congrArg (fun z : Fin n ↦ z.1) hab)
          · intro k hk
            refine ⟨k.castSucc, ?_, by ext; rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Fin.castSucc_le_castSucc_iff.2 (Finset.mem_filter.1 hk).2
          · intro k _
            rfl
        rw [hsum_le]
        exact ⟨u, hu_mem, hu_eq⟩
  exact (hmain m T hlow hdiag hM).1

/-- For any endomorphism `f` of a finite additive group, `Nat.card (G ⧸ range f) = Nat.card (ker f)`. -/
lemma card_quotient_range_eq_card_ker {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    [Module R G] [Finite G] (f : G →ₗ[R] G) :
    Nat.card (G ⧸ LinearMap.range f) = Nat.card (LinearMap.ker f) := by
  have h1 : Nat.card (LinearMap.range f).toAddSubgroup *
      (LinearMap.range f).toAddSubgroup.index = Nat.card G :=
    AddSubgroup.card_mul_index (LinearMap.range f).toAddSubgroup
  have h2 : Nat.card (LinearMap.ker f).toAddSubgroup *
      (LinearMap.ker f).toAddSubgroup.index = Nat.card G :=
    AddSubgroup.card_mul_index (LinearMap.ker f).toAddSubgroup
  have h3 : Nat.card (G ⧸ (LinearMap.ker f).toAddSubgroup) = Nat.card (LinearMap.range f) :=
    Nat.card_congr (LinearMap.quotKerEquivRange f).toEquiv
  rw [AddSubgroup.index_eq_card] at h1 h2
  rw [h3] at h2
  have hpos : 0 < Nat.card (LinearMap.range f) := Nat.card_pos
  have heq : Nat.card (G ⧸ LinearMap.range f) * Nat.card (LinearMap.range f) =
      Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) := by
    calc Nat.card (G ⧸ LinearMap.range f) * Nat.card (LinearMap.range f)
        = Nat.card (LinearMap.range f).toAddSubgroup * Nat.card (G ⧸ (LinearMap.range f).toAddSubgroup) :=
          mul_comm _ _
      _ = Nat.card G := h1
      _ = Nat.card (LinearMap.ker f) * Nat.card (LinearMap.range f) := h2.symm
  exact Nat.eq_of_mul_eq_mul_right hpos heq

/-- The Newton basis polynomial `∏_{k < j} (X - C (x k))` over `𝓞 L`. -/
def newtonPoly {m : ℕ} (x : Fin m → 𝓞 L) (j : Fin m) : (𝓞 L)[X] :=
  ∏ k ∈ Finset.univ.filter (· < j), (X - C (x k))

omit [NumberField L] in
lemma newtonPoly_monic {m : ℕ} (x : Fin m → 𝓞 L) (j : Fin m) : (newtonPoly x j).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

omit [NumberField L] in
lemma newtonPoly_natDegree {m : ℕ} (x : Fin m → 𝓞 L) (j : Fin m) :
    (newtonPoly x j).natDegree = (j : ℕ) := by
  rw [newtonPoly, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter (· < j)).card = (j : ℕ) := by
    rw [← Fin.card_Iio j]
    congr 1
    ext k
    simp [Finset.mem_Iio]
  exact hcard

/-- The Vandermonde matrix `V i j = (x i) ^ (j : ℕ)` over `𝓞 L`. -/
def vandermondeMat {m : ℕ} (x : Fin m → 𝓞 L) : Matrix (Fin m) (Fin m) (𝓞 L) :=
  Matrix.of fun i j ↦ (x i) ^ (j : ℕ)

/-- **Exact Vandermonde quotient cardinality modulo `𝔓^M` (Newton-basis triangularization):**
for injective `x : Fin m → 𝓞 L` and `∑ j, ∑ k < j, placeVal 𝔓 (x j - x k) ≤ M`,
`Nat.card ((Fin m → O_M) ⧸ range (V_M)) = (Nm 𝔓) ^ (∑ j, ∑ k < j, placeVal 𝔓 (x j - x k))`. -/
theorem card_quotient_vandermonde_mod_pow (𝔓 : New.FinPlace L) {m : ℕ}
    {x : Fin m → 𝓞 L} (hx : Function.Injective x) {M : ℕ}
    (hM : ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (· < j), placeVal 𝔓 (x j - x k) ≤ M) :
    Nat.card ((Fin m → 𝓞 L ⧸ 𝔓.asIdeal ^ M) ⧸
      LinearMap.range ((vandermondeMat x).map (Ideal.Quotient.mk (𝔓.asIdeal ^ M))).mulVecLin) =
      (Ideal.absNorm 𝔓.asIdeal) ^
        (∑ j : Fin m, ∑ k ∈ Finset.univ.filter (· < j), placeVal 𝔓 (x j - x k)) := by
  set I : Ideal (𝓞 L) := 𝔓.asIdeal ^ M
  set π : 𝓞 L →+* 𝓞 L ⧸ I := Ideal.Quotient.mk I
  have : Finite (𝓞 L ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I (pow_ne_zero M 𝔓.ne_bot)
  let T : Matrix (Fin m) (Fin m) (𝓞 L) := Matrix.of fun i j ↦ (newtonPoly x j).eval (x i)
  let U : Matrix (Fin m) (Fin m) (𝓞 L) := Matrix.of fun k j ↦ (newtonPoly x j).coeff (k : ℕ)
  have hTU : T = vandermondeMat x * U := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [T, U, vandermondeMat, Matrix.mul_apply, Matrix.of_apply]
    rw [Polynomial.eval_eq_sum_range' (n := m) (by rw [newtonPoly_natDegree]; exact j.2),
      ← Fin.sum_univ_eq_sum_range (fun k ↦ (newtonPoly x j).coeff k * (x i) ^ k)]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hU_upper : ∀ k j : Fin m, j < k → U k j = 0 := by
    intro k j hjk
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [newtonPoly_natDegree]; exact hjk)
  have hU_diag : ∀ j : Fin m, U j j = 1 := by
    intro j
    change (newtonPoly x j).coeff (j : ℕ) = 1
    rw [← newtonPoly_natDegree x j]
    exact (newtonPoly_monic x j).leadingCoeff
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij ↦ hU_upper i j hij)]
    simp [hU_diag]
  have hU_unit : IsUnit (U.map π) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hmap_det : (U.map π).det = π U.det := (RingHom.map_det π U).symm
    rw [hmap_det, hU_det, map_one]
    exact isUnit_one
  have hrange_eq : LinearMap.range (T.map π).mulVecLin =
      LinearMap.range ((vandermondeMat x).map π).mulVecLin := by
    rw [hTU, Matrix.map_mul, Matrix.mulVecLin_mul, LinearMap.range_comp]
    have hsurj : LinearMap.range (U.map π).mulVecLin = ⊤ := by
      obtain ⟨u, hu⟩ := hU_unit
      rw [LinearMap.range_eq_top]
      intro v
      refine ⟨(u⁻¹ : (Matrix (Fin m) (Fin m) (𝓞 L ⧸ I))ˣ).val *ᵥ v, ?_⟩
      change (U.map π) *ᵥ ((u⁻¹ : _).val *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, ← hu]
      simp
    rw [hsurj, Submodule.map_top]
  have hT_low : ∀ i j : Fin m, i < j → T i j = 0 := by
    intro i j hij
    simp only [T, newtonPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i, hij⟩) (sub_self _)
  have hT_diag_eq (j : Fin m) : T j j = ∏ k ∈ Finset.univ.filter (· < j), (x j - x k) := by
    simp only [T, Matrix.of_apply, newtonPoly, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
  have hT_diag_ne (j : Fin m) : T j j ≠ 0 := by
    rw [hT_diag_eq]
    exact Finset.prod_ne_zero_iff.2 fun k hk ↦ sub_ne_zero.2 fun h ↦
      ne_of_gt (Finset.mem_filter.1 hk).2 (hx h)
  have hT_val (j : Fin m) :
      placeVal 𝔓 (T j j) = ∑ k ∈ Finset.univ.filter (· < j), placeVal 𝔓 (x j - x k) := by
    rw [hT_diag_eq]
    exact placeVal_prod 𝔓 _ _ fun k hk ↦ sub_ne_zero.2 fun h ↦
      ne_of_gt (Finset.mem_filter.1 hk).2 (hx h)
  rw [← hrange_eq, card_quotient_range_eq_card_ker]
  have hsum_val : ∑ j : Fin m, placeVal 𝔓 (T j j) =
      ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (· < j), placeVal 𝔓 (x j - x k) :=
    Finset.sum_congr rfl fun j _ ↦ hT_val j
  rw [← hsum_val]
  exact card_ker_lowerTriangular_mod_pow 𝔓 T hT_low hT_diag_ne (hsum_val.symm ▸ hM)

/-- **Exact Lagrange eigenline conductor modulo `𝔓^M`:**
for injective `x : Fin m → 𝓞 L`, `i : Fin m`, and `M ≥ ∑ j ≠ i, placeVal 𝔓 (x i - x j)` (in fact
`M ≥ max_k ∑ j ≠ k, placeVal 𝔓 (x k - x j)`), a coordinate vector `Pi.single i (π c)` lies in the
Vandermonde image modulo `𝔓^M` iff `c ∈ 𝔓 ^ (∑ j ≠ i, placeVal 𝔓 (x i - x j))`. -/
theorem single_mem_range_vandermonde_mod_pow_iff (𝔓 : New.FinPlace L) {m : ℕ}
    {x : Fin m → 𝓞 L} (hx : Function.Injective x) {M : ℕ}
    (hM : ∀ k : Fin m, ∑ j ∈ Finset.univ.erase k, placeVal 𝔓 (x k - x j) ≤ M)
    (i : Fin m) (c : 𝓞 L) :
    Pi.single i (Ideal.Quotient.mk (𝔓.asIdeal ^ M) c) ∈
      LinearMap.range ((vandermondeMat x).map (Ideal.Quotient.mk (𝔓.asIdeal ^ M))).mulVecLin ↔
      c ∈ 𝔓.asIdeal ^ (∑ j ∈ Finset.univ.erase i, placeVal 𝔓 (x i - x j)) := by
  set I : Ideal (𝓞 L) := 𝔓.asIdeal ^ M
  set π : 𝓞 L →+* 𝓞 L ⧸ I := Ideal.Quotient.mk I
  let d : Fin m → 𝓞 L := fun k ↦ ∏ j ∈ Finset.univ.erase k, (x k - x j)
  have hd_ne (k : Fin m) : d k ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j hj ↦ sub_ne_zero.2 fun h ↦ (Finset.mem_erase.1 hj).1 (hx h).symm
  have hd_val (k : Fin m) : placeVal 𝔓 (d k) = ∑ j ∈ Finset.univ.erase k, placeVal 𝔓 (x k - x j) :=
    placeVal_prod 𝔓 _ _ fun j hj ↦ sub_ne_zero.2 fun h ↦ (Finset.mem_erase.1 hj).1 (hx h).symm
  constructor
  · rintro ⟨v_q, hv_q⟩
    choose v hv using fun k : Fin m ↦ Ideal.Quotient.mk_surjective (v_q k)
    let p : (𝓞 L)[X] := ∑ k : Fin m, C (v k) * X ^ (k : ℕ)
    have hp_eval (j : Fin m) : π (p.eval (x j)) = (Pi.single i (π c) : Fin m → 𝓞 L ⧸ I) j := by
      have h1 : π (p.eval (x j)) = (((vandermondeMat x).map π) *ᵥ v_q) j := by
        have hev : p.eval (x j) = ∑ k : Fin m, v k * (x j) ^ (k : ℕ) := by
          change Polynomial.evalRingHom (x j) (∑ k : Fin m, C (v k) * X ^ (k : ℕ)) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by simp
        rw [hev, map_sum]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, vandermondeMat, Matrix.of_apply]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_pow, hv k, mul_comm]
      rw [h1]
      exact congrFun hv_q j
    have hp_zero_off (k : Fin m) (hki : k ≠ i) : p.eval (x k) ∈ I := by
      have h := hp_eval k
      rw [Pi.single_eq_of_ne hki] at h
      exact Ideal.Quotient.eq_zero_iff_mem.1 h
    have hp_eq_c : p.eval (x i) - c ∈ I := by
      have h := hp_eval i
      rw [Pi.single_eq_same] at h
      exact Ideal.Quotient.eq.1 h
    -- Express `p` via denominator-cleared Lagrange interpolation in `𝓞 L[X]`:
    -- `(∏ k, d k) * p = ∑ k, C (p.eval (x k) * ∏ r ≠ k, d r) * ∏ j ≠ k, (X - C (x j))`.
    let lagPoly : (𝓞 L)[X] :=
      ∑ k : Fin m, C (p.eval (x k) * ∏ r ∈ Finset.univ.erase k, d r) *
        ∏ j ∈ Finset.univ.erase k, (X - C (x j))
    have hpoly_eq : C (∏ k : Fin m, d k) * p = lagPoly := by
      -- Both sides have degree `< m` and agree at all `m` distinct points `x j` in the integral domain `𝓞 L`.
      have hdeg_lhs : (C (∏ k : Fin m, d k) * p).natDegree < m := by
        have hp_deg : p.natDegree ≤ m - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
          exact (Polynomial.natDegree_C_mul_le _ _).trans (by
            simpa using Nat.le_sub_one_of_lt k.2)
        have h1 : (C (∏ k : Fin m, d k) * p).natDegree ≤ m - 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans hp_deg
        exact lt_of_le_of_lt h1 (Nat.sub_lt (Fin.pos i) Nat.zero_lt_one)
      have hdeg_rhs : lagPoly.natDegree < m := by
        have h1 : lagPoly.natDegree ≤ m - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
          refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
          rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
          simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
        exact lt_of_le_of_lt h1 (Nat.sub_lt (Fin.pos i) Nat.zero_lt_one)
      have heval_eq (j : Fin m) : (C (∏ k : Fin m, d k) * p).eval (x j) = lagPoly.eval (x j) := by
        have hlag : lagPoly.eval (x j) =
            ∑ k : Fin m, (p.eval (x k) * ∏ r ∈ Finset.univ.erase k, d r) *
              ∏ r ∈ Finset.univ.erase k, (x j - x r) := by
          change Polynomial.evalRingHom (x j) lagPoly = _
          simp only [lagPoly, map_sum, map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom,
            Polynomial.eval_C, Polynomial.eval_X]
        rw [Polynomial.eval_mul, Polynomial.eval_C, hlag, Finset.sum_eq_single j]
        · rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ j)]
          change (d j * ∏ r ∈ Finset.univ.erase j, d r) * p.eval (x j) =
            (p.eval (x j) * ∏ r ∈ Finset.univ.erase j, d r) * d j
          ring
        · intro k _ hkj
          have hzero : (∏ r ∈ Finset.univ.erase k, (x j - x r)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hkj.symm, Finset.mem_univ j⟩) (sub_self _)
          rw [hzero, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      -- `C (∏ d) * p - lagPoly` has degree `< m` and vanishes on the `m`-element set `image x univ`.
      by_contra hne
      set Q := C (∏ k : Fin m, d k) * p - lagPoly
      have hQ_ne : Q ≠ 0 := sub_ne_zero.2 hne
      have hQ_deg : Q.natDegree < m := lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hdeg_lhs hdeg_rhs)
      have hsub : (Finset.univ.image x).val ⊆ Q.roots := by
        intro a ha
        rw [Finset.mem_val, Finset.mem_image] at ha
        obtain ⟨j, -, rfl⟩ := ha
        rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, heval_eq j, sub_self]
      have hcard_le : m ≤ Q.roots.card := by
        have h1 := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).2 hsub)
        rwa [Finset.card_val, Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin] at h1
      have hroots_le := Polynomial.card_roots' Q
      omega
    -- Extract the `(m - 1)`-th coefficient of `hpoly_eq`!
    have hm_pos : 0 < m := Fin.pos i
    have hcoeff_eq := congrArg (fun q : (𝓞 L)[X] ↦ q.coeff (m - 1)) hpoly_eq
    have hcoeff_rhs : lagPoly.coeff (m - 1) =
        ∑ k : Fin m, p.eval (x k) * ∏ r ∈ Finset.univ.erase k, d r := by
      have hsum_c : lagPoly.coeff (m - 1) =
          ∑ k : Fin m, (C (p.eval (x k) * ∏ r ∈ Finset.univ.erase k, d r) *
            ∏ j ∈ Finset.univ.erase k, (X - C (x j))).coeff (m - 1) := by
        change Polynomial.lcoeff (𝓞 L) (m - 1) lagPoly = _
        simp only [lagPoly, map_sum, Polynomial.lcoeff_apply]
      rw [hsum_c]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_C_mul]
      have hmon : (∏ j ∈ Finset.univ.erase k, (X - C (x j))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hdeg : (∏ j ∈ Finset.univ.erase k, (X - C (x j))).natDegree = m - 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
      rw [← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff, mul_one]
    rw [Polynomial.coeff_C_mul, hcoeff_rhs] at hcoeff_eq
    set S_tot : ℕ := ∑ k : Fin m, placeVal 𝔓 (d k)
    have h_lhs_mem : (∏ k : Fin m, d k) * p.coeff (m - 1) ∈ 𝔓.asIdeal ^ S_tot := by
      refine (𝔓.asIdeal ^ S_tot).mul_mem_right _ ?_
      rw [mem_pow_iff_le_placeVal 𝔓 (Finset.prod_ne_zero_iff.2 fun k _ ↦ hd_ne k),
        placeVal_prod 𝔓 _ _ fun k _ ↦ hd_ne k]
    have h_off_mem (k : Fin m) (hki : k ≠ i) :
        p.eval (x k) * ∏ r ∈ Finset.univ.erase k, d r ∈ 𝔓.asIdeal ^ S_tot := by
      have h1 : p.eval (x k) ∈ 𝔓.asIdeal ^ M := hp_zero_off k hki
      have h2 : (∏ r ∈ Finset.univ.erase k, d r) ∈
          𝔓.asIdeal ^ (∑ r ∈ Finset.univ.erase k, placeVal 𝔓 (d r)) := by
        rw [mem_pow_iff_le_placeVal 𝔓 (Finset.prod_ne_zero_iff.2 fun r _ ↦ hd_ne r),
          placeVal_prod 𝔓 _ _ fun r _ ↦ hd_ne r]
      have h3 : p.eval (x k) * ∏ r ∈ Finset.univ.erase k, d r ∈
          𝔓.asIdeal ^ (M + ∑ r ∈ Finset.univ.erase k, placeVal 𝔓 (d r)) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul h1 h2
      have hle : S_tot ≤ M + ∑ r ∈ Finset.univ.erase k, placeVal 𝔓 (d r) := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun r ↦ placeVal 𝔓 (d r)) (Finset.mem_univ k)
        have hMk : placeVal 𝔓 (d k) ≤ M := by rw [hd_val]; exact hM k
        omega
      exact Ideal.pow_le_pow_right hle h3
    have h_term_i : p.eval (x i) * ∏ r ∈ Finset.univ.erase i, d r ∈ 𝔓.asIdeal ^ S_tot := by
      have hsum_i := Finset.add_sum_erase Finset.univ
        (fun k ↦ p.eval (x k) * ∏ r ∈ Finset.univ.erase k, d r) (Finset.mem_univ i)
      have hsub_eq : p.eval (x i) * ∏ r ∈ Finset.univ.erase i, d r =
          (∏ k : Fin m, d k) * p.coeff (m - 1) -
            ∑ k ∈ Finset.univ.erase i, p.eval (x k) * ∏ r ∈ Finset.univ.erase k, d r := by
        rw [hcoeff_eq, ← hsum_i]; ring
      rw [hsub_eq]
      exact (𝔓.asIdeal ^ S_tot).sub_mem h_lhs_mem
        ((𝔓.asIdeal ^ S_tot).sum_mem fun k hk ↦ h_off_mem k (Finset.mem_erase.1 hk).1)
    have hp_i_mem : p.eval (x i) ∈ 𝔓.asIdeal ^ placeVal 𝔓 (d i) := by
      by_cases hp0 : p.eval (x i) = 0
      · rw [hp0]; exact Submodule.zero_mem _
      · rw [mem_pow_iff_le_placeVal 𝔓 hp0]
        have hprod_ne : (∏ r ∈ Finset.univ.erase i, d r) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun r _ ↦ hd_ne r
        have h1 := (mem_pow_iff_le_placeVal 𝔓 (mul_ne_zero hp0 hprod_ne) S_tot).1 h_term_i
        rw [placeVal_mul 𝔓 hp0 hprod_ne, placeVal_prod 𝔓 _ _ fun r _ ↦ hd_ne r] at h1
        have hsplit := Finset.add_sum_erase Finset.univ (fun r ↦ placeVal 𝔓 (d r)) (Finset.mem_univ i)
        omega
    rw [← hd_val i]
    have hsub_i : p.eval (x i) - c ∈ 𝔓.asIdeal ^ placeVal 𝔓 (d i) :=
      Ideal.pow_le_pow_right (by rw [hd_val]; exact hM i) hp_eq_c
    have hc_eq : c = p.eval (x i) - (p.eval (x i) - c) := by ring
    rw [hc_eq]
    exact (𝔓.asIdeal ^ placeVal 𝔓 (d i)).sub_mem hp_i_mem hsub_i
  · intro hc
    rw [← hd_val i] at hc
    have hMi : placeVal 𝔓 (d i) ≤ M := by rw [hd_val]; exact hM i
    have hsup : Ideal.span {d i} ⊔ I = 𝔓.asIdeal ^ placeVal 𝔓 (d i) := by
      simpa [I, min_eq_left hMi] using span_sup_pow_eq 𝔓 (hd_ne i) M
    rw [← hsup, Submodule.mem_sup] at hc
    obtain ⟨u, hu, t, ht, rfl⟩ := hc
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 hu
    let p : (𝓞 L)[X] := C a * ∏ j ∈ Finset.univ.erase i, (X - C (x j))
    have hp_deg : p.natDegree < m := by
      refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      exact Nat.sub_lt (Fin.pos i) Nat.zero_lt_one
    refine ⟨fun k ↦ π (p.coeff (k : ℕ)), ?_⟩
    ext j
    have hmul : (((vandermondeMat x).map π) *ᵥ fun k ↦ π (p.coeff (k : ℕ))) j = π (p.eval (x j)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, vandermondeMat, Matrix.of_apply]
      rw [Polynomial.eval_eq_sum_range' hp_deg,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff k * (x j) ^ k), map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, map_pow, mul_comm]
    change (((vandermondeMat x).map π) *ᵥ fun k ↦ π (p.coeff (k : ℕ))) j = _
    rw [hmul]
    by_cases hji : j = i
    · subst hji
      have ht0 : π t = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ht
      simp only [Pi.single_eq_same, p, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, map_add]
      rw [ht0, add_zero]
      change π (a * d j) = π (d j * a)
      rw [mul_comm]
    · simp only [Pi.single_eq_of_ne hji, p, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
      have hzero : (∏ r ∈ Finset.univ.erase i, (x j - x r)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩) (sub_self _)
      rw [hzero, mul_zero, map_zero]

/-- **Exact Vandermonde eigenline-sum cardinality modulo `𝔓^M` (pointwise Gorenstein squaring):**
the eigenline submodule `E_M := { w | ∀ i, Pi.single i (w i) ∈ V_M }` satisfies
`Nat.card ((Fin m → O_M) ⧸ E_M) = (Nm 𝔓) ^ (∑ i, ∑ j ≠ i, placeVal 𝔓 (x i - x j))`
`= (Nat.card ((Fin m → O_M) ⧸ V_M)) ^ 2`. -/
theorem card_quotient_vandermonde_eigenlines_mod_pow (𝔓 : New.FinPlace L) {m : ℕ}
    {x : Fin m → 𝓞 L} (hx : Function.Injective x) {M : ℕ}
    (hM : ∀ k : Fin m, ∑ j ∈ Finset.univ.erase k, placeVal 𝔓 (x k - x j) ≤ M) :
    let I : Ideal (𝓞 L) := 𝔓.asIdeal ^ M
    let π : 𝓞 L →+* 𝓞 L ⧸ I := Ideal.Quotient.mk I
    let V_M : Submodule (𝓞 L ⧸ I) (Fin m → 𝓞 L ⧸ I) :=
      LinearMap.range ((vandermondeMat x).map π).mulVecLin
    let E_M : Submodule (𝓞 L ⧸ I) (Fin m → 𝓞 L ⧸ I) :=
      { carrier := { w | ∀ i : Fin m, Pi.single i (w i) ∈ V_M }
        zero_mem' := fun i ↦ by simp
        add_mem' := fun {u v} hu hv i ↦ by
          simpa only [Pi.add_apply, Pi.single_add] using V_M.add_mem (hu i) (hv i)
        smul_mem' := fun c {v} hv i ↦ by
          simpa only [Pi.smul_apply, Pi.single_smul] using V_M.smul_mem c (hv i) }
    Nat.card ((Fin m → 𝓞 L ⧸ I) ⧸ E_M) =
      (Ideal.absNorm 𝔓.asIdeal) ^
        (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, placeVal 𝔓 (x i - x j)) := by
  intro I π V_M E_M
  let e_exp : Fin m → ℕ := fun i ↦ ∑ j ∈ Finset.univ.erase i, placeVal 𝔓 (x i - x j)
  -- Quotient `(Fin m → O_M) ⧸ E_M ≃ Π i : Fin m, 𝓞 L ⧸ 𝔓 ^ (e_exp i)` via `w ↦ fun i ↦ factor (w i)`.
  let q_i (i : Fin m) : (𝓞 L ⧸ I) →+* (𝓞 L ⧸ 𝔓.asIdeal ^ (e_exp i)) :=
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (hM i))
  let qAll : (Fin m → 𝓞 L ⧸ I) →+ (∀ i : Fin m, 𝓞 L ⧸ 𝔓.asIdeal ^ (e_exp i)) :=
    { toFun := fun w i ↦ q_i i (w i)
      map_zero' := funext fun i ↦ map_zero (q_i i)
      map_add' := fun u v ↦ funext fun i ↦ map_add (q_i i) _ _ }
  have hsurj : Function.Surjective qAll := by
    intro y
    choose w hw using fun i : Fin m ↦ Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (hM i)) (y i)
    exact ⟨w, funext hw⟩
  have hker : qAll.ker = E_M.toAddSubgroup := by
    ext w
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, E_M, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro hw i
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (w i)
      have h0 : q_i i (π c) = 0 := by rw [hc]; exact congrFun hw i
      have hc_mem : c ∈ 𝔓.asIdeal ^ (e_exp i) := Ideal.Quotient.eq_zero_iff_mem.1 h0
      rw [← hc]
      exact (single_mem_range_vandermonde_mod_pow_iff 𝔓 hx hM i c).2 hc_mem
    · intro hw
      ext i
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (w i)
      have hc_mem : c ∈ 𝔓.asIdeal ^ (e_exp i) :=
        (single_mem_range_vandermonde_mod_pow_iff 𝔓 hx hM i c).1 (hc.symm ▸ hw i)
      change q_i i (w i) = 0
      rw [← hc]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hc_mem
  have heq := QuotientAddGroup.quotientKerEquivOfSurjective qAll hsurj
  rw [show Nat.card ((Fin m → 𝓞 L ⧸ I) ⧸ E_M) = Nat.card ((Fin m → 𝓞 L ⧸ I) ⧸ qAll.ker) by
      rw [hker]; rfl,
    Nat.card_congr heq.toEquiv, Nat.card_pi]
  simp only [card_quotient_pow, Finset.prod_pow_eq_pow_sum]
  rfl

omit [NumberField L] in
/-- Double-sum symmetry: `∑ i, ∑ j ≠ i, placeVal 𝔓 (x i - x j) = 2 * ∑ j, ∑ k < j, placeVal 𝔓 (x j - x k)`. -/
lemma sum_erase_placeVal_eq_two_mul_sum_lt (𝔓 : New.FinPlace L) {m : ℕ} (x : Fin m → 𝓞 L) :
    ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, placeVal 𝔓 (x i - x j) =
      2 * ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (· < j), placeVal 𝔓 (x j - x k) := by
  have hsplit (i : Fin m) :
      ∑ j ∈ Finset.univ.erase i, placeVal 𝔓 (x i - x j) =
        (∑ j ∈ Finset.univ.filter (· < i), placeVal 𝔓 (x i - x j)) +
          ∑ j ∈ Finset.univ.filter (i < ·), placeVal 𝔓 (x i - x j) := by
    have hunion : Finset.univ.erase i =
        Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact lt_asymm h1 h2
    rw [hunion, Finset.sum_union hdisj]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (i < ·), placeVal 𝔓 (x i - x j)) =
        ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (· < j), placeVal 𝔓 (x j - x k) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [placeVal_sub_comm]
  rw [hswap, two_mul]

end LocalAlgebra

/-! ## §2. Global Prime-by-Prime Factorization & Exact Gorenstein Index Equality -/

section GlobalFactorization

variable {S E L : Type} [Fintype S] [DecidableEq S]
  [Field E] [NumberField E] [Field L] [NumberField L]

/-- The restriction of a field homomorphism `f : E →+* L` to rings of integers `𝓞 E →+* 𝓞 L`. -/
def ringOfIntegersHom (f : E →+* L) : 𝓞 E →+* 𝓞 L where
  toFun x := ⟨f (x : E), x.isIntegral_coe.map f.toIntAlgHom⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f (x : E) (y : E))
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f (x : E) (y : E))

/-- The integral cyclic lattice `R_int Φ_L ≤ (S → 𝓞 L)`. -/
def cyclicIntLattice (Φ_L : S → (E →+* L)) : Submodule (𝓞 L) (S → 𝓞 L) :=
  Submodule.span (𝓞 L) (Set.range fun x : 𝓞 E ↦ fun τ : S ↦ ringOfIntegersHom (Φ_L τ) x)

/-- The integral eigenline submodule `E_int Φ_L ≤ R_int Φ_L ≤ (S → 𝓞 L)`. -/
def eigenlineIntSubmodule (Φ_L : S → (E →+* L)) : Submodule (𝓞 L) (S → 𝓞 L) where
  carrier := { v : S → 𝓞 L | ∀ τ : S, Pi.single τ (v τ) ∈ cyclicIntLattice Φ_L }
  zero_mem' := fun τ ↦ by simp
  add_mem' := fun {u v} hu hv τ ↦ by
    simpa only [Pi.add_apply, Pi.single_add] using (cyclicIntLattice Φ_L).add_mem (hu τ) (hv τ)
  smul_mem' := fun c {v} hv τ ↦ by
    simpa only [Pi.smul_apply, Pi.single_smul] using (cyclicIntLattice Φ_L).smul_mem c (hv τ)

lemma eigenlineIntSubmodule_le (Φ_L : S → (E →+* L)) :
    eigenlineIntSubmodule Φ_L ≤ cyclicIntLattice Φ_L := by
  intro v hv
  have hsum : v = ∑ τ : S, Pi.single τ (v τ) := by
    ext τ
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  exact (cyclicIntLattice Φ_L).sum_mem fun τ _ ↦ hv τ

/-- The coordinatewise inclusion `(S → 𝓞 L) →ₗ[𝓞 L] (S → L)`. -/
def coePiLin (S L : Type) [Field L] [NumberField L] : (S → 𝓞 L) →ₗ[𝓞 L] (S → L) where
  toFun v τ := algebraMap (𝓞 L) L (v τ)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by simp [Algebra.smul_def]

omit [Fintype S] [DecidableEq S] [Field E] [NumberField E] in
lemma coePiLin_injective : Function.Injective (coePiLin S L) := fun _ _ huv ↦
  funext fun τ ↦ IsFractionRing.injective (𝓞 L) L (congrFun huv τ)

omit [Field E] [NumberField E] in
lemma map_coePiLin_top :
    (⊤ : Submodule (𝓞 L) (S → 𝓞 L)).map (coePiLin S L) = stdEigenLattice S L := by
  ext v
  rw [mem_stdEigenLattice_iff]
  simp only [Submodule.mem_map, Submodule.mem_top, true_and, coePiLin, LinearMap.coe_mk,
    AddHom.coe_mk]
  constructor
  · rintro ⟨w, rfl⟩ τ
    exact ⟨w τ, rfl⟩
  · intro hv
    choose w hw using hv
    exact ⟨w, funext hw⟩

omit [Fintype S] [DecidableEq S] in
lemma map_coePiLin_cyclicIntLattice (Φ_L : S → (E →+* L)) :
    (cyclicIntLattice Φ_L).map (coePiLin S L) = cyclicLieLattice Φ_L := by
  rw [cyclicIntLattice, Submodule.map_span, cyclicLieLattice]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_range, coePiLin, LinearMap.coe_mk, AddHom.coe_mk,
    ringOfIntegersHom]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨fun τ ↦ ⟨Φ_L τ (x : E), x.isIntegral_coe.map (Φ_L τ).toIntAlgHom⟩, ⟨x, rfl⟩, rfl⟩

lemma map_coePiLin_eigenlineIntSubmodule (Φ_L : S → (E →+* L)) :
    (eigenlineIntSubmodule Φ_L).map (coePiLin S L) = eigenlineSubmodule (cyclicLieLattice Φ_L) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩ τ
    rw [← map_coePiLin_cyclicIntLattice]
    refine ⟨Pi.single τ (w τ), hw τ, ?_⟩
    ext σ
    by_cases hστ : σ = τ
    · subst hστ; simp [coePiLin]
    · simp [coePiLin, Pi.single_eq_of_ne hστ]
  · intro hv
    have hv_std : v ∈ stdEigenLattice S L :=
      cyclicLieLattice_le_stdEigenLattice Φ_L (eigenlineSubmodule_le _ hv)
    obtain ⟨w, -, rfl⟩ := (map_coePiLin_top (S := S) (L := L)).symm ▸ hv_std
    refine ⟨w, fun τ ↦ ?_, rfl⟩
    have hτ := hv τ
    rw [← map_coePiLin_cyclicIntLattice] at hτ
    obtain ⟨u, hu, hu_eq⟩ := hτ
    have hu_w : u = Pi.single τ (w τ) := by
      apply coePiLin_injective
      ext σ
      have h1 := congrFun hu_eq σ
      by_cases hστ : σ = τ
      · subst hστ; simpa [coePiLin] using h1
      · simpa [coePiLin, Pi.single_eq_of_ne hστ] using h1
    rwa [← hu_w]

lemma relIndex_cyclicLieLattice_stdEigenLattice (Φ_L : S → (E →+* L)) :
    (cyclicLieLattice Φ_L).toAddSubgroup.relIndex (stdEigenLattice S L).toAddSubgroup =
      Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L) := by
  rw [← map_coePiLin_cyclicIntLattice, ← map_coePiLin_top]
  let f : (S → 𝓞 L) →+ (S → L) := (coePiLin S L).toAddMonoidHom
  change ((cyclicIntLattice Φ_L).toAddSubgroup.map f).relIndex ((⊤ : AddSubgroup (S → 𝓞 L)).map f) = _
  rw [AddSubgroup.relIndex_map_map_of_injective _ _ coePiLin_injective, AddSubgroup.relIndex_top_right,
    AddSubgroup.index_eq_card]
  rfl

lemma relIndex_eigenlineSubmodule_stdEigenLattice (Φ_L : S → (E →+* L)) :
    (eigenlineSubmodule (cyclicLieLattice Φ_L)).toAddSubgroup.relIndex
        (stdEigenLattice S L).toAddSubgroup =
      Nat.card ((S → 𝓞 L) ⧸ eigenlineIntSubmodule Φ_L) := by
  rw [← map_coePiLin_eigenlineIntSubmodule, ← map_coePiLin_top]
  let f : (S → 𝓞 L) →+ (S → L) := (coePiLin S L).toAddMonoidHom
  change ((eigenlineIntSubmodule Φ_L).toAddSubgroup.map f).relIndex
    ((⊤ : AddSubgroup (S → 𝓞 L)).map f) = _
  rw [AddSubgroup.relIndex_map_map_of_injective _ _ coePiLin_injective, AddSubgroup.relIndex_top_right,
    AddSubgroup.index_eq_card]
  rfl

lemma relIndex_eigenlineSubmodule_cyclicLieLattice (Φ_L : S → (E →+* L)) :
    (eigenlineSubmodule (cyclicLieLattice Φ_L)).toAddSubgroup.relIndex
        (cyclicLieLattice Φ_L).toAddSubgroup =
      (eigenlineIntSubmodule Φ_L).toAddSubgroup.relIndex (cyclicIntLattice Φ_L).toAddSubgroup := by
  rw [← map_coePiLin_eigenlineIntSubmodule, ← map_coePiLin_cyclicIntLattice]
  let f : (S → 𝓞 L) →+ (S → L) := (coePiLin S L).toAddMonoidHom
  change ((eigenlineIntSubmodule Φ_L).toAddSubgroup.map f).relIndex
    ((cyclicIntLattice Φ_L).toAddSubgroup.map f) = _
  exact AddSubgroup.relIndex_map_map_of_injective _ _ coePiLin_injective

/-- **Dedekind linear independence → finite index:**
for any injective `Φ_L : S → (E →+* L)`, there exists a positive integer `D > 0` such that
`(D : 𝓞 L) • ⊤ ≤ eigenlineIntSubmodule Φ_L ≤ cyclicIntLattice Φ_L`. -/
theorem exists_pos_nat_smul_top_le_eigenlineIntSubmodule
    {Φ_L : S → (E →+* L)} (hΦ_inj : Function.Injective Φ_L) :
    ∃ D : ℕ, 0 < D ∧ ∀ v : S → 𝓞 L, (D : 𝓞 L) • v ∈ eigenlineIntSubmodule Φ_L := by
  -- Step 1: `{ fun τ ↦ Φ_L τ x | x : E }` spans `S → L` over `L` (Dedekind independence of characters).
  have hspan_L : Submodule.span L (Set.range fun x : E ↦ fun τ : S ↦ Φ_L τ x) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf_ne, hf_zero⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hli : LinearIndependent L (fun τ : S ↦ (Φ_L τ : E → L)) :=
      (linearIndependent_monoidHom E L).comp (fun τ : S ↦ (Φ_L τ).toMonoidHom)
        (fun τ₁ τ₂ h ↦ hΦ_inj (RingHom.ext fun x ↦ DFunLike.congr_fun h x))
    have hzero_comb : ∑ τ : S, f (Pi.single τ 1) • (Φ_L τ : E → L) = 0 := by
      ext x
      have h1 : f (fun τ : S ↦ Φ_L τ x) = 0 :=
        LinearMap.mem_ker.1 (hf_zero (Submodule.subset_span ⟨x, rfl⟩))
      have hvec : (fun τ : S ↦ Φ_L τ x) = ∑ τ : S, (Φ_L τ x) • (Pi.single τ (1 : L) : S → L) := by
        ext σ
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hvec, map_sum] at h1
      simp only [map_smul, smul_eq_mul] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      calc ∑ τ : S, f (Pi.single τ 1) * Φ_L τ x
          = ∑ τ : S, Φ_L τ x * f (Pi.single τ 1) := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = 0 := h1
    have hf_single (τ : S) : f (Pi.single τ 1) = 0 :=
      Fintype.linearIndependent_iff.1 hli (fun τ ↦ f (Pi.single τ 1)) hzero_comb τ
    apply hf_ne
    apply LinearMap.ext
    intro v
    have hv : v = ∑ τ : S, v τ • (Pi.single τ (1 : L) : S → L) := by
      ext σ; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp [map_smul, hf_single]
  -- Step 2: For each `τ : S`, clear denominators in a representation of `Pi.single τ 1`.
  have hex_τ (τ : S) : ∃ D : ℕ, 0 < D ∧ Pi.single τ (D : 𝓞 L) ∈ cyclicIntLattice Φ_L := by
    have hmem : (Pi.single τ (1 : L) : S → L) ∈
        Submodule.span L (Set.range fun x : E ↦ fun σ : S ↦ Φ_L σ x) := by
      rw [hspan_L]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    -- Clear denominators of `c.support` elements in `E` and coefficients `c x` in `L`.
    have h_clear {K : Type} [Field K] [NumberField K] (z : K) :
        ∃ n : ℕ, 0 < n ∧ ∃ y : 𝓞 K, (n : K) * z = y := by
      obtain ⟨⟨b₁, ⟨a₁, ha₁_nz⟩⟩, hdiv⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) z
      have ha₁_ne : a₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 ha₁_nz
      have hspan_ne : Ideal.span ({a₁} : Set (𝓞 K)) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 ha₁_ne
      let n : ℕ := (Ideal.span ({a₁} : Set (𝓞 K))).absNorm
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hspan_ne)
      obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_singleton.1 (Ideal.span ({a₁} : Set (𝓞 K))).absNorm_mem
      refine ⟨n, hn_pos, c₁ * b₁, ?_⟩
      have hdiv' : (a₁ : K) * z = (b₁ : K) := by
        change algebraMap (𝓞 K) K a₁ * z = algebraMap (𝓞 K) K b₁
        rw [mul_comm]; exact hdiv
      have hn_eq : (n : K) = (c₁ : K) * (a₁ : K) := by
        have h1 := congrArg (algebraMap (𝓞 K) K) hc₁
        change (n : K) = algebraMap (𝓞 K) K a₁ * algebraMap (𝓞 K) K c₁ at h1
        rw [h1, mul_comm]
      rw [hn_eq, mul_assoc, hdiv']
      change (c₁ : K) * (b₁ : K) = algebraMap (𝓞 K) K (c₁ * b₁)
      rw [map_mul]
    choose nE hnE yE hyE using fun x : E ↦ h_clear x
    choose nL hnL aL haL using fun x : E ↦ h_clear (c x)
    let DE : ℕ := ∏ x ∈ c.support, nE x
    let DL : ℕ := ∏ x ∈ c.support, nL x
    have hDE_pos : 0 < DE := Finset.prod_pos fun x _ ↦ hnE x
    have hDL_pos : 0 < DL := Finset.prod_pos fun x _ ↦ hnL x
    refine ⟨DL * DE, Nat.mul_pos hDL_pos hDE_pos, ?_⟩
    -- Build the explicit `𝓞 L`-linear combination in `cyclicIntLattice Φ_L`.
    let coeff (x : E) : 𝓞 L :=
      ((∏ x' ∈ c.support.erase x, nL x' : ℕ) : 𝓞 L) * aL x *
        ((∏ x' ∈ c.support.erase x, nE x' : ℕ) : 𝓞 L)
    have hsum_eq : ∑ x ∈ c.support, coeff x • (fun σ : S ↦ ringOfIntegersHom (Φ_L σ) (yE x)) =
        Pi.single τ ((DL * DE : ℕ) : 𝓞 L) := by
      apply coePiLin_injective
      ext σ
      have hhc := congrFun hc σ
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hhc
      have hterm (x : E) (hx : x ∈ c.support) :
          algebraMap (𝓞 L) L (coeff x * ringOfIntegersHom (Φ_L σ) (yE x)) =
            (DL : L) * (DE : L) * (c x * Φ_L σ x) := by
        simp only [coeff, map_mul, map_natCast, ringOfIntegersHom]
        change ((∏ x' ∈ c.support.erase x, nL x' : ℕ) : L) * (aL x : L) *
            ((∏ x' ∈ c.support.erase x, nE x' : ℕ) : L) * Φ_L σ (yE x : E) = _
        rw [← haL x, ← hyE x, map_mul, map_natCast]
        have hL_prod : (DL : L) = ((∏ x' ∈ c.support.erase x, nL x' : ℕ) : L) * (nL x : L) := by
          dsimp only [DL]
          rw [← Finset.mul_prod_erase c.support nL hx, Nat.cast_mul, mul_comm]
        have hE_prod : (DE : L) = ((∏ x' ∈ c.support.erase x, nE x' : ℕ) : L) * (nE x : L) := by
          dsimp only [DE]
          rw [← Finset.mul_prod_erase c.support nE hx, Nat.cast_mul, mul_comm]
        rw [hL_prod, hE_prod]
        ring
      have h_lhs : coePiLin S L (∑ x ∈ c.support, coeff x • fun σ ↦ ringOfIntegersHom (Φ_L σ) (yE x)) σ =
          ∑ x ∈ c.support, algebraMap (𝓞 L) L (coeff x * ringOfIntegersHom (Φ_L σ) (yE x)) := by
        simp [coePiLin, Finset.sum_apply, map_sum, Algebra.smul_def]
      rw [h_lhs, Finset.sum_congr rfl hterm, ← Finset.mul_sum, hhc]
      by_cases hστ : σ = τ
      · subst hστ; simp [coePiLin]
      · simp [coePiLin, Pi.single_eq_of_ne hστ]
    rw [← hsum_eq]
    exact (cyclicIntLattice Φ_L).sum_mem fun x _ ↦
      (cyclicIntLattice Φ_L).smul_mem _ (Submodule.subset_span ⟨yE x, rfl⟩)
  choose D_τ hD_pos hD_mem using hex_τ
  refine ⟨∏ τ : S, D_τ τ, Finset.prod_pos fun τ _ ↦ hD_pos τ, fun v τ ↦ ?_⟩
  have hprod : ((∏ σ : S, D_τ σ : ℕ) : 𝓞 L) =
      ((∏ σ ∈ Finset.univ.erase τ, D_τ σ : ℕ) : 𝓞 L) * (D_τ τ : 𝓞 L) := by
    rw [← Finset.mul_prod_erase Finset.univ D_τ (Finset.mem_univ τ), Nat.cast_mul, mul_comm]
  have hsingle : Pi.single τ (((∏ σ : S, D_τ σ : ℕ) : 𝓞 L) * v τ) =
      (((∏ σ ∈ Finset.univ.erase τ, D_τ σ : ℕ) : 𝓞 L) * v τ) • Pi.single τ (D_τ τ : 𝓞 L) := by
    ext σ
    by_cases hστ : σ = τ
    · subst hστ; simp [hprod]; ring
    · simp [Pi.single_eq_of_ne hστ]
  change Pi.single τ (((∏ σ : S, D_τ σ : ℕ) : 𝓞 L) * v τ) ∈ cyclicIntLattice Φ_L
  rw [hsingle]
  exact (cyclicIntLattice Φ_L).smul_mem _ (hD_mem τ)

/-- Chinese Remainder Theorem idempotents for `finPlacesAbove K p` at any exponent `N`. -/
lemma exists_crt_idempotents_above {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] (N : ℕ) :
    ∃ g : New.FinPlace K → 𝓞 K,
      ∀ q ∈ New.finPlacesAbove K p,
        g q - 1 ∈ q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) ∧
        ∀ q' ∈ New.finPlacesAbove K p, q' ≠ q →
          g q ∈ q'.asIdeal ^ (N * q'.asIdeal.ramificationIdx ℤ) := by
  have h_one (q : New.FinPlace K) (hq : q ∈ New.finPlacesAbove K p) :
      ∃ g : 𝓞 K,
        g - 1 ∈ q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) ∧
        ∀ q' ∈ New.finPlacesAbove K p, q' ≠ q →
          g ∈ q'.asIdeal ^ (N * q'.asIdeal.ramificationIdx ℤ) := by
    let I_q : Ideal (𝓞 K) := q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ)
    let J_q : Ideal (𝓞 K) := ∏ q' ∈ (New.finPlacesAbove K p).erase q,
      q'.asIdeal ^ (N * q'.asIdeal.ramificationIdx ℤ)
    have hcop : IsCoprime I_q J_q := by
      refine IsCoprime.prod_right fun q' hq' ↦ ?_
      have hne : q' ≠ q := (Finset.mem_erase.1 hq').1
      have hq_max : q.asIdeal.IsMaximal := q.isPrime.isMaximal q.ne_bot
      have hq'_max : q'.asIdeal.IsMaximal := q'.isPrime.isMaximal q'.ne_bot
      have h_ne_id : q.asIdeal ≠ q'.asIdeal := fun h ↦ hne (IsDedekindDomain.HeightOneSpectrum.ext h.symm)
      exact ((Ideal.isCoprime_iff_sup_eq.2 (hq_max.coprime_of_ne hq'_max h_ne_id)).pow_left).pow_right
    have hsup : I_q ⊔ J_q = ⊤ := Ideal.isCoprime_iff_sup_eq.1 hcop
    have h1 : (1 : 𝓞 K) ∈ I_q ⊔ J_q := by rw [hsup]; trivial
    rw [Submodule.mem_sup] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    refine ⟨b, ?_, fun q' hq' hne ↦ ?_⟩
    · have hsub : b - 1 = -a := by linear_combination hab
      rw [hsub]
      exact I_q.neg_mem ha
    · have hle : J_q ≤ q'.asIdeal ^ (N * q'.asIdeal.ramificationIdx ℤ) := by
        dsimp only [J_q]
        rw [← Finset.mul_prod_erase ((New.finPlacesAbove K p).erase q)
          (fun r ↦ r.asIdeal ^ (N * r.asIdeal.ramificationIdx ℤ))
          (Finset.mem_erase.2 ⟨hne, hq'⟩)]
        exact Ideal.mul_le_left
      exact hle hb
  classical
  refine ⟨fun q ↦ if hq : q ∈ New.finPlacesAbove K p then (h_one q hq).choose else 0, fun q hq ↦ ?_⟩
  dsimp only
  rw [dite_eq_left hq]
  exact (h_one q hq).choose_spec

/-- Coordinatewise reduction modulo `𝔓 ^ (N * e_𝔓)`. -/
def redModPow (S : Type) {L : Type} [Field L] [NumberField L] (𝔓 : New.FinPlace L) (N : ℕ) :
    (S → 𝓞 L) →+ (S → 𝓞 L ⧸ 𝔓.asIdeal ^ (N * 𝔓.asIdeal.ramificationIdx ℤ)) where
  toFun v τ := Ideal.Quotient.mk (𝔓.asIdeal ^ (N * 𝔓.asIdeal.ramificationIdx ℤ)) (v τ)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

omit [DecidableEq S] in
/-- Any `𝓞 L`-submodule `H ≤ (S → 𝓞 L)` containing `(D : 𝓞 L) • ⊤` (`0 < D`) has finite quotient. -/
lemma finite_quotient_of_pos_nat_smul_le (H : Submodule (𝓞 L) (S → 𝓞 L))
    {D : ℕ} (hD : 0 < D) (hD_le : ∀ v : S → 𝓞 L, (D : 𝓞 L) • v ∈ H) :
    Finite ((S → 𝓞 L) ⧸ H) := by
  have hD_ne : Ideal.span {(D : 𝓞 L)} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 hD.ne'
  have : Finite (𝓞 L ⧸ Ideal.span {(D : 𝓞 L)}) :=
    Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {(D : 𝓞 L)}) hD_ne
  let qD : (S → 𝓞 L) →+ (S → 𝓞 L ⧸ Ideal.span {(D : 𝓞 L)}) :=
    { toFun := fun v τ ↦ Ideal.Quotient.mk (Ideal.span {(D : 𝓞 L)}) (v τ)
      map_zero' := funext fun _ ↦ map_zero _
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _ }
  have hqD_surj : Function.Surjective qD := fun y ↦ by
    choose v hv using fun τ ↦ Ideal.Quotient.mk_surjective (y τ)
    exact ⟨v, funext hv⟩
  have hker_le : qD.ker ≤ (QuotientAddGroup.mk' H.toAddSubgroup).ker := by
    rw [QuotientAddGroup.ker_mk']
    intro v hv
    have hdiv (τ : S) : ∃ w : 𝓞 L, v τ = (D : 𝓞 L) * w := by
      have hmem : v τ ∈ Ideal.span {(D : 𝓞 L)} := Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hv τ)
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 hmem
      exact ⟨w, hw⟩
    choose w hw using hdiv
    have hv_eq : v = (D : 𝓞 L) • w := funext fun τ ↦ by simp [hw τ]
    rw [hv_eq]
    exact hD_le w
  let f : (S → 𝓞 L ⧸ Ideal.span {(D : 𝓞 L)}) →+ ((S → 𝓞 L) ⧸ H.toAddSubgroup) :=
    (QuotientAddGroup.lift qD.ker (QuotientAddGroup.mk' H.toAddSubgroup) hker_le).comp
      (QuotientAddGroup.quotientKerEquivOfSurjective qD hqD_surj).symm.toAddMonoidHom
  have hf_surj : Function.Surjective f := by
    intro x
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective H.toAddSubgroup x
    refine ⟨qD v, ?_⟩
    dsimp only [f, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective qD hqD_surj).symm (qD v) =
        QuotientAddGroup.mk v := by
      have h0 : QuotientAddGroup.quotientKerEquivOfSurjective qD hqD_surj (QuotientAddGroup.mk v) = qD v :=
        rfl
      rw [← h0, AddEquiv.symm_apply_apply]
    rw [h1]
    rfl
  exact Finite.of_surjective f hf_surj

/-- Exact factorization of `(p ^ N : 𝓞 L)` into `𝔓 ^ (N * e_𝔓)` over `𝔓 ∈ finPlacesAbove L p`. -/
lemma mem_span_pow_iff_forall_mem_pow_ramificationIdx
    {p : ℕ} [hp : Fact p.Prime] (N : ℕ) (x : 𝓞 L) :
    x ∈ Ideal.span {((p : 𝓞 L) ^ N)} ↔
      ∀ 𝔓 ∈ New.finPlacesAbove L p, x ∈ 𝔓.asIdeal ^ (N * 𝔓.asIdeal.ramificationIdx ℤ) := by
  have hspan_p : Ideal.span {(p : 𝓞 L)} =
      ∏ 𝔓 ∈ New.finPlacesAbove L p, 𝔓.asIdeal ^ (𝔓.asIdeal.ramificationIdx ℤ) :=
    ERH.YuanZhangDisc.span_natCast_eq_prod_finPlacesAbove
  have hspan_pN : Ideal.span {((p : 𝓞 L) ^ N)} =
      ∏ 𝔓 ∈ New.finPlacesAbove L p, 𝔓.asIdeal ^ (N * 𝔓.asIdeal.ramificationIdx ℤ) := by
    rw [← Ideal.span_singleton_pow, hspan_p, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun 𝔓 _ ↦ ?_
    rw [← pow_mul, mul_comm]
  rw [hspan_pN]
  have hpair : Set.Pairwise (New.finPlacesAbove L p : Set (New.FinPlace L))
      (fun 𝔓₁ 𝔓₂ ↦ IsCoprime (𝔓₁.asIdeal ^ (N * 𝔓₁.asIdeal.ramificationIdx ℤ))
        (𝔓₂.asIdeal ^ (N * 𝔓₂.asIdeal.ramificationIdx ℤ))) := by
    intro 𝔓₁ _ 𝔓₂ _ hne
    have h1 : 𝔓₁.asIdeal.IsMaximal := 𝔓₁.isPrime.isMaximal 𝔓₁.ne_bot
    have h2 : 𝔓₂.asIdeal.IsMaximal := 𝔓₂.isPrime.isMaximal 𝔓₂.ne_bot
    have hne_id : 𝔓₁.asIdeal ≠ 𝔓₂.asIdeal := fun h ↦
      hne (IsDedekindDomain.HeightOneSpectrum.ext h)
    exact ((Ideal.isCoprime_iff_sup_eq.2 (h1.coprime_of_ne h2 hne_id)).pow_left).pow_right
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime hpair, Submodule.mem_iInf]
  constructor
  · intro hx 𝔓 h𝔓
    have h := hx 𝔓
    rw [Submodule.mem_iInf] at h
    exact h h𝔓
  · intro hx 𝔓
    rw [Submodule.mem_iInf]
    exact fun h𝔓 ↦ hx 𝔓 h𝔓

omit [DecidableEq S] in
/-- **Exact `p`-part of `Nat.card ((S → 𝓞 L) ⧸ H)` via CRT over `𝔓 ∈ finPlacesAbove L p`:**
for any `𝓞 L`-submodule `H ≤ (S → 𝓞 L)` with `(D : 𝓞 L) • ⊤ ≤ H` (`0 < D`) and any
`N ≥ D.factorization p`,
`p ^ ((Nat.card ((S → 𝓞 L) ⧸ H)).factorization p) = ∏ 𝔓 ∈ finPlacesAbove L p, Nat.card ((S → O_{𝔓, N}) ⧸ H_{𝔓, N})`. -/
theorem pow_factorization_card_quotient_eq_prod_places
    (H : Submodule (𝓞 L) (S → 𝓞 L)) {D : ℕ} (hD : 0 < D)
    (hD_le : ∀ v : S → 𝓞 L, (D : 𝓞 L) • v ∈ H)
    {p : ℕ} [hp : Fact p.Prime] {N : ℕ} (hN : D.factorization p ≤ N) :
    p ^ ((Nat.card ((S → 𝓞 L) ⧸ H)).factorization p) =
      ∏ 𝔓 ∈ New.finPlacesAbove L p,
        Nat.card ((S → 𝓞 L ⧸ 𝔓.asIdeal ^ (N * 𝔓.asIdeal.ramificationIdx ℤ)) ⧸
          H.toAddSubgroup.map (redModPow S 𝔓 N)) := by
  have hfin_Q : Finite ((S → 𝓞 L) ⧸ H) := finite_quotient_of_pos_nat_smul_le H hD hD_le
  -- Step 1: Let `H_p := H ⊔ p^N • ⊤`. Show `Nat.card ((S → 𝓞 L) ⧸ H_p) = p ^ v_p(Nat.card ((S → 𝓞 L) ⧸ H))`.
  let H_p : AddSubgroup (S → 𝓞 L) :=
    H.toAddSubgroup ⊔ AddSubgroup.map (nsmulAddMonoidHom (p ^ N)) ⊤
  have hmem_Hp (v : S → 𝓞 L) : v ∈ H_p ↔ ∃ h ∈ H, ∃ w : S → 𝓞 L, v = h + ((p : 𝓞 L) ^ N) • w := by
    rw [AddSubgroup.mem_sup]
    constructor
    · rintro ⟨h, hh, _, ⟨w, -, rfl⟩, rfl⟩
      refine ⟨h, hh, w, ?_⟩
      ext τ; simp [nsmul_eq_mul]
    · rintro ⟨h, hh, w, rfl⟩
      refine ⟨h, hh, (p ^ N) • w, ⟨w, trivial, rfl⟩, ?_⟩
      ext τ; simp [nsmul_eq_mul]
  let Q := (S → 𝓞 L) ⧸ H.toAddSubgroup
  have : Finite Q := hfin_Q
  let K : AddSubgroup Q := AddSubgroup.map (nsmulAddMonoidHom (p ^ N)) ⊤
  have hQ_Hp : Nat.card ((S → 𝓞 L) ⧸ H_p) = Nat.card (Q ⧸ K) := by
    let ψ : (S → 𝓞 L) →+ (Q ⧸ K) :=
      (QuotientAddGroup.mk' K).comp (QuotientAddGroup.mk' H.toAddSubgroup)
    have hψ_surj : Function.Surjective ψ :=
      (QuotientAddGroup.mk'_surjective K).comp (QuotientAddGroup.mk'_surjective H.toAddSubgroup)
    have hψ_ker : ψ.ker = H_p := by
      ext v
      rw [AddMonoidHom.mem_ker, hmem_Hp]
      change QuotientAddGroup.mk (QuotientAddGroup.mk v : Q) = (0 : Q ⧸ K) ↔ _
      rw [QuotientAddGroup.eq_zero_iff]
      simp only [K, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and, nsmulAddMonoidHom_apply]
      constructor
      · rintro ⟨q, hq⟩
        obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective H.toAddSubgroup q
        have hsub : v - (p ^ N) • w ∈ H := by
          have h1 : (QuotientAddGroup.mk (v - (p ^ N) • w) : Q) = 0 := by
            rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul]
            change (QuotientAddGroup.mk v : Q) - (p ^ N) • QuotientAddGroup.mk' H.toAddSubgroup w = 0
            rw [hq, sub_self]
          exact (QuotientAddGroup.eq_zero_iff (v - (p ^ N) • w)).1 h1
        refine ⟨v - (p ^ N) • w, hsub, w, ?_⟩
        ext τ; simp [nsmul_eq_mul]
      · rintro ⟨h, hh, w, rfl⟩
        refine ⟨QuotientAddGroup.mk w, ?_⟩
        have h1 : ((p : 𝓞 L) ^ N) • w = (p ^ N) • w := funext fun τ ↦ by simp [nsmul_eq_mul]
        rw [h1, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq]
        have h2 : -((p ^ N) • w) + (h + (p ^ N) • w) = h := by abel
        rw [h2]
        exact hh
    rw [← hψ_ker]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
  have hcard_Hp : Nat.card ((S → 𝓞 L) ⧸ H_p) = p ^ ((Nat.card Q).factorization p) := by
    rw [hQ_Hp]
    have hmul : Nat.card K * Nat.card (Q ⧸ K) = Nat.card Q := by
      have h := AddSubgroup.card_mul_index K
      rwa [AddSubgroup.index_eq_card] at h
    have hK_pos : 0 < Nat.card K := Nat.card_pos
    have hQK_pos : 0 < Nat.card (Q ⧸ K) := Nat.card_pos
    have hQ_pos : 0 < Nat.card Q := Nat.card_pos
    -- Every prime dividing `Nat.card K` divides `m := D / p ^ (D.factorization p)`, so `p ∤ Nat.card K`.
    set a := D.factorization p
    set m := D / p ^ a
    have hD_fac : D = p ^ a * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd D p)).symm
    have hm_not_dvd : ¬p ∣ m := by
      intro hdvd
      have h1 : p ^ (a + 1) ∣ D := by
        rw [pow_succ, hD_fac]
        exact mul_dvd_mul_left _ hdvd
      have h2 := (hp.out.pow_dvd_iff_le_factorization hD.ne').1 h1
      omega
    have hK_not_dvd : ¬p ∣ Nat.card K := by
      intro hpK
      let : Fintype K := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card] at hpK
      obtain ⟨x, hx_ord⟩ := exists_prime_addOrderOf_dvd_card p hpK
      have hx_kill : m • x = 0 := by
        obtain ⟨q, -, hq_eq⟩ := x.2
        obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective H.toAddSubgroup q
        apply Subtype.ext
        change m • (x : Q) = 0
        rw [← hq_eq, nsmulAddMonoidHom_apply, ← mul_nsmul',
          show m * p ^ N = p ^ (N - a) * D by
            rw [hD_fac, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hN, mul_comm],
          mul_nsmul', QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_nsmul]
        have hDw : (QuotientAddGroup.mk (D • w) : Q) = 0 := by
          rw [QuotientAddGroup.eq_zero_iff]
          have h_eq : D • w = (D : 𝓞 L) • w := funext fun τ ↦ by simp [nsmul_eq_mul]
          rw [h_eq]; exact hD_le w
        rw [hDw, smul_zero]
      have hdvd_m : addOrderOf x ∣ m := addOrderOf_dvd_of_nsmul_eq_zero hx_kill
      rw [hx_ord] at hdvd_m
      exact hm_not_dvd hdvd_m
    -- Every prime dividing `Nat.card (Q ⧸ K)` equals `p`, so `Nat.card (Q ⧸ K)` is a power of `p`.
    have hQK_primes : ∀ r : ℕ, r.Prime → r ∣ Nat.card (Q ⧸ K) → r = p := by
      intro r hr hr_dvd
      let : Fact r.Prime := ⟨hr⟩
      let : Fintype (Q ⧸ K) := Fintype.ofFinite (Q ⧸ K)
      rw [Nat.card_eq_fintype_card] at hr_dvd
      obtain ⟨x, hx_ord⟩ := exists_prime_addOrderOf_dvd_card r hr_dvd
      have hx_kill : (p ^ N) • x = 0 := by
        obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective K x
        change (p ^ N) • QuotientAddGroup.mk q = (0 : Q ⧸ K)
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
        exact ⟨q, trivial, rfl⟩
      have hdvd : addOrderOf x ∣ p ^ N := addOrderOf_dvd_of_nsmul_eq_zero hx_kill
      rw [hx_ord] at hdvd
      exact (Nat.prime_dvd_prime_iff_eq hr hp.out).1 (hr.dvd_of_dvd_pow hdvd)
    have hQK_pow : Nat.card (Q ⧸ K) = p ^ ((Nat.card (Q ⧸ K)).factorization p) := by
      set qk := Nat.card (Q ⧸ K)
      set k := qk.factorization p
      set r := qk / p ^ k
      have hfac : p ^ k * r = qk := Nat.mul_div_cancel' (Nat.ordProj_dvd qk p)
      have hr_eq_one : r = 1 := by
        by_contra hne
        obtain ⟨ℓ, hℓ_prime, hℓ_dvd⟩ := Nat.exists_prime_and_dvd hne
        have hℓ_qk : ℓ ∣ qk := hfac ▸ dvd_mul_of_dvd_right hℓ_dvd _
        have hℓ_eq : ℓ = p := hQK_primes ℓ hℓ_prime hℓ_qk
        rw [hℓ_eq] at hℓ_dvd
        have hpow : p ^ (k + 1) ∣ qk := by
          rw [pow_succ, ← hfac]
          exact mul_dvd_mul_left _ hℓ_dvd
        have hle := (hp.out.pow_dvd_iff_le_factorization hQK_pos.ne').1 hpow
        omega
      rw [hr_eq_one, mul_one] at hfac
      exact hfac.symm
    have hfac_eq : (Nat.card Q).factorization p = (Nat.card (Q ⧸ K)).factorization p := by
      rw [← hmul, Nat.factorization_mul hK_pos.ne' hQK_pos.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hK_not_dvd, zero_add]
    rw [hfac_eq, ← hQK_pow]
  -- Step 2: CRT isomorphism `((S → 𝓞 L) ⧸ H_p) ≃ Π 𝔓 ∈ finPlacesAbove L p, ((S → O_{𝔓, N}) ⧸ H_{𝔓, N})`.
  obtain ⟨g, hg⟩ := exists_crt_idempotents_above (K := L) (p := p) N
  let Φ_prod : (S → 𝓞 L) →+
      (∀ 𝔓 : New.finPlacesAbove L p,
        (S → 𝓞 L ⧸ 𝔓.1.asIdeal ^ (N * 𝔓.1.asIdeal.ramificationIdx ℤ)) ⧸
          H.toAddSubgroup.map (redModPow S 𝔓.1 N)) :=
    { toFun := fun v 𝔓 ↦ QuotientAddGroup.mk (redModPow S 𝔓.1 N v)
      map_zero' := funext fun 𝔓 ↦ by simp
      map_add' := fun u v ↦ funext fun 𝔓 ↦ by simp [map_add, QuotientAddGroup.mk_add] }
  have hΦ_surj : Function.Surjective Φ_prod := by
    intro y
    choose w hw using fun 𝔓 : New.finPlacesAbove L p ↦
      QuotientAddGroup.mk'_surjective (H.toAddSubgroup.map (redModPow S 𝔓.1 N)) (y 𝔓)
    choose u hu using fun (𝔓 : New.finPlacesAbove L p) (τ : S) ↦
      Ideal.Quotient.mk_surjective (w 𝔓 τ)
    let v : S → 𝓞 L := fun τ ↦ ∑ 𝔓 ∈ New.finPlacesAbove L p, g 𝔓 *
      (if h𝔓 : 𝔓 ∈ New.finPlacesAbove L p then u ⟨𝔓, h𝔓⟩ τ else 0)
    refine ⟨v, funext fun 𝔓 ↦ ?_⟩
    have hv_eq : redModPow S 𝔓.1 N v = w 𝔓 := by
      ext τ
      change Ideal.Quotient.mk _ (v τ) = w 𝔓 τ
      rw [← hu 𝔓 τ, Ideal.Quotient.eq]
      dsimp only [v]
      rw [← Finset.add_sum_erase _ _ 𝔓.2, dite_eq_left 𝔓.2]
      have hsub : g 𝔓.1 * u 𝔓 τ +
          (∑ x ∈ (New.finPlacesAbove L p).erase 𝔓.1,
            g x * if hx : x ∈ New.finPlacesAbove L p then u ⟨x, hx⟩ τ else 0) - u 𝔓 τ =
          (g 𝔓.1 - 1) * u 𝔓 τ +
          ∑ x ∈ (New.finPlacesAbove L p).erase 𝔓.1,
            g x * if hx : x ∈ New.finPlacesAbove L p then u ⟨x, hx⟩ τ else 0 := by ring
      rw [hsub]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hg 𝔓.1 𝔓.2).1) ?_
      refine Ideal.sum_mem _ fun x hx ↦ ?_
      have hx_ne : 𝔓.1 ≠ x := (Finset.mem_erase.1 hx).1.symm
      have hx_mem : x ∈ New.finPlacesAbove L p := (Finset.mem_erase.1 hx).2
      exact Ideal.mul_mem_right _ _ ((hg x hx_mem).2 𝔓.1 𝔓.2 hx_ne)
    change QuotientAddGroup.mk (redModPow S 𝔓.1 N v) = y 𝔓
    rw [hv_eq]
    exact hw 𝔓
  have hΦ_ker : Φ_prod.ker = H_p := by
    ext v
    rw [AddMonoidHom.mem_ker, hmem_Hp]
    constructor
    · intro hv
      have h_each (𝔓 : New.finPlacesAbove L p) :
          ∃ h ∈ H, redModPow S 𝔓.1 N h = redModPow S 𝔓.1 N v := by
        have h0 := congrFun hv 𝔓
        change QuotientAddGroup.mk (redModPow S 𝔓.1 N v) = 0 at h0
        rw [QuotientAddGroup.eq_zero_iff] at h0
        obtain ⟨h, hh, hheq⟩ := h0
        exact ⟨h, hh, hheq⟩
      choose h hh hheq using h_each
      let h_all : S → 𝓞 L := ∑ 𝔓 ∈ New.finPlacesAbove L p,
        g 𝔓 • (if h𝔓 : 𝔓 ∈ New.finPlacesAbove L p then h ⟨𝔓, h𝔓⟩ else 0)
      have hh_all : h_all ∈ H := H.sum_mem fun 𝔓 h𝔓 ↦ by
        rw [dite_eq_left h𝔓]; exact H.smul_mem _ (hh ⟨𝔓, h𝔓⟩)
      have hdiff_mem (τ : S) : v τ - h_all τ ∈ Ideal.span {((p : 𝓞 L) ^ N)} := by
        rw [mem_span_pow_iff_forall_mem_pow_ramificationIdx]
        intro 𝔓 h𝔓
        have h1 : h_all τ - h ⟨𝔓, h𝔓⟩ τ ∈ 𝔓.asIdeal ^ (N * 𝔓.asIdeal.ramificationIdx ℤ) := by
          have hval : h_all τ = ∑ x ∈ New.finPlacesAbove L p,
              g x * if hx : x ∈ New.finPlacesAbove L p then h ⟨x, hx⟩ τ else 0 := by
            dsimp only [h_all]
            rw [Finset.sum_apply]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [dite_eq_left hx, dite_eq_left hx]
            rfl
          rw [hval, ← Finset.add_sum_erase _ _ h𝔓, dite_eq_left h𝔓]
          have hsub : g 𝔓 * h ⟨𝔓, h𝔓⟩ τ +
              (∑ x ∈ (New.finPlacesAbove L p).erase 𝔓,
                g x * if hx : x ∈ New.finPlacesAbove L p then h ⟨x, hx⟩ τ else 0) - h ⟨𝔓, h𝔓⟩ τ =
              (g 𝔓 - 1) * h ⟨𝔓, h𝔓⟩ τ +
              ∑ x ∈ (New.finPlacesAbove L p).erase 𝔓,
                g x * if hx : x ∈ New.finPlacesAbove L p then h ⟨x, hx⟩ τ else 0 := by ring
          rw [hsub]
          refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hg 𝔓 h𝔓).1) ?_
          refine Ideal.sum_mem _ fun x hx ↦ ?_
          have hx_ne : 𝔓 ≠ x := (Finset.mem_erase.1 hx).1.symm
          have hx_mem : x ∈ New.finPlacesAbove L p := (Finset.mem_erase.1 hx).2
          exact Ideal.mul_mem_right _ _ ((hg x hx_mem).2 𝔓 h𝔓 hx_ne)
        have h2 : v τ - h ⟨𝔓, h𝔓⟩ τ ∈ 𝔓.asIdeal ^ (N * 𝔓.asIdeal.ramificationIdx ℤ) := by
          have := congrFun (hheq ⟨𝔓, h𝔓⟩) τ
          exact Ideal.Quotient.eq.1 this.symm
        have h3 : v τ - h_all τ = (v τ - h ⟨𝔓, h𝔓⟩ τ) - (h_all τ - h ⟨𝔓, h𝔓⟩ τ) := by ring
        rw [h3]
        exact Ideal.sub_mem _ h2 h1
      choose w hw using fun τ ↦ Ideal.mem_span_singleton.1 (hdiff_mem τ)
      refine ⟨h_all, hh_all, w, funext fun τ ↦ ?_⟩
      have h1 := hw τ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination h1
    · rintro ⟨h, hh, w, rfl⟩
      ext 𝔓
      change QuotientAddGroup.mk (redModPow S 𝔓.1 N (h + ((p : 𝓞 L) ^ N) • w)) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨h, hh, ?_⟩
      ext τ
      change Ideal.Quotient.mk _ (h τ) = Ideal.Quotient.mk _ (h τ + (p : 𝓞 L) ^ N * w τ)
      rw [Ideal.Quotient.eq]
      have hsub : h τ - (h τ + (p : 𝓞 L) ^ N * w τ) = -((p : 𝓞 L) ^ N * w τ) := by ring
      rw [hsub]
      refine Submodule.neg_mem _ (Ideal.mul_mem_right _ _ ?_)
      exact (mem_span_pow_iff_forall_mem_pow_ramificationIdx N ((p : 𝓞 L) ^ N)).1
        (Ideal.subset_span rfl) 𝔓.1 𝔓.2
  change p ^ (Nat.card Q).factorization p = _
  rw [← hcard_Hp, ← hΦ_ker]
  have heq := QuotientAddGroup.quotientKerEquivOfSurjective Φ_prod hΦ_surj
  rw [Nat.card_congr heq.toEquiv, Nat.card_pi]
  exact Finset.prod_coe_sort (New.finPlacesAbove L p) (fun 𝔓 ↦
    Nat.card ((S → 𝓞 L ⧸ 𝔓.asIdeal ^ (N * 𝔓.asIdeal.ramificationIdx ℤ)) ⧸
      H.toAddSubgroup.map (redModPow S 𝔓 N)))

/-! ### §2b. Local `𝔓`-Fiber Vandermonde Decomposition & Global Gorenstein Squaring -/

/-- Pullback of a finite place `𝔓` of `L` along an embedding `f : E →+* L` to a finite place of `E`. -/
def placeBelowHom (f : E →+* L) (𝔓 : New.FinPlace L) : New.FinPlace E where
  asIdeal := Ideal.comap (ringOfIntegersHom f) 𝔓.asIdeal
  isPrime := Ideal.comap_isPrime (ringOfIntegersHom f) 𝔓.asIdeal
  ne_bot := by
    intro hbot
    -- `𝔓.asIdeal` contains a nonzero rational prime `p`, whose cast lies in `comap`.
    have hP_ne : 𝔓.asIdeal ≠ ⊥ := 𝔓.ne_bot
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne
    have hspan_ne : Ideal.span ({a} : Set (𝓞 L)) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 ha_ne
    let n : ℕ := (Ideal.span ({a} : Set (𝓞 L))).absNorm
    have hn_ne : n ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 hspan_ne
    have hn_mem : (n : 𝓞 L) ∈ 𝔓.asIdeal := by
      have h1 : (n : 𝓞 L) ∈ Ideal.span {a} := Ideal.absNorm_mem _
      have h2 : Ideal.span {a} ≤ 𝔓.asIdeal := (Ideal.span_singleton_le_iff_mem 𝔓.asIdeal).2 ha_mem
      exact h2 h1
    have hn_comap : (n : 𝓞 E) ∈ Ideal.comap (ringOfIntegersHom f) 𝔓.asIdeal := by
      show ringOfIntegersHom f (n : 𝓞 E) ∈ 𝔓.asIdeal
      rwa [map_natCast]
    rw [hbot, Ideal.mem_bot] at hn_comap
    exact hn_ne (Nat.cast_eq_zero.1 hn_comap)

lemma placeBelowHom_mem_finPlacesAbove (f : E →+* L) {p : ℕ} [hp : Fact p.Prime]
    {𝔓 : New.FinPlace L} (h𝔓 : 𝔓 ∈ New.finPlacesAbove L p) :
    placeBelowHom f 𝔓 ∈ New.finPlacesAbove E p := by
  rw [New.mem_finPlacesAbove_iff hp.out] at h𝔓 ⊢
  show ringOfIntegersHom f (p : 𝓞 E) ∈ 𝔓.asIdeal
  rwa [map_natCast]

lemma map_mem_pow_of_mem_placeBelowHom_pow (f : E →+* L) (𝔓 : New.FinPlace L) :
    ∀ {M : ℕ} {x : 𝓞 E}, x ∈ (placeBelowHom f 𝔓).asIdeal ^ M →
      ringOfIntegersHom f x ∈ 𝔓.asIdeal ^ M
  | 0, _, _ => by simp
  | M + 1, x, hx => by
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) (fun a b ha hb ↦ ?_)
    · rw [map_mul]
      exact Ideal.mul_mem_mul (map_mem_pow_of_mem_placeBelowHom_pow f 𝔓 ha) hb
    · rw [map_add]
      exact Ideal.add_mem _ ha hb

/-- The fiber of `τ : S` whose pullback `placeBelowHom (Φ_L τ) 𝔓` equals `q`. -/
def placeFiber (Φ_L : S → (E →+* L)) (𝔓 : New.FinPlace L) (q : New.FinPlace E) : Finset S :=
  Finset.univ.filter fun τ : S ↦ placeBelowHom (Φ_L τ) 𝔓 = q

/-- On every fiber `placeFiber Φ_L 𝔓 q`, a local monogenic generator `α` at `q` separates all
distinct embeddings `τ₁ ≠ τ₂` in the fiber. -/
lemma injOn_ringOfIntegersHom_of_local_monogenic
    {Φ_L : S → (E →+* L)} (hΦ_inj : Function.Injective Φ_L)
    {𝔓 : New.FinPlace L} {q : New.FinPlace E}
    {α : 𝓞 E}
    (hα_span : ∀ (N : ℕ) (x : 𝓞 E),
      ∃ c : Fin q.localDeg → ℤ,
        x - ∑ j : Fin q.localDeg, c j • α ^ (j : ℕ) ∈
          q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ))
    {τ₁ τ₂ : S} (hτ₁ : τ₁ ∈ placeFiber Φ_L 𝔓 q) (hτ₂ : τ₂ ∈ placeFiber Φ_L 𝔓 q)
    (heq : ringOfIntegersHom (Φ_L τ₁) α = ringOfIntegersHom (Φ_L τ₂) α) :
    τ₁ = τ₂ := by
  by_contra hne
  have hhom_ne : Φ_L τ₁ ≠ Φ_L τ₂ := fun h ↦ hne (hΦ_inj h)
  have hex_x : ∃ x : 𝓞 E, ringOfIntegersHom (Φ_L τ₁) x ≠ ringOfIntegersHom (Φ_L τ₂) x := by
    by_contra hall
    push Not at hall
    apply hhom_ne
    ext z
    obtain ⟨⟨b, ⟨a, ha_nz⟩⟩, hdiv⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E)) z
    have ha_ne : (a : E) ≠ 0 := by
      intro h0
      exact mem_nonZeroDivisors_iff_ne_zero.1 ha_nz (RingOfIntegers.ext h0)
    have h1 := congrArg (algebraMap (𝓞 L) L) (hall a)
    have h2 := congrArg (algebraMap (𝓞 L) L) (hall b)
    change Φ_L τ₁ (a : E) = Φ_L τ₂ (a : E) at h1
    change Φ_L τ₁ (b : E) = Φ_L τ₂ (b : E) at h2
    have hdiv1 := congrArg (Φ_L τ₁) hdiv
    have hdiv2 := congrArg (Φ_L τ₂) hdiv
    simp only [map_mul] at hdiv1 hdiv2
    have hmul : Φ_L τ₁ z * Φ_L τ₁ (a : E) = Φ_L τ₂ z * Φ_L τ₁ (a : E) := by
      rw [hdiv1, h2, ← hdiv2, h1]
    exact mul_right_cancel₀ ((map_ne_zero (Φ_L τ₁)).2 ha_ne) hmul
  obtain ⟨x, hx_ne⟩ := hex_x
  set diff : 𝓞 L := ringOfIntegersHom (Φ_L τ₁) x - ringOfIntegersHom (Φ_L τ₂) x
  have hdiff_ne : diff ≠ 0 := sub_ne_zero.2 hx_ne
  set M : ℕ := placeVal 𝔓 diff + 1
  obtain ⟨c, hc⟩ := hα_span M x
  have he_pos : 1 ≤ q.asIdeal.ramificationIdx ℤ := q.asIdeal.ramificationIdx_pos ℤ
  have hc_M : x - ∑ j : Fin q.localDeg, c j • α ^ (j : ℕ) ∈ q.asIdeal ^ M :=
    Ideal.pow_le_pow_right (Nat.le_mul_of_pos_right M he_pos) hc
  have hq1 : placeBelowHom (Φ_L τ₁) 𝔓 = q := (Finset.mem_filter.1 hτ₁).2
  have hq2 : placeBelowHom (Φ_L τ₂) 𝔓 = q := (Finset.mem_filter.1 hτ₂).2
  have hm1 : ringOfIntegersHom (Φ_L τ₁) (x - ∑ j : Fin q.localDeg, c j • α ^ (j : ℕ)) ∈ 𝔓.asIdeal ^ M :=
    map_mem_pow_of_mem_placeBelowHom_pow (Φ_L τ₁) 𝔓 (hq1.symm ▸ hc_M)
  have hm2 : ringOfIntegersHom (Φ_L τ₂) (x - ∑ j : Fin q.localDeg, c j • α ^ (j : ℕ)) ∈ 𝔓.asIdeal ^ M :=
    map_mem_pow_of_mem_placeBelowHom_pow (Φ_L τ₂) 𝔓 (hq2.symm ▸ hc_M)
  have hsum_eq : ringOfIntegersHom (Φ_L τ₁) (∑ j : Fin q.localDeg, c j • α ^ (j : ℕ)) =
      ringOfIntegersHom (Φ_L τ₂) (∑ j : Fin q.localDeg, c j • α ^ (j : ℕ)) := by
    simp only [map_sum, map_zsmul, map_pow, heq]
  have hdiff_eq : diff =
      ringOfIntegersHom (Φ_L τ₁) (x - ∑ j : Fin q.localDeg, c j • α ^ (j : ℕ)) -
      ringOfIntegersHom (Φ_L τ₂) (x - ∑ j : Fin q.localDeg, c j • α ^ (j : ℕ)) := by
    dsimp only [diff]
    rw [map_sub, map_sub, hsum_eq]
    ring
  have hdiff_mem : diff ∈ 𝔓.asIdeal ^ M := hdiff_eq ▸ (𝔓.asIdeal ^ M).sub_mem hm1 hm2
  have hle := (mem_pow_iff_le_placeVal 𝔓 hdiff_ne M).1 hdiff_mem
  omega

omit [Fintype S] [DecidableEq S] [Field E] [NumberField E] [NumberField L] in
/-- Cayley–Hamilton power reduction: for any `x : Fin m → 𝓞 L`, every power vector
`(fun i ↦ π ((x i) ^ n))` lies in the Vandermonde column span modulo `I`. -/
lemma pow_mem_range_vandermonde_mod {m : ℕ} (I : Ideal (𝓞 L)) (x : Fin m → 𝓞 L) (n : ℕ) :
    (fun i : Fin m ↦ Ideal.Quotient.mk I ((x i) ^ n)) ∈
      LinearMap.range ((vandermondeMat x).map (Ideal.Quotient.mk I)).mulVecLin := by
  cases m with
  | zero =>
    refine ⟨Fin.elim0, funext fun i ↦ Fin.elim0 i⟩
  | succ k =>
    let P : (𝓞 L)[X] := ∏ i : Fin (k + 1), (X - C (x i))
    have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hP_deg : P.natDegree = k + 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp
    have hP_eval (i : Fin (k + 1)) : P.eval (x i) = 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    let R : (𝓞 L)[X] := (X ^ n) %ₘ P
    have hR_deg : R.natDegree < k + 1 := by
      by_cases hR0 : R = 0
      · rw [hR0, Polynomial.natDegree_zero]; exact Nat.succ_pos k
      · have h1 := Polynomial.degree_modByMonic_lt (X ^ n : (𝓞 L)[X]) hP_monic
        rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hP_monic.ne_zero,
          hP_deg] at h1
        exact WithBot.coe_lt_coe.1 h1
    have hR_eval (i : Fin (k + 1)) : R.eval (x i) = (x i) ^ n := by
      have hdiv := Polynomial.modByMonic_add_div (X ^ n : (𝓞 L)[X]) P
      have hev := congrArg (Polynomial.eval (x i)) hdiv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hP_eval i, zero_mul, add_zero,
        Polynomial.eval_pow, Polynomial.eval_X] at hev
      exact hev
    refine ⟨fun j ↦ Ideal.Quotient.mk I (R.coeff (j : ℕ)), funext fun i ↦ ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      vandermondeMat, Matrix.of_apply]
    have hsum : (∑ j : Fin (k + 1), Ideal.Quotient.mk I ((x i) ^ (j : ℕ)) *
          Ideal.Quotient.mk I (R.coeff (j : ℕ))) =
        Ideal.Quotient.mk I (R.eval (x i)) := by
      rw [Polynomial.eval_eq_sum_range' hR_deg,
        ← Fin.sum_univ_eq_sum_range (fun j ↦ R.coeff j * (x i) ^ j), map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_comm]
    rw [hsum, hR_eval i]

/-- **Exact local `𝔓`-decomposition of `cyclicIntLattice Φ_L` and `eigenlineIntSubmodule Φ_L`:**
under the partition of `S` into fibers `placeFiber Φ_L 𝔓 q` (`q ∈ finPlacesAbove E p`),
`cyclicIntLattice Φ_L` modulo `𝔓^(N * e_𝔓)` splits as the direct product of the Vandermonde
images on each fiber, and when `N` is large enough (`D.factorization p ≤ N` and `M ≥ max_k ∑_{j ≠ k}`),
`eigenlineIntSubmodule Φ_L` modulo `𝔓^(N * e_𝔓)` splits as the direct product of the Vandermonde
eigenline submodules on each fiber! -/
theorem card_quotient_cyclicIntLattice_and_eigenline_mod_place
    {Φ_L : S → (E →+* L)} (hΦ_inj : Function.Injective Φ_L)
    {D : ℕ} (hD : 0 < D) (hD_le : ∀ v : S → 𝓞 L, (D : 𝓞 L) • v ∈ eigenlineIntSubmodule Φ_L)
    {p : ℕ} [hp : Fact p.Prime] {𝔓 : New.FinPlace L} (h𝔓 : 𝔓 ∈ New.finPlacesAbove L p)
    (α : New.FinPlace E → 𝓞 E)
    (hα_span : ∀ q ∈ New.finPlacesAbove E p, ∀ (K : ℕ) (x : 𝓞 E),
      ∃ c : Fin q.localDeg → ℤ,
        x - ∑ j : Fin q.localDeg, c j • (α q) ^ (j : ℕ) ∈
          q.asIdeal ^ (K * q.asIdeal.ramificationIdx ℤ))
    {N : ℕ} (hN_D : D.factorization p ≤ N)
    (hN_vdm : ∀ q ∈ New.finPlacesAbove E p, ∀ τ ∈ placeFiber Φ_L 𝔓 q,
      ∑ τ' ∈ (placeFiber Φ_L 𝔓 q).erase τ,
        placeVal 𝔓 (ringOfIntegersHom (Φ_L τ) (α q) - ringOfIntegersHom (Φ_L τ') (α q)) ≤
        N * 𝔓.asIdeal.ramificationIdx ℤ)
    (hN_sum : ∀ q ∈ New.finPlacesAbove E p,
      ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q, ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
        placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q)) ≤
        2 * (N * 𝔓.asIdeal.ramificationIdx ℤ)) :
    (Nat.card ((S → 𝓞 L ⧸ 𝔓.asIdeal ^ (N * 𝔓.asIdeal.ramificationIdx ℤ)) ⧸
        (cyclicIntLattice Φ_L).toAddSubgroup.map (redModPow S 𝔓 N))) ^ 2 =
      (Ideal.absNorm 𝔓.asIdeal) ^
        (∑ q ∈ New.finPlacesAbove E p, ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q,
          ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
            placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q))) ∧
    Nat.card ((S → 𝓞 L ⧸ 𝔓.asIdeal ^ (N * 𝔓.asIdeal.ramificationIdx ℤ)) ⧸
        (eigenlineIntSubmodule Φ_L).toAddSubgroup.map (redModPow S 𝔓 N)) =
      (Ideal.absNorm 𝔓.asIdeal) ^
        (∑ q ∈ New.finPlacesAbove E p, ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q,
          ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
            placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q))) := by
  set M : ℕ := N * 𝔓.asIdeal.ramificationIdx ℤ
  set I : Ideal (𝓞 L) := 𝔓.asIdeal ^ M
  set π : 𝓞 L →+* 𝓞 L ⧸ I := Ideal.Quotient.mk I
  -- Order each fiber `placeFiber Φ_L 𝔓 q` by `e_q : Fin m_q ≃ placeFiber Φ_L 𝔓 q`.
  let m_q (q : New.finPlacesAbove E p) : ℕ := (placeFiber Φ_L 𝔓 q.1).card
  let e_q (q : New.finPlacesAbove E p) : Fin (m_q q) ≃ placeFiber Φ_L 𝔓 q.1 :=
    Fintype.equivOfCardEq (by simp [m_q])
  let x_q (q : New.finPlacesAbove E p) : Fin (m_q q) → 𝓞 L :=
    fun i ↦ ringOfIntegersHom (Φ_L (e_q q i).1) (α q.1)
  have hx_inj (q : New.finPlacesAbove E p) : Function.Injective (x_q q) := by
    intro i j hij
    exact (e_q q).injective (Subtype.ext (injOn_ringOfIntegersHom_of_local_monogenic hΦ_inj
      (hα_span q.1 q.2) (e_q q i).2 (e_q q j).2 hij))
  -- Partition `S` into `Π q : finPlacesAbove E p, (Fin (m_q q) → 𝓞 L ⧸ I)` via additive equiv `splitEquiv`.
  let splitEquiv : (S → 𝓞 L ⧸ I) ≃+ (∀ q : New.finPlacesAbove E p, Fin (m_q q) → 𝓞 L ⧸ I) :=
    { toFun := fun v q i ↦ v (e_q q i).1
      invFun := fun w τ ↦
        let q : New.finPlacesAbove E p :=
          ⟨placeBelowHom (Φ_L τ) 𝔓, placeBelowHom_mem_finPlacesAbove (Φ_L τ) h𝔓⟩
        w q ((e_q q).symm ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ τ, rfl⟩⟩)
      map_add' := fun _ _ ↦ rfl
      left_inv := fun v ↦ funext fun τ ↦ by
        let q : New.finPlacesAbove E p :=
          ⟨placeBelowHom (Φ_L τ) 𝔓, placeBelowHom_mem_finPlacesAbove (Φ_L τ) h𝔓⟩
        change v (e_q q ((e_q q).symm ⟨τ, _⟩)).1 = v τ
        rw [Equiv.apply_symm_apply]
      right_inv := fun w ↦ funext fun q ↦ funext fun i ↦ by
        have hq_eq : placeBelowHom (Φ_L (e_q q i).1) 𝔓 = q.1 := (Finset.mem_filter.1 (e_q q i).2).2
        have hdep : ∀ (q₁ q₂ : New.finPlacesAbove E p) (hq : q₁ = q₂)
            (i₁ : Fin (m_q q₁)) (i₂ : Fin (m_q q₂)),
            (e_q q₁ i₁).1 = (e_q q₂ i₂).1 → w q₁ i₁ = w q₂ i₂ := by
          rintro q₁ _ rfl i₁ i₂ h
          rw [(e_q q₁).injective (Subtype.ext h)]
        refine hdep _ q (Subtype.ext hq_eq) _ i ?_
        exact congrArg Subtype.val ((e_q _).apply_symm_apply ⟨(e_q q i).1, _⟩) }
  -- Local Vandermonde submodule and eigenline submodule on each fiber `q`.
  let V_q (q : New.finPlacesAbove E p) : Submodule (𝓞 L ⧸ I) (Fin (m_q q) → 𝓞 L ⧸ I) :=
    LinearMap.range ((vandermondeMat (x_q q)).map π).mulVecLin
  let E_q (q : New.finPlacesAbove E p) : Submodule (𝓞 L ⧸ I) (Fin (m_q q) → 𝓞 L ⧸ I) :=
    { carrier := { w | ∀ i : Fin (m_q q), Pi.single i (w i) ∈ V_q q }
      zero_mem' := fun i ↦ by simp
      add_mem' := fun {u v} hu hv i ↦ by
        simpa only [Pi.add_apply, Pi.single_add] using (V_q q).add_mem (hu i) (hv i)
      smul_mem' := fun c {v} hv i ↦ by
        simpa only [Pi.smul_apply, Pi.single_smul] using (V_q q).smul_mem c (hv i) }
  -- Step 1: Identify `splitEquiv '' (cyclicIntLattice Φ_L)_{𝔓, N}` with `Π q, V_q q`.
  obtain ⟨gE, hgE⟩ := exists_crt_idempotents_above (K := E) (p := p) M
  have hcyc_iff (v : S → 𝓞 L ⧸ I) :
      v ∈ (cyclicIntLattice Φ_L).toAddSubgroup.map (redModPow S 𝔓 N) ↔
        ∀ q : New.finPlacesAbove E p, splitEquiv v q ∈ V_q q := by
    constructor
    · rintro ⟨u, hu, rfl⟩ q
      refine Submodule.span_induction
        (p := fun u _ ↦ splitEquiv (redModPow S 𝔓 N u) q ∈ V_q q) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨y, rfl⟩
        obtain ⟨c, hc⟩ := hα_span q.1 q.2 M y
        have hc_M : y - ∑ j : Fin q.1.localDeg, c j • (α q.1) ^ (j : ℕ) ∈ q.1.asIdeal ^ M :=
          Ideal.pow_le_pow_right (Nat.le_mul_of_pos_right M (q.1.asIdeal.ramificationIdx_pos ℤ)) hc
        have hvec_eq : splitEquiv (redModPow S 𝔓 N (fun τ ↦ ringOfIntegersHom (Φ_L τ) y)) q =
            ∑ j : Fin q.1.localDeg, (c j : 𝓞 L ⧸ I) • (fun i : Fin (m_q q) ↦ π ((x_q q i) ^ (j : ℕ))) := by
          ext i
          have hqi : placeBelowHom (Φ_L (e_q q i).1) 𝔓 = q.1 := (Finset.mem_filter.1 (e_q q i).2).2
          have hmem : ringOfIntegersHom (Φ_L (e_q q i).1)
              (y - ∑ j : Fin q.1.localDeg, c j • (α q.1) ^ (j : ℕ)) ∈ I :=
            map_mem_pow_of_mem_placeBelowHom_pow (Φ_L (e_q q i).1) 𝔓 (hqi.symm ▸ hc_M)
          have h0 : π (ringOfIntegersHom (Φ_L (e_q q i).1) y) =
              π (ringOfIntegersHom (Φ_L (e_q q i).1)
                (∑ j : Fin q.1.localDeg, c j • (α q.1) ^ (j : ℕ))) :=
            Ideal.Quotient.eq.2 (by rwa [← map_sub])
          change π (ringOfIntegersHom (Φ_L (e_q q i).1) y) = _
          rw [h0, map_sum, map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, map_mul, map_intCast, map_pow, x_q]
        rw [hvec_eq]
        exact (V_q q).sum_mem fun j _ ↦ (V_q q).smul_mem _ (pow_mem_range_vandermonde_mod I (x_q q) j)
      · simp
      · intro a b _ _ ha hb
        rw [map_add, map_add]
        exact (V_q q).add_mem ha hb
      · intro r a _ ha
        have hsmul : splitEquiv (redModPow S 𝔓 N (r • a)) q =
            π r • splitEquiv (redModPow S 𝔓 N a) q := by
          ext i; exact map_mul π r (a (e_q q i).1)
        rw [hsmul]
        exact (V_q q).smul_mem (π r) ha
    · intro hv
      -- For each `q`, write `splitEquiv v q = V_q * c_q` and lift using CRT idempotents `gE q`.
      have h_lift (q : New.finPlacesAbove E p) :
          ∃ u ∈ cyclicIntLattice Φ_L,
            splitEquiv (redModPow S 𝔓 N u) q = splitEquiv v q ∧
            ∀ q' : New.finPlacesAbove E p, q' ≠ q → splitEquiv (redModPow S 𝔓 N u) q' = 0 := by
        obtain ⟨cq, hcq⟩ := hv q
        choose bq hbq using fun j : Fin (m_q q) ↦ Ideal.Quotient.mk_surjective (cq j)
        let u : S → 𝓞 L := ∑ j : Fin (m_q q),
          bq j • (fun τ : S ↦ ringOfIntegersHom (Φ_L τ) (gE q.1 * (α q.1) ^ (j : ℕ)))
        refine ⟨u, (cyclicIntLattice Φ_L).sum_mem fun j _ ↦
          (cyclicIntLattice Φ_L).smul_mem _ (Submodule.subset_span ⟨gE q.1 * (α q.1) ^ (j : ℕ), rfl⟩),
          ?_, ?_⟩
        · ext i
          have hqi : placeBelowHom (Φ_L (e_q q i).1) 𝔓 = q.1 := (Finset.mem_filter.1 (e_q q i).2).2
          have hg1 : π (ringOfIntegersHom (Φ_L (e_q q i).1) (gE q.1)) = 1 := by
            rw [← map_one π, Ideal.Quotient.eq]
            have h1 := Ideal.pow_le_pow_right
              (Nat.le_mul_of_pos_right M (q.1.asIdeal.ramificationIdx_pos ℤ)) (hgE q.1 q.2).1
            have h2 := map_mem_pow_of_mem_placeBelowHom_pow (Φ_L (e_q q i).1) 𝔓 (hqi.symm ▸ h1)
            rw [hqi, map_sub, map_one] at h2
            exact h2
          have hlhs : splitEquiv (redModPow S 𝔓 N u) q i =
              (((vandermondeMat (x_q q)).map π) *ᵥ cq) i := by
            change π (u (e_q q i).1) = _
            dsimp only [u]
            rw [Finset.sum_apply, map_sum]
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, vandermondeMat, Matrix.of_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, hg1, one_mul, x_q]
            rw [show π (bq j) = cq j from hbq j, mul_comm]
          rw [hlhs]
          exact congrFun hcq i
        · intro q' hq'ne
          ext i
          have hqi : placeBelowHom (Φ_L (e_q q' i).1) 𝔓 = q'.1 := (Finset.mem_filter.1 (e_q q' i).2).2
          have hne_val : q'.1 ≠ q.1 := fun h ↦ hq'ne (Subtype.ext h)
          have hg0 : π (ringOfIntegersHom (Φ_L (e_q q' i).1) (gE q.1)) = 0 := by
            rw [Ideal.Quotient.eq_zero_iff_mem]
            have h1 := Ideal.pow_le_pow_right
              (Nat.le_mul_of_pos_right M (q'.1.asIdeal.ramificationIdx_pos ℤ))
              ((hgE q.1 q.2).2 q'.1 q'.2 hne_val)
            exact map_mem_pow_of_mem_placeBelowHom_pow (Φ_L (e_q q' i).1) 𝔓 (hqi.symm ▸ h1)
          change π (u (e_q q' i).1) = 0
          dsimp only [u]
          rw [Finset.sum_apply, map_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, hg0, zero_mul, mul_zero]
      choose u hu hu_eq hu_zero using h_lift
      refine ⟨∑ q : New.finPlacesAbove E p, u q,
        (cyclicIntLattice Φ_L).sum_mem fun q _ ↦ hu q, ?_⟩
      apply splitEquiv.injective
      ext q i
      rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
      rw [Finset.sum_eq_single q (fun q' _ hne ↦ by rw [hu_zero q' q hne.symm]; rfl)
        (fun h ↦ absurd (Finset.mem_univ q) h), hu_eq q]
  -- Step 2: Identify `splitEquiv '' (eigenlineIntSubmodule Φ_L)_{𝔓, N}` with `Π q, E_q q`.
  obtain ⟨gL, hgL⟩ := exists_crt_idempotents_above (K := L) (p := p) N
  have heig_iff (v : S → 𝓞 L ⧸ I) :
      v ∈ (eigenlineIntSubmodule Φ_L).toAddSubgroup.map (redModPow S 𝔓 N) ↔
        ∀ q : New.finPlacesAbove E p, splitEquiv v q ∈ E_q q := by
    constructor
    · rintro ⟨u, hu, rfl⟩ q i
      have hsingle : Pi.single (e_q q i).1 (u (e_q q i).1) ∈ cyclicIntLattice Φ_L := hu (e_q q i).1
      have hmem : redModPow S 𝔓 N (Pi.single (e_q q i).1 (u (e_q q i).1)) ∈
          (cyclicIntLattice Φ_L).toAddSubgroup.map (redModPow S 𝔓 N) :=
        ⟨_, hsingle, rfl⟩
      have hq := (hcyc_iff _).1 hmem q
      have hpeq : splitEquiv (redModPow S 𝔓 N (Pi.single (e_q q i).1 (u (e_q q i).1))) q =
          Pi.single i (splitEquiv (redModPow S 𝔓 N u) q i) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [splitEquiv, redModPow]
        · have hne : (e_q q j).1 ≠ (e_q q i).1 := fun h ↦ hji ((e_q q).injective (Subtype.ext h))
          simp [splitEquiv, redModPow, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]
      rwa [← hpeq]
    · intro hv
      -- Lift `v` to `v₀ : S → 𝓞 L`. For each `τ : S`, `Pi.single τ (π (v₀ τ)) ∈ (cyclicIntLattice Φ_L)_{𝔓, N}`.
      choose v₀ hv₀ using fun τ : S ↦ Ideal.Quotient.mk_surjective (v τ)
      have hv_red : redModPow S 𝔓 N v₀ = v := funext hv₀
      have hsingle_mod (τ : S) :
          ∃ w ∈ cyclicIntLattice Φ_L, redModPow S 𝔓 N w = Pi.single τ (v τ) := by
        have hmem_cyc : (Pi.single τ (v τ) : S → 𝓞 L ⧸ I) ∈
            (cyclicIntLattice Φ_L).toAddSubgroup.map (redModPow S 𝔓 N) := by
          rw [hcyc_iff]
          intro q
          by_cases hτ : placeBelowHom (Φ_L τ) 𝔓 = q.1
          · let i : Fin (m_q q) := (e_q q).symm ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ τ, hτ⟩⟩
            have hi_eq : (e_q q i).1 = τ := congrArg Subtype.val ((e_q q).apply_symm_apply _)
            have hpeq : splitEquiv (Pi.single τ (v τ)) q = Pi.single i (splitEquiv v q i) := by
              ext j
              by_cases hji : j = i
              · subst hji; simp [splitEquiv, hi_eq]
              · have hne : (e_q q j).1 ≠ τ := fun h ↦ hji ((e_q q).injective (Subtype.ext (h.trans hi_eq.symm)))
                simp [splitEquiv, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]
            rw [hpeq]
            exact hv q i
          · have hzero : splitEquiv (Pi.single τ (v τ)) q = 0 := by
              ext j
              have hne : (e_q q j).1 ≠ τ := fun h ↦ hτ (h ▸ (Finset.mem_filter.1 (e_q q j).2).2)
              simp [splitEquiv, Pi.single_eq_of_ne hne]
            rw [hzero]
            exact (V_q q).zero_mem
        exact hmem_cyc
      choose w hw hw_eq using hsingle_mod
      -- Clear off-`𝔓` primes using `gL 𝔓` and `m := D / p ^ (D.factorization p)` (`p ∤ m`).
      set a := D.factorization p
      set m := D / p ^ a
      have hD_fac : D = p ^ a * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd D p)).symm
      have hm_not_dvd : ¬p ∣ m := by
        intro hdvd
        have h1 : p ^ (a + 1) ∣ D := by rw [pow_succ, hD_fac]; exact mul_dvd_mul_left _ hdvd
        have h2 := (hp.out.pow_dvd_iff_le_factorization hD.ne').1 h1
        omega
      have hm_cop : Nat.Coprime m p := (hp.out.coprime_iff_not_dvd.2 hm_not_dvd).symm
      -- Find `r : ℤ` such that `r * m ≡ 1 mod p^N` (hence mod `I = 𝔓^(N * e_𝔓)`).
      have hcop_pow : Nat.Coprime m (p ^ N) := hm_cop.pow_right N
      have hbez : (m : ℤ) * Nat.gcdA m (p ^ N) + ((p ^ N : ℕ) : ℤ) * Nat.gcdB m (p ^ N) = 1 := by
        have h := Nat.gcd_eq_gcd_ab m (p ^ N)
        rw [hcop_pow.gcd_eq_one, Nat.cast_one] at h
        exact h.symm
      let r : 𝓞 L := (Nat.gcdA m (p ^ N) : 𝓞 L)
      have hrm_one : π (r * (m : 𝓞 L)) = 1 := by
        rw [← map_one π, Ideal.Quotient.eq]
        have h_id : r * (m : 𝓞 L) - 1 = -(((p : 𝓞 L) ^ N) * (Nat.gcdB m (p ^ N) : 𝓞 L)) := by
          have h1 := congrArg (Int.castRingHom (𝓞 L)) hbez
          simp only [map_add, map_mul, map_natCast, map_one, Int.coe_castRingHom] at h1
          push_cast at h1
          dsimp only [r]
          linear_combination h1
        rw [h_id]
        refine Submodule.neg_mem _ (Ideal.mul_mem_right _ _ ?_)
        exact (mem_span_pow_iff_forall_mem_pow_ramificationIdx N ((p : 𝓞 L) ^ N)).1
          (Ideal.subset_span rfl) 𝔓 h𝔓
      have hgL_one : π (gL 𝔓) = 1 := by
        rw [← map_one π, Ideal.Quotient.eq]
        exact (hgL 𝔓 h𝔓).1
      -- Show `u := (r * m * gL 𝔓) • v₀ ∈ eigenlineIntSubmodule Φ_L` and `redModPow u = v`.
      let u : S → 𝓞 L := (r * (m : 𝓞 L) * gL 𝔓) • v₀
      refine ⟨u, fun τ ↦ ?_, ?_⟩
      · have hdiff_div (σ : S) :
            (Pi.single τ (gL 𝔓 * v₀ τ) : S → 𝓞 L) σ - (gL 𝔓 • w τ) σ ∈ Ideal.span {((p : 𝓞 L) ^ N)} := by
          rw [mem_span_pow_iff_forall_mem_pow_ramificationIdx]
          intro 𝔓' h𝔓'
          by_cases hEq : 𝔓' = 𝔓
          · subst hEq
            have h1 : gL 𝔓' * ((Pi.single τ (v₀ τ) : S → 𝓞 L) σ - w τ σ) ∈
                𝔓'.asIdeal ^ (N * 𝔓'.asIdeal.ramificationIdx ℤ) := by
              refine Ideal.mul_mem_left _ _ ?_
              rw [← Ideal.Quotient.eq]
              have h2 := congrFun (hw_eq τ) σ
              change Ideal.Quotient.mk _ (w τ σ) = (Pi.single τ (v τ) : S → 𝓞 L ⧸ I) σ at h2
              rw [h2]
              by_cases hστ : σ = τ
              · subst hστ
                simp only [Pi.single_eq_same]
                exact hv₀ σ
              · simp [Pi.single_eq_of_ne hστ]
            have h_eq_c : (Pi.single τ (gL 𝔓' * v₀ τ) : S → 𝓞 L) σ - (gL 𝔓' • w τ) σ =
                gL 𝔓' * ((Pi.single τ (v₀ τ) : S → 𝓞 L) σ - w τ σ) := by
              by_cases hστ : σ = τ
              · subst hστ; simp [mul_sub]
              · simp [Pi.single_eq_of_ne hστ]
            rwa [h_eq_c]
          · have hg_mem : gL 𝔓 ∈ 𝔓'.asIdeal ^ (N * 𝔓'.asIdeal.ramificationIdx ℤ) :=
              (hgL 𝔓 h𝔓).2 𝔓' h𝔓' hEq
            have h_eq_c : (Pi.single τ (gL 𝔓 * v₀ τ) : S → 𝓞 L) σ - (gL 𝔓 • w τ) σ =
                gL 𝔓 * ((Pi.single τ (v₀ τ) : S → 𝓞 L) σ - w τ σ) := by
              by_cases hστ : σ = τ
              · subst hστ; simp [mul_sub]
              · simp [Pi.single_eq_of_ne hστ]
            rw [h_eq_c]
            exact Ideal.mul_mem_right _ _ hg_mem
        choose y hy using fun σ ↦ Ideal.mem_span_singleton.1 (hdiff_div σ)
        have hsub_eq : Pi.single τ (gL 𝔓 * v₀ τ) - gL 𝔓 • w τ = ((p : 𝓞 L) ^ N) • y :=
          funext fun σ ↦ hy σ
        have hm_mul : (m : 𝓞 L) • (Pi.single τ (gL 𝔓 * v₀ τ) - gL 𝔓 • w τ) ∈ cyclicIntLattice Φ_L := by
          rw [hsub_eq, smul_smul,
            show (m : 𝓞 L) * (p : 𝓞 L) ^ N = (p : 𝓞 L) ^ (N - a) * (D : 𝓞 L) by
              have hnat : m * p ^ N = p ^ (N - a) * D := by
                rw [hD_fac, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hN_D, mul_comm]
              exact_mod_cast hnat,
            ← smul_smul]
          exact (cyclicIntLattice Φ_L).smul_mem _ (eigenlineIntSubmodule_le Φ_L (hD_le y))
        have hmg : Pi.single τ ((m : 𝓞 L) * (gL 𝔓 * v₀ τ)) ∈ cyclicIntLattice Φ_L := by
          have hadd := (cyclicIntLattice Φ_L).add_mem hm_mul
            ((cyclicIntLattice Φ_L).smul_mem ((m : 𝓞 L) * gL 𝔓) (hw τ))
          have h_id : (m : 𝓞 L) • (Pi.single τ (gL 𝔓 * v₀ τ) - gL 𝔓 • w τ) +
              ((m : 𝓞 L) * gL 𝔓) • w τ = Pi.single τ ((m : 𝓞 L) * (gL 𝔓 * v₀ τ)) := by
            ext σ
            by_cases hστ : σ = τ
            · subst hστ; simp; ring
            · simp [Pi.single_eq_of_ne hστ]; ring
          rwa [h_id] at hadd
        have hr_mem := (cyclicIntLattice Φ_L).smul_mem r hmg
        have h_id2 : r • Pi.single τ ((m : 𝓞 L) * (gL 𝔓 * v₀ τ)) = Pi.single τ (u τ) := by
          ext σ
          by_cases hστ : σ = τ
          · subst hστ; simp [u]; ring
          · simp [Pi.single_eq_of_ne hστ]
        rwa [h_id2] at hr_mem
      · ext τ
        change π (u τ) = v τ
        dsimp only [u]
        simp only [Pi.smul_apply, smul_eq_mul, map_mul]
        rw [← map_mul π r, hrm_one, one_mul, hgL_one, one_mul, hv₀ τ]
  -- Step 3: Compute cardinalities via `splitEquiv` + product over `q ∈ finPlacesAbove E p`!
  let q_cyc : (S → 𝓞 L ⧸ I) →+ (∀ q : New.finPlacesAbove E p, (Fin (m_q q) → 𝓞 L ⧸ I) ⧸ V_q q) :=
    { toFun := fun v q ↦ QuotientAddGroup.mk (splitEquiv v q)
      map_zero' := funext fun q ↦ by
        change QuotientAddGroup.mk (splitEquiv 0 q) = 0
        rw [map_zero]; rfl
      map_add' := fun a b ↦ funext fun q ↦ by
        change QuotientAddGroup.mk (splitEquiv (a + b) q) = _
        rw [map_add]; rfl }
  have hq_cyc_surj : Function.Surjective q_cyc := fun y ↦ by
    choose w hw using fun q ↦ QuotientAddGroup.mk'_surjective (V_q q).toAddSubgroup (y q)
    exact ⟨splitEquiv.symm w, funext fun q ↦ by
      change QuotientAddGroup.mk (splitEquiv (splitEquiv.symm w) q) = y q
      rw [splitEquiv.apply_symm_apply]; exact hw q⟩
  have hq_cyc_ker : q_cyc.ker = (cyclicIntLattice Φ_L).toAddSubgroup.map (redModPow S 𝔓 N) := by
    ext v
    rw [AddMonoidHom.mem_ker, hcyc_iff]
    constructor
    · intro hv q
      exact (QuotientAddGroup.eq_zero_iff (splitEquiv v q)).1 (congrFun hv q)
    · intro hv
      ext q
      exact (QuotientAddGroup.eq_zero_iff (splitEquiv v q)).2 (hv q)
  let q_eig : (S → 𝓞 L ⧸ I) →+ (∀ q : New.finPlacesAbove E p, (Fin (m_q q) → 𝓞 L ⧸ I) ⧸ E_q q) :=
    { toFun := fun v q ↦ QuotientAddGroup.mk (splitEquiv v q)
      map_zero' := funext fun q ↦ by
        change QuotientAddGroup.mk (splitEquiv 0 q) = 0
        rw [map_zero]; rfl
      map_add' := fun a b ↦ funext fun q ↦ by
        change QuotientAddGroup.mk (splitEquiv (a + b) q) = _
        rw [map_add]; rfl }
  have hq_eig_surj : Function.Surjective q_eig := fun y ↦ by
    choose w hw using fun q ↦ QuotientAddGroup.mk'_surjective (E_q q).toAddSubgroup (y q)
    exact ⟨splitEquiv.symm w, funext fun q ↦ by
      change QuotientAddGroup.mk (splitEquiv (splitEquiv.symm w) q) = y q
      rw [splitEquiv.apply_symm_apply]; exact hw q⟩
  have hq_eig_ker : q_eig.ker = (eigenlineIntSubmodule Φ_L).toAddSubgroup.map (redModPow S 𝔓 N) := by
    ext v
    rw [AddMonoidHom.mem_ker, heig_iff]
    constructor
    · intro hv q
      exact (QuotientAddGroup.eq_zero_iff (splitEquiv v q)).1 (congrFun hv q)
    · intro hv
      ext q
      exact (QuotientAddGroup.eq_zero_iff (splitEquiv v q)).2 (hv q)
  -- Reindex fiber double sums via `e_q q`.
  have hsum_fiber_eq (q : New.finPlacesAbove E p) :
      (∑ i : Fin (m_q q), ∑ j ∈ Finset.univ.erase i, placeVal 𝔓 (x_q q i - x_q q j)) =
        ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q.1, ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q.1).erase τ₁,
          placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q.1) - ringOfIntegersHom (Φ_L τ₂) (α q.1)) := by
    rw [← Finset.sum_coe_sort (placeFiber Φ_L 𝔓 q.1)]
    refine Fintype.sum_equiv (e_q q) _ _ fun i ↦ ?_
    refine Finset.sum_bij (fun j _ ↦ (e_q q j).1)
      (fun j hj ↦ Finset.mem_erase.2
        ⟨fun h ↦ (Finset.mem_erase.1 hj).1 ((e_q q).injective (Subtype.ext h)), (e_q q j).2⟩)
      (fun _ _ _ _ h ↦ (e_q q).injective (Subtype.ext h))
      (fun τ₂ hτ₂ ↦ ⟨(e_q q).symm ⟨τ₂, (Finset.mem_erase.1 hτ₂).2⟩,
        Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hτ₂).1
          (by simpa [h] using (congrArg Subtype.val ((e_q q).apply_symm_apply ⟨τ₂, (Finset.mem_erase.1 hτ₂).2⟩)).symm),
          Finset.mem_univ _⟩,
        congrArg Subtype.val ((e_q q).apply_symm_apply ⟨τ₂, (Finset.mem_erase.1 hτ₂).2⟩)⟩)
      (fun _ _ ↦ rfl)
  have hM_each (q : New.finPlacesAbove E p) (k : Fin (m_q q)) :
      ∑ j ∈ Finset.univ.erase k, placeVal 𝔓 (x_q q k - x_q q j) ≤ M := by
    have h1 : (∑ j ∈ Finset.univ.erase k, placeVal 𝔓 (x_q q k - x_q q j)) =
        ∑ τ' ∈ (placeFiber Φ_L 𝔓 q.1).erase (e_q q k).1,
          placeVal 𝔓 (ringOfIntegersHom (Φ_L (e_q q k).1) (α q.1) -
            ringOfIntegersHom (Φ_L τ') (α q.1)) := by
      refine Finset.sum_bij (fun j _ ↦ (e_q q j).1)
        (fun j hj ↦ Finset.mem_erase.2
          ⟨fun h ↦ (Finset.mem_erase.1 hj).1 ((e_q q).injective (Subtype.ext h)), (e_q q j).2⟩)
        (fun _ _ _ _ h ↦ (e_q q).injective (Subtype.ext h))
        (fun τ' hτ' ↦ ⟨(e_q q).symm ⟨τ', (Finset.mem_erase.1 hτ').2⟩,
          Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hτ').1
            (by simpa [h] using (congrArg Subtype.val ((e_q q).apply_symm_apply ⟨τ', (Finset.mem_erase.1 hτ').2⟩)).symm),
            Finset.mem_univ _⟩,
          congrArg Subtype.val ((e_q q).apply_symm_apply ⟨τ', (Finset.mem_erase.1 hτ').2⟩)⟩)
        (fun _ _ ↦ rfl)
    rw [h1]
    exact hN_vdm q.1 q.2 (e_q q k).1 (e_q q k).2
  have hM_lt (q : New.finPlacesAbove E p) :
      ∑ j : Fin (m_q q), ∑ k ∈ Finset.univ.filter (· < j), placeVal 𝔓 (x_q q j - x_q q k) ≤ M := by
    have h2 := sum_erase_placeVal_eq_two_mul_sum_lt 𝔓 (x_q q)
    have h3 := hN_sum q.1 q.2
    rw [← hsum_fiber_eq q, h2] at h3
    omega
  constructor
  · rw [← hq_cyc_ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q_cyc hq_cyc_surj).toEquiv,
      Nat.card_pi, ← Finset.prod_pow]
    have hprod_each (q : New.finPlacesAbove E p) :
        (Nat.card ((Fin (m_q q) → 𝓞 L ⧸ I) ⧸ V_q q)) ^ 2 =
          (Ideal.absNorm 𝔓.asIdeal) ^
            (∑ τ₁ ∈ placeFiber Φ_L 𝔓 q.1, ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q.1).erase τ₁,
              placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q.1) - ringOfIntegersHom (Φ_L τ₂) (α q.1))) := by
      rw [card_quotient_vandermonde_mod_pow 𝔓 (hx_inj q) (hM_lt q), ← pow_mul, mul_comm,
        ← sum_erase_placeVal_eq_two_mul_sum_lt 𝔓 (x_q q), hsum_fiber_eq q]
    rw [Finset.prod_congr rfl fun q _ ↦ hprod_each q, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_coe_sort (New.finPlacesAbove E p) (fun q ↦
      ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q, ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
        placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q)))
  · rw [← hq_eig_ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q_eig hq_eig_surj).toEquiv,
      Nat.card_pi]
    have hprod_each (q : New.finPlacesAbove E p) :
        Nat.card ((Fin (m_q q) → 𝓞 L ⧸ I) ⧸ E_q q) =
          (Ideal.absNorm 𝔓.asIdeal) ^
            (∑ τ₁ ∈ placeFiber Φ_L 𝔓 q.1, ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q.1).erase τ₁,
              placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q.1) - ringOfIntegersHom (Φ_L τ₂) (α q.1))) := by
      rw [card_quotient_vandermonde_eigenlines_mod_pow 𝔓 (hx_inj q) (hM_each q), hsum_fiber_eq q]
    rw [Finset.prod_congr rfl fun q _ ↦ hprod_each q, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_coe_sort (New.finPlacesAbove E p) (fun q ↦
      ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q, ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
        placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q)))

/-! ### §2c. Global Gorenstein Squaring & Exact `p`-adic Embedding-Product Formulas -/

/-- Exact `p`-part formula for both `cyclicIntLattice Φ_L` and `eigenlineIntSubmodule Φ_L`,
valid for ANY injective `Φ_L : S → (E →+* L)` and ANY prime `p`. -/
theorem pow_factorization_card_cyclicIntLattice_and_eigenline
    {Φ_L : S → (E →+* L)} (hΦ_inj : Function.Injective Φ_L)
    {p : ℕ} [hp : Fact p.Prime]
    (α : New.FinPlace E → 𝓞 E)
    (hα_span : ∀ q ∈ New.finPlacesAbove E p, ∀ (K : ℕ) (x : 𝓞 E),
      ∃ c : Fin q.localDeg → ℤ,
        x - ∑ j : Fin q.localDeg, c j • (α q) ^ (j : ℕ) ∈
          q.asIdeal ^ (K * q.asIdeal.ramificationIdx ℤ)) :
    (p ^ ((Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L)).factorization p)) ^ 2 =
      ∏ 𝔓 ∈ New.finPlacesAbove L p,
        (Ideal.absNorm 𝔓.asIdeal) ^
          (∑ q ∈ New.finPlacesAbove E p, ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q,
            ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
              placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q))) ∧
    p ^ ((Nat.card ((S → 𝓞 L) ⧸ eigenlineIntSubmodule Φ_L)).factorization p) =
      (p ^ ((Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L)).factorization p)) ^ 2 := by
  obtain ⟨D, hD_pos, hD_le⟩ := exists_pos_nat_smul_top_le_eigenlineIntSubmodule hΦ_inj
  have hD_cyc : ∀ v : S → 𝓞 L, (D : 𝓞 L) • v ∈ cyclicIntLattice Φ_L := fun v ↦
    eigenlineIntSubmodule_le Φ_L (hD_le v)
  let N : ℕ := D.factorization p +
    ∑ 𝔓 ∈ New.finPlacesAbove L p, ∑ q ∈ New.finPlacesAbove E p,
      ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q, ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
        placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q))
  have hN_D : D.factorization p ≤ N := Nat.le_add_right _ _
  have hN_sum (𝔓 : New.FinPlace L) (h𝔓 : 𝔓 ∈ New.finPlacesAbove L p)
      (q : New.FinPlace E) (hq : q ∈ New.finPlacesAbove E p) :
      ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q, ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
        placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q)) ≤
        N * 𝔓.asIdeal.ramificationIdx ℤ := by
    have hle1 :
        (∑ τ₁ ∈ placeFiber Φ_L 𝔓 q, ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
          placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q))) ≤ N := by
      have h1 :
          (∑ τ₁ ∈ placeFiber Φ_L 𝔓 q, ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
            placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q))) ≤
          ∑ q' ∈ New.finPlacesAbove E p, ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q',
            ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q').erase τ₁,
              placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q') - ringOfIntegersHom (Φ_L τ₂) (α q')) :=
        Finset.single_le_sum
          (f := fun q' ↦ ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q', ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q').erase τ₁,
            placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q') - ringOfIntegersHom (Φ_L τ₂) (α q')))
          (fun _ _ ↦ Nat.zero_le _) hq
      have h2 :
          (∑ q' ∈ New.finPlacesAbove E p, ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q',
            ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q').erase τ₁,
              placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q') - ringOfIntegersHom (Φ_L τ₂) (α q'))) ≤
          ∑ 𝔓' ∈ New.finPlacesAbove L p, ∑ q' ∈ New.finPlacesAbove E p,
            ∑ τ₁ ∈ placeFiber Φ_L 𝔓' q', ∑ τ₂ ∈ (placeFiber Φ_L 𝔓' q').erase τ₁,
              placeVal 𝔓' (ringOfIntegersHom (Φ_L τ₁) (α q') - ringOfIntegersHom (Φ_L τ₂) (α q')) :=
        Finset.single_le_sum
          (f := fun 𝔓' ↦ ∑ q' ∈ New.finPlacesAbove E p, ∑ τ₁ ∈ placeFiber Φ_L 𝔓' q',
            ∑ τ₂ ∈ (placeFiber Φ_L 𝔓' q').erase τ₁,
              placeVal 𝔓' (ringOfIntegersHom (Φ_L τ₁) (α q') - ringOfIntegersHom (Φ_L τ₂) (α q')))
          (fun _ _ ↦ Nat.zero_le _) h𝔓
      omega
    exact hle1.trans (Nat.le_mul_of_pos_right N (𝔓.asIdeal.ramificationIdx_pos ℤ))
  have hN_vdm (𝔓 : New.FinPlace L) (h𝔓 : 𝔓 ∈ New.finPlacesAbove L p)
      (q : New.FinPlace E) (hq : q ∈ New.finPlacesAbove E p) (τ : S) (hτ : τ ∈ placeFiber Φ_L 𝔓 q) :
      ∑ τ' ∈ (placeFiber Φ_L 𝔓 q).erase τ,
        placeVal 𝔓 (ringOfIntegersHom (Φ_L τ) (α q) - ringOfIntegersHom (Φ_L τ') (α q)) ≤
        N * 𝔓.asIdeal.ramificationIdx ℤ :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hτ).trans (hN_sum 𝔓 h𝔓 q hq)
  have hN_2sum (𝔓 : New.FinPlace L) (h𝔓 : 𝔓 ∈ New.finPlacesAbove L p)
      (q : New.FinPlace E) (hq : q ∈ New.finPlacesAbove E p) :
      ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q, ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
        placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q)) ≤
        2 * (N * 𝔓.asIdeal.ramificationIdx ℤ) :=
    (hN_sum 𝔓 h𝔓 q hq).trans (Nat.le_mul_of_pos_left _ (by decide))
  have h_cyc := pow_factorization_card_quotient_eq_prod_places (cyclicIntLattice Φ_L) hD_pos hD_cyc hN_D
  have h_eig := pow_factorization_card_quotient_eq_prod_places (eigenlineIntSubmodule Φ_L) hD_pos hD_le hN_D
  have h1 : (p ^ ((Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L)).factorization p)) ^ 2 =
      ∏ 𝔓 ∈ New.finPlacesAbove L p,
        (Ideal.absNorm 𝔓.asIdeal) ^
          (∑ q ∈ New.finPlacesAbove E p, ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q,
            ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
              placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q))) := by
    rw [h_cyc, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun 𝔓 h𝔓 ↦ ?_
    exact (card_quotient_cyclicIntLattice_and_eigenline_mod_place hΦ_inj hD_pos hD_le h𝔓 α
      hα_span hN_D (hN_vdm 𝔓 h𝔓) (hN_2sum 𝔓 h𝔓)).1
  have h2 : p ^ ((Nat.card ((S → 𝓞 L) ⧸ eigenlineIntSubmodule Φ_L)).factorization p) =
      ∏ 𝔓 ∈ New.finPlacesAbove L p,
        (Ideal.absNorm 𝔓.asIdeal) ^
          (∑ q ∈ New.finPlacesAbove E p, ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q,
            ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
              placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q))) := by
    rw [h_eig]
    refine Finset.prod_congr rfl fun 𝔓 h𝔓 ↦ ?_
    exact (card_quotient_cyclicIntLattice_and_eigenline_mod_place hΦ_inj hD_pos hD_le h𝔓 α
      hα_span hN_D (hN_vdm 𝔓 h𝔓) (hN_2sum 𝔓 h𝔓)).2
  exact ⟨h1, h2.trans h1.symm⟩

/-- **Global Gorenstein Squaring (`[A_Φ : E_Φ] = [A_Φ : R_Φ]^2`):**
for ANY finite `S`, ANY number fields `E, L`, and ANY injective `Φ_L : S → (E →+* L)`. -/
theorem card_quotient_eigenlineIntSubmodule_eq_sq
    {Φ_L : S → (E →+* L)} (hΦ_inj : Function.Injective Φ_L) :
    Nat.card ((S → 𝓞 L) ⧸ eigenlineIntSubmodule Φ_L) =
      (Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L)) ^ 2 := by
  obtain ⟨D, hD_pos, hD_le⟩ := exists_pos_nat_smul_top_le_eigenlineIntSubmodule hΦ_inj
  have : Finite ((S → 𝓞 L) ⧸ eigenlineIntSubmodule Φ_L) :=
    finite_quotient_of_pos_nat_smul_le (eigenlineIntSubmodule Φ_L) hD_pos hD_le
  have : Finite ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L) :=
    finite_quotient_of_pos_nat_smul_le (cyclicIntLattice Φ_L) hD_pos
      (fun v ↦ eigenlineIntSubmodule_le Φ_L (hD_le v))
  have hpos1 : 0 < Nat.card ((S → 𝓞 L) ⧸ eigenlineIntSubmodule Φ_L) := Nat.card_pos
  have hpos2 : 0 < (Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L)) ^ 2 := pow_pos Nat.card_pos 2
  apply Nat.eq_of_factorization_eq hpos1.ne' hpos2.ne'
  intro p
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    let α : New.FinPlace E → 𝓞 E := fun q ↦
      if hq : q ∈ New.finPlacesAbove E p then
        (ERH.YuanZhangDisc.exists_local_monogenic_gen (k := E) (p := p) hq).choose
      else 0
    have hα_span : ∀ q ∈ New.finPlacesAbove E p, ∀ (K : ℕ) (x : 𝓞 E),
        ∃ c : Fin q.localDeg → ℤ,
          x - ∑ j : Fin q.localDeg, c j • (α q) ^ (j : ℕ) ∈
            q.asIdeal ^ (K * q.asIdeal.ramificationIdx ℤ) := by
      intro q hq K x
      dsimp only [α]
      rw [dite_eq_left hq]
      exact (ERH.YuanZhangDisc.exists_local_monogenic_gen (k := E) (p := p) hq).choose_spec.2 K x
    have hpow := (pow_factorization_card_cyclicIntLattice_and_eigenline hΦ_inj α hα_span).2
    rw [← pow_mul, mul_comm] at hpow
    have hfac := Nat.pow_right_injective hp.two_le hpow
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact hfac
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Global Gorenstein Index Equality (`[R_Φ : E_Φ] = [A_Φ : R_Φ]`):**
the index of the eigenline submodule in the cyclic Lie lattice equals the index of the cyclic Lie
lattice in the standard integral coordinate lattice! -/
theorem relIndex_eigenlineSubmodule_cyclicLieLattice_eq
    {Φ_L : S → (E →+* L)} (hΦ_inj : Function.Injective Φ_L) :
    (eigenlineSubmodule (cyclicLieLattice Φ_L)).toAddSubgroup.relIndex
        (cyclicLieLattice Φ_L).toAddSubgroup =
      Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L) := by
  obtain ⟨D, hD_pos, hD_le⟩ := exists_pos_nat_smul_top_le_eigenlineIntSubmodule hΦ_inj
  have : Finite ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L) :=
    finite_quotient_of_pos_nat_smul_le (cyclicIntLattice Φ_L) hD_pos
      (fun v ↦ eigenlineIntSubmodule_le Φ_L (hD_le v))
  have hpos : 0 < Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L) := Nat.card_pos
  rw [relIndex_eigenlineSubmodule_cyclicLieLattice]
  have hmul : (eigenlineIntSubmodule Φ_L).toAddSubgroup.relIndex (cyclicIntLattice Φ_L).toAddSubgroup *
      (cyclicIntLattice Φ_L).toAddSubgroup.index = (eigenlineIntSubmodule Φ_L).toAddSubgroup.index :=
    AddSubgroup.relIndex_mul_index (eigenlineIntSubmodule_le Φ_L)
  rw [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card] at hmul
  change (eigenlineIntSubmodule Φ_L).toAddSubgroup.relIndex (cyclicIntLattice Φ_L).toAddSubgroup *
      Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L) =
      Nat.card ((S → 𝓞 L) ⧸ eigenlineIntSubmodule Φ_L) at hmul
  rw [card_quotient_eigenlineIntSubmodule_eq_sq hΦ_inj, sq] at hmul
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

/-- The `τ`-eigenline ideal `{ c : 𝓞 L | Pi.single τ c ∈ cyclicIntLattice Φ_L }` of `𝓞 L`. -/
def eigenlineIdeal (Φ_L : S → (E →+* L)) (τ : S) : Ideal (𝓞 L) where
  carrier := { c : 𝓞 L | Pi.single τ c ∈ cyclicIntLattice Φ_L }
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb ↦ by
    simpa only [Set.mem_ofPred_eq, Pi.single_add] using (cyclicIntLattice Φ_L).add_mem ha hb
  smul_mem' := fun r {a} ha ↦ by
    change Pi.single τ (r • a) ∈ cyclicIntLattice Φ_L
    rw [Pi.single_smul]
    exact (cyclicIntLattice Φ_L).smul_mem r ha

/-- `eigenlineIntSubmodule Φ_L` splits as the coordinatewise product of `eigenlineIdeal Φ_L τ`, so
`Nat.card ((S → 𝓞 L) ⧸ eigenlineIntSubmodule Φ_L) = ∏ τ : S, Ideal.absNorm (eigenlineIdeal Φ_L τ)`. -/
theorem prod_absNorm_eigenlineIdeal_eq_card_sq
    {Φ_L : S → (E →+* L)} (hΦ_inj : Function.Injective Φ_L) :
    ∏ τ : S, Ideal.absNorm (eigenlineIdeal Φ_L τ) =
      (Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L)) ^ 2 := by
  rw [← card_quotient_eigenlineIntSubmodule_eq_sq hΦ_inj]
  let qAll : (S → 𝓞 L) →+ (∀ τ : S, 𝓞 L ⧸ eigenlineIdeal Φ_L τ) :=
    { toFun := fun v τ ↦ Ideal.Quotient.mk (eigenlineIdeal Φ_L τ) (v τ)
      map_zero' := funext fun τ ↦ map_zero _
      map_add' := fun u v ↦ funext fun τ ↦ map_add _ _ _ }
  have hsurj : Function.Surjective qAll := fun y ↦ by
    choose v hv using fun τ : S ↦ Ideal.Quotient.mk_surjective (y τ)
    exact ⟨v, funext hv⟩
  have hker : qAll.ker = (eigenlineIntSubmodule Φ_L).toAddSubgroup := by
    ext v
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, eigenlineIntSubmodule,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro hv τ
      exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hv τ)
    · intro hv
      ext τ
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hv τ)
  have heq := QuotientAddGroup.quotientKerEquivOfSurjective qAll hsurj
  simp only [Ideal.absNorm_apply]
  change ∏ τ : S, Nat.card (𝓞 L ⧸ eigenlineIdeal Φ_L τ) = _
  rw [← Nat.card_pi, ← Nat.card_congr heq.toEquiv, hker]
  rfl

/-- Exact `𝔓`-valuation of `eigenlineIdeal Φ_L τ` for any prime `𝔓 ∈ finPlacesAbove L p` and any
local monogenic generator `α` at `q = placeBelowHom (Φ_L τ) 𝔓`. -/
theorem multiplicity_eigenlineIdeal_eq
    {Φ_L : S → (E →+* L)} (hΦ_inj : Function.Injective Φ_L)
    {p : ℕ} [hp : Fact p.Prime] {𝔓 : New.FinPlace L} (h𝔓 : 𝔓 ∈ New.finPlacesAbove L p)
    (α : New.FinPlace E → 𝓞 E)
    (hα_span : ∀ q ∈ New.finPlacesAbove E p, ∀ (K : ℕ) (x : 𝓞 E),
      ∃ c : Fin q.localDeg → ℤ,
        x - ∑ j : Fin q.localDeg, c j • (α q) ^ (j : ℕ) ∈
          q.asIdeal ^ (K * q.asIdeal.ramificationIdx ℤ))
    (τ : S) :
    let q := placeBelowHom (Φ_L τ) 𝔓
    multiplicity 𝔓.asIdeal (eigenlineIdeal Φ_L τ) =
      ∑ τ' ∈ (placeFiber Φ_L 𝔓 q).erase τ,
        placeVal 𝔓 (ringOfIntegersHom (Φ_L τ) (α q) - ringOfIntegersHom (Φ_L τ') (α q)) := by
  intro q
  obtain ⟨D, hD_pos, hD_le⟩ := exists_pos_nat_smul_top_le_eigenlineIntSubmodule hΦ_inj
  have hI_ne : eigenlineIdeal Φ_L τ ≠ ⊥ := by
    intro hbot
    have hD_mem : (D : 𝓞 L) ∈ eigenlineIdeal Φ_L τ := by
      change Pi.single τ (D : 𝓞 L) ∈ cyclicIntLattice Φ_L
      have h1 := hD_le (Pi.single τ 1) τ
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] using h1
    rw [hbot, Ideal.mem_bot] at hD_mem
    exact hD_pos.ne' (Nat.cast_eq_zero.1 hD_mem)
  have hP_irr : Irreducible 𝔓.asIdeal := (Ideal.prime_of_isPrime 𝔓.ne_bot 𝔓.isPrime).irreducible
  have hfm : FiniteMultiplicity 𝔓.asIdeal (eigenlineIdeal Φ_L τ) :=
    finiteMultiplicity_iff_emultiplicity_ne_top.2 (by
      rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hP_irr hI_ne]
      exact WithTop.coe_ne_top)
  set e_exp : ℕ := ∑ τ' ∈ (placeFiber Φ_L 𝔓 q).erase τ,
    placeVal 𝔓 (ringOfIntegersHom (Φ_L τ) (α q) - ringOfIntegersHom (Φ_L τ') (α q))
  -- Pick `N` large enough that `M = N * e_𝔓` exceeds `e_exp` and every fiber sum + `D.factorization p`.
  let N : ℕ := D.factorization p + 1 +
    ∑ q' ∈ New.finPlacesAbove E p, ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q',
      ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q').erase τ₁,
        placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q') - ringOfIntegersHom (Φ_L τ₂) (α q'))
  set M : ℕ := N * 𝔓.asIdeal.ramificationIdx ℤ
  have hq_mem : q ∈ New.finPlacesAbove E p := placeBelowHom_mem_finPlacesAbove (Φ_L τ) h𝔓
  have hτ_mem : τ ∈ placeFiber Φ_L 𝔓 q := Finset.mem_filter.2 ⟨Finset.mem_univ τ, rfl⟩
  have hM_gt : e_exp < M := by
    have hle1 : e_exp ≤ ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q, ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
        placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q)) :=
      Finset.single_le_sum
        (f := fun τ₁ ↦ ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
          placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q)))
        (fun _ _ ↦ Nat.zero_le _) hτ_mem
    have hle2 : (∑ τ₁ ∈ placeFiber Φ_L 𝔓 q, ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
        placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q))) ≤
        ∑ q' ∈ New.finPlacesAbove E p, ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q',
          ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q').erase τ₁,
            placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q') - ringOfIntegersHom (Φ_L τ₂) (α q')) :=
      Finset.single_le_sum
        (f := fun q' ↦ ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q', ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q').erase τ₁,
          placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q') - ringOfIntegersHom (Φ_L τ₂) (α q')))
        (fun _ _ ↦ Nat.zero_le _) hq_mem
    have hN_gt : e_exp < N := by omega
    exact hN_gt.trans_le (Nat.le_mul_of_pos_right N (𝔓.asIdeal.ramificationIdx_pos ℤ))
  -- Compare `eigenlineIdeal Φ_L τ ⊔ 𝔓^M` with `𝔓^e_exp` via `single_mem_range_vandermonde_mod_pow_iff`!
  have hsup_eq : eigenlineIdeal Φ_L τ ⊔ 𝔓.asIdeal ^ M = 𝔓.asIdeal ^ e_exp := by
    let m_q : ℕ := (placeFiber Φ_L 𝔓 q).card
    let e_q : Fin m_q ≃ placeFiber Φ_L 𝔓 q := Fintype.equivOfCardEq (by simp [m_q])
    let x_q : Fin m_q → 𝓞 L := fun i ↦ ringOfIntegersHom (Φ_L (e_q i).1) (α q)
    have hx_inj : Function.Injective x_q := fun i j hij ↦
      e_q.injective (Subtype.ext (injOn_ringOfIntegersHom_of_local_monogenic hΦ_inj
        (hα_span q hq_mem) (e_q i).2 (e_q j).2 hij))
    let i₀ : Fin m_q := e_q.symm ⟨τ, hτ_mem⟩
    have hi₀_eq : (e_q i₀).1 = τ := congrArg Subtype.val (e_q.apply_symm_apply ⟨τ, hτ_mem⟩)
    have hM_all (k : Fin m_q) : ∑ j ∈ Finset.univ.erase k, placeVal 𝔓 (x_q k - x_q j) ≤ M := by
      have h1 : (∑ j ∈ Finset.univ.erase k, placeVal 𝔓 (x_q k - x_q j)) =
          ∑ τ' ∈ (placeFiber Φ_L 𝔓 q).erase (e_q k).1,
            placeVal 𝔓 (ringOfIntegersHom (Φ_L (e_q k).1) (α q) - ringOfIntegersHom (Φ_L τ') (α q)) := by
        refine Finset.sum_bij (fun j _ ↦ (e_q j).1)
          (fun j hj ↦ Finset.mem_erase.2
            ⟨fun h ↦ (Finset.mem_erase.1 hj).1 (e_q.injective (Subtype.ext h)), (e_q j).2⟩)
          (fun _ _ _ _ h ↦ e_q.injective (Subtype.ext h))
          (fun τ' hτ' ↦ ⟨e_q.symm ⟨τ', (Finset.mem_erase.1 hτ').2⟩,
            Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hτ').1
              (by simpa [h] using (congrArg Subtype.val (e_q.apply_symm_apply ⟨τ', (Finset.mem_erase.1 hτ').2⟩)).symm),
              Finset.mem_univ _⟩,
            congrArg Subtype.val (e_q.apply_symm_apply ⟨τ', (Finset.mem_erase.1 hτ').2⟩)⟩)
          (fun _ _ ↦ rfl)
      rw [h1]
      have hle1 : (∑ τ' ∈ (placeFiber Φ_L 𝔓 q).erase (e_q k).1,
            placeVal 𝔓 (ringOfIntegersHom (Φ_L (e_q k).1) (α q) - ringOfIntegersHom (Φ_L τ') (α q))) ≤
          ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q, ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
            placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q)) :=
        Finset.single_le_sum
          (f := fun τ₁ ↦ ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
            placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q)))
          (fun _ _ ↦ Nat.zero_le _) (e_q k).2
      have hle2 : (∑ τ₁ ∈ placeFiber Φ_L 𝔓 q, ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
            placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q))) ≤ N :=
        (Finset.single_le_sum
          (f := fun q' ↦ ∑ τ₁ ∈ placeFiber Φ_L 𝔓 q', ∑ τ₂ ∈ (placeFiber Φ_L 𝔓 q').erase τ₁,
            placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q') - ringOfIntegersHom (Φ_L τ₂) (α q')))
          (fun _ _ ↦ Nat.zero_le _) hq_mem).trans (by omega)
      exact (hle1.trans hle2).trans (Nat.le_mul_of_pos_right N (𝔓.asIdeal.ramificationIdx_pos ℤ))
    have he_exp_eq : ∑ j ∈ Finset.univ.erase i₀, placeVal 𝔓 (x_q i₀ - x_q j) = e_exp := by
      refine Finset.sum_bij (fun j _ ↦ (e_q j).1)
        (fun j hj ↦ Finset.mem_erase.2
          ⟨fun h ↦ (Finset.mem_erase.1 hj).1 (e_q.injective (Subtype.ext (h.trans hi₀_eq.symm))), (e_q j).2⟩)
        (fun _ _ _ _ h ↦ e_q.injective (Subtype.ext h))
        (fun τ' hτ' ↦ ⟨e_q.symm ⟨τ', (Finset.mem_erase.1 hτ').2⟩,
          Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hτ').1
            (by simpa [h, hi₀_eq] using (congrArg Subtype.val (e_q.apply_symm_apply ⟨τ', (Finset.mem_erase.1 hτ').2⟩)).symm),
            Finset.mem_univ _⟩,
          congrArg Subtype.val (e_q.apply_symm_apply ⟨τ', (Finset.mem_erase.1 hτ').2⟩)⟩)
        (fun j _ ↦ by dsimp only [x_q]; rw [hi₀_eq])
    set I : Ideal (𝓞 L) := 𝔓.asIdeal ^ M
    set π : 𝓞 L →+* 𝓞 L ⧸ I := Ideal.Quotient.mk I
    ext c
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      have hb_mem : b ∈ 𝔓.asIdeal ^ e_exp := Ideal.pow_le_pow_right hM_gt.le hb
      -- Since `Pi.single τ a ∈ cyclicIntLattice Φ_L`, its restriction on `q` lies in `V_q`!
      have ha_vdm : Pi.single i₀ (π a) ∈
          LinearMap.range ((vandermondeMat x_q).map π).mulVecLin := by
        have hmem_ind : ∀ u ∈ cyclicIntLattice Φ_L,
            (fun i : Fin m_q ↦ π (u (e_q i).1)) ∈
              LinearMap.range ((vandermondeMat x_q).map π).mulVecLin := by
          intro u hu
          refine Submodule.span_induction
            (p := fun u _ ↦ (fun i : Fin m_q ↦ π (u (e_q i).1)) ∈
              LinearMap.range ((vandermondeMat x_q).map π).mulVecLin) ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨y, rfl⟩
            obtain ⟨cs, hcs⟩ := hα_span q hq_mem M y
            have hcs_M : y - ∑ j : Fin q.localDeg, cs j • (α q) ^ (j : ℕ) ∈ q.asIdeal ^ M :=
              Ideal.pow_le_pow_right (Nat.le_mul_of_pos_right M (q.asIdeal.ramificationIdx_pos ℤ)) hcs
            have hvec_eq : (fun i : Fin m_q ↦ π (ringOfIntegersHom (Φ_L (e_q i).1) y)) =
                ∑ j : Fin q.localDeg, (cs j : 𝓞 L ⧸ I) • (fun i : Fin m_q ↦ π ((x_q i) ^ (j : ℕ))) := by
              ext i
              have hqi : placeBelowHom (Φ_L (e_q i).1) 𝔓 = q := (Finset.mem_filter.1 (e_q i).2).2
              have hcs_M' : y - ∑ j : Fin q.localDeg, cs j • (α q) ^ (j : ℕ) ∈
                  (placeBelowHom (Φ_L (e_q i).1) 𝔓).asIdeal ^ M := by rw [hqi]; exact hcs_M
              have hmem := map_mem_pow_of_mem_placeBelowHom_pow (Φ_L (e_q i).1) 𝔓 hcs_M'
              have h0 : π (ringOfIntegersHom (Φ_L (e_q i).1) y) =
                  π (ringOfIntegersHom (Φ_L (e_q i).1) (∑ j : Fin q.localDeg, cs j • (α q) ^ (j : ℕ))) :=
                Ideal.Quotient.eq.2 (by rwa [← map_sub])
              rw [h0, map_sum, map_sum, Finset.sum_apply]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, map_mul, map_intCast, map_pow, x_q]
            rw [hvec_eq]
            exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (pow_mem_range_vandermonde_mod I x_q j)
          · simp only [Pi.zero_apply, map_zero]; exact Submodule.zero_mem _
          · intro u₁ u₂ _ _ h₁ h₂
            have : (fun i : Fin m_q ↦ π ((u₁ + u₂) (e_q i).1)) =
                (fun i ↦ π (u₁ (e_q i).1)) + (fun i ↦ π (u₂ (e_q i).1)) := by ext i; simp
            rw [this]; exact Submodule.add_mem _ h₁ h₂
          · intro r u₁ _ h₁
            have : (fun i : Fin m_q ↦ π ((r • u₁) (e_q i).1)) =
                π r • (fun i ↦ π (u₁ (e_q i).1)) := by ext i; simp
            rw [this]; exact Submodule.smul_mem _ _ h₁
        have h1 := hmem_ind (Pi.single τ a) ha
        have hpeq : (fun i : Fin m_q ↦ π ((Pi.single τ a : S → 𝓞 L) (e_q i).1)) = Pi.single i₀ (π a) := by
          ext i
          by_cases h : i = i₀
          · subst h; simp [hi₀_eq]
          · have hne : (e_q i).1 ≠ τ := fun he ↦ h (e_q.injective (Subtype.ext (he.trans hi₀_eq.symm)))
            simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
        rwa [hpeq] at h1
      have ha_mem : a ∈ 𝔓.asIdeal ^ e_exp := by
        rw [← he_exp_eq]
        exact (single_mem_range_vandermonde_mod_pow_iff 𝔓 hx_inj hM_all i₀ a).1 ha_vdm
      exact Ideal.add_mem _ ha_mem hb_mem
    · intro hc
      -- From `c ∈ 𝔓^e_exp`, lift `Pi.single i₀ (π c) ∈ V_q` to `w ∈ cyclicIntLattice Φ_L` mod `𝔓^M`,
      -- then clear off-`𝔓` primes with `gL 𝔓` and `m = D / p ^ a` just as in Step 2!
      have hc_vdm : Pi.single i₀ (π c) ∈
          LinearMap.range ((vandermondeMat x_q).map π).mulVecLin :=
        (single_mem_range_vandermonde_mod_pow_iff 𝔓 hx_inj hM_all i₀ c).2 (he_exp_eq.symm ▸ hc)
      obtain ⟨cq, hcq⟩ := hc_vdm
      choose bq hbq using fun j : Fin m_q ↦ Ideal.Quotient.mk_surjective (cq j)
      obtain ⟨gE, hgE⟩ := exists_crt_idempotents_above (K := E) (p := p) M
      let w : S → 𝓞 L := ∑ j : Fin m_q,
        bq j • (fun σ : S ↦ ringOfIntegersHom (Φ_L σ) (gE q * (α q) ^ (j : ℕ)))
      have hw : w ∈ cyclicIntLattice Φ_L := (cyclicIntLattice Φ_L).sum_mem fun j _ ↦
        (cyclicIntLattice Φ_L).smul_mem _ (Submodule.subset_span ⟨gE q * (α q) ^ (j : ℕ), rfl⟩)
      have hw_mod (σ : S) : π (w σ) = (Pi.single τ (π c) : S → 𝓞 L ⧸ I) σ := by
        by_cases hσq : placeBelowHom (Φ_L σ) 𝔓 = q
        · let i : Fin m_q := e_q.symm ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ σ, hσq⟩⟩
          have hi_eq : (e_q i).1 = σ := congrArg Subtype.val (e_q.apply_symm_apply _)
          have hg1 : π (ringOfIntegersHom (Φ_L σ) (gE q)) = 1 := by
            rw [← map_one π, Ideal.Quotient.eq]
            have h1 := Ideal.pow_le_pow_right
              (Nat.le_mul_of_pos_right M (q.asIdeal.ramificationIdx_pos ℤ)) (hgE q hq_mem).1
            have h2 := map_mem_pow_of_mem_placeBelowHom_pow (Φ_L σ) 𝔓 (hσq.symm ▸ h1)
            rw [hσq, map_sub, map_one] at h2
            exact h2
          have hmul : π (w σ) = (((vandermondeMat x_q).map π).mulVecLin cq) i := by
            dsimp only [w]
            rw [Finset.sum_apply, map_sum]
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
              vandermondeMat, Matrix.of_apply]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, hg1, one_mul, x_q, hi_eq]
            rw [show π (bq j) = cq j from hbq j, mul_comm]
          rw [hmul, congrFun hcq i]
          by_cases h : i = i₀
          · have hστ : σ = τ := hi_eq.symm.trans ((congrArg (fun k ↦ (e_q k).1) h).trans hi₀_eq)
            rw [h, hστ]; simp
          · have hne : σ ≠ τ := fun he ↦ h (e_q.injective (Subtype.ext (hi_eq.trans (he.trans hi₀_eq.symm))))
            simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
        · have hσ_ne : σ ≠ τ := fun he ↦ hσq (he ▸ rfl)
          have hσ_mem : placeBelowHom (Φ_L σ) 𝔓 ∈ New.finPlacesAbove E p :=
            placeBelowHom_mem_finPlacesAbove (Φ_L σ) h𝔓
          have hg0 : π (ringOfIntegersHom (Φ_L σ) (gE q)) = 0 := by
            rw [Ideal.Quotient.eq_zero_iff_mem]
            have h1 := Ideal.pow_le_pow_right
              (Nat.le_mul_of_pos_right M ((placeBelowHom (Φ_L σ) 𝔓).asIdeal.ramificationIdx_pos ℤ))
              ((hgE q hq_mem).2 (placeBelowHom (Φ_L σ) 𝔓) hσ_mem hσq)
            exact map_mem_pow_of_mem_placeBelowHom_pow (Φ_L σ) 𝔓 h1
          rw [Pi.single_eq_of_ne hσ_ne]
          dsimp only [w]
          rw [Finset.sum_apply, map_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, map_mul, hg0, zero_mul, mul_zero]
      -- Clear off-`𝔓` primes with `gL 𝔓` and `m = D / p^a`.
      obtain ⟨gL, hgL⟩ := exists_crt_idempotents_above (K := L) (p := p) N
      set a := D.factorization p
      set m := D / p ^ a
      have hD_fac : D = p ^ a * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd D p)).symm
      have hN_D : a ≤ N := by dsimp only [a, N]; omega
      have hm_not_dvd : ¬p ∣ m := by
        intro hdvd
        have h1 : p ^ (a + 1) ∣ D := by rw [pow_succ, hD_fac]; exact mul_dvd_mul_left _ hdvd
        have h2 := (hp.out.pow_dvd_iff_le_factorization hD_pos.ne').1 h1
        omega
      have hcop_pow : Nat.Coprime m (p ^ N) := ((hp.out.coprime_iff_not_dvd.2 hm_not_dvd).symm).pow_right N
      have hbez : (m : ℤ) * Nat.gcdA m (p ^ N) + ((p ^ N : ℕ) : ℤ) * Nat.gcdB m (p ^ N) = 1 := by
        have h := Nat.gcd_eq_gcd_ab m (p ^ N)
        rw [hcop_pow.gcd_eq_one, Nat.cast_one] at h
        exact h.symm
      let r : 𝓞 L := (Nat.gcdA m (p ^ N) : 𝓞 L)
      have hrm_one : π (r * (m : 𝓞 L)) = 1 := by
        rw [← map_one π, Ideal.Quotient.eq]
        have h_id : r * (m : 𝓞 L) - 1 = -(((p : 𝓞 L) ^ N) * (Nat.gcdB m (p ^ N) : 𝓞 L)) := by
          have h1 := congrArg (Int.castRingHom (𝓞 L)) hbez
          simp only [map_add, map_mul, map_natCast, map_one, Int.coe_castRingHom] at h1
          push_cast at h1; dsimp only [r]; linear_combination h1
        rw [h_id]
        refine Submodule.neg_mem _ (Ideal.mul_mem_right _ _ ?_)
        exact (mem_span_pow_iff_forall_mem_pow_ramificationIdx N ((p : 𝓞 L) ^ N)).1
          (Ideal.subset_span rfl) 𝔓 h𝔓
      have hgL_one : π (gL 𝔓) = 1 := by
        rw [← map_one π, Ideal.Quotient.eq]; exact (hgL 𝔓 h𝔓).1
      have hdiff_div (σ : S) :
          (Pi.single τ (gL 𝔓 * c) : S → 𝓞 L) σ - (gL 𝔓 • w) σ ∈ Ideal.span {((p : 𝓞 L) ^ N)} := by
        rw [mem_span_pow_iff_forall_mem_pow_ramificationIdx]
        intro 𝔓' h𝔓'
        by_cases hEq : 𝔓' = 𝔓
        · rw [hEq]
          have h1 : gL 𝔓 * ((Pi.single τ c : S → 𝓞 L) σ - w σ) ∈
              𝔓.asIdeal ^ (N * 𝔓.asIdeal.ramificationIdx ℤ) := by
            refine Ideal.mul_mem_left _ _ ?_
            rw [← Ideal.Quotient.eq]
            change π ((Pi.single τ c : S → 𝓞 L) σ) = π (w σ)
            rw [hw_mod σ]
            by_cases hστ : σ = τ
            · subst hστ; simp
            · simp [Pi.single_eq_of_ne hστ]
          have h_eq_c : (Pi.single τ (gL 𝔓 * c) : S → 𝓞 L) σ - (gL 𝔓 • w) σ =
              gL 𝔓 * ((Pi.single τ c : S → 𝓞 L) σ - w σ) := by
            by_cases hστ : σ = τ
            · subst hστ; simp [mul_sub]
            · simp [Pi.single_eq_of_ne hστ]
          rwa [h_eq_c]
        · have hg_mem : gL 𝔓 ∈ 𝔓'.asIdeal ^ (N * 𝔓'.asIdeal.ramificationIdx ℤ) :=
            (hgL 𝔓 h𝔓).2 𝔓' h𝔓' hEq
          have h_eq_c : (Pi.single τ (gL 𝔓 * c) : S → 𝓞 L) σ - (gL 𝔓 • w) σ =
              gL 𝔓 * ((Pi.single τ c : S → 𝓞 L) σ - w σ) := by
            by_cases hστ : σ = τ
            · subst hστ; simp [mul_sub]
            · simp [Pi.single_eq_of_ne hστ]
          rw [h_eq_c]
          exact Ideal.mul_mem_right _ _ hg_mem
      choose y hy using fun σ ↦ Ideal.mem_span_singleton.1 (hdiff_div σ)
      have hsub_eq : Pi.single τ (gL 𝔓 * c) - gL 𝔓 • w = ((p : 𝓞 L) ^ N) • y := funext hy
      have hm_mul : (m : 𝓞 L) • (Pi.single τ (gL 𝔓 * c) - gL 𝔓 • w) ∈ cyclicIntLattice Φ_L := by
        rw [hsub_eq, smul_smul,
          show (m : 𝓞 L) * (p : 𝓞 L) ^ N = (p : 𝓞 L) ^ (N - a) * (D : 𝓞 L) by
            have hnat : m * p ^ N = p ^ (N - a) * D := by
              rw [hD_fac, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hN_D, mul_comm]
            exact_mod_cast hnat,
          ← smul_smul]
        exact (cyclicIntLattice Φ_L).smul_mem _ (eigenlineIntSubmodule_le Φ_L (hD_le y))
      have hmg : Pi.single τ ((m : 𝓞 L) * (gL 𝔓 * c)) ∈ cyclicIntLattice Φ_L := by
        have hadd := (cyclicIntLattice Φ_L).add_mem hm_mul
          ((cyclicIntLattice Φ_L).smul_mem ((m : 𝓞 L) * gL 𝔓) hw)
        have h_id : (m : 𝓞 L) • (Pi.single τ (gL 𝔓 * c) - gL 𝔓 • w) +
            ((m : 𝓞 L) * gL 𝔓) • w = Pi.single τ ((m : 𝓞 L) * (gL 𝔓 * c)) := by
          ext σ
          by_cases hστ : σ = τ
          · subst hστ; simp; ring
          · simp [Pi.single_eq_of_ne hστ]; ring
        rwa [h_id] at hadd
      have hc_a : r * (m : 𝓞 L) * gL 𝔓 * c ∈ eigenlineIdeal Φ_L τ := by
        change Pi.single τ (r * (m : 𝓞 L) * gL 𝔓 * c) ∈ cyclicIntLattice Φ_L
        have hr_mem := (cyclicIntLattice Φ_L).smul_mem r hmg
        have h_id2 : r • Pi.single τ ((m : 𝓞 L) * (gL 𝔓 * c)) =
            Pi.single τ (r * (m : 𝓞 L) * gL 𝔓 * c) := by
          ext σ
          by_cases hστ : σ = τ
          · subst hστ; simp; ring
          · simp [Pi.single_eq_of_ne hστ]
        rwa [h_id2] at hr_mem
      have hc_b : c - r * (m : 𝓞 L) * gL 𝔓 * c ∈ 𝔓.asIdeal ^ M := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        change π (c - r * (m : 𝓞 L) * gL 𝔓 * c) = 0
        rw [map_sub, map_mul, map_mul, hrm_one, one_mul, hgL_one, one_mul, sub_self]
      exact ⟨r * (m : 𝓞 L) * gL 𝔓 * c, hc_a, c - r * (m : 𝓞 L) * gL 𝔓 * c, hc_b, by ring⟩
  -- Deduce `multiplicity 𝔓.asIdeal (eigenlineIdeal Φ_L τ) = e_exp` from `eigenlineIdeal ⊔ 𝔓^M = 𝔓^e_exp` with `e_exp < M`!
  have hle_e : e_exp ≤ multiplicity 𝔓.asIdeal (eigenlineIdeal Φ_L τ) := by
    rw [← hfm.pow_dvd_iff_le_multiplicity, Ideal.dvd_iff_le]
    exact le_sup_left.trans hsup_eq.le
  have hlt_succ : ¬(e_exp + 1 ≤ multiplicity 𝔓.asIdeal (eigenlineIdeal Φ_L τ)) := by
    intro hge
    have hdvd : 𝔓.asIdeal ^ (e_exp + 1) ∣ eigenlineIdeal Φ_L τ :=
      hfm.pow_dvd_iff_le_multiplicity.2 hge
    have hle1 : eigenlineIdeal Φ_L τ ≤ 𝔓.asIdeal ^ (e_exp + 1) := Ideal.dvd_iff_le.1 hdvd
    have hle2 : 𝔓.asIdeal ^ M ≤ 𝔓.asIdeal ^ (e_exp + 1) := Ideal.pow_le_pow_right hM_gt
    have hle_sup : 𝔓.asIdeal ^ e_exp ≤ 𝔓.asIdeal ^ (e_exp + 1) := hsup_eq ▸ sup_le hle1 hle2
    have h_dvd_pow : 𝔓.asIdeal ^ (e_exp + 1) ∣ 𝔓.asIdeal ^ e_exp := Ideal.dvd_iff_le.2 hle_sup
    rw [pow_succ] at h_dvd_pow
    have h_dvd_one : 𝔓.asIdeal ∣ 1 := by
      have h1 : 𝔓.asIdeal ^ e_exp * 𝔓.asIdeal ∣ 𝔓.asIdeal ^ e_exp * 1 := by simpa using h_dvd_pow
      exact (mul_dvd_mul_iff_left (pow_ne_zero e_exp 𝔓.ne_bot)).1 h1
    have htop : (⊤ : Ideal (𝓞 L)) ≤ 𝔓.asIdeal := Ideal.dvd_iff_le.1 (by simpa [Ideal.one_eq_top] using h_dvd_one)
    exact 𝔓.isPrime.ne_top (top_le_iff.1 htop)
  omega

/-! ### §2d. Exact `p`-adic Embedding-Product Formulas (`placeOfAlgHom` & `algEmbFiber`) -/

/-- The finite place of an arbitrary number field `K` induced by `New.ιₚ ∘ emb : K →+* ℂ_[p]`
(depends on the exact embedding `emb : K →ₐ[ℚ] ℂ`, NOT just `InfinitePlace.mk emb`). -/
def placeOfAlgHom {K : Type} [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]
    [New.PadicPlace p] (emb : K →ₐ[ℚ] ℂ) : New.FinPlace K where
  asIdeal :=
    { carrier := { x : 𝓞 K | ‖(New.ιₚ (emb (x : K)) : ℂ_[p])‖ < 1 }
      add_mem' := fun {a b} ha hb ↦ by
        change ‖(New.ιₚ (emb ((a + b : 𝓞 K) : K)) : ℂ_[p])‖ < 1
        rw [show ((a + b : 𝓞 K) : K) = (a : K) + (b : K) from rfl, map_add, map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun r {a} ha ↦ by
        change ‖(New.ιₚ (emb ((r * a : 𝓞 K) : K)) : ℂ_[p])‖ < 1
        rw [show ((r * a : 𝓞 K) : K) = (r : K) * (a : K) from rfl, map_mul, map_mul, norm_mul]
        have hr : ‖(New.ιₚ (emb (r : K)) : ℂ_[p])‖ ≤ 1 :=
          New.norm_le_one_of_isIntegral New.ιₚ (r.2.map emb.toRingHom.toIntAlgHom)
        exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans_lt ha }
  isPrime := by
    refine ⟨?_, fun {a b} hab ↦ ?_⟩
    · intro htop
      have h1 : (1 : 𝓞 K) ∈ (⊤ : Ideal (𝓞 K)) := trivial
      rw [← htop] at h1
      change ‖(New.ιₚ (emb (1 : K)) : ℂ_[p])‖ < 1 at h1
      simp at h1
    · change ‖(New.ιₚ (emb ((a * b : 𝓞 K) : K)) : ℂ_[p])‖ < 1 at hab
      rw [show ((a * b : 𝓞 K) : K) = (a : K) * (b : K) from rfl, map_mul, map_mul, norm_mul] at hab
      by_contra hnot
      push Not at hnot
      have ha : 1 ≤ ‖(New.ιₚ (emb (a : K)) : ℂ_[p])‖ := not_lt.1 hnot.1
      have hb : 1 ≤ ‖(New.ιₚ (emb (b : K)) : ℂ_[p])‖ := not_lt.1 hnot.2
      have hmul : 1 ≤ ‖(New.ιₚ (emb (a : K)) : ℂ_[p])‖ * ‖(New.ιₚ (emb (b : K)) : ℂ_[p])‖ :=
        one_le_mul_of_one_le_of_one_le ha hb
      linarith
  ne_bot := by
    intro hbot
    have hp_mem : (p : 𝓞 K) ∈ ({ x : 𝓞 K | ‖(New.ιₚ (emb (x : K)) : ℂ_[p])‖ < 1 } : Set (𝓞 K)) := by
      change ‖(New.ιₚ (emb ((p : 𝓞 K) : K)) : ℂ_[p])‖ < 1
      have hcast : ((p : 𝓞 K) : K) = (p : K) := rfl
      rw [hcast, map_natCast, map_natCast, New.norm_p_eq_inv]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    have hmem : (p : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := hbot ▸ hp_mem
    rw [Ideal.mem_bot] at hmem
    exact hp.out.ne_zero (Nat.cast_eq_zero.1 hmem)

lemma mem_placeOfAlgHom_iff {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    [New.PadicPlace p] (emb : K →ₐ[ℚ] ℂ) (x : 𝓞 K) :
    x ∈ (placeOfAlgHom p emb).asIdeal ↔ ‖(New.ιₚ (emb (x : K)) : ℂ_[p])‖ < 1 := Iff.rfl

lemma norm_eq_one_of_notMem_placeOfAlgHom {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    [New.PadicPlace p] (emb : K →ₐ[ℚ] ℂ) {x : 𝓞 K} (hx : x ∉ (placeOfAlgHom p emb).asIdeal) :
    ‖(New.ιₚ (emb (x : K)) : ℂ_[p])‖ = 1 :=
  le_antisymm (New.norm_le_one_of_isIntegral New.ιₚ (x.2.map emb.toRingHom.toIntAlgHom))
    (not_lt.1 hx)

lemma placeOfAlgHom_mem_finPlacesAbove {K : Type} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]
    [New.PadicPlace p] (emb : K →ₐ[ℚ] ℂ) :
    placeOfAlgHom p emb ∈ New.finPlacesAbove K p := by
  rw [New.mem_finPlacesAbove_iff hp.out, mem_placeOfAlgHom_iff]
  have hcast : ((p : 𝓞 K) : K) = (p : K) := rfl
  rw [hcast, map_natCast, map_natCast, New.norm_p_eq_inv]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

lemma placeBelowHom_placeOfAlgHom (f : E →+* L) {p : ℕ} [Fact p.Prime] [New.PadicPlace p]
    (emb : L →ₐ[ℚ] ℂ) :
    placeBelowHom f (placeOfAlgHom p emb) = placeOfAlgHom p (emb.comp f.toRatAlgHom) := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext x
  rfl

/-- All `ℚ`-algebra embeddings `K →ₐ[ℚ] ℂ` inducing the finite place `q` under `New.ιₚ`. -/
def algEmbFiber (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] [New.PadicPlace p]
    (q : New.FinPlace K) : Finset (K →ₐ[ℚ] ℂ) :=
  Finset.univ.filter fun emb : K →ₐ[ℚ] ℂ ↦ placeOfAlgHom p emb = q

/-- `Ideal.absNorm q.asIdeal = p ^ q.asIdeal.inertiaDeg ℤ` for any `q ∈ finPlacesAbove K p`. -/
lemma absNorm_eq_pow_inertiaDeg {K : Type} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]
    {q : New.FinPlace K} (hq : q ∈ New.finPlacesAbove K p) :
    Ideal.absNorm q.asIdeal = p ^ q.asIdeal.inertiaDeg ℤ := by
  have hp_mem : (p : 𝓞 K) ∈ q.asIdeal := (New.mem_finPlacesAbove_iff hp.out).1 hq
  have hunder : q.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
    have hprime_p : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Int.prime_iff_natAbs_prime.2 (by simpa using hp.out)).irreducible
    have hle : Ideal.span {(p : ℤ)} ≤ q.asIdeal.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem]
      change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ q.asIdeal
      simpa using hp_mem
    have hne_top : q.asIdeal.under ℤ ≠ ⊤ := by
      intro htop
      have h1 : (1 : ℤ) ∈ q.asIdeal.under ℤ := by rw [htop]; trivial
      have h1' : (1 : 𝓞 K) ∈ q.asIdeal := by simpa using h1
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1' isUnit_one)
    exact (hprime_p.eq_of_le hne_top hle).symm
  have hpow := (q.asIdeal.under ℤ).absNorm_pow_inertiaDeg q.asIdeal
  rw [hunder, Ideal.absNorm_span_singleton, Algebra.norm_self] at hpow
  simpa using hpow.symm

/-- Exact `p`-adic norm of `emb (x : K)` raised to `e_q` for any `emb ∈ algEmbFiber K p q` and `x ≠ 0`. -/
lemma norm_iota_emb_pow_ramificationIdx_eq {K : Type} [Field K] [NumberField K]
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] {q : New.FinPlace K}
    (hq : q ∈ New.finPlacesAbove K p) {emb : K →ₐ[ℚ] ℂ} (hemb : emb ∈ algEmbFiber K p q)
    {x : 𝓞 K} (hx : x ≠ 0) :
    ‖(New.ιₚ (emb (x : K)) : ℂ_[p])‖ ^ q.asIdeal.ramificationIdx ℤ =
      ((p : ℝ)⁻¹) ^ placeVal q x := by
  set e : ℕ := q.asIdeal.ramificationIdx ℤ
  set v : ℕ := placeVal q x
  have hplace : placeOfAlgHom p emb = q := (Finset.mem_filter.1 hemb).2
  have hxe_val : placeVal q (x ^ e) = e * v := by
    have h_pow_val : ∀ n : ℕ, placeVal q (x ^ n) = n * placeVal q x := by
      intro n
      induction n with
      | zero =>
        simp only [pow_zero, zero_mul]
        have h1 : ¬q.asIdeal ^ 1 ∣ Ideal.span {(1 : 𝓞 K)} := by
          rw [pow_one, Ideal.span_singleton_one, Ideal.dvd_iff_le, top_le_iff]
          exact q.isPrime.ne_top
        have hle := (pow_dvd_span_singleton_iff q one_ne_zero 1).not.1 h1
        omega
      | succ r ihr =>
        rw [pow_succ, placeVal_mul q (pow_ne_zero r hx) hx, ihr, Nat.add_mul, one_mul]
    exact h_pow_val e
  have hp_val : placeVal q (p : 𝓞 K) = e := by
    have hspan_p : Ideal.span {(p : 𝓞 K)} =
        ∏ q' ∈ New.finPlacesAbove K p, q'.asIdeal ^ (q'.asIdeal.ramificationIdx ℤ) :=
      ERH.YuanZhangDisc.span_natCast_eq_prod_finPlacesAbove
    have hp_ne : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    have hsplit : Ideal.span {(p : 𝓞 K)} =
        q.asIdeal ^ e * ∏ q' ∈ (New.finPlacesAbove K p).erase q, q'.asIdeal ^ (q'.asIdeal.ramificationIdx ℤ) := by
      rw [hspan_p, ← Finset.mul_prod_erase _ _ hq]
    have hge : e ≤ placeVal q (p : 𝓞 K) :=
      (pow_dvd_span_singleton_iff q hp_ne e).1 ⟨_, hsplit⟩
    have hlt : ¬(e + 1 ≤ placeVal q (p : 𝓞 K)) := by
      intro hge1
      have hdvd : q.asIdeal ^ (e + 1) ∣ Ideal.span {(p : 𝓞 K)} :=
        (pow_dvd_span_singleton_iff q hp_ne (e + 1)).2 hge1
      rw [hsplit, pow_succ] at hdvd
      have hdvd' : q.asIdeal ∣ ∏ q' ∈ (New.finPlacesAbove K p).erase q,
          q'.asIdeal ^ (q'.asIdeal.ramificationIdx ℤ) :=
        (mul_dvd_mul_iff_left (pow_ne_zero e q.ne_bot)).1 hdvd
      have hq_prime : Prime q.asIdeal := Ideal.prime_of_isPrime q.ne_bot q.isPrime
      obtain ⟨q', hq'_mem, hq'_dvd⟩ := hq_prime.exists_mem_finset_dvd hdvd'
      have hq'_dvd1 : q.asIdeal ∣ q'.asIdeal := hq_prime.dvd_of_dvd_pow hq'_dvd
      have hq'_le : q'.asIdeal ≤ q.asIdeal := Ideal.dvd_iff_le.1 hq'_dvd1
      have hq'_eq : q'.asIdeal = q.asIdeal :=
        (q'.isPrime.isMaximal q'.ne_bot).eq_of_le q.isPrime.ne_top hq'_le
      exact (Finset.mem_erase.1 hq'_mem).1 (IsDedekindDomain.HeightOneSpectrum.ext hq'_eq)
    omega
  have hpv_val : placeVal q ((p : 𝓞 K) ^ v) = e * v := by
    have hp_ne : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    have h_pow_val : ∀ n : ℕ, placeVal q ((p : 𝓞 K) ^ n) = n * placeVal q (p : 𝓞 K) := by
      intro n
      induction n with
      | zero =>
        simp only [pow_zero, zero_mul]
        have h1 : ¬q.asIdeal ^ 1 ∣ Ideal.span {(1 : 𝓞 K)} := by
          rw [pow_one, Ideal.span_singleton_one, Ideal.dvd_iff_le, top_le_iff]
          exact q.isPrime.ne_top
        have hle := (pow_dvd_span_singleton_iff q one_ne_zero 1).not.1 h1
        omega
      | succ r ihr =>
        rw [pow_succ, placeVal_mul q (pow_ne_zero r hp_ne) hp_ne, ihr, Nat.add_mul, one_mul]
    rw [h_pow_val v, hp_val, mul_comm]
  -- Factor `Ideal.span {(p : 𝓞 K) ^ v} = q ^ (e * v) * J₂` with `J₂ ≰ q`, pick `u ∈ J₂ \ q`, so `u * x ^ e = p ^ v * w` with `w ∉ q`!
  have hpv_ne : (p : 𝓞 K) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hxe_ne : x ^ e ≠ 0 := pow_ne_zero e hx
  obtain ⟨J₁, hJ₁⟩ := (pow_dvd_span_singleton_iff q hxe_ne (e * v)).2 hxe_val.ge
  obtain ⟨J₂, hJ₂⟩ := (pow_dvd_span_singleton_iff q hpv_ne (e * v)).2 hpv_val.ge
  have hJ₂_not : ¬J₂ ≤ q.asIdeal := by
    intro hle
    have h1 : q.asIdeal ^ (e * v + 1) ∣ Ideal.span {((p : 𝓞 K) ^ v)} := by
      rw [hJ₂, pow_succ]
      exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.2 hle)
    have h2 := (pow_dvd_span_singleton_iff q hpv_ne (e * v + 1)).1 h1
    omega
  obtain ⟨u, hu_J₂, hu_not_q⟩ := IsConcreteLE.not_le_iff_exists.1 hJ₂_not
  have hux_mem : u * x ^ e ∈ Ideal.span {((p : 𝓞 K) ^ v)} := by
    have h1 : Ideal.span {u * x ^ e} ≤ Ideal.span {((p : 𝓞 K) ^ v)} := by
      rw [← Ideal.span_singleton_mul_span_singleton, hJ₁, hJ₂, ← mul_assoc, mul_comm (Ideal.span {u})]
      calc q.asIdeal ^ (e * v) * Ideal.span {u} * J₁
          ≤ q.asIdeal ^ (e * v) * Ideal.span {u} := Ideal.mul_le_left
        _ ≤ q.asIdeal ^ (e * v) * J₂ := Ideal.mul_mono le_rfl ((Ideal.span_singleton_le_iff_mem J₂).2 hu_J₂)
    exact h1 (Ideal.subset_span rfl)
  obtain ⟨w, hw_eq⟩ := Ideal.mem_span_singleton.1 hux_mem
  have hu_ne : u ≠ 0 := fun h0 ↦ hu_not_q (h0 ▸ q.asIdeal.zero_mem)
  have hw_ne : w ≠ 0 := fun h0 ↦ mul_ne_zero hu_ne hxe_ne (by rw [hw_eq, h0, mul_zero])
  have hu_val : placeVal q u = 0 := by
    by_contra hne
    have hmem : u ∈ q.asIdeal ^ 1 := (mem_pow_iff_le_placeVal q hu_ne 1).2 (Nat.pos_of_ne_zero hne)
    rw [pow_one] at hmem
    exact hu_not_q hmem
  have hw_val : placeVal q w = 0 := by
    have hval_eq := congrArg (placeVal q) hw_eq
    rw [placeVal_mul q hu_ne hxe_ne, placeVal_mul q hpv_ne hw_ne, hu_val, zero_add, hxe_val, hpv_val] at hval_eq
    omega
  have hw_not_q : w ∉ q.asIdeal := by
    intro hwq
    have h1 := (mem_pow_iff_le_placeVal q hw_ne 1).1 (by simpa using hwq)
    omega
  have hu_norm : ‖(New.ιₚ (emb (u : K)) : ℂ_[p])‖ = 1 :=
    norm_eq_one_of_notMem_placeOfAlgHom emb (hplace.symm ▸ hu_not_q)
  have hw_norm : ‖(New.ιₚ (emb (w : K)) : ℂ_[p])‖ = 1 :=
    norm_eq_one_of_notMem_placeOfAlgHom emb (hplace.symm ▸ hw_not_q)
  have hnorm_eq := congrArg (fun z : 𝓞 K ↦ ‖(New.ιₚ (emb (z : K)) : ℂ_[p])‖) hw_eq
  have h_lhs : ‖(New.ιₚ (emb ((u * x ^ e : 𝓞 K) : K)) : ℂ_[p])‖ =
      ‖(New.ιₚ (emb (x : K)) : ℂ_[p])‖ ^ e := by
    rw [show ((u * x ^ e : 𝓞 K) : K) = (u : K) * (x : K) ^ e from by simp,
      map_mul, map_pow, map_mul, map_pow, norm_mul, norm_pow, hu_norm, one_mul]
  have h_rhs : ‖(New.ιₚ (emb (((p : 𝓞 K) ^ v * w : 𝓞 K) : K)) : ℂ_[p])‖ =
      ((p : ℝ)⁻¹) ^ v := by
    rw [show (((p : 𝓞 K) ^ v * w : 𝓞 K) : K) = (p : K) ^ v * (w : K) from by simp,
      map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast, norm_mul, norm_pow,
      New.norm_p_eq_inv, hw_norm, mul_one]
  rw [h_lhs, h_rhs] at hnorm_eq
  exact hnorm_eq

/-- Exact cardinality of `algEmbFiber K p q` for ANY number field `K` and `q ∈ finPlacesAbove K p`. -/
theorem card_algEmbFiber_eq_localDeg {K : Type} [Field K] [NumberField K]
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] {q : New.FinPlace K}
    (hq : q ∈ New.finPlacesAbove K p) :
    (algEmbFiber K p q).card = q.localDeg := by
  -- Build a `p`-local uniformizer `a : 𝓞 K` with `placeVal q a = 1` and `a ∉ q'` for `q' ≠ q` above `p`.
  have hlt : q.asIdeal ^ 2 < q.asIdeal := by
    refine lt_of_le_of_ne (Ideal.pow_le_self (by decide)) fun heq ↦ ?_
    have hdvd : q.asIdeal ^ 2 ∣ q.asIdeal ^ 1 := by rw [heq, pow_one]
    rw [sq, pow_one] at hdvd
    have hdvd1 : q.asIdeal ∣ 1 := (mul_dvd_mul_iff_left q.ne_bot).1 (by simpa using hdvd)
    exact q.isPrime.ne_top (top_le_iff.1 (Ideal.dvd_iff_le.1 (by simpa [Ideal.one_eq_top] using hdvd1)))
  obtain ⟨π₀, hπ₀_mem, hπ₀_not⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨g, hg⟩ := exists_crt_idempotents_above (K := K) (p := p) 2
  let a : 𝓞 K := g q * π₀ + (1 - g q)
  have he_pos : 1 ≤ q.asIdeal.ramificationIdx ℤ := q.asIdeal.ramificationIdx_pos ℤ
  have hgq_sub : g q - 1 ∈ q.asIdeal ^ 2 :=
    Ideal.pow_le_pow_right (Nat.le_mul_of_pos_right 2 he_pos) (hg q hq).1
  have ha_sub : a - π₀ ∈ q.asIdeal ^ 2 := by
    have h_id : a - π₀ = (g q - 1) * (π₀ - 1) := by dsimp only [a]; ring
    rw [h_id]
    exact Ideal.mul_mem_right _ _ hgq_sub
  have ha_mem : a ∈ q.asIdeal := by
    have h_eq : a = π₀ + (a - π₀) := by ring
    rw [h_eq]
    exact Ideal.add_mem _ hπ₀_mem (Ideal.pow_le_self (by decide) ha_sub)
  have ha_not_sq : a ∉ q.asIdeal ^ 2 := by
    intro hsq
    apply hπ₀_not
    have h_eq : π₀ = a - (a - π₀) := by ring
    rw [h_eq]
    exact Ideal.sub_mem _ hsq ha_sub
  have ha_ne : a ≠ 0 := fun h0 ↦ ha_not_sq (h0 ▸ (q.asIdeal ^ 2).zero_mem)
  have ha_val : placeVal q a = 1 := by
    have hge : 1 ≤ placeVal q a := (mem_pow_iff_le_placeVal q ha_ne 1).1 (by simpa using ha_mem)
    have hlt2 : ¬(2 ≤ placeVal q a) := fun h2 ↦ ha_not_sq ((mem_pow_iff_le_placeVal q ha_ne 2).2 h2)
    omega
  have ha_not_other (q' : New.FinPlace K) (hq' : q' ∈ New.finPlacesAbove K p) (hne : q' ≠ q) :
      a ∉ q'.asIdeal := by
    have hgq' : g q ∈ q'.asIdeal :=
      Ideal.pow_le_self (by have := q'.asIdeal.ramificationIdx_pos ℤ; omega) ((hg q hq).2 q' hq' hne)
    intro haq'
    have h1 : (1 : 𝓞 K) ∈ q'.asIdeal := by
      have h_eq : (1 : 𝓞 K) = a - g q * (π₀ - 1) := by dsimp only [a]; ring
      rw [h_eq]
      exact Ideal.sub_mem _ haq' (Ideal.mul_mem_right _ _ hgq')
    exact q'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  -- Compute `∏ emb : K →ₐ[ℚ] ℂ, ‖ιₚ (emb a)‖` in two ways!
  have hprod_one : (∏ emb : K →ₐ[ℚ] ℂ, ‖(New.ιₚ (emb (a : K)) : ℂ_[p])‖) ^ q.asIdeal.ramificationIdx ℤ =
      ((p : ℝ)⁻¹) ^ (algEmbFiber K p q).card := by
    have hsplit : (∏ emb : K →ₐ[ℚ] ℂ, ‖(New.ιₚ (emb (a : K)) : ℂ_[p])‖) =
        ∏ emb ∈ algEmbFiber K p q, ‖(New.ιₚ (emb (a : K)) : ℂ_[p])‖ := by
      rw [← Finset.prod_subset (Finset.subset_univ (algEmbFiber K p q))]
      intro emb _ hnot
      have hne : placeOfAlgHom p emb ≠ q := fun h ↦ hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      exact norm_eq_one_of_notMem_placeOfAlgHom emb
        (ha_not_other _ (placeOfAlgHom_mem_finPlacesAbove emb) hne)
    rw [hsplit, ← Finset.prod_pow]
    have heach (emb : K →ₐ[ℚ] ℂ) (hemb : emb ∈ algEmbFiber K p q) :
        ‖(New.ιₚ (emb (a : K)) : ℂ_[p])‖ ^ q.asIdeal.ramificationIdx ℤ = (p : ℝ)⁻¹ := by
      rw [norm_iota_emb_pow_ramificationIdx_eq hq hemb ha_ne, ha_val, pow_one]
    rw [Finset.prod_congr rfl heach, Finset.prod_const]
  have hprod_two : ∏ emb : K →ₐ[ℚ] ℂ, ‖(New.ιₚ (emb (a : K)) : ℂ_[p])‖ =
      ((p : ℝ)⁻¹) ^ q.asIdeal.inertiaDeg ℤ := by
    have hnorm_prod : ∏ emb : K →ₐ[ℚ] ℂ, ‖(New.ιₚ (emb (a : K)) : ℂ_[p])‖ =
        ‖((Ideal.span {a}).absNorm : ℂ_[p])‖ := by
      rw [← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ (a : K),
        ← Algebra.coe_norm_int a]
      have h1 : (New.ιₚ (algebraMap ℚ ℂ ((Algebra.norm ℤ a : ℤ) : ℚ)) : ℂ_[p]) =
          ((Algebra.norm ℤ a : ℤ) : ℂ_[p]) := by simp
      rw [h1, Ideal.absNorm_span_singleton]
      rcases Int.natAbs_eq (Algebra.norm ℤ a) with h | h
      · conv_lhs => rw [h]; rw [Int.cast_natCast]
      · conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast, norm_neg]
    rw [hnorm_prod]
    -- Factor `Ideal.span {a} = q * J` where `J` is coprime to every `q' ∈ finPlacesAbove K p`, so `p ∤ J.absNorm`!
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem q.asIdeal).2 ha_mem)
    have hJ_ne : J ≠ ⊥ := fun h0 ↦ by
      rw [h0, Ideal.mul_bot] at hJ
      exact ha_ne (Ideal.span_singleton_eq_bot.1 hJ)
    have hJ_cop_p : p.Coprime J.absNorm := by
      rw [hp.out.coprime_iff_not_dvd]
      intro hpJ
      -- Some prime factor `q'` of `J` has `p ∣ q'.absNorm`, hence `q' ∈ finPlacesAbove K p` and `a ∈ q'`, contradiction!
      have hprod_nf : (UniqueFactorizationMonoid.normalizedFactors J).prod = J :=
        associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hJ_ne)
      have h_abs : J.absNorm = ((UniqueFactorizationMonoid.normalizedFactors J).map Ideal.absNorm).prod := by
        conv_lhs => rw [← hprod_nf]
        rw [map_multiset_prod]
      rw [h_abs] at hpJ
      obtain ⟨n, hn_mem, hpn⟩ := hp.out.prime.exists_mem_multiset_dvd hpJ
      rw [Multiset.mem_map] at hn_mem
      obtain ⟨P, hP_nf, rfl⟩ := hn_mem
      have hP_prime : P.IsPrime :=
        Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P hP_nf)
      have hP_ne : P ≠ ⊥ := (UniqueFactorizationMonoid.prime_of_normalized_factor P hP_nf).ne_zero
      let q' : New.FinPlace K := ⟨P, hP_prime, hP_ne⟩
      have hJ_le_P : J ≤ P := Ideal.dvd_iff_le.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP_nf)
      have hq'_mem : q' ∈ New.finPlacesAbove K p := by
        rw [New.mem_finPlacesAbove_iff hp.out]
        have hp_abs : (Ideal.absNorm P : 𝓞 K) ∈ P := Ideal.absNorm_mem P
        have hP_under : (P.under ℤ).absNorm ^ P.inertiaDeg ℤ = P.absNorm :=
          (P.under ℤ).absNorm_pow_inertiaDeg P
        have hP_under_prime : (P.under ℤ).absNorm.Prime := by
          have hne_bot : P.under ℤ ≠ ⊥ := by
            intro h0
            have hne : P.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 hP_ne
            have hmem_u : (P.absNorm : ℤ) ∈ P.under ℤ := by
              show algebraMap ℤ (𝓞 K) (P.absNorm : ℤ) ∈ P
              simpa using hp_abs
            rw [h0, Ideal.mem_bot] at hmem_u
            exact hne (Int.natCast_eq_zero.1 hmem_u)
          have hpr : (P.under ℤ).IsPrime := Ideal.IsPrime.under ℤ P
          have hspan : P.under ℤ = Ideal.span {Submodule.IsPrincipal.generator (P.under ℤ)} :=
            (Submodule.IsPrincipal.span_singleton_generator (P.under ℤ)).symm
          rw [hspan, Ideal.absNorm_span_singleton, Algebra.norm_self]
          have hpi : Prime (Submodule.IsPrincipal.generator (P.under ℤ)) :=
            (Ideal.span_singleton_prime (fun h0 ↦ hne_bot (by rw [hspan, h0, Ideal.span_singleton_zero]))).1
              (hspan ▸ hpr)
          exact Int.prime_iff_natAbs_prime.1 hpi
        rw [← hP_under] at hpn
        have hp_eq : p = (P.under ℤ).absNorm :=
          (Nat.prime_dvd_prime_iff_eq hp.out hP_under_prime).1 (hp.out.dvd_of_dvd_pow hpn)
        have hmem_under : ((P.under ℤ).absNorm : ℤ) ∈ P.under ℤ := by
          have := Ideal.absNorm_mem (P.under ℤ)
          simpa using this
        rw [← hp_eq] at hmem_under
        change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ P at hmem_under
        simpa using hmem_under
      by_cases hqq' : q' = q
      · subst hqq'
        apply ha_not_sq
        rw [← Ideal.span_singleton_le_iff_mem, hJ, sq]
        exact Ideal.mul_mono le_rfl hJ_le_P
      · apply ha_not_other q' hq'_mem hqq'
        have ha_J : Ideal.span {a} ≤ J := hJ ▸ Ideal.mul_le_right
        exact hJ_le_P (ha_J (Ideal.subset_span rfl))
    rw [hJ, map_mul, Nat.cast_mul, norm_mul, hJ_cop_p.norm_natCast_eq_one ℂ_[p], mul_one,
      absNorm_eq_pow_inertiaDeg hq, Nat.cast_pow, norm_pow, New.norm_p_eq_inv]
  rw [hprod_two, ← pow_mul] at hprod_one
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by positivity)
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hexp : q.asIdeal.inertiaDeg ℤ * q.asIdeal.ramificationIdx ℤ = (algEmbFiber K p q).card := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_lt_pow_right_of_lt_one₀ hinv_pos hinv_lt hlt
      linarith
    · have := pow_lt_pow_right_of_lt_one₀ hinv_pos hinv_lt hgt
      linarith
  have hdeg : q.localDeg = q.asIdeal.inertiaDeg ℤ * q.asIdeal.ramificationIdx ℤ := by
    simp [New.FinPlace.localDeg, mul_comm]
  omega

/-- Exact fiber-product identity: for ANY number field `K`, `q ∈ finPlacesAbove K p`, and nonzero `x : 𝓞 K`,
`∏ emb ∈ algEmbFiber K p q, ‖ιₚ (emb x)‖ = ((Ideal.absNorm q.asIdeal) ^ placeVal q x)⁻¹`. -/
theorem prod_algEmbFiber_norm_iota_eq {K : Type} [Field K] [NumberField K]
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p] {q : New.FinPlace K}
    (hq : q ∈ New.finPlacesAbove K p) {x : 𝓞 K} (hx : x ≠ 0) :
    ∏ emb ∈ algEmbFiber K p q, ‖(New.ιₚ (emb (x : K)) : ℂ_[p])‖ =
      (((Ideal.absNorm q.asIdeal) ^ placeVal q x : ℕ) : ℝ)⁻¹ := by
  set e : ℕ := q.asIdeal.ramificationIdx ℤ
  have he_pos : 0 < e := q.asIdeal.ramificationIdx_pos ℤ
  have hpow : (∏ emb ∈ algEmbFiber K p q, ‖(New.ιₚ (emb (x : K)) : ℂ_[p])‖) ^ e =
      ((((Ideal.absNorm q.asIdeal) ^ placeVal q x : ℕ) : ℝ)⁻¹) ^ e := by
    rw [← Finset.prod_pow]
    have heach (emb : K →ₐ[ℚ] ℂ) (hemb : emb ∈ algEmbFiber K p q) :
        ‖(New.ιₚ (emb (x : K)) : ℂ_[p])‖ ^ e = ((p : ℝ)⁻¹) ^ placeVal q x :=
      norm_iota_emb_pow_ramificationIdx_eq hq hemb hx
    rw [Finset.prod_congr rfl heach, Finset.prod_const, card_algEmbFiber_eq_localDeg hq,
      absNorm_eq_pow_inertiaDeg hq, ← pow_mul, Nat.cast_pow, Nat.cast_pow, inv_pow, inv_pow,
      ← pow_mul, ← pow_mul]
    congr 2
    simp only [New.FinPlace.localDeg]
    ring
  have hlhs_nn : 0 ≤ ∏ emb ∈ algEmbFiber K p q, ‖(New.ιₚ (emb (x : K)) : ℂ_[p])‖ :=
    Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hrhs_nn : 0 ≤ (((Ideal.absNorm q.asIdeal) ^ placeVal q x : ℕ) : ℝ)⁻¹ := by positivity
  exact (pow_left_inj₀ hlhs_nn hrhs_nn he_pos.ne').1 hpow

/-- **Exact `p`-adic embedding-product formula for `[A_Φ : R_Φ]^2`:**
valid for ANY finite `S`, ANY number fields `E, L`, ANY injective `Φ_L : S → (E →+* L)`, ANY prime `p`,
and ANY local monogenic generators `α` at `q ∈ finPlacesAbove E p`. -/
theorem norm_card_cyclicIntLattice_sq_eq_prod_emb
    {Φ_L : S → (E →+* L)} (hΦ_inj : Function.Injective Φ_L)
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (α : New.FinPlace E → 𝓞 E)
    (hα_span : ∀ q ∈ New.finPlacesAbove E p, ∀ (K : ℕ) (x : 𝓞 E),
      ∃ c : Fin q.localDeg → ℤ,
        x - ∑ j : Fin q.localDeg, c j • (α q) ^ (j : ℕ) ∈
          q.asIdeal ^ (K * q.asIdeal.ramificationIdx ℤ)) :
    ‖((Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L) : ℕ) : ℂ_[p])‖ ^ 2 =
      ∏ emb : L →ₐ[ℚ] ℂ,
        ∏ q ∈ New.finPlacesAbove E p,
          ∏ τ₁ ∈ Finset.univ.filter (fun τ : S ↦ placeOfAlgHom p (emb.comp (Φ_L τ).toRatAlgHom) = q),
            ∏ τ₂ ∈ (Finset.univ.filter (fun τ : S ↦ placeOfAlgHom p (emb.comp (Φ_L τ).toRatAlgHom) = q)).erase τ₁,
              ‖(New.ιₚ (emb (Φ_L τ₁ (α q : E)) - emb (Φ_L τ₂ (α q : E))) : ℂ_[p])‖ := by
  obtain ⟨D, hD_pos, hD_le⟩ := exists_pos_nat_smul_top_le_eigenlineIntSubmodule hΦ_inj
  have : Finite ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L) :=
    finite_quotient_of_pos_nat_smul_le (cyclicIntLattice Φ_L) hD_pos
      (fun v ↦ eigenlineIntSubmodule_le Φ_L (hD_le v))
  set C := Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L)
  have hC_pos : 0 < C := Nat.card_pos
  -- Step 1: Express `‖(C : ℂ_[p])‖ ^ 2` via `p ^ C.factorization p`.
  have hC_norm : ‖(C : ℂ_[p])‖ ^ 2 = (((p ^ C.factorization p) ^ 2 : ℕ) : ℝ)⁻¹ := by
    have hfac : C = p ^ C.factorization p * (C / p ^ C.factorization p) :=
      (Nat.mul_div_cancel' (Nat.ordProj_dvd C p)).symm
    have hcop : p.Coprime (C / p ^ C.factorization p) := by
      rw [hp.out.coprime_iff_not_dvd]
      intro hdvd
      have hpow : p ^ (C.factorization p + 1) ∣ C := by
        rw [pow_succ]
        calc p ^ C.factorization p * p ∣ p ^ C.factorization p * (C / p ^ C.factorization p) :=
              mul_dvd_mul_left _ hdvd
          _ = C := hfac.symm
      have hle := (hp.out.pow_dvd_iff_le_factorization hC_pos.ne').1 hpow
      omega
    conv_lhs => rw [hfac]
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hcop.norm_natCast_eq_one ℂ_[p], mul_one,
      New.norm_p_eq_inv]
    push_cast
    rw [inv_pow, inv_pow, ← pow_mul, mul_comm]
  rw [hC_norm, (pow_factorization_card_cyclicIntLattice_and_eigenline hΦ_inj α hα_span).1]
  -- Step 2: Partition `emb : L →ₐ[ℚ] ℂ` by `𝔓 = placeOfAlgHom p emb ∈ finPlacesAbove L p`!
  have hpart : (Finset.univ : Finset (L →ₐ[ℚ] ℂ)) =
      (New.finPlacesAbove L p).biUnion (algEmbFiber L p) := by
    ext emb
    simp only [Finset.mem_univ, Finset.mem_biUnion, algEmbFiber, Finset.mem_filter, true_and, true_iff]
    exact ⟨placeOfAlgHom p emb, placeOfAlgHom_mem_finPlacesAbove emb, rfl⟩
  have hdisj : Set.PairwiseDisjoint (New.finPlacesAbove L p : Set (New.FinPlace L)) (algEmbFiber L p) := by
    intro 𝔓₁ _ 𝔓₂ _ hne
    exact Finset.disjoint_left.2 fun emb h1 h2 ↦
      hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  rw [show (∏ emb : L →ₐ[ℚ] ℂ,
      ∏ q ∈ New.finPlacesAbove E p,
        ∏ τ₁ ∈ Finset.univ.filter (fun τ : S ↦ placeOfAlgHom p (emb.comp (Φ_L τ).toRatAlgHom) = q),
          ∏ τ₂ ∈ (Finset.univ.filter (fun τ : S ↦ placeOfAlgHom p (emb.comp (Φ_L τ).toRatAlgHom) = q)).erase τ₁,
            ‖(New.ιₚ (emb (Φ_L τ₁ (α q : E)) - emb (Φ_L τ₂ (α q : E))) : ℂ_[p])‖) =
      ∏ 𝔓 ∈ New.finPlacesAbove L p, ∏ emb ∈ algEmbFiber L p 𝔓,
        ∏ q ∈ New.finPlacesAbove E p,
          ∏ τ₁ ∈ Finset.univ.filter (fun τ : S ↦ placeOfAlgHom p (emb.comp (Φ_L τ).toRatAlgHom) = q),
            ∏ τ₂ ∈ (Finset.univ.filter (fun τ : S ↦ placeOfAlgHom p (emb.comp (Φ_L τ).toRatAlgHom) = q)).erase τ₁,
              ‖(New.ιₚ (emb (Φ_L τ₁ (α q : E)) - emb (Φ_L τ₂ (α q : E))) : ℂ_[p])‖ by
    rw [← Finset.prod_biUnion hdisj, ← hpart]]
  rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun 𝔓 h𝔓 ↦ ?_
  -- For `emb ∈ algEmbFiber L p 𝔓`, `placeOfAlgHom p (emb.comp (Φ_L τ)) = placeBelowHom (Φ_L τ) 𝔓`!
  have hfilt_eq (emb : L →ₐ[ℚ] ℂ) (hemb : emb ∈ algEmbFiber L p 𝔓) (q : New.FinPlace E) :
      Finset.univ.filter (fun τ : S ↦ placeOfAlgHom p (emb.comp (Φ_L τ).toRatAlgHom) = q) =
        placeFiber Φ_L 𝔓 q := by
    have hP : placeOfAlgHom p emb = 𝔓 := (Finset.mem_filter.1 hemb).2
    ext τ
    simp only [placeFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← placeBelowHom_placeOfAlgHom (Φ_L τ) emb, hP]
  have hswap :
      (∏ emb ∈ algEmbFiber L p 𝔓,
        ∏ q ∈ New.finPlacesAbove E p,
          ∏ τ₁ ∈ Finset.univ.filter (fun τ : S ↦ placeOfAlgHom p (emb.comp (Φ_L τ).toRatAlgHom) = q),
            ∏ τ₂ ∈ (Finset.univ.filter (fun τ : S ↦ placeOfAlgHom p (emb.comp (Φ_L τ).toRatAlgHom) = q)).erase τ₁,
              ‖(New.ιₚ (emb (Φ_L τ₁ (α q : E)) - emb (Φ_L τ₂ (α q : E))) : ℂ_[p])‖) =
      ∏ q ∈ New.finPlacesAbove E p,
        ∏ τ₁ ∈ placeFiber Φ_L 𝔓 q,
          ∏ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
            ∏ emb ∈ algEmbFiber L p 𝔓,
              ‖(New.ιₚ (emb (((ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q) : 𝓞 L) : L))) : ℂ_[p])‖ := by
    have h1 :
        (∏ emb ∈ algEmbFiber L p 𝔓,
          ∏ q ∈ New.finPlacesAbove E p,
            ∏ τ₁ ∈ Finset.univ.filter (fun τ : S ↦ placeOfAlgHom p (emb.comp (Φ_L τ).toRatAlgHom) = q),
              ∏ τ₂ ∈ (Finset.univ.filter (fun τ : S ↦ placeOfAlgHom p (emb.comp (Φ_L τ).toRatAlgHom) = q)).erase τ₁,
                ‖(New.ιₚ (emb (Φ_L τ₁ (α q : E)) - emb (Φ_L τ₂ (α q : E))) : ℂ_[p])‖) =
        ∏ emb ∈ algEmbFiber L p 𝔓,
          ∏ q ∈ New.finPlacesAbove E p,
            ∏ τ₁ ∈ placeFiber Φ_L 𝔓 q,
              ∏ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
                ‖(New.ιₚ (emb (((ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q) : 𝓞 L) : L))) : ℂ_[p])‖ := by
      refine Finset.prod_congr rfl fun emb hemb ↦ Finset.prod_congr rfl fun q _ ↦ ?_
      rw [hfilt_eq emb hemb q]
      refine Finset.prod_congr rfl fun τ₁ _ ↦ Finset.prod_congr rfl fun τ₂ _ ↦ ?_
      congr 2
      change emb (Φ_L τ₁ (α q : E)) - emb (Φ_L τ₂ (α q : E)) =
        emb (Φ_L τ₁ (α q : E) - Φ_L τ₂ (α q : E))
      rw [map_sub]
    rw [h1, Finset.prod_comm]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun τ₁ _ ↦ Finset.prod_comm
  rw [hswap]
  have hprod_each (q : New.FinPlace E) (hq : q ∈ New.finPlacesAbove E p)
      (τ₁ : S) (hτ₁ : τ₁ ∈ placeFiber Φ_L 𝔓 q)
      (τ₂ : S) (hτ₂ : τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁) :
      ∏ emb ∈ algEmbFiber L p 𝔓,
        ‖(New.ιₚ (emb (((ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q) : 𝓞 L) : L))) : ℂ_[p])‖ =
        (((Ideal.absNorm 𝔓.asIdeal) ^
          placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q)) : ℕ) : ℝ)⁻¹ := by
    have hne : ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q) ≠ 0 :=
      sub_ne_zero.2 fun heq ↦ (Finset.mem_erase.1 hτ₂).1
        (injOn_ringOfIntegersHom_of_local_monogenic hΦ_inj (hα_span q hq) hτ₁
          (Finset.mem_erase.1 hτ₂).2 heq).symm
    exact prod_algEmbFiber_norm_iota_eq h𝔓 hne
  have h_rhs :
      (∏ q ∈ New.finPlacesAbove E p, ∏ τ₁ ∈ placeFiber Φ_L 𝔓 q, ∏ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
        ∏ emb ∈ algEmbFiber L p 𝔓,
          ‖(New.ιₚ (emb (((ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q) : 𝓞 L) : L))) : ℂ_[p])‖) =
      ∏ q ∈ New.finPlacesAbove E p, ∏ τ₁ ∈ placeFiber Φ_L 𝔓 q, ∏ τ₂ ∈ (placeFiber Φ_L 𝔓 q).erase τ₁,
        (((Ideal.absNorm 𝔓.asIdeal) ^
          placeVal 𝔓 (ringOfIntegersHom (Φ_L τ₁) (α q) - ringOfIntegersHom (Φ_L τ₂) (α q)) : ℕ) : ℝ)⁻¹ :=
    Finset.prod_congr rfl fun q hq ↦ Finset.prod_congr rfl fun τ₁ hτ₁ ↦
      Finset.prod_congr rfl fun τ₂ hτ₂ ↦ hprod_each q hq τ₁ hτ₁ τ₂ hτ₂
  rw [h_rhs]
  simp_rw [Finset.prod_inv_distrib, ← Nat.cast_prod, Finset.prod_pow_eq_pow_sum]

end GlobalFactorization

/-! ## §3. Relative Local Discriminant Fiber Product for Arbitrary Number-Field Extensions `K ⊆ E` -/

section RelativeDiscriminant

/-- **Existence of a `p`-local relative `𝓞 K`-basis of `𝓞 E`:**
for any number-field extension `K ⊆ E` and any prime `p`, there exist `d = [E : K]` elements
`e : Fin d → 𝓞 E` spanning `𝓞 E ⧸ (p ^ N) 𝓞 E` over `𝓞 K` for every `N : ℕ`, forming a `K`-basis
of `E`, and satisfying
`‖(Algebra.norm ℚ (Algebra.discr K (fun j ↦ (e j : E))) : ℂ_[p])‖ = ‖((Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 E)) : ℕ) : ℂ_[p])‖`. -/
theorem exists_rel_p_basis {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p] :
    ∃ e : Fin (Module.finrank K E) → 𝓞 E,
      (∀ (N : ℕ) (x : 𝓞 E), ∃ c : Fin (Module.finrank K E) → 𝓞 K,
        x - ∑ j : Fin (Module.finrank K E), algebraMap (𝓞 K) (𝓞 E) (c j) * e j ∈
          Ideal.span {((p : 𝓞 E) ^ N)}) ∧
      LinearIndependent K (fun j ↦ (e j : E)) ∧
      ‖(Algebra.norm ℚ (Algebra.discr K (fun j ↦ (e j : E))) : ℂ_[p])‖ =
        ‖((Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 E)) : ℕ) : ℂ_[p])‖ := by
  set d := Module.finrank K E
  -- Step 1: For each `r ∈ finPlacesAbove K p`, construct a basis of `𝓞 E ⧸ r 𝓞 E` over `𝓞 K ⧸ r`.
  have h_loc (r : New.FinPlace K) (hr : r ∈ New.finPlacesAbove K p) :
      ∃ u : Fin d → 𝓞 E, ∀ x : 𝓞 E, ∃ c : Fin d → 𝓞 K,
        x - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * u j ∈
          r.asIdeal.map (algebraMap (𝓞 K) (𝓞 E)) := by
    let : r.asIdeal.IsMaximal := r.isPrime.isMaximal r.ne_bot
    let κ := 𝓞 K ⧸ r.asIdeal
    let I_r : Ideal (𝓞 E) := r.asIdeal.map (algebraMap (𝓞 K) (𝓞 E))
    let V := 𝓞 E ⧸ I_r
    have hκ_fin : Finite κ := Ideal.finiteQuotientOfFreeOfNeBot r.asIdeal r.ne_bot
    have hIr_ne : I_r ≠ ⊥ := by
      intro hbot
      have hp_mem : (p : 𝓞 K) ∈ r.asIdeal := (New.mem_finPlacesAbove_iff hp.out).1 hr
      have hp_Ir : (p : 𝓞 E) ∈ I_r := by
        have h1 := Ideal.mem_map_of_mem (algebraMap (𝓞 K) (𝓞 E)) hp_mem
        simpa using h1
      rw [hbot, Ideal.mem_bot] at hp_Ir
      exact hp.out.ne_zero (Nat.cast_eq_zero.1 hp_Ir)
    have hV_fin : Finite V := Ideal.finiteQuotientOfFreeOfNeBot I_r hIr_ne
    -- Equip `V` with the `κ`-vector space structure induced by `algebraMap (𝓞 K) (𝓞 E)`.
    let φ_κ : κ →+* 𝓞 E ⧸ I_r :=
      Ideal.Quotient.lift r.asIdeal ((Ideal.Quotient.mk I_r).comp (algebraMap (𝓞 K) (𝓞 E)))
        (fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha))
    let : Algebra κ V := φ_κ.toAlgebra
    let : FiniteDimensional κ V := Module.Finite.of_finite
    have hcard_V : Nat.card V = (Nat.card κ) ^ d := by
      have h1 : Ideal.absNorm I_r = (Ideal.absNorm r.asIdeal) ^ d :=
        New.Arakelov.absNorm_map_algebraMap r.asIdeal
      simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using h1
    have hcard_dim : Nat.card V = (Nat.card κ) ^ Module.finrank κ V := by
      let : Fintype κ := Fintype.ofFinite κ
      let : Fintype V := Fintype.ofFinite V
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Module.card_eq_pow_finrank (K := κ) (V := V)]
    have hκ_gt : 1 < Nat.card κ := by
      have h1 : Nat.card κ = Ideal.absNorm r.asIdeal := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      rw [h1, absNorm_eq_pow_inertiaDeg hr]
      exact one_lt_pow₀ hp.out.one_lt (r.asIdeal.inertiaDeg_pos ℤ).ne'
    have hdim_eq : Module.finrank κ V = d :=
      Nat.pow_right_injective hκ_gt (hcard_dim.symm.trans hcard_V)
    let bV : Module.Basis (Fin d) κ V :=
      (Module.finBasis κ V).reindex (finCongr hdim_eq)
    choose u hu using fun j : Fin d ↦ Ideal.Quotient.mk_surjective (bV j)
    refine ⟨u, fun x ↦ ?_⟩
    choose c hc using fun j : Fin d ↦ Ideal.Quotient.mk_surjective (bV.repr (Ideal.Quotient.mk I_r x) j)
    refine ⟨c, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero]
    conv_lhs => rw [← bV.sum_repr (Ideal.Quotient.mk I_r x)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, hu j, ← hc j]
    rfl
  -- Step 2: Combine across `r ∈ finPlacesAbove K p` with CRT idempotents at `N = 1`.
  obtain ⟨h_crt, hh_crt⟩ := exists_crt_idempotents_above (K := K) (p := p) 1
  let u_loc (r : New.FinPlace K) : Fin d → 𝓞 E :=
    if hr : r ∈ New.finPlacesAbove K p then (h_loc r hr).choose else 0
  let e : Fin d → 𝓞 E := fun j ↦
    ∑ r ∈ New.finPlacesAbove K p, algebraMap (𝓞 K) (𝓞 E) (h_crt r) * u_loc r j
  -- Show `e` spans `𝓞 E / r 𝓞 E` over `𝓞 K` at every `r ∈ finPlacesAbove K p`.
  have he_mod_r (r : New.FinPlace K) (hr : r ∈ New.finPlacesAbove K p) (x : 𝓞 E) :
      ∃ c : Fin d → 𝓞 K,
        x - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * e j ∈
          r.asIdeal.map (algebraMap (𝓞 K) (𝓞 E)) := by
    have hspec := (h_loc r hr).choose_spec x
    obtain ⟨c, hc⟩ := hspec
    refine ⟨c, ?_⟩
    have hdiff_j (j : Fin d) : e j - u_loc r j ∈ r.asIdeal.map (algebraMap (𝓞 K) (𝓞 E)) := by
      dsimp only [e]
      rw [← Finset.add_sum_erase _ _ hr]
      have hsub : algebraMap (𝓞 K) (𝓞 E) (h_crt r) * u_loc r j +
          (∑ r' ∈ (New.finPlacesAbove K p).erase r, algebraMap (𝓞 K) (𝓞 E) (h_crt r') * u_loc r' j) -
            u_loc r j =
          algebraMap (𝓞 K) (𝓞 E) (h_crt r - 1) * u_loc r j +
          ∑ r' ∈ (New.finPlacesAbove K p).erase r,
            algebraMap (𝓞 K) (𝓞 E) (h_crt r') * u_loc r' j := by rw [map_sub, map_one]; ring
      rw [hsub]
      refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun r' hr' ↦ ?_)
      · have h1 : h_crt r - 1 ∈ r.asIdeal :=
          Ideal.pow_le_self (by have := r.asIdeal.ramificationIdx_pos ℤ; omega) (hh_crt r hr).1
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h1)
      · have hr'_ne : r ≠ r' := (Finset.mem_erase.1 hr').1.symm
        have hr'_mem : r' ∈ New.finPlacesAbove K p := (Finset.mem_erase.1 hr').2
        have h1 : h_crt r' ∈ r.asIdeal :=
          Ideal.pow_le_self (by have := r.asIdeal.ramificationIdx_pos ℤ; omega)
            ((hh_crt r' hr'_mem).2 r hr hr'_ne)
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h1)
    have h_eq : x - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * e j =
        (x - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * u_loc r j) -
        ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * (e j - u_loc r j) := by
      have h1 : ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * (e j - u_loc r j) =
          (∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * e j) -
          ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * u_loc r j := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1]; ring
    rw [h_eq]
    have hc' : x - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * u_loc r j ∈
        r.asIdeal.map (algebraMap (𝓞 K) (𝓞 E)) := by
      simpa only [u_loc, dite_eq_left hr] using hc
    exact Ideal.sub_mem _ hc' (Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hdiff_j j))
  -- Step 3: Lift `he_mod_r` to arbitrary powers `r ^ m 𝓞 E`, then combine by CRT to `(p ^ N) 𝓞 E`!
  have he_mod_r_pow (r : New.FinPlace K) (hr : r ∈ New.finPlacesAbove K p) :
      ∀ (m : ℕ) (x : 𝓞 E), ∃ c : Fin d → 𝓞 K,
        x - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * e j ∈
          (r.asIdeal ^ m).map (algebraMap (𝓞 K) (𝓞 E)) := by
    intro m
    induction m with
    | zero =>
      intro x
      exact ⟨0, by simp [Ideal.map_top]⟩
    | succ m ihm =>
      intro x
      obtain ⟨c₁, hc₁⟩ := ihm x
      set y := x - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c₁ j) * e j
      -- Express `y ∈ (r ^ m).map` using strengthened induction on `s * z` for arbitrary `s : 𝓞 E`.
      have hy_reduce : ∀ z ∈ (r.asIdeal ^ m).map (algebraMap (𝓞 K) (𝓞 E)),
          ∀ s : 𝓞 E, ∃ c₂ : Fin d → 𝓞 K,
            s * z - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c₂ j) * e j ∈
              (r.asIdeal ^ (m + 1)).map (algebraMap (𝓞 K) (𝓞 E)) := by
        intro z hz
        refine Submodule.span_induction
          (p := fun z _ ↦ ∀ s : 𝓞 E, ∃ c₂ : Fin d → 𝓞 K,
            s * z - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c₂ j) * e j ∈
              (r.asIdeal ^ (m + 1)).map (algebraMap (𝓞 K) (𝓞 E))) ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨a, ha, rfl⟩ s
          obtain ⟨c₂, hc₂⟩ := he_mod_r r hr s
          refine ⟨fun j ↦ a * c₂ j, ?_⟩
          have h_eq : s * algebraMap (𝓞 K) (𝓞 E) a -
              ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (a * c₂ j) * e j =
              algebraMap (𝓞 K) (𝓞 E) a * (s - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c₂ j) * e j) := by
            rw [mul_sub, Finset.mul_sum, mul_comm s]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
          rw [h_eq, pow_succ, Ideal.map_mul]
          exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha) hc₂
        · intro s; exact ⟨0, by simp⟩
        · intro z₁ z₂ _ _ ih₁ ih₂ s
          obtain ⟨c₁', h₁⟩ := ih₁ s
          obtain ⟨c₂', h₂⟩ := ih₂ s
          refine ⟨c₁' + c₂', ?_⟩
          have h_eq : s * (z₁ + z₂) - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) ((c₁' + c₂') j) * e j =
              (s * z₁ - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c₁' j) * e j) +
              (s * z₂ - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c₂' j) * e j) := by
            simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring
          rw [h_eq]
          exact Ideal.add_mem _ h₁ h₂
        · intro t z₁ _ ih s
          obtain ⟨c₁', h₁⟩ := ih (s * t)
          refine ⟨c₁', ?_⟩
          simpa only [smul_eq_mul, mul_assoc] using h₁
      obtain ⟨c₂, hc₂⟩ := hy_reduce y hc₁ 1
      refine ⟨c₁ + c₂, ?_⟩
      have h_eq : x - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) ((c₁ + c₂) j) * e j =
          1 * y - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c₂ j) * e j := by
        dsimp only [y]
        simp only [one_mul, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring
      rwa [h_eq]
  have he_mod_p_pow (N : ℕ) (x : 𝓞 E) :
      ∃ c : Fin d → 𝓞 K,
        x - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * e j ∈
          Ideal.span {((p : 𝓞 E) ^ N)} := by
    obtain ⟨hN_crt, hhN_crt⟩ := exists_crt_idempotents_above (K := K) (p := p) N
    let c_loc (r : New.FinPlace K) : Fin d → 𝓞 K :=
      if hr : r ∈ New.finPlacesAbove K p then
        (he_mod_r_pow r hr (N * r.asIdeal.ramificationIdx ℤ) x).choose
      else 0
    let c : Fin d → 𝓞 K := fun j ↦ ∑ r ∈ New.finPlacesAbove K p, hN_crt r * c_loc r j
    refine ⟨c, ?_⟩
    -- Show `x - ∑ j, algebraMap (c j) * e j` lies in `(r ^ (N * e_r)).map` for every `r ∣ p`,
    -- hence in `∏ r, (r ^ (N * e_r)).map = (Ideal.span {(p : 𝓞 K) ^ N}).map = Ideal.span {(p : 𝓞 E) ^ N}`.
    have hmem_each (r : New.FinPlace K) (hr : r ∈ New.finPlacesAbove K p) :
        x - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * e j ∈
          (r.asIdeal ^ (N * r.asIdeal.ramificationIdx ℤ)).map (algebraMap (𝓞 K) (𝓞 E)) := by
      have hspec : x - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c_loc r j) * e j ∈
          (r.asIdeal ^ (N * r.asIdeal.ramificationIdx ℤ)).map (algebraMap (𝓞 K) (𝓞 E)) := by
        simpa only [c_loc, dite_eq_left hr] using
          (he_mod_r_pow r hr (N * r.asIdeal.ramificationIdx ℤ) x).choose_spec
      have hc_diff (j : Fin d) : c j - c_loc r j ∈ r.asIdeal ^ (N * r.asIdeal.ramificationIdx ℤ) := by
        dsimp only [c]
        rw [← Finset.add_sum_erase _ _ hr]
        have hsub : hN_crt r * c_loc r j +
            (∑ r' ∈ (New.finPlacesAbove K p).erase r, hN_crt r' * c_loc r' j) - c_loc r j =
            (hN_crt r - 1) * c_loc r j +
            ∑ r' ∈ (New.finPlacesAbove K p).erase r, hN_crt r' * c_loc r' j := by ring
        rw [hsub]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hhN_crt r hr).1)
          (Ideal.sum_mem _ fun r' hr' ↦ ?_)
        have hr'_ne : r ≠ r' := (Finset.mem_erase.1 hr').1.symm
        have hr'_mem : r' ∈ New.finPlacesAbove K p := (Finset.mem_erase.1 hr').2
        exact Ideal.mul_mem_right _ _ ((hhN_crt r' hr'_mem).2 r hr hr'_ne)
      have h_eq : x - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * e j =
          (x - ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c_loc r j) * e j) -
          ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j - c_loc r j) * e j := by
        have h1 : ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j - c_loc r j) * e j =
            (∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * e j) -
            ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c_loc r j) * e j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [map_sub, sub_mul]
        rw [h1]; ring
      rw [h_eq]
      exact Ideal.sub_mem _ hspec
        (Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc_diff j)))
    have hprod_eq : Ideal.span {((p : 𝓞 E) ^ N)} =
        ∏ r ∈ New.finPlacesAbove K p,
          (r.asIdeal ^ (N * r.asIdeal.ramificationIdx ℤ)).map (algebraMap (𝓞 K) (𝓞 E)) := by
      have hspan_K : Ideal.span {((p : 𝓞 K) ^ N)} =
          ∏ r ∈ New.finPlacesAbove K p, r.asIdeal ^ (N * r.asIdeal.ramificationIdx ℤ) := by
        rw [← Ideal.span_singleton_pow, ERH.YuanZhangDisc.span_natCast_eq_prod_finPlacesAbove,
          ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
      have hmap_span : (Ideal.span {((p : 𝓞 K) ^ N)}).map (algebraMap (𝓞 K) (𝓞 E)) =
          Ideal.span {((p : 𝓞 E) ^ N)} := by
        rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
      have hmap_prod : ∀ (s : Finset (New.FinPlace K)) (f : New.FinPlace K → Ideal (𝓞 K)),
          (∏ r ∈ s, f r).map (algebraMap (𝓞 K) (𝓞 E)) =
            ∏ r ∈ s, (f r).map (algebraMap (𝓞 K) (𝓞 E)) := by
        intro s f
        induction s using Finset.induction with
        | empty => simp [Ideal.map_top]
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.map_mul, ih]
      rw [← hmap_span, hspan_K, hmap_prod]
    have hpair : Set.Pairwise (New.finPlacesAbove K p : Set (New.FinPlace K))
        (fun r₁ r₂ ↦ IsCoprime
          ((r₁.asIdeal ^ (N * r₁.asIdeal.ramificationIdx ℤ)).map (algebraMap (𝓞 K) (𝓞 E)))
          ((r₂.asIdeal ^ (N * r₂.asIdeal.ramificationIdx ℤ)).map (algebraMap (𝓞 K) (𝓞 E)))) := by
      intro r₁ _ r₂ _ hne
      have h1 : r₁.asIdeal.IsMaximal := r₁.isPrime.isMaximal r₁.ne_bot
      have h2 : r₂.asIdeal.IsMaximal := r₂.isPrime.isMaximal r₂.ne_bot
      have hne_id : r₁.asIdeal ≠ r₂.asIdeal := fun h ↦
        hne (IsDedekindDomain.HeightOneSpectrum.ext h)
      have hcop : IsCoprime (r₁.asIdeal ^ (N * r₁.asIdeal.ramificationIdx ℤ))
          (r₂.asIdeal ^ (N * r₂.asIdeal.ramificationIdx ℤ)) :=
        ((Ideal.isCoprime_iff_sup_eq.2 (h1.coprime_of_ne h2 hne_id)).pow_left).pow_right
      rw [Ideal.isCoprime_iff_sup_eq] at hcop ⊢
      rw [← Ideal.map_sup, hcop, Ideal.map_top]
    rw [hprod_eq, Ideal.prod_eq_iInf_of_pairwise_isCoprime hpair, Submodule.mem_iInf]
    intro r
    rw [Submodule.mem_iInf]
    exact fun hr ↦ hmem_each r hr
  -- Step 4: Tensor `e` with `RingOfIntegers.basis K` to get an integral `ℤ`-family spanning `𝓞 E / p 𝓞 E`!
  let bK := RingOfIntegers.basis K
  let bE := RingOfIntegers.basis E
  let ιK := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let ιE := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  let bKQ : Module.Basis ιK ℚ K := bK.localizationLocalization ℚ (nonZeroDivisors ℤ) K
  let bEQ : Module.Basis ιE ℚ E := bE.localizationLocalization ℚ (nonZeroDivisors ℤ) E
  have hcard_ιK : Fintype.card ιK = Module.finrank ℚ K := (Module.finrank_eq_card_basis bKQ).symm
  have hcard_ιE : Fintype.card ιE = Module.finrank ℚ E := (Module.finrank_eq_card_basis bEQ).symm
  have hcard_prod : Fintype.card (ιK × Fin d) = Fintype.card ιE := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard_ιK, hcard_ιE]
    exact Module.finrank_mul_finrank ℚ K E
  let eProd : (ιK × Fin d) ≃ ιE := Fintype.equivOfCardEq hcard_prod
  let bE' : Module.Basis (ιK × Fin d) ℤ (𝓞 E) := bE.reindex eProd.symm
  let w : (ιK × Fin d) → 𝓞 E := fun ij ↦ algebraMap (𝓞 K) (𝓞 E) (bK ij.1) * e ij.2
  let M : Matrix (ιK × Fin d) (ιK × Fin d) ℤ := Matrix.of fun l k ↦ bE'.repr (w k) l
  have hw_repr (k : ιK × Fin d) : w k = ∑ l : ιK × Fin d, M l k • bE' l := by
    simpa [M] using (bE'.sum_repr (w k)).symm
  have hM_det_norm : ‖(M.det : ℂ_[p])‖ = 1 := by
    let M_p : Matrix (ιK × Fin d) (ιK × Fin d) (ZMod p) := M.map (Int.castRingHom (ZMod p))
    have hMp_surj : Function.Surjective M_p.mulVecLin := by
      intro y
      let x : 𝓞 E := ∑ l : ιK × Fin d, ((y l).val : ℤ) • bE' l
      obtain ⟨c, hc⟩ := he_mod_p_pow 1 x
      rw [pow_one] at hc
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 hc
      refine ⟨fun k ↦ ((bK.repr (c k.2) k.1 : ℤ) : ZMod p), funext fun l ↦ ?_⟩
      have h_eq_O : x - ∑ k : ιK × Fin d, (bK.repr (c k.2) k.1 : ℤ) • w k = (p : 𝓞 E) * z := by
        have hsum_w : ∑ k : ιK × Fin d, (bK.repr (c k.2) k.1 : ℤ) • w k =
            ∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * e j := by
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcj : c j = ∑ i : ιK, bK.repr (c j) i • bK i := (bK.sum_repr (c j)).symm
          conv_rhs => rw [hcj, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [w, zsmul_eq_mul, map_mul, map_intCast, mul_assoc]
        rw [hsum_w, hz]
      have hcoord := congrArg (fun u : 𝓞 E ↦ bE'.repr u l) h_eq_O
      rw [map_sub, Finsupp.sub_apply] at hcoord
      have hsum_w_repr : bE'.repr (∑ k : ιK × Fin d, (bK.repr (c k.2) k.1 : ℤ) • w k) l =
          ∑ k : ιK × Fin d, bE'.repr ((bK.repr (c k.2) k.1 : ℤ) • w k) l := by
        rw [map_sum]
        exact map_sum (Finsupp.lapply (R := ℤ) l) _ _
      rw [hsum_w_repr] at hcoord
      have hx_l : bE'.repr x l = ((y l).val : ℤ) := by
        dsimp only [x]
        rw [map_sum]
        rw [show (∑ c : ιK × Fin d, bE'.repr (((y c).val : ℤ) • bE' c)) l =
            ∑ c : ιK × Fin d, bE'.repr (((y c).val : ℤ) • bE' c) l from
          map_sum (Finsupp.lapply (R := ℤ) l) _ _]
        rw [Finset.sum_eq_single l]
        · rw [map_zsmul, Finsupp.smul_apply, bE'.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
        · intro c _ hcl
          rw [map_zsmul, Finsupp.smul_apply, bE'.repr_self, Finsupp.single_eq_of_ne hcl.symm, smul_zero]
        · intro h; exact absurd (Finset.mem_univ l) h
      have hpz_l : bE'.repr ((p : 𝓞 E) * z) l = (p : ℤ) * bE'.repr z l := by
        have h1 : (p : 𝓞 E) * z = (p : ℤ) • z := by simp [zsmul_eq_mul]
        rw [h1, map_zsmul]
        rfl
      have hsub_dvd : (p : ℤ) ∣ ((y l).val : ℤ) - ∑ k : ιK × Fin d, bK.repr (c k.2) k.1 * M l k :=
        ⟨bE'.repr z l, by
          rw [← hpz_l, ← hx_l, ← hcoord]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_zsmul, Finsupp.smul_apply, zsmul_eq_mul]
          rfl⟩
      have hmod : (((y l).val : ℤ) : ZMod p) =
          ∑ k : ιK × Fin d, ((bK.repr (c k.2) k.1 : ℤ) : ZMod p) * ((M l k : ℤ) : ZMod p) := by
        have h0 : ((((y l).val : ℤ) - ∑ k : ιK × Fin d, bK.repr (c k.2) k.1 * M l k : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hsub_dvd
        rw [Int.cast_sub, Int.cast_sum] at h0
        simp only [Int.cast_mul] at h0
        exact sub_eq_zero.1 h0
      have hyl : (((y l).val : ℤ) : ZMod p) = y l := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M_p, Matrix.map_apply,
        Int.coe_castRingHom]
      rw [← hyl, hmod]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hMp_bij : Function.Bijective M_p.mulVecLin :=
      ⟨Finite.injective_iff_surjective.2 hMp_surj, hMp_surj⟩
    have hMp_det_ne : M_p.det ≠ 0 := by
      intro h0
      let f : ((ιK × Fin d) → ZMod p) ≃ₗ[ZMod p] ((ιK × Fin d) → ZMod p) :=
        LinearEquiv.ofBijective M_p.mulVecLin hMp_bij
      have h_inv : M_p * LinearMap.toMatrix' f.symm.toLinearMap = 1 := by
        ext i j
        let ej : (ιK × Fin d) → ZMod p := Pi.single j 1
        have h1 : (M_p.mulVecLin (f.symm ej)) i = ej i := congrFun (f.apply_symm_apply ej) i
        simpa [Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ej,
          LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply] using h1
      have h_unit : IsUnit M_p.det :=
        isUnit_iff_exists_inv.2 ⟨(LinearMap.toMatrix' f.symm.toLinearMap).det, by
          rw [← Matrix.det_mul, h_inv, Matrix.det_one]⟩
      exact not_isUnit_zero (h0 ▸ h_unit)
    have h_not_dvd : ¬(p : ℤ) ∣ M.det := by
      intro hdvd
      apply hMp_det_ne
      have h1 : M_p.det = (M.det : ZMod p) := ((Int.castRingHom (ZMod p)).map_det M).symm
      rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd
    have h_cop : p.Coprime M.det.natAbs :=
      hp.out.coprime_iff_not_dvd.2 fun h ↦ h_not_dvd (Int.natCast_dvd.2 h)
    have h_nat : ‖(M.det : ℂ_[p])‖ = ‖(M.det.natAbs : ℂ_[p])‖ := by
      rcases Int.natAbs_eq M.det with h | h
      · conv_lhs => rw [h]; rw [Int.cast_natCast]
      · conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast, norm_neg]
    rw [h_nat]
    exact h_cop.norm_natCast_eq_one ℂ_[p]
  have hM_det_ne : M.det ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, norm_zero] at hM_det_norm
    exact zero_ne_one hM_det_norm
  -- Step 5: Deduce `w` is a `ℚ`-basis of `E` and `e` is a `K`-basis of `E`!
  let bE'Q : Module.Basis (ιK × Fin d) ℚ E := bE'.localizationLocalization ℚ (nonZeroDivisors ℤ) E
  have hMQ_unit : IsUnit (M.map (Int.castRingHom ℚ)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have h1 : (M.map (Int.castRingHom ℚ)).det = (M.det : ℚ) :=
      ((Int.castRingHom ℚ).map_det M).symm
    rw [h1]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hM_det_ne)
  have hw_li : LinearIndependent ℚ (fun k : ιK × Fin d ↦ (w k : E)) := by
    have h_eq : (fun k : ιK × Fin d ↦ (w k : E)) =
        fun k ↦ ∑ l : ιK × Fin d, (M.map (Int.castRingHom ℚ)) l k • bE'Q l := by
      ext k
      have h1 := congrArg (algebraMap (𝓞 E) E) (hw_repr k)
      change algebraMap (𝓞 E) E (w k) = _
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [bE'Q, Module.Basis.localizationLocalization_apply, Algebra.smul_def]
    rw [h_eq]
    rw [linearIndependent_iff']
    intro s g hg
    have hcomb : ∑ l : ιK × Fin d, (∑ k ∈ s, (M.map (Int.castRingHom ℚ)) l k * g k) • bE'Q l = 0 := by
      calc ∑ l : ιK × Fin d, (∑ k ∈ s, (M.map (Int.castRingHom ℚ)) l k * g k) • bE'Q l
          = ∑ l : ιK × Fin d, ∑ k ∈ s, g k • ((M.map (Int.castRingHom ℚ)) l k • bE'Q l) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]
        _ = ∑ k ∈ s, g k • ∑ l : ιK × Fin d, (M.map (Int.castRingHom ℚ)) l k • bE'Q l := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ (Finset.smul_sum).symm
        _ = 0 := hg
    let g_vec : (ιK × Fin d) → ℚ := fun k ↦ if k ∈ s then g k else 0
    have hmul0 : (M.map (Int.castRingHom ℚ)) *ᵥ g_vec = 0 := by
      ext l
      have hl := Fintype.linearIndependent_iff.1 bE'Q.linearIndependent _ hcomb l
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← hl, ← Finset.sum_subset (Finset.subset_univ s)]
      · refine Finset.sum_congr rfl fun k hk ↦ by simp only [g_vec, ite_eq_left hk]
      · intro k _ hk; simp only [g_vec, ite_eq_right hk, mul_zero]
    have hg0 : g_vec = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hMQ_unit)) hmul0
    intro k hk
    have := congrFun hg0 k
    simpa [g_vec, hk] using this
  have he_li : LinearIndependent K (fun j : Fin d ↦ (e j : E)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : ∑ k : ιK × Fin d, bKQ.repr (c k.2) k.1 • (w k : E) = 0 := by
      rw [Fintype.sum_prod_type_right]
      calc ∑ j : Fin d, ∑ i : ιK, bKQ.repr (c j) i • (w (i, j) : E)
          = ∑ j : Fin d, c j • (e j : E) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              conv_rhs => rw [← bKQ.sum_repr (c j), Finset.sum_smul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hw_eq : (w (i, j) : E) = algebraMap K E (bKQ i) * (e j : E) := by
                change algebraMap (𝓞 E) E (algebraMap (𝓞 K) (𝓞 E) (bK i) * e j) = _
                rw [map_mul]
                congr 1
                dsimp only [bKQ]
                rw [Module.Basis.localizationLocalization_apply]
                rfl
              rw [hw_eq, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul,
                ← IsScalarTower.algebraMap_apply ℚ K E, mul_assoc]
        _ = 0 := hc
    have hall := Fintype.linearIndependent_iff.1 hw_li _ hsum
    intro j
    rw [← bKQ.sum_repr (c j)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hall (i, j), zero_smul]
  -- Step 6: Compute `Algebra.discr ℚ bW` in two ways (transition matrix `M` vs Kronecker × block-diagonal)!
  have : Nonempty (Fin d) := ⟨⟨0, Module.finrank_pos⟩⟩
  let bE_rel : Module.Basis (Fin d) K E := basisOfLinearIndependentOfCardEqFinrank he_li (by simp [d])
  let bW : Module.Basis (ιK × Fin d) ℚ E := bKQ.smulTower bE_rel
  have hbW_apply (k : ιK × Fin d) : bW k = (w k : E) := by
    simp only [bW, Module.Basis.smulTower_apply, Algebra.smul_def, bE_rel,
      coe_basisOfLinearIndependentOfCardEqFinrank]
    change algebraMap K E (bKQ k.1) * (e k.2 : E) = algebraMap (𝓞 E) E (algebraMap (𝓞 K) (𝓞 E) (bK k.1) * e k.2)
    rw [map_mul]
    congr 1
    dsimp only [bKQ]
    rw [Module.Basis.localizationLocalization_apply]
    rfl
  let algC (φ : K →ₐ[ℚ] ℂ) : Algebra K ℂ := φ.toRingHom.toAlgebra
  have hcard_K : Fintype.card ιK = Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [hcard_ιK, AlgHom.card ℚ K ℂ]
  let eK : ιK ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard_K
  let eFib (φ : K →ₐ[ℚ] ℂ) : Fin d ≃ (letI := algC φ; E →ₐ[K] ℂ) :=
    Fintype.equivOfCardEq (by
      let := algC φ
      have : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
      rw [Fintype.card_fin, AlgHom.card K E ℂ])
  let mkEmb (p_idx : ιK × Fin d) : E →ₐ[ℚ] ℂ :=
    let := algC (eK p_idx.1)
    have : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun r ↦ ((eK p_idx.1).commutes r).symm
    (eFib (eK p_idx.1) p_idx.2).restrictScalars ℚ
  have hmk_inj : Function.Injective mkEmb := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hi_eq : eK i₁ = eK i₂ := by
      ext a
      have h1 := AlgHom.congr_fun h (algebraMap K E a)
      let := algC (eK i₁)
      have : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun r ↦ ((eK i₁).commutes r).symm
      have hl : mkEmb (i₁, j₁) (algebraMap K E a) = (eK i₁) a := (eFib (eK i₁) j₁).commutes a
      let := algC (eK i₂)
      have : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun r ↦ ((eK i₂).commutes r).symm
      have hr : mkEmb (i₂, j₂) (algebraMap K E a) = (eK i₂) a := (eFib (eK i₂) j₂).commutes a
      rw [hl, hr] at h1
      exact h1
    have hi : i₁ = i₂ := eK.injective hi_eq
    subst hi
    congr 1
    apply (eFib (eK i₁)).injective
    let := algC (eK i₁)
    ext x
    exact AlgHom.congr_fun h x
  have hcard_E : Fintype.card (ιK × Fin d) = Fintype.card (E →ₐ[ℚ] ℂ) := by
    rw [hcard_prod, hcard_ιE, AlgHom.card ℚ E ℂ]
  let eE : (ιK × Fin d) ≃ (E →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective mkEmb ((Fintype.bijective_iff_injective_and_card mkEmb).2 ⟨hmk_inj, hcard_E⟩)
  -- Way 1: `(Algebra.discr ℚ bW : ℂ) = (M.det : ℂ) ^ 2 * (NumberField.discr E : ℂ)`.
  have h_way1 : (Algebra.discr ℚ bW : ℂ) = (M.det : ℂ) ^ 2 * (NumberField.discr E : ℂ) := by
    have hdiscr_E : (NumberField.discr E : ℂ) = (Algebra.embeddingsMatrixReindex ℚ ℂ bE'Q eE).det ^ 2 := by
      have h1 : (NumberField.discr E : ℚ) = Algebra.discr ℚ bE'Q := by
        have hre : Algebra.discr ℤ bE' = NumberField.discr E := by
          dsimp only [bE', NumberField.discr, bE]
          rw [Module.Basis.coe_reindex]
          exact Algebra.discr_reindex ℤ (RingOfIntegers.basis E) eProd.symm
        rw [← hre]
        exact (Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) E bE').symm
      have h2 := congrArg (algebraMap ℚ ℂ) h1
      simpa only [map_intCast] using
        h2.trans (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bE'Q eE)
    have hmul : Algebra.embeddingsMatrixReindex ℚ ℂ bW eE =
        M.transpose.map (Int.castRingHom ℂ) * Algebra.embeddingsMatrixReindex ℚ ℂ bE'Q eE := by
      ext k l
      simp only [Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply,
        Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Int.coe_castRingHom]
      rw [hbW_apply k]
      have h1 := congrArg (algebraMap (𝓞 E) E) (hw_repr k)
      change (eE l) (algebraMap (𝓞 E) E (w k)) = _
      rw [h1, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [bE'Q, Module.Basis.localizationLocalization_apply, zsmul_eq_mul]
    have hdet_map : (M.transpose.map (Int.castRingHom ℂ)).det = (M.det : ℂ) := by
      have h1 := ((Int.castRingHom ℂ).map_det M.transpose).symm
      rw [Matrix.det_transpose] at h1
      exact h1
    change algebraMap ℚ ℂ (Algebra.discr ℚ bW) = _
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bW eE, hmul, Matrix.det_mul,
      hdet_map, mul_pow, hdiscr_E]
  -- Way 2: Kronecker × block-diagonal factorization.
  have h_way2 : (Algebra.discr ℚ bW : ℂ) =
      (NumberField.discr K : ℂ) ^ d * (Algebra.norm ℚ (Algebra.discr K bE_rel) : ℂ) := by
    let MK : Matrix ιK ιK ℂ := Algebra.embeddingsMatrixReindex ℚ ℂ bKQ eK
    let Mfib (i' : ιK) : Matrix (Fin d) (Fin d) ℂ :=
      let := algC (eK i')
      Algebra.embeddingsMatrixReindex K ℂ bE_rel (eFib (eK i'))
    let A : Matrix (ιK × Fin d) (ιK × Fin d) ℂ :=
      Matrix.kroneckerMap (· * ·) MK (1 : Matrix (Fin d) (Fin d) ℂ)
    let B : Matrix (ιK × Fin d) (ιK × Fin d) ℂ :=
      (Matrix.blockDiagonal Mfib).submatrix (Equiv.prodComm ιK (Fin d)) (Equiv.prodComm ιK (Fin d))
    have hfac : Algebra.embeddingsMatrixReindex ℚ ℂ bW eE = A * B := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      simp only [Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply,
        Matrix.mul_apply, A, B, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i' (fun x _ hx ↦ by simp [hx]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single j (fun y _ hy ↦ by simp [hy.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte, mul_one, MK, Mfib, Algebra.embeddingsMatrixReindex,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
        Equiv.symm_symm, Algebra.embeddingsMatrix_apply]
      change (mkEmb (i', j')) (bW (i, j)) = _
      have hsmul : bW (i, j) = algebraMap K E (bKQ i) * bE_rel j := by
        simp [bW, Module.Basis.smulTower_apply, Algebra.smul_def]
      rw [hsmul, map_mul]
      congr 1
      let := algC (eK i')
      exact (eFib (eK i') j').commutes (bKQ i)
    have hdetA : A.det = MK.det ^ d := by simp [A, Matrix.det_kronecker]
    have hdetB : B.det = ∏ i' : ιK, (Mfib i').det := by
      dsimp only [B]
      rw [Matrix.det_submatrix_equiv_self (Equiv.prodComm ιK (Fin d)), Matrix.det_blockDiagonal]
    have hdiscr_K : (NumberField.discr K : ℂ) = MK.det ^ 2 := by
      have h1 : (NumberField.discr K : ℚ) = Algebra.discr ℚ bKQ :=
        (Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K bK).symm
      have h2 := congrArg (algebraMap ℚ ℂ) h1
      simpa only [map_intCast] using
        h2.trans (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bKQ eK)
    have hdiscr_fib (i' : ιK) : (eK i') (Algebra.discr K bE_rel) = (Mfib i').det ^ 2 := by
      let := algC (eK i')
      exact Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K ℂ bE_rel (eFib (eK i'))
    have hnorm_fib :
        ∏ i' : ιK, (Mfib i').det ^ 2 = (Algebra.norm ℚ (Algebra.discr K bE_rel) : ℂ) := by
      rw [Finset.prod_congr rfl fun i' _ ↦ (hdiscr_fib i').symm,
        Equiv.prod_comp eK (fun φ : K →ₐ[ℚ] ℂ ↦ φ (Algebra.discr K bE_rel)),
        ← Algebra.norm_eq_prod_embeddings ℚ ℂ (Algebra.discr K bE_rel)]
      rfl
    change algebraMap ℚ ℂ (Algebra.discr ℚ bW) = _
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bW eE, hfac, Matrix.det_mul,
      hdetA, hdetB, mul_pow, ← pow_mul, mul_comm d 2, pow_mul, ← hdiscr_K,
      ← Finset.prod_pow, hnorm_fib]
  -- Step 7: Apply `New.ιₚ`, take norms in `ℂ_[p]`, and cancel `‖(NumberField.discr K : ℂ_[p])‖ ^ d`!
  refine ⟨e, he_mod_p_pow, he_li, ?_⟩
  have heq_Cp := congrArg (fun z : ℂ ↦ ‖(New.ιₚ z : ℂ_[p])‖) (h_way1.symm.trans h_way2)
  simp only [map_mul, map_pow, map_intCast, map_ratCast, norm_mul, norm_pow, hM_det_norm,
    one_pow, one_mul] at heq_Cp
  have htower := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
    K (𝓞 K) E (𝓞 E)
  have hnat_norm (z : ℤ) : ‖(z : ℂ_[p])‖ = ‖(z.natAbs : ℂ_[p])‖ := by
    rcases Int.natAbs_eq z with h | h
    · conv_lhs => rw [h]; rw [Int.cast_natCast]
    · conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast, norm_neg]
  rw [hnat_norm (NumberField.discr E), hnat_norm (NumberField.discr K), htower, Nat.cast_mul,
    Nat.cast_pow, norm_mul, norm_pow] at heq_Cp
  have hdK_ne : ‖((NumberField.discr K).natAbs : ℂ_[p])‖ ^ d ≠ 0 :=
    pow_ne_zero d (norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero K))))
  have hrel_eq : Algebra.discr K (fun j ↦ (e j : E)) = Algebra.discr K bE_rel := by
    congr 1; ext j; simp [bE_rel]
  rw [hrel_eq]
  exact mul_left_cancel₀ hdK_ne (by rw [← heq_Cp, mul_comm])

/-- **Index of the range of an `𝓞 L`-matrix `T` inside `(S → 𝓞 L)` equals `|Nm_{L/ℚ}(det T)|`:**
via `AddSubgroup.relIndex_eq_natAbs_det` and `LinearMap.det_restrictScalars`. -/
lemma card_quotient_range_mulVecLin_eq_natAbs_norm_det {S L : Type} [Fintype S] [DecidableEq S]
    [Field L] [NumberField L] (T : Matrix S S (𝓞 L)) (hdet : T.det ≠ 0) :
    Nat.card ((S → 𝓞 L) ⧸ LinearMap.range T.mulVecLin) = (Algebra.norm ℤ T.det).natAbs := by
  have hT_inj : Function.Injective T.mulVecLin := by
    intro u v huv
    have hsub : T *ᵥ (u - v) = 0 := by
      change T *ᵥ u = T *ᵥ v at huv
      rw [Matrix.mulVec_sub, huv, sub_self]
    have hT_Q : (T.map (algebraMap (𝓞 L) L)).det ≠ 0 := by
      have h1 : (T.map (algebraMap (𝓞 L) L)).det = algebraMap (𝓞 L) L T.det :=
        ((algebraMap (𝓞 L) L).map_det T).symm
      rw [h1]
      exact (map_ne_zero_iff (algebraMap (𝓞 L) L) (IsFractionRing.injective (𝓞 L) L)).2 hdet
    have hsub_L : (T.map (algebraMap (𝓞 L) L)) *ᵥ (fun s ↦ algebraMap (𝓞 L) L ((u - v) s)) = 0 := by
      ext i
      have h1 := congrArg (algebraMap (𝓞 L) L) (congrFun hsub i)
      simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using h1
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hT_Q hsub_L
    exact funext fun s ↦ by
      have h0s := congrFun h0 s
      simp only [Pi.sub_apply, map_sub, Pi.zero_apply] at h0s
      exact IsFractionRing.injective (𝓞 L) L (sub_eq_zero.1 h0s)
  let bL := RingOfIntegers.basis L
  let bStd : Module.Basis (S × Module.Free.ChooseBasisIndex ℤ (𝓞 L)) ℤ (S → 𝓞 L) :=
    (Pi.basis (fun _ : S ↦ bL)).reindex
      (Equiv.sigmaEquivProd S (Module.Free.ChooseBasisIndex ℤ (𝓞 L)))
  let f : (S → 𝓞 L) →ₗ[ℤ] (S → 𝓞 L) := T.mulVecLin.restrictScalars ℤ
  let bRan : Module.Basis (S × Module.Free.ChooseBasisIndex ℤ (𝓞 L)) ℤ (LinearMap.range T.mulVecLin) :=
    bStd.map (LinearEquiv.ofInjective f hT_inj)
  have hrel := AddSubgroup.relIndex_eq_natAbs_det
    (LinearMap.range T.mulVecLin).toAddSubgroup ⊤ le_top bRan
    (bStd.map (LinearEquiv.ofTop ⊤ rfl).symm)
  rw [AddSubgroup.relIndex_top_right, AddSubgroup.index_eq_card] at hrel
  change Nat.card ((S → 𝓞 L) ⧸ (LinearMap.range T.mulVecLin).toAddSubgroup) = _
  rw [hrel]
  have hmat_eq : (bStd.map (LinearEquiv.ofTop ⊤ rfl).symm).toMatrix
      (fun i ↦ (⟨(bRan i : S → 𝓞 L), trivial⟩ : (⊤ : AddSubgroup (S → 𝓞 L)))) =
      LinearMap.toMatrix bStd bStd f := by
    ext i j
    simp only [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.map_repr,
      LinearEquiv.symm_symm, LinearEquiv.trans_apply, LinearEquiv.ofTop_apply]
    rfl
  have hdet_eq : ((bStd.map (LinearEquiv.ofTop ⊤ rfl).symm).toMatrix
      (fun i ↦ (⟨(bRan i : S → 𝓞 L), trivial⟩ : (⊤ : AddSubgroup (S → 𝓞 L))))).det =
      Algebra.norm ℤ T.det := by
    rw [hmat_eq, LinearMap.det_toMatrix, LinearMap.det_restrictScalars]
    change Algebra.norm ℤ (LinearMap.det (Matrix.toLin' T)) = _
    rw [LinearMap.det_toLin']
  change (((bStd.map (LinearEquiv.ofTop ⊤ rfl).symm).toMatrix
    (fun i ↦ (⟨(bRan i : S → 𝓞 L), trivial⟩ : (⊤ : AddSubgroup (S → 𝓞 L))))).det).natAbs = _
  rw [hdet_eq]

/-- **Relative Local Discriminant Fiber Product Theorem (UNCONDITIONAL, ANY `K ⊆ E`, ANY prime `p`):**
for ANY number-field extension `K ⊆ E`, ANY prime `p`, and ANY local monogenic generators `α` of
`𝓞 E` at `q ∈ finPlacesAbove E p`:
`‖((Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 E)) : ℕ) : ℂ_[p])‖ = ∏ q ∣ p, ∏ ψ₁ ∈ S_q, ∏ ψ₂ ∈ S_q \ {ψ₁}, [ψ₂|_K = ψ₁|_K] ‖ιₚ (ψ₁ α_q - ψ₂ α_q)‖`! -/
theorem norm_absNorm_differentIdeal_eq_prod_fibers
    {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    (α : New.FinPlace E → 𝓞 E)
    (hα_span : ∀ q ∈ New.finPlacesAbove E p, ∀ (N : ℕ) (x : 𝓞 E),
      ∃ c : Fin q.localDeg → ℤ,
        x - ∑ j : Fin q.localDeg, c j • (α q) ^ (j : ℕ) ∈
          q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ)) :
    ‖((Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 E)) : ℕ) : ℂ_[p])‖ =
      ∏ q ∈ New.finPlacesAbove E p,
        ∏ ψ₁ ∈ algEmbFiber E p q,
          ∏ ψ₂ ∈ (algEmbFiber E p q).filter (fun ψ ↦ ψ ≠ ψ₁ ∧
            ψ.comp (IsScalarTower.toAlgHom ℚ K E) = ψ₁.comp (IsScalarTower.toAlgHom ℚ K E)),
            ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖ := by
  -- Step 1: Embed `K ⊆ E` into `L := New.galoisClosureC E` and set `S := (E →ₐ[K] L)`.
  let L : IntermediateField ℚ ℂ := New.galoisClosureC E
  let emb₀ : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let ιE : E →ₐ[ℚ] L := New.toGaloisClosureC E emb₀
  let : Algebra K L := (ιE.toRingHom.comp (algebraMap K E)).toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    symm
    change ιE (algebraMap K E (algebraMap ℚ K r)) = algebraMap ℚ L r
    rw [← IsScalarTower.algebraMap_apply ℚ K E r, ιE.commutes]
  set d := Module.finrank K E
  have : Nonempty (Fin d) := ⟨⟨0, Module.finrank_pos⟩⟩
  let S := (E →ₐ[K] L)
  have hcard_S : Fintype.card S = d := by
    let : Algebra K ℂ := (L.val.toRingHom.comp (algebraMap K L)).toAlgebra
    have : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun r ↦ by
      symm
      change L.val (algebraMap K L (algebraMap ℚ K r)) = algebraMap ℚ ℂ r
      rw [← IsScalarTower.algebraMap_apply ℚ K L r, L.val.commutes]
    have : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let eqv : S ≃ (E →ₐ[K] ℂ) :=
      { toFun := fun σ ↦
          { toFun := fun x ↦ L.val (σ x)
            map_one' := by simp
            map_mul' := fun x y ↦ by simp
            map_zero' := by simp
            map_add' := fun x y ↦ by simp
            commutes' := fun a ↦ by
              change L.val (σ (algebraMap K E a)) = L.val (algebraMap K L a)
              rw [σ.commutes] }
        invFun := fun ψ ↦
          { toFun := fun x ↦ New.toGaloisClosureC E (ψ.restrictScalars ℚ) x
            map_one' := map_one _
            map_mul' := map_mul _
            map_zero' := map_zero _
            map_add' := map_add _
            commutes' := fun a ↦ by
              apply L.val.injective
              change ψ (algebraMap K E a) = L.val (algebraMap K L a)
              exact ψ.commutes a }
        left_inv := fun σ ↦ AlgHom.ext fun x ↦ L.val.injective rfl
        right_inv := fun ψ ↦ AlgHom.ext fun x ↦ rfl }
    rw [Fintype.card_congr eqv, AlgHom.card K E ℂ]
  let Φ_L : S → (E →+* L) := fun σ ↦ σ.toRingHom
  have hΦ_inj : Function.Injective Φ_L := fun σ₁ σ₂ h ↦ AlgHom.ext fun x ↦ RingHom.congr_fun h x
  -- Step 2: Obtain the `p`-local relative `𝓞 K`-basis `e` of `𝓞 E` and build `T : Matrix S S (𝓞 L)`.
  obtain ⟨e, he_mod, he_li, he_discr⟩ := exists_rel_p_basis (K := K) (E := E) p
  let eS : Fin d ≃ S := Fintype.equivOfCardEq (by simp [hcard_S])
  let bE_rel : Module.Basis (Fin d) K E := basisOfLinearIndependentOfCardEqFinrank he_li (by simp [d])
  let T : Matrix S S (𝓞 L) := Matrix.of fun σ τ ↦ ringOfIntegersHom σ.toRingHom (e (eS.symm τ))
  have hT_det_sq : (algebraMap (𝓞 L) L T.det) ^ 2 = algebraMap K L (Algebra.discr K (fun j ↦ (e j : E))) := by
    let : Algebra K ℂ := (L.val.toRingHom.comp (algebraMap K L)).toAlgebra
    have : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun r ↦ by
      symm
      change L.val (algebraMap K L (algebraMap ℚ K r)) = algebraMap ℚ ℂ r
      rw [← IsScalarTower.algebraMap_apply ℚ K L r, L.val.commutes]
    let eqv : S ≃ (E →ₐ[K] ℂ) :=
      { toFun := fun σ ↦
          { toFun := fun x ↦ L.val (σ x)
            map_one' := by simp
            map_mul' := fun x y ↦ by simp
            map_zero' := by simp
            map_add' := fun x y ↦ by simp
            commutes' := fun a ↦ by
              change L.val (σ (algebraMap K E a)) = L.val (algebraMap K L a)
              rw [σ.commutes] }
        invFun := fun ψ ↦
          { toFun := fun x ↦ New.toGaloisClosureC E (ψ.restrictScalars ℚ) x
            map_one' := map_one _
            map_mul' := map_mul _
            map_zero' := map_zero _
            map_add' := map_add _
            commutes' := fun a ↦ by
              apply L.val.injective
              change ψ (algebraMap K E a) = L.val (algebraMap K L a)
              exact ψ.commutes a }
        left_inv := fun σ ↦ AlgHom.ext fun x ↦ L.val.injective rfl
        right_inv := fun ψ ↦ AlgHom.ext fun x ↦ rfl }
    apply L.val.injective
    rw [map_pow]
    have h1 : (((T.map (L.val.toRingHom.comp (algebraMap (𝓞 L) L))).submatrix eS eS).transpose) =
        Algebra.embeddingsMatrixReindex K ℂ bE_rel (eS.trans eqv) := by
      ext j i
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.map_apply, T, Matrix.of_apply,
        RingHom.comp_apply, Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Equiv.refl_symm,
        Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply, Equiv.trans_apply, eqv,
        Equiv.coe_fn_mk, AlgHom.coe_mk, bE_rel, coe_basisOfLinearIndependentOfCardEqFinrank]
      rw [Equiv.symm_apply_apply]
      rfl
    have h2 : (T.map (L.val.toRingHom.comp (algebraMap (𝓞 L) L))).det ^ 2 =
        (Algebra.embeddingsMatrixReindex K ℂ bE_rel (eS.trans eqv)).det ^ 2 := by
      rw [← h1, Matrix.det_transpose, Matrix.det_submatrix_equiv_self eS]
    have h3 : (T.map (L.val.toRingHom.comp (algebraMap (𝓞 L) L))).det =
        L.val.toRingHom (algebraMap (𝓞 L) L T.det) :=
      ((L.val.toRingHom.comp (algebraMap (𝓞 L) L)).map_det T).symm
    have h4 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K ℂ bE_rel (eS.trans eqv)
    have h5 : Algebra.discr K (fun j ↦ (e j : E)) = Algebra.discr K bE_rel := by
      congr 1; ext j; simp [bE_rel]
    rw [h5]
    change L.val.toRingHom (algebraMap (𝓞 L) L T.det) ^ 2 = _
    rw [← h3, h2, ← h4]
    rfl
  have hT_det_ne : T.det ≠ 0 := by
    intro h0
    have hL0 : algebraMap K L (Algebra.discr K (fun j ↦ (e j : E))) = 0 := by
      rw [← hT_det_sq, h0, map_zero, zero_pow (by decide)]
    have hK0 : Algebra.discr K (fun j ↦ (e j : E)) = 0 :=
      (map_eq_zero_iff (algebraMap K L) (RingHom.injective _)).1 hL0
    rw [hK0, Algebra.norm_zero, Rat.cast_zero, norm_zero] at he_discr
    have hne : ‖((Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 E)) : ℕ) : ℂ_[p])‖ ≠ 0 := by
      have htower := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
        K (𝓞 K) E (𝓞 E)
      have hdiff_abs_ne : Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 E)) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at htower
        exact Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero E) htower
      exact norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 hdiff_abs_ne)
    exact hne he_discr.symm
  -- Step 3: Show `F_e := range T.mulVecLin ≤ cyclicIntLattice Φ_L` has `p`-coprime index in `cyclicIntLattice Φ_L`!
  let F_e : Submodule (𝓞 L) (S → 𝓞 L) := LinearMap.range T.mulVecLin
  have hFe_le : F_e ≤ cyclicIntLattice Φ_L := by
    rintro _ ⟨v, rfl⟩
    have hsum : T *ᵥ v = ∑ τ : S, v τ • (fun σ : S ↦ ringOfIntegersHom (Φ_L σ) (e (eS.symm τ))) :=
      funext fun σ ↦ by
        simp only [Matrix.mulVec, dotProduct, T, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Φ_L]
        exact Finset.sum_congr rfl fun τ _ ↦ mul_comm _ _
    change T *ᵥ v ∈ cyclicIntLattice Φ_L
    rw [hsum]
    exact (cyclicIntLattice Φ_L).sum_mem fun τ _ ↦
      (cyclicIntLattice Φ_L).smul_mem _ (Submodule.subset_span ⟨e (eS.symm τ), rfl⟩)
  have hFe_card : Nat.card ((S → 𝓞 L) ⧸ F_e) = (Algebra.norm ℤ T.det).natAbs :=
    card_quotient_range_mulVecLin_eq_natAbs_norm_det T hT_det_ne
  obtain ⟨D, hD_pos, hD_le⟩ := exists_pos_nat_smul_top_le_eigenlineIntSubmodule hΦ_inj
  have hfin_cyc : Finite ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L) :=
    finite_quotient_of_pos_nat_smul_le (cyclicIntLattice Φ_L) hD_pos
      (fun v ↦ eigenlineIntSubmodule_le Φ_L (hD_le v))
  have hFe_pos : 0 < Nat.card ((S → 𝓞 L) ⧸ F_e) := by
    rw [hFe_card]
    exact Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 hT_det_ne)
  have hfin_Fe : Finite ((S → 𝓞 L) ⧸ F_e) := Nat.finite_of_card_ne_zero hFe_pos.ne'
  have h_rel_mul : F_e.toAddSubgroup.relIndex (cyclicIntLattice Φ_L).toAddSubgroup *
      Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L) = Nat.card ((S → 𝓞 L) ⧸ F_e) := by
    have h1 := AddSubgroup.relIndex_mul_index
      (show F_e.toAddSubgroup ≤ (cyclicIntLattice Φ_L).toAddSubgroup from hFe_le)
    rwa [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card] at h1
  -- Show `p ∤ F_e.toAddSubgroup.relIndex (cyclicIntLattice Φ_L).toAddSubgroup` via surjectivity of `p • ·` on the quotient!
  have hp_not_dvd_rel : ¬p ∣ F_e.toAddSubgroup.relIndex (cyclicIntLattice Φ_L).toAddSubgroup := by
    let Q_rel := (cyclicIntLattice Φ_L).toAddSubgroup ⧸ F_e.toAddSubgroup.addSubgroupOf (cyclicIntLattice Φ_L).toAddSubgroup
    have hcard_Qrel : Nat.card Q_rel = F_e.toAddSubgroup.relIndex (cyclicIntLattice Φ_L).toAddSubgroup := by
      rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card]
    have hQrel_pos : 0 < Nat.card Q_rel := by
      rw [hcard_Qrel]
      exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at h_rel_mul; omega
    have hQrel_fin : Finite Q_rel := Nat.finite_of_card_ne_zero hQrel_pos.ne'
    have hsurj_p : Function.Surjective (nsmulAddMonoidHom p : Q_rel →+ Q_rel) := by
      intro q
      obtain ⟨⟨v, hv⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
      -- Show `∀ v ∈ cyclicIntLattice Φ_L, ∃ u ∈ F_e, ∃ w ∈ cyclicIntLattice Φ_L, v = u + (p : 𝓞 L) • w`.
      have hdecomp : ∀ v ∈ cyclicIntLattice Φ_L,
          ∃ u ∈ F_e, ∃ w ∈ cyclicIntLattice Φ_L, v = u + (p : 𝓞 L) • w := by
        intro v hv
        refine Submodule.span_induction
          (p := fun v _ ↦ ∃ u ∈ F_e, ∃ w ∈ cyclicIntLattice Φ_L, v = u + (p : 𝓞 L) • w)
          ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨x, rfl⟩
          obtain ⟨c, hc⟩ := he_mod 1 x
          rw [pow_one] at hc
          obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 hc
          let v_coeff : S → 𝓞 L := fun τ ↦ ringOfIntegersHom (algebraMap K L) (c (eS.symm τ))
          refine ⟨T *ᵥ v_coeff, ⟨v_coeff, rfl⟩, fun σ ↦ ringOfIntegersHom (Φ_L σ) z,
            Submodule.subset_span ⟨z, rfl⟩, funext fun σ ↦ ?_⟩
          have hσ_eq : ringOfIntegersHom (Φ_L σ) x =
              (∑ j : Fin d, ringOfIntegersHom (algebraMap K L) (c j) * ringOfIntegersHom (Φ_L σ) (e j)) +
              (p : 𝓞 L) * ringOfIntegersHom (Φ_L σ) z := by
            have hx_eq : x = (∑ j : Fin d, algebraMap (𝓞 K) (𝓞 E) (c j) * e j) + (p : 𝓞 E) * z := by
              linear_combination hz
            conv_lhs => rw [hx_eq]
            rw [map_add, map_sum, map_mul, map_natCast]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul]
            congr 1
            apply RingOfIntegers.ext
            exact σ.commutes (c j : K)
          dsimp only
          rw [hσ_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, T,
            Matrix.of_apply, v_coeff, Φ_L]
          congr 1
          rw [← Equiv.sum_comp eS]
          refine Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
        · exact ⟨0, F_e.zero_mem, 0, (cyclicIntLattice Φ_L).zero_mem, by simp⟩
        · rintro v₁ v₂ _ _ ⟨u₁, hu₁, w₁, hw₁, rfl⟩ ⟨u₂, hu₂, w₂, hw₂, rfl⟩
          exact ⟨u₁ + u₂, F_e.add_mem hu₁ hu₂, w₁ + w₂, (cyclicIntLattice Φ_L).add_mem hw₁ hw₂,
            by rw [smul_add]; abel⟩
        · rintro r v₁ _ ⟨u₁, hu₁, w₁, hw₁, rfl⟩
          exact ⟨r • u₁, F_e.smul_mem r hu₁, r • w₁, (cyclicIntLattice Φ_L).smul_mem r hw₁,
            by rw [smul_add, smul_comm]⟩
      obtain ⟨u, hu, w, hw, hvw⟩ := hdecomp v hv
      refine ⟨QuotientAddGroup.mk ⟨w, hw⟩, ?_⟩
      change p • (QuotientAddGroup.mk ⟨w, hw⟩ : Q_rel) = QuotientAddGroup.mk ⟨v, hv⟩
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq]
      change -(p • w) + v ∈ F_e
      have h_id : -(p • w) + v = u := by
        rw [hvw, show (p : 𝓞 L) • w = p • w from funext fun τ ↦ by simp [nsmul_eq_mul]]
        abel
      rwa [h_id]
    have hinj_p : Function.Injective (nsmulAddMonoidHom p : Q_rel →+ Q_rel) :=
      Finite.injective_iff_surjective.2 hsurj_p
    intro hp_dvd
    rw [← hcard_Qrel] at hp_dvd
    let : Fintype Q_rel := Fintype.ofFinite Q_rel
    rw [Nat.card_eq_fintype_card] at hp_dvd
    obtain ⟨x, hx_ord⟩ := exists_prime_addOrderOf_dvd_card p hp_dvd
    have hx_ne : x ≠ 0 := by intro h0; rw [h0, addOrderOf_zero] at hx_ord; exact hp.out.ne_one hx_ord.symm
    have hpx : (nsmulAddMonoidHom p) x = (nsmulAddMonoidHom p) 0 := by
      simp [← hx_ord, addOrderOf_nsmul_eq_zero]
    exact hx_ne (hinj_p hpx)
  -- Step 4: Compare `‖(Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L) : ℂ_[p])‖ ^ 2` with `‖differentIdeal‖ ^ [L : K]`!
  have hnorm_cyc_eq : ‖((Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L) : ℕ) : ℂ_[p])‖ ^ 2 =
      ‖((Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 E)) : ℕ) : ℂ_[p])‖ ^ Module.finrank K L := by
    have hcop_rel : p.Coprime (F_e.toAddSubgroup.relIndex (cyclicIntLattice Φ_L).toAddSubgroup) :=
      hp.out.coprime_iff_not_dvd.2 hp_not_dvd_rel
    have hnorm_rel : ‖((F_e.toAddSubgroup.relIndex (cyclicIntLattice Φ_L).toAddSubgroup : ℕ) : ℂ_[p])‖ = 1 :=
      hcop_rel.norm_natCast_eq_one ℂ_[p]
    have h1 : ‖((Nat.card ((S → 𝓞 L) ⧸ cyclicIntLattice Φ_L) : ℕ) : ℂ_[p])‖ =
        ‖((Nat.card ((S → 𝓞 L) ⧸ F_e) : ℕ) : ℂ_[p])‖ := by
      rw [← h_rel_mul, Nat.cast_mul, norm_mul, hnorm_rel, one_mul]
    rw [h1, hFe_card]
    have hnorm_sq : ‖((Algebra.norm ℤ T.det).natAbs : ℂ_[p])‖ ^ 2 =
        ‖(Algebra.norm ℚ ((algebraMap (𝓞 L) L T.det) ^ 2) : ℂ_[p])‖ := by
      have h_nat : ‖((Algebra.norm ℤ T.det).natAbs : ℂ_[p])‖ = ‖((Algebra.norm ℤ T.det : ℤ) : ℂ_[p])‖ := by
        rcases Int.natAbs_eq (Algebra.norm ℤ T.det) with h | h
        · conv_rhs => rw [h]; rw [Int.cast_natCast]
        · conv_rhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast, norm_neg]
      rw [h_nat, map_pow, ← Algebra.coe_norm_int T.det, Rat.cast_pow, Rat.cast_intCast, norm_pow]
    rw [hnorm_sq, hT_det_sq, ← Algebra.norm_norm (R := ℚ) (S := K), Algebra.norm_algebraMap,
      map_pow, Rat.cast_pow, norm_pow, he_discr]
  -- Step 5: Match the RHS of `norm_card_cyclicIntLattice_sq_eq_prod_emb` with `(RHS_goal) ^ [L : K]`!
  have h_emb_eq := norm_card_cyclicIntLattice_sq_eq_prod_emb hΦ_inj α hα_span
  rw [hnorm_cyc_eq] at h_emb_eq
  -- Group `emb : L →ₐ[ℚ] ℂ` by `ιK := emb.comp (IsScalarTower.toAlgHom ℚ K L) : K →ₐ[ℚ] ℂ`!
  let resK (emb : L →ₐ[ℚ] ℂ) : K →ₐ[ℚ] ℂ := emb.comp (IsScalarTower.toAlgHom ℚ K L)
  have hfiber_card (ιK : K →ₐ[ℚ] ℂ) :
      (Finset.univ.filter (fun emb : L →ₐ[ℚ] ℂ ↦ resK emb = ιK)).card = Module.finrank K L := by
    let : Algebra K ℂ := ιK.toRingHom.toAlgebra
    have : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun r ↦ (ιK.commutes r).symm
    let eqv : (Finset.univ.filter (fun emb : L →ₐ[ℚ] ℂ ↦ resK emb = ιK)) ≃ (L →ₐ[K] ℂ) :=
      { toFun := fun ⟨emb, hemb⟩ ↦
          { toFun := emb
            map_one' := map_one emb
            map_mul' := map_mul emb
            map_zero' := map_zero emb
            map_add' := map_add emb
            commutes' := fun a ↦ AlgHom.congr_fun (Finset.mem_filter.1 hemb).2 a }
        invFun := fun ψ ↦ ⟨ψ.restrictScalars ℚ, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          AlgHom.ext fun a ↦ ψ.commutes a⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)
        right_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl }
    rw [← Fintype.card_coe, Fintype.card_congr eqv, AlgHom.card K L ℂ]
  -- For each `emb : L →ₐ[ℚ] ℂ`, `σ ↦ emb.comp σ.toRingHom.toRatAlgHom` bijects `S` onto `{ ψ : E →ₐ[ℚ] ℂ | ψ|_K = resK emb }`!
  have h_emb_term (emb : L →ₐ[ℚ] ℂ) :
      (∏ q ∈ New.finPlacesAbove E p,
        ∏ τ₁ ∈ Finset.univ.filter (fun τ : S ↦ placeOfAlgHom p (emb.comp (Φ_L τ).toRatAlgHom) = q),
          ∏ τ₂ ∈ (Finset.univ.filter (fun τ : S ↦ placeOfAlgHom p (emb.comp (Φ_L τ).toRatAlgHom) = q)).erase τ₁,
            ‖(New.ιₚ (emb (Φ_L τ₁ (α q : E)) - emb (Φ_L τ₂ (α q : E))) : ℂ_[p])‖) =
      ∏ q ∈ New.finPlacesAbove E p,
        ∏ ψ₁ ∈ (algEmbFiber E p q).filter (fun ψ ↦ ψ.comp (IsScalarTower.toAlgHom ℚ K E) = resK emb),
          ∏ ψ₂ ∈ (algEmbFiber E p q).filter (fun ψ ↦ ψ ≠ ψ₁ ∧
            ψ.comp (IsScalarTower.toAlgHom ℚ K E) = ψ₁.comp (IsScalarTower.toAlgHom ℚ K E)),
            ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖ := by
    let mapEmb (τ : S) : E →ₐ[ℚ] ℂ := emb.comp (Φ_L τ).toRatAlgHom
    have hmap_inj : Function.Injective mapEmb := fun τ₁ τ₂ h ↦
      hΦ_inj (RingHom.ext fun x ↦ emb.injective (AlgHom.congr_fun h x))
    have hmap_res (τ : S) : (mapEmb τ).comp (IsScalarTower.toAlgHom ℚ K E) = resK emb :=
      AlgHom.ext fun a ↦ congrArg emb (τ.commutes a)
    have hmap_surj : ∀ ψ : E →ₐ[ℚ] ℂ, ψ.comp (IsScalarTower.toAlgHom ℚ K E) = resK emb →
        ∃ τ : S, mapEmb τ = ψ := by
      intro ψ hψ
      -- Count: `mapEmb '' univ ⊆ { ψ | ψ|_K = resK emb }`, both have cardinality `d = [E : K]`!
      have hcard_tgt : (Finset.univ.filter (fun ψ' : E →ₐ[ℚ] ℂ ↦
          ψ'.comp (IsScalarTower.toAlgHom ℚ K E) = resK emb)).card = d := by
        let : Algebra K ℂ := (resK emb).toRingHom.toAlgebra
        have : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq fun r ↦ ((resK emb).commutes r).symm
        let eqv : (Finset.univ.filter (fun ψ' : E →ₐ[ℚ] ℂ ↦
            ψ'.comp (IsScalarTower.toAlgHom ℚ K E) = resK emb)) ≃ (E →ₐ[K] ℂ) :=
          { toFun := fun ⟨ψ', hψ'⟩ ↦
              { toFun := ψ'
                map_one' := map_one ψ'
                map_mul' := map_mul ψ'
                map_zero' := map_zero ψ'
                map_add' := map_add ψ'
                commutes' := fun a ↦ AlgHom.congr_fun (Finset.mem_filter.1 hψ').2 a }
            invFun := fun φ ↦ ⟨φ.restrictScalars ℚ, Finset.mem_filter.2 ⟨Finset.mem_univ _,
              AlgHom.ext fun a ↦ φ.commutes a⟩⟩
            left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (AlgHom.ext fun _ ↦ rfl)
            right_inv := fun _ ↦ AlgHom.ext fun _ ↦ rfl }
        rw [← Fintype.card_coe, Fintype.card_congr eqv, AlgHom.card K E ℂ]
      have hsub : Finset.univ.image mapEmb ⊆ Finset.univ.filter (fun ψ' : E →ₐ[ℚ] ℂ ↦
          ψ'.comp (IsScalarTower.toAlgHom ℚ K E) = resK emb) := by
        intro ψ' hψ'
        obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hψ'
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmap_res τ⟩
      have heq_set : Finset.univ.image mapEmb = Finset.univ.filter (fun ψ' : E →ₐ[ℚ] ℂ ↦
          ψ'.comp (IsScalarTower.toAlgHom ℚ K E) = resK emb) :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_image_of_injective _ hmap_inj, Finset.card_univ, hcard_S, hcard_tgt])
      have hmem : ψ ∈ Finset.univ.image mapEmb := by
        rw [heq_set]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hψ⟩
      obtain ⟨τ, -, hτ⟩ := Finset.mem_image.1 hmem
      exact ⟨τ, hτ⟩
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    refine Finset.prod_bij (fun τ₁ _ ↦ mapEmb τ₁)
      (fun τ₁ hτ₁ ↦ Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hτ₁).2⟩, hmap_res τ₁⟩)
      (fun _ _ _ _ h ↦ hmap_inj h)
      (fun ψ₁ hψ₁ ↦ by
        obtain ⟨τ₁, rfl⟩ := hmap_surj ψ₁ (Finset.mem_filter.1 hψ₁).2
        exact ⟨τ₁, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 (Finset.mem_filter.1 hψ₁).1).2⟩, rfl⟩)
      (fun τ₁ _ ↦ ?_)
    refine Finset.prod_bij (fun τ₂ _ ↦ mapEmb τ₂)
      (fun τ₂ hτ₂ ↦ Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 (Finset.mem_erase.1 hτ₂).2).2⟩,
        fun h ↦ (Finset.mem_erase.1 hτ₂).1 (hmap_inj h),
        (hmap_res τ₂).trans (hmap_res τ₁).symm⟩)
      (fun _ _ _ _ h ↦ hmap_inj h)
      (fun ψ₂ hψ₂ ↦ by
        have hψ₂_res : ψ₂.comp (IsScalarTower.toAlgHom ℚ K E) = resK emb :=
          (Finset.mem_filter.1 hψ₂).2.2.trans (hmap_res τ₁)
        obtain ⟨τ₂, rfl⟩ := hmap_surj ψ₂ hψ₂_res
        exact ⟨τ₂, Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_filter.1 hψ₂).2.1 (congrArg mapEmb h),
          Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (Finset.mem_filter.1 (Finset.mem_filter.1 hψ₂).1).2⟩⟩, rfl⟩)
      (fun τ₂ _ ↦ rfl)
  -- Group `∏ emb : L →ₐ[ℚ] ℂ` by `ιK = resK emb : K →ₐ[ℚ] ℂ`, collapse each fiber of size `[L : K]`!
  have hpart_emb : (Finset.univ : Finset (L →ₐ[ℚ] ℂ)) =
      (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).biUnion (fun ιK ↦ Finset.univ.filter (fun emb ↦ resK emb = ιK)) := by
    ext emb; simp
  have hdisj_emb : Set.PairwiseDisjoint ((Finset.univ : Finset (K →ₐ[ℚ] ℂ)) : Set (K →ₐ[ℚ] ℂ))
      (fun ιK ↦ Finset.univ.filter (fun emb : L →ₐ[ℚ] ℂ ↦ resK emb = ιK)) := by
    intro ι₁ _ ι₂ _ hne
    exact Finset.disjoint_left.2 fun emb h1 h2 ↦
      hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  have h_rhs_pow :
      (∏ emb : L →ₐ[ℚ] ℂ,
        ∏ q ∈ New.finPlacesAbove E p,
          ∏ τ₁ ∈ Finset.univ.filter (fun τ : S ↦ placeOfAlgHom p (emb.comp (Φ_L τ).toRatAlgHom) = q),
            ∏ τ₂ ∈ (Finset.univ.filter (fun τ : S ↦ placeOfAlgHom p (emb.comp (Φ_L τ).toRatAlgHom) = q)).erase τ₁,
              ‖(New.ιₚ (emb (Φ_L τ₁ (α q : E)) - emb (Φ_L τ₂ (α q : E))) : ℂ_[p])‖) =
      (∏ q ∈ New.finPlacesAbove E p,
        ∏ ψ₁ ∈ algEmbFiber E p q,
          ∏ ψ₂ ∈ (algEmbFiber E p q).filter (fun ψ ↦ ψ ≠ ψ₁ ∧
            ψ.comp (IsScalarTower.toAlgHom ℚ K E) = ψ₁.comp (IsScalarTower.toAlgHom ℚ K E)),
            ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖) ^ Module.finrank K L := by
    rw [Finset.prod_congr rfl fun emb _ ↦ h_emb_term emb]
    have hsplit :
        (∏ emb : L →ₐ[ℚ] ℂ,
          ∏ q ∈ New.finPlacesAbove E p,
            ∏ ψ₁ ∈ (algEmbFiber E p q).filter (fun ψ ↦ ψ.comp (IsScalarTower.toAlgHom ℚ K E) = resK emb),
              ∏ ψ₂ ∈ (algEmbFiber E p q).filter (fun ψ ↦ ψ ≠ ψ₁ ∧
                ψ.comp (IsScalarTower.toAlgHom ℚ K E) = ψ₁.comp (IsScalarTower.toAlgHom ℚ K E)),
                ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖) =
        ∏ ιK : K →ₐ[ℚ] ℂ,
          (∏ q ∈ New.finPlacesAbove E p,
            ∏ ψ₁ ∈ (algEmbFiber E p q).filter (fun ψ ↦ ψ.comp (IsScalarTower.toAlgHom ℚ K E) = ιK),
              ∏ ψ₂ ∈ (algEmbFiber E p q).filter (fun ψ ↦ ψ ≠ ψ₁ ∧
                ψ.comp (IsScalarTower.toAlgHom ℚ K E) = ψ₁.comp (IsScalarTower.toAlgHom ℚ K E)),
                ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖) ^ Module.finrank K L := by
      conv_lhs => rw [hpart_emb]
      rw [Finset.prod_biUnion hdisj_emb]
      refine Finset.prod_congr rfl fun ιK _ ↦ ?_
      have hconst : ∀ emb ∈ Finset.univ.filter (fun emb : L →ₐ[ℚ] ℂ ↦ resK emb = ιK),
          (∏ q ∈ New.finPlacesAbove E p,
            ∏ ψ₁ ∈ (algEmbFiber E p q).filter (fun ψ ↦ ψ.comp (IsScalarTower.toAlgHom ℚ K E) = resK emb),
              ∏ ψ₂ ∈ (algEmbFiber E p q).filter (fun ψ ↦ ψ ≠ ψ₁ ∧
                ψ.comp (IsScalarTower.toAlgHom ℚ K E) = ψ₁.comp (IsScalarTower.toAlgHom ℚ K E)),
                ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖) =
          ∏ q ∈ New.finPlacesAbove E p,
            ∏ ψ₁ ∈ (algEmbFiber E p q).filter (fun ψ ↦ ψ.comp (IsScalarTower.toAlgHom ℚ K E) = ιK),
              ∏ ψ₂ ∈ (algEmbFiber E p q).filter (fun ψ ↦ ψ ≠ ψ₁ ∧
                ψ.comp (IsScalarTower.toAlgHom ℚ K E) = ψ₁.comp (IsScalarTower.toAlgHom ℚ K E)),
                ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖ := by
        intro emb hemb
        rw [(Finset.mem_filter.1 hemb).2]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, hfiber_card ιK]
    rw [hsplit]
    rw [Finset.prod_pow (s := (Finset.univ : Finset (K →ₐ[ℚ] ℂ)))]
    refine congrArg (· ^ Module.finrank K L) ?_
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have hpart_q : algEmbFiber E p q =
        (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).biUnion
          (fun ιK ↦ (algEmbFiber E p q).filter (fun ψ ↦ ψ.comp (IsScalarTower.toAlgHom ℚ K E) = ιK)) := by
      ext ψ; simp
    have hdisj_q : Set.PairwiseDisjoint ((Finset.univ : Finset (K →ₐ[ℚ] ℂ)) : Set (K →ₐ[ℚ] ℂ))
        (fun ιK ↦ (algEmbFiber E p q).filter (fun ψ ↦ ψ.comp (IsScalarTower.toAlgHom ℚ K E) = ιK)) := by
      intro ι₁ _ ι₂ _ hne
      exact Finset.disjoint_left.2 fun ψ h1 h2 ↦
        hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [← Finset.prod_biUnion hdisj_q, ← hpart_q]
  rw [h_rhs_pow] at h_emb_eq
  have hlhs_nn : 0 ≤ ‖((Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 E)) : ℕ) : ℂ_[p])‖ := norm_nonneg _
  have hrhs_nn : 0 ≤ ∏ q ∈ New.finPlacesAbove E p,
      ∏ ψ₁ ∈ algEmbFiber E p q,
        ∏ ψ₂ ∈ (algEmbFiber E p q).filter (fun ψ ↦ ψ ≠ ψ₁ ∧
          ψ.comp (IsScalarTower.toAlgHom ℚ K E) = ψ₁.comp (IsScalarTower.toAlgHom ℚ K E)),
          ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖ :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  exact (pow_left_inj₀ hlhs_nn hrhs_nn (Module.finrank_pos (R := K) (M := L)).ne').1 h_emb_eq

end RelativeDiscriminant

/-! ## §4. Exact Galois Sign-Flip Average & Cyclic CM Lie-Lattice Index Identity -/

section StageIndexIdentity

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Characterization of the stage CM type `P.Φ s` inside `P.E s →ₐ[ℚ] ℂ`:**
an embedding `ψ : P.E s →ₐ[ℚ] ℂ` equals `(Φ τ).toRatAlgHom` for some `τ : P.Φ s` iff
`0 < (ψ (P.rE s)).im`. -/
lemma exists_phi_eq_iff_rE_im_pos (P : New.Parameters k) (s : ℕ) (ψ : P.E s →ₐ[ℚ] ℂ) :
    (∃ τ : P.Φ s, (New.Φ τ).toRatAlgHom = ψ) ↔ 0 < (ψ (P.rE s)).im := by
  constructor
  · rintro ⟨τ, rfl⟩
    exact P.phi_rE_im_pos s τ
  · intro hpos
    let τ : P.Φ s := InfinitePlace.mk ψ.toRingHom
    have hcase : ψ.toRingHom = New.Φ τ ∨ ψ.toRingHom = (starRingEnd ℂ).comp (New.Φ τ) := by
      rcases InfinitePlace.mk_eq_iff.1 (New.mk_Φ τ) with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by
          ext x
          have h1 := RingHom.congr_fun h x
          simpa [ComplexEmbedding.conjugate] using h1.symm)
    rcases hcase with h | h
    · exact ⟨τ, AlgHom.ext fun x ↦ (RingHom.congr_fun h x).symm⟩
    · exfalso
      have h1 : ψ (P.rE s) = starRingEnd ℂ (New.Φ τ (P.rE s)) := RingHom.congr_fun h (P.rE s)
      have h2 := P.phi_rE_im_pos s τ
      rw [h1, Complex.conj_im] at hpos
      linarith

/-- For any `ψ : P.E s →ₐ[ℚ] ℂ`, `ψ (P.rE s)` equals `± (I * √(ρ(P.δ)))` where
`ρ = InfinitePlace.mk (ψ|_k)`. -/
lemma apply_rE_eq_or_neg (P : New.Parameters k) (s : ℕ) (ψ : P.E s →ₐ[ℚ] ℂ) :
    let ρ : InfinitePlace k := InfinitePlace.mk (ψ.toRingHom.comp (algebraMap k (P.E s)))
    ψ (P.rE s) = Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re ∨
      ψ (P.rE s) = -(Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re) := by
  intro ρ
  have hreal : ComplexEmbedding.IsReal (ψ.toRingHom.comp (algebraMap k (P.E s))) :=
    IsTotallyReal.complexEmbedding_isReal _
  have hρ_emb : ρ.embedding = ψ.toRingHom.comp (algebraMap k (P.E s)) :=
    InfinitePlace.embedding_mk_eq_of_isReal hreal
  have hδ_real : ρ.embedding (P.δ : k) = ((ρ.embedding (P.δ : k)).re : ℂ) := by
    have hst : starRingEnd ℂ (ρ.embedding (P.δ : k)) = ρ.embedding (P.δ : k) :=
      RingHom.congr_fun (ComplexEmbedding.isReal_iff.1
        (IsTotallyReal.complexEmbedding_isReal ρ.embedding)) (P.δ : k)
    have him : (ρ.embedding (P.δ : k)).im = 0 := by
      have := congrArg Complex.im hst; simp at this; linarith
    exact Complex.ext rfl (by simpa using him)
  have hrE_sq : (P.rE s) ^ 2 = -algebraMap k (P.E s) (P.δ : k) := by
    rw [New.Parameters.rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, hrE_sq, map_neg, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (P.δ_totPos ρ.embedding).le, neg_one_mul, ← hδ_real, hρ_emb]
  rfl

/-- Elementary counting lemma on `InfinitePlace k → ℤˣ`: the number of sign vectors with a single
prescribed coordinate `ε ρ = c` satisfies `2 * #{ε | ε ρ = c} = 2 ^ #InfinitePlace k`. -/
private lemma two_mul_card_sign_eq_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) (c : ℤˣ) :
    2 * (Finset.univ.filter (fun ε : α → ℤˣ ↦ ε a = c)).card = Fintype.card (α → ℤˣ) := by
  let flip : (α → ℤˣ) → (α → ℤˣ) := fun ε x ↦ if x = a then -(ε a) else ε x
  have hbij : (Finset.univ.filter (fun ε : α → ℤˣ ↦ ε a = -c)).card =
      (Finset.univ.filter (fun ε : α → ℤˣ ↦ ε a = c)).card := by
    refine Finset.card_bij (fun ε _ ↦ flip ε)
      (fun ε hε ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simp [flip, (Finset.mem_filter.1 hε).2]⟩)
      (fun ε₁ _ ε₂ _ h ↦ funext fun x ↦ by
        by_cases hx : x = a
        · subst hx
          have h1 := congrFun h x
          simp only [flip, ↓reduceIte, neg_inj] at h1
          exact h1
        · have h1 := congrFun h x
          simpa [flip, hx] using h1)
      (fun ε hε ↦ ⟨flip ε, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simp [flip, (Finset.mem_filter.1 hε).2]⟩, funext fun x ↦ by
        by_cases hx : x = a <;> simp [flip, hx]⟩)
  have hpart : (Finset.univ : Finset (α → ℤˣ)) =
      Finset.univ.filter (fun ε : α → ℤˣ ↦ ε a = c) ∪
      Finset.univ.filter (fun ε : α → ℤˣ ↦ ε a = -c) := by
    ext ε
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases Int.units_eq_one_or (ε a) with h1 | h1 <;> rcases Int.units_eq_one_or c with hc | hc <;>
      simp [h1, hc]
  have hdisj : Disjoint (Finset.univ.filter (fun ε : α → ℤˣ ↦ ε a = c))
      (Finset.univ.filter (fun ε : α → ℤˣ ↦ ε a = -c)) := by
    rw [Finset.disjoint_filter]
    intro ε _ h1 h2
    rw [h1] at h2
    rcases Int.units_eq_one_or c with hc | hc <;> simp [hc] at h2
  have htot := congrArg Finset.card hpart
  rw [Finset.card_univ, Finset.card_union_of_disjoint hdisj, hbij, ← two_mul] at htot
  exact htot.symm

/-- Elementary counting lemma on `InfinitePlace k → ℤˣ`: for two distinct coordinates `a₁ ≠ a₂`,
`4 * #{ε | ε a₁ = c₁ ∧ ε a₂ = c₂} = Fintype.card (α → ℤˣ)`. -/
private lemma four_mul_card_sign_eq_two {α : Type*} [Fintype α] [DecidableEq α]
    {a₁ a₂ : α} (hne : a₁ ≠ a₂) (c₁ c₂ : ℤˣ) :
    4 * (Finset.univ.filter (fun ε : α → ℤˣ ↦ ε a₁ = c₁ ∧ ε a₂ = c₂)).card =
      Fintype.card (α → ℤˣ) := by
  let flip2 : (α → ℤˣ) → (α → ℤˣ) := fun ε x ↦ if x = a₂ then -(ε a₂) else ε x
  have hbij : (Finset.univ.filter (fun ε : α → ℤˣ ↦ ε a₁ = c₁ ∧ ε a₂ = -c₂)).card =
      (Finset.univ.filter (fun ε : α → ℤˣ ↦ ε a₁ = c₁ ∧ ε a₂ = c₂)).card := by
    refine Finset.card_bij (fun ε _ ↦ flip2 ε)
      (fun ε hε ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simp [flip2, hne, (Finset.mem_filter.1 hε).2.1, (Finset.mem_filter.1 hε).2.2]⟩)
      (fun ε₁ _ ε₂ _ h ↦ funext fun x ↦ by
        by_cases hx : x = a₂
        · subst hx
          have h1 := congrFun h x
          simp only [flip2, ↓reduceIte, neg_inj] at h1
          exact h1
        · have h1 := congrFun h x
          simpa [flip2, hx] using h1)
      (fun ε hε ↦ ⟨flip2 ε, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simp [flip2, hne, (Finset.mem_filter.1 hε).2.1, (Finset.mem_filter.1 hε).2.2]⟩,
        funext fun x ↦ by by_cases hx : x = a₂ <;> simp [flip2, hx]⟩)
  have hpart : Finset.univ.filter (fun ε : α → ℤˣ ↦ ε a₁ = c₁) =
      Finset.univ.filter (fun ε : α → ℤˣ ↦ ε a₁ = c₁ ∧ ε a₂ = c₂) ∪
      Finset.univ.filter (fun ε : α → ℤˣ ↦ ε a₁ = c₁ ∧ ε a₂ = -c₂) := by
    ext ε
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h1
      rcases Int.units_eq_one_or (ε a₂) with h2 | h2 <;> rcases Int.units_eq_one_or c₂ with hc | hc <;>
        simp [h1, h2, hc]
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
  have hdisj : Disjoint (Finset.univ.filter (fun ε : α → ℤˣ ↦ ε a₁ = c₁ ∧ ε a₂ = c₂))
      (Finset.univ.filter (fun ε : α → ℤˣ ↦ ε a₁ = c₁ ∧ ε a₂ = -c₂)) := by
    rw [Finset.disjoint_filter]
    intro ε _ h1 h2
    rw [h1.2] at h2
    rcases Int.units_eq_one_or c₂ with hc | hc <;> simp [hc] at h2
  have h1 := two_mul_card_sign_eq_one a₁ c₁
  rw [hpart, Finset.card_union_of_disjoint hdisj, hbij] at h1
  omega

/-- **EXACT NATURAL-NUMBER IDENTITY FOR THE CYCLIC CM LIE-LATTICE INDEX (UNCONDITIONAL, GENERAL `k`):**
for EVERY totally real number field `k`, EVERY `P : Parameters k`, EVERY stage `s : ℕ`, and EVERY
number field `L : IntermediateField ℚ ℂ` carrying lifts `Φ_L : P.Φ s → (P.E s →+* L)` of `New.Φ`:
`[A_Φ : R_Φ] ^ 4 * ((|discr k| * P.d) ^ [P.E s : P.F]) ^ [L : ℚ] = |discr (P.E s)| ^ [L : ℚ]`. -/
theorem card_cyclicIntLattice_pow_four_mul_eq
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (Φ_L : P.Φ s → (P.E s →+* L))
    (hΦ : ∀ (τ : P.Φ s) (x : P.E s), (Φ_L τ x : ℂ) = New.Φ τ x) :
    (Nat.card ((P.Φ s → 𝓞 L) ⧸ cyclicIntLattice Φ_L)) ^ 4 *
      (((NumberField.discr k).natAbs * P.d) ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ L =
      ((NumberField.discr (P.E s)).natAbs) ^ Module.finrank ℚ L := by
  have hΦ_inj : Function.Injective Φ_L := by
    intro τ₁ τ₂ heq
    have hphi : New.Φ τ₁ = New.Φ τ₂ := RingHom.ext fun x ↦ by
      rw [← hΦ τ₁ x, ← hΦ τ₂ x, heq]
    have hmk : InfinitePlace.mk (New.Φ τ₁) = InfinitePlace.mk (New.Φ τ₂) := congrArg _ hphi
    simpa only [New.mk_Φ] using hmk
  obtain ⟨D, hD_pos, hD_le⟩ := exists_pos_nat_smul_top_le_eigenlineIntSubmodule hΦ_inj
  have : Finite ((P.Φ s → 𝓞 L) ⧸ cyclicIntLattice Φ_L) :=
    finite_quotient_of_pos_nat_smul_le (cyclicIntLattice Φ_L) hD_pos
      (fun v ↦ eigenlineIntSubmodule_le Φ_L (hD_le v))
  set C : ℕ := Nat.card ((P.Φ s → 𝓞 L) ⧸ cyclicIntLattice Φ_L)
  have hC_pos : 0 < C := Nat.card_pos
  have hdk_pos : 0 < (NumberField.discr k).natAbs := Int.natAbs_pos.2 (NumberField.discr_ne_zero k)
  have hd_pos : 0 < P.d := P.d_prime.pos
  have hdE_pos : 0 < (NumberField.discr (P.E s)).natAbs := Int.natAbs_pos.2 (NumberField.discr_ne_zero _)
  have hlhs_pos : 0 < C ^ 4 * (((NumberField.discr k).natAbs * P.d) ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ L :=
    by positivity
  have hrhs_pos : 0 < ((NumberField.discr (P.E s)).natAbs) ^ Module.finrank ℚ L := by positivity
  -- Prove equality prime by prime via `ℂ_[p]`-norms!
  apply Nat.eq_of_factorization_eq hlhs_pos.ne' hrhs_pos.ne'
  intro p
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    -- Pick any `New.PadicPlace p` (from an arbitrary ring isomorphism `ℂ ≃+* ℂ_[p]`? Wait: use `New.padicPlace_nonempty` or `PadicAlgCl`!).
    -- Wait: let's check how `New.PadicPlace p` is constructed unconditionally from `Fact p.Prime`!
    have hnorm_p_eq : ∀ [New.PadicPlace p],
        ‖(C : ℂ_[p])‖ ^ 4 *
          (‖((NumberField.discr k).natAbs : ℂ_[p])‖ * ‖(P.d : ℂ_[p])‖) ^
            (Module.finrank P.F (P.E s) * Module.finrank ℚ L) =
          ‖((NumberField.discr (P.E s)).natAbs : ℂ_[p])‖ ^ Module.finrank ℚ L := by
      intro _
      -- Choose local monogenic generators `α` of `𝓞 (P.E s)` at all `q ∈ finPlacesAbove (P.E s) p`.
      let α : New.FinPlace (P.E s) → 𝓞 (P.E s) := fun q ↦
        if hq : q ∈ New.finPlacesAbove (P.E s) p then
          (ERH.YuanZhangDisc.exists_local_monogenic_gen (k := P.E s) (p := p) hq).choose
        else 0
      have hα_span : ∀ q ∈ New.finPlacesAbove (P.E s) p, ∀ (K : ℕ) (x : 𝓞 (P.E s)),
          ∃ c : Fin q.localDeg → ℤ,
            x - ∑ j : Fin q.localDeg, c j • (α q) ^ (j : ℕ) ∈
              q.asIdeal ^ (K * q.asIdeal.ramificationIdx ℤ) := by
        intro q hq K x
        dsimp only [α]; rw [dite_eq_left hq]
        exact (ERH.YuanZhangDisc.exists_local_monogenic_gen (k := P.E s) (p := p) hq).choose_spec.2 K x
      -- Rewrite `‖(C : ℂ_[p])‖ ^ 2` via `norm_card_cyclicIntLattice_sq_eq_prod_emb` and indicator over `Ψ emb`.
      let Ψ (emb : L →ₐ[ℚ] ℂ) : Finset (P.E s →ₐ[ℚ] ℂ) :=
        Finset.univ.image fun τ : P.Φ s ↦ emb.comp (Φ_L τ).toRatAlgHom
      have hC2_eq (g : ℂ ≃+* ℂ) :
          ‖(C : ℂ_[p])‖ ^ 2 =
            ∏ emb : L →ₐ[ℚ] ℂ,
              ∏ q ∈ New.finPlacesAbove (P.E s) p,
                ∏ ψ₁ ∈ algEmbFiber (P.E s) p q,
                  ∏ ψ₂ ∈ (algEmbFiber (P.E s) p q).erase ψ₁,
                    if ψ₁ ∈ Ψ ((g.toRingHom.comp emb.toRingHom).toRatAlgHom) ∧
                       ψ₂ ∈ Ψ ((g.toRingHom.comp emb.toRingHom).toRatAlgHom)
                    then ‖(New.ιₚ (ψ₁ (α q : P.E s) - ψ₂ (α q : P.E s)) : ℂ_[p])‖
                    else 1 := by
        have hbase := norm_card_cyclicIntLattice_sq_eq_prod_emb hΦ_inj α hα_span
        -- Reindex `emb ↦ g ∘ emb`!
        let eG : (L →ₐ[ℚ] ℂ) ≃ (L →ₐ[ℚ] ℂ) :=
          { toFun := fun emb ↦ (g.toRingHom.comp emb.toRingHom).toRatAlgHom
            invFun := fun emb ↦ (g.symm.toRingHom.comp emb.toRingHom).toRatAlgHom
            left_inv := fun emb ↦ AlgHom.ext fun x ↦ g.symm_apply_apply (emb x)
            right_inv := fun emb ↦ AlgHom.ext fun x ↦ g.apply_symm_apply (emb x) }
        rw [hbase, ← Equiv.prod_comp eG]
        refine Finset.prod_congr rfl fun emb _ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
        set emb' : L →ₐ[ℚ] ℂ := eG emb
        let mapE (τ : P.Φ s) : P.E s →ₐ[ℚ] ℂ := emb'.comp (Φ_L τ).toRatAlgHom
        have hmap_inj : Function.Injective mapE := fun τ₁ τ₂ h ↦
          hΦ_inj (RingHom.ext fun x ↦ emb'.injective (AlgHom.congr_fun h x))
        -- Rewrite the RHS product by restricting to `ψ₁ ∈ Ψ emb'` and `ψ₂ ∈ Ψ emb'`.
        have hrhs_filt :
            (∏ ψ₁ ∈ algEmbFiber (P.E s) p q, ∏ ψ₂ ∈ (algEmbFiber (P.E s) p q).erase ψ₁,
              if ψ₁ ∈ Ψ emb' ∧ ψ₂ ∈ Ψ emb'
              then ‖(New.ιₚ (ψ₁ (α q : P.E s) - ψ₂ (α q : P.E s)) : ℂ_[p])‖
              else 1) =
            ∏ ψ₁ ∈ (algEmbFiber (P.E s) p q).filter (· ∈ Ψ emb'),
              ∏ ψ₂ ∈ ((algEmbFiber (P.E s) p q).filter (· ∈ Ψ emb')).erase ψ₁,
                ‖(New.ιₚ (ψ₁ (α q : P.E s) - ψ₂ (α q : P.E s)) : ℂ_[p])‖ := by
          rw [Finset.prod_filter]
          refine Finset.prod_congr rfl fun ψ₁ _ ↦ ?_
          by_cases h1 : ψ₁ ∈ Ψ emb'
          · rw [ite_eq_left h1]
            have hfilt2 : ((algEmbFiber (P.E s) p q).filter (· ∈ Ψ emb')).erase ψ₁ =
                ((algEmbFiber (P.E s) p q).erase ψ₁).filter (· ∈ Ψ emb') := by
              ext ψ₂; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
            rw [hfilt2, Finset.prod_filter]
            refine Finset.prod_congr rfl fun ψ₂ _ ↦ by simp [h1]
          · rw [ite_eq_right h1]
            exact Finset.prod_eq_one fun ψ₂ _ ↦ by simp [h1]
        change (∏ τ₁ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ placeOfAlgHom p (emb'.comp (Φ_L τ).toRatAlgHom) = q),
            ∏ τ₂ ∈ (Finset.univ.filter (fun τ : P.Φ s ↦ placeOfAlgHom p (emb'.comp (Φ_L τ).toRatAlgHom) = q)).erase τ₁,
              ‖(New.ιₚ (emb' (Φ_L τ₁ (α q : P.E s)) - emb' (Φ_L τ₂ (α q : P.E s))) : ℂ_[p])‖) =
          ∏ ψ₁ ∈ algEmbFiber (P.E s) p q, ∏ ψ₂ ∈ (algEmbFiber (P.E s) p q).erase ψ₁,
            if ψ₁ ∈ Ψ emb' ∧ ψ₂ ∈ Ψ emb'
            then ‖(New.ιₚ (ψ₁ (α q : P.E s) - ψ₂ (α q : P.E s)) : ℂ_[p])‖
            else 1
        rw [hrhs_filt]
        refine Finset.prod_bij (fun τ₁ _ ↦ mapE τ₁)
          (fun τ₁ hτ₁ ↦ Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (Finset.mem_filter.1 hτ₁).2⟩, Finset.mem_image.2 ⟨τ₁, Finset.mem_univ _, rfl⟩⟩)
          (fun _ _ _ _ h ↦ hmap_inj h)
          (fun ψ₁ hψ₁ ↦ by
            obtain ⟨τ₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hψ₁).2
            exact ⟨τ₁, Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Finset.mem_filter.1 (Finset.mem_filter.1 hψ₁).1).2⟩, rfl⟩)
          (fun τ₁ _ ↦ ?_)
        refine Finset.prod_bij (fun τ₂ _ ↦ mapE τ₂)
          (fun τ₂ hτ₂ ↦ Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hτ₂).1 (hmap_inj h),
            Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Finset.mem_filter.1 (Finset.mem_erase.1 hτ₂).2).2⟩,
              Finset.mem_image.2 ⟨τ₂, Finset.mem_univ _, rfl⟩⟩⟩)
          (fun _ _ _ _ h ↦ hmap_inj h)
          (fun ψ₂ hψ₂ ↦ by
            obtain ⟨τ₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (Finset.mem_erase.1 hψ₂).2).2
            exact ⟨τ₂, Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hψ₂).1 (congrArg mapE h),
              Finset.mem_filter.2 ⟨Finset.mem_univ _,
                (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_erase.1 hψ₂).2).1).2⟩⟩, rfl⟩)
          (fun τ₂ _ ↦ rfl)
      -- For each `ε : InfinitePlace k → ℤˣ`, pick the inertia sign-flip `gC ε : ℂ ≃+* ℂ`.
      choose gC hgC_k _ hgC_r using fun ε : InfinitePlace k → ℤˣ ↦
        ERH.MarkedCotangent.exists_aut_signFlip_fixing_rootOfUnity P s ε (z_cyc := 1) (one_pow _)
      -- Multiply `hC2_eq (gC ε)` over all `ε : InfinitePlace k → ℤˣ` and raise to the 4th power!
      set N_sign : ℕ := Fintype.card (InfinitePlace k → ℤˣ)
      have hN_sign_pos : 0 < N_sign := Fintype.card_pos
      have h_avg_prod :
          (‖(C : ℂ_[p])‖ ^ 8) ^ N_sign =
            ∏ emb : L →ₐ[ℚ] ℂ,
              ∏ q ∈ New.finPlacesAbove (P.E s) p,
                ∏ ψ₁ ∈ algEmbFiber (P.E s) p q,
                  ∏ ψ₂ ∈ (algEmbFiber (P.E s) p q).erase ψ₁,
                    ‖(New.ιₚ (ψ₁ (α q : P.E s) - ψ₂ (α q : P.E s)) : ℂ_[p])‖ ^
                      (4 * (Finset.univ.filter fun ε : InfinitePlace k → ℤˣ ↦
                        ψ₁ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom) ∧
                        ψ₂ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom)).card) := by
        have hstep : (‖(C : ℂ_[p])‖ ^ 2) ^ N_sign =
            ∏ ε : InfinitePlace k → ℤˣ,
              ∏ emb : L →ₐ[ℚ] ℂ,
                ∏ q ∈ New.finPlacesAbove (P.E s) p,
                  ∏ ψ₁ ∈ algEmbFiber (P.E s) p q,
                    ∏ ψ₂ ∈ (algEmbFiber (P.E s) p q).erase ψ₁,
                      if ψ₁ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom) ∧
                         ψ₂ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom)
                      then ‖(New.ιₚ (ψ₁ (α q : P.E s) - ψ₂ (α q : P.E s)) : ℂ_[p])‖
                      else 1 := by
          rw [show N_sign = (Finset.univ : Finset (InfinitePlace k → ℤˣ)).card from
            (Finset.card_univ).symm, ← Finset.prod_const]
          exact Finset.prod_congr rfl fun ε _ ↦ hC2_eq (gC ε)
        have hpow4 := congrArg (· ^ 4) hstep
        rw [← pow_mul, ← pow_mul, show 2 * (N_sign * 4) = 8 * N_sign by ring, pow_mul] at hpow4
        rw [hpow4]
        -- Swap `∏ ε` all the way inside and push `^ 4` inside!
        rw [Finset.prod_comm]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun emb _ ↦ ?_
        rw [Finset.prod_comm, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [Finset.prod_comm, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun ψ₁ _ ↦ ?_
        rw [Finset.prod_comm, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun ψ₂ _ ↦ ?_
        rw [← Finset.prod_filter, Finset.prod_const, ← pow_mul, mul_comm]
      -- Evaluate `4 * #{ε | ψ₁ ∈ Ψ(gC ε ∘ emb) ∧ ψ₂ ∈ Ψ(gC ε ∘ emb)}` in Cases A, B, C!
      have hcount (emb : L →ₐ[ℚ] ℂ) (ψ₁ ψ₂ : P.E s →ₐ[ℚ] ℂ) :
          4 * (Finset.univ.filter fun ε : InfinitePlace k → ℤˣ ↦
            ψ₁ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom) ∧
            ψ₂ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom)).card =
            if ψ₂.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) =
               ψ₁.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) then 2 * N_sign
            else if ψ₂.comp (IsScalarTower.toAlgHom ℚ k (P.E s)) =
                    ψ₁.comp (IsScalarTower.toAlgHom ℚ k (P.E s)) then 0
            else N_sign := by
        -- Extend `emb : L →ₐ[ℚ] ℂ` to a ring automorphism `embC : ℂ ≃+* ℂ`.
        obtain ⟨embC, hembC⟩ := New.exists_ringEquiv_extend rfl L.val.toRingHom emb.toRingHom
          L.val.injective emb.injective
        -- Characterize `ψ ∈ Ψ (gC ε ∘ emb)` as `ε ρ_ψ = b₀ ψ`!
        let ρOf (ψ : P.E s →ₐ[ℚ] ℂ) : InfinitePlace k :=
          InfinitePlace.mk (ψ.toRingHom.comp (algebraMap k (P.E s)))
        let b₀ (ψ : P.E s →ₐ[ℚ] ℂ) : ℤˣ :=
          if 0 < (embC.symm (ψ (P.rE s))).im then 1 else -1
        have hmem_iff (ε : InfinitePlace k → ℤˣ) (ψ : P.E s →ₐ[ℚ] ℂ) :
            ψ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom) ↔ ε (ρOf ψ) = b₀ ψ := by
          have hgC_inv (ρ : InfinitePlace k) :
              (gC ε).symm (Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re) =
                ((ε ρ : ℤ) : ℂ) * (Complex.I * Real.sqrt (ρ.embedding (P.δ : k)).re) := by
            apply (gC ε).injective
            rw [RingEquiv.apply_symm_apply, map_mul, map_intCast, hgC_r ε ρ, ← mul_assoc]
            rcases Int.units_eq_one_or (ε ρ) with h | h <;> simp [h]
          have hgC_inv_rE :
              (gC ε).symm (ψ (P.rE s)) = ((ε (ρOf ψ) : ℤ) : ℂ) * ψ (P.rE s) := by
            rcases apply_rE_eq_or_neg P s ψ with h | h
            · rw [h, hgC_inv (ρOf ψ)]
            · rw [h, map_neg, hgC_inv (ρOf ψ), mul_neg]
          have hmem_eq :
              ψ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom) ↔
                ∃ τ : P.Φ s, (New.Φ τ).toRatAlgHom =
                  (embC.symm.toRingHom.comp ((gC ε).symm.toRingHom.comp ψ.toRingHom)).toRatAlgHom := by
            simp only [Ψ, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨τ, hτ⟩
              refine ⟨τ, AlgHom.ext fun x ↦ ?_⟩
              have h1 := AlgHom.congr_fun hτ x
              change gC ε (emb.toRingHom (Φ_L τ x)) = ψ x at h1
              rw [← hembC (Φ_L τ x), show (L.val.toRingHom (Φ_L τ x) : ℂ) = New.Φ τ x from hΦ τ x] at h1
              change New.Φ τ x = embC.symm ((gC ε).symm (ψ x))
              rw [← h1, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
            · rintro ⟨τ, hτ⟩
              refine ⟨τ, AlgHom.ext fun x ↦ ?_⟩
              have h1 := AlgHom.congr_fun hτ x
              change New.Φ τ x = embC.symm ((gC ε).symm (ψ x)) at h1
              change gC ε (emb.toRingHom (Φ_L τ x)) = ψ x
              rw [← hembC (Φ_L τ x), show (L.val.toRingHom (Φ_L τ x) : ℂ) = New.Φ τ x from hΦ τ x,
                h1, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
          rw [hmem_eq, exists_phi_eq_iff_rE_im_pos]
          change 0 < (embC.symm ((gC ε).symm (ψ (P.rE s)))).im ↔ ε (ρOf ψ) = b₀ ψ
          rw [hgC_inv_rE, map_mul, map_intCast]
          -- Note `embC.symm (ψ (P.rE s))` is purely imaginary with nonzero imaginary part!
          have him_ne : (embC.symm (ψ (P.rE s))).im ≠ 0 := by
            let ψ' : P.E s →ₐ[ℚ] ℂ := (embC.symm.toRingHom.comp ψ.toRingHom).toRatAlgHom
            rcases apply_rE_eq_or_neg P s ψ' with h | h
            · have hpos : 0 < Real.sqrt ((ρOf ψ').embedding (P.δ : k)).re :=
                Real.sqrt_pos.2 (P.δ_totPos (ρOf ψ').embedding)
              dsimp only [ρOf] at hpos
              change (ψ' (P.rE s)).im ≠ 0
              rw [h]; simpa using hpos.ne'
            · have hpos : 0 < Real.sqrt ((ρOf ψ').embedding (P.δ : k)).re :=
                Real.sqrt_pos.2 (P.δ_totPos (ρOf ψ').embedding)
              dsimp only [ρOf] at hpos
              change (ψ' (P.rE s)).im ≠ 0
              rw [h]; simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
                Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add]; linarith
          dsimp only [b₀]
          rcases Int.units_eq_one_or (ε (ρOf ψ)) with hε | hε <;> rw [hε]
          · split_ifs with hpos
            · simp [hpos]
            · simp only [Units.val_one, Int.cast_one, one_mul, hpos, false_iff]
              decide
          · split_ifs with hpos
            · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
                Complex.neg_im, neg_pos]
              constructor
              · intro hneg; linarith
              · intro h1; exact absurd h1 (by decide)
            · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
                Complex.neg_im, neg_pos, iff_true]
              exact lt_of_le_of_ne (not_lt.1 hpos) him_ne
        have hfilt_eq :
            (Finset.univ.filter fun ε : InfinitePlace k → ℤˣ ↦
              ψ₁ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom) ∧
              ψ₂ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom)) =
            Finset.univ.filter fun ε : InfinitePlace k → ℤˣ ↦
              ε (ρOf ψ₁) = b₀ ψ₁ ∧ ε (ρOf ψ₂) = b₀ ψ₂ := by
          ext ε; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_iff]
        rw [hfilt_eq]
        by_cases hF : ψ₂.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) =
            ψ₁.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s))
        · rw [ite_eq_left hF]
          have hρ_eq : ρOf ψ₂ = ρOf ψ₁ := by
            apply congrArg InfinitePlace.mk
            ext a
            have := AlgHom.congr_fun hF (algebraMap k P.F a)
            simpa [IsScalarTower.algebraMap_apply k P.F (P.E s)] using this
          have hrE_eq : ψ₂ (P.rE s) = ψ₁ (P.rE s) := AlgHom.congr_fun hF P.rF
          have hb_eq : b₀ ψ₂ = b₀ ψ₁ := by dsimp only [b₀]; rw [hrE_eq]
          rw [hρ_eq, hb_eq]
          simp only [and_self]
          have h1 := two_mul_card_sign_eq_one (ρOf ψ₁) (b₀ ψ₁)
          omega
        · rw [ite_eq_right hF]
          by_cases hk : ψ₂.comp (IsScalarTower.toAlgHom ℚ k (P.E s)) =
              ψ₁.comp (IsScalarTower.toAlgHom ℚ k (P.E s))
          · rw [ite_eq_left hk]
            have hρ_eq : ρOf ψ₂ = ρOf ψ₁ := by
              apply congrArg InfinitePlace.mk
              ext a; exact AlgHom.congr_fun hk a
            have hrE_ne : ψ₂ (P.rE s) ≠ ψ₁ (P.rE s) := by
              intro hrE_eq
              apply hF
              ext x
              have hx : x ∈ Algebra.adjoin k ({P.rF} : Set P.F) := P.adjoin_rF_eq_top ▸ Algebra.mem_top
              refine Algebra.adjoin_induction
                (p := fun x _ ↦ ψ₂ (algebraMap P.F (P.E s) x) = ψ₁ (algebraMap P.F (P.E s) x))
                ?_ ?_ ?_ ?_ hx
              · rintro _ rfl; exact hrE_eq
              · intro a
                have := AlgHom.congr_fun hk a
                simpa [IsScalarTower.algebraMap_apply k P.F (P.E s)] using this
              · intro x₁ x₂ _ _ h₁ h₂; simp only [map_add, h₁, h₂]
              · intro x₁ x₂ _ _ h₁ h₂; simp only [map_mul, h₁, h₂]
            have hrE_neg : ψ₂ (P.rE s) = -(ψ₁ (P.rE s)) := by
              rcases apply_rE_eq_or_neg P s ψ₁ with h1 | h1 <;>
                rcases apply_rE_eq_or_neg P s ψ₂ with h2 | h2
              · change ψ₂ (P.rE s) = Complex.I * Real.sqrt ((ρOf ψ₂).embedding (P.δ : k)).re at h2
                rw [hρ_eq] at h2; exact absurd (h2.trans h1.symm) hrE_ne
              · change ψ₂ (P.rE s) = -(Complex.I * Real.sqrt ((ρOf ψ₂).embedding (P.δ : k)).re) at h2
                rw [hρ_eq] at h2; rw [h2, h1]
              · change ψ₂ (P.rE s) = Complex.I * Real.sqrt ((ρOf ψ₂).embedding (P.δ : k)).re at h2
                rw [hρ_eq] at h2; rw [h2, h1, neg_neg]
              · change ψ₂ (P.rE s) = -(Complex.I * Real.sqrt ((ρOf ψ₂).embedding (P.δ : k)).re) at h2
                rw [hρ_eq] at h2; exact absurd (h2.trans h1.symm) hrE_ne
            have hb_neg : b₀ ψ₂ = -(b₀ ψ₁) := by
              have him_ne : (embC.symm (ψ₁ (P.rE s))).im ≠ 0 := by
                let ψ' : P.E s →ₐ[ℚ] ℂ := (embC.symm.toRingHom.comp ψ₁.toRingHom).toRatAlgHom
                rcases apply_rE_eq_or_neg P s ψ' with h | h
                · have hpos : 0 < Real.sqrt ((ρOf ψ').embedding (P.δ : k)).re :=
                    Real.sqrt_pos.2 (P.δ_totPos (ρOf ψ').embedding)
                  dsimp only [ρOf] at hpos
                  change (ψ' (P.rE s)).im ≠ 0; rw [h]; simpa using hpos.ne'
                · have hpos : 0 < Real.sqrt ((ρOf ψ').embedding (P.δ : k)).re :=
                    Real.sqrt_pos.2 (P.δ_totPos (ρOf ψ').embedding)
                  dsimp only [ρOf] at hpos
                  change (ψ' (P.rE s)).im ≠ 0
                  rw [h]; simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
                    Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add]; linarith
              dsimp only [b₀]
              rw [hrE_neg, map_neg, Complex.neg_im]
              by_cases hpos : 0 < (embC.symm (ψ₁ (P.rE s))).im
              · have hnot : ¬0 < -(embC.symm (ψ₁ (P.rE s))).im := by linarith
                rw [ite_eq_left hpos, ite_eq_right hnot]
              · have hneg : 0 < -(embC.symm (ψ₁ (P.rE s))).im :=
                  neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) him_ne)
                rw [ite_eq_right hpos, ite_eq_left hneg, neg_neg]
            have hempty : (Finset.univ.filter fun ε : InfinitePlace k → ℤˣ ↦
                ε (ρOf ψ₁) = b₀ ψ₁ ∧ ε (ρOf ψ₂) = b₀ ψ₂) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro ε _ ⟨h1, h2⟩
              rw [hρ_eq, hb_neg, h1] at h2
              rcases Int.units_eq_one_or (b₀ ψ₁) with hc | hc <;> simp [hc] at h2
            rw [hempty, Finset.card_empty, mul_zero]
          · rw [ite_eq_right hk]
            have hρ_ne : ρOf ψ₁ ≠ ρOf ψ₂ := by
              intro hρ_eq
              apply hk
              have h1 := InfinitePlace.embedding_mk_eq_of_isReal
                (IsTotallyReal.complexEmbedding_isReal (ψ₁.toRingHom.comp (algebraMap k (P.E s))))
              have h2 := InfinitePlace.embedding_mk_eq_of_isReal
                (IsTotallyReal.complexEmbedding_isReal (ψ₂.toRingHom.comp (algebraMap k (P.E s))))
              ext a
              have heq := congrArg (fun ρ : InfinitePlace k ↦ ρ.embedding a) hρ_eq
              change (ρOf ψ₁).embedding a = (ρOf ψ₂).embedding a at heq
              rw [h1, h2] at heq
              exact heq.symm
            exact four_mul_card_sign_eq_two hρ_ne (b₀ ψ₁) (b₀ ψ₂)
      -- Plug `hcount` into `h_avg_prod` and split into the 3 fiber products `P_F`, `P_k`, `P_ℚ`!
      set P_F : ℝ := ∏ q ∈ New.finPlacesAbove (P.E s) p,
        ∏ ψ₁ ∈ algEmbFiber (P.E s) p q,
          ∏ ψ₂ ∈ (algEmbFiber (P.E s) p q).filter (fun ψ ↦ ψ ≠ ψ₁ ∧
            ψ.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) = ψ₁.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s))),
            ‖(New.ιₚ (ψ₁ (α q : P.E s) - ψ₂ (α q : P.E s)) : ℂ_[p])‖
      set P_k : ℝ := ∏ q ∈ New.finPlacesAbove (P.E s) p,
        ∏ ψ₁ ∈ algEmbFiber (P.E s) p q,
          ∏ ψ₂ ∈ (algEmbFiber (P.E s) p q).filter (fun ψ ↦ ψ ≠ ψ₁ ∧
            ψ.comp (IsScalarTower.toAlgHom ℚ k (P.E s)) = ψ₁.comp (IsScalarTower.toAlgHom ℚ k (P.E s))),
            ‖(New.ιₚ (ψ₁ (α q : P.E s) - ψ₂ (α q : P.E s)) : ℂ_[p])‖
      set P_Q : ℝ := ∏ q ∈ New.finPlacesAbove (P.E s) p,
        ∏ ψ₁ ∈ algEmbFiber (P.E s) p q,
          ∏ ψ₂ ∈ (algEmbFiber (P.E s) p q).erase ψ₁,
            ‖(New.ιₚ (ψ₁ (α q : P.E s) - ψ₂ (α q : P.E s)) : ℂ_[p])‖
      have hPF_eq : P_F = ‖((Ideal.absNorm (differentIdeal (𝓞 P.F) (𝓞 (P.E s))) : ℕ) : ℂ_[p])‖ :=
        (norm_absNorm_differentIdeal_eq_prod_fibers (K := P.F) (E := P.E s) α hα_span).symm
      have hPk_eq : P_k = ‖((Ideal.absNorm (differentIdeal (𝓞 k) (𝓞 (P.E s))) : ℕ) : ℂ_[p])‖ :=
        (norm_absNorm_differentIdeal_eq_prod_fibers (K := k) (E := P.E s) α hα_span).symm
      have hPQ_eq : P_Q = ‖((NumberField.discr (P.E s)).natAbs : ℂ_[p])‖ := by
        have h1 := norm_absNorm_differentIdeal_eq_prod_fibers (K := ℚ) (E := P.E s) α hα_span
        have h2 : (Ideal.absNorm (differentIdeal (𝓞 ℚ) (𝓞 (P.E s)))) = (NumberField.discr (P.E s)).natAbs := by
          have htw := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
            ℚ (𝓞 ℚ) (P.E s) (𝓞 (P.E s))
          rw [NumberField.discr_rat] at htw
          simpa using htw.symm
        rw [h2] at h1
        rw [h1]
        refine Finset.prod_congr rfl fun q _ ↦ Finset.prod_congr rfl fun ψ₁ _ ↦ ?_
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext ψ₂
        simp only [Finset.mem_erase, Finset.mem_filter]
        constructor
        · rintro ⟨hne, hmem⟩
          exact ⟨hmem, hne, AlgHom.ext fun r ↦ by simp⟩
        · rintro ⟨hmem, hne, -⟩
          exact ⟨hne, hmem⟩
      -- Evaluate the inner product in `h_avg_prod` (independent of `emb`): equals `(P_F^2 * (P_Q / P_k)) ^ N_sign`!
      have hPk_pos : 0 < P_k := by
        rw [hPk_eq]
        have htw := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
          k (𝓞 k) (P.E s) (𝓞 (P.E s))
        have hne : Ideal.absNorm (differentIdeal (𝓞 k) (𝓞 (P.E s))) ≠ 0 := fun h0 ↦ by
          rw [h0, zero_mul] at htw; exact hdE_pos.ne' htw
        exact norm_pos_iff.2 (Nat.cast_ne_zero.2 hne)
      have h_inner_eq (emb : L →ₐ[ℚ] ℂ) :
          (∏ q ∈ New.finPlacesAbove (P.E s) p,
            ∏ ψ₁ ∈ algEmbFiber (P.E s) p q,
              ∏ ψ₂ ∈ (algEmbFiber (P.E s) p q).erase ψ₁,
                ‖(New.ιₚ (ψ₁ (α q : P.E s) - ψ₂ (α q : P.E s)) : ℂ_[p])‖ ^
                  (4 * (Finset.univ.filter fun ε : InfinitePlace k → ℤˣ ↦
                    ψ₁ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom) ∧
                    ψ₂ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom)).card)) *
            P_k ^ N_sign =
          (P_F ^ 2 * P_Q) ^ N_sign := by
        -- For each `(q, ψ₁)`, split `erase ψ₁` into `{ψ|_F = ψ₁|_F}`, `{ψ|_k = ψ₁|_k, ψ|_F ≠ ψ₁|_F}`, and `{ψ|_k ≠ ψ₁|_k}`!
        have h_term :
            (∏ q ∈ New.finPlacesAbove (P.E s) p,
              ∏ ψ₁ ∈ algEmbFiber (P.E s) p q,
                ∏ ψ₂ ∈ (algEmbFiber (P.E s) p q).erase ψ₁,
                  ‖(New.ιₚ (ψ₁ (α q : P.E s) - ψ₂ (α q : P.E s)) : ℂ_[p])‖ ^
                    (4 * (Finset.univ.filter fun ε : InfinitePlace k → ℤˣ ↦
                      ψ₁ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom) ∧
                      ψ₂ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom)).card)) *
              P_k ^ N_sign =
            (∏ q ∈ New.finPlacesAbove (P.E s) p,
              ∏ ψ₁ ∈ algEmbFiber (P.E s) p q,
                (∏ ψ₂ ∈ (algEmbFiber (P.E s) p q).filter (fun ψ ↦ ψ ≠ ψ₁ ∧
                    ψ.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) = ψ₁.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s))),
                  ‖(New.ιₚ (ψ₁ (α q : P.E s) - ψ₂ (α q : P.E s)) : ℂ_[p])‖ ^ (2 * N_sign)) *
                (∏ ψ₂ ∈ (algEmbFiber (P.E s) p q).erase ψ₁,
                  ‖(New.ιₚ (ψ₁ (α q : P.E s) - ψ₂ (α q : P.E s)) : ℂ_[p])‖ ^ N_sign)) := by
          dsimp only [P_k]
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun q _ ↦ ?_
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun ψ₁ _ ↦ ?_
          rw [← Finset.prod_pow]
          let S_all := (algEmbFiber (P.E s) p q).erase ψ₁
          let S_F := S_all.filter fun ψ ↦
            ψ.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) = ψ₁.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s))
          let S_k := S_all.filter fun ψ ↦
            ψ.comp (IsScalarTower.toAlgHom ℚ k (P.E s)) = ψ₁.comp (IsScalarTower.toAlgHom ℚ k (P.E s))
          have hSF_eq : S_F = (algEmbFiber (P.E s) p q).filter (fun ψ ↦ ψ ≠ ψ₁ ∧
              ψ.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) = ψ₁.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s))) := by
            ext ψ; simp only [S_F, S_all, Finset.mem_filter, Finset.mem_erase]; tauto
          have hSk_eq : S_k = (algEmbFiber (P.E s) p q).filter (fun ψ ↦ ψ ≠ ψ₁ ∧
              ψ.comp (IsScalarTower.toAlgHom ℚ k (P.E s)) = ψ₁.comp (IsScalarTower.toAlgHom ℚ k (P.E s))) := by
            ext ψ; simp only [S_k, S_all, Finset.mem_filter, Finset.mem_erase]; tauto
          rw [← hSF_eq, ← hSk_eq]
          have hSF_sub_Sk : S_F ⊆ S_k := by
            intro ψ hψ
            refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hψ).1, AlgHom.ext fun a ↦ ?_⟩
            have := AlgHom.congr_fun (Finset.mem_filter.1 hψ).2 (algebraMap k P.F a)
            simpa [IsScalarTower.algebraMap_apply k P.F (P.E s)] using this
          let f (ψ₂ : P.E s →ₐ[ℚ] ℂ) : ℝ := ‖(New.ιₚ (ψ₁ (α q : P.E s) - ψ₂ (α q : P.E s)) : ℂ_[p])‖
          let cnt (ψ₂ : P.E s →ₐ[ℚ] ℂ) : ℕ :=
            4 * (Finset.univ.filter fun ε : InfinitePlace k → ℤˣ ↦
              ψ₁ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom) ∧
              ψ₂ ∈ Ψ (((gC ε).toRingHom.comp emb.toRingHom).toRatAlgHom)).card
          have h_lhs :
              (∏ ψ₂ ∈ S_all, f ψ₂ ^ cnt ψ₂) =
              (∏ ψ₂ ∈ S_F, f ψ₂ ^ (2 * N_sign)) * (∏ ψ₂ ∈ S_all \ S_k, f ψ₂ ^ N_sign) := by
            have hdisj1 : Disjoint S_F (S_k \ S_F) := Finset.disjoint_sdiff
            have hdisj2 : Disjoint S_k (S_all \ S_k) := Finset.disjoint_sdiff
            have hunion1 : S_k = S_F ∪ (S_k \ S_F) := (Finset.union_sdiff_of_subset hSF_sub_Sk).symm
            have hunion2 : S_all = S_k ∪ (S_all \ S_k) := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
            have hsplit_k : ∏ ψ₂ ∈ S_k, f ψ₂ ^ cnt ψ₂ =
                (∏ ψ₂ ∈ S_F, f ψ₂ ^ cnt ψ₂) * ∏ ψ₂ ∈ S_k \ S_F, f ψ₂ ^ cnt ψ₂ := by
              conv_lhs => rw [hunion1]
              exact Finset.prod_union hdisj1
            have hsplit_all : ∏ ψ₂ ∈ S_all, f ψ₂ ^ cnt ψ₂ =
                (∏ ψ₂ ∈ S_k, f ψ₂ ^ cnt ψ₂) * ∏ ψ₂ ∈ S_all \ S_k, f ψ₂ ^ cnt ψ₂ := by
              conv_lhs => rw [hunion2]
              exact Finset.prod_union hdisj2
            rw [hsplit_all, hsplit_k]
            have h1 : ∏ ψ₂ ∈ S_F, f ψ₂ ^ cnt ψ₂ = ∏ ψ₂ ∈ S_F, f ψ₂ ^ (2 * N_sign) :=
              Finset.prod_congr rfl fun ψ₂ hψ₂ ↦ by
                dsimp only [cnt]
                rw [hcount emb ψ₁ ψ₂, ite_eq_left (Finset.mem_filter.1 hψ₂).2]
            have h2 : ∏ ψ₂ ∈ S_k \ S_F, f ψ₂ ^ cnt ψ₂ = 1 :=
              Finset.prod_eq_one fun ψ₂ hψ₂ ↦ by
                have hmemk := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hψ₂).1).2
                have hnotF : ¬ψ₂.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) =
                    ψ₁.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) := fun hF ↦
                  (Finset.mem_sdiff.1 hψ₂).2 (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_sdiff.1 hψ₂).1).1, hF⟩)
                dsimp only [cnt]
                rw [hcount emb ψ₁ ψ₂, ite_eq_right hnotF, ite_eq_left hmemk, pow_zero]
            have h3 : ∏ ψ₂ ∈ S_all \ S_k, f ψ₂ ^ cnt ψ₂ = ∏ ψ₂ ∈ S_all \ S_k, f ψ₂ ^ N_sign :=
              Finset.prod_congr rfl fun ψ₂ hψ₂ ↦ by
                have hnotk : ¬ψ₂.comp (IsScalarTower.toAlgHom ℚ k (P.E s)) =
                    ψ₁.comp (IsScalarTower.toAlgHom ℚ k (P.E s)) := fun hk ↦
                  (Finset.mem_sdiff.1 hψ₂).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hψ₂).1, hk⟩)
                have hnotF : ¬ψ₂.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) =
                    ψ₁.comp (IsScalarTower.toAlgHom ℚ P.F (P.E s)) := fun hF ↦ hnotk (AlgHom.ext fun a ↦ by
                  have := AlgHom.congr_fun hF (algebraMap k P.F a)
                  simpa [IsScalarTower.algebraMap_apply k P.F (P.E s)] using this)
                dsimp only [cnt]
                rw [hcount emb ψ₁ ψ₂, ite_eq_right hnotF, ite_eq_right hnotk]
            rw [h1, h2, h3, mul_one]
          change (∏ ψ₂ ∈ S_all, f ψ₂ ^ cnt ψ₂) * (∏ ψ₂ ∈ S_k, f ψ₂ ^ N_sign) =
            (∏ ψ₂ ∈ S_F, f ψ₂ ^ (2 * N_sign)) * (∏ ψ₂ ∈ S_all, f ψ₂ ^ N_sign)
          rw [h_lhs, mul_assoc]
          congr 1
          have hunion2 : S_all = S_k ∪ (S_all \ S_k) := (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
          rw [mul_comm, ← Finset.prod_union Finset.disjoint_sdiff, ← hunion2]
        rw [h_term]
        simp_rw [Finset.prod_mul_distrib, pow_mul, Finset.prod_pow]
        rw [mul_pow]
      -- Combine across all `emb : L →ₐ[ℚ] ℂ` (count `[L : ℚ]`), cancel `N_sign`, and apply the tower laws!
      have h_total_pow :
          (‖(C : ℂ_[p])‖ ^ 8 * P_k ^ Module.finrank ℚ L) ^ N_sign =
            ((P_F ^ 2 * P_Q) ^ Module.finrank ℚ L) ^ N_sign := by
        rw [mul_pow,
          show (P_k ^ Module.finrank ℚ L) ^ N_sign = (P_k ^ N_sign) ^ Module.finrank ℚ L by
            rw [← pow_mul, ← pow_mul, mul_comm],
          h_avg_prod,
          show Module.finrank ℚ L = (Finset.univ : Finset (L →ₐ[ℚ] ℂ)).card from by
            rw [Finset.card_univ, AlgHom.card ℚ L ℂ],
          ← Finset.prod_const, ← Finset.prod_mul_distrib,
          Finset.prod_congr rfl fun emb _ ↦ h_inner_eq emb, Finset.prod_const,
          ← pow_mul, mul_comm N_sign, pow_mul]
      have hlhs_nn : 0 ≤ ‖(C : ℂ_[p])‖ ^ 8 * P_k ^ Module.finrank ℚ L := by positivity
      have hrhs_nn : 0 ≤ (P_F ^ 2 * P_Q) ^ Module.finrank ℚ L := by positivity
      have h_no_N := (pow_left_inj₀ hlhs_nn hrhs_nn hN_sign_pos.ne').1 h_total_pow
      -- Express `P_F`, `P_k`, `P_Q` in terms of `‖|discr E|‖`, `‖|discr k|‖`, `‖P.d‖` using the two tower laws!
      have htw_F := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
        P.F (𝓞 P.F) (P.E s) (𝓞 (P.E s))
      have htw_k := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow
        k (𝓞 k) (P.E s) (𝓞 (P.E s))
      have hEF_k : Module.finrank k (P.E s) = 2 * Module.finrank P.F (P.E s) := by
        rw [← Module.finrank_mul_finrank k P.F (P.E s), P.finrank_k_F]
      have hPF_mul : P_F * (‖((NumberField.discr k).natAbs : ℂ_[p])‖ ^ 2 * ‖(P.d : ℂ_[p])‖) ^ Module.finrank P.F (P.E s) =
          P_Q := by
        rw [hPF_eq, hPQ_eq, htw_F, P.natAbs_discr_F_eq]
        simp [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
      have hPk_mul : P_k * ‖((NumberField.discr k).natAbs : ℂ_[p])‖ ^ (2 * Module.finrank P.F (P.E s)) =
          P_Q := by
        rw [hPk_eq, hPQ_eq, htw_k, hEF_k]
        simp [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
      set dK : ℝ := ‖((NumberField.discr k).natAbs : ℂ_[p])‖
      set dP : ℝ := ‖(P.d : ℂ_[p])‖
      set m : ℕ := Module.finrank P.F (P.E s)
      set rL : ℕ := Module.finrank ℚ L
      have hdK_pos : 0 < dK := norm_pos_iff.2 (Nat.cast_ne_zero.2 hdk_pos.ne')
      have hdP_pos : 0 < dP := norm_pos_iff.2 (Nat.cast_ne_zero.2 hd_pos.ne')
      have hPQ_pos : 0 < P_Q := by rw [hPQ_eq]; exact norm_pos_iff.2 (Nat.cast_ne_zero.2 hdE_pos.ne')
      -- Clear denominators: multiply `h_no_N` by `(dK ^ (2 * m) * (dK ^ 2 * dP) ^ (2 * m)) ^ rL`!
      have h_sq_eq :
          (‖(C : ℂ_[p])‖ ^ 4 * (dK * dP) ^ (m * rL)) ^ 2 = (P_Q ^ rL) ^ 2 := by
        have hstep1 :
            (‖(C : ℂ_[p])‖ ^ 8 * P_k ^ rL) * (dK ^ (2 * m) * (dK ^ 2 * dP) ^ (2 * m)) ^ rL =
              ((P_F ^ 2 * P_Q) ^ rL) * (dK ^ (2 * m) * (dK ^ 2 * dP) ^ (2 * m)) ^ rL :=
          congrArg (· * _) h_no_N
        have h_lhs_simp :
            (‖(C : ℂ_[p])‖ ^ 8 * P_k ^ rL) * (dK ^ (2 * m) * (dK ^ 2 * dP) ^ (2 * m)) ^ rL =
              (‖(C : ℂ_[p])‖ ^ 4 * (dK * dP) ^ (m * rL)) ^ 2 * (P_Q * dK ^ (2 * m)) ^ rL := by
          have h1 : P_k ^ rL * (dK ^ (2 * m)) ^ rL = P_Q ^ rL := by
            rw [← mul_pow, hPk_mul]
          calc (‖(C : ℂ_[p])‖ ^ 8 * P_k ^ rL) * (dK ^ (2 * m) * (dK ^ 2 * dP) ^ (2 * m)) ^ rL
              = ‖(C : ℂ_[p])‖ ^ 8 * (P_k ^ rL * (dK ^ (2 * m)) ^ rL) * ((dK ^ 2 * dP) ^ (2 * m)) ^ rL := by
                  rw [mul_pow]; ring
            _ = ‖(C : ℂ_[p])‖ ^ 8 * P_Q ^ rL * ((dK ^ 2 * dP) ^ (2 * m)) ^ rL := by rw [h1]
            _ = (‖(C : ℂ_[p])‖ ^ 4 * (dK * dP) ^ (m * rL)) ^ 2 * (P_Q * dK ^ (2 * m)) ^ rL := by
                  simp only [mul_pow, ← pow_mul]
                  have he1 : dK ^ (2 * (2 * m) * rL) = dK ^ (m * rL * 2) * dK ^ (2 * m * rL) := by
                    rw [← pow_add]; congr 1; ring
                  have he2 : dP ^ (2 * m * rL) = dP ^ (m * rL * 2) := by congr 1; ring
                  rw [he1, he2]; ring
        have h_rhs_simp :
            ((P_F ^ 2 * P_Q) ^ rL) * (dK ^ (2 * m) * (dK ^ 2 * dP) ^ (2 * m)) ^ rL =
              (P_Q ^ rL) ^ 2 * (P_Q * dK ^ (2 * m)) ^ rL := by
          have h2 : P_F ^ 2 * (dK ^ 2 * dP) ^ (2 * m) = P_Q ^ 2 := by
            have : (dK ^ 2 * dP) ^ (2 * m) = ((dK ^ 2 * dP) ^ m) ^ 2 := by
              rw [← pow_mul, mul_comm 2 m]
            rw [this, ← mul_pow, hPF_mul]
          calc ((P_F ^ 2 * P_Q) ^ rL) * (dK ^ (2 * m) * (dK ^ 2 * dP) ^ (2 * m)) ^ rL
              = (P_F ^ 2 * (dK ^ 2 * dP) ^ (2 * m)) ^ rL * (P_Q * dK ^ (2 * m)) ^ rL := by
                  simp only [mul_pow, ← pow_mul]; ring
            _ = (P_Q ^ 2) ^ rL * (P_Q * dK ^ (2 * m)) ^ rL := by rw [h2]
            _ = (P_Q ^ rL) ^ 2 * (P_Q * dK ^ (2 * m)) ^ rL := by rw [← pow_mul, mul_comm 2 rL, pow_mul]
        rw [h_lhs_simp, h_rhs_simp] at hstep1
        have hpos_cancel : 0 < (P_Q * dK ^ (2 * m)) ^ rL := by positivity
        exact mul_right_cancel₀ hpos_cancel.ne' hstep1
      have h_final := (pow_left_inj₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).1 h_sq_eq
      simpa only [dK, dP, m, rL, hPQ_eq] using h_final
    -- Construct a `New.PadicPlace p` unconditionally and deduce `.factorization p` equality!
    obtain ⟨ι, _⟩ : ∃ ι : ℂ ≃+* PadicAlgCl p,
        ∀ x : ℚ, ι (algebraMap ℚ ℂ x) = algebraMap ℚ (PadicAlgCl p) x :=
      New.exists_ringEquiv_extend New.mk_complex_eq_mk_padicAlgCl (algebraMap ℚ ℂ)
        (algebraMap ℚ (PadicAlgCl p)) (RingHom.injective _) (RingHom.injective _)
    let : New.PadicPlace p := ⟨New.complexToCp (p := p) ι⟩
    have hCp := hnorm_p_eq
    have hnorm_fac (n : ℕ) (hn : 0 < n) : ‖(n : ℂ_[p])‖ = ((p : ℝ)⁻¹) ^ n.factorization p := by
      have hfac : n = p ^ n.factorization p * (n / p ^ n.factorization p) :=
        (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
      have hcop : p.Coprime (n / p ^ n.factorization p) := by
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        have hpow : p ^ (n.factorization p + 1) ∣ n := by
          rw [pow_succ]; calc p ^ n.factorization p * p ∣ p ^ n.factorization p * (n / p ^ n.factorization p) :=
                mul_dvd_mul_left _ hdvd
            _ = n := hfac.symm
        have hle := (hp.pow_dvd_iff_le_factorization hn.ne').1 hpow
        omega
      conv_lhs => rw [hfac]
      rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hcop.norm_natCast_eq_one ℂ_[p], mul_one,
        New.norm_p_eq_inv]
    have h_lhs_norm :
        ‖((C ^ 4 * (((NumberField.discr k).natAbs * P.d) ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ L : ℕ) : ℂ_[p])‖ =
          ‖(((NumberField.discr (P.E s)).natAbs ^ Module.finrank ℚ L : ℕ) : ℂ_[p])‖ := by
      simpa only [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, ← pow_mul] using hCp
    rw [hnorm_fac _ hlhs_pos, hnorm_fac _ hrhs_pos] at h_lhs_norm
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by positivity)
    have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [pow_lt_pow_right_of_lt_one₀ hinv_pos hinv_lt hlt]
    · linarith [pow_lt_pow_right_of_lt_one₀ hinv_pos hinv_lt hgt]
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **EXACT CYCLIC CM LIE-LATTICE INDEX FORMULA (`h_idx = stageDiscrCorrection P s`, UNCONDITIONAL):**
for EVERY totally real number field `k`, EVERY `P : Parameters k`, EVERY stage `s : ℕ`, and EVERY
number field `L : IntermediateField ℚ ℂ` carrying lifts `Φ_L : P.Φ s → (P.E s →+* L)` of `New.Φ`:
`2 * Real.log ([cyclicLieLattice Φ_L : eigenlineSubmodule (cyclicLieLattice Φ_L)] : ℝ) / [L : ℚ] = ERH.MarkedCotangent.stageDiscrCorrection P s`! -/
theorem relIndex_eigenlineSubmodule_cyclicLieLattice_formula
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (Φ_L : P.Φ s → (P.E s →+* L))
    (hΦ : ∀ (τ : P.Φ s) (x : P.E s), (Φ_L τ x : ℂ) = New.Φ τ x) :
    2 * Real.log ((eigenlineSubmodule (cyclicLieLattice Φ_L)).toAddSubgroup.relIndex
        (cyclicLieLattice Φ_L).toAddSubgroup : ℝ) / Module.finrank ℚ L =
      ERH.MarkedCotangent.stageDiscrCorrection P s := by
  have hΦ_inj : Function.Injective Φ_L := by
    intro τ₁ τ₂ heq
    have hphi : New.Φ τ₁ = New.Φ τ₂ := RingHom.ext fun x ↦ by
      rw [← hΦ τ₁ x, ← hΦ τ₂ x, heq]
    have hmk : InfinitePlace.mk (New.Φ τ₁) = InfinitePlace.mk (New.Φ τ₂) := congrArg _ hphi
    simpa only [New.mk_Φ] using hmk
  rw [relIndex_eigenlineSubmodule_cyclicLieLattice_eq hΦ_inj]
  obtain ⟨D, hD_pos, hD_le⟩ := exists_pos_nat_smul_top_le_eigenlineIntSubmodule hΦ_inj
  have : Finite ((P.Φ s → 𝓞 L) ⧸ cyclicIntLattice Φ_L) :=
    finite_quotient_of_pos_nat_smul_le (cyclicIntLattice Φ_L) hD_pos
      (fun v ↦ eigenlineIntSubmodule_le Φ_L (hD_le v))
  set C : ℕ := Nat.card ((P.Φ s → 𝓞 L) ⧸ cyclicIntLattice Φ_L)
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.2 Nat.card_pos
  have hdk_pos : (0 : ℝ) < (NumberField.discr k).natAbs :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero k))
  have hd_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
  have hdE_pos : (0 : ℝ) < (NumberField.discr (P.E s)).natAbs :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero _))
  have hL_pos : (0 : ℝ) < Module.finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  have hnat := card_cyclicIntLattice_pow_four_mul_eq P s Φ_L hΦ
  have hR : (C : ℝ) ^ 4 * ((((NumberField.discr k).natAbs : ℝ) * (P.d : ℝ)) ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ L =
      ((NumberField.discr (P.E s)).natAbs : ℝ) ^ Module.finrank ℚ L := by
    exact_mod_cast hnat
  have hlog := congrArg Real.log hR
  rw [Real.log_mul (pow_pos hC_pos 4).ne' (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  dsimp only [ERH.MarkedCotangent.stageDiscrCorrection]
  have hL_ne : (Module.finrank ℚ L : ℝ) ≠ 0 := hL_pos.ne'
  rw [div_eq_iff hL_ne]
  linear_combination (1 / 2 : ℝ) * hlog

/-- **Eigenline Ideal Norm Symmetry (`C/END-21`):**
for EVERY totally real `k`, `P : Parameters k`, stage `s : ℕ`, number field `L ⊆ ℂ` lifting `New.Φ`,
and ANY two stage places `τ₁, τ₂ : P.Φ s`, the eigenline ideals `eigenlineIdeal Φ_L τ₁` and
`eigenlineIdeal Φ_L τ₂` have the **EXACT SAME ABSOLUTE NORM**! -/
theorem absNorm_eigenlineIdeal_eq
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (Φ_L : P.Φ s → (P.E s →+* L))
    (hΦ : ∀ (τ : P.Φ s) (x : P.E s), (Φ_L τ x : ℂ) = New.Φ τ x)
    (τ₁ τ₂ : P.Φ s) :
    Ideal.absNorm (eigenlineIdeal Φ_L τ₁) = Ideal.absNorm (eigenlineIdeal Φ_L τ₂) := by
  have hΦ_inj : Function.Injective Φ_L := by
    intro a b heq
    have hphi : New.Φ a = New.Φ b := RingHom.ext fun x ↦ by rw [← hΦ a x, ← hΦ b x, heq]
    simpa only [New.mk_Φ] using congrArg InfinitePlace.mk hphi
  -- Extend `L` to `L' := New.galoisClosureC L`, where `σ` restricts to an automorphism `σ' : L' ≃+* L'`.
  let L' : IntermediateField ℚ ℂ := New.galoisClosureC L
  let inc : L →+* L' := (New.toGaloisClosureC L L.val).toRingHom
  let : Algebra L L' := inc.toAlgebra
  have : IsScalarTower ℚ L L' := IsScalarTower.of_algebraMap_eq fun r ↦ by
    symm; exact (New.toGaloisClosureC L L.val).commutes r
  let Φ_L' : P.Φ s → (P.E s →+* L') := fun τ ↦ inc.comp (Φ_L τ)
  have hΦ'_val (τ : P.Φ s) (x : P.E s) : (Φ_L' τ x : ℂ) = New.Φ τ x := hΦ τ x
  have hΦ'_inj : Function.Injective Φ_L' := fun a b h ↦
    hΦ_inj (RingHom.ext fun x ↦ inc.injective (RingHom.congr_fun h x))
  -- Step 1: By `exists_reflexFixing_placeEquiv_eq`, pick `σ : ℂ ≃+* ℂ` fixing `P.Φ s` with `e τ₁ = τ₂`.
  obtain ⟨σ, hσ_type, hperm, -⟩ := ERH.MarkedCotangent.exists_reflexFixing_placeEquiv_eq P s τ₁ τ₂
  let e : Equiv.Perm (P.Φ s) := New.placeEquivOfRingEquiv (P.E s) σ
  have he_phi (τ : P.Φ s) (x : P.E s) : σ (New.Φ τ x) = New.Φ (e τ) x := by
    have h1 := New.CMType.conjBy_Phi (E := P.E s) σ τ x
    have h2 : (New.CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.Φ =
        (inferInstance : New.CMType (P.E s)).toPlaceEmbedding.Φ :=
      congrArg (fun pe : New.PlaceEmbedding (P.E s) ↦ pe.Φ) hσ_type
    rw [h2] at h1
    exact h1
  -- Restrict `σ` to a ring automorphism `σ' : L' ≃+* L'` using `Normal ℚ L'`.
  have haut_mem (α : ℂ ≃+* ℂ) (z : L') : α (z : ℂ) ∈ L' := by
    let P_z : Polynomial ℚ := minpoly ℚ z
    have hP_monic : P_z.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral z)
    have hsplits : (P_z.map (algebraMap ℚ L')).Splits := Normal.splits (F := ℚ) (K := L') inferInstance z
    have h_eval : ((P_z.map (algebraMap ℚ L')).map L'.val.toRingHom).eval (α (z : ℂ)) = 0 := by
      rw [Polynomial.map_map,
        show L'.val.toRingHom.comp (algebraMap ℚ L') = algebraMap ℚ ℂ from RingHom.ext fun q ↦ by simp,
        Polynomial.eval_map, ← Polynomial.aeval_def]
      have h0 : Polynomial.aeval (z : ℂ) P_z = 0 := by
        change Polynomial.aeval (L'.val z) P_z = 0
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
      have h1 := congrArg α.toRingHom h0
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
      rw [Polynomial.aeval_def]
      have hcomp : α.toRingHom.comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ := RingHom.ext fun q ↦ by simp
      rwa [hcomp] at h1
    obtain ⟨w, hw⟩ := New.exists_map_eq_of_splits L'.val.toRingHom (hP_monic.map _) hsplits h_eval
    exact hw ▸ w.2
  have hσ_mem (z : L') : σ (z : ℂ) ∈ L' := haut_mem σ z
  have hσ_symm_mem (z : L') : σ.symm (z : ℂ) ∈ L' := haut_mem σ.symm z
  let σ' : L' ≃+* L' :=
    { toFun := fun z ↦ ⟨σ (z : ℂ), hσ_mem z⟩
      invFun := fun z ↦ ⟨σ.symm (z : ℂ), hσ_symm_mem z⟩
      left_inv := fun z ↦ Subtype.ext (σ.symm_apply_apply (z : ℂ))
      right_inv := fun z ↦ Subtype.ext (σ.apply_symm_apply (z : ℂ))
      map_mul' := fun a b ↦ Subtype.ext (map_mul σ (a : ℂ) (b : ℂ))
      map_add' := fun a b ↦ Subtype.ext (map_add σ (a : ℂ) (b : ℂ)) }
  let σ'_int : 𝓞 L' ≃+* 𝓞 L' :=
    { toFun := ringOfIntegersHom σ'.toRingHom
      invFun := ringOfIntegersHom σ'.symm.toRingHom
      left_inv := fun a ↦ RingOfIntegers.ext (σ'.symm_apply_apply (a : L'))
      right_inv := fun a ↦ RingOfIntegers.ext (σ'.apply_symm_apply (a : L'))
      map_mul' := map_mul _
      map_add' := map_add _ }
  have hσ'_Φ (τ : P.Φ s) (x : 𝓞 (P.E s)) :
      σ'_int (ringOfIntegersHom (Φ_L' τ) x) = ringOfIntegersHom (Φ_L' (e τ)) x := by
    apply RingOfIntegers.ext
    apply L'.val.injective
    change σ (Φ_L' τ (x : P.E s) : ℂ) = (Φ_L' (e τ) (x : P.E s) : ℂ)
    rw [hΦ'_val τ, hΦ'_val (e τ), he_phi τ]
  -- Show `σ'_int` maps `eigenlineIdeal Φ_L' τ₁` onto `eigenlineIdeal Φ_L' τ₂`!
  have hmap_cyc : ∀ v ∈ cyclicIntLattice Φ_L',
      (fun τ : P.Φ s ↦ σ'_int (v (e.symm τ))) ∈ cyclicIntLattice Φ_L' := by
    intro v hv
    refine Submodule.span_induction
      (p := fun v _ ↦ (fun τ : P.Φ s ↦ σ'_int (v (e.symm τ))) ∈ cyclicIntLattice Φ_L') ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, rfl⟩
      have h_eq : (fun τ : P.Φ s ↦ σ'_int (ringOfIntegersHom (Φ_L' (e.symm τ)) x)) =
          fun τ : P.Φ s ↦ ringOfIntegersHom (Φ_L' τ) x := by
        ext τ; rw [hσ'_Φ (e.symm τ) x, e.apply_symm_apply]
      rw [h_eq]
      exact Submodule.subset_span ⟨x, rfl⟩
    · have h0 : (fun τ : P.Φ s ↦ σ'_int ((0 : P.Φ s → 𝓞 L') (e.symm τ))) = 0 := by ext τ; simp
      rw [h0]; exact (cyclicIntLattice Φ_L').zero_mem
    · intro a b _ _ ha hb
      have h_eq : (fun τ : P.Φ s ↦ σ'_int ((a + b) (e.symm τ))) =
          (fun τ ↦ σ'_int (a (e.symm τ))) + (fun τ ↦ σ'_int (b (e.symm τ))) := by ext τ; simp
      rw [h_eq]; exact (cyclicIntLattice Φ_L').add_mem ha hb
    · intro r a _ ha
      have h_eq : (fun τ : P.Φ s ↦ σ'_int ((r • a) (e.symm τ))) =
          σ'_int r • (fun τ ↦ σ'_int (a (e.symm τ))) := by ext τ; simp
      rw [h_eq]; exact (cyclicIntLattice Φ_L').smul_mem _ ha
  have hmap_cyc_inv : ∀ v ∈ cyclicIntLattice Φ_L',
      (fun τ : P.Φ s ↦ σ'_int.symm (v (e τ))) ∈ cyclicIntLattice Φ_L' := by
    intro v hv
    refine Submodule.span_induction
      (p := fun v _ ↦ (fun τ : P.Φ s ↦ σ'_int.symm (v (e τ))) ∈ cyclicIntLattice Φ_L') ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, rfl⟩
      have h_eq : (fun τ : P.Φ s ↦ σ'_int.symm (ringOfIntegersHom (Φ_L' (e τ)) x)) =
          fun τ : P.Φ s ↦ ringOfIntegersHom (Φ_L' τ) x := by
        ext τ; rw [← hσ'_Φ τ x, σ'_int.symm_apply_apply]
      rw [h_eq]
      exact Submodule.subset_span ⟨x, rfl⟩
    · have h0 : (fun τ : P.Φ s ↦ σ'_int.symm ((0 : P.Φ s → 𝓞 L') (e τ))) = 0 := by ext τ; simp
      rw [h0]; exact (cyclicIntLattice Φ_L').zero_mem
    · intro a b _ _ ha hb
      have h_eq : (fun τ : P.Φ s ↦ σ'_int.symm ((a + b) (e τ))) =
          (fun τ ↦ σ'_int.symm (a (e τ))) + (fun τ ↦ σ'_int.symm (b (e τ))) := by ext τ; simp
      rw [h_eq]; exact (cyclicIntLattice Φ_L').add_mem ha hb
    · intro r a _ ha
      have h_eq : (fun τ : P.Φ s ↦ σ'_int.symm ((r • a) (e τ))) =
          σ'_int.symm r • (fun τ ↦ σ'_int.symm (a (e τ))) := by ext τ; simp
      rw [h_eq]; exact (cyclicIntLattice Φ_L').smul_mem _ ha
  have h_absNorm_L' : Ideal.absNorm (eigenlineIdeal Φ_L' τ₁) = Ideal.absNorm (eigenlineIdeal Φ_L' τ₂) := by
    have hmem_iff (a : 𝓞 L') : a ∈ eigenlineIdeal Φ_L' τ₁ ↔ σ'_int a ∈ eigenlineIdeal Φ_L' τ₂ := by
      constructor
      · intro ha
        have h1 := hmap_cyc (Pi.single τ₁ a) ha
        have hpeq : (fun τ : P.Φ s ↦ σ'_int ((Pi.single τ₁ a : P.Φ s → 𝓞 L') (e.symm τ))) =
            Pi.single τ₂ (σ'_int a) := by
          ext τ
          by_cases h : τ = τ₂
          · have he2 : e.symm τ₂ = τ₁ := e.symm_apply_eq.2 hperm.symm
            rw [h, he2, Pi.single_eq_same, Pi.single_eq_same]
          · have hne : e.symm τ ≠ τ₁ := fun heq ↦ h ((e.symm_apply_eq.1 heq).trans hperm)
            rw [Pi.single_eq_of_ne hne, map_zero, Pi.single_eq_of_ne h]
        rwa [hpeq] at h1
      · intro ha
        have h1 := hmap_cyc_inv (Pi.single τ₂ (σ'_int a)) ha
        have hpeq : (fun τ : P.Φ s ↦ σ'_int.symm ((Pi.single τ₂ (σ'_int a) : P.Φ s → 𝓞 L') (e τ))) =
            Pi.single τ₁ a := by
          ext τ
          by_cases h : τ = τ₁
          · rw [h, hperm, Pi.single_eq_same, Pi.single_eq_same, σ'_int.symm_apply_apply]
          · have hne : e τ ≠ τ₂ := fun heq ↦ h (e.injective (heq.trans hperm.symm))
            rw [Pi.single_eq_of_ne hne, map_zero, Pi.single_eq_of_ne h]
        rwa [hpeq] at h1
    -- Construct the quotient additive equivalence `𝓞 L' ⧸ eigenlineIdeal Φ_L' τ₁ ≃+ 𝓞 L' ⧸ eigenlineIdeal Φ_L' τ₂`.
    let q : 𝓞 L' →+ (𝓞 L' ⧸ eigenlineIdeal Φ_L' τ₂) :=
      (Ideal.Quotient.mk (eigenlineIdeal Φ_L' τ₂)).toAddMonoidHom.comp σ'_int.toAddEquiv.toAddMonoidHom
    have hq_surj : Function.Surjective q := fun y ↦ by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨σ'_int.symm b, by simp [q]⟩
    have hq_ker : q.ker = (eigenlineIdeal Φ_L' τ₁).toAddSubgroup := by
      ext a
      change Ideal.Quotient.mk (eigenlineIdeal Φ_L' τ₂) (σ'_int a) = 0 ↔ a ∈ eigenlineIdeal Φ_L' τ₁
      rw [Ideal.Quotient.eq_zero_iff_mem, hmem_iff]
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    change Nat.card (𝓞 L' ⧸ (eigenlineIdeal Φ_L' τ₁).toAddSubgroup) =
      Nat.card (𝓞 L' ⧸ (eigenlineIdeal Φ_L' τ₂).toAddSubgroup)
    rw [← hq_ker]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q hq_surj).toEquiv
  -- Step 2: Compare `Ideal.absNorm (eigenlineIdeal Φ_L' τ)` with `(Ideal.absNorm (eigenlineIdeal Φ_L τ)) ^ [L' : L]`!
  have h_le_each (τ : P.Φ s) :
      Ideal.absNorm (eigenlineIdeal Φ_L' τ) ≤
        (Ideal.absNorm (eigenlineIdeal Φ_L τ)) ^ Module.finrank L L' := by
    rw [← New.Arakelov.absNorm_map_algebraMap (K := L) (K' := L') (eigenlineIdeal Φ_L τ)]
    have h_le : (eigenlineIdeal Φ_L τ).map (algebraMap (𝓞 L) (𝓞 L')) ≤ eigenlineIdeal Φ_L' τ := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change Pi.single τ (algebraMap (𝓞 L) (𝓞 L') a) ∈ cyclicIntLattice Φ_L'
      have hmap_le : ∀ v ∈ cyclicIntLattice Φ_L,
          (fun σ : P.Φ s ↦ algebraMap (𝓞 L) (𝓞 L') (v σ)) ∈ cyclicIntLattice Φ_L' := by
        intro v hv
        refine Submodule.span_induction
          (p := fun v _ ↦ (fun σ : P.Φ s ↦ algebraMap (𝓞 L) (𝓞 L') (v σ)) ∈ cyclicIntLattice Φ_L')
          ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨x, rfl⟩
          exact Submodule.subset_span ⟨x, rfl⟩
        · have h0 : (fun σ : P.Φ s ↦ algebraMap (𝓞 L) (𝓞 L') ((0 : P.Φ s → 𝓞 L) σ)) = 0 := by
            ext σ; simp
          rw [h0]; exact (cyclicIntLattice Φ_L').zero_mem
        · intro u₁ u₂ _ _ h₁ h₂
          have : (fun σ ↦ algebraMap (𝓞 L) (𝓞 L') ((u₁ + u₂) σ)) =
              (fun σ ↦ algebraMap (𝓞 L) (𝓞 L') (u₁ σ)) + (fun σ ↦ algebraMap (𝓞 L) (𝓞 L') (u₂ σ)) := by
            ext σ; simp
          rw [this]; exact (cyclicIntLattice Φ_L').add_mem h₁ h₂
        · intro r u₁ _ h₁
          have : (fun σ ↦ algebraMap (𝓞 L) (𝓞 L') ((r • u₁) σ)) =
              algebraMap (𝓞 L) (𝓞 L') r • (fun σ ↦ algebraMap (𝓞 L) (𝓞 L') (u₁ σ)) := by
            ext σ; simp
          rw [this]; exact (cyclicIntLattice Φ_L').smul_mem _ h₁
      have h1 := hmap_le (Pi.single τ a) ha
      have hpeq : (fun σ : P.Φ s ↦ algebraMap (𝓞 L) (𝓞 L') ((Pi.single τ a : P.Φ s → 𝓞 L) σ)) =
          Pi.single τ (algebraMap (𝓞 L) (𝓞 L') a) := by
        ext σ; by_cases h : σ = τ <;> simp [h]
      rwa [hpeq] at h1
    have hdvd : Ideal.absNorm (eigenlineIdeal Φ_L' τ) ∣
        Ideal.absNorm ((eigenlineIdeal Φ_L τ).map (algebraMap (𝓞 L) (𝓞 L'))) :=
      Ideal.absNorm_dvd_absNorm_of_le h_le
    have hpos_map : 0 < Ideal.absNorm ((eigenlineIdeal Φ_L τ).map (algebraMap (𝓞 L) (𝓞 L'))) := by
      rw [New.Arakelov.absNorm_map_algebraMap]
      obtain ⟨D₀, hD₀_pos, hD₀_le⟩ := exists_pos_nat_smul_top_le_eigenlineIntSubmodule hΦ_inj
      have hne : eigenlineIdeal Φ_L τ ≠ ⊥ := fun hbot ↦ by
        have h1 : (D₀ : 𝓞 L) ∈ eigenlineIdeal Φ_L τ := by
          change Pi.single τ (D₀ : 𝓞 L) ∈ cyclicIntLattice Φ_L
          simpa using hD₀_le (Pi.single τ 1) τ
        rw [hbot, Ideal.mem_bot] at h1
        exact hD₀_pos.ne' (Nat.cast_eq_zero.1 h1)
      exact pow_pos (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hne)) _
    exact Nat.le_of_dvd hpos_map hdvd
  have h_pos_each (τ : P.Φ s) : 0 < Ideal.absNorm (eigenlineIdeal Φ_L' τ) := by
    obtain ⟨D', hD'_pos, hD'_le⟩ := exists_pos_nat_smul_top_le_eigenlineIntSubmodule hΦ'_inj
    have hne : eigenlineIdeal Φ_L' τ ≠ ⊥ := fun hbot ↦ by
      have h1 : (D' : 𝓞 L') ∈ eigenlineIdeal Φ_L' τ := by
        change Pi.single τ (D' : 𝓞 L') ∈ cyclicIntLattice Φ_L'
        simpa using hD'_le (Pi.single τ 1) τ
      rw [hbot, Ideal.mem_bot] at h1
      exact hD'_pos.ne' (Nat.cast_eq_zero.1 h1)
    exact Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hne)
  have h_prod_eq :
      ∏ τ : P.Φ s, Ideal.absNorm (eigenlineIdeal Φ_L' τ) =
        ∏ τ : P.Φ s, (Ideal.absNorm (eigenlineIdeal Φ_L τ)) ^ Module.finrank L L' := by
    rw [Finset.prod_pow, prod_absNorm_eigenlineIdeal_eq_card_sq hΦ'_inj,
      prod_absNorm_eigenlineIdeal_eq_card_sq hΦ_inj, ← pow_mul, mul_comm 2, pow_mul]
    congr 1
    -- Show `Nat.card ((P.Φ s → 𝓞 L') ⧸ cyclicIntLattice Φ_L') = (Nat.card ((P.Φ s → 𝓞 L) ⧸ cyclicIntLattice Φ_L)) ^ [L' : L]`!
    have hL := card_cyclicIntLattice_pow_four_mul_eq P s Φ_L hΦ
    have hL' := card_cyclicIntLattice_pow_four_mul_eq P s Φ_L' hΦ'_val
    have hrank : Module.finrank ℚ L' = Module.finrank ℚ L * Module.finrank L L' :=
      (Module.finrank_mul_finrank ℚ L L').symm
    have hL_pow := congrArg (· ^ Module.finrank L L') hL
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← hrank, mul_comm 4, pow_mul] at hL_pow
    have h_eq4 :
        (Nat.card ((P.Φ s → 𝓞 L') ⧸ cyclicIntLattice Φ_L')) ^ 4 *
          (((NumberField.discr k).natAbs * P.d) ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ L' =
        ((Nat.card ((P.Φ s → 𝓞 L) ⧸ cyclicIntLattice Φ_L)) ^ Module.finrank L L') ^ 4 *
          (((NumberField.discr k).natAbs * P.d) ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ L' := by
      have h_rhs_pow :
          (((NumberField.discr k).natAbs * P.d) ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ L' =
            ((NumberField.discr k).natAbs * P.d) ^ (Module.finrank P.F (P.E s) * Module.finrank ℚ L') := by
        rw [← pow_mul]
      rw [h_rhs_pow] at hL' ⊢
      exact hL'.trans hL_pow.symm
    have hpos_cancel : 0 < (((NumberField.discr k).natAbs * P.d) ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ L' := by
      have h1 : 0 < (NumberField.discr k).natAbs := Int.natAbs_pos.2 (NumberField.discr_ne_zero k)
      have h2 : 0 < P.d := P.d_prime.pos
      positivity
    exact Nat.pow_left_injective (by decide : 4 ≠ 0) (Nat.eq_of_mul_eq_mul_right hpos_cancel h_eq4)
  have h_baseChange (τ : P.Φ s) :
      Ideal.absNorm (eigenlineIdeal Φ_L' τ) = (Ideal.absNorm (eigenlineIdeal Φ_L τ)) ^ Module.finrank L L' := by
    by_contra hne
    have hlt : Ideal.absNorm (eigenlineIdeal Φ_L' τ) <
        (Ideal.absNorm (eigenlineIdeal Φ_L τ)) ^ Module.finrank L L' :=
      lt_of_le_of_ne (h_le_each τ) hne
    have hrest_le :
        ∏ σ ∈ Finset.univ.erase τ, Ideal.absNorm (eigenlineIdeal Φ_L' σ) ≤
          ∏ σ ∈ Finset.univ.erase τ, (Ideal.absNorm (eigenlineIdeal Φ_L σ)) ^ Module.finrank L L' :=
      Finset.prod_le_prod fun σ _ ↦ h_le_each σ
    have hrest_pos : 0 < ∏ σ ∈ Finset.univ.erase τ, Ideal.absNorm (eigenlineIdeal Φ_L' σ) :=
      Finset.prod_pos fun σ _ ↦ h_pos_each σ
    have hlt_prod :
        ∏ σ : P.Φ s, Ideal.absNorm (eigenlineIdeal Φ_L' σ) <
          ∏ σ : P.Φ s, (Ideal.absNorm (eigenlineIdeal Φ_L σ)) ^ Module.finrank L L' := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ)]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hrest_pos)
        (Nat.mul_le_mul_left _ hrest_le)
    omega
  rw [h_baseChange τ₁, h_baseChange τ₂] at h_absNorm_L'
  exact (Nat.pow_left_injective (Module.finrank_pos (R := L) (M := L')).ne') h_absNorm_L'

end StageIndexIdentity

/-! ## §5. Model-Tied Scale Table & Consumers for `YuanZhangMarkedBridge` / `ConjugateDatum` -/

section ModelConsumers

open CategoryTheory AlgebraicGeometry CommRingCat New New.Arakelov

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Reindexing `P.Φ s ≃ (InfinitePlace (P.E s) × Unit)` transports `cyclicLieLattice`,
`eigenlineSubmodule`, and `stdEigenLattice` preserving `relIndex`. -/
private lemma relIndex_eigenlineSubmodule_cyclicLieLattice_prod_formula
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (Φ_L : P.Φ s → (P.E s →+* L))
    (hΦ : ∀ (τ : P.Φ s) (x : P.E s), (Φ_L τ x : ℂ) = New.Φ τ x) :
    2 * Real.log ((eigenlineSubmodule (cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1))).toAddSubgroup.relIndex
        (cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1)).toAddSubgroup : ℝ) /
      Module.finrank ℚ L = ERH.MarkedCotangent.stageDiscrCorrection P s := by
  let eProd : P.Φ s ≃ (InfinitePlace (P.E s) × Unit) :=
    (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm
  let φ : (P.Φ s → L) ≃ₗ[𝓞 L] (InfinitePlace (P.E s) × Unit → L) :=
    (LinearEquiv.funCongrLeft L L eProd.symm).restrictScalars (𝓞 L)
  have hmap_cyc : (cyclicLieLattice Φ_L).map φ.toLinearMap =
      cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1) := by
    rw [cyclicLieLattice, Submodule.map_span, cyclicLieLattice]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, funext fun ⟨_, _⟩ ↦ rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨fun τ ↦ Φ_L τ (x : P.E s), ⟨x, rfl⟩, funext fun ⟨_, _⟩ ↦ rfl⟩
  have hmap_eig : (eigenlineSubmodule (cyclicLieLattice Φ_L)).map φ.toLinearMap =
      eigenlineSubmodule (cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1)) := by
    rw [← hmap_cyc]
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩ ⟨τ, u_unit⟩
      cases u_unit
      refine ⟨Pi.single τ (u τ), hu τ, funext fun ⟨σ, u_unit'⟩ ↦ ?_⟩
      cases u_unit'
      change (Pi.single τ (u τ) : P.Φ s → L) σ =
        (Pi.single (τ, ()) (u τ) : InfinitePlace (P.E s) × Unit → L) (σ, ())
      by_cases h : σ = τ
      · subst h; simp
      · have hne : (σ, ()) ≠ (τ, ()) := fun he ↦ h (congrArg Prod.fst he)
        simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
    · intro hv
      refine ⟨φ.symm v, fun τ ↦ ?_, φ.apply_symm_apply v⟩
      obtain ⟨w, hw, hw_eq⟩ := hv (τ, ())
      have hw_single : w = Pi.single τ (φ.symm v τ) := funext fun σ ↦ by
        have h1 := congrFun hw_eq (σ, ())
        change w σ = (Pi.single (τ, ()) (v (τ, ())) : InfinitePlace (P.E s) × Unit → L) (σ, ()) at h1
        rw [h1]
        by_cases h : σ = τ
        · subst h; simp [φ, eProd]
        · have hne : (σ, ()) ≠ (τ, ()) := fun he ↦ h (congrArg Prod.fst he)
          simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
      rwa [← hw_single]
  have hrel :
      (eigenlineSubmodule (cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1))).toAddSubgroup.relIndex
          (cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1)).toAddSubgroup =
        (eigenlineSubmodule (cyclicLieLattice Φ_L)).toAddSubgroup.relIndex
          (cyclicLieLattice Φ_L).toAddSubgroup := by
    rw [← hmap_eig, ← hmap_cyc]
    let f : (P.Φ s → L) →+ (InfinitePlace (P.E s) × Unit → L) := φ.toLinearMap.toAddMonoidHom
    change ((eigenlineSubmodule (cyclicLieLattice Φ_L)).toAddSubgroup.map f).relIndex
      ((cyclicLieLattice Φ_L).toAddSubgroup.map f) = _
    exact AddSubgroup.relIndex_map_map_of_injective _ _ φ.injective
  rw [hrel]
  exact relIndex_eigenlineSubmodule_cyclicLieLattice_formula P s Φ_L hΦ

/-- **Unconditional discharge of BOTH `h_int` AND `h_idx` (`C/END-22`) from cyclicity + eigenline
normalization of `lieLattice A_s z`:**
whenever `lieLattice A_s z` is diagonally equivalent to `cyclicLieLattice Φ_L` (a rank-1 cyclic
`𝓞 (P.E s) ⊗ 𝓞 L`-module in the eigen-chart `z`) and `z` is eigenline-normalized
(`eigenlineSubmodule (lieLattice A_s z) = stdEigenLattice`), BOTH `h_int` and `h_idx` hold
automatically! -/
theorem h_int_and_h_idx_of_cyclic_eigenline_normalized
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (Φ_L : P.Φ s → (P.E s →+* L))
    (hΦ : ∀ (τ : P.Φ s) (x : P.E s), (Φ_L τ x : ℂ) = New.Φ τ x)
    {A_s : Over (Spec (of (𝓞 L)))} [New.AddObj A_s]
    {V : A_s.left.Opens} {z : InfinitePlace (P.E s) × Unit → Γ(A_s.left, V)}
    {v₀ : (InfinitePlace (P.E s) × Unit) → Lˣ}
    (h_cyc : lieLattice A_s z =
      (cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1)).map
        (diagonalScale v₀).toLinearMap)
    (h_norm : eigenlineSubmodule (lieLattice A_s z) =
      stdEigenLattice (InfinitePlace (P.E s) × Unit) L) :
    (∀ i : InfinitePlace (P.E s) × Unit,
      (Pi.single i 1 : InfinitePlace (P.E s) × Unit → L) ∈ lieLattice A_s z) ∧
    2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun i : InfinitePlace (P.E s) × Unit ↦
      (Pi.single i 1 : InfinitePlace (P.E s) × Unit → L))).toAddSubgroup.relIndex
        (lieLattice A_s z).toAddSubgroup : ℝ) / Module.finrank ℚ L =
      ERH.MarkedCotangent.stageDiscrCorrection P s := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hmem : (Pi.single i (1 : L) : InfinitePlace (P.E s) × Unit → L) ∈
        stdEigenLattice (InfinitePlace (P.E s) × Unit) L :=
      Submodule.subset_span ⟨i, rfl⟩
    rw [← h_norm] at hmem
    exact eigenlineSubmodule_le (lieLattice A_s z) hmem
  · change 2 * Real.log ((stdEigenLattice (InfinitePlace (P.E s) × Unit) L).toAddSubgroup.relIndex
        (lieLattice A_s z).toAddSubgroup : ℝ) / Module.finrank ℚ L = _
    rw [← h_norm, h_cyc, eigenlineSubmodule_map_diagonalScale, relIndex_map_diagonalScale]
    exact relIndex_eigenlineSubmodule_cyclicLieLattice_prod_formula P s Φ_L hΦ

/-- **Norm invariance of eigenline-normalizing coordinates (`C/END-21`):**
if `eigenlineSubmodule ((cyclicLieLattice Φ_L).map (diagonalScale v₀)) = stdEigenLattice`, then
`|(Algebra.norm ℚ (v₀ (τ₁, ()) : L) : ℝ)| = |(Algebra.norm ℚ (v₀ (τ₂, ()) : L) : ℝ)|` and
`avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb (v₀ (τ₁, ()) : L)‖ ^ 2)) = avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb (v₀ (τ₂, ()) : L)‖ ^ 2))`
for ALL `τ₁, τ₂ : P.Φ s`! -/
theorem avgOverComplexEmbs_log_sq_norm_scale_eq_of_cyclic_eigenline_normalized
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (Φ_L : P.Φ s → (P.E s →+* L))
    (hΦ : ∀ (τ : P.Φ s) (x : P.E s), (Φ_L τ x : ℂ) = New.Φ τ x)
    {v₀ : (InfinitePlace (P.E s) × Unit) → Lˣ}
    (h_norm : eigenlineSubmodule
        ((cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1)).map
          (diagonalScale v₀).toLinearMap) =
      stdEigenLattice (InfinitePlace (P.E s) × Unit) L)
    (τ₁ τ₂ : P.Φ s) :
    New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb (v₀ (τ₁, ()) : L)‖ ^ 2)) =
      New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb (v₀ (τ₂, ()) : L)‖ ^ 2)) := by
  -- For each `τ : P.Φ s`, show `(v₀ (τ, ()))⁻¹` is an integral generator of `eigenlineIdeal Φ_L τ`!
  have h_inv_norm (τ : P.Φ s) :
      |(Algebra.norm ℚ (((v₀ (τ, ()))⁻¹ : L)) : ℝ)| = Ideal.absNorm (eigenlineIdeal Φ_L τ) := by
    have h1 : (Pi.single (τ, ()) (1 : L) : InfinitePlace (P.E s) × Unit → L) ∈
        eigenlineSubmodule ((cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1)).map
          (diagonalScale v₀).toLinearMap) := by
      rw [h_norm]; exact Submodule.subset_span ⟨(τ, ()), rfl⟩
    rw [eigenlineSubmodule_map_diagonalScale] at h1
    obtain ⟨u, hu_eig, hu_eq⟩ := h1
    have hu_std : u ∈ stdEigenLattice (InfinitePlace (P.E s) × Unit) L :=
      cyclicLieLattice_le_stdEigenLattice _ (eigenlineSubmodule_le _ hu_eig)
    have hu_val : u = Pi.single (τ, ()) (((v₀ (τ, ()))⁻¹ : L)) := funext fun ⟨σ, u_unit⟩ ↦ by
      cases u_unit
      have h2 := congrFun hu_eq (σ, ())
      change (v₀ (σ, ()) : L) * u (σ, ()) =
        (Pi.single (τ, ()) (1 : L) : InfinitePlace (P.E s) × Unit → L) (σ, ()) at h2
      by_cases hστ : σ = τ
      · subst hστ
        simp only [Pi.single_eq_same] at h2 ⊢
        calc u (σ, ()) = ((v₀ (σ, ()))⁻¹ : L) * ((v₀ (σ, ()) : L) * u (σ, ())) := by simp
          _ = ((v₀ (σ, ()))⁻¹ : L) * 1 := by rw [h2]
          _ = ((v₀ (σ, ()))⁻¹ : L) := mul_one _
      · have hne : (σ, ()) ≠ (τ, ()) := fun h ↦ hστ (congrArg Prod.fst h)
        simp only [Pi.single_eq_of_ne hne] at h2 ⊢
        exact (mul_eq_zero.1 h2).resolve_left (v₀ (σ, ())).ne_zero
    have hinv_int : ∃ c : 𝓞 L, algebraMap (𝓞 L) L c = ((v₀ (τ, ()))⁻¹ : L) := by
      have := (mem_stdEigenLattice_iff u).1 hu_std (τ, ())
      rwa [hu_val, Pi.single_eq_same] at this
    obtain ⟨c, hc⟩ := hinv_int
    have hspan_eq : Ideal.span {c} = eigenlineIdeal Φ_L τ := by
      ext a
      rw [Ideal.mem_span_singleton]
      constructor
      · rintro ⟨r, rfl⟩
        -- `Pi.single τ (c * r) ∈ cyclicIntLattice Φ_L` from `hu_eig (τ, ())`!
        have hmem_prod : Pi.single (τ, ()) (algebraMap (𝓞 L) L c) ∈
            cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1) := by
          rw [hc]
          have := hu_eig (τ, ())
          rwa [hu_val, Pi.single_eq_same] at this
        have hmem_base : Pi.single τ (algebraMap (𝓞 L) L c) ∈ cyclicLieLattice Φ_L := by
          have h_ind : ∀ w ∈ cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1),
              (fun σ : P.Φ s ↦ w (σ, ())) ∈ cyclicLieLattice Φ_L := by
            intro w hw
            refine Submodule.span_induction
              (p := fun w _ ↦ (fun σ : P.Φ s ↦ w (σ, ())) ∈ cyclicLieLattice Φ_L) ?_ ?_ ?_ ?_ hw
            · rintro _ ⟨x, rfl⟩; exact Submodule.subset_span ⟨x, rfl⟩
            · exact (cyclicLieLattice Φ_L).zero_mem
            · intro _ _ _ _ h₁ h₂; exact (cyclicLieLattice Φ_L).add_mem h₁ h₂
            · intro r _ _ h₁; exact (cyclicLieLattice Φ_L).smul_mem r h₁
          have h := h_ind _ hmem_prod
          have hpeq : (fun σ : P.Φ s ↦ (Pi.single (τ, ()) (algebraMap (𝓞 L) L c) :
              InfinitePlace (P.E s) × Unit → L) (σ, ())) = Pi.single τ (algebraMap (𝓞 L) L c) :=
            funext fun σ ↦ by
              by_cases h : σ = τ
              · subst h; simp
              · have hne : (σ, ()) ≠ (τ, ()) := fun he ↦ h (congrArg Prod.fst he)
                simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
          rwa [hpeq] at h
        have hc_mem : c ∈ eigenlineIdeal Φ_L τ := by
          change Pi.single τ c ∈ cyclicIntLattice Φ_L
          rw [← map_coePiLin_cyclicIntLattice] at hmem_base
          obtain ⟨w, hw, hw_eq⟩ := hmem_base
          have hw_single : w = Pi.single τ c := by
            apply coePiLin_injective
            ext σ
            have h2 := congrFun hw_eq σ
            by_cases h : σ = τ
            · subst h; simpa [coePiLin] using h2
            · simpa [coePiLin, Pi.single_eq_of_ne h] using h2
          rwa [← hw_single]
        exact (eigenlineIdeal Φ_L τ).mul_mem_right r hc_mem
      · intro ha
        -- `Pi.single (τ, ()) (v₀ (τ, ()) * a) ∈ eigenlineSubmodule (map (diagonalScale v₀) ...) = stdEigenLattice`!
        have ha_prod : Pi.single (τ, ()) (algebraMap (𝓞 L) L a) ∈
            cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1) := by
          have ha_L : Pi.single τ (algebraMap (𝓞 L) L a) ∈ cyclicLieLattice Φ_L := by
            rw [← map_coePiLin_cyclicIntLattice]
            refine ⟨Pi.single τ a, ha, funext fun σ ↦ ?_⟩
            by_cases h : σ = τ
            · subst h; simp [coePiLin]
            · simp [coePiLin, Pi.single_eq_of_ne h]
          have h_ind : ∀ w ∈ cyclicLieLattice Φ_L,
              (fun i : InfinitePlace (P.E s) × Unit ↦ w i.1) ∈
                cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1) := by
            intro w hw
            refine Submodule.span_induction
              (p := fun w _ ↦ (fun i : InfinitePlace (P.E s) × Unit ↦ w i.1) ∈
                cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1)) ?_ ?_ ?_ ?_ hw
            · rintro _ ⟨x, rfl⟩; exact Submodule.subset_span ⟨x, rfl⟩
            · exact (cyclicLieLattice _).zero_mem
            · intro _ _ _ _ h₁ h₂; exact (cyclicLieLattice _).add_mem h₁ h₂
            · intro r _ _ h₁; exact (cyclicLieLattice _).smul_mem r h₁
          have h := h_ind _ ha_L
          have hpeq : (fun i : InfinitePlace (P.E s) × Unit ↦ (Pi.single τ (algebraMap (𝓞 L) L a) : P.Φ s → L) i.1) =
              Pi.single (τ, ()) (algebraMap (𝓞 L) L a) := funext fun ⟨σ, u_unit⟩ ↦ by
            cases u_unit
            by_cases h : σ = τ
            · subst h; simp
            · have hne : (σ, ()) ≠ (τ, ()) := fun he ↦ h (congrArg Prod.fst he)
              simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
          rwa [hpeq] at h
        have hmem_eig : Pi.single (τ, ()) ((v₀ (τ, ()) : L) * algebraMap (𝓞 L) L a) ∈
            stdEigenLattice (InfinitePlace (P.E s) × Unit) L := by
          rw [← h_norm, eigenlineSubmodule_map_diagonalScale]
          refine ⟨Pi.single (τ, ()) (algebraMap (𝓞 L) L a), fun i ↦ ?_, funext fun ⟨σ, u_unit⟩ ↦ ?_⟩
          · by_cases hi : i = (τ, ())
            · subst hi; simpa using ha_prod
            · simp [Pi.single_eq_of_ne hi]
          · cases u_unit
            by_cases h : σ = τ
            · subst h; simp [diagonalScale]
            · have hne : (σ, ()) ≠ (τ, ()) := fun he ↦ h (congrArg Prod.fst he)
              simp [diagonalScale, Pi.single_eq_of_ne hne]
        obtain ⟨r, hr⟩ := (mem_stdEigenLattice_iff _).1 hmem_eig (τ, ())
        rw [Pi.single_eq_same] at hr
        refine ⟨r, IsFractionRing.injective (𝓞 L) L ?_⟩
        rw [map_mul, hc, hr]
        simp
    rw [← hspan_eq, Ideal.absNorm_span_singleton, ← hc, ← Algebra.coe_norm_int c,
      Rat.cast_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hnorm_eq : |(Algebra.norm ℚ (v₀ (τ₁, ()) : L) : ℝ)| = |(Algebra.norm ℚ (v₀ (τ₂, ()) : L) : ℝ)| := by
    have h1 := h_inv_norm τ₁
    have h2 := h_inv_norm τ₂
    have h3 : (Ideal.absNorm (eigenlineIdeal Φ_L τ₁) : ℝ) = Ideal.absNorm (eigenlineIdeal Φ_L τ₂) :=
      congrArg Nat.cast (absNorm_eigenlineIdeal_eq P s Φ_L hΦ τ₁ τ₂)
    have h_inv_eq : |(Algebra.norm ℚ ((v₀ (τ₁, ()) : L)⁻¹) : ℝ)| =
        |(Algebra.norm ℚ ((v₀ (τ₂, ()) : L)⁻¹) : ℝ)| := by
      simpa only [Units.val_inv_eq_inv_val] using h1.trans (h3.trans h2.symm)
    have h_norm_inv (u : Lˣ) : Algebra.norm ℚ ((u : L)⁻¹) = (Algebra.norm ℚ (u : L))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, inv_mul_cancel₀ u.ne_zero, map_one]
    rw [h_norm_inv, h_norm_inv, Rat.cast_inv, Rat.cast_inv, abs_inv, abs_inv] at h_inv_eq
    exact inv_injective h_inv_eq
  rw [ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq (v₀ (τ₁, ())).ne_zero,
    ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq (v₀ (τ₂, ())).ne_zero, hnorm_eq]

/-- **Unconditional Principalization & Non-Vacuity of `(h_cyc, h_norm)` for EVERY totally real `k`,
EVERY `P : Parameters k`, EVERY stage `s : ℕ`, and EVERY number field `L ⊆ ℂ` lifting `New.Φ`:**
there exists a finite extension `L_prin ≥ L` (`[NumberField L_prin]`) and a diagonal coordinate
scaling `v₀ : (InfinitePlace (P.E s) × Unit) → L_prinˣ` such that
`eigenlineSubmodule ((cyclicLieLattice Φ_{L_prin}).map (diagonalScale v₀)) = stdEigenLattice`
(hence BOTH `h_int` AND `h_idx = stageDiscrCorrection P s` hold unconditionally over `L_prin`,
with ZERO class-group assumption on `L`!). -/
theorem exists_principalizing_ext_eigenline
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (Φ_L : P.Φ s → (P.E s →+* L))
    (hΦ : ∀ (τ : P.Φ s) (x : P.E s), (Φ_L τ x : ℂ) = New.Φ τ x) :
    ∃ (L_prin : IntermediateField ℚ ℂ) (_ : NumberField L_prin) (hLL : L ≤ L_prin)
      (v₀ : (InfinitePlace (P.E s) × Unit) → L_prinˣ),
      let Φ_prin : P.Φ s → (P.E s →+* L_prin) :=
        fun τ ↦ (IntermediateField.inclusion hLL).toRingHom.comp (Φ_L τ)
      eigenlineSubmodule
          ((cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_prin i.1)).map
            (diagonalScale v₀).toLinearMap) =
        stdEigenLattice (InfinitePlace (P.E s) × Unit) L_prin := by
  have hΦ_inj : Function.Injective Φ_L := by
    intro a b heq
    have hphi : New.Φ a = New.Φ b := RingHom.ext fun x ↦ by rw [← hΦ a x, ← hΦ b x, heq]
    simpa only [New.mk_Φ] using congrArg InfinitePlace.mk hphi
  obtain ⟨D₀, hD₀_pos, hD₀_le⟩ := exists_pos_nat_smul_top_le_eigenlineIntSubmodule hΦ_inj
  -- Step 1: Let `h = |Cl(L)| > 0`. Every `(eigenlineIdeal Φ_L τ) ^ h` is principal in `𝓞 L`.
  let h : ℕ := Fintype.card (ClassGroup (𝓞 L))
  have hh_pos : 0 < h := Fintype.card_pos
  have h_prin_pow (τ : P.Φ s) : ∃ a : 𝓞 L, a ≠ 0 ∧ (eigenlineIdeal Φ_L τ) ^ h = Ideal.span {a} := by
    have hI_ne : eigenlineIdeal Φ_L τ ≠ ⊥ := fun hbot ↦ by
      have h1 : (D₀ : 𝓞 L) ∈ eigenlineIdeal Φ_L τ := by
        change Pi.single τ (D₀ : 𝓞 L) ∈ cyclicIntLattice Φ_L
        simpa using hD₀_le (Pi.single τ 1) τ
      rw [hbot, Ideal.mem_bot] at h1
      exact hD₀_pos.ne' (Nat.cast_eq_zero.1 h1)
    have hpow_ne : (eigenlineIdeal Φ_L τ) ^ h ≠ ⊥ := pow_ne_zero h hI_ne
    have h_eq1 : ClassGroup.mk0
        (⟨(eigenlineIdeal Φ_L τ) ^ h, mem_nonZeroDivisors_of_ne_zero hpow_ne⟩ :
          nonZeroDivisors (Ideal (𝓞 L))) = 1 := by
      have h1 : (ClassGroup.mk0 (⟨eigenlineIdeal Φ_L τ, mem_nonZeroDivisors_of_ne_zero hI_ne⟩ :
          nonZeroDivisors (Ideal (𝓞 L)))) ^ h = 1 := pow_card_eq_one
      rw [← map_pow] at h1
      convert h1 using 2
    obtain ⟨a, ha⟩ := ((ClassGroup.mk0_eq_one_iff _).1 h_eq1).principal
    have ha_ne : a ≠ 0 := fun h0 ↦ hpow_ne (by rw [ha, h0, Submodule.span_zero_singleton])
    exact ⟨a, ha_ne, ha⟩
  choose a ha_ne ha_eq using h_prin_pow
  -- Step 2: For each `τ : P.Φ s`, pick an `h`-th root `b τ ∈ ℂ` of `(a τ : ℂ)`.
  have h_root (τ : P.Φ s) : ∃ z : ℂ, z ^ h = ((a τ : L) : ℂ) := by
    let p : Polynomial ℂ := Polynomial.X ^ h - Polynomial.C ((a τ : L) : ℂ)
    have hdeg : p.degree ≠ 0 := by
      have h1 : p.natDegree = h := by
        dsimp only [p]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow h
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hh_pos
      rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at h1; omega), h1]
      exact mod_cast hh_pos.ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hdeg
    simp only [p, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
    exact ⟨z, hz⟩
  choose b hb using h_root
  -- Step 3: Form the finite extension `L_prin := L ⊔ IntermediateField.adjoin ℚ (S_b : Set ℂ)`.
  let S_b : Finset ℂ := Finset.univ.image b
  let L_adj : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (S_b : Set ℂ)
  let L_prin : IntermediateField ℚ ℂ := L ⊔ L_adj
  have hLL : L ≤ L_prin := le_sup_left
  have hb_int (τ : P.Φ s) : IsIntegral ℤ (b τ) := by
    have ha_int : IsIntegral ℤ ((a τ : L) : ℂ) := (a τ).2.map L.val.toRingHom.toIntAlgHom
    exact IsIntegral.of_pow hh_pos (hb τ ▸ ha_int)
  have h_fin_adj : FiniteDimensional ℚ L_adj :=
    IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (hb_int τ).tower_top
  have h_fin_prin : FiniteDimensional ℚ L_prin :=
    IntermediateField.finiteDimensional_sup L L_adj
  have hNF_prin : NumberField L_prin := ⟨⟩
  let : Algebra L L_prin := (IntermediateField.inclusion hLL).toRingHom.toAlgebra
  have : IsScalarTower ℚ L L_prin := IsScalarTower.of_algebraMap_eq fun r ↦ by
    symm; exact (IntermediateField.inclusion hLL).commutes r
  let Φ_prin : P.Φ s → (P.E s →+* L_prin) :=
    fun τ ↦ (IntermediateField.inclusion hLL).toRingHom.comp (Φ_L τ)
  have hΦ_prin_val (τ : P.Φ s) (x : P.E s) : (Φ_prin τ x : ℂ) = New.Φ τ x := hΦ τ x
  have hΦ_prin_inj : Function.Injective Φ_prin := fun τ₁ τ₂ h ↦
    hΦ_inj (RingHom.ext fun x ↦ (IntermediateField.inclusion hLL).injective (RingHom.congr_fun h x))
  -- Step 4: Each `b_int τ : 𝓞 L_prin` generates `(eigenlineIdeal Φ_L τ).map = eigenlineIdeal Φ_prin τ`!
  let b_prin (τ : P.Φ s) : L_prin :=
    ⟨b τ, (le_sup_right : L_adj ≤ L_prin)
      (IntermediateField.subset_adjoin ℚ (S_b : Set ℂ)
        (Finset.mem_coe.2 (Finset.mem_image.2 ⟨τ, Finset.mem_univ _, rfl⟩)))⟩
  have hb_prin_ne (τ : P.Φ s) : b_prin τ ≠ 0 := by
    intro h0
    have h0C : b τ = 0 := congrArg Subtype.val h0
    have ha0 : ((a τ : L) : ℂ) = 0 := by rw [← hb τ, h0C, zero_pow hh_pos.ne']
    exact ha_ne τ (RingOfIntegers.ext (L.val.injective (by simpa using ha0)))
  let b_int (τ : P.Φ s) : 𝓞 L_prin :=
    ⟨b_prin τ, by
      have hpow : (b_prin τ) ^ h = IntermediateField.inclusion hLL (a τ : L) := by
        apply L_prin.val.injective
        change (b τ) ^ h = ((a τ : L) : ℂ)
        exact hb τ
      have ha_int_L : IsIntegral ℤ (IntermediateField.inclusion hLL (a τ : L)) :=
        (a τ).2.map (IntermediateField.inclusion hLL).toRingHom.toIntAlgHom
      exact IsIntegral.of_pow hh_pos (by rwa [hpow])⟩
  have h_span_eq_map (τ : P.Φ s) :
      Ideal.span {b_int τ} = (eigenlineIdeal Φ_L τ).map (algebraMap (𝓞 L) (𝓞 L_prin)) := by
    have hpow_eq : (Ideal.span {b_int τ}) ^ h =
        ((eigenlineIdeal Φ_L τ).map (algebraMap (𝓞 L) (𝓞 L_prin))) ^ h := by
      rw [Ideal.span_singleton_pow, ← Ideal.map_pow, ha_eq τ, Ideal.map_span, Set.image_singleton]
      congr 1
      apply Set.singleton_eq_singleton_iff.2
      apply RingOfIntegers.ext
      apply L_prin.val.injective
      change (b τ) ^ h = ((a τ : L) : ℂ)
      exact hb τ
    -- Cancel the `h`-th power of nonzero ideals in the Dedekind domain `𝓞 L_prin`!
    have h1_ne : Ideal.span {b_int τ} ≠ ⊥ := by
      rw [ne_eq, Ideal.span_singleton_eq_bot]
      exact fun h0 ↦ hb_prin_ne τ (congrArg Subtype.val h0)
    have h2_ne : (eigenlineIdeal Φ_L τ).map (algebraMap (𝓞 L) (𝓞 L_prin)) ≠ ⊥ := fun hbot ↦ by
      have h1 : (D₀ : 𝓞 L) ∈ eigenlineIdeal Φ_L τ := by
        change Pi.single τ (D₀ : 𝓞 L) ∈ cyclicIntLattice Φ_L
        simpa using hD₀_le (Pi.single τ 1) τ
      have h2 : (D₀ : 𝓞 L_prin) ∈ (eigenlineIdeal Φ_L τ).map (algebraMap (𝓞 L) (𝓞 L_prin)) := by
        simpa using Ideal.mem_map_of_mem (algebraMap (𝓞 L) (𝓞 L_prin)) h1
      rw [hbot, Ideal.mem_bot] at h2
      exact hD₀_pos.ne' (Nat.cast_eq_zero.1 h2)
    have hnf_eq : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b_int τ}) =
        UniqueFactorizationMonoid.normalizedFactors
          ((eigenlineIdeal Φ_L τ).map (algebraMap (𝓞 L) (𝓞 L_prin))) := by
      have hnf_pow := congrArg UniqueFactorizationMonoid.normalizedFactors hpow_eq
      rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_pow] at hnf_pow
      ext P
      have hc := congrArg (Multiset.count P) hnf_pow
      simp only [Multiset.count_nsmul] at hc
      exact Nat.eq_of_mul_eq_mul_left hh_pos hc
    exact associated_iff_eq.1 ((UniqueFactorizationMonoid.prod_normalizedFactors h1_ne).symm.trans
      (hnf_eq ▸ UniqueFactorizationMonoid.prod_normalizedFactors h2_ne))
  -- Step 5: Show `(eigenlineIdeal Φ_L τ).map = eigenlineIdeal Φ_prin τ` (same `≤` + same `absNorm`!).
  have h_le_each (τ : P.Φ s) :
      (eigenlineIdeal Φ_L τ).map (algebraMap (𝓞 L) (𝓞 L_prin)) ≤ eigenlineIdeal Φ_prin τ := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change Pi.single τ (algebraMap (𝓞 L) (𝓞 L_prin) x) ∈ cyclicIntLattice Φ_prin
    have hmap_le : ∀ v ∈ cyclicIntLattice Φ_L,
        (fun σ : P.Φ s ↦ algebraMap (𝓞 L) (𝓞 L_prin) (v σ)) ∈ cyclicIntLattice Φ_prin := by
      intro v hv
      refine Submodule.span_induction
        (p := fun v _ ↦ (fun σ : P.Φ s ↦ algebraMap (𝓞 L) (𝓞 L_prin) (v σ)) ∈ cyclicIntLattice Φ_prin)
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨y, rfl⟩; exact Submodule.subset_span ⟨y, rfl⟩
      · have h0 : (fun σ : P.Φ s ↦ algebraMap (𝓞 L) (𝓞 L_prin) ((0 : P.Φ s → 𝓞 L) σ)) = 0 := by
          ext σ; simp
        rw [h0]; exact (cyclicIntLattice Φ_prin).zero_mem
      · intro u₁ u₂ _ _ h₁ h₂
        have : (fun σ ↦ algebraMap (𝓞 L) (𝓞 L_prin) ((u₁ + u₂) σ)) =
            (fun σ ↦ algebraMap (𝓞 L) (𝓞 L_prin) (u₁ σ)) + (fun σ ↦ algebraMap (𝓞 L) (𝓞 L_prin) (u₂ σ)) := by
          ext σ; simp
        rw [this]; exact (cyclicIntLattice Φ_prin).add_mem h₁ h₂
      · intro r u₁ _ h₁
        have : (fun σ ↦ algebraMap (𝓞 L) (𝓞 L_prin) ((r • u₁) σ)) =
            algebraMap (𝓞 L) (𝓞 L_prin) r • (fun σ ↦ algebraMap (𝓞 L) (𝓞 L_prin) (u₁ σ)) := by
          ext σ; simp
        rw [this]; exact (cyclicIntLattice Φ_prin).smul_mem _ h₁
    have h1 := hmap_le (Pi.single τ x) hx
    have hpeq : (fun σ : P.Φ s ↦ algebraMap (𝓞 L) (𝓞 L_prin) ((Pi.single τ x : P.Φ s → 𝓞 L) σ)) =
        Pi.single τ (algebraMap (𝓞 L) (𝓞 L_prin) x) := by
      ext σ; by_cases h : σ = τ <;> simp [h]
    rwa [hpeq] at h1
  have h_abs_eq (τ : P.Φ s) :
      Ideal.absNorm (eigenlineIdeal Φ_prin τ) =
        Ideal.absNorm ((eigenlineIdeal Φ_L τ).map (algebraMap (𝓞 L) (𝓞 L_prin))) := by
    have h_le_n (σ : P.Φ s) :
        Ideal.absNorm (eigenlineIdeal Φ_prin σ) ≤
          Ideal.absNorm ((eigenlineIdeal Φ_L σ).map (algebraMap (𝓞 L) (𝓞 L_prin))) := by
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le (h_le_each σ)
      have hpos : 0 < Ideal.absNorm ((eigenlineIdeal Φ_L σ).map (algebraMap (𝓞 L) (𝓞 L_prin))) := by
        rw [New.Arakelov.absNorm_map_algebraMap]
        have hne : eigenlineIdeal Φ_L σ ≠ ⊥ := fun hbot ↦ by
          have h1 : (D₀ : 𝓞 L) ∈ eigenlineIdeal Φ_L σ := by
            change Pi.single σ (D₀ : 𝓞 L) ∈ cyclicIntLattice Φ_L
            simpa using hD₀_le (Pi.single σ 1) σ
          rw [hbot, Ideal.mem_bot] at h1
          exact hD₀_pos.ne' (Nat.cast_eq_zero.1 h1)
        exact pow_pos (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hne)) _
      exact Nat.le_of_dvd hpos hdvd
    have h_pos_n (σ : P.Φ s) : 0 < Ideal.absNorm (eigenlineIdeal Φ_prin σ) := by
      obtain ⟨D', hD'_pos, hD'_le⟩ := exists_pos_nat_smul_top_le_eigenlineIntSubmodule hΦ_prin_inj
      have hne : eigenlineIdeal Φ_prin σ ≠ ⊥ := fun hbot ↦ by
        have h1 : (D' : 𝓞 L_prin) ∈ eigenlineIdeal Φ_prin σ := by
          change Pi.single σ (D' : 𝓞 L_prin) ∈ cyclicIntLattice Φ_prin
          simpa using hD'_le (Pi.single σ 1) σ
        rw [hbot, Ideal.mem_bot] at h1
        exact hD'_pos.ne' (Nat.cast_eq_zero.1 h1)
      exact Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hne)
    have h_prod_eq :
        ∏ σ : P.Φ s, Ideal.absNorm (eigenlineIdeal Φ_prin σ) =
          ∏ σ : P.Φ s, Ideal.absNorm ((eigenlineIdeal Φ_L σ).map (algebraMap (𝓞 L) (𝓞 L_prin))) := by
      simp_rw [New.Arakelov.absNorm_map_algebraMap]
      rw [Finset.prod_pow, prod_absNorm_eigenlineIdeal_eq_card_sq hΦ_prin_inj,
        prod_absNorm_eigenlineIdeal_eq_card_sq hΦ_inj, ← pow_mul, mul_comm 2, pow_mul]
      congr 1
      have hL := card_cyclicIntLattice_pow_four_mul_eq P s Φ_L hΦ
      have hL' := card_cyclicIntLattice_pow_four_mul_eq P s Φ_prin hΦ_prin_val
      have hrank : Module.finrank ℚ L_prin = Module.finrank ℚ L * Module.finrank L L_prin :=
        (Module.finrank_mul_finrank ℚ L L_prin).symm
      have hL_pow := congrArg (· ^ Module.finrank L L_prin) hL
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← hrank, mul_comm 4, pow_mul] at hL_pow
      have h_eq4 :
          (Nat.card ((P.Φ s → 𝓞 L_prin) ⧸ cyclicIntLattice Φ_prin)) ^ 4 *
            (((NumberField.discr k).natAbs * P.d) ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ L_prin =
          ((Nat.card ((P.Φ s → 𝓞 L) ⧸ cyclicIntLattice Φ_L)) ^ Module.finrank L L_prin) ^ 4 *
            (((NumberField.discr k).natAbs * P.d) ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ L_prin := by
        have h_rhs_pow :
            (((NumberField.discr k).natAbs * P.d) ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ L_prin =
              ((NumberField.discr k).natAbs * P.d) ^ (Module.finrank P.F (P.E s) * Module.finrank ℚ L_prin) := by
          rw [← pow_mul]
        rw [h_rhs_pow] at hL' ⊢
        exact hL'.trans hL_pow.symm
      have hpos_cancel : 0 < (((NumberField.discr k).natAbs * P.d) ^ Module.finrank P.F (P.E s)) ^ Module.finrank ℚ L_prin := by
        have h1 : 0 < (NumberField.discr k).natAbs := Int.natAbs_pos.2 (NumberField.discr_ne_zero k)
        have h2 : 0 < P.d := P.d_prime.pos
        positivity
      exact Nat.pow_left_injective (by decide : 4 ≠ 0) (Nat.eq_of_mul_eq_mul_right hpos_cancel h_eq4)
    by_contra hne
    have hlt : Ideal.absNorm (eigenlineIdeal Φ_prin τ) <
        Ideal.absNorm ((eigenlineIdeal Φ_L τ).map (algebraMap (𝓞 L) (𝓞 L_prin))) :=
      lt_of_le_of_ne (h_le_n τ) hne
    have hrest_le := Finset.prod_le_prod (s := Finset.univ.erase τ) fun σ _ ↦ h_le_n σ
    have hrest_pos : 0 < ∏ σ ∈ Finset.univ.erase τ, Ideal.absNorm (eigenlineIdeal Φ_prin σ) :=
      Finset.prod_pos fun σ _ ↦ h_pos_n σ
    have hlt_prod :
        ∏ σ : P.Φ s, Ideal.absNorm (eigenlineIdeal Φ_prin σ) <
          ∏ σ : P.Φ s, Ideal.absNorm ((eigenlineIdeal Φ_L σ).map (algebraMap (𝓞 L) (𝓞 L_prin))) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ)]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hrest_pos)
        (Nat.mul_le_mul_left _ hrest_le)
    omega
  have h_eig_prin (τ : P.Φ s) : eigenlineIdeal Φ_prin τ = Ideal.span {b_int τ} := by
    rw [h_span_eq_map τ]
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 (h_le_each τ)
    have hJ_abs : Ideal.absNorm J = 1 := by
      have h1 := congrArg Ideal.absNorm hJ
      rw [map_mul, ← h_abs_eq τ] at h1
      have hpos : 0 < Ideal.absNorm (eigenlineIdeal Φ_prin τ) := by
        rw [h_abs_eq τ, ← h_span_eq_map τ, Ideal.absNorm_span_singleton]
        exact Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 fun h0 ↦ hb_prin_ne τ (congrArg Subtype.val h0))
      exact Nat.eq_of_mul_eq_mul_left hpos (by simpa using h1.symm)
    rw [hJ, Ideal.absNorm_eq_one_iff.1 hJ_abs, Ideal.mul_top]
  -- Step 6: Set `v₀ i := (Units.mk0 (b_prin i.1) (hb_prin_ne i.1))⁻¹` and verify `eigenlineSubmodule = stdEigenLattice`!
  let v₀ : (InfinitePlace (P.E s) × Unit) → L_prinˣ :=
    fun i ↦ (Units.mk0 (b_prin i.1) (hb_prin_ne i.1))⁻¹
  refine ⟨L_prin, hNF_prin, hLL, v₀, ?_⟩
  ext w
  rw [eigenlineSubmodule_map_diagonalScale, mem_stdEigenLattice_iff]
  constructor
  · rintro ⟨u, hu_eig, rfl⟩ ⟨τ, u_unit⟩
    cases u_unit
    have hu_std : u ∈ stdEigenLattice (InfinitePlace (P.E s) × Unit) L_prin :=
      cyclicLieLattice_le_stdEigenLattice _ (eigenlineSubmodule_le _ hu_eig)
    obtain ⟨c, hc⟩ := (mem_stdEigenLattice_iff u).1 hu_std (τ, ())
    -- Show `c ∈ eigenlineIdeal Φ_prin τ = Ideal.span {b_int τ}`, so `(v₀ (τ, ())) * u (τ, ()) ∈ 𝓞 L_prin`!
    have hc_mem : c ∈ eigenlineIdeal Φ_prin τ := by
      have hmem_prod : Pi.single (τ, ()) (algebraMap (𝓞 L_prin) L_prin c) ∈
          cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_prin i.1) := by
        rw [hc]; exact hu_eig (τ, ())
      have h_ind : ∀ y ∈ cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_prin i.1),
          (fun σ : P.Φ s ↦ y (σ, ())) ∈ cyclicLieLattice Φ_prin := by
        intro y hy
        refine Submodule.span_induction
          (p := fun y _ ↦ (fun σ : P.Φ s ↦ y (σ, ())) ∈ cyclicLieLattice Φ_prin) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨x, rfl⟩; exact Submodule.subset_span ⟨x, rfl⟩
        · exact (cyclicLieLattice Φ_prin).zero_mem
        · intro _ _ _ _ h₁ h₂; exact (cyclicLieLattice Φ_prin).add_mem h₁ h₂
        · intro r _ _ h₁; exact (cyclicLieLattice Φ_prin).smul_mem r h₁
      have hmem_base : Pi.single τ (algebraMap (𝓞 L_prin) L_prin c) ∈ cyclicLieLattice Φ_prin := by
        have h := h_ind _ hmem_prod
        have hpeq : (fun σ : P.Φ s ↦ (Pi.single (τ, ()) (algebraMap (𝓞 L_prin) L_prin c) :
            InfinitePlace (P.E s) × Unit → L_prin) (σ, ())) = Pi.single τ (algebraMap (𝓞 L_prin) L_prin c) :=
          funext fun σ ↦ by
            by_cases h : σ = τ
            · subst h; simp
            · have hne : (σ, ()) ≠ (τ, ()) := fun he ↦ h (congrArg Prod.fst he)
              simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
        rwa [hpeq] at h
      change Pi.single τ c ∈ cyclicIntLattice Φ_prin
      rw [← map_coePiLin_cyclicIntLattice] at hmem_base
      obtain ⟨z, hz, hz_eq⟩ := hmem_base
      have hz_single : z = Pi.single τ c := by
        apply coePiLin_injective
        ext σ
        have h2 := congrFun hz_eq σ
        by_cases h : σ = τ
        · subst h; simpa [coePiLin] using h2
        · simpa [coePiLin, Pi.single_eq_of_ne h] using h2
      rwa [← hz_single]
    rw [h_eig_prin τ, Ideal.mem_span_singleton] at hc_mem
    obtain ⟨r, rfl⟩ := hc_mem
    refine ⟨r, ?_⟩
    change algebraMap (𝓞 L_prin) L_prin r = (v₀ (τ, ()) : L_prin) * u (τ, ())
    rw [← hc, map_mul]
    change algebraMap (𝓞 L_prin) L_prin r = (b_prin τ)⁻¹ * (b_prin τ * algebraMap (𝓞 L_prin) L_prin r)
    rw [← mul_assoc, inv_mul_cancel₀ (hb_prin_ne τ), one_mul]
  · intro hw
    choose r hr using hw
    let u : InfinitePlace (P.E s) × Unit → L_prin := fun i ↦ algebraMap (𝓞 L_prin) L_prin (b_int i.1 * r i)
    refine ⟨u, fun ⟨τ, u_unit⟩ ↦ ?_, funext fun ⟨τ, u_unit⟩ ↦ ?_⟩
    · cases u_unit
      have h_b_mem : b_int τ * r (τ, ()) ∈ eigenlineIdeal Φ_prin τ := by
        rw [h_eig_prin τ, Ideal.mem_span_singleton]; exact ⟨r (τ, ()), rfl⟩
      have h_L : Pi.single τ (algebraMap (𝓞 L_prin) L_prin (b_int τ * r (τ, ()))) ∈ cyclicLieLattice Φ_prin := by
        rw [← map_coePiLin_cyclicIntLattice]
        refine ⟨Pi.single τ (b_int τ * r (τ, ())), h_b_mem, funext fun σ ↦ ?_⟩
        by_cases h : σ = τ
        · subst h; simp [coePiLin]
        · simp [coePiLin, Pi.single_eq_of_ne h]
      have h_ind : ∀ y ∈ cyclicLieLattice Φ_prin,
          (fun i : InfinitePlace (P.E s) × Unit ↦ y i.1) ∈
            cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_prin i.1) := by
        intro y hy
        refine Submodule.span_induction
          (p := fun y _ ↦ (fun i : InfinitePlace (P.E s) × Unit ↦ y i.1) ∈
            cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_prin i.1)) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨x, rfl⟩; exact Submodule.subset_span ⟨x, rfl⟩
        · exact (cyclicLieLattice _).zero_mem
        · intro _ _ _ _ h₁ h₂; exact (cyclicLieLattice _).add_mem h₁ h₂
        · intro s₀ _ _ h₁; exact (cyclicLieLattice _).smul_mem s₀ h₁
      have h := h_ind _ h_L
      have hpeq : (fun i : InfinitePlace (P.E s) × Unit ↦
          (Pi.single τ (algebraMap (𝓞 L_prin) L_prin (b_int τ * r (τ, ()))) : P.Φ s → L_prin) i.1) =
          Pi.single (τ, ()) (u (τ, ())) := funext fun ⟨σ, u'⟩ ↦ by
        cases u'
        by_cases h : σ = τ
        · subst h; simp [u]
        · have hne : (σ, ()) ≠ (τ, ()) := fun he ↦ h (congrArg Prod.fst he)
          simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
      rwa [hpeq] at h
    · cases u_unit
      change (v₀ (τ, ()) : L_prin) * u (τ, ()) = w (τ, ())
      dsimp only [u]
      rw [map_mul, hr (τ, ())]
      change (b_prin τ)⁻¹ * (b_prin τ * w (τ, ())) = w (τ, ())
      rw [← mul_assoc, inv_mul_cancel₀ (hb_prin_ne τ), one_mul]

/-- **Equivalence between eigenline normalization (`eigenlineSubmodule M = stdEigenLattice S L`) and
coordinate-eigenline primitivity (`∀ τ c, c • Pi.single τ 1 ∈ M ↔ c ∈ 𝓞 L`).** -/
lemma eigenlineSubmodule_eq_stdEigenLattice_iff
    {S L : Type*} [Fintype S] [DecidableEq S] [Field L] [NumberField L]
    (M : Submodule (𝓞 L) (S → L)) :
    eigenlineSubmodule M = stdEigenLattice S L ↔
      ∀ (τ : S) (c : L), c • (Pi.single τ (1 : L) : S → L) ∈ M ↔
        c ∈ Set.range (algebraMap (𝓞 L) L) := by
  have hsingle (τ : S) (c : L) : c • (Pi.single τ (1 : L) : S → L) = Pi.single τ c := by
    ext σ; by_cases h : σ = τ <;> simp [h]
  constructor
  · intro h τ c
    rw [hsingle]
    constructor
    · intro hc
      have hmem : (Pi.single τ c : S → L) ∈ eigenlineSubmodule M := by
        intro σ
        by_cases hστ : σ = τ
        · subst hστ; simpa using hc
        · simp [Pi.single_eq_of_ne hστ]
      rw [h, mem_stdEigenLattice_iff] at hmem
      simpa using hmem τ
    · intro hc
      have hmem : (Pi.single τ c : S → L) ∈ stdEigenLattice S L := by
        rw [mem_stdEigenLattice_iff]
        intro σ
        by_cases hστ : σ = τ
        · subst hστ; simpa using hc
        · exact ⟨0, by simp [Pi.single_eq_of_ne hστ]⟩
      rw [← h] at hmem
      simpa using hmem τ
  · intro h
    ext v
    rw [mem_stdEigenLattice_iff]
    exact forall_congr' fun τ ↦ by simpa only [hsingle] using h τ (v τ)

/-- **Direct `P.Φ s`-indexed discharge of BOTH `h_int` AND `h_idx` (`C/END-22`, 100% Record-92-free!):**
plugs directly into `ERH.MarkedCotangent.sum_avgOverComplexEmbs_eq_of_isPeriodDatum` AND `carbon-30`'s
Record-92-free `ERH.IntrinsicWeil.eventually_hasOneSidedConjugateDatum_of_polarizedReciprocity`! -/
theorem h_int_and_h_idx_of_cyclic_eigenline_normalized_base
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (Φ_L : P.Φ s → (P.E s →+* L))
    (hΦ : ∀ (τ : P.Φ s) (x : P.E s), (Φ_L τ x : ℂ) = New.Φ τ x)
    {A_s : Over (Spec (of (𝓞 L)))} [New.AddObj A_s]
    {V : A_s.left.Opens} {z : P.Φ s → Γ(A_s.left, V)}
    {v₀ : P.Φ s → Lˣ}
    (h_cyc : lieLattice A_s z = (cyclicLieLattice Φ_L).map (diagonalScale v₀).toLinearMap)
    (h_norm : eigenlineSubmodule (lieLattice A_s z) = stdEigenLattice (P.Φ s) L) :
    (∀ i : P.Φ s, (Pi.single i 1 : P.Φ s → L) ∈ lieLattice A_s z) ∧
    2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun i : P.Φ s ↦
      (Pi.single i 1 : P.Φ s → L))).toAddSubgroup.relIndex
        (lieLattice A_s z).toAddSubgroup : ℝ) / Module.finrank ℚ L =
      ERH.MarkedCotangent.stageDiscrCorrection P s := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hmem : (Pi.single i (1 : L) : P.Φ s → L) ∈ stdEigenLattice (P.Φ s) L :=
      Submodule.subset_span ⟨i, rfl⟩
    rw [← h_norm] at hmem
    exact eigenlineSubmodule_le (lieLattice A_s z) hmem
  · change 2 * Real.log ((stdEigenLattice (P.Φ s) L).toAddSubgroup.relIndex
        (lieLattice A_s z).toAddSubgroup : ℝ) / Module.finrank ℚ L = _
    rw [← h_norm, h_cyc, eigenlineSubmodule_map_diagonalScale, relIndex_map_diagonalScale]
    exact relIndex_eigenlineSubmodule_cyclicLieLattice_formula P s Φ_L hΦ

/-- **Primitivity-form discharge of BOTH `h_int` AND `h_idx` (`C/END-22`, 100% Record-92-free!):**
replaces `eigenlineSubmodule = stdEigenLattice` with coordinate-eigenline primitivity
`∀ i c, c • Pi.single i 1 ∈ lieLattice A_s z ↔ c ∈ Set.range (algebraMap (𝓞 L) L)`. -/
theorem h_int_and_h_idx_of_cyclic_primitive_base
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (Φ_L : P.Φ s → (P.E s →+* L))
    (hΦ : ∀ (τ : P.Φ s) (x : P.E s), (Φ_L τ x : ℂ) = New.Φ τ x)
    {A_s : Over (Spec (of (𝓞 L)))} [New.AddObj A_s]
    {V : A_s.left.Opens} {z : P.Φ s → Γ(A_s.left, V)}
    {v₀ : P.Φ s → Lˣ}
    (h_cyc : lieLattice A_s z = (cyclicLieLattice Φ_L).map (diagonalScale v₀).toLinearMap)
    (h_prim : ∀ (i : P.Φ s) (c : L), c • (Pi.single i (1 : L) : P.Φ s → L) ∈ lieLattice A_s z ↔
      c ∈ Set.range (algebraMap (𝓞 L) L)) :
    (∀ i : P.Φ s, (Pi.single i 1 : P.Φ s → L) ∈ lieLattice A_s z) ∧
    2 * Real.log ((Submodule.span (𝓞 L) (Set.range fun i : P.Φ s ↦
      (Pi.single i 1 : P.Φ s → L))).toAddSubgroup.relIndex
        (lieLattice A_s z).toAddSubgroup : ℝ) / Module.finrank ℚ L =
      ERH.MarkedCotangent.stageDiscrCorrection P s :=
  h_int_and_h_idx_of_cyclic_eigenline_normalized_base P s Φ_L hΦ h_cyc
    ((eigenlineSubmodule_eq_stdEigenLattice_iff (lieLattice A_s z)).2 h_prim)

/-- **Direct `P.Φ s`-indexed norm invariance of eigenline-normalizing coordinates (`C/END-21`,
100% Record-92-free!):**
if `eigenlineSubmodule ((cyclicLieLattice Φ_L).map (diagonalScale v₀)) = stdEigenLattice (P.Φ s) L`,
then `avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb (v₀ τ₁ : L)‖ ^ 2)) = avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb (v₀ τ₂ : L)‖ ^ 2))`
for ALL `τ₁, τ₂ : P.Φ s`! -/
theorem avgOverComplexEmbs_log_sq_norm_scale_eq_of_cyclic_eigenline_normalized_base
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (Φ_L : P.Φ s → (P.E s →+* L))
    (hΦ : ∀ (τ : P.Φ s) (x : P.E s), (Φ_L τ x : ℂ) = New.Φ τ x)
    {v₀ : P.Φ s → Lˣ}
    (h_norm : eigenlineSubmodule ((cyclicLieLattice Φ_L).map (diagonalScale v₀).toLinearMap) =
      stdEigenLattice (P.Φ s) L)
    (τ₁ τ₂ : P.Φ s) :
    New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb (v₀ τ₁ : L)‖ ^ 2)) =
      New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb (v₀ τ₂ : L)‖ ^ 2)) := by
  let v₀' : (InfinitePlace (P.E s) × Unit) → Lˣ := fun i ↦ v₀ i.1
  have h_norm' : eigenlineSubmodule
      ((cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1)).map
        (diagonalScale v₀').toLinearMap) =
      stdEigenLattice (InfinitePlace (P.E s) × Unit) L := by
    let eProd : P.Φ s ≃ (InfinitePlace (P.E s) × Unit) :=
      (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm
    let φ : (P.Φ s → L) ≃ₗ[𝓞 L] (InfinitePlace (P.E s) × Unit → L) :=
      (LinearEquiv.funCongrLeft L L eProd.symm).restrictScalars (𝓞 L)
    ext w
    rw [mem_stdEigenLattice_iff, eigenlineSubmodule_map_diagonalScale]
    constructor
    · rintro ⟨u, hu_eig, rfl⟩ ⟨τ, u_unit⟩
      cases u_unit
      have hu_base : (fun σ : P.Φ s ↦ u (σ, ())) ∈ eigenlineSubmodule (cyclicLieLattice Φ_L) := by
        intro σ
        have h_ind : ∀ y ∈ cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1),
            (fun r : P.Φ s ↦ y (r, ())) ∈ cyclicLieLattice Φ_L := by
          intro y hy
          refine Submodule.span_induction
            (p := fun y _ ↦ (fun r : P.Φ s ↦ y (r, ())) ∈ cyclicLieLattice Φ_L) ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨x, rfl⟩; exact Submodule.subset_span ⟨x, rfl⟩
          · exact (cyclicLieLattice Φ_L).zero_mem
          · intro _ _ _ _ h₁ h₂; exact (cyclicLieLattice Φ_L).add_mem h₁ h₂
          · intro r _ _ h₁; exact (cyclicLieLattice Φ_L).smul_mem r h₁
        have h1 := h_ind _ (hu_eig (σ, ()))
        have hpeq : (fun r : P.Φ s ↦ (Pi.single (σ, ()) (u (σ, ())) :
            InfinitePlace (P.E s) × Unit → L) (r, ())) = Pi.single σ (u (σ, ())) :=
          funext fun r ↦ by
            by_cases h : r = σ
            · subst h; simp
            · have hne : (r, ()) ≠ (σ, ()) := fun he ↦ h (congrArg Prod.fst he)
              simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
        rwa [hpeq] at h1
      have hmem_std : diagonalScale v₀ (fun σ : P.Φ s ↦ u (σ, ())) ∈ stdEigenLattice (P.Φ s) L := by
        rw [← h_norm, eigenlineSubmodule_map_diagonalScale]
        exact ⟨fun σ ↦ u (σ, ()), hu_base, rfl⟩
      exact (mem_stdEigenLattice_iff _).1 hmem_std τ
    · intro hw
      have hw_base : (fun τ : P.Φ s ↦ w (τ, ())) ∈ stdEigenLattice (P.Φ s) L :=
        (mem_stdEigenLattice_iff _).2 fun τ ↦ hw (τ, ())
      rw [← h_norm, eigenlineSubmodule_map_diagonalScale] at hw_base
      obtain ⟨u, hu_eig, hu_eq⟩ := hw_base
      refine ⟨fun i ↦ u i.1, fun ⟨τ, u_unit⟩ ↦ ?_, funext fun ⟨τ, u_unit⟩ ↦ ?_⟩
      · cases u_unit
        have h_ind : ∀ y ∈ cyclicLieLattice Φ_L,
            (fun i : InfinitePlace (P.E s) × Unit ↦ y i.1) ∈
              cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1) := by
          intro y hy
          refine Submodule.span_induction
            (p := fun y _ ↦ (fun i : InfinitePlace (P.E s) × Unit ↦ y i.1) ∈
              cyclicLieLattice (fun i : InfinitePlace (P.E s) × Unit ↦ Φ_L i.1)) ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨x, rfl⟩; exact Submodule.subset_span ⟨x, rfl⟩
          · exact (cyclicLieLattice _).zero_mem
          · intro _ _ _ _ h₁ h₂; exact (cyclicLieLattice _).add_mem h₁ h₂
          · intro r _ _ h₁; exact (cyclicLieLattice _).smul_mem r h₁
        have h1 := h_ind _ (hu_eig τ)
        have hpeq : (fun i : InfinitePlace (P.E s) × Unit ↦ (Pi.single τ (u τ) : P.Φ s → L) i.1) =
            Pi.single (τ, ()) (u τ) := funext fun ⟨σ, u'⟩ ↦ by
          cases u'
          by_cases h : σ = τ
          · subst h; simp
          · have hne : (σ, ()) ≠ (τ, ()) := fun he ↦ h (congrArg Prod.fst he)
            simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
        rwa [hpeq] at h1
      · cases u_unit
        exact congrFun hu_eq τ
  exact avgOverComplexEmbs_log_sq_norm_scale_eq_of_cyclic_eigenline_normalized P s Φ_L hΦ h_norm' τ₁ τ₂

/-- **100% RECORD-92-FREE discharge of `hμ_det` (`C/END-22`) from diagonal period data
`IsPeriodDatum A_s z σ (Matrix.diagonal (t σ)) 1` (valid for EVERY conjugate Weil datum at EVERY
`σ`, including non-Galois `k ≠ ℚ`!), cyclicity + eigenline normalization of `lieLattice A_s z`,
and `faltingsHeight A_s = [P.E s : P.F] * M.height P.vacuumBottomCMType`:**
ZERO `∀ σ, (u σ).lattice = realLattice`, ZERO `h_int`, ZERO `h_idx`, ZERO `HasProjEmbedding`! -/
theorem detHeight_of_isPeriodDatum_cyclic_eigenChart
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (Φ_L : P.Φ s → (P.E s →+* L))
    (hΦ : ∀ (τ : P.Φ s) (x : P.E s), (Φ_L τ x : ℂ) = New.Φ τ x)
    {A_s : Over (Spec (of (𝓞 L)))} [New.AddObj A_s]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    {V : A_s.left.Opens} {z : P.Φ s → Γ(A_s.left, V)}
    {m : ℤ → Matrix (P.Φ s) (P.Φ s) (of L)}
    (hz : New.IsLieChart A_s (genericBase L) V z m)
    {t : (L →+* ℂ) → P.Φ s → ℂ} (ht : ∀ σ τ, t σ τ ≠ 0)
    (h_per : ∀ σ : L →+* ℂ, IsPeriodDatum A_s z σ (Matrix.diagonal (t σ)) 1)
    (h_height : faltingsHeight A_s =
      (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType)
    {v₀ : P.Φ s → Lˣ}
    (h_cyc : lieLattice A_s z = (cyclicLieLattice Φ_L).map (diagonalScale v₀).toLinearMap)
    (h_norm : eigenlineSubmodule (lieLattice A_s z) = stdEigenLattice (P.Φ s) L) :
    ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb.toRingHom τ‖ ^ 2)) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s := by
  obtain ⟨h_int, h_idx⟩ :=
    h_int_and_h_idx_of_cyclic_eigenline_normalized_base P s Φ_L hΦ h_cyc h_norm
  have hsum := ERH.MarkedCotangent.sum_avgOverComplexEmbs_eq_of_isPeriodDatum hsm hz ht h_per h_int
    (μ_emb := fun emb τ ↦ Real.log (‖t emb.toRingHom τ‖ ^ 2))
    (fun emb τ ↦ by rw [Complex.sq_norm])
  rw [hsum, h_height, h_idx]
  ring

/-- **100% RECORD-92-FREE discharge of `hμ_const` (`C/END-21`) for `t : (L →+* ℂ) → P.Φ s → ℂ`
from `g = 1` reflex-fixing cocycle equivariance of the cyclic-generator scales
`t_cyc emb τ = (emb (v₀ τ))⁻¹ * t emb.toRingHom τ`:**
ZERO `realLattice`, automatically transfers `hμ_const` from the cyclic generator to the
eigenline-normalized chart `z` via `avgOverComplexEmbs_log_sq_norm_scale_eq_of_cyclic_eigenline_normalized_base`! -/
theorem avgOverComplexEmbs_const_of_isPeriodDatum_cyclic_cocycle
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (Φ_L : P.Φ s → (P.E s →+* L))
    (hΦ : ∀ (τ : P.Φ s) (x : P.E s), (Φ_L τ x : ℂ) = New.Φ τ x)
    {t : (L →+* ℂ) → P.Φ s → ℂ} (ht : ∀ σ τ, t σ τ ≠ 0)
    {v₀ : P.Φ s → Lˣ}
    (h_norm : eigenlineSubmodule ((cyclicLieLattice Φ_L).map (diagonalScale v₀).toLinearMap) =
      stdEigenLattice (P.Φ s) L)
    (h_cocycle :
      ∀ (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ) (τ₁ τ₂ : P.Φ s),
        P.placePerm s σ hσ τ₁ = τ₂ →
        ∃ (L₁ : IntermediateField ℚ ℂ) (_ : NumberField L₁) (hLL₁ : L ≤ L₁)
          (c₁ c₂ : L₁) (q₁ q₂ : ℝ),
          c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
          q₁ * Real.log |(Algebra.norm ℚ c₁ : ℝ)| = q₂ * Real.log |(Algebra.norm ℚ c₂ : ℝ)| ∧
          ∀ emb : L₁ →ₐ[ℚ] ℂ,
            let embL : L →ₐ[ℚ] ℂ := emb.comp (IntermediateField.inclusion hLL₁)
            let embL' : L →ₐ[ℚ] ℂ := (σ.toRingHom.comp embL.toRingHom).toRatAlgHom
            Real.log (‖(embL' (v₀ τ₂ : L))⁻¹ * t embL'.toRingHom τ₂‖ ^ 2) =
              Real.log (‖(embL (v₀ τ₁ : L))⁻¹ * t embL.toRingHom τ₁‖ ^ 2) +
              q₁ * Real.log (‖emb c₁‖ ^ 2) - q₂ * Real.log (‖emb c₂‖ ^ 2))
    (τ₁ τ₂ : P.Φ s) :
    New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb.toRingHom τ₁‖ ^ 2)) =
      New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb.toRingHom τ₂‖ ^ 2)) := by
  let μ_cyc (emb : L →ₐ[ℚ] ℂ) (τ : P.Φ s) : ℝ :=
    Real.log (‖(emb (v₀ τ : L))⁻¹ * t emb.toRingHom τ‖ ^ 2)
  have hsplit (τ : P.Φ s) :
      New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖t emb.toRingHom τ‖ ^ 2)) =
        New.avgOverComplexEmbs L (fun emb ↦ μ_cyc emb τ) +
        New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb (v₀ τ : L)‖ ^ 2)) := by
    have hfun : (fun emb : L →ₐ[ℚ] ℂ ↦ Real.log (‖t emb.toRingHom τ‖ ^ 2)) =
        (fun emb ↦ μ_cyc emb τ) + fun emb ↦ Real.log (‖emb (v₀ τ : L)‖ ^ 2) := by
      ext emb
      dsimp only [μ_cyc, Pi.add_apply]
      have hv_ne : emb (v₀ τ : L) ≠ 0 := (map_ne_zero emb).2 (v₀ τ).ne_zero
      have h1 : ‖(emb (v₀ τ : L))⁻¹ * t emb.toRingHom τ‖ ^ 2 * ‖emb (v₀ τ : L)‖ ^ 2 =
          ‖t emb.toRingHom τ‖ ^ 2 := by
        rw [norm_mul, norm_inv, mul_pow, inv_pow, mul_comm (‖emb (v₀ τ : L)‖ ^ 2)⁻¹,
          mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hv_ne)), mul_one]
      rw [← Real.log_mul
        (pow_ne_zero 2 (norm_ne_zero_iff.2 (mul_ne_zero (inv_ne_zero hv_ne) (ht emb.toRingHom τ))))
        (pow_ne_zero 2 (norm_ne_zero_iff.2 hv_ne)), h1]
    rw [hfun, New.avgOverComplexEmbs_add]
  have hcyc_const : New.avgOverComplexEmbs L (fun emb ↦ μ_cyc emb τ₁) =
      New.avgOverComplexEmbs L (fun emb ↦ μ_cyc emb τ₂) :=
    ERH.MarkedCotangent.avgOverComplexEmbs_const_of_reflexFixing_left_cocycle P s μ_cyc h_cocycle τ₁ τ₂
  have hscale_const :
      New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb (v₀ τ₁ : L)‖ ^ 2)) =
        New.avgOverComplexEmbs L (fun emb ↦ Real.log (‖emb (v₀ τ₂ : L)‖ ^ 2)) :=
    avgOverComplexEmbs_log_sq_norm_scale_eq_of_cyclic_eigenline_normalized_base P s Φ_L hΦ h_norm τ₁ τ₂
  rw [hsplit τ₁, hsplit τ₂, hcyc_const, hscale_const]

/-- **100% RECORD-92-FREE model-tied stage-`s` cyclic eigen-chart datum (`StageCyclicEigenModel`):**
packages the concrete geometric objects on the stage-`s` CM model `A_s / Spec (𝓞 L)` with
per-embedding diagonal period data `IsPeriodDatum A_s z σ (Matrix.diagonal (t σ)) 1` (valid for
EVERY conjugate Weil datum at EVERY `σ`, avoiding `erh-31` Record 92's `∀ σ, (u σ).lattice = realLattice`
completely!), so that `F = L` and `μ_emb = scaleTable` are DEFINED directly from the model's own
period scales `t`, and BOTH the averaged-equality conjunct (`hμ_const`, `C/END-21`) AND the
height-sum conjunct (`hμ_det`, `C/END-22`) are **PROVED THEOREMS** (`StageCyclicEigenModel.hμ_const`,
`StageCyclicEigenModel.hμ_det`)! -/
structure StageCyclicEigenModel
    (P : New.Parameters k) (s : ℕ) (M_bot : ERH.BottomCMModelFamily P) where
  L : IntermediateField ℚ ℂ
  [instNF : NumberField L]
  Φ_L : P.Φ s → (P.E s →+* L)
  hΦ : ∀ (τ : P.Φ s) (x : P.E s), (Φ_L τ x : ℂ) = New.Φ τ x
  A_s : Over (Spec (of (𝓞 L)))
  [instAdd : New.AddObj A_s]
  dim : ℕ
  hsm : SmoothOfRelativeDimension dim A_s.hom
  V : A_s.left.Opens
  z : P.Φ s → Γ(A_s.left, V)
  m : ℤ → Matrix (P.Φ s) (P.Φ s) (of L)
  hz : New.IsLieChart A_s (genericBase L) V z m
  t : (L →+* ℂ) → P.Φ s → ℂ
  ht : ∀ σ τ, t σ τ ≠ 0
  h_per : ∀ σ : L →+* ℂ, IsPeriodDatum A_s z σ (Matrix.diagonal (t σ)) 1
  h_height : faltingsHeight A_s =
    (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType
  v₀ : P.Φ s → Lˣ
  h_cyc : lieLattice A_s z = (cyclicLieLattice Φ_L).map (diagonalScale v₀).toLinearMap
  h_norm : eigenlineSubmodule (lieLattice A_s z) = stdEigenLattice (P.Φ s) L
  h_cocycle :
    ∀ (σ : ℂ ≃+* ℂ) (hσ : P.PreservesCMType s σ) (τ₁ τ₂ : P.Φ s),
      P.placePerm s σ hσ τ₁ = τ₂ →
      ∃ (L₁ : IntermediateField ℚ ℂ) (_ : NumberField L₁) (hLL₁ : L ≤ L₁)
        (c₁ c₂ : L₁) (q₁ q₂ : ℝ),
        c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
        q₁ * Real.log |(Algebra.norm ℚ c₁ : ℝ)| = q₂ * Real.log |(Algebra.norm ℚ c₂ : ℝ)| ∧
        ∀ emb : L₁ →ₐ[ℚ] ℂ,
          let embL : L →ₐ[ℚ] ℂ := emb.comp (IntermediateField.inclusion hLL₁)
          let embL' : L →ₐ[ℚ] ℂ := (σ.toRingHom.comp embL.toRingHom).toRatAlgHom
          Real.log (‖(embL' (v₀ τ₂ : L))⁻¹ * t embL'.toRingHom τ₂‖ ^ 2) =
            Real.log (‖(embL (v₀ τ₁ : L))⁻¹ * t embL.toRingHom τ₁‖ ^ 2) +
            q₁ * Real.log (‖emb c₁‖ ^ 2) - q₂ * Real.log (‖emb c₂‖ ^ 2)

attribute [instance] StageCyclicEigenModel.instNF StageCyclicEigenModel.instAdd

/-- The canonical model-tied scale table `μ_emb emb τ = log ‖E.t emb.toRingHom τ‖²` of
`E : StageCyclicEigenModel P s M_bot`. -/
def StageCyclicEigenModel.scaleTable {P : New.Parameters k} {s : ℕ}
    {M_bot : ERH.BottomCMModelFamily P} (E : StageCyclicEigenModel P s M_bot) :
    (E.L →ₐ[ℚ] ℂ) → P.Φ s → ℝ :=
  fun emb τ ↦ Real.log (‖E.t emb.toRingHom τ‖ ^ 2)

/-- **PROVED `hμ_det` (`C/END-22`, 100% Record-92-free!) on `StageCyclicEigenModel.scaleTable`
(ZERO `h_int`, ZERO `h_idx`, ZERO `realLattice`!).** -/
theorem StageCyclicEigenModel.hμ_det {P : New.Parameters k} {s : ℕ}
    {M_bot : ERH.BottomCMModelFamily P} (E : StageCyclicEigenModel P s M_bot) :
    ∑ τ : P.Φ s, New.avgOverComplexEmbs E.L (fun emb ↦ E.scaleTable emb τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s :=
  detHeight_of_isPeriodDatum_cyclic_eigenChart P s M_bot E.Φ_L E.hΦ E.hsm E.hz E.ht E.h_per
    E.h_height E.h_cyc E.h_norm

/-- **PROVED `hμ_const` (`C/END-21`, 100% Record-92-free!) on `StageCyclicEigenModel.scaleTable`!** -/
theorem StageCyclicEigenModel.hμ_const {P : New.Parameters k} {s : ℕ}
    {M_bot : ERH.BottomCMModelFamily P} (E : StageCyclicEigenModel P s M_bot) (τ₁ τ₂ : P.Φ s) :
    New.avgOverComplexEmbs E.L (fun emb ↦ E.scaleTable emb τ₁) =
      New.avgOverComplexEmbs E.L (fun emb ↦ E.scaleTable emb τ₂) :=
  avgOverComplexEmbs_const_of_isPeriodDatum_cyclic_cocycle P s E.Φ_L E.hΦ E.ht
    (E.h_cyc ▸ E.h_norm) E.h_cocycle τ₁ τ₂

/-- **PROVED exact `-log (P.bigOmega s)` average on `StageCyclicEigenModel.scaleTable`!** -/
theorem StageCyclicEigenModel.hμ_avg {P : New.Parameters k} {s : ℕ}
    {M_bot : ERH.BottomCMModelFamily P} (E : StageCyclicEigenModel P s M_bot)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height) (τ : P.Φ s) :
    New.avgOverComplexEmbs E.L (fun emb ↦ E.scaleTable emb τ) = -Real.log (P.bigOmega s) :=
  ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
    P s M_bot hAvg E.scaleTable E.hμ_const E.hμ_det τ

end ModelConsumers

end ERH.CyclicLieLattice

end
