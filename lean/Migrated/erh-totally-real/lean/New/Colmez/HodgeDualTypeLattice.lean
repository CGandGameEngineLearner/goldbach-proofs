import New.Colmez.CMTypeLattice
import Lib.CM.Colmez.HodgeDualPeriods
import Mathlib.RingTheory.DedekindDomain.Different

/-!
# The Hodge dual of the period lattice of a CM type and a fractional ideal

For a bottom CM type `Φ` and a nonzero fractional ideal `I` of `P.F`, the period lattice
`typeIdealLattice P Φ I = Φ(I)` has, for the Hodge pairing `(Σ Im (w_σ conj z_σ)) / π`, the dual
lattice `{(2πi · conj σ(y))_σ : y ∈ I^∨}`, where `I^∨ = FractionalIdeal.dual ℤ ℚ I` is the dual
of `I` for the trace form. The reason is the identity

`⟨2πi · conj Φ(y), Φ(x)⟩ = Tr_{F/ℚ}(x y)`.

So the dual complex torus of the member `(Φ, I)` of the family is the member with the conjugate
type and the ideal `I^∨`, with its uniformisation rescaled by `2πi` (Yuan–Zhang §2.1; node P1).
-/

noncomputable section
open New NumberField Module
open scoped Classical nonZeroDivisors ComplexConjugate

namespace ERH.Colmez

/-- The real-linear map `w ↦ (2πi · conj w_i)_i` of a complex coordinate space. -/
def hodgeConj (ι : Type) : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) where
  toFun w i := 2 * Real.pi * Complex.I * conj (w i)
  map_add' w z := by
    ext i
    simp only [Pi.add_apply, map_add]
    ring
  map_smul' c w := by
    ext i
    simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, RingHom.id_apply]
    ring

@[simp] lemma hodgeConj_apply (ι : Type) (w : ι → ℂ) (i : ι) :
    hodgeConj ι w i = 2 * Real.pi * Complex.I * conj (w i) := rfl

/-- The Hodge pairing of `2πi · conj w` with `z` is twice the real part of the bilinear
product `Σ w_i z_i`. -/
lemma hodgePeriodPairing_hodgeConj (ι : Type) [Fintype ι] (w z : ι → ℂ) :
    hodgePeriodPairing ι (hodgeConj ι w) z = 2 * ∑ i, (w i * z i).re := by
  change (∑ i, (hodgeConj ι w i * conj (z i)).im) / Real.pi = _
  have h (i : ι) : (hodgeConj ι w i * conj (z i)).im = Real.pi * (2 * (w i * z i).re) := by
    rw [hodgeConj_apply]
    have : 2 * (Real.pi : ℂ) * Complex.I * conj (w i) * conj (z i) =
        ((2 * Real.pi : ℝ) : ℂ) * (Complex.I * conj (w i * z i)) := by
      push_cast
      rw [map_mul]
      ring
    rw [this, Complex.im_ofReal_mul, Complex.I_mul_im, Complex.conj_re]
    ring
  simp only [h, ← Finset.mul_sum]
  field_simp

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
variable (P : Parameters k) (Φ : P.BottomCMType)

/-- The trace of `P.F` over `ℚ` is twice the sum of the real parts over a CM type. -/
theorem two_mul_sum_type_re (t : P.F) :
    2 * ∑ σ : Φ.1, (σ.val t).re = ((Algebra.trace ℚ P.F t : ℚ) : ℝ) := by
  have htr : ((Algebra.trace ℚ P.F t : ℚ) : ℂ) = ∑ σ : P.F →ₐ[ℚ] ℂ, σ t := by
    simpa using (trace_eq_sum_embeddings (K := ℚ) (L := P.F) ℂ (x := t))
  have hcompl : ∑ σ ∈ Φ.1ᶜ, σ t = ∑ σ ∈ Φ.1, conj (σ t) := by
    refine Finset.sum_nbij' P.conjEmb P.conjEmb ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_compl] at hσ
      exact (Φ.2 (P.conjEmb σ)).mpr (by rwa [P.conjEmb_conjEmb])
    · intro σ hσ
      rw [Finset.mem_compl]
      exact (Φ.2 σ).mp hσ
    · intro σ _
      exact P.conjEmb_conjEmb σ
    · intro σ _
      exact P.conjEmb_conjEmb σ
    · intro σ _
      change σ t = conj (conj (σ t))
      rw [Complex.conj_conj]
  have hre := congrArg Complex.re htr
  rw [← Finset.sum_add_sum_compl Φ.1, hcompl, ← Finset.sum_add_distrib, Complex.re_sum] at hre
  rw [Complex.ratCast_re] at hre
  rw [hre, ← Finset.sum_coe_sort Φ.1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Complex.add_re, Complex.conj_re]
  ring

/-- **The pairing identity.** `⟨2πi · conj Φ(y), Φ(x)⟩ = Tr_{F/ℚ}(y x)`. -/
theorem hodgePeriodPairing_hodgeConj_typeEmbedding (y x : P.F) :
    hodgePeriodPairing ↥Φ.1 (hodgeConj ↥Φ.1 (typeEmbedding P Φ y)) (typeEmbedding P Φ x) =
      ((Algebra.trace ℚ P.F (y * x) : ℚ) : ℝ) := by
  rw [hodgePeriodPairing_hodgeConj, ← two_mul_sum_type_re P Φ (y * x)]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
  change (σ.val y * σ.val x).re = _
  rw [map_mul]

lemma mem_typeIdealLattice_iff (I : FractionalIdeal (𝓞 P.F)⁰ P.F) (v : Φ.val → ℂ) :
    v ∈ typeIdealLattice P Φ I ↔ ∃ x, x ∈ (I : Set P.F) ∧ typeEmbedding P Φ x = v :=
  Iff.rfl

/-- **The Hodge dual of the period lattice of `(Φ, I)`** is the image of the period lattice of
the trace dual `I^∨` under `w ↦ 2πi · conj w`. -/
theorem dualSubmodule_hodgePeriodPairing_typeIdealLattice
    (I : FractionalIdeal (𝓞 P.F)⁰ P.F) (hI : I ≠ 0) :
    (hodgePeriodPairing ↥Φ.1).dualSubmodule (typeIdealLattice P Φ I) =
      (typeIdealLattice P Φ (FractionalIdeal.dual ℤ ℚ I)).map
        ((hodgeConj ↥Φ.1).restrictScalars ℤ) := by
  have hint (q : ℝ) : q ∈ (1 : Submodule ℤ ℝ) ↔ ∃ n : ℤ, (n : ℝ) = q := by
    rw [Submodule.mem_one]
    simp
  apply le_antisymm
  · intro w hw
    rw [LinearMap.BilinForm.mem_dualSubmodule] at hw
    let Iu : (FractionalIdeal (𝓞 P.F)⁰ P.F)ˣ := Units.mk0 I hI
    let b := basisOfFractionalIdeal P.F Iu
    have hbI (i) : b i ∈ (I : Set P.F) :=
      (mem_span_basisOfFractionalIdeal (I := Iu)).mp (Submodule.subset_span ⟨i, rfl⟩)
    have hn (i) : ∃ n : ℤ, (n : ℝ) = hodgePeriodPairing ↥Φ.1 w (typeEmbedding P Φ (b i)) :=
      (hint _).mp (hw _ ((mem_typeIdealLattice_iff P Φ I _).mpr ⟨b i, hbI i, rfl⟩))
    choose n hn using hn
    let T := Algebra.traceForm ℚ P.F
    have hT : T.Nondegenerate := traceForm_nondegenerate ℚ P.F
    let d := T.dualBasis hT b
    let y : P.F := ∑ i, (n i : ℚ) • d i
    have hy (j) : Algebra.trace ℚ P.F (y * b j) = n j := by
      change T y (b j) = _
      simp only [y, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, d,
        LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hydual : y ∈ FractionalIdeal.dual ℤ ℚ I := by
      rw [FractionalIdeal.mem_dual hI]
      have key : ∀ a, a ∈ Submodule.span ℤ (Set.range b) →
          Algebra.traceForm ℚ P.F y a ∈ (algebraMap ℤ ℚ).range := by
        intro a ha'
        induction ha' using Submodule.span_induction with
        | mem a h =>
          obtain ⟨j, rfl⟩ := h
          exact ⟨n j, by rw [Algebra.traceForm_apply, hy j]; simp⟩
        | zero => exact ⟨0, by simp⟩
        | add a c _ _ ha hc =>
          obtain ⟨m, hm⟩ := ha
          obtain ⟨m', hm'⟩ := hc
          exact ⟨m + m', by rw [map_add, map_add, hm, hm']⟩
        | smul r a _ ha =>
          obtain ⟨m, hm⟩ := ha
          exact ⟨r * m, by rw [← Int.cast_smul_eq_zsmul ℚ r a, map_smul, ← hm]; simp⟩
      exact fun a ha ↦ key a ((mem_span_basisOfFractionalIdeal (I := Iu)).mpr ha)
    let f : (↥Φ.1 → ℂ) →ₗ[ℝ] ℝ :=
      hodgePeriodPairing ↥Φ.1 (w - hodgeConj ↥Φ.1 (typeEmbedding P Φ y))
    have hfb (j) : f (typeEmbedding P Φ (b j)) = 0 := by
      change hodgePeriodPairing ↥Φ.1 (w - hodgeConj ↥Φ.1 (typeEmbedding P Φ y))
        (typeEmbedding P Φ (b j)) = 0
      rw [map_sub, LinearMap.sub_apply, hodgePeriodPairing_hodgeConj_typeEmbedding, hy j, ← hn j]
      simp
    have hfI (x : P.F) (hx : x ∈ (I : Set P.F)) : f (typeEmbedding P Φ x) = 0 := by
      have key : ∀ a, a ∈ Submodule.span ℤ (Set.range b) → f (typeEmbedding P Φ a) = 0 := by
        intro a ha'
        induction ha' using Submodule.span_induction with
        | mem a h =>
          obtain ⟨j, rfl⟩ := h
          exact hfb j
        | zero => simp
        | add a c _ _ ha hc => rw [map_add, map_add, ha, hc, add_zero]
        | smul r a _ ha =>
          rw [zsmul_eq_mul, map_mul, map_intCast]
          have : ((r : ↥Φ.1 → ℂ) * typeEmbedding P Φ a) = (r : ℝ) • typeEmbedding P Φ a := by
            ext σ
            simp
          rw [this, map_smul, ha, smul_zero]
      exact key x ((mem_span_basisOfFractionalIdeal (I := Iu)).mpr hx)
    have hf : f = 0 := by
      have := typeIdealLattice_full P Φ I hI
      have htop := IsZLattice.span_top (K := ℝ) (L := typeIdealLattice P Φ I)
      apply LinearMap.ext
      intro z
      have hz : z ∈ Submodule.span ℝ (typeIdealLattice P Φ I : Set (↥Φ.1 → ℂ)) := by
        rw [htop]
        trivial
      induction hz using Submodule.span_induction with
      | mem a h =>
        obtain ⟨x, hx, rfl⟩ := (mem_typeIdealLattice_iff P Φ I a).mp h
        exact hfI x hx
      | zero => simp
      | add a c _ _ ha hc => rw [map_add, ha, hc]; simp
      | smul r a _ ha => rw [map_smul, ha]; simp
    have hw_eq : w = hodgeConj ↥Φ.1 (typeEmbedding P Φ y) := by
      have hinj := LinearMap.ker_eq_bot.mp (hodgePeriodPairing_nondegenerate ↥Φ.1).ker_eq_bot
      have h0 : hodgePeriodPairing ↥Φ.1 (w - hodgeConj ↥Φ.1 (typeEmbedding P Φ y)) =
          hodgePeriodPairing ↥Φ.1 0 := by
        rw [map_zero]
        exact hf
      exact sub_eq_zero.mp (hinj h0)
    rw [hw_eq]
    exact Submodule.mem_map.mpr ⟨typeEmbedding P Φ y,
      (mem_typeIdealLattice_iff P Φ _ _).mpr ⟨y, hydual, rfl⟩, rfl⟩
  · rintro w hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    obtain ⟨y, hy, rfl⟩ := (mem_typeIdealLattice_iff P Φ _ v).mp hv
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (mem_typeIdealLattice_iff P Φ I z).mp hz
    obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual hI).mp hy x hx
    rw [hint]
    refine ⟨m, ?_⟩
    change _ = hodgePeriodPairing ↥Φ.1 (hodgeConj ↥Φ.1 (typeEmbedding P Φ y)) (typeEmbedding P Φ x)
    rw [hodgePeriodPairing_hodgeConj_typeEmbedding, ← Algebra.traceForm_apply, ← hm]
    simp

/-! ### The dual lattice as the lattice of the conjugate type -/

/-- The complex conjugate of a bottom CM type. -/
def conjType : P.BottomCMType :=
  ⟨Φ.1.image P.conjEmb, fun σ ↦ by
    have h (τ : P.F →ₐ[ℚ] ℂ) : τ ∈ Φ.1.image P.conjEmb ↔ P.conjEmb τ ∈ Φ.1 := by
      constructor
      · intro h
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
        rwa [P.conjEmb_conjEmb]
      · intro h
        exact Finset.mem_image.2 ⟨P.conjEmb τ, h, P.conjEmb_conjEmb τ⟩
    rw [h, h, P.conjEmb_conjEmb]
    have := Φ.2 (P.conjEmb σ)
    rwa [P.conjEmb_conjEmb] at this⟩

lemma mem_conjType {τ : P.F →ₐ[ℚ] ℂ} : τ ∈ (conjType P Φ).1 ↔ P.conjEmb τ ∈ Φ.1 := by
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
    rwa [P.conjEmb_conjEmb]
  · intro h
    exact Finset.mem_image.2 ⟨P.conjEmb τ, h, P.conjEmb_conjEmb τ⟩

/-- A type and its conjugate are indexed by each other through complex conjugation. -/
def conjTypeEquiv : ↥Φ.1 ≃ ↥(conjType P Φ).1 where
  toFun σ := ⟨P.conjEmb σ.1, (mem_conjType P Φ).mpr (by rw [P.conjEmb_conjEmb]; exact σ.2)⟩
  invFun τ := ⟨P.conjEmb τ.1, (mem_conjType P Φ).mp τ.2⟩
  left_inv σ := Subtype.ext (P.conjEmb_conjEmb _)
  right_inv τ := Subtype.ext (P.conjEmb_conjEmb _)

/-- The complex-linear isomorphism from the coordinates of the conjugate type to those of the
type: reindex by conjugation and multiply by `2πi`. -/
def hodgeTwist : (↥(conjType P Φ).1 → ℂ) ≃ₗ[ℂ] (↥Φ.1 → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ (conjTypeEquiv P Φ)).trans
    (LinearEquiv.smulOfNeZero ℂ _ (2 * Real.pi * Complex.I)
      (by simp [Real.pi_ne_zero]))

lemma hodgeTwist_apply (v : ↥(conjType P Φ).1 → ℂ) (σ : ↥Φ.1) :
    hodgeTwist P Φ v σ = 2 * Real.pi * Complex.I * v (conjTypeEquiv P Φ σ) := rfl

/-- On the diagonal field, the twist of the conjugate type is `2πi · conj` of the type. -/
lemma hodgeTwist_typeEmbedding (y : P.F) :
    hodgeTwist P Φ (typeEmbedding P (conjType P Φ) y) = hodgeConj ↥Φ.1 (typeEmbedding P Φ y) := by
  ext σ
  rw [hodgeTwist_apply, hodgeConj_apply]
  rfl

/-- **The dual of the member `(Φ, I)` is the member `(conjugate type, I^∨)`.** The Hodge dual of
the period lattice of `(Φ, I)` is the period lattice of the conjugate type and the trace dual of
`I`, carried to the coordinates of `Φ` by the complex-linear isomorphism `hodgeTwist`. -/
theorem dualSubmodule_hodgePeriodPairing_typeIdealLattice_eq_conjType
    (I : FractionalIdeal (𝓞 P.F)⁰ P.F) (hI : I ≠ 0) :
    (hodgePeriodPairing ↥Φ.1).dualSubmodule (typeIdealLattice P Φ I) =
      (typeIdealLattice P (conjType P Φ) (FractionalIdeal.dual ℤ ℚ I)).map
        ((hodgeTwist P Φ).toLinearMap.restrictScalars ℤ) := by
  rw [dualSubmodule_hodgePeriodPairing_typeIdealLattice P Φ I hI]
  ext w
  constructor
  · intro hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    obtain ⟨y, hy, rfl⟩ := (mem_typeIdealLattice_iff P Φ _ v).mp hv
    exact Submodule.mem_map.mpr ⟨typeEmbedding P (conjType P Φ) y,
      (mem_typeIdealLattice_iff P _ _ _).mpr ⟨y, hy, rfl⟩, hodgeTwist_typeEmbedding P Φ y⟩
  · intro hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    obtain ⟨y, hy, rfl⟩ := (mem_typeIdealLattice_iff P _ _ v).mp hv
    exact Submodule.mem_map.mpr ⟨typeEmbedding P Φ y,
      (mem_typeIdealLattice_iff P Φ _ _).mpr ⟨y, hy, rfl⟩, (hodgeTwist_typeEmbedding P Φ y).symm⟩

end ERH.Colmez
