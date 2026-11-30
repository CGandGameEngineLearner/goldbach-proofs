import Lib.General.Algebra.FittingIdealBaseChange
import Lib.General.Algebra.FittingIdealOfModule
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Fitting ideals of transposed presentations and Pontryagin duals (Brumer–Stark Node `A8`)

This file proves the duality of Fitting ideals for finitely presented modules over commutative
Frobenius algebras and finite abelian group rings `O[G]` (Dasgupta–Kakde §3, Greither–Kurihara):

* **Ring-automorphism twisting (`TwistModule`):** for any finitely generated `R`-module `M` and
  ring equivalence `σ : R ≃+* R`, twisting the scalar action by `σ` transforms the zeroth Fitting
  ideal by `σ⁻¹`:
  `New.Selmer.fitt_twistModule : fitt R (TwistModule σ M) = (fitt R M).map σ.symm.toRingHom`.
  In particular, for an involution (`σ (σ r) = r`), `fitt R (TwistModule σ M) = (fitt R M).map σ`.
* **Square presentations and matrix transposes:**
  `New.Selmer.fitt_quotient_range_toLin'` (`fitt R ((n → R) ⧸ range A.toLin') = Ideal.span {A.det}`)
  and `New.Selmer.fitt_quotient_range_toLin'_transpose`.
* **Kernel–cokernel duality for `δ`-torsion square presentations:** for ANY commutative ring `R`,
  any non-zero-divisor `δ : R`, and any square matrix `A : Matrix n n R` whose cokernel is killed
  by `δ`, `det A` is automatically a non-zero-divisor, `A` is injective on `R^n`, and
  `New.Selmer.cokernelTransposeEquivKerQuot` gives an explicit `R`-linear isomorphism
  `((n → R) ⧸ range Aᵀ.toLin') ≃ₗ[R] ker (Aᵀ mod δ)`.
* **Frobenius `O`-algebras (`FrobeniusBasis O R`) and covariant duals:** for any commutative
  `O`-algebra `R` equipped with a finite `O`-basis, dual basis, and trace functional `tr : R →ₗ[O] O`
  with `tr (b* i * b j) = δ_{ij}`, the covariant dual `CovariantDual O d R M = Hom_O(M, O ⧸ (d))`
  of a `d`-torsion square-presented `R`-module `M ≃ₗ[R] (n → R) ⧸ range A.toLin'` is isomorphic to
  `(n → R) ⧸ range Aᵀ.toLin'` (`FrobeniusBasis.covariantDualEquivCokernelTranspose`), hence
  `FrobeniusBasis.fitt_covariantDual_eq : fitt R (CovariantDual O d R M) = fitt R M`.
* **Pontryagin dual over finite abelian group rings `MonoidAlgebra O G` (Node `A8`):**
  with the antipode involution `groupRingInv O G` (`of g ↦ of g⁻¹`) and the contragredient
  Pontryagin dual `PontryaginDual O G d M` (`(of g • φ) m = φ (of g⁻¹ • m)`),
  * `New.Selmer.fitt_pontryaginDual_eq`:
    `fitt (MonoidAlgebra O G) (PontryaginDual O G d M) = (fitt (MonoidAlgebra O G) M).map (groupRingInv O G)`
    (valid over EVERY integral domain `O`, at EVERY prime including `ℓ = 2`!);
  * `New.Selmer.fitt_pontryaginDual_sup_one_add_conj`: compatibility with the ambient minus-part
    ideal `I = Ideal.span {of c + 1}` for any involution `c ∈ G` (`c * c = 1`).
-/

noncomputable section

namespace New.Selmer

open Matrix Submodule LinearMap

/-! ### Twisting a module by a ring automorphism -/

section TwistModule

variable {R : Type} [CommRing R]

/-- A wrapper around `M` whose `R`-scalar multiplication is twisted by `σ : R ≃+* R`:
`r • ⟨x⟩ := ⟨σ r • x⟩`. Wrapped as a structure to prevent typeclass unfolding loops. -/
@[ext]
structure TwistModule (_σ : R ≃+* R) (M : Type*) where
  /-- The underlying element of `M`. -/
  val : M

namespace TwistModule

variable {σ : R ≃+* R} {M : Type*} [AddCommGroup M] [Module R M]

instance : Zero (TwistModule σ M) := ⟨⟨0⟩⟩
instance : Add (TwistModule σ M) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (TwistModule σ M) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (TwistModule σ M) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance : AddCommGroup (TwistModule σ M) where
  add_assoc a b c := TwistModule.ext (add_assoc a.val b.val c.val)
  zero_add a := TwistModule.ext (zero_add a.val)
  add_zero a := TwistModule.ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := TwistModule.ext (neg_add_cancel a.val)
  add_comm a b := TwistModule.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := TwistModule.ext (sub_eq_add_neg a.val b.val)

instance : Module R (TwistModule σ M) where
  smul r x := ⟨σ r • x.val⟩
  one_smul x := TwistModule.ext (by change σ 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul r s x := TwistModule.ext (by
    change σ (r * s) • x.val = σ r • (σ s • x.val)
    rw [map_mul, mul_smul])
  smul_zero r := TwistModule.ext (smul_zero _)
  smul_add r x y := TwistModule.ext (smul_add _ _ _)
  add_smul r s x := TwistModule.ext (by
    change σ (r + s) • x.val = σ r • x.val + σ s • x.val
    rw [map_add, add_smul])
  zero_smul x := TwistModule.ext (by change σ 0 • x.val = 0; rw [map_zero, zero_smul])

omit [Module R M] in
@[simp] lemma zero_val : (0 : TwistModule σ M).val = 0 := rfl
omit [Module R M] in
@[simp] lemma add_val (x y : TwistModule σ M) : (x + y).val = x.val + y.val := rfl
omit [Module R M] in
@[simp] lemma neg_val (x : TwistModule σ M) : (-x).val = -x.val := rfl
@[simp] lemma smul_val (r : R) (x : TwistModule σ M) : (r • x).val = σ r • x.val := rfl

/-- The underlying additive equivalence `M ≃+ TwistModule σ M`. -/
def of (σ : R ≃+* R) (M : Type*) [AddCommGroup M] : M ≃+ TwistModule σ M where
  toFun := TwistModule.mk
  invFun := TwistModule.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

omit [Module R M] in
@[simp] lemma of_apply (x : M) : (of σ M x).val = x := rfl
omit [Module R M] in
@[simp] lemma of_symm_apply (x : TwistModule σ M) : (of σ M).symm x = x.val := rfl

lemma of_smul (r : R) (x : M) : of σ M (σ r • x) = r • of σ M x := rfl

lemma of_smul_eq (r : R) (x : M) : of σ M (r • x) = σ.symm r • of σ M x :=
  TwistModule.ext (by simp)

lemma span_range_of {ι : Type} (φ : ι → M) (hφ : span R (Set.range φ) = ⊤) :
    span R (Set.range (fun i ↦ of σ M (φ i))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  rintro ⟨x⟩
  have hx : x ∈ span R (Set.range φ) := hφ ▸ mem_top
  change of σ M x ∈ span R (Set.range (fun i ↦ of σ M (φ i)))
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact subset_span ⟨i, rfl⟩
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul r y _ hy =>
    rw [of_smul_eq]
    exact smul_mem _ _ hy

instance moduleFinite [Module.Finite R M] : Module.Finite R (TwistModule σ M) := by
  obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin (R := R) (M := M)
  classical
  exact Module.Finite.of_fg_top ⟨Finset.univ.image (fun i ↦ of σ M (φ i)), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact span_range_of φ hφ⟩

end TwistModule

/-- **Twisting a module by a ring automorphism transforms its Fitting ideal by `σ⁻¹`.** -/
theorem fitt_twistModule {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (σ : R ≃+* R) :
    fitt R (TwistModule σ M) = (fitt R M).map σ.symm.toRingHom := by
  obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin (R := R) (M := M)
  have hφ' : span R (Set.range (fun i ↦ TwistModule.of σ M (φ i))) = ⊤ :=
    TwistModule.span_range_of φ hφ
  rw [fitt_eq (fun i ↦ TwistModule.of σ M (φ i)) hφ', fitt_eq φ hφ]
  have h_rel : ∀ v : Fin n → R,
      v ∈ relations R (fun i ↦ TwistModule.of σ M (φ i)) ↔ (fun i ↦ σ (v i)) ∈ relations R φ := by
    intro v
    rw [mem_relations, mem_relations]
    constructor
    · intro hv
      have h1 : (TwistModule.of σ M).symm (∑ i, v i • TwistModule.of σ M (φ i)) = 0 := by
        rw [hv, map_zero]
      rw [map_sum] at h1
      simpa only [TwistModule.of_symm_apply, TwistModule.smul_val, TwistModule.of_apply] using h1
    · intro hv
      have h1 : TwistModule.of σ M (∑ i, σ (v i) • φ i) = 0 := by
        rw [hv, map_zero]
      rw [map_sum] at h1
      simpa only [TwistModule.of_smul] using h1
  refine le_antisymm ?_ ?_
  · rw [fittingIdeal.le_iff]
    intro B hB
    let B' : Matrix (Fin n) (Fin n) R := B.map σ
    have hB' : ∀ i, B' i ∈ relations R φ := fun i ↦ (h_rel (B i)).1 (hB i)
    have hdet : σ.symm B'.det = B.det := by
      change σ.symm (σ.toRingHom.mapMatrix B).det = B.det
      rw [← RingHom.map_det]
      exact σ.symm_apply_apply B.det
    rw [← hdet]
    exact Ideal.mem_map_of_mem σ.symm.toRingHom (fittingIdeal.det_mem hB')
  · rw [Ideal.map_le_iff_le_comap, fittingIdeal.le_iff]
    intro B hB
    rw [Ideal.mem_comap]
    let B' : Matrix (Fin n) (Fin n) R := B.map σ.symm
    have hB' : ∀ i, B' i ∈ relations R (fun j ↦ TwistModule.of σ M (φ j)) := by
      intro i
      rw [h_rel]
      have h_eq : (fun j ↦ σ (B' i j)) = B i := by
        ext j
        simp [B']
      rw [h_eq]
      exact hB i
    have hdet : σ.symm.toRingHom B.det = B'.det := by
      change σ.symm.toRingHom B.det = (σ.symm.toRingHom.mapMatrix B).det
      rw [RingHom.map_det]
    rw [hdet]
    exact fittingIdeal.det_mem hB'

/-- When `σ : R ≃+* R` is an involution (`σ (σ r) = r`), twisting a module by `σ` transforms its
Fitting ideal by `σ`. -/
theorem fitt_twistModule_involutive {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (σ : R ≃+* R) (hσ : Function.Involutive σ) :
    fitt R (TwistModule σ M) = (fitt R M).map σ.toRingHom := by
  have hsymm : σ.symm.toRingHom = σ.toRingHom := by
    ext r
    exact σ.symm_apply_eq.2 (hσ r).symm
  rw [fitt_twistModule σ, hsymm]

end TwistModule

/-! ### Square presentations and matrix transposes -/

section SquarePresentation

variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]

/-- The range of `Matrix.toLin' A` is the `R`-span of the columns of `A` (the rows of `Aᵀ`). -/
lemma range_toLin'_eq_span_cols (A : Matrix n n R) :
    LinearMap.range A.toLin' = span R (Set.range fun j : n ↦ Aᵀ j) := by
  ext v
  simp only [LinearMap.mem_range, toLin'_apply, mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w, funext fun i ↦ ?_⟩
    simp [mulVec, dotProduct, mul_comm]
  · rintro ⟨w, rfl⟩
    refine ⟨w, funext fun i ↦ ?_⟩
    simp [mulVec, dotProduct, mul_comm]

/-- **Fitting ideal of a square-presented cokernel `(n → R) ⧸ range A.toLin'`.** -/
theorem fitt_quotient_range_toLin' (A : Matrix n n R) :
    fitt R ((n → R) ⧸ LinearMap.range A.toLin') = Ideal.span {A.det} := by
  let φ : n → (n → R) ⧸ LinearMap.range A.toLin' :=
    fun j ↦ Submodule.Quotient.mk (Pi.single j (1 : R))
  have hmk_eq (v : n → R) : ∑ j : n, v j • φ j = Submodule.Quotient.mk v := by
    have hv : v = ∑ j : n, v j • Pi.single j (1 : R) := by
      ext i
      simp [Pi.single_apply]
    conv_rhs => rw [hv]
    change ∑ j : n, v j • (Submodule.mkQ (LinearMap.range A.toLin')) (Pi.single j 1) =
      (Submodule.mkQ (LinearMap.range A.toLin')) (∑ j : n, v j • Pi.single j 1)
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
  have hφ : span R (Set.range φ) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← hmk_eq v]
    exact sum_mem fun j _ ↦ smul_mem _ _ (subset_span ⟨j, rfl⟩)
  have hrel : relations R φ = span R (Set.range fun j : n ↦ Aᵀ j) := by
    rw [← range_toLin'_eq_span_cols]
    ext v
    rw [mem_relations, hmk_eq v, Submodule.Quotient.mk_eq_zero]
  rw [fitt_eq_span_det φ hφ Aᵀ hrel, det_transpose]

/-- The cokernels of a square matrix and of its transpose have the same Fitting ideal. -/
theorem fitt_quotient_range_toLin'_transpose (A : Matrix n n R) :
    fitt R ((n → R) ⧸ LinearMap.range Aᵀ.toLin') =
      fitt R ((n → R) ⧸ LinearMap.range A.toLin') := by
  rw [fitt_quotient_range_toLin', fitt_quotient_range_toLin', det_transpose]

/-- Twisting the cokernel of `A` by `σ : R ≃+* R` gives the cokernel of `A.map σ.symm`. -/
def twistCokernelEquiv (A : Matrix n n R) (σ : R ≃+* R) :
    TwistModule σ ((n → R) ⧸ LinearMap.range A.toLin') ≃ₗ[R]
      ((n → R) ⧸ LinearMap.range (A.map σ.symm).toLin') := by
  let f : (n → R) →ₗ[R] TwistModule σ ((n → R) ⧸ LinearMap.range A.toLin') :=
    { toFun := fun v ↦ ⟨Submodule.Quotient.mk (fun i ↦ σ (v i))⟩
      map_add' := fun u v ↦ TwistModule.ext <| by
        change Submodule.Quotient.mk (fun i ↦ σ (u i + v i)) =
          Submodule.Quotient.mk (fun i ↦ σ (u i)) + Submodule.Quotient.mk (fun i ↦ σ (v i))
        rw [← Submodule.Quotient.mk_add]
        congr 1; ext i; exact map_add σ (u i) (v i)
      map_smul' := fun r v ↦ TwistModule.ext <| by
        change Submodule.Quotient.mk (fun i ↦ σ (r * v i)) =
          σ r • Submodule.Quotient.mk (fun i ↦ σ (v i))
        rw [← Submodule.Quotient.mk_smul]
        congr 1; ext i; exact map_mul σ r (v i) }
  have hf_surj : Function.Surjective f := by
    intro y
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ y.val
    refine ⟨fun i ↦ σ.symm (v i), TwistModule.ext ?_⟩
    change Submodule.Quotient.mk (fun i ↦ σ (σ.symm (v i))) = y.val
    simpa only [RingEquiv.apply_symm_apply] using hv
  have hf_ker : LinearMap.ker f = LinearMap.range (A.map σ.symm).toLin' := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change (⟨Submodule.Quotient.mk (fun i ↦ σ (v i))⟩ : TwistModule σ _) = 0 ↔ _
    rw [TwistModule.ext_iff, TwistModule.zero_val, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun j ↦ σ.symm (w j), funext fun i ↦ ?_⟩
      have hi : (A *ᵥ w) i = σ (v i) := by simpa only [toLin'_apply] using congrFun hw i
      have h1 : σ.symm ((A *ᵥ w) i) = v i := by
        rw [hi, σ.symm_apply_apply]
      rw [← h1]
      simp [mulVec, dotProduct, map_sum]
    · rintro ⟨w, hw⟩
      refine ⟨fun j ↦ σ (w j), funext fun i ↦ ?_⟩
      have hi : ((A.map σ.symm) *ᵥ w) i = v i := by simpa only [toLin'_apply] using congrFun hw i
      rw [← hi]
      simp [mulVec, dotProduct, map_sum]
  exact (LinearMap.quotKerEquivOfSurjective f hf_surj).symm.trans
    (Submodule.quotEquivOfEq _ _ hf_ker)

end SquarePresentation

/-! ### Kernel–cokernel duality for `δ`-torsion square presentations -/

section MatrixDuality

variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]

/-- If `δ • v ∈ range A.toLin'` for all `v`, then there exists `B` with `A * B = δ • 1`. -/
lemma exists_right_mul_eq_smul_one (A : Matrix n n R) (δ : R)
    (h_ann : ∀ v : n → R, δ • v ∈ LinearMap.range A.toLin') :
    ∃ B : Matrix n n R, A * B = δ • (1 : Matrix n n R) := by
  choose col hcol using fun j : n ↦ h_ann (Pi.single j 1)
  refine ⟨Matrix.of fun i j ↦ col j i, ?_⟩
  ext i j
  have hij := congrFun (hcol j) i
  simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using hij

/-- If `δ` is a non-zero-divisor in `R` and kills the cokernel of `A`, then `det A` is a
non-zero-divisor in `R`. -/
theorem det_nonZeroDivisor_of_smul_mem_range (A : Matrix n n R) (δ : R)
    (hδ : ∀ r : R, δ * r = 0 → r = 0)
    (h_ann : ∀ v : n → R, δ • v ∈ LinearMap.range A.toLin') :
    ∀ r : R, A.det * r = 0 → r = 0 := by
  obtain ⟨B, hAB⟩ := exists_right_mul_eq_smul_one A δ h_ann
  have hdet : A.det * B.det = δ ^ Fintype.card n := by
    rw [← det_mul, hAB, Matrix.det_smul, det_one, mul_one]
  have hpow : ∀ (k : ℕ) (r : R), δ ^ k * r = 0 → r = 0 := by
    intro k
    induction k with
    | zero => intro r hr; simpa using hr
    | succ k ih =>
      intro r hr
      apply ih
      apply hδ
      rw [← mul_assoc, mul_comm δ (δ ^ k), ← pow_succ]
      exact hr
  intro r hr
  apply hpow (Fintype.card n)
  rw [← hdet, mul_assoc, mul_comm B.det r, ← mul_assoc, hr, zero_mul]

/-- If `δ` is a non-zero-divisor in `R` and kills the cokernel of `A`, then `A.toLin'` is
injective and admits a two-sided complementary matrix `B` with `A * B = δ • 1 = B * A`. -/
theorem exists_twoSided_mul_eq_smul_one (A : Matrix n n R) (δ : R)
    (hδ : ∀ r : R, δ * r = 0 → r = 0)
    (h_ann : ∀ v : n → R, δ • v ∈ LinearMap.range A.toLin') :
    ∃ B : Matrix n n R, A * B = δ • (1 : Matrix n n R) ∧ B * A = δ • (1 : Matrix n n R) := by
  obtain ⟨B, hAB⟩ := exists_right_mul_eq_smul_one A δ h_ann
  have hdet_reg := det_nonZeroDivisor_of_smul_mem_range A δ hδ h_ann
  have hinj : Function.Injective A.toLin' := by
    intro u v huv
    have h0 : A *ᵥ (u - v) = 0 := by
      change A.toLin' (u - v) = 0
      rw [map_sub, huv, sub_self]
    have hadj : A.det • (u - v) = 0 := by
      have h1 := congrArg (A.adjugate *ᵥ ·) h0
      rw [mulVec_mulVec, adjugate_mul, mulVec_zero, smul_mulVec, one_mulVec] at h1
      exact h1
    ext i
    have hi : A.det * (u i - v i) = 0 := congrFun hadj i
    exact sub_eq_zero.1 (hdet_reg _ hi)
  refine ⟨B, hAB, ?_⟩
  ext i j
  have hcol : (B * A) *ᵥ Pi.single j (1 : R) = (δ • (1 : Matrix n n R)) *ᵥ Pi.single j (1 : R) := by
    apply hinj
    change A *ᵥ ((B * A) *ᵥ Pi.single j 1) = A *ᵥ ((δ • (1 : Matrix n n R)) *ᵥ Pi.single j 1)
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hAB, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_one]
  simpa [mulVec_single, Matrix.col_apply] using congrFun hcol i

/-- **Kernel–cokernel duality for square matrices.** For any commutative ring `R`, any
non-zero-divisor `δ : R`, and any square matrix `A : Matrix n n R` whose cokernel is killed by
`δ`, the transposed cokernel `(n → R) ⧸ range Aᵀ.toLin'` is canonically `R`-linearly isomorphic to
the kernel of `Aᵀ mod δ` on `(n → R ⧸ Ideal.span {δ})`. -/
def cokernelTransposeEquivKerQuot (A : Matrix n n R) (δ : R)
    (hδ : ∀ r : R, δ * r = 0 → r = 0)
    (h_ann : ∀ v : n → R, δ • v ∈ LinearMap.range A.toLin') :
    ((n → R) ⧸ LinearMap.range Aᵀ.toLin') ≃ₗ[R]
      LinearMap.ker (Aᵀ.map (Ideal.Quotient.mk (Ideal.span {δ}))).toLin' := by
  let I : Ideal R := Ideal.span {δ}
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  let hBex := exists_twoSided_mul_eq_smul_one A δ hδ h_ann
  let B : Matrix n n R := hBex.choose
  have hAB : A * B = δ • (1 : Matrix n n R) := hBex.choose_spec.1
  have hBA : B * A = δ • (1 : Matrix n n R) := hBex.choose_spec.2
  have hABT : Bᵀ * Aᵀ = δ • (1 : Matrix n n R) := by
    rw [← transpose_mul, hAB, transpose_smul, transpose_one]
  have hBAT : Aᵀ * Bᵀ = δ • (1 : Matrix n n R) := by
    rw [← transpose_mul, hBA, transpose_smul, transpose_one]
  have hmap_mulVec (M : Matrix n n R) (u : n → R) :
      (M.map q) *ᵥ (fun j ↦ q (u j)) = fun i ↦ q ((M *ᵥ u) i) := by
    ext i
    simp [mulVec, dotProduct, map_sum]
  let Φ : (n → R) →ₗ[R] LinearMap.ker (Aᵀ.map q).toLin' :=
    { toFun := fun u ↦ ⟨fun i ↦ q ((Bᵀ *ᵥ u) i), by
        rw [LinearMap.mem_ker, toLin'_apply, hmap_mulVec, mulVec_mulVec, hBAT]
        ext i
        simp only [smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.mem_span_singleton.2 ⟨u i, rfl⟩)⟩
      map_add' := fun u v ↦ Subtype.ext <| funext fun i ↦ by
        simp [mulVec_add, map_add]
      map_smul' := fun r u ↦ Subtype.ext <| funext fun i ↦ by
        simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul]
        rfl }
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨w', hw'⟩
    choose w hw using fun i ↦ Ideal.Quotient.mk_surjective (w' i)
    have hAw_zero : ∀ i, q ((Aᵀ *ᵥ w) i) = 0 := by
      have h1 : (Aᵀ.map q) *ᵥ w' = 0 := hw'
      have hw_eq : w' = fun j ↦ q (w j) := funext fun j ↦ (hw j).symm
      rw [hw_eq, hmap_mulVec] at h1
      exact fun i ↦ congrFun h1 i
    have hAw_mem : ∀ i, (Aᵀ *ᵥ w) i ∈ I := fun i ↦ Ideal.Quotient.eq_zero_iff_mem.1 (hAw_zero i)
    choose u hu using fun i ↦ Ideal.mem_span_singleton.1 (hAw_mem i)
    have hAw_eq : Aᵀ *ᵥ w = δ • u := funext hu
    have hBw_eq : w = Bᵀ *ᵥ u := by
      have h1 : δ • w = δ • (Bᵀ *ᵥ u) := by
        calc δ • w = (δ • (1 : Matrix n n R)) *ᵥ w := by simp [smul_mulVec]
          _ = (Bᵀ * Aᵀ) *ᵥ w := by rw [hABT]
          _ = Bᵀ *ᵥ (Aᵀ *ᵥ w) := by rw [mulVec_mulVec]
          _ = Bᵀ *ᵥ (δ • u) := by rw [hAw_eq]
          _ = δ • (Bᵀ *ᵥ u) := by rw [mulVec_smul]
      ext i
      have hi : δ * (w i - (Bᵀ *ᵥ u) i) = 0 := by
        rw [mul_sub]
        exact sub_eq_zero.2 (congrFun h1 i)
      exact sub_eq_zero.1 (hδ _ hi)
    refine ⟨u, Subtype.ext <| funext fun i ↦ ?_⟩
    change q ((Bᵀ *ᵥ u) i) = w' i
    rw [← hBw_eq, hw i]
  have hΦ_ker : LinearMap.ker Φ = LinearMap.range Aᵀ.toLin' := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hu
      have hBu_zero : ∀ i, q ((Bᵀ *ᵥ u) i) = 0 := fun i ↦
        congrFun (congrArg Subtype.val hu) i
      choose z hz using fun i ↦ Ideal.mem_span_singleton.1
        (Ideal.Quotient.eq_zero_iff_mem.1 (hBu_zero i))
      have hBu_eq : Bᵀ *ᵥ u = δ • z := funext hz
      refine ⟨z, ?_⟩
      have h1 : δ • u = δ • (Aᵀ *ᵥ z) := by
        calc δ • u = (δ • (1 : Matrix n n R)) *ᵥ u := by simp [smul_mulVec]
          _ = (Aᵀ * Bᵀ) *ᵥ u := by rw [hBAT]
          _ = Aᵀ *ᵥ (Bᵀ *ᵥ u) := by rw [mulVec_mulVec]
          _ = Aᵀ *ᵥ (δ • z) := by rw [hBu_eq]
          _ = δ • (Aᵀ *ᵥ z) := by rw [mulVec_smul]
      ext i
      have hi : δ * ((Aᵀ *ᵥ z) i - u i) = 0 := by
        rw [mul_sub]
        exact sub_eq_zero.2 (congrFun h1 i).symm
      exact sub_eq_zero.1 (hδ _ hi)
    · rintro ⟨z, rfl⟩
      apply Subtype.ext
      ext i
      change q ((Bᵀ *ᵥ (Aᵀ *ᵥ z)) i) = 0
      rw [mulVec_mulVec, hABT]
      simp only [smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨z i, rfl⟩)
  exact (Submodule.quotEquivOfEq _ _ hΦ_ker.symm).trans
    (LinearMap.quotKerEquivOfSurjective Φ hΦ_surj)

end MatrixDuality

/-! ### Frobenius `O`-algebras and covariant duals -/

section FrobeniusAlgebra

variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R]

/-- A finite Frobenius `O`-basis of a commutative `O`-algebra `R`: an `O`-basis `b`, a dual family
`dual`, and an `O`-linear trace `tr : R →ₗ[O] O` satisfying `tr (dual i * b j) = δ_{ij}`. -/
structure FrobeniusBasis (O R : Type) [CommRing O] [CommRing R] [Algebra O R] where
  /-- Index type of the finite `O`-basis. -/
  κ : Type
  [fintypeκ : Fintype κ]
  [decEqκ : DecidableEq κ]
  /-- The `O`-linear trace functional `R →ₗ[O] O`. -/
  tr : R →ₗ[O] O
  /-- Finite `O`-basis of `R`. -/
  b : Module.Basis κ O R
  /-- Dual basis with respect to `(x, y) ↦ tr (x * y)`. -/
  dual : κ → R
  /-- Orthogonality `tr (dual i * b j) = δ_{ij}`. -/
  tr_mul_eq : ∀ i j, tr (dual i * b j) = if i = j then 1 else 0

attribute [instance] FrobeniusBasis.fintypeκ FrobeniusBasis.decEqκ

/-- The covariant `O`-linear dual `Hom_O(M, O ⧸ (d))` of an `R`-module `M`, with `R` acting by
`(r • f) m = f (r • m)`. Wrapped as a structure to prevent typeclass unfolding loops. -/
@[ext, nolint unusedArguments]
structure CovariantDual (O : Type) [CommRing O] (d : O) (R : Type) [CommRing R] [Algebra O R]
    (M : Type*) [AddCommGroup M] [Module O M] [Module R M] [IsScalarTower O R M] where
  /-- The underlying `O`-linear functional `M →ₗ[O] O ⧸ (d)`. -/
  toLin : M →ₗ[O] (O ⧸ Ideal.span ({d} : Set O))

namespace CovariantDual

variable (d : O) {M : Type*} [AddCommGroup M] [Module O M] [Module R M] [IsScalarTower O R M]

instance : Zero (CovariantDual O d R M) := ⟨⟨0⟩⟩
instance : Add (CovariantDual O d R M) := ⟨fun f g ↦ ⟨f.toLin + g.toLin⟩⟩
instance : Neg (CovariantDual O d R M) := ⟨fun f ↦ ⟨-f.toLin⟩⟩
instance : Sub (CovariantDual O d R M) := ⟨fun f g ↦ ⟨f.toLin - g.toLin⟩⟩

instance : AddCommGroup (CovariantDual O d R M) where
  add_assoc a b c := CovariantDual.ext (add_assoc a.toLin b.toLin c.toLin)
  zero_add a := CovariantDual.ext (zero_add a.toLin)
  add_zero a := CovariantDual.ext (add_zero a.toLin)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := CovariantDual.ext (neg_add_cancel a.toLin)
  add_comm a b := CovariantDual.ext (add_comm a.toLin b.toLin)
  sub_eq_add_neg a b := CovariantDual.ext (sub_eq_add_neg a.toLin b.toLin)

instance : Module R (CovariantDual O d R M) where
  smul r f :=
    ⟨{ toFun := fun m ↦ f.toLin (r • m)
       map_add' := fun x y ↦ by rw [smul_add, map_add]
       map_smul' := fun c x ↦ by
         rw [smul_comm, map_smul]
         rfl }⟩
  one_smul f := CovariantDual.ext <| LinearMap.ext fun m ↦ by
    change f.toLin ((1 : R) • m) = f.toLin m
    rw [one_smul]
  mul_smul r s f := CovariantDual.ext <| LinearMap.ext fun m ↦ by
    change f.toLin ((r * s) • m) = f.toLin (s • r • m)
    rw [mul_comm, mul_smul]
  smul_zero r := CovariantDual.ext <| LinearMap.ext fun m ↦ rfl
  smul_add r f g := CovariantDual.ext <| LinearMap.ext fun m ↦ rfl
  add_smul r s f := CovariantDual.ext <| LinearMap.ext fun m ↦ by
    change f.toLin ((r + s) • m) = f.toLin (r • m) + f.toLin (s • m)
    rw [add_smul, map_add]
  zero_smul f := CovariantDual.ext <| LinearMap.ext fun m ↦ by
    change f.toLin ((0 : R) • m) = 0
    rw [zero_smul, map_zero]

@[simp] lemma zero_toLin : (0 : CovariantDual O d R M).toLin = 0 := rfl
@[simp] lemma add_toLin (f g : CovariantDual O d R M) : (f + g).toLin = f.toLin + g.toLin := rfl
@[simp] lemma smul_toLin_apply (r : R) (f : CovariantDual O d R M) (m : M) :
    (r • f).toLin m = f.toLin (r • m) := rfl

/-- An `R`-linear equivalence `M ≃ₗ[R] M'` induces an `R`-linear equivalence on covariant duals. -/
def congr {M' : Type*} [AddCommGroup M'] [Module O M'] [Module R M'] [IsScalarTower O R M']
    (e : M ≃ₗ[R] M') : CovariantDual O d R M ≃ₗ[R] CovariantDual O d R M' where
  toFun f := ⟨f.toLin.comp (e.symm.toLinearMap.restrictScalars O)⟩
  invFun g := ⟨g.toLin.comp (e.toLinearMap.restrictScalars O)⟩
  left_inv f := CovariantDual.ext <| LinearMap.ext fun m ↦ by simp
  right_inv g := CovariantDual.ext <| LinearMap.ext fun m ↦ by simp
  map_add' f g := CovariantDual.ext <| LinearMap.ext fun m ↦ rfl
  map_smul' r f := CovariantDual.ext <| LinearMap.ext fun m ↦ by
    change f.toLin (r • e.symm m) = f.toLin (e.symm (r • m))
    rw [e.symm.map_smul]

end CovariantDual

namespace FrobeniusBasis

/-- Every nonzero `d : O` in an integral domain `O` maps to a non-zero-divisor in any `O`-algebra
admitting a `FrobeniusBasis O R`. -/
lemma algebraMap_nonZeroDivisor [IsDomain O] (F : FrobeniusBasis O R) {d : O} (hd : d ≠ 0) :
    ∀ r : R, algebraMap O R d * r = 0 → r = 0 := by
  intro r hr
  apply F.b.repr.injective
  ext i
  rw [map_zero]
  have h1 : F.b.repr (d • r) = 0 := by
    rw [Algebra.smul_def, hr, map_zero]
  rw [map_smul] at h1
  have hi : d * F.b.repr r i = 0 := congrFun (congrArg DFunLike.coe h1) i
  exact (mul_eq_zero.1 hi).resolve_left hd

/-- A `FrobeniusBasis O R` identifies `R ⧸ (d)` with `CovariantDual O d R R` as `R`-modules. -/
def quotEquivLinearMap (F : FrobeniusBasis O R) (d : O) :
    (R ⧸ Ideal.span ({algebraMap O R d} : Set R)) ≃ₗ[R]
      CovariantDual O d R R := by
  let qO : O →+* O ⧸ Ideal.span ({d} : Set O) := Ideal.Quotient.mk _
  let ψ : R →ₗ[R] CovariantDual O d R R :=
    { toFun := fun r ↦
        ⟨{ toFun := fun x ↦ qO (F.tr (r * x))
           map_add' := fun x y ↦ by rw [mul_add, map_add, map_add]
           map_smul' := fun c x ↦ by
             rw [mul_smul_comm, map_smul]
             change qO (c * F.tr (r * x)) = c • qO (F.tr (r * x))
             rw [map_mul]
             rfl }⟩
      map_add' := fun r s ↦ CovariantDual.ext <| LinearMap.ext fun x ↦ by
        change qO (F.tr ((r + s) * x)) = qO (F.tr (r * x)) + qO (F.tr (s * x))
        rw [add_mul, map_add, map_add]
      map_smul' := fun s r ↦ CovariantDual.ext <| LinearMap.ext fun x ↦ by
        change qO (F.tr ((s * r) * x)) = qO (F.tr (r * (s * x)))
        ring_nf }
  have hψ_surj : Function.Surjective ψ := by
    intro f
    choose c hc using fun j : F.κ ↦ Ideal.Quotient.mk_surjective (f.toLin (F.b j))
    refine ⟨∑ j : F.κ, c j • F.dual j, CovariantDual.ext <| F.b.ext fun k ↦ ?_⟩
    change qO (F.tr ((∑ j : F.κ, c j • F.dual j) * F.b k)) = f.toLin (F.b k)
    rw [Finset.sum_mul, map_sum]
    have hsum : ∑ j : F.κ, F.tr ((c j • F.dual j) * F.b k) = c k := by
      rw [Finset.sum_eq_single k]
      · rw [smul_mul_assoc, map_smul, F.tr_mul_eq k k, ite_eq_left rfl, smul_eq_mul, mul_one]
      · intro j _ hjk
        rw [smul_mul_assoc, map_smul, F.tr_mul_eq j k, ite_eq_right hjk, smul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    rw [hsum]
    exact hc k
  have hψ_ker : LinearMap.ker ψ = Ideal.span ({algebraMap O R d} : Set R) := by
    ext r
    rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hr
      have htr_mem : ∀ j : F.κ, F.b.repr r j ∈ Ideal.span ({d} : Set O) := by
        intro j
        have h0 : qO (F.tr (r * F.dual j)) = 0 :=
          congrArg (fun f : CovariantDual O d R R ↦ f.toLin (F.dual j)) hr
        have h_coeff : F.tr (r * F.dual j) = F.b.repr r j := by
          conv_lhs => rw [← F.b.sum_repr r]
          rw [Finset.sum_mul, map_sum, Finset.sum_eq_single j]
          · rw [smul_mul_assoc, mul_comm (F.b j), map_smul, F.tr_mul_eq j j, ite_eq_left rfl,
              smul_eq_mul, mul_one]
          · intro i _ hij
            rw [smul_mul_assoc, mul_comm (F.b i), map_smul, F.tr_mul_eq j i,
              ite_eq_right hij.symm, smul_zero]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        rw [← h_coeff]
        exact Ideal.Quotient.eq_zero_iff_mem.1 h0
      choose a ha using fun j : F.κ ↦ Ideal.mem_span_singleton.1 (htr_mem j)
      refine ⟨∑ j : F.κ, a j • F.b j, ?_⟩
      rw [← F.b.sum_repr r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ha j, mul_smul, ← Algebra.smul_def, Algebra.smul_def, mul_smul_comm, ← Algebra.smul_def]
    · rintro ⟨s, rfl⟩
      refine CovariantDual.ext <| LinearMap.ext fun x ↦ ?_
      change qO (F.tr (algebraMap O R d * s * x)) = 0
      rw [mul_assoc, ← Algebra.smul_def, map_smul]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨F.tr (s * x), rfl⟩)
  exact (Submodule.quotEquivOfEq _ _ hψ_ker.symm).trans
    (LinearMap.quotKerEquivOfSurjective ψ hψ_surj)

/-- For a Frobenius `O`-algebra `R` and any square matrix `A : Matrix n n R`, the covariant dual
`CovariantDual O d R ((n → R) ⧸ range A.toLin')` is canonically `R`-linearly isomorphic to
`ker (Aᵀ mod d)` on `(n → R ⧸ (d))`. -/
def covariantDualEquivKerQuot {n : Type} [Fintype n] [DecidableEq n]
    (F : FrobeniusBasis O R) (d : O) (A : Matrix n n R) :
    CovariantDual O d R ((n → R) ⧸ LinearMap.range A.toLin') ≃ₗ[R]
      LinearMap.ker (Aᵀ.map (Ideal.Quotient.mk (Ideal.span {algebraMap O R d}))).toLin' := by
  let qO : O →+* O ⧸ Ideal.span ({d} : Set O) := Ideal.Quotient.mk _
  let qR : R →+* R ⧸ Ideal.span ({algebraMap O R d} : Set R) := Ideal.Quotient.mk _
  let e := F.quotEquivLinearMap d
  have he_apply (r x : R) : (e (qR r)).toLin x = qO (F.tr (r * x)) := rfl
  let eval : (n → R ⧸ Ideal.span ({algebraMap O R d} : Set R)) →ₗ[R]
      CovariantDual O d R (n → R) :=
    { toFun := fun w' ↦
        ⟨{ toFun := fun v ↦ ∑ i : n, (e (w' i)).toLin (v i)
           map_add' := fun u v ↦ by simp [map_add, Finset.sum_add_distrib]
           map_smul' := fun c v ↦ by simp [map_smul, Finset.smul_sum] }⟩
      map_add' := fun u v ↦ CovariantDual.ext <| LinearMap.ext fun x ↦ by
        change ∑ i : n, (e (u i + v i)).toLin (x i) =
          (∑ i : n, (e (u i)).toLin (x i)) + ∑ i : n, (e (v i)).toLin (x i)
        simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun r w' ↦ CovariantDual.ext <| LinearMap.ext fun x ↦ by
        change ∑ i : n, (e (r • w' i)).toLin (x i) = ∑ i : n, (e (w' i)).toLin (r * x i)
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, CovariantDual.smul_toLin_apply, smul_eq_mul] }
  have heval_bijective : Function.Bijective eval := by
    constructor
    · intro u v huv
      ext i
      apply e.injective
      refine CovariantDual.ext <| LinearMap.ext fun x ↦ ?_
      have h1 := congrArg (fun f : CovariantDual O d R (n → R) ↦ f.toLin (Pi.single i x)) huv
      have hsum (w' : n → R ⧸ Ideal.span ({algebraMap O R d} : Set R)) :
          (eval w').toLin (Pi.single i x) = (e (w' i)).toLin x := by
        change ∑ j : n, (e (w' j)).toLin ((Pi.single (M := fun _ : n ↦ R) i x) j) = (e (w' i)).toLin x
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Pi.single_eq_of_ne hji]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hsum u, hsum v] at h1
      exact h1
    · intro f
      refine ⟨fun i ↦ e.symm
        ⟨{ toFun := fun x ↦ f.toLin (Pi.single i x)
           map_add' := fun x y ↦ by rw [Pi.single_add, map_add]
           map_smul' := fun c x ↦ by rw [Pi.single_smul, map_smul]; rfl }⟩,
        CovariantDual.ext <| LinearMap.ext fun v ↦ ?_⟩
      have hv : v = ∑ i : n, Pi.single i (v i) := by
        ext j
        simp [Pi.single_apply]
      conv_rhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (e (e.symm _)).toLin (v i) = f.toLin (Pi.single i (v i))
      rw [e.apply_symm_apply]
      rfl
  have hvan_iff (w' : n → R ⧸ Ideal.span ({algebraMap O R d} : Set R)) :
      (∀ u : n → R, (eval w').toLin (A *ᵥ u) = 0) ↔ w' ∈ LinearMap.ker (Aᵀ.map qR).toLin' := by
    choose w hw using fun i : n ↦ Ideal.Quotient.mk_surjective (w' i)
    have hw_eq : w' = fun i ↦ qR (w i) := funext fun i ↦ (hw i).symm
    have heval_A (u : n → R) :
        (eval w').toLin (A *ᵥ u) = ∑ j : n, (e (qR ((Aᵀ *ᵥ w) j))).toLin (u j) := by
      change ∑ i : n, (e (w' i)).toLin ((A *ᵥ u) i) = _
      simp_rw [hw_eq, he_apply, mulVec, dotProduct]
      calc ∑ i : n, qO (F.tr (w i * ∑ j : n, A i j * u j))
          = ∑ i : n, ∑ j : n, qO (F.tr (w i * (A i j * u j))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, map_sum, map_sum]
        _ = ∑ j : n, ∑ i : n, qO (F.tr (A i j * w i * u j)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            ring_nf
        _ = ∑ j : n, qO (F.tr ((∑ i : n, Aᵀ j i * w i) * u j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, map_sum, map_sum]
            rfl
    have hmap_AT : (Aᵀ.map qR) *ᵥ w' = fun j ↦ qR ((Aᵀ *ᵥ w) j) := by
      ext j
      rw [hw_eq]
      simp [mulVec, dotProduct, map_sum]
    rw [LinearMap.mem_ker, toLin'_apply, hmap_AT]
    constructor
    · intro h
      ext j
      apply e.injective
      change e (qR ((Aᵀ *ᵥ w) j)) = e 0
      rw [map_zero]
      refine CovariantDual.ext <| LinearMap.ext fun x ↦ ?_
      have h1 := h (Pi.single j x)
      rw [heval_A, Finset.sum_eq_single j] at h1
      · simpa using h1
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · intro h u
      rw [heval_A]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [congrFun h j, Pi.zero_apply, map_zero]
      rfl
  let evalEquiv := Equiv.ofBijective eval heval_bijective
  have heval_symm (z : CovariantDual O d R (n → R)) : eval (evalEquiv.symm z) = z :=
    evalEquiv.apply_symm_apply z
  let toKer : CovariantDual O d R ((n → R) ⧸ LinearMap.range A.toLin') →ₗ[R]
      LinearMap.ker (Aᵀ.map qR).toLin' :=
    { toFun := fun f ↦
        let w' := evalEquiv.symm
          ⟨f.toLin.comp ((Submodule.mkQ (LinearMap.range A.toLin')).restrictScalars O)⟩
        ⟨w', (hvan_iff w').1 fun u ↦ by
          have hw' : eval w' =
              ⟨f.toLin.comp ((Submodule.mkQ (LinearMap.range A.toLin')).restrictScalars O)⟩ :=
            heval_symm _
          rw [hw']
          change f.toLin (Submodule.Quotient.mk (A.toLin' u)) = 0
          rw [(Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ u), map_zero]⟩
      map_add' := fun f g ↦ Subtype.ext <| heval_bijective.1 <| by
        change eval (evalEquiv.symm _) = eval (evalEquiv.symm _ + evalEquiv.symm _)
        rw [map_add, heval_symm, heval_symm, heval_symm]
        exact CovariantDual.ext <| LinearMap.ext fun v ↦ rfl
      map_smul' := fun r f ↦ Subtype.ext <| heval_bijective.1 <| by
        change eval (evalEquiv.symm _) = eval (r • evalEquiv.symm _)
        rw [map_smul, heval_symm, heval_symm]
        exact CovariantDual.ext <| LinearMap.ext fun v ↦ rfl }
  let fromKer : LinearMap.ker (Aᵀ.map qR).toLin' →ₗ[R]
      CovariantDual O d R ((n → R) ⧸ LinearMap.range A.toLin') :=
    { toFun := fun ⟨w', hw'⟩ ↦
        ⟨Submodule.liftQ ((LinearMap.range A.toLin').restrictScalars O) (eval w').toLin
          fun v hv ↦ by
            obtain ⟨u, rfl⟩ := hv
            exact (hvan_iff w').2 hw' u⟩
      map_add' := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ CovariantDual.ext <| LinearMap.ext fun x ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change (eval (u + v)).toLin y = (eval u).toLin y + (eval v).toLin y
        rw [map_add]; rfl
      map_smul' := fun r ⟨w', hw'⟩ ↦ CovariantDual.ext <| LinearMap.ext fun x ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change (eval (r • w')).toLin y = (eval w').toLin (r • y)
        rw [map_smul]; rfl }
  exact LinearEquiv.ofLinearMap toKer fromKer
    (LinearMap.ext fun ⟨w', hw'⟩ ↦ Subtype.ext <| heval_bijective.1 <| by
      change eval (evalEquiv.symm _) = eval w'
      rw [heval_symm]
      exact CovariantDual.ext <| LinearMap.ext fun v ↦ rfl)
    (LinearMap.ext fun f ↦ CovariantDual.ext <| LinearMap.ext fun x ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change (eval (evalEquiv.symm _)).toLin v = f.toLin (Submodule.Quotient.mk v)
      rw [heval_symm]
      rfl)

/-- **Square presentation of the covariant dual.** For a commutative `O`-algebra `R` with a
`FrobeniusBasis O R` over an integral domain `O`, a nonzero `d : O`, and an `R`-module `M` with a
square presentation `M ≃ₗ[R] (n → R) ⧸ range A.toLin'` annihilated by `d`, the covariant dual
`CovariantDual O d R M` is `R`-linearly isomorphic to `(n → R) ⧸ range Aᵀ.toLin'`. -/
def covariantDualEquivCokernelTranspose [IsDomain O] {n : Type} [Fintype n] [DecidableEq n]
    {M : Type*} [AddCommGroup M] [Module O M] [Module R M] [IsScalarTower O R M]
    (F : FrobeniusBasis O R) {d : O} (hd : d ≠ 0) (A : Matrix n n R)
    (e : M ≃ₗ[R] ((n → R) ⧸ LinearMap.range A.toLin'))
    (h_ann : ∀ m : M, d • m = 0) :
    CovariantDual O d R M ≃ₗ[R] ((n → R) ⧸ LinearMap.range Aᵀ.toLin') := by
  have h_ann_quot : ∀ v : n → R, algebraMap O R d • v ∈ LinearMap.range A.toLin' := by
    intro v
    have h1 := h_ann (e.symm (Submodule.Quotient.mk v))
    have h2 : e (d • e.symm (Submodule.Quotient.mk v)) = 0 := by rw [h1, map_zero]
    rw [← algebraMap_smul R d, map_smul, e.apply_symm_apply] at h2
    exact (Submodule.Quotient.mk_eq_zero _).1 h2
  exact (CovariantDual.congr d e).trans
    ((F.covariantDualEquivKerQuot d A).trans
      (cokernelTransposeEquivKerQuot A (algebraMap O R d) (F.algebraMap_nonZeroDivisor hd)
        h_ann_quot).symm)

/-- Finite generation of `CovariantDual O d R M` for a `d`-torsion square-presented `M`. -/
theorem moduleFinite_covariantDual [IsDomain O] {n : Type} [Fintype n] [DecidableEq n]
    {M : Type*} [AddCommGroup M] [Module O M] [Module R M] [IsScalarTower O R M]
    (F : FrobeniusBasis O R) {d : O} (hd : d ≠ 0) (A : Matrix n n R)
    (e : M ≃ₗ[R] ((n → R) ⧸ LinearMap.range A.toLin'))
    (h_ann : ∀ m : M, d • m = 0) :
    Module.Finite R (CovariantDual O d R M) :=
  Module.Finite.equiv (F.covariantDualEquivCokernelTranspose hd A e h_ann).symm

/-- **Covariant dual Fitting ideal.** Under the hypotheses of `covariantDualEquivCokernelTranspose`,
the covariant dual has the same Fitting ideal as `M`. -/
theorem fitt_covariantDual_eq [IsDomain O] {n : Type} [Fintype n] [DecidableEq n]
    {M : Type*} [AddCommGroup M] [Module O M] [Module R M] [IsScalarTower O R M]
    [Module.Finite R M]
    (F : FrobeniusBasis O R) {d : O} (hd : d ≠ 0) (A : Matrix n n R)
    (e : M ≃ₗ[R] ((n → R) ⧸ LinearMap.range A.toLin'))
    (h_ann : ∀ m : M, d • m = 0)
    [Module.Finite R (CovariantDual O d R M)] :
    fitt R (CovariantDual O d R M) = fitt R M := by
  rw [fitt_eq_of_linearEquiv (F.covariantDualEquivCokernelTranspose hd A e h_ann),
    fitt_eq_of_linearEquiv e, fitt_quotient_range_toLin'_transpose]

end FrobeniusBasis

end FrobeniusAlgebra

/-! ### Finite abelian group rings `MonoidAlgebra O G` and Pontryagin duals (Node `A8`) -/

section GroupRingPontryaginDual

variable (O G : Type) [CommRing O] [CommGroup G]

/-- The antipode (inversion) ring automorphism `# : O[G] ≃+* O[G]` sending `of g ↦ of g⁻¹`. -/
def groupRingInv : MonoidAlgebra O G ≃+* MonoidAlgebra O G :=
  let f : MonoidAlgebra O G →+* MonoidAlgebra O G :=
    MonoidAlgebra.mapDomainRingHom O (MulEquiv.inv G : G →* G)
  have hf_inv : ∀ x : MonoidAlgebra O G, f (f x) = x := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ hx hy => simp [map_add, hx, hy]
    | single g a =>
      change MonoidAlgebra.mapDomain (fun y : G ↦ y⁻¹)
        (MonoidAlgebra.mapDomain (fun y : G ↦ y⁻¹) (MonoidAlgebra.single g a)) = _
      simp [MonoidAlgebra.mapDomain_single]
  { toFun := f
    invFun := f
    left_inv := hf_inv
    right_inv := hf_inv
    map_mul' := map_mul f
    map_add' := map_add f }

lemma groupRingInv_single (g : G) (a : O) :
    groupRingInv O G (MonoidAlgebra.single g a) = MonoidAlgebra.single g⁻¹ a :=
  MonoidAlgebra.mapDomain_single

lemma groupRingInv_of (g : G) :
    groupRingInv O G (MonoidAlgebra.of O G g) = MonoidAlgebra.of O G g⁻¹ :=
  groupRingInv_single O G g 1

lemma groupRingInv_involutive : Function.Involutive (groupRingInv O G) := fun x ↦
  (groupRingInv O G).left_inv x

/-- The canonical trace functional `O[G] →ₗ[O] O` extracting the coefficient at `1 : G`. -/
def groupRingTrace : MonoidAlgebra O G →ₗ[O] O where
  toFun x := x.coeff (1 : G)
  map_add' x y := by simp [MonoidAlgebra.coeff_add]
  map_smul' c x := by simp [MonoidAlgebra.coeff_smul]

/-- The canonical Frobenius basis of `MonoidAlgebra O G` over `O` for any finite abelian group `G`:
basis `b g = [g]`, dual basis `b* g = [g⁻¹]`, trace `tr (∑ a_g [g]) = a_1`. -/
def groupRingFrobeniusBasis [Fintype G] [DecidableEq G] :
    FrobeniusBasis O (MonoidAlgebra O G) where
  κ := G
  tr := groupRingTrace O G
  b := MonoidAlgebra.basis G O
  dual g := MonoidAlgebra.single g⁻¹ (1 : O)
  tr_mul_eq g h := by
    change (MonoidAlgebra.single g⁻¹ (1 : O) * MonoidAlgebra.single h (1 : O)).coeff (1 : G) = _
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    simp only [inv_mul_eq_one]

/-- **The contragredient Pontryagin dual `M^∨`** of a `d`-torsion `O[G]`-module `M`:
underlying group `Hom_O(M, O ⧸ (d))`, with `O[G]` acting via the antipode
`(of g • φ) m = φ (of g⁻¹ • m)`. -/
abbrev PontryaginDual (d : O) (M : Type*) [AddCommGroup M] [Module O M]
    [Module (MonoidAlgebra O G) M] [IsScalarTower O (MonoidAlgebra O G) M] :=
  TwistModule (groupRingInv O G) (CovariantDual O d (MonoidAlgebra O G) M)

variable {O G}

/-- **Square presentation of the Pontryagin dual `M^∨` over `O[G]` (Node `A8`).**
For an integral domain `O`, nonzero `d : O`, finite abelian group `G`, and `d`-torsion
`O[G]`-module `M` with square presentation `M ≃ₗ[O[G]] (n → O[G]) ⧸ range A.toLin'`, its
contragredient Pontryagin dual `PontryaginDual O G d M` is canonically `O[G]`-linearly isomorphic
to `(n → O[G]) ⧸ range (A.map (groupRingInv O G))ᵀ.toLin'`. -/
def pontryaginDualEquivCokernelTranspose [IsDomain O] [Fintype G] [DecidableEq G]
    {n : Type} [Fintype n] [DecidableEq n]
    {M : Type*} [AddCommGroup M] [Module O M] [Module (MonoidAlgebra O G) M]
    [IsScalarTower O (MonoidAlgebra O G) M]
    {d : O} (hd : d ≠ 0) (A : Matrix n n (MonoidAlgebra O G))
    (e : M ≃ₗ[MonoidAlgebra O G] ((n → MonoidAlgebra O G) ⧸ LinearMap.range A.toLin'))
    (h_ann : ∀ m : M, d • m = 0) :
    PontryaginDual O G d M ≃ₗ[MonoidAlgebra O G]
      ((n → MonoidAlgebra O G) ⧸ LinearMap.range (A.map (groupRingInv O G))ᵀ.toLin') := by
  let e₁ := (groupRingFrobeniusBasis O G).covariantDualEquivCokernelTranspose hd A e h_ann
  let e_twist : PontryaginDual O G d M ≃ₗ[MonoidAlgebra O G]
      TwistModule (groupRingInv O G)
        ((n → MonoidAlgebra O G) ⧸ LinearMap.range Aᵀ.toLin') :=
    { toFun := fun x ↦ ⟨e₁ x.val⟩
      invFun := fun y ↦ ⟨e₁.symm y.val⟩
      left_inv := fun x ↦ TwistModule.ext (e₁.symm_apply_apply x.val)
      right_inv := fun y ↦ TwistModule.ext (e₁.apply_symm_apply y.val)
      map_add' := fun x y ↦ TwistModule.ext (map_add e₁ x.val y.val)
      map_smul' := fun r x ↦ TwistModule.ext (map_smul e₁ (groupRingInv O G r) x.val) }
  have hsymm : (groupRingInv O G).symm = groupRingInv O G :=
    RingEquiv.ext fun r ↦ (groupRingInv O G).symm_apply_eq.2 (groupRingInv_involutive O G r).symm
  have hmat : Aᵀ.map (groupRingInv O G).symm = (A.map (groupRingInv O G))ᵀ := by
    ext i j
    simp [hsymm]
  exact e_twist.trans ((twistCokernelEquiv Aᵀ (groupRingInv O G)).trans
    (Submodule.quotEquivOfEq _ _ (by rw [hmat])))

/-- Finite generation of `PontryaginDual O G d M` for a `d`-torsion square-presented `M`. -/
theorem moduleFinite_pontryaginDual [IsDomain O] [Fintype G] [DecidableEq G]
    {n : Type} [Fintype n] [DecidableEq n]
    {M : Type*} [AddCommGroup M] [Module O M] [Module (MonoidAlgebra O G) M]
    [IsScalarTower O (MonoidAlgebra O G) M]
    {d : O} (hd : d ≠ 0) (A : Matrix n n (MonoidAlgebra O G))
    (e : M ≃ₗ[MonoidAlgebra O G] ((n → MonoidAlgebra O G) ⧸ LinearMap.range A.toLin'))
    (h_ann : ∀ m : M, d • m = 0) :
    Module.Finite (MonoidAlgebra O G) (PontryaginDual O G d M) :=
  Module.Finite.equiv (pontryaginDualEquivCokernelTranspose hd A e h_ann).symm

/-- **Node `A8` — Fitting ideal of the Pontryagin dual (`Fitt(M^∨) = Fitt(M)^#`):**
for any integral domain `O` (e.g. `ℤ_[ℓ]` at ANY prime `ℓ`, including `ℓ = 2`), any nonzero `d : O`
(e.g. `ℓ^B`), any finite abelian group `G`, and any `d`-torsion `O[G]`-module `M` with a square
presentation `M ≃ₗ[O[G]] (n → O[G]) ⧸ range A.toLin'`, the Fitting ideal of the contragredient
Pontryagin dual `PontryaginDual O G d M` is the image of `fitt (MonoidAlgebra O G) M` under the
antipode involution `groupRingInv O G` (`g ↦ g⁻¹`). -/
theorem fitt_pontryaginDual_eq [IsDomain O] [Fintype G] [DecidableEq G]
    {n : Type} [Fintype n] [DecidableEq n]
    {M : Type*} [AddCommGroup M] [Module O M] [Module (MonoidAlgebra O G) M]
    [IsScalarTower O (MonoidAlgebra O G) M] [Module.Finite (MonoidAlgebra O G) M]
    {d : O} (hd : d ≠ 0) (A : Matrix n n (MonoidAlgebra O G))
    (e : M ≃ₗ[MonoidAlgebra O G] ((n → MonoidAlgebra O G) ⧸ LinearMap.range A.toLin'))
    (h_ann : ∀ m : M, d • m = 0)
    [Module.Finite (MonoidAlgebra O G) (PontryaginDual O G d M)] :
    fitt (MonoidAlgebra O G) (PontryaginDual O G d M) =
      (fitt (MonoidAlgebra O G) M).map (groupRingInv O G).toRingHom := by
  have hfin : Module.Finite (MonoidAlgebra O G) (CovariantDual O d (MonoidAlgebra O G) M) :=
    (groupRingFrobeniusBasis O G).moduleFinite_covariantDual hd A e h_ann
  rw [fitt_twistModule_involutive (groupRingInv O G) (groupRingInv_involutive O G),
    (groupRingFrobeniusBasis O G).fitt_covariantDual_eq hd A e h_ann]

/-- Explicit principal generator form of `fitt_pontryaginDual_eq`:
`fitt O[G] (PontryaginDual O G d M) = Ideal.span {(det A)^#}`. -/
theorem fitt_pontryaginDual_eq_span_inv_det [IsDomain O] [Fintype G] [DecidableEq G]
    {n : Type} [Fintype n] [DecidableEq n]
    {M : Type*} [AddCommGroup M] [Module O M] [Module (MonoidAlgebra O G) M]
    [IsScalarTower O (MonoidAlgebra O G) M] [Module.Finite (MonoidAlgebra O G) M]
    {d : O} (hd : d ≠ 0) (A : Matrix n n (MonoidAlgebra O G))
    (e : M ≃ₗ[MonoidAlgebra O G] ((n → MonoidAlgebra O G) ⧸ LinearMap.range A.toLin'))
    (h_ann : ∀ m : M, d • m = 0)
    [Module.Finite (MonoidAlgebra O G) (PontryaginDual O G d M)] :
    fitt (MonoidAlgebra O G) (PontryaginDual O G d M) =
      Ideal.span {groupRingInv O G A.det} := by
  rw [fitt_pontryaginDual_eq hd A e h_ann, fitt_eq_of_linearEquiv e,
    fitt_quotient_range_toLin', Ideal.map_span, Set.image_singleton]
  rfl

/-- **Ambient minus-part compatibility (for `S1` over `O[G]` modulo `I = (of c + 1)`):**
if `c ∈ G` has `c * c = 1`, then `groupRingInv O G` fixes `I = Ideal.span {of c + 1}`, so
`fitt O[G] M ⊔ I = (θ) ⊔ I` implies `fitt O[G] (M^∨) ⊔ I = (θ^#) ⊔ I`. -/
theorem fitt_pontryaginDual_sup_one_add_conj [IsDomain O] [Fintype G] [DecidableEq G]
    {n : Type} [Fintype n] [DecidableEq n]
    {M : Type*} [AddCommGroup M] [Module O M] [Module (MonoidAlgebra O G) M]
    [IsScalarTower O (MonoidAlgebra O G) M] [Module.Finite (MonoidAlgebra O G) M]
    {d : O} (hd : d ≠ 0) (A : Matrix n n (MonoidAlgebra O G))
    (e : M ≃ₗ[MonoidAlgebra O G] ((n → MonoidAlgebra O G) ⧸ LinearMap.range A.toLin'))
    (h_ann : ∀ m : M, d • m = 0)
    [Module.Finite (MonoidAlgebra O G) (PontryaginDual O G d M)]
    (c : G) (hc : c * c = 1) (θ : MonoidAlgebra O G)
    (h_s1 : fitt (MonoidAlgebra O G) M ⊔ Ideal.span {MonoidAlgebra.of O G c + 1} =
      Ideal.span {θ} ⊔ Ideal.span {MonoidAlgebra.of O G c + 1}) :
    fitt (MonoidAlgebra O G) (PontryaginDual O G d M) ⊔
        Ideal.span {MonoidAlgebra.of O G c + 1} =
      Ideal.span {groupRingInv O G θ} ⊔ Ideal.span {MonoidAlgebra.of O G c + 1} := by
  have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hI_map : (Ideal.span ({MonoidAlgebra.of O G c + 1} : Set (MonoidAlgebra O G))).map
      (groupRingInv O G).toRingHom =
      Ideal.span {MonoidAlgebra.of O G c + 1} := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {groupRingInv O G (MonoidAlgebra.of O G c + 1)} = _
    rw [map_add, map_one, groupRingInv_of, hc_inv]
  have hmap := congrArg (Ideal.map (groupRingInv O G).toRingHom) h_s1
  rw [Ideal.map_sup, Ideal.map_sup, hI_map, Ideal.map_span, Set.image_singleton] at hmap
  rw [fitt_pontryaginDual_eq hd A e h_ann]
  exact hmap

end GroupRingPontryaginDual

/-! ### Free `O[G]`-module `Hom_O(-, O)` duals and transposed presentations (DK Lemma 6.2) -/

section FreeContragredientDual

variable (O G : Type) [CommRing O] [CommGroup G]

/-- The contragredient `O`-linear dual `P^∨ = Hom_O(P, O)` of an `O[G]`-module `P`, with `O[G]`
acting via the antipode involution `(of g • φ)(x) = φ(of g⁻¹ • x)` (i.e.
`(r • φ)(x) = φ(r^# • x)`). Wrapped as a structure to avoid typeclass unfolding loops. -/
@[ext, nolint unusedArguments]
structure ContragredientHomDual (P : Type*) [AddCommGroup P] [Module O P]
    [Module (MonoidAlgebra O G) P] [IsScalarTower O (MonoidAlgebra O G) P] where
  /-- The underlying `O`-linear functional `P →ₗ[O] O`. -/
  toLin : P →ₗ[O] O

namespace ContragredientHomDual

variable {O G} {P : Type*} [AddCommGroup P] [Module O P] [Module (MonoidAlgebra O G) P]
  [IsScalarTower O (MonoidAlgebra O G) P]

instance : Zero (ContragredientHomDual O G P) := ⟨⟨0⟩⟩
instance : Add (ContragredientHomDual O G P) := ⟨fun φ ψ ↦ ⟨φ.toLin + ψ.toLin⟩⟩
instance : Neg (ContragredientHomDual O G P) := ⟨fun φ ↦ ⟨-φ.toLin⟩⟩
instance : Sub (ContragredientHomDual O G P) := ⟨fun φ ψ ↦ ⟨φ.toLin - ψ.toLin⟩⟩

instance : AddCommGroup (ContragredientHomDual O G P) where
  add_assoc a b c := ContragredientHomDual.ext (add_assoc a.toLin b.toLin c.toLin)
  zero_add a := ContragredientHomDual.ext (zero_add a.toLin)
  add_zero a := ContragredientHomDual.ext (add_zero a.toLin)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ContragredientHomDual.ext (neg_add_cancel a.toLin)
  add_comm a b := ContragredientHomDual.ext (add_comm a.toLin b.toLin)
  sub_eq_add_neg a b := ContragredientHomDual.ext (sub_eq_add_neg a.toLin b.toLin)

instance : Module (MonoidAlgebra O G) (ContragredientHomDual O G P) where
  smul r φ :=
    ⟨{ toFun := fun x ↦ φ.toLin (groupRingInv O G r • x)
       map_add' := fun x y ↦ by rw [smul_add, map_add]
       map_smul' := fun c x ↦ by
         rw [smul_comm, map_smul]
         rfl }⟩
  one_smul φ := ContragredientHomDual.ext <| LinearMap.ext fun x ↦ by
    change φ.toLin (groupRingInv O G 1 • x) = φ.toLin x
    rw [map_one, one_smul]
  mul_smul r s φ := ContragredientHomDual.ext <| LinearMap.ext fun x ↦ by
    change φ.toLin (groupRingInv O G (r * s) • x) =
      φ.toLin (groupRingInv O G s • (groupRingInv O G r • x))
    rw [map_mul, mul_comm (groupRingInv O G r), mul_smul]
  smul_zero r := ContragredientHomDual.ext <| LinearMap.ext fun x ↦ rfl
  smul_add r φ ψ := ContragredientHomDual.ext <| LinearMap.ext fun x ↦ rfl
  add_smul r s φ := ContragredientHomDual.ext <| LinearMap.ext fun x ↦ by
    change φ.toLin (groupRingInv O G (r + s) • x) =
      φ.toLin (groupRingInv O G r • x) + φ.toLin (groupRingInv O G s • x)
    rw [map_add, add_smul, map_add]
  zero_smul φ := ContragredientHomDual.ext <| LinearMap.ext fun x ↦ by
    change φ.toLin (groupRingInv O G 0 • x) = 0
    rw [map_zero, zero_smul, map_zero]

@[simp] lemma zero_toLin : (0 : ContragredientHomDual O G P).toLin = 0 := rfl
@[simp] lemma add_toLin (φ ψ : ContragredientHomDual O G P) :
    (φ + ψ).toLin = φ.toLin + ψ.toLin := rfl
@[simp] lemma smul_toLin_apply (r : MonoidAlgebra O G) (φ : ContragredientHomDual O G P) (x : P) :
    (r • φ).toLin x = φ.toLin (groupRingInv O G r • x) := rfl

/-- The contragredient dual map `D^∨ : Q^∨ →ₗ[O[G]] P^∨` of an `O[G]`-linear map `D : P →ₗ[O[G]] Q`. -/
def dualMap {Q : Type*} [AddCommGroup Q] [Module O Q] [Module (MonoidAlgebra O G) Q]
    [IsScalarTower O (MonoidAlgebra O G) Q]
    (D : P →ₗ[MonoidAlgebra O G] Q) :
    ContragredientHomDual O G Q →ₗ[MonoidAlgebra O G] ContragredientHomDual O G P where
  toFun φ := ⟨φ.toLin.comp (D.restrictScalars O)⟩
  map_add' _ _ := ContragredientHomDual.ext <| LinearMap.ext fun _ ↦ rfl
  map_smul' r φ := ContragredientHomDual.ext <| LinearMap.ext fun x ↦ by
    change φ.toLin (groupRingInv O G r • D x) = φ.toLin (D (groupRingInv O G r • x))
    rw [D.map_smul]

@[simp]
lemma dualMap_toLin_apply {Q : Type*} [AddCommGroup Q] [Module O Q] [Module (MonoidAlgebra O G) Q]
    [IsScalarTower O (MonoidAlgebra O G) Q]
    (D : P →ₗ[MonoidAlgebra O G] Q) (φ : ContragredientHomDual O G Q) (x : P) :
    (dualMap D φ).toLin x = φ.toLin (D x) := rfl

end ContragredientHomDual

variable {O G}

private lemma coeff_groupRingInv (r : MonoidAlgebra O G) (g : G) :
    (groupRingInv O G r).coeff g = r.coeff g⁻¹ := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, MonoidAlgebra.coeff_add, hx, hy]
  | single u a =>
    rw [groupRingInv_single]
    change Finsupp.single u⁻¹ a g = Finsupp.single u a g⁻¹
    by_cases h : u⁻¹ = g
    · have h' : u = g⁻¹ := by rw [← h, inv_inv]
      rw [h, h', Finsupp.single_eq_same, Finsupp.single_eq_same]
    · have h' : u ≠ g⁻¹ := fun heq ↦ h (by rw [heq, inv_inv])
      rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h')]

private lemma coeff_single_mul_apply (g h : G) (a : O) (r : MonoidAlgebra O G) :
    (MonoidAlgebra.single g a * r).coeff h = a * r.coeff (g⁻¹ * h) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [mul_add, MonoidAlgebra.coeff_add, hx, hy]
  | single u c =>
    rw [MonoidAlgebra.single_mul_single]
    change Finsupp.single (g * u) (a * c) h = a * Finsupp.single u c (g⁻¹ * h)
    by_cases hgu : g * u = h
    · have hu : u = g⁻¹ * h := eq_inv_mul_of_mul_eq hgu
      rw [hgu, hu, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · have hu : u ≠ g⁻¹ * h := fun heq ↦ hgu (by rw [heq, mul_inv_cancel_left])
      rw [Finsupp.single_eq_of_ne (Ne.symm hgu), Finsupp.single_eq_of_ne (Ne.symm hu), mul_zero]

/-- **Dual `O[G]`-basis of `P^∨ = Hom_O(P, O)` (Dasgupta–Kakde Lemma 6.2):**
for a finite abelian group `G` and a free `O[G]`-module `P` with finite basis `b : n → P`,
`ContragredientHomDual O G P` is free over `O[G]` on the dual basis `e_j^*` sending
`x ↦ (b.repr x j).coeff 1` (so `e_j^*(g • b k) = δ_{jk} δ_{g,1}`). -/
def contragredientDualBasis [Fintype G] [DecidableEq G] {n : Type} [Fintype n] [DecidableEq n]
    {P : Type*} [AddCommGroup P] [Module O P] [Module (MonoidAlgebra O G) P]
    [IsScalarTower O (MonoidAlgebra O G) P]
    (b : Module.Basis n (MonoidAlgebra O G) P) :
    Module.Basis n (MonoidAlgebra O G) (ContragredientHomDual O G P) := by
  let eStar (j : n) : ContragredientHomDual O G P :=
    ⟨{ toFun := fun x ↦ (b.repr x j).coeff (1 : G)
       map_add' := fun x y ↦ by simp [map_add, MonoidAlgebra.coeff_add]
       map_smul' := fun c x ↦ by
         have hsc : b.repr (c • x) = c • b.repr x := by
           rw [← algebraMap_smul (MonoidAlgebra O G) c x, map_smul,
             algebraMap_smul (MonoidAlgebra O G)]
         rw [hsc, Finsupp.smul_apply, MonoidAlgebra.coeff_smul]
         rfl }⟩
  let toFun : ContragredientHomDual O G P → (n → MonoidAlgebra O G) := fun φ j ↦
    ∑ g : G, MonoidAlgebra.single g (φ.toLin (MonoidAlgebra.single g (1 : O) • b j))
  have htoFun_coeff (φ : ContragredientHomDual O G P) (j : n) (g : G) :
      (toFun φ j).coeff g = φ.toLin (MonoidAlgebra.single g (1 : O) • b j) := by
    dsimp only [toFun]
    rw [MonoidAlgebra.coeff_sum]
    change (Finsupp.applyAddHom g) _ = _
    rw [map_sum, Finset.sum_eq_single g]
    · exact Finsupp.single_eq_same
    · intro u _ hug
      exact Finsupp.single_eq_of_ne hug.symm
    · intro hg
      exact absurd (Finset.mem_univ g) hg
  have heStar_apply (j k : n) (r : MonoidAlgebra O G) :
      (eStar j).toLin (r • b k) = if k = j then r.coeff (1 : G) else 0 := by
    change (b.repr (r • b k) j).coeff (1 : G) = _
    rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with hkj
    · simp
    · simp
  let invFun : (n → MonoidAlgebra O G) → ContragredientHomDual O G P := fun v ↦
    ∑ j : n, v j • eStar j
  have hinv_apply (v : n → MonoidAlgebra O G) (k : n) (r : MonoidAlgebra O G) :
      (invFun v).toLin (r • b k) = (groupRingInv O G (v k) * r).coeff (1 : G) := by
    dsimp only [invFun]
    have hsum : (∑ j : n, v j • eStar j).toLin = ∑ j : n, (v j • eStar j).toLin := by
      induction (Finset.univ : Finset n) using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ContragredientHomDual.add_toLin, ih]
    rw [hsum, LinearMap.sum_apply, Finset.sum_eq_single k]
    · change (eStar k).toLin (groupRingInv O G (v k) • (r • b k)) = _
      rw [← mul_smul, heStar_apply, ite_eq_left rfl]
    · intro j _ hjk
      change (eStar j).toLin (groupRingInv O G (v j) • (r • b k)) = 0
      rw [← mul_smul, heStar_apply, ite_eq_right (Ne.symm hjk)]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  let equiv : ContragredientHomDual O G P ≃ₗ[MonoidAlgebra O G] (n → MonoidAlgebra O G) :=
    { toFun := toFun
      invFun := invFun
      map_add' := fun φ ψ ↦ funext fun j ↦ MonoidAlgebra.ext <| Finsupp.ext fun g ↦ by
        rw [Pi.add_apply, htoFun_coeff, MonoidAlgebra.coeff_add, Finsupp.add_apply, htoFun_coeff,
          htoFun_coeff]
        rfl
      map_smul' := fun r φ ↦ funext fun j ↦ MonoidAlgebra.ext <| Finsupp.ext fun g ↦ by
        induction r using MonoidAlgebra.induction_linear with
        | zero =>
          simp [htoFun_coeff]
        | add r₁ r₂ hr₁ hr₂ =>
          simp only [add_smul, RingHom.id_apply, Pi.add_apply, MonoidAlgebra.coeff_add,
            Finsupp.add_apply, htoFun_coeff, ContragredientHomDual.add_toLin,
            LinearMap.add_apply] at hr₁ hr₂ ⊢
          rw [hr₁, hr₂]
        | single h c =>
          rw [htoFun_coeff]
          change φ.toLin (groupRingInv O G (MonoidAlgebra.single h c) •
              (MonoidAlgebra.single g (1 : O) • b j)) =
            (MonoidAlgebra.single h c * toFun φ j).coeff g
          rw [groupRingInv_single, ← mul_smul, MonoidAlgebra.single_mul_single, mul_one,
            coeff_single_mul_apply, htoFun_coeff]
          have hsc : MonoidAlgebra.single (h⁻¹ * g) c • b j =
              c • (MonoidAlgebra.single (h⁻¹ * g) (1 : O) • b j) := by
            rw [← algebraMap_smul (MonoidAlgebra O G) c, ← mul_smul,
              Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
            change MonoidAlgebra.single (h⁻¹ * g) c • b j =
              (c • MonoidAlgebra.single (h⁻¹ * g) (1 : O)) • b j
            rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hsc, map_smul, smul_eq_mul]
      left_inv := fun φ ↦ ContragredientHomDual.ext <| LinearMap.ext fun x ↦ by
        conv_lhs => rw [← b.sum_repr x]
        conv_rhs => rw [← b.sum_repr x]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hstep (r : MonoidAlgebra O G) :
            (invFun (toFun φ)).toLin (r • b k) = φ.toLin (r • b k) := by
          induction r using MonoidAlgebra.induction_linear with
          | zero => simp
          | add r₁ r₂ hr₁ hr₂ => rw [add_smul, map_add, map_add, hr₁, hr₂]
          | single h c =>
            rw [hinv_apply]
            have hsc : MonoidAlgebra.single h c = c • MonoidAlgebra.single h (1 : O) := by
              rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            have h1 : (groupRingInv O G (toFun φ k) * MonoidAlgebra.single h c).coeff (1 : G) =
                c * (toFun φ k).coeff h := by
              rw [mul_comm, coeff_single_mul_apply, mul_one, coeff_groupRingInv, inv_inv]
            rw [h1, htoFun_coeff, hsc, smul_assoc, φ.toLin.map_smul, smul_eq_mul]
        exact hstep (b.repr x k)
      right_inv := fun v ↦ funext fun j ↦ MonoidAlgebra.ext <| Finsupp.ext fun g ↦ by
        rw [htoFun_coeff, hinv_apply, mul_comm, coeff_single_mul_apply, one_mul, mul_one,
          coeff_groupRingInv, inv_inv] }
  exact Module.Basis.ofEquivFun equiv

lemma contragredientDualBasis_toLin_apply [Fintype G] [DecidableEq G]
    {n : Type} [Fintype n] [DecidableEq n]
    {P : Type*} [AddCommGroup P] [Module O P] [Module (MonoidAlgebra O G) P]
    [IsScalarTower O (MonoidAlgebra O G) P]
    (b : Module.Basis n (MonoidAlgebra O G) P) (j : n) (x : P) :
    (contragredientDualBasis b j).toLin x = (b.repr x j).coeff (1 : G) := by
  have h1 : (contragredientDualBasis b).equivFun (contragredientDualBasis b j) =
      Pi.single j (1 : MonoidAlgebra O G) := by
    funext k
    simp [Pi.single_apply, eq_comm]
  -- Evaluate by expanding `x = ∑ k, b.repr x k • b k`.
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum]
  have hterm (k : n) (r : MonoidAlgebra O G) :
      (contragredientDualBasis b j).toLin (r • b k) =
        if k = j then r.coeff (1 : G) else 0 := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ hr₁ hr₂ =>
      rw [add_smul, map_add, hr₁, hr₂]
      split_ifs <;> simp [MonoidAlgebra.coeff_add]
    | single g c =>
      have hsc : MonoidAlgebra.single g c • b k = c • (MonoidAlgebra.single g (1 : O) • b k) := by
        rw [← algebraMap_smul (MonoidAlgebra O G) c, ← mul_smul,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        change MonoidAlgebra.single g c • b k = (c • MonoidAlgebra.single g (1 : O)) • b k
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsc, map_smul, smul_eq_mul]
      have hcoeff : (contragredientDualBasis b j).toLin (MonoidAlgebra.single g (1 : O) • b k) =
          ((contragredientDualBasis b).equivFun (contragredientDualBasis b j) k).coeff g := by
        change _ = (∑ u : G, MonoidAlgebra.single u
          ((contragredientDualBasis b j).toLin (MonoidAlgebra.single u (1 : O) • b k))).coeff g
        rw [MonoidAlgebra.coeff_sum]
        change _ = (Finsupp.applyAddHom g) _
        rw [map_sum, Finset.sum_eq_single g]
        · exact (Finsupp.single_eq_same).symm
        · intro u _ hug; exact Finsupp.single_eq_of_ne hug.symm
        · intro hg; exact absurd (Finset.mem_univ g) hg
      rw [hcoeff, h1, Pi.single_apply]
      split_ifs with hkj
      · change c * (MonoidAlgebra.single (1 : G) (1 : O)).coeff g = (MonoidAlgebra.single g c).coeff 1
        change c * Finsupp.single (1 : G) (1 : O) g = Finsupp.single g c (1 : G)
        by_cases hg : g = 1
        · subst hg; simp
        · rw [Finsupp.single_eq_of_ne (Ne.symm hg), Finsupp.single_eq_of_ne hg, mul_zero]
      · simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Matrix of the contragredient dual map (Dasgupta–Kakde Lemma 6.2):**
if `D : P →ₗ[O[G]] Q` has matrix `M` in bases `e, f`, then `D^∨ : Q^∨ →ₗ[O[G]] P^∨` has matrix
`(M.map groupRingInv)ᵀ` in the dual bases `contragredientDualBasis f, contragredientDualBasis e`. -/
theorem toMatrix_contragredientDualMap [Fintype G] [DecidableEq G]
    {n : Type} [Fintype n] [DecidableEq n]
    {P Q : Type*} [AddCommGroup P] [Module O P] [Module (MonoidAlgebra O G) P]
    [IsScalarTower O (MonoidAlgebra O G) P]
    [AddCommGroup Q] [Module O Q] [Module (MonoidAlgebra O G) Q]
    [IsScalarTower O (MonoidAlgebra O G) Q]
    (e : Module.Basis n (MonoidAlgebra O G) P) (f : Module.Basis n (MonoidAlgebra O G) Q)
    (D : P →ₗ[MonoidAlgebra O G] Q) :
    LinearMap.toMatrix (contragredientDualBasis f) (contragredientDualBasis e)
        (ContragredientHomDual.dualMap D) =
      ((LinearMap.toMatrix e f D).map (groupRingInv O G))ᵀ := by
  ext j i g
  have h1 : (LinearMap.toMatrix (contragredientDualBasis f) (contragredientDualBasis e)
      (ContragredientHomDual.dualMap D) j i).coeff g =
      (contragredientDualBasis f i).toLin (D (MonoidAlgebra.single g (1 : O) • e j)) := by
    rw [LinearMap.toMatrix_apply]
    change ((contragredientDualBasis e).equivFun
      (ContragredientHomDual.dualMap D (contragredientDualBasis f i)) j).coeff g = _
    change (∑ u : G, MonoidAlgebra.single u
      ((ContragredientHomDual.dualMap D (contragredientDualBasis f i)).toLin
        (MonoidAlgebra.single u (1 : O) • e j))).coeff g = _
    rw [MonoidAlgebra.coeff_sum]
    change (Finsupp.applyAddHom g) _ = _
    rw [map_sum, Finset.sum_eq_single g]
    · exact Finsupp.single_eq_same
    · intro u _ hug; exact Finsupp.single_eq_of_ne hug.symm
    · intro hg; exact absurd (Finset.mem_univ g) hg
  rw [h1, map_smul, contragredientDualBasis_toLin_apply, map_smul, Finsupp.smul_apply,
    smul_eq_mul, coeff_single_mul_apply, one_mul, mul_one]
  change (f.repr (D (e j)) i).coeff g⁻¹ =
    (groupRingInv O G (LinearMap.toMatrix e f D i j)).coeff g
  rw [coeff_groupRingInv, LinearMap.toMatrix_apply]

/-- Fitting ideal of the cokernel of a square `A`-linear map `D : P →ₗ[A] Q` between free modules
with bases `e, f` equals `Ideal.span {(toMatrix e f D).det}`. -/
theorem fitt_coker_eq_span_det_toMatrix {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
    {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (e : Module.Basis n R P) (f : Module.Basis n R Q) (D : P →ₗ[R] Q)
    [Module.Finite R (Q ⧸ LinearMap.range D)] :
    fitt R (Q ⧸ LinearMap.range D) = Ideal.span {(LinearMap.toMatrix e f D).det} := by
  have hrange : (LinearMap.range D).map f.equivFun.toLinearMap =
      LinearMap.range (LinearMap.toMatrix e f D).toLin' := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      refine ⟨e.equivFun p, ?_⟩
      change (LinearMap.toMatrix e f D) *ᵥ (e.equivFun p) = f.equivFun (D p)
      exact LinearMap.toMatrix_mulVec_repr e f D p
    · rintro ⟨u, rfl⟩
      refine ⟨D (e.equivFun.symm u), ⟨e.equivFun.symm u, rfl⟩, ?_⟩
      have h := (LinearMap.toMatrix_mulVec_repr e f D (e.equivFun.symm u)).symm
      change f.equivFun (D (e.equivFun.symm u)) =
        (LinearMap.toMatrix e f D) *ᵥ e.equivFun (e.equivFun.symm u) at h
      rwa [e.equivFun.apply_symm_apply] at h
  have eqv := Submodule.Quotient.equiv _ _ f.equivFun hrange
  rw [fitt_eq_of_linearEquiv eqv, fitt_quotient_range_toLin']

/-- **Dasgupta–Kakde Lemma 6.2 (`l:trfitt`, Node `A8` at free-module `Hom_O(-, O)` level):**
for ANY commutative ring `O`, finite abelian group `G`, free `O[G]`-modules `P, Q` with finite
bases `e, f : n → _`, and `O[G]`-linear map `D : P →ₗ[O[G]] Q`, the cokernel of the contragredient
dual map `D^∨ : Q^∨ →ₗ[O[G]] P^∨` has Fitting ideal `Ideal.span {(det (toMatrix e f D))^#}`. -/
theorem fitt_contragredientHomDual_coker_eq [Fintype G] [DecidableEq G]
    {n : Type} [Fintype n] [DecidableEq n]
    {P Q : Type*} [AddCommGroup P] [Module O P] [Module (MonoidAlgebra O G) P]
    [IsScalarTower O (MonoidAlgebra O G) P]
    [AddCommGroup Q] [Module O Q] [Module (MonoidAlgebra O G) Q]
    [IsScalarTower O (MonoidAlgebra O G) Q]
    (e : Module.Basis n (MonoidAlgebra O G) P) (f : Module.Basis n (MonoidAlgebra O G) Q)
    (D : P →ₗ[MonoidAlgebra O G] Q)
    [Module.Finite (MonoidAlgebra O G)
      (ContragredientHomDual O G P ⧸ LinearMap.range (ContragredientHomDual.dualMap D))] :
    fitt (MonoidAlgebra O G)
        (ContragredientHomDual O G P ⧸ LinearMap.range (ContragredientHomDual.dualMap D)) =
      Ideal.span {groupRingInv O G (LinearMap.toMatrix e f D).det} := by
  rw [fitt_coker_eq_span_det_toMatrix (contragredientDualBasis f) (contragredientDualBasis e)
    (ContragredientHomDual.dualMap D), toMatrix_contragredientDualMap, det_transpose]
  have hdet : ((LinearMap.toMatrix e f D).map (groupRingInv O G)).det =
      groupRingInv O G (LinearMap.toMatrix e f D).det := by
    change ((groupRingInv O G).toRingHom.mapMatrix (LinearMap.toMatrix e f D)).det = _
    rw [← RingHom.map_det]
    rfl
  rw [hdet]

/-- **Dasgupta–Kakde Lemma 6.2 (intrinsic Fitting-ideal form):**
`fitt O[G] (P^∨ ⧸ range D^∨) = (fitt O[G] (Q ⧸ range D)).map (groupRingInv O G)`. -/
theorem fitt_contragredientHomDual_coker_eq_map_fitt [Fintype G] [DecidableEq G]
    {n : Type} [Fintype n] [DecidableEq n]
    {P Q : Type*} [AddCommGroup P] [Module O P] [Module (MonoidAlgebra O G) P]
    [IsScalarTower O (MonoidAlgebra O G) P]
    [AddCommGroup Q] [Module O Q] [Module (MonoidAlgebra O G) Q]
    [IsScalarTower O (MonoidAlgebra O G) Q]
    (e : Module.Basis n (MonoidAlgebra O G) P) (f : Module.Basis n (MonoidAlgebra O G) Q)
    (D : P →ₗ[MonoidAlgebra O G] Q)
    [Module.Finite (MonoidAlgebra O G) (Q ⧸ LinearMap.range D)]
    [Module.Finite (MonoidAlgebra O G)
      (ContragredientHomDual O G P ⧸ LinearMap.range (ContragredientHomDual.dualMap D))] :
    fitt (MonoidAlgebra O G)
        (ContragredientHomDual O G P ⧸ LinearMap.range (ContragredientHomDual.dualMap D)) =
      (fitt (MonoidAlgebra O G) (Q ⧸ LinearMap.range D)).map (groupRingInv O G).toRingHom := by
  rw [fitt_contragredientHomDual_coker_eq e f D, fitt_coker_eq_span_det_toMatrix e f D,
    Ideal.map_span, Set.image_singleton]
  rfl

end FreeContragredientDual

end New.Selmer
