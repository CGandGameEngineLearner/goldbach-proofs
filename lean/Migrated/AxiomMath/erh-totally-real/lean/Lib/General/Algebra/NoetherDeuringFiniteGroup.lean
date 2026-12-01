import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Tactic

/-!
# The Noether–Deuring theorem for representations of a finite group

Let `k` be an infinite field, `K` a field extension of `k`, and `D` a finite group whose order is
invertible in `k`. Two finite-dimensional representations of `D` over `k` that become isomorphic
over `K` are isomorphic over `k`
(`New.exists_equivariant_linearEquiv_of_baseChange`).

Proof. Averaging over `D` turns the linear maps `θ i j` given by the matrix units into equivariant
maps `φ i j`, and every equivariant `K`-linear map `K ⊗ V → K ⊗ W` is a `K`-linear combination of
the `K ⊗ φ i j`. So the determinant of `∑ t i j • φ i j`, a polynomial in the `t i j` with
coefficients in `k`, takes a non-zero value at a point with coordinates in `K`; it is therefore
not the zero polynomial, and since `k` is infinite it takes a non-zero value at a point with
coordinates in `k`.

Use: an isomorphism of Galois modules produced over `ℝ` by logarithms (the unit theorem) descends
to `ℚ`; this is the passage from `ℝ` to `ℚ` in Herbrand's theorem on the Galois module of
`S`-units. The form for lattices is `New.exists_equivariant_linearEquiv_baseChange_of_baseChange`:
for finitely generated `ℤ`-modules `M`, `M'` with an action of `D`, an equivariant isomorphism
`ℝ ⊗ M ≃ ℝ ⊗ M'` gives an equivariant isomorphism `ℚ ⊗ M ≃ ℚ ⊗ M'`.

## Relation to the literature

Curtis–Reiner, Methods of Representation Theory I, (29.7) (Noether–Deuring), in the case of a
group algebra in which the order of the group is invertible. The argument by the determinant
polynomial is the classical one.
-/

noncomputable section

namespace New

open Module TensorProduct Matrix

section Average

variable {k : Type*} [Field k] {D : Type*} [Group D] [Fintype D]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The average `|D|⁻¹ ∑ g, s g ∘ θ ∘ r g⁻¹` of a linear map `θ` over the group, as a linear map
in `θ`. -/
def averageLin (r : D → V →ₗ[k] V) (s : D → W →ₗ[k] W) : (V →ₗ[k] W) →ₗ[k] (V →ₗ[k] W) where
  toFun θ := (Fintype.card D : k)⁻¹ • ∑ g : D, s g ∘ₗ θ ∘ₗ r g⁻¹
  map_add' θ θ' := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
    rw [LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c θ := by
    have h1 (g : D) : s g ∘ₗ (c • θ) ∘ₗ r g⁻¹ = c • (s g ∘ₗ θ ∘ₗ r g⁻¹) := by
      rw [LinearMap.smul_comp, LinearMap.comp_smul]
    simp only [RingHom.id_apply, h1, ← Finset.smul_sum]
    exact smul_comm _ _ _

lemma averageLin_apply (r : D → V →ₗ[k] V) (s : D → W →ₗ[k] W) (θ : V →ₗ[k] W) :
    averageLin r s θ = (Fintype.card D : k)⁻¹ • ∑ g : D, s g ∘ₗ θ ∘ₗ r g⁻¹ := rfl

/-- The average of a linear map over the group is equivariant. -/
lemma comp_averageLin (ρ : Representation k D V) (σ : Representation k D W) (θ : V →ₗ[k] W)
    (h : D) : σ h ∘ₗ averageLin (fun g ↦ ρ g) (fun g ↦ σ g) θ =
      averageLin (fun g ↦ ρ g) (fun g ↦ σ g) θ ∘ₗ ρ h := by
  ext v
  simp only [averageLin_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum]
  refine congrArg _ (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_)
  change σ h (σ g (θ (ρ g⁻¹ v))) = σ (h * g) (θ (ρ (h * g)⁻¹ (ρ h v)))
  rw [map_mul, mul_apply_eq_comp, _root_.mul_inv_rev, map_mul, mul_apply_eq_comp,
    ← mul_apply_eq_comp (ρ h⁻¹) (ρ h), ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

/-- An equivariant linear map is its own average. -/
lemma averageLin_eq_self (hD : (Fintype.card D : k) ≠ 0) (r : D → V →ₗ[k] V)
    (s : D → W →ₗ[k] W) (hr : ∀ g : D, r g ∘ₗ r g⁻¹ = LinearMap.id) (ψ : V →ₗ[k] W)
    (hψ : ∀ g : D, ψ ∘ₗ r g = s g ∘ₗ ψ) : averageLin r s ψ = ψ := by
  have h1 (g : D) : s g ∘ₗ ψ ∘ₗ r g⁻¹ = ψ := by
    rw [← LinearMap.comp_assoc, ← hψ g, LinearMap.comp_assoc, hr g, LinearMap.comp_id]
  rw [averageLin_apply, Finset.sum_congr rfl fun g _ ↦ h1 g, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hD, one_smul]

variable (K : Type*) [Field K] [Algebra k K]

/-- Averaging commutes with extension of scalars. -/
lemma baseChange_averageLin (r : D → V →ₗ[k] V) (s : D → W →ₗ[k] W) (θ : V →ₗ[k] W) :
    (averageLin r s θ).baseChange K =
      averageLin (fun g ↦ (r g).baseChange K) (fun g ↦ (s g).baseChange K) (θ.baseChange K) := by
  ext v
  simp only [averageLin_apply, AlgebraTensorModule.curry_apply, curry_apply,
    LinearMap.coe_restrictScalars, LinearMap.baseChange_tmul, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, tmul_smul, tmul_sum]
  rw [← algebraMap_smul K ((Fintype.card D : k)⁻¹), map_inv₀, map_natCast]

end Average

/-- The value of the determinant polynomial of a family of matrices at a point of an algebra. -/
lemma aeval_det_sum_smul {k : Type*} [CommRing k] {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] (N : ι → Matrix m m k) (L : Type*) [CommRing L] [Algebra k L] (c : ι → L) :
    MvPolynomial.aeval c
        (∑ p : ι, (MvPolynomial.X p : MvPolynomial ι k) • (N p).map MvPolynomial.C).det =
      (∑ p : ι, c p • (N p).map (algebraMap k L)).det := by
  change (MvPolynomial.aeval c).toRingHom _ = _
  rw [RingHom.map_det]
  refine congrArg _ ?_
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C]

section Main

variable {k : Type*} [Field k] [Infinite k] {D : Type*} [Group D] [Fintype D]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [FiniteDimensional k V] [FiniteDimensional k W]

/-- **The Noether–Deuring theorem for a finite group.** Let `k` be an infinite field, `K` a field
extension of `k` and `D` a finite group whose order is non-zero in `k`. If two finite-dimensional
representations `ρ` on `V` and `σ` on `W` of `D` over `k` become isomorphic over `K`, they are
isomorphic over `k`. -/
theorem exists_equivariant_linearEquiv_of_baseChange (hD : (Fintype.card D : k) ≠ 0)
    (ρ : Representation k D V) (σ : Representation k D W) (K : Type*) [Field K] [Algebra k K]
    (E : K ⊗[k] V ≃ₗ[K] K ⊗[k] W)
    (hE : ∀ g : D, E.toLinearMap ∘ₗ (ρ g).baseChange K = (σ g).baseChange K ∘ₗ E.toLinearMap) :
    ∃ e : V ≃ₗ[k] W, ∀ g : D, e.toLinearMap ∘ₗ ρ g = σ g ∘ₗ e.toLinearMap := by
  classical
  -- Bases of `V` and `W` with the same index set.
  have hVW : finrank k W = finrank k V := by
    rw [← Module.finrank_baseChange (R := K) (S := k) (M' := W),
      ← Module.finrank_baseChange (R := K) (S := k) (M' := V)]
    exact E.finrank_eq.symm
  let n := finrank k V
  let bV : Basis (Fin n) k V := Module.finBasisOfFinrankEq k V rfl
  let bW : Basis (Fin n) k W := Module.finBasisOfFinrankEq k W hVW
  let BV := Algebra.TensorProduct.basis K bV
  let BW := Algebra.TensorProduct.basis K bW
  -- The matrix of the given isomorphism, the matrix units and their averages.
  let M : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix BV BW E.toLinearMap
  let θ : Fin n × Fin n → V →ₗ[k] W := fun p ↦ Matrix.toLin bV bW (Matrix.single p.1 p.2 1)
  let φ : Fin n × Fin n → V →ₗ[k] W := fun p ↦ averageLin (fun g ↦ ρ g) (fun g ↦ σ g) (θ p)
  let N : Fin n × Fin n → Matrix (Fin n) (Fin n) k := fun p ↦ LinearMap.toMatrix bV bW (φ p)
  have hK : (Fintype.card D : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero _).2 hD
  -- The given isomorphism is a combination of the matrix units ...
  have hE_units : E.toLinearMap = ∑ p : Fin n × Fin n, M p.1 p.2 • (θ p).baseChange K := by
    apply (LinearMap.toMatrix BV BW).injective
    rw [map_sum]
    have h1 (p : Fin n × Fin n) : LinearMap.toMatrix BV BW (M p.1 p.2 • (θ p).baseChange K) =
        Matrix.single p.1 p.2 (M p.1 p.2) := by
      rw [map_smul, LinearMap.toMatrix_baseChange, LinearMap.toMatrix_toLin]
      ext i j
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.single_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun p _ ↦ h1 p, Fintype.sum_prod_type]
    exact Matrix.matrix_eq_sum_single M
  -- ... hence of their averages.
  have hE_avg : E.toLinearMap = ∑ p : Fin n × Fin n, M p.1 p.2 • (φ p).baseChange K := by
    have h1 := averageLin_eq_self hK (fun g ↦ (ρ g).baseChange K) (fun g ↦ (σ g).baseChange K)
      (fun g ↦ by
        rw [← LinearMap.baseChange_comp, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel,
          map_one]
        exact LinearMap.baseChange_id)
      E.toLinearMap hE
    rw [← h1]
    conv_lhs => rw [hE_units]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, baseChange_averageLin]
  -- The determinant polynomial.
  let P : MvPolynomial (Fin n × Fin n) k :=
    (∑ p : Fin n × Fin n, (MvPolynomial.X p : MvPolynomial (Fin n × Fin n) k) •
      (N p).map MvPolynomial.C).det
  -- It does not vanish at the point of `K` given by the matrix of `E`.
  have hM : (∑ p : Fin n × Fin n, M p.1 p.2 • (N p).map (algebraMap k K)) = M := by
    have h1 : LinearMap.toMatrix BV BW E.toLinearMap =
        ∑ p : Fin n × Fin n, M p.1 p.2 • (N p).map (algebraMap k K) := by
      conv_lhs => rw [hE_avg]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, LinearMap.toMatrix_baseChange]
    exact h1.symm
  have hM_det : M.det ≠ 0 := by
    have h1 : M * LinearMap.toMatrix BW BV E.symm.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix_comp BW BV BW, LinearEquiv.comp_symm, LinearMap.toMatrix_id]
    intro h0
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
    exact zero_ne_one h2
  have hP : P ≠ 0 := by
    intro h0
    have h1 := aeval_det_sum_smul N K fun p ↦ M p.1 p.2
    change MvPolynomial.aeval (fun p : Fin n × Fin n ↦ M p.1 p.2) P = _ at h1
    rw [h0, map_zero, hM] at h1
    exact hM_det h1.symm
  -- So it does not vanish at some point of `k`.
  obtain ⟨a, ha⟩ : ∃ a : Fin n × Fin n → k, MvPolynomial.eval a P ≠ 0 := by
    by_contra hcon
    exact hP (MvPolynomial.funext fun a ↦ by
      rw [map_zero]
      by_contra h1
      exact hcon ⟨a, h1⟩)
  let φ₀ : V →ₗ[k] W := ∑ p : Fin n × Fin n, a p • φ p
  have hφ₀ : (LinearMap.toMatrix bV bW φ₀).det ≠ 0 := by
    have h1 := aeval_det_sum_smul N k a
    change MvPolynomial.aeval a P = _ at h1
    have h2 : (∑ p : Fin n × Fin n, a p • (N p).map (algebraMap k k)) =
        LinearMap.toMatrix bV bW φ₀ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul]
      refine congrArg _ ?_
      ext i j
      rfl
    rw [h2, MvPolynomial.aeval_eq_eval] at h1
    rw [← h1]
    exact ha
  refine ⟨LinearEquiv.ofIsUnitDet (isUnit_iff_ne_zero.2 hφ₀), fun g ↦ ?_⟩
  rw [LinearEquiv.coe_ofIsUnitDet]
  change (∑ p : Fin n × Fin n, a p • φ p) ∘ₗ ρ g = σ g ∘ₗ ∑ p : Fin n × Fin n, a p • φ p
  ext v
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_
  exact (LinearMap.congr_fun (comp_averageLin ρ σ (θ p) g) v).symm

end Main

/-! ### Lattices: from the larger field to the smaller one -/

section Lattice

variable {R : Type*} [CommRing R] {k : Type*} [Field k] [Algebra R k]
  (K : Type*) [Field K] [Algebra k K] [Algebra R K] [IsScalarTower R k K]
  {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- Extension of scalars in two steps and in one step give the same map, through
`cancelBaseChange`. -/
lemma cancelBaseChange_baseChange_baseChange (f : M →ₗ[R] M') (x : K ⊗[k] (k ⊗[R] M)) :
    AlgebraTensorModule.cancelBaseChange R k K K M' ((f.baseChange k).baseChange K x) =
      f.baseChange K (AlgebraTensorModule.cancelBaseChange R k K K M x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a y =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [tmul_add, map_add, map_add, hy, hz, map_add, map_add]
    | tmul b m =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        AlgebraTensorModule.cancelBaseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul,
        LinearMap.baseChange_tmul]

variable {D : Type*} [Group D] [Fintype D] [Infinite k] [Module.Finite R M] [Module.Finite R M']

/-- The representation obtained by extension of scalars. -/
def repBaseChange (A : Type*) [CommRing A] [Algebra R A] (ρ : Representation R D M) :
    Representation A D (A ⊗[R] M) where
  toFun g := (ρ g).baseChange A
  map_one' := by
    rw [map_one]
    exact LinearMap.baseChange_id
  map_mul' g h := by
    rw [map_mul]
    exact LinearMap.baseChange_mul _ _

/-- **Noether–Deuring for lattices.** Let `M`, `M'` be finitely generated modules over `R` with an
action of the finite group `D`, and `k ⊆ K` fields over `R`, `k` infinite, with `|D| ≠ 0` in `k`.
If `K ⊗ M` and `K ⊗ M'` are isomorphic by a `D`-equivariant `K`-linear map, then `k ⊗ M` and
`k ⊗ M'` are isomorphic by a `D`-equivariant `k`-linear map. (For `R = ℤ`, `k = ℚ`, `K = ℝ`: an
isomorphism given by logarithms over `ℝ` descends to `ℚ`.) -/
theorem exists_equivariant_linearEquiv_baseChange_of_baseChange (hD : (Fintype.card D : k) ≠ 0)
    (ρ : Representation R D M) (σ : Representation R D M') (E : K ⊗[R] M ≃ₗ[K] K ⊗[R] M')
    (hE : ∀ g : D, E.toLinearMap ∘ₗ (ρ g).baseChange K = (σ g).baseChange K ∘ₗ E.toLinearMap) :
    ∃ e : k ⊗[R] M ≃ₗ[k] k ⊗[R] M',
      ∀ g : D, e.toLinearMap ∘ₗ (ρ g).baseChange k = (σ g).baseChange k ∘ₗ e.toLinearMap := by
  let cM := AlgebraTensorModule.cancelBaseChange R k K K M
  let cM' := AlgebraTensorModule.cancelBaseChange R k K K M'
  let E' : K ⊗[k] (k ⊗[R] M) ≃ₗ[K] K ⊗[k] (k ⊗[R] M') := cM ≪≫ₗ E ≪≫ₗ cM'.symm
  refine exists_equivariant_linearEquiv_of_baseChange hD (repBaseChange k ρ) (repBaseChange k σ)
    K E' fun g ↦ ?_
  refine LinearMap.ext fun y ↦ ?_
  change cM'.symm (E (cM (((ρ g).baseChange k).baseChange K y))) =
    ((σ g).baseChange k).baseChange K (cM'.symm (E (cM y)))
  rw [cancelBaseChange_baseChange_baseChange K (ρ g)]
  have h1 := LinearMap.congr_fun (hE g) (cM y)
  change E ((ρ g).baseChange K (cM y)) = (σ g).baseChange K (E (cM y)) at h1
  rw [h1]
  apply cM'.injective
  rw [LinearEquiv.apply_symm_apply, cancelBaseChange_baseChange_baseChange K (σ g),
    LinearEquiv.apply_symm_apply]

end Lattice

/-! ### From equivariant maps to maps of modules over the group ring -/

section GroupRing

variable {k : Type*} [CommRing k] {D : Type*} [Group D]
  {V W : Type*} [AddCommGroup V] [Module k V] [Module (MonoidAlgebra k D) V]
  [IsScalarTower k (MonoidAlgebra k D) V] [AddCommGroup W] [Module k W]
  [Module (MonoidAlgebra k D) W] [IsScalarTower k (MonoidAlgebra k D) W]

/-- A `k`-linear equivalence between modules over the group ring `k[D]` that commutes with the
group elements is `k[D]`-linear. -/
def linearEquivMonoidAlgebraOfEquivariant (e : V ≃ₗ[k] W)
    (he : ∀ (g : D) (v : V),
      e (MonoidAlgebra.single g (1 : k) • v) = MonoidAlgebra.single g (1 : k) • e v) :
    V ≃ₗ[MonoidAlgebra k D] W :=
  { e with
    map_smul' := fun r v ↦ by
      change e (r • v) = r • e v
      induction r using MonoidAlgebra.induction_linear with
      | zero => rw [zero_smul, zero_smul, map_zero]
      | add r₁ r₂ h₁ h₂ => rw [add_smul, add_smul, map_add, h₁, h₂]
      | single g c =>
        have h1 : (MonoidAlgebra.single g c : MonoidAlgebra k D) =
            c • MonoidAlgebra.single g (1 : k) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [h1, smul_assoc, smul_assoc, map_smul, he] }

@[simp]
lemma linearEquivMonoidAlgebraOfEquivariant_apply (e : V ≃ₗ[k] W)
    (he : ∀ (g : D) (v : V),
      e (MonoidAlgebra.single g (1 : k) • v) = MonoidAlgebra.single g (1 : k) • e v) (v : V) :
    linearEquivMonoidAlgebraOfEquivariant e he v = e v := rfl

end GroupRing

end New
