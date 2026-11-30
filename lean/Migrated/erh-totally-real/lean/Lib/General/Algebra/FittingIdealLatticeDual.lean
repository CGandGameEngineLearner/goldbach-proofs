import Lib.General.Algebra.FittingIdealDual

/-!
# The Fitting ideal of the transpose of a square presentation

Let `O` be a commutative ring and `R` a commutative `O`-algebra with a Frobenius basis (for
instance a group ring `O[G]` with the coefficient of `1` as trace). Let `P`, `Q` be free
`R`-modules with bases `e`, `f` indexed by the same finite type and `D : P → Q` an `R`-linear map
with matrix `M`. The `O`-linear dual `Hom_O(P, O)` is again free over `R`, and the cokernel of the
dual map `Hom_O(Q, O) → Hom_O(P, O)` is presented by the transpose of `M`. If `R` acts on the dual
through a ring automorphism `σ`, `(r • φ) x = φ (σ r • x)` — for `σ` the inversion of a group
ring this is the contragredient action — then the Fitting ideal of that cokernel is
`(σ⁻¹ (det M))`.

* `New.Selmer.dualOfVec`: the `O`-linear map `R ^ n → Hom_O(P, O)`, `v ↦ (x ↦ tr (∑ v i * x i))`.
* `New.Selmer.dualOfVec_bijective`: it is bijective.
* `New.Selmer.dualOfVec_comp`: the dual of `D` corresponds to the transpose matrix.
* `New.Selmer.exists_generators_of_dual_quotient`: in that situation, generators of `N'` (the
  classes of the dual basis) whose relations are exactly the rows of `σ⁻¹ (M)`.
* `New.Selmer.fitt_eq_span_of_dual_quotient`: for a module `N'` with an `O`-linear identification
  with `Hom_O(P, O) / Hom_O(Q, O) ∘ D` under which `r` acts as `φ ↦ φ ∘ (σ r • ·)`,
  `Fitt_R(N') = (σ⁻¹ (det M))`.
* `New.Selmer.fitt_eq_span_groupRingInv_det_of_dual_quotient`: the case of a group ring `O[G]` with
  the contragredient action `(g • φ) x = φ (g⁻¹ • x)`: `Fitt_{O[G]}(N') = ((det M)^#)`.

## Relation to the literature

This is the statement `Fitt_{R^#}(M^tr) = Fitt_R(M)^#` for the transpose of a quadratically
presented module (Dasgupta–Kakde, On the Brumer–Stark conjecture, Ann. of Math. 197 (2023),
Lemma 6.2 and Appendix A; Burns–Kurihara–Sano), with the contragredient convention of §3.1 of
loc. cit., which is the one of the Selmer module.
-/

noncomputable section

namespace New.Selmer

open Matrix Submodule

section LatticeDual

variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] (F : FrobeniusBasis O R)

/-- The coordinates in the basis of a Frobenius basis are given by the trace against the dual
family. -/
lemma FrobeniusBasis.repr_eq_tr (r : R) (i : F.κ) : F.b.repr r i = F.tr (F.dual i * r) := by
  conv_rhs => rw [← F.b.sum_repr r]
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single i]
  · rw [mul_smul_comm, map_smul, F.tr_mul_eq, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [mul_smul_comm, map_smul, F.tr_mul_eq, ite_eq_right (Ne.symm hj), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

variable {P : Type} [AddCommGroup P] [Module O P] [Module R P] [IsScalarTower O R P]
  {Q : Type} [AddCommGroup Q] [Module O Q] [Module R Q] [IsScalarTower O R Q]
  {n : Type} [Fintype n] [DecidableEq n]

/-- The `O`-linear functional on a free `R`-module with basis `e` attached to a vector `v`:
`x ↦ tr (∑ i, v i * x i)`, `x i` the coordinates of `x`. -/
def dualOfVec (e : Module.Basis n R P) : (n → R) →ₗ[O] (P →ₗ[O] O) where
  toFun v :=
    { toFun := fun x ↦ F.tr (v ⬝ᵥ e.equivFun x)
      map_add' := fun x y ↦ by rw [map_add, dotProduct_add, map_add]
      map_smul' := fun c x ↦ by
        have h1 : e.equivFun (c • x) = c • e.equivFun x :=
          (e.equivFun : P →ₗ[R] n → R).map_smul_of_tower c x
        rw [h1, dotProduct_smul, map_smul, RingHom.id_apply] }
  map_add' v w := LinearMap.ext fun x ↦ by
    change F.tr ((v + w) ⬝ᵥ e.equivFun x) = F.tr (v ⬝ᵥ e.equivFun x) + F.tr (w ⬝ᵥ e.equivFun x)
    rw [add_dotProduct, map_add]
  map_smul' c v := LinearMap.ext fun x ↦ by
    change F.tr ((c • v) ⬝ᵥ e.equivFun x) = c • F.tr (v ⬝ᵥ e.equivFun x)
    rw [smul_dotProduct, map_smul]

omit [DecidableEq n] in
lemma dualOfVec_apply (e : Module.Basis n R P) (v : n → R) (x : P) :
    dualOfVec F e v x = F.tr (v ⬝ᵥ e.equivFun x) := rfl

omit [DecidableEq n] in
/-- Multiplying the vector by `r` is precomposing the functional with multiplication by `r`. -/
lemma dualOfVec_smul (e : Module.Basis n R P) (r : R) (v : n → R) (x : P) :
    dualOfVec F e (r • v) x = dualOfVec F e v (r • x) := by
  rw [dualOfVec_apply, dualOfVec_apply, map_smul, smul_dotProduct, dotProduct_smul]

/-- The dual of a linear map corresponds to the transpose of its matrix. -/
lemma dualOfVec_comp (e : Module.Basis n R P) (f : Module.Basis n R Q) (D : P →ₗ[R] Q)
    (w : n → R) (x : P) :
    dualOfVec F f w (D x) = dualOfVec F e ((LinearMap.toMatrix e f D)ᵀ *ᵥ w) x := by
  rw [dualOfVec_apply, dualOfVec_apply, mulVec_transpose, ← dotProduct_mulVec]
  congr 2
  exact (LinearMap.toMatrix_mulVec_repr e f D x).symm

lemma dualOfVec_injective (e : Module.Basis n R P) : Function.Injective (dualOfVec F e) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h_all (i : n) : v i = 0 := by
    apply F.b.repr.injective
    ext j
    rw [map_zero, Finsupp.zero_apply, F.repr_eq_tr]
    have h2 : v ⬝ᵥ e.equivFun (e i) = v i := by
      rw [dotProduct, Finset.sum_eq_single i]
      · rw [Module.Basis.equivFun_self, ite_eq_left rfl, mul_one]
      · intro l _ hl
        rw [Module.Basis.equivFun_self, ite_eq_right (Ne.symm hl), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have h1 := LinearMap.congr_fun hv (F.dual j • e i)
    rw [dualOfVec_apply, map_smul, dotProduct_smul, h2, smul_eq_mul, LinearMap.zero_apply] at h1
    exact h1
  exact funext h_all

omit [DecidableEq n] in
lemma dualOfVec_surjective (e : Module.Basis n R P) : Function.Surjective (dualOfVec F e) := by
  intro φ
  refine ⟨fun i ↦ ∑ j, φ (F.b j • e i) • F.dual j, LinearMap.ext fun x ↦ ?_⟩
  rw [dualOfVec_apply]
  have hx : φ x = ∑ i, φ (e.equivFun x i • e i) := by
    rw [← map_sum, e.sum_equivFun]
  have h_term (i : n) : F.tr ((∑ j, φ (F.b j • e i) • F.dual j) * e.equivFun x i) =
      φ (e.equivFun x i • e i) := by
    rw [Finset.sum_mul, map_sum]
    have h1 : e.equivFun x i • e i = ∑ j, F.b.repr (e.equivFun x i) j • (F.b j • e i) := by
      conv_lhs => rw [← F.b.sum_repr (e.equivFun x i), Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ smul_assoc _ _ _
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hL : F.tr ((φ (F.b j • e i) • F.dual j) * e.equivFun x i) =
        φ (F.b j • e i) * F.b.repr (e.equivFun x i) j := by
      rw [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul, F.repr_eq_tr]
    have hR : φ (F.b.repr (e.equivFun x i) j • (F.b j • e i)) =
        F.b.repr (e.equivFun x i) j * φ (F.b j • e i) := by
      rw [LinearMap.map_smul, smul_eq_mul]
    rw [hL, hR, mul_comm]
  rw [hx, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h_term i

lemma dualOfVec_bijective (e : Module.Basis n R P) : Function.Bijective (dualOfVec F e) :=
  ⟨dualOfVec_injective F e, dualOfVec_surjective F e⟩

include F in
/-- **Generators and relations of the transpose.** In the situation of
`fitt_eq_span_of_dual_quotient`, the classes `φ i` of the dual basis functionals generate `N'`,
and their relations are exactly the rows of the matrix `σ⁻¹ (M)`, `M` the matrix of `D`. -/
theorem exists_generators_of_dual_quotient (σ : R ≃+* R) (e : Module.Basis n R P)
    (f : Module.Basis n R Q) (D : P →ₗ[R] Q) {N' : Type*} [AddCommGroup N'] [Module O N']
    [Module R N']
    (Θ : N' ≃ₗ[O] (P →ₗ[O] O) ⧸ LinearMap.range (LinearMap.lcomp O O (D.restrictScalars O)))
    (hΘ : ∀ (r : R) (y : N') (ψ : P →ₗ[O] O), Θ y = Submodule.Quotient.mk ψ →
      Θ (r • y) = Submodule.Quotient.mk (ψ ∘ₗ Algebra.lsmul O O P (σ r))) :
    ∃ φ : n → N', span R (Set.range φ) = ⊤ ∧
      relations R φ = span R (Set.range fun i : n ↦ (LinearMap.toMatrix e f D).map σ.symm i) ∧
      ∀ i, Θ (φ i) = Submodule.Quotient.mk (dualOfVec F e (Pi.single i 1)) := by
  set M := LinearMap.toMatrix e f D with hM
  let A : Matrix n n R := M.map σ.symm
  let φ : n → N' := fun i ↦ Θ.symm (Submodule.Quotient.mk (dualOfVec F e (Pi.single i 1)))
  -- A combination `∑ c i • φ i` is the class of the functional attached to `σ ∘ c`.
  have h_term (c : R) (i : n) :
      c • φ i = Θ.symm (Submodule.Quotient.mk (dualOfVec F e (Pi.single i (σ c)))) := by
    apply Θ.injective
    rw [LinearEquiv.apply_symm_apply,
      hΘ c (φ i) (dualOfVec F e (Pi.single i 1)) (LinearEquiv.apply_symm_apply _ _)]
    congr 1
    refine LinearMap.ext fun x ↦ ?_
    change dualOfVec F e (Pi.single i 1) (σ c • x) = dualOfVec F e (Pi.single i (σ c)) x
    rw [← dualOfVec_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have h_sum (c : n → R) :
      ∑ i, c i • φ i = Θ.symm (Submodule.Quotient.mk (dualOfVec F e fun i ↦ σ (c i))) := by
    have h1 : (fun i ↦ σ (c i)) = ∑ i, Pi.single i (σ (c i)) :=
      (Finset.univ_sum_single fun i ↦ σ (c i)).symm
    rw [h1, map_sum, ← Submodule.mkQ_apply, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ h_term (c i) i
  have hφ : span R (Set.range φ) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨ψ, hψ⟩ := Submodule.Quotient.mk_surjective _ (Θ y)
    obtain ⟨v, rfl⟩ := dualOfVec_surjective F e ψ
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i ↦ σ.symm (v i), ?_⟩
    rw [h_sum]
    simp only [RingEquiv.apply_symm_apply]
    rw [hψ, LinearEquiv.symm_apply_apply]
  have hA : relations R φ = span R (Set.range fun i : n ↦ A i) := by
    ext c
    rw [mem_relations, h_sum, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨ψ, hψ⟩
      obtain ⟨w, rfl⟩ := dualOfVec_surjective F f ψ
      have h1 : dualOfVec F e (Mᵀ *ᵥ w) = dualOfVec F e fun i ↦ σ (c i) := by
        rw [← hψ]
        exact LinearMap.ext fun x ↦ (dualOfVec_comp F e f D w x).symm
      have h2 := dualOfVec_injective F e h1
      refine ⟨fun j ↦ σ.symm (w j), funext fun i ↦ ?_⟩
      have h3 : σ (c i) = ∑ j, M j i * w j := (congrFun h2 i).symm
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, A, Matrix.map_apply]
      rw [← σ.symm_apply_apply (c i), h3, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_comm]
    · rintro ⟨w', hw'⟩
      refine ⟨dualOfVec F f fun j ↦ σ (w' j), LinearMap.ext fun x ↦ ?_⟩
      change dualOfVec F f (fun j ↦ σ (w' j)) (D x) = dualOfVec F e (fun i ↦ σ (c i)) x
      rw [dualOfVec_comp F e f D]
      congr 2
      funext i
      have h3 := congrFun hw' i
      rw [Finset.sum_apply] at h3
      simp only [Pi.smul_apply, smul_eq_mul, A, Matrix.map_apply] at h3
      rw [← h3, map_sum]
      change ∑ j, M j i * σ (w' j) = _
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, σ.apply_symm_apply, mul_comm]
  exact ⟨φ, hφ, hA, fun i ↦ LinearEquiv.apply_symm_apply _ _⟩

include F in
/-- **The Fitting ideal of the transpose.** Let `P`, `Q` be free `R`-modules with bases `e`, `f`
indexed by `n`, `D : P → Q` an `R`-linear map and `σ` a ring automorphism of `R`. Let `N'` be an
`R`-module with an `O`-linear identification `Θ` with the cokernel of
`Hom_O(Q, O) → Hom_O(P, O)`, `ψ ↦ ψ ∘ D`, under which multiplication by `r` on `N'` is
`φ ↦ φ ∘ (σ r • ·)`. Then `Fitt_R(N') = (σ⁻¹ (det M))`, `M` the matrix of `D`. -/
theorem fitt_eq_span_of_dual_quotient (σ : R ≃+* R) (e : Module.Basis n R P)
    (f : Module.Basis n R Q) (D : P →ₗ[R] Q) {N' : Type*} [AddCommGroup N'] [Module O N']
    [Module R N'] [Module.Finite R N']
    (Θ : N' ≃ₗ[O] (P →ₗ[O] O) ⧸ LinearMap.range (LinearMap.lcomp O O (D.restrictScalars O)))
    (hΘ : ∀ (r : R) (y : N') (ψ : P →ₗ[O] O), Θ y = Submodule.Quotient.mk ψ →
      Θ (r • y) = Submodule.Quotient.mk (ψ ∘ₗ Algebra.lsmul O O P (σ r))) :
    fitt R N' = Ideal.span {σ.symm (LinearMap.toMatrix e f D).det} := by
  obtain ⟨φ, hφ, hA, -⟩ := exists_generators_of_dual_quotient F σ e f D Θ hΘ
  rw [fitt_eq_span_det φ hφ _ hA]
  congr 2
  exact (RingHom.map_det σ.symm.toRingHom (LinearMap.toMatrix e f D)).symm

end LatticeDual

section GroupRing

variable {O G : Type} [CommRing O] [CommGroup G] [Fintype G] [DecidableEq G]
  {P : Type} [AddCommGroup P] [Module O P] [Module (MonoidAlgebra O G) P]
  [IsScalarTower O (MonoidAlgebra O G) P]
  {Q : Type} [AddCommGroup Q] [Module O Q] [Module (MonoidAlgebra O G) Q]
  [IsScalarTower O (MonoidAlgebra O G) Q]
  {n : Type} [Fintype n] [DecidableEq n]

/-- **Generators and relations of the transpose over a group ring, contragredient action.** In
the situation of `fitt_eq_span_groupRingInv_det_of_dual_quotient`: `N'` has generators indexed by
`n` whose relations are exactly the rows of `M^#`, `M` the matrix of `D` and `#` the inversion of
the group ring. -/
theorem exists_generators_groupRingInv_of_dual_quotient (e : Module.Basis n (MonoidAlgebra O G) P)
    (f : Module.Basis n (MonoidAlgebra O G) Q) (D : P →ₗ[MonoidAlgebra O G] Q) {N' : Type*}
    [AddCommGroup N'] [Module O N'] [Module (MonoidAlgebra O G) N']
    [IsScalarTower O (MonoidAlgebra O G) N']
    (Θ : N' ≃ₗ[O] (P →ₗ[O] O) ⧸ LinearMap.range (LinearMap.lcomp O O (D.restrictScalars O)))
    (hΘ : ∀ (g : G) (y : N') (ψ : P →ₗ[O] O), Θ y = Submodule.Quotient.mk ψ →
      Θ (MonoidAlgebra.single g (1 : O) • y) =
        Submodule.Quotient.mk (ψ ∘ₗ Algebra.lsmul O O P (MonoidAlgebra.single g⁻¹ (1 : O)))) :
    ∃ φ : n → N', span (MonoidAlgebra O G) (Set.range φ) = ⊤ ∧
      relations (MonoidAlgebra O G) φ = span (MonoidAlgebra O G)
        (Set.range fun i : n ↦ (LinearMap.toMatrix e f D).map (groupRingInv O G) i) := by
  have h_smul (c : O) (r : MonoidAlgebra O G) :
      groupRingInv O G (c • r) = c • groupRingInv O G r := by
    change MonoidAlgebra.mapDomain (fun y : G ↦ y⁻¹) (c • r) =
      c • MonoidAlgebra.mapDomain (fun y : G ↦ y⁻¹) r
    exact MonoidAlgebra.mapDomain_smul _ c r
  have h_all : ∀ (r : MonoidAlgebra O G) (y : N') (ψ : P →ₗ[O] O),
      Θ y = Submodule.Quotient.mk ψ →
      Θ (r • y) = Submodule.Quotient.mk (ψ ∘ₗ Algebra.lsmul O O P (groupRingInv O G r)) := by
    intro r y ψ hy
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      rw [groupRingInv_of]
      exact hΘ g y ψ hy
    | add r s hr hs =>
      rw [add_smul, map_add, hr, hs, map_add, map_add, LinearMap.comp_add]
      rfl
    | smul c r hr =>
      rw [smul_assoc, map_smul, hr, h_smul, map_smul, LinearMap.comp_smul]
      rfl
  obtain ⟨φ, hφ, hA, -⟩ := exists_generators_of_dual_quotient (groupRingFrobeniusBasis O G)
    (groupRingInv O G) e f D Θ h_all
  exact ⟨φ, hφ, hA⟩

/-- **The Fitting ideal of the transpose over a group ring, contragredient action.** Let `P`, `Q`
be free `O[G]`-modules with bases indexed by `n`, `D : P → Q` an `O[G]`-linear map with matrix
`M`. Let `N'` be an `O[G]`-module with an `O`-linear identification `Θ` with the cokernel of
`Hom_O(Q, O) → Hom_O(P, O)` under which `g ∈ G` acts on `N'` as `φ ↦ φ ∘ (g⁻¹ • ·)`. Then
`Fitt_{O[G]}(N') = ((det M)^#)`, where `#` is the inversion `g ↦ g⁻¹` of the group ring. -/
theorem fitt_eq_span_groupRingInv_det_of_dual_quotient (e : Module.Basis n (MonoidAlgebra O G) P)
    (f : Module.Basis n (MonoidAlgebra O G) Q) (D : P →ₗ[MonoidAlgebra O G] Q) {N' : Type*}
    [AddCommGroup N'] [Module O N'] [Module (MonoidAlgebra O G) N']
    [IsScalarTower O (MonoidAlgebra O G) N'] [Module.Finite (MonoidAlgebra O G) N']
    (Θ : N' ≃ₗ[O] (P →ₗ[O] O) ⧸ LinearMap.range (LinearMap.lcomp O O (D.restrictScalars O)))
    (hΘ : ∀ (g : G) (y : N') (ψ : P →ₗ[O] O), Θ y = Submodule.Quotient.mk ψ →
      Θ (MonoidAlgebra.single g (1 : O) • y) =
        Submodule.Quotient.mk (ψ ∘ₗ Algebra.lsmul O O P (MonoidAlgebra.single g⁻¹ (1 : O)))) :
    fitt (MonoidAlgebra O G) N' =
      Ideal.span {groupRingInv O G (LinearMap.toMatrix e f D).det} := by
  have h_smul (c : O) (r : MonoidAlgebra O G) :
      groupRingInv O G (c • r) = c • groupRingInv O G r := by
    change MonoidAlgebra.mapDomain (fun y : G ↦ y⁻¹) (c • r) =
      c • MonoidAlgebra.mapDomain (fun y : G ↦ y⁻¹) r
    exact MonoidAlgebra.mapDomain_smul _ c r
  have h_all : ∀ (r : MonoidAlgebra O G) (y : N') (ψ : P →ₗ[O] O),
      Θ y = Submodule.Quotient.mk ψ →
      Θ (r • y) = Submodule.Quotient.mk (ψ ∘ₗ Algebra.lsmul O O P (groupRingInv O G r)) := by
    intro r y ψ hy
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      rw [groupRingInv_of]
      exact hΘ g y ψ hy
    | add r s hr hs =>
      rw [add_smul, map_add, hr, hs, map_add, map_add, LinearMap.comp_add]
      rfl
    | smul c r hr =>
      rw [smul_assoc, map_smul, hr, h_smul, map_smul, LinearMap.comp_smul]
      rfl
  have h := fitt_eq_span_of_dual_quotient (groupRingFrobeniusBasis O G) (groupRingInv O G) e f D
    Θ h_all
  rw [h]
  rfl

end GroupRing

end New.Selmer
