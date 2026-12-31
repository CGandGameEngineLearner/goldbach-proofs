import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalUnconditional.V104

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H00PlaneModel
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Definitions/Curve/PlaneModel.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open IntermediateField MvPolynomial

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

structure IsIrreducibleEquation (G : MvPolynomial (Fin 2) k) (x y : K) : Prop where

  irreducible : Irreducible G

  transcendental : Transcendental k x

  aeval_eq_zero : aeval ![x, y] G = 0

structure IsPlaneModel (G : MvPolynomial (Fin 2) k) (x y : K) :
    Prop extends IsIrreducibleEquation G x y where

  adjoin_eq_top : k⟮x, y⟯ = ⊤

end Curve
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H02Basis
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Differential/Basis.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Module Set Submodule

namespace Curve

variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] {x y : K} {n : ℕ} {q : κ → K}

variable (k) in

structure IsPluricanonicalBasis (x : K) (n : ℕ) (q : κ → K) : Prop where

  linearIndependent : LinearIndependent k q

  span_eq : span k (range q) = pluricanonical k x n

theorem basis_isPluricanonicalBasis (e : Basis κ k (pluricanonical k x n)) :
    IsPluricanonicalBasis k x n (e · : κ → K) where
  linearIndependent := e.linearIndependent.map' _ (ker_subtype _)
  span_eq := (span_range_subtype_eq_top_iff _ fun i ↦ (e i).2).1 e.span_eq

variable (k x n) in

theorem exists_isPluricanonicalBasis [IsFunctionField k K] :
    ∃ r, ∃ q : Fin r → K, IsPluricanonicalBasis k x n q :=
  ⟨_, _, basis_isPluricanonicalBasis (finBasis k (pluricanonical k x n))⟩

namespace IsPluricanonicalBasis

theorem finrank_eq {r : ℕ} {q : Fin r → K} (hq : IsPluricanonicalBasis k x n q) :
    finrank k (pluricanonical k x n) = r := by
  rw [← hq.span_eq, finrank_span_eq_card hq.linearIndependent, Fintype.card_fin]

variable (hq : IsPluricanonicalBasis k x n q)
include hq

theorem mem (i : κ) : q i ∈ pluricanonical k x n := hq.span_eq ▸ subset_span ⟨i, rfl⟩

open scoped Matrix.Module in

theorem exists_det_ne_zero [Fintype κ] [DecidableEq κ] {q' : κ → K}
    (hq' : IsPluricanonicalBasis k x n q') :
    ∃ g : Matrix κ κ k, g.det ≠ 0 ∧ q' = g • q := by
  obtain ⟨g, ne, eq⟩ :=
    hq'.linearIndependent.exists_det_ne_zero_of_mem_span fun i ↦ hq.span_eq.ge (hq'.mem i)
  exact ⟨g, ne, (funext eq).symm⟩

theorem of_coordinate [PerfectField k] [IsFunctionField k K] (hx : diff k x ≠ 0)
    (hy : diff k y ≠ 0) :
    IsPluricanonicalBasis k y n (q · * derivation k y x ^ n) := by

  let μ : K ≃ₗ[k] K :=
    (Units.mk0 _ (pow_ne_zero n (derivation_ne_zero hy hx))).mulRightLinearEquiv k
  refine ⟨hq.linearIndependent.map' _ μ.ker, ?_⟩
  ext ψ
  obtain ⟨φ, rfl⟩ := μ.surjective ψ
  calc μ φ ∈ span k (range (μ ∘ q)) ↔ φ ∈ pluricanonical k x n := by
        rw [range_comp, ← hq.span_eq]
        exact apply_mem_span_image_iff_mem_span μ.injective
    _ ↔ μ φ ∈ pluricanonical k y n := (mul_derivation_pow_mem_pluricanonical_iff hx hy).symm

end IsPluricanonicalBasis

end Curve
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H07Centre
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Extension/Centre.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open WithZero

namespace Curve.Place

variable {k K R : Type*} [Field k] [Field K] [Algebra k K] [CommRing R]

theorem isUnitIn_ring_iff {P : Place k K} {f : K} : IsUnitIn P.ring f ↔ P.1 f = 1 :=
  P.ring.valuation_eq_one_iff_isUnitIn.symm.trans
    P.1.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.symm

theorem ord_eq_zero_of_isUnitIn {P : Place k K} {f : K} (hf : IsUnitIn P.ring f) : P.ord f = 0 :=
  (P.1.ord_eq_zero_iff hf.ne_zero).2 (isUnitIn_ring_iff.1 hf)

section LocalRing

open FunctionField

variable {σ : Type*} {P Q : Place k K} {z : σ → K} {p : σ → k} {f : K}
  (hP : ∀ i, P ∈ fibre k (z i) (p i))
include hP

theorem specializesOver_of_mem_fibre : SpecializesOver k z p :=
  fun H zero ↦ fibre.unique (P.aeval_mem_fibre hP H) (by simp [mem_fibre, zero])

theorem exists_common_value (hf : f ∈ localAt (Algebra.adjoin k (.range z)) P.ring) :
    ∃ c, ∀ Q : Place k K, (∀ i, Q ∈ fibre k (z i) (p i)) → Q ∈ fibre k f c := by

  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨_, ⟨G, rfl⟩, unit, H, eq : H.aeval z = G.aeval z * f⟩ := hf
  replace unit : P.1 (G.aeval z) = 1 :=
    P.1.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.2 unit
  have ne : G.eval p ≠ 0 :=
    (P.valuation_lt_one_iff_of_mem_fibre (P.aeval_mem_fibre hP G)).not.1 unit.not_lt
  refine ⟨(G.eval p)⁻¹ * H.eval p, fun Q hQ ↦ ?_⟩
  simpa [eq, P.ne_zero_of_valuation_eq unit] using
    mul_mem_fibre (inv_mem_fibre (Q.aeval_mem_fibre hQ G) ne) (Q.aeval_mem_fibre hQ H)

theorem eq_of_common_values (hQ : ∀ i, Q ∈ fibre k (z i) (p i))
    (normal : (localAt (Algebra.adjoin k (.range z)) P.ring : Set K) = P.ring) : P = Q :=
  eq_of_ring_le fun _ hf ↦
    have ⟨_, value⟩ := exists_common_value hP (normal.ge hf)
    fibre.valuation_le_one (value Q hQ)

end LocalRing

variable [IsFunctionField k K]

theorem chevalley_exists_mem_fibre [Algebra k R] (φ : R →ₐ[k] K) (χ : R →ₐ[k] k)
    (ker_le : RingHom.ker φ ≤ RingHom.ker χ) : ∃ P : Place k K, ∀ r, P ∈ fibre k (φ r) (χ r) := by

  have prime := RingHom.ker_isPrime χ
  obtain ⟨V, hV⟩ := (RingHom.ker χ).exists_valuationSubring_lt_one_iff φ.toRingHom ker_le
  have close (r) : V.valuation (φ r - algebraMap k K (χ r)) < 1 := by
    simpa using (hV (r - algebraMap k R (χ r))).2
  have constants (c : k) : algebraMap k K c ∈ V := by simpa using (hV (algebraMap k R c)).1
  obtain ⟨P, le⟩ := exists_place_ring_le_valuationSubring V constants
  exact ⟨P, fun r ↦ P.valuation_ring_lt_one_iff.1
    (ValuationSubring.nonunits_le_nonunits.2 le (close r))⟩

theorem isEquiv_comap_of_pole {k' E : Type*} [Field k'] [Field E] [Algebra k' E]
    {P : Place k K} {Q : Place k' E} {φ : K →+* E} {f : K}
    (constants : (Q.ring.comap φ).IsOver k) (regular : f ∈ P.affineRing)
    (pole : 1 < Q.1 (φ f)) : (Q.1.comap φ).IsEquiv P.1 := by

  have proper : Q.ring.comap φ ≠ ⊤ := fun top ↦ pole.not_ge (top.ge trivial)
  obtain ⟨P', eq⟩ := (eq_top_or_exists_ring_eq _ constants).resolve_left proper
  obtain rfl : P' = P := by_contra fun ne ↦ pole.not_ge (eq.le (regular P' ne))
  exact (Valuation.isEquiv_iff_valuationSubring _ _).2 eq.symm

end Curve.Place
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H08Constant
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Extension/Constant.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open TensorProduct Submodule
open Field (IsDisjointCompositum)


theorem Submodule.mem_baseChange_iInf_comap {R R' M N I : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] [Module.Flat R R'] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Finite I] {f : I → M →ₗ[R] N} {P : I → Submodule R N} {t : R' ⊗[R] M}
    (mem : ∀ i, (f i).lTensor R' t ∈ (P i).baseChange R') :
    t ∈ (⨅ i, (P i).comap (f i)).baseChange R' := by

  classical
  cases nonempty_fintype I
  let q := LinearMap.pi fun i ↦ (P i).mkQ ∘ₗ f i
  have ker_eq : ⨅ i, (P i).comap (f i) = q.ker := by simp [q, LinearMap.ker_pi, LinearMap.ker_comp]

  have component (i) : piRight R R R' _ (q.lTensor R' t) i = 0 :=
    calc _ = (P i).mkQ.lTensor R' ((f i).lTensor R' t) := by
          exact t.inductionOn (by simp [q]) (by simp +contextual)
      _ = 0 := (Module.Flat.lTensor_exact R' (LinearMap.exact_subtype_mkQ (P i)) _).2 (mem i)
  have zero : q.lTensor R' t = 0 := (piRight R R R' _).map_eq_zero_iff.1 (funext component)

  rw [ker_eq]
  exact (Module.Flat.lTensor_exact R' q.exact_subtype_ker_map t).1 zero

namespace Curve

variable {k K k' E : Type*} [Field k] [Field K] [Field k'] [Field E] [Algebra k K] [Algebra k k']
  [Algebra k' E]

variable (k K k' E) in

abbrev IsConstantExtension (j : K →+* E := by exact algebraMap _ _) : Prop :=
  IsDisjointCompositum (algebraMap k k') j

namespace IsConstantExtension

theorem isFunctionField [IsFunctionField k K] [PerfectField k'] {j : K →+* E}
    (h : IsConstantExtension k K k' E j) : IsFunctionField k' E := by

  algebraize [(algebraMap k' E).comp (algebraMap k k')]
  have : Algebra.EssFiniteType k' E :=
    .of_adjoin_range_eq_top (j := ⟨j, h.commutes⟩) inferInstance h.adjoin_eq_top
  obtain ⟨t, ht⟩ := ‹IsFunctionField k K›
  exact .of_trdeg_eq_one <| by
    simpa using (h.isTranscendenceBasis ht.isTranscendenceBasis).lift_cardinalMk_eq_trdeg.symm

variable [Algebra K E] (h : IsConstantExtension k K k' E)
include h

theorem exists_isScalarTower : ∃ _ : Algebra k E, IsScalarTower k k' E ∧ IsScalarTower k K E :=
  let := ((algebraMap k' E).comp (algebraMap k k')).toAlgebra
  ⟨_, .of_algebraMap_eq' rfl, .of_algebraMap_eq fun c ↦ (h.commutes c).symm⟩

variable {R : Type*} (R' : Type*) [CommRing R] [CommRing R'] [Algebra R k] [IsFractionRing R k]
  [Algebra R' k'] [FaithfulSMul R' k'] [Algebra R R'] [Algebra R K] [Algebra R E] [Algebra R' E]
  [IsScalarTower R k K] [IsScalarTower R K E] [IsScalarTower R R' E] [IsScalarTower R' k' E]

theorem ker_liftEquiv [Module.Flat R R'] {B : Type*} [CommRing B] [Algebra R B]
    {j : B →ₐ[R] K} (hj : Function.Injective j) :
    RingHom.ker (AlgHom.liftEquiv R R' B E ((IsScalarTower.toAlgHom R K E).comp j)) = ⊥ := by

  algebraize [(algebraMap R' k').comp (algebraMap R R')]
  have : IsScalarTower R k' E := .to₁₃₄ R R' k' E
  have : IsScalarTower R k k' := .of_algebraMap_eq fun r ↦ (algebraMap k' E).injective <| by
    simp only [← h.commutes, ← IsScalarTower.algebraMap_apply]
  have := (Module.flat_iff_of_isLocalization k (nonZeroDivisors R) K).1 inferInstance
  let ι := TensorProduct.map (IsScalarTower.toAlgHom R R' k').toLinearMap j.toLinearMap
  have hι : Function.Injective ι :=
    TensorProduct.map_injective_of_flat_flat' _ _ (FaithfulSMul.algebraMap_injective R' k') hj
  let e := (IsLocalization.moduleTensorEquiv (nonZeroDivisors R) k k' K).symm
  obtain ⟨μ, injective, μ_tmul⟩ := h.exists_algHom_tensorProduct_injective
  have factors (x) :
      AlgHom.liftEquiv R R' B E ((IsScalarTower.toAlgHom R K E).comp j) x = μ (e (ι x)) := by
    induction x with
    | tmul r b =>
      simpa [← Algebra.smul_def] using! (μ_tmul (algebraMap R' k' r) (j b)).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← RingHom.injective_iff_ker_eq_bot, funext factors]
  exact (injective.comp e.injective).comp hι

theorem mem_span_image_of_mul_mem_adjoin [IsDedekindDomain R] {I : Type*} [Finite I] {τ : I → K}
    (ne : ∃ i, τ i ≠ 0) {B : I → Subalgebra R K} {y : E}
    (hy : ∀ i, y * algebraMap K E (τ i) ∈ Algebra.adjoin R' (algebraMap K E '' B i)) :
    y ∈ span R' (algebraMap K E '' {φ | ∀ i, φ * τ i ∈ B i}) := by

  have : FaithfulSMul R K := .trans R k K
  have : FaithfulSMul R E := .trans R K E
  have : FaithfulSMul R R' := .tower_bot R R' E
  have := (FaithfulSMul.algebraMap_injective R' k').isDomain
  let μ := AlgHom.liftEquiv R R' K E (IsScalarTower.toAlgHom R K E)
  have injective : Function.Injective μ :=
    (RingHom.injective_iff_ker_eq_bot μ).2 (h.ker_liftEquiv R' (j := .id R K) fun _ _ ↦ id)

  have span_eq (N : Submodule R K) :
      span R' (algebraMap K E '' N) = (N.baseChange R').map μ.toLinearMap := by
    simp [μ, baseChange_eq_span, map_span, Set.image_image]
  let P (i) := (B i).toSubmodule
  have lifts (i) : ∃ s ∈ (P i).baseChange R', μ s = y * algebraMap K E (τ i) :=
    (span_eq (P i)).le <|
      (Algebra.adjoin_coe_eq_span R' ((B i).toSubring.map (algebraMap K E))).le (hy i)
  choose s mem eq using lifts

  obtain ⟨j, ne⟩ := ne
  obtain ⟨t, rfl⟩ : ∃ t, μ t = y := by
    use s j * 1 ⊗ₜ (τ j)⁻¹
    rw [map_mul, eq]
    simp [μ, ne]
  let f (i) := LinearMap.mulRight R (τ i)
  have product (i) : μ ((f i).lTensor R' t) = μ t * algebraMap K E (τ i) :=
    t.inductionOn (by simp [μ, f]) (by simp +contextual [add_mul])
  have s_eq (i) : (f i).lTensor R' t = s i := injective ((product i).trans (eq i).symm)

  have set_eq : {φ | ∀ i, φ * τ i ∈ B i} = (⨅ i, (P i).comap (f i) :) := by
    simp [P, f, Set.ext_iff]
  rw [set_eq, span_eq]
  exact mem_map_of_mem (mem_baseChange_iInf_comap (by simpa only [s_eq]))

end IsConstantExtension

theorem exists_isConstantExtension (k K k' : Type) [Field k] [CharZero k] [Field K]
    [Field k'] [Algebra k K] [Algebra k k'] [IsIntegrallyClosedIn k K] [IsFunctionField k K] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k' E) (_ : Algebra K E) (_ : IsFunctionField k' E),
      IsConstantExtension k K k' E := by
  obtain ⟨E, _, _, _, _, j, hj⟩ := FunctionField.exists_isFieldBaseChange k K k'
  let := j.toAlgebra
  have extension : IsConstantExtension k K k' E := hj.isDisjointCompositum
  have := Algebra.charZero_of_charZero k k'
  exact ⟨E, _, _, _, extension.isFunctionField, extension⟩

end Curve
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H11Bezoutian
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/PlaneModel/Bezoutian.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open MvPolynomial Module Submodule SetLike TensorProduct Algebra.TensorProduct

variable {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι] {𝒥 : ℕ → Submodule K S}
  {d : ℕ}

namespace PlaneModel

variable {H : MvPolynomial (Fin 2) K} {e : ι → MvPolynomial (Fin 2) K} {w : ι → ℕ}

def cross {T : Type} [CommRing T] (a b : Fin 2 → T) : T := a 0 * b 1 - a 1 * b 0

theorem cross_mem [GradedMonoid 𝒥] {a b : Fin 2 → S} {i j : ℕ} (ha : ∀ l, a l ∈ 𝒥 i)
    (hb : ∀ l, b l ∈ 𝒥 j) : cross a b ∈ 𝒥 (i + j) :=
  sub_mem (mul_mem_graded (ha 0) (hb 1)) (mul_mem_graded (ha 1) (hb 0))

def IsIndependentMod (w : ι → ℕ) (G : MvPolynomial (Fin 2) K) (e : ι → MvPolynomial (Fin 2) K) :
    Prop :=
  ∀ x : ι → MvPolynomial (Fin 2) K, (∀ l, (x l).totalDegree ≤ w l) → G ∣ x ⬝ᵥ e → ∀ l, G ∣ x l

theorem IsIndependentMod.pow (h : IsIndependentMod w H e) (ne : H ≠ 0) (i : ℕ) :
    IsIndependentMod w (H ^ i) e := by

  induction i with
  | zero => simp [IsIndependentMod]
  | succ i ih =>
    intro x x_le (relation : H ^ (i + 1) ∣ x ⬝ᵥ e)
    have dvd : ∀ l, H ∣ x l := h x x_le ((dvd_pow_self H i.succ_ne_zero).trans relation)
    choose y y_le hy using fun l ↦
      exists_totalDegree_le_and_eq_mul_of_dvd (dvd l) (le_add_right (x_le l))
    obtain rfl : x = H • y := funext hy
    simp only [smul_dotProduct, Pi.smul_apply, smul_eq_mul, pow_succ', mul_dvd_mul_iff_left ne]
      at relation ⊢
    exact ih y y_le relation

theorem IsIndependentMod.exists_dual_apply_cross_ne_zero {b : ℕ}
    (independent : IsIndependentMod (b + 1 + w ·) H e) (ne : H ≠ 0) {p : Fin 2 → K} {ε : ι → K}
    {l₀ : ι} (one : ε l₀ = 1)
    {u h α : Fin 2 → MvPolynomial (Fin 2) K} (hu : u = fun i ↦ X i - C (p i))
    (hh : ∀ i, (h i).totalDegree ≤ b + 1) (H_eq : H = u ⬝ᵥ h) (e_eq : ∑ l, ε l • e l = u ⬝ᵥ α) :
    ∃ ρ : Dual K (MvPolynomial (Fin 2) K), ρ (cross h α) ≠ 0 ∧ (∀ v, ρ (H * v) = 0) ∧
      ∀ l v, v.totalDegree ≤ b + w l → ρ (e l * v) = 0 := by

  classical
  let V := pi .univ fun l ↦ restrictTotalDegree (Fin 2) K (b + w l)
  let W := (LinearMap.mulLeft K H).range ⊔ V.map ((dotProductBilin K K).flip e)
  suffices notMem : cross h α ∉ W by
    obtain ⟨ρ, ρ_ne, kills⟩ := exists_le_ker_of_notMem notMem
    exact ⟨ρ, ρ_ne, fun v ↦ kills (mem_sup_left ⟨v, rfl⟩), fun l v le ↦ kills (mem_sup_right
      ⟨Pi.single l v,
        le_comap_single_pi _ ((mem_restrictTotalDegree ..).2 le), by simp [mul_comm]⟩)⟩
  rw [mem_sup]
  rintro ⟨_, ⟨q, rfl⟩, _, ⟨x, low, rfl⟩, eq : H * q + x ⬝ᵥ e = cross h α⟩

  have divides (i) {a : MvPolynomial (Fin 2) K} (ha : a.totalDegree ≤ b + 1)
      (relation : H ∣ u i * x ⬝ᵥ e + a * ∑ l, ε l • e l) : H ∣ u i * x l₀ + a := by
    let y (l) := u i * x l + ε l • a
    have y_le (l) : (y l).totalDegree ≤ b + 1 + w l := by
      grw [totalDegree_add, totalDegree_mul, totalDegree_smul_le, ha, hu, totalDegree_sub_C_le,
        totalDegree_X, (mem_restrictTotalDegree ..).1 (low l trivial)]
      omega
    have sum_eq : y ⬝ᵥ e = u i * x ⬝ᵥ e + a * ∑ l, ε l • e l := by
      simp [y, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    simpa [y, one] using independent y y_le (sum_eq ▸ relation) l₀

  simp only [dotProduct, Fin.sum_univ_two] at H_eq e_eq
  rw [cross] at eq
  obtain ⟨q₀, eq₀ : u 0 * x l₀ + h 1 = H * q₀⟩ := divides 0 (hh 1)
    ⟨α 1 - u 0 * q, by linear_combination u 0 * eq + h 1 * e_eq - α 1 * H_eq⟩
  obtain ⟨q₁, eq₁ : u 1 * x l₀ + -h 0 = H * q₁⟩ := divides 1 ((totalDegree_neg _).trans_le (hh 0))
    ⟨-α 0 - u 1 * q, by linear_combination u 1 * eq - h 0 * e_eq + α 0 * H_eq⟩

  have unit : u 1 * q₀ - u 0 * q₁ = 1 :=
    mul_left_cancel₀ ne (by linear_combination u 0 * eq₁ - u 1 * eq₀ - H_eq)
  simpa [hu] using congr(eval p $unit)

variable (𝒥) in

def VanishesAtInfinity (z : Fin 2 → S) (a b : S) (n j : ℕ) (y : S) : Prop :=
  ∀ φ : MvPolynomial (Fin 2) K, φ.totalDegree ≤ j →
    ∃ r ∈ 𝒥 (2 * j), ∃ q ∈ 𝒥 (2 * j), aeval z φ * y - a * r - b * q ∈ 𝒥 n

variable (𝒥) in

noncomputable def tensorWeightLE (d : ℕ) : Submodule K (S ⊗[K] MvPolynomial (Fin 2) K) :=
  span K {x | ∃ i, ∃ s ∈ 𝒥 i, ∃ u, i + u.totalDegree ≤ d ∧ s ⊗ₜ u = x}

theorem tmul_mem_tensorWeightLE {i s u} (hs : s ∈ 𝒥 i) (le : i + u.totalDegree ≤ d) :
    s ⊗ₜ u ∈ tensorWeightLE 𝒥 d :=
  subset_span ⟨i, s, hs, u, le, rfl⟩

theorem totalDegree_productMap_le (π : S →ₐ[K] K) {P} (hP : P ∈ tensorWeightLE 𝒥 d) :
    (productMap ((Algebra.ofId K _).comp π) (.id K _) P).totalDegree ≤ d := by
  induction hP using span_induction with
  | mem _ hx =>
    obtain ⟨i, s, -, u, le, rfl⟩ := hx
    simpa [C_mul'] using (totalDegree_smul_le ..).trans (le_of_add_le_right le)
  | zero => simp
  | add => grw [map_add, totalDegree_add, max_le ‹_› ‹_›]
  | smul => grw [map_smul, totalDegree_smul_le, ‹totalDegree _ ≤ d›]

variable [GradedMonoid 𝒥]

instance : GradedMonoid (tensorWeightLE 𝒥) where
  one_mem := tmul_mem_tensorWeightLE (one_mem_graded 𝒥) (by simp)
  mul_mem i j x y hx hy := by
    refine (span_mul_span ..).trans_le (span_le.2 ?_) (mul_mem_mul hx hy)
    rintro _ ⟨_, ⟨i, s, hs, u, hu, rfl⟩, _, ⟨j, s', hs', u', hu', rfl⟩, rfl⟩
    simpa using tmul_mem_tensorWeightLE (mul_mem_graded hs hs') (by lia [totalDegree_mul u u'])

variable (mono : Monotone 𝒥)
include mono

theorem baseChange_mul_mem {ρ : Dual K (MvPolynomial (Fin 2) K)} {s u i n P} (hs : s ∈ 𝒥 i)
    (hP : P ∈ tensorWeightLE 𝒥 d) (kills : ∀ v, v.totalDegree + n < i + d → ρ (u * v) = 0) :
    ρ.baseChange S (s ⊗ₜ u * P) ∈ 𝒥 n := by

  let L := (ρ.baseChange S).restrictScalars K ∘ₗ .mulLeft K (s ⊗ₜ u)
  refine (span_le (p := (𝒥 n).comap L)).2 ?_ hP
  rintro _ ⟨i', s', hs', v, le, rfl⟩
  obtain lt | ge := lt_or_ge (v.totalDegree + n) (i + d)
  · simp [L, kills v lt]
  · simpa [L] using smul_mem _ _ (mono (by omega) (mul_mem_graded hs hs'))

variable {z : Fin 2 → S} (hz : ∀ i, z i ∈ 𝒥 1)
include hz

omit mono in

theorem exists_sub_eq_dotProduct {P} (hP : P ∈ tensorWeightLE 𝒥 d) :
    ∃ m, (∀ i, m i ∈ tensorWeightLE 𝒥 d) ∧
      P - productMap (.id K S) (aeval z) P ⊗ₜ 1 = (fun i ↦ 1 ⊗ₜ X i - z i ⊗ₜ 1) ⬝ᵥ m := by

  set U : Fin 2 → S ⊗[K] MvPolynomial (Fin 2) K := fun i ↦ 1 ⊗ₜ X i - z i ⊗ₜ 1
  let V := (pi .univ fun _ ↦ tensorWeightLE 𝒥 d).map (dotProductBilin K K U)
  let Δ := .id - (includeLeft.comp (productMap (.id K S) (aeval z))).toLinearMap
  suffices Δ P ∈ V from this.imp fun m hm ↦ ⟨(hm.1 · trivial), hm.2.symm⟩

  have monomial_mem (n a) :
      ∀ i, ∀ s ∈ 𝒥 i, i + (monomial n a).totalDegree ≤ d → Δ (s ⊗ₜ monomial n a) ∈ V := by
    refine induction_on_monomial (fun a _ _ _ _ ↦ ?_) (fun u j ih i s hs le ↦ ?_) n a
    · simp [Δ, C_eq_smul_one, smul_tmul']
    obtain rfl | ne := eq_or_ne u 0
    · simp
    rw [totalDegree_mul_of_isDomain ne (X_ne_zero j), totalDegree_X] at le

    have step : Δ (s ⊗ₜ (u * X j)) = U j * s ⊗ₜ u + Δ ((s * z j) ⊗ₜ u) := by
      simp [Δ, U, mul_sub, mul_comm, mul_assoc]
    have first : U j * s ⊗ₜ u ∈ V := ⟨Pi.single j (s ⊗ₜ u),
      le_comap_single_pi _ (tmul_mem_tensorWeightLE hs (by omega)), by simp⟩
    exact step ▸ add_mem first (ih _ _ (mul_mem_graded hs (hz j)) (by omega))

  refine (span_le (p := V.comap Δ)).2 ?_ hP
  rintro _ ⟨i, s, hs, u, le, rfl⟩
  rw [u.as_sum, tmul_sum]
  exact sum_mem fun n hn ↦ monomial_mem n _ i s hs <| le.trans' <| add_le_add_right ((totalDegree_monomial_le ..).trans (le_totalDegree hn)) i

theorem IsIndependentMod.exists_vanishingAtInfinity {g c n κ : ℕ} (hn : g + c ≤ n)
    (independent : IsIndependentMod (κ + g + 1 + w ·) H e) (ne : H ≠ 0) (hH : H.totalDegree ≤ g)
    (he : ∀ l, w l + (e l).totalDegree ≤ c) {ζ : ι → S} (hζ : ∀ l, ζ l ∈ 𝒥 (w l)) {E : S}
    (hE : E = ∑ l, ζ l * aeval z (e l)) (π : S →ₐ[K] K) {l₀ : ι} (one : π (ζ l₀) = 1) :
    ∃ y ∈ 𝒥 n, π y ≠ 0 ∧ VanishesAtInfinity 𝒥 z E (aeval z H) n (n + κ) y := by

  have values {f : MvPolynomial (Fin 2) K} {d} (hf : f.totalDegree ≤ d) : aeval z f ∈ 𝒥 d :=
    aeval_mem_of_mem_weightLE 𝒥 mono hz (mem_weightLE_one_iff_totalDegree_le.2 hf)
  have E_mem : E ∈ 𝒥 c :=
    hE ▸ sum_mem fun l _ ↦ mono (he l) (mul_mem_graded (hζ l) (values le_rfl))
  obtain off | root := ne_or_eq (π (aeval z H)) 0
  · exact ⟨_, values (by omega), off, fun φ hφ ↦
      ⟨0, zero_mem _, aeval z φ, values (by omega), by simp [mul_comm]⟩⟩
  obtain off | root' := ne_or_eq (π E) 0
  · exact ⟨E, mono (by omega) E_mem, off, fun φ hφ ↦
      ⟨aeval z φ, values (by omega), 0, zero_mem _, by simp [mul_comm]⟩⟩

  let F := tensorWeightLE 𝒥
  let U (i) : S ⊗[K] MvPolynomial (Fin 2) K := 1 ⊗ₜ X i - z i ⊗ₜ 1
  have expand {f d} (hf : f.totalDegree ≤ d) :
      ∃ m, (∀ i, m i ∈ F d) ∧ 1 ⊗ₜ f - aeval z f ⊗ₜ 1 = U ⬝ᵥ m := by
    simpa using exists_sub_eq_dotProduct hz (tmul_mem_tensorWeightLE (one_mem_graded 𝒥) (by simpa))
  obtain ⟨h, h_mem, H_eq⟩ := expand hH
  obtain ⟨α, α_mem, E_eq⟩ : ∃ α, (∀ i, α i ∈ F c) ∧ ∑ l, ζ l ⊗ₜ e l - E ⊗ₜ 1 = U ⬝ᵥ α := by
    simpa [hE] using exists_sub_eq_dotProduct hz
      (sum_mem (t := .univ) fun l _ ↦ tmul_mem_tensorWeightLE (hζ l) (he l))

  let atPoint := productMap ((Algebra.ofId K (MvPolynomial (Fin 2) K)).comp π) (.id K _)
  have H_at : H = (fun i ↦ X i - C (π (z i))) ⬝ᵥ (atPoint <| h ·) := by
    simpa [atPoint, U, dotProduct, root] using congr(atPoint $H_eq)
  have E_at : ∑ l, π (ζ l) • e l = (fun i ↦ X i - C (π (z i))) ⬝ᵥ (atPoint <| α ·) := by
    simpa [atPoint, U, dotProduct, root', C_mul'] using congr(atPoint $E_eq)
  obtain ⟨ρ, ρ_ne, kills_H, kills_e⟩ := independent.exists_dual_apply_cross_ne_zero ne one rfl
    (fun i ↦ (totalDegree_productMap_le π (h_mem i)).trans (by omega)) H_at E_at

  let ρ' := ρ.baseChange S
  have low {P d j} (hP : P ∈ F d) (u) (le : d ≤ j) : ρ' (1 ⊗ₜ u * P) ∈ 𝒥 j :=
    baseChange_mul_mem mono (one_mem_graded 𝒥) hP (by omega)
  have low₁ {P d j} (hP : P ∈ F d) (le : d ≤ j) : ρ' P ∈ 𝒥 j := one_mul P ▸ low hP 1 le
  have B_mem : cross h α ∈ F (g + c) := cross_mem h_mem α_mem
  have value (P) : π (ρ' P) = ρ (atPoint P) := by
    induction P with
    | tmul s u => simp [ρ', atPoint, C_mul', mul_comm (ρ u)]
    | add => simp [*]
  have y_ne : π (ρ' (cross h α)) ≠ 0 := by simpa [value, cross] using ρ_ne
  refine ⟨_, low₁ B_mem hn, y_ne, fun φ hφ ↦ ?_⟩

  obtain ⟨m, m_mem, φ_eq : 1 ⊗ₜ φ - aeval z φ ⊗ₜ 1 = U ⬝ᵥ m⟩ := expand hφ
  have r_mem : cross h m ∈ F (g + (n + κ)) := cross_mem h_mem m_mem
  have q_mem : cross m α ∈ F (n + κ + c) := cross_mem m_mem α_mem
  have cramer : aeval z φ ⊗ₜ 1 * cross h α - E ⊗ₜ 1 * cross h m - aeval z H ⊗ₜ 1 * cross m α =
      1 ⊗ₜ φ * cross h α - (∑ l, ζ l ⊗ₜ e l) * cross h m - 1 ⊗ₜ H * cross m α := by
    linear_combination (norm := grind [cross, dotProduct, Fin.sum_univ_two])
      cross m α * H_eq + cross h m * E_eq - cross h α * φ_eq

  have linear (s P) : ρ' (s ⊗ₜ 1 * P) = s * ρ' P := by
    have hs : s ⊗ₜ[K] (1 : MvPolynomial (Fin 2) K) * P = s • P := by
      exact (Algebra.smul_def s P).symm
    rw [hs, map_smul, smul_eq_mul]
  have identity : aeval z φ * ρ' (cross h α) - E * ρ' (cross h m) - aeval z H * ρ' (cross m α) =
      ρ' (1 ⊗ₜ φ * cross h α) - ∑ l, ρ' (ζ l ⊗ₜ e l * cross h m) - ρ' (1 ⊗ₜ H * cross m α) := by
    simpa only [map_sub, linear, Finset.sum_mul, map_sum] using congr(ρ' $cramer)
  have E_term (l) : ρ' (ζ l ⊗ₜ e l * cross h m) ∈ 𝒥 n :=
    baseChange_mul_mem mono (hζ l) r_mem fun v _ ↦ kills_e l v (by omega)
  have H_term : ρ' (1 ⊗ₜ H * cross m α) ∈ 𝒥 n :=
    baseChange_mul_mem mono (one_mem_graded 𝒥) q_mem fun v _ ↦ kills_H v
  exact ⟨_, low₁ r_mem (by omega), _, low₁ q_mem (by omega),
    identity ▸ sub_mem (sub_mem (low B_mem φ hn) (sum_mem fun l _ ↦ E_term l)) H_term⟩

end PlaneModel
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H23Equation
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Curve/Weierstrass/Equation.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Finset LaurentSeries
open Modular (coeffSubring)
open HahnSeries (single)
open scoped LaurentSeries Polynomial


namespace LaurentSeries

variable {R : Type*} [CommRing R] {y y' z z' : R⸨X⸩} {d e w : ℤ} {a b : R}
  (hy : StartsWith y d 1) (pos : 0 < w) (near : StartsWith (y' - y) (w + d) a)
include hy pos near

theorem StartsWith.mul_sub (hz : StartsWith z e 1) (near_z : StartsWith (z' - z) (w + e) b) :
    StartsWith (y' * z' - y * z) (w + (d + e)) (a + b) := by

  have first := near.mul hz
  have hy' : StartsWith y' d 1 := hy.le_orderTop_sub_iff.1 near.le_orderTop
  have second := hy'.mul near_z
  rw [add_left_comm, ← add_assoc] at second
  convert first.add second using 1 <;> ring

theorem StartsWith.pow_sub (n : ℕ) : StartsWith (y' ^ n - y ^ n) (w + n * d) (n * a) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih =>
    simpa [pow_succ, add_mul] using StartsWith.mul_sub (by simpa using hy.pow n) pos ih hy near

end LaurentSeries

theorem Nat.Coprime.mul_add_mul_injective {q k : ℕ} (coprime : q.Coprime k) :
    Function.Injective fun p : Fin q × ℕ ↦ p.1 * k + p.2 * q := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ (eq : i * k + j * q = i' * k + j' * q)
  have congruent : i * k ≡ i' * k [MOD q] := by simpa [Nat.ModEq] using congr($eq % q)
  obtain rfl : i = i' :=
    Fin.ext ((congruent.cancel_right_of_coprime coprime).eq_of_lt_of_lt i.2 i'.2)
  simpa [i.pos.ne'] using eq

namespace Weierstrass

variable {R R' A B : Type*} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R' B] {q k w : ℕ}

variable (q k) in

abbrev Term : Type := {p : Fin q × Fin k // p.1 * k + p.2 * q < k * q}

namespace Term

def swap : Term q k ≃ Term k q := (Equiv.prodComm ..).subtypeEquiv (by simp [add_comm, mul_comm])

theorem card_le : Fintype.card (Term q k) ≤ q * k := (Fintype.card_subtype_le _).trans (by simp)

variable (p : Term q k)

def weight : ℕ := k * q - (p.1.1 * k + p.1.2 * q)

def monomial (y f : A) : A := f ^ (p.1.1 : ℕ) * y ^ (p.1.2 : ℕ)

theorem weight_pos : 0 < p.weight := Nat.sub_pos_of_lt p.2

theorem weight_add : p.weight + (p.1.1 * k + p.1.2 * q) = k * q := Nat.sub_add_cancel p.2.le

theorem sum_filter_weight (coprime : q.Coprime k) (d : Term q k → R) :
    ∑ r with r.weight = p.weight, d r = d p := by
  refine sum_eq_single_of_mem p (by simp) fun r hr ne ↦ ?_
  have same : (r.1.1, (r.1.2 : ℕ)) = (p.1.1, (p.1.2 : ℕ)) :=
    coprime.mul_add_mul_injective (by grind [p.weight_add, r.weight_add])
  grind

theorem startsWith {y f : R⸨X⸩} (hy : StartsWith y (-q) 1) (hf : StartsWith f (-k) 1) :
    StartsWith (p.monomial y f) (p.weight - k * q) 1 := by
  have degree : (p.weight - k * q : ℤ) = p.1.1 * -k + p.1.2 * -q := by grind [p.weight_add]
  simpa [degree] using! (hf.pow p.1.1).mul (hy.pow p.1.2)

theorem coeff_sum_sub_mem {y f : R⸨X⸩} (hy : StartsWith y (-q) 1) (hf : StartsWith f (-k) 1)
    (coprime : q.Coprime k) {N : AddSubgroup R} {d : Term q k → R}
    (absorbs : ∀ a ∈ N, ∀ (p : Term q k) l, a * (p.monomial y f).coeff l ∈ N)
    (mem : ∀ l < (w - k * q : ℤ), (∑ p, d p • p.monomial y f).coeff l ∈ N) :
    (∑ p, d p • p.monomial y f).coeff (w - k * q) - ∑ p with p.weight = w, d p ∈ N := by

  induction w using Nat.strong_induction_on with | _ w ih
  have lower (p : Term q k) (lt : p.weight < w) : d p ∈ N := by
    simpa [p.sum_filter_weight coprime] using
      sub_mem (mem (p.weight - k * q) (by omega)) (ih _ lt fun l _ ↦ mem l (by omega))

  rw [HahnSeries.coeff_sum, sum_filter, ← sum_sub_distrib]
  refine sum_mem fun p _ ↦ ?_
  have monic := p.startsWith hy hf
  obtain lt | rfl | gt := lt_trichotomy p.weight w
  · simpa [lt.ne] using absorbs _ (lower p lt) p _
  · simp [monic.coeff_eq]
  · simp [monic.eq_zero (w - k * q) (by omega), gt.ne']

theorem map_monomial_lt {Γ : Type*} [CommMonoidWithZero Γ] [LinearOrder Γ] [ZeroLEOneClass Γ]
    [PosMulStrictMono Γ] [MulPosMono Γ] {v : A →*₀ Γ} (nonneg : ∀ a, 0 ≤ v a) {y : A}
    (large : 1 < v y) (f : A) : v (p.monomial y f) < max (v f ^ q) (v y ^ k) := by

  set M := max (v f ^ q) (v y ^ k)
  have one_lt : 1 < M := lt_max_of_lt_right (one_lt_pow₀ large p.1.2.pos.ne')
  refine lt_of_pow_lt_pow_left₀ (k * q) (zero_le_one.trans one_lt.le) ?_
  calc _ = (v f ^ q) ^ (p.1.1 * k) * (v y ^ k) ^ (p.1.2 * q) := by
        simp only [monomial, map_mul, map_pow, mul_pow, ← pow_mul]
        ac_rfl
    _ ≤ M ^ (p.1.1 * k + p.1.2 * q) := by
        rw [pow_add]
        gcongr <;> simp [M, nonneg, pow_nonneg]
    _ < M ^ (k * q) := pow_lt_pow_right₀ one_lt p.2

end Term

variable {c c' : Term q k → R}

variable (c) in

def IsRoot (y f : A) : Prop := f ^ q + ∑ p, c p • p.monomial y f = y ^ k

section Polynomial

open Polynomial
open scoped Polynomial.Bivariate

variable (c) in

def polynomial : R[X][Y] := Y ^ q + (∑ p, c p • p.monomial (C X : R[X][Y]) Y - C X ^ k)

theorem aevalAeval_polynomial_eq_zero {y f : A} :
    aevalAeval y f (polynomial c) = 0 ↔ IsRoot c y f := by
  simp [polynomial, IsRoot, Term.monomial, Algebra.smul_def, eval_finsetSum, ← add_sub_assoc,
    sub_eq_zero]

theorem evalEval_polynomial_eq_zero {v w : R} : (polynomial c).evalEval v w = 0 ↔ IsRoot c v w := by
  rw [← aevalAeval_polynomial_eq_zero, coe_aevalAeval_eq_evalEval]

variable (c) in

def different (y f : A) : A := aevalAeval y f (polynomial c).derivative

theorem different_eq {y f : A} : different c y f =
    q * f ^ (q - 1) + ∑ p, c p • (p.1.1 * (f ^ (p.1.1 - 1 : ℕ) * y ^ (p.1.2 : ℕ))) := by
  simp [different, polynomial, Term.monomial, derivative_pow, Algebra.smul_def, eval_finsetSum,
    mul_assoc]

theorem mul_different (y f : A) :
    f * different c y f = q * f ^ q + ∑ p, c p • (p.1.1 * p.monomial y f) := by
  have power (i : ℕ) (a) : f * (i * (f ^ (i - 1) * a)) = i * (f ^ i * a) := by
    cases i <;> simp [pow_succ', mul_assoc, mul_left_comm f]
  have leading : f * (q * f ^ (q - 1)) = q * f ^ q := by simpa using power q 1
  simp [different_eq, Term.monomial, mul_add, mul_sum, power, leading]

theorem different_eq_derivX {y f : A} :
    different c y f = -aevalAeval f y (Bivariate.derivX (polynomial (-c ∘ Term.swap))) := by
  rw [different_eq, ← Term.swap.sum_comp]
  simp [polynomial, Term.monomial, Term.swap, sub_eq_add_neg, mul_comm (f ^ _),
    mul_left_comm (y ^ _), eval_finsetSum, Algebra.smul_def (c _)]

theorem RingHom.map_different (e : R →+* R') (y f : R) :
    e (different c y f) = different (e ∘ c) (e y) (e f) := by
  simp [different_eq]

theorem AlgHom.map_different [Algebra R B] (φ : A →ₐ[R] B) (y f : A) :
    φ (different c y f) = different c (φ y) (φ f) := by
  simp [different_eq]

variable (c) in

def criticalPoints : Set (R × R) := {p | IsRoot c p.1 p.2 ∧ different c p.1 p.2 = 0}

theorem isMonicOfDegree_polynomial [Nontrivial R] (hq : 0 < q) :
    (polynomial c).IsMonicOfDegree q := by

  have term (p : Term q k) : (c p • p.monomial (C X : R[X][Y]) Y).natDegree ≤ q - 1 := by
    rw [Term.monomial]
    compute_degree
    omega
  refine (isMonicOfDegree_X_pow _ q).add_right ?_
  rw [← C_pow, natDegree_sub_C]
  exact (natDegree_sum_le_of_forall_le _ _ fun p _ ↦ term p).trans_lt (Nat.sub_one_lt hq.ne')

end Polynomial

namespace IsRoot

section Algebra

variable {y f : A} (h : IsRoot c y f)
include h

theorem map {e : R →+* R'} {φ : A →+* B} (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R' B (e r)) :
    IsRoot (e ∘ c) (φ y) (φ f) := by
  simpa [IsRoot, Term.monomial, Algebra.smul_def, hφ] using congr(φ $h)

theorem algHom [Algebra R B] (φ : A →ₐ[R] B) : IsRoot c (φ y) (φ f) :=
  h.map (e := .id R) (φ := φ.toRingHom) φ.commutes

omit h in

theorem of_map {e : R →+* R'} {φ : A →+* B} (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R' B (e r))
    (injective : Function.Injective φ) (h : IsRoot (e ∘ c) (φ y) (φ f)) : IsRoot c y f :=
  injective (by simpa [IsRoot, Term.monomial, Algebra.smul_def, hφ] using h)

theorem swap : IsRoot (-c ∘ Term.swap) f y := by
  rw [IsRoot, ← h, ← Term.swap.symm.sum_comp]
  simp [Term.monomial, Term.swap, mul_comm]

theorem smul (μ : R) : IsRoot (fun p ↦ μ ^ p.weight * c p) (μ ^ q • y) (μ ^ k • f) := by
  have term (p : Term q k) : (μ ^ p.weight * c p) • p.monomial (μ ^ q • y) (μ ^ k • f) =
      μ ^ (k * q) • c p • p.monomial y f := by
    simp only [Term.monomial, Algebra.smul_def, map_mul, map_pow, ← p.weight_add]
    ring
  simpa [IsRoot, term, smul_pow, ← pow_mul, mul_comm q, smul_sum] using congr(μ ^ (k * q) • $h)

end Algebra

section Valuation

variable {L Γ : Type*} [Field L] [Algebra R L] [LinearOrderedCommGroupWithZero Γ] {y f : L}
  {v : Valuation L Γ} (h : IsRoot c y f) (integral : ∀ p, v (algebraMap R L (c p)) ≤ 1)
  (pole : 1 < v y)
include h integral pole

omit h integral in

theorem valuation_sum_lt {a : Term q k → L} (le : ∀ p, v (a p) ≤ 1) :
    v (∑ p, a p * p.monomial y f) < max (v f ^ q) (v y ^ k) := by
  set M := max (v f ^ q) (v y ^ k)
  have pos : 0 < M := lt_max_of_lt_right (pow_pos (zero_lt_one.trans pole) k)
  refine v.map_sum_lt pos.ne' fun p _ ↦ ?_
  have monomial_lt : v (p.monomial y f) < M :=
    p.map_monomial_lt (v := v.toMonoidWithZeroHom) (fun _ ↦ zero_le) pole f
  grw [map_mul, le, one_mul, monomial_lt]

theorem valuation_pow_eq : v f ^ q = v y ^ k := by

  have lower : v (y ^ k - f ^ q) < max (v (f ^ q)) (v (y ^ k)) := by
    simpa only [← eq_sub_of_add_eq' h, Algebra.smul_def, map_pow] using
      valuation_sum_lt pole integral
  obtain lt | lt := lt_max_iff.1 lower
  · simpa using (v.map_eq_of_sub_lt lt).symm
  · simpa using v.map_eq_of_sub_lt ((v.map_sub_swap ..).trans_lt lt)

theorem valuation_mul_different (unit : v q = 1) : v (f * different c y f) = v (y ^ k) := by
  have same : v f ^ q = v y ^ k := h.valuation_pow_eq integral pole
  have lower : v (∑ p, c p • (p.1.1 * p.monomial y f)) < v (q * f ^ q) := by
    simpa [unit, same, Algebra.smul_def, mul_assoc] using valuation_sum_lt (f := f) pole
      fun p ↦ v.integer.mul_mem (integral p) (natCast_mem _ p.1.1)
  simp [mul_different, v.map_add_eq_of_lt_left lower, unit, same]

omit integral pole in

theorem mem_valuationSubring (hq : 0 < q) {U : ValuationSubring L}
    (integral : ∀ p, algebraMap R L (c p) ∈ U) (hy : y ∈ U) : f ∈ U := by

  simp only [← U.valuation_le_one_iff] at integral hy ⊢
  by_contra! pole
  have eq : U.valuation y ^ k = U.valuation f ^ q :=
    h.swap.valuation_pow_eq (by simp [integral]) pole
  exact (one_lt_pow₀ pole hq.ne').not_ge (eq ▸ pow_le_one' hy k)

end Valuation

variable {y y' f f' : R⸨X⸩} (h : IsRoot c y f) (hy : StartsWith y (-q) 1) (hf : StartsWith f (-k) 1)
include h hy hf

theorem startsWith_sum_sub (h' : IsRoot c' y' f') {w : ℤ} (pos : 0 < w) {α β}
    (near_y : StartsWith (y' - y) (w - q) β) (near_f : StartsWith (f' - f) (w - k) α) :
    StartsWith (∑ p, (c' p - c p) • p.monomial y f) (w - k * q) (k * β - q * α) := by

  let r := ∑ p, c' p • (p.monomial y' f' - p.monomial y f)
  have lower : StartsWith r (w - k * q) 0 := by
    refine startsWith_zero_iff.2 <| le_orderTop_iff.2 fun m hm ↦
      (HahnSeries.coeff_sum _).trans (sum_eq_zero fun p _ ↦ ?_)
    have change := StartsWith.mul_sub (by simpa using hf.pow p.1.1) pos (hf.pow_sub pos near_f _)
      (by simpa using hy.pow p.1.2) (hy.pow_sub pos near_y _)
    exact (change.smul _).eq_zero m (by grind)
  have top_y : StartsWith (y' ^ k - y ^ k) (w - k * q) (k * β) := by
    simpa [sub_eq_add_neg] using hy.pow_sub pos near_y k
  have top_f : StartsWith (f' ^ q - f ^ q) (w - k * q) (q * α) := by
    simpa [sub_eq_add_neg, mul_comm] using hf.pow_sub pos near_f q
  convert top_y.add ((top_f.add lower).smul (-1)) using 1
  · simp only [IsRoot, r, neg_one_smul, Algebra.smul_def, smul_eq_algebraMap_mul, map_sub,
      sub_mul, mul_sub, sum_sub_distrib] at h h' ⊢
    linear_combination h' - h
  · ring

theorem sum_sub_eq (coprime : q.Coprime k) (h' : IsRoot c' y' f') (pos : 0 < w) {α β}
    (near_y : StartsWith (y' - y) (w - q) β) (near_f : StartsWith (f' - f) (w - k) α) :
    ∑ p with p.weight = w, (c' p - c p) = k * β - q * α := by

  have start := h.startsWith_sum_sub hy hf h' (mod_cast pos) near_y near_f
  rw [← start.coeff_eq, eq_comm, ← sub_eq_zero]
  exact Term.coeff_sum_sub_mem hy hf coprime (N := ⊥) (by simp) start.eq_zero

theorem coeff_eq (coprime : q.Coprime k) (h' : IsRoot c' y f) : c' = c := funext fun p ↦ by
  simpa [p.sum_filter_weight coprime, sub_eq_zero] using
    h.sum_sub_eq hy hf coprime h' p.weight_pos ⟨by simp, rfl⟩ ⟨by simp, rfl⟩

theorem eq (hq : IsUnit (q : R)) (h' : IsRoot c y f') (hf' : StartsWith f' (-k) 1) : f' = f := by

  rw [← sub_eq_zero]
  by_contra ne
  have smaller : -k + 1 ≤ (f' - f).order :=
    le_of_le_orderTop (hf'.le_orderTop_sub hf) (mt HahnSeries.coeff_order_eq_zero.1 ne)
  obtain ⟨w, pos, order_eq⟩ : ∃ w > 0, (f' - f).order = w - k :=
    ⟨(f' - f).order + k, by omega⟩
  have first_order : q * (f' - f).coeff (f' - f).order = 0 := by
    simpa using (h.startsWith_sum_sub hy hf h' pos ⟨by simp, rfl⟩
      (order_eq ▸ startsWith_order (f' - f))).coeff_eq.symm
  exact ne (HahnSeries.coeff_order_eq_zero.1 (hq.mul_right_eq_zero.1 first_order))

theorem coeff_mem (coprime : q.Coprime k) {O : Subring R} (y_mem : y ∈ coeffSubring O)
    (f_mem : f ∈ coeffSubring O) (p : Term q k) : c p ∈ O := by

  have monomial_mem (p : Term q k) : p.monomial y f ∈ coeffSubring O :=
    mul_mem (pow_mem f_mem _) (pow_mem y_mem _)
  have total_mem : ∑ p, c p • p.monomial y f ∈ coeffSubring O := by
    simpa only [smul_eq_algebraMap_mul, ← Algebra.smul_def, eq_sub_of_add_eq' h] using
      sub_mem (pow_mem y_mem k) (pow_mem f_mem q)
  have congruent : (∑ p, c p • p.monomial y f).coeff (p.weight - k * q) - c p ∈ O := by
    simpa [p.sum_filter_weight coprime] using
      Term.coeff_sum_sub_mem hy hf coprime (N := O.toAddSubgroup) (w := p.weight)
        (fun a ha p l ↦ O.mul_mem ha (monomial_mem p l)) fun l _ ↦ total_mem l
  simpa using O.sub_mem (total_mem (p.weight - k * q)) congruent

end IsRoot

open IsLocalRing in

theorem exists_residue_mem_criticalPoints {K : Type*} [Field K] {W : ValuationSubring K}
    {c : Term q k → W} (unit : IsUnit (q : W)) {y f : K}
    (mem : (y, f) ∈ criticalPoints (W.subtype ∘ c)) :
    ∃ a b : W, a = y ∧ b = f ∧ (residue W a, residue W b) ∈ criticalPoints (residue W ∘ c) := by
  obtain ⟨root : IsRoot _ y f, critical : different _ y f = 0⟩ := mem

  have y_mem : W.valuation y ≤ 1 := not_lt.1 fun pole ↦ by
    have size := root.valuation_mul_different (fun p ↦ W.valuation_le_one (c p)) pole
      ((W.valuation_eq_one_iff _).1 unit)
    rw [critical, mul_zero, map_zero, map_pow] at size
    exact (pow_pos (zero_lt_one.trans pole) k).ne size
  lift y to W using (W.valuation_le_one_iff y).1 y_mem
  lift f to W using root.mem_valuationSubring (pos_of_ne_zero fun zero ↦ by simp [zero] at unit)
    (fun p ↦ (c p).2) y.2

  replace root : IsRoot c y f := .of_map (fun _ ↦ rfl) W.subtype_injective root
  replace critical : different c y f = 0 :=
    W.subtype_injective ((RingHom.map_different W.subtype y f).trans critical)
  exact ⟨y, f, rfl, rfl, root.map fun _ ↦ rfl, by simp [← RingHom.map_different, critical]⟩

section Family

variable {ι : Type*} {S : ι → Type*} [∀ i, CommRing (S i)]

theorem exists_startsWith_forall_eq {s : ∀ i, (S i)⸨X⸩} {n} (monic : ∀ i, StartsWith (s i) n 1) :
    ∃ y : (∀ i, S i)⸨X⸩, StartsWith y n 1 ∧ ∀ i, mapRingHom (Pi.evalRingHom S i) y = s i := by
  let c (m) (i) := (s i).coeff m
  have below (m) (hm : m < n) : c m = 0 := funext fun i ↦ (monic i).eq_zero m hm
  have bdd : BddBelow c.support := ⟨n, fun m ne ↦ not_lt.1 (mt (below m) ne)⟩

  refine ⟨.ofSuppBddBelow c bdd, ⟨le_orderTop_iff.2 below, ?_⟩, fun _ ↦ rfl⟩
  exact funext fun i ↦ (monic i).coeff_eq

theorem IsRoot.of_forall {y f : (∀ i, S i)⸨X⸩} {c : Term q k → ∀ i, S i}
    (root : ∀ i, IsRoot (c · i) (mapRingHom (Pi.evalRingHom S i) y)
      (mapRingHom (Pi.evalRingHom S i) f)) : IsRoot c y f := by

  let φ := RingHom.pi fun i ↦ mapRingHom (Pi.evalRingHom S i)
  have injective : Function.Injective φ :=
    fun _ _ eq ↦ HahnSeries.ext (funext₂ fun m i ↦ congr(($eq i).coeff m))
  exact .of_map (e := .id _) (fun _ ↦ funext fun _ ↦ mapRingHom_algebraMap ..) injective
    (funext fun i ↦ by simpa [IsRoot] using! root i)

end Family

open PowerSeries in

theorem isRoot_single_mul_coe_iff {s : R⟦X⟧} :
    IsRoot c (single (-q : ℤ) 1) (single (-k : ℤ) 1 * (s : R⸨X⸩)) ↔
    s ^ q + X * ∑ p, C (c p) * X ^ (p.weight - 1) * s ^ (p.1.1 : ℕ) = 1 := by

  calc _ ↔ IsRoot (algebraMap R R⸨X⸩ ∘ c) (single (-q : ℤ) 1)
          (single (-k : ℤ) 1 * (s : R⸨X⸩)) := by simp [IsRoot, Algebra.smul_def]
    _ ↔ IsRoot (fun p ↦ single (p.weight : ℤ) (c p)) (1 : R⸨X⸩) (s : R⸨X⸩) := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        ·
          simpa [← mul_assoc, algebraMap_eq_hahnSeriesC] using h.smul (single 1 1)
        ·
          simpa [Function.comp_def, algebraMap_eq_hahnSeriesC] using h.smul (single (-1) 1)
    _ ↔ _ := by

        rw [← (HahnSeries.ofPowerSeries_injective (Γ := ℤ)).eq_iff]
        simp [IsRoot, Term.monomial, mul_sum, ← mul_assoc, Nat.cast_pred (Term.weight_pos _)]

open PowerSeries in

theorem exists_startsWith_isRoot (c : Term q k → R) (dvd : ∀ p, (q : R) ^ 2 ∣ c p) :
    ∃ f : R⸨X⸩, StartsWith f (-k) 1 ∧ IsRoot c (single (-q : ℤ) 1) f := by

  choose a ha using dvd
  obtain rfl : c = _ := funext ha
  let G : Polynomial R⟦X⟧ := ∑ p, .C (C (a p) * X ^ (p.weight - 1)) * .X ^ (p.1.1 : ℕ)
  let F : Polynomial R⟦X⟧ := .X ^ q + .C ((q : R⟦X⟧) ^ 2 * X) * G - 1
  let u := 1 + q * G.derivative.eval 1 * (X : R⟦X⟧)
  have slope : F.derivative.eval 1 = q * u := by
    simp [F, u, Polynomial.derivative_X_pow, mul_add, sq, mul_assoc, mul_comm X]
  have unit : IsUnit u := by simp [u, isUnit_iff_constantCoeff]
  obtain ⟨ε, small, root⟩ := F.exists_isRoot_add (.span {X}) (a := 1) (c := X * G.eval 1) (d := q)
    (by simp [Ideal.mem_span_singleton]) (by simp [slope, unit]) (by simp [F, mul_assoc])
  set s := 1 + ε
  have monic : StartsWith (s : R⸨X⸩) 0 1 := by
    simpa [s, X_dvd_iff.1 (Ideal.mem_span_singleton.1 small)] using startsWith_ofPowerSeries s
  refine ⟨_, by simpa using (startsWith_single (-k) 1).mul monic, isRoot_single_mul_coe_iff.2 ?_⟩
  simpa [F, G, Polynomial.eval_finsetSum, sub_eq_zero, ← mul_sum, mul_assoc, mul_left_comm X]
    using root

theorem IsRoot.exists_mapRingHom_eq {e : R →+* R'} {f : R'⸨X⸩}
    (h : IsRoot (e ∘ c) (single (-q : ℤ) 1) f) (hf : StartsWith f (-k) 1) (hq : IsUnit (q : R'))
    (dvd : ∀ p, (q : R) ^ 2 ∣ c p) :
    ∃ s, StartsWith s (-k) 1 ∧ IsRoot c (single (-q : ℤ) 1) s ∧ mapRingHom e s = f := by

  obtain ⟨s, monic, solves⟩ := exists_startsWith_isRoot c dvd
  have image : IsRoot (e ∘ c) (single (-q : ℤ) 1) (mapRingHom e s) := by
    simpa using solves.map (mapRingHom_algebraMap e)
  exact ⟨s, monic, solves, h.eq (startsWith_single ..) hf hq image (by simpa using monic.map e)⟩

end Weierstrass
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H24Hochschild
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Derivation/Hochschild.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Polynomial

private theorem castNatural {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (n : ℕ) : g n = n := map_natCast g n

namespace Derivation

variable {k F : Type*} [CommRing k] [CommRing F] [Algebra k F] (D : Derivation k F F) (z : F)

theorem iterate_mul_of_eq_zero {c : F} (hc : D c = 0) (n : ℕ) : D^[n] (c * z) = c * D^[n] z :=
  Function.Commute.iterate_left (g := (c * ·)) (fun f ↦ by simp [hc]) n z

theorem dvd_iterate_pow_mul_sub (u : F) (n : ℕ) (h : F) :
    u ∣ D^[n] (u ^ n * h) - n.factorial * D u ^ n * h := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    have step : D (u ^ (n + 1) * h) = u ^ n * ((n + 1) * D u * h + u * D h) := by
      simp
      ring
    convert (ih ((n + 1) * D u * h + u * D h)).add
      (dvd_mul_right u (n.factorial * D u ^ n * D h)) using 1
    rw [Function.iterate_succ_apply, step, Nat.factorial_succ]
    push_cast
    ring

variable {p : ℕ} [prime : Fact p.Prime]

theorem iterate_char_eq_zero (constant : D (D z) = 0) : D^[p] z = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' prime.out.two_le
  simp [constant]

variable [CharP F p]

theorem exists_coe_eq_iterate : ∃ E : Derivation k F F, E = D^[p] := by
  have coe_eq : ⇑(D.toLinearMap ^ p) = D^[p] := FunLike.coe_pow_eq_iterate ..
  refine ⟨.mk' (D.toLinearMap ^ p) fun y z ↦ ?_, coe_eq⟩
  rw [coe_eq, D.iterate_apply_mul, Finset.sum_eq_add 0 p prime.out.pos.ne ?_ (by simp) (by simp)]
  · simp [mul_comm, add_comm]
  · intro i mem ne
    simp [(CharP.cast_eq_zero_iff F p _).2 (prime.out.dvd_choose_self ne.1 (by grind))]

theorem dvd_iterate_pow_pred_mul_add (u g : F) :
    u ∣ D^[p - 1] (u ^ (p - 1) * (D u * g)) + D u ^ p * g := by
  have wilson : ((p - 1).factorial : F) = -1 := by
    rw [← castNatural (ZMod.castHom dvd_rfl F), ZMod.wilsons_lemma, map_neg, map_one]
  rw [← pow_sub_one_mul prime.out.ne_zero (D u), mul_assoc]
  simpa [wilson] using D.dvd_iterate_pow_mul_sub u (p - 1) (D u * g)

theorem iterate_pow_mul {i : ℕ} (lt : i < p - 1) : D^[p - 1] (z ^ i * D z) = z ^ i * D^[p] z := by

  obtain ⟨E, eq⟩ := D.exists_coe_eq_iterate (p := p)
  have unit : IsUnit ((i + 1 : ℕ) : F) :=
    (CharP.isUnit_natCast_iff prime.out).2 (Nat.not_dvd_of_pos_of_lt i.succ_pos (by omega))
  refine unit.mul_left_cancel ?_
  calc _ = D^[p - 1] (D (z ^ (i + 1))) := by simp [← D.iterate_mul_of_eq_zero]
    _ = E (z ^ (i + 1)) := eq ▸ congrFun (Function.iterate_pred_comp_of_pos D prime.out.pos) _
    _ = _ := by simp [← eq]

theorem iterate_pow_pred_mul : D^[p - 1] (z ^ (p - 1) * D z) = z ^ (p - 1) * D^[p] z - D z ^ p := by

  let D' : Derivation k F[X] F[X] := D.onCoeffs
  have coeff_iterate (q i n) : (D'^[n] q).coeff i = D^[n] (q.coeff i) :=
    Function.Semiconj.iterate_right (f := fun q : F[X] ↦ q.coeff i) (fun _ ↦ rfl) n q
  let u := X + C z
  have coeff_pow (i) : (u ^ (p - 1)).coeff i = (p - 1).choose i * z ^ (p - 1 - i) := by
    rw [coeff_X_add_C_pow, mul_comm]

  let e := D^[p - 1] (z ^ (p - 1) * D z) - z ^ (p - 1) * D^[p] z
  have same : D'^[p - 1] (u ^ (p - 1) * C (D z)) = u ^ (p - 1) * C (D^[p] z) + C e := by
    ext i
    rw [coeff_iterate, coeff_add, coeff_mul_C, coeff_mul_C, coeff_pow, mul_assoc,
      D.iterate_mul_of_eq_zero _ (by simp)]
    obtain _ | i := i
    · simp [e, -map_sub]
    · rw [D.iterate_pow_mul z (by grind [prime.out.two_le]), coeff_C_succ, add_zero, mul_assoc]

  have dvd : u ∣ u ^ (p - 1) * C (D^[p] z) + C e + C (D z) ^ p := by
    simpa [same, show D' u = C (D z) by simp [u, D']] using
      D'.dvd_iterate_pow_pred_mul_add (p := p) u 1
  have value : 0 = e + D z ^ p := by
    simpa [u, zero_pow (Nat.sub_ne_zero_of_lt prime.out.one_lt), eq_comm (b := (0 : F))] using
      map_dvd (evalRingHom (-z)) dvd
  linear_combination -value

theorem iterate_mul_of_eq_sum {σ : Type*} [Fintype σ] [DecidableEq σ] {z : σ → F} {j : σ}
    (kills : ∀ i ≠ j, D (z i) = 0) {a : (σ → Fin p) → F} {f : F}
    (expansion : f = ∑ α, a α ^ p * ∏ i, z i ^ (α i : ℕ)) :
    D^[p - 1] (f * D (z j)) = f * D^[p] (z j) -
      D (z j) ^ p * ∑ α with (α j : ℕ) + 1 = p, a α ^ p * ∏ i ∈ {j}ᶜ, z i ^ (α i : ℕ) := by

  let c (α : σ → Fin p) := a α ^ p * ∏ i ∈ {j}ᶜ, z i ^ (α i : ℕ)
  have constant (α) : D (c α) = 0 := by
    simp +contextual [c, leibniz_finsetProd, kills, Finset.sum_eq_zero]
  replace expansion : f = ∑ α, c α * z j ^ (α j : ℕ) := by
    simp only [expansion, c, mul_assoc, Fintype.prod_eq_prod_compl_mul j]
  have term (α : σ → Fin p) : D^[p - 1] (c α * z j ^ (α j : ℕ) * D (z j)) =
      c α * z j ^ (α j : ℕ) * D^[p] (z j) - D (z j) ^ p * if (α j : ℕ) + 1 = p then c α else 0 := by
    rw [mul_assoc, D.iterate_mul_of_eq_zero _ (constant α)]
    split_ifs with top
    · rw [Nat.eq_sub_of_add_eq top, iterate_pow_pred_mul]
      ring
    · rw [D.iterate_pow_mul _ (by omega)]
      ring
  have additive (g : (σ → Fin p) → F) : D^[p - 1] (∑ α, g α) = ∑ α, D^[p - 1] (g α) := by
    simpa only [pow_apply_eq_iterate, coeFn_coe] using map_sum (D.toLinearMap ^ (p - 1)) g .univ
  rw [Finset.sum_filter, expansion, Finset.sum_mul, additive]
  simp only [term, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, c]

end Derivation
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H25TateResidue
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/LinearAlgebra/TateResidue.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Module
open scoped LinearMap.FiniteRangeSetoid


variable {k K V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

namespace LinearMap

theorem dualTensorHom_injective : Function.Injective (dualTensorHom k V W) := by

  classical
  let b := Basis.ofVectorSpace k W
  let coeff := TensorProduct.equivFinsuppOfBasisRight (M := Dual k V) b
  have coeff_eq (x i) : coeff x i = b.coord i ∘ₗ dualTensorHom k V W x := by
    induction x <;> simp [*, coeff, comp_add, LinearMap.ext_iff, mul_comm]
  exact fun x y eq ↦ coeff.injective (Finsupp.ext fun i ↦ by rw [coeff_eq, coeff_eq, eq])

def finiteRankTrace : End k V →ₗ[k] k := by
  let f := dualTensorHom k V V
  let g := LinearMap.leftInverse (K := k) (V := TensorProduct k (Dual k V) V)
    (V' := End k V) (by exact f)
  exact contractLeft k V ∘ₗ g

theorem finiteRankTrace_comp_eq_trace [FiniteDimensional k W] (s : W →ₗ[k] V) (r : V →ₗ[k] W) :
    finiteRankTrace (s ∘ₗ r) = trace k W (r ∘ₗ s) := by
  obtain ⟨x, rfl⟩ := dualTensorHom_bijective_of_finite_projective_right.surjective r
  induction x with
  | add x y hx hy => simp only [map_add, comp_add, add_comp, hx, hy]
  | tmul φ w =>
    calc _ = finiteRankTrace (dualTensorHom k V V (φ ⊗ₜ s w)) := by congr; ext; simp
      _ = φ (s w) := by
        rw [finiteRankTrace, comp_apply,
          leftInverse_apply_of_inj (ker_eq_bot.2 dualTensorHom_injective), contractLeft_apply]
      _ = trace k W ((φ ∘ₗ s).smulRight w) := (trace_smulRight (φ ∘ₗ s) w).symm

theorem finiteRankTrace_eq_trace_restrict {U : Submodule k V} [FiniteDimensional k U] {T : End k V}
    (mem : ∀ v, T v ∈ U) : finiteRankTrace T = trace k U (T.restrict fun v _ ↦ mem v) :=
  finiteRankTrace_comp_eq_trace U.subtype (T.codRestrict U mem)

theorem exists_matrix_finiteRankTrace_eq {ι : Type*} [Fintype ι] {U : Submodule k V}
    (e : Basis ι k U) {T : End k V} (mem : ∀ v, T v ∈ U) : ∃ m : Matrix ι ι k,
      (∀ i, T (e i) = ∑ j, m i j • (e j).1) ∧ finiteRankTrace T = m.trace := by
  classical
  have := e.finiteDimensional_of_finite
  let S : End k U := T.restrict fun v _ ↦ mem v
  refine ⟨(toMatrix e e S).transpose, fun i ↦ ?_, ?_⟩
  · simpa [toMatrix_apply, -Basis.sum_repr] using! (congrArg Subtype.val (e.sum_repr (S (e i)))).symm
  · rw [finiteRankTrace_eq_trace_restrict mem, trace_eq_matrix_trace k e, Matrix.trace_transpose]

theorem finiteRankTrace_eq_trace [FiniteDimensional k W] {T : End k V} {S : End k W} {r : V →ₗ[k] W}
    (surjective : Function.Surjective r) (ker_le : ker r ≤ ker T)
    (induced : ∀ v, r (T v) = S (r v)) : finiteRankTrace T = trace k W S := by

  obtain ⟨s, rfl⟩ : ∃ s : W →ₗ[k] V, s ∘ₗ r = T :=
    ⟨liftOfSurjective surjective ⟨T, ker_le⟩, ext fun _ ↦ equivOfSurjective_apply _ ker_le⟩
  rw [finiteRankTrace_comp_eq_trace]
  exact congrArg (trace k W) (ext (surjective.forall.2 induced))

theorem finiteRankTrace_comp_comm {x : V →ₗ[k] W} (hx : x ≈ 0) (y : W →ₗ[k] V) :
    finiteRankTrace (y ∘ₗ x) = finiteRankTrace (x ∘ₗ y) :=
  have : IsNoetherian k x.range := FiniteRangeSetoid.equiv_zero_iff_hasNoetherianRange.mp hx
  (finiteRankTrace_comp_eq_trace (y ∘ₗ x.range.subtype) x.rangeRestrict).trans
    (finiteRankTrace_comp_eq_trace x.range.subtype (x.rangeRestrict ∘ₗ y)).symm

theorem finiteRankTrace_cycle {U : Type*} [AddCommGroup U] [Module k U] {x : V →ₗ[k] W} (hx : x ≈ 0)
    (y : W →ₗ[k] U) (z : U →ₗ[k] V) :
    finiteRankTrace (y ∘ₗ x ∘ₗ z) = finiteRankTrace (x ∘ₗ z ∘ₗ y) :=
  finiteRankTrace_comp_comm (x := x ∘ₗ z) (by grw [hx, zero_comp]) y

namespace FiniteRangeSetoid

variable {a a' b b' : End k V}

theorem equiv_mul (ha : a ≈ a') (hb : b ≈ b') : a * b ≈ a' * b' := equiv_comp hb ha

theorem equiv_sub (ha : a ≈ a') (hb : b ≈ b') : a - b ≈ a' - b' := by
  rw [equiv_iff_hasFiniteRange] at *
  simpa only [sub_sub_sub_comm] using ha.sub hb

theorem finiteRankTrace_lie_congr (ha : a ≈ a') :
    finiteRankTrace ⁅a, b⁆ = finiteRankTrace ⁅a', b⁆ := by
  have comm := finiteRankTrace_comp_comm (x := a - a') (by simpa only [sub_self] using equiv_sub ha (Setoid.refl a')) b
  simp only [comp_sub, sub_comp, map_sub, Ring.lie_def, End.mul_eq_comp] at comm ⊢
  linear_combination -comm

end FiniteRangeSetoid

open FiniteRangeSetoid

variable [CommRing K] [Algebra k K] [Module K V] [IsScalarTower k K V] [Module K W]
  [IsScalarTower k K W] (x : K)

def commutator : (V →ₗ[k] W) →ₗ[k] K →ₗ[k] V →ₗ[k] W :=
  (llcomp k V V W).compl₂ (Algebra.lsmul k k V).toLinearMap - (Algebra.lsmul k k _).toLinearMap.flip

@[simp] theorem commutator_apply (T : V →ₗ[k] W) (v : V) :
    T.commutator x v = T (x • v) - x • T v := rfl

theorem commutator_commutator_comm (T : V →ₗ[k] W) (y : K) :
    (T.commutator x).commutator y = (T.commutator y).commutator x := by
  ext
  simp only [commutator_apply, smul_sub, smul_smul, mul_comm x y]
  abel

theorem finiteRankTrace_commutator_comp {T : W →ₗ[k] V} (hT : T ≈ 0) (P : V →ₗ[k] W) :
    finiteRankTrace (T.commutator x ∘ₗ P) = -finiteRankTrace (T ∘ₗ P.commutator x) := by
  have leibniz : T.commutator x ∘ₗ P + T ∘ₗ P.commutator x =
      T ∘ₗ P ∘ₗ Algebra.lsmul k k V x - Algebra.lsmul k k V x ∘ₗ T ∘ₗ P := by
    ext
    simp
  rw [eq_neg_iff_add_eq_zero, ← map_add, leibniz, map_sub, finiteRankTrace_cycle hT, sub_self]

theorem finiteRankTrace_commutator_smulRight {T : W →ₗ[k] K} (hT : T ≈ 0) (w : W) :
    finiteRankTrace (T.commutator x ∘ₗ smulRight .id w) = 0 := by

  have commutes : commutator (smulRight .id w) x = (0 : K →ₗ[k] W) := ext (by simp [mul_smul])
  rw [finiteRankTrace_commutator_comp x hT, commutes, comp_zero, map_zero, neg_zero]

theorem finiteRankTrace_commutator_mul {T : W →ₗ[k] K} (hT : T.commutator x ≈ 0) (y : K) (w : W) :
    finiteRankTrace (T.commutator (y * x) ∘ₗ smulRight .id w) =
      finiteRankTrace (T.commutator x ∘ₗ smulRight .id (y • w)) +
        finiteRankTrace (T.commutator y ∘ₗ smulRight .id (x • w)) := by

  have leibniz : T.commutator (y * x) ∘ₗ smulRight .id w =
      T.commutator x ∘ₗ smulRight .id (y • w) + T.commutator y ∘ₗ smulRight .id (x • w) -
        (T.commutator x).commutator y ∘ₗ smulRight (.id : End k K) w := by
    ext φ
    simp [smul_smul, mul_sub, mul_comm, mul_left_comm]
    ring
  rw [leibniz, map_sub, finiteRankTrace_commutator_smulRight y hT, sub_zero, map_add]

end LinearMap
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H26Noether
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Polynomial/Multivariate/Noether.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Filter

namespace MvPolynomial

variable {R σ : Type} [CommRing R]

theorem irreducible_iff_totalDegree {κ : Type} [Field κ] {P : MvPolynomial σ κ} :
    Irreducible P ↔ 0 < P.totalDegree ∧ ∀ B D : MvPolynomial σ κ,
      B.totalDegree < P.totalDegree → D.totalDegree < P.totalDegree → P ≠ B * D := by

  have unit_iff {B : MvPolynomial σ κ} (ne : B ≠ 0) : IsUnit B ↔ B.totalDegree = 0 := by
    grind [isUnit_iff_totalDegree_of_isReduced, totalDegree_eq_zero_iff_eq_C, isUnit_iff_ne_zero]
  obtain rfl | ne := eq_or_ne P 0
  · simp
  rw [irreducible_iff, unit_iff ne, pos_iff_ne_zero]
  refine and_congr_right' (forall₂_congr fun B D ↦ ?_)
  by_cases eq : P = B * D
  · obtain ⟨B_ne, D_ne⟩ : B ≠ 0 ∧ D ≠ 0 := by simpa [eq] using ne
    grind [totalDegree_mul_of_isDomain B_ne D_ne]
  · simp [eq]

variable [Finite σ]

theorem exists_ideal_irreducible_map_iff (P : MvPolynomial σ R) {d : ℕ} (pos : 0 < d) :
    ∃ (τ : Type) (_ : Finite τ) (J : Ideal (MvPolynomial τ R)),
      ∀ {κ : Type} [Field κ] (φ : R →+* κ), (P.map φ).totalDegree = d →
        (Irreducible (P.map φ) ↔ zeroLocus κ (J.map (map φ)) = ∅) := by

  let I := (Finsupp.finite_of_degree_lt (σ := σ) d).toFinset
  let B {S : Type} [CommRing S] (c : I → S) := ∑ m : I, c m • monomial m.1 (1 : S)
  let equation := B (X ∘ Sum.inl) * B (X ∘ Sum.inr) - P.map C
  let J := Ideal.span (.range equation.coeff)
  refine ⟨I ⊕ I, inferInstance, J, fun {κ} _ φ degree ↦ ?_⟩
  have zero_iff (x : I ⊕ I → κ) :
      x ∈ zeroLocus κ (J.map (map φ)) ↔ P.map φ = B (x ∘ .inl) * B (x ∘ .inr) :=
    calc _ ↔ equation.map (eval₂Hom φ x) = 0 := by
          rw [MvPolynomial.ext_iff]
          simp [J, Ideal.map_span, zeroLocus_span, coeff_map]
      _ ↔ _ := by simp [equation, B, smul_monomial, map_map, sub_eq_zero, eq_comm (a := P.map φ)]

  have low_iff {D : MvPolynomial σ κ} : D.totalDegree < d ↔ ∃ c, B c = D :=
    calc _ ↔ D ∈ restrictSupport κ I := by
          simp [mem_restrictSupport_iff, totalDegree, Finset.sup_lt_iff pos, I, Set.subset_def,
            Finsupp.degree_apply, Finsupp.sum]
      _ ↔ _ := restrictSupport_eq_span κ _ ▸ Submodule.mem_span_image_finset_iff_exists_fun κ

  simp only [irreducible_iff_totalDegree, degree, pos, true_and, low_iff,
    Set.eq_empty_iff_forall_notMem, zero_iff]
  constructor
  · exact fun none x ↦ none _ _ ⟨_, rfl⟩ ⟨_, rfl⟩
  · rintro none _ _ ⟨c, rfl⟩ ⟨e, rfl⟩
    exact none (Sum.elim c e)

variable [IsDomain R] [Algebra.IsAlgebraic ℤ R] (k : Type) [Field k] [Algebra R k]
  [IsFractionRing R k]

omit [Finite σ] in

theorem eventually_map_mem {J : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R}
    (mem : f.map (algebraMap R k) ∈ J.map (map (algebraMap R k))) :
    ∀ᶠ p in atTop, ∀ (κ : Type) [Field κ] [CharP κ p] (φ : R →+* κ), f.map φ ∈ J.map (map φ) := by

  obtain ⟨a, regular, multiple⟩ := exists_C_mul_mem (nonZeroDivisors R) mem
  filter_upwards [eventually_map_ne_zero (nonZeroDivisors.ne_zero regular)] with p ne κ _ _ φ
  simpa [Ideal.unit_mul_mem_iff_mem _ ((ne κ φ).isUnit.map C)] using
    Ideal.mem_map_of_mem (map φ) multiple

theorem eventually_irreducible_map [IsAlgClosed k] {P : MvPolynomial σ R}
    (hP : Irreducible (P.map (algebraMap R k))) :
    ∀ᶠ p in atTop, ∀ (κ : Type) [Field κ] [CharP κ p] (φ : R →+* κ),
      (∀ i, (P.map φ).degreeOf i = (P.map (algebraMap R k)).degreeOf i) ∧
        Irreducible (P.map φ) := by

  obtain ⟨τ, _, J, irreducible_iff⟩ :=
    P.exists_ideal_irreducible_map_iff (irreducible_iff_totalDegree.1 hP).1
  have one : map (algebraMap R k) 1 ∈ J.map (map (algebraMap R k)) := by
    rw [map_one, ← Ideal.eq_top_iff_one, ← Ideal.radical_eq_top,
      ← vanishingIdeal_zeroLocus_eq_radical (K := k), (irreducible_iff _ rfl).1 hP,
      vanishingIdeal_empty]

  filter_upwards [eventually_map_mem k one, P.support.eventually_all.2 fun m hm ↦
    eventually_map_ne_zero (mem_support_iff.1 hm)] with p one coeff_ne κ _ _ φ
  have support_eq : (P.map φ).support = (P.map (algebraMap R k)).support := by
    rw [P.support_map_of_injective (IsFractionRing.injective R k)]
    exact (support_map_subset ..).antisymm fun m hm ↦ by simpa [coeff_map] using coeff_ne m hm κ φ
  refine ⟨fun i ↦ by simp only [degreeOf_eq_sup, support_eq],
    (irreducible_iff φ (by simp only [totalDegree, support_eq])).2 ?_⟩
  exact Set.eq_empty_of_forall_notMem fun x zero ↦ by simpa using zero _ (one κ φ)

end MvPolynomial
end

-- Merged module: Conjectures.PaperProblems.SerreTorsionUniform.S36SecondCoeff
noncomputable section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/WittVector/SecondCoeff.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Finset MvPolynomial WittJet


private abbrev powerFrob (S : Type*) [CommSemiring S] (p : ℕ) [ExpChar S p] := frobenius S p

namespace WittVector

variable (p : ℕ) {R : Type*} [CommRing R]

def carry (a b : R) : R := -∑ i ∈ Ioo 0 p, (p.choose i / p : ℕ) * a ^ i * b ^ (p - i)

theorem map_carry {R' Φ : Type*} [CommRing R'] [FunLike Φ R R'] [RingHomClass Φ R R'] (φ : Φ)
    (a b : R) : φ (carry p a b) = carry p (φ a) (φ b) := by
  simp [carry]

variable {p} [Fact p.Prime]

theorem natCast_mul_carry (a b : R) : p * carry p a b = a ^ p + b ^ p - (a + b) ^ p := by
  simp [carry, add_pow_prime_eq' (Fact.out : p.Prime), mul_comm, mul_assoc, mul_left_comm]

theorem derivation_carry {K : Type*} [CommRing K] [Algebra K R] (D : Derivation K R R) (a b : R) :
    D (carry p a b) = a ^ (p - 1) * D a + b ^ (p - 1) * D b - (a + b) ^ (p - 1) * D (a + b) := by

  have pderiv_eq (i : Fin 2) : pderiv i (carry p (X 0) (X 1) : MvPolynomial (Fin 2) ℤ) =
      X i ^ (p - 1) - (X 0 + X 1) ^ (p - 1) := by
    apply mul_left_cancel₀ (NeZero.natCast_ne p _)
    have eq := natCast_mul_carry (p := p) (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
    apply_fun pderiv i at eq
    fin_cases i <;> simpa [mul_sub] using eq
  have chain : D (carry p a b) = (a ^ (p - 1) - (a + b) ^ (p - 1)) * D a +
      (b ^ (p - 1) - (a + b) ^ (p - 1)) * D b := by
    simpa [pderiv_eq, map_carry] using
      (D.restrictScalars ℤ).map_aeval_eq_sum_pderiv ![a, b] (carry p (X 0) (X 1))
  rw [chain, map_add]
  ring

theorem ghostComponent_one (x : WittVector p R) :
    ghostComponent 1 x = x.coeff 0 ^ p + p * x.coeff 1 := by
  simp [ghostComponent_apply, add_comm]

theorem add_coeff_one_eq_add_carry (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + carry p (x.coeff 0) (y.coeff 0) := by

  obtain ⟨x, rfl⟩ := map_surjective (p := p) _ (counit_surjective R) x
  obtain ⟨y, rfl⟩ := map_surjective (p := p) _ (counit_surjective R) y
  have ghost := map_add (ghostComponent 1) x y
  simp only [ghostComponent_one, add_coeff_zero] at ghost
  have over_int : (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + carry p (x.coeff 0) (y.coeff 0) := by
    apply mul_left_cancel₀ (NeZero.natCast_ne p _)
    linear_combination ghost - natCast_mul_carry (p := p) (x.coeff 0) (y.coeff 0)
  rw [← map_add, map_coeff, over_int]
  simp [map_carry]

theorem carry_add_carry (a b c : R) :
    carry p a (b + c) + carry p b c = carry p a b + carry p (a + b) c := by
  have assoc := congrArg (fun x : WittVector p _ => x.coeff 1) (add_assoc (teichmuller p a) (teichmuller p b) (teichmuller p c))
  simp only [add_coeff_one_eq_add_carry, add_coeff_zero, teichmuller_coeff_zero] at assoc
  linear_combination -assoc

omit [Fact p.Prime] in

theorem valuation_carry_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) {a b : R} {γ : Γ} (ha : v a ≤ γ) (hb : v b ≤ γ) :
    v (carry p a b) ≤ γ ^ p := by
  refine (v.map_neg _).trans_le (v.map_sum_le fun i hi ↦ ?_)
  grw [map_mul, map_mul, map_pow, map_pow, ha, hb, (v.mem_integer_iff _).1 (natCast_mem _ _),
    one_mul, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ioo.1 hi).2.le]

theorem mul_coeff_one [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by

  obtain ⟨x, rfl⟩ := map_surjective (p := p) _ (counit_surjective R) x
  obtain ⟨y, rfl⟩ := map_surjective (p := p) _ (counit_surjective R) y
  have ghost := map_mul (ghostComponent 1) x y
  simp only [ghostComponent_one, mul_coeff_zero] at ghost
  have over_int : (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) :=
    mul_left_cancel₀ (NeZero.natCast_ne p _) (by linear_combination ghost)
  rw [← map_mul, map_coeff, over_int]
  simp

variable {K S σ : Type*} [CommRing K] [CommRing S] [Algebra K S]
  (f : MvPolynomial σ (WittVector p K))

theorem coeff_zero_eval₂ (z : σ → WittVector p S) :
    (valueAt z f).coeff 0 = aeval (fun l ↦ (z l).coeff 0) (f.map constantCoeff) := by
  rw [← constantCoeff_apply, eval₂_comp_left, aeval_def, eval₂_map]
  rfl

def coeffOneAtTeichmuller : MvPolynomial σ K :=
  (valueAt (fun l ↦ teichmuller p (X l)) f).coeff 1

theorem aeval_coeffOneAtTeichmuller (x : σ → S) :
    aeval x (coeffOneAtTeichmuller f) = (valueAt (teichmuller p ∘ x) f).coeff 1 := by
  rw [coeffOneAtTeichmuller, ← RingHom.coe_coe, ← map_coeff, eval₂_comp_left]
  congr 2 <;> ext <;> simp

variable [Fintype σ] [CharP S p]

theorem coeff_one_eval₂ (z : σ → WittVector p S) :
    (valueAt z f).coeff 1 =
      aeval (fun l ↦ (z l).coeff 0) (coeffOneAtTeichmuller f) + ∑ l, aeval (fun l ↦ (z l).coeff 0)
        (pderiv l (f.map constantCoeff)) ^ p * (z l).coeff 1 := by

  let δ (f : MvPolynomial σ (WittVector p K)) :=
    (valueAt z f).coeff 1 - (valueAt (teichmuller p ∘ fun l ↦ (z l).coeff 0) f).coeff 1
  suffices chain : ∀ f, δ f = ∑ l, (valueAt z (pderiv l f)).coeff 0 ^ p * (z l).coeff 1 by
    simpa only [← sub_eq_iff_eq_add', pderiv_map, aeval_coeffOneAtTeichmuller, ← coeff_zero_eval₂]
      using chain f
  apply eq_sum_pderiv_smul <| (powerFrob S p).comp <| constantCoeff.comp (eval₂Hom _ z)
  case const => simp [δ]
  case var => simp [δ]
  case add =>

    intro f g
    simp [δ, add_coeff_one_eq_add_carry, coeff_zero_eval₂]
    ring
  case mul =>

    intro f g
    simp only [RingHom.comp_apply, powerFrob, frobenius_def]
    simp [δ, mul_coeff_one, coeff_zero_eval₂]
    ring

theorem derivation_coeff_one_eval₂ (D : Derivation K S S) (z : σ → WittVector p S) :
    let Fd (y : WittVector p S) := D (y.coeff 1) + y.coeff 0 ^ (p - 1) * D (y.coeff 0)
    Fd (valueAt z f) = ∑ l, (valueAt z (pderiv l f)).coeff 0 ^ p * Fd (z l) := by

  intro Fd
  have add (x y) : Fd (x + y) = Fd x + Fd y := by

    simp only [Fd, add_coeff_zero, add_coeff_one_eq_add_carry, map_add, derivation_carry]
    ring
  have mul (x y) : Fd (x * y) = x.coeff 0 ^ p * Fd y + y.coeff 0 ^ p * Fd x := by
    have constant (a : S) : D (a ^ p) = 0 := by simp
    simp only [Fd, mul_coeff_zero, mul_coeff_one, map_add, D.leibniz, constant]
    rw [← pow_sub_one_mul (NeZero.ne p) (x.coeff 0), ← pow_sub_one_mul (NeZero.ne p) (y.coeff 0)]
    ring
  revert f
  apply eq_sum_pderiv_smul <| (powerFrob S p).comp <| constantCoeff.comp (eval₂Hom _ z)
  case const => simp [Fd]
  case var => simp
  case add => simp [add]
  case mul =>
    simp only [RingHom.comp_apply, powerFrob, frobenius_def]
    simp [mul]

end WittVector
end

-- Merged module: Conjectures.CenterManuscripts.PlaneHighFiniteness.H01Operator
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Cartier/Operator.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

namespace Cartier

open FunctionField IntermediateField MvPolynomial Set

variable {κ L : Type} [Field κ] [Field L] [Algebra κ L] {p : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in

theorem prod_pow_eq_pow_mul_prod_pow_mod {A : Type} [CommMonoid A] (p : ℕ) (z : σ → A) (γ : σ → ℕ) :
    ∏ i, z i ^ γ i = (∏ i, z i ^ (γ i / p)) ^ p * ∏ i, z i ^ (γ i % p) := by
  simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add, Nat.div_add_mod']

variable {z : σ → L} {f : L} [Fact p.Prime] [CharP L p]

variable (p z) in

def IsPIndependent : Prop :=
  LinearIndependent (frobenius L p).fieldRange fun α : σ → Fin p ↦ ∏ i, z i ^ (α i : ℕ)

variable (p z) in

noncomputable def cartierOperator : L →+ L :=
  let ℓ := (Finsupp.linearCombination (frobenius L p).fieldRange
    fun α : σ → Fin p ↦ ∏ i, z i ^ (α i : ℕ)).leftInverse
  .mk' (fun f ↦ (frobenius L p).rangeRestrictFieldEquiv.symm (ℓ f fun _ ↦ .rev 0)) (by simp)

omit [DecidableEq σ] in

theorem cartierOperator_pow_mul (a f : L) : (cartierOperator p) z (a ^ p * f) = a * (cartierOperator p) z f := by
  let e := (frobenius L p).rangeRestrictFieldEquiv
  have root : a ^ p * f = e a • f := rfl
  simp [cartierOperator, root, e]

namespace IsPIndependent

variable (hz : IsPIndependent p z)
include hz

omit [DecidableEq σ] in

theorem cartierOperator_monomial (α : σ → Fin p) :
    (cartierOperator p) z (∏ i, z i ^ (α i : ℕ)) = if ∀ i, (α i : ℕ) + 1 = p then 1 else 0 := by
  have coefficients := LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 hz) (.single α 1)
  have top (n : Fin p) : n = .rev 0 ↔ (n : ℕ) + 1 = p := by grind
  rw [Finsupp.linearCombination_single, one_smul] at coefficients
  simp [cartierOperator, coefficients, Finsupp.single_apply, funext_iff, top,
    apply_ite (frobenius L p).rangeRestrictFieldEquiv.symm]

omit [DecidableEq σ] in

theorem cartierOperator_monomial_mul (α β : σ → Fin p) :
    (cartierOperator p) z ((∏ i, z i ^ (α i : ℕ)) * ∏ i, z i ^ (β i : ℕ)) = if α = Fin.rev ∘ β then 1 else 0 := by

  have remainder (m n : Fin p) : ((m : ℕ) + n) % p + 1 = p ↔ m = n.rev := by
    rw [← Fin.val_add, Fin.val_add_eq_ite]
    grind
  have quotient (n : Fin p) : ((n.rev : ℕ) + n) / p = 0 := Nat.div_eq_of_lt (by grind)
  have value : (cartierOperator p) z (∏ i, z i ^ (((α i : ℕ) + β i) % p)) = if α = Fin.rev ∘ β then 1 else 0 := by
    simpa [Fin.val_add, remainder, funext_iff] using hz.cartierOperator_monomial (α + β)
  simp only [← Finset.prod_mul_distrib, ← pow_add]
  rw [prod_pow_eq_pow_mul_prod_pow_mod p, cartierOperator_pow_mul, value]
  split_ifs with same <;> simp [same, quotient, -Fin.val_rev]

theorem cartierOperator_sum_mul_monomial_eq_coeff (a : (σ → Fin p) → L) (β : σ → Fin p) :
    (cartierOperator p) z ((∑ α, a α ^ p * ∏ i, z i ^ (α i : ℕ)) * ∏ i, z i ^ (β i : ℕ)) = a (Fin.rev ∘ β) := by
  simp [Finset.sum_mul, mul_assoc, cartierOperator_pow_mul, hz.cartierOperator_monomial_mul]

omit [DecidableEq σ] in

theorem cartierOperator_pow_mul_prod_pow_sub_one (a : L) :
    (cartierOperator p) z (a ^ p * ∏ i, z i ^ (p - 1)) = a := by
  have top : (cartierOperator p) z (∏ i, z i ^ (p - 1)) = 1 := by
    simpa using hz.cartierOperator_monomial_mul (Fin.rev ∘ 0) 0
  rw [cartierOperator_pow_mul, top, mul_one]

end IsPIndependent

variable (p z) in

abbrev pthField : IntermediateField (frobenius L p).fieldRange L := adjoin _ (range z)

theorem mem_pthField_iff :
    f ∈ pthField p z ↔ ∃ a : (σ → Fin p) → L, f = ∑ α, a α ^ p * ∏ i, z i ^ (α i : ℕ) := by
  let E := (frobenius L p).fieldRange

  have algebraic (x : L) : IsAlgebraic E x :=
    .of_pow (NeZero.pos p) (.of_mem ⟨x, rfl⟩)
  have spans : (pthField p z).toSubalgebra.toSubmodule =
      .span E (range fun α : σ → Fin p ↦ ∏ i, z i ^ (α i : ℕ)) := by
    rw [adjoin_toSubalgebra_of_isAlgebraic fun x _ ↦ algebraic x, Algebra.adjoin_eq_span]
    refine Submodule.span_eq_span (fun _ product ↦ ?_) (range_subset_iff.2 fun α ↦ ?_)
    · obtain ⟨γ, rfl⟩ := Submonoid.exists_of_mem_closure_range _ _ product
      rw [prod_pow_eq_pow_mul_prod_pow_mod p]
      exact Submodule.smul_mem _ (⟨_, _, rfl⟩ : E)
        (Submodule.subset_span ⟨fun i ↦ Fin.ofNat p (γ i), rfl⟩)
    · exact Submodule.subset_span
        (prod_mem fun i _ ↦ pow_mem (Submonoid.subset_closure (by simp)) _)

  have roots : Function.Surjective fun a : L ↦ (⟨a ^ p, a, rfl⟩ : E) := fun ⟨_, a, rfl⟩ ↦ ⟨a, rfl⟩
  refine (SetLike.ext_iff.1 spans f).trans ?_
  rw [Submodule.mem_span_range_iff_exists_fun, roots.comp_left.exists]
  simp [Subfield.smul_def, eq_comm]

omit [Fintype σ] [DecidableEq σ] in

theorem mem_pthField_of_isSeparable [PerfectField κ]
    (separable : Algebra.IsSeparable (adjoin κ (range z)) L) (f : L) : f ∈ pthField p z := by

  have : CharP κ p := (Algebra.charP_iff κ L p).2 ‹_›
  set S := pthField p z
  set F := adjoin κ (range z)
  have powers (a : L) : a ^ p ∈ S := S.algebraMap_mem ⟨_, a, rfl⟩
  have rational : F.toSubfield ≤ S.toSubfield := adjoin_le_subfield κ _
    (by simp [range_subset_iff, (surjective_frobenius κ p).forall, frobenius_def, powers])
    (subset_adjoin _ _)

  have generate : ⊤ = adjoin F (range fun a : L ↦ a ^ p) := by
    simpa using adjoin_eq_adjoin_pow_expChar_of_isSeparable' F L univ p
  exact adjoin_le_subfield F _ (K := S.toSubfield) (range_subset_iff.2 fun c ↦ rational c.2)
    (range_subset_iff.2 powers) (generate.le mem_top)

theorem IsPIndependent.exists_cartierOperator_mul_ne_zero (hz : IsPIndependent p z)
    (hf : f ∈ pthField p z) (ne : f ≠ 0) :
    ∃ γ : σ → Fin p, (cartierOperator p) z (f * ∏ i, z i ^ (γ i : ℕ)) ≠ 0 := by
  obtain ⟨a, rfl⟩ := mem_pthField_iff.1 hf
  obtain ⟨α, -, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact ⟨Fin.rev ∘ α, (hz.cartierOperator_sum_mul_monomial_eq_coeff ..).trans_ne
    (by simp_all [Function.comp_def, NeZero.ne p])⟩

theorem IsPIndependent.cartierOperator_sumElim (hz : IsPIndependent p z) (hf : f ∈ pthField p z)
    {τ : Type} [Fintype τ] {y : τ → L} (hy : IsPIndependent p (Sum.elim z y)) :
    (cartierOperator p) (Sum.elim z y) (f * ∏ i, y i ^ (p - 1)) = (cartierOperator p) z f := by
  obtain ⟨a, rfl⟩ := mem_pthField_iff.1 hf
  have monomial (α : σ → Fin p) :
      (cartierOperator p) (Sum.elim z y) ((∏ i, z i ^ (α i : ℕ)) * ∏ i, y i ^ (p - 1)) =
        (cartierOperator p) z (∏ i, z i ^ (α i : ℕ)) := by
    simpa [hz.cartierOperator_monomial, Nat.sub_add_cancel NeZero.one_le] using
      hy.cartierOperator_monomial (Sum.elim α fun _ ↦ .rev 0)
  simp only [Finset.sum_mul, map_sum, mul_assoc, cartierOperator_pow_mul, monomial]

variable {δ : Derivation κ L L} {j : σ} (dual : ∀ i, δ (z i) = if j = i then 1 else 0)
include dual

theorem iterate_char_eq_zero (hf : f ∈ pthField p z) : δ^[p] f = 0 := by

  obtain ⟨E, eq⟩ := δ.exists_coe_eq_iterate (p := p)
  have kills (i) : E (z i) = 0 := eq ▸ δ.iterate_char_eq_zero _ (by simp [dual, apply_ite δ])
  obtain ⟨a, rfl⟩ := mem_pthField_iff.1 hf
  simp [← eq, E.leibniz_finsetProd, kills]

namespace IsPIndependent

variable (hz : IsPIndependent p z) {w : σ → L} (hw : IsPIndependent p w)
  (same : ∀ i ≠ j, w i = z i) (le : pthField p w ≤ pthField p z) (hf : f ∈ pthField p w)
include hz

include hw same le hf in

theorem cartierOperator_pow_mul_iterate :
    (cartierOperator p) z (z j ^ (p - 1) * δ^[p - 1] (f * δ (w j))) = -(δ (w j) * (cartierOperator p) w f) := by

  obtain ⟨a, expansion⟩ := mem_pthField_iff.1 hf
  let c := ∑ α with (α j : ℕ) + 1 = p, a α ^ p * ∏ i ∈ {j}ᶜ, w i ^ (α i : ℕ)
  have hochschild : δ^[p - 1] (f * δ (w j)) = -(δ (w j) ^ p * c) := by
    rw [δ.iterate_mul_of_eq_sum (by simp +contextual [same, dual, eq_comm]) expansion,
      iterate_char_eq_zero dual (le (subset_adjoin _ _ ⟨j, rfl⟩)), mul_zero, zero_sub]

  have terms : z j ^ (p - 1) * c = ∑ α with (α j : ℕ) + 1 = p, a α ^ p * ∏ i, z i ^ (α i : ℕ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α top ↦ ?_
    rw [Fintype.prod_eq_mul_prod_compl j, mul_left_comm, show p - 1 = α j by grind,
      Finset.prod_congr rfl fun i hi ↦ by rw [same i (by simpa using hi)]]
  have top : (cartierOperator p) z (z j ^ (p - 1) * c) = (cartierOperator p) w f := by
    simp only [terms, expansion, map_sum, cartierOperator_pow_mul, hz.cartierOperator_monomial,
      hw.cartierOperator_monomial]
    exact Finset.sum_subset (by simp) (by simp +contextual [not_forall_of_exists_not ⟨j, _⟩])
  rw [hochschild, mul_neg, mul_left_comm, map_neg, cartierOperator_pow_mul, top]

theorem cartierOperator_pow_mul_iterate_self (hf : f ∈ pthField p z) :
    (cartierOperator p) z (z j ^ (p - 1) * δ^[p - 1] f) = -(cartierOperator p) z f := by
  simpa [dual] using hz.cartierOperator_pow_mul_iterate dual hz (by simp) le_rfl hf

theorem cartierOperator_derivation_eq_zero (all : ∀ f, f ∈ pthField p z) (b : L) :
    (cartierOperator p) z (δ b) = 0 := by

  have zero : δ^[p - 1] (δ b) = 0 := by
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel NeZero.one_le,
      iterate_char_eq_zero dual (all b)]
  rw [← neg_eq_zero, ← hz.cartierOperator_pow_mul_iterate_self dual (all _), zero, mul_zero,
    map_zero]

include hw same le hf in

theorem cartierOperator_mul_derivation (mem : δ (w j) ∈ pthField p z) :
    (cartierOperator p) z (δ (w j) * f) = δ (w j) * (cartierOperator p) w f := by

  rw [← neg_inj, ← hz.cartierOperator_pow_mul_iterate dual hw same le hf, mul_comm f,
    hz.cartierOperator_pow_mul_iterate_self dual (mul_mem mem (le hf))]

end IsPIndependent

end Cartier
end
