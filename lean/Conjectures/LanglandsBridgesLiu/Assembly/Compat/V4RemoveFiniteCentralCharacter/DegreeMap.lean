-- Adapted from community proof Conjectures.LanglandsBridges.V4RemoveFiniteCentralCharacter.DegreeMap.
-- Source revision 5e523a54c5ddaa4a4edeeb699cae2b2a4b769e27, original SHA256 31c66485f33cc2356456cd67258401e89713529094dd943132e3d1cc75ecbed1.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.V4TwistedMatrixAdelicDiscreteness
import Conjectures.LanglandsBridges.V4RemoveFiniteCentralCharacter.DegreeSection
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4RemoveFiniteCentralCharacter.PicardCompact
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4RemoveFiniteCentralCharacter.CenterTorus
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4RemoveFiniteCentralCharacter.BlockDegree

namespace V4ICCDL
noncomputable section

open Filter Topology MvPolynomial
open scoped BigOperators Classical RestrictedProduct
open LB4Liuxiv
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open LB4Liuxiv.FunctionFieldIdeleDegree
open LB4Liuxiv.FunctionFieldPrincipalDegree
open V4WTDU.GlobalNormCenter

/-!
Assembly of the raw block-determinant degree map degRaw and the compact
degree-zero center cover T0 for V4InnerCenterCompactDegreeLattice.
-/

section Assembly

lemma prod_zpow_sum_zero {ι : Type*} {G : Type*} [CommGroupWithZero G]
    (s : Finset ι) (a : G) (ha : a ≠ 0) (f : ι → ℤ) :
    (∏ i ∈ s, a ^ f i) = a ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← zpow_add₀ ha]

lemma prod_zpow_sum_group {ι : Type*} {G : Type*} [CommGroup G]
    (s : Finset ι) (a : G) (f : ι → ℤ) :
    (∏ i ∈ s, a ^ f i) = a ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← zpow_add]

/-- Diagonal torus inverse identity: `T w (t⁻¹) * T w t = 1`. -/
lemma T_inv_mul_T {n r : ℕ} {E : Type} [Field E] (w : Fin n → Fin r → ℤ) (t : Fin r → Eˣ) :
    V4WTDU.T w (fun k => (t k)⁻¹) * V4WTDU.T w t = 1 := by
  ext i k
  simp only [V4WTDU.T, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · rw [← Units.val_mul]
    suffices V4WTDU.ev (fun l => (t l)⁻¹) (w i) * V4WTDU.ev t (w i) = 1 by rw [this, Units.val_one]
    simp only [V4WTDU.ev, ← Finset.prod_mul_distrib, inv_zpow, inv_mul_cancel, Finset.prod_const_one]
  · rfl

/-- Order invariance under a field automorphism pulling back one place to another. -/
lemma ordAt_eq_of_comap
    {k₀ L₀ : Type*} [Field k₀] [Field L₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : IsGlobalFunctionField k₀ L₀)
    (γ : L₀ ≃+* L₀)
    (w₀ w₁ : GlobalFunctionFieldPlace k₀ L₀)
    (hcomap : ∀ x : L₀, x ∈ w₀.valSubring ↔ γ x ∈ w₁.valSubring)
    (z : L₀ˣ) :
    ordAt h₀ w₀ (Units.map (algebraMap L₀ w₀.localField).toMonoidHom z) =
    ordAt h₀ w₁ (Units.map (algebraMap L₀ w₁.localField).toMonoidHom (Units.map γ.toMonoidHom z)) := by
  let f₀ : L₀ˣ → ℤ := fun u => ordAt h₀ w₀ (Units.map (algebraMap L₀ w₀.localField).toMonoidHom u)
  let f₁ : L₀ˣ → ℤ := fun u =>
    ordAt h₀ w₁ (Units.map (algebraMap L₀ w₁.localField).toMonoidHom (Units.map γ.toMonoidHom u))
  have hf₀_mul : ∀ u v, f₀ (u * v) = f₀ u + f₀ v := fun u v => by
    simp only [f₀, map_mul, ordAt_mul]
  have hf₁_mul : ∀ u v, f₁ (u * v) = f₁ u + f₁ v := fun u v => by
    simp only [f₁, map_mul, ordAt_mul]
  have hf₀_zpow : ∀ u (m : ℤ), f₀ (u ^ m) = m * f₀ u := fun u m => by
    simp only [f₀, map_zpow, ordAt_zpow]
  have hf₁_zpow : ∀ u (m : ℤ), f₁ (u ^ m) = m * f₁ u := fun u m => by
    simp only [f₁, map_zpow, ordAt_zpow]
  have hf_nonneg : ∀ u : L₀ˣ, 0 ≤ f₀ u ↔ 0 ≤ f₁ u := fun u => by
    simp only [f₀, f₁, ordAt_nonneg_iff]
    change algebraMap L₀ w₀.localField u.val ∈ w₀.localIntegers ↔
      algebraMap L₀ w₁.localField (γ u.val) ∈ w₁.localIntegers
    rw [w₀.mem_localIntegers_iff, w₁.mem_localIntegers_iff, hcomap]
  have hf_zero : ∀ u : L₀ˣ, f₀ u = 0 ↔ f₁ u = 0 := fun u => by
    have h0 : f₀ u = 0 ↔ 0 ≤ f₀ u ∧ 0 ≤ f₀ u⁻¹ := by
      have hinv : f₀ u⁻¹ = -f₀ u := by
        have := hf₀_mul u u⁻¹
        rw [mul_inv_cancel] at this
        have h1 : f₀ 1 = 0 := by simp [f₀, ordAt_one]
        omega
      omega
    have h1 : f₁ u = 0 ↔ 0 ≤ f₁ u ∧ 0 ≤ f₁ u⁻¹ := by
      have hinv : f₁ u⁻¹ = -f₁ u := by
        have := hf₁_mul u u⁻¹
        rw [mul_inv_cancel] at this
        have h2 : f₁ 1 = 0 := by simp [f₁, ordAt_one]
        omega
      omega
    rw [h0, h1, hf_nonneg u, hf_nonneg u⁻¹]
  have hpick : ∀ (w : GlobalFunctionFieldPlace k₀ L₀),
      ∃ u : L₀ˣ, ordAt h₀ w (Units.map (algebraMap L₀ w.localField).toMonoidHom u) = 1 := by
    intro w
    obtain ⟨π, hπ⟩ := exists_ordAt_one h₀ w
    have hπ_ne : Valued.v (R := w.localField) π.val ≠ 0 := by simp [π.ne_zero]
    have hmem_cl : π.val ∈ closure (Set.range (algebraMap L₀ w.localField)) := by
      rw [w.algebraMap_denseRange.closure_eq]; trivial
    obtain ⟨_, hval, a, rfl⟩ := mem_closure_iff_nhds.mp hmem_cl
      {y : w.localField | Valued.v (R := w.localField) y = Valued.v (R := w.localField) π.val}
      (Valued.locally_const hπ_ne)
    change Valued.v (R := w.localField) (algebraMap L₀ w.localField a) = Valued.v (R := w.localField) π.val at hval
    have ha_ne : a ≠ 0 := fun h0 => by rw [h0, map_zero, map_zero] at hval; exact hπ_ne hval.symm
    refine ⟨Units.mk0 a ha_ne, ?_⟩
    have hord_eq : ordAt h₀ w (Units.map (algebraMap L₀ w.localField).toMonoidHom (Units.mk0 a ha_ne)) =
        ordAt h₀ w π := by
      have hq : ordAt h₀ w (Units.map (algebraMap L₀ w.localField).toMonoidHom (Units.mk0 a ha_ne) * π⁻¹) = 0 := by
        have hv : Valued.v (R := w.localField)
            (Units.map (algebraMap L₀ w.localField).toMonoidHom (Units.mk0 a ha_ne) * π⁻¹).val = 1 := by
          rw [Units.val_mul, map_mul]
          have hinv_v : Valued.v (R := w.localField) (π⁻¹).val = (Valued.v (R := w.localField) π.val)⁻¹ := by
            have h1 := congrArg (Valued.v (R := w.localField)) π.inv_val
            rw [map_mul, map_one] at h1
            exact eq_inv_of_mul_eq_one_left h1
          change Valued.v (R := w.localField) (algebraMap L₀ w.localField a) *
            Valued.v (R := w.localField) (π⁻¹).val = 1
          rw [hinv_v, hval, mul_inv_cancel₀ hπ_ne]
        have := w.localValuation_discrete h₀
        exact (DiscreteValuationOrder.ord_eq_zero_iff (valuationAt w) _).mpr hv
      rw [ordAt_mul] at hq
      have hinv_ord : ordAt h₀ w π⁻¹ = -ordAt h₀ w π := by
        have := ordAt_mul h₀ w π π⁻¹
        rw [mul_inv_cancel, ordAt_one] at this; omega
      omega
    exact hord_eq.trans hπ
  obtain ⟨u₀, hu₀⟩ := hpick w₀
  change f₀ u₀ = 1 at hu₀
  obtain ⟨u₁', hu₁'⟩ := hpick w₁
  let u₁ : L₀ˣ := Units.map γ.symm.toMonoidHom u₁'
  have hu₁ : f₁ u₁ = 1 := by
    have hmap : Units.map γ.toMonoidHom u₁ = u₁' := by apply Units.ext; simp [u₁]
    change ordAt h₀ w₁ (Units.map (algebraMap L₀ w₁.localField).toMonoidHom (Units.map γ.toMonoidHom u₁)) = 1
    rw [hmap]
    exact hu₁'
  have ha_pos : 0 < f₁ u₀ := by
    have hge : 0 ≤ f₁ u₀ := (hf_nonneg u₀).mp (by omega)
    have hne : f₁ u₀ ≠ 0 := fun h0 => by have := (hf_zero u₀).mpr h0; omega
    omega
  have hb_pos : 0 < f₀ u₁ := by
    have hge : 0 ≤ f₀ u₁ := (hf_nonneg u₁).mpr (by omega)
    have hne : f₀ u₁ ≠ 0 := fun h0 => by have := (hf_zero u₁).mp h0; omega
    omega
  have hab : f₀ u₁ * f₁ u₀ = 1 := by
    have h0 : f₀ (u₀ ^ (f₀ u₁) * u₁⁻¹) = 0 := by
      rw [hf₀_mul, hf₀_zpow, hu₀]
      have hinv : f₀ u₁⁻¹ = -f₀ u₁ := by
        have := hf₀_mul u₁ u₁⁻¹
        rw [mul_inv_cancel] at this
        have h1 : f₀ 1 = 0 := by simp [f₀, ordAt_one]
        omega
      omega
    have h1 := (hf_zero _).mp h0
    rw [hf₁_mul, hf₁_zpow] at h1
    have hinv1 : f₁ u₁⁻¹ = -f₁ u₁ := by
      have := hf₁_mul u₁ u₁⁻¹
      rw [mul_inv_cancel] at this
      have h2 : f₁ 1 = 0 := by simp [f₁, ordAt_one]
      omega
    omega
  have hf1_u0 : f₁ u₀ = 1 := by nlinarith
  have hm0 : f₁ (z * u₀ ^ (-f₁ z)) = 0 := by
    rw [hf₁_mul, hf₁_zpow, hf1_u0]; ring
  have hm1 := (hf_zero _).mpr hm0
  rw [hf₀_mul, hf₀_zpow, hu₀] at hm1
  change f₀ z = f₁ z
  omega

/-- Packaged raw block-determinant degree map data (Steps 1-4) for modular proof assembly. -/
structure DegRawData
    (p n r : ℕ) [hp : Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (V : PlaceF F → ValuationSubring (AlgebraicClosure F))
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hV : ∀ v, (V v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (j : ∀ v, (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v)) where
  hK_open : ∀ v : PlaceF F, IsOpen (K v : Set (H v))
  hK_comp : ∀ v : PlaceF F, IsCompact (K v : Set (H v))
  hrat_lift : ∀ g ∈ G,
    ((∀ i k, IsSeparable F (g.val i k)) ∧
      ∀ g₁ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        (d g₁).val.val * (Matrix.of fun i k => g₁ (g.val (σ g₁⁻¹ i) (σ g₁⁻¹ k))) * (d g₁).val.inv = g.val) →
    ∃! x : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite,
      ∀ v, (x v).val.val = (j v).val * (Matrix.of fun a b => incV (V v) (g.val a b)) * (j v).inv
  L₀ : IntermediateField F (BF F)
  hL₀_fd : FiniteDimensional F L₀
  hL₀_gal : IsGalois F L₀
  hL₀_fix : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, g ∈ L₀.fixingSubgroup ↔ σ g = 1
  k₀ : Type
  instField_k0 : Field k₀
  instAlg_k0 : Algebra k₀ L₀
  instAlgRat_k0 : Algebra (RatFunc k₀) L₀
  h₀ : @IsGlobalFunctionField k₀ L₀ instField_k0 _ instAlg_k0 instAlgRat_k0
  a_wt : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ))
  R_wt : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ))
  R' : (L₀ ≃ₐ[F] L₀) →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ))
  ha_wt : ∀ g i, a_wt g (w i) = w (σ g i)
  hpair_aR : ∀ g m e, V4WTDU.pair (a_wt g m) (R_wt g e) = V4WTDU.pair m e
  hpair_wR : ∀ g i e, V4WTDU.pair (w (σ g i)) (R_wt g e) = V4WTDU.pair (w i) e
  hR_Z : ∀ g e, (∀ d0 ∈ D, V4WTDU.pair d0.1 e = 0) → ∀ d0 ∈ D, V4WTDU.pair d0.1 (R_wt g e) = 0
  hR' : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, R' (g.restrictNormal L₀) = R_wt g
  ha_L0 : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y : L₀, g y.val = y.val) → a_wt g = 1
  hR'_Z : ∀ (γ : L₀ ≃ₐ[F] L₀) (e : Fin r → ℤ),
    (∀ d0 ∈ D, V4WTDU.pair d0.1 e = 0) → ∀ d0 ∈ D, V4WTDU.pair d0.1 (R' γ e) = 0
  d0 : ℕ
  blkSet : Fin d0 → Finset (Fin n)
  hblk_nonempty : ∀ α : Fin d0, (blkSet α).Nonempty
  hblk_mem : ∀ i : Fin n, ∃ α : Fin d0, i ∈ blkSet α
  hblk_same : ∀ α : Fin d0, ∀ i ∈ blkSet α, ∀ k ∈ blkSet α, ∀ e : Fin r → ℤ,
    ((∀ d0 ∈ D, V4WTDU.pair d0.1 e = 0) ∧
      ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ l : Fin n,
        V4WTDU.pair (w (σ g l)) e = V4WTDU.pair (w l) e) →
    V4WTDU.pair (w i) e = V4WTDU.pair (w k) e
  hblk_perm : ∀ (α : Fin d0) (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (i : Fin n),
    σ g i ∈ blkSet α ↔ i ∈ blkSet α
  hblk_zero : ∀ {E : Type} [Field E] (_inc : BF F →+* E) (g : (Matrix (Fin n) (Fin n) E)ˣ),
    (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (V4WTDU.cd g.val g.inv) f = 0) →
    ∀ α : Fin d0, ∀ i ∈ blkSet α, ∀ k, k ∉ blkSet α → g.val i k = 0
  hblk_zero_inv : ∀ {E : Type} [Field E] (_inc : BF F →+* E) (g : (Matrix (Fin n) (Fin n) E)ˣ),
    (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (V4WTDU.cd g.val g.inv) f = 0) →
    ∀ α : Fin d0, ∀ i ∈ blkSet α, ∀ k, k ∉ blkSet α → g.inv i k = 0
  vOf : @GlobalFunctionFieldPlace k₀ L₀ instField_k0 _ instAlg_k0 → PlaceF F
  γOf : @GlobalFunctionFieldPlace k₀ L₀ instField_k0 _ instAlg_k0 → (L₀ ≃ₐ[F] L₀)
  hplData : ∀ w₀, @placeAbove F _ L₀ k₀ instField_k0 instAlg_k0 instAlgRat_k0 h₀
    (vOf w₀) (V (vOf w₀)) (hV (vOf w₀)) (γOf w₀) = w₀
  hvOf_eq : ∀ (v : PlaceF F) (γ : L₀ ≃ₐ[F] L₀),
    vOf (@placeAbove F _ L₀ k₀ instField_k0 instAlg_k0 instAlgRat_k0 h₀ v (V v) (hV v) γ) = v
  bdetU : (v : PlaceF F) → Fin d0 → H v → (Ev (V v))ˣ
  hbdet_val : ∀ v α x, (bdetU v α x).val = blockDet (blkSet α) x.val.val
  hbdet_in_L0 : ∀ v α x, (bdetU v α x).val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val)
  ordBlk : (v : PlaceF F) → Fin d0 → H v → ℤ
  hordBlk_eq : ∀ v α x, ordBlk v α x =
    @ordAtL0 F _ L₀ k₀ instField_k0 instAlg_k0 instAlgRat_k0 h₀ v (V v) (hV v)
      (bdetU v α x) (hbdet_in_L0 v α x)
  hordBlk_mul : ∀ v α x y, ordBlk v α (x * y) = ordBlk v α x + ordBlk v α y
  hordBlk_K : ∀ v α (x : H v), x ∈ K v → ordBlk v α x = 0
  degRaw : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite →*
    Multiplicative (Fin d0 → ℤ)
  hdegRaw_apply : ∀ x α, (Multiplicative.toAdd (degRaw x)) α =
    ∑ᶠ w₀ : @GlobalFunctionFieldPlace k₀ L₀ instField_k0 _ instAlg_k0,
      (w₀.degree : ℤ) * ordBlk (vOf w₀) α (x (vOf w₀))
  hdegRaw_loc : IsLocallyConstant degRaw
  hdegRaw_rat : ∀ b,
    (∃ y, ((∀ i k, IsSeparable F (y i k)) ∧
        ∀ g₁ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
          (d g₁).val.val * (Matrix.of fun i k => g₁ (y (σ g₁⁻¹ i) (σ g₁⁻¹ k))) * (d g₁).val.inv = y) ∧
      ∀ v, (b v).val.val = (j v).val * (Matrix.of fun a b =>
        (↑(WithVal.toVal (V v).valuation (y a b)) : (V v).valuation.Completion)) * (j v).inv) →
    degRaw b = 1
  hdegRaw_K : ∀ x, (∀ v, x v ∈ K v) → degRaw x = 1
  hdegRaw_unip : ∀ y,
    (∀ v : PlaceF F, ∃ (gv : (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
      (key : Fin n → ℤ),
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (V v).valuation.Completion)
        (V4WTDU.cd gv.val gv.inv) f = 0) ∧
      ∀ i k, key i ≤ key k → (gv.inv * (y v).val.val * gv.val) i k = if i = k then 1 else 0) →
    degRaw y = 1
  hdegRaw_linear : ∀ v : PlaceF F, ∃ c_v : Fin d0 → Fin r → ℤ,
    let base := closure (Set.range fun x : F =>
      (↑(WithVal.toVal (V v).valuation (algebraMap F (AlgebraicClosure F) x)) :
        (V v).valuation.Completion))
    let Ov := (Valued.v (R := (V v).valuation.Completion)).valuationSubring
    ∀ t : (V v).valuation.Completion,
      (t ∈ base ∧ t ≠ 0 ∧ ∀ x ∈ base,
        (x ∈ Ov ∧ (x = 0 ∨ x⁻¹ ∉ Ov)) ↔ ∃ y ∈ base, y ∈ Ov ∧ x = t * y) →
      ∀ (key : Fin n → ℤ) (b : H v) (e : Fin r → ℤ),
        (∀ i k, key i ≤ key k → b.val.val i k = if i = k then t ^ V4WTDU.pair (w i) e else 0) →
        ∀ α : Fin d0,
          (Multiplicative.toAdd (degRaw (RestrictedProduct.mulSingle K v b))) α =
            ∑ k : Fin r, c_v α k * e k

set_option maxHeartbeats 2400000 in
/-- Constructs DegRawData (Steps 1-4 + unipotent/triangular invariance + local linearity). -/
theorem exists_degRawData
    (p n r : ℕ) [hp : Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} → ValuationSubring (AlgebraicClosure F))
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hn : 0 < n)
    (hG : ∀ g, g ∈ G ↔ ∀ f ∈ S,
      MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) (V4WTDU.cd g.val g.inv) f = 0)
    (hmd : V4WTDU.md (AlgebraicClosure F) G w D)
    (ho : IsOpen (σ.ker : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
    (hstab : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hl : IsLocallyConstant d)
    (hsep : ∀ g x, x ∈ G → (∀ i j, IsSeparable F (x.val i j)) →
      ∀ i j, IsSeparable F (((d g).val.val * (Matrix.of fun a b =>
        g (x.val (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv) i j))
    (hact : ∀ g h, ∀ x ∈ G,
      (d (g * h)).val.val * (Matrix.of fun a b => (g * h) (x.val (σ (g * h)⁻¹ a) (σ (g * h)⁻¹ b))) *
        (d (g * h)).val.inv =
      (d g).val.val * (Matrix.of fun a b => g (((d h).val.val * (Matrix.of fun a' b' =>
        h (x.val (σ h⁻¹ a') (σ h⁻¹ b'))) * (d h).val.inv) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv)
    (hV : ∀ v, (V v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (j : ∀ v, (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (hj : ∀ v, ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (V v).valuation.Completion)
      (V4WTDU.cd (j v).val (j v).inv) f = 0)
    (hj_int : ∀ᶠ v in Filter.cofinite, ∀ a b,
      (j v).val a b ∈ (Valued.v (R := (V v).valuation.Completion)).valuationSubring ∧
      (j v).inv a b ∈ (Valued.v (R := (V v).valuation.Completion)).valuationSubring)
    (hH : ∀ v g, g ∈ H v ↔
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (V v).valuation.Completion)
        (V4WTDU.cd g.val g.inv) f = 0) ∧
      (j v).inv * g.val * (j v).val ∈ closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
        ∃ b, ((∀ i k, IsSeparable F (b i k)) ∧
          ∀ g₁ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
            (d g₁).val.val * (Matrix.of fun i k => g₁ (b (σ g₁⁻¹ i) (σ g₁⁻¹ k))) * (d g₁).val.inv = b) ∧
        ∀ i k, a i k = (↑(WithVal.toVal (V v).valuation (b i k)) : (V v).valuation.Completion)})
    (hK : ∀ v, ∀ g : H v, g ∈ K v ↔ ∀ a b,
      g.val.val a b ∈ (Valued.v (R := (V v).valuation.Completion)).valuationSubring ∧
      g.val.inv a b ∈ (Valued.v (R := (V v).valuation.Completion)).valuationSubring) :
    Nonempty (DegRawData p n r F S w D G d V σ hV j H K) := by
  classical
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  let rat := fun x : A => ∃ y,
    ((∀ i k, IsSeparable F (y i k)) ∧
      ∀ g₁ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        (d g₁).val.val * (Matrix.of fun i k => g₁ (y (σ g₁⁻¹ i) (σ g₁⁻¹ k))) * (d g₁).val.inv = y) ∧
    ∀ v, (x v).val.val = (j v).val * (Matrix.of fun a b =>
      (↑(WithVal.toVal (V v).valuation (y a b)) : (V v).valuation.Completion)) * (j v).inv
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let P := PlaceF F
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  -- Step 1: Compactness & openness of `K v` and rational point lifting from `V4TwistedMatrixAdelicDiscreteness`
  have hDisc := Conjectures.LanglandsBridges.V4TwistedMatrixAdelicDiscreteness p n F S G d V σ
    hG hV j hj hj_int
  obtain ⟨H_d, K_d, hH_d, hK_d, htop_d, hrat_lift_d, _⟩ := hDisc
  have hH_eq : H = H_d := funext fun v => Subgroup.ext fun g => (hH v g).trans (hH_d v g).symm
  subst hH_eq
  have hK_eq : K = K_d := funext fun v => Subgroup.ext fun g => (hK v g).trans (hK_d v g).symm
  subst hK_eq
  have hK_open : ∀ v : P, IsOpen (K v : Set (H v)) := fun v => (htop_d v).2.1
  have hK_comp : ∀ v : P, IsCompact (K v : Set (H v)) := fun v => (htop_d v).2.2
  -- Step 2: Splitting field `L₀`, global function field `(k₀, L₀, h₀)`, and torus weight actions `a_wt, R, R'`
  obtain ⟨L₀, hL₀_fd, hL₀_gal, hL₀_fix⟩ := exists_exact_splitting_field p n F σ ho
  obtain ⟨k₀, _, _, _, h₀, _, _, _⟩ := mk_global_function_field p F L₀
  obtain ⟨a_wt, R_wt, ha_wt, hpair_aR, hpair_wR, hR_Z⟩ := torusWeightAction w D G σ hmd hstab
  have hw_span : TcV.Span w := hmd.2.2.2.1
  obtain ⟨R', hR'⟩ := factor_R_through_L₀ hw_span hL₀_fix R_wt hpair_wR
  have ha_L0 : ∀ g : Γ, (∀ y : L₀, g y.val = y.val) → a_wt g = 1 := by
    intro g hg
    have hσ1 : σ g = 1 := (hL₀_fix g).mp ((IntermediateField.mem_fixingSubgroup_iff L₀ g).mpr fun x hx => hg ⟨x, hx⟩)
    apply LinearEquiv.ext
    intro x
    obtain ⟨e, he⟩ := hmd.2.2.2.1 x
    have hx : x = ∑ i : Fin n, e i • w i := by ext k; simp [Finset.sum_apply, he k]
    rw [hx, map_sum]
    simp only [map_zsmul, ha_wt, hσ1, Equiv.Perm.one_apply]
    rfl
  have hR'_Z : ∀ (γ : L₀ ≃ₐ[F] L₀) (e : Fin r → ℤ),
      (∀ d0 ∈ D, V4WTDU.pair d0.1 e = 0) → ∀ d0 ∈ D, V4WTDU.pair d0.1 (R' γ e) = 0 := by
    intro γ e he d0 hd0
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective B γ
    change V4WTDU.pair d0.1 (R' (g.restrictNormal L₀) e) = 0
    rw [hR' g]
    exact hR_Z g e he d0 hd0
  -- Step 3: `Z_X_fix` blocks `blkSet α` (`α : Fin d0`)
  let Z_X_fix : Set (Fin r → ℤ) :=
    {e | (∀ d0 ∈ D, V4WTDU.pair d0.1 e = 0) ∧ (∀ g : Γ, ∀ i : Fin n, V4WTDU.pair (w (σ g i)) e = V4WTDU.pair (w i) e)}
  let blkSetoid : Setoid (Fin n) :=
    { r := fun i k => ∀ e ∈ Z_X_fix, V4WTDU.pair (w i) e = V4WTDU.pair (w k) e
      iseqv := ⟨fun _ _ _ => rfl, fun h e he => (h e he).symm, fun h1 h2 e he => (h1 e he).trans (h2 e he)⟩ }
  let Qblk := Quotient blkSetoid
  let d0 : ℕ := Fintype.card Qblk
  let eBlk : Fin d0 ≃ Qblk := (Fintype.equivFin Qblk).symm
  let blkSet (α : Fin d0) : Finset (Fin n) :=
    Finset.univ.filter fun i => Quotient.mk blkSetoid i = eBlk α
  have hblk_nonempty : ∀ α : Fin d0, (blkSet α).Nonempty := by
    intro α
    obtain ⟨i, hi⟩ := Quotient.exists_rep (eBlk α)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hblk_mem : ∀ i : Fin n, ∃ α : Fin d0, i ∈ blkSet α := fun i =>
    ⟨eBlk.symm (Quotient.mk blkSetoid i), Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp⟩⟩
  have hblk_same : ∀ α : Fin d0, ∀ i ∈ blkSet α, ∀ k ∈ blkSet α, ∀ e ∈ Z_X_fix,
      V4WTDU.pair (w i) e = V4WTDU.pair (w k) e := by
    intro α i hi k hk e he
    have hq : Quotient.mk blkSetoid i = Quotient.mk blkSetoid k :=
      (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm
    exact Quotient.exact hq e he
  have hblk_perm : ∀ (α : Fin d0) (g : Γ) (i : Fin n), σ g i ∈ blkSet α ↔ i ∈ blkSet α := by
    intro α g i
    simp only [blkSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hq : Quotient.mk blkSetoid (σ g i) = Quotient.mk blkSetoid i :=
      Quotient.sound fun e he => he.2 g i
    rw [hq]
  -- Every matrix satisfying `eqs` over `E` (with `inc : B →+* E`) is block-diagonal across `blkSet α`
  have hblk_zero : ∀ {E : Type} [Field E] (inc : B →+* E) (g : (Matrix (Fin n) (Fin n) E)ˣ),
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (V4WTDU.cd g.val g.inv) f = 0) →
      ∀ α : Fin d0, ∀ i ∈ blkSet α, ∀ k, k ∉ blkSet α → g.val i k = 0 := by
    intro E _ inc g hg α i hi k hk
    have hne_q : Quotient.mk blkSetoid i ≠ Quotient.mk blkSetoid k := by
      intro heq
      apply hk
      dsimp only [blkSet]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ k, heq.symm.trans (Finset.mem_filter.mp hi).2⟩
    have hex : ∃ e ∈ Z_X_fix, V4WTDU.pair (w i) e ≠ V4WTDU.pair (w k) e := by
      by_contra hall
      push Not at hall
      exact hne_q (Quotient.sound hall)
    obtain ⟨e, he, hne⟩ := hex
    exact V4WTDU.entries_zero_of_eqs n r B E inc S G w D hG hmd e he.1 g hg i k hne
  have hblk_zero_inv : ∀ {E : Type} [Field E] (inc : B →+* E) (g : (Matrix (Fin n) (Fin n) E)ˣ),
      (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (V4WTDU.cd g.val g.inv) f = 0) →
      ∀ α : Fin d0, ∀ i ∈ blkSet α, ∀ k, k ∉ blkSet α → g.inv i k = 0 := by
    intro E _ inc g hg α i hi k hk
    -- `g⁻¹` also satisfies `eqs` via `ICv.groupE`!
    let : Algebra B E := inc.toAlgebra
    obtain ⟨P_E, hPE⟩ := ICv.groupE inc S G hG
    have hginv : ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (V4WTDU.cd g⁻¹.val g⁻¹.inv) f = 0 :=
      (hPE g⁻¹).mp (P_E.inv_mem ((hPE g).mpr hg))
    exact hblk_zero inc g⁻¹ hginv α i hi k hk
  -- Block determinant of `ds d y` lies in `F`
  have hds_bdet_F : ∀ (α : Fin d0) (y : Matrix (Fin n) (Fin n) B),
      ((∀ i k, IsSeparable F (y i k)) ∧
        ∀ g : Γ, (d g).val.val * (Matrix.of fun i k => g (y (σ g⁻¹ i) (σ g⁻¹ k))) * (d g).val.inv = y) →
      ∃ c : F, algebraMap F B c = blockDet (blkSet α) y := by
    intro α y hy
    have hsep_det : IsSeparable F (blockDet (blkSet α) y) := by
      rw [← mem_separableClosure_iff, blockDet, Matrix.det_apply']
      refine sum_mem fun π _ => mul_mem ?_ (prod_mem fun i _ => mem_separableClosure_iff.mpr (hy.1 _ _))
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;>
        simp [h1, one_mem]
    have hfix_det : ∀ g : Γ, g (blockDet (blkSet α) y) = blockDet (blkSet α) y := by
      intro g
      have hdg_eqs := (hG (d g).val).mp (d g).property
      have hdg_z := hblk_zero (RingHom.id B) (d g).val hdg_eqs α
      have hdg_zi := hblk_zero_inv (RingHom.id B) (d g).val hdg_eqs α
      -- Also `y` is block-diagonal? Careful: `y` may NOT be in `G`, so prove `blockDet_conj` directly
      -- Wait: `d g` IS block-diagonal on BOTH `blkSet α` and its complement, so `(d g * M * (d g)⁻¹)|_{S×S} = (d g|_{S×S}) * M|_{S×S} * ((d g)⁻¹|_{S×S})` for ANY matrix `M`!
      have hsub_conj : ∀ (M : Matrix (Fin n) (Fin n) B),
          blockDet (blkSet α) ((d g).val.val * M * (d g).val.inv) = blockDet (blkSet α) M := by
        intro M
        have h1 : ((d g).val.val * M * (d g).val.inv).submatrix
            (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n) =
            ((d g).val.val.submatrix (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n)) *
            (M.submatrix (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n)) *
            ((d g).val.inv.submatrix (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n)) := by
          ext ⟨i, hi⟩ ⟨k, hk⟩
          simp only [Matrix.submatrix_apply, Matrix.mul_apply]
          -- First restrict outer sum `l` to `l ∈ blkSet α` using `hdg_zi` on `(l, k)`?
          -- Careful: `hdg_zi` says `l ∈ S → k ∉ S → inv l k = 0`; we need `l ∉ S → k ∈ S → inv l k = 0`!
          -- That holds because `blkSet` partitions `Fin n`: `l ∉ blkSet α` means `l ∈ blkSet β` for `β ≠ α`, so `k ∉ blkSet β`!
          have hdg_zi_rev : ∀ l, l ∉ blkSet α → ∀ m ∈ blkSet α, (d g).val.inv l m = 0 := by
            intro l hl m hm
            obtain ⟨β, hβ⟩ := hblk_mem l
            have hne : m ∉ blkSet β := by
              intro hmb
              apply hl
              have hq1 := (Finset.mem_filter.mp hm).2
              have hq2 := (Finset.mem_filter.mp hmb).2
              have hq3 := (Finset.mem_filter.mp hβ).2
              dsimp only [blkSet]
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ l, hq3.trans (hq2.symm.trans hq1)⟩
            exact hblk_zero_inv (RingHom.id B) (d g).val hdg_eqs β l hβ m hne
          rw [← Finset.sum_subset (Finset.subset_univ (blkSet α))]
          · rw [← Finset.sum_attach (blkSet α)]
            refine Finset.sum_congr rfl fun ⟨l, hl⟩ _ => ?_
            congr 1
            rw [← Finset.sum_subset (Finset.subset_univ (blkSet α))]
            · exact (Finset.sum_attach (blkSet α) (fun s => (d g).val.val i s * M s l)).symm
            · intro s _ hs; rw [hdg_z i hi s hs, zero_mul]
          · intro l _ hl; rw [hdg_zi_rev l hl k hk, mul_zero]
        rw [blockDet, h1, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul]
        have hinv : ((d g).val.val.submatrix (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n)) *
            ((d g).val.inv.submatrix (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n)) = 1 := by
          ext ⟨i, hi⟩ ⟨k, hk⟩
          simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
          rw [Finset.sum_coe_sort (blkSet α) (fun s => (d g).val.val i s * (d g).val.inv s k)]
          rw [Finset.sum_subset (Finset.subset_univ (blkSet α)) (fun s _ hs => by rw [hdg_z i hi s hs, zero_mul])]
          have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M i k) (d g).val.val_inv
          simpa [Matrix.mul_apply, Matrix.one_apply] using h2
        rw [hinv, Matrix.det_one, one_mul]; rfl
      have hperm := blockDet_perm_conj (blkSet α) (σ g⁻¹) (hblk_perm α g⁻¹) (g.toRingHom.mapMatrix y)
      have hmap := blockDet_map g.toRingHom (blkSet α) y
      calc
        g (blockDet (blkSet α) y) = blockDet (blkSet α) (g.toRingHom.mapMatrix y) := hmap.symm
        _ = blockDet (blkSet α) (Matrix.of fun i k => g (y (σ g⁻¹ i) (σ g⁻¹ k))) := hperm.symm
        _ = blockDet (blkSet α) ((d g).val.val * (Matrix.of fun i k => g (y (σ g⁻¹ i) (σ g⁻¹ k))) * (d g).val.inv) :=
          (hsub_conj _).symm
        _ = blockDet (blkSet α) y := by rw [hy.2 g]
    exact TMA.rational hsep_det hfix_det
  -- Step 4: Construct `degRaw : A →* Multiplicative (Fin d0 → ℤ)` by summing over ALL places `w₀` of `L₀`!
  -- First pick for every `w₀ : GlobalFunctionFieldPlace k₀ L₀` a `(v, γ)` with `placeAbove ... = w₀`
  have hex_pl : ∀ w₀ : GlobalFunctionFieldPlace k₀ L₀,
      ∃ p_w : P × (L₀ ≃ₐ[F] L₀), placeAbove h₀ p_w.1 (V p_w.1) (hV p_w.1) p_w.2 = w₀ := by
    intro w₀
    obtain ⟨v, γ, hγ⟩ := exists_placeAbove_eq p F h₀ V hV w₀
    exact ⟨(v, γ), hγ⟩
  choose plData hplData using hex_pl
  let vOf (w₀ : GlobalFunctionFieldPlace k₀ L₀) : P := (plData w₀).1
  let γOf (w₀ : GlobalFunctionFieldPlace k₀ L₀) : L₀ ≃ₐ[F] L₀ := (plData w₀).2
  have hvOf_eq : ∀ (v : P) (γ : L₀ ≃ₐ[F] L₀), vOf (placeAbove h₀ v (V v) (hV v) γ) = v := by
    intro v γ
    have h1 := placeAbove_comap h₀ (vOf (placeAbove h₀ v (V v) (hV v) γ))
      (V (vOf (placeAbove h₀ v (V v) (hV v) γ))) (hV _) (γOf (placeAbove h₀ v (V v) (hV v) γ))
    rw [hplData] at h1
    have h2 := placeAbove_comap h₀ v (V v) (hV v) γ
    exact Subtype.ext (h1.symm.trans h2)
  -- For any `v : P`, `x : H v`, and `α : Fin d0`, `blockDet (blkSet α) x.val.val` is a unit in `closure (incV (V v) '' L₀)`
  have hbdet_unit : ∀ (v : P) (α : Fin d0) (x : H v), IsUnit (blockDet (blkSet α) x.val.val) := by
    intro v α x
    have hx_eqs := ((hH v x.val).mp x.property).1
    exact blockDet_isUnit (blkSet α) x.val
      (hblk_zero (LB4.inc (V v)) x.val hx_eqs α)
      (hblk_zero_inv (LB4.inc (V v)) x.val hx_eqs α)
  let bdetU (v : P) (α : Fin d0) (x : H v) : (Ev (V v))ˣ := (hbdet_unit v α x).unit
  have hbdet_in_L0 : ∀ (v : P) (α : Fin d0) (x : H v),
      (bdetU v α x).val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val) := by
    intro v α x
    have hx_eqs := ((hH v x.val).mp x.property).1
    have hx_loc := ((hH v x.val).mp x.property).2
    have hconj : blockDet (blkSet α) x.val.val = blockDet (blkSet α) ((j v).inv * x.val.val * (j v).val) := by
      have h1 := blockDet_conj (blkSet α) (j v)⁻¹ x.val.val
        (hblk_zero_inv (LB4.inc (V v)) (j v) (hj v) α)
        (hblk_zero (LB4.inc (V v)) (j v) (hj v) α)
        (hblk_zero (LB4.inc (V v)) x.val hx_eqs α)
      exact h1.symm
    change blockDet (blkSet α) x.val.val ∈ _
    rw [hconj]
    refine map_mem_closure (blockDet_continuous (blkSet α)) hx_loc ?_
    rintro m ⟨y, hy_ds, hm⟩
    obtain ⟨c, hc⟩ := hds_bdet_F α y hy_ds
    have hm_eq : m = (LB4.inc (V v)).mapMatrix y := by ext a b; exact hm a b
    rw [hm_eq, blockDet_map, ← hc]
    exact ⟨algebraMap F L₀ c, rfl⟩
  let ordBlk (v : P) (α : Fin d0) (x : H v) : ℤ :=
    ordAtL0 h₀ v (V v) (hV v) (bdetU v α x) (hbdet_in_L0 v α x)
  have hordBlk_mul : ∀ (v : P) (α : Fin d0) (x y : H v),
      ordBlk v α (x * y) = ordBlk v α x + ordBlk v α y := by
    intro v α x y
    have hprod : bdetU v α (x * y) = bdetU v α x * bdetU v α y := by
      apply Units.ext
      change blockDet (blkSet α) (x.val.val * y.val.val) =
        blockDet (blkSet α) x.val.val * blockDet (blkSet α) y.val.val
      exact blockDet_mul (blkSet α) (hblk_zero (LB4.inc (V v)) x.val ((hH v x.val).mp x.property).1 α)
    simp only [ordBlk]
    rw [show ordAtL0 h₀ v (V v) (hV v) (bdetU v α (x * y)) (hbdet_in_L0 v α (x * y)) =
        ordAtL0 h₀ v (V v) (hV v) (bdetU v α x * bdetU v α y) (hprod ▸ hbdet_in_L0 v α (x * y)) by
      congr 1]
    exact ordAtL0_mul h₀ v (V v) (hV v) (hbdet_in_L0 v α x) (hbdet_in_L0 v α y) _
  have hordBlk_K : ∀ (v : P) (α : Fin d0) (x : H v), x ∈ K v → ordBlk v α x = 0 := by
    intro v α x hxK
    dsimp only [ordBlk]
    rw [ordAtL0_eq_zero_iff]
    have h1 := (hK v x).mp hxK
    have hdet1 : blockDet (blkSet α) x.val.val ∈ Ov (V v) :=
      blockDet_mem_subring (Ov (V v)).toSubring (blkSet α) x.val.val fun a b => (h1 a b).1
    have hdet2 : blockDet (blkSet α) x.val.inv ∈ Ov (V v) :=
      blockDet_mem_subring (Ov (V v)).toSubring (blkSet α) x.val.inv fun a b => (h1 a b).2
    have hinv : blockDet (blkSet α) x.val.inv = (blockDet (blkSet α) x.val.val)⁻¹ :=
      blockDet_inv_eq (blkSet α) x.val (hblk_zero (LB4.inc (V v)) x.val ((hH v x.val).mp x.property).1 α)
    have hle1 : Valued.v (R := Ev (V v)) (blockDet (blkSet α) x.val.val) ≤ 1 := hdet1
    have hle2 : Valued.v (R := Ev (V v)) (blockDet (blkSet α) x.val.val)⁻¹ ≤ 1 := hinv ▸ hdet2
    have hne : blockDet (blkSet α) x.val.val ≠ 0 := (bdetU v α x).ne_zero
    rw [map_inv₀, inv_le_one₀ (by simp [pos_iff_ne_zero, hne])] at hle2
    exact le_antisymm hle1 hle2
  have hsupp_fin : ∀ (x : A) (α : Fin d0),
      (Function.support fun w₀ : GlobalFunctionFieldPlace k₀ L₀ =>
        (w₀.degree : ℤ) * ordBlk (vOf w₀) α (x (vOf w₀))).Finite := by
    intro x α
    have hfinP : {v : P | x v ∉ K v}.Finite := Filter.eventually_cofinite.mp x.2
    let badL : Set (GlobalFunctionFieldPlace k₀ L₀) :=
      ⋃ v ∈ {v : P | x v ∉ K v}, Set.range (fun γ : L₀ ≃ₐ[F] L₀ => placeAbove h₀ v (V v) (hV v) γ)
    have hbadL_fin : badL.Finite := hfinP.biUnion fun v _ => Set.finite_range _
    refine hbadL_fin.subset fun w₀ hw₀ => ?_
    have hnotK : x (vOf w₀) ∉ K (vOf w₀) := by
      intro hKmem
      apply hw₀
      dsimp only
      rw [hordBlk_K (vOf w₀) α (x (vOf w₀)) hKmem, mul_zero]
    exact Set.mem_biUnion hnotK ⟨γOf w₀, hplData w₀⟩
  let degRaw : A →* Multiplicative (Fin d0 → ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd fun α =>
        ∑ᶠ w₀ : GlobalFunctionFieldPlace k₀ L₀, (w₀.degree : ℤ) * ordBlk (vOf w₀) α (x (vOf w₀))
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext α
        simp only [toAdd_ofAdd, toAdd_one, Pi.zero_apply]
        have h0 : ∀ w₀, ordBlk (vOf w₀) α ((1 : A) (vOf w₀)) = 0 := fun w₀ =>
          hordBlk_K (vOf w₀) α 1 (K (vOf w₀)).one_mem
        simp [h0]
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        ext α
        simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply]
        have hmul : ∀ w₀, (w₀.degree : ℤ) * ordBlk (vOf w₀) α ((x * y) (vOf w₀)) =
            (w₀.degree : ℤ) * ordBlk (vOf w₀) α (x (vOf w₀)) +
            (w₀.degree : ℤ) * ordBlk (vOf w₀) α (y (vOf w₀)) := fun w₀ => by
          rw [RestrictedProduct.mul_apply, hordBlk_mul, mul_add]
        simp_rw [hmul]
        exact finsum_add_distrib (hsupp_fin x α) (hsupp_fin y α) }
  have hdegRaw_K : ∀ x : A, (∀ v : P, x v ∈ K v) → degRaw x = 1 := by
    intro x hx
    apply Multiplicative.toAdd.injective
    ext α
    simp only [degRaw, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one, Pi.zero_apply]
    have h0 : ∀ w₀, ordBlk (vOf w₀) α (x (vOf w₀)) = 0 := fun w₀ => hordBlk_K _ α _ (hx _)
    simp [h0]
  have hdegRaw_loc : IsLocallyConstant degRaw := by
    -- `K_all = {x | ∀ v, x v ∈ K v}` is open in `A` and contained in `degRaw.ker`!
    have : Fact (∀ v : P, IsOpen (K v : Set (H v))) := ⟨hK_open⟩
    have : IsTopologicalGroup A :=
      (inferInstance : IsTopologicalGroup (Πʳ v : P, [↥(H v), K v]))
    let K_all : Set A := {x : A | ∀ v : P, x v ∈ K v}
    have hK_all_open : IsOpen K_all := RestrictedProduct.isOpen_forall_mem hK_open
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hnb : (fun y : A => x * y) '' K_all ∈ 𝓝 x := by
      have hopen : IsOpen ((fun y : A => x * y) '' K_all) :=
        (Homeomorph.mulLeft x).isOpenMap _ hK_all_open
      exact hopen.mem_nhds ⟨1, fun v => (K v).one_mem, mul_one x⟩
    filter_upwards [hnb] with y ⟨k, hk, hky⟩
    rw [← hky, map_mul, hdegRaw_K k hk, mul_one]
  have hdegRaw_rat : ∀ b : A, rat b → degRaw b = 1 := by
    rintro b ⟨y, hy_ds, hy_eq⟩
    apply Multiplicative.toAdd.injective
    ext α
    simp only [degRaw, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one, Pi.zero_apply]
    obtain ⟨c, hc⟩ := hds_bdet_F α y hy_ds
    -- Show `c ≠ 0` using any place `w₀` of `L₀`
    obtain ⟨w_any⟩ := nonempty_place h₀
    have hc_ne : c ≠ 0 := by
      intro h0
      have hdet0 : blockDet (blkSet α) y = 0 := by rw [← hc, h0, map_zero]
      have hbv := hy_eq (vOf w_any)
      have hconj := blockDet_conj (blkSet α) (j (vOf w_any)) ((LB4.inc (V (vOf w_any))).mapMatrix y)
        (hblk_zero (LB4.inc (V (vOf w_any))) (j (vOf w_any)) (hj (vOf w_any)) α)
        (hblk_zero_inv (LB4.inc (V (vOf w_any))) (j (vOf w_any)) (hj (vOf w_any)) α)
      -- Even simpler: `bdetU` is nonzero, while `blockDet ((j v) * inc y * (j v)⁻¹) = inc (blockDet y) = 0`!
      have hsub : blockDet (blkSet α) (b (vOf w_any)).val.val =
          LB4.inc (V (vOf w_any)) (blockDet (blkSet α) y) := by
        rw [hbv]
        change blockDet (blkSet α)
          ((j (vOf w_any)).val * (Matrix.of fun a b => incV (V (vOf w_any)) (y a b)) * (j (vOf w_any)).inv) = _
        have h1 : ((j (vOf w_any)).val * (Matrix.of fun a b => incV (V (vOf w_any)) (y a b)) *
            (j (vOf w_any)).inv).submatrix
            (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n) =
            ((j (vOf w_any)).val.submatrix (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n)) *
            (((LB4.inc (V (vOf w_any))).mapMatrix y).submatrix
              (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n)) *
            ((j (vOf w_any)).inv.submatrix (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n)) := by
          ext ⟨i, hi⟩ ⟨k, hk⟩
          simp only [Matrix.submatrix_apply, Matrix.mul_apply]
          have hj_z := hblk_zero (LB4.inc (V (vOf w_any))) (j (vOf w_any)) (hj (vOf w_any)) α
          have hj_zi_rev : ∀ l, l ∉ blkSet α → ∀ m ∈ blkSet α, (j (vOf w_any)).inv l m = 0 := by
            intro l hl m hm
            obtain ⟨β, hβ⟩ := hblk_mem l
            have hne : m ∉ blkSet β := by
              intro hmb; apply hl
              dsimp only [blkSet]
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ l, (Finset.mem_filter.mp hβ).2.trans
                ((Finset.mem_filter.mp hmb).2.symm.trans (Finset.mem_filter.mp hm).2)⟩
            exact hblk_zero_inv (LB4.inc (V (vOf w_any))) (j (vOf w_any)) (hj (vOf w_any)) β l hβ m hne
          rw [← Finset.sum_subset (Finset.subset_univ (blkSet α))]
          · rw [← Finset.sum_attach (blkSet α)]
            refine Finset.sum_congr rfl fun ⟨l, hl⟩ _ => ?_
            congr 1
            rw [← Finset.sum_subset (Finset.subset_univ (blkSet α))]
            · exact (Finset.sum_attach (blkSet α) (fun s => (j (vOf w_any)).val i s * incV (V (vOf w_any)) (y s l))).symm
            · intro s _ hs; rw [hj_z i hi s hs, zero_mul]
          · intro l _ hl; rw [hj_zi_rev l hl k hk, mul_zero]
        rw [blockDet, h1, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul]
        have hinv : ((j (vOf w_any)).val.submatrix (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n)) *
            ((j (vOf w_any)).inv.submatrix (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n)) = 1 := by
          ext ⟨i, hi⟩ ⟨k, hk⟩
          simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
          have hj_z := hblk_zero (LB4.inc (V (vOf w_any))) (j (vOf w_any)) (hj (vOf w_any)) α
          rw [Finset.sum_coe_sort (blkSet α) (fun s => (j (vOf w_any)).val i s * (j (vOf w_any)).inv s k)]
          rw [Finset.sum_subset (Finset.subset_univ (blkSet α)) (fun s _ hs => by rw [hj_z i hi s hs, zero_mul])]
          have h2 := congrArg (fun M => M i k) (j (vOf w_any)).val_inv
          simpa [Matrix.mul_apply, Matrix.one_apply] using h2
        rw [hinv, Matrix.det_one, one_mul]
        exact blockDet_map (LB4.inc (V (vOf w_any))) (blkSet α) y
      rw [hdet0, map_zero] at hsub
      exact (bdetU (vOf w_any) α (b (vOf w_any))).ne_zero hsub
    let cL : L₀ˣ := Units.map (algebraMap F L₀).toMonoidHom (Units.mk0 c hc_ne)
    -- At every place `w₀`, `ordBlk (vOf w₀) α (b (vOf w₀)) = ordAt h₀ w₀ (idele cL w₀)`!
    have hord_cL : ∀ w₀ : GlobalFunctionFieldPlace k₀ L₀,
        ordBlk (vOf w₀) α (b (vOf w₀)) =
        ordAt h₀ w₀ (ideleGroupEquiv k₀ L₀ (diagonalUnitsEmbedding h₀ cL) w₀) := by
      intro w₀
      let v := vOf w₀
      have hbdet_eq : (bdetU v α (b v)).val = incV (V v) cL.val.val := by
        change blockDet (blkSet α) (b v).val.val = _
        rw [hy_eq v]
        change blockDet (blkSet α)
          ((j v).val * (Matrix.of fun a b => incV (V v) (y a b)) * (j v).inv) = _
        have h1 : ((j v).val * (Matrix.of fun a b => incV (V v) (y a b)) *
            (j v).inv).submatrix
            (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n) =
            ((j v).val.submatrix (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n)) *
            (((LB4.inc (V v)).mapMatrix y).submatrix
              (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n)) *
            ((j v).inv.submatrix (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n)) := by
          ext ⟨i, hi⟩ ⟨k, hk⟩
          simp only [Matrix.submatrix_apply, Matrix.mul_apply]
          have hj_z := hblk_zero (LB4.inc (V v)) (j v) (hj v) α
          have hj_zi_rev : ∀ l, l ∉ blkSet α → ∀ m ∈ blkSet α, (j v).inv l m = 0 := by
            intro l hl m hm
            obtain ⟨β, hβ⟩ := hblk_mem l
            have hne : m ∉ blkSet β := by
              intro hmb; apply hl
              dsimp only [blkSet]
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ l, (Finset.mem_filter.mp hβ).2.trans
                ((Finset.mem_filter.mp hmb).2.symm.trans (Finset.mem_filter.mp hm).2)⟩
            exact hblk_zero_inv (LB4.inc (V v)) (j v) (hj v) β l hβ m hne
          rw [← Finset.sum_subset (Finset.subset_univ (blkSet α))]
          · rw [← Finset.sum_attach (blkSet α)]
            refine Finset.sum_congr rfl fun ⟨l, hl⟩ _ => ?_
            congr 1
            rw [← Finset.sum_subset (Finset.subset_univ (blkSet α))]
            · exact (Finset.sum_attach (blkSet α) (fun s => (j v).val i s * incV (V v) (y s l))).symm
            · intro s _ hs; rw [hj_z i hi s hs, zero_mul]
          · intro l _ hl; rw [hj_zi_rev l hl k hk, mul_zero]
        rw [blockDet, h1, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul]
        have hinv : ((j v).val.submatrix (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n)) *
            ((j v).inv.submatrix (Subtype.val : blkSet α → Fin n) (Subtype.val : blkSet α → Fin n)) = 1 := by
          ext ⟨i, hi⟩ ⟨k, hk⟩
          simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
          have hj_z := hblk_zero (LB4.inc (V v)) (j v) (hj v) α
          rw [Finset.sum_coe_sort (blkSet α) (fun s => (j v).val i s * (j v).inv s k)]
          rw [Finset.sum_subset (Finset.subset_univ (blkSet α)) (fun s _ hs => by rw [hj_z i hi s hs, zero_mul])]
          have h2 := congrArg (fun M => M i k) (j v).val_inv
          simpa [Matrix.mul_apply, Matrix.one_apply] using h2
        rw [hinv, Matrix.det_one, one_mul]
        exact (blockDet_map (LB4.inc (V v)) (blkSet α) y).trans (congrArg (LB4.inc (V v)) hc.symm)
      have hord1 : ordBlk v α (b v) =
          ordAt h₀ (placeAbove h₀ v (V v) (hV v) 1) (Units.map (algebraMap L₀ _).toMonoidHom cL) :=
        (ordAtL0_spec h₀ v (V v) (hV v) (bdetU v α (b v)) (hbdet_in_L0 v α (b v)) cL
          (congrArg (Valued.v (R := Ev (V v))) hbdet_eq.symm)).symm
      -- Since `cL ∈ Fˣ`, `ordAt h₀ w₀ cL = ordAt h₀ (placeAbove ... 1) cL` because `γOf w₀` fixes `cL`!
      rw [hord1]
      have hw0_eq : w₀ = placeAbove h₀ v (V v) (hV v) (γOf w₀) := (hplData w₀).symm
      have hγ_fix : Units.map (γOf w₀).toRingHom.toMonoidHom cL = cL :=
        Units.ext ((γOf w₀).commutes c)
      -- RingEquiv `γOf w₀` induces a valuation-preserving equivalence between `placeAbove ... 1` and `w₀`
      have hsame_ord :
          ordAt h₀ (placeAbove h₀ v (V v) (hV v) 1) (Units.map (algebraMap L₀ _).toMonoidHom cL) =
          ordAt h₀ w₀ (Units.map (algebraMap L₀ w₀.localField).toMonoidHom cL) := by
        -- Both places `w₁ = placeAbove ... 1` and `w₀ = placeAbove ... γ` are Galois-conjugate via `γ = γOf w₀`
        let w₁ := placeAbove h₀ v (V v) (hV v) 1
        let γ := γOf w₀
        have hcomap_γ : ∀ x : L₀, x ∈ w₀.valSubring ↔ γ x ∈ w₁.valSubring := fun x => by
          rw [hw0_eq]; rfl
        have hord := ordAt_eq_of_comap h₀ γ.toRingEquiv w₀ w₁ hcomap_γ cL
        have hmap_cL : Units.map γ.toRingEquiv.toMonoidHom cL = cL := hγ_fix
        rw [hmap_cL] at hord
        exact hord.symm
      exact hsame_ord
    simp_rw [hord_cL]
    have hdeg0 : degree h₀ (diagonalUnitsEmbedding h₀ cL) = 0 := degree_principal h₀ cL
    rw [degree_eq_sum] at hdeg0
    rw [finsum_eq_sum_of_support_subset _ (s := (divisor h₀ (diagonalUnitsEmbedding h₀ cL)).support)]
    · simpa [divisor_apply] using hdeg0
    · intro w₀ hw₀
      rw [Finset.mem_coe, Finsupp.mem_support_iff, divisor_apply]
      intro h0
      exact hw₀ (by simp [h0])
  have hdegRaw_unip : ∀ y : A,
      (∀ v : PlaceF F, ∃ (gv : (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
        (key : Fin n → ℤ),
        (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (V v).valuation.Completion)
          (V4WTDU.cd gv.val gv.inv) f = 0) ∧
        ∀ i k, key i ≤ key k → (gv.inv * (y v).val.val * gv.val) i k = if i = k then 1 else 0) →
      degRaw y = 1 := by
    intro y hy
    apply Multiplicative.toAdd.injective
    ext α
    simp only [degRaw, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one, Pi.zero_apply]
    have hord0 : ∀ w₀ : GlobalFunctionFieldPlace k₀ L₀, ordBlk (vOf w₀) α (y (vOf w₀)) = 0 := by
      intro w₀
      let v := vOf w₀
      obtain ⟨gv, key, hgv_eqs, hgv_tri⟩ := hy v
      dsimp only [ordBlk]
      rw [ordAtL0_eq_zero_iff]
      have hconj := blockDet_conj (blkSet α) gv⁻¹ (y v).val.val
        (hblk_zero_inv (LB4.inc (V v)) gv hgv_eqs α)
        (hblk_zero (LB4.inc (V v)) gv hgv_eqs α)
        (hblk_zero (LB4.inc (V v)) (y v).val ((hH v (y v).val).mp (y v).property).1 α)
      have hdet1 : (bdetU v α (y v)).val = 1 := by
        change blockDet (blkSet α) (y v).val.val = 1
        rw [← hconj]
        change blockDet (blkSet α) (gv.inv * (y v).val.val * gv.val) = 1
        rw [blockDet_of_preorder_triangular (blkSet α) key (fun _ => 1) _ hgv_tri]
        simp
      rw [hdet1, map_one]
    simp [hord0]
  have hdegRaw_linear : ∀ v : PlaceF F, ∃ c_v : Fin d0 → Fin r → ℤ,
      let base := closure (Set.range fun x : F =>
        (↑(WithVal.toVal (V v).valuation (algebraMap F (AlgebraicClosure F) x)) :
          (V v).valuation.Completion))
      let Ov := (Valued.v (R := (V v).valuation.Completion)).valuationSubring
      ∀ t : (V v).valuation.Completion,
        (t ∈ base ∧ t ≠ 0 ∧ ∀ x ∈ base,
          (x ∈ Ov ∧ (x = 0 ∨ x⁻¹ ∉ Ov)) ↔ ∃ y ∈ base, y ∈ Ov ∧ x = t * y) →
        ∀ (key : Fin n → ℤ) (b : H v) (e : Fin r → ℤ),
          (∀ i k, key i ≤ key k → b.val.val i k = if i = k then t ^ V4WTDU.pair (w i) e else 0) →
          ∀ α : Fin d0,
            (Multiplicative.toAdd (degRaw (RestrictedProduct.mulSingle K v b))) α =
              ∑ k : Fin r, c_v α k * e k := by
    intro v
    let base := closure (Set.range fun x : F => incV (V v) (algebraMap F B x))
    let unifP : Ev (V v) → Prop := fun t =>
      t ∈ base ∧ t ≠ 0 ∧ ∀ x ∈ base,
        (x ∈ Ov (V v) ∧ (x = 0 ∨ x⁻¹ ∉ Ov (V v))) ↔ ∃ y ∈ base, y ∈ Ov (V v) ∧ x = t * y
    have hbase_L0 : ∀ t ∈ base, t ∈ closure (Set.range fun y : L₀ => incV (V v) y.val) :=
      fun t ht => closure_mono (by rintro _ ⟨x, rfl⟩; exact ⟨algebraMap F L₀ x, rfl⟩) ht
    by_cases hex : ∃ t₀ : Ev (V v), unifP t₀
    · obtain ⟨t₀, ht₀⟩ := hex
      let t₀U : (Ev (V v))ˣ := Units.mk0 t₀ ht₀.2.1
      have ht₀_L0 : t₀U.val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val) :=
        hbase_L0 t₀ ht₀.1
      let e₀ : ℤ := ordAtL0 h₀ v (V v) (hV v) t₀U ht₀_L0
      let wDegSum : ℤ :=
        ∑ᶠ w₀ : GlobalFunctionFieldPlace k₀ L₀, if vOf w₀ = v then (w₀.degree : ℤ) else 0
      refine ⟨fun α k => wDegSum * (∑ i ∈ blkSet α, w i k) * e₀, fun t ht key b e hb α => ?_⟩
      -- Any two uniformizers of `base` have equal valuation!
      have hval_eq : Valued.v (R := Ev (V v)) t = Valued.v (R := Ev (V v)) t₀ := by
        have h1_base : (1 : Ev (V v)) ∈ base :=
          subset_closure ⟨1, by change incV (V v) (algebraMap F B 1) = 1; simp [incV]⟩
        have h1_O : (1 : Ev (V v)) ∈ Ov (V v) := (Ov (V v)).one_mem
        have ht_in : t ∈ Ov (V v) ∧ (t = 0 ∨ t⁻¹ ∉ Ov (V v)) :=
          (ht.2.2 t ht.1).mpr ⟨1, h1_base, h1_O, (mul_one t).symm⟩
        have ht₀_in : t₀ ∈ Ov (V v) ∧ (t₀ = 0 ∨ t₀⁻¹ ∉ Ov (V v)) :=
          (ht₀.2.2 t₀ ht₀.1).mpr ⟨1, h1_base, h1_O, (mul_one t₀).symm⟩
        obtain ⟨y₁, _, hy₁O, hy₁⟩ := (ht₀.2.2 t ht.1).mp ht_in
        obtain ⟨y₂, _, hy₂O, hy₂⟩ := (ht.2.2 t₀ ht₀.1).mp ht₀_in
        have hle1 : Valued.v (R := Ev (V v)) t ≤ Valued.v (R := Ev (V v)) t₀ := by
          rw [hy₁, map_mul]
          exact mul_le_of_le_one_right (zero_le : 0 ≤ Valued.v (R := Ev (V v)) t₀) hy₁O
        have hle2 : Valued.v (R := Ev (V v)) t₀ ≤ Valued.v (R := Ev (V v)) t := by
          rw [hy₂, map_mul]
          exact mul_le_of_le_one_right (zero_le : 0 ≤ Valued.v (R := Ev (V v)) t) hy₂O
        exact le_antisymm hle1 hle2
      let tU : (Ev (V v))ˣ := Units.mk0 t ht.2.1
      have ht_L0 : tU.val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val) := hbase_L0 t ht.1
      have het_eq : ordAtL0 h₀ v (V v) (hV v) tU ht_L0 = e₀ :=
        ordAtL0_eq_of_val_eq h₀ v (V v) (hV v) ht_L0 ht₀_L0 hval_eq
      -- Compute `bdetU v α b = tU ^ (∑ i ∈ blkSet α, pair (w i) e)`
      let expS : ℤ := ∑ i ∈ blkSet α, V4WTDU.pair (w i) e
      have hbdet_eq : bdetU v α b = tU ^ expS := by
        apply Units.ext
        change blockDet (blkSet α) b.val.val = (tU ^ expS).val
        rw [blockDet_of_preorder_triangular (blkSet α) key (fun i => t ^ V4WTDU.pair (w i) e) b.val.val hb,
          Units.val_zpow_eq_zpow_val]
        change ∏ i ∈ blkSet α, t ^ V4WTDU.pair (w i) e = t ^ (∑ i ∈ blkSet α, V4WTDU.pair (w i) e)
        exact prod_zpow_sum_zero (blkSet α) t ht.2.1 _
      have hord_b : ordBlk v α b = expS * e₀ := by
        dsimp only [ordBlk]
        have hcl_pow : ∀ n : ℤ, (tU ^ n).val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val) := fun n => by
          let K_cl : Subfield (Ev (V v)) := ((LB4.inc (V v)).comp L₀.val.toRingHom).fieldRange.topologicalClosure
          change (tU ^ n).val ∈ K_cl
          rw [Units.val_zpow_eq_zpow_val]
          exact K_cl.zpow_mem ht_L0 n
        have hzpow : ∀ n : ℤ, ∀ hcn, ordAtL0 h₀ v (V v) (hV v) (tU ^ n) hcn = n * e₀ := by
          intro n
          induction n using Int.induction_on with
          | zero => intro hcn; rw [zero_mul]; exact (ordAtL0_eq_zero_iff h₀ v (V v) (hV v) hcn).mpr (by simp)
          | succ d ih =>
            intro hcn
            have hadd : tU ^ ((d : ℤ) + 1) = tU ^ (d : ℤ) * tU := by rw [zpow_add, zpow_one]
            have heq : ordAtL0 h₀ v (V v) (hV v) (tU ^ ((d : ℤ) + 1)) hcn =
                ordAtL0 h₀ v (V v) (hV v) (tU ^ (d : ℤ) * tU) (hadd ▸ hcn) := by congr 1
            rw [heq, ordAtL0_mul h₀ v (V v) (hV v) (hcl_pow d) ht_L0, ih (hcl_pow d), het_eq]
            ring
          | pred d ih =>
            intro hcn
            have hsub : tU ^ (-(d : ℤ) - 1) * tU = tU ^ (-(d : ℤ)) := by
              rw [← zpow_add_one]; congr 1; omega
            have hmul := ordAtL0_mul h₀ v (V v) (hV v) hcn ht_L0 (hsub.symm ▸ hcl_pow (-d))
            have heq : ordAtL0 h₀ v (V v) (hV v) (tU ^ (-(d : ℤ) - 1) * tU) (hsub.symm ▸ hcl_pow (-d)) =
                ordAtL0 h₀ v (V v) (hV v) (tU ^ (-(d : ℤ))) (hcl_pow (-d)) := by congr 1
            rw [heq, ih (hcl_pow (-d)), het_eq] at hmul
            linarith
        have heq : ordAtL0 h₀ v (V v) (hV v) (bdetU v α b) (hbdet_in_L0 v α b) =
            ordAtL0 h₀ v (V v) (hV v) (tU ^ expS) (hbdet_eq ▸ hbdet_in_L0 v α b) := by congr 1
        rw [heq, hzpow expS]
      -- Now evaluate `degRaw (mulSingle K v b)`
      change (∑ᶠ w₀ : GlobalFunctionFieldPlace k₀ L₀,
        (w₀.degree : ℤ) * ordBlk (vOf w₀) α (RestrictedProduct.mulSingle K v b (vOf w₀))) = _
      have hterm : ∀ w₀ : GlobalFunctionFieldPlace k₀ L₀,
          (w₀.degree : ℤ) * ordBlk (vOf w₀) α (RestrictedProduct.mulSingle K v b (vOf w₀)) =
          (if vOf w₀ = v then (w₀.degree : ℤ) else 0) * (expS * e₀) := by
        intro w₀
        by_cases hv0 : vOf w₀ = v
        · subst hv0
          simp only [↓reduceIte, RestrictedProduct.mulSingle_eq_same, hord_b]
        · simp only [hv0, ↓reduceIte, zero_mul]
          have h1 : RestrictedProduct.mulSingle K v b (vOf w₀) = 1 := by
            simp [RestrictedProduct.mulSingle_eq_of_ne, hv0]
          rw [h1, hordBlk_K _ α 1 (K _).one_mem, mul_zero]
      simp_rw [hterm]
      have hfin_v : (Set.range (fun γ : L₀ ≃ₐ[F] L₀ => placeAbove h₀ v (V v) (hV v) γ)).Finite :=
        Set.finite_range _
      have hsub_v : ∀ w₀ : GlobalFunctionFieldPlace k₀ L₀, vOf w₀ = v → w₀ ∈ hfin_v.toFinset := by
        intro w₀ hw₀
        rw [Set.Finite.mem_toFinset]
        exact ⟨γOf w₀, by rw [← hw₀]; exact hplData w₀⟩
      have hfs1 : (∑ᶠ w₀ : GlobalFunctionFieldPlace k₀ L₀,
          (if vOf w₀ = v then (w₀.degree : ℤ) else 0) * (expS * e₀)) =
          ∑ w₀ ∈ hfin_v.toFinset, (if vOf w₀ = v then (w₀.degree : ℤ) else 0) * (expS * e₀) :=
        finsum_eq_sum_of_support_subset _ fun w₀ hw₀ => by
          by_cases hv0 : vOf w₀ = v
          · exact hsub_v w₀ hv0
          · exfalso; apply hw₀; simp [hv0]
      have hfs2 : wDegSum = ∑ w₀ ∈ hfin_v.toFinset, (if vOf w₀ = v then (w₀.degree : ℤ) else 0) :=
        finsum_eq_sum_of_support_subset _ fun w₀ hw₀ => by
          by_cases hv0 : vOf w₀ = v
          · exact hsub_v w₀ hv0
          · exfalso; apply hw₀; simp [hv0]
      rw [hfs1, ← Finset.sum_mul, ← hfs2]
      dsimp only [expS, V4WTDU.pair]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun i _ => by ring
    · refine ⟨0, fun t ht => (hex ⟨t, ht⟩).elim⟩
  exact ⟨{
    hK_open := hK_open
    hK_comp := hK_comp
    hrat_lift := hrat_lift_d
    L₀ := L₀
    hL₀_fd := hL₀_fd
    hL₀_gal := hL₀_gal
    hL₀_fix := hL₀_fix
    k₀ := k₀
    instField_k0 := inferInstance
    instAlg_k0 := inferInstance
    instAlgRat_k0 := inferInstance
    h₀ := h₀
    a_wt := a_wt
    R_wt := R_wt
    R' := R'
    ha_wt := ha_wt
    hpair_aR := hpair_aR
    hpair_wR := hpair_wR
    hR_Z := hR_Z
    hR' := hR'
    ha_L0 := ha_L0
    hR'_Z := hR'_Z
    d0 := d0
    blkSet := blkSet
    hblk_nonempty := hblk_nonempty
    hblk_mem := hblk_mem
    hblk_same := fun α i hi k hk e he => hblk_same α i hi k hk e he
    hblk_perm := hblk_perm
    hblk_zero := hblk_zero
    hblk_zero_inv := hblk_zero_inv
    vOf := vOf
    γOf := γOf
    hplData := hplData
    hvOf_eq := hvOf_eq
    bdetU := bdetU
    hbdet_val := fun v α x => rfl
    hbdet_in_L0 := hbdet_in_L0
    ordBlk := ordBlk
    hordBlk_eq := fun v α x => rfl
    hordBlk_mul := hordBlk_mul
    hordBlk_K := hordBlk_K
    degRaw := degRaw
    hdegRaw_apply := fun x α => rfl
    hdegRaw_loc := hdegRaw_loc
    hdegRaw_rat := hdegRaw_rat
    hdegRaw_K := hdegRaw_K
    hdegRaw_unip := hdegRaw_unip
    hdegRaw_linear := hdegRaw_linear
  }⟩

end Assembly

end
end V4ICCDL
