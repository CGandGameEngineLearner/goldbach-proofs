-- Adapted from community proof Conjectures.LanglandsBridges.V4RemoveFiniteCentralCharacter.CompactCover.
-- Source revision 5e523a54c5ddaa4a4edeeb699cae2b2a4b769e27, original SHA256 d0b78ace3bdfa2678e7ab6e38e3335c58246981183bf5c4b2681d9f4f90878ee.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4RemoveFiniteCentralCharacter.DegreeMap

namespace V4ICCDL
noncomputable section

open Filter Topology MvPolynomial
open scoped BigOperators Classical RestrictedProduct
open LB4Liuxiv
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open LB4Liuxiv.FunctionFieldIdeleDegree
open LB4Liuxiv.PrincipalAdeleDiscreteness
open LB4Liuxiv.FunctionFieldRiemannRochBounds
open LB4Liuxiv.FunctionFieldPrincipalDegree
open V4WTDU.GlobalNormCenter

/-!
Center L₀-divisor extraction (Steps 5-6) and compact degree-zero center cover T0
(Step 7) for V4InnerCenterCompactDegreeLattice, modularly built on DegRawData.
-/

section CenterCover

/-- Divisor of a zpow of a principal idele is the scalar multiple of the divisor. -/
lemma divisor_diagonal_zpow
    {k₀ L₀ : Type*} [Field k₀] [Field L₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : IsGlobalFunctionField k₀ L₀) (u : L₀ˣ) (m : ℤ) (w₀ : GlobalFunctionFieldPlace k₀ L₀) :
    divisor h₀ (diagonalUnitsEmbedding h₀ (u ^ m)) w₀ =
    m * divisor h₀ (diagonalUnitsEmbedding h₀ u) w₀ := by
  simp only [divisor_apply]
  have heq : ideleGroupEquiv k₀ L₀ (diagonalUnitsEmbedding h₀ (u ^ m)) w₀ =
      (ideleGroupEquiv k₀ L₀ (diagonalUnitsEmbedding h₀ u) w₀) ^ m := by
    let ev : L₀ˣ →* w₀.localFieldˣ :=
      { toFun := fun z => ideleGroupEquiv k₀ L₀ (diagonalUnitsEmbedding h₀ z) w₀
        map_one' := by rw [map_one, map_one]; rfl
        map_mul' := fun z₁ z₂ => by rw [map_mul, map_mul]; rfl }
    exact map_zpow ev u m
  rw [heq, ordAt_zpow]

/-- Divisor of a finite product of powers of principal ideles. -/
lemma divisor_diagonal_prod_zpow
    {k₀ L₀ : Type*} [Field k₀] [Field L₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : IsGlobalFunctionField k₀ L₀) {ι : Type*} (s : Finset ι)
    (u : ι → L₀ˣ) (e : ι → ℤ) (w₀ : GlobalFunctionFieldPlace k₀ L₀) :
    divisor h₀ (diagonalUnitsEmbedding h₀ (∏ k ∈ s, (u k) ^ (e k))) w₀ =
    ∑ k ∈ s, e k * divisor h₀ (diagonalUnitsEmbedding h₀ (u k)) w₀ := by
  induction s using Finset.induction_on with
  | empty => simp [divisor_one]
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, map_mul, divisor_mul, Finsupp.add_apply, ih, Finset.sum_insert hk,
      divisor_diagonal_zpow h₀ (u k) (e k) w₀]

/-- Any element lying in a separable intermediate field `L₀` is separable over `F`. -/
lemma isSeparable_of_mem_intermediateField {F B : Type*} [Field F] [Field B] [Algebra F B]
    (L₀ : IntermediateField F B) [Algebra.IsSeparable F L₀] {x : B} (hx : x ∈ L₀) :
    IsSeparable F x := by
  have h1 := Algebra.IsSeparable.isSeparable F (⟨x, hx⟩ : L₀)
  have hmin : minpoly F x = minpoly F (⟨x, hx⟩ : L₀) :=
    minpoly.algebraMap_eq L₀.val.injective ⟨x, hx⟩
  rw [IsSeparable, hmin]
  exact h1

/-- Packaged center L₀-divisor data (Steps 5-6) built on top of DegRawData. -/
structure CenterDivData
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
    (K : ∀ v, Subgroup ↥(H v))
    (deg : DegRawData p n r F S w D G d V σ hV j H K) where
  tCent : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite) →
    (v : PlaceF F) → Fin r → (Ev (V v))ˣ
  htCent_eq : ∀ a v, (a.val v).val.val = V4WTDU.T w (tCent a v)
  htCent_uniq : ∀ a v t, (a.val v).val.val = V4WTDU.T w t → t = tCent a v
  htCent_L0 : ∀ a v k, (tCent a v k).val ∈ closure (Set.range fun y : deg.L₀ => incV (V v) y.val)
  eCent : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite) →
    PlaceF F → Fin r → ℤ
  heCent_eq : ∀ a v k, eCent a v k =
    @ordAtL0 F _ deg.L₀ deg.k₀ deg.instField_k0 deg.instAlg_k0 deg.instAlgRat_k0 deg.h₀
      v (V v) (hV v) (tCent a v k) (htCent_L0 a v k)
  heCent_mul : ∀ a b v, eCent (a * b) v = eCent a v + eCent b v
  heCent_Z : ∀ a v, ∀ d0 ∈ D, V4WTDU.pair d0.1 (eCent a v) = 0
  heCent_K_iff : ∀ a v, a.val v ∈ K v ↔ eCent a v = 0
  Z_X_sub : Submodule ℤ (Fin r → ℤ)
  hZX_mem : ∀ e, e ∈ Z_X_sub ↔ ∀ d0 ∈ D, V4WTDU.pair d0.1 e = 0
  s : ℕ
  bZ : Module.Basis (Fin s) ℤ Z_X_sub
  divL0_raw : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite) →
    @GlobalFunctionFieldPlace deg.k₀ deg.L₀ deg.instField_k0 _ deg.instAlg_k0 → Fin r → ℤ
  hdivL0_well : ∀ a v (γ : deg.L₀ ≃ₐ[F] deg.L₀),
    divL0_raw a (@placeAbove F _ deg.L₀ deg.k₀ deg.instField_k0 deg.instAlg_k0 deg.instAlgRat_k0 deg.h₀
      v (V v) (hV v) γ) = deg.R' γ⁻¹ (eCent a v)
  hdivL0_Z : ∀ a w₀, divL0_raw a w₀ ∈ Z_X_sub
  hdivL0_mul : ∀ a b w₀, divL0_raw (a * b) w₀ = divL0_raw a w₀ + divL0_raw b w₀
  hdivL0_inv : ∀ a w₀, divL0_raw a⁻¹ w₀ = -divL0_raw a w₀
  coordDiv : Subgroup.center (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite) →
    Fin s → (@GlobalFunctionFieldPlace deg.k₀ deg.L₀ deg.instField_k0 _ deg.instAlg_k0 →₀ ℤ)
  hcoord_apply : ∀ a k w₀, coordDiv a k w₀ = bZ.repr ⟨divL0_raw a w₀, hdivL0_Z a w₀⟩ k
  hcoord_mul : ∀ a b k, coordDiv (a * b) k = coordDiv a k + coordDiv b k
  hcoord_one : ∀ k, coordDiv 1 k = 0
  hcoord_inv : ∀ a k, coordDiv a⁻¹ k = -coordDiv a k
  actPl : (deg.L₀ ≃ₐ[F] deg.L₀) →
    @GlobalFunctionFieldPlace deg.k₀ deg.L₀ deg.instField_k0 _ deg.instAlg_k0 →
    @GlobalFunctionFieldPlace deg.k₀ deg.L₀ deg.instField_k0 _ deg.instAlg_k0
  hactPl_ord : ∀ (τ : deg.L₀ ≃ₐ[F] deg.L₀) w₀ (z : deg.L₀ˣ),
    @ordAt deg.k₀ deg.L₀ deg.instField_k0 _ deg.instAlg_k0 deg.instAlgRat_k0 deg.h₀ (actPl τ w₀)
      (Units.map (algebraMap deg.L₀ (@GlobalFunctionFieldPlace.localField deg.k₀ deg.L₀ deg.instField_k0 _ deg.instAlg_k0 (actPl τ w₀))).toMonoidHom z) =
    @ordAt deg.k₀ deg.L₀ deg.instField_k0 _ deg.instAlg_k0 deg.instAlgRat_k0 deg.h₀ w₀
      (Units.map (algebraMap deg.L₀ (@GlobalFunctionFieldPlace.localField deg.k₀ deg.L₀ deg.instField_k0 _ deg.instAlg_k0 w₀)).toMonoidHom
        (Units.map τ.toRingHom.toMonoidHom z))
  hactPl_div : ∀ a (τ : deg.L₀ ≃ₐ[F] deg.L₀) w₀, divL0_raw a (actPl τ w₀) = deg.R' τ⁻¹ (divL0_raw a w₀)
  hdeg0_coord : ∀ a, deg.degRaw a.val = 1 → ∀ k : Fin s,
    @weighted deg.k₀ deg.L₀ deg.instField_k0 _ deg.instAlg_k0 (coordDiv a k) = 0

set_option maxHeartbeats 2400000 in
/-- Constructs CenterDivData (Steps 5-6) from an packaged DegRawData. -/
theorem exists_centerDivData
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
    (_hj_int : ∀ᶠ v in Filter.cofinite, ∀ a b,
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
      g.val.inv a b ∈ (Valued.v (R := (V v).valuation.Completion)).valuationSubring)
    (deg : DegRawData p n r F S w D G d V σ hV j H K) :
    Nonempty (CenterDivData p n r F S w D G d V σ hV j H K deg) := by
  classical
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let P := PlaceF F
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  rcases deg with ⟨hK_open, hK_comp, hrat_lift_d, L₀, hL₀_fd, hL₀_gal, hL₀_fix,
    k₀, instField_k0, instAlg_k0, instAlgRat_k0, h₀,
    a_wt, R_wt, R', ha_wt, hpair_aR, hpair_wR, hR_Z, hR', ha_L0, hR'_Z,
    d0, blkSet, hblk_nonempty, hblk_mem, hblk_same, hblk_perm, hblk_zero, hblk_zero_inv,
    vOf, γOf, hplData, hvOf_eq, bdetU, hbdet_val, hbdet_in_L0,
    ordBlk, hordBlk_eq, hordBlk_mul, hordBlk_K,
    degRaw, hdegRaw_apply, hdegRaw_loc, hdegRaw_rat, hdegRaw_K, hdegRaw_unip, hdegRaw_linear⟩
  let := hL₀_fd
  let := hL₀_gal
  let := instField_k0
  let := instAlg_k0
  let := instAlgRat_k0
  -- Step 5: For every `a ∈ Subgroup.center A`, extract its `L₀`-divisor `divL₀ a : Place(L₀) →₀ (Fin r → ℤ)`
  -- valued in `Z_X`, and prove compactness of `T0` covering `{a ∈ center A | degRaw a = 1}` mod `rat`!
  have hcent_data : ∀ (a : Subgroup.center A) (v : P),
      (∃! t : Fin r → (Ev (V v))ˣ, (a.val v).val.val = V4WTDU.T w t) ∧
      (∀ t : Fin r → (Ev (V v))ˣ, (a.val v).val.val = V4WTDU.T w t →
        (∀ d0 ∈ D, (V4WTDU.ev t d0.1) ^ 2 = 1) ∧
        (∀ k : Fin r, (t k).val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val)) ∧
        (∀ γ : (V v).decompositionSubgroup F, ∀ m : Fin r → ℤ,
          Valued.v (R := Ev (V v)) (V4WTDU.ev t (a_wt γ.val m)).val =
          Valued.v (R := Ev (V v)) (V4WTDU.ev t m).val)) := by
    intro a v
    have hav_eqs := ((hH v (a.val v).val).mp (a.val v).property).1
    have hav_loc := ((hH v (a.val v).val).mp (a.val v).property).2
    let a' : (Matrix (Fin n) (Fin n) (Ev (V v)))ˣ := (j v)⁻¹ * (a.val v).val * (j v)
    let : Algebra B (Ev (V v)) := (LB4.inc (V v)).toAlgebra
    obtain ⟨P_E, hPE⟩ := ICv.groupE (LB4.inc (V v)) S G hG
    have ha'_eqs : ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (Ev (V v))) (V4WTDU.cd a'.val a'.inv) f = 0 :=
      (hPE a').mp (P_E.mul_mem (P_E.mul_mem (P_E.inv_mem ((hPE (j v)).mpr (hj v)))
        ((hPE (a.val v).val).mpr hav_eqs)) ((hPE (j v)).mpr (hj v)))
    have ha'_comm_loc : ∀ x : (Matrix (Fin n) (Fin n) (Ev (V v)))ˣ,
        (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (Ev (V v))) (V4WTDU.cd x.val x.inv) f = 0) →
        x.val ∈ closure {m : Matrix (Fin n) (Fin n) (Ev (V v)) |
          ∃ b, ((∀ i k, IsSeparable F (b i k)) ∧
            ∀ g₁ : Γ, (d g₁).val.val * (Matrix.of fun i k => g₁ (b (σ g₁⁻¹ i) (σ g₁⁻¹ k))) * (d g₁).val.inv = b) ∧
          ∀ i k, m i k = incV (V v) (b i k)} →
        x.val * a'.val = a'.val * x.val := by
      intro x hx_eqs hx_loc
      let h_el : (Matrix (Fin n) (Fin n) (Ev (V v)))ˣ := (j v) * x * (j v)⁻¹
      have hh_mem : h_el ∈ H v := by
        rw [hH v]
        refine ⟨(hPE h_el).mp (P_E.mul_mem (P_E.mul_mem ((hPE (j v)).mpr (hj v))
          ((hPE x).mpr hx_eqs)) (P_E.inv_mem ((hPE (j v)).mpr (hj v)))), ?_⟩
        have h1 : (j v).inv * h_el.val * (j v).val = x.val := by
          change (j v).inv * ((j v).val * x.val * (j v).inv) * (j v).val = x.val
          rw [← mul_assoc, ← mul_assoc, (j v).inv_val, one_mul, mul_assoc, (j v).inv_val, mul_one]
        rwa [h1]
      have hcommA := Subgroup.mem_center_iff.mp a.property (RestrictedProduct.mulSingle K v ⟨h_el, hh_mem⟩)
      have hcommv := congrArg (fun u : A => (u v).val) hcommA
      change (RestrictedProduct.mulSingle K v ⟨h_el, hh_mem⟩ v).val * (a.val v).val =
          (a.val v).val * (RestrictedProduct.mulSingle K v ⟨h_el, hh_mem⟩ v).val at hcommv
      rw [RestrictedProduct.mulSingle_eq_same] at hcommv
      have hmul : (j v) * (x * a') * (j v)⁻¹ = (j v) * (a' * x) * (j v)⁻¹ := by
        have hL : (j v) * (x * a') * (j v)⁻¹ = h_el * (a.val v).val := by
          simp only [h_el, a']; group
        have hR : (j v) * (a' * x) * (j v)⁻¹ = (a.val v).val * h_el := by
          simp only [h_el, a']; group
        rw [hL, hR]
        exact hcommv
      have hxa : x * a' = a' * x := mul_left_cancel (mul_right_cancel hmul)
      exact congrArg Units.val hxa
    have ha'_comm_G := innerForm_comm_all_G p n F S G d V σ hn hG hmd.1 ho hstab hl hsep hact hV
      v a'.val ha'_comm_loc
    obtain ⟨hdiag_a', hroots_a', hcomm_j⟩ := center_diag_and_roots (LB4.inc (V v)) S w D G hG hmd
      a' ha'_eqs ha'_comm_G
    have ha'_eq_av : a' = (a.val v).val := by
      apply Units.ext
      have hc := hcomm_j (j v) (hj v)
      have hc2 : (j v).val * a'.val = a'.val * (j v).val := hc
      have h1 : (j v).val * a'.val * (j v).inv = (a.val v).val.val := by
        change (j v).val * ((j v).inv * (a.val v).val.val * (j v).val) * (j v).inv = _
        rw [← mul_assoc, ← mul_assoc, (j v).val_inv, one_mul, mul_assoc, (j v).val_inv, mul_one]
      rw [← h1, hc2, mul_assoc, (j v).val_inv, mul_one]
    have ha'_untw := center_mem_untwisted_loc p n F S G d V σ hn hG hmd.1 ho hstab hl hsep hact hV
      v a' ha'_eqs hav_loc ha'_comm_G
    rw [ha'_eq_av] at hdiag_a' hroots_a' ha'_untw
    refine ⟨hdiag_a', fun t ht => ?_⟩
    have hpts : TorD.points (V v) L₀ a_wt (fun m => V4WTDU.ev t m) := by
      have : Finite (IsLocalRing.ResidueField v.val) := LB4.residue_finite F (ZMod p) v
      apply TorD.diagonal_to_points p (hV v) ho ha_wt ha_L0 hmd.2.2.2.1 (fun m => V4WTDU.ev t m)
        (fun m₁ m₂ => by simp [V4WTDU.ev, zpow_add, Finset.prod_mul_distrib])
      change V4WTDU.T w t ∈ TorD.loc (V v) σ
      rw [← ht]
      -- Match `TorD.loc (V v) σ` with `ha'_untw`
      dsimp only [TorD.loc]
      convert ha'_untw using 2
      ext m
      apply exists_congr; intro b
      apply and_congr_left; intro _
      apply and_congr_right; intro _
      constructor
      · intro hb g
        ext i k
        have h1 := hb g (σ g⁻¹ i) (σ g⁻¹ k)
        simpa [Matrix.of_apply] using h1.symm
      · intro hb g i k
        have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M (σ g i) (σ g k)) (hb g)
        simpa [Matrix.of_apply] using h1.symm
    refine ⟨hroots_a' t ht, fun k => ?_, fun γ m => TorD.val_fixed hpts γ m⟩
    have hmem_pair := hpts.2 1 (Pi.single k 1)
    dsimp only at hmem_pair
    have hev_k : V4WTDU.ev t (Pi.single k 1) = t k := by
      simp [V4WTDU.ev, Pi.single_apply]
    rw [hev_k] at hmem_pair
    have hproj : ((t k).val, (V4WTDU.ev t ((a_wt (1 : (V v).decompositionSubgroup F).val) (Pi.single k 1))).val).1 ∈
        closure (Set.range fun y : L₀ => incV (V v) y.val) :=
      map_mem_closure continuous_fst hmem_pair (by rintro _ ⟨y, rfl⟩; exact ⟨y, rfl⟩)
    exact hproj
  -- Extract `t_v`, `e_v ∈ Z_X`, and `L₀`-divisor for each `a ∈ Subgroup.center A`
  let tCent (a : Subgroup.center A) (v : P) : Fin r → (Ev (V v))ˣ :=
    (hcent_data a v).1.choose
  have htCent_eq (a : Subgroup.center A) (v : P) : (a.val v).val.val = V4WTDU.T w (tCent a v) :=
    (hcent_data a v).1.choose_spec.1
  have htCent_uniq (a : Subgroup.center A) (v : P) (t : Fin r → (Ev (V v))ˣ)
      (ht : (a.val v).val.val = V4WTDU.T w t) : t = tCent a v :=
    (hcent_data a v).1.choose_spec.2 t ht
  have htCent_mul (a b : Subgroup.center A) (v : P) :
      tCent (a * b) v = tCent a v * tCent b v := by
    apply (htCent_uniq (a * b) v (tCent a v * tCent b v) ?_).symm
    change ((a.val v).val * (b.val v).val).val = _
    rw [Units.val_mul, htCent_eq a v, htCent_eq b v]
    ext i k
    simp only [V4WTDU.T, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h
    · simp [V4WTDU.ev, mul_zpow, Finset.prod_mul_distrib]
    · rfl
  have htCent_L0 (a : Subgroup.center A) (v : P) (k : Fin r) :
      (tCent a v k).val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val) :=
    ((hcent_data a v).2 (tCent a v) (htCent_eq a v)).2.1 k
  -- Valuation vector `eCent a v : Fin r → ℤ`
  let eCent (a : Subgroup.center A) (v : P) : Fin r → ℤ :=
    fun k => ordAtL0 h₀ v (V v) (hV v) (tCent a v k) (htCent_L0 a v k)
  have heCent_mul (a b : Subgroup.center A) (v : P) :
      eCent (a * b) v = eCent a v + eCent b v := by
    ext k
    simp only [eCent, Pi.add_apply]
    have h1 : tCent (a * b) v k = tCent a v k * tCent b v k := congrFun (htCent_mul a b v) k
    have h2 : ordAtL0 h₀ v (V v) (hV v) (tCent (a * b) v k) (htCent_L0 (a * b) v k) =
        ordAtL0 h₀ v (V v) (hV v) (tCent a v k * tCent b v k) (h1 ▸ htCent_L0 (a * b) v k) := by
      congr 1
    rw [h2]
    exact ordAtL0_mul h₀ v (V v) (hV v) (htCent_L0 a v k) (htCent_L0 b v k) _
  have heCent_ev (a : Subgroup.center A) (v : P) (m : Fin r → ℤ)
      (hm : (V4WTDU.ev (tCent a v) m).val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val)) :
      ordAtL0 h₀ v (V v) (hV v) (V4WTDU.ev (tCent a v) m) hm = V4WTDU.pair m (eCent a v) := by
    have hcl : ∀ (s : Finset (Fin r)),
        (∏ k ∈ s, (tCent a v k) ^ m k).val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val) ∧
        ∀ hc, ordAtL0 h₀ v (V v) (hV v) (∏ k ∈ s, (tCent a v k) ^ m k) hc = ∑ k ∈ s, m k * eCent a v k := by
      intro s
      let K_cl : Subfield (Ev (V v)) := ((LB4.inc (V v)).comp L₀.val.toRingHom).fieldRange.topologicalClosure
      have hmemK : ∀ u : (Ev (V v))ˣ, u.val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val) ↔ u.val ∈ K_cl := fun u => Iff.rfl
      have hpow_cl : ∀ k : Fin r, ((tCent a v k) ^ m k).val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val) := fun k => by
        rw [hmemK, Units.val_zpow_eq_zpow_val]
        exact K_cl.zpow_mem ((hmemK _).mp (htCent_L0 a v k)) (m k)
      have hpow_ord : ∀ (k : Fin r) (hc), ordAtL0 h₀ v (V v) (hV v) ((tCent a v k) ^ m k) hc = m k * eCent a v k := by
        intro k hc
        let φ : (Ev (V v))ˣ → ℤ := fun u =>
          if hu : u.val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val) then
            ordAtL0 h₀ v (V v) (hV v) u hu else 0
        have h1_mem : (1 : (Ev (V v))ˣ).val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val) :=
          subset_closure ⟨1, by change incV (V v) 1 = 1; exact map_one (LB4.inc (V v))⟩
        have hzpow : ∀ n : ℤ, ∀ hcn, ordAtL0 h₀ v (V v) (hV v) ((tCent a v k) ^ n) hcn = n * eCent a v k := by
          intro n
          induction n using Int.induction_on with
          | zero => intro hcn; rw [zero_mul]; exact (ordAtL0_eq_zero_iff h₀ v (V v) (hV v) hcn).mpr (by simp)
          | succ d ih =>
            intro hcn
            have hd_cl : ((tCent a v k) ^ (d : ℤ)).val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val) := by
              rw [hmemK, Units.val_zpow_eq_zpow_val]; exact K_cl.zpow_mem ((hmemK _).mp (htCent_L0 a v k)) d
            have hadd : (tCent a v k) ^ ((d : ℤ) + 1) = (tCent a v k) ^ (d : ℤ) * tCent a v k := by
              rw [zpow_add, zpow_one]
            have heq : ordAtL0 h₀ v (V v) (hV v) ((tCent a v k) ^ ((d : ℤ) + 1)) hcn =
                ordAtL0 h₀ v (V v) (hV v) ((tCent a v k) ^ (d : ℤ) * tCent a v k) (hadd ▸ hcn) := by congr 1
            rw [heq, ordAtL0_mul h₀ v (V v) (hV v) hd_cl (htCent_L0 a v k), ih hd_cl]
            ring
          | pred d ih =>
            intro hcn
            have hd_cl : ((tCent a v k) ^ (-(d : ℤ))).val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val) := by
              rw [hmemK, Units.val_zpow_eq_zpow_val]; exact K_cl.zpow_mem ((hmemK _).mp (htCent_L0 a v k)) (-d)
            have hsub : (tCent a v k) ^ (-(d : ℤ) - 1) * tCent a v k = (tCent a v k) ^ (-(d : ℤ)) := by
              rw [← zpow_add_one]; congr 1; omega
            have hmul := ordAtL0_mul h₀ v (V v) (hV v) hcn (htCent_L0 a v k) (hsub.symm ▸ hd_cl)
            have heq : ordAtL0 h₀ v (V v) (hV v) ((tCent a v k) ^ (-(d : ℤ) - 1) * tCent a v k) (hsub.symm ▸ hd_cl) =
                ordAtL0 h₀ v (V v) (hV v) ((tCent a v k) ^ (-(d : ℤ))) hd_cl := by congr 1
            rw [heq, ih hd_cl] at hmul
            linarith
        exact hzpow (m k) hc
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨subset_closure ⟨1, by change incV (V v) 1 = 1; exact map_one (LB4.inc (V v))⟩, fun hc => ?_⟩
        exact (ordAtL0_eq_zero_iff h₀ v (V v) (hV v) hc).mpr (by simp)
      | @insert k s hk ih =>
        obtain ⟨hs_cl, hs_ord⟩ := ih
        have hmem_ins : (∏ j ∈ insert k s, (tCent a v j) ^ m j).val ∈
            closure (Set.range fun y : L₀ => incV (V v) y.val) := by
          rw [Finset.prod_insert hk, hmemK, Units.val_mul]
          exact K_cl.mul_mem ((hmemK _).mp (hpow_cl k)) ((hmemK _).mp hs_cl)
        refine ⟨hmem_ins, fun hc => ?_⟩
        have hpi : ∏ j ∈ insert k s, (tCent a v j) ^ m j = (tCent a v k) ^ m k * ∏ j ∈ s, (tCent a v j) ^ m j :=
          Finset.prod_insert hk
        have heq : ordAtL0 h₀ v (V v) (hV v) (∏ j ∈ insert k s, (tCent a v j) ^ m j) hc =
            ordAtL0 h₀ v (V v) (hV v) ((tCent a v k) ^ m k * ∏ j ∈ s, (tCent a v j) ^ m j) (hpi ▸ hc) := by congr 1
        rw [heq, ordAtL0_mul h₀ v (V v) (hV v) (hpow_cl k) hs_cl, hpow_ord k (hpow_cl k), hs_ord hs_cl,
          Finset.sum_insert hk]
    exact (hcl Finset.univ).2 hm
  -- `eCent a v ∈ Z_X` (from `(ev t d.1)^2 = 1`)
  have heCent_Z : ∀ (a : Subgroup.center A) (v : P), ∀ d0 ∈ D, V4WTDU.pair d0.1 (eCent a v) = 0 := by
    intro a v d0 hd0
    have hsq := ((hcent_data a v).2 (tCent a v) (htCent_eq a v)).1 d0 hd0
    have hval1 : Valued.v (R := Ev (V v)) (V4WTDU.ev (tCent a v) d0.1).val = 1 := by
      have h1 : (Valued.v (R := Ev (V v)) (V4WTDU.ev (tCent a v) d0.1).val) ^ 2 = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hsq, Units.val_one, map_one]
      have hge : Valued.v (R := Ev (V v)) (V4WTDU.ev (tCent a v) d0.1).val ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact (one_lt_pow₀ hgt (by norm_num)).ne' h1
      have hle : 1 ≤ Valued.v (R := Ev (V v)) (V4WTDU.ev (tCent a v) d0.1).val := by
        by_contra hlt; push Not at hlt
        have hp : 0 < Valued.v (R := Ev (V v)) (V4WTDU.ev (tCent a v) d0.1).val := by
          simp [pos_iff_ne_zero, (V4WTDU.ev (tCent a v) d0.1).ne_zero]
        have hlt2 : (Valued.v (R := Ev (V v)) (V4WTDU.ev (tCent a v) d0.1).val) ^ 2 < 1 := by
          rw [pow_two]; exact (mul_lt_mul_of_pos_left hlt hp).trans (by simpa using hlt)
        exact hlt2.ne h1
      exact le_antisymm hge hle
    let K_cl : Subfield (Ev (V v)) := ((LB4.inc (V v)).comp L₀.val.toRingHom).fieldRange.topologicalClosure
    have hm : (V4WTDU.ev (tCent a v) d0.1).val ∈ closure (Set.range fun y : L₀ => incV (V v) y.val) := by
      change (V4WTDU.ev (tCent a v) d0.1).val ∈ K_cl
      simp only [V4WTDU.ev, Units.coe_prod, Units.val_zpow_eq_zpow_val]
      exact K_cl.prod_mem fun k _ => K_cl.zpow_mem (htCent_L0 a v k) (d0.1 k)
    rw [← heCent_ev a v d0.1 hm, (ordAtL0_eq_zero_iff h₀ v (V v) (hV v) hm).mpr hval1]
  -- `eCent a v` is fixed by the decomposition group `dGal L₀ (V v)`!
  have heCent_dGal : ∀ (a : Subgroup.center A) (v : P) (γ : L₀ ≃ₐ[F] L₀),
      γ ∈ TorD.dGal L₀ (V v) → R' γ (eCent a v) = eCent a v := by
    rintro a v γ ⟨g, hgD, hγ⟩
    rw [← hγ]
    change R' (g.restrictNormal L₀) (eCent a v) = eCent a v
    rw [hR' g]
    ext k
    have hval := ((hcent_data a v).2 (tCent a v) (htCent_eq a v)).2.2 ⟨g, hgD⟩ (a_wt g⁻¹ (Pi.single k 1))
    have h1 : a_wt g (a_wt g⁻¹ (Pi.single k 1)) = Pi.single k 1 := by
      change (a_wt g * a_wt g⁻¹) (Pi.single k 1) = Pi.single k 1
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [h1] at hval
    let K_cl : Subfield (Ev (V v)) := ((LB4.inc (V v)).comp L₀.val.toRingHom).fieldRange.topologicalClosure
    have hcl_m : ∀ m : Fin r → ℤ, (V4WTDU.ev (tCent a v) m).val ∈
        closure (Set.range fun y : L₀ => incV (V v) y.val) := fun m => by
      change (V4WTDU.ev (tCent a v) m).val ∈ K_cl
      simp only [V4WTDU.ev, Units.coe_prod, Units.val_zpow_eq_zpow_val]
      exact K_cl.prod_mem fun l _ => K_cl.zpow_mem (htCent_L0 a v l) (m l)
    have hord := ordAtL0_eq_of_val_eq h₀ v (V v) (hV v) (hcl_m (Pi.single k 1))
      (hcl_m (a_wt g⁻¹ (Pi.single k 1))) hval
    rw [heCent_ev a v _ _, heCent_ev a v _ _] at hord
    have hprL : V4WTDU.pair (Pi.single k 1) (eCent a v) = eCent a v k := by
      simp [V4WTDU.pair, Pi.single_apply]
    have hprR : V4WTDU.pair (a_wt g⁻¹ (Pi.single k 1)) (eCent a v) = R_wt g (eCent a v) k := by
      have h2 := hpair_aR g (a_wt g⁻¹ (Pi.single k 1)) (eCent a v)
      rw [h1] at h2
      rw [← h2]
      simp [V4WTDU.pair, Pi.single_apply]
    rw [hprL, hprR] at hord
    exact hord.symm
  -- `a.val v ∈ K v ↔ eCent a v = 0`
  have heCent_K_iff : ∀ (a : Subgroup.center A) (v : P), a.val v ∈ K v ↔ eCent a v = 0 := by
    intro a v
    constructor
    · intro hKv
      ext k
      dsimp only [eCent, Pi.zero_apply]
      rw [ordAtL0_eq_zero_iff]
      have h1 := (hK v (a.val v)).mp hKv
      obtain ⟨e, he⟩ := hmd.2.2.2.1 (Pi.single k 1)
      have htk : tCent a v k = ∏ i : Fin n, (V4WTDU.ev (tCent a v) (w i)) ^ e i := by
        simp only [V4WTDU.ev, ← Finset.prod_zpow]
        rw [Finset.prod_comm]
        have hinner : ∀ l : Fin r, ∏ i : Fin n, (tCent a v l ^ w i l) ^ e i =
            tCent a v l ^ ((Pi.single k (1 : ℤ) : Fin r → ℤ) l) := by
          intro l; rw [he l]; simp only [← zpow_mul, mul_comm (w _ l) (e _)]
          exact prod_zpow_sum_group Finset.univ (tCent a v l) _
        simp_rw [hinner]
        rw [Finset.prod_eq_single k]
        · simp
        · intro l _ hlk; simp [hlk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      have hdiag_val1 : ∀ i : Fin n, Valued.v (R := Ev (V v)) (V4WTDU.ev (tCent a v) (w i)).val = 1 := by
        intro i
        have hmem1 : (V4WTDU.ev (tCent a v) (w i)).val ∈ Ov (V v) := by
          have := (h1 i i).1
          rw [htCent_eq a v, V4WTDU.T, Matrix.diagonal_apply_eq] at this
          exact this
        have hinv_eq : (a.val v).val.inv i i = ((V4WTDU.ev (tCent a v) (w i)).val)⁻¹ := by
          have hmul := congrArg (fun M => M i i) (a.val v).val.val_inv
          rw [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
          have hsum : ∑ l : Fin n, (a.val v).val.val i l * (a.val v).val.inv l i =
              (V4WTDU.ev (tCent a v) (w i)).val * (a.val v).val.inv i i := by
            rw [Finset.sum_eq_single i]
            · rw [htCent_eq a v, V4WTDU.T, Matrix.diagonal_apply_eq]
            · intro l _ hli
              rw [htCent_eq a v, V4WTDU.T, Matrix.diagonal_apply_ne _ hli.symm, zero_mul]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          rw [hsum] at hmul
          exact eq_inv_of_mul_eq_one_right hmul
        have hmem2 : ((V4WTDU.ev (tCent a v) (w i)).val)⁻¹ ∈ Ov (V v) := hinv_eq ▸ (h1 i i).2
        have hle1 : Valued.v (R := Ev (V v)) (V4WTDU.ev (tCent a v) (w i)).val ≤ 1 := hmem1
        have hle2 : Valued.v (R := Ev (V v)) ((V4WTDU.ev (tCent a v) (w i)).val)⁻¹ ≤ 1 := hmem2
        rw [map_inv₀, inv_le_one₀ (by simp [pos_iff_ne_zero, (V4WTDU.ev (tCent a v) (w i)).ne_zero])] at hle2
        exact le_antisymm hle1 hle2
      rw [htk, Units.coe_prod, map_prod]
      exact Finset.prod_eq_one fun i _ => by rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hdiag_val1 i, one_zpow]
    · intro he0
      rw [hK v]
      have htk_val1 : ∀ k : Fin r, Valued.v (R := Ev (V v)) (tCent a v k).val = 1 := fun k =>
        (ordAtL0_eq_zero_iff h₀ v (V v) (hV v) (htCent_L0 a v k)).mp (congrFun he0 k)
      have hinv_T : (a.val v).val.inv = V4WTDU.T w (fun k => (tCent a v k)⁻¹) :=
        (left_inv_eq_right_inv (by rw [htCent_eq a v]; exact T_inv_mul_T w (tCent a v))
          (a.val v).val.val_inv).symm
      intro i k
      rw [htCent_eq a v, hinv_T, V4WTDU.T, V4WTDU.T, Matrix.diagonal_apply, Matrix.diagonal_apply]
      split_ifs with h
      · constructor
        · change Valued.v (R := Ev (V v)) (V4WTDU.ev (tCent a v) (w i)).val ≤ 1
          simp only [V4WTDU.ev, Units.coe_prod, map_prod, Units.val_zpow_eq_zpow_val, map_zpow₀,
            htk_val1, one_zpow, Finset.prod_const_one, le_refl]
        · change Valued.v (R := Ev (V v)) (V4WTDU.ev (fun l => (tCent a v l)⁻¹) (w i)).val ≤ 1
          simp only [V4WTDU.ev, Units.coe_prod, map_prod, Units.val_zpow_eq_zpow_val, map_zpow₀,
            Units.val_inv_eq_inv_val, map_inv₀, htk_val1, inv_one, one_zpow, Finset.prod_const_one, le_refl]
      · exact ⟨zero_mem _, zero_mem _⟩
  -- Define `divL0 a : GlobalFunctionFieldPlace k₀ L₀ →₀ (Fin r → ℤ)` by `divL0 a w₀ = R' (γOf w₀)⁻¹ (eCent a (vOf w₀))`
  let Z_X_sub : Submodule ℤ (Fin r → ℤ) :=
    ⟨⟨⟨{e | ∀ d0 ∈ D, V4WTDU.pair d0.1 e = 0},
      fun {e₁ e₂} h₁ h₂ d0 hd0 => by
        have hp1 := h₁ d0 hd0
        have hp2 := h₂ d0 hd0
        simp only [V4WTDU.pair] at hp1 hp2 ⊢
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hp1, hp2, add_zero]⟩,
      fun d0 _ => by simp [V4WTDU.pair]⟩,
      fun c {e} he d0 hd0 => by
        have hp := he d0 hd0
        simp only [V4WTDU.pair] at hp ⊢
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, hp, mul_zero]⟩
  have hdivL0_well : ∀ (a : Subgroup.center A) (v : P) (γ : L₀ ≃ₐ[F] L₀),
      R' (γOf (placeAbove h₀ v (V v) (hV v) γ))⁻¹ (eCent a (vOf (placeAbove h₀ v (V v) (hV v) γ))) =
      R' γ⁻¹ (eCent a v) := by
    intro a v γ
    let w₀ := placeAbove h₀ v (V v) (hV v) γ
    have hv_eq : vOf w₀ = v := hvOf_eq v γ
    have hpl : placeAbove h₀ v (V v) (hV v) (γOf w₀) = placeAbove h₀ v (V v) (hV v) γ := by
      have h := hplData w₀
      rw [hv_eq] at h
      exact h
    -- Show `γOf w₀ * γ⁻¹ ∈ dGal L₀ (V v)`!
    have hdgal : γOf w₀ * γ⁻¹ ∈ TorD.dGal L₀ (V v) := by
      rw [← placeAbove_eq_one_iff p h₀ v (V v) (hV v)]
      apply GlobalFunctionFieldPlace.ext_valSubring
      ext x
      have h1 := congrArg (fun pl : GlobalFunctionFieldPlace k₀ L₀ => (γ⁻¹ x) ∈ pl.valSubring) hpl
      change ((γOf w₀ * γ⁻¹) x : BF F) ∈ V v ↔ (x : BF F) ∈ V v
      simpa [placeAbove] using h1
    have hfix := heCent_dGal a v (γOf w₀ * γ⁻¹) hdgal
    have hstep : R' (γOf w₀)⁻¹ (eCent a v) = R' γ⁻¹ (eCent a v) := by
      have h2 := congrArg (R' (γOf w₀)⁻¹) hfix
      rw [← mul_apply_eq_comp, ← map_mul] at h2
      have h3 : (γOf w₀)⁻¹ * (γOf w₀ * γ⁻¹) = γ⁻¹ := by group
      rw [h3] at h2
      exact h2.symm
    rw [hv_eq, hstep]
  -- For each `a : Subgroup.center A`, `divL0_raw a w₀ := R' (γOf w₀)⁻¹ (eCent a (vOf w₀))`
  let divL0_raw (a : Subgroup.center A) (w₀ : GlobalFunctionFieldPlace k₀ L₀) : Fin r → ℤ :=
    R' (γOf w₀)⁻¹ (eCent a (vOf w₀))
  have hdivL0_fin : ∀ a : Subgroup.center A, (Function.support (divL0_raw a)).Finite := by
    intro a
    have : Finite (L₀ ≃ₐ[F] L₀) := Finite.of_injective (fun e : L₀ ≃ₐ[F] L₀ => e.toAlgHom)
      (fun _ _ h => AlgEquiv.ext (AlgHom.congr_fun h))
    have hfinP : {v : P | a.val v ∉ K v}.Finite := Filter.eventually_cofinite.mp a.val.2
    let badL : Set (GlobalFunctionFieldPlace k₀ L₀) :=
      ⋃ v ∈ {v : P | a.val v ∉ K v}, Set.range (fun γ : L₀ ≃ₐ[F] L₀ => placeAbove h₀ v (V v) (hV v) γ)
    have hbadL_fin : badL.Finite :=
      hfinP.biUnion fun v _ => Set.finite_range (fun γ : L₀ ≃ₐ[F] L₀ => placeAbove h₀ v (V v) (hV v) γ)
    refine hbadL_fin.subset fun w₀ hw₀ => ?_
    have hnotK : a.val (vOf w₀) ∉ K (vOf w₀) := by
      intro hKm
      apply hw₀
      simp [divL0_raw, (heCent_K_iff a (vOf w₀)).mp hKm]
    exact Set.mem_biUnion hnotK ⟨γOf w₀, hplData w₀⟩
  let divL0 (a : Subgroup.center A) : GlobalFunctionFieldPlace k₀ L₀ →₀ (Fin r → ℤ) :=
    Finsupp.onFinset (hdivL0_fin a).toFinset (divL0_raw a) (fun w₀ hw₀ => (hdivL0_fin a).mem_toFinset.mpr hw₀)
  -- Pick a `ℤ`-basis `eBas : Fin s → Z_X_sub` of `Z_X_sub`
  have : Module.Free ℤ Z_X_sub := Module.Free.of_equiv (LinearEquiv.refl ℤ Z_X_sub)
  have : Module.Finite ℤ Z_X_sub := inferInstance
  let ιZ := Module.Free.ChooseBasisIndex ℤ Z_X_sub
  let bZ_raw : Module.Basis ιZ ℤ Z_X_sub := Module.Free.chooseBasis ℤ Z_X_sub
  have : Fintype ιZ := Module.Free.ChooseBasisIndex.fintype ℤ Z_X_sub
  let s : ℕ := Fintype.card ιZ
  let bZ : Module.Basis (Fin s) ℤ Z_X_sub := bZ_raw.reindex (Fintype.equivFin ιZ)
  -- Coordinate divisor `coordDiv a k : GlobalFunctionFieldPlace k₀ L₀ →₀ ℤ` (`k : Fin s`)
  let coordDiv (a : Subgroup.center A) (k : Fin s) : GlobalFunctionFieldPlace k₀ L₀ →₀ ℤ :=
    Finsupp.onFinset (hdivL0_fin a).toFinset
      (fun w₀ => bZ.repr ⟨divL0_raw a w₀, hR'_Z _ _ (heCent_Z a (vOf w₀))⟩ k)
      (fun w₀ hw₀ => by
        rw [Set.Finite.mem_toFinset]
        intro h0
        apply hw₀
        have hz : (⟨divL0_raw a w₀, hR'_Z _ _ (heCent_Z a (vOf w₀))⟩ : Z_X_sub) = 0 := Subtype.ext h0
        rw [hz, map_zero]; rfl)
  -- Galois action `actPl` on `GlobalFunctionFieldPlace k₀ L₀`
  let actPl (τ : L₀ ≃ₐ[F] L₀) (w₀ : GlobalFunctionFieldPlace k₀ L₀) : GlobalFunctionFieldPlace k₀ L₀ :=
    placeAbove h₀ (vOf w₀) (V (vOf w₀)) (hV (vOf w₀)) (γOf w₀ * τ)
  have hactPl_mem : ∀ (τ : L₀ ≃ₐ[F] L₀) (w₀ : GlobalFunctionFieldPlace k₀ L₀) (x : L₀),
      x ∈ (actPl τ w₀).valSubring ↔ τ x ∈ w₀.valSubring := by
    intro τ w₀ x
    have hw : w₀ = placeAbove h₀ (vOf w₀) (V (vOf w₀)) (hV (vOf w₀)) (γOf w₀) := (hplData w₀).symm
    conv_rhs => rw [hw]
    rfl
  have hactPl_inv_left : ∀ (τ : L₀ ≃ₐ[F] L₀) (w₀ : GlobalFunctionFieldPlace k₀ L₀),
      actPl τ⁻¹ (actPl τ w₀) = w₀ := by
    intro τ w₀
    apply GlobalFunctionFieldPlace.ext_valSubring
    ext x
    rw [hactPl_mem, hactPl_mem]
    have h : τ (τ⁻¹ x) = x := by
      change (τ * τ⁻¹) x = x
      rw [mul_inv_cancel]; rfl
    rw [h]
  have hactPl_inv_right : ∀ (τ : L₀ ≃ₐ[F] L₀) (w₀ : GlobalFunctionFieldPlace k₀ L₀),
      actPl τ (actPl τ⁻¹ w₀) = w₀ := by
    intro τ w₀
    simpa only [inv_inv] using hactPl_inv_left τ⁻¹ w₀
  have hactPl_deg : ∀ (τ : L₀ ≃ₐ[F] L₀) (w₀ : GlobalFunctionFieldPlace k₀ L₀),
      (actPl τ w₀).degree = w₀.degree := by
    intro τ w₀
    let eRing : (actPl τ w₀).valSubring ≃+* w₀.valSubring :=
      { toFun := fun x => ⟨τ x.val, (hactPl_mem τ w₀ x.val).mp x.property⟩
        invFun := fun y => ⟨τ.symm y.val, (hactPl_mem τ w₀ (τ.symm y.val)).mpr (by simp [y.property])⟩
        left_inv := fun x => Subtype.ext (τ.symm_apply_apply x.val)
        right_inv := fun y => Subtype.ext (τ.apply_symm_apply y.val)
        map_mul' := fun x y => Subtype.ext (map_mul τ x.val y.val)
        map_add' := fun x y => Subtype.ext (map_add τ x.val y.val) }
    have hmax : IsLocalRing.maximalIdeal w₀.valSubring =
        Ideal.map (eRing : (actPl τ w₀).valSubring →+* w₀.valSubring)
          (IsLocalRing.maximalIdeal (actPl τ w₀).valSubring) := by
      ext y
      constructor
      · intro hy
        rw [Ideal.mem_map_iff_of_surjective (eRing : (actPl τ w₀).valSubring →+* w₀.valSubring) eRing.surjective]
        refine ⟨eRing.symm y, ?_, eRing.apply_symm_apply y⟩
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
        exact fun hu => hy (by simpa using hu.map eRing.toMonoidHom)
      · intro hy
        rw [Ideal.mem_map_iff_of_surjective (eRing : (actPl τ w₀).valSubring →+* w₀.valSubring) eRing.surjective] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
        exact fun hu => hx (by simpa using hu.map eRing.symm.toMonoidHom)
    let eRes : (actPl τ w₀).residueField ≃+* w₀.residueField :=
      Ideal.quotientEquiv (IsLocalRing.maximalIdeal (actPl τ w₀).valSubring)
        (IsLocalRing.maximalIdeal w₀.valSubring) eRing hmax
    have : Finite k₀ := h₀.1
    have := finiteDimensional_residueField (actPl τ w₀) h₀
    have := finiteDimensional_residueField w₀ h₀
    have hc1 : Nat.card (actPl τ w₀).residueField = Nat.card k₀ ^ (actPl τ w₀).degree :=
      Module.natCard_eq_pow_finrank (K := k₀)
    have hc2 : Nat.card w₀.residueField = Nat.card k₀ ^ w₀.degree :=
      Module.natCard_eq_pow_finrank (K := k₀)
    have hceq : Nat.card k₀ ^ (actPl τ w₀).degree = Nat.card k₀ ^ w₀.degree := by
      rw [← hc1, ← hc2]
      exact Nat.card_congr eRes.toEquiv
    exact Nat.pow_right_injective Finite.one_lt_card hceq
  have hactPl_ord : ∀ (τ : L₀ ≃ₐ[F] L₀) (w₀ : GlobalFunctionFieldPlace k₀ L₀) (z : L₀ˣ),
      ordAt h₀ (actPl τ w₀) (Units.map (algebraMap L₀ (actPl τ w₀).localField).toMonoidHom z) =
      ordAt h₀ w₀ (Units.map (algebraMap L₀ w₀.localField).toMonoidHom
        (Units.map τ.toRingHom.toMonoidHom z)) := by
    intro τ w₀ z
    exact ordAt_eq_of_comap h₀ τ.toRingEquiv (actPl τ w₀) w₀ (hactPl_mem τ w₀) z
  have hactPl_div : ∀ (a : Subgroup.center A) (τ : L₀ ≃ₐ[F] L₀) (w₀ : GlobalFunctionFieldPlace k₀ L₀),
      divL0_raw a (actPl τ w₀) = R' τ⁻¹ (divL0_raw a w₀) := by
    intro a τ w₀
    dsimp only [divL0_raw, actPl]
    rw [hdivL0_well a (vOf w₀) (γOf w₀ * τ)]
    rw [mul_inv_rev, map_mul, mul_apply_eq_comp]
  have hdivL0_mul : ∀ (a b : Subgroup.center A) (w₀ : GlobalFunctionFieldPlace k₀ L₀),
      divL0_raw (a * b) w₀ = divL0_raw a w₀ + divL0_raw b w₀ := by
    intro a b w₀
    simp only [divL0_raw, heCent_mul, map_add]
  have hdivL0_one : ∀ w₀ : GlobalFunctionFieldPlace k₀ L₀, divL0_raw 1 w₀ = 0 := by
    intro w₀
    simp only [divL0_raw, (heCent_K_iff 1 (vOf w₀)).mp (K (vOf w₀)).one_mem, map_zero]
  have hdivL0_inv : ∀ (a : Subgroup.center A) (w₀ : GlobalFunctionFieldPlace k₀ L₀),
      divL0_raw a⁻¹ w₀ = -divL0_raw a w₀ := by
    intro a w₀
    have h1 := hdivL0_mul a a⁻¹ w₀
    rw [mul_inv_cancel, hdivL0_one] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  have hcoord_mul : ∀ (a b : Subgroup.center A) (k : Fin s),
      coordDiv (a * b) k = coordDiv a k + coordDiv b k := by
    intro a b k
    ext w₀
    simp only [coordDiv, Finsupp.add_apply, Finsupp.onFinset_apply]
    have hsub : (⟨divL0_raw (a * b) w₀, hR'_Z _ _ (heCent_Z (a * b) (vOf w₀))⟩ : Z_X_sub) =
        ⟨divL0_raw a w₀, hR'_Z _ _ (heCent_Z a (vOf w₀))⟩ +
        ⟨divL0_raw b w₀, hR'_Z _ _ (heCent_Z b (vOf w₀))⟩ := Subtype.ext (hdivL0_mul a b w₀)
    rw [hsub, map_add, Finsupp.add_apply]
  have hcoord_one : ∀ k : Fin s, coordDiv 1 k = 0 := by
    intro k
    ext w₀
    simp only [coordDiv, Finsupp.onFinset_apply, Finsupp.coe_zero, Pi.zero_apply]
    have hsub : (⟨divL0_raw 1 w₀, hR'_Z _ _ (heCent_Z 1 (vOf w₀))⟩ : Z_X_sub) = 0 :=
      Subtype.ext (hdivL0_one w₀)
    rw [hsub, map_zero]; rfl
  have hcoord_inv : ∀ (a : Subgroup.center A) (k : Fin s),
      coordDiv a⁻¹ k = -coordDiv a k := by
    intro a k
    have h1 := hcoord_mul a a⁻¹ k
    rw [mul_inv_cancel, hcoord_one] at h1
    exact eq_neg_of_add_eq_zero_right h1.symm
  -- Step 6: Prove that `degRaw a.val = 1 → ∀ k : Fin s, weighted (coordDiv a k) = 0`!
  have hdeg0_coord : ∀ (a : Subgroup.center A), degRaw a.val = 1 →
      ∀ k : Fin s, weighted (coordDiv a k) = 0 := by
    intro a hdeg1
    -- Total weighted sum `S_deg : Fin r → ℤ := ∑ w₀, w₀.degree • divL0_raw a w₀`
    let S_deg : Fin r → ℤ :=
      ∑ w₀ ∈ (hdivL0_fin a).toFinset, (w₀.degree : ℤ) • divL0_raw a w₀
    have hS_in_Z : S_deg ∈ Z_X_sub :=
      Z_X_sub.sum_mem fun w₀ _ => Z_X_sub.smul_mem _ (hR'_Z _ _ (heCent_Z a (vOf w₀)))
    -- Show `S_deg` is `R'`-invariant (hence in `{e : Fin r → ℤ | (∀ d0 ∈ D, V4WTDU.pair d0.1 e = 0) ∧ (∀ g : Γ, ∀ i : Fin n, V4WTDU.pair (w (σ g i)) e = V4WTDU.pair (w i) e)}`)!
    have hS_fix : S_deg ∈ {e : Fin r → ℤ | (∀ d0 ∈ D, V4WTDU.pair d0.1 e = 0) ∧ (∀ g : Γ, ∀ i : Fin n, V4WTDU.pair (w (σ g i)) e = V4WTDU.pair (w i) e)} := by
      refine ⟨hS_in_Z, fun g i => ?_⟩
      -- Rewrite `pair (w (σ g i)) S_deg = pair (w i) (R' (g.restrictNormal L₀)⁻¹ S_deg)`
      have hR_inv : R_wt g⁻¹ S_deg = S_deg := by
        let τ : L₀ ≃ₐ[F] L₀ := (g⁻¹).restrictNormal L₀
        rw [← hR' g⁻¹]
        change R' τ (∑ w₀ ∈ (hdivL0_fin a).toFinset, (w₀.degree : ℤ) • divL0_raw a w₀) =
          ∑ w₀ ∈ (hdivL0_fin a).toFinset, (w₀.degree : ℤ) • divL0_raw a w₀
        rw [map_sum]
        refine Finset.sum_bij (fun w₀ _ => actPl τ⁻¹ w₀) ?_ ?_ ?_ ?_
        · intro w₀ hw₀
          rw [Set.Finite.mem_toFinset, Function.mem_support] at hw₀ ⊢
          rw [hactPl_div, inv_inv]
          intro h0
          exact hw₀ ((R' τ).injective (h0.trans (map_zero (R' τ)).symm))
        · intro w₁ _ w₂ _ h12
          have := congrArg (actPl τ) h12
          rwa [hactPl_inv_right, hactPl_inv_right] at this
        · intro w' hw'
          refine ⟨actPl τ w', ?_, hactPl_inv_left τ w'⟩
          rw [Set.Finite.mem_toFinset, Function.mem_support] at hw' ⊢
          rw [hactPl_div]
          intro h0
          exact hw' ((R' τ⁻¹).injective (h0.trans (map_zero (R' τ⁻¹)).symm))
        · intro w₀ _
          rw [map_zsmul, hactPl_deg, hactPl_div, inv_inv]
      have h1 := hpair_wR g⁻¹ (σ g i) S_deg
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply, hR_inv] at h1
      exact h1.symm
    -- Now compute `degRaw a.val α = (blkSet α).card * pair (w i₀) S_deg = 0`!
    have hS_zero : S_deg = 0 := by
      apply TcV.Span.sep hmd.2.2.2.1
      intro i
      obtain ⟨α, hiα⟩ := hblk_mem i
      have hsum_blk : ∑ l ∈ blkSet α, V4WTDU.pair (w l) S_deg =
          ((blkSet α).card : ℤ) * V4WTDU.pair (w i) S_deg := by
        rw [Finset.sum_congr rfl fun l hl => hblk_same α l hl i hiα S_deg hS_fix,
          Finset.sum_const, nsmul_eq_mul]
      have hdeg_eq : (Multiplicative.toAdd (degRaw a.val)) α =
          ∑ l ∈ blkSet α, V4WTDU.pair (w l) S_deg := by
        -- At every `w₀`, `ordBlk (vOf w₀) α (a.val (vOf w₀)) = ∑ l ∈ blkSet α, pair (w l) (divL0_raw a w₀)`!
        have hord_w0 : ∀ w₀ : GlobalFunctionFieldPlace k₀ L₀,
            ordBlk (vOf w₀) α (a.val (vOf w₀)) = ∑ l ∈ blkSet α, V4WTDU.pair (w l) (divL0_raw a w₀) := by
          intro w₀
          let v := vOf w₀
          have hbdet_diag : bdetU v α (a.val v) = V4WTDU.ev (tCent a v) (∑ l ∈ blkSet α, w l) := by
            apply Units.ext
            rw [hbdet_val]
            rw [htCent_eq a v, V4WTDU.T, blockDet_diag]
            simp only [V4WTDU.ev, Units.coe_prod, Finset.sum_apply]
            have hinner : ∀ k : Fin r, ((tCent a v k) ^ (∑ l ∈ blkSet α, w l k)).val =
                ∏ l ∈ blkSet α, ((tCent a v k) ^ (w l k)).val := by
              intro k
              rw [← prod_zpow_sum_group (blkSet α) (tCent a v k) (fun l => w l k), Units.coe_prod]
            simp_rw [hinner]
            rw [Finset.prod_comm]
          have h1 : ordBlk v α (a.val v) = V4WTDU.pair (∑ l ∈ blkSet α, w l) (eCent a v) := by
            rw [hordBlk_eq]
            have heq : ordAtL0 h₀ v (V v) (hV v) (bdetU v α (a.val v)) (hbdet_in_L0 v α (a.val v)) =
                ordAtL0 h₀ v (V v) (hV v) (V4WTDU.ev (tCent a v) (∑ l ∈ blkSet α, w l))
                  (hbdet_diag ▸ hbdet_in_L0 v α (a.val v)) := by congr 1
            rw [heq]
            exact heCent_ev a v (∑ l ∈ blkSet α, w l) _
          rw [h1]
          have hpair_sum : ∀ e : Fin r → ℤ,
              V4WTDU.pair (∑ l ∈ blkSet α, w l) e = ∑ l ∈ blkSet α, V4WTDU.pair (w l) e := fun e => by
            simp only [V4WTDU.pair, Finset.sum_apply, Finset.sum_mul]
            exact Finset.sum_comm
          rw [hpair_sum]
          -- Transport `eCent a v` to `divL0_raw a w₀ = R' (γOf w₀)⁻¹ (eCent a v)` using `σ g` preserving `blkSet α`!
          obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective B (γOf w₀)⁻¹
          have hR_eq : divL0_raw a w₀ = R_wt g (eCent a v) := by
            change R' (γOf w₀)⁻¹ (eCent a v) = R_wt g (eCent a v)
            rw [← hg]
            change R' (g.restrictNormal L₀) (eCent a v) = R_wt g (eCent a v)
            rw [hR' g]
          rw [hR_eq]
          let πS : Equiv.Perm (blkSet α) :=
            { toFun := fun x => ⟨σ g x.val, (hblk_perm α g x.val).mpr x.property⟩
              invFun := fun x => ⟨(σ g)⁻¹ x.val, (hblk_perm α g ((σ g)⁻¹ x.val)).mp (by simp [x.property])⟩
              left_inv := fun x => Subtype.ext ((σ g).symm_apply_apply x.val)
              right_inv := fun x => Subtype.ext ((σ g).apply_symm_apply x.val) }
          rw [← Finset.sum_attach (blkSet α), ← Finset.sum_attach (blkSet α)]
          refine Fintype.sum_equiv πS _ _ fun x => ?_
          exact (hpair_wR g x.val (eCent a v)).symm
        rw [hdegRaw_apply]
        rw [finsum_eq_sum_of_support_subset _ (s := (hdivL0_fin a).toFinset)]
        · simp_rw [hord_w0, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [S_deg, V4WTDU.pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w₀ _ => ?_
          refine Finset.sum_congr rfl fun k _ => by ring
        · intro w₀ hw₀
          rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
          intro h0
          apply hw₀
          dsimp only
          rw [hord_w0, h0]
          simp [V4WTDU.pair]
      have h0 : (Multiplicative.toAdd (degRaw a.val)) α = 0 := by rw [hdeg1, toAdd_one]; rfl
      rw [h0, hsum_blk] at hdeg_eq
      have hcard_ne : ((blkSet α).card : ℤ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hblk_nonempty α)).ne'
      have hpair0 := (mul_eq_zero.mp hdeg_eq.symm).resolve_left hcard_ne
      simpa [V4WTDU.pair, TcV.pair, mul_comm] using hpair0
    -- Since `S_deg = 0`, its `bZ`-coordinates are `0`, which are literally `weighted (coordDiv a k)`!
    intro k
    have hcoord_sum : weighted (coordDiv a k) = bZ.repr ⟨S_deg, hS_in_Z⟩ k := by
      have hS_sub : (⟨S_deg, hS_in_Z⟩ : Z_X_sub) =
          ∑ w₀ ∈ (hdivL0_fin a).toFinset, (w₀.degree : ℤ) • ⟨divL0_raw a w₀, hR'_Z _ _ (heCent_Z a (vOf w₀))⟩ :=
        Subtype.ext (by simp [S_deg])
      rw [hS_sub, map_sum]
      have hsum_k : (∑ w₀ ∈ (hdivL0_fin a).toFinset,
          bZ.repr ((w₀.degree : ℤ) • ⟨divL0_raw a w₀, hR'_Z _ _ (heCent_Z a (vOf w₀))⟩)) k =
          ∑ w₀ ∈ (hdivL0_fin a).toFinset,
            bZ.repr ((w₀.degree : ℤ) • ⟨divL0_raw a w₀, hR'_Z _ _ (heCent_Z a (vOf w₀))⟩) k :=
        map_sum (Finsupp.applyAddHom (M := ℤ) k) _ _
      rw [hsum_k]
      rw [weighted_apply]
      rw [Finset.sum_subset (Finsupp.support_onFinset_subset) (fun w₀ _ hw₀ => by
        rw [Finsupp.notMem_support_iff.mp hw₀, mul_zero])]
      refine Finset.sum_congr rfl fun w₀ _ => ?_
      simp only [coordDiv, Finsupp.onFinset_apply, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hcoord_sum, show (⟨S_deg, hS_in_Z⟩ : Z_X_sub) = 0 from Subtype.ext hS_zero, map_zero]
    rfl
  exact ⟨{
    tCent := tCent
    htCent_eq := htCent_eq
    htCent_uniq := htCent_uniq
    htCent_L0 := htCent_L0
    eCent := eCent
    heCent_eq := fun a v k => rfl
    heCent_mul := heCent_mul
    heCent_Z := heCent_Z
    heCent_K_iff := heCent_K_iff
    Z_X_sub := Z_X_sub
    hZX_mem := fun _ => Iff.rfl
    s := s
    bZ := bZ
    divL0_raw := divL0_raw
    hdivL0_well := hdivL0_well
    hdivL0_Z := fun a w₀ => hR'_Z _ _ (heCent_Z a (vOf w₀))
    hdivL0_mul := hdivL0_mul
    hdivL0_inv := hdivL0_inv
    coordDiv := coordDiv
    hcoord_apply := fun a k w₀ => by simp [coordDiv]
    hcoord_mul := hcoord_mul
    hcoord_one := hcoord_one
    hcoord_inv := hcoord_inv
    actPl := actPl
    hactPl_ord := hactPl_ord
    hactPl_div := hactPl_div
    hdeg0_coord := hdeg0_coord
  }⟩

/-- The subgroup of a degree-zero central subgroup generated by rational central elements
and everywhere-integral central elements. -/
noncomputable def centerCovSubgroup
    (n : ℕ) (F : Type) [Field F]
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} → ValuationSubring (AlgebraicClosure F))
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (j : ∀ v, (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (v₀ : PlaceF F)
    (Z0 : Subgroup (Subgroup.center
      (RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite))) :
    Subgroup Z0 :=
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let P := PlaceF F
  let rat := fun x : A => ∃ y : Matrix (Fin n) (Fin n) B,
    ((∀ i k, IsSeparable F (y i k)) ∧
      ∀ g₁ : Γ,
        (d g₁).val.val * (Matrix.of fun i k => g₁ (y (σ g₁⁻¹ i) (σ g₁⁻¹ k))) * (d g₁).val.inv = y) ∧
    ∀ v, (x v).val.val = (j v).val * (Matrix.of fun a b =>
      (↑(WithVal.toVal (V v).valuation (y a b)) : (V v).valuation.Completion)) * (j v).inv
  { carrier := {x : Z0 | ∃ b k : Subgroup.center A, rat b.val ∧ (∀ v, k.val v ∈ K v) ∧ x.val = b * k}
    one_mem' := ⟨1, 1, ⟨1, ⟨fun i k => by
        rw [Matrix.one_apply, ← mem_separableClosure_iff]
        split_ifs
        · exact one_mem _
        · exact zero_mem _,
      fun g => by
        have h1 : (Matrix.of fun i k => g ((1 : Matrix (Fin n) (Fin n) B) (σ g⁻¹ i) (σ g⁻¹ k))) = 1 := by
          ext i k; simp only [Matrix.of_apply, Matrix.one_apply]
          by_cases hik : i = k
          · subst hik; simp
          · simp [hik]
        rw [h1, mul_one, (d g).val.val_inv]⟩,
      fun v => by
        change ((1 : A) v).val.val = (j v).val * (Matrix.of fun a b => incV (V v) ((1 : Matrix (Fin n) (Fin n) B) a b)) * (j v).inv
        have h1 : (Matrix.of fun a b => incV (V v) ((1 : Matrix (Fin n) (Fin n) B) a b)) = 1 := by
          ext a b
          simp only [Matrix.of_apply, Matrix.one_apply]
          split_ifs
          · exact map_one (LB4.inc (V v))
          · exact map_zero (LB4.inc (V v))
        rw [h1, mul_one, (j v).val_inv]; rfl⟩,
      fun v => (K v).one_mem, (mul_one 1).symm⟩
    mul_mem' := by
      rintro x y ⟨b₁, k₁, hb₁, hk₁, hx⟩ ⟨b₂, k₂, hb₂, hk₂, hy⟩
      obtain ⟨y₁, hy₁_ds, hy₁_eq⟩ := hb₁
      obtain ⟨y₂, hy₂_ds, hy₂_eq⟩ := hb₂
      refine ⟨b₁ * b₂, k₁ * k₂, ⟨y₁ * y₂, ⟨?_, ?_⟩, ?_⟩, fun v => (K v).mul_mem (hk₁ v) (hk₂ v), ?_⟩
      · intro i k
        rw [← mem_separableClosure_iff, Matrix.mul_apply]
        exact sum_mem fun l _ => mul_mem (mem_separableClosure_iff.mpr (hy₁_ds.1 i l))
          (mem_separableClosure_iff.mpr (hy₂_ds.1 l k))
      · intro g
        have hmat : (Matrix.of fun a b => g ((y₁ * y₂) (σ g⁻¹ a) (σ g⁻¹ b))) =
            (Matrix.of fun a b => g (y₁ (σ g⁻¹ a) (σ g⁻¹ b))) *
            (Matrix.of fun a b => g (y₂ (σ g⁻¹ a) (σ g⁻¹ b))) := by
          ext a b
          simp only [Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul]
          exact (Fintype.sum_equiv (σ g⁻¹) _ _ fun _ => rfl).symm
        rw [hmat]
        calc
          (d g).val.val * ((Matrix.of fun a b => g (y₁ (σ g⁻¹ a) (σ g⁻¹ b))) *
              (Matrix.of fun a b => g (y₂ (σ g⁻¹ a) (σ g⁻¹ b)))) * (d g).val.inv
              = ((d g).val.val * (Matrix.of fun a b => g (y₁ (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv) *
                ((d g).val.val * (Matrix.of fun a b => g (y₂ (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv) := by
                simp only [← mul_assoc]
                congr 2
                simp only [mul_assoc, (d g).val.inv_val, mul_one]
          _ = y₁ * y₂ := by rw [hy₁_ds.2 g, hy₂_ds.2 g]
      · intro v
        change ((b₁.val v).val * (b₂.val v).val).val =
          (j v).val * (Matrix.of fun a b => incV (V v) ((y₁ * y₂) a b)) * (j v).inv
        rw [Units.val_mul, hy₁_eq v, hy₂_eq v]
        change ((j v).val * (Matrix.of fun a b => incV (V v) (y₁ a b)) * (j v).inv) *
            ((j v).val * (Matrix.of fun a b => incV (V v) (y₂ a b)) * (j v).inv) = _
        have hm : (Matrix.of fun a b => incV (V v) ((y₁ * y₂) a b)) =
            (Matrix.of fun a b => incV (V v) (y₁ a b)) * (Matrix.of fun a b => incV (V v) (y₂ a b)) := by
          ext a b
          simp only [Matrix.of_apply, Matrix.mul_apply]
          change LB4.inc (V v) (∑ l, y₁ a l * y₂ l b) = _
          rw [map_sum]
          simp only [map_mul]
          rfl
        rw [hm]
        simp only [← mul_assoc]
        congr 2
        simp only [mul_assoc, (j v).inv_val, mul_one]
      · have hcomm : ∀ u v : Subgroup.center A, u * v = v * u := fun u v =>
          Subtype.ext (Subgroup.mem_center_iff.mp v.property u.val)
        change x.val * y.val = _
        rw [hx, hy]
        calc
          b₁ * k₁ * (b₂ * k₂) = b₁ * (k₁ * b₂) * k₂ := by simp only [mul_assoc]
          _ = b₁ * (b₂ * k₁) * k₂ := by rw [hcomm k₁ b₂]
          _ = b₁ * b₂ * (k₁ * k₂) := by simp only [mul_assoc]
    inv_mem' := by
      classical
      rintro x ⟨b, k, hb, hk, hx⟩
      obtain ⟨y, hy_ds, hy_eq⟩ := hb
      have hy_det_ne : y.det ≠ 0 := by
        intro h0
        have h1 : ((LB4.inc (V v₀)).mapMatrix y).det = 0 := by
          rw [← RingHom.map_det, h0, map_zero]
        have h2 : ((b.val v₀).val.val).det = 0 := by
          rw [hy_eq v₀]
          change ((j v₀).val * (Matrix.of fun a b => incV (V v₀) (y a b)) * (j v₀).inv).det = 0
          have hm : (Matrix.of fun a b => incV (V v₀) (y a b)) = (LB4.inc (V v₀)).mapMatrix y := rfl
          rw [hm, Matrix.det_mul, Matrix.det_mul, h1, mul_zero, zero_mul]
        exact ((Matrix.isUnit_iff_isUnit_det _).mp (b.val v₀).val.isUnit).ne_zero h2
      have hy_unit : IsUnit y := (Matrix.isUnit_iff_isUnit_det y).mpr (isUnit_iff_ne_zero.mpr hy_det_ne)
      let yU : (Matrix (Fin n) (Fin n) B)ˣ := hy_unit.unit
      let yInv : Matrix (Fin n) (Fin n) B := yU.inv
      have hy_mul_inv : y * yInv = 1 := yU.val_inv
      have hinv_mul_y : yInv * y = 1 := yU.inv_val
      have hyInv_sep : ∀ i l, IsSeparable F (yInv i l) := by
        have hdef : yInv = y.det⁻¹ • y.adjugate := by
          have h1 := Matrix.mul_adjugate y
          have h2 : y * (y.det⁻¹ • y.adjugate) = 1 := by
            rw [Matrix.mul_smul, h1, smul_smul, inv_mul_cancel₀ hy_det_ne, one_smul]
          exact left_inv_eq_right_inv hinv_mul_y h2
        intro i l
        rw [hdef, Matrix.smul_apply, smul_eq_mul, ← mem_separableClosure_iff]
        refine mul_mem (inv_mem ?_) ?_
        · rw [Matrix.det_apply']
          refine sum_mem fun π _ => mul_mem ?_ (prod_mem fun a _ => mem_separableClosure_iff.mpr (hy_ds.1 _ _))
          rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;>
            simp [h1, one_mem]
        · rw [Matrix.adjugate_apply, Matrix.det_apply']
          refine sum_mem fun π _ => mul_mem ?_ (prod_mem fun a _ => ?_)
          · rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1 <;>
              simp [h1, one_mem]
          · rw [Matrix.updateRow_apply]
            split_ifs
            · rw [Pi.single_apply]; split_ifs <;> simp [one_mem, zero_mem]
            · exact mem_separableClosure_iff.mpr (hy_ds.1 _ _)
      have hyInv_ds : ∀ g : Γ,
          (d g).val.val * (Matrix.of fun i l => g (yInv (σ g⁻¹ i) (σ g⁻¹ l))) * (d g).val.inv = yInv := by
        intro g
        let Φ : Matrix (Fin n) (Fin n) B → Matrix (Fin n) (Fin n) B := fun M =>
          (d g).val.val * (Matrix.of fun i l => g (M (σ g⁻¹ i) (σ g⁻¹ l))) * (d g).val.inv
        have hΦ1 : Φ 1 = 1 := by
          have h1 : (Matrix.of fun i l => g ((1 : Matrix (Fin n) (Fin n) B) (σ g⁻¹ i) (σ g⁻¹ l))) = 1 := by
            ext i l; simp only [Matrix.of_apply, Matrix.one_apply]
            by_cases hil : i = l
            · subst hil; simp
            · simp [hil]
          simp only [Φ, h1, mul_one, (d g).val.val_inv]
        have hΦmul : ∀ M₁ M₂, Φ (M₁ * M₂) = Φ M₁ * Φ M₂ := fun M₁ M₂ => by
          have hmat : (Matrix.of fun a c => g ((M₁ * M₂) (σ g⁻¹ a) (σ g⁻¹ c))) =
              (Matrix.of fun a c => g (M₁ (σ g⁻¹ a) (σ g⁻¹ c))) *
              (Matrix.of fun a c => g (M₂ (σ g⁻¹ a) (σ g⁻¹ c))) := by
            ext a c
            simp only [Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul]
            exact (Fintype.sum_equiv (σ g⁻¹) _ _ fun _ => rfl).symm
          simp only [Φ, hmat, ← mul_assoc]
          congr 2
          simp only [mul_assoc, (d g).val.inv_val, mul_one]
        have hprod : y * Φ yInv = 1 := by
          have hΦy : Φ y = y := hy_ds.2 g
          calc
            y * Φ yInv = Φ y * Φ yInv := by rw [hΦy]
            _ = Φ (y * yInv) := (hΦmul y yInv).symm
            _ = Φ 1 := by rw [hy_mul_inv]
            _ = 1 := hΦ1
        exact (left_inv_eq_right_inv hinv_mul_y hprod).symm
      have hyInv_eq : ∀ v : P, ((b⁻¹).val v).val.val =
          (j v).val * (Matrix.of fun a c => incV (V v) (yInv a c)) * (j v).inv := by
        intro v
        have hmul1 : (b.val v).val.val * ((j v).val * (Matrix.of fun a c => incV (V v) (yInv a c)) * (j v).inv) = 1 := by
          rw [hy_eq v]
          change ((j v).val * (Matrix.of fun a c => incV (V v) (y a c)) * (j v).inv) * _ = 1
          have hm : (Matrix.of fun a c => incV (V v) (y a c)) * (Matrix.of fun a c => incV (V v) (yInv a c)) = 1 := by
            have h1 : (Matrix.of fun a c => incV (V v) (y a c)) = (LB4.inc (V v)).mapMatrix y := rfl
            have h2 : (Matrix.of fun a c => incV (V v) (yInv a c)) = (LB4.inc (V v)).mapMatrix yInv := rfl
            rw [h1, h2, ← map_mul (RingHom.mapMatrix (LB4.inc (V v))), hy_mul_inv, map_one]
          calc
            (j v).val * (Matrix.of fun a c => incV (V v) (y a c)) * (j v).inv *
                ((j v).val * (Matrix.of fun a c => incV (V v) (yInv a c)) * (j v).inv)
                = (j v).val * ((Matrix.of fun a c => incV (V v) (y a c)) *
                  ((j v).inv * (j v).val) * (Matrix.of fun a c => incV (V v) (yInv a c))) * (j v).inv := by
                  simp only [mul_assoc]
            _ = (j v).val * 1 * (j v).inv := by rw [(j v).inv_val, mul_one, hm]
            _ = 1 := by rw [mul_one, (j v).val_inv]
        have hinv_b : ((b⁻¹).val v).val.val = (b.val v).val.inv := rfl
        rw [hinv_b]
        exact left_inv_eq_right_inv (b.val v).val.inv_val hmul1
      have hcomm : ∀ u v : Subgroup.center A, u * v = v * u := fun u v =>
        Subtype.ext (Subgroup.mem_center_iff.mp v.property u.val)
      refine ⟨b⁻¹, k⁻¹, ⟨yInv, ⟨hyInv_sep, hyInv_ds⟩, hyInv_eq⟩, fun v => (K v).inv_mem (hk v), ?_⟩
      change x.val⁻¹ = _
      rw [hx, mul_inv_rev, hcomm] }

set_option maxHeartbeats 4800000 in
/-- Constructs the compact degree-zero center cover T0 (Step 7) from packaged DegRawData and CenterDivData. -/
theorem exists_compact_cover_of_centerDivData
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
    (_hj_int : ∀ᶠ v in Filter.cofinite, ∀ a b,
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
      g.val.inv a b ∈ (Valued.v (R := (V v).valuation.Completion)).valuationSubring)
    (deg : DegRawData p n r F S w D G d V σ hV j H K)
    (cd : CenterDivData p n r F S w D G d V σ hV j H K deg) :
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    let rat := fun x : A => ∃ y,
      ((∀ i k, IsSeparable F (y i k)) ∧
        ∀ g₁ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
          (d g₁).val.val * (Matrix.of fun i k => g₁ (y (σ g₁⁻¹ i) (σ g₁⁻¹ k))) * (d g₁).val.inv = y) ∧
      ∀ v, (x v).val.val = (j v).val * (Matrix.of fun a b =>
        (↑(WithVal.toVal (V v).valuation (y a b)) : (V v).valuation.Completion)) * (j v).inv
    ∃ T0 : Set (Subgroup.center A),
      IsCompact T0 ∧
      (∀ c ∈ T0, deg.degRaw c.val = 1) ∧
      (∀ a : Subgroup.center A, deg.degRaw a.val = 1 →
        ∃ b c : Subgroup.center A, rat b.val ∧ c ∈ T0 ∧ a = b * c) := by
  classical
  intro A rat
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let P := PlaceF F
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  rcases deg with ⟨hK_open, hK_comp, hrat_lift_d, L₀, hL₀_fd, hL₀_gal, hL₀_fix,
    k₀, instField_k0, instAlg_k0, instAlgRat_k0, h₀,
    a_wt, R_wt, R', ha_wt, hpair_aR, hpair_wR, hR_Z, hR', ha_L0, hR'_Z,
    d0, blkSet, hblk_nonempty, hblk_mem, hblk_same, hblk_perm, hblk_zero, hblk_zero_inv,
    vOf, γOf, hplData, hvOf_eq, bdetU, hbdet_val, hbdet_in_L0,
    ordBlk, hordBlk_eq, hordBlk_mul, hordBlk_K,
    degRaw, hdegRaw_apply, hdegRaw_loc, hdegRaw_rat, hdegRaw_K, hdegRaw_unip, hdegRaw_linear⟩
  let := hL₀_fd
  let := hL₀_gal
  let := instField_k0
  let := instAlg_k0
  let := instAlgRat_k0
  rcases cd with ⟨tCent, htCent_eq, htCent_uniq, htCent_L0, eCent, heCent_eq, heCent_mul, heCent_Z,
    heCent_K_iff, Z_X_sub, hZX_mem, s, bZ, divL0_raw, hdivL0_well, hdivL0_Z, hdivL0_mul, hdivL0_inv,
    coordDiv, hcoord_apply, hcoord_mul, hcoord_one, hcoord_inv, actPl, hactPl_ord, hactPl_div, hdeg0_coord⟩
  dsimp only at tCent htCent_eq htCent_uniq htCent_L0 eCent heCent_eq heCent_mul heCent_Z heCent_K_iff
  dsimp only at divL0_raw hdivL0_well hdivL0_Z hdivL0_mul hdivL0_inv coordDiv hcoord_apply hcoord_mul hcoord_one hcoord_inv
  dsimp only at actPl hactPl_ord hactPl_div hdeg0_coord ⊢
  -- Step 7: Apply `finite_picard_zero` + `exists_finset_coset_reps_two_step` on `Z0 := ker (degRaw|_{center A})`!
  let Z0 : Subgroup (Subgroup.center A) := (degRaw.comp (Subgroup.center A).subtype).ker
  obtain ⟨w_any⟩ := nonempty_place h₀
  let H_cov : Subgroup Z0 := centerCovSubgroup n F G d V σ j H K (vOf w_any) Z0
  -- Step 7a: First finite map `φ1 : Z0 → (Fin s → R_pic)`
  obtain ⟨R_pic, _, hR_pic⟩ := finite_picard_zero h₀
  have hpick_pic : ∀ (x : Z0) (k : Fin s), ∃ r : R_pic, ∃ f : L₀ˣ,
      coordDiv x.val k = r.val + divisor h₀ (diagonalUnitsEmbedding h₀ f) := by
    intro x k
    obtain ⟨r, hr, f, hf⟩ := hR_pic (coordDiv x.val k) (hdeg0_coord x.val x.property k)
    exact ⟨⟨r, hr⟩, f, hf⟩
  let φ1 : Z0 → (Fin s → R_pic) := fun x k => (hpick_pic x k).choose
  have hφ1_spec : ∀ (x : Z0) (k : Fin s), ∃ f : L₀ˣ,
      coordDiv x.val k = (φ1 x k).val + divisor h₀ (diagonalUnitsEmbedding h₀ f) :=
    fun x k => (hpick_pic x k).choose_spec
  let K1 : Subgroup Z0 :=
    { carrier := {x : Z0 | ∀ k : Fin s, ∃ f : L₀ˣ, coordDiv x.val k = divisor h₀ (diagonalUnitsEmbedding h₀ f)}
      one_mem' := fun k => ⟨1, by rw [show (1 : Z0).val = 1 from rfl, hcoord_one, map_one, divisor_one]⟩
      mul_mem' := fun {x y} hx hy k => by
        obtain ⟨fx, hfx⟩ := hx k
        obtain ⟨fy, hfy⟩ := hy k
        exact ⟨fx * fy, by rw [show (x * y).val = x.val * y.val from rfl, hcoord_mul, hfx, hfy, map_mul, divisor_mul]⟩
      inv_mem' := fun {x} hx k => by
        obtain ⟨fx, hfx⟩ := hx k
        exact ⟨fx⁻¹, by rw [show x⁻¹.val = x.val⁻¹ from rfl, hcoord_inv, hfx, map_inv, divisor_inv]⟩ }
  have hstep1 : ∀ x y : Z0, φ1 x = φ1 y → x * y⁻¹ ∈ K1 := by
    intro x y hxy k
    obtain ⟨fx, hfx⟩ := hφ1_spec x k
    obtain ⟨fy, hfy⟩ := hφ1_spec y k
    have hr : φ1 x k = φ1 y k := congrFun hxy k
    refine ⟨fx * fy⁻¹, ?_⟩
    rw [show (x * y⁻¹).val = x.val * y.val⁻¹ from rfl, hcoord_mul, hcoord_inv, hfx, hfy, hr,
      map_mul, map_inv, divisor_mul, divisor_inv]
    abel
  -- Step 7b: Second finite map `φ2 : K1 → ((L₀ ≃ₐ[F] L₀) → (Fin n → k₀ˣ))`
  let σ_L0 (γ : L₀ ≃ₐ[F] L₀) : Equiv.Perm (Fin n) :=
    σ (AlgEquiv.restrictNormalHom_surjective B γ).choose
  have hσ_L0 : ∀ g : Γ, σ_L0 (g.restrictNormal L₀) = σ g := by
    intro g
    dsimp only [σ_L0]
    set g0 := (AlgEquiv.restrictNormalHom_surjective B (g.restrictNormal L₀)).choose
    have hg0 : g0.restrictNormal L₀ = g.restrictNormal L₀ :=
      (AlgEquiv.restrictNormalHom_surjective B (g.restrictNormal L₀)).choose_spec
    have hfix : g0 * g⁻¹ ∈ L₀.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      have h2 : g⁻¹ y ∈ L₀ := by
        have hmem := (g⁻¹.restrictNormal L₀ ⟨y, hy⟩).property
        rwa [show ((g⁻¹.restrictNormal L₀ ⟨y, hy⟩ : L₀) : B) = g⁻¹ y from
          AlgEquiv.restrictNormal_commutes g⁻¹ L₀ ⟨y, hy⟩] at hmem
      have h3 : g0 (g⁻¹ y) = g (g⁻¹ y) := by
        have h := congrArg (fun φ : L₀ ≃ₐ[F] L₀ => ((φ ⟨g⁻¹ y, h2⟩ : L₀) : B)) hg0
        rw [show ((g0.restrictNormal L₀ ⟨g⁻¹ y, h2⟩ : L₀) : B) = g0 (g⁻¹ y) from
              AlgEquiv.restrictNormal_commutes g0 L₀ ⟨g⁻¹ y, h2⟩,
            show ((g.restrictNormal L₀ ⟨g⁻¹ y, h2⟩ : L₀) : B) = g (g⁻¹ y) from
              AlgEquiv.restrictNormal_commutes g L₀ ⟨g⁻¹ y, h2⟩] at h
        exact h
      change g0 (g⁻¹ y) = y
      rw [h3]
      change (g * g⁻¹) y = y
      rw [mul_inv_cancel]; rfl
    have hker : σ (g0 * g⁻¹) = 1 := (hL₀_fix (g0 * g⁻¹)).mp hfix
    rw [map_mul, map_inv] at hker
    exact eq_of_mul_inv_eq_one hker
  let fK1 (x : K1) (k : Fin s) : L₀ˣ := (x.property k).choose
  have hfK1 (x : K1) (k : Fin s) :
      coordDiv x.val.val k = divisor h₀ (diagonalUnitsEmbedding h₀ (fK1 x k)) :=
    (x.property k).choose_spec
  let tB (x : K1) (l : Fin r) : L₀ˣ := ∏ k : Fin s, (fK1 x k) ^ ((bZ k).val l)
  have htB_div : ∀ (x : K1) (l : Fin r) (w₀ : GlobalFunctionFieldPlace k₀ L₀),
      divisor h₀ (diagonalUnitsEmbedding h₀ (tB x l)) w₀ = divL0_raw x.val.val w₀ l := by
    intro x l w₀
    rw [show tB x l = ∏ k ∈ Finset.univ, (fK1 x k) ^ ((bZ k).val l) from rfl,
      divisor_diagonal_prod_zpow h₀ Finset.univ (fK1 x) (fun k => (bZ k).val l) w₀]
    have hrep := bZ.sum_repr ⟨divL0_raw x.val.val w₀, hdivL0_Z x.val.val w₀⟩
    have hval := congrFun (congrArg Subtype.val hrep) l
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hfK1 x k, hcoord_apply, mul_comm]
  let diagL0 (x : K1) (i : Fin n) : L₀ˣ := V4WTDU.ev (tB x) (w i)
  have hdiagL0_div : ∀ (x : K1) (i : Fin n) (w₀ : GlobalFunctionFieldPlace k₀ L₀),
      divisor h₀ (diagonalUnitsEmbedding h₀ (diagL0 x i)) w₀ =
      V4WTDU.pair (w i) (divL0_raw x.val.val w₀) := by
    intro x i w₀
    rw [show diagL0 x i = ∏ l ∈ Finset.univ, (tB x l) ^ (w i l) from rfl,
      divisor_diagonal_prod_zpow h₀ Finset.univ (tB x) (w i) w₀]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [htB_div x l w₀]
  let cocyc (x : K1) (γ : L₀ ≃ₐ[F] L₀) (i : Fin n) : L₀ˣ :=
    Units.map γ.toRingHom.toMonoidHom (diagL0 x ((σ_L0 γ)⁻¹ i)) * (diagL0 x i)⁻¹
  have hcocyc_const : ∀ (x : K1) (γ : L₀ ≃ₐ[F] L₀) (i : Fin n),
      ∃ c : k₀ˣ, cocyc x γ i = constantUnits k₀ L₀ c := by
    intro x γ i
    apply unit_of_divisor_zero h₀
    ext w₀
    dsimp only [cocyc]
    rw [MonoidHom.map_mul (diagonalUnitsEmbedding h₀), MonoidHom.map_inv (diagonalUnitsEmbedding h₀),
      divisor_mul, divisor_inv, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.coe_zero, Pi.zero_apply]
    have hord1 : divisor h₀ (diagonalUnitsEmbedding h₀ (Units.map γ.toRingHom.toMonoidHom
        (diagL0 x ((σ_L0 γ)⁻¹ i)))) w₀ =
        divisor h₀ (diagonalUnitsEmbedding h₀ (diagL0 x ((σ_L0 γ)⁻¹ i))) (actPl γ w₀) := by
      simp only [divisor_apply]
      exact (hactPl_ord γ w₀ (diagL0 x ((σ_L0 γ)⁻¹ i))).symm
    rw [hord1, hdiagL0_div, hdiagL0_div, hactPl_div]
    obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective B γ
    have hσg : σ_L0 γ = σ g := hg ▸ hσ_L0 g
    have hRinv : R' γ⁻¹ (divL0_raw x.val.val w₀) = R_wt g⁻¹ (divL0_raw x.val.val w₀) := by
      have hg_inv : g⁻¹.restrictNormal L₀ = γ⁻¹ := by
        change (AlgEquiv.restrictNormalHom L₀) g⁻¹ = γ⁻¹
        rw [map_inv, hg]
      rw [← hg_inv, hR' g⁻¹]
    have hpair_eq : V4WTDU.pair (w ((σ_L0 γ)⁻¹ i)) (R' γ⁻¹ (divL0_raw x.val.val w₀)) =
        V4WTDU.pair (w i) (divL0_raw x.val.val w₀) := by
      have hidx : (σ_L0 γ)⁻¹ i = σ g⁻¹ i := by rw [hσg, map_inv]
      rw [hidx, hRinv]
      exact hpair_wR g⁻¹ i (divL0_raw x.val.val w₀)
    rw [hpair_eq, add_neg_cancel]
  let φ2 : K1 → ((L₀ ≃ₐ[F] L₀) → (Fin n → k₀ˣ)) := fun x γ i => (hcocyc_const x γ i).choose
  have hφ2_spec : ∀ (x : K1) (γ : L₀ ≃ₐ[F] L₀) (i : Fin n),
      cocyc x γ i = constantUnits k₀ L₀ (φ2 x γ i) :=
    fun x γ i => (hcocyc_const x γ i).choose_spec
  have hstep2 : ∀ x₁ x₂ : K1, φ2 x₁ = φ2 x₂ → x₁.val * x₂.val⁻¹ ∈ H_cov := by
    intro x₁ x₂ hφ12
    let fRel : Fin s → L₀ˣ := fun k => fK1 x₁ k * (fK1 x₂ k)⁻¹
    let tRel : Fin r → L₀ˣ := fun l => tB x₁ l * (tB x₂ l)⁻¹
    have htRel_prod : ∀ l : Fin r, tRel l = ∏ k : Fin s, (fRel k) ^ ((bZ k).val l) := fun l => by
      simp only [tRel, tB, fRel, mul_zpow, inv_zpow, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    let tRelB : Fin r → Bˣ := fun l => Units.map L₀.val.toRingHom.toMonoidHom (tRel l)
    let yMat : Matrix (Fin n) (Fin n) B := V4WTDU.T w tRelB
    obtain ⟨yG, hyG_mem, hyG_eq⟩ := hmd.2.2.2.2.1 tRelB
    -- `yMat` is a product of `Z_X`-cocharacter 1-parameter tori, hence commutes with EVERY `g` satisfying `eqs` over any field!
    have hyMat_comm_eqs : ∀ {E : Type} [Field E] (inc : B →+* E) (g : (Matrix (Fin n) (Fin n) E)ˣ),
        (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (V4WTDU.cd g.val g.inv) f = 0) →
        inc.mapMatrix yMat * g.val = g.val * inc.mapMatrix yMat := by
      intro E _ inc g hg
      let uE : Fin s → Eˣ := fun k => Units.map (inc.comp L₀.val.toRingHom).toMonoidHom (fRel k)
      have hfactor : inc.mapMatrix yMat =
          V4WTDU.T w (fun l => ∏ k : Fin s, (uE k) ^ ((bZ k).val l)) := by
        ext i l
        simp only [yMat, V4WTDU.T, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply]
        split_ifs with hil
        · subst hil
          simp only [V4WTDU.ev, tRelB, htRel_prod, uE, Units.coe_prod, map_prod,
            Units.val_zpow_eq_zpow_val, map_zpow₀]
          refine Finset.prod_congr rfl fun j_r _ => ?_
          congr 1
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [map_zpow, Units.val_zpow_eq_zpow_val, map_zpow₀]
          rfl
        · exact map_zero inc
      rw [hfactor]
      have hcomm_finset : ∀ (S_f : Finset (Fin s)),
          V4WTDU.T w (fun l => ∏ k ∈ S_f, (uE k) ^ ((bZ k).val l)) * g.val =
          g.val * V4WTDU.T w (fun l => ∏ k ∈ S_f, (uE k) ^ ((bZ k).val l)) := by
        intro S_f
        induction S_f using Finset.induction_on with
        | empty =>
          have h1 : V4WTDU.T w (fun _ : Fin r => (1 : Eˣ)) = 1 := by
            ext i l; simp [V4WTDU.T, V4WTDU.ev, Matrix.diagonal_apply, Matrix.one_apply]
          simp [h1]
        | @insert k S_f hk ih =>
          have hmulT : V4WTDU.T w (fun l => ∏ k' ∈ insert k S_f, (uE k') ^ ((bZ k').val l)) =
              V4WTDU.T w (fun l => (uE k) ^ ((bZ k).val l)) *
              V4WTDU.T w (fun l => ∏ k' ∈ S_f, (uE k') ^ ((bZ k').val l)) := by
            ext i l
            simp only [V4WTDU.T, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
            split_ifs with hil
            · rw [← Units.val_mul]
              congr 1
              simp only [V4WTDU.ev, Finset.prod_insert hk, mul_zpow, Finset.prod_mul_distrib]
            · rfl
          rw [hmulT, mul_assoc, ih, ← mul_assoc,
            V4WTDU.central_torus_commute_of_eqs n r B E inc S G w D hG hmd (bZ k).val ((hZX_mem _).mp (bZ k).property)
              (uE k) g hg,
            mul_assoc]
      exact hcomm_finset Finset.univ
    have heq_ev_tRel : ∀ m : Fin r → ℤ, (V4WTDU.ev tRelB m).val = ((V4WTDU.ev tRel m).val : B) := by
      intro m
      simp only [V4WTDU.ev, Units.coe_prod]
      change (∏ k : Fin r, (tRelB k ^ m k).val) = L₀.val (∏ k : Fin r, (tRel k ^ m k).val)
      rw [map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀]
      rfl
    -- Show `yMat` satisfies `desc d yMat`
    have hyMat_ds : (∀ i l, IsSeparable F (yMat i l)) ∧
        ∀ g : Γ, (d g).val.val * (Matrix.of fun i l => g (yMat (σ g⁻¹ i) (σ g⁻¹ l))) * (d g).val.inv = yMat := by
      constructor
      · intro i l
        simp only [yMat, V4WTDU.T, Matrix.diagonal_apply]
        split_ifs with hil
        · have hin : (V4WTDU.ev tRelB (w i)).val ∈ L₀ := by
            rw [heq_ev_tRel (w i)]; exact (V4WTDU.ev tRel (w i)).val.property
          have : Algebra.IsSeparable F L₀ := hL₀_gal.to_isSeparable
          exact isSeparable_of_mem_intermediateField L₀ hin
        · exact mem_separableClosure_iff.mp (zero_mem _)
      · intro g
        let γ : L₀ ≃ₐ[F] L₀ := g.restrictNormal L₀
        have hdiag_fix : (Matrix.of fun i l => g (yMat (σ g⁻¹ i) (σ g⁻¹ l))) = yMat := by
          ext i l
          simp only [Matrix.of_apply, yMat, V4WTDU.T, Matrix.diagonal_apply]
          by_cases hil : i = l
          · subst hil
            simp only [↓reduceIte]
            have h12 : cocyc x₁ γ i = cocyc x₂ γ i := by
              rw [hφ2_spec x₁ γ i, hφ2_spec x₂ γ i, hφ12]
            have hγ_diag : Units.map γ.toRingHom.toMonoidHom (V4WTDU.ev tRel (w ((σ_L0 γ)⁻¹ i))) =
                V4WTDU.ev tRel (w i) := by
              have hrel_i : V4WTDU.ev tRel (w i) = diagL0 x₁ i * (diagL0 x₂ i)⁻¹ := by
                simp [diagL0, V4WTDU.ev, tRel, mul_zpow, Finset.prod_mul_distrib,
                  Finset.prod_inv_distrib]
              have hrel_s : V4WTDU.ev tRel (w ((σ_L0 γ)⁻¹ i)) =
                  diagL0 x₁ ((σ_L0 γ)⁻¹ i) * (diagL0 x₂ ((σ_L0 γ)⁻¹ i))⁻¹ := by
                simp [diagL0, V4WTDU.ev, tRel, mul_zpow, Finset.prod_mul_distrib,
                  Finset.prod_inv_distrib]
              rw [hrel_s, hrel_i, map_mul, map_inv]
              have hc1 : Units.map γ.toRingHom.toMonoidHom (diagL0 x₁ ((σ_L0 γ)⁻¹ i)) =
                  cocyc x₁ γ i * diagL0 x₁ i := by simp [cocyc]
              have hc2 : Units.map γ.toRingHom.toMonoidHom (diagL0 x₂ ((σ_L0 γ)⁻¹ i)) =
                  cocyc x₂ γ i * diagL0 x₂ i := by simp [cocyc]
              rw [hc1, hc2, h12]
              simp only [mul_inv_rev]
              -- `L₀ˣ` is commutative
              rw [mul_comm (diagL0 x₂ i)⁻¹ (cocyc x₂ γ i)⁻¹, mul_left_comm, ← mul_assoc,
                inv_mul_cancel_left]
            have hσg : (σ_L0 γ)⁻¹ i = σ g⁻¹ i := by
              rw [show σ_L0 γ = σ g from hσ_L0 g, map_inv]
            rw [hσg] at hγ_diag
            have hval := congrArg (fun u : L₀ˣ => (u.val : B)) hγ_diag
            have hL : g ((V4WTDU.ev tRelB (w (σ g⁻¹ i))).val) =
                ((Units.map γ.toRingHom.toMonoidHom (V4WTDU.ev tRel (w (σ g⁻¹ i)))).val : B) := by
              rw [heq_ev_tRel (w (σ g⁻¹ i))]
              exact (AlgEquiv.restrictNormal_commutes g L₀ (V4WTDU.ev tRel (w (σ g⁻¹ i))).val).symm
            rw [hL, heq_ev_tRel (w i), hval]
          · simp [hil]
        rw [hdiag_fix]
        have hcomm_dg := hyMat_comm_eqs (RingHom.id B) (d g).val ((hG (d g).val).mp (d g).property)
        have hmap_id : (RingHom.id B).mapMatrix yMat = yMat := by ext i l; rfl
        rw [hmap_id] at hcomm_dg
        rw [← hcomm_dg, mul_assoc, (d g).val.val_inv, mul_one]
    -- Lift `yG ∈ G` via `hrat_lift_d` to a rational central element `b : Subgroup.center A`
    obtain ⟨bA, hbA_eq, _⟩ := hrat_lift_d yG hyG_mem (hyG_eq.symm ▸ hyMat_ds)
    have hbA_diag : ∀ v : P, (bA v).val.val = (LB4.inc (V v)).mapMatrix yMat := by
      intro v
      rw [hbA_eq v, hyG_eq]
      have hcomm_jv := hyMat_comm_eqs (LB4.inc (V v)) (j v) (hj v)
      have hm : (Matrix.of fun a c => incV (V v) (yMat a c)) = (LB4.inc (V v)).mapMatrix yMat := rfl
      rw [hm, ← hcomm_jv, mul_assoc, (j v).val_inv, mul_one]
    have hbA_cent : bA ∈ Subgroup.center A := by
      rw [Subgroup.mem_center_iff]
      intro z
      apply DFunLike.ext
      intro v
      apply Subtype.ext
      apply Units.ext
      change (z v).val.val * (bA v).val.val = (bA v).val.val * (z v).val.val
      rw [hbA_diag v]
      exact (hyMat_comm_eqs (LB4.inc (V v)) (z v).val ((hH v (z v).val).mp (z v).property).1).symm
    let b : Subgroup.center A := ⟨bA, hbA_cent⟩
    have hb_rat : rat b.val := ⟨yMat, hyMat_ds, fun v => by
      have h := hbA_eq v
      rw [hyG_eq] at h
      exact h⟩
    -- Show `k := b⁻¹ * (x₁.val.val * x₂.val.val⁻¹)` is integral at EVERY `v : P`!
    let k_el : Subgroup.center A := b⁻¹ * (x₁.val.val * x₂.val.val⁻¹)
    have hk_int : ∀ v : P, k_el.val v ∈ K v := by
      intro v
      rw [heCent_K_iff k_el v]
      have htb : tCent b v = fun l => Units.map ((LB4.inc (V v)).comp L₀.val.toRingHom).toMonoidHom (tRel l) := by
        apply (htCent_uniq b v _ ?_).symm
        change (bA v).val.val = _
        rw [hbA_diag v]
        ext i l
        simp only [yMat, V4WTDU.T, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply]
        split_ifs with hil
        · subst hil
          rw [heq_ev_tRel (w i)]
          change ((LB4.inc (V v)).comp L₀.val.toRingHom) (V4WTDU.ev tRel (w i)).val = _
          simp only [V4WTDU.ev, Units.coe_prod, map_prod, Units.val_zpow_eq_zpow_val, map_zpow₀]
          rfl
        · exact map_zero (LB4.inc (V v))
      have he_eq : eCent b v = eCent (x₁.val.val * x₂.val.val⁻¹) v := by
        ext l
        have h1 : eCent b v l = ordAt h₀ (placeAbove h₀ v (V v) (hV v) 1)
            (Units.map (algebraMap L₀ _).toMonoidHom (tRel l)) := by
          rw [heCent_eq]
          have ht_eq : tCent b v l = Units.map ((LB4.inc (V v)).comp L₀.val.toRingHom).toMonoidHom (tRel l) :=
            congrFun htb l
          have hval : Valued.v (R := Ev (V v)) (incV (V v) (tRel l).val.val) =
              Valued.v (R := Ev (V v)) (tCent b v l).val := by
            rw [ht_eq]; rfl
          exact (ordAtL0_spec h₀ v (V v) (hV v) (tCent b v l) (htCent_L0 b v l) (tRel l) hval).symm
        have h2 : ordAt h₀ (placeAbove h₀ v (V v) (hV v) 1)
            (Units.map (algebraMap L₀ _).toMonoidHom (tRel l)) =
            divisor h₀ (diagonalUnitsEmbedding h₀ (tRel l)) (placeAbove h₀ v (V v) (hV v) 1) := rfl
        have h3 : divisor h₀ (diagonalUnitsEmbedding h₀ (tRel l)) (placeAbove h₀ v (V v) (hV v) 1) =
            divL0_raw (x₁.val.val * x₂.val.val⁻¹) (placeAbove h₀ v (V v) (hV v) 1) l := by
          let w₁ := placeAbove h₀ v (V v) (hV v) 1
          have hmul_emb : diagonalUnitsEmbedding h₀ (tRel l) =
              diagonalUnitsEmbedding h₀ (tB x₁ l) * (diagonalUnitsEmbedding h₀ (tB x₂ l))⁻¹ :=
            (MonoidHom.map_mul (diagonalUnitsEmbedding h₀) (tB x₁ l) (tB x₂ l)⁻¹).trans
              (congrArg (diagonalUnitsEmbedding h₀ (tB x₁ l) * ·)
                (MonoidHom.map_inv (diagonalUnitsEmbedding h₀) (tB x₂ l)))
          have hL : divisor h₀ (diagonalUnitsEmbedding h₀ (tRel l)) w₁ =
              divL0_raw x₁.val.val w₁ l + -divL0_raw x₂.val.val w₁ l := by
            have hd1 : divisor h₀ (diagonalUnitsEmbedding h₀ (tRel l)) =
                divisor h₀ (diagonalUnitsEmbedding h₀ (tB x₁ l)) +
                -divisor h₀ (diagonalUnitsEmbedding h₀ (tB x₂ l)) :=
              (congrArg (divisor h₀) hmul_emb).trans
                ((divisor_mul h₀ (diagonalUnitsEmbedding h₀ (tB x₁ l))
                    (diagonalUnitsEmbedding h₀ (tB x₂ l))⁻¹).trans
                  (congrArg (divisor h₀ (diagonalUnitsEmbedding h₀ (tB x₁ l)) + ·)
                    (divisor_inv h₀ (diagonalUnitsEmbedding h₀ (tB x₂ l)))))
            have hd2 := congrArg (fun D => D w₁) hd1
            exact hd2.trans ((Finsupp.add_apply _ _ w₁).trans
              (congrArg₂ (· + ·) (htB_div x₁ l w₁)
                ((Finsupp.neg_apply _ w₁).trans (congrArg Neg.neg (htB_div x₂ l w₁)))))
          have hR : divL0_raw (x₁.val.val * x₂.val.val⁻¹) w₁ l =
              divL0_raw x₁.val.val w₁ l + -divL0_raw x₂.val.val w₁ l :=
            (congrFun (hdivL0_mul x₁.val.val x₂.val.val⁻¹ w₁) l).trans
              (congrArg (divL0_raw x₁.val.val w₁ l + ·)
                (congrFun (hdivL0_inv x₂.val.val w₁) l))
          exact hL.trans hR.symm
        have h4 : divL0_raw (x₁.val.val * x₂.val.val⁻¹) (placeAbove h₀ v (V v) (hV v) 1) l =
            eCent (x₁.val.val * x₂.val.val⁻¹) v l := by
          have hwell := congrFun (hdivL0_well (x₁.val.val * x₂.val.val⁻¹) v 1) l
          have hR1 : R' (1⁻¹ : L₀ ≃ₐ[F] L₀) = 1 :=
            (congrArg R' inv_one).trans (MonoidHom.map_one R')
          exact hwell.trans
            (congrFun (congrArg (fun f : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) =>
              f (eCent (x₁.val.val * x₂.val.val⁻¹) v)) hR1) l)
        exact h1.trans (h2.trans (h3.trans h4))
      have hke : eCent k_el v = -eCent b v + eCent (x₁.val.val * x₂.val.val⁻¹) v := by
        have h1 := heCent_mul b⁻¹ (x₁.val.val * x₂.val.val⁻¹) v
        have h2 : eCent b v + eCent b⁻¹ v = 0 :=
          (heCent_mul b b⁻¹ v).symm.trans
            ((congrArg (fun u => eCent u v) (mul_inv_cancel b)).trans
              ((heCent_K_iff 1 v).mp (K v).one_mem))
        have h3 : eCent b⁻¹ v = -eCent b v := eq_neg_of_add_eq_zero_right h2
        exact h1.trans (congrArg (· + eCent (x₁.val.val * x₂.val.val⁻¹) v) h3)
      exact (hke.trans (congrArg (fun u => -u + eCent (x₁.val.val * x₂.val.val⁻¹) v) he_eq)).trans
        (neg_add_cancel _)
    exact ⟨b, k_el, hb_rat, hk_int, (mul_inv_cancel_left b (x₁.val.val * x₂.val.val⁻¹)).symm⟩
  -- Step 7c: Apply `exists_finset_coset_reps_two_step` and build compact `T0`!
  have : Finite (L₀ ≃ₐ[F] L₀) := Finite.of_injective (fun e : L₀ ≃ₐ[F] L₀ => e.toAlgHom)
    (fun _ _ h => AlgEquiv.ext (AlgHom.congr_fun h))
  have : Finite k₀ := h₀.1
  obtain ⟨S_reps, hS_reps⟩ := exists_finset_coset_reps_two_step H_cov K1 φ1 hstep1 φ2 hstep2
  let K_Z : Set (Subgroup.center A) := {a : Subgroup.center A | ∀ v : P, a.val v ∈ K v}
  have hKZ_comp : IsCompact K_Z := isCompact_center_integral K hK_comp
  have : Fact (∀ v : P, IsOpen (K v : Set (H v))) := ⟨hK_open⟩
  have : IsTopologicalGroup A := (inferInstance : IsTopologicalGroup (Πʳ v : P, [↥(H v), K v]))
  let T0 : Set (Subgroup.center A) := ⋃ s ∈ S_reps, (fun c : Subgroup.center A => c * s.val) '' K_Z
  have hT0_comp : IsCompact T0 :=
    S_reps.isCompact_biUnion fun s _ => hKZ_comp.image (continuous_id.mul continuous_const)
  have hT0_deg1 : ∀ c ∈ T0, degRaw c.val = 1 := by
    intro c hc
    simp only [T0, Set.mem_iUnion, Set.mem_image] at hc
    obtain ⟨s, _, k, hk, rfl⟩ := hc
    change degRaw (k.val * s.val.val) = 1
    rw [MonoidHom.map_mul degRaw, hdegRaw_K k.val hk, one_mul]
    exact s.property
  refine ⟨T0, hT0_comp, hT0_deg1, ?_⟩
  · intro a ha
    let a0 : Z0 := ⟨a, ha⟩
    obtain ⟨s, hs, h, hh, ha0⟩ := hS_reps a0
    obtain ⟨b, k, hb_rat, hk_int, hh_eq⟩ := hh
    refine ⟨b, k * s.val, hb_rat, ?_, ?_⟩
    · simp only [T0, Set.mem_iUnion, Set.mem_image]
      exact ⟨s, hs, k, hk_int, rfl⟩
    · have hval : a = h.val * s.val := congrArg Subtype.val ha0
      rw [hval, hh_eq, mul_assoc]

/-- Main structural assembly for V4InnerCenterCompactDegreeLattice:
constructs the raw block-determinant degree map degRaw : A →* Multiplicative (Fin d0 → ℤ)
and a compact subset T0 ⊆ {c : Subgroup.center A | degRaw c.val = 1} covering
the degree-zero center modulo rational central points. -/
theorem build_degRaw_and_compact_cover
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
    (_hj_int : ∀ᶠ v in Filter.cofinite, ∀ a b,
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
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    let rat := fun x : A => ∃ y,
      ((∀ i k, IsSeparable F (y i k)) ∧
        ∀ g₁ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
          (d g₁).val.val * (Matrix.of fun i k => g₁ (y (σ g₁⁻¹ i) (σ g₁⁻¹ k))) * (d g₁).val.inv = y) ∧
      ∀ v, (x v).val.val = (j v).val * (Matrix.of fun a b =>
        (↑(WithVal.toVal (V v).valuation (y a b)) : (V v).valuation.Completion)) * (j v).inv
    ∃ (d0 : ℕ) (degRaw : A →* Multiplicative (Fin d0 → ℤ)) (T0 : Set (Subgroup.center A)),
      IsLocallyConstant degRaw ∧
      (∀ b : A, rat b → degRaw b = 1) ∧
      (∀ x : A, (∀ v, x v ∈ K v) → degRaw x = 1) ∧
      IsCompact T0 ∧
      (∀ c ∈ T0, degRaw c.val = 1) ∧
      (∀ a : Subgroup.center A, degRaw a.val = 1 →
        ∃ b c : Subgroup.center A, rat b.val ∧ c ∈ T0 ∧ a = b * c) ∧
      (∀ y : A,
        (∀ v : PlaceF F, ∃ (gv : (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
          (key : Fin n → ℤ),
          (∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (V v).valuation.Completion)
            (V4WTDU.cd gv.val gv.inv) f = 0) ∧
          ∀ i k, key i ≤ key k → (gv.inv * (y v).val.val * gv.val) i k = if i = k then 1 else 0) →
        degRaw y = 1) ∧
      (∀ v : PlaceF F, ∃ c_v : Fin d0 → Fin r → ℤ,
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
                ∑ k : Fin r, c_v α k * e k) := by
  intro A rat
  obtain ⟨deg⟩ := exists_degRawData p n r F S w D G d V σ hn hG hmd ho hstab hl hsep hact hV j H K
    hj _hj_int hH hK
  obtain ⟨cd⟩ := exists_centerDivData p n r F S w D G d V σ hn hG hmd ho hstab hl hsep hact hV j H K
    hj _hj_int hH hK deg
  obtain ⟨T0, hT0_comp, hT0_deg1, hT0_cov⟩ := exists_compact_cover_of_centerDivData p n r F S w D G d V σ
    hn hG hmd ho hstab hl hsep hact hV j H K hj _hj_int hH hK deg cd
  exact ⟨deg.d0, deg.degRaw, T0, deg.hdegRaw_loc, deg.hdegRaw_rat, deg.hdegRaw_K,
    hT0_comp, hT0_deg1, hT0_cov, deg.hdegRaw_unip, deg.hdegRaw_linear⟩

end CenterCover

end
end V4ICCDL
