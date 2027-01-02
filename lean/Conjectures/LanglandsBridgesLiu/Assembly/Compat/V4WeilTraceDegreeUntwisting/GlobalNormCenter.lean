-- Adapted from community proof Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting.GlobalNormCenter.
-- Source revision da4c652d57551e422ac6a4b3a34e0672214c5ec9, original SHA256 df15a1caf97d3aa97c8ed00b1f4771174b97298a4fb35718e9702c41ef225a87.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.GlobalNormCenterBase

namespace V4WTDU
namespace GlobalNormCenter
noncomputable section

open Filter Topology
open scoped BigOperators Classical


/-! ### Section 5: Global norm homomorphism family on `Z_X` -/

section NormFamily

private lemma unit_zpow_mem_valSubring {E : Type*} [Field E]
    (O : ValuationSubring E) (x : Eˣ) (hx : x.val ∈ O ∧ x.inv ∈ O) (k₁ : ℤ) :
    (x ^ k₁).val ∈ O ∧ (x ^ k₁).inv ∈ O := by
  cases k₁ with
  | ofNat k₁ =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    refine ⟨pow_mem hx.1 k₁, ?_⟩
    change ((x ^ k₁)⁻¹).val ∈ O
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    exact pow_mem hx.2 k₁
  | negSucc k₁ =>
    simp only [zpow_negSucc]
    refine ⟨?_, ?_⟩
    · change ((x ^ (k₁ + 1))⁻¹).val ∈ O
      rw [← inv_pow, Units.val_pow_eq_pow_val]
      exact pow_mem hx.2 _
    · change (x ^ (k₁ + 1)).val ∈ O
      rw [Units.val_pow_eq_pow_val]
      exact pow_mem hx.1 _

private lemma unit_prod_mem_valSubring {E ι' : Type*} [Field E]
    (O : ValuationSubring E) (S' : Finset ι') (f : ι' → Eˣ)
    (hf : ∀ i ∈ S', (f i).val ∈ O ∧ (f i).inv ∈ O) :
    (∏ i ∈ S', f i).val ∈ O ∧ (∏ i ∈ S', f i).inv ∈ O := by
  induction S' using Finset.induction_on with
  | empty => simp [O.one_mem]
  | @insert a S' ha ih =>
    rw [Finset.prod_insert ha, Units.val_mul]
    have h1 := hf a (Finset.mem_insert_self a S')
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨mul_mem h1.1 h2.1, ?_⟩
    change ((f a * ∏ i ∈ S', f i)⁻¹).val ∈ O
    rw [mul_inv, Units.val_mul]
    exact mul_mem h1.2 h2.2

private lemma unitT_mem_valSubring {n r : ℕ} {E : Type} [Field E]
    (O : ValuationSubring E) (w : Fin n → Fin r → ℤ) (c : Fin r → Eˣ)
    (hc : ∀ j₁, (c j₁).val ∈ O ∧ (c j₁).inv ∈ O) :
    ∀ i₁ j₁, (TcV.unitT w c).val i₁ j₁ ∈ O ∧ (TcV.unitT w c).inv i₁ j₁ ∈ O := by
  intro i₁ j₁
  simp only [TcV.unitT, Matrix.diagonal_apply]
  split_ifs with h
  · exact unit_prod_mem_valSubring O Finset.univ _ (fun k₁ _ => unit_zpow_mem_valSubring O _ (hc k₁) _)
  · exact ⟨O.zero_mem, O.zero_mem⟩

set_option maxHeartbeats 1600000 in
/-- Constructs the family of adelic norm homomorphisms `NormHom e : (FunctionFieldAdeleRing k₀ L₀)ˣ →* A`
for `e ∈ Z_X` (`∀ d₀ ∈ D, pr d₀.1 e = 0`), together with rationality on principal ideles,
integrality on `integralUnits`, additivity, `R`-invariance on a fiber-uniform idele, and
evaluation on a single-place unramified idele. -/
lemma build_norm_hom_family
    (p n r : ℕ) [hp : Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (L₀ : IntermediateField F (BF F)) [FiniteDimensional F L₀] [IsGalois F L₀]
    (k₀ : Type) [Field k₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
    (h₀ : LB4Liuxiv.IsGlobalFunctionField k₀ L₀)
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) (BF F))ˣ)
    (d : GalF' F → G)
    (V : PlaceF F → ValuationSubring (BF F))
    (σ : GalF' F →* Equiv.Perm (Fin n))
    (j : ∀ v, (Matrix (Fin n) (Fin n) (Ev (V v)))ˣ)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (Ev (V v)))ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (R : GalF' F →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)))
    (R' : (L₀ ≃ₐ[F] L₀) →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)))
    (hR : ∀ g i e, TcV.pair (w (σ g i)) (R g e) = TcV.pair (w i) e)
    (hR' : ∀ g : GalF' F, R' (g.restrictNormal L₀) = R g)
    (hR_Z : ∀ (g : GalF' F) (e : Fin r → ℤ),
      (∀ d₀ ∈ D, TcV.pair d₀.1 e = 0) → ∀ d₀ ∈ D, TcV.pair d₀.1 (R g e) = 0)
    (hG_eqs : ∀ g : (Matrix (Fin n) (Fin n) (BF F))ˣ, g ∈ G ↔ TcV.Eqs S g)
    (h_tor_G : ∀ t : Fin r → (BF F)ˣ, ∃ g ∈ G, g.val = TcV.T w t)
    (h_V : ∀ v, (V v).comap (algebraMap F (BF F)) = v.val)
    (h_j_eqs : ∀ v, TcV.Eqs S (j v))
    (h_H : ∀ v g, g ∈ H v ↔ TcV.Eqs S g ∧ (j v).inv * g.val * (j v).val ∈
      closure {a : Matrix (Fin n) (Fin n) (Ev (V v)) | ∃ b,
        ((∀ i₁ j₁, IsSeparable F (b i₁ j₁)) ∧
          ∀ g₁ : GalF' F, (d g₁).val.val * (Matrix.of fun i₁ j₁ =>
            g₁ (b (σ g₁⁻¹ i₁) (σ g₁⁻¹ j₁))) * (d g₁).val.inv = b) ∧
        ∀ i₁ j₁, a i₁ j₁ = incV (V v) (b i₁ j₁)})
    (h_K : ∀ v, ∀ g : H v, g ∈ K v ↔ ∀ a b, g.val.val a b ∈ Ov (V v) ∧ g.val.inv a b ∈ Ov (V v))
    (h_center_G :
      (∀ e : Fin r → ℤ, (∀ d₀ ∈ D, TcV.pair d₀.1 e = 0) →
        ∀ (v : PlaceF F) (s : (Ev (V v))ˣ) (g : (Matrix (Fin n) (Fin n) (Ev (V v)))ˣ),
          TcV.Eqs S g →
          TcV.T w (fun j₁ => s ^ e j₁) * g.val = g.val * TcV.T w (fun j₁ => s ^ e j₁)) ∧
      (∀ e : Fin r → ℤ, (∀ d₀ ∈ D, TcV.pair d₀.1 e = 0) →
        ∀ (s : (BF F)ˣ) (g : (Matrix (Fin n) (Fin n) (BF F))ˣ), g ∈ G →
          TcV.T w (fun j₁ => s ^ e j₁) * g.val = g.val * TcV.T w (fun j₁ => s ^ e j₁))) :
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    let Z_X := {e : Fin r → ℤ // ∀ d₀ ∈ D, TcV.pair d₀.1 e = 0}
    ∃ (NormHom : Z_X → ((LB4Liuxiv.FunctionFieldAdeleRing k₀ L₀)ˣ →* A))
      (α₀ : (LB4Liuxiv.FunctionFieldAdeleRing k₀ L₀)ˣ),
      0 < LB4Liuxiv.FunctionFieldIdeleDegree.degree h₀ α₀ ∧
      (∀ e (a : L₀ˣ), ∃ y,
        ((∀ i₁ j₁, IsSeparable F (y i₁ j₁)) ∧
          ∀ g₁ : GalF' F, (d g₁).val.val * (Matrix.of fun i₁ j₁ =>
            g₁ (y (σ g₁⁻¹ i₁) (σ g₁⁻¹ j₁))) * (d g₁).val.inv = y) ∧
        ∀ v, (NormHom e (LB4Liuxiv.diagonalUnitsEmbedding h₀ a) v).val.val =
          (j v).val * (Matrix.of fun a₁ b₁ => incV (V v) (y a₁ b₁)) * (j v).inv) ∧
      (∀ e α, α ∈ LB4Liuxiv.FunctionFieldIdeleTopology.integralUnits k₀ L₀ →
        ∀ v, NormHom e α v ∈ K v) ∧
      (∀ (e₁ e₂ e₁₂ : Z_X), e₁₂.val = e₁.val + e₂.val →
        NormHom e₁₂ α₀ = NormHom e₁ α₀ * NormHom e₂ α₀) ∧
      (∀ (e₀ : Z_X), e₀.val = 0 → NormHom e₀ α₀ = 1) ∧
      (∀ (g : GalF' F) (e e' : Z_X), e'.val = R g e.val →
        NormHom e' α₀ = NormHom e α₀) ∧
      (∀ (e : Z_X) (v : PlaceF F) (π : v.val) (hπ : π.val ≠ 0) (b_z : H v),
        (∀ γ ∈ TorD.dGal L₀ (V v), R' γ e.val = e.val) →
        b_z.val.val = Matrix.diagonal (fun i => (incV (V v) (algebraMap F (BF F) π.val)) ^ TcV.pair (w i) e.val) →
        let w₀ := placeAbove h₀ v (V v) (h_V v) 1
        let t_loc : w₀.localFieldˣ :=
          Units.map (algebraMap L₀ w₀.localField).toMonoidHom
            (Units.map (algebraMap F L₀).toMonoidHom (Units.mk0 π.val hπ))
        let α_v : (LB4Liuxiv.FunctionFieldAdeleRing k₀ L₀)ˣ :=
          (LB4Liuxiv.ideleGroupEquiv k₀ L₀).symm
            (RestrictedProduct.mulSingle (fun w_p => LB4Liuxiv.FunctionFieldIdeleTopology.localUnits w_p) w₀ t_loc)
        NormHom e α_v = (RestrictedProduct.mulSingle K v b_z) ^ Nat.card (TorD.dGal L₀ (V v))) := by
  intro A Z_X
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  have : CharP (BF F) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap F (BF F)) p hp.out.ne_zero
  have hR'_Z (γ : L₀ ≃ₐ[F] L₀) (e : Z_X) : ∀ d₀ ∈ D, TcV.pair d₀.1 (R' γ e.val) = 0 := by
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (BF F) γ
    change ∀ d₀ ∈ D, TcV.pair d₀.1 (R' (g.restrictNormal L₀) e.val) = 0
    rw [hR' g]
    exact hR_Z g e.val e.property
  let wPlace (v : PlaceF F) (γ : L₀ ≃ₐ[F] L₀) := placeAbove h₀ v (V v) (h_V v) γ
  choose ι_loc hι_cont hι_alg hι_int using
    fun (v : PlaceF F) (γ : L₀ ≃ₐ[F] L₀) => exists_localEmbed h₀ v (V v) (h_V v) γ
  let ιu (v : PlaceF F) (γ : L₀ ≃ₐ[F] L₀) : (wPlace v γ).localFieldˣ →* (Ev (V v))ˣ :=
    Units.map (ι_loc v γ).toMonoidHom
  let normCoord (e : Z_X) (v : PlaceF F) (α : (LB4Liuxiv.FunctionFieldAdeleRing k₀ L₀)ˣ) (j₁ : Fin r) :
      (Ev (V v))ˣ :=
    ∏ γ : L₀ ≃ₐ[F] L₀, (ιu v γ (LB4Liuxiv.ideleGroupEquiv k₀ L₀ α (wPlace v γ))) ^ (R' γ e.val j₁)
  let normMat (e : Z_X) (v : PlaceF F) (α : (LB4Liuxiv.FunctionFieldAdeleRing k₀ L₀)ˣ) :
      (Matrix (Fin n) (Fin n) (Ev (V v)))ˣ :=
    TcV.unitT w (normCoord e v α)
  let normRat (e : Z_X) (a : L₀ˣ) : Matrix (Fin n) (Fin n) (BF F) :=
    TcV.T w (fun j₁ => ∏ γ : L₀ ≃ₐ[F] L₀,
      (Units.map (L₀.val.toRingHom.comp γ.toRingHom).toMonoidHom a) ^ (R' γ e.val j₁))
  have hnormRat_ds (e : Z_X) (a : L₀ˣ) :
      (∀ i₁ j₁, IsSeparable F (normRat e a i₁ j₁)) ∧
      ∀ g : GalF' F, (d g).val.val * (Matrix.of fun i₁ j₁ =>
        g (normRat e a (σ g⁻¹ i₁) (σ g⁻¹ j₁))) * (d g).val.inv = normRat e a := by
    constructor
    · intro i₁ j₁
      simp only [normRat, TcV.T, Matrix.diagonal_apply]
      split_ifs with h
      · let xL : L₀ := ∏ k₁ : Fin r, (∏ γ : L₀ ≃ₐ[F] L₀, (γ a.val) ^ (R' γ e.val k₁)) ^ (w i₁ k₁)
        have hxL_eq : (xL : BF F) = (TcV.ev (fun j₁ => ∏ γ : L₀ ≃ₐ[F] L₀,
            (Units.map (L₀.val.toRingHom.comp γ.toRingHom).toMonoidHom a) ^ (R' γ e.val j₁)) (w i₁)).val := by
          change L₀.val xL = _
          simp only [xL, TcV.ev, map_prod, map_zpow₀, Units.coe_prod, Units.val_zpow_eq_zpow_val]
          rfl
        rw [← hxL_eq]
        exact (Algebra.IsSeparable.isSeparable F xL).map L₀.val L₀.val.injective
      · exact mem_separableClosure_iff.mp (zero_mem _)
    · intro g
      have huntw : (Matrix.of fun i₁ j₁ => g (normRat e a (σ g⁻¹ i₁) (σ g⁻¹ j₁))) = normRat e a := by
        ext i₁ j₁
        rw [Matrix.of_apply]
        simp only [normRat, TcV.T, Matrix.diagonal_apply]
        by_cases hij : i₁ = j₁
        · subst hij
          simp only [↓reduceIte, TcV.ev, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀]
          have hunit_eq :
              (∏ k₁ : Fin r, (∏ γ : L₀ ≃ₐ[F] L₀,
                (Units.map (g.toRingHom.comp (L₀.val.toRingHom.comp γ.toRingHom)).toMonoidHom a) ^
                  (R' γ e.val k₁)) ^ w (σ g⁻¹ i₁) k₁) =
              ∏ k₁ : Fin r, (∏ γ : L₀ ≃ₐ[F] L₀,
                (Units.map (L₀.val.toRingHom.comp γ.toRingHom).toMonoidHom a) ^
                  (R' γ e.val k₁)) ^ w i₁ k₁ := by
            have hswap_u (f : (L₀ ≃ₐ[F] L₀) → (BF F)ˣ) (vec : Fin r → ℤ) :
                (∏ k₁ : Fin r, (∏ γ : L₀ ≃ₐ[F] L₀, f γ ^ (R' γ e.val k₁)) ^ vec k₁) =
                  ∏ γ : L₀ ≃ₐ[F] L₀, f γ ^ TcV.pair vec (R' γ e.val) := by
              simp_rw [← Finset.prod_zpow, ← zpow_mul]
              rw [Finset.prod_comm]
              refine Finset.prod_congr rfl fun γ _ => ?_
              rw [TcV.powers]
              congr 1
              exact Finset.sum_congr rfl fun k₁ _ => mul_comm _ _
            rw [hswap_u, hswap_u]
            refine Fintype.prod_equiv (Equiv.mulLeft (g.restrictNormal L₀)) _ _ fun γ => ?_
            have hbase : Units.map (g.toRingHom.comp (L₀.val.toRingHom.comp γ.toRingHom)).toMonoidHom a =
                Units.map (L₀.val.toRingHom.comp (g.restrictNormal L₀ * γ).toRingHom).toMonoidHom a := by
              apply Units.ext
              change g (γ a.val : BF F) = ((g.restrictNormal L₀ * γ) a.val : BF F)
              rw [AlgEquiv.mul_apply, AlgEquiv.restrictNormal_apply]
            have hexp : TcV.pair (w (σ g⁻¹ i₁)) (R' γ e.val) =
                TcV.pair (w i₁) (R' (g.restrictNormal L₀ * γ) e.val) := by
              have h1 := hR g (σ g⁻¹ i₁) (R' γ e.val)
              have h2 : σ g (σ g⁻¹ i₁) = i₁ := by
                rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
              rw [h2] at h1
              rw [← h1, map_mul, hR' g]
              rfl
            rw [hbase, hexp]
            rfl
          have hval_eq := congrArg Units.val hunit_eq
          simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val] at hval_eq
          exact hval_eq
        · have hne : σ g⁻¹ i₁ ≠ σ g⁻¹ j₁ := (σ g⁻¹).injective.ne hij
          simp only [hne, hij, ↓reduceIte, map_zero]
      rw [huntw]
      have hcomm_dg : normRat e a * (d g).val.val = (d g).val.val * normRat e a :=
        unitT_prod_comm (fun e' he' s => h_center_G.2 e' he' s (d g).val (d g).property)
          Finset.univ
          (fun γ => Units.map (L₀.val.toRingHom.comp γ.toRingHom).toMonoidHom a)
          (fun γ => R' γ e.val)
          (fun γ _ => hR'_Z γ e)
      rw [← hcomm_dg, Matrix.mul_assoc, (d g).val.val_inv, Matrix.mul_one]
  have hnormMat_mem_H (e : Z_X) (v : PlaceF F) (α : (LB4Liuxiv.FunctionFieldAdeleRing k₀ L₀)ˣ) :
      normMat e v α ∈ H v := by
    have : CharP (Ev (V v)) p :=
      CharP.of_ringHom_of_ne_zero (LB4.incl (V v)) p hp.out.ne_zero
    rw [h_H v]
    refine ⟨eqs_unitT hG_eqs h_tor_G (normCoord e v α), ?_⟩
    have hcomm_j : (normMat e v α).val * (j v).val = (j v).val * (normMat e v α).val :=
      unitT_prod_comm (fun e' he' s => h_center_G.1 e' he' v s (j v) (h_j_eqs v))
        Finset.univ
        (fun γ => ιu v γ (LB4Liuxiv.ideleGroupEquiv k₀ L₀ α (wPlace v γ)))
        (fun γ => R' γ e.val)
        (fun γ _ => hR'_Z γ e)
    have hconj : (j v).inv * (normMat e v α).val * (j v).val = (normMat e v α).val := by
      rw [Matrix.mul_assoc, hcomm_j, ← Matrix.mul_assoc, (j v).inv_val, Matrix.one_mul]
    rw [hconj]
    let S_v : Finset (LB4Liuxiv.GlobalFunctionFieldPlace k₀ L₀) :=
      Finset.univ.image (fun γ : L₀ ≃ₐ[F] L₀ => wPlace v γ)
    let P_v : ↥S_v → LB4Liuxiv.GlobalFunctionFieldPlace k₀ L₀ := Subtype.val
    let Φ_v : (∀ w_p : ↥S_v, w_p.val.localFieldˣ) → Matrix (Fin n) (Fin n) (Ev (V v)) := fun β =>
      (TcV.unitT w (fun j₁ => ∏ γ : L₀ ≃ₐ[F] L₀,
        (ιu v γ (β ⟨wPlace v γ, Finset.mem_image_of_mem _ (Finset.mem_univ γ)⟩)) ^ (R' γ e.val j₁))).val
    have hΦ_cont : Continuous Φ_v := by
      have hιu_cont (γ : L₀ ≃ₐ[F] L₀) : Continuous (ιu v γ) := by
        rw [Units.continuous_iff]
        exact ⟨(hι_cont v γ).comp Units.continuous_val,
          (hι_cont v γ).comp Units.continuous_coe_inv⟩
      have hcoord_cont (j₁ : Fin r) : Continuous fun β : ∀ w_p : ↥S_v, w_p.val.localFieldˣ =>
          ∏ γ : L₀ ≃ₐ[F] L₀,
            (ιu v γ (β ⟨wPlace v γ, Finset.mem_image_of_mem _ (Finset.mem_univ γ)⟩)) ^ (R' γ e.val j₁) := by
        refine continuous_finsetProd _ fun γ _ => ?_
        let idx : ↥S_v := ⟨wPlace v γ, Finset.mem_image_of_mem _ (Finset.mem_univ γ)⟩
        exact ((hιu_cont γ).comp (continuous_apply idx)).zpow _
      have hdiag_cont (i₁ : Fin n) : Continuous fun β : ∀ w_p : ↥S_v, w_p.val.localFieldˣ =>
          (TcV.ev (fun j₁ => ∏ γ : L₀ ≃ₐ[F] L₀,
            (ιu v γ (β ⟨wPlace v γ, Finset.mem_image_of_mem _ (Finset.mem_univ γ)⟩)) ^ (R' γ e.val j₁)) (w i₁)).val := by
        refine Units.continuous_val.comp (continuous_finsetProd _ fun j₁ _ => ?_)
        exact (hcoord_cont j₁).zpow _
      exact (continuous_pi hdiag_cont).matrix_diagonal
    let β₀ : ∀ w_p : ↥S_v, w_p.val.localFieldˣ := fun w_p =>
      LB4Liuxiv.ideleGroupEquiv k₀ L₀ α w_p.val
    have hβ₀_mem : β₀ ∈ closure (Set.range (LB4Liuxiv.FunctionFieldWeakApproximation.diagonalUnits P_v)) :=
      LB4Liuxiv.FunctionFieldWeakApproximation.dense_diagonalUnits P_v h₀ Subtype.val_injective β₀
    have hΦ_β₀ : Φ_v β₀ = (normMat e v α).val := rfl
    rw [← hΦ_β₀]
    refine map_mem_closure hΦ_cont hβ₀_mem ?_
    rintro _ ⟨a, rfl⟩
    refine ⟨normRat e a, hnormRat_ds e a, fun i₁ j₁ => ?_⟩
    simp only [Φ_v, normRat, TcV.unitT, TcV.T, Matrix.diagonal_apply]
    split_ifs with h
    · change _ = LB4.inc (V v) _
      simp only [TcV.ev, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀]
      refine Finset.prod_congr rfl fun k₁ _ => congrArg (· ^ w i₁ k₁) ?_
      refine Finset.prod_congr rfl fun γ _ => congrArg (· ^ R' γ e.val k₁) ?_
      exact hι_alg v γ a.val
    · exact (map_zero (LB4.inc (V v))).symm
  have hnormMat_mem_K (e : Z_X) (v : PlaceF F) (α : (LB4Liuxiv.FunctionFieldAdeleRing k₀ L₀)ˣ)
      (hint : ∀ γ : L₀ ≃ₐ[F] L₀,
        LB4Liuxiv.ideleGroupEquiv k₀ L₀ α (wPlace v γ) ∈ LB4Liuxiv.FunctionFieldIdeleTopology.localUnits (wPlace v γ)) :
      (⟨normMat e v α, hnormMat_mem_H e v α⟩ : H v) ∈ K v := by
    rw [h_K v]
    refine unitT_mem_valSubring (Ov (V v)) w (normCoord e v α) fun j₁ => ?_
    let f : (L₀ ≃ₐ[F] L₀) → (Ev (V v))ˣ :=
      fun γ => (ιu v γ (LB4Liuxiv.ideleGroupEquiv k₀ L₀ α (wPlace v γ))) ^ (R' γ e.val j₁)
    change (∏ γ : L₀ ≃ₐ[F] L₀, f γ).val ∈ Ov (V v) ∧ (∏ γ : L₀ ≃ₐ[F] L₀, f γ).inv ∈ Ov (V v)
    refine unit_prod_mem_valSubring (Ov (V v)) Finset.univ f fun γ _ => ?_
    let uγ : (wPlace v γ).localFieldˣ := LB4Liuxiv.ideleGroupEquiv k₀ L₀ α (wPlace v γ)
    have hγ1 : uγ.val ∈ (wPlace v γ).localIntegers := (hint γ).1
    have hγ2 : uγ.inv ∈ (wPlace v γ).localIntegers := (hint γ).2
    have hι1 : (ιu v γ uγ).val ∈ Ov (V v) := hι_int v γ uγ.val hγ1
    have hι2 : (ιu v γ uγ).inv ∈ Ov (V v) := hι_int v γ uγ.inv hγ2
    exact unit_zpow_mem_valSubring (Ov (V v)) (ιu v γ uγ) ⟨hι1, hι2⟩ (R' γ e.val j₁)
  let NormHom (e : Z_X) : (LB4Liuxiv.FunctionFieldAdeleRing k₀ L₀)ˣ →* A :=
    { toFun := fun α =>
        ⟨fun v => ⟨normMat e v α, hnormMat_mem_H e v α⟩, by
          have hfin_L : {w_p : LB4Liuxiv.GlobalFunctionFieldPlace k₀ L₀ |
              LB4Liuxiv.ideleGroupEquiv k₀ L₀ α w_p ∉ LB4Liuxiv.FunctionFieldIdeleTopology.localUnits w_p}.Finite :=
            Filter.eventually_cofinite.mp (LB4Liuxiv.ideleGroupEquiv k₀ L₀ α).2
          rw [Filter.eventually_cofinite]
          let badF : Set (ValuationSubring F) :=
            (fun w_p : LB4Liuxiv.GlobalFunctionFieldPlace k₀ L₀ =>
              w_p.valSubring.comap (algebraMap F L₀)) ''
              {w_p | LB4Liuxiv.ideleGroupEquiv k₀ L₀ α w_p ∉ LB4Liuxiv.FunctionFieldIdeleTopology.localUnits w_p}
          have hbadF_fin : badF.Finite := hfin_L.image _
          apply (hbadF_fin.preimage Subtype.val_injective.injOn).subset
          intro v hv
          by_contra hnot
          apply hv
          apply hnormMat_mem_K e v α
          intro γ
          by_contra hnot_u
          apply hnot
          exact ⟨wPlace v γ, hnot_u, placeAbove_comap h₀ v (V v) (h_V v) γ⟩⟩
      map_one' := by
        apply RestrictedProduct.ext; intro v; apply Subtype.ext; apply Units.ext
        change (normMat e v 1).val = 1
        have h1 : normCoord e v 1 = 1 := by
          funext j₁
          simp only [normCoord, map_one, RestrictedProduct.one_apply, one_zpow,
            Finset.prod_const_one, Pi.one_apply]
        simp only [normMat, h1, unitT_one, Units.val_one]
      map_mul' := fun α β => by
        apply RestrictedProduct.ext; intro v; apply Subtype.ext
        change normMat e v (α * β) = normMat e v α * normMat e v β
        have hmul : normCoord e v (α * β) = normCoord e v α * normCoord e v β := by
          funext j₁
          simp only [normCoord, map_mul, RestrictedProduct.mul_apply, mul_zpow,
            Finset.prod_mul_distrib, Pi.mul_apply]
        simp only [normMat, hmul, unitT_mul] }
  -- Build fiber-uniform idele `α₀` above a place `v₀ : PlaceF F`.
  obtain ⟨kF, _, _, _, hF, _, _, _⟩ := mk_global_function_field p F F
  obtain ⟨wF⟩ := LB4Liuxiv.nonempty_place hF
  let v₀ : PlaceF F := ⟨wF.valSubring, LB4Liuxiv.isDiscreteValuationRing wF hF⟩
  have hv₀_dvr : IsDiscreteValuationRing v₀.val := v₀.property
  obtain ⟨π₀, hπ₀_irr⟩ := IsDiscreteValuationRing.exists_irreducible v₀.val
  have hπ₀_ne : π₀.val ≠ 0 := fun e => hπ₀_irr.ne_zero (Subtype.ext e)
  let fiber₀ : Finset (LB4Liuxiv.GlobalFunctionFieldPlace k₀ L₀) :=
    Finset.univ.image (fun γ : L₀ ≃ₐ[F] L₀ => wPlace v₀ γ)
  let α₀ : (LB4Liuxiv.FunctionFieldAdeleRing k₀ L₀)ˣ :=
    (LB4Liuxiv.ideleGroupEquiv k₀ L₀).symm
      ⟨fun w_p => if w_p ∈ fiber₀ then
          Units.map (algebraMap L₀ w_p.localField).toMonoidHom
            (Units.map (algebraMap F L₀).toMonoidHom (Units.mk0 π₀.val hπ₀_ne))
        else 1, by
        rw [Filter.eventually_cofinite]
        apply fiber₀.finite_toSet.subset
        intro w_p hw
        by_contra hnot
        apply hw
        change (if w_p ∈ fiber₀ then _ else 1) ∈ LB4Liuxiv.FunctionFieldIdeleTopology.localUnits w_p
        rw [if_neg (by simpa using hnot)]
        exact (LB4Liuxiv.FunctionFieldIdeleTopology.localUnits w_p).one_mem⟩
  have hα₀_apply (w_p : LB4Liuxiv.GlobalFunctionFieldPlace k₀ L₀) :
      LB4Liuxiv.ideleGroupEquiv k₀ L₀ α₀ w_p =
        if w_p ∈ fiber₀ then
          Units.map (algebraMap L₀ w_p.localField).toMonoidHom
            (Units.map (algebraMap F L₀).toMonoidHom (Units.mk0 π₀.val hπ₀_ne))
        else 1 := by
    unfold α₀; erw [MulEquiv.apply_symm_apply]; rfl
  have hdeg_α₀_pos : 0 < LB4Liuxiv.FunctionFieldIdeleDegree.degree h₀ α₀ := by
    rw [LB4Liuxiv.FunctionFieldIdeleDegree.degree_eq_sum]
    have hord_pos (w_p : LB4Liuxiv.GlobalFunctionFieldPlace k₀ L₀) (hw : w_p ∈ fiber₀) :
        0 < LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt h₀ w_p (LB4Liuxiv.ideleGroupEquiv k₀ L₀ α₀ w_p) := by
      rw [hα₀_apply, if_pos hw, LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt_pos_iff]
      change Valued.v (algebraMap L₀ w_p.localField (algebraMap F L₀ π₀.val)) < 1
      rw [w_p.valuation_algebraMap]
      obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hw
      have hπ₀_lt : v₀.val.valuation π₀.val < 1 :=
        (v₀.val.valuation_lt_one_iff π₀).mp hπ₀_irr.not_isUnit
      have hinv_not : (algebraMap F L₀ π₀.val)⁻¹ ∉ (wPlace v₀ γ).valSubring := by
        intro hm
        have hcomap := placeAbove_comap h₀ v₀ (V v₀) (h_V v₀) γ
        have hm' : π₀.val⁻¹ ∈ (wPlace v₀ γ).valSubring.comap (algebraMap F L₀) := by
          change algebraMap F L₀ π₀.val⁻¹ ∈ (wPlace v₀ γ).valSubring
          rwa [map_inv₀]
        rw [hcomap] at hm'
        have hle := (v₀.val.valuation_le_one_iff _).mpr hm'
        rw [map_inv₀, inv_le_one₀ (by simp [pos_iff_ne_zero, hπ₀_ne])] at hle
        exact not_lt_of_ge hle hπ₀_lt
      exact (wPlace v₀ γ).valSubring.mem_nonunits_iff.mp
        ((wPlace v₀ γ).valSubring.mem_nonunits_iff_or.mpr (Or.inr hinv_not))
    have hsupp : (LB4Liuxiv.FunctionFieldIdeleDivisor.divisor h₀ α₀).support = fiber₀ := by
      ext w_p
      rw [Finsupp.mem_support_iff, LB4Liuxiv.FunctionFieldIdeleDivisor.divisor_apply]
      by_cases hw : w_p ∈ fiber₀
      · simp [hw, (hord_pos w_p hw).ne']
      · simp [hw, hα₀_apply, LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt_one]
    rw [hsupp]
    refine Finset.sum_pos (fun w_p hw => ?_) ⟨wPlace v₀ 1, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩
    exact mul_pos (Nat.cast_pos.mpr (LB4Liuxiv.degree_pos w_p h₀)) (hord_pos w_p hw)
  refine ⟨NormHom, α₀, hdeg_α₀_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e a
    refine ⟨normRat e a, hnormRat_ds e a, fun v => ?_⟩
    have hmat_eq : (Matrix.of fun a₁ b₁ => incV (V v) (normRat e a a₁ b₁)) =
        (normMat e v (LB4Liuxiv.diagonalUnitsEmbedding h₀ a)).val := by
      ext i₁ j₁
      rw [Matrix.of_apply]
      simp only [normRat, normMat, TcV.unitT, TcV.T, Matrix.diagonal_apply]
      split_ifs with h
      · change LB4.inc (V v) _ = _
        simp only [normCoord, TcV.ev, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀]
        refine Finset.prod_congr rfl fun k₁ _ => congrArg (· ^ w i₁ k₁) ?_
        refine Finset.prod_congr rfl fun γ _ => congrArg (· ^ R' γ e.val k₁) ?_
        exact (hι_alg v γ a.val).symm
      · exact map_zero (LB4.inc (V v))
    rw [hmat_eq]
    have hcomm_j : (normMat e v (LB4Liuxiv.diagonalUnitsEmbedding h₀ a)).val * (j v).val =
        (j v).val * (normMat e v (LB4Liuxiv.diagonalUnitsEmbedding h₀ a)).val :=
      unitT_prod_comm (fun e' he' s => h_center_G.1 e' he' v s (j v) (h_j_eqs v))
        Finset.univ _ (fun γ => R' γ e.val) (fun γ _ => hR'_Z γ e)
    rw [← hcomm_j, Matrix.mul_assoc, (j v).val_inv, Matrix.mul_one]
    rfl
  · intro e α hα v
    apply hnormMat_mem_K e v α
    intro γ
    exact (LB4Liuxiv.RestrictedProductLevelSplit.mem_fullLevel
      LB4Liuxiv.FunctionFieldIdeleTopology.localUnits).mp hα (wPlace v γ)
  · intro e₁ e₂ e₁₂ he₁₂
    apply RestrictedProduct.ext; intro v; apply Subtype.ext
    change normMat e₁₂ v α₀ = normMat e₁ v α₀ * normMat e₂ v α₀
    have hcoord : normCoord e₁₂ v α₀ = normCoord e₁ v α₀ * normCoord e₂ v α₀ := by
      funext j₁
      simp only [normCoord, he₁₂, map_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Pi.mul_apply]
    simp only [normMat, hcoord, unitT_mul]
  · intro e₀ he₀
    apply RestrictedProduct.ext; intro v; apply Subtype.ext; apply Units.ext
    change (normMat e₀ v α₀).val = 1
    have hcoord : normCoord e₀ v α₀ = 1 := by
      funext j₁; simp [normCoord, he₀]
    simp [normMat, hcoord, unitT_one]
  · intro g e e' he'
    apply RestrictedProduct.ext; intro v; apply Subtype.ext
    change TcV.unitT w (normCoord e' v α₀) = TcV.unitT w (normCoord e v α₀)
    congr 1; funext j₁
    simp only [normCoord, he']
    by_cases hv : v = v₀
    · subst hv
      have hι_const (γ : L₀ ≃ₐ[F] L₀) :
          ιu v₀ γ (LB4Liuxiv.ideleGroupEquiv k₀ L₀ α₀ (wPlace v₀ γ)) =
            Units.map (LB4.incl (V v₀)).toMonoidHom (Units.mk0 π₀.val hπ₀_ne) := by
        apply Units.ext
        rw [hα₀_apply, if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ γ))]
        change ι_loc v₀ γ (algebraMap L₀ (wPlace v₀ γ).localField (algebraMap F L₀ π₀.val)) =
          incV (V v₀) (algebraMap F (BF F) π₀.val)
        rw [hι_alg v₀ γ, γ.commutes]; rfl
      simp_rw [hι_const]
      refine Fintype.prod_equiv (Equiv.mulRight (g.restrictNormal L₀)) _ _ fun γ => ?_
      congr 1
      change R' γ (R g e.val) j₁ = R' (γ * g.restrictNormal L₀) e.val j₁
      rw [map_mul, mul_apply_eq_comp, hR' g]
    · have hnot (γ : L₀ ≃ₐ[F] L₀) : wPlace v γ ∉ fiber₀ := by
        intro hmem
        obtain ⟨γ', _, heq⟩ := Finset.mem_image.mp hmem
        have hc1 := placeAbove_comap h₀ v (V v) (h_V v) γ
        have hc2 := placeAbove_comap h₀ v₀ (V v₀) (h_V v₀) γ'
        dsimp only [wPlace] at heq
        rw [← heq] at hc1
        exact hv (Subtype.ext (hc1.symm.trans hc2))
      have h1 (γ : L₀ ≃ₐ[F] L₀) : LB4Liuxiv.ideleGroupEquiv k₀ L₀ α₀ (wPlace v γ) = 1 := by
        rw [hα₀_apply, if_neg (hnot γ)]
      simp [h1]
  · intro e v π hπ b_z he_dGal hbz_mat w₀ t_loc α_v
    have hαv_same : LB4Liuxiv.ideleGroupEquiv k₀ L₀ α_v w₀ = t_loc := by
      unfold α_v; erw [MulEquiv.apply_symm_apply]; exact RestrictedProduct.mulSingle_eq_same _ _ _
    have hαv_at (w_p : LB4Liuxiv.GlobalFunctionFieldPlace k₀ L₀) (hw : w_p = w₀) :
        (LB4Liuxiv.ideleGroupEquiv k₀ L₀ α_v w_p).val =
          algebraMap L₀ w_p.localField (algebraMap F L₀ π.val) := by
      subst hw; exact congrArg Units.val hαv_same
    have hαv_ne {w_p : LB4Liuxiv.GlobalFunctionFieldPlace k₀ L₀} (hne : w_p ≠ w₀) :
        LB4Liuxiv.ideleGroupEquiv k₀ L₀ α_v w_p = 1 := by
      unfold α_v; erw [MulEquiv.apply_symm_apply]; exact RestrictedProduct.mulSingle_eq_of_ne _ _ hne
    let t_v : Ev (V v) := incV (V v) (algebraMap F (BF F) π.val)
    have ht_ne : t_v ≠ 0 := (map_ne_zero (LB4.incl (V v))).mpr hπ
    let t_vu : (Ev (V v))ˣ := Units.mk0 t_v ht_ne
    let cardD := Nat.card (TorD.dGal L₀ (V v))
    apply RestrictedProduct.ext
    intro v'
    rw [RestrictedProduct.pow_apply]
    by_cases hv' : v' = v
    · subst v'
      rw [RestrictedProduct.mulSingle_eq_same]
      apply Subtype.ext; apply Units.ext
      change (normMat e v α_v).val = (b_z ^ cardD).val.val
      have hcoord_v : normCoord e v α_v = fun j₁ => (t_vu ^ (e.val j₁)) ^ cardD := by
        funext j₁
        simp only [normCoord]
        have hfilter :
            (∏ γ : L₀ ≃ₐ[F] L₀, (ιu v γ (LB4Liuxiv.ideleGroupEquiv k₀ L₀ α_v (wPlace v γ))) ^
              R' γ e.val j₁) =
            ∏ γ ∈ Finset.univ.filter (fun γ : L₀ ≃ₐ[F] L₀ => γ ∈ TorD.dGal L₀ (V v)),
              t_vu ^ (e.val j₁) := by
          rw [Finset.prod_filter]
          refine Finset.prod_congr rfl fun γ _ => ?_
          by_cases hγ : γ ∈ TorD.dGal L₀ (V v)
          · rw [if_pos hγ]
            have hw_eq : wPlace v γ = w₀ :=
              (placeAbove_eq_one_iff p h₀ v (V v) (h_V v) γ).mpr hγ
            have hι_eq : ιu v γ (LB4Liuxiv.ideleGroupEquiv k₀ L₀ α_v (wPlace v γ)) = t_vu := by
              apply Units.ext
              have h1 : (ιu v γ (LB4Liuxiv.ideleGroupEquiv k₀ L₀ α_v (wPlace v γ))).val =
                  ι_loc v γ (LB4Liuxiv.ideleGroupEquiv k₀ L₀ α_v (wPlace v γ)).val := rfl
              rw [h1]
              have h2 : (LB4Liuxiv.ideleGroupEquiv k₀ L₀ α_v (wPlace v γ)).val =
                  algebraMap L₀ (wPlace v γ).localField (algebraMap F L₀ π.val) :=
                hαv_at (wPlace v γ) hw_eq
              rw [h2, hι_alg v γ, γ.commutes]; rfl
            rw [hι_eq, he_dGal γ hγ]
          · rw [if_neg hγ]
            have hw_ne : wPlace v γ ≠ w₀ := fun heq =>
              hγ ((placeAbove_eq_one_iff p h₀ v (V v) (h_V v) γ).mp heq)
            rw [hαv_ne hw_ne, map_one, one_zpow]
        rw [hfilter, Finset.prod_const]
        congr 1
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      change (TcV.unitT w (normCoord e v α_v)).val = (b_z ^ cardD).val.val
      rw [hcoord_v]
      have hpow_bz : (b_z ^ cardD).val.val =
          Matrix.diagonal (fun i => (t_v ^ TcV.pair (w i) e.val) ^ cardD) := by
        have h1 : (b_z ^ cardD).val.val = b_z.val.val ^ cardD := by
          simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
        rw [h1, hbz_mat, Matrix.diagonal_pow]; rfl
      rw [hpow_bz]
      ext i₁ j₁
      simp only [TcV.unitT, Matrix.diagonal_apply]
      split_ifs with h
      · simp only [TcV.ev, ← zpow_natCast, ← zpow_mul]
        rw [TcV.powers, Units.val_zpow_eq_zpow_val]
        change t_v ^ (∑ k₁ : Fin r, e.val k₁ * (cardD : ℤ) * w i₁ k₁) =
          t_v ^ (TcV.pair (w i₁) e.val * (cardD : ℤ))
        congr 1
        simp only [TcV.pair, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ => by ring
      · rfl
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hv', one_pow]
      apply Subtype.ext; apply Units.ext
      change (normMat e v' α_v).val = 1
      have hcoord_1 : normCoord e v' α_v = 1 := by
        funext j₁
        simp only [normCoord, Pi.one_apply]
        refine Finset.prod_eq_one fun γ _ => ?_
        have hne : wPlace v' γ ≠ w₀ := by
          intro heq
          have hc1 := placeAbove_comap h₀ v' (V v') (h_V v') γ
          have hc2 := placeAbove_comap h₀ v (V v) (h_V v) 1
          dsimp only [wPlace] at heq
          rw [heq] at hc1
          exact hv' (Subtype.ext (hc1.symm.trans hc2))
        rw [hαv_ne hne, map_one, one_zpow]
      simp [normMat, hcoord_1, unitT_one]

end NormFamily

/-! ### Section 6: Lifting `lamQ` to `Z₀ ∈ Z(L)^Γ`, `η g := Z₀ ^ degW g`, and twisted conjugacy -/

section CocycleLift

set_option maxHeartbeats 600000 in
/-- Given the rational slope `lamQ : X → Fin m → ℚ` and the geometric Weil degree `degW : Γ → ℤ`,
lifts `χ ∘ lamQ` (by taking `N`-th roots on `Fin m → ℤ` to avoid any root-of-unity ambiguity!)
to a central `Γ`-invariant element `Z₀ ∈ Z(L)^Γ`, defines `η g := Z₀ ^ degW g`, and proves
all five cocycle and local twisted-conjugacy properties. -/
lemma build_central_cocycle_from_slope
    (p n r m : ℕ) [Fact p.Prime]
    (F k : Type) [Field F] [Field k] [IsAlgClosed k] (ι : k ≃+* ℂ)
    (w u : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ)
    (σ τ : GalF' F →* Equiv.Perm (Fin n))
    (R : GalF' F →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)))
    (U : Type) (gm W : Set (GalF' F))
    (inertia fr : U → Set (GalF' F))
    (z shift : U → Fin r → kˣ)
    (χ : Multiplicative (Fin m → ℤ) →* ℂˣ)
    (degW : GalF' F → ℤ)
    (lamQ : (Fin r → ℤ) → Fin m → ℚ)
    (h_span_w : TcV.Span w) (h_span_u : TcV.Span u)
    (h_tor_L : ∀ t : Fin r → kˣ, ∃ g ∈ L, g.val = TcV.T u t)
    (h_dual_pr : ∀ g : GalF' F, ∀ i₁ j₁, TcV.pair (w (σ g i₁)) (u (τ g j₁)) = TcV.pair (w i₁) (u j₁))
    (hR : ∀ g i e, TcV.pair (w (σ g i)) (R g e) = TcV.pair (w i) e)
    (h_center_L : ∀ c : Fin r → kˣ, (∀ d₀ ∈ D, TcV.ev c d₀.2 = 1) →
      ∀ x : L, TcV.T u c * x.val.val = x.val.val * TcV.T u c)
    (hdegW_add : ∀ g ∈ W, ∀ a ∈ W, degW (g * a) = degW g + degW a)
    (hdegW_gm : ∀ g ∈ gm, degW g = 0)
    (hfr_W : ∀ v : U, fr v ⊆ W)
    (hinert_gm : ∀ v : U, inertia v ⊆ gm)
    (hlamQ_add : ∀ e₁ e₂ i, lamQ (e₁ + e₂) i = lamQ e₁ i + lamQ e₂ i)
    (hlamQ_coroot : ∀ d₀ ∈ D, ∀ i, lamQ d₀.2 i = 0)
    (hlamQ_R : ∀ g e i, lamQ (R g e) i = lamQ e i)
    (h_local_match : ∀ (v : U) (g : GalF' F), g ∈ fr v → ∀ e : Fin r → ℤ, R g e = e →
      ∃ y : Fin m → ℤ,
        (χ (Multiplicative.ofAdd y)).val = ∏ j₁, ι (shift v j₁).val ^ e j₁ ∧
        ∀ i : Fin m, (y i : ℚ) = (degW g : ℚ) * lamQ e i) :
    let act := fun (g : GalF' F) (a : Matrix (Fin n) (Fin n) k) =>
      Matrix.of fun i₁ j₁ => a (τ g⁻¹ i₁) (τ g⁻¹ j₁)
    ∃ η : GalF' F → L,
      (∀ g ∈ W, ∀ x : L, η g * x = x * η g) ∧
      (∀ g ∈ W, ∀ a ∈ W, (η (g * a)).val.val = (η g).val.val * act g (η a).val.val) ∧
      (∀ g ∈ gm, η g = 1) ∧
      (∀ v : U, fr v ⊆ W ∧ inertia v ⊆ gm) ∧
      (∀ v : U, ∀ g ∈ fr v, ∀ (t' t : L),
        t'.val.val = TcV.T u (shift v * z v) →
        t.val.val = TcV.T u (z v) →
        ∃ a : L, ((η g)⁻¹ * t').val.val = a.val.val * t.val.val * act g a.val.inv) := by
  intro act
  let N_com : ℕ := ∏ j₁ : Fin r, ∏ i : Fin m, (lamQ (Pi.single j₁ 1) i).den
  have hN_pos : 0 < N_com :=
    Finset.prod_pos fun j₁ _ => Finset.prod_pos fun i _ => (lamQ (Pi.single j₁ 1) i).pos
  let L_int (e : Fin r → ℤ) (i : Fin m) : ℤ :=
    ∑ j₁ : Fin r, e j₁ * ((lamQ (Pi.single j₁ 1) i).num *
      ((N_com / (lamQ (Pi.single j₁ 1) i).den : ℕ) : ℤ))
  have hL_int_Q (e : Fin r → ℤ) (i : Fin m) : ((L_int e i : ℤ) : ℚ) = (N_com : ℚ) * lamQ e i := by
    have hlam_sum : lamQ e i = ∑ j₁ : Fin r, (e j₁ : ℚ) * lamQ (Pi.single j₁ 1) i := by
      have he_sum : e = ∑ j₁ : Fin r, e j₁ • Pi.single j₁ (1 : ℤ) := by
        ext k₁; simp [Finset.sum_apply, Pi.single_apply]
      let hlam_hom : (Fin r → ℤ) →+ ℚ :=
        { toFun := fun x => lamQ x i
          map_zero' := by have h0 := hlamQ_add 0 0 i; rw [add_zero] at h0; linarith
          map_add' := fun x y => hlamQ_add x y i }
      have hlam_eval : lamQ e i = hlam_hom e := rfl
      conv_lhs => rw [hlam_eval, he_sum, map_sum]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [map_zsmul, zsmul_eq_mul]; rfl
    rw [hlam_sum, Finset.mul_sum]
    simp only [L_int, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    have hdvd : (lamQ (Pi.single j₁ 1) i).den ∣ N_com :=
      dvd_trans (Finset.dvd_prod_of_mem (fun i' => (lamQ (Pi.single j₁ 1) i').den) (Finset.mem_univ i))
        (Finset.dvd_prod_of_mem (fun j' => ∏ i' : Fin m, (lamQ (Pi.single j' 1) i').den) (Finset.mem_univ j₁))
    have hden_ne : ((lamQ (Pi.single j₁ 1) i).den : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (lamQ (Pi.single j₁ 1) i).pos.ne'
    have hdiv_cast : ((N_com / (lamQ (Pi.single j₁ 1) i).den : ℕ) : ℚ) =
        (N_com : ℚ) / ((lamQ (Pi.single j₁ 1) i).den : ℚ) := Nat.cast_div hdvd hden_ne
    rw [hdiv_cast]
    conv_rhs => rw [← Rat.num_div_den (lamQ (Pi.single j₁ 1) i)]
    ring
  have hL_int_add (e₁ e₂ : Fin r → ℤ) (i : Fin m) : L_int (e₁ + e₂) i = L_int e₁ i + L_int e₂ i := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add, hL_int_Q, hL_int_Q, hL_int_Q, hlamQ_add, mul_add]
  have hL_int_coroot (d₀ : (Fin r → ℤ) × (Fin r → ℤ)) (hd₀ : d₀ ∈ D) (i : Fin m) :
      L_int d₀.2 i = 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero, hL_int_Q, hlamQ_coroot d₀ hd₀ i, mul_zero]
  have hL_int_R (g : GalF' F) (e : Fin r → ℤ) (i : Fin m) : L_int (R g e) i = L_int e i := by
    apply Int.cast_injective (α := ℚ)
    rw [hL_int_Q, hL_int_Q, hlamQ_R g e i]
  have hζ_ex (i : Fin m) :
      ∃ ζi : kˣ, (ι ζi.val) ^ N_com = (χ (Multiplicative.ofAdd (Pi.single i 1))).val := by
    let target : k := ι.symm (χ (Multiplicative.ofAdd (Pi.single i 1))).val
    obtain ⟨u_k, hu_k⟩ := IsAlgClosed.exists_pow_nat_eq target hN_pos
    have hu_ne : u_k ≠ 0 := by
      intro h0
      rw [h0, zero_pow hN_pos.ne'] at hu_k
      have h1 : (χ (Multiplicative.ofAdd (Pi.single i 1))).val = 0 := by
        simpa [target] using congrArg ι hu_k.symm
      exact (χ (Multiplicative.ofAdd (Pi.single i 1))).ne_zero h1
    refine ⟨Units.mk0 u_k hu_ne, ?_⟩
    change (ι u_k) ^ N_com = _
    rw [← map_pow, hu_k]
    exact ι.apply_symm_apply _
  choose ζ hζ using hζ_ex
  let χ_root (y : Fin m → ℤ) : kˣ := ∏ i : Fin m, ζ i ^ y i
  have hχ_root_add (y₁ y₂ : Fin m → ℤ) : χ_root (y₁ + y₂) = χ_root y₁ * χ_root y₂ := by
    simp [χ_root, zpow_add, Finset.prod_mul_distrib]
  have hχ_root_zsmul (c : ℤ) (y : Fin m → ℤ) : χ_root (c • y) = (χ_root y) ^ c := by
    simp only [χ_root, Pi.smul_apply, smul_eq_mul, ← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun i _ => by rw [mul_comm, zpow_mul]
  have hχ_root_N (y : Fin m → ℤ) :
      ι (χ_root ((N_com : ℤ) • y)).val = (χ (Multiplicative.ofAdd y)).val := by
    have hy_sum : y = ∑ i : Fin m, y i • Pi.single i (1 : ℤ) := by
      ext j₁; simp [Finset.sum_apply, Pi.single_apply]
    have hχ_prod : (χ (Multiplicative.ofAdd y)).val =
        ∏ i : Fin m, (χ (Multiplicative.ofAdd (Pi.single i 1))).val ^ y i := by
      conv_lhs => rw [hy_sum, ofAdd_sum, map_prod]
      simp only [Units.coe_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ofAdd_zsmul, map_zpow, Units.val_zpow_eq_zpow_val]
    rw [hχ_prod]
    simp only [χ_root, Pi.smul_apply, smul_eq_mul, Units.coe_prod, Units.val_zpow_eq_zpow_val,
      map_prod, map_zpow₀]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_mul, zpow_natCast, hζ i]
  let c₀ : Fin r → kˣ := fun j₁ => χ_root (L_int (Pi.single j₁ 1))
  have hc₀_ev (e : Fin r → ℤ) : TcV.ev c₀ e = χ_root (L_int e) := by
    have he_sum : e = ∑ j₁ : Fin r, e j₁ • Pi.single j₁ (1 : ℤ) := by
      ext k₁; simp [Finset.sum_apply, Pi.single_apply]
    let hL_hom : (Fin r → ℤ) →+ (Fin m → ℤ) :=
      { toFun := L_int
        map_zero' := by
          ext i
          have h0 := hL_int_add 0 0 i
          rw [add_zero] at h0
          simp only [Pi.zero_apply]
          omega
        map_add' := fun x y => funext (hL_int_add x y) }
    have hL_sum : L_int e = ∑ j₁ : Fin r, e j₁ • L_int (Pi.single j₁ 1) := by
      have h_eq : L_int e = hL_hom e := rfl
      conv_lhs => rw [h_eq, he_sum, map_sum]
      exact Finset.sum_congr rfl fun j₁ _ => map_zsmul hL_hom (e j₁) _
    rw [hL_sum]
    have hχ_sum : ∀ (S' : Finset (Fin r)) (f : Fin r → Fin m → ℤ),
        χ_root (∑ j₁ ∈ S', f j₁) = ∏ j₁ ∈ S', χ_root (f j₁) := by
      intro S' f
      induction S' using Finset.induction_on with
      | empty => simp [χ_root]
      | @insert a S' ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hχ_root_add, ih]
    rw [hχ_sum]
    refine Finset.prod_congr rfl fun j₁ _ => ?_
    exact (hχ_root_zsmul (e j₁) (L_int (Pi.single j₁ 1))).symm
  have hc₀_coroot (d₀ : (Fin r → ℤ) × (Fin r → ℤ)) (hd₀ : d₀ ∈ D) : TcV.ev c₀ d₀.2 = 1 := by
    rw [hc₀_ev]
    simp only [χ_root, hL_int_coroot d₀ hd₀, zpow_zero, Finset.prod_const_one]
  have hc₀_R (g : GalF' F) (e : Fin r → ℤ) : TcV.ev c₀ (R g e) = TcV.ev c₀ e := by
    rw [hc₀_ev, hc₀_ev]
    congr 1; funext i; exact hL_int_R g e i
  obtain ⟨Z₀_u, hZ₀_mem, hZ₀_val⟩ := h_tor_L c₀
  let Z₀ : L := ⟨Z₀_u, hZ₀_mem⟩
  have hZ₀_comm (x : L) : Z₀ * x = x * Z₀ := by
    apply Subtype.ext; apply Units.ext
    change Z₀.val.val * x.val.val = x.val.val * Z₀.val.val
    rw [show Z₀.val.val = TcV.T u c₀ from hZ₀_val]
    exact h_center_L c₀ hc₀_coroot x
  have hR_u (g : GalF' F) (j₁ : Fin n) : R g (u j₁) = u (τ g j₁) := by
    apply h_span_w.sep
    intro i₁
    obtain ⟨i₂, rfl⟩ := (σ g).surjective i₁
    rw [TcV.pair_comm (R g (u j₁)), TcV.pair_comm (u (τ g j₁)), hR g i₂ (u j₁)]
    exact (h_dual_pr g i₂ j₁).symm
  have hZ₀_pow_val (z₀ : ℤ) : (Z₀ ^ z₀).val.val = TcV.T u (fun j₁ => c₀ j₁ ^ z₀) := by
    have hZ_eq : Z₀.val = TcV.unitT u c₀ := Units.ext hZ₀_val
    have hdiag_zpow : (TcV.unitT u c₀ ^ z₀).val =
        Matrix.diagonal (fun i => ((TcV.ev c₀ (u i)) ^ z₀).val) := by
      induction z₀ with
      | zero => simp [Matrix.diagonal_one]
      | succ n ih =>
        rw [zpow_add_one, Units.val_mul, ih]
        change Matrix.diagonal _ * Matrix.diagonal _ = _
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext i; rw [zpow_add_one, Units.val_mul]
      | pred n ih =>
        rw [zpow_sub_one, Units.val_mul, ih]
        change Matrix.diagonal _ * Matrix.diagonal (fun i => ((TcV.ev c₀ (u i))⁻¹).val) = _
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; funext i; rw [zpow_sub_one, Units.val_mul]
    change (Z₀.val ^ z₀).val = TcV.T u (fun j₁ => c₀ j₁ ^ z₀)
    rw [hZ_eq, hdiag_zpow]
    congr 1; funext i
    simp only [TcV.ev, ← Finset.prod_zpow]
    congr 1; refine Finset.prod_congr rfl fun k₁ _ => by rw [← zpow_mul, mul_comm, zpow_mul]
  have hZ₀_pow_act (g : GalF' F) (z₀ : ℤ) : act g (Z₀ ^ z₀).val.val = (Z₀ ^ z₀).val.val := by
    rw [hZ₀_pow_val]
    ext i₁ j₁
    simp only [act, TcV.T, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hij : i₁ = j₁
    · subst hij
      simp only [↓reduceIte, TcV.ev]
      have h1 : (∏ k₁ : Fin r, (c₀ k₁ ^ z₀) ^ u (τ g⁻¹ i₁) k₁) = (TcV.ev c₀ (u (τ g⁻¹ i₁))) ^ z₀ := by
        simp only [TcV.ev, ← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun k₁ _ => by rw [← zpow_mul, mul_comm, zpow_mul]
      have h2 : (∏ k₁ : Fin r, (c₀ k₁ ^ z₀) ^ u i₁ k₁) = (TcV.ev c₀ (u i₁)) ^ z₀ := by
        simp only [TcV.ev, ← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun k₁ _ => by rw [← zpow_mul, mul_comm, zpow_mul]
      change (∏ k₁ : Fin r, (c₀ k₁ ^ z₀) ^ u (τ g⁻¹ i₁) k₁).val =
        (∏ k₁ : Fin r, (c₀ k₁ ^ z₀) ^ u i₁ k₁).val
      rw [h1, h2, ← hR_u g⁻¹ i₁, hc₀_R]
    · have hne : τ g⁻¹ i₁ ≠ τ g⁻¹ j₁ := (τ g⁻¹).injective.ne hij
      simp only [hne, hij, ↓reduceIte]
  let η : GalF' F → L := fun g => Z₀ ^ degW g
  obtain ⟨a_act, ha_w, ha_u⟩ := TcV.action h_span_w h_span_u h_dual_pr
  refine ⟨η, ?_, ?_, ?_, ?_, ?_⟩
  · intro g _ x
    exact (Commute.zpow_left (hZ₀_comm x) (degW g)).eq
  · intro g hg a ha
    have hmul : η (g * a) = η g * η a := by
      simp only [η, hdegW_add g hg a ha, zpow_add]
    rw [hmul]
    change (η g).val.val * (η a).val.val = (η g).val.val * act g (η a).val.val
    rw [hZ₀_pow_act g (degW a)]
  · intro g hg
    simp only [η, hdegW_gm g hg, zpow_zero]
  · intro v
    exact ⟨hfr_W v, hinert_gm v⟩
  · intro v g hg t' t ht' ht
    let z_lhs : Fin r → kˣ := fun j₁ => c₀ j₁ ^ (-degW g) * shift v j₁ * z v j₁
    have hlhs_val : ((η g)⁻¹ * t').val.val = TcV.T u z_lhs := by
      change ((η g)⁻¹).val.val * t'.val.val = TcV.T u z_lhs
      have hinv : ((η g)⁻¹).val.val = TcV.T u (fun j₁ => c₀ j₁ ^ (-degW g)) := by
        have h1 : (η g)⁻¹ = Z₀ ^ (-degW g) := by simp [η, zpow_neg]
        rw [h1]; exact hZ₀_pow_val (-degW g)
      rw [hinv, ht', TcV.T, TcV.T, TcV.T, Matrix.diagonal_mul_diagonal]
      congr 1; funext i₁
      change (TcV.ev (fun j₁ => c₀ j₁ ^ (-degW g)) (u i₁) * TcV.ev (shift v * z v) (u i₁)).val =
        (TcV.ev z_lhs (u i₁)).val
      congr 1
      simp only [TcV.ev, z_lhs, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib, mul_assoc]
    have hcompat : TcV.Compat (a_act g) (τ g⁻¹) u := by
      intro x i₁
      have h1 := ha_u g x (τ g⁻¹ i₁)
      have h2 : τ g (τ g⁻¹ i₁) = i₁ := by
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
      rwa [h2] at h1
    have hmatch_fixed : ∀ μ : TcV.Y r, (∀ x, μ (a_act g x) = μ x) →
        TcV.evalC z_lhs μ = TcV.evalC (z v) μ := by
      intro μ hμ
      let e : Fin r → ℤ := TcV.coord μ
      have he_fix : R g e = e := by
        apply h_span_w.sep
        intro i₁
        obtain ⟨i₂, rfl⟩ := (σ g).surjective i₁
        rw [TcV.pair_comm (R g e), TcV.pair_comm e, hR g i₂ e, ← ha_w g i₂]
        have h1 := hμ (w i₂)
        rw [TcV.eval_dual μ, TcV.eval_dual μ] at h1
        exact h1.symm
      obtain ⟨y, hy_χ, hy_deg⟩ := h_local_match v g hg e he_fix
      have hvec_eq : (N_com : ℤ) • y = degW g • L_int e := by
        funext i
        apply Int.cast_injective (α := ℚ)
        simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
        rw [hy_deg i, hL_int_Q e i]
        ring
      have hshift_eq : TcV.ev (shift v) e = (TcV.ev c₀ e) ^ degW g := by
        apply Units.ext; apply ι.injective
        have h1 : ι (TcV.ev (shift v) e).val = (χ (Multiplicative.ofAdd y)).val := by
          rw [hy_χ]
          simp only [TcV.ev, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀]
        rw [h1, ← hχ_root_N y, hvec_eq, hχ_root_zsmul, ← hc₀_ev e]
      change TcV.ev z_lhs e = TcV.ev (z v) e
      have hz_split : TcV.ev z_lhs e =
          (TcV.ev c₀ e) ^ (-degW g) * TcV.ev (shift v) e * TcV.ev (z v) e := by
        simp only [TcV.ev, z_lhs, mul_zpow, Finset.prod_mul_distrib, ← Finset.prod_zpow]
        congr 2
        refine Finset.prod_congr rfl fun j₁ _ => by rw [← zpow_mul, mul_comm, zpow_mul]
      rw [hz_split, hshift_eq, zpow_neg, inv_mul_cancel, one_mul]
    obtain ⟨s, hs⟩ := (TcV.cob (a_act g) z_lhs (z v)).mp hmatch_fixed
    obtain ⟨a_u, ha_mem, ha_val⟩ := h_tor_L s
    refine ⟨⟨a_u, ha_mem⟩, ?_⟩
    rw [hlhs_val, ht]
    exact (TcV.inv_iff hcompat h_span_u z_lhs s (z v) ha_val).mpr hs

end CocycleLift

end
end GlobalNormCenter

/-! ### Main Exported Theorem: `V4WTDU.construct_central_weil_cocycle` -/

section MainTheorem
open GlobalNormCenter Filter Topology
open scoped BigOperators Classical

set_option maxHeartbeats 1600000 in
/-- Constructs the central Weil 1-cocycle `η : Γ → L` from the four modular inputs:
1. `h_picard`: degree proportionality on global function fields;
2. `h_center_G`: centrality of cocharacters in `Z_X` over `G` (both locally over `E v` and globally over `B`);
3. `h_center_L`: centrality of dual torus elements vanishing on coroots over `L`;
4. `h_local_extract`: `Γ`-equivariant projection `P_Z`, common denominator `M > 0`, local torus
   evaluation against `shift v`, and coroot vanishing for `δ`. -/
theorem construct_central_weil_cocycle
    (p l n r : ℕ) [hp : Fact p.Prime] [Fact l.Prime]
    (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [NormedField k] [NormedAlgebra (Padic l) k]
    [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k] (ι : k ≃+* ℂ)
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w u : Fin n → Fin r → ℤ) (D : Finset ((Fin r → ℤ) × (Fin r → ℤ)))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (L : Subgroup (Matrix (Fin n) (Fin n) k)ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} → ValuationSubring (AlgebraicClosure F))
    (σ τ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (j : ∀ v, (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (K : ∀ v, Subgroup ↥(H v))
    (U : Set {v : ValuationSubring F // IsDiscreteValuationRing v})
    (z shift : {v : ValuationSubring F // IsDiscreteValuationRing v} → Fin r → kˣ)
    (m : ℕ)
    (ψ : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite →* ℂˣ)
    (δ : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite →*
      Multiplicative (Fin m → ℤ))
    (χ : Multiplicative (Fin m → ℤ) →* ℂˣ) :
    let I := Fin n
    let J := Fin r
    let X := J → ℤ
    let M_mat := fun R : Type => Matrix I I R
    let pr := fun a b : X => ∑ i, a i * b i
    let ev := fun {R : Type} [Field R] (t : J → Rˣ) (x : X) => ∏ i, t i ^ x i
    let T := fun {R : Type} [Field R] (w₀ : I → X) (t : J → Rˣ) =>
      Matrix.diagonal fun i => (ev t (w₀ i)).val
    let Z := Bool × I × I
    let cd := fun {R : Type} (a b : M_mat R) (i : Z) =>
      if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2
    let B := AlgebraicClosure F
    let Γ := B ≃ₐ[F] B
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let q := fun v : P => Nat.card (IsLocalRing.ResidueField v.val)
    let isConst := fun x : B => ∃ d₀ : ℕ, 0 < d₀ ∧ x ^ (p ^ d₀) = x
    let gm := {g : Γ | ∀ x, isConst x → g x = x}
    let W := {g : Γ | ∃ d₀ : ℕ, (∀ x, isConst x → g x = x ^ (p ^ d₀)) ∨
      (∀ x, isConst x → (g⁻¹) x = x ^ (p ^ d₀))}
    let E := fun v : P => (V v).valuation.Completion
    let O := fun v : P => (Valued.v (R := E v)).valuationSubring
    let inc := fun v (x : B) => (↑(WithVal.toVal (V v).valuation x) : E v)
    let tw := fun (a : G) (g : Γ) (x : M_mat B) => a.val.val * (Matrix.of fun i₁ j₁ =>
      g (x (σ g⁻¹ i₁) (σ g⁻¹ j₁))) * a.val.inv
    let sep := fun x : M_mat B => ∀ i₁ j₁, IsSeparable F (x i₁ j₁)
    let ds := fun (e : Γ → G) x => sep x ∧ ∀ g, tw (e g) g x = x
    let lc := fun e v => closure {a : M_mat (E v) | ∃ b, ds e b ∧ ∀ i₁ j₁, a i₁ j₁ = inc v (b i₁ j₁)}
    let act := fun (g : Γ) (a : M_mat k) => Matrix.of fun i₁ j₁ => a (τ g⁻¹ i₁) (τ g⁻¹ j₁)
    let eqs := fun {R : Type} [Field R] (g : (M_mat R)ˣ) =>
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom R) (cd g.val g.inv) f = 0
    let dg := fun (a : X) i => pr (w i) a
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    let rat := fun x : A => ∃ y, ds d y ∧ ∀ v,
      (x v).val.val = (j v).val * (Matrix.of fun a b => inc v (y a b)) * (j v).inv
    let inertia := fun v : U => {g : Γ | ∃ a ∈ (V v.val).inertiaSubgroup F, a.val = g}
    let fr := fun v : U => {g : Γ | ∃ a : (V v.val).decompositionSubgroup F, a.val = g ∧
      ∀ x : V v.val, (V v.val).valuation ((a⁻¹).val x.val - x.val ^ q v.val) < 1}
    let unif := fun (v : P) (t : E v) =>
      let base := closure (Set.range fun x : F => inc v (algebraMap F B x))
      t ∈ base ∧ t ≠ 0 ∧ ∀ x ∈ base,
        (x ∈ O v ∧ (x = 0 ∨ x⁻¹ ∉ O v)) ↔ ∃ y ∈ base, y ∈ O v ∧ x = t * y
    -- Core hypotheses from `V4WeilTraceDegreeUntwisting`
    (∀ g, g ∈ G ↔ eqs g) →
    (∀ a : X, ∃ e : I → ℤ, ∀ j₁, a j₁ = ∑ i, e i * w i j₁) →
    (∀ t : J → Bˣ, ∃ g ∈ G, g.val = T w t) →
    (∀ a : X, ∃ e : I → ℤ, ∀ j₁, a j₁ = ∑ i, e i * u i j₁) →
    (∀ t : J → kˣ, ∃ g ∈ L, g.val = T u t) →
    IsOpen (σ.ker : Set Γ) →
    (∀ g : Γ, ∀ i₁ j₁, pr (w (σ g i₁)) (u (τ g j₁)) = pr (w i₁) (u j₁)) →
    (∀ v, (V v).comap (algebraMap F B) = v.val) →
    (∀ v, eqs (j v)) →
    (∀ v g, g ∈ H v ↔ eqs g ∧ (j v).inv * g.val * (j v).val ∈ lc d v) →
    (∀ v, ∀ g : H v, g ∈ K v ↔ ∀ a b, g.val.val a b ∈ O v ∧ g.val.inv a b ∈ O v) →
    (∀ v ∈ U, ∀ g ∈ (V v).inertiaSubgroup F, σ g.val = 1) →
    (∀ b, rat b → δ b = 1) →
    (∀ b : A, (∀ v, b v ∈ K v) → δ b = 1) →
    ψ = χ.comp δ →
    -- Modular Hypothesis 1 (`h_picard`):
    (∀ (k₀ L₀ : Type) [Field k₀] [Field L₀] [Algebra k₀ L₀] [Algebra (RatFunc k₀) L₀]
      (h₀ : LB4Liuxiv.IsGlobalFunctionField k₀ L₀)
      (φ : (LB4Liuxiv.FunctionFieldAdeleRing k₀ L₀)ˣ →* Multiplicative (Fin m → ℤ)),
      (∀ x : L₀ˣ, φ (LB4Liuxiv.diagonalUnitsEmbedding h₀ x) = 1) →
      (∀ x ∈ LB4Liuxiv.FunctionFieldIdeleTopology.integralUnits k₀ L₀, φ x = 1) →
      ∃ c : Fin m → ℚ, ∀ a i,
        (((φ a).toAdd i : ℤ) : ℚ) = (LB4Liuxiv.FunctionFieldIdeleDegree.degree h₀ a : ℚ) * c i) →
    -- Modular Hypothesis 2 (`h_center_G`):
    ((∀ e : X, (∀ d₀ ∈ D, pr d₀.1 e = 0) →
        ∀ (v : P) (s : (E v)ˣ) (g : (M_mat (E v))ˣ), eqs g →
          T w (fun j₁ => s ^ e j₁) * g.val = g.val * T w (fun j₁ => s ^ e j₁)) ∧
     (∀ e : X, (∀ d₀ ∈ D, pr d₀.1 e = 0) →
        ∀ (s : Bˣ) (g : (M_mat B)ˣ), g ∈ G →
          T w (fun j₁ => s ^ e j₁) * g.val = g.val * T w (fun j₁ => s ^ e j₁))) →
    -- Modular Hypothesis 3 (`h_center_L`):
    (∀ c : J → kˣ, (∀ d₀ ∈ D, ev c d₀.2 = 1) →
      ∀ x : L, T u c * x.val.val = x.val.val * T u c) →
    -- Modular Hypothesis 4 (`h_local_extract`):
    (∃ (R : Γ →* (X ≃ₗ[ℤ] X)) (P_Z : (J → ℚ) →ₗ[ℚ] (J → ℚ)) (M_den : ℕ),
      (∀ g i e, pr (w (σ g i)) (R g e) = pr (w i) e) ∧
      (∀ x d₀, d₀ ∈ D → ∑ j₁, (d₀.1 j₁ : ℚ) * P_Z x j₁ = 0) ∧
      (∀ x, (∀ d₀ ∈ D, ∑ j₁, (d₀.1 j₁ : ℚ) * x j₁ = 0) → P_Z x = x) ∧
      (∀ d₀ ∈ D, P_Z (fun j₁ => (d₀.2 j₁ : ℚ)) = 0) ∧
      (∀ (g : Γ) (e : X),
        P_Z (fun j₁ => (R g e j₁ : ℚ)) =
          fun j₁ => ∑ k₁, (R g (Pi.single k₁ 1) j₁ : ℚ) * P_Z (fun i₁ => (e i₁ : ℚ)) k₁) ∧
      0 < M_den ∧
      (∀ e : X, ∃ e_c e_z : X,
        (M_den : ℤ) • e = e_c + e_z ∧
        (fun j₁ => (e_z j₁ : ℚ)) = (M_den : ℚ) • P_Z (fun j₁ => (e j₁ : ℚ)) ∧
        (fun j₁ => (e_c j₁ : ℚ)) ∈
          Submodule.span ℚ ((fun d₀ : X × X => fun j₁ : J => (d₀.2 j₁ : ℚ)) '' (D : Set (X × X)))) ∧
      (∀ v : U, ∀ g ∈ fr v, ∀ e : X, R g e = e → ∀ t : E v.val, unif v.val t →
        ∃ b : H v.val, b.val.val = Matrix.diagonal (fun i => t ^ dg e i) ∧
          (ψ (RestrictedProduct.mulSingle K v.val b)).val = ∏ j₁, ι (shift v.val j₁).val ^ e j₁) ∧
      (∀ v : U, ∀ g ∈ fr v, ∀ e : X, R g e = e →
        (fun j₁ => (e j₁ : ℚ)) ∈
          Submodule.span ℚ ((fun d₀ : X × X => fun j₁ : J => (d₀.2 j₁ : ℚ)) '' (D : Set (X × X))) →
        ∀ t : E v.val, unif v.val t → ∀ b : H v.val,
          b.val.val = Matrix.diagonal (fun i => t ^ dg e i) →
          δ (RestrictedProduct.mulSingle K v.val b) = 1)) →
    ∃ η : Γ → L,
      (∀ g ∈ W, ∀ x : L, η g * x = x * η g) ∧
      (∀ g ∈ W, ∀ a ∈ W, (η (g * a)).val.val = (η g).val.val * act g (η a).val.val) ∧
      (∀ g ∈ gm, η g = 1) ∧
      (∀ v : U, fr v ⊆ W ∧ inertia v ⊆ gm) ∧
      (∀ v : U, ∀ g ∈ fr v, ∀ (t' t : L),
        t'.val.val = T u (shift v.val * z v.val) →
        t.val.val = T u (z v.val) →
        ∃ a : L, ((η g)⁻¹ * t').val.val = a.val.val * t.val.val * act g a.val.inv) := by
  intro I J X M_mat pr ev T Z cd B Γ P q isConst gm W E O inc tw sep ds lc act eqs dg A rat
    inertia fr unif
    hG_eqs h_span_w h_tor_G h_span_u h_tor_L h_open h_dual_pr h_V h_j_eqs h_H h_K
    h_U_inert h_δ_rat h_δ_K h_ψ_eq
    h_picard h_center_G h_center_L h_local_extract
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  rcases h_local_extract with
    ⟨R, P_Z, M_den, hR, hPZ_img, hPZ_fix, hPZ_coroot, hPZ_comm, hM_pos, hM_split,
      h_ext_eval, h_ext_coroot⟩
  -- Step 4a: Exact splitting field `L₀`, global function field `(k₀, L₀)`, and Weil degree `degW`.
  obtain ⟨L₀, hL₀_fd, hL₀_gal, hL₀_fix⟩ := exists_exact_splitting_field p n F σ h_open
  obtain ⟨k₀, _, _, _, h₀, d₀, hd₀_pos, hk₀_card⟩ := mk_global_function_field p F L₀
  obtain ⟨R', hR'⟩ := factor_R_through_L₀ h_span_w hL₀_fix R hR
  obtain ⟨b_deg, degW, hb_pos, hdegW_add, hdegW_gm, hdegW_fr, hinert_gm⟩ :=
    weil_degree_data p F
  have hR_apply (g : Γ) (v_x : X) (j₁ : J) :
      R g v_x j₁ = ∑ k₁, v_x k₁ * R g (Pi.single k₁ 1) j₁ := by
    have hv_sum : v_x = ∑ k₁ : J, v_x k₁ • Pi.single k₁ (1 : ℤ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_sum, map_sum]
    change (∑ k₁ : J, (R g (v_x k₁ • Pi.single k₁ (1 : ℤ)) : Fin r → ℤ)) j₁ = _
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [map_zsmul]
    change v_x k₁ * R g (Pi.single k₁ 1) j₁ = _
    rfl
  have hR_Z (g : Γ) (e : X) (he : ∀ d₀ ∈ D, pr d₀.1 e = 0) :
      ∀ d₀ ∈ D, pr d₀.1 (R g e) = 0 := by
    have heQ : P_Z (fun j₁ => (e j₁ : ℚ)) = fun j₁ => (e j₁ : ℚ) := by
      apply hPZ_fix; intro d₀ hd₀; exact_mod_cast he d₀ hd₀
    have hRQ : P_Z (fun j₁ => (R g e j₁ : ℚ)) = fun j₁ => (R g e j₁ : ℚ) := by
      rw [hPZ_comm g e, heQ]; funext j₁
      rw [hR_apply g e j₁, Int.cast_sum]
      refine Finset.sum_congr rfl fun k₁ _ => by rw [Int.cast_mul, mul_comm]
    intro d₀ hd₀
    have hq0 := hPZ_img (fun j₁ => (R g e j₁ : ℚ)) d₀ hd₀
    rw [hRQ] at hq0
    dsimp only [pr]
    dsimp only at hq0
    exact_mod_cast hq0
  -- Step 4b: Build the global norm homomorphism family on `Z_X`.
  let Z_X := {e : X // ∀ d₀ ∈ D, pr d₀.1 e = 0}
  obtain ⟨NormHom, α₀, hdeg_α₀_pos, hNorm_rat, hNorm_int, hNorm_add, hNorm_zero, hNorm_R, hNorm_single⟩ :=
    build_norm_hom_family p n r F L₀ k₀ h₀ S w D G d V σ j H K R R' hR hR' hR_Z
      hG_eqs h_tor_G h_V h_j_eqs h_H h_K h_center_G
  have hdeg_α₀_ne : (LB4Liuxiv.FunctionFieldIdeleDegree.degree h₀ α₀ : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr hdeg_α₀_pos.ne'
  -- Step 4c: Apply `h_picard` and form `cZ` and `lamQ`.
  let cZ (e : Z_X) (i : Fin m) : ℚ :=
    (((δ (NormHom e α₀)).toAdd i : ℤ) : ℚ) / (LB4Liuxiv.FunctionFieldIdeleDegree.degree h₀ α₀ : ℚ)
  have hcZ_spec (e : Z_X) (α : (LB4Liuxiv.FunctionFieldAdeleRing k₀ L₀)ˣ) (i : Fin m) :
      (((δ (NormHom e α)).toAdd i : ℤ) : ℚ) =
        (LB4Liuxiv.FunctionFieldIdeleDegree.degree h₀ α : ℚ) * cZ e i := by
    obtain ⟨c, hc⟩ := h_picard k₀ L₀ h₀ (δ.comp (NormHom e))
      (fun a => h_δ_rat _ (hNorm_rat e a))
      (fun α' hα' => h_δ_K _ (hNorm_int e α' hα'))
    have hc0 := hc α₀ i
    simp only [MonoidHom.comp_apply] at hc0
    have hc_eq : c i = cZ e i := by
      unfold cZ; rw [hc0, mul_div_cancel_left₀ _ hdeg_α₀_ne]
    rw [← hc_eq]; exact hc α i
  let scaleQ : ℚ := (b_deg : ℚ) / (d₀ : ℚ)
  let eZ_of (e : X) : X := (hM_split e).choose_spec.choose
  have heZ_spec (e : X) :
      (fun j₁ => (eZ_of e j₁ : ℚ)) = (M_den : ℚ) • P_Z (fun j₁ => (e j₁ : ℚ)) :=
    (hM_split e).choose_spec.choose_spec.2.1
  have heZ_in_Z (e : X) : ∀ d₀ ∈ D, pr d₀.1 (eZ_of e) = 0 := by
    intro d₀ hd₀
    have h1 := hPZ_img (fun j₁ => (e j₁ : ℚ)) d₀ hd₀
    have h2 : (∑ j₁, (d₀.1 j₁ : ℚ) * (eZ_of e j₁ : ℚ)) = 0 := by
      calc ∑ j₁, (d₀.1 j₁ : ℚ) * (eZ_of e j₁ : ℚ)
          = ∑ j₁, (d₀.1 j₁ : ℚ) * ((M_den : ℚ) * P_Z (fun j₁ => (e j₁ : ℚ)) j₁) :=
            Finset.sum_congr rfl fun j₁ _ => by rw [congrFun (heZ_spec e) j₁]; rfl
        _ = (M_den : ℚ) * ∑ j₁, (d₀.1 j₁ : ℚ) * P_Z (fun j₁ => (e j₁ : ℚ)) j₁ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [h1, mul_zero]
    dsimp only [pr]
    exact_mod_cast h2
  have heZ_ext {e₁ e₂ : X} (h : (fun j₁ => (e₁ j₁ : ℚ)) = (fun j₁ => (e₂ j₁ : ℚ))) : e₁ = e₂ := by
    funext j₁; exact Int.cast_injective (congrFun h j₁)
  let eZ (e : X) : Z_X := ⟨eZ_of e, heZ_in_Z e⟩
  let lamQ (e : X) (i : Fin m) : ℚ := (1 / (M_den : ℚ)) * (scaleQ * cZ (eZ e) i)
  have hlamQ_add (e₁ e₂ : X) (i : Fin m) : lamQ (e₁ + e₂) i = lamQ e₁ i + lamQ e₂ i := by
    have heq : (eZ (e₁ + e₂)).val = (eZ e₁).val + (eZ e₂).val := by
      apply heZ_ext
      rw [heZ_spec (e₁ + e₂)]
      have hsum : (fun j₁ => ((e₁ + e₂) j₁ : ℚ)) = (fun j₁ => (e₁ j₁ : ℚ)) + (fun j₁ => (e₂ j₁ : ℚ)) := by
        funext j₁; change ((e₁ j₁ + e₂ j₁ : ℤ) : ℚ) = _; push_cast; rfl
      rw [hsum, map_add, smul_add, ← heZ_spec e₁, ← heZ_spec e₂]
      funext j₁; change _ = ((eZ_of e₁ j₁ + eZ_of e₂ j₁ : ℤ) : ℚ); push_cast; rfl
    have hcz : cZ (eZ (e₁ + e₂)) i = cZ (eZ e₁) i + cZ (eZ e₂) i := by
      simp only [cZ, hNorm_add (eZ e₁) (eZ e₂) (eZ (e₁ + e₂)) heq,
        map_mul, toAdd_mul, Pi.add_apply, Int.cast_add, add_div]
    simp only [lamQ, hcz]; ring
  have hlamQ_coroot (d₀ : X × X) (hd₀ : d₀ ∈ D) (i : Fin m) : lamQ d₀.2 i = 0 := by
    have heq : (eZ d₀.2).val = 0 := by
      apply heZ_ext
      rw [heZ_spec d₀.2, hPZ_coroot d₀ hd₀, smul_zero]
      funext j₁; change (0 : ℚ) = ((0 : ℤ) : ℚ); simp
    simp only [lamQ, cZ, hNorm_zero (eZ d₀.2) heq, map_one, toAdd_one, Pi.zero_apply,
      Int.cast_zero, zero_div, mul_zero]
  have hlamQ_R (g : Γ) (e : X) (i : Fin m) : lamQ (R g e) i = lamQ e i := by
    have heq : (eZ (R g e)).val = R g (eZ e).val := by
      apply heZ_ext
      rw [heZ_spec (R g e), hPZ_comm g e]
      funext j₁
      rw [hR_apply g (eZ_of e) j₁, Int.cast_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Int.cast_mul, congrFun (heZ_spec e) k₁, Pi.smul_apply, smul_eq_mul]; ring
    simp only [lamQ, cZ, hNorm_R g (eZ e) (eZ (R g e)) heq]
  -- Local degree matching on `fr v` for `build_central_cocycle_from_slope`:
  have h_local_match (v : U) (g : Γ) (hg : g ∈ fr v) (e : X) (he_fix : R g e = e) :
      ∃ y : Fin m → ℤ,
        (χ (Multiplicative.ofAdd y)).val = ∏ j₁, ι (shift v.val j₁).val ^ e j₁ ∧
        ∀ i : Fin m, (y i : ℚ) = (degW g : ℚ) * lamQ e i := by
    obtain ⟨aD, rfl, ha_frob⟩ := hg
    have hinert_v : ∀ s ∈ (V v.val).inertiaSubgroup F, s.val ∈ L₀.fixingSubgroup :=
      fun s hs => (hL₀_fix s.val).mpr (h_U_inert v.val v.property s hs)
    obtain ⟨⟨π_v, hπ_ne, ht_unif, hord1⟩, hdGal_cyc, hcard_res⟩ :=
      unramified_decomp_info p h₀ v.val (V v.val) (h_V v.val) hinert_v aD ha_frob
    let t_v : E v.val := inc v.val (algebraMap F B π_v.val)
    have ht_ne : t_v ≠ 0 := ht_unif.2.1
    obtain ⟨b, hb_mat, hb_ψ⟩ := h_ext_eval v aD.val ⟨aD, rfl, ha_frob⟩ e he_fix t_v ht_unif
    obtain ⟨e_c, e_z, hsplit, hez_eq, hec_span⟩ := hM_split e
    have hez_eq' : e_z = eZ_of e := heZ_ext (hez_eq.trans (heZ_spec e).symm)
    subst hez_eq'
    have hez_fix : R aD.val (eZ_of e) = eZ_of e := by
      have heq : (eZ (R aD.val e)).val = R aD.val (eZ e).val := by
        apply heZ_ext
        rw [heZ_spec (R aD.val e), hPZ_comm aD.val e]
        funext j₁
        rw [hR_apply aD.val (eZ_of e) j₁, Int.cast_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Int.cast_mul, congrFun (heZ_spec e) k₁, Pi.smul_apply, smul_eq_mul]; ring
      rw [← heq, he_fix]
    have hec_fix : R aD.val e_c = e_c := by
      have h1 : e_c = (M_den : ℤ) • e - eZ_of e := by rw [hsplit, add_sub_cancel_right]
      rw [h1, map_sub, map_zsmul, he_fix, hez_fix]
    obtain ⟨b_c, hbc_mat, _⟩ := h_ext_eval v aD.val ⟨aD, rfl, ha_frob⟩ e_c hec_fix t_v ht_unif
    obtain ⟨b_z, hbz_mat, _⟩ := h_ext_eval v aD.val ⟨aD, rfl, ha_frob⟩ (eZ_of e) hez_fix t_v ht_unif
    have hδ_bc : δ (RestrictedProduct.mulSingle K v.val b_c) = 1 :=
      h_ext_coroot v aD.val ⟨aD, rfl, ha_frob⟩ e_c hec_fix hec_span t_v ht_unif b_c hbc_mat
    have hez_dGal : ∀ γ ∈ TorD.dGal L₀ (V v.val), R' γ (eZ e).val = (eZ e).val := by
      intro γ hγ
      obtain ⟨k₁, rfl⟩ := hdGal_cyc γ hγ
      rw [map_zpow]
      have h1 : R' (aD.val.restrictNormal L₀) (eZ e).val = (eZ e).val := by
        rw [hR' aD.val]; exact hez_fix
      have hinv : (R' (aD.val.restrictNormal L₀))⁻¹ (eZ e).val = (eZ e).val := by
        apply (R' (aD.val.restrictNormal L₀)).injective
        change (R' (aD.val.restrictNormal L₀) * (R' (aD.val.restrictNormal L₀))⁻¹) (eZ e).val = _
        rw [mul_inv_cancel, h1]; rfl
      clear hγ
      induction k₁ with
      | zero => simp
      | succ n ih => rw [zpow_add_one, mul_apply_eq_comp, h1, ih]
      | pred n ih => rw [zpow_sub_one, mul_apply_eq_comp, hinv, ih]
    let w₀ := placeAbove h₀ v.val (V v.val) (h_V v.val) 1
    let t_loc : w₀.localFieldˣ :=
      Units.map (algebraMap L₀ w₀.localField).toMonoidHom
        (Units.map (algebraMap F L₀).toMonoidHom (Units.mk0 π_v.val hπ_ne))
    let α_v : (LB4Liuxiv.FunctionFieldAdeleRing k₀ L₀)ˣ :=
      (LB4Liuxiv.ideleGroupEquiv k₀ L₀).symm
        (RestrictedProduct.mulSingle (fun w_p => LB4Liuxiv.FunctionFieldIdeleTopology.localUnits w_p) w₀ t_loc)
    have hNorm_αv := hNorm_single (eZ e) v.val π_v hπ_ne b_z hez_dGal hbz_mat
    have hdeg_αv : LB4Liuxiv.FunctionFieldIdeleDegree.degree h₀ α_v = (w₀.degree : ℤ) := by
      have hdiv : LB4Liuxiv.FunctionFieldIdeleDivisor.divisor h₀ α_v = Finsupp.single w₀ 1 := by
        ext w_p
        rw [LB4Liuxiv.FunctionFieldIdeleDivisor.divisor_apply]
        by_cases hw : w_p = w₀
        · subst hw
          rw [Finsupp.single_eq_same]
          have hs : LB4Liuxiv.ideleGroupEquiv k₀ L₀ α_v w₀ = t_loc := by
            unfold α_v; erw [MulEquiv.apply_symm_apply]; exact RestrictedProduct.mulSingle_eq_same _ _ _
          rw [hs]; exact hord1
        · rw [Finsupp.single_eq_of_ne hw]
          have hne : LB4Liuxiv.ideleGroupEquiv k₀ L₀ α_v w_p = 1 := by
            unfold α_v; erw [MulEquiv.apply_symm_apply]; exact RestrictedProduct.mulSingle_eq_of_ne _ _ hw
          rw [hne]; exact LB4Liuxiv.FunctionFieldIdeleDivisor.ordAt_one h₀ w_p
      rw [LB4Liuxiv.FunctionFieldIdeleDegree.degree, hdiv, LB4Liuxiv.FunctionFieldIdeleDegree.weighted_single, mul_one]
    let cardD := Nat.card (TorD.dGal L₀ (V v.val))
    have hcardD_pos : 0 < cardD := Nat.card_pos
    obtain ⟨_, hdeg_pos, hq_eq⟩ := hdegW_fr v.val (V v.val) (h_V v.val) aD ha_frob
    dsimp only at hq_eq
    have hdeg_rel : d₀ * w₀.degree = b_deg * (degW aD.val).toNat * cardD := by
      have hcard_w1 : Nat.card (IsLocalRing.ResidueField w₀.valSubring) = p ^ (d₀ * w₀.degree) := by
        have : FiniteDimensional k₀ w₀.residueField := LB4Liuxiv.finiteDimensional_residueField w₀ h₀
        change Nat.card w₀.residueField = _
        rw [Module.natCard_eq_pow_finrank (K := k₀), hk₀_card, ← pow_mul]; rfl
      have hcard_w2 : Nat.card (IsLocalRing.ResidueField w₀.valSubring) =
          p ^ (b_deg * (degW aD.val).toNat * cardD) := by
        rw [hcard_res, hq_eq, ← pow_mul, ← pow_mul, mul_assoc]
      exact Nat.pow_right_injective hp.out.one_lt (hcard_w1.symm.trans hcard_w2)
    have hdeg_rel_Q : (w₀.degree : ℚ) / (cardD : ℚ) = (degW aD.val : ℚ) * scaleQ := by
      have h1 : ((d₀ * w₀.degree : ℕ) : ℚ) = ((b_deg * (degW aD.val).toNat * cardD : ℕ) : ℚ) :=
        congrArg Nat.cast hdeg_rel
      simp only [Nat.cast_mul] at h1
      have htoNat : (((degW aD.val).toNat : ℕ) : ℚ) = (degW aD.val : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hdeg_pos.le
      rw [htoNat] at h1
      have hd₀_ne : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀_pos.ne'
      have hcardD_ne : (cardD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcardD_pos.ne'
      unfold scaleQ; field_simp [hd₀_ne, hcardD_ne]; linarith
    have hb_rel : b ^ M_den = b_c * b_z := by
      apply Subtype.ext; apply Units.ext
      change (b ^ M_den).val.val = b_c.val.val * b_z.val.val
      rw [show (b ^ M_den).val.val = b.val.val ^ M_den by
        simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val],
        hb_mat, hbc_mat, hbz_mat, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal]
      congr 1; funext i₁
      change (t_v ^ dg e i₁) ^ M_den = t_v ^ dg e_c i₁ * t_v ^ dg (eZ_of e) i₁
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ ht_ne]
      congr 1
      have hsum : dg e_c i₁ + dg (eZ_of e) i₁ = dg (e_c + eZ_of e) i₁ := by
        dsimp only [dg, pr]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        change w i₁ k₁ * e_c k₁ + w i₁ k₁ * eZ_of e k₁ = w i₁ k₁ * (e_c k₁ + eZ_of e k₁)
        ring
      rw [hsum, ← hsplit]
      dsimp only [dg, pr]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      change w i₁ k₁ * e k₁ * (M_den : ℤ) = w i₁ k₁ * ((M_den : ℤ) * e k₁)
      ring
    refine ⟨(δ (RestrictedProduct.mulSingle K v.val b)).toAdd, ?_, fun i => ?_⟩
    · rw [← hb_ψ, h_ψ_eq, MonoidHom.comp_apply]; rfl
    · have hδ_bz : (((δ (RestrictedProduct.mulSingle K v.val b_z)).toAdd i : ℤ) : ℚ) =
          (degW aD.val : ℚ) * (scaleQ * cZ (eZ e) i) := by
        have hspec := hcZ_spec (eZ e) α_v i
        rw [hNorm_αv, map_pow, toAdd_pow, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul,
          Int.cast_natCast, hdeg_αv, Int.cast_natCast] at hspec
        have hcardD_ne : (cardD : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcardD_pos.ne'
        calc (((δ (RestrictedProduct.mulSingle K v.val b_z)).toAdd i : ℤ) : ℚ)
            = ((w₀.degree : ℚ) * cZ (eZ e) i) / (cardD : ℚ) := by
              rw [← hspec, mul_div_cancel_left₀ _ hcardD_ne]
          _ = ((w₀.degree : ℚ) / (cardD : ℚ)) * cZ (eZ e) i := by ring
          _ = (degW aD.val : ℚ) * (scaleQ * cZ (eZ e) i) := by rw [hdeg_rel_Q]; ring
      have hδ_rel : (M_den : ℚ) * (((δ (RestrictedProduct.mulSingle K v.val b)).toAdd i : ℤ) : ℚ) =
          (((δ (RestrictedProduct.mulSingle K v.val b_z)).toAdd i : ℤ) : ℚ) := by
        have hm1 : RestrictedProduct.mulSingle K v.val b ^ M_den =
            RestrictedProduct.mulSingle K v.val b_c * RestrictedProduct.mulSingle K v.val b_z := by
          apply RestrictedProduct.ext
          intro v'
          rw [RestrictedProduct.pow_apply, RestrictedProduct.mul_apply]
          by_cases hv' : v' = v.val
          · subst v'
            simp [hb_rel]
          · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ hv']
        have hm2 := congrArg (fun x => (((δ x).toAdd i : ℤ) : ℚ)) hm1
        rw [map_pow, toAdd_pow, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
          map_mul, hδ_bc, one_mul] at hm2
        exact hm2
      have hM_ne : (M_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      calc (((δ (RestrictedProduct.mulSingle K v.val b)).toAdd i : ℤ) : ℚ)
          = (((δ (RestrictedProduct.mulSingle K v.val b_z)).toAdd i : ℤ) : ℚ) / (M_den : ℚ) := by
            rw [← hδ_rel, mul_div_cancel_left₀ _ hM_ne]
        _ = (degW aD.val : ℚ) * lamQ e i := by rw [hδ_bz]; unfold lamQ; ring
  -- Step 4d: Lift `lamQ` to `Z₀ ∈ Z(L)^Γ` and construct `η`!
  exact build_central_cocycle_from_slope p n r m F k ι w u D L σ τ R U gm W inertia fr
    (fun v => z v.val) (fun v => shift v.val) χ degW lamQ
    h_span_w h_span_u h_tor_L h_dual_pr hR h_center_L hdegW_add hdegW_gm
    (fun v g hg => by rcases hg with ⟨aD, rfl, ha⟩; exact (hdegW_fr v.val (V v.val) (h_V v.val) aD ha).1)
    (fun v g hg => by rcases hg with ⟨aD, ha, rfl⟩; exact hinert_gm v.val (V v.val) aD ha)
    hlamQ_add hlamQ_coroot hlamQ_R h_local_match

end MainTheorem
end V4WTDU
