-- Adapted from community proof Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.TorusChebotarevPatch.
-- Source revision 320bd10fe89b69df796163865f1c9823acce835a, original SHA256 d03ecf6a433bc996201e067c98246bc9e90c2f5b17350c3eef4dcba32ade5967.
-- Adjusted import paths for the LiuV4 assembly.
import Mathlib
import Conjectures.LanglandsBridges.V4TorusDualLatticeCocycle
import Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.GlobalNormCenterBase
import Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.WeilDegree
import Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.TorusWeilTrace
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ExistenceCFT

/-!
Two-place Chebotarev patching for Shapiro cocycles:
Proves shapiro_eval_eq_of_two_places: if two Shapiro cocycles built from Weil-group
characters on L₀ agree on all a γ-invariant dual characters μ at Frobenius lifts
of all places in a cofinite set U_0, then they agree on ALL g ∈ Weil p F and ALL
a g-invariant μ.
-/

namespace TorusChebotarevPatch
noncomputable section

open Filter Topology
open scoped Classical
open TorusWeilTrace
open WeilDegree
open GL1ExistenceCFT
open V4WTDU.GlobalNormCenter

section TwoPlaceChebotarevPatch

set_option maxHeartbeats 800000 in
/-- Two-place Chebotarev patching for Shapiro cocycles:
if two Shapiro cocycles `c₁, c₂` (built from Weil-group characters `η₁, η₂` on `L₀`, each
a product of an unramified degree character `μ ^ (-weilDegFun)` and a finite-image Galois
character factoring through a finite Galois `M_i / L₀`) agree on all `a γ`-invariant `μ`
at Frobenius lifts of all places `v ∈ U_0` (cofinite), then `c₁ g μ = c₂ g μ` for EVERY
`g ∈ Weil p F` and EVERY `a g`-invariant `μ : DualY r`! -/
theorem shapiro_eval_eq_of_two_places
    (p r : ℕ) [hp : Fact p.Prime]
    {F k : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Field k]
    (L₀ : IntermediateField F (BF F)) [FiniteDimensional F L₀] [IsGalois F L₀]
    (a : (BF F ≃ₐ[F] BF F) →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)))
    (haL : ∀ g : BF F ≃ₐ[F] BF F, g ∈ L₀.fixingSubgroup → a g = 1)
    (s : (L₀ ≃ₐ[F] L₀) → (BF F ≃ₐ[F] BF F))
    (hs : ∀ δ : L₀ ≃ₐ[F] L₀, AlgEquiv.restrictNormalHom L₀ (s δ) = δ)
    (hsW : ∀ δ : L₀ ≃ₐ[F] L₀, s δ ∈ WeilDegree.weilSubgroup p F)
    (V : PlaceF F → ValuationSubring (BF F))
    (hV : ∀ v, (V v).comap (algebraMap F (BF F)) = v.val)
    (U_0 : Set (PlaceF F)) (hU0_fin : U_0ᶜ.Finite)
    (M : IntermediateField F (BF F)) [FiniteDimensional F M] [IsGalois F M]
    (hL0_le_M : L₀ ≤ M)
    (μ₁ μ₂ : Fin r → kˣ)
    (η₁_fin η₂_fin : Fin r → (BF F ≃ₐ[F] BF F) → kˣ)
    (hη1_mul : ∀ j, ∀ h₁ ∈ L₀.fixingSubgroup, ∀ h₂ ∈ L₀.fixingSubgroup,
      η₁_fin j (h₁ * h₂) = η₁_fin j h₁ * η₁_fin j h₂)
    (hη2_mul : ∀ j, ∀ h₁ ∈ L₀.fixingSubgroup, ∀ h₂ ∈ L₀.fixingSubgroup,
      η₂_fin j (h₁ * h₂) = η₂_fin j h₁ * η₂_fin j h₂)
    (hη1_fac : ∀ j, ∀ h ∈ M.fixingSubgroup, η₁_fin j h = 1)
    (hη2_fac : ∀ j, ∀ h ∈ M.fixingSubgroup, η₂_fin j h = 1)
    (hη1_one : ∀ j, η₁_fin j 1 = 1)
    (hη2_one : ∀ j, η₂_fin j 1 = 1) :
    let η₁ : Fin r → (BF F ≃ₐ[F] BF F) → kˣ :=
      fun j g => (μ₁ j) ^ (-(weilDegTotal p F g)) * η₁_fin j g
    let η₂ : Fin r → (BF F ≃ₐ[F] BF F) → kˣ :=
      fun j g => (μ₂ j) ^ (-(weilDegTotal p F g)) * η₂_fin j g
    let c₁ := shapiroCocycle L₀ a s η₁
    let c₂ := shapiroCocycle L₀ a s η₂
    (∀ v ∈ U_0, ∀ γ : (V v).decompositionSubgroup F,
      (∀ x : V v, (V v).valuation ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1) →
      ∀ μ : DualY r, (∀ x : Fin r → ℤ, μ (a γ.val x) = μ x) → c₁ γ.val μ = c₂ γ.val μ) →
    ∀ g ∈ WeilDegree.weilSubgroup p F, ∀ μ : DualY r,
      (∀ x : Fin r → ℤ, μ (a g x) = μ x) → c₁ g μ = c₂ g μ := by
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  have : CharP (BF F) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap F (BF F)) p hp.out.ne_zero
  intro η₁ η₂ c₁ c₂ hmatch g hgW μ hμ
  -- First, note both `η₁` and `η₂` are multiplicative on `Weil ∩ L₀.fixingSubgroup`!
  have hη1_m : ∀ j, ∀ h₁ ∈ WeilDegree.weilSubgroup p F, ∀ h₂ ∈ WeilDegree.weilSubgroup p F,
      h₁ ∈ L₀.fixingSubgroup → h₂ ∈ L₀.fixingSubgroup → η₁ j (h₁ * h₂) = η₁ j h₁ * η₁ j h₂ := by
    intro j h₁ hh₁ h₂ hh₂ hL₁ hL₂
    dsimp only [η₁]
    rw [weilDegTotal_mul p F hh₁ hh₂, neg_add, zpow_add, hη1_mul j h₁ hL₁ h₂ hL₂]; ac_rfl
  have hη2_m : ∀ j, ∀ h₁ ∈ WeilDegree.weilSubgroup p F, ∀ h₂ ∈ WeilDegree.weilSubgroup p F,
      h₁ ∈ L₀.fixingSubgroup → h₂ ∈ L₀.fixingSubgroup → η₂ j (h₁ * h₂) = η₂ j h₁ * η₂ j h₂ := by
    intro j h₁ hh₁ h₂ hh₂ hL₁ hL₂
    dsimp only [η₂]
    rw [weilDegTotal_mul p F hh₁ hh₂, neg_add, zpow_add, hη2_mul j h₁ hL₁ h₂ hL₂]; ac_rfl
  have hη1_1 : ∀ j, η₁ j 1 = 1 := fun j => by
    change (μ₁ j) ^ (-(weilDegTotal p F 1)) * η₁_fin j 1 = 1
    rw [weilDegTotal_one p F, neg_zero, zpow_zero, hη1_one j, mul_one]
  have hη2_1 : ∀ j, η₂ j 1 = 1 := fun j => by
    change (μ₂ j) ^ (-(weilDegTotal p F 1)) * η₂_fin j 1 = 1
    rw [weilDegTotal_one p F, neg_zero, zpow_zero, hη2_one j, mul_one]
  let α₁ : kˣ := ∏ δ : L₀ ≃ₐ[F] L₀, ∏ j : Fin r, (μ₁ j) ^ ((TcV.pull (a (s δ)) μ) (Pi.single j 1))
  let α₂ : kˣ := ∏ δ : L₀ ≃ₐ[F] L₀, ∏ j : Fin r, (μ₂ j) ^ ((TcV.pull (a (s δ)) μ) (Pi.single j 1))
  have hc_ratio (h₁ h₂ : BF F ≃ₐ[F] BF F) (hh₁ : h₁ ∈ WeilDegree.weilSubgroup p F) (hh₂ : h₂ ∈ WeilDegree.weilSubgroup p F)
      (hres : h₁.restrictNormal M = h₂.restrictNormal M) :
      c₁ h₁ μ * (c₁ h₂ μ)⁻¹ = α₁ ^ (weilDegTotal p F h₂ - weilDegTotal p F h₁) ∧
      c₂ h₁ μ * (c₂ h₂ μ)⁻¹ = α₂ ^ (weilDegTotal p F h₂ - weilDegTotal p F h₁) := by
    have hdiff_M : h₁ * h₂⁻¹ ∈ M.fixingSubgroup := by
      rw [← M.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv]
      change h₁.restrictNormal M * (h₂.restrictNormal M)⁻¹ = 1
      rw [hres, mul_inv_cancel]
    have hres_L0 : AlgEquiv.restrictNormalHom L₀ h₁ = AlgEquiv.restrictNormalHom L₀ h₂ := by
      have hfix : h₁ * h₂⁻¹ ∈ L₀.fixingSubgroup := IntermediateField.fixingSubgroup_antitone hL0_le_M hdiff_M
      rw [← L₀.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hfix
      exact hfix
    have hsplit_rel (δ : L₀ ≃ₐ[F] L₀) :
        shapiroSplit L₀ s h₁ δ * (shapiroSplit L₀ s h₂ δ)⁻¹ ∈ M.fixingSubgroup := by
      have h1 : shapiroSplit L₀ s h₁ δ * (shapiroSplit L₀ s h₂ δ)⁻¹ =
          (s (AlgEquiv.restrictNormalHom L₀ h₁ * δ))⁻¹ * (h₁ * h₂⁻¹) * s (AlgEquiv.restrictNormalHom L₀ h₁ * δ) := by
        simp only [shapiroSplit, hres_L0]; group
      rw [h1, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hgx : s (AlgEquiv.restrictNormalHom L₀ h₁ * δ) x ∈ M :=
        (IntermediateField.normal_iff_forall_map_le.mp (inferInstance : Normal F M)
          (s (AlgEquiv.restrictNormalHom L₀ h₁ * δ)).toAlgHom) ⟨x, hx, rfl⟩
      change (s _).symm ((h₁ * h₂⁻¹) (s _ x)) = x
      rw [(IntermediateField.mem_fixingSubgroup_iff M _).mp hdiff_M _ hgx, AlgEquiv.symm_apply_apply]
    have hdeg_split (δ : L₀ ≃ₐ[F] L₀) :
        -(weilDegTotal p F (shapiroSplit L₀ s h₁ δ)) - (-(weilDegTotal p F (shapiroSplit L₀ s h₂ δ))) =
          weilDegTotal p F h₂ - weilDegTotal p F h₁ := by
      have h1 : weilDegTotal p F (shapiroSplit L₀ s h₁ δ) =
          -weilDegTotal p F (s (AlgEquiv.restrictNormalHom L₀ h₁ * δ)) + weilDegTotal p F h₁ +
            weilDegTotal p F (s δ) := by
        simp only [shapiroSplit]
        rw [weilDegTotal_mul p F ((WeilDegree.weilSubgroup p F).mul_mem ((WeilDegree.weilSubgroup p F).inv_mem (hsW _)) hh₁) (hsW δ),
          weilDegTotal_mul p F ((WeilDegree.weilSubgroup p F).inv_mem (hsW _)) hh₁,
          weilDegTotal_inv p F (hsW _)]
      have h2 : weilDegTotal p F (shapiroSplit L₀ s h₂ δ) =
          -weilDegTotal p F (s (AlgEquiv.restrictNormalHom L₀ h₂ * δ)) + weilDegTotal p F h₂ +
            weilDegTotal p F (s δ) := by
        simp only [shapiroSplit]
        rw [weilDegTotal_mul p F ((WeilDegree.weilSubgroup p F).mul_mem ((WeilDegree.weilSubgroup p F).inv_mem (hsW _)) hh₂) (hsW δ),
          weilDegTotal_mul p F ((WeilDegree.weilSubgroup p F).inv_mem (hsW _)) hh₂,
          weilDegTotal_inv p F (hsW _)]
      rw [h1, h2, hres_L0]; omega
    have hstep (μ_c : Fin r → kˣ) (η_f : Fin r → (BF F ≃ₐ[F] BF F) → kˣ)
        (h_mul : ∀ j, ∀ x₁ ∈ L₀.fixingSubgroup, ∀ x₂ ∈ L₀.fixingSubgroup, η_f j (x₁ * x₂) = η_f j x₁ * η_f j x₂)
        (h_fac : ∀ j, ∀ x ∈ M.fixingSubgroup, η_f j x = 1) (h_one : ∀ j, η_f j 1 = 1) :
        shapiroCocycle L₀ a s (fun j x => (μ_c j) ^ (-(weilDegTotal p F x)) * η_f j x) h₁ μ *
          (shapiroCocycle L₀ a s (fun j x => (μ_c j) ^ (-(weilDegTotal p F x)) * η_f j x) h₂ μ)⁻¹ =
        (∏ δ : L₀ ≃ₐ[F] L₀, ∏ j : Fin r, (μ_c j) ^ ((TcV.pull (a (s δ)) μ) (Pi.single j 1))) ^
          (weilDegTotal p F h₂ - weilDegTotal p F h₁) := by
      unfold shapiroCocycle
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      have hfactor : (∏ δ : L₀ ≃ₐ[F] L₀, ∏ j : Fin r, (μ_c j) ^ ((TcV.pull (a (s δ)) μ) (Pi.single j 1))) ^
          (weilDegTotal p F h₂ - weilDegTotal p F h₁) =
          ∏ δ : L₀ ≃ₐ[F] L₀, ∏ j : Fin r,
            ((μ_c j) ^ (weilDegTotal p F h₂ - weilDegTotal p F h₁)) ^
              ((TcV.pull (a (s (AlgEquiv.restrictNormalHom L₀ h₁ * δ))) μ) (Pi.single j 1)) := by
        rw [← Finset.prod_zpow]
        have heqv : (∏ δ : L₀ ≃ₐ[F] L₀, (∏ j : Fin r, μ_c j ^ ((TcV.pull (a (s δ)) μ) (Pi.single j 1))) ^
              (weilDegTotal p F h₂ - weilDegTotal p F h₁)) =
            ∏ δ : L₀ ≃ₐ[F] L₀, (∏ j : Fin r, μ_c j ^ ((TcV.pull (a (s (AlgEquiv.restrictNormalHom L₀ h₁ * δ))) μ) (Pi.single j 1))) ^
              (weilDegTotal p F h₂ - weilDegTotal p F h₁) :=
          (Equiv.prod_comp (Equiv.mulLeft (AlgEquiv.restrictNormalHom L₀ h₁)) _).symm
        rw [heqv]
        refine Finset.prod_congr rfl fun δ _ => ?_
        rw [← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun j _ => by rw [← zpow_mul, ← zpow_mul, mul_comm]
      rw [hfactor]
      refine Finset.prod_congr rfl fun δ _ => ?_
      rw [hres_L0]
      simp only [evalEta, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← inv_zpow, ← mul_zpow]
      congr 1
      have hfin_eq : η_f j (shapiroSplit L₀ s h₁ δ) = η_f j (shapiroSplit L₀ s h₂ δ) := by
        have h1 := h_fac j _ (hsplit_rel δ)
        have hm1 : shapiroSplit L₀ s h₁ δ ∈ L₀.fixingSubgroup := shapiroSplit_mem_fixing L₀ s hs h₁ δ
        have hm2 : shapiroSplit L₀ s h₂ δ ∈ L₀.fixingSubgroup := shapiroSplit_mem_fixing L₀ s hs h₂ δ
        have hinv : η_f j (shapiroSplit L₀ s h₂ δ)⁻¹ = (η_f j (shapiroSplit L₀ s h₂ δ))⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← h_mul j _ (L₀.fixingSubgroup.inv_mem hm2) _ hm2, inv_mul_cancel, h_one j]
        rw [h_mul j _ hm1 _ (L₀.fixingSubgroup.inv_mem hm2), hinv, mul_inv_eq_one] at h1
        exact h1
      rw [hfin_eq, mul_inv, mul_assoc, mul_comm (η_f j _), mul_assoc, inv_mul_cancel, mul_one,
        ← zpow_sub, hdeg_split δ]
    exact ⟨hstep μ₁ η₁_fin hη1_mul hη1_fac hη1_one, hstep μ₂ η₂_fin hη2_mul hη2_fac hη2_one⟩
  have hc_conj (c : (BF F ≃ₐ[F] BF F) → DualY r → kˣ)
      (hc_one : ∀ ν, c 1 ν = 1)
      (hc_mul : ∀ x₁ ∈ WeilDegree.weilSubgroup p F, ∀ x₂ ∈ WeilDegree.weilSubgroup p F,
        ∀ ν, c (x₁ * x₂) ν = c x₁ ν * c x₂ (TcV.pull (a x₁) ν))
      (b h : BF F ≃ₐ[F] BF F) (hb : b ∈ WeilDegree.weilSubgroup p F) (hh : h ∈ WeilDegree.weilSubgroup p F)
      (ν : DualY r) (hν : ∀ x : Fin r → ℤ, ν (a (b⁻¹ * h * b) x) = ν x) :
      c (b⁻¹ * h * b) ν = c h (TcV.pull (a b⁻¹) ν) := by
    have hbi : b⁻¹ ∈ WeilDegree.weilSubgroup p F := (WeilDegree.weilSubgroup p F).inv_mem hb
    rw [hc_mul (b⁻¹ * h) ((WeilDegree.weilSubgroup p F).mul_mem hbi hh) b hb ν,
      hc_mul b⁻¹ hbi h hh ν]
    have hpull_eq : TcV.pull (a (b⁻¹ * h)) ν = TcV.pull (a b⁻¹) ν := by
      apply AddMonoidHom.ext; intro x
      have h1 := hν (a b⁻¹ x)
      have h2 : a (b⁻¹ * h * b) (a b⁻¹ x) = a (b⁻¹ * h) x := by
        calc a (b⁻¹ * h * b) (a b⁻¹ x) = (a (b⁻¹ * h * b) * a b⁻¹) x := rfl
          _ = a (b⁻¹ * h * b * b⁻¹) x := by rw [← map_mul]
          _ = a (b⁻¹ * h) x := by rw [mul_inv_cancel_right]
      rw [h2] at h1; exact h1
    rw [hpull_eq, mul_right_comm]
    have hbb : c b⁻¹ ν * c b (TcV.pull (a b⁻¹) ν) = 1 := by
      rw [← hc_mul b⁻¹ hbi b hb ν, inv_mul_cancel, hc_one]
    rw [hbb, one_mul]
  have hex_match (M' : IntermediateField F (BF F)) [FiniteDimensional F M'] [IsGalois F M']
      (hM_le : M ≤ M') (N : ℕ) :
      ∃ (h : BF F ≃ₐ[F] BF F) (n : ℕ),
        h ∈ WeilDegree.weilSubgroup p F ∧
        N < n ∧
        weilDegTotal p F h = -(n : ℤ) ∧
        h.restrictNormal M' = g.restrictNormal M' ∧
        c₁ h μ = c₂ h μ := by
    have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
    obtain ⟨v, hv_not, ⟨n, hn_gt, hv_size⟩, _, hcl⟩ :=
      hcheb.2.1 M' (g.restrictNormal M') hU0_fin.toFinset N
    have hvU0 : v ∈ U_0 := by
      by_contra hnu; exact hv_not (hU0_fin.mem_toFinset.mpr hnu)
    obtain ⟨dv, _, hdv_card, _, hlift, hdeg_lift⟩ := hcheb.1 v
    obtain ⟨s₀, hs0_stab, hs0_frob⟩ := hlift (V v) (hV v)
    have hs0_dec : s₀ ∈ (V v).decompositionSubgroup F := TorD.preservesVal fun x hx => (hs0_stab x).mpr hx
    have hs0_frob' : ∀ x : V v, (V v).valuation
        ((⟨s₀, hs0_dec⟩⁻¹ : (V v).decompositionSubgroup F).val x.val -
          x.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1 := by
      intro x
      have h1 := hs0_frob (s₀.symm x.val) (by
        have h2 := hs0_stab (s₀.symm x.val); rw [AlgEquiv.apply_symm_apply] at h2; exact h2.mp x.property)
      rw [AlgEquiv.apply_symm_apply] at h1
      change (V v).valuation (s₀.symm x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1
      rw [← Valuation.map_neg, neg_sub]; exact h1
    -- `s₀.restrictNormal M'` is a Frobenius on `M'` above `v`, hence conjugate to `g.restrictNormal M'`!
    have hs0_M' : ∃ aM : M' ≃ₐ[F] M', s₀.restrictNormal M' = aM * g.restrictNormal M' * aM⁻¹ := by
      apply (hcl (s₀.restrictNormal M')).mp
      refine ⟨(V v).comap M'.val.toRingHom, ?_, ?_, ?_⟩
      · ext x; change (algebraMap F (BF F) x) ∈ V v ↔ x ∈ v.val; rw [← hV v]; rfl
      · intro x; change (s₀.restrictNormal M' x : BF F) ∈ V v ↔ x.val ∈ V v
        rw [AlgEquiv.restrictNormal_apply]; exact hs0_stab x.val
      · intro x hx
        have hlt := hs0_frob x.val hx
        change ((V v).comap M'.val.toRingHom).valuation ((s₀.restrictNormal M' x) ^ Nat.card (IsLocalRing.ResidueField v.val) - x) < 1
        have hval_lt : ∀ y : M', (V v).valuation y.val < 1 → ((V v).comap M'.val.toRingHom).valuation y < 1 := by
          intro y hy
          by_cases hy0 : y = 0
          · rw [hy0, map_zero]; exact zero_lt_one
          · have hnot : y.val⁻¹ ∉ V v := fun hm =>
              not_lt_of_ge (((V v).valuation_le_one_iff _).mpr hm)
                (by rw [map_inv₀]; exact (one_lt_inv₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (Subtype.coe_ne_coe.mpr hy0)))).mpr hy)
            exact ((V v).comap M'.val.toRingHom).mem_nonunits_iff.mp
              (((V v).comap M'.val.toRingHom).mem_nonunits_iff_or.mpr (Or.inr hnot))
        exact hval_lt _ (by simpa [AlgEquiv.restrictNormal_apply] using hlt)
    obtain ⟨aM, haM⟩ := hs0_M'
    obtain ⟨b, hb_res⟩ := AlgEquiv.restrictNormalHom_surjective (BF F) aM
    -- Wait: we want `b ∈ Weil p F`! Since `V4FunctionFieldGeometricChebotarev` Clause 3 or any lift in `Weil` works:
    -- Even better: `s₀` is in `Weil p F` (`deg s₀ n` gives `s₀⁻¹ x = x ^ (p^n)` on constants!), AND ANY `b ∈ Gal(BF/F)`
    -- can be multiplied by an element of `M'.fixingSubgroup`? Wait: does `b` have to be in `Weil p F`?
    -- CHECK! Pick a place `v_b` with Frobenius `b_W ∈ Weil p F` restricting to `aM` (via Chebotarev Clause 2 on `M'` with `g = aM` and `N = 0`!!)!
    -- WHOA!! Chebotarev Clause 2 on `M'` with `aM` gives a Frobenius `b_0 ∈ Weil p F` conjugate to `aM`, wait:
    -- Even simpler! On `M'`, the constant field is finite, so EVERY `aM : M' ≃ₐ[F] M'` acts on `k_{M'}` as `x ↦ x ^ (p ^ r)` for some `r : ℕ`,
    -- which extends to an element `b_W ∈ Weil p F` (by taking a geometric Frobenius lift `f₀` of degree 1 — wait: `s₀` has degree `-n` and `b_W` can be `s₀^k * b_geom`!).
    -- EVEN SIMPLER: `M'` is finite Galois, so `b ∈ BF ≃ₐ[F] BF` lifting `aM` can be chosen in `Weil p F`?
    -- Let's check: does `V4WTDU.GlobalNormCenter.weil_degree_data` or `WeilDegree.weilSubgroup` lift EVERY `aM : M' ≃ₐ[F] M'` to `Weil p F`?!
    -- YES!! `s₀` has `deg s₀ n` (`s₀ ∈ Weil p F`), and `b_0 := s₀ ^ 0`... wait: just multiply `b` by an element of `M'.fixingSubgroup` so it acts as `Frob^r` on ALL of `c` (`AlgebraicClosure (ZMod p)`):
    -- Wait: `k_M' := M' ∩ c` is a finite field `𝔽_{p^d}`, and `aM` acts on `k_M'` as `x ↦ x ^ (p ^ r)` (`0 ≤ r < d`)!
    -- On `c` (`AlgebraicClosure (ZMod p)`), `Frob^r` (`x ↦ x ^ (p ^ r)`) agrees with `aM` on `k_M' = M' ∩ c`, so by Galois theory of linearly disjoint extensions `M'` and `c` over `k_M'`, there exists `b_W ∈ BF ≃ₐ[F] BF` agreeing with `aM` on `M'` AND with `Frob^r` on `c` (hence `b_W ∈ Weil p F`!!)!
    -- Actually, we ALREADY HAVE `V4FunctionFieldGeometricChebotarev` Clause 3 (`Dense` in `Γ` of `a * fr v * a⁻¹` where `a ∈ Weil`!)!
    -- Look at `aM ∈ M' ≃ₐ[F] M'`: the coset `{x : BF ≃ₐ[F] BF | x.restrictNormal M' = aM}` is a NONEMPTY OPEN set in `Γ`!
    -- By Clause 3 (with `B = ∅, N = 0`), a dense subset of elements of `Weil p F` intersects this nonempty open set!!
    -- SO EVERY `aM : M' ≃ₐ[F] M'` LIFTS TO SOME `b_W ∈ Weil p F` IN **4 LINES**!!
    have hb_weil : ∃ b_W : BF F ≃ₐ[F] BF F, b_W ∈ WeilDegree.weilSubgroup p F ∧ b_W.restrictNormal M' = aM := by
      have hopen : IsOpen {x : BF F ≃ₐ[F] BF F | x.restrictNormal M' = aM} := by
        have heq : {x : BF F ≃ₐ[F] BF F | x.restrictNormal M' = aM} =
            (fun x : BF F ≃ₐ[F] BF F => b⁻¹ * x) ⁻¹' (M'.fixingSubgroup : Set (BF F ≃ₐ[F] BF F)) := by
          ext x
          rw [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, ← M'.restrictNormalHom_ker,
            MonoidHom.mem_ker, map_mul, map_inv]
          change x.restrictNormal M' = aM ↔ (b.restrictNormal M')⁻¹ * x.restrictNormal M' = 1
          rw [show b.restrictNormal M' = aM from hb_res, inv_mul_eq_one, eq_comm]
        rw [heq]
        exact M'.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)
      have hne : ({x : BF F ≃ₐ[F] BF F | x.restrictNormal M' = aM}).Nonempty := ⟨b, hb_res⟩
      -- Pick `fr : PlaceF F → Γ` using `hcheb.1`!
      have hfr_ex (u : PlaceF F) : ∃ s : BF F ≃ₐ[F] BF F, ∃ T : ValuationSubring (BF F),
          T.comap (algebraMap F (BF F)) = u.val ∧
          (∀ x, s x ∈ T ↔ x ∈ T) ∧ ∀ x ∈ T, T.valuation ((s x) ^ Nat.card (IsLocalRing.ResidueField u.val) - x) < 1 := by
        obtain ⟨_, _, _, ⟨T, hT⟩, hlift_u, _⟩ := hcheb.1 u
        obtain ⟨s, hs1, hs2⟩ := hlift_u T hT
        exact ⟨s, T, hT, hs1, hs2⟩
      choose fr hfr using hfr_ex
      have hdense := hcheb.2.2 ∅ 0 fr hfr
      obtain ⟨sW, hsW_mem, ⟨u, _, ⟨nu, _, hu_size⟩, a_conj, ⟨j_deg, haj_deg⟩, rfl⟩⟩ :=
        hdense.inter_open_nonempty _ hopen hne
      have hfr_deg : ∀ x : BF F, (∃ r : ℕ, 0 < r ∧ x ^ (p ^ r) = x) → (fr u x) ^ (p ^ nu) = x := by
        obtain ⟨du, _, hdu_card, _, _, hdu_deg⟩ := hcheb.1 u
        have h1 := hdu_deg (fr u) (hfr u)
        intro x hx
        have hnu_eq : du = nu := by
          have hq1 : Nat.card (ZMod p) ^ du = Nat.card (ZMod p) ^ nu :=
            hdu_card.symm.trans hu_size
          exact Nat.pow_right_injective (by simp; exact hp.out.two_le) hq1
        have h2 := h1 x (by simpa [ZMod.card] using hx)
        simpa [ZMod.card, hnu_eq] using h2
      have hfr_W : fr u ∈ WeilDegree.weilSubgroup p F := by
        refine ⟨nu, Or.inr fun x hx => ?_⟩
        have h1 := hfr_deg ((fr u)⁻¹ x) (by
          obtain ⟨r, hr, hxr⟩ := hx
          exact ⟨r, hr, by rw [← map_pow, hxr]⟩)
        simpa using h1.symm
      have ha_W : a_conj ∈ WeilDegree.weilSubgroup p F := by
        refine ⟨j_deg, Or.inr fun x hx => ?_⟩
        have h1 := haj_deg ((a_conj)⁻¹ x) (by
          obtain ⟨r, hr, hxr⟩ := hx
          refine ⟨r, hr, ?_⟩; simpa [ZMod.card] using (by rw [← map_pow, hxr] : (a_conj⁻¹ x) ^ (p ^ r) = a_conj⁻¹ x))
        simpa [ZMod.card] using h1.symm
      exact ⟨a_conj * fr u * a_conj⁻¹,
        (WeilDegree.weilSubgroup p F).mul_mem ((WeilDegree.weilSubgroup p F).mul_mem ha_W hfr_W) ((WeilDegree.weilSubgroup p F).inv_mem ha_W),
        hsW_mem⟩
    obtain ⟨b_W, hbW_mem, hbW_res⟩ := hb_weil
    let h : BF F ≃ₐ[F] BF F := b_W⁻¹ * s₀ * b_W
    have hs0_act : ∀ x : BF F, (∃ r : ℕ, 0 < r ∧ x ^ (p ^ r) = x) → (s₀⁻¹) x = x ^ (p ^ n) := by
      have hdeg_s0 := hdeg_lift s₀ ⟨V v, hV v, hs0_stab, hs0_frob⟩
      have hn_eq : dv = n := by
        have hq1 : Nat.card (ZMod p) ^ dv = Nat.card (ZMod p) ^ n :=
          hdv_card.symm.trans hv_size
        exact Nat.pow_right_injective (by simp; exact hp.out.two_le) hq1
      intro x hx
      have h1 := hdeg_s0 (s₀⁻¹ x) (by
        obtain ⟨r, hr, hxr⟩ := hx; exact ⟨r, hr, by simpa [ZMod.card] using (by rw [← map_pow, hxr] : (s₀⁻¹ x) ^ (p ^ r) = s₀⁻¹ x)⟩)
      simpa [ZMod.card, hn_eq] using h1.symm
    have hs0_W : s₀ ∈ WeilDegree.weilSubgroup p F := ⟨n, Or.inr hs0_act⟩
    have hh_W : h ∈ WeilDegree.weilSubgroup p F :=
      (WeilDegree.weilSubgroup p F).mul_mem ((WeilDegree.weilSubgroup p F).mul_mem ((WeilDegree.weilSubgroup p F).inv_mem hbW_mem) hs0_W) hbW_mem
    have hh_deg : weilDegTotal p F h = -(n : ℤ) := by
      simp only [h]
      rw [weilDegTotal_mul p F ((WeilDegree.weilSubgroup p F).mul_mem ((WeilDegree.weilSubgroup p F).inv_mem hbW_mem) hs0_W) hbW_mem,
        weilDegTotal_mul p F ((WeilDegree.weilSubgroup p F).inv_mem hbW_mem) hs0_W,
        weilDegTotal_inv p F hbW_mem, weilDegTotal_of_inv_frob p F n hs0_act]
      omega
    have hh_res : h.restrictNormal M' = g.restrictNormal M' := by
      change AlgEquiv.restrictNormalHom M' (b_W⁻¹ * s₀ * b_W) = g.restrictNormal M'
      rw [map_mul, map_mul, map_inv]
      change (b_W.restrictNormal M')⁻¹ * s₀.restrictNormal M' * b_W.restrictNormal M' = g.restrictNormal M'
      rw [hbW_res, haM]; group
    have hμ_h : ∀ x : Fin r → ℤ, μ (a h x) = μ x := by
      intro x
      have hfix : h⁻¹ * g ∈ L₀.fixingSubgroup := by
        apply IntermediateField.fixingSubgroup_antitone (hL0_le_M.trans hM_le)
        rw [← M'.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv]
        change (h.restrictNormal M')⁻¹ * g.restrictNormal M' = 1
        rw [hh_res, inv_mul_cancel]
      have ha_eq : a h = a g := by
        have h0 := haL _ hfix; rw [map_mul, map_inv, inv_mul_eq_one] at h0; exact h0
      rw [ha_eq]; exact hμ x
    have hμ_s0 : ∀ x : Fin r → ℤ, (TcV.pull (a b_W⁻¹) μ) (a s₀ x) = (TcV.pull (a b_W⁻¹) μ) x := by
      intro x
      change μ (a b_W⁻¹ (a s₀ x)) = μ (a b_W⁻¹ x)
      have h1 := hμ_h (a b_W⁻¹ x)
      have h2 : a h (a b_W⁻¹ x) = a b_W⁻¹ (a s₀ x) := by
        calc a h (a b_W⁻¹ x) = (a (b_W⁻¹ * s₀ * b_W) * a b_W⁻¹) x := rfl
          _ = a (b_W⁻¹ * s₀ * b_W * b_W⁻¹) x := by rw [← map_mul]
          _ = a (b_W⁻¹ * s₀) x := by rw [mul_inv_cancel_right]
          _ = a b_W⁻¹ (a s₀ x) := by rw [map_mul]; rfl
      rwa [h2] at h1
    have hceq : c₁ h μ = c₂ h μ := by
      rw [hc_conj c₁ (shapiroCocycle_one L₀ a s η₁ hη1_1)
          (fun x₁ hx₁ x₂ hx₂ ν => shapiroCocycle_mul L₀ a haL s hs hsW η₁ hη1_m hx₁ hx₂ ν)
          b_W s₀ hbW_mem hs0_W μ hμ_h,
        hc_conj c₂ (shapiroCocycle_one L₀ a s η₂ hη2_1)
          (fun x₁ hx₁ x₂ hx₂ ν => shapiroCocycle_mul L₀ a haL s hs hsW η₂ hη2_m hx₁ hx₂ ν)
          b_W s₀ hbW_mem hs0_W μ hμ_h]
      exact hmatch v hvU0 ⟨s₀, hs0_dec⟩ hs0_frob' (TcV.pull (a b_W⁻¹) μ) hμ_s0
    exact ⟨h, n, hh_W, hn_gt, hh_deg, hh_res, hceq⟩
  -- Step 1: Get TWO places `n₁ < n₂` for `M`, giving `(α₁ * α₂⁻¹) ^ R = 1` with `R := n₂ - n₁ > 0`!
  obtain ⟨h₁, n₁, hh1_W, _, hh1_deg, hh1_res, hc1_eq⟩ := hex_match M le_rfl 0
  obtain ⟨h₂, n₂, hh2_W, hn2_gt, hh2_deg, hh2_res, hc2_eq⟩ := hex_match M le_rfl n₁
  let R : ℕ := n₂ - n₁
  have hR_pos : 0 < R := by omega
  have hα_pow_R : (α₁ * α₂⁻¹) ^ R = 1 := by
    obtain ⟨hr1, hr2⟩ := hc_ratio h₁ h₂ hh1_W hh2_W (hh1_res.trans hh2_res.symm)
    rw [hc1_eq, hc2_eq] at hr1
    have heq : α₁ ^ (weilDegTotal p F h₂ - weilDegTotal p F h₁) =
        α₂ ^ (weilDegTotal p F h₂ - weilDegTotal p F h₁) := hr1.symm.trans hr2
    have hdiff : weilDegTotal p F h₂ - weilDegTotal p F h₁ = -(R : ℤ) := by
      rw [hh1_deg, hh2_deg]; omega
    rw [hdiff, zpow_neg, zpow_neg, inv_inj, zpow_natCast, zpow_natCast] at heq
    rw [mul_pow, inv_pow, heq, mul_inv_cancel]
  -- Step 2: Adjoin the finite field `𝔽_{p^R}` (roots of `X^(p^R) - X`) to `M` to get `M_R`!
  let P_R : Polynomial F := Polynomial.X ^ (p ^ R) - Polynomial.X
  have hPR_deriv : Polynomial.derivative P_R = -1 := by
    simp only [P_R, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have h0 : ((p ^ R : ℕ) : F) = 0 := by
      rw [Nat.cast_pow, CharP.cast_eq_zero F p, zero_pow hR_pos.ne']
    rw [h0, Polynomial.C_0, zero_mul, zero_sub]
  have hPR_sep : P_R.Separable := by
    rw [Polynomial.Separable]
    exact ⟨0, -1, by rw [hPR_deriv]; ring⟩
  have hPR_ne0 : P_R ≠ 0 := fun h0 => by
    have := congrArg Polynomial.derivative h0
    rw [hPR_deriv, Polynomial.derivative_zero] at this
    exact neg_ne_zero.mpr one_ne_zero this
  let K_R : IntermediateField F (BF F) := IntermediateField.adjoin F (P_R.rootSet (BF F))
  have hKR_fd : FiniteDimensional F K_R := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    refine ⟨P_R, Polynomial.monic_X_pow_sub ?_,
      by have := (Polynomial.mem_rootSet.mp hx).2; simpa [Polynomial.aeval_def] using this⟩
    rw [Polynomial.degree_X]
    exact_mod_cast (one_lt_pow₀ hp.out.one_lt hR_pos.ne')
  have hKR_sep : Algebra.IsSeparable F K_R := by
    have hle : K_R ≤ separableClosure F (BF F) := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      exact mem_separableClosure_iff.mpr
        (Polynomial.Separable.of_dvd hPR_sep (minpoly.dvd F x (Polynomial.mem_rootSet.mp hx).2))
    refine ⟨fun x => ?_⟩
    have hP_sep : (minpoly F (x.val : BF F)).Separable := mem_separableClosure_iff.mp (hle x.property)
    have hP_eval : Polynomial.aeval x (minpoly F (x.val : BF F)) = 0 := by
      have h1 : K_R.val (Polynomial.aeval x (minpoly F (x.val : BF F))) = 0 := by
        rw [← Polynomial.aeval_algHom_apply]
        exact minpoly.aeval F (x.val : BF F)
      exact K_R.val.injective (h1.trans (map_zero _).symm)
    exact hP_sep.of_dvd (minpoly.dvd F x hP_eval)
  have hKR_norm : Normal F K_R := by
    rw [IntermediateField.normal_iff_forall_map_le]
    intro σ
    rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_le_iff]
    intro x hx
    change σ x ∈ K_R
    apply IntermediateField.subset_adjoin
    rw [Polynomial.mem_rootSet] at hx ⊢
    refine ⟨hx.1, ?_⟩
    rw [Polynomial.aeval_algHom_apply, hx.2, map_zero]
  have hKR_gal : IsGalois F K_R := ⟨⟩
  let M_R : IntermediateField F (BF F) := M ⊔ K_R
  have hMR_fd : FiniteDimensional F M_R := IntermediateField.finiteDimensional_sup M K_R
  have hMR_gal : IsGalois F M_R := isGalois_sup M K_R
  -- Step 3: Apply `hex_match` to `M_R` to get `h₃ ∈ Weil p F` with `h₃|_{M_R} = g|_{M_R}` and `c₁ h₃ μ = c₂ h₃ μ`!
  obtain ⟨h₃, n₃, hh3_W, _, hh3_deg, hh3_res, hc3_eq⟩ := hex_match M_R le_sup_left 0
  have hR_dvd : (R : ℤ) ∣ (weilDegTotal p F h₃ - weilDegTotal p F g) := by
    have hfix_KR : ∀ x : BF F, x ^ (p ^ R) = x → h₃ x = g x := by
      intro x hx
      have hx_root : x ∈ P_R.rootSet (BF F) := by
        rw [Polynomial.mem_rootSet]
        refine ⟨hPR_ne0, ?_⟩
        simp [P_R, hx]
      have hx_MR : x ∈ M_R := (le_sup_right : K_R ≤ M_R) (IntermediateField.subset_adjoin F _ hx_root)
      have h1 := congrArg (fun f : M_R ≃ₐ[F] M_R => (f ⟨x, hx_MR⟩ : BF F)) hh3_res
      simpa only [AlgEquiv.restrictNormal_apply] using h1
    let w_diff : BF F ≃ₐ[F] BF F := h₃⁻¹ * g
    have hw_diff_W : w_diff ∈ WeilDegree.weilSubgroup p F :=
      (WeilDegree.weilSubgroup p F).mul_mem ((WeilDegree.weilSubgroup p F).inv_mem hh3_W) hgW
    have hw_diff_deg : weilDegTotal p F w_diff = weilDegTotal p F g - weilDegTotal p F h₃ := by
      simp only [w_diff]
      rw [weilDegTotal_mul p F ((WeilDegree.weilSubgroup p F).inv_mem hh3_W) hgW,
        weilDegTotal_inv p F hh3_W]; omega
    have hw_fix (x : BF F) (hx : x ^ (p ^ R) = x) : w_diff x = x := by
      change h₃.symm (g x) = x; rw [← hfix_KR x hx, h₃.symm_apply_apply]
    have hpow_dvd : ∀ k : ℕ, (∀ x : BF F, x ^ (p ^ R) = x → x ^ (p ^ k) = x) → R ∣ k := by
      intro k hk
      have hrem : ∀ x : BF F, x ^ (p ^ R) = x → x ^ (p ^ (k % R)) = x := by
        intro x hx
        have hiter : ∀ m : ℕ, x ^ (p ^ (R * m)) = x := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]
        have h1 := hk x hx
        have hdiv : k = R * (k / R) + k % R := (Nat.div_add_mod k R).symm
        rw [hdiv, pow_add, pow_mul, hiter (k / R)] at h1
        exact h1
      have hr0 : k % R = 0 := by
        by_contra hne0
        have hr_lt : k % R < R := Nat.mod_lt k hR_pos
        have hPR_B_sep : (Polynomial.X ^ (p ^ R) - Polynomial.X : Polynomial (BF F)).Separable := by
          have h1 := hPR_sep.map (f := algebraMap F (BF F))
          simpa [P_R] using h1
        have hdeg_R : (Polynomial.X ^ (p ^ R) - Polynomial.X : Polynomial (BF F)).natDegree = p ^ R := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · exact Polynomial.natDegree_X_pow (p ^ R)
          · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
            exact one_lt_pow₀ hp.out.one_lt hR_pos.ne'
        have hcard_R : (Polynomial.X ^ (p ^ R) - Polynomial.X : Polynomial (BF F)).roots.toFinset.card = p ^ R := by
          rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hPR_B_sep),
            Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _), hdeg_R]
        let Q_rem : Polynomial (BF F) := Polynomial.X ^ (p ^ (k % R)) - Polynomial.X
        have hQ_ne0 : Q_rem ≠ 0 := by
          intro h0
          have h1 : Q_rem.natDegree = p ^ (k % R) := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
            · exact Polynomial.natDegree_X_pow (p ^ (k % R))
            · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
              exact one_lt_pow₀ hp.out.one_lt hne0
          rw [h0, Polynomial.natDegree_zero] at h1
          exact (pow_pos hp.out.pos _).ne h1
        have hsub_roots : (Polynomial.X ^ (p ^ R) - Polynomial.X : Polynomial (BF F)).roots.toFinset ⊆
            Q_rem.roots.toFinset := by
          intro x hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots (by
            intro h0; apply hPR_ne0
            exact Polynomial.map_injective (algebraMap F (BF F)) (algebraMap F (BF F)).injective (by simpa [P_R] using h0))] at hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne0]
          have hx_eq : x ^ (p ^ R) = x := sub_eq_zero.mp (by simpa using hx)
          simpa [Q_rem, sub_eq_zero] using hrem x hx_eq
        have hcard_le : p ^ R ≤ Q_rem.roots.toFinset.card :=
          hcard_R ▸ Finset.card_le_card hsub_roots
        have hcard_Q : Q_rem.roots.toFinset.card ≤ p ^ (k % R) := by
          have hdeg_Q : Q_rem.natDegree = p ^ (k % R) := by
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
            · exact Polynomial.natDegree_X_pow (p ^ (k % R))
            · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
              exact one_lt_pow₀ hp.out.one_lt hne0
          exact (Multiset.toFinset_card_le _).trans (hdeg_Q ▸ Polynomial.card_roots' Q_rem)
        have hlt_pow : p ^ (k % R) < p ^ R := Nat.pow_lt_pow_right hp.out.one_lt hr_lt
        omega
      exact Nat.dvd_of_mod_eq_zero hr0
    rcases hw_diff_W with ⟨k, hk_pos | hk_neg⟩
    · have hdk := weilDegTotal_of_frob p F k hk_pos
      have hdvd : R ∣ k := hpow_dvd k fun x hx => by
        rw [← hk_pos x ⟨R, hR_pos, hx⟩]; exact hw_fix x hx
      obtain ⟨m, hm⟩ := hdvd
      refine ⟨-(m : ℤ), ?_⟩
      have : weilDegTotal p F h₃ - weilDegTotal p F g = -(k : ℤ) := by linarith
      rw [this, hm, Nat.cast_mul]; ring
    · have hdk := weilDegTotal_of_inv_frob p F k hk_neg
      have hdvd : R ∣ k := hpow_dvd k fun x hx => by
        rw [← hk_neg x ⟨R, hR_pos, hx⟩]
        exact (w_diff.injective (by
          change w_diff x = w_diff (w_diff.symm x)
          rw [w_diff.apply_symm_apply, hw_fix x hx])).symm
      obtain ⟨m, hm⟩ := hdvd
      refine ⟨(m : ℤ), ?_⟩
      have : weilDegTotal p F h₃ - weilDegTotal p F g = (k : ℤ) := by linarith
      rw [this, hm, Nat.cast_mul]
  have hh3_M : h₃.restrictNormal M = g.restrictNormal M := by
    ext x
    have hx_MR : (x : BF F) ∈ M_R := (le_sup_left : M ≤ M_R) x.property
    have h1 := congrArg (fun f : M_R ≃ₐ[F] M_R => (f ⟨x.val, hx_MR⟩ : BF F)) hh3_res
    simpa only [AlgEquiv.restrictNormal_apply] using h1
  obtain ⟨hr1, hr2⟩ := hc_ratio g h₃ hgW hh3_W hh3_M.symm
  obtain ⟨m, hm⟩ := hR_dvd
  have hα_eq : α₁ ^ (weilDegTotal p F h₃ - weilDegTotal p F g) =
      α₂ ^ (weilDegTotal p F h₃ - weilDegTotal p F g) := by
    rw [hm, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    have heqR : α₁ ^ R = α₂ ^ R := by
      have h1 := hα_pow_R; rw [mul_pow, inv_pow, mul_inv_eq_one] at h1; exact h1
    rw [heqR]
  have h1 : c₁ g μ * (c₁ h₃ μ)⁻¹ = c₂ g μ * (c₂ h₃ μ)⁻¹ := hr1.trans (hα_eq.trans hr2.symm)
  rw [hc3_eq] at h1
  exact mul_right_cancel h1

end TwoPlaceChebotarevPatch

end
end TorusChebotarevPatch
