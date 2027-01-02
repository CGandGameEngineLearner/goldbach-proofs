-- Adapted from community proof Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.GL1ExistenceArtinSchreier.
-- Source revision 320bd10fe89b69df796163865f1c9823acce835a, original SHA256 052387443c7d810959a789300e86cd4ded6bfd39cb488630f90fb51cee4e6f7c.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.GlobalNormCenterBase
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalAndReduction
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1PicardAndSUnits
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalFiltration
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ArtinSchreierNorm
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ReciprocityBridge
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1NormAndReciprocity
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1PrimeNorm
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ExistenceKummer

/-!
GL1 existence theorem in characteristic `p` (Artin-Schreier prime exponent `p`):
Proves `gl1_existence_char_p`: every locally constant idele class character `χ`
of exponent `p` unramified on cofinite `U` arises from an Artin-Schreier Galois
character `η : Aut F →* k_algˣ` unramified on all of `U`.

Proof ingredients (all previously established in our helper modules):
- `GL1LocalAndReduction.defect_stabilize_pow` (`ell (p D) - ell D = (p - 1) * weighted D`)
- `GL1LocalAndReduction.field_inter_completion_pows` (`F ∩ F_v^p = F^p`) +
  `GL1LocalFiltration.local_pows_isClosed` (`K_D = (O_Sˣ)^p`)
- `GL1PicardAndSUnits.sUnits_pow_quotient_card_char_p` (`|O_Sˣ / (O_Sˣ)^p| = p^(|S|-1)`)
- `GL1LocalFiltration.local_p_quotient_card` (`|F_vˣ / ((F_vˣ)^p · U_{p*kv+1})| = p * (|k|^deg(v))^((p-1)*kv)`)
- `GL1ArtinSchreierNorm.artin_schreier_local_norm_surj` + `GL1PrimeNorm.reciprocityChar_comp_norm_eq_one`
  (conductor bound: `χ_x` vanishes on `U_{p*kv+1}` for every `x ∈ L(p D)`)
- `GL1ExistenceKummer.card_hom_le_card_of_prime_exp` + two-set `S₁ ∩ S₂ = Uᶜ` patching.
-/

namespace GL1ExistenceArtinSchreier
noncomputable section

open Filter Topology
open scoped Classical
open LB4Liuxiv
open LB4Liuxiv.FunctionFieldWeakApproximation
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open LB4Liuxiv.FunctionFieldIdeleDegree
open LB4Liuxiv.FunctionFieldRiemannRochBounds
open GL1LocalAndReduction
open GL1PicardAndSUnits
open GL1LocalFiltration
open GL1ArtinSchreierNorm
open GL1ReciprocityBridge
open GL1NormAndReciprocity
open GL1PrimeNorm
open GL1ExistenceKummer
open V4WTDU.GlobalNormCenter

set_option maxHeartbeats 3200000 in
/-- Characteristic-`p` Artin-Schreier existence theorem for GL1 over global function fields:
every locally constant idele class character `χ` of exponent `p` unramified on cofinite `U`
arises from a finite-image Galois character `η : Aut F →* k_algˣ` of exponent `p`,
unramified on all of `U`, matching `χ` on Frobenius lifts at every `v ∈ U`. -/
theorem gl1_existence_char_p
    (p l : ℕ) [hp : Fact p.Prime] [hl : Fact l.Prime] (hp_ne_l : p ≠ l)
    (F k_alg : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [NormedField k_alg] [NormedAlgebra (Padic l) k_alg] [Algebra.IsAlgebraic (Padic l) k_alg]
    [IsAlgClosed k_alg] (ι : k_alg ≃+* ℂ)
    {k₀ : Type} [Field k₀] [Algebra k₀ F] [Algebra (RatFunc k₀) F]
    (h : IsGlobalFunctionField k₀ F)
    (W : PlaceF F → ValuationSubring (BF F))
    (hW : ∀ v, (W v).comap (algebraMap F (BF F)) = v.val)
    (U : Set (GlobalFunctionFieldPlace k₀ F)) (hUc : Uᶜ.Finite)
    (χ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ)
    (hχ_lc : IsLocallyConstant χ)
    (hχ_prin : ∀ x : Fˣ, χ (diagonalUnitsEmbedding h x) = 1)
    (hχ_unram : ∀ v ∈ U, ∀ u ∈ localUnits v, χ (ideleSingle k₀ F v u) = 1)
    (hχ_pow : ∀ a : (FunctionFieldAdeleRing k₀ F)ˣ, χ a ^ p = 1) :
    ∃ (L : IntermediateField F (BF F)) (_ : FiniteDimensional F L) (_ : IsGalois F L)
      (η : (BF F ≃ₐ[F] BF F) →* k_algˣ),
      (∀ g, g ∈ L.fixingSubgroup → η g = 1) ∧
      (∀ g, η g ^ p = 1) ∧
      (∀ v ∈ U, ∀ s ∈ (W (placeEquiv h v)).inertiaSubgroup F, η s.val = 1) ∧
      (∀ v ∈ U, ∀ γ : (W (placeEquiv h v)).decompositionSubgroup F,
        (∀ x : W (placeEquiv h v), (W (placeEquiv h v)).valuation
          ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1) →
        χ (ideleSingle k₀ F v (uniformizerAt h v)) = Units.map ι.toMonoidHom (η γ.val)) := by
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  have : CharP k₀ p :=
    ⟨fun n => by
      rw [← (algebraMap k₀ F).injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff F p]⟩
  have : CharP (BF F) p := charP_of_injective_algebraMap (algebraMap F (BF F)).injective p
  have : Finite k₀ := h.1
  have : CharZero k_alg := RingHom.charZero ι.toRingHom
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨ζ_k, hζk_ord⟩ := exists_prim_root_algClosed_charZero (K := k_alg) hp.out
  have hζk_pow : ζ_k ^ p = 1 := by rw [← hζk_ord]; exact pow_orderOf_eq_one ζ_k
  let embZ : ZMod p →+* BF F := ZMod.castHom (dvd_refl p) (BF F)
  -- Every root of `X^p - X = 0` in `BF F` is `embZ j` for a unique `j : ZMod p`!
  have hfp_mem (r : BF F) (hr : r ^ p - r = 0) : ∃! j : ZMod p, r = embZ j := by
    let P : Polynomial (BF F) := Polynomial.X ^ p - Polynomial.X
    have hP_deg : P.natDegree = p := by
      have hlt : (Polynomial.X : Polynomial (BF F)).natDegree < (Polynomial.X ^ p : Polynomial (BF F)).natDegree := by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hp.out.one_lt
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hP_ne : P ≠ 0 := fun h0 => hp.out.ne_zero (by rw [← hP_deg, h0, Polynomial.natDegree_zero])
    let S_r : Finset (BF F) := Finset.univ.image embZ
    have hSr_card : S_r.card = p := by
      rw [Finset.card_image_of_injective _ embZ.injective, Finset.card_univ, ZMod.card]
    have hr_in : r ∈ S_r := by
      by_contra hnot
      have hsub : (insert r S_r).val ≤ P.roots := by
        rw [Multiset.le_iff_subset (Finset.nodup _)]
        intro e he
        rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        rcases Finset.mem_insert.mp he with rfl | hS'
        · simpa [P] using hr
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS'
          simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow]
          have hj : j ^ p = j := by simp
          rw [hj, sub_self]
      have hcard := (Multiset.card_le_card hsub).trans (Polynomial.card_roots' P)
      rw [Finset.insert_val_of_notMem hnot, Multiset.card_cons, Finset.card_val, hSr_card, hP_deg] at hcard
      omega
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hr_in
    exact ⟨j, hj.symm, fun j' hj' => embZ.injective (hj'.symm.trans hj.symm)⟩
  -- Build Artin-Schreier character `η_as x : Aut F →* k_algˣ` and splitting field `L_as x` for every `x : F`!
  have has_build (x : F) :
      ∃ (L_x : IntermediateField F (BF F)) (_ : FiniteDimensional F L_x) (_ : IsGalois F L_x)
        (η_x : (BF F ≃ₐ[F] BF F) →* k_algˣ) (α_x : L_x),
        (α_x.val ^ p - α_x.val = algebraMap F (BF F) x) ∧
        (∀ g, η_x g = 1 ↔ g ∈ L_x.fixingSubgroup) ∧
        (∀ g, η_x g ^ p = 1) ∧
        ((∀ g, η_x g = 1) ∨ Nat.card (L_x ≃ₐ[F] L_x) = p) ∧
        (∀ α : BF F, α ^ p - α = algebraMap F (BF F) x →
          ∀ g : BF F ≃ₐ[F] BF F, ∀ j : ZMod p, g α - α = embZ j → η_x g = ζ_k ^ j.val) ∧
        (∀ v : GlobalFunctionFieldPlace k₀ F, x ∈ v.valSubring →
          ∀ s ∈ (W (placeEquiv h v)).inertiaSubgroup F, η_x s.val = 1) := by
    let P_x : Polynomial (BF F) := Polynomial.X ^ p - Polynomial.X - Polynomial.C (algebraMap F (BF F) x)
    have hPx_deg : P_x.degree ≠ 0 := by
      have hlt : (Polynomial.X + Polynomial.C (algebraMap F (BF F) x) : Polynomial (BF F)).natDegree <
          (Polynomial.X ^ p : Polynomial (BF F)).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · rw [Polynomial.natDegree_X]; exact hp.out.one_lt
        · rw [Polynomial.natDegree_C]; exact hp.out.pos
      have hnd : P_x.natDegree = p := by
        rw [show P_x = Polynomial.X ^ p - (Polynomial.X + Polynomial.C (algebraMap F (BF F) x)) by ring,
          Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le; have hpos := hp.out.pos; omega
    obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root P_x hPx_deg
    have hα_eq : α ^ p - α = algebraMap F (BF F) x := by
      simpa [P_x, Polynomial.IsRoot.def, sub_eq_zero] using hα_root
    have hdiff_fp (g : BF F ≃ₐ[F] BF F) : (g α - α) ^ p - (g α - α) = 0 := by
      rw [sub_pow_char, ← map_pow]
      have h1 : g (α ^ p) - g α = algebraMap F (BF F) x := by rw [← map_sub, hα_eq, g.commutes]
      linear_combination h1 - hα_eq
    let shiftOf (g : BF F ≃ₐ[F] BF F) : ZMod p := (hfp_mem (g α - α) (hdiff_fp g)).choose
    have hshift_spec (g : BF F ≃ₐ[F] BF F) : g α - α = embZ (shiftOf g) :=
      (hfp_mem (g α - α) (hdiff_fp g)).choose_spec.1
    have hshift_add (g₁ g₂ : BF F ≃ₐ[F] BF F) : shiftOf (g₁ * g₂) = shiftOf g₁ + shiftOf g₂ := by
      symm
      apply (hfp_mem ((g₁ * g₂) α - α) (hdiff_fp (g₁ * g₂))).choose_spec.2
      have hfixZ (j : ZMod p) : g₁ (embZ j) = embZ j := by
        change g₁ ((ZMod.castHom (dvd_refl p) (BF F)) j) = _
        have hcomp : g₁.toRingHom.comp embZ = embZ := Subsingleton.elim _ _
        exact DFunLike.congr_fun hcomp j
      have h1 : g₁ (g₂ α) - α = (g₁ α - α) + g₁ (g₂ α - α) := by rw [map_sub]; ring
      change g₁ (g₂ α) - α = embZ (shiftOf g₁ + shiftOf g₂)
      rw [h1, hshift_spec g₁, hshift_spec g₂, hfixZ, map_add]
    let η_x : (BF F ≃ₐ[F] BF F) →* k_algˣ :=
      { toFun := fun g => ζ_k ^ (shiftOf g).val
        map_one' := by
          have h0 : shiftOf 1 = 0 := by
            symm
            apply (hfp_mem ((1 : BF F ≃ₐ[F] BF F) α - α) (hdiff_fp 1)).choose_spec.2
            simp
          rw [h0, ZMod.val_zero, pow_zero]
        map_mul' := fun g₁ g₂ => by
          rw [hshift_add, ← pow_add]
          have hmod : (shiftOf g₁ + shiftOf g₂).val ≡ (shiftOf g₁).val + (shiftOf g₂).val [MOD p] := by
            rw [ZMod.val_add]; exact Nat.mod_modEq _ _
          rw [pow_inj_mod, hζk_ord]; exact hmod }
    let L_x : IntermediateField F (BF F) := IntermediateField.adjoin F ({α} : Set (BF F))
    have hLx_fd : FiniteDimensional F L_x :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
    have hα_sep : IsSeparable F α := by
      let Q_F : Polynomial F := Polynomial.X ^ p - Polynomial.X - Polynomial.C x
      have hQF_sep : Q_F.Separable := by
        have hderiv : Polynomial.derivative Q_F = -1 := by
          simp only [Q_F, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
          have hp0 : (p : F) = 0 := CharP.cast_eq_zero F p
          rw [hp0, map_zero, zero_mul, zero_sub]
        rw [Polynomial.Separable, hderiv]
        exact ⟨0, -1, by ring⟩
      exact hQF_sep.of_dvd (minpoly.dvd F α (by simp [Q_F, hα_eq]))
    have hLx_sep : Algebra.IsSeparable F L_x :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F (BF F)).mpr hα_sep
    have hLx_norm : Normal F L_x := by
      rw [IntermediateField.normal_iff_forall_map_le]
      intro σ
      rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨y, hy, rfl⟩
      rw [Set.mem_singleton_iff.mp hy]
      have hdiffσ : (σ α - α) ^ p - (σ α - α) = 0 := by
        rw [sub_pow_char, ← map_pow]
        have h1 : σ (α ^ p) - σ α = algebraMap F (BF F) x := by rw [← map_sub, hα_eq, σ.commutes]
        linear_combination h1 - hα_eq
      obtain ⟨j, hj, _⟩ := hfp_mem (σ α - α) hdiffσ
      have hga : σ α = α + embZ j := by linear_combination hj
      rw [hga]
      have hZ_mem : embZ j ∈ L_x := by
        have h1 : embZ j = algebraMap F (BF F) ((ZMod.castHom (dvd_refl p) F) j) :=
          DFunLike.congr_fun (Subsingleton.elim embZ ((algebraMap F (BF F)).comp (ZMod.castHom (dvd_refl p) F))) j
        rw [h1]; exact IntermediateField.algebraMap_mem L_x _
      exact add_mem (IntermediateField.subset_adjoin F {α} rfl) hZ_mem
    have hLx_gal : IsGalois F L_x := ⟨⟩
    have hdeg_or : (∀ g, η_x g = 1) ∨ Nat.card (L_x ≃ₐ[F] L_x) = p := by
      by_cases hall : ∀ g : BF F ≃ₐ[F] BF F, η_x g = 1
      · exact Or.inl hall
      · right
        push Not at hall
        obtain ⟨g₀, hg₀⟩ := hall
        have hsh0 : shiftOf g₀ ≠ 0 := fun h0 => hg₀ (by change ζ_k ^ (shiftOf g₀).val = 1; rw [h0, ZMod.val_zero, pow_zero])
        have hshift_eq_of_eq (s₁ s₂ : BF F ≃ₐ[F] BF F)
            (heq : AlgEquiv.restrictNormalHom L_x s₁ = AlgEquiv.restrictNormalHom L_x s₂) :
            shiftOf s₁ = shiftOf s₂ := by
          have hα_eqs : s₁ α = s₂ α := by
            have h1 := congrArg (fun f : L_x ≃ₐ[F] L_x => (f ⟨α, IntermediateField.subset_adjoin F {α} rfl⟩).val) heq
            simpa [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormal_apply] using h1
          symm
          apply (hfp_mem (s₁ α - α) (hdiff_fp s₁)).choose_spec.2
          rw [hα_eqs, hshift_spec s₂]
        let gHom : (L_x ≃ₐ[F] L_x) →* Multiplicative (ZMod p) :=
          { toFun := fun s => Multiplicative.ofAdd (shiftOf (AlgEquiv.restrictNormalHom_surjective (BF F) s).choose)
            map_one' := by
              apply Multiplicative.toAdd.injective
              rw [toAdd_ofAdd, toAdd_one]
              have h1 : shiftOf (AlgEquiv.restrictNormalHom_surjective (BF F) (1 : L_x ≃ₐ[F] L_x)).choose = shiftOf 1 :=
                hshift_eq_of_eq _ _ ((AlgEquiv.restrictNormalHom_surjective (BF F) (1 : L_x ≃ₐ[F] L_x)).choose_spec.trans (map_one _).symm)
              rw [h1]
              symm
              apply (hfp_mem ((1 : BF F ≃ₐ[F] BF F) α - α) (hdiff_fp 1)).choose_spec.2; simp
            map_mul' := fun s₁ s₂ => by
              apply Multiplicative.toAdd.injective
              rw [toAdd_ofAdd, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, ← hshift_add]
              apply hshift_eq_of_eq
              rw [map_mul, (AlgEquiv.restrictNormalHom_surjective (BF F) s₁).choose_spec,
                (AlgEquiv.restrictNormalHom_surjective (BF F) s₂).choose_spec,
                (AlgEquiv.restrictNormalHom_surjective (BF F) (s₁ * s₂)).choose_spec] }
        have hgHom_inj : Function.Injective gHom := by
          rw [injective_iff_map_eq_one]
          intro s hs
          have hsh : shiftOf (AlgEquiv.restrictNormalHom_surjective (BF F) s).choose = 0 := by
            have := congrArg Multiplicative.toAdd hs; simpa [gHom] using this
          have hα_fix : (AlgEquiv.restrictNormalHom_surjective (BF F) s).choose α = α := by
            have h1 := hshift_spec (AlgEquiv.restrictNormalHom_surjective (BF F) s).choose
            rw [hsh, map_zero, sub_eq_zero] at h1; exact h1
          have hfix_sub : (AlgEquiv.restrictNormalHom_surjective (BF F) s).choose ∈ L_x.fixingSubgroup := by
            rw [IntermediateField.mem_fixingSubgroup_iff]
            intro y hy
            have heq_hom : (AlgEquiv.restrictNormalHom_surjective (BF F) s).choose.toAlgHom.comp L_x.val = L_x.val := by
              apply IntermediateField.adjoin_algHom_ext
              rintro _ rfl; exact hα_fix
            exact DFunLike.congr_fun heq_hom ⟨y, hy⟩
          rw [← L_x.restrictNormalHom_ker, MonoidHom.mem_ker,
            (AlgEquiv.restrictNormalHom_surjective (BF F) s).choose_spec] at hfix_sub
          exact hfix_sub
        have hdvd : Nat.card (L_x ≃ₐ[F] L_x) ∣ p := by
          have h1 : Nat.card (L_x ≃ₐ[F] L_x) = Nat.card gHom.range :=
            Nat.card_congr (Equiv.ofBijective gHom.rangeRestrict
              ⟨fun a b h => hgHom_inj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩)
          have h2 : Nat.card gHom.range ∣ Nat.card (Multiplicative (ZMod p)) :=
            Subgroup.card_subgroup_dvd_card gHom.range
          rw [← h1, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h2
          exact h2
        rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | hp'
        · exfalso
          have hs1 : AlgEquiv.restrictNormalHom L_x g₀ = 1 := by
            have hsub := Nat.card_eq_one_iff_exists.mp h1
            obtain ⟨a, ha⟩ := hsub
            exact (ha _).trans (ha 1).symm
          have hsh : shiftOf g₀ = 0 := by
            have := hshift_eq_of_eq g₀ 1 (hs1.trans (map_one _).symm)
            rw [this]
            symm
            apply (hfp_mem ((1 : BF F ≃ₐ[F] BF F) α - α) (hdiff_fp 1)).choose_spec.2; simp
          exact hsh0 hsh
        · exact hp'
    refine ⟨L_x, hLx_fd, hLx_gal, η_x, ⟨α, IntermediateField.subset_adjoin F {α} rfl⟩,
      hα_eq, ?_, ?_, hdeg_or, ?_, ?_⟩
    · intro g
      constructor
      · intro h1
        have hsh : shiftOf g = 0 := by
          have hdvd := orderOf_dvd_of_pow_eq_one (show ζ_k ^ (shiftOf g).val = 1 from h1)
          rw [hζk_ord] at hdvd
          exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdvd (shiftOf g).val_lt)
        have hα_fix : g α = α := by
          have hs := hshift_spec g; rw [hsh, map_zero, sub_eq_zero] at hs; exact hs
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro y hy
        have heq_hom : g.toAlgHom.comp L_x.val = L_x.val := by
          apply IntermediateField.adjoin_algHom_ext
          rintro _ rfl; exact hα_fix
        exact DFunLike.congr_fun heq_hom ⟨y, hy⟩
      · intro hg
        have hgα : g α = α := (IntermediateField.mem_fixingSubgroup_iff L_x g).mp hg α
          (IntermediateField.subset_adjoin F {α} rfl)
        have h0 : shiftOf g = 0 := by
          symm
          apply (hfp_mem (g α - α) (hdiff_fp g)).choose_spec.2
          simp [hgα]
        change ζ_k ^ (shiftOf g).val = 1
        rw [h0, ZMod.val_zero, pow_zero]
    · intro g
      change (ζ_k ^ (shiftOf g).val) ^ p = 1
      rw [← pow_mul, mul_comm, pow_mul, hζk_pow, one_pow]
    · intro α' hα'_eq g j hj
      have hdiff_r : (α' - α) ^ p - (α' - α) = 0 := by
        rw [sub_pow_char]; linear_combination hα'_eq - hα_eq
      obtain ⟨m, hm, _⟩ := hfp_mem (α' - α) hdiff_r
      have hfixZ : g (embZ m) = embZ m :=
        DFunLike.congr_fun (Subsingleton.elim (g.toRingHom.comp embZ) embZ) m
      have hsame : g α - α = g α' - α' := by
        have h1 : α' = α + embZ m := by linear_combination hm
        rw [h1, map_add, hfixZ]; ring
      have heq_j : shiftOf g = j := by
        symm
        apply (hfp_mem (g α - α) (hdiff_fp g)).choose_spec.2
        rw [hsame, hj]
      change ζ_k ^ (shiftOf g).val = ζ_k ^ j.val
      rw [heq_j]
    · intro v hx_int s hs
      let V := W (placeEquiv h v)
      have hx_V : V.valuation (algebraMap F (BF F) x) ≤ 1 := by
        rw [V.valuation_le_one_iff]
        exact (SetLike.ext_iff.mp (hW (placeEquiv h v)) x).mpr hx_int
      have hα_V : V.valuation α ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hpow_gt : V.valuation α < V.valuation α ^ p := by
          have hp2 : 2 ≤ p := hp.out.two_le
          have h1 : V.valuation α ^ 1 < V.valuation α ^ p :=
            pow_lt_pow_right₀ hgt hp.out.one_lt
          simpa using h1
        have heq_v : V.valuation (α ^ p - α) = V.valuation α ^ p := by
          rw [sub_eq_add_neg, add_comm,
            V.valuation.map_add_eq_of_lt_right (by rw [Valuation.map_neg, map_pow]; exact hpow_gt), map_pow]
        rw [hα_eq] at heq_v
        have h1lt : 1 < V.valuation α ^ p := lt_trans hgt hpow_gt
        exact not_lt_of_ge hx_V (heq_v ▸ h1lt)
      have hα_mem : α ∈ V := (V.valuation_le_one_iff α).mp hα_V
      have hs_lt : V.valuation (s.val α - α) < 1 := by
        have hr : IsLocalRing.residue V (s • ⟨α, hα_mem⟩) = IsLocalRing.residue V ⟨α, hα_mem⟩ := by
          have h1 : MulSemiringAction.toRingAut (V.decompositionSubgroup F) (IsLocalRing.ResidueField V) s = 1 := hs
          exact congrArg (fun f : IsLocalRing.ResidueField V ≃+* IsLocalRing.ResidueField V =>
            f (IsLocalRing.residue V ⟨α, hα_mem⟩)) h1
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff] at hr
        exact hr
      have hsh0 : shiftOf s.val = 0 := by
        by_contra hne
        have hj_val : V.valuation (embZ (shiftOf s.val)) = 1 := by
          have h1 : embZ (shiftOf s.val) = algebraMap F (BF F) ((ZMod.castHom (dvd_refl p) F) (shiftOf s.val)) :=
            DFunLike.congr_fun (Subsingleton.elim embZ ((algebraMap F (BF F)).comp (ZMod.castHom (dvd_refl p) F))) _
          have h2 : (ZMod.castHom (dvd_refl p) F) (shiftOf s.val) =
              algebraMap k₀ F ((ZMod.castHom (dvd_refl p) k₀) (shiftOf s.val)) :=
            DFunLike.congr_fun (Subsingleton.elim _ ((algebraMap k₀ F).comp (ZMod.castHom (dvd_refl p) k₀))) _
          have hne_k : (ZMod.castHom (dvd_refl p) k₀) (shiftOf s.val) ≠ 0 :=
            (map_ne_zero_iff _ (ZMod.castHom (dvd_refl p) k₀).injective).mpr hne
          have htriv : v.valSubring.valuation (algebraMap k₀ F ((ZMod.castHom (dvd_refl p) k₀) (shiftOf s.val))) = 1 :=
            v.isTrivialOn.eq_one _ hne_k
          rw [h1, h2]
          have hle1 : V.valuation (algebraMap F (BF F) (algebraMap k₀ F ((ZMod.castHom (dvd_refl p) k₀) (shiftOf s.val)))) ≤ 1 := by
            rw [V.valuation_le_one_iff]
            exact (SetLike.ext_iff.mp (hW (placeEquiv h v)) _).mpr ((v.valSubring.valuation_le_one_iff _).mp htriv.le)
          have hle2 : V.valuation (algebraMap F (BF F) (algebraMap k₀ F ((ZMod.castHom (dvd_refl p) k₀) (shiftOf s.val))))⁻¹ ≤ 1 := by
            rw [← map_inv₀, V.valuation_le_one_iff]
            exact (SetLike.ext_iff.mp (hW (placeEquiv h v)) _).mpr
              ((v.valSubring.valuation_le_one_iff _).mp (by rw [map_inv₀, htriv, inv_one]))
          rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr ((map_ne_zero _).mpr ((map_ne_zero _).mpr hne_k))))] at hle2
          exact le_antisymm hle1 hle2
        rw [hshift_spec s.val] at hs_lt
        exact hs_lt.ne hj_val
      change ζ_k ^ (shiftOf s.val).val = 1
      rw [hsh0, ZMod.val_zero, pow_zero]
  choose L_as hLas_fd hLas_gal η_as α_as hαas_eq hηas_ker hηas_pow hLas_deg hηas_char hηas_unram using has_build
  have hηas_fac (x : F) (g : BF F ≃ₐ[F] BF F) (hg : g ∈ (L_as x).fixingSubgroup) : η_as x g = 1 :=
    (hηas_ker x g).mpr hg
  have hηas_add (x₁ x₂ : F) (g : BF F ≃ₐ[F] BF F) : η_as (x₁ + x₂) g = η_as x₁ g * η_as x₂ g := by
    have hdiff (x : F) : (g (α_as x).val - (α_as x).val) ^ p - (g (α_as x).val - (α_as x).val) = 0 := by
      rw [sub_pow_char, ← map_pow]
      have h1 : g ((α_as x).val ^ p) - g (α_as x).val = algebraMap F (BF F) x := by
        rw [← map_sub, hαas_eq x, g.commutes]
      linear_combination h1 - hαas_eq x
    obtain ⟨j₁, hj₁, _⟩ := hfp_mem _ (hdiff x₁)
    obtain ⟨j₂, hj₂, _⟩ := hfp_mem _ (hdiff x₂)
    have hsum_eq : ((α_as x₁).val + (α_as x₂).val) ^ p - ((α_as x₁).val + (α_as x₂).val) =
        algebraMap F (BF F) (x₁ + x₂) := by
      rw [add_pow_char, map_add]; linear_combination hαas_eq x₁ + hαas_eq x₂
    have hsum_g : g ((α_as x₁).val + (α_as x₂).val) - ((α_as x₁).val + (α_as x₂).val) = embZ (j₁ + j₂) := by
      rw [map_add, map_add]; linear_combination hj₁ + hj₂
    rw [hηas_char x₁ _ (hαas_eq x₁) g j₁ hj₁, hηas_char x₂ _ (hαas_eq x₂) g j₂ hj₂,
      hηas_char (x₁ + x₂) _ hsum_eq g (j₁ + j₂) hsum_g, ← pow_add]
    have hmod : (j₁ + j₂).val ≡ j₁.val + j₂.val [MOD p] := by rw [ZMod.val_add]; exact Nat.mod_modEq _ _
    rw [pow_inj_mod, hζk_ord]; exact hmod
  -- Core counting lemma for ANY nonempty `S ⊇ Uᶜ` with `Pic(O_S) = 0`:
  have hsolve_S (S : Finset (GlobalFunctionFieldPlace k₀ F))
      (hS_ne : S.Nonempty) (hUcS : Uᶜ ⊆ (S : Set (GlobalFunctionFieldPlace k₀ F)))
      (hS_pic : ∀ D : GlobalFunctionFieldPlace k₀ F →₀ ℤ,
        ∃ x : Fˣ, ∀ v ∉ S, divisor h (diagonalUnitsEmbedding h x) v = D v) :
      ∃ x : F,
        (∀ v ∉ S, x ∈ v.valSubring) ∧
        ∀ v ∉ S, ∀ γ : (W (placeEquiv h v)).decompositionSubgroup F,
          (∀ y : W (placeEquiv h v), (W (placeEquiv h v)).valuation
            ((γ⁻¹).val y.val - y.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1) →
          χ (ideleSingle k₀ F v (uniformizerAt h v)) = Units.map ι.toMonoidHom (η_as x γ.val) := by
    let Sc : Set (GlobalFunctionFieldPlace k₀ F) := (S : Set (GlobalFunctionFieldPlace k₀ F))ᶜ
    have hSc_fin : Scᶜ.Finite := by rw [compl_compl]; exact S.finite_toSet
    have hχ_unram_Sc : ∀ v ∉ S, ∀ u ∈ localUnits v, χ (ideleSingle k₀ F v u) = 1 :=
      fun v hvS u hu => hχ_unram v (by by_contra hnot; exact hvS (hUcS hnot)) u hu
    obtain ⟨n_χ, hnχ_Sc, _, hχ_van⟩ := exists_cong_kernel_of_locallyConstant (U := Sc) h hχ_lc hχ_unram_Sc
    -- Pick `v₀ ∈ S` and bound `N_max` so every `b ∈ sUnits h S \ (sUnits h S)^p` misses `(F_{v₀}ˣ)^p · U_{N_max}`!
    obtain ⟨v₀, hv₀S⟩ := hS_ne
    have hS_ne' : S.Nonempty := ⟨v₀, hv₀S⟩
    let PS : Subgroup (sUnits h S) := (powMonoidHom p : sUnits h S →* sUnits h S).range
    have hcard_OS : Nat.card (sUnits h S ⧸ PS) = p ^ (S.card - 1) :=
      sUnits_pow_quotient_card_char_p h S hS_ne'
    have hfin_OS : Finite (sUnits h S ⧸ PS) :=
      (Nat.card_pos_iff.mp (hcard_OS.symm ▸ pow_pos hp.out.pos _)).2
    have hsep_p (q : sUnits h S ⧸ PS) :
        ∃ N : ℕ, q ≠ 1 → ∀ b : sUnits h S, QuotientGroup.mk' PS b = q →
          ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v₀ ∉
            (powMonoidHom p : v₀.localFieldˣ →* v₀.localFieldˣ).range ⊔ congSubgroup h v₀ N := by
      by_cases hq1 : q = 1
      · exact ⟨0, fun h => (h hq1).elim⟩
      · obtain ⟨b₀, rfl⟩ := QuotientGroup.mk'_surjective PS q
        have hb₀_not : b₀ ∉ PS := fun hm => hq1 ((QuotientGroup.eq_one_iff b₀).mpr hm)
        have hb₀_not_Fp : ¬ ∃ c : F, c ^ p = b₀.val.val := by
          rintro ⟨c, hc⟩
          have hc0 : c ≠ 0 := fun h0 => b₀.val.ne_zero (by rw [← hc, h0, zero_pow hp.out.ne_zero])
          let cu : Fˣ := Units.mk0 c hc0
          have hcu_pow : cu ^ p = b₀.val := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hc)
          have hcu_mem : cu ∈ sUnits h S := by
            intro v hvS
            have h0 := b₀.property v hvS
            rw [divisor_apply, ← hcu_pow, map_pow, map_pow] at h0
            change ordAt h v ((ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h cu) v) ^ p) = 0 at h0
            rw [← zpow_natCast, ordAt_zpow] at h0
            exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hp.out.ne_zero)
          exact hb₀_not ⟨⟨cu, hcu_mem⟩, Subtype.ext hcu_pow⟩
        have hb₀_not_loc : ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b₀.val) v₀ ∉
            (powMonoidHom p : v₀.localFieldˣ →* v₀.localFieldˣ).range := by
          rintro ⟨y, hy⟩
          rw [powMonoidHom_apply] at hy
          have h1 : y.val ^ p = algebraMap F v₀.localField b₀.val.val := by
            rw [← Units.val_pow_eq_pow_val, hy]; rfl
          have : IsDiscreteValuationRing v₀.valSubring := LB4Liuxiv.isDiscreteValuationRing v₀ h
          obtain ⟨c, hc⟩ := field_inter_completion_pows v₀.valSubring (y := y.val) h1.symm
          exact hb₀_not_Fp ⟨c, hc.symm⟩
        have hclosed_p := local_pows_isClosed h v₀ hp.out.pos
        have hopen_c : IsOpen (((powMonoidHom p : v₀.localFieldˣ →* v₀.localFieldˣ).range : Set v₀.localFieldˣ)ᶜ) :=
          hclosed_p.isOpen_compl
        let b₀_loc := ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b₀.val) v₀
        have hpre_open : IsOpen ((fun u => b₀_loc * u) ⁻¹'
            (((powMonoidHom p : v₀.localFieldˣ →* v₀.localFieldˣ).range : Set v₀.localFieldˣ)ᶜ)) :=
          hopen_c.preimage (continuous_const.mul continuous_id)
        obtain ⟨N, _, hN_sub⟩ := exists_congSubgroup_le h v₀ hpre_open (by simpa [b₀_loc] using hb₀_not_loc)
        refine ⟨N, fun _ b hb_eq hmem => ?_⟩
        -- `b` and `b₀` differ by an element of `PS`, so `b_loc` and `b₀_loc` differ by a `p`-th power!
        have hdiff_PS : b₀⁻¹ * b ∈ PS := (QuotientGroup.eq_one_iff _).mp (by
          change QuotientGroup.mk' PS (b₀⁻¹ * b) = 1
          rw [map_mul, map_inv, hb_eq, inv_mul_cancel])
        obtain ⟨c, hc⟩ := hdiff_PS
        obtain ⟨x1, hx1, u1, hu1, hmul⟩ := Subgroup.mem_sup.mp hmem
        have hb0_mem : b₀_loc * u1⁻¹ ∈ (powMonoidHom p : v₀.localFieldˣ →* v₀.localFieldˣ).range := by
          have hc_loc : (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h c.val) v₀) ^ p =
              b₀_loc⁻¹ * ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v₀ := by
            have h1 := congrArg (fun z : sUnits h S => ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h z.val) v₀) hc
            rw [powMonoidHom_apply, Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_inv,
              map_pow, map_pow, map_mul, map_mul, map_inv, map_inv] at h1
            exact h1
          have heq : b₀_loc * u1⁻¹ = x1 * ((ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h c.val) v₀) ^ p)⁻¹ := by
            have h2 : ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v₀ = x1 * u1 := hmul.symm
            rw [hc_loc, h2, mul_inv, mul_inv, inv_inv, ← mul_assoc x1 b₀_loc, mul_comm x1 b₀_loc,
              mul_assoc b₀_loc, ← mul_assoc x1, mul_inv_cancel, one_mul]
          rw [heq]
          exact Subgroup.mul_mem _ hx1 (Subgroup.inv_mem _ ⟨_, rfl⟩)
        exact hN_sub ((congSubgroup h v₀ N).inv_mem hu1) hb0_mem
    choose N_sep hN_sep using hsep_p
    have : Fintype (sUnits h S ⧸ PS) := Fintype.ofFinite _
    let N_max : ℕ := Finset.univ.sup N_sep
    -- Build effective divisor `D₀` supported on `S` with `D₀ v ≥ max (n_χ v) 1` and `D₀ v₀ ≥ N_max`!
    let k0 : GlobalFunctionFieldPlace k₀ F → ℕ := fun v =>
      if v ∈ S then max (max (n_χ v) 1) (if v = v₀ then N_max else 0) else 0
    let D₀ : GlobalFunctionFieldPlace k₀ F →₀ ℤ :=
      ∑ v ∈ S, Finsupp.single v (k0 v : ℤ)
    have hD₀_apply (v : GlobalFunctionFieldPlace k₀ F) : D₀ v = (k0 v : ℤ) := by
      change (Finsupp.applyAddHom v) (∑ w ∈ S, Finsupp.single w (k0 w : ℤ)) = (k0 v : ℤ)
      rw [map_sum]
      change ∑ w ∈ S, (Finsupp.single w (k0 w : ℤ)) v = (k0 v : ℤ)
      by_cases hvS : v ∈ S
      · rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hne; exact Finsupp.single_eq_of_ne hne.symm
        · intro hnot; exact (hnot hvS).elim
      · rw [Finset.sum_eq_zero fun w hw => Finsupp.single_eq_of_ne (by rintro rfl; exact hvS hw)]
        simp [k0, hvS]
    have hD₀_eff : 0 ≤ D₀ := fun v => by rw [hD₀_apply]; exact Nat.cast_nonneg _
    -- Stabilize defect via `defect_stabilize_pow`!
    obtain ⟨m, hm_stab⟩ := defect_stabilize_pow h hp.out.one_lt D₀ hD₀_eff
    let D : GlobalFunctionFieldPlace k₀ F →₀ ℤ := (p ^ m) • D₀
    let kv (v : GlobalFunctionFieldPlace k₀ F) : ℕ := p ^ m * k0 v
    have hD_apply (v : GlobalFunctionFieldPlace k₀ F) : D v = (kv v : ℤ) := by
      change (p ^ m : ℕ) • D₀ v = (p ^ m * k0 v : ℕ)
      rw [hD₀_apply, nsmul_eq_mul, Nat.cast_mul]
    have hkv_ge_n (v : GlobalFunctionFieldPlace k₀ F) (hvS : v ∈ S) : n_χ v ≤ p * kv v + 1 := by
      have h1 : n_χ v ≤ k0 v := by
        dsimp only [k0]; rw [ite_eq_left hvS]; exact le_trans (le_max_left _ _) (le_max_left _ _)
      have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
      have h2 : k0 v ≤ kv v := Nat.le_mul_of_pos_left _ hpm
      have hp1 : 1 ≤ p := hp.out.pos
      nlinarith
    have hkv_ge_Nmax : N_max ≤ p * kv v₀ + 1 := by
      have h1 : N_max ≤ k0 v₀ := by
        dsimp only [k0]; rw [ite_eq_left hv₀S, ite_eq_left rfl]; exact le_max_right _ _
      have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
      have h2 : k0 v₀ ≤ kv v₀ := Nat.le_mul_of_pos_left _ hpm
      have hp1 : 1 ≤ p := hp.out.pos
      nlinarith
    -- Build target finite quotient `Q_D := ProdQ ⧸ diagQ.range`!
    let H_loc (v : GlobalFunctionFieldPlace k₀ F) : Subgroup v.localFieldˣ :=
      (powMonoidHom p : v.localFieldˣ →* v.localFieldˣ).range ⊔ congSubgroup h v (p * kv v + 1)
    let ProdQ := ∀ v : S, v.val.localFieldˣ ⧸ H_loc v.val
    let : CommGroup ProdQ := Pi.commGroup
    have hProdQ_fac (v : S) : Nat.card (v.val.localFieldˣ ⧸ H_loc v.val) =
        p * (Nat.card k₀ ^ v.val.degree) ^ ((p - 1) * kv v.val) :=
      local_p_quotient_card h v.val (kv v.val)
    have hProdQ_fin : Finite ProdQ := by
      have : ∀ v : S, Finite (v.val.localFieldˣ ⧸ H_loc v.val) := fun v =>
        (Nat.card_pos_iff.mp ((hProdQ_fac v).symm ▸ Nat.mul_pos hp.out.pos (pow_pos (pow_pos Nat.card_pos _) _))).2
      exact Pi.finite
    have hweighted_D : weighted D = ∑ v ∈ S, (v.degree : ℤ) * (kv v : ℤ) := by
      have hD_sum : D = ∑ v ∈ S, Finsupp.single v (kv v : ℤ) := by
        ext v
        rw [hD_apply]
        change (kv v : ℤ) = (Finsupp.applyAddHom v) (∑ w ∈ S, Finsupp.single w (kv w : ℤ))
        rw [map_sum]
        change (kv v : ℤ) = ∑ w ∈ S, (Finsupp.single w (kv w : ℤ)) v
        by_cases hvS : v ∈ S
        · rw [Finset.sum_eq_single v]
          · simp
          · intro w _ hne; exact Finsupp.single_eq_of_ne hne.symm
          · intro hnot; exact (hnot hvS).elim
        · rw [Finset.sum_eq_zero fun w hw => Finsupp.single_eq_of_ne (by rintro rfl; exact hvS hw)]
          simp [kv, k0, hvS]
      rw [hD_sum, map_sum]
      refine Finset.sum_congr rfl fun v _ => weighted_single v (kv v : ℤ)
    have hweighted_D_nn : 0 ≤ weighted D := by
      rw [hweighted_D]; exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hweighted_nat : (weighted D).toNat = ∑ v ∈ S, v.degree * kv v := by
      exact Int.ofNat.inj (by
        change ((weighted D).toNat : ℤ) = ((∑ v ∈ S, v.degree * kv v : ℕ) : ℤ)
        rw [Int.toNat_of_nonneg hweighted_D_nn, hweighted_D, Nat.cast_sum]
        exact Finset.sum_congr rfl fun v _ => (Nat.cast_mul _ _).symm)
    have hProdQ_card : Nat.card ProdQ =
        p ^ S.card * Nat.card k₀ ^ ((p - 1) * (weighted D).toNat) := by
      rw [Nat.card_pi]
      simp_rw [hProdQ_fac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      congr 1
      have hpow_prod : ∏ v : S, (Nat.card k₀ ^ v.val.degree) ^ ((p - 1) * kv v.val) =
          ∏ v ∈ S, Nat.card k₀ ^ (v.degree * ((p - 1) * kv v)) := by
        rw [Finset.prod_coe_sort S (fun v => (Nat.card k₀ ^ v.degree) ^ ((p - 1) * kv v))]
        refine Finset.prod_congr rfl fun v _ => by rw [← pow_mul]
      rw [hpow_prod, Finset.prod_pow_eq_pow_sum, hweighted_nat, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ => by ring
    let diagQ : sUnits h S →* ProdQ :=
      { toFun := fun b v => QuotientGroup.mk' (H_loc v.val) (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v.val)
        map_one' := by funext v; simp only [Subgroup.coe_one, map_one]; rfl
        map_mul' := fun b₁ b₂ => by
          funext v
          rw [Subgroup.coe_mul, map_mul, map_mul]
          exact map_mul (QuotientGroup.mk' (H_loc v.val)) _ _ }
    have hdiagQ_ker : diagQ.ker = PS := by
      apply le_antisymm
      · intro b hb
        by_contra hb_not
        let q := QuotientGroup.mk' PS b
        have hq_ne1 : q ≠ 1 := fun h1 => hb_not ((QuotientGroup.eq_one_iff b).mp h1)
        have hmem_v0 : ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v₀ ∈ H_loc v₀ := by
          have h1 := congrFun hb ⟨v₀, hv₀S⟩
          change QuotientGroup.mk' (H_loc v₀) _ = 1 at h1
          rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
        have hle_sup : H_loc v₀ ≤ (powMonoidHom p : v₀.localFieldˣ →* v₀.localFieldˣ).range ⊔
            congSubgroup h v₀ (N_sep q) :=
          sup_le_sup_left (congSubgroup_anti h v₀ ((Finset.le_sup (f := N_sep) (Finset.mem_univ q)).trans hkv_ge_Nmax)) _
        exact hN_sep q hq_ne1 b rfl (hle_sup hmem_v0)
      · rintro b ⟨c, rfl⟩
        ext v
        change QuotientGroup.mk' (H_loc v.val) (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h (c.val ^ p)) v.val) = 1
        rw [map_pow, map_pow]
        change QuotientGroup.mk' (H_loc v.val) ((ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h c.val) v.val) ^ p) = 1
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact Subgroup.mem_sup_left ⟨_, rfl⟩
    let Q_D := ProdQ ⧸ diagQ.range
    have hcard_im : Nat.card diagQ.range = p ^ (S.card - 1) := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange diagQ).toEquiv, hdiagQ_ker, hcard_OS]
    have hcard_QD : Nat.card Q_D = p * Nat.card k₀ ^ ((p - 1) * (weighted D).toNat) := by
      have hmul := Subgroup.card_mul_index diagQ.range
      change Nat.card diagQ.range * Nat.card Q_D = Nat.card ProdQ at hmul
      have hSc_pos : 1 ≤ S.card := Finset.Nonempty.card_pos hS_ne'
      rw [hProdQ_card, hcard_im, show p ^ S.card = p ^ (S.card - 1) * p by
        rw [← pow_succ, Nat.sub_add_cancel hSc_pos], mul_assoc] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos (S.card - 1)) hmul
    have hQD_exp : ∀ q : Q_D, q ^ p = 1 := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective diagQ.range q
      rw [← map_pow]
      suffices hx : x ^ p = 1 by rw [hx, map_one]
      ext v
      obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (H_loc v.val) (x v)
      change (x v) ^ p = 1
      rw [← hu, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_sup_left ⟨u, rfl⟩
    obtain ⟨hfin_hom, hcard_hom⟩ := card_hom_le_card_of_prime_exp hp.out hQD_exp
    -- Any locally constant idele class character `ψ` unramified on `Sc`, vanishing on `U_{p*kv+1}` for `v ∈ S`,
    -- with `ψ^p = 1`, induces a character `toQHom ψ : Q_D →* ℂˣ`, injectively!
    let toQHom (ψ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ)
        (hψ_lc : IsLocallyConstant ψ)
        (hψ_prin : ∀ x : Fˣ, ψ (diagonalUnitsEmbedding h x) = 1)
        (hψ_unram : ∀ v ∉ S, ∀ u ∈ localUnits v, ψ (ideleSingle k₀ F v u) = 1)
        (hψ_cond : ∀ v ∈ S, ∀ u ∈ congSubgroup h v (p * kv v + 1), ψ (ideleSingle k₀ F v u) = 1)
        (hψ_pow : ∀ a, ψ a ^ p = 1) : Q_D →* ℂˣ :=
      let prodMap : ProdQ →* ℂˣ :=
        { toFun := fun x => ∏ v : S,
            (QuotientGroup.lift (H_loc v.val) (ψ.comp (ideleSingle k₀ F v.val))
              (fun _ hu => by
                obtain ⟨_, ⟨w, rfl⟩, u2, hu2, rfl⟩ := Subgroup.mem_sup.mp hu
                rw [MonoidHom.mem_ker]
                change ψ (ideleSingle k₀ F v.val ((powMonoidHom p w) * u2)) = 1
                rw [powMonoidHom_apply, map_mul, map_mul, map_pow, map_pow, hψ_pow, one_mul,
                  hψ_cond v.val v.property u2 hu2])) (x v)
          map_one' := by
            change ∏ v : S, (QuotientGroup.lift (H_loc v.val) (ψ.comp (ideleSingle k₀ F v.val)) _) (1 : v.val.localFieldˣ ⧸ H_loc v.val) = 1
            exact Finset.prod_eq_one fun v _ => map_one _
          map_mul' := fun x y => by
            change ∏ v : S, (QuotientGroup.lift (H_loc v.val) (ψ.comp (ideleSingle k₀ F v.val)) _) (x v * y v) =
              (∏ v : S, (QuotientGroup.lift (H_loc v.val) (ψ.comp (ideleSingle k₀ F v.val)) _) (x v)) *
              (∏ v : S, (QuotientGroup.lift (H_loc v.val) (ψ.comp (ideleSingle k₀ F v.val)) _) (y v))
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun v _ => map_mul _ (x v) (y v) }
      QuotientGroup.lift diagQ.range prodMap fun _ ⟨b, hb⟩ => by
        rw [← hb]
        change ∏ v : S, ψ (ideleSingle k₀ F v.val (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v.val)) = 1
        rw [Finset.prod_coe_sort S (fun v => ψ (ideleSingle k₀ F v (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v))),
          ← map_prod]
        let rem := diagonalUnitsEmbedding h b.val *
          (∏ v ∈ S, ideleSingle k₀ F v (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v))⁻¹
        have hrem_one : ψ rem = 1 := by
          obtain ⟨n, hnSc, _, hvan⟩ := exists_cong_kernel_of_locallyConstant (U := Sc) h hψ_lc hψ_unram
          apply hvan rem
          intro v
          have hdiv := idele_div_finset_prod S (diagonalUnitsEmbedding h b.val)
          by_cases hvS : v ∈ S
          · rw [hdiv.1 v hvS]; exact (congSubgroup h v (n v)).one_mem
          · rw [hdiv.2 v hvS, hnSc v hvS]
            exact ⟨(ordAt_eq_zero_iff h v _).mp (b.property v hvS), fun h0 => (Nat.not_lt_zero 0 h0).elim⟩
        have heq_b : diagonalUnitsEmbedding h b.val =
            rem * ∏ v ∈ S, ideleSingle k₀ F v (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h b.val) v) := by
          simp [rem]
        have h1 := hψ_prin b.val
        rw [heq_b, map_mul, hrem_one, one_mul] at h1
        exact h1
    have htoQHom_eq (ψ₁ ψ₂ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ)
        (h₁_lc : IsLocallyConstant ψ₁) (h₁_prin : ∀ x : Fˣ, ψ₁ (diagonalUnitsEmbedding h x) = 1)
        (h₁_unram : ∀ v ∉ S, ∀ u ∈ localUnits v, ψ₁ (ideleSingle k₀ F v u) = 1)
        (h₁_cond : ∀ v ∈ S, ∀ u ∈ congSubgroup h v (p * kv v + 1), ψ₁ (ideleSingle k₀ F v u) = 1)
        (h₁_pow : ∀ a, ψ₁ a ^ p = 1)
        (h₂_lc : IsLocallyConstant ψ₂) (h₂_prin : ∀ x : Fˣ, ψ₂ (diagonalUnitsEmbedding h x) = 1)
        (h₂_unram : ∀ v ∉ S, ∀ u ∈ localUnits v, ψ₂ (ideleSingle k₀ F v u) = 1)
        (h₂_cond : ∀ v ∈ S, ∀ u ∈ congSubgroup h v (p * kv v + 1), ψ₂ (ideleSingle k₀ F v u) = 1)
        (h₂_pow : ∀ a, ψ₂ a ^ p = 1)
        (heq : toQHom ψ₁ h₁_lc h₁_prin h₁_unram h₁_cond h₁_pow =
          toQHom ψ₂ h₂_lc h₂_prin h₂_unram h₂_cond h₂_pow) :
        ∀ a : (FunctionFieldAdeleRing k₀ F)ˣ, ψ₁ a = ψ₂ a := by
      have hS_eq (v : GlobalFunctionFieldPlace k₀ F) (hvS : v ∈ S) (u : v.localFieldˣ) :
          ψ₁ (ideleSingle k₀ F v u) = ψ₂ (ideleSingle k₀ F v u) := by
        let xQ : ProdQ := fun w => if hw : w.val = v then QuotientGroup.mk' (H_loc w.val) (hw ▸ u) else 1
        have h1 := congrArg (fun f : Q_D →* ℂˣ => f (QuotientGroup.mk' diagQ.range xQ)) heq
        have heval (ψ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ)
            (h_lc : IsLocallyConstant ψ) (h_prin : ∀ x : Fˣ, ψ (diagonalUnitsEmbedding h x) = 1)
            (h_unram : ∀ v ∉ S, ∀ u ∈ localUnits v, ψ (ideleSingle k₀ F v u) = 1)
            (h_cond : ∀ v ∈ S, ∀ u ∈ congSubgroup h v (p * kv v + 1), ψ (ideleSingle k₀ F v u) = 1)
            (h_pow : ∀ a, ψ a ^ p = 1) :
            toQHom ψ h_lc h_prin h_unram h_cond h_pow (QuotientGroup.mk' diagQ.range xQ) = ψ (ideleSingle k₀ F v u) := by
          change ∏ w : S, (QuotientGroup.lift (H_loc w.val) (ψ.comp (ideleSingle k₀ F w.val)) _) (xQ w) = _
          rw [Finset.prod_eq_single ⟨v, hvS⟩]
          · simp only [xQ, dite_eq_left rfl]; rfl
          · intro w _ hne
            have hne' : w.val ≠ v := fun h => hne (Subtype.ext h)
            simp only [xQ, dite_eq_right_iff.mpr fun h => (hne' h).elim, map_one]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        rw [heval ψ₁ h₁_lc h₁_prin h₁_unram h₁_cond h₁_pow,
          heval ψ₂ h₂_lc h₂_prin h₂_unram h₂_cond h₂_pow] at h1
        exact h1
      intro a
      obtain ⟨x, hx⟩ := hS_pic (divisor h a)
      let a₁ := a * (diagonalUnitsEmbedding h x)⁻¹
      let prodS := ∏ v ∈ S, ideleSingle k₀ F v (ideleGroupEquiv k₀ F a₁ v)
      let rem := a₁ * prodS⁻¹
      have hrem_lu (v : GlobalFunctionFieldPlace k₀ F) :
          (v ∈ S → ideleGroupEquiv k₀ F rem v = 1) ∧ (v ∉ S → ideleGroupEquiv k₀ F rem v ∈ localUnits v) := by
        have hdiv := idele_div_finset_prod S a₁
        refine ⟨hdiv.1 v, fun hvS => ?_⟩
        rw [hdiv.2 v hvS, ← ordAt_eq_zero_iff h v]
        change ordAt h v (ideleGroupEquiv k₀ F a v * (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h x) v)⁻¹) = 0
        rw [ordAt_mul, ordAt_inv_eq h v, ← divisor_apply, ← divisor_apply, hx v hvS, add_neg_cancel]
      have hrem_van (ψ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ)
          (h_lc : IsLocallyConstant ψ)
          (h_unram : ∀ v ∉ S, ∀ u ∈ localUnits v, ψ (ideleSingle k₀ F v u) = 1) : ψ rem = 1 := by
        obtain ⟨n, hnSc, _, hvan⟩ := exists_cong_kernel_of_locallyConstant (U := Sc) h h_lc h_unram
        apply hvan rem
        intro v
        by_cases hvS : v ∈ S
        · rw [(hrem_lu v).1 hvS]; exact (congSubgroup h v (n v)).one_mem
        · rw [hnSc v hvS]; exact ⟨(hrem_lu v).2 hvS, fun h0 => (Nat.not_lt_zero 0 h0).elim⟩
      have ha_eq : a = diagonalUnitsEmbedding h x * (rem * prodS) := by simp [rem, a₁]
      rw [ha_eq]
      simp only [map_mul, h₁_prin x, h₂_prin x,
        hrem_van ψ₁ h₁_lc h₁_unram, hrem_van ψ₂ h₂_lc h₂_unram, one_mul]
      simp only [prodS, map_prod]
      exact Finset.prod_congr rfl fun v hvS => hS_eq v hvS _
    -- Build reciprocity characters `χ_x` for every `x ∈ space h (p • D)` and verify conductor bound!
    have hx_int_Sc (x : space h (p • D)) (v : GlobalFunctionFieldPlace k₀ F) (hvS : v ∉ S) :
        x.val ∈ v.valSubring := by
      by_cases hx0 : x.val = 0
      · rw [hx0]; exact v.valSubring.zero_mem
      · have hord := (mem_space_unit h (p • D) (Units.mk0 x.val hx0)).mp x.property v
        have hDv0 : (p • D) v = 0 := by
          change p • D v = 0; rw [hD_apply]; simp [kv, k0, hvS]
        rw [hDv0, zero_add, divisor_apply] at hord
        change 0 ≤ ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 x.val hx0)) at hord
        rw [← v.mem_localIntegers_iff]
        change Valued.v (algebraMap F v.localField x.val) ≤ 1
        have hle := val_eq_zpow_ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 x.val hx0))
        change Valued.v (algebraMap F v.localField x.val) = _ at hle
        rw [hle]
        obtain ⟨k_nat, hk_nat⟩ := Int.eq_ofNat_of_zero_le hord
        rw [hk_nat, zpow_natCast]
        exact pow_le_one₀ zero_le (val_uniformizerAt_lt_one h v).le
    have hrec_x (x : space h (p • D)) :=
      reciprocityChar_of_finite_galois p l hp_ne_l F k_alg ι h (L_as x.val) W hW Sc hSc_fin (η_as x.val)
        (hηas_fac x.val) (fun v hvSc s hs => hηas_unram x.val v (hx_int_Sc x v hvSc) s hs)
    choose χ_x hχx_lc hχx_prin hχx_unram hχx_frob using hrec_x
    have hχx_pow (x : space h (p • D)) (a : (FunctionFieldAdeleRing k₀ F)ˣ) : χ_x x a ^ p = 1 := by
      let ψ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ :=
        { toFun := fun z => χ_x x z ^ p, map_one' := by simp, map_mul' := fun a b => by rw [map_mul, mul_pow] }
      exact idele_char_eq_one_of_cofinite_vanish (χ := ψ) h hSc_fin
        ((hχx_lc x).comp (fun z : ℂˣ => z ^ p))
        (fun y => by change χ_x x (diagonalUnitsEmbedding h y) ^ p = 1; rw [hχx_prin x y, one_pow])
        (fun v hvSc u => by
          let k_ord := ordAt h v u
          let u0 : v.localFieldˣ := u * ((uniformizerAt h v) ^ k_ord)⁻¹
          have hu0 : u0 ∈ localUnits v := by
            rw [← ordAt_eq_zero_iff h v, ordAt_mul, ordAt_inv_eq h v, ordAt_zpow, ordAt_uniformizerAt, mul_one, add_neg_cancel]
          have hsplit : u = (uniformizerAt h v) ^ k_ord * u0 := by simp [u0]
          change χ_x x (ideleSingle k₀ F v u) ^ p = 1
          rw [hsplit, map_mul, map_zpow, map_mul, map_zpow, hχx_unram x v hvSc u0 hu0, mul_one]
          have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
          obtain ⟨_, _, _, _, hlift, _⟩ := hcheb.1 (placeEquiv h v)
          obtain ⟨s, hs_stab, hs_frob⟩ := hlift (W (placeEquiv h v)) (hW _)
          let sD : (W (placeEquiv h v)).decompositionSubgroup F :=
            ⟨s, TorD.preservesVal fun y hy => (hs_stab y).mpr hy⟩
          have hsD_frob : ∀ y : W (placeEquiv h v), (W (placeEquiv h v)).valuation
              ((sD⁻¹).val y.val - y.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1 := by
            intro y
            have h1 := hs_frob (s.symm y.val) (by
              have h2 := hs_stab (s.symm y.val); rw [AlgEquiv.apply_symm_apply] at h2; exact h2.mp y.property)
            rw [AlgEquiv.apply_symm_apply] at h1
            change (W (placeEquiv h v)).valuation (s.symm y.val - y.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1
            rw [← Valuation.map_neg, neg_sub]; exact h1
          rw [hχx_frob x v hvSc sD hsD_frob, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
            zpow_natCast, ← map_pow, hηas_pow x.val sD.val, map_one, one_zpow]) a
    -- Conductor bound: for every `x ∈ space h (p • D)` and `v ∈ S`, `χ_x x` vanishes on `congSubgroup h v (p * kv v + 1)`!
    have hχx_cond (x : space h (p • D)) (v : GlobalFunctionFieldPlace k₀ F) (hvS : v ∈ S)
        (u : v.localFieldˣ) (hu : u ∈ congSubgroup h v (p * kv v + 1)) :
        χ_x x (ideleSingle k₀ F v u) = 1 := by
      rcases hLas_deg x.val with htriv | hdeg_p
      · -- Trivial character: `χ_x x = 1` everywhere by Weak Approx on `Sc`!
        exact idele_char_eq_one_of_cofinite_vanish (χ := χ_x x) h hSc_fin (hχx_lc x) (hχx_prin x)
          (fun w hwSc u' => by
            let k_ord := ordAt h w u'
            let u0 : w.localFieldˣ := u' * ((uniformizerAt h w) ^ k_ord)⁻¹
            have hu0 : u0 ∈ localUnits w := by
              rw [← ordAt_eq_zero_iff h w, ordAt_mul, ordAt_inv_eq h w, ordAt_zpow, ordAt_uniformizerAt, mul_one, add_neg_cancel]
            have hsplit : u' = (uniformizerAt h w) ^ k_ord * u0 := by simp [u0]
            rw [hsplit, map_mul, map_zpow, map_mul, map_zpow, hχx_unram x w hwSc u0 hu0, mul_one]
            have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
            obtain ⟨_, _, _, _, hlift, _⟩ := hcheb.1 (placeEquiv h w)
            obtain ⟨s, hs_stab, hs_frob⟩ := hlift (W (placeEquiv h w)) (hW _)
            let sD : (W (placeEquiv h w)).decompositionSubgroup F :=
              ⟨s, TorD.preservesVal fun y hy => (hs_stab y).mpr hy⟩
            have hsD_frob : ∀ y : W (placeEquiv h w), (W (placeEquiv h w)).valuation
                ((sD⁻¹).val y.val - y.val ^ Nat.card (IsLocalRing.ResidueField w.valSubring)) < 1 := by
              intro y
              have h1 := hs_frob (s.symm y.val) (by
                have h2 := hs_stab (s.symm y.val); rw [AlgEquiv.apply_symm_apply] at h2; exact h2.mp y.property)
              rw [AlgEquiv.apply_symm_apply] at h1
              change (W (placeEquiv h w)).valuation (s.symm y.val - y.val ^ Nat.card (IsLocalRing.ResidueField w.valSubring)) < 1
              rw [← Valuation.map_neg, neg_sub]; exact h1
            rw [hχx_frob x w hwSc sD hsD_frob, htriv sD.val, map_one, one_zpow]) _
      · -- Prime degree `p` extension `E := L_as x.val`: apply `prime_galois_ideleNorm` + `artin_schreier_local_norm_surj`!
        let E := L_as x.val
        have : FiniteDimensional F E := hLas_fd x.val
        have : IsGalois F E := hLas_gal x.val
        obtain ⟨k_E, _, _, _, hE, _, _, _⟩ := mk_global_function_field p F E
        obtain ⟨Nm, hNm_cont, hNm_glob, hNm_unit, hNm_unif, hNm_loc⟩ :=
          prime_galois_ideleNorm p p hp.out h E hdeg_p hE W hW
        have hunram_E (w : GlobalFunctionFieldPlace k₀ F) (hwSc : w ∈ Sc) :
            ∀ s ∈ (W (placeEquiv h w)).inertiaSubgroup F, s.val ∈ E.fixingSubgroup :=
          fun s hs => (hηas_ker x.val s.val).mp (hηas_unram x.val w (hx_int_Sc x w hwSc) s hs)
        have hcomp_one : ∀ a : (FunctionFieldAdeleRing k_E E)ˣ, χ_x x (Nm a) = 1 :=
          reciprocityChar_comp_norm_eq_one p p hp.out ι h E hdeg_p hE W hW Sc hSc_fin hunram_E
            (η_as x.val) (hηas_fac x.val) (χ_x x) (hχx_lc x) (hχx_prin x) (hχx_unram x) (hχx_frob x)
            Nm hNm_cont hNm_glob hNm_unit hNm_unif
        let V := W (placeEquiv h v)
        let w₀ := placeAbove hE (placeEquiv h v) V (hW (placeEquiv h v)) 1
        have hdvd_d : Nat.card (TorD.dGal E V) ∣ p :=
          hdeg_p ▸ Subgroup.card_subgroup_dvd_card (TorD.dGal E V)
        rcases (Nat.dvd_prime hp.out).mp hdvd_d with h1 | hp'
        · have hbot : TorD.dGal E V = ⊥ := Subgroup.eq_bot_of_card_eq _ h1
          obtain ⟨y, hy⟩ := (hNm_loc v).1 hbot u
          rw [← hy, hcomp_one (ideleSingle k_E E w₀ y)]
        · have htop : TorD.dGal E V = ⊤ := Subgroup.eq_top_of_card_eq _ (hp'.trans hdeg_p.symm)
          obtain ⟨alg, halg_map, hfd_loc, hrank_loc, hNm_y⟩ := (hNm_loc v).2 htop
          let : Algebra v.localField w₀.localField := alg
          let α_loc : w₀.localField := algebraMap E w₀.localField (α_as x.val)
          have hα_loc_eq : α_loc ^ p - α_loc = algebraMap v.localField w₀.localField (algebraMap F v.localField x.val) := by
            rw [halg_map x.val]
            have hE_eq : (α_as x.val) ^ p - α_as x.val = algebraMap F E x.val :=
              Subtype.ext (by
                change (α_as x.val).val ^ p - (α_as x.val).val = algebraMap F (BF F) x.val
                exact hαas_eq x.val)
            rw [← hE_eq, map_sub, map_pow]
          have hα_loc_not : ∀ a : v.localField, algebraMap v.localField w₀.localField a ≠ α_loc := by
            intro a ha
            -- If `α_loc = algebraMap v.localField w₀.localField a`, then `α_loc` is fixed by `Gal(w₀/v)`,
            -- contradicting `|Gal(E/F)| = p` and `Gal(E/F) ↪ Gal(w₀/v)`!
            -- Even simpler: `E = F(α_as x.val)` has `finrank = p` and `a ∈ v.localField` satisfies `a^p - a = x`,
            -- so `X^p - X - x` splits into linear factors over `v.localField`, so `α_as x.val` has `a` as a root in `v.localField`,
            -- hence `w₀.localField = v.localField`? Actually: check `a^p - a = x` in `v.localField` ⇒
            -- `incV V (α_as x.val) = ι_v (a + j) ∈ base V` ⇒ `dGal E V` fixes `α_as x.val` ⇒ `dGal E V = ⊥`!!
            have ha_eq : a ^ p - a = algebraMap F v.localField x.val := by
              apply (algebraMap v.localField w₀.localField).injective
              rw [map_sub, map_pow, ha, hα_loc_eq]
            obtain ⟨ι_v, _, hιv_alg, _, _, hιv_base⟩ := exists_localEmbed_self h v V (hW (placeEquiv h v))
            have hdiff_V : (incV V (α_as x.val).val - ι_v a) ^ p - (incV V (α_as x.val).val - ι_v a) = 0 := by
              have : CharP (Ev V) p :=
                ⟨fun n => by
                  rw [← CharP.cast_eq_zero_iff (BF F) p n, ← (LB4.inc V).injective.eq_iff, map_natCast, map_zero]⟩
              rw [sub_pow_char]
              have h1 : (incV V (α_as x.val).val) ^ p - incV V (α_as x.val).val = incV V (algebraMap F (BF F) x.val) := by
                change (LB4.inc V (α_as x.val).val) ^ p - LB4.inc V (α_as x.val).val = LB4.inc V (algebraMap F (BF F) x.val)
                rw [← map_pow, ← map_sub, hαas_eq x.val]
              have h2 : (ι_v a) ^ p - ι_v a = incV V (algebraMap F (BF F) x.val) := by
                rw [← map_pow, ← map_sub, ha_eq, hιv_alg x.val]; rfl
              linear_combination h1 - h2
            -- Any root of `X^p - X = 0` in `Ev V` is `incV V (embZ j)` (in `base V`!), so `incV V α_as ∈ base V`!
            have hroot_V : ∃ j : ZMod p, incV V (α_as x.val).val - ι_v a = incV V (embZ j) := by
              let P : Polynomial (Ev V) := Polynomial.X ^ p - Polynomial.X
              have hP_deg : P.natDegree = p := by
                have hlt : (Polynomial.X : Polynomial (Ev V)).natDegree < (Polynomial.X ^ p : Polynomial (Ev V)).natDegree := by
                  rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hp.out.one_lt
                rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
              have hP_ne : P ≠ 0 := fun h0 => hp.out.ne_zero (by rw [← hP_deg, h0, Polynomial.natDegree_zero])
              let fE : ZMod p → Ev V := fun j => incV V (embZ j)
              have hfE_inj : Function.Injective fE := (LB4.inc V).injective.comp embZ.injective
              let S_e : Finset (Ev V) := Finset.univ.image fE
              have hSe_card : S_e.card = p := by
                rw [Finset.card_image_of_injective _ hfE_inj, Finset.card_univ, ZMod.card]
              have hr_in : incV V (α_as x.val).val - ι_v a ∈ S_e := by
                by_contra hnot
                have hsub : (insert (incV V (α_as x.val).val - ι_v a) S_e).val ≤ P.roots := by
                  rw [Multiset.le_iff_subset (Finset.nodup _)]
                  intro e he
                  rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
                  rcases Finset.mem_insert.mp he with rfl | hS'
                  · simpa [P] using hdiff_V
                  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS'
                    simp only [P, fE, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
                    change (LB4.inc V (embZ j)) ^ p - LB4.inc V (embZ j) = 0
                    rw [← map_pow, ← map_pow, show j ^ p = j by simp, sub_self]
                have hcard := (Multiset.card_le_card hsub).trans (Polynomial.card_roots' P)
                rw [Finset.insert_val_of_notMem hnot, Multiset.card_cons, Finset.card_val, hSe_card, hP_deg] at hcard
                omega
              obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hr_in
              exact ⟨j, hj.symm⟩
            obtain ⟨j, hj⟩ := hroot_V
            have hα_in_base : incV V (α_as x.val).val ∈ closure (Set.range fun t : F => incV V (algebraMap F (BF F) t)) := by
              have : CharP v.localField p := charP_of_injective_algebraMap (algebraMap F v.localField).injective p
              have h1 : incV V (α_as x.val).val = ι_v (a + (ZMod.castHom (dvd_refl p) v.localField) j) := by
                rw [map_add]
                have h2 : ι_v ((ZMod.castHom (dvd_refl p) v.localField) j) = incV V (embZ j) := by
                  have hc : (ι_v.comp (ZMod.castHom (dvd_refl p) v.localField)) = (LB4.inc V).comp embZ :=
                    Subsingleton.elim _ _
                  exact DFunLike.congr_fun hc j
                rw [h2]; linear_combination hj
              rw [h1]; exact hιv_base _
            -- Every `g ∈ V.decompositionSubgroup F` fixes `base V`, hence fixes `α_as x.val`, hence `dGal E V = ⊥`, contradicting `htop`!
            have hdGal_bot : TorD.dGal E V = ⊥ := by
              ext γ
              simp only [Subgroup.mem_bot]
              constructor
              · rintro ⟨s, hs, rfl⟩
                obtain ⟨τ, hτ_cont, hτ_eq⟩ := TorD.compDec (v := placeEquiv h v) (V := V) (hW _) ⟨s, hs⟩
                have hτ_fix : ∀ z ∈ closure (Set.range fun t : F => incV V (algebraMap F (BF F) t)), τ z = z := by
                  intro z hz
                  refine closure_minimal ?_ (isClosed_eq hτ_cont continuous_id) hz
                  rintro _ ⟨t, rfl⟩
                  change τ (TMA.coeV V (algebraMap F (BF F) t)) = TMA.coeV V (algebraMap F (BF F) t)
                  rw [hτ_eq (algebraMap F (BF F) t), s.commutes t]
                have hs_fix_α : s (α_as x.val).val = (α_as x.val).val := by
                  apply (LB4.inc V).injective
                  change TMA.coeV V (s (α_as x.val).val) = TMA.coeV V (α_as x.val).val
                  rw [← hτ_eq]; exact hτ_fix _ hα_in_base
                have hs_ker : s ∈ E.fixingSubgroup := (hηas_ker x.val s).mp (by
                  rw [hηas_char x.val _ (hαas_eq x.val) s 0 (by rw [hs_fix_α, sub_self, map_zero]),
                    ZMod.val_zero, pow_zero])
                rwa [← E.restrictNormalHom_ker, MonoidHom.mem_ker] at hs_ker
              · rintro rfl; exact (TorD.dGal E V).one_mem
            have hcard1 : Nat.card (E ≃ₐ[F] E) = 1 := by
              have htop_bot : (⊤ : Subgroup (E ≃ₐ[F] E)) = ⊥ := htop.symm.trans hdGal_bot
              have h1 := congrArg (fun H : Subgroup (E ≃ₐ[F] E) => Nat.card H) htop_bot
              simpa using h1
            exact hp.out.ne_one (hdeg_p.symm.trans hcard1)
          have hx_val_le : Valued.v (algebraMap F v.localField x.val) ≤
              Valued.v ((uniformizerAt h v)⁻¹).val ^ (p * kv v) := by
            by_cases hx0 : x.val = 0
            · rw [hx0, map_zero, Valued.v.map_zero]; exact zero_le
            · have hord0 := (mem_space_unit h (p • D) (Units.mk0 x.val hx0)).mp x.property v
              have hDv : (p • D) v = (p * kv v : ℤ) := by
                change p • D v = _; rw [hD_apply, nsmul_eq_mul, Nat.cast_mul]
              rw [hDv, divisor_apply] at hord0
              change 0 ≤ (p * kv v : ℤ) + ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 x.val hx0)) at hord0
              have hord : -(p * kv v : ℤ) ≤ ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 x.val hx0)) := by
                omega
              have h1 := val_eq_zpow_ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 x.val hx0))
              change Valued.v (algebraMap F v.localField x.val) = _ at h1
              rw [h1]
              have hinv_eq : Valued.v ((uniformizerAt h v)⁻¹).val ^ (p * kv v) =
                  Valued.v (uniformizerAt h v).val ^ (-(p * kv v : ℤ)) := by
                rw [Units.val_inv_eq_inv_val, map_inv₀, inv_pow, ← zpow_natCast, zpow_neg, Nat.cast_mul]
              rw [hinv_eq]
              exact (zpow_right_strictAnti₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero h v))
                (val_uniformizerAt_lt_one h v)).antitone hord
          obtain ⟨y, hy_norm⟩ := artin_schreier_local_norm_surj h v (kv v) hx_val_le hrank_loc
            hα_loc_eq hα_loc_not hu
          obtain ⟨hy_ne, hNm_eq⟩ := hNm_y y
          have hu_eq : u = Units.mk0 (@Algebra.norm v.localField w₀.localField _ _ alg y.val) hy_ne :=
            Units.ext hy_norm.symm
          rw [hu_eq, ← hNm_eq, hcomp_one]
    -- `χ_x` is additive in `x : space h (p • D)` (by Weak Approximation on `Sc`!)
    have hχx_add (x₁ x₂ : space h (p • D)) (a : (FunctionFieldAdeleRing k₀ F)ˣ) :
        χ_x (x₁ + x₂) a = χ_x x₁ a * χ_x x₂ a := by
      let δ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ :=
        { toFun := fun z => χ_x (x₁ + x₂) z * (χ_x x₁ z * χ_x x₂ z)⁻¹
          map_one' := by simp
          map_mul' := fun a b => by simp only [map_mul, mul_inv]; ac_rfl }
      have hδ1 : δ a = 1 := by
        exact idele_char_eq_one_of_cofinite_vanish (χ := δ) h hSc_fin
          (((hχx_lc (x₁ + x₂)).prodMk ((hχx_lc x₁).prodMk (hχx_lc x₂))).comp
            (fun q : ℂˣ × ℂˣ × ℂˣ => q.1 * (q.2.1 * q.2.2)⁻¹))
          (fun y => by change χ_x (x₁ + x₂) _ * (χ_x x₁ _ * χ_x x₂ _)⁻¹ = 1; rw [hχx_prin, hχx_prin, hχx_prin]; simp)
          (fun v hvSc u => by
            let k_ord := ordAt h v u
            let u0 : v.localFieldˣ := u * ((uniformizerAt h v) ^ k_ord)⁻¹
            have hu0 : u0 ∈ localUnits v := by
              rw [← ordAt_eq_zero_iff h v, ordAt_mul, ordAt_inv_eq h v, ordAt_zpow, ordAt_uniformizerAt, mul_one, add_neg_cancel]
            have hsplit : u = (uniformizerAt h v) ^ k_ord * u0 := by simp [u0]
            change χ_x (x₁ + x₂) (ideleSingle k₀ F v u) * (χ_x x₁ (ideleSingle k₀ F v u) * χ_x x₂ (ideleSingle k₀ F v u))⁻¹ = 1
            rw [hsplit]
            simp only [map_mul, map_zpow,
              hχx_unram (x₁ + x₂) v hvSc u0 hu0, hχx_unram x₁ v hvSc u0 hu0, hχx_unram x₂ v hvSc u0 hu0, mul_one]
            have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
            obtain ⟨_, _, _, _, hlift, _⟩ := hcheb.1 (placeEquiv h v)
            obtain ⟨s, hs_stab, hs_frob⟩ := hlift (W (placeEquiv h v)) (hW _)
            let sD : (W (placeEquiv h v)).decompositionSubgroup F :=
              ⟨s, TorD.preservesVal fun y hy => (hs_stab y).mpr hy⟩
            have hsD_frob : ∀ y : W (placeEquiv h v), (W (placeEquiv h v)).valuation
                ((sD⁻¹).val y.val - y.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1 := by
              intro y
              have h1 := hs_frob (s.symm y.val) (by
                have h2 := hs_stab (s.symm y.val); rw [AlgEquiv.apply_symm_apply] at h2; exact h2.mp y.property)
              rw [AlgEquiv.apply_symm_apply] at h1
              change (W (placeEquiv h v)).valuation (s.symm y.val - y.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1
              rw [← Valuation.map_neg, neg_sub]; exact h1
            rw [hχx_frob (x₁ + x₂) v hvSc sD hsD_frob, hχx_frob x₁ v hvSc sD hsD_frob,
              hχx_frob x₂ v hvSc sD hsD_frob, ← mul_zpow, ← map_mul]
            have hadd : η_as (x₁ + x₂).val sD.val = η_as x₁.val sD.val * η_as x₂.val sD.val := hηas_add x₁.val x₂.val sD.val
            rw [hadd, mul_inv_cancel]) a
      exact mul_inv_eq_one.mp hδ1
    -- Define `recHom : Multiplicative (space h (p • D)) →* (Q_D →* ℂˣ)` and compute `|recHom.range|`!
    let recHom : Multiplicative (space h (p • D)) →* (Q_D →* ℂˣ) :=
      { toFun := fun x => toQHom (χ_x x.toAdd) (hχx_lc x.toAdd) (hχx_prin x.toAdd)
          (hχx_unram x.toAdd) (hχx_cond x.toAdd) (hχx_pow x.toAdd)
        map_one' := by
          have h0 (a : (FunctionFieldAdeleRing k₀ F)ˣ) : χ_x 0 a = 1 := by
            have hm := hχx_add 0 0 a; rw [add_zero] at hm
            exact mul_left_cancel (a := χ_x 0 a) (by rw [mul_one]; exact hm.symm)
          apply MonoidHom.ext; intro q
          obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective diagQ.range q
          change ∏ v : S, _ = 1
          apply Finset.prod_eq_one; intro v _
          obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (H_loc v.val) (z v)
          rw [← hu]; exact h0 _
        map_mul' := fun x₁ x₂ => by
          apply MonoidHom.ext; intro q
          obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective diagQ.range q
          rw [MonoidHom.mul_apply]
          change ∏ v : S, _ = (∏ v : S, _) * (∏ v : S, _)
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun v _ => ?_
          obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (H_loc v.val) (z v)
          rw [← hu]; exact hχx_add x₁.toAdd x₂.toAdd _ }
    -- Kernel of `recHom` is `{x ∈ L(p D) | ∃ y ∈ L(D), y^p - y = x}` = image of Artin-Schreier `℘ : L(D) → L(p D)`!
    let wpMap : Multiplicative (space h D) →* Multiplicative (space h (p • D)) :=
      { toFun := fun y => Multiplicative.ofAdd ⟨y.toAdd.val ^ p - y.toAdd.val, by
          by_cases hne : y.toAdd.val ^ p - y.toAdd.val = 0
          · rw [hne]; exact (space h (p • D)).zero_mem
          · rw [show y.toAdd.val ^ p - y.toAdd.val = (Units.mk0 _ hne).val from rfl, mem_space_unit h (p • D)]
            intro v
            by_cases hy0 : y.toAdd.val = 0
            · exfalso; apply hne; rw [hy0, zero_pow hp.out.ne_zero, sub_self]
            · have hy_ord := (mem_space_unit h D (Units.mk0 y.toAdd.val hy0)).mp y.toAdd.property v
              rw [divisor_apply] at hy_ord
              change 0 ≤ D v + ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 y.toAdd.val hy0)) at hy_ord
              have hD_nn : 0 ≤ D v := by rw [hD_apply]; exact Nat.cast_nonneg _
              have hpow_le : Valued.v (algebraMap F v.localField (y.toAdd.val ^ p)) ≤
                  Valued.v (uniformizerAt h v).val ^ (-((p • D) v)) := by
                rw [map_pow, map_pow]
                have h1 := val_eq_zpow_ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 y.toAdd.val hy0))
                change Valued.v (algebraMap F v.localField y.toAdd.val) = _ at h1
                rw [h1, ← zpow_natCast, ← zpow_mul]
                exact (zpow_right_strictAnti₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero h v))
                  (val_uniformizerAt_lt_one h v)).antitone (by
                    change -((p : ℤ) * D v) ≤ ordAt h v _ * (p : ℤ)
                    have : (0 : ℤ) ≤ p := Nat.cast_nonneg p
                    nlinarith)
              have hy_le : Valued.v (algebraMap F v.localField y.toAdd.val) ≤
                  Valued.v (uniformizerAt h v).val ^ (-((p • D) v)) := by
                have h1 := val_eq_zpow_ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 y.toAdd.val hy0))
                change Valued.v (algebraMap F v.localField y.toAdd.val) = _ at h1
                rw [h1]
                exact (zpow_right_strictAnti₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero h v))
                  (val_uniformizerAt_lt_one h v)).antitone (by
                    change -((p : ℤ) * D v) ≤ ordAt h v _
                    have : (1 : ℤ) ≤ p := by exact_mod_cast hp.out.pos
                    nlinarith)
              have hsub_le : Valued.v (algebraMap F v.localField (y.toAdd.val ^ p - y.toAdd.val)) ≤
                  Valued.v (uniformizerAt h v).val ^ (-((p • D) v)) := by
                rw [map_sub]
                exact (Valued.v.map_sub _ _).trans (max_le hpow_le hy_le)
              have hval_u := val_eq_zpow_ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 _ hne))
              change Valued.v (algebraMap F v.localField (y.toAdd.val ^ p - y.toAdd.val)) = _ at hval_u
              rw [hval_u] at hsub_le
              have hord_ge := (zpow_right_strictAnti₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero h v))
                (val_uniformizerAt_lt_one h v)).le_iff_ge.mp hsub_le
              rw [divisor_apply]
              change 0 ≤ (p • D) v + ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 _ hne))
              omega⟩
        map_one' := by
          apply Multiplicative.toAdd.injective; apply Subtype.ext
          change (0 : F) ^ p - 0 = 0; rw [zero_pow hp.out.ne_zero, sub_self]
        map_mul' := fun y₁ y₂ => by
          apply Multiplicative.toAdd.injective; apply Subtype.ext
          change (y₁.toAdd.val + y₂.toAdd.val) ^ p - (y₁.toAdd.val + y₂.toAdd.val) =
            (y₁.toAdd.val ^ p - y₁.toAdd.val) + (y₂.toAdd.val ^ p - y₂.toAdd.val)
          rw [add_pow_char]; ring }
    have hrec_ker_le : recHom.ker ≤ wpMap.range := by
      intro x hx
      have hχ1 : ∀ a : (FunctionFieldAdeleRing k₀ F)ˣ, χ_x x.toAdd a = 1 := by
        have htriv : toQHom (1 : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ)
            (IsLocallyConstant.const 1) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
            (fun _ => one_pow p) = 1 := by
          apply MonoidHom.ext; intro q
          obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective diagQ.range q
          change ∏ v : S, _ = 1; apply Finset.prod_eq_one; intro v _
          obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (H_loc v.val) (z v)
          rw [← hu]; rfl
        have hx_eq : toQHom (χ_x x.toAdd) (hχx_lc x.toAdd) (hχx_prin x.toAdd)
            (hχx_unram x.toAdd) (hχx_cond x.toAdd) (hχx_pow x.toAdd) = 1 := hx
        exact htoQHom_eq (χ_x x.toAdd) 1 (hχx_lc x.toAdd) (hχx_prin x.toAdd)
          (hχx_unram x.toAdd) (hχx_cond x.toAdd) (hχx_pow x.toAdd)
          (IsLocallyConstant.const 1) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
          (fun _ => one_pow p) (hx_eq.trans htriv.symm)
      have hη1 : ∀ g : BF F ≃ₐ[F] BF F, η_as x.toAdd.val g = 1 :=
        galois_char_eq_one_of_frob_one p F k_alg (L_as x.toAdd.val) W hW
          ((S.image (placeEquiv h) : Finset _) : Set _)ᶜ
          (by rw [compl_compl]; exact (S.image (placeEquiv h)).finite_toSet) (η_as x.toAdd.val)
          (hηas_fac x.toAdd.val) fun pv hpv γ hγ => by
            let v := (placeEquiv h).symm pv
            have hpv_eq : placeEquiv h v = pv := (placeEquiv h).apply_symm_apply pv
            have hvSc : v ∉ S := fun hvS => hpv (Finset.mem_image.mpr ⟨v, hvS, hpv_eq⟩)
            revert γ hγ
            rw [← hpv_eq]
            intro γ hγ
            have h1 := hχx_frob x.toAdd v hvSc γ hγ; rw [hχ1] at h1
            exact Units.ext (ι.injective (by simpa using congrArg Units.val h1.symm))
      -- Therefore `α_as x.toAdd.val` is fixed by ALL `g : Aut F` and is separable over `F`, hence lies in `F`!
      have hα_fix : ∀ g : BF F ≃ₐ[F] BF F, g (α_as x.toAdd.val).val = (α_as x.toAdd.val).val := fun g =>
        (IntermediateField.mem_fixingSubgroup_iff (L_as x.toAdd.val) g).mp
          ((hηas_ker x.toAdd.val g).mp (hη1 g)) (α_as x.toAdd.val).val (α_as x.toAdd.val).property
      have hα_sep : IsSeparable F (α_as x.toAdd.val).val := by
        let Q_F : Polynomial F := Polynomial.X ^ p - Polynomial.X - Polynomial.C x.toAdd.val
        have hQF_sep : Q_F.Separable := by
          have hderiv : Polynomial.derivative Q_F = -1 := by
            simp only [Q_F, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
              Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
            rw [CharP.cast_eq_zero F p, map_zero, zero_mul, zero_sub]
          rw [Polynomial.Separable, hderiv]; exact ⟨0, -1, by ring⟩
        exact hQF_sep.of_dvd (minpoly.dvd F _ (by simp [Q_F, hαas_eq x.toAdd.val]))
      obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp (TorD.intoField hα_sep (fun g _ => hα_fix g))
      have hy_eq : y ^ p - y = x.toAdd.val := (algebraMap F (BF F)).injective (by
        rw [map_sub, map_pow, hy]; exact hαas_eq x.toAdd.val)
      have hy_mem : y ∈ space h D := by
        by_cases hy0 : y = 0
        · rw [hy0]; exact (space h D).zero_mem
        · rw [show y = (Units.mk0 y hy0).val from rfl, mem_space_unit h D]
          intro v
          rw [divisor_apply]
          change 0 ≤ D v + ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 y hy0))
          by_contra hlt
          push Not at hlt
          -- `ord_v(y) < -D v ≤ 0`, so `ord_v(y^p) = p * ord_v(y) < ord_v(y)` ⇒ `ord_v(x) = p * ord_v(y) < -p * D v`!
          have hD_nn : 0 ≤ D v := by rw [hD_apply]; exact Nat.cast_nonneg _
          have hy_neg : ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 y hy0)) < 0 := by omega
          have hpow_gt : Valued.v (algebraMap F v.localField y) < Valued.v (algebraMap F v.localField y) ^ p := by
            have h1 : 1 < Valued.v (algebraMap F v.localField y) := by
              have hval := val_eq_zpow_ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 y hy0))
              change Valued.v (algebraMap F v.localField y) = _ at hval
              rw [hval]
              conv_lhs => rw [← zpow_zero (Valued.v (uniformizerAt h v).val)]
              exact (zpow_right_strictAnti₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero h v))
                (val_uniformizerAt_lt_one h v)).lt_iff_gt.mpr hy_neg
            simpa using pow_lt_pow_right₀ h1 hp.out.one_lt
          have hx_val : Valued.v (algebraMap F v.localField x.toAdd.val) = Valued.v (algebraMap F v.localField y) ^ p := by
            rw [← hy_eq, map_sub, map_pow, sub_eq_add_neg, add_comm,
              Valued.v.map_add_eq_of_lt_right (by rw [Valuation.map_neg, map_pow]; exact hpow_gt), map_pow]
          have hx0 : x.toAdd.val ≠ 0 := fun h0 => by
            rw [h0, map_zero, Valued.v.map_zero] at hx_val
            exact (pow_ne_zero p ((map_ne_zero _).mpr ((map_ne_zero _).mpr hy0))) hx_val.symm
          have hx_ord := (mem_space_unit h (p • D) (Units.mk0 x.toAdd.val hx0)).mp x.toAdd.property v
          rw [divisor_apply] at hx_ord
          change 0 ≤ (p • D) v + ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 x.toAdd.val hx0)) at hx_ord
          have hx_ord_eq : ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 x.toAdd.val hx0)) =
              (p : ℤ) * ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 y hy0)) := by
            have h1 := val_eq_zpow_ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 x.toAdd.val hx0))
            have h2 := val_eq_zpow_ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 y hy0))
            change Valued.v (algebraMap F v.localField x.toAdd.val) = _ at h1
            change Valued.v (algebraMap F v.localField y) = _ at h2
            rw [h1, h2, ← zpow_natCast, ← zpow_mul, mul_comm] at hx_val
            exact (zpow_right_strictAnti₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero h v))
              (val_uniformizerAt_lt_one h v)).injective hx_val
          rw [hx_ord_eq] at hx_ord
          change 0 ≤ (p : ℤ) * D v + _ at hx_ord
          have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
          nlinarith
      exact ⟨Multiplicative.ofAdd ⟨y, hy_mem⟩, Multiplicative.toAdd.injective (Subtype.ext hy_eq)⟩
    -- Compute `|wpMap.ker| = p`, `|wpMap.range| = |L(D)| / p`, hence `|recHom.range| ≥ |L(p D)| / |wpMap.range| = |Q_D|`!
    have hwp_ker_card : Nat.card wpMap.ker = p := by
      let embKer : Multiplicative (ZMod p) →* wpMap.ker :=
        { toFun := fun j => ⟨Multiplicative.ofAdd ⟨(ZMod.castHom (dvd_refl p) F) j.toAdd, by
            by_cases hne : (ZMod.castHom (dvd_refl p) F) j.toAdd = 0
            · rw [hne]; exact (space h D).zero_mem
            · rw [show (ZMod.castHom (dvd_refl p) F) j.toAdd = (Units.mk0 _ hne).val from rfl, mem_space_unit h D]
              intro v
              rw [divisor_apply]
              change 0 ≤ D v + ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 _ hne))
              have hne_k : (ZMod.castHom (dvd_refl p) k₀) j.toAdd ≠ 0 := by
                intro h0; apply hne
                have h1 : (ZMod.castHom (dvd_refl p) F) j.toAdd =
                    algebraMap k₀ F ((ZMod.castHom (dvd_refl p) k₀) j.toAdd) :=
                  DFunLike.congr_fun (Subsingleton.elim _ ((algebraMap k₀ F).comp (ZMod.castHom (dvd_refl p) k₀))) _
                rw [h1, h0, map_zero]
              have htriv : v.valSubring.valuation ((ZMod.castHom (dvd_refl p) F) j.toAdd) = 1 := by
                have h1 : (ZMod.castHom (dvd_refl p) F) j.toAdd =
                    algebraMap k₀ F ((ZMod.castHom (dvd_refl p) k₀) j.toAdd) :=
                  DFunLike.congr_fun (Subsingleton.elim _ ((algebraMap k₀ F).comp (ZMod.castHom (dvd_refl p) k₀))) _
                rw [h1]; exact v.isTrivialOn.eq_one _ hne_k
              have hord0 : ordAt h v (Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 _ hne)) = 0 := by
                rw [ordAt_eq_zero_iff h v, mem_localUnits_iff_val h v]
                change Valued.v (algebraMap F v.localField _) = 1
                rwa [v.valuation_algebraMap]
              rw [hord0]
              have hD_nn : 0 ≤ D v := by rw [hD_apply]; exact Nat.cast_nonneg _
              omega⟩, by
            change wpMap (Multiplicative.ofAdd _) = 1
            apply Multiplicative.toAdd.injective; apply Subtype.ext
            change ((ZMod.castHom (dvd_refl p) F) j.toAdd) ^ p - (ZMod.castHom (dvd_refl p) F) j.toAdd = 0
            rw [← map_pow, show j.toAdd ^ p = j.toAdd by simp, sub_self]⟩
          map_one' := Subtype.ext (Multiplicative.toAdd.injective (Subtype.ext (map_zero _)))
          map_mul' := fun a b => Subtype.ext (Multiplicative.toAdd.injective (Subtype.ext (map_add _ _ _))) }
      have hemb_bij : Function.Bijective embKer := by
        refine ⟨fun a b hab => ?_, fun ⟨y, hy⟩ => ?_⟩
        · have h1 := congrArg (fun z : wpMap.ker => z.val.toAdd.val) hab
          exact Multiplicative.toAdd.injective ((ZMod.castHom (dvd_refl p) F).injective h1)
        · have hy_fp : (algebraMap F (BF F) y.toAdd.val) ^ p - algebraMap F (BF F) y.toAdd.val = 0 := by
            rw [← map_pow, ← map_sub]
            have h1 := congrArg (fun z : Multiplicative (space h (p • D)) => z.toAdd.val) hy
            change y.toAdd.val ^ p - y.toAdd.val = 0 at h1
            rw [h1, map_zero]
          obtain ⟨j, hj, _⟩ := hfp_mem _ hy_fp
          refine ⟨Multiplicative.ofAdd j, Subtype.ext (Multiplicative.toAdd.injective (Subtype.ext ?_))⟩
          apply (algebraMap F (BF F)).injective
          have h1 : algebraMap F (BF F) ((ZMod.castHom (dvd_refl p) F) j) = embZ j :=
            DFunLike.congr_fun (Subsingleton.elim ((algebraMap F (BF F)).comp (ZMod.castHom (dvd_refl p) F)) embZ) j
          exact h1.trans hj.symm
      rw [← Nat.card_congr (Equiv.ofBijective embKer hemb_bij), Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hcard_L_D : Nat.card (Multiplicative (space h D)) = Nat.card k₀ ^ ell h D := by
      have : FiniteDimensional k₀ (space h D) := space_finiteDimensional h D
      rw [Nat.card_congr Multiplicative.toAdd]
      exact Module.natCard_eq_pow_finrank
    have hcard_L_pD : Nat.card (Multiplicative (space h (p • D))) = Nat.card k₀ ^ ell h (p • D) := by
      have : FiniteDimensional k₀ (space h (p • D)) := space_finiteDimensional h (p • D)
      rw [Nat.card_congr Multiplicative.toAdd]
      exact Module.natCard_eq_pow_finrank
    have hwp_rng_card : Nat.card wpMap.range * p = Nat.card k₀ ^ ell h D := by
      have h1 := Subgroup.card_mul_index wpMap.ker
      change Nat.card wpMap.ker * Nat.card (Multiplicative (space h D) ⧸ wpMap.ker) =
        Nat.card (Multiplicative (space h D)) at h1
      rw [hwp_ker_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange wpMap).toEquiv,
        hcard_L_D, mul_comm] at h1
      exact h1
    have hcard_rec_ge : Nat.card Q_D ≤ Nat.card recHom.range := by
      -- `|L(p D)| = |recHom.ker| * |recHom.range| ≤ |wpMap.range| * |recHom.range|`, multiply by `p`!
      have hmul_rec : Nat.card recHom.ker * Nat.card recHom.range = Nat.card k₀ ^ ell h (p • D) := by
        rw [← hcard_L_pD, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange recHom).toEquiv]
        exact Subgroup.card_mul_index recHom.ker
      have hker_le_card : Nat.card recHom.ker ≤ Nat.card wpMap.range := by
        have : Finite (Multiplicative (space h (p • D))) :=
          (Nat.card_pos_iff.mp (hcard_L_pD.symm ▸ pow_pos Nat.card_pos _)).2
        exact Nat.card_le_card_of_injective (Subgroup.inclusion hrec_ker_le) (Subgroup.inclusion_injective hrec_ker_le)
      have hmul_le : Nat.card k₀ ^ ell h (p • D) * p ≤ Nat.card k₀ ^ ell h D * Nat.card recHom.range := by
        calc Nat.card k₀ ^ ell h (p • D) * p
            = Nat.card recHom.ker * Nat.card recHom.range * p := by rw [hmul_rec]
          _ = (Nat.card recHom.ker * p) * Nat.card recHom.range := by ring
          _ ≤ (Nat.card wpMap.range * p) * Nat.card recHom.range :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right p hker_le_card)
          _ = Nat.card k₀ ^ ell h D * Nat.card recHom.range := by rw [hwp_rng_card]
      have hell_eq : ell h (p • D) = ell h D + (p - 1) * (weighted D).toNat := by
        have hle_ell : ell h D ≤ ell h (p • D) := by
          have hD_le : D ≤ p • D := fun v => by
            change D v ≤ p • D v
            rw [hD_apply, nsmul_eq_mul]
            have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.out.pos
            nlinarith [Nat.cast_nonneg (α := ℤ) (kv v)]
          have : FiniteDimensional k₀ (space h (p • D)) := space_finiteDimensional h (p • D)
          exact Submodule.finrank_mono (space_mono h D (p • D) hD_le)
        have h1 : ((ell h (p • D) : ℤ) - (ell h D : ℤ)) = ((p - 1 : ℕ) : ℤ) * weighted D := by
          have := hm_stab
          rw [Nat.cast_sub hp.out.pos, Nat.cast_one]
          exact this
        have h2 : (ell h (p • D) : ℤ) = (ell h D : ℤ) + ((p - 1 : ℕ) : ℤ) * ((weighted D).toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hweighted_D_nn]; omega
        exact_mod_cast h2
      rw [hell_eq, pow_add, mul_assoc, mul_comm (Nat.card k₀ ^ ((p - 1) * (weighted D).toNat)) p,
        ← hcard_QD] at hmul_le
      exact Nat.le_of_mul_le_mul_left hmul_le (pow_pos Nat.card_pos _)
    have hrec_surj : Function.Surjective recHom := by
      have htop : recHom.range = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        exact le_antisymm (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
          (hcard_hom.trans hcard_rec_ge)
      intro ψ
      have hmem : ψ ∈ recHom.range := htop ▸ Subgroup.mem_top ψ
      exact hmem
    -- Apply surjectivity to `toQHom χ`!
    have hχ_cond_S (v : GlobalFunctionFieldPlace k₀ F) (hvS : v ∈ S)
        (u : v.localFieldˣ) (hu : u ∈ congSubgroup h v (p * kv v + 1)) :
        χ (ideleSingle k₀ F v u) = 1 := by
      apply hχ_van
      intro w
      by_cases hvw : w = v
      · subst hvw; rw [ideleSingle_apply_self]; exact congSubgroup_anti h w (hkv_ge_n w hvS) hu
      · rw [ideleSingle_apply_ne hvw]; exact (congSubgroup h w (n_χ w)).one_mem
    obtain ⟨x_m, hx_m⟩ := hrec_surj (toQHom χ hχ_lc hχ_prin hχ_unram_Sc hχ_cond_S hχ_pow)
    have hχ_eq_x := htoQHom_eq (χ_x x_m.toAdd) χ
      (hχx_lc x_m.toAdd) (hχx_prin x_m.toAdd) (hχx_unram x_m.toAdd) (hχx_cond x_m.toAdd) (hχx_pow x_m.toAdd)
      hχ_lc hχ_prin hχ_unram_Sc hχ_cond_S hχ_pow hx_m
    refine ⟨x_m.toAdd.val, fun v hvS => hx_int_Sc x_m.toAdd v hvS, fun v hvS γ hγ => ?_⟩
    rw [← hχ_eq_x, hχx_frob x_m.toAdd v hvS γ hγ]
  -- Two-set `S₁ ∩ S₂ = Uᶜ` patching!
  let R : Finset (GlobalFunctionFieldPlace k₀ F) := hUc.toFinset
  obtain ⟨S₁, hS₁_ne, hRS₁, _, hS₁_pic⟩ := exists_trivial_pic_set_disjoint p h R R subset_rfl
  obtain ⟨S₂, hS₂_ne, hRS₂, hS₂_disj, hS₂_pic⟩ := exists_trivial_pic_set_disjoint p h R S₁ hRS₁
  have hUcS₁ : Uᶜ ⊆ (S₁ : Set (GlobalFunctionFieldPlace k₀ F)) :=
    fun v hv => hRS₁ (hUc.mem_toFinset.mpr hv)
  have hUcS₂ : Uᶜ ⊆ (S₂ : Set (GlobalFunctionFieldPlace k₀ F)) :=
    fun v hv => hRS₂ (hUc.mem_toFinset.mpr hv)
  obtain ⟨x₁, hx₁_int, hx₁_match⟩ := hsolve_S S₁ hS₁_ne hUcS₁ hS₁_pic
  obtain ⟨x₂, hx₂_int, hx₂_match⟩ := hsolve_S S₂ hS₂_ne hUcS₂ hS₂_pic
  let L₁₂ : IntermediateField F (BF F) := L_as x₁ ⊔ L_as x₂
  have hL₁₂_fd : FiniteDimensional F L₁₂ := by
    have := hLas_fd x₁; have := hLas_fd x₂; infer_instance
  have hL₁₂_gal : IsGalois F L₁₂ := by
    have := hLas_gal x₁; have := hLas_gal x₂; infer_instance
  let η_diff : (BF F ≃ₐ[F] BF F) →* k_algˣ :=
    { toFun := fun g => η_as x₁ g * (η_as x₂ g)⁻¹
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by simp only [map_mul, mul_inv]; ac_rfl }
  have hη_eq : ∀ g : BF F ≃ₐ[F] BF F, η_as x₁ g = η_as x₂ g := by
    intro g
    apply mul_inv_eq_one.mp
    apply galois_char_eq_one_of_frob_one p F k_alg L₁₂ W hW
      (((S₁ ∪ S₂).image (placeEquiv h) : Finset _) : Set _)ᶜ
      (by rw [compl_compl]; exact ((S₁ ∪ S₂).image (placeEquiv h)).finite_toSet) η_diff
    · intro z hz
      rw [IntermediateField.fixingSubgroup_sup] at hz
      change η_as x₁ z * (η_as x₂ z)⁻¹ = 1
      rw [hηas_fac x₁ z hz.1, hηas_fac x₂ z hz.2, inv_one, mul_one]
    · intro pv hpv γ hγ
      let v := (placeEquiv h).symm pv
      have hpv_eq : placeEquiv h v = pv := (placeEquiv h).apply_symm_apply pv
      have hv1 : v ∉ S₁ := fun h1 => hpv (Finset.mem_image.mpr ⟨v, Finset.mem_union_left S₂ h1, hpv_eq⟩)
      have hv2 : v ∉ S₂ := fun h2 => hpv (Finset.mem_image.mpr ⟨v, Finset.mem_union_right S₁ h2, hpv_eq⟩)
      revert γ hγ
      rw [← hpv_eq]
      intro γ hγ
      have heq_ι : Units.map ι.toMonoidHom (η_as x₁ γ.val) = Units.map ι.toMonoidHom (η_as x₂ γ.val) :=
        (hx₁_match v hv1 γ hγ).symm.trans (hx₂_match v hv2 γ hγ)
      have heq_k : η_as x₁ γ.val = η_as x₂ γ.val :=
        Units.ext (ι.injective (congrArg Units.val heq_ι))
      change η_as x₁ γ.val * (η_as x₂ γ.val)⁻¹ = 1
      rw [heq_k, mul_inv_cancel]
  have hunram_U : ∀ v ∈ U, ∀ s ∈ (W (placeEquiv h v)).inertiaSubgroup F, η_as x₁ s.val = 1 := by
    intro v hvU s hs
    by_cases hv1 : v ∈ S₁
    · have hv2 : v ∉ S₂ := fun h2 => (hUc.mem_toFinset.mp (hS₂_disj v h2 hv1)) hvU
      rw [hη_eq s.val]
      exact hηas_unram x₂ v (hx₂_int v hv2) s hs
    · exact hηas_unram x₁ v (hx₁_int v hv1) s hs
  obtain ⟨χ₁, hχ₁_lc, hχ₁_prin, hχ₁_unram, hχ₁_frob⟩ :=
    reciprocityChar_of_finite_galois p l hp_ne_l F k_alg ι h (L_as x₁) W hW U hUc (η_as x₁)
      (hηas_fac x₁) hunram_U
  have hχ_eq_χ₁ : ∀ a : (FunctionFieldAdeleRing k₀ F)ˣ, χ a = χ₁ a := by
    intro a
    apply mul_inv_eq_one.mp
    let δ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ :=
      { toFun := fun z => χ z * (χ₁ z)⁻¹
        map_one' := by simp
        map_mul' := fun y₁ y₂ => by simp only [map_mul, mul_inv]; ac_rfl }
    exact idele_char_eq_one_of_cofinite_vanish (χ := δ) h
      (show ((S₁ : Set (GlobalFunctionFieldPlace k₀ F))ᶜ)ᶜ.Finite by rw [compl_compl]; exact S₁.finite_toSet)
      ((hχ_lc.prodMk hχ₁_lc).comp (fun q : ℂˣ × ℂˣ => q.1 * q.2⁻¹))
      (fun y => by change χ _ * (χ₁ _)⁻¹ = 1; rw [hχ_prin, hχ₁_prin, inv_one, mul_one])
      (fun v hv1 u => by
        have hvU : v ∈ U := by by_contra hnot; exact hv1 (hUcS₁ hnot)
        let k_ord := ordAt h v u
        let u0 : v.localFieldˣ := u * ((uniformizerAt h v) ^ k_ord)⁻¹
        have hu0 : u0 ∈ localUnits v := by
          rw [← ordAt_eq_zero_iff h v, ordAt_mul, ordAt_inv_eq h v, ordAt_zpow, ordAt_uniformizerAt, mul_one, add_neg_cancel]
        have hsplit : u = (uniformizerAt h v) ^ k_ord * u0 := by simp [u0]
        change χ (ideleSingle k₀ F v u) * (χ₁ (ideleSingle k₀ F v u))⁻¹ = 1
        rw [hsplit]
        simp only [map_mul, map_zpow, hχ_unram v hvU u0 hu0, hχ₁_unram v hvU u0 hu0, mul_one]
        have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
        obtain ⟨_, _, _, _, hlift, _⟩ := hcheb.1 (placeEquiv h v)
        obtain ⟨s, hs_stab, hs_frob⟩ := hlift (W (placeEquiv h v)) (hW _)
        let sD : (W (placeEquiv h v)).decompositionSubgroup F :=
          ⟨s, TorD.preservesVal fun y hy => (hs_stab y).mpr hy⟩
        have hsD_frob : ∀ y : W (placeEquiv h v), (W (placeEquiv h v)).valuation
            ((sD⁻¹).val y.val - y.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1 := by
          intro y
          have h1 := hs_frob (s.symm y.val) (by
            have h2 := hs_stab (s.symm y.val); rw [AlgEquiv.apply_symm_apply] at h2; exact h2.mp y.property)
          rw [AlgEquiv.apply_symm_apply] at h1
          change (W (placeEquiv h v)).valuation (s.symm y.val - y.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1
          rw [← Valuation.map_neg, neg_sub]; exact h1
        rw [hx₁_match v hv1 sD hsD_frob, hχ₁_frob v hvU sD hsD_frob, mul_inv_cancel]) a
  exact ⟨L_as x₁, hLas_fd x₁, hLas_gal x₁, η_as x₁, hηas_fac x₁, hηas_pow x₁,
    hunram_U, fun v hvU γ hγ => by rw [hχ_eq_χ₁, hχ₁_frob v hvU γ hγ]⟩

end
end GL1ExistenceArtinSchreier
