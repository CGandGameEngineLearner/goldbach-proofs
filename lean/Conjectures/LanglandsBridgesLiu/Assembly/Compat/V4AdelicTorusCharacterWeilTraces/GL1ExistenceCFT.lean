-- Adapted from community proof Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.GL1ExistenceCFT.
-- Source revision 320bd10fe89b69df796163865f1c9823acce835a, original SHA256 d415ccfda310df47f147d915c89085cc25d3c3e6b624069def6222c23ec86c79.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.GlobalNormCenterBase
import Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.WeilDegree
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalAndReduction
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1PicardAndSUnits
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalFiltration
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ReciprocityBridge
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1NormAndReciprocity
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1PrimeNorm
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ExistenceKummer
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ExistenceArtinSchreier
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1Descent

/-!
Full GL1 Global Class Field Theory Existence Theorem for Global Function Fields:
1. `exists_prime_index_subgroup_of_comm`: every finite abelian group whose order is
   divisible by a prime `q` has a subgroup of index `q`.
2. `gl1_existence_prime_ne_char`: full prime Kummer (`ℓ ≠ p`, arbitrary constant field `k₀`),
   reducing to `gl1_existence_prime_ne_char_roots` by strong induction on `[F(ζ_ℓ) : F]`.
3. `gl1_existence_prime_pow`: uniform `q ^ a` existence for ANY prime `q` (both `q ≠ p`
   and `q = p`), via induction on `a` using `prime_galois_ideleNorm` and
   `descend_galois_char_prime_galois`.
4. `gl1_existence_finite_order`: existence for ANY finite-order idele class character `χ`
   via `crt_split_char` and strong induction on the exponent `N`.
5. `gl1_existence_cft`: full GL1 existence theorem for ANY locally constant idele class
   character `χ` unramified on cofinite `U`, producing `μ₀ : k_algˣ` and finite-image
   Galois character `η_fin` unramified on `U` matching `χ` on Frobenius lifts, as well as
   a continuous Weil-group homomorphism `η_W : Weil p F → k_algˣ`.
-/

namespace GL1ExistenceCFT
noncomputable section

open Filter Topology
open scoped Classical
open LB4Liuxiv
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open LB4Liuxiv.FunctionFieldIdeleDegree
open GL1LocalAndReduction
open GL1PicardAndSUnits
open GL1LocalFiltration
open GL1ReciprocityBridge
open GL1NormAndReciprocity
open GL1PrimeNorm
open GL1ExistenceKummer
open GL1ExistenceArtinSchreier
open GL1Descent
open WeilDegree
open V4WTDU.GlobalNormCenter

section WeilDegAndAbelian

/-- The compositum of two Galois intermediate fields is Galois. -/
theorem isGalois_sup {F : Type*} [Field F] {E : Type*} [Field E] [Algebra F E] [Normal F E]
    (M₁ M₂ : IntermediateField F E) [IsGalois F M₁] [IsGalois F M₂] :
    IsGalois F (M₁ ⊔ M₂ : IntermediateField F E) := by
  have hnorm : Normal F (M₁ ⊔ M₂ : IntermediateField F E) := by
    rw [IntermediateField.normal_iff_forall_map_le]
    intro σ
    rw [IntermediateField.map_sup]
    exact sup_le
      ((IntermediateField.normal_iff_forall_map_le.mp (inferInstance : Normal F M₁) σ).trans le_sup_left)
      ((IntermediateField.normal_iff_forall_map_le.mp (inferInstance : Normal F M₂) σ).trans le_sup_right)
  have hsep : Algebra.IsSeparable F (M₁ ⊔ M₂ : IntermediateField F E) := by
    have hmem_sep : ∀ (M : IntermediateField F E) [Algebra.IsSeparable F M], M ≤ separableClosure F E := by
      intro M _ x hx
      have hP_sep : (minpoly F (⟨x, hx⟩ : M)).Separable := Algebra.IsSeparable.isSeparable F (⟨x, hx⟩ : M)
      have hP_eval : Polynomial.aeval x (minpoly F (⟨x, hx⟩ : M)) = 0 := by
        have h := congrArg M.val (minpoly.aeval F (⟨x, hx⟩ : M))
        rw [map_zero, ← Polynomial.aeval_algHom_apply] at h
        exact h
      exact mem_separableClosure_iff.mpr (hP_sep.of_dvd (minpoly.dvd F x hP_eval))
    have hle : (M₁ ⊔ M₂ : IntermediateField F E) ≤ separableClosure F E :=
      sup_le (hmem_sep M₁) (hmem_sep M₂)
    refine ⟨fun x => ?_⟩
    have hP_sep : (minpoly F (x.val : E)).Separable := mem_separableClosure_iff.mp (hle x.property)
    have hP_eval : Polynomial.aeval x (minpoly F (x.val : E)) = 0 := by
      have h1 : (M₁ ⊔ M₂).val (Polynomial.aeval x (minpoly F (x.val : E))) = 0 := by
        rw [← Polynomial.aeval_algHom_apply]
        exact minpoly.aeval F (x.val : E)
      exact (M₁ ⊔ M₂).val.injective (h1.trans (map_zero _).symm)
    exact hP_sep.of_dvd (minpoly.dvd F x hP_eval)
  exact ⟨⟩

/-- A finite-dimensional extension of a global function field over `ZMod p` is a `FunctionField`. -/
theorem functionField_of_finiteDimensional (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (E : Type*) [Field E] [Algebra F E] [FiniteDimensional F E] :
    @FunctionField (ZMod p) E _ _
      (((algebraMap F E).comp (algebraMap (RatFunc (ZMod p)) F)).toAlgebra) := by
  let _ : Algebra (RatFunc (ZMod p)) E :=
    ((algebraMap F E).comp (algebraMap (RatFunc (ZMod p)) F)).toAlgebra
  have : IsScalarTower (RatFunc (ZMod p)) F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.Finite.trans F E

/-- Every finite subgroup of the multiplicative group of a field is cyclic. -/
theorem isCyclic_of_finite_subgroup_units {K : Type*} [Field K] (H : Subgroup Kˣ) [Finite H] :
    IsCyclic H := by
  have : Fintype H := Fintype.ofFinite H
  apply isCyclic_of_card_pow_eq_one_le
  intro n hn
  let S : Finset K := (Finset.univ.filter fun x : H => x ^ n = 1).image (fun x : H => x.val.val)
  have hinj : Function.Injective (fun x : H => x.val.val) :=
    fun a b h => Subtype.ext (Units.ext h)
  have hcard : (Finset.univ.filter fun x : H => x ^ n = 1).card = S.card :=
    (Finset.card_image_of_injective _ hinj).symm
  rw [hcard]
  let P : Polynomial K := Polynomial.X ^ n - 1
  have hP_deg : P.natDegree = n := by
    have hlt : (1 : Polynomial K).natDegree < (Polynomial.X ^ n : Polynomial K).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hn
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hP_ne : P ≠ 0 := fun h0 => hn.ne' (by rw [← hP_deg, h0, Polynomial.natDegree_zero])
  have hsub : S.val ≤ P.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
    have hxn : x ^ n = 1 := (Finset.mem_filter.mp hx).2
    simpa only [Subgroup.coe_pow, Subgroup.coe_one, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun y : H => y.val.val) hxn
  exact (Multiset.card_le_card hsub).trans ((Polynomial.card_roots' P).trans hP_deg.le)

/-- Every finite abelian group whose cardinality is divisible by a prime `q` admits a
subgroup of index `q`. -/
theorem exists_prime_index_subgroup_of_comm.{u} {G : Type u} [CommGroup G] [Finite G]
    (q : ℕ) (hq : Nat.Prime q) (hdvd : q ∣ Nat.card G) :
    ∃ H : Subgroup G, H.index = q := by
  have hmain : ∀ (n : ℕ) (A : Type u) [CommGroup A] [Finite A],
      Nat.card A = n → q ∣ n → ∃ H : Subgroup A, H.index = q := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A _ _ hcard hqn
      have : Fact q.Prime := ⟨hq⟩
      have : Fintype A := Fintype.ofFinite A
      have hn_pos : 0 < n := hcard ▸ Nat.card_pos
      obtain ⟨g₀, hg₀_ord⟩ := exists_prime_orderOf_dvd_card q (Nat.card_eq_fintype_card (α := A) ▸ hcard ▸ hqn)
      let C : Subgroup A := Subgroup.zpowers g₀
      have hC_card : Nat.card C = q := by rw [Nat.card_zpowers, hg₀_ord]
      let m := Nat.card (A ⧸ C)
      have hmul : q * m = n := by
        have h1 := Subgroup.card_mul_index C
        rw [hC_card, Subgroup.index_eq_card, hcard] at h1
        exact h1
      have hm_lt : m < n := by
        have hm_pos : 0 < m := Nat.card_pos
        have hq1 : 1 < q := hq.one_lt
        nlinarith
      by_cases hqm : q ∣ m
      · obtain ⟨K, hK_idx⟩ := ih m hm_lt (A ⧸ C) rfl hqm
        refine ⟨K.comap (QuotientGroup.mk' C), ?_⟩
        rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective C), hK_idx]
      · let f : A →* A :=
          { toFun := fun x => x ^ m
            map_one' := one_pow m
            map_mul' := fun a b => mul_pow a b m }
        have hrange_le : f.range ≤ C := by
          rintro _ ⟨x, rfl⟩
          rw [← QuotientGroup.eq_one_iff]
          have : Fintype (A ⧸ C) := Fintype.ofFinite _
          have h1 : (QuotientGroup.mk' C x) ^ m = 1 := by
            dsimp only [m]; rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
          simpa [f, map_pow] using h1
        have hfg0_ne : f g₀ ≠ 1 := fun h1 => by
          have hd : orderOf g₀ ∣ m := orderOf_dvd_of_pow_eq_one h1
          rw [hg₀_ord] at hd
          exact hqm hd
        have hcard_dvd : Nat.card f.range ∣ q := by
          rw [← hC_card]
          exact Subgroup.card_dvd_of_le hrange_le
        have hcard_rng : Nat.card f.range = q := by
          rcases (Nat.dvd_prime hq).mp hcard_dvd with h1 | hq'
          · exfalso
            obtain ⟨a, ha⟩ := Nat.card_eq_one_iff_exists.mp h1
            have heq : (⟨f g₀, g₀, rfl⟩ : f.range) = 1 := (ha _).trans (ha 1).symm
            exact hfg0_ne (congrArg Subtype.val heq)
          · exact hq'
        refine ⟨f.ker, ?_⟩
        rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, hcard_rng]
  exact hmain (Nat.card G) G rfl hdvd

/-- Frobenius-compatibility helper: if `E / F` is unramified at `v` and `w ∣ v`, then for a
Frobenius lift `γ` of `v` at `W pv`, `γ ^ f_v` maps under `isoAut.symm` to an `Aut E`-conjugate
of a Frobenius lift at `W_E w`, so `η₁ (γ ^ f_v) = η_E (Frob_w)`. -/
theorem frob_pow_eval_eq_of_descent
    (p q : ℕ) [hp : Fact p.Prime] (_hq : Nat.Prime q)
    {F k_alg : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Field k_alg] [IsAlgClosed k_alg] (ι : k_alg ≃+* ℂ)
    {k_F : Type} [Field k_F] [Algebra k_F F] [Algebra (RatFunc k_F) F]
    (hF : IsGlobalFunctionField k_F F)
    (E : IntermediateField F (BF F)) [FiniteDimensional F E] [IsGalois F E]
    {k_E : Type} [Field k_E] [Algebra k_E E] [Algebra (RatFunc k_E) E]
    (hE : IsGlobalFunctionField k_E E)
    (W : PlaceF F → ValuationSubring (BF F))
    (hW : ∀ v, (W v).comap (algebraMap F (BF F)) = v.val)
    (W_E : PlaceF E → ValuationSubring (AlgebraicClosure E))
    (hWE : ∀ pw, (W_E pw).comap (algebraMap E (AlgebraicClosure E)) = pw.val)
    (hWE_compat : ∀ w : GlobalFunctionFieldPlace k_E E, ∃ γ_lift : BF F ≃ₐ[F] BF F,
      W_E (placeEquiv hE w) =
        (W (placeEquiv hF (placeBelow hF hE w))).comap
          (γ_lift.toRingHom.comp (algClosureEquiv E).toRingHom))
    (v : GlobalFunctionFieldPlace k_F F)
    (hinert : ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, s.val ∈ E.fixingSubgroup)
    (γ : (W (placeEquiv hF v)).decompositionSubgroup F)
    (hγ : ∀ x : W (placeEquiv hF v), (W (placeEquiv hF v)).valuation
      ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1)
    (η₁ : (BF F ≃ₐ[F] BF F) →* k_algˣ)
    (η_E : (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) →* k_algˣ)
    (hη₁_ext : ∀ h : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E,
      η₁ (((algClosureEquiv E).symm.trans h).trans (algClosureEquiv E) |>.restrictScalars F) = η_E h)
    (w : GlobalFunctionFieldPlace k_E E)
    (hwv : w.valSubring.comap (algebraMap F E) = v.valSubring)
    (χ : (FunctionFieldAdeleRing k_F F)ˣ →* ℂˣ)
    (Nm : (FunctionFieldAdeleRing k_E E)ˣ →* (FunctionFieldAdeleRing k_F F)ˣ)
    (hηE_frob : ∀ γw : (W_E (placeEquiv hE w)).decompositionSubgroup E,
      (∀ x : W_E (placeEquiv hE w), (W_E (placeEquiv hE w)).valuation
        ((γw⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField w.valSubring)) < 1) →
      χ (Nm (ideleSingle k_E E w (uniformizerAt hE w))) = Units.map ι.toMonoidHom (η_E γw.val)) :
    Units.map ι.toMonoidHom (η₁ (γ.val ^ Nat.card (TorD.dGal E (W (placeEquiv hF v))))) =
      χ (Nm (ideleSingle k_E E w (uniformizerAt hE w))) := by
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  let pv := placeEquiv hF v
  let V := W pv
  let d := Nat.card (TorD.dGal E V)
  let e : AlgebraicClosure E ≃ₐ[E] BF F := algClosureEquiv E
  -- By `unramified_decomp_info`, `Nat.card (ResidueField w₀.valSubring) = (Nat.card (ResidueField v.valSubring)) ^ d`
  -- AND `γ ^ d` is a Frobenius lift for `w₀ = placeAbove ... 1` (hence conjugated by `γ_lift⁻¹`, for `w`)!
  obtain ⟨_, _, hd_res⟩ := unramified_decomp_info p hE pv V (hW pv) hinert γ hγ
  let w₀ := placeAbove hE pv V (hW pv) 1
  -- `γ ^ d ∈ E.fixingSubgroup`!
  have hγd_fix : γ.val ^ d ∈ E.fixingSubgroup := by
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_pow]
    let gE : TorD.dGal E V := ⟨AlgEquiv.restrictNormalHom E γ.val, γ.val, γ.property, rfl⟩
    have : Fintype (TorD.dGal E V) := Fintype.ofFinite _
    have h1 : gE ^ d = 1 := by dsimp only [d]; rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    exact congrArg Subtype.val h1
  -- Conjugate `γ ^ d` by `γ_lift⁻¹` (from `hWE_compat w`) to land in `W_E w`!
  obtain ⟨γ_lift, hγ_lift⟩ := hWE_compat w
  have hvb : placeBelow hF hE w = v := GlobalFunctionFieldPlace.ext_valSubring hwv
  rw [hvb] at hγ_lift
  let t_F : BF F ≃ₐ[F] BF F := γ_lift⁻¹ * (γ.val ^ d) * γ_lift
  have htF_fix : t_F ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hgx : γ_lift x ∈ E := (IntermediateField.normal_iff_forall_map_le.mp (inferInstance : Normal F E) γ_lift.toAlgHom) ⟨x, hx, rfl⟩
    change γ_lift⁻¹ ((γ.val ^ d) (γ_lift x)) = x
    rw [(IntermediateField.mem_fixingSubgroup_iff E (γ.val ^ d)).mp hγd_fix (γ_lift x) hgx]
    exact γ_lift.symm_apply_apply x
  let t_FE : BF F ≃ₐ[E] BF F :=
    { t_F.toRingEquiv with
      commutes' := fun y => (IntermediateField.mem_fixingSubgroup_iff E t_F).mp htF_fix y.val y.property }
  let γw : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := (e.trans t_FE).trans e.symm
  have hγw_emb : (((e.symm.trans γw).trans e).restrictScalars F) = t_F := by
    ext x; simp [γw, t_FE]
  have hη₁_eq : η₁ (γ.val ^ d) = η_E γw := by
    rw [← hη₁_ext γw, hγw_emb]
    change η₁ (γ.val ^ d) = η₁ (γ_lift⁻¹ * (γ.val ^ d) * γ_lift)
    rw [map_mul, map_mul, map_inv, mul_comm (η₁ γ_lift)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  rw [hη₁_eq]
  -- Prove `γw` is a Frobenius lift at `W_E (placeEquiv hE w)`!
  let ψ_ring : AlgebraicClosure E ≃+* BF F := e.toRingEquiv.trans γ_lift.toRingEquiv
  have hγw_apply (y : AlgebraicClosure E) : ψ_ring (γw y) = (γ.val ^ d) (ψ_ring y) := by
    change γ_lift (e (e.symm (t_F (e y)))) = (γ.val ^ d) (γ_lift (e y))
    rw [e.apply_symm_apply]; simp [t_F]
  have hγw_inv_apply (y : AlgebraicClosure E) : ψ_ring (γw⁻¹ y) = ((γ.val ^ d)⁻¹) (ψ_ring y) := by
    apply (γ.val ^ d).injective
    rw [← hγw_apply]
    change ψ_ring (γw (γw.symm y)) = (γ.val ^ d) ((γ.val ^ d).symm (ψ_ring y))
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  have hγw_dec : γw ∈ (W_E (placeEquiv hE w)).decompositionSubgroup E := by
    apply TorD.preservesVal
    intro y hy
    have hyV : ψ_ring y ∈ V := (SetLike.ext_iff.mp hγ_lift y).mp hy
    refine (SetLike.ext_iff.mp hγ_lift (γw y)).mpr ?_
    change ψ_ring (γw y) ∈ V
    rw [hγw_apply]
    exact ((⟨γ.val ^ d, Subgroup.pow_mem _ γ.property d⟩ : V.decompositionSubgroup F) • (⟨ψ_ring y, hyV⟩ : V)).property
  -- Residue field card of `w` equals residue field card of `w₀` equals `(q v) ^ d`!
  have hres_w : Nat.card (IsLocalRing.ResidueField w.valSubring) =
      Nat.card (IsLocalRing.ResidueField v.valSubring) ^ d := by
    obtain ⟨δ, hδ⟩ := galois_place_transitive hE pv V (hW pv) w hwv
    have hδ_vs : w.valSubring = (placeAbove hE pv V (hW pv) δ).valSubring :=
      congrArg GlobalFunctionFieldPlace.valSubring hδ
    let rw_eq : w.valSubring ≃+* w₀.valSubring :=
      { toFun := fun x => ⟨δ x.val, (SetLike.ext_iff.mp hδ_vs x.val).mp x.property⟩
        invFun := fun x => ⟨δ.symm x.val, (SetLike.ext_iff.mp hδ_vs (δ.symm x.val)).mpr (by
          change (δ (δ.symm x.val) : BF F) ∈ V; rw [δ.apply_symm_apply]; exact x.property)⟩
        left_inv := fun x => Subtype.ext (δ.symm_apply_apply x.val)
        right_inv := fun x => Subtype.ext (δ.apply_symm_apply x.val)
        map_mul' := fun x y => Subtype.ext (map_mul δ x.val y.val)
        map_add' := fun x y => Subtype.ext (map_add δ x.val y.val) }
    rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv rw_eq).toEquiv]
    exact hd_res
  -- Helper: `(γ⁻¹)^m x - x^(q^m)` has valuation `< 1` in `V` for all `m : ℕ`!
  have hpow_frob : ∀ (m : ℕ) (z : V),
      V.valuation (((γ⁻¹).val ^ m) z.val - z.val ^ (Nat.card (IsLocalRing.ResidueField v.valSubring) ^ m)) < 1 := by
    intro m
    induction m with
    | zero => intro z; simp [zero_lt_one]
    | succ m ih =>
      intro z
      let qv := Nat.card (IsLocalRing.ResidueField v.valSubring)
      have hst : (γ⁻¹).val z.val ∈ V := (γ⁻¹ • z).property
      have hstep1 : V.valuation (((γ⁻¹).val ^ m) ((γ⁻¹).val z.val) - ((γ⁻¹).val z.val) ^ (qv ^ m)) < 1 :=
        ih ⟨(γ⁻¹).val z.val, hst⟩
      have hchar_res : CharP (IsLocalRing.ResidueField v.valSubring) p := by
        have : CharP v.valSubring p :=
          ⟨fun n => by rw [← Subtype.coe_inj]; simp [CharP.cast_eq_zero_iff F p]⟩
        exact CharP.of_ringHom_of_ne_zero (IsLocalRing.residue v.valSubring) p hp.out.ne_zero
      have hres_fin : Finite (IsLocalRing.ResidueField v.valSubring) := LB4.residue_finite F (ZMod p) pv
      have : Fintype (IsLocalRing.ResidueField v.valSubring) := Fintype.ofFinite _
      obtain ⟨r_deg, _, hqv_pow⟩ := FiniteField.card (IsLocalRing.ResidueField v.valSubring) p
      have hqv_eq : qv = p ^ (r_deg : ℕ) := by
        change Nat.card (IsLocalRing.ResidueField v.valSubring) = _
        rw [Nat.card_eq_fintype_card]; exact hqv_pow
      have hchar_B : CharP (BF F) p :=
        CharP.of_ringHom_of_ne_zero (algebraMap F (BF F)) p hp.out.ne_zero
      have : ExpChar (BF F) p := ExpChar.prime hp.out
      have hstep2 : V.valuation (((γ⁻¹).val z.val) ^ (qv ^ m) - z.val ^ (qv ^ (m + 1))) < 1 := by
        have hexp : qv ^ m = p ^ ((r_deg : ℕ) * m) := by rw [hqv_eq, pow_mul]
        rw [pow_succ', pow_mul, hexp, ← sub_pow_char_pow (R := BF F) (p := p) _ _ ((r_deg : ℕ) * m), map_pow]
        exact pow_lt_one₀ zero_le (hγ z) (pow_ne_zero _ hp.out.ne_zero)
      have hsum : ((γ⁻¹).val ^ (m + 1)) z.val - z.val ^ (qv ^ (m + 1)) =
          (((γ⁻¹).val ^ m) ((γ⁻¹).val z.val) - ((γ⁻¹).val z.val) ^ (qv ^ m)) +
          (((γ⁻¹).val z.val) ^ (qv ^ m) - z.val ^ (qv ^ (m + 1))) := by
        rw [pow_succ]; change ((γ⁻¹).val ^ m) ((γ⁻¹).val z.val) - _ = _; ring
      rw [hsum]
      exact (V.valuation.map_add _ _).trans_lt (max_lt hstep1 hstep2)
  have hγw_frob : ∀ x : W_E (placeEquiv hE w), (W_E (placeEquiv hE w)).valuation
      ((⟨γw, hγw_dec⟩⁻¹ : (W_E (placeEquiv hE w)).decompositionSubgroup E).val x.val -
        x.val ^ Nat.card (IsLocalRing.ResidueField w.valSubring)) < 1 := by
    intro x
    have hxV : ψ_ring x.val ∈ V := (SetLike.ext_iff.mp hγ_lift x.val).mp x.property
    have hlt_V : V.valuation (ψ_ring ((⟨γw, hγw_dec⟩⁻¹ : (W_E (placeEquiv hE w)).decompositionSubgroup E).val x.val -
        x.val ^ Nat.card (IsLocalRing.ResidueField w.valSubring))) < 1 := by
      rw [map_sub, map_pow, hres_w]
      change V.valuation (ψ_ring (γw⁻¹ x.val) - (ψ_ring x.val) ^ (Nat.card (IsLocalRing.ResidueField v.valSubring) ^ d)) < 1
      rw [hγw_inv_apply]
      have hinv_pow : (γ.val ^ d)⁻¹ = (γ⁻¹).val ^ d := by rw [← inv_pow]; rfl
      rw [hinv_pow]
      exact hpow_frob d ⟨ψ_ring x.val, hxV⟩
    by_cases hz : (⟨γw, hγw_dec⟩⁻¹ : (W_E (placeEquiv hE w)).decompositionSubgroup E).val x.val -
        x.val ^ Nat.card (IsLocalRing.ResidueField w.valSubring) = 0
    · rw [hz, map_zero]; exact zero_lt_one
    · have hψz : ψ_ring _ ≠ 0 := (map_ne_zero ψ_ring).mpr hz
      have hnotV : (ψ_ring _)⁻¹ ∉ V := fun hm =>
        not_lt_of_ge ((V.valuation_le_one_iff _).mpr hm)
          (by rw [map_inv₀]; exact (one_lt_inv₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hψz))).mpr hlt_V)
      have hnotW : ((⟨γw, hγw_dec⟩⁻¹ : (W_E (placeEquiv hE w)).decompositionSubgroup E).val x.val -
          x.val ^ Nat.card (IsLocalRing.ResidueField w.valSubring))⁻¹ ∉ W_E (placeEquiv hE w) := fun hm =>
        hnotV (by have h1 : ψ_ring _⁻¹ ∈ V := (SetLike.ext_iff.mp hγ_lift _).mp hm; rwa [map_inv₀] at h1)
      exact (W_E (placeEquiv hE w)).mem_nonunits_iff.mp
        ((W_E (placeEquiv hE w)).mem_nonunits_iff_or.mpr (Or.inr hnotW))
  exact (hηE_frob ⟨γw, hγw_dec⟩ hγw_frob).symm

end WeilDegAndAbelian

section PrimeAndPrimePow

set_option maxHeartbeats 1200000 in
/-- Strong induction helper for prime `ℓ ≠ p`: if there exists an abelian Galois extension
`L / F` of degree `m` coprime to `ℓ` whose constant field `k_L` has `ℓ ∣ |k_Lˣ|`, and `L / F`
is unramified on `U`, then any exponent-`ℓ` idele class character `χ` unramified on `U` arises
from a finite-image Galois character `η` unramified on `U`. -/
theorem gl1_existence_prime_ne_char_aux
    (p l ℓ : ℕ) [hp : Fact p.Prime] [hl : Fact l.Prime] (hp_ne_l : p ≠ l)
    (hℓ : Nat.Prime ℓ) (hne : p ≠ ℓ)
    {k_alg : Type} [NormedField k_alg] [NormedAlgebra (Padic l) k_alg]
    [Algebra.IsAlgebraic (Padic l) k_alg] [IsAlgClosed k_alg] (ι : k_alg ≃+* ℂ) :
    ∀ (m : ℕ), 0 < m → Nat.Coprime m ℓ →
    ∀ {F k_F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
      [Field k_F] [Algebra k_F F] [Algebra (RatFunc k_F) F]
      (hF : IsGlobalFunctionField k_F F)
      (W : PlaceF F → ValuationSubring (BF F))
      (_hW : ∀ v, (W v).comap (algebraMap F (BF F)) = v.val)
      (U : Set (GlobalFunctionFieldPlace k_F F)) (_hUc : Uᶜ.Finite)
      (L : IntermediateField F (BF F)) [FiniteDimensional F L] [IsGalois F L]
      (_hL_comm : ∀ a b : L ≃ₐ[F] L, a * b = b * a)
      (_hL_deg : Nat.card (L ≃ₐ[F] L) = m)
      (_hL_unram : ∀ v ∈ U, ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, s.val ∈ L.fixingSubgroup)
      {k_L : Type} [Field k_L] [Algebra k_L L] [Algebra (RatFunc k_L) L]
      (_hL_gff : IsGlobalFunctionField k_L L)
      (_hL_roots : ℓ ∣ Nat.card k_Lˣ)
      (χ : (FunctionFieldAdeleRing k_F F)ˣ →* ℂˣ),
      IsLocallyConstant χ →
      (∀ x : Fˣ, χ (diagonalUnitsEmbedding hF x) = 1) →
      (∀ v ∈ U, ∀ u ∈ localUnits v, χ (ideleSingle k_F F v u) = 1) →
      (∀ a : (FunctionFieldAdeleRing k_F F)ˣ, χ a ^ ℓ = 1) →
      ∃ (M : IntermediateField F (BF F)) (_ : FiniteDimensional F M) (_ : IsGalois F M)
        (η : (BF F ≃ₐ[F] BF F) →* k_algˣ),
        (∀ g, g ∈ M.fixingSubgroup → η g = 1) ∧
        (∀ v ∈ U, ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, η s.val = 1) ∧
        (∀ v ∈ U, ∀ γ : (W (placeEquiv hF v)).decompositionSubgroup F,
          (∀ x : W (placeEquiv hF v), (W (placeEquiv hF v)).valuation
            ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1) →
          χ (ideleSingle k_F F v (uniformizerAt hF v)) = Units.map ι.toMonoidHom (η γ.val)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm_pos hcop F k_F _ _ _ _ _ _ hF W hW U hUc L _ _ hL_comm hL_deg hL_unram k_L _ _ _ hL_gff hL_roots
      χ hχ_lc hχ_prin hχ_unram hχ_pow
    have : CharP F p :=
      CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
    by_cases hm1 : m = 1
    · -- Base case: `m = 1` ⇒ `L = ⊥`, so `k_F ≃ k_L` and `ℓ ∣ |k_Fˣ|`!
      have hfin1 : Module.finrank F L = 1 := by
        rw [← IsGalois.card_aut_eq_finrank F L, hL_deg, hm1]
      have hbot : L = ⊥ := IntermediateField.finrank_eq_one_iff.mp hfin1
      have hcard_k : Nat.card k_Fˣ = Nat.card k_Lˣ := by
        let eFL : F ≃+* L :=
          { toFun := algebraMap F L
            invFun := fun x => (IntermediateField.mem_bot.mp (hbot ▸ x.property)).choose
            left_inv := fun x => by
              have h1 := (IntermediateField.mem_bot.mp (hbot ▸ (algebraMap F L x).property)).choose_spec
              exact (algebraMap F (BF F)).injective h1
            right_inv := fun x => Subtype.ext ((IntermediateField.mem_bot.mp (hbot ▸ x.property)).choose_spec)
            map_mul' := map_mul _
            map_add' := map_add _ }
        have hchar_kF : CharP k_F p :=
          ⟨fun n => by rw [← (algebraMap k_F F).injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff F p]⟩
        have hchar_L : CharP L p :=
          CharP.of_ringHom_of_ne_zero (algebraMap F L) p hp.out.ne_zero
        have hchar_kL : CharP k_L p :=
          ⟨fun n => by rw [← (algebraMap k_L L).injective.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff L p]⟩
        let _ : Algebra (ZMod p) F := (ZMod.castHom (dvd_refl p) F).toAlgebra
        let _ : Algebra (ZMod p) L := (ZMod.castHom (dvd_refl p) L).toAlgebra
        have hkF_eq (x : F) : (∃ c : k_F, algebraMap k_F F c = x) ↔ IsIntegral (ZMod p) x := by
          constructor
          · rintro ⟨c, rfl⟩
            have : Finite k_F := hF.1
            have : Fintype k_F := Fintype.ofFinite k_F
            refine ⟨Polynomial.X ^ Nat.card k_F - Polynomial.X, ?_, ?_⟩
            · apply Polynomial.monic_X_pow_sub
              rw [Polynomial.degree_X]
              exact_mod_cast (show 1 < Nat.card k_F by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card)
            · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, ← map_pow,
                Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]
          · intro hx
            obtain ⟨P, hP_mon, hP_eval⟩ := hx
            let zF : ZMod p →+* k_F := ZMod.castHom (dvd_refl p) k_F
            have halg : IsAlgebraic k_F x := by
              refine ⟨P.map zF, (hP_mon.map _).ne_zero, ?_⟩
              rw [Polynomial.aeval_def, Polynomial.eval₂_map]
              have huniq : (algebraMap k_F F).comp zF = algebraMap (ZMod p) F := Subsingleton.elim _ _
              rw [huniq]; exact hP_eval
            exact hF.2.2.2 x halg
        have hkL_eq (y : L) : (∃ c : k_L, algebraMap k_L L c = y) ↔ IsIntegral (ZMod p) y := by
          constructor
          · rintro ⟨c, rfl⟩
            have : Finite k_L := hL_gff.1
            have : Fintype k_L := Fintype.ofFinite k_L
            refine ⟨Polynomial.X ^ Nat.card k_L - Polynomial.X, ?_, ?_⟩
            · apply Polynomial.monic_X_pow_sub
              rw [Polynomial.degree_X]
              exact_mod_cast (show 1 < Nat.card k_L by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card)
            · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, ← map_pow,
                Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]
          · intro hy
            obtain ⟨P, hP_mon, hP_eval⟩ := hy
            let zL : ZMod p →+* k_L := ZMod.castHom (dvd_refl p) k_L
            have halg : IsAlgebraic k_L y := by
              refine ⟨P.map zL, (hP_mon.map _).ne_zero, ?_⟩
              rw [Polynomial.aeval_def, Polynomial.eval₂_map]
              have huniq : (algebraMap k_L L).comp zL = algebraMap (ZMod p) L := Subsingleton.elim _ _
              rw [huniq]; exact hP_eval
            exact hL_gff.2.2.2 y halg
        have hmap_kF (c : k_F) : ∃ d : k_L, algebraMap k_L L d = eFL (algebraMap k_F F c) := by
          rw [hkL_eq]
          obtain ⟨P, hP_mon, hP_eval⟩ := (hkF_eq _).mp ⟨c, rfl⟩
          refine ⟨P, hP_mon, ?_⟩
          have h1 := congrArg eFL.toRingHom hP_eval
          rw [map_zero, Polynomial.hom_eval₂] at h1
          have huniq : eFL.toRingHom.comp (algebraMap (ZMod p) F) = algebraMap (ZMod p) L :=
            Subsingleton.elim _ _
          rwa [huniq] at h1
        have hmap_kL (d : k_L) : ∃ c : k_F, algebraMap k_F F c = eFL.symm (algebraMap k_L L d) := by
          rw [hkF_eq]
          obtain ⟨P, hP_mon, hP_eval⟩ := (hkL_eq _).mp ⟨d, rfl⟩
          refine ⟨P, hP_mon, ?_⟩
          have h1 := congrArg eFL.symm.toRingHom hP_eval
          rw [map_zero, Polynomial.hom_eval₂] at h1
          have huniq : eFL.symm.toRingHom.comp (algebraMap (ZMod p) L) = algebraMap (ZMod p) F :=
            Subsingleton.elim _ _
          rwa [huniq] at h1
        choose fKL hfKL using hmap_kF
        choose fLK hfLK using hmap_kL
        let eqK : k_F ≃+* k_L :=
          { toFun := fKL
            invFun := fLK
            left_inv := fun c => (algebraMap k_F F).injective (by
              rw [hfLK, hfKL, eFL.symm_apply_apply])
            right_inv := fun d => (algebraMap k_L L).injective (by
              rw [hfKL, hfLK, eFL.apply_symm_apply])
            map_mul' := fun a b => (algebraMap k_L L).injective (by
              rw [map_mul, hfKL, hfKL, hfKL, map_mul, map_mul])
            map_add' := fun a b => (algebraMap k_L L).injective (by
              rw [map_add, hfKL, hfKL, hfKL, map_add, map_add]) }
        exact Nat.card_congr (Units.mapEquiv eqK.toMulEquiv).toEquiv
      obtain ⟨M, hM_fd, hM_gal, η, hη_fac, _, hη_unram, hη_frob⟩ :=
        gl1_existence_prime_ne_char_roots p l ℓ hp_ne_l hℓ hne F k_alg ι hF (hcard_k ▸ hL_roots) W hW U hUc
          χ hχ_lc hχ_prin hχ_unram hχ_pow
      exact ⟨M, hM_fd, hM_gal, η, hη_fac, hη_unram, hη_frob⟩
    · -- Inductive step `m > 1`: pick prime `q ∣ m` (`q ≠ ℓ`), build prime-degree Galois `E ≤ L`!
      have hm_gt1 : 1 < m := by omega
      let q := m.minFac
      have hq : Nat.Prime q := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      have hcop_qℓ : Nat.Coprime q ℓ := hcop.coprime_dvd_left hq_dvd
      let commL : CommGroup (L ≃ₐ[F] L) := { (inferInstance : Group (L ≃ₐ[F] L)) with mul_comm := hL_comm }
      obtain ⟨H, hH_idx⟩ := @exists_prime_index_subgroup_of_comm (L ≃ₐ[F] L) commL inferInstance q hq (hL_deg ▸ hq_dvd)
      have hH_norm : H.Normal := ⟨fun n hn g => by
        rw [hL_comm g n, mul_assoc, mul_inv_cancel, mul_one]; exact hn⟩
      let E : IntermediateField F (BF F) := (IntermediateField.fixedField H).map L.val
      let eE_fix : IntermediateField.fixedField H ≃ₐ[F] E := (IntermediateField.fixedField H).equivMap L.val
      have hE_le_L : E ≤ L := fun x hx => by
        obtain ⟨y, _, rfl⟩ := hx; exact y.property
      have hE_fd : FiniteDimensional F E := Module.Finite.equiv eE_fix.toLinearEquiv
      have hE_gal : IsGalois F E := by
        have h1 : IsGalois F (IntermediateField.fixedField H) := IsGalois.of_fixedField_normal_subgroup H
        exact IsGalois.of_algEquiv eE_fix
      have hE_deg : Nat.card (E ≃ₐ[F] E) = q := by
        rw [IsGalois.card_aut_eq_finrank F E]
        have h1 : Module.finrank F E = Module.finrank F (IntermediateField.fixedField H) :=
          LinearEquiv.finrank_eq eE_fix.symm.toLinearEquiv
        rw [h1]
        have h2 := IntermediateField.finrank_fixedField_eq_card H
        have hmul := Module.finrank_mul_finrank F (IntermediateField.fixedField H) L
        have hcard_L : Module.finrank F L = m := by rw [← IsGalois.card_aut_eq_finrank F L, hL_deg]
        have hidx := Subgroup.card_mul_index H
        rw [h2, hcard_L] at hmul
        rw [hH_idx, hL_deg] at hidx
        have hH_pos : 0 < Nat.card H := Nat.card_pos
        exact Nat.eq_of_mul_eq_mul_right hH_pos (by linarith)
      obtain ⟨k_E, _, _, _, hE_gff, _, _, _⟩ := mk_global_function_field p F E
      obtain ⟨W_E, hWE, hWE_compat⟩ := buildProlongation hF E hE_gff W hW
      have hE_unram : ∀ v ∈ U, ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, s.val ∈ E.fixingSubgroup :=
        fun v hv s hs => IntermediateField.fixingSubgroup_antitone hE_le_L (hL_unram v hv s hs)
      obtain ⟨Nm, hNm_cont, hNm_glob, hNm_unit, hNm_unif, _⟩ :=
        prime_galois_ideleNorm p q hq hF E hE_deg hE_gff W hW
      let U_E : Set (GlobalFunctionFieldPlace k_E E) :=
        {w | ∃ v ∈ U, w.valSubring.comap (algebraMap F E) = v.valSubring}
      have hUE_cofin : U_Eᶜ.Finite := by
        have hsub : U_Eᶜ ⊆ ⋃ v ∈ Uᶜ, Set.range (placeAbove hE_gff (placeEquiv hF v) (W (placeEquiv hF v)) (hW _)) := by
          intro w hw
          let v := placeBelow hF hE_gff w
          have hv_not : v ∈ Uᶜ := fun hvU => hw ⟨v, hvU, rfl⟩
          obtain ⟨γ, hγ⟩ := galois_place_transitive hE_gff (placeEquiv hF v) (W (placeEquiv hF v)) (hW _) w rfl
          exact Set.mem_biUnion hv_not ⟨γ, hγ.symm⟩
        exact (hUc.biUnion fun v _ => Set.finite_range _).subset hsub
      let eE : AlgebraicClosure E ≃ₐ[E] BF F := algClosureEquiv E
      let algE : Algebra (RatFunc (ZMod p)) E :=
        ((algebraMap F E).comp (algebraMap (RatFunc (ZMod p)) F)).toAlgebra
      have hffE : @FunctionField (ZMod p) E _ _ algE :=
        functionField_of_finiteDimensional p E
      let L_ext : IntermediateField E (BF F) := IntermediateField.extendScalars hE_le_L
      let L_E : IntermediateField E (AlgebraicClosure E) := L_ext.map eE.symm.toAlgHom
      let isoLE_L : L_ext ≃ₐ[F] L :=
        { toFun := fun x => ⟨x.val, x.property⟩
          invFun := fun x => ⟨x.val, x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      have hLext_fd_F : FiniteDimensional F L_ext := Module.Finite.equiv isoLE_L.symm.toLinearEquiv
      have hLext_tower : IsScalarTower F E L_ext := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hLE_fd : FiniteDimensional E L_E := by
        have : FiniteDimensional E L_ext := Module.Finite.of_restrictScalars_finite F E L_ext
        exact Module.Finite.equiv (L_ext.equivMap eE.symm.toAlgHom).toLinearEquiv
      have hLE_gal : IsGalois E L_E := by
        have : IsGalois F L_ext := IsGalois.of_algEquiv isoLE_L.symm
        have : IsGalois E L_ext := IsGalois.tower_top_of_isGalois F E L_ext
        exact IsGalois.of_algEquiv (L_ext.equivMap eE.symm.toAlgHom)
      have hLE_deg : Nat.card (L_E ≃ₐ[E] L_E) = m / q := by
        rw [IsGalois.card_aut_eq_finrank E L_E]
        have h1 : Module.finrank E L_E = Module.finrank E L_ext :=
          LinearEquiv.finrank_eq (L_ext.equivMap eE.symm.toAlgHom).symm.toLinearEquiv
        rw [h1]
        have : FiniteDimensional E L_ext := Module.Finite.of_restrictScalars_finite F E L_ext
        have hmul := Module.finrank_mul_finrank F E L_ext
        have hL_rank : Module.finrank F L_ext = m := by
          rw [LinearEquiv.finrank_eq isoLE_L.toLinearEquiv, ← IsGalois.card_aut_eq_finrank F L, hL_deg]
        have hE_rank : Module.finrank F E = q := by rw [← IsGalois.card_aut_eq_finrank F E, hE_deg]
        rw [hL_rank, hE_rank] at hmul
        have hdiv := congrArg (· / q) hmul
        rwa [Nat.mul_div_cancel_left _ hq.pos] at hdiv
      have hLE_comm : ∀ a b : L_E ≃ₐ[E] L_E, a * b = b * a := by
        let eqLE : L_E ≃ₐ[F] L := ((L_ext.equivMap eE.symm.toAlgHom).symm.restrictScalars F).trans isoLE_L
        let emb_gal : (L_E ≃ₐ[E] L_E) →* (L ≃ₐ[F] L) :=
          { toFun := fun g => (eqLE.symm.trans (g.restrictScalars F)).trans eqLE
            map_one' := by ext x; simp
            map_mul' := fun a b => by ext x; simp }
        have hemb_inj : Function.Injective emb_gal := by
          intro a b hab
          ext x
          have h1 := congrArg (fun f : L ≃ₐ[F] L => eqLE.symm (f (eqLE x))) hab
          simpa [emb_gal] using h1
        intro a b
        exact hemb_inj (by rw [map_mul, map_mul]; exact hL_comm _ _)
      let eqLE_F : L_E ≃+* L := (((L_ext.equivMap eE.symm.toAlgHom).symm.restrictScalars F).trans isoLE_L).toRingEquiv
      let _ : Algebra k_L L_E := (eqLE_F.symm.toRingHom.comp (algebraMap k_L L)).toAlgebra
      let _ : Algebra (RatFunc k_L) L_E := (eqLE_F.symm.toRingHom.comp (algebraMap (RatFunc k_L) L)).toAlgebra
      have : IsScalarTower k_L (RatFunc k_L) L := hL_gff.2.1
      have hLE_gff : IsGlobalFunctionField k_L L_E := by
        refine ⟨hL_gff.1, IsScalarTower.of_algebraMap_eq fun c => ?_, ?_, fun x hx => ?_⟩
        · change eqLE_F.symm (algebraMap k_L L c) = eqLE_F.symm (algebraMap (RatFunc k_L) L (algebraMap k_L (RatFunc k_L) c))
          congr 1; exact IsScalarTower.algebraMap_apply k_L (RatFunc k_L) L c
        · have : FunctionField k_L L := hL_gff.2.2.1
          let eLin : L ≃ₗ[RatFunc k_L] L_E :=
            { eqLE_F.symm with
              map_smul' := fun r x => by
                rw [Algebra.smul_def, Algebra.smul_def]
                exact map_mul eqLE_F.symm (algebraMap (RatFunc k_L) L r) x }
          exact Module.Finite.equiv eLin
        · have hxL : IsAlgebraic k_L (eqLE_F x) := by
            obtain ⟨P, hP0, hPeval⟩ := hx
            refine ⟨P, hP0, ?_⟩
            rw [Polynomial.aeval_def] at hPeval ⊢
            have h1 := congrArg eqLE_F.toRingHom hPeval
            rw [map_zero, Polynomial.hom_eval₂] at h1
            have hcomp : eqLE_F.toRingHom.comp (algebraMap k_L L_E) = algebraMap k_L L := by
              apply RingHom.ext; intro c
              exact eqLE_F.apply_symm_apply (algebraMap k_L L c)
            rwa [hcomp] at h1
          obtain ⟨c, hc⟩ := hL_gff.2.2.2 (eqLE_F x) hxL
          refine ⟨c, ?_⟩
          change eqLE_F.symm (algebraMap k_L L c) = x
          rw [hc, eqLE_F.symm_apply_apply]
      have hLE_unram : ∀ w ∈ U_E, ∀ s ∈ (W_E (placeEquiv hE_gff w)).inertiaSubgroup E, s.val ∈ L_E.fixingSubgroup := by
        intro w hw s hs
        obtain ⟨v, hvU, hwv⟩ := hw
        obtain ⟨γ_lift, hγ_lift⟩ := hWE_compat w
        have hvb : placeBelow hF hE_gff w = v := GlobalFunctionFieldPlace.ext_valSubring hwv
        rw [hvb] at hγ_lift
        let sF : BF F ≃ₐ[F] BF F := γ_lift * (((eE.symm.trans s.val).trans eE).restrictScalars F) * γ_lift⁻¹
        let ψ_ring : AlgebraicClosure E ≃+* BF F := eE.toRingEquiv.trans γ_lift.toRingEquiv
        have hsF_apply (y : AlgebraicClosure E) : sF (ψ_ring y) = ψ_ring (s.val y) := by
          change γ_lift (eE (s.val (eE.symm (γ_lift.symm (γ_lift (eE y)))))) = γ_lift (eE (s.val y))
          rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
        have hsF_dec : sF ∈ (W (placeEquiv hF v)).decompositionSubgroup F := by
          apply TorD.preservesVal
          intro z hz
          let y := ψ_ring.symm z
          have hy : y ∈ W_E (placeEquiv hE_gff w) := (SetLike.ext_iff.mp hγ_lift y).mpr (by
            change ψ_ring (ψ_ring.symm z) ∈ W (placeEquiv hF v); rwa [ψ_ring.apply_symm_apply])
          have hsy : s.val y ∈ W_E (placeEquiv hE_gff w) := (s • (⟨y, hy⟩ : W_E (placeEquiv hE_gff w))).property
          have hmemV : ψ_ring (s.val y) ∈ W (placeEquiv hF v) := (SetLike.ext_iff.mp hγ_lift (s.val y)).mp hsy
          have hzeq : z = ψ_ring y := (ψ_ring.apply_symm_apply z).symm
          rw [hzeq, hsF_apply]; exact hmemV
        have hsF_inert : (⟨sF, hsF_dec⟩ : (W (placeEquiv hF v)).decompositionSubgroup F) ∈
            (W (placeEquiv hF v)).inertiaSubgroup F := by
          rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker]
          ext r
          obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective r
          change IsLocalRing.residue (W (placeEquiv hF v)) ⟨sF z.val, _⟩ = IsLocalRing.residue (W (placeEquiv hF v)) z
          rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, (W (placeEquiv hF v)).valuation_lt_one_iff]
          change (W (placeEquiv hF v)).valuation (sF z.val - z.val) < 1
          let y : W_E (placeEquiv hE_gff w) := ⟨ψ_ring.symm z.val, (SetLike.ext_iff.mp hγ_lift _).mpr (by
            change ψ_ring (ψ_ring.symm z.val) ∈ W (placeEquiv hF v); rw [ψ_ring.apply_symm_apply]; exact z.property)⟩
          have hs_res : IsLocalRing.residue (W_E (placeEquiv hE_gff w)) ⟨s.val y.val, (s • y).property⟩ =
              IsLocalRing.residue (W_E (placeEquiv hE_gff w)) y := by
            have hker : MulSemiringAction.toRingAut ((W_E (placeEquiv hE_gff w)).decompositionSubgroup E)
                (IsLocalRing.ResidueField (W_E (placeEquiv hE_gff w))) s = 1 := hs
            exact congrArg (fun f => f (IsLocalRing.residue (W_E (placeEquiv hE_gff w)) y)) hker
          rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
            (W_E (placeEquiv hE_gff w)).valuation_lt_one_iff] at hs_res
          have hdiff : sF z.val - z.val = ψ_ring (s.val y.val - y.val) := by
            rw [map_sub, ← hsF_apply, show ψ_ring y.val = z.val from ψ_ring.apply_symm_apply z.val]
          rw [hdiff]
          by_cases h0 : s.val y.val - y.val = 0
          · rw [h0, map_zero, map_zero]; exact zero_lt_one
          · have hnotW : (s.val y.val - y.val)⁻¹ ∉ W_E (placeEquiv hE_gff w) := fun hm =>
              not_lt_of_ge (((W_E (placeEquiv hE_gff w)).valuation_le_one_iff _).mpr hm)
                (by rw [map_inv₀]; exact (one_lt_inv₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr h0))).mpr hs_res)
            have hnotV : (ψ_ring (s.val y.val - y.val))⁻¹ ∉ W (placeEquiv hF v) := fun hm =>
              hnotW ((SetLike.ext_iff.mp hγ_lift _).mpr (by change ψ_ring _⁻¹ ∈ W (placeEquiv hF v); rwa [map_inv₀]))
            exact (W (placeEquiv hF v)).mem_nonunits_iff.mp ((W (placeEquiv hF v)).mem_nonunits_iff_or.mpr (Or.inr hnotV))
        have hsF_L : sF ∈ L.fixingSubgroup := hL_unram v hvU ⟨sF, hsF_dec⟩ hsF_inert
        rw [IntermediateField.mem_fixingSubgroup_iff]
        rintro _ ⟨x, hxL, rfl⟩
        have hgx : γ_lift x ∈ L := (IntermediateField.normal_iff_forall_map_le.mp (inferInstance : Normal F L) γ_lift.toAlgHom) ⟨x, hxL, rfl⟩
        have hfix := (IntermediateField.mem_fixingSubgroup_iff L sF).mp hsF_L (γ_lift x) hgx
        have h1 : sF (γ_lift x) = γ_lift (eE (s.val (eE.symm x))) := by
          change γ_lift (eE (s.val (eE.symm (γ_lift.symm (γ_lift x))))) = _
          rw [AlgEquiv.symm_apply_apply]
        rw [h1] at hfix
        exact eE.injective (by
          change eE (s.val (eE.symm x)) = eE (eE.symm x)
          rw [AlgEquiv.apply_symm_apply]
          exact γ_lift.injective hfix)
      -- Apply IH to `(E, χ ∘ Nm, L_E)` of degree `m / q < m`!
      have hmq_lt : m / q < m := Nat.div_lt_self hm_pos hq.one_lt
      have hmq_pos : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm_pos hq_dvd) hq.pos
      have hmq_cop : Nat.Coprime (m / q) ℓ := hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hq_dvd)
      obtain ⟨M_E, hME_fd, hME_gal, η_E, hηE_fac, hηE_unram, hηE_frob⟩ :=
        @ih (m / q) hmq_lt hmq_pos hmq_cop E k_E _ algE hffE _ _ _ hE_gff W_E hWE U_E hUE_cofin L_E _ _ hLE_comm hLE_deg hLE_unram
          k_L _ _ _ hLE_gff hL_roots (χ.comp Nm) (hχ_lc.comp_continuous hNm_cont)
          (fun z => by
            obtain ⟨hz, hEq⟩ := hNm_glob z
            change χ (Nm (diagonalUnitsEmbedding hE_gff z)) = 1
            rw [hEq, hχ_prin])
          (fun w hw u hu => by
            obtain ⟨v, hvU, hwv⟩ := hw
            obtain ⟨u', hu', hEq⟩ := hNm_unit v w hwv u hu
            change χ (Nm (ideleSingle k_E E w u)) = 1
            rw [hEq, hχ_unram v hvU u' hu'])
          (fun a => hχ_pow (Nm a))
      -- Descend `η_E` from `E` to `F` via `descend_galois_char_prime_galois`!
      obtain ⟨M, hM_fd, hM_gal, η₁, hη₁_fac, hη₁_ext, hη₁_unram_aux⟩ :=
        descend_galois_char_prime_galois p q hq ι hF E hE_deg hE_gff W hW U hUc χ hχ_unram Nm hNm_unif
          U_E hUE_cofin (fun w hw => by rcases hw with ⟨v, hvU, hwv⟩; exact ⟨v, hvU, hwv, hE_unram v hvU⟩)
          W_E hWE hWE_compat M_E η_E hηE_fac hηE_unram hηE_frob
      have hη₁_unram : ∀ v ∈ U, ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, η₁ s.val = 1 := by
        intro v hvU s hs
        let w₀ := placeAbove hE_gff (placeEquiv hF v) (W (placeEquiv hF v)) (hW _) 1
        have hw₀_comap : w₀.valSubring.comap (algebraMap F E) = v.valSubring :=
          placeAbove_comap hE_gff (placeEquiv hF v) (W (placeEquiv hF v)) (hW _) 1
        exact hη₁_unram_aux v hvU w₀ ⟨v, hvU, hw₀_comap⟩ hw₀_comap s hs (hE_unram v hvU s hs)
      let c : ℕ := (q.gcdA ℓ % (ℓ : ℤ)).toNat
      have hcq_mod : c * q ≡ 1 [MOD ℓ] := by
        have hbez : (q : ℤ) * q.gcdA ℓ + (ℓ : ℤ) * q.gcdB ℓ = 1 := by
          rw [← Nat.gcd_eq_gcd_ab, hcop_qℓ.gcd_eq_one]; rfl
        have hmod1 : (q.gcdA ℓ * (q : ℤ)) % (ℓ : ℤ) = 1 % (ℓ : ℤ) := by
          have h1 : q.gcdA ℓ * (q : ℤ) = 1 + (ℓ : ℤ) * (-q.gcdB ℓ) := by linarith
          rw [h1, Int.add_mul_emod_self_left]
        rw [Nat.ModEq]
        have hcast : ((c * q : ℕ) : ℤ) % (ℓ : ℤ) = 1 % (ℓ : ℤ) := by
          have hc_eq : (c : ℤ) = q.gcdA ℓ % (ℓ : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hℓ.ne_zero))
          rw [Nat.cast_mul, hc_eq, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, hmod1]
        exact Int.ofNat.inj (by simpa using hcast)
      let η : (BF F ≃ₐ[F] BF F) →* k_algˣ :=
        { toFun := fun g => η₁ g ^ (c * q)
          map_one' := by simp
          map_mul' := fun a b => by rw [map_mul, mul_pow] }
      refine ⟨M, hM_fd, hM_gal, η, fun g hg => by change η₁ g ^ (c * q) = 1; rw [hη₁_fac g hg, one_pow],
        fun v hvU s hs => by change η₁ s.val ^ (c * q) = 1; rw [hη₁_unram v hvU s hs, one_pow],
        fun v hvU γ hγ => ?_⟩
      -- Check `Units.map ι (η γ.val) = χ (ideleSingle v ϖ_v)` using `frob_pow_eval_eq_of_descent`!
      let w₀ := placeAbove hE_gff (placeEquiv hF v) (W (placeEquiv hF v)) (hW _) 1
      have hw₀_comap : w₀.valSubring.comap (algebraMap F E) = v.valSubring :=
        placeAbove_comap hE_gff (placeEquiv hF v) (W (placeEquiv hF v)) (hW _) 1
      have hfrob_d := frob_pow_eval_eq_of_descent p q hq ι hF E hE_gff W hW W_E hWE hWE_compat
        v (hE_unram v hvU) γ hγ η₁ η_E hη₁_ext w₀ hw₀_comap χ Nm (hηE_frob w₀ ⟨v, hvU, hw₀_comap⟩)
      obtain ⟨u', hu', hNm_unif_w₀⟩ := hNm_unif v w₀ hw₀_comap (hE_unram v hvU)
      rw [hNm_unif_w₀, map_mul, map_mul, hχ_unram v hvU u' hu', mul_one, map_pow, map_pow] at hfrob_d
      -- `hfrob_d : (Units.map ι (η₁ γ.val)) ^ d = (χ (ideleSingle v ϖ_v)) ^ d` where `d ∣ q`!
      have hd_dvd_q : Nat.card (TorD.dGal E (W (placeEquiv hF v))) ∣ q :=
        hE_deg ▸ Subgroup.card_subgroup_dvd_card (TorD.dGal E (W (placeEquiv hF v)))
      obtain ⟨k_q, hkq⟩ := hd_dvd_q
      have hpow_q : Units.map ι.toMonoidHom (η₁ γ.val) ^ q = χ (ideleSingle k_F F v (uniformizerAt hF v)) ^ q := by
        rw [hkq, pow_mul, pow_mul]
        rw [map_pow, map_pow] at hfrob_d
        rw [hfrob_d]
      change χ (ideleSingle k_F F v (uniformizerAt hF v)) = Units.map ι.toMonoidHom (η₁ γ.val ^ (c * q))
      rw [map_pow, mul_comm c q, pow_mul, hpow_q, ← pow_mul, mul_comm q c]
      -- Since `c * q ≡ 1 [MOD ℓ]` and `χ ^ ℓ = 1`, `χ(...)^(c*q) = χ(...)`!
      obtain ⟨t, ht⟩ : ∃ t : ℕ, c * q = 1 + ℓ * t := by
        have h1 : (c * q) % ℓ = 1 := by
          rw [Nat.ModEq] at hcq_mod; rw [hcq_mod, Nat.mod_eq_of_lt hℓ.one_lt]
        refine ⟨(c * q) / ℓ, ?_⟩
        have hdiv := Nat.div_add_mod (c * q) ℓ
        omega
      rw [ht, pow_add, pow_one, pow_mul, hχ_pow, one_pow, mul_one]

set_option maxHeartbeats 800000 in
/-- Full prime Kummer GL1 existence (`ℓ ≠ p`, arbitrary constant field `k_F`). -/
theorem gl1_existence_prime_ne_char
    (p l ℓ : ℕ) [hp : Fact p.Prime] [hl : Fact l.Prime] (hp_ne_l : p ≠ l)
    (hℓ : Nat.Prime ℓ) (hne : p ≠ ℓ)
    {F k_alg : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [NormedField k_alg] [NormedAlgebra (Padic l) k_alg]
    [Algebra.IsAlgebraic (Padic l) k_alg] [IsAlgClosed k_alg] (ι : k_alg ≃+* ℂ)
    {k_F : Type} [Field k_F] [Algebra k_F F] [Algebra (RatFunc k_F) F]
    (hF : IsGlobalFunctionField k_F F)
    (W : PlaceF F → ValuationSubring (BF F))
    (hW : ∀ v, (W v).comap (algebraMap F (BF F)) = v.val)
    (U : Set (GlobalFunctionFieldPlace k_F F)) (hUc : Uᶜ.Finite)
    (χ : (FunctionFieldAdeleRing k_F F)ˣ →* ℂˣ)
    (hχ_lc : IsLocallyConstant χ)
    (hχ_prin : ∀ x : Fˣ, χ (diagonalUnitsEmbedding hF x) = 1)
    (hχ_unram : ∀ v ∈ U, ∀ u ∈ localUnits v, χ (ideleSingle k_F F v u) = 1)
    (hχ_pow : ∀ a : (FunctionFieldAdeleRing k_F F)ˣ, χ a ^ ℓ = 1) :
    ∃ (M : IntermediateField F (BF F)) (_ : FiniteDimensional F M) (_ : IsGalois F M)
      (η : (BF F ≃ₐ[F] BF F) →* k_algˣ),
      (∀ g, g ∈ M.fixingSubgroup → η g = 1) ∧
      (∀ v ∈ U, ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, η s.val = 1) ∧
      (∀ v ∈ U, ∀ γ : (W (placeEquiv hF v)).decompositionSubgroup F,
        (∀ x : W (placeEquiv hF v), (W (placeEquiv hF v)).valuation
          ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1) →
        χ (ideleSingle k_F F v (uniformizerAt hF v)) = Units.map ι.toMonoidHom (η γ.val)) := by
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  have : CharP (BF F) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap F (BF F)) p hp.out.ne_zero
  have hℓ_ne_zero : (ℓ : BF F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ ℓ := (CharP.cast_eq_zero_iff (BF F) p ℓ).mp h0
    rcases (Nat.dvd_prime hℓ).mp hdvd with h1 | heq
    · exact hp.out.ne_one h1
    · exact hne heq
  have hP_ne : (Polynomial.X ^ ℓ - 1 : Polynomial (BF F)) ≠ 0 := by
    rw [← Polynomial.C_1]; exact Polynomial.X_pow_sub_C_ne_zero hℓ.pos (1 : BF F)
  have hsep : (Polynomial.X ^ ℓ - 1 : Polynomial (BF F)).Separable := by
    rw [← Polynomial.C_1]; exact Polynomial.separable_X_pow_sub_C (1 : BF F) hℓ_ne_zero one_ne_zero
  have hroots_card : (Polynomial.X ^ ℓ - 1 : Polynomial (BF F)).roots.toFinset.card = ℓ := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits (Polynomial.X ^ ℓ - 1 : Polynomial (BF F))),
      ← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have h1_mem : (1 : BF F) ∈ (Polynomial.X ^ ℓ - 1 : Polynomial (BF F)).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp
  obtain ⟨ζ, hζ_mem, hζ_ne1⟩ : ∃ ζ ∈ (Polynomial.X ^ ℓ - 1 : Polynomial (BF F)).roots.toFinset, ζ ≠ 1 := by
    have hgt : 1 < (Polynomial.X ^ ℓ - 1 : Polynomial (BF F)).roots.toFinset.card := by
      rw [hroots_card]; exact hℓ.one_lt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    by_cases ha1 : a = 1
    · exact ⟨b, hb, fun hb1 => hab (ha1.trans hb1.symm)⟩
    · exact ⟨a, ha, ha1⟩
  have hζ_pow : ζ ^ ℓ = 1 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne] at hζ_mem
    simpa [sub_eq_zero] using hζ_mem
  have hζ_ne0 : ζ ≠ 0 := fun h0 => one_ne_zero (by rw [← hζ_pow, h0, zero_pow hℓ.ne_zero])
  let ζu : (BF F)ˣ := Units.mk0 ζ hζ_ne0
  have hζu_pow : ζu ^ ℓ = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hζ_pow)
  have hζu_ord : orderOf ζu = ℓ := by
    rcases (Nat.dvd_prime hℓ).mp (orderOf_dvd_of_pow_eq_one hζu_pow) with h1 | hℓ'
    · exact (hζ_ne1 (congrArg Units.val (orderOf_eq_one_iff.mp h1))).elim
    · exact hℓ'
  have hζ_inj : ∀ {i j : ℕ}, i < ℓ → j < ℓ → ζ ^ i = ζ ^ j → i = j := fun {i j} hi hj heq => by
    have hmod := pow_inj_mod.mp (show ζu ^ i = ζu ^ j from
      Units.ext (by change ζ ^ i = ζ ^ j; exact heq))
    rw [hζu_ord] at hmod
    change i % ℓ = j % ℓ at hmod
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
  have himg_roots : (Finset.univ.image fun i : Fin ℓ => ζ ^ i.val) =
      (Polynomial.X ^ ℓ - 1 : Polynomial (BF F)).roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
      rw [← pow_mul, mul_comm i.val ℓ, pow_mul, hζ_pow, one_pow]
    · rw [Finset.card_image_of_injective _ (fun i j h => Fin.ext (hζ_inj i.isLt j.isLt h)),
        Finset.card_fin, hroots_card]
  have hroot_pow : ∀ z : BF F, z ^ ℓ = 1 → ∃ i : Fin ℓ, z = ζ ^ i.val := by
    intro z hz
    have hmem : z ∈ (Polynomial.X ^ ℓ - 1 : Polynomial (BF F)).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]; simp [hz]
    rw [← himg_roots, Finset.mem_image] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    exact ⟨i, hi.symm⟩
  -- Adjoin `ζ` to `F` to form the constant-field cyclotomic extension `L := F(ζ)`!
  let L : IntermediateField F (BF F) := IntermediateField.adjoin F ({ζ} : Set (BF F))
  have hζ_int : IsIntegral F ζ := ⟨Polynomial.X ^ ℓ - 1, by
    rw [← Polynomial.C_1]; exact Polynomial.monic_X_pow_sub_C 1 hℓ.ne_zero, by simp [hζ_pow]⟩
  have hL_fd : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hζ_int
  have hL_sep : Algebra.IsSeparable F L := by
    have hsep_F : (Polynomial.X ^ ℓ - 1 : Polynomial F).Separable := by
      rw [← Polynomial.C_1]
      exact Polynomial.separable_X_pow_sub_C 1 (by
        intro h0; exact hℓ_ne_zero (by rw [← map_natCast (algebraMap F (BF F)), h0, map_zero])) one_ne_zero
    have hsep_ζ : IsSeparable F ζ :=
      Polynomial.Separable.of_dvd hsep_F (minpoly.dvd F ζ (by simp [hζ_pow]))
    exact (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F (BF F)).mpr hsep_ζ
  have hL_norm : Normal F L := by
    rw [IntermediateField.normal_iff_forall_map_le]
    intro σ
    rw [IntermediateField.map_le_iff_le_comap, IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    change σ ζ ∈ L
    obtain ⟨i, hi⟩ := hroot_pow (σ ζ) (by rw [← map_pow, hζ_pow, map_one])
    rw [hi]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self F ζ) i.val
  have hL_gal : IsGalois F L := ⟨⟩
  -- Embed `L ≃ₐ[F] L` into `(ZMod ℓ)ˣ`!
  have hact_pow (g : L ≃ₐ[F] L) : ∃ a : (ZMod ℓ)ˣ, (g ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩ : BF F) = ζ ^ a.val.val := by
    have hpow : (g ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩ : BF F) ^ ℓ = 1 := by
      have h1 : g (⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩ ^ ℓ) = 1 := by
        have h2 : (⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩ : L) ^ ℓ = 1 := Subtype.ext hζ_pow
        rw [h2, map_one]
      rw [map_pow] at h1; exact congrArg Subtype.val h1
    have hne1 : (g ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩ : BF F) ≠ 1 := fun h1 =>
      hζ_ne1 (congrArg Subtype.val (g.injective (Subtype.ext h1 |>.trans (map_one g).symm)))
    obtain ⟨i, hi⟩ := hroot_pow _ hpow
    have hi_ne0 : i.val ≠ 0 := fun h0 => hne1 (by rw [hi, h0, pow_zero])
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have hi_zmod_ne : (i.val : ZMod ℓ) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff i.val ℓ).mp h0
      exact hi_ne0 (Nat.eq_zero_of_dvd_of_lt hdvd i.isLt)
    refine ⟨Units.mk0 (i.val : ZMod ℓ) hi_zmod_ne, ?_⟩
    rw [hi, Units.val_mk0, ZMod.val_natCast_of_lt i.isLt]
  choose cycFun hcycFun using hact_pow
  let cycHom : (L ≃ₐ[F] L) →* (ZMod ℓ)ˣ :=
    { toFun := cycFun
      map_one' := by
        have h1 := hcycFun 1
        simp only [AlgEquiv.one_apply] at h1
        have h2 : ζ ^ (1 : ℕ) = ζ ^ (cycFun 1).val.val := by simpa using h1
        have : NeZero ℓ := ⟨hℓ.ne_zero⟩
        have hval := hζ_inj hℓ.one_lt (ZMod.val_lt _) h2
        apply Units.ext
        rw [Units.val_one, ← ZMod.natCast_zmod_val (cycFun 1).val, ← hval, Nat.cast_one]
      map_mul' := fun g₁ g₂ => by
        have h1 : (g₁ (g₂ ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩) : BF F) =
            ζ ^ ((cycFun g₁).val.val * (cycFun g₂).val.val) := by
          have hg₂ : g₂ ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩ =
              ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩ ^ (cycFun g₂).val.val :=
            Subtype.ext (hcycFun g₂)
          rw [hg₂, map_pow]
          have hsub : ((g₁ ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩) ^ (cycFun g₂).val.val : L).val =
              ((g₁ ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩ : BF F)) ^ (cycFun g₂).val.val := rfl
          rw [hsub, hcycFun g₁, ← pow_mul]
        have h2 := hcycFun (g₁ * g₂)
        change (g₁ (g₂ ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩) : BF F) = _ at h2
        rw [h1] at h2
        have h3 : ζ ^ (((cycFun g₁).val.val * (cycFun g₂).val.val) % ℓ) = ζ ^ (cycFun (g₁ * g₂)).val.val := by
          have h3u : ζu ^ (((cycFun g₁).val.val * (cycFun g₂).val.val) % ℓ) = ζu ^ (cycFun (g₁ * g₂)).val.val := by
            have hmod : ((cycFun g₁).val.val * (cycFun g₂).val.val) % ℓ ≡
                (cycFun g₁).val.val * (cycFun g₂).val.val [MOD orderOf ζu] := by
              rw [hζu_ord]; exact Nat.mod_modEq _ _
            rw [pow_inj_mod.mpr hmod]
            exact Units.ext (by change ζ ^ _ = ζ ^ _; exact h2)
          have h3v := congrArg Units.val h3u
          simpa only [Units.val_pow_eq_pow_val, ζu, Units.val_mk0] using h3v
        have : NeZero ℓ := ⟨hℓ.ne_zero⟩
        have hval := hζ_inj (Nat.mod_lt _ hℓ.pos) (ZMod.val_lt _) h3
        apply Units.ext
        rw [Units.val_mul, ← ZMod.natCast_zmod_val (cycFun (g₁ * g₂)).val, ← hval,
          ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] }
  have hcyc_inj : Function.Injective cycHom := by
    intro g₁ g₂ heq
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    have hagree : (g₁ ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩ : BF F) =
        (g₂ ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩ : BF F) := by
      rw [hcycFun g₁, hcycFun g₂, show cycFun g₁ = cycFun g₂ from heq]
    have hmain : ∀ y : BF F, ∀ hy : y ∈ L, (g₁ ⟨y, hy⟩ : BF F) = (g₂ ⟨y, hy⟩ : BF F) := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem z hz =>
        have hze : z = ζ := Set.mem_singleton_iff.mp hz
        subst hze; exact hagree
      | algebraMap c =>
        change (g₁ (algebraMap F L c) : BF F) = (g₂ (algebraMap F L c) : BF F)
        rw [g₁.commutes, g₂.commutes]
      | add a b ha hb iha ihb =>
        change (g₁ (⟨a, ha⟩ + ⟨b, hb⟩) : BF F) = (g₂ (⟨a, ha⟩ + ⟨b, hb⟩) : BF F)
        rw [map_add, map_add]; exact congrArg₂ (· + ·) iha ihb
      | mul a b ha hb iha ihb =>
        change (g₁ (⟨a, ha⟩ * ⟨b, hb⟩) : BF F) = (g₂ (⟨a, ha⟩ * ⟨b, hb⟩) : BF F)
        rw [map_mul, map_mul]; exact congrArg₂ (· * ·) iha ihb
      | inv a ha iha =>
        change (g₁ (⟨a, ha⟩⁻¹) : BF F) = (g₂ (⟨a, ha⟩⁻¹) : BF F)
        rw [map_inv₀, map_inv₀]; exact congrArg Inv.inv iha
    exact hmain x.val x.property
  have hL_comm : ∀ a b : L ≃ₐ[F] L, a * b = b * a := fun a b =>
    hcyc_inj (by rw [map_mul, map_mul, mul_comm])
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hdeg_dvd : Nat.card (L ≃ₐ[F] L) ∣ ℓ - 1 := by
    have h1 : Nat.card (L ≃ₐ[F] L) = Nat.card cycHom.range :=
      Nat.card_congr (Equiv.ofBijective (fun g => ⟨cycHom g, g, rfl⟩)
        ⟨fun a b h => hcyc_inj (congrArg Subtype.val h), fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩)
    rw [h1]
    have h2 := Subgroup.card_subgroup_dvd_card cycHom.range
    rwa [Nat.card_eq_fintype_card (α := (ZMod ℓ)ˣ), ZMod.card_units_eq_totient, Nat.totient_prime hℓ] at h2
  have hcop_m : Nat.Coprime (Nat.card (L ≃ₐ[F] L)) ℓ := by
    have hcop_sub : Nat.Coprime (ℓ - 1) ℓ := by
      have : ℓ = (ℓ - 1) + 1 := (Nat.sub_add_cancel hℓ.pos).symm
      rw [this]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact hcop_sub.coprime_dvd_left hdeg_dvd
  -- `L / F` is unramified EVERYWHERE because `ζ` is a constant (`ζ^ℓ = 1` in `k_L`, coprime to `p`)!
  have hL_unram : ∀ v ∈ U, ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, s.val ∈ L.fixingSubgroup := by
    intro v _ s hs
    let V := W (placeEquiv hF v)
    have hζ_in_V : ζ ∈ V := by
      have hval : V.valuation ζ ^ ℓ = 1 := by rw [← map_pow, hζ_pow, map_one]
      have hle : V.valuation ζ ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact (one_lt_pow₀ hgt hℓ.ne_zero).ne' hval
      exact (V.valuation_le_one_iff ζ).mp hle
    have hs_ζ_lt : V.valuation (s.val ζ - ζ) < 1 := by
      have hres : IsLocalRing.residue V ⟨s.val ζ, (s • (⟨ζ, hζ_in_V⟩ : V)).property⟩ =
          IsLocalRing.residue V ⟨ζ, hζ_in_V⟩ := by
        have hker : MulSemiringAction.toRingAut (V.decompositionSubgroup F) (IsLocalRing.ResidueField V) s = 1 := hs
        exact congrArg (fun f => f (IsLocalRing.residue V ⟨ζ, hζ_in_V⟩)) hker
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff] at hres
      exact hres
    have hs_ζ_eq : s.val ζ = ζ := by
      have hval_diff : ∀ j : ℕ, 0 < j → j < ℓ → V.valuation (ζ ^ j - 1) = 1 := by
        intro j hj_pos hj_lt
        have hprod_eq : (∏ k ∈ Finset.Ico 1 ℓ, (1 - ζ ^ k)) = (ℓ : BF F) := by
          have hpoly : (∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (ζ ^ i.val))) = (Polynomial.X ^ ℓ - 1 : Polynomial (BF F)) := by
            have hdvd : (∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (ζ ^ i.val))) ∣ (Polynomial.X ^ ℓ - 1 : Polynomial (BF F)) := by
              apply Finset.prod_dvd_of_coprime
              · intro i _ j _ hij
                exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h =>
                  hij (Fin.ext (hζ_inj i.isLt j.isLt h))))
              · intro i _
                rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
                simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
                rw [← pow_mul, mul_comm i.val ℓ, pow_mul, hζ_pow, one_pow]
            obtain ⟨qP, hqP⟩ := hdvd
            have hX_mon : (Polynomial.X ^ ℓ - 1 : Polynomial (BF F)).Monic := by
              rw [← Polynomial.C_1]; exact Polynomial.monic_X_pow_sub_C 1 hℓ.ne_zero
            have hprod_mon : (∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (ζ ^ i.val))).Monic :=
              Polynomial.monic_prod_of_monic Finset.univ
                (fun i : Fin ℓ => Polynomial.X - Polynomial.C (ζ ^ i.val))
                (fun i _ => Polynomial.monic_X_sub_C _)
            have hqP_mon : qP.Monic := hprod_mon.of_mul_monic_left (hqP ▸ hX_mon)
            have hdeg : qP.natDegree = 0 := by
              have hd := congrArg Polynomial.natDegree hqP
              rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C,
                Polynomial.natDegree_mul hprod_mon.ne_zero hqP_mon.ne_zero,
                Polynomial.natDegree_prod_of_monic Finset.univ
                  (fun i : Fin ℓ => Polynomial.X - Polynomial.C (ζ ^ i.val))
                  (fun i _ => Polynomial.monic_X_sub_C _)] at hd
              simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul, mul_one] at hd; omega
            rw [hqP, Polynomial.eq_one_of_monic_natDegree_zero hqP_mon hdeg, mul_one]
          have hderiv := congrArg (fun P : Polynomial (BF F) => Polynomial.eval 1 (Polynomial.derivative P)) hpoly
          rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one] at hderiv
          have hderiv_prod : ∀ s : Finset (Fin ℓ),
              Polynomial.eval 1 (Polynomial.derivative (∏ i ∈ s, (Polynomial.X - Polynomial.C (ζ ^ i.val)))) =
                ∑ i ∈ s, ∏ j ∈ s.erase i, (1 - ζ ^ j.val) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.eval_add,
                Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.derivative_sub,
                Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, Polynomial.eval_one,
                one_mul, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
                ih, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
              congr 1
              · refine Finset.prod_congr rfl fun j _ => by simp
              · refine Finset.sum_congr rfl fun i hi => ?_
                have hne_ia : a ≠ i := fun h => ha (h ▸ hi)
                rw [Finset.erase_insert_of_ne hne_ia, Finset.prod_insert (by simp [ha])]
          rw [hderiv_prod Finset.univ, Finset.sum_eq_single ⟨0, hℓ.pos⟩] at hderiv
          · rw [← hderiv]
            refine Finset.prod_bij (fun k hk => ⟨k, (Finset.mem_Ico.mp hk).2⟩) ?_ ?_ ?_ ?_
            · intro k hk
              have h1 := (Finset.mem_Ico.mp hk).1
              simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              intro heq
              have hval := congrArg Fin.val heq
              dsimp at hval; omega
            · intro k₁ _ k₂ _ h; exact congrArg Fin.val h
            · intro i hi
              refine ⟨i.val, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)), i.isLt⟩, rfl⟩
            · intro _ _; rfl
          · intro i _ hi0
            have h0_in : (⟨0, hℓ.pos⟩ : Fin ℓ) ∈ Finset.univ.erase i :=
              Finset.mem_erase.mpr ⟨Ne.symm hi0, Finset.mem_univ _⟩
            exact Finset.prod_eq_zero h0_in (by simp)
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        have hval_ℓ : V.valuation (ℓ : BF F) = 1 := by
          have hℓ_in_V : (ℓ : BF F) ∈ V := natCast_mem V ℓ
          have hℓ_inv : ((ℓ : BF F))⁻¹ ∈ V := by
            have : NeZero p := ⟨hp.out.ne_zero⟩
            have hne_z : (ℓ : ZMod p) ≠ 0 := by
              intro h0
              have hdvd := (ZMod.natCast_eq_zero_iff ℓ p).mp h0
              rcases (Nat.dvd_prime hℓ).mp hdvd with h1 | heq
              · exact hp.out.ne_one h1
              · exact hne heq
            let inv_n : ℕ := ((ℓ : ZMod p)⁻¹).val
            have heq_inv : ((ℓ : BF F))⁻¹ = (inv_n : BF F) := by
              apply inv_eq_of_mul_eq_one_right
              rw [← Nat.cast_mul]
              have hmod : (ℓ * inv_n : ZMod p) = 1 := by
                change (ℓ : ZMod p) * ((ℓ : ZMod p)⁻¹).val = 1
                rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hne_z]
              have hcast := congrArg (ZMod.castHom (dvd_refl p) (BF F)) hmod
              simpa using hcast
            rw [heq_inv]; exact natCast_mem V inv_n
          exact le_antisymm ((V.valuation_le_one_iff _).mpr hℓ_in_V)
            (by have h := (V.valuation_le_one_iff _).mpr hℓ_inv
                rw [map_inv₀] at h
                exact (inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hℓ_ne_zero))).mp h)
        have hle_all : ∀ k ∈ Finset.Ico 1 ℓ, V.valuation (1 - ζ ^ k) ≤ 1 := fun k _ =>
          (V.valuation_le_one_iff _).mpr (sub_mem V.one_mem (pow_mem hζ_in_V k))
        have hj_in : j ∈ Finset.Ico 1 ℓ := Finset.mem_Ico.mpr ⟨hj_pos, hj_lt⟩
        have hprod_val : ∏ k ∈ Finset.Ico 1 ℓ, V.valuation (1 - ζ ^ k) = 1 := by
          rw [← map_prod, hprod_eq, hval_ℓ]
        have hsplit : V.valuation (1 - ζ ^ j) * ∏ k ∈ (Finset.Ico 1 ℓ).erase j, V.valuation (1 - ζ ^ k) = 1 := by
          rw [Finset.mul_prod_erase (Finset.Ico 1 ℓ) (fun k => V.valuation (1 - ζ ^ k)) hj_in, hprod_val]
        have hrest_le : ∏ k ∈ (Finset.Ico 1 ℓ).erase j, V.valuation (1 - ζ ^ k) ≤ 1 :=
          Finset.prod_le_one fun k hk => hle_all k (Finset.mem_of_mem_erase hk)
        have hj_eq1 : V.valuation (1 - ζ ^ j) = 1 := by
          apply le_antisymm (hle_all j hj_in)
          by_contra hlt; push Not at hlt
          have hmul_lt := (mul_le_of_le_one_right zero_le hrest_le).trans_lt hlt
          exact hmul_lt.ne hsplit
        rw [← Valuation.map_neg, neg_sub]; exact hj_eq1
      let a := (cycFun (s.val.restrictNormal L)).val.val
      have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 => by
        have : (cycFun (s.val.restrictNormal L)).val = 0 := by
          rw [← ZMod.natCast_zmod_val (cycFun (s.val.restrictNormal L)).val]; simp [a, h0]
        exact (cycFun (s.val.restrictNormal L)).ne_zero this
      have ha_lt : a < ℓ := ZMod.val_lt _
      have hsζ_pow : s.val ζ = ζ ^ a := by
        have h1 := hcycFun (s.val.restrictNormal L)
        simpa [AlgEquiv.restrictNormal_apply] using h1
      by_cases ha1 : a = 1
      · rw [hsζ_pow, ha1, pow_one]
      · exfalso
        have hdiff : s.val ζ - ζ = ζ * (ζ ^ (a - 1) - 1) := by
          rw [hsζ_pow, mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel ha_pos]
        rw [hdiff, map_mul] at hs_ζ_lt
        have hval_ζ : V.valuation ζ = 1 := by
          have h1 : V.valuation ζ ^ ℓ = 1 := by rw [← map_pow, hζ_pow, map_one]
          have hle : V.valuation ζ ≤ 1 := (V.valuation_le_one_iff ζ).mpr hζ_in_V
          by_contra hne1
          exact (pow_lt_one₀ zero_le (lt_of_le_of_ne hle hne1) hℓ.ne_zero).ne h1
        rw [hval_ζ, one_mul, hval_diff (a - 1) (by omega) (by omega)] at hs_ζ_lt
        exact lt_irrefl 1 hs_ζ_lt
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem z hz => rw [Set.mem_singleton_iff.mp hz]; exact hs_ζ_eq
    | algebraMap c => exact s.val.commutes c
    | add a b _ _ iha ihb => rw [map_add, iha, ihb]
    | mul a b _ _ iha ihb => rw [map_mul, iha, ihb]
    | inv a _ iha => rw [map_inv₀, iha]
  obtain ⟨k_L, _, _, _, hL_gff, _, _, _⟩ := mk_global_function_field p F L
  have hL_roots : ℓ ∣ Nat.card k_Lˣ := by
    have hζ_alg : IsAlgebraic k_L (⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩ : L) :=
      ⟨Polynomial.X ^ ℓ - 1, by rw [← Polynomial.C_1]; exact Polynomial.X_pow_sub_C_ne_zero hℓ.pos (1 : k_L), by
        simp [Polynomial.aeval_def, Subtype.ext_iff, hζ_pow]⟩
    obtain ⟨c, hc⟩ := hL_gff.2.2.2 _ hζ_alg
    have hc_pow : c ^ ℓ = 1 := (algebraMap k_L L).injective (by
      rw [map_pow, map_one, hc]; exact Subtype.ext hζ_pow)
    have hc_ne1 : c ≠ 1 := fun h1 => hζ_ne1 (by
      have := congrArg Subtype.val hc; rw [h1, map_one] at this; exact this.symm)
    have hc_ne0 : c ≠ 0 := fun h0 => one_ne_zero (by rw [← hc_pow, h0, zero_pow hℓ.ne_zero])
    let cu : k_Lˣ := Units.mk0 c hc_ne0
    have hord_cu : orderOf cu = ℓ := by
      have hdvd : orderOf cu ∣ ℓ := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [cu] using hc_pow))
      rcases (Nat.dvd_prime hℓ).mp hdvd with h1 | hℓ'
      · exact (hc_ne1 (congrArg Units.val (orderOf_eq_one_iff.mp h1))).elim
      · exact hℓ'
    have : Finite k_L := hL_gff.1
    rw [← hord_cu]
    exact orderOf_dvd_natCard cu
  exact gl1_existence_prime_ne_char_aux p l ℓ hp_ne_l hℓ hne ι (Nat.card (L ≃ₐ[F] L)) Nat.card_pos hcop_m
    hF W hW U hUc L hL_comm rfl hL_unram hL_gff hL_roots χ hχ_lc hχ_prin hχ_unram hχ_pow

set_option maxHeartbeats 1200000 in
/-- Uniform prime-power GL1 existence theorem for ANY prime `q` (both `q ≠ p` and `q = p`)
and ANY exponent `q ^ a`. -/
theorem gl1_existence_prime_pow
    (p l q : ℕ) [hp : Fact p.Prime] [hl : Fact l.Prime] (hp_ne_l : p ≠ l) (hq : Nat.Prime q)
    {k_alg : Type} [NormedField k_alg] [NormedAlgebra (Padic l) k_alg]
    [Algebra.IsAlgebraic (Padic l) k_alg] [IsAlgClosed k_alg] (ι : k_alg ≃+* ℂ) :
    ∀ (a : ℕ)
      {F k_F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
      [Field k_F] [Algebra k_F F] [Algebra (RatFunc k_F) F]
      (hF : IsGlobalFunctionField k_F F)
      (W : PlaceF F → ValuationSubring (BF F))
      (_hW : ∀ v, (W v).comap (algebraMap F (BF F)) = v.val)
      (U : Set (GlobalFunctionFieldPlace k_F F)) (_hUc : Uᶜ.Finite)
      (χ : (FunctionFieldAdeleRing k_F F)ˣ →* ℂˣ),
      IsLocallyConstant χ →
      (∀ x : Fˣ, χ (diagonalUnitsEmbedding hF x) = 1) →
      (∀ v ∈ U, ∀ u ∈ localUnits v, χ (ideleSingle k_F F v u) = 1) →
      (∀ x : (FunctionFieldAdeleRing k_F F)ˣ, χ x ^ (q ^ a) = 1) →
      ∃ (M : IntermediateField F (BF F)) (_ : FiniteDimensional F M) (_ : IsGalois F M)
        (η : (BF F ≃ₐ[F] BF F) →* k_algˣ),
        (∀ g, g ∈ M.fixingSubgroup → η g = 1) ∧
        (∀ v ∈ U, ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, η s.val = 1) ∧
        (∀ v ∈ U, ∀ γ : (W (placeEquiv hF v)).decompositionSubgroup F,
          (∀ x : W (placeEquiv hF v), (W (placeEquiv hF v)).valuation
            ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1) →
          χ (ideleSingle k_F F v (uniformizerAt hF v)) = Units.map ι.toMonoidHom (η γ.val)) := by
  have hprime_base : ∀ {F k_F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
      [Field k_F] [Algebra k_F F] [Algebra (RatFunc k_F) F]
      (hF : IsGlobalFunctionField k_F F)
      (W : PlaceF F → ValuationSubring (BF F))
      (_hW : ∀ v, (W v).comap (algebraMap F (BF F)) = v.val)
      (U : Set (GlobalFunctionFieldPlace k_F F)) (_hUc : Uᶜ.Finite)
      (χ : (FunctionFieldAdeleRing k_F F)ˣ →* ℂˣ),
      IsLocallyConstant χ →
      (∀ x : Fˣ, χ (diagonalUnitsEmbedding hF x) = 1) →
      (∀ v ∈ U, ∀ u ∈ localUnits v, χ (ideleSingle k_F F v u) = 1) →
      (∀ x : (FunctionFieldAdeleRing k_F F)ˣ, χ x ^ q = 1) →
      ∃ (M : IntermediateField F (BF F)) (_ : FiniteDimensional F M) (_ : IsGalois F M)
        (η : (BF F ≃ₐ[F] BF F) →* k_algˣ),
        (∀ g, g ∈ M.fixingSubgroup → η g = 1) ∧
        (∀ v ∈ U, ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, η s.val = 1) ∧
        (∀ v ∈ U, ∀ γ : (W (placeEquiv hF v)).decompositionSubgroup F,
          (∀ x : W (placeEquiv hF v), (W (placeEquiv hF v)).valuation
            ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1) →
          χ (ideleSingle k_F F v (uniformizerAt hF v)) = Units.map ι.toMonoidHom (η γ.val)) := by
    intro F k_F _ _ _ _ _ _ hF W hW U hUc χ hχ_lc hχ_prin hχ_unram hχ_q
    by_cases hpq : p = q
    · subst hpq
      obtain ⟨M, hM_fd, hM_gal, η, hη_fac, _, hη_unram, hη_frob⟩ :=
        gl1_existence_char_p p l hp_ne_l F k_alg ι hF W hW U hUc χ hχ_lc hχ_prin hχ_unram hχ_q
      exact ⟨M, hM_fd, hM_gal, η, hη_fac, hη_unram, hη_frob⟩
    · exact gl1_existence_prime_ne_char p l q hp_ne_l hq hpq ι hF W hW U hUc χ hχ_lc hχ_prin hχ_unram hχ_q
  intro a
  induction a with
  | zero =>
    intro F k_F _ _ _ _ _ _ hF W _ U _ χ _ _ _ hχ1
    refine ⟨⊥, inferInstance, inferInstance, 1, fun _ _ => rfl, fun _ _ _ _ => rfl, fun v _ _ _ => ?_⟩
    simpa using hχ1 (ideleSingle k_F F v (uniformizerAt hF v))
  | succ a ih =>
    intro F k_F _ _ _ _ _ _ hF W hW U hUc χ hχ_lc hχ_prin hχ_unram hχ_pow
    have : CharP F p :=
      CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
    let ψ : (FunctionFieldAdeleRing k_F F)ˣ →* ℂˣ :=
      { toFun := fun x => χ x ^ (q ^ a)
        map_one' := by simp
        map_mul' := fun x y => by rw [map_mul, mul_pow] }
    have hψ_lc : IsLocallyConstant ψ := hχ_lc.comp (fun z : ℂˣ => z ^ (q ^ a))
    have hψ_prin (x : Fˣ) : ψ (diagonalUnitsEmbedding hF x) = 1 := by
      change χ (diagonalUnitsEmbedding hF x) ^ (q ^ a) = 1; rw [hχ_prin x, one_pow]
    have hψ_unram (v : GlobalFunctionFieldPlace k_F F) (hv : v ∈ U) (u : v.localFieldˣ) (hu : u ∈ localUnits v) :
        ψ (ideleSingle k_F F v u) = 1 := by
      change χ (ideleSingle k_F F v u) ^ (q ^ a) = 1; rw [hχ_unram v hv u hu, one_pow]
    have hψ_q (x : (FunctionFieldAdeleRing k_F F)ˣ) : ψ x ^ q = 1 := by
      change (χ x ^ (q ^ a)) ^ q = 1; rw [← pow_mul, ← pow_succ]; exact hχ_pow x
    obtain ⟨M_ψ, hMψ_fd, hMψ_gal, η_ψ, hηψ_fac, hηψ_unram, hηψ_frob⟩ :=
      hprime_base hF W hW U hUc ψ hψ_lc hψ_prin hψ_unram hψ_q
    -- Case split on whether `η_ψ` is trivial!
    by_cases htriv : ∀ g : BF F ≃ₐ[F] BF F, η_ψ g = 1
    · -- Then `χ ^ (q ^ a) = ψ = 1` everywhere! Apply IH directly!
      have hχ_a : ∀ x : (FunctionFieldAdeleRing k_F F)ˣ, χ x ^ (q ^ a) = 1 := by
        apply idele_char_eq_one_of_cofinite_vanish (χ := ψ) hF hUc hψ_lc hψ_prin
        intro v hv u
        let k := ordAt hF v u
        let u0 : v.localFieldˣ := u * ((uniformizerAt hF v) ^ k)⁻¹
        have hu0 : u0 ∈ localUnits v := by
          rw [← ordAt_eq_zero_iff hF v, ordAt_mul, ordAt_inv_eq hF v, ordAt_zpow, ordAt_uniformizerAt, mul_one, add_neg_cancel]
        have hsplit : u = (uniformizerAt hF v) ^ k * u0 := by simp [u0]
        rw [hsplit, map_mul, map_zpow, map_mul, map_zpow, hψ_unram v hv u0 hu0, mul_one]
        have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
        obtain ⟨_, _, _, _, hlift, _⟩ := hcheb.1 (placeEquiv hF v)
        obtain ⟨s, hs_stab, hs_frob⟩ := hlift (W (placeEquiv hF v)) (hW _)
        have hs_dec : s ∈ (W (placeEquiv hF v)).decompositionSubgroup F :=
          TorD.preservesVal fun x hx => (hs_stab x).mpr hx
        have hs_frob' : ∀ x : W (placeEquiv hF v), (W (placeEquiv hF v)).valuation
            ((⟨s, hs_dec⟩⁻¹ : (W (placeEquiv hF v)).decompositionSubgroup F).val x.val -
              x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1 := by
          intro x
          have h1 := hs_frob (s.symm x.val) (by
            have h2 := hs_stab (s.symm x.val); rw [AlgEquiv.apply_symm_apply] at h2; exact h2.mp x.property)
          rw [AlgEquiv.apply_symm_apply] at h1
          change (W (placeEquiv hF v)).valuation (s.symm x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1
          rw [← Valuation.map_neg, neg_sub]; exact h1
        rw [hηψ_frob v hv ⟨s, hs_dec⟩ hs_frob', htriv s, map_one, one_zpow]
      exact ih hF W hW U hUc χ hχ_lc hχ_prin hχ_unram hχ_a
    · -- `η_ψ` is nontrivial of exponent `q`! Build degree-`q` cyclic extension `E / F`!
      push Not at htriv
      obtain ⟨g₀, hg₀_ne⟩ := htriv
      have hηψ_pow_q : ∀ g : BF F ≃ₐ[F] BF F, η_ψ g ^ q = 1 := by
        let η_pow : (BF F ≃ₐ[F] BF F) →* k_algˣ :=
          { toFun := fun g => η_ψ g ^ q
            map_one' := by simp
            map_mul' := fun a b => by rw [map_mul, mul_pow] }
        apply galois_char_eq_one_of_frob_one p F k_alg M_ψ W hW (placeEquiv hF '' U)
          (by
            have hsub : (placeEquiv hF '' U)ᶜ ⊆ placeEquiv hF '' Uᶜ := fun pv hpv =>
              ⟨(placeEquiv hF).symm pv, fun hu => hpv ⟨_, hu, (placeEquiv hF).apply_symm_apply pv⟩,
                (placeEquiv hF).apply_symm_apply pv⟩
            exact (hUc.image _).subset hsub)
          η_pow (fun g hg => by change η_ψ g ^ q = 1; rw [hηψ_fac g hg, one_pow])
        intro pv hpv γ hγ
        obtain ⟨v, hvU, rfl⟩ := hpv
        apply Units.ext; apply ι.injective
        change ι ((η_ψ γ.val ^ q).val) = ι (1 : k_algˣ).val
        have h1 := congrArg (fun u : ℂˣ => (u ^ q).val) (hηψ_frob v hvU γ hγ)
        rw [hψ_q] at h1
        simpa [Units.val_pow_eq_pow_val] using h1.symm
      let resM : (BF F ≃ₐ[F] BF F) →* (M_ψ ≃ₐ[F] M_ψ) := AlgEquiv.restrictNormalHom M_ψ
      have hresM_surj : Function.Surjective resM := AlgEquiv.restrictNormalHom_surjective (BF F)
      let H_M : Subgroup (M_ψ ≃ₐ[F] M_ψ) := η_ψ.ker.map resM
      have hHM_norm : H_M.Normal := Subgroup.Normal.map (inferInstance : η_ψ.ker.Normal) resM hresM_surj
      have hHM_mem (g : BF F ≃ₐ[F] BF F) : resM g ∈ H_M ↔ η_ψ g = 1 := by
        constructor
        · rintro ⟨g', hg', heq⟩
          have hdiff : g'⁻¹ * g ∈ M_ψ.fixingSubgroup := by
            rw [← M_ψ.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv]
            change (resM g')⁻¹ * resM g = 1; rw [heq, inv_mul_cancel]
          have h1 := hηψ_fac _ hdiff
          rw [map_mul, map_inv, show η_ψ g' = 1 from hg', inv_one, one_mul] at h1
          exact h1
        · intro h1; exact ⟨g, h1, rfl⟩
      let E : IntermediateField F (BF F) := (IntermediateField.fixedField H_M).map M_ψ.val
      let eE_fix : IntermediateField.fixedField H_M ≃ₐ[F] E := (IntermediateField.fixedField H_M).equivMap M_ψ.val
      have hE_fd : FiniteDimensional F E := Module.Finite.equiv eE_fix.toLinearEquiv
      have hE_gal : IsGalois F E := by
        have : IsGalois F (IntermediateField.fixedField H_M) := IsGalois.of_fixedField_normal_subgroup H_M
        exact IsGalois.of_algEquiv eE_fix
      have hE_fix_iff (g : BF F ≃ₐ[F] BF F) : g ∈ E.fixingSubgroup ↔ η_ψ g = 1 := by
        rw [← hHM_mem g, IntermediateField.mem_fixingSubgroup_iff]
        constructor
        · intro hfix
          have h1 : resM g ∈ (IntermediateField.fixedField H_M).fixingSubgroup := by
            rw [IntermediateField.mem_fixingSubgroup_iff]
            intro x hx
            have hxE : x.val ∈ E := (eE_fix ⟨x, hx⟩).property
            have h2 := hfix x.val hxE
            exact Subtype.ext ((AlgEquiv.restrictNormal_apply M_ψ g x).trans h2)
          rwa [IntermediateField.fixingSubgroup_fixedField H_M] at h1
        · intro hmem y hy
          let y' := eE_fix.symm ⟨y, hy⟩
          have hy_eq : y'.val.val = y := congrArg Subtype.val (eE_fix.apply_symm_apply ⟨y, hy⟩)
          have h1 := y'.property ⟨resM g, hmem⟩
          rw [← hy_eq]
          exact (AlgEquiv.restrictNormal_apply M_ψ g y'.val).symm.trans (congrArg Subtype.val h1)
      have hE_deg : Nat.card (E ≃ₐ[F] E) = q := by
        have hcard_rng : Nat.card η_ψ.range = q := by
          have hfin_rng : Finite η_ψ.range := by
            have hsurj : Function.Surjective (fun x : M_ψ ≃ₐ[F] M_ψ =>
                (⟨η_ψ (hresM_surj x).choose, ⟨_, rfl⟩⟩ : η_ψ.range)) := by
              rintro ⟨_, g, rfl⟩
              refine ⟨resM g, Subtype.ext ?_⟩
              have hdiff : (hresM_surj (resM g)).choose⁻¹ * g ∈ M_ψ.fixingSubgroup := by
                rw [← M_ψ.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv]
                change (resM (hresM_surj (resM g)).choose)⁻¹ * resM g = 1
                rw [(hresM_surj (resM g)).choose_spec, inv_mul_cancel]
              have h1 := hηψ_fac _ hdiff
              rw [map_mul, map_inv, inv_mul_eq_one] at h1; exact h1
            exact Finite.of_surjective _ hsurj
          have : IsCyclic η_ψ.range := isCyclic_of_finite_subgroup_units η_ψ.range
          obtain ⟨u, hu_gen⟩ := IsCyclic.exists_generator (α := η_ψ.range)
          have hord_u : orderOf u = Nat.card η_ψ.range := orderOf_eq_card_of_forall_mem_zpowers hu_gen
          have hu_pow : u ^ q = 1 := by
            obtain ⟨g, hg⟩ := u.property
            exact Subtype.ext (by change u.val ^ q = 1; rw [← hg]; exact hηψ_pow_q g)
          have hdvd : Nat.card η_ψ.range ∣ q := hord_u ▸ orderOf_dvd_of_pow_eq_one hu_pow
          rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq'
          · exfalso
            obtain ⟨a, ha⟩ := Nat.card_eq_one_iff_exists.mp h1
            exact hg₀_ne (congrArg Subtype.val ((ha ⟨η_ψ g₀, g₀, rfl⟩).trans (ha 1).symm))
          · exact hq'
        let resE : (BF F ≃ₐ[F] BF F) →* (E ≃ₐ[F] E) := AlgEquiv.restrictNormalHom E
        have hresE_surj : Function.Surjective resE := AlgEquiv.restrictNormalHom_surjective (BF F)
        let φE : (E ≃ₐ[F] E) → η_ψ.range := fun γ => ⟨η_ψ (hresE_surj γ).choose, _, rfl⟩
        have hφE_bij : Function.Bijective φE := by
          constructor
          · intro γ₁ γ₂ heq
            have h1 : η_ψ ((hresE_surj γ₁).choose⁻¹ * (hresE_surj γ₂).choose) = 1 := by
              rw [map_mul, map_inv, inv_mul_eq_one]; exact congrArg Subtype.val heq
            have hfix := (hE_fix_iff _).mpr h1
            rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv] at hfix
            change (resE (hresE_surj γ₁).choose)⁻¹ * resE (hresE_surj γ₂).choose = 1 at hfix
            rw [(hresE_surj γ₁).choose_spec, (hresE_surj γ₂).choose_spec, inv_mul_eq_one] at hfix
            exact hfix
          · rintro ⟨_, g, rfl⟩
            refine ⟨resE g, Subtype.ext ?_⟩
            have hdiff : (hresE_surj (resE g)).choose⁻¹ * g ∈ E.fixingSubgroup := by
              rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv]
              change (resE (hresE_surj (resE g)).choose)⁻¹ * resE g = 1
              rw [(hresE_surj (resE g)).choose_spec, inv_mul_cancel]
            have h1 := (hE_fix_iff _).mp hdiff
            rw [map_mul, map_inv, inv_mul_eq_one] at h1; exact h1
        rw [Nat.card_congr (Equiv.ofBijective φE hφE_bij), hcard_rng]
      have hE_unram : ∀ v ∈ U, ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, s.val ∈ E.fixingSubgroup :=
        fun v hv s hs => (hE_fix_iff s.val).mpr (hηψ_unram v hv s hs)
      obtain ⟨k_E, _, _, _, hE_gff, _, _, _⟩ := mk_global_function_field p F E
      obtain ⟨W_E, hWE, hWE_compat⟩ := buildProlongation hF E hE_gff W hW
      obtain ⟨Nm, hNm_cont, hNm_glob, hNm_unit, hNm_unif, _⟩ :=
        prime_galois_ideleNorm p q hq hF E hE_deg hE_gff W hW
      let U_E : Set (GlobalFunctionFieldPlace k_E E) :=
        {w | ∃ v ∈ U, w.valSubring.comap (algebraMap F E) = v.valSubring}
      have hUE_cofin : U_Eᶜ.Finite := by
        have hsub : U_Eᶜ ⊆ ⋃ v ∈ Uᶜ, Set.range (placeAbove hE_gff (placeEquiv hF v) (W (placeEquiv hF v)) (hW _)) := by
          intro w hw
          let v := placeBelow hF hE_gff w
          have hv_not : v ∈ Uᶜ := fun hvU => hw ⟨v, hvU, rfl⟩
          obtain ⟨γ, hγ⟩ := galois_place_transitive hE_gff (placeEquiv hF v) (W (placeEquiv hF v)) (hW _) w rfl
          exact Set.mem_biUnion hv_not ⟨γ, hγ.symm⟩
        exact (hUc.biUnion fun v _ => Set.finite_range _).subset hsub
      have hχE_pow : ∀ x : (FunctionFieldAdeleRing k_E E)ˣ, (χ.comp Nm) x ^ (q ^ a) = 1 :=
        reciprocityChar_comp_norm_eq_one p q hq ι hF E hE_deg hE_gff W hW U hUc hE_unram η_ψ
          (fun g hg => (hE_fix_iff g).mp hg) ψ hψ_lc hψ_prin hψ_unram hηψ_frob
          Nm hNm_cont hNm_glob hNm_unit hNm_unif
      let algE : Algebra (RatFunc (ZMod p)) E :=
        ((algebraMap F E).comp (algebraMap (RatFunc (ZMod p)) F)).toAlgebra
      have hffE : @FunctionField (ZMod p) E _ _ algE :=
        functionField_of_finiteDimensional p E
      obtain ⟨M_E, hME_fd, hME_gal, η_E, hηE_fac, hηE_unram, hηE_frob⟩ :=
        @ih E k_E _ algE hffE _ _ _ hE_gff W_E hWE U_E hUE_cofin (χ.comp Nm) (hχ_lc.comp_continuous hNm_cont)
          (fun z => by
            obtain ⟨hz, hEq⟩ := hNm_glob z
            change χ (Nm (diagonalUnitsEmbedding hE_gff z)) = 1
            rw [hEq, hχ_prin])
          (fun w hw u hu => by
            obtain ⟨v, hvU, hwv⟩ := hw
            obtain ⟨u', hu', hEq⟩ := hNm_unit v w hwv u hu
            change χ (Nm (ideleSingle k_E E w u)) = 1
            rw [hEq, hχ_unram v hvU u' hu'])
          hχE_pow
      obtain ⟨M₁, hM₁_fd, hM₁_gal, η₁, hη₁_fac, hη₁_ext, hη₁_unram_aux⟩ :=
        descend_galois_char_prime_galois p q hq ι hF E hE_deg hE_gff W hW U hUc χ hχ_unram Nm hNm_unif
          U_E hUE_cofin (fun w hw => by rcases hw with ⟨v, hvU, hwv⟩; exact ⟨v, hvU, hwv, hE_unram v hvU⟩)
          W_E hWE hWE_compat M_E η_E hηE_fac hηE_unram hηE_frob
      have hη₁_unram : ∀ v ∈ U, ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, η₁ s.val = 1 := by
        intro v hvU s hs
        let w₀ := placeAbove hE_gff (placeEquiv hF v) (W (placeEquiv hF v)) (hW _) 1
        have hw₀_comap : w₀.valSubring.comap (algebraMap F E) = v.valSubring :=
          placeAbove_comap hE_gff (placeEquiv hF v) (W (placeEquiv hF v)) (hW _) 1
        exact hη₁_unram_aux v hvU w₀ ⟨v, hvU, hw₀_comap⟩ hw₀_comap s hs (hE_unram v hvU s hs)
      obtain ⟨χ₁, hχ₁_lc, hχ₁_prin, hχ₁_unram, hχ₁_frob⟩ :=
        reciprocityChar_of_finite_galois p l hp_ne_l F k_alg ι hF M₁ W hW U hUc η₁ hη₁_fac hη₁_unram
      let δ : (FunctionFieldAdeleRing k_F F)ˣ →* ℂˣ :=
        { toFun := fun x => χ x * (χ₁ x)⁻¹
          map_one' := by simp
          map_mul' := fun x y => by simp only [map_mul, mul_inv]; ac_rfl }
      have hδ_lc : IsLocallyConstant δ := hχ_lc.mul hχ₁_lc.inv
      have hδ_prin (x : Fˣ) : δ (diagonalUnitsEmbedding hF x) = 1 := by
        change χ (diagonalUnitsEmbedding hF x) * (χ₁ (diagonalUnitsEmbedding hF x))⁻¹ = 1
        rw [hχ_prin, hχ₁_prin, inv_one, mul_one]
      have hδ_unram (v : GlobalFunctionFieldPlace k_F F) (hv : v ∈ U) (u : v.localFieldˣ) (hu : u ∈ localUnits v) :
          δ (ideleSingle k_F F v u) = 1 := by
        change χ (ideleSingle k_F F v u) * (χ₁ (ideleSingle k_F F v u))⁻¹ = 1
        rw [hχ_unram v hv u hu, hχ₁_unram v hv u hu, inv_one, mul_one]
      have hδ_q : ∀ x : (FunctionFieldAdeleRing k_F F)ˣ, δ x ^ q = 1 := by
        let δ_q : (FunctionFieldAdeleRing k_F F)ˣ →* ℂˣ :=
          { toFun := fun x => δ x ^ q
            map_one' := by simp
            map_mul' := fun x y => by rw [map_mul, mul_pow] }
        apply idele_char_eq_one_of_cofinite_vanish (χ := δ_q) hF hUc (hδ_lc.comp (fun z => z ^ q))
          (fun x => by change δ _ ^ q = 1; rw [hδ_prin, one_pow])
        intro v hvU u
        let k := ordAt hF v u
        let u0 : v.localFieldˣ := u * ((uniformizerAt hF v) ^ k)⁻¹
        have hu0 : u0 ∈ localUnits v := by
          rw [← ordAt_eq_zero_iff hF v, ordAt_mul, ordAt_inv_eq hF v, ordAt_zpow, ordAt_uniformizerAt, mul_one, add_neg_cancel]
        have hsplit : u = (uniformizerAt hF v) ^ k * u0 := by simp [u0]
        change δ (ideleSingle k_F F v u) ^ q = 1
        rw [hsplit, map_mul, map_zpow, map_mul, map_zpow, hδ_unram v hvU u0 hu0, mul_one,
          ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
        suffices h1 : δ (ideleSingle k_F F v (uniformizerAt hF v)) ^ q = 1 by rw [h1, one_zpow]
        have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
        obtain ⟨_, _, _, _, hlift, _⟩ := hcheb.1 (placeEquiv hF v)
        obtain ⟨s, hs_stab, hs_frob⟩ := hlift (W (placeEquiv hF v)) (hW _)
        have hs_dec : s ∈ (W (placeEquiv hF v)).decompositionSubgroup F :=
          TorD.preservesVal fun x hx => (hs_stab x).mpr hx
        let γ : (W (placeEquiv hF v)).decompositionSubgroup F := ⟨s, hs_dec⟩
        have hγ : ∀ x : W (placeEquiv hF v), (W (placeEquiv hF v)).valuation
            ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1 := by
          intro x
          have h1 := hs_frob (s.symm x.val) (by
            have h2 := hs_stab (s.symm x.val); rw [AlgEquiv.apply_symm_apply] at h2; exact h2.mp x.property)
          rw [AlgEquiv.apply_symm_apply] at h1
          change (W (placeEquiv hF v)).valuation (s.symm x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1
          rw [← Valuation.map_neg, neg_sub]; exact h1
        let w₀ := placeAbove hE_gff (placeEquiv hF v) (W (placeEquiv hF v)) (hW _) 1
        have hw₀_comap : w₀.valSubring.comap (algebraMap F E) = v.valSubring :=
          placeAbove_comap hE_gff (placeEquiv hF v) (W (placeEquiv hF v)) (hW _) 1
        have hfrob_d := frob_pow_eval_eq_of_descent p q hq ι hF E hE_gff W hW W_E hWE hWE_compat
          v (hE_unram v hvU) γ hγ η₁ η_E hη₁_ext w₀ hw₀_comap χ Nm (hηE_frob w₀ ⟨v, hvU, hw₀_comap⟩)
        obtain ⟨u', hu', hNm_unif_w₀⟩ := hNm_unif v w₀ hw₀_comap (hE_unram v hvU)
        rw [hNm_unif_w₀, map_mul, map_mul, hχ_unram v hvU u' hu', mul_one, map_pow, map_pow,
          map_pow, map_pow, ← hχ₁_frob v hvU γ hγ] at hfrob_d
        have hδ_d : δ (ideleSingle k_F F v (uniformizerAt hF v)) ^ Nat.card (TorD.dGal E (W (placeEquiv hF v))) = 1 := by
          change (χ _ * (χ₁ _)⁻¹) ^ _ = 1
          rw [mul_pow, inv_pow, ← hfrob_d, mul_inv_cancel]
        obtain ⟨k_q, hkq⟩ := hE_deg ▸ Subgroup.card_subgroup_dvd_card (TorD.dGal E (W (placeEquiv hF v)))
        rw [hkq, pow_mul, hδ_d, one_pow]
      obtain ⟨M_δ, hMδ_fd, hMδ_gal, η_δ, hηδ_fac, hηδ_unram, hηδ_frob⟩ :=
        hprime_base hF W hW U hUc δ hδ_lc hδ_prin hδ_unram hδ_q
      let M : IntermediateField F (BF F) := M₁ ⊔ M_δ
      have hM_fd : FiniteDimensional F M := IntermediateField.finiteDimensional_sup M₁ M_δ
      have hM_gal : IsGalois F M := isGalois_sup M₁ M_δ
      let η : (BF F ≃ₐ[F] BF F) →* k_algˣ :=
        { toFun := fun g => η₁ g * η_δ g
          map_one' := by simp
          map_mul' := fun x y => by simp only [map_mul]; ac_rfl }
      refine ⟨M, hM_fd, hM_gal, η, ?_, ?_, ?_⟩
      · intro g hg
        change η₁ g * η_δ g = 1
        rw [hη₁_fac g (IntermediateField.fixingSubgroup_antitone le_sup_left hg),
          hηδ_fac g (IntermediateField.fixingSubgroup_antitone le_sup_right hg), mul_one]
      · intro v hvU s hs
        change η₁ s.val * η_δ s.val = 1
        rw [hη₁_unram v hvU s hs, hηδ_unram v hvU s hs, mul_one]
      · intro v hvU γ hγ
        change χ (ideleSingle k_F F v (uniformizerAt hF v)) = Units.map ι.toMonoidHom (η₁ γ.val * η_δ γ.val)
        rw [map_mul, ← hχ₁_frob v hvU γ hγ, ← hηδ_frob v hvU γ hγ]
        change χ _ = χ₁ _ * (χ _ * (χ₁ _)⁻¹)
        rw [mul_comm (χ₁ _), mul_assoc, inv_mul_cancel, mul_one]

end PrimeAndPrimePow

section FullGL1Existence

set_option maxHeartbeats 800000 in
/-- GL1 existence for ANY finite-order idele class character `χ` (`χ ^ N = 1`, `0 < N`). -/
theorem gl1_existence_finite_order
    (p l : ℕ) [hp : Fact p.Prime] [hl : Fact l.Prime] (hp_ne_l : p ≠ l)
    {F k_alg : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [NormedField k_alg] [NormedAlgebra (Padic l) k_alg]
    [Algebra.IsAlgebraic (Padic l) k_alg] [IsAlgClosed k_alg] (ι : k_alg ≃+* ℂ)
    {k_F : Type} [Field k_F] [Algebra k_F F] [Algebra (RatFunc k_F) F]
    (hF : IsGlobalFunctionField k_F F)
    (W : PlaceF F → ValuationSubring (BF F))
    (hW : ∀ v, (W v).comap (algebraMap F (BF F)) = v.val)
    (U : Set (GlobalFunctionFieldPlace k_F F)) (hUc : Uᶜ.Finite) :
    ∀ (N : ℕ), 0 < N →
    ∀ (χ : (FunctionFieldAdeleRing k_F F)ˣ →* ℂˣ),
      IsLocallyConstant χ →
      (∀ x : Fˣ, χ (diagonalUnitsEmbedding hF x) = 1) →
      (∀ v ∈ U, ∀ u ∈ localUnits v, χ (ideleSingle k_F F v u) = 1) →
      (∀ x : (FunctionFieldAdeleRing k_F F)ˣ, χ x ^ N = 1) →
      ∃ (M : IntermediateField F (BF F)) (_ : FiniteDimensional F M) (_ : IsGalois F M)
        (η : (BF F ≃ₐ[F] BF F) →* k_algˣ),
        (∀ g, g ∈ M.fixingSubgroup → η g = 1) ∧
        (∀ v ∈ U, ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, η s.val = 1) ∧
        (∀ v ∈ U, ∀ γ : (W (placeEquiv hF v)).decompositionSubgroup F,
          (∀ x : W (placeEquiv hF v), (W (placeEquiv hF v)).valuation
            ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1) →
          χ (ideleSingle k_F F v (uniformizerAt hF v)) = Units.map ι.toMonoidHom (η γ.val)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN_pos χ hχ_lc hχ_prin hχ_unram hχ_pow
    by_cases hN1 : N = 1
    · refine ⟨⊥, inferInstance, inferInstance, 1, fun _ _ => rfl, fun _ _ _ _ => rfl, fun v _ _ _ => ?_⟩
      simpa [hN1] using hχ_pow (ideleSingle k_F F v (uniformizerAt hF v))
    · let q := N.minFac
      have hq : Nat.Prime q := Nat.minFac_prime hN1
      let a := N.factorization q
      have ha_pos : 0 < a := Nat.Prime.factorization_pos_of_dvd hq hN_pos.ne' (Nat.minFac_dvd N)
      have hqa_dvd : q ^ a ∣ N := Nat.ordProj_dvd N q
      let b := N / (q ^ a)
      have hN_eq : N = q ^ a * b := (Nat.mul_div_cancel' hqa_dvd).symm
      have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hN_pos hqa_dvd) (pow_pos hq.pos a)
      have hcop : Nat.Coprime (q ^ a) b := by
        apply Nat.Coprime.pow_left
        rw [hq.coprime_iff_not_dvd]
        exact Nat.not_dvd_ordCompl hq hN_pos.ne'
      have hb_lt : b < N := by
        have h1 : 1 < q ^ a := one_lt_pow₀ hq.one_lt ha_pos.ne'
        exact Nat.div_lt_self hN_pos h1
      obtain ⟨χ_a, χ_b, hsplit, hpow_a, hpow_b, hvan⟩ :=
        crt_split_char χ (m₁ := q ^ a) (m₂ := b) hcop (by rw [← hN_eq]; exact hχ_pow)
      have hlc_a : IsLocallyConstant χ_a := by
        have hker : χ.ker ≤ χ_a.ker := fun x hx => (hvan x hx).1
        have hopen : IsOpen (χ_a.ker : Set (FunctionFieldAdeleRing k_F F)ˣ) := by
          have : (χ_a.ker : Set (FunctionFieldAdeleRing k_F F)ˣ) = ⋃ g : χ_a.ker, (fun y => g.val⁻¹ * y) ⁻¹' (χ.ker : Set _) := by
            ext x; simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker]
            constructor
            · intro hx; exact ⟨⟨x, hx⟩, by rw [inv_mul_cancel, map_one]⟩
            · rintro ⟨⟨g, hg⟩, hgx⟩
              have h1 := hker hgx
              rw [MonoidHom.mem_ker, map_mul, map_inv, show χ_a g = 1 from hg, inv_one, one_mul] at h1
              exact h1
          rw [this]
          exact isOpen_iUnion fun g => (hχ_lc {1}).preimage (continuous_const.mul continuous_id)
        rw [IsLocallyConstant.iff_isOpen_fiber]
        intro y
        by_cases hne : (χ_a ⁻¹' {y}).Nonempty
        · obtain ⟨x₀, hx₀⟩ := hne
          have heq : χ_a ⁻¹' {y} = (fun z => x₀⁻¹ * z) ⁻¹' (χ_a.ker : Set _) := by
            ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv]
            rw [show χ_a x₀ = y from hx₀, inv_mul_eq_one, eq_comm]
          rw [heq]; exact hopen.preimage (continuous_const.mul continuous_id)
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isOpen_empty
      have hlc_b : IsLocallyConstant χ_b := by
        have hker : χ.ker ≤ χ_b.ker := fun x hx => (hvan x hx).2
        have hopen : IsOpen (χ_b.ker : Set (FunctionFieldAdeleRing k_F F)ˣ) := by
          have : (χ_b.ker : Set (FunctionFieldAdeleRing k_F F)ˣ) = ⋃ g : χ_b.ker, (fun y => g.val⁻¹ * y) ⁻¹' (χ.ker : Set _) := by
            ext x; simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker]
            constructor
            · intro hx; exact ⟨⟨x, hx⟩, by rw [inv_mul_cancel, map_one]⟩
            · rintro ⟨⟨g, hg⟩, hgx⟩
              have h1 := hker hgx
              rw [MonoidHom.mem_ker, map_mul, map_inv, show χ_b g = 1 from hg, inv_one, one_mul] at h1
              exact h1
          rw [this]
          exact isOpen_iUnion fun g => (hχ_lc {1}).preimage (continuous_const.mul continuous_id)
        rw [IsLocallyConstant.iff_isOpen_fiber]
        intro y
        by_cases hne : (χ_b ⁻¹' {y}).Nonempty
        · obtain ⟨x₀, hx₀⟩ := hne
          have heq : χ_b ⁻¹' {y} = (fun z => x₀⁻¹ * z) ⁻¹' (χ_b.ker : Set _) := by
            ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv]
            rw [show χ_b x₀ = y from hx₀, inv_mul_eq_one, eq_comm]
          rw [heq]; exact hopen.preimage (continuous_const.mul continuous_id)
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isOpen_empty
      obtain ⟨M_a, hMa_fd, hMa_gal, η_a, hηa_fac, hηa_unram, hηa_frob⟩ :=
        gl1_existence_prime_pow p l q hp_ne_l hq ι a hF W hW U hUc χ_a hlc_a
          (fun x => (hvan _ (hχ_prin x)).1)
          (fun v hv u hu => (hvan _ (hχ_unram v hv u hu)).1)
          hpow_a
      obtain ⟨M_b, hMb_fd, hMb_gal, η_b, hηb_fac, hηb_unram, hηb_frob⟩ :=
        ih b hb_lt hb_pos χ_b hlc_b
          (fun x => (hvan _ (hχ_prin x)).2)
          (fun v hv u hu => (hvan _ (hχ_unram v hv u hu)).2)
          hpow_b
      let M : IntermediateField F (BF F) := M_a ⊔ M_b
      have hM_fd : FiniteDimensional F M := IntermediateField.finiteDimensional_sup M_a M_b
      have hM_gal : IsGalois F M := isGalois_sup M_a M_b
      let η : (BF F ≃ₐ[F] BF F) →* k_algˣ :=
        { toFun := fun g => η_a g * η_b g
          map_one' := by simp
          map_mul' := fun x y => by simp only [map_mul]; ac_rfl }
      refine ⟨M, hM_fd, hM_gal, η, ?_, ?_, ?_⟩
      · intro g hg
        change η_a g * η_b g = 1
        rw [hηa_fac g (IntermediateField.fixingSubgroup_antitone le_sup_left hg),
          hηb_fac g (IntermediateField.fixingSubgroup_antitone le_sup_right hg), mul_one]
      · intro v hvU s hs
        change η_a s.val * η_b s.val = 1
        rw [hηa_unram v hvU s hs, hηb_unram v hvU s hs, mul_one]
      · intro v hvU γ hγ
        rw [hsplit, hηa_frob v hvU γ hγ, hηb_frob v hvU γ hγ, ← map_mul]
        rfl

/-- Full GL1 Global Class Field Theory Existence Theorem for Global Function Fields:
for ANY locally constant, principal-trivial idele class character `χ : A_Fˣ →* ℂˣ`
unramified on a cofinite set `U`, there exists a Weil-group character `η : Aut F → k_algˣ`
(product of an unramified degree character `μ₁ ^ (-weilDegTotal)` and a finite-image
Galois character `η_fin` factoring through a finite Galois `M / F` and unramified on `U`)
matching `χ` at every Frobenius lift of every `v ∈ U`. -/
theorem gl1_existence_cft
    (p l : ℕ) [hp : Fact p.Prime] [hl : Fact l.Prime] (hp_ne_l : p ≠ l)
    {F k_alg : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [NormedField k_alg] [NormedAlgebra (Padic l) k_alg]
    [Algebra.IsAlgebraic (Padic l) k_alg] [IsAlgClosed k_alg] (ι : k_alg ≃+* ℂ)
    {k_F : Type} [Field k_F] [Algebra k_F F] [Algebra (RatFunc k_F) F]
    (hF : IsGlobalFunctionField k_F F)
    (d₀ : ℕ) (hd₀_pos : 0 < d₀) (hd₀_card : Nat.card k_F = p ^ d₀)
    (W : PlaceF F → ValuationSubring (BF F))
    (hW : ∀ v, (W v).comap (algebraMap F (BF F)) = v.val)
    (U : Set (GlobalFunctionFieldPlace k_F F)) (hUc : Uᶜ.Finite)
    (χ : (FunctionFieldAdeleRing k_F F)ˣ →* ℂˣ)
    (hχ_lc : IsLocallyConstant χ)
    (hχ_prin : ∀ x : Fˣ, χ (diagonalUnitsEmbedding hF x) = 1)
    (hχ_unram : ∀ v ∈ U, ∀ u ∈ localUnits v, χ (ideleSingle k_F F v u) = 1) :
    ∃ (μ₁ : k_algˣ) (M : IntermediateField F (BF F)) (_ : FiniteDimensional F M) (_ : IsGalois F M)
      (η_fin : (BF F ≃ₐ[F] BF F) →* k_algˣ),
      (∀ g, g ∈ M.fixingSubgroup → η_fin g = 1) ∧
      (∀ v ∈ U, ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, η_fin s.val = 1) ∧
      let η : (BF F ≃ₐ[F] BF F) → k_algˣ := fun g => μ₁ ^ (-(weilDegTotal p F g)) * η_fin g
      (η 1 = 1) ∧
      (∀ g ∈ WeilDegree.weilSubgroup p F, ∀ h ∈ WeilDegree.weilSubgroup p F, η (g * h) = η g * η h) ∧
      (∀ v ∈ U, ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, η s.val = 1) ∧
      (∀ v ∈ U, ∀ γ : (W (placeEquiv hF v)).decompositionSubgroup F,
        (∀ x : W (placeEquiv hF v), (W (placeEquiv hF v)).valuation
          ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1) →
        χ (ideleSingle k_F F v (uniformizerAt hF v)) = Units.map ι.toMonoidHom (η γ.val)) := by
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  obtain ⟨μ₀, N, hN_pos, hfin_pow⟩ := gl1_degree_untwist hF ι hχ_lc hχ_prin
  let lam0 : ℂˣ := Units.map ι.toMonoidHom μ₀
  let χ_fin : (FunctionFieldAdeleRing k_F F)ˣ →* ℂˣ :=
    { toFun := fun a => χ a * lam0 ^ (-degree hF a)
      map_one' := by simp [degree_one]
      map_mul' := fun a b => by
        rw [map_mul, degree_mul, neg_add, zpow_add]; ac_rfl }
  have hfin_lc : IsLocallyConstant χ_fin := by
    have hdeg_lc : IsLocallyConstant (degree hF) := by
      have hopen : IsOpen (degree hF ⁻¹' {0}) := by
        have hint_eq : integralUnits k_F F =
            level (∅ : Finset (GlobalFunctionFieldPlace k_F F)) ⊤ := by
          ext a; rw [mem_level]
          simp [integralUnits, RestrictedProductLevelSplit.mem_fullLevel]
        have hsub : (integralUnits k_F F : Set (FunctionFieldAdeleRing k_F F)ˣ) ⊆ degree hF ⁻¹' {0} :=
          fun a ha => by
            change degree hF a = 0
            rw [degree, (divisor_eq_zero_iff hF a).mpr ha, map_zero]
        have hint_open : IsOpen (integralUnits k_F F : Set (FunctionFieldAdeleRing k_F F)ˣ) := by
          rw [hint_eq]; exact level_open ∅ ⊤ isOpen_univ
        rw [isOpen_iff_mem_nhds]
        intro a ha
        have hmem : (fun x => a⁻¹ * x) ⁻¹' (integralUnits k_F F : Set _) ∈ 𝓝 a :=
          (hint_open.preimage (continuous_const.mul continuous_id)).mem_nhds (by
            change a⁻¹ * a ∈ integralUnits k_F F; rw [inv_mul_cancel]; exact (integralUnits k_F F).one_mem)
        refine Filter.mem_of_superset hmem fun x hx => ?_
        have h0 : degree hF (a⁻¹ * x) = 0 := hsub hx
        rw [degree_mul, degree_inv, show degree hF a = 0 from ha, neg_zero, zero_add] at h0
        exact h0
      rw [IsLocallyConstant.iff_isOpen_fiber]
      intro m
      by_cases hne : (degree hF ⁻¹' {m}).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have heq : degree hF ⁻¹' {m} = (fun z => x₀⁻¹ * z) ⁻¹' (degree hF ⁻¹' {0}) := by
          ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
          rw [degree_mul, degree_inv, show degree hF x₀ = m from hx₀]; omega
        rw [heq]; exact hopen.preimage (continuous_const.mul continuous_id)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isOpen_empty
    exact hχ_lc.mul (hdeg_lc.comp (fun d : ℤ => lam0 ^ (-d)))
  have hfin_prin (x : Fˣ) : χ_fin (diagonalUnitsEmbedding hF x) = 1 := by
    change χ (diagonalUnitsEmbedding hF x) * lam0 ^ (-degree hF (diagonalUnitsEmbedding hF x)) = 1
    rw [hχ_prin, LB4Liuxiv.FunctionFieldPrincipalDegree.degree_principal, neg_zero, zpow_zero, mul_one]
  have hfin_unram (v : GlobalFunctionFieldPlace k_F F) (hv : v ∈ U) (u : v.localFieldˣ) (hu : u ∈ localUnits v) :
      χ_fin (ideleSingle k_F F v u) = 1 := by
    change χ (ideleSingle k_F F v u) * lam0 ^ (-degree hF (ideleSingle k_F F v u)) = 1
    have hdeg0 : degree hF (ideleSingle k_F F v u) = 0 := by
      rw [degree, show divisor hF (ideleSingle k_F F v u) = 0 from by
        ext w; by_cases h : w = v
        · subst h; rw [divisor_apply, ideleSingle_apply_self]; exact (ordAt_eq_zero_iff hF w u).mpr hu
        · rw [divisor_apply, ideleSingle_apply_ne h, ordAt_one]; rfl, map_zero]
    rw [hχ_unram v hv u hu, hdeg0, neg_zero, zpow_zero, mul_one]
  have hdecomp (a : (FunctionFieldAdeleRing k_F F)ˣ) : χ a = lam0 ^ (degree hF a) * χ_fin a := by
    change χ a = lam0 ^ degree hF a * (χ a * lam0 ^ (-degree hF a))
    rw [mul_comm (χ a), ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  obtain ⟨M, hM_fd, hM_gal, η_fin, hη_fac, hη_unram, hη_frob⟩ :=
    gl1_existence_finite_order p l hp_ne_l ι hF W hW U hUc N hN_pos χ_fin hfin_lc hfin_prin hfin_unram hfin_pow
  obtain ⟨μ₁, hμ₁⟩ := exists_root_units hd₀_pos μ₀
  refine ⟨μ₁, M, hM_fd, hM_gal, η_fin, hη_fac, hη_unram, ?_, ?_, ?_, ?_⟩
  · change μ₁ ^ (-(weilDegTotal p F 1)) * η_fin 1 = 1
    rw [weilDegTotal_one p F, neg_zero, zpow_zero, map_one, mul_one]
  · intro g hg h hh
    change μ₁ ^ (-(weilDegTotal p F (g * h))) * η_fin (g * h) =
      (μ₁ ^ (-(weilDegTotal p F g)) * η_fin g) * (μ₁ ^ (-(weilDegTotal p F h)) * η_fin h)
    rw [weilDegTotal_mul p F hg hh, neg_add, zpow_add, map_mul]
    ac_rfl
  · intro v hvU s hs
    change μ₁ ^ (-(weilDegTotal p F s.val)) * η_fin s.val = 1
    have hs_geom : s.val ∈ WeilDegree.gmSubgroup p F := by
      intro x hx
      obtain ⟨r, hr_pos, hxr⟩ := hx
      let V := W (placeEquiv hF v)
      have hxV : x ∈ V := by
        by_cases hx0 : x = 0
        · rw [hx0]; exact V.zero_mem
        · have h1 : V.valuation x ^ (p ^ r) = V.valuation x := by rw [← map_pow, hxr]
          have hle : V.valuation x ≤ 1 := by
            by_contra hgt; push Not at hgt
            have hlt : V.valuation x < V.valuation x ^ (p ^ r) :=
              lt_self_pow₀ hgt (one_lt_pow₀ hp.out.one_lt hr_pos.ne')
            exact hlt.ne' h1
          exact (V.valuation_le_one_iff x).mp hle
      have hdiff_lt : V.valuation (s.val x - x) < 1 := by
        have hres : IsLocalRing.residue V ⟨s.val x, (s • (⟨x, hxV⟩ : V)).property⟩ =
            IsLocalRing.residue V ⟨x, hxV⟩ := by
          have hker : MulSemiringAction.toRingAut (V.decompositionSubgroup F) (IsLocalRing.ResidueField V) s = 1 := hs
          exact congrArg (fun f => f (IsLocalRing.residue V ⟨x, hxV⟩)) hker
        rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff] at hres
        exact hres
      have hdiff_pow : (s.val x - x) ^ (p ^ r) = s.val x - x := by
        have : CharP (BF F) p := CharP.of_ringHom_of_ne_zero (algebraMap F (BF F)) p hp.out.ne_zero
        have : ExpChar (BF F) p := ExpChar.prime hp.out
        rw [sub_pow_char_pow (R := BF F) (p := p) _ _ r, ← map_pow, hxr]
      by_contra hne
      have hne0 : s.val x - x ≠ 0 := sub_ne_zero.mpr hne
      have hval_pos : 0 < V.valuation (s.val x - x) := zero_lt_iff.mpr ((map_ne_zero _).mpr hne0)
      have hval_pow : V.valuation (s.val x - x) ^ (p ^ r) = V.valuation (s.val x - x) := by
        rw [← map_pow, hdiff_pow]
      have hlt : V.valuation (s.val x - x) ^ (p ^ r) < V.valuation (s.val x - x) :=
        pow_lt_self_of_lt_one₀ hval_pos hdiff_lt (one_lt_pow₀ hp.out.one_lt hr_pos.ne')
      exact hlt.ne hval_pow
    rw [weilDegTotal_eq_zero_of_gm p F hs_geom, neg_zero, zpow_zero, hη_unram v hvU s hs, mul_one]
  · intro v hvU γ hγ
    have hdeg_unif : degree hF (ideleSingle k_F F v (uniformizerAt hF v)) = (v.degree : ℤ) := by
      rw [degree, show divisor hF (ideleSingle k_F F v (uniformizerAt hF v)) = Finsupp.single v 1 from by
        ext w; by_cases h : w = v
        · subst h; rw [divisor_apply, ideleSingle_apply_self, Finsupp.single_eq_same, ordAt_uniformizerAt]
        · rw [divisor_apply, ideleSingle_apply_ne h, Finsupp.single_eq_of_ne h, ordAt_one]]
      rw [weighted_single, mul_one]
    rw [hdecomp, hdeg_unif, hη_frob v hvU γ hγ]
    change lam0 ^ (v.degree : ℤ) * Units.map ι.toMonoidHom (η_fin γ.val) =
      Units.map ι.toMonoidHom (μ₁ ^ (-(weilDegTotal p F γ.val)) * η_fin γ.val)
    rw [map_mul]
    congr 1
    have hdeg_frob : -(weilDegTotal p F γ.val) = (d₀ * v.degree : ℤ) := by
      have hqv : Nat.card (IsLocalRing.ResidueField v.valSubring) = p ^ (d₀ * v.degree) := by
        have h1 : Nat.card (IsLocalRing.ResidueField v.valSubring) = (Nat.card k_F) ^ v.degree := by
          have : Finite k_F := hF.1
          have : Finite (IsLocalRing.ResidueField v.valSubring) := LB4.residue_finite F (ZMod p) (placeEquiv hF v)
          exact Module.natCard_eq_pow_finrank (K := k_F) (V := IsLocalRing.ResidueField v.valSubring)
        rw [h1, hd₀_card, ← pow_mul]
      have hact_c : ∀ x : BF F, WeilDegree.isConst p x →
          (γ⁻¹).val x = x ^ (p ^ (d₀ * v.degree)) := by
        intro x ⟨r, hr_pos, hxr⟩
        let V := W (placeEquiv hF v)
        have hxV : x ∈ V := by
          by_cases hx0 : x = 0
          · rw [hx0]; exact V.zero_mem
          · have h1 : V.valuation x ^ (p ^ r) = V.valuation x := by rw [← map_pow, hxr]
            have hle : V.valuation x ≤ 1 := by
              by_contra hgt; push Not at hgt
              exact (lt_self_pow₀ hgt (one_lt_pow₀ hp.out.one_lt hr_pos.ne')).ne' h1
            exact (V.valuation_le_one_iff x).mp hle
        have hlt := hγ ⟨x, hxV⟩
        rw [hqv] at hlt
        have : CharP (BF F) p := CharP.of_ringHom_of_ne_zero (algebraMap F (BF F)) p hp.out.ne_zero
        have : ExpChar (BF F) p := ExpChar.prime hp.out
        have hpow_diff : ((γ⁻¹).val x - x ^ (p ^ (d₀ * v.degree))) ^ (p ^ r) =
            (γ⁻¹).val x - x ^ (p ^ (d₀ * v.degree)) := by
          rw [sub_pow_char_pow (R := BF F) (p := p) _ _ r, ← map_pow, hxr,
            ← pow_mul, mul_comm (p ^ (d₀ * v.degree)), pow_mul, hxr]
        by_contra hne
        have hne0 : (γ⁻¹).val x - x ^ (p ^ (d₀ * v.degree)) ≠ 0 := sub_ne_zero.mpr hne
        have hval_pos : 0 < V.valuation ((γ⁻¹).val x - x ^ (p ^ (d₀ * v.degree))) :=
          zero_lt_iff.mpr ((map_ne_zero _).mpr hne0)
        have hval_pow : V.valuation ((γ⁻¹).val x - x ^ (p ^ (d₀ * v.degree))) ^ (p ^ r) =
            V.valuation ((γ⁻¹).val x - x ^ (p ^ (d₀ * v.degree))) := by
          rw [← map_pow, hpow_diff]
        exact (pow_lt_self_of_lt_one₀ hval_pos hlt (one_lt_pow₀ hp.out.one_lt hr_pos.ne')).ne hval_pow
      have hdeg_eq : weilDegTotal p F γ.val = -((d₀ * v.degree : ℕ) : ℤ) :=
        weilDegTotal_of_inv_frob p F (d₀ * v.degree) hact_c
      rw [hdeg_eq, neg_neg, Nat.cast_mul]
    rw [hdeg_frob, zpow_mul, zpow_natCast μ₁ d₀, hμ₁, map_zpow]

end FullGL1Existence

end
end GL1ExistenceCFT
