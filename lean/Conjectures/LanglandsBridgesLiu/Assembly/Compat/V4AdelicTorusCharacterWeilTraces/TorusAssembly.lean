-- Adapted from community proof Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.TorusAssembly.
-- Source revision 320bd10fe89b69df796163865f1c9823acce835a, original SHA256 df106a2ef7b47efd13bc092b905eed1ac0fec0ca3aab173a2cd8697803c639fc.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.V4TorusDualLatticeCocycle
import Conjectures.LanglandsBridges.V4TorusAdelicMatrixDescent
import Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.GlobalNormCenterBase
import Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.WeilDegree
import Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.TorusWeilTrace
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalFiltration
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ReciprocityBridge
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1NormAndReciprocity
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ExistenceKummer
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1Descent
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ExistenceCFT
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.TorusMatrixReduction
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.TorusChebotarevPatch

/-!
Final assembly helpers for `V4AdelicTorusCharacterWeilTraces`:
1. `exists_weil_section`: lifts every `δ : L₀ ≃ₐ[F] L₀` to an element `s δ ∈ Weil p F`
   using `V4FunctionFieldGeometricChebotarev` Clause 3.
2. `adelic_char_open_kernel`: extracts the open-box kernel `hχ'_open` on `A'` from
   `IsLocallyConstant χ` on `A` and unramifiedness on `U`.
3. `build_cocycle_for_vstar`: for any auxiliary place `v_star`, combines
   `torus_char_extend_to_splitting_field`, `gl1_existence_cft`, `shapiroCocycle`, and
   `matrix_cocycle_of_lattice` to construct a Weil-group L-parameter `(M_all, μ_vec, η_fin, ρ, z_ρ)`
   unramified on `U \ {v_star}` matching `z v` on all `v ∈ U \ {v_star}`.
-/

namespace TorusAssembly
noncomputable section

open Filter Topology
open scoped Classical
open LB4Liuxiv
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open GL1LocalFiltration
open GL1ReciprocityBridge
open GL1NormAndReciprocity
open GL1ExistenceKummer
open GL1Descent
open GL1ExistenceCFT
open WeilDegree
open TorusWeilTrace
open TorusMatrixReduction
open TorusChebotarevPatch
open V4WTDU.GlobalNormCenter

/-- Every `δ : L₀ ≃ₐ[F] L₀` lifts to an element `s δ ∈ WeilDegree.weilSubgroup p F`. -/
theorem exists_weil_section (p : ℕ) [hp : Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (L₀ : IntermediateField F (BF F)) [FiniteDimensional F L₀] [IsGalois F L₀] :
    ∃ s : (L₀ ≃ₐ[F] L₀) → (BF F ≃ₐ[F] BF F),
      (∀ δ, AlgEquiv.restrictNormalHom L₀ (s δ) = δ) ∧
      (∀ δ, s δ ∈ WeilDegree.weilSubgroup p F) := by
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
  have hfr_ex (u : PlaceF F) : ∃ s : BF F ≃ₐ[F] BF F, ∃ T : ValuationSubring (BF F),
      T.comap (algebraMap F (BF F)) = u.val ∧
      (∀ x, s x ∈ T ↔ x ∈ T) ∧ ∀ x ∈ T, T.valuation ((s x) ^ Nat.card (IsLocalRing.ResidueField u.val) - x) < 1 := by
    obtain ⟨_, _, _, ⟨T, hT⟩, hlift_u, _⟩ := hcheb.1 u
    obtain ⟨s, hs1, hs2⟩ := hlift_u T hT
    exact ⟨s, T, hT, hs1, hs2⟩
  choose fr hfr using hfr_ex
  have hdense := hcheb.2.2 ∅ 0 fr hfr
  have hlift_one (δ : L₀ ≃ₐ[F] L₀) :
      ∃ b_W : BF F ≃ₐ[F] BF F, AlgEquiv.restrictNormalHom L₀ b_W = δ ∧ b_W ∈ WeilDegree.weilSubgroup p F := by
    obtain ⟨b, hb⟩ := AlgEquiv.restrictNormalHom_surjective (BF F) δ
    have hopen : IsOpen {x : BF F ≃ₐ[F] BF F | AlgEquiv.restrictNormalHom L₀ x = δ} := by
      have heq : {x : BF F ≃ₐ[F] BF F | AlgEquiv.restrictNormalHom L₀ x = δ} =
          (fun x : BF F ≃ₐ[F] BF F => b⁻¹ * x) ⁻¹' (L₀.fixingSubgroup : Set (BF F ≃ₐ[F] BF F)) := by
        ext x
        rw [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, ← L₀.restrictNormalHom_ker,
          MonoidHom.mem_ker, map_mul, map_inv, hb, inv_mul_eq_one, eq_comm]
      rw [heq]
      exact L₀.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)
    obtain ⟨sW, hsW_mem, ⟨u, _, ⟨nu, _, hu_size⟩, a_conj, ⟨j_deg, haj_deg⟩, rfl⟩⟩ :=
      hdense.inter_open_nonempty _ hopen ⟨b, hb⟩
    have hfr_W : fr u ∈ WeilDegree.weilSubgroup p F := by
      obtain ⟨du, _, hdu_card, _, _, hdu_deg⟩ := hcheb.1 u
      have h1 := hdu_deg (fr u) (hfr u)
      have hnu_eq : du = nu := by
        have hq1 : Nat.card (ZMod p) ^ du = Nat.card (ZMod p) ^ nu :=
          hdu_card.symm.trans hu_size
        exact Nat.pow_right_injective (by simp; exact hp.out.two_le) hq1
      refine ⟨nu, Or.inr fun x hx => ?_⟩
      have h2 := h1 ((fr u)⁻¹ x) (by
        obtain ⟨r, hr, hxr⟩ := hx
        exact ⟨r, hr, by simpa [ZMod.card] using (by rw [← map_pow, hxr] : ((fr u)⁻¹ x) ^ (p ^ r) = (fr u)⁻¹ x)⟩)
      simpa [ZMod.card, hnu_eq] using h2.symm
    have ha_W : a_conj ∈ WeilDegree.weilSubgroup p F := by
      refine ⟨j_deg, Or.inr fun x hx => ?_⟩
      have h1 := haj_deg (a_conj⁻¹ x) (by
        obtain ⟨r, hr, hxr⟩ := hx
        exact ⟨r, hr, by simpa [ZMod.card] using (by rw [← map_pow, hxr] : (a_conj⁻¹ x) ^ (p ^ r) = a_conj⁻¹ x)⟩)
      simpa [ZMod.card] using h1.symm
    exact ⟨a_conj * fr u * a_conj⁻¹, hsW_mem,
      (WeilDegree.weilSubgroup p F).mul_mem ((WeilDegree.weilSubgroup p F).mul_mem ha_W hfr_W)
        ((WeilDegree.weilSubgroup p F).inv_mem ha_W)⟩
  choose s hs1 hs2 using hlift_one
  exact ⟨s, hs1, hs2⟩

/-- Extracts the open-box kernel `hχ'_open` on `A'` from `IsLocallyConstant χ` on `A` and
unramifiedness on `U`. -/
theorem adelic_char_open_kernel
    {F : Type} [Field F] {n r : ℕ}
    (w : Fin n → Fin r → ℤ)
    (V : PlaceF F → ValuationSubring (BF F))
    (H : ∀ v : PlaceF F, Subgroup (Matrix (Fin n) (Fin n) (Ev (V v)))ˣ)
    (K : ∀ v : PlaceF F, Subgroup ↥(H v))
    (A' : Subgroup ((v : PlaceF F) → (Fin r → ℤ) → (Ev (V v))ˣ))
    (e : ∀ v, H v →* ((Fin r → ℤ) → (Ev (V v))ˣ))
    (he_mul : ∀ v (x : H v) (m₁ m₂ : Fin r → ℤ), e v x (m₁ + m₂) = e v x m₁ * e v x m₂)
    (he_K : ∀ v (x : H v), x ∈ K v ↔ TorD.integral (V v) (e v x))
    (he_diag : ∀ v (x : H v) i k, x.val.val i k = if i = k then (e v x (w i)).val else 0)
    (Φ : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite →* A')
    (hΦ_bij : Function.Bijective Φ)
    (hΦ_eval : ∀ x v, (Φ x).val v = e v (x v))
    (U : Set (PlaceF F))
    (χ : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite →* ℂˣ)
    (hχ_lc : IsLocallyConstant χ)
    (hχ_unram : ∀ v ∈ U, ∀ a ∈ K v, χ (RestrictedProduct.mulSingle K v a) = 1) :
    let χ' : A' →* ℂˣ := χ.comp (MulEquiv.ofBijective Φ hΦ_bij).symm.toMonoidHom
    ∃ N : ∀ v : PlaceF F, Set (Ev (V v)),
      (∀ v, IsOpen (N v) ∧ (1 : Ev (V v)) ∈ N v) ∧
      ∀ x : A', (∀ v ∈ U, TorD.integral (V v) (x.val v)) →
        (∀ v ∉ U, ∀ j : Fin r, (x.val v (Pi.single j 1)).val ∈ N v) → χ' x = 1 := by
  let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
  let Φ_eq : A ≃* A' := MulEquiv.ofBijective Φ hΦ_bij
  let χ' : A' →* ℂˣ := χ.comp Φ_eq.symm.toMonoidHom
  let incl : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) ⊤ → A :=
    RestrictedProduct.inclusion (fun v => ↥(H v)) (fun v => (K v : Set (H v))) le_top
  have hincl_cont : Continuous incl := RestrictedProduct.continuous_inclusion le_top
  let toTop : (∀ v : PlaceF F, ↥(K v)) → RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) ⊤ :=
    fun f => ⟨fun v => (f v).val, Filter.eventually_top.mpr fun v => (f v).property⟩
  have htoTop_cont : Continuous toTop :=
    RestrictedProduct.continuous_rng_of_top.mpr (continuous_pi fun v => continuous_subtype_val.comp (continuous_apply v))
  have hker_open : IsOpen ((χ ∘ incl ∘ toTop) ⁻¹' {1}) :=
    (hχ_lc {1}).preimage (hincl_cont.comp htoTop_cont)
  have h1_mem : (1 : ∀ v : PlaceF F, ↥(K v)) ∈ (χ ∘ incl ∘ toTop) ⁻¹' {1} := by
    change χ (incl (toTop 1)) = 1
    have h1 : incl (toTop 1) = 1 := by apply RestrictedProduct.ext; intro v; rfl
    rw [h1, map_one]
  rw [isOpen_pi_iff] at hker_open
  obtain ⟨S_open, W_v, hW_open, hW_sub⟩ := hker_open 1 h1_mem
  have he_eval_prod (v : PlaceF F) (y : H v) (m : Fin r → ℤ) :
      (e v y m).val = ∏ j : Fin r, (e v y (Pi.single j 1)).val ^ (m j) := by
    let φy : Multiplicative (Fin r → ℤ) →* (Ev (V v))ˣ :=
      MonoidHom.mk' (fun t => e v y t.toAdd) (fun t₁ t₂ => he_mul v y t₁.toAdd t₂.toAdd)
    have hm : m = ∑ j : Fin r, (m j) • (Pi.single j (1 : ℤ) : Fin r → ℤ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hprod : e v y m = ∏ j : Fin r, (e v y (Pi.single j 1)) ^ (m j) := by
      change φy (Multiplicative.ofAdd m) = _
      conv_lhs => rw [hm]
      rw [ofAdd_sum, map_prod]
      exact Finset.prod_congr rfl fun j _ => by rw [ofAdd_zsmul, map_zpow]; rfl
    rw [hprod]
    simpa only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val] using
      map_prod (Units.coeHom (Ev (V v))) (fun j => e v y (Pi.single j 1) ^ (m j)) Finset.univ
  have hN_ex (v : PlaceF F) : ∃ N_v : Set (Ev (V v)), IsOpen N_v ∧ (1 : Ev (V v)) ∈ N_v ∧
      ∀ y : H v, (∀ j : Fin r, (e v y (Pi.single j 1)).val ∈ N_v) →
        ∃ hyK : y ∈ K v, (v ∈ S_open → (⟨y, hyK⟩ : K v) ∈ W_v v) := by
    have h1_pos : 0 < Valued.v.restrict (R := Ev (V v)) (1 : Ev (V v)) := zero_lt_iff.mpr (by simp)
    let γ1 : (Valued.v (R := Ev (V v))).ValueGroup₀ˣ :=
      Units.mk0 (Valued.v.restrict (R := Ev (V v)) (1 : Ev (V v))) h1_pos.ne'
    let U1 : Set (Ev (V v)) := {z | Valued.v.restrict (R := Ev (V v)) (z - 1) < γ1.val}
    have hU1_open : IsOpen U1 := (isOpen_restrict_lt γ1).preimage (continuous_id.sub continuous_const)
    have hU1_one : (1 : Ev (V v)) ∈ U1 := by
      change Valued.v.restrict (R := Ev (V v)) (1 - 1) < γ1.val; rw [sub_self, map_zero]; exact h1_pos
    have hU1_val (z : Ev (V v)) (hz : z ∈ U1) : Valued.v (R := Ev (V v)) z = 1 := by
      have hlt : Valued.v (R := Ev (V v)) (z - 1) < 1 := by
        have h := (Valuation.restrict_lt_iff (v := Valued.v)).mp hz
        rwa [map_one] at h
      have hz_eq : z = (z - 1) + 1 := by ring
      rw [hz_eq, Valued.v.map_add_eq_of_lt_right (by rwa [map_one]), map_one]
    have hy_of_U1 (y : H v) (hy : ∀ j : Fin r, (e v y (Pi.single j 1)).val ∈ U1) : y ∈ K v := by
      rw [he_K v y]
      intro m
      rw [he_eval_prod v y m, map_prod]
      apply Finset.prod_eq_one; intro j _
      rw [map_zpow₀, hU1_val _ (hy j), one_zpow]
    by_cases hvS : v ∈ S_open
    · obtain ⟨V_H, hVH_open, hVH_eq⟩ := isOpen_induced_iff.mp (hW_open v hvS).1
      obtain ⟨V_U, hVU_open, hVU_eq⟩ := isOpen_induced_iff.mp hVH_open
      obtain ⟨V_M, hVM_open, hVM_eq⟩ := isOpen_induced_iff.mp hVU_open
      let f_diag (s : ℤ) (t : Fin r → Ev (V v)) : Matrix (Fin n) (Fin n) (Ev (V v)) :=
        Matrix.diagonal fun i => ∏ j : Fin r, (t j) ^ (s * w i j)
      have hf_diag_cont (s : ℤ) : ContinuousAt (f_diag s) (fun _ => 1) := by
        refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun k => ?_
        by_cases hik : i = k
        · subst hik
          have heq : (fun t : Fin r → Ev (V v) => f_diag s t i i) = fun t => ∏ j : Fin r, (t j) ^ (s * w i j) := by
            funext t; simp [f_diag]
          rw [heq]
          have hprod_cont : ∀ S : Finset (Fin r),
              ContinuousAt (fun t : Fin r → Ev (V v) => ∏ j ∈ S, (t j) ^ (s * w i j)) (fun _ => 1) := by
            intro S; induction S using Finset.induction_on with
            | empty => simp only [Finset.prod_empty]; exact continuousAt_const
            | insert j S hj ih =>
              simp_rw [Finset.prod_insert hj]
              exact ((continuous_apply j).continuousAt.zpow₀ _ (Or.inl one_ne_zero)).mul ih
          exact hprod_cont Finset.univ
        · have heq : (fun t : Fin r → Ev (V v) => f_diag s t i k) = fun _ => 0 := by
            funext t; simp [f_diag, Matrix.diagonal_apply_ne _ hik]
          rw [heq]; exact continuousAt_const
      have hpair_cont : ContinuousAt (fun t : Fin r → Ev (V v) =>
          (f_diag 1 t, MulOpposite.op (f_diag (-1) t))) (fun _ => 1) :=
        (hf_diag_cont 1).prodMk (MulOpposite.continuous_op.continuousAt.comp (hf_diag_cont (-1)))
      have h1_in_VM : (f_diag 1 (fun _ => 1), MulOpposite.op (f_diag (-1) (fun _ => 1))) ∈ V_M := by
        have h1_W : (1 : K v) ∈ W_v v := (hW_open v hvS).2
        rw [← hVH_eq, Set.mem_preimage] at h1_W
        rw [← hVU_eq, Set.mem_preimage] at h1_W
        rw [← hVM_eq, Set.mem_preimage] at h1_W
        have hf1 : f_diag 1 (fun _ => 1) = 1 := by
          ext i k; by_cases hik : i = k
          · subst hik; simp [f_diag]
          · simp [f_diag, Matrix.diagonal_apply_ne _ hik, Matrix.one_apply_ne hik]
        have hf2 : f_diag (-1) (fun _ => 1) = 1 := by
          ext i k; by_cases hik : i = k
          · subst hik; simp [f_diag]
          · simp [f_diag, Matrix.diagonal_apply_ne _ hik, Matrix.one_apply_ne hik]
        rw [hf1, hf2]; exact h1_W
      have hpre_nhds : (fun t : Fin r → Ev (V v) => (f_diag 1 t, MulOpposite.op (f_diag (-1) t))) ⁻¹' V_M ∈
          𝓝 (fun _ : Fin r => (1 : Ev (V v))) :=
        hpair_cont.preimage_mem_nhds (hVM_open.mem_nhds h1_in_VM)
      rw [nhds_pi, Filter.mem_pi'] at hpre_nhds
      obtain ⟨I_fin, t_box, ht_nhds, ht_sub⟩ := hpre_nhds
      have hO_ex (j : Fin r) : ∃ O : Set (Ev (V v)), IsOpen O ∧ (1 : Ev (V v)) ∈ O ∧ O ⊆ t_box j :=
        mem_nhds_iff.mp (ht_nhds j) |> fun ⟨O, hOs, hOo, hO1⟩ => ⟨O, hOo, hO1, hOs⟩
      choose O hO_open hO_one hO_sub using hO_ex
      let N_v : Set (Ev (V v)) := U1 ∩ ⋂ j : Fin r, O j
      refine ⟨N_v, hU1_open.inter (isOpen_iInter_of_finite hO_open), ⟨hU1_one, Set.mem_iInter.mpr hO_one⟩, fun y hy => ?_⟩
      have hyK : y ∈ K v := hy_of_U1 y fun j => (hy j).1
      refine ⟨hyK, fun _ => ?_⟩
      let t_y : Fin r → Ev (V v) := fun j => (e v y (Pi.single j 1)).val
      have hty_mem : t_y ∈ Set.pi (I_fin : Set (Fin r)) t_box := fun j _ => hO_sub j (Set.mem_iInter.mp (hy j).2 j)
      have hmat_mem : (f_diag 1 t_y, MulOpposite.op (f_diag (-1) t_y)) ∈ V_M := ht_sub hty_mem
      have hval_eq : y.val.val = f_diag 1 t_y := by
        ext i k
        rw [he_diag v y i k]
        by_cases hik : i = k
        · subst hik; simp [f_diag, t_y, he_eval_prod v y (w i)]
        · simp [f_diag, hik]
      have hinv_eq : y.val.inv = f_diag (-1) t_y := by
        have hmul : y.val.val * f_diag (-1) t_y = 1 := by
          rw [hval_eq]; dsimp only [f_diag]; rw [Matrix.diagonal_mul_diagonal]
          ext i k
          by_cases hik : i = k
          · subst hik
            simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Finset.prod_mul_distrib]
            apply Finset.prod_eq_one; intro j _
            rw [one_mul, neg_one_mul, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (e v y (Pi.single j 1)).ne_zero)]
          · simp [Matrix.diagonal_apply_ne _ hik, Matrix.one_apply_ne hik]
        have h1 : y.val.inv = y.val.inv * (y.val.val * f_diag (-1) t_y) := by rw [hmul, Matrix.mul_one]
        rw [← Matrix.mul_assoc, Units.inv_val, Matrix.one_mul] at h1
        exact h1
      rw [← hVH_eq, Set.mem_preimage, ← hVU_eq, Set.mem_preimage, ← hVM_eq, Set.mem_preimage]
      change (y.val.val, MulOpposite.op y.val.inv) ∈ V_M
      rwa [hval_eq, hinv_eq]
    · exact ⟨U1, hU1_open, hU1_one, fun y hy => ⟨hy_of_U1 y hy, fun hv => (hvS hv).elim⟩⟩
  choose N hN_open hN_one hN_spec using hN_ex
  refine ⟨N, fun v => ⟨hN_open v, hN_one v⟩, fun x hxU hxUc => ?_⟩
  let xA : A := Φ_eq.symm x
  have hxA_eval (v : PlaceF F) : e v (xA v) = x.val v := by
    have h1 := hΦ_eval xA v
    have h2 : Φ xA = x := Φ_eq.apply_symm_apply x
    rw [h2] at h1; exact h1.symm
  have hxA_in_K (v : PlaceF F) : xA v ∈ K v := by
    by_cases hv : v ∈ U
    · rw [he_K v, hxA_eval v]; exact hxU v hv
    · exact (hN_spec v (xA v) (fun j => by rw [hxA_eval v]; exact hxUc v hv j)).1
  -- Split `xA = x_good * ∏_{v ∈ S_open.filter (· ∈ U)} mulSingle K v (xA v)`!
  let S_U : Finset (PlaceF F) := S_open.filter (fun v => v ∈ U)
  let x_good_f : ∀ v : PlaceF F, ↥(K v) := fun v =>
    if v ∈ S_U then 1 else ⟨xA v, hxA_in_K v⟩
  let x_good : A := incl (toTop x_good_f)
  have hxgood_W : x_good_f ∈ Set.pi (S_open : Set (PlaceF F)) W_v := by
    intro v hv
    by_cases hvU : v ∈ U
    · have hvSU : v ∈ S_U := Finset.mem_filter.mpr ⟨hv, hvU⟩
      simp only [x_good_f, hvSU, ↓reduceIte]
      exact (hW_open v hv).2
    · have hvSU : v ∉ S_U := fun h => hvU (Finset.mem_filter.mp h).2
      simp only [x_good_f, hvSU, ↓reduceIte]
      exact (hN_spec v (xA v) (fun j => by rw [hxA_eval v]; exact hxUc v hvU j)).2 hv
  have hχ_good : χ x_good = 1 := hW_sub hxgood_W
  have hxA_eq : xA = x_good * (S_U.toList.map fun v => RestrictedProduct.mulSingle K v (xA v)).prod := by
    apply RestrictedProduct.ext; intro v
    rw [RestrictedProduct.mul_apply]
    have hprod_eval : ∀ (L : List (PlaceF F)) (hL : L.Nodup) (u : PlaceF F),
        (L.map fun w => RestrictedProduct.mulSingle K w (xA w)).prod u = if u ∈ L then xA u else 1 := by
      intro L
      induction L with
      | nil => intro _ u; simp
      | cons w L ih =>
        intro hL u
        rw [List.nodup_cons] at hL
        rw [List.map_cons, List.prod_cons, RestrictedProduct.mul_apply, ih hL.2 u]
        by_cases huw : u = w
        · subst huw
          rw [RestrictedProduct.mulSingle_eq_same K u (xA u)]
          simp [hL.1]
        · rw [RestrictedProduct.mulSingle_eq_of_ne K (xA w) huw, one_mul]
          simp [huw]
    rw [hprod_eval S_U.toList S_U.nodup_toList v]
    change xA v = (x_good_f v).val * (if v ∈ S_U.toList then xA v else 1)
    by_cases hvSU : v ∈ S_U
    · simp [x_good_f, hvSU]
    · simp [x_good_f, hvSU]
  change χ xA = 1
  rw [hxA_eq, map_mul, hχ_good, one_mul, map_list_prod, List.map_map]
  apply List.prod_eq_one
  intro c hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  exact hχ_unram v (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2 (xA v) (hxA_in_K v)

/-- `restrictScalars F M` inherits finite-dimensionality and separability over `F`. -/
theorem restrictScalars_fd_sep {F : Type} [Field F]
    (L₀ : IntermediateField F (BF F)) [FiniteDimensional F L₀] [IsGalois F L₀]
    (M : IntermediateField L₀ (BF F)) [FiniteDimensional L₀ M] [IsGalois L₀ M] :
    FiniteDimensional F (IntermediateField.restrictScalars F M) ∧
    Algebra.IsSeparable F (IntermediateField.restrictScalars F M) := by
  let R := IntermediateField.restrictScalars F M
  let e : M ≃+* R :=
    { toFun := fun x => ⟨x.val, x.property⟩
      invFun := fun x => ⟨x.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra L₀ R := (e.toRingHom.comp (algebraMap L₀ M)).toAlgebra
  have : IsScalarTower F L₀ R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let eL0 : M ≃ₐ[L₀] R := { e with commutes' := fun _ => rfl }
  have : FiniteDimensional L₀ R := Module.Finite.equiv eL0.toLinearEquiv
  have : IsGalois L₀ R := IsGalois.of_algEquiv eL0
  exact ⟨Module.Finite.trans L₀ R, Algebra.IsSeparable.trans F L₀ R⟩

/-- Integer powers of any nonzero element in the closure of the range of a field hom stay in the closure. -/
theorem zpow_mem_closure_range {K R : Type*} [Field K] [Field R]
    [TopologicalSpace R] [IsTopologicalDivisionRing R]
    (f : K →+* R) (t : R) (ht : t ∈ closure (Set.range f)) (ht0 : t ≠ 0) (k : ℤ) :
    t ^ k ∈ closure (Set.range f) := by
  have h1 : (1 : R) ∈ closure (Set.range f) := subset_closure ⟨1, map_one f⟩
  have hmul : ∀ a b : R, a ∈ closure (Set.range f) → b ∈ closure (Set.range f) → a * b ∈ closure (Set.range f) :=
    fun a b ha hb => by
      have hprod : (a, b) ∈ closure (Set.range f ×ˢ Set.range f) := by rw [closure_prod_eq]; exact ⟨ha, hb⟩
      exact map_mem_closure (f := fun p : R × R => p.1 * p.2) continuous_mul hprod
        (by rintro ⟨p₁, p₂⟩ ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; exact ⟨x * y, by dsimp at hx hy ⊢; rw [← hx, ← hy, map_mul]⟩)
  have hinv : ∀ a : R, a ∈ closure (Set.range f) → a ≠ 0 → a⁻¹ ∈ closure (Set.range f) := fun a ha ha0 => by
    have : (𝓝[Set.range f] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ha
    refine mem_closure_of_tendsto ((continuousAt_inv₀ ha0).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.range f))) ?_
    filter_upwards [self_mem_nhdsWithin] with z ⟨x, hx⟩
    rw [← hx]; exact ⟨x⁻¹, map_inv₀ f x⟩
  induction k using Int.induction_on with
  | zero => rw [zpow_zero]; exact h1
  | succ n ih => rw [zpow_add₀ ht0, zpow_one]; exact hmul _ _ ih ht
  | pred n ih => rw [zpow_sub₀ ht0, zpow_one, div_eq_mul_inv]; exact hmul _ _ ih (hinv t ht ht0)

/-- Componentwise products of pairs in the closure of `{(f₁ y, f₂ y)}` stay in the closure. -/
theorem mul_pair_mem_closure_range {K R : Type*} [Field K] [Field R]
    [TopologicalSpace R] [IsTopologicalDivisionRing R]
    (f₁ f₂ : K →+* R) (a₁ b₁ a₂ b₂ : R)
    (h1 : (a₁, b₁) ∈ closure (Set.range fun y : K => (f₁ y, f₂ y)))
    (h2 : (a₂, b₂) ∈ closure (Set.range fun y : K => (f₁ y, f₂ y))) :
    (a₁ * a₂, b₁ * b₂) ∈ closure (Set.range fun y : K => (f₁ y, f₂ y)) := by
  have hprod : ((a₁, b₁), (a₂, b₂)) ∈
      closure ((Set.range fun y : K => (f₁ y, f₂ y)) ×ˢ (Set.range fun y : K => (f₁ y, f₂ y))) := by
    rw [closure_prod_eq]; exact ⟨h1, h2⟩
  have hmul : Continuous (fun p : (R × R) × (R × R) => (p.1.1 * p.2.1, p.1.2 * p.2.2)) :=
    ((continuous_fst.comp continuous_fst).mul (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_snd.comp continuous_fst).mul (continuous_snd.comp continuous_snd))
  exact map_mem_closure (f := fun p : (R × R) × (R × R) => (p.1.1 * p.2.1, p.1.2 * p.2.2)) hmul hprod
    (by
      rintro ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      refine ⟨x * y, ?_⟩
      dsimp at hx hy ⊢
      rcases Prod.mk.inj hx with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hy with ⟨rfl, rfl⟩
      exact Prod.ext (map_mul f₁ x y) (map_mul f₂ x y))

/-- Componentwise inverses of nonzero pairs in the closure of `{(f₁ y, f₂ y)}` stay in the closure. -/
theorem inv_pair_mem_closure_range {K R : Type*} [Field K] [Field R]
    [TopologicalSpace R] [IsTopologicalDivisionRing R]
    (f₁ f₂ : K →+* R) (a b : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (hmem : (a, b) ∈ closure (Set.range fun y : K => (f₁ y, f₂ y))) :
    (a⁻¹, b⁻¹) ∈ closure (Set.range fun y : K => (f₁ y, f₂ y)) := by
  have hinv_cont : ContinuousAt (fun p : R × R => (p.1⁻¹, p.2⁻¹)) (a, b) :=
    ((continuousAt_inv₀ ha).comp continuous_fst.continuousAt).prodMk
      ((continuousAt_inv₀ hb).comp continuous_snd.continuousAt)
  have : (𝓝[Set.range fun y : K => (f₁ y, f₂ y)] (a, b)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  refine mem_closure_of_tendsto
    (hinv_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.range fun y : K => (f₁ y, f₂ y)))) ?_
  filter_upwards [self_mem_nhdsWithin] with p ⟨y, hy⟩
  rw [← hy]; exact ⟨y⁻¹, Prod.ext (map_inv₀ f₁ y) (map_inv₀ f₂ y)⟩

/-- Integer powers of any nonzero element of `baseF = closure (incV (V v) '' F)` stay in `baseF`. -/
theorem zpow_mem_baseF {F : Type} [Field F] (V : ValuationSubring (BF F))
    (t : Ev V) (ht : t ∈ closure (Set.range fun y : F => incV V (algebraMap F (BF F) y)))
    (ht0 : t ≠ 0) (k : ℤ) :
    t ^ k ∈ closure (Set.range fun y : F => incV V (algebraMap F (BF F) y)) :=
  zpow_mem_closure_range ((LB4.inc V).comp (algebraMap F (BF F))) t ht ht0 k

set_option maxHeartbeats 2400000 in
/-- Constructs, for any auxiliary place `v_star`, a Weil-group L-parameter `(M_all, μ_vec, η_fin, z_ρ, ρ)`
such that `c := shapiroCocycle L₀ a s η` is unramified on `U \ {v_star}` and matches `z v` on
every `v ∈ U \ {v_star}`. -/
theorem build_cocycle_for_vstar
    (p l n r : ℕ) [hp : Fact p.Prime] [hl : Fact l.Prime] (hp_ne_l : p ≠ l)
    {F k : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [NormedField k] [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k]
    [IsAlgClosed k] (ι : k ≃+* ℂ)
    {k_F : Type} [Field k_F] [Algebra k_F F] [Algebra (RatFunc k_F) F]
    (hF : IsGlobalFunctionField k_F F)
    (L₀ : IntermediateField F (BF F)) [FiniteDimensional F L₀] [IsGalois F L₀]
    {K₀ : Type} [Field K₀] [Algebra K₀ L₀] [Algebra (RatFunc K₀) L₀]
    (h₀ : IsGlobalFunctionField K₀ L₀)
    (d₀ : ℕ) (hd₀_pos : 0 < d₀) (hd₀_card : Nat.card K₀ = p ^ d₀)
    (w u : Fin n → Fin r → ℤ)
    (L_grp : Subgroup (Matrix (Fin n) (Fin n) k)ˣ) (hL_mod : TcV.Model L_grp u)
    (τ : (BF F ≃ₐ[F] BF F) →* Equiv.Perm (Fin n))
    (a : (BF F ≃ₐ[F] BF F) →* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)))
    (haL : ∀ g : BF F ≃ₐ[F] BF F, g ∈ L₀.fixingSubgroup → a g = 1)
    (hcompat : ∀ g : BF F ≃ₐ[F] BF F, TcV.Compat (a g) (τ g⁻¹) u)
    (s_sec : (L₀ ≃ₐ[F] L₀) → (BF F ≃ₐ[F] BF F))
    (hs : ∀ δ : L₀ ≃ₐ[F] L₀, AlgEquiv.restrictNormalHom L₀ (s_sec δ) = δ)
    (hsW : ∀ δ : L₀ ≃ₐ[F] L₀, s_sec δ ∈ WeilDegree.weilSubgroup p F)
    (V : PlaceF F → ValuationSubring (BF F))
    (hV : ∀ v, (V v).comap (algebraMap F (BF F)) = v.val)
    (H : ∀ v : PlaceF F, Subgroup (Matrix (Fin n) (Fin n) (Ev (V v)))ˣ)
    (K : ∀ v : PlaceF F, Subgroup ↥(H v))
    (A' : Subgroup ((v : PlaceF F) → (Fin r → ℤ) → (Ev (V v))ˣ))
    (hA' : ∀ x, x ∈ A' ↔ (∀ v, TorD.points (V v) L₀ a (x v)) ∧ Set.Finite {v | ¬ TorD.integral (V v) (x v)})
    (H' : Subgroup A')
    (hH' : ∀ x : A', x ∈ H' ↔ TorD.rational V L₀ a x.val)
    (e : ∀ v, H v →* ((Fin r → ℤ) → (Ev (V v))ˣ))
    (he_diag : ∀ v (x : H v) i k, x.val.val i k = if i = k then (e v x (w i)).val else 0)
    (Φ : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite →* A')
    (hΦ_bij : Function.Bijective Φ)
    (hΦ_eval : ∀ x v, (Φ x).val v = e v (x v))
    (_hpolar : ∀ v : PlaceF F, (∀ γ ∈ (V v).inertiaSubgroup F, a γ.val = 1) →
      let base := closure (Set.range fun x : F => incV (V v) (algebraMap F (BF F) x))
      ∀ t : Ev (V v), t ∈ base → t ≠ 0 →
      (∀ x ∈ base, Valued.v (R := Ev (V v)) x < 1 ↔
        ∃ y ∈ base, Valued.v (R := Ev (V v)) y ≤ 1 ∧ x = t * y) →
      ∀ x : H v, ∃! μ : (Fin r → ℤ) →+ ℤ,
        (∀ (γ : (V v).decompositionSubgroup F) (m : Fin r → ℤ), μ (a γ.val m) = μ m) ∧
        ∃ b : H v, (∀ m : Fin r → ℤ, (e v b m).val = t ^ μ m) ∧ ∃ u' ∈ K v, x = b * u')
    (he_surj : ∀ v x, TorD.points (V v) L₀ a x ↔ ∃ b : H v, e v b = x)
    (U : Set (PlaceF F)) (hUc : Uᶜ.Finite)
    (hunram_L₀ : ∀ v ∈ U, ∀ s ∈ (V v).inertiaSubgroup F, s.val ∈ L₀.fixingSubgroup)
    (χ : RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite →* ℂˣ)
    (hχ'_rat : ∀ x : A', x ∈ H' → χ ((MulEquiv.ofBijective Φ hΦ_bij).symm x) = 1)
    (hχ'_open : ∃ N : ∀ v : PlaceF F, Set (Ev (V v)),
      (∀ v, IsOpen (N v) ∧ (1 : Ev (V v)) ∈ N v) ∧
      ∀ x : A', (∀ v ∈ U, TorD.integral (V v) (x.val v)) →
        (∀ v ∉ U, ∀ j : Fin r, (x.val v (Pi.single j 1)).val ∈ N v) →
        χ ((MulEquiv.ofBijective Φ hΦ_bij).symm x) = 1)
    (z : PlaceF F → Fin r → kˣ)
    (hz_upper : ∀ v ∈ U,
      let base := closure (Set.range fun x : F => incV (V v) (algebraMap F (BF F) x))
      let unif := fun t : Ev (V v) => t ∈ base ∧ t ≠ 0 ∧ (∀ x ∈ base,
        (x ∈ Ov (V v) ∧ (x = 0 ∨ x⁻¹ ∉ Ov (V v))) ↔ ∃ y ∈ base, y ∈ Ov (V v) ∧ x = t * y)
      (∃ t, unif t) ∧ ∀ t, unif t →
        ∀ (b : H v) (e_vec : Fin r → ℤ),
          (∀ i k, b.val.val i k = if i = k then t ^ (∑ j, w i j * e_vec j) else 0) →
          (χ (RestrictedProduct.mulSingle K v b)).val = ∏ i, ι (z v i).val ^ e_vec i)
    (v_star : PlaceF F) :
    ∃ (M_all : IntermediateField F (BF F)) (_ : FiniteDimensional F M_all) (_ : IsGalois F M_all)
      (μ_vec : Fin r → kˣ) (η_fin : Fin r → (BF F ≃ₐ[F] BF F) → kˣ)
      (z_ρ : (BF F ≃ₐ[F] BF F) → Fin r → kˣ) (ρ : (BF F ≃ₐ[F] BF F) → L_grp),
      L₀ ≤ M_all ∧
      (∀ j, η_fin j 1 = 1) ∧
      (∀ j, ∀ h₁ ∈ L₀.fixingSubgroup, ∀ h₂ ∈ L₀.fixingSubgroup, η_fin j (h₁ * h₂) = η_fin j h₁ * η_fin j h₂) ∧
      (∀ j, ∀ h ∈ M_all.fixingSubgroup, η_fin j h = 1) ∧
      let η : Fin r → (BF F ≃ₐ[F] BF F) → kˣ :=
        fun j g => (μ_vec j) ^ (-(weilDegTotal p F g)) * η_fin j g
      let c := shapiroCocycle L₀ a s_sec η
      (∀ g, (ρ g).val.val = TcV.T u (z_ρ g)) ∧
      (∀ g ∈ WeilDegree.weilSubgroup p F, ∀ μ, TcV.evalC (z_ρ g) μ = c g μ) ∧
      (ρ 1 = 1) ∧
      (∀ g ∈ WeilDegree.weilSubgroup p F, ∀ h ∈ WeilDegree.weilSubgroup p F,
        (ρ (g * h)).val.val = (ρ g).val.val * actMat τ g (ρ h).val.val) ∧
      (∀ a_w ∈ WeilDegree.weilSubgroup p F, ∀ j : Fin r,
        ContinuousOn (fun x => (z_ρ (x * a_w) j).val) (WeilDegree.gmSubgroup p F : Set (BF F ≃ₐ[F] BF F))) ∧
      (∀ v ∈ U, v ≠ v_star → ∀ s ∈ (V v).inertiaSubgroup F, ρ s.val = 1) ∧
      (∀ v ∈ U, v ≠ v_star → ∀ γ : (V v).decompositionSubgroup F,
        (∀ x : V v, (V v).valuation ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1) →
        ∀ μ : DualY r, (∀ x : Fin r → ℤ, μ (a γ.val x) = μ x) →
          c γ.val μ = ∏ i : Fin r, (z v i) ^ (μ (Pi.single i 1))) := by
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  let algL0 : Algebra (RatFunc (ZMod p)) L₀ :=
    ((algebraMap F L₀).comp (algebraMap (RatFunc (ZMod p)) F)).toAlgebra
  have hffL0 : @FunctionField (ZMod p) L₀ _ _ algL0 :=
    GL1ExistenceCFT.functionField_of_finiteDimensional p L₀
  let Φ_eq := MulEquiv.ofBijective Φ hΦ_bij
  let χ' : A' →* ℂˣ := χ.comp Φ_eq.symm.toMonoidHom
  -- Step 1: Extend `χ'` to `χ_L : Fin r → A_{L₀}ˣ →* ℂˣ` via `torus_char_extend_to_splitting_field`!
  obtain ⟨hUL_fin, χ_L, hχL_lc, hχL_prin, hχL_unram, hχL_unif⟩ :=
    torus_char_extend_to_splitting_field p r hF L₀ h₀ a haL V hV A' hA' H' hH' U hUc hunram_L₀
      v_star χ' hχ'_rat hχ'_open
  let U_L : Set (GlobalFunctionFieldPlace K₀ L₀) :=
    {w | ∃ v ∈ U, v ≠ v_star ∧ w.valSubring.comap (algebraMap F L₀) = v.val}
  -- Step 2: Build compatible prolongation `W_L₀` on `L₀` and apply `gl1_existence_cft` to each `χ_L j`!
  obtain ⟨W_L₀, hWL0, hWL0_compat⟩ := buildProlongation hF L₀ h₀ V hV
  have hcft_ex (j : Fin r) :=
    @gl1_existence_cft p l hp hl hp_ne_l L₀ k _ algL0 hffL0 _ _ _ _ ι K₀ _ _ _ h₀ d₀ hd₀_pos hd₀_card
      W_L₀ hWL0 U_L hUL_fin (χ_L j) (hχL_lc j) (hχL_prin j) (hχL_unram j)
  choose μ_vec M_j hMj_fd hMj_gal η_L_fin hηLj_fac hηLj_unram _ _ _ hηLj_frob using hcft_ex
  -- Step 3: Transport `M_j` and `η_L_fin j` to `BF F` via `eL := algClosureEquiv L₀`!
  let eL : AlgebraicClosure L₀ ≃ₐ[L₀] BF F := algClosureEquiv L₀
  let embAut : (AlgebraicClosure L₀ ≃ₐ[L₀] AlgebraicClosure L₀) →* (BF F ≃ₐ[F] BF F) :=
    { toFun := fun h => ((eL.symm.trans h).trans eL).restrictScalars F
      map_one' := by ext x; simp
      map_mul' := fun h₁ h₂ => by ext x; simp }
  have hemb_inj : Function.Injective embAut := fun h₁ h₂ heq => by
    ext x; simpa [embAut] using congrArg (fun f : BF F ≃ₐ[F] BF F => eL.symm (f (eL x))) heq
  have hemb_mem (h : AlgebraicClosure L₀ ≃ₐ[L₀] AlgebraicClosure L₀) : embAut h ∈ L₀.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]; intro x hx
    have h1 : eL.symm x = algebraMap L₀ (AlgebraicClosure L₀) ⟨x, hx⟩ :=
      eL.injective (by rw [eL.apply_symm_apply, eL.commutes]; rfl)
    change eL (h (eL.symm x)) = x; rw [h1, h.commutes, eL.commutes]; rfl
  have hemb_surj (g : BF F ≃ₐ[F] BF F) (hg : g ∈ L₀.fixingSubgroup) :
      ∃ h : AlgebraicClosure L₀ ≃ₐ[L₀] AlgebraicClosure L₀, embAut h = g := by
    let gL : BF F ≃ₐ[L₀] BF F :=
      { g.toRingEquiv with
        commutes' := fun y => (IntermediateField.mem_fixingSubgroup_iff L₀ g).mp hg y.val y.property }
    exact ⟨(eL.trans gL).trans eL.symm, by ext x; simp [embAut, gL]⟩
  let isoAut : (AlgebraicClosure L₀ ≃ₐ[L₀] AlgebraicClosure L₀) ≃* L₀.fixingSubgroup :=
    MulEquiv.ofBijective (embAut.codRestrict L₀.fixingSubgroup hemb_mem)
      ⟨fun a b h => hemb_inj (congrArg Subtype.val h),
       fun ⟨g, hg⟩ => let ⟨h, hh⟩ := hemb_surj g hg; ⟨h, Subtype.ext hh⟩⟩
  let η_fin : Fin r → (BF F ≃ₐ[F] BF F) → kˣ := fun j g =>
    if hg : g ∈ L₀.fixingSubgroup then η_L_fin j (isoAut.symm ⟨g, hg⟩) else 1
  -- Normal closure `M_all` containing `L₀` and all `M_j`!
  let M_img (j : Fin r) : IntermediateField F (BF F) :=
    IntermediateField.restrictScalars F ((M_j j).map eL.toAlgHom)
  let M_finSup : IntermediateField F (BF F) := Finset.univ.sup M_img
  let M_sup : IntermediateField F (BF F) := L₀ ⊔ M_finSup
  have hMsup_fd : FiniteDimensional F M_sup := by
    have hfin_sup : ∀ (T : Finset (Fin r)), FiniteDimensional F ↥(T.sup M_img : IntermediateField F (BF F)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => rw [Finset.sup_empty]; exact inferInstance
      | insert j T hj ih =>
        rw [Finset.sup_insert]
        have h1 : FiniteDimensional F (M_img j) := by
          have : FiniteDimensional L₀ ((M_j j).map eL.toAlgHom) :=
            Module.Finite.equiv ((M_j j).equivMap eL.toAlgHom).toLinearEquiv
          have : IsGalois L₀ ((M_j j).map eL.toAlgHom) := IsGalois.of_algEquiv ((M_j j).equivMap eL.toAlgHom)
          exact (restrictScalars_fd_sep L₀ ((M_j j).map eL.toAlgHom)).1
        exact IntermediateField.finiteDimensional_sup (M_img j) (T.sup M_img)
    have : FiniteDimensional F M_finSup := hfin_sup Finset.univ
    exact IntermediateField.finiteDimensional_sup L₀ M_finSup
  have hmem_sep : ∀ (M : IntermediateField F (BF F)) [Algebra.IsSeparable F M], M ≤ separableClosure F (BF F) := by
    intro M _ x hx
    have hP_sep : (minpoly F (⟨x, hx⟩ : M)).Separable := Algebra.IsSeparable.isSeparable F (⟨x, hx⟩ : M)
    have hP_eval : Polynomial.aeval x (minpoly F (⟨x, hx⟩ : M)) = 0 := by
      have h := congrArg M.val (minpoly.aeval F (⟨x, hx⟩ : M))
      rw [map_zero, ← Polynomial.aeval_algHom_apply] at h
      exact h
    exact mem_separableClosure_iff.mpr (hP_sep.of_dvd (minpoly.dvd F x hP_eval))
  have hsep_of_le : ∀ (M : IntermediateField F (BF F)), M ≤ separableClosure F (BF F) → Algebra.IsSeparable F M := by
    intro M hle
    refine ⟨fun x => ?_⟩
    have hP_sep : (minpoly F (x.val : BF F)).Separable := mem_separableClosure_iff.mp (hle x.property)
    have hP_eval : Polynomial.aeval x (minpoly F (x.val : BF F)) = 0 := by
      have h1 : M.val (Polynomial.aeval x (minpoly F (x.val : BF F))) = 0 := by
        rw [← Polynomial.aeval_algHom_apply]
        exact minpoly.aeval F (x.val : BF F)
      exact M.val.injective (h1.trans (map_zero _).symm)
    exact hP_sep.of_dvd (minpoly.dvd F x hP_eval)
  have hle_sep : M_sup ≤ separableClosure F (BF F) := by
    refine sup_le (hmem_sep L₀) (Finset.sup_le fun j _ => ?_)
    have : FiniteDimensional L₀ ((M_j j).map eL.toAlgHom) :=
      Module.Finite.equiv ((M_j j).equivMap eL.toAlgHom).toLinearEquiv
    have : IsGalois L₀ ((M_j j).map eL.toAlgHom) := IsGalois.of_algEquiv ((M_j j).equivMap eL.toAlgHom)
    have : Algebra.IsSeparable F (M_img j) := (restrictScalars_fd_sep L₀ ((M_j j).map eL.toAlgHom)).2
    exact hmem_sep (M_img j)
  have hMsup_sep : Algebra.IsSeparable F M_sup := hsep_of_le M_sup hle_sep
  let M_all : IntermediateField F (BF F) := IntermediateField.normalClosure F M_sup (BF F)
  have hMall_fd : FiniteDimensional F M_all := normalClosure.is_finiteDimensional F M_sup (BF F)
  have hMall_sep : Algebra.IsSeparable F M_all := by
    apply hsep_of_le M_all
    change (⨆ f : M_sup →ₐ[F] BF F, f.fieldRange) ≤ separableClosure F (BF F)
    rw [iSup_le_iff]
    intro f
    rintro _ ⟨x, rfl⟩
    have hP_sep : (minpoly F (x.val : BF F)).Separable := mem_separableClosure_iff.mp (hle_sep x.property)
    have hP_eval : Polynomial.aeval (f x) (minpoly F (x.val : BF F)) = 0 := by
      have h1 : Polynomial.aeval x (minpoly F (x.val : BF F)) = 0 := by
        have h2 : M_sup.val (Polynomial.aeval x (minpoly F (x.val : BF F))) = 0 := by
          rw [← Polynomial.aeval_algHom_apply]; exact minpoly.aeval F (x.val : BF F)
        exact M_sup.val.injective (h2.trans (map_zero _).symm)
      rw [Polynomial.aeval_algHom_apply, h1, map_zero]
    exact mem_separableClosure_iff.mpr (hP_sep.of_dvd (minpoly.dvd F (f x) hP_eval))
  have hMall_gal : IsGalois F M_all := ⟨⟩
  have hL0_le_Mall : L₀ ≤ M_all := (le_sup_left : L₀ ≤ M_sup).trans (IntermediateField.le_normalClosure M_sup)
  -- Verify `η_fin` properties!
  have hηfin_one (j : Fin r) : η_fin j 1 = 1 := by
    simp only [η_fin, L₀.fixingSubgroup.one_mem, ↓reduceDIte]
    have h1 : (⟨1, L₀.fixingSubgroup.one_mem⟩ : L₀.fixingSubgroup) = 1 := rfl
    rw [h1, map_one, map_one]
  have hηfin_mul (j : Fin r) (h₁ : BF F ≃ₐ[F] BF F) (hh₁ : h₁ ∈ L₀.fixingSubgroup)
      (h₂ : BF F ≃ₐ[F] BF F) (hh₂ : h₂ ∈ L₀.fixingSubgroup) :
      η_fin j (h₁ * h₂) = η_fin j h₁ * η_fin j h₂ := by
    have hh12 := L₀.fixingSubgroup.mul_mem hh₁ hh₂
    simp only [η_fin, hh₁, hh₂, hh12, ↓reduceDIte]
    have h1 : (⟨h₁ * h₂, hh12⟩ : L₀.fixingSubgroup) = ⟨h₁, hh₁⟩ * ⟨h₂, hh₂⟩ := rfl
    rw [h1, map_mul, map_mul]
  have hηfin_fac (j : Fin r) (h : BF F ≃ₐ[F] BF F) (hh : h ∈ M_all.fixingSubgroup) : η_fin j h = 1 := by
    have hhL : h ∈ L₀.fixingSubgroup := IntermediateField.fixingSubgroup_antitone hL0_le_Mall hh
    simp only [η_fin, hhL, ↓reduceDIte]
    apply hηLj_fac j
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hx_Mall : eL x ∈ M_all :=
      IntermediateField.le_normalClosure M_sup ((le_sup_right : M_finSup ≤ M_sup)
        (Finset.le_sup (f := M_img) (Finset.mem_univ j) ⟨x, hx, rfl⟩))
    have hfix := (IntermediateField.mem_fixingSubgroup_iff M_all h).mp hh (eL x) hx_Mall
    have heq : embAut (isoAut.symm ⟨h, hhL⟩) = h := congrArg Subtype.val (isoAut.apply_symm_apply ⟨h, hhL⟩)
    rw [← heq] at hfix
    change eL (isoAut.symm ⟨h, hhL⟩ (eL.symm (eL x))) = eL x at hfix
    rw [eL.symm_apply_apply] at hfix
    exact eL.injective hfix
  let η : Fin r → (BF F ≃ₐ[F] BF F) → kˣ := fun j g => (μ_vec j) ^ (-(weilDegTotal p F g)) * η_fin j g
  let c := shapiroCocycle L₀ a s_sec η
  have hη_one (j : Fin r) : η j 1 = 1 := by
    change (μ_vec j) ^ (-(weilDegTotal p F 1)) * η_fin j 1 = 1
    rw [weilDegTotal_one p F, neg_zero, zpow_zero, hηfin_one j, mul_one]
  have hη_mul (j : Fin r) (h₁ : BF F ≃ₐ[F] BF F) (hh₁ : h₁ ∈ WeilDegree.weilSubgroup p F)
      (h₂ : BF F ≃ₐ[F] BF F) (hh₂ : h₂ ∈ WeilDegree.weilSubgroup p F)
      (hL₁ : h₁ ∈ L₀.fixingSubgroup) (hL₂ : h₂ ∈ L₀.fixingSubgroup) :
      η j (h₁ * h₂) = η j h₁ * η j h₂ := by
    dsimp only [η]
    rw [weilDegTotal_mul p F hh₁ hh₂, neg_add, zpow_add, hηfin_mul j h₁ hL₁ h₂ hL₂]; ac_rfl
  obtain ⟨z_ρ, ρ, hρ_val, hρ_eval, hρ_one, hρ_mul⟩ :=
    matrix_cocycle_of_lattice hL_mod hcompat c
      (fun g _ μ ν => shapiroCocycle_add L₀ a s_sec η g μ ν)
      (shapiroCocycle_one L₀ a s_sec η hη_one)
      (fun g hg h hh μ => shapiroCocycle_mul L₀ a haL s_sec hs hsW η hη_mul hg hh μ)
  have hdeg_L0 (h : BF F ≃ₐ[F] BF F) (hhL : h ∈ L₀.fixingSubgroup) (hhW : h ∈ WeilDegree.weilSubgroup p F) :
      weilDegTotal p L₀ (isoAut.symm ⟨h, hhL⟩) = weilDegTotal p F h := by
    have hemb : embAut (isoAut.symm ⟨h, hhL⟩) = h := congrArg Subtype.val (isoAut.apply_symm_apply ⟨h, hhL⟩)
    have hact (x : AlgebraicClosure L₀) : eL (isoAut.symm ⟨h, hhL⟩ x) = h (eL x) := by
      have h1 := congrArg (fun f : BF F ≃ₐ[F] BF F => f (eL x)) hemb
      simpa [embAut] using h1
    have hact_inv (x : AlgebraicClosure L₀) : eL ((isoAut.symm ⟨h, hhL⟩)⁻¹ x) = h⁻¹ (eL x) := by
      apply h.injective
      rw [← hact]
      change eL ((isoAut.symm ⟨h, hhL⟩) ((isoAut.symm ⟨h, hhL⟩).symm x)) = h (h.symm (eL x))
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rcases hhW with ⟨d, hd_pos | hd_neg⟩
    · rw [weilDegTotal_of_frob p F d hd_pos]
      apply weilDegTotal_of_frob p L₀ d
      intro x ⟨r, hr, hxr⟩
      apply eL.injective
      rw [hact x, map_pow]
      exact hd_pos (eL x) ⟨r, hr, by rw [← map_pow, hxr]⟩
    · rw [weilDegTotal_of_inv_frob p F d hd_neg]
      apply weilDegTotal_of_inv_frob p L₀ d
      intro x ⟨r, hr, hxr⟩
      apply eL.injective
      rw [hact_inv x, map_pow]
      exact hd_neg (eL x) ⟨r, hr, by rw [← map_pow, hxr]⟩
  refine ⟨M_all, hMall_fd, hMall_gal, μ_vec, η_fin, z_ρ, ρ, hL0_le_Mall, hηfin_one, hηfin_mul, hηfin_fac,
    hρ_val, hρ_eval, hρ_one, hρ_mul, ?_, ?_, ?_⟩
  · intro a_w haW j
    apply ContinuousOn.congr (f := fun x => (c (x * a_w) (TcV.dual (Pi.single j 1))).val)
    · intro x hx
      rw [ContinuousWithinAt]
      apply tendsto_nhds_of_eventually_eq
      have hopen : IsOpen ((fun y : BF F ≃ₐ[F] BF F => y * x⁻¹) ⁻¹' (M_all.fixingSubgroup : Set (BF F ≃ₐ[F] BF F))) :=
        M_all.fixingSubgroup_isOpen.preimage (continuous_id.mul continuous_const)
      have hmem : (fun y : BF F ≃ₐ[F] BF F => y * x⁻¹) ⁻¹' (M_all.fixingSubgroup : Set (BF F ≃ₐ[F] BF F)) ∈
          𝓝[(WeilDegree.gmSubgroup p F : Set (BF F ≃ₐ[F] BF F))] x :=
        nhdsWithin_le_nhds (hopen.mem_nhds (by simp))
      filter_upwards [hmem, self_mem_nhdsWithin] with y hyM hyG
      congr 1
      have hyx_G : y * x⁻¹ ∈ WeilDegree.gmSubgroup p F :=
        (WeilDegree.gmSubgroup p F).mul_mem hyG ((WeilDegree.gmSubgroup p F).inv_mem hx)
      have hyx_W : y * x⁻¹ ∈ WeilDegree.weilSubgroup p F := WeilDegree.gm_le_weil p F hyx_G
      have hxa_W : x * a_w ∈ WeilDegree.weilSubgroup p F :=
        (WeilDegree.weilSubgroup p F).mul_mem (WeilDegree.gm_le_weil p F hx) haW
      have hsplit : y * a_w = (y * x⁻¹) * (x * a_w) := by group
      dsimp only [c]
      rw [hsplit, shapiroCocycle_mul L₀ a haL s_sec hs hsW η hη_mul hyx_W hxa_W]
      have hyx_L0 : y * x⁻¹ ∈ L₀.fixingSubgroup := IntermediateField.fixingSubgroup_antitone hL0_le_Mall hyM
      rw [haL _ hyx_L0]
      have hpull1 : TcV.pull (1 : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ)) (TcV.dual (Pi.single j 1)) = TcV.dual (Pi.single j 1) := by
        ext z; rfl
      rw [hpull1]
      have hc1 : shapiroCocycle L₀ a s_sec η (y * x⁻¹) (TcV.dual (Pi.single j 1)) = 1 := by
        apply shapiroCocycle_fixing L₀ a s_sec η hyx_L0
        intro δ i
        let t_F := (s_sec δ)⁻¹ * (y * x⁻¹) * s_sec δ
        have ht_M : t_F ∈ M_all.fixingSubgroup := by
          rw [IntermediateField.mem_fixingSubgroup_iff]; intro z hz
          have hsz : s_sec δ z ∈ M_all :=
            (IntermediateField.normal_iff_forall_map_le.mp (inferInstance : Normal F M_all) (s_sec δ).toAlgHom) ⟨z, hz, rfl⟩
          change (s_sec δ).symm ((y * x⁻¹) (s_sec δ z)) = z
          rw [(IntermediateField.mem_fixingSubgroup_iff M_all _).mp hyM _ hsz, AlgEquiv.symm_apply_apply]
        have ht_deg : weilDegTotal p F t_F = 0 := by
          simp only [t_F]
          rw [weilDegTotal_mul p F ((WeilDegree.weilSubgroup p F).mul_mem ((WeilDegree.weilSubgroup p F).inv_mem (hsW δ)) hyx_W) (hsW δ),
            weilDegTotal_mul p F ((WeilDegree.weilSubgroup p F).inv_mem (hsW δ)) hyx_W,
            weilDegTotal_inv p F (hsW δ), weilDegTotal_eq_zero_of_gm p F hyx_G]; omega
        change (μ_vec i) ^ (-(weilDegTotal p F t_F)) * η_fin i t_F = 1
        rw [ht_deg, neg_zero, zpow_zero, hηfin_fac i t_F ht_M, mul_one]
      rw [hc1, one_mul]
    · intro x hx
      have hxaW : x * a_w ∈ WeilDegree.weilSubgroup p F :=
        (WeilDegree.weilSubgroup p F).mul_mem (WeilDegree.gm_le_weil p F hx) haW
      apply congrArg Units.val
      have h := hρ_eval (x * a_w) hxaW (TcV.dual (Pi.single j 1))
      rw [TcV.evalC_dual] at h
      have hp : TcV.ev (z_ρ (x * a_w)) (Pi.single j 1) = z_ρ (x * a_w) j := by
        simp only [TcV.ev]
        rw [Finset.prod_eq_single j (fun i _ hij => by simp [Pi.single_eq_of_ne hij])
          (fun h0 => (h0 (Finset.mem_univ _)).elim), Pi.single_eq_same, zpow_one]
      exact hp.symm.trans h
  · intro v hvU hvne s hs_inert
    have hsL : s.val ∈ L₀.fixingSubgroup := hunram_L₀ v hvU s hs_inert
    have hs_geom : s.val ∈ WeilDegree.gmSubgroup p F := by
      intro x ⟨r, hr_pos, hxr⟩
      have hxV : x ∈ V v := by
        by_cases hx0 : x = 0
        · rw [hx0]; exact (V v).zero_mem
        · have h1 : (V v).valuation x ^ (p ^ r) = (V v).valuation x := by rw [← map_pow, hxr]
          have hle : (V v).valuation x ≤ 1 := by
            by_contra hgt; push Not at hgt
            exact (lt_self_pow₀ hgt (one_lt_pow₀ hp.out.one_lt hr_pos.ne')).ne' h1
          exact ((V v).valuation_le_one_iff x).mp hle
      have hres : IsLocalRing.residue (V v) ⟨s.val x, (s • (⟨x, hxV⟩ : V v)).property⟩ =
          IsLocalRing.residue (V v) ⟨x, hxV⟩ := by
        have hker : MulSemiringAction.toRingAut ((V v).decompositionSubgroup F) (IsLocalRing.ResidueField (V v)) s = 1 := hs_inert
        exact congrArg (fun f => f (IsLocalRing.residue (V v) ⟨x, hxV⟩)) hker
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, (V v).valuation_lt_one_iff] at hres
      have : CharP (BF F) p := CharP.of_ringHom_of_ne_zero (algebraMap F (BF F)) p hp.out.ne_zero
      have : ExpChar (BF F) p := ExpChar.prime hp.out
      have hpow : (s.val x - x) ^ (p ^ r) = s.val x - x := by
        rw [sub_pow_char_pow (R := BF F) (p := p) _ _ r, ← map_pow, hxr]
      by_contra hne
      have hne0 : s.val x - x ≠ 0 := sub_ne_zero.mpr hne
      have hpos : 0 < (V v).valuation (s.val x - x) := zero_lt_iff.mpr ((map_ne_zero _).mpr hne0)
      have hvpow : (V v).valuation (s.val x - x) ^ (p ^ r) = (V v).valuation (s.val x - x) := by rw [← map_pow, hpow]
      exact (pow_lt_self_of_lt_one₀ hpos hres (one_lt_pow₀ hp.out.one_lt hr_pos.ne')).ne hvpow
    have hsW_elt : s.val ∈ WeilDegree.weilSubgroup p F := WeilDegree.gm_le_weil p F hs_geom
    apply (TcV.all_one hL_mod.2.2.2.1 (hρ_val s.val)).mp
    intro μ
    rw [hρ_eval s.val hsW_elt μ]
    apply shapiroCocycle_fixing L₀ a s_sec η hsL
    intro δ j
    let t_F := (s_sec δ)⁻¹ * s.val * s_sec δ
    have htF_geom : t_F ∈ WeilDegree.gmSubgroup p F := by
      have htF_W : t_F ∈ WeilDegree.weilSubgroup p F :=
        (WeilDegree.weilSubgroup p F).mul_mem ((WeilDegree.weilSubgroup p F).mul_mem ((WeilDegree.weilSubgroup p F).inv_mem (hsW δ)) hsW_elt) (hsW δ)
      have hdeg0 : weilDegTotal p F t_F = 0 := by
        simp only [t_F]
        rw [weilDegTotal_mul p F ((WeilDegree.weilSubgroup p F).mul_mem ((WeilDegree.weilSubgroup p F).inv_mem (hsW δ)) hsW_elt) (hsW δ),
          weilDegTotal_mul p F ((WeilDegree.weilSubgroup p F).inv_mem (hsW δ)) hsW_elt,
          weilDegTotal_inv p F (hsW δ), weilDegTotal_eq_zero_of_gm p F hs_geom]; omega
      exact mem_gmSubgroup_of_weilDegTotal_eq_zero p F htF_W hdeg0
    have htF_L0 : t_F ∈ L₀.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]; intro x hx
      have hgx : s_sec δ x ∈ L₀ := (IntermediateField.normal_iff_forall_map_le.mp (inferInstance : Normal F L₀) (s_sec δ).toAlgHom) ⟨x, hx, rfl⟩
      change (s_sec δ).symm (s.val (s_sec δ x)) = x
      rw [(IntermediateField.mem_fixingSubgroup_iff L₀ s.val).mp hsL _ hgx, AlgEquiv.symm_apply_apply]
    change (μ_vec j) ^ (-(weilDegTotal p F t_F)) * η_fin j t_F = 1
    rw [weilDegTotal_eq_zero_of_gm p F htF_geom, neg_zero, zpow_zero, one_mul]
    simp only [η_fin, htF_L0, ↓reduceDIte]
    -- Show `isoAut.symm ⟨t_F, htF_L0⟩` is `Aut L₀`-conjugate to an element of `(W_L₀ (placeEquiv h₀ w_δ)).inertiaSubgroup L₀`!
    -- Even simpler: `w_δ := placeAbove h₀ v (V v) (hV v) δ ∈ U_L`, and `W_L₀ w_δ = (V v).comap (γ_lift ∘ eL)`!
    let w_δ := placeAbove h₀ v (V v) (hV v) δ
    have hwδ_UL : w_δ ∈ U_L := ⟨v, hvU, hvne, placeAbove_comap h₀ v (V v) (hV v) δ⟩
    obtain ⟨γ_lift, hγ_lift⟩ := hWL0_compat w_δ
    have hvb : placeEquiv hF (placeBelow hF h₀ w_δ) = v := Subtype.ext (placeAbove_comap h₀ v (V v) (hV v) δ)
    rw [hvb] at hγ_lift
    -- `γ_lift⁻¹ * s * γ_lift` lies in `inertiaSubgroup` of `W_L₀ w_δ`, AND is `Aut L₀`-conjugate to `t_F`!
    -- Wait: `γ_lift` and `s_sec δ` might differ by `d ∈ dGal` (since `placeAbove γ_lift = w_δ = placeAbove δ`),
    -- so `γ_lift * (s_sec δ)⁻¹` restricts to `d ∈ dGal`, lift to `d_lift ∈ (V v).decompositionSubgroup F`,
    -- then `d_lift⁻¹ * s * d_lift` is STILL in `(V v).inertiaSubgroup F` (inertia is NORMAL in decomposition!)!
    -- And `σ_F := γ_lift⁻¹ * d_lift * s_sec δ ∈ L₀.fixingSubgroup`, so `σ_L := isoAut.symm ⟨σ_F, _⟩`
    -- conjugates `isoAut.symm ⟨t_F, _⟩` to `isoAut.symm ⟨γ_lift⁻¹ * (d_lift * s * d_lift⁻¹) * γ_lift, _⟩ ∈ inertia(W_L₀ w_δ)`!
    -- Since `kˣ` is COMMUTATIVE, `η_L_fin j` is invariant under `Aut L₀`-conjugation ⇒ `= 1` by `hηLj_unram`!!
    have hd_mem : γ_lift.restrictNormal L₀ * δ⁻¹ ∈ TorD.dGal L₀ (V v) := by
      rw [← placeAbove_eq_one_iff p h₀ v (V v) (hV v)]
      have hw_γ : w_δ = placeAbove h₀ v (V v) (hV v) (γ_lift.restrictNormal L₀) := by
        apply GlobalFunctionFieldPlace.ext_valSubring
        have h1 := hWL0 (placeEquiv h₀ w_δ)
        rw [hγ_lift] at h1
        change w_δ.valSubring = (V v).comap (L₀.val.toRingHom.comp (γ_lift.restrictNormal L₀).toRingHom)
        rw [show w_δ.valSubring = (placeEquiv h₀ w_δ).val from rfl, ← h1]
        ext x
        change γ_lift (eL (algebraMap L₀ (AlgebraicClosure L₀) x)) ∈ V v ↔ (γ_lift.restrictNormal L₀ x : BF F) ∈ V v
        rw [eL.commutes, AlgEquiv.restrictNormal_apply]; rfl
      have h2 := congrArg (placePullback h₀ δ⁻¹) hw_γ.symm
      dsimp only [w_δ] at h2
      rw [← placePullback_placeAbove h₀ v (V v) (hV v) (γ_lift.restrictNormal L₀),
        ← placePullback_placeAbove h₀ v (V v) (hV v) δ,
        ← placePullback_mul, ← placePullback_mul, mul_inv_cancel,
        placePullback_placeAbove, placePullback_placeAbove] at h2
      exact h2
    obtain ⟨d_lift, hd_dec, hd_res⟩ := hd_mem
    let σ_F : BF F ≃ₐ[F] BF F := γ_lift⁻¹ * d_lift * s_sec δ
    have hσ_fix : σ_F ∈ L₀.fixingSubgroup := by
      rw [← L₀.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_mul, map_inv, hd_res, hs δ]
      change (γ_lift.restrictNormal L₀)⁻¹ * (γ_lift.restrictNormal L₀ * δ⁻¹) * δ = 1; group
    let σ_L := isoAut.symm ⟨σ_F, hσ_fix⟩
    -- `s' := d_lift * s * d_lift⁻¹ ∈ (V v).inertiaSubgroup F`!
    let s'_dec : (V v).decompositionSubgroup F := ⟨d_lift, hd_dec⟩ * s * ⟨d_lift, hd_dec⟩⁻¹
    have hs'_inert : s'_dec ∈ (V v).inertiaSubgroup F := by
      rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker]
      simp only [s'_dec, map_mul, map_inv, show MulSemiringAction.toRingAut _ _ s = 1 from hs_inert, mul_one, mul_inv_cancel]
    let u_F : BF F ≃ₐ[F] BF F := γ_lift⁻¹ * s'_dec.val * γ_lift
    have huF_fix : u_F ∈ L₀.fixingSubgroup := by
      have heq : u_F = σ_F * t_F * σ_F⁻¹ := by simp [u_F, σ_F, t_F, s'_dec, mul_assoc]
      rw [heq]; exact L₀.fixingSubgroup.mul_mem (L₀.fixingSubgroup.mul_mem hσ_fix htF_L0) (L₀.fixingSubgroup.inv_mem hσ_fix)
    have hconj_L : isoAut.symm ⟨u_F, huF_fix⟩ = σ_L * isoAut.symm ⟨t_F, htF_L0⟩ * σ_L⁻¹ := by
      apply isoAut.injective
      rw [isoAut.apply_symm_apply, map_mul, map_mul, map_inv, isoAut.apply_symm_apply, isoAut.apply_symm_apply]
      apply Subtype.ext; simp [u_F, σ_F, t_F, s'_dec, mul_assoc]
    have huL_inert : ∃ hd : isoAut.symm ⟨u_F, huF_fix⟩ ∈ (W_L₀ (placeEquiv h₀ w_δ)).decompositionSubgroup L₀,
        (⟨isoAut.symm ⟨u_F, huF_fix⟩, hd⟩ : (W_L₀ (placeEquiv h₀ w_δ)).decompositionSubgroup L₀) ∈
          (W_L₀ (placeEquiv h₀ w_δ)).inertiaSubgroup L₀ := by
      let ψ_ring : AlgebraicClosure L₀ ≃+* BF F := eL.toRingEquiv.trans γ_lift.toRingEquiv
      have hu_emb : embAut (isoAut.symm ⟨u_F, huF_fix⟩) = u_F :=
        congrArg Subtype.val (isoAut.apply_symm_apply ⟨u_F, huF_fix⟩)
      have hu_apply (y : AlgebraicClosure L₀) : ψ_ring (isoAut.symm ⟨u_F, huF_fix⟩ y) = s'_dec.val (ψ_ring y) := by
        have h1 := congrArg (fun f : BF F ≃ₐ[F] BF F => γ_lift (f (eL y))) hu_emb
        simpa [embAut, u_F, ψ_ring] using h1
      have hd : isoAut.symm ⟨u_F, huF_fix⟩ ∈ (W_L₀ (placeEquiv h₀ w_δ)).decompositionSubgroup L₀ := by
        apply TorD.preservesVal; intro y hy
        have hyV : ψ_ring y ∈ V v := (SetLike.ext_iff.mp hγ_lift y).mp hy
        refine (SetLike.ext_iff.mp hγ_lift _).mpr ?_
        change ψ_ring (isoAut.symm ⟨u_F, huF_fix⟩ y) ∈ V v
        rw [hu_apply]
        exact (s'_dec • (⟨ψ_ring y, hyV⟩ : V v)).property
      refine ⟨hd, ?_⟩
      rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker]
      ext r; obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective r
      change IsLocalRing.residue _ ⟨isoAut.symm ⟨u_F, huF_fix⟩ y.val, _⟩ = IsLocalRing.residue _ y
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, (W_L₀ (placeEquiv h₀ w_δ)).valuation_lt_one_iff]
      have hyV : ψ_ring y.val ∈ V v := (SetLike.ext_iff.mp hγ_lift y.val).mp y.property
      have hs'_res : IsLocalRing.residue (V v) ⟨s'_dec.val (ψ_ring y.val), (s'_dec • (⟨ψ_ring y.val, hyV⟩ : V v)).property⟩ =
          IsLocalRing.residue (V v) ⟨ψ_ring y.val, hyV⟩ := by
        have hker : MulSemiringAction.toRingAut ((V v).decompositionSubgroup F) (IsLocalRing.ResidueField (V v)) s'_dec = 1 := hs'_inert
        exact congrArg (fun f => f (IsLocalRing.residue (V v) ⟨ψ_ring y.val, hyV⟩)) hker
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, (V v).valuation_lt_one_iff] at hs'_res
      change (W_L₀ (placeEquiv h₀ w_δ)).valuation (isoAut.symm ⟨u_F, huF_fix⟩ y.val - y.val) < 1
      by_cases h0 : isoAut.symm ⟨u_F, huF_fix⟩ y.val - y.val = 0
      · rw [h0, map_zero]; exact zero_lt_one
      · have hψ0 : ψ_ring (isoAut.symm ⟨u_F, huF_fix⟩ y.val - y.val) ≠ 0 := (map_ne_zero ψ_ring).mpr h0
        have hnotV : (ψ_ring (isoAut.symm ⟨u_F, huF_fix⟩ y.val - y.val))⁻¹ ∉ V v := fun hm =>
          not_lt_of_ge (((V v).valuation_le_one_iff _).mpr hm) (by
            rw [map_inv₀, map_sub, hu_apply]
            exact (one_lt_inv₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (by rwa [map_sub, hu_apply] at hψ0)))).mpr hs'_res)
        have hnotW : (isoAut.symm ⟨u_F, huF_fix⟩ y.val - y.val)⁻¹ ∉ W_L₀ (placeEquiv h₀ w_δ) := fun hm =>
          hnotV (by have h1 : ψ_ring _⁻¹ ∈ V v := (SetLike.ext_iff.mp hγ_lift _).mp hm; rwa [map_inv₀] at h1)
        exact (W_L₀ (placeEquiv h₀ w_δ)).mem_nonunits_iff.mp
          ((W_L₀ (placeEquiv h₀ w_δ)).mem_nonunits_iff_or.mpr (Or.inr hnotW))
    obtain ⟨hd, hinert⟩ := huL_inert
    have h1 := hηLj_unram j w_δ hwδ_UL ⟨isoAut.symm ⟨u_F, huF_fix⟩, hd⟩ hinert
    change η_L_fin j (isoAut.symm ⟨u_F, huF_fix⟩) = 1 at h1
    rw [hconj_L, map_mul, map_mul, map_inv, mul_comm (η_L_fin j σ_L), mul_assoc, mul_inv_cancel, mul_one] at h1
    exact h1
  · -- Frobenius matching on `U \ {v_star}`!
    intro v hvU hvne γ hγ μ hμ
    -- Build coset representatives `reps` of `TorD.dGal L₀ (V v) \ (L₀ ≃ₐ[F] L₀)`!
    let r₀ : (BF F ≃ₐ[F] BF F) →* (L₀ ≃ₐ[F] L₀) := AlgEquiv.restrictNormalHom L₀
    -- By `unramified_decomp_info`, `TorD.dGal L₀ (V v) = Subgroup.zpowers (r₀ γ.val)`!
    obtain ⟨_, hdgal_gen, _⟩ := unramified_decomp_info p h₀ v (V v) (hV v) (hunram_L₀ v hvU) γ hγ
    have hdgal_eq_zpow : TorD.dGal L₀ (V v) = Subgroup.zpowers (r₀ γ.val) := by
      apply le_antisymm
      · intro δ hδ; obtain ⟨k, rfl⟩ := hdgal_gen δ hδ; exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
      · rw [Subgroup.zpowers_le]; exact ⟨γ.val, γ.property, rfl⟩
    let D_sub := TorD.dGal L₀ (V v)
    let reps_set : Finset (L₀ ≃ₐ[F] L₀) :=
      Finset.univ.image (fun q : (L₀ ≃ₐ[F] L₀) ⧸ D_sub => (Quotient.out q)⁻¹)
    have hreps_cov : ∀ δ : L₀ ≃ₐ[F] L₀, ∃ δ₀ ∈ reps_set, ∃ g_d : D_sub, δ = g_d.val * δ₀ := by
      intro δ
      let q : (L₀ ≃ₐ[F] L₀) ⧸ D_sub := QuotientGroup.mk δ⁻¹
      let δ₀ := (Quotient.out q)⁻¹
      have hδ0_mem : δ₀ ∈ reps_set := Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
      have hsame : QuotientGroup.mk (Quotient.out q) = QuotientGroup.mk δ⁻¹ := Quotient.out_eq q
      have hmem : (Quotient.out q)⁻¹ * δ⁻¹ ∈ D_sub := (QuotientGroup.eq).mp hsame
      have hmem' : δ * (Quotient.out q) ∈ D_sub := by simpa using D_sub.inv_mem hmem
      exact ⟨δ₀, hδ0_mem, ⟨δ * Quotient.out q, hmem'⟩, by simp [δ₀]⟩
    have hreps_disj : ∀ δ₁ ∈ reps_set, ∀ δ₂ ∈ reps_set, ∀ g₁ g₂ : D_sub,
        g₁.val * δ₁ = g₂.val * δ₂ → δ₁ = δ₂ ∧ g₁ = g₂ := by
      intro δ₁ h₁ δ₂ h₂ g₁ g₂ heq
      obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp h₂
      have hrel : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ D_sub := by
        have h1 : (Quotient.out q₁)⁻¹ * Quotient.out q₂ = g₁.val⁻¹ * g₂.val := by
          apply mul_left_cancel (a := g₁.val); rw [← mul_assoc, heq]; group
        rw [h1]; exact D_sub.mul_mem (D_sub.inv_mem g₁.property) g₂.property
      have hqeq : q₁ = q₂ := by
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact (QuotientGroup.eq).mpr hrel
      subst hqeq
      exact ⟨rfl, Subtype.ext (mul_right_cancel heq)⟩
    have hreps_disj_fin : ∀ δ₁ ∈ reps_set, ∀ δ₂ ∈ reps_set,
        ∀ i₁ i₂ : Fin (orderOf (r₀ γ.val)),
        (r₀ γ.val) ^ i₁.val * δ₁ = (r₀ γ.val) ^ i₂.val * δ₂ → δ₁ = δ₂ ∧ i₁ = i₂ := by
      intro δ₁ h₁ δ₂ h₂ i₁ i₂ heq
      have hg₁ : (r₀ γ.val) ^ i₁.val ∈ D_sub := by
        change (r₀ γ.val) ^ i₁.val ∈ TorD.dGal L₀ (V v)
        rw [hdgal_eq_zpow]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
      have hg₂ : (r₀ γ.val) ^ i₂.val ∈ D_sub := by
        change (r₀ γ.val) ^ i₂.val ∈ TorD.dGal L₀ (V v)
        rw [hdgal_eq_zpow]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
      obtain ⟨rfl, hgeq⟩ := hreps_disj δ₁ h₁ δ₂ h₂ ⟨_, hg₁⟩ ⟨_, hg₂⟩ heq
      have hpow_eq : (r₀ γ.val) ^ i₁.val = (r₀ γ.val) ^ i₂.val := congrArg Subtype.val hgeq
      have hmod := pow_eq_pow_iff_modEq.mp hpow_eq
      rw [Nat.ModEq, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hmod
      exact ⟨rfl, Fin.ext hmod⟩
    have hreps_cov_fin : ∀ δ : L₀ ≃ₐ[F] L₀, ∃ δ₀ ∈ reps_set,
        ∃ i : Fin (orderOf (r₀ γ.val)), δ = (r₀ γ.val) ^ i.val * δ₀ := by
      intro δ
      obtain ⟨δ₀, hδ₀, g_d, rfl⟩ := hreps_cov δ
      have hgd_zpow : g_d.val ∈ Subgroup.zpowers (r₀ γ.val) := hdgal_eq_zpow ▸ g_d.property
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hgd_zpow
      let i_val := (k % (orderOf (r₀ γ.val) : ℤ)).toNat
      have hi_lt : i_val < orderOf (r₀ γ.val) := by
        have hpos : (0 : ℤ) < orderOf (r₀ γ.val) := Int.natCast_pos.mpr (orderOf_pos _)
        have h1 := Int.emod_nonneg k hpos.ne'
        have h2 := Int.emod_lt_of_pos k hpos
        omega
      refine ⟨δ₀, hδ₀, ⟨i_val, hi_lt⟩, ?_⟩
      congr 1
      rw [← hk, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.mpr (orderOf_pos _).ne')),
        zpow_mod_orderOf]
    -- Show `γ.val ∈ WeilDegree.weilSubgroup p F`!
    have hγW : γ.val ∈ WeilDegree.weilSubgroup p F := by
      have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
      obtain ⟨n_v, _, hnv_sz, _, _, _⟩ := hcheb.1 v
      refine ⟨n_v, Or.inr fun x ⟨r, hr, hxr⟩ => ?_⟩
      have hxV : x ∈ V v := by
        by_cases hx0 : x = 0
        · rw [hx0]; exact (V v).zero_mem
        · have h1 : (V v).valuation x ^ (p ^ r) = (V v).valuation x := by rw [← map_pow, hxr]
          have hle : (V v).valuation x ≤ 1 := by
            by_contra hgt; push Not at hgt
            exact (lt_self_pow₀ hgt (one_lt_pow₀ hp.out.one_lt hr.ne')).ne' h1
          exact ((V v).valuation_le_one_iff x).mp hle
      have hlt := hγ ⟨x, hxV⟩
      dsimp only at hnv_sz
      rw [hnv_sz, Nat.card_zmod] at hlt
      have : CharP (BF F) p := CharP.of_ringHom_of_ne_zero (algebraMap F (BF F)) p hp.out.ne_zero
      have : ExpChar (BF F) p := ExpChar.prime hp.out
      have hpow : ((γ⁻¹).val x - x ^ (p ^ n_v)) ^ (p ^ r) = (γ⁻¹).val x - x ^ (p ^ n_v) := by
        rw [sub_pow_char_pow (R := BF F) (p := p) _ _ r, ← map_pow, hxr,
          ← pow_mul, mul_comm (p ^ n_v), pow_mul, hxr]
      by_contra hne_x
      have hne0 : (γ⁻¹).val x - x ^ (p ^ n_v) ≠ 0 := sub_ne_zero.mpr hne_x
      have hpos : 0 < (V v).valuation ((γ⁻¹).val x - x ^ (p ^ n_v)) := zero_lt_iff.mpr ((map_ne_zero _).mpr hne0)
      exact (pow_lt_self_of_lt_one₀ hpos hlt (one_lt_pow₀ hp.out.one_lt hr.ne')).ne (by rw [← map_pow, hpow])
    -- Apply `shapiroCocycle_orbit_prod`!
    have horb := shapiroCocycle_orbit_prod L₀ a haL s_sec hs hsW η hη_one hη_mul hγW hμ reps_set hreps_disj_fin hreps_cov_fin
    -- Apply `hz_upper` + `hpolar` + `hχL_unif` + `frob_pow_eval_eq_of_descent`!
    obtain ⟨⟨t, ht_base, ht0, ht_unif_ov⟩, hupper_v⟩ := hz_upper v hvU
    have ht_unif : ∀ y ∈ closure (Set.range fun x : F => incV (V v) (algebraMap F (BF F) x)),
        Valued.v (R := Ev (V v)) y < 1 ↔
          ∃ b ∈ closure (Set.range fun x : F => incV (V v) (algebraMap F (BF F) x)),
            Valued.v (R := Ev (V v)) b ≤ 1 ∧ y = t * b := by
      intro y hy
      have h1 := ht_unif_ov y hy
      change Valued.v (R := Ev (V v)) y < 1 ↔
        ∃ b ∈ closure (Set.range fun x : F => incV (V v) (algebraMap F (BF F) x)), b ∈ Ov (V v) ∧ y = t * b
      rw [← h1]
      constructor
      · intro hlt
        refine ⟨hlt.le, ?_⟩
        by_cases hy0 : y = 0
        · exact Or.inl hy0
        · right; intro hinv
          have hle : Valued.v (R := Ev (V v)) y⁻¹ ≤ 1 := hinv
          rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hy0))] at hle
          exact not_lt_of_ge hle hlt
      · rintro ⟨hle, hy0 | hinv⟩
        · rw [hy0, map_zero]; exact zero_lt_one
        · have hgt : 1 < Valued.v (R := Ev (V v)) y⁻¹ := lt_of_not_ge hinv
          have hy0 : y ≠ 0 := fun h0 => by rw [h0, inv_zero, map_zero] at hgt; exact not_lt_of_ge zero_le hgt
          rw [map_inv₀] at hgt
          exact (one_lt_inv₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hy0))).mp hgt
    -- Construct `b : H v` with `(e v b m).val = t ^ (μ m)` via `he_surj`!
    have hμ_D : ∀ (δ : (V v).decompositionSubgroup F) (m : Fin r → ℤ), μ (a δ.val m) = μ m := by
      intro δ m
      have hmem : r₀ δ.val ∈ D_sub := ⟨δ.val, δ.property, rfl⟩
      obtain ⟨k, hk⟩ := hdgal_gen (r₀ δ.val) hmem
      have hfix : (γ.val ^ k)⁻¹ * δ.val ∈ L₀.fixingSubgroup := by
        rw [← L₀.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, map_zpow]
        change (γ.val.restrictNormal L₀ ^ k)⁻¹ * r₀ δ.val = 1; rw [hk, inv_mul_cancel]
      have ha_eq : a δ.val = a (γ.val ^ k) := by
        have h0 := haL _ hfix; rw [map_mul, map_inv, inv_mul_eq_one] at h0; exact h0.symm
      rw [ha_eq]
      have hpow_μ : ∀ (n_z : ℤ) (y : Fin r → ℤ), μ (a (γ.val ^ n_z) y) = μ y := by
        intro n_z
        induction n_z using Int.induction_on with
        | zero => intro y; simp
        | succ n ih =>
          intro y; rw [zpow_add, zpow_one, map_mul]
          change μ (a (γ.val ^ (n : ℤ)) (a γ.val y)) = μ y
          rw [ih, hμ]
        | pred n ih =>
          intro y; rw [zpow_sub, zpow_one, map_mul]
          change μ (a (γ.val ^ (-(n : ℤ))) (a γ.val⁻¹ y)) = μ y
          rw [ih]
          have h1 := hμ (a γ.val⁻¹ y)
          have h2 : a γ.val (a γ.val⁻¹ y) = y := by
            calc a γ.val (a γ.val⁻¹ y) = (a γ.val * a γ.val⁻¹) y := rfl
              _ = a (γ.val * γ.val⁻¹) y := by rw [← map_mul]
              _ = y := by rw [mul_inv_cancel, map_one]; rfl
          rw [h2] at h1; exact h1.symm
      exact hpow_μ k m
    let x_loc : (Fin r → ℤ) → (Ev (V v))ˣ := fun m => Units.mk0 (t ^ (μ m)) (zpow_ne_zero _ ht0)
    have hx_pts : TorD.points (V v) L₀ a x_loc := by
      refine ⟨fun m₁ m₂ => Units.ext (by simp only [x_loc, Units.val_mul, Units.val_mk0, map_add, zpow_add₀ ht0]),
        fun δ m => ?_⟩
      change (t ^ μ m, t ^ μ (a δ.val m)) ∈ _
      rw [hμ_D δ m]
      -- `(t ^ k, t ^ k) ∈ closure {(incV y, incV (δ y)) | y : L₀}` because `t ∈ base` (`δ` fixes `F`!!)!
      have htk_base : t ^ (μ m) ∈ closure (Set.range fun y : F => incV (V v) (algebraMap F (BF F) y)) :=
        zpow_mem_baseF (V v) t ht_base ht0 (μ m)
      refine map_mem_closure (f := fun z => (z, z)) (continuous_id.prodMk continuous_id) htk_base ?_
      rintro _ ⟨y, rfl⟩
      refine ⟨algebraMap F L₀ y, ?_⟩
      ext : 1
      · rfl
      · change incV (V v) (δ.val (algebraMap F (BF F) y)) = incV (V v) (algebraMap F (BF F) y)
        rw [δ.val.commutes]
    obtain ⟨b, hb_eq⟩ := (he_surj v x_loc).mp hx_pts
    let xA := RestrictedProduct.mulSingle K v b
    let x' := Φ xA
    have hx'_single : (∀ v' : PlaceF F, v' ≠ v → x'.val v' = 1) ∧ ∀ m, (x'.val v m).val = t ^ (μ m) := by
      refine ⟨fun v' hv' => ?_, fun m => ?_⟩
      · rw [hΦ_eval xA v', RestrictedProduct.mulSingle_eq_of_ne K b hv', map_one]
      · rw [hΦ_eval xA v, RestrictedProduct.mulSingle_eq_same K v b, hb_eq]; rfl
    -- Left side: `(χ xA).val = ∏ i, ι (z v i).val ^ μ (Pi.single i 1)` from `hupper_v`!
    have hlhs : (χ xA).val = ∏ i : Fin r, ι (z v i).val ^ (μ (Pi.single i 1)) := by
      apply hupper_v t ⟨ht_base, ht0, ht_unif_ov⟩ b (fun j => μ (Pi.single j 1))
      intro i k
      rw [he_diag v b i k, hb_eq]
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte, x_loc, Units.val_mk0]
        congr 1
        exact TcV.eval_dual μ (w i)
      · simp [hik]
    -- Right side: `χ' x' = Units.map ι (c γ.val μ)` from `hχL_unif` + `hηLj_frob` + `horb`!
    have hrhs : χ' x' = Units.map ι.toMonoidHom (c γ.val μ) := by
      dsimp only [c]
      rw [hχL_unif v hvU hvne μ hμ_D t ht_base ht0 ht_unif x' hx'_single s_sec hs reps_set hreps_disj hreps_cov,
        horb, map_prod]
      refine Finset.prod_congr rfl fun δ₀ _ => ?_
      rw [evalEta, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_zpow]
      congr 1
      -- Show `χ_L j (ideleSingle w_{δ₀} ϖ_{w_{δ₀}}) = Units.map ι (η j ((s_sec δ₀)⁻¹ * γ^f * s_sec δ₀))`!
      let w_δ0 := placeAbove h₀ v (V v) (hV v) δ₀
      have hw_UL : w_δ0 ∈ U_L := ⟨v, hvU, hvne, placeAbove_comap h₀ v (V v) (hV v) δ₀⟩
      have hf_eq : orderOf (r₀ γ.val) = Nat.card D_sub := by
        dsimp only [D_sub]
        rw [hdgal_eq_zpow, Nat.card_zpowers]
      rw [hf_eq]
      let h_F := (s_sec δ₀)⁻¹ * γ.val ^ Nat.card D_sub * s_sec δ₀
      have hhF_L0 : h_F ∈ L₀.fixingSubgroup := by
        have hγd : γ.val ^ Nat.card D_sub ∈ L₀.fixingSubgroup := by
          rw [← L₀.restrictNormalHom_ker, MonoidHom.mem_ker, map_pow]
          have : Fintype D_sub := Fintype.ofFinite D_sub
          have h1 : (⟨r₀ γ.val, γ.val, γ.property, rfl⟩ : D_sub) ^ Nat.card D_sub = 1 := by
            rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
          exact congrArg Subtype.val h1
        rw [IntermediateField.mem_fixingSubgroup_iff]; intro x hx
        have hgx : s_sec δ₀ x ∈ L₀ := (IntermediateField.normal_iff_forall_map_le.mp (inferInstance : Normal F L₀) (s_sec δ₀).toAlgHom) ⟨x, hx, rfl⟩
        change (s_sec δ₀).symm ((γ.val ^ Nat.card D_sub) (s_sec δ₀ x)) = x
        rw [(IntermediateField.mem_fixingSubgroup_iff L₀ _).mp hγd _ hgx, AlgEquiv.symm_apply_apply]
      have hhF_W : h_F ∈ WeilDegree.weilSubgroup p F :=
        (WeilDegree.weilSubgroup p F).mul_mem ((WeilDegree.weilSubgroup p F).mul_mem ((WeilDegree.weilSubgroup p F).inv_mem (hsW δ₀))
          ((WeilDegree.weilSubgroup p F).pow_mem hγW _)) (hsW δ₀)
      -- Use `hηLj_frob j w_δ0 hw_UL`! Just show `isoAut.symm ⟨h_F, hhF_L0⟩` is `Aut L₀`-conjugate to a Frobenius lift at `W_L₀ w_δ0`!
      obtain ⟨γ_lift, hγ_lift⟩ := hWL0_compat w_δ0
      have hvb : placeEquiv hF (placeBelow hF h₀ w_δ0) = v := Subtype.ext (placeAbove_comap h₀ v (V v) (hV v) δ₀)
      rw [hvb] at hγ_lift
      -- Construct Frobenius lift `γ_w` at `W_L₀ w_δ0` from `γ_lift⁻¹ * γ^d * γ_lift`, and compare with `h_F`!
      have hd_mem : γ_lift.restrictNormal L₀ * δ₀⁻¹ ∈ D_sub := by
        rw [← placeAbove_eq_one_iff p h₀ v (V v) (hV v)]
        have hw_γ : w_δ0 = placeAbove h₀ v (V v) (hV v) (γ_lift.restrictNormal L₀) := by
          apply GlobalFunctionFieldPlace.ext_valSubring
          have h1 := hWL0 (placeEquiv h₀ w_δ0)
          rw [hγ_lift] at h1
          change w_δ0.valSubring = (V v).comap (L₀.val.toRingHom.comp (γ_lift.restrictNormal L₀).toRingHom)
          rw [show w_δ0.valSubring = (placeEquiv h₀ w_δ0).val from rfl, ← h1]
          ext x
          change γ_lift (eL (algebraMap L₀ (AlgebraicClosure L₀) x)) ∈ V v ↔ (γ_lift.restrictNormal L₀ x : BF F) ∈ V v
          rw [eL.commutes, AlgEquiv.restrictNormal_apply]; rfl
        have h2 := congrArg (placePullback h₀ δ₀⁻¹) hw_γ.symm
        dsimp only [w_δ0] at h2
        rw [← placePullback_placeAbove h₀ v (V v) (hV v) (γ_lift.restrictNormal L₀),
          ← placePullback_placeAbove h₀ v (V v) (hV v) δ₀,
          ← placePullback_mul, ← placePullback_mul, mul_inv_cancel,
          placePullback_placeAbove, placePullback_placeAbove] at h2
        exact h2
      obtain ⟨d_lift, hd_dec, hd_res⟩ := hd_mem
      -- `γ' := ⟨d_lift, hd_dec⟩ * γ * ⟨d_lift, hd_dec⟩⁻¹` is STILL a Frobenius lift at `V v`!
      let γ'_dec : (V v).decompositionSubgroup F := ⟨d_lift, hd_dec⟩ * γ * ⟨d_lift, hd_dec⟩⁻¹
      have hγ'_frob : ∀ x : V v, (V v).valuation
          ((γ'_dec⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1 := by
        intro x
        -- `d_lift` acts on `ResidueField (V v)` as a field autom fixing `ResidueField v.val`, so `d_lift ∘ Frob ∘ d_lift⁻¹ = Frob` on `V v`!
        have hst_inv : d_lift⁻¹ x.val ∈ V v := ((⟨d_lift, hd_dec⟩ : (V v).decompositionSubgroup F)⁻¹ • x).property
        have hlt := hγ ⟨d_lift⁻¹ x.val, hst_inv⟩
        have hdiff : (γ'_dec⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.val) =
            d_lift ((γ⁻¹).val (d_lift⁻¹ x.val) - (d_lift⁻¹ x.val) ^ Nat.card (IsLocalRing.ResidueField v.val)) := by
          rw [map_sub, map_pow]
          have hinv : d_lift (d_lift⁻¹ x.val) = x.val := d_lift.apply_symm_apply x.val
          rw [hinv]; simp [γ'_dec]
        rw [hdiff]
        by_cases h0 : (γ⁻¹).val (d_lift⁻¹ x.val) - (d_lift⁻¹ x.val) ^ Nat.card (IsLocalRing.ResidueField v.val) = 0
        · rw [h0, map_zero, map_zero]; exact zero_lt_one
        · have hnot : ((γ⁻¹).val (d_lift⁻¹ x.val) - (d_lift⁻¹ x.val) ^ Nat.card (IsLocalRing.ResidueField v.val))⁻¹ ∉ V v := fun hm =>
            not_lt_of_ge (((V v).valuation_le_one_iff _).mpr hm) (by
              rw [map_inv₀]; exact (one_lt_inv₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr h0))).mpr hlt)
          have hnot2 : (d_lift ((γ⁻¹).val (d_lift⁻¹ x.val) - (d_lift⁻¹ x.val) ^ Nat.card (IsLocalRing.ResidueField v.val)))⁻¹ ∉ V v := fun hm => by
            have hmem : d_lift⁻¹ (d_lift ((γ⁻¹).val (d_lift⁻¹ x.val) - (d_lift⁻¹ x.val) ^ Nat.card (IsLocalRing.ResidueField v.val)))⁻¹ ∈ V v :=
              ((⟨d_lift, hd_dec⟩ : (V v).decompositionSubgroup F)⁻¹ • (⟨_, hm⟩ : V v)).property
            rw [← map_inv₀] at hmem
            have hcancel : d_lift⁻¹ (d_lift (((γ⁻¹).val (d_lift⁻¹ x.val) - (d_lift⁻¹ x.val) ^ Nat.card (IsLocalRing.ResidueField v.val))⁻¹)) =
                ((γ⁻¹).val (d_lift⁻¹ x.val) - (d_lift⁻¹ x.val) ^ Nat.card (IsLocalRing.ResidueField v.val))⁻¹ :=
              d_lift.symm_apply_apply _
            rw [hcancel] at hmem; exact hnot hmem
          exact (V v).mem_nonunits_iff.mp ((V v).mem_nonunits_iff_or.mpr (Or.inr hnot2))
      -- Now apply `frob_pow_eval_eq_of_descent` to `γ'_dec`, `w_δ0`, and `η_L j`!
      -- Wait: `γ_lift⁻¹ * γ'_dec^d * γ_lift` is a Frobenius lift at `W_L₀ w_δ0`, AND equals `σ_F * h_F * σ_F⁻¹` with `σ_F ∈ L₀.fixingSubgroup`!
      let u_F := γ_lift⁻¹ * γ'_dec.val ^ Nat.card D_sub * γ_lift
      let σ_F : BF F ≃ₐ[F] BF F := γ_lift⁻¹ * d_lift * s_sec δ₀
      have hσ_fix : σ_F ∈ L₀.fixingSubgroup := by
        rw [← L₀.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_mul, map_inv, hd_res, hs δ₀]
        change (γ_lift.restrictNormal L₀)⁻¹ * (γ_lift.restrictNormal L₀ * δ₀⁻¹) * δ₀ = 1; group
      have huF_eq : u_F = σ_F * h_F * σ_F⁻¹ := by
        have hpow_conj : γ'_dec.val ^ Nat.card D_sub = d_lift * γ.val ^ Nat.card D_sub * d_lift⁻¹ := by
          change (d_lift * γ.val * d_lift⁻¹) ^ Nat.card D_sub = _; rw [conj_pow]
        rw [show u_F = γ_lift⁻¹ * (d_lift * γ.val ^ Nat.card D_sub * d_lift⁻¹) * γ_lift by rw [← hpow_conj]]
        simp [σ_F, h_F, mul_assoc]
      have huF_L0 : u_F ∈ L₀.fixingSubgroup := by
        rw [huF_eq]; exact L₀.fixingSubgroup.mul_mem (L₀.fixingSubgroup.mul_mem hσ_fix hhF_L0) (L₀.fixingSubgroup.inv_mem hσ_fix)
      -- Show `u_F` has the same `weilDegFun` as `h_F` (both conjugate to `γ^d`!) AND `isoAut.symm u_F` is a Frobenius lift at `W_L₀ w_δ0`!
      have hγ_act_c : ∃ n_v : ℕ, ∀ x : BF F, (∃ r : ℕ, 0 < r ∧ x ^ (p ^ r) = x) → (γ⁻¹).val x = x ^ (p ^ n_v) := by
        have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
        obtain ⟨n_v, _, hnv_sz, _, _, _⟩ := hcheb.1 v
        refine ⟨n_v, fun x ⟨r, hr, hxr⟩ => ?_⟩
        have hxV : x ∈ V v := by
          by_cases hx0 : x = 0
          · rw [hx0]; exact (V v).zero_mem
          · have h1 : (V v).valuation x ^ (p ^ r) = (V v).valuation x := by rw [← map_pow, hxr]
            have hle : (V v).valuation x ≤ 1 := by
              by_contra hgt; push Not at hgt
              exact (lt_self_pow₀ hgt (one_lt_pow₀ hp.out.one_lt hr.ne')).ne' h1
            exact ((V v).valuation_le_one_iff x).mp hle
        have hlt := hγ ⟨x, hxV⟩
        dsimp only at hnv_sz
        rw [hnv_sz, Nat.card_zmod] at hlt
        have : CharP (BF F) p := CharP.of_ringHom_of_ne_zero (algebraMap F (BF F)) p hp.out.ne_zero
        have : ExpChar (BF F) p := ExpChar.prime hp.out
        have hpow : ((γ⁻¹).val x - x ^ (p ^ n_v)) ^ (p ^ r) = (γ⁻¹).val x - x ^ (p ^ n_v) := by
          rw [sub_pow_char_pow (R := BF F) (p := p) _ _ r, ← map_pow, hxr,
            ← pow_mul, mul_comm (p ^ n_v), pow_mul, hxr]
        by_contra hne_x
        have hne0 : (γ⁻¹).val x - x ^ (p ^ n_v) ≠ 0 := sub_ne_zero.mpr hne_x
        have hpos : 0 < (V v).valuation ((γ⁻¹).val x - x ^ (p ^ n_v)) := zero_lt_iff.mpr ((map_ne_zero _).mpr hne0)
        exact (pow_lt_self_of_lt_one₀ hpos hlt (one_lt_pow₀ hp.out.one_lt hr.ne')).ne (by rw [← map_pow, hpow])
      obtain ⟨n_v, hnv_act⟩ := hγ_act_c
      have hpow_act : ∀ (m : ℕ) (x : BF F), (∃ r : ℕ, 0 < r ∧ x ^ (p ^ r) = x) → ((γ.val ^ m)⁻¹) x = x ^ (p ^ (n_v * m)) := by
        intro m; induction m with
        | zero => intro x _; simp
        | succ m ih =>
          intro x hx
          have h1 : (γ.val ^ (m + 1))⁻¹ = (γ.val ^ m)⁻¹ * (γ⁻¹).val := by rw [pow_succ', mul_inv_rev]; rfl
          rw [h1]
          change (γ.val ^ m)⁻¹ ((γ⁻¹).val x) = _
          rw [hnv_act x hx, ih (x ^ (p ^ n_v)) (by
            obtain ⟨r, hr, hxr⟩ := hx; exact ⟨r, hr, by rw [← pow_mul, mul_comm (p ^ n_v), pow_mul, hxr]⟩),
            ← pow_mul, ← pow_add, Nat.mul_succ, add_comm]
      have hconj_act (α : BF F ≃ₐ[F] BF F) (x : BF F) (hx : ∃ r : ℕ, 0 < r ∧ x ^ (p ^ r) = x) :
          ((α⁻¹ * γ.val ^ Nat.card D_sub * α)⁻¹) x = x ^ (p ^ (n_v * Nat.card D_sub)) := by
        have h1 : (α⁻¹ * γ.val ^ Nat.card D_sub * α)⁻¹ = α⁻¹ * (γ.val ^ Nat.card D_sub)⁻¹ * α := by group
        rw [h1]
        change α.symm (((γ.val ^ Nat.card D_sub)⁻¹) (α x)) = _
        have hαx : ∃ r : ℕ, 0 < r ∧ (α x) ^ (p ^ r) = α x := by
          obtain ⟨r, hr, hxr⟩ := hx; exact ⟨r, hr, by rw [← map_pow, hxr]⟩
        rw [hpow_act (Nat.card D_sub) (α x) hαx, ← map_pow, α.symm_apply_apply]
      have huF_W : u_F ∈ WeilDegree.weilSubgroup p F := by
        have heq_u : u_F = (d_lift⁻¹ * γ_lift)⁻¹ * γ.val ^ Nat.card D_sub * (d_lift⁻¹ * γ_lift) := by
          have hpow_conj : γ'_dec.val ^ Nat.card D_sub = d_lift * γ.val ^ Nat.card D_sub * d_lift⁻¹ := by
            change (d_lift * γ.val * d_lift⁻¹) ^ Nat.card D_sub = _; rw [conj_pow]
          rw [show u_F = γ_lift⁻¹ * (d_lift * γ.val ^ Nat.card D_sub * d_lift⁻¹) * γ_lift by rw [← hpow_conj]]
          simp [mul_assoc]
        exact ⟨n_v * Nat.card D_sub, Or.inr fun x hx => heq_u ▸ hconj_act (d_lift⁻¹ * γ_lift) x hx⟩
      have hdeg_eq : weilDegTotal p F h_F = weilDegTotal p F u_F := by
        have h1 : weilDegTotal p F h_F = -((n_v * Nat.card D_sub : ℕ) : ℤ) :=
          weilDegTotal_of_inv_frob p F _ (hconj_act (s_sec δ₀))
        have heq_u : u_F = (d_lift⁻¹ * γ_lift)⁻¹ * γ.val ^ Nat.card D_sub * (d_lift⁻¹ * γ_lift) := by
          have hpow_conj : γ'_dec.val ^ Nat.card D_sub = d_lift * γ.val ^ Nat.card D_sub * d_lift⁻¹ := by
            change (d_lift * γ.val * d_lift⁻¹) ^ Nat.card D_sub = _; rw [conj_pow]
          rw [show u_F = γ_lift⁻¹ * (d_lift * γ.val ^ Nat.card D_sub * d_lift⁻¹) * γ_lift by rw [← hpow_conj]]
          simp [mul_assoc]
        have h2 : weilDegTotal p F u_F = -((n_v * Nat.card D_sub : ℕ) : ℤ) :=
          weilDegTotal_of_inv_frob p F _ (fun x hx => heq_u ▸ hconj_act (d_lift⁻¹ * γ_lift) x hx)
        exact h1.trans h2.symm
      let σ_L := isoAut.symm ⟨σ_F, hσ_fix⟩
      let γ_w := isoAut.symm ⟨u_F, huF_L0⟩
      have hconj_L : γ_w = σ_L * isoAut.symm ⟨h_F, hhF_L0⟩ * σ_L⁻¹ := by
        apply isoAut.injective
        rw [isoAut.apply_symm_apply, map_mul, map_mul, map_inv, isoAut.apply_symm_apply, isoAut.apply_symm_apply]
        exact Subtype.ext huF_eq
      have hη_eq : η j h_F = (μ_vec j) ^ (-(weilDegTotal p L₀ γ_w)) * η_L_fin j γ_w := by
        change (μ_vec j) ^ (-(weilDegTotal p F h_F)) * η_fin j h_F = _
        rw [hdeg_eq, ← hdeg_L0 u_F huF_L0 huF_W]
        simp only [η_fin, hhF_L0, ↓reduceDIte]
        congr 1
        rw [hconj_L, map_mul, map_mul, map_inv, mul_comm (η_L_fin j σ_L), mul_assoc, mul_inv_cancel, mul_one]
      rw [hη_eq]
      have hγw_frob_ex : ∃ hd : γ_w ∈ (W_L₀ (placeEquiv h₀ w_δ0)).decompositionSubgroup L₀,
          ∀ x : W_L₀ (placeEquiv h₀ w_δ0), (W_L₀ (placeEquiv h₀ w_δ0)).valuation
            ((⟨γ_w, hd⟩⁻¹ : (W_L₀ (placeEquiv h₀ w_δ0)).decompositionSubgroup L₀).val x.val -
              x.val ^ Nat.card (IsLocalRing.ResidueField w_δ0.valSubring)) < 1 := by
        let ψ_ring : AlgebraicClosure L₀ ≃+* BF F := eL.toRingEquiv.trans γ_lift.toRingEquiv
        have hu_emb : embAut γ_w = u_F := congrArg Subtype.val (isoAut.apply_symm_apply ⟨u_F, huF_L0⟩)
        have hγw_apply (y : AlgebraicClosure L₀) : ψ_ring (γ_w y) = (γ'_dec.val ^ Nat.card D_sub) (ψ_ring y) := by
          have h1 := congrArg (fun f : BF F ≃ₐ[F] BF F => γ_lift (f (eL y))) hu_emb
          simpa [embAut, u_F, ψ_ring] using h1
        have hγw_inv_apply (y : AlgebraicClosure L₀) : ψ_ring (γ_w⁻¹ y) = ((γ'_dec.val ^ Nat.card D_sub)⁻¹) (ψ_ring y) := by
          apply (γ'_dec.val ^ Nat.card D_sub).injective
          rw [← hγw_apply]
          change ψ_ring (γ_w (γ_w.symm y)) = (γ'_dec.val ^ Nat.card D_sub) ((γ'_dec.val ^ Nat.card D_sub).symm (ψ_ring y))
          rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        have hd : γ_w ∈ (W_L₀ (placeEquiv h₀ w_δ0)).decompositionSubgroup L₀ := by
          apply TorD.preservesVal; intro y hy
          have hyV : ψ_ring y ∈ V v := (SetLike.ext_iff.mp hγ_lift y).mp hy
          refine (SetLike.ext_iff.mp hγ_lift _).mpr ?_
          change ψ_ring (γ_w y) ∈ V v
          rw [hγw_apply]
          exact ((⟨γ'_dec.val ^ Nat.card D_sub, Subgroup.pow_mem _ γ'_dec.property _⟩ : (V v).decompositionSubgroup F) •
            (⟨ψ_ring y, hyV⟩ : V v)).property
        refine ⟨hd, fun x => ?_⟩
        obtain ⟨_, _, hd_res⟩ := unramified_decomp_info p h₀ v (V v) (hV v) (hunram_L₀ v hvU) γ'_dec hγ'_frob
        let w₀ := placeAbove h₀ v (V v) (hV v) 1
        have hres_w : Nat.card (IsLocalRing.ResidueField w_δ0.valSubring) =
            Nat.card (IsLocalRing.ResidueField v.val) ^ Nat.card D_sub := by
          let rw_eq : w_δ0.valSubring ≃+* w₀.valSubring :=
            { toFun := fun t => ⟨δ₀ t.val, t.property⟩
              invFun := fun t => ⟨δ₀.symm t.val, by
                change (δ₀ (δ₀.symm t.val) : BF F) ∈ V v; rw [δ₀.apply_symm_apply]; exact t.property⟩
              left_inv := fun t => Subtype.ext (δ₀.symm_apply_apply t.val)
              right_inv := fun t => Subtype.ext (δ₀.apply_symm_apply t.val)
              map_mul' := fun t₁ t₂ => Subtype.ext (map_mul δ₀ t₁.val t₂.val)
              map_add' := fun t₁ t₂ => Subtype.ext (map_add δ₀ t₁.val t₂.val) }
          rw [Nat.card_congr (IsLocalRing.ResidueField.mapEquiv rw_eq).toEquiv]
          exact hd_res
        have hpow_frob : ∀ (m : ℕ) (z : V v),
            (V v).valuation (((γ'_dec⁻¹).val ^ m) z.val - z.val ^ (Nat.card (IsLocalRing.ResidueField v.val) ^ m)) < 1 := by
          intro m; induction m with
          | zero => intro z; simp [zero_lt_one]
          | succ m ih =>
            intro z
            let qv := Nat.card (IsLocalRing.ResidueField v.val)
            have hst : (γ'_dec⁻¹).val z.val ∈ V v := (γ'_dec⁻¹ • z).property
            have hstep1 := ih ⟨(γ'_dec⁻¹).val z.val, hst⟩
            have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
            obtain ⟨r_deg, _, hqv_eq, _, _, _⟩ := hcheb.1 v
            have hqv_pow : qv = p ^ r_deg := by simpa [qv, ZMod.card] using hqv_eq
            have : CharP (BF F) p := CharP.of_ringHom_of_ne_zero (algebraMap F (BF F)) p hp.out.ne_zero
            have : ExpChar (BF F) p := ExpChar.prime hp.out
            have hstep2 : (V v).valuation (((γ'_dec⁻¹).val z.val) ^ (qv ^ m) - z.val ^ (qv ^ (m + 1))) < 1 := by
              have hexp : qv ^ m = p ^ (r_deg * m) := by rw [hqv_pow, pow_mul]
              rw [pow_succ', pow_mul, hexp, ← sub_pow_char_pow (R := BF F) (p := p) _ _ (r_deg * m), map_pow]
              exact pow_lt_one₀ zero_le (hγ'_frob z) (pow_ne_zero _ hp.out.ne_zero)
            have hsum : ((γ'_dec⁻¹).val ^ (m + 1)) z.val - z.val ^ (qv ^ (m + 1)) =
                (((γ'_dec⁻¹).val ^ m) ((γ'_dec⁻¹).val z.val) - ((γ'_dec⁻¹).val z.val) ^ (qv ^ m)) +
                (((γ'_dec⁻¹).val z.val) ^ (qv ^ m) - z.val ^ (qv ^ (m + 1))) := by
              rw [pow_succ]; change ((γ'_dec⁻¹).val ^ m) ((γ'_dec⁻¹).val z.val) - _ = _; ring
            rw [hsum]
            exact ((V v).valuation.map_add _ _).trans_lt (max_lt hstep1 hstep2)
        have hxV : ψ_ring x.val ∈ V v := (SetLike.ext_iff.mp hγ_lift x.val).mp x.property
        have hlt_V : (V v).valuation (ψ_ring ((⟨γ_w, hd⟩⁻¹ : (W_L₀ (placeEquiv h₀ w_δ0)).decompositionSubgroup L₀).val x.val -
            x.val ^ Nat.card (IsLocalRing.ResidueField w_δ0.valSubring))) < 1 := by
          rw [map_sub, map_pow, hres_w]
          change (V v).valuation (ψ_ring (γ_w⁻¹ x.val) - (ψ_ring x.val) ^ (Nat.card (IsLocalRing.ResidueField v.val) ^ Nat.card D_sub)) < 1
          rw [hγw_inv_apply, show (γ'_dec.val ^ Nat.card D_sub)⁻¹ = (γ'_dec⁻¹).val ^ Nat.card D_sub by rw [← inv_pow]; rfl]
          exact hpow_frob (Nat.card D_sub) ⟨ψ_ring x.val, hxV⟩
        by_cases h0 : (⟨γ_w, hd⟩⁻¹ : (W_L₀ (placeEquiv h₀ w_δ0)).decompositionSubgroup L₀).val x.val -
            x.val ^ Nat.card (IsLocalRing.ResidueField w_δ0.valSubring) = 0
        · rw [h0, map_zero]; exact zero_lt_one
        · have hψ0 : ψ_ring _ ≠ 0 := (map_ne_zero ψ_ring).mpr h0
          have hnotV : (ψ_ring _)⁻¹ ∉ V v := fun hm =>
            not_lt_of_ge (((V v).valuation_le_one_iff _).mpr hm)
              (by rw [map_inv₀]; exact (one_lt_inv₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hψ0))).mpr hlt_V)
          have hnotW : ((⟨γ_w, hd⟩⁻¹ : (W_L₀ (placeEquiv h₀ w_δ0)).decompositionSubgroup L₀).val x.val -
              x.val ^ Nat.card (IsLocalRing.ResidueField w_δ0.valSubring))⁻¹ ∉ W_L₀ (placeEquiv h₀ w_δ0) := fun hm =>
            hnotV (by have h1 : ψ_ring _⁻¹ ∈ V v := (SetLike.ext_iff.mp hγ_lift _).mp hm; rwa [map_inv₀] at h1)
          exact (W_L₀ (placeEquiv h₀ w_δ0)).mem_nonunits_iff.mp
            ((W_L₀ (placeEquiv h₀ w_δ0)).mem_nonunits_iff_or.mpr (Or.inr hnotW))
      obtain ⟨hd, hγw_frob⟩ := hγw_frob_ex
      exact hηLj_frob j w_δ0 hw_UL ⟨γ_w, hd⟩ hγw_frob
    -- Combine `hlhs` and `hrhs`!
    apply Units.ext; apply ι.injective
    have h1 : χ' x' = χ xA := by change χ (Φ_eq.symm (Φ_eq xA)) = χ xA; rw [Φ_eq.symm_apply_apply]
    have h2 := congrArg Units.val (h1.symm.trans hrhs)
    rw [hlhs] at h2
    have hprod_rhs : ι (∏ i : Fin r, (z v i) ^ (μ (Pi.single i 1))).val =
        ∏ i : Fin r, ι (z v i).val ^ (μ (Pi.single i 1)) := by
      have hcoe := map_prod (Units.coeHom k) (fun i : Fin r => (z v i) ^ (μ (Pi.single i 1))) Finset.univ
      change ι ((Units.coeHom k) (∏ i : Fin r, (z v i) ^ (μ (Pi.single i 1)))) = _
      rw [hcoe, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, map_zpow₀]
    exact h2.symm.trans hprod_rhs.symm

end
end TorusAssembly
