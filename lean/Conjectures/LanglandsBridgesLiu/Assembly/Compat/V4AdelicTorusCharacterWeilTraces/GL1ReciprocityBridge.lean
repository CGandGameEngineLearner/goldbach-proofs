-- Adapted from community proof Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.GL1ReciprocityBridge.
-- Source revision 320bd10fe89b69df796163865f1c9823acce835a, original SHA256 16d7cf94f0f357f8325bed532ef0dc7670e55c7faaf2613ae2bee39fde872912.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity
import Conjectures.LanglandsBridges.V4TorusAdelicMatrixDescent
import Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalAndReduction
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1PicardAndSUnits
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalFiltration

/-!
Bridge between `FunctionFieldAdeleRing` idele class characters and
`V4TorusGlobalWeilReciprocity` / `V4FunctionFieldGeometricChebotarev`:
1. Single-place idele embedding `ideleSingle` and congruence kernel extraction.
2. Weak Approximation vanishing (`idele_char_eq_one_of_cofinite_vanish`).
3. Degree untwisting (`gl1_degree_untwist`) reducing any locally constant idele
   class character to finite order.
4. `reciprocityChar_of_finite_galois`: turning any finite-image Galois character
   into a locally constant idele class character on `(FunctionFieldAdeleRing k F)ˣ`.
5. Chebotarev faithfulness (`galois_char_eq_one_of_frob_one`).
-/

namespace GL1ReciprocityBridge
noncomputable section

open Filter Topology
open scoped Classical
open LB4Liuxiv
open LB4Liuxiv.FunctionFieldWeakApproximation
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open LB4Liuxiv.FunctionFieldIdeleDegree
open LB4Liuxiv.FunctionFieldPrincipalDegree
open LB4Liuxiv.RestrictedProductLevelSplit
open GL1LocalAndReduction
open GL1PicardAndSUnits
open GL1LocalFiltration

section IdeleSingleAndWeakApprox

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

/-- Single-place idele embedding `v.localFieldˣ →* (FunctionFieldAdeleRing k F)ˣ`. -/
def ideleSingle (k F : Type*) [Field k] [Field F] [Algebra k F]
    (v : GlobalFunctionFieldPlace k F) :
    v.localFieldˣ →* (FunctionFieldAdeleRing k F)ˣ :=
  (ideleGroupEquiv k F).symm.toMonoidHom.comp (RestrictedProduct.mulSingleMonoidHom localUnits v)

omit [Algebra (RatFunc k) F] in
theorem ideleSingle_apply_self (v : GlobalFunctionFieldPlace k F) (u : v.localFieldˣ) :
    ideleGroupEquiv k F (ideleSingle k F v u) v = u := by
  change (ideleGroupEquiv k F ((ideleGroupEquiv k F).symm (RestrictedProduct.mulSingleMonoidHom localUnits v u))) v = u
  rw [MulEquiv.apply_symm_apply]
  exact RestrictedProduct.mulSingle_eq_same localUnits v u

omit [Algebra (RatFunc k) F] in
theorem ideleSingle_apply_ne {v w : GlobalFunctionFieldPlace k F} (hvw : w ≠ v) (u : v.localFieldˣ) :
    ideleGroupEquiv k F (ideleSingle k F v u) w = 1 := by
  change (ideleGroupEquiv k F ((ideleGroupEquiv k F).symm (RestrictedProduct.mulSingleMonoidHom localUnits v u))) w = 1
  rw [MulEquiv.apply_symm_apply]
  exact RestrictedProduct.mulSingle_eq_of_ne localUnits u hvw

omit [Algebra (RatFunc k) F] in
theorem ideleSingle_continuous (v : GlobalFunctionFieldPlace k F) :
    Continuous (ideleSingle k F v) :=
  (ideleGroupEquiv_symm_continuous k F).comp (isEmbedding_mulSingle localUnits v).continuous

theorem divisor_ideleSingle (h : IsGlobalFunctionField k F)
    (v : GlobalFunctionFieldPlace k F) (u : v.localFieldˣ) :
    divisor h (ideleSingle k F v u) = Finsupp.single v (ordAt h v u) := by
  ext w
  rw [divisor_apply, Finsupp.single_apply]
  by_cases hvw : v = w
  · subst hvw
    rw [ite_eq_left rfl, ideleSingle_apply_self]
  · rw [ite_eq_right_iff.mpr fun he => (hvw he).elim, ideleSingle_apply_ne (Ne.symm hvw), ordAt_one]

theorem degree_ideleSingle (h : IsGlobalFunctionField k F)
    (v : GlobalFunctionFieldPlace k F) (u : v.localFieldˣ) :
    degree h (ideleSingle k F v u) = (v.degree : ℤ) * ordAt h v u := by
  rw [degree, divisor_ideleSingle, weighted_single]

omit [Algebra (RatFunc k) F] in
/-- Factoring out the finite set `T` from an idele: `a * (∏ v ∈ T, ideleSingle v (a_v))⁻¹`
equals `1` on `T` and agrees with `a` outside `T`. -/
theorem idele_div_finset_prod (T : Finset (GlobalFunctionFieldPlace k F))
    (a : (FunctionFieldAdeleRing k F)ˣ) :
    let b := a * (∏ v ∈ T, ideleSingle k F v (ideleGroupEquiv k F a v))⁻¹
    (∀ v ∈ T, ideleGroupEquiv k F b v = 1) ∧
    (∀ v ∉ T, ideleGroupEquiv k F b v = ideleGroupEquiv k F a v) := by
  have heval_prod (S : Finset (GlobalFunctionFieldPlace k F))
      (f : GlobalFunctionFieldPlace k F → (FunctionFieldAdeleRing k F)ˣ)
      (w : GlobalFunctionFieldPlace k F) :
      ideleGroupEquiv k F (∏ v ∈ S, f v) w = ∏ v ∈ S, ideleGroupEquiv k F (f v) w := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert x S hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx, map_mul]
      change ideleGroupEquiv k F (f x) w * ideleGroupEquiv k F (∏ v ∈ S, f v) w = _
      rw [ih]
  have hprod_eval (w : GlobalFunctionFieldPlace k F) :
      ideleGroupEquiv k F (∏ v ∈ T, ideleSingle k F v (ideleGroupEquiv k F a v)) w =
        if w ∈ T then ideleGroupEquiv k F a w else 1 := by
    rw [heval_prod]
    by_cases hw : w ∈ T
    · rw [ite_eq_left hw, Finset.prod_eq_single w]
      · exact ideleSingle_apply_self w _
      · intro v _ hvw; exact ideleSingle_apply_ne (Ne.symm hvw) _
      · intro hnot; exact (hnot hw).elim
    · rw [ite_eq_right_iff.mpr fun h => (hw h).elim]
      apply Finset.prod_eq_one
      intro v hv
      exact ideleSingle_apply_ne (v := v) (w := w) (fun he => hw (he ▸ hv)) _
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · change ideleGroupEquiv k F (a * (∏ w ∈ T, ideleSingle k F w (ideleGroupEquiv k F a w))⁻¹) v = 1
    rw [map_mul, map_inv]
    change ideleGroupEquiv k F a v * (ideleGroupEquiv k F (∏ w ∈ T, ideleSingle k F w (ideleGroupEquiv k F a w)) v)⁻¹ = 1
    rw [hprod_eval v, ite_eq_left hv, mul_inv_cancel]
  · change ideleGroupEquiv k F (a * (∏ w ∈ T, ideleSingle k F w (ideleGroupEquiv k F a w))⁻¹) v = _
    rw [map_mul, map_inv]
    change ideleGroupEquiv k F a v * (ideleGroupEquiv k F (∏ w ∈ T, ideleSingle k F w (ideleGroupEquiv k F a w)) v)⁻¹ = _
    rw [hprod_eval v, ite_eq_right_iff.mpr fun h => (hv h).elim, inv_one, mul_one]

/-- Any locally constant character `χ` unramified on `U` (`Uᶜ.Finite`) vanishes on
an explicit open congruence subgroup (`localUnits` on `U`, `congSubgroup h v (n v)` on `Uᶜ`). -/
theorem exists_cong_kernel_of_locallyConstant (h : IsGlobalFunctionField k F)
    {U : Set (GlobalFunctionFieldPlace k F)}
    {χ : (FunctionFieldAdeleRing k F)ˣ →* ℂˣ}
    (hχ_lc : IsLocallyConstant χ)
    (hχ_unram : ∀ v ∈ U, ∀ u ∈ localUnits v, χ (ideleSingle k F v u) = 1) :
    ∃ n : GlobalFunctionFieldPlace k F → ℕ,
      (∀ v ∈ U, n v = 0) ∧
      (∀ v ∉ U, 0 < n v) ∧
      ∀ a : (FunctionFieldAdeleRing k F)ˣ,
        (∀ v, ideleGroupEquiv k F a v ∈ congSubgroup h v (n v)) → χ a = 1 := by
  classical
  have hker_open : IsOpen (χ.ker : Set (FunctionFieldAdeleRing k F)ˣ) := by
    have heq : (χ.ker : Set (FunctionFieldAdeleRing k F)ˣ) = χ ⁻¹' {1} := rfl
    rw [heq]
    exact hχ_lc {1}
  obtain ⟨T, hT⟩ := exists_tail_in_open χ.ker hker_open
  have hloc (v : GlobalFunctionFieldPlace k F) :
      ∃ m : ℕ, 0 < m ∧ ∀ u ∈ congSubgroup h v m, χ (ideleSingle k F v u) = 1 := by
    have hopen : IsOpen ((ideleSingle k F v) ⁻¹' (χ.ker : Set (FunctionFieldAdeleRing k F)ˣ)) :=
      hker_open.preimage (ideleSingle_continuous v)
    obtain ⟨m, hm, hsub⟩ := exists_congSubgroup_le h v hopen (by simp)
    exact ⟨m, hm, fun u hu => hsub hu⟩
  choose m hm_pos hm_van using hloc
  let n : GlobalFunctionFieldPlace k F → ℕ := fun v => if v ∈ U then 0 else m v
  refine ⟨n, fun v hv => ite_eq_left hv, fun v hv => by
    dsimp only [n]
    rw [ite_eq_right_iff.mpr fun h => (hv h).elim]
    exact hm_pos v, fun a ha => ?_⟩
  let b := a * (∏ v ∈ T, ideleSingle k F v (ideleGroupEquiv k F a v))⁻¹
  have hb := idele_div_finset_prod T a
  have hb_mem : b ∈ level T ⊥ := by
    rw [mem_level]
    refine ⟨?_, fun v hv => (hb.2 v hv).symm ▸ (ha v).1⟩
    funext v
    exact hb.1 v.val v.property
  have hχb : χ b = 1 := hT hb_mem
  have hχprod : χ (∏ v ∈ T, ideleSingle k F v (ideleGroupEquiv k F a v)) = 1 := by
    rw [map_prod]
    apply Finset.prod_eq_one
    intro v _
    by_cases hv : v ∈ U
    · exact hχ_unram v hv _ (ha v).1
    · have hav : ideleGroupEquiv k F a v ∈ congSubgroup h v (m v) := by
        have h1 := ha v
        dsimp only [n] at h1
        rwa [ite_eq_right_iff.mpr fun h => (hv h).elim] at h1
      exact hm_van v _ hav
  have ha_eq : a = b * ∏ v ∈ T, ideleSingle k F v (ideleGroupEquiv k F a v) := by
    simp [b]
  rw [ha_eq, map_mul, hχb, hχprod, mul_one]

/-- Weak Approximation vanishing: a locally constant idele class character that
vanishes on `ideleSingle k F v u` for all `v ∈ U` (`Uᶜ.Finite`) and all `u : v.localFieldˣ`
is identically `1`. -/
theorem idele_char_eq_one_of_cofinite_vanish (h : IsGlobalFunctionField k F)
    {U : Set (GlobalFunctionFieldPlace k F)} (hUc : Uᶜ.Finite)
    {χ : (FunctionFieldAdeleRing k F)ˣ →* ℂˣ}
    (hχ_lc : IsLocallyConstant χ)
    (hχ_prin : ∀ x : Fˣ, χ (diagonalUnitsEmbedding h x) = 1)
    (hχ_U : ∀ v ∈ U, ∀ u : v.localFieldˣ, χ (ideleSingle k F v u) = 1) :
    ∀ a : (FunctionFieldAdeleRing k F)ˣ, χ a = 1 := by
  classical
  obtain ⟨n, hnU, _, hvan⟩ := exists_cong_kernel_of_locallyConstant h hχ_lc
    (fun v hv u _ => hχ_U v hv u)
  intro a
  let B : Finset (GlobalFunctionFieldPlace k F) := hUc.toFinset
  -- Use Weak Approximation `dense_diagonalUnits` on `B` to put `x * a` inside `congSubgroup h v (n v)`!
  let target : ∀ v : B, v.val.localFieldˣ := fun v => (ideleGroupEquiv k F a v.val)⁻¹
  let W : Set (∀ v : B, v.val.localFieldˣ) :=
    Set.univ.pi fun v => (fun u => u * ideleGroupEquiv k F a v.val) ⁻¹' (congSubgroup h v.val (n v.val) : Set v.val.localFieldˣ)
  have hW_open : IsOpen W :=
    isOpen_set_pi Set.finite_univ fun v _ =>
      (congSubgroup_open h v.val (n v.val)).preimage (continuous_id.mul continuous_const)
  have htarget_mem : target ∈ W := by
    intro v _
    change (ideleGroupEquiv k F a v.val)⁻¹ * ideleGroupEquiv k F a v.val ∈ congSubgroup h v.val (n v.val)
    rw [inv_mul_cancel]
    exact (congSubgroup h v.val (n v.val)).one_mem
  have hdense := dense_diagonalUnits (fun v : B => v.val) h Subtype.val_injective
  obtain ⟨_, hmemW, x, rfl⟩ := (mem_closure_iff.mp (hdense target)) W hW_open htarget_mem
  let a₁ := diagonalUnitsEmbedding h x * a
  have hχ_eq1 : χ a₁ = χ a := by rw [map_mul, hχ_prin, one_mul]
  -- Now `a₁` lies in `congSubgroup h v (n v)` for all `v ∈ B = Uᶜ`!
  -- Remove the finitely many places in `U` where `a₁` is not integral.
  have hfin_bad : {v : GlobalFunctionFieldPlace k F | ideleGroupEquiv k F a₁ v ∉ localUnits v}.Finite :=
    Filter.eventually_cofinite.mp (ideleGroupEquiv k F a₁).2
  let T : Finset (GlobalFunctionFieldPlace k F) := hfin_bad.toFinset.filter (fun v => v ∈ U)
  let a₂ := a₁ * (∏ v ∈ T, ideleSingle k F v (ideleGroupEquiv k F a₁ v))⁻¹
  have hχ_eq2 : χ a₂ = χ a₁ := by
    rw [map_mul, map_inv, map_prod]
    have h1 : ∏ v ∈ T, χ (ideleSingle k F v (ideleGroupEquiv k F a₁ v)) = 1 :=
      Finset.prod_eq_one fun v hv => hχ_U v (Finset.mem_filter.mp hv).2 _
    rw [h1, inv_one, mul_one]
  have ha₂_good := idele_div_finset_prod T a₁
  rw [← hχ_eq1, ← hχ_eq2]
  apply hvan a₂
  intro v
  by_cases hvU : v ∈ U
  · rw [hnU v hvU]
    have h0 : congSubgroup h v 0 = localUnits v := by ext u; simp [congSubgroup]
    rw [h0]
    by_cases hvT : v ∈ T
    · rw [ha₂_good.1 v hvT]; exact (localUnits v).one_mem
    · rw [ha₂_good.2 v hvT]
      by_contra hnot
      exact hvT (Finset.mem_filter.mpr ⟨hfin_bad.mem_toFinset.mpr hnot, hvU⟩)
  · have hvB : v ∈ B := hUc.mem_toFinset.mpr hvU
    have hvnotT : v ∉ T := fun hT => hvU (Finset.mem_filter.mp hT).2
    rw [ha₂_good.2 v hvnotT]
    have h1 := hmemW ⟨v, hvB⟩ (Set.mem_univ _)
    change (diagonalUnits (fun w : B => w.val) x ⟨v, hvB⟩) * ideleGroupEquiv k F a v ∈ congSubgroup h v (n v) at h1
    have hdiag : ideleGroupEquiv k F (diagonalUnitsEmbedding h x) v =
        diagonalUnits (fun w : B => w.val) x ⟨v, hvB⟩ := rfl
    rw [map_mul]
    change ideleGroupEquiv k F (diagonalUnitsEmbedding h x) v * ideleGroupEquiv k F a v ∈ congSubgroup h v (n v)
    rw [hdiag]
    exact h1

/-- Degree untwisting for GL1 over a global function field:
any locally constant idele class character `χ` (unramified on `U`) can be twisted
by an unramified degree character `a ↦ (ι lam0) ^ degree h a` to have finite order `M > 0`. -/
theorem gl1_degree_untwist (h : IsGlobalFunctionField k F)
    {k_alg : Type*} [Field k_alg] [IsAlgClosed k_alg] (ι : k_alg ≃+* ℂ)
    {χ : (FunctionFieldAdeleRing k F)ˣ →* ℂˣ}
    (hχ_lc : IsLocallyConstant χ)
    (hχ_prin : ∀ x : Fˣ, χ (diagonalUnitsEmbedding h x) = 1) :
    ∃ (lam0 : k_algˣ) (M : ℕ), 0 < M ∧
      ∀ a : (FunctionFieldAdeleRing k F)ˣ,
        (χ a * (Units.map ι.toMonoidHom lam0) ^ (-degree h a)) ^ M = 1 := by
  classical
  -- Step 1: Uniform finite exponent `M > 0` on all degree-0 ideles!
  have hker_open : IsOpen (χ.ker : Set (FunctionFieldAdeleRing k F)ˣ) :=
    hχ_lc {1}
  have hint_eq : integralUnits k F = level (∅ : Finset (GlobalFunctionFieldPlace k F)) ⊤ := by
    ext a
    rw [mem_level]
    simp [integralUnits, mem_fullLevel]
  have hfi : (χ.ker.subgroupOf (integralUnits k F)).FiniteIndex := by
    rw [hint_eq]
    exact finite_index_in_level ∅ ⊤ h isCompact_univ χ.ker hker_open
  let NK : ℕ := (χ.ker.subgroupOf (integralUnits k F)).index
  have hNK_pos : 0 < NK := Subgroup.index_ne_zero_of_finite |> Nat.pos_of_ne_zero
  obtain ⟨Npic, hNpic_pos, hNpic⟩ := exists_pic_zero_exponent h
  let M : ℕ := Npic * NK
  have hM_pos : 0 < M := Nat.mul_pos hNpic_pos hNK_pos
  have hdeg0_exp (a : (FunctionFieldAdeleRing k F)ˣ) (ha : degree h a = 0) : χ a ^ M = 1 := by
    obtain ⟨x, hx⟩ := hNpic (divisor h a) ha
    have hdiv_pow : divisor h (a ^ Npic) = divisor h (diagonalUnitsEmbedding h x) := by
      have hpow (y : (FunctionFieldAdeleRing k F)ˣ) (n : ℕ) : divisor h (y ^ n) = n • divisor h y := by
        induction n with
        | zero => rw [pow_zero, divisor_one, zero_smul]
        | succ n ih => rw [pow_succ, divisor_mul, ih, succ_nsmul]
      rw [hpow, hx]
    have hquot : a ^ Npic / diagonalUnitsEmbedding h x ∈ integralUnits k F :=
      (quotient_integral_iff h _ _).mpr hdiv_pow
    let u : integralUnits k F := ⟨a ^ Npic / diagonalUnitsEmbedding h x, hquot⟩
    have hu_pow : u ^ NK ∈ χ.ker.subgroupOf (integralUnits k F) := by
      have hfin : Finite (integralUnits k F ⧸ χ.ker.subgroupOf (integralUnits k F)) :=
        Subgroup.finite_quotient_of_finiteIndex
      have : Fintype (integralUnits k F ⧸ χ.ker.subgroupOf (integralUnits k F)) := Fintype.ofFinite _
      have hcard : Fintype.card (integralUnits k F ⧸ χ.ker.subgroupOf (integralUnits k F)) = NK :=
        (Nat.card_eq_fintype_card (α := integralUnits k F ⧸ χ.ker.subgroupOf (integralUnits k F))).symm
      have h1 : (QuotientGroup.mk' (χ.ker.subgroupOf (integralUnits k F)) u) ^ NK = 1 := by
        rw [← hcard]
        exact pow_card_eq_one
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
      exact h1
    have hχu : χ (u.val ^ NK) = 1 := hu_pow
    have hval : u.val = a ^ Npic * (diagonalUnitsEmbedding h x)⁻¹ := div_eq_mul_inv _ _
    rw [hval, mul_pow, map_mul, map_pow, map_pow, map_pow, map_inv, hχ_prin, inv_one, one_pow, mul_one,
      ← pow_mul] at hχu
    exact hχu
  -- Step 2: Minimal positive idele degree `d₀ > 0`!
  have hex_pos : ∃ d : ℕ, 0 < d ∧ ∃ a : (FunctionFieldAdeleRing k F)ˣ, degree h a = (d : ℤ) := by
    obtain ⟨v₀⟩ := nonempty_place h
    refine ⟨v₀.degree, degree_pos v₀ h, ideleSingle k F v₀ (uniformizerAt h v₀), ?_⟩
    rw [degree_ideleSingle, ordAt_uniformizerAt, mul_one]
  let d₀ : ℕ := Nat.find hex_pos
  have hd₀_spec := Nat.find_spec hex_pos
  have hd₀_pos : 0 < d₀ := hd₀_spec.1
  obtain ⟨a₀, ha₀⟩ := hd₀_spec.2
  have hd₀_dvd (a : (FunctionFieldAdeleRing k F)ˣ) : (d₀ : ℤ) ∣ degree h a := by
    let r : ℤ := degree h a % (d₀ : ℤ)
    let q : ℤ := degree h a / (d₀ : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hd₀_pos.ne')
    have hr_lt : r < (d₀ : ℤ) := Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hd₀_pos)
    have hr0 : r = 0 := by
      by_contra hne
      have hr_pos : 0 < r.toNat := by omega
      have hr_lt_nat : r.toNat < d₀ := by omega
      have hbad : ∃ b : (FunctionFieldAdeleRing k F)ˣ, degree h b = (r.toNat : ℤ) := by
        refine ⟨a * a₀ ^ (-q), ?_⟩
        have hdz (y : (FunctionFieldAdeleRing k F)ˣ) (n : ℤ) : degree h (y ^ n) = n * degree h y := by
          let dHom : (FunctionFieldAdeleRing k F)ˣ →* Multiplicative ℤ :=
            { toFun := fun x => Multiplicative.ofAdd (degree h x)
              map_one' := congrArg Multiplicative.ofAdd (degree_one h)
              map_mul' := fun x y => congrArg Multiplicative.ofAdd (degree_mul h x y) }
          have h1 := congrArg Multiplicative.toAdd (map_zpow dHom y n)
          simpa [dHom, toAdd_zpow, zsmul_eq_mul] using h1
        rw [degree_mul, hdz, ha₀, Int.toNat_of_nonneg hr_nn]
        have hdiv := Int.mul_ediv_add_emod (degree h a) (d₀ : ℤ)
        dsimp only [r, q]
        linarith
      exact Nat.find_min hex_pos hr_lt_nat ⟨hr_pos, hbad⟩
    exact Int.dvd_of_emod_eq_zero hr0
  -- Choose `lam0 : k_algˣ` with `(ι lam0) ^ d₀ = χ a₀`.
  let z₀ : k_algˣ := Units.map ι.symm.toMonoidHom (χ a₀)
  obtain ⟨lam0, hlam0⟩ := exists_root_units hd₀_pos z₀
  have hιlam0 : (Units.map ι.toMonoidHom lam0) ^ d₀ = χ a₀ := by
    rw [← map_pow, hlam0]
    ext
    change ι (ι.symm (χ a₀).val) = (χ a₀).val
    exact ι.apply_symm_apply _
  refine ⟨lam0, M, hM_pos, fun a => ?_⟩
  obtain ⟨q, hq⟩ := hd₀_dvd a
  let b := a * a₀ ^ (-q)
  have hb_deg : degree h b = 0 := by
    have hdz (y : (FunctionFieldAdeleRing k F)ˣ) (n : ℤ) : degree h (y ^ n) = n * degree h y := by
      let dHom : (FunctionFieldAdeleRing k F)ˣ →* Multiplicative ℤ :=
        { toFun := fun x => Multiplicative.ofAdd (degree h x)
          map_one' := congrArg Multiplicative.ofAdd (degree_one h)
          map_mul' := fun x y => congrArg Multiplicative.ofAdd (degree_mul h x y) }
      have h1 := congrArg Multiplicative.toAdd (map_zpow dHom y n)
      simpa [dHom, toAdd_zpow, zsmul_eq_mul] using h1
    rw [degree_mul, hdz, ha₀, hq]; ring
  have hχb : χ b = χ a * (Units.map ι.toMonoidHom lam0) ^ (-degree h a) := by
    rw [map_mul, map_zpow, ← hιlam0, ← zpow_natCast, ← zpow_mul, hq]
    congr 1
    rw [← mul_neg]
  rw [← hχb]
  exact hdeg0_exp b hb_deg

end IdeleSingleAndWeakApprox

section ChebotarevAndReciprocity

/-- Chebotarev faithfulness: if `η : Aut F →* k_algˣ` factors through a finite Galois
extension `L / F` and vanishes on every Frobenius lift at every place in a cofinite set `U`,
then `η = 1` on all of `Aut F`. -/
theorem galois_char_eq_one_of_frob_one
    (p : ℕ) [Fact p.Prime]
    (F k_alg : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Field k_alg]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (W : {v : ValuationSubring F // IsDiscreteValuationRing v} → ValuationSubring (AlgebraicClosure F))
    (hW : ∀ v, (W v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (U : Set {v : ValuationSubring F // IsDiscreteValuationRing v}) (hUc : Uᶜ.Finite)
    (η : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* k_algˣ)
    (hfac : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, g ∈ L.fixingSubgroup → η g = 1)
    (hfrob : ∀ v ∈ U, ∀ γ : (W v).decompositionSubgroup F,
      (∀ x : W v, (W v).valuation ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1) →
      η γ.val = 1) :
    ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, η g = 1 := by
  classical
  have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
  intro g
  let gL : L ≃ₐ[F] L := g.restrictNormal L
  obtain ⟨v, hvB, _, hT_all, _⟩ := hcheb.2.1 L gL hUc.toFinset 0
  have hvU : v ∈ U := by
    by_contra hnot
    exact hvB (hUc.mem_toFinset.mpr hnot)
  -- Lift geometric Frobenius at `W v` via `hcheb.1 v`!
  obtain ⟨_, _, _, _, hlift, _⟩ := hcheb.1 v
  obtain ⟨s, hs_stab, hs_frob⟩ := hlift (W v) (hW v)
  have hs_dec : s ∈ (W v).decompositionSubgroup F :=
    TorD.preservesVal fun x hx => (hs_stab x).mpr hx
  let sD : (W v).decompositionSubgroup F := ⟨s, hs_dec⟩
  have hsD_frob : ∀ x : W v,
      (W v).valuation ((sD⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1 := by
    intro x
    have h1 := hs_frob (s.symm x.val) (by
      have h2 := hs_stab (s.symm x.val)
      rw [AlgEquiv.apply_symm_apply] at h2
      exact h2.mp x.property)
    rw [AlgEquiv.apply_symm_apply] at h1
    change (W v).valuation (s.symm x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.val)) < 1
    rw [← Valuation.map_neg, neg_sub]
    exact h1
  -- Restrict `s` to `L`: its valuation ring `T := (W v).comap L.val` lies above `v`!
  let T : ValuationSubring L := (W v).comap L.val.toRingHom
  have hT_above : T.comap (algebraMap F L) = v.val := by
    ext x
    change algebraMap F (AlgebraicClosure F) x ∈ W v ↔ x ∈ v.val
    rw [← hW v]; rfl
  obtain ⟨_, _, a, ha⟩ := hT_all T hT_above
  let sL : L ≃ₐ[F] L := s.restrictNormal L
  have hsL_geom : (∀ x : L, sL x ∈ T ↔ x ∈ T) ∧
      ∀ x ∈ T, T.valuation ((sL x) ^ Nat.card (IsLocalRing.ResidueField v.val) - x) < 1 := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · change (sL x : AlgebraicClosure F) ∈ W v ↔ (x : AlgebraicClosure F) ∈ W v
      rw [AlgEquiv.restrictNormal_apply]
      exact hs_stab x.val
    · have h1 := hs_frob x.val hx
      have hval_eq : ((sL x) ^ Nat.card (IsLocalRing.ResidueField v.val) - x : L).val =
          (s x.val) ^ Nat.card (IsLocalRing.ResidueField v.val) - x.val := by
        simp [sL, AlgEquiv.restrictNormal_apply]
      by_cases h0 : (sL x) ^ Nat.card (IsLocalRing.ResidueField v.val) - x = 0
      · rw [h0, map_zero]; exact zero_lt_one
      · have hinv_not : ((sL x) ^ Nat.card (IsLocalRing.ResidueField v.val) - x)⁻¹ ∉ T := by
          intro hm
          change (((sL x) ^ Nat.card (IsLocalRing.ResidueField v.val) - x : L).val)⁻¹ ∈ W v at hm
          rw [hval_eq] at hm
          have hle := ((W v).valuation_le_one_iff _).mpr hm
          have h0B : (s x.val) ^ Nat.card (IsLocalRing.ResidueField v.val) - x.val ≠ 0 := by
            rw [← hval_eq]; exact fun e => h0 (Subtype.ext e)
          rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr h0B))] at hle
          exact not_lt_of_ge hle h1
        exact T.mem_nonunits_iff.mp (T.mem_nonunits_iff_or.mpr (Or.inr hinv_not))
  have hsL_conj : sL = a * gL * a⁻¹ := (ha sL).mp hsL_geom
  obtain ⟨a_lift, ha_lift⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) a
  have hdiff_fix : (a_lift * g * a_lift⁻¹)⁻¹ * s ∈ L.fixingSubgroup := by
    rw [← L.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, map_inv, ha_lift]
    change (a * gL * a⁻¹)⁻¹ * sL = 1
    rw [hsL_conj, inv_mul_cancel]
  have hηs : η s = 1 := hfrob v hvU sD hsD_frob
  have hη_diff : η ((a_lift * g * a_lift⁻¹)⁻¹ * s) = 1 := hfac _ hdiff_fix
  rw [map_mul, map_inv, map_mul, map_mul, map_inv, hηs, mul_one, inv_eq_one,
    mul_comm (η a_lift), mul_assoc, mul_inv_cancel, mul_one] at hη_diff
  exact hη_diff

end ChebotarevAndReciprocity

end
end GL1ReciprocityBridge
