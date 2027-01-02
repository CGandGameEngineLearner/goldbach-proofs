-- Adapted from community proof Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.GL1ArtinSchreierNorm.
-- Source revision 320bd10fe89b69df796163865f1c9823acce835a, original SHA256 9a1b8f946e85b34009668a84adb8ed72f976df533e0886e2de13fa57b4ce388b.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalAndReduction
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalFiltration

/-!
Local Artin-Schreier norm surjectivity:
For a global function field `F` of characteristic `p`, place `v`, `x ∈ F_v` with
`Valued.v x ≤ Valued.v ϖ⁻¹ ^ (p * kv)`, and an Artin-Schreier extension
`E = F_v(α)` (`α^p - α = x`, `[E : F_v] = p`), every unit
`u ∈ congSubgroup h v (p * kv + 1)` is a norm `Algebra.norm F_v y = u.val`
for some `y ∈ Eˣ`.
-/

namespace GL1ArtinSchreierNorm
noncomputable section

open Filter Topology
open LB4Liuxiv
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open GL1LocalAndReduction
open GL1LocalFiltration

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

private theorem intermediateField_eq_top_of_finrank_eq {K E : Type*} [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E]
    (M : IntermediateField K E) (h : Module.finrank K M = Module.finrank K E) :
    M = ⊤ := by
  have hsub : M.toSubalgebra.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq h
  ext x
  simp only [IntermediateField.mem_top, iff_true]
  have hx : x ∈ (⊤ : Submodule K E) := Submodule.mem_top
  rw [← hsub] at hx
  exact hx

set_option maxHeartbeats 400000 in
/-- Local Artin-Schreier norm surjectivity on `congSubgroup h v (p * kv + 1)`. -/
theorem artin_schreier_local_norm_surj (h : IsGlobalFunctionField k F)
    {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (v : GlobalFunctionFieldPlace k F) (kv : ℕ)
    {x : v.localField} (hx_val : Valued.v x ≤ Valued.v ((uniformizerAt h v)⁻¹).val ^ (p * kv))
    {E : Type*} [Field E] [Algebra v.localField E] [FiniteDimensional v.localField E]
    (hdeg : Module.finrank v.localField E = p)
    {α : E} (hα : α ^ p - α = algebraMap v.localField E x)
    (hα_not : ∀ a : v.localField, algebraMap v.localField E a ≠ α)
    {u : v.localFieldˣ} (hu : u ∈ congSubgroup h v (p * kv + 1)) :
    ∃ y : Eˣ, Algebra.norm v.localField y.val = u.val := by
  classical
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : CharP v.localField p :=
    charP_of_injective_algebraMap (algebraMap F v.localField).injective p
  have : CharP E p :=
    charP_of_injective_algebraMap (algebraMap v.localField E).injective p
  let K := v.localField
  let ϖ := uniformizerAt h v
  have hϖ_ne := val_uniformizerAt_ne_zero h v
  have hϖ_lt := val_uniformizerAt_lt_one h v
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hα
    let P : Polynomial E := Polynomial.X ^ p - Polynomial.X
    have hP_deg : P.natDegree = p := by
      have h1 : (Polynomial.X : Polynomial E).natDegree < ((Polynomial.X : Polynomial E) ^ p).natDegree := by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hp.out.one_lt
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have hP_ne : P ≠ 0 := fun hP0 => by rw [hP0, Polynomial.natDegree_zero] at hP_deg; exact hp.out.ne_zero hP_deg.symm
    let embZ : ZMod p →+* E := ZMod.castHom (dvd_refl p) E
    let S : Finset E := Finset.univ.image embZ
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injective _ embZ.injective, Finset.card_univ, ZMod.card]
    have hS_sub : ∀ e ∈ S, e ∈ P.roots := by
      intro e he
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow]
      have ha : a ^ p = a := by simp
      rw [ha, sub_self]
    have hα_root : α ∈ P.roots := by
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simpa [P] using hα
    have hα_in : α ∈ S := by
      by_contra hnot
      have hle := Polynomial.card_roots' P
      have hsub : (insert α S).val ≤ P.roots := by
        rw [Multiset.le_iff_subset (Finset.nodup _)]
        intro e he
        rcases Finset.mem_insert.mp he with rfl | hS'
        · exact hα_root
        · exact hS_sub e hS'
      have hcard := Multiset.card_le_card hsub
      rw [Finset.insert_val_of_notMem hnot, Multiset.card_cons, Finset.card_val, hS_card] at hcard
      rw [hP_deg] at hle
      omega
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hα_in
    exact hα_not ((ZMod.castHom (dvd_refl p) K) a) (by
      rw [← ha]
      exact DFunLike.congr_fun (Subsingleton.elim ((algebraMap K E).comp (ZMod.castHom (dvd_refl p) K)) embZ) a)
  have hα0 : α ≠ 0 := fun h0 => by
    rw [h0, zero_pow hp.out.ne_zero, sub_zero] at hα
    exact hx0 ((map_eq_zero_iff (algebraMap K E) (algebraMap K E).injective).mp hα.symm)
  let β : E := algebraMap K E x * α⁻¹
  have hβ_root : β ^ p + β ^ (p - 1) - (algebraMap K E x) ^ (p - 1) = 0 :=
    artin_schreier_beta_root hp.out.pos ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hx0) hα
  let c : K := (ϖ ^ (kv * (p - 1))).val
  have hc0 : c ≠ 0 := (ϖ ^ (kv * (p - 1))).ne_zero
  let γ : E := algebraMap K E c * β
  let d : K := (ϖ ^ (p * kv)).val * x
  have hd_int : Valued.v d ≤ 1 := by
    change Valued.v ((ϖ ^ (p * kv)).val * x) ≤ 1
    rw [map_mul, Units.val_pow_eq_pow_val, map_pow]
    have hinv : Valued.v ϖ.val ^ (p * kv) * Valued.v (ϖ⁻¹).val ^ (p * kv) = 1 := by
      rw [← mul_pow, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_pow]
    calc Valued.v ϖ.val ^ (p * kv) * Valued.v x
        ≤ Valued.v ϖ.val ^ (p * kv) * Valued.v (ϖ⁻¹).val ^ (p * kv) :=
          mul_le_mul_of_nonneg_left hx_val zero_le
      _ = 1 := hinv
  have hc_int : Valued.v c ≤ 1 := by
    change Valued.v (ϖ ^ (kv * (p - 1))).val ≤ 1
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact pow_le_one₀ zero_le hϖ_lt.le
  have hγ_eq : γ ^ p = -(algebraMap K E c) * γ ^ (p - 1) + (algebraMap K E d) ^ (p - 1) := by
    have hcp : c ^ p = c * c ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp.out.pos, pow_succ']
    have hcd : c ^ p * x ^ (p - 1) = d ^ (p - 1) := by
      change ((ϖ ^ (kv * (p - 1))).val) ^ p * x ^ (p - 1) = ((ϖ ^ (p * kv)).val * x) ^ (p - 1)
      rw [mul_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul,
        show kv * (p - 1) * p = p * kv * (p - 1) by ring]
    have hmul := congrArg (fun z : E => (algebraMap K E c) ^ p * z) hβ_root
    rw [mul_zero, mul_sub, mul_add, ← mul_pow] at hmul
    have hmid : (algebraMap K E c) ^ p * β ^ (p - 1) = (algebraMap K E c) * γ ^ (p - 1) := by
      rw [← map_pow, hcp, map_mul, mul_assoc, map_pow, ← mul_pow]
    have hrhs : (algebraMap K E c) ^ p * (algebraMap K E x) ^ (p - 1) = (algebraMap K E d) ^ (p - 1) := by
      rw [← map_pow, ← map_pow, ← map_mul, hcd, map_pow]
    rw [hmid, hrhs] at hmul
    linear_combination hmul
  have hβ_not : ∀ a : K, algebraMap K E a ≠ β := by
    intro a ha
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at ha
      have hβ0 : β ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hx0) (inv_ne_zero hα0)
      exact hβ0 ha.symm
    exact hα_not (x * a⁻¹) (by
      rw [map_mul, map_inv₀, ha]
      change algebraMap K E x * (algebraMap K E x * α⁻¹)⁻¹ = α
      rw [mul_inv, inv_inv, ← mul_assoc,
        mul_inv_cancel₀ ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hx0), one_mul])
  have hγ_not : ∀ a : K, algebraMap K E a ≠ γ := fun a ha =>
    hβ_not (c⁻¹ * a) (by
      rw [map_mul, map_inv₀, ha]
      change (algebraMap K E c)⁻¹ * (algebraMap K E c * β) = β
      rw [inv_mul_cancel_left₀ ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hc0)])
  -- Helper: any element `e ∈ E \ K` generates `E` since `[E : K] = p` is prime.
  have hgen_top (e : E) (he : ∀ a : K, algebraMap K E a ≠ e) :
      IntermediateField.adjoin K ({e} : Set E) = ⊤ := by
    have hdvd_p : Module.finrank K (IntermediateField.adjoin K ({e} : Set E)) ∣ p := by
      rw [← hdeg]
      exact ⟨Module.finrank (IntermediateField.adjoin K ({e} : Set E)) E,
        (Module.finrank_mul_finrank K (IntermediateField.adjoin K ({e} : Set E)) E).symm⟩
    rcases (Nat.dvd_prime hp.out).mp hdvd_p with h1 | hp'
    · exfalso
      have hmem : e ∈ (⊥ : IntermediateField K E) :=
        (IntermediateField.finrank_eq_one_iff.mp h1) ▸
          IntermediateField.subset_adjoin K {e} (Set.mem_singleton e)
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hmem
      exact he a ha
    · exact intermediateField_eq_top_of_finrank_eq _ (hp'.trans hdeg.symm)
  -- Norm formula: `Algebra.norm K (1 - z • β) = 1 + z - z^p * x^{p-1}` for all `z : K`!
  have hnorm_formula (z : K) :
      Algebra.norm K (1 - algebraMap K E z * β) = 1 + z - z ^ p * x ^ (p - 1) := by
    by_cases hz : z = 0
    · subst hz; simp [zero_pow hp.out.ne_zero]
    · let w : E := algebraMap K E z⁻¹ - β
      have hw_not : ∀ a : K, algebraMap K E a ≠ w := fun a ha =>
        hβ_not (z⁻¹ - a) (by rw [map_sub, ha]; simp [w])
      have hw_top : IntermediateField.adjoin K ({w} : Set E) = ⊤ := hgen_top w hw_not
      let Pβ : Polynomial K := Polynomial.X ^ p + Polynomial.X ^ (p - 1) - Polynomial.C (x ^ (p - 1))
      let Qw : Polynomial K := Pβ.comp (Polynomial.C z⁻¹ - Polynomial.X)
      let Pw : Polynomial K := Polynomial.C ((-1 : K) ^ p) * Qw
      have hPw_eval : Polynomial.aeval w Pw = 0 := by
        simp only [Pw, Qw, Pβ, map_mul, Polynomial.aeval_comp, Polynomial.aeval_sub,
          Polynomial.aeval_C, Polynomial.aeval_X]
        have hsub : algebraMap K E z⁻¹ - w = β := by simp [w]
        rw [hsub]
        simp [hβ_root]
      have hdeg_lin : (Polynomial.C z⁻¹ - Polynomial.X : Polynomial K).natDegree = 1 := by
        rw [sub_eq_add_neg, add_comm]
        have h1 : (Polynomial.C z⁻¹ : Polynomial K).natDegree < (-Polynomial.X : Polynomial K).natDegree := by simp
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1]; simp
      have hlc_lin : (Polynomial.C z⁻¹ - Polynomial.X : Polynomial K).leadingCoeff = -1 := by
        rw [sub_eq_add_neg]
        have h1 : (Polynomial.C z⁻¹ : Polynomial K).natDegree < (-Polynomial.X : Polynomial K).natDegree := by simp
        rw [Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree h1)]; simp
      have hdeg_tail : (Polynomial.X ^ (p - 1) - Polynomial.C (x ^ (p - 1)) : Polynomial K).natDegree <
          (Polynomial.X ^ p : Polynomial K).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
        · rw [Polynomial.natDegree_X_pow]; exact Nat.sub_lt hp.out.pos Nat.zero_lt_one
        · rw [Polynomial.natDegree_C]; exact hp.out.pos
      have hPβ_rew : Pβ = Polynomial.X ^ p + (Polynomial.X ^ (p - 1) - Polynomial.C (x ^ (p - 1))) := by
        simp [Pβ, add_sub_assoc]
      have hPβ_deg : Pβ.natDegree = p := by
        rw [hPβ_rew, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_tail, Polynomial.natDegree_X_pow]
      have hPβ_monic : Pβ.Monic := by
        rw [hPβ_rew]
        exact (Polynomial.monic_X_pow p).add_of_left (Polynomial.degree_lt_degree hdeg_tail)
      have hQw_deg : Qw.natDegree = p := by
        rw [show Qw = Pβ.comp (Polynomial.C z⁻¹ - Polynomial.X) from rfl,
          Polynomial.natDegree_comp, hPβ_deg, hdeg_lin, mul_one]
      have hQw_lc : Qw.leadingCoeff = (-1 : K) ^ p := by
        rw [show Qw = Pβ.comp (Polynomial.C z⁻¹ - Polynomial.X) from rfl,
          Polynomial.leadingCoeff_comp (by rw [hdeg_lin]; omega), hPβ_monic.leadingCoeff,
          one_mul, hlc_lin, hPβ_deg]
      have hPw_monic : Pw.Monic := by
        rw [Polynomial.Monic, show Pw = Polynomial.C ((-1 : K) ^ p) * Qw from rfl,
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hQw_lc, ← mul_pow,
          neg_mul_neg, one_mul, one_pow]
      have hPw_deg : Pw.natDegree = p := by
        rw [show Pw = Polynomial.C ((-1 : K) ^ p) * Qw from rfl,
          Polynomial.natDegree_C_mul (pow_ne_zero p (by norm_num : (-1 : K) ≠ 0)), hQw_deg]
      have hmin_w : minpoly K w = Pw := by
        have hdeg_mw : (minpoly K w).natDegree = p := by
          rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral w), hw_top,
            IntermediateField.finrank_top', hdeg]
        exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
          (minpoly.monic (Algebra.IsIntegral.isIntegral w)) hPw_monic
          (minpoly.dvd K w hPw_eval) (by omega)).symm
      let pbw : PowerBasis K E :=
        (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral w)).map
          ((IntermediateField.equivOfEq hw_top).trans IntermediateField.topEquiv)
      have hpbw_gen : pbw.gen = w := rfl
      have hpbw_dim : pbw.dim = p := by rw [← pbw.finrank, hdeg]
      have hnorm_w : Algebra.norm K w = (z⁻¹) ^ p + (z⁻¹) ^ (p - 1) - x ^ (p - 1) := by
        rw [← hpbw_gen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pbw, hpbw_gen, hmin_w, hpbw_dim]
        simp only [Pw, Polynomial.coeff_C_mul]
        rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp [Qw, Pβ]
      have hfact : 1 - algebraMap K E z * β = algebraMap K E z * w := by
        simp only [w, mul_sub, ← map_mul, mul_inv_cancel₀ hz, map_one]
      rw [hfact, map_mul, Algebra.norm_algebraMap, hdeg, hnorm_w]
      exact artin_schreier_poly_eval hp.out.pos x z hz
  -- Power basis of `E / K` generated by the integral element `γ`.
  have hγ_top : IntermediateField.adjoin K ({γ} : Set E) = ⊤ := hgen_top γ hγ_not
  let pb : PowerBasis K E :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral γ)).map
      ((IntermediateField.equivOfEq hγ_top).trans IntermediateField.topEquiv)
  have hpb_dim : pb.dim = p := by rw [← pb.finrank, hdeg]
  have hpb_gen : pb.gen = γ := rfl
  -- `O_v`-lattice `R := {e : E | ∀ i, Valued.v (pb.basis.repr e i) ≤ 1}`!
  let R : Set E := {e : E | ∀ i : Fin pb.dim, Valued.v (pb.basis.repr e i) ≤ 1}
  have hR_add : ∀ {a b : E}, a ∈ R → b ∈ R → a + b ∈ R := fun ha hb i => by
    rw [map_add, Finsupp.add_apply]
    exact (Valued.v.map_add _ _).trans (max_le (ha i) (hb i))
  have hR_smul : ∀ {r : K} {a : E}, Valued.v r ≤ 1 → a ∈ R → r • a ∈ R := fun hr ha i => by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left zero_le hr).trans (ha i)
  have hR_basis (j : Fin pb.dim) : pb.basis j ∈ R := fun i => by
    rw [pb.basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  have hR_one : (1 : E) ∈ R := by
    have h0lt : 0 < pb.dim := hpb_dim ▸ hp.out.pos
    have h1 : (1 : E) = pb.basis ⟨0, h0lt⟩ := by simp [pb.basis_eq_pow]
    rw [h1]; exact hR_basis ⟨0, h0lt⟩
  have hR_γ_pow_p : γ ^ p ∈ R := by
    have hp1lt : p - 1 < pb.dim := by rw [hpb_dim]; exact Nat.sub_lt hp.out.pos Nat.zero_lt_one
    rw [hγ_eq]
    refine hR_add ?_ ?_
    · have h1 : -(algebraMap K E c) * γ ^ (p - 1) = (-c) • pb.basis ⟨p - 1, hp1lt⟩ := by
        rw [pb.basis_eq_pow, hpb_gen, Algebra.smul_def, map_neg]
      rw [h1]
      exact hR_smul (by rw [Valuation.map_neg]; exact hc_int) (hR_basis ⟨p - 1, hp1lt⟩)
    · have h2 : (algebraMap K E d) ^ (p - 1) = (d ^ (p - 1)) • (1 : E) := by
        rw [Algebra.smul_def, map_pow, mul_one]
      rw [h2]
      exact hR_smul (by rw [map_pow]; exact pow_le_one₀ zero_le hd_int) hR_one
  have hR_mul_γ : ∀ {a : E}, a ∈ R → a * γ ∈ R := by
    intro a ha
    rw [← pb.basis.sum_repr a, Finset.sum_mul]
    have hsum_R : ∀ (T : Finset (Fin pb.dim)),
        (∀ j ∈ T, (pb.basis.repr a j • pb.basis j) * γ ∈ R) →
        (∑ j ∈ T, (pb.basis.repr a j • pb.basis j) * γ) ∈ R := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _ i; simp
      | insert j T hj ih =>
        intro hT; rw [Finset.sum_insert hj]
        exact hR_add (hT j (Finset.mem_insert_self _ _))
          (ih fun k hk => hT k (Finset.mem_insert_of_mem hk))
    apply hsum_R
    intro j _
    rw [smul_mul_assoc]
    refine hR_smul (ha j) ?_
    rw [pb.basis_eq_pow, hpb_gen, ← pow_succ]
    by_cases hlt : j.val + 1 < pb.dim
    · have heq : γ ^ (j.val + 1) = pb.basis ⟨j.val + 1, hlt⟩ := by simp [pb.basis_eq_pow, hpb_gen]
      rw [heq]; exact hR_basis ⟨j.val + 1, hlt⟩
    · have heq : j.val + 1 = p := by omega
      rw [heq]; exact hR_γ_pow_p
  -- Inductive Hensel step on `congSubgroup h v n` (`n ≥ p * kv + 1`).
  have hstep (n : ℕ) (hn : p * kv + 1 ≤ n) (w : Kˣ) (hw : w ∈ congSubgroup h v n) :
      let z : K := w.val - 1
      let y : K := z / c
      let nm : K := Algebra.norm K (1 - y • γ)
      ∃ (hnm : nm ≠ 0),
        Valued.v y ≤ Valued.v ϖ.val ^ (n - kv * (p - 1)) ∧
        w * (Units.mk0 nm hnm)⁻¹ ∈ congSubgroup h v (n + 1) := by
    intro z y nm
    have hyγ : y • γ = algebraMap K E z * β := by
      rw [Algebra.smul_def, show γ = algebraMap K E c * β from rfl, ← mul_assoc, ← map_mul,
        div_mul_cancel₀ _ hc0]
    have hnm_eq : nm = w.val - z ^ p * x ^ (p - 1) := by
      change Algebra.norm K (1 - y • γ) = w.val - z ^ p * x ^ (p - 1)
      rw [hyγ, hnorm_formula z]
      simp [z]
    have hz_le : Valued.v z ≤ Valued.v ϖ.val ^ n := hw.2 (by omega)
    have hzx_le : Valued.v (z ^ p * x ^ (p - 1)) ≤ Valued.v ϖ.val ^ (n + 1) := by
      rw [map_mul, map_pow, map_pow]
      have h1 : Valued.v z ^ p ≤ Valued.v ϖ.val ^ (n * p) := by
        rw [pow_mul]; exact pow_le_pow_left' hz_le p
      have h2 : Valued.v x ^ (p - 1) ≤ Valued.v (ϖ⁻¹).val ^ (p * kv * (p - 1)) := by
        rw [pow_mul]; exact pow_le_pow_left' hx_val (p - 1)
      have hle_exp : n + 1 + p * kv * (p - 1) ≤ n * p := by
        have hp2 : 2 ≤ p := hp.out.two_le
        have : p - 1 ≤ (p - 1) * (n - p * kv) := by
          have : 1 ≤ n - p * kv := by omega
          nlinarith
        have hnp : n * p = n + (p - 1) * n := by
          have h1 : p = 1 + (p - 1) := by omega
          calc n * p = n * (1 + (p - 1)) := congrArg (n * ·) h1
            _ = n + (p - 1) * n := by rw [mul_add, mul_one, mul_comm n (p - 1)]
        have hmul_sub : (p - 1) * (n - p * kv) + (p - 1) * (p * kv) = (p - 1) * n := by
          rw [← mul_add, Nat.sub_add_cancel (by omega)]
        have hcomm : p * kv * (p - 1) = (p - 1) * (p * kv) := by ring
        omega
      have hcancel : Valued.v ϖ.val ^ (n * p) * Valued.v (ϖ⁻¹).val ^ (p * kv * (p - 1)) ≤
          Valued.v ϖ.val ^ (n + 1) := by
        have hsplit : n * p = (n * p - p * kv * (p - 1)) + p * kv * (p - 1) :=
          (Nat.sub_add_cancel (by omega)).symm
        rw [hsplit, pow_add, mul_assoc]
        have hinv : Valued.v ϖ.val ^ (p * kv * (p - 1)) * Valued.v (ϖ⁻¹).val ^ (p * kv * (p - 1)) = 1 := by
          rw [← mul_pow, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_pow]
        rw [hinv, mul_one]
        exact pow_le_pow_of_le_one zero_le hϖ_lt.le (by omega)
      exact (mul_le_mul' h1 h2).trans hcancel
    have hzx_lt : Valued.v (z ^ p * x ^ (p - 1)) < 1 :=
      hzx_le.trans_lt (pow_lt_one₀ zero_le hϖ_lt (Nat.succ_ne_zero n))
    have hw1 : Valued.v w.val = 1 := (mem_localUnits_iff_val h v w).mp hw.1
    have hnm_val : Valued.v nm = 1 := by
      rw [hnm_eq, sub_eq_add_neg, add_comm,
        Valued.v.map_add_eq_of_lt_right (by rw [Valuation.map_neg, hw1]; exact hzx_lt), hw1]
    have hnm0 : nm ≠ 0 := fun h0 => zero_ne_one (by rw [← hnm_val, h0, map_zero])
    refine ⟨hnm0, ?_, ?_⟩
    · rw [show y = z / c from rfl, map_div₀]
      have hvc : Valued.v c = Valued.v ϖ.val ^ (kv * (p - 1)) := by
        change Valued.v (ϖ ^ (kv * (p - 1))).val = _
        rw [Units.val_pow_eq_pow_val, map_pow]
      have hle_k : kv * (p - 1) ≤ n := by
        have : kv * (p - 1) ≤ kv * p := Nat.mul_le_mul_left kv (Nat.sub_le p 1)
        linarith
      rw [hvc, val_div_le_iff (pow_ne_zero _ hϖ_ne), ← pow_add, Nat.sub_add_cancel hle_k]
      exact hz_le
    · have hnm_u : Units.mk0 nm hnm0 ∈ localUnits v :=
        (mem_localUnits_iff_val h v _).mpr hnm_val
      refine ⟨(localUnits v).mul_mem hw.1 ((localUnits v).inv_mem hnm_u), fun _ => ?_⟩
      have hdiff : (w * (Units.mk0 nm hnm0)⁻¹).val - 1 =
          (z ^ p * x ^ (p - 1)) * ((Units.mk0 nm hnm0)⁻¹).val := by
        have h1 : nm * ((Units.mk0 nm hnm0)⁻¹).val = 1 := (Units.mk0 nm hnm0).mul_inv
        rw [Units.val_mul]
        calc w.val * ((Units.mk0 nm hnm0)⁻¹).val - 1
            = w.val * ((Units.mk0 nm hnm0)⁻¹).val - nm * ((Units.mk0 nm hnm0)⁻¹).val := by rw [h1]
          _ = (w.val - nm) * ((Units.mk0 nm hnm0)⁻¹).val := (sub_mul _ _ _).symm
          _ = (z ^ p * x ^ (p - 1)) * ((Units.mk0 nm hnm0)⁻¹).val := by
              congr 1; rw [hnm_eq, sub_sub_cancel]
      rw [hdiff, map_mul, (mem_localUnits_iff_val h v _).mp ((localUnits v).inv_mem hnm_u), mul_one]
      exact hzx_le
  -- Construct `(P_m, u_m)` recursively with `P_m ∈ R`, `u_m ∈ U (p * kv + 1 + m)`, `Nm(P_m) * u_m = u`.
  let state := fun (m : ℕ) => {q : E × Kˣ //
    q.1 ∈ R ∧ q.2 ∈ congSubgroup h v (p * kv + 1 + m) ∧
    Algebra.norm K q.1 * q.2.val = u.val}
  let seqState : ∀ m : ℕ, state m :=
    Nat.rec ⟨(1, u), hR_one, hu, by simp⟩ fun m prev =>
      let z := prev.val.2.val - 1
      let y := z / c
      have hs := hstep (p * kv + 1 + m) (by omega) prev.val.2 prev.property.2.1
      let hnm : Algebra.norm K (1 - y • γ) ≠ 0 := hs.choose
      have hsp := hs.choose_spec
      ⟨(prev.val.1 * (1 - y • γ), prev.val.2 * (Units.mk0 _ hnm)⁻¹),
        by
          have heq : prev.val.1 * (1 - y • γ) = prev.val.1 + (-y) • (prev.val.1 * γ) := by
            rw [mul_sub, mul_one, mul_smul_comm, sub_eq_add_neg, neg_smul]
          rw [heq]
          have hy_le : Valued.v y ≤ 1 := hsp.1.trans (pow_le_one₀ zero_le hϖ_lt.le)
          exact hR_add prev.property.1 (hR_smul (by rw [Valuation.map_neg]; exact hy_le) (hR_mul_γ prev.property.1)),
        hsp.2,
        by
          rw [map_mul, Units.val_mul, Units.val_inv_eq_inv_val]
          change Algebra.norm K prev.val.1 * Algebra.norm K (1 - y • γ) *
            (prev.val.2.val * (Algebra.norm K (1 - y • γ))⁻¹) = u.val
          rw [show Algebra.norm K prev.val.1 * Algebra.norm K (1 - y • γ) *
              (prev.val.2.val * (Algebra.norm K (1 - y • γ))⁻¹) =
              (Algebra.norm K prev.val.1 * prev.val.2.val) *
              (Algebra.norm K (1 - y • γ) * (Algebra.norm K (1 - y • γ))⁻¹) by ring,
            mul_inv_cancel₀ hnm, mul_one, prev.property.2.2]⟩
  -- Each basis coordinate of `P_m` is Cauchy in `K`!
  have hcoord_cauchy (i : Fin pb.dim) :
      CauchySeq (fun m => pb.basis.repr (seqState m).val.1 i) := by
    rw [(Valued.hasBasis_uniformity v.localField v.valSubring.ValueGroup).cauchySeq_iff]
    intro γ₀ _
    obtain ⟨N, _, hN_lt⟩ := exists_unif_pow_lt_restrict h v γ₀
    have hstep_diff (m : ℕ) :
        Valued.v (pb.basis.repr (seqState (m + 1)).val.1 i - pb.basis.repr (seqState m).val.1 i) ≤
          Valued.v ϖ.val ^ (m + 1) := by
      let y := ((seqState m).val.2.val - 1) / c
      have hs := hstep (p * kv + 1 + m) (by omega) (seqState m).val.2 (seqState m).property.2.1
      have hdiff : (seqState (m + 1)).val.1 - (seqState m).val.1 = (-y) • ((seqState m).val.1 * γ) := by
        change (seqState m).val.1 * (1 - y • γ) - (seqState m).val.1 = _
        rw [mul_sub, mul_one, mul_smul_comm, sub_sub_cancel_left, neg_smul]
      rw [← Finsupp.sub_apply, ← map_sub, hdiff, map_smul, Finsupp.smul_apply, smul_eq_mul,
        map_mul, Valuation.map_neg]
      have hR_prod := hR_mul_γ (seqState m).property.1 i
      have hy_le : Valued.v y ≤ Valued.v ϖ.val ^ (m + 1) := by
        refine hs.choose_spec.1.trans (pow_le_pow_of_le_one zero_le hϖ_lt.le ?_)
        have : kv * (p - 1) ≤ p * kv := by
          have : kv * (p - 1) ≤ kv * p := Nat.mul_le_mul_left kv (Nat.sub_le p 1)
          linarith
        omega
      exact (mul_le_of_le_one_right zero_le hR_prod).trans hy_le
    have hle_diff : ∀ m n, N ≤ m → m ≤ n →
        Valued.v (pb.basis.repr (seqState n).val.1 i - pb.basis.repr (seqState m).val.1 i) ≤
          Valued.v ϖ.val ^ N := by
      intro m n hm hmn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      induction d with
      | zero => simp
      | succ d ih =>
        have hdecomp : pb.basis.repr (seqState (m + (d + 1))).val.1 i - pb.basis.repr (seqState m).val.1 i =
            (pb.basis.repr (seqState (m + d + 1)).val.1 i - pb.basis.repr (seqState (m + d)).val.1 i) +
            (pb.basis.repr (seqState (m + d)).val.1 i - pb.basis.repr (seqState m).val.1 i) :=
          (sub_add_sub_cancel _ _ _).symm
        rw [hdecomp]
        refine (Valued.v.map_add _ _).trans (max_le ?_ (ih (Nat.le_add_right m d)))
        exact (hstep_diff (m + d)).trans (pow_le_pow_of_le_one zero_le hϖ_lt.le (by omega))
    refine ⟨N, fun m hm n hn => ?_⟩
    change Valued.v.restrict (pb.basis.repr (seqState n).val.1 i - pb.basis.repr (seqState m).val.1 i) < γ₀.val
    apply hN_lt
    rcases le_total m n with hmn | hnm
    · exact hle_diff m n hm hmn
    · rw [← Valuation.map_neg, neg_sub]
      exact hle_diff n m hn hnm
  choose lim_c hlim_c using fun i : Fin pb.dim => cauchySeq_tendsto_of_complete (hcoord_cauchy i)
  let P : E := ∑ i : Fin pb.dim, lim_c i • pb.basis i
  let M_i (i : Fin pb.dim) : Matrix (Fin pb.dim) (Fin pb.dim) K :=
    Algebra.leftMulMatrix pb.basis (pb.basis i)
  have hnorm_det (t : Fin pb.dim → K) :
      Algebra.norm K (∑ i : Fin pb.dim, t i • pb.basis i) =
        (∑ i : Fin pb.dim, t i • M_i i).det := by
    rw [Algebra.norm_eq_matrix_det pb.basis, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul]
  have hcont_det : Continuous (fun t : Fin pb.dim → K => (∑ i : Fin pb.dim, t i • M_i i).det) := by
    apply Continuous.matrix_det
    have hsum_cont : ∀ (T : Finset (Fin pb.dim)),
        Continuous (fun t : Fin pb.dim → K => ∑ i ∈ T, t i • M_i i) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_apply a).smul continuous_const).add ih
    exact hsum_cont Finset.univ
  have htend_vec : Tendsto (fun m => fun i : Fin pb.dim => pb.basis.repr (seqState m).val.1 i)
      atTop (𝓝 lim_c) := tendsto_pi_nhds.mpr hlim_c
  have hnorm_tend : Tendsto (fun m => Algebra.norm K (seqState m).val.1) atTop (𝓝 (Algebra.norm K P)) := by
    have h1 := hcont_det.continuousAt.tendsto.comp htend_vec
    have heq_m (m : ℕ) : Algebra.norm K (seqState m).val.1 =
        (∑ i : Fin pb.dim, pb.basis.repr (seqState m).val.1 i • M_i i).det := by
      rw [← hnorm_det, pb.basis.sum_repr]
    simp_rw [heq_m]
    rw [show Algebra.norm K P = (∑ i : Fin pb.dim, lim_c i • M_i i).det from hnorm_det lim_c]
    exact h1
  have hu_tend : Tendsto (fun m => (seqState m).val.2.val) atTop (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff,
      (Valued.hasBasis_nhds_zero v.localField v.valSubring.ValueGroup).tendsto_right_iff]
    intro γ₀ _
    obtain ⟨N, _, hN_lt⟩ := exists_unif_pow_lt_restrict h v γ₀
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    exact hN_lt _ (((seqState m).property.2.1.2 (by omega)).trans
      (pow_le_pow_of_le_one zero_le hϖ_lt.le (by omega)))
  have hprod_tend : Tendsto (fun m => Algebra.norm K (seqState m).val.1 * (seqState m).val.2.val)
      atTop (𝓝 (Algebra.norm K P * 1)) := hnorm_tend.mul hu_tend
  have hconst : ∀ m, Algebra.norm K (seqState m).val.1 * (seqState m).val.2.val = u.val :=
    fun m => (seqState m).property.2.2
  simp_rw [hconst, mul_one] at hprod_tend
  have hnorm_P : Algebra.norm K P = u.val :=
    (tendsto_nhds_unique tendsto_const_nhds hprod_tend).symm
  have hP0 : P ≠ 0 := fun h0 => u.ne_zero (by rw [← hnorm_P, h0, Algebra.norm_zero])
  exact ⟨Units.mk0 P hP0, hnorm_P⟩

end
end GL1ArtinSchreierNorm
