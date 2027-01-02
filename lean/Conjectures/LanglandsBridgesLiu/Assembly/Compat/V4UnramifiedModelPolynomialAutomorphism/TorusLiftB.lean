-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.TorusLiftB.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 7892fde4bc93724d22ff21886d36c96633d32f9e4bf4f8175b60a05ba0615183.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.TorusLift

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- Expanding `f ∈ OL[σ]` in an `O`-free basis `b : ι_b → OL` of `OL` with `D`-linearly independent
elements proves `J' := Ideal.map (map j) J` equals `{f | ∀ x : H, eval₂ inclL (emb x) f = 0}`! -/
theorem ideal_map_j_and_vanIdeal
    {E D L : Type} [Field E] [Field D] [Field L]
    {O OL : Type} [CommRing O] [IsDomain O] [CommRing OL] [IsDomain OL]
    (i_O_D : O →+* D) (i_D_E : D →+* E) (i_D_L : D →+* L) (i_L_E : L →+* E)
    (i_OL_L : OL →+* L) (j : O →+* OL)
    (hcomm_DE : ∀ x : D, i_L_E (i_D_L x) = i_D_E x)
    (hcomm_OL : ∀ x : O, i_OL_L (j x) = i_D_L (i_O_D x))
    (hi_O_D : Function.Injective i_O_D) (hi_D_E : Function.Injective i_D_E)
    (hi_OL_L : Function.Injective i_OL_L) (hi_L_E : Function.Injective i_L_E)
    (hL_frac : ∀ x : L, ∃ a b : OL, b ≠ 0 ∧ x = i_OL_L a / i_OL_L b)
    {ι_b : Type} [Fintype ι_b] (b : ι_b → OL)
    (hb_coord : ∀ x : OL, ∃ c : ι_b → O, x = ∑ i : ι_b, j (c i) * b i)
    (hb_li : ∀ c : ι_b → D, ∑ i : ι_b, i_D_E (c i) * i_L_E (i_OL_L (b i)) = 0 → ∀ i, c i = 0)
    {H σ : Type} (embD : H → σ → D)
    (J : Ideal (MvPolynomial σ O))
    (hJ_iff : ∀ f : MvPolynomial σ O, f ∈ J ↔ ∀ x : H, eval₂ i_O_D (embD x) f = 0) :
    let inclL : OL →+* E := i_L_E.comp i_OL_L
    let emb : H → σ → E := fun x z => i_D_E (embD x z)
    let J' : Ideal (MvPolynomial σ OL) := Ideal.map (MvPolynomial.map j) J
    (∀ f : MvPolynomial σ OL, f ∈ J' ↔ ∀ x : H, eval₂ inclL (emb x) f = 0) ∧
    (∀ {πL : OL}, πL ≠ 0 → ∀ g : MvPolynomial σ OL, C πL * g ∈ J' → g ∈ J') ∧
    (∀ p : MvPolynomial σ E, (∀ x : H, eval (emb x) p = 0) →
      p ∈ Ideal.map (MvPolynomial.map inclL) J') := by
  classical
  intro inclL emb J'
  have hcomm_j : ∀ a : O, inclL (j a) = i_D_E (i_O_D a) := fun a => by
    change i_L_E (i_OL_L (j a)) = i_D_E (i_O_D a)
    rw [hcomm_OL, hcomm_DE]
  have hJ'_iff : ∀ f : MvPolynomial σ OL, f ∈ J' ↔ ∀ x : H, eval₂ inclL (emb x) f = 0 := by
    intro f; constructor
    · intro hf x
      refine Submodule.span_induction ?_ (by simp) ?_ ?_ hf
      · rintro _ ⟨g, hg, rfl⟩
        rw [eval₂_map]
        have hcomp : inclL.comp j = i_D_E.comp i_O_D := RingHom.ext hcomm_j
        rw [hcomp]
        have := congrArg i_D_E ((hJ_iff g).mp hg x)
        rw [map_zero] at this
        rw [← this]
        exact (MvPolynomial.hom_eval₂ g i_O_D i_D_E (embD x)).symm
      · intro a b _ _ ha hb; rw [eval₂_add, ha, hb, add_zero]
      · intro r a _ ha; rw [smul_eq_mul, eval₂_mul, ha, mul_zero]
    · intro hf
      have hc_ex : ∀ μ : σ →₀ ℕ, ∃ c : ι_b → O, f.coeff μ = ∑ i : ι_b, j (c i) * b i :=
        fun μ => hb_coord (f.coeff μ)
      choose c hc using hc_ex
      let fi : ι_b → MvPolynomial σ O := fun i => ∑ μ ∈ f.support, monomial μ (c μ i)
      have hf_eq : f = ∑ i : ι_b, C (b i) * MvPolynomial.map j (fi i) := by
        ext μ; rw [coeff_sum]
        by_cases hμ : μ ∈ f.support
        · rw [hc μ]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_C_mul, coeff_map, mul_comm (b i)]
          congr 1; congr 1
          dsimp only [fi]; rw [coeff_sum, Finset.sum_eq_single μ]
          · simp [coeff_monomial]
          · intro ν _ hne; simp [coeff_monomial, hne]
          · intro h; exact (h hμ).elim
        · rw [notMem_support_iff.mp hμ]
          symm; refine Finset.sum_eq_zero fun i _ => ?_
          rw [coeff_C_mul, coeff_map]
          have h0 : (fi i).coeff μ = 0 := by
            dsimp only [fi]; rw [coeff_sum]
            exact Finset.sum_eq_zero fun ν hν => by
              simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]
          rw [h0, map_zero, mul_zero]
      have hfi_mem : ∀ i : ι_b, fi i ∈ J := fun i => by
        rw [hJ_iff]; intro x
        have h0 := hf x
        rw [hf_eq] at h0
        change eval₂Hom inclL (emb x) _ = 0 at h0
        rw [map_sum] at h0
        have hsum0 : ∑ l : ι_b, i_D_E (eval₂ i_O_D (embD x) (fi l)) * i_L_E (i_OL_L (b l)) = 0 := by
          refine Eq.trans ?_ h0
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul, coe_eval₂Hom, eval₂_C, eval₂_map]
          have hcomp : inclL.comp j = i_D_E.comp i_O_D := RingHom.ext hcomm_j
          rw [hcomp, mul_comm]; congr 1
          exact MvPolynomial.hom_eval₂ (fi l) i_O_D i_D_E (embD x)
        exact hb_li (fun l => eval₂ i_O_D (embD x) (fi l)) hsum0 i
      rw [hf_eq]
      exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hfi_mem i))
  have htf : ∀ {πL : OL}, πL ≠ 0 → ∀ g : MvPolynomial σ OL, C πL * g ∈ J' → g ∈ J' := by
    intro πL hπL g hg
    rw [hJ'_iff] at hg ⊢
    intro x
    have h0 := hg x
    rw [eval₂_mul, eval₂_C] at h0
    have hne : inclL πL ≠ 0 := fun hz =>
      hπL (hi_OL_L (hi_L_E (by simpa [inclL] using hz)))
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hvan : ∀ p : MvPolynomial σ E, (∀ x : H, eval (emb x) p = 0) →
      p ∈ Ideal.map (MvPolynomial.map inclL) J' := by
    intro p hp
    letI : Algebra L E := i_L_E.toAlgebra
    let B_L := Module.Basis.ofVectorSpace L E
    let T : Finset (Module.Basis.ofVectorSpaceIndex L E) :=
      p.support.biUnion fun μ => (B_L.repr (p.coeff μ)).support
    let cL : Module.Basis.ofVectorSpaceIndex L E → MvPolynomial σ L :=
      fun α => ∑ μ ∈ p.support, monomial μ (B_L.repr (p.coeff μ) α)
    have hp_eq : p = ∑ α ∈ T, C (B_L α) * MvPolynomial.map i_L_E (cL α) := by
      ext μ; rw [coeff_sum]
      by_cases hμ : μ ∈ p.support
      · have hsum := (B_L.linearCombination_repr (p.coeff μ)).symm
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
        have hsub : (B_L.repr (p.coeff μ)).support ⊆ T :=
          fun α hα => Finset.mem_biUnion.mpr ⟨μ, hμ, hα⟩
        conv_lhs => rw [hsum]
        rw [Finset.sum_subset hsub (fun α _ hα => by
          rw [Finsupp.notMem_support_iff.mp hα, zero_smul])]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Algebra.smul_def, mul_comm, coeff_C_mul, coeff_map]
        congr 1; congr 1
        dsimp only [cL]; rw [coeff_sum, Finset.sum_eq_single μ]
        · simp [coeff_monomial]
        · intro ν _ hne; simp [coeff_monomial, hne]
        · intro h; exact (h hμ).elim
      · rw [notMem_support_iff.mp hμ]
        symm; refine Finset.sum_eq_zero fun α _ => ?_
        rw [coeff_C_mul, coeff_map]
        have h0 : (cL α).coeff μ = 0 := by
          dsimp only [cL]; rw [coeff_sum]
          exact Finset.sum_eq_zero fun ν hν => by
            simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]
        rw [h0, map_zero, mul_zero]
    have hcL_zero : ∀ α ∈ T, ∀ x : H, eval₂ i_L_E (emb x) (MvPolynomial.map (RingHom.id L) (cL α)) = 0 := by
      intro α hα x
      have h0 := hp x
      rw [hp_eq, map_sum] at h0
      have hsum0 : ∑ β ∈ T, (eval₂ (RingHom.id L) (fun z => i_D_L (embD x z)) (cL β)) • B_L β = 0 := by
        refine Eq.trans ?_ h0
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [map_mul, eval_C, eval_map, Algebra.smul_def, mul_comm]
        congr 1
        have hemb : emb x = fun z => i_L_E (i_D_L (embD x z)) := funext fun z => (hcomm_DE _).symm
        rw [hemb]
        exact MvPolynomial.hom_eval₂ (cL β) (RingHom.id L) i_L_E (fun z => i_D_L (embD x z))
      have hzero := (linearIndependent_iff'.mp B_L.linearIndependent) T _ hsum0 α hα
      rw [MvPolynomial.map_id]
      have hemb : emb x = fun z => i_L_E (i_D_L (embD x z)) := funext fun z => (hcomm_DE _).symm
      rw [hemb]
      change eval₂ (i_L_E.comp (RingHom.id L)) _ (cL α) = 0
      rw [← MvPolynomial.hom_eval₂, hzero, map_zero]
    rw [hp_eq]
    refine sum_mem fun α hα => Ideal.mul_mem_left _ _ ?_
    -- Clear denominators of `cL α` from `L` to `OL`!
    have hden_ex : ∀ μ : σ →₀ ℕ, ∃ a b : OL, b ≠ 0 ∧ (cL α).coeff μ = i_OL_L a / i_OL_L b :=
      fun μ => hL_frac ((cL α).coeff μ)
    choose num den hden_ne hfrac using hden_ex
    let D_all : OL := ∏ μ ∈ (cL α).support, den μ
    have hD_ne : D_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun μ _ => hden_ne μ
    have hD_L_ne : i_OL_L D_all ≠ 0 := fun h0 =>
      hD_ne (hi_OL_L (by rwa [map_zero]))
    let q_OL : MvPolynomial σ OL :=
      ∑ μ ∈ (cL α).support, monomial μ (num μ * ∏ ν ∈ (cL α).support.erase μ, den ν)
    have hq_map : MvPolynomial.map i_OL_L q_OL = C (i_OL_L D_all) * cL α := by
      ext μ; rw [coeff_map, coeff_C_mul]
      by_cases hμ : μ ∈ (cL α).support
      · dsimp only [q_OL]; rw [coeff_sum, Finset.sum_eq_single μ]
        · simp only [coeff_monomial, ite_true, map_mul, map_prod]
          have hD_split : i_OL_L D_all = i_OL_L (den μ) * ∏ ν ∈ (cL α).support.erase μ, i_OL_L (den ν) := by
            rw [← map_prod, ← map_mul]; congr 1
            exact (Finset.mul_prod_erase (cL α).support den hμ).symm
          have hden0 : i_OL_L (den μ) ≠ 0 := fun h0 => by
            have := hfrac μ; rw [h0, div_zero] at this
            exact mem_support_iff.mp hμ this
          rw [hD_split, hfrac μ]; field_simp [hden0]
        · intro ν _ hne; simp [coeff_monomial, hne]
        · intro h; exact (h hμ).elim
      · rw [notMem_support_iff.mp hμ, mul_zero]
        dsimp only [q_OL]; rw [coeff_sum, Finset.sum_eq_zero]
        · simp
        · intro ν hν; simp [coeff_monomial, show ν ≠ μ from fun h => hμ (h ▸ hν)]
    have hq_J' : q_OL ∈ J' := by
      rw [hJ'_iff]; intro x
      have h0 := hcL_zero α hα x
      rw [MvPolynomial.map_id] at h0
      have h1 : eval₂ inclL (emb x) q_OL = eval₂ i_L_E (emb x) (MvPolynomial.map i_OL_L q_OL) := by
        change eval₂ (i_L_E.comp i_OL_L) (emb x) q_OL = _
        exact (MvPolynomial.eval₂_map i_OL_L (emb x) i_L_E q_OL).symm
      rw [h1, hq_map, eval₂_mul, eval₂_C, h0, mul_zero]
    have hmap_eq : MvPolynomial.map i_L_E (cL α) =
        C (inclL D_all)⁻¹ * MvPolynomial.map inclL q_OL := by
      have : MvPolynomial.map inclL q_OL = C (inclL D_all) * MvPolynomial.map i_L_E (cL α) := by
        change MvPolynomial.map (i_L_E.comp i_OL_L) q_OL = _
        rw [← MvPolynomial.map_map, hq_map, map_mul, map_C]; rfl
      rw [this, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (fun h => hD_L_ne (hi_L_E (by rwa [map_zero]))),
        map_one, one_mul]
    rw [hmap_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hq_J')
  exact ⟨hJ'_iff, htf, hvan⟩

/-- If `A ∈ M_m(OL)` commutes with `diagUnit (fun i => ∏ a, ζ₀ ^ (w₂ i a * (g a).val))` for all
`g : Fin r₂ → ZMod N` (with `residue OL (ζ₀^k) = 1 ↔ N ∣ k` and `N` separating all distinct
`w₂ i ≠ w₂ j`), then `A` is block-diagonal on `w₂`-blocks and hence commutes with `torUnit w₂ t`
for EVERY `t : Fin r₂ → OLˣ`! -/
lemma commute_torUnit_of_comm_zmod {OL : Type} [CommRing OL] [IsLocalRing OL]
    {m r₂ N : ℕ} (hN : 0 < N)
    (ζ₀ : OLˣ) (hζ₀_pow : ζ₀ ^ N = 1)
    (hζ₀ : ∀ k : ℕ, residue OL ((ζ₀ : OL) ^ k) = 1 ↔ N ∣ k)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hw_sep : ∀ i j, (∀ a : Fin r₂, (N : ℤ) ∣ w₂ i a - w₂ j a) → w₂ i = w₂ j)
    (A : Matrix (Fin m) (Fin m) OL)
    (hcomm : ∀ g : Fin r₂ → ZMod N,
      A * (diagUnit fun i => ∏ a : Fin r₂, ζ₀ ^ (w₂ i a * (g a).val)).val =
      (diagUnit fun i => ∏ a : Fin r₂, ζ₀ ^ (w₂ i a * (g a).val)).val * A)
    (t : Fin r₂ → OLˣ) :
    A * (torUnit w₂ t).val = (torUnit w₂ t).val * A := by
  haveI : NeZero N := ⟨hN.ne'⟩
  have hblock : ∀ i j : Fin m, w₂ i ≠ w₂ j → A i j = 0 := fun i j hne => by
    have hnot : ∃ a : Fin r₂, ¬ (N : ℤ) ∣ w₂ i a - w₂ j a := by
      by_contra hall; push Not at hall; exact hne (hw_sep i j hall)
    obtain ⟨a, ha⟩ := hnot
    let g : Fin r₂ → ZMod N := Pi.single a 1
    have hij := congrArg (fun M : Matrix (Fin m) (Fin m) OL => M i j) (hcomm g)
    have hdiag_val : ∀ k : Fin m,
        ((∏ b : Fin r₂, ζ₀ ^ (w₂ k b * (g b).val) : OLˣ) : OL) =
          ((ζ₀ ^ (w₂ k a) : OLˣ) : OL) := fun k => by
      rw [Finset.prod_eq_single a]
      · have hN1 : N ≠ 1 := fun h1 => ha (by subst h1; simp)
        rw [show (g a).val = 1 from by simp [g, ZMod.val_one'' hN1]]
        simp
      · intro b _ hne'; simp [g, Pi.single_eq_of_ne hne']
      · intro h; exact (h (Finset.mem_univ a)).elim
    change (A * Matrix.diagonal fun l => ((∏ b : Fin r₂, ζ₀ ^ (w₂ l b * (g b).val) : OLˣ) : OL)) i j =
      (Matrix.diagonal (fun l => ((∏ b : Fin r₂, ζ₀ ^ (w₂ l b * (g b).val) : OLˣ) : OL)) * A) i j at hij
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hdiag_val i, hdiag_val j] at hij
    have hdiff : (((ζ₀ ^ (w₂ i a) : OLˣ) : OL) - ((ζ₀ ^ (w₂ j a) : OLˣ) : OL)) * A i j = 0 := by
      rw [sub_mul]; exact sub_eq_zero.mpr (hij.symm.trans (mul_comm _ _))
    have hunit : IsUnit (((ζ₀ ^ (w₂ i a) : OLˣ) : OL) - ((ζ₀ ^ (w₂ j a) : OLˣ) : OL)) := by
      refine (isUnit_iff_res_ne _).mpr fun h0 => ?_
      rw [map_sub, sub_eq_zero] at h0
      have hratio : residue OL (((ζ₀ ^ (w₂ i a - w₂ j a) : OLˣ) : OL)) = 1 := by
        have hmul := congrArg (· * residue OL (((ζ₀ ^ (-w₂ j a) : OLˣ) : OL))) h0
        have hL : residue OL (((ζ₀ ^ (w₂ i a) : OLˣ) : OL)) *
            residue OL (((ζ₀ ^ (-w₂ j a) : OLˣ) : OL)) =
            residue OL (((ζ₀ ^ (w₂ i a - w₂ j a) : OLˣ) : OL)) := by
          rw [← map_mul]; congr 1
          change ((ζ₀ ^ (w₂ i a) * ζ₀ ^ (-w₂ j a) : OLˣ) : OL) = _
          rw [← zpow_add, sub_eq_add_neg]
        have hR : residue OL (((ζ₀ ^ (w₂ j a) : OLˣ) : OL)) *
            residue OL (((ζ₀ ^ (-w₂ j a) : OLˣ) : OL)) = 1 := by
          rw [← map_mul, show ((ζ₀ ^ (w₂ j a) : OLˣ) : OL) * ((ζ₀ ^ (-w₂ j a) : OLˣ) : OL) = 1 by
            change ((ζ₀ ^ (w₂ j a) * ζ₀ ^ (-w₂ j a) : OLˣ) : OL) = 1
            rw [← zpow_add, add_neg_cancel, zpow_zero]; rfl, map_one]
        rwa [hL, hR] at hmul
      let k : ℕ := (Int.emod (w₂ i a - w₂ j a) (N : ℤ)).toNat
      have hk_eq : (k : ℤ) = Int.emod (w₂ i a - w₂ j a) (N : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have hpow_k : (ζ₀ ^ (w₂ i a - w₂ j a) : OLˣ) = ζ₀ ^ k := by
        have hdiv : w₂ i a - w₂ j a = (N : ℤ) * ((w₂ i a - w₂ j a) / (N : ℤ)) + k := by
          rw [hk_eq]; exact (Int.mul_ediv_add_emod _ _).symm
        rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hζ₀_pow, one_zpow, one_mul, zpow_natCast]
      rw [hpow_k] at hratio
      have hdvd : N ∣ k := (hζ₀ k).mp (by simpa [Units.val_pow_eq_pow_val] using hratio)
      have hdvdZ : (N : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
      rw [hk_eq] at hdvdZ
      exact ha (by
        rw [← Int.mul_ediv_add_emod (w₂ i a - w₂ j a) (N : ℤ)]
        exact dvd_add (dvd_mul_right _ _) hdvdZ)
    exact hunit.mul_right_eq_zero.mp hdiff
  ext i j
  change (A * Matrix.diagonal fun l => ((∏ b : Fin r₂, t b ^ w₂ l b : OLˣ) : OL)) i j =
    (Matrix.diagonal (fun l => ((∏ b : Fin r₂, t b ^ w₂ l b : OLˣ) : OL)) * A) i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases heq : w₂ i = w₂ j
  · simp only [heq, mul_comm]
  · rw [hblock i j heq, zero_mul, mul_zero]

end
end V4UMPA
