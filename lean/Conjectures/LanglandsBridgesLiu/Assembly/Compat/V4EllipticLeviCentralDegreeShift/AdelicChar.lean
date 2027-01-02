-- Adapted from community proof Conjectures.LanglandsBridges.V4EllipticLeviCentralDegreeShift.AdelicChar.
-- Source revision 33b4372d79e9d87ee3c8f186045fc2a43d5b03f6, original SHA256 30c5317be04556cf9c1e2d982a02640df5eb94081827c4443dcdcb68d9ade457.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting.CenterChar
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.PicardFinite
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Reciprocity
import Conjectures.LanglandsBridges.V4EllipticLeviCentralDegreeShift.Abelianization

namespace V4ELCDS
noncomputable section

open scoped BigOperators Classical
open Filter Topology V4WTDU

/-! ### Part 1: Divisible extension of characters on `ℤ`-submodules into `ℂˣ` -/

section DivisibleExtension

/-- Every `z ∈ ℂˣ` has an `m`-th root in `ℂˣ` for `0 < m`. -/
lemma complex_units_exists_pow (z : ℂˣ) {m : ℕ} (hm : 0 < m) :
    ∃ w : ℂˣ, w ^ m = z := by
  let w0 : ℂ := Complex.exp (Complex.log z.val / (m : ℂ))
  have hw0 : w0 ≠ 0 := Complex.exp_ne_zero _
  refine ⟨Units.mk0 w0 hw0, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val]
  change w0 ^ m = z.val
  rw [← Complex.exp_nat_mul]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [mul_div_cancel₀ _ hmC, Complex.exp_log z.ne_zero]

/-- Extend any homomorphism `f : H →* ℂˣ` on a finite-index `ℤ`-submodule `H ≤ G` to `G →* ℂˣ`. -/
lemma extend_hom_finite_index {M : Type*} [AddCommGroup M]
    (H G : Submodule ℤ M) (hHG : H ≤ G)
    (hfin : Finite (G ⧸ H.comap G.subtype))
    (f : H →+ Additive ℂˣ) :
    ∃ g : G →+ Additive ℂˣ, ∀ x (hx : x ∈ H), g ⟨x, hHG hx⟩ = f ⟨x, hx⟩ := by
  -- Strong induction on `Nat.card (G ⧸ H.comap G.subtype)`.
  suffices aux : ∀ N : ℕ, ∀ (H : Submodule ℤ M) (hHG : H ≤ G),
      Finite (G ⧸ H.comap G.subtype) →
      Nat.card (G ⧸ H.comap G.subtype) = N →
      ∀ f : H →+ Additive ℂˣ,
        ∃ g : G →+ Additive ℂˣ, ∀ x (hx : x ∈ H), g ⟨x, hHG hx⟩ = f ⟨x, hx⟩ from
    aux _ H hHG hfin rfl f
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro H hHG hfin hcard f
    by_cases heq : H = G
    · subst heq; exact ⟨f, fun _ _ => rfl⟩
    have hex : ∃ y : G, y.val ∉ H := by
      by_contra! hall
      apply heq; exact le_antisymm hHG (fun x hx => hall ⟨x, hx⟩)
    obtain ⟨y, hy⟩ := hex
    let Hsub : Submodule ℤ G := H.comap G.subtype
    have hpos_ex : ∃ m : ℕ, 0 < m ∧ (m • y : G) ∈ Hsub := by
      have hcard_pos : 0 < Nat.card (G ⧸ Hsub) := Nat.card_pos
      refine ⟨Nat.card (G ⧸ Hsub), hcard_pos, ?_⟩
      rw [← Submodule.Quotient.mk_eq_zero]
      have h1 := pow_card_eq_one' (x := Multiplicative.ofAdd (Submodule.Quotient.mk (p := Hsub) y))
      rw [← ofAdd_nsmul, ← ofAdd_zero] at h1
      have h2 := Multiplicative.ofAdd.injective h1
      have hcard_eq : Nat.card (Multiplicative (↥G ⧸ Hsub)) = Nat.card (↥G ⧸ Hsub) := rfl
      rw [hcard_eq] at h2
      exact (map_nsmul Hsub.mkQ (Nat.card (↥G ⧸ Hsub)) y).trans h2
    let m : ℕ := Nat.find hpos_ex
    have hm_spec := Nat.find_spec hpos_ex
    have hm_pos : 0 < m := hm_spec.1
    have hm_mem : (m • y).val ∈ H := hm_spec.2
    have hm_dvd : ∀ k : ℤ, k • y.val ∈ H → (m : ℤ) ∣ k := by
      intro k hk
      let r := k % (m : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg k (by exact_mod_cast hm_pos.ne')
      have hr_lt : r < (m : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hm_pos)
      have hr_mem : r.toNat • y.val ∈ H := by
        have hdecomp : r = k - (m : ℤ) * (k / (m : ℤ)) := by
          have := Int.mul_ediv_add_emod k (m : ℤ); omega
        have h1 : r • y.val = k • y.val - (k / (m : ℤ)) • (m • y.val) := by
          rw [hdecomp, sub_smul, mul_comm, mul_smul, natCast_zsmul]
        have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
        rw [← natCast_zsmul, hr_eq, h1]
        exact H.sub_mem hk (H.smul_mem _ hm_mem)
      by_cases hr_pos : 0 < r.toNat
      · exact absurd hr_mem (by
          have hmin := Nat.find_min hpos_ex (show r.toNat < m by omega)
          intro hmem; exact hmin ⟨hr_pos, hmem⟩)
      · have hr_zero : r = 0 := by omega
        exact Int.dvd_of_emod_eq_zero hr_zero
    obtain ⟨w, hw⟩ := complex_units_exists_pow (Additive.toMul (f ⟨(m • y).val, hm_mem⟩)) hm_pos
    let H' : Submodule ℤ M := H ⊔ Submodule.span ℤ {y.val}
    have hH'_le : H' ≤ G := sup_le hHG (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr y.property))
    have hH_le_H' : H ≤ H' := le_sup_left
    have hmem_decomp : ∀ x ∈ H', ∃ (h : H) (k : ℤ), x = h.val + k • y.val := by
      intro x hx
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      rcases Submodule.mem_span_singleton.mp hb with ⟨k, rfl⟩
      exact ⟨⟨a, ha⟩, k, rfl⟩
    have hwell : ∀ (h₁ h₂ : H) (k₁ k₂ : ℤ),
        h₁.val + k₁ • y.val = h₂.val + k₂ • y.val →
        f h₁ + Additive.ofMul (w ^ k₁) = f h₂ + Additive.ofMul (w ^ k₂) := by
      intro h₁ h₂ k₁ k₂ heq
      have hsub : (k₁ - k₂) • y.val = h₂.val - h₁.val := by
        rw [sub_smul]
        exact eq_sub_of_add_eq (by
          rw [sub_add_eq_add_sub, add_comm (k₁ • y.val), heq, add_sub_cancel_right])
      have hmem_sub : (k₁ - k₂) • y.val ∈ H := hsub ▸ H.sub_mem h₂.property h₁.property
      obtain ⟨q, hq⟩ := hm_dvd (k₁ - k₂) hmem_sub
      have hh_eq : h₂ - h₁ = q • ⟨(m • y).val, hm_mem⟩ := by
        apply Subtype.ext
        change h₂.val - h₁.val = q • (m • y.val)
        rw [← hsub, hq, mul_comm, mul_smul, natCast_zsmul]
      have hf_diff : f h₂ - f h₁ = q • f ⟨(m • y).val, hm_mem⟩ := by
        rw [← map_sub, hh_eq, map_zsmul]
      have hw_z : Additive.ofMul (w ^ (k₁ - k₂)) = q • f ⟨(m • y).val, hm_mem⟩ := by
        rw [hq, zpow_mul, zpow_natCast, hw]
        change Additive.ofMul ((Additive.toMul (f ⟨(m • y).val, hm_mem⟩)) ^ q) = _
        rw [ofAdd_zpow_aux]
      have hadd_eq : f h₁ + Additive.ofMul (w ^ (k₁ - k₂)) = f h₂ := by
        rw [hw_z, ← hf_diff, add_sub_cancel]
      have hw_sub : Additive.ofMul (w ^ k₁) - Additive.ofMul (w ^ k₂) = Additive.ofMul (w ^ (k₁ - k₂)) := by
        rw [zpow_sub, ofMul_mul, ofMul_inv, sub_eq_add_neg]
      have := congrArg (· + Additive.ofMul (w ^ k₂)) hadd_eq
      rw [add_assoc, ← hw_sub, sub_add_cancel] at this
      exact this
    -- Define `f' : H' →+ Additive ℂˣ` cleanly using `hwell`.
    choose h_of k_of hdecomp_of using fun x : H' => hmem_decomp x.val x.property
    let f' : H' →+ Additive ℂˣ :=
      { toFun := fun x => f (h_of x) + Additive.ofMul (w ^ k_of x)
        map_zero' := by
          have h0 := hwell (h_of 0) 0 (k_of 0) 0 (by simpa using (hdecomp_of 0).symm)
          simpa using h0
        map_add' := fun x₁ x₂ => by
          have h12 := hwell (h_of (x₁ + x₂)) (h_of x₁ + h_of x₂) (k_of (x₁ + x₂)) (k_of x₁ + k_of x₂) (by
            have h1 := hdecomp_of x₁
            have h2 := hdecomp_of x₂
            have h3 := hdecomp_of (x₁ + x₂)
            change (x₁.val + x₂.val) = _ at h3
            rw [← h3, h1, h2, add_smul]
            simp only [Submodule.coe_add]
            abel)
          rw [h12, map_add, zpow_add, ofMul_mul]
          abel }
    have hf'_ext : ∀ x (hx : x ∈ H), f' ⟨x, hH_le_H' hx⟩ = f ⟨x, hx⟩ := by
      intro x hx
      have h0 := hwell (h_of ⟨x, hH_le_H' hx⟩) ⟨x, hx⟩ (k_of ⟨x, hH_le_H' hx⟩) 0 (by
        simpa using (hdecomp_of ⟨x, hH_le_H' hx⟩).symm)
      change f (h_of ⟨x, hH_le_H' hx⟩) + Additive.ofMul (w ^ k_of ⟨x, hH_le_H' hx⟩) = f ⟨x, hx⟩
      simpa using h0
    let H'sub : Submodule ℤ G := H'.comap G.subtype
    have hsub_le : Hsub ≤ H'sub := fun x hx => hH_le_H' hx
    let proj : (G ⧸ Hsub) →ₗ[ℤ] (G ⧸ H'sub) := Submodule.factor hsub_le
    have hproj_surj : Function.Surjective proj := Submodule.factor_surjective hsub_le
    have hfin' : Finite (G ⧸ H'sub) := Finite.of_surjective proj hproj_surj
    have hcard_lt : Nat.card (G ⧸ H'sub) < N := by
      rw [← hcard]
      have hnot_inj : ¬ Function.Injective proj := by
        intro hinj
        have hy0 : proj (Submodule.Quotient.mk y) = proj 0 := by
          rw [map_zero]
          change Submodule.Quotient.mk (p := H'sub) y = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton y.val))
        have hyH : Submodule.Quotient.mk (p := Hsub) y = 0 := hinj hy0
        rw [Submodule.Quotient.mk_eq_zero] at hyH
        exact hy hyH
      let _ := Fintype.ofFinite (G ⧸ Hsub)
      let _ := Fintype.ofFinite (G ⧸ H'sub)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hle : Fintype.card (G ⧸ H'sub) ≤ Fintype.card (G ⧸ Hsub) :=
        Fintype.card_le_of_surjective proj hproj_surj
      refine lt_of_le_of_ne hle fun heq_c => hnot_inj ?_
      exact (Fintype.bijective_iff_surjective_and_card proj).mpr ⟨hproj_surj, heq_c.symm⟩ |>.1
    obtain ⟨g, hg⟩ := ih (Nat.card (G ⧸ H'sub)) hcard_lt H' hH'_le hfin' rfl f'
    exact ⟨g, fun x hx => (hg x (hH_le_H' hx)).trans (hf'_ext x hx)⟩
where
  ofAdd_zpow_aux (a : Additive ℂˣ) (q : ℤ) :
      Additive.ofMul (Additive.toMul a ^ q) = q • a := by
    induction q using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [zpow_add, zpow_one, ofMul_mul, ih, ofMul_toMul, add_zsmul, one_zsmul]
    | pred k ih =>
      rw [zpow_sub, zpow_one, ofMul_mul, ofMul_inv, ih, ofMul_toMul, sub_zsmul, one_zsmul]

/-- Extend any homomorphism `f : Im →* ℂˣ` on a submodule `Im ≤ (Fin n → ℤ)` to ALL of `Fin n → ℤ`. -/
theorem extend_hom_from_submodule {n : ℕ} (Im : Submodule ℤ (Fin n → ℤ))
    (f : Im →+ Additive ℂˣ) :
    ∃ F : (Fin n → ℤ) →+ Additive ℂˣ, ∀ x (hx : x ∈ Im), F x = f ⟨x, hx⟩ := by
  let Im_sat : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {y | ∃ m : ℕ, 0 < m ∧ m • y ∈ Im}
      zero_mem' := ⟨1, one_pos, by simp⟩, add_mem' := fun ⟨m₁, hm₁, h₁⟩ ⟨m₂, hm₂, h₂⟩ => ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, by
        rw [smul_add]
        refine Im.add_mem ?_ ?_
        · rw [mul_comm m₁ m₂, mul_smul, ← natCast_zsmul]; exact Im.smul_mem (m₂ : ℤ) h₁
        · rw [mul_smul, ← natCast_zsmul]; exact Im.smul_mem (m₁ : ℤ) h₂⟩
      smul_mem' := fun c _ ⟨m, hm, h⟩ => ⟨m, hm, by
        rw [← natCast_zsmul, smul_comm, natCast_zsmul]
        exact Im.smul_mem c h⟩ }
  have hle : Im ≤ Im_sat := fun x hx => ⟨1, one_pos, by simpa using hx⟩
  -- `Im_sat / Im` is finitely generated torsion, hence finite!
  have hfg : Module.Finite ℤ Im_sat := inferInstance
  have hfin_quot : Finite (Im_sat ⧸ Im.comap Im_sat.subtype) := by
    obtain ⟨s, hs⟩ := hfg.fg_top
    have hex_m : ∀ x : s, ∃ m : ℕ, 0 < m ∧ m • x.val.val ∈ Im := fun x => x.val.property
    choose m_x hm_pos hm_mem using hex_m
    let M : ℕ := ∏ x : s, m_x x
    have hM_pos : 0 < M := Finset.prod_pos fun x _ => hm_pos x
    have hkill : ∀ y : Im_sat, M • y.val ∈ Im := by
      intro y
      have hy : y ∈ Submodule.span ℤ (s : Set Im_sat) := hs.symm ▸ Submodule.mem_top
      refine Submodule.span_induction (fun z hz => ?_) (by simp)
        (fun a b _ _ ha hb => by rw [Submodule.coe_add, smul_add]; exact Im.add_mem ha hb)
        (fun c a _ ha => by
          rw [Submodule.coe_smul_of_tower, ← natCast_zsmul, smul_comm, natCast_zsmul]
          exact Im.smul_mem c ha) hy
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m_x (Finset.mem_univ ⟨z, hz⟩)
      dsimp only [M]
      rw [hk, mul_comm, mul_smul, ← natCast_zsmul]
      exact Im.smul_mem (k : ℤ) (hm_mem ⟨z, hz⟩)
    let Q := Im_sat ⧸ Im.comap Im_sat.subtype
    let g : (s → Fin M) → Q := fun c =>
      ∑ x : s, (c x : ℤ) • Submodule.Quotient.mk x.val
    have hg_surj : Function.Surjective g := by
      intro q
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (Im.comap Im_sat.subtype) q
      have hy : y ∈ Submodule.span ℤ (s : Set Im_sat) := hs.symm ▸ Submodule.mem_top
      rw [Submodule.mem_span_finset] at hy
      obtain ⟨c, _, hc⟩ := hy
      refine ⟨fun x => ⟨(c x.val % (M : ℤ)).toNat, by
        have h1 := Int.emod_nonneg (c x.val) (Nat.cast_ne_zero.mpr hM_pos.ne')
        have h2 := Int.emod_lt_of_pos (c x.val) (Nat.cast_pos.mpr hM_pos)
        omega⟩, ?_⟩
      rw [← hc]
      change g _ = (Im.comap Im_sat.subtype).mkQ (∑ a ∈ s, c a • a)
      rw [map_sum, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun x _ => ?_
      change ((c x.val % (M : ℤ)).toNat : ℤ) • (Im.comap Im_sat.subtype).mkQ x.val =
        (Im.comap Im_sat.subtype).mkQ (c x.val • x.val)
      rw [map_zsmul, ← sub_eq_zero, ← sub_smul]
      have hdvd : (M : ℤ) ∣ (((c x.val % (M : ℤ)).toNat : ℤ) - c x.val) := by
        have h1 : ((c x.val % (M : ℤ)).toNat : ℤ) = c x.val % (M : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM_pos.ne'))
        rw [h1]
        refine ⟨-(c x.val / (M : ℤ)), ?_⟩
        have hdiv := Int.mul_ediv_add_emod (c x.val) (M : ℤ)
        linarith
      obtain ⟨r, hr⟩ := hdvd
      rw [hr, mul_comm, mul_smul, natCast_zsmul, ← map_nsmul]
      change r • Submodule.Quotient.mk (p := Im.comap Im_sat.subtype) (M • x.val) = 0
      rw [(Submodule.Quotient.mk_eq_zero (Im.comap Im_sat.subtype)).mpr (hkill x.val), smul_zero]
    exact Finite.of_surjective g hg_surj
  obtain ⟨f_sat, hf_sat⟩ := extend_hom_finite_index Im Im_sat hle hfin_quot f
  -- `(Fin n → ℤ) ⧸ Im_sat` is finitely generated torsion-free, hence free, so `Im_sat` is a direct summand!
  have htf : Module.IsTorsionFree ℤ ((Fin n → ℤ) ⧸ Im_sat) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c q hcq
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Im_sat q
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      change Submodule.Quotient.mk (p := Im_sat) (c • y) = 0 at hcq
      rw [Submodule.Quotient.mk_eq_zero] at hcq
      rcases hcq with ⟨m, hm, hmem⟩
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨m * c.natAbs, Nat.mul_pos hm (Int.natAbs_pos.mpr hc0), ?_⟩
      rcases Int.natAbs_eq c with hpos | hneg
      · rw [mul_smul, ← natCast_zsmul y c.natAbs, ← hpos]
        exact hmem
      · have hneg' : c.natAbs • y = -(c • y) := by
          rw [← natCast_zsmul, ← neg_smul]; congr 1; omega
        rw [mul_smul, hneg', smul_neg]
        exact Im.neg_mem hmem
  have hfree : Module.Free ℤ ((Fin n → ℤ) ⧸ Im_sat) := Module.free_of_finite_type_torsion_free'
  have hproj : Module.Projective ℤ ((Fin n → ℤ) ⧸ Im_sat) := Module.Projective.of_free
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property Im_sat.mkQ LinearMap.id
    Im_sat.mkQ_surjective
  let proj_sat : (Fin n → ℤ) →ₗ[ℤ] Im_sat :=
    LinearMap.codRestrict Im_sat (LinearMap.id - sec.comp Im_sat.mkQ) fun x => by
      rw [← Submodule.Quotient.mk_eq_zero]
      change Im_sat.mkQ (x - sec (Im_sat.mkQ x)) = 0
      rw [map_sub, ← LinearMap.comp_apply, hsec, LinearMap.id_apply, sub_self]
  refine ⟨f_sat.comp proj_sat.toAddMonoidHom, fun x hx => ?_⟩
  have hpx : proj_sat x = ⟨x, hle hx⟩ := by
    apply Subtype.ext
    change x - sec (Im_sat.mkQ x) = x
    have h0 : Im_sat.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero Im_sat).mpr (hle hx)
    rw [h0, map_zero, sub_zero]
  change f_sat (proj_sat x) = f ⟨x, hx⟩
  rw [hpx]
  exact hf_sat x hx

end DivisibleExtension

/-! ### Part 2: `σ(Γ)`-invariant weight blocks on `G₀`, local block determinants, and adelic `ψ` -/

section AdelicBlockDet

/-- Determinant of a matrix that is block-upper/lower-triangular with respect to `deg : ι → ℤ`
equals the product of its diagonal entries. -/
lemma det_of_graded_tri {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (g : ι → ℤ) (A : Matrix ι ι R)
    (htri : ∀ i j, g i ≤ g j → i ≠ j → A i j = 0) :
    A.det = ∏ i, A i i := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro π _ hπ1
    have hmoved : (Finset.univ.filter (fun i : ι => π i ≠ i)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hπ1; ext i; by_contra hne
      have : i ∈ Finset.univ.filter (fun i : ι => π i ≠ i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    obtain ⟨i, hi_mem, hi_min⟩ := Finset.exists_min_image _ g hmoved
    have hne : π i ≠ i := (Finset.mem_filter.mp hi_mem).2
    have hπi_moved : π i ∈ Finset.univ.filter (fun j : ι => π j ≠ j) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (π.injective h)⟩
    have hle : g i ≤ g (π i) := hi_min (π i) hπi_moved
    -- Wait: we need `A (π j) j = 0`, which needs `g (π j) ≤ g j`! Take MAX instead of MIN!
    obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image _ g hmoved
    have hj_ne : π j ≠ j := (Finset.mem_filter.mp hj_mem).2
    have hπj_moved : π j ∈ Finset.univ.filter (fun l : ι => π l ≠ l) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hj_ne (π.injective h)⟩
    have hj_le : g (π j) ≤ g j := hj_max (π j) hπj_moved
    rw [Finset.prod_eq_zero (f := fun i : ι => A (π i) i) (Finset.mem_univ j) (htri (π j) j hj_le hj_ne), smul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ 1)).elim

/-- `σ(Γ)`-invariant central-torus weight block relation on `Fin n` for `G₀`. -/
def gBlockRel {n r : ℕ} {Γ : Type*} (w : Fin n → X r) (D₀ : Finset (X r × X r))
    (σ : Γ → Equiv.Perm (Fin n)) (i j : Fin n) : Prop :=
  ∀ e : X r, (∀ d ∈ D₀, pair d.1 e = 0) →
    (∀ g : Γ, ∀ l : Fin n, pair (w (σ g l)) e = pair (w l) e) →
    pair (w i) e = pair (w j) e

def gBlockSet {n r : ℕ} {Γ : Type*} (w : Fin n → X r) (D₀ : Finset (X r × X r))
    (σ : Γ → Equiv.Perm (Fin n)) (i₀ : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (gBlockRel w D₀ σ i₀)

def gBlockSum {n r : ℕ} {Γ : Type*} (w : Fin n → X r) (D₀ : Finset (X r × X r))
    (σ : Γ → Equiv.Perm (Fin n)) (i₀ : Fin n) : X r :=
  ∑ i ∈ gBlockSet w D₀ σ i₀, w i

lemma gBlockRel_refl {n r : ℕ} {Γ : Type*} (w : Fin n → X r) (D₀ : Finset (X r × X r))
    (σ : Γ → Equiv.Perm (Fin n)) (i : Fin n) : gBlockRel w D₀ σ i i := fun _ _ _ => rfl

lemma gBlockRel_symm {n r : ℕ} {Γ : Type*} {w : Fin n → X r} {D₀ : Finset (X r × X r)}
    {σ : Γ → Equiv.Perm (Fin n)} {i j : Fin n} (h : gBlockRel w D₀ σ i j) :
    gBlockRel w D₀ σ j i := fun e he1 he2 => (h e he1 he2).symm

lemma gBlockRel_trans {n r : ℕ} {Γ : Type*} {w : Fin n → X r} {D₀ : Finset (X r × X r)}
    {σ : Γ → Equiv.Perm (Fin n)} {i j l : Fin n}
    (h1 : gBlockRel w D₀ σ i j) (h2 : gBlockRel w D₀ σ j l) :
    gBlockRel w D₀ σ i l := fun e he1 he2 => (h1 e he1 he2).trans (h2 e he1 he2)

lemma gBlockRel_sigma {n r : ℕ} {Γ : Type*} (w : Fin n → X r) (D₀ : Finset (X r × X r))
    (σ : Γ → Equiv.Perm (Fin n)) (g : Γ) (i : Fin n) :
    gBlockRel w D₀ σ (σ g i) i := fun _ _ he2 => he2 g i

lemma mem_gBlockSet_sigma_iff {n r : ℕ} {Γ : Type*} (w : Fin n → X r) (D₀ : Finset (X r × X r))
    (σ : Γ → Equiv.Perm (Fin n)) (i₀ : Fin n) (g : Γ) (i : Fin n) :
    σ g i ∈ gBlockSet w D₀ σ i₀ ↔ i ∈ gBlockSet w D₀ σ i₀ := by
  simp only [gBlockSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => gBlockRel_trans h (gBlockRel_sigma w D₀ σ g i),
    fun h => gBlockRel_trans h (gBlockRel_symm (gBlockRel_sigma w D₀ σ g i))⟩

set_option maxHeartbeats 1600000 in
/-- Construct the global adelic degree character `ψ : A →* ℂˣ` matching `z g j = c₀ j ^ degW g`
at every unramified place `v ∈ U`. -/
theorem build_adelic_degree_character
    (p n r : ℕ) [hp : Fact p.Prime]
    (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Field k] (ι : k ≃+* ℂ)
    (S : Set (MvPolynomial (Z n) ℤ)) (w u : Fin n → X r) (D₀ : Finset (X r × X r)) (h c : X r)
    (G G₀ : Subgroup (Mat n (AlgebraicClosure F))ˣ)
    (V : LB4.Place F → ValuationSubring (AlgebraicClosure F))
    (σ τ : LB4.Aut F →* Equiv.Perm (Fin n))
    (hG_eqs : ∀ g : (Mat n (AlgebraicClosure F))ˣ, g ∈ G ↔
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) (cd g.val g.inv) f = 0)
    (hG₀_eq : ∀ x : (Mat n (AlgebraicClosure F))ˣ, x ∈ G₀ ↔
      x ∈ G ∧ ∀ i j, pair (w i) c ≠ pair (w j) c → x.val i j = 0)
    (hG₀_md : md (AlgebraicClosure F) G₀ w D₀)
    (hu_span : ∀ a : X r, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * u i j)
    (_hσ_open : IsOpen (σ.ker : Set (LB4.Aut F)))
    (hσ_G : ∀ g : LB4.Aut F, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (hfix_c : ∀ g : LB4.Aut F, ∀ i, pair (w (σ g i)) c = pair (w i) c)
    (hp_wu : ∀ g : LB4.Aut F, ∀ i j, pair (w (σ g i)) (u (τ g j)) = pair (w i) (u j))
    (hV : ∀ v, (V v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (c₀ : Fin r → kˣ)
    (hc₀_sat : ∀ e : X r, (∃ M : ℕ, 0 < M ∧ M • e ∈
      Submodule.span ℤ (({x : X r | ∃ d ∈ D₀, x = d.2}) ∪
        {x : X r | ∃ (g : LB4.Aut F) (i : Fin n), x = u (τ g i) - u i})) → ev c₀ e = 1)
    (b_deg : ℕ) (degW : LB4.Aut F → ℤ)
    (hb_pos : 0 < b_deg)
    (hdeg_frob : ∀ (v : LB4.Place F) (a : LB4.D (V v)), LB4.Frob v (V v) a →
      0 < degW a.val ∧ LB4.size v = (p ^ b_deg) ^ (degW a.val).toNat)
    (H : ∀ v : LB4.Place F, Subgroup (Mat n (LB4.K (V v)))ˣ)
    (K : ∀ v : LB4.Place F, Subgroup ↥(H v))
    (hH : ∀ v g, g ∈ H v ↔
      ((∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom (LB4.K (V v))) (cd g.val g.inv) f = 0) ∧
        g.val ∈ closure {a : Mat n (LB4.K (V v)) | ∃ b : Mat n (AlgebraicClosure F),
          ((∀ i j, IsSeparable F (b i j)) ∧ ∀ g₁ : LB4.Aut F, ∀ i j, b (σ g₁ i) (σ g₁ j) = g₁ (b i j)) ∧
          ∀ i j, a i j = LB4.inc (V v) (b i j)}) ∧
      ∀ i j, pair (w i) c ≠ pair (w j) c → g.val i j = 0)
    (hK : ∀ v, ∀ g : H v, g ∈ K v ↔
      ∀ i j, g.val.val i j ∈ (Valued.v (R := LB4.K (V v))).valuationSubring ∧
        g.val.inv i j ∈ (Valued.v (R := LB4.K (V v))).valuationSubring) :
    let A := RestrictedProduct (fun v => ↥(H v)) (fun v => (K v : Set (H v))) Filter.cofinite
    let rat := fun x : A => ∃ y : Mat n (AlgebraicClosure F),
      ((∀ i j, IsSeparable F (y i j)) ∧ ∀ g : LB4.Aut F, ∀ i j, y (σ g i) (σ g j) = g (y i j)) ∧
      ∀ v i j, (x v).val.val i j = LB4.inc (V v) (y i j)
    let rad := fun (b : X r) (x : A) => ∀ v i j, pair (w i) b ≤ pair (w j) b →
      (x v).val.val i j = (1 : Mat n (LB4.K (V v))) i j
    ∃ ψ : A →* ℂˣ, IsLocallyConstant ψ ∧ (∀ x, rat x → ψ x = 1) ∧
      (∀ x : A, (∀ v, x v ∈ K v) → ψ x = 1) ∧ (∀ b x, rad b x → ψ x = 1) ∧
      ∀ v : LB4.Place F,
        ∀ g : LB4.D (V v), LB4.Frob v (V v) g →
        ∀ t : LB4.K (V v),
          (t ∈ LB4.base (V v) ∧ t ≠ 0 ∧ ∀ x ∈ LB4.base (V v),
            (x ∈ (Valued.v (R := LB4.K (V v))).valuationSubring ∧
              (x = 0 ∨ x⁻¹ ∉ (Valued.v (R := LB4.K (V v))).valuationSubring)) ↔
            ∃ y ∈ LB4.base (V v), y ∈ (Valued.v (R := LB4.K (V v))).valuationSubring ∧ x = t * y) →
        ∀ (a : H v) (e : X r),
          (∀ i j, pair (w i) h ≤ pair (w j) h →
            a.val.val i j = if i = j then t ^ pair (w i) e else 0) →
          (ψ (RestrictedProduct.mulSingle K v a)).val = ∏ j, ι ((c₀ j ^ degW g.val).val) ^ e j := by
  intro A rat rad
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  -- Step 1: Extended equations `S₀` defining `G₀` and block-diagonality of every `H v`.
  let S₀ : Set (MvPolynomial (Z n) ℤ) :=
    S ∪ {f | ∃ i j : Fin n, pair (w i) c ≠ pair (w j) c ∧ f = MvPolynomial.X (true, i, j)}
  have hG₀_eqs : ∀ x : (Mat n (AlgebraicClosure F))ˣ, x ∈ G₀ ↔
      ∀ f ∈ S₀, MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure F)) (cd x.val x.inv) f = 0 := by
    intro x
    rw [hG₀_eq, hG_eqs]
    constructor
    · rintro ⟨hS, hcut⟩ f (hf | ⟨i, j, hne, rfl⟩)
      · exact hS f hf
      · simpa [cd] using hcut i j hne
    · intro hAll
      refine ⟨fun f hf => hAll f (Or.inl hf), fun i j hne => ?_⟩
      simpa [cd] using hAll (MvPolynomial.X (true, i, j)) (Or.inr ⟨i, j, hne, rfl⟩)
  have hHv_eqs : ∀ (v : LB4.Place F) (x : H v),
      ∀ f ∈ S₀, MvPolynomial.eval₂ (Int.castRingHom (LB4.K (V v))) (cd x.val.val x.val.inv) f = 0 := by
    intro v x f hf
    have hx := (hH v x.val).mp x.property
    rcases hf with hfS | ⟨i, j, hne, rfl⟩
    · exact hx.1.1 f hfS
    · simpa [cd] using hx.2 i j hne
  have hHv_block : ∀ (v : LB4.Place F) (x : H v) (i j : Fin n),
      ¬ gBlockRel w D₀ (fun g => σ g) i j → x.val.val i j = 0 := by
    intro v x i j hne
    unfold gBlockRel at hne; push Not at hne
    obtain ⟨e, he1, _, hpair⟩ := hne
    exact entries_zero_of_eqs n r (AlgebraicClosure F) (LB4.K (V v)) (LB4.inc (V v)) S₀ G₀ w D₀
      hG₀_eqs hG₀_md e he1 x.val (hHv_eqs v x) i j hpair
  -- Define `detGBlock v i₀ : H v →* (LB4.K (V v))ˣ`.
  let blk := fun i₀ : Fin n => gBlockSet w D₀ (fun g => σ g) i₀
  have hsub_mul : ∀ (v : LB4.Place F) (i₀ : Fin n) (x y : H v),
      ((x * y).val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)) =
      (x.val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)) *
      (y.val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)) := by
    intro v i₀ x y
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Subgroup.coe_mul, Units.val_mul]
    rw [Finset.sum_coe_sort (blk i₀) (fun l => x.val.val a.val l * y.val.val l b.val)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
    have hne : ¬ gBlockRel w D₀ (fun g => σ g) a.val l := fun hrel =>
      hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l,
        gBlockRel_trans (Finset.mem_filter.mp a.property).2 hrel⟩)
    rw [hHv_block v x a.val l hne, zero_mul]
  let detGBlock : ∀ (v : LB4.Place F) (i₀ : Fin n), H v →* (LB4.K (V v))ˣ := fun v i₀ =>
    { toFun := fun x =>
        { val := (x.val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det
          inv := (x⁻¹.val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det
          val_inv := by
            rw [← Matrix.det_mul, ← hsub_mul v i₀ x x⁻¹, mul_inv_cancel]
            have h1 : ((1 : H v).val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)) = 1 := by
              ext a b; simp only [Matrix.submatrix_apply, Subgroup.coe_one, Units.val_one,
                Matrix.one_apply, Subtype.ext_iff]
            rw [h1, Matrix.det_one]
          inv_val := by
            rw [← Matrix.det_mul, ← hsub_mul v i₀ x⁻¹ x, inv_mul_cancel]
            have h1 : ((1 : H v).val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)) = 1 := by
              ext a b; simp only [Matrix.submatrix_apply, Subgroup.coe_one, Units.val_one,
                Matrix.one_apply, Subtype.ext_iff]
            rw [h1, Matrix.det_one] }
      map_one' := by
        apply Units.ext
        change ((1 : H v).val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det = 1
        have h1 : ((1 : H v).val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)) = 1 := by
          ext a b; simp only [Matrix.submatrix_apply, Subgroup.coe_one, Units.val_one,
            Matrix.one_apply, Subtype.ext_iff]
        rw [h1, Matrix.det_one]
      map_mul' := fun x y => by
        apply Units.ext
        change ((x * y).val.val.submatrix _ _).det = _ * _
        rw [hsub_mul v i₀ x y, Matrix.det_mul] }
  -- Step 2: Every `detGBlock v i₀ x` lies in `LB4.base (V v)`, giving an integer valuation `ordBlock v i₀ x`.
  have hdesc_rat : ∀ (i₀ : Fin n) (y : Mat n (AlgebraicClosure F)),
      (∀ i j, IsSeparable F (y i j)) →
      (∀ g : LB4.Aut F, ∀ i j, y (σ g i) (σ g j) = g (y i j)) →
      ∃ r_y : F, algebraMap F (AlgebraicClosure F) r_y =
        (y.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det := by
    intro i₀ y hsep hγ
    let d_y : AlgebraicClosure F := (y.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det
    have hd_sep : d_y ∈ separableClosure F (AlgebraicClosure F) := by
      rw [show d_y = (y.submatrix _ _).det from rfl, Matrix.det_apply]
      refine sum_mem fun π _ => ?_
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem fun a _ => mem_separableClosure_iff.mpr (hsep (π a).val a.val)) _
    have hd_fix : ∀ g : LB4.Aut F, g d_y = d_y := by
      intro g
      change g.toRingHom (Matrix.det _) = Matrix.det _
      rw [RingHom.map_det]
      let perm_g : blk i₀ ≃ blk i₀ :=
        { toFun := fun a => ⟨σ g a.val, (mem_gBlockSet_sigma_iff w D₀ (fun g => σ g) i₀ g a.val).mpr a.property⟩
          invFun := fun a => ⟨σ g⁻¹ a.val, (mem_gBlockSet_sigma_iff w D₀ (fun g => σ g) i₀ g⁻¹ a.val).mpr a.property⟩
          left_inv := fun a => Subtype.ext (by simp)
          right_inv := fun a => Subtype.ext (by simp) }
      have hmat : g.toRingHom.mapMatrix (y.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)) =
          Matrix.reindex perm_g.symm perm_g.symm
            (y.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)) := by
        ext a b
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
          Matrix.reindex_apply, perm_g]
        exact (hγ g a.val b.val).symm
      rw [hmat, Matrix.det_reindex_self]
    exact LB4.rational_of_fixed p hd_sep hd_fix
  have hdet_in_base : ∀ (v : LB4.Place F) (i₀ : Fin n) (x : H v),
      (detGBlock v i₀ x).val ∈ LB4.base (V v) := by
    intro v i₀ x
    have hx_loc := ((hH v x.val).mp x.property).1.2
    let detFun : Mat n (LB4.K (V v)) → LB4.K (V v) := fun M =>
      (M.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det
    have hcont_det : Continuous detFun := by
      have heq : detFun = fun M => ∑ π : Equiv.Perm (blk i₀),
          ((Equiv.Perm.sign π : ℤ) : LB4.K (V v)) * ∏ a : blk i₀, M (π a).val a.val := by
        funext M
        rw [show detFun M = (M.submatrix _ _).det from rfl, Matrix.det_apply]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]; rfl
      rw [heq]
      have hsum : ∀ s : Finset (Equiv.Perm (blk i₀)),
          Continuous (fun M : Mat n (LB4.K (V v)) => ∑ π ∈ s,
            ((Equiv.Perm.sign π : ℤ) : LB4.K (V v)) * ∏ a : blk i₀, M (π a).val a.val) := by
        intro s; induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert π s hπ ih =>
          simp_rw [Finset.sum_insert hπ]
          refine Continuous.add (continuous_const.mul ?_) ih
          have hprod : ∀ t : Finset (blk i₀), Continuous (fun M : Mat n (LB4.K (V v)) =>
              ∏ a ∈ t, M (π a).val a.val) := by
            intro t; induction t using Finset.induction_on with
            | empty => simpa using continuous_const
            | @insert a t ha iht =>
              simp_rw [Finset.prod_insert ha]
              have ha_cont : Continuous (fun M : Mat n (LB4.K (V v)) => M (π a).val a.val) :=
                (continuous_apply a.val).comp (continuous_apply (π a).val)
              exact ha_cont.mul iht
          exact hprod Finset.univ
      exact hsum Finset.univ
    have hmem_cl : detFun x.val.val ∈ closure (LB4.base (V v) : Set (LB4.K (V v))) := by
      refine map_mem_closure hcont_det hx_loc ?_
      rintro _ ⟨b, ⟨hsep, hγ⟩, hinc⟩
      obtain ⟨r_b, hr_b⟩ := hdesc_rat i₀ b hsep hγ
      apply subset_closure
      refine ⟨r_b, ?_⟩
      change LB4.inc (V v) (algebraMap F (AlgebraicClosure F) r_b) = detFun _
      rw [hr_b]
      simp only [detFun, Matrix.det_apply, map_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
      congr 1
      exact Finset.prod_congr rfl fun a _ => (hinc (π a).val a.val).symm
    have hclosed_base : IsClosed (LB4.base (V v) : Set (LB4.K (V v))) := isClosed_closure
    rwa [hclosed_base.closure_eq] at hmem_cl
  -- Choose a uniformizer `t_v` at each place `v` and extract exact integer valuation `ordBlock v i₀ x`.
  choose t_v ht_v using fun v : LB4.Place F => LB4.exists_uniform (v := v) (T := V v) (hV v)
  have hval_base_zpow : ∀ (v : LB4.Place F) (z : LB4.K (V v)),
      z ∈ LB4.base (V v) → z ≠ 0 → ∃ m : ℤ, Valued.v z = Valued.v (t_v v) ^ m := by
    intro v z hz hne
    obtain ⟨b, hb⟩ := LB4.val_representative (LB4.incl (V v)) z hz
    have hb0 : b ≠ 0 := fun h0 => hne (by
      have h1 : Valued.v z = 0 := by rw [← hb, h0, map_zero, map_zero]
      exact (Valuation.zero_iff _).mp h1)
    obtain ⟨s, S_fin, _, hvo, _⟩ := LB4.all_degrees p V t_v hV ht_v (Units.mk0 b hb0)
    exact ⟨s v, hb.symm.trans (hvo v)⟩
  let ordVal : ∀ (v : LB4.Place F) (i₀ : Fin n), H v → ℤ := fun v i₀ x =>
    (hval_base_zpow v (detGBlock v i₀ x).val (hdet_in_base v i₀ x) (detGBlock v i₀ x).ne_zero).choose
  have hordVal_spec : ∀ (v : LB4.Place F) (i₀ : Fin n) (x : H v),
      Valued.v (detGBlock v i₀ x).val = Valued.v (t_v v) ^ ordVal v i₀ x := fun v i₀ x =>
    (hval_base_zpow v (detGBlock v i₀ x).val (hdet_in_base v i₀ x) (detGBlock v i₀ x).ne_zero).choose_spec
  have hordVal_mul : ∀ (v : LB4.Place F) (i₀ : Fin n) (x y : H v),
      ordVal v i₀ (x * y) = ordVal v i₀ x + ordVal v i₀ y := by
    intro v i₀ x y
    apply LB4.uniform_inj (ht_v v)
    dsimp only
    rw [← hordVal_spec v i₀ (x * y), map_mul, Units.val_mul, map_mul,
      hordVal_spec v i₀ x, hordVal_spec v i₀ y, zpow_add₀ (LB4.uniform_pos (ht_v v)).ne']
  have hordVal_K : ∀ (v : LB4.Place F) (i₀ : Fin n) (x : H v), x ∈ K v → ordVal v i₀ x = 0 := by
    intro v i₀ x hx
    have hO := (hK v x).mp hx
    have hmem_det : ∀ (M : Mat n (LB4.K (V v))),
        (∀ i j, M i j ∈ (Valued.v (R := LB4.K (V v))).valuationSubring) →
        (M.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det ∈
          (Valued.v (R := LB4.K (V v))).valuationSubring := by
      intro M hM
      rw [Matrix.det_apply]
      refine sum_mem fun π _ => ?_
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem fun a _ => hM (π a).val a.val) _
    have hle1 : Valued.v (detGBlock v i₀ x).val ≤ 1 := hmem_det x.val.val (fun i j => (hO i j).1)
    have hle2 : Valued.v (detGBlock v i₀ x).inv ≤ 1 := hmem_det x.val.inv (fun i j => (hO i j).2)
    have heq1 : Valued.v (detGBlock v i₀ x).val = 1 := by
      rw [Units.inv_eq_val_inv, Units.val_inv_eq_inv_val, map_inv₀,
        inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr (detGBlock v i₀ x).ne_zero))] at hle2
      exact le_antisymm hle1 hle2
    apply LB4.uniform_inj (ht_v v)
    dsimp only
    rw [← hordVal_spec v i₀ x, heq1, zpow_zero]
  -- Step 3: Global degree homomorphisms `degG i₀ : A →+ ℤ`.
  have hsupp_fin : ∀ (i₀ : Fin n) (x : A),
      (Function.support fun v : LB4.Place F => (LB4.fdeg p v : ℤ) * ordVal v i₀ (x v)).Finite := by
    intro i₀ x
    have hx_ev : {v : LB4.Place F | x v ∉ K v}.Finite := x.property
    refine hx_ev.subset fun v hv => ?_
    intro hvK
    exact hv (by simp [hordVal_K v i₀ (x v) hvK])
  let degG : Fin n → A → ℤ := fun i₀ x =>
    ∑ᶠ v : LB4.Place F, (LB4.fdeg p v : ℤ) * ordVal v i₀ (x v)
  have hdegG_one : ∀ i₀, degG i₀ 1 = 0 := fun i₀ => by
    have h0 : ∀ v, ordVal v i₀ ((1 : A) v) = 0 := fun v => hordVal_K v i₀ 1 (K v).one_mem
    simp [degG, h0]
  have hdegG_mul : ∀ i₀ (x y : A), degG i₀ (x * y) = degG i₀ x + degG i₀ y := by
    intro i₀ x y
    simp only [degG]
    have hfun : (fun v : LB4.Place F => (LB4.fdeg p v : ℤ) * ordVal v i₀ ((x * y) v)) =
        fun v => (LB4.fdeg p v : ℤ) * ordVal v i₀ (x v) + (LB4.fdeg p v : ℤ) * ordVal v i₀ (y v) := by
      funext v; rw [show (x * y) v = x v * y v from rfl, hordVal_mul, mul_add]
    rw [hfun]
    exact finsum_add_distrib (hsupp_fin i₀ x) (hsupp_fin i₀ y)
  -- Step 4: Match `gBlockSum` to `ev c₀` via `extend_hom_from_submodule`!
  let Φ : X r →ₗ[ℤ] (Fin n → ℤ) :=
    { toFun := fun e i₀ => pair (gBlockSum w D₀ (fun g => σ g) i₀) e
      map_add' := fun e₁ e₂ => funext fun i₀ => by simp [pair, mul_add, Finset.sum_add_distrib]
      map_smul' := fun m e => funext fun i₀ => by
        simp [pair, Finset.mul_sum]; congr 1; ext j; ring }
  -- Prove `Φ e = 0 → ev c₀ e = 1` using `projCenter` + averaging over `Γ / σ.ker`!
  have hker_kill : ∀ e : X r, Φ e = 0 → ev c₀ e = 1 := by
    intro e hΦe
    -- Construct `gammaAction` on `X r` for `(w, u, σ, τ)`.
    have huniq_w : ∀ {e₁ e₂ : X r}, (∀ i, pair (w i) e₁ = pair (w i) e₂) → e₁ = e₂ := by
      intro e₁ e₂ he; funext j
      obtain ⟨c_w, hc_w⟩ := hG₀_md.2.2.2.1 (Pi.single j 1)
      have aux : ∀ x : X r, x j = ∑ i, c_w i * pair (w i) x := by
        intro x
        have h1 : x j = ∑ l, (Pi.single j (1 : ℤ) : X r) l * x l := by simp [Pi.single_apply]
        rw [h1]; simp_rw [hc_w, Finset.sum_mul, pair, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
      rw [aux e₁, aux e₂]; exact Finset.sum_congr rfl fun i _ => congrArg (c_w i * ·) (he i)
    let γRaw : LB4.Aut F → X r → X r := fun g x l => ∑ j, (hu_span x).choose j * u (τ g j) l
    have hγRaw_spec : ∀ g x i, pair (w (σ g i)) (γRaw g x) = pair (w i) x := by
      intro g x i
      let coeff := (hu_span x).choose
      have hcoeff : ∀ l, x l = ∑ j, coeff j * u j l := (hu_span x).choose_spec
      change ∑ l, w (σ g i) l * (∑ j, coeff j * u (τ g j) l) = ∑ l, w i l * x l
      simp_rw [hcoeff, Finset.mul_sum]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : ∑ l, w (σ g i) l * (coeff j * u (τ g j) l) = coeff j * pair (w (σ g i)) (u (τ g j)) := by
        simp [pair, Finset.mul_sum]; congr 1; ext l; ring
      have h2 : ∑ l, w i l * (coeff j * u j l) = coeff j * pair (w i) (u j) := by
        simp [pair, Finset.mul_sum]; congr 1; ext l; ring
      rw [h1, h2, hp_wu g i j]
    have hγ_u : ∀ g i, γRaw g (u i) = u (τ g i) := fun g i => huniq_w fun l => by
      obtain ⟨l', rfl⟩ := (σ g).surjective l
      rw [hγRaw_spec g (u i) l', hp_wu g l' i]
    have hγ_span : ∀ g x, γRaw g x - x ∈
        Submodule.span ℤ {y : X r | ∃ (g' : LB4.Aut F) (i : Fin n), y = u (τ g' i) - u i} := by
      intro g x
      let coeff := (hu_span x).choose
      have hcoeff : x = ∑ j, coeff j • u j := funext fun l => by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (hu_span x).choose_spec l
      have hdiff : γRaw g x - x = ∑ j, coeff j • (u (τ g j) - u j) := by
        apply huniq_w; intro i
        have hsub : ∀ a b : X r, pair (w i) (a - b) = pair (w i) a - pair (w i) b := fun a b => by
          simp [pair, mul_sub, Finset.sum_sub_distrib]
        have hsum_p : ∀ (m : Fin n) (f : Fin n → X r), pair (w m) (∑ j, f j) = ∑ j, pair (w m) (f j) := fun m f => by
          simp [pair, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
        have hsmul_p : ∀ (m : Fin n) (c : ℤ) (a : X r), pair (w m) (c • a) = c * pair (w m) a := fun m c a => by
          simp [pair, Finset.mul_sum]; congr 1; ext l; ring
        rw [hsub, hsum_p i]
        obtain ⟨i', rfl⟩ := (σ g).surjective i
        rw [hγRaw_spec g x i']
        conv_lhs => rw [hcoeff]
        rw [hsum_p i', hsum_p (σ g i'), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hsmul_p i', hsmul_p (σ g i'), hsmul_p (σ g i'), hsub, hp_wu g i' j, mul_sub]
      rw [hdiff]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, j, rfl⟩)
    -- Average `γRaw g` over the finite image `σ '' Set.univ`!
    let σIm : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun π => ∃ g : LB4.Aut F, σ g = π
    choose lift_π hlift_π using fun π : σIm => (Finset.mem_filter.mp π.property).2
    have hσIm_ne : σIm.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, ⟨1, map_one σ⟩⟩⟩
    let D_im : ℕ := σIm.card
    have hD_im_pos : 0 < D_im := Finset.card_pos.mpr hσIm_ne
    -- Apply `orth_split_coroot_center_simple hG₀_md` to `e_avg := ∑ π : σIm, γRaw (lift_π π) e`!
    let e_avg : X r := ∑ π : σIm, γRaw (lift_π π) e
    have he_avg_diff : D_im • e - e_avg ∈
        Submodule.span ℤ {y : X r | ∃ (g' : LB4.Aut F) (i : Fin n), y = u (τ g' i) - u i} := by
      have h1 : D_im • e - e_avg = ∑ π : σIm, -(γRaw (lift_π π) e - e) := by
        simp_rw [neg_sub]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe]
      rw [h1]
      exact Submodule.sum_mem _ fun π _ => Submodule.neg_mem _ (hγ_span (lift_π π) e)
    obtain ⟨M₀, hM₀_pos, hsplit⟩ := orth_split_coroot_center_simple hG₀_md
    obtain ⟨e_c, e_z, hsplit_eq, hez_orth, hec_coroot⟩ := hsplit e_avg
    -- Show `e_z` is BOTH central (`pair d.1 e_z = 0`) AND `σ(Γ)`-invariant (`pair (w (σ g i)) e_z = pair (w i) e_z`),
    -- and then `pair (gBlockSum i₀) e_z = 0` forces `e_z = 0`!
    have he_avg_inv : ∀ (g : LB4.Aut F) (i : Fin n), pair (w (σ g i)) e_avg = pair (w i) e_avg := by
      intro g i
      have hsum_p : ∀ (f : σIm → X r), pair (w (σ g i)) (∑ π : σIm, f π) =
          ∑ π : σIm, pair (w (σ g i)) (f π) := fun f => by
        simp [pair, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      have hsum_p2 : ∀ (f : σIm → X r), pair (w i) (∑ π : σIm, f π) =
          ∑ π : σIm, pair (w i) (f π) := fun f => by
        simp [pair, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hsum_p, hsum_p2]
      have hact_π : ∀ (π : σIm) (j : Fin n), pair (w j) (γRaw (lift_π π) e) = pair (w (π.val⁻¹ j)) e := by
        intro π j
        have h1 := hγRaw_spec (lift_π π) e (π.val⁻¹ j)
        rw [hlift_π π] at h1
        have h2 : π.val (π.val⁻¹ j) = j := by change (π.val * π.val⁻¹) j = j; simp
        rwa [h2] at h1
      simp_rw [hact_π]
      let mul_g : σIm ≃ σIm :=
        { toFun := fun π => ⟨σ g * π.val, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            obtain ⟨h_π, hh_π⟩ := (Finset.mem_filter.mp π.property).2
            exact ⟨g * h_π, by rw [map_mul, hh_π]⟩⟩
          invFun := fun π => ⟨(σ g)⁻¹ * π.val, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            obtain ⟨h_π, hh_π⟩ := (Finset.mem_filter.mp π.property).2
            exact ⟨g⁻¹ * h_π, by rw [map_mul, map_inv, hh_π]⟩⟩
          left_inv := fun π => Subtype.ext (by simp)
          right_inv := fun π => Subtype.ext (by simp) }
      rw [← Equiv.sum_comp mul_g]
      refine Finset.sum_congr rfl fun π _ => ?_
      change pair (w ((σ g * π.val)⁻¹ (σ g i))) e = pair (w (π.val⁻¹ i)) e
      rw [mul_inv_rev]
      change pair (w (π.val⁻¹ (((σ g)⁻¹ * σ g) i))) e = pair (w (π.val⁻¹ i)) e
      rw [inv_mul_cancel]; rfl
    -- Show `pair (gBlockSum i₀) e_avg = 0` and `pair (gBlockSum i₀) d.2 = 0` for all `d ∈ D₀`!
    have hsum_orth_coroot : ∀ (i₀ : Fin n), ∀ d ∈ D₀,
        pair (gBlockSum w D₀ (fun g => σ g) i₀) d.2 = 0 := by
      intro i₀ d hd
      obtain ⟨⟨hd1_ne, _⟩, _, g_r, _, hg_r⟩ := (hG₀_md.2.2.2.2.2.2 d.1 d.2).mp hd
      have hdet : g_r.val.det ≠ 0 := by
        have h1 : g_r.val.det * g_r.inv.det = 1 := by rw [← Matrix.det_mul, g_r.val_inv, Matrix.det_one]
        exact left_ne_zero_of_mul_eq_one h1
      rw [Matrix.det_apply] at hdet
      obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
      have hnz : ∀ i : Fin n, g_r.val (π i) i ≠ 0 := fun i hi => hπ (by
        rw [Finset.prod_eq_zero (f := fun i : Fin n => g_r.val (π i) i) (Finset.mem_univ i) hi, smul_zero])
      have hev_inj : ∀ a : X r, (∀ t : Fin r → (AlgebraicClosure F)ˣ, ev t a = 1) → a = 0 := by
        intro a ha; funext j; by_contra haj
        have hm : 0 < (a j).natAbs := Int.natAbs_pos.mpr haj
        have hroot : ∀ s : (AlgebraicClosure F)ˣ, s.val ^ (a j).natAbs = 1 := by
          intro s
          have hs := ha (Function.update 1 j s)
          have hp : ev (Function.update (1 : Fin r → (AlgebraicClosure F)ˣ) j s) a = s ^ a j := by
            unfold ev; rw [Finset.prod_eq_single j]
            · simp
            · intro i _ hij; simp [hij]
            · intro h; exact (h (Finset.mem_univ j)).elim
          rw [hp] at hs
          rcases Int.natAbs_eq (a j) with hpos | hneg
          · rw [hpos, zpow_natCast] at hs
            have h1 := congrArg Units.val hs
            rwa [Units.val_pow_eq_pow_val, Units.val_one] at h1
          · rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at hs
            have h1 := congrArg Units.val hs
            rwa [Units.val_pow_eq_pow_val, Units.val_one] at h1
        let poly : Polynomial (AlgebraicClosure F) := Polynomial.X ^ (a j).natAbs - 1
        have hpoly_ne : poly ≠ 0 := fun h0 => by
          have hc0 := congrArg (fun p : Polynomial (AlgebraicClosure F) => p.coeff (a j).natAbs) h0
          simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
            ↓reduceIte, Polynomial.coeff_zero] at hc0
          rw [ite_eq_right hm.ne', sub_zero] at hc0
          exact one_ne_zero hc0
        have hinf : ({x : AlgebraicClosure F | x ≠ 0}).Infinite := by
          have h1 := (Set.infinite_univ (α := AlgebraicClosure F)).sdiff (Set.finite_singleton 0)
          convert h1 using 1; ext x; simp
        exact hinf ((Finset.finite_toSet poly.roots.toFinset).subset fun x hx => by
          have hs : x ^ (a j).natAbs = 1 := hroot (Units.mk0 x hx)
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
          simp [poly, hs])
      have hwt : ∀ i : Fin n, w i = w (π i) - pair (w (π i)) d.2 • d.1 := by
        intro i; apply sub_eq_zero.mp; apply hev_inj; intro t
        have hmul : g_r.val * T w t = T w (fun l => t l / ev t d.1 ^ d.2 l) * g_r.val := by
          calc g_r.val * T w t = (g_r.val * T w t * g_r.inv) * g_r.val := by
                rw [Matrix.mul_assoc, Matrix.mul_assoc, g_r.inv_val, Matrix.mul_one]
            _ = _ := by rw [hg_r t]
        have hent := congrArg (fun M : Mat n (AlgebraicClosure F) => M (π i) i) hmul
        simp only [T, Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
        have heq_u : ev t (w i) = ev (fun l => t l / ev t d.1 ^ d.2 l) (w (π i)) :=
          Units.ext (mul_left_cancel₀ (hnz i) (hent.trans (mul_comm _ _)))
        have hrhs : ev (fun l => t l / ev t d.1 ^ d.2 l) (w (π i)) =
            ev t (w (π i) - pair (w (π i)) d.2 • d.1) := by
          unfold ev
          have h1 : ∀ l, (t l / (∏ a, t a ^ d.1 a) ^ d.2 l) ^ w (π i) l =
              t l ^ w (π i) l * ((∏ a, t a ^ d.1 a) ^ (-(w (π i) l * d.2 l))) := by
            intro l; rw [div_eq_mul_inv, mul_zpow, inv_zpow, ← zpow_neg, ← zpow_mul]; congr 2; ring
          simp_rw [h1, Finset.prod_mul_distrib]
          rw [TcV.powers]
          have hsum : (∑ l, -(w (π i) l * d.2 l)) = -(pair (w (π i)) d.2) := by
            simp [pair, Finset.sum_neg_distrib]
          rw [hsum, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun l _ => ?_
          rw [← zpow_mul, ← zpow_add]
          congr 1; change w (π i) l + d.1 l * -pair (w (π i)) d.2 = w (π i) l - pair (w (π i)) d.2 * d.1 l; ring
        rw [hrhs] at heq_u
        have hev_sub : ∀ x y : X r, ev t (x - y) = ev t x / ev t y := fun x y => by
          unfold ev; simp_rw [Pi.sub_apply, zpow_sub, ← div_eq_mul_inv, Finset.prod_div_distrib]
        rw [hev_sub, heq_u, div_self']
      have hπ_mem : ∀ i, i ∈ blk i₀ ↔ π i ∈ blk i₀ := fun i => by
        simp only [blk, gBlockSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hrel : gBlockRel w D₀ (fun g => σ g) i (π i) := fun e' he1 _ => by
          rw [hwt i]; unfold pair
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
            mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, d.1 l * e' l = 0 from he1 d hd, mul_zero, sub_zero]
        exact ⟨fun h => gBlockRel_trans h hrel, fun h => gBlockRel_trans h (gBlockRel_symm hrel)⟩
      have hsum_eq : gBlockSum w D₀ (fun g => σ g) i₀ =
          gBlockSum w D₀ (fun g => σ g) i₀ - pair (gBlockSum w D₀ (fun g => σ g) i₀) d.2 • d.1 := by
        have hbij : ∑ i ∈ blk i₀, w (π i) = gBlockSum w D₀ (fun g => σ g) i₀ :=
          Finset.sum_bij (fun i _ => π i) (fun i hi => (hπ_mem i).mp hi)
            (fun _ _ _ _ h => π.injective h)
            (fun j hj => ⟨π.symm j, (hπ_mem (π.symm j)).mpr (by simpa using hj), by simp⟩)
            (fun _ _ => rfl)
        have hbij2 : ∑ i ∈ blk i₀, pair (w (π i)) d.2 = pair (gBlockSum w D₀ (fun g => σ g) i₀) d.2 := by
          have h1 : ∑ i ∈ blk i₀, pair (w (π i)) d.2 = ∑ j ∈ blk i₀, pair (w j) d.2 :=
            Finset.sum_bij (fun i _ => π i) (fun i hi => (hπ_mem i).mp hi)
              (fun _ _ _ _ h => π.injective h)
              (fun j hj => ⟨π.symm j, (hπ_mem (π.symm j)).mpr (by simpa using hj), by simp⟩)
              (fun _ _ => rfl)
          rw [h1]; unfold gBlockSum pair; simp_rw [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        calc gBlockSum w D₀ (fun g => σ g) i₀
            = ∑ i ∈ blk i₀, (w (π i) - pair (w (π i)) d.2 • d.1) := Finset.sum_congr rfl fun i _ => hwt i
          _ = (∑ i ∈ blk i₀, w (π i)) - (∑ i ∈ blk i₀, pair (w (π i)) d.2) • d.1 := by
              rw [Finset.sum_sub_distrib, Finset.sum_smul]
          _ = _ := by rw [hbij, hbij2]
      have hzero : pair (gBlockSum w D₀ (fun g => σ g) i₀) d.2 • d.1 = 0 := by
        have h := congrArg (fun z => z - gBlockSum w D₀ (fun g => σ g) i₀) hsum_eq
        simp only [sub_self, sub_sub_cancel_left] at h
        exact neg_eq_zero.mp h.symm
      by_contra hne; apply hd1_ne; funext j
      have hj := congrFun hzero j; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      exact (mul_eq_zero.mp hj).resolve_left hne
    have hec_orth_sum : ∀ i₀, pair (gBlockSum w D₀ (fun g => σ g) i₀) e_c = 0 := by
      intro i₀
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_zero, ← prQ_toRat]
      refine Submodule.span_induction ?_ (by simp [prQ])
        (fun a b _ _ ha hb => by rw [prQ_add_right, ha, hb, add_zero])
        (fun c' a _ ha => by rw [prQ_smul_right, ha, mul_zero]) hec_coroot
      rintro _ ⟨b', hb', rfl⟩
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hb'
      rcases hb' with ⟨d, hd, rfl⟩
      rw [prQ_toRat, hsum_orth_coroot i₀ d hd, Int.cast_zero]
    have he_avg_orth_sum : ∀ i₀, pair (gBlockSum w D₀ (fun g => σ g) i₀) e_avg = 0 := by
      intro i₀
      have hsum_p : ∀ (f : σIm → X r), pair (gBlockSum w D₀ (fun g => σ g) i₀) (∑ π : σIm, f π) =
          ∑ π : σIm, pair (gBlockSum w D₀ (fun g => σ g) i₀) (f π) := fun f => by
        simp [pair, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hsum_p]
      refine Finset.sum_eq_zero fun π _ => ?_
      have h1 : pair (gBlockSum w D₀ (fun g => σ g) i₀) (γRaw (lift_π π) e) =
          pair (gBlockSum w D₀ (fun g => σ g) i₀) e := by
        unfold gBlockSum pair
        simp_rw [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_bij (fun i _ => (σ (lift_π π))⁻¹ i)
          (fun i hi => by
            have := (mem_gBlockSet_sigma_iff w D₀ (fun g => σ g) i₀ (lift_π π)⁻¹ i).mpr hi
            simpa [map_inv] using this)
          (fun _ _ _ _ h => (σ (lift_π π))⁻¹.injective h)
          (fun j hj => ⟨σ (lift_π π) j, (mem_gBlockSet_sigma_iff w D₀ (fun g => σ g) i₀ (lift_π π) j).mpr hj,
            by simp⟩)
          (fun i _ => by
            have := hγRaw_spec (lift_π π) e ((σ (lift_π π))⁻¹ i)
            simpa [pair] using this)
      rw [h1]
      exact congrFun hΦe i₀
    -- Show `e_z` is `σ(Γ)`-invariant (`e_z = M₀ • e_avg - e_c`, and `e_z` is the `BForm`-orthogonal
    -- projection of `M₀ • e_avg` onto `VCenter D₀`, which commutes with `σ(Γ)`!).
    -- Even simpler: `e_avg` is `σ(Γ)`-invariant AND `BForm` is `σ(Γ)`-invariant, so `projCenter (toRat e_avg)`
    -- is `σ(Γ)`-invariant! Check directly: for `g : Aut F`, `gammaActionQ g (projCenter (toRat e_avg))`
    -- lies in `VCenter D₀` and its difference from `toRat e_avg` lies in `VCoroot D₀`!
    -- Wait: we can prove `e_z` is `σ(Γ)`-invariant by checking `BForm` orthogonality directly:
    -- Let `e_z_avg := ∑ π : σIm, γRaw (lift_π π) e_z`. Since `D_im • e_z - e_z_avg` is in `(1-Γ)X`...
    -- EVEN SIMPLER!! Just average `e_z` over `σIm`! Wait: `γRaw g` preserves `VCenter D₀`!
    have hγ_pres_center : ∀ (g : LB4.Aut F) (x : X r),
        (∀ d ∈ D₀, pair d.1 x = 0) → ∀ d ∈ D₀, pair d.1 (γRaw g x) = 0 := by
      intro g x hx d hd
      -- By `hσ_G` and `hfix_c`, `σ g` preserves `G₀` and hence permutes roots `d.1` (`d ∈ D₀`)!
      obtain ⟨⟨hd1_ne, t_d, ht_d⟩, _, _⟩ := (hG₀_md.2.2.2.2.2.2 d.1 d.2).mp hd
      obtain ⟨i, j, hij⟩ : ∃ i j, t_d i j ≠ 0 := by
        by_contra! h0; exact ht_d.1 (Matrix.ext h0)
      have hd1_eq : d.1 = w i - w j := (ht_d.2.1 i j hij).symm
      -- Need `w ((σ g)⁻¹ i) - w ((σ g)⁻¹ j)` to be a root of `G₀` (hence orthogonal to `x`)!
      -- Proof: `T w (fun l => s ^ x l)` is central in `G₀` (by `central_torus_of_eval_roots_eq_one`)!
      -- Conjugate `G₀` by `σ g⁻¹`: `y ∈ G₀ → y^(σ g⁻¹) ∈ G₀`!
      -- Actually `central_of_orth_roots_entries` directly gives `∀ y ∈ G₀, pair (w a) x ≠ pair (w b) x → y a b = 0`!
      -- For `t_d` (tangent vector of `G₀` with `t_d i j ≠ 0`), apply `central_of_orth_roots_entries`?
      -- Wait: `t_d` is in the Lie algebra, and `pin` gives `coeff 1 = 0` for `f = X_{i,j}` if `pair (w a) x ≠ pair (w b) x`!
      -- YES!! Look at `hG₀_md` + `ht_d`: if `pair (w ((σ g)⁻¹ i)) x ≠ pair (w ((σ g)⁻¹ j)) x`, then
      -- EVERY `y ∈ G₀` has `y ((σ g)⁻¹ i) ((σ g)⁻¹ j) = 0`, so by `hσ_G`, EVERY `z ∈ G₀` has `z i j = 0`!
      -- Taking `f := MvPolynomial.X (true, i, j)` in `ht_d.2.2` gives `t_d i j = 0`, CONTRADICTION!!
      by_contra hne
      have hpair_ne : pair (w ((σ g)⁻¹ i)) x ≠ pair (w ((σ g)⁻¹ j)) x := by
        intro heq; apply hne
        rw [hd1_eq]
        have hsub : ∀ a b : X r, pair (a - b) (γRaw g x) = pair a (γRaw g x) - pair b (γRaw g x) := by
          intro a b; simp [pair, sub_mul, Finset.sum_sub_distrib]
        rw [hsub]
        have hi' := hγRaw_spec g x ((σ g)⁻¹ i)
        have hj' := hγRaw_spec g x ((σ g)⁻¹ j)
        have hi'' : pair (w i) (γRaw g x) = pair (w ((σ g)⁻¹ i)) x := by simpa using hi'
        have hj'' : pair (w j) (γRaw g x) = pair (w ((σ g)⁻¹ j)) x := by simpa using hj'
        rw [hi'', hj'', heq, sub_self]
      have hvan_ij : ∀ z ∈ G₀, z.val i j = 0 := by
        intro z hz
        obtain ⟨y, hyG, hy_eq⟩ := hσ_G g⁻¹ z ((hG₀_eq z).mp hz).1
        have hyG₀ : y ∈ G₀ := (hG₀_eq y).mpr ⟨hyG, fun a b hab => by
          have h1 := hy_eq (σ g a) (σ g b)
          rw [map_inv] at h1
          have h1' : y.val a b = z.val (σ g a) (σ g b) := by simpa using h1
          rw [h1']
          exact ((hG₀_eq z).mp hz).2 (σ g a) (σ g b) (by rwa [hfix_c g a, hfix_c g b])⟩
        have hy0 := central_of_orth_roots_entries n r (AlgebraicClosure F) G₀ w D₀ hG₀_md x hx
          y hyG₀ ((σ g)⁻¹ i) ((σ g)⁻¹ j) hpair_ne
        have h2 := hy_eq i j
        rw [map_inv] at h2
        exact h2.symm.trans hy0
      have hpin_eval := ht_d.2.2 (MvPolynomial.X (true, i, j)) (fun z hz => by simpa [cd] using hvan_ij z hz)
      simp [cd, Polynomial.coeff_C] at hpin_eval
      exact hij hpin_eval
    -- Now average `e_z` over `σIm`: `e_z_avg := ∑ π : σIm, γRaw (lift_π π) e_z`!
    let e_z_avg : X r := ∑ π : σIm, γRaw (lift_π π) e_z
    have heza_center : ∀ d ∈ D₀, pair d.1 e_z_avg = 0 := by
      intro d hd
      have hsum_p : pair d.1 e_z_avg = ∑ π : σIm, pair d.1 (γRaw (lift_π π) e_z) := by
        simp [e_z_avg, pair, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hsum_p]
      exact Finset.sum_eq_zero fun π _ => hγ_pres_center (lift_π π) e_z hez_orth d hd
    have heza_inv : ∀ (g : LB4.Aut F) (i : Fin n), pair (w (σ g i)) e_z_avg = pair (w i) e_z_avg := by
      intro g i
      have hsum_p : ∀ (a : X r) (f : σIm → X r), pair a (∑ π : σIm, f π) = ∑ π : σIm, pair a (f π) := by
        intro a f; simp [pair, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hsum_p, hsum_p]
      have hact_π : ∀ (π : σIm) (j : Fin n), pair (w j) (γRaw (lift_π π) e_z) = pair (w (π.val⁻¹ j)) e_z := by
        intro π j
        have h1 := hγRaw_spec (lift_π π) e_z (π.val⁻¹ j)
        rw [hlift_π π] at h1
        have h2 : π.val (π.val⁻¹ j) = j := by change (π.val * π.val⁻¹) j = j; simp
        rwa [h2] at h1
      simp_rw [hact_π]
      let mul_g : σIm ≃ σIm :=
        { toFun := fun π => ⟨σ g * π.val, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            obtain ⟨h_π, hh_π⟩ := (Finset.mem_filter.mp π.property).2
            exact ⟨g * h_π, by rw [map_mul, hh_π]⟩⟩
          invFun := fun π => ⟨(σ g)⁻¹ * π.val, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            obtain ⟨h_π, hh_π⟩ := (Finset.mem_filter.mp π.property).2
            exact ⟨g⁻¹ * h_π, by rw [map_mul, map_inv, hh_π]⟩⟩
          left_inv := fun π => Subtype.ext (by simp)
          right_inv := fun π => Subtype.ext (by simp) }
      rw [← Equiv.sum_comp mul_g]
      refine Finset.sum_congr rfl fun π _ => ?_
      change pair (w ((σ g * π.val)⁻¹ (σ g i))) e_z = pair (w (π.val⁻¹ i)) e_z
      rw [mul_inv_rev]
      change pair (w (π.val⁻¹ (((σ g)⁻¹ * σ g) i))) e_z = pair (w (π.val⁻¹ i)) e_z
      rw [inv_mul_cancel]; rfl
    -- Show `pair (gBlockSum i₀) e_z_avg = 0` for all `i₀`, hence `e_z_avg = 0`!
    have heza_zero : e_z_avg = 0 := by
      apply huniq_w; intro i₀
      have hsum_ez : pair (gBlockSum w D₀ (fun g => σ g) i₀) e_z = 0 := by
        have h1 : pair (gBlockSum w D₀ (fun g => σ g) i₀) (M₀ • e_avg) =
            pair (gBlockSum w D₀ (fun g => σ g) i₀) (e_c + e_z) := congrArg _ hsplit_eq
        have hadd_p : ∀ a x y : X r, pair a (x + y) = pair a x + pair a y := fun a x y => by
          simp [pair, mul_add, Finset.sum_add_distrib]
        have hsmul_p : ∀ a (m : ℕ) (x : X r), pair a (m • x) = (m : ℤ) * pair a x := fun a m x => by
          simp [pair, Finset.mul_sum]; congr 1; ext l; ring
        rw [hsmul_p, hadd_p, he_avg_orth_sum i₀, mul_zero, hec_orth_sum i₀, zero_add] at h1
        exact h1.symm
      have hsum_eza : pair (gBlockSum w D₀ (fun g => σ g) i₀) e_z_avg = 0 := by
        have hsum_p : pair (gBlockSum w D₀ (fun g => σ g) i₀) e_z_avg =
            ∑ π : σIm, pair (gBlockSum w D₀ (fun g => σ g) i₀) (γRaw (lift_π π) e_z) := by
          simp [e_z_avg, pair, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
        rw [hsum_p]
        refine Finset.sum_eq_zero fun π _ => ?_
        have h1 : pair (gBlockSum w D₀ (fun g => σ g) i₀) (γRaw (lift_π π) e_z) =
            pair (gBlockSum w D₀ (fun g => σ g) i₀) e_z := by
          unfold gBlockSum pair
          simp_rw [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_bij (fun i _ => (σ (lift_π π))⁻¹ i)
            (fun i hi => by
              have := (mem_gBlockSet_sigma_iff w D₀ (fun g => σ g) i₀ (lift_π π)⁻¹ i).mpr hi
              simpa [map_inv] using this)
            (fun _ _ _ _ h => (σ (lift_π π))⁻¹.injective h)
            (fun j hj => ⟨σ (lift_π π) j, (mem_gBlockSet_sigma_iff w D₀ (fun g => σ g) i₀ (lift_π π) j).mpr hj,
              by simp⟩)
            (fun i _ => by
              have := hγRaw_spec (lift_π π) e_z ((σ (lift_π π))⁻¹ i)
              simpa [pair] using this)
        rw [h1, hsum_ez]
      have hconst : pair (gBlockSum w D₀ (fun g => σ g) i₀) e_z_avg =
          ((blk i₀).card : ℤ) * pair (w i₀) e_z_avg := by
        unfold gBlockSum pair
        simp_rw [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        have h1 : ∀ i ∈ blk i₀, (∑ l, w i l * e_z_avg l) = pair (w i₀) e_z_avg := fun i hi =>
          ((Finset.mem_filter.mp hi).2 e_z_avg heza_center heza_inv).symm
        calc ∑ i ∈ blk i₀, ∑ l, w i l * e_z_avg l
            = ∑ _i ∈ blk i₀, pair (w i₀) e_z_avg := Finset.sum_congr rfl h1
          _ = ((blk i₀).card : ℤ) * pair (w i₀) e_z_avg := by simp [pair]
      rw [hconst] at hsum_eza
      have hcard_pos : 0 < (blk i₀).card := Finset.card_pos.mpr
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, gBlockRel_refl w D₀ (fun g => σ g) i₀⟩⟩
      have h0 := (mul_eq_zero.mp hsum_eza).resolve_left (by exact_mod_cast hcard_pos.ne')
      simpa [pair] using h0
    -- Conclude `K_c * M₀ * D_im • e` lies in `Span_ℤ({d.2} ∪ {u(τ g i) - u i})`!
    have hec_span : ∃ K_c : ℕ, 0 < K_c ∧ K_c • e_c ∈
        Submodule.span ℤ {x : X r | ∃ d ∈ D₀, x = d.2} := by
      have hle_c : VCoroot D₀ ≤ Submodule.span ℚ (Set.range fun d : D₀ => toRat d.val.2) := by
        rw [VCoroot, Submodule.span_le]
        rintro _ ⟨b', hb', rfl⟩
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hb'
        rcases hb' with ⟨d, hd, rfl⟩
        exact Submodule.subset_span ⟨⟨d, hd⟩, rfl⟩
      have hmem_c := hle_c hec_coroot
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem_c
      obtain ⟨f, hf⟩ := hmem_c
      let K_c : ℕ := ∏ d : D₀, (f d).den
      have hKc_pos : 0 < K_c := Finset.prod_pos fun d _ => Rat.den_pos _
      let m_c : D₀ → ℤ := fun d => (((K_c / (f d).den : ℕ) : ℤ) * (f d).num)
      refine ⟨K_c, hKc_pos, ?_⟩
      have hKe : K_c • e_c = ∑ d : D₀, m_c d • d.val.2 := by
        apply toRat_injective
        rw [toRat_nsmul, ← hf]
        have hsum_rat : toRat (∑ d : D₀, m_c d • d.val.2) = ∑ d : D₀, (m_c d : ℚ) • toRat d.val.2 := by
          funext l; simp [toRat, Finset.sum_apply]
        rw [hsum_rat, Finsupp.sum_fintype f (fun (i : D₀) a => a • toRat i.val.2) (fun _ => zero_smul ℚ _), Finset.smul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [smul_smul]; congr 1
        simp only [m_c, Int.cast_mul, Int.cast_natCast]
        have hdvd : (f d).den ∣ K_c := Finset.dvd_prod_of_mem _ (Finset.mem_univ d)
        have hden_ne : ((f d).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos _).ne'
        have hnum : ((f d).num : ℚ) = f d * ((f d).den : ℚ) := by
          symm; calc f d * ((f d).den : ℚ) = (f d).num / (f d).den * (f d).den := by rw [Rat.num_div_den]
            _ = _ := div_mul_cancel₀ _ hden_ne
        rw [hnum]
        calc (K_c : ℚ) * f d = f d * (((K_c / (f d).den) * (f d).den : ℕ) : ℚ) := by
              rw [Nat.div_mul_cancel hdvd]; ring
          _ = ((K_c / (f d).den : ℕ) : ℚ) * (f d * ((f d).den : ℚ)) := by rw [Nat.cast_mul]; ring
      rw [hKe]
      exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨d.val, d.property, rfl⟩)
    obtain ⟨K_c, hKc_pos, hKc_mem⟩ := hec_span
    let SpanAll : Submodule ℤ (X r) := Submodule.span ℤ (({x : X r | ∃ d ∈ D₀, x = d.2}) ∪
      {x : X r | ∃ (g : LB4.Aut F) (i : Fin n), x = u (τ g i) - u i})
    have hez_in : D_im • e_z ∈ SpanAll := by
      have h1 : D_im • e_z = D_im • e_z - e_z_avg := by rw [heza_zero, sub_zero]
      rw [h1]
      have h2 : D_im • e_z - e_z_avg = ∑ π : σIm, -(γRaw (lift_π π) e_z - e_z) := by
        simp only [e_z_avg, D_im, neg_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_coe]
      rw [h2]
      exact Submodule.sum_mem _ fun π _ => Submodule.neg_mem _
        (Submodule.span_mono Set.subset_union_right (hγ_span (lift_π π) e_z))
    apply hc₀_sat e
    refine ⟨K_c * D_im * M₀ * D_im, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hKc_pos hD_im_pos) hM₀_pos) hD_im_pos, ?_⟩
    have hdecomp : (K_c * D_im * M₀ * D_im) • e =
        (K_c * D_im * M₀) • (D_im • e - e_avg) + D_im • (K_c • e_c) + K_c • (D_im • e_z) := by
      funext l
      simp only [Pi.smul_apply, Pi.add_apply, nsmul_eq_mul]
      have hs := congrFun hsplit_eq l
      simp only [Pi.smul_apply, Pi.add_apply, nsmul_eq_mul] at hs
      calc ((K_c * D_im * M₀ * D_im : ℕ) : ℤ) * e l
          = ((K_c * D_im * M₀ : ℕ) : ℤ) * ((D_im : ℤ) * e l - e_avg l) +
            ((K_c * D_im : ℕ) : ℤ) * ((M₀ : ℤ) * e_avg l) := by push_cast; ring
        _ = ((K_c * D_im * M₀ : ℕ) : ℤ) * ((D_im : ℤ) * e l - e_avg l) +
            ((K_c * D_im : ℕ) : ℤ) * (e_c l + e_z l) := by rw [hs]
        _ = ((K_c * D_im * M₀ : ℕ) : ℤ) * ((D_im : ℤ) * e l - e_avg l) +
            (D_im : ℤ) * ((K_c : ℤ) * e_c l) + (K_c : ℤ) * ((D_im : ℤ) * e_z l) := by push_cast; ring
    rw [hdecomp]
    exact SpanAll.add_mem (SpanAll.add_mem
      (SpanAll.smul_mem ((K_c * D_im * M₀ : ℕ) : ℤ)
        (Submodule.span_mono Set.subset_union_right he_avg_diff))
      (SpanAll.smul_mem (D_im : ℤ) (Submodule.span_mono Set.subset_union_left hKc_mem)))
      (SpanAll.smul_mem (K_c : ℤ) hez_in)
  -- Factor `χ_c : X r →+ Additive ℂˣ` through `Φ.range` and extend to `Fin n → ℤ`!
  let χ_c : X r →+ Additive ℂˣ :=
    { toFun := fun e => Additive.ofMul (Units.map ι.toMonoidHom (ev c₀ e))
      map_zero' := by simp [ev]
      map_add' := fun e₁ e₂ => by
        change Additive.ofMul (Units.map ι.toMonoidHom (ev c₀ (e₁ + e₂))) =
          Additive.ofMul (Units.map ι.toMonoidHom (ev c₀ e₁)) +
          Additive.ofMul (Units.map ι.toMonoidHom (ev c₀ e₂))
        rw [← ofMul_mul, ← map_mul]
        congr 2; unfold ev; simp [zpow_add, Finset.prod_mul_distrib] }
  let Im : Submodule ℤ (Fin n → ℤ) := LinearMap.range Φ
  choose pre hpre using fun y : Im => y.property
  let χ_Im : Im →+ Additive ℂˣ :=
    { toFun := fun y => χ_c (pre y)
      map_zero' := by
        have h0 : Φ (pre 0) = 0 := hpre 0
        have hev1 : ev c₀ (pre 0) = 1 := hker_kill (pre 0) h0
        simp [χ_c, hev1]
      map_add' := fun y₁ y₂ => by
        have hdiff : Φ (pre (y₁ + y₂) - (pre y₁ + pre y₂)) = 0 := by
          rw [map_sub, map_add, hpre, hpre, hpre]; change (y₁.val + y₂.val) - (y₁.val + y₂.val) = 0; abel
        have hev1 : ev c₀ (pre (y₁ + y₂) - (pre y₁ + pre y₂)) = 1 := hker_kill _ hdiff
        have h0 : χ_c (pre (y₁ + y₂) - (pre y₁ + pre y₂)) = 0 := by simp [χ_c, hev1]
        rw [map_sub, map_add, sub_eq_zero] at h0
        exact h0 }
  obtain ⟨F_ext, hF_ext⟩ := extend_hom_from_submodule Im χ_Im
  have hF_Φ : ∀ e : X r, F_ext (Φ e) = χ_c e := by
    intro e
    have hmem : Φ e ∈ Im := ⟨e, rfl⟩
    rw [hF_ext (Φ e) hmem]
    change χ_c (pre ⟨Φ e, hmem⟩) = χ_c e
    have hdiff : Φ (pre ⟨Φ e, hmem⟩ - e) = 0 := by rw [map_sub, hpre, sub_self]
    have h0 : χ_c (pre ⟨Φ e, hmem⟩ - e) = 0 := by simp [χ_c, hker_kill _ hdiff]
    rwa [map_sub, sub_eq_zero] at h0
  choose b_c hb_c using fun i₀ : Fin n =>
    complex_units_exists_pow (Additive.toMul (F_ext (Pi.single i₀ 1))) hb_pos
  -- Step 5: Define `ψ x := ∏ i₀, b_c i₀ ^ degG i₀ x` and verify ALL 5 properties!
  let ψ : A →* ℂˣ :=
    { toFun := fun x => ∏ i₀ : Fin n, b_c i₀ ^ degG i₀ x
      map_one' := by simp [hdegG_one]
      map_mul' := fun x y => by simp [hdegG_mul, zpow_add, Finset.prod_mul_distrib] }
  have hψ_K : ∀ x : A, (∀ v, x v ∈ K v) → ψ x = 1 := by
    intro x hx
    change ∏ i₀ : Fin n, b_c i₀ ^ degG i₀ x = 1
    apply Finset.prod_eq_one; intro i₀ _
    have h0 : degG i₀ x = 0 := by
      simp only [degG, hordVal_K _ i₀ _ (hx _), mul_zero, finsum_zero]
    rw [h0, zpow_zero]
  refine ⟨ψ, ?_, ?_, hψ_K, ?_, ?_⟩
  · -- `IsLocallyConstant ψ` from openness of `K v` and `a * K`!
    have hK_open : ∀ v, IsOpen (K v : Set (H v)) := by
      intro v
      have hO_open : IsOpen ((Valued.v (R := LB4.K (V v))).valuationSubring : Set (LB4.K (V v))) :=
        Valued.isOpen_valuationSubring (LB4.K (V v))
      have hset : (K v : Set (H v)) =
          ⋂ (i : Fin n) (j : Fin n),
            ((fun g : H v => g.val.val i j) ⁻¹' ((Valued.v (R := LB4.K (V v))).valuationSubring : Set _)) ∩
            ((fun g : H v => g.val.inv i j) ⁻¹' ((Valued.v (R := LB4.K (V v))).valuationSubring : Set _)) := by
        ext g; simp [hK]
      rw [hset]
      let Mv := Matrix (Fin n) (Fin n) (LB4.K (V v))
      have hval_cont : Continuous (fun g : H v => (g.val.val : Mv)) :=
        (continuous_fst.comp (continuous_induced_dom (f := Units.embedProduct Mv))).comp
          continuous_subtype_val
      have hinv_cont : Continuous (fun g : H v => (g.val.inv : Mv)) :=
        (MulOpposite.continuous_unop.comp
          (continuous_snd.comp (continuous_induced_dom (f := Units.embedProduct Mv)))).comp
          continuous_subtype_val
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => IsOpen.inter ?_ ?_
      · exact hO_open.preimage ((continuous_apply j).comp ((continuous_apply i).comp hval_cont))
      · exact hO_open.preimage ((continuous_apply j).comp ((continuous_apply i).comp hinv_cont))
    have hmul_cont_v : ∀ (v : LB4.Place F) (c : H v), Continuous (fun g : H v => c * g) := by
      intro v c
      let Mv := Matrix (Fin n) (Fin n) (LB4.K (V v))
      rw [continuous_induced_rng]
      change Continuous (fun g : H v => (c.val * g.val : Mvˣ))
      rw [continuous_induced_rng]
      have hval_cont : Continuous (fun g : H v => (g.val.val : Mv)) :=
        (continuous_fst.comp (continuous_induced_dom (f := Units.embedProduct Mv))).comp
          continuous_subtype_val
      have hinv_cont : Continuous (fun g : H v => (g.val.inv : Mv)) :=
        (MulOpposite.continuous_unop.comp
          (continuous_snd.comp (continuous_induced_dom (f := Units.embedProduct Mv)))).comp
          continuous_subtype_val
      have hmat_mul_left : ∀ (C : Mv), Continuous (fun X : Mv => C * X) := by
        intro C
        refine continuous_pi fun i => continuous_pi fun j => ?_
        have hsum : ∀ s : Finset (Fin n), Continuous (fun X : Mv => ∑ l ∈ s, C i l * X l j) := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert l s hl ih =>
            simp_rw [Finset.sum_insert hl]
            have hx : Continuous (fun X : Mv => X l j) :=
              (continuous_apply j).comp (continuous_apply l)
            exact (continuous_const.mul hx).add ih
        have heq : (fun X : Mv => (C * X) i j) = fun X : Mv => ∑ l : Fin n, C i l * X l j :=
          funext fun X => Matrix.mul_apply
        rw [heq]
        exact hsum Finset.univ
      have hmat_mul_right : ∀ (C : Mv), Continuous (fun X : Mv => X * C) := by
        intro C
        refine continuous_pi fun i => continuous_pi fun j => ?_
        have hsum : ∀ s : Finset (Fin n), Continuous (fun X : Mv => ∑ l ∈ s, X i l * C l j) := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert l s hl ih =>
            simp_rw [Finset.sum_insert hl]
            have hx : Continuous (fun X : Mv => X i l) :=
              (continuous_apply l).comp (continuous_apply i)
            exact (hx.mul continuous_const).add ih
        have heq : (fun X : Mv => (X * C) i j) = fun X : Mv => ∑ l : Fin n, X i l * C l j :=
          funext fun X => Matrix.mul_apply
        rw [heq]
        exact hsum Finset.univ
      exact Continuous.prodMk ((hmat_mul_left c.val.val).comp hval_cont)
        (MulOpposite.continuous_op.comp ((hmat_mul_right c.val.inv).comp hinv_cont))
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    have hSa_fin : {v : LB4.Place F | a v ∉ K v}.Finite := a.property
    let S_a : Finset (LB4.Place F) := hSa_fin.toFinset
    have hopen_out : IsOpen {x : A | ∀ v, v ∉ S_a → x v ∈ K v} := by
      have h1 : IsOpen {x : A | ∀ v ∈ (S_aᶜ : Set (LB4.Place F)), x v ∈ K v} :=
        RestrictedProduct.isOpen_forall_imp_mem (A := fun v => (K v : Set (H v)))
          (fun v => hK_open v)
      exact h1
    have hopen_in : IsOpen {x : A | ∀ v ∈ S_a, (a v)⁻¹ * x v ∈ K v} := by
      have heq : {x : A | ∀ v ∈ S_a, (a v)⁻¹ * x v ∈ K v} =
          ⋂ v ∈ (S_a : Set (LB4.Place F)),
            (fun x : A => x v) ⁻¹' ((fun y : H v => (a v)⁻¹ * y) ⁻¹' (K v : Set (H v))) := by
        ext x; simp
      rw [heq]
      refine S_a.finite_toSet.isOpen_biInter fun v _ =>
        ((hK_open v).preimage (hmul_cont_v v (a v)⁻¹)).preimage (RestrictedProduct.continuous_eval v)
    have hnbhd : {x : A | ∀ v, (a⁻¹ * x) v ∈ K v} ∈ 𝓝 a := by
      have heq : {x : A | ∀ v, (a⁻¹ * x) v ∈ K v} =
          {x : A | ∀ v, v ∉ S_a → x v ∈ K v} ∩ {x : A | ∀ v ∈ S_a, (a v)⁻¹ * x v ∈ K v} := by
        ext x; constructor
        · intro hx
          refine ⟨fun v hv => ?_, fun v _ => hx v⟩
          have haK : a v ∈ K v := by
            by_contra hnot; exact hv (hSa_fin.mem_toFinset.mpr hnot)
          have hmul : a v * ((a v)⁻¹ * x v) ∈ K v := (K v).mul_mem haK (hx v)
          simpa [mul_inv_cancel_left] using hmul
        · rintro ⟨hout, hin⟩ v
          by_cases hv : v ∈ S_a
          · exact hin v hv
          · have haK : a v ∈ K v := by
              by_contra hnot; exact hv (hSa_fin.mem_toFinset.mpr hnot)
            exact (K v).mul_mem ((K v).inv_mem haK) (hout v hv)
      rw [heq]
      refine (hopen_out.inter hopen_in).mem_nhds ⟨fun v hv => ?_, fun v _ => ?_⟩
      · by_contra hnot; exact hv (hSa_fin.mem_toFinset.mpr hnot)
      · rw [inv_mul_cancel]; exact (K v).one_mem
    filter_upwards [hnbhd] with x hx
    have h1 : ψ (a⁻¹ * x) = 1 := hψ_K (a⁻¹ * x) hx
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  · -- `rat x → ψ x = 1` via `LB4.all_degrees`!
    rintro x ⟨y, ⟨hsep, hγ⟩, hinc⟩
    change ∏ i₀ : Fin n, b_c i₀ ^ degG i₀ x = 1
    apply Finset.prod_eq_one; intro i₀ _
    obtain ⟨r_y, hr_y⟩ := hdesc_rat i₀ y hsep hγ
    have hry_ne : r_y ≠ 0 := by
      intro h0
      obtain ⟨k_F, _, _, _, hglob_F⟩ := V4WTDU.exists_isGlobalFunctionField_const p F
      obtain ⟨v₀⟩ := LB4Liuxiv.nonempty_place hglob_F
      let v : LB4.Place F := LB4.placeMap hglob_F v₀
      have hdet_eq : (detGBlock v i₀ (x v)).val = LB4.inc (V v) (algebraMap F (AlgebraicClosure F) r_y) := by
        rw [hr_y]
        change ((x v).val.val.submatrix _ _).det = _
        simp only [Matrix.det_apply, map_sum]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
        congr 1
        exact Finset.prod_congr rfl fun a _ => hinc v (π a).val a.val
      rw [h0, map_zero, map_zero] at hdet_eq
      exact (detGBlock v i₀ (x v)).ne_zero hdet_eq
    obtain ⟨o, S_fin, ho_out, hvo, hsum0⟩ := LB4.all_degrees p V t_v hV ht_v (Units.mk0 r_y hry_ne)
    have hord_eq : ∀ v : LB4.Place F, ordVal v i₀ (x v) = o v := by
      intro v
      apply LB4.uniform_inj (ht_v v)
      dsimp only
      rw [← hordVal_spec v i₀ (x v), ← hvo v]
      congr 1
      change ((x v).val.val.submatrix _ _).det = LB4.inc (V v) (algebraMap F (AlgebraicClosure F) r_y)
      rw [hr_y]
      simp only [Matrix.det_apply, map_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
      congr 1
      exact Finset.prod_congr rfl fun a _ => hinc v (π a).val a.val
    have hdeg0 : degG i₀ x = 0 := by
      simp only [degG, hord_eq]
      rw [finsum_eq_sum_of_support_subset _ (fun v hv => by
        by_contra hnot; exact hv (by simp [ho_out v hnot]))]
      exact hsum0
    rw [hdeg0, zpow_zero]
  · -- `rad b x → ψ x = 1` via `det_of_graded_tri`!
    intro b x hrad
    change ∏ i₀ : Fin n, b_c i₀ ^ degG i₀ x = 1
    apply Finset.prod_eq_one; intro i₀ _
    have hord0 : ∀ v : LB4.Place F, ordVal v i₀ (x v) = 0 := by
      intro v
      have hdet1 : (detGBlock v i₀ (x v)).val = 1 := by
        change ((x v).val.val.submatrix (fun a : blk i₀ => a.val) (fun a : blk i₀ => a.val)).det = 1
        rw [det_of_graded_tri (fun a : blk i₀ => pair (w a.val) b)]
        · refine Finset.prod_eq_one fun a _ => ?_
          simpa using hrad v a.val a.val le_rfl
        · intro a₁ a₂ hle hne
          have hne_val : a₁.val ≠ a₂.val := fun h => hne (Subtype.ext h)
          simpa [Matrix.one_apply_ne hne_val] using hrad v a₁.val a₂.val hle
      apply LB4.uniform_inj (ht_v v)
      dsimp only
      rw [← hordVal_spec v i₀ (x v), hdet1, map_one, zpow_zero]
    have hdeg0 : degG i₀ x = 0 := by simp [degG, hord0]
    rw [hdeg0, zpow_zero]
  · -- Evaluation on `mulSingle K v a` for `upper a e`!
    intro v g hg t ht a e hupper
    have hval_t : Valued.v t = Valued.v (t_v v) := by
      have hlt_iff : ∀ y : LB4.K (V v),
          (y ∈ (Valued.v (R := LB4.K (V v))).valuationSubring ∧
            (y = 0 ∨ y⁻¹ ∉ (Valued.v (R := LB4.K (V v))).valuationSubring)) ↔ Valued.v y < 1 := by
        intro y
        change (Valued.v y ≤ 1 ∧ (y = 0 ∨ ¬ Valued.v y⁻¹ ≤ 1)) ↔ Valued.v y < 1
        by_cases hy0 : y = 0
        · subst hy0; simp
        · rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hy0))]
          exact ⟨fun ⟨_, h⟩ => lt_of_not_ge (h.resolve_left hy0), fun hlt => ⟨hlt.le, Or.inr (not_le_of_gt hlt)⟩⟩
      have ht_lb4 : LB4.Uniform (V v) t :=
        ⟨ht.1, ht.2.1, fun y hy => by rw [← hlt_iff y]; exact ht.2.2 y hy⟩
      exact ht_lb4.same (ht_v v)
    have hord_a : ∀ i₀ : Fin n, ordVal v i₀ a = pair (gBlockSum w D₀ (fun g => σ g) i₀) e := by
      intro i₀
      have hdet_a : (detGBlock v i₀ a).val = t ^ pair (gBlockSum w D₀ (fun g => σ g) i₀) e := by
        change (a.val.val.submatrix (fun x : blk i₀ => x.val) (fun x : blk i₀ => x.val)).det = _
        rw [det_of_graded_tri (fun x : blk i₀ => pair (w x.val) h)]
        · have hdiag : ∀ x : blk i₀, a.val.val x.val x.val = t ^ pair (w x.val) e := fun x => by
            simpa using hupper x.val x.val le_rfl
          simp_rw [Matrix.submatrix_apply, hdiag]
          rw [Finset.prod_coe_sort (blk i₀) (fun i => t ^ pair (w i) e)]
          have ht0 : t ≠ 0 := ht.2.1
          have hprod : ∀ s : Finset (Fin n), (∏ i ∈ s, t ^ pair (w i) e) = t ^ ∑ i ∈ s, pair (w i) e := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | @insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ht0]
          rw [hprod]
          congr 1; unfold gBlockSum pair
          simp_rw [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
        · intro x₁ x₂ hle hne
          have hne_v : x₁.val ≠ x₂.val := fun h => hne (Subtype.ext h)
          simpa [hne_v] using hupper x₁.val x₂.val hle
      apply LB4.uniform_inj (ht_v v)
      dsimp only
      rw [← hordVal_spec v i₀ a, hdet_a, map_zpow₀, hval_t]
    have hdeg_a : ∀ i₀ : Fin n, degG i₀ (RestrictedProduct.mulSingle K v a) =
        (LB4.fdeg p v : ℤ) * pair (gBlockSum w D₀ (fun g => σ g) i₀) e := by
      intro i₀
      simp only [degG]
      rw [finsum_eq_single _ v (fun w' hw' => by
        have h1 : RestrictedProduct.mulSingle K v a w' = 1 :=
          RestrictedProduct.mulSingle_eq_of_ne K a hw'
        rw [h1, hordVal_K w' i₀ 1 (K w').one_mem, mul_zero])]
      rw [RestrictedProduct.mulSingle_eq_same, hord_a i₀]
    obtain ⟨hdeg_pos, hsz_eq⟩ := hdeg_frob v g hg
    have hfdeg_eq : (LB4.fdeg p v : ℤ) = (b_deg : ℤ) * degW g.val := by
      have h1 : LB4.fdeg p v = b_deg * (degW g.val).toNat := by
        unfold LB4.fdeg; rw [hsz_eq, ← pow_mul, Nat.log_pow hp.out.one_lt]
      rw [h1, Nat.cast_mul, Int.toNat_of_nonneg hdeg_pos.le]
    have hψ_val : ψ (RestrictedProduct.mulSingle K v a) =
        (Units.map ι.toMonoidHom (ev c₀ e)) ^ degW g.val := by
      have hprod : ∏ i₀ : Fin n, b_c i₀ ^ ((b_deg : ℤ) * Φ e i₀) =
          Units.map ι.toMonoidHom (ev c₀ e) := by
        have hstep : ∏ i₀ : Fin n, (b_c i₀ ^ b_deg) ^ Φ e i₀ =
            Additive.toMul (F_ext (Φ e)) := by
          have hdecomp : Φ e = ∑ i₀ : Fin n, Φ e i₀ • Pi.single i₀ (1 : ℤ) := by
            funext i₀; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hdecomp, map_sum]
          rw [toMul_sum]
          refine Finset.prod_congr rfl fun i₀ _ => ?_
          rw [map_zsmul, toMul_zsmul, hb_c i₀]
        rw [hF_Φ e] at hstep
        change ∏ i₀ : Fin n, (b_c i₀ ^ b_deg) ^ Φ e i₀ = Units.map ι.toMonoidHom (ev c₀ e) at hstep
        simpa only [← zpow_natCast, ← zpow_mul] using hstep
      change ∏ i₀ : Fin n, b_c i₀ ^ degG i₀ (RestrictedProduct.mulSingle K v a) = _
      rw [← hprod, ← Finset.prod_zpow]
      refine Finset.prod_congr rfl fun i₀ _ => ?_
      rw [hdeg_a, hfdeg_eq, ← zpow_mul]
      congr 1
      change (b_deg : ℤ) * degW g.val * Φ e i₀ = (b_deg : ℤ) * Φ e i₀ * degW g.val
      ring
    rw [hψ_val, Units.val_zpow_eq_zpow_val]
    simp only [Units.coe_map, ev, map_prod, Units.coe_prod,
      Units.val_zpow_eq_zpow_val]
    rw [← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (ι ((c₀ j).val ^ e j)) ^ degW g.val = (ι ((c₀ j).val ^ degW g.val)) ^ e j
    rw [map_zpow₀, map_zpow₀, ← zpow_mul, ← zpow_mul, mul_comm]

end AdelicBlockDet

end
end V4ELCDS
