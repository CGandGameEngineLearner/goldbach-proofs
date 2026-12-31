import Conjectures.EdgePublic.FerroLabelledMixingWindow.LargePTail

namespace FerroPermCmp

open Finset BigOperators

section WPermAndBkSpace

noncomputable def WPermTorus (l k : ℕ) : Submodule ℝ (ESpace (Equiv.Perm (Torus l))) :=
  VPermTorus l k ⊓ (VPermTorus l (k - 1))ᗮ

lemma VPermTorus_mono (l : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    VPermTorus l k₁ ≤ VPermTorus l k₂ := by
  apply Submodule.span_mono
  rintro v ⟨S, hSc, hv⟩
  exact ⟨S, hSc.trans h, hv⟩

lemma WPermTorus_torusGen_inv (l k : ℕ) :
    ∀ v ∈ WPermTorus l k, torusGen l (permAct l) v ∈ WPermTorus l k := fun v hv =>
  ⟨VPermTorus_torusGen_inv l k v hv.1,
   torusGen_preserves_orth l (permAct l) (VPermTorus_torusGen_inv l (k - 1)) v hv.2⟩

private lemma submodule_sup_inf_orth {α : Type*} [Fintype α] [DecidableEq α]
    {U V : Submodule ℝ (ESpace α)} (hUV : U ≤ V) :
    U ⊔ (V ⊓ Uᗮ) = V := by
  apply le_antisymm (sup_le hUV inf_le_left)
  intro v hv
  let b1 := stdOrthonormalBasis ℝ U
  let p : ESpace α := ∑ i, inner ℝ ((b1 i : U) : ESpace α) v • (b1 i : U).1
  have hpU : p ∈ U := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b1 i).2
  have hdiff_orth : v - p ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hu_eq : u = ∑ i, inner ℝ ((b1 i : U) : ESpace α) u • (b1 i : U).1 := by
      have := congr_arg Subtype.val (b1.sum_repr' ⟨u, hu⟩)
      simpa using this.symm
    rw [hu_eq, sum_inner]
    apply Finset.sum_eq_zero; intro i _
    rw [inner_smul_left, conj_trivial, inner_sub_right]
    have hpi : inner ℝ ((b1 i : U) : ESpace α) p = inner ℝ ((b1 i : U) : ESpace α) v := by
      dsimp only [p]
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_right]
        have h1 : inner ℝ ((b1 i : U) : ESpace α) (b1 i : U).1 = 1 := by
          change inner ℝ (b1 i) (b1 i) = 1
          rw [real_inner_self_eq_norm_sq, b1.orthonormal.1 i, one_pow]
        rw [h1, mul_one]
      · intro j _ hne
        rw [inner_smul_right]
        have h0 : inner ℝ ((b1 i : U) : ESpace α) (b1 j : U).1 = 0 := by
          change inner ℝ (b1 i) (b1 j) = 0
          exact b1.orthonormal.2 hne.symm
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hpi, sub_self, mul_zero]
  have hEq : p + (v - p) = v := by abel
  rw [← hEq]
  exact Submodule.add_mem_sup hpU ⟨Submodule.sub_mem _ hv (hUV hpU), hdiff_orth⟩

lemma subTrace_add_inf_orth {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (t : ℝ) {U V : Submodule ℝ (ESpace α)} (hUV : U ≤ V) :
    subTrace l A t V = subTrace l A t U + subTrace l A t (V ⊓ Uᗮ) := by
  let W : Submodule ℝ (ESpace α) := V ⊓ Uᗮ
  let b1 := stdOrthonormalBasis ℝ U
  let b2 := stdOrthonormalBasis ℝ W
  let f : Fin (Module.finrank ℝ U) ⊕ Fin (Module.finrank ℝ W) → V :=
    Sum.elim (fun i => ⟨(b1 i : U).1, hUV (b1 i).2⟩) (fun j => ⟨(b2 j : W).1, (b2 j).2.1⟩)
  have horth : Orthonormal ℝ f := by
    constructor
    · rintro (i | j)
      · change ‖(b1 i : U)‖ = 1; exact b1.orthonormal.1 i
      · change ‖(b2 j : W)‖ = 1; exact b2.orthonormal.1 j
    · rintro (i₁ | j₁) (i₂ | j₂) hne
      · change inner ℝ (b1 i₁) (b1 i₂) = 0
        exact b1.orthonormal.2 fun h => hne (congr_arg Sum.inl h)
      · change inner ℝ (b1 i₁ : U).1 (b2 j₂ : W).1 = 0
        exact Submodule.inner_right_of_mem_orthogonal (b1 i₁).2 (b2 j₂).2.2
      · change inner ℝ (b2 j₁ : W).1 (b1 i₂ : U).1 = 0
        exact Submodule.inner_left_of_mem_orthogonal (b1 i₂).2 (b2 j₁).2.2
      · change inner ℝ (b2 j₁) (b2 j₂) = 0
        exact b2.orthonormal.2 fun h => hne (congr_arg Sum.inr h)
  have hinf : U ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hv.1 hv.2.2)
  have hdim_sum : Module.finrank ℝ U + Module.finrank ℝ W = Module.finrank ℝ V := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [submodule_sup_inf_orth hUV, hinf, finrank_bot, add_zero] at h
    exact h.symm
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    have hcard : Fintype.card (Fin (Module.finrank ℝ U) ⊕ Fin (Module.finrank ℝ W)) =
        Module.finrank ℝ V := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hdim_sum]
    have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range f)) = Module.finrank ℝ V := by
      rw [finrank_span_eq_card horth.linearIndependent, hcard]
    rw [Submodule.eq_top_of_finrank_eq hdim]
  let bV : OrthonormalBasis (Fin (Module.finrank ℝ U) ⊕ Fin (Module.finrank ℝ W)) ℝ V :=
    OrthonormalBasis.mk horth hspan
  have hbV : ∀ x, bV x = f x := fun x => congr_fun (OrthonormalBasis.coe_mk horth hspan) x
  rw [subTrace_eq_sum_onb l A t V bV, Fintype.sum_sum_type]
  have h1 : ∑ i : Fin (Module.finrank ℝ U),
      inner ℝ ((bV (Sum.inl i) : V) : ESpace α) (heatOp l A t ((bV (Sum.inl i) : V) : ESpace α)) =
      subTrace l A t U := by
    unfold subTrace
    apply Finset.sum_congr rfl; intro i _
    rw [hbV (Sum.inl i)]; rfl
  have h2 : ∑ j : Fin (Module.finrank ℝ W),
      inner ℝ ((bV (Sum.inr j) : V) : ESpace α) (heatOp l A t ((bV (Sum.inr j) : V) : ESpace α)) =
      subTrace l A t W := by
    unfold subTrace
    apply Finset.sum_congr rfl; intro j _
    rw [hbV (Sum.inr j)]; rfl
  rw [h1, h2]

lemma subTrace_VPermTorus_zero (l : ℕ) (t : ℝ) :
    subTrace l (permAct l) t (VPermTorus l 0) = 1 := by
  let c : ESpace (Equiv.Perm (Torus l)) :=
    (1 / Real.sqrt (Fintype.card (Equiv.Perm (Torus l)) : ℝ)) • toE fun _ => (1 : ℝ)
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Torus l)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Torus l))
  have hc_mem : c ∈ VPermTorus l 0 := by
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨∅, by simp, fun _ _ _ => rfl⟩
  have hV0_eq : VPermTorus l 0 = Submodule.span ℝ ({c} : Set (ESpace (Equiv.Perm (Torus l)))) := by
    apply le_antisymm
    · rw [VPermTorus, Submodule.span_le]
      rintro v ⟨S, hSc, hv⟩
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hSc)
      subst hS0
      have hv_const : ∀ σ, v.ofLp σ = v.ofLp 1 := fun σ => hv σ 1 (by simp)
      have hv_eq : v = (v.ofLp 1 * Real.sqrt (Fintype.card (Equiv.Perm (Torus l)) : ℝ)) • c := by
        ext σ
        simp only [c, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, toE]
        have hsq : Real.sqrt (Fintype.card (Equiv.Perm (Torus l)) : ℝ) ≠ 0 :=
          (Real.sqrt_pos.mpr hcard_pos).ne'
        rw [hv_const σ]; field_simp
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]; exact hc_mem
  have hc_norm : ‖c‖ = 1 := by
    have hsq : ‖c‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum]
      simp only [c, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, toE,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_one, div_pow, one_pow, Real.sq_sqrt hcard_pos.le]
      field_simp
    nlinarith [norm_nonneg c]
  let f : Unit → VPermTorus l 0 := fun _ => ⟨c, hc_mem⟩
  have horth : Orthonormal ℝ f := by
    constructor
    · intro _; change ‖c‖ = 1; exact hc_norm
    · intro a b hne; exact absurd (Subsingleton.elim a b) hne
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    intro v _
    have hv' : v.1 ∈ Submodule.span ℝ ({c} : Set (ESpace (Equiv.Perm (Torus l)))) := hV0_eq ▸ v.2
    rw [Submodule.mem_span_singleton] at hv'
    obtain ⟨r, hr⟩ := hv'
    have : v = r • f () := Subtype.ext hr.symm
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  let b : OrthonormalBasis Unit ℝ (VPermTorus l 0) := OrthonormalBasis.mk horth hspan
  have hb : b () = ⟨c, hc_mem⟩ := congr_fun (OrthonormalBasis.coe_mk horth hspan) ()
  rw [subTrace_eq_sum_onb l (permAct l) t (VPermTorus l 0) b, Fintype.sum_unique]
  have hbc : ((b () : VPermTorus l 0) : ESpace (Equiv.Perm (Torus l))) = c :=
    congr_arg Subtype.val hb
  rw [hbc]
  have heig : torusGen l (permAct l) c = (0 : ℝ) • c := by
    rw [zero_smul]
    ext σ
    rw [torusGen_apply]
    simp only [WithLp.ofLp_zero, Pi.zero_apply]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero; intro e _
    simp [c, toE]
  rw [heatOp_eigenvalue l (permAct l) t 0 heig, mul_zero, Real.exp_zero, one_smul,
    real_inner_self_eq_norm_sq, hc_norm, one_pow]

lemma subTrace_VPermTorus_telescope (l k0 : ℕ) (t : ℝ) :
    subTrace l (permAct l) t (VPermTorus l k0) =
      1 + ∑ k ∈ Finset.Icc 1 k0, subTrace l (permAct l) t (WPermTorus l k) := by
  induction k0 with
  | zero =>
    simp [subTrace_VPermTorus_zero]
  | succ m ih =>
    have hsplit := subTrace_add_inf_orth l (permAct l) t (VPermTorus_mono l (Nat.le_succ m))
    have hW : VPermTorus l (m + 1) ⊓ (VPermTorus l m)ᗮ = WPermTorus l (m + 1) := rfl
    rw [hsplit, hW, ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    ring

def MissingCoord (l k : ℕ) : Submodule ℝ (ESpace (OmegaK l k)) :=
  Submodule.span ℝ { f : ESpace (OmegaK l k) |
    ∃ j : Fin k, ∀ y₁ y₂ : OmegaK l k, (∀ i : Fin k, i ≠ j → y₁.1 i = y₂.1 i) →
      f.ofLp y₁ = f.ofLp y₂ }

noncomputable def BkSpace (l k : ℕ) : Submodule ℝ (ESpace (OmegaK l k)) :=
  (MissingCoord l k)ᗮ

lemma MissingCoord_torusGen_inv (l k : ℕ) :
    ∀ f ∈ MissingCoord l k, torusGen l (omegaAct l k) f ∈ MissingCoord l k := by
  intro f hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro g ⟨j, hg⟩
    apply Submodule.subset_span
    refine ⟨j, fun y₁ y₂ hagree => ?_⟩
    rw [torusGen_apply, torusGen_apply]
    congr 1; apply Finset.sum_congr rfl; intro e _
    have h1 := hg y₁ y₂ hagree
    have h2 : g.ofLp ((omegaAct l k).act (Equiv.swap e.1 (edgeTip e.1 e.2)) y₁) =
        g.ofLp ((omegaAct l k).act (Equiv.swap e.1 (edgeTip e.1 e.2)) y₂) := by
      apply hg; intro i hi
      simp only [omegaAct, Function.comp_apply, hagree i hi]
    rw [h1, h2]
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

lemma BkSpace_torusGen_inv (l k : ℕ) :
    ∀ f ∈ BkSpace l k, torusGen l (omegaAct l k) f ∈ BkSpace l k :=
  torusGen_preserves_orth l (omegaAct l k) (MissingCoord_torusGen_inv l k)

noncomputable def pullX (l k : ℕ) (x : OmegaK l k) :
    ESpace (OmegaK l k) →ₗ[ℝ] ESpace (Equiv.Perm (Torus l)) where
  toFun f := toE fun σ => f.ofLp ⟨fun i => σ (x.1 i), σ.injective.comp x.2⟩
  map_add' f g := by ext σ; rfl
  map_smul' c f := by ext σ; rfl

lemma pullX_apply (l k : ℕ) (x : OmegaK l k) (f : ESpace (OmegaK l k))
    (σ : Equiv.Perm (Torus l)) :
    (pullX l k x f).ofLp σ = f.ofLp ⟨fun i => σ (x.1 i), σ.injective.comp x.2⟩ := rfl

lemma pullX_intertwines (l k : ℕ) (x : OmegaK l k) (f : ESpace (OmegaK l k)) :
    torusGen l (permAct l) (pullX l k x f) =
      pullX l k x (torusGen l (omegaAct l k) f) := by
  ext σ; rfl

lemma pullX_MissingCoord_mem (l k : ℕ) (x : OmegaK l k) {f : ESpace (OmegaK l k)}
    (hf : f ∈ MissingCoord l k) :
    pullX l k x f ∈ VPermTorus l (k - 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro g ⟨j, hg⟩
    apply Submodule.subset_span
    let S : Finset (Torus l) := (Finset.univ.erase j).image x.1
    refine ⟨S, ?_, fun σ₁ σ₂ hagree => ?_⟩
    · calc S.card ≤ (Finset.univ.erase j).card := Finset.card_image_le
        _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    · simp only [pullX_apply]
      apply hg; intro i hi
      exact hagree (x.1 i) (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu

noncomputable def OmegaEigenspace (l k : ℕ) (lam : ℝ) : Submodule ℝ (ESpace (OmegaK l k)) :=
  LinearMap.ker (torusGen l (omegaAct l k) - lam • LinearMap.id)

lemma subTrace_WPermTorus_le_BkSpace (l k : ℕ) (t : ℝ) :
    subTrace l (permAct l) t (WPermTorus l k) ≤
      ((((l + 3) ^ 3).choose k : ℕ) : ℝ) * subTrace l (omegaAct l k) t (BkSpace l k) := by
  let N : ℕ := (l + 3) ^ 3
  have hW_inv := WPermTorus_torusGen_inv l k
  have hB_inv := BkSpace_torusGen_inv l k
  let TW : WPermTorus l k →ₗ[ℝ] WPermTorus l k :=
    (torusGen l (permAct l)).restrict fun x hx => hW_inv x hx
  have hTW : TW.IsSymmetric := fun x y => torusGen_isSymmetric l (permAct l) x.1 y.1
  let μW := hTW.eigenvalues rfl
  let TB : BkSpace l k →ₗ[ℝ] BkSpace l k :=
    (torusGen l (omegaAct l k)).restrict fun x hx => hB_inv x hx
  have hTB : TB.IsSymmetric := fun x y => torusGen_isSymmetric l (omegaAct l k) x.1 y.1
  let μB := hTB.eigenvalues rfl
  let bB := hTB.eigenvectorBasis rfl
  let L : Finset ℝ := Finset.univ.image μW
  rw [subTrace_eq_sum_eig l (permAct l) t hW_inv, subTrace_eq_sum_eig l (omegaAct l k) t hB_inv]
  have hW_sum : ∑ i, Real.exp (-t * μW i) =
      ∑ lam ∈ L, Real.exp (-t * lam) *
        ((Finset.univ.filter fun i => μW i = lam).card : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := μW) (t := L) (fun i _ => Finset.mem_image_of_mem μW (Finset.mem_univ i))]
    apply Finset.sum_congr rfl; intro lam _
    have hconst : ∀ i ∈ Finset.univ.filter (fun i => μW i = lam),
        Real.exp (-t * μW i) = Real.exp (-t * lam) := fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcardW : ∀ lam ∈ L,
      (Finset.univ.filter fun i => μW i = lam).card ≤
        Module.finrank ℝ ↥(WPermTorus l k ⊓ PermEigenspace l lam) := by
    intro lam _
    let bW := hTW.eigenvectorBasis rfl
    let S_lam := Finset.univ.filter fun i => μW i = lam
    let f : S_lam → ↥(WPermTorus l k ⊓ PermEigenspace l lam) := fun i =>
      ⟨(bW i.1 : WPermTorus l k).1, (bW i.1).2, by
        show ((torusGen l (permAct l) - lam • LinearMap.id) : ESpace (Equiv.Perm (Torus l)) →ₗ[ℝ] _)
          (bW i.1 : WPermTorus l k).1 = 0
        have heig : torusGen l (permAct l) (bW i.1 : WPermTorus l k).1 =
            μW i.1 • (bW i.1 : WPermTorus l k).1 :=
          congr_arg Subtype.val (hTW.apply_eigenvectorBasis rfl i.1)
        have hlam : μW i.1 = lam := (Finset.mem_filter.mp i.2).2
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, heig, hlam,
          sub_self]⟩
    have horth : Orthonormal ℝ f := by
      constructor
      · intro i; change ‖(bW i.1 : WPermTorus l k)‖ = 1; exact bW.orthonormal.1 i.1
      · intro i j hne; change inner ℝ (bW i.1) (bW j.1) = 0
        exact bW.orthonormal.2 fun h => hne (Subtype.ext h)
    have h1 := horth.linearIndependent.fintype_card_le_finrank
    rwa [Fintype.card_coe] at h1
  have hdim_le : ∀ lam : ℝ,
      Module.finrank ℝ ↥(WPermTorus l k ⊓ PermEigenspace l lam) ≤
        N.choose k * Module.finrank ℝ ↥(BkSpace l k ⊓ OmegaEigenspace l k lam) := by
    intro lam
    let bW0 := stdOrthonormalBasis ℝ (WPermTorus l k)
    let Q : ESpace (Equiv.Perm (Torus l)) →ₗ[ℝ] WPermTorus l k :=
      { toFun := fun v => ∑ i, inner ℝ ((bW0 i : WPermTorus l k) : ESpace (Equiv.Perm (Torus l))) v • bW0 i
        map_add' := fun u v => by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          simp only [inner_smul_right, RingHom.id_apply, smul_smul, Finset.smul_sum] }
    have hQ_self : ∀ x : WPermTorus l k, Q x.1 = x := fun x => by
      have h1 : ∀ i, inner ℝ ((bW0 i : WPermTorus l k) : ESpace (Equiv.Perm (Torus l))) x.1 =
          inner ℝ (bW0 i) x := fun _ => rfl
      dsimp only [Q, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [h1]
      exact bW0.sum_repr' x
    have hQ_orth : ∀ v ∈ (WPermTorus l k)ᗮ, Q v = 0 := fun v hv => by
      dsimp only [Q, LinearMap.coe_mk, AddHom.coe_mk]
      apply Finset.sum_eq_zero; intro i _
      rw [Submodule.inner_right_of_mem_orthogonal (bW0 i).2 hv, zero_smul]
    have hQ_comm : ∀ v, (Q (torusGen l (permAct l) v)).1 = torusGen l (permAct l) (Q v).1 := by
      intro v
      have hdiff : v - (Q v).1 ∈ (WPermTorus l k)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        have hw_eq : w = ∑ i, inner ℝ (bW0 i) ⟨w, hw⟩ • (bW0 i : WPermTorus l k).1 := by
          have := congr_arg Subtype.val (bW0.sum_repr' ⟨w, hw⟩)
          simpa using this.symm
        rw [hw_eq, sum_inner]
        apply Finset.sum_eq_zero; intro i _
        rw [inner_smul_left, conj_trivial, inner_sub_right]
        have hQi : inner ℝ ((bW0 i : WPermTorus l k) : ESpace (Equiv.Perm (Torus l))) (Q v).1 =
            inner ℝ ((bW0 i : WPermTorus l k) : ESpace (Equiv.Perm (Torus l))) v := by
          dsimp only [Q, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Submodule.coe_sum, inner_sum, Finset.sum_eq_single i]
          · rw [SetLike.val_smul, inner_smul_right]
            have h1 : inner ℝ ((bW0 i : WPermTorus l k) : ESpace (Equiv.Perm (Torus l))) (bW0 i : WPermTorus l k).1 = 1 := by
              change inner ℝ (bW0 i) (bW0 i) = 1
              rw [real_inner_self_eq_norm_sq, bW0.orthonormal.1 i, one_pow]
            rw [h1, mul_one]
          · intro j _ hne
            rw [SetLike.val_smul, inner_smul_right]
            have h0 : inner ℝ ((bW0 i : WPermTorus l k) : ESpace (Equiv.Perm (Torus l))) (bW0 j : WPermTorus l k).1 = 0 := by
              change inner ℝ (bW0 i) (bW0 j) = 0
              exact bW0.orthonormal.2 hne.symm
            rw [h0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hQi, sub_self, mul_zero]
      have hdiff_H : torusGen l (permAct l) (v - (Q v).1) ∈ (WPermTorus l k)ᗮ :=
        torusGen_preserves_orth l (permAct l) hW_inv _ hdiff
      have hQ0 : Q (torusGen l (permAct l) (v - (Q v).1)) = 0 := hQ_orth _ hdiff_H
      rw [map_sub, map_sub, sub_eq_zero] at hQ0
      have hQ_self2 : Q (torusGen l (permAct l) (Q v).1) = ⟨torusGen l (permAct l) (Q v).1, hW_inv _ (Q v).2⟩ :=
        hQ_self ⟨torusGen l (permAct l) (Q v).1, hW_inv _ (Q v).2⟩
      exact congr_arg Subtype.val (hQ0.trans hQ_self2)
    let Psets := Finset.powersetCard k (Finset.univ : Finset (Torus l))
    have hx_ex : ∀ S : { A : Finset (Torus l) // A ∈ Psets },
        ∃ x : OmegaK l k, Finset.univ.image x.1 = S.1 := by
      intro S
      have hSc : S.1.card = k := (Finset.mem_powersetCard.mp S.2).2
      let eS : Fin k ≃ { u : Torus l // u ∈ S.1 } :=
        (Fintype.equivFinOfCardEq (by simp [hSc])).symm
      refine ⟨⟨fun i => (eS i).1, fun i j hij => eS.injective (Subtype.ext hij)⟩, ?_⟩
      ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (eS i).2
      · intro hu; exact ⟨eS.symm ⟨u, hu⟩, by simp⟩
    let xOf : { A : Finset (Torus l) // A ∈ Psets } → OmegaK l k := fun S =>
      Classical.choose (hx_ex S)
    have hxOf_img : ∀ S, Finset.univ.image (xOf S).1 = S.1 := fun S =>
      Classical.choose_spec (hx_ex S)
    have hV_le : VPermTorus l k ≤
        VPermTorus l (k - 1) ⊔ ⨆ S : { A : Finset (Torus l) // A ∈ Psets },
          LinearMap.range (pullX l k (xOf S)) := by
      rw [VPermTorus, Submodule.span_le]
      rintro v ⟨A, hAc, hv⟩
      by_cases hlt : A.card ≤ k - 1
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨A, hlt, hv⟩)
      · have hAk : A.card = k := by omega
        let S : { A : Finset (Torus l) // A ∈ Psets } :=
          ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAk⟩⟩
        apply Submodule.mem_sup_right
        apply Submodule.mem_iSup_of_mem S
        have hsurj : ∀ y : OmegaK l k, ∃ σ : Equiv.Perm (Torus l), ∀ i : Fin k, σ ((xOf S).1 i) = y.1 i := by
          intro y
          let A1 : Finset (Torus l) := Finset.univ.image (xOf S).1
          let A2 : Finset (Torus l) := Finset.univ.image y.1
          have hcard_eq : A1.card = A2.card := by
            rw [Finset.card_image_of_injective _ (xOf S).2, Finset.card_image_of_injective _ y.2]
          let e12 : { u // u ∈ A1 } ≃ { u // u ∈ A2 } :=
            { toFun := fun ⟨u, hu⟩ =>
                let i := Classical.choose (Finset.mem_image.mp hu)
                ⟨y.1 i, Finset.mem_image_of_mem y.1 (Finset.mem_univ i)⟩
              invFun := fun ⟨u, hu⟩ =>
                let i := Classical.choose (Finset.mem_image.mp hu)
                ⟨(xOf S).1 i, Finset.mem_image_of_mem (xOf S).1 (Finset.mem_univ i)⟩
              left_inv := fun ⟨u, hu⟩ => by
                apply Subtype.ext
                let i := Classical.choose (Finset.mem_image.mp hu)
                have hi : (xOf S).1 i = u := (Classical.choose_spec (Finset.mem_image.mp hu)).2
                have h2 := (Classical.choose_spec (Finset.mem_image.mp
                  (Finset.mem_image_of_mem y.1 (Finset.mem_univ i)))).2
                have heq : Classical.choose (Finset.mem_image.mp
                    (Finset.mem_image_of_mem y.1 (Finset.mem_univ i))) = i := y.2 h2
                dsimp only
                rw [heq, hi]
              right_inv := fun ⟨u, hu⟩ => by
                apply Subtype.ext
                let i := Classical.choose (Finset.mem_image.mp hu)
                have hi : y.1 i = u := (Classical.choose_spec (Finset.mem_image.mp hu)).2
                have h2 := (Classical.choose_spec (Finset.mem_image.mp
                  (Finset.mem_image_of_mem (xOf S).1 (Finset.mem_univ i)))).2
                have heq : Classical.choose (Finset.mem_image.mp
                    (Finset.mem_image_of_mem (xOf S).1 (Finset.mem_univ i))) = i := (xOf S).2 h2
                dsimp only
                rw [heq, hi] }
          have hcompl_card : (Finset.univ \ A1).card = (Finset.univ \ A2).card := by
            rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.inter_univ, hcard_eq]
          let ec : { u // u ∈ Finset.univ \ A1 } ≃ { u // u ∈ Finset.univ \ A2 } :=
            Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcompl_card])
          let σ : Equiv.Perm (Torus l) :=
            { toFun := fun u =>
                if h : u ∈ A1 then (e12 ⟨u, h⟩).1
                else (ec ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1
              invFun := fun u =>
                if h : u ∈ A2 then (e12.symm ⟨u, h⟩).1
                else (ec.symm ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1
              left_inv := fun u => by
                by_cases h : u ∈ A1
                · simp only [h, ↓reduceDIte, (e12 ⟨u, h⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
                · have hnot : (ec ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1 ∉ A2 :=
                    (Finset.mem_sdiff.mp (ec ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).2).2
                  simp only [h, ↓reduceDIte, hnot, Subtype.coe_eta, Equiv.symm_apply_apply]
              right_inv := fun u => by
                by_cases h : u ∈ A2
                · simp only [h, ↓reduceDIte, (e12.symm ⟨u, h⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
                · have hnot : (ec.symm ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1 ∉ A1 :=
                    (Finset.mem_sdiff.mp (ec.symm ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).2).2
                  simp only [h, ↓reduceDIte, hnot, Subtype.coe_eta, Equiv.apply_symm_apply] }
          refine ⟨σ, fun i => ?_⟩
          have hm : (xOf S).1 i ∈ A1 := Finset.mem_image_of_mem (xOf S).1 (Finset.mem_univ i)
          change (if h : (xOf S).1 i ∈ A1 then (e12 ⟨(xOf S).1 i, h⟩).1 else _) = y.1 i
          simp only [hm, ↓reduceDIte]
          dsimp only [e12, Equiv.coe_fn_mk]
          have h2 := (Classical.choose_spec (Finset.mem_image.mp hm)).2
          rw [(xOf S).2 h2]
        let f : ESpace (OmegaK l k) := toE fun y => v.ofLp (Classical.choose (hsurj y))
        refine ⟨f, ?_⟩
        ext σ
        rw [pullX_apply]
        dsimp only [f, toE, WithLp.ofLp_toLp]
        apply hv
        intro u hu
        have hu' : u ∈ Finset.univ.image (xOf S).1 := by rw [hxOf_img S]; exact hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu'
        exact Classical.choose_spec (hsurj ⟨fun j => σ ((xOf S).1 j), σ.injective.comp (xOf S).2⟩) i
    let incl : ↥(WPermTorus l k ⊓ PermEigenspace l lam) →ₗ[ℝ]
        ↥(⨆ S : { A : Finset (Torus l) // A ∈ Psets },
          Submodule.map (Q.comp (pullX l k (xOf S))) (BkSpace l k ⊓ OmegaEigenspace l k lam)) :=
      { toFun := fun v => ⟨Q v.1, by
          have hvW : v.1 ∈ WPermTorus l k := v.2.1
          have hv_eig : torusGen l (permAct l) v.1 = lam • v.1 := sub_eq_zero.mp v.2.2
          have hv_in : v.1 ∈ VPermTorus l (k - 1) ⊔ ⨆ S : { A : Finset (Torus l) // A ∈ Psets },
              LinearMap.range (pullX l k (xOf S)) := hV_le hvW.1
          rw [Submodule.mem_sup] at hv_in
          obtain ⟨u, hu, w, hw, huvw⟩ := hv_in
          have hQu : Q u = 0 := hQ_orth u ((Submodule.mem_orthogonal _ _).mpr fun z hz =>
            Submodule.inner_left_of_mem_orthogonal hu hz.2)
          have hQv : Q v.1 = Q w := by rw [← huvw, map_add, hQu, zero_add]
          have hQ_eig : ∀ x : ESpace (Equiv.Perm (Torus l)),
              (Q x).1 ∈ PermEigenspace l lam →
              x ∈ ⨆ S : { A : Finset (Torus l) // A ∈ Psets }, LinearMap.range (pullX l k (xOf S)) →
              Q x ∈ ⨆ S : { A : Finset (Torus l) // A ∈ Psets },
                Submodule.map (Q.comp (pullX l k (xOf S))) (BkSpace l k ⊓ OmegaEigenspace l k lam) := by
            intro x hx_eig hx_mem
            have hx_sum : ∃ g : { A : Finset (Torus l) // A ∈ Psets } → ESpace (OmegaK l k),
                x = ∑ S, pullX l k (xOf S) (g S) := by
              refine Submodule.iSup_induction
                (p := fun S : { A : Finset (Torus l) // A ∈ Psets } => LinearMap.range (pullX l k (xOf S)))
                (motive := fun z =>
                  ∃ g : { A : Finset (Torus l) // A ∈ Psets } → ESpace (OmegaK l k),
                    z = ∑ S, pullX l k (xOf S) (g S)) hx_mem ?_ ?_ ?_
              · rintro S _ ⟨f, rfl⟩
                refine ⟨fun S' => if S' = S then f else 0, ?_⟩
                rw [Finset.sum_eq_single S]
                · simp
                · intro S' _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ S) h
              · exact ⟨fun _ => 0, by simp⟩
              · rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
                exact ⟨fun S => g₁ S + g₂ S, by simp [map_add, Finset.sum_add_distrib]⟩
            obtain ⟨g, hg⟩ := hx_sum
            let bM := stdOrthonormalBasis ℝ (MissingCoord l k)
            let projB : ESpace (OmegaK l k) → ESpace (OmegaK l k) := fun f =>
              f - ∑ i, inner ℝ ((bM i : MissingCoord l k) : ESpace (OmegaK l k)) f • (bM i : MissingCoord l k).1
            have hprojB_mem : ∀ f, projB f ∈ BkSpace l k := fun f => by
              rw [BkSpace, Submodule.mem_orthogonal]
              intro m hm
              have hm_eq : m = ∑ i, inner ℝ (bM i) ⟨m, hm⟩ • (bM i : MissingCoord l k).1 := by
                have := congr_arg Subtype.val (bM.sum_repr' ⟨m, hm⟩)
                simpa using this.symm
              rw [hm_eq, sum_inner]
              apply Finset.sum_eq_zero; intro i _
              dsimp only [projB]
              rw [inner_smul_left, conj_trivial, inner_sub_right]
              rw [inner_sum, Finset.sum_eq_single i]
              · rw [inner_smul_right]
                have h1 : inner ℝ ((bM i : MissingCoord l k) : ESpace (OmegaK l k)) (bM i : MissingCoord l k).1 = 1 := by
                  change inner ℝ (bM i) (bM i) = 1
                  rw [real_inner_self_eq_norm_sq, bM.orthonormal.1 i, one_pow]
                rw [h1, mul_one, sub_self, mul_zero]
              · intro j _ hne
                rw [inner_smul_right]
                have h0 : inner ℝ ((bM i : MissingCoord l k) : ESpace (OmegaK l k)) (bM j : MissingCoord l k).1 = 0 := by
                  change inner ℝ (bM i) (bM j) = 0
                  exact bM.orthonormal.2 hne.symm
                rw [h0, mul_zero]
              · intro h; exact absurd (Finset.mem_univ i) h
            have hQ_projB : ∀ S f, Q (pullX l k (xOf S) f) = Q (pullX l k (xOf S) (projB f)) := by
              intro S f
              have hdiff : f - projB f ∈ MissingCoord l k := by
                dsimp only [projB]; rw [sub_sub_cancel]
                exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bM i).2
              have hV : pullX l k (xOf S) (f - projB f) ∈ VPermTorus l (k - 1) :=
                pullX_MissingCoord_mem l k (xOf S) hdiff
              have hQ0 : Q (pullX l k (xOf S) (f - projB f)) = 0 :=
                hQ_orth _ ((Submodule.mem_orthogonal _ _).mpr fun z hz =>
                  Submodule.inner_left_of_mem_orthogonal hV hz.2)
              rw [map_sub, map_sub, sub_eq_zero] at hQ0
              exact hQ0
            let projLam : ESpace (OmegaK l k) → ESpace (OmegaK l k) := fun f =>
              ∑ i, if μB i = lam then inner ℝ ((bB i : BkSpace l k) : ESpace (OmegaK l k)) f • (bB i : BkSpace l k).1 else 0
            have hprojLam_mem : ∀ f, projLam f ∈ BkSpace l k ⊓ OmegaEigenspace l k lam := fun f => by
              refine ⟨Submodule.sum_mem _ fun i _ => ?_, ?_⟩
              · split_ifs; exact Submodule.smul_mem _ _ (bB i).2; exact Submodule.zero_mem _
              · show ((torusGen l (omegaAct l k) - lam • LinearMap.id) : ESpace (OmegaK l k) →ₗ[ℝ] _) (projLam f) = 0
                dsimp only [projLam]; rw [map_sum]
                apply Finset.sum_eq_zero; intro i _
                split_ifs with hμ
                · rw [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
                  have heig : torusGen l (omegaAct l k) (bB i : BkSpace l k).1 =
                      μB i • (bB i : BkSpace l k).1 :=
                    congr_arg Subtype.val (hTB.apply_eigenvectorBasis rfl i)
                  rw [heig, hμ, sub_self, smul_zero]
                · rw [map_zero]
            have hQx_eq : Q x = ∑ S, Q (pullX l k (xOf S) (projLam (projB (g S)))) := by
              let T_ev := (torusGen l (permAct l)).restrict fun z hz => hW_inv z hz
              have hT_ev_sym : T_ev.IsSymmetric := hTW
              let bEv := hT_ev_sym.eigenvectorBasis rfl
              let μEv := hT_ev_sym.eigenvalues rfl
              have h1 : Q x = ∑ S, Q (pullX l k (xOf S) (projB (g S))) := by
                rw [hg, map_sum]; apply Finset.sum_congr rfl; intro S _; exact hQ_projB S (g S)
              have hQx_eigW : T_ev (Q x) = lam • Q x := by
                apply Subtype.ext; exact sub_eq_zero.mp hx_eig
              have hinner_eq : ∀ j, inner ℝ (bEv j) (Q x) =
                  inner ℝ (bEv j) (∑ S, Q (pullX l k (xOf S) (projLam (projB (g S))))) := by
                intro j
                have hEv_eig : T_ev (bEv j) = μEv j • bEv j := by
                  simpa only [RCLike.ofReal_real_eq_id, id_eq] using hT_ev_sym.apply_eigenvectorBasis rfl j
                by_cases hj : μEv j = lam
                · rw [h1, inner_sum, inner_sum]
                  apply Finset.sum_congr rfl; intro S _
                  let bf : BkSpace l k := ⟨projB (g S), hprojB_mem (g S)⟩
                  have hbf_eq : projB (g S) = ∑ i, inner ℝ (bB i) bf • (bB i : BkSpace l k).1 := by
                    have := congr_arg Subtype.val (bB.sum_repr' bf); simpa using this.symm
                  have hpl_eq : projLam (projB (g S)) =
                      ∑ i, if μB i = lam then inner ℝ (bB i) bf • (bB i : BkSpace l k).1 else 0 := rfl
                  conv_lhs => rw [hbf_eq, map_sum, map_sum, inner_sum]
                  conv_rhs => rw [hpl_eq, map_sum, map_sum, inner_sum]
                  apply Finset.sum_congr rfl; intro i _
                  split_ifs with hμ
                  · rfl
                  · rw [map_zero, map_zero, inner_zero_right]
                    rw [map_smul, map_smul]
                    have hsm := real_inner_smul_right (bEv j) (Q (pullX l k (xOf S) (bB i : BkSpace l k).1)) (inner ℝ (bB i) bf)
                    rw [hsm]
                    have hzero : inner ℝ (bEv j) (Q (pullX l k (xOf S) (bB i : BkSpace l k).1)) = 0 := by
                      have hT_q : T_ev (Q (pullX l k (xOf S) (bB i : BkSpace l k).1)) =
                          μB i • Q (pullX l k (xOf S) (bB i : BkSpace l k).1) := by
                        apply Subtype.ext
                        show torusGen l (permAct l) (Q (pullX l k (xOf S) (bB i : BkSpace l k).1)).1 =
                          μB i • (Q (pullX l k (xOf S) (bB i : BkSpace l k).1)).1
                        rw [← hQ_comm, pullX_intertwines]
                        have heig : torusGen l (omegaAct l k) (bB i : BkSpace l k).1 =
                            μB i • (bB i : BkSpace l k).1 :=
                          congr_arg Subtype.val (hTB.apply_eigenvectorBasis rfl i)
                        rw [heig, map_smul, map_smul]; rfl
                      have hs := hT_ev_sym (bEv j) (Q (pullX l k (xOf S) (bB i : BkSpace l k).1))
                      rw [hEv_eig, hT_q] at hs
                      have hL := real_inner_smul_left (bEv j) (Q (pullX l k (xOf S) (bB i : BkSpace l k).1)) (μEv j)
                      have hR := real_inner_smul_right (bEv j) (Q (pullX l k (xOf S) (bB i : BkSpace l k).1)) (μB i)
                      have hne : μEv j - μB i ≠ 0 := sub_ne_zero.mpr (by rw [hj]; exact Ne.symm hμ)
                      exact (mul_eq_zero.mp (by linarith)).resolve_left hne
                    rw [hzero, mul_zero]
                · have hL0 : inner ℝ (bEv j) (Q x) = 0 := by
                    have hs := hT_ev_sym (bEv j) (Q x)
                    rw [hEv_eig, hQx_eigW] at hs
                    have hL := real_inner_smul_left (bEv j) (Q x) (μEv j)
                    have hR := real_inner_smul_right (bEv j) (Q x) lam
                    exact (mul_eq_zero.mp (by linarith)).resolve_left (sub_ne_zero.mpr hj)
                  have hR0 : inner ℝ (bEv j) (∑ S, Q (pullX l k (xOf S) (projLam (projB (g S))))) = 0 := by
                    rw [inner_sum]
                    apply Finset.sum_eq_zero; intro S _
                    have hT_q : T_ev (Q (pullX l k (xOf S) (projLam (projB (g S))))) =
                        lam • Q (pullX l k (xOf S) (projLam (projB (g S)))) := by
                      apply Subtype.ext
                      show torusGen l (permAct l) (Q (pullX l k (xOf S) (projLam (projB (g S))))).1 =
                        lam • (Q (pullX l k (xOf S) (projLam (projB (g S))))).1
                      rw [← hQ_comm, pullX_intertwines]
                      have heig : torusGen l (omegaAct l k) (projLam (projB (g S))) =
                          lam • projLam (projB (g S)) :=
                        sub_eq_zero.mp (hprojLam_mem (projB (g S))).2
                      rw [heig, map_smul, map_smul]; rfl
                    have hs := hT_ev_sym (bEv j) (Q (pullX l k (xOf S) (projLam (projB (g S)))))
                    rw [hEv_eig, hT_q] at hs
                    have hL := real_inner_smul_left (bEv j) (Q (pullX l k (xOf S) (projLam (projB (g S))))) (μEv j)
                    have hR := real_inner_smul_right (bEv j) (Q (pullX l k (xOf S) (projLam (projB (g S))))) lam
                    exact (mul_eq_zero.mp (by linarith)).resolve_left (sub_ne_zero.mpr hj)
                  rw [hL0, hR0]
              rw [← bEv.sum_repr' (Q x), ← bEv.sum_repr' (∑ S, Q (pullX l k (xOf S) (projLam (projB (g S)))))]
              apply Finset.sum_congr rfl; intro j _; rw [hinner_eq j]
            rw [hQx_eq]
            exact Submodule.sum_mem _ fun S _ =>
              Submodule.mem_iSup_of_mem S ⟨projLam (projB (g S)), hprojLam_mem (projB (g S)), rfl⟩
          rw [hQv]
          apply hQ_eig w _ hw
          have h1 : (Q w).1 = v.1 := by
            rw [← hQv]; exact congr_arg Subtype.val (hQ_self ⟨v.1, hvW⟩)
          rw [h1]; exact v.2.2⟩
        map_add' := fun _ _ => by apply Subtype.ext; simp
        map_smul' := fun _ _ => by apply Subtype.ext; simp }
    have hinj : Function.Injective incl := by
      intro x y h
      apply Subtype.ext
      have hQ : Q x.1 = Q y.1 := congr_arg Subtype.val h
      have hx := hQ_self ⟨x.1, x.2.1⟩
      have hy := hQ_self ⟨y.1, y.2.1⟩
      exact congr_arg (Subtype.val : WPermTorus l k → _) (hx.symm.trans (hQ.trans hy))
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    let M : { A : Finset (Torus l) // A ∈ Psets } → Submodule ℝ (WPermTorus l k) := fun S =>
      Submodule.map (Q.comp (pullX l k (xOf S))) (BkSpace l k ⊓ OmegaEigenspace l k lam)
    let sumMap : ((S : { A : Finset (Torus l) // A ∈ Psets }) → ↥(M S)) →ₗ[ℝ] WPermTorus l k :=
      { toFun := fun g => ∑ S, (g S).1
        map_add' := fun g₁ g₂ => by simp [Finset.sum_add_distrib]
        map_smul' := fun c g => by simp [Finset.smul_sum] }
    have hsup_le : (⨆ S : { A : Finset (Torus l) // A ∈ Psets }, M S) ≤ LinearMap.range sumMap := by
      rw [iSup_le_iff]
      intro S x hx
      refine ⟨fun S' => if h : S' = S then ⟨x, h ▸ hx⟩ else 0, ?_⟩
      change ∑ S', (if h : S' = S then (⟨x, h ▸ hx⟩ : ↥(M S')) else 0).1 = x
      rw [Finset.sum_eq_single S]
      · simp
      · intro S' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ S) h
    have h2 : Module.finrank ℝ ↥(⨆ S : { A : Finset (Torus l) // A ∈ Psets }, M S) ≤
        ∑ S : { A : Finset (Torus l) // A ∈ Psets }, Module.finrank ℝ ↥(M S) := by
      calc Module.finrank ℝ ↥(⨆ S : { A : Finset (Torus l) // A ∈ Psets }, M S)
          ≤ Module.finrank ℝ ↥(LinearMap.range sumMap) := Submodule.finrank_mono hsup_le
        _ ≤ Module.finrank ℝ ((S : { A : Finset (Torus l) // A ∈ Psets }) → ↥(M S)) :=
            LinearMap.finrank_range_le sumMap
        _ = ∑ S : { A : Finset (Torus l) // A ∈ Psets }, Module.finrank ℝ ↥(M S) :=
            Module.finrank_pi_fintype ℝ
    have h3 : ∑ S : { A : Finset (Torus l) // A ∈ Psets }, Module.finrank ℝ ↥(M S) ≤
        ∑ _S : { A : Finset (Torus l) // A ∈ Psets },
          Module.finrank ℝ ↥(BkSpace l k ⊓ OmegaEigenspace l k lam) :=
      Finset.sum_le_sum fun S _ => Submodule.finrank_map_le _ _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at h3
    have hPcard : Psets.card = N.choose k := by
      dsimp only [Psets]
      rw [Finset.card_powersetCard, Finset.card_univ]
      have : Fintype.card (Torus l) = N := by simp [Torus, N]
      rw [this]
    rw [hPcard] at h3
    exact h1.trans (h2.trans h3)
  have hcardB : ∀ lam : ℝ,
      Module.finrank ℝ ↥(BkSpace l k ⊓ OmegaEigenspace l k lam) ≤
        (Finset.univ.filter fun i => μB i = lam).card := by
    intro lam
    let S_lam := Finset.univ.filter fun i => μB i = lam
    let Lmap : (S_lam → ℝ) →ₗ[ℝ] BkSpace l k :=
      { toFun := fun c => ∑ i : S_lam, c i • bB i.1
        map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul, Finset.smul_sum] }
    let incl : ↥(BkSpace l k ⊓ OmegaEigenspace l k lam) →ₗ[ℝ] ↥(LinearMap.range Lmap) :=
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, by
          let xB : BkSpace l k := ⟨x.1, x.2.1⟩
          have hx_eig : TB xB = lam • xB := Subtype.ext (sub_eq_zero.mp x.2.2)
          refine ⟨fun i => inner ℝ (bB i.1) xB, ?_⟩
          change Lmap (fun i => inner ℝ (bB i.1) xB) = xB
          dsimp only [Lmap, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_coe_sort S_lam (fun i => inner ℝ (bB i) xB • bB i)]
          conv_rhs => rw [← bB.sum_repr' xB]
          symm
          refine (Finset.sum_subset (Finset.subset_univ S_lam) fun i _ hi => ?_).symm
          have hne : μB i ≠ lam := by simpa [S_lam] using hi
          have h0 : inner ℝ (bB i) xB = 0 := by
            have hs := hTB (bB i) xB
            have hbi : TB (bB i) = μB i • bB i := by
              simpa only [RCLike.ofReal_real_eq_id, id_eq] using hTB.apply_eigenvectorBasis rfl i
            rw [hbi, hx_eig] at hs
            have hL := real_inner_smul_left (bB i) xB (μB i)
            have hR := real_inner_smul_right (bB i) xB lam
            exact (mul_eq_zero.mp (by linarith)).resolve_left (sub_ne_zero.mpr hne)
          rw [h0, zero_smul]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := fun x y h => by
      have h1 : (incl x).1 = (incl y).1 := congr_arg Subtype.val h
      have h2 : (incl x).1.1 = (incl y).1.1 := congr_arg Subtype.val h1
      exact Subtype.ext h2
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    have h2 := LinearMap.finrank_range_le Lmap
    have h3 : Module.finrank ℝ (S_lam → ℝ) = S_lam.card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    exact h1.trans (h2.trans h3.le)
  rw [hW_sum]
  have hB_ge : ∑ lam ∈ L, Real.exp (-t * lam) *
      ((Finset.univ.filter fun i => μB i = lam).card : ℝ) ≤
      ∑ i, Real.exp (-t * μB i) := by
    have hsub : ∑ lam ∈ L, ∑ i ∈ Finset.univ.filter (fun i => μB i = lam), Real.exp (-t * μB i) ≤
        ∑ i, Real.exp (-t * μB i) := by
      rw [← Finset.sum_biUnion]
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le
      · intro a _ b _ hab
        exact Finset.disjoint_filter.mpr fun i _ ha hb => hab (ha.symm.trans hb)
    refine le_trans ?_ hsub
    apply le_of_eq
    apply Finset.sum_congr rfl; intro lam _
    have hconst : ∀ i ∈ Finset.univ.filter (fun i => μB i = lam),
        Real.exp (-t * μB i) = Real.exp (-t * lam) := fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc ∑ lam ∈ L, Real.exp (-t * lam) * ((Finset.univ.filter fun i => μW i = lam).card : ℝ)
      ≤ ∑ lam ∈ L, Real.exp (-t * lam) *
          ((N.choose k : ℝ) * ((Finset.univ.filter fun i => μB i = lam).card : ℝ)) := by
        apply Finset.sum_le_sum; intro lam hlam
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have hnat : (Finset.univ.filter fun i => μW i = lam).card ≤
            N.choose k * (Finset.univ.filter fun i => μB i = lam).card :=
          (hcardW lam hlam).trans ((hdim_le lam).trans (Nat.mul_le_mul_left _ (hcardB lam)))
        exact_mod_cast hnat
    _ = (N.choose k : ℝ) *
          ∑ lam ∈ L, Real.exp (-t * lam) * ((Finset.univ.filter fun i => μB i = lam).card : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro lam _; ring
    _ ≤ (N.choose k : ℝ) * ∑ i, Real.exp (-t * μB i) :=
        mul_le_mul_of_nonneg_left hB_ge (Nat.cast_nonneg _)

end WPermAndBkSpace

section OmegaKSpectralGaps

lemma torusGen_inner_eq_sum_hForm {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (A : PermAction (Torus l) α) (f : ESpace α) :
    inner ℝ f (torusGen l A f) =
      ∑ e : Torus l × Fin 3, hForm A e.1 (edgeTip e.1 e.2) f.ofLp := by
  rw [inner_eq_sum]
  simp only [torusGen_apply]
  have h1 : ∀ ω : α, f.ofLp ω * ((1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
        (f.ofLp ω - f.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω))) =
      ∑ e : Torus l × Fin 3, (1 / 2 : ℝ) *
        (f.ofLp ω * (f.ofLp ω - f.ofLp (A.act (Equiv.swap e.1 (edgeTip e.1 e.2)) ω))) := by
    intro ω; rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
  simp_rw [h1]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  rw [← Finset.mul_sum, hForm_eq_half_sub]

theorem omegaK_operator_comparison (l k : ℕ) (hk : k < (l + 3) ^ 3)
    (f : ESpace (OmegaK l k)) :
    let N : ℕ := (l + 3) ^ 3
    (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
      ((1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (N : ℝ)) *
      ∑ x : Torus l, ∑ y : Torus l, hForm (omegaAct l k) x y f.ofLp ≤
      inner ℝ f (torusGen l (omegaAct l k) f) := by
  intro N
  let wordOf : OmegaK l k → Word (Torus l) N := fun ω u =>
    if h : ∃ i : Fin k, ω.1 i = u then ⟨(Classical.choose h).1 + 1, by
      have := (Classical.choose h).2; omega⟩
    else ⟨0, by dsimp [N]; positivity⟩
  have hword_inj : Function.Injective wordOf := by
    intro ω₁ ω₂ heq
    apply Subtype.ext; funext i
    have h1 : wordOf ω₁ (ω₁.1 i) = ⟨i.1 + 1, by have := i.2; omega⟩ := by
      dsimp only [wordOf]
      have hex : ∃ j : Fin k, ω₁.1 j = ω₁.1 i := ⟨i, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hj : Classical.choose hex = i := ω₁.2 (Classical.choose_spec hex)
      exact Fin.ext (by simp [hj])
    have h2 : wordOf ω₂ (ω₁.1 i) = ⟨i.1 + 1, by have := i.2; omega⟩ := by rw [← heq, h1]
    dsimp only [wordOf] at h2
    split_ifs at h2 with hex
    · have hj : (Classical.choose hex).1 = i.1 := by
        have := congr_arg Fin.val h2; dsimp only at this; omega
      have hj' : Classical.choose hex = i := Fin.ext hj
      have hspec := Classical.choose_spec hex
      rw [hj'] at hspec; exact hspec.symm
    · have := congr_arg Fin.val h2; dsimp only at this; omega
  have hword_eqv : ∀ σ : Equiv.Perm (Torus l), ∀ ω : OmegaK l k,
      wordOf ((omegaAct l k).act σ ω) = (wordAction (Torus l) N).act σ (wordOf ω) := by
    intro σ ω
    funext u
    dsimp only [wordOf, wordAction, omegaAct, Function.comp_apply]
    have hiff : (∃ i : Fin k, σ (ω.1 i) = u) ↔ (∃ i : Fin k, ω.1 i = σ⁻¹ u) := by
      constructor
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [← hi]; exact (σ.symm_apply_apply (ω.1 i)).symm⟩
      · rintro ⟨i, hi⟩; exact ⟨i, by rw [hi]; exact σ.apply_symm_apply u⟩
    by_cases h1 : ∃ i : Fin k, σ (ω.1 i) = u
    · have h2 : ∃ i : Fin k, ω.1 i = σ⁻¹ u := hiff.mp h1
      simp only [h1, h2, ↓reduceDIte]
      have hch : Classical.choose h1 = Classical.choose h2 := by
        apply ω.2; apply σ.injective
        rw [Classical.choose_spec h1, Classical.choose_spec h2]
        exact (σ.apply_symm_apply u).symm
      exact Fin.ext (by simp [hch])
    · have h2 : ¬ ∃ i : Fin k, ω.1 i = σ⁻¹ u := mt hiff.mpr h1
      simp only [h1, h2, ↓reduceDIte]
  let v : ESpace (Word (Torus l) N) := toE fun w =>
    if h : ∃ ω : OmegaK l k, wordOf ω = w then f.ofLp (Classical.choose h) else 0
  have hv_word : ∀ ω : OmegaK l k, v.ofLp (wordOf ω) = f.ofLp ω := by
    intro ω
    dsimp only [v, toE, WithLp.ofLp_toLp]
    have hex : ∃ ω' : OmegaK l k, wordOf ω' = wordOf ω := ⟨ω, rfl⟩
    simp only [hex, ↓reduceDIte, hword_inj (Classical.choose_spec hex)]
  have hhForm_eq : ∀ x y : Torus l,
      hForm (wordAction (Torus l) N) x y v.ofLp = hForm (omegaAct l k) x y f.ofLp := by
    intro x y
    unfold hForm
    congr 1
    let S : Finset (Word (Torus l) N) := Finset.univ.image wordOf
    have hfilt : ∑ w : Word (Torus l) N, (v.ofLp ((wordAction (Torus l) N).act (Equiv.swap x y) w) - v.ofLp w) ^ 2 =
        ∑ w ∈ S, (v.ofLp ((wordAction (Torus l) N).act (Equiv.swap x y) w) - v.ofLp w) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun w _ hw => ?_
      have hnot1 : ¬ ∃ ω : OmegaK l k, wordOf ω = w := by
        rintro ⟨ω, rfl⟩; exact hw (Finset.mem_image_of_mem wordOf (Finset.mem_univ ω))
      have hnot2 : ¬ ∃ ω : OmegaK l k, wordOf ω = (wordAction (Torus l) N).act (Equiv.swap x y) w := by
        rintro ⟨ω, hω⟩
        apply hnot1
        refine ⟨(omegaAct l k).act (Equiv.swap x y) ω, ?_⟩
        rw [hword_eqv, hω, ← (wordAction (Torus l) N).act_mul, Equiv.swap_mul_self,
          (wordAction (Torus l) N).act_one]
      dsimp only [v, toE, WithLp.ofLp_toLp]
      simp only [hnot2, hnot1, ↓reduceDIte]; ring
    rw [hfilt, Finset.sum_image (fun a _ b _ h => hword_inj h)]
    apply Finset.sum_congr rfl; intro ω _
    rw [← hword_eqv, hv_word, hv_word]
  have hcmp := word_operator_comparison l v
  rw [inner_KFullOp_eq_sum_hForm, inner_HPermOp_eq_torusEnergy] at hcmp
  rw [torusGen_inner_eq_sum_hForm]
  unfold torusEnergy at hcmp
  have hK_eq : ∑ x : Torus l, ∑ y : Torus l, hForm (wordAction (Torus l) ((l + 3) ^ 3)) x y v.ofLp =
      ∑ x : Torus l, ∑ y : Torus l, hForm (omegaAct l k) x y f.ofLp :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hhForm_eq x y
  have hH_eq : ∑ e : Torus l × Fin 3, hForm (wordAction (Torus l) ((l + 3) ^ 3)) e.1 (edgeTip e.1 e.2) v.ofLp =
      ∑ e : Torus l × Fin 3, hForm (omegaAct l k) e.1 (edgeTip e.1 e.2) f.ofLp :=
    Finset.sum_congr rfl fun e _ => hhForm_eq e.1 (edgeTip e.1 e.2)
  rw [hK_eq, hH_eq] at hcmp
  exact hcmp

theorem BkSpace_spectral_gap (l k : ℕ) (hk1 : 1 ≤ k) (hkN : k < (l + 3) ^ 3)
    {f : ESpace (OmegaK l k)} (hf : f ∈ BkSpace l k) :
    let N : ℕ := (l + 3) ^ 3
    (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
      (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) *
      (k : ℝ) * (1 - ((k : ℝ) - 1) / (N : ℝ)) * ‖f‖ ^ 2 ≤
      inner ℝ f (torusGen l (omegaAct l k) f) := by
  intro N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hK_ge : (k : ℝ) * ((N - k + 1 : ℕ) : ℝ) * ‖f‖ ^ 2 ≤
      ∑ x : Torus l, ∑ y : Torus l, hForm (omegaAct l k) x y f.ofLp := by
    have hsum_rew : ∑ x : Torus l, ∑ y : Torus l, hForm (omegaAct l k) x y f.ofLp =
        (1 / 4 : ℝ) * ∑ ω : OmegaK l k, ∑ x : Torus l, ∑ y : Torus l,
          (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 := by
      unfold hForm
      have hpull : ∑ x : Torus l, ∑ y : Torus l, (1 / 4 : ℝ) * ∑ ω : OmegaK l k,
            (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 =
          (1 / 4 : ℝ) * ∑ x : Torus l, ∑ y : Torus l, ∑ ω : OmegaK l k,
            (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum]
      rw [hpull]
      congr 1
      calc ∑ x : Torus l, ∑ y : Torus l, ∑ ω : OmegaK l k,
              (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2
          = ∑ x : Torus l, ∑ ω : OmegaK l k, ∑ y : Torus l,
              (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ ω : OmegaK l k, ∑ x : Torus l, ∑ y : Torus l,
              (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 :=
            Finset.sum_comm
    rw [hsum_rew]
    have hinner_ge : ∀ ω : OmegaK l k,
        2 * ∑ j : Fin k, ∑ y ∈ Finset.univ \ (Finset.univ.image ω.1),
            (f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω) - f.ofLp ω) ^ 2 ≤
          ∑ x : Torus l, ∑ y : Torus l,
            (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 := by
      intro ω
      let R := Finset.univ.image ω.1
      let Rc := Finset.univ \ R
      have hdisj : Disjoint R Rc := Finset.disjoint_sdiff
      have hsub1 : ∑ x ∈ R, ∑ y ∈ Rc,
            (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 +
          ∑ x ∈ Rc, ∑ y ∈ R,
            (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 ≤
          ∑ x : Torus l, ∑ y : Torus l,
            (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 := by
        have hA : ∑ x ∈ R, ∑ y ∈ Rc, (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 ≤
            ∑ x ∈ R, ∑ y : Torus l, (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        have hB : ∑ x ∈ Rc, ∑ y ∈ R, (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 ≤
            ∑ x ∈ Rc, ∑ y : Torus l, (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        have hAB : ∑ x ∈ R, ∑ y : Torus l, (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 +
            ∑ x ∈ Rc, ∑ y : Torus l, (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 =
            ∑ x ∈ R ∪ Rc, ∑ y : Torus l, (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 :=
          (Finset.sum_union hdisj).symm
        have hU : R ∪ Rc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ R)
        rw [hU] at hAB
        linarith
      have hsym : ∑ x ∈ Rc, ∑ y ∈ R,
            (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 =
          ∑ x ∈ R, ∑ y ∈ Rc,
            (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _
        rw [Equiv.swap_comm]
      have hR_img : ∑ x ∈ R, ∑ y ∈ Rc,
            (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 =
          ∑ j : Fin k, ∑ y ∈ Rc,
            (f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω) - f.ofLp ω) ^ 2 :=
        Finset.sum_image fun a _ b _ h => ω.2 h
      linarith
    have hsum1 : (1 / 2 : ℝ) * ∑ j : Fin k, ∑ ω : OmegaK l k,
          ∑ y ∈ Finset.univ \ (Finset.univ.image ω.1),
            (f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω) - f.ofLp ω) ^ 2 ≤
        (1 / 4 : ℝ) * ∑ ω : OmegaK l k, ∑ x : Torus l, ∑ y : Torus l,
          (f.ofLp ((omegaAct l k).act (Equiv.swap x y) ω) - f.ofLp ω) ^ 2 := by
      have h1 := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hinner_ge ω
      rw [← Finset.mul_sum, Finset.sum_comm] at h1
      linarith
    refine le_trans ?_ hsum1
    have hper_j : ∀ j : Fin k,
        ∑ ω : OmegaK l k, ∑ y ∈ Finset.univ \ (Finset.univ.image ω.1),
          (f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω) - f.ofLp ω) ^ 2 =
        2 * ((N - k + 1 : ℕ) : ℝ) * ‖f‖ ^ 2 := by
      intro j
      have hadd0 : ∀ ω : OmegaK l k,
          ∑ y ∈ Finset.univ \ (Finset.univ.image ω.1),
            (f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω) - f.ofLp ω) ^ 2 =
          ∑ y ∈ Finset.univ \ ((Finset.univ.erase j).image ω.1),
            (f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω) - f.ofLp ω) ^ 2 := by
        intro ω
        have hnot : ω.1 j ∉ Finset.univ \ (Finset.univ.image ω.1) := by simp
        have hset : insert (ω.1 j) (Finset.univ \ (Finset.univ.image ω.1)) =
            Finset.univ \ ((Finset.univ.erase j).image ω.1) := by
          ext y
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
            Finset.mem_erase, true_and]
          constructor
          · rintro (rfl | hy)
            · rintro ⟨i, hi, hEq⟩; exact hi.1 (ω.2 hEq)
            · rintro ⟨i, _, hEq⟩; exact hy ⟨i, hEq⟩
          · intro hy
            by_cases hEq : y = ω.1 j
            · exact Or.inl hEq
            · right; rintro ⟨i, rfl⟩
              exact hy ⟨i, ⟨fun h => hEq (congr_arg ω.1 h), trivial⟩, rfl⟩
        rw [← hset, Finset.sum_insert hnot]
        have hself : (omegaAct l k).act (Equiv.swap (ω.1 j) (ω.1 j)) ω = ω := by
          rw [show Equiv.swap (ω.1 j) (ω.1 j) = 1 from Equiv.swap_self _, (omegaAct l k).act_one]
        rw [hself, sub_self, zero_pow (by norm_num), zero_add]
      simp_rw [hadd0]
      have hexp : ∀ ω : OmegaK l k,
          ∑ y ∈ Finset.univ \ ((Finset.univ.erase j).image ω.1),
            (f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω) - f.ofLp ω) ^ 2 =
          ∑ y ∈ Finset.univ \ ((Finset.univ.erase j).image ω.1),
            (f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω)) ^ 2 -
          2 * f.ofLp ω * ∑ y ∈ Finset.univ \ ((Finset.univ.erase j).image ω.1),
            f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω) +
          ((N - k + 1 : ℕ) : ℝ) * (f.ofLp ω) ^ 2 := by
        intro ω
        have hcardU : (Finset.univ \ ((Finset.univ.erase j).image ω.1)).card = N - k + 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
            Finset.card_image_of_injective _ ω.2, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin]
          have hT : Fintype.card (Torus l) = N := by simp [Torus, N]
          rw [hT]; omega
        have h1 : ∀ y : Torus l,
            (f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω) - f.ofLp ω) ^ 2 =
            (f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω)) ^ 2 -
            2 * f.ofLp ω * f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω) +
            (f.ofLp ω) ^ 2 := fun y => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, hcardU]
      have hzero_cross : ∀ ω : OmegaK l k,
          ∑ y ∈ Finset.univ \ ((Finset.univ.erase j).image ω.1),
            f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω) = 0 := by
        intro ω
        let ind : ESpace (OmegaK l k) := toE fun ω' =>
          if ∀ i : Fin k, i ≠ j → ω'.1 i = ω.1 i then 1 else 0
        have hind_mem : ind ∈ MissingCoord l k := by
          apply Submodule.subset_span
          refine ⟨j, fun y₁ y₂ hagree => ?_⟩
          dsimp only [ind, toE, WithLp.ofLp_toLp]
          have hiff : (∀ i : Fin k, i ≠ j → y₁.1 i = ω.1 i) ↔ (∀ i : Fin k, i ≠ j → y₂.1 i = ω.1 i) :=
            ⟨fun h i hi => (hagree i hi).symm.trans (h i hi),
             fun h i hi => (hagree i hi).trans (h i hi)⟩
          simp only [hiff]
        have horth : inner ℝ ind f = 0 := Submodule.inner_right_of_mem_orthogonal hind_mem hf
        rw [inner_eq_sum] at horth
        have hsum_ind : ∑ ω' : OmegaK l k, ind.ofLp ω' * f.ofLp ω' =
            ∑ y ∈ Finset.univ \ ((Finset.univ.erase j).image ω.1),
              f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω) := by
          have hfilt : ∑ ω' : OmegaK l k, ind.ofLp ω' * f.ofLp ω' =
              ∑ ω' ∈ Finset.univ.filter (fun ω' : OmegaK l k => ∀ i : Fin k, i ≠ j → ω'.1 i = ω.1 i),
                f.ofLp ω' := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro ω' _
            dsimp only [ind, toE, WithLp.ofLp_toLp]
            split_ifs <;> ring
          rw [hfilt]
          symm
          refine Finset.sum_bij (fun y _ => (omegaAct l k).act (Equiv.swap (ω.1 j) y) ω) ?_ ?_ ?_ ?_
          · intro y hy
            rw [Finset.mem_sdiff] at hy
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
            dsimp only [omegaAct, Function.comp_apply]
            have h1 : ω.1 i ≠ ω.1 j := fun h => hi (ω.2 h)
            have h2 : ω.1 i ≠ y := fun h => hy.2 (Finset.mem_image.mpr
              ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, h⟩)
            exact Equiv.swap_apply_of_ne_of_ne h1 h2
          · intro y₁ _ y₂ _ heq
            have hval := congr_fun (congr_arg Subtype.val heq) j
            simpa [omegaAct] using hval
          · intro ω' hω'
            have hagree := (Finset.mem_filter.mp hω').2
            refine ⟨ω'.1 j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · intro hmem
              obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
              have hij : i ≠ j := (Finset.mem_erase.mp hi).1
              have : ω'.1 i = ω'.1 j := (hagree i hij).trans heq
              exact hij (ω'.2 this)
            · apply Subtype.ext; funext i
              dsimp only [omegaAct, Function.comp_apply]
              by_cases hij : i = j
              · subst hij; simp
              · have h1 : ω.1 i ≠ ω.1 j := fun h => hij (ω.2 h)
                have h2 : ω.1 i ≠ ω'.1 j := fun h => hij (ω'.2 ((hagree i hij).trans h))
                rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hagree i hij]
          · intro _ _; rfl
        linarith
      have hsq_sym : ∑ ω : OmegaK l k, ∑ y ∈ Finset.univ \ ((Finset.univ.erase j).image ω.1),
            (f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω)) ^ 2 =
          ∑ ω : OmegaK l k, ((N - k + 1 : ℕ) : ℝ) * (f.ofLp ω) ^ 2 := by
        let P : Finset (OmegaK l k × Torus l) :=
          Finset.univ.filter fun p => p.2 ∈ Finset.univ \ ((Finset.univ.erase j).image p.1.1)
        have hLHS : ∑ ω : OmegaK l k, ∑ y ∈ Finset.univ \ ((Finset.univ.erase j).image ω.1),
              (f.ofLp ((omegaAct l k).act (Equiv.swap (ω.1 j) y) ω)) ^ 2 =
            ∑ p ∈ P, (f.ofLp ((omegaAct l k).act (Equiv.swap (p.1.1 j) p.2) p.1)) ^ 2 := by
          dsimp only [P]
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro ω _
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ fun _ _ => rfl
          ext y; simp
        have hRHS : ∑ ω : OmegaK l k, ((N - k + 1 : ℕ) : ℝ) * (f.ofLp ω) ^ 2 =
            ∑ p ∈ P, (f.ofLp p.1) ^ 2 := by
          dsimp only [P]
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro ω _
          rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun y : Torus l => y ∈ Finset.univ \ ((Finset.univ.erase j).image ω.1)) =
              Finset.univ \ ((Finset.univ.erase j).image ω.1) := by ext y; simp
          rw [hfilt]; dsimp only; rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcardU : (Finset.univ \ ((Finset.univ.erase j).image ω.1)).card = N - k + 1 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
              Finset.card_image_of_injective _ ω.2, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin]
            have hT : Fintype.card (Torus l) = N := by simp [Torus, N]
            rw [hT]; omega
          rw [hcardU]
        rw [hLHS, hRHS]
        let invP : OmegaK l k × Torus l → OmegaK l k × Torus l := fun p =>
          ((omegaAct l k).act (Equiv.swap (p.1.1 j) p.2) p.1, p.1.1 j)
        have hinv_mem : ∀ p ∈ P, invP p ∈ P := by
          intro p hp
          have hmem := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_sdiff] at hmem
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          intro hbad
          obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hbad
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          dsimp only [invP, omegaAct, Function.comp_apply] at heq
          have h1 : p.1.1 i ≠ p.1.1 j := fun h => hij (p.1.2 h)
          have h2 : p.1.1 i ≠ p.2 := fun h => hmem.2 (Finset.mem_image.mpr
            ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩, h⟩)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at heq
          exact h1 heq
        have hinv_inv : ∀ p ∈ P, invP (invP p) = p := by
          intro p _
          dsimp only [invP]
          have hval : ((omegaAct l k).act (Equiv.swap (p.1.1 j) p.2) p.1).1 j = p.2 := by
            simp [omegaAct]
          apply Prod.ext
          · rw [hval, Equiv.swap_comm, ← (omegaAct l k).act_mul, Equiv.swap_mul_self,
              (omegaAct l k).act_one]
          · exact hval
        refine Finset.sum_bij (fun p _ => invP p) hinv_mem ?_ ?_ ?_
        · intro p₁ h1 p₂ h2 heq
          have := congr_arg invP heq
          rw [hinv_inv p₁ h1, hinv_inv p₂ h2] at this; exact this
        · intro p hp
          exact ⟨invP p, hinv_mem p hp, hinv_inv p hp⟩
        · intro _ _; rfl
      simp_rw [hexp, hzero_cross, mul_zero, sub_zero, Finset.sum_add_distrib, hsq_sym,
        ← Finset.mul_sum, ← norm_sq_eq_sum]
      ring
    simp_rw [hper_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hcmp := omegaK_operator_comparison l k hkN f
  dsimp only at hcmp
  have hN_sub : ((N - k + 1 : ℕ) : ℝ) / (N : ℝ) = 1 - ((k : ℝ) - 1) / (N : ℝ) := by
    have hk_le : k ≤ N := hkN.le
    have h1 : ((N - k + 1 : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hk_le]; push_cast; ring
    rw [h1]; field_simp; ring
  by_cases hcoef : 0 ≤ 1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)
  · have hlam_nn : 0 ≤ 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)) := by
      linarith [Real.cos_le_one (2 * Real.pi / ((l : ℝ) + 3))]
    have hmul := mul_le_mul_of_nonneg_left hK_ge
      (mul_nonneg hcoef (div_nonneg hlam_nn hN_pos.le))
    have hrew : (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
          ((1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (N : ℝ)) *
          ((k : ℝ) * ((N - k + 1 : ℕ) : ℝ) * ‖f‖ ^ 2) =
        (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
          (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) *
          (k : ℝ) * (1 - ((k : ℝ) - 1) / (N : ℝ)) * ‖f‖ ^ 2 := by
      rw [← hN_sub]; ring
    rw [hrew] at hmul
    exact hmul.trans hcmp
  · have hcoef_le : 1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13) ≤ 0 := le_of_not_ge hcoef
    have hlam_nn : 0 ≤ 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)) := by
      linarith [Real.cos_le_one (2 * Real.pi / ((l : ℝ) + 3))]
    have h1m_nn : 0 ≤ 1 - ((k : ℝ) - 1) / (N : ℝ) := by
      rw [← hN_sub]; positivity
    have hL_le : (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
        (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) *
        (k : ℝ) * (1 - ((k : ℝ) - 1) / (N : ℝ)) * ‖f‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hcoef_le hlam_nn)
            (Nat.cast_nonneg _))
          h1m_nn)
        (sq_nonneg _)
    have hR_nn : 0 ≤ inner ℝ f (torusGen l (omegaAct l k) f) := by
      rw [torusGen_inner_eq_sum_hForm]
      exact Finset.sum_nonneg fun _ _ => hForm_nonneg _ _ _ _
    exact hL_le.trans hR_nn

theorem omegaK_spectral_gap_meanZero (l k : ℕ) (hk : k ≤ (l + 3) ^ 3)
    {f : ESpace (OmegaK l k)} (hmean : ∑ y : OmegaK l k, f.ofLp y = 0) :
    (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
      (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) * (1 / 2 : ℝ) * ‖f‖ ^ 2 ≤
      inner ℝ f (torusGen l (omegaAct l k) f) := by
  let N : ℕ := (l + 3) ^ 3
  by_cases hcoef : 0 ≤ 1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)
  · have hT_card : Fintype.card (Torus l) = N := by simp [Torus, N]
    let eN : Fin N ≃ Torus l := (Fintype.equivFinOfCardEq hT_card).symm
    let x0 : OmegaK l k := ⟨fun i => eN ⟨i.1, lt_of_lt_of_le i.2 hk⟩,
      fun i j h => Fin.ext (by have := congr_arg Fin.val (eN.injective h); exact this)⟩
    let F : ESpace (Equiv.Perm (Torus l)) := pullX l k x0 f
    let mapY : Equiv.Perm (Torus l) → OmegaK l k := fun σ =>
      ⟨fun i => σ (x0.1 i), σ.injective.comp x0.2⟩
    let c_fib : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Torus l) => mapY σ = x0).card
    have hc_pos : 0 < c_fib :=
      Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by apply Subtype.ext; funext i; rfl⟩⟩
    have hfib_card : ∀ y : OmegaK l k,
        (Finset.univ.filter fun σ : Equiv.Perm (Torus l) => mapY σ = y).card = c_fib := by
      intro y
      let A1 : Finset (Torus l) := Finset.univ.image x0.1
      let A2 : Finset (Torus l) := Finset.univ.image y.1
      have hcard_eq : A1.card = A2.card := by
        rw [Finset.card_image_of_injective _ x0.2, Finset.card_image_of_injective _ y.2]
      have hcompl_card : (Finset.univ \ A1).card = (Finset.univ \ A2).card := by
        rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.inter_univ, hcard_eq]
      let e12 : { u // u ∈ A1 } ≃ { u // u ∈ A2 } :=
        { toFun := fun ⟨u, hu⟩ =>
            let i := Classical.choose (Finset.mem_image.mp hu)
            ⟨y.1 i, Finset.mem_image_of_mem y.1 (Finset.mem_univ i)⟩
          invFun := fun ⟨u, hu⟩ =>
            let i := Classical.choose (Finset.mem_image.mp hu)
            ⟨x0.1 i, Finset.mem_image_of_mem x0.1 (Finset.mem_univ i)⟩
          left_inv := fun ⟨u, hu⟩ => by
            apply Subtype.ext
            let i := Classical.choose (Finset.mem_image.mp hu)
            have hi : x0.1 i = u := (Classical.choose_spec (Finset.mem_image.mp hu)).2
            have h2 := (Classical.choose_spec (Finset.mem_image.mp
              (Finset.mem_image_of_mem y.1 (Finset.mem_univ i)))).2
            have heq : Classical.choose (Finset.mem_image.mp
                (Finset.mem_image_of_mem y.1 (Finset.mem_univ i))) = i := y.2 h2
            dsimp only; rw [heq, hi]
          right_inv := fun ⟨u, hu⟩ => by
            apply Subtype.ext
            let i := Classical.choose (Finset.mem_image.mp hu)
            have hi : y.1 i = u := (Classical.choose_spec (Finset.mem_image.mp hu)).2
            have h2 := (Classical.choose_spec (Finset.mem_image.mp
              (Finset.mem_image_of_mem x0.1 (Finset.mem_univ i)))).2
            have heq : Classical.choose (Finset.mem_image.mp
                (Finset.mem_image_of_mem x0.1 (Finset.mem_univ i))) = i := x0.2 h2
            dsimp only; rw [heq, hi] }
      let baseC : { u // u ∈ Finset.univ \ A1 } ≃ { u // u ∈ Finset.univ \ A2 } :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcompl_card])
      let τ : Equiv.Perm (Torus l) :=
        { toFun := fun u =>
            if h : u ∈ A1 then (e12 ⟨u, h⟩).1
            else (baseC ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1
          invFun := fun u =>
            if h : u ∈ A2 then (e12.symm ⟨u, h⟩).1
            else (baseC.symm ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1
          left_inv := fun u => by
            by_cases h : u ∈ A1
            · simp only [h, ↓reduceDIte, (e12 ⟨u, h⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
            · have hnot : (baseC ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1 ∉ A2 :=
                (Finset.mem_sdiff.mp (baseC ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).2).2
              simp only [h, ↓reduceDIte, hnot, Subtype.coe_eta, Equiv.symm_apply_apply]
          right_inv := fun u => by
            by_cases h : u ∈ A2
            · simp only [h, ↓reduceDIte, (e12.symm ⟨u, h⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
            · have hnot : (baseC.symm ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).1 ∉ A1 :=
                (Finset.mem_sdiff.mp (baseC.symm ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).2).2
              simp only [h, ↓reduceDIte, hnot, Subtype.coe_eta, Equiv.apply_symm_apply] }
      have hτ_map : mapY τ = y := by
        apply Subtype.ext; funext i
        have hm : x0.1 i ∈ A1 := Finset.mem_image_of_mem x0.1 (Finset.mem_univ i)
        change (if h : x0.1 i ∈ A1 then (e12 ⟨x0.1 i, h⟩).1 else _) = y.1 i
        simp only [hm, ↓reduceDIte]
        dsimp only [e12, Equiv.coe_fn_mk]
        rw [x0.2 (Classical.choose_spec (Finset.mem_image.mp hm)).2]
      refine Finset.card_bij (fun σ _ => τ⁻¹ * σ) ?_ ?_ ?_
      · intro σ hσ
        have hmap : mapY σ = y := (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        apply Subtype.ext; funext i
        have h1 : σ (x0.1 i) = y.1 i := congr_fun (congr_arg Subtype.val hmap) i
        have h2 : τ (x0.1 i) = y.1 i := congr_fun (congr_arg Subtype.val hτ_map) i
        show τ.symm (σ (x0.1 i)) = x0.1 i
        rw [h1, ← h2, τ.symm_apply_apply]
      · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
      · intro σ hσ
        have hmap : mapY σ = x0 := (Finset.mem_filter.mp hσ).2
        refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
        apply Subtype.ext; funext i
        have h1 : σ (x0.1 i) = x0.1 i := congr_fun (congr_arg Subtype.val hmap) i
        have h2 : τ (x0.1 i) = y.1 i := congr_fun (congr_arg Subtype.val hτ_map) i
        show τ (σ (x0.1 i)) = y.1 i
        rw [h1, h2]
    have hsum_pull : ∀ g : OmegaK l k → ℝ,
        ∑ σ : Equiv.Perm (Torus l), g (mapY σ) = (c_fib : ℝ) * ∑ y : OmegaK l k, g y := by
      intro g
      rw [← Finset.sum_fiberwise (s := Finset.univ) (g := mapY), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      have hconst : ∀ σ ∈ Finset.univ.filter (fun σ => mapY σ = y), g (mapY σ) = g y :=
        fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfib_card y]
    have hF_norm : ‖F‖ ^ 2 = (c_fib : ℝ) * ‖f‖ ^ 2 := by
      rw [norm_sq_eq_sum, norm_sq_eq_sum]
      exact hsum_pull fun y => (f.ofLp y) ^ 2
    have hF_ener : inner ℝ F (torusGen l (permAct l) F) =
        (c_fib : ℝ) * inner ℝ f (torusGen l (omegaAct l k) f) := by
      rw [pullX_intertwines, inner_eq_sum, inner_eq_sum]
      exact hsum_pull fun y => f.ofLp y * (torusGen l (omegaAct l k) f).ofLp y
    have hF_orth : F ∈ (VPermTorus l 0)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro u ⟨S, hSc, hu⟩
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hSc)
        subst hS0
        rw [inner_eq_sum]
        have hconst : ∀ σ, u.ofLp σ = u.ofLp 1 := fun σ => hu σ 1 (by simp)
        simp_rw [hconst, ← Finset.mul_sum]
        have hF0 : ∑ σ : Equiv.Perm (Torus l), F.ofLp σ = 0 := by
          change ∑ σ : Equiv.Perm (Torus l), f.ofLp (mapY σ) = 0
          rw [hsum_pull f.ofLp, hmean, mul_zero]
        rw [hF0, mul_zero]
      · rw [inner_zero_left]
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, zero_add]
      · intro c x _ hx; rw [inner_smul_left, conj_trivial, hx, mul_zero]
    have hV0_inv : ∀ v ∈ (VPermTorus l 0)ᗮ, torusGen l (permAct l) v ∈ (VPermTorus l 0)ᗮ :=
      torusGen_preserves_orth l (permAct l) (VPermTorus_torusGen_inv l 0)
    let T0 : ↥(VPermTorus l 0)ᗮ →ₗ[ℝ] ↥(VPermTorus l 0)ᗮ :=
      (torusGen l (permAct l)).restrict fun x hx => hV0_inv x hx
    have hT0 : T0.IsSymmetric := fun x y => torusGen_isSymmetric l (permAct l) x.1 y.1
    let b0 := hT0.eigenvectorBasis rfl
    let μ0 := hT0.eigenvalues rfl
    have heig_ge : ∀ i,
        (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
          (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) * (1 / 2 : ℝ) ≤ μ0 i := by
      intro i
      let vi : ESpace (Equiv.Perm (Torus l)) := (b0 i : (VPermTorus l 0)ᗮ).1
      have hvi_ne : vi ≠ 0 := by
        intro h0
        have h1 := b0.orthonormal.1 i
        have : ‖vi‖ = 0 := by rw [h0, norm_zero]
        change ‖vi‖ = 1 at h1; linarith
      have hvi_eig : vi ∈ PermEigenspace l (μ0 i) := by
        show ((torusGen l (permAct l) - μ0 i • LinearMap.id) : ESpace (Equiv.Perm (Torus l)) →ₗ[ℝ] _) vi = 0
        have heig : torusGen l (permAct l) vi = μ0 i • vi :=
          congr_arg Subtype.val (hT0.apply_eigenvectorBasis rfl i)
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, heig, sub_self]
      have hvi_mem : vi ∈ (VPermTorus l 0)ᗮ ⊓ PermEigenspace l (μ0 i) := ⟨(b0 i).2, hvi_eig⟩
      have hpos_dim : 0 < Module.finrank ℝ ↥((VPermTorus l 0)ᗮ ⊓ PermEigenspace l (μ0 i)) :=
        Nat.pos_of_ne_zero fun h0 => hvi_ne (by
          have hbot := Submodule.finrank_eq_zero.mp h0
          have hvbot : vi ∈ (⊥ : Submodule ℝ (ESpace (Equiv.Perm (Torus l)))) := hbot ▸ hvi_mem
          exact (Submodule.mem_bot ℝ).mp hvbot)
      have hbd := perm_orth_eigenspace_finrank_le l 0 (μ0 i)
      have hex_nu : ∃ nu ∈ Finset.univ.filter (fun nu : Fin N → Fin (N + 1) =>
            (∀ a b : Fin N, a < b → (nu b).1 ≤ (nu a).1) ∧
            (∑ a : Fin N, (nu a).1 = N) ∧
            0 < N - (nu ⟨0, by dsimp [N]; positivity⟩).1),
          0 < Module.finrank ℝ ↥(TopSpace l (μ0 i) fun a => (nu a).1) := by
        by_contra hall; push Not at hall
        have hzero : ∑ nu ∈ Finset.univ.filter (fun nu : Fin N → Fin (N + 1) =>
              (∀ a b : Fin N, a < b → (nu b).1 ≤ (nu a).1) ∧
              (∑ a : Fin N, (nu a).1 = N) ∧
              0 < N - (nu ⟨0, by dsimp [N]; positivity⟩).1),
            Module.finrank ℝ ↥(TopSpace l (μ0 i) fun a => (nu a).1) *
              (N.choose (N - (nu ⟨0, by dsimp [N]; positivity⟩).1) *
                multiCoeff (fun a => (nu a).1) ⟨0, by dsimp [N]; positivity⟩) = 0 :=
          Finset.sum_eq_zero fun nu hnu => by rw [Nat.le_zero.mp (hall nu hnu), zero_mul]
        change Module.finrank ℝ ↥((VPermTorus l 0)ᗮ ⊓ PermEigenspace l (μ0 i)) ≤
            ∑ nu ∈ Finset.univ.filter (fun nu : Fin N → Fin (N + 1) =>
              (∀ a b : Fin N, a < b → (nu b).1 ≤ (nu a).1) ∧
              (∑ a : Fin N, (nu a).1 = N) ∧
              0 < N - (nu ⟨0, by dsimp [N]; positivity⟩).1),
            Module.finrank ℝ ↥(TopSpace l (μ0 i) fun a => (nu a).1) *
              (N.choose (N - (nu ⟨0, by dsimp [N]; positivity⟩).1) *
                multiCoeff (fun a => (nu a).1) ⟨0, by dsimp [N]; positivity⟩) at hbd
        rw [hzero] at hbd
        omega
      obtain ⟨nu, hnu, htop_pos⟩ := hex_nu
      have hp1 : 1 ≤ N - (nu ⟨0, by dsimp [N]; positivity⟩).1 := (Finset.mem_filter.mp hnu).2.2.2
      have htop_ne : TopSpace l (μ0 i) (fun a => (nu a).1) ≠ ⊥ := fun hbot => by
        rw [hbot, finrank_bot] at htop_pos; omega
      obtain ⟨v0, hv0_mem, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop_ne
      have hlb := topVec_energy_lower_bound l hv0_mem.2 hv0_ne
      dsimp only at hlb
      have hv0_eig : HPermOp l v0 = μ0 i • v0 := sub_eq_zero.mp hv0_mem.1
      have hE0 : inner ℝ v0 (HPermOp l v0) = μ0 i * ‖v0‖ ^ 2 := by
        rw [hv0_eig, inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hE0] at hlb
      have hv0_sq : 0 < ‖v0‖ ^ 2 := by positivity
      have hlam_ge := le_of_mul_le_mul_right hlb hv0_sq
      have hmax_ge : (1 / 2 : ℝ) ≤
          max (((N - (nu ⟨0, by dsimp [N]; positivity⟩).1 : ℕ) : ℝ) / 2)
            (((N - (nu ⟨0, by dsimp [N]; positivity⟩).1 : ℕ) : ℝ) *
              (1 - ((N - (nu ⟨0, by dsimp [N]; positivity⟩).1 : ℕ) : ℝ) / (N : ℝ))) := by
        set p : ℕ := N - (nu ⟨0, by dsimp [N]; positivity⟩).1
        by_cases hp2 : 2 ≤ p
        · have : (1 / 2 : ℝ) ≤ (p : ℝ) / 2 := by
            have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
            linarith
          exact this.trans (le_max_left _ _)
        · have hp_eq : p = 1 := by omega
          rw [hp_eq]; push_cast
          have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
            have : 2 ≤ (l + 3) ^ 3 := by
              have : 3 ^ 3 ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
              omega
            exact_mod_cast this
          have h1 : (1 : ℝ) / (N : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) hN2
          exact (show (1 / 2 : ℝ) ≤ 1 * (1 - 1 / (N : ℝ)) by linarith).trans (le_max_right _ _)
      have hgap_nn : 0 ≤ 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)) := by
        linarith [Real.cos_le_one (2 * Real.pi / ((l : ℝ) + 3))]
      exact (mul_le_mul_of_nonneg_left hmax_ge (mul_nonneg hcoef hgap_nn)).trans hlam_ge
    let F0 : ↥(VPermTorus l 0)ᗮ := ⟨F, hF_orth⟩
    have hF_inner : inner ℝ F (torusGen l (permAct l) F) =
        ∑ i, μ0 i * (inner ℝ (b0 i) F0) ^ 2 := by
      have hF0_eq : F0 = ∑ i, inner ℝ (b0 i) F0 • b0 i := (b0.sum_repr' F0).symm
      have hTF : T0 F0 = ∑ i, (μ0 i * inner ℝ (b0 i) F0) • b0 i := by
        conv_lhs => rw [hF0_eq]
        rw [map_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [map_smul]
        have hbi : T0 (b0 i) = μ0 i • b0 i := by
          simpa only [RCLike.ofReal_real_eq_id, id_eq] using hT0.apply_eigenvectorBasis rfl i
        rw [hbi, smul_smul, mul_comm]
      change inner ℝ F0 (T0 F0) = _
      rw [hTF, inner_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [inner_smul_right, real_inner_comm F0 (b0 i)]
      ring
    have hF_norm_b0 : ‖F‖ ^ 2 = ∑ i, (inner ℝ (b0 i) F0) ^ 2 := by
      change ‖F0‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq]
      have h1 : inner ℝ F0 F0 = inner ℝ (∑ i, inner ℝ (b0 i) F0 • b0 i) F0 := by
        rw [b0.sum_repr' F0]
      rw [h1, sum_inner]
      apply Finset.sum_congr rfl; intro i _
      have hL := real_inner_smul_left (b0 i) F0 (inner ℝ (b0 i) F0)
      rw [hL]; ring
    have hF_gap : (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
        (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) * (1 / 2 : ℝ) * ‖F‖ ^ 2 ≤
        inner ℝ F (torusGen l (permAct l) F) := by
      rw [hF_norm_b0, hF_inner, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (heig_ge i) (sq_nonneg _)
    rw [hF_norm, hF_ener] at hF_gap
    have hfac_pos : (0 : ℝ) < (c_fib : ℝ) := by exact_mod_cast hc_pos
    have hrew : (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
          (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) * (1 / 2 : ℝ) *
          ((c_fib : ℝ) * ‖f‖ ^ 2) =
        (c_fib : ℝ) *
          ((1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
            (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) * (1 / 2 : ℝ) * ‖f‖ ^ 2) := by ring
    rw [hrew] at hF_gap
    exact le_of_mul_le_mul_left hF_gap hfac_pos
  · have hcoef_le : 1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13) ≤ 0 := le_of_not_ge hcoef
    have hlam_nn : 0 ≤ 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)) := by
      linarith [Real.cos_le_one (2 * Real.pi / ((l : ℝ) + 3))]
    have hL_le : (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
        (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) * (1 / 2 : ℝ) * ‖f‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hcoef_le hlam_nn) (by norm_num))
        (sq_nonneg _)
    have hR_nn : 0 ≤ inner ℝ f (torusGen l (omegaAct l k) f) := by
      rw [torusGen_inner_eq_sum_hForm]
      exact Finset.sum_nonneg fun _ _ => hForm_nonneg _ _ _ _
    exact hL_le.trans hR_nn

end OmegaKSpectralGaps

end FerroPermCmp
