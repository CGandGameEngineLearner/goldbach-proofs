-- Adapted from community proof Conjectures.LanglandsBridges.V4EllipticLeviCentralDegreeShift.DegreeTwist.
-- Source revision 33b4372d79e9d87ee3c8f186045fc2a43d5b03f6, original SHA256 4377230785896fce1fa1f06f8f455342ce8413a36957a58604c918b035b9b60a.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.V4WeilTraceDegreeUntwisting.CenterChar
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Reciprocity
import Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev
import Conjectures.LanglandsBridges.V4EllipticLeviCentralDegreeShift.Abelianization
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4EllipticLeviCentralDegreeShift.WeilCharDegree

namespace V4ELCDS
noncomputable section

open scoped BigOperators Classical
open Filter Topology V4WTDU

section CentralDegreeShift

set_option maxHeartbeats 1600000 in
/-- Construct the exact `Γ`-invariant central element `c₀ : Fin r → kˣ` and untwisted cocycle `η`
such that `η(W ∩ σ.ker)` is finite modulo `commutator L₀` and `η = ρ` on `geom`. -/
theorem construct_central_degree_shift
    (p l n r : ℕ) [hp : Fact p.Prime] [hl : Fact l.Prime]
    (F k : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [NormedField k] [NormedAlgebra (Padic l) k] [IsAlgClosed k]
    (hpl : p ≠ l) (hn : 0 < n)
    (w u : Fin n → X r) (D₀ : Finset (X r × X r))
    (L₀ : Subgroup (Mat n k)ˣ) (hL₀ : md k L₀ u (D₀.image Prod.swap))
    (V : LB4.Place F → ValuationSubring (AlgebraicClosure F))
    (hV : ∀ v, (V v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (σ τ : LB4.Aut F →* Equiv.Perm (Fin n))
    (hσ_open : IsOpen (σ.ker : Set (LB4.Aut F)))
    (hστ : ∀ g : LB4.Aut F, σ g = 1 ↔ τ g = 1)
    (hw_span : ∀ a : X r, ∃ e : Fin n → ℤ, ∀ l, a l = ∑ i, e i * w i l)
    (hpair_inv : ∀ g i j, pair (w (σ g i)) (u (τ g j)) = pair (w i) (u j))
    (hL₀_act : ∀ g : LB4.Aut F, ∀ x ∈ L₀, ∃ y ∈ L₀,
      y.val = Matrix.of fun i j => x.val (τ g⁻¹ i) (τ g⁻¹ j))
    (ρ : LB4.Aut F → L₀)
    (hU_fin : ({v : LB4.Place F | ∀ g ∈ (V v).inertiaSubgroup F, σ g.val = 1 ∧ ρ g.val = 1})ᶜ.Finite)
    (hρ_cc : ∀ g ∈ LB4.Weil p F, ∀ a ∈ LB4.Weil p F,
      (ρ (g * a)).val.val = (ρ g).val.val * Matrix.of fun i j => (ρ a).val.val (τ g⁻¹ i) (τ g⁻¹ j))
    (hρ_cont : ∀ i j, ContinuousOn (fun g => (ρ g).val.val i j) (LB4.Geometric p F)) :
    ∃ (b_deg : ℕ) (degW : LB4.Aut F → ℤ) (c₀ : Fin r → kˣ) (η : LB4.Aut F → L₀),
      0 < b_deg ∧
      (∀ g ∈ LB4.Weil p F, ∀ a ∈ LB4.Weil p F, degW (g * a) = degW g + degW a) ∧
      (∀ g ∈ LB4.Geometric p F, degW g = 0) ∧
      (∀ (v : LB4.Place F) (a : LB4.D (V v)), LB4.Frob v (V v) a →
        a.val ∈ LB4.Weil p F ∧ 0 < degW a.val ∧
          LB4.size v = (p ^ b_deg) ^ (degW a.val).toNat) ∧
      (∀ e : X r, (∃ M : ℕ, 0 < M ∧ M • e ∈
        Submodule.span ℤ (({x : X r | ∃ d ∈ D₀, x = d.2}) ∪
          {x : X r | ∃ (g : LB4.Aut F) (i : Fin n), x = u (τ g i) - u i})) → ev c₀ e = 1) ∧
      (∀ a : L₀, T u c₀ * a.val.val = a.val.val * T u c₀) ∧
      (∀ g ∈ LB4.Weil p F, (ρ g).val.val = T u (fun j => c₀ j ^ degW g) * (η g).val.val ∧
        ∀ a : L₀, T u (fun j => c₀ j ^ degW g) * a.val.val =
          a.val.val * T u (fun j => c₀ j ^ degW g)) ∧
      (∀ g ∈ LB4.Weil p F, ∀ a ∈ LB4.Weil p F,
        (η (g * a)).val.val = (η g).val.val * Matrix.of fun i j => (η a).val.val (τ g⁻¹ i) (τ g⁻¹ j)) ∧
      (∀ g ∈ LB4.Geometric p F, η g = ρ g) ∧
      (∃ R : Finset L₀, ∀ g ∈ LB4.Weil p F, σ g = 1 → ∃ a ∈ R, η g * a⁻¹ ∈ commutator L₀) := by
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  let : CharZero k :=
    charZero_of_injective_algebraMap (algebraMap (Padic l) k).injective
  let U : Set (LB4.Place F) :=
    {v : LB4.Place F | ∀ g ∈ (V v).inertiaSubgroup F, σ g.val = 1 ∧ ρ g.val = 1}
  obtain ⟨b_deg, degW, hb_pos, hdeg_mul, hdeg_geom, hdeg_frob_all, hdeg_inv_eq, hdeg_fwd_eq⟩ :=
    weil_degree_data_from_gen p F
  obtain ⟨L_split, hL_fd, hL_gal, hL_fix⟩ := exists_exact_splitting_field p n F σ hσ_open
  let : Algebra (RatFunc (ZMod p)) L_split := L_split.algebra'
  have : IsScalarTower (RatFunc (ZMod p)) F L_split := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FunctionField (ZMod p) L_split :=
    Module.Finite.equiv ((Module.finBasis F L_split).equivFun.restrictScalars (RatFunc (ZMod p))).symm
  -- Establish `e_alg : AlgebraicClosure L_split ≃ₐ[L_split] AlgebraicClosure F` and `Φ : Aut L_split →* Aut F`.
  have : Algebra.IsAlgebraic L_split (AlgebraicClosure F) :=
    ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := F) x).tower_top L_split⟩
  have : IsAlgClosure L_split (AlgebraicClosure F) := ⟨inferInstance, this⟩
  let e_alg : AlgebraicClosure L_split ≃ₐ[L_split] AlgebraicClosure F :=
    IsAlgClosure.equiv L_split (AlgebraicClosure L_split) (AlgebraicClosure F)
  let Φ : LB4.Aut L_split →* LB4.Aut F :=
    { toFun := fun h => ((e_alg.symm.trans h).trans e_alg).restrictScalars F
      map_one' := by ext x; simp
      map_mul' := fun h₁ h₂ => by ext x; simp }
  have hΦ_fix : ∀ h : LB4.Aut L_split, σ (Φ h) = 1 := fun h => (hL_fix (Φ h)).mp (by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    change e_alg (h (e_alg.symm (⟨x, hx⟩ : L_split).val)) = x
    have h1 : e_alg.symm (algebraMap L_split (AlgebraicClosure F) ⟨x, hx⟩) =
        algebraMap L_split (AlgebraicClosure L_split) ⟨x, hx⟩ := e_alg.symm.commutes ⟨x, hx⟩
    change e_alg (h (e_alg.symm (algebraMap L_split (AlgebraicClosure F) ⟨x, hx⟩))) = x
    rw [h1, h.commutes, e_alg.commutes]; rfl)
  have hΦ_surj : ∀ g : LB4.Aut F, σ g = 1 → ∃ h : LB4.Aut L_split, Φ h = g := by
    intro g hg
    have hg_fix := (hL_fix g).mpr hg
    let g_L : AlgebraicClosure F ≃ₐ[L_split] AlgebraicClosure F :=
      { g with commutes' := fun x => (IntermediateField.mem_fixingSubgroup_iff L_split g).mp hg_fix x.val x.property }
    refine ⟨(e_alg.trans g_L).trans e_alg.symm, ?_⟩
    ext x; simp [Φ, g_L]
  have hΦ_const : ∀ x : AlgebraicClosure L_split, LB4.IsConst p (e_alg x) ↔ LB4.IsConst p x := by
    intro x; constructor <;> rintro ⟨d, hd, hxd⟩ <;> refine ⟨d, hd, ?_⟩
    · apply e_alg.injective; rw [map_pow]; exact hxd
    · rw [← map_pow, hxd]
  have hΦ_geom : ∀ h : LB4.Aut L_split, h ∈ LB4.Geometric p L_split ↔ Φ h ∈ LB4.Geometric p F := by
    intro h; constructor
    · intro hh x hx
      obtain ⟨y, rfl⟩ := e_alg.surjective x
      change e_alg (h (e_alg.symm (e_alg y))) = e_alg y
      rw [e_alg.symm_apply_apply, hh y ((hΦ_const y).mp hx)]
    · intro hh x hx
      apply e_alg.injective
      have := hh (e_alg x) ((hΦ_const x).mpr hx)
      simpa [Φ] using this
  have hΦ_weil : ∀ h : LB4.Aut L_split, h ∈ LB4.Weil p L_split ↔ Φ h ∈ LB4.Weil p F := by
    intro h; constructor <;> rintro ⟨d, hd | hd⟩ <;> refine ⟨d, ?_⟩
    · left; intro x hx; obtain ⟨y, rfl⟩ := e_alg.surjective x
      change e_alg (h (e_alg.symm (e_alg y))) = (e_alg y) ^ (p ^ d)
      rw [e_alg.symm_apply_apply, hd y ((hΦ_const y).mp hx), map_pow]
    · right; intro x hx; obtain ⟨y, rfl⟩ := e_alg.surjective x
      have h1 : (Φ h)⁻¹ (e_alg y) = e_alg (h⁻¹ y) := by
        change (Φ h⁻¹) (e_alg y) = _; simp [Φ]
      rw [h1, hd y ((hΦ_const y).mp hx), map_pow]
    · left; intro x hx; apply e_alg.injective; rw [map_pow]
      simpa [Φ] using hd (e_alg x) ((hΦ_const x).mpr hx)
    · right; intro x hx; apply e_alg.injective; rw [map_pow]
      have h1 : (Φ h)⁻¹ (e_alg x) = e_alg (h⁻¹ x) := by
        change (Φ h⁻¹) (e_alg x) = _; simp [Φ]
      rw [← h1]; exact hd (e_alg x) ((hΦ_const x).mpr hx)
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro h
    have h1 : Tendsto (fun x => Φ (h⁻¹ * x)) (𝓝 h) (𝓝 1) → Tendsto Φ (𝓝 h) (𝓝 (Φ h)) := by
      intro ht
      have hmul : (fun x => Φ x) = fun x => Φ h * Φ (h⁻¹ * x) := by
        funext x; rw [map_mul, map_inv, mul_inv_cancel_left]
      change Tendsto (fun x => Φ x) (𝓝 h) (𝓝 (Φ h))
      rw [hmul, ← mul_one (Φ h)]
      exact tendsto_const_nhds.mul ht
    apply h1
    rw [Filter.tendsto_def]
    intro s hs
    obtain ⟨J, hJ_fd, hJ_N, hJ_sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F) s).mp hs
    let J_L : IntermediateField L_split (AlgebraicClosure L_split) :=
      IntermediateField.adjoin L_split (e_alg.symm '' (J : Set (AlgebraicClosure F)))
    have hJL_fd : FiniteDimensional L_split J_L := by
      obtain ⟨s_J, hs_J⟩ := hJ_fd.fg_top
      let S_J : Finset (AlgebraicClosure L_split) := s_J.image (fun z => e_alg.symm z.val)
      have hle : J_L ≤ IntermediateField.adjoin L_split (S_J : Set (AlgebraicClosure L_split)) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨y, hy, rfl⟩
        have hy_span : (⟨y, hy⟩ : J) ∈ Submodule.span F (s_J : Set J) := hs_J.symm ▸ Submodule.mem_top
        have hmem : ∀ z : J, z ∈ Submodule.span F (s_J : Set J) →
            e_alg.symm z.val ∈ IntermediateField.adjoin L_split (S_J : Set (AlgebraicClosure L_split)) := by
          intro z hz
          refine Submodule.span_induction
            (fun u hu => IntermediateField.subset_adjoin _ _
              (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, hu, rfl⟩)))
            (by simp)
            (fun a b _ _ ha hb => by
              change e_alg.symm (a.val + b.val) ∈ _
              rw [map_add]; exact IntermediateField.add_mem _ ha hb)
            (fun c a _ ha => by
              have hsm : (c • a).val = algebraMap F (AlgebraicClosure F) c * a.val := by
                rw [Algebra.smul_def]; rfl
              rw [hsm, map_mul]
              refine IntermediateField.mul_mem _ ?_ ha
              have hc : e_alg.symm (algebraMap F (AlgebraicClosure F) c) =
                  algebraMap L_split (AlgebraicClosure L_split) (algebraMap F L_split c) :=
                e_alg.symm.commutes (algebraMap F L_split c)
              rw [hc]; exact IntermediateField.algebraMap_mem _ _) hz
        exact hmem ⟨y, hy⟩ hy_span
      have hfd_fin : FiniteDimensional L_split (IntermediateField.adjoin L_split
          (S_J : Set (AlgebraicClosure L_split))) :=
        IntermediateField.finiteDimensional_adjoin (S := (S_J : Set (AlgebraicClosure L_split)))
          (fun z _ => Algebra.IsIntegral.isIntegral z)
      exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
        (IntermediateField.inclusion hle).injective
    have hopen : IsOpen ((fun x => h⁻¹ * x) ⁻¹' (J_L.fixingSubgroup : Set (LB4.Aut L_split))) :=
      J_L.fixingSubgroup_isOpen.preimage (Continuous.mul continuous_const continuous_id)
    refine Filter.mem_of_superset (hopen.mem_nhds (by simp [J_L.fixingSubgroup.one_mem])) ?_
    intro x hx
    change Φ (h⁻¹ * x) ∈ s
    apply hJ_sub
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hy_mem : e_alg.symm y ∈ J_L := IntermediateField.subset_adjoin _ _ ⟨y, hy, rfl⟩
    have hx_fix := (IntermediateField.mem_fixingSubgroup_iff J_L (h⁻¹ * x)).mp hx _ hy_mem
    change e_alg ((h⁻¹ * x) (e_alg.symm y)) = y
    rw [hx_fix, e_alg.apply_symm_apply]
  -- Step 1: Build prolongations `W_L` on `L_split` so that every `w ∈ U_L` (above `v ∈ U`) has `ρ ∘ Φ = 1` on inertia!
  obtain ⟨k_F, _, _, _, hglob_F⟩ := V4WTDU.exists_isGlobalFunctionField_const p F
  have hplace_below : ∀ w : LB4.Place L_split,
      IsDiscreteValuationRing (w.val.comap (algebraMap F L_split)) := by
    intro w
    have hne_top : w.val.comap (algebraMap F L_split) ≠ ⊤ := by
      intro htop
      have : IsDiscreteValuationRing w.val := w.property
      obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible w.val
      have hπ0 : (π : L_split) ≠ 0 := fun e => hπ.ne_zero (Subtype.ext e)
      have hinv_not : (π : L_split)⁻¹ ∉ w.val := fun hm => hπ.not_isUnit
        (isUnit_of_dvd_one ⟨⟨(π : L_split)⁻¹, hm⟩, Subtype.ext (mul_inv_cancel₀ hπ0).symm⟩)
      have hsub_int : IsIntegral w.val (π : L_split)⁻¹ := by
        have halg : IsIntegral F (π : L_split)⁻¹ := Algebra.IsIntegral.isIntegral _
        rcases halg with ⟨P, hP_monic, hP_eval⟩
        let f_map : F →+* w.val := (algebraMap F L_split).codRestrict w.val.toSubring (fun x => by
          have hx : x ∈ w.val.comap (algebraMap F L_split) := by rw [htop]; trivial
          exact hx)
        refine ⟨P.map f_map, hP_monic.map f_map, ?_⟩
        rw [Polynomial.eval₂_map]
        exact hP_eval
      obtain ⟨r, hr⟩ := (isIntegrallyClosed_iff L_split).mp inferInstance hsub_int
      exact hinv_not (hr ▸ r.property)
    have : Finite k_F := hglob_F.1
    let pl : LB4Liuxiv.GlobalFunctionFieldPlace k_F F := ⟨w.val.comap (algebraMap F L_split), hne_top, inferInstance⟩
    exact LB4Liuxiv.isDiscreteValuationRing pl hglob_F
  let below : LB4.Place L_split → LB4.Place F := fun w =>
    ⟨w.val.comap (algebraMap F L_split), hplace_below w⟩
  -- For each `γ : L_split ≃ₐ[F] L_split`, lift `γ` to an element `g_lift γ ∈ LB4.Weil p F` using Chebotarev!
  have hlift_weil : ∀ γ : L_split ≃ₐ[F] L_split,
      ∃ g : LB4.Aut F, g ∈ LB4.Weil p F ∧ g.restrictNormal L_split = γ := by
    intro γ
    obtain ⟨g₀, hg₀⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F) γ
    obtain ⟨_, _, hdense⟩ := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
    choose γ_f hγ_f _ using fun v => (LB4.frob_at (p := p) v (V v) (hV v)).1
    have hfr_lift : ∀ v : LB4.Place F,
        ∃ T : ValuationSubring (AlgebraicClosure F),
          T.comap (algebraMap F (AlgebraicClosure F)) = v.val ∧
          (∀ x, (γ_f v).val x ∈ T ↔ x ∈ T) ∧
          ∀ x ∈ T, T.valuation (((γ_f v).val x) ^ Nat.card (IsLocalRing.ResidueField v.val) - x) < 1 :=
      fun v => ⟨V v, hV v, ((LB4.lift_iff v (V v) (γ_f v)).mp (hγ_f v)).1,
        ((LB4.lift_iff v (V v) (γ_f v)).mp (hγ_f v)).2⟩
    have hd := hdense ∅ 0 (fun v => (γ_f v).val) hfr_lift
    let O_g : Set (LB4.Aut F) := (fun x => g₀⁻¹ * x) ⁻¹' (L_split.fixingSubgroup : Set (LB4.Aut F))
    have hO_open : IsOpen O_g := L_split.fixingSubgroup_isOpen.preimage (Continuous.mul continuous_const continuous_id)
    have hO_ne : O_g.Nonempty := ⟨g₀, by
      change g₀⁻¹ * g₀ ∈ L_split.fixingSubgroup
      rw [inv_mul_cancel]; exact L_split.fixingSubgroup.one_mem⟩
    obtain ⟨s, hs_O, ⟨v, _, _, a_el, ⟨j_deg, ha_deg⟩, rfl⟩⟩ := hd.inter_open_nonempty O_g hO_open hO_ne
    have hcard_zmod : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
    have ha_weil : a_el ∈ LB4.Weil p F := by
      refine ⟨j_deg, Or.inr fun x hx => ?_⟩
      have h1 := ha_deg (a_el⁻¹ x) (by
        rcases hx with ⟨n, hn, hxn⟩; exact ⟨n, hn, by rw [hcard_zmod, ← map_pow, hxn]⟩)
      rw [hcard_zmod] at h1
      have h2 : a_el (a_el⁻¹ x) = x := a_el.apply_symm_apply x
      rw [h2] at h1; exact h1.symm
    have hs_weil : a_el * (γ_f v).val * a_el⁻¹ ∈ LB4.Weil p F :=
      LB4.weil_mul (LB4.weil_mul ha_weil (hdeg_frob_all v (V v) (hV v) (γ_f v) (hγ_f v)).1)
        (LB4.weil_inv ha_weil)
    refine ⟨a_el * (γ_f v).val * a_el⁻¹, hs_weil, ?_⟩
    have hker : AlgEquiv.restrictNormalHom L_split (g₀⁻¹ * (a_el * (γ_f v).val * a_el⁻¹)) = 1 := by
      rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker]
      exact hs_O
    rw [map_mul, map_inv, inv_mul_eq_one] at hker
    exact hker.symm.trans hg₀
  choose γ_of hγ_of using fun w : LB4.Place L_split =>
    galois_transitivity_places p L_split (below w) (V (below w)) (hV (below w)) w rfl
  choose g_lift hg_lift_w hg_lift_res using hlift_weil
  let W_L : LB4.Prolong L_split := fun w =>
    ((V (below w)).comap (g_lift (γ_of w)).toRingHom).comap e_alg.toRingHom
  have hWL_above : ∀ w : LB4.Place L_split, LB4.Above w (W_L w) := by
    intro w
    ext x
    change (g_lift (γ_of w) (e_alg (algebraMap L_split (AlgebraicClosure L_split) x))) ∈ V (below w) ↔ x ∈ w.val
    rw [e_alg.commutes]
    have h1 : g_lift (γ_of w) x.val = (γ_of w x).val := by
      have := AlgEquiv.restrictNormal_apply L_split (g_lift (γ_of w)) x
      rw [hg_lift_res] at this; exact this.symm
    change g_lift (γ_of w) x.val ∈ V (below w) ↔ x ∈ w.val
    rw [h1, hγ_of w]; rfl
  let U_L : Set (LB4.Place L_split) := {w | below w ∈ U}
  have hUL_fin : U_Lᶜ.Finite := by
    let _ := Fintype.ofFinite (L_split ≃ₐ[F] L_split)
    have hprod_fin : (Uᶜ ×ˢ (Set.univ : Set (L_split ≃ₐ[F] L_split))).Finite :=
      hU_fin.prod Set.finite_univ
    refine Set.Finite.of_injOn (f := fun w : LB4.Place L_split => (below w, γ_of w))
      (show Set.MapsTo (fun w : LB4.Place L_split => (below w, γ_of w)) U_Lᶜ
        (Uᶜ ×ˢ (Set.univ : Set (L_split ≃ₐ[F] L_split))) from fun w hw => ⟨hw, trivial⟩)
      (fun w₁ _ w₂ _ heq => ?_) hprod_fin
    have h1 : below w₁ = below w₂ := congrArg Prod.fst heq
    have h2 : γ_of w₁ = γ_of w₂ := congrArg Prod.snd heq
    apply Subtype.ext
    rw [hγ_of w₁, hγ_of w₂, h1, h2]
  -- Prove `∀ w ∈ U_L, ∀ s ∈ (W_L w).inertiaSubgroup L_split, ρ (Φ s.val) = 1`!
  have hρ_unram_L : ∀ w ∈ U_L, ∀ s ∈ (W_L w).inertiaSubgroup L_split, ρ (Φ s.val) = 1 := by
    intro w hw s hs
    let g_w : LB4.Aut F := g_lift (γ_of w)
    have hgw_w : g_w ∈ LB4.Weil p F := hg_lift_w (γ_of w)
    have hs_geom : s.val ∈ LB4.Geometric p L_split := LB4.inertia_geometric p (W_L w) s hs
    have hΦs_geom : Φ s.val ∈ LB4.Geometric p F := (hΦ_geom s.val).mp hs_geom
    have hΦs_w : Φ s.val ∈ LB4.Weil p F := LB4.geometric_in_weil hΦs_geom
    -- Conjugate `Φ s.val` by `g_w` to land in `(V (below w)).inertiaSubgroup F`!
    let c_el : LB4.Aut F := g_w * Φ s.val * g_w⁻¹
    have hc_dec : c_el ∈ (V (below w)).decompositionSubgroup F := by
      have hpres : ∀ x ∈ V (below w), c_el x ∈ V (below w) := by
        intro x hx
        have hmem_WL : e_alg.symm (g_w⁻¹ x) ∈ W_L w := by
          change g_w (e_alg (e_alg.symm (g_w⁻¹ x))) ∈ V (below w)
          rw [e_alg.apply_symm_apply]; simpa using hx
        have hs_mem := (s • (⟨e_alg.symm (g_w⁻¹ x), hmem_WL⟩ : W_L w)).property
        change g_w (e_alg (s.val (e_alg.symm (g_w⁻¹ x)))) ∈ V (below w) at hs_mem
        exact hs_mem
      -- `c_el⁻¹` also preserves `V (below w)` (same proof with `s⁻¹`).
      have hpres_inv : ∀ x ∈ V (below w), c_el⁻¹ x ∈ V (below w) := by
        intro x hx
        have hmem_WL : e_alg.symm (g_w⁻¹ x) ∈ W_L w := by
          change g_w (e_alg (e_alg.symm (g_w⁻¹ x))) ∈ V (below w)
          rw [e_alg.apply_symm_apply]; simpa using hx
        have hs_mem := (s⁻¹ • (⟨e_alg.symm (g_w⁻¹ x), hmem_WL⟩ : W_L w)).property
        change g_w (e_alg ((s⁻¹).val (e_alg.symm (g_w⁻¹ x)))) ∈ V (below w) at hs_mem
        have hinv_eq : c_el⁻¹ x = g_w (e_alg ((s⁻¹).val (e_alg.symm (g_w⁻¹ x)))) := by
          simp only [c_el, mul_inv_rev, inv_inv, Φ]; rfl
        rwa [hinv_eq]
      ext x
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      change c_el⁻¹ x ∈ V (below w) ↔ x ∈ V (below w)
      exact ⟨fun hx => by simpa using hpres (c_el⁻¹ x) hx, hpres_inv x⟩
    have hc_inert : (⟨c_el, hc_dec⟩ : LB4.D (V (below w))) ∈ (V (below w)).inertiaSubgroup F := by
      change MulSemiringAction.toRingAut (LB4.D (V (below w)))
        (IsLocalRing.ResidueField (V (below w))) ⟨c_el, hc_dec⟩ = 1
      apply RingEquiv.ext; intro r
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
      change IsLocalRing.residue (V (below w)) ((⟨c_el, hc_dec⟩ : LB4.D (V (below w))) • x) =
        IsLocalRing.residue (V (below w)) x
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        (V (below w)).valuation_lt_one_iff]
      change (V (below w)).valuation (c_el x.val - x.val) < 1
      have hmem_WL : e_alg.symm (g_w⁻¹ x.val) ∈ W_L w := by
        change g_w (e_alg (e_alg.symm (g_w⁻¹ x.val))) ∈ V (below w)
        rw [e_alg.apply_symm_apply]; simp [x.property]
      let y : W_L w := ⟨e_alg.symm (g_w⁻¹ x.val), hmem_WL⟩
      have hres_s : IsLocalRing.residue (W_L w) (s • y) = IsLocalRing.residue (W_L w) y :=
        DFunLike.congr_fun hs (IsLocalRing.residue (W_L w) y)
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, (W_L w).valuation_lt_one_iff] at hres_s
      have hdiff_eq : c_el x.val - x.val = g_w (e_alg ((s • y).val - y.val)) := by
        rw [map_sub, map_sub]
        change g_w (e_alg (s.val (e_alg.symm (g_w⁻¹ x.val)))) - x.val =
          g_w (e_alg (s.val (e_alg.symm (g_w⁻¹ x.val)))) - g_w (e_alg (e_alg.symm (g_w⁻¹ x.val)))
        rw [e_alg.apply_symm_apply]; simp
      rw [hdiff_eq]
      by_cases hd0 : (s • y).val - y.val = 0
      · rw [hd0, map_zero, map_zero, map_zero]; exact zero_lt_one
      · have hinv_not : ((s • y).val - y.val)⁻¹ ∉ W_L w := by
          intro hm
          have hle := ((W_L w).valuation_le_one_iff _).mpr hm
          rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hd0))] at hle
          exact not_lt_of_ge hle hres_s
        have hinv_notV : (g_w (e_alg ((s • y).val - y.val)))⁻¹ ∉ V (below w) := by
          intro hm; apply hinv_not
          change g_w (e_alg (((s • y).val - y.val)⁻¹)) ∈ V (below w)
          rwa [map_inv₀, map_inv₀]
        exact (V (below w)).mem_nonunits_iff.mp ((V (below w)).mem_nonunits_iff_or.mpr (Or.inr hinv_notV))
    have hρc1 : ρ c_el = 1 := (hw ⟨c_el, hc_dec⟩ hc_inert).2
    -- Use 1-cocycle equation: `ρ (g_w * Φ s * g_w⁻¹) = 1` + `τ (Φ s) = 1` implies `ρ (Φ s) = 1`!
    have hρ1 : ρ 1 = 1 := by
      have ho := LB4.geometric_in_weil (LB4.geom_one F p)
      have h := hρ_cc 1 ho 1 ho
      rw [one_mul, inv_one, map_one] at h
      have hact1 : (Matrix.of fun i j => (ρ 1).val.val ((1 : Equiv.Perm (Fin n)) i) ((1 : Equiv.Perm (Fin n)) j)) =
          (ρ 1).val.val := by ext i j; simp
      rw [hact1] at h
      have hmul := congrArg (fun M => (ρ 1).val.inv * M) h
      rw [← Matrix.mul_assoc, (ρ 1).val.inv_val, Matrix.one_mul] at hmul
      exact Subtype.ext (Units.ext hmul.symm)
    have hτs1 : τ (Φ s.val) = 1 := (hστ (Φ s.val)).mp (hΦ_fix s.val)
    have h1 := hρ_cc (g_w * Φ s.val) (LB4.weil_mul hgw_w hΦs_w) g_w⁻¹ (LB4.weil_inv hgw_w)
    have h2 := hρ_cc g_w hgw_w (Φ s.val) hΦs_w
    have h3 := hρ_cc g_w hgw_w g_w⁻¹ (LB4.weil_inv hgw_w)
    rw [mul_inv_cancel, hρ1] at h3
    have hτ_eq : τ (g_w * Φ s.val)⁻¹ = τ g_w⁻¹ := by
      rw [mul_inv_rev, map_mul, map_inv, hτs1, inv_one, one_mul]
    rw [h2, hτ_eq] at h1
    change (ρ c_el).val.val = _ at h1
    rw [hρc1, Subgroup.coe_one, Units.val_one] at h1
    have h4 : (Matrix.of fun i j => (ρ g_w⁻¹).val.val (τ g_w⁻¹ i) (τ g_w⁻¹ j)) = (ρ g_w).val.inv := by
      have h3' : (ρ g_w).val.val * (Matrix.of fun i j => (ρ g_w⁻¹).val.val (τ g_w⁻¹ i) (τ g_w⁻¹ j)) = 1 := h3.symm
      have hm := congrArg (fun M => (ρ g_w).val.inv * M) h3'
      rw [← Matrix.mul_assoc, (ρ g_w).val.inv_val, Matrix.one_mul, Matrix.mul_one] at hm
      exact hm
    rw [h4] at h1
    have h5 := congrArg (fun M => (ρ g_w).val.inv * M * (ρ g_w).val.val) h1
    rw [Matrix.mul_one, (ρ g_w).val.inv_val, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (ρ g_w).val.inv_val, Matrix.one_mul, Matrix.mul_assoc, (ρ g_w).val.inv_val, Matrix.mul_one] at h5
    apply Subtype.ext; apply Units.ext
    ext i j
    have hij := congrArg (fun M : Mat n k => M (τ g_w i) (τ g_w j)) h5.symm
    simp only [Matrix.of_apply, map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
      Matrix.one_apply, (τ g_w).injective.eq_iff] at hij
    exact hij
  -- Step 2: Apply `weil_char_pow_eq_deg` on `L_split` to each `detBlock hL₀ i₀ ∘ ρ ∘ Φ`!
  obtain ⟨b_L, degW_L, hbL_pos, hdegL_mul, hdegL_geom, hdegL_frob, hdegL_inv_eq, hdegL_fwd_eq⟩ :=
    weil_degree_data_from_gen p L_split
  have hdeg_ratio : ∀ h ∈ LB4.Weil p L_split, (b_deg : ℤ) * degW (Φ h) = (b_L : ℤ) * degW_L h := by
    intro h hh
    rcases hh with ⟨i, hi | hi⟩
    · have hΦi : LB4.Forward p (Φ h) i := by
        intro x hx; obtain ⟨y, rfl⟩ := e_alg.surjective x
        change e_alg (h (e_alg.symm (e_alg y))) = (e_alg y) ^ (p ^ i)
        rw [e_alg.symm_apply_apply, hi y ((hΦ_const y).mp hx), map_pow]
      rw [hdeg_fwd_eq (Φ h) i hΦi, hdegL_fwd_eq h i hi]
    · have hΦi : LB4.Forward p (Φ h)⁻¹ i := by
        intro x hx; obtain ⟨y, rfl⟩ := e_alg.surjective x
        have h1 : (Φ h)⁻¹ (e_alg y) = e_alg (h⁻¹ y) := by
          change (Φ h⁻¹) (e_alg y) = _; simp [Φ]
        rw [h1, hi y ((hΦ_const y).mp hx), map_pow]
      rw [hdeg_inv_eq (Φ h) i hΦi, hdegL_inv_eq h i hi]
  have hρ_mul_ker : ∀ g₁ ∈ LB4.Weil p F, σ g₁ = 1 → ∀ g₂ ∈ LB4.Weil p F,
      ρ (g₁ * g₂) = ρ g₁ * ρ g₂ := by
    intro g₁ hg₁ hσ₁ g₂ hg₂
    have hτ₁ : τ g₁⁻¹ = 1 := by rw [map_inv, (hστ g₁).mp hσ₁, inv_one]
    apply Subtype.ext; apply Units.ext
    change (ρ (g₁ * g₂)).val.val = (ρ g₁).val.val * (ρ g₂).val.val
    rw [hρ_cc g₁ hg₁ g₂ hg₂, hτ₁]
    rfl
  have hdet_pow_single : ∀ i₀ : Fin n, ∃ (N_i : ℕ) (z_i : kˣ), 0 < N_i ∧
      ∀ h ∈ LB4.Weil p L_split, (detBlock hL₀ i₀ (ρ (Φ h))) ^ N_i = z_i ^ degW_L h := by
    intro i₀
    refine weil_char_pow_eq_deg p l L_split k hpl W_L hWL_above U_L hUL_fin
      (fun h => detBlock hL₀ i₀ (ρ (Φ h))) ?_ ?_ ?_ b_L degW_L hbL_pos hdegL_mul hdegL_geom
      (fun w a ha => hdegL_frob w (W_L w) (hWL_above w) a ha)
    · intro h₁ hh₁ h₂ hh₂
      rw [map_mul, hρ_mul_ker (Φ h₁) ((hΦ_weil h₁).mp hh₁) (hΦ_fix h₁) (Φ h₂) ((hΦ_weil h₂).mp hh₂),
        map_mul]
    · exact detBlock_continuousOn hL₀ i₀ (fun i j =>
        (hρ_cont i j).comp hΦ_cont.continuousOn (fun h hh => (hΦ_geom h).mp hh))
    · intro w hw s hs
      rw [hρ_unram_L w hw s hs, map_one]
  choose N_i z_i hN_pos hN_eq using hdet_pow_single
  let N_prod : ℕ := ∏ i₀ : Fin n, N_i i₀
  have hNp_pos : 0 < N_prod := Finset.prod_pos fun i₀ _ => hN_pos i₀
  let N_all : ℕ := b_L * N_prod
  have hNall_pos : 0 < N_all := Nat.mul_pos hbL_pos hNp_pos
  let ζ : Fin n → kˣ := fun i₀ => (z_i i₀ ^ b_deg) ^ (N_prod / N_i i₀)
  have hζ_eq : ∀ (i₀ : Fin n) (g : LB4.Aut F), g ∈ LB4.Weil p F → σ g = 1 →
      (detBlock hL₀ i₀ (ρ g)) ^ N_all = (ζ i₀) ^ degW g := by
    intro i₀ g hg hσg
    obtain ⟨h, rfl⟩ := hΦ_surj g hσg
    have hh : h ∈ LB4.Weil p L_split := (hΦ_weil h).mpr hg
    have hdvd : N_i i₀ ∣ N_prod := Finset.dvd_prod_of_mem N_i (Finset.mem_univ i₀)
    have hN_fac : N_all = N_i i₀ * (b_L * (N_prod / N_i i₀)) := by
      calc N_all = b_L * (N_i i₀ * (N_prod / N_i i₀)) := by rw [Nat.mul_div_cancel' hdvd]
        _ = N_i i₀ * (b_L * (N_prod / N_i i₀)) := by ring
    rw [hN_fac, pow_mul, hN_eq i₀ h hh, ← zpow_natCast, ← zpow_mul]
    simp only [ζ, ← zpow_natCast, ← zpow_mul]
    congr 1
    have hr := hdeg_ratio h hh
    calc degW_L h * (↑(b_L * (N_prod / N_i i₀)) : ℤ)
        = (↑(N_prod / N_i i₀) : ℤ) * ((b_L : ℤ) * degW_L h) := by push_cast; ring
      _ = (↑(N_prod / N_i i₀) : ℤ) * ((b_deg : ℤ) * degW (Φ h)) := by rw [hr]
      _ = (b_deg : ℤ) * (↑(N_prod / N_i i₀) : ℤ) * degW (Φ h) := by ring
  -- Step 3: Build the `ℤ`-linear Galois action `actX : Aut F → (X r →ₗ[ℤ] X r)` on characters
  -- and prove it permutes `{d.2 | d ∈ D₀}`, hence preserves `blockSet u D₀` and `detBlock`.
  choose e_w he_w using fun l : Fin r => hw_span (Pi.single l 1)
  let actX (g : LB4.Aut F) : X r →ₗ[ℤ] X r :=
    { toFun := fun x l => ∑ i : Fin n, e_w l i * pair (w (σ g⁻¹ i)) x
      map_add' := fun x y => by
        funext l; simp only [Pi.add_apply, pair, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, pair, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hactX_u : ∀ (g : LB4.Aut F) (i : Fin n), actX g (u i) = u (τ g i) := by
    intro g i
    funext l
    change ∑ m : Fin n, e_w l m * pair (w (σ g⁻¹ m)) (u i) = u (τ g i) l
    have hstep : ∀ m : Fin n, pair (w (σ g⁻¹ m)) (u i) = pair (w m) (u (τ g i)) := by
      intro m
      have h := hpair_inv g⁻¹ m (τ g i)
      simpa only [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h
    simp_rw [hstep, pair, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin r, (∑ m : Fin n, e_w l m * (w m j * u (τ g i) j)) =
        (Pi.single l (1 : ℤ) : X r) j * u (τ g i) j := by
      intro j
      rw [he_w l j, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hinner]
    rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hjl; simp [hjl]
    · intro hnot; exact (hnot (Finset.mem_univ l)).elim
  have hactX_mul : ∀ (g₁ g₂ : LB4.Aut F) (x : X r), actX (g₁ * g₂) x = actX g₁ (actX g₂ x) := by
    intro g₁ g₂ x
    obtain ⟨c, hc⟩ := hL₀.2.2.2.1 x
    have hx_eq : x = ∑ i : Fin n, c i • u i := by
      funext j; rw [hc j, Finset.sum_apply]; rfl
    rw [hx_eq, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, map_smul, hactX_u, hactX_u, hactX_u, map_mul]; rfl
  have hactX_one : ∀ x : X r, actX 1 x = x := by
    intro x
    obtain ⟨c, hc⟩ := hL₀.2.2.2.1 x
    have hx_eq : x = ∑ i : Fin n, c i • u i := by
      funext j; rw [hc j, Finset.sum_apply]; rfl
    rw [hx_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hactX_u, map_one]; rfl
  have hactX_inv : ∀ (g : LB4.Aut F) (x : X r), actX g⁻¹ (actX g x) = x := fun g x => by
    rw [← hactX_mul, inv_mul_cancel, hactX_one]
  let actXD (g : LB4.Aut F) : X r →ₗ[ℤ] X r :=
    { toFun := fun y l => pair (actX g (Pi.single l 1)) y
      map_add' := fun y₁ y₂ => by
        funext l; simp only [Pi.add_apply, pair, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        funext l; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, pair, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hactXD_adj : ∀ (g : LB4.Aut F) (x y : X r), pair (actX g x) y = pair x (actXD g y) := by
    intro g x y
    have hx : x = ∑ l : Fin r, x l • (Pi.single l (1 : ℤ) : X r) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    conv_lhs => rw [hx, map_sum]
    have hpair_sum : ∀ (S : Finset (Fin r)),
        pair (∑ l ∈ S, actX g (x l • (Pi.single l (1 : ℤ) : X r))) y =
        ∑ l ∈ S, x l * pair (actX g (Pi.single l 1)) y := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [pair]
      | @insert l S' hl ih =>
        rw [Finset.sum_insert hl, Finset.sum_insert hl, ← ih, map_smul]
        unfold pair
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc]
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    exact hpair_sum Finset.univ
  have hactX_pair : ∀ (g : LB4.Aut F) (x y : X r), pair (actX g x) (actXD g⁻¹ y) = pair x y := by
    intro g x y
    rw [← hactXD_adj g⁻¹ (actX g x) y, hactX_inv]
  let actT (g : LB4.Aut F) (t : Fin r → kˣ) : Fin r → kˣ :=
    fun l => ev t (actX g (Pi.single l 1))
  have hev_actT : ∀ (g : LB4.Aut F) (t : Fin r → kˣ) (x : X r),
      ev (actT g t) x = ev t (actX g x) := by
    intro g t x
    have hx : x = ∑ l : Fin r, x l • (Pi.single l (1 : ℤ) : X r) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    conv_rhs => rw [hx, map_sum]
    have hprod_ev : ∀ (S : Finset (Fin r)),
        (∏ l ∈ S, ev t (actX g (Pi.single l 1)) ^ x l) =
          ev t (∑ l ∈ S, actX g (x l • (Pi.single l (1 : ℤ) : X r))) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [ev]
      | @insert l S' hl ih =>
        rw [Finset.prod_insert hl, Finset.sum_insert hl, ih, map_smul]
        unfold ev
        rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zpow_add, ← zpow_mul, mul_comm (x l)]
    exact hprod_ev Finset.univ
  have hactX_roots : ∀ (g : LB4.Aut F) (d : X r × X r), d ∈ D₀ →
      ∃ d' ∈ D₀, d'.2 = actX g d.2 := by
    intro g d hd
    have hd_swap : (d.2, d.1) ∈ D₀.image Prod.swap := Finset.mem_image.mpr ⟨d, hd, rfl⟩
    obtain ⟨⟨hd2_ne, A, hA_ne, hA_wt, hA_lie⟩, hpair2, w_el, hw_mem, hw_conj⟩ :=
      (hL₀.2.2.2.2.2.2 d.2 d.1).mp hd_swap
    let a' : X r := actX g d.2
    let b' : X r := actXD g⁻¹ d.1
    have hmem_swap : (a', b') ∈ D₀.image Prod.swap := by
      rw [hL₀.2.2.2.2.2.2 a' b']
      refine ⟨⟨fun h0 => hd2_ne (by dsimp only [a'] at h0; rw [← hactX_inv g d.2, h0, map_zero]),
        Matrix.of fun i j => A (τ g⁻¹ i) (τ g⁻¹ j), ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro h0
        apply hA_ne; ext i j
        have := congrArg (fun M : Mat n k => M (τ g i) (τ g j)) h0
        simpa [map_inv] using this
      · intro i j hij
        have h1 : u (τ g⁻¹ i) - u (τ g⁻¹ j) = d.2 := hA_wt _ _ hij
        have h2 := congrArg (actX g) h1
        rw [map_sub, hactX_u, hactX_u] at h2
        simpa [map_inv, a'] using h2
      · intro f hf
        let ren : Bool × Fin n × Fin n → Bool × Fin n × Fin n :=
          fun z => (z.1, τ g⁻¹ z.2.1, τ g⁻¹ z.2.2)
        let f_g := MvPolynomial.rename ren f
        have hfg_van : ∀ x ∈ L₀, MvPolynomial.eval (cd x.val x.inv) f_g = 0 := by
          intro x hx
          obtain ⟨y, hy, hyv⟩ := hL₀_act g x hx
          have hy_inv : y.inv = Matrix.of fun i j => x.inv (τ g⁻¹ i) (τ g⁻¹ j) := by
            have h1 : y.val * Matrix.of (fun i j => x.inv (τ g⁻¹ i) (τ g⁻¹ j)) = 1 := by
              rw [hyv]; ext i j
              rw [Matrix.mul_apply, Matrix.one_apply]
              simp only [Matrix.of_apply]
              have heq : (∑ l : Fin n, x.val (τ g⁻¹ i) (τ g⁻¹ l) * x.inv (τ g⁻¹ l) (τ g⁻¹ j)) =
                  (x.val * x.inv) (τ g⁻¹ i) (τ g⁻¹ j) := by
                rw [Matrix.mul_apply]
                exact Fintype.sum_equiv (τ g⁻¹) _ _ (fun _ => rfl)
              rw [heq, x.val_inv, Matrix.one_apply]
              simp only [(τ g⁻¹).injective.eq_iff]
            exact y.isUnit.mul_left_cancel (y.val_inv.trans h1.symm)
          have hev_eq : MvPolynomial.eval (cd x.val x.inv) f_g =
              MvPolynomial.eval (cd y.val y.inv) f := by
            rw [MvPolynomial.eval_rename]
            congr 2; funext z
            rcases z with ⟨b, i, j⟩
            cases b
            · simp only [Function.comp_apply, cd, ren, Bool.false_eq_true, ↓reduceIte, hy_inv, Matrix.of_apply]
            · simp only [Function.comp_apply, cd, ren, ↓reduceIte, hyv, Matrix.of_apply]
          rw [hev_eq]; exact hf y hy
        have hlie := hA_lie f_g hfg_van
        rw [← hlie]; congr 1
        dsimp only [f_g]
        rw [MvPolynomial.eval₂_rename]
        congr 2; funext z
        rcases z with ⟨b, i, j⟩
        cases b <;> simp [cd, ren, Matrix.one_apply]
      · exact (hactX_pair g d.2 d.1).trans hpair2
      · obtain ⟨w', hw'_mem, hw'_val⟩ := hL₀_act g w_el hw_mem
        have hw'_inv : w'.inv = Matrix.of fun i j => w_el.inv (τ g⁻¹ i) (τ g⁻¹ j) := by
          have h1 : w'.val * Matrix.of (fun i j => w_el.inv (τ g⁻¹ i) (τ g⁻¹ j)) = 1 := by
            rw [hw'_val]; ext i j
            rw [Matrix.mul_apply, Matrix.one_apply]
            simp only [Matrix.of_apply]
            have heq : (∑ l : Fin n, w_el.val (τ g⁻¹ i) (τ g⁻¹ l) * w_el.inv (τ g⁻¹ l) (τ g⁻¹ j)) =
                (w_el.val * w_el.inv) (τ g⁻¹ i) (τ g⁻¹ j) := by
              rw [Matrix.mul_apply]
              exact Fintype.sum_equiv (τ g⁻¹) _ _ (fun _ => rfl)
            rw [heq, w_el.val_inv, Matrix.one_apply]
            simp only [(τ g⁻¹).injective.eq_iff]
          exact w'.isUnit.mul_left_cancel (w'.val_inv.trans h1.symm)
        refine ⟨w', hw'_mem, fun t => ?_⟩
        ext i j
        have hmul_eq : (w'.val * T u t * w'.inv) i j =
            (w_el.val * T u (actT g t) * w_el.inv) (τ g⁻¹ i) (τ g⁻¹ j) := by
          rw [hw'_val, hw'_inv, Matrix.mul_apply, Matrix.mul_apply]
          refine Fintype.sum_equiv (τ g⁻¹) _ _ fun l => ?_
          rw [Matrix.mul_apply, Matrix.mul_apply]
          congr 1
          refine Fintype.sum_equiv (τ g⁻¹) _ _ fun m => ?_
          congr 1
          simp only [T, Matrix.diagonal_apply, (τ g⁻¹).injective.eq_iff]
          split_ifs with hm
          · subst hm; rw [hev_actT, hactX_u, map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          · rfl
        rw [hmul_eq, hw_conj (actT g t)]
        simp only [T, Matrix.diagonal_apply, (τ g⁻¹).injective.eq_iff]
        split_ifs with hij
        · subst hij
          congr 1
          have hdiv : ∀ (s : Fin r → kˣ) (c : kˣ) (v_b x : X r),
              ev (fun l => s l / c ^ v_b l) x = ev s x / c ^ pair x v_b := by
            intro s c v_b x
            unfold ev pair
            have hdiv_prod : (∏ l : Fin r, (s l / c ^ v_b l) ^ x l) =
                (∏ l : Fin r, s l ^ x l) / ∏ l : Fin r, (c ^ v_b l) ^ x l := by
              simp_rw [div_zpow, Finset.prod_div_distrib]
            rw [hdiv_prod]; congr 1
            have hpow_sum : ∀ (S_l : Finset (Fin r)),
                (∏ l ∈ S_l, (c ^ v_b l) ^ x l) = c ^ ∑ l ∈ S_l, x l * v_b l := by
              intro S_l; induction S_l using Finset.induction_on with
              | empty => simp
              | @insert l S' hl ih =>
                rw [Finset.prod_insert hl, Finset.sum_insert hl, ih, ← zpow_mul, ← zpow_add, mul_comm (v_b l)]
            exact hpow_sum Finset.univ
          rw [hdiv, hdiv, hev_actT, hev_actT, hactX_u, map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          congr 2
          have h1 := hactXD_adj g⁻¹ (u i) d.1
          rw [hactX_u] at h1
          simpa only [map_inv, Equiv.Perm.inv_def] using h1
        · rfl
    rcases Finset.mem_image.mp hmem_swap with ⟨d', hd', hd'_eq⟩
    exact ⟨d', hd', congrArg Prod.fst hd'_eq⟩
  -- Deduce `τ g` preserves `blockRel u D₀`, `blockSet u D₀`, `blockSum u D₀`, and shifts `detBlock`.
  have hblockRel_act : ∀ (g : LB4.Aut F) (i j : Fin n),
      blockRel u D₀ i j → blockRel u D₀ (τ g i) (τ g j) := by
    intro g i j hrel e he
    rw [← hactX_u g i, ← hactX_u g j, hactXD_adj, hactXD_adj]
    refine hrel (actXD g e) fun d hd => ?_
    rw [← hactXD_adj]
    obtain ⟨d', hd', hd'2⟩ := hactX_roots g d hd
    rw [← hd'2]
    exact he d' hd'
  have hblockRel_iff : ∀ (g : LB4.Aut F) (i j : Fin n),
      blockRel u D₀ (τ g i) (τ g j) ↔ blockRel u D₀ i j := fun g i j =>
    ⟨fun h => by simpa [map_inv] using hblockRel_act g⁻¹ (τ g i) (τ g j) h, hblockRel_act g i j⟩
  have hactX_blockSum : ∀ (g : LB4.Aut F) (i₀ : Fin n),
      actX g (blockSum u D₀ i₀) = blockSum u D₀ (τ g i₀) := by
    intro g i₀
    unfold blockSum
    rw [map_sum]
    refine Finset.sum_bij (fun i _ => τ g i)
      (fun i hi => by
        simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hblockRel_act g i₀ i hi)
      (fun _ _ _ _ h => (τ g).injective h)
      (fun j hj => ⟨τ g⁻¹ j, by
        simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have := hblockRel_act g⁻¹ (τ g i₀) j hj
        simpa [map_inv] using this, by simp [map_inv]⟩)
      (fun i _ => hactX_u g i)
  have hdetBlock_act : ∀ (g : LB4.Aut F) (x y : L₀),
      y.val.val = Matrix.of (fun i j => x.val.val (τ g⁻¹ i) (τ g⁻¹ j)) →
      ∀ i₀ : Fin n, detBlock hL₀ i₀ y = detBlock hL₀ (τ g⁻¹ i₀) x := by
    intro g x y hy i₀
    apply Units.ext
    rw [detBlock_val, detBlock_val]
    let e_blk : blockSet u D₀ i₀ ≃ blockSet u D₀ (τ g⁻¹ i₀) :=
      { toFun := fun a => ⟨τ g⁻¹ a.val, by
          have ha := (Finset.mem_filter.mp a.property).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblockRel_act g⁻¹ i₀ a.val ha⟩⟩
        invFun := fun b => ⟨τ g b.val, by
          have hb := (Finset.mem_filter.mp b.property).2
          have := hblockRel_act g (τ g⁻¹ i₀) b.val hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [map_inv] using this⟩⟩
        left_inv := fun a => Subtype.ext (by simp [map_inv])
        right_inv := fun b => Subtype.ext (by simp [map_inv]) }
    have hsub : Matrix.submatrix y.val.val (fun a : blockSet u D₀ i₀ => a.val) (fun a => a.val) =
        Matrix.reindex e_blk.symm e_blk.symm
          (Matrix.submatrix x.val.val (fun b : blockSet u D₀ (τ g⁻¹ i₀) => b.val) (fun b => b.val)) := by
      ext a₁ a₂
      change y.val.val a₁.val a₂.val = x.val.val (e_blk a₁).val (e_blk a₂).val
      rw [hy]; rfl
    rw [hsub, Matrix.det_reindex_self]
  -- Step 4: Pick `g₀ ∈ Weil p F ∩ σ.ker` with `degW g₀ > 0`, verify `Γ`-invariance of `detBlock (ρ g₀) ^ N_all`,
  -- extract central torus element `t₁` via `exists_central_torus_pow_detBlock`, average over `Gal(L_split/F)`,
  -- saturate `K_sat`, and pull back roots on a free `ℤ`-basis of `X r ⧸ K_sat`!
  obtain ⟨v₀_g⟩ := LB4Liuxiv.nonempty_place hglob_F
  let v₀ : LB4.Place F := LB4.placeMap hglob_F v₀_g
  obtain ⟨γ₀, hγ₀, _⟩ := (LB4.frob_at (p := p) v₀ (V v₀) (hV v₀)).1
  have hγ₀_info := hdeg_frob_all v₀ (V v₀) (hV v₀) γ₀ hγ₀
  let m_σ : ℕ := orderOf (σ γ₀.val)
  have hmσ_pos : 0 < m_σ := orderOf_pos (σ γ₀.val)
  let g₀ : LB4.Aut F := γ₀.val ^ m_σ
  have hg₀_w : g₀ ∈ LB4.Weil p F := by
    have hpow_w : ∀ q : ℕ, γ₀.val ^ q ∈ LB4.Weil p F := by
      intro q; induction q with
      | zero => rw [pow_zero]; exact LB4.geometric_in_weil (LB4.geom_one F p)
      | succ q ih => rw [pow_succ]; exact LB4.weil_mul ih hγ₀_info.1
    exact hpow_w m_σ
  have hg₀_ker : σ g₀ = 1 := by simp [g₀, m_σ, pow_orderOf_eq_one]
  have hdeg_g₀ : degW g₀ = (m_σ : ℤ) * degW γ₀.val := by
    have hpow_d : ∀ q : ℕ, degW (γ₀.val ^ q) = (q : ℤ) * degW γ₀.val := by
      intro q; induction q with
      | zero => rw [pow_zero, hdeg_geom 1 (LB4.geom_one F p)]; simp
      | succ q ih =>
        have hqw : γ₀.val ^ q ∈ LB4.Weil p F := by
          clear ih; induction q with
          | zero => rw [pow_zero]; exact LB4.geometric_in_weil (LB4.geom_one F p)
          | succ q' ih' => rw [pow_succ]; exact LB4.weil_mul ih' hγ₀_info.1
        rw [pow_succ, hdeg_mul _ hqw _ hγ₀_info.1, ih]; push_cast; ring
    exact hpow_d m_σ
  have hd₀_pos_int : 0 < degW g₀ := by
    rw [hdeg_g₀]; exact mul_pos (by exact_mod_cast hmσ_pos) hγ₀_info.2.1
  let d₀ : ℕ := (degW g₀).toNat
  have hd₀_pos : 0 < d₀ := by omega
  have hd₀_eq : (d₀ : ℤ) = degW g₀ := Int.toNat_of_nonneg hd₀_pos_int.le
  -- `Γ`-invariance of `(detBlock i₀ (ρ g₀)) ^ N_all`!
  have hdet_g₀_inv : ∀ (g : LB4.Aut F) (i₀ : Fin n),
      (detBlock hL₀ (τ g i₀) (ρ g₀)) ^ N_all = (detBlock hL₀ i₀ (ρ g₀)) ^ N_all := by
    intro g i₀
    let w : LB4.Aut F := g_lift (g⁻¹.restrictNormal L_split)
    have hw_w : w ∈ LB4.Weil p F := hg_lift_w _
    have hw_σ : σ w = σ g⁻¹ := by
      have h1 : (w * g) ∈ L_split.fixingSubgroup := by
        rw [← L_split.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul]
        change w.restrictNormal L_split * g.restrictNormal L_split = 1
        rw [hg_lift_res]
        change (AlgEquiv.restrictNormalHom L_split) g⁻¹ * (AlgEquiv.restrictNormalHom L_split) g = 1
        rw [← map_mul, inv_mul_cancel, map_one]
      have h2 := (hL_fix (w * g)).mp h1
      rw [map_mul] at h2
      rw [map_inv]
      exact eq_inv_of_mul_eq_one_left h2
    have hw_τ : τ w⁻¹ = τ g := by
      have h1 : σ (w * g) = 1 := by rw [map_mul, hw_σ, map_inv, inv_mul_cancel]
      have h2 := (hστ (w * g)).mp h1
      rw [map_mul] at h2
      rw [map_inv]
      exact (eq_inv_of_mul_eq_one_right h2).symm
    let gw : LB4.Aut F := w * g₀ * w⁻¹
    have hgw_w : gw ∈ LB4.Weil p F :=
      LB4.weil_mul (LB4.weil_mul hw_w hg₀_w) (LB4.weil_inv hw_w)
    have hgw_ker : σ gw = 1 := by simp [gw, hg₀_ker]
    have hdeg_gw : degW gw = degW g₀ := by
      have hdeg_inv : degW w⁻¹ = -degW w := by
        have h := hdeg_mul w hw_w w⁻¹ (LB4.weil_inv hw_w)
        rw [mul_inv_cancel, hdeg_geom 1 (LB4.geom_one F p)] at h
        linarith
      rw [hdeg_mul _ (LB4.weil_mul hw_w hg₀_w) _ (LB4.weil_inv hw_w),
        hdeg_mul _ hw_w _ hg₀_w, hdeg_inv]
      ring
    have hρ1 : ρ 1 = 1 := by
      have ho := LB4.geometric_in_weil (LB4.geom_one F p)
      have h := hρ_cc 1 ho 1 ho
      rw [one_mul, inv_one, map_one] at h
      have hact1 : (Matrix.of fun i j => (ρ 1).val.val ((1 : Equiv.Perm (Fin n)) i) ((1 : Equiv.Perm (Fin n)) j)) =
          (ρ 1).val.val := by ext i j; simp
      rw [hact1] at h
      have hmul := congrArg (fun M => (ρ 1).val.inv * M) h
      rw [← Matrix.mul_assoc, (ρ 1).val.inv_val, Matrix.one_mul] at hmul
      exact Subtype.ext (Units.ext hmul.symm)
    obtain ⟨y_u, hy_mem, hy_val⟩ := hL₀_act w (ρ g₀).val (ρ g₀).property
    let y : L₀ := ⟨y_u, hy_mem⟩
    have hρ_gw_eq : ρ gw = ρ w * y * (ρ w)⁻¹ := by
      have h1 := hρ_cc (w * g₀) (LB4.weil_mul hw_w hg₀_w) w⁻¹ (LB4.weil_inv hw_w)
      have h2 := hρ_cc w hw_w g₀ hg₀_w
      have h3 := hρ_cc w hw_w w⁻¹ (LB4.weil_inv hw_w)
      rw [mul_inv_cancel, hρ1] at h3
      have hτ_wg : τ (w * g₀)⁻¹ = τ w⁻¹ := by
        rw [mul_inv_rev, map_mul, map_inv, (hστ g₀).mp hg₀_ker, inv_one, one_mul]
      have h4 : (Matrix.of fun i j => (ρ w⁻¹).val.val (τ w⁻¹ i) (τ w⁻¹ j)) = (ρ w).val.inv := by
        have h3' : (ρ w).val.val * (Matrix.of fun i j => (ρ w⁻¹).val.val (τ w⁻¹ i) (τ w⁻¹ j)) = 1 := h3.symm
        have hm := congrArg (fun M => (ρ w).val.inv * M) h3'
        rw [← Matrix.mul_assoc, (ρ w).val.inv_val, Matrix.one_mul, Matrix.mul_one] at hm
        exact hm
      apply Subtype.ext; apply Units.ext
      change (ρ gw).val.val = (ρ w).val.val * y.val.val * (ρ w).val.inv
      rw [h1, h2, hτ_wg, h4, hy_val]
    have hdet_gw : detBlock hL₀ i₀ (ρ gw) = detBlock hL₀ (τ g i₀) (ρ g₀) := by
      rw [hρ_gw_eq, map_mul, map_mul, map_inv, mul_comm (detBlock hL₀ i₀ (ρ w)),
        mul_assoc, mul_inv_cancel, mul_one, hdetBlock_act w (ρ g₀) y hy_val i₀, hw_τ]
    rw [← hdet_gw, hζ_eq i₀ gw hgw_w hgw_ker, hdeg_gw, ← hζ_eq i₀ g₀ hg₀_w hg₀_ker]
  -- Extract central torus `t₁` matching `(detBlock i₀ (ρ g₀)) ^ m_a` via `exists_central_torus_pow_detBlock`!
  obtain ⟨m_a, t₁, hma_pos, ht₁_cent, ht₁_det⟩ := exists_central_torus_pow_detBlock hL₀ (ρ g₀)
  -- Average `t₁` over `L_split ≃ₐ[F] L_split`!
  let _ := Fintype.ofFinite (L_split ≃ₐ[F] L_split)
  let D_gal : ℕ := Fintype.card (L_split ≃ₐ[F] L_split)
  have hDgal_pos : 0 < D_gal := Fintype.card_pos_iff.mpr ⟨1⟩
  let t_avg : Fin r → kˣ := fun l => ∏ γ : L_split ≃ₐ[F] L_split, actT (g_lift γ) t₁ l
  have hev_tavg : ∀ x : X r, ev t_avg x = ∏ γ : L_split ≃ₐ[F] L_split, ev t₁ (actX (g_lift γ) x) := by
    intro x
    simp only [ev, t_avg]
    have hzp : ∀ l : Fin r, (∏ γ : L_split ≃ₐ[F] L_split, actT (g_lift γ) t₁ l) ^ x l =
        ∏ γ : L_split ≃ₐ[F] L_split, (actT (g_lift γ) t₁ l) ^ x l := fun l => (Finset.prod_zpow _ _ _).symm
    simp_rw [hzp]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun γ _ => hev_actT (g_lift γ) t₁ x
  have htavg_cent : ∀ d ∈ D₀, ev t_avg d.2 = 1 := by
    intro d hd
    rw [hev_tavg]
    refine Finset.prod_eq_one fun γ _ => ?_
    obtain ⟨d', hd', hd'2⟩ := hactX_roots (g_lift γ) d hd
    rw [← hd'2]; exact ht₁_cent d' hd'
  have hactX_of_same_res : ∀ (g₁ g₂ : LB4.Aut F),
      g₁.restrictNormal L_split = g₂.restrictNormal L_split → ∀ x : X r, actX g₁ x = actX g₂ x := by
    intro g₁ g₂ hres x
    have hker : g₁⁻¹ * g₂ ∈ L_split.fixingSubgroup := by
      rw [← L_split.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv]
      change (g₁.restrictNormal L_split)⁻¹ * g₂.restrictNormal L_split = 1
      rw [hres, inv_mul_cancel]
    have hτ1 : τ (g₁⁻¹ * g₂) = 1 := (hστ _).mp ((hL_fix _).mp hker)
    have hτeq : τ g₁ = τ g₂ := by
      rw [map_mul, map_inv] at hτ1; exact inv_mul_eq_one.mp hτ1
    obtain ⟨c, hc⟩ := hL₀.2.2.2.1 x
    have hx_eq : x = ∑ i : Fin n, c i • u i := by
      funext j; rw [hc j, Finset.sum_apply]; rfl
    rw [hx_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, hactX_u, hactX_u, hτeq]
  have htavg_inv : ∀ (g : LB4.Aut F) (x : X r), ev t_avg (actX g x) = ev t_avg x := by
    intro g x
    rw [hev_tavg, hev_tavg]
    let γ_g : L_split ≃ₐ[F] L_split := g.restrictNormal L_split
    refine Finset.prod_bij (fun γ _ => γ * γ_g) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => mul_right_cancel h)
      (fun γ _ => ⟨γ * γ_g⁻¹, Finset.mem_univ _, by simp⟩)
      (fun γ _ => ?_)
    rw [← hactX_mul]
    congr 1
    apply hactX_of_same_res
    change (AlgEquiv.restrictNormalHom L_split) (g_lift γ * g) = (g_lift (γ * γ_g)).restrictNormal L_split
    rw [map_mul]
    change (g_lift γ).restrictNormal L_split * g.restrictNormal L_split = (g_lift (γ * γ_g)).restrictNormal L_split
    rw [hg_lift_res, hg_lift_res]
  have htavg_block : ∀ i₀ : Fin n,
      (ev t_avg (blockSum u D₀ i₀)) ^ N_all = (ζ i₀) ^ (d₀ * m_a * D_gal) := by
    intro i₀
    rw [hev_tavg, ← Finset.prod_pow]
    have hterm : ∀ γ : L_split ≃ₐ[F] L_split,
        (ev t₁ (actX (g_lift γ) (blockSum u D₀ i₀))) ^ N_all = (ζ i₀) ^ (d₀ * m_a) := by
      intro γ
      rw [hactX_blockSum, ht₁_det, ← pow_mul, mul_comm m_a N_all, pow_mul,
        hdet_g₀_inv (g_lift γ) i₀, hζ_eq i₀ g₀ hg₀_w hg₀_ker, ← hd₀_eq, zpow_natCast, ← pow_mul]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, ← pow_mul]
    rfl
  -- Step 5: Saturate `K_raw`, form the free torsion-free quotient `Q = X r ⧸ K_sat`,
  -- extract `M_tot`-th roots on a `ℤ`-basis of `Q`, and build `c₀` and `η`!
  let K_raw : Submodule ℤ (X r) :=
    Submodule.span ℤ (({x : X r | ∃ d ∈ D₀, x = d.2}) ∪
      {x : X r | ∃ (g : LB4.Aut F) (i : Fin n), x = u (τ g i) - u i})
  let K_sat : Submodule ℤ (X r) :=
    { carrier := {e : X r | ∃ M : ℕ, 0 < M ∧ M • e ∈ K_raw}
      zero_mem' := ⟨1, Nat.one_pos, by simp⟩, add_mem' := by
        rintro a b ⟨M1, hM1, ha⟩ ⟨M2, hM2, hb⟩
        refine ⟨M1 * M2, Nat.mul_pos hM1 hM2, ?_⟩
        rw [smul_add]
        refine K_raw.add_mem ?_ ?_
        · rw [mul_comm M1 M2, mul_smul, ← natCast_zsmul]; exact K_raw.smul_mem (M2 : ℤ) ha
        · rw [mul_smul, ← natCast_zsmul]; exact K_raw.smul_mem (M1 : ℤ) hb
      smul_mem' := by
        rintro c a ⟨M, hM, ha⟩
        refine ⟨M, hM, ?_⟩
        rw [smul_comm]
        exact K_raw.smul_mem c ha }
  have hKsat_fg : K_sat.FG := IsNoetherian.noetherian K_sat
  obtain ⟨S_sat, hS_sat⟩ := hKsat_fg
  choose M_s hMs_pos hMs_mem using fun s : S_sat => show ∃ M : ℕ, 0 < M ∧ M • s.val ∈ K_raw from
    (hS_sat ▸ Submodule.subset_span s.property : s.val ∈ K_sat)
  let M_sat : ℕ := ∏ s : S_sat, M_s s
  have hMsat_pos : 0 < M_sat := Finset.prod_pos fun s _ => hMs_pos s
  have hMsat_kill : ∀ x ∈ K_sat, M_sat • x ∈ K_raw := by
    intro x hx
    rw [← hS_sat] at hx
    refine Submodule.span_induction (fun y hy => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [smul_add]; exact K_raw.add_mem ha hb)
      (fun c a _ ha => by rw [smul_comm]; exact K_raw.smul_mem c ha) hx
    have hdvd : M_s ⟨y, hy⟩ ∣ M_sat := Finset.dvd_prod_of_mem M_s (Finset.mem_univ (⟨y, hy⟩ : S_sat))
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, mul_comm, mul_smul, ← natCast_zsmul]
    exact K_raw.smul_mem (q : ℤ) (hMs_mem ⟨y, hy⟩)
  have htavg_raw : ∀ x ∈ K_raw, ev t_avg x = 1 := by
    intro x hx
    refine Submodule.span_induction (fun y hy => ?_) (by simp [ev])
      (fun a b _ _ ha hb => by
        unfold ev at ha hb ⊢
        simp_rw [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, ha, hb, mul_one])
      (fun c a _ ha => by
        have hsm : ev t_avg (c • a) = (ev t_avg a) ^ c := by
          unfold ev
          rw [← Finset.prod_zpow]
          refine Finset.prod_congr rfl fun l _ => by
            simp only [Pi.smul_apply, smul_eq_mul, ← zpow_mul, mul_comm]
        rw [hsm, ha, one_zpow]) hx
    rcases hy with ⟨d, hd, rfl⟩ | ⟨g, i, rfl⟩
    · exact htavg_cent d hd
    · have hsub : ev t_avg (u (τ g i) - u i) = ev t_avg (u (τ g i)) / ev t_avg (u i) := by
        simp [ev, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      rw [hsub, ← hactX_u g i, htavg_inv g (u i), div_self']
  let t_sat : Fin r → kˣ := fun l => (t_avg l) ^ M_sat
  have hev_tsat : ∀ x : X r, ev t_sat x = (ev t_avg x) ^ M_sat := by
    intro x; unfold ev t_sat
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun l _ => by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast (t_avg l ^ x l), ← zpow_mul, mul_comm]
  have htsat_kill : ∀ x ∈ K_sat, ev t_sat x = 1 := by
    intro x hx
    rw [hev_tsat]
    have hsm : ev t_avg (M_sat • x) = (ev t_avg x) ^ M_sat := by
      unfold ev; rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun l _ => by
        simp only [Pi.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
    rw [← hsm]
    exact htavg_raw (M_sat • x) (hMsat_kill x hx)
  -- Show `Q := X r ⧸ K_sat` is torsion-free and finitely generated, hence free!
  let Q := (X r) ⧸ K_sat
  have hQ_tf : NoZeroSMulDivisors ℤ Q := by
    refine ⟨fun {c q} hcq => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K_sat q
    by_cases hc : c = 0
    · exact Or.inl hc
    · right
      have hcq' : Submodule.Quotient.mk (p := K_sat) (c • x) = 0 := hcq
      rw [Submodule.Quotient.mk_eq_zero] at hcq'
      rcases hcq' with ⟨M, hM, hMcx⟩
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨M * c.natAbs, Nat.mul_pos hM (Int.natAbs_pos.mpr hc), ?_⟩
      rcases Int.natAbs_eq c with hpos | hneg
      · have heq : (M * c.natAbs) • x = M • (c • x) := by
          rw [mul_smul, ← natCast_zsmul x c.natAbs, ← hpos]
        rwa [heq]
      · have heq : (M * c.natAbs) • x = -(M • (c • x)) := by
          rw [mul_smul, ← natCast_zsmul x c.natAbs]
          have hc' : (c.natAbs : ℤ) = -c := by omega
          rw [hc', neg_smul, smul_neg]
        rw [heq]; exact K_raw.neg_mem hMcx
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  let bQ := Module.Free.chooseBasis ℤ Q
  let ev_add : X r →+ Additive kˣ :=
    { toFun := fun x => Additive.ofMul (ev t_sat x)
      map_zero' := by simp [ev]
      map_add' := fun x y => by
        show Additive.ofMul (ev t_sat (x + y)) = Additive.ofMul (ev t_sat x * ev t_sat y)
        congr 1; unfold ev; simp_rw [Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }
  have hev_add_ker : K_sat ≤ ev_add.toIntLinearMap.ker := fun x hx => by
    change Additive.ofMul (ev t_sat x) = Additive.ofMul 1
    rw [htsat_kill x hx]
  let evQ : Q →ₗ[ℤ] Additive kˣ := Submodule.liftQ K_sat ev_add.toIntLinearMap hev_add_ker
  let M_tot : ℕ := M_sat * d₀ * m_a * D_gal
  have hMtot_pos : 0 < M_tot :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hMsat_pos hd₀_pos) hma_pos) hDgal_pos
  have hex_root : ∀ i, ∃ r_i : kˣ, r_i ^ M_tot = Additive.toMul (evQ (bQ i)) := by
    intro i
    obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_pow_nat_eq (Additive.toMul (evQ (bQ i))).val hMtot_pos
    have hr₀_ne : r₀ ≠ 0 := by
      intro h0; rw [h0, zero_pow hMtot_pos.ne'] at hr₀
      exact (Additive.toMul (evQ (bQ i))).ne_zero hr₀.symm
    exact ⟨Units.mk0 r₀ hr₀_ne, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hr₀)⟩
  choose r_b hr_b using hex_root
  let ψQ : Q →ₗ[ℤ] Additive kˣ := bQ.constr ℤ (fun i => Additive.ofMul (r_b i))
  have hψQ_pow : ∀ q : Q, (Additive.toMul (ψQ q)) ^ M_tot = Additive.toMul (evQ q) := by
    intro q
    have hlin : (M_tot : ℤ) • ψQ q = evQ q := by
      have h1 : (M_tot : ℤ) • ψQ = evQ := by
        apply bQ.ext
        intro i
        simp only [LinearMap.smul_apply, ψQ, Module.Basis.constr_basis]
        change Additive.ofMul ((r_b i) ^ (M_tot : ℤ)) = evQ (bQ i)
        rw [zpow_natCast, hr_b i]; rfl
      exact congrArg (fun f : Q →ₗ[ℤ] Additive kˣ => f q) h1
    have h2 : Additive.toMul ((M_tot : ℤ) • ψQ q) = (Additive.toMul (ψQ q)) ^ M_tot := by
      change (Additive.toMul (ψQ q)) ^ (M_tot : ℤ) = _
      exact zpow_natCast _ _
    rw [← h2, hlin]
  let c₀ : Fin r → kˣ := fun l => Additive.toMul (ψQ (Submodule.Quotient.mk (Pi.single l 1)))
  have hev_c₀ : ∀ x : X r, ev c₀ x = Additive.toMul (ψQ (Submodule.Quotient.mk x)) := by
    intro x
    have hx : x = ∑ l : Fin r, x l • (Pi.single l (1 : ℤ) : X r) := by
      funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    conv_rhs => rw [hx]
    change _ = Additive.toMul (ψQ (K_sat.mkQ (∑ l : Fin r, x l • (Pi.single l (1 : ℤ) : X r))))
    rw [map_sum, map_sum]
    have hprod_add : ∀ (S : Finset (Fin r)),
        (∏ l ∈ S, c₀ l ^ x l) =
          Additive.toMul (∑ l ∈ S, ψQ (Submodule.Quotient.mk (x l • (Pi.single l (1 : ℤ) : X r)))) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert l S' hl ih =>
        rw [Finset.prod_insert hl, Finset.sum_insert hl, toMul_add, ih]
        congr 1
        change _ = Additive.toMul (ψQ (K_sat.mkQ (x l • (Pi.single l (1 : ℤ) : X r))))
        rw [map_smul, map_smul]
        rfl
    exact hprod_add Finset.univ
  have hc₀_sat : ∀ x ∈ K_sat, ev c₀ x = 1 := by
    intro x hx
    rw [hev_c₀, (Submodule.Quotient.mk_eq_zero K_sat).mpr hx, map_zero]
    rfl
  have hc₀_pow : ∀ x : X r, (ev c₀ x) ^ M_tot = (ev t_avg x) ^ M_sat := by
    intro x
    rw [hev_c₀, hψQ_pow, ← hev_tsat]
    rfl
  -- Centrality of `T u (fun j => c₀ j ^ m)` in `L₀` (via `block_entry_zero`!).
  have hT_c₀_central : ∀ (m : ℤ) (a : L₀),
      T u (fun j => c₀ j ^ m) * a.val.val = a.val.val * T u (fun j => c₀ j ^ m) := by
    intro m a
    have hblock_ev : ∀ i j : Fin n, blockRel u D₀ i j → ev c₀ (u i) = ev c₀ (u j) := by
      intro i j hrel
      have hdiff_mem : u i - u j ∈ K_sat := by
        let toQ : X r → Fin r → ℚ := fun x l => (x l : ℚ)
        let W : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ (Set.range fun d : D₀ => toQ d.val.2)
        have hmemW : toQ (u i - u j) ∈ W := by
          by_contra hnot
          let q₀ : (Fin r → ℚ) ⧸ W := Submodule.Quotient.mk (toQ (u i - u j))
          have hq₀ : q₀ ≠ 0 := by rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
          let bW := Module.Basis.ofVectorSpace ℚ ((Fin r → ℚ) ⧸ W)
          have hex_k : ∃ k₀, bW.repr q₀ k₀ ≠ 0 := by
            by_contra hall; push Not at hall
            exact hq₀ (bW.repr.injective (by ext idx; simp [hall idx]))
          obtain ⟨k₀, hk₀⟩ := hex_k
          let φ : (Fin r → ℚ) →ₗ[ℚ] ℚ := (bW.coord k₀).comp W.mkQ
          have hφ_W : ∀ x ∈ W, φ x = 0 := fun x hx => by
            simp [φ, (Submodule.Quotient.mk_eq_zero W).mpr hx]
          have hφ_ne : φ (toQ (u i - u j)) ≠ 0 := hk₀
          let v_φ : Fin r → ℚ := fun l => φ (Pi.single l 1)
          have hφ_sum : ∀ x : Fin r → ℚ, φ x = ∑ l : Fin r, x l * v_φ l := by
            intro x
            have hx : x = ∑ l : Fin r, x l • (Pi.single l (1 : ℚ) : Fin r → ℚ) := by
              funext l₀; rw [Finset.sum_apply, Finset.sum_eq_single l₀]
              · simp
              · intro l _ hl; simp [Ne.symm hl]
              · intro h; exact (h (Finset.mem_univ l₀)).elim
            conv_lhs => rw [hx, map_sum]
            exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_eq_mul]
          let D_den : ℕ := ∏ l : Fin r, (v_φ l).den
          have hD_pos : 0 < D_den := Finset.prod_pos fun l _ => (v_φ l).pos
          let e : X r := fun l => (v_φ l).num * ↑(D_den / (v_φ l).den)
          have he_eq : ∀ l : Fin r, (e l : ℚ) = (D_den : ℚ) * v_φ l := by
            intro l
            have hdvd : (v_φ l).den ∣ D_den :=
              Finset.dvd_prod_of_mem (fun m => (v_φ m).den) (Finset.mem_univ l)
            have hmul : (v_φ l).den * (D_den / (v_φ l).den) = D_den := Nat.mul_div_cancel' hdvd
            have hrat : v_φ l * ((v_φ l).den : ℚ) = ((v_φ l).num : ℚ) := Rat.mul_den_eq_num (v_φ l)
            dsimp only [e]
            push_cast
            calc ((v_φ l).num : ℚ) * (↑(D_den / (v_φ l).den) : ℚ)
                = (v_φ l * ((v_φ l).den : ℚ)) * (↑(D_den / (v_φ l).den) : ℚ) := by rw [hrat]
              _ = v_φ l * (((v_φ l).den * (D_den / (v_φ l).den) : ℕ) : ℚ) := by push_cast; ring
              _ = (D_den : ℚ) * v_φ l := by rw [hmul]; ring
          have hpair_φ : ∀ x : X r, (pair x e : ℚ) = (D_den : ℚ) * φ (toQ x) := by
            intro x
            rw [hφ_sum (toQ x)]
            unfold pair toQ
            push_cast
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by rw [he_eq l]; ring
          have he_orth : ∀ d ∈ D₀, pair d.2 e = 0 := by
            intro d hd
            apply Int.cast_injective (α := ℚ)
            rw [Int.cast_zero, hpair_φ d.2,
              hφ_W (toQ d.2) (Submodule.subset_span ⟨⟨d, hd⟩, rfl⟩), mul_zero]
          have hpeq : pair (u i) e = pair (u j) e := hrel e he_orth
          have hpdiff : pair (u i - u j) e = 0 := by
            unfold pair at hpeq ⊢
            simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
            exact hpeq
          have h0 : (D_den : ℚ) * φ (toQ (u i - u j)) = 0 := by
            rw [← hpair_φ, hpdiff, Int.cast_zero]
          exact hφ_ne ((mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne'))
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmemW
        obtain ⟨c, hc⟩ := hmemW
        let M_c : ℕ := ∏ d : D₀, (c d).den
        have hMc_pos : 0 < M_c := Finset.prod_pos fun d _ => (c d).pos
        let cZ : D₀ → ℤ := fun d => (c d).num * ↑(M_c / (c d).den)
        have hcZ_eq : ∀ d : D₀, (cZ d : ℚ) = (M_c : ℚ) * c d := by
          intro d
          have hdvd : (c d).den ∣ M_c := Finset.dvd_prod_of_mem (fun x => (c x).den) (Finset.mem_univ d)
          have hmul : (c d).den * (M_c / (c d).den) = M_c := Nat.mul_div_cancel' hdvd
          have hrat : c d * ((c d).den : ℚ) = ((c d).num : ℚ) := Rat.mul_den_eq_num (c d)
          dsimp only [cZ]
          push_cast
          calc ((c d).num : ℚ) * (↑(M_c / (c d).den) : ℚ)
              = (c d * ((c d).den : ℚ)) * (↑(M_c / (c d).den) : ℚ) := by rw [hrat]
            _ = c d * (((c d).den * (M_c / (c d).den) : ℕ) : ℚ) := by push_cast; ring
            _ = (M_c : ℚ) * c d := by rw [hmul]; ring
        have hcomb : M_c • (u i - u j) = ∑ d ∈ c.support, cZ d • d.val.2 := by
          funext l
          apply Int.cast_injective (α := ℚ)
          have hcl := congrFun hc l
          change (∑ d ∈ c.support, c d • toQ d.val.2) l = toQ (u i - u j) l at hcl
          rw [Finset.sum_apply] at hcl
          simp only [Finset.sum_apply, Pi.smul_apply]
          simp only [nsmul_eq_mul, zsmul_eq_mul]
          push_cast
          change (M_c : ℚ) * toQ (u i - u j) l = ∑ d ∈ c.support, (cZ d : ℚ) * toQ d.val.2 l
          rw [← hcl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by
            simp only [Pi.smul_apply, smul_eq_mul, hcZ_eq d]; ring
        refine ⟨M_c, hMc_pos, ?_⟩
        rw [hcomb]
        exact K_raw.sum_mem fun d _ =>
          K_raw.smul_mem (cZ d) (Submodule.subset_span (Or.inl ⟨d.val, d.property, rfl⟩))
      have h1 := hc₀_sat (u i - u j) hdiff_mem
      have hsub : ev c₀ (u i - u j) = ev c₀ (u i) / ev c₀ (u j) := by
        simp [ev, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      rw [hsub, div_eq_one] at h1
      exact h1
    have hev_pow : ∀ x : X r, ev (fun j => c₀ j ^ m) x = (ev c₀ x) ^ m := by
      intro x; unfold ev
      rw [← Finset.prod_zpow]
      exact Finset.prod_congr rfl fun j _ => by rw [← zpow_mul, ← zpow_mul, mul_comm]
    ext i j
    rw [T, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hrel : blockRel u D₀ i j
    · rw [hev_pow, hev_pow, hblock_ev i j hrel, mul_comm]
    · rw [block_entry_zero hL₀ a.property hrel, mul_zero, zero_mul]
  -- Define `g_c0 : ℤ → L₀` with `(g_c0 m).val.val = T u (fun j => c₀ j ^ m)` and `η`!
  choose g_c0_u hg_c0_mem hg_c0_val using fun m : ℤ => hL₀.2.2.2.2.1 (fun j => c₀ j ^ m)
  let g_c0 (m : ℤ) : L₀ := ⟨g_c0_u m, hg_c0_mem m⟩
  let η : LB4.Aut F → L₀ := fun g => if g ∈ LB4.Weil p F then (g_c0 (degW g))⁻¹ * ρ g else 1
  have hgc0_add : ∀ m₁ m₂ : ℤ, g_c0 (m₁ + m₂) = g_c0 m₁ * g_c0 m₂ := by
    intro m₁ m₂
    apply Subtype.ext; apply Units.ext
    change (g_c0 (m₁ + m₂)).val.val = (g_c0 m₁).val.val * (g_c0 m₂).val.val
    rw [hg_c0_val, hg_c0_val, hg_c0_val, T, T, T, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; rw [← Units.val_mul]; congr 1
    unfold ev; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by dsimp only; rw [zpow_add, mul_zpow]
  have hgc0_zero : g_c0 0 = 1 := by
    apply Subtype.ext; apply Units.ext
    change (g_c0 0).val.val = 1
    rw [hg_c0_val]; ext i j; simp [T, ev, Matrix.diagonal_apply, Matrix.one_apply]
  have hgc0_act : ∀ (g : LB4.Aut F) (m : ℤ),
      Matrix.of (fun i j => (g_c0 m)⁻¹.val.val (τ g⁻¹ i) (τ g⁻¹ j)) = (g_c0 m)⁻¹.val.val := by
    intro g m
    have hinv_eq : (g_c0 m)⁻¹.val.val = T u (fun j => c₀ j ^ (-m)) := by
      have h1 : g_c0 (-m) = (g_c0 m)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← hgc0_add, neg_add_cancel, hgc0_zero]
      rw [← h1]; exact hg_c0_val (-m)
    rw [hinv_eq]
    ext i j
    simp only [Matrix.of_apply, T, Matrix.diagonal_apply, (τ g⁻¹).injective.eq_iff]
    split_ifs with hij
    · subst hij
      congr 1
      have hdiff : u (τ g⁻¹ i) - u i ∈ K_sat :=
        ⟨1, Nat.one_pos, by rw [one_smul]; exact Submodule.subset_span (Or.inr ⟨g⁻¹, i, rfl⟩)⟩
      have h1 := hc₀_sat _ hdiff
      have hsub : ev c₀ (u (τ g⁻¹ i) - u i) = ev c₀ (u (τ g⁻¹ i)) / ev c₀ (u i) := by
        simp [ev, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      rw [hsub, div_eq_one] at h1
      have hev_pow : ∀ x : X r, ev (fun j => c₀ j ^ (-m)) x = (ev c₀ x) ^ (-m) := by
        intro x; unfold ev; rw [← Finset.prod_zpow]
        exact Finset.prod_congr rfl fun j _ => by rw [← zpow_mul, ← zpow_mul, mul_comm]
      rw [hev_pow, hev_pow, h1]
    · rfl
  -- Step 6: Verify `detBlock hL₀ i₀ (η g)` is an `(N_all * M_tot)`-th root of unity on `W ∩ σ.ker`,
  -- then invoke `finite_mod_commutator_of_detBlock hL₀`!
  have hη_fin : ∃ R : Finset L₀, ∀ g ∈ LB4.Weil p F, σ g = 1 → ∃ a ∈ R, η g * a⁻¹ ∈ commutator L₀ := by
    let S_im : Set L₀ := {x : L₀ | ∃ g ∈ LB4.Weil p F, σ g = 1 ∧ η g = x}
    let M_big : ℕ := N_all * M_tot
    have hMbig_pos : 0 < M_big := Nat.mul_pos hNall_pos hMtot_pos
    have hdet_root : ∀ (i₀ : Fin n) (x : L₀), x ∈ S_im → (detBlock hL₀ i₀ x) ^ M_big = 1 := by
      rintro i₀ _ ⟨g, hg, hσg, rfl⟩
      simp only [η, hg, ↓reduceIte, map_mul, map_inv, mul_pow, inv_pow]
      have hgc0_det : detBlock hL₀ i₀ (g_c0 (degW g)) = (ev c₀ (blockSum u D₀ i₀)) ^ degW g := by
        rw [detBlock_torus hL₀ i₀ _ (g_c0 (degW g)) (hg_c0_val (degW g))]
        unfold ev; rw [← Finset.prod_zpow]
        exact Finset.prod_congr rfl fun j _ => by rw [← zpow_mul, ← zpow_mul, mul_comm]
      rw [hgc0_det]
      have hmatch : (ev c₀ (blockSum u D₀ i₀)) ^ M_big = (ζ i₀) ^ M_tot := by
        calc (ev c₀ (blockSum u D₀ i₀)) ^ M_big
            = ((ev c₀ (blockSum u D₀ i₀)) ^ M_tot) ^ N_all := by
              rw [← pow_mul, mul_comm M_tot N_all]
          _ = ((ev t_avg (blockSum u D₀ i₀)) ^ M_sat) ^ N_all := by rw [hc₀_pow]
          _ = ((ev t_avg (blockSum u D₀ i₀)) ^ N_all) ^ M_sat := by
              rw [← pow_mul, ← pow_mul, mul_comm]
          _ = ((ζ i₀) ^ (d₀ * m_a * D_gal)) ^ M_sat := by rw [htavg_block i₀]
          _ = (ζ i₀) ^ M_tot := by rw [← pow_mul]; congr 1; dsimp only [M_tot]; ring
      have hlhs : ((ev c₀ (blockSum u D₀ i₀)) ^ degW g) ^ M_big = (ζ i₀) ^ (degW g * (M_tot : ℤ)) := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm (degW g), zpow_mul, zpow_natCast, hmatch,
          ← zpow_natCast, ← zpow_mul, mul_comm]
      have hrhs : (detBlock hL₀ i₀ (ρ g)) ^ M_big = (ζ i₀) ^ (degW g * (M_tot : ℤ)) := by
        rw [show M_big = N_all * M_tot from rfl, pow_mul, hζ_eq i₀ g hg hσg,
          ← zpow_natCast, ← zpow_mul]
      rw [hlhs, hrhs, inv_mul_cancel]
    have hfin_im : ∀ i₀ : Fin n, (detBlock hL₀ i₀ '' S_im).Finite := by
      intro i₀
      let R_u : Set k := {y : k | y ^ M_big = 1}
      have hRu_fin : R_u.Finite := by
        let P_u : Polynomial k := Polynomial.X ^ M_big - 1
        have hPu_ne : P_u ≠ 0 := by
          intro h0
          have hc := congrArg (fun q : Polynomial k => q.coeff M_big) h0
          simp only [P_u, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
            ↓reduceIte, Polynomial.coeff_zero, hMbig_pos.ne', sub_zero] at hc
          exact one_ne_zero hc
        refine (P_u.roots.toFinset.finite_toSet).subset fun y hy => ?_
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPu_ne]
        change y ^ M_big = 1 at hy
        simpa [P_u, sub_eq_zero] using hy
      refine Set.Finite.of_injOn (f := fun u : kˣ => u.val)
        (show Set.MapsTo (fun u : kˣ => u.val) (detBlock hL₀ i₀ '' S_im) R_u from by
          rintro _ ⟨x, hx, rfl⟩
          change ((detBlock hL₀ i₀ x).val) ^ M_big = 1
          rw [← Units.val_pow_eq_pow_val, hdet_root i₀ x hx, Units.val_one])
        (fun _ _ _ _ h => Units.ext h) hRu_fin
    obtain ⟨R, hR⟩ := finite_mod_commutator_of_detBlock hL₀ S_im hfin_im
    exact ⟨R, fun g hg hσg => hR (η g) ⟨g, hg, hσg, rfl⟩⟩
  -- Assemble all 10 return clauses!
  refine ⟨b_deg, degW, c₀, η, hb_pos, hdeg_mul, hdeg_geom,
    fun v a ha => hdeg_frob_all v (V v) (hV v) a ha,
    fun e he => hc₀_sat e he,
    fun a => by simpa using hT_c₀_central 1 a,
    fun g hg => ⟨?_, fun a => hT_c₀_central (degW g) a⟩,
    ?_, ?_, hη_fin⟩
  · simp only [η, hg, ↓reduceIte]
    change (ρ g).val.val = T u (fun j => c₀ j ^ degW g) * ((g_c0 (degW g))⁻¹ * ρ g).val.val
    rw [← hg_c0_val (degW g)]
    change (ρ g).val.val = (g_c0 (degW g)).val.val * ((g_c0 (degW g)).val.inv * (ρ g).val.val)
    rw [← Matrix.mul_assoc, (g_c0 (degW g)).val.val_inv, Matrix.one_mul]
  · intro g hg a ha
    have hga := LB4.weil_mul hg ha
    simp only [η, hga, hg, ha, ↓reduceIte]
    have hinv_split : (g_c0 (degW (g * a)))⁻¹ = (g_c0 (degW g))⁻¹ * (g_c0 (degW a))⁻¹ := by
      rw [hdeg_mul g hg a ha, hgc0_add, mul_inv_rev]
      have hcomm : g_c0 (degW a) * g_c0 (degW g) = g_c0 (degW g) * g_c0 (degW a) := by
        rw [← hgc0_add, ← hgc0_add, add_comm]
      have hcomm_inv : (g_c0 (degW a))⁻¹ * (g_c0 (degW g))⁻¹ = (g_c0 (degW g))⁻¹ * (g_c0 (degW a))⁻¹ := by
        rw [← mul_inv_rev, ← mul_inv_rev, hcomm]
      exact hcomm_inv
    have hcent_inv : (g_c0 (degW a))⁻¹.val.val * (ρ g).val.val = (ρ g).val.val * (g_c0 (degW a))⁻¹.val.val := by
      have hinv_val : (g_c0 (degW a))⁻¹.val.val = T u (fun j => c₀ j ^ (-degW a)) := by
        have h1 : g_c0 (-degW a) = (g_c0 (degW a))⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [← hgc0_add, neg_add_cancel, hgc0_zero])
        rw [← h1]; exact hg_c0_val (-degW a)
      rw [hinv_val]; exact hT_c₀_central (-degW a) (ρ g)
    have hact_mul : Matrix.of (fun i j => (((g_c0 (degW a))⁻¹ * ρ a).val.val) (τ g⁻¹ i) (τ g⁻¹ j)) =
        Matrix.of (fun i j => (g_c0 (degW a))⁻¹.val.val (τ g⁻¹ i) (τ g⁻¹ j)) *
          Matrix.of (fun i j => (ρ a).val.val (τ g⁻¹ i) (τ g⁻¹ j)) := by
      ext i j
      change ((g_c0 (degW a))⁻¹.val.val * (ρ a).val.val) (τ g⁻¹ i) (τ g⁻¹ j) = _
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact (Fintype.sum_equiv (τ g⁻¹) _ _ (fun _ => rfl)).symm
    change ((g_c0 (degW (g * a)))⁻¹).val.val * (ρ (g * a)).val.val =
      ((g_c0 (degW g))⁻¹.val.val * (ρ g).val.val) *
        Matrix.of (fun i j => (((g_c0 (degW a))⁻¹ * ρ a).val.val) (τ g⁻¹ i) (τ g⁻¹ j))
    rw [hinv_split, hρ_cc g hg a ha, hact_mul, hgc0_act g (degW a)]
    change ((g_c0 (degW g))⁻¹.val.val * (g_c0 (degW a))⁻¹.val.val) *
      ((ρ g).val.val * Matrix.of fun i j => (ρ a).val.val (τ g⁻¹ i) (τ g⁻¹ j)) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (g_c0 (degW a))⁻¹.val.val (ρ g).val.val,
      hcent_inv, Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  · intro g hg
    have hw := LB4.geometric_in_weil hg
    simp only [η, hw, ↓reduceIte, hdeg_geom g hg, hgc0_zero, inv_one, one_mul]

end CentralDegreeShift

end
end V4ELCDS
