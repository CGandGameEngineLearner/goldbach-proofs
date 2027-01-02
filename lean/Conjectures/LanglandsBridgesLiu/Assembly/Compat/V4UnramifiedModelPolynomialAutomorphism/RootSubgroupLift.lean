-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.RootSubgroupLift.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 9b71a19121217f71b0620105ab4d28e65cd40c9697b6dc5e0cff3505973d9480.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.RootSubgroupLiftA

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing ResearchSupport.Defs.Ramanujan.PinOnlyC3

/-- Lift a single `RootMap` `u : E → G₂'` (normalized so `u_R(t).val i₀ j₀ = t`) to an integral
polynomial unit `pU ∈ (Matrix (Fin m) (Fin m) (Polynomial OL))ˣ` matching `u_R` mod `πL`! -/
theorem lift_single_root_OL
    {kd OL L E Γ₀ k : Type} [Field kd] [CommRing OL] [IsDomain OL]
    [IsDiscreteValuationRing OL] [IsAdicComplete (maximalIdeal OL) OL]
    [Field L] [Field E] [IsAlgClosed E] [LinearOrderedCommGroupWithZero Γ₀]
    [Field k] [IsAlgClosed k]
    {m r₂ c : ℕ} {πL : OL} (hπL : Irreducible πL)
    (i_OL_L : OL →+* L) (i_L_E : L →+* E)
    (hi_OL_L : Function.Injective i_OL_L) (hi_L_E : Function.Injective i_L_E)
    (v : Valuation E Γ₀)
    (hi_OE : ∀ x : OL, v (i_L_E (i_OL_L x)) ≤ 1)
    (hL_OE : ∀ x : L, v (i_L_E x) ≤ 1 → ∃ a : OL, i_OL_L a = x)
    (red_OE : v.valuationSubring →+* k)
    (hred_OE_ker : ∀ x : v.valuationSubring, red_OE x = 0 ↔ v x.val < 1)
    (hred_OE_surj : Function.Surjective red_OE)
    (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (hred_compat : ∀ x : OL, red x = red_OE ⟨i_L_E (i_OL_L x), hi_OE x⟩)
    (ι_kd_OL : kd →+* OL) (ι_kd_k : kd →+* k)
    (hcomm : ∀ z : kd, red (ι_kd_OL z) = ι_kd_k z)
    (hred_surj : ∀ z : OL, ∃ a : kd, red z = ι_kd_k a)
    (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (R₂ : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (D₂ : Finset ((Fin r₂ → ℤ) × (Fin r₂ → ℤ)))
    (hM_G : PinBundle.Model G₂' w₂ D₂)
    (hM_R : PinBundle.Model R₂ w₂ D₂)
    (J₂_OL : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL))
    (hJ₂_iff : ∀ f, f ∈ J₂_OL ↔ ∀ g ∈ G₂', eval₂ (i_L_E.comp i_OL_L) (matPtL g) f = 0)
    (hJ₂_tf : ∀ f, C πL * f ∈ J₂_OL → f ∈ J₂_OL)
    (hunit_J₂ : ∀ q ∈ unitEqs OL m, q ∈ J₂_OL)
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k))
    (hfiber_eq : fiber = Ideal.map (MvPolynomial.map red) J₂_OL)
    (hvan_R : vanIdeal R₂ = fiber)
    (hred_R2 : ∀ (g : (Matrix (Fin m) (Fin m) E)ˣ), g ∈ G₂' →
      (hle : ∀ i j, v (g.val i j) ≤ 1) → (hlei : ∀ i j, v (g.inv i j) ≤ 1) →
      ∃ g_k : R₂, ∀ i j, g_k.val.val i j = red_OE ⟨g.val i j, hle i j⟩)
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL)
    (D_kd : MvPolynomial (Bool × Fin m × Fin m) kd)
    (hg_mem : ∀ i, g_OL i ∈ J₂_OL)
    (hD_span : ∀ h ∈ fiber, ∃ M : ℕ,
      (MvPolynomial.map ι_kd_k D_kd) ^ M * h ∈
        Ideal.span (Set.range fun i => MvPolynomial.map red (g_OL i)))
    (hD_one : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (MvPolynomial.map ι_kd_k D_kd) ≠ 0)
    (hjac_one : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
      (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map red (g_OL i))).det ≠ 0)
    (α β : Fin r₂ → ℤ) (hαβ : (α, β) ∈ D₂)
    {T_E : TorusChart r₂ G₂'} (ht_E : ∀ t, (T_E.t t).val = torUnit w₂ t)
    {T_k : TorusChart r₂ R₂} (ht_k : ∀ t, (T_k.t t).val = torUnit w₂ t)
    {uG : Matrix (Fin m) (Fin m) E} (huG : Orbit4.pinning G₂' w₂ α uG)
    {uR : Matrix (Fin m) (Fin m) k} (huR : Orbit4.pinning R₂ w₂ α uR)
    {i₀ j₀ : Fin m} (hi0j0 : uR i₀ j₀ ≠ 0)
    {U : E → G₂'} (hU : RootMap T_E G₂' α (fun x => (U x).val))
    {U_R : k → R₂} (hU_R : RootMap T_k R₂ α (fun x => (U_R x).val))
    (hray_R : PinRigidity.Ray (PinRigidity.TSet R₂ w₂) U_R)
    (hUR_norm : ∀ x : k, (U_R x).val.val i₀ j₀ = x) :
    ∃ (pU : (Matrix (Fin m) (Fin m) (Polynomial OL))ˣ) (s : Eˣ),
      (∀ x : E, Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom)
        (Units.map ((Polynomial.mapRingHom (i_L_E.comp i_OL_L)).mapMatrix.toMonoidHom) pU) =
          (U ((s : E) * x)).val) ∧
      (∀ x : k, Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom)
        (Units.map ((Polynomial.mapRingHom red).mapMatrix.toMonoidHom) pU) =
          (U_R x).val) ∧
      pU.val i₀ j₀ = Polynomial.X := by
  classical
  -- Step 1: Extract `I_k = span {d1Vec (g_k i)}` via `nakayama_id_and_sat`.
  have h1_J₂ : ∀ f ∈ J₂_OL, eval (matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) f = 0 := fun f hf => by
    apply hi_L_E.comp hi_OL_L
    show i_L_E (i_OL_L (eval (matPt 1) f)) = i_L_E (i_OL_L 0)
    rw [map_zero, map_zero]
    have h1 : eval₂ (i_L_E.comp i_OL_L) (matPtL (1 : (Matrix (Fin m) (Fin m) E)ˣ)) f = 0 :=
      (hJ₂_iff f).mp hf 1 G₂'.one_mem
    have hpt : matPtL (1 : (Matrix (Fin m) (Fin m) E)ˣ) =
        (i_L_E.comp i_OL_L) ∘ matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ) :=
      funext fun ⟨bl, i, j⟩ => by cases bl <;> simp [matPtL, matPt, Matrix.one_apply, apply_ite (i_L_E.comp i_OL_L)]
    rw [hpt] at h1
    have h := MvPolynomial.hom_eval₂ f (RingHom.id OL) (i_L_E.comp i_OL_L) (matPt 1)
    rw [RingHom.comp_id] at h
    exact h.trans h1
  obtain ⟨_, hIk_eq, _⟩ := nakayama_id_and_sat hπL red hred_ker ι_kd_OL ι_kd_k hcomm hred_surj
    J₂_OL hJ₂_tf hunit_J₂ h1_J₂ fiber hfiber_eq cols g_OL D_kd hg_mem hD_span hD_one hjac_one
  let g_k := fun i => MvPolynomial.map red (g_OL i)
  -- Step 2: Set `S_in := {p | w₂ p.1 - w₂ p.2 ∈ posRay α}` and `S_rest := S_in \ {(i₀, j₀)}`.
  -- Show `M_rest : Fin c → S_rest → k` has trivial kernel, so pick `|S_rest|` pivot rows!
  have hα_ne : α ≠ 0 := ((hM_R.2.2.2.2.2.2 α β).mp hαβ).1.1
  have hw_i0j0 : w₂ i₀ - w₂ j₀ = α := ((PinMatrix.weight_iff T_k.t ht_k α uR).mpr ((PinLines.pin_iff ht_k).mp huR).2.2) i₀ j₀ hi0j0
  let S_in_p : Fin m × Fin m → Prop := fun p => w₂ p.1 - w₂ p.2 ∈ FL.posRay α
  let S_in : Finset (Fin m × Fin m) := Finset.univ.filter S_in_p
  let S_rest : Finset (Fin m × Fin m) := S_in.erase (i₀, j₀)
  let N_in : ℕ := S_in.card
  let N_rest : ℕ := S_rest.card
  let e_in : Fin N_in ≃ S_in := (Fintype.equivFinOfCardEq (by simp [N_in])).symm
  let e_rest : Fin N_rest ≃ S_rest := (Fintype.equivFinOfCardEq (by simp [N_rest])).symm
  let M_rest : Matrix (Fin c) (Fin N_rest) k := Matrix.of fun i j => d1Vec (g_k i) (e_rest j).1
  have hM_inj : ∀ v : Fin N_rest → k, M_rest.mulVec v = 0 → v = 0 := by
    intro v hv
    let A : Matrix (Fin m) (Fin m) k := Matrix.of fun u w =>
      if h : (u, w) ∈ S_rest then v (e_rest.symm ⟨(u, w), h⟩) else 0
    have hA_tan : A ∈ FL.tangent R₂ := by
      rw [mem_tangent_iff_d1Vec]; intro f hf
      have hd : d1Vec f ∈ Submodule.span k (d1Vec '' (fiber : Set _)) :=
        Submodule.subset_span ⟨f, hvan_R ▸ hf, rfl⟩
      rw [hIk_eq] at hd
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simpa [mul_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) ha hb)
        (fun r a _ ha => by simpa [smul_eq_mul, mul_left_comm, Finset.mul_sum] using congrArg (r * ·) ha) hd
      rintro _ ⟨i, rfl⟩
      have hi0 := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, M_rest, Matrix.of_apply, Pi.zero_apply] at hi0
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin m × Fin m => p ∈ S_rest)]
      have h0_out : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p ∉ S_rest),
          A p.1 p.2 * d1Vec (g_k i) p = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [A, (Finset.mem_filter.mp hp).2]
      rw [h0_out, add_zero, show Finset.univ.filter (fun p : Fin m × Fin m => p ∈ S_rest) = S_rest by
        ext p; simp, ← Finset.sum_attach S_rest]
      have hre : ∑ p ∈ S_rest.attach, A p.1.1 p.1.2 * d1Vec (g_k i) p.1 =
          ∑ j : Fin N_rest, d1Vec (g_k i) (e_rest j).1 * v j := by
        rw [show ∑ p ∈ S_rest.attach, A p.1.1 p.1.2 * d1Vec (g_k i) p.1 =
          ∑ p : S_rest, A p.1.1 p.1.2 * d1Vec (g_k i) p.1 from by
            exact Finset.sum_bij (fun (p : {x // x ∈ S_rest}) _ => p)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => h)
              (fun p _ => ⟨p, Finset.mem_attach _ _, rfl⟩) (fun _ _ => rfl),
          ← Equiv.sum_comp e_rest]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [A, (e_rest j).2, mul_comm]
      exact hre.trans hi0
    -- Decompose `A` by `FL.decomp`: every nonzero weight in `posRay α` equals `α` by `FL.roots_reduced`!
    obtain ⟨s_w, f_w, hsum_w, hfw⟩ := FL.decomp T_k R₂ (FL.stable_of_le T_k.inside) A hA_tan
    have hA_wt : FL.weight T_k α A := by
      rw [← hsum_w]
      refine FL.weight_sum s_w f_w fun γ hγ => ?_
      by_cases hf0 : f_w γ = 0
      · rw [hf0]; exact FL.weight_zero T_k α
      · obtain ⟨hfT, hfwγ⟩ := hfw γ hγ
        have hsupp_γ : ∀ u w, f_w γ u w ≠ 0 → w₂ u - w₂ w = γ :=
          (PinMatrix.weight_iff T_k.t ht_k γ (f_w γ)).mpr hfwγ
        have hex_uw : ∃ u w, f_w γ u w ≠ 0 := by
          by_contra hall; push Not at hall; exact hf0 (Matrix.ext hall)
        obtain ⟨u₀, w₀, huw₀⟩ := hex_uw
        have hγ_ray : γ ∈ FL.posRay α := by
          rw [← hsupp_γ u₀ w₀ huw₀]
          by_contra hn
          have hA0 : A u₀ w₀ = 0 := by simp [A, S_rest, S_in, S_in_p, hn]
          -- Extract `γ`-component of `A` vanishes since `A` is supported on `S_in`!
          have hspec : ∀ u w, w₂ u - w₂ w = γ → A u w = 0 := fun u w huw =>
            dif_neg fun hm => hn (by
              have hmem : w₂ u - w₂ w ∈ FL.posRay α := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2
              rw [huw, ← hsupp_γ u₀ w₀ huw₀] at hmem; exact hmem)
          have hsum_uw := congrArg (fun M : Matrix (Fin m) (Fin m) k => M u₀ w₀) hsum_w
          rw [Matrix.sum_apply, hspec u₀ w₀ (hsupp_γ u₀ w₀ huw₀)] at hsum_uw
          have hsingle : ∑ γ' ∈ s_w, f_w γ' u₀ w₀ = f_w γ u₀ w₀ :=
            Finset.sum_eq_single γ (fun γ' hγ' hne => by
              by_contra hne0
              exact hne (((PinMatrix.weight_iff T_k.t ht_k γ' (f_w γ')).mpr (hfw γ' hγ').2 u₀ w₀ hne0).symm.trans
                (hsupp_γ u₀ w₀ huw₀))) (fun hm => (hm hγ).elim)
          exact huw₀ (hsingle.symm.trans hsum_uw)
        have hγ_ne : γ ≠ 0 := fun h0 => FL.posRay_zero hα_ne (h0 ▸ hγ_ray)
        have hpos_γ := PinLines.positive (PinLines.geom hM_R) hγ_ne ⟨f_w γ, hfT, hf0, hfwγ⟩
        have hpos_α := PinLines.positive (PinLines.geom hM_R) hα_ne
          ⟨uR, ((PinLines.pin_iff ht_k).mp huR).2.1, fun h0 => hi0j0 (by rw [h0]; rfl), ((PinLines.pin_iff ht_k).mp huR).2.2⟩
        obtain ⟨a', b', ha', hb', hab'⟩ := hγ_ray
        have hγ_eq := FL.roots_reduced T_k (PinLines.geom hM_R).2.1 (PinLines.geom hM_R).1
          (fun {_} {_} hu => PinLines.full (PinLines.geom hM_R) hu)
          γ hpos_γ α hpos_α b' a' (by omega) (by omega) (by simpa [natCast_zsmul] using hab'.symm)
        rw [← hγ_eq]; exact hfwγ
    obtain ⟨c_sc, hc_sc⟩ := PinLines.same_root (PinLines.geom hM_R) hα_ne
      (fun h0 => hi0j0 (by rw [h0]; rfl))
      ((PinLines.pin_iff ht_k).mp huR).2.1 ((PinLines.pin_iff ht_k).mp huR).2.2 hA_tan hA_wt
    have hc0 : c_sc = 0 := by
      have h := congrArg (fun M : Matrix (Fin m) (Fin m) k => M i₀ j₀) hc_sc
      simp only [A, Matrix.of_apply, S_rest, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        ite_false, Matrix.smul_apply, smul_eq_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hi0j0
    have hA0 : A = 0 := by rw [hc_sc, hc0, zero_smul]
    funext j
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) k => M (e_rest j).1.1 (e_rest j).1.2) hA0
    simpa [A, (e_rest j).2] using h
  obtain ⟨rows, hrows_det⟩ := exists_row_minor_ne_zero M_rest hM_inj
  -- Step 3: Build the square polynomial system `F_a : Fin (N_rest + N_in) → MvPolynomial (Fin (N_rest + N_in)) OL`
  -- encoding `g_OL (rows i) = 0` and `unitEqs (e_in j) = 0`, fixing `X(true, i₀, j₀) = a` and `S_out = δ`!
  let N_tot : ℕ := N_rest + N_in
  let i_OL_OE : OL →+* v.valuationSubring :=
    { toFun := fun x => ⟨i_L_E (i_OL_L x), hi_OE x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hi_OL_OE_red : ∀ x : OL, red_OE (i_OL_OE x) = red x := fun x => (hred_compat x).symm
  have hS_in_ne : ∀ p ∈ S_in, p.1 ≠ p.2 := fun p hp heq => by
    have hray : w₂ p.1 - w₂ p.2 ∈ FL.posRay α := (Finset.mem_filter.mp hp).2
    rw [heq, sub_self] at hray; exact FL.posRay_zero hα_ne hray
  let sub_a : OL → Bool × Fin m × Fin m → MvPolynomial (Fin N_tot) OL := fun a z =>
    match z.1 with
    | true =>
      if h : z.2 ∈ S_rest then X (Fin.castAdd N_in (e_rest.symm ⟨z.2, h⟩))
      else if z.2 = (i₀, j₀) then C a
      else C (if z.2.1 = z.2.2 then 1 else 0)
    | false =>
      if h : z.2 ∈ S_in then X (Fin.natAdd N_rest (e_in.symm ⟨z.2, h⟩))
      else C (if z.2.1 = z.2.2 then 1 else 0)
  let E_poly : Fin m × Fin m → MvPolynomial (Bool × Fin m × Fin m) OL := fun p =>
    (∑ l : Fin m, X (true, p.1, l) * X (false, l, p.2)) - C (if p.1 = p.2 then 1 else 0)
  let F_a : OL → Fin N_tot → MvPolynomial (Fin N_tot) OL := fun a idx =>
    Fin.addCases
      (fun i => eval₂ C (sub_a a) (g_OL (rows i)))
      (fun j => eval₂ C (sub_a a) (E_poly (e_in j).1))
      idx
  -- Helper: evaluate `sub_a a` at `0` reduces mod `πL` to `matPt 1` whenever `πL ∣ a`.
  have hsub_zero_red : ∀ a : OL, πL ∣ a →
      (fun z => red (eval 0 (sub_a a z))) = matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ) := fun a ha => by
    have ha0 : red a = 0 := (hred_ker a).mpr ha
    funext ⟨bl, u, w⟩; cases bl
    · dsimp only [sub_a, matPt]
      by_cases h : (u, w) ∈ S_in
      · have hne := hS_in_ne (u, w) h
        simp [h, Matrix.one_apply_ne hne]
      · simp [h, Matrix.one_apply]
    · dsimp only [sub_a, matPt]
      by_cases hr : (u, w) ∈ S_rest
      · have hne := hS_in_ne (u, w) (Finset.mem_of_mem_erase hr)
        simp [hr, Matrix.one_apply_ne hne]
      · by_cases hi0 : (u, w) = (i₀, j₀)
        · have hne : i₀ ≠ j₀ := fun he => by
            rw [he, sub_self] at hw_i0j0; exact hα_ne hw_i0j0.symm
          have hpair : u = i₀ ∧ w = j₀ := Prod.mk.inj hi0
          rw [dif_neg hr, if_pos hi0, eval_C, ha0, hpair.1, hpair.2]; simp [Matrix.one_apply_ne hne]
        · rw [dif_neg hr, if_neg hi0, eval_C]; simp [Matrix.one_apply]
  have hred_ev0 : ∀ q : MvPolynomial (Fin N_tot) OL, red (eval 0 q) = eval₂Hom red 0 q := fun q => by
    have h := MvPolynomial.hom_eval₂ q (RingHom.id OL) red 0
    rw [RingHom.comp_id, show (fun i => red ((0 : Fin N_tot → OL) i)) = (0 : Fin N_tot → k) from
      funext fun _ => map_zero red] at h
    exact h
  have hF_res : ∀ a : OL, πL ∣ a → ∀ idx : Fin N_tot, πL ∣ eval 0 (F_a a idx) := fun a ha idx => by
    apply (hred_ker _).mp
    have hcomp : red (eval 0 (F_a a idx)) =
        eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
          (Fin.addCases (fun i => g_k (rows i)) (fun j => MvPolynomial.map red (E_poly (e_in j).1)) idx) := by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · dsimp only [F_a]; simp only [Fin.addCases_left]
        have h := MvPolynomial.hom_eval₂ (g_OL (rows i)) C (eval₂Hom red 0) (sub_a a)
        rw [show (eval₂Hom red 0).comp C = red from RingHom.ext fun c => by simp] at h
        rw [hred_ev0, h]
        have harg : (fun z => (eval₂Hom red 0) (sub_a a z)) = matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ) :=
          funext fun z => by rw [← hred_ev0]; exact congrFun (hsub_zero_red a ha) z
        rw [harg]
        have hmap : MvPolynomial.map red (g_OL (rows i)) = g_k (rows i) := rfl
        rw [← hmap, eval_map]
      · dsimp only [F_a]; simp only [Fin.addCases_right]
        have h := MvPolynomial.hom_eval₂ (E_poly (e_in j).1) C (eval₂Hom red 0) (sub_a a)
        rw [show (eval₂Hom red 0).comp C = red from RingHom.ext fun c => by simp] at h
        rw [hred_ev0, h]
        have harg : (fun z => (eval₂Hom red 0) (sub_a a z)) = matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ) :=
          funext fun z => by rw [← hred_ev0]; exact congrFun (hsub_zero_red a ha) z
        rw [harg, eval_map]
    rw [hcomp]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp only [Fin.addCases_left]
      have hmap : MvPolynomial.map red (g_OL (rows i)) = g_k (rows i) := rfl
      rw [← hmap, eval_map]
      have h0 := h1_J₂ (g_OL (rows i)) (hg_mem (rows i))
      have h1 := MvPolynomial.hom_eval₂ (g_OL (rows i)) (RingHom.id OL) red (matPt 1)
      rw [RingHom.comp_id] at h1
      have hpt : (fun z => red (matPt (1 : (Matrix (Fin m) (Fin m) OL)ˣ) z)) = matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ) :=
        funext fun ⟨bl, u, w⟩ => by cases bl <;> simp [matPt, Matrix.one_apply, apply_ite red]
      rw [hpt] at h1; rw [← h1]
      change red (eval (matPt 1) (g_OL (rows i))) = 0; rw [h0, map_zero]
    · dsimp only [E_poly]; simp only [Fin.addCases_right, map_sub, map_sum, map_mul, eval_X, eval_C, matPt,
        ite_true, Bool.false_eq_true, ite_false, Units.val_one,
        show (1 : (Matrix (Fin m) (Fin m) k)ˣ).inv = 1 from rfl, Matrix.one_apply]
      rw [Finset.sum_eq_single (e_in j).1.1
        (fun l _ hl => by simp [matPt, Matrix.one_apply_ne (Ne.symm hl)])
        (fun hm => (hm (Finset.mem_univ _)).elim)]
      by_cases h1 : (e_in j).1.1 = (e_in j).1.2 <;> simp [h1, map_one, map_zero, matPt, Matrix.one_apply]
  -- Chain rule for `pderiv idx (eval₂ C (sub_a a) p)` at `0`!
  have hjac_unit : ∀ a : OL, πL ∣ a → IsUnit (jacMat (F_a a) 0).det := fun a ha =>
    root_slice_jac_unit hπL red hred_ker ι_kd_OL ι_kd_k hcomm hred_surj S_in S_rest
      (fun _ hp => Finset.mem_of_mem_erase hp) e_in e_rest i₀ j₀ g_OL rows hrows_det a
      (sub_a a) rfl E_poly (fun _ => rfl) (F_a a) (fun _ => rfl) (hsub_zero_red a ha) hred_ev0
  -- Step 4: Rescale `U` to `OE`, normalize `(U''(t)).val i₀ j₀ = t`, match mod `m_OE` with `U_R`!
  obtain ⟨p, hp_ev, hp_wt⟩ := rootMap_poly_equivariant ht_E hU
  have hp_ne : ∃ x : E, p.val.map (Polynomial.eval x) ≠ 1 :=
    ⟨1, fun h1 => by
      obtain ⟨q, hq⟩ := hU.2.2.2.2.2.1
      have h01 : (1 : E) = 0 := (hq 1).symm.trans (by
        have h1' : (fun b : Fin m × Fin m => ((U 1).val).val b.1 b.2) = fun b => ((U 0).val).val b.1 b.2 := by
          rw [show ((U 1).val).val = 1 from (congrArg Units.val (hp_ev 1)).symm.trans h1,
            show ((U 0).val).val = 1 from congrArg Units.val hU.2.1]
        simpa [h1'] using hq 0)
      exact one_ne_zero h01⟩
  have hp0 : p.val.map (Polynomial.eval 0) = 1 := by
    simpa using congrArg Units.val ((hp_ev 0).trans hU.2.1)
  obtain ⟨hv_wt, hi_wt, a₀, i₁, j₁, d₁, hd₁, -, hval_eq, hv_le, hi_le⟩ :=
    scale_poly_unit_to_oe v w₂ α hα_ne p hp0 hp_ne hp_wt
  -- Wait: `p` rescaled by `a₀` gives `p'` over `OE` reducing mod `m_OE` to `U_R (lam * x)` with `lam ≠ 0`!
  let pv : Matrix (Fin m) (Fin m) (Polynomial v.valuationSubring) :=
    Matrix.of fun i j => ∑ d ∈ (p.val i j).support,
      Polynomial.monomial d ⟨(p.val i j).coeff d * (a₀ : E) ^ d, hv_le i j d⟩
  let pi : Matrix (Fin m) (Fin m) (Polynomial v.valuationSubring) :=
    Matrix.of fun i j => ∑ d ∈ (p.inv i j).support,
      Polynomial.monomial d ⟨(p.inv i j).coeff d * (a₀ : E) ^ d, hi_le i j d⟩
  have hred_eq_UR : ∃ lam : kˣ, ∀ x : v.valuationSubring, ∀ i j,
      red_OE (Polynomial.eval x (pv i j)) = (U_R ((lam : k) * red_OE x)).val.val i j := by
    have hpair : PinCheck.dot α β = 2 := ((hM_R.2.2.2.2.2.2 α β).mp hαβ).2.1
    have hred_R2' : ∀ (g : (Matrix (Fin m) (Fin m) E)ˣ), g ∈ G₂' →
      (hle : ∀ i j, v (g.val i j) ≤ 1) → (hlei : ∀ i j, v (g.inv i j) ≤ 1) →
      matRedOE v red_OE g hle hlei ∈ R₂ := by
      intro g hg hle hlei
      obtain ⟨g_k, hgk⟩ := hred_R2 g hg hle hlei
      have heq : matRedOE v red_OE g hle hlei = g_k.val :=
        Units.ext (Matrix.ext fun i j => (hgk i j).symm)
      rw [heq]; exact g_k.2
    obtain ⟨lam, hlam, _, _, _, _, _⟩ :=
      match_ray_to_oe_of_scaled v red_OE hred_OE_ker hred_OE_surj G₂' R₂ w₂ hred_R2'
        α β hα_ne hpair ht_k (fun _ => Set.mem_univ _) hU_R hray_R
        p hp_ev hp0 hv_wt a₀ hd₁ hval_eq hv_le hi_le
    exact ⟨lam, hlam⟩
  obtain ⟨lam, hlam_eq⟩ := hred_eq_UR
  -- Extract `lam_E := (p.val i₀ j₀).coeff 1 * a₀`: check `v(lam_E) = 1` from `red_OE lam_E = lam ≠ 0`!
  have hp_i0j0 : p.val i₀ j₀ = Polynomial.C ((p.val i₀ j₀).coeff 1) * Polynomial.X := by
    apply Polynomial.ext; intro d
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
    by_cases hd1 : d = 1
    · subst hd1; simp
    · simp only [ite_eq_right (Ne.symm hd1), mul_zero]
      by_contra hne
      have hwt := (hv_wt i₀ j₀ d hne).1
      rw [hw_i0j0] at hwt
      have hsm : ((d : ℤ) - 1) • α = 0 := by rw [sub_smul, one_smul, ← hwt, sub_self]
      have hd_eq : (d : ℤ) - 1 = 0 := (smul_eq_zero.mp hsm).resolve_right hα_ne
      omega
  have heval_scale : ∀ (M : Matrix (Fin m) (Fin m) (Polynomial E))
      (hle : ∀ i j d, v ((M i j).coeff d * (a₀ : E) ^ d) ≤ 1)
      (z : v.valuationSubring) (i j : Fin m),
      (Polynomial.eval z (∑ d ∈ (M i j).support,
        Polynomial.monomial d (⟨(M i j).coeff d * (a₀ : E) ^ d, hle i j d⟩ : v.valuationSubring))).val =
        Polynomial.eval ((a₀ : E) * z.val) (M i j) := fun M hle z i j => by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    change v.valuationSubring.subtype (∑ d ∈ (M i j).support,
      Polynomial.eval z (Polynomial.monomial d ⟨(M i j).coeff d * (a₀ : E) ^ d, hle i j d⟩)) = _
    rw [map_sum, Polynomial.eval_eq_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.eval_monomial]; dsimp only; rw [mul_pow]
    change ((M i j).coeff d * (a₀ : E) ^ d) * z.val ^ d = (M i j).coeff d * ((a₀ : E) ^ d * z.val ^ d)
    ring
  have hlamE_le : v ((p.val i₀ j₀).coeff 1 * (a₀ : E)) ≤ 1 := by
    simpa [pow_one] using hv_le i₀ j₀ 1
  have hlamE_red : red_OE ⟨(p.val i₀ j₀).coeff 1 * (a₀ : E), hlamE_le⟩ = lam.val := by
    have h1 := hlam_eq 1 i₀ j₀
    rw [map_one, mul_one, hUR_norm] at h1
    rw [← h1]; congr 1; apply Subtype.ext
    have h2 := heval_scale p.val hv_le 1 i₀ j₀
    rw [show (1 : v.valuationSubring).val = 1 from rfl, mul_one] at h2
    change _ = (Polynomial.eval 1 (pv i₀ j₀)).val
    dsimp only [pv]; rw [Matrix.of_apply]
    exact (h2.trans (by conv_lhs => rw [hp_i0j0]; simp)).symm
  have hlamE_v : v ((p.val i₀ j₀).coeff 1 * (a₀ : E)) = 1 := le_antisymm hlamE_le (by
    by_contra hlt; push Not at hlt
    exact lam.ne_zero (hlamE_red.symm.trans ((hred_OE_ker _).mpr hlt)))
  have hlamE_ne : (p.val i₀ j₀).coeff 1 * (a₀ : E) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hlamE_v; exact zero_ne_one hlamE_v
  let s_norm : Eˣ := (Units.mk0 ((p.val i₀ j₀).coeff 1) (left_ne_zero_of_mul hlamE_ne))⁻¹
  let p_val_norm : Matrix (Fin m) (Fin m) (Polynomial E) :=
    p.val.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (s_norm : E) * Polynomial.X))
  let p_inv_norm : Matrix (Fin m) (Fin m) (Polynomial E) :=
    p.inv.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (s_norm : E) * Polynomial.X))
  have hp_inv0 : p.inv.map (Polynomial.eval 0) = 1 := by
    have hm : p.val.map (Polynomial.eval 0) * p.inv.map (Polynomial.eval 0) = 1 := by
      rw [show p.val.map (Polynomial.eval 0) * p.inv.map (Polynomial.eval 0) =
        (p.val * p.inv).map (Polynomial.eval 0) from
        ((Polynomial.evalRingHom 0).mapMatrix.map_mul _ _).symm, p.val_inv]
      exact (Polynomial.evalRingHom 0).mapMatrix.map_one
    rwa [hp0, one_mul] at hm
  have hp_val_out : ∀ i j, (i, j) ∉ S_in → p.val i j = Polynomial.C (if i = j then (1 : E) else 0) := by
    intro i j hnot
    have hsupp : ∀ d, 0 < d → (p.val i j).coeff d = 0 := fun d hd => by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, 1, hd, one_pos, by
        rw [one_smul]; exact (hv_wt i j d hne).1.symm⟩)
    apply Polynomial.ext; intro d; cases d with
    | zero =>
      have h0 := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) hp0
      rw [Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero]
      exact h0.trans (Matrix.one_apply)
    | succ d => rw [Polynomial.coeff_C_succ, hsupp (d + 1) (Nat.succ_pos d)]
  have hp_inv_out : ∀ i j, (i, j) ∉ S_in → p.inv i j = Polynomial.C (if i = j then (1 : E) else 0) := by
    intro i j hnot
    have hsupp : ∀ d, 0 < d → (p.inv i j).coeff d = 0 := fun d hd => by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, 1, hd, one_pos, by
        rw [one_smul]; exact (hi_wt i j d hne).1.symm⟩)
    apply Polynomial.ext; intro d; cases d with
    | zero =>
      have h0 := congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) hp_inv0
      rw [Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero]
      exact h0.trans (Matrix.one_apply)
    | succ d => rw [Polynomial.coeff_C_succ, hsupp (d + 1) (Nat.succ_pos d)]
  have hp_norm_ev : ∀ (M : Matrix (Fin m) (Fin m) (Polynomial E)) (z : E) (i j : Fin m),
      Polynomial.eval z (M.map (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (s_norm : E) * Polynomial.X)) i j) =
        Polynomial.eval ((s_norm : E) * z) (M i j) := fun M z i j => by
    rw [Matrix.map_apply]
    change Polynomial.evalRingHom z (Polynomial.eval₂ Polynomial.C (Polynomial.C (s_norm : E) * Polynomial.X) (M i j)) = _
    rw [Polynomial.hom_eval₂,
      show (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id E from RingHom.ext fun r => by simp,
      show Polynomial.evalRingHom z (Polynomial.C (s_norm : E) * Polynomial.X) = (s_norm : E) * z by simp]
    rfl
  -- Step 5: For every `a ∈ πL * OL`, prove `p_val_norm(a)` agrees with the unique `mv_newton_lift`
  -- solution `x_a` in `OL`, hence lands in `i_L_E '' L`!
  have hpts_in_L : ∀ a : OL, πL ∣ a → ∀ i j : Fin m,
      ∃ y : L, i_L_E y = Polynomial.eval (i_L_E (i_OL_L a)) (p_val_norm i j) :=
    fun a ha =>
      root_pts_in_L hπL i_OL_L i_L_E v hi_OE red_OE hred_OE_ker red hred_ker hred_compat
        G₂' J₂_OL hJ₂_iff g_OL hg_mem rows S_in S_rest
        (fun _ hp => Finset.mem_of_mem_erase hp) hS_in_ne e_in e_rest i₀ j₀
        (fun i j hr hi0 hs => hr (Finset.mem_erase.mpr ⟨hi0, hs⟩))
        p hp0 hp_inv0 a₀ hv_le hi_le (fun x => by rw [hp_ev]; exact hU.2.2.2.1 x) rfl (U_R 0) hU_R.2.1 lam
        (fun x hx i j => by have h1 := hlam_eq x i j; rw [hx, mul_zero] at h1; exact h1)
        hp_i0j0 hp_val_out hp_inv_out heval_scale hlamE_le hlamE_v hlamE_ne s_norm rfl hp_norm_ev
        a ha (hF_res a ha) (hjac_unit a ha)
  -- Step 6: Lagrange interpolation on `D + 1` points `πL ^ (k + 1)` descends `p_val_norm` to `L[X]`,
  -- valuation bounds put all coeffs in `OL`, and `pU.inv(X) = pU.val(-X)` gives the unit in `M_m(OL[X])ˣ`!
  have hs_inv_eq : (s_norm : E)⁻¹ = (p.val i₀ j₀).coeff 1 := by
    change (((p.val i₀ j₀).coeff 1)⁻¹)⁻¹ = _; exact inv_inv _
  have hdesc_OL : ∀ i j : Fin m, ∃ q : Polynomial OL, q.map (i_L_E.comp i_OL_L) = p_val_norm i j :=
    descend_poly_mat_OL hπL i_OL_L i_L_E hi_OL_L v hL_OE p.val p_val_norm s_norm a₀
      (fun i j d => by
        dsimp only [p_val_norm]; rw [Matrix.map_apply]
        have heq_p : Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (s_norm : E) * Polynomial.X) (p.val i j) =
            ∑ e ∈ (p.val i j).support, Polynomial.monomial e ((p.val i j).coeff e * (s_norm : E) ^ e) := by
          change Polynomial.eval₂ Polynomial.C _ (p.val i j) = _
          rw [Polynomial.eval₂_eq_sum]
          exact Finset.sum_congr rfl fun e _ => by
            dsimp only
            rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
        rw [heq_p, show (∑ e ∈ (p.val i j).support,
            Polynomial.monomial e ((p.val i j).coeff e * (s_norm : E) ^ e)).coeff d =
            ∑ e ∈ (p.val i j).support,
              (Polynomial.monomial e ((p.val i j).coeff e * (s_norm : E) ^ e)).coeff d from
          map_sum (Polynomial.lcoeff E d) _ _]
        by_cases hd : d ∈ (p.val i j).support
        · rw [Finset.sum_eq_single d (fun e _ hne => by simp [Polynomial.coeff_monomial, hne])
            (fun hm => (hm hd).elim), Polynomial.coeff_monomial, Finsupp.single_eq_same]
        · rw [Finset.sum_eq_zero fun e he => by simp [Polynomial.coeff_monomial, show e ≠ d from fun h => hd (h ▸ he)],
            Polynomial.notMem_support_iff.mp hd, zero_mul])
      hv_le (by rwa [hs_inv_eq]) hpts_in_L
  choose q_OL hq_OL using hdesc_OL
  let M_val : Matrix (Fin m) (Fin m) (Polynomial OL) := Matrix.of q_OL
  let M_inv : Matrix (Fin m) (Fin m) (Polynomial OL) :=
    M_val.map (Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X))
  have hM_ev : ∀ x : E,
      (M_val.map (Polynomial.mapRingHom (i_L_E.comp i_OL_L))).map (Polynomial.eval x) =
        (U ((s_norm : E) * x)).val.val := fun x => Matrix.ext fun i j => by
    simp only [Matrix.map_apply, M_val, Matrix.of_apply, Polynomial.coe_mapRingHom, hq_OL i j]
    rw [hp_norm_ev p.val x i j]
    exact congrArg (fun M : (Matrix (Fin m) (Fin m) E)ˣ => M.val i j) (hp_ev ((s_norm : E) * x))
  have hMi_ev : ∀ x : E,
      (M_inv.map (Polynomial.mapRingHom (i_L_E.comp i_OL_L))).map (Polynomial.eval x) =
        (U ((s_norm : E) * x)).val.inv := fun x => Matrix.ext fun i j => by
    simp only [Matrix.map_apply, M_inv, M_val, Matrix.of_apply, Polynomial.coe_mapRingHom]
    have hev_neg : Polynomial.eval x
        (Polynomial.map (i_L_E.comp i_OL_L)
          (Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X) (q_OL i j))) =
        Polynomial.eval (-x) (p_val_norm i j) := by
      rw [← hq_OL i j, Polynomial.eval_map, Polynomial.eval_map]
      change Polynomial.eval₂ (i_L_E.comp i_OL_L) x
        (Polynomial.eval₂ Polynomial.C (-Polynomial.X) (q_OL i j)) = _
      change Polynomial.eval₂RingHom (i_L_E.comp i_OL_L) x
        (Polynomial.eval₂ Polynomial.C (-Polynomial.X) (q_OL i j)) = _
      rw [Polynomial.hom_eval₂,
        show (Polynomial.eval₂RingHom (i_L_E.comp i_OL_L) x).comp Polynomial.C = i_L_E.comp i_OL_L from
          RingHom.ext fun r => by simp,
        show Polynomial.eval₂RingHom (i_L_E.comp i_OL_L) x (-Polynomial.X) = -x by simp]
    rw [hev_neg, hp_norm_ev p.val (-x) i j]
    have h1 := congrArg (fun M : (Matrix (Fin m) (Fin m) E)ˣ => M.val i j) (hp_ev ((s_norm : E) * (-x)))
    have hneg : U ((s_norm : E) * (-x)) = (U ((s_norm : E) * x))⁻¹ := by
      rw [mul_neg]
      exact Subtype.ext (eq_inv_of_mul_eq_one_left (show (U (-((s_norm : E) * x))).val * (U ((s_norm : E) * x)).val = 1 by
        rw [← hU.2.2.1, neg_add_cancel, hU.2.1]))
    rw [hneg] at h1; exact h1
  have hinj_map : Function.Injective (i_L_E.comp i_OL_L) := hi_L_E.comp hi_OL_L
  have hmul1 : M_val * M_inv = 1 :=
    poly_mat_mul_eq_one (i_L_E.comp i_OL_L) hinj_map M_val M_inv fun x => by
      rw [show (Polynomial.evalRingHom x).mapMatrix (M_val.map (Polynomial.mapRingHom (i_L_E.comp i_OL_L))) =
          (U ((s_norm : E) * x)).val.val from hM_ev x,
        show (Polynomial.evalRingHom x).mapMatrix (M_inv.map (Polynomial.mapRingHom (i_L_E.comp i_OL_L))) =
          (U ((s_norm : E) * x)).val.inv from hMi_ev x]
      exact (U ((s_norm : E) * x)).val.val_inv
  have hmul2 : M_inv * M_val = 1 :=
    poly_mat_mul_eq_one (i_L_E.comp i_OL_L) hinj_map M_inv M_val fun x => by
      rw [show (Polynomial.evalRingHom x).mapMatrix (M_inv.map (Polynomial.mapRingHom (i_L_E.comp i_OL_L))) =
          (U ((s_norm : E) * x)).val.inv from hMi_ev x,
        show (Polynomial.evalRingHom x).mapMatrix (M_val.map (Polynomial.mapRingHom (i_L_E.comp i_OL_L))) =
          (U ((s_norm : E) * x)).val.val from hM_ev x]
      exact (U ((s_norm : E) * x)).val.inv_mul
  let pU : (Matrix (Fin m) (Fin m) (Polynomial OL))ˣ := ⟨M_val, M_inv, hmul1, hmul2⟩
  -- Prove `pU` reduces mod `πL` to `p_R` by equality on the infinite field `k` via `hred_OE_surj`!
  obtain ⟨p_R, hpR_ev, _⟩ := rootMap_poly_equivariant ht_k hU_R
  have hpU_red_poly : ∀ i j, Polynomial.map red (M_val i j) = p_R.val i j :=
    poly_red_eq_pR i_OL_L i_L_E v hi_OE red_OE hred_OE_surj red hred_compat p.val a₀ s_norm lam
      hv_le (by rwa [hs_inv_eq]) (by rwa [hs_inv_eq]) (by rwa [hs_inv_eq]) (by simpa [hs_inv_eq] using hlamE_red)
      heval_scale hp_norm_ev M_val hq_OL p_R.val (fun x => (U_R x).val.val)
      (fun x i j => congrArg (fun M : (Matrix (Fin m) (Fin m) k)ˣ => M.val i j) (hpR_ev x))
      hlam_eq
  refine ⟨pU, s_norm, fun x => Units.ext (Matrix.ext fun i j => ?_), fun x => Units.ext (Matrix.ext fun i j => ?_), ?_⟩
  · exact congrArg (fun M : Matrix (Fin m) (Fin m) E => M i j) (hM_ev x)
  · change Polynomial.eval x (Polynomial.map red (M_val i j)) = (U_R x).val.val i j
    rw [hpU_red_poly i j]
    exact congrArg (fun M : (Matrix (Fin m) (Fin m) k)ˣ => M.val i j) (hpR_ev x)
  · apply Polynomial.ext; intro d; apply hinj_map
    rw [← Polynomial.coeff_map, show Polynomial.map (i_L_E.comp i_OL_L) (M_val i₀ j₀) = p_val_norm i₀ j₀ from hq_OL i₀ j₀]
    have hpX : p_val_norm i₀ j₀ = Polynomial.X := by
      dsimp only [p_val_norm]; rw [Matrix.map_apply, hp_i0j0]
      change Polynomial.eval₂ Polynomial.C (Polynomial.C (s_norm : E) * Polynomial.X)
        (Polynomial.C ((p.val i₀ j₀).coeff 1) * Polynomial.X) = Polynomial.X
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, ← mul_assoc, ← Polynomial.C_mul]
      simp [s_norm, mul_inv_cancel₀ (left_ne_zero_of_mul hlamE_ne)]
    rw [hpX, Polynomial.coeff_X, Polynomial.coeff_X, apply_ite (i_L_E.comp i_OL_L)]
    simp

/-- For any pinned pair `(U, V, b)` over any field `K` (including char `2`!) with
`U(t).val i₀ j₀ = t` and exchange law `U(s) * V(t) = V(t / z) * b(z) * U(s / z)` for
`z = 1 + c * s * t`, we recover `c = -((U(1) * V(t) * U(-1)).val i₀ j₀).coeff 1`! -/
private lemma extract_pair_coeff {K : Type} [Field K] [Infinite K] {m r₂ : ℕ}
    (w₂ : Fin m → Fin r₂ → ℤ) (α β : Fin r₂ → ℤ) (hα_ne : α ≠ 0)
    (pU pV : (Matrix (Fin m) (Fin m) (Polynomial K))ˣ)
    (hU_add : ∀ x y : K, Units.map ((Polynomial.evalRingHom (x + y)).mapMatrix.toMonoidHom) pU =
      Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) pU *
      Units.map ((Polynomial.evalRingHom y).mapMatrix.toMonoidHom) pU)
    (hU_zero : pU.val.map (Polynomial.eval 0) = 1)
    (hV_zero : pV.val.map (Polynomial.eval 0) = 1)
    (hU_wt : ∀ i j d, (pU.val i j).coeff d ≠ 0 →
      w₂ i - w₂ j = (d : ℤ) • α ∧ (d = 0 → i = j ∧ (pU.val i j).coeff 0 = 1))
    (hV_wt : ∀ i j d, (pV.val i j).coeff d ≠ 0 →
      w₂ i - w₂ j = -((d : ℤ) • α) ∧ (d = 0 → i = j ∧ (pV.val i j).coeff 0 = 1))
    {i₀ j₀ : Fin m} (hw_i0j0 : w₂ i₀ - w₂ j₀ = α)
    (hU_norm : pU.val i₀ j₀ = Polynomial.X)
    (c : K)
    (hex : ∀ (s t : K) (z : Kˣ), z.val = 1 + c * s * t →
      Units.map ((Polynomial.evalRingHom s).mapMatrix.toMonoidHom) pU *
      Units.map ((Polynomial.evalRingHom t).mapMatrix.toMonoidHom) pV =
      Units.map ((Polynomial.evalRingHom (t / z.val)).mapMatrix.toMonoidHom) pV *
      torUnit w₂ (coEval β z) *
      Units.map ((Polynomial.evalRingHom (s / z.val)).mapMatrix.toMonoidHom) pU) :
    -((pU.val.map (fun q => Polynomial.C (q.eval 1)) * pV.val *
       pU.val.map (fun q => Polynomial.C (q.eval (-1)))) i₀ j₀).coeff 1 = c := by
  classical
  let Q : Polynomial K :=
    (pU.val.map (fun q => Polynomial.C (q.eval 1)) * pV.val *
     pU.val.map (fun q => Polynomial.C (q.eval (-1)))) i₀ j₀
  change -Q.coeff 1 = c
  let ht : Fin m → ℤ := fun i => PinCheck.dot (w₂ i) β
  let M₁ : ℕ := Finset.univ.sup fun q : Fin m × Fin m => (pV.val q.1 q.2).natDegree
  let M₂ : ℕ := Finset.univ.sup fun i : Fin m => (ht i).natAbs
  let M₃ : ℕ := Finset.univ.sup fun q : Fin m × Fin m => (pU.val q.1 q.2).natDegree
  let M : ℕ := M₁ + M₂ + M₃
  let Z : Polynomial K := 1 + Polynomial.C c * Polynomial.X
  have hZ0 : Z.coeff 0 = 1 := by simp [Z]
  have hZM0 : ∀ n : ℕ, (Z ^ n).coeff 0 = 1 := fun n => by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, hZ0, one_pow]
  have hi0_ne_j0 : i₀ ≠ j₀ := fun h => hα_ne (by rw [← hw_i0j0, h, sub_self])
  let vl : Fin m → Polynomial K := fun l =>
    ∑ d ∈ (pV.val i₀ l).support, Polynomial.C ((pV.val i₀ l).coeff d) * Polynomial.X ^ d * Z ^ (M₁ - d)
  let bl : Fin m → Polynomial K := fun l => Z ^ (M₂ + ht l).toNat
  let ul : Fin m → Polynomial K := fun l =>
    ∑ d ∈ (pU.val l j₀).support, Polynomial.C ((pU.val l j₀).coeff d) * (-Polynomial.C c * Polynomial.X) ^ d * Z ^ (M₃ - d)
  have hpoly_eq : Z ^ M * Q = ∑ l : Fin m, vl l * bl l * ul l := by
    apply sub_eq_zero.mp; by_contra hne
    have hinf : Set.Infinite {t : K | 1 + c * t ≠ 0} := by
      by_cases hc0 : c = 0
      · subst hc0; simpa using (Set.infinite_univ : Set.Infinite (Set.univ : Set K))
      · have hsub : Set.univ \ {-c⁻¹} ⊆ {t : K | 1 + c * t ≠ 0} := fun t ⟨_, ht⟩ h0 =>
          ht (by
            simp only [Set.mem_singleton_iff]
            have hct : c * t = -1 := eq_neg_of_add_eq_zero_right h0
            rw [← inv_mul_cancel_left₀ hc0 t, hct, mul_neg, mul_one])
        exact (Set.infinite_univ.sdiff (Set.finite_singleton (-c⁻¹))).mono hsub
    obtain ⟨t, ht_ne, ht_not⟩ := hinf.exists_notMem_finset (Z ^ M * Q - ∑ l : Fin m, vl l * bl l * ul l).roots.toFinset
    let z : Kˣ := Units.mk0 (1 + c * t) ht_ne
    have hz_val : z.val = 1 + c * t := rfl
    have hev_Z : Z.eval t = z.val := by simp [Z, hz_val]
    have h1 := hex 1 t z (by simp [hz_val])
    have h2 := congrArg (· * Units.map ((Polynomial.evalRingHom (-1)).mapMatrix.toMonoidHom) pU) h1
    have hU_mul : Units.map ((Polynomial.evalRingHom (1 / z.val)).mapMatrix.toMonoidHom) pU *
        Units.map ((Polynomial.evalRingHom (-1)).mapMatrix.toMonoidHom) pU =
        Units.map ((Polynomial.evalRingHom (-c * t / z.val)).mapMatrix.toMonoidHom) pU := by
      rw [← hU_add]; congr 1; field_simp [z.ne_zero]; rw [hz_val]; ring
    have h3 : (Units.map ((Polynomial.evalRingHom 1).mapMatrix.toMonoidHom) pU *
        Units.map ((Polynomial.evalRingHom t).mapMatrix.toMonoidHom) pV *
        Units.map ((Polynomial.evalRingHom (-1)).mapMatrix.toMonoidHom) pU).val i₀ j₀ =
        (Units.map ((Polynomial.evalRingHom (t / z.val)).mapMatrix.toMonoidHom) pV *
        torUnit w₂ (coEval β z) *
        Units.map ((Polynomial.evalRingHom (-c * t / z.val)).mapMatrix.toMonoidHom) pU).val i₀ j₀ := by
      have h' := congrArg (fun M : (Matrix (Fin m) (Fin m) K)ˣ => M.val i₀ j₀) h2
      have hL : Units.map ((Polynomial.evalRingHom 1).mapMatrix.toMonoidHom) pU *
          Units.map ((Polynomial.evalRingHom t).mapMatrix.toMonoidHom) pV *
          Units.map ((Polynomial.evalRingHom (-1)).mapMatrix.toMonoidHom) pU =
          Units.map ((Polynomial.evalRingHom (t / z.val)).mapMatrix.toMonoidHom) pV *
          torUnit w₂ (coEval β z) *
          Units.map ((Polynomial.evalRingHom (-c * t / z.val)).mapMatrix.toMonoidHom) pU := by
        rw [h2, mul_assoc, hU_mul]
      exact congrArg (fun M : (Matrix (Fin m) (Fin m) K)ˣ => M.val i₀ j₀) hL
    have heval_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → Polynomial K) (x : K),
        (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x := fun s g x =>
      map_sum (Polynomial.evalRingHom x) g s
    have hQ_ev : Q.eval t =
        (Units.map ((Polynomial.evalRingHom 1).mapMatrix.toMonoidHom) pU *
         Units.map ((Polynomial.evalRingHom t).mapMatrix.toMonoidHom) pV *
         Units.map ((Polynomial.evalRingHom (-1)).mapMatrix.toMonoidHom) pU).val i₀ j₀ := by
      have hmat : ∀ A B : Matrix (Fin m) (Fin m) (Polynomial K),
          (A * B).map (Polynomial.eval t) = A.map (Polynomial.eval t) * B.map (Polynomial.eval t) :=
        fun A B => (Polynomial.evalRingHom t).mapMatrix.map_mul A B
      have hhom : (pU.val.map (fun q => Polynomial.C (q.eval 1)) * pV.val *
          pU.val.map (fun q => Polynomial.C (q.eval (-1)))).map (Polynomial.eval t) =
          (pU.val.map (Polynomial.eval 1)) * (pV.val.map (Polynomial.eval t)) *
          (pU.val.map (Polynomial.eval (-1))) := by
        rw [hmat, hmat]
        congr 1; congr 1
        · ext i j; simp [Matrix.map_apply]
        · ext i j; simp [Matrix.map_apply]
      exact congrArg (fun M : Matrix (Fin m) (Fin m) K => M i₀ j₀) hhom
    have hRHS_ev : (∑ l : Fin m, vl l * bl l * ul l).eval t =
        z.val ^ M * (Units.map ((Polynomial.evalRingHom (t / z.val)).mapMatrix.toMonoidHom) pV *
          torUnit w₂ (coEval β z) *
          Units.map ((Polynomial.evalRingHom (-c * t / z.val)).mapMatrix.toMonoidHom) pU).val i₀ j₀ := by
      rw [heval_sum]
      change _ = z.val ^ M * (((pV.val.map (Polynomial.eval (t / z.val))) *
        Matrix.diagonal (fun l => ((∏ a, (z ^ β a) ^ w₂ l a : Kˣ) : K)) *
        (pU.val.map (Polynomial.eval (-c * t / z.val)))) i₀ j₀)
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_diagonal]
      have hvl : (vl l).eval t = z.val ^ M₁ * (pV.val i₀ l).eval (t / z.val) := by
        dsimp only [vl]; rw [heval_sum]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hev_Z]
        rw [Polynomial.eval_eq_sum]
        change _ = z.val ^ M₁ * ∑ d ∈ (pV.val i₀ l).support, (pV.val i₀ l).coeff d * (t / z.val) ^ d
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_le : d ≤ M₁ := (Polynomial.le_natDegree_of_mem_supp d hd).trans
          (Finset.le_sup (f := fun q : Fin m × Fin m => (pV.val q.1 q.2).natDegree) (Finset.mem_univ (i₀, l)))
        rw [div_pow, show z.val ^ M₁ = z.val ^ d * z.val ^ (M₁ - d) by
          rw [← pow_add, Nat.add_sub_cancel' hd_le]]
        field_simp [z.ne_zero]
      have hbl : (bl l).eval t = z.val ^ M₂ * ((∏ a, (z ^ β a) ^ w₂ l a : Kˣ) : K) := by
        simp only [bl, Polynomial.eval_pow, hev_Z]
        have hht_ge : 0 ≤ (M₂ : ℤ) + ht l := by
          have : (ht l).natAbs ≤ M₂ := Finset.le_sup (f := fun i => (ht i).natAbs) (Finset.mem_univ l)
          omega
        have hpz : ∀ (u : Finset (Fin r₂)) (g : Fin r₂ → ℤ), ∏ a ∈ u, z ^ g a = z ^ ∑ a ∈ u, g a := fun u g => by
          induction u using Finset.induction_on with
          | empty => simp
          | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
        have hprod : ((∏ a, (z ^ β a) ^ w₂ l a : Kˣ) : K) = z.val ^ (ht l) := by
          have : ∏ a, (z ^ β a) ^ w₂ l a = z ^ ht l := by
            simp_rw [← zpow_mul]; rw [hpz]
            congr 1; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
          rw [this, Units.val_zpow_eq_zpow_val]
        rw [hprod, ← zpow_natCast z.val, ← zpow_natCast z.val, ← zpow_add₀ z.ne_zero]
        congr 1; omega
      have hul : (ul l).eval t = z.val ^ M₃ * (pU.val l j₀).eval (-c * t / z.val) := by
        dsimp only [ul]; rw [heval_sum]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_neg, Polynomial.eval_X, hev_Z]
        rw [Polynomial.eval_eq_sum]
        change _ = z.val ^ M₃ * ∑ d ∈ (pU.val l j₀).support, (pU.val l j₀).coeff d * (-c * t / z.val) ^ d
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_le : d ≤ M₃ := (Polynomial.le_natDegree_of_mem_supp d hd).trans
          (Finset.le_sup (f := fun q : Fin m × Fin m => (pU.val q.1 q.2).natDegree) (Finset.mem_univ (l, j₀)))
        rw [div_pow, show z.val ^ M₃ = z.val ^ d * z.val ^ (M₃ - d) by
          rw [← pow_add, Nat.add_sub_cancel' hd_le]]
        field_simp [z.ne_zero]
      rw [Polynomial.eval_mul, Polynomial.eval_mul, hvl, hbl, hul]
      simp only [M, pow_add, Matrix.map_apply]; ring
    have hev0 : (Z ^ M * Q - ∑ l : Fin m, vl l * bl l * ul l).eval t = 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, hev_Z, hQ_ev, h3, hRHS_ev, sub_self]
    exact ht_not (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hev0))
  have hQ0 : Q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hmat : ∀ A B : Matrix (Fin m) (Fin m) (Polynomial K),
        (A * B).map (Polynomial.eval 0) = A.map (Polynomial.eval 0) * B.map (Polynomial.eval 0) :=
      fun A B => (Polynomial.evalRingHom 0).mapMatrix.map_mul A B
    have hhom : (pU.val.map (fun q => Polynomial.C (q.eval 1)) * pV.val *
        pU.val.map (fun q => Polynomial.C (q.eval (-1)))).map (Polynomial.eval 0) =
        (pU.val.map (Polynomial.eval 1)) * (pV.val.map (Polynomial.eval 0)) *
        (pU.val.map (Polynomial.eval (-1))) := by
      rw [hmat, hmat]
      congr 1
      · congr 1; ext i j; simp [Matrix.map_apply]
      · ext i j; simp [Matrix.map_apply]
    have hQev0 : Q.eval 0 = (Units.map ((Polynomial.evalRingHom 1).mapMatrix.toMonoidHom) pU *
        Units.map ((Polynomial.evalRingHom 0).mapMatrix.toMonoidHom) pV *
        Units.map ((Polynomial.evalRingHom (-1)).mapMatrix.toMonoidHom) pU).val i₀ j₀ :=
      congrArg (fun M : Matrix (Fin m) (Fin m) K => M i₀ j₀) hhom
    rw [hQev0, show Units.map ((Polynomial.evalRingHom 0).mapMatrix.toMonoidHom) pV = 1 from Units.ext hV_zero,
      mul_one, ← hU_add, show (1 : K) + -1 = 0 by ring]
    change (pU.val.map (Polynomial.eval 0)) i₀ j₀ = 0
    rw [hU_zero, Matrix.one_apply_ne hi0_ne_j0]
  have hLHS1 : (Z ^ M * Q).coeff 1 = Q.coeff 1 := by
    simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ, hZM0, hQ0]
  have hRHS1 : (∑ l : Fin m, vl l * bl l * ul l).coeff 1 = -c := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single i₀]
    · have hv_sup : ∀ d ∈ (pV.val i₀ i₀).support, d = 0 := fun d hd => by
        have hw := (hV_wt i₀ i₀ d (Polynomial.mem_support_iff.mp hd)).1
        rw [sub_self] at hw
        have := (smul_eq_zero.mp (neg_eq_zero.mp hw.symm)).resolve_right hα_ne; omega
      have hvl_eq : vl i₀ = Z ^ M₁ := by
        dsimp only [vl]
        by_cases h0s : 0 ∈ (pV.val i₀ i₀).support
        · rw [Finset.sum_eq_single 0 (fun d hd hne => (hne (hv_sup d hd)).elim) (fun hm => (hm h0s).elim)]
          have hc0 := (hV_wt i₀ i₀ 0 (Polynomial.mem_support_iff.mp h0s)).2 rfl |>.2
          simp [hc0]
        · have h := congrArg (fun M : Matrix (Fin m) (Fin m) K => M i₀ i₀) hV_zero
          simp only [Matrix.map_apply, Matrix.one_apply_eq, ← Polynomial.coeff_zero_eq_eval_zero,
            Polynomial.notMem_support_iff.mp h0s] at h
          exact (zero_ne_one h).elim
      have hM3_pos : 1 ≤ M₃ := by
        have h1 : (pU.val i₀ j₀).natDegree = 1 := by rw [hU_norm, Polynomial.natDegree_X]
        exact h1 ▸ Finset.le_sup (f := fun q : Fin m × Fin m => (pU.val q.1 q.2).natDegree) (Finset.mem_univ (i₀, j₀))
      have hul_eq : ul i₀ = (-Polynomial.C c * Polynomial.X) * Z ^ (M₃ - 1) := by
        dsimp only [ul]; rw [hU_norm, Polynomial.support_X, Finset.sum_singleton, Polynomial.coeff_X_one]
        simp
      rw [hvl_eq, hul_eq]
      have hre : Z ^ M₁ * bl i₀ * ((-Polynomial.C c * Polynomial.X) * Z ^ (M₃ - 1)) =
          Polynomial.X * ((-Polynomial.C c) * Z ^ (M₁ + (M₂ + ht i₀).toNat + (M₃ - 1))) := by
        simp only [bl, pow_add]; ring
      rw [hre, mul_comm Polynomial.X, Polynomial.coeff_mul_X, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero, hZ0, one_pow, mul_one]
    · intro l _ hl_ne
      by_cases hv0 : vl l = 0
      · simp [hv0]
      · have hdvd_v : Polynomial.X ∣ vl l := Finset.dvd_sum fun d hd => by
          have hd0 : d ≠ 0 := fun h0 => by
            subst h0
            exact hl_ne ((hV_wt i₀ l 0 (Polynomial.mem_support_iff.mp hd)).2 rfl).1.symm
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self Polynomial.X hd0) _) _
        have hdvd_u : Polynomial.X ∣ ul l := Finset.dvd_sum fun d hd => by
          have hd0 : d ≠ 0 := fun h0 => by
            subst h0
            have heq := ((hU_wt l j₀ 0 (Polynomial.mem_support_iff.mp hd)).2 rfl).1
            subst heq
            have hne_s : (pV.val i₀ l).support.Nonempty := by
              by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
              exact hv0 (by simp [vl, he])
            obtain ⟨d₁, hd₁⟩ := hne_s
            have hw1 := (hV_wt i₀ l d₁ (Polynomial.mem_support_iff.mp hd₁)).1
            rw [hw_i0j0] at hw1
            have hsm : ((d₁ : ℤ) + 1) • α = 0 := by
              rw [add_smul, one_smul]; exact add_eq_zero_iff_eq_neg.mpr (by rwa [eq_comm, neg_eq_iff_eq_neg] at hw1)
            have := (smul_eq_zero.mp hsm).resolve_right hα_ne; omega
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (dvd_pow (dvd_mul_left Polynomial.X (-Polynomial.C c)) hd0) _) _
        obtain ⟨q₁, hq₁⟩ := hdvd_v
        obtain ⟨q₂, hq₂⟩ := hdvd_u
        rw [hq₁, hq₂, show Polynomial.X * q₁ * bl l * (Polynomial.X * q₂) =
          (q₁ * bl l * q₂ * Polynomial.X) * Polynomial.X by ring,
          Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_zero]
    · intro hm; exact (hm (Finset.mem_univ i₀)).elim
  have hQ1 : Q.coeff 1 = -c := by rw [← hLHS1, hpoly_eq, hRHS1]
  rw [hQ1, neg_neg]

/-- Lift a matched opposite root pair `(U, V)` (normalized so `U_R(x).val i₀ j₀ = x` and
`V_R(x).val i₁ j₁ = x`) to integral polynomial units `(pU, pV)` in
`(Matrix (Fin m) (Fin m) (Polynomial OL))ˣ` with `sU * sV = 1` (exact exchange law over `E`!)
and reducing mod `πL` to `(U_R, V_R)`! -/
theorem lift_root_pair_OL
    {kd OL L E Γ₀ k : Type} [Field kd] [CommRing OL] [IsDomain OL]
    [IsDiscreteValuationRing OL] [IsAdicComplete (maximalIdeal OL) OL]
    [Field L] [Field E] [IsAlgClosed E] [LinearOrderedCommGroupWithZero Γ₀]
    [Field k] [IsAlgClosed k]
    {m r₂ c : ℕ} {πL : OL} (hπL : Irreducible πL)
    (i_OL_L : OL →+* L) (i_L_E : L →+* E)
    (hi_OL_L : Function.Injective i_OL_L) (hi_L_E : Function.Injective i_L_E)
    (v : Valuation E Γ₀)
    (hi_OE : ∀ x : OL, v (i_L_E (i_OL_L x)) ≤ 1)
    (hL_OE : ∀ x : L, v (i_L_E x) ≤ 1 → ∃ a : OL, i_OL_L a = x)
    (red_OE : v.valuationSubring →+* k)
    (hred_OE_ker : ∀ x : v.valuationSubring, red_OE x = 0 ↔ v x.val < 1)
    (hred_OE_surj : Function.Surjective red_OE)
    (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (hred_compat : ∀ x : OL, red x = red_OE ⟨i_L_E (i_OL_L x), hi_OE x⟩)
    (ι_kd_OL : kd →+* OL) (ι_kd_k : kd →+* k)
    (hcomm : ∀ z : kd, red (ι_kd_OL z) = ι_kd_k z)
    (hred_surj : ∀ z : OL, ∃ a : kd, red z = ι_kd_k a)
    (G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (R₂ : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (D₂ : Finset ((Fin r₂ → ℤ) × (Fin r₂ → ℤ)))
    (hM_G : PinBundle.Model G₂' w₂ D₂)
    (hM_R : PinBundle.Model R₂ w₂ D₂)
    (J₂_OL : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL))
    (hJ₂_iff : ∀ f, f ∈ J₂_OL ↔ ∀ g ∈ G₂', eval₂ (i_L_E.comp i_OL_L) (matPtL g) f = 0)
    (hJ₂_tf : ∀ f, C πL * f ∈ J₂_OL → f ∈ J₂_OL)
    (hunit_J₂ : ∀ q ∈ unitEqs OL m, q ∈ J₂_OL)
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k))
    (hfiber_eq : fiber = Ideal.map (MvPolynomial.map red) J₂_OL)
    (hvan_R : vanIdeal R₂ = fiber)
    (hred_R2 : ∀ (g : (Matrix (Fin m) (Fin m) E)ˣ), g ∈ G₂' →
      (hle : ∀ i j, v (g.val i j) ≤ 1) → (hlei : ∀ i j, v (g.inv i j) ≤ 1) →
      ∃ g_k : R₂, ∀ i j, g_k.val.val i j = red_OE ⟨g.val i j, hle i j⟩)
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_OL : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL)
    (D_kd : MvPolynomial (Bool × Fin m × Fin m) kd)
    (hg_mem : ∀ i, g_OL i ∈ J₂_OL)
    (hD_span : ∀ h ∈ fiber, ∃ M : ℕ,
      (MvPolynomial.map ι_kd_k D_kd) ^ M * h ∈
        Ideal.span (Set.range fun i => MvPolynomial.map red (g_OL i)))
    (hD_one : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ)) (MvPolynomial.map ι_kd_k D_kd) ≠ 0)
    (hjac_one : eval (matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ))
      (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map red (g_OL i))).det ≠ 0)
    (α β : Fin r₂ → ℤ) (hαβ : (α, β) ∈ D₂)
    {T_E : TorusChart r₂ G₂'} (ht_E : ∀ t, (T_E.t t).val = torUnit w₂ t)
    {T_k : TorusChart r₂ R₂} (ht_k : ∀ t, (T_k.t t).val = torUnit w₂ t)
    {uG : Matrix (Fin m) (Fin m) E} (huG : Orbit4.pinning G₂' w₂ α uG)
    {uR : Matrix (Fin m) (Fin m) k} (huR : Orbit4.pinning R₂ w₂ α uR)
    {vG : Matrix (Fin m) (Fin m) E} (hvG : Orbit4.pinning G₂' w₂ (-α) vG)
    {vR : Matrix (Fin m) (Fin m) k} (hvR : Orbit4.pinning R₂ w₂ (-α) vR)
    {U V : E → G₂'} (hFP_G : PinFlag.FullPair T_E w₂ α β uG U V)
    {U_R V_R : k → R₂} (hFP_R : PinFlag.FullPair T_k w₂ α β uR U_R V_R)
    {i₀ j₀ i₁ j₁ : Fin m} (hi0j0 : uR i₀ j₀ ≠ 0) (hi1j1 : vR i₁ j₁ ≠ 0)
    (cV_k : kˣ)
    (hUR_norm : ∀ x : k, (U_R x).val.val i₀ j₀ = x)
    (hVR_norm : ∀ x : k, (V_R x).val.val i₁ j₁ = (cV_k : k) * x) :
    ∃ (pU pV : (Matrix (Fin m) (Fin m) (Polynomial OL))ˣ) (s : Eˣ),
      (∀ x : E, Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom)
        (Units.map ((Polynomial.mapRingHom (i_L_E.comp i_OL_L)).mapMatrix.toMonoidHom) pU) =
          (U ((s : E) * x)).val) ∧
      (∀ x : E, Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom)
        (Units.map ((Polynomial.mapRingHom (i_L_E.comp i_OL_L)).mapMatrix.toMonoidHom) pV) =
          (V ((s⁻¹ : Eˣ) * x)).val) ∧
      (∀ x : k, Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom)
        (Units.map ((Polynomial.mapRingHom red).mapMatrix.toMonoidHom) pU) =
          (U_R x).val) ∧
      (∀ x : k, Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom)
        (Units.map ((Polynomial.mapRingHom red).mapMatrix.toMonoidHom) pV) =
          (V_R x).val) := by
  classical
  have hα_ne : α ≠ 0 := ((hM_R.2.2.2.2.2.2 α β).mp hαβ).1.1
  have hpair : PinCheck.dot α β = 2 := ((hM_R.2.2.2.2.2.2 α β).mp hαβ).2.1
  have hneg_mem : (-α, -β) ∈ D₂ := (hM_R.2.2.2.2.2.2 (-α) (-β)).mpr
    ⟨⟨neg_ne_zero.mpr hα_ne, vR, hvR⟩,
     by simpa [PinCheck.dot] using hpair,
     (PinTurns.turn U_R V_R 1).val, (PinTurns.turn U_R V_R 1).2, fun t => by
       have h1 := hFP_R.reflect 1 t
       have hval := congrArg Units.val h1
       have htk1 : T_k.t t = torUnit w₂ t := Units.ext (ht_k t)
       have htk2 : T_k.t (t * coEval β (wtEval α t)⁻¹) = torUnit w₂ (t * coEval β (wtEval α t)⁻¹) := Units.ext (ht_k _)
       rw [htk1, htk2] at hval
       have heq1 : (fun i => t i * coEval β (wtEval α t)⁻¹ i) =
           fun i => t i / (∏ j, t j ^ (-α j)) ^ (-β i) := by
         funext i
         rw [div_eq_mul_inv]; congr 1
         change (wtEval α t)⁻¹ ^ β i = ((∏ j, t j ^ (-α j)) ^ (-β i))⁻¹
         rw [zpow_neg, inv_inv, show (∏ j, t j ^ (-α j)) = (wtEval α t)⁻¹ by
           change _ = (∏ j, t j ^ α j)⁻¹; rw [← Finset.prod_inv_distrib]
           exact Finset.prod_congr rfl fun j _ => zpow_neg _ _]
       rw [show (t * coEval β (wtEval α t)⁻¹ : Fin r₂ → kˣ) = fun i => t i * coEval β (wtEval α t)⁻¹ i from rfl,
         heq1, Units.val_mul, Units.val_mul] at hval
       exact hval⟩
  have hw_i0j0 : w₂ i₀ - w₂ j₀ = α := ((PinMatrix.weight_iff T_k.t ht_k α uR).mpr ((PinLines.pin_iff ht_k).mp huR).2.2) i₀ j₀ hi0j0
  obtain ⟨pU, sU, hpU_E, hpU_k, hpU_X⟩ := lift_single_root_OL hπL i_OL_L i_L_E hi_OL_L hi_L_E v hi_OE hL_OE
    red_OE hred_OE_ker hred_OE_surj red hred_ker hred_compat ι_kd_OL ι_kd_k hcomm hred_surj
    G₂' R₂ w₂ D₂ hM_G hM_R J₂_OL hJ₂_iff hJ₂_tf hunit_J₂ fiber hfiber_eq hvan_R hred_R2
    cols g_OL D_kd hg_mem hD_span hD_one hjac_one α β hαβ ht_E ht_k huG huR hi0j0 hFP_G.pos hFP_R.pos hFP_R.data.pos hUR_norm
  let V_R_n : k → R₂ := fun x => V_R ((cV_k⁻¹ : kˣ).val * x)
  have hVRn_rm : RootMap T_k R₂ (-α) (fun x => (V_R_n x).val) :=
    ⟨hFP_R.neg.1, by simp [V_R_n, hFP_R.neg.2.1],
     fun x y => by simp only [V_R_n, mul_add]; exact hFP_R.neg.2.2.1 _ _,
     fun x => (V_R_n x).2,
     fun i j => by
       obtain ⟨p, hp⟩ := hFP_R.neg.2.2.2.2.1 i j
       exact ⟨p.comp (Polynomial.C (cV_k⁻¹ : kˣ).val * Polynomial.X), fun x => by
         rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
         exact hp _⟩,
     by
       obtain ⟨q, hq⟩ := hFP_R.neg.2.2.2.2.2.1
       exact ⟨MvPolynomial.C (cV_k : k) * q, fun x => by
         simp only [map_mul, MvPolynomial.eval_C, V_R_n]
         rw [hq ((cV_k⁻¹ : kˣ).val * x), ← mul_assoc, cV_k.mul_inv, one_mul]⟩,
     fun t x => by
       simp only [V_R_n]
       rw [show (cV_k⁻¹ : kˣ).val * ((wtEval (-α) t : k) * x) = (wtEval (-α) t : k) * ((cV_k⁻¹ : kˣ).val * x) by ring]
       exact hFP_R.neg.2.2.2.2.2.2 t _⟩
  have hVRn_ray : PinRigidity.Ray (PinRigidity.TSet R₂ w₂) V_R_n :=
    ⟨Subtype.ext (by simp [V_R_n, hFP_R.neg.2.1]),
     hFP_R.data.neg.poly.elim fun P hP => ⟨fun z => (P z).eval₂ MvPolynomial.C
       (fun _ => MvPolynomial.C (cV_k⁻¹ : kˣ).val * MvPolynomial.X ()), fun s z => by
         have h := hP (fun _ => (cV_k⁻¹ : kˣ).val * s ()) z
         have hev := MvPolynomial.hom_eval₂ (P z) MvPolynomial.C (MvPolynomial.eval s)
           (fun _ => MvPolynomial.C (cV_k⁻¹ : kˣ).val * MvPolynomial.X ())
         simp only [show (MvPolynomial.eval s).comp MvPolynomial.C = RingHom.id k from
           RingHom.ext fun r => by simp, map_mul, eval_C, eval_X] at hev
         exact hev.trans h⟩,
     fun a ha => by
       obtain ⟨t, ht, hsc⟩ := hFP_R.data.neg.scales a ha
       exact ⟨t, ht, fun s => by
         simp only [V_R_n]
         rw [show (cV_k⁻¹ : kˣ).val * (a * s) = a * ((cV_k⁻¹ : kˣ).val * s) by ring]
         exact hsc _⟩,
     fun W hW0 hWp hWs => by
       have hWs' : ∀ t ∈ PinRigidity.TSet R₂ w₂, ∀ a : k, PinRigidity.Scales V_R t a → PinRigidity.Scales W t a :=
         fun t ht a hsc => hWs t ht a fun s => by
           simp only [V_R_n]
           rw [show (cV_k⁻¹ : kˣ).val * (a * s) = a * ((cV_k⁻¹ : kˣ).val * s) by ring]
           exact hsc _
       obtain ⟨c, hc⟩ := hFP_R.data.neg.full W hW0 hWp hWs'
       exact ⟨(cV_k : k) * c, by simpa [V_R_n, cV_k.inv_mul] using hc⟩⟩
  have hVRn_norm : ∀ x : k, (V_R_n x).val.val i₁ j₁ = x := fun x => by
    simp [V_R_n, hVR_norm]
  obtain ⟨pV, sV, hpV_E, hpV_k, _⟩ := lift_single_root_OL hπL i_OL_L i_L_E hi_OL_L hi_L_E v hi_OE hL_OE
    red_OE hred_OE_ker hred_OE_surj red hred_ker hred_compat ι_kd_OL ι_kd_k hcomm hred_surj
    G₂' R₂ w₂ D₂ hM_G hM_R J₂_OL hJ₂_iff hJ₂_tf hunit_J₂ fiber hfiber_eq hvan_R hred_R2
    cols g_OL D_kd hg_mem hD_span hD_one hjac_one (-α) (-β) hneg_mem ht_E ht_k hvG hvR hi1j1 hFP_G.neg hVRn_rm hVRn_ray hVRn_norm
  let Q_OL : Polynomial OL :=
    (pU.val.map (fun q => Polynomial.C (q.eval 1)) * pV.val *
     pU.val.map (fun q => Polynomial.C (q.eval (-1)))) i₀ j₀
  let c_OL : OL := -Q_OL.coeff 1
  have hmap_Q : ∀ {K : Type} [Field K] (φ : OL →+* K),
      φ c_OL =
        -(((pU.val.map (Polynomial.mapRingHom φ)).map (fun q => Polynomial.C (q.eval 1)) *
          pV.val.map (Polynomial.mapRingHom φ) *
          (pU.val.map (Polynomial.mapRingHom φ)).map (fun q => Polynomial.C (q.eval (-1)))) i₀ j₀).coeff 1 := by
    intro K _ φ; dsimp only [c_OL, Q_OL]
    rw [map_neg, ← Polynomial.coeff_map]
    have hmul : (pU.val.map (fun q => Polynomial.C (q.eval 1)) * pV.val *
        pU.val.map (fun q => Polynomial.C (q.eval (-1)))).map (Polynomial.mapRingHom φ) =
      (pU.val.map (Polynomial.mapRingHom φ)).map (fun q => Polynomial.C (q.eval 1)) *
        pV.val.map (Polynomial.mapRingHom φ) *
        (pU.val.map (Polynomial.mapRingHom φ)).map (fun q => Polynomial.C (q.eval (-1))) := by
      rw [show ∀ A B : Matrix (Fin m) (Fin m) (Polynomial OL),
        (A * B).map (Polynomial.mapRingHom φ) =
          A.map (Polynomial.mapRingHom φ) * B.map (Polynomial.mapRingHom φ) from
        fun A B => (Polynomial.mapRingHom φ).mapMatrix.map_mul A B]
      rw [show ∀ A B : Matrix (Fin m) (Fin m) (Polynomial OL),
        (A * B).map (Polynomial.mapRingHom φ) =
          A.map (Polynomial.mapRingHom φ) * B.map (Polynomial.mapRingHom φ) from
        fun A B => (Polynomial.mapRingHom φ).mapMatrix.map_mul A B]
      congr 1; congr 1
      · refine Matrix.ext fun i j => ?_
        simp only [Matrix.map_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.eval_map]
        exact congrArg Polynomial.C (by
          change φ (Polynomial.eval₂ (RingHom.id OL) 1 (pU.val i j)) = Polynomial.eval₂ φ 1 (pU.val i j)
          rw [Polynomial.hom_eval₂, RingHom.comp_id, map_one])
      · refine Matrix.ext fun i j => ?_
        simp only [Matrix.map_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.eval_map]
        exact congrArg Polynomial.C (by
          change φ (Polynomial.eval₂ (RingHom.id OL) (-1) (pU.val i j)) = Polynomial.eval₂ φ (-1) (pU.val i j)
          rw [Polynomial.hom_eval₂, RingHom.comp_id, map_neg, map_one])
    have hmat := congrArg (fun M : Matrix (Fin m) (Fin m) (Polynomial K) => M i₀ j₀) hmul
    exact congrArg (fun p : Polynomial K => -p.coeff 1) hmat
  have hwt_of_eval : ∀ {K : Type} [Field K] [IsAlgClosed K] {G : Subgroup (Matrix (Fin m) (Fin m) K)ˣ}
      {T : TorusChart r₂ G} {γ : Fin r₂ → ℤ} (hγ : γ ≠ 0) (ht : ∀ t, (T.t t).val = torUnit w₂ t)
      {W : K → G} (hW : RootMap T G γ (fun x => (W x).val))
      (pW : (Matrix (Fin m) (Fin m) (Polynomial K))ˣ)
      (hpW : ∀ x : K, Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) pW = (W x).val),
      ∀ i j d, (pW.val i j).coeff d ≠ 0 →
        w₂ i - w₂ j = (d : ℤ) • γ ∧ (d = 0 → i = j ∧ (pW.val i j).coeff 0 = 1) := by
    intro K _ _ G T γ hγ ht W hW pW hpW
    have hp0 : pW.val.map (Polynomial.eval 0) = 1 := by simpa using congrArg Units.val ((hpW 0).trans hW.2.1)
    have hp_ne : ∃ x : K, pW.val.map (Polynomial.eval x) ≠ 1 :=
      ⟨1, fun h1 => by
        obtain ⟨q, hq⟩ := hW.2.2.2.2.2.1
        have h01 : (1 : K) = 0 := (hq 1).symm.trans (by
          have h1' : (fun b : Fin m × Fin m => ((W 1).val).val b.1 b.2) = fun b => ((W 0).val).val b.1 b.2 := by
            rw [show ((W 1).val).val = 1 from (congrArg Units.val (hpW 1)).symm.trans h1,
              show ((W 0).val).val = 1 from congrArg Units.val hW.2.1]
          simpa [h1'] using hq 0)
        exact one_ne_zero h01⟩
    have hp_wt : ∀ (s : Fin r₂ → Kˣ) (x : K),
        torUnit w₂ s * Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) pW * (torUnit w₂ s)⁻¹ =
          Units.map ((Polynomial.evalRingHom ((∏ l, (s l : K) ^ γ l) * x)).mapMatrix.toMonoidHom) pW := fun s x => by
      rw [hpW x, hpW _]; have h := hW.2.2.2.2.2.2 s x
      have hts : T.t s = torUnit w₂ s := Units.ext (ht s)
      rw [hts, show (wtEval γ s : K) = ∏ l : Fin r₂, (s l : K) ^ γ l by
        change (Units.coeHom K) (∏ l, s l ^ γ l) = _
        rw [map_prod]; exact Finset.prod_congr rfl fun l _ => Units.val_zpow_eq_zpow_val _ _] at h
      exact h
    let v0 : Valuation K (WithZero (Multiplicative ℤ)) :=
      { toFun := fun x => if x = 0 then 0 else 1
        map_zero' := ite_eq_left rfl
        map_one' := ite_eq_right one_ne_zero
        map_mul' := fun a b => by by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
        map_add_le_max' := fun a b => by
          by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hab : a + b = 0 <;> simp [ha, hb, hab] }
    exact (scale_poly_unit_to_oe v0 w₂ γ hγ pW hp0 hp_ne hp_wt).1
  have hwt_scale : ∀ {K : Type} [Field K] [IsAlgClosed K] {G : Subgroup (Matrix (Fin m) (Fin m) K)ˣ}
      {T : TorusChart r₂ G} {γ : Fin r₂ → ℤ} (hγ : γ ≠ 0) (ht : ∀ t, (T.t t).val = torUnit w₂ t)
      {W : K → G} (hW : RootMap T G γ (fun x => (W x).val)) (s : Kˣ)
      (pW : (Matrix (Fin m) (Fin m) (Polynomial K))ˣ)
      (hpW : ∀ x : K, Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) pW = (W ((s : K) * x)).val),
      ∀ i j d, (pW.val i j).coeff d ≠ 0 →
        w₂ i - w₂ j = (d : ℤ) • γ ∧ (d = 0 → i = j ∧ (pW.val i j).coeff 0 = 1) := by
    intro K _ _ G T γ hγ ht W hW s pW hpW
    have hp0 : pW.val.map (Polynomial.eval 0) = 1 := by
      have := hpW 0; rw [mul_zero] at this; simpa using congrArg Units.val (this.trans hW.2.1)
    have hp_ne : ∃ x : K, pW.val.map (Polynomial.eval x) ≠ 1 :=
      ⟨(s⁻¹ : Kˣ), fun h1 => by
        obtain ⟨q, hq⟩ := hW.2.2.2.2.2.1
        have h01 : (1 : K) = 0 := (hq 1).symm.trans (by
          have h1' : (fun b : Fin m × Fin m => ((W 1).val).val b.1 b.2) = fun b => ((W 0).val).val b.1 b.2 := by
            have := hpW (s⁻¹ : Kˣ); rw [show (s : K) * (s⁻¹ : Kˣ) = 1 from s.mul_inv] at this
            rw [show ((W 1).val).val = 1 from (congrArg Units.val this).symm.trans h1,
              show ((W 0).val).val = 1 from congrArg Units.val hW.2.1]
          simpa [h1'] using hq 0)
        exact one_ne_zero h01⟩
    have hp_wt : ∀ (t : Fin r₂ → Kˣ) (x : K),
        torUnit w₂ t * Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom) pW * (torUnit w₂ t)⁻¹ =
          Units.map ((Polynomial.evalRingHom ((∏ l, (t l : K) ^ γ l) * x)).mapMatrix.toMonoidHom) pW := fun t x => by
      rw [hpW x, hpW _, show (s : K) * ((∏ l, (t l : K) ^ γ l) * x) = (∏ l, (t l : K) ^ γ l) * ((s : K) * x) by ring]
      have h := hW.2.2.2.2.2.2 t ((s : K) * x)
      have hts : T.t t = torUnit w₂ t := Units.ext (ht t)
      rw [hts, show (wtEval γ t : K) = ∏ l : Fin r₂, (t l : K) ^ γ l by
        change (Units.coeHom K) (∏ l, t l ^ γ l) = _
        rw [map_prod]; exact Finset.prod_congr rfl fun l _ => Units.val_zpow_eq_zpow_val _ _] at h
      exact h
    let v0 : Valuation K (WithZero (Multiplicative ℤ)) :=
      { toFun := fun x => if x = 0 then 0 else 1
        map_zero' := ite_eq_left rfl
        map_one' := ite_eq_right one_ne_zero
        map_mul' := fun a b => by by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
        map_add_le_max' := fun a b => by
          by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hab : a + b = 0 <;> simp [ha, hb, hab] }
    exact (scale_poly_unit_to_oe v0 w₂ γ hγ pW hp0 hp_ne hp_wt).1
  have hex_E : ∀ (s t : E) (z : Eˣ), z.val = 1 + ((sU * sV : Eˣ) : E) * s * t →
      Units.map ((Polynomial.evalRingHom s).mapMatrix.toMonoidHom) (Units.map ((Polynomial.mapRingHom (i_L_E.comp i_OL_L)).mapMatrix.toMonoidHom) pU) *
      Units.map ((Polynomial.evalRingHom t).mapMatrix.toMonoidHom) (Units.map ((Polynomial.mapRingHom (i_L_E.comp i_OL_L)).mapMatrix.toMonoidHom) pV) =
      Units.map ((Polynomial.evalRingHom (t / z.val)).mapMatrix.toMonoidHom) (Units.map ((Polynomial.mapRingHom (i_L_E.comp i_OL_L)).mapMatrix.toMonoidHom) pV) *
      torUnit w₂ (coEval β z) *
      Units.map ((Polynomial.evalRingHom (s / z.val)).mapMatrix.toMonoidHom) (Units.map ((Polynomial.mapRingHom (i_L_E.comp i_OL_L)).mapMatrix.toMonoidHom) pU) := by
    intro s t z hz
    rw [hpU_E s, hpV_E t, hpV_E (t / z.val), hpU_E (s / z.val)]
    have h := PinTurns.exchange
      (U := fun x => (U x).val) (V := fun x => (V x).val)
      ⟨hFP_G.pos.2.1, fun x y => (hFP_G.pos.2.2.1 x y).symm⟩
      ⟨hFP_G.neg.2.1, fun x y => (hFP_G.neg.2.2.1 x y).symm⟩
      (b := corootHom w₂ β)
      (fun z' x => by
        have h1 := hFP_G.pos.2.2.2.2.2.2 (coEval β z') x
        have hpz : ∀ (u : Finset (Fin r₂)), ∏ a ∈ u, z' ^ (β a * α a) = z' ^ (∑ a ∈ u, β a * α a) := fun u => by
          induction u using Finset.induction_on with
          | empty => simp
          | insert a u ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
        have hwt : wtEval α (coEval β z') = z' ^ 2 := by
          rw [eval_pair, show pairing α β = PinCheck.dot α β from rfl, hpair,
            show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
        rw [hwt, show T_E.t (coEval β z') = corootHom w₂ β z' from Units.ext (ht_E _)] at h1
        exact mul_inv_eq_iff_eq_mul.mp h1)
      (fun q r => by
        have h1 := congrArg Subtype.val (hFP_G.ratio q r)
        change PinTurns.turn (fun x => (U x).val) (fun x => (V x).val) q =
          T_E.t (coEval β (q / r)) * PinTurns.turn (fun x => (U x).val) (fun x => (V x).val) r at h1
        rwa [show T_E.t (coEval β (q / r)) = corootHom w₂ β (q / r) from Units.ext (ht_E _)] at h1)
      ((sU : E) * s) ((sV : E) * t) z (by rw [hz]; simp only [Units.val_mul]; ring)
    simpa [mul_div_assoc, corootHom] using h
  have hex_k : ∀ (s t : k) (z : kˣ), z.val = 1 + (cV_k⁻¹ : kˣ).val * s * t →
      Units.map ((Polynomial.evalRingHom s).mapMatrix.toMonoidHom) (Units.map ((Polynomial.mapRingHom red).mapMatrix.toMonoidHom) pU) *
      Units.map ((Polynomial.evalRingHom t).mapMatrix.toMonoidHom) (Units.map ((Polynomial.mapRingHom red).mapMatrix.toMonoidHom) pV) =
      Units.map ((Polynomial.evalRingHom (t / z.val)).mapMatrix.toMonoidHom) (Units.map ((Polynomial.mapRingHom red).mapMatrix.toMonoidHom) pV) *
      torUnit w₂ (coEval β z) *
      Units.map ((Polynomial.evalRingHom (s / z.val)).mapMatrix.toMonoidHom) (Units.map ((Polynomial.mapRingHom red).mapMatrix.toMonoidHom) pU) := by
    intro s t z hz
    rw [hpU_k s, hpV_k t, hpV_k (t / z.val), hpU_k (s / z.val)]
    have h := PinTurns.exchange
      (U := fun x => (U_R x).val) (V := fun x => (V_R x).val)
      ⟨hFP_R.pos.2.1, fun x y => (hFP_R.pos.2.2.1 x y).symm⟩
      ⟨hFP_R.neg.2.1, fun x y => (hFP_R.neg.2.2.1 x y).symm⟩
      (b := corootHom w₂ β)
      (fun z' x => by
        have h1 := hFP_R.pos.2.2.2.2.2.2 (coEval β z') x
        have hwt : wtEval α (coEval β z') = z' ^ 2 := by
          rw [eval_pair, show pairing α β = PinCheck.dot α β from rfl, hpair,
            show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
        rw [hwt, show T_k.t (coEval β z') = corootHom w₂ β z' from Units.ext (ht_k _)] at h1
        exact mul_inv_eq_iff_eq_mul.mp h1)
      (fun q r => by
        have h1 := congrArg Subtype.val (hFP_R.ratio q r)
        change PinTurns.turn (fun x => (U_R x).val) (fun x => (V_R x).val) q =
          T_k.t (coEval β (q / r)) * PinTurns.turn (fun x => (U_R x).val) (fun x => (V_R x).val) r at h1
        rwa [show T_k.t (coEval β (q / r)) = corootHom w₂ β (q / r) from Units.ext (ht_k _)] at h1)
      s ((cV_k⁻¹ : kˣ).val * t) z (by rw [hz]; ring)
    simpa [V_R_n, mul_div_assoc, corootHom] using h
  have hc_E : i_L_E (i_OL_L c_OL) = ((sU * sV : Eˣ) : E) := by
    have h := extract_pair_coeff w₂ α β hα_ne
      (Units.map ((Polynomial.mapRingHom (i_L_E.comp i_OL_L)).mapMatrix.toMonoidHom) pU)
      (Units.map ((Polynomial.mapRingHom (i_L_E.comp i_OL_L)).mapMatrix.toMonoidHom) pV)
      (fun x y => by rw [hpU_E, hpU_E, hpU_E, mul_add]; exact hFP_G.pos.2.2.1 _ _)
      (by have := hpU_E 0; rw [mul_zero] at this; simpa using congrArg Units.val (this.trans hFP_G.pos.2.1))
      (by have := hpV_E 0; rw [mul_zero] at this; simpa using congrArg Units.val (this.trans hFP_G.neg.2.1))
      (hwt_scale hα_ne ht_E hFP_G.pos sU _ hpU_E)
      (fun i j d hne => let ⟨h1, h2⟩ := hwt_scale (neg_ne_zero.mpr hα_ne) ht_E hFP_G.neg sV _ hpV_E i j d hne
        ⟨by simpa [smul_neg] using h1, h2⟩)
      hw_i0j0
      (by change Polynomial.map (i_L_E.comp i_OL_L) (pU.val i₀ j₀) = Polynomial.X; rw [hpU_X, Polynomial.map_X])
      ((sU * sV : Eˣ) : E) hex_E
    exact (hmap_Q (i_L_E.comp i_OL_L)).trans h
  have hc_k : red c_OL = (cV_k⁻¹ : kˣ).val := by
    have h := extract_pair_coeff w₂ α β hα_ne
      (Units.map ((Polynomial.mapRingHom red).mapMatrix.toMonoidHom) pU)
      (Units.map ((Polynomial.mapRingHom red).mapMatrix.toMonoidHom) pV)
      (fun x y => by rw [hpU_k, hpU_k, hpU_k]; exact hFP_R.pos.2.2.1 _ _)
      (by simpa using congrArg Units.val ((hpU_k 0).trans hFP_R.pos.2.1))
      (by simpa using congrArg Units.val ((hpV_k 0).trans hVRn_rm.2.1))
      (hwt_of_eval hα_ne ht_k hFP_R.pos _ hpU_k)
      (fun i j d hne => let ⟨h1, h2⟩ := hwt_of_eval (neg_ne_zero.mpr hα_ne) ht_k hVRn_rm _ hpV_k i j d hne
        ⟨by simpa [smul_neg] using h1, h2⟩)
      hw_i0j0
      (by change Polynomial.map red (pU.val i₀ j₀) = Polynomial.X; rw [hpU_X, Polynomial.map_X])
      (cV_k⁻¹ : kˣ).val hex_k
    exact (hmap_Q red).trans h
  have hc_unit : IsUnit c_OL := by
    by_contra hnu
    have hmem : c_OL ∈ maximalIdeal OL := (mem_maximalIdeal _).mpr hnu
    rw [hπL.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
    have h0 := (hred_ker c_OL).mpr hmem
    rw [hc_k] at h0; exact cV_k⁻¹.ne_zero h0
  let cU : OLˣ := hc_unit.unit
  have hcU_E : i_L_E (i_OL_L (cU⁻¹ : OLˣ).val) = ((sU * sV : Eˣ)⁻¹ : Eˣ).val := by
    rw [Units.val_inv_eq_inv_val]
    apply eq_inv_of_mul_eq_one_left
    rw [← hc_E, ← map_mul, ← map_mul, show (cU⁻¹ : OLˣ).val * c_OL = 1 by
      rw [show c_OL = cU.val from hc_unit.unit_spec.symm]; exact cU.inv_mul, map_one, map_one]
  have hcU_k : red (cU⁻¹ : OLˣ).val = (cV_k : k) := by
    have h1 : red (cU⁻¹ : OLˣ).val * (cV_k⁻¹ : kˣ).val = 1 := by
      rw [← hc_k, ← map_mul, show (cU⁻¹ : OLˣ).val * c_OL = 1 by
        rw [show c_OL = cU.val from hc_unit.unit_spec.symm]; exact cU.inv_mul, map_one]
    exact mul_right_cancel₀ cV_k⁻¹.ne_zero (h1.trans cV_k.mul_inv.symm)
  let sc : Polynomial OL →+* Polynomial OL :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (cU⁻¹ : OLˣ).val * Polynomial.X)
  let pV' : (Matrix (Fin m) (Fin m) (Polynomial OL))ˣ := Units.map sc.mapMatrix.toMonoidHom pV
  refine ⟨pU, pV', sU, hpU_E, fun x => ?_, hpU_k, fun x => ?_⟩
  · have hsc_ev : ∀ {K : Type} [Field K] (φ : OL →+* K) (y : K),
        Units.map ((Polynomial.evalRingHom y).mapMatrix.toMonoidHom)
          (Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) pV') =
        Units.map ((Polynomial.evalRingHom (φ (cU⁻¹ : OLˣ).val * y)).mapMatrix.toMonoidHom)
          (Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) pV) := fun φ y =>
      Units.ext (Matrix.ext fun i j => by
        change Polynomial.eval y (Polynomial.map φ (sc (pV.val i j))) =
          Polynomial.eval (φ (cU⁻¹ : OLˣ).val * y) (Polynomial.map φ (pV.val i j))
        rw [Polynomial.eval_map, Polynomial.eval_map]
        change Polynomial.eval₂RingHom φ y (Polynomial.eval₂ Polynomial.C (Polynomial.C (cU⁻¹ : OLˣ).val * Polynomial.X) (pV.val i j)) = _
        rw [Polynomial.hom_eval₂,
          show (Polynomial.eval₂RingHom φ y).comp Polynomial.C = φ from RingHom.ext fun r => by simp,
          show Polynomial.eval₂RingHom φ y (Polynomial.C (cU⁻¹ : OLˣ).val * Polynomial.X) = φ (cU⁻¹ : OLˣ).val * y by simp])
    rw [hsc_ev (i_L_E.comp i_OL_L) x, hpV_E]
    refine congrArg (fun z : E => (V z).val) ?_
    change (sV : E) * ((i_L_E.comp i_OL_L) (cU⁻¹ : OLˣ).val * x) = ((sU⁻¹ : Eˣ) : E) * x
    rw [show (i_L_E.comp i_OL_L) (cU⁻¹ : OLˣ).val = i_L_E (i_OL_L (cU⁻¹ : OLˣ).val) from rfl,
      hcU_E, show ((sU * sV : Eˣ)⁻¹ : Eˣ).val = sV.val⁻¹ * sU.val⁻¹ by simp [mul_inv_rev],
      Units.val_inv_eq_inv_val, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ sV.ne_zero, one_mul]
  · have hsc_ev : Units.map ((Polynomial.evalRingHom x).mapMatrix.toMonoidHom)
        (Units.map ((Polynomial.mapRingHom red).mapMatrix.toMonoidHom) pV') =
      Units.map ((Polynomial.evalRingHom (red (cU⁻¹ : OLˣ).val * x)).mapMatrix.toMonoidHom)
        (Units.map ((Polynomial.mapRingHom red).mapMatrix.toMonoidHom) pV) :=
      Units.ext (Matrix.ext fun i j => by
        change Polynomial.eval x (Polynomial.map red (sc (pV.val i j))) =
          Polynomial.eval (red (cU⁻¹ : OLˣ).val * x) (Polynomial.map red (pV.val i j))
        rw [Polynomial.eval_map, Polynomial.eval_map]
        change Polynomial.eval₂RingHom red x (Polynomial.eval₂ Polynomial.C (Polynomial.C (cU⁻¹ : OLˣ).val * Polynomial.X) (pV.val i j)) = _
        rw [Polynomial.hom_eval₂,
          show (Polynomial.eval₂RingHom red x).comp Polynomial.C = red from RingHom.ext fun r => by simp,
          show Polynomial.eval₂RingHom red x (Polynomial.C (cU⁻¹ : OLˣ).val * Polynomial.X) = red (cU⁻¹ : OLˣ).val * x by simp])
    rw [hsc_ev, hcU_k, hpV_k]; simp [V_R_n, ← mul_assoc, cV_k.inv_mul]

end
end V4UMPA
