-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.TorusLiftG.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 c0c4082feedaeef42f88cd05ce721564d2fdfa83ae2b8e5a94be95280404c5a7.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.TorusLiftF

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

private lemma lift_order_step
    {p t m r₂ N₁ N' : ℕ} [Fact p.Prime] (_ht : 0 < t)
    {OL_u OL'' E k : Type} [CommRing OL_u] [CommRing OL'']
    [IsDomain OL''] [IsDiscreteValuationRing OL'']
    [IsAdicComplete (maximalIdeal OL'') OL'']
    [Field E] [Field k] [CharP k p]
    (hN₁_pos : 0 < N₁) (hN'_pos : 0 < N')
    (hN₁_cop : Nat.Coprime N₁ p) (hN'_cop : Nat.Coprime N' p)
    (hN₁_dvd_N' : N₁ ∣ N')
    (incl_u : OL_u →+* E) (incl'' : OL'' →+* E) (hincl''_inj : Function.Injective incl'')
    (ι_u_'' : OL_u →+* OL'') (hι_incl : ∀ x, incl'' (ι_u_'' x) = incl_u x)
    (red_u : OL_u →+* k) (red'' : OL'' →+* k)
    (hred_compat : ∀ x, red'' (ι_u_'' x) = red_u x)
    (π_u : OL_u) (π'' : OL'') (_hπ_eq : ι_u_'' π_u = π'') (hπ''_irr : Irreducible π'')
    (hredu_ker : ∀ x : OL_u, red_u x = 0 ↔ π_u ∣ x)
    (hred''_ker : ∀ x : OL'', red'' x = 0 ↔ π'' ∣ x)
    (G₂ G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (J'' : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL''))
    (hG₂_cut'' : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
      g ∈ G₂ ↔ ∀ f ∈ J'', eval₂ incl'' (matPtL g) f = 0)
    (hJ''_iff : ∀ f, f ∈ J'' ↔ ∀ g ∈ G₂, eval₂ incl'' (matPtL g) f = 0)
    (hTang'' :
      (∀ (l : ℕ) (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) OL''),
        GmemOfIdeal π'' J'' (l + 1) (unitOneAdd (t := π'' ^ l)
          (by rw [hπ''_irr.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self _ (by omega)) A) →
        gLieOfIdeal π'' J'' A) ∧
      (∀ (l : ℕ) (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) OL''),
        gLieOfIdeal π'' J'' A →
        GmemOfIdeal π'' J'' (l + 1) (unitOneAdd (t := π'' ^ l)
          (by rw [hπ''_irr.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self _ (by omega)) A)))
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hw_sep₁ : ∀ i j : Fin m, (∀ a : Fin r₂, (N₁ : ℤ) ∣ w₂ i a - w₂ j a) → w₂ i = w₂ j)
    (u : (Matrix (Fin m) (Fin m) OL_u)ˣ)
    (hu_cong : MatCong π_u u.val 1)
    (hG₂'_eq : G₂' = G₂.map (MulAut.conj (Units.map incl_u.mapMatrix.toMonoidHom u)).toMonoidHom)
    (ζ₁_OL : OL_uˣ) (ζ₁_k : kˣ)
    (hζ₁_OL_pow : ζ₁_OL ^ N₁ = 1) (hζ₁_OL_red : red_u ζ₁_OL.val = ζ₁_k.val)
    (hζ₁_ord_k : ∀ s : ℕ, ζ₁_k.val ^ s = 1 ↔ N₁ ∣ s)
    (ζ'_OL'' : OL''ˣ) (ζ'_k : kˣ)
    (hζ'_OL_pow : ζ'_OL'' ^ N' = 1) (hζ'_OL_red : red'' ζ'_OL''.val = ζ'_k.val)
    (hζ'_ord_E : ∀ s : ℕ, (incl'' ζ'_OL''.val) ^ s = 1 ↔ N' ∣ s)
    (r₀ : ℕ) (hr₀ : ζ'_OL'' ^ ((N' / N₁) * r₀) = Units.map ι_u_''.toMonoidHom ζ₁_OL)
    (ρ₁ : Multiplicative (Fin r₂ → ZMod N₁) →* (Matrix (Fin m) (Fin m) OL_u)ˣ)
    (hρ₁_G : ∀ g, Units.map incl_u.mapMatrix.toMonoidHom (ρ₁ g) ∈ G₂)
    (hρ₁_red : ∀ g : Fin r₂ → ZMod N₁, ∀ i j,
      red_u ((ρ₁ (Multiplicative.ofAdd g)).val i j) =
        (torUnit w₂ (fun a => ζ₁_k ^ (g a).val)).val i j)
    (hu_conj : ∀ g : Multiplicative (Fin r₂ → ZMod N₁),
      u * ρ₁ g * u⁻¹ = torUnit w₂ (fun a => ζ₁_OL ^ (Multiplicative.toAdd g a).val))
    (ρ' : Multiplicative (Fin r₂ → ZMod N') →* (Matrix (Fin m) (Fin m) OL'')ˣ)
    (hρ'_G : ∀ g, Units.map incl''.mapMatrix.toMonoidHom (ρ' g) ∈ G₂)
    (hρ'_red : ∀ g : Fin r₂ → ZMod N', ∀ i j,
      red'' ((ρ' (Multiplicative.ofAdd g)).val i j) =
        (torUnit w₂ (fun a => ζ'_k ^ (g a).val)).val i j) :
    ∃ ζE : Eˣ,
      (∀ s : ℕ, (ζE : E) ^ s = 1 ↔ N' ∣ s) ∧
      ∀ t_vec : Fin r₂ → Eˣ,
        (∀ a, t_vec a ^ N' = 1) → torUnit w₂ t_vec ∈ G₂' := by
  haveI : NeZero N₁ := ⟨hN₁_pos.ne'⟩
  haveI : NeZero N' := ⟨hN'_pos.ne'⟩
  let ζ'E : Eˣ := Units.map incl''.toMonoidHom ζ'_OL''
  let emb_add : (Fin r₂ → ZMod N₁) →+ (Fin r₂ → ZMod N') :=
    { toFun := fun g a => (((N' / N₁) * r₀ * (g a).val : ℕ) : ZMod N')
      map_zero' := by funext a; simp
      map_add' := fun g₁ g₂ => by
        funext a; simp only [Pi.add_apply, ZMod.val_add, ← Nat.cast_add, ← mul_add]
        rw [show (N' / N₁) * r₀ * ((g₁ a).val + (g₂ a).val) =
            (N' / N₁) * r₀ * Nat.mod ((g₁ a).val + (g₂ a).val) N₁ +
            N' * (r₀ * (((g₁ a).val + (g₂ a).val) / N₁)) by
          have hd := Nat.div_add_mod ((g₁ a).val + (g₂ a).val) N₁
          have hk := Nat.div_mul_cancel hN₁_dvd_N'
          calc (N' / N₁) * r₀ * ((g₁ a).val + (g₂ a).val)
              = (N' / N₁) * r₀ * (N₁ * (((g₁ a).val + (g₂ a).val) / N₁) + Nat.mod ((g₁ a).val + (g₂ a).val) N₁) := by
                exact congrArg ((N' / N₁) * r₀ * ·) hd.symm
            _ = (N' / N₁) * r₀ * Nat.mod ((g₁ a).val + (g₂ a).val) N₁ +
                ((N' / N₁) * N₁) * (r₀ * (((g₁ a).val + (g₂ a).val) / N₁)) := by ring
            _ = _ := by rw [hk]]
        simp [Nat.cast_add, Nat.cast_mul]; rfl }
  let emb_mul : Multiplicative (Fin r₂ → ZMod N₁) →* Multiplicative (Fin r₂ → ZMod N') :=
    { toFun := fun g => Multiplicative.ofAdd (emb_add (Multiplicative.toAdd g))
      map_one' := by change Multiplicative.ofAdd (emb_add 0) = 1; rw [map_zero]; rfl
      map_mul' := fun a b => by rw [toAdd_mul, map_add, ofAdd_add] }
  let ι_mat : Matrix (Fin m) (Fin m) OL_u →* Matrix (Fin m) (Fin m) OL'' := ι_u_''.mapMatrix.toMonoidHom
  let ρ₁'' : Multiplicative (Fin r₂ → ZMod N₁) →* (Matrix (Fin m) (Fin m) OL'')ˣ :=
    (Units.map ι_mat).comp ρ₁
  let ρ₂'' : Multiplicative (Fin r₂ → ZMod N₁) →* (Matrix (Fin m) (Fin m) OL'')ˣ :=
    ρ'.comp emb_mul
  let u'' : (Matrix (Fin m) (Fin m) OL'')ˣ := Units.map ι_mat u
  obtain ⟨hG_one, hG_mul, hG_inv, hG_mod⟩ := gmem_group_props incl'' (RingHom.id E)
    hincl''_inj Function.injective_id π'' G₂ J'' (by
      intro g; exact hG₂_cut'' g)
  have hρ₁''_mem : ∀ γ, ∀ l, 1 ≤ l → GmemOfIdeal π'' J'' l (ρ₁'' γ) := fun γ _ _ =>
    ⟨ρ₁'' γ, fun f hf =>
      eval₂_comp_incl ι_u_'' incl_u incl'' hincl''_inj hι_incl (ρ₁ γ) f
        ((hJ''_iff f).mp hf _ (hρ₁_G γ)),
      MatCong.refl _ _⟩
  have hρ₂''_mem : ∀ γ, ∀ l, 1 ≤ l → GmemOfIdeal π'' J'' l (ρ₂'' γ) := fun γ _ _ =>
    ⟨ρ₂'' γ, fun f hf =>
      eval₂_self_incl incl'' hincl''_inj (ρ' (emb_mul γ)) f
        ((hJ''_iff f).mp hf _ (hρ'_G (emb_mul γ))),
      MatCong.refl _ _⟩
  have hcard₁'' : IsUnit (Fintype.card (Multiplicative (Fin r₂ → ZMod N₁)) : OL'') :=
    isUnit_card_mult_zmod (isUnit_natCast_of_coprime hN₁_cop red'' hred''_ker hπ''_irr)
  have hpow_ζ : ∀ a : ℕ, ζ'_OL'' ^ Nat.mod ((N' / N₁) * r₀ * a) N' = Units.map ι_u_''.toMonoidHom ζ₁_OL ^ a := fun a => by
    rw [pow_mod_of_pow_eq_one hζ'_OL_pow, pow_mul, hr₀]
  have hagree'' : ∀ γ, MatCong π'' (ρ₁'' γ).val (ρ₂'' γ).val := fun γ i j => by
    apply (hred''_ker _).mp; rw [map_sub, sub_eq_zero]
    have hL : red'' ((ρ₁'' γ).val i j) = (torUnit w₂ (fun a => ζ₁_k ^ (Multiplicative.toAdd γ a).val)).val i j := by
      change red'' (ι_u_'' ((ρ₁ γ).val i j)) = _
      rw [hred_compat]; exact hρ₁_red (Multiplicative.toAdd γ) i j
    have hR : red'' ((ρ₂'' γ).val i j) = (torUnit w₂ (fun a => ζ₁_k ^ (Multiplicative.toAdd γ a).val)).val i j := by
      change red'' ((ρ' (Multiplicative.ofAdd (emb_add (Multiplicative.toAdd γ)))).val i j) = _
      rw [hρ'_red]
      refine congrArg (fun fn => (torUnit w₂ fn).val i j) (funext fun a => ?_)
      have hp := congrArg (Units.map red''.toMonoidHom) (hpow_ζ (Multiplicative.toAdd γ a).val)
      simp only [map_pow, show Units.map red''.toMonoidHom ζ'_OL'' = ζ'_k from Units.ext hζ'_OL_red,
        show Units.map red''.toMonoidHom (Units.map ι_u_''.toMonoidHom ζ₁_OL) = ζ₁_k from by
          apply Units.ext; change red'' (ι_u_'' ζ₁_OL.val) = ζ₁_k.val; rw [hred_compat, hζ₁_OL_red]] at hp
      have hval_eq : (emb_add (Multiplicative.toAdd γ) a).val =
          Nat.mod ((N' / N₁) * r₀ * (Multiplicative.toAdd γ a).val) N' := by
        change (((N' / N₁) * r₀ * (Multiplicative.toAdd γ a).val : ℕ) : ZMod N').val = _
        rw [ZMod.val_natCast]; rfl
      rw [hval_eq]; exact hp
    exact hL.trans hR.symm
  obtain ⟨c, hc_mem, hc_cong, hc_conj⟩ := maschke_conj_lifts hcard₁'' hπ''_irr
    (GmemOfIdeal π'' J'') (gLieOfIdeal π'' J'')
    hG_one hG_mul hG_inv hG_mod (gLie_zero _ _) (fun _ _ => gLie_add _ _) (fun c _ => gLie_smul _ _ c)
    (fun l hl x hx => by obtain ⟨xH, hxH, hxc⟩ := hx; exact ⟨xH, ⟨xH, hxH, MatCong.refl _ _⟩, hxc⟩)
    hTang''.1 hTang''.2 ρ₁'' ρ₂'' hρ₁''_mem hρ₂''_mem hagree''
  have hc_G : Units.map incl''.mapMatrix.toMonoidHom c ∈ G₂ :=
    (hG₂_cut'' _).mpr fun f hf => by
      have h0 := eval_zero_of_forall_gmem hπ''_irr J'' c hc_mem f hf
      have hpt : (fun i => incl'' (matPtL c i)) = matPtL (Units.map incl''.mapMatrix.toMonoidHom c) := by
        funext ⟨bl, a, b⟩; cases bl <;> simp [matPtL, RingHom.mapMatrix_apply, Matrix.map_apply]
      have h1 := MvPolynomial.hom_eval₂ f (RingHom.id OL'') incl'' (matPtL c)
      rw [RingHom.comp_id, hpt] at h1
      exact h1.symm.trans (by rw [show eval₂ (RingHom.id OL'') (matPtL c) f = eval (matPtL c) f from rfl, h0, map_zero])
  let c' : (Matrix (Fin m) (Fin m) OL'')ˣ := u'' * c * u''⁻¹
  let ρ'' : Multiplicative (Fin r₂ → ZMod N') →* (Matrix (Fin m) (Fin m) OL'')ˣ :=
    (MulAut.conj u'').toMonoidHom.comp ρ'
  have hcomm_zmod : ∀ (h : Multiplicative (Fin r₂ → ZMod N')) (g : Fin r₂ → ZMod N₁),
      (c' * ρ'' h * c'⁻¹).val * (torUnit w₂ (fun a => Units.map ι_u_''.toMonoidHom ζ₁_OL ^ (g a).val)).val =
      (torUnit w₂ (fun a => Units.map ι_u_''.toMonoidHom ζ₁_OL ^ (g a).val)).val * (c' * ρ'' h * c'⁻¹).val := by
    intro h g
    have htor_eq : torUnit w₂ (fun a => Units.map ι_u_''.toMonoidHom ζ₁_OL ^ (g a).val) =
        c' * ρ'' (emb_mul (Multiplicative.ofAdd g)) * c'⁻¹ := by
      have h1 := congrArg (fun x => u'' * x * u''⁻¹) (hc_conj (Multiplicative.ofAdd g))
      have h2 := congrArg (Units.map ι_u_''.mapMatrix.toMonoidHom) (hu_conj (Multiplicative.ofAdd g))
      have hτ : Units.map ι_u_''.mapMatrix.toMonoidHom (torUnit w₂ (fun a => ζ₁_OL ^ (g a).val)) =
          torUnit w₂ (fun a => Units.map ι_u_''.toMonoidHom ζ₁_OL ^ (g a).val) := by
        apply Units.ext; apply Matrix.ext; intro i j
        by_cases hij : i = j
        · subst hij
          change ι_u_'' ((Matrix.diagonal fun l => ((∏ a, (ζ₁_OL ^ (g a).val) ^ w₂ l a : OL_uˣ) : OL_u)) i i) =
            (Matrix.diagonal fun l => ((∏ a, (Units.map ι_u_''.toMonoidHom ζ₁_OL ^ (g a).val) ^ w₂ l a : OL''ˣ) : OL'')) i i
          rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
          change ι_u_'' (Units.coeHom OL_u (∏ a, (ζ₁_OL ^ (g a).val) ^ w₂ i a)) =
            Units.coeHom OL'' (∏ a, (Units.map ι_u_''.toMonoidHom ζ₁_OL ^ (g a).val) ^ w₂ i a)
          rw [map_prod, map_prod, map_prod]
          refine Finset.prod_congr rfl fun a _ => ?_
          change (Units.map ι_u_''.toMonoidHom ((ζ₁_OL ^ (g a).val) ^ w₂ i a)).val = _
          rw [map_zpow, map_pow]; rfl
        · change ι_u_'' ((Matrix.diagonal fun l => ((∏ a, (ζ₁_OL ^ (g a).val) ^ w₂ l a : OL_uˣ) : OL_u)) i j) =
            (Matrix.diagonal fun l => ((∏ a, (Units.map ι_u_''.toMonoidHom ζ₁_OL ^ (g a).val) ^ w₂ l a : OL''ˣ) : OL'')) i j
          rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, map_zero]
      rw [← hτ]
      have h2' : Units.map ι_u_''.mapMatrix.toMonoidHom (u * ρ₁ (Multiplicative.ofAdd g) * u⁻¹) =
          Units.map ι_u_''.mapMatrix.toMonoidHom (torUnit w₂ (fun a => ζ₁_OL ^ (g a).val)) := h2
      rw [← h2']
      have hmul_u : u'' * (ρ₁'' (Multiplicative.ofAdd g)) * u''⁻¹ =
          Units.map ι_u_''.mapMatrix.toMonoidHom (u * ρ₁ (Multiplicative.ofAdd g) * u⁻¹) := by
        rw [map_mul, map_mul, map_inv]; rfl
      rw [← hmul_u, ← h1]
      change u'' * (c * ρ₂'' (Multiplicative.ofAdd g) * c⁻¹) * u''⁻¹ = _
      simp [c', ρ'', ρ₂'', mul_assoc]
    rw [htor_eq]
    have hcab : h * emb_mul (Multiplicative.ofAdd g) = emb_mul (Multiplicative.ofAdd g) * h := by
      apply Multiplicative.toAdd.injective; simp [add_comm]
    exact congrArg Units.val (by
      calc (c' * ρ'' h * c'⁻¹) * (c' * ρ'' (emb_mul (Multiplicative.ofAdd g)) * c'⁻¹)
          = c' * ρ'' (h * emb_mul (Multiplicative.ofAdd g)) * c'⁻¹ := by simp [map_mul, mul_assoc]
        _ = c' * ρ'' (emb_mul (Multiplicative.ofAdd g) * h) * c'⁻¹ := by rw [hcab]
        _ = (c' * ρ'' (emb_mul (Multiplicative.ofAdd g)) * c'⁻¹) * (c' * ρ'' h * c'⁻¹) := by simp [map_mul, mul_assoc])
  have hζ₁_res_iff : ∀ s : ℕ, residue OL'' ((Units.map ι_u_''.toMonoidHom ζ₁_OL : OL'') ^ s) = 1 ↔ N₁ ∣ s := fun s => by
    have hred_eq : residue OL'' ((Units.map ι_u_''.toMonoidHom ζ₁_OL : OL'') ^ s) = 1 ↔
        red'' ((Units.map ι_u_''.toMonoidHom ζ₁_OL : OL'') ^ s) = 1 := by
      constructor
      · intro h1
        have hmem : (Units.map ι_u_''.toMonoidHom ζ₁_OL : OL'') ^ s - 1 ∈ maximalIdeal OL'' :=
          Ideal.Quotient.eq_zero_iff_mem.mp (by
            change residue OL'' ((Units.map ι_u_''.toMonoidHom ζ₁_OL : OL'') ^ s - 1) = 0
            rw [map_sub, map_one, h1, sub_self])
        rw [hπ''_irr.maximalIdeal_eq, Ideal.mem_span_singleton] at hmem
        exact sub_eq_zero.mp (by rw [← map_one red'', ← map_sub]; exact (hred''_ker _).mpr hmem)
      · intro h1
        have hdvd := (hred''_ker ((Units.map ι_u_''.toMonoidHom ζ₁_OL : OL'') ^ s - 1)).mp
          (by rw [map_sub, map_one, h1, sub_self])
        have hmem : (Units.map ι_u_''.toMonoidHom ζ₁_OL : OL'') ^ s - 1 ∈ maximalIdeal OL'' := by
          rw [hπ''_irr.maximalIdeal_eq, Ideal.mem_span_singleton]; exact hdvd
        exact sub_eq_zero.mp (by
          change residue OL'' ((Units.map ι_u_''.toMonoidHom ζ₁_OL : OL'') ^ s - 1) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    rw [hred_eq, map_pow]
    have hζ₁_val : red'' (Units.map ι_u_''.toMonoidHom ζ₁_OL : OL'') = ζ₁_k.val := by
      change red'' (ι_u_'' ζ₁_OL.val) = ζ₁_k.val; rw [hred_compat, hζ₁_OL_red]
    rw [hζ₁_val]; exact hζ₁_ord_k s
  have htor_in_G₂' : ∀ h : Fin r₂ → ZMod N', torUnit w₂ (fun a => ζ'E ^ (h a).val) ∈ G₂' := fun h => by
    let B_h : (Matrix (Fin m) (Fin m) OL'')ˣ :=
      (c' * ρ'' (Multiplicative.ofAdd h) * c'⁻¹) * (torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val))⁻¹
    have hcomm_tor : Commute (c' * ρ'' (Multiplicative.ofAdd h) * c'⁻¹).val
        (torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val)).val :=
      commute_torUnit_of_comm_zmod hN₁_pos _ (by
          have := congrArg (Units.map ι_u_''.toMonoidHom) hζ₁_OL_pow; rwa [map_pow, map_one] at this)
        hζ₁_res_iff w₂ hw_sep₁ _ (fun g => by
          have hdiag_eq : (diagUnit fun i => ∏ a : Fin r₂, (Units.map ι_u_''.toMonoidHom ζ₁_OL) ^ (w₂ i a * (g a).val)) =
              torUnit w₂ (fun a => (Units.map ι_u_''.toMonoidHom ζ₁_OL) ^ (g a).val) := by
            apply Units.ext; apply Matrix.ext; intro i j
            by_cases hij : i = j
            · subst hij; simp only [diagUnit, torUnit, Matrix.diagonal_apply_eq]
              congr 1; refine Finset.prod_congr rfl fun a _ => ?_
              rw [← zpow_natCast, ← zpow_mul, mul_comm]
            · simp [diagUnit, torUnit, Matrix.diagonal_apply_ne _ hij]
          rw [hdiag_eq]; exact hcomm_zmod (Multiplicative.ofAdd h) g) _
    have hB_pow : B_h ^ N' = 1 := by
      have hcomm_u : Commute (c' * ρ'' (Multiplicative.ofAdd h) * c'⁻¹)
          (torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val))⁻¹ := by
        apply Units.ext; have hc := hcomm_tor.eq
        have h1 := congrArg (fun M => (torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val)).inv * M *
          (torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val)).inv) hc
        have hsimp : (c' * ρ'' (Multiplicative.ofAdd h) * c'⁻¹).val * (torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val)).inv =
            (torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val)).inv * (c' * ρ'' (Multiplicative.ofAdd h) * c'⁻¹).val := by
          simpa [Matrix.mul_assoc, (torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val)).inv_mul,
            (torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val)).mul_inv] using h1.symm
        exact hsimp
      have hρ'_pow : (c' * ρ'' (Multiplicative.ofAdd h) * c'⁻¹) ^ N' = 1 := by
        have hpow_c : ∀ k : ℕ, (c' * ρ'' (Multiplicative.ofAdd h) * c'⁻¹) ^ k =
            c' * ρ'' ((Multiplicative.ofAdd h) ^ k) * c'⁻¹ := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, ih, pow_succ, map_mul]; group
        rw [hpow_c]
        have hN0 : (Multiplicative.ofAdd h) ^ N' = 1 := by
          apply Multiplicative.toAdd.injective; funext a
          change N' • h a = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        rw [hN0, map_one, mul_one, mul_inv_cancel]
      have htor_pow : (torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val))⁻¹ ^ N' = 1 := by
        rw [inv_pow, inv_eq_one]; apply Units.ext; apply Matrix.ext; intro i j
        rw [Units.val_pow_eq_pow_val]
        change ((Matrix.diagonal fun l => ((∏ a, (ζ'_OL'' ^ (h a).val) ^ w₂ l a : OL''ˣ) : OL'')) ^ N') i j = _
        rw [Matrix.diagonal_pow]
        by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.pow_apply]
          rw [← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
          have h1 : ∀ a : Fin r₂, ((ζ'_OL'' ^ (h a).val) ^ w₂ i a) ^ N' = 1 := fun a => by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
              show ((h a).val : ℤ) * (w₂ i a * (N' : ℤ)) = (N' : ℤ) * (((h a).val : ℤ) * w₂ i a) by ring,
              zpow_mul, zpow_natCast, hζ'_OL_pow, one_zpow]
          simp [h1]
        · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      rw [show B_h = _ from rfl, hcomm_u.mul_pow, hρ'_pow, htor_pow, mul_one]
    have hB_cong : MatCong π'' B_h.val 1 := by
      intro i j; apply (hred''_ker _).mp; rw [map_sub, sub_eq_zero]
      have hu1 : red''.mapMatrix u''.val = 1 := Matrix.ext fun a b => by
        change red'' (ι_u_'' (u.val a b)) = (1 : Matrix (Fin m) (Fin m) k) a b
        rw [hred_compat]
        have hsub0 : red_u (u.val a b - (1 : Matrix (Fin m) (Fin m) OL_u) a b) = 0 :=
          (hredu_ker _).mpr (hu_cong a b)
        rw [map_sub, sub_eq_zero] at hsub0
        exact hsub0.trans (by by_cases h : a = b <;> simp [Matrix.one_apply, h])
      have hc1 : red''.mapMatrix c'.val = 1 := by
        have hc_1 : red''.mapMatrix c.val = 1 := Matrix.ext fun a b => by
          have hsub0 : red'' (c.val a b - (1 : Matrix (Fin m) (Fin m) OL'') a b) = 0 :=
            (hred''_ker _).mpr (hc_cong a b)
          rw [map_sub, sub_eq_zero] at hsub0
          exact hsub0.trans (by by_cases h : a = b <;> simp [Matrix.one_apply, h])
        have hu1_inv : red''.mapMatrix u''.inv = 1 := by
          have := congrArg red''.mapMatrix u''.val_inv; rwa [map_mul, hu1, one_mul, map_one] at this
        change red''.mapMatrix (u''.val * c.val * u''.inv) = 1
        rw [map_mul, map_mul, hu1, hc_1, hu1_inv, one_mul, one_mul]
      have hc1_inv : red''.mapMatrix c'.inv = 1 := by
        have := congrArg red''.mapMatrix c'.val_inv; rwa [map_mul, hc1, one_mul, map_one] at this
      have hρ_red_val : red''.mapMatrix (ρ'' (Multiplicative.ofAdd h)).val =
          (torUnit w₂ (fun a => ζ'_k ^ (h a).val)).val := by
        have hu1_inv : red''.mapMatrix u''.inv = 1 := by
          have := congrArg red''.mapMatrix u''.val_inv; rwa [map_mul, hu1, one_mul, map_one] at this
        change red''.mapMatrix (u''.val * (ρ' (Multiplicative.ofAdd h)).val * u''.inv) = _
        rw [map_mul, map_mul, hu1, hu1_inv, one_mul, mul_one]
        exact Matrix.ext (hρ'_red h)
      have ht_red_inv : red''.mapMatrix (torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val)).inv =
          (torUnit w₂ (fun a => ζ'_k ^ (h a).val)).inv := by
        have ht_v : red''.mapMatrix (torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val)).val =
            (torUnit w₂ (fun a => ζ'_k ^ (h a).val)).val := Matrix.ext fun a b => by
          by_cases hab : a = b
          · subst hab; simp only [torUnit, diagUnit, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_eq]
            change red'' (Units.coeHom OL'' (∏ l, (ζ'_OL'' ^ (h l).val) ^ w₂ a l)) =
              Units.coeHom k (∏ l, (ζ'_k ^ (h l).val) ^ w₂ a l)
            rw [map_prod, map_prod, map_prod]
            refine Finset.prod_congr rfl fun l _ => ?_
            change (Units.map red''.toMonoidHom ((ζ'_OL'' ^ (h l).val) ^ w₂ a l)).val =
              ((ζ'_k ^ (h l).val) ^ w₂ a l : kˣ).val
            rw [map_zpow, map_pow, show Units.map red''.toMonoidHom ζ'_OL'' = ζ'_k from Units.ext hζ'_OL_red]
          · simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hab]
        let t_OL := torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val)
        let t_k := torUnit w₂ (fun a => ζ'_k ^ (h a).val)
        have hm : red''.mapMatrix t_OL.inv * t_k.val = 1 := by
          rw [← ht_v, ← map_mul, show t_OL.inv * t_OL.val = 1 from t_OL.inv_mul, map_one]
        have hm2 := congrArg (· * t_k.inv) hm
        rw [Matrix.mul_assoc, show t_k.val * t_k.inv = 1 from t_k.mul_inv, Matrix.mul_one, Matrix.one_mul] at hm2
        exact hm2
      have hBm : red''.mapMatrix B_h.val = 1 := by
        let t_OL := torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val)
        let t_k := torUnit w₂ (fun a => ζ'_k ^ (h a).val)
        change red''.mapMatrix ((c'.val * (ρ'' (Multiplicative.ofAdd h)).val * c'.inv) * t_OL.inv) = 1
        rw [map_mul, map_mul, map_mul, hc1, hc1_inv, one_mul, mul_one, hρ_red_val, ht_red_inv,
          show t_k.val * t_k.inv = 1 from t_k.val_inv]
      exact (congrArg (fun M : Matrix (Fin m) (Fin m) k => M i j) hBm).trans
        (by by_cases h : i = j <;> simp [Matrix.one_apply, h])
    have hB1 := mat_eq_one_of_pow_eq_one_ol (isUnit_natCast_of_coprime hN'_cop red'' hred''_ker hπ''_irr)
      hπ''_irr B_h hB_pow hB_cong
    have heq_u : torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val) = c' * ρ'' (Multiplicative.ofAdd h) * c'⁻¹ :=
      (eq_of_mul_inv_eq_one hB1).symm
    have hmap_eq : Units.map incl''.mapMatrix.toMonoidHom (torUnit w₂ (fun a => ζ'_OL'' ^ (h a).val)) =
        torUnit w₂ (fun a => ζ'E ^ (h a).val) := by
      apply Units.ext; apply Matrix.ext; intro i j
      by_cases hij : i = j
      · subst hij
        change incl'' ((Matrix.diagonal fun l => ((∏ a, (ζ'_OL'' ^ (h a).val) ^ w₂ l a : OL''ˣ) : OL'')) i i) =
          (Matrix.diagonal fun l => ((∏ a, (ζ'E ^ (h a).val) ^ w₂ l a : Eˣ) : E)) i i
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
        change incl'' (Units.coeHom OL'' (∏ a, (ζ'_OL'' ^ (h a).val) ^ w₂ i a)) =
          Units.coeHom E (∏ a, (ζ'E ^ (h a).val) ^ w₂ i a)
        rw [map_prod, map_prod, map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        change (Units.map incl''.toMonoidHom ((ζ'_OL'' ^ (h a).val) ^ w₂ i a)).val =
          ((ζ'E ^ (h a).val) ^ w₂ i a : Eˣ).val
        rw [map_zpow, map_pow]
      · simp [torUnit, diagUnit, Matrix.diagonal_apply_ne _ hij]
    rw [← hmap_eq, heq_u, hG₂'_eq]
    refine ⟨(Units.map incl''.mapMatrix.toMonoidHom c) * (Units.map incl''.mapMatrix.toMonoidHom (ρ' (Multiplicative.ofAdd h))) *
      (Units.map incl''.mapMatrix.toMonoidHom c)⁻¹, G₂.mul_mem (G₂.mul_mem hc_G (hρ'_G _)) (G₂.inv_mem hc_G), ?_⟩
    have hmap_u : Units.map incl''.mapMatrix.toMonoidHom u'' = Units.map incl_u.mapMatrix.toMonoidHom u :=
      Units.ext (Matrix.ext fun a b => hι_incl (u.val a b))
    change Units.map incl_u.mapMatrix.toMonoidHom u * _ * (Units.map incl_u.mapMatrix.toMonoidHom u)⁻¹ = _
    rw [← hmap_u]
    simp [c', ρ'', map_mul, map_inv, mul_assoc]
  refine ⟨ζ'E, hζ'_ord_E, fun t_vec ht_vec => ?_⟩
  have hmem_pow : ∀ a : Fin r₂, ∃ g_a : ZMod N', ζ'E ^ g_a.val = t_vec a := fun a => by
    obtain ⟨r₀', hr₀'⟩ := exists_root_power hN'_pos hN'_pos dvd_rfl (t_vec a) ζ'E (ht_vec a) hζ'_ord_E
    rw [Nat.div_self hN'_pos, one_mul] at hr₀'
    refine ⟨(r₀' : ZMod N'), ?_⟩
    have hζp : ζ'E ^ N' = 1 := Units.ext (by change (incl'' ζ'_OL''.val) ^ N' = 1; exact (hζ'_ord_E N').mpr dvd_rfl)
    rw [ZMod.val_natCast]; exact (pow_mod_of_pow_eq_one hζp).trans hr₀'
  choose g hg using hmem_pow
  simpa [hg] using htor_in_G₂' g


private lemma red_compat_of_digit
    {p t d_u d'' : ℕ} [Fact p.Prime] {E OL_u OL'' k : Type}
    [Field E] [CharP E p] [CommRing OL_u] [CommRing OL''] [Field k]
    (e_K0 : constClosure E p t ≃+* k)
    (hdu_d'' : d_u ∣ d'') (hd_u : 0 < d_u) (hd'' : 0 < d'')
    (ι_u_'' : OL_u →+* OL'') (val_u : OL_u → E) (val_'' : OL'' → E)
    (hval_compat : ∀ x, val_'' (ι_u_'' x) = val_u x)
    (red_u : OL_u →+* k) (red'' : OL'' →+* k)
    (π_u : OL_u) (π'' : OL'') (hπ_eq : ι_u_'' π_u = π'')
    (hπ0u : red_u π_u = 0) (hπ0'' : red'' π'' = 0)
    (hdigit_u : ∀ x : OL_u, ∃ (z : E) (_ : z ∈ finSubfieldA E p (t * d_u)) (c₀ r₀ : OL_u),
      val_u c₀ = z ∧ x = c₀ + π_u * r₀)
    (hred_eK0_u : ∀ (x : OL_u) (z : E) (hz : z ∈ finSubfieldA E p (t * d_u)),
      val_u x = z → red_u x = e_K0 ⟨z, ⟨d_u, hd_u, hz⟩⟩)
    (hred_eK0'' : ∀ (x : OL'') (z : E) (hz : z ∈ finSubfieldA E p (t * d'')),
      val_'' x = z → red'' x = e_K0 ⟨z, ⟨d'', hd'', hz⟩⟩) :
    ∀ x : OL_u, red'' (ι_u_'' x) = red_u x := fun x => by
  obtain ⟨z, hz, c₀, r₀, hc₀_val, hx_eq⟩ := hdigit_u x
  have hz'' : z ∈ finSubfieldA E p (t * d'') := by
    change z ^ (p ^ (t * d'')) = z
    have h1 : z ^ ((p ^ t) ^ d_u) = z := by rw [← pow_mul]; exact hz
    have h2 := pow_q_dvd_eq_self hdu_d'' h1
    rwa [← pow_mul] at h2
  rw [hx_eq, map_add ι_u_'', map_mul ι_u_'', map_add red'', map_mul red'', map_add red_u, map_mul red_u,
    hπ_eq, hπ0'', hπ0u, zero_mul, zero_mul, add_zero, add_zero]
  have hc'' : val_'' (ι_u_'' c₀) = z := (hval_compat c₀).trans hc₀_val
  rw [hred_eK0'' (ι_u_'' c₀) z hz'' hc'', hred_eK0_u c₀ z hz hc₀_val]

private lemma torus_step5_tail
    {p t m r₂ d_u : ℕ} [Fact p.Prime] (ht : 0 < t) (hdu_pos : 0 < d_u)
    {E D OL_u : Type} [Field E] [IsAlgClosed E] [Field D] [CommRing OL_u]
    (i_D_E : D →+* E) (O : Subring D) (incl_u : OL_u →+* E)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
      g ∈ G₂ ↔ ∀ f ∈ J, eval₂ (i_D_E.comp O.subtype) (matPtL g) f = 0)
    (u : (Matrix (Fin m) (Fin m) OL_u)ˣ)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hall_orders : ∀ k_m : ℕ, ∃ ζE : Eˣ,
      (∀ s : ℕ, (ζE : E) ^ s = 1 ↔ (p ^ t) ^ (d_u * (k_m + 1)) - 1 ∣ s) ∧
      ∀ t_vec : Fin r₂ → Eˣ,
        (∀ a, t_vec a ^ ((p ^ t) ^ (d_u * (k_m + 1)) - 1) = 1) →
        torUnit w₂ t_vec ∈ G₂.map (MulAut.conj (Units.map incl_u.mapMatrix.toMonoidHom u)).toMonoidHom) :
    ∀ s : Fin r₂ → Eˣ,
      torUnit w₂ s ∈ G₂.map (MulAut.conj (Units.map incl_u.mapMatrix.toMonoidHom u)).toMonoidHom := by
  let q := p ^ t
  have hp : p.Prime := Fact.out
  let G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ :=
    G₂.map (MulAut.conj (Units.map incl_u.mapMatrix.toMonoidHom u)).toMonoidHom
  let S_ord : Set Eˣ := ⋃ k_m : ℕ, {x : Eˣ | x ^ (q ^ (d_u * (k_m + 1)) - 1) = 1}
  have hS_inf : S_ord.Infinite := by
    choose ζ_seq hζ_ord_seq _ using hall_orders
    have hinj : Function.Injective ζ_seq := fun a b hab => by
      have hd1 : q ^ (d_u * (b + 1)) - 1 ∣ q ^ (d_u * (a + 1)) - 1 :=
        (hζ_ord_seq b _).mp (by rw [← hab]; exact (hζ_ord_seq a _).mpr dvd_rfl)
      have hd2 : q ^ (d_u * (a + 1)) - 1 ∣ q ^ (d_u * (b + 1)) - 1 :=
        (hζ_ord_seq a _).mp (by rw [hab]; exact (hζ_ord_seq b _).mpr dvd_rfl)
      have hpos : ∀ k_m, 0 < q ^ (d_u * (k_m + 1)) - 1 := fun k_m =>
        Nat.sub_pos_of_lt (one_lt_pow₀ (one_lt_pow₀ hp.one_lt ht.ne') (Nat.mul_pos hdu_pos (Nat.succ_pos k_m)).ne')
      have heqN : q ^ (d_u * (a + 1)) - 1 = q ^ (d_u * (b + 1)) - 1 := Nat.dvd_antisymm hd2 hd1
      have heqP : q ^ (d_u * (a + 1)) = q ^ (d_u * (b + 1)) := by
        have h1 := hpos a; have h2 := hpos b; omega
      have hq_gt1 : 1 < q := one_lt_pow₀ hp.one_lt ht.ne'
      have heqE : d_u * (a + 1) = d_u * (b + 1) := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_lt (pow_lt_pow_right₀ hq_gt1 hlt) heqP
        · exact ne_of_gt (pow_lt_pow_right₀ hq_gt1 hgt) heqP
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hdu_pos heqE)
    exact (Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨k_m, rfl⟩
      exact Set.mem_iUnion.mpr ⟨k_m, Units.ext ((hζ_ord_seq k_m _).mpr dvd_rfl)⟩)
  let uE := Units.map incl_u.mapMatrix.toMonoidHom u
  let conjHom : (Matrix (Fin m) (Fin m) E)ˣ → MvPolynomial (Bool × Fin m × Fin m) E →+* MvPolynomial (Bool × Fin m × Fin m) E :=
    fun b => (MvPolynomial.bind₁ (fun z : Bool × Fin m × Fin m =>
      if z.1 then
        ∑ u : Fin m, ∑ v : Fin m, C (b.val z.2.1 u * b.inv v z.2.2) * X (true, u, v)
      else
        ∑ u : Fin m, ∑ v : Fin m, C (b.val z.2.1 u * b.inv v z.2.2) * X (false, u, v))).toRingHom
  let J₂_E : Ideal (MvPolynomial (Bool × Fin m × Fin m) E) :=
    Ideal.map (conjHom uE⁻¹) (Ideal.map (MvPolynomial.map (i_D_E.comp O.subtype)) J)
  have hICv_id : ICv.mp (RingHom.id E) uE⁻¹ = uE⁻¹ := Units.ext (by ext; simp [ICv.mp])
  have hmatPt : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ, matPtL g = matPt g :=
    fun g => funext fun ⟨b, i, j⟩ => by cases b <;> rfl
  have hG₂'_cut : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ, g ∈ G₂' ↔ ∀ f ∈ J₂_E, eval (matPtL g) f = 0 := fun g => by
    constructor
    · rintro ⟨x, hx, rfl⟩ f hf
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hf
      rintro _ ⟨p, hp, rfl⟩
      have hev := eval₂_conjPoly (RingHom.id E) uE⁻¹ (uE * x * uE⁻¹) p
      rw [hICv_id, show uE⁻¹ * (uE * x * uE⁻¹) * (uE⁻¹)⁻¹ = x by group] at hev
      change eval (matPtL (uE * x * uE⁻¹)) (conjPoly uE⁻¹ p) = 0
      rw [hmatPt, show eval (matPt (uE * x * uE⁻¹)) (conjPoly uE⁻¹ p) = eval (matPt x) p by
        simpa [eval₂_id] using hev, ← hmatPt]
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r a _ ha => by rw [smul_eq_mul, map_mul, ha, mul_zero]) hp
      rintro _ ⟨q0, hq0, rfl⟩
      rw [eval_map]; exact (hG₂_cut x).mp hx q0 hq0
    · intro hg
      refine ⟨uE⁻¹ * g * uE, (hG₂_cut _).mpr fun q0 hq0 => ?_, by change uE * (uE⁻¹ * g * uE) * uE⁻¹ = g; group⟩
      have h0 := hg (conjHom uE⁻¹ (MvPolynomial.map (i_D_E.comp O.subtype) q0))
        (Ideal.mem_map_of_mem (conjHom uE⁻¹) (Ideal.mem_map_of_mem (MvPolynomial.map (i_D_E.comp O.subtype)) hq0))
      have hev := eval₂_conjPoly (RingHom.id E) uE⁻¹ g (MvPolynomial.map (i_D_E.comp O.subtype) q0)
      rw [hICv_id, inv_inv] at hev
      change eval (matPtL g) (conjPoly uE⁻¹ (MvPolynomial.map (i_D_E.comp O.subtype) q0)) = 0 at h0
      rw [hmatPt g] at h0
      have h1 : eval₂ (i_D_E.comp O.subtype) (matPtL (uE⁻¹ * g * uE)) q0 =
          eval (matPt (uE⁻¹ * g * uE)) (MvPolynomial.map (i_D_E.comp O.subtype) q0) := by
        rw [eval_map, hmatPt]
      rw [h1]
      exact (by simpa [eval₂_id] using hev.symm : _ = _).trans h0
  have hmem_Sord : ∀ t_vec : Fin r₂ → Eˣ, (∀ a, t_vec a ∈ S_ord) → torUnit w₂ t_vec ∈ G₂' := by
    intro t_vec ht_vec
    choose kOf hkOf using fun a => Set.mem_iUnion.mp (ht_vec a)
    let d_all : ℕ := ∏ a : Fin r₂, (kOf a + 1)
    let k_big : ℕ := d_all - 1
    have hd_all_pos : 0 < d_all := Finset.prod_pos fun a _ => Nat.succ_pos _
    have hk_eq : k_big + 1 = d_all := Nat.sub_add_cancel hd_all_pos
    obtain ⟨_, _, htor_big⟩ := hall_orders k_big
    apply htor_big; intro a
    have hdvd_k : kOf a + 1 ∣ d_all := Finset.dvd_prod_of_mem (fun b => kOf b + 1) (Finset.mem_univ a)
    have hdvd_d : d_u * (kOf a + 1) ∣ d_u * (k_big + 1) := by rw [hk_eq]; exact mul_dvd_mul_left d_u hdvd_k
    have hdvd_N : q ^ (d_u * (kOf a + 1)) - 1 ∣ q ^ (d_u * (k_big + 1)) - 1 :=
      pow_sub_one_dvd_pow_sub_one (pow_pos hp.pos t) hdvd_d
    obtain ⟨m_n, hm_n⟩ := hdvd_N
    rw [hm_n, pow_mul, show t_vec a ^ (q ^ (d_u * (kOf a + 1)) - 1) = 1 from hkOf a, one_pow]
  exact torus_all_of_infinite_orders G₂' J₂_E hG₂'_cut w₂ S_ord hS_inf hmem_Sord

private lemma finish_torus_tail
    {m r₂ d_u d₀ d : ℕ} {O OL_u E k : Type}
    [CommRing O] [CommRing OL_u] [Field E] [Field k]
    (hdu_pos : 0 < d_u) (hd_dvd₀ : d₀ ∣ d) (hd_du : d ∣ d_u)
    (incl_u : OL_u →+* E) (red_u : OL_u →+* k) (redO : O →+* k)
    (j_u : O →+* OL_u) (πL_u : OL_u) (hπu_irr : Irreducible πL_u)
    (hredu_ker : ∀ x : OL_u, red_u x = 0 ↔ πL_u ∣ x)
    (hredu_j : ∀ x : O, red_u (j_u x) = redO x)
    (G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (u : (Matrix (Fin m) (Fin m) OL_u)ˣ) (hu_cong : MatCong πL_u u.val 1)
    (hall_G₂' : ∀ s : Fin r₂ → Eˣ,
      torUnit w₂ s ∈ G₂.map (MulAut.conj (Units.map (incl_u.mapMatrix.toMonoidHom) u)).toMonoidHom) :
    ∃ (u' : (Matrix (Fin m) (Fin m) OL_u)ˣ) (πL : OL_u) (red : OL_u →+* k),
      Irreducible πL ∧
      (∀ x : OL_u, red x = 0 ↔ πL ∣ x) ∧
      (∀ x : OL_u, red x = 1 ↔ ∃ r : OL_u, x - 1 = πL * r) ∧
      (∀ x : O, red (j_u x) = redO x) ∧
      (∀ i j, red (u'.val i j) = (1 : Matrix (Fin m) (Fin m) k) i j) ∧
      (∀ s : Fin r₂ → Eˣ,
        torUnit w₂ s ∈ G₂.map (MulAut.conj (Units.map (incl_u.mapMatrix.toMonoidHom) u')).toMonoidHom) := by
  have hu_red : ∀ i j, red_u (u.val i j) = (1 : Matrix (Fin m) (Fin m) k) i j := fun i j => by
    apply sub_eq_zero.mp
    have h1 : red_u ((1 : Matrix (Fin m) (Fin m) OL_u) i j) = (1 : Matrix (Fin m) (Fin m) k) i j := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have h2 : red_u (u.val i j - (1 : Matrix (Fin m) (Fin m) OL_u) i j) = 0 :=
      (hredu_ker _).mpr (hu_cong i j)
    rw [map_sub, h1] at h2
    exact h2
  have hred_one_iff : ∀ x : OL_u, red_u x = 1 ↔ ∃ r : OL_u, x - 1 = πL_u * r := fun x =>
    ⟨fun hx => (hredu_ker (x - 1)).mp (by rw [map_sub, map_one, hx, sub_self]),
     fun ⟨r, hr⟩ => by
       have h0 : red_u (x - 1) = 0 := (hredu_ker (x - 1)).mpr ⟨r, hr⟩
       rw [map_sub, map_one, sub_eq_zero] at h0; exact h0⟩
  exact ⟨u, πL_u, red_u, hπu_irr, hredu_ker, hred_one_iff, hredu_j, hu_red, hall_G₂'⟩

private lemma lift_torus_tail
    {p t m r₂ d d₀ d₁ : ℕ} [Fact p.Prime] (ht : 0 < t) (hd_pos : 0 < d)
    (hd₁_dvd : d₀ ∣ d₁) (hd_dvd₁ : d₁ ∣ d)
    {E D k : Type} [Field E] [CharP E p] [IsAlgClosed E] [Field D] [Field k] [CharP k p]
    (i_D_E : D →+* E) (OE : ValuationSubring E) (O : Subring D) (hO_eq : O = (OE.comap i_D_E).toSubring)
    (e_K0 : constClosure E p t ≃+* k)
    (π : O) (redO : O →+* k)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
      g ∈ G₂ ↔ ∀ f ∈ J, eval₂ (i_D_E.comp O.subtype) (matPtL g) f = 0)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hw_sep₁ : ∀ i j : Fin m, (∀ a : Fin r₂, (((p ^ t) ^ d₁ - 1 : ℕ) : ℤ) ∣ w₂ i a - w₂ j a) → w₂ i = w₂ j)
    (hlift_at : ∀ (d' : ℕ), 0 < d' → d ∣ d' →
      let q := p ^ t
      let N' := q ^ d' - 1
      ∃ (d'' : ℕ) (hd''_pos : 0 < d'') (_ : d' ∣ d''),
      let L'' := Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d'') = x})
      let OL'' := OE.comap L''.subtype
      let j'' : O →+* OL'' := mkHomJ i_D_E OE O hO_eq _ (fun _ h => Or.inl h)
      let incl'' := L''.subtype.comp OL''.subtype
      let J'' := Ideal.map (MvPolynomial.map j'') J
      ∃ (ζ : (finSubfieldA E p (t * d'))ˣ) (red'' : OL'' →+* k) (ζ_OL : OL''ˣ) (ζ_k : kˣ)
        (ρ : Multiplicative (Fin r₂ → ZMod N') →* (Matrix (Fin m) (Fin m) OL'')ˣ)
        (_ : 0 < N') (_ : Nat.Coprime N' p)
        (_ : ζ ^ N' = 1)
        (_ : ∀ s : ℕ, ζ.val.val ^ s = 1 ↔ N' ∣ s)
        (_ : ζ_OL.val.val.val = ζ.val.val)
        (_ : red'' ζ_OL.val = ζ_k.val)
        (hπ''_irr : Irreducible (j'' π))
        (hOL''_dvr : IsDiscreteValuationRing OL'')
        (_ : IsAdicComplete (maximalIdeal OL'') OL''),
        (∀ x : OL'', red'' x = 0 ↔ j'' π ∣ x) ∧
        (∀ (x : OL'') (z : E) (hz : z ∈ finSubfieldA E p (t * d'')),
          x.val.val = z → red'' x = e_K0 ⟨z, ⟨d'', hd''_pos, hz⟩⟩) ∧
        (∀ x : OL'', ∃ (z : E) (hz : z ∈ finSubfieldA E p (t * d'')) (c₀ r₀ : OL''),
          c₀.val.val = z ∧ x = c₀ + j'' π * r₀) ∧
        (∀ x : O, red'' (j'' x) = redO x) ∧
        (∀ g, Units.map (incl''.mapMatrix.toMonoidHom) (ρ g) ∈ G₂) ∧
        (∀ g : Fin r₂ → ZMod N', ∀ i j,
          red'' ((ρ (Multiplicative.ofAdd g)).val i j) =
            (torUnit w₂ (fun a => ζ_k ^ (g a).val)).val i j) ∧
        (∀ f, f ∈ J'' ↔ ∀ g ∈ G₂, eval₂ incl'' (matPtL g) f = 0) ∧
        (∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
          g ∈ G₂ ↔ ∀ f ∈ J'', eval₂ incl'' (matPtL g) f = 0) ∧
        (∀ f, C (j'' π) * f ∈ J'' → f ∈ J'') ∧
        (∀ (l : ℕ) (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) OL''),
          GmemOfIdeal (j'' π) J'' (l + 1) (unitOneAdd (t := (j'' π) ^ l)
            (by
              haveI := hOL''_dvr
              rw [hπ''_irr.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self _ (by omega)) A) →
          gLieOfIdeal (j'' π) J'' A) ∧
        (∀ (l : ℕ) (hl : 1 ≤ l) (A : Matrix (Fin m) (Fin m) OL''),
          gLieOfIdeal (j'' π) J'' A →
          GmemOfIdeal (j'' π) J'' (l + 1) (unitOneAdd (t := (j'' π) ^ l)
            (by
              haveI := hOL''_dvr
              rw [hπ''_irr.maximalIdeal_eq, Ideal.mem_span_singleton]; exact dvd_pow_self _ (by omega)) A))) :
    let q := p ^ t
    ∃ d_u : ℕ, 0 < d_u ∧ d₀ ∣ d_u ∧
    let L := Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d_u) = x})
    let OL := OE.comap L.subtype
    let inclL := L.subtype.comp OL.subtype
    ∃ (u : (Matrix (Fin m) (Fin m) OL)ˣ) (πL : OL) (red : OL →+* k),
      Irreducible πL ∧
      (∀ x : OL, red x = 0 ↔ πL ∣ x) ∧
      (∀ x : OL, red x = 1 ↔ ∃ r : OL, x - 1 = πL * r) ∧
      (∀ x : O, red ⟨⟨i_D_E x.1, Subfield.subset_closure (Or.inl ⟨x.1, rfl⟩)⟩, hO_eq ▸ x.2⟩ = redO x) ∧
      (∀ i j, red (u.val i j) = (1 : Matrix (Fin m) (Fin m) k) i j) ∧
      (∀ s : Fin r₂ → Eˣ,
        torUnit w₂ s ∈ G₂.map (MulAut.conj (Units.map (inclL.mapMatrix.toMonoidHom) u)).toMonoidHom) := by
  classical
  intro q
  have hp : p.Prime := Fact.out
  have hd_dvd₀ : d₀ ∣ d := dvd_trans hd₁_dvd hd_dvd₁
  -- Step 3: Lift at level `d` → get `d_u`, `ζ₁`, `ρ₁`, then conjugate `ρ₁` to `torUnit w₂ (ζ₁ ^ ·)`
  -- via `maschke_conj_lifts` (with `Gmem = True, gLie = True`)!
  obtain ⟨d_u, hdu_pos, hd_du, ζ₁, red_u, ζ₁_OL, ζ₁_k, ρ₁,
    hN₁_pos, hN₁_cop, hζ₁_pow, hζ₁_ord, hζ₁_OL_val, hζ₁_OL_red,
    hπu_irr, hOLu_dvr, hOLu_comp, hredu_ker, hred_eK0_u, hdigit_u, hredu_j, hρ₁_G, hρ₁_red, _, _, _, _⟩ :=
    hlift_at d hd_pos dvd_rfl
  let : IsDiscreteValuationRing (OE.comap (Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d_u) = x})).subtype) := hOLu_dvr
  let : IsAdicComplete (maximalIdeal (OE.comap (Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d_u) = x})).subtype))
    (OE.comap (Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d_u) = x})).subtype) := hOLu_comp
  let N₁ := q ^ d - 1
  have : NeZero N₁ := ⟨hN₁_pos.ne'⟩
  let L_u := Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d_u) = x})
  let OL_u := OE.comap L_u.subtype
  let incl_u := L_u.subtype.comp OL_u.subtype
  let j_u : O →+* OL_u :=
    mkHomJ i_D_E OE O hO_eq _ (fun _ h => Or.inl h)
  let πL_u : OL_u := j_u π
  have hζ₁_OL_pow : ζ₁_OL ^ N₁ = 1 := Units.ext (Subtype.ext (Subtype.ext (by
    change (ζ₁_OL.val.val.val) ^ N₁ = 1; rw [hζ₁_OL_val]; exact (hζ₁_ord N₁).mpr dvd_rfl)))
  let τ₁ : Multiplicative (Fin r₂ → ZMod N₁) →* (Matrix (Fin m) (Fin m) OL_u)ˣ :=
    { toFun := fun g => torUnit w₂ (fun a => ζ₁_OL ^ (Multiplicative.toAdd g a).val)
      map_one' := by ext u v; by_cases h : u = v <;> simp [torUnit, diagUnit, h]
      map_mul' := fun γ₁ γ₂ => by
        apply Units.ext; apply Matrix.ext; intro u v
        rw [show (torUnit w₂ (fun a => ζ₁_OL ^ (Multiplicative.toAdd γ₁ a).val) *
          torUnit w₂ (fun a => ζ₁_OL ^ (Multiplicative.toAdd γ₂ a).val)).val =
          (torUnit w₂ (fun a => ζ₁_OL ^ (Multiplicative.toAdd γ₁ a).val)).val *
          (torUnit w₂ (fun a => ζ₁_OL ^ (Multiplicative.toAdd γ₂ a).val)).val from rfl]
        dsimp only [torUnit, diagUnit]
        rw [Matrix.diagonal_mul_diagonal]
        by_cases huv : u = v
        · subst huv; simp only [Matrix.diagonal_apply_eq]
          rw [← Units.val_mul, ← Finset.prod_mul_distrib]
          congr 1; refine Finset.prod_congr rfl fun a _ => ?_
          rw [← mul_zpow, ← pow_add,
          show Multiplicative.toAdd (γ₁ * γ₂) a = Multiplicative.toAdd γ₁ a + Multiplicative.toAdd γ₂ a from rfl,
          ZMod.val_add]
          have hmod : ζ₁_OL ^ ((Multiplicative.toAdd γ₁ a).val + (Multiplicative.toAdd γ₂ a).val) =
              ζ₁_OL ^ Nat.mod ((Multiplicative.toAdd γ₁ a).val + (Multiplicative.toAdd γ₂ a).val) N₁ := by
            conv_lhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd γ₁ a).val + (Multiplicative.toAdd γ₂ a).val) N₁]
            rw [pow_add, pow_mul, hζ₁_OL_pow, one_pow, one_mul]; rfl
          rw [hmod]; rfl
        · simp [Matrix.diagonal_apply_ne _ huv] }
  have hcard₁_u : IsUnit (Fintype.card (Multiplicative (Fin r₂ → ZMod N₁)) : OL_u) :=
    isUnit_card_mult_zmod (isUnit_natCast_of_coprime hN₁_cop red_u hredu_ker hπu_irr)
  have hagree₁ : ∀ γ : Multiplicative (Fin r₂ → ZMod N₁), MatCong πL_u (τ₁ γ).val (ρ₁ γ).val := fun γ i j => by
    apply (hredu_ker _).mp
    rw [map_sub, sub_eq_zero,
      show ρ₁ γ = ρ₁ (Multiplicative.ofAdd (Multiplicative.toAdd γ)) from rfl,
      hρ₁_red (Multiplicative.toAdd γ) i j]
    change red_u (Matrix.diagonal _ i j) = Matrix.diagonal _ i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      change red_u (Units.coeHom OL_u (∏ a, (ζ₁_OL ^ (Multiplicative.toAdd γ a).val) ^ w₂ i a)) =
        Units.coeHom k (∏ a, (ζ₁_k ^ (Multiplicative.toAdd γ a).val) ^ w₂ i a)
      rw [map_prod, map_prod, map_prod]
      refine Finset.prod_congr rfl fun a _ => ?_
      change (Units.map red_u.toMonoidHom ((ζ₁_OL ^ (Multiplicative.toAdd γ a).val) ^ w₂ i a)).val =
        ((ζ₁_k ^ (Multiplicative.toAdd γ a).val) ^ w₂ i a : kˣ).val
      rw [map_zpow, map_pow, show Units.map red_u.toMonoidHom ζ₁_OL = ζ₁_k from Units.ext hζ₁_OL_red]
    · simp [Matrix.diagonal_apply_ne _ hij]
  obtain ⟨u, -, hu_cong, hu_conj⟩ := maschke_conj_lifts hcard₁_u hπu_irr
    (fun _ _ => True) (fun _ => True)
    (fun _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ x _ => ⟨x, trivial, MatCong.refl _ _⟩)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    τ₁ ρ₁ (fun _ _ _ => trivial) (fun _ _ _ => trivial) hagree₁
  let G₂' : Subgroup (Matrix (Fin m) (Fin m) E)ˣ :=
    G₂.map (MulAut.conj (Units.map (incl_u.mapMatrix.toMonoidHom) u)).toMonoidHom
  -- Step 4: For EVERY `k_m : ℕ`, set `d' := d_u * (k_m + 1)` and prove `torUnit w₂ (ζ' ^ h) ∈ G₂'`!
  have hall_orders : ∀ k_m : ℕ, ∃ ζE : Eˣ,
      (∀ s : ℕ, (ζE : E) ^ s = 1 ↔ q ^ (d_u * (k_m + 1)) - 1 ∣ s) ∧
      ∀ t_vec : Fin r₂ → Eˣ,
        (∀ a, t_vec a ^ (q ^ (d_u * (k_m + 1)) - 1) = 1) → torUnit w₂ t_vec ∈ G₂' := by
    intro k_m
    let d' : ℕ := d_u * (k_m + 1)
    have hd'_pos : 0 < d' := Nat.mul_pos hdu_pos (Nat.succ_pos k_m)
    have hdu_d' : d_u ∣ d' := dvd_mul_right d_u (k_m + 1)
    have hd_d' : d ∣ d' := dvd_trans hd_du hdu_d'
    let N' : ℕ := q ^ d' - 1
    obtain ⟨d'', hd''_pos, hd'_d'', ζ', red'', ζ'_OL'', ζ'_k, ρ',
      hN'_pos, hN'_cop, hζ'_pow, hζ'_ord, hζ'_OL_val, hζ'_OL_red,
      hπ''_irr, hOL''_dvr, hOL''_comp, hred''_ker, hred_eK0'', _, hred''_j, hρ'_G, hρ'_red,
      hJ''_iff, hG₂_cut'', hJ''_tf, hTang''⟩ :=
      hlift_at d' hd'_pos hd_d'
    letI : IsDiscreteValuationRing (OE.comap (Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d'') = x})).subtype) := hOL''_dvr
    letI : IsAdicComplete (maximalIdeal (OE.comap (Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d'') = x})).subtype))
      (OE.comap (Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d'') = x})).subtype) := hOL''_comp
    have hdu_d'' : d_u ∣ d'' := dvd_trans hdu_d' hd'_d''
    let L'' := Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d'') = x})
    let OL'' := OE.comap L''.subtype
    let incl'' := L''.subtype.comp OL''.subtype
    let j'' : O →+* OL'' := mkHomJ i_D_E OE O hO_eq _ (fun _ h => Or.inl h)
    have hLu_le : L_u ≤ L'' := Subfield.closure_le.mpr fun x hx =>
      hx.elim (fun ⟨a, ha⟩ => Subfield.subset_closure (Or.inl ⟨a, ha⟩))
        (fun hxp => Subfield.subset_closure (Or.inr (pow_q_dvd_eq_self hdu_d'' hxp)))
    let ι_u_'' : OL_u →+* OL'' :=
      { toFun := fun x => ⟨⟨x.val.val, hLu_le x.val.2⟩, x.2⟩
        map_one' := Subtype.ext (Subtype.ext rfl)
        map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl)
        map_zero' := Subtype.ext (Subtype.ext rfl)
        map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
    have hred_compat : ∀ x : OL_u, red'' (ι_u_'' x) = red_u x :=
      red_compat_of_digit e_K0 hdu_d'' hdu_pos hd''_pos ι_u_''
        (fun x => x.val.val) (fun x => x.val.val) (fun _ => rfl)
        red_u red'' πL_u (j'' π) (Subtype.ext (Subtype.ext rfl))
        ((hredu_ker _).mpr dvd_rfl) ((hred''_ker _).mpr dvd_rfl)
        hdigit_u hred_eK0_u hred_eK0''
    let ζ₁E : Eˣ := ⟨ζ₁_OL.val.val.val, ζ₁_OL.inv.val.val,
      congrArg (fun x => x.val.val) ζ₁_OL.val_inv,
      congrArg (fun x => x.val.val) ζ₁_OL.inv_val⟩
    let ζ'E : Eˣ := ⟨ζ'_OL''.val.val.val, ζ'_OL''.inv.val.val,
      congrArg (fun x => x.val.val) ζ'_OL''.val_inv,
      congrArg (fun x => x.val.val) ζ'_OL''.inv_val⟩
    have hN₁_dvd_N' : N₁ ∣ N' := pow_sub_one_dvd_pow_sub_one (pow_pos hp.pos t) hd_d'
    obtain ⟨r₀, hr₀⟩ := exists_root_power hN₁_pos hN'_pos hN₁_dvd_N' ζ₁E ζ'E
      (Units.ext (by change ζ₁_OL.val.val.val ^ N₁ = 1; rw [hζ₁_OL_val]; exact (hζ₁_ord N₁).mpr dvd_rfl))
      (fun s => by change ζ'_OL''.val.val.val ^ s = 1 ↔ N' ∣ s; rw [hζ'_OL_val]; exact hζ'_ord s)
    have hζ₁_in_u : ζ₁.val.val ∈ finSubfieldA E p (t * d_u) := by
      change ζ₁.val.val ^ (p ^ (t * d_u)) = ζ₁.val.val
      have h1 : ζ₁.val.val ^ (q ^ d) = ζ₁.val.val := by
        rw [show q ^ d = p ^ (t * d) by rw [pow_mul]]; exact ζ₁.val.2
      have h2 := pow_q_dvd_eq_self hd_du h1
      rwa [show q ^ d_u = p ^ (t * d_u) by rw [pow_mul]] at h2
    have hζ₁_ord_k : ∀ s : ℕ, ζ₁_k.val ^ s = 1 ↔ N₁ ∣ s := fun s => by
      have hval_k : ζ₁_k.val ^ s = e_K0 ⟨ζ₁.val.val ^ s, ⟨d_u, hdu_pos, by
          rw [← pow_mul, mul_comm s, pow_mul, show ζ₁.val.val ^ (p ^ (t * d_u)) = ζ₁.val.val from hζ₁_in_u]⟩⟩ := by
        rw [← hζ₁_OL_red, hred_eK0_u ζ₁_OL.val ζ₁.val.val hζ₁_in_u hζ₁_OL_val, ← map_pow]; rfl
      rw [hval_k, ← map_one e_K0, e_K0.injective.eq_iff]
      exact (Subtype.ext_iff).trans (hζ₁_ord s)
    have hζ'_OL_pow : ζ'_OL'' ^ N' = 1 := Units.ext (Subtype.ext (Subtype.ext (by
      change ζ'_OL''.val.val.val ^ N' = 1; rw [hζ'_OL_val]; exact (hζ'_ord N').mpr dvd_rfl)))
    have hζ'_ord_E : ∀ s : ℕ, (incl'' ζ'_OL''.val) ^ s = 1 ↔ N' ∣ s := fun s => by
      change ζ'_OL''.val.val.val ^ s = 1 ↔ N' ∣ s; rw [hζ'_OL_val]; exact hζ'_ord s
    have hr₀_OL : ζ'_OL'' ^ ((N' / N₁) * r₀) = Units.map ι_u_''.toMonoidHom ζ₁_OL := by
      apply Units.ext; apply Subtype.ext; apply Subtype.ext
      have h := congrArg Units.val hr₀
      simpa [ζ'E, ζ₁E, Units.val_pow_eq_pow_val, incl'', incl_u, N', N₁, q, ι_u_''] using h
    have hw_sep' : ∀ i j : Fin m, (∀ a : Fin r₂, (N₁ : ℤ) ∣ w₂ i a - w₂ j a) → w₂ i = w₂ j :=
      fun i j hij => hw_sep₁ i j (fun a => dvd_trans
        (Int.natCast_dvd_natCast.mpr (pow_sub_one_dvd_pow_sub_one (pow_pos hp.pos t) hd_dvd₁)) (hij a))
    exact lift_order_step ht hN₁_pos hN'_pos hN₁_cop hN'_cop hN₁_dvd_N'
      incl_u incl'' (L''.subtype_injective.comp OL''.subtype_injective) ι_u_'' (fun _ => rfl)
      red_u red'' hred_compat πL_u (j'' π) (Subtype.ext (Subtype.ext rfl)) hπ''_irr hredu_ker hred''_ker
      G₂ G₂' (Ideal.map (MvPolynomial.map j'') J) hG₂_cut'' hJ''_iff hTang''
      w₂ hw_sep' u hu_cong rfl ζ₁_OL ζ₁_k hζ₁_OL_pow hζ₁_OL_red hζ₁_ord_k
      ζ'_OL'' ζ'_k hζ'_OL_pow hζ'_OL_red hζ'_ord_E r₀ hr₀_OL
      ρ₁ hρ₁_G hρ₁_red hu_conj ρ' hρ'_G hρ'_red
  have hall_G₂' := torus_step5_tail ht hdu_pos i_D_E O incl_u J G₂ hG₂_cut u w₂ hall_orders
  exact ⟨d_u, hdu_pos, dvd_trans hd_dvd₀ hd_du,
    finish_torus_tail hdu_pos hd_dvd₀ hd_du incl_u red_u redO j_u πL_u hπu_irr hredu_ker hredu_j G₂ w₂ u hu_cong hall_G₂'⟩


theorem lift_torus_to_all
    {p t : ℕ} [Fact p.Prime] (ht : 0 < t)
    {E D κ k : Type} [Field E] [CharP E p] [IsAlgClosed E]
    [Field D] [Field κ] [CharP κ p] [Field k] [Algebra κ k] [IsAlgClosed k] [IsAlgClosure κ k]
    (i_D_E : D →+* E) (hi_D_E : Function.Injective i_D_E)
    (OE : ValuationSubring E)
    (O : Subring D) (hO_eq : O = (OE.comap i_D_E).toSubring)
    (hκ_card : Nat.card κ = p ^ t)
    (e_k₁_κ : finSubfieldA E p t ≃+* κ)
    (k₁_to_O : finSubfieldA E p t →+* O)
    (hk₁_val : ∀ z : finSubfieldA E p t, i_D_E (k₁_to_O z).1 = z.1)
    (e_K0 : constClosure E p t ≃+* k)
    (he_K0_k1 : ∀ z : finSubfieldA E p t,
      e_K0 ⟨z.1, ⟨1, one_pos, by rw [mul_one]; exact z.2⟩⟩ = algebraMap κ k (e_k₁_κ z))
    (he_K0_symm : ∀ (d : ℕ) (hd : 0 < d) (y : k),
      y ^ (p ^ (t * d)) = y → (e_K0.symm y).1 ^ (p ^ (t * d)) = (e_K0.symm y).1)
    (he_K0_fwd : ∀ (d : ℕ) (hd : 0 < d) (x : constClosure E p t),
      x.1 ^ (p ^ (t * d)) = x.1 → (e_K0 x) ^ (p ^ (t * d)) = e_K0 x)
    (π : O) (hπ_irr : Irreducible π)
    (hdigit_O : ∀ x : O, ∃ (c : finSubfieldA E p t) (r : O), x = k₁_to_O c + π * r)
    (hOL_data : ∀ d : ℕ, 0 < d →
      let q := p ^ t
      let L := Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d) = x})
      let OL := OE.comap L.subtype
      let j : O →+* OL :=
        mkHomJ i_D_E OE O hO_eq _ (fun _ h => Or.inl h)
      ∃ (e : PowerSeries (finSubfieldA E p (t * d)) ≃+* OL)
        (ι_b : Type) (_ : Fintype ι_b) (b : ι_b → OL),
        Irreducible (j π) ∧
        IsDiscreteValuationRing OL ∧
        IsAdicComplete (maximalIdeal OL) OL ∧
        (∀ z : finSubfieldA E p (t * d), (e (PowerSeries.C z)).val.val = z.1) ∧
        e PowerSeries.X = j π ∧
        (∀ x : L, ∃ c : ι_b → D,
          x.val = ∑ i : ι_b, i_D_E (c i) * (b i).val.val ∧
          (x.val ∈ OE ↔ ∀ i : ι_b, i_D_E (c i) ∈ OE)) ∧
        (∀ c : ι_b → D, ∑ i : ι_b, i_D_E (c i) * (b i).val.val = 0 → ∀ i, c i = 0))
    {m r₂ d₀ : ℕ} (hd₀ : 0 < d₀)
    (H : Type) (embD : H → Bool × Fin m × Fin m → D)
    (J : Ideal (MvPolynomial (Bool × Fin m × Fin m) O))
    (hJ_iff : ∀ f, f ∈ J ↔ ∀ x : H, eval₂ O.subtype (embD x) f = 0)
    (redO : O →+* k) (hredO_ker : ∀ x : O, redO x = 0 ↔ π ∣ x)
    (hredO_k1 : ∀ z : finSubfieldA E p t, redO (k₁_to_O z) = algebraMap κ k (e_k₁_κ z))
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k)) [fiber.IsPrime]
    (hfiber_eq : fiber = Ideal.map (MvPolynomial.map redO) J)
    (hunit_fib : ∀ q ∈ unitEqs k m, q ∈ fiber)
    (G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (hG₂_cut : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
      g ∈ G₂ ↔ ∀ f ∈ J, eval₂ (i_D_E.comp O.subtype) (matPtL g) f = 0)
    (hJ_E_iff : ∀ f : MvPolynomial (Bool × Fin m × Fin m) E,
      (∀ g ∈ G₂, eval (matPtL g) f = 0) ↔ ∀ x : H, eval (fun z => i_D_E (embD x z)) f = 0)
    (R₂ : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (hR₂_cut : ∀ g : (Matrix (Fin m) (Fin m) k)ˣ, g ∈ R₂ ↔ ∀ q ∈ fiber, eval (matPtL g) q = 0)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (hT_in_R₂ : ∀ s : Fin r₂ → kˣ, torUnit w₂ s ∈ R₂) :
    let q := p ^ t
    ∃ d : ℕ, 0 < d ∧ d₀ ∣ d ∧
    let L := Subfield.closure (Set.range i_D_E ∪ {x : E | x ^ (q ^ d) = x})
    let OL := OE.comap L.subtype
    let inclL := L.subtype.comp OL.subtype
    ∃ (u : (Matrix (Fin m) (Fin m) OL)ˣ) (πL : OL) (red : OL →+* k),
      Irreducible πL ∧
      (∀ x : OL, red x = 0 ↔ πL ∣ x) ∧
      (∀ x : OL, red x = 1 ↔ ∃ r : OL, x - 1 = πL * r) ∧
      (∀ x : O, red ⟨⟨i_D_E x.1, Subfield.subset_closure (Or.inl ⟨x.1, rfl⟩)⟩, hO_eq ▸ x.2⟩ = redO x) ∧
      (∀ i j, red (u.val i j) = (1 : Matrix (Fin m) (Fin m) k) i j) ∧
      (∀ s : Fin r₂ → Eˣ,
        torUnit w₂ s ∈ G₂.map (MulAut.conj (Units.map (inclL.mapMatrix.toMonoidHom) u)).toMonoidHom) := by
  classical
  intro q
  have hp : p.Prime := Fact.out
  have : Finite κ := Nat.finite_of_card_ne_zero (by rw [hκ_card]; exact pow_ne_zero t hp.ne_zero)
  have : CharP k p := charP_of_injective_ringHom (algebraMap κ k).injective p
  have : Algebra.IsAlgebraic κ k := IsAlgClosure.isAlgebraic
  -- Step 1: Smooth slice `(cols, g_k, D_k)` of `fiber` over `k` and list representations of `g_k i`.
  obtain ⟨c, cols, g_k, D_k, hg_fib, hD_not, hD_span_k, hjac_not⟩ := exists_jac_slice_prime fiber
  choose g_rep hg_rep_mem hg_rep_eq using fun i : Fin c =>
    ideal_map_list_rep redO J (hfiber_eq ▸ hg_fib i)
  -- Step 2: Choose `d₁` separating all distinct `w₂ i ≠ w₂ j`, then `d` covering all coefficients
  -- of `D_k`, `g_k`, and `g_rep`.
  obtain ⟨d₁, hd₁_pos, hd₁_dvd, hw_sep₁⟩ := exists_mult_d_sep p t d₀ hp ht hd₀ w₂
  let polyCoeffs : MvPolynomial (Bool × Fin m × Fin m) k → Finset k :=
    fun f => f.support.image f.coeff
  let S_k : Finset k :=
    polyCoeffs D_k ∪
    (Finset.univ.biUnion fun i : Fin c => polyCoeffs (g_k i)) ∪
    (Finset.univ.biUnion fun i : Fin c => (g_rep i).toFinset.biUnion fun pr => polyCoeffs pr.1)
  obtain ⟨d, hd_pos, hd_dvd₁, hS_pow⟩ :=
    exists_d_covering_finset p t d₁ ht hd₁_pos hκ_card S_k (fun z _ => Algebra.IsAlgebraic.isAlgebraic z)
  have hd_dvd₀ : d₀ ∣ d := dvd_trans hd₁_dvd hd_dvd₁
  have hpow_of_mem : ∀ {z : k}, z ∈ S_k → ∀ d' : ℕ, d ∣ d' → z ^ (p ^ (t * d')) = z := by
    intro z hz d' hd'
    have hz1 : z ^ (q ^ d) = z := by rw [show q ^ d = p ^ (t * d) by rw [pow_mul]]; exact hS_pow z hz
    have hz2 : z ^ (q ^ d') = z := pow_q_dvd_eq_self hd' hz1
    rwa [show q ^ d' = p ^ (t * d') by rw [pow_mul]] at hz2
  have hD_pow_d : ∀ d', d ∣ d' → ∀ μ, (D_k.coeff μ) ^ (p ^ (t * d')) = D_k.coeff μ := fun d' hd' μ => by
    by_cases hμ : μ ∈ D_k.support
    · exact hpow_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ))) d' hd'
    · rw [notMem_support_iff.mp hμ, zero_pow (pow_ne_zero _ hp.ne_zero)]
  have hg_k_pow_d : ∀ d', d ∣ d' → ∀ i μ, ((g_k i).coeff μ) ^ (p ^ (t * d')) = (g_k i).coeff μ := fun d' hd' i μ => by
    by_cases hμ : μ ∈ (g_k i).support
    · exact hpow_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hμ⟩))) d' hd'
    · rw [notMem_support_iff.mp hμ, zero_pow (pow_ne_zero _ hp.ne_zero)]
  have hg_pow_d : ∀ d', d ∣ d' → ∀ i, ∀ pr ∈ g_rep i, ∀ μ, (pr.1.coeff μ) ^ (p ^ (t * d')) = pr.1.coeff μ :=
    fun d' hd' i pr hpr μ => by
      by_cases hμ : μ ∈ pr.1.support
      · exact hpow_of_mem (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_biUnion.mpr ⟨pr, List.mem_toFinset.mpr hpr, Finset.mem_image_of_mem _ hμ⟩⟩)) d' hd'
      · rw [notMem_support_iff.mp hμ, zero_pow (pow_ne_zero _ hp.ne_zero)]
  exact lift_torus_tail ht hd_pos hd₁_dvd hd_dvd₁ i_D_E OE O hO_eq e_K0 π redO J G₂ hG₂_cut w₂ hw_sep₁
    (fun d' hd' hd_d' =>
      lift_finite_at ht i_D_E hi_D_E OE O hO_eq hκ_card e_k₁_κ k₁_to_O hk₁_val e_K0 he_K0_k1 he_K0_symm
        π hπ_irr hdigit_O hOL_data H embD J hJ_iff redO hredO_ker hredO_k1 fiber hfiber_eq hunit_fib
        G₂ hG₂_cut hJ_E_iff R₂ hR₂_cut w₂ hT_in_R₂ cols g_k D_k hD_not hD_span_k hjac_not g_rep
        hg_fib hg_rep_mem hg_rep_eq hD_pow_d hg_k_pow_d hg_pow_d d' hd' hd_d')

end
end V4UMPA
