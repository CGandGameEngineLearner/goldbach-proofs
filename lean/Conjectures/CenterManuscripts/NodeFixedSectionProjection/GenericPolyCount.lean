import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.GenericPolyCountAux

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open Classical
open MvPolynomial IntermediateField Module Curve WithZero LaurentSeries

private lemma finset_erase_congr_dec {α : Type} (d₁ d₂ : DecidableEq α) (s : Finset α) (a : α) :
    @Finset.erase α d₁ s a = @Finset.erase α d₂ s a := by
  ext x; simp only [@Finset.mem_erase α d₁, @Finset.mem_erase α d₂]

private lemma eval_deriv_prod_sub {α R : Type} [CommRing R]
    (s : Finset α) (f : α → R) {a : α} (ha : a ∈ s) :
    (∏ x ∈ s, (Polynomial.X - Polynomial.C (f x))).derivative.eval (f a) =
      ∏ x ∈ s.erase a, (f a - f x) := by
  rw [← Finset.mul_prod_erase s (fun x => Polynomial.X - Polynomial.C (f x)) ha,
    Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
  simp only [Polynomial.derivative_X_sub_C, Polynomial.eval_one, one_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero, Polynomial.eval_prod]


private lemma ord_gy_fin_aux {L' E_L : Type} [Field L'] [IsAlgClosed L'] [CharZero L']
    [Field E_L] [Algebra L' E_L] [IsFunctionField L' E_L]
    {n : ℕ} (hn4 : 4 ≤ n) {D_L : Divisor L' E_L} (hDL_deg : D_L.deg = n)
    {s₁ s₂ : E_L} (hp1 : poles L' s₁ = D_L) (hp2 : poles L' s₂ = D_L)
    (hno_cusp : ∀ P : Place L' E_L, P ∉ D_L.support → P.ordForm (diff L' s₁) = 0 ∨ P.ordForm (diff L' s₂) = 0)
    (hno_vert : ∀ P₁ P₂ : Place L' E_L, P₁ ≠ P₂ → P₁ ∉ D_L.support → P₂ ∉ D_L.support →
      P₁.value s₁ = P₂.value s₁ → P₁.value s₂ = P₂.value s₂ →
      P₁.ordForm (diff L' s₁) = 0 ∧ P₂.ordForm (diff L' s₁) = 0)
    (hno_tac : ∀ P₁ P₂ : Place L' E_L, P₁ ≠ P₂ → P₁ ∉ D_L.support → P₂ ∉ D_L.support →
      P₁.value s₁ = P₂.value s₁ → P₁.value s₂ = P₂.value s₂ →
      P₁.value (formRatio (diff L' s₂) (diff L' s₁)) ≠ P₂.value (formRatio (diff L' s₂) (diff L' s₁)))
    (hno_triple : ∀ P₁ P₂ P₃ : Place L' E_L, P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ →
      P₁ ∉ D_L.support → P₂ ∉ D_L.support → P₃ ∉ D_L.support →
      ¬ (P₁.value s₁ = P₂.value s₁ ∧ P₁.value s₂ = P₂.value s₂ ∧
         P₁.value s₁ = P₃.value s₁ ∧ P₁.value s₂ = P₃.value s₂))
    (hbir : L'⟮s₁, s₂⟯ = ⊤) (g_L : MvPolynomial (Fin 2) L')
    (hg_lead : g_L.coeff (Finsupp.single (1 : Fin 2) n) ≠ 0)
    (hs1_tr : Transcendental L' s₁) (hs2_tr : Transcendental L' s₂)
    (hfin1 : Module.finrank L'⟮s₁⟯ E_L = n)
    (hgm_ev : aeval ![s₁, s₂] (C (g_L.coeff (Finsupp.single (1 : Fin 2) n))⁻¹ * g_L) = 0)
    (hpoly_mon_deg : ∀ f : L'⸨X⸩,
      let q : Polynomial L'⸨X⸩ := (mvToPolyX1 (C (g_L.coeff (Finsupp.single (1 : Fin 2) n))⁻¹ * g_L)).map (Polynomial.aeval f).toRingHom
      q.Monic ∧ q.natDegree = n)
    (hreg_s1 : ∀ P : Place L' E_L, P ∉ D_L.support → P.1 s₁ ≤ 1)
    (hreg_s2 : ∀ P : Place L' E_L, P ∉ D_L.support → P.1 s₂ ≤ 1)
    (hnot_DL_of_pos : ∀ (P : Place L' E_L) (c : L'), P ∈ (div L' (s₁ - algebraMap L' E_L c))⁺.support → P ∉ D_L.support)
    (hmem_pos_of_val : ∀ P : Place L' E_L, P ∉ D_L.support → P ∈ (div L' (s₁ - algebraMap L' E_L (P.value s₁)))⁺.support)
    (hval_of_mem_pos : ∀ (P : Place L' E_L) (c : L'), P ∈ (div L' (s₁ - algebraMap L' E_L c))⁺.support → P.value s₁ = c)
    (hord_s1_eq : ∀ P : Place L' E_L, P ∉ D_L.support → P.ord (s₁ - algebraMap L' E_L (P.value s₁)) = P.ordForm (diff L' s₁) + 1)
    (hord_s2_eq : ∀ P : Place L' E_L, P ∉ D_L.support → P.ord (s₂ - algebraMap L' E_L (P.value s₂)) = P.ordForm (diff L' s₂) + 1)
    (hW_double_to_mem : ∀ P₁ P₂ : Place L' E_L, P₁ ≠ P₂ → P₁ ∉ D_L.support → P₂ ∉ D_L.support →
      P₁.value s₁ = P₂.value s₁ → P₁.value s₂ = P₂.value s₂ →
      (P₁.value s₁, P₁.value s₂) ∈ {w : L' × L' | aeval ![w.1, w.2] g_L = 0 ∧
        aeval ![w.1, w.2] (pderiv 0 g_L) = 0 ∧ aeval ![w.1, w.2] (pderiv 1 g_L) = 0})
    (hW_mem_to_double : ∀ w ∈ {w : L' × L' | aeval ![w.1, w.2] g_L = 0 ∧
        aeval ![w.1, w.2] (pderiv 0 g_L) = 0 ∧ aeval ![w.1, w.2] (pderiv 1 g_L) = 0},
      ∃ P₁ P₂ : Place L' E_L, P₁ ≠ P₂ ∧ P₁ ∉ D_L.support ∧ P₂ ∉ D_L.support ∧
      P₁.value s₁ = w.1 ∧ P₁.value s₂ = w.2 ∧ P₂.value s₁ = w.1 ∧ P₂.value s₂ = w.2)
    (hgy_ne : aeval ![s₁, s₂] (pderiv 1 g_L) ≠ 0) :
    ∀ P : Place L' E_L, P ∉ D_L.support →
      P.ord (aeval ![s₁, s₂] (pderiv 1 g_L)) =
        P.ordForm (diff L' s₁) + (if (P.value s₁, P.value s₂) ∈ {w : L' × L' | aeval ![w.1, w.2] g_L = 0 ∧
          aeval ![w.1, w.2] (pderiv 0 g_L) = 0 ∧ aeval ![w.1, w.2] (pderiv 1 g_L) = 0} then 1 else 0) := by
  let W' : Set (L' × L') := {w | aeval ![w.1, w.2] g_L = 0 ∧
    aeval ![w.1, w.2] (pderiv 0 g_L) = 0 ∧ aeval ![w.1, w.2] (pderiv 1 g_L) = 0}
  let d₀ : L' := g_L.coeff (Finsupp.single (1 : Fin 2) n)
  let g_mon : MvPolynomial (Fin 2) L' := C d₀⁻¹ * g_L
  have hμ_card := mu_card (L' := L')
  have hμ_mem := mu_mem (L' := L')
  have hpd_mon_eq (i : Fin 2) : pderiv i g_mon = C d₀⁻¹ * pderiv i g_L := by
    simp [g_mon, Derivation.leibniz, pderiv_C, smul_eq_mul]
  intro P₀ hP0
  let c := P₀.value s₁
  let z : E_L := s₁ - algebraMap L' E_L c
  have hz_ne : z ≠ 0 := sub_algebraMap_ne_zero_of_transcendental hs1_tr c
  have hz_tr : Transcendental L' z := fun ha =>
    hs1_tr (by rw [show s₁ = z + algebraMap L' E_L c by simp [z]]; exact ha.add (isAlgebraic_algebraMap c))
  have hfield_eq : L'⟮z⟯ = L'⟮s₁⟯ := by
    apply le_antisymm
    · apply adjoin_le_iff.mpr; intro w hw; rw [Set.mem_singleton_iff.mp hw]
      exact L'⟮s₁⟯.sub_mem (IntermediateField.mem_adjoin_simple_self L' s₁) (IntermediateField.algebraMap_mem _ _)
    · apply adjoin_le_iff.mpr; intro w hw; rw [Set.mem_singleton_iff.mp hw]
      rw [show s₁ = z + algebraMap L' E_L c by simp [z]]
      exact L'⟮z⟯.add_mem (IntermediateField.mem_adjoin_simple_self L' z) (IntermediateField.algebraMap_mem _ _)
  have hfin_z : Module.finrank L'⟮z⟯ E_L = n := by rw [hfield_eq]; exact hfin1
  let S := (div L' z)⁺.support
  let e : Place L' E_L → ℕ := fun P => (P.ord z).toNat
  let M : ℕ := S.lcm e
  let μ (m : ℕ) : Finset L' := ((Polynomial.X ^ m - 1 : Polynomial L').roots).toFinset
  let fM : L'⸨X⸩ := HahnSeries.C c + HahnSeries.single (M : ℤ) 1
  let g_z : Polynomial L'⸨X⸩ := (mvToPolyX1 g_mon).map (Polynomial.aeval fM).toRingHom
  have ⟨hg_mon, hg_deg⟩ := hpoly_mon_deg fM
  obtain ⟨σ, hσ_spec, hgz_fac⟩ := laurent_factor_at_zero hz_ne hz_tr hfin_z hbir
    (by rw [hfield_eq]; exact IntermediateField.mem_adjoin_simple_self L' s₁) g_z hg_mon hg_deg
    (fun φ hφz => by
      have hφ_s1 : φ s₁ = fM := by
        rw [show s₁ = algebraMap L' E_L c + z by simp [z], map_add, φ.commutes, hφz, LaurentSeries.algebraMap_apply]
      have := congrArg φ hgm_ev
      rw [map_zero, ← eval_mvToPolyX1 g_mon] at this
      have hpoly_ev : ∀ p : Polynomial (Polynomial L'),
          φ (p.eval₂ (Polynomial.aeval (R := L') s₁).toRingHom s₂) =
            (p.map (Polynomial.aeval (R := L') fM).toRingHom).eval (φ s₂) := by
        intro p; rw [Polynomial.eval_map,
          show φ (p.eval₂ (Polynomial.aeval (R := L') s₁).toRingHom s₂) =
            φ.toRingHom (p.eval₂ (Polynomial.aeval (R := L') s₁).toRingHom s₂) from rfl,
          Polynomial.hom_eval₂]
        congr 1; apply Polynomial.ringHom_ext
        · intro r; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]; exact φ.commutes r
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
          exact hφ_s1
      rw [hpoly_ev] at this; exact this)
  have hP0S : P₀ ∈ S := hmem_pos_of_val P₀ hP0
  have he_pos (P : Place L' E_L) (hP : P ∈ S) : 1 ≤ e P := by
    have hne : (div L' z)⁺ P ≠ 0 := Finsupp.mem_support_iff.mp hP
    have h1 : (div L' z)⁺ P = max (P.ord z) 0 := by exact div_pos_apply _ _
    dsimp only [e]; omega
  have hk_mul (P : Place L' E_L) (hP : P ∈ S) : (M / e P) * e P = M := Nat.div_mul_cancel (Finset.dvd_lcm hP)
  have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun Q hQ => by have := he_pos Q hQ; omega)
  have h1_mem : (1 : L') ∈ μ (e P₀) := (hμ_mem (e P₀) (he_pos P₀ hP0S) 1).mpr (one_pow _)
  have hσ_s1 (P : Place L' E_L) (hP : P ∈ S) (ζ : L') (hζ : ζ ∈ μ (e P)) : σ P ζ s₁ = fM := by
    rw [show s₁ = algebraMap L' E_L c + z by simp [z], map_add, (σ P ζ).commutes, (hσ_spec P hP ζ hζ).1, LaurentSeries.algebraMap_apply]
  have hσ_c0 (P : Place L' E_L) (hP : P ∈ S) (ζ : L') (hζ : ζ ∈ μ (e P)) :
      σ P ζ s₂ ∈ laurentRegSubring L' ∧
      laurentEvalZero L' ⟨σ P ζ s₂, by
        have hPr := hreg_s2 P (hnot_DL_of_pos P c hP)
        change (0 : WithTop ℤ) ≤ (σ P ζ s₂).orderTop
        by_cases h0 : σ P ζ s₂ = 0
        · simp [h0]
        · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0, (hσ_spec P hP ζ hζ).2.1]
          exact_mod_cast mul_nonneg (Nat.cast_nonneg _) (P.valuation_le_one_iff.mp hPr)⟩ = P.value s₂ := by
    have hPr := hreg_s2 P (hnot_DL_of_pos P c hP)
    have hsp := hσ_spec P hP ζ hζ
    refine ⟨by
      change (0 : WithTop ℤ) ≤ _
      by_cases h0 : σ P ζ s₂ = 0
      · simp [h0]
      · rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0, hsp.2.1]
        exact_mod_cast mul_nonneg (Nat.cast_nonneg _) (P.valuation_le_one_iff.mp hPr), ?_⟩
    change (σ P ζ s₂).coeff 0 = P.value s₂
    have hlt := mem_fibre.mp (P.mem_fibre_value P.deg_eq_one hPr)
    by_cases h0 : s₂ - algebraMap L' E_L (P.value s₂) = 0
    · have h1 := congrArg (σ P ζ) (sub_eq_zero.mp h0)
      rw [h1, (σ P ζ).commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_same]
    · have hpos : 0 < P.ord (s₂ - algebraMap L' E_L (P.value s₂)) := (P.valuation_lt_one_iff h0).mp hlt
      have hkpos : 1 ≤ M / e P := by
        have := hk_mul P hP; by_contra h0'
        rw [Nat.lt_one_iff.mp (not_le.mp h0'), zero_mul] at this; omega
      have h0c : (σ P ζ (s₂ - algebraMap L' E_L (P.value s₂))).coeff 0 = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (by rw [hsp.2.1]; exact mul_pos (by exact_mod_cast hkpos) hpos)
      rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero] at h0c
      rw [h0c, congrArg (fun s : L'⸨X⸩ => s.coeff 0) ((σ P ζ).commutes _),
        LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_same]
  have hder := congrArg (fun p : Polynomial L'⸨X⸩ => p.derivative.eval (σ P₀ 1 s₂)) hgz_fac
  have hdlhs : g_z.derivative.eval (σ P₀ 1 s₂) = σ P₀ 1 (aeval ![s₁, s₂] (pderiv 1 g_mon)) := by
    dsimp only [g_z]; rw [Polynomial.derivative_map, derivative_mvToPolyX1_clean, Polynomial.eval_map]
    have h1 : (mvToPolyX1 (pderiv 1 g_mon)).eval₂ (Polynomial.aeval (R := L') fM).toRingHom (σ P₀ 1 s₂) =
        (σ P₀ 1).toRingHom ((mvToPolyX1 (pderiv 1 g_mon)).eval₂ (Polynomial.aeval (R := L') s₁).toRingHom s₂) := by
      have hcomp : (Polynomial.aeval (R := L') fM).toRingHom =
          (σ P₀ 1).toRingHom.comp (Polynomial.aeval (R := L') s₁).toRingHom := by
        apply Polynomial.ringHom_ext
        · intro r; simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]; exact ((σ P₀ 1).commutes r).symm
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]
          exact (hσ_s1 P₀ hP0S 1 h1_mem).symm
      rw [hcomp, Polynomial.hom_eval₂]; rfl
    rw [h1, eval_mvToPolyX1]; rfl
  have hdrhs : (∏ P ∈ S, ∏ ζ ∈ μ (e P), (Polynomial.X - Polynomial.C (σ P ζ s₂))).derivative.eval (σ P₀ 1 s₂) =
      ∏ p ∈ (S.sigma (fun P => μ (e P))).erase ⟨P₀, 1⟩, (σ P₀ 1 s₂ - σ p.1 p.2 s₂) := by
    let Ssig : Finset (Σ P : Place L' E_L, L') := S.sigma (fun P => μ (e P))
    let fsig : (Σ P : Place L' E_L, L') → L'⸨X⸩ := fun p => σ p.1 p.2 s₂
    have hmem_sig : (⟨P₀, 1⟩ : Σ P : Place L' E_L, L') ∈ Ssig := Finset.mem_sigma.mpr ⟨hP0S, h1_mem⟩
    have hprod_eq : (∏ P ∈ S, ∏ ζ ∈ μ (e P), (Polynomial.X - Polynomial.C (σ P ζ s₂))) =
        ∏ p ∈ Ssig, (Polynomial.X - Polynomial.C (fsig p)) :=
      (Finset.prod_sigma S (fun P => μ (e P)) (fun p => Polynomial.X - Polynomial.C (fsig p))).symm
    rw [hprod_eq]
    have hstep := eval_deriv_prod_sub (α := Σ P : Place L' E_L, L') (R := L'⸨X⸩) Ssig fsig hmem_sig
    refine hstep.trans ?_
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_erase]; rfl
  rw [hdlhs, hdrhs] at hder
  have hfac_ord : ∀ p ∈ (S.sigma (fun P => μ (e P))).erase ⟨P₀, 1⟩,
      σ P₀ 1 s₂ - σ p.1 p.2 s₂ ≠ 0 ∧
      (σ P₀ 1 s₂ - σ p.1 p.2 s₂).order =
        if p.1 = P₀ then ((M / e P₀ : ℕ) : ℤ)
        else if p.1.value s₂ = P₀.value s₂ then (M : ℤ)
        else 0 := by
    intro ⟨P, ζ⟩ hp
    have hne_pair : (⟨P, ζ⟩ : Σ Q : Place L' E_L, L') ≠ ⟨P₀, 1⟩ := (Finset.mem_erase.mp hp).1
    have hPS : P ∈ S := (Finset.mem_sigma.mp (Finset.mem_erase.mp hp).2).1
    have hζ : ζ ∈ μ (e P) := (Finset.mem_sigma.mp (Finset.mem_erase.mp hp).2).2
    have hPnD : P ∉ D_L.support := hnot_DL_of_pos P c hPS
    by_cases hPP : P = P₀
    · subst hPP
      have hζ_ne1 : ζ ≠ 1 := fun he => hne_pair (by rw [he])
      have he_ge2 : 2 ≤ e P := by
        by_contra hl; have : e P = 1 := by have := he_pos P hPS; omega
        have hζ1 := (hμ_mem (e P) (he_pos P hPS) ζ).mp hζ
        rw [this, pow_one] at hζ1; exact hζ_ne1 hζ1
      have hord_d1 : P.ordForm (diff L' s₁) ≠ 0 := by
        have ho := hord_s1_eq P hP0
        have heZ : (e P : ℤ) = P.ord z := Int.toNat_of_nonneg (by
          have hne := (Finsupp.mem_support_iff.mp hPS)
          have : (div L' z)⁺ P = max (P.ord z) 0 := div_pos_apply _ _
          omega)
        dsimp only [z, c] at heZ; omega
      have hord_d2 : P.ordForm (diff L' s₂) = 0 := (hno_cusp P hP0).resolve_left hord_d1
      let w := s₂ - algebraMap L' E_L (P.value s₂)
      have hw_ord : P.ord w = 1 := by dsimp only [w]; have := hord_s2_eq P hP0; omega
      have hw_ne : w ≠ 0 := sub_algebraMap_ne_zero_of_transcendental hs2_tr _
      have hdiff_w : σ P 1 s₂ - σ P ζ s₂ = σ P 1 w - σ P ζ w := by
        simp [w, map_sub, (σ P 1).commutes, (σ P ζ).commutes]
      obtain ⟨cw, hcw_ne, hcw_eq⟩ := (hσ_spec P hPS 1 h1_mem).2.2 w hw_ne
      have hlead_val : (σ P 1 w - σ P ζ w).coeff (((M / e P : ℕ) : ℤ) * 1) = cw * (1 - ζ) := by
        rw [HahnSeries.coeff_sub, ← hw_ord, hcw_eq 1 h1_mem, hcw_eq ζ hζ, hw_ord, zpow_one, zpow_one]; ring
      have hlead_ne : cw * (1 - ζ) ≠ 0 := mul_ne_zero hcw_ne (sub_ne_zero.mpr (Ne.symm hζ_ne1))
      have hge_ord : (((M / e P : ℕ) : ℤ) * 1 : WithTop ℤ) ≤ (σ P 1 w - σ P ζ w).orderTop :=
        le_trans (le_min
          (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero (show σ P 1 w ≠ 0 from (map_ne_zero_iff (σ P 1) (σ P 1).injective).mpr hw_ne),
            (hσ_spec P hPS 1 h1_mem).2.1 w, hw_ord]; exact_mod_cast le_rfl)
          (by rw [← HahnSeries.order_eq_orderTop_of_ne_zero (show σ P ζ w ≠ 0 from (map_ne_zero_iff (σ P ζ) (σ P ζ).injective).mpr hw_ne),
            (hσ_spec P hPS ζ hζ).2.1 w, hw_ord]; exact_mod_cast le_rfl))
          HahnSeries.min_orderTop_le_orderTop_sub
      have hsw : lStartsWith (σ P 1 w - σ P ζ w) (((M / e P : ℕ) : ℤ) * 1) (cw * (1 - ζ)) := ⟨hge_ord, hlead_val⟩
      rw [hdiff_w, ite_eq_left rfl]
      exact ⟨lStartsWith_ne_zero hsw hlead_ne, by simpa using lStartsWith_order_eq hsw hlead_ne⟩
    · by_cases hs2_eq : P.value s₂ = P₀.value s₂
      · have hs1_eq : P₀.value s₁ = P.value s₁ := (hval_of_mem_pos P c hPS).symm
        have ⟨hd1_0, hd1_P⟩ := hno_vert P₀ P (Ne.symm hPP) hP0 hPnD hs1_eq hs2_eq.symm
        have he0_1 : e P₀ = 1 := by
          have := hord_s1_eq P₀ hP0; dsimp only [e, z, c]; omega
        have heP_1 : e P = 1 := by
          have := hord_s1_eq P hPnD; dsimp only [e, z]
          rw [show c = P.value s₁ from hs1_eq]; omega
        have hα_ne : P₀.value (formRatio (diff L' s₂) (diff L' s₁)) ≠
            P.value (formRatio (diff L' s₂) (diff L' s₁)) :=
          hno_tac P₀ P (Ne.symm hPP) hP0 hPnD hs1_eq hs2_eq.symm
        have hslope (Q : Place L' E_L) (hQS : Q ∈ S) (hQnD : Q ∉ D_L.support)
            (hQd1 : Q.ordForm (diff L' s₁) = 0) (heQ : e Q = 1) (ξ : L') (hξ : ξ ∈ μ (e Q)) :
            (HahnSeries.single (-(M : ℤ)) 1 * (σ Q ξ s₂ - HahnSeries.C (Q.value s₂))).orderTop ≥ 0 ∧
            (HahnSeries.single (-(M : ℤ)) 1 * (σ Q ξ s₂ - HahnSeries.C (Q.value s₂))).coeff 0 =
              Q.value (formRatio (diff L' s₂) (diff L' s₁)) := by
          let α := Q.value (formRatio (diff L' s₂) (diff L' s₁))
          let r := s₂ - algebraMap L' E_L (Q.value s₂) - algebraMap L' E_L α * z
          have hfr_reg : Q.1 (formRatio (diff L' s₂) (diff L' s₁)) ≤ 1 := by
            by_cases hds2_0 : diff L' s₂ = 0
            · have hfr0 : formRatio (diff L' s₂) (diff L' s₁) = 0 :=
                (smul_eq_zero.mp (by rw [formRatio_smul_cancel hs1_tr.diff_ne_zero, hds2_0])).resolve_right hs1_tr.diff_ne_zero
              rw [hfr0]; simp
            · rw [Q.valuation_le_one_iff]
              have hnn := Q.ordForm_diff_nonneg (hreg_s2 Q hQnD)
              have hfr := Q.ordForm_smul (formRatio_ne_zero hds2_0 hs1_tr.diff_ne_zero) hs1_tr.diff_ne_zero
              rw [formRatio_smul_cancel hs1_tr.diff_ne_zero] at hfr; omega
          have hσr_ge : ((M : ℤ) + 1 : WithTop ℤ) ≤ (σ Q ξ r).orderTop := by
            by_cases hr0 : r = 0
            · simp [hr0]
            · have hr_ge2 : 2 ≤ Q.ord r := by
                have hQ_r_reg : Q.1 r ≤ 1 :=
                  (Q.1.map_sub _ _).trans (max_le
                    ((Q.1.map_sub _ _).trans (max_le (hreg_s2 Q hQnD) (Q.algebraMap_mem_ring _)))
                    (by
                      rw [Q.1.map_mul]
                      refine mul_le_one₀ (Q.algebraMap_mem_ring _) (WithZero.zero_le _) (Q.valuation_le_one_iff.mpr ?_)
                      have : Q.ord z = 1 := by
                        dsimp only [z, c]; rw [show P₀.value s₁ = Q.value s₁ from (hval_of_mem_pos Q c hQS).symm]
                        have := hord_s1_eq Q hQnD; omega
                      omega))
                have hr_val0 : Q.value r = 0 := by
                  have hz_val0 : Q.value z = 0 := by
                    dsimp only [z, c]; rw [show P₀.value s₁ = Q.value s₁ from (hval_of_mem_pos Q c hQS).symm,
                      map_sub Q.value, Q.value_algebraMap, sub_self]
                  dsimp only [r]
                  rw [map_sub Q.value, map_sub Q.value, pval_mul Q (Q.algebraMap_mem_ring _)
                      (by dsimp only [z, c]; rw [show P₀.value s₁ = Q.value s₁ from (hval_of_mem_pos Q c hQS).symm]
                          exact (mem_fibre.mp (Q.mem_fibre_value Q.deg_eq_one (hreg_s1 Q hQnD))).le),
                    Q.value_algebraMap, hz_val0, mul_zero, sub_self, sub_zero]
                have hr_pos : 0 < Q.ord r := (Q.valuation_lt_one_iff hr0).mp (by
                  have := mem_fibre.mp (Q.mem_fibre_value Q.deg_eq_one hQ_r_reg); rw [hr_val0, map_zero, sub_zero] at this; exact this)
                have hdiff_r : diff L' r = (formRatio (diff L' s₂) (diff L' s₁) - algebraMap L' E_L α) • diff L' s₁ := by
                  have hdz : diff L' z = diff L' s₁ := by
                    change KaehlerDifferential.D L' E_L z = KaehlerDifferential.D L' E_L s₁
                    simp [z, Derivation.map_algebraMap]
                  have h1 : diff L' r = diff L' s₂ - diff L' (algebraMap L' E_L (Q.value s₂)) -
                      (algebraMap L' E_L α • diff L' z + z • diff L' (algebraMap L' E_L α)) := by
                    change KaehlerDifferential.D L' E_L (s₂ - algebraMap L' E_L (Q.value s₂) - algebraMap L' E_L α * z) =
                      KaehlerDifferential.D L' E_L s₂ - KaehlerDifferential.D L' E_L (algebraMap L' E_L (Q.value s₂)) -
                      (algebraMap L' E_L α • KaehlerDifferential.D L' E_L z + z • KaehlerDifferential.D L' E_L (algebraMap L' E_L α))
                    rw [map_sub, map_sub, Derivation.leibniz]
                  rw [h1, show diff L' (algebraMap L' E_L (Q.value s₂)) = 0 from Derivation.map_algebraMap _ _,
                    show diff L' (algebraMap L' E_L α) = 0 from Derivation.map_algebraMap _ _,
                    sub_zero, smul_zero, add_zero, hdz, sub_smul, formRatio_smul_cancel hs1_tr.diff_ne_zero]
                have hr_tr : Transcendental L' r := fun ha => by
                  have := Q.ord_eq_zero_of_isAlgebraic ha; omega
                have hdr_ge1 : 1 ≤ Q.ordForm (diff L' r) := by
                  by_cases h0 : formRatio (diff L' s₂) (diff L' s₁) - algebraMap L' E_L α = 0
                  · exact (hr_tr.diff_ne_zero (by rw [hdiff_r, h0, zero_smul])).elim
                  · have hfr_sub_pos : 1 ≤ Q.ord (formRatio (diff L' s₂) (diff L' s₁) - algebraMap L' E_L α) :=
                      (Q.valuation_lt_one_iff h0).mp (mem_fibre.mp (Q.mem_fibre_value Q.deg_eq_one hfr_reg))
                    rw [hdiff_r, Q.ordForm_smul h0 hs1_tr.diff_ne_zero, hQd1, add_zero]; exact hfr_sub_pos
                have := Q.ordForm_diff_of_ord_ne_zero (by omega : Q.ord r ≠ 0); omega
              rw [← HahnSeries.order_eq_orderTop_of_ne_zero (show σ Q ξ r ≠ 0 from (map_ne_zero_iff (σ Q ξ) (σ Q ξ).injective).mpr hr0),
                (hσ_spec Q hQS ξ hξ).2.1 r,
                show ((Curve.div L' z)⁺.support.lcm fun P => (P.ord z).toNat) = M from rfl,
                show (fun P => (P.ord z).toNat) Q = e Q from rfl,
                heQ, Nat.div_one]
              have h1 : (2 : ℤ) * (M : ℤ) ≥ (M : ℤ) + 1 := by omega
              have h2 : (M : ℤ) * Q.ord r ≥ (M : ℤ) * 2 := by nlinarith
              exact_mod_cast (by linarith : (M : ℤ) + 1 ≤ (M : ℤ) * Q.ord r)
          have hσ_eq : HahnSeries.single (-(M : ℤ)) 1 * (σ Q ξ s₂ - HahnSeries.C (Q.value s₂)) -
              HahnSeries.C α = HahnSeries.single (-(M : ℤ)) 1 * σ Q ξ r := by
            have hz_eq := (hσ_spec Q hQS ξ hξ).1
            dsimp only [r]
            rw [map_sub, map_sub, map_mul, (σ Q ξ).commutes, (σ Q ξ).commutes, hz_eq,
              LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply,
              mul_sub, mul_sub, mul_sub]
            congr 1
            rw [← mul_assoc (HahnSeries.single (-(M : ℤ)) (1 : L')),
              mul_comm (HahnSeries.single (-(M : ℤ)) (1 : L')) (HahnSeries.C α),
              mul_assoc (HahnSeries.C α), HahnSeries.single_mul_single, neg_add_cancel,
              mul_one, HahnSeries.single_zero_one, mul_one]
          have herr_ge1 : (1 : WithTop ℤ) ≤ (HahnSeries.single (-(M : ℤ)) 1 * σ Q ξ r).orderTop := by
            rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero]
            calc (1 : WithTop ℤ) = ((1 : ℤ) : WithTop ℤ) := rfl
              _ = (((-(M : ℤ) + ((M : ℤ) + 1)) : ℤ) : WithTop ℤ) := by congr 1; ring
              _ = ((-(M : ℤ)) : WithTop ℤ) + (((M : ℤ) + 1) : WithTop ℤ) := WithTop.coe_add _ _
              _ ≤ _ := add_le_add le_rfl hσr_ge
          have hC_ge0 : (0 : WithTop ℤ) ≤ (HahnSeries.C α : L'⸨X⸩).orderTop := by
            by_cases hα0 : α = 0 <;> simp [hα0]
          refine ⟨?_, ?_⟩
          · rw [show HahnSeries.single (-(M : ℤ)) 1 * (σ Q ξ s₂ - HahnSeries.C (Q.value s₂)) =
              HahnSeries.C α + HahnSeries.single (-(M : ℤ)) 1 * σ Q ξ r by rw [← hσ_eq]; abel]
            exact le_trans (le_min hC_ge0 (le_trans (by decide : (0 : WithTop ℤ) ≤ 1) herr_ge1))
              HahnSeries.min_orderTop_le_orderTop_add
          · have h0c : (HahnSeries.single (-(M : ℤ)) 1 * σ Q ξ r).coeff 0 = 0 :=
              le_orderTop_iff.mp herr_ge1 0 (by decide)
            rw [← hσ_eq, HahnSeries.coeff_sub, sub_eq_iff_eq_add] at h0c
            simpa using h0c
        have hs0 := hslope P₀ hP0S hP0 hd1_0 he0_1 1 h1_mem
        have hsP := hslope P hPS hPnD hd1_P heP_1 ζ hζ
        have hsub_eq : HahnSeries.single (-(M : ℤ)) 1 * (σ P₀ 1 s₂ - σ P ζ s₂) =
            HahnSeries.single (-(M : ℤ)) 1 * (σ P₀ 1 s₂ - HahnSeries.C (P₀.value s₂)) -
            HahnSeries.single (-(M : ℤ)) 1 * (σ P ζ s₂ - HahnSeries.C (P.value s₂)) := by
          rw [hs2_eq]; ring
        have hge0 : (0 : WithTop ℤ) ≤ (HahnSeries.single (-(M : ℤ)) 1 * (σ P₀ 1 s₂ - σ P ζ s₂)).orderTop := by
          rw [hsub_eq]; exact (laurentRegSubring L').sub_mem hs0.1 hsP.1
        have hc0 : (HahnSeries.single (-(M : ℤ)) 1 * (σ P₀ 1 s₂ - σ P ζ s₂)).coeff 0 =
            P₀.value (formRatio (diff L' s₂) (diff L' s₁)) - P.value (formRatio (diff L' s₂) (diff L' s₁)) := by
          rw [hsub_eq, HahnSeries.coeff_sub, hs0.2, hsP.2]
        have hsw : lStartsWith (HahnSeries.single (-(M : ℤ)) 1 * (σ P₀ 1 s₂ - σ P ζ s₂)) 0 _ := ⟨hge0, hc0⟩
        have hne_mul := lStartsWith_ne_zero hsw (sub_ne_zero.mpr hα_ne)
        have hne_sub : σ P₀ 1 s₂ - σ P ζ s₂ ≠ 0 := fun h0 => hne_mul (by simp [h0])
        refine ⟨hne_sub, ?_⟩
        have ho := lStartsWith_order_eq hsw (sub_ne_zero.mpr hα_ne)
        rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) hne_sub,
          HahnSeries.order_single one_ne_zero] at ho
        dsimp only at *; rw [ite_eq_right hPP, ite_eq_left hs2_eq]; omega
      · have hr0 := hσ_c0 P₀ hP0S 1 h1_mem
        have hrP := hσ_c0 P hPS ζ hζ
        have hge0 : (0 : WithTop ℤ) ≤ (σ P₀ 1 s₂ - σ P ζ s₂).orderTop :=
          (laurentRegSubring L').sub_mem hr0.1 hrP.1
        have hc0 : (σ P₀ 1 s₂ - σ P ζ s₂).coeff 0 = P₀.value s₂ - P.value s₂ := by
          rw [HahnSeries.coeff_sub]; exact congrArg₂ Sub.sub hr0.2 hrP.2
        have hsw : lStartsWith (σ P₀ 1 s₂ - σ P ζ s₂) 0 (P₀.value s₂ - P.value s₂) := ⟨hge0, hc0⟩
        rw [ite_eq_right hPP, ite_eq_right hs2_eq]
        exact ⟨lStartsWith_ne_zero hsw (sub_ne_zero.mpr (Ne.symm hs2_eq)), lStartsWith_order_eq hsw (sub_ne_zero.mpr (Ne.symm hs2_eq))⟩
  have hord_eq := congrArg HahnSeries.order hder
  rw [(hσ_spec P₀ hP0S 1 h1_mem).2.1, lorder_prod _ _ (fun p hp => (hfac_ord p hp).1)] at hord_eq
  have hsum : ∑ p ∈ (S.sigma (fun P => μ (e P))).erase ⟨P₀, 1⟩, (σ P₀ 1 s₂ - σ p.1 p.2 s₂).order =
      ((M / e P₀ : ℕ) : ℤ) * ((e P₀ - 1 : ℕ) : ℤ) +
      (if (P₀.value s₁, P₀.value s₂) ∈ W' then (M : ℤ) else 0) := by
    rw [Finset.sum_congr rfl fun p hp => (hfac_ord p hp).2]
    rw [Finset.sum_ite]
    have hcard1 : (((S.sigma (fun P => μ (e P))).erase ⟨P₀, 1⟩).filter (fun p => p.1 = P₀)).card = e P₀ - 1 := by
      have hc1 : ((S.sigma (fun P => μ (e P))).erase ⟨P₀, 1⟩).filter (fun p => p.1 = P₀) =
          ((μ (e P₀)).erase 1).image (fun ζ => (⟨P₀, ζ⟩ : Σ Q : Place L' E_L, L')) := by
        ext ⟨Q, ζ⟩
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_sigma, Finset.mem_image]
        constructor
        · rintro ⟨⟨hne, _, hζ⟩, rfl⟩; exact ⟨ζ, ⟨fun h1 => hne (by rw [h1]), hζ⟩, rfl⟩
        · rintro ⟨ζ', ⟨hζne, hζm⟩, heq⟩; cases heq; exact ⟨⟨fun h1 => hζne (by injection h1), hP0S, hζm⟩, rfl⟩
      rw [hc1, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
        Finset.card_erase_of_mem h1_mem, hμ_card (e P₀) (he_pos P₀ hP0S)]
    have hsum1 : ∑ _ ∈ ((S.sigma (fun P => μ (e P))).erase ⟨P₀, 1⟩).filter (fun p => p.1 = P₀), ((M / e P₀ : ℕ) : ℤ) =
        ((M / e P₀ : ℕ) : ℤ) * ((e P₀ - 1 : ℕ) : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard1, mul_comm]
    have hsum2 : ∑ p ∈ ((S.sigma (fun P => μ (e P))).erase ⟨P₀, 1⟩).filter (fun p => ¬ p.1 = P₀),
          (if p.1.value s₂ = P₀.value s₂ then (M : ℤ) else 0) =
        if (P₀.value s₁, P₀.value s₂) ∈ W' then (M : ℤ) else 0 := by
      by_cases hw : (P₀.value s₁, P₀.value s₂) ∈ W'
      · rw [ite_eq_left hw]
        obtain ⟨Pa, Pb, hab, hPa, hPb, ha1, ha2, hb1, hb2⟩ := hW_mem_to_double _ hw
        have hother : ∃ P₂ ∈ S, P₂ ≠ P₀ ∧ P₂.value s₂ = P₀.value s₂ ∧
            ∀ P ∈ S, P ≠ P₀ → P.value s₂ = P₀.value s₂ → P = P₂ := by
          by_cases h1 : P₀ = Pa
          · refine ⟨Pb, by change Pb ∈ (div L' (s₁ - algebraMap L' E_L (P₀.value s₁)))⁺.support; rw [h1, ha1, ← hb1]; exact hmem_pos_of_val Pb hPb,
              h1 ▸ hab.symm, by rw [hb2, h1, ha2], fun P hPS hPne hPs2 => ?_⟩
            by_contra hPnb
            exact hno_triple P₀ Pb P (h1 ▸ hab) (Ne.symm hPne) (Ne.symm hPnb) hP0 hPb
              (hnot_DL_of_pos P c hPS) ⟨by rw [h1, ha1, hb1], by rw [h1, ha2, hb2],
                (hval_of_mem_pos P c hPS).symm, hPs2.symm⟩
          · by_cases h2 : P₀ = Pb
            · refine ⟨Pa, by change Pa ∈ (div L' (s₁ - algebraMap L' E_L (P₀.value s₁)))⁺.support; rw [h2, hb1, ← ha1]; exact hmem_pos_of_val Pa hPa,
                h2 ▸ hab, by rw [ha2, h2, hb2], fun P hPS hPne hPs2 => ?_⟩
              by_contra hPna
              exact hno_triple Pa P₀ P (h2 ▸ hab) (Ne.symm hPna) (Ne.symm hPne) hPa hP0
                (hnot_DL_of_pos P c hPS) ⟨by rw [h2, hb1, ha1], by rw [h2, hb2, ha2],
                  by rw [ha1, ← hb1, ← h2]; exact (hval_of_mem_pos P c hPS).symm, by rw [ha2, ← hb2, ← h2, hPs2.symm]⟩
            · exact (hno_triple Pa Pb P₀ hab (Ne.symm h1) (Ne.symm h2) hPa hPb hP0
                ⟨ha1.trans hb1.symm, ha2.trans hb2.symm, ha1, ha2⟩).elim
        obtain ⟨P₂, hP2S, hP2ne, hP2s2, huniq⟩ := hother
        have hP2nD : P₂ ∉ D_L.support := hnot_DL_of_pos P₂ c hP2S
        have he2_1 : e P₂ = 1 := by
          have hd := (hno_vert P₀ P₂ hP2ne.symm hP0 hP2nD (hval_of_mem_pos P₂ c hP2S).symm hP2s2.symm).2
          change (P₂.ord (s₁ - algebraMap L' E_L c)).toNat = 1
          dsimp only [c]; rw [show P₀.value s₁ = P₂.value s₁ from (hval_of_mem_pos P₂ c hP2S).symm]
          have := hord_s1_eq P₂ hP2nD; omega
        have h1_mem2 : (1 : L') ∈ μ (e P₂) := (hμ_mem (e P₂) (he_pos P₂ hP2S) 1).mpr (one_pow _)
        rw [Finset.sum_eq_single ⟨P₂, 1⟩
          (fun ⟨Q, ξ⟩ hmem hne => by
            rw [ite_eq_right]; intro hQs2
            have hQS := (Finset.mem_sigma.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).2).1
            have hQne : Q ≠ P₀ := (Finset.mem_filter.mp hmem).2
            have hQP2 : Q = P₂ := huniq Q hQS hQne hQs2
            subst hQP2
            have hξ := (Finset.mem_sigma.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).2).2
            have hξ1 := (hμ_mem (e Q) (he_pos Q hQS) ξ).mp hξ
            rw [he2_1, pow_one] at hξ1; exact hne (by rw [hξ1]))
          (fun hn => (hn (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun he => hP2ne (congrArg Sigma.fst he), Finset.mem_sigma.mpr ⟨hP2S, h1_mem2⟩⟩, hP2ne⟩)).elim)]
        simp [hP2s2]
      · rw [ite_eq_right hw]
        refine Finset.sum_eq_zero fun ⟨Q, ξ⟩ hmem => ?_
        rw [ite_eq_right]; intro hQs2
        have hQS := (Finset.mem_sigma.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).2).1
        have hQne : Q ≠ P₀ := (Finset.mem_filter.mp hmem).2
        exact hw (hW_double_to_mem P₀ Q hQne.symm hP0 (hnot_DL_of_pos Q c hQS)
          (hval_of_mem_pos Q c hQS).symm hQs2.symm)
    rw [hsum1, hsum2]
  rw [hsum] at hord_eq
  have hM_mul_eq : (M : ℤ) = ((M / e P₀ : ℕ) : ℤ) * (e P₀ : ℤ) := by exact_mod_cast (hk_mul P₀ hP0S).symm
  have hMe_eq : ((M / e P₀ : ℕ) : ℤ) * (e P₀ : ℤ) = (M : ℤ) := hM_mul_eq.symm
  have hke_ne : ((M / e P₀ : ℕ) : ℤ) ≠ 0 := by
    intro h0; have h0' : M / e P₀ = 0 := by exact_mod_cast h0
    have hk := hk_mul P₀ hP0S; rw [h0', zero_mul] at hk; omega
  have hord_gm : P₀.ord (aeval ![s₁, s₂] (pderiv 1 g_mon)) =
      ((e P₀ - 1 : ℕ) : ℤ) + (if (P₀.value s₁, P₀.value s₂) ∈ W' then (e P₀ : ℤ) else 0) := by
    apply mul_left_cancel₀ hke_ne; rw [hord_eq, mul_add]
    split_ifs
    · rw [hMe_eq]
    · simp
  have hord_L : P₀.ord (aeval ![s₁, s₂] (pderiv 1 g_L)) = P₀.ord (aeval ![s₁, s₂] (pderiv 1 g_mon)) := by
    rw [hpd_mon_eq, map_mul, aeval_C]
    have hinv_ne : algebraMap L' E_L d₀⁻¹ ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap L' E_L).injective).mpr (inv_ne_zero hg_lead)
    change P₀.1.ord _ = P₀.1.ord (algebraMap L' E_L d₀⁻¹ * _)
    rw [P₀.1.ord_mul hinv_ne hgy_ne,
      show P₀.1.ord (algebraMap L' E_L d₀⁻¹) = 0 from P₀.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap _),
      zero_add]
  rw [hord_L, hord_gm]
  have heP0_eq : (e P₀ : ℤ) = P₀.ordForm (diff L' s₁) + 1 := by
    have h1 := hord_s1_eq P₀ hP0
    have hnn : 0 ≤ P₀.ord z := by
      have hne := Finsupp.mem_support_iff.mp hP0S
      have : (div L' z)⁺ P₀ = max (P₀.ord z) 0 := div_pos_apply _ _
      omega
    rw [show (e P₀ : ℤ) = P₀.ord z from Int.toNat_of_nonneg hnn]; exact h1
  have heP0_sub : ((e P₀ - 1 : ℕ) : ℤ) = P₀.ordForm (diff L' s₁) := by
    have := he_pos P₀ hP0S; omega
  rw [heP0_sub]
  split_ifs with hw
  · obtain ⟨Pa, Pb, hab, hPa, hPb, ha1, ha2, hb1, hb2⟩ := hW_mem_to_double _ hw
    have hd0 : P₀.ordForm (diff L' s₁) = 0 := by
      by_cases h1 : P₀ = Pa
      · rw [h1]; exact (hno_vert Pa Pb hab hPa hPb (ha1.trans hb1.symm) (ha2.trans hb2.symm)).1
      · by_cases h2 : P₀ = Pb
        · rw [h2]; exact (hno_vert Pa Pb hab hPa hPb (ha1.trans hb1.symm) (ha2.trans hb2.symm)).2
        · exact (hno_triple Pa Pb P₀ hab (Ne.symm h1) (Ne.symm h2) hPa hPb hP0
            ⟨ha1.trans hb1.symm, ha2.trans hb2.symm, ha1, ha2⟩).elim
    omega
  · rfl


private lemma hess_ne_zero_aux {L' E_L : Type} [Field L'] [IsAlgClosed L'] [CharZero L']
    [Field E_L] [Algebra L' E_L] [IsFunctionField L' E_L]
    {n : ℕ} {D_L : Divisor L' E_L} {s₁ s₂ : E_L}
    (hno_vert : ∀ P₁ P₂ : Place L' E_L, P₁ ≠ P₂ → P₁ ∉ D_L.support → P₂ ∉ D_L.support →
      P₁.value s₁ = P₂.value s₁ → P₁.value s₂ = P₂.value s₂ →
      P₁.ordForm (diff L' s₁) = 0 ∧ P₂.ordForm (diff L' s₁) = 0)
    (hno_tac : ∀ P₁ P₂ : Place L' E_L, P₁ ≠ P₂ → P₁ ∉ D_L.support → P₂ ∉ D_L.support →
      P₁.value s₁ = P₂.value s₁ → P₁.value s₂ = P₂.value s₂ →
      P₁.value (formRatio (diff L' s₂) (diff L' s₁)) ≠ P₂.value (formRatio (diff L' s₂) (diff L' s₁)))
    (hno_triple : ∀ P₁ P₂ P₃ : Place L' E_L, P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ →
      P₁ ∉ D_L.support → P₂ ∉ D_L.support → P₃ ∉ D_L.support →
      ¬ (P₁.value s₁ = P₂.value s₁ ∧ P₁.value s₂ = P₂.value s₂ ∧
         P₁.value s₁ = P₃.value s₁ ∧ P₁.value s₂ = P₃.value s₂))
    (g_L : MvPolynomial (Fin 2) L') (hg_ev : aeval ![s₁, s₂] g_L = 0)
    (hs1_tr : Transcendental L' s₁)
    (hreg_s2 : ∀ P : Place L' E_L, P ∉ D_L.support → P.1 s₂ ≤ 1)
    (hnot_DL_of_pos : ∀ (P : Place L' E_L) (c : L'), P ∈ (div L' (s₁ - algebraMap L' E_L c))⁺.support → P ∉ D_L.support)
    (hmem_pos_of_val : ∀ P : Place L' E_L, P ∉ D_L.support → P ∈ (div L' (s₁ - algebraMap L' E_L (P.value s₁)))⁺.support)
    (hval_of_mem_pos : ∀ (P : Place L' E_L) (c : L'), P ∈ (div L' (s₁ - algebraMap L' E_L c))⁺.support → P.value s₁ = c)
    (hord_s1_eq : ∀ P : Place L' E_L, P ∉ D_L.support → P.ord (s₁ - algebraMap L' E_L (P.value s₁)) = P.ordForm (diff L' s₁) + 1)
    (hfac_fin : ∀ c : L',
      (mvToPolyX1 (C (g_L.coeff (Finsupp.single (1 : Fin 2) n))⁻¹ * g_L)).map (Polynomial.evalRingHom c) =
        ∏ P ∈ (div L' (s₁ - algebraMap L' E_L c))⁺.support,
          (Polynomial.X - Polynomial.C (P.value s₂)) ^ (P.ord (s₁ - algebraMap L' E_L c)).toNat)
    (heval_poly_eq : ∀ (p : MvPolynomial (Fin 2) L') (a b : L'),
      ((mvToPolyX1 p).map (Polynomial.evalRingHom a)).eval b = aeval ![a, b] p)
    (hW_mem_to_double : ∀ w ∈ {w : L' × L' | aeval ![w.1, w.2] g_L = 0 ∧
        aeval ![w.1, w.2] (pderiv 0 g_L) = 0 ∧ aeval ![w.1, w.2] (pderiv 1 g_L) = 0},
      ∃ P₁ P₂ : Place L' E_L, P₁ ≠ P₂ ∧ P₁ ∉ D_L.support ∧ P₂ ∉ D_L.support ∧
      P₁.value s₁ = w.1 ∧ P₁.value s₂ = w.2 ∧ P₂.value s₁ = w.1 ∧ P₂.value s₂ = w.2) :
    ∀ w ∈ {w : L' × L' | aeval ![w.1, w.2] g_L = 0 ∧
        aeval ![w.1, w.2] (pderiv 0 g_L) = 0 ∧ aeval ![w.1, w.2] (pderiv 1 g_L) = 0},
      aeval ![w.1, w.2] (pderiv 0 (pderiv 0 g_L)) * aeval ![w.1, w.2] (pderiv 1 (pderiv 1 g_L)) -
        (aeval ![w.1, w.2] (pderiv 0 (pderiv 1 g_L))) ^ 2 ≠ 0 := by
  let d₀ : L' := g_L.coeff (Finsupp.single (1 : Fin 2) n)
  let g_mon : MvPolynomial (Fin 2) L' := C d₀⁻¹ * g_L
  have hpd_mon_eq (i : Fin 2) : pderiv i g_mon = C d₀⁻¹ * pderiv i g_L := by
    simp [g_mon, Derivation.leibniz, pderiv_C, smul_eq_mul]
  intro w hw
  obtain ⟨P₁, P₂, hne, hP1, hP2, ha1, ha2, hb1, hb2⟩ := hW_mem_to_double w hw
  have ⟨hd1, hd2⟩ := hno_vert P₁ P₂ hne hP1 hP2 (ha1.trans hb1.symm) (ha2.trans hb2.symm)
  have hα_ne := hno_tac P₁ P₂ hne hP1 hP2 (ha1.trans hb1.symm) (ha2.trans hb2.symm)
  let α₁ := P₁.value (formRatio (diff L' s₂) (diff L' s₁))
  let α₂ := P₂.value (formRatio (diff L' s₂) (diff L' s₁))
  have hquad (P : Place L' E_L) (hPnD : P ∉ D_L.support) (hs1_w : P.value s₁ = w.1)
      (hs2_w : P.value s₂ = w.2) (hd_P : P.ordForm (diff L' s₁) = 0) :
      let α := P.value (formRatio (diff L' s₂) (diff L' s₁))
      aeval ![w.1, w.2] (pderiv 0 (pderiv 0 g_L)) +
        2 * aeval ![w.1, w.2] (pderiv 0 (pderiv 1 g_L)) * α +
        aeval ![w.1, w.2] (pderiv 1 (pderiv 1 g_L)) * α ^ 2 = 0 := by
    intro α
    have hu : P.ord (s₁ - algebraMap L' E_L w.1) = 1 := by
      rw [← hs1_w]; have := hord_s1_eq P hPnD; omega
    let φ := P.expansion P.deg_eq_one hu
    have hφ_sp := P.isExpansionAlong_expansion P.deg_eq_one hu
    have hφ_u : φ (s₁ - algebraMap L' E_L w.1) = HahnSeries.single 1 1 :=
      P.expansion_self P.deg_eq_one hu
    have hx_ge : (φ s₁ - HahnSeries.C w.1 - HahnSeries.single 1 1).orderTop ≥ 2 := by
      have h0 : φ s₁ - HahnSeries.C w.1 - HahnSeries.single 1 1 = 0 := by
        rw [show s₁ = (s₁ - algebraMap L' E_L w.1) + algebraMap L' E_L w.1 by ring,
          map_add, φ.commutes, hφ_u]; simp [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
      rw [h0]; simp
    let r := s₂ - algebraMap L' E_L w.2 - algebraMap L' E_L α * (s₁ - algebraMap L' E_L w.1)
    have hfr_reg : P.1 (formRatio (diff L' s₂) (diff L' s₁)) ≤ 1 := by
      by_cases hds2_0 : diff L' s₂ = 0
      · have hfr0 : formRatio (diff L' s₂) (diff L' s₁) = 0 :=
          (smul_eq_zero.mp (by rw [formRatio_smul_cancel hs1_tr.diff_ne_zero, hds2_0])).resolve_right hs1_tr.diff_ne_zero
        rw [hfr0]; simp
      · rw [P.valuation_le_one_iff]
        have hnn := P.ordForm_diff_nonneg (hreg_s2 P hPnD)
        have hfr := P.ordForm_smul (formRatio_ne_zero hds2_0 hs1_tr.diff_ne_zero) hs1_tr.diff_ne_zero
        rw [formRatio_smul_cancel hs1_tr.diff_ne_zero] at hfr; omega
    have hy_ge : (φ s₂ - HahnSeries.C w.2 - HahnSeries.single 1 α).orderTop ≥ 2 := by
      have hsub : φ s₂ - HahnSeries.C w.2 - HahnSeries.single 1 α = φ r := by
        dsimp only [r]; rw [map_sub, map_sub, map_mul, φ.commutes, φ.commutes, hφ_u,
          LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply]
        simp only [HahnSeries.C_apply, HahnSeries.single_mul_single, mul_one, zero_add]
      rw [hsub]; by_cases hr0 : r = 0
      · simp [hr0]
      · have hr_ge2 : 2 ≤ P.ord r := by
          have hz_le : P.1 (s₁ - algebraMap L' E_L w.1) ≤ 1 := P.valuation_le_one_iff.mpr (by omega)
          have hz_lt : P.1 (s₁ - algebraMap L' E_L w.1) < 1 := (P.valuation_lt_one_iff (by
            rw [← hs1_w]; exact sub_algebraMap_ne_zero_of_transcendental hs1_tr _)).mpr (by omega)
          have hQ_r_reg : P.1 r ≤ 1 :=
            (P.1.map_sub _ _).trans (max_le
              ((P.1.map_sub _ _).trans (max_le (hreg_s2 P hPnD) (P.algebraMap_mem_ring _)))
              (by rw [P.1.map_mul]; exact mul_le_one₀ (P.algebraMap_mem_ring _) (WithZero.zero_le _) hz_le))
          have hr_val0 : P.value r = 0 := by
            dsimp only [r]
            rw [map_sub P.value, map_sub P.value, pval_mul P (P.algebraMap_mem_ring _) hz_le,
              P.value_algebraMap, P.value_algebraMap, hs2_w, sub_self,
              (P.valuation_lt_one_iff_of_mem_fibre (P.mem_fibre_value P.deg_eq_one hz_le)).mp (by simpa using hz_lt),
              mul_zero, sub_self]
          have hr_pos : 0 < P.ord r := (P.valuation_lt_one_iff hr0).mp (by
            have := mem_fibre.mp (P.mem_fibre_value P.deg_eq_one hQ_r_reg); rw [hr_val0, map_zero, sub_zero] at this; exact this)
          have hdiff_r : diff L' r = (formRatio (diff L' s₂) (diff L' s₁) - algebraMap L' E_L α) • diff L' s₁ := by
            have h1 : diff L' r = diff L' s₂ - diff L' (algebraMap L' E_L w.2) -
                (algebraMap L' E_L α • diff L' (s₁ - algebraMap L' E_L w.1) +
                  (s₁ - algebraMap L' E_L w.1) • diff L' (algebraMap L' E_L α)) := by
              change KaehlerDifferential.D L' E_L (s₂ - algebraMap L' E_L w.2 - algebraMap L' E_L α * (s₁ - algebraMap L' E_L w.1)) =
                KaehlerDifferential.D L' E_L s₂ - KaehlerDifferential.D L' E_L (algebraMap L' E_L w.2) -
                (algebraMap L' E_L α • KaehlerDifferential.D L' E_L (s₁ - algebraMap L' E_L w.1) +
                  (s₁ - algebraMap L' E_L w.1) • KaehlerDifferential.D L' E_L (algebraMap L' E_L α))
              rw [map_sub, map_sub, Derivation.leibniz]
            rw [h1, show diff L' (algebraMap L' E_L w.2) = 0 from Derivation.map_algebraMap _ _,
              show diff L' (algebraMap L' E_L α) = 0 from Derivation.map_algebraMap _ _,
              sub_zero, smul_zero, add_zero,
              show diff L' (s₁ - algebraMap L' E_L w.1) = diff L' s₁ - diff L' (algebraMap L' E_L w.1) from
                by change KaehlerDifferential.D L' E_L _ = _ - _; rw [map_sub],
              show diff L' (algebraMap L' E_L w.1) = 0 from Derivation.map_algebraMap _ _,
              sub_zero, sub_smul, formRatio_smul_cancel hs1_tr.diff_ne_zero]
          have hr_tr : Transcendental L' r := fun ha => by
            have := P.ord_eq_zero_of_isAlgebraic ha; omega
          have hdr_ge1 : 1 ≤ P.ordForm (diff L' r) := by
            by_cases h0 : formRatio (diff L' s₂) (diff L' s₁) - algebraMap L' E_L α = 0
            · exact (hr_tr.diff_ne_zero (by rw [hdiff_r, h0, zero_smul])).elim
            · have hfr_sub_pos : 1 ≤ P.ord (formRatio (diff L' s₂) (diff L' s₁) - algebraMap L' E_L α) :=
                (P.valuation_lt_one_iff h0).mp (mem_fibre.mp (P.mem_fibre_value P.deg_eq_one hfr_reg))
              rw [hdiff_r, P.ordForm_smul h0 hs1_tr.diff_ne_zero, hd_P, add_zero]; exact hfr_sub_pos
          have := P.ordForm_diff_of_ord_ne_zero (by omega : P.ord r ≠ 0); omega
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero (show φ r ≠ 0 from (map_ne_zero_iff φ φ.injective).mpr hr0),
          hφ_sp.order_map r]
        exact (WithTop.coe_le_coe.mpr hr_ge2)
    have hrel : aeval ![φ s₁, φ s₂] g_L = 0 := by
      have h1 : aeval ![φ s₁, φ s₂] g_L = φ (aeval ![s₁, s₂] g_L) := by
        have hcomp : (φ : E_L →ₐ[L'] L'⸨X⸩).comp (aeval ![s₁, s₂]) = aeval ![φ s₁, φ s₂] := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
        exact (DFunLike.congr_fun hcomp g_L).symm
      rw [h1, hg_ev, map_zero]
    exact taylor_order_two_of_node g_L w α hw.1 hw.2.1 hw.2.2 (φ s₁) (φ s₂) hx_ge hy_ge hrel
  have hq1 := hquad P₁ hP1 ha1 ha2 hd1
  have hq2 := hquad P₂ hP2 hb1 hb2 hd2
  have hgyy_ne : aeval ![w.1, w.2] (pderiv 1 (pderiv 1 g_L)) ≠ 0 := by
    let S := (div L' (s₁ - algebraMap L' E_L w.1))⁺.support
    have hP1S : P₁ ∈ S := by
      change P₁ ∈ (div L' (s₁ - algebraMap L' E_L w.1))⁺.support
      rw [← ha1]; exact hmem_pos_of_val P₁ hP1
    have hP2S : P₂ ∈ S := by
      change P₂ ∈ (div L' (s₁ - algebraMap L' E_L w.1))⁺.support
      rw [← hb1]; exact hmem_pos_of_val P₂ hP2
    have hfac := hfac_fin w.1
    rw [← Finset.mul_prod_erase S _ hP1S,
      ← Finset.mul_prod_erase (S.erase P₁) _ (Finset.mem_erase.mpr ⟨hne.symm, hP2S⟩),
      show (P₁.ord (s₁ - algebraMap L' E_L w.1)).toNat = 1 by rw [← ha1]; have := hord_s1_eq P₁ hP1; omega,
      show (P₂.ord (s₁ - algebraMap L' E_L w.1)).toNat = 1 by rw [← hb1]; have := hord_s1_eq P₂ hP2; omega,
      pow_one, pow_one, ha2, hb2] at hfac
    let rest : Polynomial L' := ∏ P ∈ (S.erase P₁).erase P₂,
      (Polynomial.X - Polynomial.C (P.value s₂)) ^ (P.ord (s₁ - algebraMap L' E_L w.1)).toNat
    have hfac' : (mvToPolyX1 g_mon).map (Polynomial.evalRingHom w.1) =
        (Polynomial.X - Polynomial.C w.2) ^ 2 * rest := by rw [hfac]; ring
    have hd2_ev := congrArg (fun p : Polynomial L' => p.derivative.derivative.eval w.2) hfac'
    have hdlhs : ((mvToPolyX1 g_mon).map (Polynomial.evalRingHom w.1)).derivative.derivative.eval w.2 =
        aeval ![w.1, w.2] (pderiv 1 (pderiv 1 g_mon)) := by
      rw [Polynomial.derivative_map, derivative_mvToPolyX1_clean,
        Polynomial.derivative_map, derivative_mvToPolyX1_clean, heval_poly_eq]
    have hdrhs : ((Polynomial.X - Polynomial.C w.2) ^ 2 * rest).derivative.derivative.eval w.2 =
        2 * rest.eval w.2 := by
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C]
    rw [hdlhs, hdrhs] at hd2_ev
    have hrest_ne : rest.eval w.2 ≠ 0 := by
      rw [← Polynomial.coe_evalRingHom w.2, map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun P hP => ?_
      have hPne2 : P ≠ P₂ := (Finset.mem_erase.mp hP).1
      have hPne1 : P ≠ P₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).1
      have hPS : P ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hP).2).2
      have hPnD : P ∉ D_L.support := hnot_DL_of_pos P w.1 hPS
      have hPs1 : P.value s₁ = w.1 := hval_of_mem_pos P w.1 hPS
      have hPs2_ne : P.value s₂ ≠ w.2 := fun h2 =>
        hno_triple P₁ P₂ P hne hPne1.symm hPne2.symm hP1 hP2 hPnD
          ⟨ha1.trans hb1.symm, ha2.trans hb2.symm, ha1.trans hPs1.symm, ha2.trans h2.symm⟩
      rw [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hPs2_ne))
    have hgm_yy_ne : aeval ![w.1, w.2] (pderiv 1 (pderiv 1 g_mon)) ≠ 0 := by
      rw [hd2_ev]; exact mul_ne_zero (by norm_num) hrest_ne
    intro h0; apply hgm_yy_ne
    rw [show pderiv 1 (pderiv 1 g_mon) = C d₀⁻¹ * pderiv 1 (pderiv 1 g_L) by
      rw [hpd_mon_eq, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul],
      map_mul, aeval_C, h0, mul_zero]
  have hdiff_q : (α₁ - α₂) * (2 * aeval ![w.1, w.2] (pderiv 0 (pderiv 1 g_L)) +
      aeval ![w.1, w.2] (pderiv 1 (pderiv 1 g_L)) * (α₁ + α₂)) = 0 := by
    linear_combination hq1 - hq2
  have h2b : 2 * aeval ![w.1, w.2] (pderiv 0 (pderiv 1 g_L)) =
      -aeval ![w.1, w.2] (pderiv 1 (pderiv 1 g_L)) * (α₁ + α₂) := by
    linear_combination (mul_eq_zero.mp hdiff_q).resolve_left (sub_ne_zero.mpr hα_ne)
  have ha_eq : aeval ![w.1, w.2] (pderiv 0 (pderiv 0 g_L)) =
      aeval ![w.1, w.2] (pderiv 1 (pderiv 1 g_L)) * (α₁ * α₂) := by
    linear_combination hq1 - α₁ * h2b
  intro h0
  have hsq : (aeval ![w.1, w.2] (pderiv 1 (pderiv 1 g_L))) ^ 2 * (α₁ - α₂) ^ 2 = 0 := by
    linear_combination -4 * h0 + 4 * aeval ![w.1, w.2] (pderiv 1 (pderiv 1 g_L)) * ha_eq -
      (2 * aeval ![w.1, w.2] (pderiv 0 (pderiv 1 g_L)) -
        aeval ![w.1, w.2] (pderiv 1 (pderiv 1 g_L)) * (α₁ + α₂)) * h2b
  exact mul_ne_zero (pow_ne_zero 2 hgyy_ne) (pow_ne_zero 2 (sub_ne_zero.mpr hα_ne)) hsq

/-- Exact degree-`n` homogeneous factorization at `∞` + exact order of `g_Y` at `D_L.support`
+ exact factorization of `g_L(c, X₁)` at every finite `c ∈ L'`! -/
lemma generic_poly_nodes_and_hessian {L' E_L : Type} [Field L'] [IsAlgClosed L'] [CharZero L']
    [Field E_L] [Algebra L' E_L] [IsFunctionField L' E_L]
    (hgenL : genus L' E_L = 1)
    {n : ℕ} (hn4 : 4 ≤ n)
    {D_L : Divisor L' E_L} (hDL_deg : D_L.deg = n)
    {s₁ s₂ : E_L}
    (hp1 : poles L' s₁ = D_L) (hp2 : poles L' s₂ = D_L)
    (hdist_ratios : ∀ P ∈ D_L.support, ∀ Q ∈ D_L.support, P ≠ Q →
      P.value (s₂ / s₁) ≠ Q.value (s₂ / s₁))
    (hsub_ord : ∀ P ∈ D_L.support,
      P.ord (s₂ - algebraMap L' E_L (P.value (s₂ / s₁)) * s₁) = -(D_L P - 1))
    (hno_cusp : ∀ P : Place L' E_L, P ∉ D_L.support →
      P.ordForm (diff L' s₁) = 0 ∨ P.ordForm (diff L' s₂) = 0)
    (hno_vert : ∀ P₁ P₂ : Place L' E_L, P₁ ≠ P₂ → P₁ ∉ D_L.support → P₂ ∉ D_L.support →
      P₁.value s₁ = P₂.value s₁ → P₁.value s₂ = P₂.value s₂ →
      P₁.ordForm (diff L' s₁) = 0 ∧ P₂.ordForm (diff L' s₁) = 0)
    (hno_tac : ∀ P₁ P₂ : Place L' E_L, P₁ ≠ P₂ → P₁ ∉ D_L.support → P₂ ∉ D_L.support →
      P₁.value s₁ = P₂.value s₁ → P₁.value s₂ = P₂.value s₂ →
      P₁.value (formRatio (diff L' s₂) (diff L' s₁)) ≠ P₂.value (formRatio (diff L' s₂) (diff L' s₁)))
    (hno_triple : ∀ P₁ P₂ P₃ : Place L' E_L,
      P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ →
      P₁ ∉ D_L.support → P₂ ∉ D_L.support → P₃ ∉ D_L.support →
      ¬ (P₁.value s₁ = P₂.value s₁ ∧ P₁.value s₂ = P₂.value s₂ ∧
         P₁.value s₁ = P₃.value s₁ ∧ P₁.value s₂ = P₃.value s₂))
    (hbir : L'⟮s₁, s₂⟯ = ⊤)
    (g_L : MvPolynomial (Fin 2) L')
    (hg_tot : ∀ s ∈ g_L.support, s 0 + s 1 ≤ n)
    (hg_lead : g_L.coeff (Finsupp.single (1 : Fin 2) n) ≠ 0)
    (hg_ev : aeval ![s₁, s₂] g_L = 0) :
    let W' : Set (L' × L') := {w | aeval ![w.1, w.2] g_L = 0 ∧
      aeval ![w.1, w.2] (pderiv 0 g_L) = 0 ∧ aeval ![w.1, w.2] (pderiv 1 g_L) = 0}
    W'.Finite ∧ W'.Nonempty ∧ W'.ncard = n * (n - 3) / 2 ∧
    (∀ w ∈ W', ∃ P₁ P₂ : Place L' E_L,
      P₁ ≠ P₂ ∧ P₁ ∉ D_L.support ∧ P₂ ∉ D_L.support ∧
      P₁.value s₁ = w.1 ∧ P₁.value s₂ = w.2 ∧
      P₂.value s₁ = w.1 ∧ P₂.value s₂ = w.2) ∧
    (∀ P₁ P₂ : Place L' E_L, P₁ ≠ P₂ → P₁ ∉ D_L.support → P₂ ∉ D_L.support →
      P₁.value s₁ = P₂.value s₁ → P₁.value s₂ = P₂.value s₂ →
      (P₁.value s₁, P₁.value s₂) ∈ W') ∧
    (∀ w ∈ W',
      aeval ![w.1, w.2] (pderiv 0 (pderiv 0 g_L)) * aeval ![w.1, w.2] (pderiv 1 (pderiv 1 g_L)) -
        (aeval ![w.1, w.2] (pderiv 0 (pderiv 1 g_L))) ^ 2 ≠ 0) := by
  classical
  intro W'
  let d₀ : L' := g_L.coeff (Finsupp.single (1 : Fin 2) n)
  let g_mon : MvPolynomial (Fin 2) L' := C d₀⁻¹ * g_L
  have hgm_tot : ∀ s ∈ g_mon.support, s 0 + s 1 ≤ n := fun s hs =>
    hg_tot s (by
      rw [MvPolynomial.mem_support_iff] at hs ⊢
      intro h0; apply hs; simp [g_mon, coeff_C_mul, h0])
  have hgm_lead : g_mon.coeff (Finsupp.single (1 : Fin 2) n) = 1 := by
    simp [g_mon, d₀, coeff_C_mul, inv_mul_cancel₀ hg_lead]
  have hgm_ev : aeval ![s₁, s₂] g_mon = 0 := by simp [g_mon, map_mul, hg_ev]
  have hs1_ne : s₁ ≠ 0 := by
    intro h0
    have hD_ne : D_L.support.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have := hDL_deg; rw [Finsupp.support_eq_empty.mp he, map_zero] at this; omega
    obtain ⟨P, hP⟩ := hD_ne
    have hpo := congrArg (fun D : Divisor L' E_L => D P) hp1
    simp [poles_apply, h0] at hpo; exact Finsupp.mem_support_iff.mp hP hpo.symm
  have hs1_tr : Transcendental L' s₁ := fun ha => by
    have hD_ne : D_L.support.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have := hDL_deg; rw [Finsupp.support_eq_empty.mp he, map_zero] at this; omega
    obtain ⟨P, hP⟩ := hD_ne
    have := P.ord_eq_zero_of_isAlgebraic ha
    have hpo := congrArg (fun D : Divisor L' E_L => D P) hp1
    simp [poles_apply, this] at hpo; exact Finsupp.mem_support_iff.mp hP hpo.symm
  have hs2_tr : Transcendental L' s₂ := fun ha => by
    have hD_ne : D_L.support.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have := hDL_deg; rw [Finsupp.support_eq_empty.mp he, map_zero] at this; omega
    obtain ⟨P, hP⟩ := hD_ne
    have := P.ord_eq_zero_of_isAlgebraic ha
    have hpo := congrArg (fun D : Divisor L' E_L => D P) hp2
    simp [poles_apply, this] at hpo; exact Finsupp.mem_support_iff.mp hP hpo.symm
  have hfin1 : Module.finrank L'⟮s₁⟯ E_L = n := by
    have h := Curve.deg_poles_eq_finrank (k := L') (t := s₁)
    rw [hp1, hDL_deg] at h; exact_mod_cast h.symm
  have hfin2 : Module.finrank L'⟮s₂⟯ E_L = n := by
    have h := Curve.deg_poles_eq_finrank (k := L') (t := s₂)
    rw [hp2, hDL_deg] at h; exact_mod_cast h.symm
  have hDL_pos : ∀ P ∈ D_L.support, 1 ≤ D_L P := fun P hP => by
    have hpo := congrArg (fun D : Divisor L' E_L => D P) hp1
    have hne : D_L P ≠ 0 := Finsupp.mem_support_iff.mp hP
    simp [poles_apply] at hpo; omega
  have hDL_ord1 : ∀ P ∈ D_L.support, P.ord s₁ = -D_L P := fun P hP => by
    have hpo := congrArg (fun D : Divisor L' E_L => D P) hp1
    have hpos := hDL_pos P hP; simp [poles_apply] at hpo; omega
  have hDL_ord2 : ∀ P ∈ D_L.support, P.ord s₂ = -D_L P := fun P hP => by
    have hpo := congrArg (fun D : Divisor L' E_L => D P) hp2
    have hpos := hDL_pos P hP; simp [poles_apply] at hpo; omega
  have hDL_r_ne : ∀ P ∈ D_L.support, P.value (s₂ / s₁) ≠ 0 := fun P hP => by
    have hs2_ne : s₂ ≠ 0 := fun h0 => by have := hDL_ord2 P hP; simp [h0] at this; have := hDL_pos P hP; omega
    apply P.value_ne_zero P.deg_eq_one
    rw [P.valuation_eq_exp_neg_ord (div_ne_zero hs2_ne hs1_ne)]
    change exp (-P.1.ord (s₂ / s₁)) = 1
    rw [P.1.ord_div hs2_ne hs1_ne]
    change exp (-(P.ord s₂ - P.ord s₁)) = 1
    rw [hDL_ord2 P hP, hDL_ord1 P hP]; simp
  -- Helper: univariate specialization of g_mon at any (x ↦ c, y ↦ T) has degree n, monic!
  have hpoly_mon_deg (f : L'⸨X⸩) :
      let q : Polynomial L'⸨X⸩ := (mvToPolyX1 g_mon).map (Polynomial.aeval f).toRingHom
      q.Monic ∧ q.natDegree = n := by
    intro q
    have hcn : q.coeff n = 1 := by
      dsimp only [q, mvToPolyX1]; rw [Polynomial.coeff_map, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single (Finsupp.single (1 : Fin 2) n)
        (fun m hm hne => by
          have hle := hgm_tot m hm
          have h1ne : m 1 ≠ n := fun he => hne (Finsupp.ext fun i => by
            fin_cases i
            · change m 0 = (Finsupp.single (1 : Fin 2) n) 0
              rw [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]; omega
            · change m 1 = (Finsupp.single (1 : Fin 2) n) 1
              rw [Finsupp.single_eq_same]; exact he)
          rw [Polynomial.coeff_C_mul_X_pow, if_neg h1ne.symm])
        (fun hn => (hn (MvPolynomial.mem_support_iff.mpr (by rw [hgm_lead]; exact one_ne_zero))).elim)]
      simp [Polynomial.coeff_C_mul_X_pow, hgm_lead]
    have hle : q.natDegree ≤ n := by
      dsimp only [q, mvToPolyX1]
      refine (Polynomial.natDegree_map_le).trans ((Polynomial.natDegree_sum_le _ _).trans ?_)
      refine Finset.sup_le fun m hm => ?_
      have htot := hgm_tot m hm
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hdeg : q.natDegree = n := le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero))
    exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcn], hdeg⟩
  have hμ_card := mu_card (L' := L')
  have hμ_mem := mu_mem (L' := L')
  have hfac_fin_gen := fac_fin_gen hn4 hDL_deg
  have hfac_fin : ∀ c : L',
      (mvToPolyX1 g_mon).map (Polynomial.evalRingHom c) =
        ∏ P ∈ (div L' (s₁ - algebraMap L' E_L c))⁺.support,
          (Polynomial.X - Polynomial.C (P.value s₂)) ^ (P.ord (s₁ - algebraMap L' E_L c)).toNat :=
    hfac_fin_gen s₁ s₂ g_mon hp1 hp2 hbir hgm_tot hgm_lead hgm_ev
  have hinf_facts := inf_facts_aux hn4 hDL_deg hp1 hp2 hdist_ratios hsub_ord hbir g_L hg_lead
    hs1_ne hs1_tr hfin1 hDL_pos hDL_ord1 hDL_ord2 hDL_r_ne hgm_tot hgm_ev hpoly_mon_deg
  -- Now finish exact characterization of W', Hessian ≠ 0, and W'.ncard = n(n-3)/2!
  -- Helper: chain rule for diff L' on aeval ![s₁, s₂] p.
  have hdiff_mv : ∀ p : MvPolynomial (Fin 2) L',
      diff L' (aeval ![s₁, s₂] p) =
        aeval ![s₁, s₂] (pderiv 0 p) • diff L' s₁ +
        aeval ![s₁, s₂] (pderiv 1 p) • diff L' s₂ := by
    intro p; induction p using MvPolynomial.induction_on with
    | C c =>
      change KaehlerDifferential.D L' E_L (aeval ![s₁, s₂] (C c)) = _
      simp [Derivation.map_algebraMap]
    | add p q hp hq =>
      simp only [map_add, hp, hq, add_smul]; abel
    | mul_X p i hp =>
      rw [map_mul, show diff L' (aeval ![s₁, s₂] p * aeval ![s₁, s₂] (X i)) =
        aeval ![s₁, s₂] p • diff L' (aeval ![s₁, s₂] (X i)) + aeval ![s₁, s₂] (X i) • diff L' (aeval ![s₁, s₂] p)
          from Derivation.leibniz _ _ _, hp, Derivation.leibniz, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_add,
        map_mul, map_mul, map_mul, map_mul]
      fin_cases i
      · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl]
        simp only [pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), aeval_X,
          Matrix.cons_val_zero, map_one, map_zero, mul_one, mul_zero, add_zero, zero_add, add_smul,
          smul_add, smul_smul]; abel
      · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
        simp only [pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, map_one, map_zero, mul_one, mul_zero, add_zero, zero_add, add_smul,
          smul_add, smul_smul]; abel
  -- Helper: for any P ∉ D_L.support, s₁ and s₂ are regular at P and P.ordForm (diff L' s_i) = P.ord (s_i - P.value s_i) - 1.
  have hreg_s1 : ∀ P : Place L' E_L, P ∉ D_L.support → P.1 s₁ ≤ 1 := fun P hP => by
    have h0 : (poles L' s₁) P = 0 := by rw [hp1]; exact Finsupp.notMem_support_iff.mp hP
    simp [poles_apply] at h0; exact P.valuation_le_one_iff.mpr h0
  have hreg_s2 : ∀ P : Place L' E_L, P ∉ D_L.support → P.1 s₂ ≤ 1 := fun P hP => by
    have h0 : (poles L' s₂) P = 0 := by rw [hp2]; exact Finsupp.notMem_support_iff.mp hP
    simp [poles_apply] at h0; exact P.valuation_le_one_iff.mpr h0
  have hnot_DL_of_pos : ∀ (P : Place L' E_L) (c : L'),
      P ∈ (div L' (s₁ - algebraMap L' E_L c))⁺.support → P ∉ D_L.support := fun P c hP hPD => by
    have hpos : 0 < P.ord (s₁ - algebraMap L' E_L c) := by
      have hne : (div L' (s₁ - algebraMap L' E_L c))⁺ P ≠ 0 := Finsupp.mem_support_iff.mp hP
      have h1 : (div L' (s₁ - algebraMap L' E_L c))⁺ P = max (P.ord (s₁ - algebraMap L' E_L c)) 0 := by exact div_pos_apply _ _
      omega
    have hs1_r : P.1 s₁ ≤ 1 := by
      rw [show s₁ = (s₁ - algebraMap L' E_L c) + algebraMap L' E_L c by ring]
      exact (P.1.map_add _ _).trans (max_le (P.valuation_le_one_iff.mpr hpos.le) (P.algebraMap_mem_ring c))
    have := hDL_ord1 P hPD; have := hDL_pos P hPD
    have := P.valuation_le_one_iff.mp hs1_r; omega
  have hnot_DL_of_pos2 : ∀ (P : Place L' E_L) (c : L'),
      P ∈ (div L' (s₂ - algebraMap L' E_L c))⁺.support → P ∉ D_L.support := fun P c hP hPD => by
    have hpos : 0 < P.ord (s₂ - algebraMap L' E_L c) := by
      have hne : (div L' (s₂ - algebraMap L' E_L c))⁺ P ≠ 0 := Finsupp.mem_support_iff.mp hP
      have h1 : (div L' (s₂ - algebraMap L' E_L c))⁺ P = max (P.ord (s₂ - algebraMap L' E_L c)) 0 := by exact div_pos_apply _ _
      omega
    have hs2_r : P.1 s₂ ≤ 1 := by
      rw [show s₂ = (s₂ - algebraMap L' E_L c) + algebraMap L' E_L c by ring]
      exact (P.1.map_add _ _).trans (max_le (P.valuation_le_one_iff.mpr hpos.le) (P.algebraMap_mem_ring c))
    have := hDL_ord2 P hPD; have := hDL_pos P hPD
    have := P.valuation_le_one_iff.mp hs2_r; omega
  have hmem_pos_of_val : ∀ (P : Place L' E_L), P ∉ D_L.support →
      P ∈ (div L' (s₁ - algebraMap L' E_L (P.value s₁)))⁺.support := fun P hP => by
    have hlt := mem_fibre.mp (P.mem_fibre_value P.deg_eq_one (hreg_s1 P hP))
    have hne : s₁ - algebraMap L' E_L (P.value s₁) ≠ 0 := sub_algebraMap_ne_zero_of_transcendental hs1_tr _
    have hpos : 0 < P.ord (s₁ - algebraMap L' E_L (P.value s₁)) := (P.valuation_lt_one_iff hne).mp hlt
    exact Finsupp.mem_support_iff.mpr (by
      have h1 : (div L' (s₁ - algebraMap L' E_L (P.value s₁)))⁺ P =
        max (P.ord (s₁ - algebraMap L' E_L (P.value s₁))) 0 := by exact div_pos_apply _ _
      omega)
  have hval_of_mem_pos : ∀ (P : Place L' E_L) (c : L'),
      P ∈ (div L' (s₁ - algebraMap L' E_L c))⁺.support → P.value s₁ = c := fun P c hP => by
    have hpos : 0 < P.ord (s₁ - algebraMap L' E_L c) := by
      have hne : (div L' (s₁ - algebraMap L' E_L c))⁺ P ≠ 0 := Finsupp.mem_support_iff.mp hP
      have h1 : (div L' (s₁ - algebraMap L' E_L c))⁺ P = max (P.ord (s₁ - algebraMap L' E_L c)) 0 := by exact div_pos_apply _ _
      omega
    have hne := sub_algebraMap_ne_zero_of_transcendental hs1_tr c
    have hlt : P.1 (s₁ - algebraMap L' E_L c) < 1 := (P.valuation_lt_one_iff hne).mpr hpos
    exact fibre.value_eq (mem_fibre.mpr hlt)
  have hval_of_mem_pos2 : ∀ (P : Place L' E_L) (c : L'),
      P ∈ (div L' (s₂ - algebraMap L' E_L c))⁺.support → P.value s₂ = c := fun P c hP => by
    have hpos : 0 < P.ord (s₂ - algebraMap L' E_L c) := by
      have hne : (div L' (s₂ - algebraMap L' E_L c))⁺ P ≠ 0 := Finsupp.mem_support_iff.mp hP
      have h1 : (div L' (s₂ - algebraMap L' E_L c))⁺ P = max (P.ord (s₂ - algebraMap L' E_L c)) 0 := by exact div_pos_apply _ _
      omega
    have hne := sub_algebraMap_ne_zero_of_transcendental hs2_tr c
    have hlt : P.1 (s₂ - algebraMap L' E_L c) < 1 := (P.valuation_lt_one_iff hne).mpr hpos
    exact fibre.value_eq (mem_fibre.mpr hlt)
  have hmem_pos2_of_val : ∀ (P : Place L' E_L), P ∉ D_L.support →
      P ∈ (div L' (s₂ - algebraMap L' E_L (P.value s₂)))⁺.support := fun P hP => by
    have hlt : P.1 (s₂ - algebraMap L' E_L (P.value s₂)) < 1 := mem_fibre.mp (P.mem_fibre_value P.deg_eq_one (hreg_s2 P hP))
    have hne : s₂ - algebraMap L' E_L (P.value s₂) ≠ 0 := sub_algebraMap_ne_zero_of_transcendental hs2_tr _
    have hpos : 0 < P.ord (s₂ - algebraMap L' E_L (P.value s₂)) := (P.valuation_lt_one_iff hne).mp hlt
    exact Finsupp.mem_support_iff.mpr (by
      have h1 : (div L' (s₂ - algebraMap L' E_L (P.value s₂)))⁺ P =
        max (P.ord (s₂ - algebraMap L' E_L (P.value s₂))) 0 := by exact div_pos_apply _ _
      omega)
  have hord_s1_eq : ∀ P : Place L' E_L, P ∉ D_L.support →
      P.ord (s₁ - algebraMap L' E_L (P.value s₁)) = P.ordForm (diff L' s₁) + 1 := fun P _ => by
    have := P.ordForm_diff_eq_ord_sub_value hs1_tr; omega
  have hord_s2_eq : ∀ P : Place L' E_L, P ∉ D_L.support →
      P.ord (s₂ - algebraMap L' E_L (P.value s₂)) = P.ordForm (diff L' s₂) + 1 := fun P _ => by
    have := P.ordForm_diff_eq_ord_sub_value hs2_tr; omega
  have hpd_mon_eq (i : Fin 2) : pderiv i g_mon = C d₀⁻¹ * pderiv i g_L := by
    simp [g_mon, Derivation.leibniz, pderiv_C, smul_eq_mul]
  have hpd_ev_eq (i : Fin 2) (w : L' × L') :
      aeval ![w.1, w.2] (pderiv i g_L) = 0 ↔ aeval ![w.1, w.2] (pderiv i g_mon) = 0 := by
    rw [hpd_mon_eq, map_mul, aeval_C]; simp [d₀, inv_ne_zero hg_lead]
  have hev_mon_eq (w : L' × L') : aeval ![w.1, w.2] g_L = 0 ↔ aeval ![w.1, w.2] g_mon = 0 := by
    change _ ↔ aeval ![w.1, w.2] (C d₀⁻¹ * g_L) = 0; rw [map_mul, aeval_C]; simp [d₀, inv_ne_zero hg_lead]
  have heval_poly_eq (p : MvPolynomial (Fin 2) L') (a b : L') :
      ((mvToPolyX1 p).map (Polynomial.evalRingHom a)).eval b = aeval ![a, b] p := by
    rw [Polynomial.eval_map, ← eval_mvToPolyX1 p a b]; congr 1
  -- Step A: exact characterization of W' as the set of double points!
  have hW_double_to_mem : ∀ P₁ P₂ : Place L' E_L, P₁ ≠ P₂ → P₁ ∉ D_L.support → P₂ ∉ D_L.support →
      P₁.value s₁ = P₂.value s₁ → P₁.value s₂ = P₂.value s₂ →
      (P₁.value s₁, P₁.value s₂) ∈ W' := by
    intro P₁ P₂ hne hP1 hP2 hs1_eq hs2_eq
    have ⟨hds1_1, hds1_2⟩ := hno_vert P₁ P₂ hne hP1 hP2 hs1_eq hs2_eq
    let a := P₁.value s₁
    let b := P₁.value s₂
    let S := (div L' (s₁ - algebraMap L' E_L a))⁺.support
    have hP1S : P₁ ∈ S := hmem_pos_of_val P₁ hP1
    have hP2S : P₂ ∈ S := by
      change P₂ ∈ (div L' (s₁ - algebraMap L' E_L (P₁.value s₁)))⁺.support
      rw [hs1_eq]; exact hmem_pos_of_val P₂ hP2
    have hq_fac := hfac_fin a
    have hpair_dvd : (Polynomial.X - Polynomial.C b) ^ 2 ∣
        (mvToPolyX1 g_mon).map (Polynomial.evalRingHom a) := by
      rw [hq_fac, ← Finset.mul_prod_erase S _ hP1S,
        ← Finset.mul_prod_erase (S.erase P₁) _ (Finset.mem_erase.mpr ⟨hne.symm, hP2S⟩)]
      have h1 : (P₁.ord (s₁ - algebraMap L' E_L a)).toNat = 1 := by
        dsimp only [a]; have := hord_s1_eq P₁ hP1; omega
      have h2 : (P₂.ord (s₁ - algebraMap L' E_L a)).toNat = 1 := by
        change (P₂.ord (s₁ - algebraMap L' E_L (P₁.value s₁))).toNat = 1
        rw [hs1_eq]; have := hord_s1_eq P₂ hP2; omega
      rw [h1, h2, show P₂.value s₂ = b from hs2_eq.symm]
      exact ⟨∏ P ∈ (S.erase P₁).erase P₂, (Polynomial.X - Polynomial.C (P.value s₂)) ^ (P.ord (s₁ - algebraMap L' E_L a)).toNat, by dsimp only [b]; ring⟩
    obtain ⟨r, hr⟩ := hpair_dvd
    have hgm0 : aeval ![a, b] g_mon = 0 := by
      rw [← heval_poly_eq, hr]; simp
    have hgmY0 : aeval ![a, b] (pderiv 1 g_mon) = 0 := by
      rw [← heval_poly_eq, ← derivative_mvToPolyX1_clean, ← Polynomial.derivative_map, hr,
        Polynomial.derivative_mul, Polynomial.derivative_pow]; simp
    have hgmX0 : aeval ![a, b] (pderiv 0 g_mon) = 0 := by
      have hrel := hdiff_mv g_mon
      rw [hgm_ev, show diff L' (0 : E_L) = 0 from map_zero _] at hrel
      have hratio_reg : P₁.1 (formRatio (diff L' s₂) (diff L' s₁)) ≤ 1 := by
        have hds1_ne : diff L' s₁ ≠ 0 := hs1_tr.diff_ne_zero
        by_cases hds2_0 : diff L' s₂ = 0
        · have hfr0 : formRatio (diff L' s₂) (diff L' s₁) = 0 :=
            (smul_eq_zero.mp (by rw [formRatio_smul_cancel hds1_ne, hds2_0])).resolve_right hds1_ne
          rw [hfr0]; simp
        · rw [P₁.valuation_le_one_iff]
          have hnn := P₁.ordForm_diff_nonneg (hreg_s2 P₁ hP1)
          have hfr := P₁.ordForm_smul (formRatio_ne_zero hds2_0 hds1_ne) hds1_ne
          rw [formRatio_smul_cancel hds1_ne] at hfr
          omega
      have hp1_reg := value_aeval_mv P₁ (hreg_s1 P₁ hP1) (hreg_s2 P₁ hP1) (pderiv 1 g_mon)
      have hp0_reg := value_aeval_mv P₁ (hreg_s1 P₁ hP1) (hreg_s2 P₁ hP1) (pderiv 0 g_mon)
      have hrel_el : aeval ![s₁, s₂] (pderiv 0 g_mon) +
          aeval ![s₁, s₂] (pderiv 1 g_mon) * formRatio (diff L' s₂) (diff L' s₁) = 0 := by
        have hsm : (aeval ![s₁, s₂] (pderiv 0 g_mon) +
            aeval ![s₁, s₂] (pderiv 1 g_mon) * formRatio (diff L' s₂) (diff L' s₁)) • diff L' s₁ = 0 := by
          rw [add_smul, mul_smul, formRatio_smul_cancel hs1_tr.diff_ne_zero]; exact hrel.symm
        exact (smul_eq_zero.mp hsm).resolve_right hs1_tr.diff_ne_zero
      have hval_rel := congrArg P₁.value hrel_el
      have hmul_reg : P₁.1 (aeval ![s₁, s₂] (pderiv 1 g_mon) * formRatio (diff L' s₂) (diff L' s₁)) ≤ 1 := by
        rw [P₁.1.map_mul]; exact mul_le_one₀ hp1_reg.1 (WithZero.zero_le _) hratio_reg
      have hval0 : P₁.value 0 = 0 := map_zero P₁.value
      rw [hval0, map_add P₁.value, pval_mul P₁ hp1_reg.1 hratio_reg,
        hp0_reg.2, hp1_reg.2, hgmY0, zero_mul, add_zero] at hval_rel
      exact hval_rel
    exact ⟨(hev_mon_eq (a, b)).mpr hgm0, (hpd_ev_eq 0 (a, b)).mpr hgmX0, (hpd_ev_eq 1 (a, b)).mpr hgmY0⟩
  have hW_mem_to_double : ∀ w ∈ W', ∃ P₁ P₂ : Place L' E_L,
      P₁ ≠ P₂ ∧ P₁ ∉ D_L.support ∧ P₂ ∉ D_L.support ∧
      P₁.value s₁ = w.1 ∧ P₁.value s₂ = w.2 ∧
      P₂.value s₁ = w.1 ∧ P₂.value s₂ = w.2 := by
    intro w ⟨hw0, hwX, hwY⟩
    have hgm0 : ((mvToPolyX1 g_mon).map (Polynomial.evalRingHom w.1)).eval w.2 = 0 := by
      rw [heval_poly_eq]; exact (hev_mon_eq w).mp hw0
    rw [hfac_fin w.1, ← Polynomial.coe_evalRingHom w.2, map_prod] at hgm0
    obtain ⟨P₁, hP1S, hP1_zero⟩ := Finset.prod_eq_zero_iff.mp hgm0
    rw [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hP1_zero
    have hP1_s2 : P₁.value s₂ = w.2 := (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hP1_zero)).symm
    have hP1_s1 : P₁.value s₁ = w.1 := hval_of_mem_pos P₁ w.1 hP1S
    have hP1_nD : P₁ ∉ D_L.support := hnot_DL_of_pos P₁ w.1 hP1S
    by_contra hno; push Not at hno
    by_cases hd1 : P₁.ordForm (diff L' s₁) = 0
    · -- Simple root of g_mon(w.1, T), contradicting hwY!
      let S := (div L' (s₁ - algebraMap L' E_L w.1))⁺.support
      have hfac := hfac_fin w.1
      rw [← Finset.mul_prod_erase S _ hP1S,
        show (P₁.ord (s₁ - algebraMap L' E_L w.1)).toNat = 1 by
          rw [← hP1_s1]; have := hord_s1_eq P₁ hP1_nD; omega, pow_one, hP1_s2] at hfac
      have hder := congrArg (fun p : Polynomial L' => p.derivative.eval w.2) hfac
      have hdlhs : ((mvToPolyX1 g_mon).map (Polynomial.evalRingHom w.1)).derivative.eval w.2 =
          aeval ![w.1, w.2] (pderiv 1 g_mon) := by
        rw [Polynomial.derivative_map, derivative_mvToPolyX1_clean, heval_poly_eq]
      rw [hdlhs, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.derivative_X_sub_C, Polynomial.eval_one, one_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
        ← Polynomial.coe_evalRingHom w.2, map_prod] at hder
      have hne0 : ∏ P ∈ S.erase P₁, (Polynomial.evalRingHom w.2)
          ((Polynomial.X - Polynomial.C (P.value s₂)) ^ (P.ord (s₁ - algebraMap L' E_L w.1)).toNat) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun P hP => ?_
        have hPne : P ≠ P₁ := (Finset.mem_erase.mp hP).1
        have hPS : P ∈ S := (Finset.mem_erase.mp hP).2
        have hPnD : P ∉ D_L.support := hnot_DL_of_pos P w.1 hPS
        have hPs1 : P.value s₁ = w.1 := hval_of_mem_pos P w.1 hPS
        have hPs2_ne : P.value s₂ ≠ w.2 := hno P₁ P hPne.symm hP1_nD hPnD hP1_s1 hP1_s2 hPs1
        rw [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hPs2_ne))
      rw [(hpd_ev_eq 1 w).mp hwY] at hder; exact hne0 hder.symm
    · -- Vertical tangent at P₁: by hno_cusp, P₁.ordForm (diff s₂) = 0, apply hfac_fin_gen to (s₂, s₁, sw g_L)!
      have hd2 : P₁.ordForm (diff L' s₂) = 0 := (hno_cusp P₁ hP1_nD).resolve_left hd1
      let sw : MvPolynomial (Fin 2) L' →ₐ[L'] MvPolynomial (Fin 2) L' := aeval ![X 1, X 0]
      let g_sw : MvPolynomial (Fin 2) L' := C (g_L.coeff (Finsupp.single (0 : Fin 2) n))⁻¹ * sw g_L
      have hsw_tot : ∀ s ∈ g_sw.support, s 0 + s 1 ≤ n := by
        intro s hs
        rw [MvPolynomial.mem_support_iff] at hs
        have hnz : g_L.coeff (Finsupp.equivFunOnFinite.symm (fun i => s (Equiv.swap 0 1 i))) ≠ 0 := fun h0 => by
          apply hs; rw [coeff_C_mul, coeff_swap_mv, h0, mul_zero]
        have := hg_tot _ (MvPolynomial.mem_support_iff.mpr hnz)
        simpa [add_comm] using this
      have hsw_lead : g_sw.coeff (Finsupp.single (1 : Fin 2) n) = 1 := by
        have hcoeff_sw : (sw g_L).coeff (Finsupp.single (1 : Fin 2) n) = g_L.coeff (Finsupp.single (0 : Fin 2) n) := by
          dsimp only [sw]; rw [coeff_swap_mv]; congr 1
          apply Finsupp.ext; intro i; fin_cases i <;> simp
        rw [show g_sw = C (g_L.coeff (Finsupp.single (0 : Fin 2) n))⁻¹ * sw g_L from rfl,
          coeff_C_mul, hcoeff_sw, inv_mul_cancel₀ hinf_facts.1]
      have hsw_ev : aeval ![s₂, s₁] g_sw = 0 := by
        have hcomp : (aeval ![s₂, s₁]).comp sw = aeval ![s₁, s₂] := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [sw]
        rw [show aeval ![s₂, s₁] g_sw = algebraMap L' E_L (g_L.coeff (Finsupp.single 0 n))⁻¹ *
          ((aeval ![s₂, s₁]).comp sw g_L) by simp [g_sw, map_mul], hcomp, hg_ev, mul_zero]
      have hbir_sw : L'⟮s₂, s₁⟯ = ⊤ := by rwa [Set.pair_comm]
      have hfac2 := hfac_fin_gen s₂ s₁ g_sw hp2 hp1 hbir_sw hsw_tot hsw_lead hsw_ev w.2
      let S2 := (div L' (s₂ - algebraMap L' E_L w.2))⁺.support
      have hP1S2 : P₁ ∈ S2 := by
        change P₁ ∈ (div L' (s₂ - algebraMap L' E_L w.2))⁺.support
        rw [← hP1_s2]; exact hmem_pos2_of_val P₁ hP1_nD
      rw [← Finset.mul_prod_erase S2 _ hP1S2,
        show (P₁.ord (s₂ - algebraMap L' E_L w.2)).toNat = 1 by
          rw [← hP1_s2]; have := hord_s2_eq P₁ hP1_nD; omega, pow_one, hP1_s1] at hfac2
      have hder := congrArg (fun p : Polynomial L' => p.derivative.eval w.1) hfac2
      have hdlhs : ((mvToPolyX1 g_sw).map (Polynomial.evalRingHom w.2)).derivative.eval w.1 =
          aeval ![w.2, w.1] (pderiv 1 g_sw) := by
        rw [Polynomial.derivative_map, derivative_mvToPolyX1_clean, heval_poly_eq]
      rw [hdlhs, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.derivative_X_sub_C, Polynomial.eval_one, one_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
        ← Polynomial.coe_evalRingHom w.1, map_prod] at hder
      have hne0 : ∏ P ∈ S2.erase P₁, (Polynomial.evalRingHom w.1)
          ((Polynomial.X - Polynomial.C (P.value s₁)) ^ (P.ord (s₂ - algebraMap L' E_L w.2)).toNat) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun P hP => ?_
        have hPne : P ≠ P₁ := (Finset.mem_erase.mp hP).1
        have hPS : P ∈ S2 := (Finset.mem_erase.mp hP).2
        have hPnD : P ∉ D_L.support := hnot_DL_of_pos2 P w.2 hPS
        have hPs2 : P.value s₂ = w.2 := hval_of_mem_pos2 P w.2 hPS
        have hPs1_ne : P.value s₁ ≠ w.1 := fun h1 => hno P₁ P hPne.symm hP1_nD hPnD hP1_s1 hP1_s2 h1 hPs2
        rw [map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hPs1_ne))
      have hpd_sw : ∀ p : MvPolynomial (Fin 2) L', pderiv 1 (sw p) = sw (pderiv 0 p) := by
        intro p; induction p using MvPolynomial.induction_on with
        | C c => simp [sw]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p k hp =>
          rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
            smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
          fin_cases k <;> simp [sw, pderiv_X_self, pderiv_X_of_ne]
      have hpd_sw_zero : aeval ![w.2, w.1] (pderiv 1 g_sw) = 0 := by
        have hcomp : (aeval ![w.2, w.1]).comp sw = aeval ![w.1, w.2] := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [sw]
        rw [show pderiv 1 g_sw = C (g_L.coeff (Finsupp.single 0 n))⁻¹ * sw (pderiv 0 g_L) by
          simp [g_sw, Derivation.leibniz, pderiv_C, hpd_sw], map_mul, aeval_C]
        change _ * ((aeval ![w.2, w.1]).comp sw (pderiv 0 g_L)) = 0
        rw [hcomp, hwX, mul_zero]
      rw [hpd_sw_zero] at hder; exact hne0 hder.symm
  -- Step B: For every P ∉ D_L.support, P.ord (g_Y(s₁, s₂)) = P.ordForm (diff s₁) + 1_{(P.value s₁, P.value s₂) ∈ W'}!
  have hgy_ne : aeval ![s₁, s₂] (pderiv 1 g_L) ≠ 0 := by
    intro h0
    have hD_ne : D_L.support.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have := hDL_deg; rw [Finsupp.support_eq_empty.mp he, map_zero] at this; omega
    obtain ⟨Q, hQ⟩ := hD_ne
    have := hinf_facts.2 Q hQ; simp [h0] at this; have := hDL_pos Q hQ; nlinarith
  have hord_gy_fin := ord_gy_fin_aux hn4 hDL_deg hp1 hp2 hno_cusp hno_vert hno_tac hno_triple
    hbir g_L hg_lead hs1_tr hs2_tr hfin1 hgm_ev hpoly_mon_deg hreg_s1 hreg_s2 hnot_DL_of_pos
    hmem_pos_of_val hval_of_mem_pos hord_s1_eq hord_s2_eq hW_double_to_mem hW_mem_to_double hgy_ne
  -- Step C: W'.Finite, W'.ncard = n*(n-3)/2, and W'.Nonempty!
  let TW : Set (Place L' E_L) := {P | P ∉ D_L.support ∧ (P.value s₁, P.value s₂) ∈ W'}
  have hTW_sub : TW ⊆ ((div L' (aeval ![s₁, s₂] (pderiv 1 g_L)) - divForm (diff L' s₁))⁺.support : Set (Place L' E_L)) := by
    intro P ⟨hPnD, hPW⟩
    have ho := hord_gy_fin P hPnD; rw [ite_eq_left hPW] at ho
    exact Finsupp.mem_support_iff.mpr (by
      have h1 : (div L' (aeval ![s₁, s₂] (pderiv 1 g_L)) - divForm (diff L' s₁))⁺ P =
        max (P.ord (aeval ![s₁, s₂] (pderiv 1 g_L)) - P.ordForm (diff L' s₁)) 0 := by
        change max ((div L' (aeval ![s₁, s₂] (pderiv 1 g_L)) - divForm (diff L' s₁)) P) 0 = _
        rw [Finsupp.sub_apply, Curve.div_apply, divForm_apply]
      omega)
  have hTW_fin : TW.Finite := Finset.finite_toSet _ |>.subset hTW_sub
  let π : Place L' E_L → L' × L' := fun P => (P.value s₁, P.value s₂)
  have hW_eq_img : W' = π '' TW := by
    ext w; constructor
    · intro hw
      obtain ⟨P₁, _, _, hP1, _, ha1, ha2, _, _⟩ := hW_mem_to_double w hw
      exact ⟨P₁, ⟨hP1, by simpa [π, ha1, ha2] using hw⟩, Prod.ext ha1 ha2⟩
    · rintro ⟨P, ⟨_, hPW⟩, rfl⟩; exact hPW
  have hW_fin : W'.Finite := hW_eq_img ▸ hTW_fin.image π
  have hTW_card_eq : TW.ncard = 2 * W'.ncard := by
    let TWf := hTW_fin.toFinset
    let Wf := hW_fin.toFinset
    have hcard_fib : ∀ w ∈ Wf, (TWf.filter fun P => π P = w).card = 2 := by
      intro w hw
      have hw' : w ∈ W' := hW_fin.mem_toFinset.mp hw
      obtain ⟨P₁, P₂, hne, hP1, hP2, ha1, ha2, hb1, hb2⟩ := hW_mem_to_double w hw'
      have heq_f : TWf.filter (fun P => π P = w) = {P₁, P₂} := by
        ext P; dsimp only [TWf]; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, TW, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hPnD, _⟩, hπ⟩
          have h1 : P.value s₁ = w.1 := congrArg Prod.fst hπ
          have h2 : P.value s₂ = w.2 := congrArg Prod.snd hπ
          by_contra hnb; push Not at hnb
          exact hno_triple P₁ P₂ P hne hnb.1.symm hnb.2.symm hP1 hP2 hPnD
            ⟨ha1.trans hb1.symm, ha2.trans hb2.symm, ha1.trans h1.symm, ha2.trans h2.symm⟩
        · rintro (rfl | rfl)
          · exact ⟨⟨hP1, by simpa [ha1, ha2] using hw'⟩, Prod.ext ha1 ha2⟩
          · exact ⟨⟨hP2, by simpa [hb1, hb2] using hw'⟩, Prod.ext hb1 hb2⟩
      rw [heq_f, Finset.card_pair hne]
    have hpart : TWf.card = ∑ w ∈ Wf, (TWf.filter fun P => π P = w).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := π) fun P hP =>
        hW_fin.mem_toFinset.mpr ((hTW_fin.mem_toFinset.mp hP).2)]
    rw [Set.ncard_eq_toFinset_card TW hTW_fin, Set.ncard_eq_toFinset_card W' hW_fin, hpart,
      Finset.sum_congr rfl hcard_fib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdeg_zero : (div L' (aeval ![s₁, s₂] (pderiv 1 g_L)) - divForm (diff L' s₁)).deg = 0 := by
    rw [map_sub, Curve.deg_div, Curve.deg_divForm hs1_tr.diff_ne_zero, hgenL]; norm_num
  have hsum_split : (div L' (aeval ![s₁, s₂] (pderiv 1 g_L)) - divForm (diff L' s₁)).deg =
      -(n - 3 : ℤ) * (n : ℤ) + (TW.ncard : ℤ) := by
    let D := div L' (aeval ![s₁, s₂] (pderiv 1 g_L)) - divForm (diff L' s₁)
    let U : Finset (Place L' E_L) := D_L.support ∪ hTW_fin.toFinset
    have hsub_supp : D.support ⊆ U := by
      intro P hP
      by_cases hPD : P ∈ D_L.support
      · exact Finset.mem_union_left _ hPD
      · apply Finset.mem_union_right
        rw [Set.Finite.mem_toFinset]; refine ⟨hPD, ?_⟩
        have hne : D P ≠ 0 := Finsupp.mem_support_iff.mp hP
        have ho := hord_gy_fin P hPD
        have hDP : D P = P.ord (aeval ![s₁, s₂] (pderiv 1 g_L)) - P.ordForm (diff L' s₁) := by
          simp [D, Curve.div_apply, divForm_apply]
        by_contra hnot; rw [ite_eq_right hnot] at ho; omega
    have hsum_U : D.deg = ∑ P ∈ U, D P := by
      change D.support.sum (fun P => D P • (P.deg : ℤ)) = ∑ P ∈ U, D P
      rw [show D.support.sum (fun P => D P • (P.deg : ℤ)) = ∑ P ∈ D.support, D P from
          Finset.sum_congr rfl fun P _ => by rw [P.deg_eq_one]; simp]
      exact Finset.sum_subset hsub_supp fun P _ hPn => Finsupp.notMem_support_iff.mp hPn
    have hdisj : Disjoint D_L.support hTW_fin.toFinset :=
      Finset.disjoint_left.mpr fun P hPD hPT => (hTW_fin.mem_toFinset.mp hPT).1 hPD
    rw [hsum_U, Finset.sum_union hdisj]
    have h1 : ∑ Q ∈ D_L.support, D Q = -(n - 3 : ℤ) * (n : ℤ) := by
      have hterm : ∀ Q ∈ D_L.support, D Q = -(n - 3 : ℤ) * D_L Q := fun Q hQ => by
        have hgy_Q := hinf_facts.2 Q hQ
        have hds1_Q : Q.ordForm (diff L' s₁) = -D_L Q - 1 := by
          have ho1 := hDL_ord1 Q hQ; have hpos := hDL_pos Q hQ
          rw [Q.ordForm_diff_of_ord_ne_zero (by omega : Q.ord s₁ ≠ 0), ho1]
        have hDQ : D Q = Q.ord (aeval ![s₁, s₂] (pderiv 1 g_L)) - Q.ordForm (diff L' s₁) := by
          simp [D, Curve.div_apply, divForm_apply]
        rw [hDQ, hgy_Q, hds1_Q]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        show (∑ P ∈ D_L.support, D_L P) = D_L.deg by
          change (∑ P ∈ D_L.support, D_L P) = D_L.support.sum (fun P => D_L P • (P.deg : ℤ))
          exact Finset.sum_congr rfl fun P _ => by rw [P.deg_eq_one]; simp, hDL_deg]
    have h2 : ∑ P ∈ hTW_fin.toFinset, D P = (TW.ncard : ℤ) := by
      have hterm : ∀ P ∈ hTW_fin.toFinset, D P = 1 := fun P hP => by
        have ⟨hPnD, hPW⟩ := hTW_fin.mem_toFinset.mp hP
        have ho := hord_gy_fin P hPnD; rw [ite_eq_left hPW] at ho
        have hDP : D P = P.ord (aeval ![s₁, s₂] (pderiv 1 g_L)) - P.ordForm (diff L' s₁) := by
          simp [D, Curve.div_apply, divForm_apply]
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
        Set.ncard_eq_toFinset_card TW hTW_fin]
    rw [h1, h2]
  have h2W : 2 * W'.ncard = n * (n - 3) := by
    have hz : -(n - 3 : ℤ) * (n : ℤ) + (2 * W'.ncard : ℕ) = 0 := by
      have := hdeg_zero.symm.trans hsum_split
      rw [hTW_card_eq] at this; exact_mod_cast this.symm
    have hcast : ((2 * W'.ncard : ℕ) : ℤ) = ((n * (n - 3) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 3 ≤ n)]; linarith
    exact_mod_cast hcast
  have hW_card : W'.ncard = n * (n - 3) / 2 := by omega
  have hW_ne : W'.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he, Set.ncard_empty] at hW_card
    have : 4 ≤ n * (n - 3) := by nlinarith
    omega
  -- Step D: Hessian g_XX(w) * g_YY(w) - g_XY(w)^2 ≠ 0 at every w ∈ W'!
  have hHess := hess_ne_zero_aux hno_vert hno_tac hno_triple g_L hg_ev hs1_tr hreg_s2
    hnot_DL_of_pos hmem_pos_of_val hval_of_mem_pos hord_s1_eq hfac_fin heval_poly_eq hW_mem_to_double
  exact ⟨hW_fin, hW_ne, hW_card, hW_mem_to_double, hW_double_to_mem, hHess⟩

end Conjectures.CenterManuscripts.NodeAlg
