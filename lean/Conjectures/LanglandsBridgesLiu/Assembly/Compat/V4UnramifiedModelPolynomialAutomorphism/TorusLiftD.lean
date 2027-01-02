-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.TorusLiftD.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 adc90dc140ae0e10e0bc092b192011da188038e0e7639069cb4fc21c366ad42e.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.TorusLiftC
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.ConstFieldBridge
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.RationalDenseB

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- If `GmemOfIdeal πL J' l x` holds for every `l ≥ 1` and `unitEqs OL m ≤ J'`, then `eval (matPtL x) q = 0`
for every `q ∈ J'`. -/
lemma eval_zero_of_forall_gmem
    {OL : Type} [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [IsAdicComplete (maximalIdeal OL) OL]
    {m : ℕ} {πL : OL} (hπL : Irreducible πL)
    (J' : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL))
    (x : (Matrix (Fin m) (Fin m) OL)ˣ)
    (hall : ∀ l : ℕ, 1 ≤ l → GmemOfIdeal πL J' l x) :
    ∀ q ∈ J', eval (matPtL x) q = 0 := fun q hq => by
  apply dvr_eq_zero_of_forall_pow_dvd hπL
  intro l
  by_cases hl : l = 0
  · subst hl; simp
  obtain ⟨xH, hxH, hcong⟩ := hall l (Nat.one_le_iff_ne_zero.mpr hl)
  have hinv_cong : MatCong (πL ^ l) xH.inv x.inv :=
    MatCong.inv_unit hcong
  have hpt_dvd : ∀ z : Bool × Fin m × Fin m, πL ^ l ∣ matPtL x z - matPtL xH z := fun ⟨bl, i, j⟩ => by
    cases bl
    · exact dvd_neg.mp (by rw [neg_sub]; exact hinv_cong i j)
    · exact dvd_neg.mp (by rw [neg_sub]; exact hcong i j)
  have h := mv_eval_sub_dvd q (matPtL xH) (matPtL x) (πL ^ l) hpt_dvd
  rwa [hxH q hq, sub_zero] at h

/-- Lift a single `kd`-point `y₀ ∈ R₂(k)` smoothly (when `D_k(y₀) ≠ 0` and `det jac_{cols}(g_k)(y₀) ≠ 0`)
to an `OL`-unit `yH` satisfying `∀ q ∈ J', eval (matPtL yH) q = 0` and reducing to `y₀`. -/
lemma lift_smooth_kd_point
    {kd OL k : Type} [Field kd] [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [IsAdicComplete (maximalIdeal OL) OL] [Field k]
    {m c : ℕ} {πL : OL} (hπL : Irreducible πL)
    (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (ι_kd_OL : kd →+* OL) (ι_kd_k : kd →+* k)
    (hcomm : ∀ z : kd, red (ι_kd_OL z) = ι_kd_k z)
    (J' : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL))
    (hJ'_tf : ∀ q, C πL * q ∈ J' → q ∈ J')
    (hunit_J : ∀ (x : Bool × Fin m × Fin m → OL), (∀ q ∈ J', eval x q = 0) →
      ∃ u : (Matrix (Fin m) (Fin m) OL)ˣ, matPtL u = x)
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_kd : Fin c → MvPolynomial (Bool × Fin m × Fin m) kd)
    (D_kd : MvPolynomial (Bool × Fin m × Fin m) kd)
    (hg_mem : ∀ i, MvPolynomial.map ι_kd_OL (g_kd i) ∈ J')
    (hD_span : ∀ h ∈ J', ∃ (M : ℕ) (a : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL)
      (r : MvPolynomial (Bool × Fin m × Fin m) OL),
      (MvPolynomial.map ι_kd_OL D_kd) ^ M * h - ∑ i : Fin c, a i * MvPolynomial.map ι_kd_OL (g_kd i) = C πL * r)
    (y₀ : (Matrix (Fin m) (Fin m) kd)ˣ)
    (hy₀_zero : ∀ i, eval (matPtL y₀) (g_kd i) = 0)
    (hD_ne : eval (matPtL y₀) D_kd ≠ 0)
    (hjac_ne : eval (matPtL y₀) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_kd i)).det ≠ 0) :
    ∃ yH : (Matrix (Fin m) (Fin m) OL)ˣ,
      (∀ q ∈ J', eval (matPtL yH) q = 0) ∧
      ∀ i j, red (yH.val i j) = ι_kd_k (y₀.val i j) := by
  let x₀ : (Matrix (Fin m) (Fin m) OL)ˣ := Units.map (ι_kd_OL.mapMatrix.toMonoidHom) y₀
  have hpt : matPtL x₀ = ι_kd_OL ∘ matPtL y₀ := by
    funext ⟨bl, i, j⟩; cases bl <;> simp [matPtL, x₀, RingHom.mapMatrix_apply, Matrix.map_apply]
  have hev_map : ∀ p : MvPolynomial (Bool × Fin m × Fin m) kd,
      eval (matPtL x₀) (MvPolynomial.map ι_kd_OL p) = ι_kd_OL (eval (matPtL y₀) p) := fun p => by
    rw [hpt, eval_map]
    exact (by simpa [eval₂_id] using (MvPolynomial.hom_eval₂ p (RingHom.id kd) ι_kd_OL (matPtL y₀)).symm :
      eval₂ ι_kd_OL (fun i => ι_kd_OL (matPtL y₀ i)) p = _)
  have hred_inj : Function.Injective ι_kd_k := RingHom.injective ι_kd_k
  obtain ⟨yH, hyH_J, hyH_cong, _⟩ := lift_smooth_point hπL red hred_ker J' hJ'_tf hunit_J cols
    (fun i => MvPolynomial.map ι_kd_OL (g_kd i)) hg_mem (MvPolynomial.map ι_kd_OL D_kd) hD_span x₀
    (fun i => by rw [hev_map, hy₀_zero i, map_zero]; exact dvd_zero _)
    (fun hdvd => hD_ne (hred_inj (by
      rw [map_zero, ← hcomm, ← hev_map]; exact (hred_ker _).mpr hdvd)))
    (fun hdvd => hjac_ne (hred_inj (by
      rw [map_zero, ← hcomm]
      have hm : (Matrix.of fun i j : Fin c =>
          eval (matPtL x₀) (pderiv (cols j) (MvPolynomial.map ι_kd_OL (g_kd i)))) =
          (eval (matPtL x₀)).mapMatrix (Matrix.of fun i j : Fin c =>
            pderiv (cols j) (MvPolynomial.map ι_kd_OL (g_kd i))) := rfl
      have h1 : (Matrix.of fun i j : Fin c =>
          eval (matPtL x₀) (pderiv (cols j) (MvPolynomial.map ι_kd_OL (g_kd i)))).det =
          ι_kd_OL (eval (matPtL y₀) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_kd i)).det) := by
        have hm1 : (Matrix.of fun i j : Fin c =>
            eval (matPtL x₀) (pderiv (cols j) (MvPolynomial.map ι_kd_OL (g_kd i)))) =
            ι_kd_OL.mapMatrix (Matrix.of fun i j : Fin c =>
              eval (matPtL y₀) (pderiv (cols j) (g_kd i))) := by
          ext i j
          change eval (matPtL x₀) (pderiv (cols j) (MvPolynomial.map ι_kd_OL (g_kd i))) =
            ι_kd_OL (eval (matPtL y₀) (pderiv (cols j) (g_kd i)))
          rw [MvPolynomial.pderiv_map, hev_map]
        rw [hm1, ← RingHom.map_det]
        congr 1
        exact (RingHom.map_det (eval (matPtL y₀))
          (Matrix.of fun i j : Fin c => pderiv (cols j) (g_kd i))).symm
      rw [← h1]; exact (hred_ker _).mpr hdvd)))
  refine ⟨yH, hyH_J, fun i j => ?_⟩
  have h0 : red (yH.val i j - x₀.val i j) = 0 := (hred_ker _).mpr (hyH_cong i j)
  rw [map_sub, sub_eq_zero] at h0
  rw [h0]
  exact hcomm (y₀.val i j)

/-- Helper: given a finite subset `S_k ⊆ k` and `d_min > 0`, pick `d > 0` with `d_min ∣ d`
such that `∀ z ∈ S_k, z ^ (p ^ (t * d)) = z`. -/
lemma exists_d_covering_finset (p t d_min : ℕ) [Fact p.Prime] (ht : 0 < t) (hd : 0 < d_min)
    {κ k : Type} [Field κ] [CharP κ p] [Field k] [Algebra κ k] [CharP k p]
    (hκ_card : Nat.card κ = p ^ t) (S_k : Finset k)
    (halg : ∀ z ∈ S_k, IsAlgebraic κ z) :
    ∃ d : ℕ, 0 < d ∧ d_min ∣ d ∧ ∀ z ∈ S_k, z ^ (p ^ (t * d)) = z := by
  have hκ_fin : Finite κ := Nat.finite_of_card_ne_zero (by rw [hκ_card]; exact pow_ne_zero t (Fact.out : p.Prime).ne_zero)
  obtain ⟨d, hd_pos, hd_dvd, hpow⟩ := exists_mult_d_pow_eqA hκ_fin d_min hd S_k halg
  exact ⟨d, hd_pos, hd_dvd, fun z hz => by
    have := hpow z hz; rwa [hκ_card, ← pow_mul] at this⟩

/-- Lift a finite cyclic torus `𝒯_N = {torUnit w₂ (ζ^g) | g : Fin r₂ → ZMod N}` into `G₂(OL)`
using `exists_smooth_bridge`, `lift_smooth_kd_point`, `tangent_lift_pair`, and `maschke_lift_hom`. -/
theorem lift_finite_torus_into_group
    {E L kd k : Type} [Field E] [Field L] [Field kd] [Field k] [IsAlgClosed k]
    {OL : Type} [CommRing OL] [IsDomain OL] [IsDiscreteValuationRing OL]
    [IsAdicComplete (maximalIdeal OL) OL]
    (i_OL_L : OL →+* L) (i_L_E : L →+* E)
    (hi_OL_L : Function.Injective i_OL_L) (hi_L_E : Function.Injective i_L_E)
    {πL : OL} (hπL : Irreducible πL)
    (red : OL →+* k) (hred_ker : ∀ x : OL, red x = 0 ↔ πL ∣ x)
    (ι_kd_OL : kd →+* OL) (ι_kd_k : kd →+* k)
    (hcomm : ∀ z : kd, red (ι_kd_OL z) = ι_kd_k z)
    (hred_surj : ∀ z : OL, ∃ c : kd, red z = ι_kd_k c)
    {m r₂ c N : ℕ} (hN : 0 < N) (hNu : IsUnit (N : OL))
    (G₂ : Subgroup (Matrix (Fin m) (Fin m) E)ˣ)
    (J' : Ideal (MvPolynomial (Bool × Fin m × Fin m) OL))
    (hJ'_iff : ∀ q : MvPolynomial (Bool × Fin m × Fin m) OL,
      q ∈ J' ↔ ∀ g ∈ G₂, eval₂ (i_L_E.comp i_OL_L) (matPtL g) q = 0)
    (hG₂_cut : ∀ g : (Matrix (Fin m) (Fin m) E)ˣ,
      g ∈ G₂ ↔ ∀ q ∈ J', eval₂ (i_L_E.comp i_OL_L) (matPtL g) q = 0)
    (hJ'_tf : ∀ q, C πL * q ∈ J' → q ∈ J')
    (hunit_mem : ∀ q ∈ unitEqs OL m, q ∈ J')
    (fiber : Ideal (MvPolynomial (Bool × Fin m × Fin m) k)) [fiber.IsPrime]
    (hfiber : fiber = Ideal.map (MvPolynomial.map red) J')
    (R₂ : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
    (hR₂_cut : ∀ g : (Matrix (Fin m) (Fin m) k)ˣ, g ∈ R₂ ↔ ∀ q ∈ fiber, eval (matPtL g) q = 0)
    (cols : Fin c ↪ Bool × Fin m × Fin m)
    (g_kd : Fin c → MvPolynomial (Bool × Fin m × Fin m) kd)
    (D_kd : MvPolynomial (Bool × Fin m × Fin m) kd)
    (hg_mem_J : ∀ i, MvPolynomial.map ι_kd_OL (g_kd i) ∈ J')
    (hD_span_k : ∀ h ∈ fiber, ∃ M : ℕ,
      (MvPolynomial.map ι_kd_k D_kd) ^ M * h ∈
        Ideal.span (Set.range fun i => MvPolynomial.map ι_kd_k (g_kd i)))
    (hD_not : MvPolynomial.map ι_kd_k D_kd ∉ fiber)
    (hjac_not : (Matrix.of fun i j : Fin c => pderiv (cols j) (MvPolynomial.map ι_kd_k (g_kd i))).det ∉ fiber)
    (w₂ : Fin m → Fin r₂ → ℤ)
    (ζ : kdˣ) (hζ_pow : ζ ^ N = 1)
    (hT_in_R₂ : ∀ g : Fin r₂ → ZMod N,
      torUnit w₂ (fun a => (Units.map ι_kd_k.toMonoidHom ζ) ^ (g a).val) ∈ R₂)
    (hw₀_exists : ∀ g : Fin r₂ → ZMod N, ∃ w₀ : (Matrix (Fin m) (Fin m) kd)ˣ,
      (∀ i, eval (matPtL w₀) (g_kd i) = 0) ∧
      eval (matPtL w₀) D_kd ≠ 0 ∧
      eval (matPtL w₀) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_kd i)).det ≠ 0 ∧
      (∀ i, eval (matPtL (w₀ * torUnit w₂ (fun a => ζ ^ (g a).val))) (g_kd i) = 0) ∧
      eval (matPtL (w₀ * torUnit w₂ (fun a => ζ ^ (g a).val))) D_kd ≠ 0 ∧
      eval (matPtL (w₀ * torUnit w₂ (fun a => ζ ^ (g a).val)))
        (Matrix.of fun i j : Fin c => pderiv (cols j) (g_kd i)).det ≠ 0) :
    let ζ_OL : OLˣ := Units.map ι_kd_OL.toMonoidHom ζ
    let ζ_k : kˣ := Units.map ι_kd_k.toMonoidHom ζ
    ∃ ρ : Multiplicative (Fin r₂ → ZMod N) →* (Matrix (Fin m) (Fin m) OL)ˣ,
      (∀ g, Units.map ((i_L_E.comp i_OL_L).mapMatrix.toMonoidHom) (ρ g) ∈ G₂) ∧
      (∀ g : Fin r₂ → ZMod N, ∀ i j,
        red ((ρ (Multiplicative.ofAdd g)).val i j) =
          (torUnit w₂ (fun a => ζ_k ^ (g a).val)).val i j) := by
  classical
  intro ζ_OL ζ_k
  haveI : NeZero N := ⟨hN.ne'⟩
  let inclL := i_L_E.comp i_OL_L
  have hinj : Function.Injective inclL := hi_L_E.comp hi_OL_L
  have hunit_J := hunit_of_ideal_van i_OL_L i_L_E hi_OL_L hi_L_E J' hunit_mem
  have hD_span := lift_slice_mod_pi red hred_ker ι_kd_OL ι_kd_k hcomm hred_surj J' fiber hfiber
    g_kd D_kd hD_span_k
  obtain ⟨hG_one, hG_mul, hG_inv, hG_mod⟩ :=
    gmem_group_props i_OL_L i_L_E hi_OL_L hi_L_E πL G₂ J' hG₂_cut
  have h1_J : ∀ q ∈ J', eval (matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) q = 0 := fun q hq => by
    have h0 := (hJ'_iff q).mp hq 1 G₂.one_mem
    have hpt : inclL ∘ matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ) = matPtL 1 := by
      funext ⟨bl, i, j⟩; cases bl <;> simp [matPtL, Matrix.one_apply, apply_ite inclL]
    have h1 := MvPolynomial.hom_eval₂ q (RingHom.id OL) inclL (matPtL 1)
    rw [RingHom.comp_id, show (fun i => inclL (matPtL 1 i)) = matPtL 1 from hpt] at h1
    exact (map_eq_zero_iff inclL hinj).mp (h1.trans h0)
  -- Pick `w₀_0` for `g = 0` to verify `tangent_lift_pair` at `1`!
  obtain ⟨w₀_0, hw0_g, hw0_D, hw0_j, _, _, _⟩ := hw₀_exists 0
  obtain ⟨zH, hzH_J, hzH_red⟩ := lift_smooth_kd_point hπL red hred_ker ι_kd_OL ι_kd_k hcomm J' hJ'_tf
    hunit_J cols g_kd D_kd hg_mem_J hD_span w₀_0 hw0_g hw0_D hw0_j
  have hzH_G : Units.map (inclL.mapMatrix.toMonoidHom) zH ∈ G₂ :=
    (hG₂_cut _).mpr fun q hq => by
      have hpt : inclL ∘ matPtL zH = matPtL (Units.map (inclL.mapMatrix.toMonoidHom) zH) := by
        funext ⟨bl, i, j⟩; cases bl <;> simp [matPtL, RingHom.mapMatrix_apply, Matrix.map_apply]
      have h := MvPolynomial.hom_eval₂ q (RingHom.id OL) inclL (matPtL zH)
      rw [RingHom.comp_id, show (fun i => inclL (matPtL zH i)) = _ from hpt,
        show eval₂ (RingHom.id OL) (matPtL zH) q = eval (matPtL zH) q from rfl, hzH_J q hq, map_zero] at h
      exact h.symm
  -- Lift `1` via `leftMulPoly zH` gives a smooth slice of `J'` at `1`!
  -- Actually `leftMulPoly zH` preserves `J'`, and we have `hD_span` for `leftMulPoly zH D_kd`!
  let g₁ : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL :=
    fun i => leftMulPoly zH (MvPolynomial.map ι_kd_OL (g_kd i))
  let D₁ : MvPolynomial (Bool × Fin m × Fin m) OL := leftMulPoly zH (MvPolynomial.map ι_kd_OL D_kd)
  have hlt_J : ∀ q ∈ J', leftMulPoly zH q ∈ J' := fun q hq =>
    (hJ'_iff _).mpr fun g hg => by
      rw [eval₂_leftMulPoly inclL zH g q]
      exact (hJ'_iff q).mp hq _ (G₂.mul_mem hzH_G hg)
  have hlt_inv_J : ∀ q ∈ J', leftMulPoly zH⁻¹ q ∈ J' := fun q hq =>
    (hJ'_iff _).mpr fun g hg => by
      rw [eval₂_leftMulPoly inclL zH⁻¹ g q]
      have : Units.map (inclL.mapMatrix.toMonoidHom) zH⁻¹ =
          (Units.map (inclL.mapMatrix.toMonoidHom) zH)⁻¹ := map_inv _ _
      rw [this]
      exact (hJ'_iff q).mp hq _ (G₂.mul_mem (G₂.inv_mem hzH_G) hg)
  have hg₁_mem : ∀ i, g₁ i ∈ J' := fun i => hlt_J _ (hg_mem_J i)
  have hcomp_id : ∀ q : MvPolynomial (Bool × Fin m × Fin m) OL,
      leftMulPoly zH (leftMulPoly zH⁻¹ q) = q := fun q => by
    rw [leftMulPoly_comp, inv_mul_cancel]
    induction q using MvPolynomial.induction_on with
    | C r => simp [leftMulPoly]
    | add a b ha hb => rw [map_add, ha, hb]
    | mul_X a z ha =>
      rw [map_mul, ha]; congr 1
      rcases z with ⟨bl, i, j⟩; cases bl <;> simp [leftMulPoly, Matrix.one_apply]
  have hD₁_span : ∀ h ∈ J', ∃ (M : ℕ) (a : Fin c → MvPolynomial (Bool × Fin m × Fin m) OL)
      (r : MvPolynomial (Bool × Fin m × Fin m) OL),
      D₁ ^ M * h - ∑ i : Fin c, a i * g₁ i = C πL * r := fun h hh => by
    obtain ⟨M, a, r, hr⟩ := hD_span (leftMulPoly zH⁻¹ h) (hlt_inv_J h hh)
    have hmap := congrArg (leftMulPoly zH) hr
    rw [map_sub, map_mul, map_pow, hcomp_id, map_sum, map_mul, show leftMulPoly zH (C πL) = C πL from aeval_C _ _] at hmap
    refine ⟨M, fun i => leftMulPoly zH (a i), leftMulPoly zH r, ?_⟩
    simpa [D₁, g₁, map_mul] using hmap
  have hD₁_res : ¬ πL ∣ eval (matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) D₁ := by
    have hev : eval (matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) D₁ =
        eval (matPtL zH) (MvPolynomial.map ι_kd_OL D_kd) := by
      have h := eval₂_leftMulPoly (RingHom.id OL) zH 1 (MvPolynomial.map ι_kd_OL D_kd)
      simpa [D₁, eval₂_id, Units.map_id] using h
    rw [hev]; intro hdvd
    have h0 : red (eval (matPtL zH) (MvPolynomial.map ι_kd_OL D_kd)) = 0 := (hred_ker _).mpr hdvd
    have hred_eq : red (eval (matPtL zH) (MvPolynomial.map ι_kd_OL D_kd)) =
        ι_kd_k (eval (matPtL w₀_0) D_kd) := by
      have h1 := MvPolynomial.hom_eval₂ (MvPolynomial.map ι_kd_OL D_kd) (RingHom.id OL) red (matPtL zH)
      rw [RingHom.comp_id] at h1
      change red (eval₂ (RingHom.id OL) (matPtL zH) (MvPolynomial.map ι_kd_OL D_kd)) = _
      rw [h1, eval₂_map]
      have hcomp : red.comp ι_kd_OL = ι_kd_k := RingHom.ext hcomm
      rw [hcomp]
      have hpt : red ∘ matPtL zH = ι_kd_k ∘ matPtL w₀_0 := by
        have hval : red.mapMatrix zH.val = ι_kd_k.mapMatrix w₀_0.val := by
          ext u v; exact hzH_red u v
        have hinv : red.mapMatrix zH.inv = ι_kd_k.mapMatrix w₀_0.inv := by
          have hmul1 : red.mapMatrix zH.inv * ι_kd_k.mapMatrix w₀_0.val = 1 := by
            rw [← hval, ← map_mul, show zH.inv * zH.val = 1 from zH.inv_mul, map_one]
          have h2 := congrArg (· * ι_kd_k.mapMatrix w₀_0.inv) hmul1
          rw [Matrix.mul_assoc, ← map_mul, show w₀_0.val * w₀_0.inv = 1 from w₀_0.mul_inv, map_one, Matrix.mul_one, Matrix.one_mul] at h2
          exact h2
        funext ⟨bl, i, j⟩
        cases bl
        · exact congrArg (fun M : Matrix (Fin m) (Fin m) k => M i j) hinv
        · exact hzH_red i j
      exact (MvPolynomial.hom_eval₂ D_kd (RingHom.id kd) ι_kd_k (matPtL w₀_0)) |> fun h => by
        rw [RingHom.comp_id] at h
        rw [show (fun i => red (matPtL zH i)) = fun i => ι_kd_k (matPtL w₀_0 i) from hpt]
        exact h.symm
    exact hw0_D (ι_kd_k.injective (by rwa [map_zero, ← hred_eq]))
  -- Extract a `c × c` invertible Jacobian submatrix of `g₁` at `1` mod `πL`!
  let z_k : (Matrix (Fin m) (Fin m) k)ˣ := Units.map (red.mapMatrix.toMonoidHom) zH
  let g_k : Fin c → MvPolynomial (Bool × Fin m × Fin m) k := fun i => MvPolynomial.map ι_kd_k (g_kd i)
  have hzk_eq : z_k = Units.map (ι_kd_k.mapMatrix.toMonoidHom) w₀_0 :=
    Units.ext (Matrix.ext fun i j => hzH_red i j)
  have hdet_k : eval (matPt z_k) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det ≠ 0 := by
    rw [hzk_eq]
    have hpt : matPt (Units.map (ι_kd_k.mapMatrix.toMonoidHom) w₀_0) = ι_kd_k ∘ matPtL w₀_0 := by
      funext ⟨bl, i, j⟩; cases bl <;> simp [matPt, matPtL, RingHom.mapMatrix_apply, Matrix.map_apply]
    have h1 : eval (matPt (Units.map (ι_kd_k.mapMatrix.toMonoidHom) w₀_0))
        (Matrix.of fun i j : Fin c => pderiv (cols j) (g_k i)).det =
        ι_kd_k (eval (matPtL w₀_0) (Matrix.of fun i j : Fin c => pderiv (cols j) (g_kd i)).det) := by
      rw [RingHom.map_det, RingHom.map_det, RingHom.map_det]
      congr 1; ext i j
      change eval _ (pderiv (cols j) (MvPolynomial.map ι_kd_k (g_kd i))) =
        ι_kd_k (eval (matPtL w₀_0) (pderiv (cols j) (g_kd i)))
      rw [MvPolynomial.pderiv_map, hpt, eval_map]
      exact (MvPolynomial.hom_eval₂ _ (RingHom.id kd) ι_kd_k (matPtL w₀_0)).symm
    rw [h1]; exact fun h0 => hw0_j (ι_kd_k.injective (by rwa [map_zero]))
  have hli_k : LinearIndependent k (fun i : Fin c => fun z : Bool × Fin m × Fin m =>
      eval (matPt 1) (pderiv z (leftMulPoly z_k (g_k i)))) :=
    leftMulPoly_full_row_rank z_k g_k cols hdet_k
  obtain ⟨c₁, sel, piv, hpiv_det, hspan_row⟩ :=
    extract_row_basis (fun i : Fin c => fun z : Bool × Fin m × Fin m =>
      eval (matPt 1) (pderiv z (leftMulPoly z_k (g_k i))))
  have hsel_inj : Function.Injective sel := by
    intro i j hij
    by_contra hne
    have hrow : (fun l : Fin c₁ => eval (matPt 1) (pderiv (piv l) (leftMulPoly z_k (g_k (sel i))))) =
        (fun l : Fin c₁ => eval (matPt 1) (pderiv (piv l) (leftMulPoly z_k (g_k (sel j))))) := by
      rw [hij]
    have hd0 : (Matrix.of fun a b : Fin c₁ => eval (matPt 1) (pderiv (piv b) (leftMulPoly z_k (g_k (sel a))))).det = 0 :=
      Matrix.det_zero_of_row_eq hne hrow
    exact hpiv_det.ne_zero hd0
  have hsel_surj : Function.Surjective sel := by
    intro a
    by_contra hnot
    obtain ⟨cf, hcf⟩ := hspan_row a
    let v : Fin c → k := Pi.single a 1 - ∑ i : Fin c₁, cf i • Pi.single (sel i) 1
    have hv0 : ∑ l : Fin c, v l • (fun z => eval (matPt 1) (pderiv z (leftMulPoly z_k (g_k l)))) = 0 := by
      funext z
      simp only [v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib,
        Finset.sum_mul, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_eq_single a (fun _ _ h => by rw [Pi.single_eq_of_ne h, zero_mul]) (fun h => (h (Finset.mem_univ a)).elim)]
      rw [Pi.single_eq_same, one_mul]
      rw [Finset.sum_comm]
      have hR : ∑ i : Fin c₁, ∑ l : Fin c, cf i * (Pi.single (M := fun _ => k) (sel i) 1 l) *
          eval (matPt 1) (pderiv z (leftMulPoly z_k (g_k l))) =
          ∑ i : Fin c₁, cf i * eval (matPt 1) (pderiv z (leftMulPoly z_k (g_k (sel i)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (sel i) (fun _ _ h => by rw [Pi.single_eq_of_ne h, mul_zero, zero_mul]) (fun h => (h (Finset.mem_univ _)).elim)]
        rw [Pi.single_eq_same, mul_one]
      rw [hR]
      have hc := congrFun hcf z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc
      rw [← hc, sub_self]
    have hva := (Fintype.linearIndependent_iff.mp hli_k) v hv0 a
    have hv_val : v a = 1 := by
      simp only [v, Pi.sub_apply, Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hs0 : ∑ i : Fin c₁, cf i * (Pi.single (M := fun _ => k) (sel i) 1 a) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hne : a ≠ sel i := fun h => hnot ⟨i, h.symm⟩
          rw [Pi.single_eq_of_ne hne, mul_zero]
      rw [hs0, sub_zero]
    exact one_ne_zero (hv_val.symm.trans hva)
  let e_sel : Fin c₁ ≃ Fin c := Equiv.ofBijective sel ⟨hsel_inj, hsel_surj⟩
  let cols₁ : Fin c ↪ Bool × Fin m × Fin m :=
    ⟨fun j => piv (e_sel.symm j), fun j₁ j₂ h => e_sel.symm.injective (piv.injective h)⟩
  have hjac₁_res : ¬ πL ∣ (Matrix.of fun i j : Fin c =>
      eval (matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) (pderiv (cols₁ j) (g₁ i))).det := by
    intro hdvd
    have h0 : red (Matrix.of fun i j : Fin c =>
        eval (matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) (pderiv (cols₁ j) (g₁ i))).det = 0 :=
      (hred_ker _).mpr hdvd
    have hmat_eq : red.mapMatrix (Matrix.of fun i j : Fin c =>
        eval (matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ)) (pderiv (cols₁ j) (g₁ i))) =
        (Matrix.of fun a b : Fin c₁ =>
          eval (matPt 1) (pderiv (piv b) (leftMulPoly z_k (g_k (sel a))))).reindex e_sel e_sel := by
      ext i j
      change red (eval (matPtL 1) (pderiv (cols₁ j) (leftMulPoly zH (MvPolynomial.map ι_kd_OL (g_kd i))))) =
        eval (matPt 1) (pderiv (piv (e_sel.symm j)) (leftMulPoly z_k (g_k (sel (e_sel.symm i)))))
      have hsi : sel (e_sel.symm i) = i := e_sel.apply_symm_apply i
      rw [hsi]
      have hred_g : MvPolynomial.map red (leftMulPoly zH (MvPolynomial.map ι_kd_OL (g_kd i))) =
          leftMulPoly z_k (g_k i) := by
        rw [map_leftMulPoly, MvPolynomial.map_map, show red.comp ι_kd_OL = ι_kd_k from RingHom.ext hcomm]
      have hpt1 : red ∘ matPtL (1 : (Matrix (Fin m) (Fin m) OL)ˣ) = matPt (1 : (Matrix (Fin m) (Fin m) k)ˣ) := by
        funext ⟨bl, u, v⟩; cases bl <;> simp [matPtL, matPt, Matrix.one_apply, apply_ite red]
      have h1 := MvPolynomial.hom_eval₂ (pderiv (cols₁ j) (g₁ i)) (RingHom.id OL) red (matPtL 1)
      rw [RingHom.comp_id] at h1
      rw [show eval (matPtL 1) (pderiv (cols₁ j) (g₁ i)) = eval₂ (RingHom.id OL) (matPtL 1) (pderiv (cols₁ j) (g₁ i)) from rfl,
        h1, show (fun u => red (matPtL 1 u)) = matPt 1 from hpt1, ← eval_map, ← MvPolynomial.pderiv_map, hred_g]; rfl
    rw [RingHom.map_det, hmat_eq, Matrix.det_reindex_self] at h0
    exact hpiv_det.ne_zero h0
  obtain ⟨hTang_of, hTang_to⟩ := tangent_lift_pair hπL red hred_ker J' h1_J hJ'_tf hunit_J
    cols₁ g₁ hg₁_mem D₁ hD₁_span hD₁_res hjac₁_res
  -- Define approximate hom `ρ₁ : Multiplicative (Fin r₂ → ZMod N) →* GL_m(OL)`!
  have hρ₁_ex : ∀ g : Fin r₂ → ZMod N, ∃ x : (Matrix (Fin m) (Fin m) OL)ˣ,
      (∀ q ∈ J', eval (matPtL x) q = 0) ∧
      ∀ i j, red (x.val i j) = (torUnit w₂ (fun a => ζ_k ^ (g a).val)).val i j := fun g => by
    obtain ⟨w₀, hw0_g', hw0_D', hw0_j', hwy_g', hwy_D', hwy_j'⟩ := hw₀_exists g
    obtain ⟨x₁, hx₁_J, hx₁_red⟩ := lift_smooth_kd_point hπL red hred_ker ι_kd_OL ι_kd_k hcomm J' hJ'_tf
      hunit_J cols g_kd D_kd hg_mem_J hD_span w₀ hw0_g' hw0_D' hw0_j'
    obtain ⟨x₂, hx₂_J, hx₂_red⟩ := lift_smooth_kd_point hπL red hred_ker ι_kd_OL ι_kd_k hcomm J' hJ'_tf
      hunit_J cols g_kd D_kd hg_mem_J hD_span (w₀ * torUnit w₂ (fun a => ζ ^ (g a).val)) hwy_g' hwy_D' hwy_j'
    refine ⟨x₁⁻¹ * x₂, ?_, ?_⟩
    · have htoG : ∀ x : (Matrix (Fin m) (Fin m) OL)ˣ,
          (∀ q ∈ J', eval (matPtL x) q = 0) ↔ Units.map (inclL.mapMatrix.toMonoidHom) x ∈ G₂ := fun x => by
        rw [hG₂_cut]; refine forall₂_congr fun q _ => ?_
        have hpt : inclL ∘ matPtL x = matPtL (Units.map (inclL.mapMatrix.toMonoidHom) x) := by
          funext ⟨bl, u, v⟩; cases bl <;> simp [matPtL, RingHom.mapMatrix_apply, Matrix.map_apply]
        have h1 := MvPolynomial.hom_eval₂ q (RingHom.id OL) inclL (matPtL x)
        rw [RingHom.comp_id] at h1
        rw [← map_eq_zero_iff inclL hinj]
        change inclL (eval₂ (RingHom.id OL) (matPtL x) q) = 0 ↔ _
        rw [h1, show (fun i => inclL (matPtL x i)) = _ from hpt]
      exact (htoG _).mpr (by rw [map_mul, map_inv]; exact G₂.mul_mem (G₂.inv_mem ((htoG x₁).mp hx₁_J)) ((htoG x₂).mp hx₂_J))
    · intro i j
      have h1 : red.mapMatrix x₁.val = ι_kd_k.mapMatrix w₀.val := Matrix.ext hx₁_red
      have h2 : red.mapMatrix x₂.val = ι_kd_k.mapMatrix (w₀.val * (torUnit w₂ (fun a => ζ ^ (g a).val)).val) :=
        Matrix.ext hx₂_red
      have h1inv : red.mapMatrix x₁.inv = ι_kd_k.mapMatrix w₀.inv := by
        have hm : red.mapMatrix x₁.inv * ι_kd_k.mapMatrix w₀.val = 1 := by
          rw [← h1, ← map_mul, show x₁.inv * x₁.val = 1 from x₁.inv_mul, map_one]
        have hm2 := congrArg (· * ι_kd_k.mapMatrix w₀.inv) hm
        rw [Matrix.mul_assoc, ← map_mul, show w₀.val * w₀.inv = 1 from w₀.mul_inv, map_one, Matrix.mul_one, Matrix.one_mul] at hm2
        exact hm2
      have hprod : red.mapMatrix (x₁⁻¹ * x₂).val =
          ι_kd_k.mapMatrix (torUnit w₂ (fun a => ζ ^ (g a).val)).val := by
        change red.mapMatrix (x₁.inv * x₂.val) = _
        rw [map_mul, h1inv, h2, map_mul, ← Matrix.mul_assoc, ← map_mul, show w₀.inv * w₀.val = 1 from w₀.inv_mul, map_one, Matrix.one_mul]
      have hij : red ((x₁⁻¹ * x₂).val i j) =
          ι_kd_k ((torUnit w₂ (fun a => ζ ^ (g a).val)).val i j) :=
        congrArg (fun M : Matrix (Fin m) (Fin m) k => M i j) hprod
      rw [hij]
      change ι_kd_k (Matrix.diagonal (fun u => ((∏ a : Fin r₂, (ζ ^ (g a).val) ^ w₂ u a : kdˣ) : kd)) i j) =
        Matrix.diagonal (fun u => ((∏ a : Fin r₂, (ζ_k ^ (g a).val) ^ w₂ u a : kˣ) : k)) i j
      by_cases he : i = j
      · subst he; simp only [Matrix.diagonal_apply_eq]
        change ι_kd_k (Units.coeHom kd (∏ a : Fin r₂, (ζ ^ (g a).val) ^ w₂ i a)) =
          Units.coeHom k (∏ a : Fin r₂, (ζ_k ^ (g a).val) ^ w₂ i a)
        rw [map_prod, map_prod, map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        have := map_zpow₀ ι_kd_k ((ζ : kd) ^ (g a).val) (w₂ i a)
        simpa [ζ_k, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, map_pow] using this
      · simp [Matrix.diagonal_apply_ne _ he]
  choose ρ₁ hρ₁_J hρ₁_red using fun g : Multiplicative (Fin r₂ → ZMod N) => hρ₁_ex (Multiplicative.toAdd g)
  have hcard_u : IsUnit (Fintype.card (Multiplicative (Fin r₂ → ZMod N)) : OL) := by
    have hc : Fintype.card (Multiplicative (Fin r₂ → ZMod N)) = N ^ r₂ := by
      simp [Fintype.card_multiplicative, ZMod.card]
    rw [hc, Nat.cast_pow]; exact hNu.pow r₂
  have hρ₁_hom : ∀ γ₁ γ₂ : Multiplicative (Fin r₂ → ZMod N),
      MatCong πL (ρ₁ (γ₁ * γ₂)).val ((ρ₁ γ₁ * ρ₁ γ₂).val) := fun γ₁ γ₂ i j => by
    apply (hred_ker _).mp
    rw [map_sub, sub_eq_zero, hρ₁_red (γ₁ * γ₂) i j]
    have hmul_red : red ((ρ₁ γ₁ * ρ₁ γ₂).val i j) =
        (torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd γ₁ a).val) *
         torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd γ₂ a).val)).val i j := by
      change (red.mapMatrix ((ρ₁ γ₁).val * (ρ₁ γ₂).val)) i j = _
      rw [map_mul, show red.mapMatrix (ρ₁ γ₁).val = (torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd γ₁ a).val)).val from
        Matrix.ext (hρ₁_red γ₁),
        show red.mapMatrix (ρ₁ γ₂).val = (torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd γ₂ a).val)).val from
        Matrix.ext (hρ₁_red γ₂)]
      rfl
    rw [hmul_red]
    have htor_mul : torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd γ₁ a).val) *
        torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd γ₂ a).val) =
        torUnit w₂ (fun a => ζ_k ^ (Multiplicative.toAdd (γ₁ * γ₂) a).val) := by
      ext u v
      change (Matrix.diagonal (fun u => ((∏ a, (ζ_k ^ (Multiplicative.toAdd γ₁ a).val) ^ w₂ u a : kˣ) : k)) *
        Matrix.diagonal (fun u => ((∏ a, (ζ_k ^ (Multiplicative.toAdd γ₂ a).val) ^ w₂ u a : kˣ) : k))) u v =
        Matrix.diagonal (fun u => ((∏ a, (ζ_k ^ (Multiplicative.toAdd (γ₁ * γ₂) a).val) ^ w₂ u a : kˣ) : k)) u v
      rw [Matrix.diagonal_mul_diagonal]
      by_cases huv : u = v
      · subst huv; simp only [Matrix.diagonal_apply_eq]
        rw [← Units.val_mul, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun a _ => ?_
        have hζkN : ζ_k ^ N = 1 := by
          change (Units.map ι_kd_k.toMonoidHom ζ) ^ N = 1; rw [← map_pow, hζ_pow, map_one]
        have hadd : (Multiplicative.toAdd (γ₁ * γ₂) a).val =
            Nat.mod ((Multiplicative.toAdd γ₁ a).val + (Multiplicative.toAdd γ₂ a).val) N :=
          ZMod.val_add _ _
        rw [← mul_zpow, ← pow_add, hadd]
        have hmod : ζ_k ^ ((Multiplicative.toAdd γ₁ a).val + (Multiplicative.toAdd γ₂ a).val) =
            ζ_k ^ Nat.mod ((Multiplicative.toAdd γ₁ a).val + (Multiplicative.toAdd γ₂ a).val) N := by
          conv_lhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd γ₁ a).val + (Multiplicative.toAdd γ₂ a).val) N]
          rw [pow_add, pow_mul, hζkN, one_pow, one_mul]; rfl
        rw [hmod]
      · simp [Matrix.diagonal_apply_ne _ huv]
    rw [htor_mul]
  obtain ⟨ρ, hρ_mem, hρ_cong⟩ := maschke_lift_hom hcard_u hπL (GmemOfIdeal πL J') (gLieOfIdeal πL J')
    (hG_mul) (hG_inv) (hG_mod) (gLie_zero πL J') (fun _ _ => gLie_add πL J') (fun c _ => gLie_smul πL J' c)
    (fun l hl x hx => by
      obtain ⟨xH, hxH, hxc⟩ := hx
      exact ⟨xH, ⟨xH, hxH, MatCong.refl _ _⟩, hxc⟩)
    hTang_of hTang_to ρ₁ (fun γ => ⟨ρ₁ γ, hρ₁_J γ, MatCong.refl _ _⟩) hρ₁_hom
  refine ⟨ρ, fun g => ?_, fun g i j => ?_⟩
  · have hev := eval_zero_of_forall_gmem hπL J' (ρ g) (hρ_mem g)
    rw [hG₂_cut]; intro q hq
    have hpt : inclL ∘ matPtL (ρ g) = matPtL (Units.map (inclL.mapMatrix.toMonoidHom) (ρ g)) := by
      funext ⟨bl, u, v⟩; cases bl <;> simp [matPtL, RingHom.mapMatrix_apply, Matrix.map_apply]
    have h1 := MvPolynomial.hom_eval₂ q (RingHom.id OL) inclL (matPtL (ρ g))
    rw [RingHom.comp_id] at h1
    rw [show matPtL (Units.map (inclL.mapMatrix.toMonoidHom) (ρ g)) = fun i => inclL (matPtL (ρ g) i) from hpt.symm,
      ← h1, show eval₂ (RingHom.id OL) (matPtL (ρ g)) q = eval (matPtL (ρ g)) q from rfl, hev q hq, map_zero]
  · have h0 : red ((ρ (Multiplicative.ofAdd g)).val i j - (ρ₁ (Multiplicative.ofAdd g)).val i j) = 0 :=
      (hred_ker _).mpr (hρ_cong (Multiplicative.ofAdd g) i j)
    rw [map_sub, sub_eq_zero] at h0
    exact h0.trans (hρ₁_red (Multiplicative.ofAdd g) i j)

end
end V4UMPA
