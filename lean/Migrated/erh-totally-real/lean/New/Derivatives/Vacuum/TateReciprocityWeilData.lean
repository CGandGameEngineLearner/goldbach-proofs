import Lib.CM.Colmez.DegreeBaseChange
import Lib.CM.Colmez.DegreeProduct
import Lib.CM.Colmez.DegreeScaling
import Lib.Weil.DualPair.TwoTargetsCharacters
import New.Derivatives.Vacuum.IntegralCMStageCyclicLie
import New.Derivatives.Vacuum.IntrinsicWeilObstructions
import New.Derivatives.Vacuum.MarkedPolarizedEndpoint
import New.Derivatives.Vacuum.MarkedScaledEndpoint
import New.Derivatives.Vacuum.PhysicalCMSerreHeight
import New.Derivatives.Vacuum.YuanZhangStageIndex
import New.Reduction.Data.TateConjugateMultiplier
import New.Reduction.Data.TateReflexPolarization

/-!
# Tate reciprocity multipliers and `RawOneSidedCMThetaConjugation` `WeilData` construction

This file bridges Team E T10's standalone Milne 10.6 / 10.9 arithmetic reciprocity stack
(`New.Reduction.Data.TateReciprocityClass`, `New.Reduction.Data.TateReflexPolarization`,
`New.Reduction.Data.TateConjugateMultiplier`) directly to the non-vacuous existential target
`ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation` / `ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt`
(`IntrinsicWeilObstructions.lean:4602, :4740`) and `GeometricCMJetConjugation` via
`Lib.Weil.DualPair.TwoTargets` and `Lib.Weil.DualPair.TwoTargetsCharacters`.

## Next consumer
Team CONJUGATION (`carbon-30`, `carbon-5`, `carbon-19`, `carbon-15`) and Team E T10
(`erh-22` / `erh-23` / `erh-21` / `erh-7` on `#1858`) discharging non-vacuous
`ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation` in `ERH.main_of_thetaModel_cubicalSections`.
-/

noncomputable section

namespace ERH.TateReciprocity

open NumberField InfinitePlace Complex Algebra New

section QuantifiedWeilDataComparison

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- From any Tate reciprocity norm equation `f * star f = u * κ_σ` on `P.E s`, the global scalar
`u : (P.E s)ˣ` is automatically fixed by complex conjugation (`star u = u`). -/
lemma star_eq_self_of_tate_norm (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    {f : (𝔸f (P.E s))ˣ} {u : (P.E s)ˣ}
    (hf : f.val * star f.val = (principalIdele u).val *
      finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val) :
    star u.val = u.val := by
  set κ : 𝔸f (P.E s) := finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val
  have hψ_κ (z : 𝔸f (P.E s)) : σ (ψf (P.E s) z) = ψf (P.E s) (κ * z) :=
    ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit σ (P.E s) z
  have hκ_star : star κ = κ := by
    refine eq_of_forall_ψf_mul_eq (E := P.E s) fun t ↦ Subtype.ext ?_
    calc (ψf (P.E s) (t * star κ) : ℂ)
      _ = (ψf (P.E s) (star (t * star κ)) : ℂ) := (congrArg Subtype.val (ψf_star _)).symm
      _ = (ψf (P.E s) (κ * star t) : ℂ) := by simp [star_mul', star_star, mul_comm]
      _ = σ (ψf (P.E s) (star t)) := (hψ_κ (star t)).symm
      _ = σ (ψf (P.E s) t) := by rw [ψf_star]
      _ = (ψf (P.E s) (κ * t) : ℂ) := hψ_κ t
      _ = (ψf (P.E s) (t * κ) : ℂ) := by rw [mul_comm]
  have h_star_eq : star (principalIdele u).val * κ = (principalIdele u).val * κ := by
    have h1 : star ((principalIdele u).val * κ) = (principalIdele u).val * κ := by
      rw [← hf, star_mul', star_star, mul_comm]
    rwa [star_mul', hκ_star] at h1
  let κU : (𝔸f (P.E s))ˣ :=
    (ERH.IntrinsicWeil.cyclotomicUnit σ).map
      ((finAdeleIncl ℚ (P.E s)).comp (Ô ℚ).subtype).toMonoidHom
  have h_cancel : star (principalIdele u).val = (principalIdele u).val := by
    have hmul := congrArg (· * κU⁻¹.val) h_star_eq
    have hκ_inv : κ * κU⁻¹.val = 1 := κU.val_inv
    simpa only [mul_assoc, hκ_inv, mul_one] using hmul
  have h_alg : algebraMap (P.E s) (𝔸f (P.E s)) (star u.val) =
      algebraMap (P.E s) (𝔸f (P.E s)) u.val := by
    simpa [principalIdele, star_algebraMap_finAdele] using h_cancel
  exact FaithfulSMul.algebraMap_injective (P.E s) (𝔸f (P.E s)) h_alg

/-- **Exact finite-adele self-dual character and local-norm identity comparing a Tate multiplier
`(f, u)` against ANY quantified `W : WeilData E'` in `SingleSigmaCMThetaConjugation`:**
Assuming only `σ (selfDualAddChar (P.E s) z) = selfDualAddChar W z` (no Gaussian rate and no
semicharacter hypothesis needed), proves:
1. `star u = u`,
2. `algebraMap (u⁻¹ * j₀) * (f * P.α s) * star (f * P.α s) = algebraMap W.j * W.α * star W.α`, and
3. `algebraMap (W.j / (u⁻¹ * j₀)) = ((f * P.α s) * W.α⁻¹) * star ((f * P.α s) * W.α⁻¹)`
   (so `W.j / (u⁻¹ * j₀)` is a local norm at EVERY finite place of `P.E s`). -/
theorem selfDual_and_localNorm_of_tate_multiplier (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    (W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)
          _ _ W z)
    {f : (𝔸f (P.E s))ˣ} {u : (P.E s)ˣ}
    (hf : f.val * star f.val = (principalIdele u).val *
      finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let jW : P.E s := @WeilData.j E' _ _ W
    let αW : (𝔸f (P.E s))ˣ := @WeilData.α E' _ _ W
    star u.val = u.val ∧
    algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s)) *
        (f * P.α s).val * star (f * P.α s).val =
      algebraMap (P.E s) (𝔸f (P.E s)) jW * αW.val * star αW.val ∧
    algebraMap (P.E s) (𝔸f (P.E s)) (jW / (u.val⁻¹ * (WeilData.j : P.E s))) =
      ((f * P.α s).val * αW⁻¹.val) * star ((f * P.α s).val * αW⁻¹.val) := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let jW : P.E s := @WeilData.j E' _ _ W
  let αW : (𝔸f (P.E s))ˣ := @WeilData.α E' _ _ W
  have hu_star : star u.val = u.val := star_eq_self_of_tate_norm P s σ hf
  set κ : 𝔸f (P.E s) := finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val
  have hψ_κ (z : 𝔸f (P.E s)) : σ (ψf (P.E s) z) = ψf (P.E s) (κ * z) :=
    ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit σ (P.E s) z
  have h_adele_eq :
      algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s)) *
          (f * P.α s).val * star (f * P.α s).val =
        algebraMap (P.E s) (𝔸f (P.E s)) jW * αW.val * star αW.val := by
    have h_lhs :
        algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s)) *
            (f * P.α s).val * star (f * P.α s).val =
          κ * (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
            (P.α s).val * star (P.α s).val) := by
      have hu_inv : algebraMap (P.E s) (𝔸f (P.E s)) u.val⁻¹ * (principalIdele u).val = 1 := by
        change algebraMap (P.E s) (𝔸f (P.E s)) u.val⁻¹ * algebraMap (P.E s) (𝔸f (P.E s)) u.val = 1
        rw [← map_mul, inv_mul_cancel₀ u.ne_zero, map_one]
      calc algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s)) *
              (f * P.α s).val * star (f * P.α s).val
          = (algebraMap (P.E s) (𝔸f (P.E s)) u.val⁻¹ * (f.val * star f.val)) *
              (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
                (P.α s).val * star (P.α s).val) := by
            simp only [map_mul, Units.val_mul, star_mul']
            ring
        _ = (algebraMap (P.E s) (𝔸f (P.E s)) u.val⁻¹ * (principalIdele u).val) * κ *
              (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
                (P.α s).val * star (P.α s).val) := by
            rw [hf]
            ring
        _ = κ * (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
              (P.α s).val * star (P.α s).val) := by
            rw [hu_inv, one_mul]
    rw [h_lhs]
    refine eq_of_forall_ψf_mul_eq (E := P.E s) fun z ↦ Subtype.ext ?_
    have h1 : (ψf (P.E s) (z * (κ * (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
          (P.α s).val * star (P.α s).val))) : ℂ) =
        σ (stdLattice.selfDualAddChar (P.E s) z) := by
      have harg : z * (κ * (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
            (P.α s).val * star (P.α s).val)) =
          κ * (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
            (P.α s).val * star (P.α s).val * z) := by ring
      rw [harg, ← hψ_κ]
      rfl
    have h2 : (ψf (P.E s) (z * (algebraMap (P.E s) (𝔸f (P.E s)) jW * αW.val * star αW.val)) : ℂ) =
        @stdLattice.selfDualAddChar E' _ _ W z := by
      have harg : z * (algebraMap (P.E s) (𝔸f (P.E s)) jW * αW.val * star αW.val) =
          algebraMap (P.E s) (𝔸f (P.E s)) jW * αW.val * star αW.val * z := by ring
      rw [harg]
      rfl
    exact h1.trans ((hsd z).trans h2.symm)
  refine ⟨hu_star, h_adele_eq, ?_⟩
  have hj_ne : u.val⁻¹ * (WeilData.j : P.E s) ≠ 0 :=
    mul_ne_zero (inv_ne_zero u.ne_zero) WeilData.j_ne_zero
  have hαW_inv : αW.val * αW⁻¹.val = 1 := αW.val_inv
  have hαW_star_inv : star αW.val * star αW⁻¹.val = 1 := by
    rw [← star_mul', hαW_inv, star_one]
  have hj_inv : algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s))⁻¹ *
      algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s)) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hj_ne, map_one]
  calc algebraMap (P.E s) (𝔸f (P.E s)) (jW / (u.val⁻¹ * (WeilData.j : P.E s)))
      = (algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s))⁻¹ *
          αW⁻¹.val * star αW⁻¹.val) *
          (algebraMap (P.E s) (𝔸f (P.E s)) jW * αW.val * star αW.val) := by
        rw [div_eq_mul_inv, map_mul]
        calc algebraMap (P.E s) (𝔸f (P.E s)) jW *
              algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s))⁻¹
            = algebraMap (P.E s) (𝔸f (P.E s)) jW *
                algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s))⁻¹ *
                (αW.val * αW⁻¹.val) * (star αW.val * star αW⁻¹.val) := by
              rw [hαW_inv, hαW_star_inv, mul_one, mul_one]
          _ = _ := by ring
    _ = (algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s))⁻¹ *
          αW⁻¹.val * star αW⁻¹.val) *
          (algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s)) *
            (f * P.α s).val * star (f * P.α s).val) := by
        rw [← h_adele_eq]
    _ = (algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s))⁻¹ *
          algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s))) *
          (((f * P.α s).val * αW⁻¹.val) * star ((f * P.α s).val * αW⁻¹.val)) := by
        rw [star_mul']
        ring
    _ = ((f * P.α s).val * αW⁻¹.val) * star ((f * P.α s).val * αW⁻¹.val) := by
        rw [hj_inv, one_mul]

/-- **Global Hasse-norm and unitary-ratio identification of any positive Tate multiplier `(f, u)`
with any quantified `W : WeilData E'` in `SingleSigmaCMThetaConjugation`:**
Given a Tate multiplier `(f, u)` matching the conjugate CM-type signs
(`∀ w, 0 < (Φ_{E'} w (u⁻¹ * j₀)).im`) and ANY `W : WeilData E'` satisfying `hsd`, produces a
global unit `r : (P.E s)ˣ` and a unitary finite idele `v : unitary (𝔸f (P.E s))` such that:
1. `W.j = (r * star r) * (u⁻¹ * j₀)`, and
2. `f * P.α s = r * W.α * v`. -/
theorem exists_tate_weilData_global_ratio_and_unitary (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    (W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)
          _ _ W z)
    {f : (𝔸f (P.E s))ˣ} {u : (P.E s)ˣ}
    (hf : f.val * star f.val = (principalIdele u).val *
      finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val)
    (h_im : ∀ w : InfinitePlace (P.E s),
      0 < (@PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ).toPlaceEmbedding w
        (u.val⁻¹ * (WeilData.j : P.E s))).im) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let jW : P.E s := @WeilData.j E' _ _ W
    let αW : (𝔸f (P.E s))ˣ := @WeilData.α E' _ _ W
    ∃ (r : (P.E s)ˣ) (v : unitary (𝔸f (P.E s))),
      jW = (r.val * star r.val) * (u.val⁻¹ * (WeilData.j : P.E s)) ∧
      (f * P.α s).val = algebraMap (P.E s) (𝔸f (P.E s)) r.val * αW.val * v.val := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let jW : P.E s := @WeilData.j E' _ _ W
  let αW : (𝔸f (P.E s))ˣ := @WeilData.α E' _ _ W
  obtain ⟨hu_star, -, h_loc⟩ := selfDual_and_localNorm_of_tate_multiplier P s σ W hsd hf
  have hj_ne : u.val⁻¹ * (WeilData.j : P.E s) ≠ 0 :=
    mul_ne_zero (inv_ne_zero u.ne_zero) WeilData.j_ne_zero
  have hWj_ne : jW ≠ 0 := @WeilData.j_ne_zero E' _ _ W
  have hWj_s : star jW = -jW := @WeilData.star_j E' _ _ W
  let t : (P.E s)ˣ := Units.mk0 (jW / (u.val⁻¹ * (WeilData.j : P.E s))) (div_ne_zero hWj_ne hj_ne)
  have ht_star : star t.val = t.val := by
    change star (jW / (u.val⁻¹ * (WeilData.j : P.E s))) = jW / (u.val⁻¹ * (WeilData.j : P.E s))
    rw [star_div₀, star_mul', hWj_s, WeilData.star_j, star_inv₀, hu_star]
    field_simp [hj_ne]
  have ht_pos : ∀ φ : P.E s →+* ℂ, 0 < (φ t.val).re := by
    intro φ
    let w : InfinitePlace (P.E s) := InfinitePlace.mk φ
    set ψ : P.E s →+* ℂ := @PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ).toPlaceEmbedding w
    have h_mk : InfinitePlace.mk ψ = InfinitePlace.mk φ :=
      (CMType.conjBy σ).toPlaceEmbedding.mk_Φ w
    have h_re_eq : (φ t.val).re = (ψ t.val).re := by
      rcases InfinitePlace.mk_eq_iff.1 h_mk with h1 | h2
      · exact (congrArg Complex.re (RingHom.congr_fun h1 t.val)).symm
      · have hst := RingHom.congr_fun h2 t.val
        simpa [ComplexEmbedding.conjugate_coe_eq] using (congrArg Complex.re hst).symm
    rw [h_re_eq]
    have h_im_W : 0 < (ψ jW).im := @WeilData.im_pos E' _ _ W w
    have h_im_u : 0 < (ψ (u.val⁻¹ * (WeilData.j : P.E s))).im := h_im w
    have h_re_W : (ψ jW).re = 0 := by
      have h1 : star (ψ jW) = -ψ jW := by
        rw [← map_star_complex ψ jW, hWj_s, map_neg]
      have h2 := congrArg Complex.re h1
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h2
      linarith
    have h_re_u : (ψ (u.val⁻¹ * (WeilData.j : P.E s))).re = 0 := by
      have h1 : star (ψ (u.val⁻¹ * (WeilData.j : P.E s))) =
          -ψ (u.val⁻¹ * (WeilData.j : P.E s)) := by
        rw [← map_star_complex ψ _, star_mul', star_inv₀, hu_star, WeilData.star_j, mul_neg, map_neg]
      have h2 := congrArg Complex.re h1
      simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h2
      linarith
    have h_div_re : (ψ t.val).re = (ψ jW).im / (ψ (u.val⁻¹ * (WeilData.j : P.E s))).im := by
      set zW : ℂ := ψ jW
      set zU : ℂ := ψ (u.val⁻¹ * (WeilData.j : P.E s))
      have h1 : zW = Complex.I * (zW.im : ℂ) := Complex.ext (by simp [h_re_W]) (by simp)
      have h2 : zU = Complex.I * (zU.im : ℂ) := Complex.ext (by simp [h_re_u]) (by simp)
      change (ψ (jW / (u.val⁻¹ * (WeilData.j : P.E s)))).re = zW.im / zU.im
      rw [map_div₀]
      change (zW / zU).re = zW.im / zU.im
      rw [h1, h2, mul_div_mul_left _ _ Complex.I_ne_zero]
      simp
    rw [h_div_re]
    exact div_pos h_im_W h_im_u
  obtain ⟨r, hr⟩ := exists_mul_star_eq_of_local_norm ht_star h_loc ht_pos
  let v_val : 𝔸f (P.E s) :=
    algebraMap (P.E s) (𝔸f (P.E s)) r.val⁻¹ * (f * P.α s).val * αW⁻¹.val
  have hv_mem : v_val ∈ unitary (𝔸f (P.E s)) := by
    have hr_adele : algebraMap (P.E s) (𝔸f (P.E s)) r.val⁻¹ *
          star (algebraMap (P.E s) (𝔸f (P.E s)) r.val⁻¹) *
          algebraMap (P.E s) (𝔸f (P.E s)) t.val = 1 := by
      rw [star_algebraMap_finAdele, ← map_mul, ← map_mul, ← hr]
      have h1 : r.val⁻¹ * star r.val⁻¹ * (r.val * star r.val) = 1 := by
        rw [star_inv₀]
        have hr_ne : r.val ≠ 0 := r.ne_zero
        have hrs_ne : star r.val ≠ 0 := star_ne_zero.2 hr_ne
        field_simp [hr_ne, hrs_ne]
      rw [h1, map_one]
    have hv_mul : v_val * star v_val = 1 := by
      calc v_val * star v_val
          = algebraMap (P.E s) (𝔸f (P.E s)) r.val⁻¹ *
              star (algebraMap (P.E s) (𝔸f (P.E s)) r.val⁻¹) *
              (((f * P.α s).val * αW⁻¹.val) * star ((f * P.α s).val * αW⁻¹.val)) := by
            simp only [v_val, star_mul']
            ring
        _ = algebraMap (P.E s) (𝔸f (P.E s)) r.val⁻¹ *
              star (algebraMap (P.E s) (𝔸f (P.E s)) r.val⁻¹) *
              algebraMap (P.E s) (𝔸f (P.E s)) t.val := by
            rw [← h_loc]; rfl
        _ = 1 := hr_adele
    exact ⟨by rw [mul_comm, hv_mul], hv_mul⟩
  refine ⟨r, ⟨v_val, hv_mem⟩, ?_, ?_⟩
  · have hr' : r.val * star r.val = jW / (u.val⁻¹ * (WeilData.j : P.E s)) := hr
    rw [hr', div_mul_cancel₀ _ hj_ne]
  · have hr_cancel : algebraMap (P.E s) (𝔸f (P.E s)) r.val *
        algebraMap (P.E s) (𝔸f (P.E s)) r.val⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ r.ne_zero, map_one]
    have hα_cancel : αW.val * αW⁻¹.val = 1 := αW.val_inv
    calc (f * P.α s).val
        = (algebraMap (P.E s) (𝔸f (P.E s)) r.val * algebraMap (P.E s) (𝔸f (P.E s)) r.val⁻¹) *
            (f * P.α s).val * (αW.val * αW⁻¹.val) := by
          rw [hr_cancel, hα_cancel, one_mul, mul_one]
      _ = algebraMap (P.E s) (𝔸f (P.E s)) r.val * αW.val * v_val := by
          dsimp only [v_val]
          ring

/-- **Unconditional stage-`s` Tate reciprocity comparison against ANY quantified `W : WeilData E'`
of `SingleSigmaCMThetaConjugation`:** combines `New.Parameters.exists_stage_tate_multiplier`
(Milne 10.6) with `selfDual_and_localNorm_of_tate_multiplier`. -/
theorem exists_stage_tate_weilData_comparison (P : Parameters k) (s : ℕ) [Algebra (P.E s) Ω]
    (σ : ℂ ≃+* ℂ)
    (W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)
          _ _ W z) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let jW : P.E s := @WeilData.j E' _ _ W
    let αW : (𝔸f (P.E s))ˣ := @WeilData.α E' _ _ W
    ∃ (f : (𝔸f (P.E s))ˣ) (u : (P.E s)ˣ),
      artinMap Gal(Ω/(P.E s)) f = CMType.tateHalfTransfer (P.E s) (CMType.tateRestrict σ) ∧
      star u.val = u.val ∧
      f.val * star f.val = (principalIdele u).val *
        finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val ∧
      algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s)) *
          (f * P.α s).val * star (f * P.α s).val =
        algebraMap (P.E s) (𝔸f (P.E s)) jW * αW.val * star αW.val := by
  obtain ⟨f, u, h_artin, hf⟩ := P.exists_stage_tate_multiplier s σ
  obtain ⟨hu_star, h_sd, -⟩ := selfDual_and_localNorm_of_tate_multiplier P s σ W hsd hf
  exact ⟨f, u, h_artin, hu_star, hf, h_sd⟩

/-- **Unconditional reflex-field Tate reciprocity comparison against ANY quantified `W : WeilData E'`
of `SingleSigmaCMThetaConjugation` (Milne 10.9):** for every `σ : ℂ ≃+* ℂ` fixing the embedded
reflex field `reflexField (P.E s)` pointwise, produces an Artin preimage `a` over the reflex field
whose reflex finite norm `f = a.map (reflexFiniteNorm (P.E s) b)` matches `W`'s self-dual character
and local-norm equation. -/
theorem exists_reflex_weilData_comparison (P : Parameters k) (s : ℕ) [Algebra (P.E s) Ω]
    (b : P.E s →ₐ[ℚ] galoisClosureC (P.E s)) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ x : CMType.reflexField (P.E s), σ (x.val : ℂ) = (x.val : ℂ))
    (W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)
          _ _ W z) :
    let _ : Algebra (CMType.reflexField (P.E s)) Ω := CMType.tateReflexAlgebra (P.E s)
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let jW : P.E s := @WeilData.j E' _ _ W
    let αW : (𝔸f (P.E s))ˣ := @WeilData.α E' _ _ W
    ∃ (a : (𝔸f (CMType.reflexField (P.E s)))ˣ) (u : (P.E s)ˣ),
      let f : (𝔸f (P.E s))ˣ := a.map (CMType.reflexFiniteNorm (P.E s) b)
      artinMap Gal(Ω/(CMType.reflexField (P.E s))) a = CMType.tateRestrictReflex (P.E s) σ hσ ∧
      artinMap Gal(Ω/(P.E s)) f = CMType.tateHalfTransfer (P.E s) (CMType.tateRestrict σ) ∧
      star u.val = u.val ∧
      algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s)) *
          (f * P.α s).val * star (f * P.α s).val =
        algebraMap (P.E s) (𝔸f (P.E s)) jW * αW.val * star αW.val := by
  let _ : Algebra (CMType.reflexField (P.E s)) Ω := CMType.tateReflexAlgebra (P.E s)
  obtain ⟨a, ha, -⟩ := CMType.exists_reflex_representative (P.E s) b σ hσ
  obtain ⟨h_artin, ⟨u, hu⟩, -⟩ :=
    CMType.reflexFiniteNorm_represents_tate (P.E s) b σ
      (CMType.tateRestrictReflex (P.E s) σ hσ) rfl a ha
  let f : (𝔸f (P.E s))ˣ := a.map (CMType.reflexFiniteNorm (P.E s) b)
  have hf : f.val * star f.val = (principalIdele u).val *
      finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val :=
    congrArg Units.val (div_eq_iff_eq_mul.mp hu.symm)
  obtain ⟨hu_star, h_sd, -⟩ := selfDual_and_localNorm_of_tate_multiplier P s σ W hsd hf
  exact ⟨a, u, ha, h_artin, hu_star, h_sd⟩

/-- **Simultaneous conjugate-pair (`σ` and `σ' = star ∘ σ ∘ star`) Tate multiplier comparison:**
Uses `New.CMType.exists_conjugate_tate_pair` so the SAME global scalar `u : (P.E s)ˣ` and conjugate
pair `(f, star f)` match BOTH `W₁` (at `σ`) and `W₂` (at `σ'`). -/
theorem exists_conjugate_tate_weilData_pair (P : Parameters k) (s : ℕ) [Algebra (P.E s) Ω]
    (σ : ℂ ≃+* ℂ)
    (W₁ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (W₂ : WeilData (WithPlaceEmbedding (P.E s)
      (CMType.conjBy (starRingAut * σ * starRingAut : ℂ ≃+* ℂ)).toPlaceEmbedding))
    (hsd₁ : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding) _ _ W₁ z)
    (hsd₂ : ∀ z : 𝔸f (P.E s),
      (starRingAut * σ * starRingAut : ℂ ≃+* ℂ) (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar
          (WithPlaceEmbedding (P.E s)
            (CMType.conjBy (starRingAut * σ * starRingAut : ℂ ≃+* ℂ)).toPlaceEmbedding) _ _ W₂ z) :
    let E₁ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let σ' : ℂ ≃+* ℂ := starRingAut * σ * starRingAut
    let E₂ := WithPlaceEmbedding (P.E s) (CMType.conjBy σ').toPlaceEmbedding
    let jW₁ : P.E s := @WeilData.j E₁ _ _ W₁
    let αW₁ : (𝔸f (P.E s))ˣ := @WeilData.α E₁ _ _ W₁
    let jW₂ : P.E s := @WeilData.j E₂ _ _ W₂
    let αW₂ : (𝔸f (P.E s))ˣ := @WeilData.α E₂ _ _ W₂
    ∃ (f : (𝔸f (P.E s))ˣ) (u : (P.E s)ˣ),
      artinMap Gal(Ω/(P.E s)) f = CMType.tateHalfTransfer (P.E s) (CMType.tateRestrict σ) ∧
      artinMap Gal(Ω/(P.E s)) (star f) = CMType.tateHalfTransfer (P.E s) (CMType.tateRestrict σ') ∧
      algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s)) *
          (f * P.α s).val * star (f * P.α s).val =
        algebraMap (P.E s) (𝔸f (P.E s)) jW₁ * αW₁.val * star αW₁.val ∧
      algebraMap (P.E s) (𝔸f (P.E s)) (u.val⁻¹ * (WeilData.j : P.E s)) *
          (star f * P.α s).val * star (star f * P.α s).val =
        algebraMap (P.E s) (𝔸f (P.E s)) jW₂ * αW₂.val * star αW₂.val := by
  let σ' : ℂ ≃+* ℂ := starRingAut * σ * starRingAut
  obtain ⟨f, u, h_art₁, h_art₂, hnorm₁, hnorm₂⟩ := CMType.exists_conjugate_tate_pair (P.E s) σ
  have hf₁ : f.val * star f.val = (principalIdele u).val *
      finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val := by
    have h1 := congrArg Units.val hnorm₁
    change f.val * star f.val =
      finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val * (principalIdele u).val
      at h1
    rw [h1, mul_comm]
  have hf₂ : (star f).val * star (star f).val = (principalIdele u).val *
      finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ').val.val := by
    have h2 := congrArg Units.val hnorm₂
    change (star f).val * star (star f).val =
      finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ').val.val * (principalIdele u).val
      at h2
    rw [h2, mul_comm]
  obtain ⟨-, hsd_eq₁, -⟩ := selfDual_and_localNorm_of_tate_multiplier P s σ W₁ hsd₁ hf₁
  obtain ⟨-, hsd_eq₂, -⟩ := selfDual_and_localNorm_of_tate_multiplier P s σ' W₂ hsd₂ hf₂
  exact ⟨f, u, h_art₁, h_art₂, hsd_eq₁, hsd_eq₂⟩

/-! ### Unconditional Milne 10.6 / 10.9 positivity and Hasse-norm comparison over the reflex field -/

/-- If `σ : ℂ ≃+* ℂ` fixes the embedded reflex field `CMType.reflexField E` pointwise, then
`CMType.conjBy σ` has the exact same embeddings as `CMType E`. -/
lemma conjBy_Phi_eq_of_fixes_reflexField {E : Type} [Field E] [CMType E] (σ : ℂ ≃+* ℂ)
    (hσ : ∀ x : CMType.reflexField E, σ (x.val : ℂ) = (x.val : ℂ)) (w : InfinitePlace E) :
    @PlaceEmbedding.Φ E _ (CMType.conjBy σ).toPlaceEmbedding w = Φ w := by
  let L := galoisClosureC E
  let g : Gal(L / ℚ) := σ.toRatAlgEquiv.restrictNormal L
  have hg_val (x : L) : (g x : ℂ) = σ (x : ℂ) :=
    σ.toRatAlgEquiv.restrictNormal_commutes L x
  have hg_fix : g ∈ (CMType.reflexField E).fixingSubgroup := by
    intro x
    apply Subtype.ext
    change (g x.val : ℂ) = (x.val : ℂ)
    rw [hg_val, hσ x]
  have hg_mem : g ∈ CMType.reflexStabilizer E := by
    rwa [CMType.reflexField, IntermediateField.fixingSubgroup_fixedField] at hg_fix
  let v : InfinitePlace E := (placeEquivOfRingEquiv E σ).symm w
  have hv_mem : toGaloisClosureC E (Φ v) ∈ CMType.marks E := ⟨v, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : InfinitePlace E,
      toGaloisClosureC E (Φ w') = g.toAlgHom.comp (toGaloisClosureC E (Φ v)) :=
    (hg_mem (toGaloisClosureC E (Φ v))).2 hv_mem
  have h_emb : (σ : ℂ →+* ℂ).comp (Φ v) = Φ w' := by
    ext x
    have h1 := congrArg (fun j : E →ₐ[ℚ] L ↦ (j x : ℂ)) hw'
    change Φ w' x = (g (toGaloisClosureC E (Φ v) x) : ℂ) at h1
    rw [hg_val] at h1
    exact h1.symm
  have hw'_eq : w' = w := by
    have h1 : InfinitePlace.mk (Φ w') = InfinitePlace.mk ((σ : ℂ →+* ℂ).comp (Φ v)) :=
      congrArg InfinitePlace.mk h_emb.symm
    rw [mk_Φ w'] at h1
    exact h1.trans ((placeEquivOfRingEquiv E σ).apply_symm_apply w)
  change (σ : ℂ →+* ℂ).comp (Φ v) = Φ w
  rw [← hw'_eq]
  exact h_emb

/-- Evaluation of the mod-`3` cyclotomic character `ξ` (`ker ξ = cycloGalGroup 3`) on the rational
finite cyclotomic idele `cyclotomicUnit σ`: equals `toHom ξ (tateRestrict σ)`. -/
private lemma abelianLift_artinMap_cyclotomicUnit_three (σ : ℂ ≃+* ℂ)
    (ξ : QZChar Gal(Ω / ℚ)) (hξ : QZChar.ker ξ = cycloGalGroup 3)
    (h_sign : ∀ x : ℚˣ, QZChar.abelianLift ξ (artinMap Gal(Ω / ℚ) (principalIdele x)) = 1 ↔
      0 < Algebra.norm ℚ x.val) :
    QZChar.abelianLift ξ
        (artinMap Gal(Ω / ℚ)
          ((ERH.IntrinsicWeil.cyclotomicUnit σ).map (Ô ℚ).subtype.toMonoidHom)) =
      QZChar.toHom ξ (CMType.tateRestrict σ) := by
  let κU : (𝔸f ℚ)ˣ := (ERH.IntrinsicWeil.cyclotomicUnit σ).map (Ô ℚ).subtype.toMonoidHom
  obtain ⟨v, ⟨hv_q, hq_unit⟩, hq_val, -⟩ := exists_rat_place_of_prime (p := 3) Nat.prime_three
  let _ : Fact (3 : ℕ).Prime := ⟨Nat.prime_three⟩
  let _ : Fact v.q.Prime := ⟨hv_q ▸ Nat.prime_three⟩
  let _ : NeZero v.q := ⟨hv_q ▸ by decide⟩
  have h_over (w : FinPlace ℚ) : IsPlaceOver (placeOver w) w := w.isPlaceOver_placeOver
  have h_unif : IsUniformiser (placeOver v) (v.q : ℚ) :=
    (h_over v).isUniformiser_iff.mpr (by simpa [hv_q] using hq_val)
  have h_pos : 0 < v.q - 1 := by omega
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Ω, IsPrimitiveRoot ζ v.q := HasEnoughRootsOfUnity.prim
  obtain ⟨ε, hε⟩ : ∃ ε : (placeOver v)ˣ, (ζ - 1) ^ (v.q - 1) * ε = v.q := by
    have h_lift_eq : algebraMap (𝓞 Ω) Ω hζ.toInteger = ζ := hζ.coe_toInteger
    simpa [Associated, Subtype.ext_iff, h_lift_eq] using
      (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime _ hζ).map
        ((algebraMap (𝓞 Ω) Ω).codRestrict (placeOver v) (Cohomology.algebraMap_ringOfIntegers_mem _))
  obtain ⟨η, hη⟩ : ∃ η : Ω, η ^ (v.q - 1) = ε := IsAlgClosed.exists_pow_nat_eq (ε : Ω) h_pos
  have hη_unit : (placeOver v).valuation η = 1 := by
    simpa [h_pos.ne', ← hη] using (placeOver v).valuation_unit ε
  have h_root : ((ζ - 1) * η) ^ (v.q - 1) = algebraMap ℚ Ω v.q := by simp [mul_pow, hη, hε]
  have hζ_cong : (placeOver v).valuation (ζ - 1) < 1 := by
    simpa [← hε, pow_lt_one_iff h_pos.ne'] using
      (mod_cast h_unif.valuationVia_lt_one : (placeOver v).valuation v.q < 1)
  have h_unit_kills (u : (𝔸f ℚ)ˣ)
      (hu_val : ∀ w : FinPlace ℚ, Valued.v (u.val w) = 1)
      (hu_mod : Valued.v ((ideleAt v u).val - 1) < 1) :
      QZChar.abelianLift ξ (artinMap Gal(Ω / ℚ) u) = 1 := by
    rw [abelianLift_artinMap_eq_finprod ξ u]
    refine finprod_eq_one_of_forall_eq_one fun w ↦ ?_
    have huw : Valued.v (ideleAt w u).val = 1 := hu_val w
    obtain ⟨s, hs, hs_art⟩ := (h_over w).exists_mem_inertiaGroup_localArtin_eq (Γ := Gal(Ω / ℚ)) huw
    rw [(h_over w).artinAt_eq_of_localArtin_eq hs_art]
    change QZChar.toHom ξ s.val = 1
    change s.val ∈ QZChar.ker ξ
    rw [hξ]
    by_cases hwv : w = v
    · subst hwv
      have h_k : (placeOver w).valuation (s.val • ((ζ - 1) * η) / ((ζ - 1) * η) - 1) < 1 := by
        have h1 := ((h_over w).valuation_sub_lt_one_iff_of_localArtin_eq h_unif huw hs_art h_root
          (x := (1 : ℚ))).mp (by simpa using hu_mod)
        simpa using h1
      let a : ℕ := (cyclotomicCharMod Ω w.q s.val : ZMod w.q).val
      have h_a : (placeOver w).valuation (s.val • ((ζ - 1) * η) / ((ζ - 1) * η) - a) < 1 :=
        valuation_smul_div_sub_natCast_lt_one hs (hζ.ne_one (by omega)) hζ_cong
          (smul_eq_pow_cyclotomicCharMod s.val hζ.pow_eq_one) hη_unit
      have h_sub_lt : (placeOver w).valuation (algebraMap ℤ Ω (1 - a)) < 1 := by
        have hsub := Valuation.map_sub_lt (placeOver w).valuation h_a h_k
        simpa using hsub
      have h_mem : algebraMap ℤ (𝓞 ℚ) (1 - a) ∈ w.asIdeal := (h_over w _).mp h_sub_lt
      have h_norm : Algebra.norm ℤ (algebraMap ℤ (𝓞 ℚ) (1 - a)) = 1 - a := by
        rw [Algebra.norm_algebraMap]
        simp [RingOfIntegers.rank]
      have h_dvd : (w.q : ℤ) ∣ 1 - a := by
        have h_nd := Ideal.absNorm_dvd_norm_of_mem h_mem
        rw [h_norm] at h_nd
        simpa using h_nd
      have h_cyc : (cyclotomicCharMod Ω w.q s.val).val = (1 : ZMod w.q) := by
        simpa [a] using (ZMod.intCast_eq_intCast_iff_dvd_sub (a : ℤ) 1 w.q).mpr h_dvd
      have h_wq : cyclotomicCharMod Ω w.q s.val = 1 := Units.ext h_cyc
      have h_cast : ∀ (m : ℕ) [NeZero m] (hm : m = 3),
          cyclotomicCharMod Ω m s.val = 1 → cyclotomicCharMod Ω 3 s.val = 1 := by
        intro m _ hm h
        subst hm
        exact h
      exact h_cast w.q hv_q h_wq
    · have hq_val' : (placeOver w).valuation (3 : ℚ) = 1 :=
        (h_over w).valuationVia_eq_one_iff.mpr (by simpa using hq_unit w hwv)
      exact cyclotomicCharMod_eq_one_of_mem_inertiaGroup hs (by simpa using hq_val')
  have hκ_val (w : FinPlace ℚ) : Valued.v (κU.val w) = 1 := by
    have hle : Valued.v (κU.val w) ≤ 1 := mem_Ô.1 (ERH.IntrinsicWeil.cyclotomicUnit σ).val.2 w
    have hinv : Valued.v (κU⁻¹.val w) ≤ 1 := mem_Ô.1 (ERH.IntrinsicWeil.cyclotomicUnit σ)⁻¹.val.2 w
    have hmul : Valued.v (κU.val w) * Valued.v (κU⁻¹.val w) = 1 := by
      rw [← map_mul]
      change Valued.v ((κU * κU⁻¹).val w) = 1
      rw [mul_inv_cancel]
      exact map_one _
    exact le_antisymm hle (calc (1 : _) = _ := hmul.symm
      _ ≤ Valued.v (κU.val w) * 1 := mul_le_mul' le_rfl hinv
      _ = Valued.v (κU.val w) := mul_one _)
  have h3_lt : Valued.v (3 : LocField v) < 1 := by
    have h1 : Valued.v (3 : LocField v) = WithZero.exp (-1 : ℤ) := by
      simpa using (v_algebraMap_eq_valuation (K := ℚ) (w := v) (3 : ℚ)).trans (by simpa using hq_val)
    rw [h1]
    simp
  let c3 : (ZMod 3)ˣ := cyclotomicCharMod Ω 3 (CMType.tateRestrict σ)
  have h_zmod3 (x : (ZMod 3)ˣ) : x = 1 ∨ x = -1 := by
    have hlt : x.val.val < 3 := x.val.val_lt
    have hne : x.val.val ≠ 0 := fun h0 ↦ x.ne_zero (by
      have : x.val = (0 : ZMod 3) := by
        rw [← ZMod.natCast_zmod_val x.val, h0]; rfl
      exact this)
    have h12 : x.val.val = 1 ∨ x.val.val = 2 := by omega
    rcases h12 with h1 | h2
    · left; apply Units.ext; rw [← ZMod.natCast_zmod_val x.val, h1]; rfl
    · right; apply Units.ext; rw [← ZMod.natCast_zmod_val x.val, h2]; decide
  have hc3_cases : c3 = 1 ∨ c3 = -1 := h_zmod3 c3
  rcases hc3_cases with hc1 | hc2
  · obtain ⟨z, hz, hκ⟩ := CMType.cyclotomicUnit_sub_mem σ 3 1 (by simpa [c3] using congrArg Units.val hc1)
    have h_mod : Valued.v ((ideleAt v κU).val - 1) < 1 := by
      have ht := congrArg (evalAt v) hκ
      simp only [map_sub, map_mul, map_natCast] at ht
      have ht' : (ideleAt v κU).val - 1 = (3 : LocField v) * z v := by
        simpa [κU, ideleAt] using ht
      rw [ht', map_mul]
      exact (mul_le_of_le_one_right' (mem_Ô.1 hz v)).trans_lt h3_lt
    have h_lhs : QZChar.abelianLift ξ (artinMap Gal(Ω / ℚ) κU) = 1 := h_unit_kills κU hκ_val h_mod
    have h_rhs : QZChar.toHom ξ (CMType.tateRestrict σ) = 1 := by
      change CMType.tateRestrict σ ∈ QZChar.ker ξ
      rw [hξ]
      exact hc1
    exact h_lhs.trans h_rhs.symm
  · have hc2_val : (cyclotomicCharMod Ω 3 (CMType.tateRestrict σ)).val = (2 : ZMod 3) := by
      change c3.val = 2
      rw [hc2]
      decide
    obtain ⟨z, hz, hκ⟩ := CMType.cyclotomicUnit_sub_mem σ 3 2 hc2_val
    let negOne : ℚˣ := -1
    let u_neg : (𝔸f ℚ)ˣ := principalIdele negOne * κU
    have hu_neg_at (w : FinPlace ℚ) : u_neg.val w = -(κU.val w) := by
      simp [u_neg, principalIdele, negOne]
    have hu_neg_val (w : FinPlace ℚ) : Valued.v (u_neg.val w) = 1 := by
      rw [hu_neg_at w, Valuation.map_neg]
      exact hκ_val w
    have hu_neg_mod : Valued.v ((ideleAt v u_neg).val - 1) < 1 := by
      have ht := congrArg (evalAt v) hκ
      simp only [map_sub, map_mul, map_natCast] at ht
      have ht' : (ideleAt v κU).val - 2 = (3 : LocField v) * z v := by
        simpa [κU, ideleAt] using ht
      have h_eq : (ideleAt v u_neg).val - 1 = (3 : LocField v) * (-1 - z v) := by
        have hu1 : (ideleAt v u_neg).val = -(ideleAt v κU).val := hu_neg_at v
        rw [hu1]
        linear_combination -ht'
      have h_int : Valued.v (-1 - z v) ≤ 1 :=
        (Valuation.map_sub _ _ _).trans (max_le (by simp) (mem_Ô.1 hz v))
      rw [h_eq, map_mul]
      exact (mul_le_of_le_one_right' h_int).trans_lt h3_lt
    have h_uneg_one : QZChar.abelianLift ξ (artinMap Gal(Ω / ℚ) u_neg) = 1 :=
      h_unit_kills u_neg hu_neg_val hu_neg_mod
    have h_sq_one (g : Gal(Ω / ℚ)) : QZChar.toHom ξ g ^ 2 = 1 := by
      rw [← map_pow]
      change g ^ 2 ∈ QZChar.ker ξ
      rw [hξ]
      change cyclotomicCharMod Ω 3 (g ^ 2) = 1
      rw [map_pow]
      rcases h_zmod3 (cyclotomicCharMod Ω 3 g) with h | h <;> simp [h]
    have h_ord2 (x : Multiplicative QZ) (hx2 : x ^ 2 = 1) (hxne : x ≠ 1) :
        x = Multiplicative.ofAdd (QZ.ofZMod 2 1) := by
      have h2 : 2 • Multiplicative.toAdd x = 0 := by
        have := congrArg Multiplicative.toAdd hx2
        simpa [toAdd_pow] using this
      rcases Fin.exists_fin_two.mp (QZ.exists_ofZMod h2) with h0 | h1
      · exfalso
        have h_eq : Multiplicative.toAdd x = 0 := h0.symm.trans (map_zero (QZ.ofZMod 2))
        exact hxne ((Equiv.apply_eq_iff_eq Multiplicative.toAdd).1 (h_eq.trans toAdd_one.symm))
      · exact (congrArg Multiplicative.ofAdd h1).symm
    have h_neg_ne : QZChar.abelianLift ξ (artinMap Gal(Ω / ℚ) (principalIdele negOne)) ≠ 1 :=
      mt (h_sign negOne).1 (by simp [negOne])
    have h_κ_ne : QZChar.abelianLift ξ (artinMap Gal(Ω / ℚ) κU) ≠ 1 := by
      intro h0
      have : QZChar.abelianLift ξ (artinMap Gal(Ω / ℚ) u_neg) =
          QZChar.abelianLift ξ (artinMap Gal(Ω / ℚ) (principalIdele negOne)) := by
        simp [u_neg, map_mul, h0]
      exact h_neg_ne (this.symm.trans h_uneg_one)
    have h_κ_sq : QZChar.abelianLift ξ (artinMap Gal(Ω / ℚ) κU) ^ 2 = 1 := by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (artinMap Gal(Ω / ℚ) κU)
      rw [← hg, QZChar.abelianLift_mk]
      exact h_sq_one g
    have h_σ_ne : QZChar.toHom ξ (CMType.tateRestrict σ) ≠ 1 := by
      intro h0
      change CMType.tateRestrict σ ∈ QZChar.ker ξ at h0
      rw [hξ] at h0
      have h1 : (1 : (ZMod 3)ˣ) = -1 := h0.symm.trans hc2
      exact absurd (congrArg Units.val h1) (by decide)
    exact (h_ord2 _ h_κ_sq h_κ_ne).trans (h_ord2 _ (h_sq_one _) h_σ_ne).symm

section ReflexPositivity

variable (E : Type) [Field E] [CMType E] [Algebra E Ω]
local instance : Algebra (CMType.reflexField E) Ω := CMType.tateReflexAlgebra E

/-- **Unconditional Milne 10.6 / 10.9 strict positivity over the reflex field:**
For EVERY CM field `E` with `[Algebra E Ω]`, every `σ : ℂ ≃+* ℂ` fixing the embedded reflex field
`R = CMType.reflexField E` pointwise, and every Artin preimage `a : (𝔸f R)ˣ` of
`tateRestrictReflex E σ hσ`, the reflex finite norm `f := a.map (reflexFiniteNorm E b)` satisfies
`f * star f = (q : 𝔸f E) * tateCyclotomicIdele E σ` for a **STRICTLY POSITIVE RATIONAL NUMBER**
`q : ℚˣ` (`0 < q.val`). -/
theorem exists_pos_rat_of_reflex_tate
    (b : E →ₐ[ℚ] galoisClosureC E) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ x : CMType.reflexField E, σ (x.val : ℂ) = (x.val : ℂ))
    (a : (𝔸f (CMType.reflexField E))ˣ)
    (ha : artinMap Gal(Ω / CMType.reflexField E) a = CMType.tateRestrictReflex E σ hσ) :
    let f : (𝔸f E)ˣ := a.map (CMType.reflexFiniteNorm E b)
    ∃ q : ℚˣ, 0 < q.val ∧
      f.val * star f.val = (principalIdele (q.map (algebraMap ℚ E).toMonoidHom)).val *
        finAdeleIncl ℚ E (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val := by
  let R := CMType.reflexField E
  let L := galoisClosureC E
  let f : (𝔸f E)ˣ := a.map (CMType.reflexFiniteNorm E b)
  let κU : (𝔸f ℚ)ˣ := (ERH.IntrinsicWeil.cyclotomicUnit σ).map (Ô ℚ).subtype.toMonoidHom
  let u_rat : (𝔸f ℚ)ˣ := a.map (adeleNorm ℚ R) / κU
  obtain ⟨-, ⟨u, hu⟩, -⟩ :=
    CMType.reflexFiniteNorm_represents_tate E b σ (CMType.tateRestrictReflex E σ hσ) rfl a ha
  have hu_eq_rat : principalIdele u = u_rat.map (finAdeleIncl ℚ E).toMonoidHom := by
    have he : u_rat.map (finAdeleIncl ℚ E).toMonoidHom = (f * star f) / CMType.tateCyclotomicIdele E σ := by
      change Units.map _ (_ / _) = _
      rw [map_div]
      congr 1
      exact Units.ext (CMType.reflexFiniteNorm_mul_star E b a.val).symm
    exact hu.trans he.symm
  -- Step 1: Descend `u : Eˣ` to `q : ℚˣ` via Galois invariance in `L = galoisClosureC E`.
  have h_fixed (g : Gal(L / ℚ)) : g (b u.val) = b u.val := by
    apply FaithfulSMul.algebraMap_injective L (𝔸f L)
    have h1 : algebraMap L (𝔸f L) (b u.val) = finAdeleIncl ℚ L u_rat.val := by
      have h_map := congrArg (adeleMap b.toRingHom) (congrArg Units.val hu_eq_rat)
      change adeleMap b.toRingHom (algebraMap E (𝔸f E) u.val) =
        adeleMap b.toRingHom (finAdeleIncl ℚ E u_rat.val) at h_map
      rw [adeleMap_algebraMap] at h_map
      have hcomp : adeleMap b.toRingHom (finAdeleIncl ℚ E u_rat.val) = finAdeleIncl ℚ L u_rat.val := by
        change adeleMap b.toRingHom (adeleMap (algebraMap ℚ E) u_rat.val) =
          adeleMap (algebraMap ℚ L) u_rat.val
        rw [adeleMap_adeleMap]
        exact congrArg (fun f : ℚ →+* L ↦ adeleMap f u_rat.val) (RingHom.ext fun x ↦ by simp)
      exact h_map.trans hcomp
    calc algebraMap L (𝔸f L) (g (b u.val))
        = adeleMap g.toRingHom (algebraMap L (𝔸f L) (b u.val)) :=
          (adeleMap_algebraMap g.toRingHom (b u.val)).symm
      _ = adeleMap g.toRingHom (finAdeleIncl ℚ L u_rat.val) := by rw [h1]
      _ = finAdeleIncl ℚ L u_rat.val := by
          change adeleMap g.toRingHom (adeleMap (algebraMap ℚ L) u_rat.val) =
            adeleMap (algebraMap ℚ L) u_rat.val
          rw [adeleMap_adeleMap]
          exact congrArg (fun f : ℚ →+* L ↦ adeleMap f u_rat.val) (RingHom.ext fun x ↦ by simp)
      _ = algebraMap L (𝔸f L) (b u.val) := h1.symm
  obtain ⟨q_val, hq_L⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (b u.val)).2 h_fixed
  have hq_E : algebraMap ℚ E q_val = u.val := by
    apply b.injective
    simpa using hq_L
  have hq_ne : q_val ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hq_E, h0, map_zero])
  let q : ℚˣ := Units.mk0 q_val hq_ne
  have hu_q : u = q.map (algebraMap ℚ E).toMonoidHom := Units.ext hq_E.symm
  have hq_idele : principalIdele q = u_rat := by
    apply Units.ext
    apply adeleMap_injective (algebraMap ℚ E)
    have h1 := congrArg Units.val hu_eq_rat
    rw [hu_q] at h1
    change algebraMap E (𝔸f E) (algebraMap ℚ E q.val) = finAdeleIncl ℚ E u_rat.val at h1
    change finAdeleIncl ℚ E (algebraMap ℚ (𝔸f ℚ) q.val) = finAdeleIncl ℚ E u_rat.val
    rw [← h1]
    exact adeleMap_algebraMap (algebraMap ℚ E) q.val
  -- Step 2: Evaluate the mod-3 cyclotomic character on `principalIdele q = a.map (adeleNorm ℚ R) / κU`.
  let _ : Fact (3 : ℕ).Prime := ⟨Nat.prime_three⟩
  obtain ⟨ξ, hξ, h_sign⟩ := artin_reciprocity_cyclotomic (Γ := Gal(Ω / ℚ)) (K := ℚ) (q := 3) ⟨by decide⟩
  have h_art_norm : artinMap Gal(Ω / ℚ) (a.map (adeleNorm ℚ R)) = CMType.tateRestrict σ :=
    artinMap_map_adeleNorm (Γ := Gal(Ω / ℚ)) (Γ' := Gal(Ω / R)) ha (RingHom.id Ω)
      (fun x ↦ by simp) (fun _ ↦ rfl)
  have h_art_q : QZChar.abelianLift ξ (artinMap Gal(Ω / ℚ) (principalIdele q)) = 1 := by
    rw [hq_idele]
    change QZChar.abelianLift ξ (artinMap Gal(Ω / ℚ) (a.map (adeleNorm ℚ R) / κU)) = 1
    rw [map_div, map_div, h_art_norm, QZChar.abelianLift_mk,
      abelianLift_artinMap_cyclotomicUnit_three σ ξ hξ h_sign]
    exact div_self' (QZChar.toHom ξ (CMType.tateRestrict σ))
  have hq_pos : 0 < q.val := by
    have h := (h_sign q).1 h_art_q
    simpa [Algebra.norm_self] using h
  refine ⟨q, hq_pos, ?_⟩
  rw [← hu_q]
  exact congrArg Units.val (div_eq_iff_eq_mul.mp hu.symm)

end ReflexPositivity

/-- **UNCONDITIONAL reflex-field Hasse-norm and unitary-ratio identification with ANY quantified
`W : WeilData E'` of `SingleSigmaCMThetaConjugation` (`carbon-1` + `erh-22`):**
Combines `exists_pos_rat_of_reflex_tate` (`0 < q`), `conjBy_Phi_eq_of_fixes_reflexField`
(`Φ_{conjBy σ} = Φ`), and `exists_tate_weilData_global_ratio_and_unitary` to eliminate `h_im`
completely for every `σ : ℂ ≃+* ℂ` fixing the embedded reflex field `CMType.reflexField (P.E s)`. -/
theorem exists_reflex_weilData_global_ratio_and_unitary (P : Parameters k) (s : ℕ) [Algebra (P.E s) Ω]
    (b : P.E s →ₐ[ℚ] galoisClosureC (P.E s)) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ x : CMType.reflexField (P.E s), σ (x.val : ℂ) = (x.val : ℂ))
    (W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding))
    (hsd : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)
          _ _ W z) :
    let _ : Algebra (CMType.reflexField (P.E s)) Ω := CMType.tateReflexAlgebra (P.E s)
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    let jW : P.E s := @WeilData.j E' _ _ W
    let αW : (𝔸f (P.E s))ˣ := @WeilData.α E' _ _ W
    ∃ (a : (𝔸f (CMType.reflexField (P.E s)))ˣ) (q : ℚˣ) (r : (P.E s)ˣ) (v : unitary (𝔸f (P.E s))),
      let f : (𝔸f (P.E s))ˣ := a.map (CMType.reflexFiniteNorm (P.E s) b)
      0 < q.val ∧
      artinMap Gal(Ω / CMType.reflexField (P.E s)) a = CMType.tateRestrictReflex (P.E s) σ hσ ∧
      artinMap Gal(Ω / (P.E s)) f = CMType.tateHalfTransfer (P.E s) (CMType.tateRestrict σ) ∧
      jW = (r.val * star r.val) * (((q.val : P.E s)⁻¹) * (WeilData.j : P.E s)) ∧
      (f * P.α s).val = algebraMap (P.E s) (𝔸f (P.E s)) r.val * αW.val * v.val := by
  let _ : Algebra (CMType.reflexField (P.E s)) Ω := CMType.tateReflexAlgebra (P.E s)
  obtain ⟨a, ha, -⟩ := CMType.exists_reflex_representative (P.E s) b σ hσ
  obtain ⟨h_artin, -, -⟩ :=
    CMType.reflexFiniteNorm_represents_tate (P.E s) b σ
      (CMType.tateRestrictReflex (P.E s) σ hσ) rfl a ha
  obtain ⟨q, hq_pos, hf⟩ := exists_pos_rat_of_reflex_tate (P.E s) b σ hσ a ha
  have h_im (w : InfinitePlace (P.E s)) :
      0 < (@PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ).toPlaceEmbedding w
        ((q.map (algebraMap ℚ (P.E s)).toMonoidHom).val⁻¹ * (WeilData.j : P.E s))).im := by
    rw [conjBy_Phi_eq_of_fixes_reflexField σ hσ w]
    have hq_cast : (q.map (algebraMap ℚ (P.E s)).toMonoidHom).val⁻¹ = ((q.val⁻¹ : ℚ) : P.E s) := by
      simp
    rw [hq_cast, map_mul, map_ratCast, ← Complex.ofReal_ratCast, Complex.im_ofReal_mul]
    exact mul_pos (by exact_mod_cast inv_pos.2 hq_pos) (WeilData.im_pos w)
  obtain ⟨r, v, hj, hα⟩ :=
    exists_tate_weilData_global_ratio_and_unitary P s σ W hsd hf h_im
  exact ⟨a, q, r, v, hq_pos, ha, h_artin, hj, hα⟩

/-- **Exact mod-4 norm rescaling of any positive rational in any CM field with
`[HasPrimitiveRoot5040 E]`:** using `(1 + ζ₄) * star (1 + ζ₄) = 2` and
`(1 - ζ₃) * star (1 - ζ₃) = 3`, every positive rational `q : ℚˣ` (`0 < q.val`) rescales by an
explicit global unit `c : Eˣ` to a positive natural number `m ≡ 1 (mod 4)`. -/
theorem exists_norm_eq_nat_modFour_of_pos_rat {E : Type} [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] (q : ℚˣ) (hq : 0 < q.val) :
    ∃ (c : Eˣ) (m : ℕ), m % 4 = 1 ∧ (q.val : E) * (c.val * star c.val) = (m : E) := by
  -- Step 1: Construct `g₂, g₃ : E` with `g₂ * star g₂ = 2` and `g₃ * star g₃ = 3`.
  obtain ⟨y₄, hy₄⟩ := HasPrimitiveRoot5040.exists_isPrimitiveRoot_of_dvd (E := E) (n := 4) (by decide)
  obtain ⟨y₃, hy₃⟩ := HasPrimitiveRoot5040.exists_isPrimitiveRoot_of_dvd (E := E) (n := 3) (by decide)
  let iE : E := (y₄ : E)
  let ωE : E := (y₃ : E)
  have hi_pow4 : iE ^ 4 = 1 := by
    simpa [iE] using congrArg (algebraMap (𝓞 E) E) hy₄.pow_eq_one
  have hi_sq : iE ^ 2 = -1 := by
    have h0 : (iE ^ 2 - 1) * (iE ^ 2 + 1) = 0 := by linear_combination hi_pow4
    have hne : iE ^ 2 ≠ 1 := fun h1 ↦ by
      have h_int : y₄ ^ 2 = 1 := Subtype.ext (by change (y₄ : E) ^ 2 = 1; exact h1)
      have hdvd := hy₄.dvd_of_pow_eq_one 2 h_int
      omega
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · exact eq_neg_of_add_eq_zero_left h
  have hi_star : star iE = -iE := by
    have h1 : star iE * iE = 1 := by
      have := congrArg (algebraMap (𝓞 E) E) (star_mul_self_of_isPrimitiveRoot (by decide) hy₄)
      simpa [iE] using this
    have h2 : (-iE) * iE = 1 := by linear_combination -hi_sq
    have hi_ne : iE ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h1; exact zero_ne_one h1
    exact mul_right_cancel₀ hi_ne (h1.trans h2.symm)
  have hg₂_norm : (1 + iE) * star (1 + iE) = (2 : E) := by
    rw [star_add, star_one, hi_star]
    linear_combination -hi_sq
  have hg₂_ne : (1 + iE : E) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hg₂_norm
    exact two_ne_zero hg₂_norm.symm
  have hω_pow3 : ωE ^ 3 = 1 := by
    simpa [ωE] using congrArg (algebraMap (𝓞 E) E) hy₃.pow_eq_one
  have hω_ne1 : ωE ≠ 1 := fun h1 ↦ by
    have h_int : y₃ ^ 1 = 1 := by rw [pow_one]; exact Subtype.ext h1
    have hdvd := hy₃.dvd_of_pow_eq_one 1 h_int
    omega
  have hω_sum : ωE ^ 2 + ωE + 1 = 0 := by
    have h0 : (ωE - 1) * (ωE ^ 2 + ωE + 1) = 0 := by linear_combination hω_pow3
    exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hω_ne1)
  have hω_star : star ωE = ωE ^ 2 := by
    have h1 : star ωE * ωE = 1 := by
      have := congrArg (algebraMap (𝓞 E) E) (star_mul_self_of_isPrimitiveRoot (by decide) hy₃)
      simpa [ωE] using this
    have h2 : ωE ^ 2 * ωE = 1 := by linear_combination hω_pow3
    have hω_ne : ωE ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h1; exact zero_ne_one h1
    exact mul_right_cancel₀ hω_ne (h1.trans h2.symm)
  have hg₃_norm : (1 - ωE) * star (1 - ωE) = (3 : E) := by
    rw [star_sub, star_one, hω_star]
    linear_combination -hω_sum + hω_pow3
  have hg₃_ne : (1 - ωE : E) ≠ 0 := sub_ne_zero.2 hω_ne1.symm
  -- Step 2: Clear the denominator of `q`, remove powers of `2` via `(1 + iE)⁻¹`, and fix mod 4 via `1 - ωE`.
  have hnum_pos : 0 < q.val.num := Rat.num_pos.2 hq
  let N : ℕ := q.val.num.toNat * q.val.den
  have hN_ne : N ≠ 0 := mul_ne_zero (by omega) q.val.den_nz
  have hq_N : (q.val : E) * ((q.val.den : E) * star (q.val.den : E)) = (N : E) := by
    have hq_rat : q.val * ((q.val.den : ℚ) * (q.val.den : ℚ)) = (N : ℚ) := by
      have hnum : (q.val.num.toNat : ℚ) = (q.val.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
      have hden_ne : (q.val.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.val.den_nz
      calc q.val * ((q.val.den : ℚ) * (q.val.den : ℚ))
          = (q.val * (q.val.den : ℚ)) * (q.val.den : ℚ) := by ring
        _ = (q.val.num : ℚ) * (q.val.den : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (N : ℚ) := by simp [N, hnum]
    rw [star_natCast]
    exact_mod_cast hq_rat
  let e : ℕ := N.factorization 2
  let M : ℕ := ordCompl[2] N
  have hN_fact : 2 ^ e * M = N := Nat.ordProj_mul_ordCompl_eq_self N 2
  have hM_odd : ¬ 2 ∣ M := Nat.not_dvd_ordCompl Nat.prime_two hN_ne
  let c₀ : E := (q.val.den : E) * (1 + iE)⁻¹ ^ e
  have hc₀_ne : c₀ ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 q.val.den_nz) (pow_ne_zero e (inv_ne_zero hg₂_ne))
  have hc₀_norm : (q.val : E) * (c₀ * star c₀) = (M : E) := by
    have h2_inv : ((1 + iE)⁻¹ ^ e) * star ((1 + iE)⁻¹ ^ e) = ((2 : E) ^ e)⁻¹ := by
      rw [star_pow, star_inv₀, ← mul_pow, ← mul_inv, hg₂_norm, inv_pow]
    have h2e_ne : (2 : E) ^ e ≠ 0 := pow_ne_zero e two_ne_zero
    calc (q.val : E) * (c₀ * star c₀)
        = ((q.val : E) * ((q.val.den : E) * star (q.val.den : E))) *
            (((1 + iE)⁻¹ ^ e) * star ((1 + iE)⁻¹ ^ e)) := by
          simp only [c₀, star_mul']
          ring
      _ = (N : E) * ((2 : E) ^ e)⁻¹ := by rw [hq_N, h2_inv]
      _ = ((2 : E) ^ e * (M : E)) * ((2 : E) ^ e)⁻¹ := by
          rw [← hN_fact, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = (M : E) := by field_simp [h2e_ne]
  have hM_mod4 : M % 4 = 1 ∨ M % 4 = 3 := by omega
  rcases hM_mod4 with h1 | h3
  · exact ⟨Units.mk0 c₀ hc₀_ne, M, h1, hc₀_norm⟩
  · refine ⟨Units.mk0 (c₀ * (1 - ωE)) (mul_ne_zero hc₀_ne hg₃_ne), 3 * M, by omega, ?_⟩
    calc (q.val : E) * ((c₀ * (1 - ωE)) * star (c₀ * (1 - ωE)))
        = ((q.val : E) * (c₀ * star c₀)) * ((1 - ωE) * star (1 - ωE)) := by
          rw [star_mul']
          ring
      _ = (M : E) * (3 : E) := by rw [hc₀_norm, hg₃_norm]
      _ = ((3 * M : ℕ) : E) := by push_cast; ring

section ReflexWeilData

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  (P : Parameters k) (s : ℕ) [Algebra (P.E s) Ω]
local instance : Algebra (CMType.reflexField (P.E s)) Ω := CMType.tateReflexAlgebra (P.E s)

/-- **UNCONDITIONAL construction of the canonical reflex-norm `WeilData E'` for every
reflex-fixing `σ : ℂ ≃+* ℂ` and every Artin preimage `a` over `CMType.reflexField (P.E s)`
(`EF-PLAN-001` Lane CONJUGATION deliverable `carbon-1 → carbon-30`):**
Produces an explicit global scalar `c : (P.E s)ˣ`, an explicit integer `m : ℕ` with `m % 4 = 1`,
the normalized reflex-norm finite idele `f_norm = principalIdele c * a.map (reflexFiniteNorm b)`
(having exact Artin symbol `CMType.tateHalfTransfer (P.E s) (CMType.tateRestrict σ)`), AND an
actual `W_tate : WeilData E'` with `W_tate.j = (m : P.E s)⁻¹ * WeilData.j` and
`W_tate.α = f_norm * P.α s` satisfying BOTH the `selfDualAddChar` conjugation law AND the
all-rank `stdLattice.semichar` conjugation law with `b = 1`. -/
theorem exists_reflex_tate_weilData
    (b : P.E s →ₐ[ℚ] galoisClosureC (P.E s)) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ x : CMType.reflexField (P.E s), σ (x.val : ℂ) = (x.val : ℂ))
    (a : (𝔸f (CMType.reflexField (P.E s)))ˣ)
    (ha : artinMap Gal(Ω / CMType.reflexField (P.E s)) a = CMType.tateRestrictReflex (P.E s) σ hσ) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    ∃ (c : (P.E s)ˣ) (m : ℕ) (W_tate : WeilData E'),
      let f_norm : (𝔸f (P.E s))ˣ := principalIdele c * a.map (CMType.reflexFiniteNorm (P.E s) b)
      m % 4 = 1 ∧
      artinMap Gal(Ω / (P.E s)) f_norm = CMType.tateHalfTransfer (P.E s) (CMType.tateRestrict σ) ∧
      f_norm.val * star f_norm.val =
        (m : 𝔸f (P.E s)) * finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val ∧
      (@WeilData.j E' _ _ W_tate : P.E s) = (m : P.E s)⁻¹ * (WeilData.j : P.E s) ∧
      (@WeilData.α E' _ _ W_tate : (𝔸f (P.E s))ˣ) = f_norm * P.α s ∧
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W_tate z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W_tate _ x) := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  let f : (𝔸f (P.E s))ˣ := a.map (CMType.reflexFiniteNorm (P.E s) b)
  obtain ⟨h_artin_f, -, -⟩ :=
    CMType.reflexFiniteNorm_represents_tate (P.E s) b σ
      (CMType.tateRestrictReflex (P.E s) σ hσ) rfl a ha
  obtain ⟨q, hq_pos, hf_q⟩ := exists_pos_rat_of_reflex_tate (P.E s) b σ hσ a ha
  obtain ⟨c, m, hm_mod4, hqc_eq⟩ := exists_norm_eq_nat_modFour_of_pos_rat (E := P.E s) q hq_pos
  have hm_pos : 0 < m := by omega
  have hm_ne : (m : P.E s) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
  let f_norm : (𝔸f (P.E s))ˣ := principalIdele c * f
  have h_artin_norm :
      artinMap Gal(Ω / (P.E s)) f_norm = CMType.tateHalfTransfer (P.E s) (CMType.tateRestrict σ) := by
    have hc_mem : principalIdele c ∈ (artinMap Gal(Ω / (P.E s))).ker := by
      rw [artin_ker_eq_principal_closure (P.E s)]
      exact Subgroup.le_topologicalClosure _ (show principalIdele c ∈ principalIdele.range from ⟨c, rfl⟩)
    rw [show f_norm = principalIdele c * f from rfl, map_mul, MonoidHom.mem_ker.1 hc_mem, one_mul]
    exact h_artin_f
  set κ : 𝔸f (P.E s) := finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val
  have hf_norm_eq : f_norm.val * star f_norm.val = (m : 𝔸f (P.E s)) * κ := by
    have hc_star : (principalIdele c).val * star (principalIdele c).val =
        algebraMap (P.E s) (𝔸f (P.E s)) (c.val * star c.val) := by
      change algebraMap (P.E s) (𝔸f (P.E s)) c.val * star (algebraMap (P.E s) (𝔸f (P.E s)) c.val) = _
      rw [star_algebraMap_finAdele, ← map_mul]
    have hqm : algebraMap (P.E s) (𝔸f (P.E s)) (c.val * star c.val) *
        (principalIdele (q.map (algebraMap ℚ (P.E s)).toMonoidHom)).val = (m : 𝔸f (P.E s)) := by
      change algebraMap (P.E s) (𝔸f (P.E s)) (c.val * star c.val) *
        algebraMap (P.E s) (𝔸f (P.E s)) (q.val : P.E s) = (m : 𝔸f (P.E s))
      rw [← map_mul, mul_comm, hqc_eq, map_natCast]
    calc f_norm.val * star f_norm.val
        = ((principalIdele c).val * star (principalIdele c).val) * (f.val * star f.val) := by
          simp only [f_norm, Units.val_mul, star_mul']
          ring
      _ = algebraMap (P.E s) (𝔸f (P.E s)) (c.val * star c.val) *
            ((principalIdele (q.map (algebraMap ℚ (P.E s)).toMonoidHom)).val * κ) := by
          rw [hc_star, hf_q]
      _ = (algebraMap (P.E s) (𝔸f (P.E s)) (c.val * star c.val) *
            (principalIdele (q.map (algebraMap ℚ (P.E s)).toMonoidHom)).val) * κ := by ring
      _ = (m : 𝔸f (P.E s)) * κ := by rw [hqm]
  have hκ_val (w : FinPlace (P.E s)) : Valued.v (κ w) = 1 := by
    let κU : (𝔸f (P.E s))ˣ := (ERH.IntrinsicWeil.cyclotomicUnit σ).map
      ((finAdeleIncl ℚ (P.E s)).comp (Ô ℚ).subtype).toMonoidHom
    have hle : Valued.v (κ w) ≤ 1 :=
      mem_Ô.1 ((adeleMap_mem_Ô (algebraMap ℚ (P.E s))).2 (ERH.IntrinsicWeil.cyclotomicUnit σ).val.2) w
    have hinv : Valued.v (κU⁻¹.val w) ≤ 1 :=
      mem_Ô.1 ((adeleMap_mem_Ô (algebraMap ℚ (P.E s))).2 (ERH.IntrinsicWeil.cyclotomicUnit σ)⁻¹.val.2) w
    have hmul : Valued.v (κ w) * Valued.v (κU⁻¹.val w) = 1 := by
      rw [← map_mul]
      change Valued.v ((κU * κU⁻¹).val w) = 1
      rw [mul_inv_cancel]
      exact map_one _
    exact le_antisymm hle (calc (1 : _) = _ := hmul.symm
      _ ≤ Valued.v (κ w) * 1 := mul_le_mul' le_rfl hinv
      _ = Valued.v (κ w) := mul_one _)
  have h_adele_eq :
      algebraMap (P.E s) (𝔸f (P.E s)) ((m : P.E s)⁻¹ * (WeilData.j : P.E s)) *
          (f_norm * P.α s).val * star (f_norm * P.α s).val =
        κ * (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
          (P.α s).val * star (P.α s).val) := by
    have hm_inv : algebraMap (P.E s) (𝔸f (P.E s)) (m : P.E s)⁻¹ * (m : 𝔸f (P.E s)) = 1 := by
      rw [← map_natCast (algebraMap (P.E s) (𝔸f (P.E s))) m, ← map_mul,
        inv_mul_cancel₀ hm_ne, map_one]
    calc algebraMap (P.E s) (𝔸f (P.E s)) ((m : P.E s)⁻¹ * (WeilData.j : P.E s)) *
            (f_norm * P.α s).val * star (f_norm * P.α s).val
        = (algebraMap (P.E s) (𝔸f (P.E s)) (m : P.E s)⁻¹ * (f_norm.val * star f_norm.val)) *
            (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
              (P.α s).val * star (P.α s).val) := by
          simp only [map_mul, Units.val_mul, star_mul']
          ring
      _ = (algebraMap (P.E s) (𝔸f (P.E s)) (m : P.E s)⁻¹ * (m : 𝔸f (P.E s))) * κ *
            (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
              (P.α s).val * star (P.α s).val) := by
          rw [hf_norm_eq]
          ring
      _ = κ * (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
            (P.α s).val * star (P.α s).val) := by
          rw [hm_inv, one_mul]
  let k_q : ℕ := (m - 1) / 4
  have hm_eq : m = 4 * k_q + 1 := by omega
  let : HasPrimitiveRoot5040 E' := (inferInstance : HasPrimitiveRoot5040 (P.E s))
  let : SplittingChar E' := (ERH.IntrinsicWeil.nonempty_splittingChar_conjBy P s σ).some
  have h_traceOne_int : IsIntegral ℤ ((1 - ((m : P.E s)⁻¹ * (WeilData.j : P.E s))⁻¹) / 2) := by
    have h_decomp : (1 - ((m : P.E s)⁻¹ * (WeilData.j : P.E s))⁻¹) / 2 =
        (m : P.E s) * ((1 - (WeilData.j : P.E s)⁻¹) / 2) - ((2 * k_q : ℕ) : P.E s) := by
      have hm_cast : (m : P.E s) = 4 * (k_q : P.E s) + 1 := by exact_mod_cast hm_eq
      rw [mul_inv, inv_inv, hm_cast]
      push_cast
      ring
    rw [h_decomp]
    exact (IsIntegral.mul (isIntegral_natCast m) WeilData.isIntegral_traceOne).sub
      (isIntegral_natCast (2 * k_q))
  have h_self_dual_E (w : FinPlace (P.E s)) :
      Valued.v ((algebraMap (P.E s) (𝔸f (P.E s)) ((m : P.E s)⁻¹ * (WeilData.j : P.E s)) *
          (f_norm * P.α s).val * star (f_norm * P.α s).val) w) =
        WithZero.exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 (P.E s))) : ℤ) := by
    rw [h_adele_eq, finAdele_mul_apply, map_mul, hκ_val w, one_mul]
    exact WeilData.self_dual w
  let W_tate : WeilData E' :=
    { j := ((m : P.E s)⁻¹ * (WeilData.j : P.E s) : P.E s)
      star_j := by
        change star ((m : P.E s)⁻¹ * (WeilData.j : P.E s)) = -((m : P.E s)⁻¹ * (WeilData.j : P.E s))
        rw [star_mul', star_inv₀, star_natCast, WeilData.star_j, mul_neg]
      im_pos w := by
        change 0 < (@PlaceEmbedding.Φ (P.E s) _ (CMType.conjBy σ).toPlaceEmbedding w
          ((m : P.E s)⁻¹ * (WeilData.j : P.E s))).im
        rw [conjBy_Phi_eq_of_fixes_reflexField σ hσ w, map_mul, map_inv₀, map_natCast,
          ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
        exact mul_pos (inv_pos.2 (Nat.cast_pos.2 hm_pos)) (WeilData.im_pos (E := P.E s) w)
      α := (f_norm * P.α s : (𝔸f (P.E s))ˣ)
      self_dual w := h_self_dual_E w
      isIntegral_traceOne := h_traceOne_int
      υ_inert := Cohomology.upsilon_atUniformizer_eq_neg_one (E := E') }
  have hsd (z : 𝔸f (P.E s)) :
      σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W_tate z := by
    change σ (ψf (P.E s) (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
        (P.α s).val * star (P.α s).val * z)) =
      (ψf (P.E s) (algebraMap (P.E s) (𝔸f (P.E s)) ((m : P.E s)⁻¹ * (WeilData.j : P.E s)) *
        (f_norm * P.α s).val * star (f_norm * P.α s).val * z) : ℂ)
    rw [ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit σ (P.E s), h_adele_eq]
    exact congrArg (fun a ↦ (ψf (P.E s) a : ℂ)) (by ring)
  have hsemi : ∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
      σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W_tate _ x := by
    intro n _ x hx
    let trW : P.E s := @WeilData.traceOne E' _ _ W_tate
    let trWA : 𝔸f (P.E s) := @stdLattice.traceOneAdele E' _ _ W_tate
    have h_tr_diff : trW - (WeilData.traceOne : P.E s) =
        -((2 * k_q : ℕ) : P.E s) * (WeilData.j : P.E s)⁻¹ := by
      change (1 - ((m : P.E s)⁻¹ * (WeilData.j : P.E s))⁻¹) / 2 - (1 - (WeilData.j : P.E s)⁻¹) / 2 = _
      have hm_cast : (m : P.E s) = 4 * (k_q : P.E s) + 1 := by exact_mod_cast hm_eq
      rw [mul_inv, inv_inv, hm_cast]
      push_cast
      ring
    have hj_inv_int : IsIntegral ℤ (WeilData.j : P.E s)⁻¹ := by
      have h1 : (WeilData.j : P.E s)⁻¹ = 1 - (1 + 1) * ((1 - (WeilData.j : P.E s)⁻¹) / 2) := by ring
      rw [h1]
      exact isIntegral_one.sub ((isIntegral_one.add isIntegral_one).mul WeilData.isIntegral_traceOne)
    have h_diff_mem : (trWA - (stdLattice.traceOneAdele : 𝔸f (P.E s))) * stdLattice.half ∈ Ô (P.E s) := by
      have h_eq : (trWA - (stdLattice.traceOneAdele : 𝔸f (P.E s))) * stdLattice.half =
          algebraMap (P.E s) (𝔸f (P.E s)) (-(k_q : P.E s) * (WeilData.j : P.E s)⁻¹) := by
        change (algebraMap (P.E s) (𝔸f (P.E s)) trW -
          algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.traceOne : P.E s)) *
          algebraMap (P.E s) (𝔸f (P.E s)) (2⁻¹ : P.E s) = _
        rw [← map_sub, ← map_mul, h_tr_diff]
        congr 1
        push_cast
        ring
      rw [h_eq]
      exact algebraMap_mem_Ô.2 (IsIntegral.mul (IsIntegral.neg (isIntegral_natCast k_q)) hj_inv_int)
    have h_dot_mem : star x ⬝ᵥ x ∈ Ô (P.E s) := stdLattice.star_dotProduct_mem hx hx
    let z_diff : 𝔸f (P.E s) := (trWA - (stdLattice.traceOneAdele : 𝔸f (P.E s))) * stdLattice.half * (star x ⬝ᵥ x)
    let z_src : 𝔸f (P.E s) := (stdLattice.traceOneAdele : 𝔸f (P.E s)) * stdLattice.half * (star x ⬝ᵥ x)
    let z_tgt : 𝔸f (P.E s) := trWA * stdLattice.half * (star x ⬝ᵥ x)
    let z_diff' : 𝔸f E' := z_diff
    let z_src' : 𝔸f E' := z_src
    let z_tgt' : 𝔸f E' := z_tgt
    have h_o_mem : z_diff' ∈ Ô E' := (Ô (P.E s)).mul_mem h_diff_mem h_dot_mem
    have h_sd_mem : @stdLattice.selfDualAddChar E' _ _ W_tate z_diff' = 1 :=
      @stdLattice.selfDualAddChar_eq_one_of_mem E' _ _ W_tate _ h_o_mem
    have h_arg : z_tgt' = z_src' + z_diff' := by
      change z_tgt = z_src + z_diff
      dsimp only [z_tgt, z_src, z_diff]
      ring
    have h_hsd : σ (stdLattice.selfDualAddChar (P.E s) z_src) =
        @stdLattice.selfDualAddChar E' _ _ W_tate z_src' := hsd z_src
    change σ (stdLattice.selfDualAddChar (P.E s) z_src) =
      @stdLattice.selfDualAddChar E' _ _ W_tate z_tgt'
    rw [h_hsd, h_arg, AddChar.map_add_eq_mul, h_sd_mem, mul_one]
  exact ⟨c, m, W_tate, hm_mod4, h_artin_norm, hf_norm_eq, rfl, rfl, hsd, hsemi⟩

end ReflexWeilData

end QuantifiedWeilDataComparison

section BottomReflexRawWeilData

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- An embedding `ψ : P.E s →ₐ[ℚ] galoisClosureC (P.E s)` belongs to `CMType.marks (P.E s)` if and
only if its image of `P.rE s = algebraMap P.F (P.E s) P.rF` in `ℂ` has strictly positive imaginary
part. -/
lemma mem_marks_iff_rE_im_pos (P : Parameters k) (s : ℕ)
    (ψ : P.E s →ₐ[ℚ] galoisClosureC (P.E s)) :
    ψ ∈ CMType.marks (P.E s) ↔
      0 < (((galoisClosureC (P.E s)).val.comp ψ) (P.rE s)).im := by
  constructor
  · rintro ⟨v, rfl⟩
    have hcomp : ((galoisClosureC (P.E s)).val.comp (toGaloisClosureC (P.E s) (Φ v))) (P.rE s) =
        Φ v (P.rE s) := rfl
    rw [hcomp]
    exact P.phi_rE_im_pos s v
  · intro him
    let φ : P.E s →+* ℂ := ((galoisClosureC (P.E s)).val.comp ψ).toRingHom
    let v : P.Φ s := InfinitePlace.mk φ
    have hφ : φ = Φ v := P.embOfPlace_eq_of_mk_eq s rfl him
    refine ⟨v, AlgHom.ext fun x ↦ (galoisClosureC (P.E s)).val.injective ?_⟩
    change Φ v x = φ x
    exact hφ.symm ▸ rfl

/-- **Base-field descent of the stage-`s` reflex finite norm (`erh-31` check record 56):**
because `CMType (P.E s)` is the lift of the bottom CM type of `P.F = k(√-δ)`, every value of
`CMType.reflexFiniteNorm (P.E s) b` descends unconditionally to the bottom field `𝔸f P.F` via
`finAdeleIncl P.F (P.E s)`. -/
theorem reflexFiniteNorm_mem_range_finAdeleIncl_F (P : Parameters k) (s : ℕ)
    (b : P.E s →ₐ[ℚ] galoisClosureC (P.E s)) (x : 𝔸f (CMType.reflexField (P.E s))) :
    CMType.reflexFiniteNorm (P.E s) b x ∈ Set.range (finAdeleIncl P.F (P.E s)) := by
  let L := galoisClosureC (P.E s)
  let ιF : P.F →ₐ[ℚ] P.E s := IsScalarTower.toAlgHom ℚ P.F (P.E s)
  let bF : P.F →ₐ[ℚ] L := b.comp ιF
  let : Algebra P.F L := bF.toRingHom.toAlgebra
  let : IsGalois P.F L := IsGalois.tower_top_of_isGalois ℚ P.F L
  have h_fixed : ∀ g : Gal(L / P.F),
      adeleMap (g.restrictScalars ℚ).toRingHom (CMType.reflexFiniteProduct (P.E s) b x) =
        CMType.reflexFiniteProduct (P.E s) b x := by
    intro g
    let gQ : Gal(L / ℚ) := g.restrictScalars ℚ
    have hg_rE : gQ (b (P.rE s)) = b (P.rE s) := by
      change g (bF P.rF) = bF P.rF
      exact g.commutes P.rF
    have hg_symm_rE : gQ.symm (b (P.rE s)) = b (P.rE s) :=
      gQ.symm_apply_eq.2 hg_rE.symm
    have h_map {h : Gal(L / ℚ)} (hh : h.symm (b (P.rE s)) = b (P.rE s))
        {j : CMType.reflexField (P.E s) →ₐ[ℚ] L}
        (hj : j ∈ CMType.inverseMarks (P.E s) b) :
        h.toAlgHom.comp j ∈ CMType.inverseMarks (P.E s) b := by
      obtain ⟨t, ht, rfl⟩ := (CMType.mem_inverseMarks (P.E s) b).1 hj
      refine (CMType.mem_inverseMarks (P.E s) b).2 ⟨t * h⁻¹, ?_, AlgHom.ext fun _ ↦ rfl⟩
      rw [mem_marks_iff_rE_im_pos] at ht ⊢
      have heq : ((t * h⁻¹).toAlgHom.comp b) (P.rE s) = (t.toAlgHom.comp b) (P.rE s) := by
        change t (h.symm (b (P.rE s))) = t (b (P.rE s))
        rw [hh]
      simpa only [AlgHom.comp_apply, heq] using ht
    have h_stable (j : CMType.reflexField (P.E s) →ₐ[ℚ] L) :
        j ∈ CMType.inverseMarks (P.E s) b ↔
          gQ.toAlgHom.comp j ∈ CMType.inverseMarks (P.E s) b := by
      refine ⟨h_map hg_symm_rE, fun hj ↦ ?_⟩
      have h_inv : gQ.symm.toAlgHom.comp (gQ.toAlgHom.comp j) ∈ CMType.inverseMarks (P.E s) b :=
        h_map (by simpa using hg_rE) hj
      have h_id : gQ.symm.toAlgHom.comp (gQ.toAlgHom.comp j) = j :=
        AlgHom.ext fun z ↦ gQ.symm_apply_apply _
      rwa [h_id] at h_inv
    let pe : (CMType.reflexField (P.E s) →ₐ[ℚ] L) ≃ (CMType.reflexField (P.E s) →ₐ[ℚ] L) :=
      { toFun := fun j ↦ gQ.toAlgHom.comp j
        invFun := fun j ↦ gQ.symm.toAlgHom.comp j
        left_inv := fun _ ↦ AlgHom.ext fun _ ↦ gQ.symm_apply_apply _
        right_inv := fun _ ↦ AlgHom.ext fun _ ↦ gQ.apply_symm_apply _ }
    simp only [CMType.reflexFiniteProduct, MonoidHom.finsetProd_apply, RingHom.toMonoidHom_eq_coe,
      map_prod]
    exact Finset.prod_equiv pe (fun j ↦ h_stable j)
      (fun j _ ↦ adeleMap_adeleMap gQ.toRingHom j.toRingHom x)
  obtain ⟨y, hy⟩ := (mem_range_finAdeleIncl_iff (K := P.F) (L := L)).2 fun g ↦ h_fixed g
  refine ⟨y, adeleMap_injective b.toRingHom ?_⟩
  rw [CMType.apply_reflexFiniteNorm, ← hy]
  change adeleMap b.toRingHom (adeleMap (algebraMap P.F (P.E s)) y) = adeleMap bF.toRingHom y
  rw [adeleMap_adeleMap]
  rfl

/-- The descended bottom-field reflex finite norm `𝔸f (CMType.reflexField (P.E s)) →* 𝔸f P.F`
satisfying `finAdeleIncl P.F (P.E s) ∘ bottomReflexFiniteNorm = CMType.reflexFiniteNorm`. -/
def bottomReflexFiniteNorm (P : Parameters k) (s : ℕ)
    (b : P.E s →ₐ[ℚ] galoisClosureC (P.E s)) :
    𝔸f (CMType.reflexField (P.E s)) →* 𝔸f P.F where
  toFun x := (reflexFiniteNorm_mem_range_finAdeleIncl_F P s b x).choose
  map_one' := adeleMap_injective (algebraMap P.F (P.E s))
    ((reflexFiniteNorm_mem_range_finAdeleIncl_F P s b 1).choose_spec.trans (by simp))
  map_mul' x y := adeleMap_injective (algebraMap P.F (P.E s)) (by
    change finAdeleIncl P.F (P.E s) _ = finAdeleIncl P.F (P.E s) (_ * _)
    rw [(reflexFiniteNorm_mem_range_finAdeleIncl_F P s b (x * y)).choose_spec, map_mul, map_mul,
      (reflexFiniteNorm_mem_range_finAdeleIncl_F P s b x).choose_spec,
      (reflexFiniteNorm_mem_range_finAdeleIncl_F P s b y).choose_spec])

@[simp]
theorem finAdeleIncl_bottomReflexFiniteNorm (P : Parameters k) (s : ℕ)
    (b : P.E s →ₐ[ℚ] galoisClosureC (P.E s)) (x : 𝔸f (CMType.reflexField (P.E s))) :
    finAdeleIncl P.F (P.E s) (bottomReflexFiniteNorm P s b x) =
      CMType.reflexFiniteNorm (P.E s) b x :=
  (reflexFiniteNorm_mem_range_finAdeleIncl_F P s b x).choose_spec

/-- **General-`σ` raw-one-sided `WeilData` constructor from any base-field norm-and-positivity
pair `(π₀, b₀)`:** for EVERY `σ : ℂ ≃+* ℂ` (whether reflex-fixing or moving the bottom CM type)
and EVERY `(π₀ : P.Fˣ, b₀ : (𝔸f P.F)ˣ)` satisfying the base norm equation
`b₀ * star b₀ = κ_σ * π₀` and positivity `∀ φF, 0 < (φF P.rF).im → 0 < (σ (φF (π₀⁻¹ * P.j₀))).im`,
constructs `(b_F : P.Fˣ, π_σ : 𝓞 P.F, π_u : P.Fˣ, b₁ : (𝔸f P.F)ˣ, W : WeilData E')` with
`b₁ = principalIdele b_F * b₀` discharging ALL FIVE arithmetic/character/semicharacter clauses of
`ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt` PLUS `selfDualAddChar`, all-rank `semichar`,
`(4 : 𝓞 P.F) ∣ π_σ - 1`, and `ERH.VacuumDescent.uniformGaussianRate P`. -/
theorem exists_rawOneSided_weilData_of_baseField_norm_pos
    (P : Parameters k) (s : ℕ) (σ : ℂ ≃+* ℂ)
    {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ}
    (hnorm₀ : b₀.val * star b₀.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
        algebraMap P.F (𝔸f P.F) π₀.val)
    (him₀ : ∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π₀.val⁻¹ * P.j₀))).im) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    ∃ (b_F : P.Fˣ) (π_σ : 𝓞 P.F) (π_u : P.Fˣ) (b₁ : (𝔸f P.F)ˣ) (W : WeilData E'),
      π_u.val = (π_σ : P.F) ∧
      (π_σ : P.F) = π₀.val * b_F.val * star b_F.val ∧
      star (π_σ : P.F) = (π_σ : P.F) ∧
      (4 : 𝓞 P.F) ∣ π_σ - 1 ∧
      b₁ = principalIdele b_F * b₀ ∧
      b₁.val * star b₁.val =
        finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
          algebraMap P.F (𝔸f P.F) π_u.val ∧
      (∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π_u.val⁻¹ * P.j₀))).im) ∧
      (@WeilData.j E' _ _ W : P.E s) =
        (algebraMap P.F (P.E s) π_u.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
      (@WeilData.α E' _ _ W : (𝔸f (P.E s))ˣ) =
        Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₁ * P.α s ∧
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W _ x) ∧
      (∀ w : InfinitePlace (P.E s),
        ERH.VacuumDescent.uniformGaussianRate P ≤
          Real.pi * ((CMType.conjBy σ).toPlaceEmbedding.Φ w (@WeilData.j E' _ _ W)).im) := by
  let Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ :=
    (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.Φ
  have hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w :=
    (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.mk_Φ
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
  let e : P.Φ s ≃ InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ
  have he : ∀ (v : P.Φ s) (x : P.E s), σ (Φ v x) = Φ' (e v) x := fun v x ↦
    (inferInstance : CMType (P.E s)).conjBy_Phi σ v x
  obtain ⟨b_F, π_σ, W, hπ_eq, hπ_real, hπ_four, -, hW_j, hW_α, -, hsd, hsemi, hrate⟩ :=
    ERH.IntrinsicWeil.exists_explicit_stageUniform_actualClass_weilData_conjBy_of_baseField P s σ
      Φ' hmk' e he hnorm₀ him₀
  have hπ_ne : (π_σ : P.F) ≠ 0 := by
    rw [hπ_eq]
    exact mul_ne_zero (mul_ne_zero π₀.ne_zero b_F.ne_zero) (star_ne_zero.2 b_F.ne_zero)
  let π_u : P.Fˣ := Units.mk0 (π_σ : P.F) hπ_ne
  let b₁ : (𝔸f P.F)ˣ := principalIdele b_F * b₀
  have hnorm₁ : b₁.val * star b₁.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
        algebraMap P.F (𝔸f P.F) π_u.val := by
    have hb_star : (principalIdele b_F).val * star (principalIdele b_F).val =
        algebraMap P.F (𝔸f P.F) (b_F.val * star b_F.val) := by
      change algebraMap P.F (𝔸f P.F) b_F.val * star (algebraMap P.F (𝔸f P.F) b_F.val) = _
      rw [star_algebraMap_finAdele, ← map_mul]
    calc b₁.val * star b₁.val
        = ((principalIdele b_F).val * star (principalIdele b_F).val) * (b₀.val * star b₀.val) := by
          simp only [b₁, Units.val_mul, star_mul']
          ring
      _ = algebraMap P.F (𝔸f P.F) (b_F.val * star b_F.val) *
            (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
              algebraMap P.F (𝔸f P.F) π₀.val) := by
          rw [hb_star, hnorm₀]
      _ = finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
            (algebraMap P.F (𝔸f P.F) π₀.val *
              algebraMap P.F (𝔸f P.F) (b_F.val * star b_F.val)) := by ring
      _ = finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
            algebraMap P.F (𝔸f P.F) π_u.val := by
          rw [← map_mul, show π_u.val = (π_σ : P.F) from rfl, hπ_eq, mul_assoc]
  have him₁ : ∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π_u.val⁻¹ * P.j₀))).im := by
    intro φF hφF
    let ψ : P.F →+* ℂ := σ.toRingHom.comp φF
    have h_bs_pos : 0 < ‖ψ b_F.val‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 ((map_ne_zero ψ).2 b_F.ne_zero))
    have h_bs_eq : ψ (b_F.val * star b_F.val) = ((‖ψ b_F.val‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, map_star_complex, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h_decomp : π_u.val⁻¹ * P.j₀ = (b_F.val * star b_F.val)⁻¹ * (π₀.val⁻¹ * P.j₀) := by
      have h1 : π_u.val = π₀.val * (b_F.val * star b_F.val) := by
        change (π_σ : P.F) = _
        rw [hπ_eq, mul_assoc]
      rw [h1, mul_inv]
      ring
    have h_eval : σ (φF (π_u.val⁻¹ * P.j₀)) =
        (((‖ψ b_F.val‖ ^ 2)⁻¹ : ℝ) : ℂ) * σ (φF (π₀.val⁻¹ * P.j₀)) := by
      change ψ (π_u.val⁻¹ * P.j₀) = _
      rw [h_decomp, map_mul, map_inv₀, h_bs_eq, Complex.ofReal_inv]
      rfl
    rw [h_eval, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.2 h_bs_pos) (him₀ φF hφF)
  have hW_α' : (@WeilData.α E' _ _ W : (𝔸f (P.E s))ˣ) =
      Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₁ * P.α s := by
    have h_incl :
        Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₁ =
          principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b_F) *
            Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ := by
      apply Units.ext
      change finAdeleIncl P.F (P.E s) (algebraMap P.F (𝔸f P.F) b_F.val * b₀.val) =
        algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) b_F.val) *
          finAdeleIncl P.F (P.E s) b₀.val
      rw [map_mul, adeleMap_algebraMap]
    rw [h_incl]
    exact hW_α
  exact ⟨b_F, π_σ, π_u, b₁, W, rfl, hπ_eq, hπ_real, hπ_four, rfl, hnorm₁, him₁, hW_j, hW_α',
    hsd, hsemi, hrate⟩

/-- Packages `exists_rawOneSided_weilData_of_baseField_norm_pos` together with a rank-1 jet witness
on the constructed `W` directly into the existential clause of
`ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation` (`IntrinsicWeilObstructions.lean:4740`). -/
theorem exists_isRawOneSidedCMThetaConjAt_of_baseField_norm_pos_and_jet
    (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (σ : ℂ ≃+* ℂ)
    {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ}
    (hnorm₀ : b₀.val * star b₀.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
        algebraMap P.F (𝔸f P.F) π₀.val)
    (him₀ : ∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π₀.val⁻¹ * P.j₀))).im)
    (h_jet : ∀ (b_F : P.Fˣ) (π_σ : 𝓞 P.F)
      (W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)),
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      (π_σ : P.F) = π₀.val * b_F.val * star b_F.val →
      (4 : 𝓞 P.F) ∣ π_σ - 1 →
      (@WeilData.j E' _ _ W : P.E s) =
        (algebraMap P.F (P.E s) (π_σ : P.F))⁻¹ * algebraMap P.F (P.E s) P.j₀ →
      (@WeilData.α E' _ _ W : (𝔸f (P.E s))ˣ) =
        Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom (principalIdele b_F * b₀) * P.α s →
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W z) →
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W _ x) →
      (∀ w : InfinitePlace (P.E s),
        ERH.VacuumDescent.uniformGaussianRate P ≤
          Real.pi * ((CMType.conjBy σ).toPlaceEmbedding.Φ w (@WeilData.j E' _ _ W)).im) →
      ∃ t_raw : InfinitePlace E' → ℂ,
        (∀ w, t_raw w ≠ 0) ∧
        (∀ τ : P.Φ s, Real.log (‖t_raw (placeEquivOfRingEquiv (P.E s) σ τ)‖ ^ 2) =
          μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
        @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
          (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
          (placeEquivOfRingEquiv (P.E s) σ) W t_raw) :
    ∃ (π_u : P.Fˣ) (b₁ : (𝔸f P.F)ˣ)
      (W_raw : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)),
      @ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ_emb σ
        (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
        (placeEquivOfRingEquiv (P.E s) σ) W_raw π_u b₁ := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  obtain ⟨b_F, π_σ, π_u, b₁, W, hπ_u, hπ_eq, -, hπ_four, hb₁, hnorm₁, him₁, hW_j, hW_α,
    hsd, hsemi, hrate⟩ :=
    exists_rawOneSided_weilData_of_baseField_norm_pos P s σ hnorm₀ him₀
  have hW_j' : (@WeilData.j E' _ _ W : P.E s) =
      (algebraMap P.F (P.E s) (π_σ : P.F))⁻¹ * algebraMap P.F (P.E s) P.j₀ := by
    rwa [hπ_u] at hW_j
  have hW_α' : (@WeilData.α E' _ _ W : (𝔸f (P.E s))ˣ) =
      Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom (principalIdele b_F * b₀) * P.α s := by
    rwa [hb₁] at hW_α
  obtain ⟨t_raw, ht_raw, hμ_raw, hJ_raw⟩ :=
    h_jet b_F π_σ W hπ_eq hπ_four hW_j' hW_α' hsd hsemi hrate
  refine ⟨π_u, b₁, W, hnorm₁, him₁, hW_j, hW_α,
    fun z hz ↦ hsemi (fun _ : Unit ↦ z) (fun _ ↦ hz), t_raw, ht_raw, hμ_raw, hJ_raw⟩

section ReflexBottomRaw

variable (P : Parameters k) (s : ℕ) [Algebra (P.E s) Ω]
local instance : Algebra (CMType.reflexField (P.E s)) Ω := CMType.tateReflexAlgebra (P.E s)

/-- **Bottom-field positive-rational norm & positivity of the reflex-norm Tate idele:**
for every reflex-fixing `σ : ℂ ≃+* ℂ` and every Artin preimage `a` over `CMType.reflexField (P.E s)`,
the descended bottom-field idele `b₀ := a.map (bottomReflexFiniteNorm P s b) : (𝔸f P.F)ˣ` satisfies
the exact base-field norm equation `b₀ * star b₀ = κ_σ * q` with `0 < q : ℚˣ` and positivity at
every CM embedding of `P.F`. -/
theorem exists_bottom_pos_rat_of_reflex_tate
    (b : P.E s →ₐ[ℚ] galoisClosureC (P.E s)) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ x : CMType.reflexField (P.E s), σ (x.val : ℂ) = (x.val : ℂ))
    (a : (𝔸f (CMType.reflexField (P.E s)))ˣ)
    (ha : artinMap Gal(Ω / CMType.reflexField (P.E s)) a = CMType.tateRestrictReflex (P.E s) σ hσ) :
    let b₀ : (𝔸f P.F)ˣ := a.map (bottomReflexFiniteNorm P s b)
    ∃ q : ℚˣ,
      0 < q.val ∧
      Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ =
        a.map (CMType.reflexFiniteNorm (P.E s) b) ∧
      b₀.val * star b₀.val =
        finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
          algebraMap P.F (𝔸f P.F) (q.val : P.F) ∧
      (∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im →
        0 < (σ (φF (((q.val : P.F)⁻¹) * P.j₀))).im) := by
  let b₀ : (𝔸f P.F)ˣ := a.map (bottomReflexFiniteNorm P s b)
  obtain ⟨q, hq_pos, hf_q⟩ := exists_pos_rat_of_reflex_tate (P.E s) b σ hσ a ha
  have h_incl : Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ =
      a.map (CMType.reflexFiniteNorm (P.E s) b) :=
    Units.ext (finAdeleIncl_bottomReflexFiniteNorm P s b a.val)
  have hnorm_F : b₀.val * star b₀.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
        algebraMap P.F (𝔸f P.F) (q.val : P.F) := by
    apply adeleMap_injective (algebraMap P.F (P.E s))
    have h_lhs : finAdeleIncl P.F (P.E s) (b₀.val * star b₀.val) =
        (a.map (CMType.reflexFiniteNorm (P.E s) b)).val *
          star (a.map (CMType.reflexFiniteNorm (P.E s) b)).val := by
      rw [map_mul, adeleMap_star]
      have hb : finAdeleIncl P.F (P.E s) b₀.val = (a.map (CMType.reflexFiniteNorm (P.E s) b)).val :=
        congrArg Units.val h_incl
      rw [hb]
    have h_κ : finAdeleIncl P.F (P.E s) (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val) =
        finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val := by
      change adeleMap (algebraMap P.F (P.E s)) (adeleMap (algebraMap ℚ P.F) _) =
        adeleMap (algebraMap ℚ (P.E s)) _
      rw [adeleMap_adeleMap]
      congr 1
    have h_q : finAdeleIncl P.F (P.E s) (algebraMap P.F (𝔸f P.F) (q.val : P.F)) =
        (principalIdele (q.map (algebraMap ℚ (P.E s)).toMonoidHom)).val := by
      rw [adeleMap_algebraMap]
      change algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (q.val : P.F)) =
        algebraMap (P.E s) (𝔸f (P.E s)) (q.val : P.E s)
      rw [map_ratCast]
    change finAdeleIncl P.F (P.E s) (b₀.val * star b₀.val) =
      finAdeleIncl P.F (P.E s) (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
        algebraMap P.F (𝔸f P.F) (q.val : P.F))
    rw [h_lhs, map_mul, h_κ, h_q, hf_q, mul_comm]
  have him_F : ∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im →
      0 < (σ (φF (((q.val : P.F)⁻¹) * P.j₀))).im := by
    intro φF hφF
    obtain ⟨τ, hτ⟩ := New.exists_ringEquiv_extend rfl P.F.val.toRingHom φF
      P.F.val.injective φF.injective
    let φE : P.E s →+* ℂ := τ.toRingHom.comp (Φ (P.basePlaceE s))
    have hφE_F (x : P.F) : φE (algebraMap P.F (P.E s) x) = φF x := by
      change τ (Φ (P.basePlaceE s) (algebraMap P.F (P.E s) x)) = φF x
      rw [P.embOfPlace_basePlaceE s]
      change τ ((IsAlgClosed.lift : P.E s →ₐ[P.F] ℂ) (algebraMap P.F (P.E s) x)) = φF x
      rw [AlgHom.commutes]
      exact hτ x
    let v : P.Φ s := InfinitePlace.mk φE
    have hφE_eq : φE = Φ v :=
      P.embOfPlace_eq_of_mk_eq s rfl (by simpa only [Parameters.rE, hφE_F P.rF] using hφF)
    let w : InfinitePlace (P.E s) := placeEquivOfRingEquiv (P.E s) σ v
    have h_conj : σ (Φ v (algebraMap P.F (P.E s) (((q.val : P.F)⁻¹) * P.j₀))) =
        Φ w (algebraMap P.F (P.E s) (((q.val : P.F)⁻¹) * P.j₀)) := by
      rw [(inferInstance : CMType (P.E s)).conjBy_Phi σ v,
        conjBy_Phi_eq_of_fixes_reflexField σ hσ w]
    have h_alg_j : algebraMap P.F (P.E s) (((q.val : P.F)⁻¹) * P.j₀) =
        ((q.val⁻¹ : ℚ) : P.E s) * (WeilData.j : P.E s) := by
      rw [map_mul, map_inv₀, map_ratCast, Rat.cast_inv]
      rfl
    have h_eq : σ (φF (((q.val : P.F)⁻¹) * P.j₀)) =
        (((q.val⁻¹ : ℚ) : ℝ) : ℂ) * Φ w (WeilData.j : P.E s) := by
      rw [← hφE_F, hφE_eq, h_conj, h_alg_j, map_mul, map_ratCast, Complex.ofReal_ratCast]
    rw [h_eq, Complex.im_ofReal_mul]
    exact mul_pos (by exact_mod_cast inv_pos.2 hq_pos) (WeilData.im_pos (E := P.E s) w)
  exact ⟨q, hq_pos, h_incl, hnorm_F, him_F⟩

/-- **UNCONDITIONAL base-field-descended `RawOneSidedCMThetaConjugation` `WeilData` constructor for
every reflex-fixing `σ : ℂ ≃+* ℂ` (`erh-31` check records 56 & 60; `EF-PLAN-001` Lane CONJUGATION
`carbon-1 → carbon-30`):**
from ANY Artin preimage `a` over `CMType.reflexField (P.E s)` of `tateRestrictReflex (P.E s) σ hσ`,
unconditionally constructs `(b_F : P.Fˣ, π_σ : 𝓞 P.F, π_u : P.Fˣ, b₀ : (𝔸f P.F)ˣ, W_tate : WeilData E')`
satisfying:
1. `b₀ = principalIdele b_F * a.map (bottomReflexFiniteNorm P s b)` in `(𝔸f P.F)ˣ`,
2. exact Tate Artin symbol `artinMap Gal(Ω / (P.E s)) (finAdeleIncl b₀) = tateHalfTransfer σ`,
3. ALL FIVE arithmetic/character/semicharacter clauses of `ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt`
   (`b₀ * star b₀ = κ_σ * π_u`, positivity, `W_tate.j = π_u⁻¹ * j₀`, `W_tate.α = b₀ * P.α s`,
   `hsd`, all-rank `hsemi`), PLUS `(4 : 𝓞 P.F) ∣ π_σ - 1` and `uniformGaussianRate P`! -/
theorem exists_rawOneSided_reflex_tate_weilData
    (b : P.E s →ₐ[ℚ] galoisClosureC (P.E s)) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ x : CMType.reflexField (P.E s), σ (x.val : ℂ) = (x.val : ℂ))
    (a : (𝔸f (CMType.reflexField (P.E s)))ˣ)
    (ha : artinMap Gal(Ω / CMType.reflexField (P.E s)) a = CMType.tateRestrictReflex (P.E s) σ hσ) :
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
    ∃ (b_F : P.Fˣ) (π_σ : 𝓞 P.F) (π_u : P.Fˣ) (b₀ : (𝔸f P.F)ˣ) (W_tate : WeilData E'),
      π_u.val = (π_σ : P.F) ∧
      star (π_σ : P.F) = (π_σ : P.F) ∧
      (4 : 𝓞 P.F) ∣ π_σ - 1 ∧
      b₀ = principalIdele b_F * a.map (bottomReflexFiniteNorm P s b) ∧
      artinMap Gal(Ω / (P.E s)) (Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀) =
        CMType.tateHalfTransfer (P.E s) (CMType.tateRestrict σ) ∧
      b₀.val * star b₀.val =
        finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
          algebraMap P.F (𝔸f P.F) π_u.val ∧
      (∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π_u.val⁻¹ * P.j₀))).im) ∧
      (@WeilData.j E' _ _ W_tate : P.E s) =
        (algebraMap P.F (P.E s) π_u.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
      (@WeilData.α E' _ _ W_tate : (𝔸f (P.E s))ˣ) =
        Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s ∧
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W_tate z) ∧
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W_tate _ x) ∧
      (∀ w : InfinitePlace (P.E s),
        ERH.VacuumDescent.uniformGaussianRate P ≤
          Real.pi * ((CMType.conjBy σ).toPlaceEmbedding.Φ w (@WeilData.j E' _ _ W_tate)).im) := by
  obtain ⟨h_artin_f, -, -⟩ :=
    CMType.reflexFiniteNorm_represents_tate (P.E s) b σ
      (CMType.tateRestrictReflex (P.E s) σ hσ) rfl a ha
  obtain ⟨q, -, h_incl_arith, hnorm_arith, him_arith⟩ :=
    exists_bottom_pos_rat_of_reflex_tate P s b σ hσ a ha
  let π₀ : P.Fˣ := q.map (algebraMap ℚ P.F).toMonoidHom
  have hπ₀_val : π₀.val = (q.val : P.F) := by simp [π₀]
  obtain ⟨b_F, π_σ, π_u, b₀, W_tate, hπ_u, -, hπ_real, hπ_four, hb₀, hnorm₁, him₁, hW_j, hW_α,
    hsd, hsemi, hrate⟩ :=
    exists_rawOneSided_weilData_of_baseField_norm_pos P s σ
      (π₀ := π₀) (b₀ := a.map (bottomReflexFiniteNorm P s b))
      (by simpa only [hπ₀_val] using hnorm_arith)
      (by simpa only [hπ₀_val] using him_arith)
  have h_artin_b₀ :
      artinMap Gal(Ω / (P.E s)) (Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀) =
        CMType.tateHalfTransfer (P.E s) (CMType.tateRestrict σ) := by
    have h_split :
        Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ =
          principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b_F) *
            a.map (CMType.reflexFiniteNorm (P.E s) b) := by
      rw [hb₀, map_mul, h_incl_arith]
      congr 1
      apply Units.ext
      exact adeleMap_algebraMap (algebraMap P.F (P.E s)) b_F.val
    have hc_mem :
        principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b_F) ∈
          (artinMap Gal(Ω / (P.E s))).ker := by
      rw [artin_ker_eq_principal_closure (P.E s)]
      exact Subgroup.le_topologicalClosure _ ⟨Units.map (algebraMap P.F (P.E s)).toMonoidHom b_F, rfl⟩
    rw [h_split, map_mul, MonoidHom.mem_ker.1 hc_mem, one_mul]
    exact h_artin_f
  exact ⟨b_F, π_σ, π_u, b₀, W_tate, hπ_u, hπ_real, hπ_four, hb₀, h_artin_b₀, hnorm₁, him₁,
    hW_j, hW_α, hsd, hsemi, hrate⟩

/-- Packages `exists_rawOneSided_reflex_tate_weilData` directly into the existential clause of
`ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation` for any reflex-fixing `σ : ℂ ≃+* ℂ`, given only
a rank-1 jet witness `(t_raw, ht_raw, hμ_raw, IsRankOneVacuumJetConj)` on `W_tate` (e.g. from
`ERH.IntrinsicWeil.isRankOneVacuumJetConj_of_signedCharts` in `GeometricCMJetConjugation.lean`). -/
theorem exists_isRawOneSidedCMThetaConjAt_of_reflex_tate_and_jet
    (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (b : P.E s →ₐ[ℚ] galoisClosureC (P.E s)) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ x : CMType.reflexField (P.E s), σ (x.val : ℂ) = (x.val : ℂ))
    (a : (𝔸f (CMType.reflexField (P.E s)))ˣ)
    (ha : artinMap Gal(Ω / CMType.reflexField (P.E s)) a = CMType.tateRestrictReflex (P.E s) σ hσ)
    (h_jet : ∀ (b_F : P.Fˣ) (π_σ : 𝓞 P.F) (b₀ : (𝔸f P.F)ˣ)
      (W_tate : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)),
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
      b₀ = principalIdele b_F * a.map (bottomReflexFiniteNorm P s b) →
      artinMap Gal(Ω / (P.E s)) (Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀) =
        CMType.tateHalfTransfer (P.E s) (CMType.tateRestrict σ) →
      (4 : 𝓞 P.F) ∣ π_σ - 1 →
      (@WeilData.j E' _ _ W_tate : P.E s) =
        (algebraMap P.F (P.E s) (π_σ : P.F))⁻¹ * algebraMap P.F (P.E s) P.j₀ →
      (@WeilData.α E' _ _ W_tate : (𝔸f (P.E s))ˣ) =
        Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s →
      (∀ z : 𝔸f (P.E s),
        σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W_tate z) →
      (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
        σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W_tate _ x) →
      (∀ w : InfinitePlace (P.E s),
        ERH.VacuumDescent.uniformGaussianRate P ≤
          Real.pi * ((CMType.conjBy σ).toPlaceEmbedding.Φ w (@WeilData.j E' _ _ W_tate)).im) →
      ∃ t_raw : InfinitePlace E' → ℂ,
        (∀ w, t_raw w ≠ 0) ∧
        (∀ τ : P.Φ s, Real.log (‖t_raw (placeEquivOfRingEquiv (P.E s) σ τ)‖ ^ 2) =
          μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
        @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
          (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
          (placeEquivOfRingEquiv (P.E s) σ) W_tate t_raw) :
    ∃ (π_u : P.Fˣ) (b₀ : (𝔸f P.F)ˣ)
      (W_raw : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding)),
      @ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ_emb σ
        (CMType.conjBy σ).toPlaceEmbedding.Φ (CMType.conjBy σ).toPlaceEmbedding.mk_Φ
        (placeEquivOfRingEquiv (P.E s) σ) W_raw π_u b₀ := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy σ).toPlaceEmbedding
  obtain ⟨b_F, π_σ, π_u, b₀, W_tate, hπ_u, -, hπ_four, hb₀, h_artin, hnorm₁, him₁, hW_j, hW_α,
    hsd, hsemi, hrate⟩ :=
    exists_rawOneSided_reflex_tate_weilData P s b σ hσ a ha
  have hW_j' : (@WeilData.j E' _ _ W_tate : P.E s) =
      (algebraMap P.F (P.E s) (π_σ : P.F))⁻¹ * algebraMap P.F (P.E s) P.j₀ := by
    rwa [hπ_u] at hW_j
  obtain ⟨t_raw, ht_raw, hμ_raw, hJ_raw⟩ :=
    h_jet b_F π_σ b₀ W_tate hb₀ h_artin hπ_four hW_j' hW_α hsd hsemi hrate
  refine ⟨π_u, b₀, W_tate, hnorm₁, him₁, hW_j, hW_α,
    fun z hz ↦ hsemi (fun _ : Unit ↦ z) (fun _ ↦ hz), t_raw, ht_raw, hμ_raw, hJ_raw⟩

end ReflexBottomRaw

end BottomReflexRawWeilData

section HomomorphismAndConjugateReflexDescent

/-! ### Homomorphism laws for `cyclotomicUnit`, reflex-field iff, principal stage-frame transport,
and general-`σ₀` conjugate-CM-type bottom-coset `WeilData` composition -/

private lemma finAdeleIncl_rat_rat (x : 𝔸f ℚ) : finAdeleIncl ℚ ℚ x = x := by
  change adeleMap (RingHom.id ℚ) x = x
  exact adeleMap_id x

private lemma cyclotomicUnit_eq_of_map_ψf {σ : ℂ ≃+* ℂ} {ε : (Ô ℚ)ˣ}
    (hε : ∀ z : 𝔸f ℚ, σ (ψf ℚ z) = ψf ℚ (ε.val.val * z)) :
    ε = ERH.IntrinsicWeil.cyclotomicUnit σ := by
  apply Units.ext
  apply Subtype.ext
  refine eq_of_forall_ψf_mul_eq (E := ℚ) fun t ↦ Subtype.ext ?_
  have h1 := hε t
  have h2 := ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit σ ℚ t
  rw [finAdeleIncl_rat_rat] at h2
  rw [mul_comm t ε.val.val, mul_comm t (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val]
  exact h1.symm.trans h2

@[simp]
theorem cyclotomicUnit_one : ERH.IntrinsicWeil.cyclotomicUnit (1 : ℂ ≃+* ℂ) = 1 :=
  (cyclotomicUnit_eq_of_map_ψf fun z ↦ by simp).symm

theorem cyclotomicUnit_mul (τ σ : ℂ ≃+* ℂ) :
    ERH.IntrinsicWeil.cyclotomicUnit (τ * σ) =
      ERH.IntrinsicWeil.cyclotomicUnit τ * ERH.IntrinsicWeil.cyclotomicUnit σ := by
  refine (cyclotomicUnit_eq_of_map_ψf fun z ↦ ?_).symm
  change τ (σ (ψf ℚ z)) = _
  rw [ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit σ ℚ z, finAdeleIncl_rat_rat,
    ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit τ ℚ _, finAdeleIncl_rat_rat]
  simp only [Units.val_mul, Subring.coe_mul, mul_assoc]

theorem cyclotomicUnit_inv (σ : ℂ ≃+* ℂ) :
    ERH.IntrinsicWeil.cyclotomicUnit σ⁻¹ = (ERH.IntrinsicWeil.cyclotomicUnit σ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← cyclotomicUnit_mul, inv_mul_cancel, cyclotomicUnit_one]

/-- Exact characterization of reflex-field fixation: `σ : ℂ ≃+* ℂ` fixes `CMType.reflexField E`
pointwise if and only if `CMType.conjBy σ` leaves the `PlaceEmbedding` of `E` unchanged. -/
theorem fixes_reflexField_iff_conjBy_eq {E : Type} [Field E] [CMType E] (σ : ℂ ≃+* ℂ) :
    (∀ x : CMType.reflexField E, σ (x.val : ℂ) = (x.val : ℂ)) ↔
      (CMType.conjBy (E := E) σ).toPlaceEmbedding = (inferInstance : CMType E).toPlaceEmbedding := by
  constructor
  · intro hσ
    have hΦ : (CMType.conjBy (E := E) σ).toPlaceEmbedding.Φ =
        (inferInstance : CMType E).toPlaceEmbedding.Φ :=
      funext fun w ↦ conjBy_Phi_eq_of_fixes_reflexField σ hσ w
    rcases h1 : (CMType.conjBy (E := E) σ).toPlaceEmbedding with ⟨Φ₁, mk₁⟩
    rcases h2 : (inferInstance : CMType E).toPlaceEmbedding with ⟨Φ₂, mk₂⟩
    rw [h1, h2] at hΦ
    dsimp only at hΦ
    subst hΦ
    rfl
  · intro hpe
    let L := galoisClosureC E
    let g : Gal(L / ℚ) := σ.toRatAlgEquiv.restrictNormal L
    have hg_val (x : L) : (g x : ℂ) = σ (x : ℂ) :=
      σ.toRatAlgEquiv.restrictNormal_commutes L x
    have hΦ_eq (w : InfinitePlace E) :
        (CMType.conjBy (E := E) σ).toPlaceEmbedding.Φ w = Φ w :=
      congrArg (fun pe : PlaceEmbedding E ↦ pe.Φ w) hpe
    have h_comp_mark (v : InfinitePlace E) :
        g.toAlgHom.comp (toGaloisClosureC E (Φ v)) =
          toGaloisClosureC E (Φ (placeEquivOfRingEquiv E σ v)) := by
      refine AlgHom.ext fun x ↦ Subtype.ext ?_
      change (g (toGaloisClosureC E (Φ v) x) : ℂ) = Φ (placeEquivOfRingEquiv E σ v) x
      rw [hg_val]
      change σ (Φ v x) = Φ (placeEquivOfRingEquiv E σ v) x
      rw [(inferInstance : CMType E).conjBy_Phi σ v x, hΦ_eq]
    have hg_stab : g ∈ CMType.reflexStabilizer E := by
      intro j
      constructor
      · rintro ⟨w, hw⟩
        let v : InfinitePlace E := (placeEquivOfRingEquiv E σ).symm w
        have hgw : g.toAlgHom.comp (toGaloisClosureC E (Φ v)) = toGaloisClosureC E (Φ w) := by
          simpa only [v, Equiv.apply_symm_apply] using h_comp_mark v
        refine ⟨v, AlgHom.ext fun x ↦ g.injective ?_⟩
        exact (AlgHom.congr_fun hgw x).trans (AlgHom.congr_fun hw x)
      · rintro ⟨v, rfl⟩
        exact ⟨placeEquivOfRingEquiv E σ v, (h_comp_mark v).symm⟩
    intro x
    have hgx : g x.val = x.val := x.2 ⟨g, hg_stab⟩
    rw [← hg_val x.val, hgx]

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Transport a rank-1 vacuum-jet conjugation along any `D : WeilDataChange W₁ W₂ r` with `D.u = 1`
(in particular `WeilDataChange.ofPrincipalRescaling`), preserving `‖t₂ w‖` via `‖D.phase w‖ = 1`. -/
theorem transport_rankOneVacuumJetConj_of_u_eq_one
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} {σ : ℂ ≃+* ℂ}
    {Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ}
    {hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w}
    {e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)}
    {W₁ W₂ : WeilData (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)}
    {r : (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)ˣ}
    (D : WeilDataChange W₁ W₂ r) (hu : D.u = 1)
    {t₂ : InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩) → ℂ}
    (h₂ : @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ Φ' hmk' e W₂ t₂) :
    @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ Φ' hmk' e W₁
      (fun w ↦ D.phase w * t₂ w) := by
  let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
  let V₁ : Space E' Unit 1 := letI : WeilData E' := W₁; stdSpace E' Unit
  let V₂ : Space E' Unit 1 := letI : WeilData E' := W₂; stdSpace E' Unit
  have : V₁.IsStd := letI : WeilData E' := W₁; inferInstance
  have : V₂.IsStd := letI : WeilData E' := W₂; inferInstance
  obtain ⟨F₂, hF₂, hJ₂⟩ := h₂
  obtain ⟨c, -, hjet⟩ := D.exists_jetSeriesPi_eq V₁ V₂
  refine ⟨c • D.modelMap V₁ V₂ F₂,
    (@Space.finitePart E' _ _ W₁ Unit _ _ 1 V₁).smul_mem c (D.map_mem_finitePart V₁ V₂ hF₂),
    fun x ↦ ?_⟩
  have hmap := D.map_finVec_of_u_eq_one (V₁ := V₁) (V₂ := V₂) hu x F₂
  have h_rho :
      @Space.ϱ E' _ _ W₁ Unit _ _ 1 V₁ (@finVec E' _ _ W₁ Unit x) (c • D.modelMap V₁ V₂ F₂) =
        c • D.modelMap V₁ V₂
          (@Space.ϱ E' _ _ W₂ Unit _ _ 1 V₂ (@finVec E' _ _ W₂ Unit x) F₂) := by
    rw [map_smul, hmap]
  have h_ser :
      @Space.jetSeriesPi E' _ _ W₁ Unit _ _ 1 V₁ (fun w ↦ D.phase w * t₂ w)
        (@Space.ϱ E' _ _ W₁ Unit _ _ 1 V₁ (@finVec E' _ _ W₁ Unit x) (c • D.modelMap V₁ V₂ F₂)) =
      @Space.jetSeriesPi E' _ _ W₂ Unit _ _ 1 V₂ t₂
        (@Space.ϱ E' _ _ W₂ Unit _ _ 1 V₂ (@finVec E' _ _ W₂ Unit x) F₂) := by
    rw [h_rho, map_smul, ← hjet t₂]
  change ((stdSpace (P.E s) Unit).jetSeriesPi s₀
      ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)).map (σ : ℂ →+* ℂ) = _
  rw [h_ser]
  exact hJ₂ x

/-- **Principal stage-frame transport into `ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt`:**
when a geometric CM frame `W₀ : WeilData E'` descends to a bottom reciprocity pair `(π₀, b₀)` modulo
one stage principal scalar `q : (P.E s)ˣ` (`W₀.j * (q * star q) = π₀⁻¹ * j₀`,
`W₀.α = principalIdele q * finAdeleIncl b₀ * P.α s`) and carries a rank-1 jet witness `t₀`,
transports `(W₀, t₀)` along `WeilDataChange.ofPrincipalRescaling` (`D.u = 1`) directly into
`ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt` without changing `‖t₀ (e τ)‖`. -/
theorem exists_rawOneSided_of_principal_stage_frame
    (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (σ : ℂ ≃+* ℂ)
    {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ} {q : (P.E s)ˣ}
    (W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding))
    (hnorm₀ : b₀.val * star b₀.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
        algebraMap P.F (𝔸f P.F) π₀.val)
    (him₀ : ∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π₀.val⁻¹ * P.j₀))).im)
    (hW₀_j : (show P.E s from @WeilData.j
        (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding) _ _ W₀) *
        (q.val * star q.val) =
      (algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀)
    (hW₀_α : (show (𝔸f (P.E s))ˣ from @WeilData.α
        (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding) _ _ W₀) =
      principalIdele q * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s)
    (hsemi₀ : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar
          (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding)
          Unit _ _ W₀ _ (fun _ ↦ z))
    (ht₀ :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
      ∃ t₀ : InfinitePlace E' → ℂ,
        (∀ w, t₀ w ≠ 0) ∧
        (∀ τ : P.Φ s, Real.log (‖t₀ (placeEquivOfRingEquiv (P.E s) σ τ)‖ ^ 2) =
          μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
        @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ
          (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.Φ
          (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.mk_Φ
          (placeEquivOfRingEquiv (P.E s) σ) W₀ t₀) :
    ∃ (π_u : P.Fˣ) (b₁ : (𝔸f P.F)ˣ)
      (W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding)),
      @ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ_emb σ
        (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.Φ
        (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.mk_Φ
        (placeEquivOfRingEquiv (P.E s) σ) W π_u b₁ := by
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
  obtain ⟨b_F, π_σ, π_u, b₁, W, hπ_u, hπ_eq, -, -, hb₁, hnorm₁, him₁, hW_j, hW_α,
    -, hsemi, -⟩ :=
    exists_rawOneSided_weilData_of_baseField_norm_pos P s σ hnorm₀ him₀
  obtain ⟨t₀, ht₀_ne, hμ₀, hJ₀⟩ := ht₀
  let ι : P.F →+* P.E s := algebraMap P.F (P.E s)
  let cE : (P.E s)ˣ := Units.map ι.toMonoidHom b_F
  let rE : (P.E s)ˣ := cE / q
  let r : E'ˣ := rE
  have hπ_s : ι π_u.val = ι π₀.val * cE.val * star cE.val := by
    rw [hπ_u, hπ_eq, map_mul, map_mul, map_star_CM]
    rfl
  have hj_rel : @WeilData.j E' _ _ W * (r : E') * star (r : E') = @WeilData.j E' _ _ W₀ := by
    change (show P.E s from @WeilData.j E' _ _ W) * rE.val * star rE.val =
      (show P.E s from @WeilData.j E' _ _ W₀)
    dsimp only [rE]
    rw [Units.val_div_eq_div_val, star_div₀, hW_j, hπ_s]
    have hq_ne : q.val * star q.val ≠ 0 := mul_ne_zero q.ne_zero (star_ne_zero.2 q.ne_zero)
    apply mul_right_cancel₀ hq_ne
    rw [hW₀_j]
    have hπ₀_ne : ι π₀.val ≠ 0 := (map_ne_zero ι).2 π₀.ne_zero
    have hc_ne : cE.val ≠ 0 := cE.ne_zero
    have hcs_ne : star cE.val ≠ 0 := star_ne_zero.2 hc_ne
    have hqs_ne : star q.val ≠ 0 := star_ne_zero.2 q.ne_zero
    field_simp [hπ₀_ne, hc_ne, hcs_ne, q.ne_zero, hqs_ne]
    dsimp only [ι]
    ring
  have hα_rel_u : (show (𝔸f (P.E s))ˣ from @WeilData.α E' _ _ W) =
      principalIdele rE * (show (𝔸f (P.E s))ˣ from @WeilData.α E' _ _ W₀) := by
    have hp : Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom (principalIdele b_F) =
        principalIdele cE :=
      Units.ext (adeleMap_algebraMap ι b_F.val)
    rw [hW_α, hb₁, map_mul, hp, hW₀_α]
    dsimp only [rE]
    rw [map_div]
    simp only [← mul_assoc, div_mul_cancel]
  have hα_rel : (@WeilData.α E' _ _ W).val =
      algebraMap E' (𝔸f E') (r : E') * (@WeilData.α E' _ _ W₀).val :=
    congrArg Units.val hα_rel_u
  have hsemi_eq (z : 𝔸f E') (hz : z ∈ Ô E') :
      @stdLattice.semichar E' Unit _ _ W _ (fun _ ↦ z) =
        @stdLattice.semichar E' Unit _ _ W₀ _ (fun _ ↦ z) := by
    have h1 := hsemi (fun _ : Unit ↦ z) (fun _ ↦ hz)
    have h2 := hsemi₀ z hz
    exact h1.symm.trans h2
  let D : WeilDataChange W W₀ r :=
    WeilDataChange.ofPrincipalRescaling W W₀ r hj_rel hα_rel hsemi_eq
  refine ⟨π_u, b₁, W, hnorm₁, him₁, hW_j, hW_α,
    fun z hz ↦ hsemi (fun _ : Unit ↦ z) (fun _ ↦ hz),
    fun w ↦ D.phase w * t₀ w,
    fun w ↦ mul_ne_zero (D.phase_ne_zero w) (ht₀_ne w),
    fun τ ↦ ?_,
    transport_rankOneVacuumJetConj_of_u_eq_one D rfl hJ₀⟩
  let eτ : InfinitePlace E' := placeEquivOfRingEquiv (P.E s) σ τ
  change Real.log (‖D.phase eτ * t₀ eτ‖ ^ 2) = _
  rw [norm_mul, D.norm_phase eτ, one_mul]
  exact hμ₀ τ

/-- Membership in `CMType.marks` for ANY conjugate CM type `E₀ = WithPlaceEmbedding (P.E s)
(CMType.conjBy σ₀).toPlaceEmbedding`: depends ONLY on the image of the bottom element `P.rE s`. -/
lemma mem_marks_conjBy_iff (P : Parameters k) (s : ℕ) (σ₀ : ℂ ≃+* ℂ)
    (ψ : WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding →ₐ[ℚ]
      galoisClosureC (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding)) :
    ψ ∈ CMType.marks (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding) ↔
      0 < (σ₀.symm (((galoisClosureC
        (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding)).val.comp ψ)
          (P.rE s : WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding))).im := by
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding
  constructor
  · rintro ⟨w, rfl⟩
    let v : P.Φ s := (placeEquivOfRingEquiv (P.E s) σ₀).symm w
    have hv : placeEquivOfRingEquiv (P.E s) σ₀ v = w :=
      (placeEquivOfRingEquiv (P.E s) σ₀).apply_symm_apply w
    have hcomp : ((galoisClosureC E₀).val.comp (toGaloisClosureC E₀ (@Φ E₀ _ _ w))) (P.rE s : E₀) =
        σ₀ (Φ v (P.rE s)) := by
      change (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding.Φ w (P.rE s) = σ₀ (Φ v (P.rE s))
      rw [← hv, ← (inferInstance : CMType (P.E s)).conjBy_Phi σ₀ v (P.rE s)]
    rw [hcomp, σ₀.symm_apply_apply]
    exact P.phi_rE_im_pos s v
  · intro him
    let φ : P.E s →+* ℂ := ((galoisClosureC E₀).val.comp ψ).toRingHom
    let φ₀ : P.E s →+* ℂ := σ₀.symm.toRingHom.comp φ
    let v : P.Φ s := InfinitePlace.mk φ₀
    have hφ₀ : φ₀ = Φ v := P.embOfPlace_eq_of_mk_eq s rfl him
    let w : InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) σ₀ v
    refine ⟨w, AlgHom.ext fun x ↦ (galoisClosureC E₀).val.injective ?_⟩
    change (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding.Φ w x = φ x
    rw [← (inferInstance : CMType (P.E s)).conjBy_Phi σ₀ v x, ← hφ₀]
    exact σ₀.apply_symm_apply (φ x)

/-- **General-`σ₀` base-field descent of the conjugate-CM-type reflex finite norm:**
for EVERY automorphism `σ₀ : ℂ ≃+* ℂ` (every bottom CM type of `P.F = k(√-δ)`), every value of
`CMType.reflexFiniteNorm E₀ b` on `E₀ = WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀).toPlaceEmbedding`
descends unconditionally to `𝔸f P.F` via `finAdeleIncl P.F (P.E s)`. -/
theorem reflexFiniteNorm_conjBy_mem_range_finAdeleIncl_F (P : Parameters k) (s : ℕ) (σ₀ : ℂ ≃+* ℂ)
    (b : WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding →ₐ[ℚ]
      galoisClosureC (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding))
    (x : 𝔸f (CMType.reflexField
      (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding))) :
    let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding
    (CMType.reflexFiniteNorm E₀ b x : 𝔸f (P.E s)) ∈ Set.range (finAdeleIncl P.F (P.E s)) := by
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding
  let L := galoisClosureC E₀
  let ιF : P.F →ₐ[ℚ] E₀ := IsScalarTower.toAlgHom ℚ P.F (P.E s)
  let bF : P.F →ₐ[ℚ] L := b.comp ιF
  let : Algebra P.F L := bF.toRingHom.toAlgebra
  let : IsGalois P.F L := IsGalois.tower_top_of_isGalois ℚ P.F L
  have h_fixed : ∀ g : Gal(L / P.F),
      adeleMap (g.restrictScalars ℚ).toRingHom (CMType.reflexFiniteProduct E₀ b x) =
        CMType.reflexFiniteProduct E₀ b x := by
    intro g
    let gQ : Gal(L / ℚ) := g.restrictScalars ℚ
    have hg_rE : gQ (b (P.rE s : E₀)) = b (P.rE s : E₀) := by
      change g (bF P.rF) = bF P.rF
      exact g.commutes P.rF
    have hg_symm_rE : gQ.symm (b (P.rE s : E₀)) = b (P.rE s : E₀) :=
      gQ.symm_apply_eq.2 hg_rE.symm
    have h_map {h : Gal(L / ℚ)} (hh : h.symm (b (P.rE s : E₀)) = b (P.rE s : E₀))
        {j : CMType.reflexField E₀ →ₐ[ℚ] L} (hj : j ∈ CMType.inverseMarks E₀ b) :
        h.toAlgHom.comp j ∈ CMType.inverseMarks E₀ b := by
      obtain ⟨t, ht, rfl⟩ := (CMType.mem_inverseMarks E₀ b).1 hj
      refine (CMType.mem_inverseMarks E₀ b).2 ⟨t * h⁻¹, ?_, AlgHom.ext fun _ ↦ rfl⟩
      rw [mem_marks_conjBy_iff P s σ₀] at ht ⊢
      have heq : ((t * h⁻¹).toAlgHom.comp b) (P.rE s : E₀) = (t.toAlgHom.comp b) (P.rE s : E₀) := by
        change t (h.symm (b (P.rE s : E₀))) = t (b (P.rE s : E₀))
        rw [hh]
      change 0 < (σ₀.symm ((galoisClosureC E₀).val (((t * h⁻¹).toAlgHom.comp b) (P.rE s : E₀)))).im
      rw [heq]
      exact ht
    have h_stable (j : CMType.reflexField E₀ →ₐ[ℚ] L) :
        j ∈ CMType.inverseMarks E₀ b ↔ gQ.toAlgHom.comp j ∈ CMType.inverseMarks E₀ b := by
      refine ⟨h_map hg_symm_rE, fun hj ↦ ?_⟩
      have h_inv : gQ.symm.toAlgHom.comp (gQ.toAlgHom.comp j) ∈ CMType.inverseMarks E₀ b :=
        h_map (by simpa using hg_rE) hj
      have h_id : gQ.symm.toAlgHom.comp (gQ.toAlgHom.comp j) = j :=
        AlgHom.ext fun _ ↦ gQ.symm_apply_apply _
      rwa [h_id] at h_inv
    let pe : (CMType.reflexField E₀ →ₐ[ℚ] L) ≃ (CMType.reflexField E₀ →ₐ[ℚ] L) :=
      { toFun := fun j ↦ gQ.toAlgHom.comp j
        invFun := fun j ↦ gQ.symm.toAlgHom.comp j
        left_inv := fun _ ↦ AlgHom.ext fun _ ↦ gQ.symm_apply_apply _
        right_inv := fun _ ↦ AlgHom.ext fun _ ↦ gQ.apply_symm_apply _ }
    simp only [CMType.reflexFiniteProduct, MonoidHom.finsetProd_apply, RingHom.toMonoidHom_eq_coe,
      map_prod]
    exact Finset.prod_equiv pe (fun j ↦ h_stable j)
      (fun j _ ↦ adeleMap_adeleMap gQ.toRingHom j.toRingHom x)
  obtain ⟨y, hy⟩ := (mem_range_finAdeleIncl_iff (K := P.F) (L := L)).2 fun g ↦ h_fixed g
  refine ⟨y, adeleMap_injective b.toRingHom ?_⟩
  rw [CMType.apply_reflexFiniteNorm, ← hy]
  change adeleMap b.toRingHom (adeleMap ιF.toRingHom y) = adeleMap bF.toRingHom y
  rw [adeleMap_adeleMap]
  rfl

/-- The descended bottom-field reflex finite norm for ANY conjugate CM type `E₀ = WithPlaceEmbedding
(P.E s) (CMType.conjBy σ₀).toPlaceEmbedding`. -/
def bottomReflexFiniteNorm_conjBy (P : Parameters k) (s : ℕ) (σ₀ : ℂ ≃+* ℂ)
    (b : WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding →ₐ[ℚ]
      galoisClosureC (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding)) :
    𝔸f (CMType.reflexField
      (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding)) →* 𝔸f P.F where
  toFun x := (reflexFiniteNorm_conjBy_mem_range_finAdeleIncl_F P s σ₀ b x).choose
  map_one' := adeleMap_injective (algebraMap P.F (P.E s)) (by
    change finAdeleIncl P.F (P.E s) _ = finAdeleIncl P.F (P.E s) 1
    rw [(reflexFiniteNorm_conjBy_mem_range_finAdeleIncl_F P s σ₀ b 1).choose_spec, map_one, map_one]
    rfl)
  map_mul' x y := adeleMap_injective (algebraMap P.F (P.E s)) (by
    change finAdeleIncl P.F (P.E s) _ = finAdeleIncl P.F (P.E s) (_ * _)
    rw [(reflexFiniteNorm_conjBy_mem_range_finAdeleIncl_F P s σ₀ b (x * y)).choose_spec,
      map_mul, map_mul,
      (reflexFiniteNorm_conjBy_mem_range_finAdeleIncl_F P s σ₀ b x).choose_spec,
      (reflexFiniteNorm_conjBy_mem_range_finAdeleIncl_F P s σ₀ b y).choose_spec]
    rfl)

@[simp]
theorem finAdeleIncl_bottomReflexFiniteNorm_conjBy (P : Parameters k) (s : ℕ) (σ₀ : ℂ ≃+* ℂ)
    (b : WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding →ₐ[ℚ]
      galoisClosureC (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding))
    (x : 𝔸f (CMType.reflexField
      (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding))) :
    finAdeleIncl P.F (P.E s) (bottomReflexFiniteNorm_conjBy P s σ₀ b x) =
      CMType.reflexFiniteNorm
        (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding) b x :=
  (reflexFiniteNorm_conjBy_mem_range_finAdeleIncl_F P s σ₀ b x).choose_spec

section ConjugateReflexCosetComposition

variable (P : Parameters k) (s : ℕ) [Algebra (P.E s) Ω]

/-- **General-`σ₀` positive-rational norm equation for the descended reflex Tate idele on `E₀`:**
for EVERY bottom-coset representative `σ₀ : ℂ ≃+* ℂ`, EVERY `τ : ℂ ≃+* ℂ` fixing
`CMType.reflexField E₀` pointwise, and EVERY Artin preimage `a` of `tateRestrictReflex E₀ τ hτ`,
the descended bottom idele `b_τ := a.map (bottomReflexFiniteNorm_conjBy P s σ₀ b)` satisfies
`b_τ * star b_τ = κ(τ) * q` in `𝔸f P.F` with strictly positive `0 < q : ℚˣ`. -/
theorem exists_bottom_pos_rat_of_conjBy_reflex_tate (σ₀ : ℂ ≃+* ℂ)
    (b : WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding →ₐ[ℚ]
      galoisClosureC (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding))
    (τ : ℂ ≃+* ℂ)
    (hτ : ∀ x : CMType.reflexField
      (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding),
      τ (x.val : ℂ) = (x.val : ℂ))
    (a : (𝔸f (CMType.reflexField
      (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding)))ˣ)
    (ha : let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding
      letI : Algebra E₀ Ω := ‹Algebra (P.E s) Ω›
      letI : Algebra (CMType.reflexField E₀) Ω := CMType.tateReflexAlgebra E₀
      artinMap Gal(Ω / CMType.reflexField E₀) a = CMType.tateRestrictReflex E₀ τ hτ) :
    let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding
    let b_τ : (𝔸f P.F)ˣ := a.map (bottomReflexFiniteNorm_conjBy P s σ₀ b)
    ∃ q : ℚˣ,
      0 < q.val ∧
      Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b_τ =
        (a.map (CMType.reflexFiniteNorm E₀ b) : (𝔸f (P.E s))ˣ) ∧
      b_τ.val * star b_τ.val =
        finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val *
          algebraMap P.F (𝔸f P.F) (q.val : P.F) := by
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding
  let : Algebra E₀ Ω := ‹Algebra (P.E s) Ω›
  let : Algebra (CMType.reflexField E₀) Ω := CMType.tateReflexAlgebra E₀
  let b_τ : (𝔸f P.F)ˣ := a.map (bottomReflexFiniteNorm_conjBy P s σ₀ b)
  obtain ⟨q, hq_pos, hf_q⟩ := exists_pos_rat_of_reflex_tate E₀ b τ hτ a ha
  have h_incl : Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b_τ =
      (a.map (CMType.reflexFiniteNorm E₀ b) : (𝔸f (P.E s))ˣ) :=
    Units.ext (finAdeleIncl_bottomReflexFiniteNorm_conjBy P s σ₀ b a.val)
  have hnorm_F : b_τ.val * star b_τ.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val *
        algebraMap P.F (𝔸f P.F) (q.val : P.F) := by
    apply adeleMap_injective (algebraMap P.F (P.E s))
    have h_lhs : finAdeleIncl P.F (P.E s) (b_τ.val * star b_τ.val) =
        (a.map (CMType.reflexFiniteNorm E₀ b)).val *
          star (a.map (CMType.reflexFiniteNorm E₀ b)).val := by
      rw [map_mul, adeleMap_star]
      have hb : finAdeleIncl P.F (P.E s) b_τ.val = (a.map (CMType.reflexFiniteNorm E₀ b)).val :=
        congrArg Units.val h_incl
      rw [hb]
      rfl
    have h_κ : finAdeleIncl P.F (P.E s) (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val) =
        finAdeleIncl ℚ E₀ (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val := by
      change adeleMap (algebraMap P.F (P.E s)) (adeleMap (algebraMap ℚ P.F) _) =
        adeleMap (algebraMap ℚ (P.E s)) _
      rw [adeleMap_adeleMap]
      congr 1
    have h_q : finAdeleIncl P.F (P.E s) (algebraMap P.F (𝔸f P.F) (q.val : P.F)) =
        (principalIdele (q.map (algebraMap ℚ E₀).toMonoidHom)).val := by
      rw [adeleMap_algebraMap]
      change algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) (q.val : P.F)) =
        algebraMap (P.E s) (𝔸f (P.E s)) (q.val : P.E s)
      rw [map_ratCast]
    change finAdeleIncl P.F (P.E s) (b_τ.val * star b_τ.val) =
      finAdeleIncl P.F (P.E s) (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val *
        algebraMap P.F (𝔸f P.F) (q.val : P.F))
    rw [h_lhs, map_mul, h_κ, h_q, hf_q, mul_comm]
    rfl
  exact ⟨q, hq_pos, h_incl, hnorm_F⟩

/-- **General-`σ` (Milne §4 = bottom-coset `σ₀` × reflex-fixing `τ`) unconditional `RawOneSided`
`WeilData`, additive-character, and all-rank semicharacter composition constructor (`EF-PLAN-001`
Lane CONJUGATION, `carbon-1 → carbon-30 / carbon-19`):**
given ANY bottom-CM-type coset representative `σ₀ : ℂ ≃+* ℂ` with a base-field norm-and-positivity
pair `(π₀, b₀)` and ANY `σ : ℂ ≃+* ℂ` in the same bottom-CM-type coset
(`(CMType.conjBy σ).toPlaceEmbedding = (CMType.conjBy σ₀).toPlaceEmbedding`), automatically deduces
that `τ := σ * σ₀⁻¹` fixes `CMType.reflexField E₀` pointwise, descends ANY Artin preimage `a` of
`tateRestrictReflex E₀ τ hτ` to `b_τ : (𝔸f P.F)ˣ`, and unconditionally constructs
`(b_F : P.Fˣ, π_σ : 𝓞 P.F, π_u : P.Fˣ, b_comp : (𝔸f P.F)ˣ, W_comp : WeilData E')` with:
1. `b_comp = principalIdele b_F * b_τ * b₀` in `(𝔸f P.F)ˣ`,
2. exact Tate Artin symbol for `principalIdele b_F * b_τ` on `E₀`,
3. ALL FIVE arithmetic/character/semicharacter clauses of `ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt`
   at `σ` PLUS `(4 : 𝓞 P.F) ∣ π_σ - 1` and `uniformGaussianRate P`, AND
4. for ANY `W₀ : WeilData E₀` matching `σ₀` on `selfDualAddChar` and `semichar`, the exact step-`τ`
   character & all-rank semicharacter compatibility laws from `W₀` to `W_comp`! -/
theorem exists_composite_rawOneSided_weilData_of_bottomCoset_and_reflexTate
    (σ₀ σ : ℂ ≃+* ℂ)
    (hpe : (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding =
      (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding)
    {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ}
    (hnorm₀ : b₀.val * star b₀.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ₀).val.val *
        algebraMap P.F (𝔸f P.F) π₀.val)
    (him₀ : ∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ₀ (φF (π₀.val⁻¹ * P.j₀))).im)
    (b : WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding →ₐ[ℚ]
      galoisClosureC (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding)) :
    let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding
    let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
    let τ : ℂ ≃+* ℂ := σ * σ₀⁻¹
    letI : Algebra E₀ Ω := ‹Algebra (P.E s) Ω›
    letI : Algebra (CMType.reflexField E₀) Ω := CMType.tateReflexAlgebra E₀
    ∃ (hτ : ∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ)),
      ∀ (a : (𝔸f (CMType.reflexField E₀))ˣ),
        artinMap Gal(Ω / CMType.reflexField E₀) a = CMType.tateRestrictReflex E₀ τ hτ →
        ∃ (b_F : P.Fˣ) (π_σ : 𝓞 P.F) (π_u : P.Fˣ) (b_comp : (𝔸f P.F)ˣ) (W_comp : WeilData E'),
          π_u.val = (π_σ : P.F) ∧
          star (π_σ : P.F) = (π_σ : P.F) ∧
          (4 : 𝓞 P.F) ∣ π_σ - 1 ∧
          b_comp = principalIdele b_F * a.map (bottomReflexFiniteNorm_conjBy P s σ₀ b) * b₀ ∧
          artinMap Gal(Ω / E₀)
              (Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom
                (principalIdele b_F * a.map (bottomReflexFiniteNorm_conjBy P s σ₀ b))) =
            CMType.tateHalfTransfer E₀ (CMType.tateRestrict τ) ∧
          b_comp.val * star b_comp.val =
            finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
              algebraMap P.F (𝔸f P.F) π_u.val ∧
          (∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π_u.val⁻¹ * P.j₀))).im) ∧
          (@WeilData.j E' _ _ W_comp : P.E s) =
            (algebraMap P.F (P.E s) π_u.val)⁻¹ * algebraMap P.F (P.E s) P.j₀ ∧
          (@WeilData.α E' _ _ W_comp : (𝔸f (P.E s))ˣ) =
            Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b_comp * P.α s ∧
          (∀ z : 𝔸f (P.E s),
            σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W_comp z) ∧
          (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
            σ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E' n _ _ W_comp _ x) ∧
          (∀ w : InfinitePlace (P.E s),
            ERH.VacuumDescent.uniformGaussianRate P ≤
              Real.pi * ((CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.Φ w
                (@WeilData.j E' _ _ W_comp)).im) ∧
          (∀ (W₀ : WeilData E₀),
            (∀ z : 𝔸f (P.E s),
              σ₀ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E₀ _ _ W₀ z) →
            (∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
              σ₀ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
                @stdLattice.semichar E₀ Unit _ _ W₀ _ (fun _ ↦ z)) →
            (∀ z : 𝔸f (P.E s),
              τ (@stdLattice.selfDualAddChar E₀ _ _ W₀ z) =
                @stdLattice.selfDualAddChar E' _ _ W_comp z) ∧
            (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
              τ (@stdLattice.semichar E₀ n _ _ W₀ _ x) =
                @stdLattice.semichar E' n _ _ W_comp _ x)) := by
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
  let τ : ℂ ≃+* ℂ := σ * σ₀⁻¹
  let : Algebra E₀ Ω := ‹Algebra (P.E s) Ω›
  let : Algebra (CMType.reflexField E₀) Ω := CMType.tateReflexAlgebra E₀
  have hτ_pe : (CMType.conjBy (E := E₀) τ).toPlaceEmbedding =
      (inferInstance : CMType E₀).toPlaceEmbedding := by
    have hΦ : (CMType.conjBy (E := E₀) τ).toPlaceEmbedding.Φ =
        (inferInstance : CMType E₀).toPlaceEmbedding.Φ := by
      funext w
      ext x
      obtain ⟨v, rfl⟩ := (placeEquivOfRingEquiv (P.E s) σ).surjective w
      let v₀ : InfinitePlace E₀ := placeEquivOfRingEquiv (P.E s) σ₀ v
      have hv₀ : placeEquivOfRingEquiv E₀ τ v₀ = placeEquivOfRingEquiv (P.E s) σ v := by
        change InfinitePlace.mk ((τ : ℂ →+* ℂ).comp
            ((CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding.Φ v₀)) =
          InfinitePlace.mk ((σ : ℂ →+* ℂ).comp (Φ v))
        congr 1
        ext y
        change τ ((CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding.Φ v₀ y) = σ (Φ v y)
        rw [← (inferInstance : CMType (P.E s)).conjBy_Phi σ₀ v y]
        change (σ * σ₀⁻¹) (σ₀ (Φ v y)) = σ (Φ v y)
        simp
      have hL : (CMType.conjBy (E := E₀) τ).toPlaceEmbedding.Φ (placeEquivOfRingEquiv (P.E s) σ v) x =
          σ (Φ v x) := by
        rw [← hv₀, ← (inferInstance : CMType E₀).conjBy_Phi τ v₀ x]
        change τ ((CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding.Φ v₀ x) = σ (Φ v x)
        rw [← (inferInstance : CMType (P.E s)).conjBy_Phi σ₀ v x]
        change (σ * σ₀⁻¹) (σ₀ (Φ v x)) = σ (Φ v x)
        simp
      have hR : (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding.Φ
          (placeEquivOfRingEquiv (P.E s) σ v) x = σ (Φ v x) := by
        rw [← congrArg (fun pe : PlaceEmbedding (P.E s) ↦ pe.Φ (placeEquivOfRingEquiv (P.E s) σ v) x) hpe]
        exact ((inferInstance : CMType (P.E s)).conjBy_Phi σ v x).symm
      exact hL.trans hR.symm
    rcases h1 : (CMType.conjBy (E := E₀) τ).toPlaceEmbedding with ⟨Φ₁, mk₁⟩
    rcases h2 : (inferInstance : CMType E₀).toPlaceEmbedding with ⟨Φ₂, mk₂⟩
    rw [h1, h2] at hΦ
    dsimp only at hΦ
    subst hΦ
    rfl
  have hτ : ∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ) :=
    (fixes_reflexField_iff_conjBy_eq (E := E₀) τ).2 hτ_pe
  refine ⟨hτ, fun a ha ↦ ?_⟩
  obtain ⟨h_artin_f, -, -⟩ :=
    CMType.reflexFiniteNorm_represents_tate E₀ b τ (CMType.tateRestrictReflex E₀ τ hτ) rfl a ha
  obtain ⟨q, hq_pos, h_incl_τ, hnorm_τ⟩ :=
    exists_bottom_pos_rat_of_conjBy_reflex_tate P s σ₀ b τ hτ a ha
  let b_τ : (𝔸f P.F)ˣ := a.map (bottomReflexFiniteNorm_conjBy P s σ₀ b)
  let π_prod : P.Fˣ := π₀ * q.map (algebraMap ℚ P.F).toMonoidHom
  let b_prod : (𝔸f P.F)ˣ := b_τ * b₀
  have hσ_eq : τ * σ₀ = σ := by simp [τ]
  have hnorm_prod : b_prod.val * star b_prod.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
        algebraMap P.F (𝔸f P.F) π_prod.val := by
    have hκ_mul : finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val =
        finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val *
          finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ₀).val.val := by
      rw [← hσ_eq, cyclotomicUnit_mul, Units.val_mul, Subring.coe_mul, map_mul]
    calc b_prod.val * star b_prod.val
        = (b_τ.val * star b_τ.val) * (b₀.val * star b₀.val) := by
          simp only [b_prod, Units.val_mul, star_mul']
          ring
      _ = (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val *
            algebraMap P.F (𝔸f P.F) (q.val : P.F)) *
          (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ₀).val.val *
            algebraMap P.F (𝔸f P.F) π₀.val) := by
          rw [hnorm_τ, hnorm₀]
      _ = (finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit τ).val.val *
            finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ₀).val.val) *
          (algebraMap P.F (𝔸f P.F) π₀.val * algebraMap P.F (𝔸f P.F) (q.val : P.F)) := by ring
      _ = finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
            algebraMap P.F (𝔸f P.F) π_prod.val := by
          rw [← hκ_mul, ← map_mul]
          rfl
  have him_prod : ∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π_prod.val⁻¹ * P.j₀))).im := by
    intro φF hφF
    obtain ⟨η, hη⟩ := New.exists_ringEquiv_extend rfl P.F.val.toRingHom φF
      P.F.val.injective φF.injective
    let φE : P.E s →+* ℂ := η.toRingHom.comp (Φ (P.basePlaceE s))
    have hφE_F (x : P.F) : φE (algebraMap P.F (P.E s) x) = φF x := by
      change η (Φ (P.basePlaceE s) (algebraMap P.F (P.E s) x)) = φF x
      rw [P.embOfPlace_basePlaceE s]
      change η ((IsAlgClosed.lift : P.E s →ₐ[P.F] ℂ) (algebraMap P.F (P.E s) x)) = φF x
      rw [AlgHom.commutes]
      exact hη x
    let v : P.Φ s := InfinitePlace.mk φE
    have hφE_eq : φE = Φ v :=
      P.embOfPlace_eq_of_mk_eq s rfl (by simpa only [Parameters.rE, hφE_F P.rF] using hφF)
    let w : InfinitePlace (P.E s) := placeEquivOfRingEquiv (P.E s) σ v
    let v' : P.Φ s := (placeEquivOfRingEquiv (P.E s) σ₀).symm w
    have hv' : placeEquivOfRingEquiv (P.E s) σ₀ v' = w :=
      (placeEquivOfRingEquiv (P.E s) σ₀).apply_symm_apply w
    let φF' : P.F →+* ℂ := (Φ v').comp (algebraMap P.F (P.E s))
    have hφF'_im : 0 < (φF' P.rF).im := P.phi_rE_im_pos s v'
    have h_conj_eq (x : P.F) : σ (φF x) = σ₀ (φF' x) := by
      rw [← hφE_F x, hφE_eq, (inferInstance : CMType (P.E s)).conjBy_Phi σ v,
        congrArg (fun pe : PlaceEmbedding (P.E s) ↦ pe.Φ w (algebraMap P.F (P.E s) x)) hpe,
        ← hv', ← (inferInstance : CMType (P.E s)).conjBy_Phi σ₀ v']
      rfl
    have h_decomp : π_prod.val⁻¹ * P.j₀ = (q.val⁻¹ : P.F) * (π₀.val⁻¹ * P.j₀) := by
      have h1 : π_prod.val = π₀.val * (q.val : P.F) := by simp [π_prod]
      rw [h1, mul_inv]
      ring
    rw [h_decomp, map_mul, map_mul, h_conj_eq (π₀.val⁻¹ * P.j₀), map_inv₀, map_ratCast,
      map_inv₀, map_ratCast, ← Complex.ofReal_ratCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.2 (by exact_mod_cast hq_pos)) (him₀ φF' hφF'_im)
  obtain ⟨b_F, π_σ, π_u, b_comp, W_comp, hπ_u, -, hπ_real, hπ_four, hb_comp, hnorm_comp, him_comp,
    hW_j, hW_α, hsd_comp, hsemi_comp, hrate_comp⟩ :=
    exists_rawOneSided_weilData_of_baseField_norm_pos P s σ hnorm_prod him_prod
  have hb_comp' : b_comp = principalIdele b_F * b_τ * b₀ := by
    rw [hb_comp, mul_assoc]
  have h_artin_step :
      artinMap Gal(Ω / E₀)
          (Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom (principalIdele b_F * b_τ)) =
        CMType.tateHalfTransfer E₀ (CMType.tateRestrict τ) := by
    let cE₀ : E₀ˣ := Units.map (algebraMap P.F (P.E s)).toMonoidHom b_F
    let fE : (𝔸f (P.E s))ˣ := a.map (CMType.reflexFiniteNorm E₀ b)
    have h_split :
        (show (𝔸f E₀)ˣ from
            Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom (principalIdele b_F * b_τ)) =
          principalIdele cE₀ * a.map (CMType.reflexFiniteNorm E₀ b) := by
      have h_eq_E :
          Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom (principalIdele b_F * b_τ) =
            principalIdele (Units.map (algebraMap P.F (P.E s)).toMonoidHom b_F) * fE := by
        rw [map_mul, h_incl_τ]
        congr 1
        exact Units.ext (adeleMap_algebraMap (algebraMap P.F (P.E s)) b_F.val)
      exact h_eq_E
    have hc_mem : principalIdele cE₀ ∈ (artinMap Gal(Ω / E₀)).ker := by
      rw [artin_ker_eq_principal_closure E₀]
      exact Subgroup.le_topologicalClosure _ ⟨cE₀, rfl⟩
    change artinMap Gal(Ω / E₀)
        (show (𝔸f E₀)ˣ from
          Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom (principalIdele b_F * b_τ)) = _
    rw [h_split, map_mul, MonoidHom.mem_ker.1 hc_mem, one_mul]
    exact h_artin_f
  refine ⟨b_F, π_σ, π_u, b_comp, W_comp, hπ_u, hπ_real, hπ_four, hb_comp', h_artin_step,
    hnorm_comp, him_comp, hW_j, hW_α, hsd_comp, hsemi_comp, hrate_comp,
    fun W₀ hsd₀ hsemi₀ ↦ ⟨fun z ↦ ?_, fun {n} _ x hx ↦ ?_⟩⟩
  · rw [← hsd₀ z]
    change (τ * σ₀) (stdLattice.selfDualAddChar (P.E s) z) = _
    rw [hσ_eq]
    exact hsd_comp z
  · have hsemi₀_all :
        σ₀ (stdLattice.semichar (E := P.E s) x) = @stdLattice.semichar E₀ n _ _ W₀ _ x :=
      @stdLattice.map_semichar_of_unit (P.E s) E₀ _ _ _ _ _ W₀ (σ₀ : ℂ →+* ℂ) id hsemi₀ n _ x hx
    rw [← hsemi₀_all]
    change (τ * σ₀) (stdLattice.semichar (E := P.E s) x) = _
    rw [hσ_eq]
    exact hsemi_comp x hx

end ConjugateReflexCosetComposition

end HomomorphismAndConjugateReflexDescent

section MulAlphaUnitAndExistentialTransport

/-! ### Complete `WeilData.mulAlphaUnit` compatibility (`carbon-15` / `carbon-30` / `erh-22`)
and `RawOneSidedCMThetaConjugation` → arbitrary-rank transport (`PhysicalThetaTransport §11`) -/

section MulAlphaUnitLemmas

variable {E : Type} [Field E] [CMType E] (W : WeilData E)

/-- Multiplying `W.α` by a **unitary** integral finite-adele unit `a : (Ô E)ˣ` (`a * star a = 1`)
preserves `selfDualAddChar` identically. -/
lemma mulAlphaUnit_selfDualAddChar_of_unitary (a : (Ô E)ˣ)
    (ha : a.val.val * star a.val.val = 1) :
    @stdLattice.selfDualAddChar E _ _ (W.mulAlphaUnit a) = @stdLattice.selfDualAddChar E _ _ W := by
  ext z
  rw [W.mulAlphaUnit_selfDualAddChar a z, ha, one_mul]

/-- Multiplying `W.α` by a **unitary** integral finite-adele unit `a : (Ô E)ˣ` preserves
`stdLattice.semichar` identically in every finite rank `n`. -/
lemma mulAlphaUnit_semichar_of_unitary {n : Type*} [Fintype n] (a : (Ô E)ˣ)
    (ha : a.val.val * star a.val.val = 1) (x : n → 𝔸f E) :
    @stdLattice.semichar E n _ _ (W.mulAlphaUnit a) _ x = @stdLattice.semichar E n _ _ W _ x := by
  let u : unitary (𝔸f E) := ⟨a.val.val, by rw [Unitary.mem_iff]; exact ⟨by rwa [mul_comm], ha⟩⟩
  rw [W.mulAlphaUnit_semichar a x]
  exact @stdLattice.semichar_smul_unitary E n _ _ W _ u x

/-- Multiplying `W.α` by a **unitary** integral finite-adele unit preserves `finHeisenberg`. -/
lemma mulAlphaUnit_finHeisenberg_of_unitary {n : Type*} [Fintype n] (a : (Ô E)ˣ)
    (ha : a.val.val * star a.val.val = 1) :
    @stdLattice.finHeisenberg E n _ _ (W.mulAlphaUnit a) _ =
      @stdLattice.finHeisenberg E n _ _ W _ :=
  stdLattice.finHeisenberg_eq_of_selfDualAddChar_eq (W.mulAlphaUnit a) W
    (mulAlphaUnit_selfDualAddChar_of_unitary W a ha)

/-- Multiplying `W.α` by a **unitary** integral finite-adele unit preserves `finVac`. -/
lemma mulAlphaUnit_finVac_of_unitary {n : Type*} [Fintype n] (a : (Ô E)ˣ)
    (ha : a.val.val * star a.val.val = 1) :
    @stdLattice.finVac E n _ _ (W.mulAlphaUnit a) _ = @stdLattice.finVac E n _ _ W _ :=
  stdLattice.finVac_eq_of_semichar_eq (W.mulAlphaUnit a) W fun x _ ↦
    mulAlphaUnit_semichar_of_unitary W a ha x

/-- Explicit `WeilDataChange W (W.mulAlphaUnit a) 1` (with `r = 1`, `u = a`, `phase = 1`) for any
unitary integral finite-adele unit `a : (Ô E)ˣ`. -/
def weilDataChange_mulAlphaUnit_of_unitary (a : (Ô E)ˣ)
    (ha : a.val.val * star a.val.val = 1) :
    WeilDataChange W (W.mulAlphaUnit a) 1 where
  j_eq := by
    change W.j * 1 * star 1 = W.j
    simp
  u := ⟨a.val.val, by rw [Unitary.mem_iff]; exact ⟨by rwa [mul_comm], ha⟩⟩
  alpha_eq := by
    change W.α.val * a.val.val = algebraMap E (𝔸f E) 1 * (a.val.val * W.α.val)
    rw [map_one, one_mul, mul_comm]
  selfDualAddChar_eq z :=
    (congrArg (fun χ ↦ χ z) (mulAlphaUnit_selfDualAddChar_of_unitary W a ha)).symm
  semichar_eq z _ := (mulAlphaUnit_semichar_of_unitary W a ha (fun _ : Unit ↦ z)).symm

/-- For ANY (not necessarily unitary!) integral unit `a : (Ô E)ˣ`, `W.mulAlphaUnit a` scales
`finiteImage` by `a⁻¹`. -/
lemma mulAlphaUnit_finiteImage {I : Type} (a : (Ô E)ˣ) (γ : I → E) :
    @finiteImage E I _ _ (W.mulAlphaUnit a) γ = a⁻¹.val.val • (@finiteImage E I _ _ W γ) := by
  funext i
  change (Units.map (Ô E).subtype.toMonoidHom a * W.α)⁻¹.val * algebraMap E (𝔸f E) (γ i) =
    a⁻¹.val.val * (W.α⁻¹.val * algebraMap E (𝔸f E) (γ i))
  rw [mul_inv, Units.val_mul]
  change (a⁻¹.val.val * W.α⁻¹.val) * algebraMap E (𝔸f E) (γ i) = _
  ring

/-- For ANY (not necessarily unitary!) integral unit `a : (Ô E)ˣ`, `W.mulAlphaUnit a` has the exact
same `idealLattice` as `W`. -/
lemma mulAlphaUnit_idealLattice {I : Type} (a : (Ô E)ˣ) :
    @idealLattice E I _ _ (W.mulAlphaUnit a) = @idealLattice E I _ _ W := by
  ext γ
  rw [@mem_idealLattice E I _ _ (W.mulAlphaUnit a), @mem_idealLattice E I _ _ W,
    mulAlphaUnit_finiteImage W a γ]
  constructor
  · intro h i
    have h' := (Ô E).mul_mem a.val.2 (h i)
    simpa [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Subring.coe_mul, Units.mul_inv] using h'
  · intro h i
    exact (Ô E).mul_mem a⁻¹.val.2 (h i)

/-- For ANY (not necessarily unitary!) integral unit `a : (Ô E)ˣ`, `W.mulAlphaUnit a` has the exact
same `realLattice` as `W`. -/
lemma mulAlphaUnit_realLattice {I : Type} (a : (Ô E)ˣ) :
    @realLattice E I _ _ (W.mulAlphaUnit a) = @realLattice E I _ _ W := by
  change ((@idealLattice E I _ _ (W.mulAlphaUnit a)).map _).toIntSubmodule = _
  rw [mulAlphaUnit_idealLattice W a]
  rfl

end MulAlphaUnitLemmas

section RawOneSidedExistentialBridge

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Absorbing an integral calibration unit `a : (Ô E')ˣ` into `W.mulAlphaUnit a`:**
if a finite-part vector `F` on `W : WeilData E'` conjugates rank-1 vacuum translates with finite
adelic multiplier `x ↦ a • x` at per-place scale `t` (e.g. from `existsUnique_conjugateTorsionUnit`),
then `W.mulAlphaUnitMap a _ _ F` satisfies `ERH.IntrinsicWeil.IsRankOneVacuumJetConj` on
`W.mulAlphaUnit a` at **`b = 1` (`finVec x`)** with the **exact same per-place scale `t`**! -/
theorem isRankOneVacuumJetConj_mulAlphaUnit_of_smul
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} {σ : ℂ ≃+* ℂ}
    {Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ}
    {hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w}
    {e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)}
    (W : WeilData (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩))
    (a : (Ô (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩))ˣ)
    {t : InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩) → ℂ}
    (h_conj :
      let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
      let V_W : Space E' Unit 1 := letI : WeilData E' := W; stdSpace E' Unit
      ∃ F : @𝒮 E' _ _ W Unit _ _ 1 V_W,
        F ∈ @Space.finitePart E' _ _ W Unit _ _ 1 V_W ∧
        ∀ x : Unit → 𝔸f (P.E s),
          let x' : Unit → 𝔸f E' := x
          @Space.IsJetConjugateToPi (P.E s) _ _ _ Unit _ _ 1 (stdSpace (P.E s) Unit)
            E' _ _ W V_W (σ : ℂ →+* ℂ) e s₀ t
            ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
            (@Space.ϱ E' _ _ W Unit _ _ 1 V_W
              (@finVec E' _ _ W Unit (a.val.val • x')) F)) :
    @ERH.IntrinsicWeil.IsRankOneVacuumJetConj k _ _ _ P s s₀ σ Φ' hmk' e
      (W.mulAlphaUnit a) t := by
  let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
  let V₁ : Space E' Unit 1 := letI : WeilData E' := W; stdSpace E' Unit
  let V₂ : Space E' Unit 1 := letI : WeilData E' := W.mulAlphaUnit a; stdSpace E' Unit
  have : V₁.IsStd := letI : WeilData E' := W; inferInstance
  have : V₂.IsStd := letI : WeilData E' := W.mulAlphaUnit a; inferInstance
  obtain ⟨F, hF_mem, hJ⟩ := h_conj
  obtain ⟨c, -, hjet⟩ := W.exists_jetSeriesPi_eq_mulAlphaUnit a V₁ V₂
  refine ⟨c • W.mulAlphaUnitMap a V₁ V₂ F,
    (@Space.finitePart E' _ _ (W.mulAlphaUnit a) Unit _ _ 1 V₂).smul_mem c
      (W.mulAlphaUnitMap_mem_finitePart a V₁ V₂ hF_mem),
    fun x ↦ ?_⟩
  let x' : Unit → 𝔸f E' := x
  have hmap := W.mulAlphaUnitMap_finVec a V₁ V₂ x' F
  have h_rho :
      @Space.ϱ E' _ _ (W.mulAlphaUnit a) Unit _ _ 1 V₂
          (@finVec E' _ _ (W.mulAlphaUnit a) Unit x') (c • W.mulAlphaUnitMap a V₁ V₂ F) =
        c • W.mulAlphaUnitMap a V₁ V₂
          (@Space.ϱ E' _ _ W Unit _ _ 1 V₁ (@finVec E' _ _ W Unit (a.val.val • x')) F) := by
    rw [map_smul, ← hmap]
  have h_ser :
      @Space.jetSeriesPi E' _ _ (W.mulAlphaUnit a) Unit _ _ 1 V₂ t
          (@Space.ϱ E' _ _ (W.mulAlphaUnit a) Unit _ _ 1 V₂
            (@finVec E' _ _ (W.mulAlphaUnit a) Unit x') (c • W.mulAlphaUnitMap a V₁ V₂ F)) =
        @Space.jetSeriesPi E' _ _ W Unit _ _ 1 V₁ t
          (@Space.ϱ E' _ _ W Unit _ _ 1 V₁ (@finVec E' _ _ W Unit (a.val.val • x')) F) := by
    rw [h_rho, map_smul, ← hjet t]
  change ((stdSpace (P.E s) Unit).jetSeriesPi s₀
      ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)).map (σ : ℂ →+* ℂ) = _
  rw [h_ser]
  exact hJ x

/-- **End-to-end calibrated integral-unit + stage-principal transport into
`ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt`:**
combines `isRankOneVacuumJetConj_mulAlphaUnit_of_smul` (absorbing ANY calibration unit `a : (Ô E')ˣ`)
with `exists_rawOneSided_of_principal_stage_frame` (descending modulo a stage principal scalar
`q : (P.E s)ˣ`) in a single step! -/
theorem exists_rawOneSided_of_mulAlphaUnit_and_principal_stage_frame
    (P : Parameters k) (s : ℕ) (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (σ : ℂ ≃+* ℂ)
    {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ} {q : (P.E s)ˣ}
    (W : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding))
    (a : (Ô (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding))ˣ)
    (hnorm₀ : b₀.val * star b₀.val =
      finAdeleIncl ℚ P.F (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
        algebraMap P.F (𝔸f P.F) π₀.val)
    (him₀ : ∀ φF : P.F →+* ℂ, 0 < (φF P.rF).im → 0 < (σ (φF (π₀.val⁻¹ * P.j₀))).im)
    (hW_j : (show P.E s from @WeilData.j
        (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding) _ _ W) *
        (q.val * star q.val) =
      (algebraMap P.F (P.E s) π₀.val)⁻¹ * algebraMap P.F (P.E s) P.j₀)
    (hW_α : (show (𝔸f (P.E s))ˣ from Units.map (Ô _).subtype.toMonoidHom a * @WeilData.α
        (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding) _ _ W) =
      principalIdele q * Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s)
    (hsemi_a : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
      let z' : 𝔸f E' := z
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar E' Unit _ _ W _ (fun _ ↦ a.val.val * z'))
    (ht_a :
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
      let V_W : Space E' Unit 1 := letI : WeilData E' := W; stdSpace E' Unit
      ∃ (t₀ : InfinitePlace E' → ℂ) (F₀ : @𝒮 E' _ _ W Unit _ _ 1 V_W),
        (∀ w, t₀ w ≠ 0) ∧
        (∀ τ : P.Φ s, Real.log (‖t₀ (placeEquivOfRingEquiv (P.E s) σ τ)‖ ^ 2) =
          μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
        F₀ ∈ @Space.finitePart E' _ _ W Unit _ _ 1 V_W ∧
        ∀ x : Unit → 𝔸f (P.E s),
          let x' : Unit → 𝔸f E' := x
          @Space.IsJetConjugateToPi (P.E s) _ _ _ Unit _ _ 1 (stdSpace (P.E s) Unit)
            E' _ _ W V_W (σ : ℂ →+* ℂ) (placeEquivOfRingEquiv (P.E s) σ) s₀ t₀
            ((stdSpace (P.E s) Unit).ϱ (finVec x) (stdSpace (P.E s) Unit).vacElem)
            (@Space.ϱ E' _ _ W Unit _ _ 1 V_W
              (@finVec E' _ _ W Unit (a.val.val • x')) F₀)) :
    ∃ (π_u : P.Fˣ) (b₁ : (𝔸f P.F)ˣ)
      (W_raw : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding)),
      @ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ_emb σ
        (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.Φ
        (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.mk_Φ
        (placeEquivOfRingEquiv (P.E s) σ) W_raw π_u b₁ := by
  obtain ⟨t₀, F₀, ht₀_ne, hμ₀, hF₀_mem, hJ₀⟩ := ht_a
  refine exists_rawOneSided_of_principal_stage_frame P s s₀ F μ_emb σ (W.mulAlphaUnit a)
    hnorm₀ him₀ hW_j hW_α (fun z hz ↦ ?_) ⟨t₀, ht₀_ne, hμ₀,
      isRankOneVacuumJetConj_mulAlphaUnit_of_smul W a ⟨F₀, hF₀_mem, hJ₀⟩⟩
  rw [W.mulAlphaUnit_semichar a (fun _ : Unit ↦ z)]
  exact hsemi_a z hz

/-- **Automatic `selfDualAddChar` conjugation law from `ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt`:**
even though `IsRawOneSidedCMThetaConjAt` intentionally omits `hsd`, the base-field norm equation
and `W_raw.j`/`W_raw.α` fields imply `∀ z, σ (selfDualAddChar (P.E s) z) = selfDualAddChar W_raw z`
unconditionally. -/
theorem selfDualAddChar_of_isRawOneSidedCMThetaConjAt
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    {σ : ℂ ≃+* ℂ}
    {Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ}
    {hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w}
    {e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)}
    {W_raw : WeilData (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)}
    {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ}
    (h_raw : @ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ_emb σ
      Φ' hmk' e W_raw π₀ b₀) (z : 𝔸f (P.E s)) :
    σ (stdLattice.selfDualAddChar (P.E s) z) =
      @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩) _ _ W_raw z := by
  let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
  obtain ⟨hnorm₀, -, hW_j, hW_α, -, -⟩ := h_raw
  have h_incl_norm :
      (Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀).val *
          star (Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀).val =
        finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
          algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val) := by
    have h1 := congrArg (finAdeleIncl P.F (P.E s)) hnorm₀
    have h_comp : finAdeleIncl P.F (P.E s) (finAdeleIncl ℚ P.F
          (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val) =
        finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val := by
      change adeleMap (algebraMap P.F (P.E s)) (adeleMap (algebraMap ℚ P.F) _) =
        adeleMap (algebraMap ℚ (P.E s)) _
      rw [adeleMap_adeleMap]
      congr 1
    rw [map_mul, map_mul, adeleMap_star, h_comp, adeleMap_algebraMap] at h1
    exact h1
  have hπ_ne : algebraMap P.F (P.E s) π₀.val ≠ 0 :=
    (map_ne_zero (algebraMap P.F (P.E s))).2 π₀.ne_zero
  have hπ_inv : algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val)⁻¹ *
      algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hπ_ne, map_one]
  have h_param :
      finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
          (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
            (P.α s).val * star (P.α s).val) =
        algebraMap (P.E s) (𝔸f (P.E s)) (show P.E s from @WeilData.j E' _ _ W_raw) *
          (show (𝔸f (P.E s))ˣ from @WeilData.α E' _ _ W_raw).val *
          star (show (𝔸f (P.E s))ˣ from @WeilData.α E' _ _ W_raw).val := by
    have hj_s : (show P.E s from @WeilData.j E' _ _ W_raw) =
        (algebraMap P.F (P.E s) π₀.val)⁻¹ * (WeilData.j : P.E s) := hW_j
    have hα_s : (show (𝔸f (P.E s))ˣ from @WeilData.α E' _ _ W_raw) =
        Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀ * P.α s := hW_α
    rw [hj_s, hα_s, map_mul, Units.val_mul, star_mul']
    calc finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
            (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
              (P.α s).val * star (P.α s).val)
        = (algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val)⁻¹ *
            algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val)) *
          finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
          (algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
            (P.α s).val * star (P.α s).val) := by rw [hπ_inv, one_mul]
      _ = algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val)⁻¹ *
            algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
          (finAdeleIncl ℚ (P.E s) (ERH.IntrinsicWeil.cyclotomicUnit σ).val.val *
            algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val)) *
          ((P.α s).val * star (P.α s).val) := by ring
      _ = algebraMap (P.E s) (𝔸f (P.E s)) (algebraMap P.F (P.E s) π₀.val)⁻¹ *
            algebraMap (P.E s) (𝔸f (P.E s)) (WeilData.j : P.E s) *
          ((Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀).val *
            star (Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom b₀).val) *
          ((P.α s).val * star (P.α s).val) := by rw [h_incl_norm]
      _ = _ := by ring
  exact (stdLattice.map_selfDualAddChar_iff_param_eq (σ := (σ : ℂ →+* ℂ))
    (inferInstance : CMType (P.E s))
    ((inferInstance : CMType (P.E s)).withEmbedding ⟨Φ', hmk'⟩)
    (inferInstance : WeilData (P.E s)) W_raw
    (ERH.IntrinsicWeil.map_ψf_eq_cyclotomicUnit σ (P.E s))).2 h_param z

/-- **Automatic all-rank `semichar` conjugation from `ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt`:**
lifts the rank-`Unit` `hsemi` field of `IsRawOneSidedCMThetaConjAt` to every finite rank `[Fintype n]`
via `New.stdLattice.map_semichar_of_unit`. -/
theorem semichar_of_isRawOneSidedCMThetaConjAt
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ}
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    {σ : ℂ ≃+* ℂ}
    {Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ}
    {hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w}
    {e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)}
    {W_raw : WeilData (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)}
    {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ}
    (h_raw : @ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ_emb σ
      Φ' hmk' e W_raw π₀ b₀)
    {n : Type*} [Fintype n] {x : n → 𝔸f (P.E s)} (hx : x ∈ stdLattice (P.E s) n) :
    σ (stdLattice.semichar (E := P.E s) x) =
      @stdLattice.semichar (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩) n _ _ W_raw _ x :=
  @stdLattice.map_semichar_of_unit (P.E s) (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)
    _ _ _ _ _ W_raw (σ : ℂ →+* ℂ) id h_raw.2.2.2.2.1 n _ x hx

/-- **Direct bridge from `ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt` to `carbon-15`'s existential-`W`
arbitrary-rank transport `ERH.PhysicalTransport.exists_isJetConjugationToPi_of_existential_rankOne`:**
given `IsRawOneSidedCMThetaConjAt` on ANY `W_raw` and ANY target `W₁ : WeilData E'` matching `σ` on
`selfDualAddChar` and rank-`Unit` `semichar` (e.g. Banaszczyk-bounded), produces `(r, D : WeilDataChange W₁ W_raw r)`,
per-place scale `t₁ w = D.phase w * t_raw w` with `log ‖t₁ (e τ)‖² = μ_emb (σ|_F) τ`, AND an
arbitrary-rank `Space.IsJetConjugationToPi` on EVERY standard space `V : Space (P.E s) n ε` with
`L₁ V.vacElem ≠ 0` and unitary finite multiplier `D.u`. -/
theorem exists_arbitraryRank_jetConjugation_of_rawOneSided
    {P : Parameters k} {s : ℕ} {s₀ : P.Φ s → ℂ} (hs₀ : ∀ τ : P.Φ s, s₀ τ ≠ 0)
    {F : IntermediateField ℚ ℂ} [NumberField F]
    {μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ}
    {σ : ℂ ≃+* ℂ}
    {Φ' : InfinitePlace (P.E s) → P.E s →+* ℂ}
    {hmk' : ∀ w, InfinitePlace.mk (Φ' w) = w}
    {e : P.Φ s ≃ InfinitePlace (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)}
    {W_raw : WeilData (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩)}
    {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ}
    (h_raw : @ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ_emb σ
      Φ' hmk' e W_raw π₀ b₀)
    (W₁ : WeilData (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩))
    (hsd₁ : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) =
        @stdLattice.selfDualAddChar (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩) _ _ W₁ z)
    (hsemi₁ : ∀ z : 𝔸f (P.E s), z ∈ Ô (P.E s) →
      σ (stdLattice.semichar (E := P.E s) (fun _ : Unit ↦ z)) =
        @stdLattice.semichar (WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩) Unit _ _ W₁ _
          (fun _ ↦ z)) :
    let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
    ∃ (r : E'ˣ) (D : WeilDataChange W₁ W_raw r) (t₁ : InfinitePlace E' → ℂ),
      (∀ w : InfinitePlace E', t₁ w ≠ 0) ∧
      (∀ τ : P.Φ s, Real.log (‖t₁ (e τ)‖ ^ 2) =
        μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom τ) ∧
      ∀ {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
        (V : Space (P.E s) n ε) [V.IsStd],
        ∃ (V₁ : Space E' n ε) (_ : V₁.IsStd)
          (L₁ : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] @𝒮 E' _ _ W₁ n _ _ ε V₁),
          L₁ V.vacElem ≠ 0 ∧
          @Space.IsJetConjugationToPi (P.E s) E' _ _ _ _ _ W₁ n _ _ ε V V₁ (σ : ℂ →+* ℂ) e s₀ t₁
            (AddMonoidHom.mulLeft D.u.val) L₁ := by
  let E' := WithPlaceEmbedding (P.E s) ⟨Φ', hmk'⟩
  have hsd_raw : ∀ z : 𝔸f (P.E s),
      σ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E' _ _ W_raw z :=
    selfDualAddChar_of_isRawOneSidedCMThetaConjAt h_raw
  obtain ⟨-, -, -, -, hsemi_raw, t_raw, ht_raw, hμ_raw, F_raw, hF_raw_mem, hJ_raw⟩ := h_raw
  let φE : P.E s ≃+* E' := RingEquiv.refl (P.E s)
  have h_id (z : 𝔸f (P.E s)) : adeleMap φE.toRingHom z = z := adeleMap_id z
  have h_id_comp (x : Unit → 𝔸f (P.E s)) : adeleMap φE.toRingHom ∘ x = x := by
    funext i; exact h_id (x i)
  obtain ⟨r, D, hnorm_t, ht₁_ne, hall⟩ :=
    @ERH.PhysicalTransport.exists_isJetConjugationToPi_of_existential_rankOne
      (P.E s) E' _ _ _ _ _ W₁ W_raw φE σ e s₀ hs₀ t_raw ht_raw
      (fun z ↦ by simpa only [h_id] using hsd₁ z)
      (fun z ↦ by simpa only [h_id] using hsd_raw z)
      (fun z hz ↦ by simpa only [h_id] using hsemi₁ z hz)
      (fun z hz ↦ by simpa only [h_id] using hsemi_raw z hz)
      F_raw hF_raw_mem (fun x ↦ by simpa only [h_id_comp] using hJ_raw x)
  refine ⟨r, D, fun w ↦ D.phase w * t_raw w, ht₁_ne, fun τ ↦ ?_, fun {n} _ _ {ε} V hV_std ↦ ?_⟩
  · rw [hnorm_t (e τ), hμ_raw τ]
  · obtain ⟨V₁, hV₁_std, L₁, hvac, hL₁⟩ := hall V
    have hβ : (AddMonoidHom.mulLeft D.u.val).comp (adeleMap φE.toRingHom).toAddMonoidHom =
        AddMonoidHom.mulLeft D.u.val :=
      AddMonoidHom.ext fun z ↦ congrArg (D.u.val * ·) (h_id z)
    rw [hβ] at hL₁
    exact ⟨V₁, hV₁_std, L₁, hvac, hL₁⟩

end RawOneSidedExistentialBridge

end MulAlphaUnitAndExistentialTransport

section PrincipalRescaleGeometricInvariance

/-! ### Exact period-lattice phase rotation, Fock-form invariance, Appell–Humbert multiplier
invariance, and rational-shift invariance under principal `WeilData` rescaling (`erh-31` Record 69 §4) -/

variable {E : Type} [Field E] [CMType E]

/-- Diagonal per-place scaling `z ↦ fun p ↦ ζ p.1 * z p` on `InfinitePlace E × I → ℂ`. -/
def phaseDiag {I : Type} (ζ : InfinitePlace E → ℂ) :
    (InfinitePlace E × I → ℂ) →ₗ[ℂ] (InfinitePlace E × I → ℂ) where
  toFun z p := ζ p.1 * z p
  map_add' z w := funext fun p ↦ mul_add (ζ p.1) (z p) (w p)
  map_smul' c z := funext fun p ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [CMType E] in
@[simp]
lemma phaseDiag_apply {I : Type} (ζ : InfinitePlace E → ℂ)
    (z : InfinitePlace E × I → ℂ) (p : InfinitePlace E × I) :
    phaseDiag ζ z p = ζ p.1 * z p := rfl

/-- `phaseDiag` commutes with the CM diagonal action `ERH.VacuumDescent.cmDiag a`. -/
lemma phaseDiag_cmDiag {I : Type} [Fintype I] (ζ : InfinitePlace E → ℂ) (a : E)
    (z : InfinitePlace E × I → ℂ) :
    phaseDiag ζ (ERH.VacuumDescent.cmDiag a z) = ERH.VacuumDescent.cmDiag a (phaseDiag ζ z) := by
  funext p
  change ζ p.1 * (Φ p.1 a * z p) = Φ p.1 a * (ζ p.1 * z p)
  ring

/-- **Unitary invariance of `fockForm` under per-place unit-modulus phase rotations `ζ`:**
whenever `∀ w, ‖ζ w‖ = 1`, `fockForm (phaseDiag ζ z) (phaseDiag ζ w) = fockForm z w`. -/
lemma fockForm_phaseDiag {I : Type} [Fintype I] {ζ : InfinitePlace E → ℂ}
    (hζ : ∀ w : InfinitePlace E, ‖ζ w‖ = 1) (z w : InfinitePlace E × I → ℂ) :
    fockForm (InfinitePlace E × I) (phaseDiag ζ z) (phaseDiag ζ w) =
      fockForm (InfinitePlace E × I) z w := by
  simp only [fockForm_apply, dotProduct, Pi.star_apply, phaseDiag_apply, star_mul']
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hunit : star (ζ p.1) * ζ p.1 = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hζ p.1]
    norm_num
  calc (star (ζ p.1) * star (z p)) * (ζ p.1 * w p)
      = (star (ζ p.1) * ζ p.1) * (star (z p) * w p) := by ring
    _ = star (z p) * w p := by rw [hunit, one_mul]

/-- **Unitary invariance of `thetaShift` under per-place unit-modulus phase rotations `ζ`.** -/
lemma thetaShift_phaseDiag {I : Type} [Fintype I] {ζ : InfinitePlace E → ℂ}
    (hζ : ∀ w : InfinitePlace E, ‖ζ w‖ = 1)
    (y : InfinitePlace E × I → ℂ) (F : (InfinitePlace E × I → ℂ) → ℂ)
    (z : InfinitePlace E × I → ℂ) :
    (fockForm (InfinitePlace E × I)).thetaShift (phaseDiag ζ y)
        (fun u ↦ F (phaseDiag (fun w ↦ (ζ w)⁻¹) u)) (phaseDiag ζ z) =
      (fockForm (InfinitePlace E × I)).thetaShift y F z := by
  have hζ_ne (w : InfinitePlace E) : ζ w ≠ 0 :=
    norm_pos_iff.1 (by rw [hζ w]; exact one_pos)
  have h_inv_add : phaseDiag (fun w ↦ (ζ w)⁻¹) (phaseDiag ζ z + phaseDiag ζ y) = z + y := by
    funext p
    simp only [phaseDiag_apply, Pi.add_apply]
    rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ (hζ_ne p.1), one_mul]
  change Complex.exp (-(fockForm (InfinitePlace E × I) (phaseDiag ζ y) (phaseDiag ζ z) +
      fockForm (InfinitePlace E × I) (phaseDiag ζ y) (phaseDiag ζ y) / 2)) *
      F (phaseDiag (fun w ↦ (ζ w)⁻¹) (phaseDiag ζ z + phaseDiag ζ y)) =
    Complex.exp (-(fockForm (InfinitePlace E × I) y z +
      fockForm (InfinitePlace E × I) y y / 2)) * F (z + y)
  rw [fockForm_phaseDiag hζ, fockForm_phaseDiag hζ, h_inv_add]

/-- **Finite-image transport under principal rescaling + arbitrary integral unit:**
if `W₁.α = principalIdele r * a * W₂.α`, then `finiteImage W₁ (r • γ) = a⁻¹ • finiteImage W₂ γ`. -/
lemma finiteImage_principalRescale {I : Type} (W₁ W₂ : WeilData E) (r : Eˣ) (a : (Ô E)ˣ)
    (hα : W₁.α = principalIdele r * Units.map (Ô E).subtype.toMonoidHom a * W₂.α) (γ : I → E) :
    @finiteImage E I _ _ W₁ (r.val • γ) = a⁻¹.val.val • (@finiteImage E I _ _ W₂ γ) := by
  funext i
  change W₁.α⁻¹.val * algebraMap E (𝔸f E) (r.val * γ i) =
    a⁻¹.val.val * (W₂.α⁻¹.val * algebraMap E (𝔸f E) (γ i))
  have hr_inv : (principalIdele r)⁻¹.val * algebraMap E (𝔸f E) r.val = 1 :=
    (principalIdele r).inv_val
  rw [hα, mul_inv, mul_inv, Units.val_mul, Units.val_mul, map_mul]
  change ((principalIdele r)⁻¹.val * a⁻¹.val.val * W₂.α⁻¹.val) *
      (algebraMap E (𝔸f E) r.val * algebraMap E (𝔸f E) (γ i)) = _
  calc ((principalIdele r)⁻¹.val * a⁻¹.val.val * W₂.α⁻¹.val) *
          (algebraMap E (𝔸f E) r.val * algebraMap E (𝔸f E) (γ i))
      = ((principalIdele r)⁻¹.val * algebraMap E (𝔸f E) r.val) *
          (a⁻¹.val.val * (W₂.α⁻¹.val * algebraMap E (𝔸f E) (γ i))) := by ring
    _ = a⁻¹.val.val * (W₂.α⁻¹.val * algebraMap E (𝔸f E) (γ i)) := by rw [hr_inv, one_mul]

/-- **Ideal-lattice transport under principal rescaling + arbitrary integral unit:**
if `W₁.α = principalIdele r * a * W₂.α`, then `r • γ ∈ idealLattice W₁ ↔ γ ∈ idealLattice W₂`. -/
lemma idealLattice_principalRescale {I : Type} (W₁ W₂ : WeilData E) (r : Eˣ) (a : (Ô E)ˣ)
    (hα : W₁.α = principalIdele r * Units.map (Ô E).subtype.toMonoidHom a * W₂.α) (γ : I → E) :
    r.val • γ ∈ @idealLattice E I _ _ W₁ ↔ γ ∈ @idealLattice E I _ _ W₂ := by
  rw [@mem_idealLattice E I _ _ W₁, @mem_idealLattice E I _ _ W₂,
    finiteImage_principalRescale W₁ W₂ r a hα γ]
  constructor
  · intro h i
    have h' := (Ô E).mul_mem a.val.2 (h i)
    simpa [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Subring.coe_mul, Units.mul_inv] using h'
  · intro h i
    exact (Ô E).mul_mem a⁻¹.val.2 (h i)

/-- **Exact real-image phase rotation under principal `WeilData` rescaling (`erh-31` Record 69 §4):**
if `W₁.j * r * star r = W₂.j`, then
`realImage W₁ (r • γ) = phaseDiag (fun w ↦ Φ w r / ‖Φ w r‖) (realImage W₂ γ)`. -/
theorem realImage_principalRescale {I : Type} (W₁ W₂ : WeilData E) (r : Eˣ)
    (hj : W₁.j * r.val * star r.val = W₂.j) (γ : I → E) :
    @realImage E I _ _ W₁ (r.val • γ) =
      phaseDiag (fun w ↦ Φ w r.val / (‖Φ w r.val‖ : ℂ)) (@realImage E I _ _ W₂ γ) := by
  funext ⟨w, i⟩
  rw [phaseDiag_apply, @realImage_apply E I _ _ W₁, @realImage_apply E I _ _ W₂,
    @WeilData.val_scaleIdele_fst E _ _ W₁, @WeilData.val_scaleIdele_fst E _ _ W₂]
  have hr_ne : Φ w r.val ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (Φ w).injective (mem_nonZeroDivisors_of_ne_zero r.ne_zero)
  have hnorm_pos : 0 < ‖Φ w r.val‖ := norm_pos_iff.2 hr_ne
  have him_eq : (Φ w W₂.j).im = ‖Φ w r.val‖ ^ 2 * (Φ w W₁.j).im := by
    have h1 : Φ w W₂.j = Φ w W₁.j * (Φ w r.val * starRingEnd ℂ (Φ w r.val)) := by
      rw [← hj, map_mul, map_mul, mul_assoc]
      congr 2
      rw [← Complex.star_def, ← map_star_complex]
    rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, mul_comm]
  have hsqrt_eq : √(2 * Real.pi * (Φ w W₂.j).im) =
      ‖Φ w r.val‖ * √(2 * Real.pi * (Φ w W₁.j).im) := by
    rw [him_eq]
    have h_rearr : 2 * Real.pi * (‖Φ w r.val‖ ^ 2 * (Φ w W₁.j).im) =
        ‖Φ w r.val‖ ^ 2 * (2 * Real.pi * (Φ w W₁.j).im) := by ring
    rw [h_rearr, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hnorm_ne : (‖Φ w r.val‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hnorm_pos.ne'
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, div_inv_eq_mul, hsqrt_eq, Complex.ofReal_mul]
  field_simp [hnorm_ne]

/-- **Exact period-lattice phase rotation (`erh-31` Record 69 §4):**
under `W₁.j * r * star r = W₂.j` and `W₁.α = principalIdele r * a * W₂.α` (for ANY global `r : Eˣ`
and ANY integral unit `a : (Ô E)ˣ`), the period lattice `realLattice W₁` is the EXACT unitary
phase-rotation image of `realLattice W₂` by `ζ w = Φ w r / ‖Φ w r‖`! -/
theorem realLattice_principalRescale {I : Type} (W₁ W₂ : WeilData E) (r : Eˣ) (a : (Ô E)ˣ)
    (hj : W₁.j * r.val * star r.val = W₂.j)
    (hα : W₁.α = principalIdele r * Units.map (Ô E).subtype.toMonoidHom a * W₂.α) :
    @realLattice E I _ _ W₁ =
      (@realLattice E I _ _ W₂).map
        ((phaseDiag (fun w ↦ Φ w r.val / (‖Φ w r.val‖ : ℂ))).restrictScalars ℤ) := by
  ext z
  change z ∈ (@idealLattice E I _ _ W₁).map (@realImageHom E I _ _ W₁) ↔
    z ∈ Submodule.map _ (@realLattice E I _ _ W₂)
  rw [AddSubgroup.mem_map, Submodule.mem_map]
  constructor
  · rintro ⟨γ₁, hγ₁, rfl⟩
    let γ₂ : I → E := r⁻¹.val • γ₁
    have hγ_eq : r.val • γ₂ = γ₁ := by
      simp [γ₂, smul_smul]
    have hγ₂ : γ₂ ∈ @idealLattice E I _ _ W₂ :=
      (idealLattice_principalRescale W₁ W₂ r a hα γ₂).1 (hγ_eq.symm ▸ hγ₁)
    refine ⟨@realImage E I _ _ W₂ γ₂, ⟨γ₂, hγ₂, rfl⟩, ?_⟩
    change phaseDiag (fun w ↦ Φ w r.val / (‖Φ w r.val‖ : ℂ)) (@realImage E I _ _ W₂ γ₂) =
      @realImage E I _ _ W₁ γ₁
    rw [← realImage_principalRescale W₁ W₂ r hj γ₂, hγ_eq]
  · rintro ⟨u, ⟨γ₂, hγ₂, rfl⟩, rfl⟩
    refine ⟨r.val • γ₂, (idealLattice_principalRescale W₁ W₂ r a hα γ₂).2 hγ₂, ?_⟩
    exact realImage_principalRescale W₁ W₂ r hj γ₂

/-- **Exact Riemann-form invariance under principal `WeilData` rescaling:**
if `W₁.j * r * star r = W₂.j`, then `ratRiemannForm W₁ (r • γ) (r • γ') = ratRiemannForm W₂ γ γ'`. -/
theorem ratRiemannForm_principalRescale {I : Type} [Fintype I] (W₁ W₂ : WeilData E) (r : Eˣ)
    (hj : W₁.j * r.val * star r.val = W₂.j) (γ γ' : I → E) :
    @ratRiemannForm E I _ _ W₁ _ (r.val • γ) (r.val • γ') = @ratRiemannForm E I _ _ W₂ _ γ γ' := by
  have hζ (w : InfinitePlace E) : ‖Φ w r.val / (‖Φ w r.val‖ : ℂ)‖ = 1 := by
    have hr_ne : Φ w r.val ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (Φ w).injective (mem_nonZeroDivisors_of_ne_zero r.ne_zero)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_pos_iff.2 hr_ne).ne']
  dsimp only [ratRiemannForm]
  rw [New.riemannForm_def, New.riemannForm_def,
    realImage_principalRescale W₁ W₂ r hj γ, realImage_principalRescale W₁ W₂ r hj γ',
    fockForm_phaseDiag hζ, fockForm_phaseDiag hζ]

/-- **Exact Appell–Humbert multiplier invariance under `D : WeilDataChange W₁ W₂ r` with `D.u = 1`:**
for every `γ ∈ idealLattice W₂` and every `z : InfinitePlace E × I → ℂ`,
`ahMultiplier W₁ (r • γ) (phaseDiag D.phase z) = ahMultiplier W₂ γ z`! -/
theorem ahMultiplier_principalRescale {I : Type} [Fintype I] {W₁ W₂ : WeilData E} {r : Eˣ}
    (D : WeilDataChange W₁ W₂ r) (hu : D.u = 1)
    {γ : I → E} (hγ : γ ∈ @idealLattice E I _ _ W₂) (z : InfinitePlace E × I → ℂ) :
    @ERH.VacuumDescent.ahMultiplier E I _ _ W₁ _ (r.val • γ) (phaseDiag D.phase z) =
      @ERH.VacuumDescent.ahMultiplier E I _ _ W₂ _ γ z := by
  have hα : W₁.α = principalIdele r * Units.map (Ô E).subtype.toMonoidHom (1 : (Ô E)ˣ) * W₂.α := by
    apply Units.ext
    have h1 := D.alpha_eq
    rw [hu] at h1
    simpa [principalIdele] using h1
  have hfin : @finiteImage E I _ _ W₁ (r.val • γ) = @finiteImage E I _ _ W₂ γ := by
    simpa using finiteImage_principalRescale W₁ W₂ r 1 hα γ
  have hsemi : @stdLattice.semichar E I _ _ W₁ _ (@finiteImage E I _ _ W₁ (r.val • γ)) =
      @stdLattice.semichar E I _ _ W₂ _ (@finiteImage E I _ _ W₂ γ) := by
    rw [hfin]
    exact D.semichar_eq_of_mem_stdLattice hγ
  have hreal : @realImage E I _ _ W₁ (r.val • γ) = phaseDiag D.phase (@realImage E I _ _ W₂ γ) :=
    realImage_principalRescale W₁ W₂ r D.j_eq γ
  change (@stdLattice.semichar E I _ _ W₁ _ (@finiteImage E I _ _ W₁ (r.val • γ)))⁻¹ *
      Complex.exp (fockForm (InfinitePlace E × I) (@realImage E I _ _ W₁ (r.val • γ)) (phaseDiag D.phase z) +
        fockForm (InfinitePlace E × I) (@realImage E I _ _ W₁ (r.val • γ))
          (@realImage E I _ _ W₁ (r.val • γ)) / 2) = _
  rw [hsemi, hreal, fockForm_phaseDiag D.norm_phase, fockForm_phaseDiag D.norm_phase]
  rfl

/-- **Exact invariance of rational-torsion theta readings at `0` under `D : WeilDataChange W₁ W₂ r`:**
for every `γ : I → E` and every function `F₂ : (InfinitePlace E × I → ℂ) → ℂ`,
`ratShift W₁ (r • γ) (fun z ↦ F₂ (phaseDiag (D.phase ·)⁻¹ z)) 0 = ratShift W₂ γ F₂ 0`. -/
theorem ratShift_principalRescale_zero {I : Type} [Fintype I] {W₁ W₂ : WeilData E} {r : Eˣ}
    (D : WeilDataChange W₁ W₂ r) (γ : I → E) (F₂ : (InfinitePlace E × I → ℂ) → ℂ) :
    @ratShift E I _ _ W₁ _ (r.val • γ) (fun z ↦ F₂ (phaseDiag (fun w ↦ (D.phase w)⁻¹) z)) 0 =
      @ratShift E I _ _ W₂ _ γ F₂ 0 := by
  have hreal : @realImage E I _ _ W₁ (r.val • γ) = phaseDiag D.phase (@realImage E I _ _ W₂ γ) :=
    realImage_principalRescale W₁ W₂ r D.j_eq γ
  have h1 := thetaShift_phaseDiag D.norm_phase (@realImage E I _ _ W₂ γ) F₂ 0
  rw [map_zero, ← hreal] at h1
  exact h1

end PrincipalRescaleGeometricInvariance

section RawOneSidedCosetComposition

/-! ### Clean, timeout-free rank-1 vacuum-translate composition and bottom-coset × reflex-fixing
composition directly into `ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt` (`carbon-19` / `carbon-30`) -/

/-- Rank-1 vacuum-translate jet conjugation between any two CM fields `(E₀, W₀)` and `(E', W')`
along a ring isomorphism `φ : E₀ ≃+* E'`, automorphism `τ : ℂ ≃+* ℂ`, place equivalence `e`,
and per-place scales `(t₀, t₁)`. -/
def IsRankOneStepJetConj {E₀ E' : Type} [Field E₀] [CMType E₀] [WeilData E₀]
    [Field E'] [CMType E'] [WeilData E']
    (φ : E₀ ≃+* E') (τ : ℂ ≃+* ℂ) (e : InfinitePlace E₀ ≃ InfinitePlace E')
    (t₀ : InfinitePlace E₀ → ℂ) (t₁ : InfinitePlace E' → ℂ) : Prop :=
  ∃ F : 𝒮 (stdSpace E' Unit),
    F ∈ (stdSpace E' Unit).finitePart ∧
    ∀ x : Unit → 𝔸f E₀,
      Space.IsJetConjugateToPi (τ : ℂ →+* ℂ) e t₀ t₁
        ((stdSpace E₀ Unit).ϱ (finVec x) (stdSpace E₀ Unit).vacElem)
        ((stdSpace E' Unit).ϱ (finVec (adeleMap φ.toRingHom ∘ x)) F)

private lemma mvPowerSeries_rename_map_comm {X Y : Type*} (f : X → Y) [Filter.TendstoCofinite f]
    (σ : ℂ →+* ℂ) (F : MvPowerSeries X ℂ) :
    (F.rename f).map σ = (F.map σ).rename f := by
  ext α
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rename, MvPowerSeries.coeff_rename, map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ (MvPowerSeries.coeff_map _ _ _).symm

/-- **Rank-1 vacuum-translate composition across three arbitrary CM fields `(E, E₁, E₂)`:**
composes `IsRankOneStepJetConj φ₁ σ₁ e₁ s₀ t₁` and `IsRankOneStepJetConj φ₂ σ₂ e₂ t₁ t₂` into
`IsRankOneStepJetConj (φ₁.trans φ₂) σ₁₂ (e₁.trans e₂) s₀ t₂` via
`ERH.PhysicalTransport.exists_isJetConjugationToPi_of_translates` and
`New.stdLattice.map_selfDualAddChar_cocycle`. -/
theorem IsRankOneStepJetConj.comp
    {E E₁ E₂ : Type} [Field E] [CMType E] [WeilData E]
    [Field E₁] [CMType E₁] [WeilData E₁] [Field E₂] [CMType E₂] [WeilData E₂]
    {φ₁ : E ≃+* E₁} {φ₂ : E₁ ≃+* E₂}
    {σ₁ σ₂ σ₁₂ : ℂ ≃+* ℂ} (hσ : σ₂ * σ₁ = σ₁₂)
    {e₁ : InfinitePlace E ≃ InfinitePlace E₁} {e₂ : InfinitePlace E₁ ≃ InfinitePlace E₂}
    {s₀ : InfinitePlace E → ℂ} {t₁ : InfinitePlace E₁ → ℂ} {t₂ : InfinitePlace E₂ → ℂ}
    (ht₁ : ∀ w, t₁ w ≠ 0) (ht₂ : ∀ w, t₂ w ≠ 0)
    (hsd₁ : ∀ z : 𝔸f E,
      σ₁ (stdLattice.selfDualAddChar E z) = stdLattice.selfDualAddChar E₁ (adeleMap φ₁.toRingHom z))
    (hsemi₁ : ∀ z : 𝔸f E, z ∈ Ô E →
      σ₁ (stdLattice.semichar (E := E) (fun _ : Unit ↦ z)) =
        stdLattice.semichar (E := E₁) (fun _ : Unit ↦ adeleMap φ₁.toRingHom z))
    (hsd₂ : ∀ z : 𝔸f E₁,
      σ₂ (stdLattice.selfDualAddChar E₁ z) = stdLattice.selfDualAddChar E₂ (adeleMap φ₂.toRingHom z))
    (hsemi₂ : ∀ z : 𝔸f E₁, z ∈ Ô E₁ →
      σ₂ (stdLattice.semichar (E := E₁) (fun _ : Unit ↦ z)) =
        stdLattice.semichar (E := E₂) (fun _ : Unit ↦ adeleMap φ₂.toRingHom z))
    (h₁ : IsRankOneStepJetConj φ₁ σ₁ e₁ s₀ t₁)
    (h₂ : IsRankOneStepJetConj φ₂ σ₂ e₂ t₁ t₂) :
    IsRankOneStepJetConj (φ₁.trans φ₂) σ₁₂ (e₁.trans e₂) s₀ t₂ := by
  obtain ⟨F₁, hF₁, hJ₁⟩ := h₁
  obtain ⟨F₂, hF₂, hJ₂⟩ := h₂
  have h_span (F : Type) [Field F] [CMType F] [WeilData F] :
      (stdSpace F Unit).finitePart ≤
        Submodule.span ℂ (Set.range fun x : Unit → 𝔸f F ↦
          (stdSpace F Unit).ϱ (finVec x) (stdSpace F Unit).vacElem) := by
    unfold Space.finitePart
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    change stdLattice.semichar x • (stdSpace F Unit).ϱ (finVec x) (stdSpace F Unit).vacElem ∈ _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  obtain ⟨L₁, hL₁, -⟩ :=
    ERH.PhysicalTransport.exists_isJetConjugationToPi_of_translates
      (stdSpace E Unit) (stdSpace E₁ Unit) (σ := σ₁) (e := e₁) (s₀ := s₀) (t := t₁)
      (β := (adeleMap φ₁.toRingHom).toAddMonoidHom) ht₁
      (fun {x} hx ↦ stdLattice.map_semichar_of_unit (σ₁ : ℂ →+* ℂ) (adeleMap φ₁.toRingHom) hsemi₁ hx)
      (fun x y ↦ stdLattice.map_selfDualAddChar_cocycle (σ := (σ₁ : ℂ →+* ℂ)) φ₁ hsd₁ x y)
      (h_span E) hF₁ hJ₁
  obtain ⟨L₂, hL₂, -⟩ :=
    ERH.PhysicalTransport.exists_isJetConjugationToPi_of_translates
      (stdSpace E₁ Unit) (stdSpace E₂ Unit) (σ := σ₂) (e := e₂) (s₀ := t₁) (t := t₂)
      (β := (adeleMap φ₂.toRingHom).toAddMonoidHom) ht₂
      (fun {x} hx ↦ stdLattice.map_semichar_of_unit (σ₂ : ℂ →+* ℂ) (adeleMap φ₂.toRingHom) hsemi₂ hx)
      (fun x y ↦ stdLattice.map_selfDualAddChar_cocycle (σ := (σ₂ : ℂ →+* ℂ)) φ₂ hsd₂ x y)
      (h_span E₁) hF₂ hJ₂
  have hcomp_σ : (σ₂ : ℂ →+* ℂ).comp (σ₁ : ℂ →+* ℂ) = (σ₁₂ : ℂ →+* ℂ) :=
    RingHom.ext fun z ↦ by rw [← hσ]; rfl
  have hcomp_φ (x : Unit → 𝔸f E) :
      adeleMap φ₂.toRingHom ∘ (adeleMap φ₁.toRingHom ∘ x) =
        adeleMap (φ₁.trans φ₂).toRingHom ∘ x := by
    funext i
    exact adeleMap_adeleMap φ₂.toRingHom φ₁.toRingHom (x i)
  have : Filter.TendstoCofinite (Prod.map e₁.symm (id : Unit → Unit)) :=
    ⟨(e₁.symm.injective.prodMap Function.injective_id).tendsto_cofinite⟩
  refine ⟨L₂ (L₁ (stdSpace E Unit).vacElem),
    hL₂.scalesTranslations.map_mem (hL₁.scalesTranslations.map_mem Space.vacElem_mem_finitePart),
    fun x ↦ ?_⟩
  have hmem₁ : (stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem ∈ (stdSpace E Unit).finitePart :=
    Space.rho_finVec_mem_finitePart x Space.vacElem_mem_finitePart
  have h_rho₁ := hL₁.scalesTranslations.map_rho Space.vacElem_mem_finitePart x
  have h_rho₂ := hL₂.scalesTranslations.map_rho
    (hL₁.scalesTranslations.map_mem Space.vacElem_mem_finitePart)
    ((adeleMap φ₁.toRingHom).toAddMonoidHom ∘ x)
  have h_rho₁₂ :
      L₂ (L₁ ((stdSpace E Unit).ϱ (finVec x) (stdSpace E Unit).vacElem)) =
        (stdSpace E₂ Unit).ϱ (finVec (adeleMap (φ₁.trans φ₂).toRingHom ∘ x))
          (L₂ (L₁ (stdSpace E Unit).vacElem)) := by
    rw [h_rho₁, h_rho₂]
    exact congrArg (fun y ↦ (stdSpace E₂ Unit).ϱ (finVec y) (L₂ (L₁ (stdSpace E Unit).vacElem)))
      (hcomp_φ x)
  dsimp only [Space.IsJetConjugateToPi]
  rw [← h_rho₁₂, ← hcomp_σ, ← MvPowerSeries.map_map, hL₁.isJetConjugate _ hmem₁,
    mvPowerSeries_rename_map_comm (Prod.map e₁.symm (id : Unit → Unit)) (σ₂ : ℂ →+* ℂ),
    hL₂.isJetConjugate _ (hL₁.scalesTranslations.map_mem hmem₁), MvPowerSeries.rename_rename]
  congr 1

section BottomCosetRawComposition

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  (P : Parameters k) (s : ℕ) [Algebra (P.E s) Ω]

omit [Algebra (P.E s) Ω] in
/-- Exact cocycle composition of `placeEquivOfRingEquiv` on `WithPlaceEmbedding (P.E s) (CMType.conjBy σ₀)`. -/
lemma placeEquivOfRingEquiv_trans_conjBy (σ₀ σ : ℂ ≃+* ℂ) :
    let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding
    (placeEquivOfRingEquiv (P.E s) σ₀).trans (placeEquivOfRingEquiv E₀ (σ * σ₀⁻¹)) =
      placeEquivOfRingEquiv (P.E s) σ := by
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding
  refine Equiv.ext fun v ↦ ?_
  change InfinitePlace.mk (((σ * σ₀⁻¹ : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp
      ((CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding.Φ (placeEquivOfRingEquiv (P.E s) σ₀ v))) =
    InfinitePlace.mk ((σ : ℂ →+* ℂ).comp (Φ v))
  congr 1
  ext x
  change (σ * σ₀⁻¹) ((CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding.Φ
      (placeEquivOfRingEquiv (P.E s) σ₀ v) x) = σ (Φ v x)
  rw [← (inferInstance : CMType (P.E s)).conjBy_Phi σ₀ v x]
  change σ (σ₀⁻¹ (σ₀ (Φ v x))) = σ (Φ v x)
  simp

/-- **End-to-end bottom-coset `σ₀` × reflex-fixing `τ = σ * σ₀⁻¹` composition directly into
`ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt` (`EF-PLAN-001` Lane CONJUGATION, `carbon-1 → carbon-19 / carbon-30`):**
given `h₀ : IsRawOneSidedCMThetaConjAt P s s₀ F μ_emb σ₀ W₀ π₀ b₀` on ANY bottom-coset representative
`σ₀`, ANY `σ` in the same bottom-CM-type coset (`(CMType.conjBy σ).toPlaceEmbedding = (CMType.conjBy σ₀).toPlaceEmbedding`),
and a reflex-fixing `IsRankOneStepJetConj` witness for `τ = σ * σ₀⁻¹` on the canonically constructed
`W_comp`, unconditionally discharges `IsRawOneSidedCMThetaConjAt P s s₀ F μ_emb σ W_comp π_u b_comp`. -/
theorem exists_isRawOneSidedCMThetaConjAt_of_bottomCoset_and_reflexJet
    (s₀ : P.Φ s → ℂ)
    (F : IntermediateField ℚ ℂ) [NumberField F]
    (μ_emb : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (σ₀ σ : ℂ ≃+* ℂ)
    (hpe : (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding =
      (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding)
    {π₀ : P.Fˣ} {b₀ : (𝔸f P.F)ˣ}
    {W₀ : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding)}
    (h₀ : @ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ_emb σ₀
      (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding.Φ
      (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding.mk_Φ
      (placeEquivOfRingEquiv (P.E s) σ₀) W₀ π₀ b₀)
    (b : WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding →ₐ[ℚ]
      galoisClosureC (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding))
    (h_reflex_jet :
      let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding
      let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
      let τ : ℂ ≃+* ℂ := σ * σ₀⁻¹
      letI : Algebra E₀ Ω := ‹Algebra (P.E s) Ω›
      letI : Algebra (CMType.reflexField E₀) Ω := CMType.tateReflexAlgebra E₀
      ∀ (hτ : ∀ x : CMType.reflexField E₀, τ (x.val : ℂ) = (x.val : ℂ))
        (a : (𝔸f (CMType.reflexField E₀))ˣ),
        artinMap Gal(Ω / CMType.reflexField E₀) a = CMType.tateRestrictReflex E₀ τ hτ →
        ∀ (t₀ : InfinitePlace E₀ → ℂ),
          (∀ w, t₀ w ≠ 0) →
          (∀ v : P.Φ s, Real.log (‖t₀ (placeEquivOfRingEquiv (P.E s) σ₀ v)‖ ^ 2) =
            μ_emb (σ₀.toRingHom.comp F.val.toRingHom).toRatAlgHom v) →
          ∀ (b_F : P.Fˣ) (π_σ : 𝓞 P.F) (b_comp : (𝔸f P.F)ˣ) (W_comp : WeilData E'),
            b_comp = principalIdele b_F * a.map (bottomReflexFiniteNorm_conjBy P s σ₀ b) * b₀ →
            artinMap Gal(Ω / E₀)
                (Units.map (finAdeleIncl P.F (P.E s)).toMonoidHom
                  (principalIdele b_F * a.map (bottomReflexFiniteNorm_conjBy P s σ₀ b))) =
              CMType.tateHalfTransfer E₀ (CMType.tateRestrict τ) →
            (4 : 𝓞 P.F) ∣ π_σ - 1 →
            (∀ z : 𝔸f (P.E s),
              τ (@stdLattice.selfDualAddChar E₀ _ _ W₀ z) =
                @stdLattice.selfDualAddChar E' _ _ W_comp z) →
            (∀ {n : Type} [Fintype n] (x : n → 𝔸f (P.E s)), x ∈ stdLattice (P.E s) n →
              τ (@stdLattice.semichar E₀ n _ _ W₀ _ x) =
                @stdLattice.semichar E' n _ _ W_comp _ x) →
            (∀ w : InfinitePlace (P.E s),
              ERH.VacuumDescent.uniformGaussianRate P ≤
                Real.pi * ((CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.Φ w
                  (@WeilData.j E' _ _ W_comp)).im) →
            ∃ t_comp : InfinitePlace E' → ℂ,
              (∀ w, t_comp w ≠ 0) ∧
              (∀ v : P.Φ s, Real.log (‖t_comp (placeEquivOfRingEquiv (P.E s) σ v)‖ ^ 2) =
                μ_emb (σ.toRingHom.comp F.val.toRingHom).toRatAlgHom v) ∧
              @IsRankOneStepJetConj E₀ E' _ _ W₀ _ _ W_comp
                (RingEquiv.refl (P.E s)) τ (placeEquivOfRingEquiv E₀ τ) t₀ t_comp) :
    ∃ (π_u : P.Fˣ) (b_comp : (𝔸f P.F)ˣ)
      (W_comp : WeilData (WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding)),
      @ERH.IntrinsicWeil.IsRawOneSidedCMThetaConjAt k _ _ _ P s s₀ F _ μ_emb σ
        (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.Φ
        (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding.mk_Φ
        (placeEquivOfRingEquiv (P.E s) σ) W_comp π_u b_comp := by
  let E₀ := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ₀).toPlaceEmbedding
  let E' := WithPlaceEmbedding (P.E s) (CMType.conjBy (E := P.E s) σ).toPlaceEmbedding
  let τ : ℂ ≃+* ℂ := σ * σ₀⁻¹
  let : Algebra E₀ Ω := ‹Algebra (P.E s) Ω›
  let : Algebra (CMType.reflexField E₀) Ω := CMType.tateReflexAlgebra E₀
  have hsd₀ : ∀ z : 𝔸f (P.E s),
      σ₀ (stdLattice.selfDualAddChar (P.E s) z) = @stdLattice.selfDualAddChar E₀ _ _ W₀ z :=
    selfDualAddChar_of_isRawOneSidedCMThetaConjAt h₀
  obtain ⟨hnorm₀, him₀, -, -, hsemi₀, t₀, ht₀, hμ₀, F₀, hF₀_mem, hJ₀⟩ := h₀
  obtain ⟨hτ, h_all⟩ :=
    exists_composite_rawOneSided_weilData_of_bottomCoset_and_reflexTate P s σ₀ σ hpe hnorm₀ him₀ b
  obtain ⟨a, ha, -⟩ := CMType.exists_reflex_representative E₀ b τ hτ
  obtain ⟨b_F, π_σ, π_u, b_comp, W_comp, -, -, hπ_four, hb_comp, h_artin, hnorm_comp, him_comp,
    hW_j, hW_α, -, hsemi_comp, hrate_comp, h_step⟩ := h_all a ha
  obtain ⟨hsd_τ, hsemi_τ⟩ := h_step W₀ hsd₀ hsemi₀
  obtain ⟨t_comp, ht_comp, hμ_comp, hstep_jet⟩ :=
    h_reflex_jet hτ a ha t₀ ht₀ hμ₀ b_F π_σ b_comp W_comp hb_comp h_artin hπ_four
      hsd_τ hsemi_τ hrate_comp
  let φ₁ : P.E s ≃+* E₀ := RingEquiv.refl (P.E s)
  let φ₂ : E₀ ≃+* E' := RingEquiv.refl (P.E s)
  have hid₁ (z : 𝔸f (P.E s)) : adeleMap φ₁.toRingHom z = z := adeleMap_id z
  have hid₂ (z : 𝔸f E₀) : adeleMap φ₂.toRingHom z = z := adeleMap_id z
  have hid₁₂ (z : 𝔸f (P.E s)) : adeleMap (φ₁.trans φ₂).toRingHom z = z := adeleMap_id z
  have hσ_eq : τ * σ₀ = σ := by simp [τ]
  have he_eq : ((placeEquivOfRingEquiv (P.E s) σ₀ : P.Φ s ≃ InfinitePlace E₀).trans
      (placeEquivOfRingEquiv E₀ τ : InfinitePlace E₀ ≃ InfinitePlace E')) =
      (placeEquivOfRingEquiv (P.E s) σ : P.Φ s ≃ InfinitePlace E') :=
    placeEquivOfRingEquiv_trans_conjBy P s σ₀ σ
  have hstep₀ : @IsRankOneStepJetConj (P.E s) E₀ _ _ _ _ _ W₀
      φ₁ σ₀ (placeEquivOfRingEquiv (P.E s) σ₀) s₀ t₀ :=
    ⟨F₀, hF₀_mem, fun x ↦ by
      have hx : adeleMap φ₁.toRingHom ∘ x = x := funext fun i ↦ hid₁ (x i)
      simpa only [hx] using hJ₀ x⟩
  obtain ⟨F₁₂, hF₁₂_mem, hJ₁₂⟩ :=
    @IsRankOneStepJetConj.comp (P.E s) E₀ E' _ _ _ _ _ W₀ _ _ W_comp
      φ₁ φ₂ σ₀ τ σ hσ_eq
      (placeEquivOfRingEquiv (P.E s) σ₀ : P.Φ s ≃ InfinitePlace E₀)
      (placeEquivOfRingEquiv E₀ τ : InfinitePlace E₀ ≃ InfinitePlace E')
      s₀ t₀ t_comp ht₀ ht_comp
      (fun z ↦ by simpa only [hid₁] using hsd₀ z)
      (fun z hz ↦ by simpa only [hid₁] using hsemi₀ z hz)
      (fun z ↦ by simpa only [hid₂] using hsd_τ z)
      (fun z hz ↦ by simpa only [hid₂] using hsemi_τ (fun _ : Unit ↦ z) (fun _ ↦ hz))
      hstep₀ hstep_jet
  refine ⟨π_u, b_comp, W_comp, hnorm_comp, him_comp, hW_j, hW_α,
    fun z hz ↦ hsemi_comp (fun _ : Unit ↦ z) (fun _ ↦ hz),
    t_comp, ht_comp, hμ_comp, F₁₂, hF₁₂_mem, fun x ↦ ?_⟩
  have hx : adeleMap (φ₁.trans φ₂).toRingHom ∘ x = x := funext fun i ↦ hid₁₂ (x i)
  have h1 := hJ₁₂ x
  dsimp only [Space.IsJetConjugateToPi] at h1 ⊢
  rw [hx] at h1
  refine h1.trans (congrArg (fun f ↦ MvPowerSeries.rename f _) ?_)
  funext ⟨w, _⟩
  exact Prod.ext (congrArg (fun eqv : P.Φ s ≃ InfinitePlace E' ↦ eqv.symm w) he_eq) rfl

end BottomCosetRawComposition

end RawOneSidedCosetComposition

/-! ## §8. Arbitrary-Chart `GL I F` Scaled-Lattice Degree Invariance & `(L1)+(L2)` Stage Discriminant Correction

Bridges Team E T10's arbitrary-chart `ScaledReciprocity` (`8e043d532f51`, where `w : P.Φ s → Γ(A, U)` is
ANY algebraic Lie chart over `K` — no `dual`, no `integ`, no `diagonal` — and `B : GL (P.Φ s) F` is the
change-of-frame matrix over `K ≤ F` with `B *ᵥ (Φ · a * x) = (m a) *ᵥ (B *ᵥ x)`) directly to `(L1)+(L2)`
(`YuanZhangStageIndex.h_idx_of_cyclic_lieLattice`):

1. `markedAxisLattice le B E`: pulls the base-changed integral Lie lattice `extLattice (coordMap K F ι) E`
   back along `B⁻¹` into the marked eigen-axes over `F`.
2. `deg_ofPeriods_one_add_log_absNorm_det_eq_deg_markedAxisLattice`: proves unconditionally
   `2 * deg (ofPeriods 1 1) E + (2 / [F : ℚ]) * log |Nm_{F/ℚ}(det B)| = 2 * deg (ofPeriods 1 1) (markedAxisLattice le B E)`.
3. `markedAxisLattice_stable_of_intertwine` & `markedAxisLattice_cyclic_of_lieLattice_cyclic`: proves
   that the `𝓞 (P.E s)`-stability AND local cyclicity over `𝓞 (P.E s) ⊗ 𝓞 F` of `markedAxisLattice`
   follow automatically from `hw : IsLieChart A (genericBase K) U w m`, the intertwining identity
   `B *ᵥ (Φ · a * x) = (m a) *ᵥ (B *ᵥ x)`, and local cyclicity of the original `K`-lattice `lieLattice A w`.
4. `finiteCorrection_eq_stageDiscrCorrection_of_cyclic_{markedAxisLattice,lieLattice}` &
   `sum_avg_of_scaledPeriodDatum_and_cyclic_lieLattice`: discharges the exact finite-correction equation
   `2 * deg (ofPeriods 1 1) (lieLattice A w) + (2 / [F : ℚ]) * log |Nm(det B)| = stageDiscrCorrection P s`
   and full `hμ_det` for ANY algebraic Lie chart `w` over `K`. -/

section ScaledChartLatticeIndex

open CategoryTheory AlgebraicGeometry CommRingCat Matrix

/-- The integral lattice `E ⊆ K^ι` extended to `𝓞 F` and transported by `B⁻¹` into the marked axes
over `F` (where `B : GL ι F` sends marked-axis vectors to coordinates in the algebraic chart `w`). -/
def markedAxisLattice
    {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F]
    (le : K ≤ F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : GL ι F) (E : Submodule (𝓞 K) (ι → K)) : Submodule (𝓞 F) (ι → F) :=
  letI : Algebra K F := (IntermediateField.inclusion le).toAlgebra
  (New.Arakelov.extLattice (K' := F) (New.Arakelov.coordMap K F ι) E).map
    ((Matrix.toLin' B⁻¹.val).restrictScalars (𝓞 F))

lemma markedAxisLattice_fg
    {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F]
    (le : K ≤ F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : GL ι F) {E : Submodule (𝓞 K) (ι → K)} (hE : E.FG) :
    (markedAxisLattice le B E).FG := by
  let : Algebra K F := (IntermediateField.inclusion le).toAlgebra
  exact (New.Arakelov.extLattice_fg (K := K) (K' := F) New.Arakelov.coordMap_smul hE).map _

lemma mem_markedAxisLattice_iff
    {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F]
    (le : K ≤ F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : GL ι F) (E : Submodule (𝓞 K) (ι → K)) (x : ι → F) :
    letI : Algebra K F := (IntermediateField.inclusion le).toAlgebra
    x ∈ markedAxisLattice le B E ↔
      B.val *ᵥ x ∈ New.Arakelov.extLattice (K' := F) (New.Arakelov.coordMap K F ι) E := by
  let : Algebra K F := (IntermediateField.inclusion le).toAlgebra
  constructor
  · rintro ⟨y, hy, rfl⟩
    change B.val *ᵥ (B⁻¹.val *ᵥ y) ∈ _
    rw [Matrix.mulVec_mulVec]
    have hmul : B.val * B⁻¹.val = 1 := by simp
    rw [hmul, Matrix.one_mulVec]
    exact hy
  · intro hx
    refine ⟨B.val *ᵥ x, hx, ?_⟩
    change B⁻¹.val *ᵥ (B.val *ᵥ x) = x
    rw [Matrix.mulVec_mulVec]
    have hmul : B⁻¹.val * B.val = 1 := by simp
    rw [hmul, Matrix.one_mulVec]

/-- Every frame of `extLattice (coordMap K F ι) E` has `#ι` vectors whenever every frame of `E`
has `#ι` vectors. -/
lemma card_eq_of_isFrame_extLattice
    {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F]
    (le : K ≤ F) {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Submodule (𝓞 K) (ι → K)} (hE : E.FG)
    (hfull : ∀ {r : ℕ} (v : Fin r → ι → K), New.Arakelov.IsFrame K E v → r = Fintype.card ι) :
    letI : Algebra K F := (IntermediateField.inclusion le).toAlgebra
    ∀ {r : ℕ} (u : Fin r → ι → F),
      New.Arakelov.IsFrame F (New.Arakelov.extLattice (K' := F) (New.Arakelov.coordMap K F ι) E) u →
      r = Fintype.card ι := by
  let : Algebra K F := (IntermediateField.inclusion le).toAlgebra
  intro r u hu
  obtain ⟨v, hv⟩ := New.Arakelov.exists_isFrame E hE
  have hv_card : New.Arakelov.latRank K E = Fintype.card ι := hfull v hv
  have hv_ext : New.Arakelov.IsFrame F
      (New.Arakelov.extLattice (K' := F) (New.Arakelov.coordMap K F ι) E)
      (New.Arakelov.coordMap K F ι ∘ v) :=
    hv.extLattice New.Arakelov.coordMap_smul (New.Arakelov.linearIndependent_coordMap v hv.2.1)
  have hspan_eq : Submodule.span F (Set.range u) =
      Submodule.span F (Set.range (New.Arakelov.coordMap K F ι ∘ v)) := by
    have h1 : Submodule.span F (Set.range u) =
        Submodule.span F (New.Arakelov.extLattice (K' := F) (New.Arakelov.coordMap K F ι) E : Set (ι → F)) :=
      le_antisymm (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span (hu.1 i)))
        (Submodule.span_le.2 hu.2.2)
    have h2 : Submodule.span F (Set.range (New.Arakelov.coordMap K F ι ∘ v)) =
        Submodule.span F (New.Arakelov.extLattice (K' := F) (New.Arakelov.coordMap K F ι) E : Set (ι → F)) :=
      le_antisymm (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span (hv_ext.1 i)))
        (Submodule.span_le.2 hv_ext.2.2)
    exact h1.trans h2.symm
  have hfin1 : Module.finrank F (Submodule.span F (Set.range u)) = r := by
    rw [finrank_span_eq_card hu.2.1, Fintype.card_fin]
  have hfin2 : Module.finrank F (Submodule.span F (Set.range (New.Arakelov.coordMap K F ι ∘ v))) =
      Fintype.card ι := by
    rw [finrank_span_eq_card hv_ext.2.1, Fintype.card_fin, hv_card]
  rw [← hfin1, hspan_eq, hfin2]

/-- **Exact `GL ι F` change-of-frame identity for the Euclidean chart-lattice degree:**
for ANY number field extension `K ≤ F`, ANY full-rank finitely generated `𝓞 K`-lattice `E ⊆ K^ι`,
and ANY invertible frame matrix `B : GL ι F`,
`2 * deg (ofPeriods 1 1) E + (2 / [F : ℚ]) * log |Nm_{F/ℚ}(det B)| = 2 * deg (ofPeriods 1 1) (markedAxisLattice le B E)`. -/
theorem deg_ofPeriods_one_add_log_absNorm_det_eq_deg_markedAxisLattice
    {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F]
    (le : K ≤ F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : GL ι F) {E : Submodule (𝓞 K) (ι → K)} (hE : E.FG)
    (hfull : ∀ {r : ℕ} (v : Fin r → ι → K), New.Arakelov.IsFrame K E v → r = Fintype.card ι) :
    2 * New.Arakelov.deg (New.Arakelov.HermFam.ofPeriods
          (fun _ : K →+* ℂ ↦ (1 : Matrix ι ι ℂ)) (by simp) (fun _ ↦ 1) (fun _ ↦ one_pos)) E +
      (2 / (Module.finrank ℚ F : ℝ)) * Real.log |(Algebra.norm ℚ B.val.det : ℝ)| =
    2 * New.Arakelov.deg (New.Arakelov.HermFam.ofPeriods
          (fun _ : F →+* ℂ ↦ (1 : Matrix ι ι ℂ)) (by simp) (fun _ ↦ 1) (fun _ ↦ one_pos))
        (markedAxisLattice le B E) := by
  let : Algebra K F := (IntermediateField.inclusion le).toAlgebra
  let E_F : Submodule (𝓞 F) (ι → F) :=
    New.Arakelov.extLattice (K' := F) (New.Arakelov.coordMap K F ι) E
  have hE_F : E_F.FG := New.Arakelov.extLattice_fg (K := K) (K' := F) New.Arakelov.coordMap_smul hE
  have hfull_F : ∀ {r : ℕ} (u : Fin r → ι → F), New.Arakelov.IsFrame F E_F u → r = Fintype.card ι :=
    fun u hu ↦ card_eq_of_isFrame_extLattice le hE hfull u hu
  let f : (ι → F) ≃ₗ[F] (ι → F) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' B⁻¹.val) (Matrix.toLin' B.val)
      (LinearMap.ext fun x ↦ by
        change B⁻¹.val *ᵥ (B.val *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, show B⁻¹.val * B.val = 1 by simp, Matrix.one_mulVec])
      (LinearMap.ext fun x ↦ by
        change B.val *ᵥ (B⁻¹.val *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, show B.val * B⁻¹.val = 1 by simp, Matrix.one_mulVec])
  have hf_mat : LinearMap.toMatrix' (f : (ι → F) →ₗ[F] (ι → F)) = B⁻¹.val :=
    LinearMap.toMatrix'_toLin' B⁻¹.val
  have hdetB_ne : B.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det B.val).1 B.isUnit).ne_zero
  have hdetB_inv : B⁻¹.val.det = (B.val.det)⁻¹ := by
    have h1 : B⁻¹.val.det * B.val.det = 1 := by
      rw [← Matrix.det_mul, show B⁻¹.val * B.val = 1 by simp, Matrix.det_one]
    exact eq_inv_of_mul_eq_one_left h1
  have hP'_det (σ : F →+* ℂ) :
      ((1 : Matrix ι ι ℂ) * (LinearMap.toMatrix' (f : (ι → F) →ₗ[F] (ι → F))).map σ).det ≠ 0 := by
    rw [one_mul, hf_mat, show (B⁻¹.val.map σ).det = σ B⁻¹.val.det from (σ.map_det B⁻¹.val).symm,
      hdetB_inv, map_inv₀]
    exact inv_ne_zero ((map_ne_zero σ).2 hdetB_ne)
  have h_mul := New.Arakelov.deg_ofPeriods_mul_map
    (fun _ : F →+* ℂ ↦ (1 : Matrix ι ι ℂ)) (by simp) (fun _ ↦ 1) (fun _ ↦ one_pos) f hP'_det hE_F
  let c : (F →+* ℂ) → ℝ := fun σ ↦ (‖σ B.val.det‖ ^ 2)⁻¹
  have hc (σ : F →+* ℂ) : 0 < c σ :=
    inv_pos.2 (pow_pos (norm_pos_iff.2 ((map_ne_zero σ).2 hdetB_ne)) 2)
  have h_det_eq (σ : F →+* ℂ) :
      ((1 : ℝ) : ℂ) ^ Fintype.card ι *
          (star ((1 : Matrix ι ι ℂ) * (LinearMap.toMatrix' (f : (ι → F) →ₗ[F] (ι → F))).map σ).det *
            ((1 : Matrix ι ι ℂ) * (LinearMap.toMatrix' (f : (ι → F) →ₗ[F] (ι → F))).map σ).det) =
        (c σ : ℂ) * (((1 : ℝ) : ℂ) ^ Fintype.card ι *
          (star (1 : Matrix ι ι ℂ).det * (1 : Matrix ι ι ℂ).det)) := by
    rw [one_mul, hf_mat, show (B⁻¹.val.map σ).det = σ B⁻¹.val.det from (σ.map_det B⁻¹.val).symm,
      hdetB_inv, map_inv₀, Matrix.det_one]
    simp only [Complex.ofReal_one, one_pow, one_mul, star_one, mul_one, c, Complex.ofReal_inv,
      Complex.ofReal_pow]
    rw [star_inv₀, ← mul_inv, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h_scale := New.Arakelov.deg_ofPeriods_of_det_mul
    (P := fun _ : F →+* ℂ ↦ (1 : Matrix ι ι ℂ)) (by simp)
    (P' := fun σ : F →+* ℂ ↦ (1 : Matrix ι ι ℂ) *
      (LinearMap.toMatrix' (f : (ι → F) →ₗ[F] (ι → F))).map σ) hP'_det
    (κ := fun _ ↦ 1) (fun _ ↦ one_pos) (κ' := fun _ ↦ 1) (fun _ ↦ one_pos)
    c hc h_det_eq hE_F hfull_F
  have h_ext := New.Arakelov.deg_ofPeriods_extLattice (K := K) (K' := F)
    (fun _ : K →+* ℂ ↦ (1 : Matrix ι ι ℂ)) (by simp) (fun _ ↦ 1) (fun _ ↦ one_pos) hE
  have h_sum_log :
      ∑ σ : F →+* ℂ, Real.log (c σ) =
        -(2 * Real.log |(Algebra.norm ℚ B.val.det : ℝ)|) := by
    have h1 : ∑ σ : F →+* ℂ, Real.log (c σ) = -∑ σ : F →+* ℂ, Real.log (‖σ B.val.det‖ ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      dsimp only [c]
      rw [Real.log_inv]
    rw [h1]
    have h2 : ∑ σ : F →+* ℂ, Real.log (‖σ B.val.det‖ ^ 2) =
        ∑ ρ : F →ₐ[ℚ] ℂ, Real.log (‖ρ B.val.det‖ ^ 2) :=
      (RingHom.equivRatAlgHom F ℂ).sum_comp (fun ρ : F →ₐ[ℚ] ℂ ↦ Real.log (‖ρ B.val.det‖ ^ 2))
    rw [h2]
    have havg := ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hdetB_ne
    unfold New.avgOverComplexEmbs at havg
    have hfr : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have hsum_eq : ∑ ρ : F →ₐ[ℚ] ℂ, Real.log (‖ρ B.val.det‖ ^ 2) =
        2 * Real.log |(Algebra.norm ℚ B.val.det : ℝ)| := by
      have hmul := congrArg (· * (Module.finrank ℚ F : ℝ)) havg
      field_simp [hfr] at hmul
      linarith
    rw [hsum_eq]
  have hfr : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have h_map_eq : markedAxisLattice le B E =
      E_F.map ((f : (ι → F) →ₗ[F] (ι → F)).restrictScalars (𝓞 F)) := rfl
  rw [h_map_eq, ← h_mul, h_scale, h_ext, h_sum_log]
  field_simp [hfr]
  ring

/-- For any finitely generated lattice `𝓛 ⊆ F^ι` containing the standard basis vectors `Pi.single i 1`,
`2 * deg (ofPeriods 1 1) 𝓛 = 2 * log [𝓛 : 𝓞 F^ι] / [F : ℚ]`. -/
lemma deg_ofPeriods_one_eq_relIndex_of_single_mem
    {F : IntermediateField ℚ ℂ} [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
    {𝓛 : Submodule (𝓞 F) (ι → F)} (h𝓛 : 𝓛.FG)
    (h1 : ∀ i : ι, (Pi.single i 1 : ι → F) ∈ 𝓛) :
    2 * New.Arakelov.deg (New.Arakelov.HermFam.ofPeriods
          (fun _ : F →+* ℂ ↦ (1 : Matrix ι ι ℂ)) (by simp) (fun _ ↦ 1) (fun _ ↦ one_pos)) 𝓛 =
      2 * Real.log ((Submodule.span (𝓞 F) (Set.range fun i : ι ↦
        (Pi.single i 1 : ι → F))).toAddSubgroup.relIndex 𝓛.toAddSubgroup : ℝ) /
        (Module.finrank ℚ F : ℝ) := by
  have hdeg := New.Arakelov.deg_ofPeriods_eq_of_single_mem
    (K := F) (ι := ι) (fun _ : F →+* ℂ ↦ (1 : Matrix ι ι ℂ)) (by simp)
    (fun _ ↦ 1) (fun _ ↦ one_pos) h𝓛 (one_ne_zero : (1 : 𝓞 F) ≠ 0) (fun i ↦ by simpa using h1 i)
  have hsc : New.Arakelov.scaledLattice F ι 1 =
      Submodule.span (𝓞 F) (Set.range fun i : ι ↦ (Pi.single i 1 : ι → F)) := by
    simpa using (New.Arakelov.span_range_single_eq_scaledLattice (K := F) (ι := ι) 1).symm
  rw [hdeg, hsc]
  simp only [one_pow, Matrix.det_one, map_one, mul_one, Real.log_one,
    Finset.sum_const_zero, mul_zero, sub_zero]
  ring

/-- **Direct identification of `erh-23`'s finite correction with the marked-axis lattice index:**
for ANY smooth abelian scheme `A / Spec (𝓞 K)` with ANY algebraic Lie chart `w` over `K` (`hw`),
and ANY invertible frame matrix `B : GL ι F` (`K ≤ F`) such that the marked axes `Pi.single i 1` lie
in `markedAxisLattice le B (lieLattice A w)`,
`2 * deg (ofPeriods 1 1) (lieLattice A w) + (2 / [F : ℚ]) * log |Nm(det B)| = 2 * log [markedAxisLattice : 𝓞 F^ι] / [F : ℚ]`. -/
theorem finiteCorrection_eq_relIndex_markedAxisLattice
    {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F] (le : K ≤ F)
    {A : Over (Spec (of (𝓞 K)))} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {w : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of K)}
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hw : IsLieChart A (New.Arakelov.genericBase K) V w m)
    (B : GL ι F)
    (h1 : ∀ i : ι, (Pi.single i 1 : ι → F) ∈ markedAxisLattice le B (New.Arakelov.lieLattice A w)) :
    2 * New.Arakelov.deg (New.Arakelov.HermFam.ofPeriods
          (fun _ : K →+* ℂ ↦ (1 : Matrix ι ι ℂ)) (by simp) (fun _ ↦ 1) (fun _ ↦ one_pos))
        (New.Arakelov.lieLattice A w) +
      (2 / (Module.finrank ℚ F : ℝ)) * Real.log |(Algebra.norm ℚ B.val.det : ℝ)| =
    2 * Real.log ((Submodule.span (𝓞 F) (Set.range fun i : ι ↦
        (Pi.single i 1 : ι → F))).toAddSubgroup.relIndex
          (markedAxisLattice le B (New.Arakelov.lieLattice A w)).toAddSubgroup : ℝ) /
      (Module.finrank ℚ F : ℝ) := by
  rw [deg_ofPeriods_one_add_log_absNorm_det_eq_deg_markedAxisLattice le B
        (New.Arakelov.lieLattice_fg hsm hw)
        (fun v hv ↦ New.Arakelov.card_eq_of_isFrame_lieLattice_of_smooth hsm hw v hv),
      deg_ofPeriods_one_eq_relIndex_of_single_mem
        (markedAxisLattice_fg le B (New.Arakelov.lieLattice_fg hsm hw)) h1]

section StageMarkedAxisCorrection

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- Descent of the complex CM-tangent intertwining identity (`erh-23`'s `scaledTangent_action`) to `F`
via `F.val.injective`. -/
lemma intertwine_over_field_of_complex
    (P : Parameters k) (s : ℕ)
    {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F] (le : K ≤ F)
    (emb : P.Φ s → (P.E s →+* F)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K)} (B : GL (P.Φ s) F)
    (hB_cm : ∀ (a : 𝓞 (P.E s)) (x : P.Φ s → ℂ),
      B.val.map F.val.toRingHom *ᵥ (fun τ ↦ Φ τ (a : P.E s) * x τ) =
        (m a).map K.val.toRingHom *ᵥ (B.val.map F.val.toRingHom *ᵥ x))
    (a : 𝓞 (P.E s)) (x : P.Φ s → F) :
    B.val *ᵥ (fun τ ↦ emb τ (a : P.E s) * x τ) =
      (m a).map (IntermediateField.inclusion le).toRingHom *ᵥ (B.val *ᵥ x) := by
  funext i
  apply F.val.injective
  have h1 := congrFun (hB_cm a (fun τ ↦ (x τ : ℂ))) i
  have hL : F.val ((B.val *ᵥ (fun τ ↦ emb τ (a : P.E s) * x τ)) i) =
      (B.val.map F.val.toRingHom *ᵥ (fun τ ↦ Φ τ (a : P.E s) * (x τ : ℂ))) i := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show F.val (emb j (a : P.E s)) = Φ j (a : P.E s) from hemb j (a : P.E s)]
    rfl
  have hR : F.val (((m a).map (IntermediateField.inclusion le).toRingHom *ᵥ (B.val *ᵥ x)) i) =
      ((m a).map K.val.toRingHom *ᵥ (B.val.map F.val.toRingHom *ᵥ (fun τ ↦ (x τ : ℂ)))) i := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rfl
  exact hL.trans (h1.trans hR.symm)

/-- **Automatic `𝓞 (P.E s)`-stability of `markedAxisLattice le B (lieLattice A w)`** for ANY algebraic
Lie chart `w` over `K` (`hw`) and ANY intertwining matrix `B : GL (P.Φ s) F` (`hB_cm`). -/
theorem markedAxisLattice_stable_of_intertwine
    (P : Parameters k) (s : ℕ)
    {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F] (le : K ≤ F)
    (emb : P.Φ s → (P.E s →+* F)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {V : A.left.Opens} {w : P.Φ s → Γ(A.left, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K)}
    (hw : IsLieChart A (New.Arakelov.genericBase K) V w m)
    (B : GL (P.Φ s) F)
    (hB_cm : ∀ (a : 𝓞 (P.E s)) (x : P.Φ s → ℂ),
      B.val.map F.val.toRingHom *ᵥ (fun τ ↦ Φ τ (a : P.E s) * x τ) =
        (m a).map K.val.toRingHom *ᵥ (B.val.map F.val.toRingHom *ᵥ x))
    (a : 𝓞 (P.E s)) (x : P.Φ s → F)
    (hx : x ∈ markedAxisLattice le B (New.Arakelov.lieLattice A w)) :
    (fun τ ↦ emb τ (a : P.E s) * x τ) ∈ markedAxisLattice le B (New.Arakelov.lieLattice A w) := by
  let : Algebra K F := (IntermediateField.inclusion le).toAlgebra
  rw [mem_markedAxisLattice_iff le B] at hx ⊢
  rw [intertwine_over_field_of_complex P s le emb hemb B hB_cm a x]
  have hmul_ext : ∀ y ∈ New.Arakelov.extLattice (K' := F) (New.Arakelov.coordMap K F (P.Φ s))
      (New.Arakelov.lieLattice A w),
      (m a).map (IntermediateField.inclusion le).toRingHom *ᵥ y ∈
        New.Arakelov.extLattice (K' := F) (New.Arakelov.coordMap K F (P.Φ s))
          (New.Arakelov.lieLattice A w) := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨z, hz, rfl⟩
      have hcomm : (m a).map (IntermediateField.inclusion le).toRingHom *ᵥ
            New.Arakelov.coordMap K F (P.Φ s) z =
          New.Arakelov.coordMap K F (P.Φ s) ((m a).mulVec z) := by
        ext i
        simp only [New.Arakelov.coordMap_apply, Function.comp_apply, Matrix.mulVec, dotProduct,
          Matrix.map_apply, map_sum, map_mul]
        rfl
      rw [hcomm]
      exact Submodule.subset_span ⟨(m a).mulVec z, New.Arakelov.lieLattice_mulVec_mem hw a hz, rfl⟩
    · simp
    · intro u v _ _ hu hv
      rw [Matrix.mulVec_add]
      exact Submodule.add_mem _ hu hv
    · intro c u _ hu
      have hsm : (m a).map (IntermediateField.inclusion le).toRingHom *ᵥ (c • u) =
          c • ((m a).map (IntermediateField.inclusion le).toRingHom *ᵥ u) := by
        funext i
        change ∑ j, ((IntermediateField.inclusion le) (m a i j)) * ((c : F) * u j) =
          (c : F) * ∑ j, ((IntermediateField.inclusion le) (m a i j)) * u j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsm]
      exact Submodule.smul_mem _ c hu
  exact hmul_ext _ hx

/-- **Base-change preservation of local `𝓞 (P.E s)`-cyclicity (`K → F` + `B⁻¹`):**
if the original Lie lattice `lieLattice A w` over `𝓞 K` is locally cyclic over `𝓞 (P.E s) ⊗ 𝓞 K`
at every maximal ideal of `𝓞 K`, then `markedAxisLattice le B (lieLattice A w)` is automatically
locally cyclic over `𝓞 (P.E s) ⊗ 𝓞 F` at every maximal ideal of `𝓞 F`! -/
theorem markedAxisLattice_cyclic_of_lieLattice_cyclic
    (P : Parameters k) (s : ℕ)
    {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F] (le : K ≤ F)
    (emb : P.Φ s → (P.E s →+* F)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {V : A.left.Opens} {w : P.Φ s → Γ(A.left, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K)}
    (B : GL (P.Φ s) F)
    (hB_cm : ∀ (a : 𝓞 (P.E s)) (x : P.Φ s → ℂ),
      B.val.map F.val.toRingHom *ᵥ (fun τ ↦ Φ τ (a : P.E s) * x τ) =
        (m a).map K.val.toRingHom *ᵥ (B.val.map F.val.toRingHom *ᵥ x))
    (h_cyc_K : ∀ P_K : Ideal (𝓞 K), P_K.IsMaximal →
      ∃ v ∈ New.Arakelov.lieLattice A w,
        New.Arakelov.lieLattice A w ≤
          Submodule.span (𝓞 K) (Set.range fun a : 𝓞 (P.E s) ↦ (m a).mulVec v) ⊔
            P_K • New.Arakelov.lieLattice A w) :
    ∀ P_F : Ideal (𝓞 F), P_F.IsMaximal →
      ∃ u ∈ markedAxisLattice le B (New.Arakelov.lieLattice A w),
        markedAxisLattice le B (New.Arakelov.lieLattice A w) ≤
          Submodule.span (𝓞 F) (Set.range fun a : 𝓞 (P.E s) ↦ fun τ ↦ emb τ a * u τ) ⊔
            P_F • markedAxisLattice le B (New.Arakelov.lieLattice A w) := by
  let : Algebra K F := (IntermediateField.inclusion le).toAlgebra
  intro P_F hP_F
  have : P_F.IsMaximal := hP_F
  have h_int : (algebraMap (𝓞 K) (𝓞 F)).IsIntegral :=
    fun x ↦ IsIntegral.tower_top (R := ℤ) (A := 𝓞 K) (B := 𝓞 F)
      (NumberField.RingOfIntegers.isIntegral x)
  let P_K : Ideal (𝓞 K) := Ideal.comap (algebraMap (𝓞 K) (𝓞 F)) P_F
  have hP_K : P_K.IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap (𝓞 K) (𝓞 F)) h_int P_F
  obtain ⟨v, hv_mem, hv_gen⟩ := h_cyc_K P_K hP_K
  let u : P.Φ s → F := B⁻¹.val *ᵥ New.Arakelov.coordMap K F (P.Φ s) v
  have hu_mem : u ∈ markedAxisLattice le B (New.Arakelov.lieLattice A w) :=
    ⟨New.Arakelov.coordMap K F (P.Φ s) v, Submodule.subset_span ⟨v, hv_mem, rfl⟩, rfl⟩
  refine ⟨u, hu_mem, ?_⟩
  set RHS : Submodule (𝓞 F) (P.Φ s → F) :=
    Submodule.span (𝓞 F) (Set.range fun a : 𝓞 (P.E s) ↦ fun τ ↦ emb τ a * u τ) ⊔
      P_F • markedAxisLattice le B (New.Arakelov.lieLattice A w)
  rintro _ ⟨y, hy, rfl⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨z, hz, rfl⟩
    have hz' := hv_gen hz
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.1 hz'
    have hadd : (Matrix.toLin' B⁻¹.val) (New.Arakelov.coordMap K F (P.Φ s) (z₁ + z₂)) =
        (Matrix.toLin' B⁻¹.val) (New.Arakelov.coordMap K F (P.Φ s) z₁) +
          (Matrix.toLin' B⁻¹.val) (New.Arakelov.coordMap K F (P.Φ s) z₂) := by
      rw [map_add, map_add]
    change (Matrix.toLin' B⁻¹.val) (New.Arakelov.coordMap K F (P.Φ s) (z₁ + z₂)) ∈ RHS
    rw [hadd]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.mem_sup_left ?_
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz₁
      · rintro _ ⟨a, rfl⟩
        have h_eq : (Matrix.toLin' B⁻¹.val) (New.Arakelov.coordMap K F (P.Φ s) ((m a).mulVec v)) =
            fun τ ↦ emb τ a * u τ := by
          have hBinv : B.val *ᵥ u = New.Arakelov.coordMap K F (P.Φ s) v := by
            dsimp only [u]
            rw [Matrix.mulVec_mulVec, show B.val * B⁻¹.val = 1 by simp, Matrix.one_mulVec]
          have hcm := intertwine_over_field_of_complex P s le emb hemb B hB_cm a u
          rw [hBinv] at hcm
          have hcomm : (m a).map (IntermediateField.inclusion le).toRingHom *ᵥ
                New.Arakelov.coordMap K F (P.Φ s) v =
              New.Arakelov.coordMap K F (P.Φ s) ((m a).mulVec v) := by
            ext i
            simp only [New.Arakelov.coordMap_apply, Function.comp_apply, Matrix.mulVec, dotProduct,
              Matrix.map_apply, map_sum, map_mul]
            rfl
          rw [hcomm] at hcm
          change B⁻¹.val *ᵥ New.Arakelov.coordMap K F (P.Φ s) ((m a).mulVec v) = _
          rw [← hcm, Matrix.mulVec_mulVec, show B⁻¹.val * B.val = 1 by simp, Matrix.one_mulVec]
        rw [h_eq]
        exact Submodule.subset_span ⟨a, rfl⟩
      · simp
      · intro x₁ x₂ _ _ hx₁ hx₂
        rw [map_add, map_add]
        exact Submodule.add_mem _ hx₁ hx₂
      · intro c x _ hx
        have hsm : (Matrix.toLin' B⁻¹.val) (New.Arakelov.coordMap K F (P.Φ s) (c • x)) =
            algebraMap (𝓞 K) (𝓞 F) c • (Matrix.toLin' B⁻¹.val) (New.Arakelov.coordMap K F (P.Φ s) x) := by
          have hc_smul : New.Arakelov.coordMap K F (P.Φ s) (c • x) =
              algebraMap (𝓞 K) (𝓞 F) c • New.Arakelov.coordMap K F (P.Φ s) x := by
            funext i
            change (IntermediateField.inclusion le) ((c : K) * x i) =
              ((algebraMap (𝓞 K) (𝓞 F) c : 𝓞 F) : F) * (IntermediateField.inclusion le) (x i)
            rw [map_mul]
            rfl
          rw [hc_smul]
          exact ((Matrix.toLin' B⁻¹.val).restrictScalars (𝓞 F)).map_smul _ _
        rw [hsm]
        exact Submodule.smul_mem _ _ hx
    · refine Submodule.mem_sup_right ?_
      refine Submodule.smul_induction_on hz₂ ?_ ?_
      · intro r hr x hx
        have hrF : algebraMap (𝓞 K) (𝓞 F) r ∈ P_F := hr
        have hsm : (Matrix.toLin' B⁻¹.val) (New.Arakelov.coordMap K F (P.Φ s) (r • x)) =
            algebraMap (𝓞 K) (𝓞 F) r • (Matrix.toLin' B⁻¹.val) (New.Arakelov.coordMap K F (P.Φ s) x) := by
          have hr_smul : New.Arakelov.coordMap K F (P.Φ s) (r • x) =
              algebraMap (𝓞 K) (𝓞 F) r • New.Arakelov.coordMap K F (P.Φ s) x := by
            funext i
            change (IntermediateField.inclusion le) ((r : K) * x i) =
              ((algebraMap (𝓞 K) (𝓞 F) r : 𝓞 F) : F) * (IntermediateField.inclusion le) (x i)
            rw [map_mul]
            rfl
          rw [hr_smul]
          exact ((Matrix.toLin' B⁻¹.val).restrictScalars (𝓞 F)).map_smul _ _
        rw [hsm]
        exact Submodule.smul_mem_smul hrF
          ⟨New.Arakelov.coordMap K F (P.Φ s) x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩
      · intro x₁ x₂ hx₁ hx₂
        rw [map_add, map_add]
        exact Submodule.add_mem _ hx₁ hx₂
  · simp
  · intro u₁ u₂ _ _ hu₁ hu₂
    rw [map_add]
    exact Submodule.add_mem _ hu₁ hu₂
  · intro c u₁ _ hu₁
    rw [map_smul]
    exact Submodule.smul_mem _ c hu₁

/-- **Complete `(L1)+(L2)` discharge of `erh-23`'s arbitrary-chart finite-correction equation
(`8e043d532f51` `EndpointInputs.lean`):**
given ANY algebraic Lie chart `w` over `K` (`hw`, NO `dual`, NO `integ`, NO `diagonal`), ANY
intertwining matrix `B : GL (P.Φ s) F` (`hB_cm`), local cyclicity `h_cyc` of `markedAxisLattice`,
and marked-axis primitivity `h_eig`, proves
`2 * deg (ofPeriods 1 1) (lieLattice A w) + (2 / [F : ℚ]) * log |Nm(det B)| = stageDiscrCorrection P s`! -/
theorem finiteCorrection_eq_stageDiscrCorrection_of_cyclic_markedAxisLattice
    (P : Parameters k) (s : ℕ)
    {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F] (le : K ≤ F)
    (emb : P.Φ s → (P.E s →+* F)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {V : A.left.Opens} {w : P.Φ s → Γ(A.left, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K)}
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hw : IsLieChart A (New.Arakelov.genericBase K) V w m)
    (B : GL (P.Φ s) F)
    (hB_cm : ∀ (a : 𝓞 (P.E s)) (x : P.Φ s → ℂ),
      B.val.map F.val.toRingHom *ᵥ (fun τ ↦ Φ τ (a : P.E s) * x τ) =
        (m a).map K.val.toRingHom *ᵥ (B.val.map F.val.toRingHom *ᵥ x))
    (h_cyc : ∀ P_F : Ideal (𝓞 F), P_F.IsMaximal →
      ∃ u ∈ markedAxisLattice le B (New.Arakelov.lieLattice A w),
        markedAxisLattice le B (New.Arakelov.lieLattice A w) ≤
          Submodule.span (𝓞 F) (Set.range fun a : 𝓞 (P.E s) ↦ fun τ ↦ emb τ a * u τ) ⊔
            P_F • markedAxisLattice le B (New.Arakelov.lieLattice A w))
    (h_eig : ∀ (τ : P.Φ s) (y : F),
      Pi.single τ y ∈ markedAxisLattice le B (New.Arakelov.lieLattice A w) ↔
        y ∈ (algebraMap (𝓞 F) F).range) :
    2 * New.Arakelov.deg (New.Arakelov.HermFam.ofPeriods
          (fun _ : K →+* ℂ ↦ (1 : Matrix (P.Φ s) (P.Φ s) ℂ)) (by simp)
          (fun _ ↦ 1) (fun _ ↦ one_pos)) (New.Arakelov.lieLattice A w) +
      (2 / (Module.finrank ℚ F : ℝ)) * Real.log |(Algebra.norm ℚ B.val.det : ℝ)| =
    ERH.MarkedCotangent.stageDiscrCorrection P s := by
  have h1 : ∀ τ : P.Φ s, (Pi.single τ 1 : P.Φ s → F) ∈
      markedAxisLattice le B (New.Arakelov.lieLattice A w) :=
    fun τ ↦ (h_eig τ 1).2 ⟨1, map_one _⟩
  rw [finiteCorrection_eq_relIndex_markedAxisLattice le hsm hw B h1]
  exact ERH.MarkedCotangent.h_idx_of_cyclic_lieLattice P s emb hemb
    (markedAxisLattice le B (New.Arakelov.lieLattice A w))
    (markedAxisLattice_fg le B (New.Arakelov.lieLattice_fg hsm hw))
    (markedAxisLattice_stable_of_intertwine P s le emb hemb hw B hB_cm)
    h_cyc h_eig

/-- **Original-model-`K` cyclic Lie algebra version of `finiteCorrection_eq_stageDiscrCorrection`:**
takes local `𝓞 (P.E s)`-cyclicity directly on `lieLattice A w` over `𝓞 K` (independent of `F` and `B`!)
and marked-axis primitivity `h_eig`, discharging `erh-23`'s exact finite-correction equation. -/
theorem finiteCorrection_eq_stageDiscrCorrection_of_cyclic_lieLattice
    (P : Parameters k) (s : ℕ)
    {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F] (le : K ≤ F)
    (emb : P.Φ s → (P.E s →+* F)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {V : A.left.Opens} {w : P.Φ s → Γ(A.left, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K)}
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hw : IsLieChart A (New.Arakelov.genericBase K) V w m)
    (B : GL (P.Φ s) F)
    (hB_cm : ∀ (a : 𝓞 (P.E s)) (x : P.Φ s → ℂ),
      B.val.map F.val.toRingHom *ᵥ (fun τ ↦ Φ τ (a : P.E s) * x τ) =
        (m a).map K.val.toRingHom *ᵥ (B.val.map F.val.toRingHom *ᵥ x))
    (h_cyc_K : ∀ P_K : Ideal (𝓞 K), P_K.IsMaximal →
      ∃ v ∈ New.Arakelov.lieLattice A w,
        New.Arakelov.lieLattice A w ≤
          Submodule.span (𝓞 K) (Set.range fun a : 𝓞 (P.E s) ↦ (m a).mulVec v) ⊔
            P_K • New.Arakelov.lieLattice A w)
    (h_eig : ∀ (τ : P.Φ s) (y : F),
      Pi.single τ y ∈ markedAxisLattice le B (New.Arakelov.lieLattice A w) ↔
        y ∈ (algebraMap (𝓞 F) F).range) :
    2 * New.Arakelov.deg (New.Arakelov.HermFam.ofPeriods
          (fun _ : K →+* ℂ ↦ (1 : Matrix (P.Φ s) (P.Φ s) ℂ)) (by simp)
          (fun _ ↦ 1) (fun _ ↦ one_pos)) (New.Arakelov.lieLattice A w) +
      (2 / (Module.finrank ℚ F : ℝ)) * Real.log |(Algebra.norm ℚ B.val.det : ℝ)| =
    ERH.MarkedCotangent.stageDiscrCorrection P s :=
  finiteCorrection_eq_stageDiscrCorrection_of_cyclic_markedAxisLattice P s le emb hemb hsm hw B hB_cm
    (markedAxisLattice_cyclic_of_lieLattice_cyclic P s le emb hemb B hB_cm h_cyc_K) h_eig

/-- **Full arbitrary-chart `hμ_det` directly from `IsPeriodDatum A w (ρ ∘ inc) (diagonal (t ρ) * (B.val.map ρ)⁻¹) 1`
+ local `𝓞 (P.E s)`-cyclicity on `A / Spec (𝓞 K)` + marked-axis primitivity (`ZERO dual`, `ZERO integ`,
`ZERO diagonal`):**
combines `deg_ofPeriods_of_det_mul` + `faltingsHeight_eq_of_fintype` + `finiteCorrection_eq_stageDiscrCorrection_of_cyclic_lieLattice`. -/
theorem sum_avg_of_scaledPeriodDatum_and_cyclic_lieLattice
    (P : Parameters k) (s : ℕ)
    {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F] (le : K ≤ F)
    (emb : P.Φ s → (P.E s →+* F)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A : Over (Spec (of (𝓞 K)))} [New.IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
    {V : A.left.Opens} {w : P.Φ s → Γ(A.left, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K)}
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    (hw : IsLieChart A (New.Arakelov.genericBase K) V w m)
    (B : GL (P.Φ s) F) (t : (F →ₐ[ℚ] ℂ) → P.Φ s → ℂ) (ht : ∀ ρ τ, t ρ τ ≠ 0)
    (hper : ∀ ρ : F →ₐ[ℚ] ℂ,
      New.Arakelov.IsPeriodDatum A w (ρ.comp (IntermediateField.inclusion le)).toRingHom
        (Matrix.diagonal (t ρ) * (B.val.map ρ)⁻¹) 1)
    (hB_cm : ∀ (a : 𝓞 (P.E s)) (x : P.Φ s → ℂ),
      B.val.map F.val.toRingHom *ᵥ (fun τ ↦ Φ τ (a : P.E s) * x τ) =
        (m a).map K.val.toRingHom *ᵥ (B.val.map F.val.toRingHom *ᵥ x))
    (h_cyc_K : ∀ P_K : Ideal (𝓞 K), P_K.IsMaximal →
      ∃ v ∈ New.Arakelov.lieLattice A w,
        New.Arakelov.lieLattice A w ≤
          Submodule.span (𝓞 K) (Set.range fun a : 𝓞 (P.E s) ↦ (m a).mulVec v) ⊔
            P_K • New.Arakelov.lieLattice A w)
    (h_eig : ∀ (τ : P.Φ s) (y : F),
      Pi.single τ y ∈ markedAxisLattice le B (New.Arakelov.lieLattice A w) ↔
        y ∈ (algebraMap (𝓞 F) F).range) :
    ∑ τ : P.Φ s, New.avgOverComplexEmbs F (fun ρ ↦ Real.log (‖t ρ τ‖ ^ 2)) =
      2 * New.Arakelov.faltingsHeight A + ERH.MarkedCotangent.stageDiscrCorrection P s := by
  have hcorr := finiteCorrection_eq_stageDiscrCorrection_of_cyclic_lieLattice P s le emb hemb
    hsm hw B hB_cm h_cyc_K h_eig
  let inc := IntermediateField.inclusion le
  let lift (η : K →+* ℂ) : F →ₐ[ℚ] ℂ :=
    letI : Algebra K F := inc.toAlgebra
    letI : Algebra K ℂ := η.toAlgebra
    haveI : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.of_finite K F
    ((IsAlgClosed.lift (R := K) (S := F) (M := ℂ)).toRingHom).toRatAlgHom
  have hres (η : K →+* ℂ) : ((lift η).comp inc).toRingHom = η := by
    ext x
    let : Algebra K F := inc.toAlgebra
    let : Algebra K ℂ := η.toAlgebra
    have : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.of_finite K F
    exact (IsAlgClosed.lift (R := K) (S := F) (M := ℂ)).commutes x
  let W (ρ : F →ₐ[ℚ] ℂ) : Matrix (P.Φ s) (P.Φ s) ℂ := Matrix.diagonal (t ρ) * (B.val.map ρ)⁻¹
  have hdetB_ne : B.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det B.val).1 B.isUnit).ne_zero
  have hdetW (ρ : F →ₐ[ℚ] ℂ) : (W ρ).det ≠ 0 := by
    dsimp only [W]
    rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_nonsing_inv,
      show (B.val.map ρ).det = ρ B.val.det from (ρ.toRingHom.map_det B.val).symm, Ring.inverse_eq_inv]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun τ _ ↦ ht ρ τ)
      (inv_ne_zero ((map_ne_zero ρ).2 hdetB_ne))
  let J (η : K →+* ℂ) : Matrix (P.Φ s) (P.Φ s) ℂ := W (lift η)
  have hactual (η : K →+* ℂ) : New.Arakelov.IsPeriodDatum A w η (J η) 1 := by
    have h := hper (lift η)
    rwa [hres] at h
  let c (η : K →+* ℂ) : ℝ := ‖(J η).det‖ ^ 2
  have hc (η : K →+* ℂ) : 0 < c η := pow_pos (norm_pos_iff.2 (hdetW _)) 2
  have hdegEq := New.Arakelov.deg_ofPeriods_of_det_mul
    (P := fun _ : K →+* ℂ ↦ (1 : Matrix (P.Φ s) (P.Φ s) ℂ)) (P' := J)
    (by simp) (fun η ↦ hdetW _) (κ := fun _ ↦ 1) (κ' := fun _ ↦ 1)
    (fun _ ↦ one_pos) (fun _ ↦ one_pos) c hc
    (fun η ↦ by simp [c, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def])
    (New.Arakelov.lieLattice_fg hsm hw)
    (fun v hv ↦ New.Arakelov.card_eq_of_isFrame_lieLattice_of_smooth hsm hw v hv)
  let hModE : ModuleObj (𝓞 (P.E s)) A := inferInstance
  let : ModuleObj ℤ A := New.instModuleObjInt
  have hw_int : IsLieChart A (New.Arakelov.genericBase K) V w (fun n : ℤ ↦ m (n : 𝓞 (P.E s))) :=
    hw.restrictInt hModE
  have hheight := New.Arakelov.faltingsHeight_eq_of_fintype hsm hw_int
    (show New.Arakelov.IsFaltingsHeight A w _ from
      ⟨J, fun η ↦ hdetW _, fun _ ↦ 1, fun _ ↦ one_pos, hactual, rfl⟩)
  have havgK : New.avgOverComplexEmbs K (fun η ↦ Real.log (c η.toRingHom)) =
      2 * New.Arakelov.faltingsHeight A +
        2 * New.Arakelov.deg (New.Arakelov.HermFam.ofPeriods
          (fun _ : K →+* ℂ ↦ (1 : Matrix (P.Φ s) (P.Φ s) ℂ)) (by simp)
          (fun _ ↦ 1) (fun _ ↦ one_pos)) (New.Arakelov.lieLattice A w) := by
    rw [hheight]
    unfold New.Arakelov.faltingsHeightInChart
    rw [hdegEq]
    unfold New.avgOverComplexEmbs
    rw [show (∑ η : K →ₐ[ℚ] ℂ, Real.log (c η.toRingHom)) = ∑ η : K →+* ℂ, Real.log (c η) from
      (RingHom.equivRatAlgHom K ℂ).symm.sum_comp (fun η ↦ Real.log (c η))]
    ring
  have hpt (ρ : F →ₐ[ℚ] ℂ) :
      Real.log (c (ρ.comp inc).toRingHom) + Real.log (‖ρ B.val.det‖ ^ 2) =
        ∑ τ : P.Φ s, Real.log (‖t ρ τ‖ ^ 2) := by
    let η := (ρ.comp inc).toRingHom
    have heqn := New.Arakelov.isPeriodDatum_det_eq A w (hdetW ρ) (hper ρ) (hactual η)
    have hnorms : ‖(W ρ).det‖ ^ 2 = c η := by
      simpa [c, norm_mul, ← sq] using congrArg norm heqn
    rw [← show ‖(W ρ).det‖ ^ 2 = c (ρ.comp inc).toRingHom from hnorms]
    dsimp only [W]
    have hnz : ρ B.val.det ≠ 0 := (map_ne_zero ρ).2 hdetB_ne
    rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_nonsing_inv,
      show (B.val.map ρ).det = ρ B.val.det from (ρ.toRingHom.map_det B.val).symm, Ring.inverse_eq_inv,
      norm_mul, _root_.norm_inv, norm_prod, mul_pow,
      Real.log_mul
        (pow_ne_zero 2 (Finset.prod_ne_zero_iff.2 fun τ _ ↦ _root_.norm_ne_zero_iff.2 (ht ρ τ)))
        (pow_ne_zero 2 (inv_ne_zero (_root_.norm_ne_zero_iff.2 hnz))),
      inv_pow, Real.log_inv, add_assoc, neg_add_cancel, add_zero, ← Finset.prod_pow,
      Real.log_prod (fun τ _ ↦ pow_ne_zero 2 (_root_.norm_ne_zero_iff.2 (ht ρ τ)))]
  have havg := congrArg (New.avgOverComplexEmbs F) (funext hpt)
  have hsum_comm :
      ∑ τ : P.Φ s, New.avgOverComplexEmbs F (fun ρ ↦ Real.log (‖t ρ τ‖ ^ 2)) =
        New.avgOverComplexEmbs F (fun ρ ↦ ∑ τ : P.Φ s, Real.log (‖t ρ τ‖ ^ 2)) := by
    simp only [New.avgOverComplexEmbs]
    rw [← Finset.sum_div, Finset.sum_comm]
  have hadd_avg :
      New.avgOverComplexEmbs F (fun ρ ↦ Real.log (c (ρ.comp inc).toRingHom) + Real.log (‖ρ B.val.det‖ ^ 2)) =
        New.avgOverComplexEmbs F (fun ρ ↦ Real.log (c (ρ.comp inc).toRingHom)) +
          New.avgOverComplexEmbs F (fun ρ ↦ Real.log (‖ρ B.val.det‖ ^ 2)) :=
    New.avgOverComplexEmbs_add F (fun ρ ↦ Real.log (c (ρ.comp inc).toRingHom))
      (fun ρ ↦ Real.log (‖ρ B.val.det‖ ^ 2))
  rw [hadd_avg, ← hsum_comm,
    New.avgOverComplexEmbs_comap le (fun η ↦ Real.log (c η.toRingHom)),
    havgK, ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq hdetB_ne] at havg
  linarith

end StageMarkedAxisCorrection

end ScaledChartLatticeIndex

/-! ## §9. Finite-Orbit Telescoping & Norm-Identity-Free Polarized-Reciprocity Endpoint

Eliminates the arithmetic norm identity `|(Algebra.norm ℚ a : ℝ)| ^ 2 = (q : ℝ) ^ [L : ℚ]`
(as well as `integ`, `hL1`, and `stageDiscrCorrection`) from `carbon-30` / `erh-23`'s
`MarkedPolarizedEndpoint` (`d5c0b3c0036`):

1. **`eq_apply_of_perm_le` & `eq_apply_of_perm_const_diff`:**
   On any finite type `I` with a permutation `π : Equiv.Perm I`:
   * if `∀ i, f (π i) ≤ f i`, then `∀ i, f (π i) = f i`;
   * if `∀ i, f (π (π i)) - f (π i) = f (π i) - f i` (constant step along every `π`-orbit),
     then `∀ i, f (π i) = f i`.
2. **`avg_log_scale_eq_and_norm_sq_eq_pow_of_polarizedHom_perm` & `*_of_integral_degreeOne_perm`:**
   For any polarized degree-`q` comparison acting along a permutation `π : Equiv.Perm (P.Φ s)` with
   algebraic tangent eigenvalues `a : P.Φ s → L` whose norms are constant along `π`-orbits
   (or simply integral `a : P.Φ s → 𝓞 L` when `q = 1`, with NO norm constancy assumed!),
   telescoping around each finite `π`-orbit proves BOTH:
   * `∀ i, avg (μ (π i)) = avg (μ i)`, AND
   * `∀ i, |(Algebra.norm ℚ (a i) : ℝ)| ^ 2 = (q : ℝ) ^ [L : ℚ]` automatically!
3. **`eventually_hasOneSidedConjugateDatum_of_polarizedReciprocity_cyclicLie_and_perm`:**
   Upgrades `MarkedPolarizedEndpoint.eventually_hasOneSidedConjugateDatum_of_polarizedReciprocity_L1`
   to drop `integ`, `hL1`, `stageDiscrCorrection`, AND the arithmetic norm identity
   `|(Algebra.norm ℚ a : ℝ)| ^ 2 = q ^ [L : ℚ]`, taking only `h_cyc`, `h_eig`, `stage`, and
   `π`-orbit-constant polarized comparisons whose permutations act transitively on `P.Φ s`. -/

section PolarizedOrbitTelescoping

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

/-- On any finite type `I`, a function `f : I → ℝ` that is nonincreasing along a permutation
`π : Equiv.Perm I` (`∀ i, f (π i) ≤ f i`) is invariant under `π` (`∀ i, f (π i) = f i`). -/
lemma eq_apply_of_perm_le {I : Type*} [Fintype I] (π : Equiv.Perm I) (f : I → ℝ)
    (hle : ∀ i : I, f (π i) ≤ f i) (i : I) : f (π i) = f i := by
  have hsum : ∑ j : I, (f j - f (π j)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp π f, sub_self]
  have hnn : ∀ j ∈ (Finset.univ : Finset I), 0 ≤ f j - f (π j) :=
    fun j _ ↦ sub_nonneg.2 (hle j)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum i (Finset.mem_univ i)
  linarith

/-- On any finite type `I`, if `f (π j) - f j` is constant along every orbit of `π : Equiv.Perm I`
(`∀ j, f (π (π j)) - f (π j) = f (π j) - f j`), then `f (π i) = f i` for every `i : I`. -/
lemma eq_apply_of_perm_const_diff {I : Type*} [Fintype I] (π : Equiv.Perm I) (f : I → ℝ)
    (hconst : ∀ j : I, f (π (π j)) - f (π j) = f (π j) - f j) (i : I) : f (π i) = f i := by
  have hstep : ∀ n : ℕ, f ((π ^ n) i) = f i + (n : ℝ) * (f (π i) - f i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hpow : (π ^ (n + 1)) i = π ((π ^ n) i) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      have hdiff_n : ∀ m : ℕ, f (π ((π ^ m) i)) - f ((π ^ m) i) = f (π i) - f i := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have hpm : (π ^ (m + 1)) i = π ((π ^ m) i) := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          rw [hpm, hconst ((π ^ m) i), ihm]
      rw [hpow, show f (π ((π ^ n) i)) = f ((π ^ n) i) + (f (π ((π ^ n) i)) - f ((π ^ n) i)) by ring,
        hdiff_n n, ih]
      push_cast
      ring
  have hord_pos : 0 < orderOf π := orderOf_pos π
  have hcyc := hstep (orderOf π)
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at hcyc
  have hmul : ((orderOf π : ℕ) : ℝ) * (f (π i) - f i) = 0 := by linarith
  have hsub : f (π i) - f i = 0 :=
    (mul_eq_zero.1 hmul).resolve_left (Nat.cast_ne_zero.2 hord_pos.ne')
  linarith

section StagePolarizedOrbit

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}

/-- **Automatic norm identity + component-average equality from a `π`-orbit-constant polarized
comparison (arbitrary degree `q > 0`, ZERO `|Nm(a)|^2 = q^[L:ℚ]` assumption!):**
given a permutation `π : Equiv.Perm (P.Φ s)` and polarized degree-`q` comparisons sending axis
`i ↦ π i` with algebraic tangent eigenvalues `a : P.Φ s → L` whose norms satisfy
`|Nm_{L/ℚ}(a (π i))| = |Nm_{L/ℚ}(a i)|` for every `i`, telescoping around each finite `π`-orbit
proves BOTH `avg (μ (π i)) = avg (μ i)` AND `|Nm_{L/ℚ}(a i)| ^ 2 = q ^ [L : ℚ]` for all `i`! -/
theorem avg_log_scale_eq_and_norm_sq_eq_pow_of_polarizedHom_perm
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    {L : IntermediateField ℚ ℂ} [NumberField L] (extK : TM.K ≤ L)
    (perm : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s))
    (q : ℕ) (hq : q ≠ 0) (a : P.Φ s → L) (ha : ∀ i, a i ≠ 0)
    (hnorm_orbit : ∀ i : P.Φ s,
      |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|)
    (geom : ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
      let η := (emb.comp (IntermediateField.inclusion extK)).toRingHom
      let η' := ((perm emb).comp (IntermediateField.inclusion extK)).toRingHom
      ∃ (f : (Over.pullback (complexBase η)).obj S.principal.group ⟶
          (Over.pullback (complexBase η')).obj S.principal.group),
        IsAdditive f ∧
        Pic.pull f.left (S.principal.line.pull
          ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left).picClass =
          q • (S.principal.line.pull
            ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left).picClass ∧
        (S.reciprocityPeriods powers hw dual η).val.homTangent η' f (Pi.single i 1) =
          Pi.single (π i) (emb (a i))) :
    let μ (η : TM.K →ₐ[ℚ] ℂ) (r : P.Φ s) :=
      Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale r‖ ^ 2)
    (∀ i : P.Φ s,
      avgOverComplexEmbs TM.K (fun η ↦ μ η (π i)) = avgOverComplexEmbs TM.K (fun η ↦ μ η i)) ∧
    (∀ i : P.Φ s, |(Algebra.norm ℚ (a i) : ℝ)| ^ 2 = (q : ℝ) ^ Module.finrank ℚ L) := by
  intro μ
  have hsub (i : P.Φ s) :
      avgOverComplexEmbs TM.K (fun η ↦ μ η (π i)) - avgOverComplexEmbs TM.K (fun η ↦ μ η i) =
        Real.log q - 2 / (Module.finrank ℚ L : ℝ) * Real.log |(Algebra.norm ℚ (a i) : ℝ)| :=
    S.avg_log_scale_sub_of_polarizedHom powers hw dual extK perm q hq (a i) (ha i) i (π i) (geom i)
  have hconst (i : P.Φ s) :
      avgOverComplexEmbs TM.K (fun η ↦ μ η (π (π i))) - avgOverComplexEmbs TM.K (fun η ↦ μ η (π i)) =
        avgOverComplexEmbs TM.K (fun η ↦ μ η (π i)) - avgOverComplexEmbs TM.K (fun η ↦ μ η i) := by
    rw [hsub (π i), hsub i, hnorm_orbit i]
  have heq : ∀ i : P.Φ s,
      avgOverComplexEmbs TM.K (fun η ↦ μ η (π i)) = avgOverComplexEmbs TM.K (fun η ↦ μ η i) :=
    eq_apply_of_perm_const_diff π (fun r ↦ avgOverComplexEmbs TM.K (fun η ↦ μ η r)) hconst
  refine ⟨heq, fun i ↦ ?_⟩
  have h0 := hsub i
  rw [heq i, sub_self] at h0
  have hfr : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hlog : 2 * Real.log |(Algebra.norm ℚ (a i) : ℝ)| =
      (Module.finrank ℚ L : ℝ) * Real.log q := by
    have h1 : 2 / (Module.finrank ℚ L : ℝ) * Real.log |(Algebra.norm ℚ (a i) : ℝ)| = Real.log q := by
      linarith
    have h2 := congrArg (· * (Module.finrank ℚ L : ℝ)) h1
    field_simp [hfr] at h2
    linarith
  have hna_pos : 0 < |(Algebra.norm ℚ (a i) : ℝ)| := by
    have hna : Algebra.norm ℚ (a i) ≠ 0 := (Algebra.norm_ne_zero_iff).2 (ha i)
    exact abs_pos.2 (Rat.cast_ne_zero.2 hna)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hq)
  have hlog_pow : Real.log (|(Algebra.norm ℚ (a i) : ℝ)| ^ 2) =
      Real.log ((q : ℝ) ^ Module.finrank ℚ L) := by
    rw [Real.log_pow, Real.log_pow]
    simpa [Nat.cast_ofNat] using hlog
  exact Real.log_injOn_pos (pow_pos hna_pos 2) (pow_pos hq_pos _) hlog_pow

/-- **Integral degree-`1` polarized permutation theorem (ZERO norm-constancy & ZERO inverse assumption!):**
for any `q = 1` polarized comparison along `π : Equiv.Perm (P.Φ s)` whose tangent eigenvalues
`a : P.Φ s → 𝓞 L` are nonzero algebraic integers (`|Nm(a i)| ≥ 1`), telescoping around `π` forces
BOTH `avg (μ (π i)) = avg (μ i)` AND `|Nm_{L/ℚ}(a i)| = 1` for EVERY `i : P.Φ s`! -/
theorem avg_log_scale_eq_and_norm_eq_one_of_integral_degreeOne_perm
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    {L : IntermediateField ℚ ℂ} [NumberField L] (extK : TM.K ≤ L)
    (perm : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s))
    (a : P.Φ s → 𝓞 L) (ha : ∀ i, (a i : L) ≠ 0)
    (geom : ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
      let η := (emb.comp (IntermediateField.inclusion extK)).toRingHom
      let η' := ((perm emb).comp (IntermediateField.inclusion extK)).toRingHom
      ∃ (f : (Over.pullback (complexBase η)).obj S.principal.group ⟶
          (Over.pullback (complexBase η')).obj S.principal.group),
        IsAdditive f ∧
        Pic.pull f.left (S.principal.line.pull
          ((Over.mapPullbackAdj (complexBase η')).counit.app S.principal.group).left).picClass =
          (1 : ℕ) • (S.principal.line.pull
            ((Over.mapPullbackAdj (complexBase η)).counit.app S.principal.group).left).picClass ∧
        (S.reciprocityPeriods powers hw dual η).val.homTangent η' f (Pi.single i 1) =
          Pi.single (π i) (emb (a i : L))) :
    let μ (η : TM.K →ₐ[ℚ] ℂ) (r : P.Φ s) :=
      Real.log (‖(S.reciprocityWeil powers hw dual η.toRingHom).scale r‖ ^ 2)
    (∀ i : P.Φ s,
      avgOverComplexEmbs TM.K (fun η ↦ μ η (π i)) = avgOverComplexEmbs TM.K (fun η ↦ μ η i)) ∧
    (∀ i : P.Φ s, |(Algebra.norm ℚ (a i : L) : ℝ)| = 1) := by
  intro μ
  have hnorm_ge_one (i : P.Φ s) : (1 : ℝ) ≤ |(Algebra.norm ℚ (a i : L) : ℝ)| := by
    have h_int : Algebra.norm ℚ (a i : L) = ((Algebra.norm ℤ (a i) : ℤ) : ℚ) := by
      simpa using (Algebra.coe_norm_int (a i)).symm
    have hnz_int : Algebra.norm ℤ (a i) ≠ 0 := by
      intro h0
      have hq0 : Algebra.norm ℚ (a i : L) = 0 := by rw [h_int, h0]; simp
      exact (Algebra.norm_ne_zero_iff.2 (ha i)) hq0
    have h_one_le : (1 : ℤ) ≤ |Algebra.norm ℤ (a i)| := Int.one_le_abs hnz_int
    rw [h_int, Rat.cast_intCast]
    exact_mod_cast h_one_le
  have hsub (i : P.Φ s) :
      avgOverComplexEmbs TM.K (fun η ↦ μ η (π i)) - avgOverComplexEmbs TM.K (fun η ↦ μ η i) =
        -(2 / (Module.finrank ℚ L : ℝ) * Real.log |(Algebra.norm ℚ (a i : L) : ℝ)|) := by
    have h := S.avg_log_scale_sub_of_polarizedHom powers hw dual extK perm 1 one_ne_zero
      (a i : L) (ha i) i (π i) (geom i)
    rw [Nat.cast_one, Real.log_one, zero_sub] at h
    exact h
  have hle (i : P.Φ s) :
      avgOverComplexEmbs TM.K (fun η ↦ μ η (π i)) ≤ avgOverComplexEmbs TM.K (fun η ↦ μ η i) := by
    have hlog_nn : 0 ≤ Real.log |(Algebra.norm ℚ (a i : L) : ℝ)| :=
      Real.log_nonneg (hnorm_ge_one i)
    have hcoeff_nn : 0 ≤ 2 / (Module.finrank ℚ L : ℝ) := by positivity
    have hprod_nn : 0 ≤ 2 / (Module.finrank ℚ L : ℝ) * Real.log |(Algebra.norm ℚ (a i : L) : ℝ)| :=
      mul_nonneg hcoeff_nn hlog_nn
    linarith [hsub i]
  have heq : ∀ i : P.Φ s,
      avgOverComplexEmbs TM.K (fun η ↦ μ η (π i)) = avgOverComplexEmbs TM.K (fun η ↦ μ η i) :=
    eq_apply_of_perm_le π (fun r ↦ avgOverComplexEmbs TM.K (fun η ↦ μ η r)) hle
  refine ⟨heq, fun i ↦ ?_⟩
  have h0 := hsub i
  rw [heq i, sub_self] at h0
  have hfr_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have hlog0 : Real.log |(Algebra.norm ℚ (a i : L) : ℝ)| = 0 := by
    have hcoeff_ne : (2 : ℝ) / (Module.finrank ℚ L : ℝ) ≠ 0 := div_ne_zero two_ne_zero hfr_pos.ne'
    have hmul : (2 : ℝ) / (Module.finrank ℚ L : ℝ) * Real.log |(Algebra.norm ℚ (a i : L) : ℝ)| = 0 := by
      linarith
    exact (mul_eq_zero.1 hmul).resolve_left hcoeff_ne
  exact Real.log_injOn_pos (Set.mem_Ioi.2 (lt_of_lt_of_le zero_lt_one (hnorm_ge_one i)))
    (Set.mem_Ioi.2 zero_lt_one) (hlog0.trans Real.log_one.symm)

private theorem atStage_of_markedPrincipalCMStage_perm
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {T : ERH.ThetaModel P s}
    (D₀ : PrincipalThetaModel T.K)
    (law : D₀.line.picClass.ParallelogramLaw)
    (u : Uniformisation
      ((Over.pullback (complexBase T.K.val.toRingHom)).obj D₀.group)
      (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (powers : HasMarkedThetaPowers (E := P.E s) D₀ u)
    (hvac :
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := T.K.val.toRingHom)
        (M := D₀.model law) u lat D₀.isSection
        (powers.signedDivisor lat law)).sectionFunction D₀.section = T.F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    (action : ModuleObj (𝓞 (P.E s)) D₀.group)
    (cm : letI : ModuleObj (𝓞 (P.E s)) (D₀.model law).group := action
      ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := D₀.model law) u (cmActionFock (P.E s) Unit a z) =
        a • markedExpMap (M := D₀.model law) u z)
    {U : (D₀.model law).X.Opens} {w : P.Φ s → Γ((D₀.model law).X, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K)}
    (hw : letI := action; IsLieChart D₀.group (New.Arakelov.genericBase T.K) U w m)
    (dual : let S : MarkedPrincipalCMStage P s T.K :=
        ⟨D₀, action, law, u, lat, cm, powers.signedDivisor lat law⟩
      ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
        (fun p ↦ T.s_upper p.1 * x p.1) = x)
    (h_integ : ∀ i : P.Φ s, (Pi.single i 1 : P.Φ s → T.K) ∈ New.Arakelov.lieLattice D₀.group w)
    (h_idx : 2 * Real.log ((Submodule.span (𝓞 T.K) (Set.range fun i : P.Φ s ↦
        (Pi.single i 1 : P.Φ s → T.K))).toAddSubgroup.relIndex
        (New.Arakelov.lieLattice D₀.group w).toAddSubgroup : ℝ) /
      Module.finrank ℚ T.K = ERH.MarkedCotangent.stageDiscrCorrection P s)
    (h_stage : New.Arakelov.faltingsHeight D₀.group =
      (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType)
    (i₀ : P.Φ s)
    (rows : let S : MarkedPrincipalCMStage P s T.K :=
        ⟨D₀, action, law, u, lat, cm, powers.signedDivisor lat law⟩
      ∀ j : P.Φ s,
      ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (inc : T.K ≤ L)
        (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s)) (q : ℕ) (a : P.Φ s → L),
        π i₀ = j ∧ q ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
        (∀ i, |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|) ∧
        ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
          let η := (emb.comp (IntermediateField.inclusion inc)).toRingHom
          let η' := ((r emb).comp (IntermediateField.inclusion inc)).toRingHom
          ∃ f : (Over.pullback (complexBase η)).obj (D₀.model law).group ⟶
              (Over.pullback (complexBase η')).obj (D₀.model law).group,
            IsAdditive f ∧
            Pic.pull f.left (D₀.line.pull
              ((Over.mapPullbackAdj (complexBase η')).counit.app (D₀.model law).group).left).picClass =
              q • (D₀.line.pull
                ((Over.mapPullbackAdj (complexBase η)).counit.app (D₀.model law).group).left).picClass ∧
            (S.reciprocityPeriods powers hw dual η).val.homTangent η' f (Pi.single i 1) =
              Pi.single (π i) (emb (a i))) :
    ∃ μ : (T.K →ₐ[ℚ] ℂ) → P.Φ s → ℝ,
      (∀ i, avgOverComplexEmbs T.K (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s T.s_upper T.K μ := by
  let S : MarkedPrincipalCMStage P s T.K :=
    ⟨D₀, action, law, u, lat, cm, powers.signedDivisor lat law⟩
  let t (η : T.K →ₐ[ℚ] ℂ) := (S.reciprocityWeil powers hw dual η.toRingHom).scale
  let μ η i := Real.log (‖t η i‖ ^ 2)
  obtain ⟨_, raw, det⟩ := S.raw_and_detHeight powers hvac M_bot hw dual h_integ h_idx h_stage
  have same (j : P.Φ s) :
      avgOverComplexEmbs T.K (fun η ↦ μ η j) = avgOverComplexEmbs T.K (fun η ↦ μ η i₀) := by
    obtain ⟨L, _, inc, r, π, q, a, hπj, hq, ha, hnorm_orb, hgeom⟩ := rows j
    have heq := (avg_log_scale_eq_and_norm_sq_eq_pow_of_polarizedHom_perm S powers hw dual
      inc r π q hq a ha hnorm_orb hgeom).1 i₀
    rwa [hπj] at heq
  exact ⟨μ, fun i ↦
    ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
      P s M_bot hAvg μ (fun i j ↦ (same i).trans (same j).symm) det i, raw⟩

/-- **Zero-`hL1`, zero-`integ`, zero-`stageDiscrCorrection`, zero-norm-identity polarized-reciprocity
eventual-stage `HasOneSidedConjugateDatum` caller:**
Upgrades `MarkedPolarizedEndpoint.eventually_hasOneSidedConjugateDatum_of_polarizedReciprocity_L1`:
1. replaces `integ ∧ hL1` with `(L1)+(L2)` (`h_cyc` + `h_eig`, discharging `h_stable` automatically
   from `hw` + `dual` via `MarkedCoefficientEmbeddings.markedCMColumn` + `lieLattice_mulVec_mem`!),
2. replaces the per-pair arithmetic norm identity `|Nm(a)| ^ 2 = q ^ [L : ℚ]` with a transitive
   family of polarized degree-`q` comparisons along permutations `π : Equiv.Perm (P.Φ s)` whose
   eigenvalue norms are constant along `π`-orbits (`avg_log_scale_eq_and_norm_sq_eq_pow_of_polarizedHom_perm`). -/
theorem eventually_hasOneSidedConjugateDatum_of_polarizedReciprocity_cyclicLie_and_perm
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model (law s)) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) (law s))).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let M := (D₀ s).model (law s)
      let div := (powers s).signedDivisor (lat s) (law s)
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law s, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (New.Arakelov.genericBase T.K) U w m)
          (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
            (fun p ↦ T.s_upper p.1 * x p.1) = x),
          (∀ P_max : Ideal (𝓞 T.K), P_max.IsMaximal →
            ∃ v ∈ New.Arakelov.lieLattice M.group w,
              New.Arakelov.lieLattice M.group w ≤
                Submodule.span (𝓞 T.K)
                  (Set.range fun a : 𝓞 (P.E s) ↦
                    fun τ ↦ ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.cmEmbedding S hw dual τ a * v τ) ⊔
                  P_max • New.Arakelov.lieLattice M.group w) ∧
          (∀ (τ : P.Φ s) (y : T.K),
            Pi.single τ y ∈ New.Arakelov.lieLattice M.group w ↔
              y ∈ (algebraMap (𝓞 T.K) T.K).range) ∧
          (New.Arakelov.faltingsHeight M.group =
            (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (inc : T.K ≤ L)
              (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s)) (q : ℕ) (a : P.Φ s → L),
              π i₀ = j ∧ q ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
              (∀ i, |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|) ∧
              ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
                let η := (emb.comp (IntermediateField.inclusion inc)).toRingHom
                let η' := ((r emb).comp (IntermediateField.inclusion inc)).toRingHom
                ∃ f : (Over.pullback (complexBase η)).obj M.group ⟶
                    (Over.pullback (complexBase η')).obj M.group,
                  IsAdditive f ∧
                  Pic.pull f.left ((D₀ s).line.pull
                    ((Over.mapPullbackAdj (complexBase η')).counit.app M.group).left).picClass =
                    q • ((D₀ s).line.pull
                      ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left).picClass ∧
                  (S.reciprocityPeriods (powers s) hw dual η).val.homTangent η' f (Pi.single i 1) =
                    Pi.single (π i) (emb (a i))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  have atStage (s : ℕ) : ∃ μ : ((TM s).K →ₐ[ℚ] ℂ) → P.Φ s → ℝ, s₁ ≤ s →
      (∀ i, avgOverComplexEmbs (TM s).K (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (TM s).K μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨action, cm, U, w, m, hw, dual, h_cyc, h_eig, stage, i₀, rows⟩ := h_geom s hs
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
      let : ModuleObj (𝓞 (P.E s)) (D₀ s).group := action
      have h_integ : ∀ i : P.Φ s, (Pi.single i 1 : P.Φ s → (TM s).K) ∈
          New.Arakelov.lieLattice (D₀ s).group w :=
        fun i ↦ (h_eig i 1).2 ⟨1, map_one _⟩
      have h_index :
          2 * Real.log ((Submodule.span (𝓞 (TM s).K) (Set.range fun i : P.Φ s ↦
            (Pi.single i 1 : P.Φ s → (TM s).K))).toAddSubgroup.relIndex
              (New.Arakelov.lieLattice (D₀ s).group w).toAddSubgroup : ℝ) /
            (Module.finrank ℚ (TM s).K : ℝ) =
          ERH.MarkedCotangent.stageDiscrCorrection P s :=
        ERH.MarkedCotangent.h_idx_of_cyclic_lieLattice P s
          (ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.cmEmbedding S hw dual) (fun _ _ ↦ rfl)
          (New.Arakelov.lieLattice (D₀ s).group w)
          (New.Arakelov.lieLattice_fg (powers s).relativeDimension hw) (S.lieLattice_stable hw dual) h_cyc h_eig
      obtain ⟨μ, hμ, hraw⟩ := atStage_of_markedPrincipalCMStage_perm (D₀ s) (law s) (u s) (lat s)
        (powers s) (hvac s) M_bot hAvg action cm hw dual h_integ h_index stage i₀ rows
      exact ⟨μ, fun _ ↦ ⟨hμ, hraw⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose μ hμ using atStage
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM)
    (fun s ↦ (TM s).K) μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

end StagePolarizedOrbit

end PolarizedOrbitTelescoping

/-! ## §10. Unconditional Stage-Height Discharge (`faltingsHeight = [E_s : F] · M_bot.height`) on `MarkedPrincipalCMStage`

Eliminates the per-stage Faltings-height hypothesis
`Arakelov.faltingsHeight M.group = [P.E s : P.F] * M_bot.height P.vacuumBottomCMType`
from BOTH `MarkedPolarizedEndpoint` (`d5c0b3c0036`) AND `erh-23`'s arbitrary-chart
`ScaledReciprocity` (`8e043d532f51`), using ONLY the stage's own `(u s, lat s, powers s, action, cm)`
plus ONE stage-independent host abelian variety `A_F / Spec ℂ` matching `M_bot.A P.vacuumBottomCMType`:

1. `MarkedPrincipalCMStage.exists_iso_cmVariety`: applies `P.existsUnique_cmVarietyIso_of_periods`
   to `S.uniformisation`, `S.lattice`, `S.cm_marked`, and the projective embedding + parallelogram
   power inside `powers` to construct an `𝓞 (P.E s)`-linear isomorphism
   `e : P.cmVariety s ≅ (Over.pullback (complexBase K.val.toRingHom)).obj S.principal.group`.
2. `MarkedPrincipalCMStage.faltingsHeight_eq_cmVarietyHeight`: proves
   `New.Arakelov.faltingsHeight S.principal.group = ERH.cmVarietyHeight P s` unconditionally.
3. `MarkedPrincipalCMStage.faltingsHeight_eq_finrank_mul_of_hostVariety`: composes (1) with
   `ERH.hasHeight_of_iso_cmVariety` and
   `ERH.BottomCMModelFamily.faltingsHeight_stage_eq_finrank_mul_of_hostVariety` to discharge
   `New.Arakelov.faltingsHeight S.principal.group = [P.E s : P.F] * M_bot.height P.vacuumBottomCMType`
   unconditionally for EVERY stage `s : ℕ`.
4. `sum_avg_of_scaledPeriodDatum_hostVariety_and_cyclic_lieLattice` &
   `eventually_hasOneSidedConjugateDatum_of_hostVariety_polarizedReciprocity_cyclicLie_and_perm`:
   combines Batches 5, 6, and 7 to drop ALL of `dual`/`integ`/`hL1`/`stageDiscrCorrection`/
   `|Nm(a)|^2 = q^[L:ℚ]`/`faltingsHeight` simultaneously! -/

section MarkedStageSerreHeight

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Matrix New New.Space New.Variety
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Unconditional complex-fibre identification `P.cmVariety s ≅ (S.principal.group)_ℂ`:**
every `MarkedPrincipalCMStage P s K` equipped with `HasMarkedThetaPowers` has complex fibre
`𝓞 (P.E s)`-linearly (and hence additively) isomorphic to the named physical CM variety
`P.cmVariety s`. -/
theorem exists_iso_cmVariety_of_markedPrincipalCMStage
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation) :
    letI : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
    ∃ e : P.cmVariety s ≅
        (Over.pullback (New.Arakelov.complexBase K.val.toRingHom)).obj S.principal.group,
      IsLinear (R := 𝓞 (P.E s)) e.hom := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  let Y : Over (Spec (of ℂ)) :=
    (Over.pullback (New.Arakelov.complexBase K.val.toRingHom)).obj S.principal.group
  let baseCM := New.Variety.isGroupBaseChange_counit (New.Arakelov.complexBase K.val.toRingHom)
    (A := S.principal.group) (O := 𝓞 (P.E s))
  obtain ⟨_, d, J, _, N, hN_cls, emb, _⟩ := powers
  let π := ((Over.mapPullbackAdj (New.Arakelov.complexBase K.val.toRingHom)).counit.app
    S.principal.group).left
  let L_ℂ : LineBundle Y.left S.principal.chart := S.principal.line.pull π
  have hfibrePar : Pic.ParallelogramLaw (A := Y) L_ℂ.picClass := by
    intro T x y
    have hpoint (z : T ⟶ Y) :
        Pic.atPoint (A := Y) (T := T) L_ℂ.picClass z =
          Pic.atPoint (A := S.principal.group)
            (T := (Over.map (New.Arakelov.complexBase K.val.toRingHom)).obj T)
            S.principal.line.picClass (baseCM.pointEquiv z) :=
      baseCM.atPoint_picClass_pull z
    simp only [hpoint, map_add, map_sub, map_zero]
    exact S.parallelogram (baseCM.pointEquiv x) (baseCM.pointEquiv y)
  have hparN : Pic.ParallelogramLaw (A := Y) N.picClass := by
    intro T x y
    rw [hN_cls]
    have hL_eq : (S.principal.line.pull π).picClass = L_ℂ.picClass := rfl
    have hpull_smul (z : T ⟶ Y) :
        Pic.pull z.left (d • L_ℂ.picClass) = d • Pic.pull z.left L_ℂ.picClass :=
      map_nsmul (Pic.pull z.left) d L_ℂ.picClass
    change Pic.pull (x + y).left (d • L_ℂ.picClass) + Pic.pull (x - y).left (d • L_ℂ.picClass) +
        2 • Pic.pull (0 : T ⟶ Y).left (d • L_ℂ.picClass) =
      2 • (Pic.pull x.left (d • L_ℂ.picClass) + Pic.pull y.left (d • L_ℂ.picClass))
    rw [hpull_smul (x + y), hpull_smul (x - y), hpull_smul 0, hpull_smul x, hpull_smul y]
    simpa only [Pic.atPoint, nsmul_add, smul_comm d (2 : ℕ)] using congrArg (d • ·) (hfibrePar x y)
  have hcm_Y (b : 𝓞 (P.E s)) (z : InfinitePlace (P.E s) × Unit → ℂ) :
      S.uniformisation.expMap (cmActionFock (P.E s) Unit b z) = b • S.uniformisation.expMap z := by
    apply baseCM.pointEquiv.injective
    have hsm : baseCM.pointEquiv (b • S.uniformisation.expMap z) =
        b • baseCM.pointEquiv (S.uniformisation.expMap z) := map_smul baseCM.pointEquiv b _
    rw [hsm]
    exact S.cm_marked b z
  obtain ⟨e, ⟨hlin, _⟩, _⟩ := P.existsUnique_cmVarietyIso_of_periods s S.uniformisation
    (ContinuousLinearEquiv.refl ℂ _) (fun z ↦ by simp [S.lattice]) hcm_Y emb hparN
  exact ⟨e, hlin⟩

/-- **Unconditional stage Faltings-height identification with `ERH.cmVarietyHeight P s`:**
for every `MarkedPrincipalCMStage P s K` with `HasMarkedThetaPowers`,
`New.Arakelov.faltingsHeight S.principal.group = ERH.cmVarietyHeight P s`. -/
theorem faltingsHeight_eq_cmVarietyHeight_of_markedPrincipalCMStage
    {P : Parameters k} {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation) :
    New.Arakelov.faltingsHeight S.principal.group = ERH.cmVarietyHeight P s := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  obtain ⟨e, hlin⟩ := exists_iso_cmVariety_of_markedPrincipalCMStage S powers
  have : IsAdditive e.hom := hlin.toIsAddMonHom
  exact ERH.faltingsHeight_eq_cmVarietyHeight P s K.val.toRingHom e powers.relativeDimension

/-- **Unconditional stage-height discharge (`faltingsHeight = [P.E s : P.F] * M_bot.height Φ_vac`)
from ONE stage-independent host abelian variety `A_F / Spec ℂ`:**
discharges the `stage` hypothesis of `MarkedPrincipalCMStage.raw_and_detHeight`,
`MarkedPolarizedEndpoint`, and `erh-23`'s `ScaledReciprocity` for EVERY stage `s : ℕ` with ZERO
per-stage height or product-isomorphism assumptions! -/
theorem faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_hostVariety
    {P : Parameters k} (M_bot : ERH.BottomCMModelFamily P)
    {A_F : Over (Spec (of ℂ))} [IsAbelianScheme A_F] [ModuleObj (𝓞 P.F) A_F]
    {κ : Type} [Finite κ] {N_F : LineBundle A_F.left κ}
    (hN_F : N_F.IsProjEmbedding A_F.hom) (hN_par : N_F.picClass.ParallelogramLaw)
    (u₀ : Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ)
    {p_0 : (Over.map (New.Arakelov.complexBase σ_bot)).obj A_F ⟶ M_bot.A P.vacuumBottomCMType}
    (hp_0 : @IsGroupBaseChange _ _ (New.Arakelov.complexBase σ_bot)
      (M_bot.A P.vacuumBottomCMType) _ ℤ _ New.instModuleObjInt A_F _ New.instModuleObjInt p_0)
    {s : ℕ} {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation) :
    New.Arakelov.faltingsHeight S.principal.group =
      (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  obtain ⟨e, hlin⟩ := exists_iso_cmVariety_of_markedPrincipalCMStage S powers
  have : IsAdditive e.hom := hlin.toIsAddMonHom
  have hAs : New.Arakelov.HasHeight S.principal.group :=
    ERH.hasHeight_of_iso_cmVariety P s K.val.toRingHom e powers.relativeDimension
  let : ModuleObj ℤ S.principal.group := New.instModuleObjInt
  let hp_s := (IsGroupBaseChange.toInt
    (New.Variety.isGroupBaseChange_counit (O := ℤ) (A := S.principal.group)
      (New.Arakelov.complexBase K.val.toRingHom))).precomp_iso e
  exact M_bot.faltingsHeight_stage_eq_finrank_mul_of_hostVariety s hN_F hN_par u₀ hu₀_smul hu₀_L
    K.val.toRingHom σ_bot hAs hp_s hp_0

/-- **Combined Batch 5 + Batch 7 arbitrary-chart `hμ_det` directly onto `M_bot.height Φ_vac`:**
for ANY `MarkedPrincipalCMStage P s K` with `HasMarkedThetaPowers`, ANY algebraic Lie chart `w`
over `K` (`ZERO dual`, `ZERO integ`, `ZERO diagonal`), `IsPeriodDatum A w (ρ ∘ inc) (diagonal (t ρ) * (B.val.map ρ)⁻¹) 1`,
`hB_cm`, local cyclicity `h_cyc_K` on `lieLattice A w`, marked-axis primitivity `h_eig`, and ONE
stage-independent host abelian variety `A_F` for `M_bot.A Φ_vac`:
`∑ τ, avg_F log ‖t ρ τ‖² = 2 * [P.E s : P.F] * M_bot.height P.vacuumBottomCMType + stageDiscrCorrection P s`! -/
theorem sum_avg_of_scaledPeriodDatum_hostVariety_and_cyclic_lieLattice
    {P : Parameters k} (M_bot : ERH.BottomCMModelFamily P)
    {A_F : Over (Spec (of ℂ))} [IsAbelianScheme A_F] [ModuleObj (𝓞 P.F) A_F]
    {κ : Type} [Finite κ] {N_F : LineBundle A_F.left κ}
    (hN_F : N_F.IsProjEmbedding A_F.hom) (hN_par : N_F.picClass.ParallelogramLaw)
    (u₀ : Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ)
    {p_0 : (Over.map (New.Arakelov.complexBase σ_bot)).obj A_F ⟶ M_bot.A P.vacuumBottomCMType}
    (hp_0 : @IsGroupBaseChange _ _ (New.Arakelov.complexBase σ_bot)
      (M_bot.A P.vacuumBottomCMType) _ ℤ _ New.instModuleObjInt A_F _ New.instModuleObjInt p_0)
    {s : ℕ} {K F : IntermediateField ℚ ℂ} [NumberField K] [NumberField F] (le : K ≤ F)
    (S : MarkedPrincipalCMStage P s K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    (emb : P.Φ s → (P.E s →+* F)) (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {V : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, V)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of K)}
    (hw : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase K) V w m)
    (B : GL (P.Φ s) F) (t : (F →ₐ[ℚ] ℂ) → P.Φ s → ℂ) (ht : ∀ ρ τ, t ρ τ ≠ 0)
    (hper : ∀ ρ : F →ₐ[ℚ] ℂ,
      New.Arakelov.IsPeriodDatum S.principal.group w (ρ.comp (IntermediateField.inclusion le)).toRingHom
        (Matrix.diagonal (t ρ) * (B.val.map ρ)⁻¹) 1)
    (hB_cm : ∀ (a : 𝓞 (P.E s)) (x : P.Φ s → ℂ),
      B.val.map F.val.toRingHom *ᵥ (fun τ ↦ Φ τ (a : P.E s) * x τ) =
        (m a).map K.val.toRingHom *ᵥ (B.val.map F.val.toRingHom *ᵥ x))
    (h_cyc_K : ∀ P_K : Ideal (𝓞 K), P_K.IsMaximal →
      ∃ v ∈ New.Arakelov.lieLattice S.principal.group w,
        New.Arakelov.lieLattice S.principal.group w ≤
          Submodule.span (𝓞 K) (Set.range fun a : 𝓞 (P.E s) ↦ (m a).mulVec v) ⊔
            P_K • New.Arakelov.lieLattice S.principal.group w)
    (h_eig : ∀ (τ : P.Φ s) (y : F),
      Pi.single τ y ∈ markedAxisLattice le B (New.Arakelov.lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 F) F).range) :
    ∑ τ : P.Φ s, New.avgOverComplexEmbs F (fun ρ ↦ Real.log (‖t ρ τ‖ ^ 2)) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  have hdet := sum_avg_of_scaledPeriodDatum_and_cyclic_lieLattice P s le emb hemb
    powers.relativeDimension hw B t ht hper hB_cm h_cyc_K h_eig
  have hstage := faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_hostVariety
    M_bot hN_F hN_par u₀ hu₀_smul hu₀_L σ_bot hp_0 S powers
  rw [hdet, hstage]
  ring

/-- **Ultimate zero-`stage`, zero-`hL1`, zero-`integ`, zero-`stageDiscrCorrection`,
zero-norm-identity polarized-reciprocity eventual-stage `HasOneSidedConjugateDatum` caller:**
combines Batch 6 (`eventually_hasOneSidedConjugateDatum_of_polarizedReciprocity_cyclicLie_and_perm`)
with Batch 7 (`faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_hostVariety`), leaving
ONLY ONE stage-independent host abelian variety `A_F` for `M_bot.A Φ_vac` plus `(h_cyc, h_eig)`
and transitive `π`-orbit-constant polarized comparisons at each stage `s ≥ s₁`! -/
theorem eventually_hasOneSidedConjugateDatum_of_hostVariety_polarizedReciprocity_cyclicLie_and_perm
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (New.Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model (law s)) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) (law s))).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    {A_F : Over (Spec (of ℂ))} [IsAbelianScheme A_F] [ModuleObj (𝓞 P.F) A_F]
    {κ : Type} [Finite κ] {N_F : LineBundle A_F.left κ}
    (hN_F : N_F.IsProjEmbedding A_F.hom) (hN_par : N_F.picClass.ParallelogramLaw)
    (u₀ : Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ)
    {p_0 : (Over.map (New.Arakelov.complexBase σ_bot)).obj A_F ⟶ M_bot.A P.vacuumBottomCMType}
    (hp_0 : @IsGroupBaseChange _ _ (New.Arakelov.complexBase σ_bot)
      (M_bot.A P.vacuumBottomCMType) _ ℤ _ New.instModuleObjInt A_F _ New.instModuleObjInt p_0)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let M := (D₀ s).model (law s)
      let div := (powers s).signedDivisor (lat s) (law s)
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law s, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (New.Arakelov.genericBase T.K) U w m)
          (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
            (fun p ↦ T.s_upper p.1 * x p.1) = x),
          (∀ P_max : Ideal (𝓞 T.K), P_max.IsMaximal →
            ∃ v ∈ New.Arakelov.lieLattice M.group w,
              New.Arakelov.lieLattice M.group w ≤
                Submodule.span (𝓞 T.K)
                  (Set.range fun a : 𝓞 (P.E s) ↦
                    fun τ ↦ ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.cmEmbedding S hw dual τ a * v τ) ⊔
                  P_max • New.Arakelov.lieLattice M.group w) ∧
          (∀ (τ : P.Φ s) (y : T.K),
            Pi.single τ y ∈ New.Arakelov.lieLattice M.group w ↔
              y ∈ (algebraMap (𝓞 T.K) T.K).range) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (inc : T.K ≤ L)
              (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s)) (q : ℕ) (a : P.Φ s → L),
              π i₀ = j ∧ q ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
              (∀ i, |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|) ∧
              ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
                let η := (emb.comp (IntermediateField.inclusion inc)).toRingHom
                let η' := ((r emb).comp (IntermediateField.inclusion inc)).toRingHom
                ∃ f : (Over.pullback (New.Arakelov.complexBase η)).obj M.group ⟶
                    (Over.pullback (New.Arakelov.complexBase η')).obj M.group,
                  IsAdditive f ∧
                  Pic.pull f.left ((D₀ s).line.pull
                    ((Over.mapPullbackAdj (New.Arakelov.complexBase η')).counit.app M.group).left).picClass =
                    q • ((D₀ s).line.pull
                      ((Over.mapPullbackAdj (New.Arakelov.complexBase η)).counit.app M.group).left).picClass ∧
                  (S.reciprocityPeriods (powers s) hw dual η).val.homTangent η' f (Pi.single i 1) =
                    Pi.single (π i) (emb (a i))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  refine eventually_hasOneSidedConjugateDatum_of_polarizedReciprocity_cyclicLie_and_perm
    P TM D₀ law u lat powers hvac M_bot hAvg (s₁ := s₁) fun s hs ↦ ?_
  obtain ⟨action, cm, U, w, m, hw, dual, h_cyc, h_eig, i₀, rows⟩ := h_geom s hs
  let S : MarkedPrincipalCMStage P s (TM s).K :=
    ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
  have hstage := faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_hostVariety
    M_bot hN_F hN_par u₀ hu₀_smul hu₀_L σ_bot hp_0 S (powers s)
  exact ⟨action, cm, U, w, m, hw, dual, h_cyc, h_eig, hstage, i₀, rows⟩

end MarkedStageSerreHeight

/-! ## §11. Unified Host-Variety + Separating-Rows + Orbit-Telescoping Endpoint

`eventually_hasOneSidedConjugateDatum_of_hostVariety_separatingRows_and_perm` combines
`carbon-22` (`parallelogramLaw_of_markedThetaPowers`), `carbon-30` Wave 3
(`HasSeparatingRowsAt` + `cmEmbedding` + `lieLattice_stable`), Batch 7 (ONE stage-independent
host abelian variety `A_F` — ZERO per-stage `faltingsHeight` or `e_prod`), and Batch 6 (finite-orbit
telescoping — ZERO per-pair arithmetic norm identity `|Nm(a)|^2 = q^[L:ℚ]`) into a single minimal
eventual-stage `ERH.HasOneSidedConjugateDatum` caller. -/

section UnifiedPolarizedHostEndpoint

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Matrix New New.Space New.Variety
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **4-way unified eventual-stage `HasOneSidedConjugateDatum` caller (`carbon-22` + `carbon-30` +
`carbon-1` Batches 6 & 7):**
simultaneously eliminates:
* `law : ParallelogramLaw` & `cube_fib` (`parallelogramLaw_of_markedThetaPowers`),
* `h_cyc`, `hL1`, `integ`, `h_stable`, & `stageDiscrCorrection` (`HasSeparatingRowsAt`),
* per-stage `faltingsHeight` & per-stage `e_prod` (ONE stage-independent host variety `A_F`), AND
* the per-pair arithmetic norm identity `|(Algebra.norm ℚ a : ℝ)| ^ 2 = q ^ [L : ℚ]` (finite-orbit
  telescoping along transitive `π`-orbit-constant polarized comparisons)! -/
theorem eventually_hasOneSidedConjugateDatum_of_hostVariety_separatingRows_and_perm
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (New.Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    {A_F : Over (Spec (of ℂ))} [IsAbelianScheme A_F] [ModuleObj (𝓞 P.F) A_F]
    {κ : Type} [Finite κ] {N_F : LineBundle A_F.left κ}
    (hN_F : N_F.IsProjEmbedding A_F.hom) (hN_par : N_F.picClass.ParallelogramLaw)
    (u₀ : Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ)
    {p_0 : (Over.map (New.Arakelov.complexBase σ_bot)).obj A_F ⟶ M_bot.A P.vacuumBottomCMType}
    (hp_0 : @IsGroupBaseChange _ _ (New.Arakelov.complexBase σ_bot)
      (M_bot.A P.vacuumBottomCMType) _ ℤ _ New.instModuleObjInt A_F _ New.instModuleObjInt p_0)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (New.Arakelov.genericBase T.K) U w m)
          (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
            (fun p ↦ T.s_upper p.1 * x p.1) = x),
          (∀ (τ : P.Φ s) (y : T.K),
            Pi.single τ y ∈ New.Arakelov.lieLattice M.group w ↔
              y ∈ (algebraMap (𝓞 T.K) T.K).range) ∧
          (∀ Q : Ideal (𝓞 T.K), Q.IsMaximal →
            ERH.MarkedCotangent.HasSeparatingRowsAt
              (ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.cmEmbedding S hw dual)
              (New.Arakelov.lieLattice M.group w)
              (ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.lieLattice_stable S hw dual) Q) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (inc : T.K ≤ L)
              (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s)) (q : ℕ) (a : P.Φ s → L),
              π i₀ = j ∧ q ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
              (∀ i, |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|) ∧
              ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
                let η := (emb.comp (IntermediateField.inclusion inc)).toRingHom
                let η' := ((r emb).comp (IntermediateField.inclusion inc)).toRingHom
                ∃ f : (Over.pullback (New.Arakelov.complexBase η)).obj M.group ⟶
                    (Over.pullback (New.Arakelov.complexBase η')).obj M.group,
                  IsAdditive f ∧
                  Pic.pull f.left ((D₀ s).line.pull
                    ((Over.mapPullbackAdj (New.Arakelov.complexBase η')).counit.app M.group).left).picClass =
                    q • ((D₀ s).line.pull
                      ((Over.mapPullbackAdj (New.Arakelov.complexBase η)).counit.app M.group).left).picClass ∧
                  (S.reciprocityPeriods (powers s) hw dual η).val.homTangent η' f (Pi.single i 1) =
                    Pi.single (π i) (emb (a i))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  have atStage (s : ℕ) : ∃ μ : ((TM s).K →ₐ[ℚ] ℂ) → P.Φ s → ℝ, s₁ ≤ s →
      (∀ i, avgOverComplexEmbs (TM s).K (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (TM s).K μ := by
    by_cases hs : s₁ ≤ s
    · let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      obtain ⟨action, cm, U, w, m, hw, dual, h_eig, h_rows, i₀, rows⟩ := h_geom s hs
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨D₀ s, action, law, u s, lat s, cm, (powers s).signedDivisor (lat s) law⟩
      have h_fg : (New.Arakelov.lieLattice (D₀ s).group w).FG := by
        let : ModuleObj (𝓞 (P.E s)) (D₀ s).group := action
        exact New.Arakelov.lieLattice_fg (powers s).relativeDimension hw
      have h_integ : ∀ i : P.Φ s, (Pi.single i 1 : P.Φ s → (TM s).K) ∈
          New.Arakelov.lieLattice (D₀ s).group w :=
        fun i ↦ (h_eig i 1).2 ⟨1, map_one _⟩
      have h_idx : 2 * Real.log ((Submodule.span (𝓞 (TM s).K) (Set.range fun i : P.Φ s ↦
          (Pi.single i 1 : P.Φ s → (TM s).K))).toAddSubgroup.relIndex
            (New.Arakelov.lieLattice (D₀ s).group w).toAddSubgroup : ℝ) /
          Module.finrank ℚ (TM s).K = ERH.MarkedCotangent.stageDiscrCorrection P s :=
        ERH.MarkedCotangent.h_idx_of_separatingRows P s
          (ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.cmEmbedding S hw dual) (fun _ _ ↦ rfl)
          (New.Arakelov.lieLattice (D₀ s).group w) h_fg
          (ERH.VacuumDescent.CubicalFibreModel.MarkedPrincipalCMStage.lieLattice_stable S hw dual) h_rows h_eig
      have h_stage : New.Arakelov.faltingsHeight (D₀ s).group =
          (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType :=
        faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_hostVariety
          M_bot hN_F hN_par u₀ hu₀_smul hu₀_L σ_bot hp_0 S (powers s)
      obtain ⟨μ, hμ, hraw⟩ := atStage_of_markedPrincipalCMStage_perm (D₀ s) law (u s) (lat s)
        (powers s) (hvac s) M_bot hAvg action cm hw dual h_integ h_idx h_stage i₀ rows
      exact ⟨μ, fun _ ↦ ⟨hμ, hraw⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose μ hμ using atStage
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM)
    (fun s ↦ (TM s).K) μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

end UnifiedPolarizedHostEndpoint

/-! ## §12. Dual-Chart-Free `ScaledReciprocity` Discharges (Finite Correction + Host-Variety Height + Orbit Telescoping)

Plugs Batches 5, 6, and 7 directly into `erh-23`'s `MarkedScaledReciprocity` (`8e043d532f5`) and
`carbon-30` Wave 4's `MarkedScaledEndpoint` (`8dfceea0506`):

1. **`scaledReciprocity_cmValues_mem` & `scaledReciprocity_cmEmbedding`:**
   For ANY algebraic Lie chart `w` over `TM.K` (`ZERO dual`, `ZERO diagonal`), conjugates
   `S.scaledTangent_action hw R.native` by `R.matrix⁻¹` to prove `Φ τ x ∈ R.field` unconditionally,
   yielding canonical embeddings `P.E s →+* R.field` with `(· : ℂ) = Φ τ`.
2. **`scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_cyclic_lieLattice`:**
   Directly discharges `erh-23`'s exact finite-correction equation
   `2 * coordinateLatticeDegree w + (2 / [R.field : ℚ]) * log |Nm(det R.matrix)| = stageDiscrCorrection P s`
   from local cyclicity of `lieLattice M.group w` over `𝓞 TM.K` + marked-axis primitivity `h_eig`
   on `markedAxisLattice R.extendsModel R.matrix (lieLattice M.group w)`.
3. **`scaledReciprocity_hasAxisComparisons_of_perm` & `*_of_integral_degreeOne_perm`:**
   Applies Batch 6 finite-orbit telescoping directly to `R.reading` (`PolarizedReading.scaleRatio`),
   proving `R.HasAxisComparisons i (π i)` (including `|Nm(a i)| ^ 2 = q ^ [L : ℚ]`) automatically
   from `π`-orbit norm-constancy (or just integrality `a : P.Φ s → 𝓞 L` when `q = 1`).
4. **`eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_hostVariety_cyclicLie_and_perm`:**
   Ultimate dual-chart-free, `cube_fib`-free, `HasHeight`-free, `e_prod`-free, `faltingsHeight`-free,
   `stageDiscrCorrection`-free, norm-identity-free eventual-stage `ERH.HasOneSidedConjugateDatum`
   caller directly on `MarkedScaledReciprocity`. -/

section ScaledReciprocityHostEndpoint

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Matrix New New.Space New.Variety
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Unconditional membership `Φ τ x ∈ R.field` for ANY algebraic Lie chart `w` (`ZERO dual`!):**
conjugating `S.scaledTangent_action hw R.native` by `R.matrix⁻¹` identifies `Φ τ a` with the
`(τ, τ)`-entry of `R.matrix⁻¹ * (m a).map inc * R.matrix ∈ Matrix I I R.field`. -/
theorem scaledReciprocity_cmValues_mem
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w) (τ : P.Φ s) (x : P.E s) :
    Φ τ x ∈ R.field := by
  have hint (a : 𝓞 (P.E s)) : Φ τ (a : P.E s) ∈ R.field := by
    let inc := IntermediateField.inclusion R.extendsModel
    let M_F : Matrix (P.Φ s) (P.Φ s) R.field :=
      R.matrix⁻¹.val * (m a).map inc.toRingHom * R.matrix.val
    have hact := S.scaledTangent_action hw R.native a (Pi.single τ 1)
    have hL : (fun j : P.Φ s ↦ Φ j (a : P.E s) * (Pi.single τ (1 : ℂ) : P.Φ s → ℂ) j) =
        Pi.single τ (Φ τ (a : P.E s)) := by
      ext j; by_cases hj : j = τ <;> simp [hj]
    rw [hL] at hact
    have hmul := congrArg (R.matrix⁻¹.val.map R.field.val *ᵥ ·) hact
    have hBinv : R.matrix⁻¹.val.map R.field.val * R.matrix.val.map R.field.val = 1 := by
      rw [← Matrix.map_mul, show R.matrix⁻¹.val * R.matrix.val = 1 by simp,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [Matrix.mulVec_mulVec, hBinv, Matrix.one_mulVec] at hmul
    have hRHS :
        (R.matrix⁻¹.val.map R.field.val *ᵥ
            ((m a).map TM.K.val *ᵥ (R.matrix.val.map R.field.val *ᵥ Pi.single τ 1))) τ =
          R.field.val (M_F τ τ) := by
      have hm_eq : (m a).map TM.K.val = ((m a).map inc.toRingHom).map R.field.val := by
        ext i j; rfl
      rw [hm_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul]
      change (M_F.map R.field.val *ᵥ Pi.single τ 1) τ = _
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hτ := congrFun hmul τ
    simp only [Pi.single_eq_same] at hτ
    rw [hτ, hRHS]
    exact (M_F τ τ).property
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 (P.E s)) x
  rw [map_div₀]
  exact R.field.div_mem (hint a) (hint b)

/-- Canonical CM embeddings `P.E s →+* R.field` extracted unconditionally from any
`S.ScaledReciprocity w` (ZERO `dual`!). -/
def scaledReciprocity_cmEmbedding
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w) (τ : P.Φ s) : P.E s →+* R.field :=
  RingHom.codRestrict (Φ τ) R.field.toSubring (scaledReciprocity_cmValues_mem hw R τ)

/-- **Direct `(L1)+(L2)` discharge of `erh-23`'s exact finite-correction equation on `R : S.ScaledReciprocity w`:**
from ANY algebraic Lie chart `w` over `TM.K` (`hw`), local `𝓞 (P.E s)`-cyclicity of `lieLattice S.principal.group w`
over `𝓞 TM.K`, and marked-axis primitivity `h_eig` on `markedAxisLattice R.extendsModel R.matrix (lieLattice S.principal.group w)`,
proves `2 * coordinateLatticeDegree w + (2 / [R.field : ℚ]) * log |Nm(det R.matrix)| = stageDiscrCorrection P s`! -/
theorem scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_cyclic_lieLattice
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase TM.K) U w m)
    (R : S.ScaledReciprocity (TM := TM) w)
    (h_cyc_K : ∀ P_K : Ideal (𝓞 TM.K), P_K.IsMaximal →
      ∃ v ∈ New.Arakelov.lieLattice S.principal.group w,
        New.Arakelov.lieLattice S.principal.group w ≤
          Submodule.span (𝓞 TM.K) (Set.range fun a : 𝓞 (P.E s) ↦ (m a).mulVec v) ⊔
            P_K • New.Arakelov.lieLattice S.principal.group w)
    (h_eig : ∀ (τ : P.Φ s) (y : R.field),
      Pi.single τ y ∈ markedAxisLattice R.extendsModel R.matrix (New.Arakelov.lieLattice S.principal.group w) ↔
        y ∈ (algebraMap (𝓞 R.field) R.field).range) :
    2 * ERH.MarkedCotangent.coordinateLatticeDegree (A := S.principal.group) w +
      (2 / (Module.finrank ℚ R.field : ℝ)) * Real.log |(Algebra.norm ℚ R.matrix.val.det : ℝ)| =
      ERH.MarkedCotangent.stageDiscrCorrection P s := by
  let : ModuleObj (𝓞 (P.E s)) S.principal.group := S.action
  exact finiteCorrection_eq_stageDiscrCorrection_of_cyclic_lieLattice P s R.extendsModel
    (scaledReciprocity_cmEmbedding hw R) (fun _ _ ↦ rfl) powers.relativeDimension hw R.matrix
    (S.scaledTangent_action hw R.native) h_cyc_K h_eig

/-- **Direct finite-orbit telescoping on `R : S.ScaledReciprocity w` (arbitrary degree `q > 0`,
ZERO `|Nm(a)| ^ 2 = q ^ [L : ℚ]` hypothesis!):**
produces `R.HasAxisComparisons i (π i)` (and the automatic norm identity `|Nm(a i)| ^ 2 = q ^ [L : ℚ]`)
for every `i : P.Φ s` from `π`-orbit norm-constancy of the algebraic tangent eigenvalues `a`. -/
theorem scaledReciprocity_hasAxisComparisons_of_perm
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    {S : MarkedPrincipalCMStage P s TM.K}
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    (R : S.ScaledReciprocity (TM := TM) w)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {L : IntermediateField ℚ ℂ} [NumberField L] (le : R.field ≤ L)
    (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s))
    (q : ℕ) (hq : q ≠ 0) (a : P.Φ s → L) (ha : ∀ i, a i ≠ 0)
    (hnorm_orbit : ∀ i : P.Φ s,
      |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|)
    (geom : ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
      let ρ := emb.comp (IntermediateField.inclusion le)
      let ρ' := (r emb).comp (IntermediateField.inclusion le)
      let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
      ∃ f : (Over.pullback (New.Arakelov.complexBase η)).obj S.principal.group ⟶
          (Over.pullback (New.Arakelov.complexBase η')).obj S.principal.group,
        ∃ hadd : IsAdditive f,
          letI := hadd
          Pic.pull f.left (S.principal.line.pull
            ((Over.mapPullbackAdj (New.Arakelov.complexBase η')).counit.app S.principal.group).left).picClass =
            q • (S.principal.line.pull
              ((Over.mapPullbackAdj (New.Arakelov.complexBase η)).counit.app S.principal.group).left).picClass ∧
          (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i 1) =
            Pi.single (π i) (emb (a i))) (i₀ : P.Φ s) :
    R.HasAxisComparisons i₀ (π i₀) := by
  let inc := IntermediateField.inclusion le
  let μ (v : P.Φ s) (ρ : R.field →ₐ[ℚ] ℂ) : ℝ := Real.log (‖R.scale ρ v‖ ^ 2)
  have hsub (i : P.Φ s) :
      avgOverComplexEmbs R.field (μ (π i)) - avgOverComplexEmbs R.field (μ i) =
        Real.log q - 2 / (Module.finrank ℚ L : ℝ) * Real.log |(Algebra.norm ℚ (a i) : ℝ)| := by
    have hpt (emb : L →ₐ[ℚ] ℂ) :
        Real.log (‖emb (a i)‖ ^ 2) + μ (π i) ((r emb).comp inc) =
          Real.log q + μ i (emb.comp inc) := by
      obtain ⟨f, hadd, hpol, haxis⟩ := geom i emb
      have heqn := (R.reading (emb.comp inc)).scaleRatio (R.reading ((r emb).comp inc))
        powers f q hpol i (π i) (emb (a i)) haxis
      simpa only [μ,
        Real.log_mul (pow_ne_zero 2 (_root_.norm_ne_zero_iff.2 ((map_ne_zero emb).2 (ha i))))
          (pow_ne_zero 2 (_root_.norm_ne_zero_iff.2 (R.nonzero _ _))),
        Real.log_mul (Nat.cast_ne_zero.2 hq)
          (pow_ne_zero 2 (_root_.norm_ne_zero_iff.2 (R.nonzero _ _)))] using congrArg Real.log heqn
    have havg := congrArg (avgOverComplexEmbs L) (funext hpt)
    have hadd_l : avgOverComplexEmbs L (fun e ↦ Real.log (‖e (a i)‖ ^ 2) + μ (π i) ((r e).comp inc)) =
        avgOverComplexEmbs L (fun e ↦ Real.log (‖e (a i)‖ ^ 2)) +
          avgOverComplexEmbs L (fun e ↦ μ (π i) ((r e).comp inc)) :=
      New.avgOverComplexEmbs_add L (fun e ↦ Real.log (‖e (a i)‖ ^ 2)) (fun e ↦ μ (π i) ((r e).comp inc))
    have hadd_r : avgOverComplexEmbs L (fun e ↦ Real.log (q : ℝ) + μ i (e.comp inc)) =
        avgOverComplexEmbs L (fun _ ↦ Real.log (q : ℝ)) +
          avgOverComplexEmbs L (fun e ↦ μ i (e.comp inc)) :=
      New.avgOverComplexEmbs_add L (fun _ ↦ Real.log (q : ℝ)) (fun e ↦ μ i (e.comp inc))
    have hreindex : avgOverComplexEmbs L (fun e ↦ μ (π i) ((r e).comp inc)) =
        avgOverComplexEmbs L (fun e ↦ μ (π i) (e.comp inc)) :=
      congrArg (· / (Module.finrank ℚ L : ℝ)) (Equiv.sum_comp r (fun e ↦ μ (π i) (e.comp inc)))
    rw [hadd_l, hadd_r, New.avgOverComplexEmbs_const,
      hreindex, ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq (ha i),
      New.avgOverComplexEmbs_comap le (μ (π i)), New.avgOverComplexEmbs_comap le (μ i)] at havg
    linarith
  have hconst (i : P.Φ s) :
      avgOverComplexEmbs R.field (μ (π (π i))) - avgOverComplexEmbs R.field (μ (π i)) =
        avgOverComplexEmbs R.field (μ (π i)) - avgOverComplexEmbs R.field (μ i) := by
    rw [hsub (π i), hsub i, hnorm_orbit i]
  have heq := eq_apply_of_perm_const_diff π (fun v ↦ avgOverComplexEmbs R.field (μ v)) hconst i₀
  have h0 := hsub i₀
  rw [heq, sub_self] at h0
  have hfr : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hlog : 2 * Real.log |(Algebra.norm ℚ (a i₀) : ℝ)| =
      (Module.finrank ℚ L : ℝ) * Real.log q := by
    have h1 : 2 / (Module.finrank ℚ L : ℝ) * Real.log |(Algebra.norm ℚ (a i₀) : ℝ)| = Real.log q := by
      linarith
    have h2 := congrArg (· * (Module.finrank ℚ L : ℝ)) h1
    field_simp [hfr] at h2
    linarith
  have hna_pos : 0 < |(Algebra.norm ℚ (a i₀) : ℝ)| :=
    abs_pos.2 (Rat.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 (ha i₀)))
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hq)
  have hnorm : |(Algebra.norm ℚ (a i₀) : ℝ)| ^ 2 = (q : ℝ) ^ Module.finrank ℚ L :=
    Real.log_injOn_pos (pow_pos hna_pos 2) (pow_pos hq_pos _) (by
      rw [Real.log_pow, Real.log_pow]; simpa [Nat.cast_ofNat] using hlog)
  exact ⟨L, inferInstance, le, r, q, a i₀, hq, ha i₀, hnorm, geom i₀⟩

/-- **Ultimate dual-chart-free, `cube_fib`-free, `HasHeight`-free, `e_prod`-free, `faltingsHeight`-free,
`stageDiscrCorrection`-free, norm-identity-free eventual-stage `ERH.HasOneSidedConjugateDatum` caller
directly on `erh-23` `MarkedScaledReciprocity` (`8e043d532f5`) + `carbon-30` Wave 4 (`8dfceea0506`):**
takes ONLY:
* ONE stage-independent host abelian variety `A_F / Spec ℂ` matching `M_bot.A P.vacuumBottomCMType`,
* ANY algebraic Lie chart `w` over `TM.K` (`hw`, NO `dual`, NO `integ`, NO `diagonal`),
* local `𝓞 (P.E s)`-cyclicity `h_cyc_K` of `lieLattice M.group w` over `𝓞 TM.K` + marked-axis
  primitivity `h_eig` on `markedAxisLattice R.extendsModel R.matrix (lieLattice M.group w)`, AND
* transitive `π`-orbit-constant polarized comparisons on `R.reading` (NO `|Nm(a)|^2 = q^[L:ℚ]`!). -/
theorem eventually_hasOneSidedConjugateDatum_of_scaledReciprocity_hostVariety_cyclicLie_and_perm
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (New.Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    {A_F : Over (Spec (of ℂ))} [IsAbelianScheme A_F] [ModuleObj (𝓞 P.F) A_F]
    {κ : Type} [Finite κ] {N_F : LineBundle A_F.left κ}
    (hN_F : N_F.IsProjEmbedding A_F.hom) (hN_par : N_F.picClass.ParallelogramLaw)
    (u₀ : Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ)
    {p_0 : (Over.map (New.Arakelov.complexBase σ_bot)).obj A_F ⟶ M_bot.A P.vacuumBottomCMType}
    (hp_0 : @IsGroupBaseChange _ _ (New.Arakelov.complexBase σ_bot)
      (M_bot.A P.vacuumBottomCMType) _ ℤ _ New.instModuleObjInt A_F _ New.instModuleObjInt p_0)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (New.Arakelov.genericBase T.K) U w m),
          let R := S.scaledReciprocity (powers s) (hvac s) hw
          letI : NumberField R.field := R.numberField
          (∀ P_K : Ideal (𝓞 T.K), P_K.IsMaximal →
            ∃ v ∈ New.Arakelov.lieLattice M.group w,
              New.Arakelov.lieLattice M.group w ≤
                Submodule.span (𝓞 T.K) (Set.range fun a : 𝓞 (P.E s) ↦ (m a).mulVec v) ⊔
                  P_K • New.Arakelov.lieLattice M.group w) ∧
          (∀ (τ : P.Φ s) (y : R.field),
            Pi.single τ y ∈ markedAxisLattice R.extendsModel R.matrix (New.Arakelov.lieLattice M.group w) ↔
              y ∈ (algebraMap (𝓞 R.field) R.field).range) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (le : R.field ≤ L)
              (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s)) (q : ℕ) (a : P.Φ s → L),
              π i₀ = j ∧ q ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
              (∀ i, |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|) ∧
              ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
                let ρ := emb.comp (IntermediateField.inclusion le)
                let ρ' := (r emb).comp (IntermediateField.inclusion le)
                let η := (ρ.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
                let η' := (ρ'.comp (IntermediateField.inclusion R.extendsModel)).toRingHom
                ∃ f : (Over.pullback (New.Arakelov.complexBase η)).obj (D₀ s).group ⟶
                    (Over.pullback (New.Arakelov.complexBase η')).obj (D₀ s).group,
                  ∃ hadd : IsAdditive f,
                    letI := hadd
                    Pic.pull f.left ((D₀ s).line.pull
                      ((Over.mapPullbackAdj (New.Arakelov.complexBase η')).counit.app (D₀ s).group).left).picClass =
                      q • ((D₀ s).line.pull
                        ((Over.mapPullbackAdj (New.Arakelov.complexBase η)).counit.app (D₀ s).group).left).picClass ∧
                    (R.reading ρ).tangentMap (R.reading ρ') f (Pi.single i 1) =
                      Pi.single (π i) (emb (a i))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  let law : ∀ s : ℕ, (D₀ s).line.picClass.ParallelogramLaw := fun s ↦
    (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
  have atStage (s : ℕ) : ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
      (μ : (F →ₐ[ℚ] ℂ) → P.Φ s → ℝ), s₁ ≤ s →
      (∀ i, avgOverComplexEmbs F (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper F μ := by
    by_cases hs : s₁ ≤ s
    · obtain ⟨action, cm, U, w, m, hw, h_cyc_K, h_eig, i₀, rows⟩ := h_geom s hs
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨D₀ s, action, law s, u s, lat s, cm, (powers s).signedDivisor (lat s) (law s)⟩
      let R := S.scaledReciprocity (powers s) (hvac s) hw
      let : NumberField R.field := R.numberField
      let μ (η : R.field →ₐ[ℚ] ℂ) i := Real.log (‖R.scale η i‖ ^ 2)
      have hcorr := scaledReciprocity_finiteCorrection_eq_stageDiscrCorrection_of_cyclic_lieLattice
        (powers s) hw R h_cyc_K h_eig
      have hstage := faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_hostVariety
        M_bot hN_F hN_par u₀ hu₀_smul hu₀_L σ_bot hp_0 S (powers s)
      have hdet := R.detHeight (powers s) hw
      have hcombined : ∑ i, avgOverComplexEmbs R.field (fun η ↦ μ η i) =
          2 * (Module.finrank P.F (P.E s) : ℝ) * M_bot.height P.vacuumBottomCMType +
            ERH.MarkedCotangent.stageDiscrCorrection P s := by
        refine hdet.trans ((add_assoc _ _ _).trans ?_)
        exact (congrArg₂ (· + ·) (congrArg (2 * ·) hstage) hcorr).trans (by ring)
      have hcomp (j : P.Φ s) : R.HasAxisComparisons i₀ j := by
        obtain ⟨L, _, le, r, π, q, a, hπj, hq, ha, hnorm_orb, hgeom⟩ := rows j
        simpa [hπj] using scaledReciprocity_hasAxisComparisons_of_perm R (powers s) le r π q hq
          a ha hnorm_orb hgeom i₀
      refine ⟨R.field, R.numberField, μ, fun _ ↦ ⟨fun i ↦ ?_, R.raw⟩⟩
      exact ERH.MarkedCotangent.avgOverComplexEmbs_eq_neg_log_bigOmega_of_faltingsHeight_detHeight
        P s M_bot hAvg μ
        (fun a b ↦ (R.equal_average (powers s) (hcomp a)).trans
          (R.equal_average (powers s) (hcomp b)).symm)
        hcombined i
    · exact ⟨(TM s).K, inferInstance, 0, fun h ↦ (hs h).elim⟩
  choose F hNF μ hμ using atStage
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM) F μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

end ScaledReciprocityHostEndpoint

/-! ## §13. Unconditional `h_cyc`-Free & `HasSeparatingRowsAt`-Free Index Discharge (`IntegralCMStageCyclicLie`)

Upgrades any `MarkedPrincipalCMStage` equipped with `HasMarkedThetaPowers` unconditionally to an
`IntegralCMStage` via `PrincipalThetaModel.integralCubeLaw_of_markedThetaPowers`, and discharges
`2 * log [Lie : 𝓞_K^{Φ_s}] / [K : ℚ] = stageDiscrCorrection P s` directly via
`IntegralCMStage.h_idx_lieLattice` from `h_eig` ALONE (ZERO `h_cyc`, ZERO `HasSeparatingRowsAt`,
ZERO `hL1`, ZERO `integ`). -/

section IntegralStageIndexEndpoint

open CategoryTheory AlgebraicGeometry CommRingCat NumberField Matrix New New.Space New.Variety
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Unconditional `h_cyc`-free, `HasSeparatingRowsAt`-free index identity on `MarkedPrincipalCMStage`:**
upgrades `S : MarkedPrincipalCMStage P s TM.K` + `powers : HasMarkedThetaPowers` unconditionally to
`IntegralCMStage P s TM.K` via `PrincipalThetaModel.integralCubeLaw_of_markedThetaPowers`, then
discharges `2 * log [Lie : 𝓞_K^{Φ_s}] / [K : ℚ] = stageDiscrCorrection P s` via
`IntegralCMStage.h_idx_lieLattice` from `h_eig` ALONE! -/
theorem markedPrincipalCMStage_h_idx_of_markedThetaPowers
    {P : Parameters k} {s : ℕ} {TM : ERH.ThetaModel P s}
    (S : MarkedPrincipalCMStage P s TM.K)
    (powers : HasMarkedThetaPowers (E := P.E s) S.principal S.uniformisation)
    {U : S.principal.group.left.Opens} {w : P.Φ s → Γ(S.principal.group.left, U)}
    {m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of TM.K)}
    (hw : letI := S.action; IsLieChart S.principal.group (New.Arakelov.genericBase TM.K) U w m)
    (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
      (fun p ↦ TM.s_upper p.1 * x p.1) = x)
    (h_eig : ∀ (τ : P.Φ s) (y : TM.K),
      Pi.single τ y ∈ New.Arakelov.lieLattice S.principal.group w ↔
        y ∈ (algebraMap (𝓞 TM.K) TM.K).range) :
    2 * Real.log ((Submodule.span (𝓞 TM.K) (Set.range fun τ : P.Φ s ↦
      (Pi.single τ 1 : P.Φ s → TM.K))).toAddSubgroup.relIndex
        (New.Arakelov.lieLattice S.principal.group w).toAddSubgroup : ℝ) /
      (Module.finrank ℚ TM.K : ℝ) = ERH.MarkedCotangent.stageDiscrCorrection P s := by
  let M_int : IntegralCMStage P s TM.K :=
    ⟨S, S.principal.integralCubeLaw_of_markedThetaPowers P s S.uniformisation S.lattice powers⟩
  exact M_int.h_idx_lieLattice (S.cmEmbedding hw dual) (fun _ _ ↦ rfl) hw
    (S.cmEmbedding_matrix_eq hw dual) h_eig

/-- **Unconditional `h_cyc`-free, `HasSeparatingRowsAt`-free, `law`-free, `e_prod`-free,
norm-identity-free dual-chart eventual-stage `ERH.HasOneSidedConjugateDatum` caller:**
consumes ONLY `(TM, D₀, u, lat, powers, hvac)`, `(M_bot, hAvg)`, ONE stage-independent host
abelian variety `A_F / Spec ℂ` matching `M_bot.A Φ_vac`, and at each stage `s ≥ s₁`:
`(action, cm)`, dual primitive chart `(w, hw, dual, h_eig)`, and transitive `π`-orbit-constant
polarized comparisons! -/
theorem eventually_hasOneSidedConjugateDatum_of_hostVariety_dualChart_and_perm
    (P : Parameters k)
    (TM : ∀ s : ℕ, ERH.ThetaModel P s)
    (D₀ : ∀ s : ℕ, PrincipalThetaModel (TM s).K)
    (u : ∀ s : ℕ, Uniformisation
      ((Over.pullback (New.Arakelov.complexBase (TM s).K.val.toRingHom)).obj (D₀ s).group)
      (P.Φ s × Unit → ℂ))
    (lat : ∀ s : ℕ, (u s).lattice = realLattice (P.E s) Unit)
    (powers : ∀ s : ℕ, HasMarkedThetaPowers (E := P.E s) (D₀ s) (u s))
    (hvac : ∀ s : ℕ,
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      (signedChartsOfMarkedUniformisation (P := P) (n := s) (σ := (TM s).K.val.toRingHom)
        (M := (D₀ s).model law) (u s) (lat s) (D₀ s).isSection
        ((powers s).signedDivisor (lat s) law)).sectionFunction (D₀ s).section =
      (TM s).F_vac)
    (M_bot : ERH.BottomCMModelFamily P)
    (hAvg : ERH.YuanZhangAveraged P M_bot.height)
    {A_F : Over (Spec (of ℂ))} [IsAbelianScheme A_F] [ModuleObj (𝓞 P.F) A_F]
    {κ : Type} [Finite κ] {N_F : LineBundle A_F.left κ}
    (hN_F : N_F.IsProjEmbedding A_F.hom) (hN_par : N_F.picClass.ParallelogramLaw)
    (u₀ : Uniformisation A_F (P.vacuumBottomCMType.1 → ℂ))
    (hu₀_smul : ∀ (d : 𝓞 P.F) (z : P.vacuumBottomCMType.1 → ℂ),
      u₀.expMap (fun σ ↦ σ.val (d : P.F) * z σ) = d • u₀.expMap z)
    (hu₀_L : ∀ z, z ∈ u₀.lattice ↔
      ∃ γ : 𝓞 P.F, (fun σ : P.vacuumBottomCMType.1 ↦ σ.val (γ : P.F)) = z)
    (σ_bot : M_bot.K P.vacuumBottomCMType →+* ℂ)
    {p_0 : (Over.map (New.Arakelov.complexBase σ_bot)).obj A_F ⟶ M_bot.A P.vacuumBottomCMType}
    (hp_0 : @IsGroupBaseChange _ _ (New.Arakelov.complexBase σ_bot)
      (M_bot.A P.vacuumBottomCMType) _ ℤ _ New.instModuleObjInt A_F _ New.instModuleObjInt p_0)
    {s₁ : ℕ}
    (h_geom : ∀ s : ℕ, s₁ ≤ s →
      let T := TM s
      let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      let M := (D₀ s).model law
      let div := (powers s).signedDivisor (lat s) law
      ∃ (action : ModuleObj (𝓞 (P.E s)) (D₀ s).group)
        (cm : letI : ModuleObj (𝓞 (P.E s)) M.group := action
          ∀ (a : 𝓞 (P.E s)) z, markedExpMap (M := M) (u s) (cmActionFock (P.E s) Unit a z) =
            a • markedExpMap (M := M) (u s) z),
        let S : MarkedPrincipalCMStage P s T.K := ⟨D₀ s, action, law, u s, lat s, cm, div⟩
        ∃ (U : M.X.Opens) (w : P.Φ s → Γ(M.X, U))
          (m : 𝓞 (P.E s) → Matrix (P.Φ s) (P.Φ s) (of T.K))
          (hw : letI := action; IsLieChart (D₀ s).group (New.Arakelov.genericBase T.K) U w m)
          (dual : ∀ x : P.Φ s → ℂ, S.geometricChart.chart.coordinateDeriv w
            (fun p ↦ T.s_upper p.1 * x p.1) = x),
          (∀ (τ : P.Φ s) (y : T.K),
            Pi.single τ y ∈ New.Arakelov.lieLattice M.group w ↔
              y ∈ (algebraMap (𝓞 T.K) T.K).range) ∧
          ∃ i₀ : P.Φ s, ∀ j : P.Φ s,
            ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (inc : T.K ≤ L)
              (r : Equiv.Perm (L →ₐ[ℚ] ℂ)) (π : Equiv.Perm (P.Φ s)) (q : ℕ) (a : P.Φ s → L),
              π i₀ = j ∧ q ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
              (∀ i, |(Algebra.norm ℚ (a (π i)) : ℝ)| = |(Algebra.norm ℚ (a i) : ℝ)|) ∧
              ∀ (i : P.Φ s) (emb : L →ₐ[ℚ] ℂ),
                let η := (emb.comp (IntermediateField.inclusion inc)).toRingHom
                let η' := ((r emb).comp (IntermediateField.inclusion inc)).toRingHom
                ∃ f : (Over.pullback (New.Arakelov.complexBase η)).obj M.group ⟶
                    (Over.pullback (New.Arakelov.complexBase η')).obj M.group,
                  IsAdditive f ∧
                  Pic.pull f.left ((D₀ s).line.pull
                    ((Over.mapPullbackAdj (New.Arakelov.complexBase η')).counit.app M.group).left).picClass =
                    q • ((D₀ s).line.pull
                      ((Over.mapPullbackAdj (New.Arakelov.complexBase η)).counit.app M.group).left).picClass ∧
                  (S.reciprocityPeriods (powers s) hw dual η).val.homTangent η' f (Pi.single i 1) =
                    Pi.single (π i) (emb (a i))) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ERH.HasOneSidedConjugateDatum P s (TM s).s_upper := by
  have atStage (s : ℕ) : ∃ μ : ((TM s).K →ₐ[ℚ] ℂ) → P.Φ s → ℝ, s₁ ≤ s →
      (∀ i, avgOverComplexEmbs (TM s).K (fun η ↦ μ η i) = -Real.log (P.bigOmega s)) ∧
      ERH.IntrinsicWeil.RawOneSidedCMThetaConjugation P s (TM s).s_upper (TM s).K μ := by
    by_cases hs : s₁ ≤ s
    · let law := (D₀ s).parallelogramLaw_of_markedThetaPowers P s (u s) (lat s) (powers s)
      obtain ⟨action, cm, U, w, m, hw, dual, h_eig, i₀, rows⟩ := h_geom s hs
      let S : MarkedPrincipalCMStage P s (TM s).K :=
        ⟨D₀ s, action, law, u s, lat s, cm, (powers s).signedDivisor (lat s) law⟩
      have h_integ : ∀ i : P.Φ s, (Pi.single i 1 : P.Φ s → (TM s).K) ∈
          New.Arakelov.lieLattice (D₀ s).group w :=
        fun i ↦ (h_eig i 1).2 ⟨1, map_one _⟩
      have h_idx := markedPrincipalCMStage_h_idx_of_markedThetaPowers S (powers s) hw dual h_eig
      have h_stage := faltingsHeight_eq_finrank_mul_of_markedPrincipalCMStage_and_hostVariety
        M_bot hN_F hN_par u₀ hu₀_smul hu₀_L σ_bot hp_0 S (powers s)
      obtain ⟨μ, hμ, hraw⟩ := atStage_of_markedPrincipalCMStage_perm (D₀ s) law (u s) (lat s)
        (powers s) (hvac s) M_bot hAvg action cm hw dual h_integ h_idx h_stage i₀ rows
      exact ⟨μ, fun _ ↦ ⟨hμ, hraw⟩⟩
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose μ hμ using atStage
  exact ERH.FirstMapVacuumBound.eventually_hasOneSidedConjugateDatum_of_rawShimura
    (ERH.ThetaModel.sourceProfile TM)
    (fun s ↦ (TM s).K) μ (fun s hs ↦ (hμ s hs).1) (fun s hs ↦ (hμ s hs).2)

end IntegralStageIndexEndpoint

end ERH.TateReciprocity

end
