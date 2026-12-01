import New.Congruences.BrumerStark.HilbertCuspIntegralCompletion
import New.Congruences.BrumerStark.HilbertCuspFiniteFrames
import New.Congruences.BrumerStark.HilbertLocalizedCuspDecay
import New.Congruences.BrumerStark.HilbertCuspShortRow

/-! # A uniform lower cusp height at compact finite frames -/

noncomputable section
open New NumberField InfinitePlace Matrix UpperHalfPlane New.BrumerStark
open scoped Classical Pointwise

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "G" => GL (Fin 2) (𝔸f F)
local notation "Gℝ" => GL (Fin 2) ℝ
local notation "rat" => GeneralLinearGroup.map (n := Fin 2) (algebraMap F (𝔸f F))

private theorem integral_product_ge_one {b : 𝓞 F} (hb : b ≠ 0) :
    1 ≤ ∏ v : V, |realEmb F v (b : F)| := by
  have hp : (∏ v : V, |realEmb F v (b : F)|) = ((|Algebra.norm ℚ (b : F)| : ℚ) : ℝ) := by
    rw [← prod_eq_abs_norm]
    refine Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun v ↦ IsTotallyReal.isReal v) _ _ fun i ↦ ?_
    change |realEmb F i (b : F)| = i.val (b : F) ^ i.val.mult
    rw [mult_isReal i, pow_one, ← norm_embedding_of_isReal i.2]
    rfl
  rw [hp, ← Algebra.coe_norm_int, ← Int.cast_abs]
  have hn : Algebra.norm ℤ b ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb
  exact_mod_cast (Int.one_le_abs hn)

private def halfPlanePoint (x : Gℝ) := num x Complex.I / denom x Complex.I

private theorem translated_height (g x : Gℝ) :
    |(halfPlanePoint (g * x)).im| = |g.det.val| * |(halfPlanePoint x).im| / ‖denom g (halfPlanePoint x)‖ ^ 2 := by
  unfold halfPlanePoint
  rw [moebius_im (g*x), moebius_im x, Complex.I_im, mul_one, mul_one,
    denom_cocycle g x (show Complex.I.im ≠ 0 by simp), map_mul, map_mul, Units.val_mul,
    abs_div, abs_div, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _),
    abs_mul, abs_of_nonneg (Complex.normSq_nonneg _), abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq]
  ring

private theorem short_row_signed :
    ∃ C : ℝ, 0 < C ∧ ∀ z : V → ℂ, (∀ v, (z v).im ≠ 0) →
      ∃ a : Fin 2 → 𝓞 F, a ≠ 0 ∧
        ∀ v, ‖(realEmb F v (a 0 : F) : ℂ) * z v + (realEmb F v (a 1 : F) : ℂ)‖^2 ≤ C * |(z v).im| := by
  obtain ⟨C,hC,h⟩ := hilbert_exists_short_integral_row F
  refine ⟨C,hC,fun z hz ↦ ?_⟩
  let w (v : V) : ℂ := ⟨(z v).re, |(z v).im|⟩
  obtain ⟨a,ha,H⟩ := h w (fun v ↦ abs_pos.mpr (hz v))
  refine ⟨a,ha,fun v ↦ ?_⟩
  have eq (c d : ℝ) : ‖(c : ℂ) * z v + d‖^2 = ‖(c : ℂ) * w v + d‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.re_ofReal_mul,
      Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.ofReal_re, add_zero, w]
    rw [mul_mul_mul_comm c _ c _, mul_mul_mul_comm c |(z v).im| c _, abs_mul_abs_self]
  exact (eq _ _).le.trans (H v)

/-- Each real frame can be reduced by a rational matrix whose finite part
lies in one compact set and whose translated product height is bounded below.
The construction has fixed positive determinant independent of the cusp. -/
theorem hilbert_exists_cusp_reduction :
    ∃ (m : ℕ) (c : ℝ) (S : Set G), 0 < m ∧ 0 < c ∧ IsCompact S ∧ ∀ x : V → Gℝ,
      ∃ γ : GL (Fin 2) F, γ.det.val = m ∧ rat γ ∈ S ∧ c ≤ hilbertCuspHeight (hilbertRealTranslate γ x) := by
  obtain ⟨C,hC,hshort⟩ := short_row_signed (F := F)
  obtain ⟨m,hm,hcomplete⟩ := hilbert_integral_row_completion F
  obtain ⟨S,hS,hfinite⟩ := hilbert_integral_frames_compact F m hm
  let D : ℝ := m * C
  have hD : 0 < D := mul_pos (Nat.cast_pos.mpr hm) hC
  refine ⟨m,(D ^ Fintype.card V)⁻¹,S,hm,inv_pos.mpr (pow_pos hD _),hS,fun x ↦ ?_⟩
  let z (v : V) := halfPlanePoint (x v)
  have hz (v : V) : (z v).im ≠ 0 := by
    change (num (x v) Complex.I / denom (x v) Complex.I).im ≠ 0
    rw [moebius_im, Complex.I_im, mul_one]
    exact div_ne_zero (x v).det.ne_zero (normSq_denom_ne_zero _ (by simp))
  obtain ⟨a,ha,hrow⟩ := hshort z hz
  obtain ⟨b,A,hb,hd,hbottom⟩ := hcomplete a ha
  let A' := A.map (algebraMap (𝓞 F) F)
  have hdet : A'.det = (m : F) := by rw [show A'.det = _ from (RingHom.map_det _ A).symm, hd, map_natCast]
  let γ := GeneralLinearGroup.mkOfDetNeZero A' (hdet ▸ Nat.cast_ne_zero.mpr hm.ne')
  have he : γ.val.det = (m : F) := hdet
  refine ⟨γ,he,hfinite _ (fun i j ↦ algebraMap_mem_Ô.mpr (A i j).isIntegral_coe) ?_,?_⟩
  · change (γ.val.map (algebraMap F (𝔸f F))).det = _
    exact ((RingHom.map_det _ _).symm.trans ((congrArg _ he).trans (map_natCast _ _)))
  let g (v : V) := GeneralLinearGroup.map (realEmb F v) γ
  let y (v : V) := |(halfPlanePoint (g v * x v)).im|
  have lower (v : V) : |realEmb F v (b : F)| ^ 2 ≤ D * y v := by
    let σ := realEmb F v
    let σ' := σ.comp (algebraMap (𝓞 F) F)
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hentry (i : Fin 2) : σ (b : F) * (g v).val 1 i = (m : ℝ) * σ (a i : F) := by
      change σ' b * σ' (A 1 i) = (m : ℝ) * σ' (a i)
      simpa only [map_mul, map_natCast] using congrArg σ' (hbottom i)
    have hd' : (g v).det.val = (m : ℝ) := by
      change (γ.val.map σ).det = _
      exact ((RingHom.map_det _ _).symm.trans ((congrArg _ he).trans (map_natCast _ _)))
    have hscale : (σ (b : F) : ℂ) * denom (g v) (z v) =
        (m : ℂ) * ((σ (a 0 : F) : ℂ) * z v + σ (a 1 : F)) := by
      rw [denom, mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hentry, hentry]
      push_cast
      ring
    have hnorm := congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) hscale
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast] at hnorm
    change |σ (b : F)| ^ 2 ≤ D * |(halfPlanePoint (g v * x v)).im|
    rw [translated_height, hd', abs_of_pos hm', ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos
      (norm_pos_iff.mpr (denom_ne_zero_of_im (g v) (hz v))))]
    rw [hnorm]
    change (m : ℝ)^2 * _ ≤ ((m : ℝ) * C) * ((m : ℝ) * |(z v).im|)
    calc
      _ ≤ (m : ℝ)^2 * (C * |(z v).im|) := mul_le_mul_of_nonneg_left (hrow v) (sq_nonneg _)
      _ = _ := by ring
  have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset V))
    (fun v _ ↦ sq_nonneg |realEmb F v (b : F)|) (fun v _ ↦ lower v)
  rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hprod
  change (D ^ Fintype.card V)⁻¹ ≤ ∏ v, y v
  apply (inv_le_iff_one_le_mul₀' (pow_pos hD _)).mpr
  exact (one_le_pow₀ (integral_product_ge_one hb)).trans hprod

end ERH.DKRibet
