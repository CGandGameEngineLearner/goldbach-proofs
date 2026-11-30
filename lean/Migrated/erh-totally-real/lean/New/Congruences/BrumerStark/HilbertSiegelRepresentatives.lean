import New.Congruences.BrumerStark.HilbertCuspRepresentatives

/-! # A Siegel set for GL₂ over a totally real field

Square units balance the heights and integral translations reduce the horizontal
coordinates. Both operations keep the finite change of frame in the integral
maximal compact group.
-/

noncomputable section
open New NumberField Matrix New.BrumerStark UpperHalfPlane Set
open scoped Classical Pointwise nonZeroDivisors

namespace ERH.DKRibet

variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "G" => GL (Fin 2) (𝔸f F)
local notation "Gℝ" => GL (Fin 2) ℝ
local notation "rat" => GeneralLinearGroup.map (n := Fin 2) (algebraMap F (𝔸f F))
local notation "upper" => GeneralLinearGroup.upperRightHom

/-- The ordinary fractional linear image of i, on either sign component. -/
def hilbertFramePoint (g : Gℝ) := num g Complex.I / denom g Complex.I

private theorem horizontal_box :
    ∃ B : Set (V → ℝ), IsCompact B ∧ ∀ x : V → ℝ, ∃ a : 𝓞 F,
      (fun v ↦ x v - realEmb F v (a : F)) ∈ B := by
  let J := (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  let e := idealPeriodCoordinates F J
  let B := Icc (0 : Module.Free.ChooseBasisIndex ℤ J → ℝ) 1
  refine ⟨e '' B, isCompact_Icc.image e.continuous, fun x ↦ ?_⟩
  let t := e.symm x
  let n i := ⌊t i⌋
  obtain ⟨a,ha,he⟩ := idealPeriodCoordinates_integral F J n
  obtain ⟨r,hr⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ha
  refine ⟨r, (fun i ↦ Int.fract (t i)), ⟨fun i ↦ Int.fract_nonneg _,fun i ↦ (Int.fract_lt_one _).le⟩, ?_⟩
  change e (t - fun i ↦ (n i : ℝ)) = _
  rw [map_sub, show e t = x from e.apply_symm_apply _, show e (fun i ↦ (n i : ℝ)) = _ from he, ← hr]
  rfl

private theorem balance_above {c : ℝ} (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ y : V → ℝ, (∀ v, 0 < y v) → c ≤ ∏ v, y v →
      ∃ u : (𝓞 F)ˣ, ∀ v, b ≤ (realEmb F v (u : F))^2 * y v := by
  obtain ⟨T,_,H⟩ := hilbert_exists_balancing_unit F
  let A := max 1 (T/c)
  have hA : 1 ≤ A := le_max_left _ _
  have hpos := zero_lt_one.trans_le hA
  have hp : A ≤ A ^ Fintype.card V := le_self_pow₀ hA Fintype.card_ne_zero
  refine ⟨2/A, div_pos zero_lt_two hpos, fun y hy hY ↦ ?_⟩
  have ht : T ≤ A * c := (div_le_iff₀ hc).mp (le_max_right _ _)
  have hgt : T ≤ ∏ v, A * y v := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    exact ht.trans (mul_le_mul hp hY hc.le (pow_nonneg hpos.le _))
  obtain ⟨u,hu,-⟩ := H _ (fun v ↦ mul_pos hpos (hy v)) hgt
  refine ⟨u, fun v ↦ (div_le_iff₀ hpos).mpr ?_⟩
  simpa only [mul_left_comm, mul_comm, mul_assoc] using hu v

omit [IsTotallyReal F] in
private theorem affine_translate (u : (𝓞 F)ˣ) (r : 𝓞 F) (x : V → Gℝ) :
    ∃ δ : GL (Fin 2) F, rat δ ∈ intGL (Fin 2) (Ô F) ∧ ∀ v,
      hilbertFramePoint (hilbertRealTranslate δ x v) =
        ((realEmb F v (u : F) ^ 2 : ℝ) : ℂ) * hilbertFramePoint (x v) - (realEmb F v (r : F) : ℂ) := by
  let U := Units.map (algebraMap (𝓞 F) F).toMonoidHom (u^2)
  let δ := upper (-(r : F)) * diagGL (![U,1] : Fin 2 → Fˣ)
  let W := Units.map (algebraMap (𝓞 F) (Ô F)).toMonoidHom (u^2)
  refine ⟨δ, ⟨upper (-(algebraMap (𝓞 F) (Ô F) r)) * diagGL ![W,1], ?_⟩, fun v ↦ ?_⟩
  · apply Units.ext
    ext1 i j
    fin_cases i <;> fin_cases j <;> simp [δ,U,W,Matrix.mul_apply,Fin.sum_univ_two]
  · let X := hilbertRealTranslate δ x v
    let f := realEmb F v
    have hmat : (GeneralLinearGroup.map f δ).val = !![f (u : F)^2,-f (r : F);0,1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [δ,U, ← RingOfIntegers.coe_eq_algebraMap,Matrix.mul_apply, Fin.sum_univ_two]
    have he : X.val = !![f (u : F)^2,-f (r : F);0,1] * (x v).val := congrArg (· * (x v).val) hmat
    have hden : denom X Complex.I = denom (x v) Complex.I := by simp [denom, he, Matrix.mul_apply, Fin.sum_univ_two]
    change num X Complex.I / denom X Complex.I = (f (u : F)^2 : ℝ) * hilbertFramePoint (x v) - (f (r : F) : ℂ)
    rw [hden, div_eq_iff (denom_ne_zero_of_im _ (by simp)), sub_mul, hilbertFramePoint, mul_assoc,
      div_mul_cancel₀ _ (denom_ne_zero_of_im _ (by simp))]
    simp [num,denom,he,Matrix.mul_apply,Fin.sum_univ_two]
    ring

/-- A single Siegel set meets every rational orbit, for every determinant
component and ideal class. Each imaginary coordinate is uniformly positive. -/
theorem hilbert_exists_siegel_representatives :
    ∃ (b : ℝ) (B : Set (V → ℝ)) (S : Set G), 0 < b ∧ IsCompact B ∧ IsCompact S ∧
      ∀ (x : V → Gℝ) (g : G), ∃ γ : GL (Fin 2) F, rat γ * g ∈ S ∧
        (fun v ↦ (hilbertFramePoint (hilbertRealTranslate γ x v)).re) ∈ B ∧
        ∀ v, b ≤ (hilbertFramePoint (hilbertRealTranslate γ x v)).im := by
  obtain ⟨c,Q,hc,hQ,red⟩ := hilbert_adelic_cusp_representatives F
  obtain ⟨B,hB,hor⟩ := horizontal_box F
  obtain ⟨b,hb,bal⟩ := balance_above F hc
  refine ⟨b,B,(intGL (Fin 2) (Ô F) : Set G) * Q,hb,hB,(isCompact_intGL isCompact_Ô).mul hQ,fun x g ↦ ?_⟩
  obtain ⟨α,hg,hpos,hcusp⟩ := red x g
  let X := hilbertRealTranslate α x
  let z (v : V) := hilbertFramePoint (X v)
  have hz (v : V) : 0 < (z v).im := by
    change 0 < (num (X v) Complex.I / denom (X v) Complex.I).im
    rw [moebius_im, Complex.I_im, mul_one]
    exact div_pos (hpos v) (normSq_denom_pos _ (by simp))
  have hl : c ≤ ∏ v, (z v).im := by
    change c ≤ ∏ v, |(z v).im| at hcusp
    simpa only [abs_of_pos (hz _)] using hcusp
  obtain ⟨u,hu⟩ := bal _ hz hl
  obtain ⟨r,hr⟩ := hor (fun v ↦ (realEmb F v (u : F))^2 * (z v).re)
  obtain ⟨δ,hδ,he⟩ := affine_translate F u r X
  have eq : hilbertRealTranslate (δ*α) x = hilbertRealTranslate δ X := by
    funext v
    simp [hilbertRealTranslate,X,mul_assoc]
  refine ⟨δ*α, ?_, ?_, ?_⟩
  · simpa only [map_mul,mul_assoc] using Set.mul_mem_mul hδ hg
  · simpa only [eq,he,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re] using! hr
  · intro v
    rw [eq,he,Complex.sub_im,Complex.im_ofReal_mul,Complex.ofReal_im,sub_zero]
    exact hu v

end ERH.DKRibet
