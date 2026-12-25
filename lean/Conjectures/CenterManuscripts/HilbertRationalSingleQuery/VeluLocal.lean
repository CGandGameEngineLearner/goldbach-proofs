import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluDefs
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluPoly
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.NormNum

open Polynomial Finset

namespace VeluStrip

section LocalPoleFree

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- Explicit formal power-series square root coefficients for `1 + c₁ T + c₂ T^2 + c₃ T^3`. -/
private noncomputable def sqrtCoeffs (c₁ c₂ c₃ : K) (n : ℕ) : K :=
  match n with
  | 0 => 1
  | m + 1 =>
    let cn := match m + 1 with | 1 => c₁ | 2 => c₂ | 3 => c₃ | _ => 0
    (cn - (Finset.Ico 1 (m + 1)).attach.sum (fun ⟨i, hi⟩ =>
      have : i < m + 1 := (Finset.mem_Ico.mp hi).2
      have : m + 1 - i < m + 1 := by have := (Finset.mem_Ico.mp hi).1; omega
      sqrtCoeffs c₁ c₂ c₃ i * sqrtCoeffs c₁ c₂ c₃ (m + 1 - i))) / 2
termination_by n

omit [DecidableEq K] in
private lemma exists_sqrt_cubic_ps {x₀ y₀ A B : K} (heq : shortEq A B x₀ y₀) (hy : y₀ ≠ 0) :
    ∃ a : PowerSeries K, PowerSeries.constantCoeff a = y₀ ∧
      a ^ 2 = (PowerSeries.C x₀ + PowerSeries.X) ^ 3 +
        PowerSeries.C A * (PowerSeries.C x₀ + PowerSeries.X) + PowerSeries.C B := by
  let c₁ := (3 * x₀ ^ 2 + A) / y₀ ^ 2
  let c₂ := 3 * x₀ / y₀ ^ 2
  let c₃ := (1 : K) / y₀ ^ 2
  let b : PowerSeries K := PowerSeries.mk (sqrtCoeffs c₁ c₂ c₃)
  have hb0 : sqrtCoeffs c₁ c₂ c₃ 0 = 1 := by unfold sqrtCoeffs; rfl
  have hbsq : b ^ 2 = 1 + PowerSeries.C c₁ * PowerSeries.X +
      PowerSeries.C c₂ * PowerSeries.X ^ 2 + PowerSeries.C c₃ * PowerSeries.X ^ 3 := by
    ext n; rw [sq, PowerSeries.coeff_mul]
    have hrhs : (PowerSeries.coeff n) (1 + PowerSeries.C c₁ * PowerSeries.X +
        PowerSeries.C c₂ * PowerSeries.X ^ 2 + PowerSeries.C c₃ * PowerSeries.X ^ 3) =
        match n with | 0 => 1 | 1 => c₁ | 2 => c₂ | 3 => c₃ | _ => 0 := by
      rcases n with _ | _ | _ | _ | n <;> simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul]
    rw [hrhs]
    cases n with
    | zero => simp [b, hb0]
    | succ m =>
      have hsplit : (Finset.antidiagonal (m + 1)).sum (fun p =>
            PowerSeries.coeff p.1 b * PowerSeries.coeff p.2 b) =
          2 * sqrtCoeffs c₁ c₂ c₃ (m + 1) +
            (Finset.Ico 1 (m + 1)).sum (fun i =>
              sqrtCoeffs c₁ c₂ c₃ i * sqrtCoeffs c₁ c₂ c₃ (m + 1 - i)) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i b * PowerSeries.coeff j b)]
        simp only [b, PowerSeries.coeff_mk]
        rw [Finset.sum_range_succ, Nat.sub_self, hb0, mul_one,
          Finset.sum_range_succ', Nat.sub_zero, hb0, one_mul]
        have hico : (Finset.range m).sum (fun k =>
              sqrtCoeffs c₁ c₂ c₃ (k + 1) * sqrtCoeffs c₁ c₂ c₃ (m + 1 - (k + 1))) =
            (Finset.Ico 1 (m + 1)).sum (fun i =>
              sqrtCoeffs c₁ c₂ c₃ i * sqrtCoeffs c₁ c₂ c₃ (m + 1 - i)) :=
          Finset.sum_bij (fun k _ => k + 1)
            (fun k hk => Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
            (fun _ _ _ _ h => by omega)
            (fun i hi => ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega),
              by have := Finset.mem_Ico.mp hi; omega⟩)
            (fun _ _ => rfl)
        rw [hico]; ring
      rw [hsplit]
      have hdef : sqrtCoeffs c₁ c₂ c₃ (m + 1) =
          ((match m + 1 with | 1 => c₁ | 2 => c₂ | 3 => c₃ | _ => 0) -
            (Finset.Ico 1 (m + 1)).sum (fun i =>
              sqrtCoeffs c₁ c₂ c₃ i * sqrtCoeffs c₁ c₂ c₃ (m + 1 - i))) / 2 := by
        conv_lhs => unfold sqrtCoeffs
        dsimp only
        congr 2
        exact Finset.sum_attach (Finset.Ico 1 (m + 1))
          (fun i => sqrtCoeffs c₁ c₂ c₃ i * sqrtCoeffs c₁ c₂ c₃ (m + 1 - i))
      rw [hdef]
      have hmatch : (match m + 1 with | 1 => c₁ | 2 => c₂ | 3 => c₃ | _ => 0) =
          (match m + 1 with | 0 => 1 | 1 => c₁ | 2 => c₂ | 3 => c₃ | _ => 0) := by
        rcases m with _ | _ | _ | m <;> rfl
      rw [hmatch]; ring
  refine ⟨PowerSeries.C y₀ * b, ?_, ?_⟩
  · simp [b, PowerSeries.constantCoeff_mk, hb0]
  · rw [mul_pow, hbsq, ← map_pow PowerSeries.C]
    have hy2 : y₀ ^ 2 ≠ 0 := pow_ne_zero 2 hy
    have h1 : PowerSeries.C (y₀ ^ 2) * (1 + PowerSeries.C c₁ * PowerSeries.X +
        PowerSeries.C c₂ * PowerSeries.X ^ 2 + PowerSeries.C c₃ * PowerSeries.X ^ 3) =
        PowerSeries.C (y₀ ^ 2) + PowerSeries.C (3 * x₀ ^ 2 + A) * PowerSeries.X +
        PowerSeries.C (3 * x₀) * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
      simp only [c₁, c₂, c₃, mul_add, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hy2,
        mul_one, map_one, one_mul]
    rw [h1, heq]
    simp only [map_add, map_mul, map_pow, map_ofNat]; ring

omit [DecidableEq K] in
private lemma mapShort_nonsingular {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) {A B x y : K}
    (h : (shortCurve A B).toAffine.Nonsingular x y) :
    (shortCurve (f A) (f B)).toAffine.Nonsingular (f x) (f y) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', shortCurve_equation_iff] at h ⊢
  refine ⟨by
      simp only [shortEq] at h ⊢
      rw [← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_add, h.1], ?_⟩
  rcases h.2 with h1 | h2
  · left
    have h1' : 3 * x ^ 2 + A ≠ 0 := fun hz => h1 (by simp [shortCurve, hz])
    have h1L : f (3 * x ^ 2 + A) ≠ 0 := (map_ne_zero_iff f f.injective).mpr h1'
    simp only [map_add, map_mul, map_pow, map_ofNat] at h1L
    intro hz; apply h1L
    simp only [shortCurve, zero_mul] at hz
    linear_combination -hz
  · right
    have h2' : y ≠ 0 := fun hz => h2 (by simp [shortCurve, hz])
    have h2L : f y ≠ 0 := (map_ne_zero_iff f f.injective).mpr h2'
    simp only [shortCurve, zero_mul, add_zero]
    exact mul_ne_zero two_ne_zero h2L

/-- Direct ring-homomorphism pushforward on points of a short Weierstrass curve. -/
private def mapShortPt {L : Type*} [Field L] [DecidableEq L] [CharZero L]
    (f : K →+* L) {A B : K} :
    (shortCurve A B).toAffine.Point →+ (shortCurve (f A) (f B)).toAffine.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (f x) (f y) (mapShort_nonsingular f h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = (shortCurve A B).toAffine.negY x₂ y₂
    · rcases hxy with ⟨hx, hy⟩; subst hx
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy,
        WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
          rw [hy, shortCurve_negY, shortCurve_negY, map_neg])]
      rfl
    · have hxyL : ¬ (f x₁ = f x₂ ∧ f y₁ = (shortCurve (f A) (f B)).toAffine.negY (f x₂) (f y₂)) :=
        fun h => hxy ⟨f.injective h.1, f.injective (by
          rw [shortCurve_negY] at h; rw [shortCurve_negY, map_neg]; exact h.2)⟩
      simp only [WeierstrassCurve.Affine.Point.add_some hxy,
        WeierstrassCurve.Affine.Point.add_some hxyL,
        WeierstrassCurve.Affine.Point.some.injEq]
      have hslope : (shortCurve (f A) (f B)).toAffine.slope (f x₁) (f x₂) (f y₁) (f y₂) =
          f ((shortCurve A B).toAffine.slope x₁ x₂ y₁ y₂) := by
        by_cases hx : x₁ = x₂
        · subst hx
          have hy : y₁ ≠ (shortCurve A B).toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
          have hyL : f y₁ ≠ (shortCurve (f A) (f B)).toAffine.negY (f x₁) (f y₂) := fun h =>
            hxyL ⟨rfl, h⟩
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy,
            WeierstrassCurve.Affine.slope_of_Y_ne rfl hyL]
          simp [shortCurve, map_div₀, map_add, map_mul, map_pow, map_ofNat]
        · rw [WeierstrassCurve.Affine.slope_of_X_ne hx,
            WeierstrassCurve.Affine.slope_of_X_ne (fun h => hx (f.injective h))]
          simp [map_div₀, map_sub]
      constructor
      · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addX, hslope]
        simp only [shortCurve, map_sub, map_pow, map_add, map_mul, map_zero]
      · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negAddY,
          WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addX, hslope]
        simp only [shortCurve, map_sub, map_pow, map_add, map_mul, map_neg, map_zero]

private noncomputable def VeluKernel.baseChange {L : Type*} [Field L] [DecidableEq L] [CharZero L]
    {A B : K} (G : VeluKernel A B) (f : K →+* L) : VeluKernel (f A) (f B) :=
  let φ := mapShortPt f (A := A) (B := B)
  { grp := G.grp.map φ
    pts := G.pts.image φ
    mem_pts := fun P => by simp only [Finset.mem_image, AddSubgroup.mem_map, G.mem_pts]
    pos := G.pos.image (fun Q => (f Q.1, f Q.2))
    pos_ns := fun Q hQ => by
      rcases Finset.mem_image.mp hQ with ⟨Q₀, hQ₀, rfl⟩
      exact mapShort_nonsingular f (G.pos_ns Q₀ hQ₀)
    pos_y_ne := fun Q hQ => by
      rcases Finset.mem_image.mp hQ with ⟨Q₀, hQ₀, rfl⟩
      exact (map_ne_zero_iff f f.injective).mpr (G.pos_y_ne Q₀ hQ₀)
    pos_x_inj := fun Q₁ hQ₁ Q₂ hQ₂ hx => by
      rcases Finset.mem_image.mp hQ₁ with ⟨A₁, hA₁, rfl⟩
      rcases Finset.mem_image.mp hQ₂ with ⟨A₂, hA₂, rfl⟩
      rw [G.pos_x_inj A₁ hA₁ A₂ hA₂ (f.injective hx)]
    pos_mem_grp := fun Q hQ => by
      rcases Finset.mem_image.mp hQ with ⟨Q₀, hQ₀, rfl⟩
      exact ⟨.some Q₀.1 Q₀.2 (G.pos_ns Q₀ hQ₀), G.pos_mem_grp Q₀ hQ₀, rfl⟩
    grp_cover := fun P hP => by
      rcases hP with ⟨P₀, hP₀, rfl⟩
      rcases G.grp_cover P₀ hP₀ with rfl | ⟨Q₀, hQ₀, hns, rfl | rfl⟩
      · exact Or.inl (map_zero φ)
      · right; exact ⟨(f Q₀.1, f Q₀.2), Finset.mem_image.mpr ⟨Q₀, hQ₀, rfl⟩, _, Or.inl rfl⟩
      · right; exact ⟨(f Q₀.1, f Q₀.2), Finset.mem_image.mpr ⟨Q₀, hQ₀, rfl⟩,
          mapShort_nonsingular f hns, Or.inr (by rw [map_neg]; rfl)⟩ }

private lemma pt_some_eq_of_eq {L : Type*} [Field L] {W : WeierstrassCurve.Affine L}
    {x₁ y₁ x₂ y₂ : L} {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ := by
  subst hx; subst hy; rfl

lemma veluDiffPoly_dvd_at_point {A B : K} (G : VeluKernel A B)
    {Q₀ : K × K} (hQ₀ : Q₀ ∈ G.pos) :
    (X - C Q₀.1) ^ 6 ∣ veluDiffPoly A B G.pos := by
  classical
  obtain ⟨a, ha0, hasq⟩ := exists_sqrt_cubic_ps (G.pos_on hQ₀) (G.pos_y_ne Q₀ hQ₀)
  let R := PowerSeries K
  let L := FractionRing R
  let ι : R →+* L := algebraMap R L
  let fL : K →+* L := ι.comp PowerSeries.C
  have hι_inj : Function.Injective ι := IsFractionRing.injective R L
  have hfL_inj : Function.Injective fL := hι_inj.comp PowerSeries.C_injective
  have : CharZero L := ⟨fun m n h => Nat.cast_injective (R := K)
    (hfL_inj (by simpa only [map_natCast] using h))⟩
  let x₀ : R := PowerSeries.C Q₀.1
  let y₀ : R := PowerSeries.C Q₀.2
  let T : R := PowerSeries.X
  have hT_ne : ι T ≠ 0 := fun h =>
    PowerSeries.X_ne_zero (hι_inj (by rw [map_zero]; exact h))
  let Gext : VeluKernel (fL A) (fL B) := G.baseChange fL
  have hPeq : shortEq (fL A) (fL B) (ι (x₀ + T)) (ι a) := by
    unfold shortEq
    have := congrArg ι hasq
    simpa only [fL, RingHom.comp_apply, map_add, map_mul, map_pow, x₀, T] using this
  have hPns : (shortCurve (fL A) (fL B)).toAffine.Nonsingular (ι (x₀ + T)) (ι a) :=
    shortCurve_nonsingular_of_y_ne hPeq (fun ha => by
      have haR : a = 0 := hι_inj (by rw [map_zero]; exact ha)
      have := congrArg PowerSeries.constantCoeff haR
      rw [ha0, map_zero] at this; exact G.pos_y_ne Q₀ hQ₀ this)
  have hx_ne : ∀ Q ∈ G.pos, ι (x₀ + T) ≠ fL Q.1 := fun Q hQ heq => by
    have hR : x₀ + T = PowerSeries.C Q.1 := hι_inj heq
    by_cases hQQ : Q = Q₀
    · subst hQQ; exact PowerSeries.X_ne_zero (by linear_combination hR)
    · have hxc : Q₀.1 = Q.1 := by
        have := congrArg PowerSeries.constantCoeff hR; simpa [x₀, T] using this
      exact hQQ (G.pos_x_inj Q hQ Q₀ hQ₀ hxc.symm)
  let num : R := (a + y₀) ^ 2 - (2 * x₀ + T) * T ^ 2
  have hnum_u : IsUnit num := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hc : PowerSeries.constantCoeff num = 4 * Q₀.2 ^ 2 := by
      simp [num, ha0, y₀, x₀, T]; ring
    rw [hc]; exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 (G.pos_y_ne Q₀ hQ₀))).isUnit
  obtain ⟨numU, hnumU⟩ := hnum_u
  let u : R := T ^ 2 * (numU⁻¹ : Rˣ).val
  have hu_ne : ι u ≠ 0 := fun h => by
    have huR : u = 0 := hι_inj (by rw [map_zero]; exact h)
    exact mul_ne_zero (pow_ne_zero 2 PowerSeries.X_ne_zero) (Units.ne_zero _) huR
  have hu_c : PowerSeries.constantCoeff u = 0 := by simp [u, T]
  let hQ₀L : (shortCurve (fL A) (fL B)).toAffine.Nonsingular (fL Q₀.1) (fL Q₀.2) :=
    mapShort_nonsingular fL (G.pos_ns Q₀ hQ₀)
  have hQ₀_mem : WeierstrassCurve.Affine.Point.some (fL Q₀.1) (fL Q₀.2) hQ₀L ∈ Gext.grp :=
    Gext.pos_mem_grp (fL Q₀.1, fL Q₀.2) (Finset.mem_image.mpr ⟨Q₀, hQ₀, rfl⟩)
  have hdiff_ne : ι (x₀ + T) ≠ fL Q₀.1 := hx_ne Q₀ hQ₀
  let P := WeierstrassCurve.Affine.Point.some (ι (x₀ + T)) (ι a) hPns
  let S := -WeierstrassCurve.Affine.Point.some (fL Q₀.1) (fL Q₀.2) hQ₀L
  have hPS : P + S = WeierstrassCurve.Affine.Point.some _ _
      (WeierstrassCurve.Affine.nonsingular_add hPns
        ((WeierstrassCurve.Affine.nonsingular_neg _ _).mpr hQ₀L) (fun h => hdiff_ne h.1)) := by
    simp only [P, S, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.add_of_X_ne hdiff_ne]
  let yPS : L := (shortCurve (fL A) (fL B)).toAffine.addY (ι (x₀ + T)) (fL Q₀.1) (ι a)
    ((shortCurve (fL A) (fL B)).toAffine.slope (ι (x₀ + T)) (fL Q₀.1) (ι a) (-fL Q₀.2))
  have hxPS : (shortCurve (fL A) (fL B)).toAffine.addX (ι (x₀ + T)) (fL Q₀.1)
      ((shortCurve (fL A) (fL B)).toAffine.slope (ι (x₀ + T)) (fL Q₀.1) (ι a) (-fL Q₀.2)) =
      (ι u)⁻¹ := by
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne hdiff_ne,
      shortCurve]
    have hsub : ι (x₀ + T) - fL Q₀.1 = ι T := by simp [fL, x₀, map_add]
    rw [hsub]
    have hmulL : ι num * ι (numU⁻¹ : Rˣ).val = 1 := by
      have : num * (numU⁻¹ : Rˣ).val = 1 := by rw [← hnumU]; exact Units.mul_inv numU
      simpa only [map_mul, map_one] using congrArg ι this
    have hinv_eq : ι (numU⁻¹ : Rˣ).val = (ι num)⁻¹ :=
      eq_inv_of_mul_eq_one_right hmulL
    have huL : ι u = ι T ^ 2 * (ι num)⁻¹ := by simp [u, map_mul, map_pow, hinv_eq]
    have hnum_ne : ι num ≠ 0 := fun hz => by rw [hz, zero_mul] at hmulL; exact zero_ne_one hmulL
    rw [huL]; field_simp [hT_ne, hnum_ne]
    simp only [num, fL, RingHom.comp_apply, map_sub, map_add, map_mul, map_pow, map_ofNat,
      x₀, y₀, T]; ring
  have hnsPS' : (shortCurve (fL A) (fL B)).toAffine.Nonsingular (ι u)⁻¹ yPS := by
    have h0 := WeierstrassCurve.Affine.nonsingular_add hPns
      ((WeierstrassCurve.Affine.nonsingular_neg _ _).mpr hQ₀L) (fun h => hdiff_ne h.1)
    rw [shortCurve_negY] at h0
    exact hxPS ▸ h0
  have hPS' : P + S = WeierstrassCurve.Affine.Point.some (ι u)⁻¹ yPS hnsPS' := by
    rw [hPS]; apply pt_some_eq_of_eq
    · rw [shortCurve_negY]; exact hxPS
    · rw [shortCurve_negY]
  have hx'_ne : ∀ Q ∈ G.pos, (ι u)⁻¹ ≠ fL Q.1 := fun Q hQ heq => by
    have h1 : ι (1 : R) = ι (u * PowerSeries.C Q.1) := by
      rw [map_one, map_mul, ← mul_inv_cancel₀ hu_ne, heq]; rfl
    have := congrArg PowerSeries.constantCoeff (hι_inj h1); simp [hu_c] at this
  have hX_inv : veluX (fL A) Gext.pos (ι u)⁻¹ = veluX (fL A) Gext.pos (ι (x₀ + T)) :=
    veluX_add_mem Gext (Gext.grp.neg_mem hQ₀_mem) hPS'
      (fun Q hQ => by rcases Finset.mem_image.mp hQ with ⟨Q', hQ', rfl⟩; exact hx_ne Q' hQ')
      (fun Q hQ => by rcases Finset.mem_image.mp hQ with ⟨Q', hQ', rfl⟩; exact hx'_ne Q' hQ')
  have hY_inv : veluY (fL A) Gext.pos (ι u)⁻¹ yPS = veluY (fL A) Gext.pos (ι (x₀ + T)) (ι a) :=
    veluY_add_mem Gext (Gext.grp.neg_mem hQ₀_mem) hPS'
      (fun Q hQ => by rcases Finset.mem_image.mp hQ with ⟨Q', hQ', rfl⟩; exact hx_ne Q' hQ')
      (fun Q hQ => by rcases Finset.mem_image.mp hQ with ⟨Q', hQ', rfl⟩; exact hx'_ne Q' hQ')
  have hD_eq : (veluDiffPoly A B G.pos).eval₂ fL (ι (x₀ + T)) /
      ((veluQ G.pos).eval₂ fL (ι (x₀ + T))) ^ 6 =
      (veluDiffPoly A B G.pos).eval₂ fL (ι u)⁻¹ /
      ((veluQ G.pos).eval₂ fL (ι u)⁻¹) ^ 6 := by
    rw [veluDiffPoly_eval₂ fL A B G.pos hx_ne, veluDiffPoly_eval₂ fL A B G.pos hx'_ne]
    have hV_eq : ∀ Q : K × K, veluV (fL A) (fL Q.1, fL Q.2) = fL (veluV A Q) := fun _ => by
      simp [veluV, veluGx, map_add, map_mul, map_pow, map_ofNat]
    have hU_eq : ∀ Q : K × K, veluU (fL Q.1, fL Q.2) = fL (veluU Q) := fun _ => by
      simp [veluU, veluGy, map_mul, map_pow, map_ofNat]
    have hW_eq : ∀ Q : K × K, veluW (fL A) (fL Q.1, fL Q.2) = fL (veluW A Q) := fun _ => by
      simp [veluW, hV_eq, hU_eq]
    have hinj_pair : ∀ Q₁ ∈ G.pos, ∀ Q₂ ∈ G.pos, (fL Q₁.1, fL Q₁.2) = (fL Q₂.1, fL Q₂.2) → Q₁ = Q₂ :=
      fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (hfL_inj h.1) (hfL_inj h.2)
    have hA_eq : fL (veluA A G.pos) = veluA (fL A) Gext.pos := by
      simp [veluA, Gext, VeluKernel.baseChange, Finset.sum_image hinj_pair, hV_eq,
        map_sub, map_mul, map_sum, map_ofNat]
    have hB_eq : fL (veluB A B G.pos) = veluB (fL A) (fL B) Gext.pos := by
      simp [veluB, Gext, VeluKernel.baseChange, Finset.sum_image hinj_pair, hW_eq,
        map_sub, map_mul, map_sum, map_ofNat]
    have hX_map : ∀ z : L, veluX (fL A) Gext.pos z =
        z + G.pos.sum (fun Q => fL (veluV A Q) / (z - fL Q.1) + fL (veluU Q) / (z - fL Q.1) ^ 2) :=
      fun z => by simp [veluX, Gext, VeluKernel.baseChange, Finset.sum_image hinj_pair, hV_eq, hU_eq]
    have hRy_map : ∀ z : L, veluRy (fL A) Gext.pos z =
        1 - G.pos.sum (fun Q => fL (veluV A Q) / (z - fL Q.1) ^ 2 + 2 * fL (veluU Q) / (z - fL Q.1) ^ 3) :=
      fun z => by simp [veluRy, Gext, VeluKernel.baseChange, Finset.sum_image hinj_pair, hV_eq, hU_eq]
    rw [hA_eq, hB_eq, ← hX_map (ι (x₀ + T)), ← hX_map (ι u)⁻¹,
      ← hRy_map (ι (x₀ + T)), ← hRy_map (ι u)⁻¹, hX_inv]
    congr 1
    have h1 := congrArg (· ^ 2) hY_inv
    simp only [veluY, mul_pow] at h1
    have hPS_eq : yPS ^ 2 = ((ι u)⁻¹) ^ 3 + fL A * (ι u)⁻¹ + fL B :=
      (shortCurve_equation_iff _ _ _ _).mp hnsPS'.left
    rw [← show (ι a) ^ 2 = (ι (x₀ + T)) ^ 3 + fL A * ι (x₀ + T) + fL B from hPeq, ← hPS_eq]
    exact h1.symm
  rcases X_pow_four_dvd_veluDiffRev A B G.pos with ⟨H, hH⟩
  have hQRev_u : IsUnit ((veluQRev G.pos).eval₂ PowerSeries.C u) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, veluQRev, eval₂_finset_prod', map_prod]
    simp [hu_c]
  obtain ⟨qRU, hqRU⟩ := hQRev_u
  have hQ_inv : (veluQRev G.pos).eval₂ fL (ι u) =
      (ι u) ^ G.pos.card * (veluQ G.pos).eval₂ fL (ι u)⁻¹ := by
    rw [veluQRev, veluQ, eval₂_finset_prod', eval₂_finset_prod',
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun Q _ => by
      simp only [eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, eval₂_X]; field_simp [hu_ne]
  have hRHS_in_R : (veluDiffPoly A B G.pos).eval₂ fL (ι u)⁻¹ /
      ((veluQ G.pos).eval₂ fL (ι u)⁻¹) ^ 6 =
      ι (u * H.eval₂ PowerSeries.C u * ((qRU⁻¹ : Rˣ).val) ^ 6) := by
    have hrev := veluDiffRev_eval₂ fL A B G.pos hu_ne
    have hHev : (veluDiffRev A B G.pos).eval₂ fL (ι u) =
        ι u ^ 4 * ι (H.eval₂ PowerSeries.C u) := by
      rw [hH, eval₂_mul, eval₂_pow, eval₂_X]; simp [fL, Polynomial.hom_eval₂]
    have hqrev_mul : ι ((veluQRev G.pos).eval₂ PowerSeries.C u) * ι (qRU⁻¹ : Rˣ).val = 1 := by
      rw [← hqRU, ← map_mul, Units.mul_inv, map_one]
    have hqrev_L : (veluQRev G.pos).eval₂ fL (ι u) = ι ((veluQRev G.pos).eval₂ PowerSeries.C u) := by
      simp [fL, Polynomial.hom_eval₂]
    have hqinv_ne := veluQ_eval₂_ne_zero fL G.pos hx'_ne
    have hcalc : (veluDiffPoly A B G.pos).eval₂ fL (ι u)⁻¹ / ((veluQ G.pos).eval₂ fL (ι u)⁻¹) ^ 6 =
        (veluDiffRev A B G.pos).eval₂ fL (ι u) / ((ι u) ^ 3 * ((veluQRev G.pos).eval₂ fL (ι u)) ^ 6) := by
      rw [hrev, hQ_inv]; field_simp [hu_ne, hqinv_ne]; ring
    have hqrev_ne : ι ((veluQRev G.pos).eval₂ PowerSeries.C u) ≠ 0 := by
      rw [← hqrev_L, hQ_inv]; exact mul_ne_zero (pow_ne_zero _ hu_ne) hqinv_ne
    have hinv6 : (ι ((veluQRev G.pos).eval₂ PowerSeries.C u)) ^ 6 * (ι (qRU⁻¹ : Rˣ).val) ^ 6 = 1 := by
      rw [← mul_pow, hqrev_mul, one_pow]
    have hRHS_eq : ι (u * H.eval₂ PowerSeries.C u * ((qRU⁻¹ : Rˣ).val) ^ 6) =
        ι u * ι (H.eval₂ PowerSeries.C u) * (ι (qRU⁻¹ : Rˣ).val) ^ 6 := by
      rw [map_mul, map_mul, map_pow]
    rw [hcalc, hHev, hqrev_L, hRHS_eq]
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 3 hu_ne) (pow_ne_zero 6 hqrev_ne))]
    calc ι u ^ 4 * ι (H.eval₂ PowerSeries.C u)
        = ι u ^ 4 * ι (H.eval₂ PowerSeries.C u) * 1 := (mul_one _).symm
      _ = ι u ^ 4 * ι (H.eval₂ PowerSeries.C u) *
            ((ι ((veluQRev G.pos).eval₂ PowerSeries.C u)) ^ 6 * (ι (qRU⁻¹ : Rˣ).val) ^ 6) := by
          rw [hinv6]
      _ = ι u * ι (H.eval₂ PowerSeries.C u) * (ι (qRU⁻¹ : Rˣ).val) ^ 6 *
            (ι u ^ 3 * (ι ((veluQRev G.pos).eval₂ PowerSeries.C u)) ^ 6) := by ring
  rw [hRHS_in_R] at hD_eq
  have hqL_ne := veluQ_eval₂_ne_zero fL G.pos hx_ne
  have hpoly_R : (veluDiffPoly A B G.pos).eval₂ PowerSeries.C (x₀ + T) =
      ((veluQ G.pos).eval₂ PowerSeries.C (x₀ + T)) ^ 6 *
        (u * H.eval₂ PowerSeries.C u * ((qRU⁻¹ : Rˣ).val) ^ 6) := by
    apply hι_inj
    have := (div_eq_iff (pow_ne_zero 6 hqL_ne)).mp hD_eq
    simpa [fL, Polynomial.hom_eval₂, map_mul, map_pow, mul_comm] using this
  have hT_dvd_q : T ∣ (veluQ G.pos).eval₂ PowerSeries.C (x₀ + T) := by
    rw [veluQ_erase G.pos hQ₀, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C]
    exact ⟨(G.pos.erase Q₀).prod (fun Q' => x₀ + T - PowerSeries.C Q'.1), by
      simp [x₀, eval₂_finset_prod']⟩
  have hT6 : T ^ 6 ∣ (veluDiffPoly A B G.pos).eval₂ PowerSeries.C (x₀ + T) :=
    hpoly_R ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hT_dvd_q 6) _
  have hcomp_dvd : (X : K[X]) ^ 6 ∣ (veluDiffPoly A B G.pos).comp (X + C Q₀.1) := by
    rw [Polynomial.X_pow_dvd_iff]; intro i hi
    have hcoeff := (PowerSeries.X_pow_dvd_iff.mp hT6) i hi
    have hev : (veluDiffPoly A B G.pos).eval₂ PowerSeries.C (x₀ + T) =
        (((veluDiffPoly A B G.pos).comp (X + C Q₀.1) : K[X]) : R) := by
      rw [eval₂_eq_sum_range, Polynomial.comp_eq_aeval, Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range]
      change _ = (Polynomial.coeToPowerSeries.ringHom (R := K)) _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, map_add]
      simp [x₀, T, add_comm]
    rw [hev, Polynomial.coeff_coe] at hcoeff; exact hcoeff
  rcases hcomp_dvd with ⟨r, hr⟩
  refine ⟨r.comp (X - C Q₀.1), ?_⟩
  have := congrArg (fun p : K[X] => p.comp (X - C Q₀.1)) hr
  simpa only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    sub_add_cancel, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.pow_comp] using this

end LocalPoleFree

end VeluStrip
