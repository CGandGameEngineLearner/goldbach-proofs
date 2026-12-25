import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.VeluStrip
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreFiveAdicAdditive
import Conjectures.CenterManuscripts.HilbertRationalSingleQuery.CoreFiveAdicDescent

/-!
# CoreTwoIso

Explicit rational `2`-isogeny on short Weierstrass curves over `ℚ`:
given `E : y² = x³ + A x + B` and a rational `2`-torsion point `Q₀ = (x₀, 0)`
(`x₀³ + A x₀ + B = 0`), defines `E' = E / ⟨Q₀⟩ : Y² = X³ + A' X + B'` with:
- `twoIsoA A x₀ = -4 * A - 15 * x₀ ^ 2`
- `twoIsoB A B x₀ = B - 7 * x₀ * (3 * x₀ ^ 2 + A)`
- `twoIsoX A x₀ x = x + (3 * x₀ ^ 2 + A) / (x - x₀)`
- `twoIsoY A x₀ x y = y * (1 - (3 * x₀ ^ 2 + A) / (x - x₀) ^ 2)`

Proves:
1. Discriminant & dual `2`-isogeny (`Q₁ = (-2 * x₀, 0)` maps `E'` to `(16 * A, 64 * B)`).
2. Function-field pullback `AlgHom` in both directions (`Finite E ↔ Finite E'`).
3. Doubling compatibility `twoIsoPt (2 • P) = 2 • twoIsoPt P` and exact kernel `{0, Q₀}`
   (all that is needed to iterate `twoIso` along a rational point `R` of order `2^r`!).
4. Exact `5`-adic behavior on a `5`-minimal integral multiplicative model `E₀`:
   - `Q₀ ∉ E₀_ns`: `n = 2 * m`, `E'` is `5`-minimal integral multiplicative with `v_5(j(E')) = -m`.
   - `Q₀ ∈ E₀_ns`: `E'` is `5`-minimal integral multiplicative with `v_5(j(E')) = -2 * n`.
5. `twoIso_chain_spec`: iterating `twoIsoStep` along `R` of order `2^r` strictly decreases
   `(-padicValRat 5 (shortJ)).toNat` whenever `2^(r-1) • R ∉ E₀` (`r ≥ 1`) or `r ≥ 5` (`ord ≥ 32`).
-/

namespace CoreHilbert

open Conjectures.CenterManuscripts.PlaneCandidateTables.NagellLutz
open VeluStrip

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def twoIsoA (A x₀ : ℚ) : ℚ := -4 * A - 15 * x₀ ^ 2

def twoIsoB (A B x₀ : ℚ) : ℚ := B - 7 * x₀ * (3 * x₀ ^ 2 + A)

def twoIsoX (A x₀ x : ℚ) : ℚ := x + (3 * x₀ ^ 2 + A) / (x - x₀)

def twoIsoY (A x₀ x y : ℚ) : ℚ := y * (1 - (3 * x₀ ^ 2 + A) / (x - x₀) ^ 2)

def twoIsoStep (A B x₀ : ℚ) : ℚ × ℚ := (twoIsoA A x₀, twoIsoB A B x₀)

lemma twoIso_disc_orig {A B x₀ : ℚ} (hroot : x₀ ^ 3 + A * x₀ + B = 0) :
    shortDisc A B = 16 * (3 * x₀ ^ 2 + A) ^ 2 * (-3 * x₀ ^ 2 - 4 * A) := by
  unfold shortDisc
  have hB : B = -x₀ ^ 3 - A * x₀ := by linarith
  rw [hB]; ring

lemma twoIso_disc {A B x₀ : ℚ} (hroot : x₀ ^ 3 + A * x₀ + B = 0) :
    shortDisc (twoIsoA A x₀) (twoIsoB A B x₀) =
      256 * (3 * x₀ ^ 2 + A) * (-3 * x₀ ^ 2 - 4 * A) ^ 2 := by
  unfold shortDisc twoIsoA twoIsoB
  have hB : B = -x₀ ^ 3 - A * x₀ := by linarith
  rw [hB]; ring

lemma twoIso_disc_ne_zero {A B x₀ : ℚ} (hΔ : shortDisc A B ≠ 0)
    (hroot : x₀ ^ 3 + A * x₀ + B = 0) :
    shortDisc (twoIsoA A x₀) (twoIsoB A B x₀) ≠ 0 := by
  rw [twoIso_disc_orig hroot] at hΔ
  rw [twoIso_disc hroot]
  have hb : 3 * x₀ ^ 2 + A ≠ 0 := fun h0 => hΔ (by rw [h0]; ring)
  have hc : -3 * x₀ ^ 2 - 4 * A ≠ 0 := fun h0 => hΔ (by rw [h0]; ring)
  exact mul_ne_zero (mul_ne_zero (by norm_num) hb) (pow_ne_zero 2 hc)

lemma twoIso_dual_root {A B x₀ : ℚ} (hroot : x₀ ^ 3 + A * x₀ + B = 0) :
    (-2 * x₀) ^ 3 + twoIsoA A x₀ * (-2 * x₀) + twoIsoB A B x₀ = 0 := by
  unfold twoIsoA twoIsoB; linear_combination hroot

lemma twoIso_dual_A (A x₀ : ℚ) :
    twoIsoA (twoIsoA A x₀) (-2 * x₀) = (2 : ℚ) ^ 4 * A := by
  unfold twoIsoA; ring

lemma twoIso_dual_B {A B x₀ : ℚ} (hroot : x₀ ^ 3 + A * x₀ + B = 0) :
    twoIsoB (twoIsoA A x₀) (twoIsoB A B x₀) (-2 * x₀) = (2 : ℚ) ^ 6 * B := by
  unfold twoIsoA twoIsoB; linear_combination -63 * hroot

lemma twoIso_on_curve {F : Type*} [Field F] {A B x₀ x y : F}
    (hroot : x₀ ^ 3 + A * x₀ + B = 0) (heq : y ^ 2 = x ^ 3 + A * x + B) (hx : x ≠ x₀) :
    (y * (1 - (3 * x₀ ^ 2 + A) / (x - x₀) ^ 2)) ^ 2 =
      (x + (3 * x₀ ^ 2 + A) / (x - x₀)) ^ 3 +
      (-4 * A - 15 * x₀ ^ 2) * (x + (3 * x₀ ^ 2 + A) / (x - x₀)) +
      (B - 7 * x₀ * (3 * x₀ ^ 2 + A)) := by
  have hd : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have hB : B = -x₀ ^ 3 - A * x₀ := by linear_combination hroot
  rw [mul_pow, heq, hB]
  field_simp [hd]; ring

lemma twoIso_ns_of_ne {A B x₀ x y : ℚ} (hΔ : shortDisc A B ≠ 0)
    (hroot : x₀ ^ 3 + A * x₀ + B = 0) (heq : shortEq A B x y) (hx : x ≠ x₀) :
    (VeluStrip.shortCurve (twoIsoA A x₀) (twoIsoB A B x₀)).toAffine.Nonsingular
      (twoIsoX A x₀ x) (twoIsoY A x₀ x y) := by
  have hΔ' := twoIso_disc_ne_zero hΔ hroot
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (by rw [VeluStrip.shortCurve_Δ]; exact hΔ')]
  exact (VeluStrip.shortCurve_equation_iff ..).mpr (twoIso_on_curve hroot heq hx)

/-! ## Function-Field Pullback & Finiteness Equivalence -/

private lemma poly_X_transcendental (A B : ℚ) :
    let E := (VeluStrip.shortCurve A B).toAffine
    Transcendental ℚ (algebraMap E.CoordinateRing E.FunctionField
      (algebraMap (Polynomial ℚ) E.CoordinateRing Polynomial.X)) := by
  intro E ⟨r, hr0, hrev⟩
  let xE : E.FunctionField :=
    algebraMap E.CoordinateRing E.FunctionField
      (algebraMap (Polynomial ℚ) E.CoordinateRing Polynomial.X)
  have hmap_poly : ∀ p : Polynomial ℚ,
      algebraMap E.CoordinateRing E.FunctionField
        (algebraMap (Polynomial ℚ) E.CoordinateRing p) = Polynomial.aeval xE p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        Polynomial.aeval_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      rfl
  have h0 : algebraMap (Polynomial ℚ) E.CoordinateRing r = 0 := by
    apply IsFractionRing.injective E.CoordinateRing E.FunctionField
    rw [map_zero, hmap_poly]; exact hrev
  have hsub : E.polynomial ∣ Polynomial.C r := by
    rw [← AdjoinRoot.mk_eq_zero]; exact h0
  have hd := Polynomial.natDegree_le_of_dvd hsub (Polynomial.C_ne_zero.mpr hr0)
  have h2 : E.polynomial.natDegree = 2 := by
    have hpoly : E.polynomial = Polynomial.X ^ 2 -
        Polynomial.C (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) := by
      simp [WeierstrassCurve.Affine.polynomial, E, VeluStrip.shortCurve]
    rw [hpoly, Polynomial.natDegree_X_pow_sub_C]
  rw [Polynomial.natDegree_C, h2] at hd; omega

private lemma rat_add_inv_transcendental {F : Type*} [Field F] [Algebra ℚ F]
    {x : F} (hx : Transcendental ℚ x) (b x₀ : ℚ) :
    Transcendental ℚ (x + algebraMap ℚ F b / (x - algebraMap ℚ F x₀)) := by
  intro ⟨r, hr0, hrev⟩
  let d := r.natDegree
  let f : ℚ →+* F := algebraMap ℚ F
  let Qp : Polynomial ℚ := Polynomial.X - Polynomial.C x₀
  let Pp : Polynomial ℚ := Polynomial.X * Qp + Polynomial.C b
  let R : Polynomial ℚ :=
    (Finset.range (d + 1)).sum fun i => Polynomial.C (r.coeff i) * Pp ^ i * Qp ^ (d - i)
  have hR_ev : Polynomial.aeval x R = 0 := by
    have hxd : x - f x₀ ≠ 0 := fun h0 =>
      hx (by have : x = f x₀ := sub_eq_zero.mp h0; rw [this]; exact isAlgebraic_algebraMap x₀)
    have hsum : Polynomial.aeval x R =
        (x - f x₀) ^ d * Polynomial.aeval (x + f b / (x - f x₀)) r := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (le_refl d)), Finset.mul_sum]
      simp only [R, map_sum, map_mul, map_pow, Polynomial.aeval_C, Qp, Pp,
        map_sub, map_add, Polynomial.aeval_X]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : (x - f x₀) ^ d = (x - f x₀) ^ i * (x - f x₀) ^ (d - i) := by
        rw [← pow_add, show i + (d - i) = d by omega]
      rw [hpow, show x + f b / (x - f x₀) = (x * (x - f x₀) + f b) / (x - f x₀) by
        field_simp [hxd], div_pow]
      have hpi : (x - f x₀) ^ i ≠ 0 := pow_ne_zero i hxd
      rw [Algebra.smul_def]
      field_simp [hpi]
      ring
    rw [hsum, hrev, mul_zero]
  have hR_ne : R ≠ 0 := by
    have hPp_deg : Pp.natDegree = 2 := by
      have h1 : (Polynomial.X * Qp).natDegree = 2 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero x₀),
          Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
      have hlt : (Polynomial.C b).degree < (Polynomial.X * Qp).degree := by
        have hdeg2 : (Polynomial.X * Qp).degree = 2 := by
          rw [Polynomial.degree_eq_natDegree
            (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero x₀)), h1]
          norm_num
        rw [hdeg2]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
      rw [show Pp = Polynomial.X * Qp + Polynomial.C b from rfl,
        Polynomial.natDegree_add_eq_left_of_degree_lt hlt, h1]
    have hterm_deg : ∀ i ≤ d, (Polynomial.C (r.coeff i) * Pp ^ i * Qp ^ (d - i)).natDegree ≤
        d + i := fun i hi => by
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (r.coeff i) * Pp ^ i) (q := Qp ^ (d - i))
      have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (r.coeff i)) (q := Pp ^ i)
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow, hPp_deg] at h2
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at h1
      omega
    have hlead_ne : Polynomial.C (r.coeff d) * Pp ^ d * Qp ^ (d - d) ≠ 0 := by
      rw [Nat.sub_self, pow_zero, mul_one]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hr0))
        (pow_ne_zero d (by intro h0; rw [h0, Polynomial.natDegree_zero] at hPp_deg; omega))
    have hlead_deg : (Polynomial.C (r.coeff d) * Pp ^ d * Qp ^ (d - d)).natDegree = 2 * d := by
      have hlc : r.coeff d ≠ 0 := by
        change r.leadingCoeff ≠ 0; exact Polynomial.leadingCoeff_ne_zero.mpr hr0
      have hPp_ne : Pp ^ d ≠ 0 :=
        pow_ne_zero d (by intro h0; rw [h0, Polynomial.natDegree_zero] at hPp_deg; omega)
      rw [Nat.sub_self, pow_zero, mul_one,
        Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hlc) hPp_ne,
        Polynomial.natDegree_C, zero_add, Polynomial.natDegree_pow, hPp_deg]
      ring
    have hcoeff : R.coeff (2 * d) ≠ 0 := by
      have hR_split : R = (Finset.range d).sum (fun i => Polynomial.C (r.coeff i) * Pp ^ i * Qp ^ (d - i)) +
          Polynomial.C (r.coeff d) * Pp ^ d * Qp ^ (d - d) := Finset.sum_range_succ _ d
      rw [hR_split, Polynomial.coeff_add]
      have hrest0 : ((Finset.range d).sum fun i =>
          Polynomial.C (r.coeff i) * Pp ^ i * Qp ^ (d - i)).coeff (2 * d) = 0 := by
        change (Polynomial.lcoeff ℚ (2 * d)) ((Finset.range d).sum fun i =>
          Polynomial.C (r.coeff i) * Pp ^ i * Qp ^ (d - i)) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun i hi => Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        have hlt : i < d := Finset.mem_range.mp hi
        exact lt_of_le_of_lt (hterm_deg i hlt.le) (by omega)
      rw [hrest0, zero_add, ← hlead_deg]
      exact Polynomial.leadingCoeff_ne_zero.mpr hlead_ne
    intro h0; exact hcoeff (by rw [h0, Polynomial.coeff_zero])
  exact hx ⟨R, hR_ne, hR_ev⟩

/-- Function-field pullback `E'.FunctionField →ₐ[ℚ] E.FunctionField` of the `2`-isogeny. -/
noncomputable def twoIsoFuncFieldHom {A B x₀ : ℚ} (hroot : x₀ ^ 3 + A * x₀ + B = 0) :
    (VeluStrip.shortCurve (twoIsoA A x₀) (twoIsoB A B x₀)).toAffine.FunctionField →ₐ[ℚ]
    (VeluStrip.shortCurve A B).toAffine.FunctionField := by
  let E := (VeluStrip.shortCurve A B).toAffine
  let E' := (VeluStrip.shortCurve (twoIsoA A x₀) (twoIsoB A B x₀)).toAffine
  let f : ℚ →+* E.FunctionField := algebraMap ℚ E.FunctionField
  let xE : E.FunctionField :=
    algebraMap E.CoordinateRing E.FunctionField
      (algebraMap (Polynomial ℚ) E.CoordinateRing Polynomial.X)
  let yE : E.FunctionField :=
    algebraMap E.CoordinateRing E.FunctionField (AdjoinRoot.root E.polynomial)
  have hxE_tr : Transcendental ℚ xE := poly_X_transcendental A B
  have hxd : xE ≠ f x₀ := fun h => hxE_tr (h ▸ isAlgebraic_algebraMap x₀)
  let u : E.FunctionField := xE + f (3 * x₀ ^ 2 + A) / (xE - f x₀)
  let v : E.FunctionField := yE * (1 - f (3 * x₀ ^ 2 + A) / (xE - f x₀) ^ 2)
  have hE_eq : yE ^ 2 = xE ^ 3 + f A * xE + f B := by
    have h0 : AdjoinRoot.root E.polynomial ^ 2 =
        AdjoinRoot.of E.polynomial
          (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) := by
      have h1 := AdjoinRoot.eval₂_root E.polynomial
      have hpoly : E.polynomial = Polynomial.X ^ 2 -
          Polynomial.C (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) := by
        simp [WeierstrassCurve.Affine.polynomial, E, VeluStrip.shortCurve]
      rw [hpoly, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_C, sub_eq_zero] at h1
      rw [← hpoly] at h1; exact h1
    have h2 := congrArg (algebraMap E.CoordinateRing E.FunctionField) h0
    have hC : ∀ q : ℚ, algebraMap E.CoordinateRing E.FunctionField
        (AdjoinRoot.of E.polynomial (Polynomial.C q)) = f q := fun _ => rfl
    have hX : AdjoinRoot.of E.polynomial Polynomial.X =
        algebraMap (Polynomial ℚ) E.CoordinateRing Polynomial.X := rfl
    simpa only [xE, yE, map_pow, map_add, map_mul, hC, hX] using h2
  have huv_eq : v ^ 2 = u ^ 3 + f (twoIsoA A x₀) * u + f (twoIsoB A B x₀) := by
    have hrf : f x₀ ^ 3 + f A * f x₀ + f B = 0 := by
      have := congrArg f hroot; simpa only [map_add, map_mul, map_pow, map_zero] using this
    have h3 : f (3 * x₀ ^ 2 + A) = 3 * f x₀ ^ 2 + f A := by simp [map_add, map_mul, map_pow]
    have hA' : f (twoIsoA A x₀) = -4 * f A - 15 * f x₀ ^ 2 := by
      simp [twoIsoA, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    have hB' : f (twoIsoB A B x₀) = f B - 7 * f x₀ * (3 * f x₀ ^ 2 + f A) := by
      simp [twoIsoB, map_sub, map_add, map_mul, map_pow]
    rw [show u = xE + f (3 * x₀ ^ 2 + A) / (xE - f x₀) from rfl,
      show v = yE * (1 - f (3 * x₀ ^ 2 + A) / (xE - f x₀) ^ 2) from rfl, h3, hA', hB']
    exact twoIso_on_curve hrf hE_eq hxd
  let mapP : Polynomial ℚ →+* E.FunctionField := Polynomial.eval₂RingHom f u
  have hev : E'.polynomial.eval₂ mapP v = 0 := by
    have hpoly : E'.polynomial = Polynomial.X ^ 2 -
        Polynomial.C (Polynomial.X ^ 3 + Polynomial.C (twoIsoA A x₀) * Polynomial.X +
          Polynomial.C (twoIsoB A B x₀)) := by
      simp [WeierstrassCurve.Affine.polynomial, E', VeluStrip.shortCurve]
    rw [hpoly, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, sub_eq_zero]
    simpa [mapP] using huv_eq
  let ψ : E'.CoordinateRing →+* E.FunctionField := AdjoinRoot.lift mapP v hev
  have hψ_inj : Function.Injective ψ := by
    have hu_tr : Transcendental ℚ u := rat_add_inv_transcendental hxE_tr (3 * x₀ ^ 2 + A) x₀
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective z
    obtain ⟨a, b, hab⟩ : ∃ a b : Polynomial ℚ,
        AdjoinRoot.mk E'.polynomial r =
          AdjoinRoot.mk E'.polynomial (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
      have hpoly : E'.polynomial = Polynomial.X ^ 2 -
          Polynomial.C (Polynomial.X ^ 3 + Polynomial.C (twoIsoA A x₀) * Polynomial.X +
            Polynomial.C (twoIsoB A B x₀)) := by
        simp [WeierstrassCurve.Affine.polynomial, E', VeluStrip.shortCurve]
      have hmon : E'.polynomial.Monic := by
        rw [hpoly]; exact Polynomial.monic_X_pow_sub_C _ (by decide)
      have hdeg2 : E'.polynomial.natDegree = 2 := by
        rw [hpoly, Polynomial.natDegree_X_pow_sub_C]
      refine ⟨(r %ₘ E'.polynomial).coeff 0, (r %ₘ E'.polynomial).coeff 1, ?_⟩
      have hmod : AdjoinRoot.mk E'.polynomial r =
          AdjoinRoot.mk E'.polynomial (r %ₘ E'.polynomial) := by
        rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
        exact ⟨r /ₘ E'.polynomial, by
          linear_combination (Polynomial.modByMonic_add_div r E'.polynomial).symm⟩
      rw [hmod]; congr 1
      have hlt : (r %ₘ E'.polynomial).natDegree ≤ 1 := by
        have hne1 : E'.polynomial ≠ 1 := fun h1 => by
          rw [h1, Polynomial.natDegree_one] at hdeg2; omega
        have := Polynomial.natDegree_modByMonic_lt r hmon hne1
        omega
      conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hlt]
      ring
    rw [hab] at hz ⊢
    change ψ (AdjoinRoot.of E'.polynomial a + AdjoinRoot.of E'.polynomial b *
      AdjoinRoot.root E'.polynomial) = 0 at hz
    have hψeq : Polynomial.aeval u a + Polynomial.aeval u b * v = 0 := by
      have hz' : mapP a + mapP b * v = 0 := by
        simpa only [ψ, map_add, map_mul, AdjoinRoot.lift_of, AdjoinRoot.lift_root] using hz
      simpa only [mapP, Polynomial.coe_eval₂RingHom, Polynomial.aeval_def] using hz'
    have hab0 : a = 0 ∧ b = 0 := by
      by_cases hb : b = 0
      · subst hb; simp at hψeq
        exact ⟨by by_contra ha; exact hu_tr ⟨a, ha, hψeq⟩, rfl⟩
      · exfalso
        have hsq : Polynomial.aeval u (a ^ 2 - b ^ 2 * (Polynomial.X ^ 3 +
            Polynomial.C (twoIsoA A x₀) * Polynomial.X +
            Polynomial.C (twoIsoB A B x₀))) = 0 := by
          simp only [map_sub, map_pow, map_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C]
          rw [show (algebraMap ℚ E.FunctionField) (twoIsoA A x₀) = f (twoIsoA A x₀) from rfl,
            show (algebraMap ℚ E.FunctionField) (twoIsoB A B x₀) = f (twoIsoB A B x₀) from rfl,
            ← huv_eq]
          linear_combination (Polynomial.aeval u a - Polynomial.aeval u b * v) * hψeq
        have hp0 : a ^ 2 - b ^ 2 * (Polynomial.X ^ 3 +
            Polynomial.C (twoIsoA A x₀) * Polynomial.X +
            Polynomial.C (twoIsoB A B x₀)) = 0 := by
          by_contra hne; exact hu_tr ⟨_, hne, hsq⟩
        have hcube_deg : (Polynomial.X ^ 3 + Polynomial.C (twoIsoA A x₀) * Polynomial.X +
            Polynomial.C (twoIsoB A B x₀) : Polynomial ℚ).natDegree = 3 := by
          have hlt : (Polynomial.C (twoIsoA A x₀) * Polynomial.X +
              Polynomial.C (twoIsoB A B x₀) : Polynomial ℚ).degree <
              (Polynomial.X ^ 3 : Polynomial ℚ).degree := by
            have hd : (Polynomial.C (twoIsoA A x₀) * Polynomial.X +
                Polynomial.C (twoIsoB A B x₀) : Polynomial ℚ).natDegree ≤ 1 :=
              (Polynomial.natDegree_add_le _ _).trans (max_le
                (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
            exact (Polynomial.natDegree_le_iff_degree_le.mp hd).trans_lt (by
              rw [Polynomial.degree_X_pow]; norm_num)
          rw [show Polynomial.X ^ 3 + Polynomial.C (twoIsoA A x₀) * Polynomial.X +
              Polynomial.C (twoIsoB A B x₀) = Polynomial.X ^ 3 +
              (Polynomial.C (twoIsoA A x₀) * Polynomial.X + Polynomial.C (twoIsoB A B x₀)) by ring,
            Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]
        have ha_eq : a ^ 2 = b ^ 2 * (Polynomial.X ^ 3 + Polynomial.C (twoIsoA A x₀) *
            Polynomial.X + Polynomial.C (twoIsoB A B x₀)) := sub_eq_zero.mp hp0
        have ha_ne : a ≠ 0 := fun ha0 => by
          rw [ha0, zero_pow two_ne_zero] at ha_eq
          have hcn : (Polynomial.X ^ 3 + Polynomial.C (twoIsoA A x₀) * Polynomial.X +
              Polynomial.C (twoIsoB A B x₀) : Polynomial ℚ) ≠ 0 := fun h0 => by
            rw [h0, Polynomial.natDegree_zero] at hcube_deg; omega
          exact (mul_ne_zero (pow_ne_zero 2 hb) hcn) ha_eq.symm
        have hdeg := congrArg Polynomial.natDegree ha_eq
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul (pow_ne_zero 2 hb) (fun h0 => by
            rw [h0, Polynomial.natDegree_zero] at hcube_deg; omega),
          Polynomial.natDegree_pow, hcube_deg] at hdeg
        omega
    rw [hab0.1, hab0.2]; simp
  let φ : E'.FunctionField →+* E.FunctionField := IsFractionRing.lift hψ_inj
  refine { toRingHom := φ, commutes' := fun q => ?_ }
  change (IsFractionRing.lift hψ_inj) (algebraMap E'.CoordinateRing E'.FunctionField
    (AdjoinRoot.of E'.polynomial (Polynomial.C q))) = f q
  rw [IsFractionRing.lift_algebraMap]
  change ψ (AdjoinRoot.of E'.polynomial (Polynomial.C q)) = f q
  simp [ψ, mapP]

private noncomputable def shortCurveFFEquiv {A₁ B₁ A₂ B₂ : ℚ} (hA : A₁ = A₂) (hB : B₁ = B₂) :
    (VeluStrip.shortCurve A₁ B₁).toAffine.FunctionField →ₐ[ℚ]
    (VeluStrip.shortCurve A₂ B₂).toAffine.FunctionField := by
  subst hA; subst hB; exact AlgHom.id ℚ _

/-- `E(ℚ)` is finite iff `E'(ℚ)` is finite (via `twoIsoFuncFieldHom` and its dual). -/
theorem twoIso_finite_iff {A B x₀ : ℚ}
    (hAlgHomFin : ∀ {A₁ B₁ A₂ B₂ : ℚ}
      [(VeluStrip.shortCurve A₁ B₁).IsElliptic] [(VeluStrip.shortCurve A₂ B₂).IsElliptic],
      ((VeluStrip.shortCurve A₁ B₁).toAffine.FunctionField →ₐ[ℚ]
        (VeluStrip.shortCurve A₂ B₂).toAffine.FunctionField) →
      Finite (VeluStrip.shortCurve A₂ B₂).toAffine.Point →
      Finite (VeluStrip.shortCurve A₁ B₁).toAffine.Point)
    (hΔ : shortDisc A B ≠ 0) (hroot : x₀ ^ 3 + A * x₀ + B = 0) :
    Finite (VeluStrip.shortCurve A B).toAffine.Point ↔
    Finite (VeluStrip.shortCurve (twoIsoA A x₀) (twoIsoB A B x₀)).toAffine.Point := by
  have hΔ' := twoIso_disc_ne_zero hΔ hroot
  have : (VeluStrip.shortCurve A B).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, VeluStrip.shortCurve_Δ]; exact hΔ
  have : (VeluStrip.shortCurve (twoIsoA A x₀) (twoIsoB A B x₀)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, VeluStrip.shortCurve_Δ]; exact hΔ'
  have : (VeluStrip.shortCurve ((2 : ℚ) ^ 4 * A) ((2 : ℚ) ^ 6 * B)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, VeluStrip.shortCurve_Δ]
    exact (shortDisc_scale (by norm_num : (2 : ℚ) ≠ 0)).mpr hΔ
  constructor
  · intro hfin
    exact hAlgHomFin (twoIsoFuncFieldHom hroot) hfin
  · intro hfin'
    let hdual := (twoIsoFuncFieldHom (twoIso_dual_root hroot)).comp
      (shortCurveFFEquiv (twoIso_dual_A A x₀).symm (twoIso_dual_B hroot).symm)
    have hfin2 : Finite (VeluStrip.shortCurve ((2 : ℚ) ^ 4 * A) ((2 : ℚ) ^ 6 * B)).toAffine.Point :=
      hAlgHomFin hdual hfin'
    exact Finite.of_injective (scalePt (by norm_num : (2 : ℚ) ≠ 0))
      (scalePt_injective (A := A) (B := B) (by norm_num : (2 : ℚ) ≠ 0))

/-! ## Point Map `twoIsoPt` & Doubling Compatibility -/

noncomputable def twoIsoPt {A B x₀ : ℚ} (hΔ : shortDisc A B ≠ 0)
    (hroot : x₀ ^ 3 + A * x₀ + B = 0)
    (P : (VeluStrip.shortCurve A B).toAffine.Point) :
    (VeluStrip.shortCurve (twoIsoA A x₀) (twoIsoB A B x₀)).toAffine.Point :=
  match P with
  | .zero => 0
  | .some x y hns =>
    if hx : x = x₀ then 0
    else .some (twoIsoX A x₀ x) (twoIsoY A x₀ x y)
      (twoIso_ns_of_ne hΔ hroot ((VeluStrip.shortCurve_equation_iff ..).mp hns.1) hx)

lemma twoIsoPt_eq_zero_iff {A B x₀ : ℚ} (hΔ : shortDisc A B ≠ 0)
    (hroot : x₀ ^ 3 + A * x₀ + B = 0)
    (P : (VeluStrip.shortCurve A B).toAffine.Point) :
    twoIsoPt hΔ hroot P = 0 ↔
      P = 0 ∨ ∃ hns : (VeluStrip.shortCurve A B).toAffine.Nonsingular x₀ 0, P = .some x₀ 0 hns := by
  cases P with
  | zero => simp [twoIsoPt]; rfl
  | some x y hns =>
    unfold twoIsoPt
    by_cases hx : x = x₀
    · subst hx
      have heq := (VeluStrip.shortCurve_equation_iff ..).mp hns.1
      have hy : y = 0 := by unfold shortEq at heq; nlinarith
      subst hy; simp [hns]
    · simp only [hx, ↓reduceDIte, WeierstrassCurve.Affine.Point.some_ne_zero, false_iff, not_or]
      refine ⟨fun h => absurd h (by simp), ?_⟩
      rintro ⟨hns', heq⟩
      exact hx ((WeierstrassCurve.Affine.Point.some.injEq ..).mp heq).1

lemma twoIsoPt_two_nsmul {A B x₀ : ℚ} (hΔ : shortDisc A B ≠ 0)
    (hroot : x₀ ^ 3 + A * x₀ + B = 0)
    (P : (VeluStrip.shortCurve A B).toAffine.Point) :
    twoIsoPt hΔ hroot ((2 : ℕ) • P) = (2 : ℕ) • twoIsoPt hΔ hroot P := by
  rw [two_nsmul, two_nsmul]
  cases P with
  | zero => simp [twoIsoPt]; rfl
  | some x y hns =>
    have e1 : y ^ 2 = x ^ 3 + A * x + B := (VeluStrip.shortCurve_equation_iff ..).mp hns.1
    have hB : B = -x₀ ^ 3 - A * x₀ := by linarith
    by_cases hx : x = x₀
    · subst x
      have hy : y = 0 := by nlinarith
      subst hy
      have h0 : (WeierstrassCurve.Affine.Point.some x₀ 0 hns :
          (VeluStrip.shortCurve A B).toAffine.Point) + .some x₀ 0 hns = 0 :=
        WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [VeluStrip.shortCurve_negY]; ring)
      rw [h0]; simp [twoIsoPt]
    · have hd : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
      by_cases hy0 : y = 0
      · subst hy0
        have h0 : (WeierstrassCurve.Affine.Point.some x 0 hns :
            (VeluStrip.shortCurve A B).toAffine.Point) + .some x 0 hns = 0 :=
          WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [VeluStrip.shortCurve_negY]; ring)
        have hY0 : twoIsoY A x₀ x 0 = 0 := by unfold twoIsoY; ring
        have h0' : twoIsoPt hΔ hroot (.some x 0 hns) + twoIsoPt hΔ hroot (.some x 0 hns) = 0 := by
          unfold twoIsoPt; simp only [hx, ↓reduceDIte]
          exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
            rw [VeluStrip.shortCurve_negY, hY0]; ring)
        rw [h0, h0']; rfl
      · have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy0
        let l := (3 * x ^ 2 + A) / (2 * y)
        let x₃ := l ^ 2 - 2 * x
        let y₃ := -l * (x₃ - x) - y
        have hslope_val : (VeluStrip.shortCurve A B).toAffine.slope x x y y = l := by
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by rw [VeluStrip.shortCurve_negY]; intro h; exact hy0 (by linarith))]
          simp only [WeierstrassCurve.Affine.negY, VeluStrip.shortCurve]
          dsimp only [l]; field_simp [hy0]; ring
        have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne (W := (VeluStrip.shortCurve A B).toAffine)
          (h₁ := hns) (h₂ := hns) (by rw [VeluStrip.shortCurve_negY]; intro h; exact hy0 (by linarith))
        have hx3_eq_add : x₃ = (VeluStrip.shortCurve A B).toAffine.addX x x
            ((VeluStrip.shortCurve A B).toAffine.slope x x y y) := by
          rw [hslope_val]; simp only [WeierstrassCurve.Affine.addX, VeluStrip.shortCurve]
          dsimp only [x₃]; ring
        have hy3_eq_add : y₃ = (VeluStrip.shortCurve A B).toAffine.addY x x y
            ((VeluStrip.shortCurve A B).toAffine.slope x x y y) := by
          rw [hslope_val]; simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, VeluStrip.shortCurve]
          dsimp only [x₃, y₃]; ring
        have hns3 : (VeluStrip.shortCurve A B).toAffine.Nonsingular x₃ y₃ := by
          rw [hx3_eq_add, hy3_eq_add]
          exact (VeluStrip.shortCurve A B).toAffine.nonsingular_add hns hns
            (fun h => hy0 (by rw [VeluStrip.shortCurve_negY] at h; linarith))
        have hadd' : (WeierstrassCurve.Affine.Point.some x y hns :
            (VeluStrip.shortCurve A B).toAffine.Point) + .some x y hns = .some x₃ y₃ hns3 := by
          rw [hadd]; simp only [WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨hx3_eq_add.symm, hy3_eq_add.symm⟩
        have hx3_d : x₃ - x₀ = ((x - x₀) ^ 2 - (3 * x₀ ^ 2 + A)) ^ 2 / (4 * y ^ 2) := by
          dsimp only [x₃, l]; rw [hB] at e1
          have h4y : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
          rw [div_pow, h4y]
          field_simp [hy0]
          linear_combination -4 * (2 * x + x₀) * e1
        rw [hadd']
        unfold twoIsoPt; simp only [hx, ↓reduceDIte]
        by_cases hker : (x - x₀) ^ 2 = 3 * x₀ ^ 2 + A
        · have hx3_eq : x₃ = x₀ := by
            have : x₃ - x₀ = 0 := by rw [hx3_d, hker, sub_self, zero_pow two_ne_zero, zero_div]
            linarith
          have hY0 : twoIsoY A x₀ x y = 0 := by
            unfold twoIsoY; rw [← hker, div_self (pow_ne_zero 2 hd), sub_self, mul_zero]
          simp only [hx3_eq, ↓reduceDIte]
          symm
          exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
            rw [VeluStrip.shortCurve_negY, hY0]; ring)
        · have hker_ne : (x - x₀) ^ 2 - (3 * x₀ ^ 2 + A) ≠ 0 := sub_ne_zero.mpr hker
          have hx3_ne : x₃ ≠ x₀ := fun h0 => by
            have hdiv : ((x - x₀) ^ 2 - (3 * x₀ ^ 2 + A)) ^ 2 / (4 * y ^ 2) = 0 := by
              rw [← hx3_d, h0, sub_self]
            exact div_ne_zero (pow_ne_zero 2 hker_ne)
              (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)) hdiv
          have hYne : twoIsoY A x₀ x y ≠ 0 := by
            unfold twoIsoY; refine mul_ne_zero hy0 fun h0 => hker ?_
            exact ((div_eq_one_iff_eq (pow_ne_zero 2 hd)).mp (by linarith)).symm
          simp only [hx3_ne, ↓reduceDIte]
          have hYneg_ne : twoIsoY A x₀ x y ≠
              (VeluStrip.shortCurve (twoIsoA A x₀) (twoIsoB A B x₀)).toAffine.negY
                (twoIsoX A x₀ x) (twoIsoY A x₀ x y) := by
            rw [VeluStrip.shortCurve_negY]; intro h; exact hYne (by linarith)
          rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hYneg_ne,
            WeierstrassCurve.Affine.Point.some.injEq,
            WeierstrassCurve.Affine.slope_of_Y_ne rfl hYneg_ne]
          simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
            WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
            VeluStrip.shortCurve, mul_zero, zero_mul, add_zero, sub_zero, sub_neg_eq_add]
          rw [show twoIsoY A x₀ x y + twoIsoY A x₀ x y = 2 * twoIsoY A x₀ x y by ring]
          set t : ℚ := x - x₀
          set b : ℚ := 3 * x₀ ^ 2 + A
          set w : ℚ := t ^ 2 - b
          set f₀ : ℚ := t ^ 2 + 3 * x₀ * t + b
          have hAx : A = b - 3 * x₀ ^ 2 := by dsimp only [b]; ring
          have hxx : x = x₀ + t := by dsimp only [t]; ring
          have hy2 : y ^ 2 = t * f₀ := by
            rw [hB] at e1; rw [e1, hAx, hxx]; dsimp only [f₀, b]; ring
          have hy4 : y ^ 4 = (t * f₀) ^ 2 := by linear_combination (y ^ 2 + t * f₀) * hy2
          have hy6 : y ^ 6 = (t * f₀) ^ 3 := by
            calc y ^ 6 = (y ^ 2) ^ 3 := by ring
              _ = (t * f₀) ^ 3 := by rw [hy2]
          have hy8 : y ^ 8 = (t * f₀) ^ 4 := by
            calc y ^ 8 = (y ^ 2) ^ 4 := by ring
              _ = (t * f₀) ^ 4 := by rw [hy2]
          have hL_eq : (3 * twoIsoX A x₀ x ^ 2 + twoIsoA A x₀) / (2 * twoIsoY A x₀ x y) =
              l + 2 * b * y / (t * w) := by
            have hX_t : twoIsoX A x₀ x = x₀ + t + b / t := by
              unfold twoIsoX; rw [show x - x₀ = t from rfl, show 3 * x₀ ^ 2 + A = b from rfl, hxx]
            have hY_t : twoIsoY A x₀ x y = y * w / t ^ 2 := by
              unfold twoIsoY
              rw [show x - x₀ = t from rfl, show 3 * x₀ ^ 2 + A = b from rfl]
              dsimp only [w]; field_simp [hd]
            have hA1_t : twoIsoA A x₀ = -4 * (b - 3 * x₀ ^ 2) - 15 * x₀ ^ 2 := by
              unfold twoIsoA; rw [hAx]
            have hl_t : l = (3 * (x₀ + t) ^ 2 + (b - 3 * x₀ ^ 2)) / (2 * y) := by
              dsimp only [l]; rw [hAx, hxx]
            rw [hX_t, hY_t, hA1_t, hl_t]
            field_simp [hy0, hd, hker_ne]
            rw [hy2]; dsimp only [w, f₀]; ring
          have hxe : twoIsoX A x₀ x₃ =
              ((3 * twoIsoX A x₀ x ^ 2 + twoIsoA A x₀) / (2 * twoIsoY A x₀ x y)) ^ 2 -
                twoIsoX A x₀ x - twoIsoX A x₀ x := by
            have hX_t : twoIsoX A x₀ x = x₀ + t + b / t := by
              unfold twoIsoX; rw [show x - x₀ = t from rfl, show 3 * x₀ ^ 2 + A = b from rfl, hxx]
            have hX3_t : twoIsoX A x₀ x₃ = x₀ + w ^ 2 / (4 * y ^ 2) + 4 * b * y ^ 2 / w ^ 2 := by
              unfold twoIsoX
              rw [show x₃ - x₀ = w ^ 2 / (4 * y ^ 2) from hx3_d,
                show x₃ = x₀ + w ^ 2 / (4 * y ^ 2) by linarith,
                show 3 * x₀ ^ 2 + A = b from rfl]
              field_simp [hy0, hker_ne]
            have hl_t : l = (3 * (x₀ + t) ^ 2 + (b - 3 * x₀ ^ 2)) / (2 * y) := by
              dsimp only [l]; rw [hAx, hxx]
            rw [hL_eq, hX3_t, hX_t, hl_t]
            field_simp [hy0, hd, hker_ne]
            have : y ^ 4 = (t * f₀) ^ 2 := hy4
            rw [this, hy2]; dsimp only [w, f₀]; ring
          have hye : twoIsoY A x₀ x₃ y₃ =
              -((3 * twoIsoX A x₀ x ^ 2 + twoIsoA A x₀) / (2 * twoIsoY A x₀ x y)) *
                (twoIsoX A x₀ x₃ - twoIsoX A x₀ x) - twoIsoY A x₀ x y := by
            have hX_t : twoIsoX A x₀ x = x₀ + t + b / t := by
              unfold twoIsoX; rw [show x - x₀ = t from rfl, show 3 * x₀ ^ 2 + A = b from rfl, hxx]
            have hY_t : twoIsoY A x₀ x y = y * w / t ^ 2 := by
              unfold twoIsoY
              rw [show x - x₀ = t from rfl, show 3 * x₀ ^ 2 + A = b from rfl]
              dsimp only [w]; field_simp [hd]
            have hX3_t : twoIsoX A x₀ x₃ = x₀ + w ^ 2 / (4 * y ^ 2) + 4 * b * y ^ 2 / w ^ 2 := by
              unfold twoIsoX
              rw [show x₃ - x₀ = w ^ 2 / (4 * y ^ 2) from hx3_d,
                show x₃ = x₀ + w ^ 2 / (4 * y ^ 2) by linarith,
                show 3 * x₀ ^ 2 + A = b from rfl]
              field_simp [hy0, hker_ne]
            have hl_t : l = (3 * (x₀ + t) ^ 2 + (b - 3 * x₀ ^ 2)) / (2 * y) := by
              dsimp only [l]; rw [hAx, hxx]
            have hY3_t : twoIsoY A x₀ x₃ y₃ =
                (-l * (w ^ 2 / (4 * y ^ 2) - t) - y) * (1 - 16 * b * y ^ 4 / w ^ 4) := by
              unfold twoIsoY
              have hy3_v : y₃ = -l * (x₃ - x) - y := rfl
              rw [hy3_v, show x₃ - x = w ^ 2 / (4 * y ^ 2) - t by dsimp only [t]; linarith,
                show x₃ - x₀ = w ^ 2 / (4 * y ^ 2) from hx3_d,
                show 3 * x₀ ^ 2 + A = b from rfl]
              congr 1; field_simp [hy0, hker_ne]; ring
            rw [hL_eq, hY3_t, hX3_t, hX_t, hY_t, hl_t]
            field_simp [hy0, hd, hker_ne]
            rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2]
            dsimp only [w, f₀]; ring
          exact ⟨hxe, by rw [← hxe, hye]; ring⟩

lemma twoIsoPt_two_pow_nsmul {A B x₀ : ℚ} (hΔ : shortDisc A B ≠ 0)
    (hroot : x₀ ^ 3 + A * x₀ + B = 0) (k : ℕ)
    (P : (VeluStrip.shortCurve A B).toAffine.Point) :
    twoIsoPt hΔ hroot ((2 ^ k) • P) = (2 ^ k) • twoIsoPt hΔ hroot P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_nsmul', twoIsoPt_two_nsmul, ih, ← mul_nsmul', ← pow_succ']

lemma twoIsoPt_order_two_pow {A B x₀ : ℚ} (hΔ : shortDisc A B ≠ 0)
    (hroot : x₀ ^ 3 + A * x₀ + B = 0) {r : ℕ} (hr : 2 ≤ r)
    {P : (VeluStrip.shortCurve A B).toAffine.Point}
    (hord : addOrderOf P = 2 ^ r)
    (hQ0 : ∃ hns : (VeluStrip.shortCurve A B).toAffine.Nonsingular x₀ 0,
      (2 ^ (r - 1)) • P = .some x₀ 0 hns) :
    addOrderOf (twoIsoPt hΔ hroot P) = 2 ^ (r - 1) := by
  obtain ⟨hns0, hQ0_eq⟩ := hQ0
  have hkill : (2 ^ (r - 1)) • twoIsoPt hΔ hroot P = 0 := by
    rw [← twoIsoPt_two_pow_nsmul, hQ0_eq]
    exact (twoIsoPt_eq_zero_iff hΔ hroot _).mpr (Or.inr ⟨hns0, rfl⟩)
  have hdvd : addOrderOf (twoIsoPt hΔ hroot P) ∣ 2 ^ (r - 1) :=
    addOrderOf_dvd_of_nsmul_eq_zero hkill
  have hne : (2 ^ (r - 2)) • twoIsoPt hΔ hroot P ≠ 0 := by
    rw [← twoIsoPt_two_pow_nsmul]; intro h0
    rcases (twoIsoPt_eq_zero_iff hΔ hroot _).mp h0 with hz | ⟨hns', hsq⟩
    · have hd := Nat.le_of_dvd (by positivity) (addOrderOf_dvd_of_nsmul_eq_zero hz)
      rw [hord] at hd
      have : 2 ^ (r - 2) < 2 ^ r := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    · have h2z : (2 ^ (r - 1)) • P = 0 := by
        rw [show 2 ^ (r - 1) = 2 * 2 ^ (r - 2) by
          rw [← pow_succ', show r - 2 + 1 = r - 1 by omega], mul_nsmul', hsq, two_nsmul]
        exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [VeluStrip.shortCurve_negY]; ring)
      have hd := Nat.le_of_dvd (by positivity) (addOrderOf_dvd_of_nsmul_eq_zero h2z)
      rw [hord] at hd
      have : 2 ^ (r - 1) < 2 ^ r := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
  obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hdvd
  by_cases hlt : j < r - 1
  · exfalso; apply hne
    have hjd : 2 ^ j ∣ 2 ^ (r - 2) := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨m, hm⟩ := hjd
    rw [hm, mul_comm, mul_nsmul', ← hjeq, addOrderOf_nsmul_eq_zero, nsmul_zero]
  · rw [hjeq, show j = r - 1 by omega]

/-! ## Exact `5`-Adic Valuation of `twoIso` on Multiplicative Curves -/

private lemma v5_shortJ_of_int {A B : ℤ} {n : ℕ} (hA : ¬ D5 1 A) (hdisc : V5Eq n (4 * A ^ 3 + 27 * B ^ 2)) :
    padicValRat 5 (1728 * (4 * (A : ℚ) ^ 3) / (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2)) = -(n : ℤ) := by
  have hnum_v : V5Eq 0 (1728 * (4 * A ^ 3)) := by
    have hc1 : V5Eq 0 (1728 : ℤ) := ⟨d5_zero_exp 1728, by norm_num [D5]⟩
    have hc4 : V5Eq 0 (4 : ℤ) := ⟨d5_zero_exp 4, by norm_num [D5]⟩
    have hA0 := v5Eq_zero_of_not_d5 hA
    have hA3 : V5Eq 0 (A ^ 3) := by convert v5Eq_mul (v5Eq_mul hA0 hA0) hA0 using 1; ring
    simpa using v5Eq_mul hc1 (v5Eq_mul hc4 hA3)
  have hnum_ne : ((1728 * (4 * A ^ 3) : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (fun h0 => hnum_v.2 (by rw [h0]; exact d5_zero _))
  have hden_ne : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (fun h0 => hdisc.2 (by rw [h0]; exact d5_zero _))
  rw [show 1728 * (4 * (A : ℚ) ^ 3) = ((1728 * (4 * A ^ 3) : ℤ) : ℚ) by push_cast; ring,
    show 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ℚ) by push_cast; ring,
    padicValRat.div hnum_ne hden_ne,
    padicValRat_five_int_eq hnum_v, padicValRat_five_int_eq hdisc]
  omega

/-- For a `5`-minimal integral multiplicative curve `E₀` (`n ≥ 1`), a `2`-torsion point
`Q₀ = (x₀, 0)` outside the node gives `n' = 2n`, while `Q₀` at the node gives `n = 2m` and `n' = m`! -/
theorem twoIso_mult_v5_step {A B x₀ r₀ c₀ : ℤ} {n : ℕ}
    (hA : ¬ D5 1 A) (hn : 1 ≤ n) (hdisc : V5Eq n (4 * A ^ 3 + 27 * B ^ 2))
    (hr0 : ¬ D5 1 r₀) (he : D5 (n + 1) (3 * r₀ ^ 2 + A))
    (hc0_eq : c₀ = r₀ ^ 3 + A * r₀ + B) (hc0 : V5Eq n c₀)
    (hroot : x₀ ^ 3 + A * x₀ + B = 0) :
    let A₁ : ℤ := -4 * A - 15 * x₀ ^ 2
    let B₁ : ℤ := B - 7 * x₀ * (3 * x₀ ^ 2 + A)
    ¬ D5 1 A₁ ∧
    ¬ D5 1 B₁ ∧
    (D5 1 (x₀ - r₀) → ∃ m : ℕ, 1 ≤ m ∧ n = 2 * m ∧ V5Eq m (4 * A₁ ^ 3 + 27 * B₁ ^ 2) ∧
      D5 1 (3 * x₀ ^ 2 + A₁) ∧ ¬ D5 1 x₀) ∧
    (¬ D5 1 (x₀ - r₀) → V5Eq (2 * n) (4 * A₁ ^ 3 + 27 * B₁ ^ 2) ∧
      D5 1 (3 * (-2 * x₀) ^ 2 + A₁) ∧ ¬ D5 1 (-2 * x₀)) := by
  have hsh := shifted_eq hc0_eq (show (0 : ℤ) ^ 2 = x₀ ^ 3 + A * x₀ + B by linarith)
  set δ := x₀ - r₀; set a := 3 * r₀; set e := 3 * r₀ ^ 2 + A
  have ha_ne : ¬ D5 1 a := fun h => hr0 (d5_one_of_three_mul h)
  have hb_eq : 3 * x₀ ^ 2 + A = 3 * δ ^ 2 + 2 * a * δ + e := by dsimp only [δ, a, e]; ring
  have hc_eq : -3 * x₀ ^ 2 - 4 * A = -(3 * x₀ ^ 2 + A) - 3 * A := by ring
  have hdisc1_id : -16 * (4 * (-4 * A - 15 * x₀ ^ 2) ^ 3 +
      27 * (B - 7 * x₀ * (3 * x₀ ^ 2 + A)) ^ 2) =
      256 * (3 * x₀ ^ 2 + A) * (-3 * x₀ ^ 2 - 4 * A) ^ 2 := by
    have hB : B = -x₀ ^ 3 - A * x₀ := by linarith
    rw [hB]; ring
  have h16_v : V5Eq 0 (-16 : ℤ) := ⟨by simp [D5], by norm_num [D5]⟩
  have h256_v : V5Eq 0 (256 : ℤ) := ⟨by simp [D5], by norm_num [D5]⟩
  have hB_ne : ¬ D5 1 B := fun hB5 => hA (by
    have h1 : D5 1 (4 * A ^ 3 + 27 * B ^ 2) := d5_of_le hn hdisc.1
    have hB_ne_1 : D5 1 (27 * B ^ 2) := d5_mul (d5_zero_exp 27) (d5_of_le (j := 1) (by omega) (d5_pow hB5 2))
    have h3 : D5 1 (4 * A ^ 3) := by simpa using d5_sub h1 hB_ne_1
    have h4 : D5 1 (A ^ 3) := d5_cancel_left (⟨d5_zero_exp 4, by norm_num [D5]⟩ : V5Eq 0 4) h3
    simpa [D5] using (show Prime (5 : ℤ) by norm_num).dvd_of_dvd_pow (by simpa [D5] using h4))
  by_cases hδ : D5 1 δ
  · -- Case 1: `Q₀` at the node ⇒ `n = 2 * m`, `V5Eq m (4 * A₁^3 + 27 * B₁^2)`!
    have hδ_ne : δ ≠ 0 := fun h0 => hc0.2 (by
      have : c₀ = 0 := by rw [h0] at hsh; linarith
      rw [this]; exact d5_zero _)
    obtain ⟨m, hm⟩ := v5Eq_of_ne_zero hδ_ne
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      exact hm.2 (hm0 ▸ hδ)
    have haδ2 : V5Eq (2 * m) (a * δ ^ 2) := by
      simpa [sq, two_mul] using v5Eq_mul (v5Eq_zero_of_not_d5 ha_ne) (v5Eq_mul hm hm)
    have hδ_sum : V5Eq (2 * m) (δ ^ 3 + a * δ ^ 2) :=
      v5Eq_add_right (j := 2 * m) (k := 2 * m + 1) (by omega) (d5_of_le (j := 2 * m + 1) (by omega) (d5_pow hm.1 3)) haδ2
    have hc_sum : V5Eq n (e * δ + c₀) :=
      v5Eq_add_right (j := n) (k := n + 1) (by omega) (d5_of_le (j := n + 1) (by omega) (d5_mul he hm.1)) hc0
    have h2mn : 2 * m = n := by
      have heq0 : δ ^ 3 + a * δ ^ 2 = -(e * δ + c₀) := by linarith
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hδ_sum.2 (heq0 ▸ d5_neg (d5_of_le (j := 2 * m + 1) (by omega) hc_sum.1))
      · exact hc_sum.2 (by
          have : e * δ + c₀ = -(δ ^ 3 + a * δ ^ 2) := by linarith
          rw [this]; exact d5_neg (d5_of_le (j := n + 1) (by omega) hδ_sum.1))
    have hb_v : V5Eq m (3 * x₀ ^ 2 + A) := by
      rw [hb_eq]
      have h2aδ : V5Eq m (2 * a * δ) := by
        simpa [mul_assoc] using v5Eq_two_mul (v5Eq_mul (v5Eq_zero_of_not_d5 ha_ne) hm)
      have hrest : D5 (m + 1) (3 * δ ^ 2 + e) :=
        d5_add (by simpa using d5_mul (d5_zero_exp 3) (d5_of_le (j := m + 1) (by omega) (d5_pow hm.1 2)))
          (d5_of_le (j := m + 1) (by omega) he)
      convert v5Eq_add_left (j := m) (k := m + 1) (by omega) h2aδ hrest using 1; ring
    have hc_ne : ¬ D5 1 (-3 * x₀ ^ 2 - 4 * A) := fun h => hA (by
      have h3A : D5 1 (3 * A) := by
        have := d5_sub (d5_neg h) (d5_of_le hm1 hb_v.1)
        convert this using 1; ring
      exact d5_one_of_three_mul h3A)
    have hrhs_v : V5Eq m (256 * (3 * x₀ ^ 2 + A) * (-3 * x₀ ^ 2 - 4 * A) ^ 2) := by
      have hcv := v5Eq_zero_of_not_d5 hc_ne
      simpa [sq, mul_assoc] using v5Eq_mul (v5Eq_mul h256_v hb_v) (v5Eq_mul hcv hcv)
    have hdisc1_v : V5Eq m (4 * (-4 * A - 15 * x₀ ^ 2) ^ 3 +
        27 * (B - 7 * x₀ * (3 * x₀ ^ 2 + A)) ^ 2) := by
      constructor
      · exact d5_cancel_left h16_v (by
          rw [show 0 + m = m by omega, mul_comm (-16) _, ← mul_comm (-16) _, hdisc1_id]
          exact hrhs_v.1)
      · intro h; exact hrhs_v.2 (by rw [← hdisc1_id]; simpa using d5_mul h16_v.1 h)
    have hA1_ne : ¬ D5 1 (-4 * A - 15 * x₀ ^ 2) := fun h => hA (by
      have h4A : D5 1 (4 * A) := by
        have := d5_add h (d5_mul (d5_zero_exp (3 * x₀ ^ 2)) (by norm_num [D5] : D5 1 (5 : ℤ)))
        convert d5_neg this using 1; ring
      exact d5_cancel_left (⟨d5_zero_exp 4, by norm_num [D5]⟩ : V5Eq 0 4) (by simpa using h4A))
    have hB1_ne : ¬ D5 1 (B - 7 * x₀ * (3 * x₀ ^ 2 + A)) := fun h => hB_ne (by
      have : D5 1 (7 * x₀ * (3 * x₀ ^ 2 + A)) :=
        d5_mul (d5_zero_exp (7 * x₀)) (d5_of_le hm1 hb_v.1)
      simpa using d5_add h this)
    have hx0_ne : ¬ D5 1 x₀ := fun h => hr0 (by
      have : r₀ = x₀ - δ := by dsimp only [δ]; ring
      rw [this]; exact d5_sub h hδ)
    refine ⟨hA1_ne, hB1_ne, fun _ => ⟨m, hm1, h2mn.symm, hdisc1_v, ?_, hx0_ne⟩, fun hn => absurd hδ hn⟩
    have : 3 * x₀ ^ 2 + (-4 * A - 15 * x₀ ^ 2) = -4 * (3 * x₀ ^ 2 + A) := by ring
    rw [this]; exact d5_mul (d5_zero_exp (-4)) (d5_of_le hm1 hb_v.1)
  · -- Case 2: `Q₀` off the node ⇒ `V5Eq (2 * n) (4 * A₁^3 + 27 * B₁^2)`!
    have hδa_n : D5 n (δ + a) := by
      have h1 : D5 n (δ ^ 2 * (δ + a)) := by
        have : δ ^ 2 * (δ + a) = -(e * δ + c₀) := by linarith
        rw [this]; exact d5_neg (d5_add (d5_of_le (j := n) (by omega) (d5_mul he (d5_zero_exp δ))) hc0.1)
      have hδ2_v : V5Eq 0 (δ ^ 2) := by
        have h0 := v5Eq_zero_of_not_d5 hδ
        convert v5Eq_mul h0 h0 using 1; ring
      exact d5_cancel_left hδ2_v (by simpa using h1)
    have hx0_2r : D5 n (x₀ + 2 * r₀) := by convert hδa_n using 1; dsimp only [δ, a]; ring
    have hb_ne : ¬ D5 1 (3 * x₀ ^ 2 + A) := fun hb1 => by
      have h1 : D5 1 (3 * (x₀ ^ 2 - r₀ ^ 2)) := by
        have : 3 * (x₀ ^ 2 - r₀ ^ 2) = (3 * x₀ ^ 2 + A) - e := by dsimp only [e]; ring
        rw [this]; exact d5_sub hb1 (d5_of_le (j := 1) (by omega) he)
      have hz := d5_one_iff_zmod.mp h1; push_cast at hz
      have hx0z : (x₀ : ZMod 5) = -2 * (r₀ : ZMod 5) := by
        have := d5_one_iff_zmod.mp (d5_of_le hn hx0_2r); push_cast at this; linear_combination this
      rw [hx0z] at hz
      have h9 : (9 : ZMod 5) * (r₀ : ZMod 5) ^ 2 = 0 := by linear_combination hz
      exact hr0 (d5_one_iff_zmod.mpr (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h9).resolve_left (by decide))))
    have hc_v : V5Eq n (-3 * x₀ ^ 2 - 4 * A) := by
      have horig : -16 * (4 * A ^ 3 + 27 * B ^ 2) = 16 * (3 * x₀ ^ 2 + A) ^ 2 * (-3 * x₀ ^ 2 - 4 * A) := by
        have hB : B = -x₀ ^ 3 - A * x₀ := by linarith
        rw [hB]; ring
      have h16b2 : V5Eq 0 (16 * (3 * x₀ ^ 2 + A) ^ 2) := by
        have h16p : V5Eq 0 (16 : ℤ) := ⟨by simp [D5], by norm_num [D5]⟩
        have hbv := v5Eq_zero_of_not_d5 hb_ne
        simpa [sq] using v5Eq_mul h16p (v5Eq_mul hbv hbv)
      have hlhs_v : V5Eq n (16 * (3 * x₀ ^ 2 + A) ^ 2 * (-3 * x₀ ^ 2 - 4 * A)) := by
        rw [← horig]; simpa using v5Eq_mul h16_v hdisc
      exact ⟨d5_cancel_left h16b2 (by simpa using hlhs_v.1),
        fun h => hlhs_v.2 (by simpa using d5_mul h16b2.1 h)⟩
    have hrhs_v : V5Eq (2 * n) (256 * (3 * x₀ ^ 2 + A) * (-3 * x₀ ^ 2 - 4 * A) ^ 2) := by
      simpa [sq, two_mul, mul_assoc] using
        v5Eq_mul (v5Eq_mul h256_v (v5Eq_zero_of_not_d5 hb_ne)) (v5Eq_mul hc_v hc_v)
    have hdisc1_v : V5Eq (2 * n) (4 * (-4 * A - 15 * x₀ ^ 2) ^ 3 +
        27 * (B - 7 * x₀ * (3 * x₀ ^ 2 + A)) ^ 2) :=
      ⟨d5_cancel_left h16_v (by rw [show 0 + 2 * n = 2 * n by omega, hdisc1_id]; exact hrhs_v.1),
       fun h => hrhs_v.2 (by rw [← hdisc1_id]; simpa using d5_mul h16_v.1 h)⟩
    have hA1_ne : ¬ D5 1 (-4 * A - 15 * x₀ ^ 2) := fun h => hA (by
      have h4A : D5 1 (4 * A) := by
        have := d5_add h (d5_mul (d5_zero_exp (3 * x₀ ^ 2)) (by norm_num [D5] : D5 1 (5 : ℤ)))
        convert d5_neg this using 1; ring
      exact d5_cancel_left (⟨d5_zero_exp 4, by norm_num [D5]⟩ : V5Eq 0 4) (by simpa using h4A))
    have hB1_ne : ¬ D5 1 (B - 7 * x₀ * (3 * x₀ ^ 2 + A)) := fun h => by
      have hB1_eq : B - 7 * x₀ * (3 * x₀ ^ 2 + A) = -22 * x₀ ^ 3 - 8 * A * x₀ := by linarith
      have hx0_z : (x₀ : ZMod 5) = -2 * (r₀ : ZMod 5) := by
        have := d5_one_iff_zmod.mp (d5_of_le hn hx0_2r); push_cast at this; linear_combination this
      have hA_z : (A : ZMod 5) = -3 * (r₀ : ZMod 5) ^ 2 := by
        have := d5_one_iff_zmod.mp (d5_of_le (j := 1) (by omega) he)
        dsimp only [e] at this; push_cast at this; linear_combination this
      have hz := d5_one_iff_zmod.mp (hB1_eq ▸ h)
      push_cast at hz; rw [hx0_z, hA_z] at hz
      have h1 : (3 : ZMod 5) * (r₀ : ZMod 5) ^ 3 = 0 := by
        have h128 : (128 : ZMod 5) = 3 := by decide
        have h128r : (128 : ZMod 5) * (r₀ : ZMod 5) ^ 3 = 0 := by linear_combination hz
        rwa [h128] at h128r
      exact hr0 (d5_one_iff_zmod.mpr (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_left (by decide))))
    refine ⟨hA1_ne, hB1_ne, fun h => absurd h hδ, fun _ => ⟨hdisc1_v, ?_, ?_⟩⟩
    · have : 3 * (-2 * x₀) ^ 2 + (-4 * A - 15 * x₀ ^ 2) = -3 * x₀ ^ 2 - 4 * A := by ring
      rw [this]; exact d5_of_le hn hc_v.1
    · have hx0_ne : ¬ D5 1 x₀ := fun h => hr0 (by
        have h1 : D5 1 (2 * r₀) := by
          have := d5_sub (d5_of_le hn hx0_2r) h
          convert this using 1; ring
        exact d5_one_of_two_mul h1)
      exact fun h => hx0_ne (d5_one_of_two_mul (by simpa using d5_neg h))

/-- `twoIsoStep` preserves `5`-integrality of the curve and sends the node compatibly:
in Case 1 (`Q₀` at node) a `4`-torsion point `R` with `2R = Q₀` maps to a `2`-torsion point at the node;
in Case 2 (`Q₀` off node) any point `R` at the node maps to a point at the node! -/
theorem twoIso_mult_node_step {A B x₀ r₀ c₀ : ℤ} {n : ℕ}
    (hA : ¬ D5 1 A) (hn : 1 ≤ n) (hdisc : V5Eq n (4 * A ^ 3 + 27 * B ^ 2))
    (hr0 : ¬ D5 1 r₀) (he : D5 (n + 1) (3 * r₀ ^ 2 + A))
    (hc0_eq : c₀ = r₀ ^ 3 + A * r₀ + B) (hc0 : V5Eq n c₀)
    (hroot : x₀ ^ 3 + A * x₀ + B = 0)
    (hΔ : shortDisc (A : ℚ) (B : ℚ) ≠ 0) :
    let A₁ : ℤ := -4 * A - 15 * x₀ ^ 2
    let B₁ : ℤ := B - 7 * x₀ * (3 * x₀ ^ 2 + A)
    have hrootq : (x₀ : ℚ) ^ 3 + (A : ℚ) * (x₀ : ℚ) + (B : ℚ) = 0 := by exact_mod_cast hroot
    ∀ {r₁ c₁ : ℤ} {n₁ : ℕ}
      (hn1 : 1 ≤ n₁) (hr1 : ¬ D5 1 r₁) (he1 : D5 (n₁ + 1) (3 * r₁ ^ 2 + A₁))
      (hc1_eq : c₁ = r₁ ^ 3 + A₁ * r₁ + B₁) (hc1 : V5Eq n₁ c₁)
      (P : (intCurve A B).Point) {x y : ℤ}
      {hns : (intCurve A B).Nonsingular (x : ℚ) (y : ℚ)}
      (hP : P = .some (x : ℚ) (y : ℚ) hns) (hxne : x ≠ x₀)
      {x' y' : ℤ} {hns' : (VeluStrip.shortCurve (twoIsoA (A : ℚ) (x₀ : ℚ)) (twoIsoB (A : ℚ) (B : ℚ) (x₀ : ℚ))).toAffine.Nonsingular (x' : ℚ) (y' : ℚ)}
      (hP' : twoIsoPt hΔ hrootq P = .some (x' : ℚ) (y' : ℚ) hns'),
      ((D5 1 (x₀ - r₀) ∧ (x - x₀) ^ 2 = 3 * x₀ ^ 2 + A) → D5 1 (x' - r₁)) ∧
      ((¬ D5 1 (x₀ - r₀) ∧ D5 1 (x - r₀)) → D5 1 (x' - r₁)) := by
  intro A₁ B₁ hrootq r₁ c₁ n₁ hn1 hr1 he1 hc1_eq hc1 P x y hns hP hxne x' y' hns' hP'
  have hxy : (x' : ℚ) = twoIsoX (A : ℚ) (x₀ : ℚ) (x : ℚ) := by
    rw [hP] at hP'; unfold twoIsoPt at hP'
    have hxq : (x : ℚ) ≠ (x₀ : ℚ) := by exact_mod_cast hxne
    simp only [hxq, ↓reduceDIte] at hP'
    exact ((WeierstrassCurve.Affine.Point.some.injEq ..).mp hP').1.symm
  have huniq_node : ∀ u : ℤ, ¬ D5 1 u → D5 1 (3 * u ^ 2 + A₁) →
      D5 1 (u ^ 3 + A₁ * u + B₁) → D5 1 (u - r₁) := by
    intro u hu hdu hfu
    have h1 : D5 1 (3 * (u - r₁) * (u + r₁)) := by
      have : 3 * (u - r₁) * (u + r₁) = (3 * u ^ 2 + A₁) - (3 * r₁ ^ 2 + A₁) := by ring
      rw [this]; exact d5_sub hdu (d5_of_le (by omega) he1)
    have h2 : D5 1 ((u - r₁) ^ 2 * (u + 2 * r₁)) := by
      have : (u - r₁) ^ 2 * (u + 2 * r₁) =
          (u ^ 3 + A₁ * u + B₁) - (3 * r₁ ^ 2 + A₁) * (u - r₁) - c₁ := by
        rw [hc1_eq]; ring
      rw [this]
      exact d5_sub (d5_sub hfu (d5_mul (d5_of_le (by omega) he1) (d5_zero_exp _))) (d5_of_le hn1 hc1.1)
    by_contra hne
    have hup : D5 1 (u + r₁) := by
      have hz := d5_one_iff_zmod.mp h1; push_cast at hz
      have hnez : (u : ZMod 5) - r₁ ≠ 0 := mt (fun h => d5_one_iff_zmod.mpr (by push_cast; exact h)) hne
      rw [mul_assoc] at hz
      exact d5_one_iff_zmod.mpr (by
        push_cast
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by decide : (3 : ZMod 5) ≠ 0))).resolve_left hnez)
    have hu2r : D5 1 (u + 2 * r₁) := by
      have hz := d5_one_iff_zmod.mp h2; push_cast at hz
      have hnez : (u : ZMod 5) - r₁ ≠ 0 := mt (fun h => d5_one_iff_zmod.mpr (by push_cast; exact h)) hne
      exact d5_one_iff_zmod.mpr (by
        push_cast
        exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hnez))
    exact hr1 (by convert d5_sub hu2r hup using 1; ring)
  obtain ⟨hA1_ne, hB1_ne, hc1_case, hc2_case⟩ := twoIso_mult_v5_step hA hn hdisc hr0 he hc0_eq hc0 hroot
  constructor
  · rintro ⟨hδ, hker⟩
    obtain ⟨m, hm1, h2mn, hdisc1_v, hdu1, hnr1⟩ := hc1_case hδ
    have hux : D5 1 (x₀ - r₁) := huniq_node x₀ hnr1 hdu1 (by
      have : x₀ ^ 3 + A₁ * x₀ + B₁ = -12 * x₀ * (3 * x₀ ^ 2 + A) := by
        dsimp only [A₁, B₁]; linear_combination hroot
      rw [this]
      have hxb : D5 m (3 * x₀ ^ 2 + A) := by
        have hδ_ne : x₀ - r₀ ≠ 0 := fun h0 => hc0.2 (by
          have hsh := shifted_eq hc0_eq (show (0 : ℤ) ^ 2 = x₀ ^ 3 + A * x₀ + B by linarith)
          have : c₀ = 0 := by rw [h0] at hsh; linarith
          rw [this]; exact d5_zero _)
        obtain ⟨m', hm'⟩ := v5Eq_of_ne_zero hδ_ne
        have hm'1 : 1 ≤ m' := by
          by_contra h0; have hm0 : m' = 0 := by omega
          exact hm'.2 (hm0 ▸ hδ)
        have h2m' : 2 * m' = n := by
          have hsh := shifted_eq hc0_eq (show (0 : ℤ) ^ 2 = x₀ ^ 3 + A * x₀ + B by linarith)
          have ha_ne : ¬ D5 1 (3 * r₀) := fun h => hr0 (d5_one_of_three_mul h)
          have h1 : V5Eq (2 * m') ((x₀ - r₀) ^ 3 + 3 * r₀ * (x₀ - r₀) ^ 2) :=
            v5Eq_add_right (j := 2 * m') (k := 2 * m' + 1) (by omega)
              (d5_of_le (j := 2 * m' + 1) (by omega) (d5_pow hm'.1 3))
              (by simpa [sq, two_mul] using v5Eq_mul (v5Eq_zero_of_not_d5 ha_ne) (v5Eq_mul hm' hm'))
          have h2 : V5Eq n ((3 * r₀ ^ 2 + A) * (x₀ - r₀) + c₀) :=
            v5Eq_add_right (j := n) (k := n + 1) (by omega)
              (d5_of_le (j := n + 1) (by omega) (d5_mul he hm'.1)) hc0
          have heq0 : (x₀ - r₀) ^ 3 + 3 * r₀ * (x₀ - r₀) ^ 2 = -((3 * r₀ ^ 2 + A) * (x₀ - r₀) + c₀) := by linarith
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact h1.2 (heq0 ▸ d5_neg (d5_of_le (j := 2 * m' + 1) (by omega) h2.1))
          · exact h2.2 (by
              have : (3 * r₀ ^ 2 + A) * (x₀ - r₀) + c₀ = -((x₀ - r₀) ^ 3 + 3 * r₀ * (x₀ - r₀) ^ 2) := by linarith
              rw [this]; exact d5_neg (d5_of_le (j := n + 1) (by omega) h1.1))
        have hmeq : m' = m := by omega
        subst hmeq
        have : 3 * x₀ ^ 2 + A = 3 * (x₀ - r₀) ^ 2 + 6 * r₀ * (x₀ - r₀) + (3 * r₀ ^ 2 + A) := by ring
        rw [this]
        exact d5_add (d5_add (by simpa using d5_mul (d5_zero_exp 3) (d5_of_le (j := m') (by omega) (d5_pow hm'.1 2)))
          (by simpa using d5_mul (d5_zero_exp (6 * r₀)) hm'.1)) (d5_of_le (j := m') (by omega) he)
      exact d5_mul (d5_zero_exp (-12 * x₀)) (d5_of_le hm1 hxb))
    have hxq : (x' : ℚ) - (x₀ : ℚ) = 2 * ((x : ℚ) - (x₀ : ℚ)) := by
      rw [hxy]; unfold twoIsoX
      have hdq : (x : ℚ) - (x₀ : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxne)
      have hkq : ((x : ℚ) - (x₀ : ℚ)) ^ 2 = 3 * (x₀ : ℚ) ^ 2 + (A : ℚ) := by exact_mod_cast hker
      rw [← hkq]; field_simp [hdq]; ring
    have hxi : x' - x₀ = 2 * (x - x₀) := by exact_mod_cast hxq
    have hx_d : D5 1 (x - x₀) := by
      have : x - x₀ = (x - r₀) - (x₀ - r₀) := by ring
      rw [this]
      have h1 : D5 1 (x - r₀) := by
        -- From `y^2 = x^3 + A*x + B` and `(x - x₀)^2 = 3*x₀^2 + A`, `D5 1 (3*x₀^2 + A)` forces `D5 1 (x - x₀)`!
        have hb1 : D5 1 (3 * x₀ ^ 2 + A) := by
          have : 3 * x₀ ^ 2 + A = 3 * (x₀ - r₀) ^ 2 + 6 * r₀ * (x₀ - r₀) + (3 * r₀ ^ 2 + A) := by ring
          rw [this]; exact d5_add (d5_add (by simpa using d5_mul (d5_zero_exp 3) (d5_of_le (j := 1) (by omega) (d5_pow hδ 2)))
            (by simpa using d5_mul (d5_zero_exp (6 * r₀)) hδ)) (d5_of_le (j := 1) (by omega) he)
        have hx_x0 : D5 1 (x - x₀) := d5_one_of_sq (hker ▸ hb1)
        have : x - r₀ = (x - x₀) + (x₀ - r₀) := by ring
        rw [this]; exact d5_add hx_x0 hδ
      exact d5_sub h1 hδ
    have : x' - r₁ = (x' - x₀) + (x₀ - r₁) := by ring
    rw [this, hxi]; exact d5_add (d5_mul (d5_zero_exp 2) hx_d) hux
  · rintro ⟨hnd, hdx⟩
    obtain ⟨hdisc1_v, hdu1, hnr1⟩ := hc2_case hnd
    have hux : D5 1 (-2 * x₀ - r₁) := huniq_node (-2 * x₀) hnr1 hdu1 (by
      have := twoIso_dual_root hrootq
      have h0 : (-2 * x₀) ^ 3 + A₁ * (-2 * x₀) + B₁ = 0 := by
        dsimp only [A₁, B₁]; linear_combination hroot
      rw [h0]; exact d5_zero _)
    have heq := intCurve_equation_int hns
    have hxq : (x' : ℚ) + 2 * (x₀ : ℚ) = (y : ℚ) ^ 2 / ((x : ℚ) - (x₀ : ℚ)) ^ 2 := by
      rw [hxy]; unfold twoIsoX
      have hdq : (x : ℚ) - (x₀ : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxne)
      have heqq : (y : ℚ) ^ 2 = (x : ℚ) ^ 3 + (A : ℚ) * (x : ℚ) + (B : ℚ) := by exact_mod_cast heq
      rw [heqq]; have hBq0 : (B : ℚ) = -(x₀ : ℚ) ^ 3 - (A : ℚ) * (x₀ : ℚ) := by linarith
      rw [hBq0]; field_simp [hdq]; ring
    have hy1 : D5 1 y := d5_one_of_sq (by
      have hsh := shifted_eq hc0_eq heq
      rw [hsh]; exact d5_add (d5_add (d5_add
        (d5_of_le (j := 1) (by omega) (d5_pow hdx 3))
        (by simpa using d5_mul (d5_zero_exp (3 * r₀)) (d5_of_le (j := 1) (by omega) (d5_pow hdx 2))))
        (by simpa using d5_mul (d5_zero_exp (3 * r₀ ^ 2 + A)) hdx)) (d5_of_le hn hc0.1))
    have hdiff_ne : ¬ D5 1 (x - x₀) := fun h => hnd (by
      have : x₀ - r₀ = (x - r₀) - (x - x₀) := by ring
      rw [this]; exact d5_sub hdx h)
    have hmul : (x - x₀) ^ 2 * (x' + 2 * x₀) = y ^ 2 := by
      have hdq : (x : ℚ) - (x₀ : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hxne)
      have : ((x : ℚ) - (x₀ : ℚ)) ^ 2 * ((x' : ℚ) + 2 * (x₀ : ℚ)) = (y : ℚ) ^ 2 := by
        rw [hxq]; field_simp [hdq]
      exact_mod_cast this
    have hdv : V5Eq 0 ((x - x₀) ^ 2) := by
      have h0 := v5Eq_zero_of_not_d5 hdiff_ne
      convert v5Eq_mul h0 h0 using 1; ring
    have hx'2x0 : D5 1 (x' + 2 * x₀) := d5_cancel_left hdv (by
      rw [hmul]; exact d5_of_le (by omega) (d5_pow hy1 2))
    have : x' - r₁ = (x' + 2 * x₀) + (-2 * x₀ - r₁) := by ring
    rw [this]; exact d5_add hx'2x0 hux

end CoreHilbert
