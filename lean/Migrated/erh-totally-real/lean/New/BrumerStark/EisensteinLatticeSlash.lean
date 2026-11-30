import New.BrumerStark.EisensteinCuspLimit
import Lib.General.Analysis.HolomorphicIntegrals
import Lib.Adelic.QuotientMeasure.Basic

/-!
# The slash of the Hilbert Eisenstein lattice sum

Dasgupta–Kakde, *On constant terms of Eisenstein series*, (34)–(39), for
the pair (ψ,1). We evaluate the original sum on the fractional lattices
r × rD at the actual fractional-linear image of z. The determinant-one
completion maps its nonzero row orbits bijectively to the transformed
orbits. The signed character still reads the original first coordinate.
-/

noncomputable section

open NumberField FractionalIdeal Filter
open scoped NumberField nonZeroDivisors Classical Topology
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient DedekindZetaZeroFree.LargeSieve

namespace New.BrumerStark.EisensteinCusp

variable {F : Type} [Field F] [NumberField F]
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F
local notation "Emb" => F →+* ℝ

namespace CuspFrame

variable (M : CuspFrame F)

/-- Right multiplication of the original row by the cusp matrix, restricted
to the two fractional ideals and with the zero pair removed. -/
def changeRow (r : FIˣ) : PlaneRow r (r*M.D) ≃ PlaneRow (r*M.B) (r*M.H) := by
  let e := rowEquiv M.D M.column_ne r M.beta_mem M.delta_mem M.det_one
  have hJ : r * M.D / M.B = r * M.H := by simp only [H, div_eq_mul_inv, mul_assoc]
  have unmul (a b : F) : (a*M.α+b*M.γ)*M.δ - (a*M.β+b*M.δ)*M.γ = a ∧
      (a*M.β+b*M.δ)*M.α - (a*M.α+b*M.γ)*M.β = b := by
    constructor
    · linear_combination a*M.det_one
    · linear_combination b*M.det_one
  have mulun (u v : F) : (u*M.δ-v*M.γ)*M.α + (v*M.α-u*M.β)*M.γ = u ∧
      (u*M.δ-v*M.γ)*M.β + (v*M.α-u*M.β)*M.δ = v := by
    constructor
    · linear_combination u*M.det_one
    · linear_combination v*M.det_one
  let f (p : PlaneRow r (r*M.D)) : PlaneRow (r*M.B) (r*M.H) :=
    let t := e (⟨p.val.1,p.property.1⟩, ⟨p.val.2,p.property.2.1⟩)
    ⟨(t.1.val,t.2.val), t.1.property, hJ ▸ t.2.property, fun hz ↦ by
      have hu : p.val.1*M.α+p.val.2*M.γ = 0 := congrArg Prod.fst hz
      have hv : p.val.1*M.β+p.val.2*M.δ = 0 := congrArg Prod.snd hz
      have h := unmul p.val.1 p.val.2
      simp only [hu, hv, zero_mul, sub_zero] at h
      exact p.property.2.2 (Prod.ext h.1.symm h.2.symm)⟩
  let g (p : PlaneRow (r*M.B) (r*M.H)) : PlaneRow r (r*M.D) :=
    let t := e.symm (⟨p.val.1,p.property.1⟩, ⟨p.val.2, hJ.symm ▸ p.property.2.1⟩)
    ⟨(t.1.val,t.2.val), t.1.property, t.2.property, fun hz ↦ by
      have ha : p.val.1*M.δ-p.val.2*M.γ = 0 := congrArg Prod.fst hz
      have hb : p.val.2*M.α-p.val.1*M.β = 0 := congrArg Prod.snd hz
      have h := mulun p.val.1 p.val.2
      simp only [ha, hb, zero_mul, add_zero] at h
      exact p.property.2.2 (Prod.ext h.1.symm h.2.symm)⟩
  exact ⟨f, g, fun p ↦ Subtype.ext (Prod.ext (unmul p.val.1 p.val.2).1 (unmul p.val.1 p.val.2).2),
    fun p ↦ Subtype.ext (Prod.ext (mulun p.val.1 p.val.2).1 (mulun p.val.1 p.val.2).2)⟩

private theorem changeRow_val (r : FIˣ) (p : PlaneRow r (r*M.D)) : (M.changeRow r p).val =
    (p.val.1*M.α + p.val.2*M.γ, p.val.1*M.β + p.val.2*M.δ) := rfl

private theorem changeRow_symm_val (r : FIˣ) (p : PlaneRow (r*M.B) (r*M.H)) :
    ((M.changeRow r).symm p).val = (p.val.1*M.δ - p.val.2*M.γ, p.val.2*M.α - p.val.1*M.β) := rfl

/-- The cusp substitution is equivariant for the same diagonal congruence
units on both lattices. Thus no finite fibre multiplicities are introduced. -/
def changeOrbit (r : FIˣ) (U : Subgroup (𝓞 F)ˣ) :
    Quotient (rowRel U r (r*M.D)) ≃ Quotient (rowRel U (r*M.B) (r*M.H)) :=
  Quotient.congr (M.changeRow r) fun a b ↦ by
    constructor
    · rintro ⟨e,he,h₁,h₂⟩
      refine ⟨e,he,?_,?_⟩ <;> rw [changeRow_val, changeRow_val] <;> simp only [h₁,h₂] <;> ring
    · rintro ⟨e,he,h₁,h₂⟩
      have inv (p : PlaneRow r (r*M.D)) := (congrArg Subtype.val ((M.changeRow r).symm_apply_apply p)).symm.trans
        (M.changeRow_symm_val r (M.changeRow r p))
      refine ⟨e,he,?_,?_⟩
      · calc b.val.1 = _ := congrArg Prod.fst (inv b)
             _ = _ := by rw [h₁,h₂]; ring
             _ = _ := congrArg (((e : 𝓞 F) : F) * ·) (congrArg Prod.fst (inv a)).symm
      · calc b.val.2 = _ := congrArg Prod.snd (inv b)
             _ = _ := by rw [h₁,h₂]; ring
             _ = _ := congrArg (((e : 𝓞 F) : F) * ·) (congrArg Prod.snd (inv a)).symm

/-- The fractional-linear action on the Hilbert tube, embedding by embedding. -/
def act (z : Emb → ℂ) (τ : Emb) : ℂ :=
  ((τ M.α : ℂ) * z τ + τ M.β) / ((τ M.γ : ℂ) * z τ + τ M.δ)

/-- The parallel denominator in the determinant-one weight slash. -/
def automorphy (z : Emb → ℂ) : ℂ := ∏ τ : Emb, ((τ M.γ : ℂ) * z τ + τ M.δ)

private theorem den_ne_zero {z : Emb → ℂ} (hz : ∀ τ, 0 < (z τ).im) (τ : Emb) :
    (τ M.γ : ℂ) * z τ + τ M.δ ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, Complex.zero_im, add_zero] at hi
  have hγ := (map_eq_zero τ).mp ((mul_eq_zero.mp hi).resolve_right (hz τ).ne')
  have hd : M.δ = 0 := (map_eq_zero τ).mp (Complex.ofReal_eq_zero.mp (by simpa [hγ] using h))
  have e := M.det_one
  rw [hγ, hd] at e
  simp at e

end CuspFrame

/-- The (35) denominator evaluated at any point of the tube. -/
def latticeTerm (k : ℕ) (z : Emb → ℂ) (p : F × F) : ℂ :=
  (∏ τ : Emb, ((τ p.1 : ℂ) * z τ + τ p.2))⁻¹ ^ k

private theorem latticeTerm_unit [IsTotallyReal F] (k : ℕ) (z : Emb → ℂ)
    (p : F × F) (e : F) (he : Algebra.norm ℚ e = 1) :
    latticeTerm k z (e*p.1, e*p.2) = latticeTerm k z p := by
  have h (τ : Emb) : (τ (e*p.1) : ℂ) * z τ + τ (e*p.2) =
      (τ e : ℂ) * ((τ p.1 : ℂ) * z τ + τ p.2) := by simp only [map_mul, Complex.ofReal_mul]; ring
  simp only [latticeTerm, h, Finset.prod_mul_distrib, Gaussian.prod_emb, he, Rat.cast_one, one_mul]

/-- The original summand of (35), on r × rD modulo the congruence units. -/
def latticeSummand [IsTotallyReal F] {n : Ideal (𝓞 F)} {hn : n ≠ 0}
    (ψ : RayIdealClass F n hn →* ℂˣ) {k : ℕ} (hk : Odd k) (r D : FIˣ) (z : Emb → ℂ) :
    Quotient (rowRel (cuspUnits n k) r (r*D)) → ℂ :=
  Quotient.lift (fun p ↦ signedValue ψ r ⟨p.val.1, p.property.1⟩ * latticeTerm k z p.val) (by
    rintro a b ⟨e,he,h₁,h₂⟩
    have hs := signedValue_of_unit ψ hk r (a := ⟨a.val.1, a.property.1⟩)
      (b := ⟨b.val.1,b.property.1⟩) e he h₁
    rw [hs]
    congr 1
    rw [show b.val = (_,_) from Prod.ext h₁ h₂, latticeTerm_unit _ _ a.val _ (unit_norm_one hk e he)])

/-- The actual wide-class lattice series (34) at s=0, before its scalar Cλ. -/
def latticeSeries [IsTotallyReal F] {n : Ideal (𝓞 F)} {hn : n ≠ 0}
    (ψ : RayIdealClass F n hn →* ℂˣ) {k : ℕ} (hk : Odd k) (D : FIˣ) (z : Emb → ℂ) : ℂ :=
  ∑ c : ClassGroup (𝓞 F), (FractionalIdeal.absNorm (wideRep F c).val : ℂ)^k *
    ∑' q, latticeSummand ψ hk (wideRep F c) D z q


/-- The diagonal specialization agrees with the term in the cusp limit. -/
private theorem latticeTerm_vertical (k : ℕ) (y : ℝ) (p : F × F) :
    latticeTerm k (fun _ ↦ (y : ℂ) * Complex.I) p = diagonalTerm k y p := by
  unfold latticeTerm diagonalTerm
  congr 2
  apply Finset.prod_congr rfl
  intro τ _
  change (τ p.1 : ℂ) * (y * Complex.I) + (τ p.2 : ℂ) =
    (τ p.2 : ℂ) + ((τ p.1 * y : ℝ) : ℂ) * Complex.I
  push_cast
  ring

/-- Distortion of a single real row under the change of argument from i to z.
It also bounds rows with a vanishing first coordinate. -/
private def distortion (z : ℂ) : ℝ := 1 + ‖Complex.I - z‖ / z.im

private theorem row_bound {z : ℂ} (hz : 0 < z.im) (a b : ℝ) :
    ‖(a : ℂ) * Complex.I + b‖ ≤ distortion z * ‖(a : ℂ) * z + b‖ := by
  let d := (a : ℂ) * z + b
  have ha : |a| * z.im ≤ ‖d‖ := by
    simpa [d, Complex.add_im, Complex.mul_im, abs_mul, abs_of_pos hz] using Complex.abs_im_le_norm d
  have he : (a : ℂ) * Complex.I + b = d + (a : ℂ) * (Complex.I - z) := by dsimp [d]; ring
  rw [he]
  calc
    _ ≤ ‖d‖ + |a| * ‖Complex.I - z‖ := by simpa [norm_mul] using norm_add_le d ((a : ℂ) * (Complex.I - z))
    _ ≤ ‖d‖ + (‖d‖ / z.im) * ‖Complex.I - z‖ := by gcongr; exact (le_div_iff₀ hz).mpr ha
    _ = distortion z * ‖d‖ := by unfold distortion; ring

private theorem row_denom_ne_zero {z : ℂ} (hz : 0 < z.im) (p : F × F) (hp : p ≠ 0)
    (τ : Emb) : (τ p.1 : ℂ) * z + τ p.2 ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul,
    Complex.zero_im, add_zero] at hi
  have ha := (map_eq_zero τ).mp ((mul_eq_zero.mp hi).resolve_right hz.ne')
  have hb := (map_eq_zero τ).mp (Complex.ofReal_eq_zero.mp (by simpa [ha] using h))
  exact hp (Prod.ext ha hb)

private theorem latticeTerm_bound (k : ℕ) (p : F × F) (hp : p ≠ 0) {w : Emb → ℂ}
    (hw : ∀ τ, 0 < (w τ).im) (B : Emb → ℝ) (hB : ∀ τ, distortion (w τ) ≤ B τ) :
    ‖latticeTerm k w p‖ ≤ (∏ τ, B τ)^k * ‖diagonalTerm k 1 p‖ := by
  let d (τ : Emb) (z : ℂ) := ‖(τ p.1 : ℂ) * z + τ p.2‖
  have hd (τ : Emb) : 0 < d τ (w τ) := norm_pos_iff.mpr (row_denom_ne_zero (hw τ) p hp τ)
  have hI (τ : Emb) : 0 < d τ Complex.I := norm_pos_iff.mpr (row_denom_ne_zero (by simp) p hp τ)
  have hle : ∏ τ, d τ Complex.I ≤ (∏ τ, B τ) * ∏ τ, d τ (w τ) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun τ _ ↦ (hI τ).le) fun τ _ ↦
      (row_bound (hw τ) (τ p.1) (τ p.2)).trans (mul_le_mul_of_nonneg_right (hB τ) (hd τ).le)
  have hcomp : (∏ τ, d τ (w τ))⁻¹ ≤ (∏ τ, B τ) / (∏ τ, d τ Complex.I) := by
    rw [← one_div, div_le_div_iff₀ (Finset.prod_pos fun τ _ ↦ hd τ) (Finset.prod_pos fun τ _ ↦ hI τ), one_mul]
    exact hle
  have h := pow_le_pow_left₀ (inv_nonneg.mpr (Finset.prod_nonneg fun τ _ ↦ (hd τ).le)) hcomp k
  rw [← latticeTerm_vertical k 1 p]
  simpa only [latticeTerm, norm_pow, norm_inv, norm_prod, Complex.ofReal_one, one_mul, d, div_eq_mul_inv,
    mul_pow] using h

open MeasureTheory in
/-- Each wide-class summand of (34) converges absolutely and is holomorphic
on the entire Hilbert tube. The same summable majorant works on a neighborhood
of the evaluation point. -/
theorem summable_analyticAt_latticeSummand [IsTotallyReal F] {n : Ideal (𝓞 F)} {hn : n ≠ 0}
    (ψ : RayIdealClass F n hn →* ℂˣ) {k : ℕ} (hk : Odd k) (hk' : 2 < k)
    (r D : FIˣ) {z : Emb → ℂ} (hz : ∀ τ, 0 < (z τ).im) :
    Summable (fun q ↦ ‖latticeSummand ψ hk r D z q‖) ∧
      AnalyticAt ℂ (fun w ↦ ∑' q, latticeSummand ψ hk r D w q) z := by
  let Q := Quotient (rowRel (cuspUnits n k) r (r*D))
  let B (τ : Emb) := distortion (z τ) + 1
  have near : ∀ᶠ w : Emb → ℂ in 𝓝 z, ∀ τ, 0 < (w τ).im ∧ distortion (w τ) ≤ B τ := by
    apply eventually_all.mpr
    intro τ
    have hcont : ContinuousAt (fun w : Emb → ℂ ↦ (w τ).im) z :=
      Complex.continuous_im.continuousAt.comp (continuous_apply τ).continuousAt
    have hdist : ContinuousAt (fun w : Emb → ℂ ↦ distortion (w τ)) z := by
      unfold distortion
      fun_prop (disch := exact (hz τ).ne')
    exact ((hcont.tendsto.eventually (lt_mem_nhds (hz τ))).and
      (hdist.tendsto.eventually (gt_mem_nhds (by dsimp [B]; linarith : distortion (z τ) < B τ)))).mono
        fun _ h ↦ ⟨h.1,h.2.le⟩
  let C := (∏ τ, B τ)^k
  let g (q : Q) := C * ‖diagonalTerm k 1 q.out.val‖
  have hs : Summable g := by
    have h := summable_diagonal n hn hk' r (r*D) (fun _ ↦ 1) (by simp) (y := 1) le_rfl
    simpa only [g, one_mul] using h.mul_left C
  have hd : ∀ᶠ w : Emb → ℂ in 𝓝 z, ∀ q : Q,
      DifferentiableAt ℂ (fun v ↦ latticeSummand ψ hk r D v q) w ∧ ‖latticeSummand ψ hk r D w q‖ ≤ g q := by
    filter_upwards [near] with w hw q
    have he (v : Emb → ℂ) : latticeSummand ψ hk r D v q =
        signedValue ψ r ⟨q.out.val.1, q.out.property.1⟩ * latticeTerm k v q.out.val :=
      congrArg (latticeSummand ψ hk r D v) (Quotient.out_eq q).symm
    simp only [he]
    constructor
    · have hprod : (∏ τ : Emb, ((τ q.out.val.1 : ℂ) * w τ + τ q.out.val.2)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun τ _ ↦ row_denom_ne_zero (hw τ).1 _ q.out.property.2.2 τ
      unfold latticeTerm
      fun_prop (disch := exact hprod)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (signedValue_bound ψ r _)).trans
        (latticeTerm_bound k _ q.out.property.2.2 (fun τ ↦ (hw τ).1) B fun τ ↦ (hw τ).2)
  refine ⟨hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ (hd.self_of_nhds q).2), ?_⟩
  let : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  let : Countable (PlaneRow r (r*D)) := Subtype.val_injective.countable
  let : MeasurableSpace Q := ⊤
  let : MeasurableSingletonClass Q := ⟨fun _ ↦ trivial⟩
  have h := New.analyticAt_of_eventually_differentiableAt (New.eventually_differentiableAt_integral
    (integrable_count_iff.mpr hs.abs) (fun w ↦ (measurable_of_countable _).aestronglyMeasurable) hd)
  simpa only [integral_count_eq_tsum] using h

/-- The original high-weight Eisenstein lattice sum is holomorphic on the Hilbert tube. -/
theorem analyticAt_latticeSeries [IsTotallyReal F] {n : Ideal (𝓞 F)} {hn : n ≠ 0}
    (ψ : RayIdealClass F n hn →* ℂˣ) {k : ℕ} (hk : Odd k) (hk' : 2 < k) (D : FIˣ)
    {z : Emb → ℂ} (hz : ∀ τ, 0 < (z τ).im) : AnalyticAt ℂ (latticeSeries ψ hk D) z :=
  Finset.analyticAt_fun_sum _ fun c _ ↦ analyticAt_const.mul
    (summable_analyticAt_latticeSummand ψ hk hk' (wideRep F c) D hz).2

namespace CuspFrame

variable (M : CuspFrame F)

private theorem slash_term (r : FIˣ) (p : PlaneRow r (r*M.D)) (k : ℕ) (z : Emb → ℂ)
    (hz : ∀ τ, 0 < (z τ).im) :
    (M.automorphy z)⁻¹^k * latticeTerm k (M.act z) p.val =
      latticeTerm k z (M.changeRow r p).val := by
  let d (τ : Emb) : ℂ := (τ M.γ : ℂ) * z τ + τ M.δ
  let t := (M.changeRow r p).val
  have hd : ∀ τ, d τ ≠ 0 := fun τ ↦ M.den_ne_zero hz τ
  have hdprod : (∏ τ, d τ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun τ _ ↦ hd τ
  have e (τ : Emb) : (τ p.val.1 : ℂ) * M.act z τ + τ p.val.2 =
      ((τ t.1 : ℂ) * z τ + τ t.2) / d τ := by
    rw [eq_div_iff (hd τ)]
    change (_ * (_ / d τ) + _) * d τ = _
    field_simp [hd τ]
    simp only [t, changeRow_val, map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul, d]
    ring
  change (∏ τ, d τ)⁻¹^k * (∏ τ, ((τ p.val.1 : ℂ) * M.act z τ + τ p.val.2))⁻¹^k =
    (∏ τ, ((τ t.1 : ℂ) * z τ + τ t.2))⁻¹^k
  simp only [e]
  rw [Finset.prod_div_distrib, inv_div, div_eq_mul_inv, mul_pow]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hdprod, one_pow, one_mul]

variable [IsTotallyReal F]

/-- After the slash and the row substitution, the original first coordinate
in (35) is exactly the one used in (39). -/
private theorem slash_orbit {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    {k : ℕ} (hk : Odd k) (r : FIˣ) {y : ℝ} (hy : 0 < y)
    (q : Quotient (rowRel (cuspUnits n k) r (r*M.D))) :
    let z : Emb → ℂ := fun _ ↦ (y : ℂ) * Complex.I
    (M.automorphy z)⁻¹^k * latticeSummand ψ hk r M.D (M.act z) q =
      M.summand ψ hk r y (M.changeOrbit r _ q) := by
  intro z
  induction q using Quotient.inductionOn with
  | _ p =>
    have hz (τ : Emb) : 0 < (z τ).im := by simpa [z] using hy
    have hfirst : M.first r (M.changeRow r p) = (⟨p.val.1,p.property.1⟩ : r.val) := by
      apply Subtype.ext
      exact congrArg (fun a : PlaneRow r (r*M.D) ↦ a.val.1) ((M.changeRow r).symm_apply_apply p)
    change _ * (signedValue ψ r _ * latticeTerm k (M.act z) p.val) =
      signedValue ψ r (M.first r (M.changeRow r p)) * diagonalTerm k y (M.changeRow r p).val
    rw [hfirst, mul_left_comm, M.slash_term _ _ _ _ hz, latticeTerm_vertical]

/-- Equations (34)–(39) on the diagonal vertical ray. The left side uses the
original wide-class series, evaluated at the actual fractional-linear image. -/
theorem slash_latticeSeries {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    {k : ℕ} (hk : Odd k) {y : ℝ} (hy : 0 < y) :
    let z : Emb → ℂ := fun _ ↦ (y : ℂ) * Complex.I
    (M.automorphy z)⁻¹^k * latticeSeries ψ hk M.D (M.act z) = M.diagonalSeries ψ hk y := by
  intro z
  unfold latticeSeries diagonalSeries
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_left_comm, ← tsum_mul_left]
  congr 1
  exact (tsum_congr (M.slash_orbit ψ hk (wideRep F c) hy)).trans
    ((M.changeOrbit (wideRep F c) (cuspUnits n k)).tsum_eq (M.summand ψ hk (wideRep F c) y))

/-- The modular slash restricted to the vertical ray, before the scalar Cλ. -/
def slashVertical {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    {k : ℕ} (hk : Odd k) (y : ℝ) : ℂ :=
  let z : Emb → ℂ := fun _ ↦ (y : ℂ) * Complex.I
  (M.automorphy z)⁻¹^k * latticeSeries ψ hk M.D (M.act z)

theorem tendsto_slashVertical_iff {n : Ideal (𝓞 F)} {hn : n ≠ 0}
    (ψ : RayIdealClass F n hn →* ℂˣ) {k : ℕ} (hk : Odd k) (L : ℂ) :
    Tendsto (M.slashVertical ψ hk) atTop (𝓝 L) ↔ Tendsto (M.diagonalSeries ψ hk) atTop (𝓝 L) :=
  Filter.tendsto_congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hy ↦ M.slash_latticeSeries ψ hk hy)

theorem tendsto_slashVertical {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    (hγ : M.γ ≠ 0) {k : ℕ} (hk : Odd k) (hk' : 2 < k) :
    let η := rayCharacterOfGroupCharacter F n hn ψ
    Tendsto (M.slashVertical ψ hk) atTop (𝓝
      (((normSign (-M.γ) / (FractionalIdeal.absNorm M.H.val)^k : ℚ) : ℂ) *
        η (cuspIdeal M.D M.column_ne) *
        (idealCoefficientLSeries η k * ((cuspUnits n k).index : ℂ)))) :=
  (M.tendsto_slashVertical_iff ψ hk _).mpr (M.tendsto_diagonalSeries ψ hγ hk hk')

theorem tendsto_slashVertical_zero {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    (hγ : M.γ = 0) (hn' : n ≠ 1) {k : ℕ} (hk : Odd k) (hk' : 2 < k) :
    Tendsto (M.slashVertical ψ hk) atTop (𝓝 0) :=
  (M.tendsto_slashVertical_iff ψ hk _).mpr (M.tendsto_diagonalSeries_zero ψ hγ hn' hk hk')

theorem tendsto_slashVertical_unitLevel (ψ : RayIdealClass F 1 one_ne_zero →* ℂˣ)
    (hodd : ∀ v : Fˣ, (ψ (unitLevelClass F (toPrincipalIdeal (𝓞 F) F v)) : ℂ) =
      (normSign (v : F) : ℂ))
    (hγ : M.γ = 0) {k : ℕ} (hk : Odd k) (hk' : 2 < k) :
    let η := rayCharacterOfGroupCharacter F 1 one_ne_zero ψ
    Tendsto (M.slashVertical ψ hk) atTop (𝓝
      (((ψ (unitLevelClass F M.H) : ℂ) / (FractionalIdeal.absNorm M.H.val : ℂ)^k) *
        (idealCoefficientLSeries η k * ((cuspUnits (1 : Ideal (𝓞 F)) k).index : ℂ)))) :=
  (M.tendsto_slashVertical_iff ψ hk _).mpr (M.tendsto_diagonalSeries_unitLevel ψ hodd hγ hk hk')

end CuspFrame

set_option maxHeartbeats 160000

/-- Hecke's parallel weight-one deformation of the reciprocal denominator. -/
def heckeDeform (s v : ℂ) : ℂ := v * (‖v‖ : ℂ)^(2*s)

theorem heckeDeform_mul (s v w : ℂ) :
    heckeDeform s (v*w) = heckeDeform s v * heckeDeform s w := by
  simp only [heckeDeform,norm_mul,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (norm_nonneg v) (norm_nonneg w)]
  ring

theorem heckeDeform_zero (v : ℂ) : heckeDeform 0 v = v := by simp [heckeDeform]

private theorem norm_heckeDeform {s v : ℂ} (hv : v ≠ 0) :
    ‖heckeDeform s v‖ = ‖v‖^(1+2*s.re) := by
  rw [heckeDeform,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr hv),
    Real.rpow_add (norm_pos_iff.mpr hv),Real.rpow_one]
  simp

open scoped Gaussian in
/-- A single summable majorant on the physical quotient row lattice around
any point of the Hilbert tube, in the original domain Re(2s+1)>2. The
majorant applies before any arithmetic cancellation or orbit regrouping. -/
theorem deformed_lattice_majorant [IsTotallyReal F] (U : Subgroup (𝓞 F)ˣ) [Finite ((𝓞 F)ˣ ⧸ U)]
    (A B : FIˣ) {s : ℂ} (hs : 1/2 < s.re) (z : Emb → ℂ) (hz : ∀ τ, 0 < (z τ).im) :
    ∃ G : Quotient (rowRel U A B) → ℝ, Summable G ∧
      ∀ᶠ w in 𝓝 z, ∀ q, ‖heckeDeform s (latticeTerm 1 w q.out.val)‖ ≤ G q := by
  let K (τ : Emb) := distortion (z τ) + 1
  let D := ∏ τ, K τ
  let e := 1+2*s.re
  have he : 0 < e := by dsimp [e]; linarith
  have hK τ : 0 ≤ K τ := by dsimp [K,distortion]; positivity [hz τ]
  have hD : 0 ≤ D := Finset.prod_nonneg fun i _ ↦ hK i
  let N (p : F×F) := |((Algebra.norm ℚ (Gaussian.gEmb F p) : ℚ) : ℝ)|
  have hG := (Gaussian.summable_norm_rpow U A B (t := 1/2+s.re) (by linarith)).mul_left (D^e)
  refine ⟨fun q ↦ D^e * (N q.out.val)^(-(1/2+s.re)),hG,?_⟩
  have near : ∀ᶠ w in 𝓝 z, ∀ τ, 0 < (w τ).im ∧ distortion (w τ) ≤ K τ := by
    apply eventually_all.mpr
    intro τ
    have hc : ContinuousAt (fun w : Emb → ℂ ↦ (w τ).im) z :=
      Complex.continuous_im.continuousAt.comp (continuous_apply τ).continuousAt
    have hd : ContinuousAt (fun w : Emb → ℂ ↦ distortion (w τ)) z := by
      unfold distortion
      fun_prop (disch := exact (hz τ).ne')
    exact ((hc.tendsto.eventually (lt_mem_nhds (hz τ))).and
      (hd.tendsto.eventually (gt_mem_nhds (lt_add_one (distortion (z τ)))))).mono (fun _ h ↦ ⟨h.1,h.2.le⟩)
  filter_upwards [near] with w hw q
  let p := q.out.val
  have hL : latticeTerm 1 w p ≠ 0 := by
    simp only [latticeTerm,pow_one,ne_eq,inv_eq_zero]
    exact Finset.prod_ne_zero_iff.mpr fun τ _ ↦ row_denom_ne_zero (hw τ).1 _ q.out.property.2.2 τ
  have hdiag : ‖diagonalTerm 1 1 p‖ ≤ N p ^ (-(1:ℝ)/2) := by
    simpa only [Nat.cast_one,N] using (norm_diagonalTerm_le 1 le_rfl p q.out.property.2.2)
  have hbound : ‖latticeTerm 1 w p‖ ≤ D * N p^(-(1:ℝ)/2) := by
    have h := latticeTerm_bound 1 p q.out.property.2.2 (fun τ ↦ (hw τ).1) K (fun τ ↦ (hw τ).2)
    rw [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdiag hD)
  rw [norm_heckeDeform hL]
  calc
    _ ≤ (D * N p^(-(1:ℝ)/2))^e := Real.rpow_le_rpow (norm_nonneg _) hbound he.le
    _ = _ := by
      rw [Real.mul_rpow hD (Real.rpow_nonneg (abs_nonneg _) _),← Real.rpow_mul (abs_nonneg _)]
      rw [show -(1:ℝ)/2 * e = -(1/2+s.re) by dsimp [e]; ring]

variable [IsTotallyReal F]

/-- The deformed raw summand on a quotient of A × B by weight-one
congruence units. It is independent of the choice of the representative of a nonzero row. -/
def deformedDenominator {n : Ideal (𝓞 F)} (A B : FIˣ) (s : ℂ) (z : Emb → ℂ) :
    Quotient (rowRel (cuspUnits n 1) A B) → ℂ :=
  Quotient.lift (fun p ↦ heckeDeform s (latticeTerm 1 z p.val)) (by
    rintro a b ⟨e,he,h₁,h₂⟩
    rw [show b.val = (_,_) from Prod.ext h₁ h₂,latticeTerm_unit _ _ a.val _ (unit_norm_one (by decide : Odd 1) e he)])

theorem deformedDenominator_out {n : Ideal (𝓞 F)} (A B : FIˣ) (s : ℂ) (z : Emb → ℂ)
    (q : Quotient (rowRel (cuspUnits n 1) A B)) :
    deformedDenominator A B s z q = heckeDeform s (latticeTerm 1 z q.out.val) :=
  (congrArg (deformedDenominator A B s z) (Quotient.out_eq q)).symm

/-- The original (34) before Fourier expansion, with weight-one congruence
orbits and the fixed wide-class representatives of DK. -/
def deformedLatticeSeries {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    (D : FIˣ) (s : ℂ) (z : Emb → ℂ) : ℂ :=
  ∑ c : ClassGroup (𝓞 F), let r := wideRep F c
    (absNorm r.val : ℂ) * ∑' q : Quotient (rowRel (cuspUnits n 1) r (r*D)),
      signedValue ψ r ⟨q.out.val.1,q.out.property.1⟩ * deformedDenominator r (r*D) s z q

namespace CuspFrame
variable (M : CuspFrame F)

/-- The signed lattice sum on the transformed cusp plane in (39). -/
def transformedDeformedSeries {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    (s : ℂ) (z : Emb → ℂ) : ℂ :=
  ∑ c : ClassGroup (𝓞 F), let r := wideRep F c
    (absNorm r.val : ℂ) * ∑' q : Quotient (rowRel (cuspUnits n 1) (r*M.B) (r*M.H)),
      signedValue ψ r (M.first r q.out) * deformedDenominator (r*M.B) (r*M.H) s z q

private theorem deformedSlash_orbit {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    (r : FIˣ) (s : ℂ) (z : Emb → ℂ) (hz : ∀ τ, 0 < (z τ).im)
    (q : Quotient (rowRel (cuspUnits n 1) r (r*M.D))) :
    let q' := M.changeOrbit r (cuspUnits n 1) q
    heckeDeform s (M.automorphy z)⁻¹ * (signedValue ψ r ⟨q.out.val.1,q.out.property.1⟩ *
      deformedDenominator r (r*M.D) s (M.act z) q) =
      signedValue ψ r (M.first r q'.out) * deformedDenominator (r*M.B) (r*M.H) s z q' := by
  intro q'
  let p := M.changeRow r q.out
  have hq : Quotient.mk _ p = q' := congrArg (M.changeOrbit r (cuspUnits n 1)) (Quotient.out_eq q)
  obtain ⟨ε,hε,h₁,h₂⟩ := Quotient.exact (hq.trans (Quotient.out_eq q').symm)
  have hfirst : M.first r p = (⟨q.out.val.1,q.out.property.1⟩ : r.val) := by
    apply Subtype.ext
    exact congrArg (fun a : PlaneRow r (r*M.D) ↦ a.val.1) ((M.changeRow r).symm_apply_apply q.out)
  have hread := signedValue_of_unit ψ (by decide : Odd 1) r (a := M.first r p) (b := M.first r q'.out) ε hε
    (by rw [M.first_val,M.first_val,h₁,h₂]; ring)
  rw [hfirst] at hread
  have hden : deformedDenominator (r*M.B) (r*M.H) s z q' = heckeDeform s (latticeTerm 1 z p.val) :=
    (congrArg (deformedDenominator (r*M.B) (r*M.H) s z) hq).symm
  have hslash : (M.automorphy z)⁻¹ * latticeTerm 1 (M.act z) q.out.val = latticeTerm 1 z p.val := by
    simpa only [pow_one] using M.slash_term r q.out 1 z hz
  rw [hden,deformedDenominator_out,mul_left_comm,← heckeDeform_mul,hslash,hread]

/-- The full two-variable deformed slash on the entire Hilbert tube.
The determinant-one change of the physical row orbits accounts for its
automorphy factor at arbitrary s before analytic continuation. -/
theorem slash_deformedLatticeSeries {n : Ideal (𝓞 F)} {hn : n ≠ 0}
    (ψ : RayIdealClass F n hn →* ℂˣ) (s : ℂ) (z : Emb → ℂ) (hz : ∀ τ, 0 < (z τ).im) :
    heckeDeform s (M.automorphy z)⁻¹ * deformedLatticeSeries ψ M.D s (M.act z) =
      M.transformedDeformedSeries ψ s z := by
  unfold deformedLatticeSeries transformedDeformedSeries
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_left_comm,← tsum_mul_left]
  apply congrArg (_ * ·)
  let r := wideRep F c
  exact (tsum_congr (M.deformedSlash_orbit ψ r s z hz)).trans
    ((M.changeOrbit r (cuspUnits n 1)).tsum_eq (fun q ↦
      signedValue ψ r (M.first r q.out) * deformedDenominator (r*M.B) (r*M.H) s z q))

end CuspFrame


omit [IsTotallyReal F] in
/-- Uniform summand bound on a horizontally bounded strip of arbitrary height. -/
theorem latticeTerm_bound_strip (k : ℕ) (p : F × F) (hp : p ≠ 0) {z : Emb → ℂ} {X : ℝ}
    (hx : ∀ τ, |(z τ).re| ≤ X) (hy : ∀ τ, 1 ≤ (z τ).im) :
    ‖latticeTerm k z p‖ ≤ (∏ _τ : Emb, (X+3))^k * ‖diagonalTerm k 1 p‖ := by
  apply latticeTerm_bound k p hp (fun τ ↦ lt_of_lt_of_le zero_lt_one (hy τ))
  intro τ
  have hX := (abs_nonneg _).trans (hx τ)
  have hi := hy τ
  have hzn := Complex.norm_le_abs_re_add_abs_im (Complex.I - z τ)
  simp only [Complex.sub_re,Complex.I_re,zero_sub,abs_neg,Complex.sub_im,Complex.I_im,
    abs_of_nonpos (show 1 - (z τ).im ≤ 0 by linarith)] at hzn
  have hp' : 0 < (z τ).im := by linarith
  unfold distortion
  have hdiv : ‖Complex.I - z τ‖ / (z τ).im ≤ X + 2 := (div_le_iff₀ hp').mpr (by
    nlinarith [hx τ, mul_nonneg hX (sub_nonneg.mpr hi)])
  linarith

namespace CuspFrame

variable (M : CuspFrame F)

/-- The signed high-weight summand in transformed row coordinates on the whole tube. -/
def cuspLatticeSummand {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    {k : ℕ} (hk : Odd k) (r : FIˣ) (z : Emb → ℂ) :
    Quotient (rowRel (cuspUnits n k) (r*M.B) (r*M.H)) → ℂ :=
  Quotient.lift (fun p ↦ signedValue ψ r (M.first r p) * latticeTerm k z p.val) (by
    rintro a b ⟨e, he, h₁, h₂⟩
    have hab : (M.first r b).val = ((e : 𝓞 F) : F) * (M.first r a).val := by
      rw [first_val, first_val, h₁, h₂]; ring
    rw [signedValue_of_unit ψ hk r e he hab]
    congr 1
    rw [show b.val = (((e : 𝓞 F) : F) * a.val.1, ((e : 𝓞 F) : F) * a.val.2) from Prod.ext h₁ h₂,
      latticeTerm_unit _ _ a.val _ (unit_norm_one hk e he)])

/-- Substitution in the original lattice gives the transformed series at every
point of the tube, on the very same class representatives and unit orbits. -/
theorem slash_latticeSeries_eq_rows {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂˣ)
    {k : ℕ} (hk : Odd k) {z : Emb → ℂ} (hz : ∀ τ, 0 < (z τ).im) :
    (M.automorphy z)⁻¹^k * latticeSeries ψ hk M.D (M.act z) =
      ∑ c : ClassGroup (𝓞 F), (FractionalIdeal.absNorm (wideRep F c).val : ℂ)^k *
        ∑' q, M.cuspLatticeSummand ψ hk (wideRep F c) z q := by
  unfold latticeSeries
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  let r := wideRep F c
  rw [mul_left_comm,← tsum_mul_left,← (M.changeOrbit r (cuspUnits n k)).tsum_eq (M.cuspLatticeSummand ψ hk r z)]
  congr 1
  apply tsum_congr
  intro q
  induction q using Quotient.inductionOn with
  | _ p =>
    have hfirst : M.first r (M.changeRow r p) = (⟨p.val.1,p.property.1⟩ : r.val) := by
      apply Subtype.ext
      exact congrArg (fun a : PlaneRow r (r*M.D) ↦ a.val.1) ((M.changeRow r).symm_apply_apply p)
    change _ * (signedValue ψ r _ * latticeTerm k (M.act z) p.val) =
      signedValue ψ r (M.first r (M.changeRow r p)) * latticeTerm k z (M.changeRow r p).val
    rw [hfirst,mul_left_comm,M.slash_term r p k z hz]

end CuspFrame

end New.BrumerStark.EisensteinCusp
