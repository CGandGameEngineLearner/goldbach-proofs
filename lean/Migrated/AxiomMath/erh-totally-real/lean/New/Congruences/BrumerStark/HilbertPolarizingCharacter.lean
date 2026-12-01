import New.Congruences.BrumerStark.HilbertCentralHecke
import Lib.GaloisRep.Main.AttachedRepresentations

/-! # The idelic polarizing character of the actual Hilbert eigensystem

A scalar finite idele acts on the same nonzero marked form. Principal ideles
act on the unnormalized finite evaluation by the signed field norm to the
weight. Multiplication of the character by the square of the finite idele
norm gives the degree shift in the rank-two polarization.
-/

noncomputable section
open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix
open scoped Classical

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "G" => GL (Fin 2) (𝔸f F)
local notation "sc" => GeneralLinearGroup.scalar (Fin 2)

private theorem principal_on_chart (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (t : Fˣ) (g : G) {z : V → ℂ} (hz : z ∈ hilbertTube V) :
    hilbertOrdinaryAdelicForm H hN (g * sc (principalIdele t)) z =
      ((Algebra.norm ℚ t.val : ℚ) : ℂ)^k * hilbertOrdinaryAdelicForm H hN g z := by
  obtain ⟨-,c,hlev,-⟩ := H.2.2.choose_spec.1
  have he := hilbertAdelicValue_rational hlev hN (sc t) g hz
  let d : ℂ := (Algebra.norm ℚ t.val : ℚ)
  have hd : d ≠ 0 := Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr t.ne_zero)
  have hprod : (∏ i : V, (realEmb F i t.val : ℂ)) = d :=
    ((EisensteinCusp.realPlaceEmbedding (F := F)).prod_comp (fun σ ↦ (σ t.val : ℂ))).trans
      (EisensteinCusp.Gaussian.prod_emb F t.val)
  have hpoint : hilbertMobius (realEmb F) (sc t) z = z := by
    funext i
    simp [hilbertMobius,chartVec,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply, mul_div_cancel_left₀]
  rw [hpoint,GeneralLinearGroup.map_scalar, GeneralLinearGroup.scalar_commute] at he
  have hden : (∏ i, chartVec (realEmb F) z ((sc t).val 1 0) ((sc t).val 1 1) i) = d := by
    simpa [chartVec,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply] using hprod
  rw [hden] at he
  change hilbertOrdinaryAdelicForm H hN g z = d ^ (-(k : ℤ)) *
    hilbertOrdinaryAdelicForm H hN (g * sc (principalIdele t)) z at he
  rw [_root_.zpow_neg,zpow_natCast] at he
  exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero k hd)).mp he |>.symm

private theorem prime_on_chart (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (w : FinPlace F) (hw : ¬w.asIdeal ∣ N) (g : G) {z : V → ℂ} (hz : z ∈ hilbertTube V) :
    hilbertOrdinaryAdelicForm H hN (g * sc (hilbertPrimeIdele w)) z =
      (ψ w.asIdeal * (w.q : ℂ)^k) * hilbertOrdinaryAdelicForm H hN g z := by
  let π := hilbertPrimeIdele w
  let y (v : V) := Units.mk0 (z v).im (hz v).ne'
  let X := hilbertRealAffine y (fun v ↦ (z v).re)
  have hx (v : V) : 0 < (X v).det.val := (hilbertRealAffine_det ..).symm ▸ hz v
  have hz' : (fun v ↦ ((z v).re : ℂ) + Complex.I * (y v).val) = z := by
    funext v
    change ((z v).re : ℂ) + Complex.I * (z v).im = z v
    rw [mul_comm Complex.I,Complex.re_add_im]
  let D := (∏ v, (y v).val) * finIdeleAbs g.det
  have hD : 0 < D := mul_pos (Finset.prod_pos fun v _ ↦ hz v) ideleAbs_pos
  have read (g' : G) := hilbertGroupValue_affine_frame H hN (fun v ↦ (z v).re) y hz g'
  simp only [hz'] at read
  have hπ : finIdeleAbs π = (w.q : ℝ)⁻¹ := by
    rw [show π = locIdele w (uniformizer w) from rfl,finIdeleAbs_locIdele,norm_locField_eq_q_zpow (uniformizer w).ne_zero]
    simp
  have hq : (0 : ℝ) < w.q := Nat.cast_pos.mpr w.q_pos
  have hd : (sc π).det = π^2 := Units.ext (by simp)
  have hsc : sc π = diagGL ![π,π] := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hscal := hilbertFullGroupValue_central H hN w hw X g
  rw [← hsc, hilbertFullGroupValue_positive H hN X hx, hilbertFullGroupValue_positive H hN X hx] at hscal
  have realFactor : (((∏ v, (y v).val) * finIdeleAbs (g * sc π).det) ^ ((k : ℝ)/2)) =
      D^((k : ℝ)/2) / (w.q : ℝ)^k := by
    rw [map_mul,hd,map_mul,map_pow,hπ,← mul_assoc,Real.mul_rpow hD.le (by positivity),
      ← Real.rpow_natCast _ 2,← Real.rpow_mul (inv_pos.mpr hq).le, Nat.cast_ofNat,
      show (2 : ℝ) * (k / 2 : ℝ) = k by ring,Real.rpow_natCast,inv_pow]
    exact (div_eq_mul_inv ..).symm
  change hilbertGroupValue H hN (hilbertRealAffine y (fun v ↦ (z v).re)) (g * sc π) = _ at hscal
  rw [← read (g * sc π), ← read g, hscal,realFactor,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  simp only [D, X, div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
  ring

/-- The polarizing finite-idele character. Both readings come from the same nonzero
stabilized Hilbert form, including the signs of principal generators. -/
theorem exists_hilbert_polarizing_character (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥) (hk : 2 ≤ k) :
    ∃ χ : (𝔸f F)ˣ →* ℂˣ, χ.ker.IsOpen ∧
      (∀ t : Fˣ, (χ (principalIdele t) : ℂ) = ((Algebra.norm ℚ t.val : ℚ) : ℂ)^(k-2)) ∧
      ∀ w : FinPlace F, ¬w.asIdeal ∣ N →
        (χ (hilbertPrimeIdele w) : ℂ) = ψ w.asIdeal * (w.q : ℂ)^(k-2) := by
  obtain ⟨g,z,hz,hvalue⟩ := (hilbertOrdinaryAdelicForm_cuspidal H hN).1
  let f (g' : G) := hilbertOrdinaryAdelicForm H hN g' z
  have hf : f ≠ 0 := fun he ↦ hvalue (congrFun he g)
  let ρ := (rightRegular ℂ G ℂ).comp sc
  obtain ⟨γ,hγ⟩ := exists_character_of_eigenvalues ρ hf
  have princ (t : Fˣ) := hγ (principalIdele t) _ (funext fun g' ↦ principal_on_chart H hN t g' hz)
  have prime (w : FinPlace F) (hw : ¬w.asIdeal ∣ N) := hγ (hilbertPrimeIdele w) _
    (funext fun g' ↦ prime_on_chart H hN w hw g' hz)
  let absChar := (Units.map Complex.ofRealHom.toMonoidHom).comp (finIdeleAbs (E := F)).toHomUnits
  let χ := γ * absChar^2
  let U := (hilbertFrameLevel N (![0,1] : Fin 2 → 𝔸f F)).comap sc
  have hcont : Continuous (sc : (𝔸f F)ˣ →* G) := by
    apply Continuous.units_map ((Matrix.scalar (Fin 2) : 𝔸f F →+* Matrix (Fin 2) (Fin 2) (𝔸f F)).toMonoidHom)
    exact (continuous_pi fun _ ↦ continuous_id).matrix_diagonal
  have hopen : U.IsOpen := (isOpen_hilbertFrameLevel N hN _).preimage hcont
  refine ⟨χ,Subgroup.isOpen_mono (H₁ := U ⊓ idelesUnitOff ∅) (fun t ht ↦ ?_)
    (hopen.inter (isOpen_idelesUnitOff ∅)),fun t ↦ ?_,fun w hw ↦ ?_⟩
  · obtain ⟨-,c,hlev,-⟩ := H.2.2.choose_spec.1
    have h₁ : γ t = 1 := Units.ext (hγ t 1 (by
      rw [one_smul]
      exact funext fun g' ↦ hilbertAdelicValue_mul hlev hN g' (sc t) ht.1 z))
    change γ t * absChar t ^ 2 = 1
    rw [h₁,one_mul]
    apply Units.ext
    simp [absChar, show finIdeleAbs t = 1 from ideleAbs_finIdeleIncl_eq_one ht.2]
  · let d := Algebra.norm ℚ t.val
    have hd : d ≠ 0 := Algebra.norm_ne_zero_iff.mpr t.ne_zero
    change (γ (principalIdele t) : ℂ) * ((finIdeleAbs (principalIdele t) : ℝ) : ℂ)^2 = _
    rw [princ,finIdeleAbs_principalIdele]
    have h : ((↑(|d|⁻¹ : ℚ) : ℝ) : ℂ)^2 = ((d : ℂ)^2)⁻¹ := by
      push_cast
      norm_cast
      rw [inv_pow,sq_abs]
    rw [h,pow_sub₀ _ (Rat.cast_ne_zero.mpr hd) hk]
  · change (γ (hilbertPrimeIdele w) : ℂ) * ((finIdeleAbs (hilbertPrimeIdele w) : ℝ) : ℂ)^2 = _
    rw [prime w hw,hilbertPrimeIdele,finIdeleAbs_locIdele,norm_locField_eq_q_zpow (uniformizer w).ne_zero]
    simp [pow_sub₀ _ (Nat.cast_ne_zero.mpr w.q_ne_zero : (w.q : ℂ) ≠ 0) hk,mul_assoc]

end ERH.DKRibet
