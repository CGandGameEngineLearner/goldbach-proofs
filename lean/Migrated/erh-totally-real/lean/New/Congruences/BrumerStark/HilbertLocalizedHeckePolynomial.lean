import New.Congruences.BrumerStark.HilbertDoubleCosetEigenvector
import New.Congruences.BrumerStark.HilbertPolarizingCharacter
import New.Congruences.BrumerStark.HilbertCMCharacterExtension
import Lib.GaloisRep.Main.Defs

/-! # The arithmetic Hecke polynomial on the localized Hilbert constituent

At a good prime the two operators are the degree-one correspondence and the
central uniformizer. Rescaling the roots of their spherical polynomial gives
the polynomial with the original ideal coefficient and the original ray character.
-/

noncomputable section

open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix Polynomial
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
open scoped Classical

namespace ERH.DKRibet

/-- A prime away from the original modulus and p stays good after stabilization. -/
theorem hilbert_stabilized_good_level {F : Type} [Field F] [NumberField F] {p : ℕ}
    {L n : Ideal (𝓞 F)} (hL : L ∣ n * primeProduct (above F p \ atLevel p n))
    {w : FinPlace F} (hn : ¬w.asIdeal ∣ n) (hp : w.asIdeal ∉ above F p) : ¬w.asIdeal ∣ L := by
  intro hd
  have hprod := (w.prime.dvd_mul.mp (hd.trans hL)).resolve_left hn
  obtain ⟨r,hr,hrd⟩ := (w.prime.dvd_finsetProd_iff id).mp hprod
  have hmem := (Finset.mem_sdiff.mp hr).1
  have prime : Prime r := UniqueFactorizationMonoid.prime_of_normalized_factor r (Multiset.mem_toFinset.mp hmem)
  exact hp ((associated_iff_eq.mp ((w.prime.dvd_prime_iff_associated prime).mp hrd)).symm ▸ hmem)

/-- Away from the input modulus, the primitive weight of the stabilized point has the
original ideal character value. -/
theorem hilbertLocalizedWeight_at_good_prime {F : Type} [Field F] [NumberField F]
    {K : Type*} [NormedField K] (ι : K →+* ℂ) {n : Ideal (𝓞 F)} {hn : n ≠ ⊥}
    (η : RayIdealClass F n hn →* K) {w : FinPlace F} (hw : ¬w.asIdeal ∣ n) :
    hilbertLocalizedWeight (ι.toMonoidHom.comp η) w.asIdeal = ι (rayWeight η w.asIdeal) := by
  let θ := ι.toMonoidHom.comp η
  let ex := exists_primitive_rayRestriction θ
  have hc : w.asIdeal ⊔ n = ⊤ := (sup_comm _ _).trans ((coprime_prime_iff w.prime).mpr hw)
  have he := congrArg (fun ρ ↦ rayWeight ρ w.asIdeal) ex.choose_spec.choose_spec.choose_spec.choose_spec.2
  rw [rayWeight_restrict, ite_eq_left hc] at he
  refine he.trans ?_
  cases h : rayIdealClass F n hn w.asIdeal <;> simp [θ, rayWeight, h]

/-- Rescaling the degree-two spherical polynomial gives the arithmetic Hilbert trace and determinant. -/
theorem hilbert_arithmetic_hecke_polynomial {q k : ℕ} (hq : 0 < q) (hk : 0 < k) (a ψ : ℂ)
    (t : ℕ → ℂ) (h0 : t 0 = 1) (h1 : t 1 = q * ((((q : ℝ)⁻¹) ^ ((k : ℝ)/2) : ℝ) : ℂ) * a)
    (h2 : t 2 = ψ) :
    (heckePoly q 2 t).scaleRoots (((((q : ℝ) ^ ((k : ℝ)/2)) : ℝ) : ℂ) / q) =
      X^2 - C a * X + C (ψ * (q : ℂ)^(k-1)) := by
  have hQ : heckePoly q 2 t = X^2 - C (t 1) * X + C (q * ψ) := by
    simp [heckePoly, Finset.sum_range_succ, h0, h2, Nat.choose, sub_eq_add_neg]
  rw [hQ]
  let u : ℝ := (q : ℝ)^((k : ℝ)/2)
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hu : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hqr _).ne'
  have hsq : (u : ℂ)^2 = (q : ℂ)^k := by
    have h : u ^ 2 = (q : ℝ)^k := by
      rw [← Real.rpow_two, ← Real.rpow_mul hqr.le, show (k / 2 : ℝ) * 2 = k by ring, Real.rpow_natCast]
    exact_mod_cast h
  have ht : t 1 * ((u : ℂ) / q) = a := by
    rw [h1, Real.inv_rpow hqr.le, Complex.ofReal_inv]
    change q * (u : ℂ)⁻¹ * a * ((u : ℂ) / q) = a
    field_simp
  have hc : (q : ℂ) * ψ * ((u : ℂ) / q)^2 = ψ * (q : ℂ)^(k-1) := by
    rw [div_pow, hsq, pow_sub₀ _ hqc hk, pow_one]
    field_simp
  generalize ψ * (q : ℂ)^(k-1) = b at hc ⊢
  ext j
  rw [coeff_scaleRoots, (isMonicOfDegree_sub_add_two _ _).natDegree_eq]
  change _ * ((u : ℂ) / q) ^ (2-j) = _
  rcases j with _ | j
  · simpa using hc
  rcases j with _ | j
  · simpa using congrArg Neg.neg ht
  cases j <;> simp [coeff_X_pow]

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {n : Ideal (𝓞 F)} {hn : n ≠ ⊥}
  {p k : ℕ} {η χ : RayIdealClass F n hn →* K} {a : Ideal (𝓞 F) → K}
local notation "G" => GL (Fin 2) (𝔸f F)

/-- The two spherical eigenvalues are taken on the same nonzero group vector
selected by the localized constituent. Their arithmetic polynomial uses its own
coefficient and ray character. Its ramified U operator above p is retained. -/
theorem hilbert_localized_hecke_polynomial (H : localizedPoint ι p k η χ a) (hk : 0 < k) :
    ∃ (L : Ideal (𝓞 F)) (hL : L ≠ ⊥)
      (h : stabilizedPoint ι p k L (hilbertLocalizedWeight (ι.toMonoidHom.comp η)) a),
      L ∣ n * primeProduct (above F p \ atLevel p n) ∧
      (∃ x g, hilbertFullGroupValue h hL x g ≠ 0) ∧
      HasHilbertDoubleCosetReadings p k L (fun I ↦ ι (a I)) (hilbertFullGroupValue h hL) ∧
      ∀ (w : FinPlace F), ¬w.asIdeal ∣ n → w.asIdeal ∉ above F p → ∃ t : ℕ → ℂ,
        t 0 = 1 ∧ (∀ x, heckeCoset (rightRegular ℂ G ℂ) (hilbertFrameLevel L ![0,1])
          (hilbertHeckeDiagonal w) (hilbertFullGroupValue h hL x) = t 1 • hilbertFullGroupValue h hL x) ∧
        (∀ x g, hilbertFullGroupValue h hL x (g * diagGL ![hilbertPrimeIdele w,hilbertPrimeIdele w]) =
          t 2 * hilbertFullGroupValue h hL x g) ∧
        (heckePoly w.q 2 t).scaleRoots (((((w.q : ℝ)^((k : ℝ)/2)) : ℝ) : ℂ) / w.q) =
          (X^2 - C (a w.asIdeal) * X + C (rayWeight η w.asIdeal * (w.q : K)^(k-1))).map ι := by
  obtain ⟨L,hL,h,hd,-⟩ := hilbert_localized_adelic_eigenform H
  have hT := hilbertFullGroupValue_heckeCoset h hL
  refine ⟨L,hL,h,hd,hilbertFullGroupValue_nonzero h hL,hT,?_⟩
  intro w hw hp
  have hoff := hilbert_stabilized_good_level hd hw hp
  let b : ℂ := w.q * ((((w.q : ℝ)⁻¹)^((k : ℝ)/2) : ℝ) : ℂ) * ι (a w.asIdeal)
  let t : ℕ → ℂ | 0 => 1 | 1 => b | _ => ι (rayWeight η w.asIdeal)
  refine ⟨t,rfl,hT w (Or.inl hoff),fun x g ↦ ?_,?_⟩
  · rw [hilbertFullGroupValue_central h hL w hoff, hilbertLocalizedWeight_at_good_prime ι η hw]
    rfl
  · simpa using hilbert_arithmetic_hecke_polynomial w.q_pos hk (ι (a w.asIdeal)) (ι (rayWeight η w.asIdeal)) t rfl rfl rfl

/-- The determinant character required for polarizing base change exists on every
quadratic CM extension. Its values on the real prime ideles use the very same
ray weights as the localized Hecke polynomial. -/
theorem hilbert_localized_cm_twist (H : localizedPoint ι p k η χ a) (hk : 2 ≤ k)
    (E : Type) [Field E] [CMType E] [Algebra F E] [Algebra.IsQuadraticExtension F E] :
    ∃ θ : AlgHeckeChar E,
      (∀ σ, θ.infinityType σ = if σ = Φ (.mk σ) then -((k - 2 : ℕ) : ℤ) else 0) ∧
      ∀ w : FinPlace F, ¬w.asIdeal ∣ n → w.asIdeal ∉ above F p →
        (θ.character (Units.map (finAdeleIncl F E).toMonoidHom (hilbertPrimeIdele w)) : ℂ) =
          ι (rayWeight η w.asIdeal) * (w.q : ℂ)^(k-2) := by
  obtain ⟨L,hL,h,hd,-⟩ := hilbert_localized_adelic_eigenform H
  obtain ⟨ν,ho,hpr,hgood⟩ := exists_hilbert_polarizing_character h hL hk
  obtain ⟨θ,hm,hθ⟩ := hilbert_exists_cm_type_twist (E := E) ν ho (k-2) hpr
  refine ⟨θ,hm,fun w hw hp ↦ ?_⟩
  rw [hθ,hgood w (hilbert_stabilized_good_level hd hw hp),hilbertLocalizedWeight_at_good_prime ι η hw]

end ERH.DKRibet
