import Mathlib
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Units
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Conic

/-! Anisotropic tori: if Y^2 - D P^2 is a nonzero constant with D not a square and P, Y in
the image of B, then P and Y are constant. Every irreducible factor of F has odd degree. -/

open Polynomial

namespace CDB
noncomputable section

theorem odd_sq (Δ : ℚ) (hΔ : ¬ IsSquare Δ) (n : ℕ) (hn : Odd n) (s : ℚ)
    (h : Δ ^ n = s ^ 2) : False := by
  obtain ⟨j, rfl⟩ := hn
  have hΔ0 : Δ ≠ 0 := by rintro rfl; exact hΔ ⟨0, by ring⟩
  apply hΔ
  refine ⟨s / Δ ^ j, ?_⟩
  have hj : Δ ^ j ≠ 0 := pow_ne_zero _ hΔ0
  field_simp
  rw [← h]; ring

theorem odd_div (π y p : ℚ[X]) (hπ : Irreducible π) (hodd : Odd π.natDegree) (Δ : ℚ)
    (hΔ : ¬ IsSquare Δ) (h : π ∣ y ^ 2 - C Δ * p ^ 2) : π ∣ y ∧ π ∣ p := by
  haveI := Fact.mk hπ
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hm := (AdjoinRoot.mk_eq_zero (f := π)).mpr h
  rw [map_sub, map_mul, map_pow, map_pow, AdjoinRoot.mk_C] at hm
  set Y := AdjoinRoot.mk π y
  set P := AdjoinRoot.mk π p
  by_cases hP : P = 0
  · rw [hP] at hm
    have hY : Y = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination hm)
    exact ⟨(AdjoinRoot.mk_eq_zero).mp hY, (AdjoinRoot.mk_eq_zero).mp hP⟩
  · exfalso
    let pb := AdjoinRoot.powerBasis hπ0
    haveI : Module.Finite ℚ (AdjoinRoot π) := pb.finite
    have hfin : Module.finrank ℚ (AdjoinRoot π) = π.natDegree := by
      rw [pb.finrank, AdjoinRoot.powerBasis_dim]
    have hn := congrArg (Algebra.norm ℚ) (show Y ^ 2 = algebraMap ℚ (AdjoinRoot π) Δ * P ^ 2 by
      simp only [eq_ratCast] at hm ⊢; linear_combination hm)
    rw [map_pow, map_mul, map_pow, Algebra.norm_algebraMap, hfin] at hn
    have hNP : Algebra.norm ℚ P ≠ 0 := Algebra.norm_ne_zero_iff.mpr hP
    apply odd_sq Δ hΔ _ hodd (Algebra.norm ℚ Y / Algebra.norm ℚ P)
    field_simp
    linear_combination -hn

theorem const_of_norm (y p : ℚ[X]) (Δ : ℚ) (hΔ : ¬ IsSquare Δ) (c : ℚ)
    (h : y ^ 2 - C Δ * p ^ 2 = C c) : y.natDegree = 0 ∧ p.natDegree = 0 := by
  have hΔ0 : Δ ≠ 0 := by rintro rfl; exact hΔ ⟨0, by ring⟩
  by_contra hne
  set n := max y.natDegree p.natDegree with hn
  have hnpos : 0 < n := by
    by_contra h0
    apply hne
    constructor <;> omega
  have hc := congrArg (fun q => q.coeff (2 * n)) h
  simp only [coeff_sub, coeff_C_mul, coeff_C] at hc
  rw [if_neg (by omega)] at hc
  have cy : y.natDegree = n → (y ^ 2).coeff (2 * n) = y.leadingCoeff ^ 2 := by
    intro e; rw [← e]; exact coeff_pow_mul_natDegree y 2
  have cp : p.natDegree = n → (p ^ 2).coeff (2 * n) = p.leadingCoeff ^ 2 := by
    intro e; rw [← e]; exact coeff_pow_mul_natDegree p 2
  have zy : y.natDegree < n → (y ^ 2).coeff (2 * n) = 0 := by
    intro e
    apply coeff_eq_zero_of_natDegree_lt
    have := natDegree_pow_le (p := y) (n := 2)
    omega
  have zp : p.natDegree < n → (p ^ 2).coeff (2 * n) = 0 := by
    intro e
    apply coeff_eq_zero_of_natDegree_lt
    have := natDegree_pow_le (p := p) (n := 2)
    omega
  rcases (max_choice y.natDegree p.natDegree) with e | e <;> rw [← hn] at e
  · by_cases e2 : p.natDegree = n
    · rw [cy e.symm, cp e2] at hc
      have hp0 : p.leadingCoeff ≠ 0 := by
        rw [Ne, leadingCoeff_eq_zero]; rintro rfl; simp at e2; omega
      apply hΔ
      refine ⟨y.leadingCoeff / p.leadingCoeff, ?_⟩
      field_simp
      linear_combination -hc
    · rw [cy e.symm, zp (by omega)] at hc
      have : y.leadingCoeff = 0 := by
        have : y.leadingCoeff ^ 2 = 0 := by linear_combination hc
        exact pow_eq_zero_iff two_ne_zero |>.mp this
      rw [leadingCoeff_eq_zero] at this
      rw [this, natDegree_zero] at e
      omega
  · by_cases e2 : y.natDegree = n
    · rw [cy e2, cp e.symm] at hc
      have hp0 : p.leadingCoeff ≠ 0 := by
        rw [Ne, leadingCoeff_eq_zero]; rintro rfl; simp at e; omega
      apply hΔ
      refine ⟨y.leadingCoeff / p.leadingCoeff, ?_⟩
      field_simp
      linear_combination -hc
    · rw [zy (by omega), cp e.symm] at hc
      have hp0 : p.leadingCoeff ≠ 0 := by
        rw [Ne, leadingCoeff_eq_zero]; rintro rfl; simp at e; omega
      have : Δ * p.leadingCoeff ^ 2 = 0 := by linear_combination -hc
      rcases mul_eq_zero.mp this with h1 | h1
      · exact hΔ0 h1
      · exact hp0 (pow_eq_zero_iff two_ne_zero |>.mp h1)

theorem aniso_poly (Δ : ℚ) (hΔ : ¬ IsSquare Δ) : ∀ (N : ℕ) (y p : ℚ[X]),
    (y ^ 2 - C Δ * p ^ 2).natDegree = N → y ^ 2 - C Δ * p ^ 2 ≠ 0 →
    (∀ π : ℚ[X], Irreducible π → π ∣ y ^ 2 - C Δ * p ^ 2 → Odd π.natDegree) →
    ∃ (h : ℚ[X]) (α β : ℚ), y = C α * h ∧ p = C β * h := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro y p hN hD hodd
    by_cases h0 : N = 0
    · rw [h0] at hN
      have hc := eq_C_of_natDegree_eq_zero hN
      obtain ⟨hy, hp⟩ := const_of_norm y p Δ hΔ _ hc
      exact ⟨1, y.coeff 0, p.coeff 0, by rw [mul_one]; exact eq_C_of_natDegree_eq_zero hy,
        by rw [mul_one]; exact eq_C_of_natDegree_eq_zero hp⟩
    · have hu : ¬ IsUnit (y ^ 2 - C Δ * p ^ 2) := by
        intro hu; apply h0; rw [← hN]; exact natDegree_eq_zero_of_isUnit hu
      obtain ⟨π, hπ, hπd⟩ := WfDvdMonoid.exists_irreducible_factor hu hD
      obtain ⟨⟨y1, rfl⟩, ⟨p1, rfl⟩⟩ := odd_div π y p hπ (hodd π hπ hπd) Δ hΔ hπd
      have hfac : (π * y1) ^ 2 - C Δ * (π * p1) ^ 2 = π ^ 2 * (y1 ^ 2 - C Δ * p1 ^ 2) := by ring
      rw [hfac] at hN hD hodd
      have hD1 : y1 ^ 2 - C Δ * p1 ^ 2 ≠ 0 := right_ne_zero_of_mul hD
      have hπ2 : π ^ 2 ≠ 0 := pow_ne_zero _ hπ.ne_zero
      have hdeg : (y1 ^ 2 - C Δ * p1 ^ 2).natDegree < N := by
        rw [← hN, natDegree_mul hπ2 hD1, natDegree_pow]
        have := hπ.natDegree_pos
        omega
      obtain ⟨h1, α, β, e1, e2⟩ := ih _ hdeg y1 p1 rfl hD1
        (fun q hq hqd => hodd q hq (dvd_mul_of_dvd_right hqd _))
      exact ⟨π * h1, α, β, by rw [e1]; ring, by rw [e2]; ring⟩

variable (m : ℕ)

theorem dd_odd : Odd (dd m) := by unfold dd; exact Odd.pow (by decide)

theorem FF_factor_odd (π : ℚ[X]) (hπ : Irreducible π) (c : ℚ) (hc : c ≠ 0) (M : ℕ)
    (h : π ∣ C c * phiQ (FF m) ^ M) : Odd π.natDegree := by
  have h1 : π ∣ phiQ (FF m) ^ M := (isUnit_C.mpr (Ne.isUnit hc)).dvd_mul_left.mp h
  have h2 : π ∣ phiQ (FF m) := hπ.prime.dvd_of_dvd_pow h1
  unfold FF at h2
  rw [map_mul, map_prod] at h2
  have hdeg : ∀ q : ℤ[X], Irreducible (phiQ q) → π ∣ phiQ q → π.natDegree = q.natDegree := by
    intro q hq hd
    have ha := hπ.associated_of_dvd hq hd
    rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha)]
    exact natDegree_map_eq_of_injective (Int.cast_injective) q
  rcases hπ.prime.dvd_or_dvd h2 with h3 | h3
  · rw [hdeg _ (gq_irred m) h3, gg_natDeg]; exact dd_odd m
  · obtain ⟨i, -, h4⟩ := hπ.prime.exists_mem_finset_dvd h3
    rw [hdeg _ (fq_irred m i) h4, ff_natDeg m i.val (by omega)]
    have := dd_odd m
    rcases this with ⟨j, hj⟩
    exact ⟨3 * j + i.val + 2, by rw [hj]; ring⟩

theorem base_eq (p : ℤ[X]) : base p = algebraMap ℚ[X] RF (phiQ p) := rfl

theorem algQ_C (a : ℚ) : algebraMap ℚ[X] RF (C a) = (a : RF) := by
  rw [alg_C, eq_ratCast]

theorem aniso_B (zP zY : BB m) (D N : ℤ) (hD : ¬ IsSquare D) (hN : N ≠ 0)
    (h : iota m zY ^ 2 - (D : RF) * iota m zP ^ 2 = N) :
    (∃ r : ℚ, iota m zP = r) ∧ ∃ r : ℚ, iota m zY = r := by
  have hDQ : ¬ IsSquare (D : ℚ) := fun h' => hD (Rat.isSquare_intCast_iff.mp h')
  have hNQ : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  obtain ⟨s, pP, eP⟩ := IsLocalization.Away.surj (FF m) zP
  obtain ⟨t, pY, eY⟩ := IsLocalization.Away.surj (FF m) zY
  have iP := congrArg (iota m) eP
  have iY := congrArg (iota m) eY
  rw [map_mul, map_pow, iota_alg, iota_alg] at iP iY
  set F := base (FF m)
  have hF : F ≠ 0 := (base_FF_unit m).ne_zero
  set y := phiQ (pY * FF m ^ s)
  set p := phiQ (pP * FF m ^ t)
  have ey : iota m zY * F ^ (s + t) = algebraMap ℚ[X] RF y := by
    rw [← base_eq, map_mul, map_pow, ← iY, pow_add]; ring
  have ep : iota m zP * F ^ (s + t) = algebraMap ℚ[X] RF p := by
    rw [← base_eq, map_mul, map_pow, ← iP, pow_add]; ring
  have hpoly : y ^ 2 - C (D : ℚ) * p ^ 2 = C (N : ℚ) * phiQ (FF m) ^ (2 * (s + t)) := by
    apply RatFunc.algebraMap_injective ℚ
    simp only [map_sub, map_mul, map_pow, algQ_C]
    rw [← ey, ← ep, ← base_eq]
    push_cast
    rw [pow_mul]
    linear_combination (F ^ (s + t)) ^ 2 * h
  have hD0 : y ^ 2 - C (D : ℚ) * p ^ 2 ≠ 0 := by
    rw [hpoly]
    exact mul_ne_zero (C_ne_zero.mpr hNQ) (pow_ne_zero _ (fun h0 => by
      have := (base_FF_unit m).ne_zero; rw [base_eq, h0, map_zero] at this; exact this rfl))
  obtain ⟨hh, α, β, e1, e2⟩ := aniso_poly (D : ℚ) hDQ _ y p rfl hD0
    (fun π hπ hd => FF_factor_odd m π hπ (N : ℚ) hNQ _ (hpoly ▸ hd))
  obtain ⟨R, hR⟩ : ∃ R : RF, R = algebraMap ℚ[X] RF hh / F ^ (s + t) := ⟨_, rfl⟩
  have hFs : F ^ (s + t) ≠ 0 := pow_ne_zero _ hF
  have rY : iota m zY = (α : RF) * R := by
    rw [hR, mul_div_assoc', eq_div_iff hFs, ey, e1, map_mul, algQ_C]
  have rP : iota m zP = (β : RF) * R := by
    rw [hR, mul_div_assoc', eq_div_iff hFs, ep, e2, map_mul, algQ_C]
  rw [rY, rP] at h
  have hk : ((α ^ 2 - D * β ^ 2 : ℚ) : RF) ≠ 0 := by
    intro h0
    push_cast at h0
    have : (N : RF) = 0 := by rw [← h]; linear_combination R ^ 2 * h0
    exact hN (by exact_mod_cast this)
  have hR2 : R ^ 2 = (((N : ℚ) / (α ^ 2 - D * β ^ 2) : ℚ) : RF) := by
    rw [Rat.cast_div, eq_div_iff hk, Rat.cast_intCast, ← h]
    push_cast
    ring
  obtain ⟨r, hr⟩ := sq_const' R _ hR2
  exact ⟨⟨β * r, by rw [rP, hr]; push_cast; ring⟩, ⟨α * r, by rw [rY, hr]; push_cast; ring⟩⟩

end
end CDB
