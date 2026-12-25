import Mathlib
import Conjectures.CenterManuscripts.PlaneGenusOneModel.U23

/-
SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (commit b9e3e81b17),
original module: Conjectures.CenterManuscripts.PlanePointedCubicReduction.
-/
namespace Conjectures.CenterManuscripts.PointedCubicProof

-- Certificate arithmetic adapted from PlaneCandidateTables.PullbackSearch.
abbrev T := List (ℤ × ℕ × ℕ)

noncomputable abbrev poly (l : T) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 :
    ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum

noncomputable abbrev Z (l : T) : Set (ℚ × ℚ) :=
  {u : ℚ × ℚ | MvPolynomial.aeval ![u.1, u.2] (poly l) = 0}

noncomputable abbrev q (l : T) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ) (poly l)

noncomputable abbrev absq (l : T) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l))

noncomputable abbrev high (l : T) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧
  ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [E.IsElliptic],
    ∀ x y : E.toAffine.FunctionField,
      MvPolynomial.aeval ![x, y] (poly l) = 0 →
        IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y

noncomputable abbrev K : Type := AlgebraicClosure ℚ

noncomputable abbrev par (l : T) : Prop :=
  ∃ x y : RatFunc K, MvPolynomial.aeval ![x, y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y)

noncomputable abbrev one (l : T) : Prop :=
  absq l ∧ ¬ high l ∧ ¬ par l

noncomputable abbrev bad (l : T) (u : ℚ × ℚ) : Prop :=
  u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i (poly l)) = 0

structure RationalMapWitness (l : T) (A B : ℚ) (r₁ d₁ r₂ d₂ : T) : Prop where
  isElliptic : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).IsElliptic
  ndvd_d₁ : ¬ (q l ∣ q d₁)
  ndvd_d₂ : ¬ (q l ∣ q d₂)
  nonconst : ∀ x₀ : ℚ, ¬ (q l ∣ q r₁ - MvPolynomial.C x₀ * q d₁)
  weierstrass_dvd : q l ∣ (q r₂) ^ 2 * (q d₁) ^ 3 -
    ((q r₁) ^ 3 + MvPolynomial.C A * (q r₁) * (q d₁) ^ 2 + MvPolynomial.C B * (q d₁) ^ 3) * (q d₂) ^ 2

private lemma isUnit_iff_deg_zero_field {F : Type} [Field F] {p : MvPolynomial (Fin 2) F}
    (hp : p ≠ 0) : IsUnit p ↔ p.totalDegree = 0 := by
  constructor
  · intro hu
    obtain ⟨u, rfl⟩ := hu
    have hmul : (u : MvPolynomial (Fin 2) F) * (u⁻¹ : (MvPolynomial (Fin 2) F)ˣ) = 1 := u.mul_inv
    have hdeg := congrArg MvPolynomial.totalDegree hmul
    rw [MvPolynomial.totalDegree_mul_of_isDomain hp (Units.ne_zero u⁻¹),
      MvPolynomial.totalDegree_one] at hdeg
    omega
  · intro h0
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hc0 : p.coeff 0 ≠ 0 := fun h => hp (by rw [hC, h, map_zero])
    rw [hC]
    exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

private lemma absq_imp_irred {l : T} (h : absq l) : Irreducible (q l) := by
  have hcomp : MvPolynomial.map (Int.castRingHom K) (poly l) =
      MvPolynomial.map (algebraMap ℚ K) (q l) := by
    dsimp only [q]
    rw [MvPolynomial.map_map]
    congr 1
  have hK : Irreducible (MvPolynomial.map (algebraMap ℚ K) (q l)) := hcomp ▸ h
  have hinj : Function.Injective (algebraMap ℚ K) := RingHom.injective (algebraMap ℚ K)
  have hdeg : ∀ g : MvPolynomial (Fin 2) ℚ,
      (MvPolynomial.map (algebraMap ℚ K) g).totalDegree = g.totalDegree := by
    intro g
    unfold MvPolynomial.totalDegree
    congr 1
    ext m
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  have hq0 : q l ≠ 0 := fun h0 => hK.ne_zero (by rw [h0, map_zero])
  refine ⟨fun hu => hK.not_isUnit (hu.map (MvPolynomial.map (algebraMap ℚ K))), fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := fun h0 => hq0 (by rw [hab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 => hq0 (by rw [hab, h0, mul_zero])
  have habK : MvPolynomial.map (algebraMap ℚ K) (q l) =
      MvPolynomial.map (algebraMap ℚ K) a * MvPolynomial.map (algebraMap ℚ K) b := by
    rw [hab, map_mul]
  rcases hK.isUnit_or_isUnit habK with hu | hu
  · left
    rw [isUnit_iff_deg_zero_field ha0, ← hdeg a]
    exact (isUnit_iff_deg_zero_field (fun h0 => ha0 (MvPolynomial.map_injective _ hinj (h0.trans (map_zero _).symm)))).mp hu
  · right
    rw [isUnit_iff_deg_zero_field hb0, ← hdeg b]
    exact (isUnit_iff_deg_zero_field (fun h0 => hb0 (MvPolynomial.map_injective _ hinj (h0.trans (map_zero _).symm)))).mp hu

private lemma isElliptic_iff_disc_ne_zero (A B : ℚ) :
    (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).IsElliptic ↔ 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  constructor
  · intro h h0
    exact h (by rw [h0]; ring)
  · intro h h0
    exact h (by linarith)

private lemma transverse {p : MvPolynomial (Fin 2) ℚ} (hp : Irreducible p) :
    ∃ i : Fin 2, ¬ p ∣ MvPolynomial.pderiv i p := by
  have ex : ∃ m : Fin 2 →₀ ℕ, m ≠ 0 ∧ p.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    have he : p = MvPolynomial.C (p.coeff 0) := by
      ext m
      by_cases e : m = 0
      · simp [e]
      rw [h m e, MvPolynomial.coeff_C_of_ne_zero e]
    have hne : p.coeff 0 ≠ 0 := fun he0 => hp.ne_zero (by rw [he, he0, map_zero])
    exact hp.not_isUnit (he.symm ▸ (isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C)
  obtain ⟨m, hm, hc⟩ := ex
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (Finsupp.ext h)
  let n := m - Finsupp.single i 1
  have hn : n + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have hnz : MvPolynomial.pderiv i p ≠ 0 := by
    have h : (MvPolynomial.pderiv i p).coeff n ≠ 0 := by
      rw [MvPolynomial.coeff_pderiv, hn]
      exact mul_ne_zero hc (by positivity)
    exact fun e => h (by simp [e])
  have hd : 0 < MvPolynomial.degreeOf i p := lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
    (MvPolynomial.degreeOf_le_iff.mp le_rfl m (MvPolynomial.mem_support_iff.mpr hc))
  have hlt : MvPolynomial.degreeOf i (MvPolynomial.pderiv i p) < MvPolynomial.degreeOf i p := by
    apply (MvPolynomial.degreeOf_lt_iff hd).mpr
    intro u hu
    have h := MvPolynomial.mem_support_iff.mp hu
    rw [MvPolynomial.coeff_pderiv] at h
    have le := MvPolynomial.degreeOf_le_iff.mp (le_refl (MvPolynomial.degreeOf i p)) _
      (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h))
    simpa using le
  refine ⟨i, ?_⟩
  rintro ⟨r, hr⟩
  have hrn : r ≠ 0 := fun he => hnz (by rw [hr, he, mul_zero])
  rw [hr, MvPolynomial.degreeOf_mul_eq hp.ne_zero hrn] at hlt
  omega

private lemma degreeOf_aeval_X_ne {R : Type} [CommRing R] [IsDomain R] (i j : Fin 2) (hij : i ≠ j)
    (f : Polynomial R) :
    MvPolynomial.degreeOf i (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin 2) R) f) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  have hmem : ∀ p : Polynomial R, ∀ m ∈ (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin 2) R) p).support,
      m i = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb =>
      intro m hm
      rw [map_add] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact ha m h
      · exact hb m h
    | monomial n c =>
      intro m hm
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        MvPolynomial.C_mul_X_pow_eq_monomial] at hm
      have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      rw [heq]
      simp [hij.symm]
  exact le_of_eq (hmem f m hm)

private lemma aeval_X_ne_zero_of_ne_zero {f : Polynomial ℤ} (hf : f ≠ 0) (j : Fin 2) :
    Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin 2) ℚ) f ≠ 0 := by
  intro h0
  let ev : MvPolynomial (Fin 2) ℚ →ₐ[ℤ] Polynomial ℚ :=
    (MvPolynomial.aeval (R := ℚ) (fun _ : Fin 2 => (Polynomial.X : Polynomial ℚ))).restrictScalars ℤ
  have h1 := congrArg ev h0
  rw [map_zero, ← Polynomial.aeval_algHom_apply] at h1
  have hX : ev (MvPolynomial.X j) = Polynomial.X := MvPolynomial.aeval_X _ j
  rw [hX] at h1
  have hmap : Polynomial.aeval (Polynomial.X : Polynomial ℚ) f = Polynomial.map (Int.castRingHom ℚ) f := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
      ← Polynomial.aeval_map_algebraMap (R := ℤ) (A := ℚ) (Polynomial.X : Polynomial ℚ) f,
      Polynomial.aeval_X_left_apply]
  rw [hmap] at h1
  apply hf
  ext n
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff n) h1
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at hc
  exact_mod_cast hc

private lemma not_dvd_of_both_eliminants {p g : MvPolynomial (Fin 2) ℚ} (hp : Irreducible p)
    (f₀ f₁ : Polynomial ℤ) (hf₀ : f₀ ≠ 0) (hf₁ : f₁ ≠ 0)
    (a₀ b₀ a₁ b₁ : MvPolynomial (Fin 2) ℚ)
    (h₀ : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) f₀ = a₀ * p + b₀ * g)
    (h₁ : Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) f₁ = a₁ * p + b₁ * g) :
    ¬ (p ∣ g) := by
  intro hpg
  have hdvd0 : p ∣ Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) f₀ := by
    rw [h₀]
    exact dvd_add (dvd_mul_left p a₀) (dvd_mul_of_dvd_right hpg b₀)
  have hdvd1 : p ∣ Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) f₁ := by
    rw [h₁]
    exact dvd_add (dvd_mul_left p a₁) (dvd_mul_of_dvd_right hpg b₁)
  have hne0 := aeval_X_ne_zero_of_ne_zero hf₀ 0
  have hne1 := aeval_X_ne_zero_of_ne_zero hf₁ 1
  obtain ⟨r₀, hr₀⟩ := hdvd0
  obtain ⟨r₁, hr₁⟩ := hdvd1
  have hr₀_ne : r₀ ≠ 0 := fun h => hne0 (by rw [hr₀, h, mul_zero])
  have hr₁_ne : r₁ ≠ 0 := fun h => hne1 (by rw [hr₁, h, mul_zero])
  have hmap0 : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) f₀ =
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (Polynomial.map (Int.castRingHom ℚ) f₀) := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
      Polynomial.aeval_map_algebraMap (R := ℤ) (A := ℚ)]
  have hmap1 : Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) f₁ =
      Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) (Polynomial.map (Int.castRingHom ℚ) f₁) := by
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
      Polynomial.aeval_map_algebraMap (R := ℤ) (A := ℚ)]
  have hdeg1 : MvPolynomial.degreeOf 1 p = 0 := by
    have h0' := degreeOf_aeval_X_ne (R := ℚ) 1 0 (by decide) (Polynomial.map (Int.castRingHom ℚ) f₀)
    rw [← hmap0, hr₀, MvPolynomial.degreeOf_mul_eq hp.ne_zero hr₀_ne] at h0'
    omega
  have hdeg0 : MvPolynomial.degreeOf 0 p = 0 := by
    have h1' := degreeOf_aeval_X_ne (R := ℚ) 0 1 (by decide) (Polynomial.map (Int.castRingHom ℚ) f₁)
    rw [← hmap1, hr₁, MvPolynomial.degreeOf_mul_eq hp.ne_zero hr₁_ne] at h1'
    omega
  have htot : p.totalDegree = 0 := by
    rw [MvPolynomial.totalDegree]
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun m hm => ?_
    have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero (hdeg0 ▸ MvPolynomial.degreeOf_le_iff.mp le_rfl m hm)
    have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero (hdeg1 ▸ MvPolynomial.degreeOf_le_iff.mp le_rfl m hm)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, hm0, hm1]
  exact hp.not_isUnit ((isUnit_iff_deg_zero_field hp.ne_zero).mpr htot)

private noncomputable def jacPoly (f r₁ d₁ : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  (MvPolynomial.pderiv 0 r₁ * d₁ - r₁ * MvPolynomial.pderiv 0 d₁) * MvPolynomial.pderiv 1 f -
  (MvPolynomial.pderiv 1 r₁ * d₁ - r₁ * MvPolynomial.pderiv 1 d₁) * MvPolynomial.pderiv 0 f

private lemma nonconst_of_not_dvd_jac {f r₁ d₁ : MvPolynomial (Fin 2) ℚ}
    (hjac : ¬ (f ∣ jacPoly f r₁ d₁)) :
    ∀ x₀ : ℚ, ¬ (f ∣ r₁ - MvPolynomial.C x₀ * d₁) := by
  intro x₀ ⟨g, hg⟩
  apply hjac
  have hr₁ : r₁ = MvPolynomial.C x₀ * d₁ + f * g := by linear_combination hg
  refine ⟨(MvPolynomial.pderiv 0 g * d₁ - g * MvPolynomial.pderiv 0 d₁) * MvPolynomial.pderiv 1 f -
    (MvPolynomial.pderiv 1 g * d₁ - g * MvPolynomial.pderiv 1 d₁) * MvPolynomial.pderiv 0 f, ?_⟩
  unfold jacPoly
  rw [hr₁]
  simp only [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
  ring

private lemma poly_deriv_proportional {F : Type} [Field F] [CharZero F] (p q : Polynomial F) (hp : p ≠ 0)
    (h : p * Polynomial.derivative q = Polynomial.derivative p * q) :
    ∃ a : F, q = Polynomial.C a * p := by
  have hlc_deriv : ∀ f : Polynomial F, 0 < f.natDegree →
      (Polynomial.derivative f).leadingCoeff = (f.natDegree : F) * f.leadingCoeff := by
    intro f hf
    have hnd : (Polynomial.derivative f).natDegree = f.natDegree - 1 := by
      apply le_antisymm (Polynomial.natDegree_derivative_le f)
      apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hf]
      have hne1 : ((f.natDegree - 1 : ℕ) : F) + 1 ≠ 0 := by
        rw [Nat.cast_sub hf, Nat.cast_one, sub_add_cancel]
        exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hf)
      have hne2 : f.coeff f.natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr fun h0 => by simp [h0] at hf
      exact mul_ne_zero hne2 hne1
    rw [Polynomial.leadingCoeff, hnd, Polynomial.coeff_derivative, Nat.sub_add_cancel hf,
      Polynomial.leadingCoeff, Nat.cast_sub hf, Nat.cast_one]
    ring
  have hdeg : ∀ r : Polynomial F, r ≠ 0 →
      p * Polynomial.derivative r = Polynomial.derivative p * r →
      r.natDegree = p.natDegree := by
    intro r hr hpr
    by_cases hp0 : p.natDegree = 0
    · have hdp : Polynomial.derivative p = 0 := Polynomial.derivative_eq_zero.mpr hp0
      rw [hdp, zero_mul] at hpr
      have hdr : Polynomial.derivative r = 0 := (mul_eq_zero.mp hpr).resolve_left hp
      exact (Polynomial.derivative_eq_zero.mp hdr).trans hp0.symm
    · have hp_pos : 0 < p.natDegree := Nat.pos_of_ne_zero hp0
      have hdp0 : Polynomial.derivative p ≠ 0 := fun h0 => hp0 (Polynomial.derivative_eq_zero.mp h0)
      have hdr0 : Polynomial.derivative r ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hpr
        exact mul_ne_zero hdp0 hr hpr.symm
      have hr0 : r.natDegree ≠ 0 := fun h0 => hdr0 (Polynomial.derivative_eq_zero.mpr h0)
      have hlc := congrArg Polynomial.leadingCoeff hpr
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
        hlc_deriv p hp_pos, hlc_deriv r (Nat.pos_of_ne_zero hr0)] at hlc
      have hpl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      have hrl : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr
      have hcast : (r.natDegree : F) = (p.natDegree : F) := by
        rw [← mul_assoc, mul_comm p.leadingCoeff] at hlc
        exact mul_right_cancel₀ hpl (mul_right_cancel₀ hrl hlc)
      exact_mod_cast hcast
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  have hd : q.natDegree = p.natDegree := hdeg q hq h
  let a : F := q.leadingCoeff / p.leadingCoeff
  refine ⟨a, ?_⟩
  let r : Polynomial F := q - Polynomial.C a * p
  have hr_eq : p * Polynomial.derivative r = Polynomial.derivative p * r := by
    simp only [r, map_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    linear_combination h
  have hr0 : r = 0 := by
    by_contra hr
    have hrd : r.natDegree = p.natDegree := hdeg r hr hr_eq
    have hcoeff : r.coeff p.natDegree = 0 := by
      simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rw [← hd, Polynomial.coeff_natDegree, hd, Polynomial.coeff_natDegree]
      have hpl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      dsimp only [a]
      field_simp [hpl]
      ring
    have hne : r.coeff r.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr
    rw [hrd] at hne
    exact hne hcoeff
  exact sub_eq_zero.mp hr0

private lemma linear_functional_descent {L : Type} [Field L] [Algebra ℚ L]
    (f r₁ d₁ : MvPolynomial (Fin 2) ℚ) (hd₁ : ¬ f ∣ d₁) (α : L)
    (hdvd : MvPolynomial.map (algebraMap ℚ L) f ∣
      MvPolynomial.map (algebraMap ℚ L) r₁ - MvPolynomial.C α * MvPolynomial.map (algebraMap ℚ L) d₁) :
    ∃ x₀ : ℚ, f ∣ r₁ - MvPolynomial.C x₀ * d₁ := by
  classical
  let mapLin : (L →ₗ[ℚ] ℚ) → MvPolynomial (Fin 2) L → MvPolynomial (Fin 2) ℚ :=
    fun φ p => ∑ m ∈ p.support, MvPolynomial.monomial m (φ (p.coeff m))
  have mapLin_coeff : ∀ (φ : L →ₗ[ℚ] ℚ) (p : MvPolynomial (Fin 2) L) (m : Fin 2 →₀ ℕ),
      (mapLin φ p).coeff m = φ (p.coeff m) := by
    intro φ p m
    simp only [mapLin, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
  have mapLin_sub : ∀ (φ : L →ₗ[ℚ] ℚ) (p q : MvPolynomial (Fin 2) L),
      mapLin φ (p - q) = mapLin φ p - mapLin φ q := by
    intro φ p q
    ext m
    rw [MvPolynomial.coeff_sub, mapLin_coeff, mapLin_coeff, mapLin_coeff, MvPolynomial.coeff_sub,
      map_sub]
  have mapLin_mul_map : ∀ (φ : L →ₗ[ℚ] ℚ) (g : MvPolynomial (Fin 2) L) (h : MvPolynomial (Fin 2) ℚ),
      mapLin φ (g * MvPolynomial.map (algebraMap ℚ L) h) = mapLin φ g * h := by
    intro φ g h
    ext m
    rw [mapLin_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MvPolynomial.coeff_map, mul_comm (g.coeff x.1), ← Algebra.smul_def, map_smul,
      smul_eq_mul, mul_comm, mapLin_coeff]
  have mapLin_C : ∀ (φ : L →ₗ[ℚ] ℚ) (c : L),
      mapLin φ (MvPolynomial.C c) = MvPolynomial.C (φ c) := by
    intro φ c
    ext m
    rw [mapLin_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
    split_ifs <;> simp
  obtain ⟨g, hg⟩ := hdvd
  by_cases hmem : α ∈ Set.range (algebraMap ℚ L)
  · obtain ⟨x₀, hx₀⟩ := hmem
    refine ⟨x₀, ?_⟩
    have hker : LinearMap.ker (Algebra.linearMap ℚ L) = ⊥ :=
      LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap ℚ L))
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ L) hker
    have hπ1 : π 1 = 1 := by
      have := congrArg (fun u => u 1) hπ
      simpa [Algebra.linearMap_apply] using this
    have hmap : MvPolynomial.map (algebraMap ℚ L) (r₁ - MvPolynomial.C x₀ * d₁) =
        g * MvPolynomial.map (algebraMap ℚ L) f := by
      rw [map_sub, map_mul, MvPolynomial.map_C, hx₀, mul_comm g]
      exact hg
    have hres := congrArg (mapLin π) hmap
    have h1 : ∀ h : MvPolynomial (Fin 2) ℚ,
        mapLin π (MvPolynomial.map (algebraMap ℚ L) h) = h := by
      intro h
      have hmul := mapLin_mul_map π (MvPolynomial.C 1) h
      rw [mapLin_C, hπ1, map_one, one_mul, map_one, one_mul] at hmul
      exact hmul
    rw [h1, mapLin_mul_map] at hres
    exact ⟨mapLin π g, by linear_combination hres⟩
  · exfalso
    let S : Submodule ℚ L := LinearMap.range (Algebra.linearMap ℚ L)
    have hαS : α ∉ S := fun h => hmem (by simpa [S] using h)
    let qα : L ⧸ S := S.mkQ α
    have hqα : qα ≠ 0 := fun h => hαS ((Submodule.Quotient.mk_eq_zero S).mp h)
    let M : ℚ →ₗ[ℚ] (L ⧸ S) := LinearMap.toSpanSingleton ℚ (L ⧸ S) qα
    have hMker : LinearMap.ker M = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro a b hab
      have hsub : (a - b) • qα = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact hab
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hqα)
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective M hMker
    let φ : L →ₗ[ℚ] ℚ := ψ.comp S.mkQ
    have hφ1 : φ 1 = 0 := by
      have h1S : (1 : L) ∈ S := ⟨1, by simp [Algebra.linearMap_apply]⟩
      change ψ (S.mkQ 1) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr h1S, map_zero]
    have hφα : φ α = 1 := by
      have := congrArg (fun u => u 1) hψ
      simpa [φ, M, qα] using this
    have hres := congrArg (mapLin φ) hg
    rw [mapLin_sub, mul_comm (MvPolynomial.map (algebraMap ℚ L) f), mapLin_mul_map,
      show MvPolynomial.map (algebraMap ℚ L) r₁ =
        MvPolynomial.C (1 : L) * MvPolynomial.map (algebraMap ℚ L) r₁ by simp,
      mapLin_mul_map, mapLin_C, hφ1, map_zero, zero_mul, zero_sub, mapLin_mul_map, mapLin_C,
      hφα, map_one, one_mul] at hres
    exact hd₁ ⟨-(mapLin φ g), by linear_combination -hres⟩

private lemma homog_multiset_prod (S : Multiset K) (x y : MvPolynomial (Fin 2) K) :
    (∑ k ∈ Finset.range (S.card + 1),
      MvPolynomial.C ((S.map fun α => Polynomial.X - Polynomial.C α).prod.coeff k) *
        x ^ k * y ^ (S.card - k)) =
    (S.map fun α => x - MvPolynomial.C α * y).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons α S ih =>
    set P : Polynomial K := (S.map fun β => Polynomial.X - Polynomial.C β).prod
    have hP_deg : P.natDegree ≤ S.card := by
      calc P.natDegree ≤ ((S.map fun β => Polynomial.X - Polynomial.C β).map Polynomial.natDegree).sum :=
            Polynomial.natDegree_multiset_prod_le _
        _ = (S.map fun _ => 1).sum := by
            rw [Multiset.map_map]
            simp
        _ = S.card := by simp
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons]
    rw [← ih]
    have hmul : (Polynomial.X - Polynomial.C α) * P = Polynomial.X * P - Polynomial.C α * P := by ring
    have hcoeff : ∀ k, ((Polynomial.X - Polynomial.C α) * P).coeff k =
        (if k = 0 then 0 else P.coeff (k - 1)) - α * P.coeff k := by
      intro k
      rw [hmul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ j => simp
    have hS_zero : P.coeff (S.card + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hsplit : ∑ k ∈ Finset.range (S.card + 1 + 1),
        MvPolynomial.C (((Polynomial.X - Polynomial.C α) * P).coeff k) *
          x ^ k * y ^ (S.card + 1 - k) =
        (∑ k ∈ Finset.range (S.card + 1),
          MvPolynomial.C (P.coeff k) * x ^ (k + 1) * y ^ (S.card - k)) -
        (∑ k ∈ Finset.range (S.card + 1),
          MvPolynomial.C (α * P.coeff k) * x ^ k * y ^ (S.card + 1 - k)) := by
      have hstep : ∀ k, MvPolynomial.C (((Polynomial.X - Polynomial.C α) * P).coeff k) *
          x ^ k * y ^ (S.card + 1 - k) =
          (if k = 0 then 0 else MvPolynomial.C (P.coeff (k - 1)) * x ^ k * y ^ (S.card + 1 - k)) -
          MvPolynomial.C (α * P.coeff k) * x ^ k * y ^ (S.card + 1 - k) := by
        intro k
        rw [hcoeff k, map_sub]
        split_ifs <;> simp [sub_mul]
      simp_rw [hstep]
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_range_succ']
        simp
      · rw [Finset.sum_range_succ, hS_zero, mul_zero, map_zero, zero_mul, zero_mul, add_zero]
    rw [hsplit, sub_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkle : k ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : y ^ (S.card + 1 - k) = y * y ^ (S.card - k) := by
        rw [show S.card + 1 - k = (S.card - k) + 1 by omega, pow_succ]
        ring
      rw [hpow, map_mul]
      ring

private lemma isAlgebraic_over_ratFunc
    {F : Type} [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F]
    (f r₁ d₁ : MvPolynomial (Fin 2) ℚ)
    (π : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] F)
    (hπ_zero : ∀ g, π g = 0 ↔ f ∣ g)
    (hu_eq : π (MvPolynomial.X 0) = algebraMap (RatFunc ℚ) F RatFunc.X)
    (hdy : ¬ f ∣ MvPolynomial.pderiv 1 f) :
    IsAlgebraic (RatFunc ℚ) (π r₁ / π d₁) := by
  classical
  let A := MvPolynomial (Fin 2) ℚ
  let v : F := π (MvPolynomial.X 1)
  let evY : A →ₐ[ℚ] Polynomial (RatFunc ℚ) :=
    MvPolynomial.aeval ![Polynomial.C RatFunc.X, Polynomial.X]
  have hevY_C : ∀ c : ℚ, evY (MvPolynomial.C c) = Polynomial.C (algebraMap ℚ (RatFunc ℚ) c) := by
    intro c
    change MvPolynomial.aeval ![Polynomial.C RatFunc.X, Polynomial.X] (MvPolynomial.C c) = _
    rw [MvPolynomial.aeval_C]
    rfl
  have hevY_X0 : evY (MvPolynomial.X 0) = Polynomial.C RatFunc.X := by
    change MvPolynomial.aeval ![Polynomial.C RatFunc.X, Polynomial.X] (MvPolynomial.X 0) = _
    rw [MvPolynomial.aeval_X]
    rfl
  have hevY_X1 : evY (MvPolynomial.X 1) = Polynomial.X := by
    change MvPolynomial.aeval ![Polynomial.C RatFunc.X, Polynomial.X] (MvPolynomial.X 1) = _
    rw [MvPolynomial.aeval_X]
    rfl
  have hevY_comp : ∀ g : A, Polynomial.aeval v (evY g) = π g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c =>
      rw [hevY_C, Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) F,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    | add a b ha hb =>
      rw [map_add, map_add, map_add, ha, hb]
    | mul_X a k ha =>
      rw [map_mul, map_mul, map_mul, ha]
      congr 1
      fin_cases k
      · change Polynomial.aeval v (evY (MvPolynomial.X 0)) = π (MvPolynomial.X 0)
        rw [hevY_X0, Polynomial.aeval_C, hu_eq]
      · change Polynomial.aeval v (evY (MvPolynomial.X 1)) = v
        rw [hevY_X1, Polynomial.aeval_X]
  have hevY_deriv : ∀ g : A, Polynomial.derivative (evY g) = evY (MvPolynomial.pderiv 1 g) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c =>
      rw [hevY_C, Polynomial.derivative_C, MvPolynomial.pderiv_C, map_zero]
    | add a b ha hb =>
      rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul_X a k ha =>
      rw [map_mul, Polynomial.derivative_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, ha]
      congr 1
      fin_cases k
      · change evY a * Polynomial.derivative (evY (MvPolynomial.X 0)) =
          evY a * evY (MvPolynomial.pderiv 1 (MvPolynomial.X 0))
        rw [hevY_X0, Polynomial.derivative_C, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
          map_zero]
      · change evY a * Polynomial.derivative (evY (MvPolynomial.X 1)) =
          evY a * evY (MvPolynomial.pderiv 1 (MvPolynomial.X 1))
        rw [hevY_X1, Polynomial.derivative_X, MvPolynomial.pderiv_X_self, map_one]
  have hv_alg : IsAlgebraic (RatFunc ℚ) v := by
    refine ⟨evY f, ?_, ?_⟩
    · intro h0
      have h1 : Polynomial.aeval v (Polynomial.derivative (evY f)) = 0 := by
        rw [h0, map_zero, map_zero]
      rw [hevY_deriv, hevY_comp] at h1
      exact hdy ((hπ_zero _).mp h1)
    · rw [hevY_comp, (hπ_zero f).mpr dvd_rfl]
  let L : IntermediateField (RatFunc ℚ) F := IntermediateField.adjoin (RatFunc ℚ) {v}
  have _hL_fin : FiniteDimensional (RatFunc ℚ) L :=
    IntermediateField.adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp hv_alg)
  have hπ_mem : ∀ g : A, π g ∈ L := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c =>
      have hc : π (MvPolynomial.C c) = algebraMap (RatFunc ℚ) F (algebraMap ℚ (RatFunc ℚ) c) := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) F]
      rw [hc]
      exact L.algebraMap_mem _
    | add a b ha hb =>
      rw [map_add]
      exact L.add_mem ha hb
    | mul_X a k ha =>
      rw [map_mul]
      refine L.mul_mem ha ?_
      fin_cases k
      · change π (MvPolynomial.X 0) ∈ L
        rw [hu_eq]
        exact L.algebraMap_mem _
      · exact IntermediateField.subset_adjoin (RatFunc ℚ) {v} (Set.mem_singleton v)
  have hz_mem : π r₁ / π d₁ ∈ L := L.div_mem (hπ_mem r₁) (hπ_mem d₁)
  have hz_int_L : IsIntegral (RatFunc ℚ) (⟨π r₁ / π d₁, hz_mem⟩ : L) := Algebra.IsIntegral.isIntegral _
  exact isAlgebraic_iff_isIntegral.mpr (hz_int_L.map L.val)

private lemma exists_rat_annihilator_of_jac
    {F : Type} [Field F] [Algebra ℚ F] [Algebra (RatFunc ℚ) F] [IsScalarTower ℚ (RatFunc ℚ) F]
    (f r₁ d₁ : MvPolynomial (Fin 2) ℚ)
    (π : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] F)
    (hπ_zero : ∀ g, π g = 0 ↔ f ∣ g)
    (hemb_alg : ∀ p : Polynomial ℚ,
      algebraMap (RatFunc ℚ) F (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) =
        Polynomial.aeval (π (MvPolynomial.X 0)) p)
    (hu_inj : Function.Injective (Polynomial.aeval (π (MvPolynomial.X 0)) : Polynomial ℚ →ₐ[ℚ] F))
    (hdy : ¬ f ∣ MvPolynomial.pderiv 1 f)
    (hd₁ : ¬ f ∣ d₁)
    (hjac : f ∣ jacPoly f r₁ d₁)
    (hz_alg : IsAlgebraic (RatFunc ℚ) (π r₁ / π d₁)) :
    ∃ m₀ : Polynomial ℚ, m₀.Monic ∧ Polynomial.aeval (π r₁ / π d₁) m₀ = 0 := by
  classical
  let A := MvPolynomial (Fin 2) ℚ
  let u : F := π (MvPolynomial.X 0)
  let z : F := π r₁ / π d₁
  let m : Polynomial (RatFunc ℚ) := minpoly (RatFunc ℚ) z
  have hm_monic : m.Monic := minpoly.monic (isAlgebraic_iff_isIntegral.mp hz_alg)
  have hm_eval : Polynomial.aeval z m = 0 := minpoly.aeval (RatFunc ℚ) z
  let n : ℕ := m.natDegree
  have hclear : ∃ (D : Polynomial ℚ) (c : ℕ → Polynomial ℚ),
      D ≠ 0 ∧ c n = D ∧
      ∀ k ≤ n, m.coeff k = algebraMap (Polynomial ℚ) (RatFunc ℚ) (c k) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) D := by
    have hcoeff : ∀ k : ℕ, ∃ a b : Polynomial ℚ, b ≠ 0 ∧
        m.coeff k = algebraMap (Polynomial ℚ) (RatFunc ℚ) a /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) b := by
      intro k
      obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := Polynomial ℚ) (m.coeff k)
      exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩
    choose num den hden_ne hden_eq using hcoeff
    let D : Polynomial ℚ := ∏ i ∈ Finset.range n, den i
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hden_ne i
    let c : ℕ → Polynomial ℚ := fun k =>
      if k < n then num k * (∏ i ∈ (Finset.range n).erase k, den i) else D
    refine ⟨D, c, hD_ne, by simp [c], fun k hk => ?_⟩
    by_cases hkn : k < n
    · have hkmem : k ∈ Finset.range n := Finset.mem_range.mpr hkn
      have hD_split : D = den k * (∏ i ∈ (Finset.range n).erase k, den i) :=
        (Finset.mul_prod_erase (Finset.range n) den hkmem).symm
      have hprod_ne : (algebraMap (Polynomial ℚ) (RatFunc ℚ))
          (∏ i ∈ (Finset.range n).erase k, den i) ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective _ _)
          (mem_nonZeroDivisors_of_ne_zero
            (Finset.prod_ne_zero_iff.mpr fun i _ => hden_ne i))
      have hdenk_ne : (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (den k) ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective _ _)
          (mem_nonZeroDivisors_of_ne_zero (hden_ne k))
      simp only [c, hkn, ↓reduceIte, map_mul, hD_split]
      rw [hden_eq k]
      field_simp [hdenk_ne, hprod_ne]
    · have hkeq : k = n := by omega
      subst hkeq
      simp only [c, lt_irrefl, ↓reduceIte]
      have hD_map_ne : algebraMap (Polynomial ℚ) (RatFunc ℚ) D ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective _ _)
          (mem_nonZeroDivisors_of_ne_zero hD_ne)
      rw [div_self hD_map_ne]
      exact hm_monic.coeff_natDegree
  obtain ⟨D, c, hD_ne, hcn, hc_eq⟩ := hclear
  let δ : Derivation ℚ A A :=
    (MvPolynomial.pderiv 1 f) • MvPolynomial.pderiv 0 -
    (MvPolynomial.pderiv 0 f) • MvPolynomial.pderiv 1
  have hδ_f : δ f = 0 := by
    change MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 0 f -
      MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 f = 0
    ring
  have hδ_poly0 : ∀ p : Polynomial ℚ,
      δ (Polynomial.aeval (MvPolynomial.X 0 : A) p) =
        Polynomial.aeval (MvPolynomial.X 0 : A) (Polynomial.derivative p) * MvPolynomial.pderiv 1 f := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [map_add, ha, hb]
      ring
    | monomial k a =>
      simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Polynomial.derivative_monomial,
        map_mul, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
      have hC0 : δ (MvPolynomial.C a) = 0 := Derivation.map_algebraMap δ a
      have hX0 : δ (MvPolynomial.X 0) = MvPolynomial.pderiv 1 f := by
        change MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 0 (MvPolynomial.X 0) -
          MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 (MvPolynomial.X 0) = MvPolynomial.pderiv 1 f
        rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        ring
      rw [hC0, hX0]
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one, map_natCast]
        ring
  have hδ_r₁d₁ : δ r₁ * d₁ - r₁ * δ d₁ = jacPoly f r₁ d₁ := by
    change (MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 0 r₁ -
        MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 r₁) * d₁ -
      r₁ * (MvPolynomial.pderiv 1 f * MvPolynomial.pderiv 0 d₁ -
        MvPolynomial.pderiv 0 f * MvPolynomial.pderiv 1 d₁) = jacPoly f r₁ d₁
    unfold jacPoly
    ring
  have hπ_d₁_ne : π d₁ ≠ 0 := fun h0 => hd₁ ((hπ_zero _).mp h0)
  have hπ_dy_ne : π (MvPolynomial.pderiv 1 f) ≠ 0 := fun h0 => hdy ((hπ_zero _).mp h0)
  have hπ_rel : π (δ r₁) * π d₁ = π r₁ * π (δ d₁) := by
    have h0 : π (jacPoly f r₁ d₁) = 0 := (hπ_zero _).mpr hjac
    rw [← hδ_r₁d₁, map_sub, map_mul, map_mul, sub_eq_zero] at h0
    exact h0
  have hD_u : Polynomial.aeval u D ≠ 0 := fun h0 => hD_ne (hu_inj (h0.trans (map_zero _).symm))
  have hsum_orig : ∑ k ∈ Finset.range (n + 1), Polynomial.aeval u (c k) * z ^ k = 0 := by
    have hm_sum : Polynomial.aeval z m =
        ∑ k ∈ Finset.range (n + 1), algebraMap (RatFunc ℚ) F (m.coeff k) * z ^ k := by
      rw [Polynomial.aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => Algebra.smul_def _ _
    rw [hm_sum] at hm_eval
    have hmul := congrArg (fun t => Polynomial.aeval u D * t) hm_eval
    rw [mul_zero, Finset.mul_sum] at hmul
    refine Eq.trans ?_ hmul
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hc_eq k hkle, map_div₀, hemb_alg, hemb_alg]
    dsimp only [u] at hD_u ⊢
    field_simp [hD_u]
  let H : A := ∑ k ∈ Finset.range (n + 1),
    Polynomial.aeval (MvPolynomial.X 0 : A) (c k) * r₁ ^ k * d₁ ^ (n - k)
  have hπ_H : π H = 0 := by
    have hπH_eq : π H = (π d₁) ^ n * ∑ k ∈ Finset.range (n + 1), Polynomial.aeval u (c k) * z ^ k := by
      simp only [H, map_sum, map_mul, map_pow, ← Polynomial.aeval_algHom_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [z, u]
      rw [div_pow]
      have hpow : (π d₁) ^ n = (π d₁) ^ k * (π d₁) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkle]
      rw [hpow]
      field_simp [hπ_d₁_ne]
    rw [hπH_eq, hsum_orig, mul_zero]
  have hπ_δH : π (δ H) = 0 := by
    obtain ⟨Q, hQ⟩ := (hπ_zero H).mp hπ_H
    rw [hQ, Derivation.leibniz, hδ_f, smul_zero, add_zero, smul_eq_mul, map_mul,
      (hπ_zero f).mpr dvd_rfl, zero_mul]
  have hterm_δ : ∀ k ≤ n,
      π (δ (r₁ ^ k * d₁ ^ (n - k))) * π d₁ = (n : F) * π (r₁ ^ k * d₁ ^ (n - k)) * π (δ d₁) := by
    intro k hkle
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, map_add, map_mul, map_pow, map_natCast]
    have h1 : (k : F) * π r₁ ^ (k - 1) * π (δ r₁) * π d₁ ^ (n - k) * π d₁ =
        (k : F) * π r₁ ^ k * π d₁ ^ (n - k) * π (δ d₁) := by
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel]
        calc ((j + 1 : ℕ) : F) * π r₁ ^ j * π (δ r₁) * π d₁ ^ (n - (j + 1)) * π d₁
            = ((j + 1 : ℕ) : F) * π r₁ ^ j * π d₁ ^ (n - (j + 1)) * (π (δ r₁) * π d₁) := by ring
          _ = ((j + 1 : ℕ) : F) * π r₁ ^ j * π d₁ ^ (n - (j + 1)) * (π r₁ * π (δ d₁)) := by rw [hπ_rel]
          _ = ((j + 1 : ℕ) : F) * π r₁ ^ (j + 1) * π d₁ ^ (n - (j + 1)) * π (δ d₁) := by rw [pow_succ]; ring
    have h2 : π r₁ ^ k * ((n - k : ℕ) : F) * π d₁ ^ (n - k - 1) * π (δ d₁) * π d₁ =
        ((n - k : ℕ) : F) * π r₁ ^ k * π d₁ ^ (n - k) * π (δ d₁) := by
      cases hnk : n - k with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    calc (π r₁ ^ k * (((n - k : ℕ) : F) * (π d₁ ^ (n - k - 1) * π (δ d₁))) +
          π d₁ ^ (n - k) * ((k : F) * (π r₁ ^ (k - 1) * π (δ r₁)))) * π d₁
        = (π r₁ ^ k * ((n - k : ℕ) : F) * π d₁ ^ (n - k - 1) * π (δ d₁) * π d₁) +
          ((k : F) * π r₁ ^ (k - 1) * π (δ r₁) * π d₁ ^ (n - k) * π d₁) := by ring
      _ = ((n - k : ℕ) : F) * π r₁ ^ k * π d₁ ^ (n - k) * π (δ d₁) +
          (k : F) * π r₁ ^ k * π d₁ ^ (n - k) * π (δ d₁) := by rw [h1, h2]
      _ = (((n - k : ℕ) + k : ℕ) : F) * (π r₁ ^ k * π d₁ ^ (n - k)) * π (δ d₁) := by push_cast; ring
      _ = (n : F) * (π r₁ ^ k * π d₁ ^ (n - k)) * π (δ d₁) := by rw [Nat.sub_add_cancel hkle]
  have hsum_deriv : ∑ k ∈ Finset.range (n + 1),
      Polynomial.aeval u (Polynomial.derivative (c k)) * z ^ k = 0 := by
    have h0 : π (δ H) * π d₁ = 0 := by rw [hπ_δH, zero_mul]
    have hcalc : π (δ H) * π d₁ =
        π (MvPolynomial.pderiv 1 f) * π d₁ *
          (∑ k ∈ Finset.range (n + 1),
            Polynomial.aeval u (Polynomial.derivative (c k)) * π r₁ ^ k * π d₁ ^ (n - k)) +
        (n : F) * π (δ d₁) * π H := by
      have hH_rew : H = ∑ k ∈ Finset.range (n + 1),
          Polynomial.aeval (MvPolynomial.X 0 : A) (c k) * (r₁ ^ k * d₁ ^ (n - k)) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hH_rew, map_sum, map_sum, map_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδ_poly0, map_add, map_mul, add_mul]
      have hA : π (Polynomial.aeval (MvPolynomial.X 0 : A) (c k)) * π (δ (r₁ ^ k * d₁ ^ (n - k))) * π d₁ =
          (n : F) * π (δ d₁) * (π (Polynomial.aeval (MvPolynomial.X 0 : A) (c k)) * π (r₁ ^ k * d₁ ^ (n - k))) := by
        rw [mul_assoc, hterm_δ k hkle]
        ring
      rw [hA]
      simp only [map_mul, map_pow, ← Polynomial.aeval_algHom_apply]
      dsimp only [u]
      ring
    rw [hcalc, hπ_H, mul_zero, add_zero] at h0
    have hsum_num : ∑ k ∈ Finset.range (n + 1),
        Polynomial.aeval u (Polynomial.derivative (c k)) * π r₁ ^ k * π d₁ ^ (n - k) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hπ_dy_ne hπ_d₁_ne)
    have hdiv : (π d₁) ^ n *
        (∑ k ∈ Finset.range (n + 1), Polynomial.aeval u (Polynomial.derivative (c k)) * z ^ k) = 0 := by
      rw [Finset.mul_sum]
      refine Eq.trans ?_ hsum_num
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [z]
      rw [div_pow]
      have hpow : (π d₁) ^ n = (π d₁) ^ k * (π d₁) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkle]
      rw [hpow]
      field_simp [hπ_d₁_ne]
    exact (mul_eq_zero.mp hdiv).resolve_left (pow_ne_zero n hπ_d₁_ne)
  let g_rf : Polynomial (RatFunc ℚ) :=
    ∑ k ∈ Finset.range n,
      Polynomial.monomial k (algebraMap (Polynomial ℚ) (RatFunc ℚ)
        (D * Polynomial.derivative (c k) - Polynomial.derivative D * c k))
  have hg_eval : Polynomial.aeval z g_rf = 0 := by
    simp only [g_rf, map_sum, Polynomial.aeval_monomial, hemb_alg, map_sub, map_mul]
    rw [Finset.sum_range_succ, hcn] at hsum_deriv hsum_orig
    have hcomb : Polynomial.aeval u D *
        ((∑ k ∈ Finset.range n, Polynomial.aeval u (Polynomial.derivative (c k)) * z ^ k) +
          Polynomial.aeval u (Polynomial.derivative D) * z ^ n) -
        Polynomial.aeval u (Polynomial.derivative D) *
        ((∑ k ∈ Finset.range n, Polynomial.aeval u (c k) * z ^ k) +
          Polynomial.aeval u D * z ^ n) = 0 := by
      rw [hsum_deriv, hsum_orig]
      ring
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum] at hcomb
    have hsub : ∑ k ∈ Finset.range n,
        (Polynomial.aeval u D * (Polynomial.aeval u (Polynomial.derivative (c k)) * z ^ k) -
         Polynomial.aeval u (Polynomial.derivative D) * (Polynomial.aeval u (c k) * z ^ k)) = 0 := by
      rw [Finset.sum_sub_distrib]
      linear_combination hcomb
    refine Eq.trans ?_ hsub
    refine Finset.sum_congr rfl fun k _ => by ring
  have hg_zero : g_rf = 0 := by
    by_contra hne
    have hdvd : m ∣ g_rf := minpoly.dvd (RatFunc ℚ) z hg_eval
    have hle : m.natDegree ≤ g_rf.natDegree := Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt : g_rf.natDegree < n := by
      apply (Polynomial.natDegree_lt_iff_degree_lt hne).mpr
      apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk =>
        lt_of_le_of_lt (Polynomial.degree_monomial_le _ _)
          (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
    omega
  have hcoeff_sum : ∀ (s : Finset ℕ) (P : ℕ → Polynomial (RatFunc ℚ)) (k : ℕ),
      (∑ i ∈ s, P i).coeff k = ∑ i ∈ s, (P i).coeff k := by
    intro s P k
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha _ => simp
  have hprop : ∀ k : ℕ, ∃ a : ℚ, k < n → c k = Polynomial.C a * D := by
    intro k
    by_cases hk : k < n
    · have hc0 := congrArg (fun p => p.coeff k) hg_zero
      rw [show g_rf.coeff k = ∑ i ∈ Finset.range n,
          (Polynomial.monomial i (algebraMap (Polynomial ℚ) (RatFunc ℚ)
            (D * Polynomial.derivative (c i) - Polynomial.derivative D * c i))).coeff k from
        hcoeff_sum _ _ k] at hc0
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Polynomial.coeff_zero,
        Finset.sum_ite_eq', Finset.mem_range.mpr hk, ↓reduceIte] at hc0
      have hzero : D * Polynomial.derivative (c k) - Polynomial.derivative D * c k = 0 :=
        (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))).mp hc0
      obtain ⟨a, ha⟩ := poly_deriv_proportional D (c k) hD_ne (sub_eq_zero.mp hzero)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose a ha using hprop
  let m₀ : Polynomial ℚ :=
    Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.monomial k (a k)
  have hm₀_lt : (∑ k ∈ Finset.range n, Polynomial.monomial k (a k)).degree <
      (Polynomial.X ^ n : Polynomial ℚ).degree := by
    rw [Polynomial.degree_X_pow]
    apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk =>
      lt_of_le_of_lt (Polynomial.degree_monomial_le _ _)
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
  refine ⟨m₀, (Polynomial.monic_X_pow n).add_of_left hm₀_lt, ?_⟩
  change Polynomial.aeval z m₀ = 0
  apply mul_left_cancel₀ hD_u
  rw [mul_zero, ← hsum_orig, Finset.sum_range_succ, hcn]
  simp only [m₀, map_add, map_pow, map_sum, Polynomial.aeval_X, Polynomial.aeval_monomial,
    mul_add, Finset.mul_sum]
  have h1 : Polynomial.aeval u D * ∑ k ∈ Finset.range n, algebraMap ℚ F (a k) * z ^ k =
      ∑ k ∈ Finset.range n, Polynomial.aeval u (c k) * z ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ha k (Finset.mem_range.mp hk), map_mul, Polynomial.aeval_C]
    ring
  rw [← h1, Finset.mul_sum, add_comm (Polynomial.aeval u D * z ^ n)]

private lemma not_dvd_jac_of_nonconst_dy
    (f r₁ d₁ : MvPolynomial (Fin 2) ℚ)
    (hf : Irreducible f)
    (habs : Irreducible (MvPolynomial.map (algebraMap ℚ K) f))
    (hdy : ¬ f ∣ MvPolynomial.pderiv 1 f)
    (hd₁ : ¬ f ∣ d₁)
    (hnc : ∀ x₀ : ℚ, ¬ f ∣ r₁ - MvPolynomial.C x₀ * d₁) :
    ¬ f ∣ jacPoly f r₁ d₁ := by
  classical
  intro hjac
  let A := MvPolynomial (Fin 2) ℚ
  let I : Ideal A := Ideal.span {f}
  have _hIprime : I.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  let R := A ⧸ I
  let F := FractionRing R
  let π : A →ₐ[ℚ] F := (IsScalarTower.toAlgHom ℚ R F).comp (Ideal.Quotient.mkₐ ℚ I)
  have hπ_zero : ∀ g : A, π g = 0 ↔ f ∣ g := by
    intro g
    change algebraMap R F (Ideal.Quotient.mk I g) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective R F), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  have hu_inj : Function.Injective (Polynomial.aeval (π (MvPolynomial.X 0)) : Polynomial ℚ →ₐ[ℚ] F) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have haev : π (Polynomial.aeval (MvPolynomial.X 0 : A) p) = 0 := by
      rw [← Polynomial.aeval_algHom_apply]
      exact hp
    have hdvd : f ∣ Polynomial.aeval (MvPolynomial.X 0 : A) p := (hπ_zero _).mp haev
    have hpA_ne : Polynomial.aeval (MvPolynomial.X 0 : A) p ≠ 0 := by
      intro h0
      have := congrArg (MvPolynomial.aeval (fun _ : Fin 2 => (Polynomial.X : Polynomial ℚ))) h0
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.aeval_X_left_apply,
        map_zero] at this
      exact hp0 this
    obtain ⟨g, hg⟩ := hdvd
    have hg0 : g ≠ 0 := fun h0 => hpA_ne (by rw [hg, h0, mul_zero])
    have hdeg0 := degreeOf_aeval_X_ne (R := ℚ) 1 0 (by decide) p
    rw [hg, MvPolynomial.degreeOf_mul_eq hf.ne_zero hg0] at hdeg0
    have hf1 : MvPolynomial.degreeOf 1 f = 0 := by omega
    have hp1 : MvPolynomial.pderiv 1 f = 0 := by
      ext m
      rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
      have h0 : f.coeff (m + Finsupp.single 1 1) = 0 := by
        by_contra hne
        have hle := MvPolynomial.degreeOf_le_iff.mp (le_refl (MvPolynomial.degreeOf 1 f))
          (m + Finsupp.single 1 1) (MvPolynomial.mem_support_iff.mpr hne)
        simp [hf1] at hle
      simp [h0]
    exact hdy (by rw [hp1]; exact dvd_zero f)
  let emb : RatFunc ℚ →ₐ[ℚ] F :=
    IsFractionRing.liftAlgHom (g := (Polynomial.aeval (π (MvPolynomial.X 0)) : Polynomial ℚ →ₐ[ℚ] F)) hu_inj
  have hemb_alg : ∀ p : Polynomial ℚ,
      emb (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) = Polynomial.aeval (π (MvPolynomial.X 0)) p := fun p =>
    IsLocalization.lift_eq _ p
  let _algRF : Algebra (RatFunc ℚ) F := emb.toRingHom.toAlgebra
  have _tower : IsScalarTower ℚ (RatFunc ℚ) F := by
    refine ⟨fun c r x => ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    change emb (c • r) * x = algebraMap ℚ F c * (emb r * x)
    have hcr : c • r = algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C c) * r := by
      rw [RatFunc.smul_eq_C_mul]
      rfl
    rw [hcr, map_mul, hemb_alg, Polynomial.aeval_C, mul_assoc]
  have hu_eq : π (MvPolynomial.X 0) = algebraMap (RatFunc ℚ) F RatFunc.X := by
    change π (MvPolynomial.X 0) = emb (algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X)
    rw [hemb_alg, Polynomial.aeval_X]
  have hz_alg := isAlgebraic_over_ratFunc (F := F) f r₁ d₁ π hπ_zero hu_eq hdy
  obtain ⟨m₀, hm₀_monic, hm₀_eval⟩ :=
    exists_rat_annihilator_of_jac (F := F) f r₁ d₁ π hπ_zero hemb_alg hu_inj hdy hd₁ hjac hz_alg
  set n := m₀.natDegree
  have hπ_d₁_ne : π d₁ ≠ 0 := fun h0 => hd₁ ((hπ_zero _).mp h0)
  let H₀ : A := ∑ k ∈ Finset.range (n + 1), MvPolynomial.C (m₀.coeff k) * r₁ ^ k * d₁ ^ (n - k)
  have hf_dvd_H₀ : f ∣ H₀ := by
    apply (hπ_zero H₀).mp
    have hrew : π H₀ = (π d₁) ^ n * Polynomial.aeval (π r₁ / π d₁) m₀ := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      simp only [H₀, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Algebra.smul_def, div_pow, show π (MvPolynomial.C (m₀.coeff k)) = algebraMap ℚ F (m₀.coeff k) from by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]]
      have hpow : (π d₁) ^ n = (π d₁) ^ k * (π d₁) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkle]
      rw [hpow]
      field_simp [hπ_d₁_ne]
    rw [hrew, hm₀_eval, mul_zero]
  let ι : ℚ →+* K := algebraMap ℚ K
  let mK : Polynomial K := Polynomial.map ι m₀
  have hmK_monic : mK.Monic := hm₀_monic.map ι
  have hmK_deg : mK.natDegree = n :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective ι) m₀
  have hmK_split : mK = (mK.roots.map fun α => Polynomial.X - Polynomial.C α).prod := by
    have hs := (IsAlgClosed.splits mK).eq_prod_roots
    rw [hmK_monic.leadingCoeff, map_one, one_mul] at hs
    exact hs
  have hcard : mK.roots.card = n := by
    rw [← hmK_deg]
    exact (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits mK)).symm
  have hmap_H₀ : MvPolynomial.map ι H₀ =
      (mK.roots.map fun α => MvPolynomial.map ι r₁ - MvPolynomial.C α * MvPolynomial.map ι d₁).prod := by
    rw [← homog_multiset_prod mK.roots (MvPolynomial.map ι r₁) (MvPolynomial.map ι d₁), hcard]
    simp only [H₀, map_sum, map_mul, map_pow, MvPolynomial.map_C]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hmK_split, Polynomial.coeff_map]
  have hdvd_prod : MvPolynomial.map ι f ∣
      (mK.roots.map fun α => MvPolynomial.map ι r₁ - MvPolynomial.C α * MvPolynomial.map ι d₁).prod := by
    rw [← hmap_H₀]
    exact map_dvd (MvPolynomial.map ι) hf_dvd_H₀
  have hprime_K : Prime (MvPolynomial.map ι f) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp habs
  have hprime_mprod : ∀ S : Multiset (MvPolynomial (Fin 2) K),
      MvPolynomial.map ι f ∣ S.prod → ∃ g ∈ S, MvPolynomial.map ι f ∣ g := by
    intro S
    induction S using Multiset.induction_on with
    | empty => intro h; exact absurd (isUnit_of_dvd_one h) habs.not_isUnit
    | cons a S ih =>
      rw [Multiset.prod_cons]
      intro h
      rcases hprime_K.dvd_or_dvd h with ha | hS
      · exact ⟨a, Multiset.mem_cons_self a S, ha⟩
      · obtain ⟨g, hg, hgd⟩ := ih hS
        exact ⟨g, Multiset.mem_cons_of_mem hg, hgd⟩
  obtain ⟨g, hg_mem, hg_dvd⟩ := hprime_mprod _ hdvd_prod
  obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hg_mem
  obtain ⟨x₀, hx₀⟩ := linear_functional_descent f r₁ d₁ hd₁ α hg_dvd
  exact hnc x₀ hx₀

private lemma pderiv_rename_swap {R : Type} [CommRing R] (i : Fin 2) (p : MvPolynomial (Fin 2) R) :
    MvPolynomial.pderiv i (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p) =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.pderiv (Equiv.swap (0 : Fin 2) 1 i) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a k ha =>
    simp only [map_mul, MvPolynomial.pderiv_mul, ha, MvPolynomial.rename_X, map_add]
    congr 1
    fin_cases i <;> fin_cases k <;> simp [MvPolynomial.pderiv_X]

private lemma not_dvd_jac_of_nonconst
    (f r₁ d₁ : MvPolynomial (Fin 2) ℚ)
    (hf : Irreducible f)
    (habs : Irreducible (MvPolynomial.map (algebraMap ℚ K) f))
    (hd₁ : ¬ f ∣ d₁)
    (hnc : ∀ x₀ : ℚ, ¬ f ∣ r₁ - MvPolynomial.C x₀ * d₁) :
    ¬ f ∣ jacPoly f r₁ d₁ := by
  obtain ⟨i, hi⟩ := transverse hf
  fin_cases i
  · let σ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)
    let σK : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
    have hσ_irred : Irreducible (σ f) :=
      (MulEquiv.irreducible_iff σ.toRingEquiv.toMulEquiv).mpr hf
    have hσ_abs : Irreducible (MvPolynomial.map (algebraMap ℚ K) (σ f)) := by
      have hcomm : MvPolynomial.map (algebraMap ℚ K) (σ f) =
          σK (MvPolynomial.map (algebraMap ℚ K) f) := by
        simpa [σ, σK] using MvPolynomial.map_rename (algebraMap ℚ K) (Equiv.swap (0 : Fin 2) 1) f
      rw [hcomm]
      exact (MulEquiv.irreducible_iff σK.toRingEquiv.toMulEquiv).mpr habs
    have hσ_dvd : ∀ a b : MvPolynomial (Fin 2) ℚ, σ a ∣ σ b ↔ a ∣ b := fun a b =>
      ⟨fun ⟨c, hc⟩ => ⟨σ.symm c, by
        have h := congrArg σ.symm hc
        simpa using h⟩, fun h => map_dvd σ h⟩
    have hσ_dy : ¬ σ f ∣ MvPolynomial.pderiv 1 (σ f) := by
      have h1 : MvPolynomial.pderiv 1 (σ f) = σ (MvPolynomial.pderiv 0 f) :=
        pderiv_rename_swap 1 f
      rw [h1]
      intro hd
      exact hi ((hσ_dvd _ _).mp hd)
    have hσ_d₁ : ¬ σ f ∣ σ d₁ := fun hd => hd₁ ((hσ_dvd _ _).mp hd)
    have hσ_nc : ∀ x₀ : ℚ, ¬ σ f ∣ σ r₁ - MvPolynomial.C x₀ * σ d₁ := by
      intro x₀ hd
      apply hnc x₀
      have hrew : σ r₁ - MvPolynomial.C x₀ * σ d₁ = σ (r₁ - MvPolynomial.C x₀ * d₁) := by
        simp [σ]
      rw [hrew] at hd
      exact (hσ_dvd _ _).mp hd
    intro hjac
    apply not_dvd_jac_of_nonconst_dy (σ f) (σ r₁) (σ d₁) hσ_irred hσ_abs hσ_dy hσ_d₁ hσ_nc
    have hjac_eq : jacPoly (σ f) (σ r₁) (σ d₁) = - σ (jacPoly f r₁ d₁) := by
      unfold jacPoly
      have h0 : ∀ g, MvPolynomial.pderiv 0 (σ g) = σ (MvPolynomial.pderiv 1 g) := fun g =>
        pderiv_rename_swap 0 g
      have h1 : ∀ g, MvPolynomial.pderiv 1 (σ g) = σ (MvPolynomial.pderiv 0 g) := fun g =>
        pderiv_rename_swap 1 g
      rw [h0, h0, h0, h1, h1, h1]
      simp only [map_sub, map_mul]
      ring
    rw [hjac_eq, dvd_neg]
    exact (hσ_dvd _ _).mpr hjac
  · exact not_dvd_jac_of_nonconst_dy f r₁ d₁ hf habs hi hd₁ hnc

private noncomputable def univ (w : List (ℤ × ℕ)) : Polynomial ℤ :=
  (w.map fun t => Polynomial.C t.1 * Polynomial.X ^ t.2).sum

private def scaleT (c : ℤ) (l : T) : T :=
  l.map fun t => (c * t.1, t.2)

private def subT (l₁ l₂ : T) : T :=
  l₁ ++ scaleT (-1) l₂

private def mulT (l₁ l₂ : T) : T :=
  HilbertSingularDecisionAux.mulList l₁ l₂

private def sqT (l : T) : T := mulT l l

private def cubeT (l : T) : T := mulT l (mulT l l)

private def d0T (l : T) : T := HilbertSingularDecisionAux.pderiv0List l

private def d1T (l : T) : T := HilbertSingularDecisionAux.pderiv1List l

private def jacT (l r₁ d₁ : T) : T :=
  subT
    (mulT (subT (mulT (d0T r₁) d₁) (mulT r₁ (d0T d₁))) (d1T l))
    (mulT (subT (mulT (d1T r₁) d₁) (mulT r₁ (d1T d₁))) (d0T l))

private def weierT (a_num : ℤ) (a_den : ℕ) (b_num : ℤ) (b_den : ℕ) (r₁ d₁ r₂ d₂ : T) : T :=
  let u : ℤ := Int.ofNat (a_den * b_den)
  let ua : ℤ := a_num * Int.ofNat b_den
  let ub : ℤ := b_num * Int.ofNat a_den
  subT
    (scaleT u (mulT (sqT r₂) (cubeT d₁)))
    (mulT ((scaleT u (cubeT r₁) ++ scaleT ua (mulT r₁ (sqT d₁))) ++ scaleT ub (cubeT d₁)) (sqT d₂))

private def liftUniv (j : Fin 2) (w : List (ℤ × ℕ)) : T :=
  w.map fun t => if j = 0 then (t.1, t.2, 0) else (t.1, 0, t.2)

private lemma poly_append (l₁ l₂ : T) : poly (l₁ ++ l₂) = poly l₁ + poly l₂ := by
  simp [poly, List.map_append, List.sum_append]

private lemma poly_scaleT (c : ℤ) (l : T) : poly (scaleT c l) = MvPolynomial.C c * poly l := by
  induction l with
  | nil => simp [scaleT, poly]
  | cons t l ih =>
    simp only [scaleT, List.map_cons, poly, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    simp only [map_mul]
    ring

private lemma poly_subT (l₁ l₂ : T) : poly (subT l₁ l₂) = poly l₁ - poly l₂ := by
  simp [subT, poly_append, poly_scaleT]
  ring

private lemma poly_mulT (l₁ l₂ : T) : poly (mulT l₁ l₂) = poly l₁ * poly l₂ :=
  HilbertSingularDecisionAux.poly_mulList l₁ l₂

private lemma poly_d0T (l : T) : poly (d0T l) = MvPolynomial.pderiv 0 (poly l) :=
  HilbertSingularDecisionAux.poly_pderiv0List l

private lemma poly_d1T (l : T) : poly (d1T l) = MvPolynomial.pderiv 1 (poly l) :=
  HilbertSingularDecisionAux.poly_pderiv1List l

private lemma q_jacT (l r₁ d₁ : T) : q (jacT l r₁ d₁) = jacPoly (q l) (q r₁) (q d₁) := by
  unfold q jacT jacPoly
  simp only [poly_subT, poly_mulT, poly_d0T, poly_d1T, map_sub, map_mul, MvPolynomial.pderiv_map]

private lemma q_append (l₁ l₂ : T) : q (l₁ ++ l₂) = q l₁ + q l₂ := by
  unfold q
  rw [poly_append, map_add]

private lemma q_scaleT (c : ℤ) (l : T) : q (scaleT c l) = MvPolynomial.C (c : ℚ) * q l := by
  unfold q
  rw [poly_scaleT, map_mul, MvPolynomial.map_C]
  rfl

private lemma q_subT (l₁ l₂ : T) : q (subT l₁ l₂) = q l₁ - q l₂ := by
  unfold q
  rw [poly_subT, map_sub]

private lemma q_mulT (l₁ l₂ : T) : q (mulT l₁ l₂) = q l₁ * q l₂ := by
  unfold q
  rw [poly_mulT, map_mul]

private lemma q_weierT (a_num : ℤ) (a_den : ℕ) (b_num : ℤ) (b_den : ℕ)
    (ha : 0 < a_den ∧ a_num.natAbs.Coprime a_den)
    (hb : 0 < b_den ∧ b_num.natAbs.Coprime b_den)
    (r₁ d₁ r₂ d₂ : T) :
    let A := HilbertSingularDecisionAux.mkRatSafe (a_num, a_den)
    let B := HilbertSingularDecisionAux.mkRatSafe (b_num, b_den)
    q (weierT a_num a_den b_num b_den r₁ d₁ r₂ d₂) =
      MvPolynomial.C ((a_den * b_den : ℕ) : ℚ) *
        ((q r₂) ^ 2 * (q d₁) ^ 3 -
          ((q r₁) ^ 3 + MvPolynomial.C A * (q r₁) * (q d₁) ^ 2 + MvPolynomial.C B * (q d₁) ^ 3) * (q d₂) ^ 2) := by
  intro A B
  have hA : A = (a_num : ℚ) / (a_den : ℚ) := HilbertSingularDecisionAux.mkRatSafe_eq_div (p := (a_num,a_den)) ha
  have hB : B = (b_num : ℚ) / (b_den : ℚ) := HilbertSingularDecisionAux.mkRatSafe_eq_div (p := (b_num,b_den)) hb
  have had : (a_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ha.1)
  have hbd : (b_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb.1)
  have hCa : (MvPolynomial.C ((a_den * b_den : ℕ) : ℚ) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.C A =
      MvPolynomial.C ((a_num * Int.ofNat b_den : ℤ) : ℚ) := by
    rw [← map_mul, hA]
    congr 1
    simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp [had]
  have hCb : (MvPolynomial.C ((a_den * b_den : ℕ) : ℚ) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.C B =
      MvPolynomial.C ((b_num * Int.ofNat a_den : ℤ) : ℚ) := by
    rw [← map_mul, hB]
    congr 1
    simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp [hbd]
  unfold weierT sqT cubeT
  simp only [q_subT, q_scaleT, q_mulT, q_append, Int.ofNat_eq_natCast, Int.cast_natCast]
  simp only [Int.ofNat_eq_natCast] at hCa hCb
  linear_combination (q r₁) * (q d₁) ^ 2 * (q d₂) ^ 2 * hCa + (q d₁) ^ 3 * (q d₂) ^ 2 * hCb

private lemma poly_liftUniv (j : Fin 2) (w : List (ℤ × ℕ)) :
    poly (liftUniv j w) = Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin 2) ℤ) (univ w) := by
  induction w with
  | nil => simp [liftUniv, poly, univ]
  | cons t w ih =>
    simp only [liftUniv, poly, univ, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih]
    fin_cases j <;> simp [Polynomial.aeval_X]

private lemma q_liftUniv (j : Fin 2) (w : List (ℤ × ℕ)) :
    q (liftUniv j w) = Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin 2) ℚ) (univ w) := by
  unfold q
  rw [poly_liftUniv]
  let φ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℚ :=
    (MvPolynomial.map (Int.castRingHom ℚ)).toIntAlgHom
  change φ _ = _
  rw [← Polynomial.aeval_algHom_apply,
    show φ (MvPolynomial.X j) = MvPolynomial.X j from MvPolynomial.map_X (Int.castRingHom ℚ) j]

private lemma liftUniv_ne_nil_iff (j : Fin 2) (w : List (ℤ × ℕ)) :
    poly (liftUniv j w) ≠ poly [] ↔ univ w ≠ 0 := by
  rw [poly_liftUniv, show poly [] = 0 by simp [poly]]
  apply not_congr
  constructor
  · intro h
    let a := MvPolynomial.aeval (R := ℤ) (fun _ : Fin 2 => (Polynomial.X : Polynomial ℤ))
    have eq := congrArg a h
    rw [← Polynomial.aeval_algHom_apply, show a (MvPolynomial.X j) = Polynomial.X from MvPolynomial.aeval_X _ _,
      Polynomial.aeval_X_left_apply, map_zero] at eq
    exact eq
  · intro h
    rw [h, map_zero]

private lemma clearD_poly (g : MvPolynomial (Fin 2) ℚ) :
    ∃ z : ℤ, 0 < z ∧ ∃ w : T, q w = MvPolynomial.C (z : ℚ) * g := by
  have hraw : ∃ z : ℤ, z ≠ 0 ∧ ∃ w : T, q w = MvPolynomial.C (z : ℚ) * g := by
    induction g using MvPolynomial.induction_on with
    | C r =>
      refine ⟨(r.den : ℤ), by exact_mod_cast r.den_ne_zero, [(r.num, 0, 0)], ?_⟩
      simp only [q, poly, List.map_singleton, List.sum_singleton, pow_zero, mul_one]
      rw [MvPolynomial.map_C, ← map_mul]
      congr 1
      simp only [eq_intCast, Int.cast_natCast]
      rw [mul_comm, Rat.mul_den_eq_num]
    | add x y hx hy =>
      obtain ⟨u, hu, v, hv⟩ := hx
      obtain ⟨w, hw, t, ht⟩ := hy
      refine ⟨u * w, mul_ne_zero hu hw, scaleT w v ++ scaleT u t, ?_⟩
      unfold q at hv ht ⊢
      rw [poly_append, poly_scaleT, poly_scaleT, map_add, map_mul, map_mul, MvPolynomial.map_C,
        MvPolynomial.map_C, hv, ht]
      simp only [eq_intCast, Int.cast_mul, map_mul]
      ring
    | mul_X p k ih =>
      obtain ⟨u, hu, v, hv⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w : T, q w = MvPolynomial.X k := by
        fin_cases k
        · exact ⟨[(1, 1, 0)], by simp [q, poly]⟩
        · exact ⟨[(1, 0, 1)], by simp [q, poly]⟩
      refine ⟨u, hu, mulT v w, ?_⟩
      unfold q at hv hw ⊢
      rw [poly_mulT, map_mul, hv, hw, mul_assoc]
  obtain ⟨z, hz, w, hw⟩ := hraw
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · refine ⟨-z, by omega, scaleT (-1) w, ?_⟩
    unfold q at hw ⊢
    rw [poly_scaleT, map_mul, MvPolynomial.map_C, hw]
    simp only [Int.cast_neg, map_neg, map_one]
    ring
  · exact ⟨z, hgt, w, hw⟩

private lemma repr_univ (f : Polynomial ℤ) : ∃ w : List (ℤ × ℕ), univ w = f := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u ++ v, by rw [← hu, ← hv]; simp [univ]⟩
  | monomial n z =>
    exact ⟨[(z, n)], by simp only [univ, List.map_singleton, List.sum_singleton,
      Polynomial.C_mul_X_pow_eq_monomial]⟩

private lemma exists_elim_cert {l g : T} (hp : Irreducible (q l)) (hg : ¬ (q l ∣ q g)) (j : Fin 2) :
    ∃ (w : List (ℤ × ℕ)) (a b : T),
      poly (liftUniv j w) ≠ poly [] ∧
      poly (liftUniv j w) = poly (mulT a l ++ mulT b g) := by
  let A := MvPolynomial (Fin 2) ℚ
  have hfin : Module.Finite ℚ (A ⧸ Ideal.span ({q l, q g} : Set A)) :=
    Conjectures.CenterManuscripts.EliminationQuotient (q l) (q g) hp hg
  let I := Ideal.span ({q l, q g} : Set A)
  let π := Ideal.Quotient.mkₐ ℤ I
  have ha : IsAlgebraic ℚ (π (MvPolynomial.X j : A)) :=
    isAlgebraic_iff_isIntegral.mpr (Algebra.IsIntegral.isIntegral _)
  obtain ⟨f, hf, he⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ (A ⧸ I)).mpr ha
  rw [Polynomial.aeval_algHom_apply] at he
  have hmem : Polynomial.aeval (MvPolynomial.X j : A) f ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp he
  obtain ⟨aQ, bQ, hab⟩ := Ideal.mem_span_pair.mp hmem
  obtain ⟨u, hu, a, ha'⟩ := clearD_poly aQ
  obtain ⟨v, hv, b, hb'⟩ := clearD_poly bQ
  obtain ⟨w, hw⟩ := repr_univ (Polynomial.C (u * v) * f)
  have hnz : univ w ≠ 0 := by
    rw [hw]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero (ne_of_gt hu) (ne_of_gt hv))) hf
  refine ⟨w, scaleT v a, scaleT u b, (liftUniv_ne_nil_iff j w).mpr hnz, ?_⟩
  have hinj : Function.Injective (MvPolynomial.map (Int.castRingHom ℚ) : MvPolynomial (Fin 2) ℤ → MvPolynomial (Fin 2) ℚ) :=
    MvPolynomial.map_injective _ (fun x y h => by exact_mod_cast (show (x : ℚ) = y from h))
  apply hinj
  change q (liftUniv j w) = q (mulT (scaleT v a) l ++ mulT (scaleT u b) g)
  rw [q_liftUniv, hw, map_mul, Polynomial.aeval_C, ← hab, q_append, q_mulT, q_mulT,
    q_scaleT, q_scaleT, ha', hb']
  have hcast : ∀ z : ℤ, algebraMap ℤ A z = MvPolynomial.C (z : ℚ) := fun z => by
    simp [A]
  rw [hcast, Int.cast_mul, map_mul]
  ring

private abbrev ElimCert := List (ℤ × ℕ) × T × T
private abbrev ElimPair := ElimCert × ElimCert
private abbrev RatPair := ℤ × ℕ
private abbrev Cert := (List ℤ × List ℕ) × (List T × List ElimPair)

private def defaultEP : ElimPair := (([], [], []), ([], [], []))

private def elimOk (j : Fin 2) (l g : T) (ec : ElimCert) : Prop :=
  poly (liftUniv j ec.1) ≠ poly [] ∧
  poly (liftUniv j ec.1) = poly (mulT ec.2.1 l ++ mulT ec.2.2 g)

private def checkCore (l : T) (xs : List RatPair) (c : Cert) : Prop :=
  let an := c.1.1.getD 0 0
  let bn := c.1.1.getD 1 0
  let ad := c.1.2.getD 0 0
  let bd := c.1.2.getD 1 0
  let cw := c.1.2.getD 2 0
  let r₁ := c.2.1.getD 0 []
  let d₁ := c.2.1.getD 1 []
  let r₂ := c.2.1.getD 2 []
  let d₂ := c.2.1.getD 3 []
  let qw := c.2.1.getD 4 []
  let pole := c.2.2.getD 0 defaultEP
  let jac := c.2.2.getD 1 defaultEP
  (0 < ad ∧ an.natAbs.Coprime ad) ∧
  (0 < bd ∧ bn.natAbs.Coprime bd) ∧
  4 * an ^ 3 * Int.ofNat (bd ^ 2) + 27 * bn ^ 2 * Int.ofNat (ad ^ 3) ≠ 0 ∧
  0 < cw ∧
  poly (scaleT (Int.ofNat cw) (weierT an ad bn bd r₁ d₁ r₂ d₂)) = poly (mulT qw l) ∧
  elimOk 0 l (mulT d₁ d₂) pole.1 ∧
  elimOk 1 l (mulT d₁ d₂) pole.2 ∧
  elimOk 0 l (jacT l r₁ d₁) jac.1 ∧
  elimOk 1 l (jacT l r₁ d₁) jac.2 ∧
  c.2.2.length = xs.length + 2 ∧
  ∀ i ∈ List.range xs.length,
    let xd := xs.getD i (0, 1)
    let ep := c.2.2.getD (i + 2) defaultEP
    let lin := subT (scaleT (Int.ofNat xd.2) r₁) (scaleT xd.1 d₁)
    elimOk 0 l lin ep.1 ∧ elimOk 1 l lin ep.2

private lemma primrec_scaleT : Primrec₂ scaleT :=
  Primrec.list_map Primrec.snd
    (Primrec.pair
      (HilbertSingularDecisionAux.primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

private lemma primrec_subT : Primrec₂ subT :=
  Primrec.list_append.comp Primrec.fst (primrec_scaleT.comp (Primrec.const (-1 : ℤ)) Primrec.snd)

private lemma primrec_mulT : Primrec₂ mulT :=
  HilbertSingularDecisionAux.primrec_mulList

private lemma primrec_sqT : Primrec sqT :=
  primrec_mulT.comp Primrec.id Primrec.id

private lemma primrec_cubeT : Primrec cubeT :=
  primrec_mulT.comp Primrec.id primrec_sqT

private lemma primrec_d0T : Primrec d0T :=
  HilbertSingularDecisionAux.primrec_pderiv0List

private lemma primrec_d1T : Primrec d1T :=
  HilbertSingularDecisionAux.primrec_pderiv1List

private lemma primrec_jacT : Primrec (fun x : T × T × T => jacT x.1 x.2.1 x.2.2) := by
  have hl : Primrec (fun x : T × T × T => x.1) := Primrec.fst
  have hr : Primrec (fun x : T × T × T => x.2.1) := Primrec.fst.comp Primrec.snd
  have hd : Primrec (fun x : T × T × T => x.2.2) := Primrec.snd.comp Primrec.snd
  have t1 := primrec_subT.comp (primrec_mulT.comp (primrec_d0T.comp hr) hd)
    (primrec_mulT.comp hr (primrec_d0T.comp hd))
  have t2 := primrec_subT.comp (primrec_mulT.comp (primrec_d1T.comp hr) hd)
    (primrec_mulT.comp hr (primrec_d1T.comp hd))
  exact primrec_subT.comp (primrec_mulT.comp t1 (primrec_d1T.comp hl))
    (primrec_mulT.comp t2 (primrec_d0T.comp hl))

private lemma primrec_weierT :
    Primrec (fun x : (RatPair × RatPair) × (T × T × T × T) =>
      weierT x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let X := (RatPair × RatPair) × (T × T × T × T)
  have han : Primrec (fun x : X => x.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have had : Primrec (fun x : X => x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hbn : Primrec (fun x : X => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hbd : Primrec (fun x : X => x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hr₁ : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hd₁ : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr₂ : Primrec (fun x : X => x.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hd₂ : Primrec (fun x : X => x.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hu : Primrec (fun x : X => Int.ofNat (x.1.1.2 * x.1.2.2)) :=
    HilbertSingularDecisionAux.primrec_int_ofNat.comp (Primrec.nat_mul.comp had hbd)
  have hua : Primrec (fun x : X => x.1.1.1 * Int.ofNat x.1.2.2) :=
    HilbertSingularDecisionAux.primrec_int_mul.comp han
      (HilbertSingularDecisionAux.primrec_int_ofNat.comp hbd)
  have hub : Primrec (fun x : X => x.1.2.1 * Int.ofNat x.1.1.2) :=
    HilbertSingularDecisionAux.primrec_int_mul.comp hbn
      (HilbertSingularDecisionAux.primrec_int_ofNat.comp had)
  have lhs := primrec_scaleT.comp hu (primrec_mulT.comp (primrec_sqT.comp hr₂) (primrec_cubeT.comp hd₁))
  have rhs1 := primrec_scaleT.comp hu (primrec_cubeT.comp hr₁)
  have rhs2 := primrec_scaleT.comp hua (primrec_mulT.comp hr₁ (primrec_sqT.comp hd₁))
  have rhs3 := primrec_scaleT.comp hub (primrec_cubeT.comp hd₁)
  have rhs := primrec_mulT.comp (Primrec.list_append.comp (Primrec.list_append.comp rhs1 rhs2) rhs3)
    (primrec_sqT.comp hd₂)
  exact primrec_subT.comp lhs rhs

private lemma primrec_liftUniv (j : Fin 2) : Primrec (liftUniv j) := by
  have hterm : Primrec (fun t : ℤ × ℕ => if j = 0 then (t.1, t.2, 0) else (t.1, 0, t.2)) := by
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      exact Primrec.pair Primrec.fst (Primrec.pair Primrec.snd (Primrec.const 0))
    · simp only [hj, ↓reduceIte]
      exact Primrec.pair Primrec.fst (Primrec.pair (Primrec.const 0) Primrec.snd)
  exact Primrec.list_map Primrec.id (hterm.comp Primrec.snd)

private lemma primrec_elimOk (j : Fin 2) :
    PrimrecPred (fun x : (T × T) × ElimCert => elimOk j x.1.1 x.1.2 x.2) := by
  have heq : PrimrecRel (fun l r : T => poly l = poly r) :=
    Conjectures.CenterManuscripts.SparsePlaneEquality
  have hl : Primrec (fun x : (T × T) × ElimCert => x.1.1) := Primrec.fst.comp Primrec.fst
  have hg : Primrec (fun x : (T × T) × ElimCert => x.1.2) := Primrec.snd.comp Primrec.fst
  have hw : Primrec (fun x : (T × T) × ElimCert => liftUniv j x.2.1) :=
    (primrec_liftUniv j).comp (Primrec.fst.comp Primrec.snd)
  have ha : Primrec (fun x : (T × T) × ElimCert => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec (fun x : (T × T) × ElimCert => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hrhs := Primrec.list_append.comp (primrec_mulT.comp ha hl) (primrec_mulT.comp hb hg)
  exact (heq.comp hw (Primrec.const ([] : T))).not.and (heq.comp hw hrhs)

private lemma primrec_checkCore :
    PrimrecPred (fun x : (T × List RatPair) × Cert => checkCore x.1.1 x.1.2 x.2) := by
  let X := (T × List RatPair) × Cert
  have hl : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hxs : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  have hzs : Primrec (fun x : X => x.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hns : Primrec (fun x : X => x.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hps : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hes : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have han : Primrec (fun x : X => x.2.1.1.getD 0 0) := (Primrec.list_getD (0 : ℤ)).comp hzs (Primrec.const 0)
  have hbn : Primrec (fun x : X => x.2.1.1.getD 1 0) := (Primrec.list_getD (0 : ℤ)).comp hzs (Primrec.const 1)
  have had : Primrec (fun x : X => x.2.1.2.getD 0 0) := (Primrec.list_getD (0 : ℕ)).comp hns (Primrec.const 0)
  have hbd : Primrec (fun x : X => x.2.1.2.getD 1 0) := (Primrec.list_getD (0 : ℕ)).comp hns (Primrec.const 1)
  have hcw : Primrec (fun x : X => x.2.1.2.getD 2 0) := (Primrec.list_getD (0 : ℕ)).comp hns (Primrec.const 2)
  have hr₁ : Primrec (fun x : X => x.2.2.1.getD 0 []) := (Primrec.list_getD ([] : T)).comp hps (Primrec.const 0)
  have hd₁ : Primrec (fun x : X => x.2.2.1.getD 1 []) := (Primrec.list_getD ([] : T)).comp hps (Primrec.const 1)
  have hr₂ : Primrec (fun x : X => x.2.2.1.getD 2 []) := (Primrec.list_getD ([] : T)).comp hps (Primrec.const 2)
  have hd₂ : Primrec (fun x : X => x.2.2.1.getD 3 []) := (Primrec.list_getD ([] : T)).comp hps (Primrec.const 3)
  have hqw : Primrec (fun x : X => x.2.2.1.getD 4 []) := (Primrec.list_getD ([] : T)).comp hps (Primrec.const 4)
  have hpole : Primrec (fun x : X => x.2.2.2.getD 0 defaultEP) := (Primrec.list_getD defaultEP).comp hes (Primrec.const 0)
  have hjac : Primrec (fun x : X => x.2.2.2.getD 1 defaultEP) := (Primrec.list_getD defaultEP).comp hes (Primrec.const 1)
  have hcopA : PrimrecPred (fun x : X =>
      0 < x.2.1.2.getD 0 0 ∧ (x.2.1.1.getD 0 0).natAbs.Coprime (x.2.1.2.getD 0 0)) :=
    HilbertSingularDecisionAux.primrec_pos_coprime.comp
      (HilbertSingularDecisionAux.primrec_int_natAbs.comp han) had
  have hcopB : PrimrecPred (fun x : X =>
      0 < x.2.1.2.getD 1 0 ∧ (x.2.1.1.getD 1 0).natAbs.Coprime (x.2.1.2.getD 1 0)) :=
    HilbertSingularDecisionAux.primrec_pos_coprime.comp
      (HilbertSingularDecisionAux.primrec_int_natAbs.comp hbn) hbd
  have hdisc : PrimrecPred (fun x : X =>
      4 * (x.2.1.1.getD 0 0) ^ 3 * Int.ofNat ((x.2.1.2.getD 1 0) ^ 2) +
        27 * (x.2.1.1.getD 1 0) ^ 2 * Int.ofNat ((x.2.1.2.getD 0 0) ^ 3) ≠ 0) := by
    have h1 := HilbertSingularDecisionAux.primrec_int_mul.comp
      (HilbertSingularDecisionAux.primrec_int_mul.comp (Primrec.const (4 : ℤ))
        (HilbertSingularDecisionAux.primrec_int_pow.comp han (Primrec.const 3)))
      (HilbertSingularDecisionAux.primrec_int_ofNat.comp (Primrec.nat_mul.comp hbd hbd))
    have h2 := HilbertSingularDecisionAux.primrec_int_mul.comp
      (HilbertSingularDecisionAux.primrec_int_mul.comp (Primrec.const (27 : ℤ))
        (HilbertSingularDecisionAux.primrec_int_pow.comp hbn (Primrec.const 2)))
      (HilbertSingularDecisionAux.primrec_int_ofNat.comp
        (Primrec.nat_mul.comp had (Primrec.nat_mul.comp had had)))
    have hsum : Primrec (fun x : X =>
        4 * (x.2.1.1.getD 0 0) ^ 3 * Int.ofNat ((x.2.1.2.getD 1 0) ^ 2) +
          27 * (x.2.1.1.getD 1 0) ^ 2 * Int.ofNat ((x.2.1.2.getD 0 0) ^ 3)) :=
      (HilbertSingularDecisionAux.primrec_int_add.comp h1 h2).of_eq (fun x => by
        simp only [pow_succ, pow_zero, one_mul, Int.ofNat_eq_natCast, Nat.cast_mul]
        ring)
    exact (Primrec.eq.comp hsum (Primrec.const (0 : ℤ))).not
  have hcw_pos : PrimrecPred (fun x : X => 0 < x.2.1.2.getD 2 0) :=
    Primrec.nat_lt.comp (Primrec.const 0) hcw
  have heq : PrimrecRel (fun l r : T => poly l = poly r) :=
    Conjectures.CenterManuscripts.SparsePlaneEquality
  have hweier : PrimrecPred (fun x : X =>
      poly (scaleT (Int.ofNat (x.2.1.2.getD 2 0))
        (weierT (x.2.1.1.getD 0 0) (x.2.1.2.getD 0 0) (x.2.1.1.getD 1 0) (x.2.1.2.getD 1 0)
          (x.2.2.1.getD 0 []) (x.2.2.1.getD 1 []) (x.2.2.1.getD 2 []) (x.2.2.1.getD 3 []))) =
      poly (mulT (x.2.2.1.getD 4 []) x.1.1)) :=
    heq.comp
      (primrec_scaleT.comp (HilbertSingularDecisionAux.primrec_int_ofNat.comp hcw)
        (primrec_weierT.comp (Primrec.pair (Primrec.pair (Primrec.pair han had) (Primrec.pair hbn hbd))
          (Primrec.pair hr₁ (Primrec.pair hd₁ (Primrec.pair hr₂ hd₂))))))
      (primrec_mulT.comp hqw hl)
  have hmuld := primrec_mulT.comp hd₁ hd₂
  have hpole0 := (primrec_elimOk 0).comp (Primrec.pair (Primrec.pair hl hmuld) (Primrec.fst.comp hpole))
  have hpole1 := (primrec_elimOk 1).comp (Primrec.pair (Primrec.pair hl hmuld) (Primrec.snd.comp hpole))
  have hjacT := primrec_jacT.comp (Primrec.pair hl (Primrec.pair hr₁ hd₁))
  have hjac0 := (primrec_elimOk 0).comp (Primrec.pair (Primrec.pair hl hjacT) (Primrec.fst.comp hjac))
  have hjac1 := (primrec_elimOk 1).comp (Primrec.pair (Primrec.pair hl hjacT) (Primrec.snd.comp hjac))
  have hlen : PrimrecPred (fun x : X => x.2.2.2.length = x.1.2.length + 2) :=
    Primrec.eq.comp (Primrec.list_length.comp hes)
      (Primrec.nat_add.comp (Primrec.list_length.comp hxs) (Primrec.const 2))
  have hfib_step : PrimrecRel (fun (i : ℕ) (x : X) =>
      let xd := x.1.2.getD i (0, 1)
      let ep := x.2.2.2.getD (i + 2) defaultEP
      let lin := subT (scaleT (Int.ofNat xd.2) (x.2.2.1.getD 0 [])) (scaleT xd.1 (x.2.2.1.getD 1 []))
      elimOk 0 x.1.1 lin ep.1 ∧ elimOk 1 x.1.1 lin ep.2) := by
    have hxd : Primrec (fun p : ℕ × X => p.2.1.2.getD p.1 (0, 1)) :=
      (Primrec.list_getD ((0 : ℤ), (1 : ℕ))).comp (hxs.comp Primrec.snd) Primrec.fst
    have hep : Primrec (fun p : ℕ × X => p.2.2.2.2.getD (p.1 + 2) defaultEP) :=
      (Primrec.list_getD defaultEP).comp (hes.comp Primrec.snd)
        (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))
    have hlin : Primrec (fun p : ℕ × X =>
        subT (scaleT (Int.ofNat (p.2.1.2.getD p.1 (0, 1)).2) (p.2.2.2.1.getD 0 []))
          (scaleT (p.2.1.2.getD p.1 (0, 1)).1 (p.2.2.2.1.getD 1 []))) :=
      primrec_subT.comp
        (primrec_scaleT.comp (HilbertSingularDecisionAux.primrec_int_ofNat.comp (Primrec.snd.comp hxd))
          (hr₁.comp Primrec.snd))
        (primrec_scaleT.comp (Primrec.fst.comp hxd) (hd₁.comp Primrec.snd))
    exact ((primrec_elimOk 0).comp
        (Primrec.pair (Primrec.pair (hl.comp Primrec.snd) hlin) (Primrec.fst.comp hep))).and
      ((primrec_elimOk 1).comp
        (Primrec.pair (Primrec.pair (hl.comp Primrec.snd) hlin) (Primrec.snd.comp hep)))
  have hfib_all : PrimrecPred (fun x : X =>
      ∀ i ∈ List.range x.1.2.length,
        let xd := x.1.2.getD i (0, 1)
        let ep := x.2.2.2.getD (i + 2) defaultEP
        let lin := subT (scaleT (Int.ofNat xd.2) (x.2.2.1.getD 0 [])) (scaleT xd.1 (x.2.2.1.getD 1 []))
        elimOk 0 x.1.1 lin ep.1 ∧ elimOk 1 x.1.1 lin ep.2) :=
    (PrimrecRel.forall_mem_list hfib_step).comp
      (Primrec.list_range.comp (Primrec.list_length.comp hxs)) Primrec.id
  exact hcopA.and (hcopB.and (hdisc.and (hcw_pos.and (hweier.and
    (hpole0.and (hpole1.and (hjac0.and (hjac1.and (hlen.and hfib_all)))))))))

private lemma checkCore_sound_witness {l : T} {xs : List RatPair} {c : Cert}
    (hirr : Irreducible (q l)) (hok : checkCore l xs c) :
    let A := HilbertSingularDecisionAux.mkRatSafe (c.1.1.getD 0 0, c.1.2.getD 0 0)
    let B := HilbertSingularDecisionAux.mkRatSafe (c.1.1.getD 1 0, c.1.2.getD 1 0)
    RationalMapWitness l A B (c.2.1.getD 0 []) (c.2.1.getD 1 []) (c.2.1.getD 2 []) (c.2.1.getD 3 []) := by
  rcases hok with ⟨ha, hb, hdisc, hcw_pos, hweier, hpole0, hpole1, hjac0, hjac1, _, _⟩
  set an := c.1.1.getD 0 0
  set bn := c.1.1.getD 1 0
  set ad := c.1.2.getD 0 0
  set bd := c.1.2.getD 1 0
  set cw := c.1.2.getD 2 0
  set r₁ := c.2.1.getD 0 []
  set d₁ := c.2.1.getD 1 []
  set r₂ := c.2.1.getD 2 []
  set d₂ := c.2.1.getD 3 []
  set qw := c.2.1.getD 4 []
  set pole := c.2.2.getD 0 defaultEP
  set jac := c.2.2.getD 1 defaultEP
  set A := HilbertSingularDecisionAux.mkRatSafe (an, ad)
  set B := HilbertSingularDecisionAux.mkRatSafe (bn, bd)
  have hA : A = (an : ℚ) / (ad : ℚ) := HilbertSingularDecisionAux.mkRatSafe_eq_div (p := (an,ad)) ha
  have hB : B = (bn : ℚ) / (bd : ℚ) := HilbertSingularDecisionAux.mkRatSafe_eq_div (p := (bn,bd)) hb
  have had : (ad : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ha.1)
  have hbd : (bd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb.1)
  have hEll : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ).IsElliptic := by
    rw [isElliptic_iff_disc_ne_zero, hA, hB]
    intro h0
    apply hdisc
    have hq0 : ((4 * an ^ 3 * Int.ofNat (bd ^ 2) + 27 * bn ^ 2 * Int.ofNat (ad ^ 3) : ℤ) : ℚ) = 0 := by
      have hmul := congrArg (fun t => t * ((ad : ℚ) ^ 3 * (bd : ℚ) ^ 2)) h0
      simp only [zero_mul] at hmul
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.ofNat_eq_natCast,
        Int.cast_natCast, Nat.cast_pow]
      rw [← hmul]
      field_simp [had, hbd]
    exact_mod_cast hq0
  have hndvd_prod : ¬ (q l ∣ q (mulT d₁ d₂)) := by
    have h0q : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (univ pole.1.1) =
        q pole.1.2.1 * q l + q pole.1.2.2 * q (mulT d₁ d₂) := by
      rw [← q_liftUniv, show q (liftUniv 0 pole.1.1) = q (mulT pole.1.2.1 l ++ mulT pole.1.2.2 (mulT d₁ d₂)) from
        congrArg (MvPolynomial.map (Int.castRingHom ℚ)) hpole0.2]
      rw [q_append, q_mulT, q_mulT]
    have h1q : Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) (univ pole.2.1) =
        q pole.2.2.1 * q l + q pole.2.2.2 * q (mulT d₁ d₂) := by
      rw [← q_liftUniv, show q (liftUniv 1 pole.2.1) = q (mulT pole.2.2.1 l ++ mulT pole.2.2.2 (mulT d₁ d₂)) from
        congrArg (MvPolynomial.map (Int.castRingHom ℚ)) hpole1.2]
      rw [q_append, q_mulT, q_mulT]
    exact not_dvd_of_both_eliminants hirr
      (univ pole.1.1) (univ pole.2.1)
      ((liftUniv_ne_nil_iff 0 _).mp hpole0.1) ((liftUniv_ne_nil_iff 1 _).mp hpole1.1)
      _ _ _ _ h0q h1q
  have hd₁ : ¬ (q l ∣ q d₁) := fun h => hndvd_prod (q_mulT d₁ d₂ ▸ dvd_mul_of_dvd_left h (q d₂))
  have hd₂ : ¬ (q l ∣ q d₂) := fun h => hndvd_prod (q_mulT d₁ d₂ ▸ dvd_mul_of_dvd_right h (q d₁))
  have hndvd_jac : ¬ (q l ∣ jacPoly (q l) (q r₁) (q d₁)) := by
    rw [← q_jacT]
    have h0q : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) (univ jac.1.1) =
        q jac.1.2.1 * q l + q jac.1.2.2 * q (jacT l r₁ d₁) := by
      rw [← q_liftUniv, show q (liftUniv 0 jac.1.1) = q (mulT jac.1.2.1 l ++ mulT jac.1.2.2 (jacT l r₁ d₁)) from
        congrArg (MvPolynomial.map (Int.castRingHom ℚ)) hjac0.2]
      rw [q_append, q_mulT, q_mulT]
    have h1q : Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) (univ jac.2.1) =
        q jac.2.2.1 * q l + q jac.2.2.2 * q (jacT l r₁ d₁) := by
      rw [← q_liftUniv, show q (liftUniv 1 jac.2.1) = q (mulT jac.2.2.1 l ++ mulT jac.2.2.2 (jacT l r₁ d₁)) from
        congrArg (MvPolynomial.map (Int.castRingHom ℚ)) hjac1.2]
      rw [q_append, q_mulT, q_mulT]
    exact not_dvd_of_both_eliminants hirr
      (univ jac.1.1) (univ jac.2.1)
      ((liftUniv_ne_nil_iff 0 _).mp hjac0.1) ((liftUniv_ne_nil_iff 1 _).mp hjac1.1)
      _ _ _ _ h0q h1q
  have hwdvd : q l ∣ (q r₂) ^ 2 * (q d₁) ^ 3 -
      ((q r₁) ^ 3 + MvPolynomial.C A * (q r₁) * (q d₁) ^ 2 + MvPolynomial.C B * (q d₁) ^ 3) * (q d₂) ^ 2 := by
    have hqw_map := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) hweier
    change q (scaleT (Int.ofNat cw) (weierT an ad bn bd r₁ d₁ r₂ d₂)) = q (mulT qw l) at hqw_map
    rw [q_scaleT, q_weierT an ad bn bd ha hb r₁ d₁ r₂ d₂, q_mulT] at hqw_map
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hqw_map
    set s : ℚ := (cw : ℚ) * ((ad * bd : ℕ) : ℚ)
    have hs_ne : s ≠ 0 := by
      dsimp only [s]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcw_pos))
        (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp ha.1) (Nat.pos_iff_ne_zero.mp hb.1)))
    refine ⟨MvPolynomial.C s⁻¹ * q qw, ?_⟩
    have hmul := congrArg (fun p => MvPolynomial.C s⁻¹ * p) hqw_map
    have hCeq : (MvPolynomial.C s⁻¹ : MvPolynomial (Fin 2) ℚ) *
        (MvPolynomial.C (cw : ℚ) * MvPolynomial.C ((ad * bd : ℕ) : ℚ)) = 1 := by
      rw [← map_mul, ← map_mul, show (cw : ℚ) * ((ad * bd : ℕ) : ℚ) = s from rfl,
        inv_mul_cancel₀ hs_ne, map_one]
    rw [← mul_assoc, ← mul_assoc, mul_assoc (MvPolynomial.C s⁻¹), hCeq, one_mul] at hmul
    rw [hmul]
    ring
  exact ⟨hEll, hd₁, hd₂, nonconst_of_not_dvd_jac hndvd_jac, hwdvd⟩

private lemma checkCore_complete {l : T} (habs : absq l)
    {A B : ℚ} {r₁ d₁ r₂ d₂ : T} (hw : RationalMapWitness l A B r₁ d₁ r₂ d₂)
    (tors : List (ℚ × ℚ)) :
    ∃ c : Cert,
      HilbertSingularDecisionAux.mkRatSafe (c.1.1.getD 0 0, c.1.2.getD 0 0) = A ∧
      HilbertSingularDecisionAux.mkRatSafe (c.1.1.getD 1 0, c.1.2.getD 1 0) = B ∧
      checkCore l (tors.map fun u => (u.1.num, u.1.den)) c := by
  have hirr : Irreducible (q l) := absq_imp_irred habs
  have ha : 0 < A.den ∧ A.num.natAbs.Coprime A.den := ⟨A.pos, A.reduced⟩
  have hb : 0 < B.den ∧ B.num.natAbs.Coprime B.den := ⟨B.pos, B.reduced⟩
  have hAmk : HilbertSingularDecisionAux.mkRatSafe (A.num, A.den) = A :=
    HilbertSingularDecisionAux.mkRatSafe_rat A
  have hBmk : HilbertSingularDecisionAux.mkRatSafe (B.num, B.den) = B :=
    HilbertSingularDecisionAux.mkRatSafe_rat B
  have hdisc : 4 * A.num ^ 3 * Int.ofNat (B.den ^ 2) + 27 * B.num ^ 2 * Int.ofNat (A.den ^ 3) ≠ 0 := by
    have hEll := (isElliptic_iff_disc_ne_zero A B).mp hw.isElliptic
    have had : (A.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr A.den_nz
    have hbd : (B.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr B.den_nz
    intro h0
    apply hEll
    have hq0 : ((4 * A.num ^ 3 * Int.ofNat (B.den ^ 2) +
        27 * B.num ^ 2 * Int.ofNat (A.den ^ 3) : ℤ) : ℚ) = 0 := by exact_mod_cast h0
    have hAdiv : (A.num : ℚ) / (A.den : ℚ) = A := Rat.num_div_den A
    have hBdiv : (B.num : ℚ) / (B.den : ℚ) = B := Rat.num_div_den B
    rw [← hAdiv, ← hBdiv]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.ofNat_eq_natCast,
      Int.cast_natCast, Nat.cast_pow] at hq0
    field_simp [had, hbd]
    linarith
  obtain ⟨Q_weier, hQ_weier⟩ := hw.weierstrass_dvd
  obtain ⟨z, hz_pos, qw, hqw⟩ := clearD_poly Q_weier
  have hweier_eq : poly (scaleT (Int.ofNat z.toNat) (weierT A.num A.den B.num B.den r₁ d₁ r₂ d₂)) =
      poly (mulT (scaleT (Int.ofNat (A.den * B.den)) qw) l) := by
    have hinj : Function.Injective (MvPolynomial.map (Int.castRingHom ℚ) : MvPolynomial (Fin 2) ℤ → MvPolynomial (Fin 2) ℚ) :=
      MvPolynomial.map_injective _ (fun x y h => by exact_mod_cast (show (x : ℚ) = y from h))
    apply hinj
    change q (scaleT (Int.ofNat z.toNat) (weierT A.num A.den B.num B.den r₁ d₁ r₂ d₂)) =
      q (mulT (scaleT (Int.ofNat (A.den * B.den)) qw) l)
    have hzt : (Int.ofNat z.toNat : ℤ) = z := Int.toNat_of_nonneg (le_of_lt hz_pos)
    rw [hzt, q_scaleT, q_weierT A.num A.den B.num B.den ha hb r₁ d₁ r₂ d₂, hAmk, hBmk, hQ_weier,
      q_mulT, q_scaleT, hqw]
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    ring
  have hndvd_prod : ¬ (q l ∣ q (mulT d₁ d₂)) := by
    rw [q_mulT]
    intro hd
    rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr).dvd_or_dvd hd with h1 | h2
    · exact hw.ndvd_d₁ h1
    · exact hw.ndvd_d₂ h2
  obtain ⟨wp0, ap0, bp0, hp0_nz, hp0_eq⟩ := exists_elim_cert hirr hndvd_prod 0
  obtain ⟨wp1, ap1, bp1, hp1_nz, hp1_eq⟩ := exists_elim_cert hirr hndvd_prod 1
  have habsQ : Irreducible (MvPolynomial.map (algebraMap ℚ K) (q l)) := by
    have hcomp : MvPolynomial.map (Int.castRingHom K) (poly l) =
        MvPolynomial.map (algebraMap ℚ K) (q l) := by
      dsimp only [q]
      rw [MvPolynomial.map_map]
      congr 1
    exact hcomp ▸ habs
  have hndvd_jac : ¬ (q l ∣ q (jacT l r₁ d₁)) := by
    rw [q_jacT]
    exact not_dvd_jac_of_nonconst (q l) (q r₁) (q d₁) hirr habsQ hw.ndvd_d₁ hw.nonconst
  obtain ⟨wj0, aj0, bj0, hj0_nz, hj0_eq⟩ := exists_elim_cert hirr hndvd_jac 0
  obtain ⟨wj1, aj1, bj1, hj1_nz, hj1_eq⟩ := exists_elim_cert hirr hndvd_jac 1
  have hfib_exists : ∀ L : List (ℚ × ℚ), ∃ fibers : List ElimPair,
      fibers.length = L.length ∧
      ∀ i ∈ List.range L.length,
        let xd := (L.map fun u => (u.1.num, u.1.den)).getD i (0, 1)
        let ep := fibers.getD i defaultEP
        let lin := subT (scaleT (Int.ofNat xd.2) r₁) (scaleT xd.1 d₁)
        elimOk 0 l lin ep.1 ∧ elimOk 1 l lin ep.2 := by
    intro L
    induction L with
    | nil => exact ⟨[], rfl, fun _ h => by simp at h⟩
    | cons u L ih =>
      obtain ⟨fibers, hlen, hall⟩ := ih
      let lin := subT (scaleT (Int.ofNat u.1.den) r₁) (scaleT u.1.num d₁)
      have hndvd_lin : ¬ (q l ∣ q lin) := by
        intro hd
        apply hw.nonconst u.1
        have hq_lin : q lin = MvPolynomial.C (u.1.den : ℚ) * (q r₁ - MvPolynomial.C u.1 * q d₁) := by
          dsimp only [lin]
          rw [q_subT, q_scaleT, q_scaleT]
          have hmul : (MvPolynomial.C (u.1.den : ℚ) : MvPolynomial (Fin 2) ℚ) * MvPolynomial.C u.1 =
              MvPolynomial.C (u.1.num : ℚ) := by
            rw [← map_mul, mul_comm, Rat.mul_den_eq_num]
          simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
          linear_combination (q d₁) * hmul
        rw [hq_lin] at hd
        obtain ⟨k, hk⟩ := hd
        have hd_ne : (u.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.1.den_nz
        refine ⟨MvPolynomial.C ((u.1.den : ℚ)⁻¹) * k, ?_⟩
        have h1 := congrArg (fun p => MvPolynomial.C ((u.1.den : ℚ)⁻¹) * p) hk
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_ne, map_one, one_mul] at h1
        rw [h1]
        ring
      obtain ⟨wf0, af0, bf0, hf0_nz, hf0_eq⟩ := exists_elim_cert hirr hndvd_lin 0
      obtain ⟨wf1, af1, bf1, hf1_nz, hf1_eq⟩ := exists_elim_cert hirr hndvd_lin 1
      refine ⟨((wf0, af0, bf0), (wf1, af1, bf1)) :: fibers, by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero =>
        exact ⟨⟨hf0_nz, hf0_eq⟩, ⟨hf1_nz, hf1_eq⟩⟩
      | succ j =>
        have hj : j ∈ List.range L.length := by
          simp only [List.mem_range, List.length_cons] at hi ⊢
          omega
        simpa [List.getD] using hall j hj
  obtain ⟨fibers, hfib_len, hfib_all⟩ := hfib_exists tors
  let poleEP : ElimPair := ((wp0, ap0, bp0), (wp1, ap1, bp1))
  let jacEP : ElimPair := ((wj0, aj0, bj0), (wj1, aj1, bj1))
  let c : Cert :=
    (([A.num, B.num], [A.den, B.den, z.toNat]),
     ([r₁, d₁, r₂, d₂, scaleT (Int.ofNat (A.den * B.den)) qw], poleEP :: jacEP :: fibers))
  refine ⟨c, hAmk, hBmk, ha, hb, hdisc, Int.lt_toNat.mpr hz_pos, hweier_eq,
    ⟨hp0_nz, hp0_eq⟩, ⟨hp1_nz, hp1_eq⟩, ⟨hj0_nz, hj0_eq⟩, ⟨hj1_nz, hj1_eq⟩,
    by simp [c, hfib_len], fun i hi => ?_⟩
  have hi' : i ∈ List.range tors.length := by simpa using hi
  simpa [c, List.getD] using hfib_all i hi'

private def defaultCert : Cert := (([], []), ([], []))

private def decodeCert (n : ℕ) : Cert :=
  (Encodable.decode (α := Cert) n).getD defaultCert

private lemma primrec_decodeCert : Primrec decodeCert :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const defaultCert)

open Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent
  (shortCurve shortCurve_nonsingular_iff shortCurve_grad_ne_zero isElliptic_shortCurve_iff
   exists_rational_map_to_elliptic finite_zeros_of_finite_elliptic finite_elliptic_of_finite_zeros)

private def cubic (c a b : ℤ) : T :=
  [(-c,3,0), (c,0,2), (-a,1,0), (-b,0,0)]

private def output (s : Cert) : T :=
  let d := Int.ofNat (s.1.2.getD 0 0)
  let e := Int.ofNat (s.1.2.getD 1 0)
  cubic (d * e) (s.1.1.getD 0 0 * e) (s.1.1.getD 1 0 * d)

private lemma outputP : Primrec output := by
  have hz : Primrec (fun s : Cert => s.1.1) := Primrec.fst.comp Primrec.fst
  have hn : Primrec (fun s : Cert => s.1.2) := Primrec.snd.comp Primrec.fst
  have d := HilbertSingularDecisionAux.primrec_int_ofNat.comp
    ((Primrec.list_getD (0 : ℕ)).comp hn (Primrec.const 0))
  have e := HilbertSingularDecisionAux.primrec_int_ofNat.comp
    ((Primrec.list_getD (0 : ℕ)).comp hn (Primrec.const 1))
  have a := HilbertSingularDecisionAux.primrec_int_mul.comp
    ((Primrec.list_getD (0 : ℤ)).comp hz (Primrec.const 0)) e
  have b := HilbertSingularDecisionAux.primrec_int_mul.comp
    ((Primrec.list_getD (0 : ℤ)).comp hz (Primrec.const 1)) d
  have c := HilbertSingularDecisionAux.primrec_int_mul.comp d e
  have neg {f : Cert → ℤ} (h : Primrec f) : Primrec (fun s => -f s) :=
    (HilbertSingularDecisionAux.primrec_int_mul.comp (Primrec.const (-1 : ℤ)) h).of_eq
      (fun s => by simp)
  exact Primrec.list_cons.comp ((neg c).pair (Primrec.const (3,0)))
    (Primrec.list_cons.comp (c.pair (Primrec.const (0,2)))
      (Primrec.list_cons.comp ((neg a).pair (Primrec.const (1,0)))
        (Primrec.list_cons.comp ((neg b).pair (Primrec.const (0,0))) (Primrec.const []))))

private lemma search : ∃ f : T × (ℚ × ℚ) →. T, Partrec f ∧
    ∀ l u, one l → ∃ s : Cert, output s ∈ f (l,u) ∧ checkCore l [] s := by
  classical
  let test (x : T × (ℚ × ℚ)) (n : ℕ) :=
    if checkCore x.1 [] (decodeCert n) then some (output (decodeCert n)) else none
  have ht : Primrec₂ test := (Primrec.ite
    (primrec_checkCore.comp (Primrec.pair
      (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.const []))
      (primrec_decodeCert.comp Primrec.snd)))
    (Primrec.option_some.comp (outputP.comp (primrec_decodeCert.comp Primrec.snd)))
    (Primrec.const none)).to₂
  refine ⟨_, Partrec.rfindOpt ht.to_comp, ?_⟩
  intro l u h
  obtain ⟨A,B,r,d,t,e,hE,hd,he,hn,hw⟩ := exists_rational_map_to_elliptic h
  obtain ⟨s,_,_,hs⟩ := checkCore_complete h.1
    (A := A) (B := B) (r₁ := r) (d₁ := d) (r₂ := t) (d₂ := e)
    ⟨hE,hd,he,hn,hw⟩ []
  have dom : (Nat.rfindOpt (test (l,u))).Dom := by
    apply Nat.rfindOpt_dom.mpr
    refine ⟨Encodable.encode s, output s, ?_⟩
    have hd' : decodeCert (Encodable.encode s) = s := by
      unfold decodeCert
      rw [Encodable.encodek]
      rfl
    change checkCore l [] s at hs
    simp [test, hd', hs]
  have hm := Part.get_mem dom
  obtain ⟨n,hn'⟩ := Nat.rfindOpt_spec hm
  unfold test at hn'
  split at hn'
  next h' =>
    have heq := Option.some.inj (Option.mem_def.mp hn')
    exact ⟨decodeCert n, heq.symm ▸ hm, h'⟩
  next => simp at hn'

open MvPolynomial in
private lemma cubicDegree (c a b : ℤ) (hc : c ≠ 0) :
    (poly (cubic c a b)).totalDegree = 3 := by
    simp only [poly, cubic, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      pow_zero, pow_one, mul_one, add_zero]
    have h : (C (-c) * (X 0 : MvPolynomial (Fin 2) ℤ) ^ 3).totalDegree = 3 := by
      rw [totalDegree_mul_of_isDomain (by simp [hc]) (pow_ne_zero _ (X_ne_zero _)),
        totalDegree_C, totalDegree_X_pow, zero_add]
    rw [totalDegree_add_eq_left_of_totalDegree_lt, h]
    rw [h]
    apply lt_of_le_of_lt (totalDegree_add _ _)
    apply max_lt
    · exact lt_of_le_of_lt (totalDegree_mul _ _) (by rw [totalDegree_C, totalDegree_X_pow]; decide)
    · apply lt_of_le_of_lt (totalDegree_add _ _)
      exact max_lt (lt_of_le_of_lt (totalDegree_mul _ _) (by rw [totalDegree_C, totalDegree_X]; decide)) (by rw [totalDegree_C]; decide)

private lemma pointInf (w : T) (A B : ℚ) [(shortCurve A B).IsElliptic]
    (hz : ∀ x y, (x,y) ∈ Z w ↔ y ^ 2 = x ^ 3 + A * x + B) :
    (Z w).Infinite ↔ Infinite (shortCurve A B).toAffine.Point := by
  let E := (shortCurve A B).toAffine
  let g : Z w → E.Point := fun u => .some u.val.1 u.val.2
    ((shortCurve_nonsingular_iff _ _).mpr ((hz _ _).mp u.property))
  constructor
  · intro h
    have : Infinite (Z w) := h.to_subtype
    apply Infinite.of_injective g
    intro u v huv
    have eq := WeierstrassCurve.Affine.Point.some.inj huv
    exact Subtype.ext (Prod.ext eq.1 eq.2)
  · intro h hf
    have : Finite (Z w) := hf
    let f : Option (Z w) → E.Point := fun o => o.elim 0 g
    have sur : Function.Surjective f := by
      rintro (_ | ⟨x,y,hxy⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some ⟨(x,y),(hz x y).mpr ((shortCurve_nonsingular_iff x y).mp hxy)⟩,rfl⟩
    exact (not_finite_iff_infinite.mpr h) (Finite.of_surjective f sur)

open Polynomial

-- The two partials of q*p^3 + a*p*q^3 + b*q^4.
private lemma wronskian_zero (a b : K) (disc : 4*a^3+27*b^2 ≠ 0)
    (p q r : K[X]) (hq : q ≠ 0) (hpq : IsCoprime p q)
    (hs : r^2 = q*p^3 + C a*p*q^3 + C b*q^4) :
    q * derivative p = derivative q * p := by
  let U := 3*p^2*q + C a*q^3
  let V := p^3 + 3*C a*p*q^2 + 4*C b*q^3
  let W := q * derivative p - derivative q * p
  let S := 6*C a*p^2 - 9*C b*p*q + 16*C a^2*q^2
  let R := -18*C a*p*q + 27*C b*q^2
  let d := 4 * (4*a^3 + 27*b^2)
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) disc
  have res : S * U + R * V = C d * q^5 := by
    simp only [S,U,R,V,d,map_mul,map_add,map_pow,map_ofNat]
    ring
  have der : U * derivative p + V * derivative q = 2*r*derivative r := by
    have h := congrArg derivative hs
    simp only [derivative_add,derivative_mul,derivative_pow,derivative_C] at h
    norm_num at h
    simp only [map_ofNat] at h
    dsimp [U,V]
    linear_combination -h
  have eu : p*U + q*V = 4*r^2 := by rw [hs]; unfold U V; ring
  have hu : U*W = r*(2*q*derivative r - 4*r*derivative q) := by
    unfold W
    linear_combination q * der - derivative q * eu
  have hv : V*W = r*(4*r*derivative p - 2*p*derivative r) := by
    unfold W
    linear_combination derivative p * eu - p * der
  have hcop : IsCoprime V q := by
    have h : IsCoprime (p^3) q := hpq.pow_left
    obtain ⟨s,t,e⟩ := h
    exact ⟨s,t-s*(3*C a*p*q+4*C b*q^2),by unfold V; linear_combination e⟩
  have hw : r ∣ W := by
    have hdv : r ∣ C d * q^5 * W := by
      rw [← res,add_mul,mul_assoc,mul_assoc R,hu,hv]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
        (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    have hqv : r ∣ q^5*W := by
      convert dvd_mul_of_dvd_right hdv (C d⁻¹) using 1
      rw [← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
    obtain ⟨s,t,e⟩ := (show IsCoprime V (q^5) from hcop.pow_right)
    rw [← one_mul W, ← e, add_mul, mul_assoc, mul_assoc t]
    exact dvd_add (dvd_mul_of_dvd_right ⟨_,hv⟩ _) (dvd_mul_of_dvd_right hqv _)
  apply sub_eq_zero.mp
  change W = 0
  by_contra hn
  obtain ⟨z,hz⟩ := hw
  have hr : r ≠ 0 := left_ne_zero_of_mul (hz ▸ hn : r*z ≠ 0)
  have hzn : z ≠ 0 := right_ne_zero_of_mul (hz ▸ hn : r*z ≠ 0)
  let m := max p.natDegree q.natDegree
  have hp : p.natDegree ≤ m := le_max_left _ _
  have hq' : q.natDegree ≤ m := le_max_right _ _
  have hm : 0 < m := by
    by_contra! he
    apply hn
    simp [W,derivative_of_natDegree_zero (show p.natDegree = 0 by omega),
      derivative_of_natDegree_zero (show q.natDegree = 0 by omega)]
  have hr' : r.natDegree ≤ 2*m := by
    have h : (r^2).natDegree ≤ 4*m := by rw [hs]; compute_degree; omega
    rw [natDegree_pow] at h
    omega
  have du : U*z = 2*q*derivative r - 4*r*derivative q := by
    apply mul_left_cancel₀ hr
    rw [← hu,hz]; ring
  have dv : V*z = 4*r*derivative p - 2*p*derivative r := by
    apply mul_left_cancel₀ hr
    rw [← hv,hz]; ring
  have dp := natDegree_derivative_le p
  have dq := natDegree_derivative_le q
  have dr := natDegree_derivative_le r
  have bu : (U*z).natDegree ≤ 3*m-1 := by rw [du]; compute_degree; omega
  have bv : (V*z).natDegree ≤ 3*m-1 := by rw [dv]; compute_degree; omega
  by_cases h : p.natDegree ≤ q.natDegree
  · have bs : S.natDegree ≤ 2*m := by unfold S; compute_degree; omega
    have br : R.natDegree ≤ 2*m := by unfold R; compute_degree; omega
    have hbound : (C d*q^5*z).natDegree ≤ 5*m-1 := by
      rw [← res, add_mul, mul_assoc, mul_assoc R]
      apply le_trans (natDegree_add_le _ _)
      exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
    rw [natDegree_mul (mul_ne_zero (by simp [hd]) (pow_ne_zero _ hq)) hzn,
      natDegree_mul (by simp [hd]) (pow_ne_zero _ hq), natDegree_pow] at hbound
    unfold m at *
    omega
  · have hvd : V.natDegree = 3*m := by
      have lt : (3*C a*p*q^2+4*C b*q^3).natDegree < (p^3).natDegree := by
        rw [natDegree_pow]
        apply lt_of_le_of_lt (b := 3*p.natDegree-1)
        · compute_degree; omega
        omega
      unfold V
      rw [add_assoc,natDegree_add_eq_left_of_natDegree_lt lt,natDegree_pow]
      unfold m; omega
    have hvn : V ≠ 0 := by intro e; rw [e,natDegree_zero] at hvd; omega
    rw [natDegree_mul hvn hzn,hvd] at bv
    omega

private lemma noParam (a b : K) (disc : 4*a^3+27*b^2 ≠ 0)
    (x y : RatFunc K)
    (h : y^2 = x^3 + algebraMap K (RatFunc K) a*x + algebraMap K (RatFunc K) b) :
    IsAlgebraic K x ∧ IsAlgebraic K y := by
  let p := x.num
  let q := x.denom
  let j := algebraMap K[X] (RatFunc K)
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hq : q ≠ 0 := RatFunc.denom_ne_zero x
  have hq' : j q ≠ 0 := (map_ne_zero_iff j hj).mpr hq
  have hx : j p / j q = x := RatFunc.num_div_denom x
  have hc (t : K) : j (C t) = algebraMap K (RatFunc K) t := by
    exact IsScalarTower.algebraMap_apply K K[X] (RatFunc K) t |>.symm
  let f := q*p^3 + C a*p*q^3 + C b*q^4
  have he : (y*j q^2)^2 = j f := by
    simp only [f,map_add,map_mul,map_pow,hc,mul_pow,h,← hx]
    field_simp

  have hi : IsIntegral K[X] (y*j q^2) :=
    IsIntegral.of_pow (n := 2) (by norm_num) (by rw [he]; exact isIntegral_algebraMap)
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hs : r^2 = f := by
    apply hj
    rw [map_pow,show j r = y*j q^2 from hr,he]
  obtain ⟨t,ht⟩ := poly_deriv_proportional q p hq
    (wronskian_zero a b disc p q r hq (RatFunc.isCoprime_num_denom x) hs)
  rw [ht,map_mul,hc,mul_div_cancel_right₀ _ hq'] at hx
  have ha : IsAlgebraic K x := hx ▸ isAlgebraic_algebraMap t
  refine ⟨ha,?_⟩
  have hy : IsIntegral K (y^2) := by
    rw [h]
    exact ((ha.isIntegral.pow 3).add ((isIntegral_algebraMap).mul ha.isIntegral)).add
      isIntegral_algebraMap
  exact (IsIntegral.of_pow (by norm_num : 0 < 2) hy).isAlgebraic

private lemma cubicEval {M : Type} [Field M] [CharZero M] (c a b : ℤ) (hc : c ≠ 0)
    (x y : M) :
    MvPolynomial.aeval ![x,y] (poly (cubic c a b)) = 0 ↔
      y^2 = x^3 + (a:M)/c*x + (b:M)/c := by
  have h : (c:M) ≠ 0 := by exact_mod_cast hc
  simp [poly,cubic]
  field_simp
  constructor <;> intro e <;> linear_combination e

open Conjectures.CenterManuscripts.PlaneHighAux (U V trU) in
private lemma cubicOne (c a b : ℤ) (hc : c ≠ 0)
    (disc : 4*((a:ℚ)/c)^3 + 27*((b:ℚ)/c)^2 ≠ 0) : one (cubic c a b) := by
  let A := (a:K)/c
  let B := (b:K)/c
  let E := shortCurve A B
  have hcK : (c:K) ≠ 0 := by exact_mod_cast hc
  have hd : 4*A^3 + 27*B^2 ≠ 0 := by
    have h := (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr disc
    simpa [A,B] using h
  have : E.IsElliptic := (isElliptic_shortCurve_iff A B).mpr hd
  refine ⟨?_,?_,?_⟩
  · let e := Bivariate.equivMvPolynomial K
    have hir : Irreducible (e E.toAffine.polynomial) :=
      (MulEquiv.irreducible_iff e.toMulEquiv).mpr E.toAffine.irreducible_polynomial
    have hunit : IsUnit (MvPolynomial.C (c:K) : MvPolynomial (Fin 2) K) :=
      (isUnit_iff_ne_zero.mpr hcK).map MvPolynomial.C
    unfold absq
    rw [show MvPolynomial.map (Int.castRingHom K) (poly (cubic c a b)) =
        MvPolynomial.C (c:K) * e E.toAffine.polynomial by
      have hA : MvPolynomial.C (c:K) * (MvPolynomial.C A : MvPolynomial (Fin 2) K) =
          MvPolynomial.C (a:K) := by rw [← map_mul,show (c:K)*A = a by unfold A; field_simp]
      have hB : MvPolynomial.C (c:K) * (MvPolynomial.C B : MvPolynomial (Fin 2) K) =
          MvPolynomial.C (b:K) := by rw [← map_mul,show (c:K)*B = b by unfold B; field_simp]
      simp only [map_intCast] at hA hB
      simp [poly,cubic,E,WeierstrassCurve.Affine.polynomial,e,
        Bivariate.equivMvPolynomial_C_C,Bivariate.equivMvPolynomial_C_X,
        Bivariate.equivMvPolynomial_X]
      linear_combination MvPolynomial.X 0 * hA + hB]
    exact (irreducible_isUnit_mul hunit).mpr hir
  · intro h
    let x := U E.toAffine
    let y := V E.toAffine
    have eq := Conjectures.CenterManuscripts.PlaneCandidateTables.JacobianDescent.shortCurve_V_sq A B
    have : CharZero E.toAffine.FunctionField :=
      charZero_of_injective_algebraMap (algebraMap K E.toAffine.FunctionField).injective
    have hz : MvPolynomial.aeval ![x,y] (poly (cubic c a b)) = 0 := by
      have h0 := (cubicEval c a b hc x y).mpr (by simpa [x,y,E,A,B] using eq)
      rw [← h0]; simp only [MvPolynomial.aeval_def]; congr 1; exact Subsingleton.elim _ _
    exact trU E.toAffine (h.2 E x y hz).1
  · rintro ⟨x,y,he,hn⟩
    apply hn
    apply noParam A B hd
    have he' : @MvPolynomial.aeval ℤ (RatFunc K) (Fin 2) _ _ (Ring.toIntAlgebra (RatFunc K)) ![x, y] (poly (cubic c a b)) = 0 := by
      rw [← he]; simp only [MvPolynomial.aeval_def]; congr 1; exact Subsingleton.elim _ _
    simpa [A,B] using (cubicEval c a b hc x y).mp he'

private lemma model (c a b : ℤ) (hc : c ≠ 0) (A B : ℚ)
    (ha : A = (a:ℚ)/c) (hb : B = (b:ℚ)/c) [(shortCurve A B).IsElliptic] :
    one (cubic c a b) ∧ (∀ v, ¬ bad (cubic c a b) v) ∧
    (poly (cubic c a b)).totalDegree = 3 ∧
    ((Z (cubic c a b)).Infinite ↔ Infinite (shortCurve A B).toAffine.Point) := by
  subst A B
  refine ⟨cubicOne c a b hc ((isElliptic_shortCurve_iff _ _).mp inferInstance),?_,
    cubicDegree c a b hc,pointInf _ _ _ (fun x y => cubicEval c a b hc x y)⟩
  rintro ⟨x,y⟩ ⟨hz,hd⟩
  have hx := hd 0
  have hy := hd 1
  have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have hn := (shortCurve_nonsingular_iff (a := (a:ℚ)/c) (b := (b:ℚ)/c) x y).mpr
    ((cubicEval c a b hc x y).mp hz)
  simp [poly,cubic] at hx hy
  rcases shortCurve_grad_ne_zero hn with h | h
  · exact h (by rw [hy.resolve_left hc, mul_zero])
  · apply h
    field_simp
    linear_combination -hx

private lemma sound (l : T) (u : ℚ × ℚ) (hl : one l) (hu : u ∈ Z l)
    (hreg : ¬ bad l u) (s : Cert) (hc : checkCore l [] s) :
    one (output s) ∧ (∀ v, ¬ bad (output s) v) ∧ (poly (output s)).totalDegree = 3 ∧
      ((Z l).Infinite ↔ (Z (output s)).Infinite) := by
  let d := s.1.2.getD 0 0
  let e := s.1.2.getD 1 0
  let m := s.1.1.getD 0 0
  let n := s.1.1.getD 1 0
  let A := HilbertSingularDecisionAux.mkRatSafe (m,d)
  let B := HilbertSingularDecisionAux.mkRatSafe (n,e)
  have hw := checkCore_sound_witness (absq_imp_irred hl.1) hc
  have : (shortCurve A B).IsElliptic := hw.isElliptic
  have hd : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hc.1.1)
  have he : (e:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hc.2.1.1)
  have hn : Int.ofNat d * Int.ofNat e ≠ 0 := by
    simp only [Int.ofNat_eq_natCast]
    exact_mod_cast mul_ne_zero hd he
  have ha : A = ((m * Int.ofNat e : ℤ):ℚ) / ((Int.ofNat d * Int.ofNat e : ℤ):ℚ) := by
    rw [show A = (m:ℚ)/d from HilbertSingularDecisionAux.mkRatSafe_eq_div (p := (m,d)) hc.1]
    simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
    field_simp
  have hb : B = ((n * Int.ofNat d : ℤ):ℚ) / ((Int.ofNat d * Int.ofNat e : ℤ):ℚ) := by
    rw [show B = (n:ℚ)/e from HilbertSingularDecisionAux.mkRatSafe_eq_div (p := (n,e)) hc.2.1]
    simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
    field_simp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := model _ _ _ hn A B ha hb
  refine ⟨h₁,h₂,h₃,Iff.trans ?_ h₄.symm⟩
  constructor
  · intro hi
    exact ⟨fun hf => hi (finite_zeros_of_finite_elliptic hl A B _ _ _ _
      hw.ndvd_d₁ hw.ndvd_d₂ hw.nonconst hw.weierstrass_dvd hf)⟩
  · intro hi hf
    exact (not_finite_iff_infinite.mpr hi) (finite_elliptic_of_finite_zeros hl A B _ _ _ _
      hw.ndvd_d₁ hw.ndvd_d₂ hw.nonconst hw.weierstrass_dvd hf ⟨u,hu,hreg⟩)

end Conjectures.CenterManuscripts.PointedCubicProof

open Conjectures.CenterManuscripts.PointedCubicProof

theorem Conjectures.CenterManuscripts.PlanePointedCubicReduction : (by
  classical
  exact let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let Z := fun l : List (ℤ × ℕ × ℕ) => {u : ℚ × ℚ | MvPolynomial.aeval ![u.1,u.2] (poly l) = 0}; let absq := fun l => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)); let high := fun l : List (ℤ × ℕ × ℕ) => Irreducible (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (poly l)) ∧ ∀ E : WeierstrassCurve (AlgebraicClosure ℚ), ∀ [h : E.IsElliptic], ∀ x y : E.toAffine.FunctionField, MvPolynomial.aeval ![x,y] (poly l) = 0 → IsAlgebraic (AlgebraicClosure ℚ) x ∧ IsAlgebraic (AlgebraicClosure ℚ) y; let K := AlgebraicClosure ℚ; let par := fun l => ∃ x y : RatFunc K, MvPolynomial.aeval ![x,y] (poly l) = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y); let one := fun l => absq l ∧ ¬ high l ∧ ¬ par l; let bad := fun l (u : ℚ × ℚ) => u ∈ Z l ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i (poly l)) = 0; ∃ f : List (ℤ × ℕ × ℕ) × (ℚ × ℚ) →. List (ℤ × ℕ × ℕ), Partrec f ∧ ∀ l u, one l → u ∈ Z l → ¬ bad l u → ∃ w ∈ f (l,u), one w ∧ (∀ v, ¬ bad w v) ∧ (poly w).totalDegree = 3 ∧ ((Z l).Infinite ↔ (Z w).Infinite)) := by
  intro poly Z absq high K par one bad
  obtain ⟨f,hf,hs⟩ := search
  refine ⟨f,hf,?_⟩
  intro l u hl hu hreg
  obtain ⟨s,hm,hc⟩ := hs l u hl
  refine ⟨output s,hm,?_⟩
  exact sound l u hl hu hreg s hc
