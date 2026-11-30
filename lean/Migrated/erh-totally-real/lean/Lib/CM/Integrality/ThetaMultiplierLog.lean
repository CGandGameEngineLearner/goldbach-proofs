import Lib.General.Algebra.IntegralPowerSeries
import Mathlib.RingTheory.PowerSeries.Log

/-!
# Divided Logarithm and Character Projection of a Theta Multiplication Quotient

For a normalized formal unit `U = D ^ p + p • H` in `MvPowerSeries σ R`, the partial derivatives of
its divided logarithm `(p : L)⁻¹ • log U` are integral. Rescaling by coordinate scales `t : σ → R`
at the critical scale `p ∣ s ^ (p - 1)` and projecting onto a Frobenius-fixed multiplier character
`ν` of a prime-to-`p` finite group `Γ` produces an integral power series whose terms modulo `p` are
supported strictly on the critical primitive exponents `P` and their first Frobenius shifts `p • P`.
-/

namespace New.Raynaud

open MvPowerSeries

variable {σ R L : Type*} [CommRing R] [Field L] [CharZero L]

/-- The logarithm of a normalized formal unit, divided by the indicated integer. -/
noncomputable def dividedLog (n : ℕ) (φ : R →+* L) (U : MvPowerSeries σ R) :
    MvPowerSeries σ L :=
  (n : L)⁻¹ • (PowerSeries.log L).subst (map φ U - 1)

private theorem mul_pderiv_log (U : MvPowerSeries σ L) (hu : U.constantCoeff = 1) (j : σ) :
    U * pderiv j ((PowerSeries.log L).subst (U - 1)) = pderiv j U := by
  have hs : PowerSeries.HasSubst (U - 1) := .of_constantCoeff_zero (by simp [hu])
  have hgeom : (1 + PowerSeries.X) * PowerSeries.derivative (PowerSeries.log L) = 1 := by
    rw [mul_comm, PowerSeries.derivative_log_mul_one_add_X]
  have hsub : U * (PowerSeries.derivative (PowerSeries.log L)).subst (U - 1) = 1 := by
    simpa [← PowerSeries.coe_substAlgHom hs, PowerSeries.substAlgHom_X] using
      congrArg (PowerSeries.substAlgHom hs) hgeom
  have hchain : pderiv j ((PowerSeries.log L).subst (U - 1)) =
      (PowerSeries.derivative (PowerSeries.log L)).subst (U - 1) * pderiv j U := by
    simp [PowerSeries.subst, New.pderiv_subst, hs.const, ← PowerSeries.derivative.eq_def]
  rw [hchain, ← mul_assoc, hsub, one_mul]

private noncomputable def multiplierGradient (n : ℕ) (U : (MvPowerSeries σ R)ˣ)
    (D H : MvPowerSeries σ R) (j : σ) : MvPowerSeries σ R :=
  (↑U⁻¹ : MvPowerSeries σ R) * (D ^ (n - 1) * pderiv j D + pderiv j H)

private theorem map_multiplierGradient (n : ℕ) (hn : n ≠ 0) (φ : R →+* L)
    (U : (MvPowerSeries σ R)ˣ) (D H : MvPowerSeries σ R)
    (hu : constantCoeff (U : MvPowerSeries σ R) = 1)
    (hpow : (U : MvPowerSeries σ R) = D ^ n + (n : R) • H) (j : σ) :
    map φ (multiplierGradient n U D H j) = pderiv j (dividedLog n φ U) := by
  let T := D ^ (n - 1) * pderiv j D + pderiv j H
  have hdU : pderiv j (U : MvPowerSeries σ R) = (n : R) • T := by
    rw [hpow, map_add, (pderiv j).leibniz_pow, Derivation.map_smul]
    simp [T, smul_add, nsmul_eq_mul, smul_eq_mul, smul_eq_C_mul]
  have hG : T = (U : MvPowerSeries σ R) * multiplierGradient n U D H j := by
    simp [T, multiplierGradient, ← mul_assoc]
  apply (U.isUnit.map (map φ)).mul_left_cancel
  have huL : (map φ (U : MvPowerSeries σ R)).constantCoeff = 1 := by simp [hu]
  rw [dividedLog, Derivation.map_smul, mul_smul_comm, mul_pderiv_log _ huL,
    ← New.map_pderiv, hdU, ← map_mul, ← hG]
  ext d
  simp [hn]

omit [CharZero L] in
private theorem exists_integral_frobenius_coeff [IsLocalRing R] {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField R) p] (φ : R →+* L) (F : MvPowerSeries σ L)
    (j : σ) (G : MvPowerSeries σ R) (hG : map φ G = pderiv j F)
    (m : σ →₀ ℕ) (hm : ¬ p ∣ m j) (k : ℕ) :
    ∃ b : R, φ b = (p : L) ^ k * coeff ((p ^ k) • m) F := by
  let e := (p ^ k) • m
  let d := e - Finsupp.single j 1
  have hp := (Fact.out : p.Prime).pos
  have hm0 : 0 < m j := Nat.pos_of_ne_zero fun h ↦ hm (by simp [h])
  have hej : e j = p ^ k * m j := by simp [e, smul_eq_mul]
  have hepos : 1 ≤ e j := hej ▸ Nat.mul_pos (pow_pos hp _) hm0
  have hde : d + Finsupp.single j 1 = e := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hepos)
  have hdj : d j + 1 = e j := by simpa using DFunLike.congr_fun hde j
  have hc := congrArg (coeff d) hG
  rw [coeff_map, coeff_pderiv, hde, ← Nat.cast_one (R := L), ← Nat.cast_add, hdj, hej,
    Nat.cast_mul, Nat.cast_pow] at hc
  have hu : IsUnit (m j : R) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rwa [map_natCast, Ne, CharP.cast_eq_zero_iff _ p]
  obtain ⟨u, hu⟩ := hu
  refine ⟨coeff d G * (↑u⁻¹ : R), ?_⟩
  apply mul_right_cancel₀ ((Units.map φ.toMonoidHom u).ne_zero)
  change φ _ * φ (u : R) = _ * φ (u : R)
  rw [← map_mul, mul_assoc, Units.inv_mul, mul_one, hc, hu, map_natCast]
  ring

private theorem scale_frobenius_powers {p : ℕ} (hp : 2 ≤ p) (s : R)
    (hs : (p : R) ∣ s ^ (p - 1)) (k : ℕ) :
    ∃ a : R, s ^ (p ^ k) = s * (p : R) ^ k * a ∧ (2 ≤ k → (p : R) ∣ a) := by
  obtain ⟨u, hu⟩ := hs
  induction k with
  | zero => exact ⟨1, by simp, by omega⟩
  | succ k ih =>
    obtain ⟨a, ha, _⟩ := ih
    let h := p ^ k
    have hpos : 0 < h := pow_pos (by omega) k
    have hpow : p ^ (k + 1) = p ^ k + (p - 1) * h := by
      dsimp [h]
      rw [pow_succ', ← one_add_mul]
      congr 1
      omega
    refine ⟨a * u ^ h * (p : R) ^ (h - 1), ?_, ?_⟩
    · rw [hpow, pow_add, pow_mul, hu, mul_pow, ha, pow_succ]
      have hsplit : (p : R) ^ h = p * (p : R) ^ (h - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [hsplit]
      ring
    · intro hk
      have htwo : 1 < h := one_lt_pow₀ (by omega : 1 < p) (by omega : k ≠ 0)
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : h - 1 ≠ 0)) _

private theorem scaleMonomial_smul {M : Type*} [CommMonoid M] (t : σ → M) (m : σ →₀ ℕ) (n : ℕ) :
    (n • m).prod (fun i e ↦ t i ^ e) = (m.prod fun i e ↦ t i ^ e) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,
      Finsupp.prod_add_index' (fun i ↦ pow_zero (t i)) (fun i a b ↦ pow_add (t i) a b),
      ih, pow_succ]

private theorem exists_integral_scaled_multiplier_coeff [IsLocalRing R] {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField R) p] (φ : R →+* L)
    (U : (MvPowerSeries σ R)ˣ) (D H : MvPowerSeries σ R)
    (hu : constantCoeff (U : MvPowerSeries σ R) = 1)
    (hpow : (U : MvPowerSeries σ R) = D ^ p + (p : R) • H)
    (s : R) (hs₀ : φ s ≠ 0) (hs : (p : R) ∣ s ^ (p - 1)) (t : σ → R) (m : σ →₀ ℕ)
    (j : σ) (hm : ¬ p ∣ m j) (b : R) (hb : m.prod (fun i e ↦ t i ^ e) = s * b) (k : ℕ) :
    ∃ v : R,
      coeff ((p ^ k : ℕ) • m)
        ((φ s)⁻¹ • rescale (φ ∘ t) (dividedLog p φ (U : MvPowerSeries σ R))) = φ v ∧
      (2 ≤ k ∨ (p : R) ∣ b → (p : R) ∣ v) := by
  have hprime := Fact.out (p := p.Prime)
  obtain ⟨a, ha, hpa⟩ := scale_frobenius_powers hprime.two_le s hs k
  obtain ⟨g, hg⟩ := exists_integral_frobenius_coeff (σ := σ) (p := p) φ
    (dividedLog p φ (U : MvPowerSeries σ R)) j (multiplierGradient p U D H j)
    (map_multiplierGradient p hprime.ne_zero φ U D H hu hpow j) m hm k
  refine ⟨a * b ^ (p ^ k) * g, ?_, ?_⟩
  · have hprod : m.prod (fun i e ↦ (φ ∘ t) i ^ e) = φ (s * b) := by
      simp [← hb, Finsupp.prod]
    rw [coeff_smul, coeff_rescale, scaleMonomial_smul, hprod, ← map_pow, mul_pow, ha]
    simp only [map_mul, map_pow, map_natCast, hg]
    field_simp [hs₀]
  · rintro (hk | hpb)
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hpa hk) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hpb.pow (pow_ne_zero _ hprime.ne_zero)) _) _

private theorem exists_primitive_index {p : ℕ} (hp : p.Prime) (d : σ →₀ ℕ) (hd : d ≠ 0) :
    ∃ k m j, d = (p ^ k) • m ∧ ¬ p ∣ m j := by
  classical
  induction h : d.degree using Nat.strong_induction_on generalizing d with
  | ind N ih =>
    by_cases hall : ∀ j, p ∣ d j
    · let m := d.mapRange (· / p) (Nat.zero_div _)
      have heq : d = p • m := by
        ext j
        simp [m, smul_eq_mul, Nat.mul_div_cancel' (hall j)]
      have hne : m ≠ 0 := fun hm ↦ hd (by simp [heq, hm])
      have hpos : 0 < m.degree := Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff m).not.mpr hne)
      have hdeg : N = p * m.degree := by simp [← h, heq]
      have hlt : m.degree < N := by rw [hdeg]; nlinarith [hp.two_le]
      obtain ⟨k, v, j, hv, hj⟩ := ih _ hlt m hne rfl
      exact ⟨k + 1, v, j, by rw [heq, hv, smul_smul, pow_succ'], hj⟩
    · obtain ⟨j, hj⟩ := Classical.not_forall.mp hall
      exact ⟨0, d, j, by simp, hj⟩

private theorem scaled_multiplier_normalForm [DecidableEq σ] [IsLocalRing R] {p : ℕ} [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField R) p] (φ : R →+* L)
    (U : (MvPowerSeries σ R)ˣ) (D H : MvPowerSeries σ R)
    (hu : constantCoeff (U : MvPowerSeries σ R) = 1)
    (hpow : (U : MvPowerSeries σ R) = D ^ p + (p : R) • H)
    (s : R) (hs₀ : φ s ≠ 0) (hs : (p : R) ∣ s ^ (p - 1)) (t : σ → R)
    (P : Finset (σ →₀ ℕ)) (keep : (σ →₀ ℕ) → Prop) [DecidablePred keep]
    (hroot : ∀ m, keep (p • m) → keep m)
    (hradius : ∀ m, keep m → (∃ j, ¬ p ∣ m j) →
      ∃ b : R, m.prod (fun i e ↦ t i ^ e) = s * b ∧ (m ∉ P → (p : R) ∣ b)) :
    let S := P ∪ P.image (fun m ↦ p • m)
    let F := (φ s)⁻¹ • rescale (φ ∘ t) (dividedLog p φ (U : MvPowerSeries σ R))
    ∃ G E : MvPowerSeries σ R,
      (∀ d, φ (coeff d G) = if keep d then coeff d F else 0) ∧
      G = (∑ d ∈ S, monomial d (coeff d G)) + (p : R) • E := by
  classical
  intro S F
  have hr (k) (m : σ →₀ ℕ) (h : keep ((p ^ k) • m)) : keep m := by
    induction k with
    | zero => simpa using h
    | succ k ih => exact ih (hroot _ (by simpa [smul_smul, pow_succ'] using h))
  have hzero : coeff 0 F = 0 := by
    have hconst : constantCoeff (map φ (U : MvPowerSeries σ R) - 1) = 0 := by simp [hu]
    simp [F, coeff_rescale, dividedLog, coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hconst]
  have lift (d : σ →₀ ℕ) : ∃ v : R,
      φ v = (if keep d then coeff d F else 0) ∧ (d ∉ S → (p : R) ∣ v) := by
    by_cases hkeep : keep d
    · rw [ite_eq_left hkeep]
      by_cases hdz : d = 0
      · exact ⟨0, by simp [hdz, hzero], fun _ ↦ dvd_zero _⟩
      obtain ⟨k, m, j, rfl, hj⟩ := exists_primitive_index (Fact.out : p.Prime) d hdz
      obtain ⟨b, hb, hbp⟩ := hradius m (hr k m hkeep) ⟨j, hj⟩
      obtain ⟨v, hv, hpv⟩ :=
        exists_integral_scaled_multiplier_coeff φ U D H hu hpow s hs₀ hs t m j hj b hb k
      refine ⟨v, hv.symm, fun hout ↦ hpv ?_⟩
      by_cases htwo : 2 ≤ k
      · exact Or.inl htwo
      · right
        apply hbp
        intro hm
        apply hout
        interval_cases k
        · simp [S, hm]
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm, by simp⟩)
    · exact ⟨0, by simp [hkeep], fun _ ↦ dvd_zero _⟩
  choose G hG hdiv using lift
  have he (d : σ →₀ ℕ) : ∃ x : R, G d = (if d ∈ S then G d else 0) + (p : R) * x := by
    by_cases hd : d ∈ S
    · exact ⟨0, by simp [hd]⟩
    · obtain ⟨x, hx⟩ := hdiv d hd
      exact ⟨x, by simp [hd, hx]⟩
  choose E hE using he
  refine ⟨G, E, hG, ?_⟩
  ext d
  rw [map_add]
  change G d = (coeff d) (∑ v ∈ S, monomial v (G v)) + (p : R) * E d
  simpa [map_sum, coeff_monomial] using hE d

section CharacterProjection

variable {Γ : Type*} [Group Γ] [Fintype Γ]
open scoped Classical

omit [CharZero L] in
private lemma sum_hom_units_eq_zero (ψ : Γ →* L) (hψ : ψ ≠ 1) : ∑ g : Γ, ψ g = 0 := by
  have ⟨g₀, hg₀⟩ : ∃ g₀ : Γ, ψ g₀ ≠ 1 := by
    by_contra h
    push Not at h
    exact hψ (MonoidHom.ext h)
  have hshift : ψ g₀ * ∑ g : Γ, ψ g = ∑ g : Γ, ψ g := by
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ (fun _ ↦ rfl)
  have hmul : (ψ g₀ - 1) * ∑ g : Γ, ψ g = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hg₀)

/-- Character of a Taylor monomial under a diagonal finite group of local similitudes. -/
noncomputable def monomialCharacter (w : σ → Γ →* Lˣ) (m : σ →₀ ℕ) : Γ →* Lˣ :=
  m.prod fun i e ↦ w i ^ e

/-- The finite Teichmüller average on a formal series in eigenparameters. -/
noncomputable def characterProjection (w : σ → Γ →* Lˣ) (ν : Γ →* Lˣ) (F : MvPowerSeries σ L) :
    MvPowerSeries σ L :=
  (Fintype.card Γ : L)⁻¹ • ∑ g : Γ, ((ν g : L)⁻¹) • rescale (fun i ↦ (w i g : L)) F

/-- The normalized finite average keeps exactly the multiplier-character indices, with no change to
their coefficients. -/
theorem coeff_characterProjection (w : σ → Γ →* Lˣ) (ν : Γ →* Lˣ) (F : MvPowerSeries σ L)
    (d : σ →₀ ℕ) :
    coeff d (characterProjection w ν F) = if monomialCharacter w d = ν then coeff d F else 0 := by
  classical
  let χ := monomialCharacter w d
  let ψ : Γ →* L := Units.coeHom L |>.comp (χ / ν)
  have hval (g : Γ) : (χ g : L) = d.prod fun i e ↦ (w i g : L) ^ e := by
    simp [χ, monomialCharacter, Finsupp.prod, MonoidHom.finsetProd_apply]
  have hr (g : Γ) : (ν g : L)⁻¹ * (d.prod (fun i e ↦ (w i g : L) ^ e) * coeff d F) =
      ψ g * coeff d F := by
    rw [← hval]
    simp [ψ, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  rw [characterProjection, coeff_smul, map_sum]
  simp only [coeff_smul, coeff_rescale, hr, ← Finset.sum_mul]
  by_cases h : χ = ν
  · have ht : ψ = 1 := by ext g; simp [ψ, h]
    simp [h, ← show χ = monomialCharacter w d from rfl, ht]
  · have hψ : ψ ≠ 1 := by
      intro hψ
      apply h
      ext g
      have hh := DFunLike.congr_fun hψ g
      simpa [ψ, div_eq_one_iff_eq] using hh
    rw [sum_hom_units_eq_zero ψ hψ, zero_mul, mul_zero, ite_eq_right h]

omit [CharZero L] [Fintype Γ] in
private theorem monomialCharacter_of_frobenius (w : σ → Γ →* Lˣ) (ν : Γ →* Lˣ) {p : ℕ}
    (hc : (Nat.card Γ).Coprime p) (hν : ν ^ p = ν) {m : σ →₀ ℕ}
    (hm : monomialCharacter w (p • m) = ν) : monomialCharacter w m = ν := by
  change (p • m).prod (fun i e ↦ w i ^ e) = ν at hm
  rw [scaleMonomial_smul] at hm
  change monomialCharacter w m ^ p = ν at hm
  apply MonoidHom.ext
  intro g
  obtain ⟨x, rfl⟩ := hc.pow_left_bijective.surjective g
  simpa only [map_pow, MonoidHom.pow_apply] using DFunLike.congr_fun (hm.trans hν.symm) x

/-- The projected log of the actual multiplication quotient, after rescaling, has integral
coefficients and a polynomial normal form modulo `p` with just the critical indices and their first
common shifts. -/
theorem characterProjection_multiplier_normalForm [DecidableEq σ] [IsLocalRing R]
    {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField R) p] (φ : R →+* L)
    (U : (MvPowerSeries σ R)ˣ) (D H : MvPowerSeries σ R)
    (hu : constantCoeff (U : MvPowerSeries σ R) = 1)
    (hpow : (U : MvPowerSeries σ R) = D ^ p + (p : R) • H)
    (s : R) (hs₀ : φ s ≠ 0) (hs : (p : R) ∣ s ^ (p - 1)) (t : σ → R)
    (w : σ → Γ →* Lˣ) (ν : Γ →* Lˣ) (hc : (Nat.card Γ).Coprime p) (hν : ν ^ p = ν)
    (P : Finset (σ →₀ ℕ)) (hradius : ∀ m, monomialCharacter w m = ν → (∃ j, ¬ p ∣ m j) →
      ∃ b : R, m.prod (fun i e ↦ t i ^ e) = s * b ∧ (m ∉ P → (p : R) ∣ b)) :
    let S := P ∪ P.image (fun m ↦ p • m)
    let F := (φ s)⁻¹ • rescale (φ ∘ t) (dividedLog p φ (U : MvPowerSeries σ R))
    ∃ G E : MvPowerSeries σ R, map φ G = characterProjection w ν F ∧
      G = (∑ d ∈ S, monomial d (coeff d G)) + (p : R) • E := by
  classical
  intro S F
  obtain ⟨G, E, hG, hE⟩ := scaled_multiplier_normalForm φ U D H hu hpow s hs₀ hs t P
    (fun m ↦ monomialCharacter w m = ν) (fun _ ↦ monomialCharacter_of_frobenius w ν hc hν) hradius
  refine ⟨G, E, ?_, hE⟩
  ext d
  rw [coeff_map, coeff_characterProjection]
  by_cases h : monomialCharacter w d = ν <;> simpa only [F, h, ↓reduceIte] using hG d

end CharacterProjection

end New.Raynaud
