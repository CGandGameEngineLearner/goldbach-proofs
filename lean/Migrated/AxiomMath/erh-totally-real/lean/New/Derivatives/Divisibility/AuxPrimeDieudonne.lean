import New.Derivatives.Divisibility.AuxPrimeCanonicalBlocks
import New.Derivatives.Divisibility.CMCartierDieudonne
import New.Derivatives.Divisibility.CMCartierMarkedStage
import New.Derivatives.Divisibility.CartierUnmarkedTorsion
import New.Derivatives.Divisibility.MarkedTorsionSpecialization

/-!
# General-`k` Auxiliary-Prime Cartier–Dieudonné Theory at `p = P.d` (`C-DIV-AUX` / `D3`)

Extends the CM Cartier–Dieudonné formal-group machinery (`CMCartierDieudonne.lean`) to the
**auxiliary norm prime `p = P.d = Norm_{k/ℚ}(P.δ)`**, where `P.E s / ℚ` has BOTH:
- **ramified places** `w ∣ (P.rE s)` above `(P.δ) ⊂ 𝓞 k` (all with `e_w = 2`, arbitrary residue
  degree `f_w ≥ 1`, and `|Φ_w| = f_w` marked embeddings cycled by `ramBlockPermG P s`), AND
- **unramified places** `w ∤ (P.rE s)` away from `(P.δ)` (all with `e_w = 1`, arbitrary residue
  degree `f_w ≥ 1`, governed by `AuxPrimeMarked.unramWord P s`).
-/

noncomputable section

open New New.Raynaud NumberField MvPowerSeries Filter Topology Finset IsDedekindDomain
  ERH.CMDieudonne ERH.CMCartierParameters ERH.AuxPrimeMarked ERH.AuxPrimeRamified
open scoped Classical MvPowerSeries.WithPiTopology

namespace ERH.AuxPrimeDieudonne

/-! ## §1. Ramification Dichotomy at `p = P.d` and `aux_unmarkedIdeal_data` -/

section RamificationDichotomy

private lemma mem_differentIdeal_of_pow_eq_one (E K : Type*) [Field E] [NumberField E]
    [Field K] [NumberField K] [Algebra E K] {M : ℕ} (ζ : 𝓞 K) (hζ : ζ ^ M = 1)
    (hgen : Algebra.adjoin E {(ζ : K)} = ⊤) :
    (M : 𝓞 K) ∈ differentIdeal (𝓞 E) (𝓞 K) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have h_mem := aeval_derivative_mem_differentIdeal (𝓞 E) E K ζ hgen
  have hint : IsIntegral (𝓞 E) ζ := Algebra.IsIntegral.isIntegral ζ
  have h_root : Polynomial.aeval ζ (Polynomial.X ^ M - 1 : Polynomial (𝓞 E)) = 0 := by simp [hζ]
  obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hint h_root
  have hder := congrArg (fun p : Polynomial (𝓞 E) ↦ Polynomial.aeval ζ (Polynomial.derivative p)) hh
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
    sub_zero, Polynomial.derivative_mul, map_add, map_mul, minpoly.aeval, zero_mul, add_zero,
    map_natCast, map_pow, Polynomial.aeval_X] at hder
  have h_one : ζ ^ (M - 1) * ζ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hM, hζ]
  have h_eq : (M : 𝓞 K) = Polynomial.aeval ζ (Polynomial.derivative (minpoly (𝓞 E) ζ)) *
      (Polynomial.aeval ζ h * ζ) := by
    calc (M : 𝓞 K) = (M : 𝓞 K) * ζ ^ (M - 1) * ζ := by rw [mul_assoc, h_one, mul_one]
      _ = Polynomial.aeval ζ (Polynomial.derivative (minpoly (𝓞 E) ζ)) * Polynomial.aeval ζ h * ζ := by
          rw [hder]
      _ = _ := by ring
  rw [h_eq]
  exact Ideal.mul_mem_right _ _ h_mem

/-- Generic two-step ramification-index tower helper (no 3-field `IsScalarTower` unfolding). -/
private lemma ramificationIdx_tower_over_one {F L : Type*} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    (w : Ideal (𝓞 L)) [w.IsPrime] (he : w.ramificationIdx (𝓞 F) = 1) :
    w.ramificationIdx ℤ = (w.under (𝓞 F)).ramificationIdx ℤ := by
  rw [Ideal.ramificationIdx_tower (R := ℤ) (w.under (𝓞 F)) w, he, mul_one]

private lemma ramificationIdx_tower_under_one {k F : Type*} [Field k] [NumberField k]
    [Field F] [NumberField F] [Algebra k F]
    (wF : Ideal (𝓞 F)) [wF.IsPrime] (he : (wF.under (𝓞 k)).ramificationIdx ℤ = 1) :
    wF.ramificationIdx ℤ = wF.ramificationIdx (𝓞 k) := by
  rw [Ideal.ramificationIdx_tower (R := ℤ) (wF.under (𝓞 k)) wF, he, one_mul]

/-- Generic degree-2 quadratic ramification-index dichotomy for `F = k(r)` with `r ^ 2 = -δ`,
`Ideal.span {δ}` maximal, and `p` odd. -/
private lemma ramificationIdx_quad_dichotomy {k F : Type*} [Field k] [NumberField k]
    [Field F] [NumberField F] [Algebra k F]
    (hdeg : Module.finrank k F = 2) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {δ : 𝓞 k} (hδ_prime : (Ideal.span {δ}).IsPrime) (hδ_ne : Ideal.span {δ} ≠ ⊥)
    {rF : 𝓞 F} (hrF_sq : rF ^ 2 = -algebraMap (𝓞 k) (𝓞 F) δ)
    (hgen : Algebra.adjoin k ({(rF : F)} : Set F) = ⊤)
    (wF : Ideal (𝓞 F)) [wF.IsPrime] (hdF : (p : 𝓞 F) ∈ wF) :
    wF.ramificationIdx (𝓞 k) = if rF ∈ wF then 2 else 1 := by
  let wk : Ideal (𝓞 k) := wF.under (𝓞 k)
  have hdk : (p : 𝓞 k) ∈ wk := by
    change algebraMap (𝓞 k) (𝓞 F) (p : 𝓞 k) ∈ wF; rwa [map_natCast]
  have hwk_ne : wk ≠ ⊥ := fun h0 ↦
    Nat.cast_ne_zero.2 hp.ne_zero (by rwa [h0, Submodule.mem_bot] at hdk)
  split_ifs with hrF_wF
  · have hδ_wk : δ ∈ wk := by
      change algebraMap (𝓞 k) (𝓞 F) δ ∈ wF
      rw [← neg_neg (algebraMap (𝓞 k) (𝓞 F) δ), ← hrF_sq, sq]
      exact wF.neg_mem (wF.mul_mem_left rF hrF_wF)
    have hwk_eq_δ : wk = Ideal.span {δ} := by
      have hle : Ideal.span {δ} ≤ wk := (Ideal.span_singleton_le_iff_mem _).2 hδ_wk
      have hmax : (Ideal.span {δ}).IsMaximal := hδ_prime.isMaximal hδ_ne
      exact (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
    have hle2 : wF.ramificationIdx (𝓞 k) ≤ 2 := by
      let : Fintype (wk.primesOver (𝓞 F)) := (Algebra.QuasiFinite.finite_primesOver _).fintype
      have hsum := Ideal.sum_ramification_inertia_eq_finrank wk (𝓞 F)
      have h1 : wF.ramificationIdx (𝓞 k) ≤ Module.finrank (𝓞 k) (𝓞 F) := by
        rw [← hsum]
        refine le_trans (Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos wF (𝓞 k))) ?_
        exact Finset.single_le_sum
          (f := fun q : wk.primesOver (𝓞 F) ↦ q.1.ramificationIdx (𝓞 k) * q.1.inertiaDeg (𝓞 k))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨wF, inferInstance, inferInstance⟩)
      rw [← IsFractionRing.finrank_eq (𝓞 k) k (𝓞 F) F, hdeg] at h1
      exact h1
    have hge2 : 2 ≤ wF.ramificationIdx (𝓞 k) := by
      have h_map : wk.map (algebraMap (𝓞 k) (𝓞 F)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hwk_ne
      have hsq_mem : algebraMap (𝓞 k) (𝓞 F) δ ∈ wF ^ 2 := by
        rw [← neg_neg (algebraMap (𝓞 k) (𝓞 F) δ), ← hrF_sq]
        exact (wF ^ 2).neg_mem (Ideal.pow_mem_pow hrF_wF 2)
      have hdvd : wF ^ 2 ∣ wk.map (algebraMap (𝓞 k) (𝓞 F)) := by
        rw [hwk_eq_δ, Ideal.map_span, Set.image_singleton, Ideal.dvd_iff_le,
          Ideal.span_singleton_le_iff_mem]
        exact hsq_mem
      have hfin : FiniteMultiplicity wF (wk.map (algebraMap (𝓞 k) (𝓞 F))) :=
        FiniteMultiplicity.of_not_isUnit
          (fun h ↦ Ideal.IsPrime.ne_top inferInstance (Ideal.isUnit_iff.1 h)) h_map
      rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity wk wF h_map]
      exact hfin.le_multiplicity_of_pow_dvd hdvd
    exact le_antisymm hle2 hge2
  · have h2_not : (2 : 𝓞 F) ∉ wF := by
      intro h2
      have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
      have hab := Nat.gcd_eq_gcd_ab 2 p
      rw [hcop.gcd_eq_one] at hab
      have h1 : (1 : 𝓞 F) = (2 : 𝓞 F) * (Nat.gcdA 2 p : 𝓞 F) + (p : 𝓞 F) * (Nat.gcdB 2 p : 𝓞 F) := by
        exact_mod_cast hab
      exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one wF).2 (by
        rw [h1]; exact wF.add_mem (wF.mul_mem_right _ h2) (wF.mul_mem_right _ hdF)))
    have h2rF_not : (2 : 𝓞 F) * rF ∉ wF := fun h ↦
      ((Ideal.IsPrime.mem_or_mem inferInstance) h).elim h2_not hrF_wF
    have hdiff_F : (2 : 𝓞 F) * rF ∈ differentIdeal (𝓞 k) (𝓞 F) := by
      have hmem := aeval_derivative_mem_differentIdeal (𝓞 k) k F rF hgen
      have hint : IsIntegral (𝓞 k) rF := Algebra.IsIntegral.isIntegral rF
      have hroot : Polynomial.aeval rF (Polynomial.X ^ 2 + Polynomial.C δ : Polynomial (𝓞 k)) = 0 := by
        simp [hrF_sq]
      obtain ⟨h, hh⟩ := minpoly.isIntegrallyClosed_dvd hint hroot
      have hder := congrArg (fun q : Polynomial (𝓞 k) ↦ Polynomial.aeval rF (Polynomial.derivative q)) hh
      simp only [Polynomial.derivative_X_pow, Polynomial.derivative_C,
        add_zero, Polynomial.derivative_mul, map_add, map_mul, minpoly.aeval, zero_mul,
        Nat.cast_ofNat] at hder
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat] at hder
      rw [hder]
      exact Ideal.mul_mem_right _ _ hmem
    have hunram : Algebra.IsUnramifiedAt (𝓞 k) wF :=
      not_dvd_differentIdeal_iff.1 fun h ↦ h2rF_not (Ideal.dvd_iff_le.1 h hdiff_F)
    exact Ideal.ramificationIdx_eq_one wF (𝓞 k)

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable (P : Parameters k) (s : ℕ)

/-- Integral lift of `P.rF = √−P.δ` in `𝓞 P.F`. -/
def rFInt : 𝓞 P.F :=
  ⟨P.rF, IsIntegral.of_pow two_pos (P.rF_sq ▸ ((P.δ).2.map (algebraMap k P.F).toIntAlgHom).neg)⟩

/-- Integral lift of `P.rE s = √−P.δ` in `𝓞 (P.E s)`. -/
def rEInt : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) (rFInt P)

lemma rEInt_coe : ((rEInt P s : 𝓞 (P.E s)) : P.E s) = P.rE s := rfl

lemma rEInt_sq : rEInt P s ^ 2 = -algebraMap (𝓞 k) (𝓞 (P.E s)) P.δ := by
  apply Subtype.ext
  change P.rE s ^ 2 = -(algebraMap k (P.E s) (P.δ : k))
  rw [Parameters.rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]

/-- Integral lift of `P.ζ s` in `𝓞 (P.E s)`. -/
def zetaInt : 𝓞 (P.E s) :=
  ⟨P.ζ s, IsIntegral.of_pow (NeZero.pos (P.q₁ s))
    ((P.isPrimitiveRoot_zeta (s := s)).pow_eq_one ▸ isIntegral_one)⟩

lemma zetaInt_pow : zetaInt P s ^ P.q₁ s = 1 :=
  Subtype.ext (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one

/-- `P.E s / P.F` is unramified at EVERY prime `w` above `P.d` (since `P.d ∤ P.q₁ s`). -/
theorem ramificationIdx_E_over_F_eq_one (w : FinPlace (P.E s))
    (hw : (P.d : 𝓞 (P.E s)) ∈ w.asIdeal) :
    w.asIdeal.ramificationIdx (𝓞 P.F) = 1 := by
  have hnot_q1 : (P.q₁ s : 𝓞 (P.E s)) ∉ w.asIdeal := by
    intro hmem
    have hcop : (P.q₁ s).Coprime P.d := P.coprime_q₁_d s
    have hab := Nat.gcd_eq_gcd_ab (P.q₁ s) P.d
    rw [hcop.gcd_eq_one] at hab
    have h1 : (1 : 𝓞 (P.E s)) = (P.q₁ s : 𝓞 (P.E s)) * (Nat.gcdA (P.q₁ s) P.d : 𝓞 (P.E s)) +
        (P.d : 𝓞 (P.E s)) * (Nat.gcdB (P.q₁ s) P.d : 𝓞 (P.E s)) := by
      exact_mod_cast hab
    exact w.isPrime.one_notMem (by
      rw [h1]; exact w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hmem) (w.asIdeal.mul_mem_right _ hw))
  have hgen : Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top (P.isPrimitiveRoot_zeta (s := s))
  have hdiff : (P.q₁ s : 𝓞 (P.E s)) ∈ differentIdeal (𝓞 P.F) (𝓞 (P.E s)) :=
    mem_differentIdeal_of_pow_eq_one P.F (P.E s) (zetaInt P s) (zetaInt_pow P s) hgen
  have hunram : Algebra.IsUnramifiedAt (𝓞 P.F) w.asIdeal :=
    not_dvd_differentIdeal_iff.1 fun h ↦ hnot_q1 (Ideal.dvd_iff_le.1 h hdiff)
  exact Ideal.ramificationIdx_eq_one w.asIdeal (𝓞 P.F)

/-- Every prime `q` of `k` above `P.d` is unramified over `ℤ`. -/
theorem ramificationIdx_k_eq_one (q : FinPlace k) (hq : (P.d : 𝓞 k) ∈ q.asIdeal) :
    q.asIdeal.ramificationIdx ℤ = 1 :=
  ramificationIdx_eq_one_of_not_dvd_discr
    (auxPrime_not_dvd_discr_k_of_coprime_q₀ P (parameters_d_sq_eq_one_and_pow_ne_neg_one P).2.2) hq

lemma adjoin_rF_eq_top : Algebra.adjoin k ({P.rF} : Set P.F) = ⊤ := by
  let S : Subalgebra k P.F := Algebra.adjoin k ({P.rF} : Set P.F)
  have hle : Module.finrank k S.toSubmodule ≤ 2 :=
    (Submodule.finrank_le S.toSubmodule).trans_eq P.finrank_k_F
  have hpos : 0 < Module.finrank k S.toSubmodule :=
    Module.finrank_pos_iff.2 ⟨⟨(1 : P.F), S.one_mem⟩, ⟨0, S.zero_mem⟩, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩
  have hgt1 : 1 < Module.finrank k S.toSubmodule := by
    by_contra hle1
    have heq1 : Module.finrank k S.toSubmodule = 1 := le_antisymm (not_lt.1 hle1) hpos
    have hbot : S = ⊥ := by
      apply Subalgebra.toSubmodule_injective
      symm
      refine Submodule.eq_of_le_of_finrank_eq
        (by intro x hx; obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hx; exact S.algebraMap_mem c) ?_
      rw [heq1, Algebra.toSubmodule_bot, Submodule.one_eq_span, finrank_span_singleton (one_ne_zero : (1 : P.F) ≠ 0)]
    have hmem_S : P.rF ∈ S := Algebra.subset_adjoin rfl
    rw [hbot] at hmem_S
    obtain ⟨b, hb⟩ := Algebra.mem_bot.1 hmem_S
    have hbk : b ^ 2 = -(P.δ : k) := (algebraMap k P.F).injective (by
      rw [map_pow, hb, P.rF_sq, map_neg])
    have hpos_δ := P.δ_totPos P.baseEmb
    have hreal : (P.baseEmb b).im = 0 :=
      Complex.conj_eq_iff_im.1 (RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal P.baseEmb) b)
    have hre := congrArg (fun z : k ↦ (P.baseEmb z).re) hbk
    have hbre : (P.baseEmb (b ^ 2)).re = (P.baseEmb b).re ^ 2 := by
      rw [map_pow, sq, Complex.mul_re, hreal]; ring
    rw [hbre, map_neg, Complex.neg_re] at hre
    nlinarith [sq_nonneg (P.baseEmb b).re]
  have hfr : Module.finrank k S.toSubmodule = Module.finrank k P.F := by
    rw [P.finrank_k_F]; omega
  exact Subalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq hfr)

private lemma ramificationIdx_tower_two {k L : Type*} [Field k] [NumberField k]
    [Field L] [NumberField L] [Algebra k L]
    (w : Ideal (𝓞 L)) [w.IsPrime]
    (he_Lk : w.ramificationIdx (𝓞 k) = 1)
    (he_k : (w.under (𝓞 k)).ramificationIdx ℤ = 1) :
    w.ramificationIdx ℤ = 1 := by
  rw [Ideal.ramificationIdx_tower (R := ℤ) (w.under (𝓞 k)) w, he_Lk, he_k, mul_one]

/-- For every prime `w` of `P.E s` above `P.d`, `w.asIdeal.ramificationIdx ℤ = 2` if `rEInt ∈ w`
and `= 1` if `rEInt ∉ w`. -/
theorem ramificationIdx_E_at_d (w : FinPlace (P.E s)) (hw : (P.d : 𝓞 (P.E s)) ∈ w.asIdeal) :
    w.asIdeal.ramificationIdx ℤ = if rEInt P s ∈ w.asIdeal then 2 else 1 := by
  have he_EF : w.asIdeal.ramificationIdx (𝓞 P.F) = 1 := ramificationIdx_E_over_F_eq_one P s w hw
  let wF : Ideal (𝓞 P.F) := w.asIdeal.under (𝓞 P.F)
  let wk : Ideal (𝓞 k) := wF.under (𝓞 k)
  have hdF : (P.d : 𝓞 P.F) ∈ wF := by
    change algebraMap (𝓞 P.F) (𝓞 (P.E s)) (P.d : 𝓞 P.F) ∈ w.asIdeal
    rwa [map_natCast]
  have hdk : (P.d : 𝓞 k) ∈ wk := by
    change algebraMap (𝓞 k) (𝓞 P.F) (P.d : 𝓞 k) ∈ wF
    rwa [map_natCast]
  have hwk_ne : wk ≠ ⊥ := fun h0 ↦
    Nat.cast_ne_zero.2 P.d_prime.ne_zero (by rwa [h0, Submodule.mem_bot] at hdk)
  have he_k : wk.ramificationIdx ℤ = 1 := ramificationIdx_k_eq_one P ⟨wk, inferInstance, hwk_ne⟩ hdk
  have hstep1 : w.asIdeal.ramificationIdx ℤ = wF.ramificationIdx ℤ :=
    ramificationIdx_tower_over_one (F := P.F) (L := P.E s) w.asIdeal he_EF
  have hstep2 : wF.ramificationIdx ℤ = wF.ramificationIdx (𝓞 k) :=
    ramificationIdx_tower_under_one (k := k) (F := P.F) wF he_k
  have hrF_sq : rFInt P ^ 2 = -algebraMap (𝓞 k) (𝓞 P.F) P.δ := Subtype.ext P.rF_sq
  have hstep3 : wF.ramificationIdx (𝓞 k) = if rFInt P ∈ wF then 2 else 1 :=
    ramificationIdx_quad_dichotomy P.finrank_k_F P.d_prime (three_le_d P)
      P.isPrime_span_δ.1 P.isPrime_span_δ.2.1 hrF_sq (adjoin_rF_eq_top P) wF hdF
  have hrF_mem_iff : rFInt P ∈ wF ↔ rEInt P s ∈ w.asIdeal := Ideal.mem_comap
  rw [hstep1, hstep2, hstep3, hrF_mem_iff]

variable [PadicPlace P.d]

lemma norm_phi_rE_le_one (φ : P.E s →+* ℂ) : ‖ιₚ (φ (P.rE s))‖ ≤ 1 :=
  norm_ringOfIntegers_le (ιₚ.comp φ) (rEInt P s)

lemma rEInt_mem_placeOfEmb_iff (φ : P.E s →+* ℂ) :
    rEInt P s ∈ (placeOfEmb (ιₚ.comp φ)).asIdeal ↔ ‖ιₚ (φ (P.rE s))‖ < 1 :=
  mem_placeOfEmb (ιₚ.comp φ) (rEInt P s)

/-- Helper: `IsPrimitiveRoot` powers agree modulo the order. -/
private lemma isPrimitiveRoot_pow_eq_of_modEq {R : Type*} [CommMonoid R] {ζ : R} {n a b : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (h : a ≡ b [MOD n]) : ζ ^ a = ζ ^ b := by
  have hmod : a % n = b % n := h
  rw [← Nat.div_add_mod a n, ← Nat.div_add_mod b n, pow_add, pow_add, pow_mul, pow_mul,
    hζ.pow_eq_one, one_pow, one_pow, one_mul, one_mul, hmod]

/-- **Frobenius congruence for `ramBlockPermG P s` on `RamRow P s`:**
for every ramified mark `r : Row (ramBlock P s) true` and every `y : 𝓞 (P.E s)`,
`‖ιₚ (Φ (ramBlockPermG P s r).val y - (Φ r.val y) ^ P.d)‖ < 1`! -/
theorem norm_phi_ramBlockPermG_sub_pow_lt_one
    (r : Row (ramBlock P s) true) (y : 𝓞 (P.E s)) :
    ‖ιₚ (Φ (ramBlockPermG P s r).val (y : P.E s) - (Φ r.val (y : P.E s)) ^ P.d)‖ < 1 := by
  let g_emb : P.E s →+* ℂ := (cmFieldWord (P.E s) P.d).g (Φ r.val)
  let L := galoisClosureC (P.E s)
  have hP_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
  have hg_frob (z : 𝓞 (P.E s)) : ‖ιₚ (g_emb (z : P.E s) - (Φ r.val (z : P.E s)) ^ P.d)‖ < 1 := by
    let zL : 𝓞 L := ⟨toGaloisClosureC (P.E s) (Φ r.val) (z : P.E s),
      z.2.map (toGaloisClosureC (P.E s) (Φ r.val)).toRingHom.toIntAlgHom⟩
    have h := frobAtGal_pow_spec (p := P.d) L 1 zL
    rw [pow_one, pow_one] at h
    exact h
  have hd_norm : P.d = (Algebra.norm ℤ P.δ).natAbs := Ideal.absNorm_span_singleton P.δ
  have hrow_r : primeBelow (P.placeRow s r.val) (p := P.d) = ramifiedPlaceOfDelta hd_norm :=
    primeBelow_placeRow_eq_ramifiedPlaceOfDelta P s (by simpa [ramBlock] using r.property)
  have hrow_eq_g : ∀ x : k, Φ (ramBlockPermG P s r).val (algebraMap k (P.E s) x) =
      g_emb (algebraMap k (P.E s) x) := by
    intro x
    have h1 : Φ (ramBlockPermG P s r).val (algebraMap k (P.E s) x) =
        (P.placeRow s (ramBlockPermG P s r).val).embedding x :=
      RingHom.congr_fun (P.placeRow_embedding s (ramBlockPermG P s r).val).symm x
    have hrow_ram : P.placeRow s (ramBlockPermG P s r).val = P.placeRow s r.val :=
      placeRow_eq_of_ram P s (by simpa [ramBlock] using (ramBlockPermG P s r).property)
        (by simpa [ramBlock] using r.property)
    rw [h1, hrow_ram]
    have hnot_discr : ¬(P.d : ℤ) ∣ NumberField.discr k :=
      auxPrime_not_dvd_discr_k_of_coprime_q₀ P (parameters_d_sq_eq_one_and_pow_ne_neg_one P).2.2
    let A : ValuationSubring ℂ_[P.d] := (NormedField.valuation (K := ℂ_[P.d])).valuationSubring
    have hA_iff (z : ℂ_[P.d]) : A.valuation z < 1 ↔ ‖z‖ < 1 := by
      have h_eqv := (NormedField.valuation (K := ℂ_[P.d])).isEquiv_valuation_valuationSubring
      rw [← not_le, ← map_one A.valuation, ← h_eqv 1 z, map_one, not_le, NormedField.valuation_apply]
      exact Iff.rfl
    have hA : A.valuation (P.d : ℂ_[P.d]) < 1 := by
      rw [hA_iff, norm_p_eq_inv]; exact inv_lt_one_of_one_lt₀ (mod_cast P.d_prime.one_lt)
    have h_eq_emb : ιₚ.comp (P.placeRow s r.val).embedding =
        ιₚ.comp (g_emb.comp (algebraMap k (P.E s))) := by
      refine ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr hA hnot_discr fun a ↦ ?_
      rw [hA_iff]
      have hf1 : (ramifiedPlaceOfDelta hd_norm).asIdeal.inertiaDeg ℤ = 1 :=
        inertiaDeg_ramifiedPlaceOfDelta hd_norm
      have ha_pow : ‖ιₚ ((P.placeRow s r.val).embedding (a : k) ^ P.d -
          (P.placeRow s r.val).embedding (a : k))‖ < 1 := by
        have hq_eq : (ramifiedPlaceOfDelta hd_norm).q = P.d := by
          rw [(ramifiedPlaceOfDelta hd_norm).q_eq_pow_inertiaDeg
            ((mem_finPlacesAbove_iff P.d_prime).1 (ramifiedPlaceOfDelta_mem_finPlacesAbove hd_norm)),
            hf1, pow_one]
        have hres : a ^ P.d - a ∈ (ramifiedPlaceOfDelta hd_norm).asIdeal := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
          let : Fintype (𝓞 k ⧸ (ramifiedPlaceOfDelta hd_norm).asIdeal) := Fintype.ofFinite _
          have hft : Fintype.card (𝓞 k ⧸ (ramifiedPlaceOfDelta hd_norm).asIdeal) = P.d := by
            rw [← Nat.card_eq_fintype_card]
            change Submodule.cardQuot (ramifiedPlaceOfDelta hd_norm).asIdeal = P.d
            rw [← Ideal.absNorm_apply]; exact hq_eq
          have hpow := FiniteField.pow_card (Ideal.Quotient.mk (ramifiedPlaceOfDelta hd_norm).asIdeal a)
          rwa [hft] at hpow
        have hmem := (mem_placeOfEmb (ιₚ.comp (P.placeRow s r.val).embedding) (a ^ P.d - a)).1 (by
          rwa [← primeBelow_eq_placeOfEmb, hrow_r])
        simpa only [RingHom.comp_apply, map_sub, map_pow] using hmem
      have hg_a := hg_frob (algebraMap (𝓞 k) (𝓞 (P.E s)) a)
      have hphi_a : Φ r.val (algebraMap k (P.E s) (a : k)) = (P.placeRow s r.val).embedding (a : k) :=
        RingHom.congr_fun (P.placeRow_embedding s r.val).symm (a : k)
      change ‖ιₚ (g_emb (algebraMap k (P.E s) (a : k)) - Φ r.val (algebraMap k (P.E s) (a : k)) ^ P.d)‖ < 1 at hg_a
      rw [hphi_a] at hg_a
      have hsplit : (ιₚ.comp (P.placeRow s r.val).embedding) (a : k) -
            (ιₚ.comp (g_emb.comp (algebraMap k (P.E s)))) (a : k) =
          -ιₚ ((P.placeRow s r.val).embedding (a : k) ^ P.d - (P.placeRow s r.val).embedding (a : k)) -
            ιₚ (g_emb (algebraMap k (P.E s) (a : k)) - (P.placeRow s r.val).embedding (a : k) ^ P.d) := by
        simp only [RingHom.comp_apply, map_sub, map_pow]; ring
      rw [hsplit, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_neg]) (by rwa [norm_neg]))
    exact ιₚ.injective (RingHom.congr_fun h_eq_emb x)
  have hzeta_eq_g : Φ (ramBlockPermG P s r).val (P.ζ s) = g_emb (P.ζ s) := by
    have hcop := (P.coprime_q₁_d s).symm
    have h1 : Φ (ramBlockPermG P s r).val (P.ζ s) = Φ r.val (P.ζ s) ^ P.d := by
      have hcoord : (P.placeCoord s (ramBlockPermG P s r).val : ZMod (P.q₁ s)) =
          (P.d : ZMod (P.q₁ s)) * (P.placeCoord s r.val : ZMod (P.q₁ s)) := by
        change (P.placeCoord s (P.partner s P.d 0 (P.partner s P.d 1 r.val)) : ZMod (P.q₁ s)) = _
        simp only [P.placeCoord_partner s hcop, pow_zero, pow_one, neg_mul, one_mul, neg_neg]
      have h1' := P.phi_zeta_eq_zetaC_pow s (ramBlockPermG P s r).val
      have h2' := P.phi_zeta_eq_zetaC_pow s r.val
      rw [h1', h2', ← pow_mul]
      have hprim : IsPrimitiveRoot (P.zetaC s) (P.q₁ s) := P.isPrimitiveRoot_zetaC s
      have hmod : (P.placeCoord s (ramBlockPermG P s r).val : ZMod (P.q₁ s)).val ≡
          (P.placeCoord s r.val : ZMod (P.q₁ s)).val * P.d [MOD P.q₁ s] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hcoord, mul_comm]
      exact isPrimitiveRoot_pow_eq_of_modEq hprim hmod
    have h2 : g_emb (P.ζ s) = Φ r.val (P.ζ s) ^ P.d := by
      have hdiff := hg_frob (zetaInt P s)
      change ‖ιₚ (g_emb (P.ζ s) - Φ r.val (P.ζ s) ^ P.d)‖ < 1 at hdiff
      have hq1_pos : 0 < P.q₁ s := NeZero.pos (P.q₁ s)
      have hq1_g : g_emb (P.ζ s) ^ P.q₁ s = 1 := by
        rw [← map_pow, (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one, map_one]
      have hq1_r : (Φ r.val (P.ζ s) ^ P.d) ^ P.q₁ s = 1 := by
        rw [pow_right_comm, ← map_pow, (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one, map_one, one_pow]
      have hne0 : Φ r.val (P.ζ s) ^ P.d ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow hq1_pos.ne'] at hq1_r; exact zero_ne_one hq1_r
      by_contra hne
      have hratio_pow : (g_emb (P.ζ s) * (Φ r.val (P.ζ s) ^ P.d)⁻¹) ^ P.q₁ s = 1 := by
        rw [mul_pow, inv_pow, hq1_g, hq1_r, inv_one, mul_one]
      have hratio_ne1 : g_emb (P.ζ s) * (Φ r.val (P.ζ s) ^ P.d)⁻¹ ≠ 1 := fun h ↦
        hne (eq_of_mul_inv_eq_one h)
      have hprim_q1 := P.isPrimitiveRoot_zetaC s
      obtain ⟨a, ha_lt, ha_eq⟩ : ∃ a < P.q₁ s, g_emb (P.ζ s) * (Φ r.val (P.ζ s) ^ P.d)⁻¹ = P.zetaC s ^ a := by
        have hmem_fin : g_emb (P.ζ s) * (Φ r.val (P.ζ s) ^ P.d)⁻¹ ∈
            (Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i) := by
          have hcard : ((Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i)).card = P.q₁ s := by
            rw [Finset.card_image_of_injOn, Finset.card_range]
            intro i hi j hj hij
            exact hprim_q1.injOn_pow hi hj hij
          have hpoly_ne : (Polynomial.X ^ P.q₁ s - Polynomial.C (1 : ℂ) : Polynomial ℂ) ≠ 0 :=
            Polynomial.X_pow_sub_C_ne_zero hq1_pos (1 : ℂ)
          have hsub : ((Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i)).val ⊆
              (Polynomial.X ^ P.q₁ s - Polynomial.C (1 : ℂ) : Polynomial ℂ).roots := by
            intro x hx
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (show x ∈ (Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i) from hx)
            rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot]
            simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
            rw [pow_right_comm, hprim_q1.pow_eq_one, one_pow, sub_self]
          have hle_deg : (Polynomial.X ^ P.q₁ s - Polynomial.C (1 : ℂ) : Polynomial ℂ).roots.card ≤
              ((Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i)).val.card := by
            change _ ≤ ((Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i)).card
            rw [hcard]
            exact (Polynomial.card_roots' _).trans (by rw [Polynomial.natDegree_X_pow_sub_C])
          have heq_mset : ((Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i)).val =
              (Polynomial.X ^ P.q₁ s - Polynomial.C (1 : ℂ) : Polynomial ℂ).roots :=
            Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (Finset.nodup _)).2 hsub) hle_deg
          change _ ∈ ((Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i)).val
          rw [heq_mset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot]
          simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
            hratio_pow, sub_self]
        obtain ⟨a, ha_range, ha⟩ := Finset.mem_image.1 hmem_fin
        exact ⟨a, Finset.mem_range.1 ha_range, ha.symm⟩
      have ha_pos : 0 < a := by
        by_contra h0; have : a = 0 := by omega
        subst this; rw [pow_zero] at ha_eq; exact hratio_ne1 ha_eq
      have hq1_gt1 : 1 < P.q₁ s := by
        have hdvd : 18480 ∣ P.q₁ s := P.dvd_18480.mul_right _
        have := Nat.le_of_dvd hq1_pos hdvd; omega
      have hprod : ∏ j ∈ Finset.range (P.q₁ s - 1), (1 - P.zetaC s ^ (j + 1)) = (P.q₁ s : ℂ) := by
        obtain ⟨n, hn⟩ : ∃ n, P.q₁ s = n + 1 := ⟨P.q₁ s - 1, by omega⟩
        have hpr : IsPrimitiveRoot (P.zetaC s) (n + 1) := by rwa [← hn]
        have h1 := hpr.prod_one_sub_pow_eq_order
        rw [hn, Nat.add_sub_cancel]
        exact_mod_cast h1
      have hmem_range : a - 1 ∈ Finset.range (P.q₁ s - 1) := Finset.mem_range.2 (by omega)
      have hfac : (1 - P.zetaC s ^ a) *
          (∏ j ∈ (Finset.range (P.q₁ s - 1)).erase (a - 1), (1 - P.zetaC s ^ (j + 1))) = (P.q₁ s : ℂ) := by
        have h1 := Finset.mul_prod_erase (Finset.range (P.q₁ s - 1))
          (fun j ↦ 1 - P.zetaC s ^ (j + 1)) hmem_range
        rw [show a - 1 + 1 = a by omega] at h1
        exact h1.trans hprod
      have hζ_int : IsIntegral ℤ (P.zetaC s) :=
        IsIntegral.of_pow hq1_pos (hprim_q1.pow_eq_one ▸ isIntegral_one)
      have hr_inv_int : IsIntegral ℤ ((Φ r.val (P.ζ s) ^ P.d)⁻¹) := by
        have h1 : (Φ r.val (P.ζ s) ^ P.d)⁻¹ = (Φ r.val (P.ζ s) ^ P.d) ^ (P.q₁ s - 1) := by
          apply mul_left_cancel₀ hne0
          rw [mul_inv_cancel₀ hne0, ← pow_succ', Nat.sub_add_cancel hq1_pos, hq1_r]
        rw [h1]
        exact (((zetaInt P s).2.map (Φ r.val).toIntAlgHom).pow P.d).pow _
      let c : ℂ := -(Φ r.val (P.ζ s) ^ P.d)⁻¹ *
          ∏ j ∈ (Finset.range (P.q₁ s - 1)).erase (a - 1), (1 - P.zetaC s ^ (j + 1))
      have hc_eq : (g_emb (P.ζ s) - Φ r.val (P.ζ s) ^ P.d) * c = (P.q₁ s : ℂ) := by
        dsimp only [c]
        calc (g_emb (P.ζ s) - Φ r.val (P.ζ s) ^ P.d) * (-(Φ r.val (P.ζ s) ^ P.d)⁻¹ *
              ∏ j ∈ (Finset.range (P.q₁ s - 1)).erase (a - 1), (1 - P.zetaC s ^ (j + 1)))
            = (1 - g_emb (P.ζ s) * (Φ r.val (P.ζ s) ^ P.d)⁻¹) *
              ∏ j ∈ (Finset.range (P.q₁ s - 1)).erase (a - 1), (1 - P.zetaC s ^ (j + 1)) := by
                field_simp [hne0]; ring
          _ = (1 - P.zetaC s ^ a) *
              ∏ j ∈ (Finset.range (P.q₁ s - 1)).erase (a - 1), (1 - P.zetaC s ^ (j + 1)) := by rw [ha_eq]
          _ = (P.q₁ s : ℂ) := hfac
      have hc_int : IsIntegral ℤ c :=
        hr_inv_int.neg.mul (IsIntegral.prod _ fun j _ ↦ isIntegral_one.sub (hζ_int.pow _))
      have hnorm_q1 : ‖(P.q₁ s : ℂ_[P.d])‖ = 1 := (P.coprime_q₁_d s).symm.norm_natCast_eq_one ℂ_[P.d]
      have hnorm_c : ‖ιₚ c‖ ≤ 1 := norm_le_one_of_isIntegral ιₚ hc_int
      have hlt1 : ‖(P.q₁ s : ℂ_[P.d])‖ < 1 := by
        rw [show (P.q₁ s : ℂ_[P.d]) = ιₚ (P.q₁ s : ℂ) by simp, ← hc_eq, map_mul, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hnorm_c).trans_lt hdiff
      linarith
    exact h1.trans h2.symm
  have hrE_sq_eq : Φ (ramBlockPermG P s r).val (P.rE s) ^ 2 = g_emb (P.rE s) ^ 2 := by
    have hsq : P.rE s ^ 2 = -algebraMap k (P.E s) (P.δ : k) := by
      rw [Parameters.rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]
    calc Φ (ramBlockPermG P s r).val (P.rE s) ^ 2
        = Φ (ramBlockPermG P s r).val (P.rE s ^ 2) := (map_pow _ _ 2).symm
      _ = Φ (ramBlockPermG P s r).val (-algebraMap k (P.E s) (P.δ : k)) := by rw [hsq]
      _ = g_emb (-algebraMap k (P.E s) (P.δ : k)) := by rw [map_neg, map_neg, hrow_eq_g]
      _ = g_emb (P.rE s ^ 2) := by rw [hsq]
      _ = g_emb (P.rE s) ^ 2 := map_pow _ _ 2
  have hgen_E : Algebra.adjoin k ({P.rE s, P.ζ s} : Set (P.E s)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x ∈ Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) := by
      rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top (P.isPrimitiveRoot_zeta (s := s))]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ rfl; exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
    · intro a
      have ha : a ∈ Algebra.adjoin k ({P.rF} : Set P.F) := by rw [adjoin_rF_eq_top P]; trivial
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
      · rintro _ rfl; exact Algebra.subset_adjoin (Set.mem_insert _ _)
      · intro c; rw [← IsScalarTower.algebraMap_apply k P.F (P.E s)]; exact Subalgebra.algebraMap_mem _ c
      · intro _ _ _ _ h1 h2; rw [map_add]; exact Subalgebra.add_mem _ h1 h2
      · intro _ _ _ _ h1 h2; rw [map_mul]; exact Subalgebra.mul_mem _ h1 h2
    · intro _ _ _ _ h1 h2; exact Subalgebra.add_mem _ h1 h2
    · intro _ _ _ _ h1 h2; exact Subalgebra.mul_mem _ h1 h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hrE_sq_eq with heq_rE | hneg_rE
  · have hhom : Φ (ramBlockPermG P s r).val = g_emb := by
      have hset : ∀ x ∈ Algebra.adjoin k ({P.rE s, P.ζ s} : Set (P.E s)),
          Φ (ramBlockPermG P s r).val x = g_emb x := fun x hx ↦ by
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
        · rintro _ (rfl | rfl)
          · exact heq_rE
          · exact hzeta_eq_g
        · intro c; exact hrow_eq_g c
        · intro _ _ _ _ h1 h2; simp [h1, h2]
        · intro _ _ _ _ h1 h2; simp [h1, h2]
      exact RingHom.ext fun x ↦ hset x (hgen_E.symm ▸ trivial)
    rw [hhom]
    exact hg_frob y
  · let y1 : ℂ := Φ (ramBlockPermG P s r).val (y : P.E s)
    let y2 : ℂ := g_emb (y : P.E s)
    have hy12_lt : ‖ιₚ (y1 - y2)‖ < 1 := by
      let Kζ : IntermediateField k (P.E s) := IntermediateField.adjoin k ({P.ζ s} : Set (P.E s))
      have hKζ_eq : ∀ z ∈ Kζ, Φ (ramBlockPermG P s r).val z = g_emb z := by
        intro z hz
        have hζ_int : IsIntegral k (P.ζ s) :=
          IsIntegral.of_pow (NeZero.pos (P.q₁ s)) ((P.isPrimitiveRoot_zeta (s := s)).pow_eq_one ▸ isIntegral_one)
        have hz' : z ∈ Algebra.adjoin k ({P.ζ s} : Set (P.E s)) := by
          have h1 : z ∈ Kζ.toSubalgebra := hz
          rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic] at h1
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz'
        · rintro _ rfl; exact hzeta_eq_g
        · intro c; exact hrow_eq_g c
        · intro _ _ _ _ h1 h2; simp [h1, h2]
        · intro _ _ _ _ h1 h2; simp [h1, h2]
      have hspan : ∀ z : P.E s, ∃ a b : Kζ, z = (a : P.E s) + (b : P.E s) * P.rE s := by
        intro z
        have hz : z ∈ Algebra.adjoin k ({P.rE s, P.ζ s} : Set (P.E s)) := hgen_E.symm ▸ trivial
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
        · rintro _ (rfl | rfl)
          · exact ⟨0, 1, by simp⟩
          · exact ⟨⟨P.ζ s, IntermediateField.mem_adjoin_simple_self k (P.ζ s)⟩, 0, by simp⟩
        · intro c; exact ⟨⟨algebraMap k (P.E s) c, Kζ.algebraMap_mem c⟩, 0, by simp⟩
        · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
        · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          have hsq : P.rE s ^ 2 = -algebraMap k (P.E s) (P.δ : k) := by
            rw [Parameters.rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]
          refine ⟨a₁ * a₂ - b₁ * b₂ * ⟨algebraMap k (P.E s) (P.δ : k), Kζ.algebraMap_mem _⟩,
            a₁ * b₂ + b₁ * a₂, ?_⟩
          push_cast
          linear_combination (b₁ : P.E s) * (b₂ : P.E s) * hsq
      obtain ⟨a, b, hy_eq⟩ := hspan (y : P.E s)
      have hy1_eq : y1 = g_emb (a : P.E s) + g_emb (b : P.E s) * (-g_emb (P.rE s)) := by
        dsimp only [y1]; rw [hy_eq, map_add, map_mul, hKζ_eq a a.2, hKζ_eq b b.2, hneg_rE]
      have hy2_eq : y2 = g_emb (a : P.E s) + g_emb (b : P.E s) * g_emb (P.rE s) := by
        dsimp only [y2]; rw [hy_eq, map_add, map_mul]
      have hdiff_eq : y1 - y2 = -(2 * g_emb (b : P.E s) * g_emb (P.rE s)) := by
        rw [hy1_eq, hy2_eq]; ring
      have hb_int_norm : ‖ιₚ (g_emb (b : P.E s))‖ ≤ 1 := by
        by_contra hgt1
        push Not at hgt1
        let : NumberField Kζ := NumberField.of_tower (K := k) (L := P.E s) Kζ
        let embK : Kζ →+* ℂ := g_emb.comp Kζ.val.toRingHom
        let wK : FinPlace Kζ := placeOfEmb (ιₚ.comp embK)
        have hdK : (P.d : 𝓞 Kζ) ∈ wK.asIdeal := natCast_mem_placeOfEmb _
        have heK_k : wK.asIdeal.ramificationIdx (𝓞 k) = 1 := by
          have hnot_q1 : (P.q₁ s : 𝓞 Kζ) ∉ wK.asIdeal := by
            intro hmem
            have hcop : (P.q₁ s).Coprime P.d := P.coprime_q₁_d s
            have hab := Nat.gcd_eq_gcd_ab (P.q₁ s) P.d
            rw [hcop.gcd_eq_one] at hab
            have h1 : (1 : 𝓞 Kζ) = (P.q₁ s : 𝓞 Kζ) * (Nat.gcdA (P.q₁ s) P.d : 𝓞 Kζ) +
                (P.d : 𝓞 Kζ) * (Nat.gcdB (P.q₁ s) P.d : 𝓞 Kζ) := by
              exact_mod_cast hab
            exact wK.isPrime.one_notMem (by
              rw [h1]; exact wK.asIdeal.add_mem (wK.asIdeal.mul_mem_right _ hmem) (wK.asIdeal.mul_mem_right _ hdK))
          have hζ_mem : P.ζ s ∈ Kζ := IntermediateField.mem_adjoin_simple_self k (P.ζ s)
          let ζK : 𝓞 Kζ := ⟨⟨P.ζ s, hζ_mem⟩, IsIntegral.of_pow (NeZero.pos (P.q₁ s)) (by
            have h1 : (⟨P.ζ s, hζ_mem⟩ : Kζ) ^ P.q₁ s = 1 :=
              Subtype.ext (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one
            rw [h1]; exact isIntegral_one)⟩
          have hζK_pow : ζK ^ P.q₁ s = 1 := Subtype.ext (Subtype.ext (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one)
          have hgen_Kζ : Algebra.adjoin k ({(⟨P.ζ s, hζ_mem⟩ : Kζ)} : Set Kζ) = ⊤ := by
            refine Subalgebra.map_injective (f := Kζ.val) Kζ.val.injective ?_
            rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.map_top, IntermediateField.range_val]
            have hζ_int : IsIntegral k (P.ζ s) :=
              IsIntegral.of_pow (NeZero.pos (P.q₁ s)) ((P.isPrimitiveRoot_zeta (s := s)).pow_eq_one ▸ isIntegral_one)
            exact (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic).symm
          have hdiff := mem_differentIdeal_of_pow_eq_one k Kζ ζK hζK_pow hgen_Kζ
          have hunram : Algebra.IsUnramifiedAt (𝓞 k) wK.asIdeal :=
            not_dvd_differentIdeal_iff.1 fun h ↦ hnot_q1 (Ideal.dvd_iff_le.1 h hdiff)
          exact Ideal.ramificationIdx_eq_one wK.asIdeal (𝓞 k)
        have heK_Z : wK.asIdeal.ramificationIdx ℤ = 1 := by
          let wk : Ideal (𝓞 k) := wK.asIdeal.under (𝓞 k)
          have hdk : (P.d : 𝓞 k) ∈ wk := by
            change algebraMap (𝓞 k) (𝓞 Kζ) (P.d : 𝓞 k) ∈ wK.asIdeal; rwa [map_natCast]
          have hwk_ne : wk ≠ ⊥ := fun h0 ↦
            Nat.cast_ne_zero.2 P.d_prime.ne_zero (by rwa [h0, Submodule.mem_bot] at hdk)
          have hek : wk.ramificationIdx ℤ = 1 := ramificationIdx_k_eq_one P ⟨wk, inferInstance, hwk_ne⟩ hdk
          exact ramificationIdx_tower_two (k := k) (L := Kζ) wK.asIdeal heK_k hek
        have hb_ne : b ≠ 0 := by rintro rfl; simp only [ZeroMemClass.coe_zero, map_zero, norm_zero] at hgt1; linarith
        have hb_ge_d : (P.d : ℝ) ≤ ‖ιₚ (g_emb (b : P.E s))‖ := by
          have heq_val := isEquiv_placeOfEmb (ιₚ.comp embK)
          have hbinv_lt : ‖ιₚ (embK b⁻¹)‖ < 1 := by
            rw [map_inv₀, map_inv₀, norm_inv]
            exact inv_lt_one_of_one_lt₀ hgt1
          have hv_binv_lt : wK.valuation Kζ b⁻¹ < 1 := by
            rw [← map_one (wK.valuation Kζ)]
            exact (heq_val.lt_iff_lt).1 (by
              change (⟨‖ιₚ (embK b⁻¹)‖, norm_nonneg _⟩ : NNReal) < ⟨‖ιₚ (embK 1)‖, norm_nonneg _⟩
              exact_mod_cast (by simpa using hbinv_lt : ‖ιₚ (embK b⁻¹)‖ < ‖ιₚ (embK 1)‖))
          have hv_binv_ne : wK.valuation Kζ b⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).2 (inv_ne_zero hb_ne)
          obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.1 hv_binv_ne
          have hm_neg : Multiplicative.toAdd m < 0 := by
            have hlt : WithZero.exp (Multiplicative.toAdd m) < WithZero.exp (0 : ℤ) := by
              simpa [WithZero.exp] using hm.trans_lt hv_binv_lt
            exact (WithZero.exp_lt_exp).1 hlt
          have hm_le : Multiplicative.toAdd m ≤ -1 := by omega
          have hv_d : wK.valuation Kζ (P.d : Kζ) = WithZero.exp (-1 : ℤ) := by
            change wK.valuation Kζ (algebraMap (𝓞 Kζ) Kζ (P.d : 𝓞 Kζ)) = _
            rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
            have hle1 : wK.intValuation (P.d : 𝓞 Kζ) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
              rw [IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem, pow_one]; exact hdK
            have hnot2 : ¬wK.intValuation (P.d : 𝓞 Kζ) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
              rw [IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem]
              intro hmem2
              have hmult := ramificationIdx_eq_multiplicity_natCast hdK
              have hfin : FiniteMultiplicity wK.asIdeal (Ideal.span {(P.d : 𝓞 Kζ)}) :=
                FiniteMultiplicity.of_not_isUnit
                  (fun h ↦ wK.isPrime.ne_top (Ideal.isUnit_iff.1 h))
                  (Ideal.span_singleton_eq_bot.not.2 (Nat.cast_ne_zero.2 P.d_prime.ne_zero))
              have hge2 : 2 ≤ multiplicity wK.asIdeal (Ideal.span {(P.d : 𝓞 Kζ)}) :=
                hfin.le_multiplicity_of_pow_dvd (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hmem2))
              omega
            have hne0 : wK.intValuation (P.d : 𝓞 Kζ) ≠ 0 :=
              IsDedekindDomain.HeightOneSpectrum.intValuation_ne_zero wK (P.d : 𝓞 Kζ) (Nat.cast_ne_zero.2 P.d_prime.ne_zero)
            obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.1 hne0
            have hn_eq : wK.intValuation (P.d : 𝓞 Kζ) = WithZero.exp (Multiplicative.toAdd n) := by
              simpa [WithZero.exp] using hn.symm
            have hn1 : Multiplicative.toAdd n ≤ -1 := by
              rw [hn_eq] at hle1; exact (WithZero.exp_le_exp).1 (by simpa using hle1)
            have hn2 : ¬Multiplicative.toAdd n ≤ -2 := by
              rw [hn_eq] at hnot2; exact mt (WithZero.exp_le_exp).2 (by simpa using hnot2)
            have hneq : Multiplicative.toAdd n = -1 := by omega
            rw [hn_eq, hneq]
          have hv_le : wK.valuation Kζ b⁻¹ ≤ wK.valuation Kζ (P.d : Kζ) := by
            rw [← hm, hv_d]; exact (WithZero.exp_le_exp).2 hm_le
          have hnorm_le : ‖ιₚ (embK b⁻¹)‖ ≤ ‖(P.d : ℂ_[P.d])‖ := by
            have h := (heq_val.le_iff_le).2 hv_le
            change (⟨‖ιₚ (embK b⁻¹)‖, norm_nonneg _⟩ : NNReal) ≤ ⟨‖ιₚ (embK (P.d : Kζ))‖, norm_nonneg _⟩ at h
            have h' : ‖ιₚ (embK b⁻¹)‖ ≤ ‖ιₚ (embK (P.d : Kζ))‖ := h
            simpa only [map_natCast] using h'
          rw [map_inv₀, map_inv₀, norm_inv, norm_p_eq_inv] at hnorm_le
          have hpos_b : 0 < ‖ιₚ (g_emb (b : P.E s))‖ := by linarith
          exact (inv_le_inv₀ hpos_b hP_pos).1 hnorm_le
        have hy12_le1 : ‖ιₚ (y1 - y2)‖ ≤ 1 := by
          rw [map_sub, sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
            (norm_ringOfIntegers_le (ιₚ.comp (Φ (ramBlockPermG P s r).val)) y)
            (by rw [norm_neg]; exact norm_ringOfIntegers_le (ιₚ.comp g_emb) y))
        have h2_norm : ‖(2 : ℂ_[P.d])‖ = 1 :=
          ((Nat.coprime_primes P.d_prime Nat.prime_two).2 (by have := three_le_d P; omega)).norm_natCast_eq_one ℂ_[P.d]
        have hrE_norm : ‖ιₚ (g_emb (P.rE s))‖ = (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have h1 : ‖ιₚ (g_emb (P.rE s))‖ ^ 2 = (P.d : ℝ)⁻¹ := by
            rw [← norm_pow, ← map_pow, ← hrE_sq_eq, map_pow, norm_pow,
              norm_rE_eq_rpow_of_ram P s (by simpa [ramBlock] using (ramBlockPermG P s r).property),
              ← Real.rpow_mul_natCast hP_pos.le]
            norm_num; exact Real.rpow_neg_one _
          have h2 : ((P.d : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (P.d : ℝ)⁻¹ := by
            rw [← Real.rpow_mul_natCast hP_pos.le]; norm_num; exact Real.rpow_neg_one _
          exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hP_pos.le _) two_ne_zero).1 (h1.trans h2.symm)
        have hge : (P.d : ℝ) * (P.d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖ιₚ (y1 - y2)‖ := by
          rw [hdiff_eq, map_neg, norm_neg, map_mul, map_mul, map_ofNat, norm_mul, norm_mul,
            h2_norm, one_mul, hrE_norm]
          exact mul_le_mul_of_nonneg_right hb_ge_d (Real.rpow_nonneg hP_pos.le _)
        have hgt1' : (1 : ℝ) < (P.d : ℝ) * (P.d : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have h1 : (P.d : ℝ) * (P.d : ℝ) ^ (-(1 / 2 : ℝ)) = (P.d : ℝ) ^ (1 / 2 : ℝ) := by
            conv_lhs => enter [1]; rw [← Real.rpow_one (P.d : ℝ)]
            rw [← Real.rpow_add hP_pos]; norm_num
          rw [h1]
          exact Real.one_lt_rpow (mod_cast P.d_prime.one_lt) (by norm_num)
        linarith
      rw [hdiff_eq, map_neg, norm_neg, map_mul, map_mul, map_ofNat, norm_mul, norm_mul]
      have h2_le : ‖(2 : ℂ_[P.d])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℂ_[P.d] 2
      have hrE_lt : ‖ιₚ (g_emb (P.rE s))‖ < 1 :=
        (cmFieldWord_g_preserves_ram P s (Φ r.val)).2 (by simpa [ramBlock] using r.property)
      calc ‖(2 : ℂ_[P.d])‖ * ‖ιₚ (g_emb (b : P.E s))‖ * ‖ιₚ (g_emb (P.rE s))‖
          ≤ 1 * 1 * ‖ιₚ (g_emb (P.rE s))‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul h2_le hb_int_norm (norm_nonneg _) zero_le_one) (norm_nonneg _)
        _ < 1 := by simpa using hrE_lt
    have hsplit : ιₚ (Φ (ramBlockPermG P s r).val (y : P.E s) - (Φ r.val (y : P.E s)) ^ P.d) =
        ιₚ (y1 - y2) + ιₚ (g_emb (y : P.E s) - (Φ r.val (y : P.E s)) ^ P.d) := by
      simp only [y1, y2, map_sub, map_pow]; ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hy12_lt (hg_frob y))

/-- `ramBlockPermG P s` preserves the finite place `placeOfEmb (ιₚ ∘ Φ ·)` on `RamRow P s`. -/
theorem placeOfEmb_ramBlockPermG (r : Row (ramBlock P s) true) :
    placeOfEmb (ιₚ.comp (Φ (ramBlockPermG P s r).val)) = placeOfEmb (ιₚ.comp (Φ r.val)) := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext y
  rw [mem_placeOfEmb, mem_placeOfEmb]
  have hspec := norm_phi_ramBlockPermG_sub_pow_lt_one P s r y
  have hpow_iff : ‖ιₚ (Φ r.val (y : P.E s) ^ P.d)‖ < 1 ↔ ‖ιₚ (Φ r.val (y : P.E s))‖ < 1 := by
    rw [map_pow, norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg _) P.d_prime.ne_zero
  change ‖ιₚ (Φ (ramBlockPermG P s r).val (y : P.E s))‖ < 1 ↔ ‖ιₚ (Φ r.val (y : P.E s))‖ < 1
  rw [← hpow_iff]
  constructor
  · intro hlt
    have hsplit : ιₚ (Φ r.val (y : P.E s) ^ P.d) =
        ιₚ (Φ (ramBlockPermG P s r).val (y : P.E s)) -
          ιₚ (Φ (ramBlockPermG P s r).val (y : P.E s) - Φ r.val (y : P.E s) ^ P.d) := by
      rw [← map_sub]; ring_nf
    rw [hsplit, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt (by rwa [norm_neg]))
  · intro hlt
    have hsplit : ιₚ (Φ (ramBlockPermG P s r).val (y : P.E s)) =
        ιₚ (Φ (ramBlockPermG P s r).val (y : P.E s) - Φ r.val (y : P.E s) ^ P.d) +
          ιₚ (Φ r.val (y : P.E s) ^ P.d) := by
      rw [← map_add]; ring_nf
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hspec hlt)

/-- Auxiliary-prime formal-group orbit height on `P.E s` at `p = P.d`:
`2 * |RamRow P s| + ∑_{y ∈ unramWord.Mark} unramWord.predExp y`. -/
def auxOrbitHeight : ℕ :=
  2 * Fintype.card (Row (ramBlock P s) true) +
    ∑ y : (unramWord P s).Mark, (unramWord P s).predExp y

/-- Helper: `(cmFieldWord (P.E s) P.d).g^[n]` preserves `placeOfEmb` and acts as `x ↦ x^(P.d^n)` mod `𝔪`. -/
lemma cmFieldWord_g_iter_place_and_congr (n : ℕ) (σ : P.E s →+* ℂ) :
    placeOfEmb (ιₚ.comp ((cmFieldWord (P.E s) P.d).g^[n] σ)) = placeOfEmb (ιₚ.comp σ) ∧
    ∀ y : 𝓞 (P.E s), ‖ιₚ (((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s) - (σ (y : P.E s)) ^ P.d ^ n)‖ < 1 := by
  let L := galoisClosureC (P.E s)
  have hcongr (y : 𝓞 (P.E s)) :
      ‖ιₚ (((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s) - (σ (y : P.E s)) ^ P.d ^ n)‖ < 1 := by
    let zL : 𝓞 L := ⟨toGaloisClosureC (P.E s) σ (y : P.E s),
      y.2.map (toGaloisClosureC (P.E s) σ).toRingHom.toIntAlgHom⟩
    have hiter : ((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s) = ((frobAtGal (p := P.d) L ^ n) (zL : L) : ℂ) := by
      induction n with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        have h1 : (cmFieldWord (P.E s) P.d).g ((cmFieldWord (P.E s) P.d).g^[m] σ) (y : P.E s) =
            ((frobAtGal (p := P.d) L) (toGaloisClosureC (P.E s) ((cmFieldWord (P.E s) P.d).g^[m] σ) (y : P.E s)) : ℂ) := rfl
        rw [h1]
        have h2L : toGaloisClosureC (P.E s) ((cmFieldWord (P.E s) P.d).g^[m] σ) (y : P.E s) =
            (frobAtGal (p := P.d) L ^ m) (zL : L) := Subtype.ext ih
        rw [h2L, pow_succ']
        rfl
    have h := frobAtGal_pow_spec (p := P.d) L n zL
    rwa [← hiter] at h
  refine ⟨?_, hcongr⟩
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext y
  rw [mem_placeOfEmb, mem_placeOfEmb]
  change ‖ιₚ (((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s))‖ < 1 ↔ ‖ιₚ (σ (y : P.E s))‖ < 1
  have hpow : ‖ιₚ (σ (y : P.E s) ^ P.d ^ n)‖ < 1 ↔ ‖ιₚ (σ (y : P.E s))‖ < 1 := by
    rw [map_pow, norm_pow]
    exact pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero n P.d_prime.ne_zero)
  rw [← hpow]
  constructor
  · intro hlt
    have hsplit : ιₚ (σ (y : P.E s) ^ P.d ^ n) =
        ιₚ (((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s)) -
          ιₚ (((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s) - σ (y : P.E s) ^ P.d ^ n) := by
      rw [← map_sub]; ring_nf
    rw [hsplit, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt (by rw [norm_neg]; exact hcongr y))
  · intro hlt
    have hsplit : ιₚ (((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s)) =
        ιₚ (((cmFieldWord (P.E s) P.d).g^[n] σ) (y : P.E s) - σ (y : P.E s) ^ P.d ^ n) +
          ιₚ (σ (y : P.E s) ^ P.d ^ n) := by
      rw [← map_add]; ring_nf
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hcongr y) hlt)

/-- Cardinality of the complex embedding fibre above ANY finite place `w ∈ finPlacesAbove (P.E s) P.d`
equals `w.localDeg = e_w * f_w`. -/
lemma card_complexEmb_fibre_eq_localDeg (w : FinPlace (P.E s))
    (hw : w ∈ finPlacesAbove (P.E s) P.d) :
    #(Finset.univ.filter fun σ : P.E s →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w) = w.localDeg := by
  let toP : (P.E s →+* ℂ) → (P.E s →ₐ[ℚ] PadicAlgCl P.d) := fun σ ↦
    (padicEmbOfPlace (galoisClosureC (P.E s))).comp (toGaloisClosureC (P.E s) σ)
  have htoP_bij : Function.Bijective toP := by
    have hinj : Function.Injective toP := fun σ₁ σ₂ h ↦ by
      ext y; apply ιₚ.injective
      have hy := congrArg (fun f : P.E s →ₐ[ℚ] PadicAlgCl P.d ↦ algebraMap (PadicAlgCl P.d) ℂ_[P.d] (f y)) h
      simp only [toP, AlgHom.comp_apply, algebraMap_padicEmbOfPlace] at hy
      exact hy
    exact (Fintype.bijective_iff_injective_and_card toP).2
      ⟨hinj, by rw [NumberField.Embeddings.card (P.E s) ℂ, AlgHom.card ℚ (P.E s) (PadicAlgCl P.d)]⟩
  have hpl_eq (σ : P.E s →+* ℂ) : placeOfEmb (toP σ).toRingHom = placeOfEmb (ιₚ.comp σ) := by
    apply IsDedekindDomain.HeightOneSpectrum.ext; ext y
    rw [mem_placeOfEmb, mem_placeOfEmb]
    change ‖toP σ (y : P.E s)‖ < 1 ↔ ‖ιₚ (σ (y : P.E s))‖ < 1
    rw [← norm_algebraMap' ℂ_[P.d] (toP σ (y : P.E s))]; simp [toP, algebraMap_padicEmbOfPlace]; rfl
  let eqP : (P.E s →+* ℂ) ≃ (P.E s →ₐ[ℚ] PadicAlgCl P.d) := Equiv.ofBijective toP htoP_bij
  rw [← card_filter_placeOfEmb_eq_localDeg (P.E s) hw]
  refine Finset.card_bij (fun σ _ ↦ eqP σ) (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ eqP.injective h)
    (fun τ hτ ↦ ⟨eqP.symm τ, ?_, eqP.apply_symm_apply τ⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    change placeOfEmb (toP σ).toRingHom = w; rw [hpl_eq, hσ]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [← hpl_eq]; change placeOfEmb (eqP (eqP.symm τ)).toRingHom = w
    rw [eqP.apply_symm_apply, hτ]

/-- On every unramified complex embedding `σ : P.E s →+* ℂ` (`¬‖ιₚ (σ (P.rE s))‖ < 1`), the
Frobenius orbit of `σ` under `(cmFieldWord (P.E s) P.d).g` equals the entire place fibre of
`w := placeOfEmb (ιₚ ∘ σ)` and has size `w.asIdeal.inertiaDeg ℤ`. -/
lemma unram_cmFieldWord_g_orbit_eq_placeFibre (σ_w : P.E s →+* ℂ)
    (hunram : ¬‖ιₚ (σ_w (P.rE s))‖ < 1) :
    let w := placeOfEmb (ιₚ.comp σ_w)
    Function.minimalPeriod (cmFieldWord (P.E s) P.d).g σ_w = w.asIdeal.inertiaDeg ℤ ∧
    (Finset.range (w.asIdeal.inertiaDeg ℤ)).image (fun k ↦ (cmFieldWord (P.E s) P.d).g^[k] σ_w) =
      Finset.univ.filter fun σ : P.E s →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w := by
  set w := placeOfEmb (ιₚ.comp σ_w)
  have hw : (P.d : 𝓞 (P.E s)) ∈ w.asIdeal := natCast_mem_placeOfEmb _
  have hw_mem : w ∈ finPlacesAbove (P.E s) P.d := (mem_finPlacesAbove_iff P.d_prime).2 hw
  have hrE_not : rEInt P s ∉ w.asIdeal := mt (rEInt_mem_placeOfEmb_iff P s σ_w).1 hunram
  have he1 : w.asIdeal.ramificationIdx ℤ = 1 := by
    rw [ramificationIdx_E_at_d P s w hw, ite_eq_right hrE_not]
  have hfib_card : #(Finset.univ.filter fun σ : P.E s →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w) =
      w.asIdeal.inertiaDeg ℤ := by
    rw [card_complexEmb_fibre_eq_localDeg P s w hw_mem, FinPlace.localDeg, he1, one_mul]
  set f_w : ℕ := w.asIdeal.inertiaDeg ℤ
  -- Residue field embedding `𝓞 (P.E s) ⧸ w.asIdeal →+* ResidueField (valRingCp P.d)`.
  let toRes : 𝓞 (P.E s) →+* IsLocalRing.ResidueField (valRingCp P.d) :=
    (IsLocalRing.residue (valRingCp P.d)).comp
      { toFun := fun a ↦ ⟨ιₚ (σ_w (a : P.E s)), norm_ringOfIntegers_le (ιₚ.comp σ_w) a⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b ↦ Subtype.ext (by simp) }
  have hker : w.asIdeal ≤ RingHom.ker toRes := fun a ha ↦ by
    rw [RingHom.mem_ker]
    change IsLocalRing.residue (valRingCp P.d) ⟨ιₚ (σ_w (a : P.E s)), _⟩ = 0
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnit_integer_iff_norm_eq_one]
    exact ((mem_placeOfEmb (ιₚ.comp σ_w) a).1 ha).ne
  let resEmb : (𝓞 (P.E s) ⧸ w.asIdeal) →+* IsLocalRing.ResidueField (valRingCp P.d) :=
    Ideal.Quotient.lift w.asIdeal toRes hker
  have hresEmb_inj : Function.Injective resEmb := resEmb.injective
  have h_orb_card : Function.minimalPeriod (cmFieldWord (P.E s) P.d).g σ_w = f_w := by
    have h_le : Function.minimalPeriod (cmFieldWord (P.E s) P.d).g σ_w ≤ f_w := by
      rw [← hfib_card]
      let orb := (Finset.range (Function.minimalPeriod (cmFieldWord (P.E s) P.d).g σ_w)).image
        fun k ↦ (cmFieldWord (P.E s) P.d).g^[k] σ_w
      have horb_sub : orb ⊆ Finset.univ.filter fun σ : P.E s →+* ℂ ↦ placeOfEmb (ιₚ.comp σ) = w := by
        intro σ hσ; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (cmFieldWord_g_iter_place_and_congr P s k σ_w).1
      have horb_card : orb.card = Function.minimalPeriod (cmFieldWord (P.E s) P.d).g σ_w := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro a ha b hb hab
        exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
      rw [← horb_card]; exact Finset.card_le_card horb_sub
    have h_ge : f_w ≤ Function.minimalPeriod (cmFieldWord (P.E s) P.d).g σ_w := by
      set d := Function.minimalPeriod (cmFieldWord (P.E s) P.d).g σ_w
      have hper : σ_w ∈ Function.periodicPts (cmFieldWord (P.E s) P.d).g := by
        have hord := isOfFinOrder_of_finite (cmFieldWord (P.E s) P.d).g
        refine ⟨orderOf (cmFieldWord (P.E s) P.d).g, hord.orderOf_pos, ?_⟩
        change ((cmFieldWord (P.E s) P.d).g ^ orderOf (cmFieldWord (P.E s) P.d).g) σ_w = σ_w
        rw [pow_orderOf_eq_one]; rfl
      have hd_pos : 0 < d := Function.minimalPeriod_pos_of_mem_periodicPts hper
      have h_pow_fix (u : 𝓞 (P.E s) ⧸ w.asIdeal) :
          (resEmb u) ^ (P.d ^ d) = resEmb u := by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective u
        change (toRes y) ^ (P.d ^ d) = toRes y
        have hcongr := (cmFieldWord_g_iter_place_and_congr P s d σ_w).2 y
        have hfix_g : (cmFieldWord (P.E s) P.d).g^[d] σ_w = σ_w := Function.iterate_minimalPeriod
        rw [hfix_g] at hcongr
        rw [← sub_eq_zero, ← map_pow, ← map_sub]
        have hnorm_sub : ‖ιₚ (σ_w (y : P.E s)) ^ P.d ^ d - ιₚ (σ_w (y : P.E s))‖ ≤ 1 := by
          rw [sub_eq_add_neg]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
            (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_ringOfIntegers_le (ιₚ.comp σ_w) y))
            (by rw [norm_neg]; exact norm_ringOfIntegers_le (ιₚ.comp σ_w) y))
        have hval_sub : toRes (y ^ P.d ^ d - y) =
            IsLocalRing.residue (valRingCp P.d)
              ⟨ιₚ (σ_w (y : P.E s)) ^ P.d ^ d - ιₚ (σ_w (y : P.E s)), hnorm_sub⟩ := by
          dsimp only [toRes, RingHom.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
          congr 1; apply Subtype.ext; push_cast; simp
        rw [hval_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          isUnit_integer_iff_norm_eq_one]
        change ‖ιₚ (σ_w (y : P.E s)) ^ P.d ^ d - ιₚ (σ_w (y : P.E s))‖ ≠ 1
        rw [norm_sub_rev]; exact (by simpa only [map_sub, map_pow] using hcongr : ‖ιₚ (σ_w (y : P.E s)) - ιₚ (σ_w (y : P.E s)) ^ P.d ^ d‖ < 1).ne
      let : Fintype (𝓞 (P.E s) ⧸ w.asIdeal) := Fintype.ofFinite _
      let Sres : Finset (IsLocalRing.ResidueField (valRingCp P.d)) := Finset.univ.image resEmb
      have hSres_card : Sres.card = P.d ^ f_w := by
        rw [Finset.card_image_of_injective _ hresEmb_inj, Finset.card_univ, ← Nat.card_eq_fintype_card]
        change Submodule.cardQuot w.asIdeal = P.d ^ f_w
        rw [← Ideal.absNorm_apply]; exact w.q_eq_pow_inertiaDeg hw
      let Q_poly : Polynomial (IsLocalRing.ResidueField (valRingCp P.d)) :=
        Polynomial.X ^ (P.d ^ d) - Polynomial.X
      have hQ_ne : Q_poly ≠ 0 := fun h0 ↦ by
        have hc := congrArg (fun q : Polynomial (IsLocalRing.ResidueField (valRingCp P.d)) ↦ q.coeff 1) h0
        have hpd_gt : 1 < P.d ^ d := one_lt_pow₀ P.d_prime.one_lt hd_pos.ne'
        simp [Q_poly, Polynomial.coeff_X_pow, hpd_gt.ne] at hc
      have hSres_sub : Sres.val ⊆ Q_poly.roots := by
        intro a ha; obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (show a ∈ Sres from ha)
        rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]; simp [Q_poly, h_pow_fix u]
      have hle_pow : P.d ^ f_w ≤ P.d ^ d := by
        calc P.d ^ f_w = Sres.card := hSres_card.symm
          _ ≤ Q_poly.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset Sres.nodup).2 hSres_sub)
          _ ≤ Q_poly.natDegree := Polynomial.card_roots' Q_poly
          _ ≤ P.d ^ d := (Polynomial.natDegree_sub_le _ _).trans
              (max_le (Polynomial.natDegree_X_pow_le _)
                (Polynomial.natDegree_X_le.trans (Nat.one_le_pow d P.d P.d_prime.pos)))
      exact (Nat.pow_le_pow_iff_right P.d_prime.one_lt).1 hle_pow
    exact le_antisymm h_le h_ge
  refine ⟨h_orb_card, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro σ' hσ'; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hσ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (cmFieldWord_g_iter_place_and_congr P s k σ_w).1
  · rw [hfib_card, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact Function.iterate_injOn_Iio_minimalPeriod
      (h_orb_card.symm ▸ Finset.mem_range.1 ha) (h_orb_card.symm ▸ Finset.mem_range.1 hb) hab

/-- **Exact auxiliary-prime unmarked-ideal torsion data at `p = P.d`:**
replaces `CMCartierParameters.unmarkedIdeal_data` (which required global unramifiedness `hu`)
at the auxiliary prime `p = P.d` where ramified places above `(P.δ)` have `e_w = 2` (all marked!)
and all unmarked places are unramified (`e_w = 1`), giving exact norm
`P.d ^ (Module.finrank ℚ (P.E s) - auxOrbitHeight P s)`! -/
theorem aux_unmarkedIdeal_data :
    let J := unmarkedIdeal (P.E s) P.d
    J.absNorm = P.d ^ (Module.finrank ℚ (P.E s) - auxOrbitHeight P s) ∧ (P.d : 𝓞 (P.E s)) ∈ J ∧
    ∃ a ∈ J, ∀ j : (cmFieldWord (P.E s) P.d).Mark, a - 1 ∈ (placeOfEmb (ιₚ.comp j.val)).asIdeal := by
  let W := cmFieldWord (P.E s) P.d
  let v (σ : P.E s →+* ℂ) : FinPlace (P.E s) := placeOfEmb (ιₚ.comp σ)
  let Q := unmarkedPlaces (P.E s) P.d
  have above (σ : P.E s →+* ℂ) : v σ ∈ finPlacesAbove (P.E s) P.d :=
    (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)
  -- Every ramified embedding `σ` (`‖ιₚ (σ (P.rE s))‖ < 1`) induces a MARKED place `v σ ∉ Q`:
  -- indeed either `σ = Φ τ` or `starRingEnd ℂ ∘ σ = Φ τ` for `τ = InfinitePlace.mk σ`, and both
  -- have the exact same place `v σ`? Wait: `star` negates `P.rE s`, and `‖ιₚ (·)‖`?
  -- Carefully: `σ` and `ι ∘ σ` (where `ι` fixes `k(ζ)` and negates `P.rE s`) induce the SAME `p`-adic place
  -- `v σ = v (ι ∘ σ)`! Let's prove `∃ τ : P.Φ s, v (Φ τ) = v σ` directly!
  have hram_marked (σ : P.E s →+* ℂ) (hram : ‖ιₚ (σ (P.rE s))‖ < 1) : v σ ∉ Q := by
    -- Either `0 < (σ (P.rE s)).im` (so `σ = Φ (mk σ)` is marked), or `(σ (P.rE s)).im < 0` in which
    -- case `σ' := Φ (P.partner s P.d 0 (mk σ))`? Even simpler: `InfinitePlace.mk σ` has `Φ τ = σ` or
    -- `Φ τ = starRingEnd ℂ ∘ σ`! Wait: `starRingEnd ℂ ∘ σ` might change the place on `ζ` (`ζ ↦ ζ⁻¹`).
    -- Instead, negate ONLY `P.rE s` on `P.E s = Kζ[P.rE s]`!
    intro hmemQ
    have hnot : ∀ j : W.Mark, v j.val ≠ v σ := (Finset.mem_filter.1 hmemQ).2
    have hval_ne0 : (σ (P.rE s)).im ≠ 0 := by
      have hsq : σ (P.rE s) ^ 2 = -σ (algebraMap k (P.E s) (P.δ : k)) := by
        calc σ (P.rE s) ^ 2 = σ (P.rE s ^ 2) := (map_pow σ _ 2).symm
          _ = σ (-algebraMap k (P.E s) (P.δ : k)) := by
              rw [Parameters.rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]
          _ = -σ (algebraMap k (P.E s) (P.δ : k)) := map_neg σ _
      have hpos : (0 : ℝ) < (σ (algebraMap k (P.E s) (P.δ : k))).re :=
        P.δ_totPos (σ.comp (algebraMap k (P.E s)))
      intro him0
      have hre : (σ (P.rE s) ^ 2).re = (σ (P.rE s)).re ^ 2 := by
        rw [sq, Complex.mul_re, him0]; ring
      have hsq_re := congrArg Complex.re hsq
      rw [hre, Complex.neg_re] at hsq_re
      nlinarith [sq_nonneg (σ (P.rE s)).re]
    rcases lt_or_gt_of_ne hval_ne0 with hneg | hpos
    · let τ₀ : P.Φ s := InfinitePlace.mk σ
      let τ' : P.Φ s := P.partner s P.d 0 τ₀
      have hΦ_star : σ = (starRingEnd ℂ).comp (Φ τ₀) := by
        have hmk : InfinitePlace.mk (Φ τ₀) = InfinitePlace.mk σ := PlaceEmbedding.mk_Φ τ₀
        rcases NumberField.InfinitePlace.mk_eq_iff.1 hmk.symm with h | h
        · exfalso; have := P.phi_rE_im_pos s τ₀; rw [← h] at this; linarith
        · ext x
          have hx := RingHom.congr_fun h x
          change star (σ x) = Φ τ₀ x at hx
          simp [← hx]
      have hagree_k : ∀ x : k, Φ τ' (algebraMap k (P.E s) x) = σ (algebraMap k (P.E s) x) := by
        intro x
        have h1 : Φ τ' (algebraMap k (P.E s) x) = (P.placeRow s τ').embedding x :=
          RingHom.congr_fun (P.placeRow_embedding s τ').symm x
        have h2 : P.placeRow s τ' = P.placeRow s τ₀ := by
          dsimp only [τ']
          rw [P.placeRow_partner s (P.coprime_q₁_d s).symm 0 τ₀, frobPlace_zero]
        have h3 : (P.placeRow s τ₀).embedding x = Φ τ₀ (algebraMap k (P.E s) x) :=
          RingHom.congr_fun (P.placeRow_embedding s τ₀) x
        have h4 : σ (algebraMap k (P.E s) x) = star (Φ τ₀ (algebraMap k (P.E s) x)) := by
          rw [hΦ_star]; rfl
        have h5 : star ((P.placeRow s τ₀).embedding x) = (P.placeRow s τ₀).embedding x :=
          RingHom.congr_fun (NumberField.InfinitePlace.isReal_iff.1
            (NumberField.IsTotallyReal.isReal (P.placeRow s τ₀))) x
        rw [h1, h2, h4, ← h3, h5]
      have hagree_ζ : Φ τ' (P.ζ s) = σ (P.ζ s) := by
        have h1 : Φ τ' (P.ζ s) = (Φ τ₀ (P.ζ s))⁻¹ := by
          have hcop := (P.coprime_q₁_d s).symm
          have hcoord : (P.placeCoord s τ' : ZMod (P.q₁ s)) = -(P.placeCoord s τ₀ : ZMod (P.q₁ s)) := by
            dsimp only [τ']
            simp [P.placeCoord_partner s hcop]
          have ha := P.phi_zeta_eq_zetaC_pow s τ'
          have hb := P.phi_zeta_eq_zetaC_pow s τ₀
          rw [ha, hb]
          apply mul_right_cancel₀ (show P.zetaC s ^ (P.placeCoord s τ₀ : ZMod (P.q₁ s)).val ≠ 0 from
            pow_ne_zero _ ((P.isPrimitiveRoot_zetaC s).ne_zero (NeZero.ne _)))
          rw [inv_mul_cancel₀ (pow_ne_zero _ ((P.isPrimitiveRoot_zetaC s).ne_zero (NeZero.ne _))), ← pow_add]
          have hmod : (P.placeCoord s τ' : ZMod (P.q₁ s)).val + (P.placeCoord s τ₀ : ZMod (P.q₁ s)).val ≡
              0 [MOD P.q₁ s] := by
            rw [← ZMod.natCast_eq_natCast_iff]
            push_cast
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hcoord, neg_add_cancel]
          simpa using isPrimitiveRoot_pow_eq_of_modEq (P.isPrimitiveRoot_zetaC s) hmod
        have h2 : σ (P.ζ s) = star (Φ τ₀ (P.ζ s)) := by rw [hΦ_star]; rfl
        have hnorm : ‖Φ τ₀ (P.ζ s)‖ = 1 :=
          ((P.isPrimitiveRoot_zeta (s := s)).map_of_injective (Φ τ₀).injective).norm'_eq_one (NeZero.ne _)
        rw [h1, h2, Complex.inv_eq_conj hnorm]; rfl
      have hram_τ' : ‖ιₚ (Φ τ' (P.rE s))‖ < 1 := by
        have hsq : Φ τ' (P.rE s) ^ 2 = σ (P.rE s) ^ 2 := by
          have hs : P.rE s ^ 2 = -algebraMap k (P.E s) (P.δ : k) := by
            rw [Parameters.rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]
          calc Φ τ' (P.rE s) ^ 2 = Φ τ' (P.rE s ^ 2) := (map_pow _ _ 2).symm
            _ = Φ τ' (-algebraMap k (P.E s) (P.δ : k)) := by rw [hs]
            _ = σ (-algebraMap k (P.E s) (P.δ : k)) := by rw [map_neg, map_neg, hagree_k]
            _ = σ (P.rE s ^ 2) := by rw [hs]
            _ = σ (P.rE s) ^ 2 := map_pow _ _ 2
        have hnorm_eq : ‖ιₚ (Φ τ' (P.rE s))‖ = ‖ιₚ (σ (P.rE s))‖ := by
          have h2 : ‖ιₚ (Φ τ' (P.rE s))‖ ^ 2 = ‖ιₚ (σ (P.rE s))‖ ^ 2 := by
            rw [← norm_pow, ← norm_pow, ← map_pow ιₚ, ← map_pow ιₚ, hsq]
          exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
        rwa [hnorm_eq]
      -- Now `v (Φ τ') = v σ` because `Φ τ'` and `σ` agree on `k(ζ)` and negate `P.rE s` (exact same proof)!
      -- Even shorter: `v (Φ τ') = v σ` because `Φ τ'` and `σ` agree on `Kζ`, so `v (Φ τ')` and `v σ` lie
      -- over the SAME prime `wK` of `Kζ`, AND `e(w / wK) = 2 = [E_s : Kζ]`, so `wK` has a UNIQUE prime above it!
      have hv_eq : v (Φ τ') = v σ := by
        let Kζ : IntermediateField k (P.E s) := IntermediateField.adjoin k ({P.ζ s} : Set (P.E s))
        let : NumberField Kζ := NumberField.of_tower (K := k) (L := P.E s) Kζ
        have hKζ_eq : ∀ z ∈ Kζ, Φ τ' z = σ z := by
          intro z hz
          have hζ_int : IsIntegral k (P.ζ s) :=
            IsIntegral.of_pow (NeZero.pos (P.q₁ s)) ((P.isPrimitiveRoot_zeta (s := s)).pow_eq_one ▸ isIntegral_one)
          have hz' : z ∈ Algebra.adjoin k ({P.ζ s} : Set (P.E s)) := by
            have h1 : z ∈ Kζ.toSubalgebra := hz
            rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic] at h1
          refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz'
          · rintro _ rfl; exact hagree_ζ
          · intro c; exact hagree_k c
          · intro _ _ _ _ h1 h2; simp [h1, h2]
          · intro _ _ _ _ h1 h2; simp [h1, h2]
        -- Since `Φ τ'` and `σ` agree on `Kζ`, `v (Φ τ')` and `v σ` both lie over `wK := (v σ).asIdeal.under (𝓞 Kζ)`.
        -- And `e(v σ / wK) = 2` (since `e(v σ / ℤ) = 2` and `e(wK / ℤ) = 1`), while `[P.E s : Kζ] ≤ 2`!
        -- By `∑ e_i f_i = [P.E s : Kζ]`, there is ONLY ONE prime of `𝓞 (P.E s)` over `wK`!
        let wK : Ideal (𝓞 Kζ) := (v σ).asIdeal.under (𝓞 Kζ)
        have hunder_eq : (v (Φ τ')).asIdeal.under (𝓞 Kζ) = wK := by
          ext z
          change algebraMap (𝓞 Kζ) (𝓞 (P.E s)) z ∈ (v (Φ τ')).asIdeal ↔
            algebraMap (𝓞 Kζ) (𝓞 (P.E s)) z ∈ (v σ).asIdeal
          rw [mem_placeOfEmb, mem_placeOfEmb]
          change ‖ιₚ (Φ τ' (z : P.E s))‖ < 1 ↔ ‖ιₚ (σ (z : P.E s))‖ < 1
          rw [hKζ_eq (z : P.E s) z.val.2]
        have hw_d : (P.d : 𝓞 (P.E s)) ∈ (v σ).asIdeal := natCast_mem_placeOfEmb _
        have he_vσ : (v σ).asIdeal.ramificationIdx ℤ = 2 := by
          rw [ramificationIdx_E_at_d P s (v σ) hw_d, ite_eq_left ((rEInt_mem_placeOfEmb_iff P s σ).2 hram)]
        have he_wK : wK.ramificationIdx ℤ = 1 := by
          let embK : Kζ →+* ℂ := σ.comp Kζ.val.toRingHom
          have hwK_eq : wK = (placeOfEmb (ιₚ.comp embK)).asIdeal := by
            ext z; change algebraMap (𝓞 Kζ) (𝓞 (P.E s)) z ∈ (v σ).asIdeal ↔ _
            rw [mem_placeOfEmb, mem_placeOfEmb]; rfl
          let wKp : FinPlace Kζ := placeOfEmb (ιₚ.comp embK)
          have hdK : (P.d : 𝓞 Kζ) ∈ wKp.asIdeal := natCast_mem_placeOfEmb _
          have hnot_q1 : (P.q₁ s : 𝓞 Kζ) ∉ wKp.asIdeal := by
            intro hmem
            have hcop : (P.q₁ s).Coprime P.d := P.coprime_q₁_d s
            have hab := Nat.gcd_eq_gcd_ab (P.q₁ s) P.d
            rw [hcop.gcd_eq_one] at hab
            have h1 : (1 : 𝓞 Kζ) = (P.q₁ s : 𝓞 Kζ) * (Nat.gcdA (P.q₁ s) P.d : 𝓞 Kζ) +
                (P.d : 𝓞 Kζ) * (Nat.gcdB (P.q₁ s) P.d : 𝓞 Kζ) := by exact_mod_cast hab
            exact wKp.isPrime.one_notMem (by
              rw [h1]; exact wKp.asIdeal.add_mem (wKp.asIdeal.mul_mem_right _ hmem) (wKp.asIdeal.mul_mem_right _ hdK))
          have hζ_mem : P.ζ s ∈ Kζ := IntermediateField.mem_adjoin_simple_self k (P.ζ s)
          let ζK : 𝓞 Kζ := ⟨⟨P.ζ s, hζ_mem⟩, IsIntegral.of_pow (NeZero.pos (P.q₁ s)) (by
            have h1 : (⟨P.ζ s, hζ_mem⟩ : Kζ) ^ P.q₁ s = 1 :=
              Subtype.ext (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one
            rw [h1]; exact isIntegral_one)⟩
          have hgen_Kζ : Algebra.adjoin k ({(⟨P.ζ s, hζ_mem⟩ : Kζ)} : Set Kζ) = ⊤ := by
            refine Subalgebra.map_injective (f := Kζ.val) Kζ.val.injective ?_
            rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.map_top, IntermediateField.range_val]
            have hζ_int : IsIntegral k (P.ζ s) :=
              IsIntegral.of_pow (NeZero.pos (P.q₁ s)) ((P.isPrimitiveRoot_zeta (s := s)).pow_eq_one ▸ isIntegral_one)
            exact (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic).symm
          have hdiff := mem_differentIdeal_of_pow_eq_one k Kζ ζK
            (Subtype.ext (Subtype.ext (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one)) hgen_Kζ
          have : Algebra.IsUnramifiedAt (𝓞 k) wKp.asIdeal :=
            not_dvd_differentIdeal_iff.1 fun h ↦ hnot_q1 (Ideal.dvd_iff_le.1 h hdiff)
          have heK_k : wKp.asIdeal.ramificationIdx (𝓞 k) = 1 :=
            Ideal.ramificationIdx_eq_one wKp.asIdeal (𝓞 k)
          let wk : Ideal (𝓞 k) := wKp.asIdeal.under (𝓞 k)
          have hdk : (P.d : 𝓞 k) ∈ wk := by
            change algebraMap (𝓞 k) (𝓞 Kζ) (P.d : 𝓞 k) ∈ wKp.asIdeal; rwa [map_natCast]
          have hwk_ne : wk ≠ ⊥ := fun h0 ↦
            Nat.cast_ne_zero.2 P.d_prime.ne_zero (by rwa [h0, Submodule.mem_bot] at hdk)
          have hek : wk.ramificationIdx ℤ = 1 := ramificationIdx_k_eq_one P ⟨wk, inferInstance, hwk_ne⟩ hdk
          rw [hwK_eq]
          exact ramificationIdx_tower_two (k := k) (L := Kζ) wKp.asIdeal heK_k hek
        have he_over_Kζ : (v σ).asIdeal.ramificationIdx (𝓞 Kζ) = 2 := by
          have htw := ramificationIdx_tower_under_one (k := Kζ) (F := P.E s) (v σ).asIdeal he_wK
          omega
        have hdeg_le2 : Module.finrank Kζ (P.E s) ≤ 2 := by
          have htop : Algebra.adjoin Kζ ({P.rE s} : Set (P.E s)) = ⊤ := by
            rw [eq_top_iff]; intro x _
            have hx : x ∈ Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) := by
              rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top (P.isPrimitiveRoot_zeta (s := s))]; trivial
            refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
            · rintro _ rfl
              exact Subalgebra.algebraMap_mem _
                (⟨P.ζ s, IntermediateField.mem_adjoin_simple_self k (P.ζ s)⟩ : Kζ)
            · intro a
              have ha : a ∈ Algebra.adjoin k ({P.rF} : Set P.F) := by rw [adjoin_rF_eq_top P]; trivial
              refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
              · rintro _ rfl; exact Algebra.subset_adjoin rfl
              · intro c
                exact Subalgebra.algebraMap_mem _
                  (⟨algebraMap k (P.E s) c, Kζ.algebraMap_mem c⟩ : Kζ)
              · intro _ _ _ _ h1 h2; rw [map_add]; exact Subalgebra.add_mem _ h1 h2
              · intro _ _ _ _ h1 h2; rw [map_mul]; exact Subalgebra.mul_mem _ h1 h2
            · intro _ _ _ _ h1 h2; exact Subalgebra.add_mem _ h1 h2
            · intro _ _ _ _ h1 h2; exact Subalgebra.mul_mem _ h1 h2
          have hfin_eq : Module.finrank Kζ (P.E s) = (minpoly Kζ (P.rE s)).natDegree := by
            have hint : IsIntegral Kζ (P.rE s) := IsIntegral.of_pow two_pos (by
              have hsq : P.rE s ^ 2 = -(algebraMap Kζ (P.E s) ⟨algebraMap k (P.E s) (P.δ : k), Kζ.algebraMap_mem _⟩) := by
                rw [Parameters.rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]; rfl
              rw [hsq]; exact isIntegral_algebraMap.neg)
            have h1 := IntermediateField.adjoin.finrank hint
            have h2 : IntermediateField.adjoin Kζ ({P.rE s} : Set (P.E s)) = ⊤ := by
              apply IntermediateField.toSubalgebra_injective
              rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
                IntermediateField.top_toSubalgebra, htop]
            rw [h2] at h1
            simpa using h1
          rw [hfin_eq]
          have hpoly : Polynomial.aeval (P.rE s)
              (Polynomial.X ^ 2 + Polynomial.C (⟨algebraMap k (P.E s) (P.δ : k), Kζ.algebraMap_mem _⟩ : Kζ)) = 0 := by
            simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
            change P.rE s ^ 2 + algebraMap k (P.E s) (P.δ : k) = 0
            rw [Parameters.rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s),
              neg_add_cancel]
          have hne_poly : (Polynomial.X ^ 2 +
              Polynomial.C (⟨algebraMap k (P.E s) (P.δ : k), Kζ.algebraMap_mem _⟩ : Kζ) : Polynomial Kζ) ≠ 0 := by
            intro h0
            have hc := congrArg (fun p : Polynomial Kζ ↦ p.coeff 2) h0
            simp [Polynomial.coeff_X_pow] at hc
          exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd Kζ (P.rE s) hpoly) hne_poly).trans (by
            compute_degree!)
        apply IsDedekindDomain.HeightOneSpectrum.ext
        by_contra hne_id
        let : Fintype (wK.primesOver (𝓞 (P.E s))) := (Algebra.QuasiFinite.finite_primesOver _).fintype
        have hlo1 : (v σ).asIdeal.LiesOver wK := ⟨rfl⟩
        have hlo2 : (v (Φ τ')).asIdeal.LiesOver wK := ⟨hunder_eq.symm⟩
        let p1 : wK.primesOver (𝓞 (P.E s)) := ⟨(v σ).asIdeal, inferInstance, hlo1⟩
        let p2 : wK.primesOver (𝓞 (P.E s)) := ⟨(v (Φ τ')).asIdeal, inferInstance, hlo2⟩
        have hp12 : p1 ≠ p2 := fun h ↦ hne_id (congrArg Subtype.val h.symm)
        have hsum := Ideal.sum_ramification_inertia_eq_finrank wK (𝓞 (P.E s))
        rw [← IsFractionRing.finrank_eq (𝓞 Kζ) Kζ (𝓞 (P.E s)) (P.E s)] at hsum
        have hpair_le : p1.1.ramificationIdx (𝓞 Kζ) * p1.1.inertiaDeg (𝓞 Kζ) +
            p2.1.ramificationIdx (𝓞 Kζ) * p2.1.inertiaDeg (𝓞 Kζ) ≤ Module.finrank Kζ (P.E s) := by
          rw [← hsum]
          have hsub : ({p1, p2} : Finset (wK.primesOver (𝓞 (P.E s)))) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun q : wK.primesOver (𝓞 (P.E s)) ↦ q.1.ramificationIdx (𝓞 Kζ) * q.1.inertiaDeg (𝓞 Kζ))
            hsub (fun _ _ _ ↦ Nat.zero_le _)
          rwa [Finset.sum_pair hp12] at hle
        have hge2 : 2 ≤ p1.1.ramificationIdx (𝓞 Kζ) * p1.1.inertiaDeg (𝓞 Kζ) := by
          change 2 ≤ (v σ).asIdeal.ramificationIdx (𝓞 Kζ) * (v σ).asIdeal.inertiaDeg (𝓞 Kζ)
          rw [he_over_Kζ]
          exact Nat.le_mul_of_pos_right 2 (Ideal.inertiaDeg_pos _ _)
        have hge1 : 1 ≤ p2.1.ramificationIdx (𝓞 Kζ) * p2.1.inertiaDeg (𝓞 Kζ) :=
          Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)
        omega
      exact hnot ((cmFieldWord_markEquiv (P.E s) P.d).symm τ') hv_eq
    · -- `0 < (σ (P.rE s)).im`: `σ = Φ (mk σ)` IS directly marked!
      let τ₀ : P.Φ s := InfinitePlace.mk σ
      have hΦ_eq : Φ τ₀ = σ := by
        have hmk : InfinitePlace.mk (Φ τ₀) = InfinitePlace.mk σ := PlaceEmbedding.mk_Φ τ₀
        rcases NumberField.InfinitePlace.mk_eq_iff.1 hmk with h | h
        · exact h
        · exfalso
          have h1 := P.phi_rE_im_pos s τ₀
          have h2 : (Φ τ₀ (P.rE s)).im = -(σ (P.rE s)).im := by
            have hx := RingHom.congr_fun h (P.rE s)
            change star (Φ τ₀ (P.rE s)) = σ (P.rE s) at hx
            have him := congrArg Complex.im hx
            simp at him; linarith
          linarith
      exact hnot ((cmFieldWord_markEquiv (P.E s) P.d).symm τ₀) (by
        change v (Φ τ₀) = v σ; rw [hΦ_eq])
  -- Every place `w ∈ Q` is unramified (`e_w = 1`), so `w.absNorm = P.d ^ #{σ | v σ = w}`!
  have degree (w : FinPlace (P.E s)) (hw : w ∈ Q) :
      w.asIdeal.absNorm = P.d ^ #(Finset.univ.filter fun σ : P.E s →+* ℂ ↦ v σ = w) := by
    have hpw := (mem_finPlacesAbove_iff P.d_prime).1 (Finset.mem_filter.1 hw).1
    have hrE_not : rEInt P s ∉ w.asIdeal := by
      intro hrE
      have hne_fib : (Finset.univ.filter fun σ : P.E s →+* ℂ ↦ v σ = w).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have h0 := card_complexEmb_fibre_eq_localDeg P s w (Finset.mem_filter.1 hw).1
        rw [hemp, Finset.card_empty] at h0
        have hpos : 0 < w.localDeg := Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)
        omega
      obtain ⟨σ, hσ⟩ := hne_fib
      have hvw : v σ = w := (Finset.mem_filter.1 hσ).2
      have hmem_vσ : rEInt P s ∈ (v σ).asIdeal := by rw [hvw]; exact hrE
      exact hram_marked σ ((rEInt_mem_placeOfEmb_iff P s σ).1 hmem_vσ) (by rwa [hvw])
    have he1 : w.asIdeal.ramificationIdx ℤ = 1 := by
      rw [ramificationIdx_E_at_d P s w hpw, ite_eq_right hrE_not]
    rw [card_complexEmb_fibre_eq_localDeg P s w (Finset.mem_filter.1 hw).1, FinPlace.localDeg, he1, one_mul]
    exact w.q_eq_pow_inertiaDeg hpw
  -- Exact characterization of `v σ ∉ Q`: EITHER `σ` is ramified (`‖ιₚ (σ (P.rE s))‖ < 1`), OR
  -- `σ` is unramified and lies in the `unramWord`-orbit of some unramified mark!
  have hmarked_card :
      #(Finset.univ.filter fun σ : P.E s →+* ℂ ↦ v σ ∉ Q) = auxOrbitHeight P s := by
    let S_ram := Finset.univ.filter fun σ : P.E s →+* ℂ ↦ ‖ιₚ (σ (P.rE s))‖ < 1
    let S_unram_m := Finset.univ.filter fun σ : P.E s →+* ℂ ↦ ¬‖ιₚ (σ (P.rE s))‖ < 1 ∧ v σ ∉ Q
    have hdisj : Disjoint S_ram S_unram_m := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      exact (Finset.mem_filter.1 h2).2.1 (Finset.mem_filter.1 h1).2
    have hunion : (Finset.univ.filter fun σ : P.E s →+* ℂ ↦ v σ ∉ Q) = S_ram ∪ S_unram_m := by
      ext σ; simp only [S_ram, S_unram_m, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv; by_cases hr : ‖ιₚ (σ (P.rE s))‖ < 1
        · exact Or.inl hr
        · exact Or.inr ⟨hr, hv⟩
      · rintro (hr | ⟨-, hv⟩)
        · exact hram_marked σ hr
        · exact hv
    rw [hunion, Finset.card_union_of_disjoint hdisj, auxOrbitHeight]
    congr 1
    · -- `S_ram.card = 2 * Fintype.card (Row (ramBlock P s) true)`: each `r : Row (ramBlock P s) true`
      -- pairs `Φ r.val` and `starRingEnd ℂ ∘ Φ r.val`, which are distinct and exhaust `S_ram`!
      let fwd : Row (ramBlock P s) true × Bool → {σ : P.E s →+* ℂ // σ ∈ S_ram} := fun ⟨r, b⟩ ↦
        ⟨if b then Φ r.val else (starRingEnd ℂ).comp (Φ r.val), by
          simp only [S_ram, Finset.mem_filter, Finset.mem_univ, true_and]
          cases b with
          | true => simpa [ramBlock] using r.property
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hstar : ((starRingEnd ℂ).comp (Φ r.val)) (P.rE s) = -(Φ r.val (P.rE s)) := by
              change star ((Φ r.val).comp (algebraMap P.F (P.E s)) P.rF) = -((Φ r.val).comp (algebraMap P.F (P.E s)) P.rF)
              rw [← map_star_complex ((Φ r.val).comp (algebraMap P.F (P.E s))) P.rF, P.star_rF, map_neg]
            rw [hstar, map_neg, norm_neg]
            simpa [ramBlock] using r.property⟩
      have hbij : Function.Bijective fwd := by
        constructor
        · rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
          have hv := congrArg Subtype.val h
          dsimp only [fwd] at hv
          have hpos1 := P.phi_rE_im_pos s r₁.val
          have hpos2 := P.phi_rE_im_pos s r₂.val
          cases b₁ <;> cases b₂
          · simp only [Bool.false_eq_true, ↓reduceIte] at hv
            have heq : Φ r₁.val = Φ r₂.val := by
              ext x; exact star_injective (RingHom.congr_fun hv x)
            have hr : r₁ = r₂ := Subtype.ext (by
              rw [← PlaceEmbedding.mk_Φ r₁.val, ← PlaceEmbedding.mk_Φ r₂.val, heq])
            rw [hr]
          · simp only [Bool.false_eq_true, ↓reduceIte] at hv
            have him := congrArg (fun f : P.E s →+* ℂ ↦ (f (P.rE s)).im) hv
            simp at him; linarith
          · simp only [Bool.false_eq_true, ↓reduceIte] at hv
            have him := congrArg (fun f : P.E s →+* ℂ ↦ (f (P.rE s)).im) hv
            simp at him; linarith
          · simp only [↓reduceIte] at hv
            have hr : r₁ = r₂ := Subtype.ext (by
              rw [← PlaceEmbedding.mk_Φ r₁.val, ← PlaceEmbedding.mk_Φ r₂.val, hv])
            rw [hr]
        · rintro ⟨σ, hσ⟩
          have hram_σ : ‖ιₚ (σ (P.rE s))‖ < 1 := (Finset.mem_filter.1 hσ).2
          let τ : P.Φ s := InfinitePlace.mk σ
          rcases NumberField.InfinitePlace.mk_eq_iff.1 (PlaceEmbedding.mk_Φ τ) with heq | hstar
          · refine ⟨⟨⟨τ, by simpa [ramBlock, heq] using hram_σ⟩, true⟩, Subtype.ext heq⟩
          · have hstar_eq : (starRingEnd ℂ).comp (Φ τ) = σ := hstar
            have hram_τ : ‖ιₚ (Φ τ (P.rE s))‖ < 1 := by
              have h1 : Φ τ (P.rE s) = -(σ (P.rE s)) := by
                have hx := RingHom.congr_fun hstar_eq (P.rE s)
                change star (Φ τ (P.rE s)) = σ (P.rE s) at hx
                have h2 : star (Φ τ (P.rE s)) = -(Φ τ (P.rE s)) := by
                  change star ((Φ τ).comp (algebraMap P.F (P.E s)) P.rF) = -((Φ τ).comp (algebraMap P.F (P.E s)) P.rF)
                  rw [← map_star_complex ((Φ τ).comp (algebraMap P.F (P.E s))) P.rF, P.star_rF, map_neg]
                linear_combination -hx + h2
              rw [h1, map_neg, norm_neg]; exact hram_σ
            refine ⟨⟨⟨τ, by simpa [ramBlock] using hram_τ⟩, false⟩, Subtype.ext ?_⟩
            dsimp only [fwd]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact hstar_eq
      have hcc := Fintype.card_congr (Equiv.ofBijective fwd hbij)
      rw [Fintype.card_prod, Fintype.card_bool, mul_comm, Fintype.card_coe] at hcc
      exact hcc.symm
    · let Wu := unramWord P s
      have horb_iff (σ : P.E s →+* ℂ) (hunr : ¬‖ιₚ (σ (P.rE s))‖ < 1) :
          v σ ∉ Q ↔ ∃ (j : Wu.Mark) (n : ℕ), (Wu.g^[n] j.1).1 = σ := by
        simp only [Q, unmarkedPlaces, Finset.mem_filter, above σ, true_and, not_forall, Classical.not_not]
        constructor
        · rintro ⟨j, hj⟩
          have hj_unr : ¬‖ιₚ (j.1 (P.rE s))‖ < 1 := fun hlt ↦ by
            have hmem_vj : rEInt P s ∈ (v j.1).asIdeal := (rEInt_mem_placeOfEmb_iff P s j.1).2 hlt
            have hmem_vσ : rEInt P s ∈ (v σ).asIdeal := by rw [← hj]; exact hmem_vj
            exact hunr ((rEInt_mem_placeOfEmb_iff P s σ).1 hmem_vσ)
          have hfib := (unram_cmFieldWord_g_orbit_eq_placeFibre P s j.1 hj_unr).2
          have hmem : σ ∈ (Finset.range ((v j.1).asIdeal.inertiaDeg ℤ)).image (fun k ↦ W.g^[k] j.1) := by
            rw [hfib]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj.symm⟩
          obtain ⟨n, -, hn⟩ := Finset.mem_image.1 hmem
          refine ⟨⟨⟨j.1, hj_unr⟩, j.2⟩, n, ?_⟩
          have hiter (m : ℕ) (x : UnramEmb P s) : (Wu.g^[m] x).1 = W.g^[m] x.1 := by
            induction m with
            | zero => rfl
            | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
          rw [hiter]; exact hn
        · rintro ⟨j, n, hn⟩
          refine ⟨⟨j.1.1, j.2⟩, ?_⟩
          have hiter (m : ℕ) (x : UnramEmb P s) : (Wu.g^[m] x).1 = W.g^[m] x.1 := by
            induction m with
            | zero => rfl
            | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
          rw [← hn, hiter]
          exact (cmFieldWord_g_iter_place_and_congr P s n j.1.1).1.symm
      let fwd : (Σ y : Wu.Mark, Fin (Wu.predExp y)) → {σ : P.E s →+* ℂ // σ ∈ S_unram_m} :=
        fun ⟨y, m⟩ ↦ ⟨(Wu.g^[m.1 + 1] (Wu.predMark y).1).1, by
          simp only [S_unram_m, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(Wu.g^[m.1 + 1] (Wu.predMark y).1).2,
            (horb_iff _ (Wu.g^[m.1 + 1] (Wu.predMark y).1).2).2 ⟨Wu.predMark y, m.1 + 1, rfl⟩⟩⟩
      have hstep (y : Wu.Mark) := nativeCMWord_pred_step Wu y
      have hfwd_inj : Function.Injective fwd := by
        rintro ⟨y₁, m₁⟩ ⟨y₂, m₂⟩ heq
        have hval : Wu.g^[m₁.1 + 1] (Wu.predMark y₁).1 = Wu.g^[m₂.1 + 1] (Wu.predMark y₂).1 :=
          Subtype.ext (congrArg (fun z : {σ : P.E s →+* ℂ // σ ∈ S_unram_m} ↦ z.1) heq)
        have hreach (y : Wu.Mark) (m : Fin (Wu.predExp y)) :
            Wu.g^[Wu.predExp y - (m.1 + 1)] (Wu.g^[m.1 + 1] (Wu.predMark y).1) = y.1 ∧
            ∀ t < Wu.predExp y - (m.1 + 1), ¬Wu.mark (Wu.g^[t] (Wu.g^[m.1 + 1] (Wu.predMark y).1)) := by
          have hm_le : m.1 + 1 ≤ Wu.predExp y := m.2
          constructor
          · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm_le]
            exact (hstep y).1
          · intro t ht; rw [← Function.iterate_add_apply]
            exact (hstep y).2 (t + (m.1 + 1)) (by omega) (by omega)
        have hr₁ := hreach y₁ m₁
        have hr₂ := hreach y₂ m₂
        rw [hval] at hr₁
        have hd_eq : Wu.predExp y₁ - (m₁.1 + 1) = Wu.predExp y₂ - (m₂.1 + 1) := by
          rcases lt_trichotomy (Wu.predExp y₁ - (m₁.1 + 1)) (Wu.predExp y₂ - (m₂.1 + 1)) with hlt | heq' | hgt
          · exfalso; exact hr₂.2 _ hlt (hr₁.1.symm ▸ y₁.2)
          · exact heq'
          · exfalso; exact hr₁.2 _ hgt (hr₂.1.symm ▸ y₂.2)
        have hy : y₁ = y₂ := Subtype.ext (by rw [← hr₁.1, hd_eq, hr₂.1])
        subst hy
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        have h1 : m₁.1 < Wu.predExp y₁ := m₁.2
        have h2 : m₂.1 < Wu.predExp y₁ := m₂.2
        change m₁.1 = m₂.1; omega
      have hfwd_surj : Function.Surjective fwd := by
        rintro ⟨σ, hσ⟩
        obtain ⟨hunr, hnotQ⟩ := (Finset.mem_filter.1 hσ).2
        obtain ⟨j, n, hn⟩ := (horb_iff σ hunr).1 hnotQ
        have hord := isOfFinOrder_of_finite Wu.g
        have hper : ∃ r : ℕ, Wu.mark (Wu.g^[r] (Wu.g^[n] j.1)) := by
          let L := orderOf Wu.g
          have hL : 0 < L := hord.orderOf_pos
          let r := L - n % L
          refine ⟨r, ?_⟩
          rw [← Function.iterate_add_apply]
          have hdvd : L ∣ r + n := by
            refine ⟨1 + n / L, ?_⟩
            have hlt := Nat.mod_lt n hL
            have hdiv := Nat.div_add_mod n L
            dsimp only [r]; rw [mul_add, mul_one]; omega
          obtain ⟨q, hq⟩ := hdvd
          have hfix : Wu.g^[r + n] j.1 = j.1 := by
            rw [hq, mul_comm, Function.iterate_mul]
            have h1 : Wu.g^[L] j.1 = j.1 := by
              change (Wu.g ^ L) j.1 = j.1; rw [pow_orderOf_eq_one]; rfl
            exact Function.IsPeriodicPt.iterate h1 q
          rw [hfix]; exact j.2
        set r := Nat.find hper
        have hr_mark : Wu.mark (Wu.g^[r] (Wu.g^[n] j.1)) := Nat.find_spec hper
        have hr_min : ∀ t < r, ¬Wu.mark (Wu.g^[t] (Wu.g^[n] j.1)) := fun t ht ↦ Nat.find_min hper ht
        let y : Wu.Mark := ⟨Wu.g^[r] (Wu.g^[n] j.1), hr_mark⟩
        have hr_lt : r < Wu.predExp y := by
          by_contra hge; push Not at hge
          have hback : Wu.g^[r - Wu.predExp y] (Wu.g^[n] j.1) = (Wu.predMark y).1 := by
            apply Wu.g.injective.iterate (Wu.predExp y)
            rw [← Function.iterate_add_apply, show Wu.predExp y + (r - Wu.predExp y) = r by omega]
            exact (hstep y).1.symm
          have hk_pos : 0 < Wu.predExp y := by rw [NativeCMWord.predExp]; omega
          exact hr_min (r - Wu.predExp y) (by omega) (hback.symm ▸ (Wu.predMark y).2)
        refine ⟨⟨y, ⟨Wu.predExp y - 1 - r, by omega⟩⟩, Subtype.ext ?_⟩
        have hstep_eq : Wu.g^[Wu.predExp y - 1 - r + 1] (Wu.predMark y).1 = Wu.g^[n] j.1 := by
          apply Wu.g.injective.iterate r
          rw [← Function.iterate_add_apply, show r + (Wu.predExp y - 1 - r + 1) = Wu.predExp y by omega]
          exact (hstep y).1
        dsimp only [fwd]
        rw [hstep_eq, hn]
      have hcc := Fintype.card_congr (Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩)
      rw [Fintype.card_sigma, Fintype.card_coe] at hcc
      simpa only [Fintype.card_fin] using hcc.symm
  have cop (w w' : FinPlace (P.E s)) (ne : w ≠ w') : IsCoprime w.asIdeal w'.asIdeal :=
    Ideal.isCoprime_iff_sup_eq.mpr
      (w.isMaximal.coprime_of_ne w'.isMaximal (fun h ↦ ne (HeightOneSpectrum.ext h)))
  have mem (a : 𝓞 (P.E s)) : a ∈ unmarkedIdeal (P.E s) P.d ↔ ∀ w ∈ Q, a ∈ w.asIdeal := by
    rw [unmarkedIdeal, Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun i _ j _ hij ↦ cop i j hij)]
    simp only [Submodule.mem_iInf, Q]
  refine ⟨?_, (mem _).2 (fun w hw ↦ (mem_finPlacesAbove_iff P.d_prime).1 (Finset.mem_filter.1 hw).1), ?_⟩
  · change Ideal.absNorm (∏ w ∈ Q, w.asIdeal) = _
    rw [map_prod, Finset.prod_congr rfl degree, Finset.prod_pow_eq_pow_sum,
      Finset.sum_card_fiberwise_eq_card_filter Finset.univ Q v]
    congr 1
    have htot : #(Finset.univ.filter fun σ : P.E s →+* ℂ ↦ v σ ∈ Q) +
        #(Finset.univ.filter fun σ : P.E s →+* ℂ ↦ v σ ∉ Q) = Module.finrank ℚ (P.E s) := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1),
        show (Finset.univ.filter fun σ : P.E s →+* ℂ ↦ v σ ∈ Q) ∪
            (Finset.univ.filter fun σ : P.E s →+* ℂ ↦ v σ ∉ Q) = Finset.univ by
          ext σ; simp [em],
        Finset.card_univ, NumberField.Embeddings.card]
    omega
  · let values (w : finPlacesAbove (P.E s) P.d) : 𝓞 (P.E s) := if w.val ∈ Q then 0 else 1
    obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal
      (fun (w w' : finPlacesAbove (P.E s) P.d) (h : w ≠ w') ↦ cop w w' (Subtype.val_injective.ne h)) values
    refine ⟨a, (mem _).2 (fun w hw ↦ ?_), fun j ↦ ?_⟩
    · simpa [values, hw] using ha ⟨w, (Finset.mem_filter.1 hw).1⟩
    · have hnotQ : v j.val ∉ Q := fun hm ↦ (Finset.mem_filter.1 hm).2 j rfl
      change a - 1 ∈ (v j.val).asIdeal
      simpa [values, hnotQ] using ha ⟨v j.val, above _⟩

end RamificationDichotomy

/-! ## §2. Unmarked Torsion Specialization, Unit Jacobian, and Formal Group at `p = P.d` -/

section AuxFormalGroup

open CategoryTheory AlgebraicGeometry CommRingCat New.MarkedFrame New.Variety
  ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel ERH.ThetaModel
open scoped MonoidalCategory

/-- Local helper: pointed étale chart yields integral tangent-action matrices compatibly with base
change (copied from `MarkedTorsionSpecialization.lean` without modifying it). -/
private lemma exists_lieMatrices_of_isEtaleChart_aux {S : Scheme.{0}} {O : Type} [Ring O]
    {A : Over S} [AddObj A] [ModuleObj O A] {B : CommRingCat} [IsLocalRing B]
    {V : A.left.Opens} {g : ℕ} {z : Fin g → Γ(A.left, V)}
    (hz : IsEtaleChart A.hom V z) (s : Spec B ⟶ S)
    (hzero : LandsIn (0 : Over.mk s ⟶ A).left V) :
    ∃ m : O → Matrix (Fin g) (Fin g) B,
      ∀ {C : CommRingCat} {t : Spec C ⟶ S} {φ : B ⟶ C}, Spec.map φ ≫ s = t →
      IsLieChart A t V z fun a : O ↦ (m a).map φ := by
  open TrivSqZeroExt Spec Matrix AddMonObj in
  have h_in {C : CommRingCat} {φ : B ⟶ C} : LandsIn (0 : Over.mk (map φ ≫ s) ⟶ A).left V :=
    hzero.comp _
  have h_univ_point (c : Fin g → Fin g ⊕ Fin g) :
      ∃ Y : Over.mk (map (ofHom (inlHom B (Fin g ⊕ Fin g → B))) ≫ s) ⟶ A,
        IsInfinitesimal (ofHom (fstHom B B (Fin g ⊕ Fin g → B)).toRingHom) Y ∧
          tangentCoords z Y = inr ∘ (Pi.single · 1) ∘ c :=
    (hz.existsUnique_tangentCoords_eq h_in isSqZeroExt_fstHom _ (by simp)).exists
  choose Y hY hY_coords using h_univ_point
  let b (c : O) : Fin g → Fin g ⊕ Fin g → B := snd ∘ tangentCoords z (c • (Y .inl + Y .inr))
  have h_coords_smul_add (c : O) {C C' : CommRingCat} {φ : B ⟶ C} {ψ : C ⟶ C'} [hψ : IsSqZeroExt ψ]
      {y y' : Over.mk (map φ ≫ s) ⟶ A} (hy : IsInfinitesimal ψ y) (hy' : IsInfinitesimal ψ y') :
      tangentCoords z (c • (y + y')) =
        fun k ↦ φ ∘ b c k ⬝ᵥ (tangentCoords z y ⊕ᵥ tangentCoords z y') := by
    let L : Fin g ⊕ Fin g → C := tangentCoords z y ⊕ᵥ tangentCoords z y'
    have h_univ : IsInfinitesimal (ofHom (fstHom B B _).toRingHom) (c • (Y .inl + Y .inr)) :=
      IsInfinitesimal.smul (by rw [IsInfinitesimal, comp_add, hY, hY, _root_.add_zero]) c
    have h_ker (v : Fin g ⊕ Fin g → C) : ψ (v ⬝ᵥ L) = 0 := by
      simp [L, dotProduct, IsEtaleChart.map_tangentCoords_eq_zero (z := z) h_in hy,
        IsEtaleChart.map_tangentCoords_eq_zero (z := z) h_in hy']
    algebraize [φ.hom]
    have h_mul_eq_zero (v v' : Fin g ⊕ Fin g → B) :
        Fintype.linearCombination B L v * Fintype.linearCombination B L v' = 0 :=
      hψ.mul_eq_zero (h_ker (φ ∘ v)) (h_ker (φ ∘ v'))
    let q : Over.mk (map φ ≫ s) ⟶ Over.mk (map (ofHom (inlHom B (Fin g ⊕ Fin g → B))) ≫ s) :=
      (Over.map s).map
        (specOver.map (liftEquivOfComm ⟨Fintype.linearCombination B L, h_mul_eq_zero⟩))
    have h_pull (c : Fin g → Fin g ⊕ Fin g) {x : Over.mk (map φ ≫ s) ⟶ A} (hx : IsInfinitesimal ψ x)
        (hL : tangentCoords z x = L ∘ c) : q ≫ Y c = x := by
      refine (hz.existsUnique_tangentCoords_eq h_in hψ (tangentCoords z x)
          (IsEtaleChart.map_tangentCoords_eq_zero (z := z) h_in hx)).unique
        ⟨(hY c).precomp q rfl (φ ≫ ψ) ?_, ?_⟩ ⟨hx, rfl⟩
      · exact hom_ext (RingHom.ext fun _ ↦ (map_add _ _ _).trans (add_eq_left.2 (h_ker _)))
      · simp [IsEtaleChart.tangentCoords_comp (z := z) h_in (hY c) q rfl, hY_coords, hL, funext_iff]
    have h_fst : ∀ k : Fin g, (tangentCoords z (c • Y .inl + c • Y .inr) k).fst = 0 := by
      simpa using IsEtaleChart.map_tangentCoords_eq_zero (z := z) h_in h_univ
    simpa [b, h_pull .inl hy rfl, h_pull .inr hy' rfl, lift, h_fst, funext_iff, comp_add] using!
      IsEtaleChart.tangentCoords_comp (z := z) h_in h_univ q rfl
  refine ⟨toCols₁ ∘ b, fun {C t φ} ht ↦ IsLieChart.of_isEtaleChart hz ?_ ?_ ?_⟩
  · intro C₁ φ₁ t₁ ht₁
    obtain rfl : map (φ ≫ φ₁) ≫ s = t₁ := by rw [map_comp_assoc, ht, ht₁]
    exact h_in
  · intro C₁ φ₁ t₁ ht₁ D ψ _ y hy a
    obtain rfl : map (φ ≫ φ₁) ≫ s = t₁ := by rw [map_comp_assoc, ht, ht₁]
    simpa [dotProduct] using! h_coords_smul_add a hy (comp_zero _)
  · intro C₁ φ₁ t₁ ht₁ D ψ _ y x hy hx
    obtain rfl : map (φ ≫ φ₁) ≫ s = t₁ := by rw [map_comp_assoc, ht, ht₁]
    have h_split : tangentCoords z ((1 : O) • (y + x)) =
        tangentCoords z ((1 : O) • (y + 0)) + tangentCoords z ((1 : O) • (0 + x)) := by
      simp only [h_coords_smul_add 1 hy hx, h_coords_smul_add 1 hy (comp_zero _),
        h_coords_smul_add 1 (comp_zero _) hx]
      simp [funext_iff, dotProduct]
    simpa using h_split

private lemma exists_lieChart_intertwiner_aux {S : Scheme.{0}} {V : Type} [FinComplexSpace V]
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] (u : Uniformisation A V)
    {O : Type} {d : ℕ} [Ring O] [ModuleObj O A]
    {F : O → V →L[ℂ] V} (hF : ∀ (a : O) (w : V), u.expMap (F a w) = a • u.expMap w) {𝒜 : Over S}
    [AddObj 𝒜] [ModuleObj O 𝒜] {s : Spec (CommRingCat.of ℂ) ⟶ S} {U : 𝒜.left.Opens}
    {z : Fin d → Γ(𝒜.left, U)} {m : O → Matrix (Fin d) (Fin d) ℂ}
    {p : (Over.map s).obj A ⟶ 𝒜} (h_lieChart : IsLieChart (ι := Fin d) 𝒜 s U z m)
    (h_bc : IsGroupBaseChange (R := O) s p) (hd : Module.finrank ℂ V = d) :
    ∃ D : V ≃ₗ[ℂ] Fin d → ℂ, ∀ a v, D (F a v) = Matrix.mulVec (m a) (D v) := by
  open TrivSqZeroExt Matrix Over AddMonObj PointFn in
  obtain ⟨h_hol₀, -⟩ := u.immersive 0
  obtain ⟨h_etale, h_chart⟩ := h_lieChart
  have h_jets : ∀ v : V, ∃ τ : Spec (CommRingCat.of (TrivSqZeroExt ℂ ℂ)) ⟶ A.left,
      IsJet (M := ℂ) (atGeneric u.expMap) 0 (.applyₗ v) τ :=
    fun v ↦ h_hol₀.exists_isJet (M := ℂ) (.applyₗ v)
  choose τ₀ jet using h_jets
  have τ₀_over (v : V) : τ₀ v ≫ A.hom = (specOver ℂ (TrivSqZeroExt ℂ ℂ)).hom := by
    simpa using (jet v).comp_base_eq fun w ↦ (u.expMap w).w
  let τ (v : V) : specOver ℂ (TrivSqZeroExt ℂ ℂ) ⟶ A := homMk (τ₀ v) (τ₀_over v)
  have zero_p : (AddMonObj.zero (X := A)).left ≫ p.left = s ≫ (AddMonObj.zero (X := 𝒜)).left := by
    have h_comp_zero := h_bc.pullSection_comp 0
    rw [map_zero] at h_comp_zero; simpa [Hom.zero_def] using h_comp_zero
  have zero_mem : LandsIn (s ≫ (AddMonObj.zero (X := 𝒜)).left) U := by
    simpa [Hom.zero_def] using (h_chart (Spec.map_id _ =≫ s)).left
  have h_infinitesimal (v : V) :
      IsInfinitesimal (ofHom (fstHom ℂ ℂ ℂ).toRingHom) (h_bc.pointEquiv (τ v)) := by
    refine OverMorphism.ext (((jet v).fst_comp =≫ _).trans ?_)
    simp [zero_p, Hom.zero_def, ← Spec.map_comp_assoc, ← ofHom_comp]
  let D₀ : V →ₗ[ℂ] Fin d → ℂ := LinearMap.pi fun j ↦
    (fderiv ℂ (fun w ↦ PointFn.ofSection (z j) _ (atGeneric u.expMap w ≫ p.left)) 0).toLinearMap
  have dv_eq (v : V) : tangentCoords z (h_bc.pointEquiv (τ v)) = inr ∘ D₀ v := by
    simp [isRegularOn_ofSection _ _, tangentCoords, τ, zero_p, D₀, (jet v).comp_hom _ U,
      IsGroupBaseChange.pointEquiv, zero_mem, funext_iff, Hom.zero_def, algebraMap_eq_inl]
  have D₀_inj : Function.Injective D₀ := by
    obtain ⟨-, h_imm_p⟩ := u.isHolomorphicImmersionAt_of_isPullback h_bc.isPullback 0
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ h_imm_p v ?_
    have h_coords_zero : tangentCoords z (h_bc.pointEquiv (τ v)) = 0 := by simp [dv_eq, hv]
    have τ_zero : h_bc.pointEquiv (τ v) = 0 :=
      h_etale.eq_zero_of_tangentCoords_eq_zero (h_chart rfl).left (h_infinitesimal v) h_coords_zero
    have const : τ₀ v ≫ p.left =
        specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ atGeneric u.expMap 0 ≫ p.left := by
      refine (congrArg CommaMorphism.left τ_zero).trans ?_
      simp [zero_p, Hom.zero_def]
    have h_jet_p : IsJet (M := ℂ) (atGeneric u.expMap · ≫ p.left) 0 (.applyₗ v) (τ₀ v ≫ p.left) :=
      (jet v).comp_hom p.left
    rwa [const] at h_jet_p
  let D : V ≃ₗ[ℂ] Fin d → ℂ := D₀.linearEquivOfInjective D₀_inj (by simpa using hd)
  have τ_F (a : O) (v : V) : τ (F a v) = a • τ v := by
    have h_jet_F :
        IsJet (M := ℂ) (atGeneric u.expMap) (F a 0) (.applyₗ (F a v)) (τ₀ (F a v)) := by
      simpa using jet (F a v)
    have chain : IsJet (fun w ↦ atGeneric u.expMap (F a w)) 0 (.applyₗ v) (τ₀ (F a v)) :=
      (isJet_comp_iff (F a).hasFDerivAt (u.immersive (F a 0)).1).mpr h_jet_F
    refine OverMorphism.ext (chain.unique ?_)
    simpa [hF, ← comp_left] using (jet v).comp_hom (τ := (τ v).left) (a • 𝟙 A).left
  have D_F (a : O) (v : V) : D (F a v) = m a *ᵥ D v := by
    obtain ⟨h_act, -⟩ := (h_chart rfl).right (h_infinitesimal v)
    have hD_apply (w : V) : D w = D₀ w := rfl
    simpa [dv_eq, mulVec_eq_sum, snd_sum, ← map_smul, ← τ_F, funext_iff, hD_apply,
      algebraMap_eq_inl] using congrArg (fun c ↦ snd ∘ c) (h_act a)
  exact ⟨D, D_F⟩

private theorem exists_adelic_injection_aux {E G : Type} [Field E] [CMType E] [WeilData E]
    [AddCommGroup G] [Module (𝓞 E) G]
    (e : (InfinitePlace E × Unit → ℂ) →+ G)
    (ker : ∀ z, e z = 0 ↔ z ∈ realLattice E Unit)
    (cm : ∀ (a : 𝓞 E) z, e (fun i ↦ Φ i.1 (a : E) * z i) = a • e z) :
    ∃ f : AdelicTorsion E Unit →ₗ[𝓞 E] G, Function.Injective f := by
  let label : (Unit → E) →ₗ[𝓞 E] AdelicTorsion E Unit :=
    torsionClass.comp (finiteImage.restrictScalars (𝓞 E))
  let point : (Unit → E) →ₗ[𝓞 E] G := {
    __ := e.comp realImageHom
    map_smul' a γ := by
      change e (realImage ((a : E) • γ)) = a • e (realImage γ)
      rw [← cm]
      exact congrArg e (funext (realImage_smul_apply γ _)) }
  have surj : Function.Surjective label := fun t ↦
    denseRange_finiteImage.exists_mem_open (isOpen_preimage_torsionClass {t}) (Quot.exists_rep t)
  have same : label.ker = point.ker := by
    ext γ
    change torsionClass (finiteImage γ) = 0 ↔ e (realImage γ) = 0
    rw [ker, mem_realLattice, torsionClass_eq_zero]
    exact ⟨fun h ↦ ⟨γ, h, rfl⟩, fun ⟨δ, hδ, he⟩ ↦ injective_realImageHom he ▸ hδ⟩
  let eqv := (label.quotKerEquivOfSurjective surj).symm ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ same) ≪≫ₗ point.quotKerEquivRange
  exact ⟨point.range.subtype.comp eqv.toLinearMap, Subtype.val_injective.comp eqv.injective⟩

private theorem isUnit_tangent_of_congruence_aux {E : Type} [Field E] [CMType E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {A : Over (Spec (of (embValRing (p := p))))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    {A' : Over (Spec (of ℂ))} [AddObj A'] [ModuleObj (𝓞 E) A']
    {j : (Over.map (specMap (algebraMap (embValRing (p := p)) ℂ))).obj A' ⟶ A}
    (H : IsGroupBaseChange (R := 𝓞 E) _ j) (u : Uniformisation A' (InfinitePlace E × Unit → ℂ))
    (cm : ∀ (a : 𝓞 E) z, u.expMap (fun i ↦ Φ i.1 (a : E) * z i) = a • u.expMap z)
    {V : A.left.Opens} {z : Fin (Fintype.card (InfinitePlace E)) → Γ(A.left, V)}
    {m : 𝓞 E → Matrix (Fin (Fintype.card (InfinitePlace E))) (Fin (Fintype.card (InfinitePlace E))) (embValRing (p := p))}
    (hc : IsLieChart A (specMap (algebraMap (embValRing (p := p)) ℂ)) V z
      (fun a ↦ (m a).map (algebraMap (embValRing (p := p)) ℂ)))
    {a : 𝓞 E} (ha : ∀ i : InfinitePlace E, a - 1 ∈ (placeOfEmb (ιₚ.comp (Φ i))).asIdeal) :
    IsUnit (m a) := by
  let F (r : 𝓞 E) := (Matrix.diagonal fun i : InfinitePlace E × Unit ↦ Φ i.1 (r : E)).mulVecLin
  have hF (r : 𝓞 E) (z : InfinitePlace E × Unit → ℂ) : u.expMap ((F r).toContinuousLinearMap z) = r • u.expMap z := by
    rw [← cm]; exact congrArg u.expMap (funext (Matrix.mulVec_diagonal _ z))
  obtain ⟨C, hC⟩ := exists_lieChart_intertwiner_aux u hF hc H (by simp)
  let B := (m a).map (algebraMap (embValRing (p := p)) ℂ)
  have conj : C.toLinearMap.comp ((F a).comp C.symm.toLinearMap) = B.mulVecLin := by
    apply LinearMap.ext; intro v; change C (F a (C.symm v)) = _; simpa using hC a (C.symm v)
  have det : ((m a).det : ℂ) = ∏ i : InfinitePlace E, Φ i (a : E) := by
    change algebraMap (embValRing (p := p)) ℂ (m a).det = _
    rw [RingHom.map_det]
    change B.det = _
    rw [← LinearMap.det_toLin', Matrix.toLin'_apply', ← conj, LinearMap.det_conj]
    change LinearMap.det (Matrix.diagonal fun i : InfinitePlace E × Unit ↦ Φ i.1 (a : E)).mulVecLin = _
    rw [← Matrix.toLin'_apply', LinearMap.det_toLin', Matrix.det_diagonal]
    exact Fintype.prod_equiv (Equiv.prodPUnit _) _ _ fun _ ↦ rfl
  have unit (i : InfinitePlace E) : ‖ιₚ (Φ i (a : E))‖ = 1 := by
    apply (norm_ringOfIntegers_le (ιₚ.comp (Φ i)) a).eq_of_not_lt
    intro h
    have hmem := (mem_placeOfEmb (ιₚ.comp (Φ i)) a).mpr h
    have h1 := (placeOfEmb (ιₚ.comp (Φ i))).asIdeal.sub_mem hmem (ha i)
    exact (placeOfEmb (ιₚ.comp (Φ i))).isPrime.one_notMem (by simp at h1)
  apply (m a).isUnit_iff_isUnit_det.mpr
  by_contra hn
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, Valuation.mem_maximalIdeal_iff] at hn
  change ‖ιₚ ((m a).det : ℂ)‖ < 1 at hn
  simp [det, map_prod, norm_prod, unit] at hn

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable {P : Parameters k} {s : ℕ} [PadicPlace P.d]

/-- **Auxiliary-prime unmarked ideal-torsion specialization at `p = P.d`:**
replaces `MarkedTorsionSpecialization.unmarked_torsion_points` at `p = P.d` via
`aux_unmarkedIdeal_data P s`, giving `P.d ^ ([P.E s : ℚ] - auxOrbitHeight P s)` distinct
`P.d`-torsion points on the special fibre! -/
theorem aux_unmarked_torsion_points
    {A : Over (Spec (of (embValRing (p := P.d))))} [IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
    {A' : Over (Spec (of ℂ))} [AddObj A'] [ModuleObj (𝓞 (P.E s)) A']
    {j : (Over.map (ValuativeArc.genericPt (O := embValRing (p := P.d)))).obj A' ⟶ A}
    (H : IsGroupBaseChange (R := 𝓞 (P.E s)) _ j)
    (u : Uniformisation A' (P.Φ s × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E s) Unit)
    (cm : ∀ (a : 𝓞 (P.E s)) z, u.expMap (fun i ↦ Φ i.1 (a : P.E s) * z i) = a • u.expMap z)
    {V : A.left.Opens} {z : P.Φ s → Γ(A.left, V)} (hz : IsEtaleChart A.hom V z)
    (hzero : LandsIn (0 : 𝟙_ (Over (Spec (of (embValRing (p := P.d))))) ⟶ A).left V)
    {κ : Type} [Field κ] (b : embValRing (p := P.d) →+* κ) :
    let B := (Over.pullback (specMap b)).obj A
    Nonempty (Fin (P.d ^ (Module.finrank ℚ (P.E s) - auxOrbitHeight P s)) ↪
      {x : specOver κ κ ⟶ B // x ≫ (P.d • 𝟙 B) = 0}) := by
  let B := (Over.pullback (specMap b)).obj A
  let hB := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (specMap b) (A := A)
  let J := unmarkedIdeal (P.E s) P.d
  obtain ⟨hN, hp, a, ha, hcong⟩ := aux_unmarkedIdeal_data P s
  have ne : J ≠ ⊥ := fun h ↦ (Nat.cast_ne_zero.mpr P.d_prime.ne_zero : (P.d : 𝓞 (P.E s)) ≠ 0)
    (by simpa only [show unmarkedIdeal (P.E s) P.d = ⊥ from h, Submodule.mem_bot] using hp)
  let U := uniformisationOfComplexFibre H u
  obtain ⟨f, hf⟩ := exists_adelic_injection_aux U.expMap (fun z ↦ by
    rw [← U.eq_zero_iff]; change z ∈ u.lattice ↔ _; rw [lat])
    (uniformisationOfComplexFibre_smul H u _ cm)
  let T := Submodule.torsionBySet (𝓞 (P.E s)) (AdelicTorsion (P.E s) Unit) J
  have card : Nat.card T = P.d ^ (Module.finrank ℚ (P.E s) - auxOrbitHeight P s) := by
    change Nat.card (Submodule.torsionBySet (𝓞 (P.E s)) (AdelicTorsion (P.E s) Unit) J) = _
    rw [card_torsionBySet_adelicTorsion ne, Fintype.card_unique, pow_one]
    exact hN
  let lab := (Nat.equivFinOfCardPos (α := T) (card ▸ pow_ne_zero _ P.d_prime.ne_zero)).trans
    (finCongr card)
  let into : T ↪ Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (of (embValRing (p := P.d))))) ⟶ A) J := {
    toFun x := ⟨f x, (Submodule.mem_torsionBySet_iff _ _).mpr fun r ↦ by
      rw [← map_smul, (Submodule.mem_torsionBySet_iff _ _).mp x.property r, map_zero]⟩
    inj' := fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)) }
  let z' := z ∘ (Fintype.equivFin (P.Φ s)).symm
  obtain ⟨m, hm⟩ := exists_lieMatrices_of_isEtaleChart_aux (O := 𝓞 (P.E s))
    (hz.reindex (Fintype.equivFin (P.Φ s)).symm) (𝟙 _) hzero
  have lie : IsLieChart A (𝟙 _) V z' m := by simpa using hm (φ := 𝟙 _) (by simp)
  have hu' : IsUnit (m a) := by
    apply isUnit_tangent_of_congruence_aux (j := j) H u cm
      (hm (φ := ofHom (algebraMap (embValRing (p := P.d)) ℂ)) (Category.comp_id _))
    exact fun v ↦ hcong ((cmFieldWord_markEquiv (P.E s) P.d).symm v)
  let red := CMGoodReduction.idealTorsionSpecialization lie ha hu' hp b hB
  let τ : specOver κ κ ≅ 𝟙_ (Over (Spec (of κ))) := Over.isoMk (Iso.refl _) (by simp [specOver])
  let trans : {x : 𝟙_ (Over (Spec (of κ))) ⟶ B // x ≫ (P.d • 𝟙 B) = 0} ↪
      {x : specOver κ κ ⟶ B // x ≫ (P.d • 𝟙 B) = 0} :=
    ⟨fun x ↦ ⟨τ.hom ≫ x.val, by rw [Category.assoc, x.property, comp_zero]⟩,
      fun x y h ↦ Subtype.ext ((cancel_epi τ.hom).mp (congrArg Subtype.val h))⟩
  exact ⟨lab.symm.toEmbedding.trans (into.trans (red.trans trans))⟩

/-- **Pairwise mod-`𝔪` separation of ALL marked CM-type embeddings `Φ τ` at `p = P.d` (ZERO `hu`!):**
even though `P.E s / ℚ` is ramified above `(P.δ)`, the CM-type embeddings `{Φ τ | τ : P.Φ s}` restrict
injectively to the unramified subfield `k(ζ_{q₁})` (`P.d ∤ discr k` and `P.d ∤ P.q₁ s`), hence are
pairwise distinct modulo `𝔪_{ℂ_[P.d]}` on `𝓞 (P.E s)`! -/
theorem exists_sep_norm_eq_one_at_d {τ₁ τ₂ : P.Φ s} (hne : τ₁ ≠ τ₂) :
    ∃ a : 𝓞 (P.E s), ‖ιₚ (Φ τ₁ (a : P.E s)) - ιₚ (Φ τ₂ (a : P.E s))‖ = 1 := by
  by_cases hrow : P.placeRow s τ₁ = P.placeRow s τ₂
  · -- Same real place of `k` ⇒ distinct `P.q₁ s`-th roots of unity `Φ τ₁ (P.ζ s) ≠ Φ τ₂ (P.ζ s)`!
    have hcoord_ne : P.placeCoord s τ₁ ≠ P.placeCoord s τ₂ := fun hc ↦
      hne (P.placeRow_placeCoord_injective s (Prod.ext hrow hc))
    refine ⟨zetaInt P s, ?_⟩
    have hle1 : ‖ιₚ (Φ τ₁ (P.ζ s)) - ιₚ (Φ τ₂ (P.ζ s))‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        (norm_ringOfIntegers_le (ιₚ.comp (Φ τ₁)) (zetaInt P s))
        (by rw [norm_neg]; exact norm_ringOfIntegers_le (ιₚ.comp (Φ τ₂)) (zetaInt P s)))
    apply le_antisymm hle1
    by_contra hlt1; push Not at hlt1
    have hq1_pos : 0 < P.q₁ s := NeZero.pos (P.q₁ s)
    have hprim := P.isPrimitiveRoot_zetaC s
    have hne_z : Φ τ₁ (P.ζ s) ≠ Φ τ₂ (P.ζ s) := by
      rw [P.phi_zeta_eq_zetaC_pow s τ₁, P.phi_zeta_eq_zetaC_pow s τ₂]
      intro heq
      have hval := hprim.injOn_pow (Finset.mem_coe.2 (Finset.mem_range.2 (ZMod.val_lt _)))
        (Finset.mem_coe.2 (Finset.mem_range.2 (ZMod.val_lt _))) heq
      exact hcoord_ne (Units.ext ((ZMod.val_injective (P.q₁ s)) hval))
    have hpow1 : Φ τ₁ (P.ζ s) ^ P.q₁ s = 1 := by
      rw [← map_pow, (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one, map_one]
    have hpow2 : Φ τ₂ (P.ζ s) ^ P.q₁ s = 1 := by
      rw [← map_pow, (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one, map_one]
    have hz2_ne : Φ τ₂ (P.ζ s) ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hq1_pos.ne'] at hpow2; exact zero_ne_one hpow2
    have hratio_pow : (Φ τ₁ (P.ζ s) * (Φ τ₂ (P.ζ s))⁻¹) ^ P.q₁ s = 1 := by
      rw [mul_pow, inv_pow, hpow1, hpow2, inv_one, mul_one]
    have hratio_ne1 : Φ τ₁ (P.ζ s) * (Φ τ₂ (P.ζ s))⁻¹ ≠ 1 := fun h ↦ hne_z (eq_of_mul_inv_eq_one h)
    obtain ⟨a, ha_lt, ha_eq⟩ : ∃ a < P.q₁ s, Φ τ₁ (P.ζ s) * (Φ τ₂ (P.ζ s))⁻¹ = P.zetaC s ^ a := by
      have hmem_fin : Φ τ₁ (P.ζ s) * (Φ τ₂ (P.ζ s))⁻¹ ∈
          (Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i) := by
        have hcard : ((Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i)).card = P.q₁ s := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro i hi j hj hij; exact hprim.injOn_pow hi hj hij
        have hpoly_ne : (Polynomial.X ^ P.q₁ s - Polynomial.C (1 : ℂ) : Polynomial ℂ) ≠ 0 :=
          Polynomial.X_pow_sub_C_ne_zero hq1_pos (1 : ℂ)
        have hsub : ((Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i)).val ⊆
            (Polynomial.X ^ P.q₁ s - Polynomial.C (1 : ℂ) : Polynomial ℂ).roots := by
          intro x hx
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (show x ∈ (Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i) from hx)
          rw [Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot]
          simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          rw [pow_right_comm, hprim.pow_eq_one, one_pow, sub_self]
        have hle_deg : (Polynomial.X ^ P.q₁ s - Polynomial.C (1 : ℂ) : Polynomial ℂ).roots.card ≤
            ((Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i)).val.card := by
          change _ ≤ ((Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i)).card
          rw [hcard]; exact (Polynomial.card_roots' _).trans (by rw [Polynomial.natDegree_X_pow_sub_C])
        have heq_mset : ((Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i)).val =
            (Polynomial.X ^ P.q₁ s - Polynomial.C (1 : ℂ) : Polynomial ℂ).roots :=
          Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (Finset.nodup _)).2 hsub) hle_deg
        change _ ∈ ((Finset.range (P.q₁ s)).image (fun i ↦ P.zetaC s ^ i)).val
        rw [heq_mset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hratio_pow, sub_self]
      obtain ⟨a, ha_range, ha⟩ := Finset.mem_image.1 hmem_fin
      exact ⟨a, Finset.mem_range.1 ha_range, ha.symm⟩
    have ha_pos : 0 < a := by
      by_contra h0; have : a = 0 := by omega
      subst this; rw [pow_zero] at ha_eq; exact hratio_ne1 ha_eq
    have hq1_gt1 : 1 < P.q₁ s := by
      have := Nat.le_of_dvd hq1_pos (P.dvd_18480.mul_right _); omega
    have hprod : ∏ j ∈ Finset.range (P.q₁ s - 1), (1 - P.zetaC s ^ (j + 1)) = (P.q₁ s : ℂ) := by
      obtain ⟨n, hn⟩ : ∃ n, P.q₁ s = n + 1 := ⟨P.q₁ s - 1, by omega⟩
      have hpr : IsPrimitiveRoot (P.zetaC s) (n + 1) := by rwa [← hn]
      have h1 := hpr.prod_one_sub_pow_eq_order
      rw [hn, Nat.add_sub_cancel]; exact_mod_cast h1
    have hfac : (1 - P.zetaC s ^ a) *
        (∏ j ∈ (Finset.range (P.q₁ s - 1)).erase (a - 1), (1 - P.zetaC s ^ (j + 1))) = (P.q₁ s : ℂ) := by
      have h1 := Finset.mul_prod_erase (Finset.range (P.q₁ s - 1))
        (fun j ↦ 1 - P.zetaC s ^ (j + 1)) (Finset.mem_range.2 (by omega : a - 1 < P.q₁ s - 1))
      rw [show a - 1 + 1 = a by omega] at h1; exact h1.trans hprod
    have hζ_int : IsIntegral ℤ (P.zetaC s) := IsIntegral.of_pow hq1_pos (hprim.pow_eq_one ▸ isIntegral_one)
    have hz2_inv_int : IsIntegral ℤ ((Φ τ₂ (P.ζ s))⁻¹) := by
      have h1 : (Φ τ₂ (P.ζ s))⁻¹ = (Φ τ₂ (P.ζ s)) ^ (P.q₁ s - 1) := by
        apply mul_left_cancel₀ hz2_ne
        rw [mul_inv_cancel₀ hz2_ne, ← pow_succ', Nat.sub_add_cancel hq1_pos, hpow2]
      rw [h1]; exact ((zetaInt P s).2.map (Φ τ₂).toIntAlgHom).pow _
    let c : ℂ := -(Φ τ₂ (P.ζ s))⁻¹ * ∏ j ∈ (Finset.range (P.q₁ s - 1)).erase (a - 1), (1 - P.zetaC s ^ (j + 1))
    have hc_eq : (Φ τ₁ (P.ζ s) - Φ τ₂ (P.ζ s)) * c = (P.q₁ s : ℂ) := by
      dsimp only [c]
      calc (Φ τ₁ (P.ζ s) - Φ τ₂ (P.ζ s)) * (-(Φ τ₂ (P.ζ s))⁻¹ *
            ∏ j ∈ (Finset.range (P.q₁ s - 1)).erase (a - 1), (1 - P.zetaC s ^ (j + 1)))
          = (1 - Φ τ₁ (P.ζ s) * (Φ τ₂ (P.ζ s))⁻¹) *
            ∏ j ∈ (Finset.range (P.q₁ s - 1)).erase (a - 1), (1 - P.zetaC s ^ (j + 1)) := by
              field_simp [hz2_ne]; ring
        _ = (1 - P.zetaC s ^ a) *
            ∏ j ∈ (Finset.range (P.q₁ s - 1)).erase (a - 1), (1 - P.zetaC s ^ (j + 1)) := by rw [ha_eq]
        _ = (P.q₁ s : ℂ) := hfac
    have hc_int : IsIntegral ℤ c :=
      hz2_inv_int.neg.mul (IsIntegral.prod _ fun j _ ↦ isIntegral_one.sub (hζ_int.pow _))
    have hnorm_q1 : ‖(P.q₁ s : ℂ_[P.d])‖ = 1 := (P.coprime_q₁_d s).symm.norm_natCast_eq_one ℂ_[P.d]
    have hlt_q1 : ‖(P.q₁ s : ℂ_[P.d])‖ < 1 := by
      rw [show (P.q₁ s : ℂ_[P.d]) = ιₚ (P.q₁ s : ℂ) by simp, ← hc_eq, map_mul, map_sub, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_isIntegral ιₚ hc_int)).trans_lt hlt1
    linarith
  · -- Distinct real places of `k` ⇒ separated by `𝓞 k` since `P.d ∤ discr k`!
    have hnot_discr : ¬(P.d : ℤ) ∣ NumberField.discr k :=
      auxPrime_not_dvd_discr_k_of_coprime_q₀ P (parameters_d_sq_eq_one_and_pow_ne_neg_one P).2.2
    let A : ValuationSubring ℂ_[P.d] := (NormedField.valuation (K := ℂ_[P.d])).valuationSubring
    have hA_iff (z : ℂ_[P.d]) : A.valuation z < 1 ↔ ‖z‖ < 1 := by
      have h_eqv := (NormedField.valuation (K := ℂ_[P.d])).isEquiv_valuation_valuationSubring
      rw [← not_le, ← map_one A.valuation, ← h_eqv 1 z, map_one, not_le, NormedField.valuation_apply]
      exact Iff.rfl
    have hA : A.valuation (P.d : ℂ_[P.d]) < 1 := by
      rw [hA_iff, norm_p_eq_inv]; exact inv_lt_one_of_one_lt₀ (mod_cast P.d_prime.one_lt)
    have hex_b : ∃ b : 𝓞 k, ¬‖ιₚ ((P.placeRow s τ₁).embedding (b : k)) -
        ιₚ ((P.placeRow s τ₂).embedding (b : k))‖ < 1 := by
      by_contra! hall
      have heq_emb : ιₚ.comp (P.placeRow s τ₁).embedding = ιₚ.comp (P.placeRow s τ₂).embedding :=
        ringHom_eq_of_valuation_sub_lt_one_of_not_dvd_discr hA hnot_discr fun b ↦
          (hA_iff _).2 (hall b)
      have hemb_eq : (P.placeRow s τ₁).embedding = (P.placeRow s τ₂).embedding :=
        RingHom.ext fun x ↦ ιₚ.injective (RingHom.congr_fun heq_emb x)
      exact hrow (by rw [← InfinitePlace.mk_embedding (P.placeRow s τ₁),
        ← InfinitePlace.mk_embedding (P.placeRow s τ₂), hemb_eq])
    obtain ⟨b, hb⟩ := hex_b
    refine ⟨algebraMap (𝓞 k) (𝓞 (P.E s)) b, ?_⟩
    have h1 : Φ τ₁ ((algebraMap (𝓞 k) (𝓞 (P.E s)) b : 𝓞 (P.E s)) : P.E s) =
        (P.placeRow s τ₁).embedding (b : k) :=
      RingHom.congr_fun (P.placeRow_embedding s τ₁).symm (b : k)
    have h2 : Φ τ₂ ((algebraMap (𝓞 k) (𝓞 (P.E s)) b : 𝓞 (P.E s)) : P.E s) =
        (P.placeRow s τ₂).embedding (b : k) :=
      RingHom.congr_fun (P.placeRow_embedding s τ₂).symm (b : k)
    rw [h1, h2]
    have hle1 : ‖ιₚ ((P.placeRow s τ₁).embedding (b : k)) - ιₚ ((P.placeRow s τ₂).embedding (b : k))‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        (norm_ringOfIntegers_le (ιₚ.comp (P.placeRow s τ₁).embedding) b)
        (by rw [norm_neg]; exact norm_ringOfIntegers_le (ιₚ.comp (P.placeRow s τ₂).embedding) b))
    exact le_antisymm hle1 (not_lt.1 hb)

/-- **Unit Jacobian from 1-dimensional per-mark primitivity at `p = P.d` (ZERO `hu`!):**
even though `P.E s / ℚ` is ramified above `(P.δ)`, `exists_sep_norm_eq_one_at_d` separates all
`Φ τ` mod `𝔪_{ℂ_[P.d]}`, forcing `‖det (D T₀)‖ = 1` from `htan` + `hprim`! -/
theorem norm_det_eq_one_of_primitive_eigenvectors_at_d
    (T₀ : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
    (hT₀ : ∀ τ, constantCoeff (T₀ τ) = 0)
    (hend₀ : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s),
      ∃ G : MvPowerSeries (P.Φ s) (valRingCp P.d),
        rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T₀ τ) = (seriesToCp G).subst T₀)
    (htan : ∀ i j : P.Φ s, ‖coeff (Finsupp.single j 1) (T₀ i)‖ ≤ 1)
    (hprim : ∀ τ : P.Φ s, ∃ i : P.Φ s, ‖coeff (Finsupp.single τ 1) (T₀ i)‖ = 1) :
    ‖(Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (T₀ i)).det‖ = 1 := by
  let κ := IsLocalRing.ResidueField (valRingCp P.d)
  let res : valRingCp P.d →+* κ := IsLocalRing.residue (valRingCp P.d)
  have hres_ker (y : valRingCp P.d) : res y = 0 ↔ ‖(y : ℂ_[P.d])‖ < 1 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnit_integer_iff_norm_eq_one]
    exact ⟨fun hne ↦ lt_of_le_of_ne y.property hne, fun hlt ↦ hlt.ne⟩
  let M_lin : Matrix (P.Φ s) (P.Φ s) (valRingCp P.d) :=
    Matrix.of fun i j ↦ ⟨coeff (Finsupp.single j 1) (T₀ i), htan i j⟩
  have hM_det_val : ((M_lin.det : valRingCp P.d) : ℂ_[P.d]) =
      (Matrix.of fun i j : P.Φ s ↦ coeff (Finsupp.single j 1) (T₀ i)).det :=
    RingHom.map_det (valRingCp P.d).subtype M_lin
  have hcoeff1_subst (G : MvPowerSeries (P.Φ s) (valRingCp P.d)) (τ : P.Φ s) :
      coeff (Finsupp.single τ 1) ((seriesToCp G).subst T₀) =
        ∑ k : P.Φ s, ((coeff (Finsupp.single k 1) G : valRingCp P.d) : ℂ_[P.d]) *
          coeff (Finsupp.single τ 1) (T₀ k) := by
    have hsub := hasSubst_of_constantCoeff_zero hT₀
    rw [MvPowerSeries.coeff_subst hsub]
    have hsupp_zero (d : P.Φ s →₀ ℕ) (hd : d ∉ (Finset.univ.image (fun k : P.Φ s ↦ Finsupp.single k 1) : Finset (P.Φ s →₀ ℕ))) :
        coeff d (seriesToCp G) • coeff (Finsupp.single τ 1) (d.prod fun k n ↦ T₀ k ^ n) = 0 := by
      suffices h0 : coeff (Finsupp.single τ 1) (d.prod fun k n ↦ T₀ k ^ n) = 0 by rw [h0, smul_zero]
      by_cases hd0 : d = 0
      · subst hd0; simp [coeff_one]
      · have hdeg2 : 2 ≤ d.degree := by
          by_contra hlt
          have hdeg1 : d.degree = 1 := le_antisymm (by omega) (Nat.pos_of_ne_zero fun h ↦ hd0 (Finsupp.ext fun k ↦ by
            by_contra hk; simp only [Finsupp.coe_zero, Pi.zero_apply] at hk
            have hle : d k ≤ d.degree := by
              rw [Finsupp.degree_apply]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hk)
            omega))
          obtain ⟨m, hm⟩ : ∃ m, d m ≠ 0 := by by_contra! h; exact hd0 (Finsupp.ext h)
          have hle : d m ≤ d.degree := by
            rw [Finsupp.degree_apply]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hm)
          have hdm1 : d m = 1 := by omega
          have hd_eq : d = Finsupp.single m 1 := Finsupp.ext fun k ↦ by
            by_cases hkm : k = m
            · subst hkm; simp [hdm1]
            · rw [Finsupp.single_eq_of_ne hkm]
              by_contra hk0
              have hpair : ({m, k} : Finset (P.Φ s)) ⊆ d.support := by
                intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                rcases hr with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr ‹_›
              have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ d x) hpair (fun _ _ _ ↦ Nat.zero_le _)
              rw [Finset.sum_pair (Ne.symm hkm)] at hsum
              have : d.degree = ∑ x ∈ d.support, d x := Finsupp.degree_apply d; omega
          exact hd (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hd_eq.symm⟩)
        have hprod_deg (e : P.Φ s →₀ ℕ) : ∀ (b : P.Φ s →₀ ℕ), b.degree < e.degree →
            coeff b (e.prod fun k n ↦ T₀ k ^ n) = 0 := by
          induction e using Finsupp.induction_linear with
          | zero => intro b hb; simp at hb
          | single k n =>
            intro b hb
            have hps_kn : ((Finsupp.single k n).prod fun j m ↦ T₀ j ^ m) = T₀ k ^ n :=
              Finsupp.prod_single_index (pow_zero _)
            rw [hps_kn]; rw [Finsupp.degree_single] at hb; clear hps_kn hd hd0 hdeg2
            induction n generalizing b with
            | zero => omega
            | succ n ihn =>
              rw [pow_succ, coeff_mul]; refine Finset.sum_eq_zero fun y hy ↦ ?_
              have hydeg : y.1.degree + y.2.degree = b.degree := by
                rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hy]
              by_cases hy2 : y.2 = 0
              · rw [hy2, coeff_zero_eq_constantCoeff_apply, hT₀ k, mul_zero]
              · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hy2
                have hge1 : 1 ≤ y.2.degree := by
                  rw [Finsupp.degree_apply]
                  have hle1 := Finset.single_le_sum (f := fun x ↦ y.2 x) (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
                  have hj_pos : 1 ≤ y.2 j := Nat.pos_of_ne_zero (by simpa using hj)
                  omega
                rw [ihn y.1 (by omega), zero_mul]
          | add e₁ e₂ ih₁ ih₂ =>
            intro b hb
            rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), coeff_mul]
            rw [map_add Finsupp.degree] at hb
            refine Finset.sum_eq_zero fun y hy ↦ ?_
            have hydeg : y.1.degree + y.2.degree = b.degree := by
              rw [← map_add Finsupp.degree, Finset.HasAntidiagonal.mem_antidiagonal.1 hy]
            by_cases h1 : y.1.degree < e₁.degree
            · rw [ih₁ y.1 h1, zero_mul]
            · rw [ih₂ y.2 (by omega), mul_zero]
        exact hprod_deg d (Finsupp.single τ 1) (by rw [Finsupp.degree_single]; omega)
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image (fun k : P.Φ s ↦ Finsupp.single k 1))
      fun d hd ↦ by by_contra hnot; exact hd (hsupp_zero d hnot)]
    rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ Finsupp.single_left_injective one_ne_zero h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hps : ((Finsupp.single k 1).prod fun j n ↦ T₀ j ^ n) = T₀ k := by
      have h1 : ((Finsupp.single k 1).prod fun j n ↦ T₀ j ^ n) = T₀ k ^ 1 :=
        Finsupp.prod_single_index (pow_zero _)
      rw [h1, pow_one]
    rw [hps, smul_eq_mul]; rfl
  let χ (τ : P.Φ s) (a : 𝓞 (P.E s)) : κ :=
    res ⟨ιₚ (Φ τ (a : P.E s)), norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) a⟩
  have heig (a : 𝓞 (P.E s)) :
      ∃ D : Matrix (P.Φ s) (P.Φ s) κ, ∀ i τ : P.Φ s,
        ∑ k : P.Φ s, D i k * res (M_lin k τ) = χ τ a * res (M_lin i τ) := by
    choose G hG using hend₀ a
    refine ⟨Matrix.of fun i k ↦ res (coeff (Finsupp.single k 1) (G i)), fun i τ ↦ ?_⟩
    have h1 := congrArg (coeff (Finsupp.single τ 1)) (hG i)
    have hps_a : ((Finsupp.single τ 1).prod fun σ n ↦ ιₚ (Φ σ (a : P.E s)) ^ n) = ιₚ (Φ τ (a : P.E s)) := by
      have h : ((Finsupp.single τ 1).prod fun σ n ↦ ιₚ (Φ σ (a : P.E s)) ^ n) = ιₚ (Φ τ (a : P.E s)) ^ 1 :=
        Finsupp.prod_single_index (pow_zero _)
      rw [h, pow_one]
    rw [coeff_rescale, hps_a, hcoeff1_subst (G i) τ] at h1
    have hval : (∑ k : P.Φ s, coeff (Finsupp.single k 1) (G i) * M_lin k τ) =
        ⟨ιₚ (Φ τ (a : P.E s)), norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) a⟩ * M_lin i τ := by
      apply Subtype.ext
      exact (map_sum (valRingCp P.d).subtype (fun k ↦ coeff (Finsupp.single k 1) (G i) * M_lin k τ) Finset.univ).trans h1.symm
    simpa [Matrix.of_apply, χ, map_sum, map_mul] using congrArg res hval
  have hcol_indep : ∀ (n : ℕ) (c : P.Φ s → κ),
      (Finset.univ.filter (fun τ ↦ c τ ≠ 0)).card = n →
      (∀ i : P.Φ s, ∑ τ : P.Φ s, res (M_lin i τ) * c τ = 0) → c = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro c hcard hrel
      by_contra hc_ne
      let S := Finset.univ.filter (fun τ ↦ c τ ≠ 0)
      have hS_ne : S.Nonempty := by
        obtain ⟨τ, hτ⟩ : ∃ τ, c τ ≠ 0 := by by_contra! h; exact hc_ne (funext h)
        exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩⟩
      obtain ⟨τ₁, hτ₁⟩ := hS_ne
      have hc₁ : c τ₁ ≠ 0 := (Finset.mem_filter.mp hτ₁).2
      by_cases hex2 : ∃ τ₂ ∈ S, τ₂ ≠ τ₁
      · obtain ⟨τ₂, hτ₂, hne⟩ := hex2
        have hc₂ : c τ₂ ≠ 0 := (Finset.mem_filter.mp hτ₂).2
        obtain ⟨a, ha_norm⟩ := exists_sep_norm_eq_one_at_d (P := P) (s := s) hne
        have hχ_ne : χ τ₂ a ≠ χ τ₁ a := by
          intro heq
          have hsub0 : res (⟨ιₚ (Φ τ₂ (a : P.E s)), norm_ringOfIntegers_le (ιₚ.comp (Φ τ₂)) a⟩ -
              ⟨ιₚ (Φ τ₁ (a : P.E s)), norm_ringOfIntegers_le (ιₚ.comp (Φ τ₁)) a⟩) = 0 := by
            rw [map_sub, sub_eq_zero]; exact heq
          have hlt := (hres_ker _).mp hsub0
          change ‖ιₚ (Φ τ₂ (a : P.E s)) - ιₚ (Φ τ₁ (a : P.E s))‖ < 1 at hlt
          linarith
        obtain ⟨D, hD⟩ := heig a
        let c' : P.Φ s → κ := fun τ ↦ (χ τ a - χ τ₁ a) * c τ
        have hS'_ssub : Finset.univ.filter (fun τ ↦ c' τ ≠ 0) ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun τ hτ ↦ ?_, fun heq ↦ ?_⟩
          · rw [Finset.mem_filter] at hτ ⊢; exact ⟨Finset.mem_univ _, fun h0 ↦ hτ.2 (by simp [c', h0])⟩
          · have hmem : τ₁ ∈ Finset.univ.filter (fun τ ↦ c' τ ≠ 0) := heq.symm ▸ hτ₁
            rw [Finset.mem_filter] at hmem; exact hmem.2 (by simp [c'])
        have hrel' (i : P.Φ s) : ∑ τ : P.Φ s, res (M_lin i τ) * c' τ = 0 := by
          have hsplit : ∑ τ : P.Φ s, res (M_lin i τ) * c' τ =
              (∑ τ : P.Φ s, (χ τ a * res (M_lin i τ)) * c τ) -
                χ τ₁ a * (∑ τ : P.Φ s, res (M_lin i τ) * c τ) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun τ _ ↦ by dsimp only [c']; ring
          rw [hsplit, hrel i, mul_zero, sub_zero]
          simp_rw [← hD i, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hfac : ∑ τ : P.Φ s, D i k * res (M_lin k τ) * c τ =
              D i k * ∑ τ : P.Φ s, res (M_lin k τ) * c τ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ by ring
          rw [hfac, hrel k, mul_zero]
        have hc'_zero : c' = 0 := ih _ (hcard ▸ Finset.card_lt_card hS'_ssub) c' rfl hrel'
        exact mul_ne_zero (sub_ne_zero.mpr hχ_ne) hc₂ (congrFun hc'_zero τ₂)
      · push Not at hex2
        obtain ⟨i, hi_norm⟩ := hprim τ₁
        have hsum_single : ∑ τ : P.Φ s, res (M_lin i τ) * c τ = res (M_lin i τ₁) * c τ₁ := by
          refine Finset.sum_eq_single τ₁ (fun τ _ hne ↦ ?_) (fun hnot ↦ absurd (Finset.mem_univ _) hnot)
          have h0 : c τ = 0 := by
            by_contra hne0; exact hne (hex2 τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩))
          rw [h0, mul_zero]
        have h0 := hrel i; rw [hsum_single] at h0
        have hlt := (hres_ker (M_lin i τ₁)).mp ((mul_eq_zero.mp h0).resolve_right hc₁)
        change ‖coeff (Finsupp.single τ₁ 1) (T₀ i)‖ < 1 at hlt; linarith
  have hdet_res_ne : (res.mapMatrix M_lin).det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hc_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hc_ne (hcol_indep _ c rfl fun i ↦ by simpa [Matrix.mulVec, dotProduct] using congrFun hc_ker i)
  have hres_det_ne : res M_lin.det ≠ 0 := by rw [RingHom.map_det]; exact hdet_res_ne
  rw [← hM_det_val]
  exact le_antisymm M_lin.det.property (not_lt.mp fun hlt ↦ hres_det_ne ((hres_ker _).mpr hlt))

omit [PadicPlace P.d] in
private lemma exists_strict_inverse_cp_aux {σ : Type} [Fintype σ] [DecidableEq σ]
    (T : σ → MvPowerSeries σ ℂ_[P.d])
    (hT₁ : ∀ i (d : σ →₀ ℕ), d.degree ≤ 1 →
      coeff d (T i) = coeff d (MvPowerSeries.X i : MvPowerSeries σ ℂ_[P.d])) :
    ∃ Z : σ → MvPowerSeries σ ℂ_[P.d],
      (∀ i, constantCoeff (Z i) = 0) ∧
      (∀ i, (T i).subst Z = MvPowerSeries.X i) ∧
      (∀ i, (Z i).subst T = MvPowerSeries.X i) := by
  obtain ⟨Z, hZ₀, hZ₁, hTZ⟩ := CMCartierParameters.strictRightInverse T hT₁
  obtain ⟨T', hT'₀, _, hZT'⟩ := CMCartierParameters.strictRightInverse Z hZ₁
  have hT'T : T' = T := by
    funext i
    have h := congrArg (fun f : MvPowerSeries σ ℂ_[P.d] ↦ f.subst T') (hTZ i)
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZ₀) (hasSubst_of_constantCoeff_zero hT'₀),
      show (fun j ↦ (Z j).subst T') = MvPowerSeries.X from funext hZT',
      subst_X (hasSubst_of_constantCoeff_zero hT'₀)] at h
    exact h.symm.trans (congrFun MvPowerSeries.subst_self _)
  exact ⟨Z, hZ₀, hTZ, hT'T ▸ hZT'⟩

private lemma hasIntegralAddition_of_matchedFormalPoint_aux
    {S : Scheme.{0}} {I : Type} [Fintype I] [DecidableEq I]
    {e : (I → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ S)} {t : I → ℂ}
    (pt : MatchedFormalPoint e t P.d I)
    (Z : I → MvPowerSeries I ℂ_[P.d])
    (hZ₀ : ∀ i, constantCoeff (Z i) = 0)
    (hTZ : ∀ i, (pt.param i).subst Z = MvPowerSeries.X i)
    (hZT : ∀ i, (Z i).subst pt.param = MvPowerSeries.X i) :
    CubicalMultiplication.HasIntegralAddition (p := P.d) Z := by
  have hblock_eq_rename (F : I → MvPowerSeries I ℂ_[P.d]) (v : Fin 2 × I) :
      block F v = rename (Prod.mk v.1) (F v.2) := by
    dsimp only [block, MarkedFrame.pull]
    rw [substAlgHom_apply, rename_eq_subst]
    congr 1; funext j
    rw [Finset.sum_eq_single v.1 (fun a _ hne ↦ by rw [ite_eq_right hne, zero_smul])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot), ite_eq_left rfl, one_smul]; rfl
  have hlaw₀ (i : I) : constantCoeff (pt.law i) = 0 := by
    apply Subtype.ext; change constantCoeff (seriesToCp (pt.law i)) = 0
    have h1 := congrArg constantCoeff (pt.addition i)
    have hblock₀ (v : Fin 2 × I) : constantCoeff (block pt.param v) = 0 := by
      rw [hblock_eq_rename, constantCoeff_rename, pt.centered]
    have hlhs : constantCoeff (MarkedFrame.pull (fun (_ : Fin 2) (_ : I) ↦ (1 : ℂ_[P.d])) (pt.param i)) = 0 := by
      rw [MarkedFrame.pull, substAlgHom_apply]
      exact constantCoeff_subst_eq_zero
        (hasSubst_of_constantCoeff_zero fun j ↦ by rw [map_sum]; exact Finset.sum_eq_zero fun a _ ↦ by simp)
        (fun j ↦ by rw [map_sum]; exact Finset.sum_eq_zero fun a _ ↦ by simp) (pt.centered i)
    rw [hlhs] at h1
    have hsub := hasSubst_of_constantCoeff_zero hblock₀
    have hrhs : constantCoeff ((seriesToCp (pt.law i)).subst (block pt.param)) =
        constantCoeff (seriesToCp (pt.law i)) := by
      have h0 := constantCoeff_subst_eq_zero hsub hblock₀ (by
        rw [map_sub, constantCoeff_C, sub_self] :
          constantCoeff (seriesToCp (pt.law i) - C (constantCoeff (seriesToCp (pt.law i)))) = 0)
      rw [← coe_substAlgHom hsub, map_sub, coe_substAlgHom hsub, subst_C,
        map_sub, constantCoeff_C, sub_eq_zero] at h0
      exact h0
    exact hrhs.symm.trans h1.symm
  refine ⟨pt.law, hlaw₀, fun i ↦ ?_⟩
  have hZblock₀ (v : Fin 2 × I) : constantCoeff (block Z v) = 0 := by
    rw [hblock_eq_rename, constantCoeff_rename, hZ₀]
  have hZblock_sub : HasSubst (block Z) := hasSubst_of_constantCoeff_zero hZblock₀
  have hTblock₀ (v : Fin 2 × I) : constantCoeff (block pt.param v) = 0 := by
    rw [hblock_eq_rename, constantCoeff_rename, pt.centered]
  have hTblock_sub : HasSubst (block pt.param) := hasSubst_of_constantCoeff_zero hTblock₀
  have hblock_TZ (v : Fin 2 × I) : (block pt.param v).subst (block Z) = MvPowerSeries.X v := by
    rw [hblock_eq_rename, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp (Prod.mk v.1)) hZblock_sub]
    have hfun : (fun j : I ↦ ((MvPowerSeries.X ∘ Prod.mk v.1) j : MvPowerSeries (Fin 2 × I) ℂ_[P.d]).subst (block Z)) =
        fun j : I ↦ rename (Prod.mk v.1) (Z j) := by
      funext j; change (MvPowerSeries.X (v.1, j)).subst (block Z) = _; rw [subst_X hZblock_sub, hblock_eq_rename]
    rw [hfun]
    have hren : (pt.param v.2).subst (fun j ↦ rename (Prod.mk v.1) (Z j)) =
        rename (Prod.mk v.1) ((pt.param v.2).subst Z) := by
      rw [rename_eq_subst, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZ₀)
        (HasSubst.X_comp (Prod.mk v.1))]
      congr 1; funext j; exact rename_eq_subst (Prod.mk v.1) (Z j)
    rw [hren, hTZ v.2, rename_X]
  have hlaw_eq (y : I) :
      seriesToCp (pt.law y) = (pt.param y).subst (CubicalMultiplication.blockLog Z Finset.univ) := by
    have hsub := congrArg (fun f : MvPowerSeries (Fin 2 × I) ℂ_[P.d] ↦ f.subst (block Z)) (pt.addition y)
    rw [subst_comp_subst_apply hTblock_sub hZblock_sub,
      show (fun v ↦ (block pt.param v).subst (block Z)) = MvPowerSeries.X from funext hblock_TZ,
      MvPowerSeries.subst_self, id_eq] at hsub
    have hpull_sub : HasSubst (fun j : I ↦ ∑ a : Fin 2, (1 : ℂ_[P.d]) • (MvPowerSeries.X (a, j) : MvPowerSeries (Fin 2 × I) ℂ_[P.d])) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by rw [map_sum]; exact Finset.sum_eq_zero fun a _ ↦ by simp
    rw [← hsub, MarkedFrame.pull, substAlgHom_apply, subst_comp_subst_apply hpull_sub hZblock_sub]
    congr 1; funext j
    rw [← coe_substAlgHom hZblock_sub, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [one_smul, coe_substAlgHom hZblock_sub, subst_X hZblock_sub, hblock_eq_rename]
  have hblog₀ (j : I) : constantCoeff (CubicalMultiplication.blockLog Z (Finset.univ : Finset (Fin 2)) j) = 0 := by
    simp [CubicalMultiplication.blockLog, constantCoeff_rename, hZ₀]
  rw [show (fun j ↦ seriesToCp (pt.law j)) =
      fun j ↦ (pt.param j).subst (CubicalMultiplication.blockLog Z Finset.univ) from funext hlaw_eq,
    ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero pt.centered)
      (hasSubst_of_constantCoeff_zero hblog₀),
    hZT i, subst_X (hasSubst_of_constantCoeff_zero hblog₀)]

private lemma auxOrbitHeight_le (P : Parameters k) (s : ℕ) [PadicPlace P.d] :
    auxOrbitHeight P s ≤ Module.finrank ℚ (P.E s) := by
  have hcard_ram : 2 * Fintype.card (Row (ramBlock P s) true) =
      #(Finset.univ.filter fun σ : P.E s →+* ℂ ↦ ‖ιₚ (σ (P.rE s))‖ < 1) := by
    let S_ram := Finset.univ.filter fun σ : P.E s →+* ℂ ↦ ‖ιₚ (σ (P.rE s))‖ < 1
    let fwd : Row (ramBlock P s) true × Bool → {σ : P.E s →+* ℂ // σ ∈ S_ram} := fun ⟨r, b⟩ ↦
      ⟨if b then Φ r.val else (starRingEnd ℂ).comp (Φ r.val), by
        simp only [S_ram, Finset.mem_filter, Finset.mem_univ, true_and]
        cases b with
        | true => simpa [ramBlock] using r.property
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hstar : ((starRingEnd ℂ).comp (Φ r.val)) (P.rE s) = -(Φ r.val (P.rE s)) := by
            change star ((Φ r.val).comp (algebraMap P.F (P.E s)) P.rF) = -((Φ r.val).comp (algebraMap P.F (P.E s)) P.rF)
            rw [← map_star_complex ((Φ r.val).comp (algebraMap P.F (P.E s))) P.rF, P.star_rF, map_neg]
          rw [hstar, map_neg, norm_neg]; simpa [ramBlock] using r.property⟩
    have hbij : Function.Bijective fwd := by
      constructor
      · rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h
        have hv := congrArg Subtype.val h; dsimp only [fwd] at hv
        have hpos1 := P.phi_rE_im_pos s r₁.val; have hpos2 := P.phi_rE_im_pos s r₂.val
        cases b₁ <;> cases b₂
        · simp only [Bool.false_eq_true, ↓reduceIte] at hv
          have heq : Φ r₁.val = Φ r₂.val := RingHom.ext fun x ↦ star_injective (RingHom.congr_fun hv x)
          rw [show r₁ = r₂ from Subtype.ext (by rw [← PlaceEmbedding.mk_Φ r₁.val, ← PlaceEmbedding.mk_Φ r₂.val, heq])]
        · simp only [Bool.false_eq_true, ↓reduceIte] at hv
          have him := congrArg (fun f : P.E s →+* ℂ ↦ (f (P.rE s)).im) hv; simp at him; linarith
        · simp only [Bool.false_eq_true, ↓reduceIte] at hv
          have him := congrArg (fun f : P.E s →+* ℂ ↦ (f (P.rE s)).im) hv; simp at him; linarith
        · simp only [↓reduceIte] at hv
          rw [show r₁ = r₂ from Subtype.ext (by rw [← PlaceEmbedding.mk_Φ r₁.val, ← PlaceEmbedding.mk_Φ r₂.val, hv])]
      · rintro ⟨σ, hσ⟩
        have hram_σ : ‖ιₚ (σ (P.rE s))‖ < 1 := (Finset.mem_filter.1 hσ).2
        let τ : P.Φ s := InfinitePlace.mk σ
        rcases NumberField.InfinitePlace.mk_eq_iff.1 (PlaceEmbedding.mk_Φ τ) with heq | hstar
        · refine ⟨⟨⟨τ, by simpa [ramBlock, heq] using hram_σ⟩, true⟩, Subtype.ext heq⟩
        · have hram_τ : ‖ιₚ (Φ τ (P.rE s))‖ < 1 := by
            have h1 : Φ τ (P.rE s) = -(σ (P.rE s)) := by
              have hx := RingHom.congr_fun hstar (P.rE s)
              change star (Φ τ (P.rE s)) = σ (P.rE s) at hx
              have h2 : star (Φ τ (P.rE s)) = -(Φ τ (P.rE s)) := by
                change star ((Φ τ).comp (algebraMap P.F (P.E s)) P.rF) = -((Φ τ).comp (algebraMap P.F (P.E s)) P.rF)
                rw [← map_star_complex ((Φ τ).comp (algebraMap P.F (P.E s))) P.rF, P.star_rF, map_neg]
              linear_combination -hx + h2
            rw [h1, map_neg, norm_neg]; exact hram_σ
          exact ⟨⟨⟨τ, by simpa [ramBlock] using hram_τ⟩, false⟩, Subtype.ext (by
            dsimp only [fwd]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hstar)⟩
    have hcc := Fintype.card_congr (Equiv.ofBijective fwd hbij)
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm, Fintype.card_coe] at hcc
    exact hcc
  have hcard_unram : ∑ y : (unramWord P s).Mark, (unramWord P s).predExp y ≤
      #(Finset.univ.filter fun σ : P.E s →+* ℂ ↦ ¬‖ιₚ (σ (P.rE s))‖ < 1) := by
    let Wu := unramWord P s
    let fwd : (Σ y : Wu.Mark, Fin (Wu.predExp y)) →
        {σ : P.E s →+* ℂ // σ ∈ Finset.univ.filter fun σ : P.E s →+* ℂ ↦ ¬‖ιₚ (σ (P.rE s))‖ < 1} :=
      fun ⟨y, m⟩ ↦ ⟨(Wu.g^[m.1 + 1] (Wu.predMark y).1).1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Wu.g^[m.1 + 1] (Wu.predMark y).1).2⟩
    have hstep (y : Wu.Mark) := nativeCMWord_pred_step Wu y
    have hinj : Function.Injective fwd := by
      rintro ⟨y₁, m₁⟩ ⟨y₂, m₂⟩ heq
      have hval : Wu.g^[m₁.1 + 1] (Wu.predMark y₁).1 = Wu.g^[m₂.1 + 1] (Wu.predMark y₂).1 :=
        Subtype.ext (congrArg (fun z : {σ : P.E s →+* ℂ // σ ∈ Finset.univ.filter fun σ : P.E s →+* ℂ ↦ ¬‖ιₚ (σ (P.rE s))‖ < 1} ↦ z.1) heq)
      have hreach (y : Wu.Mark) (m : Fin (Wu.predExp y)) :
          Wu.g^[Wu.predExp y - (m.1 + 1)] (Wu.g^[m.1 + 1] (Wu.predMark y).1) = y.1 ∧
          ∀ t < Wu.predExp y - (m.1 + 1), ¬Wu.mark (Wu.g^[t] (Wu.g^[m.1 + 1] (Wu.predMark y).1)) := by
        have hm_le : m.1 + 1 ≤ Wu.predExp y := m.2
        exact ⟨by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm_le]; exact (hstep y).1,
          fun t ht ↦ by rw [← Function.iterate_add_apply]; exact (hstep y).2 (t + (m.1 + 1)) (by omega) (by omega)⟩
      have hr₁ := hreach y₁ m₁; have hr₂ := hreach y₂ m₂; rw [hval] at hr₁
      have hd_eq : Wu.predExp y₁ - (m₁.1 + 1) = Wu.predExp y₂ - (m₂.1 + 1) := by
        rcases lt_trichotomy (Wu.predExp y₁ - (m₁.1 + 1)) (Wu.predExp y₂ - (m₂.1 + 1)) with hlt | heq' | hgt
        · exfalso; exact hr₂.2 _ hlt (hr₁.1.symm ▸ y₁.2)
        · exact heq'
        · exfalso; exact hr₁.2 _ hgt (hr₂.1.symm ▸ y₂.2)
      have hy : y₁ = y₂ := Subtype.ext (by rw [← hr₁.1, hd_eq, hr₂.1])
      subst hy
      have h1 : m₁.1 < Wu.predExp y₁ := m₁.2; have h2 : m₂.1 < Wu.predExp y₁ := m₂.2
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by change m₁.1 = m₂.1; omega)))
    have hle := Fintype.card_le_of_injective fwd hinj
    rw [Fintype.card_sigma, Fintype.card_coe] at hle
    simpa only [Fintype.card_fin] using hle
  have htot : #(Finset.univ.filter fun σ : P.E s →+* ℂ ↦ ‖ιₚ (σ (P.rE s))‖ < 1) +
      #(Finset.univ.filter fun σ : P.E s →+* ℂ ↦ ¬‖ιₚ (σ (P.rE s))‖ < 1) = Module.finrank ℚ (P.E s) := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
    exact NumberField.Embeddings.card (P.E s) ℂ
  rw [auxOrbitHeight, hcard_ram]; omega

private theorem aux_primeLaw_degree_of_specialFibre
    {O : Type} [CommRing O] [ValuativeArc O] {I : Type} [Fintype I] [DecidableEq I]
    {A : Over (Spec (of O))} [IsAbelianScheme A]
    (U : Uniformisation A (I → ℂ)) (t : I → ℂ)
    {V : A.left.Opens} {z : I → Γ(A.left, V)} (β : O →+* valRingCp P.d)
    (hV : IsAffineOpen V) (hz : IsEtaleChart A.hom V z)
    (h₀ : LandsIn (0 : 𝟙_ (Over (Spec (of O))) ⟶ A).left V)
    (hβ : ∀ a : O, (β a : ℂ_[P.d]) = ιₚ (algebraMap O ℂ a))
    {x : Spec (of (MvPowerSeries I ℂ)) ⟶ A.left}
    (hx : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x)
    {A₀ : Over (Spec (of (IsLocalRing.ResidueField (valRingCp P.d))))} [AddObj A₀] [ModuleObj ℤ A₀]
    {j : (Over.map (specMap ((IsLocalRing.residue (valRingCp P.d)).comp β))).obj A₀ ⟶ A}
    (H : letI : ModuleObj ℤ A := New.instModuleObjInt
      IsGroupBaseChange (R := ℤ) (specMap ((IsLocalRing.residue (valRingCp P.d)).comp β)) j)
    (hdim : Module.finrank ℂ (I → ℂ) * 2 = Module.finrank ℚ (P.E s))
    {J : Type} [Fintype J]
    (y : J → (specOver (IsLocalRing.ResidueField (valRingCp P.d)) (IsLocalRing.ResidueField (valRingCp P.d)) ⟶ A₀))
    (hy : Function.Injective y) (hkill : ∀ a, y a ≫ (P.d • 𝟙 A₀) = 0)
    (hcard : P.d ^ (Module.finrank ℚ (P.E s) - auxOrbitHeight P s) ≤ Fintype.card J) :
    ∃ G_p : I → MvPowerSeries I (valRingCp P.d),
      (∀ i, rescale (fun _ : I ↦ (P.d : ℂ_[P.d])) (chartParam z β x i) =
        (seriesToCp (G_p i)).subst (chartParam z β x)) ∧
      let κ := IsLocalRing.ResidueField (valRingCp P.d)
      let Q := MvPowerSeries I κ ⧸ Ideal.span (Set.range fun i ↦ (G_p i).map (IsLocalRing.residue (valRingCp P.d)))
      FiniteDimensional κ Q ∧ Module.finrank κ Q ≤ P.d ^ auxOrbitHeight P s := by
  let κ := IsLocalRing.ResidueField (valRingCp P.d)
  obtain ⟨S₀, i₀, K, hdegree⟩ := CMGoodReduction.exists_nsmul_fibre_degree U
    P.d_prime.ne_zero ((IsLocalRing.residue (valRingCp P.d)).comp β) H
  rw [hdim] at hdegree
  let x₀ := integralZero (A := A) β
  have hbase : x₀ ≫ A.hom = specMap β := by
    change (specMap β ≫ (0 : 𝟙_ (Over _) ⟶ A).left) ≫ A.hom = _; simp
  obtain ⟨v, ⟨hb, hv, hc, hzero⟩, -⟩ := existsUnique_formalPoint hV hz (b := ofHom β) hbase (h₀.comp _)
  let L (i : I) := PointFn.ofSection (z i) _ (v ≫ (P.d • 𝟙 A).left) - C (PointFn.ofSection (z i) _ x₀)
  have hGp (i : I) : rescale (fun _ : I ↦ (P.d : ℂ_[P.d])) (chartParam z β x i) =
      (seriesToCp (L i)).subst (chartParam z β x) :=
    chartParam_rescale_prime U t β hV hz h₀ hβ hx hb hv hc hzero i
  have : IsAffineHom j.left := CategoryTheory.MorphismProperty.of_isPullback H.isPullback.flip inferInstance
  let z' (i : I) := j.left.appLE V _ le_rfl (z i)
  have hz₀ : LandsIn (0 : specOver κ κ ⟶ A₀).left (j.left ⁻¹ᵁ V) := by
    apply landsIn_preimage.mpr
    change LandsIn (H.pointEquiv (0 : specOver κ κ ⟶ A₀)).left V
    rw [map_zero]; exact h₀.comp _
  refine ⟨L, hGp, ?_⟩
  let Z := (0 : specOver κ κ ⟶ A₀).left
  let c (i : I) := PointFn.ofSection (z' i) _ Z
  let F (i : I) := (L i).map (IsLocalRing.residue (valRingCp P.d))
  have hz' := etaleChart_on_fibre H.isPullback hz
  obtain ⟨v₀, ⟨hbase₀, hvV₀, hcoord₀, hzero₀⟩, -⟩ := existsUnique_formalPoint (hV.preimage _) hz'
    (b := 𝟙 (CommRingCat.of κ)) (show Z ≫ A₀.hom = Spec.map (𝟙 _) by simp [Z]) hz₀
  let x_f : specOver κ (MvPowerSeries I κ) ⟶ A₀ := Over.homMk v₀ (by
    rw [hbase₀, Category.id_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)))
  let ε : MvPowerSeries I κ →ₐ[κ] κ :=
    { toRingHom := MvPowerSeries.constantCoeff, commutes' := fun _ ↦ constantCoeff_C _ }
  have hx0 : specOver.map ε ≫ x_f = 0 := Over.OverMorphism.ext hzero₀
  let f := P.d • 𝟙 A₀
  have : IsAdditive f := isAdditive_of_universal (by simp [f, AddMonObj.comp_nsmul])
  have hfx : x_f ≫ f = P.d • x_f := by simp [f, AddMonObj.comp_nsmul]
  have hr (i : I) : PointFn.ofSection (z' i) _ (P.d • x_f).left =
      MvPowerSeries.C (c i) + F i :=
    sub_eq_iff_eq_add'.mp (specialFibre_nsmul_coordinates β hV hz h₀ hb hv hc hzero H x_f hvV₀ hx0 hcoord₀ P.d i)
  have hreg : LandsIn (x_f ≫ f).left (j.left ⁻¹ᵁ V) := by
    apply New.MarkedFrame.landsIn_of_constantCoeff
    change LandsIn (specOver.map ε ≫ x_f ≫ f).left (j.left ⁻¹ᵁ V)
    rwa [← Category.assoc, hx0, AddMonObj.zero_comp]
  have hF (i : I) : constantCoeff (F i) = 0 := by
    have h := PointFn.isRegularOn_ofSection (z' i) (CommRingCat.ofHom ε.toRingHom) (x_f ≫ f).left hreg
    change PointFn.ofSection (z' i) _ (specOver.map ε ≫ x_f ≫ f).left =
      constantCoeff (PointFn.ofSection (z' i) _ (x_f ≫ f).left) at h
    rw [← Category.assoc, hx0, AddMonObj.zero_comp, hfx, hr, map_add, constantCoeff_C] at h
    exact (add_eq_left.mp h.symm)
  obtain ⟨q, hq⟩ := quotient_of_etale_kernel_law f K (hV.preimage _) hz' x_f hvV₀ hx0 c hcoord₀ F hF (hfx.symm ▸ hr)
  let H_id := Ideal.span (Set.range F)
  let aug : (MvPowerSeries I κ ⧸ H_id) →ₐ[κ] κ := Ideal.Quotient.liftₐ H_id ε (by
    change H_id ≤ RingHom.ker ε.toRingHom
    exact Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hF i))
  let : Nontrivial (MvPowerSeries I κ ⧸ H_id) := aug.toRingHom.domain_nontrivial
  let : IsLocalRing (MvPowerSeries I κ ⧸ H_id) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk H_id) Ideal.Quotient.mk_surjective
  obtain ⟨hf, he⟩ := local_length_le_of_kernel_points (f := f) K q hq aug y hy hkill
  refine ⟨hf, Nat.le_of_mul_le_mul_left (c := P.d ^ (Module.finrank ℚ (P.E s) - auxOrbitHeight P s))
    ?_ (pow_pos P.d_prime.pos _)⟩
  rw [← pow_add, Nat.sub_add_cancel (auxOrbitHeight_le P s)]
  exact (Nat.mul_le_mul_right _ hcard).trans (he.trans hdegree.le)

/-- **Auxiliary-prime formal group on `MarkedPrincipalCMStage` from ANY affine étale origin chart
with integral & 1D-primitive tangents at `p = P.d` (ZERO `hu`, ZERO `hdet`!):**
constructs the strict normalized formal chart `(T, Z_T)`, integral `L_J` relating `chartParam z β x`
to `T`, `HasIntegralAddition Z_T`, integral `𝓞 (P.E s)`-endomorphisms `hend`, integral `[P.d]`-law
`G_p` with special-fibre quotient finrank `≤ P.d ^ auxOrbitHeight P s`, and integral regular-function
readings `hread` on any open containing `integralZero β`. -/
theorem exists_aux_formalGroup_of_primitive_etaleChart
    {K : IntermediateField ℚ ℂ} [NumberField K]
    (S : MarkedPrincipalCMStage P s K) :
    let A := (Over.pullback (integralBase K.val.toRingHom P.d)).obj S.principal.group
    let U := principalCartierUniformisation S.principal S.uniformisation P.d
    let β := New.Parameters.embValRingToValRingCp (p := P.d)
    ∀ (t : P.Φ s → ℂ) {V : A.left.Opens} {z : P.Φ s → Γ(A.left, V)},
    IsAffineOpen V → IsEtaleChart A.hom V z →
    LandsIn (0 : 𝟙_ (Over (Spec (CommRingCat.of (embValRing (p := P.d))))) ⟶ A).left V →
    ∀ (x : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left),
    IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) x →
    ∀ (htan : ∀ i j : P.Φ s, ‖coeff (Finsupp.single j 1) (chartParam z β x i)‖ ≤ 1),
    (∀ τ : P.Φ s, ∃ i : P.Φ s, ‖coeff (Finsupp.single τ 1) (chartParam z β x i)‖ = 1) →
    ∃ (T Z_T Z₀ : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
      (L_J L_Jinv : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d))
      (G_p : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d)),
      (∀ τ, constantCoeff (T τ) = 0) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
        coeff d (T τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries _ ℂ_[P.d])) ∧
      (∀ τ, constantCoeff (Z_T τ) = 0) ∧
      (∀ τ, (T τ).subst Z_T = MvPowerSeries.X τ) ∧
      (∀ τ, (Z_T τ).subst T = MvPowerSeries.X τ) ∧
      (∀ τ, constantCoeff (Z₀ τ) = 0) ∧
      (∀ τ, (chartParam z β x τ).subst Z₀ = MvPowerSeries.X τ) ∧
      (∀ τ, (Z₀ τ).subst (chartParam z β x) = MvPowerSeries.X τ) ∧
      (∀ τ, constantCoeff (L_J τ) = 0) ∧
      ((∀ τ, constantCoeff (L_Jinv τ) = 0) ∧
        ∀ τ, T τ = (seriesToCp (L_Jinv τ)).subst (chartParam z β x)) ∧
      (∀ τ, L_J τ = ∑ k : P.Φ s, C (⟨coeff (Finsupp.single k 1) (chartParam z β x τ), htan τ k⟩ : valRingCp P.d) *
        MvPowerSeries.X k) ∧
      (∀ τ, chartParam z β x τ = (seriesToCp (L_J τ)).subst T) ∧
      (∀ τ, Z_T τ = (Z₀ τ).subst (fun j ↦ seriesToCp (L_J j))) ∧
      CubicalMultiplication.HasIntegralAddition (p := P.d) Z_T ∧
      (∀ (a : 𝓞 (P.E s)) (τ : P.Φ s),
        ∃ G : MvPowerSeries (P.Φ s) (valRingCp P.d),
          rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T τ) =
            (seriesToCp G).subst T) ∧
      (∀ τ, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T τ) =
        (seriesToCp (G_p τ)).subst T) ∧
      (let κ := IsLocalRing.ResidueField (valRingCp P.d)
       let res := IsLocalRing.residue (valRingCp P.d)
       FiniteDimensional κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p τ).map res)) ∧
       Module.finrank κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p τ).map res)) ≤
         P.d ^ auxOrbitHeight P s) ∧
      (∀ (W : A.left.Opens), LandsIn (integralZero (A := A) β) W →
        ∀ (g : PointFn A.left), g.IsRegularOn W →
        ∃ h : MvPowerSeries (P.Φ s) (valRingCp P.d),
          ((g _ x).map ιₚ).subst Z_T = seriesToCp h ∧
            constantCoeff h = g _ (integralZero (A := A) β)) := by
  let D₀ := S.principal
  let u := S.uniformisation
  let : ModuleObj (𝓞 (P.E s)) D₀.group := S.action
  let A := (Over.pullback (integralBase K.val.toRingHom P.d)).obj D₀.group
  let : ModuleObj ℤ A := New.instModuleObjInt
  let U := principalCartierUniformisation D₀ u P.d
  let β := New.Parameters.embValRingToValRingCp (p := P.d)
  have hβ := New.Parameters.embValRingToValRingCp_spec (p := P.d)
  intro _ _ _ t V z hV hz h₀ x hx htan hprim
  let b := specMap ((IsLocalRing.residue (valRingCp P.d)).comp β)
  let : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback
    (R := 𝓞 (P.E s)) (A := D₀.group) (integralBase K.val.toRingHom P.d)
  have H := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (complexBase K.val.toRingHom) (A := D₀.group)
  obtain ⟨j, hj, hproj⟩ := IsGroupBaseChange.exists_factorThrough
    (Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (integralBase K.val.toRingHom P.d) (A := D₀.group)) H
    ((Spec.map_comp _ _).symm : ValuativeArc.genericPt (O := embValRing (p := P.d)) ≫
      integralBase K.val.toRingHom P.d = complexBase K.val.toRingHom)
  have cm (a : 𝓞 (P.E s)) (v : P.Φ s × Unit → ℂ) :
      u.expMap (fun i ↦ Φ i.1 (a : P.E s) * v i) = a • u.expMap v := by
    apply H.pointEquiv.injective
    apply (cancel_epi (complexBaseIso K.val.toRingHom).hom).mp
    rw [map_smul, ModuleObj.comp_smul]
    exact S.cm_marked a v
  have action (a : 𝓞 (P.E s)) (v : P.Φ s → ℂ) :
      atGeneric U.expMap (t * ((fun i ↦ Φ i (a : P.E s)) * v)) =
      atGeneric U.expMap (t * v) ≫ (a • 𝟙 A).left := by
    rw [principalCartierUniformisation_generic D₀ u hproj, principalCartierUniformisation_generic D₀ u hproj]
    have hcoords : (fun i : P.Φ s × Unit ↦ (t * ((fun i ↦ Φ i (a : P.E s)) * v)) i.1) =
        fun i ↦ Φ i.1 (a : P.E s) * (t * v) i.1 := by ext i; simp [mul_left_comm]
    rw [hcoords, cm]
    simpa only [IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left, Category.assoc] using
      congrArg CommaMorphism.left ((hj.pointEquiv.map_smul a (u.expMap (fun i ↦ (t * v) i.1))).trans
        (by rw [ModuleObj.comp_smul, Category.comp_id] : a • hj.pointEquiv (u.expMap (fun i ↦ (t * v) i.1)) =
          hj.pointEquiv (u.expMap (fun i ↦ (t * v) i.1)) ≫ (a • 𝟙 A)))
  have base0 : integralZero (A := A) β ≫ A.hom = Spec.map (CommRingCat.ofHom β) := by
    rw [integralZero, Category.assoc, Over.w]; exact Category.comp_id _
  obtain ⟨J_pt, ⟨hJb, hJV, hJz, hJ₀⟩, -⟩ := existsUnique_formalPoint (ι := P.Φ s) hV hz base0 (h₀.comp _)
  obtain ⟨hT₀_zero, hcmp⟩ := exists_compare_chartParam (U := U) (t := t) hV hz h₀ hβ hx hJb hJV hJz hJ₀
  let T₀ := chartParam z β x
  have hend₀ (a : 𝓞 (P.E s)) (τ : P.Φ s) :
      ∃ G : MvPowerSeries (P.Φ s) (valRingCp P.d),
        rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T₀ τ) = (seriesToCp G).subst T₀ := by
    refine ⟨_, chartParam_rescale_of_endomorphism U t β hV hz h₀ hβ hx hJb hJV hJz hJ₀
      (a • 𝟙 A).left _ ?_ (action a) τ⟩
    rw [integralZero, Category.assoc, ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id, smul_zero]
  have hdet : ‖(Matrix.of fun i k : P.Φ s ↦ coeff (Finsupp.single k 1) (T₀ i)).det‖ = 1 :=
    norm_det_eq_one_of_primitive_eigenvectors_at_d T₀ hT₀_zero hend₀ htan hprim
  let M_lin : Matrix (P.Φ s) (P.Φ s) (valRingCp P.d) :=
    Matrix.of fun i k ↦ ⟨coeff (Finsupp.single k 1) (T₀ i), htan i k⟩
  have hM_det_val : ((M_lin.det : valRingCp P.d) : ℂ_[P.d]) =
      (Matrix.of fun i k : P.Φ s ↦ coeff (Finsupp.single k 1) (T₀ i)).det :=
    RingHom.map_det (valRingCp P.d).subtype M_lin
  have hM_unit : IsUnit M_lin.det := isUnit_integer_iff_norm_eq_one.mpr (hM_det_val.symm ▸ hdet)
  let M_inv : Matrix (P.Φ s) (P.Φ s) (valRingCp P.d) := M_lin⁻¹
  have hM_mul : M_lin * M_inv = 1 := Matrix.mul_nonsing_inv M_lin hM_unit
  have hMinv_mul : M_inv * M_lin = 1 := Matrix.nonsing_inv_mul M_lin hM_unit
  let L_J (i : P.Φ s) : MvPowerSeries (P.Φ s) (valRingCp P.d) :=
    ∑ k : P.Φ s, C (M_lin i k) * MvPowerSeries.X k
  let L_Jinv (i : P.Φ s) : MvPowerSeries (P.Φ s) (valRingCp P.d) :=
    ∑ k : P.Φ s, C (M_inv i k) * MvPowerSeries.X k
  have hLJ₀ (i : P.Φ s) : constantCoeff (L_J i) = 0 := by
    simp [L_J, map_sum, constantCoeff_C, constantCoeff_X]
  have hLJinv₀ (i : P.Φ s) : constantCoeff (L_Jinv i) = 0 := by
    simp [L_Jinv, map_sum, constantCoeff_C, constantCoeff_X]
  have hLJ_inv (i : P.Φ s) : (L_J i).subst L_Jinv = MvPowerSeries.X i := by
    have hsub := hasSubst_of_constantCoeff_zero hLJinv₀
    dsimp only [L_J]; rw [← coe_substAlgHom hsub, map_sum]
    simp_rw [map_mul, coe_substAlgHom hsub, subst_C, subst_X hsub, L_Jinv, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (m : P.Φ s) :
        (∑ k : P.Φ s, C (M_lin i k) * (C (M_inv k m) * MvPowerSeries.X m)) =
          C ((M_lin * M_inv) i m) * MvPowerSeries.X m := by
      simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]; rfl
    simp_rw [hterm, hM_mul, Matrix.one_apply]; simp
  have hLJinv_J (i : P.Φ s) : (L_Jinv i).subst L_J = MvPowerSeries.X i := by
    have hsub := hasSubst_of_constantCoeff_zero hLJ₀
    dsimp only [L_Jinv]; rw [← coe_substAlgHom hsub, map_sum]
    simp_rw [map_mul, coe_substAlgHom hsub, subst_C, subst_X hsub, L_J, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm (m : P.Φ s) :
        (∑ k : P.Φ s, C (M_inv i k) * (C (M_lin k m) * MvPowerSeries.X m)) =
          C ((M_inv * M_lin) i m) * MvPowerSeries.X m := by
      simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]; rfl
    simp_rw [hterm, hMinv_mul, Matrix.one_apply]; simp
  let T (i : P.Φ s) : MvPowerSeries (P.Φ s) ℂ_[P.d] := (seriesToCp (L_Jinv i)).subst T₀
  have hT_eq_sum (i : P.Φ s) : T i = ∑ k : P.Φ s, C ((M_inv i k : valRingCp P.d) : ℂ_[P.d]) * T₀ k := by
    have hsub := hasSubst_of_constantCoeff_zero hT₀_zero
    change (seriesToCp (∑ k, C (M_inv i k) * MvPowerSeries.X k)).subst T₀ = _
    rw [map_sum, ← coe_substAlgHom hsub, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, seriesToCp, map_C, map_X, map_mul, coe_substAlgHom hsub, subst_C, subst_X hsub]; rfl
  have hT₀ (i : P.Φ s) : constantCoeff (T i) = 0 := by
    rw [hT_eq_sum, map_sum]; exact Finset.sum_eq_zero fun k _ ↦ by rw [map_mul, hT₀_zero k, mul_zero]
  have hT₁ (i : P.Φ s) (d : P.Φ s →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (T i) = coeff d (MvPowerSeries.X i : MvPowerSeries _ ℂ_[P.d]) := by
    by_cases hd0 : d = 0
    · subst hd0; rw [coeff_zero_eq_constantCoeff_apply, hT₀ i, coeff_zero_X]
    · have hdeg1 : d.degree = 1 := le_antisymm hd (Nat.pos_of_ne_zero fun h ↦ hd0 (Finsupp.ext fun k ↦ by
        by_contra hk; simp only [Finsupp.coe_zero, Pi.zero_apply] at hk
        have hle : d k ≤ d.degree := by
          rw [Finsupp.degree_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hk)
        omega))
      obtain ⟨m, hm⟩ : ∃ m : P.Φ s, d = Finsupp.single m 1 := by
        obtain ⟨m, hm⟩ : ∃ m, d m ≠ 0 := by by_contra! h; exact hd0 (Finsupp.ext h)
        have hle : d m ≤ d.degree := by
          rw [Finsupp.degree_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hm)
        have hdm1 : d m = 1 := by omega
        refine ⟨m, Finsupp.ext fun k ↦ ?_⟩
        by_cases hkm : k = m
        · subst hkm; simp [hdm1]
        · rw [Finsupp.single_eq_of_ne hkm]; by_contra hk0
          have hpair : ({m, k} : Finset (P.Φ s)) ⊆ d.support := by
            intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr ‹_›
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ d x) hpair (fun _ _ _ ↦ Nat.zero_le _)
          rw [Finset.sum_pair (Ne.symm hkm)] at hsum
          have : d.degree = ∑ x ∈ d.support, d x := Finsupp.degree_apply d; omega
      subst hm; rw [hT_eq_sum, map_sum]
      have hterm (k : P.Φ s) :
          coeff (Finsupp.single m 1) (C ((M_inv i k : valRingCp P.d) : ℂ_[P.d]) * T₀ k) =
            ((M_inv i k * M_lin k m : valRingCp P.d) : ℂ_[P.d]) := by
        rw [coeff_C_mul]; rfl
      have hsum : (∑ k : P.Φ s, ((M_inv i k * M_lin k m : valRingCp P.d) : ℂ_[P.d])) =
          (((M_inv * M_lin) i m : valRingCp P.d) : ℂ_[P.d]) := by
        rw [Matrix.mul_apply]; exact (map_sum (valRingCp P.d).subtype (fun k ↦ M_inv i k * M_lin k m) Finset.univ).symm
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, hsum, hMinv_mul, Matrix.one_apply, coeff_X]
      by_cases him : i = m
      · subst him; rw [ite_eq_left rfl, ite_eq_left rfl, OneMemClass.coe_one]
      · rw [ite_eq_right him, ite_eq_right (by intro h; exact him (Finsupp.single_left_injective one_ne_zero h.symm)),
          ZeroMemClass.coe_zero]
  have hT₀_from_T (i : P.Φ s) : T₀ i = (seriesToCp (L_J i)).subst T := by
    have hLJ_cp_sub : HasSubst (fun k ↦ seriesToCp (L_Jinv k)) :=
      hasSubst_of_constantCoeff_zero fun k ↦ by rw [seriesToCp, constantCoeff_map, hLJinv₀ k]; rfl
    change T₀ i = (seriesToCp (L_J i)).subst (fun k ↦ (seriesToCp (L_Jinv k)).subst T₀)
    rw [← subst_comp_subst_apply hLJ_cp_sub (hasSubst_of_constantCoeff_zero hT₀_zero),
      show (seriesToCp (L_J i)).subst (fun k ↦ seriesToCp (L_Jinv k)) = seriesToCp ((L_J i).subst L_Jinv) by
        rw [seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hLJinv₀)],
      hLJ_inv i, seriesToCp, map_X, subst_X (hasSubst_of_constantCoeff_zero hT₀_zero)]
  obtain ⟨Z_T, hZ_T₀, hTZ, hZT⟩ := exists_strict_inverse_cp_aux (P := P) T hT₁
  let Z₀ (i : P.Φ s) : MvPowerSeries (P.Φ s) ℂ_[P.d] := (Z_T i).subst (fun k ↦ seriesToCp (L_Jinv k))
  have hZ₀_zero (i : P.Φ s) : constantCoeff (Z₀ i) = 0 :=
    constantCoeff_subst_eq_zero
      (hasSubst_of_constantCoeff_zero fun k ↦ by rw [seriesToCp, constantCoeff_map, hLJinv₀ k]; rfl)
      (fun k ↦ by rw [seriesToCp, constantCoeff_map, hLJinv₀ k]; rfl) (hZ_T₀ i)
  have hZ_T_from_Z₀ (i : P.Φ s) : Z_T i = (Z₀ i).subst (fun k ↦ seriesToCp (L_J k)) := by
    have hLJ_cp_sub : HasSubst (fun k ↦ seriesToCp (L_J k)) :=
      hasSubst_of_constantCoeff_zero fun k ↦ by rw [seriesToCp, constantCoeff_map, hLJ₀ k]; rfl
    have hLJinv_cp_sub : HasSubst (fun k ↦ seriesToCp (L_Jinv k)) :=
      hasSubst_of_constantCoeff_zero fun k ↦ by rw [seriesToCp, constantCoeff_map, hLJinv₀ k]; rfl
    dsimp only [Z₀]
    rw [subst_comp_subst_apply hLJinv_cp_sub hLJ_cp_sub,
      show (fun k ↦ (seriesToCp (L_Jinv k)).subst (fun m ↦ seriesToCp (L_J m))) = MvPowerSeries.X from
        funext fun k ↦ by rw [seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hLJ₀), hLJinv_J k, map_X],
      MvPowerSeries.subst_self, id_eq]
  have hT₀Z₀ (i : P.Φ s) : (T₀ i).subst Z₀ = MvPowerSeries.X i := by
    have hLJinv_cp_sub : HasSubst (fun k ↦ seriesToCp (L_Jinv k)) :=
      hasSubst_of_constantCoeff_zero fun k ↦ by rw [seriesToCp, constantCoeff_map, hLJinv₀ k]; rfl
    rw [hT₀_from_T i, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT₀)
      (hasSubst_of_constantCoeff_zero hZ₀_zero)]
    have hsub : (fun k ↦ (T k).subst Z₀) = fun k ↦ seriesToCp (L_Jinv k) := funext fun k ↦ by
      dsimp only [Z₀]
      rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hZ_T₀) hLJinv_cp_sub, hTZ k, subst_X hLJinv_cp_sub]
    rw [hsub, seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hLJinv₀), hLJ_inv i, map_X]
  have hZ₀T₀ (i : P.Φ s) : (Z₀ i).subst T₀ = MvPowerSeries.X i := by
    have hLJinv_cp_sub : HasSubst (fun k ↦ seriesToCp (L_Jinv k)) :=
      hasSubst_of_constantCoeff_zero fun k ↦ by rw [seriesToCp, constantCoeff_map, hLJinv₀ k]; rfl
    dsimp only [Z₀]
    rw [subst_comp_subst_apply hLJinv_cp_sub (hasSubst_of_constantCoeff_zero hT₀_zero)]
    exact hZT i
  have htan' (y : Spec (CommRingCat.of (MvPowerSeries (P.Φ s) ℂ)) ⟶ A.left)
      (hy : IsTaylorPoint (fun w ↦ atGeneric U.expMap (t * w)) y) (i τ : P.Φ s) :
      ‖constantCoeff (pderiv i (chartParam z β y τ))‖ ≤ 1 := by
    rw [IsTaylorPoint.unique hy hx, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add]
    simpa only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_add, mul_one] using htan τ i
  obtain ⟨pt, hpt_taylor, hpt_param⟩ := exists_matchedFormalPoint U t hV hz h₀ hβ htan'
  have hpt_eq : pt.complexPoint = x := IsTaylorPoint.unique hpt_taylor hx
  have hpt_param_eq : pt.param = T₀ := hpt_param.trans (congrArg (chartParam z β) hpt_eq)
  have hadd₀ : CubicalMultiplication.HasIntegralAddition (p := P.d) Z₀ :=
    hasIntegralAddition_of_matchedFormalPoint_aux pt Z₀ hZ₀_zero
      (fun τ ↦ by rw [hpt_param_eq]; exact hT₀Z₀ τ)
      (fun τ ↦ by rw [hpt_param_eq]; exact hZ₀T₀ τ)
  have hadd : CubicalMultiplication.HasIntegralAddition (p := P.d) Z_T :=
    ERH.hasIntegralAddition_of_integralEquiv Z₀ Z_T L_J L_Jinv hLJ₀ hLJinv₀ hLJ_inv hZ_T_from_Z₀ hadd₀
  have hconj_endo (c : P.Φ s → ℂ_[P.d]) (G₀ : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d))
      (hG₀ : ∀ τ, rescale c (T₀ τ) = (seriesToCp (G₀ τ)).subst T₀) :
      (∀ τ, constantCoeff (G₀ τ) = 0) ∧
      ∀ τ, rescale c (T τ) = (seriesToCp ((L_Jinv τ).subst (fun k ↦ (G₀ k).subst L_J))).subst T := by
    have hG₀_zero (τ : P.Φ s) : constantCoeff (G₀ τ) = 0 := by
      apply Subtype.ext; change constantCoeff (seriesToCp (G₀ τ)) = 0
      have h1 := congrArg constantCoeff (hG₀ τ)
      rw [constantCoeff_rescale_mv, hT₀_zero τ] at h1
      have h2 : constantCoeff ((seriesToCp (G₀ τ)).subst T₀) = constantCoeff (seriesToCp (G₀ τ)) := by
        have hs := hasSubst_of_constantCoeff_zero hT₀_zero
        have h0 := constantCoeff_subst_eq_zero hs hT₀_zero (by
          rw [map_sub, constantCoeff_C, sub_self] :
            constantCoeff (seriesToCp (G₀ τ) - C (constantCoeff (seriesToCp (G₀ τ)))) = 0)
        rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom hs, subst_C,
          map_sub, constantCoeff_C, sub_eq_zero] at h0
        exact h0
      exact h2.symm.trans h1.symm
    refine ⟨hG₀_zero, fun τ ↦ ?_⟩
    have hsub_G₀ : HasSubst (fun k ↦ (G₀ k).subst L_J) :=
      hasSubst_of_constantCoeff_zero fun k ↦
        constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hLJ₀) hLJ₀ (hG₀_zero k)
    have hres_T : rescale c (T τ) = (seriesToCp (L_Jinv τ)).subst (fun k ↦ rescale c (T₀ k)) := by
      have hres_sub : HasSubst (fun k ↦ rescale c (T₀ k)) :=
        hasSubst_of_constantCoeff_zero fun k ↦ by rw [constantCoeff_rescale_mv, hT₀_zero k]
      rw [hT_eq_sum, map_sum]; dsimp only [L_Jinv]
      rw [map_sum, ← coe_substAlgHom hres_sub, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_mul, seriesToCp, map_C, map_X, show rescale c (C ((M_inv τ k : valRingCp P.d) : ℂ_[P.d])) =
        C ((M_inv τ k : valRingCp P.d) : ℂ_[P.d]) by rw [rescale_eq_subst, subst_C], map_mul,
        coe_substAlgHom hres_sub, subst_C, subst_X hres_sub]; rfl
    rw [hres_T, show (fun k ↦ rescale c (T₀ k)) = fun k ↦ (seriesToCp (G₀ k)).subst T₀ from funext hG₀,
      seriesToCp, map_subst hsub_G₀,
      subst_comp_subst_apply (hsub_G₀.map _) (hasSubst_of_constantCoeff_zero hT₀)]
    congr 1; funext k
    rw [← seriesToCp, show seriesToCp ((G₀ k).subst L_J) =
        (seriesToCp (G₀ k)).subst (fun m ↦ seriesToCp (L_J m)) by
        rw [seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hLJ₀)],
      subst_comp_subst_apply
        (hasSubst_of_constantCoeff_zero fun m ↦ by rw [seriesToCp, constantCoeff_map, hLJ₀ m]; rfl)
        (hasSubst_of_constantCoeff_zero hT₀),
      show (fun m ↦ (seriesToCp (L_J m)).subst T) = T₀ from funext fun m ↦ (hT₀_from_T m).symm]
  have hend (a : 𝓞 (P.E s)) (τ : P.Φ s) :
      ∃ G : MvPowerSeries (P.Φ s) (valRingCp P.d),
        rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T τ) = (seriesToCp G).subst T := by
    choose G₀ hG₀ using hend₀ a
    exact ⟨_, (hconj_endo _ G₀ hG₀).2 τ⟩
  obtain ⟨y_tor⟩ := aux_unmarked_torsion_points (P := P) (s := s) hj u S.lattice cm hz h₀
    ((IsLocalRing.residue (valRingCp P.d)).comp β)
  let : ModuleObj ℤ A := New.instModuleObjInt
  let : ModuleObj ℤ ((Over.pullback b).obj A) := New.instModuleObjObjOverSchemePullback (R := ℤ) (A := A) b
  obtain ⟨G_p0, hGp0, hfin_fd0, hfin_le0⟩ :=
    aux_primeLaw_degree_of_specialFibre (P := P) (s := s) U t β hV hz h₀ hβ hx
      (Variety.isGroupBaseChange_counit (O := ℤ) b (A := A))
      (by rw [Module.finrank_fintype_fun_eq_card, finrank_eq_two_mul_card_infinitePlace, Nat.mul_comm])
      (fun a ↦ (y_tor a).val) (Subtype.val_injective.comp y_tor.injective)
      (fun a ↦ (y_tor a).property) (by rw [Fintype.card_fin])
  obtain ⟨hGp0_zero, hGp_conj⟩ := hconj_endo (fun _ ↦ (P.d : ℂ_[P.d])) G_p0 hGp0
  let G_p (τ : P.Φ s) : MvPowerSeries (P.Φ s) (valRingCp P.d) :=
    (L_Jinv τ).subst (fun k ↦ (G_p0 k).subst L_J)
  let κ := IsLocalRing.ResidueField (valRingCp P.d)
  let res := IsLocalRing.residue (valRingCp P.d)
  let hquot_equiv :
      (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p0 τ).map res)) ≃ₐ[κ]
      (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p τ).map res)) := by
    refine algEquiv_quotient_of_strictEquiv
      (fun τ ↦ (L_Jinv τ).map res) (fun τ ↦ (L_J τ).map res)
      (fun τ ↦ (G_p0 τ).map res) (fun τ ↦ (G_p τ).map res)
      (fun τ ↦ by rw [constantCoeff_map, hLJinv₀ τ, map_zero])
      (fun τ ↦ by rw [constantCoeff_map, hLJ₀ τ, map_zero])
      (fun τ ↦ by rw [constantCoeff_map, hGp0_zero τ, map_zero])
      (fun τ ↦ by rw [← map_subst (hasSubst_of_constantCoeff_zero hLJ₀), hLJinv_J τ, map_X])
      (fun τ ↦ by rw [← map_subst (hasSubst_of_constantCoeff_zero hLJinv₀), hLJ_inv τ, map_X])
      (fun τ ↦ ?_)
    have hsub_G : HasSubst (fun k ↦ (G_p0 k).subst L_J) :=
      hasSubst_of_constantCoeff_zero fun k ↦
        constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hLJ₀) hLJ₀ (hGp0_zero k)
    dsimp only [G_p]; rw [map_subst hsub_G]; congr 1; funext k
    rw [map_subst (hasSubst_of_constantCoeff_zero hLJ₀)]
  have hfin_fd : FiniteDimensional κ
      (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p τ).map res)) :=
    Module.Finite.equiv hquot_equiv.toLinearEquiv
  have hfin_le : Module.finrank κ
      (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (G_p τ).map res)) ≤
      P.d ^ auxOrbitHeight P s := by
    rw [← LinearEquiv.finrank_eq hquot_equiv.toLinearEquiv]; exact hfin_le0
  have hread (W : A.left.Opens) (hW : LandsIn (integralZero (A := A) β) W)
      (g : PointFn A.left) (hg : g.IsRegularOn W) :
      ∃ h : MvPowerSeries (P.Φ s) (valRingCp P.d),
        ((g _ x).map ιₚ).subst Z_T = seriesToCp h ∧
          constantCoeff h = g _ (integralZero (A := A) β) := by
    have hJW : LandsIn J_pt W := New.MarkedFrame.landsIn_of_constantCoeff (by rw [hJ₀]; exact hW)
    have hxW : LandsIn x W := by
      apply New.MarkedFrame.landsIn_of_constantCoeff
      have hx0 : specMap (MvPowerSeries.constantCoeff (σ := P.Φ s) (R := ℂ)) ≫ x = atGeneric U.expMap 0 := by
        simpa only [mul_zero] using hx.constantCoeff_comp
      rw [hx0]
      have hspec_eq : specMap (ιₚ (p := P.d)) ≫ atGeneric U.expMap 0 =
          specMap (valRingCp P.d).subtype ≫ integralZero (A := A) β := by
        rw [atGeneric_expMap_zero, integralZero, ← Category.assoc, ← Category.assoc]
        congr 1
        change Spec.map (CommRingCat.ofHom (ιₚ (p := P.d))) ≫ Spec.map (CommRingCat.ofHom (algebraMap (embValRing (p := P.d)) ℂ)) =
          Spec.map (CommRingCat.ofHom (valRingCp P.d).subtype) ≫ Spec.map (CommRingCat.ofHom β)
        rw [← Spec.map_comp, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ (hβ a).symm))
      have hlands_cp : LandsIn (specMap (ιₚ (p := P.d)) ≫ atGeneric U.expMap 0) W :=
        hspec_eq ▸ hW.comp _
      rw [landsIn_iff_mem] at hlands_cp ⊢
      have hpt : (specMap (ιₚ (p := P.d))) (IsLocalRing.closedPoint ℂ_[P.d]) = IsLocalRing.closedPoint ℂ :=
        Subsingleton.elim _ _
      change (atGeneric U.expMap 0) ((specMap (ιₚ (p := P.d))) (IsLocalRing.closedPoint ℂ_[P.d])) ∈ W at hlands_cp
      rwa [hpt] at hlands_cp
    refine ⟨(g _ J_pt).subst L_J, ?_, ?_⟩
    · have hbase : (g _ x).map ιₚ = (seriesToCp (g _ J_pt)).subst T₀ := by
        have h1 := hg (CommRingCat.ofHom (MvPowerSeries.map (σ := P.Φ s) (ιₚ (p := P.d)))) x hxW
        have h2 := hg (CommRingCat.ofHom (coordinatePullback T₀ hT₀_zero)) J_pt hJW
        have hcoord : coordinatePullback T₀ hT₀_zero (g _ J_pt) = (seriesToCp (g _ J_pt)).subst T₀ :=
          substAlgHom_apply (hasSubst_of_constantCoeff_zero hT₀_zero) (seriesToCp (g _ J_pt))
        rw [← hcoord]
        exact h1.symm.trans ((congrArg (g _) hcmp).trans h2)
      rw [hbase, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT₀_zero)
        (hasSubst_of_constantCoeff_zero hZ_T₀)]
      have hT₀Z : (fun σ ↦ (T₀ σ).subst Z_T) = fun σ ↦ seriesToCp (L_J σ) := funext fun σ ↦ by
        rw [hT₀_from_T σ, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hT₀)
          (hasSubst_of_constantCoeff_zero hZ_T₀),
          show (fun k ↦ (T k).subst Z_T) = MvPowerSeries.X from funext hTZ, MvPowerSeries.subst_self, id_eq]
      rw [hT₀Z, seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hLJ₀)]
    · have h1 := hg (CommRingCat.ofHom (MvPowerSeries.constantCoeff : MvPowerSeries (P.Φ s) (valRingCp P.d) →+* valRingCp P.d)) J_pt hJW
      have hcc : constantCoeff ((g _ J_pt).subst L_J) = constantCoeff (g _ J_pt) := by
        have hs := hasSubst_of_constantCoeff_zero hLJ₀
        have h0 := constantCoeff_subst_eq_zero hs hLJ₀ (by
          rw [map_sub, constantCoeff_C, sub_self] :
            constantCoeff (g _ J_pt - C (constantCoeff (g _ J_pt))) = 0)
        rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom hs, subst_C,
          map_sub, constantCoeff_C, sub_eq_zero] at h0
        exact h0
      exact hcc.trans (h1.symm.trans (congrArg (g _) hJ₀))
  exact ⟨T, Z_T, Z₀, L_J, L_Jinv, G_p, hT₀, hT₁, hZ_T₀, hTZ, hZT, hZ₀_zero, hT₀Z₀, hZ₀T₀,
    hLJ₀, ⟨hLJinv₀,fun _ ↦ rfl⟩, fun _ ↦ rfl, hT₀_from_T, hZ_T_from_Z₀, hadd, hend, hGp_conj, ⟨hfin_fd, hfin_le⟩, hread⟩

end AuxFormalGroup

/-! ## §3. Full Residue-Field Torus, Place-Decomposed Equivariant Chart & Finrank Squeeze at `p = P.d` -/

section AuxFullTorusAndChart

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
variable (P : Parameters k) (s : ℕ) [PadicPlace P.d]

/-- Finite places of `P.E s` lying above the auxiliary norm prime `P.d`. -/
abbrev AuxPlace := {w : FinPlace (P.E s) // w ∈ finPlacesAbove (P.E s) P.d}

/-- Full residue-field torus `∏_{w ∣ P.d} (𝓞 (P.E s) / w)ˣ` (covers BOTH ramified `e_w = 2`
and unramified `e_w = 1` places uniformly, with ZERO `hu`!). -/
abbrev auxFullTorus := ∀ w : AuxPlace P s, (𝓞 (P.E s) ⧸ w.1.asIdeal)ˣ

omit [PadicPlace P.d] in
private lemma card_auxResField (w : AuxPlace P s) :
    Fintype.card (𝓞 (P.E s) ⧸ w.1.asIdeal) = P.d ^ (w.1.asIdeal.inertiaDeg ℤ) := by
  have hd_mem : (P.d : 𝓞 (P.E s)) ∈ w.1.asIdeal := (mem_finPlacesAbove_iff P.d_prime).1 w.2
  rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
  exact w.1.q_eq_pow_inertiaDeg hd_mem

omit [PadicPlace P.d] in
lemma coprime_card_auxFullTorus :
    Nat.Coprime (Fintype.card (auxFullTorus P s)) P.d := by
  rw [Fintype.card_pi]
  refine Nat.coprime_prod_left_iff.2 fun w _ ↦ ?_
  have hcard_u : Fintype.card (𝓞 (P.E s) ⧸ w.1.asIdeal)ˣ = P.d ^ w.1.asIdeal.inertiaDeg ℤ - 1 := by
    rw [Fintype.card_units, card_auxResField P s w]
  rw [hcard_u]
  have hpos : 0 < w.1.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos w.1.asIdeal ℤ
  have hge1 : 1 ≤ P.d ^ w.1.asIdeal.inertiaDeg ℤ := Nat.one_le_pow _ _ P.d_prime.pos
  have hdvd : P.d ∣ P.d ^ w.1.asIdeal.inertiaDeg ℤ := dvd_pow_self P.d hpos.ne'
  rw [Nat.coprime_comm, P.d_prime.coprime_iff_not_dvd]
  intro hsub
  have h1 : P.d ∣ 1 := by
    have := Nat.dvd_sub hdvd hsub
    rwa [Nat.sub_sub_self hge1] at this
  exact P.d_prime.not_dvd_one h1

/-- Integral inverse of `|auxFullTorus P s|` in `valRingCp P.d`. -/
def auxFullTorusCardInv : valRingCp P.d :=
  ((isUnit_integer_iff_norm_eq_one.2
    ((coprime_card_auxFullTorus P s).symm.norm_natCast_eq_one ℂ_[P.d]) :
    IsUnit ((Fintype.card (auxFullTorus P s) : ℕ) : valRingCp P.d)).unit⁻¹ : (valRingCp P.d)ˣ).val

omit [PadicPlace P.d] in
lemma auxFullTorusCardInv_mul_card :
    auxFullTorusCardInv P s * (Fintype.card (auxFullTorus P s) : valRingCp P.d) = 1 := by
  dsimp only [auxFullTorusCardInv]
  exact ((isUnit_integer_iff_norm_eq_one.2
    ((coprime_card_auxFullTorus P s).symm.norm_natCast_eq_one ℂ_[P.d]) :
    IsUnit ((Fintype.card (auxFullTorus P s) : ℕ) : valRingCp P.d)).val_inv_mul)

/-- Existence and uniqueness of the Teichmüller root of unity in `ℂ_[P.d]ˣ` lifting any
residue-field unit at a complex embedding `σ : P.E s →+* ℂ` (works for BOTH ramified and
unramified places!). -/
private lemma existsUnique_teichmuller_at_emb (σ : P.E s →+* ℂ)
    (u : (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp σ)).asIdeal)ˣ) :
    let w : AuxPlace P s := ⟨placeOfEmb (ιₚ.comp σ),
      (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩
    let q := P.d ^ w.1.asIdeal.inertiaDeg ℤ
    ∃! ζ : ℂ_[P.d]ˣ, ζ ^ (q - 1) = 1 ∧
      ∀ a : 𝓞 (P.E s), Ideal.Quotient.mk w.1.asIdeal a = u.val →
        ‖(ζ : ℂ_[P.d]) - ιₚ (σ (a : P.E s))‖ < 1 := by
  intro w q
  have hf_pos : 0 < w.1.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos w.1.asIdeal ℤ
  have hq_gt1 : 1 < q := one_lt_pow₀ P.d_prime.one_lt hf_pos.ne'
  have hqm1_pos : 0 < q - 1 := by omega
  have hcop_qm1 : P.d.Coprime (q - 1) := by
    have hdvd : P.d ∣ q := dvd_pow_self P.d hf_pos.ne'
    rw [P.d_prime.coprime_iff_not_dvd]
    intro hsub
    have h1 : P.d ∣ 1 := by have := Nat.dvd_sub hdvd hsub; rwa [Nat.sub_sub_self hq_gt1.le] at this
    exact P.d_prime.not_dvd_one h1
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective u.val
  have ha₀_not : a₀ ∉ w.1.asIdeal := by
    intro hmem
    have h0 : (u.val : 𝓞 (P.E s) ⧸ w.1.asIdeal) = 0 := by
      rw [← ha₀]; exact (Ideal.Quotient.eq_zero_iff_mem).2 hmem
    exact u.ne_zero h0
  have ha₀_pow : a₀ ^ (q - 1) - 1 ∈ w.1.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, ha₀]
    have hc : Fintype.card (𝓞 (P.E s) ⧸ w.1.asIdeal)ˣ = q - 1 := by
      rw [Fintype.card_units, card_auxResField P s w]
    have hpow1 : u ^ (q - 1) = 1 := by rw [← hc]; exact pow_card_eq_one
    rw [← Units.val_pow_eq_pow_val, hpow1, Units.val_one, sub_self]
  let x : ℂ_[P.d] := ιₚ (σ (a₀ : P.E s))
  have hx_pow : ‖x ^ (q - 1) - 1‖ < 1 := by
    have hmem := (mem_placeOfEmb (ιₚ.comp σ) (a₀ ^ (q - 1) - 1)).1 ha₀_pow
    simpa [x] using hmem
  -- Existence: `X ^ (q - 1) - 1` splits completely over `IsAlgClosed ℂ_[P.d]`.
  let f : Polynomial ℂ_[P.d] := Polynomial.X ^ (q - 1) - 1
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C 1 hqm1_pos.ne'
  have hf_splits : f.Splits := IsAlgClosed.splits f
  have hprod_eq : (f.roots.map fun z ↦ x - z).prod = x ^ (q - 1) - 1 := by
    have hev := hf_splits.eval_eq_prod_roots_of_monic hf_monic x
    simpa [f] using hev.symm
  have hprod_norm : (f.roots.map fun z ↦ ‖x - z‖).prod < 1 := by
    have h1 : ‖(f.roots.map fun z ↦ x - z).prod‖ = (f.roots.map fun z ↦ ‖x - z‖).prod := by
      induction f.roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]
    rw [← h1, hprod_eq]; exact hx_pow
  have hex_root : ∃ z ∈ f.roots, ‖x - z‖ < 1 := by
    by_contra! hall
    have hge1 : (1 : ℝ) ≤ (f.roots.map fun z ↦ ‖x - z‖).prod := by
      have hge_m : ∀ s : Multiset ℂ_[P.d], (∀ z ∈ s, (1 : ℝ) ≤ ‖x - z‖) → (1 : ℝ) ≤ (s.map fun z ↦ ‖x - z‖).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro hs
          rw [Multiset.map_cons, Multiset.prod_cons]
          exact one_le_mul_of_one_le_of_one_le (hs a (Multiset.mem_cons_self a s))
            (ih fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz))
      exact hge_m f.roots hall
    linarith
  obtain ⟨z, hz_mem, hz_lt⟩ := hex_root
  have hz_pow : z ^ (q - 1) = 1 := by
    have hrt := (Polynomial.mem_roots hf_monic.ne_zero).1 hz_mem
    simpa [f, sub_eq_zero] using hrt
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hqm1_pos.ne'] at hz_pow; exact zero_ne_one hz_pow
  let ζ₀ : ℂ_[P.d]ˣ := Units.mk0 z hz_ne
  have hζ₀_pow : ζ₀ ^ (q - 1) = 1 := Units.ext (by simpa [ζ₀] using hz_pow)
  have hζ₀_lt (a : 𝓞 (P.E s)) (ha : Ideal.Quotient.mk w.1.asIdeal a = u.val) :
      ‖(ζ₀ : ℂ_[P.d]) - ιₚ (σ (a : P.E s))‖ < 1 := by
    have hdiff_mem : a₀ - a ∈ w.1.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ha₀, ha, sub_self]
    have hdiff_lt : ‖x - ιₚ (σ (a : P.E s))‖ < 1 := by
      have h := (mem_placeOfEmb (ιₚ.comp σ) (a₀ - a)).1 hdiff_mem
      simpa [x] using h
    have hsplit : (ζ₀ : ℂ_[P.d]) - ιₚ (σ (a : P.E s)) = (z - x) + (x - ιₚ (σ (a : P.E s))) := by
      change z - _ = _; ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (by rwa [norm_sub_rev]) hdiff_lt)
  refine ⟨ζ₀, ⟨hζ₀_pow, hζ₀_lt⟩, fun ζ' ⟨hζ'_pow, hζ'_lt⟩ ↦ ?_⟩
  -- Uniqueness: if `ζ' / ζ₀` is a `(q - 1)`-th root of unity with `‖ζ' / ζ₀ - 1‖ < 1`, then `ζ' = ζ₀`.
  have hnorm_sub : ‖(ζ' : ℂ_[P.d]) - (ζ₀ : ℂ_[P.d])‖ < 1 := by
    have hsplit : (ζ' : ℂ_[P.d]) - (ζ₀ : ℂ_[P.d]) =
        ((ζ' : ℂ_[P.d]) - ιₚ (σ (a₀ : P.E s))) - ((ζ₀ : ℂ_[P.d]) - ιₚ (σ (a₀ : P.E s))) := by ring
    rw [hsplit, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (hζ'_lt a₀ ha₀) (by rw [norm_neg]; exact hζ₀_lt a₀ ha₀))
  have hζ₀_norm : ‖(ζ₀ : ℂ_[P.d])‖ = 1 :=
    (isOfFinOrder_iff_pow_eq_one.2 ⟨q - 1, hqm1_pos, by simpa [ζ₀] using hz_pow⟩).norm_eq_one
  let r : ℂ_[P.d] := (ζ' : ℂ_[P.d]) * ((ζ₀ : ℂ_[P.d]))⁻¹
  have hr_pow : r ^ (q - 1) = 1 := by
    dsimp only [r]; rw [mul_pow, inv_pow]
    have h1 : (ζ' : ℂ_[P.d]) ^ (q - 1) = 1 := congrArg Units.val hζ'_pow
    rw [h1, show (ζ₀ : ℂ_[P.d]) ^ (q - 1) = 1 from congrArg Units.val hζ₀_pow, inv_one, mul_one]
  have hr_lt : ‖r - 1‖ < 1 := by
    have h1 : r - 1 = ((ζ' : ℂ_[P.d]) - (ζ₀ : ℂ_[P.d])) * ((ζ₀ : ℂ_[P.d]))⁻¹ := by
      dsimp only [r]; field_simp [ζ₀.ne_zero]
    rw [h1, norm_mul, norm_inv, hζ₀_norm, inv_one, mul_one]
    exact hnorm_sub
  by_contra hne
  have hr_ne1 : r ≠ 1 := fun h1 ↦ hne (Units.ext (eq_of_mul_inv_eq_one h1))
  have hsum_zero : ∑ j ∈ Finset.range (q - 1), r ^ j = 0 := by
    have hgeom := mul_geom_sum r (q - 1)
    rw [hr_pow, sub_self] at hgeom
    exact (mul_eq_zero.1 hgeom).resolve_left (sub_ne_zero.2 hr_ne1)
  have hsum_sub : ‖(∑ j ∈ Finset.range (q - 1), r ^ j) - ((q - 1 : ℕ) : ℂ_[P.d])‖ < 1 := by
    have heq : (∑ j ∈ Finset.range (q - 1), r ^ j) - ((q - 1 : ℕ) : ℂ_[P.d]) =
        ∑ j ∈ Finset.range (q - 1), (r ^ j - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [heq]
    have hr_le : ‖r‖ ≤ 1 := by
      have h1 : r = (r - 1) + 1 := by ring
      rw [h1]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hr_lt.le norm_one.le)
    have hpow_le_r (j : ℕ) : ‖r ^ j - 1‖ ≤ ‖r - 1‖ := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hsplit : r ^ (j + 1) - 1 = r ^ j * (r - 1) + (r ^ j - 1) := by ring
        rw [hsplit]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
          (by rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hr_le)) ih)
    exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (r - 1))
      fun j _ ↦ hpow_le_r j).trans_lt hr_lt
  rw [hsum_zero, zero_sub, norm_neg, hcop_qm1.norm_natCast_eq_one ℂ_[P.d]] at hsum_sub
  exact lt_irrefl 1 hsum_sub

/-- Universal Teichmüller character of `auxFullTorus P s` at any complex embedding `σ : P.E s →+* ℂ`
(both ramified and unramified places!). -/
def embAuxTorusWeight (σ : P.E s →+* ℂ) : auxFullTorus P s →* ℂ_[P.d]ˣ where
  toFun η :=
    let w : AuxPlace P s := ⟨placeOfEmb (ιₚ.comp σ),
      (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩
    (existsUnique_teichmuller_at_emb P s σ (η w)).choose
  map_one' := by
    let w : AuxPlace P s := ⟨placeOfEmb (ιₚ.comp σ),
      (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩
    have hspec := (existsUnique_teichmuller_at_emb P s σ (1 : (𝓞 (P.E s) ⧸ w.1.asIdeal)ˣ)).choose_spec
    exact hspec.2 1 ⟨one_pow _, fun a ha ↦ by
      have hmem : a - 1 ∈ w.1.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, ha]; simp
      have h := (mem_placeOfEmb (ιₚ.comp σ) (a - 1)).1 hmem
      rw [Units.val_one, norm_sub_rev]; simpa using h⟩ |>.symm
  map_mul' η₁ η₂ := by
    let w : AuxPlace P s := ⟨placeOfEmb (ιₚ.comp σ),
      (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩
    have h1 := (existsUnique_teichmuller_at_emb P s σ (η₁ w)).choose_spec.1
    have h2 := (existsUnique_teichmuller_at_emb P s σ (η₂ w)).choose_spec.1
    have h12 := (existsUnique_teichmuller_at_emb P s σ ((η₁ * η₂) w)).choose_spec
    refine (h12.2 _ ⟨by rw [mul_pow, h1.1, h2.1, mul_one], fun a ha ↦ ?_⟩).symm
    obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (η₁ w).val
    obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective (η₂ w).val
    have hdiff_mem : a₁ * a₂ - a ∈ w.1.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ha₁, ha₂, ha]; simp
    have hdiff_lt : ‖ιₚ (σ ((a₁ * a₂ : 𝓞 (P.E s)) : P.E s)) - ιₚ (σ (a : P.E s))‖ < 1 := by
      have h := (mem_placeOfEmb (ιₚ.comp σ) (a₁ * a₂ - a)).1 hdiff_mem
      simpa using h
    let z₁ := (existsUnique_teichmuller_at_emb P s σ (η₁ w)).choose
    let z₂ := (existsUnique_teichmuller_at_emb P s σ (η₂ w)).choose
    have hz₁_le : ‖(z₁ : ℂ_[P.d])‖ ≤ 1 := by
      have hq_pos : 0 < P.d ^ w.1.asIdeal.inertiaDeg ℤ - 1 :=
        Nat.sub_pos_of_lt (one_lt_pow₀ P.d_prime.one_lt (Ideal.inertiaDeg_pos w.1.asIdeal ℤ).ne')
      exact (isOfFinOrder_iff_pow_eq_one.2 ⟨_, hq_pos, congrArg Units.val h1.1⟩).norm_eq_one.le
    have ha₂_le : ‖ιₚ (σ (a₂ : P.E s))‖ ≤ 1 := norm_ringOfIntegers_le (ιₚ.comp σ) a₂
    have hprod_lt : ‖(z₁ : ℂ_[P.d]) * (z₂ : ℂ_[P.d]) - ιₚ (σ (a₁ : P.E s)) * ιₚ (σ (a₂ : P.E s))‖ < 1 := by
      have hsp : (z₁ : ℂ_[P.d]) * (z₂ : ℂ_[P.d]) - ιₚ (σ (a₁ : P.E s)) * ιₚ (σ (a₂ : P.E s)) =
          (z₁ : ℂ_[P.d]) * ((z₂ : ℂ_[P.d]) - ιₚ (σ (a₂ : P.E s))) +
            ((z₁ : ℂ_[P.d]) - ιₚ (σ (a₁ : P.E s))) * ιₚ (σ (a₂ : P.E s)) := by ring
      rw [hsp]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hz₁_le).trans_lt (h2.2 a₂ ha₂)
      · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) ha₂_le).trans_lt (h1.2 a₁ ha₁)
    have hsplit : ((z₁ * z₂ : ℂ_[P.d]ˣ) : ℂ_[P.d]) - ιₚ (σ (a : P.E s)) =
        ((z₁ : ℂ_[P.d]) * (z₂ : ℂ_[P.d]) - ιₚ (σ (a₁ : P.E s)) * ιₚ (σ (a₂ : P.E s))) +
        (ιₚ (σ ((a₁ * a₂ : 𝓞 (P.E s)) : P.E s)) - ιₚ (σ (a : P.E s))) := by
      simp only [Units.val_mul, map_mul]; ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hprod_lt hdiff_lt)

lemma embAuxTorusWeight_pow_eq_one (σ : P.E s →+* ℂ) (η : auxFullTorus P s) :
    embAuxTorusWeight P s σ η ^ (P.d ^ (placeOfEmb (ιₚ.comp σ)).asIdeal.inertiaDeg ℤ - 1) = 1 :=
  (existsUnique_teichmuller_at_emb P s σ (η ⟨placeOfEmb (ιₚ.comp σ),
    (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩)).choose_spec.1.1

lemma embAuxTorusWeight_spec (σ : P.E s →+* ℂ) (η : auxFullTorus P s) (a : 𝓞 (P.E s))
    (ha : Ideal.Quotient.mk (placeOfEmb (ιₚ.comp σ)).asIdeal a =
      (η ⟨placeOfEmb (ιₚ.comp σ), (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩).val) :
    ‖(embAuxTorusWeight P s σ η : ℂ_[P.d]) - ιₚ (σ (a : P.E s))‖ < 1 :=
  (existsUnique_teichmuller_at_emb P s σ _).choose_spec.1.2 a ha

lemma embAuxTorusWeight_norm_eq_one (σ : P.E s →+* ℂ) (η : auxFullTorus P s) :
    ‖(embAuxTorusWeight P s σ η : ℂ_[P.d])‖ = 1 := by
  have hpos : 0 < P.d ^ (placeOfEmb (ιₚ.comp σ)).asIdeal.inertiaDeg ℤ - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ P.d_prime.one_lt (Ideal.inertiaDeg_pos _ ℤ).ne')
  exact (isOfFinOrder_iff_pow_eq_one.2 ⟨_, hpos, congrArg Units.val (embAuxTorusWeight_pow_eq_one P s σ η)⟩).norm_eq_one

/-- Marked-place Teichmüller weight of `auxFullTorus P s` in `(valRingCp P.d)ˣ`. -/
def auxFullTorusWeightVal (τ : P.Φ s) (η : auxFullTorus P s) : (valRingCp P.d)ˣ :=
  (isUnit_integer_iff_norm_eq_one.2 (embAuxTorusWeight_norm_eq_one P s (Φ τ) η) :
    IsUnit (⟨(embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]), (embAuxTorusWeight_norm_eq_one P s (Φ τ) η).le⟩ :
      valRingCp P.d)).unit

lemma auxFullTorusWeightVal_coe (τ : P.Φ s) (η : auxFullTorus P s) :
    ((auxFullTorusWeightVal P s τ η : valRingCp P.d) : ℂ_[P.d]) = (embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) :=
  congrArg Subtype.val (IsUnit.unit_spec _)

lemma auxFullTorusWeightVal_mul (τ : P.Φ s) (η₁ η₂ : auxFullTorus P s) :
    auxFullTorusWeightVal P s τ (η₁ * η₂) = auxFullTorusWeightVal P s τ η₁ * auxFullTorusWeightVal P s τ η₂ := by
  apply Units.ext; apply Subtype.ext
  rw [Units.val_mul, Subring.coe_mul, auxFullTorusWeightVal_coe, auxFullTorusWeightVal_coe,
    auxFullTorusWeightVal_coe, map_mul, Units.val_mul]

/-- Frobenius covariance of `embAuxTorusWeight` for ANY pair of embeddings `(σ, σ')` with
`σ' x ≡ (σ x)^P.d (mod 𝔪)` for all `x ∈ 𝓞 (P.E s)`! -/
lemma embAuxTorusWeight_of_frobCongr {σ σ' : P.E s →+* ℂ}
    (hfrob : ∀ y : 𝓞 (P.E s), ‖ιₚ (σ' (y : P.E s) - (σ (y : P.E s)) ^ P.d)‖ < 1)
    (η : auxFullTorus P s) :
    embAuxTorusWeight P s σ' η = embAuxTorusWeight P s σ η ^ P.d := by
  have hpl : placeOfEmb (ιₚ.comp σ') = placeOfEmb (ιₚ.comp σ) := by
    apply IsDedekindDomain.HeightOneSpectrum.ext; ext y
    rw [mem_placeOfEmb, mem_placeOfEmb]
    have hpow : ‖ιₚ (σ (y : P.E s) ^ P.d)‖ < 1 ↔ ‖ιₚ (σ (y : P.E s))‖ < 1 := by
      rw [map_pow, norm_pow]; exact pow_lt_one_iff_of_nonneg (norm_nonneg _) P.d_prime.ne_zero
    change ‖ιₚ (σ' (y : P.E s))‖ < 1 ↔ ‖ιₚ (σ (y : P.E s))‖ < 1
    rw [← hpow]
    constructor
    · intro hlt
      have hs : ιₚ (σ (y : P.E s) ^ P.d) = ιₚ (σ' (y : P.E s)) - ιₚ (σ' (y : P.E s) - σ (y : P.E s) ^ P.d) := by
        rw [← map_sub]; ring_nf
      rw [hs, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hlt (by rw [norm_neg]; exact hfrob y))
    · intro hlt
      have hs : ιₚ (σ' (y : P.E s)) = ιₚ (σ' (y : P.E s) - σ (y : P.E s) ^ P.d) + ιₚ (σ (y : P.E s) ^ P.d) := by
        rw [← map_add]; ring_nf
      rw [hs]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hfrob y) hlt)
  let w' : AuxPlace P s := ⟨placeOfEmb (ιₚ.comp σ'), (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩
  let w : AuxPlace P s := ⟨placeOfEmb (ιₚ.comp σ), (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩
  have huniq := (existsUnique_teichmuller_at_emb P s σ' (η w')).choose_spec
  refine (huniq.2 (embAuxTorusWeight P s σ η ^ P.d) ⟨?_, fun a ha ↦ ?_⟩).symm
  · have hdeg : (w'.1.asIdeal.inertiaDeg ℤ) = (w.1.asIdeal.inertiaDeg ℤ) :=
      congrArg (fun v : FinPlace (P.E s) ↦ v.asIdeal.inertiaDeg ℤ) hpl
    rw [pow_right_comm, show (w'.1.asIdeal.inertiaDeg ℤ) = (placeOfEmb (ιₚ.comp σ)).asIdeal.inertiaDeg ℤ from hdeg,
      embAuxTorusWeight_pow_eq_one, one_pow]
  · have ha' : Ideal.Quotient.mk w.1.asIdeal a = (η w).val := by
      have hw_eq : w' = w := Subtype.ext hpl
      have hgen : ∀ (v₁ v₂ : AuxPlace P s) (hv : v₁ = v₂),
          Ideal.Quotient.mk v₁.1.asIdeal a = (η v₁).val → Ideal.Quotient.mk v₂.1.asIdeal a = (η v₂).val := by
        rintro v₁ _ rfl h; exact h
      exact hgen w' w hw_eq ha
    have hlt_a := embAuxTorusWeight_spec P s σ η a ha'
    have hpow_lt : ‖(embAuxTorusWeight P s σ η : ℂ_[P.d]) ^ P.d - ιₚ (σ (a : P.E s)) ^ P.d‖ < 1 := by
      set u := (embAuxTorusWeight P s σ η : ℂ_[P.d])
      set v := ιₚ (σ (a : P.E s))
      have hsp : u ^ P.d - v ^ P.d = (u - v) * ∑ j ∈ Finset.range P.d, u ^ j * v ^ (P.d - 1 - j) := by
        simpa [mul_comm] using (geom_sum₂_mul u v P.d).symm
      rw [hsp, norm_mul]
      have hsum_le : ‖∑ j ∈ Finset.range P.d, u ^ j * v ^ (P.d - 1 - j)‖ ≤ 1 := by
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
        rw [norm_mul, norm_pow, norm_pow]
        have h1 : ‖u‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) (embAuxTorusWeight_norm_eq_one P s σ η).le
        have h2 : ‖v‖ ^ (P.d - 1 - j) ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_ringOfIntegers_le (ιₚ.comp σ) a)
        exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) h1).trans h2
      exact (mul_le_of_le_one_right (norm_nonneg _) hsum_le).trans_lt hlt_a
    have hsplit : ((embAuxTorusWeight P s σ η ^ P.d : ℂ_[P.d]ˣ) : ℂ_[P.d]) - ιₚ (σ' (a : P.E s)) =
        ((embAuxTorusWeight P s σ η : ℂ_[P.d]) ^ P.d - ιₚ (σ (a : P.E s)) ^ P.d) -
        ιₚ (σ' (a : P.E s) - (σ (a : P.E s)) ^ P.d) := by
      simp only [Units.val_pow_eq_pow_val, map_sub, map_pow]; ring
    rw [hsplit, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hpow_lt (by rw [norm_neg]; exact hfrob a))

omit [PadicPlace P.d] in
private lemma tendsto_sub_pow_prime_pow_zero_aux {u v : ℂ_[P.d]}
    (hu1 : ‖u‖ ≤ 1) (hv1 : ‖v‖ ≤ 1) (huv : ‖u - v‖ < 1) :
    Tendsto (fun n : ℕ ↦ u ^ (P.d ^ n) - v ^ (P.d ^ n)) atTop (nhds 0) := by
  have hp_gt : 1 < (P.d : ℝ) := mod_cast P.d_prime.one_lt
  have hpinv_lt : (P.d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
  let r : ℝ := max ‖u - v‖ (P.d : ℝ)⁻¹
  have hr_nn : 0 ≤ r := le_max_of_le_left (norm_nonneg _)
  have hr_lt : r < 1 := max_lt huv hpinv_lt
  have hstep : ∀ a b : ℂ_[P.d], ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      ‖a ^ P.d - b ^ P.d‖ ≤ max (‖a - b‖ ^ 2) ((P.d : ℝ)⁻¹ * ‖a - b‖) := by
    intro a b ha hb
    set δ : ℂ_[P.d] := a - b
    have hab : a = δ + b := by dsimp [δ]; ring
    rw [hab, add_pow, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (le_max_of_le_left (sq_nonneg _)) fun j hj ↦ ?_
    have hj_lt : j < P.d := Finset.mem_range.1 hj
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    by_cases hj0 : j = 0
    · subst hj0; simp only [Nat.zero_add, pow_one, Nat.choose_one_right, norm_p_eq_inv]
      refine le_trans ?_ (le_max_right _ _)
      calc ‖δ‖ * ‖b‖ ^ (P.d - 1) * (P.d : ℝ)⁻¹
          ≤ ‖δ‖ * 1 * (P.d : ℝ)⁻¹ := by gcongr; exact pow_le_one₀ (norm_nonneg _) hb
        _ = (P.d : ℝ)⁻¹ * ‖δ‖ := by ring
    · have hj2 : 2 ≤ j + 1 := by omega
      have hδ_le : ‖δ‖ ≤ 1 := by
        dsimp [δ]; rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))
      refine le_trans ?_ (le_max_left _ _)
      calc ‖δ‖ ^ (j + 1) * ‖b‖ ^ (P.d - (j + 1)) * ‖(P.d.choose (j + 1) : ℂ_[P.d])‖
          ≤ ‖δ‖ ^ (j + 1) * 1 * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hb; exact IsUltrametricDist.norm_natCast_le_one ℂ_[P.d] _
        _ = ‖δ‖ ^ (j + 1) := by ring
        _ ≤ ‖δ‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hδ_le hj2
  have hbound : ∀ n : ℕ, ‖u ^ (P.d ^ n) - v ^ (P.d ^ n)‖ ≤ r ^ (n + 1) := by
    intro n; induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [pow_succ, pow_mul, pow_mul]
      refine (hstep _ _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu1)
        (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hv1)).trans (max_le ?_ ?_)
      · calc ‖u ^ (P.d ^ n) - v ^ (P.d ^ n)‖ ^ 2
            ≤ (r ^ (n + 1)) ^ 2 := by gcongr
          _ = r ^ (n + 1) * r ^ (n + 1) := sq _
          _ ≤ r ^ (n + 1) * r := by gcongr; exact pow_le_of_le_one hr_nn hr_lt.le (Nat.succ_ne_zero n)
          _ = r ^ (n + 2) := by rw [← pow_succ]
      · calc (P.d : ℝ)⁻¹ * ‖u ^ (P.d ^ n) - v ^ (P.d ^ n)‖
            ≤ r * r ^ (n + 1) := mul_le_mul (le_max_right _ _) ih (norm_nonneg _) hr_nn
          _ = r ^ (n + 2) := by rw [← pow_succ']
  refine squeeze_zero_norm (fun n ↦ hbound n) ?_
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).comp (tendsto_add_atTop_nat 1)

/-- **`𝓞 (P.E s)`-approximation of every `η : auxFullTorus P s`** (both ramified and unramified
places simultaneously!): there is `x : ℕ → 𝓞 (P.E s)` with `ιₚ (σ (x n)) → embAuxTorusWeight σ η`
for EVERY `σ : P.E s →+* ℂ`! -/
theorem exists_auxFullTorus_seq_tendsto (η : auxFullTorus P s) :
    ∃ x : ℕ → 𝓞 (P.E s), ∀ σ : P.E s →+* ℂ,
      Tendsto (fun n : ℕ ↦ ιₚ (σ (x n : P.E s))) atTop (nhds (embAuxTorusWeight P s σ η : ℂ_[P.d])) := by
  have hcop : Pairwise fun u v : AuxPlace P s ↦ IsCoprime u.1.asIdeal v.1.asIdeal := by
    intro u v huv
    exact Ideal.isCoprime_iff_sup_eq.2
      (u.1.isMaximal.coprime_of_ne v.1.isMaximal
        fun h ↦ huv (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext h)))
  choose lift hlift using fun w : AuxPlace P s ↦ Ideal.Quotient.mk_surjective (η w).val
  obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal hcop lift
  let L : ℕ := ∏ w : AuxPlace P s, w.1.asIdeal.inertiaDeg ℤ
  have hL_pos : 0 < L := Finset.prod_pos fun w _ ↦ Ideal.inertiaDeg_pos w.1.asIdeal ℤ
  refine ⟨fun n ↦ a ^ (P.d ^ (L * n)), fun σ ↦ ?_⟩
  let w : AuxPlace P s := ⟨placeOfEmb (ιₚ.comp σ),
    (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩
  have ha_quot : Ideal.Quotient.mk w.1.asIdeal a = (η w).val := by
    rw [← hlift w, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact ha w
  have hdiff : ‖ιₚ (σ (a : P.E s)) - (embAuxTorusWeight P s σ η : ℂ_[P.d])‖ < 1 := by
    rw [norm_sub_rev]; exact embAuxTorusWeight_spec P s σ η a ha_quot
  have ha1 : ‖ιₚ (σ (a : P.E s))‖ ≤ 1 := norm_ringOfIntegers_le (ιₚ.comp σ) a
  have hζ1 : ‖(embAuxTorusWeight P s σ η : ℂ_[P.d])‖ ≤ 1 := (embAuxTorusWeight_norm_eq_one P s σ η).le
  have htend := (tendsto_sub_pow_prime_pow_zero_aux P ha1 hζ1 hdiff).comp
    (tendsto_atTop_atTop_of_monotone (fun m n hmn ↦ Nat.mul_le_mul_left L hmn)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hL_pos⟩)
  have hfix (n : ℕ) : (embAuxTorusWeight P s σ η : ℂ_[P.d]) ^ (P.d ^ (L * n)) =
      (embAuxTorusWeight P s σ η : ℂ_[P.d]) := by
    have hdvd_f : w.1.asIdeal.inertiaDeg ℤ ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ w)
    obtain ⟨m, hm⟩ := hdvd_f
    have hpow_step : (embAuxTorusWeight P s σ η : ℂ_[P.d]) ^ (P.d ^ w.1.asIdeal.inertiaDeg ℤ) =
        (embAuxTorusWeight P s σ η : ℂ_[P.d]) := by
      have hge1 : 1 ≤ P.d ^ w.1.asIdeal.inertiaDeg ℤ := Nat.one_le_pow _ _ P.d_prime.pos
      have h1 : (embAuxTorusWeight P s σ η : ℂ_[P.d]) ^ (P.d ^ w.1.asIdeal.inertiaDeg ℤ - 1) = 1 :=
        congrArg Units.val (embAuxTorusWeight_pow_eq_one P s σ η)
      calc _ = (embAuxTorusWeight P s σ η : ℂ_[P.d]) ^ (P.d ^ w.1.asIdeal.inertiaDeg ℤ - 1) *
              (embAuxTorusWeight P s σ η : ℂ_[P.d]) := by rw [← pow_succ, Nat.sub_add_cancel hge1]
        _ = _ := by rw [h1, one_mul]
    have hiter : ∀ k : ℕ, (embAuxTorusWeight P s σ η : ℂ_[P.d]) ^ ((P.d ^ w.1.asIdeal.inertiaDeg ℤ) ^ k) =
        (embAuxTorusWeight P s σ η : ℂ_[P.d]) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, hpow_step]
    rw [hm, mul_assoc, pow_mul]; exact hiter (m * n)
  have hfun : (fun n : ℕ ↦ ιₚ (σ ((a ^ P.d ^ (L * n) : 𝓞 (P.E s)) : P.E s))) =
      fun n : ℕ ↦ (ιₚ (σ (a : P.E s)) ^ P.d ^ (L * n) -
        (embAuxTorusWeight P s σ η : ℂ_[P.d]) ^ P.d ^ (L * n)) + (embAuxTorusWeight P s σ η : ℂ_[P.d]) := by
    funext n
    rw [hfix n, show ((a ^ P.d ^ (L * n) : 𝓞 (P.E s)) : P.E s) = (a : P.E s) ^ P.d ^ (L * n) by push_cast; rfl,
      map_pow, map_pow]; ring
  rw [hfun]
  simpa using htend.add tendsto_const_nhds

private lemma coeff_subst_eq_of_strict_aux {σ R : Type} [Fintype σ] [CommRing R]
    (F : MvPowerSeries σ R) (T : σ → MvPowerSeries σ R)
    (hT₁ : ∀ i (d : σ →₀ ℕ), d.degree ≤ 1 → coeff d (T i) = coeff d (MvPowerSeries.X i : MvPowerSeries σ R))
    (d : σ →₀ ℕ) (hd : d.degree ≤ 1) :
    coeff d (F.subst T) = coeff d F := by
  have hT₀ (i : σ) : constantCoeff (T i) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hT₁ i 0 (by simp), coeff_zero_X]
  rw [MvPowerSeries.coeff_subst (hasSubst_of_constantCoeff_zero hT₀)]
  have hterm (e : σ →₀ ℕ) : coeff d (e.prod fun i n ↦ T i ^ n) = if e = d then 1 else 0 := by
    by_cases he : e.degree ≤ 1
    · rcases Nat.eq_zero_or_pos e.degree with he0 | he1
      · have hez : e = 0 := (Finsupp.degree_eq_zero_iff e).1 he0
        subst hez; simp [coeff_one, eq_comm]
      · have he_deg1 : e.degree = 1 := le_antisymm he he1
        obtain ⟨j, rfl⟩ : ∃ j, e = Finsupp.single j 1 := by
          obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := by
            by_contra! h; have : e = 0 := Finsupp.ext h; rw [this, map_zero] at he_deg1; omega
          have hle : e j ≤ e.degree := by
            rw [Finsupp.degree_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.2 hj)
          have hj1 : e j = 1 := by omega
          refine ⟨j, Finsupp.ext fun m ↦ ?_⟩
          by_cases hmj : m = j
          · subst hmj; simp [hj1]
          · rw [Finsupp.single_eq_of_ne hmj]; by_contra hm0
            have hpair : ({j, m} : Finset σ) ⊆ e.support := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact Finsupp.mem_support_iff.2 ‹_›
            have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ e x) hpair (fun _ _ _ ↦ Nat.zero_le _)
            rw [Finset.sum_pair (Ne.symm hmj)] at hsum
            have : e.degree = ∑ x ∈ e.support, e x := Finsupp.degree_apply e; omega
        rw [Finsupp.prod_single_index (h := fun i n ↦ T i ^ n) (pow_zero _), pow_one, hT₁ j d hd, coeff_X]
        by_cases h : d = Finsupp.single j 1 <;> simp [h, eq_comm]
    · push Not at he
      rw [ite_eq_right (fun h ↦ by subst h; omega)]
      have hord : ((e.degree : ℕ) : ℕ∞) ≤ (e.prod fun i n ↦ T i ^ n).order := by
        rw [Finsupp.prod, Finsupp.degree_apply]
        induction e.support using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.prod_insert hi, Nat.cast_add]
          have h1 : ((e i : ℕ) : ℕ∞) ≤ (T i ^ e i).order := by
            grw [← le_order_pow_of_constantCoeff_eq_zero _ (hT₀ i)]
          exact (add_le_add h1 ih).trans le_order_mul
      exact coeff_of_lt_order ((Nat.cast_lt.2 (by omega : d.degree < e.degree)).trans_le hord)
  simp_rw [hterm]
  rw [finsum_eq_sum_of_support_subset _ (s := {d})]
  · simp
  · intro e he; simp only [Function.mem_support, smul_ite, smul_zero, ne_eq] at he
    have : e = d := by by_contra hne; exact he (by simp [hne])
    simp [this]

omit [PadicPlace P.d] in
private lemma exists_strict_twoSided_inverse_aux {σ : Type} [Fintype σ] [DecidableEq σ]
    (Φ : σ → MvPowerSeries σ (valRingCp P.d))
    (hΦ₁ : ∀ i (d : σ →₀ ℕ), d.degree ≤ 1 →
      coeff d (Φ i) = coeff d (MvPowerSeries.X i : MvPowerSeries σ (valRingCp P.d))) :
    ∃ Ψ : σ → MvPowerSeries σ (valRingCp P.d),
      (∀ i, constantCoeff (Ψ i) = 0) ∧
      (∀ i (d : σ →₀ ℕ), d.degree ≤ 1 →
        coeff d (Ψ i) = coeff d (MvPowerSeries.X i : MvPowerSeries σ (valRingCp P.d))) ∧
      (∀ i, (Φ i).subst Ψ = MvPowerSeries.X i) ∧
      (∀ i, (Ψ i).subst Φ = MvPowerSeries.X i) := by
  obtain ⟨Ψ, hΨ₀, hΨ₁, hΦΨ⟩ := CMCartierParameters.strictRightInverse Φ hΦ₁
  obtain ⟨Φ', hΦ'₀, _, hΨΦ'⟩ := CMCartierParameters.strictRightInverse Ψ hΨ₁
  have hΦ'Φ : Φ' = Φ := by
    funext i
    have h := congrArg (fun f : MvPowerSeries σ (valRingCp P.d) ↦ f.subst Φ') (hΦΨ i)
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hΨ₀) (hasSubst_of_constantCoeff_zero hΦ'₀),
      show (fun j ↦ (Ψ j).subst Φ') = MvPowerSeries.X from funext hΨΦ',
      subst_X (hasSubst_of_constantCoeff_zero hΦ'₀)] at h
    exact h.symm.trans (congrFun MvPowerSeries.subst_self _)
  exact ⟨Ψ, hΨ₀, hΨ₁, hΦΨ, hΦ'Φ ▸ hΨΦ'⟩

/-- **Place-decomposed, `auxFullTorus`-equivariant strict integral chart at `p = P.d` (ZERO `hu`!):**
given ANY strict formal group chart `(T, Z_T)` on which `𝓞 (P.E s)` acts by integral series `hend`,
constructs `(Φ_dec, Ψ_dec, Mp, M_π)` such that `T_dec = Φ_dec ∘ T`, `Z_dec = Z_T ∘ Ψ_dec`,
`[P.d] = Mp` and `[rEInt] = M_π` are ALL place-decomposed and `auxFullTorus P s`-equivariant! -/
theorem exists_aux_place_fullTorus_equivariant_chart
    (T Z_T : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
    (hT₀ : ∀ τ, constantCoeff (T τ) = 0)
    (hT₁ : ∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (T τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) ℂ_[P.d]))
    (hZ_T₀ : ∀ τ, constantCoeff (Z_T τ) = 0)
    (hTZ : ∀ τ, (T τ).subst Z_T = MvPowerSeries.X τ)
    (hZT : ∀ τ, (Z_T τ).subst T = MvPowerSeries.X τ)
    (hend : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s),
      ∃ G : MvPowerSeries (P.Φ s) (valRingCp P.d),
        rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T τ) = (seriesToCp G).subst T) :
    ∃ (Φ_dec Ψ_dec Mp M_π : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d)),
      (∀ τ, constantCoeff (Φ_dec τ) = 0) ∧
      (∀ τ, constantCoeff (Ψ_dec τ) = 0) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
        coeff d (Φ_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp P.d))) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
        coeff d (Ψ_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp P.d))) ∧
      (∀ τ, (Φ_dec τ).subst Ψ_dec = MvPowerSeries.X τ) ∧
      (∀ τ, (Ψ_dec τ).subst Φ_dec = MvPowerSeries.X τ) ∧
      let T_dec (τ : P.Φ s) := (seriesToCp (Φ_dec τ)).subst T
      let Z_dec (τ : P.Φ s) := (Z_T τ).subst (fun σ ↦ seriesToCp (Ψ_dec σ))
      (∀ τ, constantCoeff (T_dec τ) = 0) ∧
      (∀ τ, constantCoeff (Z_dec τ) = 0) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
        coeff d (T_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) ℂ_[P.d])) ∧
      (∀ τ, (T_dec τ).subst Z_dec = MvPowerSeries.X τ) ∧
      (∀ τ, (Z_dec τ).subst T_dec = MvPowerSeries.X τ) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), coeff d (T_dec τ) ≠ 0 →
        ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ))) ∧
      (∀ (η : auxFullTorus P s) (τ : P.Φ s),
        rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (T_dec τ) =
          (embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) • T_dec τ) ∧
      (∀ τ, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T_dec τ) = (seriesToCp (Mp τ)).subst T_dec) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
        coeff d (Mp τ) = (P.d : valRingCp P.d) * coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp P.d))) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), coeff d (Mp τ) ≠ 0 →
        ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ))) ∧
      (∀ (η : auxFullTorus P s) (τ : P.Φ s),
        rescale (fun σ ↦ (auxFullTorusWeightVal P s σ η : valRingCp P.d)) (Mp τ) =
          (auxFullTorusWeightVal P s τ η : valRingCp P.d) • Mp τ) ∧
      (∀ τ, rescale (fun σ ↦ ιₚ (Φ σ (P.rE s))) (T_dec τ) = (seriesToCp (M_π τ)).subst T_dec) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
        coeff d (M_π τ) = ⟨ιₚ (Φ τ (P.rE s)), norm_phi_rE_le_one P s (Φ τ)⟩ *
          coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp P.d))) ∧
      (∀ τ (d : P.Φ s →₀ ℕ), coeff d (M_π τ) ≠ 0 →
        ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ))) ∧
      (∀ (η : auxFullTorus P s) (τ : P.Φ s),
        rescale (fun σ ↦ (auxFullTorusWeightVal P s σ η : valRingCp P.d)) (M_π τ) =
          (auxFullTorusWeightVal P s τ η : valRingCp P.d) • M_π τ) ∧
      (∀ (G_p : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d)),
        (∀ τ, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T τ) = (seriesToCp (G_p τ)).subst T) →
        ∀ τ, Mp τ = (Φ_dec τ).subst (fun σ ↦ (G_p σ).subst Ψ_dec)) := by
  have hT_sub : HasSubst T := hasSubst_of_constantCoeff_zero hT₀
  have hZT_sub : HasSubst Z_T := hasSubst_of_constantCoeff_zero hZ_T₀
  have hend_Z (a : 𝓞 (P.E s)) (τ : P.Φ s) :
      (rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T τ)).subst Z_T ∈ seriesToCp.range := by
    obtain ⟨G, hG⟩ := hend a τ
    refine ⟨G, ?_⟩
    rw [hG, subst_comp_subst_apply hT_sub hZT_sub,
      show (fun σ ↦ (T σ).subst Z_T) = MvPowerSeries.X from funext hTZ, MvPowerSeries.subst_self, id_eq]
  let placeProj (τ σ : P.Φ s) : ℂ_[P.d] :=
    if placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)) then 1 else 0
  let T_pl (τ : P.Φ s) : MvPowerSeries (P.Φ s) ℂ_[P.d] := rescale (placeProj τ) (T τ)
  have hTdec_term_mem (η : auxFullTorus P s) (τ : P.Φ s) :
      (rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (T_pl τ)).subst Z_T ∈ seriesToCp.range := by
    obtain ⟨x_pl, hx_pl⟩ := exists_placeIdempotent_seq_tendsto (E := P.E s) (p := P.d) (placeOfEmb (ιₚ.comp (Φ τ)))
    obtain ⟨x_tor, hx_tor⟩ := exists_auxFullTorus_seq_tendsto P s η
    have hresc_eq : rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (T_pl τ) =
        rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d]) * placeProj τ σ) (T τ) := by
      dsimp only [T_pl]; rw [rescale_rescale]; congr 2; funext σ; exact mul_comm _ _
    rw [hresc_eq]
    refine subst_rescale_mem_seriesToCp_of_tendsto (T τ) Z_T hZ_T₀
      (fun n σ ↦ ιₚ (Φ σ ((x_tor n * x_pl n : 𝓞 (P.E s)) : P.E s)))
      (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d]) * placeProj τ σ)
      (fun σ ↦ ?_) (fun n ↦ hend_Z (x_tor n * x_pl n) τ)
    have hmul : (fun n ↦ ιₚ (Φ σ ((x_tor n * x_pl n : 𝓞 (P.E s)) : P.E s))) =
        fun n ↦ ιₚ (Φ σ (x_tor n : P.E s)) * ιₚ (Φ σ (x_pl n : P.E s)) := by
      funext n; rw [show ((x_tor n * x_pl n : 𝓞 (P.E s)) : P.E s) = (x_tor n : P.E s) * (x_pl n : P.E s) by push_cast; rfl,
        map_mul, map_mul]
    rw [hmul]
    exact (hx_tor (Φ σ)).mul (hx_pl (Φ σ))
  choose A_term hA_term using hTdec_term_mem
  let Φ_dec (τ : P.Φ s) : MvPowerSeries (P.Φ s) (valRingCp P.d) :=
    auxFullTorusCardInv P s • ∑ η : auxFullTorus P s, ((auxFullTorusWeightVal P s τ η)⁻¹ : (valRingCp P.d)ˣ).val • A_term η τ
  let T_dec (τ : P.Φ s) : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
    ((auxFullTorusCardInv P s : valRingCp P.d) : ℂ_[P.d]) •
      ∑ η : auxFullTorus P s, ((embAuxTorusWeight P s (Φ τ) η)⁻¹ : ℂ_[P.d]) •
        rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (T_pl τ)
  have hTdec_eq_subst (τ : P.Φ s) : T_dec τ = (seriesToCp (Φ_dec τ)).subst T := by
    have hΦ_coe : seriesToCp (Φ_dec τ) = (T_dec τ).subst Z_T := by
      dsimp only [Φ_dec, T_dec]
      rw [seriesToCp_smul, map_sum, ← coe_substAlgHom hZT_sub, map_smul, map_sum]
      congr 1; refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [seriesToCp_smul, map_smul, coe_substAlgHom hZT_sub, hA_term η τ]
      congr 1
      apply mul_left_cancel₀ (Units.ne_zero (embAuxTorusWeight P s (Φ τ) η))
      rw [← auxFullTorusWeightVal_coe P s τ η, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one,
        auxFullTorusWeightVal_coe, mul_inv_cancel₀ (Units.ne_zero _)]
    rw [hΦ_coe, subst_comp_subst_apply hZT_sub hT_sub,
      show (fun σ ↦ (Z_T σ).subst T) = MvPowerSeries.X from funext hZT, MvPowerSeries.subst_self, id_eq]
  have hTdec₀ (τ : P.Φ s) : constantCoeff (T_dec τ) = 0 := by
    dsimp only [T_dec, T_pl]
    rw [smul_eq_C_mul, map_mul, map_sum, Finset.sum_eq_zero, mul_zero]
    intro η _; rw [smul_eq_C_mul, map_mul, constantCoeff_rescale_mv, constantCoeff_rescale_mv, hT₀ τ, mul_zero]
  have hTdec₁ (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (T_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) ℂ_[P.d]) := by
    dsimp only [T_dec, T_pl]; rw [coeff_smul, map_sum]
    by_cases hdx : d = Finsupp.single τ 1
    · subst hdx; rw [coeff_X, ite_eq_left rfl]
      have hterm (η : auxFullTorus P s) :
          coeff (Finsupp.single τ 1) (((embAuxTorusWeight P s (Φ τ) η)⁻¹ : ℂ_[P.d]) •
            rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (rescale (placeProj τ) (T τ))) = 1 := by
        rw [coeff_smul, coeff_rescale, coeff_rescale, hT₁ τ _ hd, coeff_X, ite_eq_left rfl,
          Finsupp.prod_single_index (h := fun r m ↦ (embAuxTorusWeight P s (Φ r) η : ℂ_[P.d]) ^ m) (pow_zero _),
          Finsupp.prod_single_index (h := fun r m ↦ placeProj τ r ^ m) (pow_zero _),
          pow_one, pow_one, mul_one]; simp [placeProj]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hcard := congrArg (valRingCp P.d).subtype (auxFullTorusCardInv_mul_card P s)
      simpa using hcard
    · rw [coeff_X, ite_eq_right hdx]
      have hterm (η : auxFullTorus P s) :
          coeff d (((embAuxTorusWeight P s (Φ τ) η)⁻¹ : ℂ_[P.d]) •
            rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (rescale (placeProj τ) (T τ))) = 0 := by
        rw [coeff_smul, coeff_rescale, coeff_rescale, hT₁ τ d hd, coeff_X, ite_eq_right hdx,
          mul_zero, mul_zero, mul_zero]
      rw [Finset.sum_eq_zero (fun η _ ↦ hterm η), mul_zero]
  have hΦdec₁ (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hd : d.degree ≤ 1) :
      coeff d (Φ_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp P.d)) := by
    apply Subtype.ext
    change coeff d (seriesToCp (Φ_dec τ)) = ((coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp P.d)) : valRingCp P.d) : ℂ_[P.d])
    rw [← coeff_subst_eq_of_strict_aux (seriesToCp (Φ_dec τ)) T hT₁ d hd, ← hTdec_eq_subst τ, hTdec₁ τ d hd]
    by_cases hdx : d = Finsupp.single τ 1 <;> simp [coeff_X, hdx]
  have hΦdec₀ (τ : P.Φ s) : constantCoeff (Φ_dec τ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hΦdec₁ τ 0 (by simp), coeff_zero_X]
  obtain ⟨Ψ_dec, hΨdec₀, hΨdec₁, hΦΨ, hΨΦ⟩ := exists_strict_twoSided_inverse_aux P Φ_dec hΦdec₁
  let Z_dec (τ : P.Φ s) : MvPowerSeries (P.Φ s) ℂ_[P.d] :=
    (Z_T τ).subst (fun σ ↦ seriesToCp (Ψ_dec σ))
  have hΨcp₀ (σ : P.Φ s) : constantCoeff (seriesToCp (Ψ_dec σ)) = 0 := by
    rw [seriesToCp, constantCoeff_map, hΨdec₀ σ, map_zero]
  have hΦcp₀ (σ : P.Φ s) : constantCoeff (seriesToCp (Φ_dec σ)) = 0 := by
    rw [seriesToCp, constantCoeff_map, hΦdec₀ σ, map_zero]
  have hZdec₀ (τ : P.Φ s) : constantCoeff (Z_dec τ) = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hΨcp₀) hΨcp₀ (hZ_T₀ τ)
  have hTdec_sub : HasSubst T_dec := hasSubst_of_constantCoeff_zero hTdec₀
  have hZdec_sub : HasSubst Z_dec := hasSubst_of_constantCoeff_zero hZdec₀
  have hTZdec (τ : P.Φ s) : (T_dec τ).subst Z_dec = MvPowerSeries.X τ := by
    rw [hTdec_eq_subst τ, subst_comp_subst_apply hT_sub hZdec_sub]
    have hT_Zdec (σ : P.Φ s) : (T σ).subst Z_dec = seriesToCp (Ψ_dec σ) := by
      dsimp only [Z_dec]
      rw [← subst_comp_subst_apply hZT_sub (hasSubst_of_constantCoeff_zero hΨcp₀), hTZ σ,
        subst_X (hasSubst_of_constantCoeff_zero hΨcp₀)]
    simp_rw [hT_Zdec]
    rw [seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hΨdec₀), hΦΨ τ, map_X]
  have hZTdec (τ : P.Φ s) : (Z_dec τ).subst T_dec = MvPowerSeries.X τ := by
    dsimp only [Z_dec]
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hΨcp₀) hTdec_sub]
    have hΨ_Tdec (σ : P.Φ s) : (seriesToCp (Ψ_dec σ)).subst T_dec = T σ := by
      rw [show T_dec = fun r ↦ (seriesToCp (Φ_dec r)).subst T from funext hTdec_eq_subst,
        ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hΦcp₀) hT_sub,
        seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hΦdec₀), hΨΦ σ, map_X, subst_X hT_sub]
    simp_rw [hΨ_Tdec]; exact hZT τ
  have hTdec_place (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hd : coeff d (T_dec τ) ≠ 0) :
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)) := by
    intro σ hσ; by_contra hne; apply hd
    dsimp only [T_dec, T_pl]; rw [coeff_smul, map_sum, Finset.sum_eq_zero, mul_zero]
    intro η _; rw [coeff_smul, coeff_rescale, coeff_rescale]
    have hprod0 : (d.prod fun r m ↦ placeProj τ r ^ m) = 0 := by
      rw [Finsupp.prod]; refine Finset.prod_eq_zero hσ ?_
      rw [show placeProj τ σ = 0 from ite_eq_right hne]; exact zero_pow (Finsupp.mem_support_iff.1 hσ)
    rw [hprod0, zero_mul, mul_zero, mul_zero]
  have hTdec_rescale_place (τ : P.Φ s) : rescale (placeProj τ) (T_dec τ) = T_dec τ := by
    ext d; rw [coeff_rescale]
    by_cases hd0 : coeff d (T_dec τ) = 0
    · rw [hd0, mul_zero]
    · have hprod1 : (d.prod fun r m ↦ placeProj τ r ^ m) = 1 := by
        rw [Finsupp.prod]; refine Finset.prod_eq_one fun σ hσ ↦ ?_
        rw [show placeProj τ σ = 1 from ite_eq_left (hTdec_place τ d hd0 σ hσ), one_pow]
      rw [hprod1, one_mul]
  have hTdec_equiv (η : auxFullTorus P s) (τ : P.Φ s) :
      rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (T_dec τ) =
        (embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) • T_dec τ := by
    dsimp only [T_dec]
    have hresc_smul (a : P.Φ s → ℂ_[P.d]) (c : ℂ_[P.d]) (f : MvPowerSeries (P.Φ s) ℂ_[P.d]) :
        rescale a (c • f) = c • rescale a f := by ext d; simp [coeff_rescale, mul_left_comm]
    rw [hresc_smul, map_sum, smul_comm]; congr 1
    rw [Finset.smul_sum]
    have hterm (ξ : auxFullTorus P s) :
        rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d]))
          (((embAuxTorusWeight P s (Φ τ) ξ)⁻¹ : ℂ_[P.d]) •
            rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) ξ : ℂ_[P.d])) (T_pl τ)) =
        (embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) •
          (((embAuxTorusWeight P s (Φ τ) (ξ * η))⁻¹ : ℂ_[P.d]) •
            rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) (ξ * η) : ℂ_[P.d])) (T_pl τ)) := by
      rw [hresc_smul, rescale_rescale, smul_smul]
      have hsc : (embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) * ((embAuxTorusWeight P s (Φ τ) (ξ * η))⁻¹ : ℂ_[P.d]) =
          ((embAuxTorusWeight P s (Φ τ) ξ)⁻¹ : ℂ_[P.d]) := by
        rw [map_mul, Units.val_mul]
        have h1 : (embAuxTorusWeight P s (Φ τ) ξ : ℂ_[P.d]) ≠ 0 := Units.ne_zero _
        have h2 : (embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) ≠ 0 := Units.ne_zero _
        field_simp [h1, h2]
      rw [hsc]; congr 3; funext σ; simp [map_mul, mul_comm]
    simp_rw [hterm]
    exact Fintype.sum_equiv (Equiv.mulRight η) _ _ (fun _ ↦ rfl)
  have hsubst_rescale (a : P.Φ s → ℂ_[P.d]) (F : MvPowerSeries (P.Φ s) ℂ_[P.d])
      (G : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d]) (hG : HasSubst G) :
      (rescale a F).subst G = F.subst (fun σ ↦ a σ • G σ) := by
    rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X a) hG]
    congr 1; funext σ
    change MvPowerSeries.subst G (a σ • (MvPowerSeries.X σ : MvPowerSeries (P.Φ s) ℂ_[P.d])) = a σ • G σ
    rw [subst_smul hG, subst_X hG]
  have hrescale_subst (a : P.Φ s → ℂ_[P.d]) (F : MvPowerSeries (P.Φ s) ℂ_[P.d])
      (G : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d]) (hG : HasSubst G) :
      rescale a (F.subst G) = F.subst (fun σ ↦ rescale a (G σ)) := by
    rw [rescale_eq_subst, subst_comp_subst_apply hG (HasSubst.smul_X a)]
    congr 1; funext σ; rw [← rescale_eq_subst]
  -- Helper: any integral `a : 𝓞 (P.E s)` gives a place-decomposed, `auxFullTorus`-equivariant series on `T_dec`!
  have hbuild_endo (a : 𝓞 (P.E s)) :
      ∃ M_a : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d),
        (∀ τ, rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T_dec τ) = (seriesToCp (M_a τ)).subst T_dec) ∧
        (∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
          coeff d (M_a τ) = ⟨ιₚ (Φ τ (a : P.E s)), norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) a⟩ *
            coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp P.d))) ∧
        (∀ τ (d : P.Φ s →₀ ℕ), coeff d (M_a τ) ≠ 0 →
          ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ))) ∧
        (∀ (η : auxFullTorus P s) (τ : P.Φ s),
          rescale (fun σ ↦ (auxFullTorusWeightVal P s σ η : valRingCp P.d)) (M_a τ) =
            (auxFullTorusWeightVal P s τ η : valRingCp P.d) • M_a τ) ∧
        (∀ (G_a : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d)),
          (∀ τ, rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T τ) = (seriesToCp (G_a τ)).subst T) →
          ∀ τ, M_a τ = (Φ_dec τ).subst (fun σ ↦ (G_a σ).subst Ψ_dec)) := by
    choose G_a hGa using hend a
    have hGa₀ (σ : P.Φ s) : constantCoeff (G_a σ) = 0 := by
      apply Subtype.ext; change constantCoeff (seriesToCp (G_a σ)) = 0
      have h1 := congrArg constantCoeff (hGa σ)
      rw [constantCoeff_rescale_mv, hT₀ σ] at h1
      have h2 := coeff_subst_eq_of_strict_aux (seriesToCp (G_a σ)) T hT₁ 0 (by simp)
      simpa using h2.symm.trans h1.symm
    let M_a (τ : P.Φ s) : MvPowerSeries (P.Φ s) (valRingCp P.d) :=
      (Φ_dec τ).subst (fun σ ↦ (G_a σ).subst Ψ_dec)
    have hMa_subst (τ : P.Φ s) :
        rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T_dec τ) = (seriesToCp (M_a τ)).subst T_dec := by
      have hGa_sub : HasSubst (fun σ ↦ (G_a σ).subst Ψ_dec) :=
        hasSubst_of_constantCoeff_zero fun σ ↦
          constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hΨdec₀) hΨdec₀ (hGa₀ σ)
      have hresc_T (τ : P.Φ s) :
          rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T_dec τ) =
            (seriesToCp (Φ_dec τ)).subst (fun σ ↦ rescale (fun r ↦ ιₚ (Φ r (a : P.E s))) (T σ)) := by
        rw [hTdec_eq_subst τ, rescale_eq_subst,
          subst_comp_subst_apply hT_sub (HasSubst.smul_X _)]
        congr 1; funext σ; rw [← rescale_eq_subst]
      rw [hresc_T τ]
      simp_rw [hGa]
      dsimp only [M_a]
      rw [seriesToCp, map_subst hGa_sub, subst_comp_subst_apply (hGa_sub.map _) hTdec_sub]
      congr 1; funext σ
      rw [← seriesToCp, show seriesToCp ((G_a σ).subst Ψ_dec) =
          (seriesToCp (G_a σ)).subst (fun r ↦ seriesToCp (Ψ_dec r)) by
        rw [seriesToCp, map_subst (hasSubst_of_constantCoeff_zero hΨdec₀)],
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hΨcp₀) hTdec_sub,
        show (fun r ↦ (seriesToCp (Ψ_dec r)).subst T_dec) = T from funext fun r ↦ by
          rw [show T_dec = fun m ↦ (seriesToCp (Φ_dec m)).subst T from funext hTdec_eq_subst,
            ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hΦcp₀) hT_sub,
            seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hΦdec₀), hΨΦ r, map_X, subst_X hT_sub]]
    have hMa_eq_Z (τ : P.Φ s) : seriesToCp (M_a τ) = (rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T_dec τ)).subst Z_dec := by
      rw [hMa_subst τ, subst_comp_subst_apply hTdec_sub hZdec_sub,
        show (fun σ ↦ (T_dec σ).subst Z_dec) = MvPowerSeries.X from funext hTZdec, MvPowerSeries.subst_self, id_eq]
    have hMa₁ (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hd : d.degree ≤ 1) :
        coeff d (M_a τ) = ⟨ιₚ (Φ τ (a : P.E s)), norm_ringOfIntegers_le (ιₚ.comp (Φ τ)) a⟩ *
          coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp P.d)) := by
      apply Subtype.ext
      change coeff d (seriesToCp (M_a τ)) = _
      rw [← coeff_subst_eq_of_strict_aux (seriesToCp (M_a τ)) T_dec hTdec₁ d hd, ← hMa_subst τ,
        coeff_rescale, hTdec₁ τ d hd]
      by_cases hdx : d = Finsupp.single τ 1
      · subst hdx; simp [coeff_X]
      · simp [coeff_X, hdx]
    have hZdec_place (τ : P.Φ s) : rescale (placeProj τ) (Z_dec τ) = Z_dec τ := by
      have hT_res : (fun σ ↦ (rescale (placeProj τ) (T_dec σ))) =
          fun σ ↦ if placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)) then T_dec σ else 0 := by
        funext σ; split_ifs with hpl
        · have hpeq : placeProj τ = placeProj σ := by funext r; simp [placeProj, hpl]
          rw [hpeq, hTdec_rescale_place σ]
        · ext d; rw [coeff_rescale, map_zero]
          by_cases hd0 : coeff d (T_dec σ) = 0
          · rw [hd0, mul_zero]
          · by_cases hde0 : d = 0
            · subst hde0; exfalso; exact hd0 (by rw [coeff_zero_eq_constantCoeff_apply, hTdec₀ σ])
            · obtain ⟨r, hr⟩ : ∃ r, d r ≠ 0 := by by_contra! h; exact hde0 (Finsupp.ext h)
              have hr_pl := hTdec_place σ d hd0 r (Finsupp.mem_support_iff.2 hr)
              have hprod0 : (d.prod fun m j ↦ placeProj τ m ^ j) = 0 := by
                rw [Finsupp.prod]; refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hr) ?_
                rw [show placeProj τ r = 0 from ite_eq_right (hr_pl.symm ▸ hpl)]; exact zero_pow hr
              rw [hprod0, zero_mul]
      have hsub1 : (rescale (placeProj τ) (Z_dec τ)).subst T_dec = rescale (placeProj τ) (MvPowerSeries.X τ) := by
        rw [← hZTdec τ, hsubst_rescale (placeProj τ) (Z_dec τ) T_dec hTdec_sub,
          hrescale_subst (placeProj τ) (Z_dec τ) T_dec hTdec_sub]
        congr 1; funext σ
        rw [congrFun hT_res σ]; simp only [placeProj]; split_ifs <;> simp
      have hX_res : rescale (placeProj τ) (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) ℂ_[P.d]) = MvPowerSeries.X τ := by
        ext d; rw [coeff_rescale, coeff_X]; split_ifs with h
        · subst h; simp [placeProj]
        · simp
      rw [hX_res] at hsub1
      have hcomp := congrArg (fun f : MvPowerSeries (P.Φ s) ℂ_[P.d] ↦ f.subst Z_dec) hsub1
      rw [subst_comp_subst_apply hTdec_sub hZdec_sub,
        show (fun σ ↦ (T_dec σ).subst Z_dec) = MvPowerSeries.X from funext hTZdec, MvPowerSeries.subst_self,
        id_eq, subst_X hZdec_sub] at hcomp
      exact hcomp
    have hMa_place (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hd : coeff d (M_a τ) ≠ 0) :
        ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)) := by
      have hres_Ma : rescale (placeProj τ) (seriesToCp (M_a τ)) = seriesToCp (M_a τ) := by
        rw [hMa_eq_Z τ, hrescale_subst (placeProj τ) _ Z_dec hZdec_sub]
        have hZ_eq : (fun σ ↦ rescale (placeProj τ) (Z_dec σ)) =
            fun σ ↦ placeProj τ σ • Z_dec σ := funext fun σ ↦ by
          by_cases hpl : placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ))
          · have hpeq : placeProj τ = placeProj σ := by funext r; simp [placeProj, hpl]
            rw [hpeq, hZdec_place σ, show placeProj σ σ = 1 from ite_eq_left rfl, one_smul]
          · rw [show placeProj τ σ = 0 from ite_eq_right hpl, zero_smul]
            have hT_zero : (rescale (placeProj τ) (Z_dec σ)).subst T_dec = 0 := by
              rw [hsubst_rescale (placeProj τ) (Z_dec σ) T_dec hTdec_sub]
              have h1 : (fun r ↦ placeProj τ r • T_dec r) = fun r ↦ rescale (placeProj τ) (T_dec r) := funext fun r ↦ by
                by_cases hr : placeOfEmb (ιₚ.comp (Φ r)) = placeOfEmb (ιₚ.comp (Φ τ))
                · have hpeq : placeProj τ = placeProj r := by funext m; simp [placeProj, hr]
                  rw [hpeq, hTdec_rescale_place r, show placeProj r r = 1 from ite_eq_left rfl, one_smul]
                · rw [show placeProj τ r = 0 from ite_eq_right hr, zero_smul]
                  ext e; rw [coeff_rescale, map_zero]
                  by_cases he0 : coeff e (T_dec r) = 0
                  · rw [he0, mul_zero]
                  · by_cases hez : e = 0
                    · subst hez; exfalso; exact he0 (by rw [coeff_zero_eq_constantCoeff_apply, hTdec₀ r])
                    · obtain ⟨m, hm⟩ : ∃ m, e m ≠ 0 := by by_contra! h; exact hez (Finsupp.ext h)
                      have hm_pl := hTdec_place r e he0 m (Finsupp.mem_support_iff.2 hm)
                      have hprod0 : (e.prod fun j l ↦ placeProj τ j ^ l) = 0 := by
                        rw [Finsupp.prod]; refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) ?_
                        rw [show placeProj τ m = 0 from ite_eq_right (hm_pl.symm ▸ hr)]; exact zero_pow hm
                      rw [hprod0, zero_mul]
              rw [h1, ← hrescale_subst (placeProj τ) (Z_dec σ) T_dec hTdec_sub, hZTdec σ]
              ext e; rw [coeff_rescale, coeff_X, map_zero]
              split_ifs with he
              · subst he; simp [placeProj, hpl]
              · simp
            have hc := congrArg (fun f ↦ f.subst Z_dec) hT_zero
            rw [subst_comp_subst_apply hTdec_sub hZdec_sub,
              show (fun r ↦ (T_dec r).subst Z_dec) = MvPowerSeries.X from funext hTZdec, MvPowerSeries.subst_self,
              id_eq, ← coe_substAlgHom hZdec_sub, map_zero] at hc
            exact hc
        rw [hZ_eq, ← hsubst_rescale (placeProj τ) _ Z_dec hZdec_sub,
          rescale_rescale, mul_comm (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (placeProj τ),
          ← rescale_rescale, hTdec_rescale_place τ]
      intro σ hσ; by_contra hne; apply hd
      apply Subtype.ext; change coeff d (seriesToCp (M_a τ)) = 0
      rw [← hres_Ma, coeff_rescale]
      have hprod0 : (d.prod fun r m ↦ placeProj τ r ^ m) = 0 := by
        rw [Finsupp.prod]; refine Finset.prod_eq_zero hσ ?_
        rw [show placeProj τ σ = 0 from ite_eq_right hne]; exact zero_pow (Finsupp.mem_support_iff.1 hσ)
      rw [hprod0, zero_mul]
    have hZdec_equiv (η : auxFullTorus P s) (τ : P.Φ s) :
        rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (Z_dec τ) =
          (embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) • Z_dec τ := by
      have h1 : (rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (Z_dec τ)).subst T_dec =
          ((embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) • Z_dec τ).subst T_dec := by
        rw [hsubst_rescale _ (Z_dec τ) T_dec hTdec_sub, subst_smul hTdec_sub, hZTdec τ]
        have hsub : (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d]) • T_dec σ) =
            fun σ ↦ rescale (fun r ↦ (embAuxTorusWeight P s (Φ r) η : ℂ_[P.d])) (T_dec σ) := funext fun σ ↦
          (hTdec_equiv η σ).symm
        rw [hsub, ← hrescale_subst _ (Z_dec τ) T_dec hTdec_sub, hZTdec τ]
        ext d; rw [coeff_rescale, coeff_smul, coeff_X]
        split_ifs with hd
        · subst hd; simp
        · simp
      have hc := congrArg (fun f ↦ f.subst Z_dec) h1
      rw [subst_comp_subst_apply hTdec_sub hZdec_sub, subst_comp_subst_apply hTdec_sub hZdec_sub,
        show (fun r ↦ (T_dec r).subst Z_dec) = MvPowerSeries.X from funext hTZdec, MvPowerSeries.subst_self,
        id_eq, id_eq] at hc
      exact hc
    have hMa_equiv (η : auxFullTorus P s) (τ : P.Φ s) :
        rescale (fun σ ↦ (auxFullTorusWeightVal P s σ η : valRingCp P.d)) (M_a τ) =
          (auxFullTorusWeightVal P s τ η : valRingCp P.d) • M_a τ := by
      ext d
      change coeff d (seriesToCp (rescale (fun σ ↦ (auxFullTorusWeightVal P s σ η : valRingCp P.d)) (M_a τ))) =
        coeff d (seriesToCp ((auxFullTorusWeightVal P s τ η : valRingCp P.d) • M_a τ))
      have hmap_res : seriesToCp (rescale (fun σ ↦ (auxFullTorusWeightVal P s σ η : valRingCp P.d)) (M_a τ)) =
          rescale (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])) (seriesToCp (M_a τ)) := by
        ext e; simp [seriesToCp, coeff_rescale, Finsupp.prod, auxFullTorusWeightVal_coe]
      rw [hmap_res, seriesToCp_smul, auxFullTorusWeightVal_coe, hMa_eq_Z τ,
        hrescale_subst _ _ Z_dec hZdec_sub]
      have hZ_eq : (fun σ ↦ rescale (fun r ↦ (embAuxTorusWeight P s (Φ r) η : ℂ_[P.d])) (Z_dec σ)) =
          fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d]) • Z_dec σ := funext fun σ ↦ hZdec_equiv η σ
      rw [hZ_eq, ← hsubst_rescale _ _ Z_dec hZdec_sub, rescale_rescale,
        mul_comm (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (fun σ ↦ (embAuxTorusWeight P s (Φ σ) η : ℂ_[P.d])),
        ← rescale_rescale, hTdec_equiv η τ]
      have hresc_smul : rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) ((embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) • T_dec τ) =
          (embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) • rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T_dec τ) := by
        ext e; simp [coeff_rescale, mul_left_comm]
      rw [hresc_smul, subst_smul hZdec_sub]
    have hMa_conj (G_a' : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d))
        (hGa' : ∀ τ, rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T τ) = (seriesToCp (G_a' τ)).subst T)
        (τ : P.Φ s) : M_a τ = (Φ_dec τ).subst (fun σ ↦ (G_a' σ).subst Ψ_dec) := by
      have hG_eq : G_a = G_a' := funext fun σ ↦ by
        have h1 : (seriesToCp (G_a σ)).subst T = (seriesToCp (G_a' σ)).subst T := (hGa σ).symm.trans (hGa' σ)
        have h2 := congrArg (fun f ↦ f.subst Z_T) h1
        rw [subst_comp_subst_apply hT_sub hZT_sub, subst_comp_subst_apply hT_sub hZT_sub,
          show (fun r ↦ (T r).subst Z_T) = MvPowerSeries.X from funext hTZ, MvPowerSeries.subst_self,
          id_eq, id_eq] at h2
        ext d; exact congrArg (coeff d) h2
      rw [← hG_eq]
    exact ⟨M_a, hMa_subst, hMa₁, hMa_place, hMa_equiv, hMa_conj⟩
  obtain ⟨Mp, hMp_subst, hMp₁, hMp_place, hMp_equiv, hMp_conj⟩ := hbuild_endo (P.d : 𝓞 (P.E s))
  obtain ⟨M_π, hMπ_subst, hMπ₁, hMπ_place, hMπ_equiv, -⟩ := hbuild_endo (rEInt P s)
  have hTdec_fun : (fun τ ↦ (seriesToCp (Φ_dec τ)).subst T) = T_dec := funext fun τ ↦ (hTdec_eq_subst τ).symm
  refine ⟨Φ_dec, Ψ_dec, Mp, M_π, hΦdec₀, hΨdec₀, hΦdec₁, hΨdec₁, hΦΨ, hΨΦ, ?_, hZdec₀, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hMp_place, hMp_equiv, ?_, ?_, hMπ_place, hMπ_equiv, ?_⟩
  · intro τ; dsimp only; rw [← hTdec_eq_subst τ]; exact hTdec₀ τ
  · intro τ d hd; dsimp only; rw [← hTdec_eq_subst τ]; exact hTdec₁ τ d hd
  · intro τ; dsimp only; rw [← hTdec_eq_subst τ]; exact hTZdec τ
  · intro τ; dsimp only; rw [hTdec_fun]; exact hZTdec τ
  · intro τ d hd; dsimp only at hd; rw [← hTdec_eq_subst τ] at hd; exact hTdec_place τ d hd
  · intro η τ; dsimp only; rw [← hTdec_eq_subst τ]; exact hTdec_equiv η τ
  · intro τ; dsimp only; rw [← hTdec_eq_subst τ, hTdec_fun]; simpa only [map_natCast] using hMp_subst τ
  · intro τ d hd
    have h1 := hMp₁ τ d hd
    apply Subtype.ext; exact congrArg Subtype.val h1 |>.trans (by simp [map_natCast])
  · intro τ; dsimp only; rw [← hTdec_eq_subst τ, hTdec_fun]; simpa only [rEInt_coe] using hMπ_subst τ
  · intro τ d hd; simpa only [rEInt_coe] using hMπ₁ τ d hd
  · intro G_p hGp τ; exact hMp_conj G_p (fun σ ↦ by simpa only [map_natCast] using hGp σ) τ

/-! ### Orbit Dichotomies, Simultaneous Weighted-Order Finrank Squeeze, and Cartier Charts at `p = P.d` -/

/-- The single-place Teichmüller map `u ↦ embAuxTorusWeight σ (Function.update 1 w u)` is injective. -/
lemma embAuxTorusWeight_injective_single (σ : P.E s →+* ℂ) :
    let w : AuxPlace P s := ⟨placeOfEmb (ιₚ.comp σ),
      (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)⟩
    Function.Injective (fun u : (𝓞 (P.E s) ⧸ w.1.asIdeal)ˣ ↦
      embAuxTorusWeight P s σ (Function.update (1 : auxFullTorus P s) w u)) := by
  intro w u₁ u₂ heq
  suffices hker : ∀ u : (𝓞 (P.E s) ⧸ w.1.asIdeal)ˣ,
      embAuxTorusWeight P s σ (Function.update (1 : auxFullTorus P s) w u) = 1 → u = 1 by
    have hmul : Function.update (1 : auxFullTorus P s) w (u₁ * u₂⁻¹) =
        Function.update (1 : auxFullTorus P s) w u₁ * (Function.update (1 : auxFullTorus P s) w u₂)⁻¹ := by
      ext v; by_cases hv : v = w
      · subst hv; simp
      · simp [hv]
    have h1 : embAuxTorusWeight P s σ (Function.update (1 : auxFullTorus P s) w (u₁ * u₂⁻¹)) = 1 := by
      dsimp only at heq
      rw [hmul, map_mul, map_inv, heq, mul_inv_cancel]
    exact eq_of_mul_inv_eq_one (hker _ h1)
  intro u hu
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective u.val
  have hlt := embAuxTorusWeight_spec P s σ (Function.update (1 : auxFullTorus P s) w u) a (by
    simpa [w] using ha)
  rw [hu, Units.val_one, norm_sub_rev] at hlt
  have hmem : a - 1 ∈ w.1.asIdeal := (mem_placeOfEmb (ιₚ.comp σ) (a - 1)).2 (by simpa using hlt)
  apply Units.ext
  rw [← ha, Units.val_one, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk w.1.asIdeal), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.2 hmem

omit [PadicPlace P.d] in
private lemma hdvd_of_cyclic_aux {K : Type} [Field K] [Fintype K] {L : ℕ}
    (hcard : Fintype.card K = P.d ^ L) (χ : Kˣ →* ℂ_[P.d]ˣ) (hχ_inj : Function.Injective χ)
    (e : ℕ → ℕ) (x₀ : ℕ)
    (hpow_eq : ∀ u : Kˣ, χ u ^ (∑ a ∈ Finset.range L, e a * P.d ^ a) = χ u ^ (P.d ^ x₀)) :
    ((P.d : ℤ) ^ L - 1) ∣ (∑ a ∈ Finset.range L, (e a : ℤ) * (P.d : ℤ) ^ a) - (P.d : ℤ) ^ x₀ := by
  obtain ⟨u, hu_ord⟩ : ∃ u : Kˣ, orderOf u = Fintype.card Kˣ :=
    IsCyclic.exists_ofOrder_eq_natCard.imp fun u hu ↦ by rwa [Nat.card_eq_fintype_card] at hu
  have hu_eq : u ^ (∑ a ∈ Finset.range L, e a * P.d ^ a) = u ^ (P.d ^ x₀) := by
    apply hχ_inj; rw [map_pow, map_pow]; exact hpow_eq u
  have hcard_u : orderOf u = P.d ^ L - 1 := by rw [hu_ord, Fintype.card_units, hcard]
  have h1_le : 1 ≤ P.d ^ L := Nat.one_le_pow L P.d P.d_prime.pos
  have hcast_ord : ((orderOf u : ℕ) : ℤ) = (P.d : ℤ) ^ L - 1 := by
    rw [hcard_u, Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_one]
  have hdiv_z : ((orderOf u : ℕ) : ℤ) ∣
      ((∑ a ∈ Finset.range L, e a * P.d ^ a : ℕ) : ℤ) - ((P.d ^ x₀ : ℕ) : ℤ) := by
    have hzpow : u ^ (((∑ a ∈ Finset.range L, e a * P.d ^ a : ℕ) : ℤ) - ((P.d ^ x₀ : ℕ) : ℤ)) = 1 := by
      rw [zpow_sub, zpow_natCast, zpow_natCast, hu_eq, mul_inv_cancel]
    exact orderOf_dvd_iff_zpow_eq_one.2 hzpow
  rw [hcast_ord] at hdiv_z
  simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using hdiv_z

lemma embAuxTorusWeight_ramBlockPermG_iter (r₀ : Row (ramBlock P s) true) (j : ℕ) (η : auxFullTorus P s) :
    embAuxTorusWeight P s (Φ ((ramBlockPermG P s)^[j] r₀).val) η =
      embAuxTorusWeight P s (Φ r₀.val) η ^ (P.d ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',
      embAuxTorusWeight_of_frobCongr P s (norm_phi_ramBlockPermG_sub_pow_lt_one P s _),
      ih, ← pow_mul, ← pow_succ]

lemma placeOfEmb_ramBlockPermG_iter (r₀ : Row (ramBlock P s) true) (j : ℕ) :
    placeOfEmb (ιₚ.comp (Φ ((ramBlockPermG P s)^[j] r₀).val)) = placeOfEmb (ιₚ.comp (Φ r₀.val)) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', placeOfEmb_ramBlockPermG, ih]

/-- On every ramified finite place `w` above `(P.δ)`, `ramBlockPermG P s` acts transitively on the
`f_w`-element marked fibre `{r ∈ RamRow | placeOfEmb (ιₚ ∘ Φ r) = w}` with minimal period `f_w`. -/
lemma ram_placeFibre_orbit (r₀ : Row (ramBlock P s) true) :
    let w := placeOfEmb (ιₚ.comp (Φ r₀.val))
    let f_w := w.asIdeal.inertiaDeg ℤ
    (ramBlockPermG P s)^[f_w] r₀ = r₀ ∧
    Set.InjOn (fun j ↦ (ramBlockPermG P s)^[j] r₀) (Finset.range f_w) ∧
    (Finset.range f_w).image (fun j ↦ ((ramBlockPermG P s)^[j] r₀).val) =
      Finset.univ.filter fun τ : P.Φ s ↦ placeOfEmb (ιₚ.comp (Φ τ)) = w := by
  intro w f_w
  have hw_mem : w ∈ finPlacesAbove (P.E s) P.d :=
    (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)
  have hr₀_ram : ‖ιₚ (Φ r₀.val (P.rE s))‖ < 1 := by
    have hp := r₀.property; simpa [ramBlock] using hp
  have he_w : w.asIdeal.ramificationIdx ℤ = 2 := by
    have h1 := ramificationIdx_E_at_d P s w (natCast_mem_placeOfEmb _)
    have hr_in : rEInt P s ∈ w.asIdeal := (rEInt_mem_placeOfEmb_iff P s (Φ r₀.val)).2 hr₀_ram
    simpa [hr_in] using h1
  let wA : AuxPlace P s := ⟨w, hw_mem⟩
  let χ : (𝓞 (P.E s) ⧸ w.asIdeal)ˣ →* ℂ_[P.d]ˣ :=
    { toFun := fun u ↦ embAuxTorusWeight P s (Φ r₀.val) (Function.update (1 : auxFullTorus P s) wA u)
      map_one' := by
        have h1 : Function.update (1 : auxFullTorus P s) wA 1 = 1 := by
          ext v; by_cases hv : v = wA <;> simp [hv]
        rw [h1, map_one]
      map_mul' := fun u₁ u₂ ↦ by
        have hm : Function.update (1 : auxFullTorus P s) wA (u₁ * u₂) =
            Function.update (1 : auxFullTorus P s) wA u₁ * Function.update (1 : auxFullTorus P s) wA u₂ := by
          ext v; simp only [Pi.mul_apply]; by_cases hv : v = wA
          · subst hv; simp
          · simp [hv]
        rw [hm, map_mul] }
  have hχ_inj : Function.Injective χ := embAuxTorusWeight_injective_single P s (Φ r₀.val)
  have hf_pos : 0 < f_w := Ideal.inertiaDeg_pos w.asIdeal ℤ
  have hinj : Set.InjOn (fun j ↦ (ramBlockPermG P s)^[j] r₀) (Finset.range f_w) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha_lt : a < f_w := Finset.mem_range.1 ha
    have hb_lt : b < f_w := Finset.mem_range.1 hb
    obtain ⟨u, hu_ord⟩ : ∃ u : (𝓞 (P.E s) ⧸ w.asIdeal)ˣ, orderOf u = Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal)ˣ :=
      IsCyclic.exists_ofOrder_eq_natCard.imp fun u hu ↦ by rwa [Nat.card_eq_fintype_card] at hu
    have hord_u : orderOf u = P.d ^ f_w - 1 := by
      rw [hu_ord, Fintype.card_units, card_auxResField P s wA]
    have hpow_eq : u ^ (P.d ^ a) = u ^ (P.d ^ b) := by
      apply hχ_inj; rw [map_pow, map_pow]
      change embAuxTorusWeight P s (Φ r₀.val) _ ^ P.d ^ a = embAuxTorusWeight P s (Φ r₀.val) _ ^ P.d ^ b
      rw [← embAuxTorusWeight_ramBlockPermG_iter, ← embAuxTorusWeight_ramBlockPermG_iter, hab]
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hb ha hab.symm hb_lt ha_lt hpow_eq.symm (Ne.symm hne) (by omega)
    have hpos_diff : 0 < P.d ^ b - P.d ^ a :=
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_right P.d_prime.one_lt hlt)
    have hdvd : P.d ^ f_w - 1 ∣ P.d ^ b - P.d ^ a := by
      rw [← hord_u, orderOf_dvd_iff_pow_eq_one]
      have h1 : u ^ (P.d ^ b - P.d ^ a) * u ^ P.d ^ a = 1 * u ^ P.d ^ a := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.pow_le_pow_right P.d_prime.pos hlt.le), one_mul, hpow_eq]
      exact mul_right_cancel h1
    have hle := Nat.le_of_dvd hpos_diff hdvd
    have hpb_lt : P.d ^ b < P.d ^ f_w := Nat.pow_lt_pow_right P.d_prime.one_lt hb_lt
    have hpa_pos : 1 ≤ P.d ^ a := Nat.one_le_pow a P.d P.d_prime.pos
    omega
  -- Upper bound `#{τ : P.Φ s | placeOfEmb (ιₚ ∘ Φ τ) = w} ≤ f_w` via unmarked partner embeddings above `w`.
  let fibΦ : Finset (P.Φ s) := Finset.univ.filter fun τ ↦ placeOfEmb (ιₚ.comp (Φ τ)) = w
  let fibEmb : Finset (P.E s →+* ℂ) := Finset.univ.filter fun σ ↦ placeOfEmb (ιₚ.comp σ) = w
  have hfibEmb_card : fibEmb.card = 2 * f_w := by
    rw [card_complexEmb_fibre_eq_localDeg P s w hw_mem, FinPlace.localDeg, he_w]
  let unmarkedEmb (τ : P.Φ s) : P.E s →+* ℂ := (starRingEnd ℂ).comp (Φ (P.partner s P.d 0 τ))
  have hunm_above (τ : P.Φ s) (hτ : τ ∈ fibΦ) : unmarkedEmb τ ∈ fibEmb := by
    have hτ_w : placeOfEmb (ιₚ.comp (Φ τ)) = w := (Finset.mem_filter.1 hτ).2
    have hτ_ram : ‖ιₚ (Φ τ (P.rE s))‖ < 1 := by
      rw [← rEInt_mem_placeOfEmb_iff, hτ_w]
      exact (rEInt_mem_placeOfEmb_iff P s (Φ r₀.val)).2 hr₀_ram
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hτ_w]
    let τ' := P.partner s P.d 0 τ
    have hagree_k : ∀ x : k, unmarkedEmb τ (algebraMap k (P.E s) x) = Φ τ (algebraMap k (P.E s) x) := by
      intro x
      change star (Φ τ' (algebraMap k (P.E s) x)) = Φ τ (algebraMap k (P.E s) x)
      have h1 : Φ τ' (algebraMap k (P.E s) x) = (P.placeRow s τ').embedding x :=
        RingHom.congr_fun (P.placeRow_embedding s τ').symm x
      have h2 : Φ τ (algebraMap k (P.E s) x) = (P.placeRow s τ).embedding x :=
        RingHom.congr_fun (P.placeRow_embedding s τ).symm x
      have hrow : P.placeRow s τ' = P.placeRow s τ := by
        dsimp only [τ']; rw [P.placeRow_partner s (P.coprime_q₁_d s).symm 0 τ, frobPlace_zero]
      rw [h1, h2, hrow]
      exact RingHom.congr_fun (NumberField.InfinitePlace.isReal_iff.1
        (NumberField.IsTotallyReal.isReal (P.placeRow s τ))) x
    have hagree_ζ : unmarkedEmb τ (P.ζ s) = Φ τ (P.ζ s) := by
      change star (Φ τ' (P.ζ s)) = Φ τ (P.ζ s)
      have h1 : Φ τ' (P.ζ s) = (Φ τ (P.ζ s))⁻¹ := by
        have hcop := (P.coprime_q₁_d s).symm
        have hcoord : (P.placeCoord s τ' : ZMod (P.q₁ s)) = -(P.placeCoord s τ : ZMod (P.q₁ s)) := by
          dsimp only [τ']; simp [P.placeCoord_partner s hcop]
        rw [P.phi_zeta_eq_zetaC_pow s τ', P.phi_zeta_eq_zetaC_pow s τ]
        have hne0 : P.zetaC s ^ (P.placeCoord s τ : ZMod (P.q₁ s)).val ≠ 0 :=
          pow_ne_zero _ ((P.isPrimitiveRoot_zetaC s).ne_zero (NeZero.ne _))
        apply mul_right_cancel₀ hne0
        rw [inv_mul_cancel₀ hne0, ← pow_add]
        have hmod : (P.placeCoord s τ' : ZMod (P.q₁ s)).val + (P.placeCoord s τ : ZMod (P.q₁ s)).val ≡
            0 [MOD P.q₁ s] := by
          rw [← ZMod.natCast_eq_natCast_iff]; push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hcoord, neg_add_cancel]
        simpa using isPrimitiveRoot_pow_eq_of_modEq (P.isPrimitiveRoot_zetaC s) hmod
      have hnorm : ‖Φ τ (P.ζ s)‖ = 1 :=
        ((P.isPrimitiveRoot_zeta (s := s)).map_of_injective (Φ τ).injective).norm'_eq_one (NeZero.ne _)
      rw [h1, star_inv₀, Complex.star_def, ← Complex.inv_eq_conj hnorm, inv_inv]
    let Kζ : IntermediateField k (P.E s) := IntermediateField.adjoin k ({P.ζ s} : Set (P.E s))
    let : NumberField Kζ := NumberField.of_tower (K := k) (L := P.E s) Kζ
    have hKζ_eq : ∀ z ∈ Kζ, unmarkedEmb τ z = Φ τ z := by
      intro z hz
      have hζ_int : IsIntegral k (P.ζ s) :=
        IsIntegral.of_pow (NeZero.pos (P.q₁ s)) ((P.isPrimitiveRoot_zeta (s := s)).pow_eq_one ▸ isIntegral_one)
      have hz' : z ∈ Algebra.adjoin k ({P.ζ s} : Set (P.E s)) := by
        have h1 : z ∈ Kζ.toSubalgebra := hz
        rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic] at h1
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz'
      · rintro _ rfl; exact hagree_ζ
      · intro c; exact hagree_k c
      · intro _ _ _ _ h1 h2; simp [h1, h2]
      · intro _ _ _ _ h1 h2; simp [h1, h2]
    let wK : Ideal (𝓞 Kζ) := (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal.under (𝓞 Kζ)
    have hunder_eq : (placeOfEmb (ιₚ.comp (unmarkedEmb τ))).asIdeal.under (𝓞 Kζ) = wK := by
      ext z
      change algebraMap (𝓞 Kζ) (𝓞 (P.E s)) z ∈ (placeOfEmb (ιₚ.comp (unmarkedEmb τ))).asIdeal ↔
        algebraMap (𝓞 Kζ) (𝓞 (P.E s)) z ∈ (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal
      rw [mem_placeOfEmb, mem_placeOfEmb]
      change ‖ιₚ (unmarkedEmb τ (z : P.E s))‖ < 1 ↔ ‖ιₚ (Φ τ (z : P.E s))‖ < 1
      rw [hKζ_eq (z : P.E s) z.val.2]
    have hw_d : (P.d : 𝓞 (P.E s)) ∈ (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal := natCast_mem_placeOfEmb _
    have he_vΦ : (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal.ramificationIdx ℤ = 2 := by
      rw [ramificationIdx_E_at_d P s _ hw_d, ite_eq_left ((rEInt_mem_placeOfEmb_iff P s (Φ τ)).2 hτ_ram)]
    have he_wK : wK.ramificationIdx ℤ = 1 := by
      let embK : Kζ →+* ℂ := (Φ τ).comp Kζ.val.toRingHom
      have hwK_eq : wK = (placeOfEmb (ιₚ.comp embK)).asIdeal := by
        ext z; change algebraMap (𝓞 Kζ) (𝓞 (P.E s)) z ∈ (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal ↔ _
        rw [mem_placeOfEmb, mem_placeOfEmb]; rfl
      let wKp : FinPlace Kζ := placeOfEmb (ιₚ.comp embK)
      have hdK : (P.d : 𝓞 Kζ) ∈ wKp.asIdeal := natCast_mem_placeOfEmb _
      have hnot_q1 : (P.q₁ s : 𝓞 Kζ) ∉ wKp.asIdeal := by
        intro hmem
        have hcop : (P.q₁ s).Coprime P.d := P.coprime_q₁_d s
        have hab := Nat.gcd_eq_gcd_ab (P.q₁ s) P.d
        rw [hcop.gcd_eq_one] at hab
        have h1 : (1 : 𝓞 Kζ) = (P.q₁ s : 𝓞 Kζ) * (Nat.gcdA (P.q₁ s) P.d : 𝓞 Kζ) +
            (P.d : 𝓞 Kζ) * (Nat.gcdB (P.q₁ s) P.d : 𝓞 Kζ) := by exact_mod_cast hab
        exact wKp.isPrime.one_notMem (by
          rw [h1]; exact wKp.asIdeal.add_mem (wKp.asIdeal.mul_mem_right _ hmem) (wKp.asIdeal.mul_mem_right _ hdK))
      have hζ_mem : P.ζ s ∈ Kζ := IntermediateField.mem_adjoin_simple_self k (P.ζ s)
      let ζK : 𝓞 Kζ := ⟨⟨P.ζ s, hζ_mem⟩, IsIntegral.of_pow (NeZero.pos (P.q₁ s)) (by
        have h1 : (⟨P.ζ s, hζ_mem⟩ : Kζ) ^ P.q₁ s = 1 := Subtype.ext (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one
        rw [h1]; exact isIntegral_one)⟩
      have hgen_Kζ : Algebra.adjoin k ({(⟨P.ζ s, hζ_mem⟩ : Kζ)} : Set Kζ) = ⊤ := by
        refine Subalgebra.map_injective (f := Kζ.val) Kζ.val.injective ?_
        rw [AlgHom.map_adjoin, Set.image_singleton, Algebra.map_top, IntermediateField.range_val]
        have hζ_int : IsIntegral k (P.ζ s) :=
          IsIntegral.of_pow (NeZero.pos (P.q₁ s)) ((P.isPrimitiveRoot_zeta (s := s)).pow_eq_one ▸ isIntegral_one)
        exact (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic).symm
      have hdiff := mem_differentIdeal_of_pow_eq_one k Kζ ζK
        (Subtype.ext (Subtype.ext (P.isPrimitiveRoot_zeta (s := s)).pow_eq_one)) hgen_Kζ
      have : Algebra.IsUnramifiedAt (𝓞 k) wKp.asIdeal :=
        not_dvd_differentIdeal_iff.1 fun h ↦ hnot_q1 (Ideal.dvd_iff_le.1 h hdiff)
      have heK_k : wKp.asIdeal.ramificationIdx (𝓞 k) = 1 := Ideal.ramificationIdx_eq_one wKp.asIdeal (𝓞 k)
      let wk : Ideal (𝓞 k) := wKp.asIdeal.under (𝓞 k)
      have hdk : (P.d : 𝓞 k) ∈ wk := by
        change algebraMap (𝓞 k) (𝓞 Kζ) (P.d : 𝓞 k) ∈ wKp.asIdeal; rwa [map_natCast]
      have hwk_ne : wk ≠ ⊥ := fun h0 ↦ Nat.cast_ne_zero.2 P.d_prime.ne_zero (by rwa [h0, Submodule.mem_bot] at hdk)
      have hek : wk.ramificationIdx ℤ = 1 := ramificationIdx_k_eq_one P ⟨wk, inferInstance, hwk_ne⟩ hdk
      rw [hwK_eq]
      exact ramificationIdx_tower_two (k := k) (L := Kζ) wKp.asIdeal heK_k hek
    have he_over_Kζ : (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal.ramificationIdx (𝓞 Kζ) = 2 := by
      have htw := ramificationIdx_tower_under_one (k := Kζ) (F := P.E s) (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal he_wK
      omega
    have hdeg_le2 : Module.finrank Kζ (P.E s) ≤ 2 := by
      have htop : Algebra.adjoin Kζ ({P.rE s} : Set (P.E s)) = ⊤ := by
        rw [eq_top_iff]; intro x _
        have hx : x ∈ Algebra.adjoin P.F ({P.ζ s} : Set (P.E s)) := by
          rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top (P.isPrimitiveRoot_zeta (s := s))]; trivial
        refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
        · rintro _ rfl
          exact Subalgebra.algebraMap_mem _ (⟨P.ζ s, IntermediateField.mem_adjoin_simple_self k (P.ζ s)⟩ : Kζ)
        · intro a
          have ha : a ∈ Algebra.adjoin k ({P.rF} : Set P.F) := by rw [adjoin_rF_eq_top P]; trivial
          refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
          · rintro _ rfl; exact Algebra.subset_adjoin rfl
          · intro c; exact Subalgebra.algebraMap_mem _ (⟨algebraMap k (P.E s) c, Kζ.algebraMap_mem c⟩ : Kζ)
          · intro _ _ _ _ h1 h2; rw [map_add]; exact Subalgebra.add_mem _ h1 h2
          · intro _ _ _ _ h1 h2; rw [map_mul]; exact Subalgebra.mul_mem _ h1 h2
        · intro _ _ _ _ h1 h2; exact Subalgebra.add_mem _ h1 h2
        · intro _ _ _ _ h1 h2; exact Subalgebra.mul_mem _ h1 h2
      have hfin_eq : Module.finrank Kζ (P.E s) = (minpoly Kζ (P.rE s)).natDegree := by
        have hint : IsIntegral Kζ (P.rE s) := IsIntegral.of_pow two_pos (by
          have hsq : P.rE s ^ 2 = -(algebraMap Kζ (P.E s) ⟨algebraMap k (P.E s) (P.δ : k), Kζ.algebraMap_mem _⟩) := by
            rw [Parameters.rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s)]; rfl
          rw [hsq]; exact isIntegral_algebraMap.neg)
        have h1 := IntermediateField.adjoin.finrank hint
        have h2 : IntermediateField.adjoin Kζ ({P.rE s} : Set (P.E s)) = ⊤ := by
          apply IntermediateField.toSubalgebra_injective
          rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
            IntermediateField.top_toSubalgebra, htop]
        rw [h2] at h1; simpa using h1
      rw [hfin_eq]
      have hpoly : Polynomial.aeval (P.rE s)
          (Polynomial.X ^ 2 + Polynomial.C (⟨algebraMap k (P.E s) (P.δ : k), Kζ.algebraMap_mem _⟩ : Kζ)) = 0 := by
        simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        change P.rE s ^ 2 + algebraMap k (P.E s) (P.δ : k) = 0
        rw [Parameters.rE, ← map_pow, P.rF_sq, map_neg, ← IsScalarTower.algebraMap_apply k P.F (P.E s), neg_add_cancel]
      have hne_poly : (Polynomial.X ^ 2 +
          Polynomial.C (⟨algebraMap k (P.E s) (P.δ : k), Kζ.algebraMap_mem _⟩ : Kζ) : Polynomial Kζ) ≠ 0 := by
        intro h0; have hc := congrArg (fun p : Polynomial Kζ ↦ p.coeff 2) h0; simp [Polynomial.coeff_X_pow] at hc
      exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd Kζ (P.rE s) hpoly) hne_poly).trans (by compute_degree!)
    apply IsDedekindDomain.HeightOneSpectrum.ext
    by_contra hne_id
    let : Fintype (wK.primesOver (𝓞 (P.E s))) := (Algebra.QuasiFinite.finite_primesOver _).fintype
    have hlo1 : (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal.LiesOver wK := ⟨rfl⟩
    have hlo2 : (placeOfEmb (ιₚ.comp (unmarkedEmb τ))).asIdeal.LiesOver wK := ⟨hunder_eq.symm⟩
    let p1 : wK.primesOver (𝓞 (P.E s)) := ⟨(placeOfEmb (ιₚ.comp (Φ τ))).asIdeal, inferInstance, hlo1⟩
    let p2 : wK.primesOver (𝓞 (P.E s)) := ⟨(placeOfEmb (ιₚ.comp (unmarkedEmb τ))).asIdeal, inferInstance, hlo2⟩
    have hp12 : p1 ≠ p2 := fun h ↦ hne_id (congrArg Subtype.val h.symm)
    have hsum := Ideal.sum_ramification_inertia_eq_finrank wK (𝓞 (P.E s))
    rw [← IsFractionRing.finrank_eq (𝓞 Kζ) Kζ (𝓞 (P.E s)) (P.E s)] at hsum
    have hpair_le : p1.1.ramificationIdx (𝓞 Kζ) * p1.1.inertiaDeg (𝓞 Kζ) +
        p2.1.ramificationIdx (𝓞 Kζ) * p2.1.inertiaDeg (𝓞 Kζ) ≤ Module.finrank Kζ (P.E s) := by
      rw [← hsum]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun q : wK.primesOver (𝓞 (P.E s)) ↦ q.1.ramificationIdx (𝓞 Kζ) * q.1.inertiaDeg (𝓞 Kζ))
        (Finset.subset_univ ({p1, p2} : Finset (wK.primesOver (𝓞 (P.E s))))) (fun _ _ _ ↦ Nat.zero_le _)
      rwa [Finset.sum_pair hp12] at hle
    have hge2 : 2 ≤ p1.1.ramificationIdx (𝓞 Kζ) * p1.1.inertiaDeg (𝓞 Kζ) := by
      change 2 ≤ (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal.ramificationIdx (𝓞 Kζ) *
        (placeOfEmb (ιₚ.comp (Φ τ))).asIdeal.inertiaDeg (𝓞 Kζ)
      rw [he_over_Kζ]; exact Nat.le_mul_of_pos_right 2 (Ideal.inertiaDeg_pos _ _)
    have hge1 : 1 ≤ p2.1.ramificationIdx (𝓞 Kζ) * p2.1.inertiaDeg (𝓞 Kζ) :=
      Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)
    omega
  have hΦ_inj : Function.Injective (Φ : P.Φ s → (P.E s →+* ℂ)) := fun τ₁ τ₂ h ↦ by
    rw [← PlaceEmbedding.mk_Φ τ₁, ← PlaceEmbedding.mk_Φ τ₂, h]
  have hunm_inj : Function.Injective unmarkedEmb := fun τ₁ τ₂ h ↦ by
    have h1 : Φ (P.partner s P.d 0 τ₁) = Φ (P.partner s P.d 0 τ₂) := by
      ext x
      have hx := RingHom.congr_fun h x
      change star (Φ (P.partner s P.d 0 τ₁) x) = star (Φ (P.partner s P.d 0 τ₂) x) at hx
      exact star_injective hx
    have h2 : P.partner s P.d 0 τ₁ = P.partner s P.d 0 τ₂ := hΦ_inj h1
    rw [← AuxPrimeMarked.partner_zero_involutive P s τ₁, ← AuxPrimeMarked.partner_zero_involutive P s τ₂, h2]
  have hdisj : Disjoint (fibΦ.image Φ) (fibΦ.image unmarkedEmb) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    obtain ⟨τ₁, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨τ₂, -, h2eq⟩ := Finset.mem_image.1 h2
    have him1 := P.phi_rE_im_pos s τ₁
    have him2 : (unmarkedEmb τ₂ (P.rE s)).im < 0 := by
      change (star (Φ (P.partner s P.d 0 τ₂) (P.rE s))).im < 0
      simpa using P.phi_rE_im_pos s (P.partner s P.d 0 τ₂)
    rw [h2eq] at him2; linarith
  have hsub_fib : fibΦ.image Φ ∪ fibΦ.image unmarkedEmb ⊆ fibEmb := by
    intro σ hσ
    rcases Finset.mem_union.1 hσ with h1 | h2
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h1
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hτ).2⟩
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h2
      exact hunm_above τ hτ
  have hfibΦ_le : fibΦ.card ≤ f_w := by
    have hcard_u := Finset.card_le_card hsub_fib
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hΦ_inj,
      Finset.card_image_of_injective _ hunm_inj, hfibEmb_card] at hcard_u
    omega
  have himg_sub : (Finset.range f_w).image (fun j ↦ ((ramBlockPermG P s)^[j] r₀).val) ⊆ fibΦ := by
    intro τ hτ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hτ
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, placeOfEmb_ramBlockPermG_iter P s r₀ j⟩
  have himg_card : ((Finset.range f_w).image (fun j ↦ ((ramBlockPermG P s)^[j] r₀).val)).card = f_w := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab; exact hinj ha hb (Subtype.ext hab)
  have himg_eq : (Finset.range f_w).image (fun j ↦ ((ramBlockPermG P s)^[j] r₀).val) = fibΦ :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card]; exact hfibΦ_le)
  have hper : (ramBlockPermG P s)^[f_w] r₀ = r₀ := by
    have hmem : ((ramBlockPermG P s)^[f_w] r₀).val ∈ fibΦ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, placeOfEmb_ramBlockPermG_iter P s r₀ f_w⟩
    rw [← himg_eq] at hmem
    obtain ⟨j, hj_mem, hj_eq⟩ := Finset.mem_image.1 hmem
    have hj_lt : j < f_w := Finset.mem_range.1 hj_mem
    have hj0 : j = 0 := by
      by_contra hj_ne
      obtain ⟨u, hu_ord⟩ : ∃ u : (𝓞 (P.E s) ⧸ w.asIdeal)ˣ, orderOf u = Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal)ˣ :=
        IsCyclic.exists_ofOrder_eq_natCard.imp fun u hu ↦ by rwa [Nat.card_eq_fintype_card] at hu
      have hord_u : orderOf u = P.d ^ f_w - 1 := by
        rw [hu_ord, Fintype.card_units, card_auxResField P s wA]
      have hpow_eq : u ^ P.d ^ j = u := by
        apply hχ_inj
        have h1 : χ u ^ P.d ^ j = χ u ^ P.d ^ f_w := by
          change embAuxTorusWeight P s (Φ r₀.val) _ ^ P.d ^ j = embAuxTorusWeight P s (Φ r₀.val) _ ^ P.d ^ f_w
          rw [← embAuxTorusWeight_ramBlockPermG_iter, ← embAuxTorusWeight_ramBlockPermG_iter, hj_eq]
        have h2 : χ u ^ P.d ^ f_w = χ u := by
          have hge1 : 1 ≤ P.d ^ f_w := Nat.one_le_pow _ _ P.d_prime.pos
          have hpow1 : χ u ^ (P.d ^ f_w - 1) = 1 := embAuxTorusWeight_pow_eq_one P s (Φ r₀.val) _
          calc χ u ^ P.d ^ f_w = χ u ^ (P.d ^ f_w - 1) * χ u := by rw [← pow_succ, Nat.sub_add_cancel hge1]
            _ = χ u := by rw [hpow1, one_mul]
        rw [map_pow, h1, h2]
      have hpos_d : 0 < P.d ^ j - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ P.d_prime.one_lt hj_ne)
      have hdvd : P.d ^ f_w - 1 ∣ P.d ^ j - 1 := by
        rw [← hord_u, orderOf_dvd_iff_pow_eq_one]
        have h1 : u ^ (P.d ^ j - 1) * u = 1 * u := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ P.d_prime.pos), one_mul, hpow_eq]
        exact mul_right_cancel h1
      have hle := Nat.le_of_dvd hpos_d hdvd
      have hlt := Nat.pow_lt_pow_right P.d_prime.one_lt hj_lt
      omega
    subst hj0; exact Subtype.ext hj_eq.symm
  exact ⟨hper, hinj, himg_eq⟩

/-- **Ramified-block `auxFullTorus` orbit dichotomy at `p = P.d`:**
any nonlinear multi-index `d` (`2 ≤ d.degree`) supported on the same ramified place `w` as `r₀`
with the same `auxFullTorus P s`-character as `r₀` is EITHER the unique Frobenius predecessor
monomial `P.d • single ((ramBlockPermG P s).symm r₀).val 1`, OR has `2 * P.d - 1 ≤ d.degree`! -/
theorem auxFullTorus_ram_orbit_dichotomy (r₀ : Row (ramBlock P s) true)
    (d : P.Φ s →₀ ℕ) (hd2 : 2 ≤ d.degree)
    (hsupp : ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ r₀.val)))
    (hchar : ∀ η : auxFullTorus P s,
      (∏ σ ∈ d.support, embAuxTorusWeight P s (Φ σ) η ^ d σ) = embAuxTorusWeight P s (Φ r₀.val) η) :
    d = P.d • Finsupp.single ((ramBlockPermG P s).symm r₀).val 1 ∨ 2 * P.d - 1 ≤ d.degree := by
  let w := placeOfEmb (ιₚ.comp (Φ r₀.val))
  let f_w := w.asIdeal.inertiaDeg ℤ
  have hf_pos : 0 < f_w := Ideal.inertiaDeg_pos w.asIdeal ℤ
  have hw_mem : w ∈ finPlacesAbove (P.E s) P.d :=
    (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)
  let wA : AuxPlace P s := ⟨w, hw_mem⟩
  obtain ⟨hper, hinj, himg_eq⟩ := ram_placeFibre_orbit P s r₀
  let e : ℕ → ℕ := fun i ↦ if i < f_w then d ((ramBlockPermG P s)^[i] r₀).val else 0
  have hsum_e : ∑ i ∈ Finset.range f_w, e i = d.degree := by
    rw [Finsupp.degree_apply]
    have hsub : d.support ⊆ (Finset.range f_w).image (fun j ↦ ((ramBlockPermG P s)^[j] r₀).val) := by
      rw [himg_eq]; intro σ hσ; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsupp σ hσ⟩
    symm
    rw [Finset.sum_subset hsub (fun σ _ hnot ↦ Finsupp.notMem_support_iff.1 hnot),
      Finset.sum_image (fun a ha b hb hab ↦ hinj ha hb (Subtype.ext hab))]
    refine Finset.sum_congr rfl fun i hi ↦ by simp [e, Finset.mem_range.1 hi]
  let χ : (𝓞 (P.E s) ⧸ w.asIdeal)ˣ →* ℂ_[P.d]ˣ :=
    { toFun := fun u ↦ embAuxTorusWeight P s (Φ r₀.val) (Function.update (1 : auxFullTorus P s) wA u)
      map_one' := by
        have h1 : Function.update (1 : auxFullTorus P s) wA 1 = 1 := by ext v; by_cases hv : v = wA <;> simp [hv]
        rw [h1, map_one]
      map_mul' := fun u₁ u₂ ↦ by
        have hm : Function.update (1 : auxFullTorus P s) wA (u₁ * u₂) =
            Function.update (1 : auxFullTorus P s) wA u₁ * Function.update (1 : auxFullTorus P s) wA u₂ := by
          ext v; simp only [Pi.mul_apply]; by_cases hv : v = wA
          · subst hv; simp
          · simp [hv]
        rw [hm, map_mul] }
  have hdvd : ((P.d : ℤ) ^ f_w - 1) ∣ (∑ i ∈ Finset.range f_w, (e i : ℤ) * (P.d : ℤ) ^ i) - (P.d : ℤ) ^ 0 := by
    refine hdvd_of_cyclic_aux P (card_auxResField P s wA) χ
      (embAuxTorusWeight_injective_single P s (Φ r₀.val)) e 0 fun u ↦ ?_
    rw [pow_zero, pow_one, ← Finset.prod_pow_eq_pow_sum]
    have hsub : d.support ⊆ (Finset.range f_w).image (fun j ↦ ((ramBlockPermG P s)^[j] r₀).val) := by
      rw [himg_eq]; intro σ hσ; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsupp σ hσ⟩
    have hprod_eq : ∏ i ∈ Finset.range f_w, χ u ^ (e i * P.d ^ i) =
        ∏ σ ∈ d.support, embAuxTorusWeight P s (Φ σ) (Function.update (1 : auxFullTorus P s) wA u) ^ d σ := by
      symm
      rw [Finset.prod_subset hsub (fun σ _ hnot ↦ by rw [Finsupp.notMem_support_iff.1 hnot, pow_zero]),
        Finset.prod_image (fun a ha b hb hab ↦ hinj ha hb (Subtype.ext hab))]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [show e i = d ((ramBlockPermG P s)^[i] r₀).val from ite_eq_left (Finset.mem_range.1 hi),
        mul_comm, pow_mul]
      exact congrArg (· ^ _) (embAuxTorusWeight_ramBlockPermG_iter P s r₀ i _)
    rw [hprod_eq]; exact hchar _
  have hP2 : 2 ≤ P.d := P.d_prime.two_le
  have hPm1_ne : ((P.d : ℚ) - 1) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast P.d_prime.ne_one)
  have hrec : ∀ i < f_w, (P.d : ℚ) * (1 / ((P.d : ℚ) - 1)) = 1 / ((P.d : ℚ) - 1) + 1 := fun _ _ ↦ by
    field_simp [hPm1_ne]; ring
  rcases arcPrecursor_or_add_two_le_weight hP2 hf_pos (fun _ ↦ (1 : ℚ) / ((P.d : ℚ) - 1)) (fun _ ↦ 1)
      hrec (fun _ _ ↦ .inr rfl) hf_pos (Nat.sub_lt hf_pos Nat.one_pos) le_rfl hf_pos rfl rfl
      (by rw [Nat.sub_add_cancel hf_pos, Nat.mod_self]) d.degree e hsum_e hd2 hdvd with ⟨harc, hsum1⟩ | hge2
  · left
    have he_pred : e (f_w - 1) = P.d := by simpa [Nat.mod_eq_of_lt (Nat.sub_lt hf_pos Nat.one_pos)] using hsum1
    have hg_symm : (ramBlockPermG P s)^[f_w - 1] r₀ = (ramBlockPermG P s).symm r₀ := by
      apply (ramBlockPermG P s).injective
      rw [Equiv.apply_symm_apply]
      calc (ramBlockPermG P s) ((ramBlockPermG P s)^[f_w - 1] r₀)
          = (ramBlockPermG P s)^[(f_w - 1) + 1] r₀ := (Function.iterate_succ_apply' _ _ _).symm
        _ = (ramBlockPermG P s)^[f_w] r₀ := by rw [Nat.sub_add_cancel hf_pos]
        _ = r₀ := hper
    ext σ
    by_cases hσ : σ = ((ramBlockPermG P s).symm r₀).val
    · subst hσ
      rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, ← hg_symm]
      have h1 : e (f_w - 1) = d ((ramBlockPermG P s)^[f_w - 1] r₀).val :=
        ite_eq_left (Nat.sub_lt hf_pos Nat.one_pos)
      exact h1.symm.trans he_pred
    · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hσ, smul_zero]
      by_contra hne0
      have hmem : σ ∈ (Finset.range f_w).image (fun j ↦ ((ramBlockPermG P s)^[j] r₀).val) := by
        rw [himg_eq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsupp σ (Finsupp.mem_support_iff.2 hne0)⟩
      obtain ⟨i, hi_mem, rfl⟩ := Finset.mem_image.1 hmem
      have hi_lt : i < f_w := Finset.mem_range.1 hi_mem
      have hei_ne : e i ≠ 0 := by rwa [show e i = d ((ramBlockPermG P s)^[i] r₀).val from ite_eq_left hi_lt]
      obtain ⟨t, ht1, rfl⟩ := harc i hi_lt hei_ne
      have ht0 : t = 0 := by omega
      subst ht0
      rw [add_zero, Nat.mod_eq_of_lt (Nat.sub_lt hf_pos Nat.one_pos), hg_symm] at hσ
      exact hσ rfl
  · right
    have hsumQ : ∑ i ∈ Finset.range f_w, (e i : ℚ) * (1 / ((P.d : ℚ) - 1)) =
        (d.degree : ℚ) * (1 / ((P.d : ℚ) - 1)) := by
      rw [← Finset.sum_mul]; congr 1; exact_mod_cast hsum_e
    rw [hsumQ] at hge2
    have hPm1_pos : (0 : ℚ) < (P.d : ℚ) - 1 := sub_pos.2 (by exact_mod_cast P.d_prime.one_lt)
    have hmul := mul_le_mul_of_nonneg_right hge2 hPm1_pos.le
    have h1 : (1 / ((P.d : ℚ) - 1) + 2) * ((P.d : ℚ) - 1) = 2 * (P.d : ℚ) - 1 := by field_simp [hPm1_ne]; ring
    have h2 : (d.degree : ℚ) * (1 / ((P.d : ℚ) - 1)) * ((P.d : ℚ) - 1) = (d.degree : ℚ) := by field_simp [hPm1_ne]
    rw [h1, h2] at hmul
    have h3 : ((2 * P.d - 1 : ℕ) : ℚ) ≤ (d.degree : ℚ) := by
      rwa [Nat.cast_sub (by omega : 1 ≤ 2 * P.d), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    exact_mod_cast h3

/-- **Unramified-block `auxFullTorus` orbit dichotomy at `p = P.d`:**
any nonlinear multi-index `d` (`2 ≤ d.degree`) supported on the same unramified place `w` as
`τ₀ = unramWordMarkEquiv P s y₀` with the same `auxFullTorus P s`-character as `τ₀` is EITHER the
unique predecessor monomial `P.d ^ predExp y₀ • single (predMark y₀) 1`, OR satisfies
`AuxPrimeMarked.numer P s τ₀.val + 2 * AuxPrimeMarked.denom P s ≤ ∑ σ : P.Φ s, d σ * AuxPrimeMarked.numer P s σ`! -/
theorem auxFullTorus_unram_orbit_dichotomy (y₀ : (unramWord P s).Mark)
    (d : P.Φ s →₀ ℕ) (hd2 : 2 ≤ d.degree)
    (hsupp : ∀ σ ∈ d.support,
      placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ (unramWordMarkEquiv P s y₀).val)))
    (hchar : ∀ η : auxFullTorus P s,
      (∏ σ ∈ d.support, embAuxTorusWeight P s (Φ σ) η ^ d σ) =
        embAuxTorusWeight P s (Φ (unramWordMarkEquiv P s y₀).val) η) :
    d = P.d ^ (unramWord P s).predExp y₀ •
          Finsupp.single (unramWordMarkEquiv P s ((unramWord P s).predMark y₀)).val 1 ∨
      AuxPrimeMarked.numer P s (unramWordMarkEquiv P s y₀).val + 2 * AuxPrimeMarked.denom P s ≤
        ∑ σ : P.Φ s, d σ * AuxPrimeMarked.numer P s σ := by
  let τ₀ := (unramWordMarkEquiv P s y₀).val
  let σ₀ : P.E s →+* ℂ := Φ τ₀
  let w := placeOfEmb (ιₚ.comp σ₀)
  let f_w := w.asIdeal.inertiaDeg ℤ
  have hf_pos : 0 < f_w := Ideal.inertiaDeg_pos w.asIdeal ℤ
  have hw_mem : w ∈ finPlacesAbove (P.E s) P.d :=
    (mem_finPlacesAbove_iff P.d_prime).2 (natCast_mem_placeOfEmb _)
  let wA : AuxPlace P s := ⟨w, hw_mem⟩
  have hτ₀_unram : ¬‖ιₚ (Φ τ₀ (P.rE s))‖ < 1 := by
    have hp := (unramWordMarkEquiv P s y₀).property
    simpa [ramBlock, decide_eq_false_iff_not] using hp
  have hw_unram : rEInt P s ∉ w.asIdeal := fun hm ↦ hτ₀_unram ((rEInt_mem_placeOfEmb_iff P s σ₀).1 hm)
  obtain ⟨hper_cm, himg_cm⟩ := unram_cmFieldWord_g_orbit_eq_placeFibre P s σ₀ hτ₀_unram
  have hg_iter_val (m : ℕ) : ((unramWord P s).g^[m] y₀.val).val = (cmFieldWord (P.E s) P.d).g^[m] σ₀ := by
    induction m with
    | zero => exact y₀.2
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  have hper_unram : (unramWord P s).g^[f_w] y₀.val = y₀.val := by
    apply Subtype.ext
    rw [hg_iter_val f_w, show f_w = Function.minimalPeriod (cmFieldWord (P.E s) P.d).g σ₀ from hper_cm.symm,
      Function.iterate_minimalPeriod]
    exact (hg_iter_val 0).symm
  have hinj_orb : Set.InjOn (fun i ↦ (cmFieldWord (P.E s) P.d).g^[i] σ₀) (Finset.range f_w) := by
    intro a ha b hb hab
    exact Function.iterate_injOn_Iio_minimalPeriod
      (hper_cm.symm ▸ Finset.mem_range.1 ha) (hper_cm.symm ▸ Finset.mem_range.1 hb) hab
  let b : ℕ → ℚ := fun i ↦ if (unramWord P s).mark ((unramWord P s).g^[i % f_w] y₀.val) then 1 else 0
  have hb01 : ∀ i < f_w, b i = 0 ∨ b i = 1 := fun i _ ↦ by dsimp only [b]; split_ifs <;> simp
  have hb0 : b 0 = 1 := by simp [b, y₀.2]
  have hiter_mod (n : ℕ) : (unramWord P s).g^[n] y₀.val = (unramWord P s).g^[n % f_w] y₀.val := by
    have hdiv := Nat.div_add_mod n f_w
    conv_lhs => rw [← hdiv, add_comm, Function.iterate_add_apply, mul_comm, Function.iterate_mul]
    rw [Function.IsPeriodicPt.iterate hper_unram (n / f_w)]
  let k := (unramWord P s).predExp y₀
  have hk1 : 1 ≤ k := by rw [show k = (unramWord P s).predExp y₀ from rfl, NativeCMWord.predExp]; omega
  have hstep := nativeCMWord_pred_step (unramWord P s) y₀
  have hkh : k ≤ f_w := by
    by_contra hgt; push Not at hgt
    have heq_y0 : (unramWord P s).g^[k - f_w] ((unramWord P s).predMark y₀).val = y₀.val := by
      apply ((unramWord P s).g ^ f_w).injective
      change (unramWord P s).g^[f_w] ((unramWord P s).g^[k - f_w] ((unramWord P s).predMark y₀).val) =
        (unramWord P s).g^[f_w] y₀.val
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, hstep.1, hper_unram]
    exact hstep.2 (k - f_w) (by omega) (by omega) (heq_y0.symm ▸ y₀.2)
  let j' : ℕ := (f_w - k) % f_w
  have hj'_lt : j' < f_w := Nat.mod_lt _ hf_pos
  have hj'_end : (j' + k) % f_w = 0 := by
    dsimp only [j']; rw [Nat.mod_add_mod, Nat.sub_add_cancel hkh, Nat.mod_self]
  have hpred_pos : ((unramWord P s).predMark y₀).val = (unramWord P s).g^[j'] y₀.val := by
    apply ((unramWord P s).g ^ k).injective
    change (unramWord P s).g^[k] ((unramWord P s).predMark y₀).val = (unramWord P s).g^[k] ((unramWord P s).g^[j'] y₀.val)
    rw [hstep.1, ← Function.iterate_add_apply, add_comm k j', hiter_mod, hj'_end]; rfl
  have hbj' : b j' = 1 := by
    simp only [b, Nat.mod_eq_of_lt hj'_lt, ← hpred_pos, ((unramWord P s).predMark y₀).2, ↓reduceIte]
  have hgap : ∀ t, 1 ≤ t → t < k → b ((j' + t) % f_w) = 0 := by
    intro t ht1 htk
    have hnot : ¬(unramWord P s).mark ((unramWord P s).g^[(j' + t) % f_w] y₀.val) := by
      have heq : (unramWord P s).g^[(j' + t) % f_w] y₀.val = (unramWord P s).g^[t] ((unramWord P s).predMark y₀).val := by
        rw [← hiter_mod, hpred_pos, ← Function.iterate_add_apply, add_comm]
      rw [heq]; exact hstep.2 t ht1 htk
    simp [b, hnot]
  have hrad_eq : ∀ i < f_w, ∀ hmk : (unramWord P s).mark ((unramWord P s).g^[i] y₀.val),
      ((CarryWeight.radius P.d f_w b i : ℚ) : ℝ) =
        (unramWord P s).radius P.d ⟨(unramWord P s).g^[i] y₀.val, hmk⟩ := by
    let R_word (i : ℕ) : ℝ :=
      let u := (unramWord P s).g^[i % f_w] y₀.val
      (P.d : ℝ) ^ (-1 : ℤ) * ∑' m : ℕ, (if (unramWord P s).mark ((unramWord P s).g^[m + 1] u) then (1 : ℝ) else 0) /
        (P.d : ℝ) ^ m
    have hrec_cw (i : ℕ) : (P.d : ℝ) * ((CarryWeight.radius P.d f_w b (i % f_w) : ℚ) : ℝ) =
        ((CarryWeight.radius P.d f_w b ((i + 1) % f_w) : ℚ) : ℝ) + (b ((i + 1) % f_w) : ℝ) := by
      have hq := CarryWeight.mul_radius P.d_prime.two_le hf_pos b (i % f_w)
      rw [Nat.mod_add_mod] at hq
      exact_mod_cast hq
    have hR_word_rec (i : ℕ) : (P.d : ℝ) * R_word i = R_word (i + 1) + (b ((i + 1) % f_w) : ℝ) := by
      have hP_ne : (P.d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.d_prime.ne_zero
      have hP1 : (1 : ℝ) < P.d := mod_cast P.d_prime.one_lt
      have hsumm (u : UnramEmb P s) : Summable (fun m : ℕ ↦
          (if (unramWord P s).mark ((unramWord P s).g^[m + 1] u) then (1 : ℝ) else 0) / (P.d : ℝ) ^ m) := by
        refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
          (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hP1))
        rw [inv_pow, div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) (by split_ifs <;> norm_num)
      dsimp only [R_word]
      rw [zpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hP_ne, one_mul, (hsumm _).tsum_eq_zero_add]
      have h0 : (if (unramWord P s).mark ((unramWord P s).g^[0 + 1] ((unramWord P s).g^[i % f_w] y₀.val)) then (1 : ℝ) else 0) /
          (P.d : ℝ) ^ 0 = (b ((i + 1) % f_w) : ℝ) := by
        rw [zero_add, pow_zero, div_one, ← Function.iterate_add_apply, add_comm,
          hiter_mod (i % f_w + 1), Nat.mod_add_mod]
        dsimp only [b]; rw [Nat.mod_mod]; split_ifs <;> simp
      rw [h0, add_comm]; congr 1
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hg_shift : (unramWord P s).g^[m + 1 + 1] ((unramWord P s).g^[i % f_w] y₀.val) =
          (unramWord P s).g^[m + 1] ((unramWord P s).g^[(i + 1) % f_w] y₀.val) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
          hiter_mod (m + 1 + 1 + i % f_w), hiter_mod (m + 1 + (i + 1) % f_w)]
        congr 1
        rw [Nat.add_mod (m + 1 + 1), Nat.mod_mod, ← Nat.add_mod, Nat.add_mod (m + 1), Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [hg_shift, pow_succ', mul_div_assoc', inv_mul_eq_div, div_div]
    have hdiff_eq (i : ℕ) : ((CarryWeight.radius P.d f_w b (i % f_w) : ℚ) : ℝ) = R_word i := by
      let δ (j : ℕ) : ℝ := ((CarryWeight.radius P.d f_w b (j % f_w) : ℚ) : ℝ) - R_word j
      have hδ_step (j : ℕ) : (P.d : ℝ) * δ j = δ (j + 1) := by
        dsimp only [δ]; linarith [hrec_cw j, hR_word_rec j]
      have hδ_iter : ∀ n j, (P.d : ℝ) ^ n * δ j = δ (j + n) := fun n ↦ by
        induction n with
        | zero => intro j; simp
        | succ n ih => intro j; rw [pow_succ', mul_assoc, ih, hδ_step, add_assoc]
      have hδ_per : δ (i + f_w) = δ i := by
        dsimp only [δ, R_word]; rw [Nat.add_mod_right]
      have hmul := hδ_iter f_w i
      rw [hδ_per] at hmul
      have hne : (P.d : ℝ) ^ f_w - 1 ≠ 0 :=
        sub_ne_zero.2 (ne_of_gt (one_lt_pow₀ (mod_cast P.d_prime.one_lt) hf_pos.ne'))
      have h0 : ((P.d : ℝ) ^ f_w - 1) * δ i = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hne)
    intro i hi hmk
    have h1 := hdiff_eq i
    rw [Nat.mod_eq_of_lt hi] at h1
    rw [h1]
    have hP1 : (1 : ℝ) < P.d := mod_cast P.d_prime.one_lt
    have hsumm_rad : Summable (fun j : ℕ ↦
        if 0 < j ∧ (unramWord P s).mark ((unramWord P s).g^[j] ((unramWord P s).g^[i] y₀.val))
        then (P.d : ℝ)⁻¹ ^ j else 0) :=
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hP1)).of_nonneg_of_le
        (fun j ↦ by split_ifs <;> positivity) (fun j ↦ by split_ifs; exact le_rfl; positivity)
    rw [NativeCMWord.radius, hsumm_rad.tsum_eq_zero_add]
    simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add]
    dsimp only [R_word]
    rw [Nat.mod_eq_of_lt hi, zpow_neg_one, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    simp only [Nat.succ_pos, true_and]
    split_ifs
    · rw [pow_succ', inv_pow, one_div]
    · simp
  -- Build `e : ℕ → ℕ` from `d` along the `f_w`-orbit!
  let e : ℕ → ℕ := fun i ↦
    if hi : i < f_w then
      if hmk : (unramWord P s).mark ((unramWord P s).g^[i] y₀.val) then
        d (unramWordMarkEquiv P s ⟨(unramWord P s).g^[i] y₀.val, hmk⟩).val
      else 0
    else 0
  have hsupp_e : ∀ i < f_w, b i = 0 → e i = 0 := fun i hi hb0' ↦ by
    have hnot : ¬(unramWord P s).mark ((unramWord P s).g^[i] y₀.val) := by
      intro hm; simp [b, Nat.mod_eq_of_lt hi, hm] at hb0'
    simp [e, hi, hnot]
  have hmem_orb (σ : P.Φ s) (hσ : placeOfEmb (ιₚ.comp (Φ σ)) = w) :
      ∃ i < f_w, ∃ hmk : (unramWord P s).mark ((unramWord P s).g^[i] y₀.val),
        (unramWordMarkEquiv P s ⟨(unramWord P s).g^[i] y₀.val, hmk⟩).val = σ := by
    have hmem : Φ σ ∈ Finset.univ.filter fun τ : P.E s →+* ℂ ↦ placeOfEmb (ιₚ.comp τ) = w :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩
    rw [← himg_cm] at hmem
    obtain ⟨i, hi_mem, hi_eq⟩ := Finset.mem_image.1 hmem
    have hi_lt : i < f_w := Finset.mem_range.1 hi_mem
    have hmk : (unramWord P s).mark ((unramWord P s).g^[i] y₀.val) := by
      change ((unramWord P s).g^[i] y₀.val).val = Φ (InfinitePlace.mk ((unramWord P s).g^[i] y₀.val).val)
      rw [hg_iter_val i, hi_eq, PlaceEmbedding.mk_Φ]
    refine ⟨i, hi_lt, hmk, ?_⟩
    change InfinitePlace.mk ((unramWord P s).g^[i] y₀.val).val = σ
    rw [hg_iter_val i, hi_eq, PlaceEmbedding.mk_Φ]
  have hsum_biject {M : Type} [AddCommMonoid M] (F : ℕ → M) (G : P.Φ s → M)
      (hFG : ∀ i (hi : i < f_w) (hmk : (unramWord P s).mark ((unramWord P s).g^[i] y₀.val)),
        G (unramWordMarkEquiv P s ⟨(unramWord P s).g^[i] y₀.val, hmk⟩).val = F i) :
      ∑ i ∈ Finset.range f_w, e i • F i = ∑ σ ∈ d.support, d σ • G σ := by
    have h1 : ∑ i ∈ Finset.range f_w, e i • F i =
        ∑ i ∈ (Finset.range f_w).filter (fun i ↦ e i ≠ 0), e i • F i := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ by by_cases h0 : e i = 0 <;> simp [h0]
    rw [h1]
    refine Finset.sum_bij
      (fun i hi ↦
        have hi_lt : i < f_w := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
        have hne : e i ≠ 0 := (Finset.mem_filter.1 hi).2
        have hmk : (unramWord P s).mark ((unramWord P s).g^[i] y₀.val) := by
          by_contra hn; exact hne (by simp [e, hi_lt, hn])
        (unramWordMarkEquiv P s ⟨(unramWord P s).g^[i] y₀.val, hmk⟩).val)
      (fun i hi ↦ by
        have hi_lt : i < f_w := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
        have hne : e i ≠ 0 := (Finset.mem_filter.1 hi).2
        have hmk : (unramWord P s).mark ((unramWord P s).g^[i] y₀.val) := by
          by_contra hn; exact hne (by simp [e, hi_lt, hn])
        rw [Finsupp.mem_support_iff]; simpa [e, hi_lt, hmk] using hne)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        have h1_lt : i₁ < f_w := Finset.mem_range.1 (Finset.mem_filter.1 hi₁).1
        have h2_lt : i₂ < f_w := Finset.mem_range.1 (Finset.mem_filter.1 hi₂).1
        have hmk₁ : (unramWord P s).mark ((unramWord P s).g^[i₁] y₀.val) := by
          by_contra hn; exact (Finset.mem_filter.1 hi₁).2 (by simp [e, h1_lt, hn])
        have hmk₂ : (unramWord P s).mark ((unramWord P s).g^[i₂] y₀.val) := by
          by_contra hn; exact (Finset.mem_filter.1 hi₂).2 (by simp [e, h2_lt, hn])
        have hΦeq : (cmFieldWord (P.E s) P.d).g^[i₁] σ₀ = (cmFieldWord (P.E s) P.d).g^[i₂] σ₀ := by
          rw [← hg_iter_val i₁, ← hg_iter_val i₂]
          have hsub : (⟨(unramWord P s).g^[i₁] y₀.val, hmk₁⟩ : (unramWord P s).Mark) =
              ⟨(unramWord P s).g^[i₂] y₀.val, hmk₂⟩ :=
            (unramWordMarkEquiv P s).injective (Subtype.ext heq)
          exact congrArg (fun x : (unramWord P s).Mark ↦ x.val.val) hsub
        exact hinj_orb (Finset.mem_range.2 h1_lt) (Finset.mem_range.2 h2_lt) hΦeq)
      (fun σ hσ ↦ by
        obtain ⟨i, hi_lt, hmk, hσ_eq⟩ := hmem_orb σ (hsupp σ hσ)
        have hei : e i ≠ 0 := by
          rw [show e i = d (unramWordMarkEquiv P s ⟨(unramWord P s).g^[i] y₀.val, hmk⟩).val by
            simp [e, hi_lt, hmk], hσ_eq]
          exact Finsupp.mem_support_iff.1 hσ
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi_lt, hei⟩, hσ_eq⟩)
      (fun i hi ↦ by
        have hi_lt : i < f_w := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
        have hmk : (unramWord P s).mark ((unramWord P s).g^[i] y₀.val) := by
          by_contra hn; exact (Finset.mem_filter.1 hi).2 (by simp [e, hi_lt, hn])
        rw [hFG i hi_lt hmk]; simp [e, hi_lt, hmk])
  have hsum_e : ∑ i ∈ Finset.range f_w, e i = d.degree := by
    have h := hsum_biject (fun _ ↦ (1 : ℕ)) (fun _ ↦ (1 : ℕ)) (fun _ _ _ ↦ rfl)
    simpa [Finsupp.degree_apply] using h
  let χ : (𝓞 (P.E s) ⧸ w.asIdeal)ˣ →* ℂ_[P.d]ˣ :=
    { toFun := fun u ↦ embAuxTorusWeight P s σ₀ (Function.update (1 : auxFullTorus P s) wA u)
      map_one' := by
        have h1 : Function.update (1 : auxFullTorus P s) wA 1 = 1 := by ext v; by_cases hv : v = wA <;> simp [hv]
        rw [h1, map_one]
      map_mul' := fun u₁ u₂ ↦ by
        have hm : Function.update (1 : auxFullTorus P s) wA (u₁ * u₂) =
            Function.update (1 : auxFullTorus P s) wA u₁ * Function.update (1 : auxFullTorus P s) wA u₂ := by
          ext v; simp only [Pi.mul_apply]; by_cases hv : v = wA
          · subst hv; simp
          · simp [hv]
        rw [hm, map_mul] }
  have hdvd : ((P.d : ℤ) ^ f_w - 1) ∣ (∑ i ∈ Finset.range f_w, (e i : ℤ) * (P.d : ℤ) ^ i) - (P.d : ℤ) ^ 0 := by
    refine hdvd_of_cyclic_aux P (card_auxResField P s wA) χ
      (embAuxTorusWeight_injective_single P s σ₀) e 0 fun u ↦ ?_
    rw [pow_zero, pow_one]
    have hpow_g (i : ℕ) : embAuxTorusWeight P s ((cmFieldWord (P.E s) P.d).g^[i] σ₀)
        (Function.update (1 : auxFullTorus P s) wA u) = χ u ^ (P.d ^ i) := by
      induction i with
      | zero => simp [χ]
      | succ i ih =>
        rw [Function.iterate_succ_apply',
          embAuxTorusWeight_of_frobCongr P s (fun y ↦ by
            simpa only [Function.iterate_one, pow_one] using (cmFieldWord_g_iter_place_and_congr P s 1 _).2 y),
          ih, ← pow_mul, ← pow_succ]
    have hprod_eq : χ u ^ (∑ i ∈ Finset.range f_w, e i * P.d ^ i) =
        ∏ σ ∈ d.support, embAuxTorusWeight P s (Φ σ) (Function.update (1 : auxFullTorus P s) wA u) ^ d σ := by
      have h := hsum_biject (M := Additive ℂ_[P.d]ˣ)
        (fun i ↦ Additive.ofMul (χ u ^ P.d ^ i))
        (fun σ ↦ Additive.ofMul (embAuxTorusWeight P s (Φ σ) (Function.update (1 : auxFullTorus P s) wA u)))
        (fun i hi hmk ↦ by
          have hΦeq : Φ (unramWordMarkEquiv P s ⟨(unramWord P s).g^[i] y₀.val, hmk⟩).val =
              (cmFieldWord (P.E s) P.d).g^[i] σ₀ := by
            rw [← hg_iter_val i]; exact hmk.symm
          rw [hΦeq, hpow_g i])
      have hmul := congrArg Additive.toMul h
      simp only [toMul_sum, toMul_nsmul, toMul_ofMul] at hmul
      rw [← Finset.prod_pow_eq_pow_sum]
      refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans hmul
      rw [mul_comm, pow_mul]
    rw [hprod_eq]; exact hchar _
  rcases eq_predMonomial_or_add_two_le_weight_radius P.d_prime.two_le hf_pos b hb01
      hf_pos hj'_lt hk1 hkh hb0 hbj' hgap hj'_end e hsupp_e (hsum_e.symm ▸ hd2) hdvd with hpred | hge2
  · left
    ext σ
    by_cases hσ : σ = (unramWordMarkEquiv P s ((unramWord P s).predMark y₀)).val
    · subst hσ
      rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      have hmk_j' : (unramWord P s).mark ((unramWord P s).g^[j'] y₀.val) := by
        rw [← hpred_pos]; exact ((unramWord P s).predMark y₀).2
      have hpred_eq : (unramWordMarkEquiv P s ((unramWord P s).predMark y₀)).val =
          (unramWordMarkEquiv P s ⟨(unramWord P s).g^[j'] y₀.val, hmk_j'⟩).val :=
        congrArg Subtype.val (congrArg (unramWordMarkEquiv P s) (Subtype.ext hpred_pos))
      rw [hpred_eq]
      have h1 : e j' = d (unramWordMarkEquiv P s ⟨(unramWord P s).g^[j'] y₀.val, hmk_j'⟩).val := by
        simp [e, hj'_lt, hmk_j']
      rw [← h1, hpred j' hj'_lt, ite_eq_left rfl]
    · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hσ, smul_zero]
      by_contra hne0
      obtain ⟨i, hi_lt, hmk, hi_eq⟩ := hmem_orb σ (hsupp σ (Finsupp.mem_support_iff.2 hne0))
      have hei_ne : e i ≠ 0 := by simp [e, hi_lt, hmk, hi_eq, hne0]
      have hij' : i = j' := by
        by_contra hne
        have := hpred i hi_lt; rw [ite_eq_right hne] at this; exact hei_ne this
      subst hij'
      have hpred_eq : (unramWordMarkEquiv P s ⟨(unramWord P s).g^[j'] y₀.val, hmk⟩).val =
          (unramWordMarkEquiv P s ((unramWord P s).predMark y₀)).val :=
        congrArg Subtype.val (congrArg (unramWordMarkEquiv P s) (Subtype.ext hpred_pos.symm))
      exact hσ (hi_eq.symm.trans hpred_eq)
  · right
    have hge2R : ((CarryWeight.radius P.d f_w b 0 : ℚ) : ℝ) + 2 ≤
        ∑ i ∈ Finset.range f_w, (e i : ℝ) * ((CarryWeight.radius P.d f_w b i : ℚ) : ℝ) := by
      exact_mod_cast hge2
    have hrad0 : ((CarryWeight.radius P.d f_w b 0 : ℚ) : ℝ) = (unramWord P s).radius P.d y₀ := by
      have h1 := hrad_eq 0 hf_pos y₀.2
      exact h1.trans (congrArg ((unramWord P s).radius P.d) (Subtype.ext rfl))
    have hsumR : ∑ i ∈ Finset.range f_w, (e i : ℝ) * ((CarryWeight.radius P.d f_w b i : ℚ) : ℝ) =
        ∑ σ ∈ d.support, (d σ : ℝ) * ((AuxPrimeMarked.numer P s σ : ℝ) / AuxPrimeMarked.denom P s) := by
      have h := hsum_biject (M := ℝ)
        (fun i ↦ ((CarryWeight.radius P.d f_w b i : ℚ) : ℝ))
        (fun σ ↦ (AuxPrimeMarked.numer P s σ : ℝ) / AuxPrimeMarked.denom P s)
        (fun i hi hmk ↦ by
          rw [← AuxPrimeMarked.unramWord_radius_eq P s ⟨(unramWord P s).g^[i] y₀.val, hmk⟩, hrad_eq i hi hmk])
      simpa only [nsmul_eq_mul] using h
    rw [hrad0, AuxPrimeMarked.unramWord_radius_eq P s y₀, hsumR] at hge2R
    have hden_pos : (0 : ℝ) < AuxPrimeMarked.denom P s := Nat.cast_pos.2 (AuxPrimeMarked.denom_pos P s)
    have hmul := mul_le_mul_of_nonneg_right hge2R hden_pos.le
    rw [add_mul, div_mul_cancel₀ _ hden_pos.ne', Finset.sum_mul] at hmul
    have hsum_all : ∑ σ ∈ d.support, (d σ : ℝ) * ((AuxPrimeMarked.numer P s σ : ℝ) / AuxPrimeMarked.denom P s) *
          AuxPrimeMarked.denom P s =
        ∑ σ : P.Φ s, (d σ : ℝ) * (AuxPrimeMarked.numer P s σ : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ d.support) (fun σ _ hnot ↦ by
        simp [Finsupp.notMem_support_iff.1 hnot])]
      refine Finset.sum_congr rfl fun σ _ ↦ by rw [mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
    rw [hsum_all] at hmul
    have hcast : ((AuxPrimeMarked.numer P s τ₀ + 2 * AuxPrimeMarked.denom P s : ℕ) : ℝ) ≤
        ((∑ σ : P.Φ s, d σ * AuxPrimeMarked.numer P s σ : ℕ) : ℝ) := by
      simpa [Nat.cast_sum, Nat.cast_mul, mul_comm] using hmul
    exact_mod_cast hcast

/-- `(P.d : ℂ_[P.d]) / (-ramQ P s)` lies in `ℤ_p = closure (Set.range Nat.cast)` and has norm `1`. -/
lemma ramQ_inv_mul_d_tendsto_nat :
    ∃ n : ℕ → ℕ, Tendsto (fun j : ℕ ↦ (n j : ℂ_[P.d])) atTop (nhds ((P.d : ℂ_[P.d]) / (-ramQ P s))) := by
  have hP_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
  have hP1 : (1 : ℝ) < P.d := mod_cast P.d_prime.one_lt
  have hQ_norm : ‖ramQ P s‖ = (P.d : ℝ)⁻¹ := norm_ramQ P s
  have hQ_ne : ramQ P s ≠ 0 := norm_pos_iff.1 (hQ_norm.symm ▸ inv_pos.2 hP_pos)
  have hcl := ramQ_mem_closure_nat P s
  have hex_j (j : ℕ) : ∃ n : ℕ, ‖(n : ℂ_[P.d]) - (P.d : ℂ_[P.d]) / (-ramQ P s)‖ ≤ (P.d : ℝ)⁻¹ ^ (j + 1) := by
    have hε_pos : (0 : ℝ) < (P.d : ℝ)⁻¹ ^ (j + 2) := by positivity
    obtain ⟨_, ⟨m, rfl⟩, hm_dist⟩ := Metric.mem_closure_iff.1 hcl _ hε_pos
    rw [dist_eq_norm, norm_sub_rev] at hm_dist
    have hm_norm : ‖(m : ℂ_[P.d])‖ = (P.d : ℝ)⁻¹ := by
      have hlt_inv : (P.d : ℝ)⁻¹ ^ (j + 2) < (P.d : ℝ)⁻¹ := by
        rw [pow_succ', mul_comm]
        have hlt1 : (P.d : ℝ)⁻¹ ^ (j + 1) < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hP1) (by omega)
        nlinarith [inv_pos.2 hP_pos]
      have hsplit : (m : ℂ_[P.d]) = ((m : ℂ_[P.d]) - ramQ P s) + ramQ P s := by ring
      rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hQ_norm]; exact (hm_dist.trans hlt_inv).ne),
        hQ_norm, max_eq_right (hm_dist.trans hlt_inv).le]
    have hdvd_m : P.d ∣ m := by
      by_contra hnd
      have h1 : ‖(m : ℂ_[P.d])‖ = 1 := (P.d_prime.coprime_iff_not_dvd.2 hnd).norm_natCast_eq_one ℂ_[P.d]
      rw [h1] at hm_norm
      have : (P.d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hP1
      linarith
    obtain ⟨q, rfl⟩ := hdvd_m
    have hnot_dvd_q : ¬P.d ∣ q := by
      rintro ⟨r, rfl⟩
      have hle : ‖((P.d * (P.d * r) : ℕ) : ℂ_[P.d])‖ ≤ (P.d : ℝ)⁻¹ ^ 2 := by
        rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, norm_p_eq_inv, ← mul_assoc, ← sq]
        exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one ℂ_[P.d] r)
      rw [hm_norm] at hle
      have hlt : (P.d : ℝ)⁻¹ ^ 2 < (P.d : ℝ)⁻¹ := by
        rw [sq]; nlinarith [inv_pos.2 hP_pos, inv_lt_one_of_one_lt₀ hP1]
      linarith
    have hcop : Nat.Coprime q (P.d ^ (j + 1)) := (P.d_prime.coprime_iff_not_dvd.2 hnot_dvd_q).symm.pow_right _
    let uq : (ZMod (P.d ^ (j + 1)))ˣ := ZMod.unitOfCoprime q hcop
    let n : ℕ := ((-uq⁻¹ : (ZMod (P.d ^ (j + 1)))ˣ) : ZMod (P.d ^ (j + 1))).val
    have hn_congr : P.d ^ (j + 1) ∣ n * q + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      have h1 : (n : ZMod (P.d ^ (j + 1))) = -((uq⁻¹ : (ZMod (P.d ^ (j + 1)))ˣ) : ZMod (P.d ^ (j + 1))) := by
        simp [n]
      have h2 : (q : ZMod (P.d ^ (j + 1))) = (uq : ZMod (P.d ^ (j + 1))) := rfl
      rw [h1, h2, neg_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, neg_add_cancel]
    have hdvd_full : P.d ^ (j + 2) ∣ n * (P.d * q) + P.d := by
      have heq : n * (P.d * q) + P.d = P.d * (n * q + 1) := by ring
      rw [heq, pow_succ']; exact mul_dvd_mul_left P.d hn_congr
    obtain ⟨t, ht⟩ := hdvd_full
    have hnorm_nm : ‖(n : ℂ_[P.d]) * ((P.d * q : ℕ) : ℂ_[P.d]) + (P.d : ℂ_[P.d])‖ ≤ (P.d : ℝ)⁻¹ ^ (j + 2) := by
      have hcast : (n : ℂ_[P.d]) * ((P.d * q : ℕ) : ℂ_[P.d]) + (P.d : ℂ_[P.d]) =
          (P.d : ℂ_[P.d]) ^ (j + 2) * (t : ℂ_[P.d]) := by exact_mod_cast ht
      rw [hcast, norm_mul, norm_pow, norm_p_eq_inv]
      exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one ℂ_[P.d] t)
    have hnorm_nQ : ‖(n : ℂ_[P.d]) * (-ramQ P s) - (P.d : ℂ_[P.d])‖ ≤ (P.d : ℝ)⁻¹ ^ (j + 2) := by
      have hsp : (n : ℂ_[P.d]) * (-ramQ P s) - (P.d : ℂ_[P.d]) =
          (n : ℂ_[P.d]) * (((P.d * q : ℕ) : ℂ_[P.d]) - ramQ P s) -
          ((n : ℂ_[P.d]) * ((P.d * q : ℕ) : ℂ_[P.d]) + (P.d : ℂ_[P.d])) := by ring
      rw [hsp, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg]; exact hnorm_nm))
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℂ_[P.d] n)).trans hm_dist.le
    refine ⟨n, ?_⟩
    have hdiv_eq : (n : ℂ_[P.d]) - (P.d : ℂ_[P.d]) / (-ramQ P s) =
        ((n : ℂ_[P.d]) * (-ramQ P s) - (P.d : ℂ_[P.d])) / (-ramQ P s) := by
      field_simp [neg_ne_zero.2 hQ_ne]; ring
    rw [hdiv_eq, norm_div, norm_neg, hQ_norm, div_inv_eq_mul]
    calc ‖(n : ℂ_[P.d]) * (-ramQ P s) - (P.d : ℂ_[P.d])‖ * (P.d : ℝ)
        ≤ (P.d : ℝ)⁻¹ ^ (j + 2) * (P.d : ℝ) := by gcongr
      _ = (P.d : ℝ)⁻¹ ^ (j + 1) := by rw [pow_succ, mul_assoc, inv_mul_cancel₀ hP_pos.ne', mul_one]
  choose n hn using hex_j
  refine ⟨n, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hn ?_
  have h1 : Tendsto (fun j : ℕ ↦ (P.d : ℝ)⁻¹ ^ (j + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hP1)).comp
      (tendsto_add_atTop_nat 1)
  exact h1

/-- Exact unramified predecessor radius balance in `ℕ`:
`P.d ^ predExp y * numer (predMark y) = numer y + denom`. -/
lemma aux_unram_numer_pred_balance (y : (unramWord P s).Mark) :
    P.d ^ (unramWord P s).predExp y *
        AuxPrimeMarked.numer P s (unramWordMarkEquiv P s ((unramWord P s).predMark y)).val =
      AuxPrimeMarked.numer P s (unramWordMarkEquiv P s y).val + AuxPrimeMarked.denom P s := by
  have hP1 : (1 : ℝ) < P.d := mod_cast P.d_prime.one_lt
  have hP_pos : (0 : ℝ) < P.d := Nat.cast_pos.2 P.d_prime.pos
  have hden_pos : (0 : ℝ) < AuxPrimeMarked.denom P s := Nat.cast_pos.2 (AuxPrimeMarked.denom_pos P s)
  -- Directly from `NativeCMWord.radius` + `nativeCMWord_pred_step`!
  have hstep := nativeCMWord_pred_step (unramWord P s) y
  set k := (unramWord P s).predExp y
  set y' := (unramWord P s).predMark y
  have hk1 : 1 ≤ k := by rw [show k = (unramWord P s).predExp y from rfl, NativeCMWord.predExp]; omega
  have hrad_bal : (P.d : ℝ) ^ k * (unramWord P s).radius P.d y' = (unramWord P s).radius P.d y + 1 := by
    have hsumm (u : (unramWord P s).Mark) : Summable (fun j : ℕ ↦
        if 0 < j ∧ (unramWord P s).mark ((unramWord P s).g^[j] u.val) then (P.d : ℝ)⁻¹ ^ j else 0) :=
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hP1)).of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs; exact le_rfl; positivity)
    have hsplit := (hsumm y').sum_add_tsum_nat_add (k + 1)
    have hsum_k : ∑ j ∈ Finset.range (k + 1),
        (if 0 < j ∧ (unramWord P s).mark ((unramWord P s).g^[j] y'.val) then (P.d : ℝ)⁻¹ ^ j else 0) =
        (P.d : ℝ)⁻¹ ^ k := by
      rw [Finset.sum_eq_single k]
      · simp [show 0 < k by omega, hstep.1, y.2]
      · intro j hj hne
        have hj_lt : j < k := by have := Finset.mem_range.1 hj; omega
        by_cases hj0 : j = 0
        · subst hj0; simp
        · simp [Nat.pos_of_ne_zero hj0, hstep.2 j (by omega) hj_lt]
      · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self k)) hnot
    have htail : ∑' j : ℕ, (if 0 < j + (k + 1) ∧ (unramWord P s).mark ((unramWord P s).g^[j + (k + 1)] y'.val)
          then (P.d : ℝ)⁻¹ ^ (j + (k + 1)) else 0) =
        (P.d : ℝ)⁻¹ ^ k * (unramWord P s).radius P.d y := by
      have hshift_y := (hsumm y).tsum_eq_zero_add
      simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_add] at hshift_y
      rw [NativeCMWord.radius, hshift_y, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      have hg_eq : (unramWord P s).g^[j + (k + 1)] y'.val = (unramWord P s).g^[j + 1] y.val := by
        rw [show j + (k + 1) = (j + 1) + k by omega, Function.iterate_add_apply, hstep.1]
      rw [hg_eq]
      simp only [Nat.succ_pos, true_and, show 0 < j + (k + 1) by omega]
      split_ifs
      · rw [show j + (k + 1) = k + (j + 1) by omega, pow_add]
      · simp
    have hrad' : (unramWord P s).radius P.d y' = (P.d : ℝ)⁻¹ ^ k + (P.d : ℝ)⁻¹ ^ k * (unramWord P s).radius P.d y := by
      rw [NativeCMWord.radius, ← hsplit, hsum_k, htail]
    rw [hrad', mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hP_pos.ne', one_pow, one_mul, add_comm]
  rw [AuxPrimeMarked.unramWord_radius_eq P s y', AuxPrimeMarked.unramWord_radius_eq P s y] at hrad_bal
  have hmul := congrArg (· * (AuxPrimeMarked.denom P s : ℝ)) hrad_bal
  simp only [mul_assoc, div_mul_cancel₀ _ hden_pos.ne', add_mul, one_mul] at hmul
  exact_mod_cast hmul

lemma aux_unram_numer_pos (y : (unramWord P s).Mark) :
    0 < AuxPrimeMarked.numer P s (unramWordMarkEquiv P s y).val := by
  have hP1 : (1 : ℝ) < P.d := mod_cast P.d_prime.one_lt
  have hden_pos : (0 : ℝ) < AuxPrimeMarked.denom P s := Nat.cast_pos.2 (AuxPrimeMarked.denom_pos P s)
  have hpos_rad : 0 < (unramWord P s).radius P.d y := by
    let n := orderOf (unramWord P s).g
    have hn_pos : 0 < n := (isOfFinOrder_of_finite (unramWord P s).g).orderOf_pos
    have hgn : (unramWord P s).g^[n] y.val = y.val := by
      change ((unramWord P s).g ^ n) y.val = y.val; rw [pow_orderOf_eq_one]; rfl
    have hsumm : Summable (fun j : ℕ ↦
        if 0 < j ∧ (unramWord P s).mark ((unramWord P s).g^[j] y.val) then (P.d : ℝ)⁻¹ ^ j else 0) :=
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hP1)).of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs; exact le_rfl; positivity)
    have hle := hsumm.le_tsum n (fun j _ ↦ by split_ifs <;> positivity)
    rw [ite_eq_left ⟨hn_pos, hgn.symm ▸ y.2⟩] at hle
    exact lt_of_lt_of_le (by positivity) hle
  rw [AuxPrimeMarked.unramWord_radius_eq P s y] at hpos_rad
  have hposR : (0 : ℝ) < AuxPrimeMarked.numer P s (unramWordMarkEquiv P s y).val := by
    have := mul_pos hpos_rad hden_pos
    rwa [div_mul_cancel₀ _ hden_pos.ne'] at this
  exact_mod_cast hposR

/-- **Simultaneous Weighted-Order Finrank Squeeze at `p = P.d` (ZERO `hu`!):**
from the place-decomposed `auxFullTorus`-equivariant formal group `(T_dec, Z_dec, Mp, M_π)` and
the special-fibre `[P.d]`-kernel finrank bound `≤ P.d ^ auxOrbitHeight P s`, proves SIMULTANEOUSLY
in ONE call to `prod_le_prod_mul_finrank_of_weightedOrder` that:
1. EVERY ramified `[rEInt]`-Frobenius predecessor coefficient `coeff (P.d • single (g⁻¹ r) 1) (M_π r)` is a `p`-adic unit (`norm = 1`), AND
2. EVERY unramified `[P.d]`-Frobenius predecessor coefficient `coeff (P.d ^ predExp y • single (predMark y) 1) (Mp y)` is a `p`-adic unit (`norm = 1`)! -/
theorem exists_aux_unit_predCoeff_of_formalGroup_finrank
    (T_dec Z_dec : P.Φ s → MvPowerSeries (P.Φ s) ℂ_[P.d])
    (Mp M_π : P.Φ s → MvPowerSeries (P.Φ s) (valRingCp P.d))
    (hT₀ : ∀ τ, constantCoeff (T_dec τ) = 0)
    (hT₁ : ∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (T_dec τ) = coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) ℂ_[P.d]))
    (hZ₀ : ∀ τ, constantCoeff (Z_dec τ) = 0)
    (hTZ : ∀ τ, (T_dec τ).subst Z_dec = MvPowerSeries.X τ)
    (hZT : ∀ τ, (Z_dec τ).subst T_dec = MvPowerSeries.X τ)
    (hT_place : ∀ τ (d : P.Φ s →₀ ℕ), coeff d (T_dec τ) ≠ 0 →
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)))
    (hend : ∀ (a : 𝓞 (P.E s)) (τ : P.Φ s),
      ∃ G : MvPowerSeries (P.Φ s) (valRingCp P.d),
        rescale (fun σ ↦ ιₚ (Φ σ (a : P.E s))) (T_dec τ) = (seriesToCp G).subst T_dec)
    (hMp_subst : ∀ τ, rescale (fun _ ↦ (P.d : ℂ_[P.d])) (T_dec τ) = (seriesToCp (Mp τ)).subst T_dec)
    (hMp₁ : ∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (Mp τ) = (P.d : valRingCp P.d) * coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp P.d)))
    (hMp_place : ∀ τ (d : P.Φ s →₀ ℕ), coeff d (Mp τ) ≠ 0 →
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)))
    (hMp_equiv : ∀ (η : auxFullTorus P s) (τ : P.Φ s),
      rescale (fun σ ↦ (auxFullTorusWeightVal P s σ η : valRingCp P.d)) (Mp τ) =
        (auxFullTorusWeightVal P s τ η : valRingCp P.d) • Mp τ)
    (hMπ_subst : ∀ τ, rescale (fun σ ↦ ιₚ (Φ σ (P.rE s))) (T_dec τ) = (seriesToCp (M_π τ)).subst T_dec)
    (hMπ₁ : ∀ τ (d : P.Φ s →₀ ℕ), d.degree ≤ 1 →
      coeff d (M_π τ) = ⟨ιₚ (Φ τ (P.rE s)), norm_phi_rE_le_one P s (Φ τ)⟩ *
        coeff d (MvPowerSeries.X τ : MvPowerSeries (P.Φ s) (valRingCp P.d)))
    (hMπ_place : ∀ τ (d : P.Φ s →₀ ℕ), coeff d (M_π τ) ≠ 0 →
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)))
    (hMπ_equiv : ∀ (η : auxFullTorus P s) (τ : P.Φ s),
      rescale (fun σ ↦ (auxFullTorusWeightVal P s σ η : valRingCp P.d)) (M_π τ) =
        (auxFullTorusWeightVal P s τ η : valRingCp P.d) • M_π τ)
    {κ : Type} [Field κ] (res : valRingCp P.d →+* κ)
    (hres_ker : ∀ x : valRingCp P.d, res x = 0 ↔ ‖(x : ℂ_[P.d])‖ < 1)
    [FiniteDimensional κ (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (Mp τ).map res))]
    (hfin_le : Module.finrank κ
        (MvPowerSeries (P.Φ s) κ ⧸ Ideal.span (Set.range fun τ ↦ (Mp τ).map res)) ≤
      P.d ^ auxOrbitHeight P s) :
    (∀ r : Row (ramBlock P s) true,
      ‖((coeff (P.d • Finsupp.single ((ramBlockPermG P s).symm r).val 1) (M_π r.val) : valRingCp P.d) : ℂ_[P.d])‖ = 1) ∧
    (∀ y : (unramWord P s).Mark,
      ‖((coeff (P.d ^ (unramWord P s).predExp y •
          Finsupp.single (unramWordMarkEquiv P s ((unramWord P s).predMark y)).val 1)
        (Mp (unramWordMarkEquiv P s y).val) : valRingCp P.d) : ℂ_[P.d])‖ = 1) := by
  have hT_sub : HasSubst T_dec := hasSubst_of_constantCoeff_zero hT₀
  have hZ_sub : HasSubst Z_dec := hasSubst_of_constantCoeff_zero hZ₀
  have hMπ₀ (τ : P.Φ s) : constantCoeff (M_π τ) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hMπ₁ τ 0 (by simp), coeff_zero_X, mul_zero]
  have hres_p : res (P.d : valRingCp P.d) = 0 := (hres_ker _).2 (by
    change ‖(P.d : ℂ_[P.d])‖ < 1; rw [norm_p_eq_inv]; exact inv_lt_one_of_one_lt₀ (mod_cast P.d_prime.one_lt))
  -- Step 1: Build `M_u0` for `u₀ = P.d / (-ramQ P s) ∈ ℤ_pˣ` and prove `Mp r.val = (M_u0 r.val) ∘ M_π ∘ M_π` on `RamRow`.
  set u₀ : ℂ_[P.d] := (P.d : ℂ_[P.d]) / (-ramQ P s)
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]; rw [norm_div, norm_neg, norm_p_eq_inv, norm_ramQ,
      div_self (inv_pos.2 (Nat.cast_pos.2 P.d_prime.pos)).ne']
  have hM_u0_ex (τ : P.Φ s) : (rescale (fun _ ↦ u₀) (T_dec τ)).subst Z_dec ∈ seriesToCp.range := by
    obtain ⟨n_seq, hn_seq⟩ := ramQ_inv_mul_d_tendsto_nat P s
    refine subst_rescale_mem_seriesToCp_of_tendsto (T_dec τ) Z_dec hZ₀
      (fun j _ ↦ (n_seq j : ℂ_[P.d])) (fun _ ↦ u₀) (fun _ ↦ hn_seq) fun j ↦ ?_
    obtain ⟨G, hG⟩ := hend (n_seq j : 𝓞 (P.E s)) τ
    refine ⟨G, ?_⟩
    have h1 : rescale (fun _ : P.Φ s ↦ (n_seq j : ℂ_[P.d])) (T_dec τ) = (seriesToCp G).subst T_dec := by
      simpa only [map_natCast] using hG
    rw [h1, subst_comp_subst_apply hT_sub hZ_sub,
      show (fun σ ↦ (T_dec σ).subst Z_dec) = MvPowerSeries.X from funext hTZ, MvPowerSeries.subst_self, id_eq]
  choose M_u0 hM_u0_eq using hM_u0_ex
  have hM_u0_subst (τ : P.Φ s) : rescale (fun _ ↦ u₀) (T_dec τ) = (seriesToCp (M_u0 τ)).subst T_dec := by
    rw [hM_u0_eq τ, subst_comp_subst_apply hZ_sub hT_sub,
      show (fun σ ↦ (Z_dec σ).subst T_dec) = MvPowerSeries.X from funext hZT, MvPowerSeries.subst_self, id_eq]
  have hM_u0₀ (τ : P.Φ s) : constantCoeff (M_u0 τ) = 0 := by
    apply Subtype.ext; change constantCoeff (seriesToCp (M_u0 τ)) = 0
    have h1 := congrArg constantCoeff (hM_u0_subst τ)
    rw [constantCoeff_rescale_mv, hT₀ τ] at h1
    have h2 := coeff_subst_eq_of_strict_aux (seriesToCp (M_u0 τ)) T_dec hT₁ 0 (by simp)
    simpa using h2.symm.trans h1.symm
  have hM_u0_place (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hd : coeff d (M_u0 τ) ≠ 0) :
      ∀ σ ∈ d.support, placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)) := by
    let placeProj (σ : P.Φ s) : ℂ_[P.d] := if placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ)) then 1 else 0
    have hT_res : rescale placeProj (T_dec τ) = T_dec τ := by
      ext e; rw [coeff_rescale]
      by_cases he0 : coeff e (T_dec τ) = 0
      · rw [he0, mul_zero]
      · have hprod1 : (e.prod fun r m ↦ placeProj r ^ m) = 1 := by
          rw [Finsupp.prod]; refine Finset.prod_eq_one fun σ hσ ↦ by
            rw [show placeProj σ = 1 from ite_eq_left (hT_place τ e he0 σ hσ), one_pow]
        rw [hprod1, one_mul]
    have hT_res_all (σ : P.Φ s) : rescale placeProj (T_dec σ) = placeProj σ • T_dec σ := by
      by_cases hpl : placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ τ))
      · rw [show placeProj σ = 1 from ite_eq_left hpl, one_smul]
        ext e; rw [coeff_rescale]
        by_cases he0 : coeff e (T_dec σ) = 0
        · rw [he0, mul_zero]
        · have hprod1 : (e.prod fun r m ↦ placeProj r ^ m) = 1 := by
            rw [Finsupp.prod]; refine Finset.prod_eq_one fun r hr ↦ by
              rw [show placeProj r = 1 from ite_eq_left ((hT_place σ e he0 r hr).trans hpl), one_pow]
          rw [hprod1, one_mul]
      · rw [show placeProj σ = 0 from ite_eq_right hpl, zero_smul]
        ext e; rw [coeff_rescale, map_zero]
        by_cases he0 : coeff e (T_dec σ) = 0
        · rw [he0, mul_zero]
        · by_cases hez : e = 0
          · subst hez; exfalso; exact he0 (by rw [coeff_zero_eq_constantCoeff_apply, hT₀ σ])
          · obtain ⟨r, hr⟩ : ∃ r, e r ≠ 0 := by by_contra! h; exact hez (Finsupp.ext h)
            have hprod0 : (e.prod fun m j ↦ placeProj m ^ j) = 0 := by
              rw [Finsupp.prod]; refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hr) ?_
              rw [show placeProj r = 0 from ite_eq_right ((hT_place σ e he0 r (Finsupp.mem_support_iff.2 hr)).symm ▸ hpl)]
              exact zero_pow hr
            rw [hprod0, zero_mul]
    have hM_res : rescale placeProj (seriesToCp (M_u0 τ)) = seriesToCp (M_u0 τ) := by
      have h1 : (rescale placeProj (seriesToCp (M_u0 τ))).subst T_dec = (seriesToCp (M_u0 τ)).subst T_dec := by
        rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X _) hT_sub]
        have hsub : (fun σ ↦ MvPowerSeries.subst T_dec ((placeProj • MvPowerSeries.X) σ)) =
            fun σ ↦ rescale placeProj (T_dec σ) := funext fun σ ↦ by
          change MvPowerSeries.subst T_dec (placeProj σ • (MvPowerSeries.X σ : MvPowerSeries (P.Φ s) ℂ_[P.d])) = _
          rw [subst_smul hT_sub, subst_X hT_sub, hT_res_all σ]
        rw [hsub, show (seriesToCp (M_u0 τ)).subst (fun σ ↦ rescale placeProj (T_dec σ)) =
            rescale placeProj ((seriesToCp (M_u0 τ)).subst T_dec) by
          rw [rescale_eq_subst, subst_comp_subst_apply hT_sub (HasSubst.smul_X _)]
          congr 1; funext σ; rw [← rescale_eq_subst], ← hM_u0_subst τ, rescale_rescale,
          mul_comm (fun _ : P.Φ s ↦ u₀) placeProj, ← rescale_rescale, hT_res]
      have h2 := congrArg (fun f ↦ f.subst Z_dec) h1
      rw [subst_comp_subst_apply hT_sub hZ_sub, subst_comp_subst_apply hT_sub hZ_sub,
        show (fun σ ↦ (T_dec σ).subst Z_dec) = MvPowerSeries.X from funext hTZ, MvPowerSeries.subst_self,
        id_eq, id_eq] at h2
      exact h2
    intro σ hσ; by_contra hne; apply hd
    apply Subtype.ext; change coeff d (seriesToCp (M_u0 τ)) = 0
    rw [← hM_res, coeff_rescale]
    have hprod0 : (d.prod fun r m ↦ placeProj r ^ m) = 0 := by
      rw [Finsupp.prod]; refine Finset.prod_eq_zero hσ ?_
      rw [show placeProj σ = 0 from ite_eq_right hne]; exact zero_pow (Finsupp.mem_support_iff.1 hσ)
    rw [hprod0, zero_mul]
  have hMp_eq_ram (r : Row (ramBlock P s) true) :
      Mp r.val = (M_u0 r.val).subst (fun σ ↦ (M_π σ).subst M_π) := by
    have hram_r : ‖ιₚ (Φ r.val (P.rE s))‖ < 1 := by have := r.property; simpa [ramBlock] using this
    have hT_ramPi (σ : P.Φ s) (hpl : placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ r.val))) :
        rescale (fun _ ↦ ramPi P s) (T_dec σ) = (seriesToCp (M_π σ)).subst T_dec := by
      rw [← hMπ_subst σ]
      ext d; rw [coeff_rescale, coeff_rescale]
      by_cases hd0 : coeff d (T_dec σ) = 0
      · rw [hd0, mul_zero, mul_zero]
      · congr 1; rw [Finsupp.prod, Finsupp.prod]
        refine Finset.prod_congr rfl fun τ hτ ↦ ?_
        have hτ_pl : placeOfEmb (ιₚ.comp (Φ τ)) = placeOfEmb (ιₚ.comp (Φ r.val)) :=
          (hT_place σ d hd0 τ hτ).trans hpl
        have hτ_ram : ‖ιₚ (Φ τ (P.rE s))‖ < 1 := by
          rw [← rEInt_mem_placeOfEmb_iff, hτ_pl]; exact (rEInt_mem_placeOfEmb_iff P s (Φ r.val)).2 hram_r
        have hτ_eq : ramPi P s = ιₚ (Φ τ (P.rE s)) := ramPi_eq P s ⟨τ, by simp [hτ_ram]⟩
        rw [hτ_eq]
    have hMπ_sq_subst : rescale (fun _ ↦ (ramPi P s) ^ 2) (T_dec r.val) =
        (seriesToCp ((M_π r.val).subst M_π)).subst T_dec := by
      have h1 : rescale (fun _ ↦ (ramPi P s) ^ 2) (T_dec r.val) =
          rescale (fun _ ↦ ramPi P s) (rescale (fun _ ↦ ramPi P s) (T_dec r.val)) := by
        rw [rescale_rescale]; congr 2; funext _; rw [sq]; rfl
      rw [h1, hT_ramPi r.val rfl, rescale_eq_subst,
        subst_comp_subst_apply hT_sub (HasSubst.smul_X _)]
      have hsub : (fun σ ↦ MvPowerSeries.subst ((fun _ ↦ ramPi P s) • MvPowerSeries.X) (T_dec σ)) =
          fun σ ↦ rescale (fun _ ↦ ramPi P s) (T_dec σ) := funext fun σ ↦ (rescale_eq_subst _ _).symm
      rw [hsub]
      have hswap : (seriesToCp (M_π r.val)).subst (fun σ ↦ rescale (fun _ ↦ ramPi P s) (T_dec σ)) =
          (seriesToCp (M_π r.val)).subst (fun σ ↦ (seriesToCp (M_π σ)).subst T_dec) := by
        have hS1 : HasSubst (fun σ ↦ rescale (fun _ ↦ ramPi P s) (T_dec σ)) :=
          hasSubst_of_constantCoeff_zero fun σ ↦ by rw [constantCoeff_rescale_mv, hT₀ σ]
        have hS2 : HasSubst (fun σ ↦ (seriesToCp (M_π σ)).subst T_dec) :=
          hasSubst_of_constantCoeff_zero fun σ ↦
            constantCoeff_subst_eq_zero hT_sub hT₀ (by rw [seriesToCp, constantCoeff_map, hMπ₀ σ, map_zero])
        ext d; rw [MvPowerSeries.coeff_subst hS1, MvPowerSeries.coeff_subst hS2]
        refine finsum_congr fun e ↦ ?_
        by_cases he0 : coeff e (seriesToCp (M_π r.val)) = 0
        · rw [he0, zero_smul, zero_smul]
        · congr 1; rw [Finsupp.prod, Finsupp.prod]; congr 1
          refine Finset.prod_congr rfl fun σ hσ ↦ ?_
          have hne_O : coeff e (M_π r.val) ≠ 0 := fun h0 ↦ he0 (by change ((coeff e (M_π r.val) : valRingCp P.d) : ℂ_[P.d]) = 0; rw [h0]; rfl)
          rw [hT_ramPi σ (hMπ_place r.val e hne_O σ hσ)]
      rw [hswap, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun σ ↦ by
        rw [seriesToCp, constantCoeff_map, hMπ₀ σ, map_zero]) hT_sub,
        seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hMπ₀)]
    have hMp_full : (seriesToCp (Mp r.val)).subst T_dec =
        (seriesToCp ((M_u0 r.val).subst (fun σ ↦ (M_π σ).subst M_π))).subst T_dec := by
      have hPd_eq : (fun _ : P.Φ s ↦ (P.d : ℂ_[P.d])) = (fun _ ↦ u₀) * (fun _ ↦ (ramPi P s) ^ 2) := by
        funext _; dsimp only [Pi.mul_apply, u₀]
        have hQne : ramQ P s ≠ 0 := norm_pos_iff.1 ((norm_ramQ P s).symm ▸ inv_pos.2 (Nat.cast_pos.2 P.d_prime.pos))
        rw [ramPi_sq]; field_simp [hQne]
      rw [← hMp_subst r.val, hPd_eq, ← rescale_rescale, hM_u0_subst r.val, rescale_eq_subst,
        subst_comp_subst_apply hT_sub (HasSubst.smul_X _)]
      have hsub : (fun σ ↦ MvPowerSeries.subst ((fun _ ↦ (ramPi P s) ^ 2) • MvPowerSeries.X) (T_dec σ)) =
          fun σ ↦ rescale (fun _ ↦ (ramPi P s) ^ 2) (T_dec σ) := funext fun σ ↦ (rescale_eq_subst _ _).symm
      rw [hsub]
      -- On `placeOfEmb r.val`, `rescale (ramPi^2) (T_dec σ) = ((M_π σ) ∘ M_π) ∘ T_dec`!
      have hMπ_sq_pl (σ : P.Φ s) (hpl : placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ r.val))) :
          rescale (fun _ ↦ (ramPi P s) ^ 2) (T_dec σ) = (seriesToCp ((M_π σ).subst M_π)).subst T_dec := by
        have h1 : rescale (fun _ ↦ (ramPi P s) ^ 2) (T_dec σ) =
            rescale (fun _ ↦ ramPi P s) (rescale (fun _ ↦ ramPi P s) (T_dec σ)) := by
          rw [rescale_rescale]; congr 2; funext _; rw [sq]; rfl
        rw [h1, hT_ramPi σ hpl, rescale_eq_subst, subst_comp_subst_apply hT_sub (HasSubst.smul_X _)]
        have hsub' : (fun τ ↦ MvPowerSeries.subst ((fun _ ↦ ramPi P s) • MvPowerSeries.X) (T_dec τ)) =
            fun τ ↦ rescale (fun _ ↦ ramPi P s) (T_dec τ) := funext fun τ ↦ (rescale_eq_subst _ _).symm
        rw [hsub']
        have hS1 : HasSubst (fun τ ↦ rescale (fun _ ↦ ramPi P s) (T_dec τ)) :=
          hasSubst_of_constantCoeff_zero fun τ ↦ by rw [constantCoeff_rescale_mv, hT₀ τ]
        have hS2 : HasSubst (fun τ ↦ (seriesToCp (M_π τ)).subst T_dec) :=
          hasSubst_of_constantCoeff_zero fun τ ↦
            constantCoeff_subst_eq_zero hT_sub hT₀ (by rw [seriesToCp, constantCoeff_map, hMπ₀ τ, map_zero])
        have hswap : (seriesToCp (M_π σ)).subst (fun τ ↦ rescale (fun _ ↦ ramPi P s) (T_dec τ)) =
            (seriesToCp (M_π σ)).subst (fun τ ↦ (seriesToCp (M_π τ)).subst T_dec) := by
          ext d; rw [MvPowerSeries.coeff_subst hS1, MvPowerSeries.coeff_subst hS2]
          refine finsum_congr fun e ↦ ?_
          by_cases he0 : coeff e (seriesToCp (M_π σ)) = 0
          · rw [he0, zero_smul, zero_smul]
          · congr 1; rw [Finsupp.prod, Finsupp.prod]; congr 1
            refine Finset.prod_congr rfl fun τ hτ ↦ ?_
            have hne_O : coeff e (M_π σ) ≠ 0 := fun h0 ↦ he0 (by change ((coeff e (M_π σ) : valRingCp P.d) : ℂ_[P.d]) = 0; rw [h0]; rfl)
            rw [hT_ramPi τ ((hMπ_place σ e hne_O τ hτ).trans hpl)]
        rw [hswap, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun τ ↦ by
          rw [seriesToCp, constantCoeff_map, hMπ₀ τ, map_zero]) hT_sub,
          seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hMπ₀)]
      have hS1 : HasSubst (fun σ ↦ rescale (fun _ ↦ (ramPi P s) ^ 2) (T_dec σ)) :=
        hasSubst_of_constantCoeff_zero fun σ ↦ by rw [constantCoeff_rescale_mv, hT₀ σ]
      have hMπ2₀ (σ : P.Φ s) : constantCoeff ((M_π σ).subst M_π) = 0 :=
        constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hMπ₀) hMπ₀ (hMπ₀ σ)
      have hS2 : HasSubst (fun σ ↦ (seriesToCp ((M_π σ).subst M_π)).subst T_dec) :=
        hasSubst_of_constantCoeff_zero fun σ ↦
          constantCoeff_subst_eq_zero hT_sub hT₀ (by rw [seriesToCp, constantCoeff_map, hMπ2₀ σ, map_zero])
      have hswap : (seriesToCp (M_u0 r.val)).subst (fun σ ↦ rescale (fun _ ↦ (ramPi P s) ^ 2) (T_dec σ)) =
          (seriesToCp (M_u0 r.val)).subst (fun σ ↦ (seriesToCp ((M_π σ).subst M_π)).subst T_dec) := by
        ext d; rw [MvPowerSeries.coeff_subst hS1, MvPowerSeries.coeff_subst hS2]
        refine finsum_congr fun e ↦ ?_
        by_cases he0 : coeff e (seriesToCp (M_u0 r.val)) = 0
        · rw [he0, zero_smul, zero_smul]
        · congr 1; rw [Finsupp.prod, Finsupp.prod]; congr 1
          refine Finset.prod_congr rfl fun σ hσ ↦ ?_
          have hne_O : coeff e (M_u0 r.val) ≠ 0 := fun h0 ↦ he0 (by change ((coeff e (M_u0 r.val) : valRingCp P.d) : ℂ_[P.d]) = 0; rw [h0]; rfl)
          rw [hMπ_sq_pl σ (hM_u0_place r.val e hne_O σ hσ)]
      rw [hswap, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun σ ↦ by
        rw [seriesToCp, constantCoeff_map, hMπ2₀ σ, map_zero]) hT_sub,
        seriesToCp, ← map_subst (hasSubst_of_constantCoeff_zero hMπ2₀)]
    have hc := congrArg (fun f ↦ f.subst Z_dec) hMp_full
    rw [subst_comp_subst_apply hT_sub hZ_sub, subst_comp_subst_apply hT_sub hZ_sub,
      show (fun σ ↦ (T_dec σ).subst Z_dec) = MvPowerSeries.X from funext hTZ, MvPowerSeries.subst_self,
      id_eq, id_eq] at hc
    ext d; exact congrArg (coeff d) hc
  -- Step 2: Weighted-order bounds for `(Mp τ).map res` on BOTH `RamRow` and `UnramRow`!
  let a_wt (τ : P.Φ s) : ℕ := if ramBlock P s τ then 1 else AuxPrimeMarked.numer P s τ
  let W₀_wt (τ : P.Φ s) : ℕ := if ramBlock P s τ then P.d ^ 2 else AuxPrimeMarked.numer P s τ + AuxPrimeMarked.denom P s
  have ha_pos (τ : P.Φ s) : 0 < a_wt τ := by
    dsimp only [a_wt]; split_ifs with hr
    · exact Nat.one_pos
    · have hfalse : ramBlock P s τ = false := Bool.eq_false_iff.2 hr
      let y := (unramWordMarkEquiv P s).symm ⟨τ, hfalse⟩
      have hτ_eq : (unramWordMarkEquiv P s y).val = τ := congrArg Subtype.val ((unramWordMarkEquiv P s).apply_symm_apply _)
      rw [← hτ_eq]; exact aux_unram_numer_pos P s y
  have hden_pos : 0 < AuxPrimeMarked.denom P s := AuxPrimeMarked.denom_pos P s
  have hW₀_pos (τ : P.Φ s) : 0 < W₀_wt τ := by
    dsimp only [W₀_wt]; split_ifs
    · exact pow_pos P.d_prime.pos 2
    · exact Nat.add_pos_right _ hden_pos
  have hprod_W₀ : ∏ τ : P.Φ s, W₀_wt τ = P.d ^ auxOrbitHeight P s * ∏ τ : P.Φ s, a_wt τ := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun τ : P.Φ s ↦ ramBlock P s τ = true) W₀_wt,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun τ : P.Φ s ↦ ramBlock P s τ = true) a_wt]
    have hram_W : ∏ τ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ ramBlock P s τ = true), W₀_wt τ =
        P.d ^ (2 * Fintype.card (Row (ramBlock P s) true)) := by
      have h1 : ∀ τ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ ramBlock P s τ = true), W₀_wt τ = P.d ^ 2 := fun τ hτ ↦ by
        simp [W₀_wt, (Finset.mem_filter.1 hτ).2]
      rw [Finset.prod_congr rfl h1, Finset.prod_const, ← pow_mul]
      congr 1; rw [Fintype.card_subtype, mul_comm]
    have hram_a : ∏ τ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ ramBlock P s τ = true), a_wt τ = 1 := by
      refine Finset.prod_eq_one fun τ hτ ↦ by simp [a_wt, (Finset.mem_filter.1 hτ).2]
    have hunram_W : ∏ τ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ ¬ramBlock P s τ = true), W₀_wt τ =
        P.d ^ (∑ y : (unramWord P s).Mark, (unramWord P s).predExp y) *
          ∏ τ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ ¬ramBlock P s τ = true), a_wt τ := by
      have hbij_W : ∏ τ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ ¬ramBlock P s τ = true), W₀_wt τ =
          ∏ y : (unramWord P s).Mark,
            (AuxPrimeMarked.numer P s (unramWordMarkEquiv P s y).val + AuxPrimeMarked.denom P s) := by
        refine (Finset.prod_bij (fun (y : (unramWord P s).Mark) _ ↦ (unramWordMarkEquiv P s y).val)
          (fun y _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [(unramWordMarkEquiv P s y).property]; decide⟩)
          (fun y₁ _ y₂ _ h ↦ (unramWordMarkEquiv P s).injective (Subtype.ext h))
          (fun τ hτ ↦ ⟨(unramWordMarkEquiv P s).symm ⟨τ, Bool.eq_false_iff.2 (Finset.mem_filter.1 hτ).2⟩,
            Finset.mem_univ _, congrArg Subtype.val ((unramWordMarkEquiv P s).apply_symm_apply _)⟩)
          (fun y _ ↦ by simp [W₀_wt, (unramWordMarkEquiv P s y).property])).symm
      have hbij_a : ∏ τ ∈ Finset.univ.filter (fun τ : P.Φ s ↦ ¬ramBlock P s τ = true), a_wt τ =
          ∏ y : (unramWord P s).Mark, AuxPrimeMarked.numer P s (unramWordMarkEquiv P s y).val := by
        refine (Finset.prod_bij (fun (y : (unramWord P s).Mark) _ ↦ (unramWordMarkEquiv P s y).val)
          (fun y _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [(unramWordMarkEquiv P s y).property]; decide⟩)
          (fun y₁ _ y₂ _ h ↦ (unramWordMarkEquiv P s).injective (Subtype.ext h))
          (fun τ hτ ↦ ⟨(unramWordMarkEquiv P s).symm ⟨τ, Bool.eq_false_iff.2 (Finset.mem_filter.1 hτ).2⟩,
            Finset.mem_univ _, congrArg Subtype.val ((unramWordMarkEquiv P s).apply_symm_apply _)⟩)
          (fun y _ ↦ by simp [a_wt, (unramWordMarkEquiv P s y).property])).symm
      rw [hbij_W, hbij_a]
      simp_rw [← aux_unram_numer_pred_balance P s]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 1
      have hpred_bij : Function.Bijective (unramWord P s).predMark := by
        refine (Finite.injective_iff_bijective).1 fun y₁ y₂ h ↦ ?_
        -- `predMark` is injective since `predMark y` uniquely determines the NEXT marked point `y`!
        let k₁ := (unramWord P s).predExp y₁
        let k₂ := (unramWord P s).predExp y₂
        have hs₁ := nativeCMWord_pred_step (unramWord P s) y₁
        have hs₂ := nativeCMWord_pred_step (unramWord P s) y₂
        have hk1 : 1 ≤ k₁ := by rw [show k₁ = (unramWord P s).predExp y₁ from rfl, NativeCMWord.predExp]; omega
        have hk2 : 1 ≤ k₂ := by rw [show k₂ = (unramWord P s).predExp y₂ from rfl, NativeCMWord.predExp]; omega
        have hkeq : k₁ = k₂ := by
          rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
          · exfalso; exact hs₂.2 k₁ hk1 hlt (h ▸ hs₁.1 ▸ y₁.2)
          · exact heq
          · exfalso; exact hs₁.2 k₂ hk2 hgt (h.symm ▸ hs₂.1 ▸ y₂.2)
        apply Subtype.ext
        have h1 : (unramWord P s).g^[k₁] ((unramWord P s).predMark y₁).val = y₁.val := hs₁.1
        have h2 : (unramWord P s).g^[k₂] ((unramWord P s).predMark y₂).val = y₂.val := hs₂.1
        rw [← h1, ← h2, h, hkeq]
      exact Fintype.prod_bijective _ hpred_bij _ _ fun _ ↦ rfl
    rw [hram_W, hram_a, one_mul, hunram_W, auxOrbitHeight, pow_add]; ring
  -- Order bound for `(M_π r.val).map res` on `RamRow`.
  have hMπ_bar_ord (r : Row (ramBlock P s) true) (d : P.Φ s →₀ ℕ)
      (hne : coeff d ((M_π r.val).map res) ≠ 0) :
      d = P.d • Finsupp.single ((ramBlockPermG P s).symm r).val 1 ∨ 2 * P.d - 1 ≤ d.degree := by
    have hc_ne : coeff d (M_π r.val) ≠ 0 := fun h0 ↦ hne (by rw [coeff_map, h0, map_zero])
    have hd2 : 2 ≤ d.degree := by
      by_contra hd1; push Not at hd1; apply hne
      rw [coeff_map, hMπ₁ r.val d (by omega), map_mul]
      have hram_r : ‖ιₚ (Φ r.val (P.rE s))‖ < 1 := by have := r.property; simpa [ramBlock] using this
      rw [(hres_ker _).2 hram_r, zero_mul]
    have hchar (η : auxFullTorus P s) :
        (∏ σ ∈ d.support, embAuxTorusWeight P s (Φ σ) η ^ d σ) = embAuxTorusWeight P s (Φ r.val) η := by
      have heq := congrArg (fun f ↦ (valRingCp P.d).subtype (coeff d f)) (hMπ_equiv η r.val)
      simp only [coeff_rescale, coeff_smul, map_mul, Finsupp.prod, map_prod, map_pow] at heq
      have hc_cp : ((coeff d (M_π r.val) : valRingCp P.d) : ℂ_[P.d]) ≠ 0 := fun h ↦ hc_ne (Subtype.ext h)
      have hmul : (∏ x ∈ d.support, (embAuxTorusWeight P s (Φ x) η : ℂ_[P.d]) ^ d x) *
          ((coeff d (M_π r.val) : valRingCp P.d) : ℂ_[P.d]) =
          (embAuxTorusWeight P s (Φ r.val) η : ℂ_[P.d]) * ((coeff d (M_π r.val) : valRingCp P.d) : ℂ_[P.d]) := by
        simpa only [Subring.coe_subtype, auxFullTorusWeightVal_coe] using heq
      have hmul' := mul_right_cancel₀ hc_cp hmul
      apply Units.ext; rw [← Units.coeHom_apply, map_prod]; simpa only [map_pow, Units.coeHom_apply] using hmul'
    exact auxFullTorus_ram_orbit_dichotomy P s r d hd2 (hMπ_place r.val d hc_ne) hchar
  have hMπ_bar_deg (r : Row (ramBlock P s) true) (d : P.Φ s →₀ ℕ)
      (hne : coeff d ((M_π r.val).map res) ≠ 0) : P.d ≤ d.degree := by
    rcases hMπ_bar_ord r d hne with rfl | hge
    · simp
    · have := three_le_d P; omega
  -- Helper: substitution of series of degree ≥ M into a series of degree ≥ K has degree ≥ K * M!
  have hsubst_deg_ge : ∀ (F : MvPowerSeries (P.Φ s) κ) (G : P.Φ s → MvPowerSeries (P.Φ s) κ)
      (K M : ℕ) (S : P.Φ s → Prop),
      (∀ d, coeff d F ≠ 0 → K ≤ d.degree ∧ ∀ σ ∈ d.support, S σ) →
      (∀ σ, S σ → constantCoeff (G σ) = 0 ∧ ∀ e, coeff e (G σ) ≠ 0 → M ≤ e.degree) →
      ∀ d, coeff d (F.subst (fun σ ↦ if S σ then G σ else 0)) ≠ 0 → K * M ≤ d.degree := by
    intro F G K M S hF hG d hd
    have hGs : HasSubst (fun σ ↦ if S σ then G σ else 0) :=
      hasSubst_of_constantCoeff_zero fun σ ↦ by split_ifs with hS; exact (hG σ hS).1; simp
    have hmul_deg : ∀ (A B : MvPowerSeries (P.Φ s) κ) (a b : ℕ),
        (∀ x, coeff x A ≠ 0 → a ≤ x.degree) → (∀ y, coeff y B ≠ 0 → b ≤ y.degree) →
        ∀ z, coeff z (A * B) ≠ 0 → a + b ≤ z.degree := by
      intro A B a b hA hB z hz
      by_contra hlt; push Not at hlt; apply hz
      rw [coeff_mul]; refine Finset.sum_eq_zero fun xy hxy ↦ ?_
      have hdeg_xy : xy.1.degree + xy.2.degree = z.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hxy]
      by_cases h1 : coeff xy.1 A = 0
      · rw [h1, zero_mul]
      · by_cases h2 : coeff xy.2 B = 0
        · rw [h2, mul_zero]
        · exfalso; have := hA xy.1 h1; have := hB xy.2 h2; omega
    have hpow_deg : ∀ (A : MvPowerSeries (P.Φ s) κ) (n : ℕ),
        (∀ x, coeff x A ≠ 0 → M ≤ x.degree) → ∀ z, coeff z (A ^ n) ≠ 0 → n * M ≤ z.degree := by
      intro A n hA
      induction n with
      | zero => intro z _; simp
      | succ n ih =>
        intro z hz; rw [pow_succ] at hz
        have h1 := hmul_deg (A ^ n) A (n * M) M ih hA z hz
        rwa [Nat.succ_mul]
    have hprod_deg : ∀ (e : P.Φ s →₀ ℕ), (∀ σ ∈ e.support, S σ) →
        ∀ z, coeff z (e.prod fun σ n ↦ (if S σ then G σ else 0) ^ n) ≠ 0 → e.degree * M ≤ z.degree := by
      intro e
      induction e using Finsupp.induction with
      | zero => intro _ z _; simp
      | single_add σ n e' hσ hn ih =>
        intro hS z hz
        rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_single_index (h := fun σ n ↦ (if S σ then G σ else 0) ^ n) (pow_zero _)] at hz
        have hSσ : S σ := hS σ (Finsupp.mem_support_iff.2 (by
          simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.1 hσ, hn]))
        have hSe' : ∀ τ ∈ e'.support, S τ := fun τ hτ ↦ hS τ (Finsupp.mem_support_iff.2 (by
          have hne : τ ≠ σ := fun h ↦ hσ (h ▸ hτ)
          simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hne, Finsupp.mem_support_iff.1 hτ]))
        rw [ite_eq_left hSσ] at hz
        have h1 := hmul_deg (G σ ^ n) (e'.prod fun τ m ↦ (if S τ then G τ else 0) ^ m) (n * M) (e'.degree * M)
          (hpow_deg (G σ) n (hG σ hSσ).2) (ih hSe') z hz
        rw [map_add, Finsupp.degree_single, add_mul]; exact h1
    rw [MvPowerSeries.coeff_subst hGs] at hd
    by_contra hlt; push Not at hlt; apply hd
    refine finsum_eq_zero_of_forall_eq_zero fun e ↦ ?_
    by_cases he0 : coeff e F = 0
    · rw [he0, zero_smul]
    · obtain ⟨hKe, hSe⟩ := hF e he0
      suffices h0 : coeff d (e.prod fun σ n ↦ (if S σ then G σ else 0) ^ n) = 0 by rw [h0, smul_zero]
      by_contra hne
      have hde := hprod_deg e hSe d hne
      have hKM := Nat.mul_le_mul_right M hKe
      omega
  have hMp_bar_ram_deg (r : Row (ramBlock P s) true) (d : P.Φ s →₀ ℕ)
      (hne : coeff d ((Mp r.val).map res) ≠ 0) :
      P.d ^ 2 ≤ d.degree ∧
        (res (coeff (P.d • Finsupp.single ((ramBlockPermG P s).symm r).val 1) (M_π r.val)) = 0 →
          P.d * (2 * P.d - 1) ≤ d.degree) := by
    have hram_pl (σ : P.Φ s) (hpl : placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ r.val))) :
        ramBlock P s σ = true := by
      have hr : ‖ιₚ (Φ r.val (P.rE s))‖ < 1 := by have := r.property; simpa [ramBlock] using this
      have hσ : ‖ιₚ (Φ σ (P.rE s))‖ < 1 := by
        rw [← rEInt_mem_placeOfEmb_iff, hpl]; exact (rEInt_mem_placeOfEmb_iff P s (Φ r.val)).2 hr
      simp [ramBlock, hσ]
    have hMπ2_deg (r' : Row (ramBlock P s) true) (e : P.Φ s →₀ ℕ)
        (he : coeff e (((M_π r'.val).subst M_π).map res) ≠ 0) :
        P.d ^ 2 ≤ e.degree ∧
          (res (coeff (P.d • Finsupp.single ((ramBlockPermG P s).symm r').val 1) (M_π r'.val)) = 0 →
            P.d * (2 * P.d - 1) ≤ e.degree) := by
      rw [map_subst (hasSubst_of_constantCoeff_zero hMπ₀)] at he
      let S (σ : P.Φ s) : Prop := placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ r'.val))
      have hG_eq : ((M_π r'.val).map res).subst (fun σ ↦ (M_π σ).map res) =
          ((M_π r'.val).map res).subst (fun σ ↦ if S σ then (M_π σ).map res else 0) := by
        have hS1 : HasSubst (fun σ ↦ (M_π σ).map res) :=
          hasSubst_of_constantCoeff_zero fun σ ↦ by rw [constantCoeff_map, hMπ₀ σ, map_zero]
        have hS2 : HasSubst (fun σ ↦ if S σ then (M_π σ).map res else 0) :=
          hasSubst_of_constantCoeff_zero fun σ ↦ by split_ifs; rw [constantCoeff_map, hMπ₀ σ, map_zero]; simp
        ext a; rw [MvPowerSeries.coeff_subst hS1, MvPowerSeries.coeff_subst hS2]
        refine finsum_congr fun f ↦ ?_
        by_cases hf0 : coeff f ((M_π r'.val).map res) = 0
        · rw [hf0, zero_smul, zero_smul]
        · congr 1; rw [Finsupp.prod, Finsupp.prod]; congr 1
          refine Finset.prod_congr rfl fun σ hσ ↦ ?_
          have hne_O : coeff f (M_π r'.val) ≠ 0 := fun h0 ↦ hf0 (by rw [coeff_map, h0, map_zero])
          rw [ite_eq_left (hMπ_place r'.val f hne_O σ hσ)]
      rw [hG_eq] at he
      have hG_cond (σ : P.Φ s) (hS : S σ) :
          constantCoeff ((M_π σ).map res) = 0 ∧ ∀ a, coeff a ((M_π σ).map res) ≠ 0 → P.d ≤ a.degree := by
        refine ⟨by rw [constantCoeff_map, hMπ₀ σ, map_zero], fun a ha ↦ ?_⟩
        have hram_σ : ramBlock P s σ = true := by
          have hr' : ‖ιₚ (Φ r'.val (P.rE s))‖ < 1 := by have := r'.property; simpa [ramBlock] using this
          have hσ : ‖ιₚ (Φ σ (P.rE s))‖ < 1 := by
            rw [← rEInt_mem_placeOfEmb_iff, hS]; exact (rEInt_mem_placeOfEmb_iff P s (Φ r'.val)).2 hr'
          simp [ramBlock, hσ]
        exact hMπ_bar_deg ⟨σ, hram_σ⟩ a ha
      refine ⟨?_, fun hzero ↦ ?_⟩
      · have h1 := hsubst_deg_ge ((M_π r'.val).map res) (fun σ ↦ (M_π σ).map res) P.d P.d S
          (fun f hf ↦ ⟨hMπ_bar_deg r' f hf, hMπ_place r'.val f (fun h0 ↦ hf (by rw [coeff_map, h0, map_zero]))⟩)
          hG_cond e he
        rwa [← sq] at h1
      · have h1 := hsubst_deg_ge ((M_π r'.val).map res) (fun σ ↦ (M_π σ).map res) (2 * P.d - 1) P.d S
          (fun f hf ↦ ⟨(hMπ_bar_ord r' f hf).resolve_left (fun hpred ↦ hf (by rw [coeff_map, hpred]; exact hzero)),
            hMπ_place r'.val f (fun h0 ↦ hf (by rw [coeff_map, h0, map_zero]))⟩)
          hG_cond e he
        rwa [mul_comm] at h1
    -- Now pass through `M_u0 r.val`!
    rw [hMp_eq_ram r] at hne
    have hMπ2₀ (σ : P.Φ s) : constantCoeff ((M_π σ).subst M_π) = 0 :=
      constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hMπ₀) hMπ₀ (hMπ₀ σ)
    rw [map_subst (hasSubst_of_constantCoeff_zero hMπ2₀)] at hne
    let S (σ : P.Φ s) : Prop := placeOfEmb (ιₚ.comp (Φ σ)) = placeOfEmb (ιₚ.comp (Φ r.val))
    have hM_u0_split : (M_u0 r.val).map res =
        MvPowerSeries.C (res (coeff (Finsupp.single r.val 1) (M_u0 r.val))) * MvPowerSeries.X r.val +
          ((M_u0 r.val).map res - MvPowerSeries.C (res (coeff (Finsupp.single r.val 1) (M_u0 r.val))) * MvPowerSeries.X r.val) := by
      ring
    have hG_sub : HasSubst (fun σ ↦ ((M_π σ).subst M_π).map res) :=
      hasSubst_of_constantCoeff_zero fun σ ↦ by rw [constantCoeff_map, hMπ2₀ σ, map_zero]
    rw [hM_u0_split, ← coe_substAlgHom hG_sub, map_add, coe_substAlgHom hG_sub, map_add] at hne
    have hhi_deg (e : P.Φ s →₀ ℕ)
        (he : coeff e (((M_u0 r.val).map res - MvPowerSeries.C (res (coeff (Finsupp.single r.val 1) (M_u0 r.val))) *
          MvPowerSeries.X r.val).subst (fun σ ↦ ((M_π σ).subst M_π).map res)) ≠ 0) :
        2 * P.d ^ 2 ≤ e.degree := by
      let H_hi := (M_u0 r.val).map res - MvPowerSeries.C (res (coeff (Finsupp.single r.val 1) (M_u0 r.val))) * MvPowerSeries.X r.val
      have hH_ge2 (f : P.Φ s →₀ ℕ) (hf : coeff f H_hi ≠ 0) : 2 ≤ f.degree ∧ ∀ σ ∈ f.support, S σ := by
        have hM_u0₁ (g : P.Φ s →₀ ℕ) (hg : g.degree ≤ 1) :
            coeff g (M_u0 r.val) = ⟨u₀, hu₀_norm.le⟩ * coeff g (MvPowerSeries.X r.val : MvPowerSeries (P.Φ s) (valRingCp P.d)) := by
          apply Subtype.ext; change coeff g (seriesToCp (M_u0 r.val)) = _
          rw [← coeff_subst_eq_of_strict_aux (seriesToCp (M_u0 r.val)) T_dec hT₁ g hg, ← hM_u0_subst r.val,
            coeff_rescale, hT₁ r.val g hg]
          by_cases hgx : g = Finsupp.single r.val 1
          · subst hgx; simp [coeff_X]
          · simp [coeff_X, hgx]
        have hf2 : 2 ≤ f.degree := by
          by_contra hlt1; push Not at hlt1; apply hf
          dsimp only [H_hi]; rw [map_sub, coeff_map, coeff_C_mul, coeff_X, hM_u0₁ f (by omega)]
          by_cases hfx : f = Finsupp.single r.val 1
          · subst hfx; rw [ite_eq_left rfl, coeff_X, ite_eq_left rfl, mul_one, mul_one, hM_u0₁ _ (by simp),
              coeff_X, ite_eq_left rfl, mul_one, sub_self]
          · rw [ite_eq_right hfx, coeff_X, ite_eq_right hfx, mul_zero, mul_zero, map_zero, sub_self]
        have hfM : coeff f (M_u0 r.val) ≠ 0 := by
          intro h0; apply hf; dsimp only [H_hi]
          rw [map_sub, coeff_map, h0, map_zero, coeff_C_mul, coeff_X,
            ite_eq_right (fun h ↦ by subst h; simp at hf2), mul_zero, sub_self]
        exact ⟨hf2, hM_u0_place r.val f hfM⟩
      have hG_eq : H_hi.subst (fun σ ↦ ((M_π σ).subst M_π).map res) =
          H_hi.subst (fun σ ↦ if S σ then ((M_π σ).subst M_π).map res else 0) := by
        have hS2 : HasSubst (fun σ ↦ if S σ then ((M_π σ).subst M_π).map res else 0) :=
          hasSubst_of_constantCoeff_zero fun σ ↦ by split_ifs; rw [constantCoeff_map, hMπ2₀ σ, map_zero]; simp
        ext a; rw [MvPowerSeries.coeff_subst hG_sub, MvPowerSeries.coeff_subst hS2]
        refine finsum_congr fun f ↦ ?_
        by_cases hf0 : coeff f H_hi = 0
        · rw [hf0, zero_smul, zero_smul]
        · congr 1; rw [Finsupp.prod, Finsupp.prod]; congr 1
          refine Finset.prod_congr rfl fun σ hσ ↦ by rw [ite_eq_left ((hH_ge2 f hf0).2 σ hσ)]
      rw [hG_eq] at he
      exact hsubst_deg_ge H_hi (fun σ ↦ ((M_π σ).subst M_π).map res) 2 (P.d ^ 2) S hH_ge2
        (fun σ hS ↦ ⟨by rw [constantCoeff_map, hMπ2₀ σ, map_zero], fun a ha ↦ (hMπ2_deg ⟨σ, hram_pl σ hS⟩ a ha).1⟩) e he
    have hlin_eq : (MvPowerSeries.C (res (coeff (Finsupp.single r.val 1) (M_u0 r.val))) * MvPowerSeries.X r.val).subst
        (fun σ ↦ ((M_π σ).subst M_π).map res) =
        MvPowerSeries.C (res (coeff (Finsupp.single r.val 1) (M_u0 r.val))) * (((M_π r.val).subst M_π).map res) := by
      rw [← coe_substAlgHom hG_sub, map_mul, coe_substAlgHom hG_sub, subst_C, subst_X hG_sub]
    rw [hlin_eq] at hne
    have hcases : coeff d (MvPowerSeries.C (res (coeff (Finsupp.single r.val 1) (M_u0 r.val))) *
        (((M_π r.val).subst M_π).map res)) ≠ 0 ∨
      coeff d (((M_u0 r.val).map res - MvPowerSeries.C (res (coeff (Finsupp.single r.val 1) (M_u0 r.val))) *
        MvPowerSeries.X r.val).subst (fun σ ↦ ((M_π σ).subst M_π).map res)) ≠ 0 := by
      by_contra! hboth; apply hne; rw [hboth.1, hboth.2, add_zero]
    rcases hcases with hlin | hhi
    · rw [coeff_C_mul] at hlin
      exact hMπ2_deg r d (right_ne_zero_of_mul hlin)
    · have h2p2 := hhi_deg d hhi
      refine ⟨by nlinarith, fun _ ↦ ?_⟩
      have : P.d * (2 * P.d - 1) ≤ 2 * P.d ^ 2 := by
        have h1 : 2 * P.d - 1 ≤ 2 * P.d := Nat.sub_le _ _
        calc P.d * (2 * P.d - 1) ≤ P.d * (2 * P.d) := Nat.mul_le_mul_left _ h1
          _ = 2 * P.d ^ 2 := by ring
      omega
  -- Weighted-order bound for `(Mp τ).map res` on ALL `τ : P.Φ s`!
  have hMp_bar_unram (y : (unramWord P s).Mark) (d : P.Φ s →₀ ℕ)
      (hne : coeff d ((Mp (unramWordMarkEquiv P s y).val).map res) ≠ 0) :
      (d = P.d ^ (unramWord P s).predExp y •
          Finsupp.single (unramWordMarkEquiv P s ((unramWord P s).predMark y)).val 1 ∧
        ∑ σ : P.Φ s, d σ * a_wt σ = W₀_wt (unramWordMarkEquiv P s y).val) ∨
      W₀_wt (unramWordMarkEquiv P s y).val + AuxPrimeMarked.denom P s ≤ ∑ σ : P.Φ s, d σ * a_wt σ := by
    set τ := (unramWordMarkEquiv P s y).val
    have hc_ne : coeff d (Mp τ) ≠ 0 := fun h0 ↦ hne (by rw [coeff_map, h0, map_zero])
    have hd2 : 2 ≤ d.degree := by
      by_contra hd1; push Not at hd1; apply hne
      rw [coeff_map, hMp₁ τ d (by omega), map_mul, hres_p, zero_mul]
    have hchar (η : auxFullTorus P s) :
        (∏ σ ∈ d.support, embAuxTorusWeight P s (Φ σ) η ^ d σ) = embAuxTorusWeight P s (Φ τ) η := by
      have heq := congrArg (fun f ↦ (valRingCp P.d).subtype (coeff d f)) (hMp_equiv η τ)
      simp only [coeff_rescale, coeff_smul, map_mul, Finsupp.prod, map_prod, map_pow] at heq
      have hc_cp : ((coeff d (Mp τ) : valRingCp P.d) : ℂ_[P.d]) ≠ 0 := fun h ↦ hc_ne (Subtype.ext h)
      have hmul : (∏ x ∈ d.support, (embAuxTorusWeight P s (Φ x) η : ℂ_[P.d]) ^ d x) *
          ((coeff d (Mp τ) : valRingCp P.d) : ℂ_[P.d]) =
          (embAuxTorusWeight P s (Φ τ) η : ℂ_[P.d]) * ((coeff d (Mp τ) : valRingCp P.d) : ℂ_[P.d]) := by
        simpa only [Subring.coe_subtype, auxFullTorusWeightVal_coe] using heq
      have hmul' := mul_right_cancel₀ hc_cp hmul
      apply Units.ext; rw [← Units.coeHom_apply, map_prod]; simpa only [map_pow, Units.coeHom_apply] using hmul'
    have hunram_supp (σ : P.Φ s) (hσ : σ ∈ d.support) : ramBlock P s σ = false := by
      have hpl := hMp_place τ d hc_ne σ hσ
      have hnot_τ : ¬‖ιₚ (Φ τ (P.rE s))‖ < 1 := by
        have := (unramWordMarkEquiv P s y).property; simpa [ramBlock, decide_eq_false_iff_not] using this
      have hnot_σ : ¬‖ιₚ (Φ σ (P.rE s))‖ < 1 := fun hlt ↦ hnot_τ (by
        rw [← rEInt_mem_placeOfEmb_iff, ← hpl]; exact (rEInt_mem_placeOfEmb_iff P s (Φ σ)).2 hlt)
      simp [ramBlock, hnot_σ]
    have hsum_eq : ∑ σ : P.Φ s, d σ * a_wt σ = ∑ σ : P.Φ s, d σ * AuxPrimeMarked.numer P s σ := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases hσ : d σ = 0
      · simp [hσ]
      · simp [a_wt, hunram_supp σ (Finsupp.mem_support_iff.2 hσ)]
    rw [hsum_eq]
    have hW₀_eq : W₀_wt τ = AuxPrimeMarked.numer P s τ + AuxPrimeMarked.denom P s := by
      have hfalse : ramBlock P s τ = false := (unramWordMarkEquiv P s y).property
      simp [W₀_wt, hfalse]
    rw [hW₀_eq]
    rcases auxFullTorus_unram_orbit_dichotomy P s y d hd2 (hMp_place τ d hc_ne) hchar with rfl | hge2
    · left; refine ⟨rfl, ?_⟩
      rw [Finset.sum_eq_single (unramWordMarkEquiv P s ((unramWord P s).predMark y)).val
        (fun σ _ hne' ↦ by simp [Finsupp.single_eq_of_ne hne']) (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      exact aux_unram_numer_pred_balance P s y
    · right; have := hge2; dsimp only [τ]; omega
  have hMp_bar_all (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hne : coeff d ((Mp τ).map res) ≠ 0) :
      W₀_wt τ ≤ ∑ σ : P.Φ s, d σ * a_wt σ := by
    by_cases hr : ramBlock P s τ = true
    · have h1 := (hMp_bar_ram_deg ⟨τ, hr⟩ d hne).1
      have hsum_deg : ∑ σ : P.Φ s, d σ * a_wt σ = d.degree := by
        rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ d.support)
          (fun σ _ hnot ↦ Finsupp.notMem_support_iff.1 hnot)]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases hσ : d σ = 0
        · simp [hσ]
        · have hc_ne : coeff d (Mp τ) ≠ 0 := fun h0 ↦ hne (by rw [coeff_map, h0, map_zero])
          have hpl := hMp_place τ d hc_ne σ (Finsupp.mem_support_iff.2 hσ)
          have hram_τ : ‖ιₚ (Φ τ (P.rE s))‖ < 1 := by simpa [ramBlock] using hr
          have hram_σ : ramBlock P s σ = true := by
            have hσ' : ‖ιₚ (Φ σ (P.rE s))‖ < 1 := by
              rw [← rEInt_mem_placeOfEmb_iff, hpl]; exact (rEInt_mem_placeOfEmb_iff P s (Φ τ)).2 hram_τ
            simp [ramBlock, hσ']
          simp [a_wt, hram_σ]
      rw [hsum_deg]; simp only [W₀_wt, hr, ↓reduceIte]; exact h1
    · have hfalse : ramBlock P s τ = false := Bool.eq_false_iff.2 hr
      let y := (unramWordMarkEquiv P s).symm ⟨τ, hfalse⟩
      have hτ_eq : (unramWordMarkEquiv P s y).val = τ := congrArg Subtype.val ((unramWordMarkEquiv P s).apply_symm_apply _)
      rw [← hτ_eq] at hne ⊢
      rcases hMp_bar_unram y d hne with ⟨-, heq⟩ | hge
      · exact heq.ge
      · exact (Nat.le_add_right _ _).trans hge
  -- Step 3: Simultaneous finrank squeeze!
  refine ⟨fun r₀ ↦ ?_, fun y₀ ↦ ?_⟩
  · by_contra hne1
    have hres0 : res (coeff (P.d • Finsupp.single ((ramBlockPermG P s).symm r₀).val 1) (M_π r₀.val)) = 0 :=
      (hres_ker _).2 (lt_of_le_of_ne (coeff _ (M_π r₀.val)).property hne1)
    let W_strict (τ : P.Φ s) : ℕ := if τ = r₀.val then P.d * (2 * P.d - 1) else W₀_wt τ
    have hW_pos (τ : P.Φ s) : 0 < W_strict τ := by
      dsimp only [W_strict]; split_ifs
      · have := three_le_d P; exact Nat.mul_pos P.d_prime.pos (by omega)
      · exact hW₀_pos τ
    have hW_ord (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hne : coeff d ((Mp τ).map res) ≠ 0) :
        W_strict τ ≤ ∑ σ : P.Φ s, d σ * a_wt σ := by
      dsimp only [W_strict]; split_ifs with hτ
      · subst hτ
        have h1 := (hMp_bar_ram_deg r₀ d hne).2 hres0
        have hsum_deg : ∑ σ : P.Φ s, d σ * a_wt σ = d.degree := by
          rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ d.support)
            (fun σ _ hnot ↦ Finsupp.notMem_support_iff.1 hnot)]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          by_cases hσ : d σ = 0
          · simp [hσ]
          · have hc_ne : coeff d (Mp r₀.val) ≠ 0 := fun h0 ↦ hne (by rw [coeff_map, h0, map_zero])
            have hpl := hMp_place r₀.val d hc_ne σ (Finsupp.mem_support_iff.2 hσ)
            have hram_r : ‖ιₚ (Φ r₀.val (P.rE s))‖ < 1 := by have := r₀.property; simpa [ramBlock] using this
            have hram_σ : ramBlock P s σ = true := by
              have hσ' : ‖ιₚ (Φ σ (P.rE s))‖ < 1 := by
                rw [← rEInt_mem_placeOfEmb_iff, hpl]; exact (rEInt_mem_placeOfEmb_iff P s (Φ r₀.val)).2 hram_r
              simp [ramBlock, hσ']
            simp [a_wt, hram_σ]
        rwa [hsum_deg]
      · exact hMp_bar_all τ d hne
    have hbound := prod_le_prod_mul_finrank_of_weightedOrder a_wt W_strict ha_pos hW_pos
      (fun τ ↦ (Mp τ).map res) hW_ord
    have hle_W₀ : ∏ τ : P.Φ s, W_strict τ ≤ ∏ τ : P.Φ s, W₀_wt τ :=
      hbound.trans ((Nat.mul_le_mul_left _ hfin_le).trans (by rw [mul_comm, hprod_W₀]))
    have hlt_W₀ : ∏ τ : P.Φ s, W₀_wt τ < ∏ τ : P.Φ s, W_strict τ := by
      rw [← Finset.mul_prod_erase Finset.univ W₀_wt (Finset.mem_univ r₀.val),
        ← Finset.mul_prod_erase Finset.univ W_strict (Finset.mem_univ r₀.val)]
      have herase : ∏ τ ∈ Finset.univ.erase r₀.val, W_strict τ = ∏ τ ∈ Finset.univ.erase r₀.val, W₀_wt τ :=
        Finset.prod_congr rfl fun τ hτ ↦ by dsimp only [W_strict]; rw [ite_eq_right (Finset.mem_erase.1 hτ).1]
      rw [herase]
      refine Nat.mul_lt_mul_of_pos_right ?_ (Finset.prod_pos fun τ _ ↦ hW₀_pos τ)
      dsimp only [W_strict]; rw [ite_eq_left rfl]; simp only [W₀_wt, r₀.property, ↓reduceIte, sq]
      have := three_le_d P
      exact Nat.mul_lt_mul_of_pos_left (by omega) P.d_prime.pos
    exact not_lt_of_ge hle_W₀ hlt_W₀
  · by_contra hne1
    set τ₀ := (unramWordMarkEquiv P s y₀).val
    have hres0 : res (coeff (P.d ^ (unramWord P s).predExp y₀ •
        Finsupp.single (unramWordMarkEquiv P s ((unramWord P s).predMark y₀)).val 1) (Mp τ₀)) = 0 :=
      (hres_ker _).2 (lt_of_le_of_ne (coeff _ (Mp τ₀)).property hne1)
    let W_strict (τ : P.Φ s) : ℕ := if τ = τ₀ then W₀_wt τ₀ + AuxPrimeMarked.denom P s else W₀_wt τ
    have hW_pos (τ : P.Φ s) : 0 < W_strict τ := by
      dsimp only [W_strict]; split_ifs
      · exact Nat.add_pos_left (hW₀_pos τ₀) _
      · exact hW₀_pos τ
    have hW_ord (τ : P.Φ s) (d : P.Φ s →₀ ℕ) (hne : coeff d ((Mp τ).map res) ≠ 0) :
        W_strict τ ≤ ∑ σ : P.Φ s, d σ * a_wt σ := by
      dsimp only [W_strict]; split_ifs with hτ
      · subst hτ
        rcases hMp_bar_unram y₀ d hne with ⟨rfl, -⟩ | hge
        · exfalso; apply hne; rw [coeff_map]; exact hres0
        · exact hge
      · exact hMp_bar_all τ d hne
    have hbound := prod_le_prod_mul_finrank_of_weightedOrder a_wt W_strict ha_pos hW_pos
      (fun τ ↦ (Mp τ).map res) hW_ord
    have hle_W₀ : ∏ τ : P.Φ s, W_strict τ ≤ ∏ τ : P.Φ s, W₀_wt τ :=
      hbound.trans ((Nat.mul_le_mul_left _ hfin_le).trans (by rw [mul_comm, hprod_W₀]))
    have hlt_W₀ : ∏ τ : P.Φ s, W₀_wt τ < ∏ τ : P.Φ s, W_strict τ := by
      rw [← Finset.mul_prod_erase Finset.univ W₀_wt (Finset.mem_univ τ₀),
        ← Finset.mul_prod_erase Finset.univ W_strict (Finset.mem_univ τ₀)]
      have herase : ∏ τ ∈ Finset.univ.erase τ₀, W_strict τ = ∏ τ ∈ Finset.univ.erase τ₀, W₀_wt τ :=
        Finset.prod_congr rfl fun τ hτ ↦ by dsimp only [W_strict]; rw [ite_eq_right (Finset.mem_erase.1 hτ).1]
      rw [herase]
      refine Nat.mul_lt_mul_of_pos_right ?_ (Finset.prod_pos fun τ _ ↦ hW₀_pos τ)
      dsimp only [W_strict]; rw [ite_eq_left rfl]; exact Nat.lt_add_of_pos_right hden_pos
    exact not_lt_of_ge hle_W₀ hlt_W₀

end AuxFullTorusAndChart

end ERH.AuxPrimeDieudonne
