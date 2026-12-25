import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3

/-!
# KummerPrimes

Given an odd prime `l`, a finite set `S₀` of odd primes, and a lower bound `N`,
produces a prime `p > N` such that:
- `HMod.hMod p l = 1`,
- every `q ∈ S₀` is an `l`-th power in `ZMod p`, and
- `2` is NOT an `l`-th power in `ZMod p`.
-/

namespace PrimeResidueSupply

open Filter NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith Prime.PIT Local
open scoped Classical Topology

noncomputable section

/-! ## Section 1: Irreducibility of `X^l - 2` over `L = ℚ(ζ_l, {q^{1/l}})` -/

private lemma inertia_le_localGal_kummer {l : ℕ} (hl_not2 : ¬ (2 ∣ l))
    (L : IntermediateField ℚ ℂ) [NumberField L]
    (T : Finset ℂ) (hT : ∀ x ∈ T, ∃ m : ℕ, Odd m ∧ x ^ l = (m : ℂ))
    (hL_eq : L = IntermediateField.adjoin ℚ (T : Set ℂ))
    (ι : OAI.NumberTheory.Transcendence.qbar →+* Qpbar 2) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    inertia 2 ≤ localGal L ι := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hL_le_qbar : L ≤ OAI.NumberTheory.Transcendence.qbar := fun y hy =>
    (Algebra.IsIntegral.isIntegral (R := ℚ) (⟨y, hy⟩ : L)).map L.val
  let embL : L →+* Qpbar 2 := ι.comp (IntermediateField.inclusion hL_le_qbar).toRingHom
  intro g hg
  rw [mem_localGal]
  let F : IntermediateField ℚ ℂ :=
    { toSubalgebra :=
        ⟨⟨⟨⟨{z : ℂ | ∃ hz : z ∈ L, g (embL ⟨z, hz⟩) = embL ⟨z, hz⟩},
          fun {a b} ⟨ha, hga⟩ ⟨hb, hgb⟩ => ⟨L.mul_mem ha hb, by
            have : (⟨a * b, L.mul_mem ha hb⟩ : L) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
            rw [this, map_mul, map_mul, hga, hgb]⟩⟩,
          ⟨L.one_mem, by
            have : (⟨1, L.one_mem⟩ : L) = 1 := rfl
            rw [this, map_one, map_one]⟩⟩,
          fun {a b} ⟨ha, hga⟩ ⟨hb, hgb⟩ =>
            ⟨L.add_mem ha hb, by
              have : (⟨a + b, L.add_mem ha hb⟩ : L) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
              rw [this, map_add, map_add, hga, hgb]⟩,
          ⟨L.zero_mem, by
            have : (⟨0, L.zero_mem⟩ : L) = 0 := rfl
            rw [this, map_zero, map_zero]⟩⟩,
          fun r => ⟨L.algebraMap_mem r, by
            have : (⟨algebraMap ℚ ℂ r, L.algebraMap_mem r⟩ : L) = algebraMap ℚ L r := rfl
            rw [this, show embL (algebraMap ℚ L r) = (r : Qpbar 2) from map_ratCast embL r,
              map_ratCast]⟩⟩
      inv_mem' := fun {a} ⟨ha, hga⟩ => ⟨L.inv_mem ha, by
        have : (⟨a⁻¹, L.inv_mem ha⟩ : L) = (⟨a, ha⟩)⁻¹ := rfl
        rw [this, map_inv₀, map_inv₀, hga]⟩ }
  have hL_le_F : L ≤ F := by
    rw [hL_eq, IntermediateField.adjoin_le_iff]
    intro z hz
    have hzL : z ∈ L := by rw [hL_eq]; exact IntermediateField.subset_adjoin ℚ (T : Set ℂ) hz
    refine ⟨hzL, ?_⟩
    obtain ⟨m, hm_odd, hzm⟩ := hT z hz
    have hm_pow : (embL ⟨z, hzL⟩) ^ l = (m : Qpbar 2) := by
      rw [← map_pow]
      have heq : (⟨z, hzL⟩ : L) ^ l = (m : L) := Subtype.ext (by change z ^ l = (m : ℂ); exact hzm)
      rw [heq, map_natCast]
    have hm_norm : ‖(m : Qpbar 2)‖ = 1 := by
      have hm_not2 : ¬ (2 ∣ m) := by obtain ⟨k, rfl⟩ := hm_odd; omega
      have hm_ne : m ≠ 0 := by obtain ⟨k, rfl⟩ := hm_odd; omega
      have h1 : (m : Qpbar 2) = algebraMap ℚ_[2] (Qpbar 2) (m : ℚ_[2]) := by simp
      rw [h1, norm_algebraMap, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hm_ne),
        Padic.valuation_natCast, padicValNat.eq_zero_of_not_dvd hm_not2]
      simp
    exact OAI.NumberTheory.Transcendence.Arith.CFT.Kummer.inertia_fix_of_unit hl_not2 hg
      (by rw [hm_pow]; exact hm_norm) (by rw [hm_pow, map_natCast])
  intro y
  apply ι.injective
  change ι ((resQ ι g) y) = ι y
  rw [resQ_apply]
  exact (hL_le_F y.2).2

private lemma not_exists_pow_eq_two_in_kummer_base {l : ℕ} (hl : l.Prime) (hl_odd : Odd l)
    (L : IntermediateField ℚ ℂ) [NumberField L]
    (hgen : ∃ T : Finset ℂ, (∀ x ∈ T, ∃ m : ℕ, Odd m ∧ x ^ l = (m : ℂ)) ∧
      L = IntermediateField.adjoin ℚ (T : Set ℂ)) :
    ∀ x : L, x ^ l ≠ (2 : L) := by
  intro x hx
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hl_not2 : ¬ (2 ∣ l) := by obtain ⟨k, hk⟩ := hl_odd; omega
  obtain ⟨T, hT, hL_eq⟩ := hgen
  let ι : OAI.NumberTheory.Transcendence.qbar →+* Qpbar 2 := Classical.arbitrary _
  have hinertia_le : inertia 2 ≤ localGal L ι := inertia_le_localGal_kummer hl_not2 L T hT hL_eq ι
  have hL_ram : (finPlace L ι).e = 1 := (inertia_le_localGal_iff (p := 2) L ι).mp hinertia_le
  have hres2 : ((finPlace L ι).resPrime : ℕ) = 2 := resPrime_finPlace L ι
  have hval2 : HeightOneSpectrum.valuation L (finPlace L ι) (2 : L) = WithZero.exp (-1 : ℤ) := by
    have hval := (finPlace L ι).valuation_resPrime
    rw [hres2, hL_ram] at hval
    simpa using hval
  have hx_ne : x ≠ 0 := fun h0 => by rw [h0, zero_pow hl.ne_zero] at hx; norm_num at hx
  have hvx_ne : HeightOneSpectrum.valuation L (finPlace L ι) x ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact hx_ne
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hvx_ne
  have hpow_val : HeightOneSpectrum.valuation L (finPlace L ι) (2 : L) =
      WithZero.exp ((l : ℤ) * Multiplicative.toAdd k) := by
    rw [← hx, map_pow, ← hk]
    change (WithZero.exp (Multiplicative.toAdd k)) ^ l = _
    rw [← WithZero.exp_nsmul, nsmul_eq_mul]
  rw [hval2] at hpow_val
  have heq : (-1 : ℤ) = (l : ℤ) * Multiplicative.toAdd k := WithZero.exp_injective hpow_val
  have hl_dvd : (l : ℤ) ∣ (-1 : ℤ) := ⟨Multiplicative.toAdd k, heq⟩
  have hl_dvd1 : (l : ℤ) ∣ (1 : ℤ) := by simpa using dvd_neg.mpr hl_dvd
  have hle : (l : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hl_dvd1
  have := hl.two_le
  omega

private lemma eval_zero_prod_X_sub_C (s : Multiset ℂ) :
    (s.map fun r => Polynomial.X - Polynomial.C r).prod.eval 0 = (-1 : ℂ) ^ s.card * s.prod := by
  refine Multiset.induction_on s (by simp) fun a t ih => ?_
  simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, zero_sub, Multiset.card_cons, ih, pow_succ]
  ring

private lemma irreducible_X_pow_sub_two {l : ℕ} (hl : l.Prime)
    {L : Type} [Field L] (ι : L →+* ℂ) (hno : ∀ x : L, x ^ l ≠ (2 : L)) :
    Irreducible (Polynomial.X ^ l - Polynomial.C (2 : L)) := by
  set f : Polynomial L := Polynomial.X ^ l - Polynomial.C (2 : L)
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C (2 : L) hl.ne_zero
  have hf_deg : f.natDegree = l := by simp [f]
  have hnot_unit : ¬ IsUnit f := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have := hl.two_le; omega
  refine ⟨hnot_unit, fun p q hpq => ?_⟩
  by_contra hneither
  push Not at hneither
  have hp_ne : p ≠ 0 := fun h0 => by rw [h0, zero_mul] at hpq; exact hf_monic.ne_zero hpq
  have hq_ne : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpq; exact hf_monic.ne_zero hpq
  have hp_deg : 0 < p.natDegree := by
    by_contra h0
    have hp0 : p.natDegree = 0 := by omega
    apply hneither.1
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hp_ne, hp0]; rfl
  have hq_deg : 0 < q.natDegree := by
    by_contra h0
    have hq0 : q.natDegree = 0 := by omega
    apply hneither.2
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hq_ne, hq0]; rfl
  have hsum : p.natDegree + q.natDegree = l := by
    rw [← Polynomial.natDegree_mul hp_ne hq_ne, ← hpq, hf_deg]
  have hd_lt : p.natDegree < l := by omega
  let p₀ : Polynomial L := Polynomial.C p.leadingCoeff⁻¹ * p
  have hp₀_monic : p₀.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp_ne))
  have hp₀_deg : p₀.natDegree = p.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne))]
  have hp₀_dvd : p₀ ∣ f := ⟨Polynomial.C p.leadingCoeff * q, by
    have hlc := inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
    calc f = Polynomial.C (p.leadingCoeff⁻¹ * p.leadingCoeff) * (p * q) := by
            rw [hlc, map_one, one_mul, hpq]
      _ = (Polynomial.C p.leadingCoeff⁻¹ * Polynomial.C p.leadingCoeff) * (p * q) := by rw [map_mul]
      _ = p₀ * (Polynomial.C p.leadingCoeff * q) := by dsimp only [p₀]; ring⟩
  let pC : Polynomial ℂ := p₀.map ι
  have hpC_monic : pC.Monic := hp₀_monic.map _
  have hpC_splits : pC.Splits := IsAlgClosed.splits pC
  have hpC_deg : pC.natDegree = p₀.natDegree :=
    Polynomial.natDegree_map_eq_of_injective ι.injective p₀
  have hcard : pC.roots.card = p₀.natDegree := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hpC_splits, hpC_deg]
  have hprod_roots : pC = (pC.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpC_monic
      (by rw [hcard, hpC_deg])).symm
  have hconst : pC.coeff 0 = (-1 : ℂ) ^ p₀.natDegree * pC.roots.prod := by
    have h1 := eval_zero_prod_X_sub_C pC.roots
    rw [← hprod_roots, ← Polynomial.coeff_zero_eq_eval_zero, hcard] at h1
    exact h1
  have hroots_pow : (pC.roots.prod) ^ l = (2 : ℂ) ^ p₀.natDegree := by
    have hpow_prod : ∀ s : Multiset ℂ, s.prod ^ l = (s.map fun r => r ^ l).prod := fun s =>
      Multiset.induction_on s (by simp) fun a t ih => by
        simp only [Multiset.prod_cons, Multiset.map_cons, mul_pow, ih]
    rw [hpow_prod]
    have hall : ∀ r ∈ pC.roots, r ^ l = (2 : ℂ) := by
      intro r hr
      have hrt : pC.eval r = 0 := (Polynomial.mem_roots hpC_monic.ne_zero).mp hr
      obtain ⟨g, hg⟩ := hp₀_dvd
      have hfc : (f.map ι).eval r = 0 := by
        rw [hg, Polynomial.map_mul, Polynomial.eval_mul, hrt, zero_mul]
      have hfm : f.map ι = Polynomial.X ^ l - Polynomial.C (2 : ℂ) := by
        dsimp only [f]
        rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_ofNat]
      rw [hfm, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hfc
      exact sub_eq_zero.mp hfc
    have hmap_eq : pC.roots.map (fun r => r ^ l) = Multiset.replicate pC.roots.card (2 : ℂ) := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp, fun x hx => ?_⟩
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact hall r hr
    rw [hmap_eq, Multiset.prod_replicate, hcard]
  let c : L := (-1 : L) ^ p₀.natDegree * p₀.coeff 0
  have hc_pow : c ^ l = (2 : L) ^ p₀.natDegree := by
    apply ι.injective
    have hmap_c : ι c = pC.roots.prod := by
      simp only [c, map_mul, map_pow, map_neg, map_one]
      have h0 : ι (p₀.coeff 0) = pC.coeff 0 := (Polynomial.coeff_map _ 0).symm
      rw [h0, hconst, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [map_pow, hmap_c, hroots_pow, map_pow, map_ofNat]
  have hcop : Nat.Coprime p₀.natDegree l := by
    rw [Nat.coprime_comm]
    exact hl.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hbez := Nat.gcd_eq_gcd_ab p₀.natDegree l
  rw [hcop.gcd_eq_one] at hbez
  let u := Nat.gcdA p₀.natDegree l
  let v := Nat.gcdB p₀.natDegree l
  let y : L := c ^ u * (2 : L) ^ v
  apply hno y
  dsimp only [y]
  have h2u : ((2 : L) ^ p₀.natDegree) ^ u = (2 : L) ^ ((p₀.natDegree : ℤ) * u) := by
    rw [← zpow_natCast (2 : L) p₀.natDegree, ← zpow_mul]
  have h2v : ((2 : L) ^ v) ^ l = (2 : L) ^ (v * (l : ℤ)) := by
    rw [← zpow_natCast ((2 : L) ^ v) l, ← zpow_mul]
  have h2_ne : (2 : L) ≠ 0 := fun h0 => by
    have h1 := congrArg ι h0
    rw [map_ofNat, map_zero] at h1
    norm_num at h1
  rw [mul_pow, ← zpow_natCast (c ^ u) l, ← zpow_mul, mul_comm u (l : ℤ), zpow_mul,
    zpow_natCast, hc_pow, h2u, h2v, ← zpow_add₀ h2_ne]
  have hexp : (p₀.natDegree : ℤ) * u + v * (l : ℤ) = 1 := by
    change (p₀.natDegree : ℤ) * Nat.gcdA p₀.natDegree l + Nat.gcdB p₀.natDegree l * (l : ℤ) = 1
    have h1 : ((1 : ℕ) : ℤ) = (p₀.natDegree : ℤ) * Nat.gcdA p₀.natDegree l + (l : ℤ) * Nat.gcdB p₀.natDegree l := hbez
    push_cast at h1
    linarith
  rw [hexp, zpow_one]

/-! ## Section 2: Residue Field & Conductor Helpers -/

private lemma residue_equiv_zmod {K : Type} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] {v : FinPlace K}
    (hv_res : v.resPrime.val = p) (hv_f : v.f = 1) :
    Nonempty (ZMod p ≃+* (𝓞 K ⧸ v.asIdeal)) := by
  have hcard_q : Nat.card (𝓞 K ⧸ v.asIdeal) = p := by
    change Submodule.cardQuot v.asIdeal = p
    rw [← Ideal.absNorm_apply, v.absNorm_eq, hv_res, hv_f, pow_one]
  letI : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  haveI : CharP (𝓞 K ⧸ v.asIdeal) p := by
    have hp_mem : (p : 𝓞 K) ∈ v.asIdeal := by
      have h1 : ((p : ℤ) : 𝓞 K) ∈ v.asIdeal := by
        have hu : v.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by rw [v.under_int, hv_res]
        have hmem : (p : ℤ) ∈ v.asIdeal.under ℤ := by rw [hu]; exact Ideal.subset_span (Set.mem_singleton _)
        simpa [Ideal.mem_comap] using hmem
      simpa using h1
    have hp_zero : (p : 𝓞 K ⧸ v.asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk v.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
      exact hp_mem
    have hdvd : ringChar (𝓞 K ⧸ v.asIdeal) ∣ p := ringChar.dvd hp_zero
    have hne1 : ringChar (𝓞 K ⧸ v.asIdeal) ≠ 1 := by
      intro h1
      have h01 : ((1 : ℕ) : 𝓞 K ⧸ v.asIdeal) = 0 :=
        (ringChar.spec (𝓞 K ⧸ v.asIdeal) 1).mpr (by rw [h1])
      rw [Nat.cast_one] at h01
      exact one_ne_zero h01
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq
    · exact absurd h1 hne1
    · rw [← heq]; exact ringChar.charP (𝓞 K ⧸ v.asIdeal)
  let φ : ZMod p →+* (𝓞 K ⧸ v.asIdeal) := ZMod.castHom (dvd_refl p) (𝓞 K ⧸ v.asIdeal)
  have hinj : Function.Injective φ := φ.injective
  have hfin : Finite (𝓞 K ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (hcard_q ▸ hp.ne_zero)
  letI : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hinj, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard_q]⟩
  exact ⟨RingEquiv.ofBijective φ hbij⟩

private lemma exists_adjoin_conductor {L E : Type} [Field L] [Field E]
    [NumberField L] [NumberField E] [Algebra L E]
    {αE : E} (hE_eq_adjoin : IntermediateField.adjoin L ({αE} : Set E) = ⊤)
    (hαE_int : IsIntegral ℤ αE) :
    ∃ D : ℕ, 0 < D ∧ ∀ y : 𝓞 E,
      (D : 𝓞 E) * y ∈ Algebra.adjoin (𝓞 L) ({(⟨αE, hαE_int⟩ : 𝓞 E)} : Set (𝓞 E)) := by
  let αO : 𝓞 E := ⟨αE, hαE_int⟩
  have hspan : ∀ y : E, ∃ d : ℕ, 0 < d ∧ ∃ z ∈ Algebra.adjoin (𝓞 L) ({αO} : Set (𝓞 E)),
      (z : E) = (d : E) * y := by
    intro y
    have hy : y ∈ Algebra.adjoin L ({αE} : Set E) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic αE)]
      change y ∈ IntermediateField.adjoin L ({αE} : Set E)
      rw [hE_eq_adjoin]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨g, rfl⟩ := hy
    have hclear : ∀ i : Fin (g.natDegree + 1), ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : L) * g.coeff i) := by
      intro i
      let x : L := g.coeff i
      have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
      let p : Polynomial ℚ := minpoly ℚ x
      have hp_monic : p.Monic := minpoly.monic hx
      let k := p.natDegree
      let d : ℕ := ∏ j : Fin k, (p.coeff j.val).den
      have hd_pos : 0 < d := Finset.prod_pos fun j _ => (p.coeff j.val).pos
      refine ⟨d, hd_pos, ?_⟩
      let q : Polynomial ℤ := Polynomial.X ^ k +
        ∑ j : Fin k, Polynomial.C ((((d : ℚ) ^ (k - j.val) * p.coeff j.val).num)) * Polynomial.X ^ j.val
      refine ⟨q, ?_, ?_⟩
      · have hdeg_sum : (∑ j : Fin k, Polynomial.C (((d : ℚ) ^ (k - j.val) * p.coeff j.val).num) *
            Polynomial.X ^ j.val).degree < (Polynomial.X ^ k : Polynomial ℤ).degree := by
          rw [Polynomial.degree_X_pow]
          refine (Polynomial.degree_sum_le _ _).trans_lt ?_
          refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j _ => ?_
          calc (Polynomial.C (((d : ℚ) ^ (k - j.val) * p.coeff j.val).num) * Polynomial.X ^ j.val).degree
              ≤ (Polynomial.C (((d : ℚ) ^ (k - j.val) * p.coeff j.val).num)).degree + (Polynomial.X ^ j.val).degree :=
                Polynomial.degree_mul_le _ _
            _ ≤ 0 + (j.val : WithBot ℕ) := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
            _ < (k : WithBot ℕ) := by rw [zero_add]; exact WithBot.coe_lt_coe.mpr j.2
        exact (Polynomial.monic_X_pow k).add_of_left hdeg_sum
      · have hrat_int : ∀ j : Fin k, (((((d : ℚ) ^ (k - j.val) * p.coeff j.val).num) : ℤ) : ℚ) =
            (d : ℚ) ^ (k - j.val) * p.coeff j.val := by
          intro j
          have hdvd : (p.coeff j.val).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
          obtain ⟨c, hc⟩ := hdvd
          have hpow : 1 ≤ k - j.val := by omega
          have heq : (d : ℚ) ^ (k - j.val) * p.coeff j.val =
              (((d : ℤ) ^ (k - j.val - 1) * (c : ℤ) * (p.coeff j.val).num : ℤ) : ℚ) := by
            have h1 : (d : ℚ) ^ (k - j.val) = (d : ℚ) ^ (k - j.val - 1) * (d : ℚ) := by
              conv_rhs => rw [← pow_succ, Nat.sub_add_cancel hpow]
            have hden : ((p.coeff j.val).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff j.val).den_nz
            have h2 : (d : ℚ) * p.coeff j.val = (c : ℚ) * ((p.coeff j.val).num : ℚ) := by
              have hnum : (((p.coeff j.val).num : ℚ) / ((p.coeff j.val).den : ℚ)) = p.coeff j.val :=
                Rat.num_div_den (p.coeff j.val)
              rw [hc, Nat.cast_mul]
              conv_lhs => rhs; rw [← hnum]
              field_simp [hden]
            rw [h1, mul_assoc, h2]
            push_cast
            ring
          rw [heq, Rat.num_intCast]
        have heval_q : Polynomial.aeval ((d : L) * x) q = (d : L) ^ k * Polynomial.aeval x p := by
          simp only [q, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
          rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
          have hlead : p.coeff k = 1 := hp_monic.coeff_natDegree
          change ((d : L) * x) ^ k + _ = (d : L) ^ k * ((∑ i ∈ Finset.range k, p.coeff i • x ^ i) + p.coeff k • x ^ k)
          rw [hlead, one_smul, mul_add, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
          rw [add_comm (((d : L) * x) ^ k)]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            have hc : ((↑((d : ℚ) ^ (k - j.val) * p.coeff j.val).num : ℤ) : L) =
                (d : L) ^ (k - j.val) * algebraMap ℚ L (p.coeff j.val) := by
              have h1 := congrArg (algebraMap ℚ L) (hrat_int j)
              simpa [map_mul, map_pow] using h1
            change ((↑((d : ℚ) ^ (k - j.val) * p.coeff j.val).num : ℤ) : L) * ((d : L) * x) ^ j.val =
              (d : L) ^ k * (p.coeff j.val • x ^ j.val)
            rw [hc, mul_pow, Algebra.smul_def]
            have hpow : (d : L) ^ (k - j.val) * (d : L) ^ j.val = (d : L) ^ k := by
              rw [← pow_add, Nat.sub_add_cancel j.2.le]
            linear_combination algebraMap ℚ L (p.coeff j.val) * x ^ j.val * hpow
          · rw [mul_pow]
        change Polynomial.aeval ((d : L) * x) q = 0
        rw [heval_q, minpoly.aeval ℚ x, mul_zero]
    choose ds hds_pos hds_int using hclear
    let d : ℕ := ∏ i : Fin (g.natDegree + 1), ds i
    have hd_pos : 0 < d := Finset.prod_pos fun i _ => hds_pos i
    have hterm : ∀ i : Fin (g.natDegree + 1), ∃ z ∈ Algebra.adjoin (𝓞 L) ({αO} : Set (𝓞 E)),
        (z : E) = (d : E) * (algebraMap L E (g.coeff i) * αE ^ i.val) := by
      intro fi
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem ds (Finset.mem_univ fi)
      have hint_c : IsIntegral ℤ ((d : L) * g.coeff fi) := by
        change IsIntegral ℤ (((∏ i : Fin (g.natDegree + 1), ds i : ℕ) : L) * g.coeff fi)
        rw [hk, Nat.cast_mul, mul_comm (ds fi : L), mul_assoc]
        exact (isIntegral_natCast k).mul (hds_int fi)
      let cO : 𝓞 L := ⟨(d : L) * g.coeff fi, hint_c⟩
      refine ⟨algebraMap (𝓞 L) (𝓞 E) cO * αO ^ fi.val,
        Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ cO)
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton αO)) fi.val), ?_⟩
      change algebraMap L E ((d : L) * g.coeff fi) * αE ^ fi.val =
        (d : E) * (algebraMap L E (g.coeff fi) * αE ^ fi.val)
      rw [map_mul, map_natCast, mul_assoc]
    choose zs hzs_mem hzs_eq using hterm
    refine ⟨d, hd_pos, ∑ i : Fin (g.natDegree + 1), zs i, Subalgebra.sum_mem _ fun i _ => hzs_mem i, ?_⟩
    change ((∑ i : Fin (g.natDegree + 1), zs i : 𝓞 E) : E) = (d : E) * Polynomial.aeval αE g
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    exact hzs_eq i
  obtain ⟨S_gen, hS_gen⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 E)
  have hfor : ∀ y ∈ S_gen, ∃ d : ℕ, 0 < d ∧ (d : 𝓞 E) * y ∈ Algebra.adjoin (𝓞 L) ({αO} : Set (𝓞 E)) := by
    intro y _
    obtain ⟨d, hd, z, hz, hzeq⟩ := hspan (y : E)
    have hzy : z = (d : 𝓞 E) * y := Subtype.ext (by change (z : E) = (d : E) * (y : E); exact hzeq)
    exact ⟨d, hd, hzy ▸ hz⟩
  choose ds hds_pos hds_mem using fun y : S_gen => hfor y.1 y.2
  let D : ℕ := ∏ y : S_gen, ds y
  refine ⟨D, Finset.prod_pos fun y _ => hds_pos y, fun y => ?_⟩
  have hy_mem : y ∈ Submodule.span ℤ (S_gen : Set (𝓞 E)) := by rw [hS_gen]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_mem
  · intro x hx
    let sx : S_gen := ⟨x, hx⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem ds (Finset.mem_univ sx)
    change ((∏ y : S_gen, ds y : ℕ) : 𝓞 E) * x ∈ Algebra.adjoin (𝓞 L) ({αO} : Set (𝓞 E))
    rw [hk, Nat.cast_mul, mul_comm (ds sx : 𝓞 E), mul_assoc]
    exact Subalgebra.mul_mem _ (by simpa using Subalgebra.algebraMap_mem _ (k : 𝓞 L)) (hds_mem sx)
  · simp [zero_mem]
  · intro x z _ _ hx hz; rw [mul_add]; exact add_mem hx hz
  · intro r x _ hx
    rw [mul_smul_comm]
    have : r • ((D : 𝓞 E) * x) = algebraMap (𝓞 L) (𝓞 E) (r : 𝓞 L) * ((D : 𝓞 E) * x) := by
      simp [Algebra.smul_def]
    rw [this]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hx

private lemma kummer_fiber_card_ge {L E : Type} [Field L] [Field E]
    [NumberField L] [NumberField E] [Algebra L E]
    {l D : ℕ} (hl : l.Prime) (hD_pos : 0 < D)
    (hfinrank : Module.finrank L E = l)
    {ζO : 𝓞 L} (hζO_pow : ζO ^ l = 1) (hζO_sum : ∑ k ∈ Finset.range l, ζO ^ k = 0)
    {αO : 𝓞 E} (hαO_pow : αO ^ l = 2)
    (hD_mem : ∀ y : 𝓞 E, (D : 𝓞 E) * y ∈ Algebra.adjoin (𝓞 L) ({αO} : Set (𝓞 E)))
    {p : Nat.Primes} (hp2lD : 2 * l * D < p.val)
    (hp_not_ram : ∀ w ∈ pPlaces E p.val, w.e = 1)
    (h2_pow : ∃ x : ZMod p.val, x ^ l = 2) :
    (l : ℝ) * ((ones L p).card : ℝ) ≤ ((ones E p).card : ℝ) := by
  have hp_prime : p.val.Prime := p.property
  haveI : Fact p.val.Prime := ⟨hp_prime⟩
  have hp_gt_l : l < p.val := by nlinarith [hl.two_le]
  have hp_gt_D : D < p.val := by nlinarith [hl.two_le]
  have hfiber : ∀ v ∈ ones L p,
      ∃ Fs : Finset (FinPlace E), Fs ⊆ ones E p ∧ Fs.card = l ∧
        ∀ w ∈ Fs, w.asIdeal.under (𝓞 L) = v.asIdeal := by
    intro v hv
    have hv_res : v.resPrime.val = p.val := mem_pPlaces.mp (Finset.mem_filter.mp hv).1
    have hv_f : v.f = 1 := (Finset.mem_filter.mp hv).2
    obtain ⟨ev⟩ := residue_equiv_zmod hp_prime hv_res hv_f
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    have hsum_ef := Ideal.sum_ramification_inertia (𝓞 E) L E (p := v.asIdeal) v.ne_bot
    rw [hfinrank] at hsum_ef
    let Pset := IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 E)
    have hP_props : ∀ P ∈ Pset,
        Ideal.ramificationIdx' v.asIdeal P = 1 ∧ Ideal.inertiaDeg' v.asIdeal P = 1 ∧
        ∃ w : FinPlace E, w.asIdeal = P ∧ w ∈ ones E p := by
      intro P hP
      have hP_mem := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 E)).mp hP
      have hP_prime : P.IsPrime := hP_mem.1
      have hP_over : P.LiesOver v.asIdeal := hP_mem.2
      have hP_ne : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P
      let w : FinPlace E := ⟨P, hP_prime, hP_ne⟩
      have hw_overZ : P.LiesOver (Ideal.span {(p.val : ℤ)}) := by
        have hv_overZ : v.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) :=
          ⟨by rw [FinPlace.under_int, hv_res]⟩
        exact Ideal.LiesOver.trans P v.asIdeal (Ideal.span {(p.val : ℤ)})
      have hw_res : w.resPrime.val = p.val := by
        have hu : P.under ℤ = Ideal.span {(p.val : ℤ)} := hw_overZ.1.symm
        have h1 : w.asIdeal.under ℤ = Ideal.span {(w.resPrime.val : ℤ)} := w.under_int
        have h2 : Ideal.span {(w.resPrime.val : ℤ)} = Ideal.span {(p.val : ℤ)} := h1.symm.trans hu
        have hassoc := Ideal.span_singleton_eq_span_singleton.mp h2
        obtain ⟨u, hu⟩ := hassoc
        rcases Int.units_eq_one_or u with rfl | rfl <;> (simp at hu; omega)
      have hw_p : w ∈ pPlaces E p.val := mem_pPlaces.mpr hw_res
      have hw_e1 : w.e = 1 := hp_not_ram w hw_p
      have hv_overZ : v.asIdeal.LiesOver (Ideal.span {(p.val : ℤ)}) :=
        ⟨by rw [FinPlace.under_int, hv_res]⟩
      have hram1 : Ideal.ramificationIdx' v.asIdeal P = 1 := by
        have hmul := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 L) (T := 𝓞 E) v.asIdeal P
        have hew : P.ramificationIdx ℤ = 1 := hw_e1
        have h1 : P.ramificationIdx (𝓞 L) = 1 := by
          rw [hew] at hmul
          exact Nat.eq_one_of_mul_eq_one_left hmul.symm
        have hram_eq : P.ramificationIdx (𝓞 L) = Ideal.ramificationIdx' v.asIdeal P := by
          rw [← Ideal.ramificationIdx_eq_ramificationIdx' v.asIdeal P]
          exact v.ne_bot
        exact hram_eq.symm.trans h1
      have hinert1_and_f1 : Ideal.inertiaDeg' v.asIdeal P = 1 ∧ w.f = 1 := by
        haveI : P.IsMaximal := w.isMaximal
        letI : Field (𝓞 L ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
        letI : Field (𝓞 E ⧸ P) := Ideal.Quotient.field P
        let j : (𝓞 L ⧸ v.asIdeal) →+* (𝓞 E ⧸ P) :=
          Ideal.quotientMap P (algebraMap (𝓞 L) (𝓞 E)) hP_over.1.le
        have hj_surj : Function.Surjective j := by
          have hα_in_range : Ideal.Quotient.mk P αO ∈ Set.range j := by
            obtain ⟨x₀, hx₀⟩ := h2_pow
            let ζv : ZMod p.val := ev.symm (Ideal.Quotient.mk v.asIdeal ζO)
            have hζv_pow : ζv ^ l = 1 := by
              have := congrArg (ev.symm.toRingHom.comp (Ideal.Quotient.mk v.asIdeal)) hζO_pow
              simpa [ζv] using this
            have hζv_ne1 : ζv ≠ 1 := by
              intro h1
              have hsum0 := congrArg (ev.symm.toRingHom.comp (Ideal.Quotient.mk v.asIdeal)) hζO_sum
              simp only [map_sum, map_pow, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
                RingHom.coe_coe, show ev.symm (Ideal.Quotient.mk v.asIdeal ζO) = ζv from rfl,
                h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
                map_zero] at hsum0
              have := Nat.le_of_dvd hl.pos ((ZMod.natCast_eq_zero_iff l p.val).mp hsum0)
              omega
            let u0 : 𝓞 E ⧸ P := j (ev x₀)
            have hu0_ne : u0 ≠ 0 := by
              intro h0
              have h20 : (2 : 𝓞 E ⧸ P) = 0 := by
                have h1 : u0 ^ l = (2 : 𝓞 E ⧸ P) := by
                  rw [← map_pow, ← map_pow, hx₀, map_ofNat, map_ofNat]
                rw [h0, zero_pow hl.ne_zero] at h1
                exact h1.symm
              have h20' : ((2 : ℕ) : ZMod p.val) = 0 := by
                apply (j.comp ev.toRingHom).injective
                change j (ev ((2 : ℕ) : ZMod p.val)) = j (ev 0)
                rw [map_natCast, map_natCast, map_zero, map_zero]
                exact h20
              have hp2 : 2 < p.val := by nlinarith [hl.two_le]
              have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p.val).mp h20')
              omega
            let r : 𝓞 E ⧸ P := Ideal.Quotient.mk P αO / u0
            have hr_pow : r ^ l = 1 := by
              dsimp only [r]
              rw [div_pow, ← map_pow, hαO_pow, map_ofNat]
              have hu0_pow : u0 ^ l = 2 := by
                dsimp only [u0]; rw [← map_pow, ← map_pow, hx₀, map_ofNat, map_ofNat]
              rw [hu0_pow, div_self (fun h0 => hu0_ne (eq_zero_of_pow_eq_zero (hu0_pow.trans h0)))]
            let ζE : 𝓞 E ⧸ P := j (ev ζv)
            haveI : NeZero l := ⟨hl.ne_zero⟩
            have hζE_prim : IsPrimitiveRoot ζE l := by
              rw [IsPrimitiveRoot.iff_orderOf]
              have hζE_pow : ζE ^ l = 1 := by
                dsimp only [ζE]; rw [← map_pow, ← map_pow, hζv_pow, map_one, map_one]
              have hζE_ne1 : ζE ≠ 1 := fun h1 => hζv_ne1 ((j.comp ev.toRingHom).injective (by simpa [ζE] using h1))
              rcases (Nat.dvd_prime hl).mp (orderOf_dvd_of_pow_eq_one hζE_pow) with h1 | hl'
              · exact absurd (orderOf_eq_one_iff.mp h1) hζE_ne1
              · exact hl'
            obtain ⟨k, _, hk⟩ := hζE_prim.eq_pow_of_pow_eq_one hr_pow
            refine ⟨ev (ζv ^ k * x₀), ?_⟩
            rw [map_mul, map_mul, map_pow, map_pow]
            change ζE ^ k * u0 = Ideal.Quotient.mk P αO
            rw [hk]
            exact div_mul_cancel₀ _ hu0_ne
          intro z
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
          have hD_ne0 : (D : 𝓞 E ⧸ P) ≠ 0 := by
            intro h0
            have hD0 : (D : ZMod p.val) = 0 := by
              apply (j.comp ev.toRingHom).injective
              simpa using h0
            have := Nat.le_of_dvd hD_pos ((ZMod.natCast_eq_zero_iff D p.val).mp hD0)
            omega
          have hDy_in : Ideal.Quotient.mk P ((D : 𝓞 E) * y) ∈ Set.range j := by
            have hmem := hD_mem y
            refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hmem
            · intro x hx
              rw [Set.mem_singleton_iff.mp hx]
              exact hα_in_range
            · intro r
              exact ⟨Ideal.Quotient.mk v.asIdeal r, rfl⟩
            · rintro a b _ _ ⟨ua, hua⟩ ⟨ub, hub⟩
              exact ⟨ua + ub, by rw [map_add, map_add, hua, hub]⟩
            · rintro a b _ _ ⟨ua, hua⟩ ⟨ub, hub⟩
              exact ⟨ua * ub, by rw [map_mul, map_mul, hua, hub]⟩
          obtain ⟨w0, hw0⟩ := hDy_in
          have hD_in : (D : 𝓞 E ⧸ P) ∈ Set.range j := ⟨(D : 𝓞 L ⧸ v.asIdeal), map_natCast j D⟩
          obtain ⟨d0, hd0⟩ := hD_in
          refine ⟨d0⁻¹ * w0, ?_⟩
          rw [map_mul, map_inv₀, hd0, hw0, map_mul, map_natCast, inv_mul_cancel_left₀ hD_ne0]
        refine ⟨?_, ?_⟩
        · rw [Ideal.inertiaDeg', dite_eq_left hP_over.1.symm]
          have hle1 : Module.finrank (𝓞 L ⧸ v.asIdeal) (𝓞 E ⧸ P) ≤ 1 := by
            have hspan1 : Submodule.span (𝓞 L ⧸ v.asIdeal) ({(1 : 𝓞 E ⧸ P)} : Set (𝓞 E ⧸ P)) = ⊤ := by
              apply top_unique
              intro z _
              obtain ⟨c, rfl⟩ := hj_surj z
              rw [Submodule.mem_span_singleton]
              refine ⟨c, ?_⟩
              rw [Algebra.smul_def, mul_one]
              rfl
            exact Module.finrank_le_one_iff_top_isPrincipal.mpr ⟨⟨1, hspan1.symm⟩⟩
          have hpos1 : 0 < Module.finrank (𝓞 L ⧸ v.asIdeal) (𝓞 E ⧸ P) := Module.finrank_pos
          omega
        · have hj_bij : Function.Bijective j := ⟨j.injective, hj_surj⟩
          have hcard_eq : Nat.card (𝓞 E ⧸ P) = Nat.card (𝓞 L ⧸ v.asIdeal) :=
            (Nat.card_congr (Equiv.ofBijective j hj_bij)).symm
          have hpow : p.val ^ w.f = p.val ^ 1 := by
            calc p.val ^ w.f = w.asIdeal.absNorm := by rw [w.absNorm_eq, hw_res]
              _ = Nat.card (𝓞 E ⧸ P) := Ideal.absNorm_apply P
              _ = Nat.card (𝓞 L ⧸ v.asIdeal) := hcard_eq
              _ = v.asIdeal.absNorm := (Ideal.absNorm_apply v.asIdeal).symm
              _ = p.val ^ 1 := by rw [v.absNorm_eq, hv_res, hv_f]
          exact Nat.pow_right_injective hp_prime.two_le hpow
      exact ⟨hram1, hinert1_and_f1.1, w, rfl, Finset.mem_filter.mpr ⟨hw_p, hinert1_and_f1.2⟩⟩
    have hcard_P : Pset.card = l := by
      have h1 : ∑ P ∈ Pset, Ideal.ramificationIdx' v.asIdeal P * Ideal.inertiaDeg' v.asIdeal P =
          ∑ _P ∈ Pset, 1 := Finset.sum_congr rfl fun P hP => by
        rw [(hP_props P hP).1, (hP_props P hP).2.1, mul_one]
      rw [hsum_ef, Finset.sum_const, smul_eq_mul, mul_one] at h1
      exact h1.symm
    refine ⟨Pset.attach.image (fun P => (hP_props P.1 P.2).2.2.choose), ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hw
      exact (hP_props P.1 P.2).2.2.choose_spec.2
    · rw [Finset.card_image_of_injOn, Finset.card_attach, hcard_P]
      intro P1 _ P2 _ heq
      have ha1 := (hP_props P1.1 P1.2).2.2.choose_spec.1
      have ha2 := (hP_props P2.1 P2.2).2.2.choose_spec.1
      exact Subtype.ext (ha1.symm.trans ((congrArg HeightOneSpectrum.asIdeal heq).trans ha2))
    · intro w hw
      obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hw
      rw [(hP_props P.1 P.2).2.2.choose_spec.1]
      exact ((IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot (𝓞 E)).mp P.2).2.1.symm
  choose Fs hFs_sub hFs_card hFs_under using fun v : ones L p => hfiber v.1 v.2
  have hdisj : Pairwise (fun v1 v2 : ones L p => Disjoint (Fs v1) (Fs v2)) := by
    intro v1 v2 hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    apply hne
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    rw [← hFs_under v1 w hw1, hFs_under v2 w hw2]
  have hsub_union : (Finset.univ.biUnion Fs) ⊆ ones E p := by
    intro w hw
    obtain ⟨v, _, hwv⟩ := Finset.mem_biUnion.mp hw
    exact hFs_sub v hwv
  have hcard_nat : l * (ones L p).card ≤ (ones E p).card := by
    calc l * (ones L p).card
        = ∑ _v : ones L p, l := by simp [mul_comm]
      _ = ∑ v : ones L p, (Fs v).card := Finset.sum_congr rfl fun v _ => (hFs_card v).symm
      _ = (Finset.univ.biUnion Fs).card := (Finset.card_biUnion (fun a _ b _ h => hdisj h)).symm
      _ ≤ (ones E p).card := Finset.card_le_card hsub_union
  exact_mod_cast hcard_nat

/-! ## Section 3: Main Existence Theorem `exists_kummer_prime` -/

private lemma adjoin_insert_eq_top (T : Set ℂ) (α : ℂ)
    (L E : IntermediateField ℚ ℂ)
    (hL : L = IntermediateField.adjoin ℚ T)
    (hE : E = IntermediateField.adjoin ℚ (insert α T))
    (hLE : L ≤ E) [Algebra L E] (hAlg : algebraMap L E = IntermediateField.inclusion hLE)
    (αE : E) (hαE : (αE : ℂ) = α) :
    IntermediateField.adjoin L ({αE} : Set E) = ⊤ := by
  let K₁ : IntermediateField ℚ ℂ :=
    (IntermediateField.adjoin L ({αE} : Set E)).restrictScalars ℚ |>.map E.val
  have hE_le : E ≤ K₁ := by
    rw [hE, IntermediateField.adjoin_le_iff]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hzT
    · exact ⟨αE, IntermediateField.subset_adjoin L _ (Set.mem_singleton αE), hαE⟩
    · have hzL : z ∈ L := by rw [hL]; exact IntermediateField.subset_adjoin ℚ _ hzT
      refine ⟨algebraMap L E ⟨z, hzL⟩,
        show algebraMap L E ⟨z, hzL⟩ ∈ IntermediateField.adjoin L ({αE} : Set E) from
          IntermediateField.algebraMap_mem _ _, ?_⟩
      rw [hAlg]; rfl
  apply top_unique
  intro y _
  obtain ⟨x, hx, hxy⟩ := hE_le y.2
  have : x = y := Subtype.ext hxy
  exact this ▸ hx

theorem exists_kummer_prime {l : ℕ} (hl : l.Prime) (hl_odd : Odd l)
    (S₀ : Finset ℕ) (hS₀ : ∀ q ∈ S₀, q.Prime ∧ Odd q) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ HMod.hMod p l = 1 ∧
      (¬ ∃ x : ZMod p, x ^ l = 2) ∧
      (∀ q ∈ S₀, ∃ x : ZMod p, x ^ l = q) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / l)
  have hζ_prim : IsPrimitiveRoot ζ l := Complex.isPrimitiveRoot_exp l hl.ne_zero
  have hζ_pow : ζ ^ l = 1 := hζ_prim.pow_eq_one
  let rootOf : ℕ → ℂ := fun m => (((m : ℝ) ^ ((l : ℝ)⁻¹) : ℝ) : ℂ)
  have hroot_pow : ∀ m : ℕ, (rootOf m) ^ l = (m : ℂ) := fun m => by
    dsimp only [rootOf]
    rw [← Complex.ofReal_pow]
    have hr : ((m : ℝ) ^ ((l : ℝ)⁻¹)) ^ l = (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hl.ne_zero), Real.rpow_one]
    rw [hr, Complex.ofReal_natCast]
  let T : Finset ℂ := insert ζ (S₀.image rootOf)
  have hT_spec : ∀ x ∈ T, ∃ m : ℕ, Odd m ∧ x ^ l = (m : ℂ) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hmem
    · exact ⟨1, odd_one, by simpa using hζ_pow⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨q, (hS₀ q hq).2, hroot_pow q⟩
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (T : Set ℂ)
  have hL_fd : FiniteDimensional ℚ L := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain ⟨m, _, hxm⟩ := hT_spec x hx
    refine ⟨Polynomial.X ^ l - Polynomial.C (m : ℚ), Polynomial.monic_X_pow_sub_C _ hl.ne_zero, ?_⟩
    simp [hxm]
  have : NumberField L := { to_finiteDimensional := hL_fd }
  let α : ℂ := rootOf 2
  have hα_pow : α ^ l = (2 : ℂ) := hroot_pow 2
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (insert α (T : Set ℂ))
  have hE_fd : FiniteDimensional ℚ E := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxT
    · refine ⟨Polynomial.X ^ l - Polynomial.C (2 : ℚ), Polynomial.monic_X_pow_sub_C _ hl.ne_zero, ?_⟩
      simp [hα_pow]
    · obtain ⟨m, _, hxm⟩ := hT_spec x hxT
      refine ⟨Polynomial.X ^ l - Polynomial.C (m : ℚ), Polynomial.monic_X_pow_sub_C _ hl.ne_zero, ?_⟩
      simp [hxm]
  have : NumberField E := { to_finiteDimensional := hE_fd }
  have hLE : L ≤ E := IntermediateField.adjoin.mono ℚ (T : Set ℂ) (insert α (T : Set ℂ)) (Set.subset_insert α _)
  let _ : Algebra L E := (IntermediateField.inclusion hLE).toAlgebra
  have _ : IsScalarTower ℚ L E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let αE : E := ⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert α _)⟩
  have hαE_pow : αE ^ l = (2 : E) := Subtype.ext (by change α ^ l = 2; exact hα_pow)
  have hirr : Irreducible (Polynomial.X ^ l - Polynomial.C (2 : L)) :=
    irreducible_X_pow_sub_two hl L.val.toRingHom
      (not_exists_pow_eq_two_in_kummer_base hl hl_odd L ⟨T, hT_spec, rfl⟩)
  have hmin : minpoly L αE = Polynomial.X ^ l - Polynomial.C (2 : L) :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hαE_pow, map_ofNat])
      (Polynomial.monic_X_pow_sub_C _ hl.ne_zero)).symm
  have hE_eq_adjoin : IntermediateField.adjoin L ({αE} : Set E) = ⊤ :=
    adjoin_insert_eq_top (T : Set ℂ) α L E rfl rfl hLE rfl αE rfl
  have hfinrank : Module.finrank L E = l := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := L) αE)
    rw [hE_eq_adjoin, hmin, Polynomial.natDegree_X_pow_sub_C] at h1
    simpa using h1
  by_contra hnone
  push Not at hnone
  have hαE_int : IsIntegral ℤ αE := ⟨Polynomial.X ^ l - Polynomial.C 2,
    Polynomial.monic_X_pow_sub_C 2 hl.ne_zero, by simp [hαE_pow]⟩
  let αO : 𝓞 E := ⟨αE, hαE_int⟩
  have hαO_pow : αO ^ l = 2 := Subtype.ext (by change αE ^ l = 2; exact hαE_pow)
  obtain ⟨D, hD_pos, hD_mem⟩ := exists_adjoin_conductor hE_eq_adjoin hαE_int
  have hfin_ram : {p : ℕ | p.Prime ∧ ∃ w ∈ pPlaces E p, w.e ≠ 1}.Finite := by
    have hdiscr : NumberField.discr E ≠ 0 := NumberField.discr_ne_zero E
    have hsub : {p : ℕ | p.Prime ∧ ∃ w ∈ pPlaces E p, w.e ≠ 1} ⊆
        ((NumberField.discr E).natAbs.primeFactors : Set ℕ) := by
      intro p ⟨hp, w, hw, hwe⟩
      haveI : Fact p.Prime := ⟨hp⟩
      have hres : w.resPrime.val = p := (mem_pPlaces).mp hw
      have hdvd : (p : ℤ) ∣ NumberField.discr E := by
        by_contra hnot
        rw [NumberField.not_dvd_discr_iff_isUnramifiedIn E (𝓞 E) (Nat.prime_iff_prime_int.mp hp),
          Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one] at hnot
        exact hwe (hnot w.asIdeal ⟨by rw [FinPlace.under_int, hres]⟩)
      exact Finset.mem_coe.mpr (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hdvd, Int.natAbs_ne_zero.mpr hdiscr⟩)
    exact Finset.finite_toSet _ |>.subset hsub
  let B : ℕ := max N (max (2 * l * D) (max (S₀.sup id) (hfin_ram.toFinset.sup id)))
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin ℚ _ (Finset.mem_insert_self ζ _)⟩
  have hζL_int : IsIntegral ℤ ζL := ⟨Polynomial.X ^ l - 1, Polynomial.monic_X_pow_sub_C 1 hl.ne_zero,
    by simp [Subtype.ext_iff, ζL, hζ_pow]⟩
  let ζO : 𝓞 L := ⟨ζL, hζL_int⟩
  have hζO_pow : ζO ^ l = 1 := Subtype.ext (Subtype.ext (by change ζ ^ l = 1; exact hζ_pow))
  have hζO_sum : ∑ k ∈ Finset.range l, ζO ^ k = 0 := by
    have h1 : (ζO - 1) * ∑ k ∈ Finset.range l, ζO ^ k = 0 := by
      rw [mul_comm, geom_sum_mul, hζO_pow, sub_self]
    have hne : ζO - 1 ≠ 0 := by
      intro h0
      have h1' : ζ = 1 := congrArg (fun z : 𝓞 L => (z.1 : ℂ)) (sub_eq_zero.mp h0)
      exact hζ_prim.ne_one hl.one_lt h1'
    exact (mul_eq_zero.mp h1).resolve_left hne
  have hineq : ∀ p : Nat.Primes, B < p.val →
      (l : ℝ) * ((ones L p).card : ℝ) ≤ ((ones E p).card : ℝ) := by
    intro p hpB
    have hp_prime : p.val.Prime := p.property
    haveI : Fact p.val.Prime := ⟨hp_prime⟩
    have hpN : N < p.val := lt_of_le_of_lt (le_max_left ..) hpB
    have hp2lD : 2 * l * D < p.val := lt_of_le_of_lt ((le_max_left ..).trans (le_max_right ..)) hpB
    have hp_gt_l : l < p.val := by nlinarith [hl.two_le]
    have hp_not_ram : ∀ w ∈ pPlaces E p.val, w.e = 1 := by
      intro w hw
      by_contra hne
      have hmem : p.val ∈ hfin_ram.toFinset := hfin_ram.mem_toFinset.mpr ⟨hp_prime, w, hw, hne⟩
      have hle : p.val ≤ hfin_ram.toFinset.sup id := Finset.le_sup (f := id) hmem
      have hBge : hfin_ram.toFinset.sup id ≤ B :=
        (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
      omega
    by_cases h0 : (ones L p).card = 0
    · simp [h0]
    · obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hv₁_res : v₁.resPrime.val = p.val := mem_pPlaces.mp (Finset.mem_filter.mp hv₁).1
      have hv₁_f : v₁.f = 1 := (Finset.mem_filter.mp hv₁).2
      obtain ⟨e₁⟩ := residue_equiv_zmod hp_prime hv₁_res hv₁_f
      let π₁ : 𝓞 L →+* ZMod p.val := e₁.symm.toRingHom.comp (Ideal.Quotient.mk v₁.asIdeal)
      have hmod1 : HMod.hMod p.val l = 1 := by
        let z : ZMod p.val := π₁ ζO
        have hz_pow : z ^ l = 1 := by rw [← map_pow, hζO_pow, map_one]
        have hz_ne1 : z ≠ 1 := by
          intro hz1
          have hsum0 : ∑ k ∈ Finset.range l, z ^ k = 0 := by
            have := congrArg π₁ hζO_sum
            simpa [map_sum, map_pow, z] using this
          simp only [hz1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum0
          have := Nat.le_of_dvd hl.pos ((ZMod.natCast_eq_zero_iff l p.val).mp hsum0)
          omega
        have hz_ne0 : z ≠ 0 := fun h0 => by rw [h0, zero_pow hl.ne_zero] at hz_pow; exact zero_ne_one hz_pow
        let zu : (ZMod p.val)ˣ := Units.mk0 z hz_ne0
        have hord : orderOf zu = l := by
          have hd := orderOf_dvd_of_pow_eq_one (show zu ^ l = 1 by ext; simpa [zu] using hz_pow)
          rcases (Nat.dvd_prime hl).mp hd with h1 | hl'
          · exfalso; apply hz_ne1
            exact congrArg Units.val (orderOf_eq_one_iff.mp h1)
          · exact hl'
        have hdvd_card : l ∣ p.val - 1 := by
          have hcard : Fintype.card (ZMod p.val)ˣ = p.val - 1 := by
            rw [ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
          rw [← hord, ← hcard]
          exact orderOf_dvd_card
        obtain ⟨k, hk⟩ := hdvd_card
        have hp1 : 1 ≤ p.val := hp_prime.one_lt.le
        have hpeq : p.val = l * k + 1 := by omega
        rw [hpeq]
        exact (Nat.mul_add_mod l k 1).trans (Nat.mod_eq_of_lt hl.one_lt)
      have hq_pow : ∀ q ∈ S₀, ∃ x : ZMod p.val, x ^ l = q := by
        intro q hq
        let rqL : L := ⟨rootOf q, IntermediateField.subset_adjoin ℚ _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rootOf hq))⟩
        have hrq_int : IsIntegral ℤ rqL := ⟨Polynomial.X ^ l - Polynomial.C (q : ℤ),
          Polynomial.monic_X_pow_sub_C _ hl.ne_zero, by simp [Subtype.ext_iff, rqL, hroot_pow q]⟩
        let rqO : 𝓞 L := ⟨rqL, hrq_int⟩
        refine ⟨π₁ rqO, ?_⟩
        rw [← map_pow]
        have heq : rqO ^ l = (q : 𝓞 L) := Subtype.ext (Subtype.ext (by change (rootOf q) ^ l = q; exact hroot_pow q))
        rw [heq, map_natCast]
      have h2_pow : ∃ x : ZMod p.val, x ^ l = 2 := by
        by_contra hnot
        obtain ⟨q, hq, hq_no⟩ := hnone p.val hp_prime hpN hmod1 (fun x hx => hnot ⟨x, hx⟩)
        obtain ⟨x, hx⟩ := hq_pow q hq
        exact hq_no x hx
      exact kummer_fiber_card_ge hl hD_pos hfinrank hζO_pow hζO_sum hαO_pow hD_mem hp2lD hp_not_ram h2_pow
  haveI : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have hmL : HasMean (fun p => ((ones L p).card : ℝ)) 1 := hasMean_ones L
  have hmE : HasMean (fun p => ((ones E p).card : ℝ)) 1 := hasMean_ones E
  have hmL_mul : HasMean (fun p => (l : ℝ) * ((ones L p).card : ℝ)) (l : ℝ) := by
    simpa using hmL.const_mul (l : ℝ)
  let mL' : Nat.Primes → ℝ := fun p => if B < p.val then (l : ℝ) * ((ones L p).card : ℝ) else 0
  have hmL'_mean : HasMean mL' (l : ℝ) := by
    apply hmL_mul.congr
    change ∀ᶠ p in cofinite, (l : ℝ) * ((ones L p).card : ℝ) = mL' p
    rw [Filter.eventually_cofinite]
    have hsub : {p : Nat.Primes | (l : ℝ) * ((ones L p).card : ℝ) ≠ mL' p} ⊆
        {p : Nat.Primes | p.val ≤ B} := by
      intro p hp
      by_contra hgt
      have hB : B < p.val := Nat.lt_of_not_ge hgt
      apply hp
      simp [mL', hB]
    exact ((Set.finite_Iic B).preimage (fun a _ b _ h => Subtype.ext h)).subset hsub
  have hle : (l : ℝ) ≤ 1 := by
    apply le_of_tendsto_of_tendsto hmL'_mean hmE
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    apply mul_le_mul_of_nonneg_left
    · apply Finset.sum_le_sum
      intro p _
      dsimp only [mL']
      split_ifs with hgt
      · exact hineq p hgt
      · positivity
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Nat.cast_nonneg n)
  have hl_le1 : l ≤ 1 := by exact_mod_cast hle
  have := hl.two_le
  omega

end

end PrimeResidueSupply
