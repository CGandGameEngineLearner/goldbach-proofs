import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.KummerMap

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 3: The `π₇`-Weil Pairing `weilPairC` and Galois Coboundary Formula

Constructs the Weil pairing `weilPairC φ : (pi7Endo (F := L)).ker → Lˣ` against the cusp class
`C = [C₁ - C₂]` over any algebraically closed characteristic-0 field `L` with `φ : K13 →+* L`:
1. **`normRes_t2Norm_eq_evalDiv_T2Place`**: valid at EVERY place `v : Place L` (ramified or
   unramified!) via semi-local PID uniformizers `Ideal.span {π_W} = W.asIdeal`, Chinese Remainder
   decomposition `S ⧸ (m_v * S) ≃ ∏_W (S ⧸ W^(e_W))`, and global lower-triangular matrix
   determinant (`Matrix.det_of_isLowerTriangular`).
2. **`evalDiv_t2Norm_mul_cube_cuspDiff_eq_one`**: `evalDiv (t2Norm L g * g ^ 3) (C₁ - C₂) = 1`
   for EVERY `g : (QfFuncField L)ˣ` avoiding `C₁ + C₂`.
3. **`map_evalDiv_of_affine`** and **`map_evalDiv_cuspDiff`**: field-homomorphism functoriality
   of `evalDiv` on arbitrary functions avoiding purely affine divisors (and `C₁ - C₂`).
4. **`weilPairC`**, `weilPairC_spec`, `weilPairC_zero`, `weilPairC_add`, `weilPairC_pow_seven`,
   `weilPairC_cuspDiff`, `weilPairC_mapPic0_gal`, and **`weilPairC_coboundary`**.
-/

namespace BdmtvSplitCartan13
namespace Stage3

open scoped Polynomial Classical
open Stage2

/-! ## Section 1: General Norm-Residue Formula `normRes_t2Norm_eq_evalDiv_T2Place` -/

/-- Every place of `Q_f` over an algebraically closed field has degree `1`. -/
theorem placeDeg_eq_one_of_isAlgClosed {L : Type*} [Field L] [IsAlgClosed L]
    [Fact ((13 : L) ≠ 0)] (v : Place L) : placeDeg v = 1 := by
  obtain ⟨P, rfl⟩ := exists_ptPlace_of_isAlgClosed v
  exact placeDeg_ptPlace P

private lemma finrank_eq_one_of_isAlgClosed_field {L K : Type*} [Field L] [IsAlgClosed L]
    [Field K] [Algebra L K] (hpos : 0 < Module.finrank L K) : Module.finrank L K = 1 := by
  have : Module.Finite L K := Module.finite_of_finrank_pos hpos
  have hsurj : Function.Surjective (Algebra.ofId L K).toLinearMap := by
    intro x
    have hint : IsIntegral L x := Algebra.IsIntegral.isIntegral x
    have hirr : Irreducible (minpoly L x) := minpoly.irreducible hint
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (minpoly L x) (ne_of_gt (minpoly.degree_pos hint))
    have hdvd : Polynomial.X - Polynomial.C r ∣ minpoly L x := Polynomial.dvd_iff_isRoot.mpr hr
    have hdeg1 : (minpoly L x).natDegree = 1 := by
      rcases hirr.dvd_iff.mp hdvd with hu | hassoc
      · exfalso
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [Polynomial.natDegree_X_sub_C] at h0
        omega
      · rcases hassoc with ⟨u, hu⟩
        have hu0 : (u : Polynomial L) ≠ 0 := u.ne_zero
        have hu_deg : (u : Polynomial L).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
        have hdm := congrArg Polynomial.natDegree hu
        rw [Polynomial.natDegree_mul (minpoly.ne_zero hint) hu0, Polynomial.natDegree_X_sub_C,
          hu_deg, add_zero] at hdm
        exact hdm
    have hmon : (minpoly L x).Monic := minpoly.monic hint
    have hform : minpoly L x = Polynomial.X + Polynomial.C ((minpoly L x).coeff 0) := by
      ext n
      rcases n with _ | _ | k
      · simp
      · show (minpoly L x).coeff 1 = (Polynomial.X + Polynomial.C ((minpoly L x).coeff 0)).coeff 1
        rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero, ← hdeg1]
        exact hmon.coeff_natDegree
      · show (minpoly L x).coeff (k + 2) =
          (Polynomial.X + Polynomial.C ((minpoly L x).coeff 0)).coeff (k + 2)
        rw [Polynomial.coeff_add, Polynomial.coeff_X, ite_eq_right_iff.mpr (fun h => by omega),
          Polynomial.coeff_C_succ, add_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hroot := minpoly.aeval L x
    rw [hform, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
    refine ⟨-((minpoly L x).coeff 0), ?_⟩
    change algebraMap L K (-((minpoly L x).coeff 0)) = x
    rw [map_neg]
    rw [add_comm] at hroot
    exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hroot)
  let e : L ≃ₗ[L] K := LinearEquiv.ofBijective (Algebra.ofId L K).toLinearMap
    ⟨(algebraMap L K).injective, hsurj⟩
  rw [← e.finrank_eq, Module.finrank_self]

/-- Every prime `W` of `t2IntRing v` over an algebraically closed char-0 field has inertia degree `1`. -/
theorem t2InertiaDeg_eq_one_of_isAlgClosed {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (v : Place L) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    t2InertiaDeg v W = 1 := by
  have : W.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime W.ne_bot W.isPrime
  let _ : Field (t2IntRing v ⧸ W.asIdeal) := Ideal.Quotient.field W.asIdeal
  have hfin := finrank_t2IntRing_quot v W
  rw [placeDeg_eq_one_of_isAlgClosed v, one_mul] at hfin
  have h1 := finrank_eq_one_of_isAlgClosed_field (L := L) (K := t2IntRing v ⧸ W.asIdeal)
    (by rw [hfin]; exact t2InertiaDeg_pos v W)
  omega

/-- Over an algebraically closed char-0 field, the ramification indices above `v` sum to `3`. -/
theorem sum_t2RamIdx_eq_three {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] (v : Place L) :
    ∑ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v), t2RamIdx v W = 3 := by
  have h := sum_t2RamIdx_mul_t2InertiaDeg v
  simpa only [t2InertiaDeg_eq_one_of_isAlgClosed v, mul_one] using h

private noncomputable def algEquiv_of_finrank_one_wp {F Q : Type*} [Field F] [CommRing Q]
    [Nontrivial Q] [Algebra F Q] (hfin : Module.finrank F Q = 1) : F ≃ₐ[F] Q :=
  AlgEquiv.ofBijective (Algebra.ofId F Q) <| by
    have hinj : Function.Injective (Algebra.ofId F Q).toLinearMap := (algebraMap F Q).injective
    have : Module.Finite F Q := Module.finite_of_finrank_pos (by omega)
    have hsurj : Function.Surjective (Algebra.ofId F Q).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (Algebra.ofId F Q).toLinearMap) (by rw [Module.finrank_self, hfin])).mp hinj
    exact ⟨hinj, hsurj⟩

private lemma exists_res_algHom_wp {F S : Type*} [Field F] [CommRing S] [Algebra F S]
    (I : Ideal S) (hmax : I.IsMaximal) (hfin : Module.finrank F (S ⧸ I) = 1) :
    ∃ φ : S →ₐ[F] F, RingHom.ker φ.toRingHom = I := by
  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hmax.ne_top
  let e := algEquiv_of_finrank_one_wp (F := F) (Q := S ⧸ I) hfin
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ F I), ?_⟩
  ext x
  change e.symm (Ideal.Quotient.mk I x) = 0 ↔ x ∈ I
  rw [map_eq_zero_iff e.symm e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

private lemma coprime_pow_t2Primes {F : Type*} [Field F] [CharZero F]
    (v : Place F) {W1 W2 : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)} (hne : W1 ≠ W2)
    (e1 e2 : ℕ) : IsCoprime (W1.asIdeal ^ e1) (W2.asIdeal ^ e2) := by
  have hmax1 : W1.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime W1.ne_bot W1.isPrime
  have hmax2 : W2.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime W2.ne_bot W2.isPrime
  have hcop : IsCoprime W1.asIdeal W2.asIdeal := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hnt
    have h1 := hmax1.eq_of_le hnt le_sup_left
    exact hne (IsDedekindDomain.HeightOneSpectrum.ext
      (hmax2.eq_of_le hmax1.ne_top (by rw [h1]; exact le_sup_right)).symm)
  exact hcop.pow

/-- Since `t2IntRing v` is a Dedekind domain with finitely many height-one primes, every prime `W`
is principal (`Ideal.span {π} = W.asIdeal`). -/
theorem exists_principal_gen_t2Prime {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    ∃ π : t2IntRing v, Ideal.span ({π} : Set (t2IntRing v)) = W.asIdeal := by
  let S := t2IntRing v
  obtain ⟨π0, hπ0_ne, hπ0_ord⟩ := exists_uniformizer_t2Prime v W
  have hπ0_fin : FiniteMultiplicity W.asIdeal (Ideal.span ({π0} : Set S)) :=
    FiniteMultiplicity.of_prime_left W.prime (mt Ideal.span_singleton_eq_bot.mp hπ0_ne)
  have hπ0_m1 : multiplicity W.asIdeal (Ideal.span ({π0} : Set S)) = 1 := by
    rw [t2OrdAt_algebraMap v W hπ0_ne] at hπ0_ord; omega
  have hπ0_mem : π0 ∈ W.asIdeal := by
    have h1 : W.asIdeal ^ 1 ∣ Ideal.span ({π0} : Set S) :=
      hπ0_fin.pow_dvd_iff_le_multiplicity.mpr (by omega)
    rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at h1
    exact h1
  have hπ0_nmem2 : π0 ∉ W.asIdeal ^ 2 := by
    intro h2
    have hd : W.asIdeal ^ 2 ∣ Ideal.span ({π0} : Set S) := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact h2
    have hge2 := hπ0_fin.pow_dvd_iff_le_multiplicity.mp hd
    omega
  let Js : Finset (IsDedekindDomain.HeightOneSpectrum S) := Finset.univ.erase W
  let J : Ideal S := ∏ Q ∈ Js, Q.asIdeal
  have hcop : IsCoprime (W.asIdeal ^ 2) J := by
    refine IsCoprime.prod_right fun Q hQ => ?_
    simpa only [pow_one] using coprime_pow_t2Primes v (Finset.mem_erase.mp hQ).1.symm 2 1
  have hsup : W.asIdeal ^ 2 ⊔ J = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
  have h1_mem : (1 : S) ∈ W.asIdeal ^ 2 ⊔ J := by rw [hsup]; exact Submodule.mem_top
  rcases Submodule.mem_sup.mp h1_mem with ⟨a, haW2, b, hbJ, hab⟩
  let π : S := b * π0 + a
  have hπ_mem : π ∈ W.asIdeal :=
    W.asIdeal.add_mem (W.asIdeal.mul_mem_left b hπ0_mem) (Ideal.pow_le_self (by norm_num) haW2)
  have hπ_nmem2 : π ∉ W.asIdeal ^ 2 := by
    intro hmem2
    have hdiff : π - a * (1 - π0) = π0 := by
      have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
      dsimp only [π]; rw [hb_eq]; ring
    have hsub : π - a * (1 - π0) ∈ W.asIdeal ^ 2 :=
      (W.asIdeal ^ 2).sub_mem hmem2 ((W.asIdeal ^ 2).mul_mem_right (1 - π0) haW2)
    rw [hdiff] at hsub
    exact hπ0_nmem2 hsub
  have hπ_ne : π ≠ 0 := fun h0 => hπ_nmem2 (by rw [h0]; exact Ideal.zero_mem _)
  have hπ_notQ : ∀ Q : IsDedekindDomain.HeightOneSpectrum S, Q ≠ W → π ∉ Q.asIdeal := by
    intro Q hQW hπQ
    have hQ_mem : Q ∈ Js := Finset.mem_erase.mpr ⟨hQW, Finset.mem_univ Q⟩
    have hJ_le : J ≤ Q.asIdeal := by
      dsimp only [J]
      rw [← Finset.mul_prod_erase Js (fun Q' => Q'.asIdeal) hQ_mem]
      exact Ideal.mul_le_left
    have hbQ : b ∈ Q.asIdeal := hJ_le hbJ
    have haQ : a ∈ Q.asIdeal := by
      have h1 : π - b * π0 ∈ Q.asIdeal := Q.asIdeal.sub_mem hπQ (Q.asIdeal.mul_mem_right π0 hbQ)
      have h2 : π - b * π0 = a := by dsimp only [π]; ring
      rwa [h2] at h1
    have h1Q : (1 : S) ∈ Q.asIdeal := by rw [← hab]; exact Q.asIdeal.add_mem haQ hbQ
    exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1Q isUnit_one)
  refine ⟨π, ?_⟩
  let Iπ : Ideal S := Ideal.span ({π} : Set S)
  have hIπ_ne : Iπ ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hπ_ne
  let nf := UniqueFactorizationMonoid.normalizedFactors Iπ
  have hprod : nf.prod = Iπ := Ideal.prod_normalizedFactors_eq_self hIπ_ne
  have hfin : FiniteMultiplicity W.asIdeal Iπ := FiniteMultiplicity.of_prime_left W.prime hIπ_ne
  have hm1 : multiplicity W.asIdeal Iπ = 1 := by
    have hge1 : 1 ≤ multiplicity W.asIdeal Iπ := by
      rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
        Ideal.span_singleton_le_iff_mem]
      exact hπ_mem
    have hlt2 : ¬ (2 ≤ multiplicity W.asIdeal Iπ) := fun hge2 => by
      rw [← hfin.pow_dvd_iff_le_multiplicity, Ideal.dvd_iff_le,
        Ideal.span_singleton_le_iff_mem] at hge2
      exact hπ_nmem2 hge2
    omega
  have hcntW : Multiset.count W.asIdeal nf = 1 := by
    have he := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors W.prime.irreducible hIπ_ne
    rw [normalize_eq, hfin.emultiplicity_eq_multiplicity, hm1] at he
    exact (Nat.cast_inj (R := ℕ∞).mp he).symm
  have hall : ∀ P ∈ nf, P = W.asIdeal := by
    intro P hP
    have hP_irr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
    have hP_prime : P.IsPrime := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr)
    let Q : IsDedekindDomain.HeightOneSpectrum S := ⟨P, hP_prime, hP_irr.ne_zero⟩
    have hPdvd : P ∣ Iπ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
    have hπP : π ∈ Q.asIdeal := by
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hPdvd; exact hPdvd
    by_contra hne
    exact hπ_notQ Q (fun h => hne (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h)) hπP
  have hnf_eq : nf = Multiset.replicate nf.card W.asIdeal :=
    Multiset.eq_replicate.mpr ⟨rfl, hall⟩
  have hcard1 : nf.card = 1 := by
    have h := congrArg (Multiset.count W.asIdeal) hnf_eq
    rw [hcntW, Multiset.count_replicate_self] at h
    exact h.symm
  change Iπ = W.asIdeal
  rw [← hprod, hnf_eq, hcard1, Multiset.replicate_one, Multiset.prod_singleton]

private lemma finsupp_sum_apply_fin3_wp {α β : Type*} [AddCommMonoid β]
    (f : Fin 3 → α →₀ β) (i : α) :
    (∑ j : Fin 3, f j) i = ∑ j : Fin 3, f j i := by
  simp [Fin.sum_univ_three]

/-- Wrapper index type `(w, k)` with no pre-existing `LT` instance, avoiding any `LinearOrder` diamond. -/
private structure RamIdx (ιW : Type*) (e : ιW → ℕ) where
  fst : ιW
  snd : Fin (e fst)

private def ramIdxEquivSigma (ιW : Type*) (e : ιW → ℕ) :
    RamIdx ιW e ≃ Σ _w : ιW, Fin (e _w) where
  toFun p := ⟨p.1, p.2⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instFintypeRamIdx (ιW : Type*) [Fintype ιW] (e : ιW → ℕ) :
    Fintype (RamIdx ιW e) :=
  Fintype.ofEquiv (Σ _w : ιW, Fin (e _w)) (ramIdxEquivSigma ιW e).symm

/-- Abstract CRT + lower-triangular determinant formula for an arbitrary ramified rank-3
extension `S / R` over an algebraically closed residue field `L`. -/
private lemma redR_det_eq_prod_of_ramified {L R S ιW : Type*} [Field L] [CommRing R] [CommRing S]
    [IsDomain S] [Fintype ιW] [DecidableEq ιW]
    [Algebra L R] [Algebra L S] [Algebra R S] [IsScalarTower L R S]
    (mR : Ideal R) (W : ιW → Ideal S) (e : ιW → ℕ) (π : ιW → S)
    (hπ : ∀ w : ιW, Ideal.span ({π w} : Set S) = W w)
    (hπ_ne : ∀ w : ιW, π w ≠ 0)
    (hsum_e : ∑ w : ιW, e w = 3)
    (hcop : ∀ w1 w2 : ιW, w1 ≠ w2 → IsCoprime (W w1 ^ e w1) (W w2 ^ e w2))
    (hmR_le : ∀ w : ιW, Ideal.map (algebraMap R S) mR ≤ W w ^ e w)
    (redR : R →ₐ[L] L) (hredR_ker : RingHom.ker redR.toRingHom = mR)
    (φ : ιW → S →ₐ[L] L) (hφ_ker : ∀ w : ιW, RingHom.ker (φ w).toRingHom = W w)
    (b : Module.Basis (Fin 3) R S) (a : S) :
    redR (Algebra.leftMulMatrix b a).det = ∏ w : ιW, (φ w a) ^ (e w) := by
  let Qw : ιW → Type _ := fun w => S ⧸ (W w ^ e w)
  let Q := ∀ w : ιW, Qw w
  let mkW : ∀ w : ιW, S →ₐ[L] Qw w := fun w => Ideal.Quotient.mkₐ L (W w ^ e w)
  let Φ : S →ₐ[L] Q := AlgHom.pi mkW
  -- Step 1: `Φ` is surjective (CRT via coprime ideals `W w ^ e w`).
  have hΦ_surj : Function.Surjective Φ := by
    have he_ex : ∀ w : ιW, ∃ ew : S, ew - 1 ∈ W w ^ e w ∧
        ∀ w' : ιW, w' ≠ w → ew ∈ W w' ^ e w' := by
      intro w
      let others : Finset ιW := Finset.univ.erase w
      let J : Ideal S := ∏ w' ∈ others, W w' ^ e w'
      have hc : IsCoprime (W w ^ e w) J :=
        IsCoprime.prod_right fun w' hw' => hcop w w' (Finset.mem_erase.mp hw').1.symm
      have h1 : (1 : S) ∈ W w ^ e w ⊔ J := by
        rw [Ideal.isCoprime_iff_sup_eq.mp hc]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp h1 with ⟨x, hx, y, hy, hxy⟩
      refine ⟨y, ?_, fun w' hw' => ?_⟩
      · have hsub : y - 1 = -x := by linear_combination hxy
        rw [hsub]; exact (W w ^ e w).neg_mem hx
      · have hmem : w' ∈ others := Finset.mem_erase.mpr ⟨hw', Finset.mem_univ w'⟩
        have hle : J ≤ W w' ^ e w' := by
          dsimp only [J]
          rw [← Finset.mul_prod_erase others (fun u => W u ^ e u) hmem]
          exact Ideal.mul_le_left
        exact hle hy
    choose ew hew1 hew0 using he_ex
    intro q
    have hrep : ∀ w : ιW, ∃ sw : S, mkW w sw = q w := fun w => Ideal.Quotient.mk_surjective (q w)
    choose sw hsw using hrep
    refine ⟨∑ w : ιW, sw w * ew w, ?_⟩
    funext w0
    change mkW w0 (∑ w : ιW, sw w * ew w) = q w0
    rw [map_sum, Finset.sum_eq_single w0]
    · rw [map_mul, hsw w0]
      have heu1 : mkW w0 (ew w0) = 1 := by
        change Ideal.Quotient.mk (W w0 ^ e w0) (ew w0) = Ideal.Quotient.mk (W w0 ^ e w0) 1
        exact Ideal.Quotient.eq.mpr (hew1 w0)
      rw [heu1, mul_one]
    · intro w _ hwu
      rw [map_mul]
      have hew_u : mkW w0 (ew w) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hew0 w w0 hwu.symm)
      rw [hew_u, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ w0) hnot
  -- Step 2: `Φ (algebraMap R S r) = algebraMap L Q (redR r)`.
  have hΦ_alg : ∀ r : R, Φ (algebraMap R S r) = algebraMap L Q (redR r) := fun r => by
    have hr_sub : r - algebraMap L R (redR r) ∈ mR := by
      rw [← hredR_ker, RingHom.mem_ker]; change redR (r - algebraMap L R (redR r)) = 0
      rw [map_sub, AlgHom.commutes]; exact sub_self _
    have hdiff0 : Φ (algebraMap R S (r - algebraMap L R (redR r))) = 0 := by
      funext w
      change Ideal.Quotient.mk (W w ^ e w) (algebraMap R S (r - algebraMap L R (redR r))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact hmR_le w (Ideal.mem_map_of_mem (algebraMap R S) hr_sub)
    rw [map_sub, map_sub, ← IsScalarTower.algebraMap_apply L R S, Φ.commutes] at hdiff0
    exact sub_eq_zero.mp hdiff0
  -- Step 3: Local basis `bW w k = mkW w (π w ^ k)` and tail-span lower-triangularity on `Qw w`.
  let tailSpan : ∀ w : ιW, ℕ → Submodule L (Qw w) := fun w j =>
    Submodule.span L (Set.range fun k : Fin (e w) => if j ≤ k.1 then mkW w (π w ^ k.1) else 0)
  have htail_mono : ∀ (w : ιW) {j1 j2 : ℕ}, j1 ≤ j2 → tailSpan w j2 ≤ tailSpan w j1 := by
    intro w j1 j2 hj12
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    by_cases h2 : j2 ≤ k.1
    · have h1 : j1 ≤ k.1 := le_trans hj12 h2
      simp only [h2, ↓reduceIte]
      exact Submodule.subset_span ⟨k, by simp [h1]⟩
    · simp only [h2, ↓reduceIte]; exact Submodule.zero_mem _
  have hmem_tail : ∀ (w : ιW) (d : ℕ) (j : ℕ), j + d = e w →
      ∀ x : S, x ∈ W w ^ j → mkW w x ∈ tailSpan w j := by
    intro w d
    induction d with
    | zero =>
      intro j hj x hx
      have hje : j = e w := by omega
      subst hje
      have hx0 : mkW w x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
      rw [hx0]; exact Submodule.zero_mem _
    | succ d ih =>
      intro j hj x hx
      have hj_lt : j < e w := by omega
      have hpow_span : W w ^ j = Ideal.span ({π w ^ j} : Set S) := by
        rw [← hπ w, Ideal.span_singleton_pow]
      rw [hpow_span, Ideal.mem_span_singleton] at hx
      rcases hx with ⟨y, rfl⟩
      let c : L := φ w y
      have hy_sub : y - algebraMap L S c ∈ W w := by
        rw [← hφ_ker w, RingHom.mem_ker]
        change φ w (y - algebraMap L S (φ w y)) = 0
        rw [map_sub, AlgHom.commutes]; exact sub_self _
      rw [← hπ w, Ideal.mem_span_singleton] at hy_sub
      rcases hy_sub with ⟨z, hz⟩
      have hdecomp : π w ^ j * y = algebraMap L S c * π w ^ j + π w ^ (j + 1) * z := by
        have hy_eq : y = algebraMap L S c + π w * z := by linear_combination hz
        conv_lhs => rw [hy_eq]
        rw [pow_succ]; ring
      rw [hdecomp, map_add]
      refine Submodule.add_mem _ ?_ ?_
      · have hsm : mkW w (algebraMap L S c * π w ^ j) = c • mkW w (π w ^ j) := by
          rw [← Algebra.smul_def]; exact map_smul (mkW w) c (π w ^ j)
        rw [hsm]
        refine Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨j, hj_lt⟩, ?_⟩)
        simp
      · refine htail_mono w (Nat.le_succ j) (ih (j + 1) (by omega) (π w ^ (j + 1) * z) ?_)
        rw [← hπ w, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact ⟨z, rfl⟩
  have hspan_w : ∀ w : ιW, Submodule.span L (Set.range fun k : Fin (e w) => mkW w (π w ^ k.1)) = ⊤ := by
    intro w
    rw [eq_top_iff]; intro q _
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    change mkW w x ∈ _
    have h0 := hmem_tail w (e w) 0 (zero_add _) x (by simp)
    simpa only [tailSpan, Nat.zero_le, ↓reduceIte] using h0
  have hlind_w : ∀ w : ιW, LinearIndependent L (fun k : Fin (e w) => mkW w (π w ^ k.1)) := by
    intro w
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    have hex : ∃ i : ℕ, ∃ hi : i < e w, c ⟨i, hi⟩ ≠ 0 := by
      push Not at hnot
      rcases hnot with ⟨k, hk⟩
      exact ⟨k.1, k.2, hk⟩
    let i0 : ℕ := Nat.find hex
    obtain ⟨hi0, hc0⟩ := Nat.find_spec hex
    have hlt0 : ∀ k : Fin (e w), k.1 < i0 → c k = 0 := fun k hk => by
      by_contra hck
      exact Nat.find_min hex hk ⟨k.2, hck⟩
    have hsum_mem : ∑ k : Fin (e w), algebraMap L S (c k) * π w ^ k.1 ∈ W w ^ e w := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change mkW w (∑ k : Fin (e w), algebraMap L S (c k) * π w ^ k.1) = 0
      rw [map_sum]
      have hterm : ∀ k : Fin (e w), mkW w (algebraMap L S (c k) * π w ^ k.1) =
          c k • mkW w (π w ^ k.1) := fun k => by
        rw [← Algebra.smul_def]; exact map_smul (mkW w) (c k) (π w ^ k.1)
      simp_rw [hterm]; exact hc
    have hsum_mem1 : ∑ k : Fin (e w), algebraMap L S (c k) * π w ^ k.1 ∈ W w ^ (i0 + 1) :=
      Ideal.pow_le_pow_right hi0 hsum_mem
    have hrest_mem : ∑ k ∈ Finset.univ.erase (⟨i0, hi0⟩ : Fin (e w)),
        algebraMap L S (c k) * π w ^ k.1 ∈ W w ^ (i0 + 1) := by
      refine Ideal.sum_mem _ fun k hk => ?_
      have hkne : k ≠ ⟨i0, hi0⟩ := (Finset.mem_erase.mp hk).1
      rcases lt_or_gt_of_ne (fun h => hkne (Fin.ext h)) with hlt | hgt
      · rw [hlt0 k hlt, map_zero, zero_mul]; exact Ideal.zero_mem _
      · have hle : i0 + 1 ≤ k.1 := hgt
        have hpk : π w ^ k.1 ∈ W w ^ (i0 + 1) := by
          rw [← hπ w, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
          exact ⟨π w ^ (k.1 - (i0 + 1)), by rw [← pow_add, Nat.add_sub_of_le hle]⟩
        exact (W w ^ (i0 + 1)).mul_mem_left _ hpk
    have hlead_mem : algebraMap L S (c ⟨i0, hi0⟩) * π w ^ i0 ∈ W w ^ (i0 + 1) := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k : Fin (e w) => algebraMap L S (c k) * π w ^ k.1) (Finset.mem_univ (⟨i0, hi0⟩ : Fin (e w)))
      have hdiff : algebraMap L S (c ⟨i0, hi0⟩) * π w ^ i0 =
          (∑ k : Fin (e w), algebraMap L S (c k) * π w ^ k.1) -
            ∑ k ∈ Finset.univ.erase (⟨i0, hi0⟩ : Fin (e w)), algebraMap L S (c k) * π w ^ k.1 := by
        linear_combination hsplit
      rw [hdiff]
      exact (W w ^ (i0 + 1)).sub_mem hsum_mem1 hrest_mem
    rw [← hπ w, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hlead_mem
    rcases hlead_mem with ⟨z, hz⟩
    have hcancel : algebraMap L S (c ⟨i0, hi0⟩) = π w * z := by
      have h1 : algebraMap L S (c ⟨i0, hi0⟩) * π w ^ i0 = (π w * z) * π w ^ i0 := by
        rw [hz, pow_succ]; ring
      exact mul_right_cancel₀ (pow_ne_zero i0 (hπ_ne w)) h1
    have hc_in_W : algebraMap L S (c ⟨i0, hi0⟩) ∈ W w := by
      rw [hcancel, ← hπ w, Ideal.mem_span_singleton]; exact ⟨z, rfl⟩
    have hc_zero : c ⟨i0, hi0⟩ = 0 := by
      have h1 : φ w (algebraMap L S (c ⟨i0, hi0⟩)) = 0 := by
        rw [← RingHom.mem_ker]; change algebraMap L S (c ⟨i0, hi0⟩) ∈ RingHom.ker (φ w).toRingHom
        rwa [hφ_ker w]
      rwa [AlgHom.commutes] at h1
    exact hc0 hc_zero
  let bW : ∀ w : ιW, Module.Basis (Fin (e w)) L (Qw w) := fun w =>
    Module.Basis.mk (hlind_w w) (by rw [hspan_w w])
  -- Step 4: Combine into global basis `BQ` of `Q` indexed by `RamIdx ιW e`.
  let BQ : Module.Basis (RamIdx ιW e) L Q := (Pi.basis bW).reindex (ramIdxEquivSigma ιW e).symm
  have hcard_idx : Fintype.card (RamIdx ιW e) = 3 := by
    rw [Fintype.card_congr (ramIdxEquivSigma ιW e), Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hsum_e
  have hfin_Q : Module.finrank L Q = 3 := by
    rw [Module.finrank_eq_card_basis BQ, hcard_idx]
  have : FiniteDimensional L Q := Module.Finite.of_basis BQ
  -- Step 5: `bu j := Φ (b j)` is an `L`-basis of `Q` with matrix `M.map redR`!
  let M : Matrix (Fin 3) (Fin 3) R := Algebra.leftMulMatrix b a
  let uVec : Fin 3 → Q := fun j => Φ (b j)
  let f_u : (Fin 3 → L) →ₗ[L] Q :=
    { toFun := fun c => ∑ j : Fin 3, c j • uVec j
      map_add' := fun c1 c2 => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  have hfu_surj : Function.Surjective f_u := by
    intro y
    rcases hΦ_surj y with ⟨x, rfl⟩
    refine ⟨fun j => redR (b.repr x j), ?_⟩
    have hx_eq : x = ∑ j : Fin 3, b.repr x j • b j := (b.sum_repr x).symm
    change ∑ j : Fin 3, redR (b.repr x j) • uVec j = Φ x
    conv_rhs => rw [hx_eq, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change redR (b.repr x j) • Φ (b j) = Φ (b.repr x j • b j)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hΦ_alg]
  have hfu_inj : Function.Injective f_u :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f_u)
      (by rw [Module.finrank_fin_fun, hfin_Q])).mpr hfu_surj
  let e_u : (Fin 3 → L) ≃ₗ[L] Q := LinearEquiv.ofBijective f_u ⟨hfu_inj, hfu_surj⟩
  let eStd := Pi.basisFun L (Fin 3)
  let bu : Module.Basis (Fin 3) L Q := eStd.map e_u
  have hbu_apply : ∀ j : Fin 3, bu j = uVec j := fun j => by
    change ∑ i : Fin 3, (Pi.basisFun L (Fin 3) j i) • uVec i = uVec j
    rw [Finset.sum_eq_single j]
    · simp [Pi.basisFun_apply]
    · intro i _ hij; simp [Pi.basisFun_apply, Pi.single_eq_of_ne hij]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hmat_eq : LinearMap.toMatrix bu bu (LinearMap.mulLeft L (Φ a)) = M.map redR := by
    ext i j
    have hmul_b : a * b j = ∑ i' : Fin 3, M i' j • b i' := by
      simpa only [M, Algebra.leftMulMatrix_eq_repr_mul] using (b.sum_repr (a * b j)).symm
    have hmul_u : Φ a * bu j = ∑ i' : Fin 3, redR (M i' j) • bu i' := by
      rw [hbu_apply j]
      change Φ a * Φ (b j) = _
      rw [← map_mul, hmul_b, map_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [hbu_apply i', Algebra.smul_def, map_mul, hΦ_alg, Algebra.smul_def]
    rw [LinearMap.toMatrix_apply]
    change bu.repr (Φ a * bu j) i = redR (M i j)
    rw [hmul_u, map_sum, finsupp_sum_apply_fin3_wp, Finset.sum_eq_single i]
    · simp [bu.repr_self]
    · intro i' _ hi'; simp [bu.repr_self, hi']
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  -- Step 6: Compute `det (mulLeft L (Φ a))` in the global basis `BQ` via `det_of_isLowerTriangular`!
  let ordW : ιW ≃ Fin (Fintype.card ιW) := Fintype.equivFin ιW
  let key : RamIdx ιW e → Fin (Fintype.card ιW) ×ₗ ℕ := fun p => toLex (ordW p.1, p.2.1)
  have hkey_inj : Function.Injective key := fun p1 p2 h => by
    have hpair : (ordW p1.1, p1.2.1) = (ordW p2.1, p2.2.1) := toLex.injective h
    have hw : p1.1 = p2.1 := ordW.injective (congrArg Prod.fst hpair)
    rcases p1 with ⟨w1, k1⟩; rcases p2 with ⟨w2, k2⟩
    dsimp only at hw hpair; subst hw
    congr 1; exact Fin.ext (congrArg Prod.snd hpair)
  let _ : LinearOrder (RamIdx ιW e) := LinearOrder.lift' key hkey_inj
  let T : Matrix (RamIdx ιW e) (RamIdx ιW e) L :=
    LinearMap.toMatrix BQ BQ (LinearMap.mulLeft L (Φ a))
  have htail_repr : ∀ (w : ιW) (j : ℕ) (x : Qw w), x ∈ tailSpan w j →
      ∀ k : Fin (e w), k.1 < j → (bW w).repr x k = 0 := by
    intro w j x hx
    refine Submodule.span_induction (p := fun y _ => ∀ k : Fin (e w), k.1 < j → (bW w).repr y k = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨m, rfl⟩ k hk
      by_cases hjm : j ≤ m.1
      · simp only [hjm, ↓reduceIte]
        have hmk : m ≠ k := fun h => by subst h; omega
        have hbm : mkW w (π w ^ m.1) = bW w m := (Module.Basis.coe_mk (hlind_w w) _ ▸ rfl)
        rw [hbm, (bW w).repr_self, Finsupp.single_eq_of_ne hmk.symm]
      · simp [hjm]
    · intro k _; simp
    · intro y1 y2 _ _ hy1 hy2 k hk; rw [map_add, Finsupp.add_apply, hy1 k hk, hy2 k hk, add_zero]
    · intro r y _ hy k hk; rw [map_smul, Finsupp.smul_apply, hy k hk, smul_zero]
  have hT_entry : ∀ (p q : RamIdx ιW e),
      (p.1 ≠ q.1 → T p q = 0) ∧
      (p.1 = q.1 → p.2.1 < q.2.1 → T p q = 0) ∧
      (p = q → T p q = φ p.1 a) := by
    intro p q
    have hmul_q : Φ a * BQ q = Pi.single q.1 (mkW q.1 (a * π q.1 ^ q.2.1)) := by
      funext w
      change Φ a w * BQ q w = Pi.single q.1 (mkW q.1 (a * π q.1 ^ q.2.1)) w
      have hBQ : BQ q = Pi.single q.1 (bW q.1 q.2) := by
        simp [BQ, ramIdxEquivSigma, Pi.basis_apply]
      rw [hBQ]
      by_cases hw : w = q.1
      · subst hw
        simp only [Pi.single_eq_same]
        have hbq : bW q.1 q.2 = mkW q.1 (π q.1 ^ q.2.1) := by simp [bW]
        rw [hbq]; change mkW q.1 a * mkW q.1 (π q.1 ^ q.2.1) = mkW q.1 (a * π q.1 ^ q.2.1); rw [map_mul]
      · simp [Pi.single_eq_of_ne hw]
    have hT_eq : T p q = (bW p.1).repr ((Φ a * BQ q) p.1) p.2 := by
      dsimp only [T]
      rw [LinearMap.toMatrix_apply]
      change (BQ.repr (Φ a * BQ q)) p = _
      change ((Pi.basis bW).repr (Φ a * BQ q)) ⟨p.1, p.2⟩ = _
      exact Pi.basis_repr bW (Φ a * BQ q) ⟨p.1, p.2⟩
    rw [hT_eq, hmul_q]
    refine ⟨fun hne => by simp [Pi.single_eq_of_ne hne], ?_, ?_⟩
    · rcases p with ⟨w1, k1⟩; rcases q with ⟨w2, k2⟩
      dsimp only; intro hw hlt; subst hw
      simp only [Pi.single_eq_same]
      have ha_sub : a - algebraMap L S (φ w1 a) ∈ W w1 := by
        rw [← hφ_ker w1, RingHom.mem_ker]
        change φ w1 (a - algebraMap L S (φ w1 a)) = 0
        rw [map_sub, AlgHom.commutes]; exact sub_self _
      rw [← hπ w1, Ideal.mem_span_singleton] at ha_sub
      rcases ha_sub with ⟨r, hr⟩
      have hdecomp : a * π w1 ^ k2.1 = algebraMap L S (φ w1 a) * π w1 ^ k2.1 + π w1 ^ (k2.1 + 1) * r := by
        have ha_eq : a = algebraMap L S (φ w1 a) + π w1 * r := by linear_combination hr
        conv_lhs => rw [ha_eq]
        rw [pow_succ]; ring
      rw [hdecomp, map_add, map_add, Finsupp.add_apply]
      have h1 : (bW w1).repr (mkW w1 (algebraMap L S (φ w1 a) * π w1 ^ k2.1)) k1 = 0 := by
        have hsm : mkW w1 (algebraMap L S (φ w1 a) * π w1 ^ k2.1) = φ w1 a • bW w1 k2 := by
          rw [← Algebra.smul_def, map_smul]; simp [bW]
        rw [hsm, map_smul, Finsupp.smul_apply, (bW w1).repr_self,
          Finsupp.single_eq_of_ne (fun h => by subst h; omega), smul_zero]
      have h2 : (bW w1).repr (mkW w1 (π w1 ^ (k2.1 + 1) * r)) k1 = 0 := by
        refine htail_repr w1 (k2.1 + 1) _ ?_ k1 (by omega)
        refine hmem_tail w1 (e w1 - (k2.1 + 1)) (k2.1 + 1) (by omega) _ ?_
        rw [← hπ w1, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact ⟨r, rfl⟩
      rw [h1, h2, add_zero]
    · intro hpq; subst hpq
      simp only [Pi.single_eq_same]
      have ha_sub : a - algebraMap L S (φ p.1 a) ∈ W p.1 := by
        rw [← hφ_ker p.1, RingHom.mem_ker]
        change φ p.1 (a - algebraMap L S (φ p.1 a)) = 0
        rw [map_sub, AlgHom.commutes]; exact sub_self _
      rw [← hπ p.1, Ideal.mem_span_singleton] at ha_sub
      rcases ha_sub with ⟨r, hr⟩
      have hdecomp : a * π p.1 ^ p.2.1 = algebraMap L S (φ p.1 a) * π p.1 ^ p.2.1 + π p.1 ^ (p.2.1 + 1) * r := by
        have ha_eq : a = algebraMap L S (φ p.1 a) + π p.1 * r := by linear_combination hr
        conv_lhs => rw [ha_eq]
        rw [pow_succ]; ring
      rw [hdecomp, map_add, map_add, Finsupp.add_apply]
      have h1 : (bW p.1).repr (mkW p.1 (algebraMap L S (φ p.1 a) * π p.1 ^ p.2.1)) p.2 = φ p.1 a := by
        have hsm : mkW p.1 (algebraMap L S (φ p.1 a) * π p.1 ^ p.2.1) = φ p.1 a • bW p.1 p.2 := by
          rw [← Algebra.smul_def, map_smul]; simp [bW]
        rw [hsm, map_smul, Finsupp.smul_apply, (bW p.1).repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      have h2 : (bW p.1).repr (mkW p.1 (π p.1 ^ (p.2.1 + 1) * r)) p.2 = 0 := by
        refine htail_repr p.1 (p.2.1 + 1) _ ?_ p.2 (by omega)
        refine hmem_tail p.1 (e p.1 - (p.2.1 + 1)) (p.2.1 + 1) (by omega) _ ?_
        rw [← hπ p.1, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact ⟨r, rfl⟩
      rw [h1, h2, add_zero]
  have hT_lower : T.IsLowerTriangular := by
    intro p q hlt
    have hlt' : p < q := hlt
    by_cases hw : p.1 = q.1
    · have hk_lt : p.2.1 < q.2.1 := by
        change key p < key q at hlt'
        rw [Prod.Lex.lt_iff] at hlt'
        rcases hlt' with h1 | ⟨_, h2⟩
        · change ordW p.1 < ordW q.1 at h1
          rw [hw] at h1
          exact absurd h1 (lt_irrefl _)
        · exact h2
      exact (hT_entry p q).2.1 hw hk_lt
    · exact (hT_entry p q).1 hw
  have hdetT : T.det = ∏ w : ιW, (φ w a) ^ (e w) := by
    rw [Matrix.det_of_isLowerTriangular T hT_lower]
    have hdiag : ∀ p : RamIdx ιW e, T p p = φ p.1 a := fun p => (hT_entry p p).2.2 rfl
    simp_rw [hdiag]
    rw [← Equiv.prod_comp (ramIdxEquivSigma ιW e).symm]
    change ∏ p : Σ w : ιW, Fin (e w), φ p.1 a = _
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun w _ => ?_
    simp [Finset.prod_const]
  change redR.toRingHom M.det = ∏ w : ιW, (φ w a) ^ (e w)
  rw [RingHom.map_det redR.toRingHom M]
  change (M.map redR).det = ∏ w : ιW, (φ w a) ^ (e w)
  rw [← hmat_eq, LinearMap.det_toMatrix, ← LinearMap.det_toMatrix BQ]
  exact hdetT

private lemma mem_support_T2Place_t2Proj2Place {F : Type*} [Field F] [CharZero F]
    (v : Place F) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    t2Proj2Place v W ∈ (T2Place v).support := by
  rw [Finsupp.mem_support_iff]
  have hpos : 0 < T2Place v (t2Proj2Place v W) := by
    simp only [T2Place]
    have hsum_apply : ∀ (T : Finset (IsDedekindDomain.HeightOneSpectrum (t2IntRing v)))
        (f : IsDedekindDomain.HeightOneSpectrum (t2IntRing v) → Stage2.Div F) (u : Place F),
        (∑ i ∈ T, f i) u = ∑ i ∈ T, f i u := fun T f u => by
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hsum_apply]
    refine Finset.sum_pos' (fun W' _ => ?_) ⟨W, Finset.mem_univ W, ?_⟩
    · rw [Finsupp.smul_apply, smul_eq_mul]
      by_cases h : (t2SwapPair ⟨v, W'⟩).1 = t2Proj2Place v W
      · have hs : (Finsupp.single (t2SwapPair ⟨v, W'⟩).1 (1 : ℤ)) (t2Proj2Place v W) = 1 := by
          rw [h, Finsupp.single_eq_same]
        rw [hs, mul_one]; exact Nat.cast_nonneg _
      · rw [Finsupp.single_eq_of_ne (Ne.symm h), mul_zero]
    · rw [Finsupp.smul_apply, smul_eq_mul]
      change 0 < ((t2InertiaDeg _ _ * t2RamIdx v W : ℕ) : ℤ) *
        (Finsupp.single (t2Proj2Place v W) (1 : ℤ)) (t2Proj2Place v W)
      rw [Finsupp.single_eq_same, mul_one]
      exact Nat.cast_pos.mpr (Nat.mul_pos (t2InertiaDeg_pos _ _) (t2RamIdx_pos v W))
  omega

private lemma det_leftMulMatrix_eq_intNorm_t2 {L : Type*} [Field L] [CharZero L]
    (v : Place L) (b : Module.Basis (Fin 3) (placeValRing v) (t2IntRing v)) (a : t2IntRing v) :
    (Algebra.leftMulMatrix b a).det = Algebra.intNorm (placeValRing v) (t2IntRing v) a := by
  let R := placeValRing v
  let S := t2IntRing v
  let M := Algebra.leftMulMatrix b a
  have h1 : (M.det : R).val = Algebra.norm (QfFuncField L) a.val := by
    let hb_ext : Module.Basis (Fin 3) (QfFuncField L) (T2FuncField L) :=
      b.localizationLocalization (QfFuncField L) (nonZeroDivisors R) (T2FuncField L)
    have hnorm := Algebra.norm_eq_matrix_det hb_ext a.val
    have hmat_ext : Algebra.leftMulMatrix hb_ext a.val = M.map (algebraMap R (QfFuncField L)) := by
      ext i j
      rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply]
      have hmul_b : a * b j = ∑ i' : Fin 3, M i' j • b i' := by
        simpa only [M, Algebra.leftMulMatrix_eq_repr_mul] using (b.sum_repr (a * b j)).symm
      have hmul_K : a.val * hb_ext j = ∑ i' : Fin 3, algebraMap R (QfFuncField L) (M i' j) • hb_ext i' := by
        have hval := congrArg Subtype.val hmul_b
        change a.val * (b j).val = (∑ i' : Fin 3, M i' j • b i').val at hval
        rw [Fin.sum_univ_three] at hval ⊢
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Algebra.smul_def] at hval
        simp only [hb_ext, Module.Basis.localizationLocalization_apply, Algebra.smul_def]
        exact hval
      rw [hmul_K, map_sum, finsupp_sum_apply_fin3_wp, Finset.sum_eq_single i]
      · simp [hb_ext.repr_self]
      · intro i' _ hi'; simp [hb_ext.repr_self, hi']
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hnorm, hmat_ext]
    exact (RingHom.map_det (algebraMap R (QfFuncField L)) M).symm
  exact Subtype.ext (h1.trans (Algebra.algebraMap_intNorm (A := R) (K := QfFuncField L) (L := T2FuncField L) (B := S) a).symm)

private lemma res_t2IntRing_eq_normRes_proj2 {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (v : Place L) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v))
    (g : (QfFuncField L)ˣ) (hg : ordAt (t2Proj2Place v W) g = 0)
    (a : t2IntRing v) (ha_val : a.val = t2Proj2 L g.val)
    (φW : t2IntRing v →ₐ[L] L) (hφW : RingHom.ker φW.toRingHom = W.asIdeal) :
    φW a = normRes (t2Proj2Place v W) g.val := by
  let S := t2IntRing v
  let cW := φW a
  have ha_sub : a - algebraMap L S cW ∈ W.asIdeal := by
    rw [← hφW, RingHom.mem_ker]
    change φW (a - algebraMap L S (φW a)) = 0
    rw [map_sub, AlgHom.commutes]; exact sub_self _
  have hdiff_sub : g.val - algebraMap L (QfFuncField L) cW = 0 ∨
      ∃ h : g.val - algebraMap L (QfFuncField L) cW ≠ 0,
        0 < ordAt (t2Proj2Place v W) (Units.mk0 _ h) := by
    by_cases h0 : g.val - algebraMap L (QfFuncField L) cW = 0
    · exact Or.inl h0
    · right; refine ⟨h0, ?_⟩
      have hneW : a - algebraMap L S cW ≠ 0 := by
        intro ha0
        have h1 : t2Proj2 L (g.val - algebraMap L (QfFuncField L) cW) = 0 := by
          rw [map_sub, (t2Proj2 L).commutes, ← ha_val]
          exact congrArg Subtype.val ha0
        exact h0 ((t2Proj2 L).injective (by
          change t2Proj2 L (g.val - algebraMap L (QfFuncField L) cW) = t2Proj2 L 0
          rw [h1, map_zero]))
      have hposW : 0 < t2OrdAt v W (t2Proj2U L (Units.mk0 _ h0)) := by
        have hu : t2Proj2U L (Units.mk0 _ h0) =
            Units.mk0 (a - algebraMap L S cW).val (fun hz => hneW (Subtype.ext hz)) := by
          ext
          change t2Proj2 L (g.val - algebraMap L (QfFuncField L) cW) = a.val - algebraMap L (T2FuncField L) cW
          rw [map_sub, (t2Proj2 L).commutes, ha_val]
        rw [hu, t2OrdAt_val v W hneW]
        have hfin : FiniteMultiplicity W.asIdeal (Ideal.span ({a - algebraMap L S cW} : Set S)) :=
          FiniteMultiplicity.of_prime_left W.prime (mt Ideal.span_singleton_eq_bot.mp hneW)
        have hge1 : 1 ≤ multiplicity W.asIdeal (Ideal.span ({a - algebraMap L S cW} : Set S)) := by
          rw [← hfin.pow_dvd_iff_le_multiplicity, pow_one, Ideal.dvd_iff_le,
            Ideal.span_singleton_le_iff_mem]
          exact ha_sub
        omega
      rw [t2OrdAt_t2Proj2] at hposW
      have he_pos : (0 : ℤ) < (t2Proj2RamIdx v W : ℤ) := Nat.cast_pos.mpr (t2Proj2RamIdx_pos v W)
      nlinarith
  rcases hdiff_sub with h0 | ⟨hd_ne, hd_pos⟩
  · have hg_eq : g.val = algebraMap L (QfFuncField L) cW := sub_eq_zero.mp h0
    rw [hg_eq, normRes_const, placeDeg_eq_one_of_isAlgClosed, pow_one]
  · have hcW_ne : cW ≠ 0 := by
      intro hc0
      have hu : Units.mk0 (g.val - algebraMap L (QfFuncField L) cW) hd_ne = g :=
        Units.ext (by change g.val - algebraMap L (QfFuncField L) cW = g.val; rw [hc0, map_zero, sub_zero])
      rw [hu, hg] at hd_pos; omega
    have hcK : algebraMap L (QfFuncField L) cW ≠ 0 :=
      fun h0 => hcW_ne ((algebraMap L (QfFuncField L)).injective (by rwa [map_zero]))
    have hord_c : ordAt (t2Proj2Place v W) (Units.mk0 (algebraMap L (QfFuncField L) cW) hcK) = 0 :=
      ordAt_const (t2Proj2Place v W) hcW_ne
    obtain ⟨_, _, hres⟩ := normRes_add_of_ord_pos (t2Proj2Place v W) hord_c hd_pos
    dsimp only [Units.val_mk0] at hres
    have hsum : algebraMap L (QfFuncField L) cW + (g.val - algebraMap L (QfFuncField L) cW) = g.val := by
      ring
    rw [hsum, normRes_const, placeDeg_eq_one_of_isAlgClosed, pow_one] at hres
    exact hres.symm

private lemma evalDiv_T2Place_eq_prod {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (v : Place L) (g : (QfFuncField L)ˣ)
    (hg_W : ∀ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v), ordAt (t2Proj2Place v W) g = 0) :
    evalDiv g (T2Place v) =
      ∏ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
        (normRes (t2Proj2Place v W) g.val) ^ (t2RamIdx v W) := by
  let S := t2IntRing v
  have hT2_eq : T2Place v = ∑ W : IsDedekindDomain.HeightOneSpectrum S,
      Finsupp.single (t2Proj2Place v W) (t2RamIdx v W : ℤ) := by
    simp only [T2Place]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [t2InertiaDeg_eq_one_of_isAlgClosed, one_mul]
    ext u; by_cases hu : u = t2Proj2Place v W <;> simp [t2SwapPair, hu]
  rw [hT2_eq]
  have hprod_sum : ∀ (T : Finset (IsDedekindDomain.HeightOneSpectrum S)),
      evalDiv g (∑ W ∈ T, Finsupp.single (t2Proj2Place v W) (t2RamIdx v W : ℤ)) =
        ∏ W ∈ T, (normRes (t2Proj2Place v W) g.val) ^ (t2RamIdx v W) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [evalDiv_zero]
    | insert W s hW ih =>
      rw [Finset.sum_insert hW, Finset.prod_insert hW, evalDiv_add g]
      · rw [evalDiv_single, zpow_natCast, ih]
      · intro u hu
        have huW : u = t2Proj2Place v W := by
          by_contra hne
          exact (Finsupp.mem_support_iff.mp hu) (Finsupp.single_eq_of_ne hne)
        rw [huW]; exact hg_W W
      · intro u hu
        have hex : ∃ W' ∈ s, u = t2Proj2Place v W' := by
          by_contra hall; push Not at hall
          apply Finsupp.mem_support_iff.mp hu
          have hsum_apply : ∀ (U : Finset (IsDedekindDomain.HeightOneSpectrum S))
              (f : IsDedekindDomain.HeightOneSpectrum S → Stage2.Div L) (p : Place L),
              (∑ i ∈ U, f i) p = ∑ i ∈ U, f i p := fun U f p => by
            induction U using Finset.induction_on with
            | empty => simp
            | insert a t ha _ => simp [Finset.sum_insert ha]
          rw [hsum_apply]
          exact Finset.sum_eq_zero fun W' hW' => Finsupp.single_eq_of_ne (hall W' hW')
        rcases hex with ⟨W', _, rfl⟩
        exact hg_W W'
  exact hprod_sum Finset.univ

private lemma normRes_intNorm_eq_redR {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (v : Place L) (g : (QfFuncField L)ˣ)
    (a : t2IntRing v) (ha : a.val = t2Proj2 L g.val)
    (redR : placeValRing v →ₐ[L] L)
    (hredR_ker : RingHom.ker redR.toRingHom = IsLocalRing.maximalIdeal (placeValRing v))
    (hred_ne : redR (Algebra.intNorm (placeValRing v) (t2IntRing v) a) ≠ 0) :
    normRes v (t2Norm L g).val = redR (Algebra.intNorm (placeValRing v) (t2IntRing v) a) := by
  let R := placeValRing v
  let S := t2IntRing v
  let nR : R := Algebra.intNorm R S a
  have hnR_val : nR.val = (t2Norm L g).val := by
    rw [t2Norm_val, ← ha]
    exact Algebra.algebraMap_intNorm (A := R) (K := QfFuncField L) (L := T2FuncField L) (B := S) a
  have hsub_mR : nR - algebraMap L R (redR nR) ∈ IsLocalRing.maximalIdeal R := by
    rw [← hredR_ker, RingHom.mem_ker]; change redR (nR - algebraMap L R (redR nR)) = 0
    rw [map_sub, AlgHom.commutes]; exact sub_self _
  rcases (mem_maximalIdeal_placeValRing_iff v _).mp hsub_mR with h0 | ⟨hd_ne, hd_pos⟩
  · have heq : (t2Norm L g).val = algebraMap L (QfFuncField L) (redR nR) := by
      rw [← hnR_val]; exact sub_eq_zero.mp h0
    rw [heq, normRes_const, placeDeg_eq_one_of_isAlgClosed, pow_one]
  · have hrcK : algebraMap L (QfFuncField L) (redR nR) ≠ 0 :=
      fun h0 => hred_ne ((algebraMap L (QfFuncField L)).injective (by rwa [map_zero]))
    have hord_c : ordAt v (Units.mk0 (algebraMap L (QfFuncField L) (redR nR)) hrcK) = 0 :=
      ordAt_const v hred_ne
    obtain ⟨_, _, hres⟩ := normRes_add_of_ord_pos v hord_c hd_pos
    dsimp only [Units.val_mk0] at hres
    change normRes v (algebraMap L (QfFuncField L) (redR nR) +
      (nR.val - algebraMap L (QfFuncField L) (redR nR))) = _ at hres
    have hsum : algebraMap L (QfFuncField L) (redR nR) + (nR.val - algebraMap L (QfFuncField L) (redR nR)) =
        (t2Norm L g).val := by rw [hnR_val]; ring
    rw [hsum, normRes_const, placeDeg_eq_one_of_isAlgClosed, pow_one] at hres
    exact hres

private lemma exists_t2IntRing_basis_fin3 {L : Type*} [Field L] [CharZero L] (v : Place L) :
    Nonempty (Module.Basis (Fin 3) (placeValRing v) (t2IntRing v)) := by
  have hrank3 : Module.finrank (placeValRing v) (t2IntRing v) = 3 := by
    rw [← IsFractionRing.finrank_eq (placeValRing v) (QfFuncField L) (t2IntRing v) (T2FuncField L),
      finrank_T2FuncField]
  let b0 := Module.Free.chooseBasis (placeValRing v) (t2IntRing v)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex (placeValRing v) (t2IntRing v)) = 3 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrank3]
  exact ⟨b0.reindex (Fintype.equivFinOfCardEq hcard)⟩

private lemma mem_t2IntRing_of_ordAt_proj2_zero {L : Type*} [Field L] [CharZero L]
    (v : Place L) (g : (QfFuncField L)ˣ)
    (hg_W : ∀ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v), ordAt (t2Proj2Place v W) g = 0) :
    ∃ a : t2IntRing v, a.val = t2Proj2 L g.val := by
  have hval_le : ∀ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
      W.valuation (T2FuncField L) (t2Proj2 L g.val) ≤ 1 := fun W => by
    have hord0 : t2OrdAt v W (t2Proj2U L g) = 0 := by
      rw [t2OrdAt_t2Proj2, hg_W W, mul_zero]
    have hne_v : W.valuation (T2FuncField L) (t2Proj2 L g.val) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (t2Proj2U L g).ne_zero
    rw [← WithZero.exp_log hne_v, ← WithZero.exp_zero, WithZero.exp_le_exp]
    change -(WithZero.log (W.valuation (T2FuncField L) (t2Proj2 L g.val))) = 0 at hord0
    omega
  exact IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := t2IntRing v) (K := T2FuncField L) _ hval_le

private lemma maximalIdeal_map_le_t2Prime_pow {L : Type*} [Field L] [CharZero L]
    (v : Place L) (W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) :
    Ideal.map (algebraMap (placeValRing v) (t2IntRing v))
      (IsLocalRing.maximalIdeal (placeValRing v)) ≤ W.asIdeal ^ t2RamIdx v W := by
  let R := placeValRing v
  let S := t2IntRing v
  let mR : Ideal R := IsLocalRing.maximalIdeal R
  have hm_ne : mR ≠ ⊥ := IsDiscreteValuationRing.not_a_field R
  obtain ⟨r, hr_mem, hr0⟩ : ∃ r ∈ mR, r ≠ 0 := by
    by_contra h; push Not at h
    exact hm_ne (eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr (h x hx))
  have hmap_ne : Ideal.map (algebraMap R S) mR ≠ ⊥ := fun hbot => by
    have h0 : algebraMap R S r = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem _ hr_mem)
    exact hr0 ((faithfulSMul_iff_algebraMap_injective R S).mp inferInstance (by rwa [map_zero]))
  have hfin : FiniteMultiplicity W.asIdeal (Ideal.map (algebraMap R S) mR) :=
    FiniteMultiplicity.of_prime_left W.prime hmap_ne
  exact Ideal.dvd_iff_le.mp (hfin.pow_dvd_iff_le_multiplicity.mpr le_rfl)

private lemma redR_intNorm_eq_prod_t2 {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (v : Place L) (a : t2IntRing v)
    (redR : placeValRing v →ₐ[L] L)
    (hredR_ker : RingHom.ker redR.toRingHom = IsLocalRing.maximalIdeal (placeValRing v))
    (φW : IsDedekindDomain.HeightOneSpectrum (t2IntRing v) → t2IntRing v →ₐ[L] L)
    (hφW : ∀ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v), RingHom.ker (φW W).toRingHom = W.asIdeal) :
    redR (Algebra.intNorm (placeValRing v) (t2IntRing v) a) =
      ∏ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v), (φW W a) ^ (t2RamIdx v W) := by
  choose π hπ using fun W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v) =>
    exists_principal_gen_t2Prime v W
  have hπ_ne : ∀ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v), π W ≠ 0 := fun W h0 =>
    W.ne_bot (by rw [← hπ W, h0, Ideal.span_singleton_zero])
  obtain ⟨b⟩ := exists_t2IntRing_basis_fin3 v
  have h1 : ∀ W1 W2 : IsDedekindDomain.HeightOneSpectrum (t2IntRing v), W1 ≠ W2 →
      IsCoprime (W1.asIdeal ^ t2RamIdx v W1) (W2.asIdeal ^ t2RamIdx v W2) :=
    fun W1 W2 h => coprime_pow_t2Primes v h (t2RamIdx v W1) (t2RamIdx v W2)
  have h2 := maximalIdeal_map_le_t2Prime_pow v
  have hdet := @redR_det_eq_prod_of_ramified L (placeValRing v) (t2IntRing v)
    (IsDedekindDomain.HeightOneSpectrum (t2IntRing v)) _ _ _ _ _ _ _ _ _ _
    (IsLocalRing.maximalIdeal (placeValRing v))
    (fun W => W.asIdeal) (t2RamIdx v) π hπ hπ_ne
    (sum_t2RamIdx_eq_three v) h1 h2 redR hredR_ker φW hφW b a
  rwa [det_leftMulMatrix_eq_intNorm_t2 v b a] at hdet

/-- **Universal Norm-Residue Formula (Ramified OR Unramified!)**:
Over ANY algebraically closed characteristic-0 field `L`, for EVERY place `v : Place L` and EVERY
`g : (QfFuncField L)ˣ` regular on `(T2Place v).support`,
`normRes v (t2Norm L g).val = evalDiv g (T2Place v)`. -/
theorem normRes_t2Norm_eq_evalDiv_T2Place {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (v : Place L) (g : (QfFuncField L)ˣ)
    (hg : ∀ w ∈ (T2Place v).support, ordAt w g = 0) :
    normRes v (t2Norm L g).val = evalDiv g (T2Place v) := by
  have hg_W : ∀ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v), ordAt (t2Proj2Place v W) g = 0 :=
    fun W => hg _ (mem_support_T2Place_t2Proj2Place v W)
  obtain ⟨a, ha⟩ := mem_t2IntRing_of_ordAt_proj2_zero v g hg_W
  have hres_ex : ∀ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
      ∃ φW : t2IntRing v →ₐ[L] L, RingHom.ker φW.toRingHom = W.asIdeal := fun W =>
    exists_res_algHom_wp W.asIdeal
      (Ring.DimensionLEOne.maximalOfPrime W.ne_bot W.isPrime)
      (by rw [finrank_t2IntRing_quot, placeDeg_eq_one_of_isAlgClosed v,
        t2InertiaDeg_eq_one_of_isAlgClosed v W, mul_one])
  choose φW hφW using hres_ex
  have hcW_eq : ∀ W : IsDedekindDomain.HeightOneSpectrum (t2IntRing v),
      φW W a = normRes (t2Proj2Place v W) g.val := fun W =>
    res_t2IntRing_eq_normRes_proj2 v W g (hg_W W) a ha (φW W) (hφW W)
  obtain ⟨redR, hredR_ker⟩ := exists_res_algHom_wp (IsLocalRing.maximalIdeal (placeValRing v)) inferInstance
    (by rw [finrank_placeValRing_quot, placeDeg_eq_one_of_isAlgClosed v])
  have hdet_eq := redR_intNorm_eq_prod_t2 v a redR hredR_ker φW hφW
  have hprod_ne : redR (Algebra.intNorm (placeValRing v) (t2IntRing v) a) ≠ 0 := by
    rw [hdet_eq]
    refine Finset.prod_ne_zero_iff.mpr fun W _ => pow_ne_zero _ ?_
    rw [hcW_eq W]; exact normRes_ne_zero (t2Proj2Place v W) (hg_W W)
  rw [normRes_intNorm_eq_redR v g a ha redR hredR_ker hprod_ne, hdet_eq,
    evalDiv_T2Place_eq_prod v g hg_W]
  refine Finset.prod_congr rfl fun W _ => by rw [hcW_eq W]

/-! ## Section 2: `T₂`-Adjunction on `C₁ - C₂` and General Base-Change of `evalDiv` -/

/-- General `evalDiv (t2Norm L g) D = evalDiv g (T2Div D)` over any algebraically closed char-0 `L`. -/
theorem evalDiv_t2Norm_eq_evalDiv_T2Div {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (g : (QfFuncField L)ˣ) (D : Stage2.Div L)
    (hg : ∀ v ∈ D.support, ∀ w ∈ (T2Place v).support, ordAt w g = 0) :
    evalDiv (t2Norm L g) D = evalDiv g (T2Div D) := by
  have hrepr : D = ∑ v ∈ D.support, Finsupp.single v (D v) := (Finsupp.sum_single D).symm
  have hord_norm : ∀ v ∈ D.support, ordAt v (t2Norm L g) = 0 := fun v hv => by
    have h1 := congrFun (congrArg DFunLike.coe (T2Div_divFuncRaw g)) v
    rw [divFuncRaw_apply, T2Div_apply] at h1
    rw [← h1]
    refine Finset.sum_eq_zero fun W _ => ?_
    rw [divFuncRaw_apply, hg v hv _ (mem_support_T2Place_t2Proj2Place v W), mul_zero]
  have hsum_eval : ∀ (T : Finset (Place L)), T ⊆ D.support →
      evalDiv (t2Norm L g) (∑ v ∈ T, Finsupp.single v (D v)) =
        evalDiv g (T2Div (∑ v ∈ T, Finsupp.single v (D v))) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp [evalDiv_zero]
    | insert v s hv ih =>
      have hvD : v ∈ D.support := hT (Finset.mem_insert_self v s)
      have hsD : s ⊆ D.support := fun u hu => hT (Finset.mem_insert_of_mem hu)
      rw [Finset.sum_insert hv, map_add, evalDiv_add (t2Norm L g), evalDiv_add g]
      · rw [evalDiv_single, T2Div_single, evalDiv_zsmul g (D v) (hg v hvD),
          normRes_t2Norm_eq_evalDiv_T2Place v g (hg v hvD), ih hsD]
      · intro w hw
        rw [T2Div_single] at hw
        have hw' : w ∈ (T2Place v).support := by
          rw [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul] at hw
          exact Finsupp.mem_support_iff.mpr fun h0 => hw (by rw [h0, mul_zero])
        exact hg v hvD w hw'
      · intro w hw
        have hex : ∃ u ∈ s, w ∈ (T2Place u).support := by
          by_contra hall; push Not at hall
          apply Finsupp.mem_support_iff.mp hw
          rw [map_sum]
          have hsum_apply : ∀ (U : Finset (Place L)) (f : Place L → Stage2.Div L) (p : Place L),
              (∑ i ∈ U, f i) p = ∑ i ∈ U, f i p := fun U f p => by
            induction U using Finset.induction_on with
            | empty => simp
            | insert a t ha _ => simp [Finset.sum_insert ha]
          rw [hsum_apply]
          exact Finset.sum_eq_zero fun u hu => by
            rw [T2Div_single, Finsupp.smul_apply, smul_eq_mul,
              Finsupp.notMem_support_iff.mp (hall u hu), mul_zero]
        rcases hex with ⟨u, hu, hwu⟩
        exact hg u (hsD hu) w hwu
      · intro u hu
        have huv : u = v := by
          by_contra hne
          exact (Finsupp.mem_support_iff.mp hu) (Finsupp.single_eq_of_ne hne)
        rw [huv]; exact hord_norm v hvD
      · intro u hu
        have hus : u ∈ s := by
          by_contra hnot
          apply Finsupp.mem_support_iff.mp hu
          have hsum_apply : ∀ (U : Finset (Place L)) (f : Place L → Stage2.Div L) (p : Place L),
              (∑ i ∈ U, f i) p = ∑ i ∈ U, f i p := fun U f p => by
            induction U using Finset.induction_on with
            | empty => simp
            | insert a t ha _ => simp [Finset.sum_insert ha]
          rw [hsum_apply]
          exact Finset.sum_eq_zero fun x hx =>
            Finsupp.single_eq_of_ne (fun h => hnot (h ▸ hx))
        exact hord_norm u (hsD hus)
  conv_lhs => rw [hrepr]
  conv_rhs => rw [hrepr]
  exact hsum_eval D.support Finset.Subset.rfl

/-- Helper: `T2Div` preserves the support of `C₁ + C₂`. -/
theorem T2Place_subset_cuspSum_support {F : Type*} [Field F] [CharZero F]
    (φ : K13 →+* F) {v : Place F}
    (hv : v ∈ (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support) :
    (T2Place v).support ⊆ (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support := by
  let Csum := mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)
  have hCsum_nn : 0 ≤ Csum := by
    rw [show Csum = mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) from rfl,
      mapDiv, specDiv_of_nonneg (R := K13) φ (add_nonneg (cuspDiv1_nonneg _) (cuspDiv2_nonneg _))]
    exact specEff_nonneg (R := K13) φ _
  have hT2_Csum : T2Div Csum = (3 : ℤ) • Csum := by
    dsimp only [Csum]
    rw [← mapDiv_T2Div, map_add, T2Div_cuspDiv1_K13, T2Div_cuspDiv2_K13, ← smul_add, add_comm, map_zsmul]
  intro w hw
  have hv_pos : 1 ≤ Csum v := by
    have hnn : 0 ≤ Csum v := hCsum_nn v
    have hne : Csum v ≠ 0 := Finsupp.mem_support_iff.mp hv
    omega
  have hle : Finsupp.single v (1 : ℤ) ≤ Csum := fun u => by
    by_cases huv : u = v
    · subst huv; simpa using hv_pos
    · rw [Finsupp.single_eq_of_ne huv]; exact hCsum_nn u
  have hT2_le : T2Place v ≤ (3 : ℤ) • Csum := by
    rw [← T2Div_single_one, ← hT2_Csum]
    have hsub := T2Div_nonneg (sub_nonneg.mpr hle)
    rw [map_sub] at hsub
    exact sub_nonneg.mp hsub
  have hw_pos : 0 < T2Place v w := by
    have hnn : 0 ≤ T2Place v w := T2Place_nonneg v w
    have hne : T2Place v w ≠ 0 := Finsupp.mem_support_iff.mp hw
    omega
  have h3w := hT2_le w
  rw [Finsupp.smul_apply, smul_eq_mul] at h3w
  rw [Finsupp.mem_support_iff]
  intro h0
  change Csum w = 0 at h0
  omega

/-- If `E` is disjoint from `C₁ + C₂`, then `T2Div E` and `T2Div E + 3 • E` are also disjoint from `C₁ + C₂`. -/
theorem disjoint_T2Div_cuspSum {F : Type*} [Field F] [CharZero F]
    (φ : K13 →+* F) {E : Stage2.Div F}
    (hE : Disjoint E.support (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support) :
    Disjoint (T2Div E).support (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support ∧
    Disjoint (T2Div E + (3 : ℤ) • E).support (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support := by
  have hT2 : Disjoint (T2Div E).support (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support := by
    rw [Finset.disjoint_right]; intro v hvC hvT2
    apply Finsupp.mem_support_iff.mp hvT2
    have hrepr : E = ∑ w ∈ E.support, Finsupp.single w (E w) := (Finsupp.sum_single E).symm
    rw [hrepr, map_sum]
    have hsum_apply : ∀ (U : Finset (Place F)) (f : Place F → Stage2.Div F) (p : Place F),
        (∑ i ∈ U, f i) p = ∑ i ∈ U, f i p := fun U f p => by
      induction U using Finset.induction_on with
      | empty => simp
      | insert a t ha _ => simp [Finset.sum_insert ha]
    rw [hsum_apply]
    exact Finset.sum_eq_zero fun w hw => by
      rw [T2Div_single, Finsupp.smul_apply, smul_eq_mul]
      have hnot : v ∉ (T2Place w).support := fun hv_in =>
        Finset.disjoint_left.mp hE hw (T2Place_subset_cuspSum_support φ hvC (T2Place_mem_support_symm.mp hv_in))
      rw [Finsupp.notMem_support_iff.mp hnot, mul_zero]
  refine ⟨hT2, ?_⟩
  rw [Finset.disjoint_right]; intro v hvC hv3
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hT2 hvC),
    Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hE hvC)] at hv3
  omega

/-- **Key Well-Definedness Identity for `weilPairC`**:
Over any algebraically closed char-0 field `L` with `φ : K13 →+* L`, for EVERY `g : (QfFuncField L)ˣ`
regular on `mapDiv φ (C₁ + C₂)`,
`evalDiv (t2Norm L g * g ^ 3) (mapDiv φ (C₁ - C₂)) = 1`! -/
theorem evalDiv_t2Norm_mul_cube_cuspDiff_eq_one {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : K13 →+* L) (g : (QfFuncField L)ˣ)
    (hg : ∀ w ∈ (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support, ordAt w g = 0) :
    evalDiv (t2Norm L g * g ^ 3) (mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)) = 1 := by
  let C1 := mapDiv φ (cuspDiv1 K13.ofOK)
  let C2 := mapDiv φ (cuspDiv2 K13.ofOK)
  let C12 := mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)
  let Csum := mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)
  have hC1_nn : 0 ≤ C1 := by
    rw [show C1 = mapDiv φ (cuspDiv1 K13.ofOK) from rfl, mapDiv,
      specDiv_of_nonneg (R := K13) φ (cuspDiv1_nonneg _)]
    exact specEff_nonneg (R := K13) φ _
  have hC2_nn : 0 ≤ C2 := by
    rw [show C2 = mapDiv φ (cuspDiv2 K13.ofOK) from rfl, mapDiv,
      specDiv_of_nonneg (R := K13) φ (cuspDiv2_nonneg _)]
    exact specEff_nonneg (R := K13) φ _
  have hC12_sub : C12.support ⊆ Csum.support := fun v hv => by
    rw [show C12 = C1 - C2 from map_sub _ _ _, Finsupp.mem_support_iff, Finsupp.sub_apply] at hv
    rw [show Csum = C1 + C2 from map_add _ _ _, Finsupp.mem_support_iff, Finsupp.add_apply]
    have h1 : 0 ≤ C1 v := hC1_nn v; have h2 : 0 ≤ C2 v := hC2_nn v; omega
  have hg_T2 : ∀ v ∈ C12.support, ∀ w ∈ (T2Place v).support, ordAt w g = 0 :=
    fun v hv w hw => hg w (T2Place_subset_cuspSum_support φ (hC12_sub hv) hw)
  have hg_C12 : ∀ v ∈ C12.support, ordAt v g = 0 := fun v hv => hg v (hC12_sub hv)
  have hg_norm : ∀ v ∈ C12.support, ordAt v (t2Norm L g) = 0 := fun v hv => by
    have h1 := congrFun (congrArg DFunLike.coe (T2Div_divFuncRaw g)) v
    rw [divFuncRaw_apply, T2Div_apply] at h1
    rw [← h1]
    refine Finset.sum_eq_zero fun W _ => ?_
    rw [divFuncRaw_apply, hg_T2 v hv _ (mem_support_T2Place_t2Proj2Place v W), mul_zero]
  have hg_cube : ∀ v ∈ C12.support, ordAt v (g ^ 3) = 0 := fun v hv => by
    rw [ordAt_pow, hg_C12 v hv, mul_zero]
  rw [evalDiv_mul (t2Norm L g) (g ^ 3) hg_norm hg_cube,
    evalDiv_t2Norm_eq_evalDiv_T2Div g C12 hg_T2]
  have hT2_C12 : T2Div C12 = (-3 : ℤ) • C12 := by
    dsimp only [C12]
    rw [← mapDiv_T2Div, map_sub, T2Div_cuspDiv1_K13, T2Div_cuspDiv2_K13]
    have hsm : (3 : ℤ) • cuspDiv2 K13.ofOK - (3 : ℤ) • cuspDiv1 K13.ofOK =
        (-3 : ℤ) • (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK) := by
      ext u; simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    rw [hsm, map_zsmul]
  have heval_pow3 : evalDiv (g ^ 3) C12 = (evalDiv g C12) ^ (3 : ℤ) := by
    have h3 : g ^ 3 = g * (g * g) := by rw [pow_succ, pow_two, mul_assoc]
    have hg2 : ∀ v ∈ C12.support, ordAt v (g * g) = 0 := fun v hv => by
      rw [ordAt_mul, hg_C12 v hv, add_zero]
    rw [h3, evalDiv_mul g (g * g) hg_C12 hg2, evalDiv_mul g g hg_C12 hg_C12]
    norm_cast; ring
  have hne : evalDiv g C12 ≠ 0 := by
    unfold evalDiv
    exact Finset.prod_ne_zero_iff.mpr fun v hv => zpow_ne_zero _ (normRes_ne_zero v (hg_C12 v hv))
  rw [hT2_C12, evalDiv_zsmul g (-3 : ℤ) hg_C12, heval_pow3, ← zpow_add₀ hne]
  simp

/-- **General Base-Change Functoriality of `evalDiv` on Purely Affine Effective Divisors**:
For ANY field homomorphism `φ : F →+* L`, purely affine effective `E ≥ 0`, and ANY
`f : (QfFuncField F)ˣ` regular on `E.support`,
`φ (evalDiv f E) = evalDiv (mapFuncU φ f) (mapDiv φ E)`. -/
theorem map_evalDiv_of_affine {F L : Type*} [Field F] [Field L]
    [Fact ((13 : F) ≠ 0)] [Fact ((13 : L) ≠ 0)] (φ : F →+* L)
    {E : Stage2.Div F} (hE : 0 ≤ E) (hinf : ∀ p : InfPlace, E (Place.inf p) = 0)
    (f : (QfFuncField F)ˣ) (hf : ∀ v ∈ E.support, ordAt v f = 0) :
    φ (evalDiv f E) = evalDiv (mapFuncU φ f) (mapDiv φ E) := by
  let P : Stage2.Div F := divNegPart (divFuncRaw f)
  have hP_nn : 0 ≤ P := divNegPart_nonneg (divFuncRaw f)
  have hP_ge : ∀ v : Place F, -ordAt v f ≤ P v := fun v => by
    have h1 := divPosPart_sub_divNegPart (divFuncRaw f)
    have hv := congrFun (congrArg DFunLike.coe h1) v
    rw [Finsupp.sub_apply, divFuncRaw_apply] at hv
    have hpos := divPosPart_nonneg (divFuncRaw f) v
    simp only [Finsupp.zero_apply] at hpos
    linarith
  have hP_av : ∀ v ∈ E.support, P v = 0 := fun v hv => by
    have h1 : divFuncRaw f v = 0 := by rw [divFuncRaw_apply]; exact hf v hv
    simp [P, divNegPart, h1]
  let d : ℕ := (degDiv P).toNat + (∑ v ∈ E.support, placeDeg v) + 7
  have hd : (degDiv P).toNat + (∑ v ∈ E.support, placeDeg v) + 7 ≤ 4 * d := by dsimp only [d]; omega
  obtain ⟨B, hB_ne, hB_mem, hB_av⟩ := exists_avoiding_homSpace hP_nn E.support d hd
  have hB_le : P ≤ divHom d B hB_ne := (mem_homSpace_iff.mp hB_mem) hB_ne
  have hB_disj : Disjoint E.support (divHom d B hB_ne).support := by
    rw [Finset.disjoint_left]; intro v hv hB
    have h0 := hB_av v hv
    rw [Finsupp.sub_apply, hP_av v hv, sub_zero] at h0
    exact (Finsupp.mem_support_iff.mp hB) h0
  have hprod_rr : f.val * toFuncField d B ∈ rrSpace (d • H_Z F) := by
    intro hne v
    have hu : Units.mk0 (f.val * toFuncField d B) hne = f * toFuncFieldUnit d B hB_ne := Units.ext rfl
    rw [hu, ordAt_mul]
    have hdivB := hB_le v
    rw [divHom, Finsupp.add_apply, divFuncRaw_apply] at hdivB
    have hPv := hP_ge v
    linarith
  obtain ⟨A, hA_eq⟩ := toFuncField_surj_rrSpace d hprod_rr
  have hA_ne : A ≠ 0 := by
    rintro rfl
    rw [map_zero] at hA_eq
    exact mul_ne_zero f.ne_zero (toFuncFieldUnit d B hB_ne).ne_zero hA_eq.symm
  have hf_eq : f = toFuncFieldUnit d A hA_ne / toFuncFieldUnit d B hB_ne := by
    ext
    change f.val = toFuncField d A / toFuncField d B
    rw [hA_eq]
    exact (mul_div_cancel_right₀ f.val (toFuncFieldUnit d B hB_ne).ne_zero).symm
  have hA_disj : Disjoint E.support (divHom d A hA_ne).support := by
    rw [Finset.disjoint_left]; intro v hv hA
    have hB0 : divHom d B hB_ne v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hB_disj hv)
    have hordA : divHom d A hA_ne v = ordAt v f + divHom d B hB_ne v := by
      have h1 : ordAt v (toFuncFieldUnit d A hA_ne) = ordAt v f + ordAt v (toFuncFieldUnit d B hB_ne) := by
        rw [← ordAt_mul]
        congr 1; ext; exact hA_eq
      simp only [divHom, Finsupp.add_apply, divFuncRaw_apply]
      linarith
    rw [hf v hv, hB0, add_zero] at hordA
    exact (Finsupp.mem_support_iff.mp hA) hordA
  have hAL : mapV d φ A ≠ 0 := fun h0 => hA_ne (by
    funext m; exact φ.injective ((congrFun h0 m).trans (map_zero φ).symm))
  have hBL : mapV d φ B ≠ 0 := fun h0 => hB_ne (by
    funext m; exact φ.injective ((congrFun h0 m).trans (map_zero φ).symm))
  have hmap_f : mapFuncU φ f = toFuncFieldUnit d (mapV d φ A) hAL / toFuncFieldUnit d (mapV d φ B) hBL := by
    ext
    change mapFunc φ f.val = toFuncField d (mapV d φ A) / toFuncField d (mapV d φ B)
    rw [hf_eq, Units.val_div_eq_div_val, map_div₀]
    change mapFunc φ (toFuncField d A) / mapFunc φ (toFuncField d B) = _
    rw [mapFunc_toFuncField, mapFunc_toFuncField]
  rw [hmap_f]
  conv_lhs => rw [hf_eq]
  exact map_evalDiv_divHomRatio φ hA_ne hB_ne hE hinf hA_disj hB_disj

/-- `cuspDiv1 φ` and `cuspDiv2 φ` vanish at all three infinite places. -/
theorem cuspDiv1_inf_eq_zero {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : OK13 →+* k) (p : InfPlace) : cuspDiv1 φ (Place.inf p) = 0 := by
  unfold cuspDiv1
  exact idealDiv_apply_inf _ _

theorem cuspDiv2_inf_eq_zero {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : OK13 →+* k) (p : InfPlace) : cuspDiv2 φ (Place.inf p) = 0 := by
  unfold cuspDiv2
  exact idealDiv_apply_inf _ _

/-- **Functoriality of `evalDiv` at `C₁ - C₂`**:
For ANY field homomorphisms `φ : K13 →+* L` and `τ : L →+* L'` and ANY `f : (QfFuncField L)ˣ`
regular on `mapDiv φ (C₁ + C₂)`,
`τ (evalDiv f (mapDiv φ (C₁ - C₂))) = evalDiv (mapFuncU τ f) (mapDiv (τ.comp φ) (C₁ - C₂))`! -/
theorem map_evalDiv_cuspDiff {L L' : Type*} [Field L] [Field L']
    [Fact ((13 : L) ≠ 0)] [Fact ((13 : L') ≠ 0)]
    (φ : K13 →+* L) (τ : L →+* L') (f : (QfFuncField L)ˣ)
    (hf : ∀ v ∈ (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support, ordAt v f = 0) :
    τ (evalDiv f (mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK))) =
      evalDiv (mapFuncU τ f) (mapDiv (τ.comp φ) (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)) := by
  let C1 := mapDiv φ (cuspDiv1 K13.ofOK)
  let C2 := mapDiv φ (cuspDiv2 K13.ofOK)
  have hC1_nn : 0 ≤ C1 := by
    rw [show C1 = mapDiv φ (cuspDiv1 K13.ofOK) from rfl, mapDiv,
      specDiv_of_nonneg (R := K13) φ (cuspDiv1_nonneg _)]
    exact specEff_nonneg (R := K13) φ _
  have hC2_nn : 0 ≤ C2 := by
    rw [show C2 = mapDiv φ (cuspDiv2 K13.ofOK) from rfl, mapDiv,
      specDiv_of_nonneg (R := K13) φ (cuspDiv2_nonneg _)]
    exact specEff_nonneg (R := K13) φ _
  have hC1_inf : ∀ p : InfPlace, C1 (Place.inf p) = 0 :=
    mapDiv_inf_eq_zero_of_affine φ (cuspDiv1_nonneg _) (cuspDiv1_inf_eq_zero _)
  have hC2_inf : ∀ p : InfPlace, C2 (Place.inf p) = 0 :=
    mapDiv_inf_eq_zero_of_affine φ (cuspDiv2_nonneg _) (cuspDiv2_inf_eq_zero _)
  have hf1 : ∀ v ∈ C1.support, ordAt v f = 0 := fun v hv => by
    refine hf v ?_
    rw [map_add, Finsupp.mem_support_iff, Finsupp.add_apply]
    have h1 : 0 ≤ C1 v := hC1_nn v; have h2 : 0 ≤ C2 v := hC2_nn v
    have hne : C1 v ≠ 0 := Finsupp.mem_support_iff.mp hv
    change C1 v + C2 v ≠ 0; omega
  have hf2 : ∀ v ∈ C2.support, ordAt v f = 0 := fun v hv => by
    refine hf v ?_
    rw [map_add, Finsupp.mem_support_iff, Finsupp.add_apply]
    have h1 : 0 ≤ C1 v := hC1_nn v; have h2 : 0 ≤ C2 v := hC2_nn v
    have hne : C2 v ≠ 0 := Finsupp.mem_support_iff.mp hv
    change C1 v + C2 v ≠ 0; omega
  have hord_map : ∀ {E : Stage2.Div L} (hE : 0 ≤ E), (∀ p : InfPlace, E (Place.inf p) = 0) →
      (∀ v ∈ E.support, ordAt v f = 0) → ∀ w ∈ (mapDiv τ E).support, ordAt w (mapFuncU τ f) = 0 := by
    intro E hE _ hfE w hw
    let P := divNegPart (divFuncRaw f)
    have hP_nn : 0 ≤ P := divNegPart_nonneg (divFuncRaw f)
    have hP_av : ∀ v ∈ E.support, P v = 0 := fun v hv => by
      simp [P, divNegPart, divFuncRaw_apply, hfE v hv]
    let d : ℕ := (degDiv P).toNat + (∑ v ∈ E.support, placeDeg v) + 7
    obtain ⟨B, hB_ne, hB_mem, hB_av⟩ := exists_avoiding_homSpace hP_nn E.support d (by dsimp only [d]; omega)
    have hB_le : P ≤ divHom d B hB_ne := (mem_homSpace_iff.mp hB_mem) hB_ne
    have hB_disj : Disjoint E.support (divHom d B hB_ne).support := by
      rw [Finset.disjoint_left]; intro v hv hB
      have h0 := hB_av v hv
      rw [Finsupp.sub_apply, hP_av v hv, sub_zero] at h0
      exact (Finsupp.mem_support_iff.mp hB) h0
    have hprod_rr : f.val * toFuncField d B ∈ rrSpace (d • H_Z L) := by
      intro hne v
      have hu : Units.mk0 (f.val * toFuncField d B) hne = f * toFuncFieldUnit d B hB_ne := Units.ext rfl
      rw [hu, ordAt_mul]
      have hdivB := hB_le v
      rw [divHom, Finsupp.add_apply, divFuncRaw_apply] at hdivB
      have h1 := divPosPart_sub_divNegPart (divFuncRaw f)
      have hv := congrFun (congrArg DFunLike.coe h1) v
      rw [Finsupp.sub_apply, divFuncRaw_apply] at hv
      have hpos := divPosPart_nonneg (divFuncRaw f) v; simp only [Finsupp.zero_apply] at hpos
      linarith
    obtain ⟨A, hA_eq⟩ := toFuncField_surj_rrSpace d hprod_rr
    have hA_ne : A ≠ 0 := by
      rintro rfl; rw [map_zero] at hA_eq
      exact mul_ne_zero f.ne_zero (toFuncFieldUnit d B hB_ne).ne_zero hA_eq.symm
    have hA_disj : Disjoint E.support (divHom d A hA_ne).support := by
      rw [Finset.disjoint_left]; intro v hv hA
      have hB0 : divHom d B hB_ne v = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hB_disj hv)
      have h1 : ordAt v (toFuncFieldUnit d A hA_ne) = ordAt v f + ordAt v (toFuncFieldUnit d B hB_ne) := by
        rw [← ordAt_mul]; congr 1; ext; exact hA_eq
      have hordA : divHom d A hA_ne v = ordAt v f + divHom d B hB_ne v := by
        simp only [divHom, Finsupp.add_apply, divFuncRaw_apply]; linarith
      rw [hfE v hv, hB0, add_zero] at hordA
      exact (Finsupp.mem_support_iff.mp hA) hordA
    have hAL : mapV d τ A ≠ 0 := fun h0 => hA_ne (by funext m; exact τ.injective ((congrFun h0 m).trans (map_zero τ).symm))
    have hBL : mapV d τ B ≠ 0 := fun h0 => hB_ne (by funext m; exact τ.injective ((congrFun h0 m).trans (map_zero τ).symm))
    have hA_disj' := disjoint_mapDiv_divHom τ hA_ne hE hA_disj
    have hB_disj' := disjoint_mapDiv_divHom τ hB_ne hE hB_disj
    have h0A := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hA_disj' hw)
    have h0B := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hB_disj' hw)
    have hmap_f : mapFuncU τ f = toFuncFieldUnit d (mapV d τ A) hAL / toFuncFieldUnit d (mapV d τ B) hBL := by
      ext
      change mapFunc τ f.val = toFuncField d (mapV d τ A) / toFuncField d (mapV d τ B)
      have hf_eq : f.val = toFuncField d A / toFuncField d B := by
        rw [hA_eq]; exact (mul_div_cancel_right₀ f.val (toFuncFieldUnit d B hB_ne).ne_zero).symm
      rw [hf_eq, map_div₀, mapFunc_toFuncField, mapFunc_toFuncField]
    rw [hmap_f, ordAt_div]
    simp only [divHom, Finsupp.add_apply, divFuncRaw_apply] at h0A h0B
    linarith
  have h1 := map_evalDiv_of_affine τ hC1_nn hC1_inf f hf1
  have h2 := map_evalDiv_of_affine τ hC2_nn hC2_inf f hf2
  have hne2 : evalDiv f C2 ≠ 0 := by
    unfold evalDiv
    exact Finset.prod_ne_zero_iff.mpr fun v hv => zpow_ne_zero _ (normRes_ne_zero v (hf2 v hv))
  have hne2' : evalDiv (mapFuncU τ f) (mapDiv τ C2) ≠ 0 := by
    rw [← h2]; exact fun h0 => hne2 (τ.injective (by rwa [map_zero]))
  have hsub_L : evalDiv f (C1 - C2) = evalDiv f C1 / evalDiv f C2 := by
    have hmul : evalDiv f (C1 - C2) * evalDiv f C2 = evalDiv f C1 := by
      rw [← evalDiv_add f (fun v hv => by
        have hsub : (C1 - C2).support ⊆ (C1 + C2).support := fun u hu => by
          rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hu
          rw [Finsupp.mem_support_iff, Finsupp.add_apply]
          have a1 : 0 ≤ C1 u := hC1_nn u; have a2 : 0 ≤ C2 u := hC2_nn u; omega
        exact hf v (by rw [map_add]; exact hsub hv)) hf2, sub_add_cancel]
    exact eq_div_of_mul_eq hne2 hmul
  have hcomp_C1 : mapDiv τ C1 = mapDiv (τ.comp φ) (cuspDiv1 K13.ofOK) := (mapDiv_comp φ τ _).symm
  have hcomp_C2 : mapDiv τ C2 = mapDiv (τ.comp φ) (cuspDiv2 K13.ofOK) := (mapDiv_comp φ τ _).symm
  have hsub_L' : evalDiv (mapFuncU τ f) (mapDiv (τ.comp φ) (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)) =
      evalDiv (mapFuncU τ f) (mapDiv τ C1) / evalDiv (mapFuncU τ f) (mapDiv τ C2) := by
    rw [map_sub, ← hcomp_C1, ← hcomp_C2]
    have hord1 := hord_map hC1_nn hC1_inf hf1
    have hord2 := hord_map hC2_nn hC2_inf hf2
    have hord12 : ∀ w ∈ (mapDiv τ C1 - mapDiv τ C2).support, ordAt w (mapFuncU τ f) = 0 := fun w hw => by
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hw
      by_cases h1w : mapDiv τ C1 w ≠ 0
      · exact hord1 w (Finsupp.mem_support_iff.mpr h1w)
      · push Not at h1w
        exact hord2 w (Finsupp.mem_support_iff.mpr (by omega))
    have hmul : evalDiv (mapFuncU τ f) (mapDiv τ C1 - mapDiv τ C2) * evalDiv (mapFuncU τ f) (mapDiv τ C2) =
        evalDiv (mapFuncU τ f) (mapDiv τ C1) := by
      rw [← evalDiv_add _ hord12 hord2, sub_add_cancel]
    exact eq_div_of_mul_eq hne2' hmul
  rw [map_sub, hsub_L, hsub_L', map_div₀, h1, h2]

/-! ## Section 3: The `π₇`-Weil Pairing `weilPairC` Against `[C₁ - C₂]` -/

private lemma divFuncRaw_pow_wp {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    (g : (QfFuncField F)ˣ) (n : ℕ) : divFuncRaw (g ^ n) = (n : ℤ) • divFuncRaw g := by
  ext v; simp [divFuncRaw_apply, ordAt_pow]

/-- Existence of a defining pair `(E, f)` for any `u ∈ ker(pi7Endo)` over `L`. -/
private lemma exists_weilPair_data {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : K13 →+* L) (u : (pi7Endo (F := L)).ker) :
    ∃ (E : Stage2.Div L) (hE : degDiv E = 0) (f : (QfFuncField L)ˣ),
      mkPic0 E hE = u.1 ∧
      Disjoint E.support (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support ∧
      divFuncRaw f = T2Div E + (3 : ℤ) • E ∧
      evalDiv f (mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)) ≠ 0 := by
  let Csum := mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)
  obtain ⟨D_A, D_B, _, _, hdeg, hu_eq, hA_av, hB_av⟩ := exists_disjoint_rep u.1 Csum.support
  let E := D_B - D_A
  have hE : degDiv E = 0 := by simp [E, hdeg]
  have hE_disj : Disjoint E.support Csum.support := by
    rw [Finset.disjoint_right]; intro v hv
    exact Finsupp.notMem_support_iff.mpr (by simp [E, hA_av v hv, hB_av v hv])
  have hpi_deg : degDiv (T2Div E + (3 : ℤ) • E) = 0 := by
    rw [map_add, map_zsmul, degDiv_T2Div, hE]; ring
  have hpi_zero : mkPic0 (T2Div E + (3 : ℤ) • E) hpi_deg = 0 := by
    have h1 : mkPic0 (T2Div E + (3 : ℤ) • E) hpi_deg = pi7Endo (mkPic0 E hE) := rfl
    rw [h1, ← hu_eq]; exact u.2
  obtain ⟨f, hf⟩ := (mkPic0_eq_zero_iff hpi_deg).mp hpi_zero
  have hpi_disj := (disjoint_T2Div_cuspSum φ hE_disj).2
  have hC12_sub : (mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)).support ⊆ Csum.support := by
    intro v hv
    rw [map_sub, Finsupp.mem_support_iff, Finsupp.sub_apply] at hv
    rw [show Csum = mapDiv φ (cuspDiv1 K13.ofOK) + mapDiv φ (cuspDiv2 K13.ofOK) from map_add _ _ _,
      Finsupp.mem_support_iff, Finsupp.add_apply]
    have h1 : 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) v := by
      simpa [Finsupp.zero_apply] using (show 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv1_nonneg _)]
        exact specEff_nonneg (R := K13) φ _) v
    have h2 : 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) v := by
      simpa [Finsupp.zero_apply] using (show 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv2_nonneg _)]
        exact specEff_nonneg (R := K13) φ _) v
    omega
  have heval_ne : evalDiv f (mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)) ≠ 0 := by
    unfold evalDiv
    refine Finset.prod_ne_zero_iff.mpr fun v hv => zpow_ne_zero _ (normRes_ne_zero v ?_)
    have h0 : (T2Div E + (3 : ℤ) • E) v = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hpi_disj (hC12_sub hv))
    rw [← divFuncRaw_apply, hf]; exact h0
  exact ⟨E, hE, f, hu_eq.symm, hE_disj, hf, heval_ne⟩

private lemma prod_zpow_eq_zpow_sum_wp {α F : Type*} [Field F] (s : Finset α) (c : F) (hc : c ≠ 0)
    (e : α → ℤ) : ∏ x ∈ s, c ^ (e x) = c ^ (∑ x ∈ s, e x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hc]

/-- Helper: `evalDiv` of a nonzero constant function at a degree-0 divisor is `1`. -/
private lemma evalDiv_const_of_deg_zero {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {c : F} (hc : c ≠ 0) {D : Stage2.Div F} (hD : degDiv D = 0) :
    evalDiv (Units.mk0 (algebraMap F (QfFuncField F) c)
      (fun h0 => hc ((algebraMap F (QfFuncField F)).injective (by rwa [map_zero])))) D = 1 := by
  unfold evalDiv
  have hterm : ∀ v ∈ D.support,
      (normRes v (algebraMap F (QfFuncField F) c)) ^ (D v) = c ^ ((placeDeg v : ℤ) * D v) := fun v _ => by
    rw [normRes_const, ← zpow_natCast, ← zpow_mul]
  change ∏ v ∈ D.support, (normRes v (algebraMap F (QfFuncField F) c)) ^ (D v) = 1
  rw [Finset.prod_congr rfl hterm, prod_zpow_eq_zpow_sum_wp D.support c hc]
  have hsum : ∑ v ∈ D.support, (placeDeg v : ℤ) * D v = 0 := by
    rw [← degDiv_apply]; exact hD
  rw [hsum, zpow_zero]

/-- Independence of `evalDiv f (C₁ - C₂)` from the choice of `(E, f)`. -/
private lemma evalDiv_weilPair_indep {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : K13 →+* L)
    {E1 E2 : Stage2.Div L} {hE1 : degDiv E1 = 0} {hE2 : degDiv E2 = 0}
    {f1 f2 : (QfFuncField L)ˣ}
    (hpic : mkPic0 E1 hE1 = mkPic0 E2 hE2)
    (hdisj1 : Disjoint E1.support (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support)
    (hdisj2 : Disjoint E2.support (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support)
    (hf1 : divFuncRaw f1 = T2Div E1 + (3 : ℤ) • E1)
    (hf2 : divFuncRaw f2 = T2Div E2 + (3 : ℤ) • E2) :
    evalDiv f1 (mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)) =
      evalDiv f2 (mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)) := by
  let C12 := mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)
  let Csum := mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)
  have hsub_deg : degDiv (E1 - E2) = 0 := by rw [map_sub, hE1, hE2, sub_self]
  have hsub_zero : mkPic0 (E1 - E2) hsub_deg = 0 := by
    rw [mkPic0_sub hE1 hE2, hpic, sub_self]
  obtain ⟨g, hg⟩ := (mkPic0_eq_zero_iff hsub_deg).mp hsub_zero
  have hg_av : ∀ w ∈ Csum.support, ordAt w g = 0 := fun w hw => by
    rw [← divFuncRaw_apply, hg, Finsupp.sub_apply,
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj1 hw),
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj2 hw), sub_self]
  let h : (QfFuncField L)ˣ := f1 / (f2 * (t2Norm L g * g ^ 3))
  have hh_div : divFuncRaw h = 0 := by
    dsimp only [h]
    rw [div_eq_mul_inv, divFuncRaw_mul, divFuncRaw_inv, divFuncRaw_mul, divFuncRaw_mul,
      hf1, hf2, ← T2Div_divFuncRaw, divFuncRaw_pow_wp, hg, map_sub, smul_sub]
    norm_cast; abel
  have hh_mem : h.val ∈ rrSpace (0 : Stage2.Div L) := fun hne v => by
    have hu : Units.mk0 h.val hne = h := Units.ext rfl
    rw [hu, Finsupp.zero_apply, neg_zero]
    have h0 := congrFun (congrArg DFunLike.coe hh_div) v
    rw [divFuncRaw_apply, Finsupp.zero_apply] at h0; omega
  obtain ⟨c, hc_eq⟩ := (mem_rrSpace_zero_iff h.val).mp hh_mem
  have hc_ne : c ≠ 0 := fun h0 => h.ne_zero (by rw [← hc_eq, h0, map_zero])
  let uC : (QfFuncField L)ˣ := Units.mk0 (algebraMap L (QfFuncField L) c)
    (fun h0 => hc_ne ((algebraMap L (QfFuncField L)).injective (by rwa [map_zero])))
  have hf1_eq : f1 = uC * (f2 * (t2Norm L g * g ^ 3)) := by
    have huC : uC = h := Units.ext hc_eq
    rw [huC]; dsimp only [h]; exact (div_mul_cancel f1 _).symm
  have hC12_sub : C12.support ⊆ Csum.support := fun v hv => by
    rw [show C12 = mapDiv φ (cuspDiv1 K13.ofOK) - mapDiv φ (cuspDiv2 K13.ofOK) from map_sub _ _ _,
      Finsupp.mem_support_iff, Finsupp.sub_apply] at hv
    rw [show Csum = mapDiv φ (cuspDiv1 K13.ofOK) + mapDiv φ (cuspDiv2 K13.ofOK) from map_add _ _ _,
      Finsupp.mem_support_iff, Finsupp.add_apply]
    have h1 : 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) v := by
      simpa [Finsupp.zero_apply] using (show 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv1_nonneg _)]
        exact specEff_nonneg (R := K13) φ _) v
    have h2 : 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) v := by
      simpa [Finsupp.zero_apply] using (show 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv2_nonneg _)]
        exact specEff_nonneg (R := K13) φ _) v
    omega
  have hord_f2 : ∀ v ∈ C12.support, ordAt v f2 = 0 := fun v hv => by
    rw [← divFuncRaw_apply, hf2]
    exact Finsupp.notMem_support_iff.mp
      (Finset.disjoint_right.mp (disjoint_T2Div_cuspSum φ hdisj2).2 (hC12_sub hv))
  have hord_g3 : ∀ v ∈ C12.support, ordAt v (t2Norm L g * g ^ 3) = 0 := fun v hv => by
    rw [← divFuncRaw_apply, divFuncRaw_mul, ← T2Div_divFuncRaw, divFuncRaw_pow_wp, hg]
    have h1 := Finsupp.notMem_support_iff.mp
      (Finset.disjoint_right.mp (disjoint_T2Div_cuspSum φ hdisj1).2 (hC12_sub hv))
    have h2 := Finsupp.notMem_support_iff.mp
      (Finset.disjoint_right.mp (disjoint_T2Div_cuspSum φ hdisj2).2 (hC12_sub hv))
    simp only [Finsupp.add_apply, map_sub, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    norm_cast at h1 h2 ⊢; linarith
  have hord_uC : ∀ v ∈ C12.support, ordAt v uC = 0 := fun v _ => ordAt_const v hc_ne
  have hord_prod : ∀ v ∈ C12.support, ordAt v (f2 * (t2Norm L g * g ^ 3)) = 0 := fun v hv => by
    rw [ordAt_mul, hord_f2 v hv, hord_g3 v hv, add_zero]
  have hdeg_C12 : degDiv C12 = 0 := by
    dsimp only [C12]
    rw [degDiv_mapDiv, map_sub, degDiv_cuspDiv1, degDiv_cuspDiv2, sub_self]
  rw [hf1_eq, evalDiv_mul uC _ hord_uC hord_prod, evalDiv_mul f2 _ hord_f2 hord_g3,
    evalDiv_const_of_deg_zero hc_ne hdeg_C12, evalDiv_t2Norm_mul_cube_cuspDiff_eq_one φ g hg_av,
    one_mul, mul_one]

/-- **The `π₇`-Weil Pairing `weilPairC φ : (pi7Endo (F := L)).ker → Lˣ`** against `[C₁ - C₂]`. -/
noncomputable def weilPairC {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : K13 →+* L) (u : (pi7Endo (F := L)).ker) : Lˣ :=
  let h := exists_weilPair_data φ u
  let f := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  Units.mk0 (evalDiv f (mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK))) hspec.2.2.2

theorem weilPairC_spec {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : K13 →+* L) {u : (pi7Endo (F := L)).ker}
    {E : Stage2.Div L} {hE : degDiv E = 0} {f : (QfFuncField L)ˣ}
    (hpic : mkPic0 E hE = u.1)
    (hdisj : Disjoint E.support (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support)
    (hf : divFuncRaw f = T2Div E + (3 : ℤ) • E) :
    (weilPairC φ u).val = evalDiv f (mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)) := by
  unfold weilPairC
  dsimp only [Units.val_mk0]
  have h := exists_weilPair_data φ u
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  exact evalDiv_weilPair_indep φ (hspec.1.trans hpic.symm) hspec.2.1 hdisj hspec.2.2.1 hf

theorem weilPairC_zero {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : K13 →+* L) : weilPairC φ 0 = 1 := by
  apply Units.ext
  have h0 := weilPairC_spec φ (u := 0) (E := 0) (hE := map_zero degDiv) (f := 1)
    (by rfl) (by simp) (by simp [divFuncRaw_one])
  rw [h0, Units.val_one]
  unfold evalDiv
  exact Finset.prod_eq_one fun v _ => by rw [Units.val_one, normRes_one, one_zpow]

theorem weilPairC_add {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : K13 →+* L) (u1 u2 : (pi7Endo (F := L)).ker) :
    weilPairC φ (u1 + u2) = weilPairC φ u1 * weilPairC φ u2 := by
  obtain ⟨E1, hE1, f1, hpic1, hdisj1, hf1, _⟩ := exists_weilPair_data φ u1
  obtain ⟨E2, hE2, f2, hpic2, hdisj2, hf2, _⟩ := exists_weilPair_data φ u2
  let Csum := mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)
  let C12 := mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)
  have hdisj12 : Disjoint (E1 + E2).support Csum.support := by
    rw [Finset.disjoint_right]; intro v hv
    exact Finsupp.notMem_support_iff.mpr (by
      rw [Finsupp.add_apply,
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj1 hv),
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj2 hv), add_zero])
  have hC12_sub : C12.support ⊆ Csum.support := fun v hv => by
    rw [show C12 = mapDiv φ (cuspDiv1 K13.ofOK) - mapDiv φ (cuspDiv2 K13.ofOK) from map_sub _ _ _,
      Finsupp.mem_support_iff, Finsupp.sub_apply] at hv
    rw [show Csum = mapDiv φ (cuspDiv1 K13.ofOK) + mapDiv φ (cuspDiv2 K13.ofOK) from map_add _ _ _,
      Finsupp.mem_support_iff, Finsupp.add_apply]
    have h1 : 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) v := by
      simpa [Finsupp.zero_apply] using (show 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv1_nonneg _)]
        exact specEff_nonneg (R := K13) φ _) v
    have h2 : 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) v := by
      simpa [Finsupp.zero_apply] using (show 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv2_nonneg _)]
        exact specEff_nonneg (R := K13) φ _) v
    omega
  have hord1 : ∀ v ∈ C12.support, ordAt v f1 = 0 := fun v hv => by
    rw [← divFuncRaw_apply, hf1]
    exact Finsupp.notMem_support_iff.mp
      (Finset.disjoint_right.mp (disjoint_T2Div_cuspSum φ hdisj1).2 (hC12_sub hv))
  have hord2 : ∀ v ∈ C12.support, ordAt v f2 = 0 := fun v hv => by
    rw [← divFuncRaw_apply, hf2]
    exact Finsupp.notMem_support_iff.mp
      (Finset.disjoint_right.mp (disjoint_T2Div_cuspSum φ hdisj2).2 (hC12_sub hv))
  apply Units.ext
  rw [Units.val_mul,
    weilPairC_spec φ (u := u1 + u2) (E := E1 + E2) (hE := by rw [map_add, hE1, hE2, add_zero])
      (f := f1 * f2) (by rw [mkPic0_add hE1 hE2, hpic1, hpic2]; rfl) hdisj12
      (by rw [divFuncRaw_mul, hf1, hf2, map_add, smul_add]; abel),
    weilPairC_spec φ (u := u1) hpic1 hdisj1 hf1,
    weilPairC_spec φ (u := u2) hpic2 hdisj2 hf2,
    evalDiv_mul f1 f2 hord1 hord2]

/-- `weilPairC φ` packaged as a multiplicative homomorphism from `Multiplicative (ker pi7Endo)` to `Lˣ`. -/
noncomputable def weilPairCHom {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : K13 →+* L) : Multiplicative (pi7Endo (F := L)).ker →* Lˣ where
  toFun x := weilPairC φ (Multiplicative.toAdd x)
  map_one' := weilPairC_zero φ
  map_mul' x y := weilPairC_add φ (Multiplicative.toAdd x) (Multiplicative.toAdd y)

/-- **7th Root of Unity Property**: `(weilPairC φ u) ^ 7 = 1` for every `u ∈ ker(pi7Endo)`. -/
theorem weilPairC_pow_seven {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : K13 →+* L) (u : (pi7Endo (F := L)).ker) :
    (weilPairC φ u) ^ 7 = 1 := by
  obtain ⟨E, hE, hpic, hdisjE, hdisjPi, heval1⟩ := evalDiv_F1_ratio_pi7Div_eq_one_of_algClosed φ u.1
  have hpi_deg : degDiv (T2Div E + (3 : ℤ) • E) = 0 := by
    rw [map_add, map_zsmul, degDiv_T2Div, hE]; ring
  have hpi_zero : mkPic0 (T2Div E + (3 : ℤ) • E) hpi_deg = 0 := by
    have h1 : mkPic0 (T2Div E + (3 : ℤ) • E) hpi_deg = pi7Endo (mkPic0 E hE) := rfl
    rw [h1, hpic]; exact u.2
  obtain ⟨f, hf⟩ := (mkPic0_eq_zero_iff hpi_deg).mp hpi_zero
  have hdiv_F1 : divFuncRaw (mapFuncU φ F1_ratio_K13) =
      (7 : ℤ) • mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK) := by
    rw [← mapDiv_divFuncRaw, divFuncRaw_F1_ratio, map_zsmul]
  have hrec := weil_reciprocity_pow7 hdiv_F1 (by rwa [hf])
  rw [hf, heval1] at hrec
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, weilPairC_spec φ hpic hdisjE hf, ← hrec]

/-- Real embedding `K13 →+* ℝ` sending `w ↦ (1 + √13)/2`. -/
noncomputable def embedRealK13 : K13 →+* ℝ where
  toFun x := (x.a : ℝ) + (x.b : ℝ) * ((1 + Real.sqrt 13) / 2)
  map_one' := by simp
  map_mul' x y := by
    have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    change ((x.a * y.a + 3 * x.b * y.b : ℚ) : ℝ) +
        ((x.a * y.b + x.b * y.a + x.b * y.b : ℚ) : ℝ) * ((1 + Real.sqrt 13) / 2) =
      ((x.a : ℝ) + (x.b : ℝ) * ((1 + Real.sqrt 13) / 2)) *
        ((y.a : ℝ) + (y.b : ℝ) * ((1 + Real.sqrt 13) / 2))
    push_cast
    linear_combination -((x.b : ℝ) * (y.b : ℝ) / 4) * h13
  map_zero' := by simp
  map_add' x y := by
    change ((x.a + y.a : ℚ) : ℝ) + ((x.b + y.b : ℚ) : ℝ) * ((1 + Real.sqrt 13) / 2) = _
    push_cast; ring

theorem K13_pow_seven_eq_one {α : K13} (h : α ^ 7 = 1) : α = 1 := by
  have hR : (embedRealK13 α) ^ 7 = (1 : ℝ) ^ 7 := by
    rw [← map_pow, h, map_one, one_pow]
  have heq : embedRealK13 α = embedRealK13 1 := by
    rw [map_one]; exact Odd.pow_injective (by decide : Odd 7) hR
  exact embedRealK13.injective heq

/-- **Alternating Vanishing on `[C₁ - C₂]`**:
`weilPairC φ ⟨mapPic0 φ (cuspDiffPic0 K13.ofOK), _⟩ = 1` (since its value lies in `φ(K13) ∩ μ₇(L) = {1}`)! -/
theorem weilPairC_cuspDiff {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (φ : K13 →+* L) :
    weilPairC φ ⟨mapPic0 φ (cuspDiffPic0 K13.ofOK), by
      change pi7Endo (mapPic0 φ (cuspDiffPic0 K13.ofOK)) = 0
      rw [← mapPic0_pi7Endo, pi7Endo_cuspDiffPic0_K13, map_zero]⟩ = 1 := by
  have hC12_nn : 0 ≤ cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK := add_nonneg (cuspDiv1_nonneg _) (cuspDiv2_nonneg _)
  have hC12_deg : degDiv (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) = 6 := by
    rw [map_add, degDiv_cuspDiv1, degDiv_cuspDiv2]; norm_num
  obtain ⟨gC, hgC_ne, hgC_mem, _⟩ := exists_avoiding_homSpace hC12_nn ∅ 4 (by rw [hC12_deg]; norm_num)
  have hgC_le : cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK ≤ divHom 4 gC hgC_ne :=
    (mem_homSpace_iff.mp hgC_mem) hgC_ne
  obtain ⟨D_A, D_B, hDA_nn, hDB_nn, hdeg, hpicK, hDA_av, hDB_av⟩ :=
    exists_disjoint_rep (cuspDiffPic0 K13.ofOK) (divHom 4 gC hgC_ne).support
  let E_K := D_B - D_A
  have hEK : degDiv E_K = 0 := by simp [E_K, hdeg]
  have hpiK_deg : degDiv (T2Div E_K + (3 : ℤ) • E_K) = 0 := by
    rw [map_add, map_zsmul, degDiv_T2Div, hEK]; ring
  have hpiK_zero : mkPic0 (T2Div E_K + (3 : ℤ) • E_K) hpiK_deg = 0 := by
    have h1 : mkPic0 (T2Div E_K + (3 : ℤ) • E_K) hpiK_deg = pi7Endo (mkPic0 E_K hEK) := rfl
    rw [h1, ← hpicK]; exact pi7Endo_cuspDiffPic0_K13
  obtain ⟨f_K, hf_K⟩ := (mkPic0_eq_zero_iff hpiK_deg).mp hpiK_zero
  have hdisj_eff_L : ∀ {X : Stage2.Div K13} (hX : 0 ≤ X),
      (∀ v ∈ (divHom 4 gC hgC_ne).support, X v = 0) →
      Disjoint (mapDiv φ X).support (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support := by
    intro X hX hX_av
    have hdisjX : Disjoint X.support (divHom 4 gC hgC_ne).support := by
      rw [Finset.disjoint_right]; intro v hv; exact Finsupp.notMem_support_iff.mpr (hX_av v hv)
    have hdisjL := disjoint_mapDiv_divHom φ hgC_ne hX hdisjX
    have hgCL_ne : mapV 4 φ gC ≠ 0 := fun h0 => hgC_ne (by
      funext m; exact φ.injective ((congrFun h0 m).trans (map_zero φ).symm))
    have hleL : mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) ≤ divHom 4 (mapV 4 φ gC) hgCL_ne := by
      have hsub_nn : 0 ≤ mapDiv φ (divHom 4 gC hgC_ne - (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)) := by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (sub_nonneg.mpr hgC_le)]
        exact specEff_nonneg (R := K13) φ _
      rw [map_sub, mapDiv_divHom φ gC hgC_ne] at hsub_nn
      exact sub_nonneg.mp hsub_nn
    have hnnL : 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK) := by
      rw [mapDiv, specDiv_of_nonneg (R := K13) φ hC12_nn]
      exact specEff_nonneg (R := K13) φ _
    rw [Finset.disjoint_left]; intro v hvX hvC
    have h0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisjL hvX)
    have h1 := hnnL v; simp only [Finsupp.zero_apply] at h1
    have h2 := hleL v
    exact (Finsupp.mem_support_iff.mp hvC) (by omega)
  have hdisj_EL : Disjoint (mapDiv φ E_K).support (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support := by
    rw [show E_K = D_B - D_A from rfl, map_sub, Finset.disjoint_right]
    intro v hvC
    exact Finsupp.notMem_support_iff.mpr (by
      rw [Finsupp.sub_apply,
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp (hdisj_eff_L hDB_nn hDB_av) hvC),
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp (hdisj_eff_L hDA_nn hDA_av) hvC),
        sub_self])
  have hdisj_EK : Disjoint E_K.support (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK).support := by
    rw [Finset.disjoint_right]; intro v hvC
    have hv_gC : v ∈ (divHom 4 gC hgC_ne).support := by
      have h1 := hC12_nn v; simp only [Finsupp.zero_apply] at h1
      have h2 := hgC_le v
      have hne := Finsupp.mem_support_iff.mp hvC
      rw [Finsupp.mem_support_iff]; omega
    exact Finsupp.notMem_support_iff.mpr (by simp [E_K, hDA_av v hv_gC, hDB_av v hv_gC])
  have hfK_av : ∀ v ∈ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK).support, ordAt v f_K = 0 := fun v hv => by
    have hpi_d := (disjoint_T2Div_cuspSum (RingHom.id K13) (by simpa [mapDiv_id] using hdisj_EK)).2
    simp only [mapDiv_id] at hpi_d
    rw [← divFuncRaw_apply, hf_K]
    exact Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hpi_d hv)
  let α : K13 := evalDiv f_K (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)
  have hφ_α : φ α = evalDiv (mapFuncU φ f_K) (mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)) := by
    have h := map_evalDiv_cuspDiff (RingHom.id K13) φ f_K (by simpa [mapDiv_id] using hfK_av)
    simpa [mapDiv_id] using h
  let uC : (pi7Endo (F := L)).ker := ⟨mapPic0 φ (cuspDiffPic0 K13.ofOK), by
    change pi7Endo (mapPic0 φ (cuspDiffPic0 K13.ofOK)) = 0
    rw [← mapPic0_pi7Endo, pi7Endo_cuspDiffPic0_K13, map_zero]⟩
  have hval_uC : (weilPairC φ uC).val = φ α := by
    rw [hφ_α]
    exact weilPairC_spec φ (u := uC) (E := mapDiv φ E_K) (hE := by rw [degDiv_mapDiv, hEK])
      (f := mapFuncU φ f_K)
      (by rw [← mapDiv_mkPic0 (hD := hEK), ← hpicK])
      hdisj_EL
      (by rw [← mapDiv_divFuncRaw, hf_K, map_add, mapDiv_T2Div, map_zsmul])
  have hpow7 : (φ α) ^ 7 = 1 := by
    rw [← hval_uC, ← Units.val_pow_eq_pow_val, weilPairC_pow_seven, Units.val_one]
  have hα7 : α ^ 7 = 1 := φ.injective (by rw [map_pow, map_one]; exact hpow7)
  have hα1 : α = 1 := K13_pow_seven_eq_one hα7
  apply Units.ext
  rw [hval_uC, hα1, map_one, Units.val_one]

/-- Helper: any automorphism `g : L ≃ₐ[K13] L` preserves disjointness from `mapDiv φ (C₁ + C₂)`. -/
private lemma disjoint_mapDiv_gal_cuspSum {L : Type*} [Field L] [CharZero L] [Algebra K13 L]
    (g : L ≃ₐ[K13] L) {E : Stage2.Div L}
    (hE : Disjoint E.support (mapDiv (algebraMap K13 L) (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support) :
    Disjoint (mapDiv g.toRingHom E).support
      (mapDiv (algebraMap K13 L) (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support := by
  let φ := algebraMap K13 L
  let Csum := mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)
  rw [Finset.disjoint_left]; intro v hvE hvC
  have hv_symm : mapDiv g.symm.toRingHom (mapDiv g.toRingHom E) = E := by
    rw [← mapDiv_comp]
    have hid : g.symm.toRingHom.comp g.toRingHom = RingHom.id L := by
      ext a; exact g.symm_apply_apply a
    rw [hid, mapDiv_id]
  have hC_symm : mapDiv g.symm.toRingHom Csum = Csum := by
    dsimp only [Csum]; rw [← mapDiv_comp]
    have h1 : g.symm.toRingHom.comp φ = φ := by ext c; exact g.symm.commutes c
    rw [h1]
  have hsingle_ne : ∃ w : Place L, mapDiv g.symm.toRingHom (Finsupp.single v (1 : ℤ)) w ≠ 0 := by
    have hdeg1 : degDiv (mapDiv g.symm.toRingHom (Finsupp.single v (1 : ℤ))) ≠ 0 := by
      rw [degDiv_mapDiv, degDiv_single, mul_one]; exact ne_of_gt (Nat.cast_pos.mpr (placeDeg_pos v))
    by_contra hall; push Not at hall
    have h0 : mapDiv g.symm.toRingHom (Finsupp.single v (1 : ℤ)) = 0 := Finsupp.ext hall
    rw [h0, map_zero] at hdeg1; exact hdeg1 rfl
  rcases hsingle_ne with ⟨w, hw⟩
  have hEval_w : ∀ X : Stage2.Div L,
      mapDiv g.symm.toRingHom X w = X v * mapDiv g.symm.toRingHom (Finsupp.single v (1 : ℤ)) w := by
    intro X
    have hrepr : X = ∑ u ∈ X.support, Finsupp.single u (X u) := (Finsupp.sum_single X).symm
    conv_lhs => rw [hrepr]
    rw [map_sum]
    have hsum_apply : ∀ (U : Finset (Place L)) (h : Place L → Stage2.Div L) (p : Place L),
        (∑ i ∈ U, h i) p = ∑ i ∈ U, h i p := fun U h p => by
      induction U using Finset.induction_on with
      | empty => simp
      | insert a t ha _ => simp [Finset.sum_insert ha]
    rw [hsum_apply]
    by_cases hvX : v ∈ X.support
    · rw [Finset.sum_eq_single v]
      · have hsm : Finsupp.single v (X v) = X v • Finsupp.single v (1 : ℤ) := by
          ext p; by_cases hp : p = v <;> simp [hp]
        rw [hsm, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
      · intro u _ huv
        have hsm : Finsupp.single u (X u) = X u • Finsupp.single u (1 : ℤ) := by
          ext p; by_cases hp : p = u <;> simp [hp]
        rw [hsm, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
        have h0 : mapDiv g.symm.toRingHom (Finsupp.single u (1 : ℤ)) w = 0 := by
          by_contra hne; exact huv (mapDiv_single_unique g.symm.toRingHom w hne hw)
        rw [h0, mul_zero]
      · intro hnot; exact absurd hvX hnot
    · rw [Finsupp.notMem_support_iff.mp hvX, zero_mul]
      refine Finset.sum_eq_zero fun u hu => ?_
      have huv : u ≠ v := fun h => hvX (h ▸ hu)
      have hsm : Finsupp.single u (X u) = X u • Finsupp.single u (1 : ℤ) := by
        ext p; by_cases hp : p = u <;> simp [hp]
      rw [hsm, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
      have h0 : mapDiv g.symm.toRingHom (Finsupp.single u (1 : ℤ)) w = 0 := by
        by_contra hne; exact huv (mapDiv_single_unique g.symm.toRingHom w hne hw)
      rw [h0, mul_zero]
  have hwE : w ∈ E.support := by
    rw [← hv_symm, Finsupp.mem_support_iff, hEval_w]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hvE) hw
  have hwC : w ∈ Csum.support := by
    rw [← hC_symm, Finsupp.mem_support_iff, hEval_w]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hvC) hw
  exact Finset.disjoint_left.mp hE hwE hwC

/-- **Galois Equivariance of `weilPairC`**:
For any `g : L ≃ₐ[K13] L` and `u ∈ ker(pi7Endo)`,
`(weilPairC (algebraMap K13 L) ⟨mapPic0 g u, _⟩).val = g (weilPairC (algebraMap K13 L) u).val`! -/
theorem weilPairC_mapPic0_gal {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] [Algebra K13 L]
    (g : L ≃ₐ[K13] L) (u : (pi7Endo (F := L)).ker) :
    (weilPairC (algebraMap K13 L) ⟨mapPic0 g.toRingHom u.1, by
      change pi7Endo (mapPic0 g.toRingHom u.1) = 0
      rw [← mapPic0_pi7Endo, u.2, map_zero]⟩).val =
      g (weilPairC (algebraMap K13 L) u).val := by
  let φ := algebraMap K13 L
  obtain ⟨E, hE, f, hpic, hdisj, hf, _⟩ := exists_weilPair_data φ u
  have hgE_disj := disjoint_mapDiv_gal_cuspSum g hdisj
  have hf_av : ∀ v ∈ (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support, ordAt v f = 0 := fun v hv => by
    rw [← divFuncRaw_apply, hf]
    exact Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp (disjoint_T2Div_cuspSum φ hdisj).2 hv)
  have hmap := map_evalDiv_cuspDiff φ g.toRingHom f hf_av
  have hgφ : g.toRingHom.comp φ = φ := by ext c; exact g.commutes c
  rw [hgφ] at hmap
  rw [weilPairC_spec φ (u := ⟨mapPic0 g.toRingHom u.1, _⟩)
      (E := mapDiv g.toRingHom E) (hE := by rw [degDiv_mapDiv, hE]) (f := mapFuncU g.toRingHom f)
      (by rw [← mapDiv_mkPic0 (hD := hE), hpic]) hgE_disj
      (by rw [← mapDiv_divFuncRaw, hf, map_add, mapDiv_T2Div, map_zsmul]),
    weilPairC_spec φ (u := u) hpic hdisj hf]
  exact hmap.symm

/-! ## Section 4: The Galois Coboundary Formula `weilPairC_coboundary` -/

private lemma cuspDiv1_K13_disj_cuspDiv2_K13 (u : Place K13) :
    cuspDiv1 K13.ofOK u = 0 ∨ cuspDiv2 K13.ofOK u = 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  rw [cuspDiv1_K13_eq_single] at h1
  rw [cuspDiv2_K13_eq_single] at h2
  have hu1 : u = Place.fin cuspPlace1_K13 := by
    by_contra hne; exact h1 (Finsupp.single_eq_of_ne hne)
  have hu2 : u = Place.fin cuspPlace2_K13 := by
    by_contra hne; exact h2 (Finsupp.single_eq_of_ne hne)
  apply cuspDiv1_ne_cuspDiv2 K13.ofOK
  rw [cuspDiv1_K13_eq_single, cuspDiv2_K13_eq_single, ← hu1, hu2]

private lemma seven_smul_cuspDiv1_le_F1 :
    (7 : ℤ) • cuspDiv1 K13.ofOK ≤ divHom 6 F1_V6_K13 F1_V6_K13_ne_zero := by
  intro u
  have h := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) u
  rw [F1_ratio_K13, divFuncRaw_apply, ordAt_div] at h
  simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.sub_apply] at h ⊢
  rcases cuspDiv1_K13_disj_cuspDiv2_K13 u with hu | hc2u
  · rw [hu, mul_zero]; exact divHom_nonneg 6 F1_V6_K13 F1_V6_K13_ne_zero u
  · have hb := divHom_nonneg 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero u
    simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply,
      Finsupp.zero_apply] at hb
    rw [hc2u, sub_zero] at h; linarith

private lemma seven_smul_cuspDiv2_le_F1Conj :
    (7 : ℤ) • cuspDiv2 K13.ofOK ≤ divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero := by
  intro u
  have h := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) u
  rw [F1_ratio_K13, divFuncRaw_apply, ordAt_div] at h
  simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.sub_apply] at h ⊢
  rcases cuspDiv1_K13_disj_cuspDiv2_K13 u with hc1u | hu
  · have ha := divHom_nonneg 6 F1_V6_K13 F1_V6_K13_ne_zero u
    simp only [divHom, Finsupp.add_apply, divFuncRaw_apply, Finsupp.smul_apply,
      Finsupp.zero_apply] at ha
    rw [hc1u, zero_sub] at h; linarith
  · rw [hu, mul_zero]; exact divHom_nonneg 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero u

private lemma disjoint_rat_NF1_imp_K13_cusps {X : Stage2.Div ℚ} (hX : 0 ≤ X)
    (hdisj : Disjoint X.support (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support) :
    Disjoint (mapDiv ratToK13 X).support (divHom 6 F1_V6_K13 F1_V6_K13_ne_zero).support ∧
    Disjoint (mapDiv ratToK13 X).support (divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero).support ∧
    Disjoint (mapDiv ratToK13 X).support (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK).support := by
  have hdN := disjoint_mapDiv_divHom ratToK13 NF1_V12_rat_ne_zero hX hdisj
  have hNF1_K_ne : mapV 12 ratToK13 NF1_V12_rat ≠ 0 := by
    rw [mapV_ratToK13_NF1]; exact mulV_ne_zero F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero
  have hdiv_prod : divHom 12 (mapV 12 ratToK13 NF1_V12_rat) hNF1_K_ne =
      divHom 6 F1_V6_K13 F1_V6_K13_ne_zero + divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero := by
    have hcongr : ∀ {u v : V 12 K13} (hu : u ≠ 0) (hv : v ≠ 0), u = v →
        divHom 12 u hu = divHom 12 v hv := by rintro _ _ _ _ rfl; rfl
    rw [hcongr _ (mulV_ne_zero F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero) mapV_ratToK13_NF1,
      divHom_mulV 6 6 F1_V6_K13 F1Conj_V6_K13 F1_V6_K13_ne_zero F1Conj_V6_K13_ne_zero]
  have hd1 : Disjoint (mapDiv ratToK13 X).support (divHom 6 F1_V6_K13 F1_V6_K13_ne_zero).support := by
    rw [Finset.disjoint_left]; intro v hv h1
    have h0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdN hv)
    rw [hdiv_prod, Finsupp.add_apply] at h0
    have ha := divHom_nonneg 6 F1_V6_K13 F1_V6_K13_ne_zero v
    have hb := divHom_nonneg 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v
    simp only [Finsupp.zero_apply] at ha hb
    exact (Finsupp.mem_support_iff.mp h1) (by omega)
  have hd2 : Disjoint (mapDiv ratToK13 X).support (divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero).support := by
    rw [Finset.disjoint_left]; intro v hv h2
    have h0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdN hv)
    rw [hdiv_prod, Finsupp.add_apply] at h0
    have ha := divHom_nonneg 6 F1_V6_K13 F1_V6_K13_ne_zero v
    have hb := divHom_nonneg 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero v
    simp only [Finsupp.zero_apply] at ha hb
    exact (Finsupp.mem_support_iff.mp h2) (by omega)
  have hdC : Disjoint (mapDiv ratToK13 X).support (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK).support := by
    rw [Finset.disjoint_left]; intro v hv hvC
    have h0a := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd1 hv)
    have h0b := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd2 hv)
    have h1v := seven_smul_cuspDiv1_le_F1 v; have h2v := seven_smul_cuspDiv2_le_F1Conj v
    simp only [Finsupp.smul_apply, smul_eq_mul, h0a, h0b] at h1v h2v
    have hn1 := cuspDiv1_nonneg K13.ofOK v; have hn2 := cuspDiv2_nonneg K13.ofOK v
    simp only [Finsupp.zero_apply] at hn1 hn2
    rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hvC; omega
  exact ⟨hd1, hd2, hdC⟩

private lemma disjoint_rat_NF1_imp_L_cusps {L : Type*} [Field L] [CharZero L] (φ : K13 →+* L)
    {X : Stage2.Div ℚ} (hX : 0 ≤ X)
    (hdisj : Disjoint X.support (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support) :
    Disjoint (mapDiv (φ.comp ratToK13) X).support
      (mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)).support := by
  rw [mapDiv_comp]
  obtain ⟨hd1, hd2, _⟩ := disjoint_rat_NF1_imp_K13_cusps hX hdisj
  have hXK_nn : 0 ≤ mapDiv ratToK13 X := by
    rw [mapDiv, specDiv_of_nonneg (R := ℚ) ratToK13 hX]
    exact specEff_nonneg (R := ℚ) ratToK13 hX
  have hd1L := disjoint_mapDiv_divHom φ F1_V6_K13_ne_zero hXK_nn hd1
  have hd2L := disjoint_mapDiv_divHom φ F1Conj_V6_K13_ne_zero hXK_nn hd2
  have hF1L_ne : mapV 6 φ F1_V6_K13 ≠ 0 := fun h0 => F1_V6_K13_ne_zero (by
    funext m; exact φ.injective ((congrFun h0 m).trans (map_zero φ).symm))
  have hF1cL_ne : mapV 6 φ F1Conj_V6_K13 ≠ 0 := fun h0 => F1Conj_V6_K13_ne_zero (by
    funext m; exact φ.injective ((congrFun h0 m).trans (map_zero φ).symm))
  have hle1 : (7 : ℤ) • mapDiv φ (cuspDiv1 K13.ofOK) ≤ divHom 6 (mapV 6 φ F1_V6_K13) hF1L_ne := by
    have hnn : 0 ≤ mapDiv φ (divHom 6 F1_V6_K13 F1_V6_K13_ne_zero - (7 : ℤ) • cuspDiv1 K13.ofOK) := by
      rw [mapDiv, specDiv_of_nonneg (R := K13) φ (sub_nonneg.mpr seven_smul_cuspDiv1_le_F1)]
      exact specEff_nonneg (R := K13) φ _
    rw [map_sub, mapDiv_divHom φ F1_V6_K13 F1_V6_K13_ne_zero, map_zsmul] at hnn
    exact sub_nonneg.mp hnn
  have hle2 : (7 : ℤ) • mapDiv φ (cuspDiv2 K13.ofOK) ≤ divHom 6 (mapV 6 φ F1Conj_V6_K13) hF1cL_ne := by
    have hnn : 0 ≤ mapDiv φ (divHom 6 F1Conj_V6_K13 F1Conj_V6_K13_ne_zero - (7 : ℤ) • cuspDiv2 K13.ofOK) := by
      rw [mapDiv, specDiv_of_nonneg (R := K13) φ (sub_nonneg.mpr seven_smul_cuspDiv2_le_F1Conj)]
      exact specEff_nonneg (R := K13) φ _
    rw [map_sub, mapDiv_divHom φ F1Conj_V6_K13 F1Conj_V6_K13_ne_zero, map_zsmul] at hnn
    exact sub_nonneg.mp hnn
  rw [Finset.disjoint_left]; intro v hv hvC
  have h0a := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd1L hv)
  have h0b := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd2L hv)
  have h1 := hle1 v; have h2 := hle2 v
  simp only [Finsupp.smul_apply, smul_eq_mul, h0a, h0b] at h1 h2
  have hn1 : 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) v := by
    simpa [Finsupp.zero_apply] using (show 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) by
      rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv1_nonneg _)]
      exact specEff_nonneg (R := K13) φ _) v
  have hn2 : 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) v := by
    simpa [Finsupp.zero_apply] using (show 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) by
      rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv2_nonneg _)]
      exact specEff_nonneg (R := K13) φ _) v
  rw [map_add, Finsupp.mem_support_iff, Finsupp.add_apply] at hvC
  omega

/-- **Kummer-Weil Coboundary Formula**:
Let `L` be an algebraically closed char-0 extension of `K13` (`φ := algebraMap K13 L`),
`x : Pic0 ℚ`, `D : Stage2.Div ℚ` a purely affine degree-0 divisor representing `x` avoiding
`divHom 12 NF1_V12_rat`, and `z : Pic0 L` satisfying `pi7Endo z = mapPic0 (φ.comp ratToK13) x`.
Then there exists `α : L` (`α ≠ 0`) such that:
1. `α ^ 7 * φ (evalDiv F1_ratio_K13 (mapDiv ratToK13 D)) = 1`, AND
2. For EVERY `g : L ≃ₐ[K13] L`,
   `(weilPairC φ ⟨mapPic0 g.toRingHom z - z, _⟩).val = g α / α`! -/
theorem weilPairC_coboundary {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] [Algebra K13 L]
    {x : Pic0 ℚ} {D : Stage2.Div ℚ} (hD : degDiv D = 0) (hx : mkPic0 D hD = x)
    (hD_inf : ∀ p : InfPlace, D (Place.inf p) = 0)
    (hD_disj : Disjoint D.support (divHom 12 NF1_V12_rat NF1_V12_rat_ne_zero).support)
    {z : Pic0 L} (hz : pi7Endo z = mapPic0 ((algebraMap K13 L).comp ratToK13) x) :
    ∃ (α : L) (_ : α ≠ 0),
      α ^ 7 * algebraMap K13 L (evalDiv F1_ratio_K13 (mapDiv ratToK13 D)) = 1 ∧
      ∀ g : L ≃ₐ[K13] L,
        (weilPairC (algebraMap K13 L) ⟨mapPic0 g.toRingHom z - z, by
          change pi7Endo (mapPic0 g.toRingHom z - z) = 0
          rw [map_sub, ← mapPic0_pi7Endo, hz]
          have hcomp : g.toRingHom.comp ((algebraMap K13 L).comp ratToK13) =
              (algebraMap K13 L).comp ratToK13 := by
            ext q; exact g.commutes (ratToK13 q)
          rw [← mapPic0_comp, hcomp, sub_self]⟩).val = g α / α := by
  let φ : K13 →+* L := algebraMap K13 L
  let Csum := mapDiv φ (cuspDiv1 K13.ofOK + cuspDiv2 K13.ofOK)
  let C12 := mapDiv φ (cuspDiv1 K13.ofOK - cuspDiv2 K13.ofOK)
  have hD_pos_nn : 0 ≤ divPosPart D := divPosPart_nonneg D
  have hD_neg_nn : 0 ≤ divNegPart D := divNegPart_nonneg D
  have hD_sub : D = divPosPart D - divNegPart D := (divPosPart_sub_divNegPart D).symm
  have hpos_sub : (divPosPart D).support ⊆ D.support := fun v hv => by
    rw [Finsupp.mem_support_iff] at hv ⊢
    intro h0; exact hv (by simp [divPosPart, h0])
  have hneg_sub : (divNegPart D).support ⊆ D.support := fun v hv => by
    rw [Finsupp.mem_support_iff] at hv ⊢
    intro h0; exact hv (by simp [divNegPart, h0])
  have hD_pos_disjL := disjoint_rat_NF1_imp_L_cusps φ hD_pos_nn (Finset.disjoint_of_subset_left hpos_sub hD_disj)
  have hD_neg_disjL := disjoint_rat_NF1_imp_L_cusps φ hD_neg_nn (Finset.disjoint_of_subset_left hneg_sub hD_disj)
  have hD_L_disj : Disjoint (mapDiv (φ.comp ratToK13) D).support Csum.support := by
    rw [hD_sub, map_sub, Finset.disjoint_right]; intro v hvC
    exact Finsupp.notMem_support_iff.mpr (by
      rw [Finsupp.sub_apply,
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hD_pos_disjL hvC),
        Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hD_neg_disjL hvC),
        sub_self])
  obtain ⟨E, hE, hEz, hE_disj, _, heval1⟩ := evalDiv_F1_ratio_pi7Div_eq_one_of_algClosed φ z
  have hpiE_disj := (disjoint_T2Div_cuspSum φ hE_disj).2
  have hdiff_deg : degDiv (T2Div E + (3 : ℤ) • E - mapDiv (φ.comp ratToK13) D) = 0 := by
    rw [map_sub, map_add, map_zsmul, degDiv_T2Div, degDiv_mapDiv, hE, hD]; ring
  have hdiff_zero : mkPic0 (T2Div E + (3 : ℤ) • E - mapDiv (φ.comp ratToK13) D) hdiff_deg = 0 := by
    rw [mkPic0_sub (by rw [map_add, map_zsmul, degDiv_T2Div, hE]; ring) (by rw [degDiv_mapDiv, hD])]
    have h1 : mkPic0 (T2Div E + (3 : ℤ) • E) (by rw [map_add, map_zsmul, degDiv_T2Div, hE]; ring) =
        pi7Endo (mkPic0 E hE) := rfl
    rw [h1, hEz, hz, ← mapDiv_mkPic0 (hD := hD), hx, sub_self]
  obtain ⟨f, hf⟩ := (mkPic0_eq_zero_iff hdiff_deg).mp hdiff_zero
  have hf_av : ∀ v ∈ Csum.support, ordAt v f = 0 := fun v hv => by
    rw [← divFuncRaw_apply, hf, Finsupp.sub_apply,
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hpiE_disj hv),
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hD_L_disj hv), sub_self]
  have hC12_sub : C12.support ⊆ Csum.support := fun v hv => by
    rw [show C12 = mapDiv φ (cuspDiv1 K13.ofOK) - mapDiv φ (cuspDiv2 K13.ofOK) from map_sub _ _ _,
      Finsupp.mem_support_iff, Finsupp.sub_apply] at hv
    rw [show Csum = mapDiv φ (cuspDiv1 K13.ofOK) + mapDiv φ (cuspDiv2 K13.ofOK) from map_add _ _ _,
      Finsupp.mem_support_iff, Finsupp.add_apply]
    have h1 : 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) v := by
      simpa [Finsupp.zero_apply] using (show 0 ≤ mapDiv φ (cuspDiv1 K13.ofOK) by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv1_nonneg _)]
        exact specEff_nonneg (R := K13) φ _) v
    have h2 : 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) v := by
      simpa [Finsupp.zero_apply] using (show 0 ≤ mapDiv φ (cuspDiv2 K13.ofOK) by
        rw [mapDiv, specDiv_of_nonneg (R := K13) φ (cuspDiv2_nonneg _)]
        exact specEff_nonneg (R := K13) φ _) v
    omega
  let α : L := evalDiv f C12
  have hα_ne : α ≠ 0 := by
    unfold α evalDiv
    exact Finset.prod_ne_zero_iff.mpr fun v hv => zpow_ne_zero _ (normRes_ne_zero v (hf_av v (hC12_sub hv)))
  refine ⟨α, hα_ne, ?_, ?_⟩
  · have hdiv_F1 : divFuncRaw (mapFuncU φ F1_ratio_K13) = (7 : ℤ) • C12 := by
      rw [← mapDiv_divFuncRaw, divFuncRaw_F1_ratio, map_zsmul]
    have hf_disj_C12 : Disjoint (divFuncRaw f).support C12.support := by
      rw [Finset.disjoint_right]; intro v hv
      exact Finsupp.notMem_support_iff.mpr (by rw [divFuncRaw_apply]; exact hf_av v (hC12_sub hv))
    have hrec := weil_reciprocity_pow7 hdiv_F1 hf_disj_C12
    have hord_F1_of_disj : ∀ {X : Stage2.Div L}, Disjoint X.support C12.support →
        ∀ v ∈ X.support, ordAt v (mapFuncU φ F1_ratio_K13) = 0 := fun hX v hv => by
      have h0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hX hv)
      have h1 := congrFun (congrArg DFunLike.coe hdiv_F1) v
      rw [divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul, h0, mul_zero] at h1
      exact h1
    have hD_L_disjC12 : Disjoint (mapDiv (φ.comp ratToK13) D).support C12.support :=
      Finset.disjoint_of_subset_right hC12_sub hD_L_disj
    have hmul_rec : evalDiv (mapFuncU φ F1_ratio_K13) (divFuncRaw f) *
        evalDiv (mapFuncU φ F1_ratio_K13) (mapDiv (φ.comp ratToK13) D) = 1 := by
      rw [← evalDiv_add _ (hord_F1_of_disj hf_disj_C12) (hord_F1_of_disj hD_L_disjC12),
        hf, sub_add_cancel, heval1]
    have hmap_eval_D : φ (evalDiv F1_ratio_K13 (mapDiv ratToK13 D)) =
        evalDiv (mapFuncU φ F1_ratio_K13) (mapDiv (φ.comp ratToK13) D) := by
      have hpart_eval : ∀ {X : Stage2.Div ℚ} (hX : 0 ≤ X), X.support ⊆ D.support →
          φ (evalDiv F1_ratio_K13 (mapDiv ratToK13 X)) =
            evalDiv (mapFuncU φ F1_ratio_K13) (mapDiv (φ.comp ratToK13) X) := by
        intro X hX hXsub
        have hXK_nn : 0 ≤ mapDiv ratToK13 X := by
          rw [mapDiv, specDiv_of_nonneg (R := ℚ) ratToK13 hX]
          exact specEff_nonneg (R := ℚ) ratToK13 hX
        have hX_inf : ∀ p : InfPlace, X (Place.inf p) = 0 := fun p => by
          by_contra hne
          exact (Finsupp.mem_support_iff.mp (hXsub (Finsupp.mem_support_iff.mpr hne))) (hD_inf p)
        have hXK_inf := mapDiv_inf_eq_zero_of_affine ratToK13 hX hX_inf
        obtain ⟨_, _, hdC⟩ := disjoint_rat_NF1_imp_K13_cusps hX (Finset.disjoint_of_subset_left hXsub hD_disj)
        have hfK : ∀ v ∈ (mapDiv ratToK13 X).support, ordAt v F1_ratio_K13 = 0 := fun v hv => by
          have h1 := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) v
          rw [divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul] at h1
          have h0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdC hv)
          rw [Finsupp.add_apply] at h0
          have a1 := cuspDiv1_nonneg K13.ofOK v; have a2 := cuspDiv2_nonneg K13.ofOK v
          simp only [Finsupp.zero_apply] at a1 a2
          rw [Finsupp.sub_apply] at h1; omega
        rw [mapDiv_comp]
        exact map_evalDiv_of_affine φ hXK_nn hXK_inf F1_ratio_K13 hfK
      have hord_K : ∀ {X : Stage2.Div ℚ} (hX : 0 ≤ X), X.support ⊆ D.support →
          ∀ v ∈ (mapDiv ratToK13 X).support, ordAt v F1_ratio_K13 = 0 := fun hX hXsub v hv => by
        obtain ⟨_, _, hdC⟩ := disjoint_rat_NF1_imp_K13_cusps hX (Finset.disjoint_of_subset_left hXsub hD_disj)
        have h1 := congrFun (congrArg DFunLike.coe divFuncRaw_F1_ratio) v
        rw [divFuncRaw_apply, Finsupp.smul_apply, smul_eq_mul] at h1
        have h0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdC hv)
        rw [Finsupp.add_apply] at h0
        have a1 := cuspDiv1_nonneg K13.ofOK v; have a2 := cuspDiv2_nonneg K13.ofOK v
        simp only [Finsupp.zero_apply] at a1 a2
        rw [Finsupp.sub_apply] at h1; omega
      have hord_KD : ∀ v ∈ (mapDiv ratToK13 D).support, ordAt v F1_ratio_K13 = 0 := fun v hv => by
        rw [hD_sub, map_sub, Finsupp.mem_support_iff, Finsupp.sub_apply] at hv
        by_cases h1 : mapDiv ratToK13 (divPosPart D) v ≠ 0
        · exact hord_K hD_pos_nn hpos_sub v (Finsupp.mem_support_iff.mpr h1)
        · push Not at h1
          exact hord_K hD_neg_nn hneg_sub v (Finsupp.mem_support_iff.mpr (by omega))
      have hne_negK : evalDiv F1_ratio_K13 (mapDiv ratToK13 (divNegPart D)) ≠ 0 := by
        unfold evalDiv
        exact Finset.prod_ne_zero_iff.mpr fun v hv =>
          zpow_ne_zero _ (normRes_ne_zero v (hord_K hD_neg_nn hneg_sub v hv))
      have hD_add_neg : D + divNegPart D = divPosPart D := by
        conv_lhs => arg 1; rw [hD_sub]
        exact sub_add_cancel _ _
      have hmul_K : evalDiv F1_ratio_K13 (mapDiv ratToK13 D) *
          evalDiv F1_ratio_K13 (mapDiv ratToK13 (divNegPart D)) =
          evalDiv F1_ratio_K13 (mapDiv ratToK13 (divPosPart D)) := by
        rw [← evalDiv_add F1_ratio_K13 hord_KD (hord_K hD_neg_nn hneg_sub),
          ← map_add, hD_add_neg]
      have hmul_L : evalDiv (mapFuncU φ F1_ratio_K13) (mapDiv (φ.comp ratToK13) D) *
          evalDiv (mapFuncU φ F1_ratio_K13) (mapDiv (φ.comp ratToK13) (divNegPart D)) =
          evalDiv (mapFuncU φ F1_ratio_K13) (mapDiv (φ.comp ratToK13) (divPosPart D)) := by
        rw [← evalDiv_add _ (hord_F1_of_disj hD_L_disjC12)
          (hord_F1_of_disj (Finset.disjoint_of_subset_right hC12_sub hD_neg_disjL)),
          ← map_add, hD_add_neg]
      have hne_negL : evalDiv (mapFuncU φ F1_ratio_K13) (mapDiv (φ.comp ratToK13) (divNegPart D)) ≠ 0 := by
        rw [← hpart_eval hD_neg_nn hneg_sub]
        exact fun h0 => hne_negK (φ.injective (by rwa [map_zero]))
      have h1 := congrArg φ hmul_K
      rw [map_mul, hpart_eval hD_neg_nn hneg_sub, hpart_eval hD_pos_nn hpos_sub, ← hmul_L] at h1
      exact mul_right_cancel₀ hne_negL h1
    change α ^ 7 * φ (evalDiv F1_ratio_K13 (mapDiv ratToK13 D)) = 1
    rw [hmap_eval_D, ← hrec]
    exact hmul_rec
  · intro g
    have hgφ : g.toRingHom.comp φ = φ := by ext c; exact g.commutes c
    have hgφq : g.toRingHom.comp (φ.comp ratToK13) = φ.comp ratToK13 := by
      ext q; exact g.commutes (ratToK13 q)
    have hgE_disj := disjoint_mapDiv_gal_cuspSum g hE_disj
    have hdiffE_disj : Disjoint (mapDiv g.toRingHom E - E).support Csum.support := by
      rw [Finset.disjoint_right]; intro v hvC
      exact Finsupp.notMem_support_iff.mpr (by
        rw [Finsupp.sub_apply,
          Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hgE_disj hvC),
          Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hE_disj hvC), sub_self])
    have hdiv_gf : divFuncRaw (mapFuncU g.toRingHom f / f) =
        T2Div (mapDiv g.toRingHom E - E) + (3 : ℤ) • (mapDiv g.toRingHom E - E) := by
      rw [div_eq_mul_inv, divFuncRaw_mul, divFuncRaw_inv, ← mapDiv_divFuncRaw, hf,
        map_sub, map_add, mapDiv_T2Div, map_zsmul, ← mapDiv_comp, hgφq, map_sub, smul_sub]
      abel
    have hspec_g := weilPairC_spec φ
      (u := ⟨mapPic0 g.toRingHom z - z, by
        change pi7Endo (mapPic0 g.toRingHom z - z) = 0
        rw [map_sub, ← mapPic0_pi7Endo, hz, ← mapPic0_comp, hgφq, sub_self]⟩)
      (E := mapDiv g.toRingHom E - E)
      (hE := by rw [map_sub, degDiv_mapDiv, hE, sub_self])
      (f := mapFuncU g.toRingHom f / f)
      (by rw [mkPic0_sub (by rw [degDiv_mapDiv, hE]) hE, ← mapDiv_mkPic0 (hD := hE), hEz])
      hdiffE_disj hdiv_gf
    have hgf_av : ∀ v ∈ Csum.support, ordAt v (mapFuncU g.toRingHom f) = 0 := fun v hv => by
      have h1 := congrFun (congrArg DFunLike.coe hdiv_gf) v
      rw [div_eq_mul_inv, divFuncRaw_mul, divFuncRaw_inv, Finsupp.add_apply, Finsupp.neg_apply,
        divFuncRaw_apply, divFuncRaw_apply, hf_av v hv, neg_zero, add_zero] at h1
      rw [h1]
      exact Finsupp.notMem_support_iff.mp
        (Finset.disjoint_right.mp (disjoint_T2Div_cuspSum φ hdiffE_disj).2 hv)
    have hgf_eval : evalDiv (mapFuncU g.toRingHom f) C12 = g α := by
      have h := map_evalDiv_cuspDiff φ g.toRingHom f hf_av
      rw [hgφ] at h
      exact h.symm
    have hmul_div : evalDiv (mapFuncU g.toRingHom f / f) C12 * α = g α := by
      rw [← hgf_eval, ← evalDiv_mul (mapFuncU g.toRingHom f / f) f
        (fun v hv => by
          rw [div_eq_mul_inv, ordAt_mul, ordAt_inv, hgf_av v (hC12_sub hv), hf_av v (hC12_sub hv),
            neg_zero, add_zero])
        (fun v hv => hf_av v (hC12_sub hv)),
        div_mul_cancel]
    rw [hspec_g]
    exact eq_div_of_mul_eq hα_ne hmul_div

end Stage3
end BdmtvSplitCartan13
