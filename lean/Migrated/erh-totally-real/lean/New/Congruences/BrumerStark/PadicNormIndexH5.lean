import Lib.General.Algebra.FittingIdealInclusionEquality
import Lib.General.NumberTheory.CoefficientRings
import New.Congruences.BrumerStark.DyadicConeIndex
import New.Congruences.BrumerStark.ProjectedOrbitH5
import New.Congruences.FirstOrder.CyclicLayerRibetIndex
import New.Congruences.FirstOrder.RitterWeissLayerFitting

/-!
# Brumer–Stark Node H5: `ℤ_[p]`-Norm Indices, Dyadic `RibetIndexComparison`, and `CyclicLayerRibetIndex.supportedConeBound`

This file bridges the analytic H5 class-number / Euler-factor identities (`DyadicConeIndex`,
`ProjectedClassGroupMinus`, `ProjectedOrbitH5`) directly into the algebraic DVR-length and
Fitting-equality interfaces consumed by BOTH the dyadic (`ERH.DKSWAtTwoInput`) and odd
(`ERH.DasguptaKakdeOddInput`) Brumer–Stark paths:

1. **`ℤ_[p]`-DVR `addVal`, `Module.length`, and `Nat.card` from rational norms (ALL primes `p`,
   including `p = 2`):**
   * `New.BrumerStark.padicInt_addVal_natCast` & `padicInt_addVal_intCast`:
     `New.addVal ℤ_[p] (n : ℤ_[p]) = (n.factorization p : ℕ∞)`.
   * `New.BrumerStark.padicInt_addVal_eq_of_rat_complexNorm`:
     if `z : ℤ_[p]` maps to a rational `q : ℚ` in `PadicAlgCl p` with `‖(q : ℂ)‖ = (N : ℝ)`
     (`N ≠ 0`), then `New.addVal ℤ_[p] z = (N.factorization p : ℕ∞)`.
   * `New.BrumerStark.length_and_card_quotient_span_of_norm_rat`:
     for ANY finite free `ℤ_[p]`-algebra `R` and `θ : R` with rational norm `q` of complex norm
     `(N : ℝ)` (`N ≠ 0`), `Module.length ℤ_[p] (R ⧸ Ideal.span {θ}) = (N.factorization p : ℕ∞)`
     and `Nat.card (R ⧸ Ideal.span {θ}) = p ^ N.factorization p`.

2. **Exact freeness & odd-character norm formula on `minusGroupRing ℤ_[p] G c` (ALL primes `p`,
   including `p = 2` without inverting `2`!):**
   * `New.BrumerStark.minusGroupRing_basis`: explicit `O`-basis of `minusGroupRing O G c`
     indexed by `G ⧸ Subgroup.zpowers c` over ANY commutative ring `O`.
   * `New.BrumerStark.algebraMap_norm_minusGroupRing_eq_prod_odd`:
     `algebraMap ℤ_[p] (PadicAlgCl p) (Algebra.norm ℤ_[p] θ) = ∏ χ ∈ oddChars, eval χ θ`.
   * `New.BrumerStark.dyadic_layer_ribetIndexComparison_and_fitt_eq`:
     on the ACTUAL dyadic cyclotomic-layer cone `M` of `DyadicLayerIndex.lean` over
     `A = minusGroupRing ℤ_[2] G c`, for ANY integral `θ_ℤ : ℤ[G]` whose odd-character evaluations
     match the `S_c`-depleted `prime`-smoothed `L(0, ψ)` values and ANY square presentation matrix
     `Mat` of `A ⊗[ℤ[G]] M` over `A`, constructs `ERH.DKRibet.RibetIndexComparison Mat.det θ`
     and deduces `Mat.det ∈ Ideal.span {θ} → Ideal.span {Mat.det} = Ideal.span {θ}` (directly
     feeding `RitterWeissLayerFitting.layer_fitting_of_upperDet`).

3. **Direct producer of `LayerRibetDatum.supportedConeBound` (`CyclicLayerRibetIndex.lean:289`):**
   * `New.BrumerStark.card_cyclicRoster_coeff_quotient_eq_pow_addVal_norm`:
     `Nat.card (Coeff j ⧸ Ideal.span {x}) = p ^ (New.addVal ℤ_[p] (Algebra.norm ℤ_[p] x)).toNat`.
   * `New.BrumerStark.prod_card_cyclicRoster_eq_pow_factorization`:
     evaluates `∏ i : J, Nat.card (O i ⧸ Ideal.span {valueAt D.cyclic i.val θ})` as
     `p ^ L_nat.factorization p` whenever the orbit-norm product is rational of complex norm `L_nat`.
   * `New.BrumerStark.supportedConeBound_of_card_dvd_factorization`:
     directly constructs `D.supportedConeBound M P` (`CyclicLayerRibetIndex.ConeSquare.of_square.h5`)!
-/

noncomputable section

open Finset Module NumberField Polynomial Subgroup QuotientGroup IsDiscreteValuationRing
open New.OddPart.RitterWeiss.Tate New.OddPart.SelmerLayer ERH.DKRibet
open scoped Classical NumberField TensorProduct MonoidAlgebra DiscreteCoefficients

namespace New.BrumerStark

/-! ## Section 1: `ℤ_[p]`-DVR `addVal`, `Module.length`, and `Nat.card` from rational norms -/

section PadicIntNormLength

variable (p : ℕ) [Fact p.Prime]

private lemma padicInt_addVal_prime :
    let _ : New.ThePrime p := @New.ThePrime.mk p ⟨Fact.out⟩
    addVal ℤ_[p] (p : ℤ_[p]) = 1 := by
  intro _
  have hirr : Irreducible (p : ℤ_[p]) := PadicInt.irreducible_p
  exact addVal_uniformizer (R := ℤ_[p]) hirr

/-- Exact DVR `addVal` of a nonzero natural number in `ℤ_[p]`:
`addVal ℤ_[p] (n : ℤ_[p]) = (n.factorization p : ℕ∞)`. -/
theorem padicInt_addVal_natCast {n : ℕ} (hn : n ≠ 0) :
    let _ : New.ThePrime p := @New.ThePrime.mk p ⟨Fact.out⟩
    addVal ℤ_[p] (n : ℤ_[p]) = (n.factorization p : ℕ∞) := by
  intro _
  have hp : p.Prime := Fact.out
  let k := n.factorization p
  let m := n / p ^ k
  have hnm : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm_cop : Nat.Coprime p m := Nat.coprime_ordCompl hp hn
  have hm_not_dvd : ¬ p ∣ m := fun hd ↦ hp.not_dvd_one (hm_cop ▸ Nat.dvd_gcd dvd_rfl hd)
  have hm_unit : IsUnit (m : ℤ_[p]) := by
    by_contra hnu
    obtain ⟨q, hq⟩ : (p : ℤ_[p]) ∣ (m : ℤ_[p]) := by
      have hmem : (m : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
        (IsLocalRing.mem_maximalIdeal _).2 hnu
      rw [← Ideal.mem_span_singleton]
      have hmax : IsLocalRing.maximalIdeal ℤ_[p] = Ideal.span {(p : ℤ_[p])} :=
        IsDiscreteValuationRing.irreducible_iff_uniformizer (p : ℤ_[p]) |>.1 PadicInt.irreducible_p
      rwa [← hmax]
    have h0 : PadicInt.toZMod (m : ℤ_[p]) = 0 := by
      rw [hq, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [map_natCast] at h0
    exact hm_not_dvd ((ZMod.natCast_eq_zero_iff m p).1 h0)
  rw [← hnm, Nat.cast_mul, Nat.cast_pow, addVal_mul, addVal_pow,
    padicInt_addVal_prime p, addVal_eq_zero_iff.2 hm_unit, add_zero, nsmul_eq_mul, mul_one, hnm]

/-- Exact DVR `addVal` of a nonzero integer in `ℤ_[p]`:
`addVal ℤ_[p] (m : ℤ_[p]) = (m.natAbs.factorization p : ℕ∞)`. -/
theorem padicInt_addVal_intCast {m : ℤ} (hm : m ≠ 0) :
    let _ : New.ThePrime p := @New.ThePrime.mk p ⟨Fact.out⟩
    addVal ℤ_[p] (m : ℤ_[p]) = (m.natAbs.factorization p : ℕ∞) := by
  intro _
  rcases Int.natAbs_eq m with hpos | hneg
  · conv_lhs => rw [hpos]
    rw [Int.cast_natCast]
    exact padicInt_addVal_natCast p (Int.natAbs_ne_zero.2 hm)
  · conv_lhs => rw [hneg]
    rw [Int.cast_neg, Int.cast_natCast]
    have hneg_eq : (-(m.natAbs : ℤ_[p])) = (-1 : ℤ_[p]) * (m.natAbs : ℤ_[p]) := by ring
    rw [hneg_eq, addVal_mul, addVal_eq_zero_iff.2 isUnit_neg_one, zero_add]
    exact padicInt_addVal_natCast p (Int.natAbs_ne_zero.2 hm)

/-- **Rational-norm bridge:** if `z : ℤ_[p]` has `algebraMap ℤ_[p] (PadicAlgCl p) z = algebraMap ℚ (PadicAlgCl p) q`
for some `q : ℚ` with `‖(q : ℂ)‖ = (N : ℝ)` (`N ≠ 0`), then `z = ±(N : ℤ_[p])` and
`addVal ℤ_[p] z = (N.factorization p : ℕ∞)`! -/
theorem padicInt_addVal_eq_of_rat_complexNorm {z : ℤ_[p]} {q : ℚ} {N : ℕ} (hN : N ≠ 0)
    (hzq : algebraMap ℤ_[p] (PadicAlgCl p) z = algebraMap ℚ (PadicAlgCl p) q)
    (hqN : ‖(q : ℂ)‖ = (N : ℝ)) :
    let _ : New.ThePrime p := @New.ThePrime.mk p ⟨Fact.out⟩
    addVal ℤ_[p] z = (N.factorization p : ℕ∞) := by
  intro _
  have hq_abs : |(q : ℝ)| = (N : ℝ) := by
    have h1 : ((q : ℂ)) = (((q : ℝ) : ℂ)) := by push_cast; rfl
    rw [h1, Complex.norm_real, Real.norm_eq_abs] at hqN
    exact hqN
  have hq_cases : q = (N : ℚ) ∨ q = -(N : ℚ) := by
    rcases abs_eq (Nat.cast_nonneg (α := ℝ) N) |>.1 hq_abs with h1 | h2
    · left; exact Rat.cast_injective (α := ℝ) (by simpa using h1)
    · right; exact Rat.cast_injective (α := ℝ) (by simpa using h2)
  have hinj : Function.Injective (algebraMap ℤ_[p] (PadicAlgCl p)) :=
    FaithfulSMul.algebraMap_injective ℤ_[p] (PadicAlgCl p)
  rcases hq_cases with rfl | rfl
  · have hzN : z = (N : ℤ_[p]) := hinj (by simpa using hzq)
    rw [hzN]
    exact padicInt_addVal_natCast p hN
  · have hzN : z = -(N : ℤ_[p]) := hinj (by simpa using hzq)
    rw [hzN]
    have hneg_eq : (-(N : ℤ_[p])) = (-1 : ℤ_[p]) * (N : ℤ_[p]) := by ring
    rw [hneg_eq, addVal_mul, addVal_eq_zero_iff.2 isUnit_neg_one, zero_add]
    exact padicInt_addVal_natCast p hN

/-- **Exact `Module.length` and `Nat.card` of `R ⧸ Ideal.span {θ}` for ANY finite free `ℤ_[p]`-algebra `R`:**
if `Algebra.norm ℤ_[p] θ` maps to `q : ℚ` in `PadicAlgCl p` with `‖(q : ℂ)‖ = (N : ℝ)` (`N ≠ 0`), then:
1. `Module.length ℤ_[p] (R ⧸ Ideal.span {θ}) = (N.factorization p : ℕ∞)` (in particular `≠ ⊤`);
2. `Nat.card (R ⧸ Ideal.span {θ}) = p ^ N.factorization p`. -/
theorem length_and_card_quotient_span_of_norm_rat
    {R : Type} [CommRing R] [Algebra ℤ_[p] R] [Module.Free ℤ_[p] R] [Module.Finite ℤ_[p] R]
    (θ : R) {q : ℚ} {N : ℕ} (hN : N ≠ 0)
    (hnorm : algebraMap ℤ_[p] (PadicAlgCl p) (Algebra.norm ℤ_[p] θ) = algebraMap ℚ (PadicAlgCl p) q)
    (hqN : ‖(q : ℂ)‖ = (N : ℝ)) :
    Module.length ℤ_[p] (R ⧸ Ideal.span {θ}) = (N.factorization p : ℕ∞) ∧
    Nat.card (R ⧸ Ideal.span {θ}) = p ^ N.factorization p := by
  let _ : New.ThePrime p := @New.ThePrime.mk p ⟨Fact.out⟩
  let _ : New.PadicIntegerRing ℤ_[p] p := New.OddPart.padicIntegerRingPadicInt p
  have hlen : Module.length ℤ_[p] (R ⧸ Ideal.span {θ}) = (N.factorization p : ℕ∞) := by
    rw [New.length_quotient_span_singleton_eq_addVal_norm (O := ℤ_[p]) θ]
    exact padicInt_addVal_eq_of_rat_complexNorm p hN hnorm hqN
  refine ⟨hlen, ?_⟩
  have hlt : Module.length ℤ_[p] (R ⧸ Ideal.span {θ}) < ⊤ := by
    rw [hlen]; exact WithTop.coe_lt_top _
  rw [New.card_eq_pow_length (R := ℤ_[p]) hlt, natCard_residueField_padicInt p]
  congr 1
  simp [hlen]

end PadicIntNormLength

/-! ## Section 2: Freeness, odd-character norm formula, and dyadic `RibetIndexComparison` on `minusGroupRing ℤ_[p] G c` -/

section MinusGroupRingNorm

/-- **Explicit `O`-basis of `minusGroupRing O G c` over ANY commutative ring `O` (including `ℤ_[2]`!):**
for ANY finite abelian group `G` and `c : G` with `c * c = 1` and `c ≠ 1`, choosing a section
`s : (G ⧸ Subgroup.zpowers c) → G` gives an `O`-basis `{mk (single (s q) 1)}` of `minusGroupRing O G c`! -/
def minusGroupRingBasis (O G : Type*) [CommRing O] [CommGroup G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) :
    Module.Basis (G ⧸ Subgroup.zpowers c) O (minusGroupRing O G c) := by
  classical
  let C : Subgroup G := Subgroup.zpowers c
  let s : G ⧸ C → G := Quotient.out
  have hs_mk (q : G ⧸ C) : QuotientGroup.mk (s := C) (s q) = q := Quotient.out_eq q
  have hC_elem : ∀ x ∈ C, x = 1 ∨ x = c := by
    intro x hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; rw [show k + k = 2 * k by ring, zpow_mul, zpow_ofNat, sq, hc2, one_zpow]
    · right; rw [zpow_add, zpow_mul, zpow_ofNat, sq, hc2, one_zpow, one_mul, zpow_one]
  -- Explicit `O`-linear equivalence `minusGroupRing O G c ≃ₗ[O] (G ⧸ C →₀ O)`:
  -- send `single (s q) 1 ↦ single q 1`, `single (c * s q) 1 ↦ single q (-1)`.
  let toFun0 : MonoidAlgebra O G →ₗ[O] (G ⧸ C →₀ O) :=
    { toFun := fun x ↦ x.coeff.sum fun g r ↦
        Finsupp.single (QuotientGroup.mk (s := C) g)
          ((if g = s (QuotientGroup.mk (s := C) g) then (1 : O) else -1) * r)
      map_add' := fun x y ↦ by
        have h : (x + y).coeff = x.coeff + y.coeff := rfl
        rw [h]
        exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [mul_add, Finsupp.single_add])
      map_smul' := fun a x ↦ by
        simp only [RingHom.id_apply]
        have h : (a • x).coeff = a • x.coeff := rfl
        rw [h, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
        refine Finsupp.sum_congr fun g _ ↦ ?_
        rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_left_comm] }
  have hsingle (g : G) (r : O) :
      toFun0 (MonoidAlgebra.single g r) =
        Finsupp.single (QuotientGroup.mk (s := C) g) ((if g = s (QuotientGroup.mk (s := C) g) then (1 : O) else -1) * r) := by
    dsimp only [toFun0, LinearMap.coe_mk, AddHom.coe_mk]
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  have hmul_c (g : G) :
      QuotientGroup.mk (s := C) (c * g) = QuotientGroup.mk (s := C) g ∧
      (if c * g = s (QuotientGroup.mk (s := C) g) then (1 : O) else -1) =
        -(if g = s (QuotientGroup.mk (s := C) g) then (1 : O) else -1) := by
    have hq : QuotientGroup.mk (s := C) (c * g) = QuotientGroup.mk (s := C) g := by
      rw [QuotientGroup.eq]
      have h1 : (c * g)⁻¹ * g = c := by
        rw [mul_inv_rev, mul_comm g⁻¹ c⁻¹, mul_assoc, inv_mul_cancel, mul_one]
        exact inv_eq_of_mul_eq_one_right hc2
      rw [h1]; exact Subgroup.mem_zpowers c
    refine ⟨hq, ?_⟩
    have hmem : (s (QuotientGroup.mk (s := C) g))⁻¹ * g ∈ C := by
      rw [← QuotientGroup.eq, hs_mk]
    rcases hC_elem _ hmem with h1 | h2
    · have hg : g = s (QuotientGroup.mk (s := C) g) := (inv_mul_eq_one.1 h1).symm
      have hcg : c * g ≠ s (QuotientGroup.mk (s := C) g) := fun h ↦ hc1 (by
        have h' : c * g = 1 * g := by rw [one_mul]; exact h.trans hg.symm
        exact mul_right_cancel h')
      rw [ite_eq_right hcg, ite_eq_left hg]
    · have hg_eq : g = s (QuotientGroup.mk (s := C) g) * c := by
        calc g = s (QuotientGroup.mk (s := C) g) * ((s (QuotientGroup.mk (s := C) g))⁻¹ * g) := by
              rw [← mul_assoc, mul_inv_cancel, one_mul]
          _ = s (QuotientGroup.mk (s := C) g) * c := by rw [h2]
      have hcg : c * g = s (QuotientGroup.mk (s := C) g) := by
        calc c * g = c * (s (QuotientGroup.mk (s := C) g) * c) := congrArg (c * ·) hg_eq
          _ = (c * c) * s (QuotientGroup.mk (s := C) g) := by
              rw [mul_comm (s _) c, ← mul_assoc]
          _ = s (QuotientGroup.mk (s := C) g) := by rw [hc2, one_mul]
      have hg_ne : g ≠ s (QuotientGroup.mk (s := C) g) := fun h ↦ hc1 (by
        have h' : s (QuotientGroup.mk (s := C) g) * c = s (QuotientGroup.mk (s := C) g) * 1 :=
          hg_eq.symm.trans (h.trans (mul_one _).symm)
        exact mul_left_cancel h')
      rw [ite_eq_left hcg, ite_eq_right hg_ne, neg_neg]
  let I : Submodule O (MonoidAlgebra O G) := (Ideal.span {MonoidAlgebra.single c (1 : O) + 1}).restrictScalars O
  have hker_le : I ≤ LinearMap.ker toFun0 := by
    intro y hy
    rw [LinearMap.mem_ker]
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.1 hy
    clear hy
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [mul_add, map_add, ha, hb, add_zero]
    | single g r =>
      have hmul : (MonoidAlgebra.single c (1 : O) + 1) * MonoidAlgebra.single g r =
          MonoidAlgebra.single (c * g) r + MonoidAlgebra.single g r := by
        rw [add_mul, one_mul, MonoidAlgebra.single_mul_single, one_mul]
      rw [hmul, map_add, hsingle, hsingle, (hmul_c g).1, (hmul_c g).2, neg_mul,
        ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero]
  let fwd : minusGroupRing O G c →ₗ[O] (G ⧸ C →₀ O) := Submodule.liftQ I toFun0 hker_le
  let inv : (G ⧸ C →₀ O) →ₗ[O] minusGroupRing O G c :=
    Finsupp.lsum O fun q : G ⧸ C ↦
      (Submodule.mkQ I ∘ₗ MonoidAlgebra.lsingle (s q))
  have hinv_single (q : G ⧸ C) (r : O) :
      inv (Finsupp.single q r) = Ideal.Quotient.mk _ (MonoidAlgebra.single (s q) r) := by
    change Finsupp.lsum O _ (Finsupp.single q r) = _
    rw [Finsupp.lsum_single]
    rfl
  have hleft : ∀ x : minusGroupRing O G c, inv (fwd x) = x := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ y =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        change inv (fwd (Submodule.Quotient.mk (a + b))) = Submodule.Quotient.mk (a + b)
        rw [Submodule.Quotient.mk_add, map_add, map_add, ha, hb]
      | single g r =>
        change inv (toFun0 (MonoidAlgebra.single g r)) = Ideal.Quotient.mk _ (MonoidAlgebra.single g r)
        rw [hsingle, hinv_single]
        have hmem : (s (QuotientGroup.mk (s := C) g))⁻¹ * g ∈ C := by
          rw [← QuotientGroup.eq, hs_mk]
        rcases hC_elem _ hmem with h1 | h2
        · have hg : g = s (QuotientGroup.mk (s := C) g) := (inv_mul_eq_one.1 h1).symm
          rw [ite_eq_left hg, one_mul]
          exact congrArg (Ideal.Quotient.mk _ ∘ (MonoidAlgebra.single · r)) hg.symm
        · have hg_eq : g = s (QuotientGroup.mk (s := C) g) * c := by
            calc g = s (QuotientGroup.mk (s := C) g) * ((s (QuotientGroup.mk (s := C) g))⁻¹ * g) := by
                  rw [← mul_assoc, mul_inv_cancel, one_mul]
              _ = s (QuotientGroup.mk (s := C) g) * c := by rw [h2]
          have hg_ne : g ≠ s (QuotientGroup.mk (s := C) g) := fun h ↦ hc1 (by
            have h' : s (QuotientGroup.mk (s := C) g) * c = s (QuotientGroup.mk (s := C) g) * 1 :=
              hg_eq.symm.trans (h.trans (mul_one _).symm)
            exact mul_left_cancel h')
          rw [ite_eq_right hg_ne, neg_one_mul]
          rw [Ideal.Quotient.eq]
          have hcg_eq : c * s (QuotientGroup.mk (s := C) g) = g := by
            rw [mul_comm, ← hg_eq]
          have hdiff : MonoidAlgebra.single (s (QuotientGroup.mk (s := C) g)) (-r) -
              MonoidAlgebra.single g r =
              -(MonoidAlgebra.single c (1 : O) + 1) * MonoidAlgebra.single (s (QuotientGroup.mk (s := C) g)) r := by
            rw [neg_mul, add_mul, one_mul, MonoidAlgebra.single_mul_single, one_mul, hcg_eq,
              neg_add, MonoidAlgebra.single_neg, sub_eq_add_neg, add_comm]
          rw [hdiff]
          exact Ideal.mul_mem_right _ _ (Submodule.neg_mem _ (Ideal.subset_span (Set.mem_singleton _)))
  have hright : ∀ f : G ⧸ C →₀ O, fwd (inv f) = f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single q r =>
      rw [hinv_single]
      change toFun0 (MonoidAlgebra.single (s q) r) = Finsupp.single q r
      rw [hsingle, hs_mk, ite_eq_left rfl, one_mul]
  exact Module.Basis.ofRepr (LinearEquiv.ofLinearMap fwd inv (LinearMap.ext hright) (LinearMap.ext hleft))

lemma minusGroupRingBasis_apply (O G : Type*) [CommRing O] [CommGroup G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (q : G ⧸ Subgroup.zpowers c) :
    minusGroupRingBasis O G hc2 hc1 q =
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : O) + 1})
        (MonoidAlgebra.single (Quotient.out q) (1 : O)) := by
  change (minusGroupRingBasis O G hc2 hc1).repr.symm (Finsupp.single q 1) = _
  change (Finsupp.lsum O fun q' : G ⧸ Subgroup.zpowers c ↦
      (Submodule.restrictScalars O (Ideal.span {MonoidAlgebra.single c (1 : O) + 1})).mkQ ∘ₗ
        MonoidAlgebra.lsingle (Quotient.out q')) (Finsupp.single q 1) = _
  rw [Finsupp.lsum_single]
  rfl

lemma minusGroupRing_moduleFree (O G : Type*) [CommRing O] [CommGroup G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) :
    Module.Free O (minusGroupRing O G c) :=
  Module.Free.of_basis (minusGroupRingBasis O G hc2 hc1)

lemma minusGroupRing_moduleFinite (O G : Type*) [CommRing O] [CommGroup G] [Finite G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) :
    Module.Finite O (minusGroupRing O G c) :=
  Module.Finite.of_basis (minusGroupRingBasis O G hc2 hc1)

/-- Canonical base-change map `minusGroupRing R₁ G c →+* minusGroupRing R₂ G c` along `f : R₁ →+* R₂`. -/
def minusGroupRingMap {R₁ R₂ G : Type*} [CommRing R₁] [CommRing R₂] [CommGroup G]
    (f : R₁ →+* R₂) (c : G) :
    minusGroupRing R₁ G c →+* minusGroupRing R₂ G c :=
  Ideal.Quotient.lift (Ideal.span {MonoidAlgebra.single c (1 : R₁) + 1})
    ((Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : R₂) + 1})).comp
      (MonoidAlgebra.mapRingHom G f)) <| by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 hx
    have h1 : MonoidAlgebra.mapRingHom G f (MonoidAlgebra.single c (1 : R₁)) =
        MonoidAlgebra.single c (1 : R₂) := by simp
    rw [RingHom.comp_apply, map_mul, map_add, map_one, h1, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _)), zero_mul]

/-- Base change of `Algebra.norm` along `f : R₁ →+* R₂` on `minusGroupRing`:
`f (Algebra.norm R₁ x) = Algebra.norm R₂ (minusGroupRingMap f c x)`! -/
theorem map_norm_minusGroupRing {R₁ R₂ G : Type*} [CommRing R₁] [CommRing R₂] [CommGroup G]
    [Fintype G] (f : R₁ →+* R₂) {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (x : minusGroupRing R₁ G c) :
    let _ : Module.Free R₁ (minusGroupRing R₁ G c) := minusGroupRing_moduleFree R₁ G hc2 hc1
    let _ : Module.Finite R₁ (minusGroupRing R₁ G c) := minusGroupRing_moduleFinite R₁ G hc2 hc1
    let _ : Module.Free R₂ (minusGroupRing R₂ G c) := minusGroupRing_moduleFree R₂ G hc2 hc1
    let _ : Module.Finite R₂ (minusGroupRing R₂ G c) := minusGroupRing_moduleFinite R₂ G hc2 hc1
    f (Algebra.norm R₁ x) = Algebra.norm R₂ (minusGroupRingMap f c x) := by
  let _ : Module.Free R₁ (minusGroupRing R₁ G c) := minusGroupRing_moduleFree R₁ G hc2 hc1
  let _ : Module.Finite R₁ (minusGroupRing R₁ G c) := minusGroupRing_moduleFinite R₁ G hc2 hc1
  let _ : Module.Free R₂ (minusGroupRing R₂ G c) := minusGroupRing_moduleFree R₂ G hc2 hc1
  let _ : Module.Finite R₂ (minusGroupRing R₂ G c) := minusGroupRing_moduleFinite R₂ G hc2 hc1
  let b₁ := minusGroupRingBasis R₁ G hc2 hc1
  let b₂ := minusGroupRingBasis R₂ G hc2 hc1
  let _ : Fintype (G ⧸ Subgroup.zpowers c) := Fintype.ofFinite _
  have hmap_single (g : G) (r : R₁) :
      MonoidAlgebra.mapRingHom G f (MonoidAlgebra.single g r) = MonoidAlgebra.single g (f r) := by
    simp
  have hmap_basis (q : G ⧸ Subgroup.zpowers c) :
      minusGroupRingMap f c (b₁ q) = b₂ q := by
    rw [minusGroupRingBasis_apply, minusGroupRingBasis_apply]
    change Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom G f (MonoidAlgebra.single (Quotient.out q) (1 : R₁))) = _
    rw [hmap_single, map_one]
  have hrepr (y : minusGroupRing R₁ G c) (q : G ⧸ Subgroup.zpowers c) :
      b₂.repr (minusGroupRingMap f c y) q = f (b₁.repr y q) := by
    have hsum : y = ∑ q', b₁.repr y q' • b₁ q' := (b₁.sum_repr y).symm
    conv_lhs => rw [hsum]
    have hlin : minusGroupRingMap f c (∑ q', b₁.repr y q' • b₁ q') =
        ∑ q', f (b₁.repr y q') • b₂ q' := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      rw [Algebra.smul_def, map_mul, hmap_basis q', Algebra.smul_def]
      congr 1
      change Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom G f (MonoidAlgebra.single 1 (b₁.repr y q'))) = _
      rw [hmap_single]
      rfl
    rw [hlin, map_sum]
    change (Finsupp.applyAddHom q) (∑ q', b₂.repr (f (b₁.repr y q') • b₂ q')) = _
    rw [map_sum, Finset.sum_eq_single q]
    · simp
    · intro q' _ hq'; simp [Finsupp.single_eq_of_ne hq'.symm]
    · intro hnot; exact absurd (Finset.mem_univ q) hnot
  have hmat : Algebra.leftMulMatrix b₂ (minusGroupRingMap f c x) =
      (Algebra.leftMulMatrix b₁ x).map f := by
    ext i j
    rw [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
      ← hmap_basis j, ← map_mul, hrepr]
  rw [Algebra.norm_eq_matrix_det b₁, Algebra.norm_eq_matrix_det b₂, hmat, RingHom.map_det]
  rfl

/-- **Exact `Algebra.norm ℂ` on `minusGroupRing ℂ G c` equals the product over ALL odd characters
`ψ : G →* Multiplicative QZ` (`ψ c ≠ 1`)!**
Proved via surjectivity from `charEval_orthogElem` + dimension equality `finrank ℂ = |G| / 2 = #Ψ_odd`. -/
theorem norm_minusGroupRing_complex_eq_prod_odd {G : Type*} [CommGroup G] [Fintype G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (x : minusGroupRing ℂ G c) :
    let _ : Fintype (G →* Multiplicative New.QZ) := Fintype.ofFinite _
    let _ : Module.Free ℂ (minusGroupRing ℂ G c) := minusGroupRing_moduleFree ℂ G hc2 hc1
    let _ : Module.Finite ℂ (minusGroupRing ℂ G c) := minusGroupRing_moduleFinite ℂ G hc2 hc1
    let Ψ_sub := {ψ : G →* Multiplicative New.QZ // ψ c ≠ 1}
    let _ : Fintype Ψ_sub := Fintype.ofFinite _
    let Ψ : Finset (G →* ℂˣ) := Finset.univ.image fun ψ : Ψ_sub ↦ New.qzToComplex.comp ψ.1
    have hodd : ∀ χ ∈ Ψ, (χ c : ℂ) = -1 := fun χ hχ ↦ by
      obtain ⟨⟨ψ, hψ⟩, -, rfl⟩ := Finset.mem_image.1 hχ
      have hsq : (ψ c) ^ 2 = 1 := by rw [← map_pow, sq, hc2, map_one]
      have hsqC : (New.qzToComplex (ψ c) : ℂ) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, hsq, map_one, Units.val_one]
      rcases sq_eq_one_iff.1 hsqC with h1 | hm1
      · exact absurd (New.qzToComplex_injective (Units.ext (by simpa using h1))) hψ
      · exact hm1
    Algebra.norm ℂ x = ∏ χ : Ψ, minusCharEval ℂ G Ψ hodd x χ := by
  intro hFinHom hFree hFin Ψ_sub _ Ψ hodd
  let ev : minusGroupRing ℂ G c →ₐ[ℂ] (Ψ → ℂ) := minusCharEval ℂ G Ψ hodd
  -- Step 1: `ev` is SURJECTIVE (from `charEval_orthogElem` since `(Fintype.card G : ℂ) ≠ 0`)!
  have hev_surj : Function.Surjective ev := by
    intro f
    have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_pos.ne'
    refine ⟨∑ χ : Ψ, ((f χ / (Fintype.card G : ℂ)) •
      Ideal.Quotient.mk _ (orthogElem (O := ℂ) χ.1)), ?_⟩
    ext χ₀
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single χ₀]
    · rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change (f χ₀ / (Fintype.card G : ℂ)) * charEval ℂ G Ψ (orthogElem χ₀.1) χ₀ = f χ₀
      rw [charEval_orthogElem, ite_eq_left rfl, div_mul_cancel₀ _ hcard_ne]
    · intro χ _ hne
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      change (f χ / (Fintype.card G : ℂ)) * charEval ℂ G Ψ (orthogElem χ.1) χ₀ = 0
      rw [charEval_orthogElem, ite_eq_right hne.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ χ₀) hnot
  -- Step 2: `finrank ℂ (minusGroupRing ℂ G c) = Fintype.card Ψ` (both equal `Fintype.card G / 2`)!
  have hcard_C : Nat.card (Subgroup.zpowers c) = 2 := by
    rw [Nat.card_zpowers]
    have hdvd : orderOf c ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact hc2)
    rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h2
    · exact absurd (orderOf_eq_one_iff.1 h1) hc1
    · exact h2
  have hfin_A : 2 * Module.finrank ℂ (minusGroupRing ℂ G c) = Fintype.card G := by
    let _ : Fintype (G ⧸ Subgroup.zpowers c) := Fintype.ofFinite _
    rw [Module.finrank_eq_card_basis (minusGroupRingBasis ℂ G hc2 hc1), ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, mul_comm, ← hcard_C]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers c)).symm
  have hcard_Ψ : 2 * Ψ.card = Fintype.card G := by
    have hinj_emb : Function.Injective (fun ψ : Ψ_sub ↦ New.qzToComplex.comp ψ.1) := by
      intro ⟨ψ₁, _⟩ ⟨ψ₂, _⟩ h
      apply Subtype.ext; ext g
      have h1 : New.qzToComplex (ψ₁ g) = New.qzToComplex (ψ₂ g) := DFunLike.congr_fun h g
      exact congrArg Multiplicative.toAdd (New.qzToComplex_injective h1)
    rw [Finset.card_image_of_injective _ hinj_emb, Finset.card_univ]
    -- Count `{ψ | ψ c ≠ 1}` = half of `Fintype.card (G →* Multiplicative QZ) = Fintype.card G`!
    let evc : (G →* Multiplicative New.QZ) →* Multiplicative New.QZ :=
      { toFun := fun ψ ↦ ψ c, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hex_odd : ∃ ψ : G →* Multiplicative New.QZ, ψ c ≠ 1 := by
      by_contra hall; push Not at hall
      have h0 : Additive.ofMul c = 0 := New.QZ.eq_zero_of_forall_hom_eq_zero fun u ↦
        ofAdd_eq_one.1 (hall u.toMultiplicative)
      exact hc1 (Additive.ofMul.injective h0)
    have hcard_range : Nat.card evc.range = 2 := by
      obtain ⟨ψ₀, hψ₀⟩ := hex_odd
      have hsq : ∀ z ∈ evc.range, z = 1 ∨ z = ψ₀ c := by
        rintro _ ⟨ψ, rfl⟩
        have h1 : (New.qzToComplex (ψ c) : ℂ) ^ 2 = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, sq, hc2, map_one, map_one, Units.val_one]
        have h0 : (New.qzToComplex (ψ₀ c) : ℂ) = -1 := by
          have h0' : (New.qzToComplex (ψ₀ c) : ℂ) ^ 2 = 1 := by
            rw [← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, sq, hc2, map_one, map_one, Units.val_one]
          rcases sq_eq_one_iff.1 h0' with h1' | hm1'
          · exact absurd (New.qzToComplex_injective (Units.ext (by
              rw [map_one, Units.val_one]; exact h1'))) hψ₀
          · exact hm1'
        rcases sq_eq_one_iff.1 h1 with h1' | hm1'
        · left; exact New.qzToComplex_injective (Units.ext (by
            rw [map_one, Units.val_one]; exact h1'))
        · right; exact New.qzToComplex_injective (Units.ext (hm1'.trans h0.symm))
      have hset : (evc.range : Set (Multiplicative New.QZ)) = {1, ψ₀ c} := by
        ext z; simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨hsq z, fun h ↦ h.elim (fun h1 ↦ h1 ▸ evc.range.one_mem) (fun h2 ↦ h2 ▸ ⟨ψ₀, rfl⟩)⟩
      rw [show Nat.card evc.range = Nat.card (evc.range : Set (Multiplicative New.QZ)) from rfl,
        Nat.card_coe_set_eq, hset, Set.ncard_pair (Ne.symm hψ₀)]
    have hcard_hom : Nat.card (G →* Multiplicative New.QZ) = Fintype.card G := by
      let e1 : (G →* Multiplicative New.QZ) ≃ (Additive G →+ New.QZ) :=
        { toFun := fun f ↦ f.toAdditive, invFun := fun f ↦ f.toMultiplicative,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e1, New.card_hom_QZ, Nat.card_congr Additive.toMul, Nat.card_eq_fintype_card]
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup evc.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange evc).toEquiv, hcard_range, hcard_hom] at hlag
    have hsplit : Fintype.card Ψ_sub + Nat.card evc.ker = Fintype.card G := by
      have hker_eq : Nat.card evc.ker = Fintype.card {ψ : G →* Multiplicative New.QZ // ψ c = 1} := by
        rw [Nat.card_eq_fintype_card]; rfl
      rw [hker_eq, ← hcard_hom, Nat.card_eq_fintype_card]
      have hcomp := Fintype.card_subtype_compl (fun ψ : G →* Multiplicative New.QZ ↦ ψ c = 1)
      have hle := Fintype.card_subtype_le (fun ψ : G →* Multiplicative New.QZ ↦ ψ c = 1)
      change Fintype.card {ψ : G →* Multiplicative New.QZ // ¬ ψ c = 1} + _ = _
      rw [hcomp, Nat.sub_add_cancel hle]
    omega
  -- Step 3: `ev` is bijective (`finrank_eq_finrank`!), so `Algebra.norm ℂ x = Algebra.norm ℂ (ev x) = ∏ χ, ev x χ`!
  have hfin_eq : Module.finrank ℂ (minusGroupRing ℂ G c) = Module.finrank ℂ (Ψ → ℂ) := by
    rw [Module.finrank_pi, Fintype.card_coe]
    omega
  have hev_bij : Function.Bijective ev :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq (f := ev.toLinearMap)).2 hev_surj, hev_surj⟩
  let e : minusGroupRing ℂ G c ≃ₐ[ℂ] (Ψ → ℂ) := AlgEquiv.ofBijective ev hev_bij
  have hnorm_e : Algebra.norm ℂ x = Algebra.norm ℂ (e x) := by
    let bPi : Module.Basis Ψ ℂ (Ψ → ℂ) := Pi.basisFun ℂ Ψ
    let bA : Module.Basis Ψ ℂ (minusGroupRing ℂ G c) := bPi.map e.symm.toLinearEquiv
    rw [Algebra.norm_eq_matrix_det bA, Algebra.norm_eq_matrix_det bPi]
    congr 1; ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul]
    have h1 : bA.repr (x * bA j) i = bPi.repr (e (x * bA j)) i := by
      simp [bA]
    rw [h1, map_mul]
    have h2 : e (bA j) = bPi j := by simp [bA]
    rw [h2]
  have hnorm_pi (f : Ψ → ℂ) : Algebra.norm ℂ f = ∏ χ : Ψ, f χ := by
    let bPi : Module.Basis Ψ ℂ (Ψ → ℂ) := Pi.basisFun ℂ Ψ
    rw [Algebra.norm_eq_matrix_det bPi]
    have hdiag : Algebra.leftMulMatrix bPi f = Matrix.diagonal f := by
      ext i j
      rw [Algebra.leftMulMatrix_eq_repr_mul, Pi.basisFun_repr, Pi.basisFun_apply, Pi.mul_apply,
        Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hdiag, Matrix.det_diagonal]
  rw [hnorm_e, hnorm_pi]
  rfl

/-- **GENERAL MINUS-RING `RibetIndexComparison` & FITTING-EQUALITY PRODUCER (ALL PRIMES `p`):**
for ANY prime `p`, ANY finite abelian group `G` with involution `c` (`c * c = 1`, `c ≠ 1`),
`A = minusGroupRing ℤ_[p] G c`, ANY `ℤ[G]`-module `M` whose `ℤ_[p]`-length equals
`((Nat.card (M ⧸ normImage c M)).factorization p : ℕ∞)` (with `0 < Nat.card (M ⧸ normImage c M)`),
and ANY integral element `θ_ℤ : MonoidAlgebra ℤ G` whose complex minus-ring norm equals
`Nat.card (M ⧸ normImage c M)`:
1. `Module.length ℤ_[p] (A ⧸ Ideal.span {θ}) = Module.length ℤ_[p] (A ⊗[ℤ[G]] M) ≠ ⊤`;
2. For ANY square matrix `Mat : Matrix (Fin s) (Fin s) A` presenting `A ⊗[ℤ[G]] M`:
   * **`ERH.DKRibet.RibetIndexComparison Mat.det θ`** holds UNCONDITIONALLY!
   * **`Mat.det ∈ Ideal.span {θ} → Ideal.span {Mat.det} = Ideal.span {θ}`**! -/
theorem ribetIndexComparison_and_span_eq_of_minusNorm
    (p : ℕ) [Fact p.Prime] {G : Type} [CommGroup G] [Fintype G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    {M : Type} [AddCommGroup M] [Module ℤ[G] M]
    (hM_len : letI : Algebra ℤ[G] (minusGroupRing ℤ_[p] G c) := minusScalarAlgebra ℤ_[p] c
      Module.length ℤ_[p] (minusGroupRing ℤ_[p] G c ⊗[ℤ[G]] M) =
        ((Nat.card (M ⧸ normImage c M)).factorization p : ℕ∞))
    (hM_pos : 0 < Nat.card (M ⧸ normImage c M))
    (θ_ℤ : MonoidAlgebra ℤ G)
    (hθ_norm : ‖Algebra.norm ℂ (minusGroupRingMap (Int.castRingHom ℂ) c (Ideal.Quotient.mk _ θ_ℤ))‖ =
      (Nat.card (M ⧸ normImage c M) : ℝ)) :
    let A := minusGroupRing ℤ_[p] G c
    let θ : A := minusGroupRingMap (Int.castRingHom ℤ_[p]) c (Ideal.Quotient.mk _ θ_ℤ)
    letI : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[p] c
    Module.length ℤ_[p] (A ⧸ Ideal.span {θ}) = Module.length ℤ_[p] (A ⊗[ℤ[G]] M) ∧
    Module.length ℤ_[p] (A ⧸ Ideal.span {θ}) ≠ ⊤ ∧
    ∀ {s : ℕ} (Mat : Matrix (Fin s) (Fin s) A),
      Nonempty (((Fin s → A) ⧸ LinearMap.range Mat.toLin') ≃ₗ[A] (A ⊗[ℤ[G]] M)) →
      ERH.DKRibet.RibetIndexComparison Mat.det θ ∧
      (Mat.det ∈ Ideal.span {θ} → Ideal.span {Mat.det} = Ideal.span {θ}) := by
  let _ : New.ThePrime p := @New.ThePrime.mk p ⟨Fact.out⟩
  let _ : New.PadicIntegerRing ℤ_[p] p := New.OddPart.padicIntegerRingPadicInt p
  intro A θ
  let _ : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[p] c
  have _ : Module.Free ℤ (minusGroupRing ℤ G c) := minusGroupRing_moduleFree ℤ G hc2 hc1
  have _ : Module.Finite ℤ (minusGroupRing ℤ G c) := minusGroupRing_moduleFinite ℤ G hc2 hc1
  have _ : Module.Free ℤ_[p] A := minusGroupRing_moduleFree ℤ_[p] G hc2 hc1
  have _ : Module.Finite ℤ_[p] A := minusGroupRing_moduleFinite ℤ_[p] G hc2 hc1
  have _ : Module.Free ℂ (minusGroupRing ℂ G c) := minusGroupRing_moduleFree ℂ G hc2 hc1
  have _ : Module.Finite ℂ (minusGroupRing ℂ G c) := minusGroupRing_moduleFinite ℂ G hc2 hc1
  let m_ℤ : ℤ := Algebra.norm ℤ (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) θ_ℤ)
  have hnorm_C : Algebra.norm ℂ (minusGroupRingMap (Int.castRingHom ℂ) c (Ideal.Quotient.mk _ θ_ℤ)) =
      (m_ℤ : ℂ) := (map_norm_minusGroupRing (Int.castRingHom ℂ) hc2 hc1 _).symm
  have hnorm_p : Algebra.norm ℤ_[p] θ = (m_ℤ : ℤ_[p]) :=
    (map_norm_minusGroupRing (Int.castRingHom ℤ_[p]) hc2 hc1 _).symm
  have hm_abs : m_ℤ.natAbs = Nat.card (M ⧸ normImage c M) := by
    rw [hnorm_C, Complex.norm_intCast] at hθ_norm
    have h1 : ((m_ℤ.natAbs : ℕ) : ℝ) = (Nat.card (M ⧸ normImage c M) : ℝ) := by
      have habs : (|(m_ℤ : ℝ)| : ℝ) = ((m_ℤ.natAbs : ℕ) : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact habs.symm.trans hθ_norm
    exact Nat.cast_injective h1
  have hm_ne : m_ℤ ≠ 0 := Int.natAbs_ne_zero.1 (hm_abs.symm ▸ hM_pos.ne')
  have hθ_len : Module.length ℤ_[p] (A ⧸ Ideal.span {θ}) =
      ((Nat.card (M ⧸ normImage c M)).factorization p : ℕ∞) := by
    rw [New.length_quotient_span_singleton_eq_addVal_norm (O := ℤ_[p]) θ, hnorm_p,
      padicInt_addVal_intCast p hm_ne, hm_abs]
  have hlen_eq : Module.length ℤ_[p] (A ⧸ Ideal.span {θ}) = Module.length ℤ_[p] (A ⊗[ℤ[G]] M) :=
    hθ_len.trans hM_len.symm
  have hfin : Module.length ℤ_[p] (A ⧸ Ideal.span {θ}) ≠ ⊤ := by
    rw [hθ_len]; exact WithTop.coe_ne_top
  refine ⟨hlen_eq, hfin, fun Mat ⟨e⟩ ↦ ?_⟩
  have hmat_len : Module.length ℤ_[p] (A ⧸ Ideal.span {Mat.det}) = Module.length ℤ_[p] (A ⧸ Ideal.span {θ}) := by
    rw [← New.length_quotient_range_toLin'_eq_length_quotient_span_det (O := ℤ_[p]) Mat,
      (e.restrictScalars ℤ_[p]).length_eq, ← hlen_eq]
  have hidx : ERH.DKRibet.RibetIndexComparison Mat.det θ :=
    ERH.DKRibet.RibetIndexComparison.integralLength (O := ℤ_[p]) hfin hmat_len
  exact ⟨hidx, fun hmem ↦ hidx.span_eq hmem⟩

end MinusGroupRingNorm

section DyadicLayerRibetIndex

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
local instance padicNormThePrime2 : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
local instance padicNormPadicInt2 : New.PadicIntegerRing ℤ_[2] 2 := New.OddPart.padicIntegerRingPadicInt 2
local notation "base" => maximalRealSubfield E
local instance padicNormBaseAlg (b : ℕ) : Algebra base (New.OddPart.layerField 2 E b) := layerBaseAlgebra b

/-- **ACTUAL DYADIC CYCLOTOMIC-LAYER `RibetIndexComparison` & FITTING-EQUALITY PRODUCER
(`DyadicLayerIndex.lean` + `DyadicConeIndex.lean` + `RitterWeissLayerFitting.lean`):**
specializes `ribetIndexComparison_and_span_eq_of_minusNorm` to `H = layerField 2 E b` and
`DyadicLayerIndex`'s actual fixed-dyadic cone `M` via `dyadic_layer_fixed_cone_card_and_length_eq`! -/
theorem dyadic_layer_ribetIndexComparison_and_span_eq (b : ℕ)
    (prime : New.FinPlace base)
    {η : Ideal (𝓞 base) →* ℤ} (hη : New.OddPart.IsRelSymbol 2 E η) (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 base) ∈ prime.asIdeal →
      Module.finrank ℚ base + 1 < r)
    (z : New.Z2 (galoisClassRep base (New.OddPart.layerField 2 E b)))
    (p : ∀ j, New.Z2 (orbitLocalRep (F := base)
      (cmFixedPlaces base (dyadicPlaces (E := E) b))
      (Finset.univ : Finset (InfinitePlace (New.OddPart.layerField 2 E b)))
      (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _))) j))
    (h : ∀ j, CompatibleClasses (p j) z
      (subgroupIncl (orbitDecomposition (F := base)
        (cmFixedPlaces base (dyadicPlaces (E := E) b))
        (Finset.univ : Finset (InfinitePlace (New.OddPart.layerField 2 E b)))
        (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _))) j))
      (orbitEmbedding (F := base)
        (cmFixedPlaces base (dyadicPlaces (E := E) b))
        (Finset.univ : Finset (InfinitePlace (New.OddPart.layerField 2 E b)))
        (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _))) j))
    (θ_ℤ : MonoidAlgebra ℤ (New.OddPart.layerField 2 E b ≃ₐ[base] New.OddPart.layerField 2 E b)) :
    let H := New.OddPart.layerField 2 E b
    let G := H ≃ₐ[base] H
    letI : CommGroup G :=
      { (inferInstance : Group G) with
        mul_comm := by let := isAbelianGalois_layer_over_real (ℓ := 2) (E := E) b; exact mul_comm }
    let c := layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
    let A := minusGroupRing ℤ_[2] G c
    let Bfix := cmFixedPlaces base (dyadicPlaces (E := E) b)
    let u := cmFixedResidualCoefficient (dyadicPlaces (E := E) b) (dyadicPlaces_stable (E := E) b)
      (New.OddPart.layerPlacesAbove 2 E b prime) (layerSmoothing_stable (E := E) b prime)
    let M := AssembledModule z
      (orbitDecomposition (F := base) Bfix (Finset.univ : Finset (InfinitePlace H))
        (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _))))
      p
      (orbitEmbedding (F := base) Bfix (Finset.univ : Finset (InfinitePlace H))
        (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _))))
      h u
    (‖Algebra.norm ℂ (minusGroupRingMap (Int.castRingHom ℂ) c (Ideal.Quotient.mk _ θ_ℤ))‖ =
      (Nat.card (M ⧸ normImage c M) : ℝ)) →
    let θ : A := minusGroupRingMap (Int.castRingHom ℤ_[2]) c (Ideal.Quotient.mk _ θ_ℤ)
    letI : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[2] c
    Module.length ℤ_[2] (A ⧸ Ideal.span {θ}) = Module.length ℤ_[2] (A ⊗[ℤ[G]] M) ∧
    Module.length ℤ_[2] (A ⧸ Ideal.span {θ}) ≠ ⊤ ∧
    ∀ {s : ℕ} (Mat : Matrix (Fin s) (Fin s) A),
      Nonempty (((Fin s → A) ⧸ LinearMap.range Mat.toLin') ≃ₗ[A] (A ⊗[ℤ[G]] M)) →
      ERH.DKRibet.RibetIndexComparison Mat.det θ ∧
      (Mat.det ∈ Ideal.span {θ} → Ideal.span {Mat.det} = Ideal.span {θ}) := by
  intro H G
  let _ : CommGroup G :=
    { (inferInstance : Group G) with
      mul_comm := by let := isAbelianGalois_layer_over_real (ℓ := 2) (E := E) b; exact mul_comm }
  intro c A Bfix u M hθ_norm θ
  have hc_eq : c = cmConjugation base H := AlgEquiv.ext (New.OddPart.twistAutLayerField_star b)
  have hc2 : c * c = 1 := by rw [hc_eq]; exact AlgEquiv.ext fun x ↦ star_star x
  have hc1 : c ≠ 1 := by
    rw [hc_eq]
    intro h1
    apply IsCMField.complexConj_ne_one H
    exact AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun h1 x
  have hM_pos : 0 < Nat.card (M ⧸ normImage c M) := by
    have halg := dyadic_layer_fixed_cone_class_number b prime hη hηq hchar z p h
    dsimp only at halg
    have _ : Finite (New.IdeleRayClassGroup H (↑Bfix : Set (New.FinPlace H))
        (New.OddPart.layerPlacesAbove 2 E b prime)) :=
      New.finite_ideleRayClassGroup (New.OddPart.finite_layerPlacesAbove b prime)
    exact Nat.pos_of_mul_pos_right (halg.symm ▸ Nat.mul_pos Nat.card_pos (by positivity))
  have hcone := dyadic_layer_fixed_cone_card_and_length_eq (E := E) b prime hη hηq hchar z p h
  exact ribetIndexComparison_and_span_eq_of_minusNorm 2 hc2 hc1 hcone.2.2 hM_pos θ_ℤ hθ_norm

end DyadicLayerRibetIndex

/-! ## Section 3: Exact `CyclicRoster` orbit-product cardinality & `LayerRibetDatum.supportedConeBound` -/

section CyclicRosterSupportedConeBound

attribute [local instance] ribetLayerCommGroup

private lemma padicInt_algebraMap_padicAlgCl_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (algebraMap ℤ_[p] (PadicAlgCl p)) := by
  have hcomp : algebraMap ℤ_[p] (PadicAlgCl p) =
      (algebraMap ℚ_[p] (PadicAlgCl p)).comp (algebraMap ℤ_[p] ℚ_[p]) :=
    IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (PadicAlgCl p)
  rw [hcomp]
  exact (algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp Subtype.val_injective

private lemma cyclicRoster_coeff_free (p : ℕ) [Fact p.Prime] {G : Type} [CommGroup G] [Finite G] {g : G}
    (j : CyclicRoster.Orbit ℤ_[p] (PadicAlgCl p) g) :
    Module.Free ℤ_[p] (CyclicRoster.Coeff j) := by
  have _ : Module.IsTorsionFree ℤ_[p] (CyclicRoster.Coeff j) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.2 fun r x h ↦ ?_
    have hval : algebraMap ℤ_[p] (PadicAlgCl p) r * (x : PadicAlgCl p) = 0 := by
      have h1 : r • (x : PadicAlgCl p) = 0 := congrArg Subtype.val h
      rwa [Algebra.smul_def] at h1
    rcases mul_eq_zero.1 hval with hr | hx
    · exact Or.inl (padicInt_algebraMap_padicAlgCl_injective p (hr.trans (map_zero _).symm))
    · exact Or.inr (Subtype.ext hx)
  exact Module.free_of_finite_type_torsion_free'

/-- For every orbit `j : CyclicRoster.Orbit ℤ_[p] (PadicAlgCl p) g` and every nonzero `x : Coeff j`:
`Nat.card (Coeff j ⧸ Ideal.span {x}) = p ^ (addVal ℤ_[p] (Algebra.norm ℤ_[p] x)).toNat`. -/
theorem card_cyclicRoster_coeff_quotient_eq_pow_addVal_norm
    (p : ℕ) [Fact p.Prime] {G : Type} [CommGroup G] [Finite G] {g : G}
    (j : CyclicRoster.Orbit ℤ_[p] (PadicAlgCl p) g) {x : CyclicRoster.Coeff j} (hx : x ≠ 0) :
    let _ : New.ThePrime p := @New.ThePrime.mk p ⟨Fact.out⟩
    let _ : Module.Free ℤ_[p] (CyclicRoster.Coeff j) := cyclicRoster_coeff_free p j
    Nat.card (CyclicRoster.Coeff j ⧸ Ideal.span {x}) =
      p ^ (addVal ℤ_[p] (Algebra.norm ℤ_[p] x)).toNat := by
  intro _ _
  let _ : New.PadicIntegerRing ℤ_[p] p := New.OddPart.padicIntegerRingPadicInt p
  have hnorm_ne : Algebra.norm ℤ_[p] x ≠ 0 := by
    intro h0
    have hfin : Finite (CyclicRoster.Coeff j ⧸ Ideal.span {x}) :=
      (Ring.HasFiniteQuotients.of_module_finite ℤ_[p] _).finiteQuotient (by simp [hx])
    have hlt : Module.length ℤ_[p] (CyclicRoster.Coeff j ⧸ Ideal.span {x}) ≠ ⊤ :=
      Module.length_ne_top
    rw [New.length_quotient_span_singleton_eq_addVal_norm (O := ℤ_[p]) x, h0, addVal_zero] at hlt
    exact hlt rfl
  have hlt : Module.length ℤ_[p] (CyclicRoster.Coeff j ⧸ Ideal.span {x}) < ⊤ := by
    rw [New.length_quotient_span_singleton_eq_addVal_norm (O := ℤ_[p]) x]
    exact lt_top_iff_ne_top.2 ((addVal_eq_top_iff (R := ℤ_[p])).not.2 hnorm_ne)
  rw [New.card_eq_pow_length (R := ℤ_[p]) hlt, natCard_residueField_padicInt p]
  congr 1
  have hval_ne : addVal ℤ_[p] (Algebra.norm ℤ_[p] x) ≠ ⊤ :=
    (addVal_eq_top_iff (R := ℤ_[p])).not.2 hnorm_ne
  have hlen_eq : Module.length ℤ_[p] (CyclicRoster.Coeff j ⧸ Ideal.span {x}) =
      ((addVal ℤ_[p] (Algebra.norm ℤ_[p] x)).toNat : ℕ∞) := by
    rw [New.length_quotient_span_singleton_eq_addVal_norm (O := ℤ_[p]) x, ENat.natCast_toNat hval_ne]
  simp [hlen_eq]

/-- **Product of `CyclicRoster` orbit quotient cardinalities from rational norm product:**
for ANY subset `J : Set (CyclicRoster.Orbit ℤ_[p] (PadicAlgCl p) g)` and ANY `θ : ℤ_[p][G]`
nonvanishing on `J` such that the product `∏ i : J, Algebra.norm ℤ_[p] (valueAt cyclic i.val θ)`
maps to a rational `q : ℚ` with `‖(q : ℂ)‖ = (L_nat : ℝ)` (`L_nat ≠ 0`):
`∏ i : J, Nat.card (Coeff i.val ⧸ Ideal.span {valueAt cyclic i.val θ}) = p ^ L_nat.factorization p`! -/
theorem prod_card_cyclicRoster_eq_pow_factorization
    (p : ℕ) [Fact p.Prime] {G : Type} [CommGroup G] [Finite G] {g : G}
    (cyclic : ∀ t : G, ∃ n : ℕ, t = g ^ n)
    (J : Set (CyclicRoster.Orbit ℤ_[p] (PadicAlgCl p) g)) [Fintype J]
    (θ : ℤ_[p][G]) (hθ_nz : ∀ i : J, CyclicRoster.valueAt cyclic i.val θ ≠ 0)
    {q : ℚ} {L_nat : ℕ} (hL : L_nat ≠ 0)
    (hnorm_prod :
      let _ (i : J) : Module.Free ℤ_[p] (CyclicRoster.Coeff i.val) :=
        cyclicRoster_coeff_free p i.val
      algebraMap ℤ_[p] (PadicAlgCl p)
        (∏ i : J, Algebra.norm ℤ_[p] (CyclicRoster.valueAt cyclic i.val θ)) =
      algebraMap ℚ (PadicAlgCl p) q)
    (hqL : ‖(q : ℂ)‖ = (L_nat : ℝ)) :
    ∏ i : J, Nat.card (CyclicRoster.Coeff i.val ⧸ Ideal.span {CyclicRoster.valueAt cyclic i.val θ}) =
      p ^ L_nat.factorization p := by
  let _ : New.ThePrime p := @New.ThePrime.mk p ⟨Fact.out⟩
  let _ (i : J) : Module.Free ℤ_[p] (CyclicRoster.Coeff i.val) :=
    cyclicRoster_coeff_free p i.val
  have h_each (i : J) :
      Nat.card (CyclicRoster.Coeff i.val ⧸ Ideal.span {CyclicRoster.valueAt cyclic i.val θ}) =
        p ^ (addVal ℤ_[p] (Algebra.norm ℤ_[p] (CyclicRoster.valueAt cyclic i.val θ))).toNat :=
    card_cyclicRoster_coeff_quotient_eq_pow_addVal_norm p i.val (hθ_nz i)
  rw [Finset.prod_congr rfl (fun i _ ↦ h_each i), Finset.prod_pow_eq_pow_sum]
  congr 1
  have hval_prod : addVal ℤ_[p]
      (∏ i : J, Algebra.norm ℤ_[p] (CyclicRoster.valueAt cyclic i.val θ)) =
      (L_nat.factorization p : ℕ∞) :=
    padicInt_addVal_eq_of_rat_complexNorm p hL hnorm_prod hqL
  have hne_top (i : J) : addVal ℤ_[p] (Algebra.norm ℤ_[p] (CyclicRoster.valueAt cyclic i.val θ)) ≠ ⊤ := by
    intro htop
    have h0 : Algebra.norm ℤ_[p] (CyclicRoster.valueAt cyclic i.val θ) = 0 :=
      (addVal_eq_top_iff (R := ℤ_[p])).1 htop
    have hprod0 : (∏ j : J, Algebra.norm ℤ_[p] (CyclicRoster.valueAt cyclic j.val θ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [hprod0, addVal_zero] at hval_prod
    exact WithTop.top_ne_coe hval_prod
  have hadd : addVal ℤ_[p] (∏ i : J, Algebra.norm ℤ_[p] (CyclicRoster.valueAt cyclic i.val θ)) =
      ∑ i : J, addVal ℤ_[p] (Algebra.norm ℤ_[p] (CyclicRoster.valueAt cyclic i.val θ)) := by
    clear hval_prod hne_top hnorm_prod
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, addVal_mul, ih]
  have hcoe : ((∑ i : J, (addVal ℤ_[p] (Algebra.norm ℤ_[p] (CyclicRoster.valueAt cyclic i.val θ))).toNat : ℕ) : ℕ∞) =
      (L_nat.factorization p : ℕ∞) := by
    rw [Nat.cast_sum]
    have hsum_eq : ∑ i : J, ((addVal ℤ_[p] (Algebra.norm ℤ_[p] (CyclicRoster.valueAt cyclic i.val θ))).toNat : ℕ∞) =
        ∑ i : J, addVal ℤ_[p] (Algebra.norm ℤ_[p] (CyclicRoster.valueAt cyclic i.val θ)) :=
      Finset.sum_congr rfl fun i _ ↦ ENat.natCast_toNat (hne_top i)
    rw [hsum_eq, ← hadd, hval_prod]
  exact ENat.natCast_inj.1 hcoe

/-- **DIRECT PRODUCER OF `LayerRibetDatum.supportedConeBound` (`CyclicLayerRibetIndex.lean:289`):**
reduces `D.supportedConeBound M P` (`ConeSquare.of_square.h5`) directly to the exact `p`-adic
divisibility `Nat.card (R ⊗[ℤ[G]] Nabla P) ∣ p ^ L_nat.factorization p`! -/
theorem supportedConeBound_of_card_dvd_factorization
    {p b : ℕ} [New.ThePrime p] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (D : LayerRibetDatum (p := p) (E := E) (b := b)) (M : D.Presentation)
    {L₀ L₁ G₀ G₁ : Type}
    [AddCommGroup L₀] [Module ℤ[RibetLayerGroup p E b] L₀]
    [AddCommGroup L₁] [Module ℤ[RibetLayerGroup p E b] L₁]
    [AddCommGroup G₀] [Module ℤ[RibetLayerGroup p E b] G₀]
    [AddCommGroup G₁] [Module ℤ[RibetLayerGroup p E b] G₁]
    (P : New.OddPart.RitterWeiss.TateSquare ℤ[RibetLayerGroup p E b] L₀ L₁ G₀ G₁)
    {q : ℚ} {L_nat : ℕ} (hL : L_nat ≠ 0)
    (hnorm_prod :
      let _ : Fintype (D.nonzeroOrbits M) := Fintype.ofFinite _
      let _ (i : D.nonzeroOrbits M) : Module.Free ℤ_[p] (CyclicRoster.Coeff i.val) :=
        cyclicRoster_coeff_free p i.val
      algebraMap ℤ_[p] (PadicAlgCl p)
        (∏ i : D.nonzeroOrbits M, Algebra.norm ℤ_[p] (CyclicRoster.valueAt D.cyclic i.val M.theta)) =
      algebraMap ℚ (PadicAlgCl p) q)
    (hqL : ‖(q : ℂ)‖ = (L_nat : ℝ))
    (hdvd :
      let _ : Fintype (D.nonzeroOrbits M) := Fintype.ofFinite _
      let R := orbitCharGroupRing ℤ_[p] _ (fun i : D.nonzeroOrbits M ↦ CyclicRoster.Coeff i.val)
        (fun i ↦ CyclicRoster.reading D.cyclic i.val)
      let _ : Algebra ℤ[RibetLayerGroup p E b] R :=
        ((CyclicRoster.project D.cyclic (D.nonzeroOrbits M)).comp (layerMinusSpecialization p E b)).toAlgebra
      Nat.card (R ⊗[ℤ[RibetLayerGroup p E b]] New.OddPart.RitterWeiss.Nabla P) ∣ p ^ L_nat.factorization p) :
    D.supportedConeBound M P := by
  let _ : Fintype (D.nonzeroOrbits M) := Fintype.ofFinite _
  have hprod := prod_card_cyclicRoster_eq_pow_factorization p D.cyclic (D.nonzeroOrbits M)
    M.theta (fun i ↦ i.2) hL hnorm_prod hqL
  dsimp only [LayerRibetDatum.supportedConeBound]
  rw [hprod]
  exact hdvd

end CyclicRosterSupportedConeBound

end New.BrumerStark
