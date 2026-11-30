import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.CauchyIntegral
import New.Congruences.FirstOrder.RayClasses
import New.Congruences.FirstOrder.ConeLatticePoints
import New.Congruences.FirstOrder.SmoothingRoots
import New.Congruences.FirstOrder.ConeSum

/-!
# The congruence between the smoothed values at `0` and at `-e` (assembly)

For the cited input `ERH.DeligneRibetInput` (`New/Congruences/FirstOrder/OddClasses.lean`), on the
elementary route of Shintani and Cassou-Noguès
(`erh/designs/formalisation-split-odd-class-inputs-erh-27.md`, prerequisites DR-4 and DR-5).

`F` is a totally real number field and `𝔪` a nonzero ideal of `𝓞 F`.

* `New.OddPart.Shintani.smoothed_congruence` (**Theorem W**): let `g₀, gₑ : Ideal (𝓞 F) → ℤ`
  vanish off the ideals prime to `𝔪`, be constant on the narrow ray classes modulo `𝔪`, and satisfy
  `ℓ ^ n ∣ g₀ I - gₑ I * N(I) ^ e` for all `I`. Then for every prime `𝔮` of prime norm `q` larger
  than a bound: the value `z₀` at `0` of the continuation of
  `∑ g₀ I * (1 - q * [𝔮 ∣ I]) * N(I) ^ (-s)` and the value `zₑ` at `-e` of the same series with
  `gₑ` satisfy `c * (z₀ - zₑ) = ℓ ^ n * a`, `a ∈ ℤ`, `ℓ ∤ c`.

With `g₀ = ∑ h p * val(p) ^ e * [class of I = p]` and `gₑ = ∑ h p * [class of I = p]` this is the
congruence `DeligneRibetSmoothedAt` of `DeligneRibetSmoothed.lean` (erh-11), hence, by
`DeligneRibetDegreeOne.lean`, the cited input `ERH.DeligneRibetInput`.

## Proof

1. (`RayClasses.lean`) Finitely many narrow ray classes; the ideals of the class of `𝔞`, with
   `𝔞 * 𝔟 = (N)`, are the `I` with `(N) * I = (γ) * 𝔞`, `γ` totally positive in the coset
   `N + 𝔪 * 𝔟`, unique up to the totally positive units congruent to `1` modulo `𝔪`.
2. (`ShintaniCones.lean`, `ShintaniSums.lean`, `ConeLatticePoints.lean`) Those `γ` modulo the units
   are the points of the coset in finitely many open simplicial cones with generators in `𝔪 * 𝔟`,
   and the points of the coset in a cone on `s` are `y + ∑ m v • v`, `m ∈ ℕ ^ s`, `y` in a finite
   set (`hasSum_class`, `hasSum_cone_coset`).
3. (`smoothed_term_eq`) At such a point the smoothing factor `1 - q * [𝔮 ∣ I]` is minus the sum
   of the `q - 1` nontrivial characters of `𝓞 F / 𝔮 ≅ ZMod q`, and `N(I)` is a constant times the
   product over the real places of affine forms in `m`: the term is a combination of the terms
   `coneSeq * mono` of erh-27's cone series (`ConeSum.lean`).
4. (`exists_boxSum`) By `exists_entire_coneSum` each of these series is entire, and its value at
   `-e` times `(∏ (1 - ξ v)) ^ K` is a finite sum whose coefficients are differences of the
   values of the norm polynomial; with `eulerList_mem` the coefficients of
   `c₀ * (value at 0) - cₑ * (value at -e)` lie in every subgroup containing the numbers
   `c₀ - cₑ * N(I) ^ e`. The sum over the characters is handled by `smoothing_sum_mem`
   (`SmoothingRoots.lean`: `q / (1 - x)` is a polynomial with integer coefficients in a `q`-th
   root of unity `x ≠ 1`, so no Galois theory is needed).
5. (`exists_classSum`, `smoothed_congruence`) Sum over box points, cones and classes; the
   continuation given in the hypothesis agrees with the entire function so obtained by the
   identity theorem on `ℂ \ {1}`.
-/

open NumberField Finset
open scoped nonZeroDivisors

namespace New.OddPart.Shintani

open New.OddPart.Arrangement New.OddPart.CassouNogues

variable {F : Type*} [Field F] [NumberField F]

/-! ### Small tools -/

/-- The integer of `F` with a given image in `F` (and `0` if there is none). -/
noncomputable def intOf (x : F) : 𝓞 F := by
  classical exact if h : ∃ γ : 𝓞 F, (γ : F) = x then h.choose else 0

omit [NumberField F] in
lemma coe_intOf {x : F} (h : ∃ γ : 𝓞 F, (γ : F) = x) : ((intOf x : 𝓞 F) : F) = x := by
  classical
  simp only [intOf, h, ↓reduceDIte]
  exact h.choose_spec

omit [NumberField F] in
lemma intOf_coe (γ : 𝓞 F) : intOf (γ : F) = γ :=
  RingOfIntegers.coe_injective (coe_intOf ⟨γ, rfl⟩)

/-- The ideal `I` with `(N) * I = (γ) * 𝔞` (and `⊥` if there is none). -/
noncomputable def genIdeal (𝔞 : Ideal (𝓞 F)) (N γ : 𝓞 F) : Ideal (𝓞 F) := by
  classical exact if h : ∃ I : Ideal (𝓞 F), Ideal.span {N} * I = Ideal.span {γ} * 𝔞
    then h.choose else ⊥

omit [NumberField F] in
lemma span_mul_genIdeal {𝔞 : Ideal (𝓞 F)} {N γ : 𝓞 F}
    (h : ∃ I : Ideal (𝓞 F), Ideal.span {N} * I = Ideal.span {γ} * 𝔞) :
    Ideal.span {N} * genIdeal 𝔞 N γ = Ideal.span {γ} * 𝔞 := by
  classical
  simp only [genIdeal, h, ↓reduceDIte]
  exact h.choose_spec

lemma genIdeal_eq {𝔞 I : Ideal (𝓞 F)} {N γ : 𝓞 F} (hN : N ≠ 0)
    (h : Ideal.span {N} * I = Ideal.span {γ} * 𝔞) : genIdeal 𝔞 N γ = I := by
  have hspan : Ideal.span {N} ≠ (⊥ : Ideal (𝓞 F)) := by
    simpa [Ideal.span_singleton_eq_bot] using hN
  exact mul_left_cancel₀ hspan ((span_mul_genIdeal ⟨I, h⟩).trans h.symm)

/-- Complex powers of a product of nonnegative reals. -/
lemma prod_ofReal_cpow {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (r : ℂ) :
    ((∏ i ∈ s, x i : ℝ) : ℂ) ^ r = ∏ i ∈ s, ((x i : ℝ) : ℂ) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (hx a (mem_insert_self a s))
        (prod_nonneg fun i hi ↦ hx i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hx i (mem_insert_of_mem hi)]

lemma pow_mod_of_pow_eq_one {ω : ℂ} {q : ℕ} (hω : ω ^ q = 1) (n : ℕ) : ω ^ (n % q) = ω ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n q, pow_add, pow_mul, hω, one_pow, mul_one]

/-- A prime of prime norm `q` is the kernel of a ring homomorphism onto `ZMod q`. -/
lemma exists_ringHom_zmod {𝔮 : Ideal (𝓞 F)} {q : ℕ} (hq : q.Prime) (h : Ideal.absNorm 𝔮 = q) :
    ∃ φ : 𝓞 F →+* ZMod q, RingHom.ker φ = 𝔮 := by
  classical
  have hcard : Nat.card (𝓞 F ⧸ 𝔮) = q := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, h]
  have : Finite (𝓞 F ⧸ 𝔮) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hq.ne_zero)
  have : Fintype (𝓞 F ⧸ 𝔮) := Fintype.ofFinite _
  have hcard' : Fintype.card (𝓞 F ⧸ 𝔮) = q := by rw [← Nat.card_eq_fintype_card, hcard]
  let e := ZMod.ringEquivOfPrime (𝓞 F ⧸ 𝔮) hq hcard'
  refine ⟨(e.symm : (𝓞 F ⧸ 𝔮) →+* ZMod q).comp (Ideal.Quotient.mk 𝔮), ?_⟩
  ext x
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

/-- The smoothing factor as a sum over the nontrivial characters of `ZMod q`. -/
lemma smoothing_factor_eq {q : ℕ} (hq : q.Prime) {ω : ℂ} (hω : IsPrimitiveRoot ω q) (k : ℕ) :
    (if q ∣ k then 1 - (q : ℂ) else 1) = -∑ j ∈ (range q).erase 0, ω ^ (j * k) := by
  have h0 : (0 : ℕ) ∈ range q := mem_range.2 hq.pos
  have hsum : ∑ j ∈ (range q).erase 0, ω ^ (j * k) = ∑ j ∈ range q, (ω ^ k) ^ j - 1 := by
    rw [sum_erase_eq_sub h0, zero_mul, pow_zero]
    congr 1
    exact sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]
  rw [hsum]
  by_cases hk : q ∣ k
  · have h1 : ω ^ k = 1 := (hω.pow_eq_one_iff_dvd k).2 hk
    simp [hk, h1]
  · have h1 : ω ^ k ≠ 1 := fun h ↦ hk ((hω.pow_eq_one_iff_dvd k).1 h)
    have h2 : (ω ^ k) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    rw [geom_sum_eq h1, h2]
    simp [hk]

/-! ### The lattice of an ideal in `F` -/

/-- The image in `F` of an ideal of `𝓞 F`, as an additive subgroup. -/
def rayLattice (J : Ideal (𝓞 F)) : AddSubgroup F :=
  J.toAddSubgroup.map (algebraMap (𝓞 F) F).toAddMonoidHom

omit [NumberField F] in
lemma mem_rayLattice {J : Ideal (𝓞 F)} {x : F} : x ∈ rayLattice J ↔ ∃ μ ∈ J, (μ : F) = x := by
  simp [rayLattice, AddSubgroup.mem_map]

/-- Every element of `F` has a positive integer multiple in a nonzero ideal. -/
lemma exists_nat_smul_mem_rayLattice {J : Ideal (𝓞 F)} (hJ : J ≠ ⊥) (v : F) :
    ∃ n : ℕ, 0 < n ∧ (n : ℚ) • v ∈ rayLattice J := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) v
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hd0 : Ideal.absNorm (Ideal.span {y}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hy0
  have hM0 : Ideal.absNorm J ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {y}))
  refine ⟨Ideal.absNorm J * Ideal.absNorm (Ideal.span {y}),
    Nat.mul_pos (Nat.pos_of_ne_zero hM0) (Nat.pos_of_ne_zero hd0), ?_⟩
  refine mem_rayLattice.2 ⟨(Ideal.absNorm J : 𝓞 F) * (t * x),
    J.mul_mem_right _ (Ideal.absNorm_mem J), ?_⟩
  have hyF : (algebraMap (𝓞 F) F) y ≠ 0 := by
    simpa using hy0
  have htF : (algebraMap (𝓞 F) F) t * (algebraMap (𝓞 F) F) y =
      ((Ideal.absNorm (Ideal.span {y}) : ℕ) : F) := by
    rw [← map_mul, ht, map_natCast]
  have key : (algebraMap (𝓞 F) F) ((Ideal.absNorm J : 𝓞 F) * (t * x)) =
      ((Ideal.absNorm J * Ideal.absNorm (Ideal.span {y}) : ℕ) : ℚ) •
        ((algebraMap (𝓞 F) F) x / (algebraMap (𝓞 F) F) y) := by
    rw [Rat.smul_def, map_mul, map_mul, map_natCast]
    push_cast
    rw [← htF]
    field_simp
  exact key

/-- For a nonzero ideal `𝔞`, an ideal `𝔟` with `𝔞 * 𝔟 = (N)`, `N` a positive integer. -/
lemma exists_mul_eq_span_natCast {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) :
    ∃ (𝔟 : Ideal (𝓞 F)) (N : ℕ), 0 < N ∧ 𝔞 * 𝔟 = Ideal.span {(N : 𝓞 F)} := by
  have h1 : Ideal.span {((Ideal.absNorm 𝔞 : ℕ) : 𝓞 F)} ≤ 𝔞 :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.absNorm_mem 𝔞)
  obtain ⟨𝔟, h𝔟⟩ := Ideal.dvd_iff_le.2 h1
  exact ⟨𝔟, _, Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h𝔞), h𝔟.symm⟩

/-! ### Sums over a cone and over a class -/

/-- **A sum over the points of a coset in a cone, from the sums over `ℕ ^ s`.** -/
theorem hasSum_cone_coset {s : Finset F} (hs : LinearIndepOn ℚ id (s : Set F)) (Λ : AddSubgroup F)
    (hsΛ : ∀ v ∈ s, v ∈ Λ) (x₀ : F) [Fintype {y : F // y ∈ box ℚ s ∧ y - x₀ ∈ Λ}] (G : F → ℂ)
    (z : {y : F // y ∈ box ℚ s ∧ y - x₀ ∈ Λ} → ℂ)
    (hz : ∀ y : {y : F // y ∈ box ℚ s ∧ y - x₀ ∈ Λ},
      HasSum (fun m : s → ℕ ↦ G (y + ∑ v : s, m v • (v : F))) (z y)) :
    HasSum (fun x : {x : F // x ∈ openCone ℚ s ∧ x - x₀ ∈ Λ} ↦ G x) (∑ y, z y) := by
  classical
  refine ((conePointsEquiv hs Λ hsΛ x₀).hasSum_iff).1 ?_
  refine ((Equiv.sigmaEquivProd _ _).hasSum_iff).1 ?_
  exact hasSum_sigma_of_fintype fun y ↦ hz y

variable [IsTotallyReal F]

/-- The data of a point of the coset `N + 𝔪 * 𝔟`: its integer, the ideal it generates. -/
lemma genIdeal_point {𝔪 𝔞 𝔟 : Ideal (𝓞 F)} {N : 𝓞 F} (h𝔞 : 𝔞 ≠ ⊥) (hcop : 𝔞 ⊔ 𝔪 = ⊤)
    (h𝔞𝔟 : 𝔞 * 𝔟 = Ideal.span {N}) (hN : ∀ w, 0 < sigO w N) {x : F} (hx : TotPos x)
    (hxΛ : x - (N : F) ∈ rayLattice (𝔪 * 𝔟)) :
    ((intOf x : 𝓞 F) : F) = x ∧ intOf x - N ∈ 𝔪 * 𝔟 ∧ (∀ w, 0 < sigO w (intOf x)) ∧
      Ideal.span {N} * genIdeal 𝔞 N (intOf x) = Ideal.span {intOf x} * 𝔞 ∧
      genIdeal 𝔞 N (intOf x) ≠ ⊥ ∧ RayEquiv 𝔪 (genIdeal 𝔞 N (intOf x)) 𝔞 := by
  obtain ⟨μ, hμ, hμx⟩ := mem_rayLattice.1 hxΛ
  have hx' : ((N + μ : 𝓞 F) : F) = x := by
    have h1 : ((N + μ : 𝓞 F) : F) = (N : F) + (μ : F) := map_add (algebraMap (𝓞 F) F) _ _
    rw [h1, hμx]
    ring
  have hint : intOf x = N + μ := by rw [← hx', intOf_coe]
  have hcong : intOf x - N ∈ 𝔪 * 𝔟 := by
    rw [hint, add_sub_cancel_left]
    exact hμ
  have hpos : ∀ w, 0 < sigO w (intOf x) := fun w ↦ by
    have : sigO w (intOf x) = sig w x := by rw [hint, ← hx']; rfl
    rw [this]
    exact hx w
  have heq := span_mul_genIdeal (exists_ideal_of_gen (𝔪 := 𝔪) h𝔞𝔟 hcong)
  have hγ0 : intOf x ≠ 0 := by
    intro h0
    have := hpos (Classical.arbitrary _)
    rw [h0, map_zero] at this
    exact lt_irrefl _ this
  refine ⟨by rw [hint, hx'], hcong, hpos, heq, ?_,
    (rayEquiv_iff_exists_gen h𝔞 hcop h𝔞𝔟 hN _).2 ⟨intOf x, hpos, hcong, heq⟩⟩
  intro hbot
  rw [hbot, Ideal.mul_bot] at heq
  have : Ideal.span {intOf x} * 𝔞 ≠ ⊥ :=
    mul_ne_zero (by simpa [Ideal.span_singleton_eq_bot] using hγ0) h𝔞
  exact this heq.symm

/-- **A sum over the ideals of a narrow ray class, from the sums over the cones** of a Shintani
domain for the coset `N + 𝔪 * 𝔟`. -/
theorem hasSum_class {𝔪 𝔞 𝔟 : Ideal (𝓞 F)} {N : 𝓞 F} (h𝔞 : 𝔞 ≠ ⊥) (hcop : 𝔞 ⊔ 𝔪 = ⊤)
    (h𝔞𝔟 : 𝔞 * 𝔟 = Ideal.span {N}) (hN : ∀ w, 0 < sigO w N) {T : Finset (Finset F)}
    (hTpos : ∀ s ∈ T, openCone ℚ s ⊆ {x | TotPos x})
    (hTuniq : ∀ x : F, TotPos x → x - (N : F) ∈ rayLattice (𝔪 * 𝔟) →
      ∃! p : (𝓞 F)ˣ × Finset F, p.1 ∈ rayUnits 𝔪 ∧ p.2 ∈ T ∧
        ((p.1 : 𝓞 F) : F) * x ∈ openCone ℚ p.2 ∧
          ((p.1 : 𝓞 F) : F) * x - (N : F) ∈ rayLattice (𝔪 * 𝔟))
    (Φ : Ideal (𝓞 F) → ℂ) (Z : ↥T → ℂ)
    (hZ : ∀ s : ↥T,
      HasSum (fun x : {x : F // x ∈ openCone ℚ s.1 ∧ x - (N : F) ∈ rayLattice (𝔪 * 𝔟)} ↦
        Φ (genIdeal 𝔞 N (intOf (x : F)))) (Z s)) :
    HasSum (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ RayEquiv 𝔪 I 𝔞} ↦ Φ I) (∑ s, Z s) := by
  classical
  have hN0 : N ≠ 0 := by
    rintro rfl
    have := hN (Classical.arbitrary _)
    simp at this
  have hpt := fun (x : F) (hx : TotPos x) (hxΛ : x - (N : F) ∈ rayLattice (𝔪 * 𝔟)) ↦
    genIdeal_point h𝔞 hcop h𝔞𝔟 hN hx hxΛ
  let Ψ : (Σ s : ↥T, {x : F // x ∈ openCone ℚ s.1 ∧ x - (N : F) ∈ rayLattice (𝔪 * 𝔟)}) →
      {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ RayEquiv 𝔪 I 𝔞} := fun p ↦
    ⟨genIdeal 𝔞 N (intOf (p.2 : F)), (hpt p.2.1 (hTpos _ p.1.2 p.2.2.1) p.2.2.2).2.2.2.2⟩
  have hinj : Function.Injective Ψ := by
    rintro ⟨⟨s, hs⟩, ⟨x, hx, hxΛ⟩⟩ ⟨⟨s', hs'⟩, ⟨x', hx', hxΛ'⟩⟩ h
    have hI : genIdeal 𝔞 N (intOf x) = genIdeal 𝔞 N (intOf x') := congrArg Subtype.val h
    obtain ⟨hc, hcong, hpos, heq, -, hray⟩ := hpt x (hTpos s hs hx) hxΛ
    obtain ⟨hc', hcong', hpos', heq', -, -⟩ := hpt x' (hTpos s' hs' hx') hxΛ'
    rw [← hI] at heq'
    obtain ⟨u, hu, huγ⟩ := exists_rayUnit_mul_eq h𝔞 (hray.sup_eq_top hcop) h𝔞𝔟 hN0 hpos hpos'
      hcong hcong' heq heq'
    have hx'x : x' = ((u : 𝓞 F) : F) * x := by
      rw [← hc, ← hc', huγ]
      exact map_mul (algebraMap (𝓞 F) F) _ _
    obtain ⟨p₀, -, huniq⟩ := hTuniq x (hTpos s hs hx) hxΛ
    have h1 := huniq (1, s) ⟨(rayUnits 𝔪).one_mem, hs, by simpa using hx, by simpa using hxΛ⟩
    have h2 := huniq (u, s') ⟨hu, hs', by rw [← hx'x]; exact hx', by rw [← hx'x]; exact hxΛ'⟩
    have h3 : ((1 : (𝓞 F)ˣ), s) = (u, s') := h1.trans h2.symm
    obtain ⟨hu1, hss⟩ := Prod.mk.inj h3
    subst hss
    have hxx : x' = x := by rw [hx'x, ← hu1]; simp
    subst hxx
    rfl
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨I, hI0, hI⟩
    obtain ⟨γ, hpos, hcong, heq⟩ := (rayEquiv_iff_exists_gen h𝔞 hcop h𝔞𝔟 hN I).1 hI
    have hxΛ : (γ : F) - (N : F) ∈ rayLattice (𝔪 * 𝔟) :=
      mem_rayLattice.2 ⟨γ - N, hcong, map_sub (algebraMap (𝓞 F) F) _ _⟩
    obtain ⟨⟨u, s⟩, ⟨-, hs, hcone, hcos⟩, -⟩ := hTuniq (γ : F) hpos hxΛ
    refine ⟨⟨⟨s, hs⟩, ⟨((u : 𝓞 F) : F) * (γ : F), hcone, hcos⟩⟩, Subtype.ext ?_⟩
    change genIdeal 𝔞 N (intOf (((u : 𝓞 F) : F) * (γ : F))) = I
    have : ((u : 𝓞 F) : F) * (γ : F) = (((u : 𝓞 F) * γ : 𝓞 F) : F) :=
      (map_mul (algebraMap (𝓞 F) F) _ _).symm
    rw [this, intOf_coe]
    refine genIdeal_eq hN0 ?_
    rw [heq, Ideal.span_singleton_mul_left_unit u.isUnit]
  have h1 : HasSum (fun p : Σ s : ↥T,
      {x : F // x ∈ openCone ℚ s.1 ∧ x - (N : F) ∈ rayLattice (𝔪 * 𝔟)} ↦
      Φ (genIdeal 𝔞 N (intOf (p.2 : F)))) (∑ s : ↥T, Z s) :=
    hasSum_sigma_of_fintype fun s ↦ hZ s
  exact ((Equiv.ofBijective Ψ ⟨hinj, hsurj⟩).hasSum_iff
    (f := fun I : {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ RayEquiv 𝔪 I 𝔞} ↦ Φ I)).1 h1

/-! ### The smoothed term at a point of a cone -/

omit [IsTotallyReal F] in
/-- A prime that does not contain `N` divides the ideal `I` with `(N) * I = (γ) * 𝔞` exactly when
it contains `γ`. -/
lemma dvd_iff_mem_of_span_mul_eq {𝔞 𝔟 𝔮 I : Ideal (𝓞 F)} {N γ : 𝓞 F} (h𝔮 : 𝔮.IsPrime)
    (h𝔮0 : 𝔮 ≠ ⊥) (hNq : N ∉ 𝔮) (h𝔞𝔟 : 𝔞 * 𝔟 = Ideal.span {N})
    (heq : Ideal.span {N} * I = Ideal.span {γ} * 𝔞) : 𝔮 ∣ I ↔ γ ∈ 𝔮 := by
  have hprime : Prime 𝔮 := Ideal.prime_of_isPrime h𝔮0 h𝔮
  have hN𝔞 : N ∈ 𝔞 := Ideal.mul_le_left (h𝔞𝔟 ▸ Ideal.mem_span_singleton_self N)
  have h𝔞q : ¬𝔮 ∣ 𝔞 := fun h ↦ hNq (Ideal.dvd_iff_le.1 h hN𝔞)
  have hNq' : ¬𝔮 ∣ Ideal.span {N} := fun h ↦
    hNq (Ideal.dvd_iff_le.1 h (Ideal.mem_span_singleton_self N))
  constructor
  · intro h
    have h1 : 𝔮 ∣ Ideal.span {γ} * 𝔞 := heq ▸ Dvd.dvd.mul_left h _
    rcases hprime.dvd_or_dvd h1 with h2 | h2
    · exact Ideal.dvd_iff_le.1 h2 (Ideal.mem_span_singleton_self γ)
    · exact absurd h2 h𝔞q
  · intro h
    have h1 : 𝔮 ∣ Ideal.span {N} * I := by
      rw [heq]
      exact Dvd.dvd.mul_right (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 h)) _
    rcases hprime.dvd_or_dvd h1 with h2 | h2
    · exact absurd h2 hNq'
    · exact h2

/-- **The norm of the ideal of a point `γ = η + ∑ m v • g v` of a cone**: its complex powers are
a constant power times the term `coneSeq` of the cone series. -/
lemma absNorm_cpow_eq_coneSeq {𝔞 I : Ideal (𝓞 F)} {N : 𝓞 F} (hN : ∀ w, 0 < sigO w N)
    {s : Finset F} (η : 𝓞 F) (g : s → 𝓞 F) (hg : ∀ v : s, ((g v : 𝓞 F) : F) = v) (m : s → ℕ)
    (hpos : ∀ w, 0 < sigO w (η + ∑ v, m v • g v))
    (heq : Ideal.span {N} * I = Ideal.span {η + ∑ v, m v • g v} * 𝔞) (σ : ℂ) :
    ((Ideal.absNorm I : ℕ) : ℂ) ^ (-σ) =
      ((((Ideal.absNorm 𝔞 : ℝ) / ∏ w, sigO w N : ℝ) : ℂ) ^ (-σ)) *
        coneSeq (fun (w : InfinitePlace F) (v : s) ↦ sig w (v : F)) (fun w ↦ sigO w η) σ m := by
  classical
  set γ : 𝓞 F := η + ∑ v, m v • g v with hγ
  set κ : ℝ := (Ideal.absNorm 𝔞 : ℝ) / ∏ w, sigO w N with hκ
  have hprodN : 0 < ∏ w, sigO w N := prod_pos fun w _ ↦ hN w
  have hκ0 : 0 ≤ κ := div_nonneg (Nat.cast_nonneg _) hprodN.le
  have hnorm : ((Ideal.absNorm I : ℕ) : ℝ) = κ * ∏ w, sigO w γ := by
    have := absNorm_mul_prod_eq hN hpos heq
    rw [hκ]
    field_simp
    linarith
  have hsig : ∀ w : InfinitePlace F, ((sigO w γ : ℝ) : ℂ) =
      ∑ v : s, ((sig w (v : F) : ℝ) : ℂ) * castPt m v + ((sigO w η : ℝ) : ℂ) := by
    intro w
    rw [hγ, map_add, map_sum, add_comm]
    push_cast
    congr 1
    refine sum_congr rfl fun v _ ↦ ?_
    rw [map_nsmul, nsmul_eq_mul, mul_comm]
    have : sigO w (g v) = sig w (v : F) := by rw [← hg v]; rfl
    rw [this]
    simp [castPt]
  have h1 : ((Ideal.absNorm I : ℕ) : ℂ) = ((κ * ∏ w, sigO w γ : ℝ) : ℂ) := by
    rw [← hnorm]
    simp
  rw [h1, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hκ0 (prod_nonneg fun w _ ↦ (hpos w).le),
    prod_ofReal_cpow _ _ fun w _ ↦ (hpos w).le]
  congr 1
  unfold coneSeq coneFun
  exact prod_congr rfl fun w _ ↦ by rw [hsig w]

open scoped Classical in
/-- **The smoothed term at a point `γ = η + ∑ m v • g v` of a cone**, as a combination of the
terms `coneSeq * mono` of the cone series: the smoothing factor is minus the sum of the
nontrivial characters of `𝓞 F / 𝔮 ≅ ZMod q`, and the norm is a constant times the product over
the places of the affine forms in `m`. -/
lemma smoothed_term_eq {𝔞 𝔟 𝔮 I : Ideal (𝓞 F)} {N : 𝓞 F} {q : ℕ} (hq : q.Prime)
    (h𝔮 : 𝔮.IsPrime) (h𝔮0 : 𝔮 ≠ ⊥) (hNq : N ∉ 𝔮) (h𝔞𝔟 : 𝔞 * 𝔟 = Ideal.span {N})
    (hN : ∀ w, 0 < sigO w N) {φ : 𝓞 F →+* ZMod q} (hφ : RingHom.ker φ = 𝔮) {ω : ℂ}
    (hω : IsPrimitiveRoot ω q) {s : Finset F} (η : 𝓞 F) (g : s → 𝓞 F)
    (hg : ∀ v : s, ((g v : 𝓞 F) : F) = v) (m : s → ℕ)
    (hpos : ∀ w, 0 < sigO w (η + ∑ v, m v • g v))
    (heq : Ideal.span {N} * I = Ideal.span {η + ∑ v, m v • g v} * 𝔞) (σ : ℂ) :
    (if 𝔮 ∣ I then 1 - (q : ℂ) else 1) * ((Ideal.absNorm I : ℕ) : ℂ) ^ (-σ) =
      ∑ j ∈ (range q).erase 0,
        (-((((Ideal.absNorm 𝔞 : ℝ) / ∏ w, sigO w N : ℝ) : ℂ) ^ (-σ)) * ω ^ (j * (φ η).val)) *
          (coneSeq (fun (w : InfinitePlace F) (v : s) ↦ sig w (v : F)) (fun w ↦ sigO w η) σ m *
            mono (fun v : s ↦ ω ^ (j * (φ (g v)).val)) m) := by
  classical
  have : NeZero q := ⟨hq.ne_zero⟩
  set γ : 𝓞 F := η + ∑ v, m v • g v with hγ
  -- the smoothing factor
  have hdvd : 𝔮 ∣ I ↔ q ∣ (φ γ).val := by
    rw [dvd_iff_mem_of_span_mul_eq h𝔮 h𝔮0 hNq h𝔞𝔟 heq, ← hφ, RingHom.mem_ker]
    constructor
    · intro h
      rw [h, ZMod.val_zero]
      exact dvd_zero q
    · intro h
      exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _))
  have hfac : (if 𝔮 ∣ I then 1 - (q : ℂ) else 1) = -∑ j ∈ (range q).erase 0, ω ^ (j * (φ γ).val) := by
    rw [← smoothing_factor_eq hq hω]
    simp only [hdvd]
  -- the characters on the point
  have hφγ : (φ γ).val = ((φ η).val + ∑ v, m v * (φ (g v)).val) % q := by
    rw [← ZMod.val_natCast]
    congr 1
    rw [hγ, map_add, map_sum]
    push_cast
    rw [ZMod.natCast_zmod_val]
    congr 1
    refine sum_congr rfl fun v _ ↦ ?_
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  have hchar : ∀ j : ℕ, ω ^ (j * (φ γ).val) =
      ω ^ (j * (φ η).val) * mono (fun v : s ↦ ω ^ (j * (φ (g v)).val)) m := by
    intro j
    have h1 : (ω ^ j) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    rw [pow_mul, hφγ, pow_mod_of_pow_eq_one h1, pow_add, ← pow_mul, ← prod_pow_eq_pow_sum]
    congr 1
    unfold mono
    refine prod_congr rfl fun v _ ↦ ?_
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have hpow := absNorm_cpow_eq_coneSeq hN η g hg m hpos heq σ
  rw [hfac, hpow, neg_mul, sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hchar j]
  ring

/-! ### One box point of one cone -/

lemma card_infinitePlace_eq_finrank : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  classical
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, IsTotallyReal.finrank]

open scoped Classical in
/-- **The series of one box point of one cone.** For a point `y` of the coset `N + 𝔪 * 𝔟` in the
box of a cone `s` of a Shintani domain, and a prime `𝔮` of prime norm `q` containing neither `N`
nor a generator of the cone: the smoothed sum over the points `y + ∑ m v • v` continues to an
entire function `Dy`, and `q ^ M * (c₀ * Dy 0 - cₑ * Dy (-e))` lies in every additive subgroup
that contains the numbers `c₀ - cₑ * N(I) ^ e` for the ideals `I` of the class. -/
theorem exists_boxSum {𝔪 𝔞 𝔟 𝔮 : Ideal (𝓞 F)} {N : 𝓞 F} {q : ℕ} (h𝔞 : 𝔞 ≠ ⊥)
    (hcop : 𝔞 ⊔ 𝔪 = ⊤) (h𝔞𝔟 : 𝔞 * 𝔟 = Ideal.span {N}) (hN : ∀ w, 0 < sigO w N)
    (hq : q.Prime) (h𝔮 : 𝔮.IsPrime) (h𝔮0 : 𝔮 ≠ ⊥) (hNq : N ∉ 𝔮)
    {φ : 𝓞 F →+* ZMod q} (hφ : RingHom.ker φ = 𝔮) {ω : ℂ} (hω : IsPrimitiveRoot ω q)
    {s : Finset F} (hs : LinearIndepOn ℚ id (s : Set F))
    (hsΛ : ∀ v ∈ s, v ∈ rayLattice (𝔪 * 𝔟)) (hspos : ∀ v ∈ s, TotPos v)
    (hscone : openCone ℚ s ⊆ {x | TotPos x}) (hsq : ∀ v ∈ s, intOf v ∉ 𝔮)
    {y : F} (hy : y ∈ box ℚ s) (hyΛ : y - (N : F) ∈ rayLattice (𝔪 * 𝔟)) :
    ∃ Dy : ℂ → ℂ, Differentiable ℂ Dy ∧
      (∀ σ : ℂ, 1 < σ.re → HasSum (fun m : s → ℕ ↦
        (if 𝔮 ∣ genIdeal 𝔞 N (intOf (y + ∑ v : s, m v • (v : F))) then 1 - (q : ℂ) else 1) *
          ((Ideal.absNorm (genIdeal 𝔞 N (intOf (y + ∑ v : s, m v • (v : F)))) : ℕ) : ℂ) ^ (-σ))
        (Dy σ)) ∧
      ∀ (A : AddSubgroup ℂ) (e : ℕ) (c₀ cₑ : ℂ),
        (∀ I : Ideal (𝓞 F), I ≠ ⊥ → RayEquiv 𝔪 I 𝔞 →
          c₀ - cₑ * ((Ideal.absNorm I : ℕ) : ℂ) ^ e ∈ A) →
        (q : ℂ) ^ ((Fintype.card (InfinitePlace F) * e + 3) * Fintype.card (InfinitePlace F)) *
          (c₀ * Dy 0 - cₑ * Dy (-(e : ℂ))) ∈ A := by
  have : NeZero q := ⟨hq.ne_zero⟩
  set r : ℕ := Fintype.card (InfinitePlace F) with hr
  have hr0 : 0 < r := Fintype.card_pos
  -- the integers of the box point and of the generators
  have hyTot : TotPos y := hscone (box_subset_openCone s hy)
  set η : 𝓞 F := intOf y with hη
  have hηc : ((η : 𝓞 F) : F) = y := (genIdeal_point h𝔞 hcop h𝔞𝔟 hN hyTot hyΛ).1
  let g : s → 𝓞 F := fun v ↦ intOf (v : F)
  have hg : ∀ v : s, ((g v : 𝓞 F) : F) = v := fun v ↦ by
    obtain ⟨μ, -, hμ⟩ := mem_rayLattice.1 (hsΛ v v.2)
    exact coe_intOf ⟨μ, hμ⟩
  -- the points of the cone
  have hpt : ∀ m : s → ℕ, intOf (y + ∑ v : s, m v • (v : F)) = η + ∑ v, m v • g v := by
    intro m
    have : y + ∑ v : s, m v • (v : F) = ((η + ∑ v, m v • g v : 𝓞 F) : F) := by
      have e1 : ((η + ∑ v, m v • g v : 𝓞 F) : F) = (η : F) + ((∑ v, m v • g v : 𝓞 F) : F) :=
        map_add (algebraMap (𝓞 F) F) _ _
      have e2 : ((∑ v, m v • g v : 𝓞 F) : F) = ∑ v, m v • ((g v : 𝓞 F) : F) :=
        (map_sum (algebraMap (𝓞 F) F) (fun v ↦ m v • g v) univ).trans
          (sum_congr rfl fun v _ ↦ map_nsmul (algebraMap (𝓞 F) F) _ _)
      have h1 : ((η + ∑ v, m v • g v : 𝓞 F) : F) =
          (η : F) + ∑ v, m v • ((g v : 𝓞 F) : F) := by rw [e1, e2]
      rw [h1, hηc]
      congr 1
      exact sum_congr rfl fun v _ ↦ by rw [hg v]
    rw [this, intOf_coe]
  have hdata : ∀ m : s → ℕ, (∀ w, 0 < sigO w (η + ∑ v, m v • g v)) ∧
      Ideal.span {N} * genIdeal 𝔞 N (η + ∑ v, m v • g v) =
        Ideal.span {η + ∑ v, m v • g v} * 𝔞 ∧
      genIdeal 𝔞 N (η + ∑ v, m v • g v) ≠ ⊥ ∧
      RayEquiv 𝔪 (genIdeal 𝔞 N (η + ∑ v, m v • g v)) 𝔞 := by
    intro m
    have hx : TotPos (y + ∑ v : s, m v • (v : F)) := hscone (add_sum_nsmul_mem_openCone hy m)
    have hxΛ : y + ∑ v : s, m v • (v : F) - (N : F) ∈ rayLattice (𝔪 * 𝔟) :=
      (add_sum_nsmul_sub_mem_iff _ hsΛ _ y m).2 hyΛ
    have h := genIdeal_point h𝔞 hcop h𝔞𝔟 hN hx hxΛ
    rw [hpt m] at h
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  -- the data of the cone series
  let A' : InfinitePlace F → s → ℝ := fun w v ↦ sig w (v : F)
  let B' : InfinitePlace F → ℝ := fun w ↦ sigO w η
  have hA' : ∀ w v, 0 < A' w v := fun w v ↦ hspos v v.2 w
  have hB' : ∀ w, 0 < B' w := fun w ↦ by
    have : sigO w η = sig w y := by rw [← hηc]; rfl
    rw [show B' w = sigO w η from rfl, this]
    exact hyTot w
  set a₀ : ℕ := (φ η).val with ha₀
  let a : s → ℕ := fun v ↦ (φ (g v)).val
  let ξ : ℕ → s → ℂ := fun j v ↦ ω ^ (j * a v)
  have hξ : ∀ j ∈ (range q).erase 0, ∀ v, ‖ξ j v‖ = 1 ∧ ξ j v ≠ 1 := by
    intro j hj v
    have hj0 : j ≠ 0 := (mem_erase.1 hj).1
    have hjq : j < q := mem_range.1 (mem_erase.1 hj).2
    constructor
    · refine Complex.norm_eq_one_of_pow_eq_one (n := q) ?_ hq.ne_zero
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    · intro h1
      have hdvd : q ∣ j * a v := (hω.pow_eq_one_iff_dvd _).1 h1
      rcases (Nat.Prime.dvd_mul hq).1 hdvd with h2 | h2
      · exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) hjq h2
      · have h3 : (φ (g v)).val = 0 := Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt _)
        have h4 : g v ∈ RingHom.ker φ := (ZMod.val_eq_zero _).1 h3
        rw [hφ] at h4
        exact hsq v v.2 h4
  have hDex : ∀ j : ℕ, ∃ Dc : ℂ → ℂ, j ∈ (range q).erase 0 → Differentiable ℂ Dc ∧
      (∀ σ : ℂ, (Fintype.card s : ℝ) < Fintype.card (InfinitePlace F) * σ.re →
        HasSum (fun m : s → ℕ ↦ coneSeq A' B' σ m * mono (ξ j) m) (Dc σ)) ∧
      ∀ e K : ℕ, Fintype.card (InfinitePlace F) * e + 2 < K →
        Dc (-(e : ℂ)) * (∏ i, (1 - ξ j i)) ^ K =
          ∑ m ∈ Fintype.piFinset fun _ : s ↦ Finset.range K,
            eulerAll K (coneSeq A' B' (-(e : ℂ))) m * mono (ξ j) m := by
    intro j
    by_cases hj : j ∈ (range q).erase 0
    · obtain ⟨Dc, h1, h2, h3⟩ := exists_entire_coneSum A' B' hA' hB' (ξ j)
        (fun v ↦ (hξ j hj v).1) (fun v ↦ (hξ j hj v).2)
      exact ⟨Dc, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose Dc hDc using hDex
  set κ : ℝ := (Ideal.absNorm 𝔞 : ℝ) / ∏ w, sigO w N with hκ
  have hκpos : 0 < κ := div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.1 h𝔞))) (prod_pos fun w _ ↦ hN w)
  have hκC : ((κ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκpos.ne'
  have hcard : Fintype.card s ≤ r := by
    rw [hr, card_infinitePlace_eq_finrank]
    exact LinearIndependent.fintype_card_le_finrank (R := ℚ) (b := fun v : s ↦ (v : F)) hs
  refine ⟨fun σ ↦ ∑ j ∈ (range q).erase 0, (-(((κ : ℝ) : ℂ) ^ (-σ)) * ω ^ (j * a₀)) * Dc j σ,
    ?_, ?_, ?_⟩
  · -- entire
    refine Differentiable.fun_sum fun j hj ↦ ?_
    exact ((differentiable_neg.const_cpow (Or.inl hκC)).neg.mul_const _).mul (hDc j hj).1
  · -- the series
    intro σ hσ
    have hσ' : (Fintype.card s : ℝ) < Fintype.card (InfinitePlace F) * σ.re := by
      have h1 : (Fintype.card s : ℝ) ≤ r := by exact_mod_cast hcard
      have h2 : (0 : ℝ) < r := by exact_mod_cast hr0
      calc (Fintype.card s : ℝ) ≤ r := h1
        _ = r * 1 := (mul_one _).symm
        _ < r * σ.re := mul_lt_mul_of_pos_left hσ h2
    have hterm : (fun m : s → ℕ ↦
        (if 𝔮 ∣ genIdeal 𝔞 N (intOf (y + ∑ v : s, m v • (v : F))) then 1 - (q : ℂ) else 1) *
          ((Ideal.absNorm (genIdeal 𝔞 N (intOf (y + ∑ v : s, m v • (v : F)))) : ℕ) : ℂ) ^ (-σ)) =
        fun m ↦ ∑ j ∈ (range q).erase 0, (-(((κ : ℝ) : ℂ) ^ (-σ)) * ω ^ (j * a₀)) *
          (coneSeq A' B' σ m * mono (ξ j) m) := by
      funext m
      rw [hpt m]
      exact smoothed_term_eq hq h𝔮 h𝔮0 hNq h𝔞𝔟 hN hφ hω η g hg m (hdata m).1 (hdata m).2.1 σ
    rw [hterm]
    exact hasSum_sum fun j hj ↦ ((hDc j hj).2.1 σ hσ').mul_left _
  · -- the congruence
    intro A e c₀ cₑ hAI
    set K : ℕ := r * e + 3 with hK
    let c : (s → ℕ) → ℂ := fun m ↦
      c₀ - cₑ * ((Ideal.absNorm (genIdeal 𝔞 N (η + ∑ v, m v • g v)) : ℕ) : ℂ) ^ e
    have hc_mem : ∀ m, c m ∈ A := fun m ↦ hAI _ (hdata m).2.2.1 (hdata m).2.2.2
    have hc_eq : c = c₀ • coneSeq A' B' (-((0 : ℕ) : ℂ)) -
        (cₑ * ((κ : ℝ) : ℂ) ^ e) • coneSeq A' B' (-(e : ℂ)) := by
      funext m
      have h0 := absNorm_cpow_eq_coneSeq hN η g hg m (hdata m).1 (hdata m).2.1 (-((0 : ℕ) : ℂ))
      have he := absNorm_cpow_eq_coneSeq hN η g hg m (hdata m).1 (hdata m).2.1 (-(e : ℂ))
      rw [neg_neg, Complex.cpow_natCast, Complex.cpow_natCast] at he
      rw [neg_neg, Complex.cpow_natCast, Complex.cpow_natCast, pow_zero, pow_zero, one_mul] at h0
      simp only [c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [he, ← h0]
      ring
    have hE_mem : ∀ m, eulerAll K c m ∈ A := fun m ↦ eulerList_mem A _ K hc_mem m
    have hE_eq : eulerAll K c = c₀ • eulerAll K (coneSeq A' B' (-((0 : ℕ) : ℂ))) -
        (cₑ * ((κ : ℝ) : ℂ) ^ e) • eulerAll K (coneSeq A' B' (-(e : ℂ))) := by
      rw [hc_eq]
      unfold eulerAll
      rw [eulerList_sub, eulerList_smul, eulerList_smul]
    have hj : ∀ j ∈ (range q).erase 0,
        c₀ * Dc j (-((0 : ℕ) : ℂ)) - cₑ * ((κ : ℝ) : ℂ) ^ e * Dc j (-(e : ℂ)) =
          (∑ m ∈ Fintype.piFinset fun _ : s ↦ Finset.range K, eulerAll K c m * mono (ξ j) m) /
            (∏ v, (1 - ξ j v)) ^ K := by
      intro j hj
      have hP : (∏ v, (1 - ξ j v)) ^ K ≠ 0 :=
        pow_ne_zero _ (prod_ne_zero_iff.2 fun v _ ↦ sub_ne_zero.2 (Ne.symm (hξ j hj v).2))
      have f0 := (hDc j hj).2.2 0 K (by
        rw [hK, Nat.mul_zero, Nat.zero_add]
        exact Nat.lt_add_left _ (by norm_num))
      have fe := (hDc j hj).2.2 e K (by
        rw [hK]
        exact Nat.add_lt_add_left (by norm_num) _)
      rw [eq_div_iff hP, sub_mul, mul_assoc, f0, mul_assoc, fe, hE_eq, mul_sum, mul_sum,
        ← sum_sub_distrib]
      refine sum_congr rfl fun m _ ↦ ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hcomb : c₀ * (∑ j ∈ (range q).erase 0,
          (-(((κ : ℝ) : ℂ) ^ (-(0 : ℂ))) * ω ^ (j * a₀)) * Dc j 0) -
        cₑ * (∑ j ∈ (range q).erase 0,
          (-(((κ : ℝ) : ℂ) ^ (-(-(e : ℂ)))) * ω ^ (j * a₀)) * Dc j (-(e : ℂ))) =
        -∑ j ∈ (range q).erase 0, ω ^ (j * a₀) *
          (∑ m ∈ Fintype.piFinset fun _ : s ↦ Finset.range K, eulerAll K c m *
            ∏ v, (ω ^ (j * a v)) ^ m v) / (∏ v, (1 - ω ^ (j * a v))) ^ K := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun j hj' ↦ ?_
      have h1 := hj j hj'
      simp only [Nat.cast_zero, neg_zero] at h1
      rw [neg_zero, Complex.cpow_zero, neg_neg, Complex.cpow_natCast, mul_div_assoc]
      have h2 : (∑ m ∈ Fintype.piFinset fun _ : s ↦ Finset.range K, eulerAll K c m *
          ∏ v, (ω ^ (j * a v)) ^ m v) / (∏ v, (1 - ω ^ (j * a v))) ^ K =
          c₀ * Dc j 0 - cₑ * ((κ : ℝ) : ℂ) ^ e * Dc j (-(e : ℂ)) := h1.symm
      rw [h2]
      ring
    have hmem := smoothing_sum_mem (A := A) hq.pos hω.pow_eq_one a₀ a
      (fun j hj v ↦ (hξ j hj v).2) K (eulerAll K c) hE_mem
    rw [hcomb]
    have hsplit : (q : ℂ) ^ (K * r) = ((q ^ (K * (r - Fintype.card s)) : ℕ) : ℂ) *
        (q : ℂ) ^ (K * Fintype.card s) := by
      push_cast
      rw [← pow_add, ← mul_add, Nat.sub_add_cancel hcard]
    rw [hsplit, mul_neg, mul_assoc, ← nsmul_eq_mul]
    exact A.neg_mem (A.nsmul_mem hmem _)

/-! ### One narrow ray class -/

open scoped Classical in
/-- **The smoothed partial zeta function of a narrow ray class.** For a class (of `𝔞`, prime to
`𝔪`) there is a bound `B` such that for every prime `𝔮` of prime norm `q > B` the smoothed series
`∑ (1 - q * [𝔮 ∣ I]) * N(I) ^ (-σ)` over the ideals of the class continues to an entire function
`D`, and `q ^ M * (c₀ * D 0 - cₑ * D (-e))` lies in every additive subgroup of `ℂ` that contains
the numbers `c₀ - cₑ * N(I) ^ e` for the ideals `I` of the class. -/
theorem exists_classSum {𝔪 𝔞 : Ideal (𝓞 F)} (h𝔪 : 𝔪 ≠ ⊥) (h𝔞 : 𝔞 ≠ ⊥) (hcop : 𝔞 ⊔ 𝔪 = ⊤) :
    ∃ B : ℕ, ∀ 𝔮 : Ideal (𝓞 F), 𝔮.IsPrime → (Ideal.absNorm 𝔮).Prime → B < Ideal.absNorm 𝔮 →
      ∃ D : ℂ → ℂ, Differentiable ℂ D ∧
        (∀ σ : ℂ, 1 < σ.re → HasSum (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ RayEquiv 𝔪 I 𝔞} ↦
          (if 𝔮 ∣ (I : Ideal (𝓞 F)) then 1 - ((Ideal.absNorm 𝔮 : ℕ) : ℂ) else 1) *
            ((Ideal.absNorm (I : Ideal (𝓞 F)) : ℕ) : ℂ) ^ (-σ)) (D σ)) ∧
        ∀ (A : AddSubgroup ℂ) (e : ℕ) (c₀ cₑ : ℂ),
          (∀ I : Ideal (𝓞 F), I ≠ ⊥ → RayEquiv 𝔪 I 𝔞 →
            c₀ - cₑ * ((Ideal.absNorm I : ℕ) : ℂ) ^ e ∈ A) →
          ((Ideal.absNorm 𝔮 : ℕ) : ℂ) ^
              ((Fintype.card (InfinitePlace F) * e + 3) * Fintype.card (InfinitePlace F)) *
            (c₀ * D 0 - cₑ * D (-(e : ℂ))) ∈ A := by
  obtain ⟨𝔟, N₀, hN₀, h𝔞𝔟⟩ := exists_mul_eq_span_natCast h𝔞
  have hN : ∀ w : InfinitePlace F, 0 < sigO w (N₀ : 𝓞 F) := fun w ↦ by
    rw [map_natCast]
    exact_mod_cast hN₀
  have hN0 : (N₀ : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hN₀.ne'
  have hN𝔟 : (N₀ : 𝓞 F) ∈ 𝔟 := Ideal.mul_le_right (h𝔞𝔟 ▸ Ideal.mem_span_singleton_self _)
  have h𝔟0 : 𝔟 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at h𝔞𝔟
    exact hN0 (Ideal.span_singleton_eq_bot.1 h𝔞𝔟.symm)
  have h𝔪𝔟 : 𝔪 * 𝔟 ≠ ⊥ := mul_ne_zero h𝔪 h𝔟0
  have := rayUnits_finiteIndex h𝔪
  have hU : ∀ u ∈ rayUnits 𝔪, TotPos ((u : 𝓞 F) : F) := fun u hu ↦ hu.2
  have hstab : ∀ u ∈ rayUnits 𝔪, ∀ x : F, x - ((N₀ : 𝓞 F) : F) ∈ rayLattice (𝔪 * 𝔟) →
      ((u : 𝓞 F) : F) * x - ((N₀ : 𝓞 F) : F) ∈ rayLattice (𝔪 * 𝔟) := by
    intro u hu x hx
    obtain ⟨μ, hμ, hμx⟩ := mem_rayLattice.1 hx
    refine mem_rayLattice.2 ⟨((u : 𝓞 F) - 1) * (N₀ : 𝓞 F) + (u : 𝓞 F) * μ,
      (𝔪 * 𝔟).add_mem (Ideal.mul_mem_mul hu.1 hN𝔟) (Ideal.mul_mem_left _ _ hμ), ?_⟩
    have e1 : (algebraMap (𝓞 F) F) (((u : 𝓞 F) - 1) * (N₀ : 𝓞 F) + (u : 𝓞 F) * μ) =
        ((algebraMap (𝓞 F) F) (u : 𝓞 F) - 1) * (algebraMap (𝓞 F) F) (N₀ : 𝓞 F) +
          (algebraMap (𝓞 F) F) (u : 𝓞 F) * (algebraMap (𝓞 F) F) μ := by
      rw [map_add, map_mul, map_mul, map_sub, map_one]
    have e2 : (algebraMap (𝓞 F) F) μ = x - (algebraMap (𝓞 F) F) (N₀ : 𝓞 F) := hμx
    change (algebraMap (𝓞 F) F) (((u : 𝓞 F) - 1) * (N₀ : 𝓞 F) + (u : 𝓞 F) * μ) =
      (algebraMap (𝓞 F) F) (u : 𝓞 F) * x - (algebraMap (𝓞 F) F) (N₀ : 𝓞 F)
    rw [e1, e2]
    ring
  obtain ⟨T, hTli, hTgen, hTpos, hTuniq⟩ := exists_shintani_domain (rayUnits 𝔪) hU
    (rayLattice (𝔪 * 𝔟)) ((N₀ : 𝓞 F) : F) (fun v _ ↦ exists_nat_smul_mem_rayLattice h𝔪𝔟 v) hstab
  refine ⟨Ideal.absNorm (Ideal.span {(N₀ : 𝓞 F)}) +
    ∑ s ∈ T, ∑ v ∈ s, Ideal.absNorm (Ideal.span {intOf v}), fun 𝔮 h𝔮 hqp hB ↦ ?_⟩
  have h𝔮0 : 𝔮 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot] at hqp
    exact Nat.not_prime_zero hqp
  have hnotmem : ∀ x : 𝓞 F, x ≠ 0 → Ideal.absNorm (Ideal.span {x}) ≤
      Ideal.absNorm (Ideal.span {(N₀ : 𝓞 F)}) +
        ∑ s ∈ T, ∑ v ∈ s, Ideal.absNorm (Ideal.span {intOf v}) → x ∉ 𝔮 := by
    intro x hx0 hle hx
    have h1 : Ideal.absNorm 𝔮 ∣ Ideal.absNorm (Ideal.span {x}) :=
      Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hx)
    have h2 : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
      exact hx0
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h2) h1) (not_le.2 (lt_of_le_of_lt hle hB))
  have hNq : (N₀ : 𝓞 F) ∉ 𝔮 := hnotmem _ hN0 (Nat.le_add_right _ _)
  have hgen : ∀ s ∈ T, ∀ v ∈ s, intOf v ∉ 𝔮 := by
    intro s hs v hv
    refine hnotmem _ ?_ ?_
    · obtain ⟨μ, -, hμ⟩ := mem_rayLattice.1 (hTgen s hs v hv).2
      intro h0
      have hc := coe_intOf ⟨μ, hμ⟩
      rw [h0] at hc
      exact (hTgen s hs v hv).1.ne_zero (hc.symm.trans (map_zero (algebraMap (𝓞 F) F)))
    · calc Ideal.absNorm (Ideal.span {intOf v})
          ≤ ∑ v ∈ s, Ideal.absNorm (Ideal.span {intOf v}) :=
            single_le_sum (f := fun v ↦ Ideal.absNorm (Ideal.span {intOf v}))
              (fun _ _ ↦ Nat.zero_le _) hv
        _ ≤ ∑ s ∈ T, ∑ v ∈ s, Ideal.absNorm (Ideal.span {intOf v}) :=
            single_le_sum (f := fun s : Finset F ↦ ∑ v ∈ s, Ideal.absNorm (Ideal.span {intOf v}))
              (fun _ _ ↦ Nat.zero_le _) hs
        _ ≤ _ := Nat.le_add_left _ _
  obtain ⟨φ, hφ⟩ := exists_ringHom_zmod hqp rfl
  have hω := Complex.isPrimitiveRoot_exp (Ideal.absNorm 𝔮) hqp.ne_zero
  have hYfin : ∀ s : ↥T, Fintype {y : F // y ∈ box ℚ s.1 ∧
      y - ((N₀ : 𝓞 F) : F) ∈ rayLattice (𝔪 * 𝔟)} := fun s ↦
    (finite_box_inter_coset s.1 (rayLattice (𝔪 * 𝔟)) ((N₀ : 𝓞 F) : F) (d := 1) one_ne_zero
      (fun z hz ↦ by
        obtain ⟨μ, -, rfl⟩ := mem_rayLattice.1 hz
        rw [Int.cast_one, one_mul]
        exact RingOfIntegers.isIntegral_coe μ)).fintype
  have hbox := fun (s : ↥T) (y : {y : F // y ∈ box ℚ s.1 ∧
      y - ((N₀ : 𝓞 F) : F) ∈ rayLattice (𝔪 * 𝔟)}) ↦
    exists_boxSum h𝔞 hcop h𝔞𝔟 hN hqp h𝔮 h𝔮0 hNq hφ hω (hTli s.1 s.2)
      (fun v hv ↦ (hTgen s.1 s.2 v hv).2) (fun v hv ↦ (hTgen s.1 s.2 v hv).1) (hTpos s.1 s.2)
      (hgen s.1 s.2) y.2.1 y.2.2
  choose Dy hDy1 hDy2 hDy3 using hbox
  refine ⟨fun σ ↦ ∑ s : ↥T, ∑ y, Dy s y σ, ?_, ?_, ?_⟩
  · exact Differentiable.fun_sum fun s _ ↦ Differentiable.fun_sum fun y _ ↦ hDy1 s y
  · intro σ hσ
    refine hasSum_class h𝔞 hcop h𝔞𝔟 hN hTpos hTuniq
      (fun I ↦ (if 𝔮 ∣ I then 1 - ((Ideal.absNorm 𝔮 : ℕ) : ℂ) else 1) *
        ((Ideal.absNorm I : ℕ) : ℂ) ^ (-σ)) (fun s ↦ ∑ y, Dy s y σ) (fun s ↦ ?_)
    exact hasSum_cone_coset (hTli s.1 s.2) _ (fun v hv ↦ (hTgen s.1 s.2 v hv).2) _
      (fun x ↦ (if 𝔮 ∣ genIdeal 𝔞 (N₀ : 𝓞 F) (intOf x) then
        1 - ((Ideal.absNorm 𝔮 : ℕ) : ℂ) else 1) *
          ((Ideal.absNorm (genIdeal 𝔞 (N₀ : 𝓞 F) (intOf x)) : ℕ) : ℂ) ^ (-σ))
      (fun y ↦ Dy s y σ) (fun y ↦ hDy2 s y σ hσ)
  · intro A e c₀ cₑ hAI
    have hsum : c₀ * (∑ s : ↥T, ∑ y, Dy s y 0) - cₑ * (∑ s : ↥T, ∑ y, Dy s y (-(e : ℂ))) =
        ∑ s : ↥T, ∑ y, (c₀ * Dy s y 0 - cₑ * Dy s y (-(e : ℂ))) := by
      simp only [mul_sum, sum_sub_distrib]
    rw [hsum, mul_sum]
    refine A.sum_mem fun s _ ↦ ?_
    rw [mul_sum]
    exact A.sum_mem fun y _ ↦ hDy3 s y A e c₀ cₑ hAI

/-! ### All classes: the congruence -/

open scoped Classical in
/-- **Theorem W: the congruence between the smoothed values at `0` and at `-e`.** Let `F` be a
totally real number field, `𝔪` a nonzero ideal, `g₀, gₑ : Ideal (𝓞 F) → ℤ` two functions that
vanish off the ideals prime to `𝔪`, are constant on the narrow ray classes modulo `𝔪`, and satisfy
`ℓ ^ n ∣ g₀ I - gₑ I * N(I) ^ e`. Then there is a bound `B` such that for every prime `𝔮` of prime
norm `q > B`: if `z₀` is the value at `0` of the continuation of
`∑ g₀ I * (1 - q * [𝔮 ∣ I]) * N(I) ^ (-s)` and `zₑ` the value at `-e` of the same series with
`gₑ`, then `c * (z₀ - zₑ) = ℓ ^ n * a` with `a` an integer and `c` prime to `ℓ` (a power of
`q`). The two values are given in the literal form of `New.IsDirichletValue`. -/
theorem smoothed_congruence {𝔪 : Ideal (𝓞 F)} (h𝔪 : 𝔪 ≠ ⊥) {ℓ : ℕ} (hℓ : ℓ.Prime) (n e : ℕ)
    (g₀ gₑ : Ideal (𝓞 F) → ℤ)
    (hsupp : ∀ I : Ideal (𝓞 F), (I = ⊥ ∨ I ⊔ 𝔪 ≠ ⊤) → g₀ I = 0 ∧ gₑ I = 0)
    (hinv : ∀ (α : 𝓞 F) (I : Ideal (𝓞 F)), PosOne 𝔪 α →
      g₀ (Ideal.span {α} * I) = g₀ I ∧ gₑ (Ideal.span {α} * I) = gₑ I)
    (hcong : ∀ I : Ideal (𝓞 F), (ℓ : ℤ) ^ n ∣ g₀ I - gₑ I * (Ideal.absNorm I : ℤ) ^ e) :
    ∃ B : ℕ, ∀ 𝔮 : Ideal (𝓞 F), 𝔮.IsPrime → (Ideal.absNorm 𝔮).Prime → B < Ideal.absNorm 𝔮 →
      ∀ z₀ zₑ : ℂ,
        (∃ f : ℂ → ℂ, DifferentiableOn ℂ f {1}ᶜ ∧ (∀ s : ℂ, 1 < s.re →
          HasSum (fun I : Ideal (𝓞 F) ↦
            ((g₀ I : ℂ) * if 𝔮 ∣ I then 1 - (Ideal.absNorm 𝔮 : ℂ) else 1) *
              (Ideal.absNorm I : ℂ) ^ (-s)) (f s)) ∧ f 0 = z₀) →
        (∃ f : ℂ → ℂ, DifferentiableOn ℂ f {1}ᶜ ∧ (∀ s : ℂ, 1 < s.re →
          HasSum (fun I : Ideal (𝓞 F) ↦
            ((gₑ I : ℂ) * if 𝔮 ∣ I then 1 - (Ideal.absNorm 𝔮 : ℂ) else 1) *
              (Ideal.absNorm I : ℂ) ^ (-s)) (f s)) ∧ f (-(e : ℂ)) = zₑ) →
        ∃ (a : ℤ) (c : ℕ), ¬ℓ ∣ c ∧ (c : ℂ) * (z₀ - zₑ) = (ℓ : ℂ) ^ n * a := by
  obtain ⟨𝒜, h𝒜, h𝒜uniq⟩ := exists_ray_representatives 𝔪 h𝔪
  have hcls := fun 𝔞 : ↥𝒜 ↦ exists_classSum h𝔪 (h𝒜 𝔞.1 𝔞.2).1 (h𝒜 𝔞.1 𝔞.2).2
  choose Bc hBc using hcls
  refine ⟨ℓ + ∑ 𝔞 : ↥𝒜, Bc 𝔞, fun 𝔮 h𝔮 hqp hB z₀ zₑ hz₀ hzₑ ↦ ?_⟩
  set q : ℕ := Ideal.absNorm 𝔮 with hq
  have hBc' : ∀ 𝔞 : ↥𝒜, Bc 𝔞 < q := fun 𝔞 ↦
    lt_of_le_of_lt ((single_le_sum (f := Bc) (fun _ _ ↦ Nat.zero_le _) (mem_univ 𝔞)).trans
      (Nat.le_add_left _ _)) hB
  have hqℓ : q ≠ ℓ := by
    intro h
    have : ℓ < q := lt_of_le_of_lt (Nat.le_add_right _ _) hB
    omega
  choose D hD1 hD2 hD3 using fun 𝔞 : ↥𝒜 ↦ hBc 𝔞 𝔮 h𝔮 hqp (hBc' 𝔞)
  -- a function constant on the narrow ray classes
  have hgray : ∀ g : Ideal (𝓞 F) → ℤ,
      (∀ (α : 𝓞 F) (I : Ideal (𝓞 F)), PosOne 𝔪 α → g (Ideal.span {α} * I) = g I) →
      ∀ I J : Ideal (𝓞 F), RayEquiv 𝔪 I J → g I = g J := by
    rintro g hg I J ⟨α, β, hα, hβ, h⟩
    rw [← hg α I hα, h, hg β J hβ]
  -- the series of a weight is the sum over the classes
  have key : ∀ g : Ideal (𝓞 F) → ℤ, (∀ I : Ideal (𝓞 F), (I = ⊥ ∨ I ⊔ 𝔪 ≠ ⊤) → g I = 0) →
      (∀ (α : 𝓞 F) (I : Ideal (𝓞 F)), PosOne 𝔪 α → g (Ideal.span {α} * I) = g I) →
      ∀ σ : ℂ, 1 < σ.re → HasSum (fun I : Ideal (𝓞 F) ↦
        ((g I : ℂ) * if 𝔮 ∣ I then 1 - (q : ℂ) else 1) * (Ideal.absNorm I : ℂ) ^ (-σ))
        (∑ 𝔞 : ↥𝒜, (g 𝔞.1 : ℂ) * D 𝔞 σ) := by
    intro g hg0 hginv σ hσ
    let Ψ : (Σ 𝔞 : ↥𝒜, {I : Ideal (𝓞 F) // I ≠ ⊥ ∧ RayEquiv 𝔪 I 𝔞.1}) → Ideal (𝓞 F) :=
      fun p ↦ p.2.1
    have hΨ : Function.Injective Ψ := by
      rintro ⟨𝔞, I, hI0, hI⟩ ⟨𝔞', I', hI0', hI'⟩ h
      change I = I' at h
      subst h
      have hcopI : I ⊔ 𝔪 = ⊤ := hI.sup_eq_top (h𝒜 𝔞.1 𝔞.2).2
      have h1 : 𝔞.1 = 𝔞'.1 := (h𝒜uniq I hI0 hcopI).unique ⟨𝔞.2, hI⟩ ⟨𝔞'.2, hI'⟩
      have h2 : 𝔞 = 𝔞' := Subtype.ext h1
      subst h2
      rfl
    have hoff : ∀ I : Ideal (𝓞 F), I ∉ Set.range Ψ →
        ((g I : ℂ) * if 𝔮 ∣ I then 1 - (q : ℂ) else 1) * (Ideal.absNorm I : ℂ) ^ (-σ) = 0 := by
      intro I hI
      have hgI : g I = 0 := by
        by_contra hne
        have hI0 : I ≠ ⊥ := fun h ↦ hne (hg0 I (Or.inl h))
        have hIc : I ⊔ 𝔪 = ⊤ := by
          by_contra h
          exact hne (hg0 I (Or.inr h))
        obtain ⟨𝔞, ⟨h𝔞, hI𝔞⟩, -⟩ := h𝒜uniq I hI0 hIc
        exact hI ⟨⟨⟨𝔞, h𝔞⟩, ⟨I, hI0, hI𝔞⟩⟩, rfl⟩
      simp [hgI]
    refine (hΨ.hasSum_iff hoff).1 ?_
    refine hasSum_sigma_of_fintype fun 𝔞 ↦ ?_
    have h1 := (hD2 𝔞 σ hσ).mul_left (g 𝔞.1 : ℂ)
    convert h1 using 1
    funext I
    change ((g I.1 : ℂ) * if 𝔮 ∣ I.1 then 1 - (q : ℂ) else 1) * (Ideal.absNorm I.1 : ℂ) ^ (-σ) = _
    rw [hgray g hginv I.1 𝔞.1 I.2.2]
    ring
  -- uniqueness of the continuation
  have huniq : ∀ g : Ideal (𝓞 F) → ℤ, (∀ I : Ideal (𝓞 F), (I = ⊥ ∨ I ⊔ 𝔪 ≠ ⊤) → g I = 0) →
      (∀ (α : 𝓞 F) (I : Ideal (𝓞 F)), PosOne 𝔪 α → g (Ideal.span {α} * I) = g I) →
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f {1}ᶜ →
      (∀ s : ℂ, 1 < s.re → HasSum (fun I : Ideal (𝓞 F) ↦
        ((g I : ℂ) * if 𝔮 ∣ I then 1 - (q : ℂ) else 1) * (Ideal.absNorm I : ℂ) ^ (-s)) (f s)) →
      ∀ k : ℂ, k ≠ 1 → f k = ∑ 𝔞 : ↥𝒜, (g 𝔞.1 : ℂ) * D 𝔞 k := by
    intro g hg0 hginv f hf hsum k hk
    have hG : DifferentiableOn ℂ (fun s ↦ ∑ 𝔞 : ↥𝒜, (g 𝔞.1 : ℂ) * D 𝔞 s) {1}ᶜ :=
      (Differentiable.fun_sum fun 𝔞 _ ↦ (hD1 𝔞).const_mul _).differentiableOn
    have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank
        (by simp [Complex.rank_real_complex]) 1).isPreconnected
    have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
    have hopen : IsOpen {s : ℂ | 1 < s.re} :=
      isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re
    have hev : f =ᶠ[nhds (2 : ℂ)] fun s ↦ ∑ 𝔞 : ↥𝒜, (g 𝔞.1 : ℂ) * D 𝔞 s := by
      filter_upwards [hopen.mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by simp)] with s hs
      exact (hsum s hs).unique (key g hg0 hginv s hs)
    exact (hf.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
      (hG.analyticOnNhd isOpen_compl_singleton) hconn h2 hev (by simpa using hk)
  obtain ⟨f₀, hf₀, hs₀, rfl⟩ := hz₀
  obtain ⟨fₑ, hfₑ, hsₑ, rfl⟩ := hzₑ
  have hg₀0 : ∀ I : Ideal (𝓞 F), (I = ⊥ ∨ I ⊔ 𝔪 ≠ ⊤) → g₀ I = 0 := fun I h ↦ (hsupp I h).1
  have hgₑ0 : ∀ I : Ideal (𝓞 F), (I = ⊥ ∨ I ⊔ 𝔪 ≠ ⊤) → gₑ I = 0 := fun I h ↦ (hsupp I h).2
  have hg₀inv : ∀ (α : 𝓞 F) (I : Ideal (𝓞 F)), PosOne 𝔪 α → g₀ (Ideal.span {α} * I) = g₀ I :=
    fun α I h ↦ (hinv α I h).1
  have hgₑinv : ∀ (α : 𝓞 F) (I : Ideal (𝓞 F)), PosOne 𝔪 α → gₑ (Ideal.span {α} * I) = gₑ I :=
    fun α I h ↦ (hinv α I h).2
  have h0 := huniq g₀ hg₀0 hg₀inv f₀ hf₀ hs₀ 0 (by norm_num)
  have he := huniq gₑ hgₑ0 hgₑinv fₑ hfₑ hsₑ (-(e : ℂ)) (by
    intro h
    have h1 := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re, Complex.one_re] at h1
    have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    linarith)
  set M : ℕ := (Fintype.card (InfinitePlace F) * e + 3) * Fintype.card (InfinitePlace F) with hM
  let A : AddSubgroup ℂ := AddSubgroup.zmultiples ((ℓ : ℂ) ^ n)
  have hmem : ∀ 𝔞 : ↥𝒜,
      (q : ℂ) ^ M * ((g₀ 𝔞.1 : ℂ) * D 𝔞 0 - (gₑ 𝔞.1 : ℂ) * D 𝔞 (-(e : ℂ))) ∈ A := by
    intro 𝔞
    refine hD3 𝔞 A e _ _ fun I _ hI ↦ ?_
    obtain ⟨k, hk⟩ := hcong I
    rw [hgray g₀ hg₀inv I 𝔞.1 hI, hgray gₑ hgₑinv I 𝔞.1 hI] at hk
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
    have h1 : ((g₀ 𝔞.1 : ℤ) : ℂ) - ((gₑ 𝔞.1 : ℤ) : ℂ) * ((Ideal.absNorm I : ℕ) : ℂ) ^ e =
        (((ℓ : ℤ) ^ n * k : ℤ) : ℂ) := by
      rw [← hk]
      push_cast
      ring
    rw [h1, zsmul_eq_mul]
    push_cast
    ring
  have htot : (q : ℂ) ^ M * (f₀ 0 - fₑ (-(e : ℂ))) ∈ A := by
    rw [h0, he, ← sum_sub_distrib, mul_sum]
    exact A.sum_mem fun 𝔞 _ ↦ hmem 𝔞
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.1 htot
  refine ⟨a, q ^ M, fun hdvd ↦ ?_, ?_⟩
  · exact hqℓ ((Nat.prime_dvd_prime_iff_eq hℓ hqp).1 (hℓ.dvd_of_dvd_pow hdvd)).symm
  · push_cast
    rw [← ha, zsmul_eq_mul]
    ring

end New.OddPart.Shintani
