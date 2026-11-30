import New.Congruences.BrumerStark.AnalyticClassNumberMinus
import Lib.ClassField.Global.RayClassGroup
import Lib.ClassField.Global.CMSplittingCharacters
import New.Reduction.Zeros.HeckeThetaFold
import Mathlib.GroupTheory.Sylow

/-!
# CM relative class number, odd-`ℓ` minus class group splitting, and odd L-value reflection

Part 2 of Node `H5` (`erh/designs/brumer-stark-dependency-map-erh-11.md`, Washington Thm. 4.10,
Prop. 4.11 & Thm. 4.17; Dasgupta–Kakde §5).

Building on `New.Congruences.BrumerStark.AnalyticClassNumberMinus` (Part 1), this file proves:

1. **Exact CM class-number divisibility (Washington Thm. 4.10):**
   * `New.BrumerStark.normIdeleClassHom`: the canonical norm map
     `Cl(H) →* Cl(H⁺)` on idelic class groups `IdeleRayClassGroup _ ∅ ∅`.
   * `New.BrumerStark.normIdeleClassHom_surjective`: surjectivity of the norm map on class groups
     (from `New.Cohomology.exists_eq_principalIdele_mul_adeleNorm`).
   * `New.BrumerStark.classNumber_maximalRealSubfield_dvd`: `h_{H⁺} ∣ h_H` for every CM field `H`.
   * `New.BrumerStark.relativeClassNumber`: `h⁻(H) := h_H / h_{H⁺}` with
     `New.BrumerStark.card_normIdeleClassHom_ker : Nat.card (normIdeleClassHom H).ker = h⁻(H)`.

2. **Odd-prime `ℓ`-part CM minus class group splitting (Washington Prop. 4.11):**
   * `New.BrumerStark.classGroupMinusPPart`: the `ℓ`-primary minus subgroup
     `Cl(H)[ℓ^∞]⁻ = {x ∈ Cl(H)[ℓ^∞] | c(x) = x⁻¹}`.
   * `New.BrumerStark.pPrimarySubgroup_split_equiv`: for any odd prime `ℓ ≠ 2`,
     `Cl(H)[ℓ^∞] ≃* Cl(H⁺)[ℓ^∞] × Cl(H)[ℓ^∞]⁻`.
   * `New.BrumerStark.card_classGroupMinusPPart`:
     `Nat.card (classGroupMinusPPart H ℓ) = ℓ ^ (relativeClassNumber H).factorization ℓ`.
   * `New.BrumerStark.factorization_odd_L_zero_prod_eq_classGroupMinusPPart`:
     combining Part 1 (`odd_L_zero_prod_eq_relativeClassNumber`) with `hasseUnitIndex H ∣ 2`, for
     every odd prime `ℓ ≠ 2`, the `ℓ`-part of `w_H * L0` equals `Nat.card (classGroupMinusPPart H ℓ)`.

3. **Unconditional odd-character `s = 0 ↔ 1` L-value reflection:**
   * `New.BrumerStark.norm_entireRayHeckeL_zero_eq_of_totallyOdd`:
     for every primitive non-principal real-valued totally odd narrow ray-class character `η` over
     a totally real field `k`, `‖L(0, η)‖ = (√(|d_k| Nm(m)) / π^[k:ℚ]) * ‖L(1, η)‖`.
   * `New.BrumerStark.norm_entireRayHeckeL_zero_eq_relativeClassNumber_of_quadraticCM`:
     specialisation to a quadratic CM extension `H / H⁺` yielding
     `‖L(0, η)‖ = 2 ^ [H⁺ : ℚ] * h⁻(H) / (Q_H * w_H)`.
-/

noncomputable section

open NumberField IsCMField IsTotallyReal FiniteAdeleRing Units Subgroup QuotientGroup
open scoped NumberField

namespace New.BrumerStark

/-! ## Section 1: Canonical CM class-group homomorphisms -/

section ClassGroupMaps

variable (H : Type) [Field H] [NumberField H] [IsCMField H]

private lemma star_mem_idelesUnitOff_empty {a : (𝔸f H)ˣ}
    (ha : a ∈ idelesUnitOff (K := H) ∅) :
    star a ∈ idelesUnitOff (K := H) ∅ := by
  rw [idelesUnitOff_empty] at ha ⊢
  rw [Submonoid.mem_units_iff] at ha ⊢
  refine ⟨star_mem_Ô ha.1, ?_⟩
  simpa using star_mem_Ô ha.2

omit [IsCMField H] in
private lemma adeleNorm_mem_idelesUnitOff_empty {a : (𝔸f H)ˣ}
    (ha : a ∈ idelesUnitOff (K := H) ∅) :
    a.map (adeleNorm (maximalRealSubfield H) H) ∈
      idelesUnitOff (K := maximalRealSubfield H) ∅ := by
  rw [idelesUnitOff_empty] at ha ⊢
  rw [Submonoid.mem_units_iff] at ha ⊢
  refine ⟨adeleNorm_mem_Ô ha.1, ?_⟩
  simpa using adeleNorm_mem_Ô ha.2

omit [IsCMField H] in
private lemma finAdeleIncl_mem_idelesUnitOff_empty {b : (𝔸f (maximalRealSubfield H))ˣ}
    (hb : b ∈ idelesUnitOff (K := maximalRealSubfield H) ∅) :
    b.map (finAdeleIncl (maximalRealSubfield H) H).toMonoidHom ∈
      idelesUnitOff (K := H) ∅ := by
  rw [idelesUnitOff_empty] at hb ⊢
  rw [Submonoid.mem_units_iff] at hb ⊢
  refine ⟨(adeleMap_mem_Ô (f := algebraMap (maximalRealSubfield H) H)).2 hb.1, ?_⟩
  simpa using (adeleMap_mem_Ô (f := algebraMap (maximalRealSubfield H) H)).2 hb.2

private lemma star_principalIdele (x : Hˣ) :
    star (principalIdele x) = principalIdele (star x) := by
  ext1
  change star ((x : H) : 𝔸f H) = ((star x : Hˣ) : H)
  simp

private lemma map_finAdeleIncl_principalIdele (x : (maximalRealSubfield H)ˣ) :
    (principalIdele x).map (finAdeleIncl (maximalRealSubfield H) H).toMonoidHom =
      principalIdele (x.map (maximalRealSubfield H).subtype) := by
  have h := Cohomology.map_finAdeleIncl_principalIdele_mul_adeleNorm (L := H) x 1
  simp at h
  exact h

/-- Complex conjugation on finite ideles `(𝔸f H)ˣ`. -/
def starIdeleHom : (𝔸f H)ˣ →* (𝔸f H)ˣ where
  toFun := star
  map_one' := star_one _
  map_mul' a b := by rw [star_mul, mul_comm]

/-- Complex conjugation induced on the idelic class group `IdeleRayClassGroup H ∅ ∅`. -/
def starIdeleClassHom : IdeleRayClassGroup H ∅ ∅ →* IdeleRayClassGroup H ∅ ∅ :=
  QuotientGroup.map (principalIdele.range ⊔ rayIdeleSubgroup H ∅ ∅)
    (principalIdele.range ⊔ rayIdeleSubgroup H ∅ ∅) (starIdeleHom H) (by
      refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact Subgroup.mem_sup_left ⟨star x, (star_principalIdele H x).symm⟩
      · intro a ha
        rw [rayIdeleSubgroup_empty_right] at ha
        exact Subgroup.mem_sup_right
          (by rw [rayIdeleSubgroup_empty_right]; exact star_mem_idelesUnitOff_empty H ha))

@[simp]
lemma starIdeleClassHom_mk (a : (𝔸f H)ˣ) :
    starIdeleClassHom H (QuotientGroup.mk a) = QuotientGroup.mk (star a) := rfl

lemma starIdeleClassHom_involutive (x : IdeleRayClassGroup H ∅ ∅) :
    starIdeleClassHom H (starIdeleClassHom H x) = x := by
  induction x using QuotientGroup.induction_on with
  | H a => simp [starIdeleClassHom_mk]

/-- Complex conjugation as a group automorphism of `IdeleRayClassGroup H ∅ ∅`. -/
def starIdeleClassEquiv : IdeleRayClassGroup H ∅ ∅ ≃* IdeleRayClassGroup H ∅ ∅ where
  toFun := starIdeleClassHom H
  invFun := starIdeleClassHom H
  left_inv := starIdeleClassHom_involutive H
  right_inv := starIdeleClassHom_involutive H
  map_mul' := map_mul (starIdeleClassHom H)

/-- The canonical norm homomorphism `Cl(H) →* Cl(H⁺)` on idelic class groups. -/
def normIdeleClassHom :
    IdeleRayClassGroup H ∅ ∅ →* IdeleRayClassGroup (maximalRealSubfield H) ∅ ∅ :=
  QuotientGroup.map (principalIdele.range ⊔ rayIdeleSubgroup H ∅ ∅)
    (principalIdele.range ⊔ rayIdeleSubgroup (maximalRealSubfield H) ∅ ∅)
    (Units.map (adeleNorm (maximalRealSubfield H) H)) (by
      refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact Subgroup.mem_sup_left ⟨x.map (Algebra.norm (maximalRealSubfield H)),
          (map_adeleNorm_principalIdele x).symm⟩
      · intro a ha
        rw [rayIdeleSubgroup_empty_right] at ha
        exact Subgroup.mem_sup_right (by
          rw [rayIdeleSubgroup_empty_right]
          exact adeleNorm_mem_idelesUnitOff_empty H ha))

omit [IsCMField H] in
@[simp]
lemma normIdeleClassHom_mk (a : (𝔸f H)ˣ) :
    normIdeleClassHom H (QuotientGroup.mk a) =
      QuotientGroup.mk (a.map (adeleNorm (maximalRealSubfield H) H)) := rfl

/-- The canonical base-change homomorphism `Cl(H⁺) →* Cl(H)` on idelic class groups. -/
def liftIdeleClassHom :
    IdeleRayClassGroup (maximalRealSubfield H) ∅ ∅ →* IdeleRayClassGroup H ∅ ∅ :=
  QuotientGroup.map (principalIdele.range ⊔ rayIdeleSubgroup (maximalRealSubfield H) ∅ ∅)
    (principalIdele.range ⊔ rayIdeleSubgroup H ∅ ∅)
    (Units.map (finAdeleIncl (maximalRealSubfield H) H).toMonoidHom) (by
      refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact Subgroup.mem_sup_left ⟨x.map (maximalRealSubfield H).subtype,
          (map_finAdeleIncl_principalIdele H x).symm⟩
      · intro b hb
        rw [rayIdeleSubgroup_empty_right] at hb
        exact Subgroup.mem_sup_right (by
          rw [rayIdeleSubgroup_empty_right]
          exact finAdeleIncl_mem_idelesUnitOff_empty H hb))

@[simp]
lemma liftIdeleClassHom_mk (b : (𝔸f (maximalRealSubfield H))ˣ) :
    liftIdeleClassHom H (QuotientGroup.mk b) =
      QuotientGroup.mk (b.map (finAdeleIncl (maximalRealSubfield H) H).toMonoidHom) := rfl

/-- Surjectivity of `normIdeleClassHom : Cl(H) →* Cl(H⁺)` for every CM field `H`. -/
theorem normIdeleClassHom_surjective : Function.Surjective (normIdeleClassHom H) := by
  let : CMType H := {}
  intro y
  induction y using QuotientGroup.induction_on with
  | H b =>
    obtain ⟨x, a, hxa⟩ := Cohomology.exists_eq_principalIdele_mul_adeleNorm (L := H) b
    refine ⟨QuotientGroup.mk a, ?_⟩
    rw [normIdeleClassHom_mk, hxa, QuotientGroup.mk_mul]
    have hx : (QuotientGroup.mk (principalIdele x) :
        IdeleRayClassGroup (maximalRealSubfield H) ∅ ∅) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ⟨x, rfl⟩)
    rw [hx, one_mul]

/-- `lift (norm x) = x * star x` on `IdeleRayClassGroup H ∅ ∅`. -/
lemma liftIdeleClassHom_normIdeleClassHom (x : IdeleRayClassGroup H ∅ ∅) :
    liftIdeleClassHom H (normIdeleClassHom H x) = x * starIdeleClassEquiv H x := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    rw [normIdeleClassHom_mk, liftIdeleClassHom_mk]
    change QuotientGroup.mk _ = QuotientGroup.mk a * QuotientGroup.mk (star a)
    rw [← QuotientGroup.mk_mul]
    congr 1
    ext1
    exact Cohomology.finAdeleIncl_adeleNorm_eq_mul_star (L := H) a.val

/-- `norm (lift y) = y ^ 2` on `IdeleRayClassGroup H⁺ ∅ ∅`. -/
lemma normIdeleClassHom_liftIdeleClassHom (y : IdeleRayClassGroup (maximalRealSubfield H) ∅ ∅) :
    normIdeleClassHom H (liftIdeleClassHom H y) = y ^ 2 := by
  induction y using QuotientGroup.induction_on with
  | H b =>
    rw [liftIdeleClassHom_mk, normIdeleClassHom_mk, ← QuotientGroup.mk_pow]
    congr 1
    ext1
    change adeleNorm (maximalRealSubfield H) H (finAdeleIncl (maximalRealSubfield H) H b.val) =
      (b ^ 2).val
    rw [adeleNorm_finAdeleIncl, Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield H) H,
      Units.val_pow_eq_pow_val]

private lemma star_finAdeleIncl (b : 𝔸f (maximalRealSubfield H)) :
    star (finAdeleIncl (maximalRealSubfield H) H b) =
      finAdeleIncl (maximalRealSubfield H) H b := by
  have h_on_K (a : maximalRealSubfield H) :
      star (finAdeleIncl (maximalRealSubfield H) H (a : 𝔸f (maximalRealSubfield H))) =
        finAdeleIncl (maximalRealSubfield H) H (a : 𝔸f (maximalRealSubfield H)) := by
    have hstar : star (a : H) = (a : H) := New.mem_maximalRealSubfield_iff_star_eq.1 a.2
    simpa [Subfield.algebraMap_ofSubfield] using
      congrArg (algebraMap H (𝔸f H)) hstar
  exact denseRange_algebraMap_finAdele.eq
    (f := fun y ↦ star (finAdeleIncl (maximalRealSubfield H) H y))
    (g := fun y ↦ finAdeleIncl (maximalRealSubfield H) H y) h_on_K (x := b)

/-- Complex conjugation fixes the image of `Cl(H⁺) →* Cl(H)`. -/
lemma starIdeleClassEquiv_liftIdeleClassHom (y : IdeleRayClassGroup (maximalRealSubfield H) ∅ ∅) :
    starIdeleClassEquiv H (liftIdeleClassHom H y) = liftIdeleClassHom H y := by
  induction y using QuotientGroup.induction_on with
  | H b =>
    rw [liftIdeleClassHom_mk]
    change QuotientGroup.mk (star (b.map (finAdeleIncl (maximalRealSubfield H) H).toMonoidHom)) =
      QuotientGroup.mk (b.map (finAdeleIncl (maximalRealSubfield H) H).toMonoidHom)
    congr 1
    ext1
    exact star_finAdeleIncl H b.val

end ClassGroupMaps

/-! ## Section 2: Exact CM relative class number `h⁻(H)` (Washington Thm. 4.10) -/

section RelativeClassNumber

variable (H : Type) [Field H] [NumberField H] [IsCMField H]

/-- The CM relative class number `h⁻(H) := h_H / h_{H⁺}`. -/
def relativeClassNumber : ℕ :=
  NumberField.classNumber H / NumberField.classNumber (maximalRealSubfield H)

private lemma natCard_ideleRayClassGroup_empty (K : Type) [Field K] [NumberField K] :
    Nat.card (IdeleRayClassGroup K ∅ ∅) = NumberField.classNumber K := by
  rw [Nat.card_congr (ideleRayClassGroupEmptyEmptyEquivClassGroup (K := K)).toEquiv]
  exact Nat.card_eq_fintype_card

/-- Exact cardinality product: `h_H = h_{H⁺} * #(ker (norm : Cl(H) → Cl(H⁺)))`. -/
lemma classNumber_eq_mul_card_normIdeleClassHom_ker :
    NumberField.classNumber H =
      NumberField.classNumber (maximalRealSubfield H) * Nat.card (normIdeleClassHom H).ker := by
  have : Finite (IdeleRayClassGroup H ∅ ∅) := finite_ideleRayClassGroup Set.finite_empty
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (normIdeleClassHom H).ker
  have hquot :
      Nat.card (IdeleRayClassGroup H ∅ ∅ ⧸ (normIdeleClassHom H).ker) =
        Nat.card (IdeleRayClassGroup (maximalRealSubfield H) ∅ ∅) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
      (normIdeleClassHom H) (normIdeleClassHom_surjective H)).toEquiv
  rw [natCard_ideleRayClassGroup_empty H, hquot,
    natCard_ideleRayClassGroup_empty (maximalRealSubfield H)] at hlag
  exact hlag

/-- **Washington Theorem 4.10:** For every CM field `H`, the class number of its maximal real
subfield `H⁺` divides the class number of `H`. -/
theorem classNumber_maximalRealSubfield_dvd :
    NumberField.classNumber (maximalRealSubfield H) ∣ NumberField.classNumber H :=
  ⟨Nat.card (normIdeleClassHom H).ker, classNumber_eq_mul_card_normIdeleClassHom_ker H⟩

/-- The cardinality of the norm kernel `ker (Cl(H) → Cl(H⁺))` equals `h⁻(H)`. -/
theorem card_normIdeleClassHom_ker :
    Nat.card (normIdeleClassHom H).ker = relativeClassNumber H := by
  have hpos : 0 < NumberField.classNumber (maximalRealSubfield H) :=
    NumberField.classNumber_pos (maximalRealSubfield H)
  unfold relativeClassNumber
  rw [classNumber_eq_mul_card_normIdeleClassHom_ker H, Nat.mul_div_cancel_left _ hpos]

/-- `h_H = h_{H⁺} * h⁻(H)`. -/
theorem classNumber_eq_mul_relativeClassNumber :
    NumberField.classNumber H =
      NumberField.classNumber (maximalRealSubfield H) * relativeClassNumber H := by
  rw [← card_normIdeleClassHom_ker H]
  exact classNumber_eq_mul_card_normIdeleClassHom_ker H

/-- Positivity of the relative class number `h⁻(H) > 0`. -/
theorem relativeClassNumber_pos : 0 < relativeClassNumber H := by
  rw [← card_normIdeleClassHom_ker H]
  have : Finite (IdeleRayClassGroup H ∅ ∅) := finite_ideleRayClassGroup Set.finite_empty
  exact Nat.card_pos

end RelativeClassNumber

/-! ## Section 3: Odd-prime `ℓ`-part CM minus class group splitting -/

section OddPrimeSplitting

/-- The `ℓ`-primary torsion subgroup of a commutative group `G`: elements killed by a power of
`ℓ`. -/
def pPrimarySubgroup (G : Type*) [CommGroup G] (ℓ : ℕ) : Subgroup G where
  carrier := {x : G | ∃ k : ℕ, x ^ (ℓ ^ k) = 1}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨k, hk⟩ ⟨m, hm⟩
    refine ⟨k + m, ?_⟩
    rw [mul_pow, pow_add, pow_mul, hk, one_pow, one_mul, mul_comm (ℓ ^ k), pow_mul, hm, one_pow]
  inv_mem' := by
    rintro a ⟨k, hk⟩
    exact ⟨k, by rw [inv_pow, hk, inv_one]⟩

@[simp]
lemma mem_pPrimarySubgroup {G : Type*} [CommGroup G] {ℓ : ℕ} {x : G} :
    x ∈ pPrimarySubgroup G ℓ ↔ ∃ k : ℕ, x ^ (ℓ ^ k) = 1 := Iff.rfl

/-- In a finite commutative group `G`, the `ℓ`-primary subgroup has cardinality
`ℓ ^ (Nat.card G).factorization ℓ`. -/
lemma card_pPrimarySubgroup {G : Type*} [CommGroup G] [Finite G] (ℓ : ℕ) [Fact ℓ.Prime] :
    Nat.card (pPrimarySubgroup G ℓ) = ℓ ^ (Nat.card G).factorization ℓ := by
  have hℓ : ℓ.Prime := Fact.out
  obtain ⟨P, hP_card⟩ :=
    Sylow.exists_subgroup_card_pow_prime ℓ (Nat.ordProj_dvd (Nat.card G) ℓ)
  have hP_le : P ≤ pPrimarySubgroup G ℓ := by
    intro x hx
    refine ⟨(Nat.card G).factorization ℓ, ?_⟩
    let : Fintype P := Fintype.ofFinite P
    have hpow : (⟨x, hx⟩ : P) ^ Nat.card P = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    rw [hP_card] at hpow
    exact congrArg Subtype.val hpow
  have hpg : IsPGroup ℓ (pPrimarySubgroup G ℓ) := by
    rintro ⟨x, k, hk⟩
    exact ⟨k, Subtype.ext hk⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hpg
  have hge : (Nat.card G).factorization ℓ ≤ m := by
    have hdvd : ℓ ^ (Nat.card G).factorization ℓ ∣ ℓ ^ m := by
      rw [← hP_card, ← hm]
      exact Subgroup.card_dvd_of_le hP_le
    exact (Nat.pow_dvd_pow_iff_le_right hℓ.one_lt).1 hdvd
  have hle : m ≤ (Nat.card G).factorization ℓ := by
    have hdvd : ℓ ^ m ∣ Nat.card G := by
      rw [← hm]
      exact Subgroup.card_subgroup_dvd_card (pPrimarySubgroup G ℓ)
    exact (hℓ.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 hdvd
  rw [hm, le_antisymm hle hge]

/-- An odd-prime `ℓ`-primary element whose square is `1` must be `1`. -/
private lemma eq_one_of_sq_eq_one_of_mem_pPrimary {G : Type*} [CommGroup G] {ℓ : ℕ}
    [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) {x : G} (hx : x ∈ pPrimarySubgroup G ℓ) (hsq : x ^ 2 = 1) :
    x = 1 := by
  obtain ⟨k, hk⟩ := hx
  have hcop : Nat.Coprime 2 (ℓ ^ k) :=
    ((Nat.prime_two.coprime_iff_not_dvd).2 fun hdvd ↦
      hℓ (((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).1 hdvd).symm)).pow_right k
  have hdvd : orderOf x ∣ Nat.gcd 2 (ℓ ^ k) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hsq) (orderOf_dvd_of_pow_eq_one hk)
  rw [hcop.gcd_eq_one] at hdvd
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_one hdvd)

/-- Every element of an odd-prime `ℓ`-primary subgroup has a canonical square root. -/
private lemma exists_unique_sq_eq_of_mem_pPrimary {G : Type*} [CommGroup G] {ℓ : ℕ}
    [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) {x : G} (hx : x ∈ pPrimarySubgroup G ℓ) :
    ∃! y : pPrimarySubgroup G ℓ, y ^ 2 = ⟨x, hx⟩ := by
  obtain ⟨k, hk⟩ := hx
  have hcop : Nat.Coprime 2 (ℓ ^ k) :=
    ((Nat.prime_two.coprime_iff_not_dvd).2 fun hdvd ↦
      hℓ (((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).1 hdvd).symm)).pow_right k
  -- Write `1 = 2 * a + ℓ ^ k * b` in `ℤ` so `(x ^ a) ^ 2 = x`.
  let a : ℤ := Nat.gcdA 2 (ℓ ^ k)
  let b : ℤ := Nat.gcdB 2 (ℓ ^ k)
  have hbez : (1 : ℤ) = 2 * a + (ℓ ^ k : ℤ) * b := by
    have h := Nat.gcd_eq_gcd_ab 2 (ℓ ^ k)
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  have hy_mem : x ^ a ∈ pPrimarySubgroup G ℓ := by
    refine ⟨k, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk, one_zpow]
  have hxa_sq : (x ^ a) ^ 2 = x := by
    have h2a : (2 : ℤ) * a = 1 - ((ℓ ^ k : ℕ) : ℤ) * b := by
      push_cast
      linarith
    calc (x ^ a) ^ 2 = x ^ ((2 : ℤ) * a) := by rw [← zpow_natCast, ← zpow_mul, mul_comm]; rfl
      _ = x ^ (1 - ((ℓ ^ k : ℕ) : ℤ) * b) := by rw [h2a]
      _ = x ^ (1 : ℤ) * (x ^ (((ℓ ^ k : ℕ) : ℤ) * b))⁻¹ := by rw [zpow_sub]
      _ = x * ((x ^ (ℓ ^ k)) ^ b)⁻¹ := by rw [zpow_one, zpow_mul, zpow_natCast]
      _ = x := by rw [hk, one_zpow, inv_one, mul_one]
  refine ⟨⟨x ^ a, hy_mem⟩, Subtype.ext hxa_sq, ?_⟩
  rintro ⟨z, hz⟩ hz_sq
  apply Subtype.ext
  have hdiv : (z * (x ^ a)⁻¹) ^ 2 = 1 := by
    have hz2 : z ^ 2 = x := congrArg Subtype.val hz_sq
    rw [mul_pow, inv_pow, hz2, hxa_sq, mul_inv_cancel]
  have h1 := eq_one_of_sq_eq_one_of_mem_pPrimary hℓ
    ((pPrimarySubgroup G ℓ).mul_mem hz ((pPrimarySubgroup G ℓ).inv_mem hy_mem)) hdiv
  exact mul_inv_eq_one.1 h1

variable (H : Type) [Field H] [NumberField H] [IsCMField H]

/-- The `ℓ`-primary minus subgroup of the class group of a CM field `H`:
`Cl(H)[ℓ^∞]⁻ = {x ∈ Cl(H)[ℓ^∞] | star x = x⁻¹}`. -/
def classGroupMinusPPart (ℓ : ℕ) : Subgroup (IdeleRayClassGroup H ∅ ∅) where
  carrier := {x | x ∈ pPrimarySubgroup (IdeleRayClassGroup H ∅ ∅) ℓ ∧
    starIdeleClassEquiv H x = x⁻¹}
  one_mem' := ⟨(pPrimarySubgroup _ ℓ).one_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨(pPrimarySubgroup _ ℓ).mul_mem ha1 hb1, ?_⟩
    rw [map_mul, ha2, hb2, mul_inv_rev, mul_comm]
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    exact ⟨(pPrimarySubgroup _ ℓ).inv_mem ha1, by rw [map_inv, ha2]⟩

@[simp]
lemma mem_classGroupMinusPPart {ℓ : ℕ} {x : IdeleRayClassGroup H ∅ ∅} :
    x ∈ classGroupMinusPPart H ℓ ↔
      x ∈ pPrimarySubgroup (IdeleRayClassGroup H ∅ ∅) ℓ ∧ starIdeleClassEquiv H x = x⁻¹ :=
  Iff.rfl

/-- For every odd prime `ℓ ≠ 2`, the `ℓ`-primary minus subgroup `Cl(H)[ℓ^∞]⁻` coincides with the
`ℓ`-primary part of the norm kernel `ker (norm : Cl(H) → Cl(H⁺))`. -/
theorem classGroupMinusPPart_eq_normKer_inf_pPrimary (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    classGroupMinusPPart H ℓ =
      (normIdeleClassHom H).ker ⊓ pPrimarySubgroup (IdeleRayClassGroup H ∅ ∅) ℓ := by
  ext x
  simp only [mem_classGroupMinusPPart, Subgroup.mem_inf, MonoidHom.mem_ker]
  constructor
  · rintro ⟨hx_p, hx_star⟩
    refine ⟨?_, hx_p⟩
    have hlift : liftIdeleClassHom H (normIdeleClassHom H x) = 1 := by
      rw [liftIdeleClassHom_normIdeleClassHom, hx_star, mul_inv_cancel]
    have hsq : (normIdeleClassHom H x) ^ 2 = 1 := by
      rw [← normIdeleClassHom_liftIdeleClassHom, hlift, map_one]
    have hnorm_p : normIdeleClassHom H x ∈
        pPrimarySubgroup (IdeleRayClassGroup (maximalRealSubfield H) ∅ ∅) ℓ := by
      obtain ⟨k, hk⟩ := hx_p
      exact ⟨k, by rw [← map_pow, hk, map_one]⟩
    exact eq_one_of_sq_eq_one_of_mem_pPrimary hℓ hnorm_p hsq
  · rintro ⟨hnorm, hx_p⟩
    refine ⟨hx_p, ?_⟩
    have hmul : x * starIdeleClassEquiv H x = 1 := by
      rw [← liftIdeleClassHom_normIdeleClassHom, hnorm, map_one]
    exact eq_inv_of_mul_eq_one_right hmul

/-- **Washington Proposition 4.11 (odd-`ℓ` CM class-group splitting):**
For every CM field `H` and odd prime `ℓ ≠ 2`, the `ℓ`-primary class group splits canonically as
`Cl(H)[ℓ^∞] ≃* Cl(H⁺)[ℓ^∞] × Cl(H)[ℓ^∞]⁻`. -/
def pPrimarySubgroup_split_equiv (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    pPrimarySubgroup (IdeleRayClassGroup (maximalRealSubfield H) ∅ ∅) ℓ ×
      classGroupMinusPPart H ℓ ≃*
      pPrimarySubgroup (IdeleRayClassGroup H ∅ ∅) ℓ := by
  let f : pPrimarySubgroup (IdeleRayClassGroup (maximalRealSubfield H) ∅ ∅) ℓ ×
      classGroupMinusPPart H ℓ →*
      pPrimarySubgroup (IdeleRayClassGroup H ∅ ∅) ℓ :=
    { toFun := fun p ↦
        ⟨liftIdeleClassHom H p.1.1 * p.2.1,
          (pPrimarySubgroup _ ℓ).mul_mem
            (by
              obtain ⟨k, hk⟩ := p.1.2
              exact ⟨k, by rw [← map_pow, hk, map_one]⟩)
            p.2.2.1⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun p q ↦ by
        apply Subtype.ext
        change liftIdeleClassHom H (p.1.1 * q.1.1) * (p.2.1 * q.2.1) =
          (liftIdeleClassHom H p.1.1 * p.2.1) * (liftIdeleClassHom H q.1.1 * q.2.1)
        rw [map_mul]
        ac_rfl }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · -- Injectivity: if `lift y * z = 1`, take norms to get `y^2 = 1`, hence `y = 1` and `z = 1`.
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ hfz
    have heq : liftIdeleClassHom H y * z = 1 := congrArg Subtype.val hfz
    have hz_ker : normIdeleClassHom H z = 1 := by
      have hz' := (classGroupMinusPPart_eq_normKer_inf_pPrimary H ℓ hℓ ▸ hz).1
      exact hz'
    have hy_sq : y ^ 2 = 1 := by
      have h := congrArg (normIdeleClassHom H) heq
      rw [map_mul, normIdeleClassHom_liftIdeleClassHom, hz_ker, mul_one, map_one] at h
      exact h
    have hy1 : y = 1 := eq_one_of_sq_eq_one_of_mem_pPrimary hℓ hy hy_sq
    have hz1 : z = 1 := by simpa [hy1] using heq
    exact Prod.ext (Subtype.ext hy1) (Subtype.ext hz1)
  · -- Surjectivity: given `x ∈ Cl(H)[ℓ^∞]`, let `y` be the unique square root of `norm x`,
    -- then `z := x * (lift y)⁻¹ ∈ Cl(H)[ℓ^∞]⁻` and `lift y * z = x`.
    rintro ⟨x, hx⟩
    have hnorm_p : normIdeleClassHom H x ∈
        pPrimarySubgroup (IdeleRayClassGroup (maximalRealSubfield H) ∅ ∅) ℓ := by
      obtain ⟨k, hk⟩ := hx
      exact ⟨k, by rw [← map_pow, hk, map_one]⟩
    obtain ⟨y, hy_sq, -⟩ := exists_unique_sq_eq_of_mem_pPrimary hℓ hnorm_p
    have hy_sq' : y.1 ^ 2 = normIdeleClassHom H x := congrArg Subtype.val hy_sq
    have hlift_p : liftIdeleClassHom H y.1 ∈ pPrimarySubgroup (IdeleRayClassGroup H ∅ ∅) ℓ := by
      obtain ⟨k, hk⟩ := y.2
      exact ⟨k, by rw [← map_pow, hk, map_one]⟩
    let z : IdeleRayClassGroup H ∅ ∅ := x * (liftIdeleClassHom H y.1)⁻¹
    have hz_p : z ∈ pPrimarySubgroup (IdeleRayClassGroup H ∅ ∅) ℓ :=
      (pPrimarySubgroup _ ℓ).mul_mem hx ((pPrimarySubgroup _ ℓ).inv_mem hlift_p)
    have hz_ker : normIdeleClassHom H z = 1 := by
      simp only [z, map_mul, map_inv, normIdeleClassHom_liftIdeleClassHom, hy_sq', mul_inv_cancel]
    have hz_minus : z ∈ classGroupMinusPPart H ℓ := by
      rw [classGroupMinusPPart_eq_normKer_inf_pPrimary H ℓ hℓ]
      exact ⟨hz_ker, hz_p⟩
    refine ⟨⟨y, ⟨z, hz_minus⟩⟩, Subtype.ext ?_⟩
    change liftIdeleClassHom H y.1 * (x * (liftIdeleClassHom H y.1)⁻¹) = x
    rw [mul_comm (liftIdeleClassHom H y.1), mul_assoc, inv_mul_cancel, mul_one]

/-- **Exact cardinality of the odd-`ℓ` CM minus class group:**
`Nat.card (Cl(H)[ℓ^∞]⁻) = ℓ ^ (relativeClassNumber H).factorization ℓ` for every odd prime `ℓ ≠ 2`. -/
theorem card_classGroupMinusPPart (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    Nat.card (classGroupMinusPPart H ℓ) = ℓ ^ (relativeClassNumber H).factorization ℓ := by
  have : Finite (IdeleRayClassGroup H ∅ ∅) := finite_ideleRayClassGroup Set.finite_empty
  have : Finite (IdeleRayClassGroup (maximalRealSubfield H) ∅ ∅) :=
    finite_ideleRayClassGroup Set.finite_empty
  have hprod :
      Nat.card (pPrimarySubgroup (IdeleRayClassGroup (maximalRealSubfield H) ∅ ∅) ℓ) *
          Nat.card (classGroupMinusPPart H ℓ) =
        Nat.card (pPrimarySubgroup (IdeleRayClassGroup H ∅ ∅) ℓ) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (pPrimarySubgroup_split_equiv H ℓ hℓ).toEquiv
  rw [card_pPrimarySubgroup ℓ, card_pPrimarySubgroup ℓ,
    natCard_ideleRayClassGroup_empty (maximalRealSubfield H),
    natCard_ideleRayClassGroup_empty H] at hprod
  have hfac :
      (NumberField.classNumber H).factorization ℓ =
        (NumberField.classNumber (maximalRealSubfield H)).factorization ℓ +
          (relativeClassNumber H).factorization ℓ := by
    rw [classNumber_eq_mul_relativeClassNumber H,
      Nat.factorization_mul (NumberField.classNumber_pos _).ne' (relativeClassNumber_pos H).ne',
      Finsupp.add_apply]
  rw [hfac, pow_add] at hprod
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : ℓ.Prime).pos _) hprod

/-- **Analytic class number formula in exact natural-number form:**
combining `odd_L_zero_prod_eq_relativeClassNumber` with `h_H = h_{H⁺} * h⁻(H)` gives
`(Q_H * w_H) * L0 = 2 ^ [H⁺ : ℚ] * h⁻(H)`. -/
theorem odd_L_zero_prod_mul_eq_nat (L1 L0 : ℝ)
    (hL1 : Filter.Tendsto (fun s : ℝ ↦
      (NumberField.dedekindZeta H (s : ℂ) /
        NumberField.dedekindZeta (maximalRealSubfield H) (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds L1))
    (hFE : L0 =
      (Real.sqrt (((NumberField.discr H).natAbs : ℝ) /
          ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ)) /
        Real.pi ^ Module.finrank ℚ (maximalRealSubfield H)) * L1) :
    ((hasseUnitIndex H * NumberField.Units.torsionOrder H : ℕ) : ℝ) * L0 =
      ((2 ^ Module.finrank ℚ (maximalRealSubfield H) * relativeClassNumber H : ℕ) : ℝ) := by
  have hres_re : Filter.Tendsto (fun s : ℝ ↦
      (NumberField.dedekindZeta H (s : ℂ) /
        NumberField.dedekindZeta (maximalRealSubfield H) (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1))
      (nhds (NumberField.dedekindZeta_residue H /
        NumberField.dedekindZeta_residue (maximalRealSubfield H))) := by
    have ht := tendsto_dedekindZeta_cm_div H
    rw [← dedekindZeta_residue_cm_div_eq H] at ht
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp ht
  have hL1_eq : L1 = NumberField.dedekindZeta_residue H /
      NumberField.dedekindZeta_residue (maximalRealSubfield H) :=
    tendsto_nhds_unique hL1 hres_re
  have hrel := odd_L_zero_prod_eq_relativeClassNumber H hL1_eq hFE
  have hQ_pos : (0 : ℝ) < (hasseUnitIndex H : ℝ) := Nat.cast_pos.2 (hasseUnitIndex_pos H)
  have hw_pos : (0 : ℝ) < (NumberField.Units.torsionOrder H : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (NumberField.Units.torsionOrder_ne_zero H))
  have hh_pos : (0 : ℝ) < (NumberField.classNumber (maximalRealSubfield H) : ℝ) :=
    Nat.cast_pos.2 (NumberField.classNumber_pos _)
  have hclass : (NumberField.classNumber H : ℝ) =
      (NumberField.classNumber (maximalRealSubfield H) : ℝ) * (relativeClassNumber H : ℝ) := by
    exact_mod_cast classNumber_eq_mul_relativeClassNumber H
  rw [hrel, hclass]
  push_cast
  field_simp [hQ_pos.ne', hw_pos.ne', hh_pos.ne']

/-- **Odd-`ℓ` valuation consequence of the analytic class number formula (DK §5):**
if `w_H * L0 = n` for a natural number `n` (with `L0` satisfying the CM analytic class number
formula), then for every odd prime `ℓ ≠ 2`, the `ℓ`-part of `n` equals the exact cardinality of
the `ℓ`-primary CM minus class group `Cl(H)[ℓ^∞]⁻`. -/
theorem pow_factorization_eq_card_classGroupMinusPPart (L1 L0 : ℝ) (n : ℕ)
    (hL1 : Filter.Tendsto (fun s : ℝ ↦
      (NumberField.dedekindZeta H (s : ℂ) /
        NumberField.dedekindZeta (maximalRealSubfield H) (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds L1))
    (hFE : L0 =
      (Real.sqrt (((NumberField.discr H).natAbs : ℝ) /
          ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ)) /
        Real.pi ^ Module.finrank ℚ (maximalRealSubfield H)) * L1)
    (hn : (NumberField.Units.torsionOrder H : ℝ) * L0 = (n : ℝ))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    ℓ ^ n.factorization ℓ = Nat.card (classGroupMinusPPart H ℓ) := by
  have hnat_real := odd_L_zero_prod_mul_eq_nat H L1 L0 hL1 hFE
  have hnat : hasseUnitIndex H * n =
      2 ^ Module.finrank ℚ (maximalRealSubfield H) * relativeClassNumber H := by
    have h1 : ((hasseUnitIndex H * n : ℕ) : ℝ) =
        ((2 ^ Module.finrank ℚ (maximalRealSubfield H) * relativeClassNumber H : ℕ) : ℝ) := by
      calc ((hasseUnitIndex H * n : ℕ) : ℝ)
          = (hasseUnitIndex H : ℝ) * ((NumberField.Units.torsionOrder H : ℝ) * L0) := by
            push_cast; rw [hn]
        _ = ((hasseUnitIndex H * NumberField.Units.torsionOrder H : ℕ) : ℝ) * L0 := by
            push_cast; ring
        _ = _ := hnat_real
    exact_mod_cast h1
  have hℓ_prime : ℓ.Prime := Fact.out
  have hn_ne : n ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hnat
    have hpos : 0 < 2 ^ Module.finrank ℚ (maximalRealSubfield H) * relativeClassNumber H :=
      Nat.mul_pos (pow_pos (by norm_num) _) (relativeClassNumber_pos H)
    omega
  have hQ_fac : (hasseUnitIndex H).factorization ℓ = 0 := by
    rcases hasseUnitIndex_eq_one_or_two H with hQ | hQ
    · simp [hQ]
    · rw [hQ]
      exact Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hℓ ((Nat.prime_dvd_prime_iff_eq hℓ_prime Nat.prime_two).1 hdvd)
  have h2_fac : (2 ^ Module.finrank ℚ (maximalRealSubfield H)).factorization ℓ = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, _root_.smul_eq_mul]
    have h2 : (2 : ℕ).factorization ℓ = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hℓ ((Nat.prime_dvd_prime_iff_eq hℓ_prime Nat.prime_two).1 hdvd)
    simp [h2]
  have hfac := congrArg (fun m : ℕ ↦ m.factorization ℓ) hnat
  rw [Nat.factorization_mul (hasseUnitIndex_pos H).ne' hn_ne,
    Nat.factorization_mul (pow_pos (by norm_num) _).ne' (relativeClassNumber_pos H).ne',
    Finsupp.add_apply, Finsupp.add_apply, hQ_fac, h2_fac, zero_add, zero_add] at hfac
  rw [hfac, card_classGroupMinusPPart H ℓ hℓ]

end OddPrimeSplitting

/-! ## Section 4: Unconditional odd-character `s = 0 ↔ 1` L-value reflection -/

section OddCharacterReflection

open scoped Classical

private lemma gammaR_one_eq_one : Complex.Gammaℝ 1 = 1 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [Complex.Gammaℝ_def, Complex.Gamma_one_half_eq,
    show -(1 : ℂ) / 2 = ((-((2 : ℝ)⁻¹) : ℝ) : ℂ) by push_cast; ring,
    show (1 : ℂ) / 2 = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hpi.le, ← Complex.ofReal_cpow hpi.le, ← Complex.ofReal_mul]
  norm_cast
  rw [← Real.rpow_add hpi, neg_add_cancel, Real.rpow_zero]

private lemma gammaR_two_eq_inv_pi : Complex.Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
  rw [Complex.Gammaℝ_def]
  have h2 : (2 : ℂ) / 2 = 1 := by norm_num
  have hneg : -(2 : ℂ) / 2 = -1 := by norm_num
  rw [h2, hneg, Complex.Gamma_one, mul_one, Complex.cpow_neg_one]

/-- **Unconditional `s = 0 ↔ 1` magnitude reflection for primitive real totally odd Hecke
L-functions** (directly from `New.completedFunctionalEq_of_totallyOdd`):
`‖L(0, η)‖ = (√(|d_k| * Nm(m)) / π ^ [k : ℚ]) * ‖L(1, η)‖`. -/
theorem norm_entireRayHeckeL_zero_eq_of_totallyOdd (k : Type) [Field k] [NumberField k]
    [IsTotallyReal k] (m : Ideal (𝓞 k)) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter k m) (hprim : η.IsPrimitive) (hnon : ¬ η.IsPrincipal)
    (hreal : ∀ I : Ideal (𝓞 k), (η I).im = 0)
    (hodd : New.realSignFinset hm η = Finset.univ) :
    ‖New.entireRayHeckeL k η 0‖ =
      (Real.sqrt (((NumberField.discr k).natAbs : ℝ) * (m.absNorm : ℝ)) /
        Real.pi ^ Module.finrank ℚ k) * ‖New.entireRayHeckeL k η 1‖ := by
  obtain ⟨c, hc_norm, hfe⟩ :=
    New.completedFunctionalEq_of_totallyOdd k m hm η hprim hnon hreal hodd
  set D : ℝ := ((|NumberField.discr k| : ℤ) : ℝ) * (m.absNorm : ℝ)
  have hD_natAbs : D = ((NumberField.discr k).natAbs : ℝ) * (m.absNorm : ℝ) := by
    have habs : (|NumberField.discr k| : ℤ) = ((NumberField.discr k).natAbs : ℤ) :=
      (Int.natCast_natAbs (NumberField.discr k)).symm
    dsimp only [D]
    rw [habs, Int.cast_natCast]
  have hD_pos : 0 < D := by
    have h1 : (1 : ℝ) ≤ ((|NumberField.discr k| : ℤ) : ℝ) := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)
    have h2 : (1 : ℝ) ≤ (m.absNorm : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hm)
    positivity
  have h0 := hfe 0 (by norm_num) (by norm_num)
  simp only [sub_zero, zero_div, zero_add, Complex.cpow_zero, one_mul,
    gammaR_one_eq_one, one_pow, gammaR_two_eq_inv_pi] at h0
  have hnorm := congrArg norm h0
  simp only [norm_mul, norm_pow, norm_inv, hc_norm, one_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le] at hnorm
  have hD_sqrt : ‖(D : ℂ) ^ ((1 : ℂ) / 2)‖ = Real.sqrt D := by
    rw [show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hD_pos.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hD_pos.le _), Real.sqrt_eq_rpow]
  rw [hD_sqrt] at hnorm
  rw [← hD_natAbs, ← hnorm, div_eq_mul_inv, inv_pow]

/-- **Quadratic CM analytic class number formula at `s = 0` for `entireRayHeckeL`:**
for a CM field `H` and a primitive real totally odd character `η` of `H⁺` of conductor `m` whose
L-function agrees with `ζ_H / ζ_{H⁺}` near `1` and satisfies `|d_H| = |d_{H⁺}|² * Nm(m)`,
`‖L(0, η)‖ = 2 ^ [H⁺ : ℚ] * h⁻(H) / (Q_H * w_H)`. -/
theorem norm_entireRayHeckeL_zero_eq_relativeClassNumber_of_quadraticCM
    (H : Type) [Field H] [NumberField H] [IsCMField H]
    (m : Ideal (𝓞 (maximalRealSubfield H))) (hm : m ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter (maximalRealSubfield H) m) (hprim : η.IsPrimitive)
    (hnon : ¬ η.IsPrincipal) (hreal : ∀ I : Ideal (𝓞 (maximalRealSubfield H)), (η I).im = 0)
    (hodd : New.realSignFinset hm η = Finset.univ)
    (hcond : ((NumberField.discr H).natAbs : ℝ) =
      ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ) ^ 2 * (m.absNorm : ℝ))
    (hL1 : Filter.Tendsto (fun s : ℝ ↦
      (NumberField.dedekindZeta H (s : ℂ) /
        NumberField.dedekindZeta (maximalRealSubfield H) (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (New.entireRayHeckeL (maximalRealSubfield H) η 1).re))
    (hL1_im : (New.entireRayHeckeL (maximalRealSubfield H) η 1).im = 0) :
    ‖New.entireRayHeckeL (maximalRealSubfield H) η 0‖ =
      (2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield H) * (relativeClassNumber H : ℝ) /
        ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) := by
  have hrefl := norm_entireRayHeckeL_zero_eq_of_totallyOdd (maximalRealSubfield H)
    m hm η hprim hnon hreal hodd
  have hd_pos : (0 : ℝ) < ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ) :=
    Nat.cast_pos.2 (Int.natAbs_pos.2 (NumberField.discr_ne_zero (maximalRealSubfield H)))
  have hD_eq : ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ) * (m.absNorm : ℝ) =
      ((NumberField.discr H).natAbs : ℝ) /
        ((NumberField.discr (maximalRealSubfield H)).natAbs : ℝ) := by
    rw [hcond]
    field_simp [hd_pos.ne']
  have hres_re : Filter.Tendsto (fun s : ℝ ↦
      (NumberField.dedekindZeta H (s : ℂ) /
        NumberField.dedekindZeta (maximalRealSubfield H) (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1))
      (nhds (NumberField.dedekindZeta_residue H /
        NumberField.dedekindZeta_residue (maximalRealSubfield H))) := by
    have ht := tendsto_dedekindZeta_cm_div H
    rw [← dedekindZeta_residue_cm_div_eq H] at ht
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp ht
  have hL1_res : (New.entireRayHeckeL (maximalRealSubfield H) η 1).re =
      NumberField.dedekindZeta_residue H /
        NumberField.dedekindZeta_residue (maximalRealSubfield H) :=
    tendsto_nhds_unique hL1 hres_re
  have hL1_nonneg : 0 ≤ (New.entireRayHeckeL (maximalRealSubfield H) η 1).re := by
    rw [hL1_res, dedekindZeta_residue_cm_div_eq H]
    have hQ : (0 : ℝ) < (hasseUnitIndex H : ℝ) := Nat.cast_pos.2 (hasseUnitIndex_pos H)
    have hw : (0 : ℝ) < (NumberField.Units.torsionOrder H : ℝ) :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (NumberField.Units.torsionOrder_ne_zero H))
    have hh : (0 : ℝ) < (NumberField.classNumber (maximalRealSubfield H) : ℝ) :=
      Nat.cast_pos.2 (NumberField.classNumber_pos _)
    positivity
  have hL1_norm : ‖New.entireRayHeckeL (maximalRealSubfield H) η 1‖ =
      (New.entireRayHeckeL (maximalRealSubfield H) η 1).re := by
    have hreal1 : New.entireRayHeckeL (maximalRealSubfield H) η 1 =
        ((New.entireRayHeckeL (maximalRealSubfield H) η 1).re : ℂ) :=
      Complex.ext rfl (by simp [hL1_im])
    nth_rw 1 [hreal1]
    rw [Complex.norm_real, Real.norm_of_nonneg hL1_nonneg]
  rw [hrefl, hD_eq, hL1_norm]
  have hrel := odd_L_zero_prod_eq_relativeClassNumber H hL1_res rfl
  rw [hrel]
  have hclass : (NumberField.classNumber H : ℝ) =
      (NumberField.classNumber (maximalRealSubfield H) : ℝ) * (relativeClassNumber H : ℝ) := by
    exact_mod_cast classNumber_eq_mul_relativeClassNumber H
  have hQ : (0 : ℝ) < (hasseUnitIndex H : ℝ) := Nat.cast_pos.2 (hasseUnitIndex_pos H)
  have hw : (0 : ℝ) < (NumberField.Units.torsionOrder H : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (NumberField.Units.torsionOrder_ne_zero H))
  have hh : (0 : ℝ) < (NumberField.classNumber (maximalRealSubfield H) : ℝ) :=
    Nat.cast_pos.2 (NumberField.classNumber_pos _)
  rw [hclass]
  field_simp [hQ.ne', hw.ne', hh.ne']

end OddCharacterReflection

end New.BrumerStark
