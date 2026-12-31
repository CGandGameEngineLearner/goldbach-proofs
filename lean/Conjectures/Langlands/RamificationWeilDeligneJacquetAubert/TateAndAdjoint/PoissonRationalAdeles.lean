
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.PoissonProjectiveLine
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-!
# Explicit adeles and degree on the idele class group of k(t)

The finite component is Mathlib's restricted product, the other component
the completed field at infinity. Their unit group maps onto the divisor group.
The degree annihilates principal ideles by the product formula, proved here
using the polynomial model, and has image all of ℤ even after descent.
-/

noncomputable section

namespace LanglandsAutomorphic.TateAndAdjoint.RationalCurve

open IsDedekindDomain Polynomial WithZero

variable (k : Type*) [Field k] [DecidableEq (RatFunc k)]

abbrev Af := FiniteAdeleRing k[X] (RatFunc k)
abbrev Adeles := Af k × RatFunc.CompletionAtInfty k

variable {k}

omit [DecidableEq (RatFunc k)] in
theorem finite_val (x : RatFunc k) (v : Place k) :
    Valued.v ((algebraMap (RatFunc k) (Af k) x) v) = v.valuation (RatFunc k) x :=
  v.valuedAdicCompletion_eq_valuation' x

theorem infinite_val (x : RatFunc k) :
    Valued.v (algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k) x) =
      RatFunc.inftyValuation k x :=
  @Valued.extensionValuation_apply_coe (RatFunc k) _ _ _ (RatFunc.inftyValued k) x

/-- The additive adelic lattice specified by a divisor. -/
def adelicSet (B : Divisor k) : Set (Adeles k) :=
  {x | (∀ v : Place k, Valued.v (x.1 v) ≤ exp (B.1 v)) ∧ Valued.v x.2 ≤ exp B.2}

theorem adelic_sections (B : Divisor k) (f : RatFunc k) :
    algebraMap (RatFunc k) (Adeles k) f ∈ adelicSet B ↔ f ∈ sections B := by
  rw [mem_sections_iff, Prod.algebraMap_apply]
  simp only [adelicSet, Set.mem_ofPred_eq, finite_val, infinite_val]

def diagonalSections (B : Divisor k) :
    {f : RatFunc k // algebraMap (RatFunc k) (Adeles k) f ∈ adelicSet B} ≃ sections B :=
  Equiv.subtypeEquivRight (adelic_sections B)

/-- Counts the actual diagonal points in a product of valuation balls. -/
theorem adelic_count [Fintype k] (B : Divisor k) :
    Nat.card {f : RatFunc k // algebraMap (RatFunc k) (Adeles k) f ∈ adelicSet B} =
      Fintype.card k ^ (degree B + 1).toNat := by
  rw [Nat.card_congr (diagonalSections B), count_sections]

theorem finite_nonzero (a : (Adeles k)ˣ) (v : Place k) :
    Valued.v (a.val.1 v) ≠ 0 := by
  apply (Valuation.ne_zero_iff _).mpr
  exact (FiniteAdeleRing.isUnit_iff.mp (MulEquiv.prodUnits a).1.isUnit).1 v

theorem infinite_nonzero (a : (Adeles k)ˣ) : Valued.v a.val.2 ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr (MulEquiv.prodUnits a).2.ne_zero

def affinePart (a : (Adeles k)ˣ) : Place k →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v => -log (Valued.v (a.val.1 v))) (by
    have hf := FiniteAdeleRing.hasFiniteMulSupport_valued (MulEquiv.prodUnits a).1
    apply Set.Finite.subset hf
    intro v h he
    change -log (Valued.v (a.val.1 v)) ≠ 0 at h
    change Valued.v (a.val.1 v) = 1 at he
    exact h (by rw [he, log_one, neg_zero]))

theorem affine_apply (a : (Adeles k)ˣ) (v : Place k) :
    affinePart a v = -log (Valued.v (a.val.1 v)) := rfl

def ideleDivisor (a : (Adeles k)ˣ) : Divisor k :=
  (affinePart a, -log (Valued.v a.val.2))

theorem ideleDivisor_mul (a b : (Adeles k)ˣ) :
    ideleDivisor (a * b) = ideleDivisor a + ideleDivisor b := by
  apply Prod.ext
  · ext v
    change -log (Valued.v (a.val.1 v * b.val.1 v)) = affinePart a v + affinePart b v
    rw [map_mul, log_mul (finite_nonzero a v) (finite_nonzero b v), affine_apply, affine_apply]
    omega
  · change -log (Valued.v (a.val.2 * b.val.2)) =
      -log (Valued.v a.val.2) + -log (Valued.v b.val.2)
    rw [map_mul, log_mul (infinite_nonzero a) (infinite_nonzero b)]
    omega

def realize (B : Divisor k) : (Adeles k)ˣ :=
  MulEquiv.prodUnits.symm
    (Units.map (algebraMap (RatFunc k) (Af k))
      (Units.mk0 _ (multiplier_ne B.1)),
     Units.map (algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k))
      (Units.mk0 ((RatFunc.X : RatFunc k) ^ (-B.2)) (zpow_ne_zero _ (RatFunc.X_ne_zero (K := k)))))

theorem ideleDivisor_realize (B : Divisor k) : ideleDivisor (realize B) = B := by
  apply Prod.ext
  · ext v
    change -log (Valued.v ((algebraMap (RatFunc k) (Af k) (multiplier B.1)) v)) = B.1 v
    rw [finite_val, valuation_multiplier, log_exp, neg_neg]
  · change -log (Valued.v (algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k)
      (RatFunc.X ^ (-B.2)))) = B.2
    rw [infinite_val, RatFunc.inftyValuation.X_zpow, log_exp, neg_neg]

def degreeMap : Divisor k →+ ℤ where
  toFun := degree
  map_zero' := by simp [degree, finiteDegree]
  map_add' B C := by
    have h : finiteDegree (B.1 + C.1) = finiteDegree B.1 + finiteDegree C.1 :=
      Finsupp.sum_add_index' (h := fun v n => n * ((primePoly v).natDegree : ℤ))
        (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
    rw [degree, Prod.fst_add, h, Prod.snd_add, degree, degree]
    omega

def ideleDegree : (Adeles k)ˣ →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (degreeMap (ideleDivisor a))
  map_one' := by
    have h := ideleDivisor_mul (k := k) 1 1
    rw [one_mul] at h
    have h : ideleDivisor (1 : (Adeles k)ˣ) = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    rw [h, map_zero]
    rfl
  map_mul' a b := by
    rw [ideleDivisor_mul, map_add]
    rfl

omit [DecidableEq (RatFunc k)] in
theorem integral_degree_nonneg (x : RatFunc k)
    (hx : ∀ v : Place k, v.valuation (RatFunc k) x ≤ 1) : 0 ≤ x.intDegree := by
  obtain ⟨p, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one _ _ hx
  rw [RatFunc.intDegree_polynomial]
  exact Int.natCast_nonneg _

omit [DecidableEq (RatFunc k)] in
theorem product_formula {x : RatFunc k} (hx : x ≠ 0) (E : Place k →₀ ℤ)
    (hE : ∀ v : Place k, v.valuation (RatFunc k) x = exp (-E v)) :
    x.intDegree = finiteDegree E := by
  have h (v : Place k) : v.valuation (RatFunc k) (x / multiplier E) = 1 := by
    rw [map_div₀, hE, valuation_multiplier, div_self exp_ne_zero]
  have h₁ := integral_degree_nonneg (x / multiplier E) (fun v => le_of_eq (h v))
  have h₂ := integral_degree_nonneg (x / multiplier E)⁻¹ (by
    intro v
    rw [map_inv₀, h, inv_one])
  rw [RatFunc.intDegree_inv] at h₂
  rw [RatFunc.intDegree_div hx (multiplier_ne _), intDegree_multiplier] at h₁ h₂
  omega

def diagonal : (RatFunc k)ˣ →* (Adeles k)ˣ :=
  Units.map (algebraMap (RatFunc k) (Adeles k))

theorem diagonal_degree (x : (RatFunc k)ˣ) : ideleDegree (diagonal x) = 1 := by
  have h : (x.val).intDegree = finiteDegree (affinePart (diagonal x)) := by
    apply product_formula x.ne_zero
    intro v
    rw [affine_apply, neg_neg, exp_log (finite_nonzero _ _)]
    exact (finite_val _ _).symm
  change Multiplicative.ofAdd (finiteDegree (affinePart (diagonal x)) +
    -log (Valued.v (algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k) x.val))) = 1
  rw [infinite_val, RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero k x.ne_zero,
    log_exp, ← h, add_neg_cancel]
  rfl

abbrev IdeleClass (k : Type*) [Field k] [DecidableEq (RatFunc k)] :=
  (Adeles k)ˣ ⧸ (diagonal (k := k)).range

def classDegree : IdeleClass k →* Multiplicative ℤ :=
  QuotientGroup.lift _ ideleDegree (by
    rintro _ ⟨x, rfl⟩
    exact diagonal_degree x)

/-- The degree lattice has step one, witnessed by powers of t⁻¹ at infinity. -/
theorem classDegree_surjective : Function.Surjective (classDegree (k := k)) := by
  intro n
  obtain ⟨B, hB⟩ := degree_surjective (k := k) n.toAdd
  refine ⟨QuotientGroup.mk (realize B), ?_⟩
  change Multiplicative.ofAdd (degree (ideleDivisor (realize B))) = n
  rw [ideleDivisor_realize, hB]
  rfl

/-- Every divisor of degree zero is represented by a principal idele. -/
theorem principal_iff (B : Divisor k) :
    (∃ x : (RatFunc k)ˣ, ideleDivisor (diagonal x) = B) ↔ degree B = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact congrArg Multiplicative.toAdd (diagonal_degree x)
  intro h
  refine ⟨Units.mk0 _ (multiplier_ne B.1), Prod.ext ?_ ?_⟩
  · ext v
    change -log (Valued.v ((algebraMap (RatFunc k) (Af k) (multiplier B.1)) v)) = B.1 v
    rw [finite_val, valuation_multiplier, log_exp, neg_neg]
  · change -log (Valued.v (algebraMap (RatFunc k) (RatFunc.CompletionAtInfty k)
      (multiplier B.1))) = B.2
    rw [infinite_val, RatFunc.inftyValuation_apply,
      RatFunc.inftyValuation_of_ne_zero k (multiplier_ne _), log_exp, intDegree_multiplier]
    rw [degree] at h
    omega

/-- The product of the local unit subgroups inside the ideles. -/
def localUnits (k : Type*) [Field k] [DecidableEq (RatFunc k)] : Set (Adeles k)ˣ :=
  {a | (∀ v : Place k, Valued.v (a.val.1 v) = 1) ∧ Valued.v a.val.2 = 1}

theorem localUnits_iff (a : (Adeles k)ˣ) :
    a ∈ localUnits k ↔ ideleDivisor a = 0 := by
  have aux (x : ℤᵐ⁰) (hx : x ≠ 0) : x = 1 ↔ -log x = 0 := by
    constructor
    · intro h
      rw [h, log_one, neg_zero]
    · intro h
      rw [neg_eq_zero] at h
      rw [← exp_log hx, h, exp_zero]
  constructor
  · rintro ⟨hf, hi⟩
    apply Prod.ext
    · ext v
      exact (aux _ (finite_nonzero a v)).mp (hf v)
    · exact (aux _ (infinite_nonzero a)).mp hi
  · intro h
    constructor
    · intro v
      exact (aux _ (finite_nonzero a v)).mpr (congrArg (fun D : Divisor k => D.1 v) h)
    · exact (aux _ (infinite_nonzero a)).mpr (congrArg Prod.snd h)

/-- Genus zero removes the finite divisor-class obstruction to finding a
representative which is a unit at every place. -/
theorem kernel_eq_image :
    ((classDegree (k := k)).ker : Set (IdeleClass k)) =
      QuotientGroup.mk '' localUnits k := by
  ext c
  constructor
  · intro hc
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    have hd : degree (ideleDivisor a) = 0 := congrArg Multiplicative.toAdd
      (show ideleDegree a = 1 from hc)
    obtain ⟨x, hx⟩ := (principal_iff _).mpr hd
    refine ⟨a / diagonal x, (localUnits_iff _).mpr ?_, ?_⟩
    · have h := ideleDivisor_mul (a / diagonal x) (diagonal x)
      rw [div_mul_cancel, hx] at h
      exact add_right_cancel (h.symm.trans (zero_add _).symm)
    · rw [QuotientGroup.mk_div, (QuotientGroup.eq_one_iff _).mpr
        (show diagonal x ∈ (diagonal (k := k)).range from ⟨x, rfl⟩), div_one]
  · rintro ⟨a, ha, rfl⟩
    change Multiplicative.ofAdd (degreeMap (ideleDivisor a)) = 1
    rw [(localUnits_iff a).mp ha, map_zero]
    rfl

theorem compact_kernel_of_compact_units (h : IsCompact (localUnits k)) :
    CompactSpace (classDegree (k := k)).ker := by
  apply isCompact_iff_compactSpace.mp
  rw [kernel_eq_image]
  exact h.image QuotientGroup.continuous_mk

end LanglandsAutomorphic.TateAndAdjoint.RationalCurve
