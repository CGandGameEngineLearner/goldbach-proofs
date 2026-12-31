import Conjectures.Liuxiv.AbsoluteInertia

/-!
# Centers of prolongations on the intersection of valuation rings

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(1), p. 7.
The separating denominator is made from a coefficient of largest
value with largest possible index in an algebraic relation.
-/
noncomputable section
namespace Liuxiv.ValuationExtensionCenters
open AbsoluteInertia IsLocalRing Polynomial

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
variable (v : GlobalFunctionFieldPlace k F)

def common : Subring (SeparableClosure F) := ⨅ A : Above v, A.val.toSubring

theorem mem_common (x : SeparableClosure F) :
    x ∈ common v ↔ ∀ A : Above v, x ∈ A.val :=
  Subring.mem_iInf

def into (A : Above v) : common v →+* A.val :=
  (common v).subtype.codRestrict A.val.toSubring (fun x => (mem_common v _).mp x.property A)

def reduce (A : Above v) : common v →+* ResidueField A.val :=
  (residue A.val).comp (into v A)

def center (A : Above v) : Ideal (common v) := RingHom.ker (reduce v A)

theorem mem_center (A : Above v) (x : common v) :
    x ∈ center v A ↔ x.val ∈ A.val.nonunits := by
  rw [center, RingHom.mem_ker, reduce, RingHom.comp_apply, residue_eq_zero_iff]
  exact A.val.coe_mem_nonunits_iff.symm

theorem normalized_relation (x : SeparableClosure F) :
    ∃ (S : Finset ℕ) (c : ℕ → F) (i : ℕ), i ∈ S ∧ c i = 1 ∧
      (∀ j ∈ S, c j ∈ v.valSubring) ∧
      (∀ j ∈ S, i < j → c j ∈ v.valSubring.nonunits) ∧
      ∑ j ∈ S, algebraMap F (SeparableClosure F) (c j) * x ^ j = 0 := by
  let f := minpoly F x
  let S := Finset.range (f.natDegree + 1)
  let w := v.valSubring.valuation
  have ht : f.natDegree ∈ S := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hm : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  obtain ⟨r, hr, he⟩ := S.exists_max_image (fun i => w (f.coeff i)) ⟨_, ht⟩
  let T := S.filter (fun j => w (f.coeff j) = w (f.coeff r))
  have hT : T.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
  let i := T.max' hT
  obtain ⟨hi, hei⟩ := Finset.mem_filter.mp (T.max'_mem hT)
  have hb : ∀ j ∈ S, w (f.coeff j) ≤ w (f.coeff i) :=
    fun j hj => (he j hj).trans_eq hei.symm
  have hn : 0 < w (f.coeff i) := by
    have hh := hb _ ht
    rw [hm.coeff_natDegree, map_one] at hh
    exact zero_lt_one.trans_le hh
  have hc : f.coeff i ≠ 0 := (map_ne_zero w).mp hn.ne'
  refine ⟨S, fun j => f.coeff j / f.coeff i, i, hi, div_self hc, ?_, ?_, ?_⟩
  · intro j hj
    rw [← v.valSubring.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ hn).mpr (hb j hj)
  · intro j hj hij
    rw [v.valSubring.mem_nonunits_iff, map_div₀, div_lt_one₀ hn]
    exact lt_of_le_of_ne (hb j hj) (fun eq => hij.not_ge
      (Finset.le_max' T j (Finset.mem_filter.mpr ⟨hj, eq.trans hei⟩)))
  · have hz : (aeval x) f = 0 := minpoly.aeval F x
    rw [aeval_eq_sum_range] at hz
    simp only [Algebra.smul_def] at hz
    rw [← zero_div (algebraMap F (SeparableClosure F) (f.coeff i)), ← hz, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_div₀, div_eq_mul_inv, mul_right_comm]


variable (x : SeparableClosure F) (S : Finset ℕ) (c : ℕ → F) (i : ℕ)

def denominator : SeparableClosure F :=
  ∑ j ∈ S with i ≤ j, algebraMap F (SeparableClosure F) (c j) * x ^ (j - i)

theorem denominator_identity (hx : x ≠ 0)
    (hz : ∑ j ∈ S, algebraMap F (SeparableClosure F) (c j) * x ^ j = 0) :
    x * denominator x S c i =
      -(∑ j ∈ S with ¬ i ≤ j,
        algebraMap F (SeparableClosure F) (c j) * (x⁻¹) ^ (i - (j + 1))) := by
  let f := fun j => algebraMap F (SeparableClosure F) (c j) * x ^ j
  have ht : x ^ i * denominator x S c i = ∑ j ∈ S with i ≤ j, f j := by
    rw [denominator, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (Finset.mem_filter.mp hj).2]
  have he (j : ℕ) (hj : ¬i ≤ j) :
      x ^ i * (x⁻¹) ^ (i - (j + 1)) = x * x ^ j := by
    rw [inv_pow, ← pow_sub₀ x hx (Nat.sub_le _ _), Nat.sub_sub_self (by omega), pow_succ']
  apply mul_left_cancel₀ (pow_ne_zero i hx)
  rw [mul_left_comm, ht, mul_neg, eq_neg_iff_add_eq_zero]
  refine Eq.trans ?_ ((congrArg (x * ·)
    ((Finset.sum_filter_add_sum_filter_not S (fun j => i ≤ j) f).trans hz)).trans (mul_zero x))
  rw [mul_add, Finset.mul_sum (f := fun j =>
    algebraMap F (SeparableClosure F) (c j) * (x⁻¹) ^ (i - (j + 1))), Finset.mul_sum _ f x]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [mul_left_comm, he _ (Finset.mem_filter.mp hj).2, mul_left_comm]


theorem denominator_integral (A : Above v)
    (hc : ∀ j ∈ S, c j ∈ v.valSubring)
    (hz : ∑ j ∈ S, algebraMap F (SeparableClosure F) (c j) * x ^ j = 0) :
    denominator x S c i ∈ A.val ∧ x * denominator x S c i ∈ A.val := by
  by_cases hx : x ∈ A.val
  · have hb : denominator x S c i ∈ A.val := by
      apply A.val.toSubring.sum_mem
      intro j hj
      exact A.val.toSubring.mul_mem ((A.property _).mpr (hc j (Finset.mem_filter.mp hj).1))
        (A.val.toSubring.pow_mem hx _)
    exact ⟨hb, A.val.toSubring.mul_mem hx hb⟩
  · have hi := (A.val.mem_or_inv_mem x).resolve_left hx
    have hn : x ≠ 0 := fun he => hx (he.symm ▸ A.val.zero_mem)
    have ha : x * denominator x S c i ∈ A.val := by
      rw [denominator_identity x S c i hn hz]
      apply A.val.toSubring.neg_mem
      apply A.val.toSubring.sum_mem
      intro j hj
      exact A.val.toSubring.mul_mem ((A.property _).mpr (hc j (Finset.mem_filter.mp hj).1))
        (A.val.toSubring.pow_mem hi _)
    have hy := A.val.mul_mem _ _ hi ha
    rw [inv_mul_cancel_left₀ hn] at hy
    exact ⟨hy, ha⟩

theorem nonunit_base (A : Above v) (u : F) :
    algebraMap F (SeparableClosure F) u ∈ A.val.nonunits ↔ u ∈ v.valSubring.nonunits := by
  rw [A.val.mem_nonunits_iff_or, v.valSubring.mem_nonunits_iff_or, ← map_inv₀,
    A.property, map_eq_zero]

theorem denominator_reduces (A : Above v) (hx : x ∈ A.val) (hi : i ∈ S) (he : c i = 1)
    (hs : ∀ j ∈ S, i < j → c j ∈ v.valSubring.nonunits) :
    denominator x S c i - 1 ∈ A.val.nonunits := by
  let T := S.filter (fun j => i ≤ j)
  have hi' : i ∈ T := Finset.mem_filter.mpr ⟨hi, le_rfl⟩
  let f := fun j => algebraMap F (SeparableClosure F) (c j) * x ^ (j - i)
  change ∑ j ∈ T, f j - 1 ∈ A.val.nonunits
  rw [← T.sum_erase_add f hi', show f i = 1 by simp [f, he], add_sub_cancel_right]
  apply A.val.nonunits.sum_mem
  intro j hj
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
  obtain ⟨hjS, hji⟩ := Finset.mem_filter.mp hmem
  have hu := (nonunit_base v A _).mpr (hs j hjS (lt_of_le_of_ne hji hne.symm))
  rw [A.val.mem_nonunits_iff] at hu ⊢
  unfold f
  rw [map_mul]
  have hb := (A.val.valuation_le_one_iff _).mpr (A.val.toSubring.pow_mem hx (j-i))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb zero_le) (by rw [mul_one]; exact hu)


/-- The same numerator and denominator work at every extension above the base place. -/
theorem common_fraction :
    ∃ a b : common v, x * b.val = a.val ∧ ∀ A : Above v,
      x ∈ A.val → reduce v A b = 1 := by
  obtain ⟨T, d, n, hn, hd, hc, hs, hz⟩ := normalized_relation v x
  let b : common v := ⟨denominator x T d n,
    (mem_common v _).mpr fun A => (denominator_integral v x T d n A hc hz).1⟩
  let a : common v := ⟨x * b.val,
    (mem_common v _).mpr fun A => (denominator_integral v x T d n A hc hz).2⟩
  refine ⟨a, b, rfl, fun A hx => ?_⟩
  have he : b - 1 ∈ center v A :=
    (mem_center v A _).mpr (denominator_reduces v x T d n A hx hn hd hs)
  rw [center, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at he
  exact he

theorem integral_of_fraction (A : Above v) (a b : common v)
    (he : x * b.val = a.val) (hb : b ∉ center v A) : x ∈ A.val := by
  rw [mem_center, A.val.mem_nonunits_iff_or, not_or, not_not] at hb
  have ht := A.val.mul_mem _ _ ((mem_common v _).mp a.property A) hb.2
  rw [← he, mul_inv_cancel_right₀ hb.1] at ht
  exact ht

theorem denominator_test :
    ∃ b : common v, ∀ A : Above v, x ∈ A.val ↔ b ∉ center v A := by
  obtain ⟨a, b, ha, hb⟩ := common_fraction v x
  refine ⟨b, fun A => ⟨fun hx => ?_, integral_of_fraction v x A a b ha⟩⟩
  rw [center, RingHom.mem_ker, hb A hx]
  exact one_ne_zero

theorem center_injective : Function.Injective (center v) := by
  intro A B he
  apply Subtype.ext
  ext y
  obtain ⟨b, hb⟩ := denominator_test v y
  rw [hb, hb, he]

theorem reduce_surjective (A : Above v) : Function.Surjective (reduce v A) := by
  intro r
  obtain ⟨y, rfl⟩ := residue_surjective r
  obtain ⟨a, b, ha, hb⟩ := common_fraction v y.val
  have he : into v A a = y * into v A b := Subtype.ext ha.symm
  refine ⟨a, ?_⟩
  change residue A.val (into v A a) = residue A.val y
  rw [he, map_mul, show residue A.val (into v A b) = 1 from hb A y.property, mul_one]

theorem center_isMaximal (A : Above v) : (center v A).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (reduce v A) (reduce_surjective v A)

def residueEquiv (A : Above v) :
    (common v ⧸ center v A) ≃+* ResidueField A.val :=
  RingHom.quotientKerEquivOfSurjective (reduce_surjective v A)

theorem residueEquiv_apply (A : Above v) (y : common v) :
    residueEquiv v A (Ideal.Quotient.mk (center v A) y) = reduce v A y :=
  RingHom.quotientKerEquivOfSurjective_apply_mk (reduce_surjective v A) y

theorem localization (A : Above v) :
    @IsLocalization.AtPrime (common v) _ A.val _ (into v A).toAlgebra (center v A)
      (center_isMaximal v A).isPrime := by
  let _ := (into v A).toAlgebra
  let _ := (center_isMaximal v A).isPrime
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro b
    apply (residue_ne_zero_iff_isUnit _).mp
    exact (Ideal.mem_primeCompl_iff.mp b.property : b.val ∉ center v A)
  · intro z
    obtain ⟨a, b, ha, hb⟩ := common_fraction v z.val
    have hu : b ∉ center v A := by
      rw [center, RingHom.mem_ker, hb A z.property]
      exact one_ne_zero
    exact ⟨⟨a, ⟨b, hu⟩⟩, Subtype.ext ha⟩
  · intro a b hab
    have he : a = b := Subtype.ext (congrArg (fun t : A.val => t.val) hab)
    exact ⟨1, by rw [he]⟩

theorem centers_coprime {A B : Above v} (hne : A ≠ B) :
    IsCoprime (center v A) (center v B) := by
  let _ := center_isMaximal v A
  let _ := center_isMaximal v B
  exact Ideal.isCoprime_of_isMaximal (fun h => hne (center_injective v h))

theorem interpolate {ι : Type*} [Finite ι] (P : ι → Above v)
    (hp : Function.Injective P) (r : ∀ i, ResidueField (P i).val) :
    ∃ y : common v, ∀ i, reduce v (P i) y = r i := by
  have hc : Pairwise (Function.onFun IsCoprime (fun i => center v (P i))) :=
    fun _ _ h => centers_coprime v (hp.ne h)
  choose a ha using fun i => reduce_surjective v (P i) (r i)
  obtain ⟨y, hy⟩ := Ideal.exists_forall_sub_mem_ideal hc a
  refine ⟨y, fun i => ?_⟩
  have h := hy i
  change y - a i ∈ RingHom.ker (reduce v (P i)) at h
  rwa [RingHom.mem_ker, map_sub, ha, sub_eq_zero] at h

end Liuxiv.ValuationExtensionCenters
end
