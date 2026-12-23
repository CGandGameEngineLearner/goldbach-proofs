import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_000

section BaysSec_101




 











































































 

public section

namespace NumberField

open Function IntermediateField Module






 

section Def

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]


 
private lemma bp101_numberField_adjoin_range {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) :
    NumberField (adjoin ℚ (Set.range x)) :=
  have : FiniteDimensional ℚ (adjoin ℚ (Set.range x)) :=
    finiteDimensional_adjoin fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact hx i
  {}

open scoped Classical in





 
 noncomputable def absMulHeight (x : ι → K) : ℝ :=
  if hx : ∀ i, IsIntegral ℚ (x i) then
    haveI : FiniteDimensional ℚ (adjoin ℚ (Set.range x)) :=
      finiteDimensional_adjoin fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact hx i
    haveI : NumberField (adjoin ℚ (Set.range x)) := {}
    Height.mulHeight (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
      ^ ((finrank ℚ (adjoin ℚ (Set.range x)) : ℝ))⁻¹
  else 1

 
 noncomputable def absLogHeight (x : ι → K) : ℝ := Real.log (absMulHeight x)

lemma absLogHeight_eq_log_absMulHeight (x : ι → K) :
    absLogHeight x = Real.log (absMulHeight x) :=
  rfl


 
private lemma bp101_absMulHeight_def {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i))
    [NumberField (adjoin ℚ (Set.range x))] :
    absMulHeight x =
      Height.mulHeight (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
        ^ ((finrank ℚ (adjoin ℚ (Set.range x)) : ℝ))⁻¹ := by
  rw [absMulHeight, dite_eq_left_of_eq_true (eq_true hx)]

open scoped Classical in
 
lemma absMulHeight_eq_one_of_not_isIntegral {x : ι → K} (hx : ¬ ∀ i, IsIntegral ℚ (x i)) :
    absMulHeight x = 1 := by
  rw [absMulHeight, dite_eq_right_of_eq_false (eq_false hx)]

lemma absLogHeight_eq_zero_of_not_isIntegral {x : ι → K} (hx : ¬ ∀ i, IsIntegral ℚ (x i)) :
    absLogHeight x = 0 := by
  rw [absLogHeight, absMulHeight_eq_one_of_not_isIntegral hx, Real.log_one]

end Def







 

section RingEquiv

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] {ι : Type*} [Finite ι]


 
theorem mulHeight_comp_ringEquiv (e : K ≃+* L) (x : ι → K) :
    Height.mulHeight (e ∘ x) = Height.mulHeight x := by
  let : Algebra K L := e.toRingHom.toAlgebra
  have hb : Function.Bijective (Algebra.linearMap K L) := e.bijective
  have h1 : finrank K L = 1 := by
    rw [← (LinearEquiv.ofBijective (Algebra.linearMap K L) hb).finrank_eq, finrank_self]
  simpa [h1, RingHom.algebraMap_toAlgebra] using (mulHeight_pow_finrank (K := K) (L := L) x).symm

end RingEquiv







 

section FieldOfDefinition

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]


 
private lemma bp101_rpow_inv_natCast_mul {a : ℝ} (ha : 0 ≤ a) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (a ^ n) ^ (((m * n : ℕ) : ℝ))⁻¹ = a ^ ((m : ℝ))⁻¹ := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha]
  congr 1
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  push_cast
  field_simp


 
set_option synthInstance.maxHeartbeats 200000 in
theorem absMulHeight_eq_of_mem {E : IntermediateField ℚ K} [NumberField E] {x : ι → K}
    (hx : ∀ i, x i ∈ E) :
    absMulHeight x = Height.mulHeight (fun i ↦ (⟨x i, hx i⟩ : E)) ^ ((finrank ℚ E : ℝ))⁻¹ := by
  have hint : ∀ i, IsIntegral ℚ (x i) := fun i ↦
    (Algebra.IsIntegral.isIntegral (⟨x i, hx i⟩ : E)).map E.val
  have hFE : adjoin ℚ (Set.range x) ≤ E := adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  have := bp101_numberField_adjoin_range hint
  let : Algebra (adjoin ℚ (Set.range x)) E := (inclusion hFE).toAlgebra
  have : IsScalarTower ℚ (adjoin ℚ (Set.range x)) E :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((inclusion hFE).commutes r).symm
  have : Module.Finite (adjoin ℚ (Set.range x)) E :=
    Module.Finite.of_restrictScalars_finite ℚ _ E
  have hcomp : (algebraMap (adjoin ℚ (Set.range x)) E) ∘
      (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
      = fun i ↦ (⟨x i, hx i⟩ : E) := rfl
  rw [bp101_absMulHeight_def hint, ← hcomp, ← mulHeight_pow_finrank,
    ← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range x)) E,
    bp101_rpow_inv_natCast_mul (Height.mulHeight_pos _).le
      (Module.finrank_pos (R := ℚ) (M := adjoin ℚ (Set.range x))).ne'
      (Module.finrank_pos (R := adjoin ℚ (Set.range x)) (M := E)).ne']

end FieldOfDefinition

section NumberFieldBase

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]



 
theorem absMulHeight_eq (x : ι → K) :
    absMulHeight x = Height.mulHeight x ^ ((finrank ℚ K : ℝ))⁻¹ := by
  have hint : ∀ i, IsIntegral ℚ (x i) := fun i ↦ Algebra.IsIntegral.isIntegral _
  have := bp101_numberField_adjoin_range hint
  have : Module.Finite (adjoin ℚ (Set.range x)) K :=
    Module.Finite.of_restrictScalars_finite ℚ _ K
  have hcomp : (algebraMap (adjoin ℚ (Set.range x)) K) ∘
      (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x))) = x := rfl
  rw [bp101_absMulHeight_def hint]
  conv_rhs => rw [← hcomp]
  rw [← mulHeight_pow_finrank, ← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range x)) K,
    bp101_rpow_inv_natCast_mul (Height.mulHeight_pos _).le
      (Module.finrank_pos (R := ℚ) (M := adjoin ℚ (Set.range x))).ne'
      (Module.finrank_pos (R := adjoin ℚ (Set.range x)) (M := K)).ne']


 
theorem absLogHeight_eq (x : ι → K) :
    absLogHeight x = ((finrank ℚ K : ℝ))⁻¹ * Height.logHeight x := by
  rw [absLogHeight, absMulHeight_eq, Real.log_rpow (Height.mulHeight_pos x),
    Height.logHeight_eq_log_mulHeight]

end NumberFieldBase








 

section Comp

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {ι : Type*} [Finite ι]


 
theorem absMulHeight_comp (f : K →ₐ[ℚ] L) (x : ι → K) :
    absMulHeight (f ∘ x) = absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have hfx : ∀ i, IsIntegral ℚ ((f ∘ x) i) := fun i ↦ (hx i).map f
    have := bp101_numberField_adjoin_range hx
    have := bp101_numberField_adjoin_range hfx
    have hmap : (adjoin ℚ (Set.range x)).map f = adjoin ℚ (Set.range (f ∘ x)) := by
      rw [adjoin_map, Set.range_comp]
    let e : adjoin ℚ (Set.range x) ≃ₐ[ℚ] adjoin ℚ (Set.range (f ∘ x)) :=
      ((adjoin ℚ (Set.range x)).equivMap f).trans (equivOfEq hmap)
    have hcomp : (e.toRingEquiv : _ → _) ∘
        (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
        = fun i ↦ (⟨(f ∘ x) i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range (f ∘ x))) := by
      funext i
      exact Subtype.ext rfl
    rw [bp101_absMulHeight_def hfx, bp101_absMulHeight_def hx, ← hcomp, mulHeight_comp_ringEquiv,
      e.toLinearEquiv.finrank_eq]
  · rw [absMulHeight_eq_one_of_not_isIntegral hx, absMulHeight_eq_one_of_not_isIntegral]
    intro h
    exact hx fun i ↦
      ((isAlgebraic_algHom_iff f f.injective).mp (h i).isAlgebraic).isIntegral

 
theorem absLogHeight_comp (f : K →ₐ[ℚ] L) (x : ι → K) :
    absLogHeight (f ∘ x) = absLogHeight x :=
  congrArg Real.log (absMulHeight_comp f x)

end Comp









 

section ArakelovComp

variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L]
variable {κ : Type*} [Fintype κ]




 
theorem arakelovMulHeight_rpow_comp (f : F →+* L) (x : κ → F) :
    arakelovMulHeight (f ∘ x) ^ ((finrank ℚ L : ℝ))⁻¹
      = arakelovMulHeight x ^ ((finrank ℚ F : ℝ))⁻¹ := by
  let : Algebra F L := f.toAlgebra
  have : IsScalarTower ℚ F L :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hmul : finrank ℚ F * finrank F L = finrank ℚ L := Module.finrank_mul_finrank ℚ F L
  have hkey : arakelovMulHeight x ^ finrank F L = arakelovMulHeight (f ∘ x) := by
    simpa [RingHom.algebraMap_toAlgebra] using
      arakelovMulHeight_pow_finrank (K := F) (L := L) x
  rw [← hkey, ← hmul, bp101_rpow_inv_natCast_mul (arakelovMulHeight_pos x).le
    (Module.finrank_pos (R := ℚ) (M := F)).ne' (Module.finrank_pos (R := F) (M := L)).ne']

end ArakelovComp



 

section Basic

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]

lemma one_le_absMulHeight (x : ι → K) : 1 ≤ absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have := bp101_numberField_adjoin_range hx
    rw [bp101_absMulHeight_def hx]
    exact Real.one_le_rpow (Height.one_le_mulHeight _) (by positivity)
  · rw [absMulHeight_eq_one_of_not_isIntegral hx]

lemma absMulHeight_pos (x : ι → K) : 0 < absMulHeight x :=
  zero_lt_one.trans_le <| one_le_absMulHeight x

lemma absMulHeight_ne_zero (x : ι → K) : absMulHeight x ≠ 0 :=
  (absMulHeight_pos x).ne'

lemma absLogHeight_nonneg (x : ι → K) : 0 ≤ absLogHeight x :=
  Real.log_nonneg <| one_le_absMulHeight x


 
@[simp]
lemma absMulHeight_eq_one_of_subsingleton [Subsingleton ι] (x : ι → K) : absMulHeight x = 1 := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have := bp101_numberField_adjoin_range hx
    rw [bp101_absMulHeight_def hx, Height.mulHeight_eq_one_of_subsingleton, Real.one_rpow]
  · rw [absMulHeight_eq_one_of_not_isIntegral hx]

@[simp]
lemma absLogHeight_eq_zero_of_subsingleton [Subsingleton ι] (x : ι → K) : absLogHeight x = 0 := by
  simp [absLogHeight_eq_log_absMulHeight]







 
theorem absMulHeight_comp_le {ι' : Type*} [Finite ι'] (f : ι → ι') {x : ι' → K}
    (hx : ∀ i, IsIntegral ℚ (x i)) : absMulHeight (x ∘ f) ≤ absMulHeight x := by
  have := bp101_numberField_adjoin_range hx
  have hmem : ∀ i, x i ∈ adjoin ℚ (Set.range x) := fun i ↦ subset_adjoin ℚ _ ⟨i, rfl⟩
  rw [absMulHeight_eq_of_mem hmem, absMulHeight_eq_of_mem (x := x ∘ f) fun i ↦ hmem (f i)]
  exact Real.rpow_le_rpow (Height.mulHeight_pos _).le
    (Height.mulHeight_comp_le f fun i ↦ (⟨x i, hmem i⟩ : adjoin ℚ (Set.range x)))
    (by positivity)

 
theorem absLogHeight_comp_le {ι' : Type*} [Finite ι'] (f : ι → ι') {x : ι' → K}
    (hx : ∀ i, IsIntegral ℚ (x i)) : absLogHeight (x ∘ f) ≤ absLogHeight x :=
  Real.log_le_log (absMulHeight_pos _) (absMulHeight_comp_le f hx)



 
theorem absMulHeight_comp_equiv {ι' : Type*} [Finite ι'] (e : ι ≃ ι') (x : ι' → K) :
    absMulHeight (x ∘ e) = absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · refine le_antisymm (absMulHeight_comp_le e hx) ?_
    have hcomp : (x ∘ e) ∘ e.symm = x := by
      funext i
      simp
    simpa [hcomp] using absMulHeight_comp_le e.symm (x := x ∘ e) fun i ↦ hx (e i)
  · rw [absMulHeight_eq_one_of_not_isIntegral hx,
      absMulHeight_eq_one_of_not_isIntegral fun h ↦ hx fun i ↦ by simpa using h (e.symm i)]

 
theorem absLogHeight_comp_equiv {ι' : Type*} [Finite ι'] (e : ι ≃ ι') (x : ι' → K) :
    absLogHeight (x ∘ e) = absLogHeight x :=
  congrArg Real.log (absMulHeight_comp_equiv e x)




 
theorem absMulHeight_pow {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) (n : ℕ) :
    absMulHeight (x ^ n) = absMulHeight x ^ n := by
  have hmem : ∀ i, x i ∈ adjoin ℚ (Set.range x) := fun i ↦ subset_adjoin ℚ _ ⟨i, rfl⟩
  have hmem' : ∀ i, (x ^ n) i ∈ adjoin ℚ (Set.range x) := fun i ↦ pow_mem (hmem i) n
  have := bp101_numberField_adjoin_range hx
  rw [absMulHeight_eq_of_mem hmem, absMulHeight_eq_of_mem hmem',
    show (fun i ↦ (⟨(x ^ n) i, hmem' i⟩ : adjoin ℚ (Set.range x)))
      = (fun i ↦ (⟨x i, hmem i⟩ : adjoin ℚ (Set.range x))) ^ n from funext fun i ↦ Subtype.ext rfl,
    Height.mulHeight_pow, Real.rpow_pow_comm (Height.mulHeight_pos _).le]

 
theorem absLogHeight_pow {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) (n : ℕ) :
    absLogHeight (x ^ n) = n * absLogHeight x := by
  rw [absLogHeight, absMulHeight_pow hx, Real.log_pow, absLogHeight]

open scoped Classical in

 
theorem absMulHeight_eq_absMulHeight₁ (x : K) : absMulHeight ![x, 1] = absMulHeight₁ x := by
  by_cases hx : IsIntegral ℚ x
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    have hmem : ∀ i, (![x, 1] : Fin 2 → K) i ∈ ℚ⟮x⟯ := by
      intro i
      fin_cases i
      · exact mem_adjoin_simple_self ℚ x
      · exact one_mem _
    have heq : (fun i ↦ (⟨(![x, 1] : Fin 2 → K) i, hmem i⟩ : ℚ⟮x⟯))
        = ![AdjoinSimple.gen ℚ x, 1] := by
      funext i
      fin_cases i <;> exact Subtype.ext rfl
    rw [absMulHeight_eq_of_mem hmem, heq, absMulHeight₁, dite_eq_left_of_eq_true (eq_true hx),
      Height.mulHeight₁_eq_mulHeight]
  · have hne : ¬ ∀ i, IsIntegral ℚ ((![x, 1] : Fin 2 → K) i) := fun h ↦ hx (by simpa using h 0)
    rw [absMulHeight_eq_one_of_not_isIntegral hne, absMulHeight₁,
      dite_eq_right_of_eq_false (eq_false hx)]

 
theorem absLogHeight_eq_absLogHeight₁ (x : K) : absLogHeight ![x, 1] = absLogHeight₁ x :=
  congrArg Real.log (absMulHeight_eq_absMulHeight₁ x)

 
lemma one_le_absMulHeight₁ (x : K) : 1 ≤ absMulHeight₁ x :=
  absMulHeight_eq_absMulHeight₁ x ▸ one_le_absMulHeight ![x, 1]

 
lemma absLogHeight₁_nonneg (x : K) : 0 ≤ absLogHeight₁ x :=
  Real.log_nonneg (one_le_absMulHeight₁ x)



 
theorem absMulHeight₁_pow {x : K} (hx : IsIntegral ℚ x) (n : ℕ) :
    absMulHeight₁ (x ^ n) = absMulHeight₁ x ^ n := by
  rw [← absMulHeight_eq_absMulHeight₁, ← absMulHeight_eq_absMulHeight₁,
    show (![x ^ n, 1] : Fin 2 → K) = ![x, 1] ^ n from by funext i; fin_cases i <;> simp,
    absMulHeight_pow (fun i ↦ by fin_cases i; exacts [hx, isIntegral_one])]

 
theorem absLogHeight₁_pow {x : K} (hx : IsIntegral ℚ x) (n : ℕ) :
    absLogHeight₁ (x ^ n) = n * absLogHeight₁ x := by
  rw [absLogHeight₁, absMulHeight₁_pow hx, Real.log_pow, absLogHeight₁]




 
lemma absMulHeight₁_zero : absMulHeight₁ (0 : K) = 1 := by
  have ha : (0 : ℝ) < absMulHeight₁ (0 : K) := zero_lt_one.trans_le (one_le_absMulHeight₁ _)
  have h := absMulHeight₁_pow (isIntegral_zero (R := ℚ) (B := K)) 2
  rw [zero_pow two_ne_zero, pow_two] at h
  exact (mul_left_cancel₀ ha.ne' ((mul_one _).trans h)).symm

 
lemma absLogHeight₁_zero : absLogHeight₁ (0 : K) = 0 := by
  rw [absLogHeight₁, absMulHeight₁_zero, Real.log_one]

 
lemma absMulHeight₁_one : absMulHeight₁ (1 : K) = 1 := by
  have ha : (0 : ℝ) < absMulHeight₁ (1 : K) := zero_lt_one.trans_le (one_le_absMulHeight₁ _)
  have h := absMulHeight₁_pow (isIntegral_one (R := ℚ) (B := K)) 2
  rw [one_pow, pow_two] at h
  exact (mul_left_cancel₀ ha.ne' ((mul_one _).trans h)).symm

 
lemma absLogHeight₁_one : absLogHeight₁ (1 : K) = 0 := by
  rw [absLogHeight₁, absMulHeight₁_one, Real.log_one]






 
theorem absMulHeight₁_le_absMulHeight {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) {j : ι}
    (hj : x j = 1) (i : ι) : absMulHeight₁ (x i) ≤ absMulHeight x := by
  rw [← absMulHeight_eq_absMulHeight₁, show ![x i, 1] = x ∘ ![i, j] from by
    funext k; fin_cases k <;> simp [hj]]
  exact absMulHeight_comp_le _ hx

 
theorem absLogHeight₁_le_absLogHeight {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) {j : ι}
    (hj : x j = 1) (i : ι) : absLogHeight₁ (x i) ≤ absLogHeight x :=
  Real.log_le_log (zero_lt_one.trans_le (one_le_absMulHeight₁ (x i)))
    (absMulHeight₁_le_absMulHeight hx hj i)




 
theorem absMulHeight₁_comp {L : Type*} [Field L] [CharZero L] (f : K →ₐ[ℚ] L) (x : K) :
    absMulHeight₁ (f x) = absMulHeight₁ x := by
  rw [← absMulHeight_eq_absMulHeight₁, ← absMulHeight_eq_absMulHeight₁,
    show ![f x, 1] = ⇑f ∘ ![x, 1] from by funext i; fin_cases i <;> simp, absMulHeight_comp]

 
theorem absLogHeight₁_comp {L : Type*} [Field L] [CharZero L] (f : K →ₐ[ℚ] L) (x : K) :
    absLogHeight₁ (f x) = absLogHeight₁ x :=
  congrArg Real.log (absMulHeight₁_comp f x)




 
theorem absMulHeight_smul_eq (x : ι → K) {c : K} (hc : c ≠ 0) (hc' : IsAlgebraic ℚ c) :
    absMulHeight (c • x) = absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have hfin : (insert c (Set.range x)).Finite := (Set.finite_range x).insert c
    have := hfin.to_subtype
    have hfd : FiniteDimensional ℚ (adjoin ℚ (insert c (Set.range x))) :=
      finiteDimensional_adjoin fun y hy ↦ by
        rcases hy with rfl | ⟨i, rfl⟩
        · exact hc'.isIntegral
        · exact hx i
    have : NumberField (adjoin ℚ (insert c (Set.range x))) := {}
    have hcE : c ∈ adjoin ℚ (insert c (Set.range x)) := subset_adjoin ℚ _ (Set.mem_insert _ _)
    have hxE : ∀ i, x i ∈ adjoin ℚ (insert c (Set.range x)) := fun i ↦
      subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have hcxE : ∀ i, (c • x) i ∈ adjoin ℚ (insert c (Set.range x)) := fun i ↦ mul_mem hcE (hxE i)
    have hsmul : (fun i ↦ (⟨(c • x) i, hcxE i⟩ : adjoin ℚ (insert c (Set.range x))))
        = (⟨c, hcE⟩ : adjoin ℚ (insert c (Set.range x))) •
          fun i ↦ (⟨x i, hxE i⟩ : adjoin ℚ (insert c (Set.range x))) := by
      funext i
      exact Subtype.ext rfl
    rw [absMulHeight_eq_of_mem hcxE, absMulHeight_eq_of_mem hxE, hsmul,
      Height.mulHeight_smul_eq_mulHeight _ (fun h ↦ hc (congrArg Subtype.val h))]
  · rw [absMulHeight_eq_one_of_not_isIntegral hx, absMulHeight_eq_one_of_not_isIntegral]
    intro h
    refine hx fun i ↦ ?_
    have hxi : x i = c⁻¹ * (c * x i) := by field_simp
    rw [hxi]
    exact hc'.inv.isIntegral.mul (h i)

 
theorem absLogHeight_smul_eq (x : ι → K) {c : K} (hc : c ≠ 0) (hc' : IsAlgebraic ℚ c) :
    absLogHeight (c • x) = absLogHeight x :=
  congrArg Real.log (absMulHeight_smul_eq x hc hc')

end Basic

end NumberField







 

namespace Projectivization

open NumberField Real

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type*} [Finite ι]

private lemma bp101_absMulHeight_aux (a b : { v : ι → K // v ≠ 0 }) (t : K) (h : a.val = t • b.val) :
    NumberField.absMulHeight a.val = NumberField.absMulHeight b.val :=
  have ht : t ≠ 0 := by
    contrapose! h
    simpa [h] using a.prop
  h ▸ absMulHeight_smul_eq _ ht (Algebra.IsAlgebraic.isAlgebraic t)

private lemma bp101_absLogHeight_aux (a b : { v : ι → K // v ≠ 0 }) (t : K) (h : a.val = t • b.val) :
    NumberField.absLogHeight a.val = NumberField.absLogHeight b.val := by
  simp only [absLogHeight_eq_log_absMulHeight, bp101_absMulHeight_aux a b t h]





 
noncomputable def absMulHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.absMulHeight r.val) bp101_absMulHeight_aux


 
noncomputable def absLogHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.absLogHeight r.val) bp101_absLogHeight_aux

lemma absMulHeight_mk {x : ι → K} (hx : x ≠ 0) :
    absMulHeight (mk K x hx) = NumberField.absMulHeight x := by
  rfl

lemma absLogHeight_mk {x : ι → K} (hx : x ≠ 0) :
    absLogHeight (mk K x hx) = NumberField.absLogHeight x := by
  rfl

lemma absLogHeight_eq_log_absMulHeight (x : Projectivization K (ι → K)) :
    absLogHeight x = log (absMulHeight x) := by
  rw [← x.mk_rep, absMulHeight_mk, absLogHeight_mk,
    NumberField.absLogHeight_eq_log_absMulHeight]

lemma one_le_absMulHeight (x : Projectivization K (ι → K)) : 1 ≤ absMulHeight x := by
  rw [← x.mk_rep, absMulHeight_mk]
  exact NumberField.one_le_absMulHeight _

lemma absMulHeight_pos (x : Projectivization K (ι → K)) : 0 < absMulHeight x :=
  zero_lt_one.trans_le <| one_le_absMulHeight x

lemma absMulHeight_ne_zero (x : Projectivization K (ι → K)) : absMulHeight x ≠ 0 :=
  (absMulHeight_pos x).ne'

lemma absLogHeight_nonneg (x : Projectivization K (ι → K)) : 0 ≤ absLogHeight x := by
  rw [absLogHeight_eq_log_absMulHeight]
  exact log_nonneg x.one_le_absMulHeight

 
@[simp]
lemma absMulHeight_eq_one_of_subsingleton [Subsingleton ι] (x : Projectivization K (ι → K)) :
    absMulHeight x = 1 := by
  rw [← x.mk_rep, absMulHeight_mk]
  exact NumberField.absMulHeight_eq_one_of_subsingleton _

@[simp]
lemma absLogHeight_eq_zero_of_subsingleton [Subsingleton ι] (x : Projectivization K (ι → K)) :
    absLogHeight x = 0 := by
  simp [absLogHeight_eq_log_absMulHeight]


 
lemma absMulHeight_eq [NumberField K] (x : Projectivization K (ι → K)) :
    absMulHeight x = Projectivization.mulHeight x ^ ((Module.finrank ℚ K : ℝ))⁻¹ := by
  rw [← x.mk_rep, absMulHeight_mk, mulHeight_mk, NumberField.absMulHeight_eq]

end Projectivization






 









 

namespace NumberField

section Examples

open Function IntermediateField Module


 
private lemma bp101_absMulHeight_rat {ι : Type*} [Finite ι] (x : ι → ℚ) :
    absMulHeight x = Height.mulHeight x := by
  rw [absMulHeight_eq, Module.finrank_self, Nat.cast_one, inv_one, Real.rpow_one]


 
private lemma bp101_absMulHeight_fin_two_rat : absMulHeight ![(3 / 4 : ℚ), 1] = 4 := by
  rw [bp101_absMulHeight_rat, ← Height.mulHeight₁_eq_mulHeight, Rat.mulHeight₁_eq_max]
  norm_num



 
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι] (x : ι → ℚ) :
    absMulHeight (algebraMap ℚ K ∘ x) = absMulHeight x :=
  absMulHeight_comp (Algebra.ofId ℚ K) x



 
private lemma bp101_absMulHeight_fin_two_real : absMulHeight ![(3 / 4 : ℝ), 1] = 4 := by
  rw [show ![(3 / 4 : ℝ), 1] = ⇑(Algebra.ofId ℚ ℝ) ∘ ![(3 / 4 : ℚ), 1] from by
    funext i
    fin_cases i <;> simp, absMulHeight_comp, bp101_absMulHeight_fin_two_rat]





 
example {c : ℝ} (hc : Transcendental ℚ c) :
    absMulHeight (c • ![(3 / 4 : ℝ), 1]) ≠ absMulHeight ![(3 / 4 : ℝ), 1] := by
  have hjunk : absMulHeight (c • ![(3 / 4 : ℝ), 1]) = 1 := by
    refine absMulHeight_eq_one_of_not_isIntegral fun h ↦ hc ?_
    have h1 : IsIntegral ℚ (c * 1) := h 1
    rw [mul_one] at h1
    exact h1.isAlgebraic
  rw [hjunk, bp101_absMulHeight_fin_two_real]
  norm_num

end Examples

end NumberField

end
end BaysSec_101

section BaysSec_102




 







































































 

public section

namespace Finsupp

open Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α : Type*}






 

omit [AdmissibleAbsValues K] in

 
lemma bddAbove_range_apply (x : α →₀ K) (v : AbsoluteValue K ℝ) :
    BddAbove (Set.range fun i : α ↦ v (x i)) := by
  classical
  refine (Set.Finite.subset (Finset.finite_toSet
    (insert 0 (x.support.image fun a ↦ v (x a)))) ?_).bddAbove
  rintro _ ⟨i, rfl⟩
  rcases eq_or_ne (x i) 0 with h | h
  · simp [h]
  · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr h)))

omit [AdmissibleAbsValues K] in


 
lemma iSup_apply_eq_iSup_support (x : α →₀ K) (v : AbsoluteValue K ℝ) :
    (⨆ i : α, v (x i)) = ⨆ i : x.support, v (x i.val) := by
  refine le_antisymm (Real.iSup_le (fun i ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
    (Real.iSup_le (fun i ↦ le_ciSup (bddAbove_range_apply x v) i.val)
      (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  rcases eq_or_ne (x i) 0 with h | h
  · simp only [h, map_zero]
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  · exact Finite.le_ciSup_of_le (⟨i, Finsupp.mem_support_iff.mpr h⟩ : x.support) le_rfl




 
theorem mulHeight_coe_eq (x : α →₀ K) : Height.mulHeight ⇑x = x.mulHeight := by
  rcases eq_or_ne x 0 with rfl | hx
  · have : IsEmpty ((0 : α →₀ K).support : Type _) := by
      simp only [Finsupp.support_zero]; infer_instance
    rw [Finsupp.coe_zero, Height.mulHeight_zero, Finsupp.mulHeight]
    exact (Height.mulHeight_eq_one_of_subsingleton _).symm
  have hx' : ⇑x ≠ 0 := fun h ↦ hx (DFunLike.coe_injective h)
  have hxs : (fun i : x.support ↦ x i.val) ≠ 0 := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
    exact Function.ne_iff.mpr ⟨⟨i, hi⟩, Finsupp.mem_support_iff.mp hi⟩
  rw [Height.mulHeight_eq hx', Finsupp.mulHeight, Height.mulHeight_eq hxs]
  congr 1
  · congr 2
    ext1 v
    exact iSup_apply_eq_iSup_support x v
  · exact finprod_congr fun v ↦ iSup_apply_eq_iSup_support x v.val

 
theorem logHeight_coe_eq (x : α →₀ K) : Height.logHeight ⇑x = x.logHeight := rfl



 
theorem logHeight_eq (x : α →₀ K) : x.logHeight = Real.log x.mulHeight :=
  congrArg Real.log (mulHeight_coe_eq x)



 
theorem mulHeight_eq_mulHeight_comp {ι : Type*} [Finite ι] (x : α →₀ K) (f : ι → α)
    (hf : Function.Injective f) (hx : ∀ a ∈ x.support, a ∈ Set.range f) :
    x.mulHeight = Height.mulHeight fun i ↦ x (f i) := by
  have hbij : Function.Bijective
      (fun i : Function.support (fun i ↦ x (f i)) ↦
        (⟨f i.val, Finsupp.mem_support_iff.mpr i.prop⟩ : x.support)) := by
    refine ⟨fun i j h ↦ Subtype.ext (hf (congrArg Subtype.val h)), fun ⟨a, ha⟩ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hx a ha
    exact ⟨⟨i, Finsupp.mem_support_iff.mp ha⟩, rfl⟩
  rw [Height.mulHeight_eq_mulHeight_restrict_support fun i ↦ x (f i), Finsupp.mulHeight,
    ← Height.mulHeight_comp_equiv (Equiv.ofBijective _ hbij)]
  rfl


 
theorem mulHeight_eq_mulHeight_subtype {s : Finset α} (x : α →₀ K) (hx : x.support ⊆ s) :
    x.mulHeight = Height.mulHeight fun i : s ↦ x i.val :=
  x.mulHeight_eq_mulHeight_comp Subtype.val Subtype.val_injective fun _ ha ↦ ⟨⟨_, hx ha⟩, rfl⟩

@[simp]
theorem mulHeight_zero : (0 : α →₀ K).mulHeight = 1 := by
  rw [← mulHeight_coe_eq, Finsupp.coe_zero, Height.mulHeight_zero]

@[simp]
theorem logHeight_zero : (0 : α →₀ K).logHeight = 0 := by
  rw [logHeight_eq, mulHeight_zero, Real.log_one]

theorem one_le_mulHeight (x : α →₀ K) : 1 ≤ x.mulHeight :=
  Height.one_le_mulHeight _

theorem mulHeight_pos (x : α →₀ K) : 0 < x.mulHeight :=
  Height.mulHeight_pos _

theorem mulHeight_ne_zero (x : α →₀ K) : x.mulHeight ≠ 0 :=
  Height.mulHeight_ne_zero _

theorem logHeight_nonneg (x : α →₀ K) : 0 ≤ x.logHeight :=
  (logHeight_eq x).symm ▸ Real.log_nonneg x.one_le_mulHeight

 
theorem mulHeight_smul (x : α →₀ K) {c : K} (hc : c ≠ 0) : (c • x).mulHeight = x.mulHeight := by
  rw [mulHeight_eq_mulHeight_subtype (c • x) (Finsupp.support_smul_eq hc).subset,
    mulHeight_eq_mulHeight_subtype x subset_rfl,
    ← Height.mulHeight_smul_eq_mulHeight (fun i : x.support ↦ x i.val) hc]
  congr 1

 
theorem logHeight_smul (x : α →₀ K) {c : K} (hc : c ≠ 0) : (c • x).logHeight = x.logHeight := by
  rw [logHeight_eq, logHeight_eq, mulHeight_smul x hc]

@[simp]
theorem mulHeight_neg (x : α →₀ K) : (-x).mulHeight = x.mulHeight := by
  rw [← neg_one_smul K x, mulHeight_smul x (neg_ne_zero.mpr one_ne_zero)]

@[simp]
theorem logHeight_neg (x : α →₀ K) : (-x).logHeight = x.logHeight := by
  rw [logHeight_eq, logHeight_eq, mulHeight_neg]


 
@[simp]
theorem mulHeight_single (a : α) (b : K) : (Finsupp.single a b).mulHeight = 1 := by
  rw [mulHeight_eq_mulHeight_comp _ (fun _ : Fin 1 ↦ a) (fun i j _ ↦ Subsingleton.elim i j)
    fun _ ha ↦ ⟨0, (Finset.mem_singleton.mp (Finsupp.support_single_subset ha)).symm⟩]
  exact Height.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_single (a : α) (b : K) : (Finsupp.single a b).logHeight = 0 := by
  rw [logHeight_eq, mulHeight_single, Real.log_one]

end Finsupp

namespace Polynomial

open Height

section General

variable {K : Type*} [Field K] [AdmissibleAbsValues K]



 



 
 noncomputable def mulHeight (p : K[X]) : ℝ := Finsupp.mulHeight p.coeff


 
 noncomputable def logHeight (p : K[X]) : ℝ := Real.log p.mulHeight

theorem logHeight_eq_log_mulHeight (p : K[X]) : p.logHeight = Real.log p.mulHeight := rfl

 
theorem mulHeight_eq_mulHeight_coeff (p : K[X]) :
    p.mulHeight = Height.mulHeight fun i : Fin (p.natDegree + 1) ↦ p.coeff i.val :=
  Finsupp.mulHeight_eq_mulHeight_comp _ Fin.val Fin.val_injective fun n hn ↦
    ⟨⟨n, Nat.lt_succ_of_le (le_natDegree_of_mem_supp n hn)⟩, rfl⟩

 
theorem logHeight_eq_logHeight_coeff (p : K[X]) :
    p.logHeight = Height.logHeight fun i : Fin (p.natDegree + 1) ↦ p.coeff i.val :=
  congrArg Real.log (mulHeight_eq_mulHeight_coeff p)

theorem one_le_mulHeight (p : K[X]) : 1 ≤ p.mulHeight := Finsupp.one_le_mulHeight _

theorem mulHeight_pos (p : K[X]) : 0 < p.mulHeight := Finsupp.mulHeight_pos _

theorem mulHeight_ne_zero (p : K[X]) : p.mulHeight ≠ 0 := Finsupp.mulHeight_ne_zero _

theorem logHeight_nonneg (p : K[X]) : 0 ≤ p.logHeight := Real.log_nonneg p.one_le_mulHeight

@[simp]
theorem mulHeight_zero : (0 : K[X]).mulHeight = 1 := Finsupp.mulHeight_zero

@[simp]
theorem logHeight_zero : (0 : K[X]).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_zero, Real.log_one]


 
@[simp]
theorem mulHeight_monomial (n : ℕ) (a : K) : (monomial n a).mulHeight = 1 := by
  have hcov : ∀ m ∈ (monomial n a : K[X]).coeff.support, m ∈ Set.range fun _ : Fin 1 ↦ n :=
    fun m hm ↦ ⟨0, (Finset.mem_singleton.mp (support_monomial_subset n a hm)).symm⟩
  rw [Polynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_comp _ _ (fun i j _ ↦ Subsingleton.elim i j) hcov]
  exact Height.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_monomial (n : ℕ) (a : K) : (monomial n a).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_monomial, Real.log_one]


 
@[simp]
theorem mulHeight_C (a : K) : (C a).mulHeight = 1 := by
  rw [← monomial_zero_left, mulHeight_monomial]

@[simp]
theorem logHeight_C (a : K) : (C a).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_C, Real.log_one]

@[simp]
theorem mulHeight_one : (1 : K[X]).mulHeight = 1 := by rw [← C_1, mulHeight_C]

@[simp]
theorem mulHeight_X_pow (n : ℕ) : ((X : K[X]) ^ n).mulHeight = 1 := by
  rw [X_pow_eq_monomial, mulHeight_monomial]

@[simp]
theorem mulHeight_X : (X : K[X]).mulHeight = 1 := by
  rw [← monomial_one_one_eq_X, mulHeight_monomial]

 
theorem mulHeight_smul (p : K[X]) {c : K} (hc : c ≠ 0) : (c • p).mulHeight = p.mulHeight := by
  rw [Polynomial.mulHeight, Polynomial.mulHeight,
    show (c • p).coeff = c • p.coeff from Finsupp.ext fun n ↦ by simp,
    Finsupp.mulHeight_smul _ hc]

 
theorem logHeight_smul (p : K[X]) {c : K} (hc : c ≠ 0) : (c • p).logHeight = p.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_smul p hc]

theorem mulHeight_C_mul (p : K[X]) {c : K} (hc : c ≠ 0) : (C c * p).mulHeight = p.mulHeight := by
  rw [← smul_eq_C_mul, mulHeight_smul p hc]

theorem logHeight_C_mul (p : K[X]) {c : K} (hc : c ≠ 0) : (C c * p).logHeight = p.logHeight := by
  rw [← smul_eq_C_mul, logHeight_smul p hc]

@[simp]
theorem mulHeight_neg (p : K[X]) : (-p).mulHeight = p.mulHeight := by
  rw [← neg_one_smul K p, mulHeight_smul p (neg_ne_zero.mpr one_ne_zero)]

@[simp]
theorem logHeight_neg (p : K[X]) : (-p).logHeight = p.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_neg]


 
@[simp]
theorem mulHeight_mul_X_pow (p : K[X]) (n : ℕ) : (p * X ^ n).mulHeight = p.mulHeight := by
  have hinj : Function.Injective fun i : p.support ↦ i.val + n :=
    fun i j h ↦ Subtype.ext (Nat.add_right_cancel h)
  have hcov : ∀ m ∈ (p * X ^ n).coeff.support, m ∈ Set.range fun i : p.support ↦ i.val + n := by
    intro m hm
    have hm' : (p * X ^ n).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
    rw [coeff_mul_X_pow'] at hm'
    split_ifs at hm' with h
    · exact ⟨⟨m - n, mem_support_iff.mpr hm'⟩, show m - n + n = m by omega⟩
    · exact absurd rfl hm'
  have hfun : (fun i : p.support ↦ (p * X ^ n).coeff (i.val + n))
      = fun i : p.support ↦ p.coeff i.val := by
    funext i
    exact coeff_mul_X_pow p n i.val
  rw [Polynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_comp _ _ hinj hcov, hfun,
    Polynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_subtype p.coeff (Finset.Subset.refl p.support)]

@[simp]
theorem logHeight_mul_X_pow (p : K[X]) (n : ℕ) : (p * X ^ n).logHeight = p.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_mul_X_pow]


 
theorem mulHeight_X_sub_C (a : K) : ((X : K[X]) - C a).mulHeight = Height.mulHeight₁ a := by
  have hcov : ∀ m ∈ ((X : K[X]) - C a).coeff.support, m ∈ Set.range (Fin.val : Fin 2 → ℕ) := by
    intro m hm
    have hm2 : m ∈ ((X : K[X]) - C a).support := hm
    have h1 := le_natDegree_of_mem_supp m hm2
    rw [natDegree_X_sub_C] at h1
    exact ⟨⟨m, by omega⟩, rfl⟩
  have hfun : (fun i : Fin 2 ↦ ((X : K[X]) - C a).coeff i.val) = ![-a, 1] := by
    funext i
    fin_cases i <;> simp
  rw [Polynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_comp _ _ Fin.val_injective hcov, hfun,
    ← Height.mulHeight₁_eq_mulHeight, Height.mulHeight₁_neg]

 
theorem logHeight_X_sub_C (a : K) : ((X : K[X]) - C a).logHeight = Height.logHeight₁ a :=
  congrArg Real.log (mulHeight_X_sub_C a)

omit [AdmissibleAbsValues K] in



 
theorem mulHeight_map {L : Type*} [Field L] [AdmissibleAbsValues L] (f : K →+* L) (p : K[X]) :
    (p.map f).mulHeight = Height.mulHeight fun i : p.support ↦ f (p.coeff i.val) := by
  have hsupp : (p.map f).coeff.support ⊆ p.support :=
    (support_map_of_injective p f.injective).subset
  have hfun : (fun i : p.support ↦ (p.map f).coeff i.val)
      = fun i : p.support ↦ f (p.coeff i.val) := by
    funext i
    exact coeff_map f i.val
  rw [Polynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_subtype (p.map f).coeff hsupp, hfun]

omit [AdmissibleAbsValues K] in
 
theorem logHeight_map {L : Type*} [Field L] [AdmissibleAbsValues L] (f : K →+* L) (p : K[X]) :
    (p.map f).logHeight = Height.logHeight fun i : p.support ↦ f (p.coeff i.val) :=
  congrArg Real.log (mulHeight_map f p)

end General

section NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]


 
theorem mulHeight_pow_finrank (p : K[X]) :
    p.mulHeight ^ Module.finrank K L = (p.map (algebraMap K L)).mulHeight := by
  rw [mulHeight_map, Polynomial.mulHeight, Finsupp.mulHeight,
    NumberField.mulHeight_pow_finrank (L := L) fun i : p.coeff.support ↦ p.coeff i.val]
  rfl

 
theorem finrank_nsmul_logHeight (p : K[X]) :
    Module.finrank K L • p.logHeight = (p.map (algebraMap K L)).logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← mulHeight_pow_finrank (L := L),
    Real.log_pow, nsmul_eq_mul]

end NumberField

end Polynomial

namespace MvPolynomial

open Height

section General

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}



 


 
 noncomputable def mulHeight (p : MvPolynomial σ K) : ℝ := Finsupp.mulHeight p.coeff

 
 noncomputable def logHeight (p : MvPolynomial σ K) : ℝ := Real.log p.mulHeight

theorem logHeight_eq_log_mulHeight (p : MvPolynomial σ K) :
    p.logHeight = Real.log p.mulHeight := rfl

theorem one_le_mulHeight (p : MvPolynomial σ K) : 1 ≤ p.mulHeight := Finsupp.one_le_mulHeight _

theorem mulHeight_pos (p : MvPolynomial σ K) : 0 < p.mulHeight := Finsupp.mulHeight_pos _

theorem mulHeight_ne_zero (p : MvPolynomial σ K) : p.mulHeight ≠ 0 := Finsupp.mulHeight_ne_zero _

theorem logHeight_nonneg (p : MvPolynomial σ K) : 0 ≤ p.logHeight :=
  Real.log_nonneg p.one_le_mulHeight

@[simp]
theorem mulHeight_zero : (0 : MvPolynomial σ K).mulHeight = 1 := Finsupp.mulHeight_zero

@[simp]
theorem logHeight_zero : (0 : MvPolynomial σ K).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_zero, Real.log_one]

 
@[simp]
theorem mulHeight_monomial (m : σ →₀ ℕ) (a : K) : (monomial m a).mulHeight = 1 := by
  have hcov : ∀ s ∈ (monomial m a : MvPolynomial σ K).coeff.support,
      s ∈ Set.range fun _ : Fin 1 ↦ m :=
    fun s hs ↦ ⟨0, (Finset.mem_singleton.mp (support_monomial_subset hs)).symm⟩
  rw [MvPolynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_comp _ _ (fun i j _ ↦ Subsingleton.elim i j) hcov]
  exact Height.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_monomial (m : σ →₀ ℕ) (a : K) : (monomial m a).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_monomial, Real.log_one]

 
@[simp]
theorem mulHeight_C (a : K) : (C a : MvPolynomial σ K).mulHeight = 1 := by
  rw [← monomial_zero', mulHeight_monomial]

@[simp]
theorem logHeight_C (a : K) : (C a : MvPolynomial σ K).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_C, Real.log_one]

@[simp]
theorem mulHeight_one : (1 : MvPolynomial σ K).mulHeight = 1 := by rw [← C_1, mulHeight_C]

 
theorem mulHeight_smul (p : MvPolynomial σ K) {c : K} (hc : c ≠ 0) :
    (c • p).mulHeight = p.mulHeight := by
  rw [MvPolynomial.mulHeight, MvPolynomial.mulHeight,
    show (c • p).coeff = c • p.coeff from Finsupp.ext fun n ↦ by simp,
    Finsupp.mulHeight_smul _ hc]

 
theorem logHeight_smul (p : MvPolynomial σ K) {c : K} (hc : c ≠ 0) :
    (c • p).logHeight = p.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_smul p hc]

theorem mulHeight_C_mul (p : MvPolynomial σ K) {c : K} (hc : c ≠ 0) :
    (C c * p).mulHeight = p.mulHeight := by
  rw [C_mul', mulHeight_smul p hc]

@[simp]
theorem mulHeight_neg (p : MvPolynomial σ K) : (-p).mulHeight = p.mulHeight := by
  rw [← neg_one_smul K p, mulHeight_smul p (neg_ne_zero.mpr one_ne_zero)]

@[simp]
theorem logHeight_neg (p : MvPolynomial σ K) : (-p).logHeight = p.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, mulHeight_neg]

omit [AdmissibleAbsValues K] in
 
theorem mulHeight_map {L : Type*} [Field L] [AdmissibleAbsValues L] (f : K →+* L)
    (p : MvPolynomial σ K) :
    (map f p).mulHeight = Height.mulHeight fun i : p.support ↦ f (p.coeff i.val) := by
  have hsupp : (map f p).coeff.support ⊆ p.support :=
    (support_map_of_injective p f.injective).subset
  have hfun : (fun i : p.support ↦ (map f p).coeff i.val)
      = fun i : p.support ↦ f (p.coeff i.val) := by
    funext i
    exact coeff_map f p i.val
  rw [MvPolynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_subtype (map f p).coeff hsupp, hfun]

end General

section NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {σ : Type*}

 
theorem mulHeight_pow_finrank (p : MvPolynomial σ K) :
    p.mulHeight ^ Module.finrank K L = (map (algebraMap K L) p).mulHeight := by
  rw [mulHeight_map, MvPolynomial.mulHeight, Finsupp.mulHeight,
    NumberField.mulHeight_pow_finrank (L := L) fun i : p.coeff.support ↦ p.coeff i.val]
  rfl

 
theorem finrank_nsmul_logHeight (p : MvPolynomial σ K) :
    Module.finrank K L • p.logHeight = (map (algebraMap K L) p).logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← mulHeight_pow_finrank (L := L),
    Real.log_pow, nsmul_eq_mul]

end NumberField

end MvPolynomial






 

section Examples

open Height Polynomial



 
example : (C (2 : ℚ)).mulHeight = 1 ∧ Height.mulHeight₁ (2 : ℚ) = 2 :=
  ⟨mulHeight_C 2, by simpa using Rat.mulHeight₁_natCast 2⟩

 
example : ((X : ℚ[X]) - C 2).mulHeight = 2 := by
  rw [mulHeight_X_sub_C]
  simpa using Rat.mulHeight₁_natCast 2


 
example : (C (0 : ℚ) * ((X : ℚ[X]) - C 2)).mulHeight = 1 ∧ ((X : ℚ[X]) - C 2).mulHeight = 2 := by
  refine ⟨by rw [map_zero, zero_mul, Polynomial.mulHeight_zero], ?_⟩
  rw [mulHeight_X_sub_C]
  simpa using Rat.mulHeight₁_natCast 2




 
example : ((X : ℚ[X]) + 1).mulHeight = 1 ∧ 2 ≤ (((X : ℚ[X]) + 1) ^ 2).mulHeight := by
  have hdeg : (((X : ℚ[X]) + 1) ^ 2).natDegree = 2 := by
    rw [← C_1, natDegree_pow, natDegree_X_add_C]
  have hcoeff : (fun i : Fin 3 ↦ (((X : ℚ[X]) + 1) ^ 2).coeff i.val) = ![1, 2, 1] := by
    have h : ((X : ℚ[X]) + 1) ^ 2 = X ^ 2 + C 2 * X + C 1 := by
      rw [map_ofNat, map_one]; ring
    funext i
    fin_cases i <;> simp [h, coeff_one]
  have hcov : ∀ m ∈ (((X : ℚ[X]) + 1) ^ 2).coeff.support,
      m ∈ Set.range (Fin.val : Fin 3 → ℕ) := by
    intro m hm
    have hm2 : m ∈ (((X : ℚ[X]) + 1) ^ 2).support := hm
    have h1 := le_natDegree_of_mem_supp m hm2
    rw [hdeg] at h1
    exact ⟨⟨m, by omega⟩, rfl⟩
  have h2 : Height.mulHeight ![(2 : ℚ), 1] = 2 := by
    rw [← Height.mulHeight₁_eq_mulHeight]
    simpa using Rat.mulHeight₁_natCast 2
  have hle : Height.mulHeight ![(2 : ℚ), 1] ≤ Height.mulHeight ![(1 : ℚ), 2, 1] := by
    have h : (![(1 : ℚ), 2, 1] ∘ ![1, 0]) = ![(2 : ℚ), 1] := by
      funext i
      fin_cases i <;> simp
    calc Height.mulHeight ![(2 : ℚ), 1]
        = Height.mulHeight (![(1 : ℚ), 2, 1] ∘ ![1, 0]) := by rw [h]
      _ ≤ Height.mulHeight ![(1 : ℚ), 2, 1] := Height.mulHeight_comp_le _ _
  refine ⟨by rw [show ((X : ℚ[X]) + 1) = X - C (-1) by simp, mulHeight_X_sub_C,
    Height.mulHeight₁_neg, Height.mulHeight₁_one], ?_⟩
  rw [Polynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_comp _ _ Fin.val_injective hcov, hcoeff]
  exact le_of_eq_of_le h2.symm hle


 
example : (C (3 : ℚ) * X ^ 7).mulHeight = 1 := by
  rw [mulHeight_C_mul _ (by norm_num), mulHeight_X_pow]

end Examples

end
end BaysSec_102

section BaysSec_103




 
















































































 

public section

open Height Module NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]



 



 
theorem FinitePlace.apply_units_eq_one (v : FinitePlace K) (u : (𝓞 K)ˣ) :
    v ((u : 𝓞 K) : K) = 1 := by
  have hmul : v ((u : 𝓞 K) : K) * v (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    rw [← map_mul]; norm_num
  have hu := FinitePlace.apply_le_one v (u : 𝓞 K)
  have hu' := FinitePlace.apply_le_one v ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  nlinarith [v.pos_iff.mpr (Units.coe_ne_zero u), v.pos_iff.mpr (Units.coe_ne_zero u⁻¹)]

namespace Units

 
theorem mulHeight₁_eq_prod_infinitePlace (u : (𝓞 K)ˣ) :
    mulHeight₁ ((u : 𝓞 K) : K)
      = ∏ w : InfinitePlace K, max (w ((u : 𝓞 K) : K)) 1 ^ w.mult := by
  rw [NumberField.mulHeight₁_eq]
  simp [FinitePlace.apply_units_eq_one]

 
theorem logHeight₁_eq_sum_infinitePlace (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
      = ∑ w : InfinitePlace K, w.mult * log⁺ (w ((u : 𝓞 K) : K)) := by
  rw [NumberField.logHeight₁_eq]
  simp [FinitePlace.apply_units_eq_one]



 
theorem logHeight₁_eq_sum_posPart (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
      = ∑ w : InfinitePlace K, ((w.mult : ℝ) * log (w ((u : 𝓞 K) : K)))⁺ := by
  refine (logHeight₁_eq_sum_infinitePlace u).trans (Finset.sum_congr rfl fun w _ ↦ ?_)
  rw [posLog_apply, posPart_def, mul_max_of_nonneg _ _ (Nat.cast_nonneg w.mult), mul_zero,
    max_comm]

 
private theorem bp103_two_mul_mul_max_eq (c a : ℝ) (hc : 0 ≤ c) :
    2 * (c * max 0 a) = |c * a| + c * a := by
  rw [mul_max_of_nonneg _ _ hc, mul_zero, abs_mul, abs_of_nonneg hc]
  rcases le_or_gt 0 a with h | h
  · rw [abs_of_nonneg h, max_eq_right (mul_nonneg hc h)]; ring
  · rw [abs_of_neg h, max_eq_left (by nlinarith)]; ring




 
theorem two_mul_logHeight₁_eq_sum_abs (u : (𝓞 K)ˣ) :
    2 * logHeight₁ ((u : 𝓞 K) : K)
      = ∑ w : InfinitePlace K, |(w.mult : ℝ) * log (w ((u : 𝓞 K) : K))| := by
  have key : ∀ w : InfinitePlace K,
      2 * ((w.mult : ℝ) * log⁺ (w ((u : 𝓞 K) : K)))
        = |(w.mult : ℝ) * log (w ((u : 𝓞 K) : K))| + (w.mult : ℝ) * log (w ((u : 𝓞 K) : K)) :=
    fun w ↦ by rw [posLog_apply]; exact bp103_two_mul_mul_max_eq _ _ (Nat.cast_nonneg _)
  rw [logHeight₁_eq_sum_infinitePlace, Finset.mul_sum, Finset.sum_congr rfl fun w _ ↦ key w,
    Finset.sum_add_distrib, sum_mult_mul_log u, add_zero]






 

open scoped Classical in

 
private theorem bp103_mult_w__mul_log_eq (u : (𝓞 K)ˣ) :
    ((w₀ : InfinitePlace K).mult : ℝ) * log (w₀ ((u : 𝓞 K) : K))
      = -∑ w : {w : InfinitePlace K // w ≠ w₀}, logEmbedding K (Additive.ofMul u) w := by
  rw [sum_logEmbedding_component u]; ring

open scoped Classical in



 
theorem logHeight₁_eq_sum_posPart_logEmbedding (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
      = (∑ w : {w : InfinitePlace K // w ≠ w₀}, (logEmbedding K (Additive.ofMul u) w)⁺)
        + (-∑ w : {w : InfinitePlace K // w ≠ w₀}, logEmbedding K (Additive.ofMul u) w)⁺ := by
  rw [logHeight₁_eq_sum_posPart, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K),
    bp103_mult_w__mul_log_eq u, add_comm]
  rfl

open scoped Classical in



 
theorem two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum (u : (𝓞 K)ˣ) :
    2 * logHeight₁ ((u : 𝓞 K) : K)
      = (∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|)
        + |∑ w : {w : InfinitePlace K // w ≠ w₀}, logEmbedding K (Additive.ofMul u) w| := by
  rw [two_mul_logHeight₁_eq_sum_abs,
    Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), bp103_mult_w__mul_log_eq u, abs_neg, add_comm]
  rfl

open scoped Classical in

 
theorem sum_abs_logEmbedding_le_two_mul_logHeight₁ (u : (𝓞 K)ˣ) :
    (∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|)
      ≤ 2 * logHeight₁ ((u : 𝓞 K) : K) := by
  rw [two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum]
  linarith [abs_nonneg
    (∑ w : {w : InfinitePlace K // w ≠ w₀}, logEmbedding K (Additive.ofMul u) w)]

open scoped Classical in

 
theorem logHeight₁_le_sum_abs_logEmbedding (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
      ≤ ∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w| := by
  have htri := Finset.abs_sum_le_sum_abs
    (fun w : {w : InfinitePlace K // w ≠ w₀} ↦ logEmbedding K (Additive.ofMul u) w) Finset.univ
  have h := two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum u
  linarith



 

open scoped Classical in

 
theorem logHeight₁_eq_sum_posPart_logEmbedding_iff (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K)
        = ∑ w : {w : InfinitePlace K // w ≠ w₀}, (logEmbedding K (Additive.ofMul u) w)⁺
      ↔ w₀ ((u : 𝓞 K) : K) ≤ 1 := by
  have hm : (0 : ℝ) < ((w₀ : InfinitePlace K).mult : ℝ) := by
    exact_mod_cast (w₀ : InfinitePlace K).mult_pos
  have hlog : log (w₀ ((u : 𝓞 K) : K)) ≤ 0 ↔ w₀ ((u : 𝓞 K) : K) ≤ 1 := by
    rw [← Real.log_one]
    exact Real.log_le_log_iff (pos_at_place u w₀) one_pos
  rw [logHeight₁_eq_sum_posPart_logEmbedding u, add_eq_left, posPart_eq_zero,
    ← bp103_mult_w__mul_log_eq u, ← hlog]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

open scoped Classical in

 
theorem two_mul_logHeight₁_eq_sum_abs_logEmbedding_iff (u : (𝓞 K)ˣ) :
    2 * logHeight₁ ((u : 𝓞 K) : K)
        = ∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|
      ↔ w₀ ((u : 𝓞 K) : K) = 1 := by
  rw [two_mul_logHeight₁_eq_sum_abs_logEmbedding_add_abs_sum u, add_eq_left, abs_eq_zero,
    ← neg_eq_zero, ← bp103_mult_w__mul_log_eq u, mult_log_place_eq_zero]



 

open scoped Classical in

 
theorem norm_logEmbedding_le_two_mul_logHeight₁ (u : (𝓞 K)ˣ) :
    ‖logEmbedding K (Additive.ofMul u)‖ ≤ 2 * logHeight₁ ((u : 𝓞 K) : K) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w ↦ ?_
  refine le_trans ?_ (sum_abs_logEmbedding_le_two_mul_logHeight₁ u)
  exact Finset.single_le_sum (f := fun w : {w : InfinitePlace K // w ≠ w₀} ↦
    |logEmbedding K (Additive.ofMul u) w|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ w)

open scoped Classical in
private theorem bp103_card_ne_w_ : Fintype.card {w : InfinitePlace K // w ≠ w₀} = rank K := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, rank]

open scoped Classical in


 
theorem logHeight₁_le_rank_mul_norm_logEmbedding (u : (𝓞 K)ˣ) :
    logHeight₁ ((u : 𝓞 K) : K) ≤ rank K * ‖logEmbedding K (Additive.ofMul u)‖ := by
  refine (logHeight₁_le_sum_abs_logEmbedding u).trans ?_
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset {w : InfinitePlace K // w ≠ w₀})
    (fun w ↦ |logEmbedding K (Additive.ofMul u) w|) ‖logEmbedding K (Additive.ofMul u)‖
    fun w _ ↦ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (logEmbedding K (Additive.ofMul u)) w
  rwa [Finset.card_univ, bp103_card_ne_w_, nsmul_eq_mul] at h



 
theorem finite_setOf_logHeight₁_le (B : ℝ) :
    {u : (𝓞 K)ˣ | logHeight₁ ((u : 𝓞 K) : K) ≤ B}.Finite := by
  refine Set.Finite.of_finite_image (f := fun u : (𝓞 K)ˣ ↦ ((u : 𝓞 K) : K)) ?_ ?_
  · exact (NumberField.finite_setOfPred_logHeight₁_le K B).subset
      (by rintro _ ⟨u, hu, rfl⟩; exact hu)
  · exact Set.injOn_of_injective (Units.coe_injective K)







 

open scoped Classical in

 
theorem absLogHeight₁_le_sum_abs_logEmbedding_div (u : (𝓞 K)ˣ) :
    absLogHeight₁ ((u : 𝓞 K) : K)
      ≤ (∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|)
          / finrank ℚ K := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
  rw [absLogHeight₁_eq]
  gcongr
  exact logHeight₁_le_sum_abs_logEmbedding u

open scoped Classical in
 
theorem sum_abs_logEmbedding_le_two_mul_finrank_mul_absLogHeight₁ (u : (𝓞 K)ˣ) :
    (∑ w : {w : InfinitePlace K // w ≠ w₀}, |logEmbedding K (Additive.ofMul u) w|)
      ≤ 2 * finrank ℚ K * absLogHeight₁ ((u : 𝓞 K) : K) := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hcancel : 2 * (finrank ℚ K : ℝ) * (logHeight₁ ((u : 𝓞 K) : K) / finrank ℚ K)
      = 2 * logHeight₁ ((u : 𝓞 K) : K) := by field_simp
  rw [absLogHeight₁_eq, hcancel]
  exact sum_abs_logEmbedding_le_two_mul_logHeight₁ u



 

section Examples

open scoped Classical in




 
example (r : ℝ) : ((unitLattice K : Set (logSpace K)) ∩ Metric.closedBall 0 r).Finite := by
  refine ((finite_setOf_logHeight₁_le (K := K) (rank K * r)).image
    (fun u ↦ logEmbedding K (Additive.ofMul u))).subset ?_
  rintro x ⟨hx, hball⟩
  obtain ⟨y, -, rfl⟩ := hx
  refine ⟨y.toMul, ?_, rfl⟩
  have hle := logHeight₁_le_rank_mul_norm_logEmbedding (K := K) y.toMul
  have hnorm : ‖logEmbedding K (Additive.ofMul y.toMul)‖ ≤ r := by
    simpa using mem_closedBall_zero_iff.mp hball
  have hrank : (0 : ℝ) ≤ rank K := Nat.cast_nonneg _
  simp only [Set.mem_ofPred_eq]
  nlinarith

end Examples

end Units

end NumberField
end
end BaysSec_103
