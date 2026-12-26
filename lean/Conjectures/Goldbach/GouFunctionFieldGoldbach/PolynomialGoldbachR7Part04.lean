import Conjectures.Goldbach.GouFunctionFieldGoldbach.PolynomialGoldbachR7Part03

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.PolynomialGoldbachR7Part04
section
section




































section


open Finset Polynomial


variable {R S : Type*} [CommRing R] [CommRing S]










set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Polynomial.Monic.resultant_deriv {f : R[X]} (hf : f.Monic) :
    f.resultant f.derivative f.natDegree (f.natDegree - 1) =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr := by
  rcases Nat.eq_zero_or_pos f.natDegree with h | h
  · obtain rfl := eq_one_of_monic_natDegree_zero hf h
    have h1 : (1 : R[X]).discr = 1 := by simpa using discr_C (R := R) 1
    simp [h1]
  · rw [Polynomial.resultant_deriv (natDegree_pos_iff_degree_pos.mp h), hf.leadingCoeff,
      mul_one]


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private noncomputable def ChowlaAndTwinPrimeOverFqT.DiscriminantAux.sylvesterDerivIndexEquiv {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) :
    Fin ((f.map φ).natDegree - 1 + (f.map φ).natDegree) ≃
      Fin (f.natDegree - 1 + f.natDegree) :=
  finCongr (by rw [hdeg])


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
@[simp]
private theorem ChowlaAndTwinPrimeOverFqT.DiscriminantAux.sylvesterDerivIndexEquiv_symm_val {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree)
    (i : Fin (f.natDegree - 1 + f.natDegree)) :
    ((sylvesterDerivIndexEquiv φ hdeg).symm i : ℕ) = i := rfl


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem ChowlaAndTwinPrimeOverFqT.DiscriminantAux.sylvesterDerivIndexEquiv_symm_castAdd {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) (j : Fin (f.natDegree - 1)) :
    (sylvesterDerivIndexEquiv φ hdeg).symm (Fin.castAdd f.natDegree j) =
      Fin.castAdd (f.map φ).natDegree (Fin.cast (congrArg (· - 1) hdeg.symm) j) := by
  apply Fin.ext
  rfl


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem ChowlaAndTwinPrimeOverFqT.DiscriminantAux.sylvesterDerivIndexEquiv_symm_natAdd {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) (j : Fin f.natDegree) :
    (sylvesterDerivIndexEquiv φ hdeg).symm (Fin.natAdd (f.natDegree - 1) j) =
      Fin.natAdd ((f.map φ).natDegree - 1) (Fin.cast hdeg.symm j) := by
  apply Fin.ext
  simp [sylvesterDerivIndexEquiv, hdeg]





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem ChowlaAndTwinPrimeOverFqT.DiscriminantAux.sylvesterDeriv_map_reindex {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) :
    Matrix.reindex (sylvesterDerivIndexEquiv φ hdeg) (sylvesterDerivIndexEquiv φ hdeg)
      (f.map φ).sylvesterDeriv = φ.mapMatrix f.sylvesterDeriv := by
  classical
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, sylvesterDeriv, hdeg]
  by_cases hzero : f.natDegree = 0
  · simp [hzero]
  · simp only [hzero, ↓reduceDIte]
    by_cases hi : (i : ℕ) = 2 * f.natDegree - 2
    · by_cases hj₁ : (j : ℕ) = f.natDegree - 2
      · simp [Matrix.updateRow_apply, Fin.ext_iff, hi, hj₁]
      · by_cases hj₂ : (j : ℕ) = 2 * f.natDegree - 2
        · simp [Matrix.updateRow_apply, Fin.ext_iff, hi, hj₂]
          split_ifs <;> simp
        · simp [Matrix.updateRow_apply, Fin.ext_iff, hi, hj₁, hj₂]
    · simp only [Matrix.updateRow_apply, Fin.ext_iff, hi, ite_false]
      induction j using Fin.addCases with
      | left j =>
          rw [sylvesterDerivIndexEquiv_symm_castAdd φ hdeg j]
          simp [sylvesterDerivIndexEquiv, hdeg, hi, sylvester, derivative_map]
          split_ifs <;> simp
      | right j =>
          rw [sylvesterDerivIndexEquiv_symm_natAdd φ hdeg j]
          simp [sylvesterDerivIndexEquiv, hdeg, hi, sylvester, derivative_map]
          split_ifs <;> simp



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Polynomial.discr_map_of_natDegree_eq {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) :
    (f.map φ).discr = φ f.discr := by
  classical
  simp only [discr, hdeg, map_mul, map_pow, map_neg, map_one]
  congr 1
  rw [RingHom.map_det]
  let e := ChowlaAndTwinPrimeOverFqT.DiscriminantAux.sylvesterDerivIndexEquiv φ hdeg
  rw [← Matrix.det_reindex_self e]
  congr 1
  exact ChowlaAndTwinPrimeOverFqT.DiscriminantAux.sylvesterDeriv_map_reindex φ hdeg




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
@[simp]
theorem Polynomial.Monic.discr_map {f : R[X]} (hf : f.Monic) (φ : R →+* S) :
    (f.map φ).discr = φ f.discr := by
  nontriviality S
  exact Polynomial.discr_map_of_natDegree_eq φ (hf.natDegree_map φ)





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Polynomial.Monic.prod_roots_eval_derivative [IsDomain R] {f : R[X]} (hf : f.Monic)
    (hs : f.Splits) : (f.roots.map fun a ↦ eval a f.derivative).prod =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr := by
  have key := resultant_eq_prod_eval f f.derivative (f.natDegree - 1)
    (natDegree_derivative_le f) hs
  rwa [hf.resultant_deriv, hf.leadingCoeff, one_pow, one_mul, eq_comm] at key




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem ChowlaAndTwinPrimeOverFqT.discr_prod_X_sub_C_of_isDomain [IsDomain R] {n : ℕ} (r : Fin n → R) :
    (∏ i, (X - C (r i))).discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  classical
  set f : R[X] := ∏ i, (X - C (r i)) with hfdef
  have hmon : f.Monic := monic_prod_X_sub_C r univ
  have hdeg : f.natDegree = n := by simp [hfdef]
  have hsplits : f.Splits := Splits.prod fun i _ ↦ Splits.X_sub_C (r i)

  have hfms : f = (Multiset.map (fun a ↦ X - C a) (univ.val.map r)).prod := by
    rw [hfdef, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hroots : f.roots = univ.val.map r := by
    rw [hfms, roots_multiset_prod_X_sub_C]



  have hderiv : ∀ i, eval (r i) f.derivative = ∏ j ∈ univ.erase i, (r i - r j) := by
    intro i
    have hmem : r i ∈ univ.val.map r :=
      Multiset.mem_map_of_mem r (Finset.mem_val.mpr (mem_univ i))
    have herase : (univ.val.map r).erase (r i) = (univ.erase i).val.map r := by
      rw [Finset.erase_val]
      conv_lhs => rw [← Multiset.cons_erase (Finset.mem_val.mpr (mem_univ i))]
      rw [Multiset.map_cons, Multiset.erase_cons_head]
    rw [hfms, eval_multiset_prod_X_sub_C_derivative hmem, herase, Finset.prod_eq_multiset_prod,
      Multiset.map_map]
    rfl

  have key := hmon.prod_roots_eval_derivative hsplits
  rw [hroots, Multiset.map_map, ← Finset.prod_eq_multiset_prod, eq_comm] at key
  simp only [Function.comp_apply, hderiv, ← Finset.compl_singleton] at key

  rw [← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag fun a b ↦ r b - r a] at key
  have hsign : ∀ i : Fin n, ∀ j ∈ Ioi i, (r i - r j) * (r j - r i) = -1 * (r i - r j) ^ 2 :=
    fun i j _ ↦ by ring
  rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl (hsign i), hdeg] at key
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum] at key
  have hcard : ∑ i : Fin n, #(Ioi i) = n * (n - 1) / 2 := by
    simp only [Fin.card_Ioi, Fin.sum_univ_eq_sum_range fun i ↦ n - 1 - i]
    rw [Finset.sum_range_reflect (fun i ↦ i) n, Finset.sum_range_id]
  rw [hcard] at key
  exact ((isUnit_one.neg.pow (n * (n - 1) / 2)).mul_right_injective key)






set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Polynomial.discr_prod_X_sub_C {n : ℕ} (r : Fin n → R) :
    (∏ i, (X - C (r i))).discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  set φ : MvPolynomial (Fin n) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) r with hφ
  have hmon : (∏ i, (X - C (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))).Monic :=
    monic_prod_X_sub_C _ _
  have hmap : (∏ i, (X - C (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))).map φ =
      ∏ i, (X - C (r i)) := by
    simp [Polynomial.map_prod, hφ]
  have key := hmon.discr_map φ
  rw [hmap] at key
  rw [key, ChowlaAndTwinPrimeOverFqT.discr_prod_X_sub_C_of_isDomain]
  simp only [map_prod, map_pow, map_sub, hφ, MvPolynomial.eval₂Hom_X']





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Polynomial.discr_prod_X_sub_C_eq_sq {n : ℕ} (r : Fin n → R) :
    (∏ i, (X - C (r i))).discr = (∏ i, ∏ j ∈ Ioi i, (r i - r j)) ^ 2 := by
  rw [Polynomial.discr_prod_X_sub_C, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_pow _ 2 _





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem Polynomial.Monic.discr_eq_prod_roots_sub_sq_of_splits {L : Type*}
    [CommRing L] [IsDomain L] [Algebra R L] {f : R[X]} (hf : f.Monic)
    (hs : (f.map (algebraMap R L)).Splits) {n : ℕ} {r : Fin n → L}
    (hr : (f.map (algebraMap R L)).roots = univ.val.map r) :
    algebraMap R L f.discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  have hfeq : f.map (algebraMap R L) = ∏ i, (X - C (r i)) := by
    rw [hs.eq_prod_roots_of_monic (hf.map _), hr, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [← hf.discr_map, hfeq, Polynomial.discr_prod_X_sub_C]







set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Polynomial.Monic.discr_eq_prod_roots_sub_sq {L : Type*} [CommRing L] [IsDomain L]
    [Algebra R L] {f : R[X]} (hf : f.Monic) {r : Fin f.natDegree → L}
    (hr : (f.map (algebraMap R L)).roots = univ.val.map r) :
    algebraMap R L f.discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  have hcard : (f.map (algebraMap R L)).roots.card = (f.map (algebraMap R L)).natDegree := by
    rw [hr, hf.natDegree_map]
    simp
  exact hf.discr_eq_prod_roots_sub_sq_of_splits (splits_iff_card_roots.mpr hcard) hr


section Numbering


variable {F : Type*} [CommRing F] {E : Type*} [CommRing E] [IsDomain E] [Algebra F E] {f : F[X]}




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Polynomial.Separable.roots_map_eq_map_numbering (hsep : f.Separable)
    (e : Fin f.natDegree ≃ f.rootSet E) :
    (f.map (algebraMap F E)).roots = Multiset.map (fun i ↦ ((e i : E))) univ.val := by
  have hmem : ∀ {a : E}, a ∈ (f.map (algebraMap F E)).roots ↔ a ∈ f.rootSet E := fun {_} ↦
    Polynomial.mem_aroots'.trans Polynomial.mem_rootSet'.symm
  refine (Multiset.Nodup.ext (nodup_roots hsep.map) ?_).mpr ?_
  · exact univ.nodup.map fun i j h ↦ e.injective (Subtype.ext h)
  · intro a
    simp only [Multiset.mem_map, Finset.mem_val, mem_univ, true_and]
    exact ⟨fun ha ↦ ⟨e.symm ⟨a, hmem.mp ha⟩, by simp⟩, fun ⟨i, hi⟩ ↦ hi ▸ hmem.mpr (e i).2⟩


end Numbering





section DiscrSqrt


section Domain


variable {F : Type*} [CommRing F] {E : Type*} [CommRing E] [IsDomain E] [Algebra F E] {f : F[X]}










set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def ChowlaAndTwinPrimeOverFqT.discrSqrt (e : Fin f.natDegree ≃ f.rootSet E) : E :=
  ∏ i, ∏ j ∈ Ioi i, ((e i : E) - (e j : E))



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ChowlaAndTwinPrimeOverFqT.discrSqrt_def (e : Fin f.natDegree ≃ f.rootSet E) :
    ChowlaAndTwinPrimeOverFqT.discrSqrt e = ∏ i, ∏ j ∈ Ioi i, ((e i : E) - (e j : E)) := (rfl)




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
@[simp]
theorem Polynomial.Monic.discrSqrt_sq (hf : f.Monic) (hsep : f.Separable)
    (e : Fin f.natDegree ≃ f.rootSet E) :
    ChowlaAndTwinPrimeOverFqT.discrSqrt e ^ 2 = algebraMap F E f.discr := by
  rw [hf.discr_eq_prod_roots_sub_sq (hsep.roots_map_eq_map_numbering e), ChowlaAndTwinPrimeOverFqT.discrSqrt_def,
    ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_pow _ _ _).symm




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
@[simp]
theorem ChowlaAndTwinPrimeOverFqT.discrSqrt_trans (e : Fin f.natDegree ≃ f.rootSet E) (π : Equiv.Perm (Fin f.natDegree)) :
    ChowlaAndTwinPrimeOverFqT.discrSqrt (π.trans e) = Equiv.Perm.sign π • ChowlaAndTwinPrimeOverFqT.discrSqrt e := by
  have h := π.prod_Ioi_comp_eq_sign_mul_prod
    (f := fun i j ↦ ((e i : E) - (e j : E))) fun i j ↦ (neg_sub _ _).symm
  simp only [ChowlaAndTwinPrimeOverFqT.discrSqrt_def, Equiv.trans_apply, h, Units.smul_def, zsmul_eq_mul]


end Domain


end DiscrSqrt



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ChowlaAndTwinPrimeOverFqT.discrSqrt_ne_zero {F E : Type*} [CommRing F] [CommRing E] [IsDomain E]
    [Algebra F E] {f : F[X]} (e : Fin f.natDegree ≃ f.rootSet E) :
    ChowlaAndTwinPrimeOverFqT.discrSqrt e ≠ 0 := by
  rw [ChowlaAndTwinPrimeOverFqT.discrSqrt_def]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  rw [sub_ne_zero]
  intro hij
  have : e i = e j := Subtype.ext hij
  exact (Finset.mem_Ioi.mp hj).ne (e.injective this)


section Galois


variable {F E : Type*} [Field F] [Field E] [Algebra F E] {f : F[X]}
variable [Fact ((f.map (algebraMap F E)).Splits)]


open scoped Classical in



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
@[simp]
theorem AlgEquiv.map_discrSqrt (ϕ : E ≃ₐ[F] E) (e : Fin f.natDegree ≃ f.rootSet E) :
    ϕ (ChowlaAndTwinPrimeOverFqT.discrSqrt e) =
      Equiv.Perm.sign (Gal.galActionHom f E (Gal.restrict f E ϕ)) • ChowlaAndTwinPrimeOverFqT.discrSqrt e := by


  obtain ⟨ρ, hcongr⟩ : ∃ ρ : Equiv.Perm (Fin f.natDegree),
      e.permCongr ρ = Gal.galActionHom f E (Gal.restrict f E ϕ) :=
    ⟨e.permCongr.symm _, Equiv.apply_symm_apply _ _⟩
  have key : ∀ i, ϕ ((e i : E)) = ((e (ρ i) : E)) := fun i ↦ by
    have h : Gal.galActionHom f E (Gal.restrict f E ϕ) (e i) = e (ρ i) := by
      rw [← hcongr]; simp
    rw [← Gal.restrict_smul ϕ (e i)]
    exact congrArg Subtype.val h
  have himage : ϕ (ChowlaAndTwinPrimeOverFqT.discrSqrt e)
      = ∏ i, ∏ j ∈ Finset.Ioi i, ((e (ρ i) : E) - (e (ρ j) : E)) := by
    simp only [ChowlaAndTwinPrimeOverFqT.discrSqrt_def, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Finset.prod_congr rfl fun j _ ↦ by rw [map_sub, key, key]
  have hrenumber : ChowlaAndTwinPrimeOverFqT.discrSqrt (ρ.trans e)
      = ∏ i, ∏ j ∈ Finset.Ioi i, ((e (ρ i) : E) - (e (ρ j) : E)) := by
    simp only [ChowlaAndTwinPrimeOverFqT.discrSqrt_def, Equiv.trans_apply]
  rw [himage, ← hrenumber, ChowlaAndTwinPrimeOverFqT.discrSqrt_trans, ← Equiv.Perm.sign_permCongr e ρ, hcongr]


end Galois


end
















namespace Polynomial


variable {F : Type*} [Field F] {f : F[X]}




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Monic.resultant_derivative_degree_bounds (hf : f.Monic) :
    f.resultant f.derivative f.natDegree (f.natDegree - 1) =
      f.resultant f.derivative := by
  conv_lhs =>
    rw [← Nat.add_sub_of_le (natDegree_derivative_le f)]
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hf.coeff_natDegree, one_pow, one_mul]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Monic.discr_eq_zero_iff_not_separable (hf : f.Monic) :
    f.discr = 0 ↔ ¬f.Separable := by
  have hres : f.resultant f.derivative =
      (-1 : F) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr :=
    hf.resultant_derivative_degree_bounds.symm.trans hf.resultant_deriv
  have hz : f.resultant f.derivative = 0 ↔ f.discr = 0 := by
    rw [hres, mul_eq_zero]
    simp
  rw [← hz, resultant_eq_zero_iff, separable_def]
  simp [hf.ne_zero]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Monic.discr_ne_zero_iff_separable (hf : f.Monic) :
    f.discr ≠ 0 ↔ f.Separable := by
  rw [ne_eq, hf.discr_eq_zero_iff_not_separable, not_not]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Monic.discr_eq_zero_iff_not_squarefree [PerfectField F] (hf : f.Monic) :
    f.discr = 0 ↔ ¬Squarefree f := by
  rw [hf.discr_eq_zero_iff_not_separable, PerfectField.separable_iff_squarefree]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Monic.discr_ne_zero_iff_squarefree [PerfectField F] (hf : f.Monic) :
    f.discr ≠ 0 ↔ Squarefree f := by
  rw [hf.discr_ne_zero_iff_separable, PerfectField.separable_iff_squarefree]


end Polynomial




























namespace ChowlaAndTwinPrimeOverFqT


open Polynomial UniqueFactorizationMonoid
open scoped Classical


variable {F : Type*} [Field F] [Fintype F]
variable (f : F[X]) (L : Type*) [Field L] [Algebra F L] [Finite L]
variable [Fact ((f.map (algebraMap F L)).Splits)]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def polynomialRootActionHom : Gal(L/F) →* Equiv.Perm (f.rootSet L) :=
  (Gal.galActionHom f L).comp (Gal.restrict f L)


omit [Fintype F] [Finite L] in

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
@[simp]
theorem polynomialRootActionHom_apply (g : Gal(L/F)) (x : f.rootSet L) :
    (polynomialRootActionHom f L g x : L) = g (x : L) :=
  Gal.galActionHom_restrict f L g x



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def frobeniusRootPerm : Equiv.Perm (f.rootSet L) :=
  polynomialRootActionHom f L (FiniteField.frobeniusAlgEquivOfAlgebraic F L)



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
@[simp]
theorem frobeniusRootPerm_apply (x : f.rootSet L) :
    (frobeniusRootPerm f L x : L) = (x : L) ^ Fintype.card F := by
  rw [frobeniusRootPerm, polynomialRootActionHom_apply,
    FiniteField.frobeniusAlgEquivOfAlgebraic_apply]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem frobeniusRootPerm_pow_apply (n : ℕ) (x : f.rootSet L) :
    ((frobeniusRootPerm f L ^ n) x : L) =
      (FiniteField.frobeniusAlgEquivOfAlgebraic F L ^ n) (x : L) := by
  change (((polynomialRootActionHom f L) (FiniteField.frobeniusAlgEquivOfAlgebraic F L) ^ n) x : L) = _
  rw [← map_pow, polynomialRootActionHom_apply]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem frobeniusRootPerm_sameCycle_iff {x y : f.rootSet L} :
    (frobeniusRootPerm f L).SameCycle x y ↔ minpoly F (x : L) = minpoly F (y : L) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    have he : (FiniteField.frobeniusAlgEquivOfAlgebraic F L ^ n) (x : L) = (y : L) := by
      simpa only [frobeniusRootPerm_pow_apply] using congrArg Subtype.val hn
    have hm := minpoly.algEquiv_eq (FiniteField.frobeniusAlgEquivOfAlgebraic F L ^ n) (x : L)
    rw [he] at hm
    exact hm.symm
  · intro h
    obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit L).mp h.symm
    obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F L).2 g
    have he : (frobeniusRootPerm f L ^ n.val) x = y := by
      apply Subtype.ext
      rw [frobeniusRootPerm_pow_apply]
      exact (congrArg (fun σ : Gal(L/F) ↦ σ (x : L)) hn).trans hg
    exact ⟨(n.val : ℤ), by simpa only [zpow_natCast] using he⟩


omit [Fintype F] [Finite L] in

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_root_minpoly_eq_normalizedFactor (hf : f ≠ 0)
    (P : ↥((normalizedFactors f).toFinset)) :
    ∃ x : f.rootSet L, minpoly F (x : L) = (P : F[X]) := by
  classical
  have hp := (Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp P.prop)
  have hsplits : ((P : F[X]).map (algebraMap F L)).Splits :=
    (Fact.out (p := ((f.map (algebraMap F L)).Splits))).of_dvd
      (by simpa using hf) (Polynomial.map_dvd _ hp.2.2)
  have hdeg : ((P : F[X]).map (algebraMap F L)).natDegree ≠ 0 := by
    rw [natDegree_map]
    exact hp.1.natDegree_pos.ne'
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (hsplits.roots_ne_zero hdeg)
  have hzP : aeval z (P : F[X]) = 0 := by
    rw [aeval_def, ← eval_map]
    exact (mem_roots (hp.2.1.map (algebraMap F L)).ne_zero).mp hz
  refine ⟨⟨z, mem_rootSet.mpr ⟨hf, aeval_eq_zero_of_dvd_aeval_eq_zero hp.2.2 hzP⟩⟩, ?_⟩
  exact (minpoly.eq_of_irreducible_of_monic hp.1 hzP hp.2.1).symm



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
noncomputable def frobeniusCyclesEquivFactors (hf : f ≠ 0) :
    Quotient (Equiv.Perm.SameCycle.setoid (frobeniusRootPerm f L)) ≃
      ↥((normalizedFactors f).toFinset) := by
  classical
  refine Equiv.ofBijective (Quotient.lift
    (fun x : f.rootSet L ↦ (⟨minpoly F (x : L), ?_⟩ : ↥((normalizedFactors f).toFinset)))
    (fun x y hxy ↦ Subtype.ext ((frobeniusRootPerm_sameCycle_iff f L).mp hxy))) ?_
  · apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_normalizedFactors_iff hf).mpr
    have hint : IsIntegral F (x : L) := (isAlgebraic_of_mem_rootSet x.prop).isIntegral
    exact ⟨minpoly.irreducible hint, minpoly.monic hint,
      minpoly.dvd F _ (aeval_eq_zero_of_mem_rootSet x.prop)⟩
  · constructor
    · intro a b
      refine Quotient.inductionOn₂ a b (fun x y hxy ↦ ?_)
      exact Quotient.sound ((frobeniusRootPerm_sameCycle_iff f L).mpr (Subtype.ext_iff.mp hxy))
    · intro P
      obtain ⟨x, hx⟩ := exists_root_minpoly_eq_normalizedFactor f L hf P
      exact ⟨Quotient.mk _ x, Subtype.ext hx⟩



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_frobeniusCycles (hf : f ≠ 0) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (frobeniusRootPerm f L))) =
      (normalizedFactors f).toFinset.card := by
  rw [Nat.card_congr (frobeniusCyclesEquivFactors f L hf), Nat.card_eq_fintype_card,
    Fintype.card_coe]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_frobeniusCycles_of_separable (hf : f ≠ 0) (hsep : f.Separable) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (frobeniusRootPerm f L))) =
      (normalizedFactors f).card := by
  rw [card_frobeniusCycles f L hf]
  exact Multiset.toFinset_card_of_nodup
    ((squarefree_iff_nodup_normalizedFactors hf).mp hsep.squarefree)


end ChowlaAndTwinPrimeOverFqT





















namespace ChowlaAndTwinPrimeOverFqT


open Equiv Equiv.Perm


variable {α : Type*} [Fintype α] [DecidableEq α]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_sameCycle_quotient (σ : Perm α) :
    Nat.card (Quotient (SameCycle.setoid σ)) =
      σ.cycleFactorsFinset.card + Nat.card (Function.fixedPoints (σ : α → α)) := by
  classical
  let C := {c : Perm α // c ∈ σ.cycleFactorsFinset}
  let X := Function.fixedPoints (σ : α → α)
  choose b hb using fun c : C ↦ (mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support
  have hbσ (c : C) : σ (b c) ≠ b c :=
    mem_support.mp (mem_cycleFactorsFinset_support_le c.prop (hb c))
  have hbcycle (c : C) : σ.cycleOf (b c) = (c : Perm α) :=
    (cycle_is_cycleOf (hb c) c.prop).symm
  let φ : C ⊕ X → Quotient (SameCycle.setoid σ) :=
    Sum.elim (fun c ↦ Quotient.mk _ (b c)) (fun x ↦ Quotient.mk _ (x : α))
  have hinj : Function.Injective φ := by
    rintro (c | x) (d | y) h
    · have he := (Quotient.exact h).cycleOf_eq
      rw [hbcycle, hbcycle] at he
      exact congrArg Sum.inl (Subtype.ext he)
    · have he := (Quotient.exact h).eq_of_right y.prop
      exfalso
      exact hbσ c (by rw [he]; exact y.prop)
    · have he := (Quotient.exact h.symm).eq_of_right x.prop
      exfalso
      exact hbσ d (by rw [he]; exact x.prop)
    · exact congrArg Sum.inr (Subtype.ext ((Quotient.exact h).eq_of_left x.prop))
  have hsurj : Function.Surjective φ := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      by_cases hx : σ x = x
      · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
      · let c : C := ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr
          (mem_support.mpr hx)⟩
        refine ⟨Sum.inl c, Quotient.sound ?_⟩
        exact ((mem_support_cycleOf_iff' hx).mp (hb c)).symm
  calc
    Nat.card (Quotient (SameCycle.setoid σ)) = Nat.card (C ⊕ X) :=
      (Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)).symm
    _ = σ.cycleFactorsFinset.card + Nat.card (Function.fixedPoints (σ : α → α)) := by
      simp [Nat.card_eq_fintype_card, C, X]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_sameCycle_quotient_eq_cycleType (σ : Perm α) :
    Nat.card (Quotient (SameCycle.setoid σ)) =
      σ.cycleType.card + (Nat.card α - σ.cycleType.sum) := by
  rw [card_sameCycle_quotient, Nat.card_eq_fintype_card, σ.card_fixedPoints]
  simp [σ.cycleType_def, Nat.card_eq_fintype_card]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sign_mul_neg_one_pow_card_sameCycle (σ : Perm α) :
    sign σ * (-1 : ℤˣ) ^ Nat.card (Quotient (SameCycle.setoid σ)) =
      (-1 : ℤˣ) ^ Nat.card α := by
  rw [sign_of_cycleType, card_sameCycle_quotient_eq_cycleType, ← pow_add]
  have hsum : σ.cycleType.sum ≤ Nat.card α := by
    simpa only [Nat.card_eq_fintype_card] using sum_cycleType_le σ
  have he : σ.cycleType.sum + σ.cycleType.card +
      (σ.cycleType.card + (Nat.card α - σ.cycleType.sum)) =
      Nat.card α + 2 * σ.cycleType.card := by omega
  rw [he, pow_add, pow_mul]
  simp



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sign_int_mul_neg_one_pow_card_sameCycle (σ : Perm α) :
    (sign σ : ℤ) * (-1 : ℤ) ^ Nat.card (Quotient (SameCycle.setoid σ)) =
      (-1 : ℤ) ^ Nat.card α := by
  have h := congrArg (fun u : ℤˣ ↦ (u : ℤ)) (sign_mul_neg_one_pow_card_sameCycle σ)
  simpa using h




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sign_eq_neg_one_pow_card_sub_card_sameCycle (σ : Perm α) :
    sign σ = (-1 : ℤˣ) ^
      (Nat.card α - Nat.card (Quotient (SameCycle.setoid σ))) := by
  have hle : Nat.card (Quotient (SameCycle.setoid σ)) ≤ Nat.card α :=
    Nat.card_le_card_of_surjective (Quotient.mk (SameCycle.setoid σ)) Quotient.mk_surjective
  have hpow : (-1 : ℤˣ) ^ (Nat.card α - Nat.card (Quotient (SameCycle.setoid σ))) *
      (-1 : ℤˣ) ^ Nat.card (Quotient (SameCycle.setoid σ)) = (-1 : ℤˣ) ^ Nat.card α := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  exact mul_right_cancel ((sign_mul_neg_one_pow_card_sameCycle σ).trans hpow.symm)


end ChowlaAndTwinPrimeOverFqT
















namespace ChowlaAndTwinPrimeOverFqT


open scoped Classical


variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pow_card_eq_quadraticChar_mul (hF : ringChar F ≠ 2) {a : F} {x : L}
    (hx : x ^ 2 = algebraMap F L a) :
    x ^ Fintype.card F = (quadraticChar F a : L) * x := by
  have hcard : Fintype.card F = 2 * (Fintype.card F / 2) + 1 := by
    have := FiniteField.odd_card_of_char_ne_two hF
    omega
  have heuler : (quadraticChar F a : L) = (algebraMap F L a) ^ (Fintype.card F / 2) := by
    simpa only [map_intCast, map_pow] using
      congrArg (algebraMap F L) (quadraticChar_eq_pow_of_char_ne_two' hF a)
  calc
    x ^ Fintype.card F = x ^ (2 * (Fintype.card F / 2) + 1) := congrArg (x ^ ·) hcard
    _ = (x ^ 2) ^ (Fintype.card F / 2) * x := by rw [pow_add, pow_mul, pow_one]
    _ = (quadraticChar F a : L) * x := by rw [hx, ← heuler]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem frobenius_eq_quadraticChar_mul [Algebra.IsAlgebraic F L]
    (hF : ringChar F ≠ 2) {a : F} {x : L} (hx : x ^ 2 = algebraMap F L a) :
    FiniteField.frobeniusAlgEquivOfAlgebraic F L x = (quadraticChar F a : L) * x := by
  rw [FiniteField.frobeniusAlgEquivOfAlgebraic_apply]
  exact pow_card_eq_quadraticChar_mul hF hx


omit [Fintype F] in


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem int_sign_eq_of_cast_eq (hF : ringChar F ≠ 2) {z : ℤ} (hz : z ^ 2 = 1)
    (u : ℤˣ) (hcast : (z : F) = ((u : ℤ) : F)) : z = (u : ℤ) := by
  rcases sq_eq_one_iff.mp hz with hz | hz
  · rcases Int.units_eq_one_or u with hu | hu
    · simp [hz, hu]
    · have hbad : (1 : F) = -1 := by simpa [hz, hu] using hcast
      exact False.elim ((Ring.neg_one_ne_one_of_char_ne_two hF) hbad.symm)
  · rcases Int.units_eq_one_or u with hu | hu
    · have hbad : (-1 : F) = 1 := by simpa [hz, hu] using hcast
      exact False.elim ((Ring.neg_one_ne_one_of_char_ne_two hF) hbad)
    · simp [hz, hu]




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem quadraticChar_eq_of_frobenius_eq_mul [Algebra.IsAlgebraic F L]
    (hF : ringChar F ≠ 2) {a : F} {x : L} (hx : x ^ 2 = algebraMap F L a)
    (hx0 : x ≠ 0) (u : ℤˣ)
    (hu : FiniteField.frobeniusAlgEquivOfAlgebraic F L x = ((u : ℤ) : L) * x) :
    quadraticChar F a = (u : ℤ) := by
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, map_zero] at hx
    exact (pow_ne_zero 2 hx0) hx
  have hc : (quadraticChar F a : L) = ((u : ℤ) : L) :=
    mul_right_cancel₀ hx0 ((frobenius_eq_quadraticChar_mul hF hx).symm.trans hu)
  have hcF : (quadraticChar F a : F) = ((u : ℤ) : F) := by
    apply (algebraMap F L).injective
    simpa only [map_intCast] using hc
  exact int_sign_eq_of_cast_eq hF (quadraticChar_sq_one ha) u hcF



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem quadraticChar_eq_of_frobenius_eq_smul [Algebra.IsAlgebraic F L]
    (hF : ringChar F ≠ 2) {a : F} {x : L} (hx : x ^ 2 = algebraMap F L a)
    (hx0 : x ≠ 0) (u : ℤˣ)
    (hu : FiniteField.frobeniusAlgEquivOfAlgebraic F L x = u • x) :
    quadraticChar F a = (u : ℤ) := by
  apply quadraticChar_eq_of_frobenius_eq_mul hF hx hx0 u
  simpa only [Units.smul_def, zsmul_eq_mul] using hu


end ChowlaAndTwinPrimeOverFqT





















namespace ChowlaAndTwinPrimeOverFqT


open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial


variable {F : Type*} [Field F] [Fintype F]



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pellet_of_separable (hF : ringChar F ≠ 2) {f : F[X]}
    (hf : f.Monic) (hsep : f.Separable) :
    moebius f = (-1 : ℤ)^f.natDegree * quadraticChar F f.discr := by
  let L := f.SplittingField
  have hs : (f.map (algebraMap F L)).Splits := Polynomial.SplittingField.splits f
  let : Fact ((f.map (algebraMap F L)).Splits) := ⟨hs⟩
  have hcard : Fintype.card (f.rootSet L) = f.natDegree :=
    Polynomial.card_rootSet_eq_natDegree hsep hs
  let e : Fin f.natDegree ≃ f.rootSet L := (Fintype.equivFinOfCardEq hcard).symm
  let σ := frobeniusRootPerm f L
  let u : ℤˣ := Equiv.Perm.sign σ
  have hact : FiniteField.frobeniusAlgEquivOfAlgebraic F L (discrSqrt e) = u • discrSqrt e := by
    simpa only [u, σ, frobeniusRootPerm, polynomialRootActionHom, MonoidHom.comp_apply] using
      (FiniteField.frobeniusAlgEquivOfAlgebraic F L).map_discrSqrt e
  have hχ : quadraticChar F f.discr = (u : ℤ) :=
    quadraticChar_eq_of_frobenius_eq_smul hF (hf.discrSqrt_sq hsep e)
      (discrSqrt_ne_zero e) u hact
  have hsign : (u : ℤ)*(-1 : ℤ)^(normalizedFactors f).card = (-1 : ℤ)^f.natDegree := by
    have h := sign_int_mul_neg_one_pow_card_sameCycle σ
    rw [card_frobeniusCycles_of_separable f L hf.ne_zero hsep,
      Nat.card_eq_fintype_card, hcard] at h
    exact h
  have hμ : moebius f = (-1 : ℤ)^(normalizedFactors f).card := by
    simpa only [normalizedFactors, Multiset.card_map] using hsep.squarefree.moebius_eq
  have hu : (u : ℤ)*(u : ℤ) = 1 := by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  rw [hμ, hχ]
  calc
    (-1 : ℤ)^(normalizedFactors f).card =
        ((u : ℤ)*(u : ℤ))*(-1 : ℤ)^(normalizedFactors f).card := by rw [hu, one_mul]
    _ = (u : ℤ)*((u : ℤ)*(-1 : ℤ)^(normalizedFactors f).card) := mul_assoc _ _ _
    _ = (u : ℤ)*(-1 : ℤ)^f.natDegree := by rw [hsign]
    _ = _ := mul_comm _ _



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pellet_formula (hF : ringChar F ≠ 2) {f : F[X]} (hf : f.Monic) :
    moebius f = (-1 : ℤ)^f.natDegree * quadraticChar F f.discr := by
  by_cases hsq : Squarefree f
  · exact pellet_of_separable hF hf (PerfectField.separable_iff_squarefree.mpr hsq)
  · rw [moebius_of_not_squarefree hsq,
      hf.discr_eq_zero_iff_not_squarefree.mpr hsq, quadraticChar_zero, mul_zero]


end ChowlaAndTwinPrimeOverFqT


























open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial


namespace PolynomialGoldbach


noncomputable section





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ringChar_ne_two_of_odd_card {F : Type} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro h2
  have : CharP F 2 := h2 ▸ ringChar.charP F
  obtain ⟨k, _, hk⟩ := FiniteField.card F 2
  have heven : Even (Fintype.card F) := by
    rw [hk]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero k)
    rw [hm]
    exact ⟨2 ^ m, by rw [pow_succ, mul_two]⟩
  exact (Nat.not_even_iff_odd.mpr hodd) heven


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem card_primeDivisors_eq_card_normalizedFactors {F : Type} [Field F] [Fintype F]
    {f : Polynomial F} (hf : f ≠ 0) (hsq : Squarefree f) :
    (primeDivisors f).card = (normalizedFactors f).card := by
  have hnodup : (normalizedFactors f).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hf).mp hsq
  rw [← Multiset.toFinset_card_of_nodup hnodup]
  apply congrArg Finset.card
  ext p
  rw [mem_primeDivisors hf, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf]
  constructor
  · rintro ⟨hp_monic, hp_irr, hp_dvd⟩
    exact ⟨hp_irr, hp_monic, hp_dvd⟩
  · rintro ⟨hp_irr, hp_monic, hp_dvd⟩
    exact ⟨hp_monic, hp_irr, hp_dvd⟩


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem polyMu_eq_moebius_of_monic {F : Type} [Field F] [Fintype F]
    {f : Polynomial F} (hf : f.Monic) :
    polyMu f = (UniqueFactorizationMonoid.moebius f : ℝ) := by
  unfold polyMu
  by_cases hsq : Squarefree f
  · rw [if_pos ⟨hf, hsq⟩]
    have hμ : UniqueFactorizationMonoid.moebius f = (-1 : ℤ) ^ (normalizedFactors f).card := by
      simpa only [normalizedFactors, Multiset.card_map] using hsq.moebius_eq
    rw [hμ, card_primeDivisors_eq_card_normalizedFactors hf.ne_zero hsq]
    push_cast
    rfl
  · rw [if_neg (by tauto)]
    rw [UniqueFactorizationMonoid.moebius_of_not_squarefree hsq]
    simp





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem polyMu_eq_pellet {F : Type} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {f : Polynomial F} (hf : f.Monic) :
    polyMu f = (-1 : ℝ) ^ f.natDegree * (quadraticChar F f.discr : ℝ) := by
  rw [polyMu_eq_moebius_of_monic hf]
  have hpel := ChowlaAndTwinPrimeOverFqT.pellet_formula (ringChar_ne_two_of_odd_card hodd) hf
  rw [hpel]
  push_cast
  rfl


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem polyMu_eq_zero_of_not_monic {F : Type} [Field F] [Fintype F]
    {f : Polynomial F} (hf : ¬ f.Monic) : polyMu f = 0 := by
  unfold polyMu
  exact if_neg (fun h => hf h.1)





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem degree_mul_lt_of_mem_polyDegLt {F : Type} [Field F] [Fintype F]
    {a b w : Polynomial F} {L : ℕ}
    (hdeg : a.natDegree + L ≤ b.natDegree) (hw : w ∈ polyDegLt F L) (haw : a * w ≠ 0) :
    (a * w).degree < b.degree := by
  have hw_deg : w.degree < (L : WithBot ℕ) := (mem_polyDegLt w).mp hw
  have ha0 : a ≠ 0 := left_ne_zero_of_mul haw
  have hw0 : w ≠ 0 := right_ne_zero_of_mul haw
  have hw_nat : w.natDegree < L := by
    rw [degree_eq_natDegree hw0] at hw_deg
    exact WithBot.coe_lt_coe.mp hw_deg
  have hb0 : b ≠ 0 := by
    intro hb
    subst hb
    simp only [natDegree_zero] at hdeg
    omega
  rw [degree_mul, degree_eq_natDegree ha0, degree_eq_natDegree hw0, degree_eq_natDegree hb0,
    ← Nat.cast_add]
  exact WithBot.coe_lt_coe.mpr (show a.natDegree + w.natDegree < b.natDegree by omega)


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem natDegree_affine_eq {F : Type} [Field F] [Fintype F]
    {a b w : Polynomial F} {L : ℕ}
    (hdeg : a.natDegree + L ≤ b.natDegree) (hw : w ∈ polyDegLt F L) :
    (a * w + b).natDegree = b.natDegree := by
  by_cases haw : a * w = 0
  · simp [haw]
  · have hlt := degree_mul_lt_of_mem_polyDegLt hdeg hw haw
    rw [add_comm, natDegree_add_eq_left_of_degree_lt hlt]


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem leadingCoeff_affine_eq {F : Type} [Field F] [Fintype F]
    {a b w : Polynomial F} {L : ℕ}
    (hdeg : a.natDegree + L ≤ b.natDegree) (hw : w ∈ polyDegLt F L) :
    (a * w + b).leadingCoeff = b.leadingCoeff := by
  by_cases haw : a * w = 0
  · simp [haw]
  · exact leadingCoeff_add_of_degree_lt (degree_mul_lt_of_mem_polyDegLt hdeg hw haw)


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem monic_affine_iff {F : Type} [Field F] [Fintype F]
    {a b w : Polynomial F} {L : ℕ}
    (hdeg : a.natDegree + L ≤ b.natDegree) (hw : w ∈ polyDegLt F L) :
    (a * w + b).Monic ↔ b.Monic := by
  simp only [Polynomial.Monic, leadingCoeff_affine_eq hdeg hw]




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem isCoprime_affine_iff_of_det {F : Type} [Field F]
    {a₁ b₁ a₂ b₂ D : Polynomial F}
    (hdet : a₁ * b₂ - a₂ * b₁ = D) (hcop : IsCoprime (a₁ * a₂) D) (w : Polynomial F) :
    IsCoprime (a₁ * w + b₁) D ↔ IsCoprime (a₂ * w + b₂) D := by
  have ha₁ : IsCoprime a₁ D := hcop.of_mul_left_left
  have ha₂ : IsCoprime a₂ D := hcop.of_mul_left_right
  have hid : a₁ * (a₂ * w + b₂) - a₂ * (a₁ * w + b₁) = D := by
    linear_combination hdet
  constructor
  · intro h1
    obtain ⟨u, v, huv⟩ := ha₂.mul_left h1
    have h3 : IsCoprime (a₁ * (a₂ * w + b₂)) D := ⟨u, v - u, by linear_combination huv + u * hid⟩
    exact h3.of_mul_left_right
  · intro h2
    obtain ⟨u, v, huv⟩ := ha₁.mul_left h2
    have h3 : IsCoprime (a₂ * (a₁ * w + b₁)) D := ⟨u, v + u, by linear_combination huv - u * hid⟩
    exact h3.of_mul_left_right




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem isCoprime_affine_pair_of_det {F : Type} [Field F]
    {a₁ b₁ a₂ b₂ D : Polynomial F}
    (hdet : a₁ * b₂ - a₂ * b₁ = D) (w : Polynomial F)
    (h1 : IsCoprime (a₁ * w + b₁) D) :
    IsCoprime (a₁ * w + b₁) (a₂ * w + b₂) := by
  obtain ⟨u, v, huv⟩ := h1
  refine ⟨u - v * a₂, v * a₁, ?_⟩
  linear_combination huv + v * hdet





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem abs_sum_polyMu_affine_eq_discr {F : Type} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {D a₁ b₁ : Polynomial F} {L : ℕ}
    (hb₁ : b₁.Monic) (hdeg : a₁.natDegree + L ≤ b₁.natDegree) :
    |∑ w ∈ polyDegLt F L,
      if IsCoprime (a₁ * w + b₁) D then polyMu (a₁ * w + b₁) else 0| =
    |∑ w ∈ polyDegLt F L,
      if IsCoprime (a₁ * w + b₁) D then
        (quadraticChar F (a₁ * w + b₁).discr : ℝ) else 0| := by
  have hsum :
      (∑ w ∈ polyDegLt F L,
        if IsCoprime (a₁ * w + b₁) D then polyMu (a₁ * w + b₁) else 0) =
      (-1 : ℝ) ^ b₁.natDegree *
      (∑ w ∈ polyDegLt F L,
        if IsCoprime (a₁ * w + b₁) D then
          (quadraticChar F (a₁ * w + b₁).discr : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    split_ifs
    · rw [polyMu_eq_pellet hodd ((monic_affine_iff hdeg hw).mpr hb₁),
        natDegree_affine_eq hdeg hw]
    · simp
  rw [hsum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem abs_sum_polyMu_affine_pair_eq_discr {F : Type} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {D a₁ b₁ a₂ b₂ : Polynomial F} {L : ℕ}
    (hb₁ : b₁.Monic) (hb₂ : b₂.Monic)
    (hdeg₁ : a₁.natDegree + L ≤ b₁.natDegree) (hdeg₂ : a₂.natDegree + L ≤ b₂.natDegree)
    (hdet : a₁ * b₂ - a₂ * b₁ = D) (hcop : IsCoprime (a₁ * a₂) D) :
    |∑ w ∈ polyDegLt F L,
      if IsCoprime (a₁ * w + b₁) D ∧ IsCoprime (a₂ * w + b₂) D then
        polyMu (a₁ * w + b₁) * polyMu (a₂ * w + b₂) else 0| =
    |∑ w ∈ polyDegLt F L,
      if IsCoprime (a₁ * w + b₁) D then
        (quadraticChar F ((a₁ * w + b₁).discr * (a₂ * w + b₂).discr) : ℝ) else 0| := by
  have hsum :
      (∑ w ∈ polyDegLt F L,
        if IsCoprime (a₁ * w + b₁) D ∧ IsCoprime (a₂ * w + b₂) D then
          polyMu (a₁ * w + b₁) * polyMu (a₂ * w + b₂) else 0) =
      (-1 : ℝ) ^ (b₁.natDegree + b₂.natDegree) *
      (∑ w ∈ polyDegLt F L,
        if IsCoprime (a₁ * w + b₁) D then
          (quadraticChar F ((a₁ * w + b₁).discr * (a₂ * w + b₂).discr) : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    have hiff := isCoprime_affine_iff_of_det hdet hcop w
    by_cases h1 : IsCoprime (a₁ * w + b₁) D
    · have h2 : IsCoprime (a₂ * w + b₂) D := hiff.mp h1
      simp only [h1, h2, and_self, ↓reduceIte]
      rw [polyMu_eq_pellet hodd ((monic_affine_iff hdeg₁ hw).mpr hb₁),
        polyMu_eq_pellet hodd ((monic_affine_iff hdeg₂ hw).mpr hb₂),
        natDegree_affine_eq hdeg₁ hw, natDegree_affine_eq hdeg₂ hw,
        map_mul, Int.cast_mul, pow_add]
      ring
    · simp only [h1, false_and, ↓reduceIte, mul_zero]
  rw [hsum, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def DiscriminantCharSumEstimate : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], let q := Fintype.card F
  Odd q → 10^200 < q →
  ∀ (D : Polynomial F) (L : ℕ) (a₁ b₁ : Polynomial F),
    13 ≤ L → D ≠ 0 → a₁ ≠ 0 → b₁.Monic → IsCoprime a₁ b₁ →
    a₁.natDegree + L ≤ b₁.natDegree →
    (|∑ w ∈ polyDegLt F L,
        if IsCoprime (a₁ * w + b₁) D then
          (quadraticChar F (a₁ * w + b₁).discr : ℝ) else 0| ≤
      (10 : ℝ) ^ (L + 2 * b₁.natDegree + D.natDegree + 1) *
        (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3)) ∧
    (∀ (a₂ b₂ : Polynomial F),
      a₂ ≠ 0 → b₂.Monic → IsCoprime a₁ a₂ → IsCoprime (a₁ * a₂) D →
      a₁ * b₂ - a₂ * b₁ = D →
      a₂.natDegree + L ≤ b₂.natDegree →
      |∑ w ∈ polyDegLt F L,
        if IsCoprime (a₁ * w + b₁) D then
          (quadraticChar F ((a₁ * w + b₁).discr * (a₂ * w + b₂).discr) : ℝ) else 0| ≤
      (10 : ℝ) ^ (L + 2 * (b₁.natDegree + b₂.natDegree) + D.natDegree + 1) *
        (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3))



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affineMobiusEstimate_of_discrCharSum (hD : DiscriminantCharSumEstimate) :
    AffineMobiusEstimate := by
  intro F _ _ q hodd hq D L a₁ b₁ hD0 ha₁ hcop₁ hdeg₁
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  constructor
  · by_cases hL : L ≤ 12
    · have hcard : (polyDegLt F L).card = q ^ L := card_polyDegLt (F := F) L
      calc |∑ w ∈ polyDegLt F L,
              if IsCoprime (a₁ * w + b₁) D then polyMu (a₁ * w + b₁) else 0|
          ≤ ∑ w ∈ polyDegLt F L,
              |if IsCoprime (a₁ * w + b₁) D then polyMu (a₁ * w + b₁) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w ∈ polyDegLt F L, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro w _
            split_ifs
            · exact abs_polyMu_le_one _
            · simp
        _ = (q : ℝ) ^ L := by simp [hcard]
        _ ≤ 1 * (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3) := by
            rw [one_mul, ← Real.rpow_natCast]
            apply Real.rpow_le_rpow_of_exponent_le hq1
            have hLR : (L : ℝ) ≤ 12 := by exact_mod_cast hL
            linarith
        _ ≤ (10 : ℝ) ^ (L + 2 * b₁.natDegree + D.natDegree + 1) *
              (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3) := by
            gcongr
            exact one_le_pow₀ (by norm_num)
    · by_cases hb₁ : b₁.Monic
      · rw [abs_sum_polyMu_affine_eq_discr hodd hb₁ hdeg₁]
        exact (hD F hodd hq D L a₁ b₁ (by omega) hD0 ha₁ hb₁ hcop₁ hdeg₁).1
      · have hzero : (∑ w ∈ polyDegLt F L,
            if IsCoprime (a₁ * w + b₁) D then polyMu (a₁ * w + b₁) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro w hw
          split_ifs
          · exact polyMu_eq_zero_of_not_monic (fun h => hb₁ ((monic_affine_iff hdeg₁ hw).mp h))
          · rfl
        rw [hzero, abs_zero]
        positivity
  · intro a₂ b₂ ha₂ hcop12 hcopD hdet hdeg₂
    by_cases hL : L ≤ 12
    · have hcard : (polyDegLt F L).card = q ^ L := card_polyDegLt (F := F) L
      calc |∑ w ∈ polyDegLt F L,
              if IsCoprime (a₁ * w + b₁) D ∧ IsCoprime (a₂ * w + b₂) D then
                polyMu (a₁ * w + b₁) * polyMu (a₂ * w + b₂) else 0|
          ≤ ∑ w ∈ polyDegLt F L,
              |if IsCoprime (a₁ * w + b₁) D ∧ IsCoprime (a₂ * w + b₂) D then
                polyMu (a₁ * w + b₁) * polyMu (a₂ * w + b₂) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w ∈ polyDegLt F L, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro w _
            split_ifs
            · rw [abs_mul]
              calc |polyMu (a₁ * w + b₁)| * |polyMu (a₂ * w + b₂)|
                  ≤ 1 * 1 := mul_le_mul (abs_polyMu_le_one _) (abs_polyMu_le_one _)
                      (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            · simp
        _ = (q : ℝ) ^ L := by simp [hcard]
        _ ≤ 1 * (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3) := by
            rw [one_mul, ← Real.rpow_natCast]
            apply Real.rpow_le_rpow_of_exponent_le hq1
            have hLR : (L : ℝ) ≤ 12 := by exact_mod_cast hL
            linarith
        _ ≤ (10 : ℝ) ^ (L + 2 * (b₁.natDegree + b₂.natDegree) + D.natDegree + 1) *
              (q : ℝ) ^ ((3 : ℝ) * L / 4 + 3) := by
            gcongr
            exact one_le_pow₀ (by norm_num)
    · by_cases hb : b₁.Monic ∧ b₂.Monic
      · rw [abs_sum_polyMu_affine_pair_eq_discr hodd hb.1 hb.2 hdeg₁ hdeg₂ hdet hcopD]
        exact (hD F hodd hq D L a₁ b₁ (by omega) hD0 ha₁ hb.1 hcop₁ hdeg₁).2
          a₂ b₂ ha₂ hb.2 hcop12 hcopD hdet hdeg₂
      · have hzero : (∑ w ∈ polyDegLt F L,
            if IsCoprime (a₁ * w + b₁) D ∧ IsCoprime (a₂ * w + b₂) D then
              polyMu (a₁ * w + b₁) * polyMu (a₂ * w + b₂) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro w hw
          split_ifs
          · rcases not_and_or.mp hb with hb₁ | hb₂
            · rw [polyMu_eq_zero_of_not_monic (fun h => hb₁ ((monic_affine_iff hdeg₁ hw).mp h)),
                zero_mul]
            · rw [polyMu_eq_zero_of_not_monic (fun h => hb₂ ((monic_affine_iff hdeg₂ hw).mp h)),
                mul_zero]
          · rfl
        rw [hzero, abs_zero]
        positivity






set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem hyperplane_excision_saddle_identity {u₀ : ℝ} (hu₀ : 0 < u₀) (hu₁ : u₀ < 1) :
    let v₀ : ℝ := 1 / (1 + 2 * u₀)
    (u₀ + v₀ + 2 * u₀ * v₀) / ((1 - u₀ * v₀) * v₀) = (1 + 2 * u₀) ^ 2 := by
  dsimp only
  have h1 : 1 + 2 * u₀ ≠ 0 := by linarith
  have h2 : 1 + u₀ ≠ 0 := by linarith
  have h3 : 1 - u₀ * (1 / (1 + 2 * u₀)) = (1 + u₀) / (1 + 2 * u₀) := by
    field_simp; ring
  rw [h3]
  field_simp
  ring






set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem bihom_betti_bound_le_ten_pow (L b_bez n_sum e_rad degD : ℕ)
    (hL : 1 ≤ L) (hn : 2 ≤ n_sum) (hb : b_bez ≤ 2 * n_sum) (he : e_rad ≤ degD) :
    ((9 : ℝ) + (2 * (L : ℝ) - 1) * (b_bez : ℝ) + 3 * (L : ℝ) ^ 4) *
      (5 : ℝ) ^ L * ((7 : ℝ) / 5) ^ (2 * b_bez) * ((6 : ℝ) / 5) ^ e_rad ≤
    (10 : ℝ) ^ (L + 2 * n_sum + degD + 1) := by

  have hpoly : (9 : ℝ) + (2 * (L : ℝ) - 1) * (b_bez : ℝ) + 3 * (L : ℝ) ^ 4 ≤
      10 * (2 : ℝ) ^ L * (2 : ℝ) ^ (2 * n_sum) := by
    have hL4 : (L : ℝ) ^ 4 ≤ 26 * (2 : ℝ) ^ L := by
      have hnat : ∀ k : ℕ, k ^ 4 ≤ 26 * 2 ^ k := by
        intro k
        induction k with
        | zero => norm_num
        | succ m ih =>
          by_cases hm : m < 16
          · interval_cases m <;> norm_num
          · have hstep : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
              have hm16 : 16 ≤ m := by omega
              nlinarith [sq_nonneg m, sq_nonneg (m ^ 2)]
            calc (m + 1) ^ 4 ≤ 2 * m ^ 4 := hstep
              _ ≤ 2 * (26 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
              _ = 26 * 2 ^ (m + 1) := by ring
      exact_mod_cast hnat L
    have h2L : (2 * (L : ℝ) - 1) ≤ (2 : ℝ) ^ L := by
      have hnat : ∀ k : ℕ, 2 * k ≤ 2 ^ k + 1 := by
        intro k
        induction k with
        | zero => norm_num
        | succ m ih =>
          by_cases hm : m < 3
          · interval_cases m <;> norm_num
          · have h2m : 2 ≤ 2 ^ m := by
              calc 2 ≤ 2 ^ 3 := by norm_num
                _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
            have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
            omega
      have h' : (2 * L : ℝ) ≤ (2 : ℝ) ^ L + 1 := by exact_mod_cast hnat L
      linarith
    have hb_le : (b_bez : ℝ) ≤ (2 : ℝ) ^ (2 * n_sum) := by
      have hnat : b_bez ≤ 2 ^ (2 * n_sum) := hb.trans Nat.lt_two_pow_self.le
      exact_mod_cast hnat
    have h1_2L : (1 : ℝ) ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
    have h16_2n : (16 : ℝ) ≤ (2 : ℝ) ^ (2 * n_sum) := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * n_sum) := by gcongr; norm_num; omega
    have hprod : (2 * (L : ℝ) - 1) * (b_bez : ℝ) ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (2 * n_sum) :=
      mul_le_mul h2L hb_le (by positivity) (by positivity)
    nlinarith

  have h75 : ((7 : ℝ) / 5) ^ (2 * b_bez) ≤ (5 : ℝ) ^ (2 * n_sum) := by
    calc ((7 : ℝ) / 5) ^ (2 * b_bez)
        ≤ ((7 : ℝ) / 5) ^ (2 * (2 * n_sum)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (((7 : ℝ) / 5) ^ 2) ^ (2 * n_sum) := by
          rw [← pow_mul]
      _ ≤ (5 : ℝ) ^ (2 * n_sum) := by
          gcongr; norm_num

  have h65 : ((6 : ℝ) / 5) ^ e_rad ≤ (10 : ℝ) ^ degD := by
    calc ((6 : ℝ) / 5) ^ e_rad
        ≤ (10 : ℝ) ^ e_rad := pow_le_pow_left₀ (by positivity) (by norm_num) _
      _ ≤ (10 : ℝ) ^ degD := pow_le_pow_right₀ (by norm_num) he
  calc ((9 : ℝ) + (2 * (L : ℝ) - 1) * (b_bez : ℝ) + 3 * (L : ℝ) ^ 4) *
        (5 : ℝ) ^ L * ((7 : ℝ) / 5) ^ (2 * b_bez) * ((6 : ℝ) / 5) ^ e_rad
      ≤ (10 * (2 : ℝ) ^ L * (2 : ℝ) ^ (2 * n_sum)) *
          (5 : ℝ) ^ L * (5 : ℝ) ^ (2 * n_sum) * (10 : ℝ) ^ degD := by
        gcongr
    _ = (2 * 5 : ℝ) ^ L * (2 * 5 : ℝ) ^ (2 * n_sum) * (10 : ℝ) ^ degD * 10 := by
        rw [mul_pow, mul_pow]; ring
    _ = (10 : ℝ) ^ (L + 2 * n_sum + degD + 1) := by
        norm_num [pow_add, pow_one]


end
end PolynomialGoldbach































open Polynomial
open scoped Classical Polynomial BigOperators


namespace PolynomialGoldbach


noncomputable section


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem dvd_of_coprime_mul_right {R : Type*} [CommRing R] {a b c : R}
    (hcop : IsCoprime a c) (hdvd : a ∣ b * c) : a ∣ b := by
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨u * b + v * k, ?_⟩
  linear_combination b * huv.symm + v * hk


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem dvd_of_coprime_mul_left {R : Type*} [CommRing R] {a b c : R}
    (hcop : IsCoprime a b) (hdvd : a ∣ b * c) : a ∣ c := by
  rw [mul_comm] at hdvd
  exact dvd_of_coprime_mul_right hcop hdvd







set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem coeff_bezout_top {K : Type*} [Field K] {f A B : K[X]} {n : ℕ}
    (hf : f.Monic) (hfn : f.natDegree = n) (hn : 2 ≤ n)
    (hA : A.degree < ((n - 1 : ℕ) : WithBot ℕ)) (hB : B.degree < (n : WithBot ℕ)) :
    (A * f + B * f.derivative).coeff (2 * n - 2) =
      A.coeff (n - 2) + (n : K) * B.coeff (n - 1) := by
  rw [coeff_add, coeff_mul, coeff_mul]
  have hAf : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * n - 2), A.coeff x.1 * f.coeff x.2) =
      A.coeff (n - 2) := by
    rw [Finset.sum_eq_single (n - 2, n)]
    · rw [← hfn, hf.coeff_natDegree, mul_one]
    · intro ⟨i, j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      by_cases hi : n - 1 ≤ i
      · have hA0 : A.coeff i = 0 :=
          coeff_eq_zero_of_degree_lt (hA.trans_le (WithBot.coe_le_coe.mpr hi))
        rw [hA0, zero_mul]
      · have hj : n < j := by
          have hne' : ¬ (i = n - 2 ∧ j = n) := fun h => hne (Prod.ext h.1 h.2)
          omega
        have hf0 : f.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hf0, mul_zero]
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
  have hBf' : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * n - 2), B.coeff x.1 * f.derivative.coeff x.2) =
      (n : K) * B.coeff (n - 1) := by
    rw [Finset.sum_eq_single (n - 1, n - 1)]
    · rw [coeff_derivative]
      have hsub : n - 1 + 1 = n := by omega
      dsimp only; rw [hsub, ← hfn, hf.coeff_natDegree, one_mul, hfn, mul_comm]; congr 1; have hcast : ((n - 1 + 1 : ℕ) : K) = (n : K) := congrArg Nat.cast hsub; simpa using hcast
    · intro ⟨i, j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      by_cases hi : n ≤ i
      · have hB0 : B.coeff i = 0 :=
          coeff_eq_zero_of_degree_lt (hB.trans_le (WithBot.coe_le_coe.mpr hi))
        rw [hB0, zero_mul]
      · have hj : n - 1 < j := by
          have hne' : ¬ (i = n - 1 ∧ j = n - 1) := fun h => hne (Prod.ext h.1 h.2)
          omega
        have hfp0 : f.derivative.coeff j = 0 := by
          rw [coeff_derivative]
          have : f.natDegree < j + 1 := by omega
          rw [coeff_eq_zero_of_natDegree_lt this, zero_mul]
        rw [hfp0, mul_zero]
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
  rw [hAf, hBf']







set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem bezout_separable_iff_unique {K : Type*} [Field K] {f : K[X]} {n : ℕ}
    (hf : f.Monic) (hfn : f.natDegree = n) (hn : 2 ≤ n) :
    IsCoprime f f.derivative ↔
      ∃! p : K[X] × K[X],
        p.1.degree < ((n - 1 : ℕ) : WithBot ℕ) ∧
        p.2.degree < (n : WithBot ℕ) ∧
        p.1 * f + p.2 * f.derivative = 1 ∧
        p.1.coeff (n - 2) + (n : K) * p.2.coeff (n - 1) = 0 := by
  constructor
  · intro hcop
    have ⟨A₀, B₀, hAB₀⟩ := hcop
    let q := B₀ /ₘ f
    let B := B₀ %ₘ f
    let A := A₀ + q * f.derivative
    have hB_deg : B.degree < (n : WithBot ℕ) := by
      have := degree_modByMonic_lt B₀ hf
      rwa [degree_eq_natDegree hf.ne_zero, hfn] at this
    have hAB : A * f + B * f.derivative = 1 := by
      have hdiv := modByMonic_add_div B₀ f
      dsimp only [A, B, q]
      linear_combination hAB₀ + f.derivative * hdiv
    have hA_deg : A.degree < ((n - 1 : ℕ) : WithBot ℕ) := by
      by_cases hA0 : A = 0
      · simp [hA0]
      · have hAf : A * f = 1 - B * f.derivative := by linear_combination hAB
        have hBf_deg : (B * f.derivative).degree < ((2 * n - 1 : ℕ) : WithBot ℕ) := by
          by_cases hB0 : B = 0
          · simp [hB0]
          · by_cases hfp0 : f.derivative = 0
            · simp [hfp0]
            · have hBnat : B.natDegree < n := by
                rw [degree_eq_natDegree hB0] at hB_deg
                exact WithBot.coe_lt_coe.mp hB_deg
              have hfpnat : f.derivative.natDegree ≤ n - 1 := by
                rw [← hfn]; exact natDegree_derivative_le f
              rw [degree_mul, degree_eq_natDegree hB0, degree_eq_natDegree hfp0, ← Nat.cast_add]
              exact WithBot.coe_lt_coe.mpr
                (show B.natDegree + f.derivative.natDegree < 2 * n - 1 by omega)
        have h1_deg : (1 : K[X]).degree < ((2 * n - 1 : ℕ) : WithBot ℕ) := by
          rw [degree_one]
          exact WithBot.coe_lt_coe.mpr (show 0 < 2 * n - 1 by omega)
        have hAf_deg : (A * f).degree < ((2 * n - 1 : ℕ) : WithBot ℕ) := by
          rw [hAf]
          exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt h1_deg hBf_deg)
        rw [degree_mul, degree_eq_natDegree hA0, degree_eq_natDegree hf.ne_zero, hfn,
          ← Nat.cast_add] at hAf_deg
        have hAnat : A.natDegree + n < 2 * n - 1 := WithBot.coe_lt_coe.mp hAf_deg
        rw [degree_eq_natDegree hA0]
        exact WithBot.coe_lt_coe.mpr (show A.natDegree < n - 1 by omega)
    have htop : A.coeff (n - 2) + (n : K) * B.coeff (n - 1) = 0 := by
      rw [← coeff_bezout_top hf hfn hn hA_deg hB_deg, hAB, coeff_one]
      have : 2 * n - 2 ≠ 0 := by omega
      simp [this]
    refine ⟨(A, B), ⟨hA_deg, hB_deg, hAB, htop⟩, ?_⟩
    rintro ⟨A', B'⟩ ⟨hA'_deg, hB'_deg, hAB', _⟩
    have hdiff : (B' - B) * f.derivative = (A - A') * f := by
      linear_combination hAB' - hAB
    have hdvd_mul : f ∣ (B' - B) * f.derivative := ⟨A - A', by linear_combination hdiff⟩
    have hdvd_B : f ∣ B' - B := dvd_of_coprime_mul_right hcop hdvd_mul
    have hB_eq : B' = B := by
      by_contra hne
      have hsub0 : B' - B ≠ 0 := sub_ne_zero.mpr hne
      have hdeg_le : f.degree ≤ (B' - B).degree := degree_le_of_dvd hdvd_B hsub0
      have hdeg_lt : (B' - B).degree < (n : WithBot ℕ) :=
        lt_of_le_of_lt (degree_sub_le _ _) (max_lt hB'_deg hB_deg)
      rw [degree_eq_natDegree hf.ne_zero, hfn] at hdeg_le
      exact not_lt_of_ge hdeg_le hdeg_lt
    subst hB_eq
    have hA_eq : A' = A := by
      have : (A - A') * f = 0 := by linear_combination -hdiff
      have h0 : A - A' = 0 := (mul_eq_zero.mp this).resolve_right hf.ne_zero
      exact (sub_eq_zero.mp h0).symm
    subst hA_eq
    rfl
  · rintro ⟨⟨A, B⟩, ⟨_, _, hAB, _⟩, _⟩
    exact ⟨A, B, hAB⟩





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem coprime_iff_unique_mod_inv {K : Type*} [Field K] {f D_rad : K[X]}
    (hD : D_rad.Monic) (_hD_deg : 1 ≤ D_rad.natDegree) :
    IsCoprime f D_rad ↔
      ∃! E : K[X], E.degree < (D_rad.natDegree : WithBot ℕ) ∧ (f * E - 1) %ₘ D_rad = 0 := by
  constructor
  · intro hcop
    have ⟨u, v, huv⟩ := hcop
    let E := u %ₘ D_rad
    have hE_deg : E.degree < (D_rad.natDegree : WithBot ℕ) := by
      have := degree_modByMonic_lt u hD
      rwa [degree_eq_natDegree hD.ne_zero] at this
    have hmod : (f * E - 1) %ₘ D_rad = 0 := by
      rw [modByMonic_eq_zero_iff_dvd hD]
      have hdiv := modByMonic_add_div u D_rad
      refine ⟨-v - f * (u /ₘ D_rad), ?_⟩
      dsimp only [E]
      linear_combination huv + f * hdiv
    refine ⟨E, ⟨hE_deg, hmod⟩, ?_⟩
    intro E' ⟨hE'_deg, hmod'⟩
    have hdvd1 : D_rad ∣ f * E - 1 := (modByMonic_eq_zero_iff_dvd hD).mp hmod
    have hdvd2 : D_rad ∣ f * E' - 1 := (modByMonic_eq_zero_iff_dvd hD).mp hmod'
    have hdvd_diff : D_rad ∣ f * (E' - E) := by
      have : f * (E' - E) = (f * E' - 1) - (f * E - 1) := by ring
      rw [this]
      exact dvd_sub hdvd2 hdvd1
    have hdvd_E : D_rad ∣ E' - E := dvd_of_coprime_mul_left hcop.symm hdvd_diff
    by_contra hne
    have hsub0 : E' - E ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_le : D_rad.degree ≤ (E' - E).degree := degree_le_of_dvd hdvd_E hsub0
    have hdeg_lt : (E' - E).degree < (D_rad.natDegree : WithBot ℕ) :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt hE'_deg hE_deg)
    rw [degree_eq_natDegree hD.ne_zero] at hdeg_le
    exact not_lt_of_ge hdeg_le hdeg_lt
  · rintro ⟨E, ⟨_, hmod⟩, _⟩
    obtain ⟨q, hq⟩ := (modByMonic_eq_zero_iff_dvd hD).mp hmod
    exact ⟨E, -q, by linear_combination hq⟩








set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem hermite_translation_exists {K : Type*} [Field K] {j : ℕ}
    (x : Fin j → K) (hx : Function.Injective x) (v : K[X]) :
    ∃ h : K[X], h.degree < ((2 * j : ℕ) : WithBot ℕ) ∧
      (∀ ν : Fin j, h.eval (x ν) = 0) ∧
      (∀ ν : Fin j, h.derivative.eval (x ν) = v.eval (x ν)) := by
  let H : K[X] := ∏ μ : Fin j, (X - C (x μ))
  let P : Fin j → K[X] := fun ν => ∏ μ ∈ Finset.univ.erase ν, (X - C (x μ))
  have hH_split : ∀ ν : Fin j, H = (X - C (x ν)) * P ν := fun ν =>
    (Finset.mul_prod_erase Finset.univ (fun μ => X - C (x μ)) (Finset.mem_univ ν)).symm
  have hP_eval_self : ∀ ν : Fin j, (P ν).eval (x ν) ≠ 0 := by
    intro ν
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro μ hμ
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hμ) (hx h.symm))
  have hP_eval_other : ∀ {ν μ : Fin j}, ν ≠ μ → (P ν).eval (x μ) = 0 := by
    intro ν μ hne
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ μ⟩) (by simp)
  have hH_eval : ∀ ν : Fin j, H.eval (x ν) = 0 := by
    intro ν
    rw [hH_split ν, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hH_deriv_eval : ∀ ν : Fin j, H.derivative.eval (x ν) = (P ν).eval (x ν) := by
    intro ν
    rw [hH_split ν, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  let Q : K[X] := ∑ ν : Fin j, C (v.eval (x ν) / ((P ν).eval (x ν)) ^ 2) * P ν
  let h : K[X] := Q * H
  refine ⟨h, ?_, ?_, ?_⟩
  · have hH_deg : H.degree = (j : WithBot ℕ) := by
      have h1 : H.degree = ∑ μ : Fin j, (X - C (x μ)).degree :=
        degree_prod_of_monic _ _ (fun μ _ => monic_X_sub_C (x μ))
      rw [h1]
      simp [degree_X_sub_C]
    have hQ_deg : Q.degree < (j : WithBot ℕ) := by
      by_cases hj0 : j = 0
      · subst hj0
        simp [Q]
      · refine lt_of_le_of_lt (degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe j)).mpr ?_
        intro ν _
        refine lt_of_le_of_lt (degree_mul_le _ _) ?_
        have hC0 : (C (v.eval (x ν) / ((P ν).eval (x ν)) ^ 2)).degree ≤ 0 := degree_C_le
        have hP_deg : (P ν).degree = ((j - 1 : ℕ) : WithBot ℕ) := by
          have h1 : (P ν).degree = ∑ μ ∈ Finset.univ.erase ν, (X - C (x μ)).degree :=
            degree_prod_of_monic _ _ (fun μ _ => monic_X_sub_C (x μ))
          rw [h1]
          simp [degree_X_sub_C, Finset.card_erase_of_mem]
        rw [hP_deg]
        have hlt : ((j - 1 : ℕ) : WithBot ℕ) < (j : WithBot ℕ) :=
          WithBot.coe_lt_coe.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hj0) Nat.one_pos)
        calc (C (v.eval (x ν) / ((P ν).eval (x ν)) ^ 2)).degree + ((j - 1 : ℕ) : WithBot ℕ)
            ≤ 0 + ((j - 1 : ℕ) : WithBot ℕ) := add_le_add_left hC0 _
          _ = ((j - 1 : ℕ) : WithBot ℕ) := zero_add _
          _ < (j : WithBot ℕ) := hlt
    by_cases hQ0 : Q = 0
    · rw [show h = 0 by simp [h, hQ0], degree_zero]
      exact WithBot.bot_lt_coe (2 * j)
    · have hH0 : H ≠ 0 := by
        intro h0
        rw [h0, degree_zero] at hH_deg
        exact WithBot.bot_ne_coe hH_deg
      rw [degree_mul, hH_deg]
      have hQnat : Q.natDegree < j := by
        rw [degree_eq_natDegree hQ0] at hQ_deg
        exact WithBot.coe_lt_coe.mp hQ_deg
      rw [degree_eq_natDegree hQ0, ← Nat.cast_add]
      exact WithBot.coe_lt_coe.mpr (show Q.natDegree + j < 2 * j by omega)
  · intro ν
    simp [h, hH_eval ν]
  · intro ν
    dsimp only [h]
    rw [derivative_mul, eval_add, eval_mul, eval_mul, hH_eval ν, mul_zero, zero_add,
      hH_deriv_eval ν]
    have hQ_eval : Q.eval (x ν) = v.eval (x ν) / (P ν).eval (x ν) := by
      dsimp only [Q]
      have hev : (∑ μ : Fin j, C (v.eval (x μ) / ((P μ).eval (x μ)) ^ 2) * P μ).eval (x ν) =
          ∑ μ : Fin j, (C (v.eval (x μ) / ((P μ).eval (x μ)) ^ 2) * P μ).eval (x ν) := by
        simpa only [coe_evalRingHom] using map_sum (evalRingHom (x ν)) _ Finset.univ
      rw [hev, Finset.sum_eq_single ν]
      · simp only [eval_mul, eval_C]
        have hne := hP_eval_self ν
        field_simp
      · intro μ _ hne
        simp only [eval_mul, eval_C, hP_eval_other hne, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ ν)).elim
    rw [hQ_eval]
    exact div_mul_cancel₀ _ (hP_eval_self ν)





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem affine_hermite_translation {K : Type*} [Field K] {j : ℕ}
    {x : Fin j → K} {a b w v h : K[X]}
    (hh0 : ∀ ν : Fin j, h.eval (x ν) = 0)
    (hh1 : ∀ ν : Fin j, h.derivative.eval (x ν) = v.eval (x ν))
    (ν : Fin j) :
    (a * (w + h) + b).eval (x ν) = (a * w + b).eval (x ν) ∧
    (a * (w + h) + b).derivative.eval (x ν) =
      (a * w + b).derivative.eval (x ν) + a.eval (x ν) * v.eval (x ν) := by
  constructor
  · simp [hh0 ν]
  · have hrew : a * (w + h) + b = (a * w + b) + a * h := by ring
    rw [hrew, derivative_add, derivative_mul, eval_add, eval_add, eval_mul, eval_mul,
      hh0 ν, hh1 ν, mul_zero, zero_add]







set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem crt_fiber_bijective_one {K : Type*} [Field K] {a₁ f₁ : K[X]}
    (hf₁ : f₁.Monic) (hcop₁ : IsCoprime a₁ f₁) :
    Function.Bijective (fun v : {p : K[X] // p.degree < f₁.degree} =>
      (⟨(f₁.derivative + a₁ * v.1) %ₘ f₁, degree_modByMonic_lt _ hf₁⟩ :
        {p : K[X] // p.degree < f₁.degree})) := by
  constructor
  · intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    have hmod : (f₁.derivative + a₁ * v₁) %ₘ f₁ = (f₁.derivative + a₁ * v₂) %ₘ f₁ :=
      congrArg Subtype.val heq
    have hdvd : f₁ ∣ a₁ * (v₁ - v₂) := by
      have h1 : (a₁ * (v₁ - v₂)) %ₘ f₁ = 0 := by
        have : a₁ * (v₁ - v₂) = (f₁.derivative + a₁ * v₁) - (f₁.derivative + a₁ * v₂) := by ring
        rw [this, sub_modByMonic, hmod, sub_self]
      exact (modByMonic_eq_zero_iff_dvd hf₁).mp h1
    have hdvd_v : f₁ ∣ v₁ - v₂ := dvd_of_coprime_mul_left hcop₁.symm hdvd
    apply Subtype.ext
    by_contra hne
    have hle := degree_le_of_dvd hdvd_v (sub_ne_zero.mpr hne)
    have hlt : (v₁ - v₂).degree < f₁.degree := lt_of_le_of_lt (degree_sub_le _ _) (max_lt hv₁ hv₂)
    exact not_lt_of_ge hle hlt
  · intro ⟨r, hr⟩
    obtain ⟨u, c, huv⟩ := hcop₁
    let v₀ := u * (r - f₁.derivative)
    refine ⟨⟨v₀ %ₘ f₁, degree_modByMonic_lt _ hf₁⟩, ?_⟩
    apply Subtype.ext
    dsimp only
    have hdiv := modByMonic_add_div v₀ f₁
    have hcong : f₁ ∣ (f₁.derivative + a₁ * (v₀ %ₘ f₁)) - r := by
      refine ⟨-c * (r - f₁.derivative) - a₁ * (v₀ /ₘ f₁), ?_⟩
      dsimp only [v₀]
      linear_combination (r - f₁.derivative) * huv + a₁ * hdiv
    have hmod_zero : ((f₁.derivative + a₁ * (v₀ %ₘ f₁)) - r) %ₘ f₁ = 0 :=
      (modByMonic_eq_zero_iff_dvd hf₁).mpr hcong
    rw [sub_modByMonic, sub_eq_zero] at hmod_zero
    rw [hmod_zero, (modByMonic_eq_self_iff hf₁).mpr hr]







set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem crt_fiber_bijective_two {K : Type*} [Field K] {a₁ a₂ f₁ f₂ : K[X]}
    (hf₁ : f₁.Monic) (hf₂ : f₂.Monic)
    (hcop12 : IsCoprime f₁ f₂) (hcop₁ : IsCoprime a₁ f₁) (hcop₂ : IsCoprime a₂ f₂) :
    Function.Bijective (fun v : {p : K[X] // p.degree < (f₁ * f₂).degree} =>
      ((⟨(f₁.derivative + a₁ * v.1) %ₘ f₁, degree_modByMonic_lt _ hf₁⟩ :
          {p : K[X] // p.degree < f₁.degree}),
       (⟨(f₂.derivative + a₂ * v.1) %ₘ f₂, degree_modByMonic_lt _ hf₂⟩ :
          {p : K[X] // p.degree < f₂.degree}))) := by
  have hf12 : (f₁ * f₂).Monic := hf₁.mul hf₂
  constructor
  · intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    have h1 : f₁ ∣ v₁ - v₂ := by
      have hm : (f₁.derivative + a₁ * v₁) %ₘ f₁ = (f₁.derivative + a₁ * v₂) %ₘ f₁ :=
        congrArg (fun p => p.1.1) heq
      have h0 : (a₁ * (v₁ - v₂)) %ₘ f₁ = 0 := by
        have : a₁ * (v₁ - v₂) = (f₁.derivative + a₁ * v₁) - (f₁.derivative + a₁ * v₂) := by ring
        rw [this, sub_modByMonic, hm, sub_self]
      exact dvd_of_coprime_mul_left hcop₁.symm ((modByMonic_eq_zero_iff_dvd hf₁).mp h0)
    have h2 : f₂ ∣ v₁ - v₂ := by
      have hm : (f₂.derivative + a₂ * v₁) %ₘ f₂ = (f₂.derivative + a₂ * v₂) %ₘ f₂ :=
        congrArg (fun p => p.2.1) heq
      have h0 : (a₂ * (v₁ - v₂)) %ₘ f₂ = 0 := by
        have : a₂ * (v₁ - v₂) = (f₂.derivative + a₂ * v₁) - (f₂.derivative + a₂ * v₂) := by ring
        rw [this, sub_modByMonic, hm, sub_self]
      exact dvd_of_coprime_mul_left hcop₂.symm ((modByMonic_eq_zero_iff_dvd hf₂).mp h0)
    have h12 : f₁ * f₂ ∣ v₁ - v₂ := hcop12.mul_dvd h1 h2
    apply Subtype.ext
    by_contra hne
    have hle := degree_le_of_dvd h12 (sub_ne_zero.mpr hne)
    have hlt : (v₁ - v₂).degree < (f₁ * f₂).degree :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt hv₁ hv₂)
    exact not_lt_of_ge hle hlt
  · rintro ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
    obtain ⟨u₁, c₁, hu₁⟩ := hcop₁
    obtain ⟨u₂, c₂, hu₂⟩ := hcop₂
    obtain ⟨s₁, s₂, hs12⟩ := hcop12
    let w₁ := u₁ * (r₁ - f₁.derivative)
    let w₂ := u₂ * (r₂ - f₂.derivative)
    let v₀ := w₁ * (s₂ * f₂) + w₂ * (s₁ * f₁)
    refine ⟨⟨v₀ %ₘ (f₁ * f₂), degree_modByMonic_lt _ hf12⟩, ?_⟩
    have hdiv := modByMonic_add_div v₀ (f₁ * f₂)
    apply Prod.ext <;> apply Subtype.ext <;> dsimp only
    · have hcong : f₁ ∣ (f₁.derivative + a₁ * (v₀ %ₘ (f₁ * f₂))) - r₁ := by
        refine ⟨a₁ * (w₂ * s₁ - w₁ * s₁) - c₁ * (r₁ - f₁.derivative) -
            a₁ * (v₀ /ₘ (f₁ * f₂)) * f₂, ?_⟩
        dsimp only [v₀, w₁]
        linear_combination (r₁ - f₁.derivative) * hu₁ + (a₁ * u₁ * (r₁ - f₁.derivative)) * hs12 +
          a₁ * hdiv
      have h0 := (modByMonic_eq_zero_iff_dvd hf₁).mpr hcong
      rw [sub_modByMonic, sub_eq_zero] at h0
      rw [h0, (modByMonic_eq_self_iff hf₁).mpr hr₁]
    · have hcong : f₂ ∣ (f₂.derivative + a₂ * (v₀ %ₘ (f₁ * f₂))) - r₂ := by
        refine ⟨a₂ * (w₁ * s₂ - w₂ * s₂) - c₂ * (r₂ - f₂.derivative) -
            a₂ * (v₀ /ₘ (f₁ * f₂)) * f₁, ?_⟩
        dsimp only [v₀, w₂]
        linear_combination (r₂ - f₂.derivative) * hu₂ + (a₂ * u₂ * (r₂ - f₂.derivative)) * hs12 +
          a₂ * hdiv
      have h0 := (modByMonic_eq_zero_iff_dvd hf₂).mpr hcong
      rw [sub_modByMonic, sub_eq_zero] at h0
      rw [h0, (modByMonic_eq_self_iff hf₂).mpr hr₂]


end
end PolynomialGoldbach
























open Polynomial
open scoped Classical Polynomial BigOperators


namespace PolynomialGoldbach


noncomputable section


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem dvd_of_coprime_mul_left' {R : Type*} [CommRing R] {a b c : R}
    (hcop : IsCoprime a b) (hdvd : a ∣ b * c) : a ∣ c := by
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨u * c + v * k, ?_⟩
  linear_combination c * huv.symm + v * hk







set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem square_locus_tangent_dvd {K : Type*} [Field K] {a h w_dot h_dot : K[X]}
    (hcop : IsCoprime a h) (htan : a * w_dot = 2 * h * h_dot) :
    h ∣ w_dot := by
  have hdvd : h ∣ a * w_dot := ⟨2 * h_dot, by linear_combination htan⟩
  exact dvd_of_coprime_mul_left' hcop.symm hdvd



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem square_locus_tangent_zero_of_deg_le {K : Type*} [Field K] {a h w_dot h_dot : K[X]}
    {L : ℕ} (hh0 : h ≠ 0) (hcop : IsCoprime a h) (htan : a * w_dot = 2 * h * h_dot)
    (hw : w_dot.degree < (L : WithBot ℕ)) (hL : L ≤ h.natDegree) :
    w_dot = 0 := by
  have hdvd := square_locus_tangent_dvd hcop htan
  by_contra hne
  have hle := degree_le_of_dvd hdvd hne
  rw [degree_eq_natDegree hh0] at hle
  have hlt : w_dot.degree < (h.natDegree : WithBot ℕ) :=
    hw.trans_le (WithBot.coe_le_coe.mpr hL)
  exact not_lt_of_ge hle hlt






set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sq_X_sub_C_dvd_of_eval_and_deriv_zero {K : Type*} [Field K] {p : K[X]} {x : K}
    (hp : p.eval x = 0) (hp' : p.derivative.eval x = 0) :
    (X - C x) ^ 2 ∣ p := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hp
  have hq0 : q.eval x = 0 := by
    have hd := congrArg (fun r => r.derivative.eval x) hq
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
    rw [← hd, hp']
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr hq0
  refine ⟨r, ?_⟩
  rw [hq, hr]
  ring







set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem hermite_diff_dvd_modulus {K : Type*} [Field K] {j : ℕ}
    (x : Fin j → K) (hx : Function.Injective x) (A : Finset (Fin j))
    {w₁ w₂ : K[X]}
    (heval : ∀ ν : Fin j, w₁.eval (x ν) = w₂.eval (x ν))
    (hderiv : ∀ ν ∈ Aᶜ, w₁.derivative.eval (x ν) = w₂.derivative.eval (x ν)) :
    (∏ ν ∈ A, (X - C (x ν))) * (∏ ν ∈ Aᶜ, (X - C (x ν)) ^ 2) ∣ w₁ - w₂ := by

  have hcop_lin : ∀ {μ ν : Fin j}, μ ≠ ν → IsCoprime (X - C (x μ)) (X - C (x ν)) := by
    intro μ ν hne
    have hne' : x ν - x μ ≠ 0 := sub_ne_zero.mpr (fun h => hne (hx h.symm))
    refine ⟨C ((x ν - x μ)⁻¹), -C ((x ν - x μ)⁻¹), ?_⟩
    have : C ((x ν - x μ)⁻¹) * (X - C (x μ)) + -C ((x ν - x μ)⁻¹) * (X - C (x ν)) =
        C ((x ν - x μ)⁻¹ * (x ν - x μ)) := by
      simp only [map_mul, map_sub]
      ring
    rw [this, inv_mul_cancel₀ hne', map_one]

  let f : Fin j → K[X] := fun ν => if ν ∈ A then X - C (x ν) else (X - C (x ν)) ^ 2
  have hprod_eq : (∏ ν ∈ A, (X - C (x ν))) * (∏ ν ∈ Aᶜ, (X - C (x ν)) ^ 2) =
      ∏ ν : Fin j, f ν := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ν => ν ∈ A) f]
    congr 1
    · have h1 : Finset.filter (fun ν => ν ∈ A) Finset.univ = A := by ext; simp
      rw [h1]
      exact Finset.prod_congr rfl (fun ν hν => by simp [f, hν])
    · have h2 : Finset.filter (fun ν => ν ∉ A) Finset.univ = Aᶜ := by ext; simp
      rw [h2]
      exact Finset.prod_congr rfl (fun ν hν => by simp [f, Finset.mem_compl.mp hν])
  rw [hprod_eq]

  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro μ _ ν _ hne
    dsimp only [Function.onFun, f]
    split_ifs
    · exact hcop_lin hne
    · exact (hcop_lin hne).pow_right
    · exact (hcop_lin hne).pow_left
    · exact (hcop_lin hne).pow_left.pow_right
  · intro ν _
    dsimp only [f]
    split_ifs with hν
    · exact dvd_iff_isRoot.mpr (by simp [heval ν])
    · have hνc : ν ∈ Aᶜ := Finset.mem_compl.mpr hν
      exact sq_X_sub_C_dvd_of_eval_and_deriv_zero
        (by simp [heval ν])
        (by simp [derivative_sub, hderiv ν hνc])


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem hermite_modulus_degree {K : Type*} [Field K] {j : ℕ}
    (x : Fin j → K) (A : Finset (Fin j)) :
    ((∏ ν ∈ A, (X - C (x ν))) * (∏ ν ∈ Aᶜ, (X - C (x ν)) ^ 2)).degree =
      ((A.card + 2 * Aᶜ.card : ℕ) : WithBot ℕ) := by
  have hm1 : (∏ ν ∈ A, (X - C (x ν))).Monic :=
    monic_prod_of_monic _ _ (fun ν _ => monic_X_sub_C (x ν))
  have hm2 : (∏ ν ∈ Aᶜ, (X - C (x ν)) ^ 2).Monic :=
    monic_prod_of_monic _ _ (fun ν _ => (monic_X_sub_C (x ν)).pow 2)
  rw [degree_mul,
    degree_prod_of_monic _ _ (fun ν _ => monic_X_sub_C (x ν)),
    degree_prod_of_monic _ _ (fun ν _ => (monic_X_sub_C (x ν)).pow 2)]
  have h1 : (∑ ν ∈ A, (X - C (x ν)).degree) = (A.card : WithBot ℕ) := by
    simp [degree_X_sub_C]
  have h2 : (∑ ν ∈ Aᶜ, ((X - C (x ν)) ^ 2).degree) = ((2 * Aᶜ.card : ℕ) : WithBot ℕ) := by
    have hsq : ∀ ν : Fin j, ((X - C (x ν)) ^ 2).degree = (2 : WithBot ℕ) := fun ν => by
      rw [degree_pow, degree_X_sub_C]; rfl
    simp [hsq, mul_comm]
  rw [h1, h2, ← Nat.cast_add]









set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem target_of_sawin_and_discr_char_sum
    (hSawin : SawinShortDivisorEstimate)
    (hDiscr : DiscriminantCharSumEstimate) :
    Target :=
  target_of_sawin_and_affine_mobius hSawin (affineMobiusEstimate_of_discrCharSum hDiscr)


end
end PolynomialGoldbach




































open scoped BigOperators


namespace PolynomialGoldbach





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem even_upper_betti_sum (k : ℕ) :
    (∑ t ∈ Finset.Icc 1 k, 2 * t) = (2 * k + 1) ^ 2 / 4 := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h1 : (2 * m + 1) ^ 2 / 4 = m * (m + 1) := by
      have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
      omega
    have h2 : (2 * (m + 1) + 1) ^ 2 / 4 = (m + 1) * (m + 2) := by
      have : (2 * (m + 1) + 1) ^ 2 = 4 * ((m + 1) * (m + 2)) + 1 := by ring
      omega
    rw [h1, h2]
    ring


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem odd_upper_betti_sum (k : ℕ) :
    (∑ t ∈ Finset.range k, (2 * t + 1)) = (2 * k) ^ 2 / 4 := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (2 * m) ^ 2 / 4 = m ^ 2 := by
      have : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
      omega
    have h2 : (2 * (m + 1)) ^ 2 / 4 = (m + 1) ^ 2 := by
      have : (2 * (m + 1)) ^ 2 = 4 * (m + 1) ^ 2 := by ring
      omega
    rw [h1, h2]
    ring




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem slice_poly_error_le_three_pow_four (L : ℕ) (hL : 1 ≤ L) :
    (2 * L + 1) + ∑ r ∈ Finset.Icc 2 L, (2 * (L - r) + 1) * ((r + 1) ^ 2 / 4) ≤ 3 * L ^ 4 := by
  have hterm : ∀ r ∈ Finset.Icc 2 L,
      (2 * (L - r) + 1) * ((r + 1) ^ 2 / 4) ≤ (2 * (L - r) + 1) * L ^ 2 := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    apply Nat.mul_le_mul_left
    have hr1 : r + 1 ≤ 2 * L := by omega
    have hsq : (r + 1) ^ 2 ≤ 4 * L ^ 2 := by
      calc (r + 1) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left hr1 2
        _ = 4 * L ^ 2 := by ring
    omega
  have hsum_odd : ∑ r ∈ Finset.Icc 2 L, (2 * (L - r) + 1) ≤ (L - 1) ^ 2 := by
    by_cases hL1 : L = 1
    · subst hL1; simp
    · have hbij : ∑ r ∈ Finset.Icc 2 L, (2 * (L - r) + 1) =
          ∑ t ∈ Finset.range (L - 1), (2 * t + 1) := by
        refine Finset.sum_nbij (fun r => L - r) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
        · intro r₁ hr₁ r₂ hr₂ heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂; dsimp only at heq; omega
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_range] at ht
          exact ⟨L - t, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
        · intro r _; rfl
      rw [hbij, odd_upper_betti_sum]
      have : (2 * (L - 1)) ^ 2 = 4 * (L - 1) ^ 2 := by ring
      omega
  have hsum_le : ∑ r ∈ Finset.Icc 2 L, (2 * (L - r) + 1) * ((r + 1) ^ 2 / 4) ≤
      (L - 1) ^ 2 * L ^ 2 := by
    calc ∑ r ∈ Finset.Icc 2 L, (2 * (L - r) + 1) * ((r + 1) ^ 2 / 4)
        ≤ ∑ r ∈ Finset.Icc 2 L, (2 * (L - r) + 1) * L ^ 2 := Finset.sum_le_sum hterm
      _ = (∑ r ∈ Finset.Icc 2 L, (2 * (L - r) + 1)) * L ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ (L - 1) ^ 2 * L ^ 2 := Nat.mul_le_mul_right _ hsum_odd
  have hL1_le : (L - 1) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (Nat.sub_le L 1) 2
  have h2L1_le : 2 * L + 1 ≤ 2 * L ^ 4 + 1 := by
    have hpow : L ≤ L ^ 4 := Nat.le_self_pow (by decide) L
    omega
  have hL4 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L (by omega)
  have hL_ge : L ≤ L ^ 4 := Nat.le_self_pow (by decide) L
  by_cases hL1 : L = 1
  · subst hL1; simp
  · have h2L1_lt : 2 * L + 1 ≤ 2 * L ^ 4 := by
      have hL2 : 2 ≤ L := by omega
      have : 2 * L + 1 ≤ 2 * L ^ 2 := by nlinarith
      have : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    calc (2 * L + 1) + ∑ r ∈ Finset.Icc 2 L, (2 * (L - r) + 1) * ((r + 1) ^ 2 / 4)
        ≤ 2 * L ^ 4 + (L - 1) ^ 2 * L ^ 2 := Nat.add_le_add h2L1_lt hsum_le
      _ ≤ 2 * L ^ 4 + L ^ 2 * L ^ 2 := Nat.add_le_add_left (Nat.mul_le_mul_right _ hL1_le) _
      _ = 3 * L ^ 4 := by ring





set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem weak_lefschetz_slicing_bound (L : ℕ) (hL : 1 ≤ L) (S_pos S_neg chi : ℕ → ℕ)
    (hbase : S_pos L ≤ chi L)
    (hstep_neg : ∀ j < L, S_neg j ≤ S_pos (j + 1))
    (hstep_pos : ∀ j < L, S_pos j ≤ S_neg j + chi j) :
    S_pos 0 + S_neg 0 ≤ chi 0 + 2 * ∑ j ∈ Finset.Icc 1 L, chi j := by

  have hmain : ∀ m ≤ L, S_pos (L - m) ≤ ∑ k ∈ Finset.Icc (L - m) L, chi k := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton]
      exact hbase
    | succ d ih =>
      intro hd
      have hlt : L - (d + 1) < L := by omega
      have hsub : L - (d + 1) + 1 = L - d := by omega
      have h1 := hstep_pos (L - (d + 1)) hlt
      have h2 := hstep_neg (L - (d + 1)) hlt
      rw [hsub] at h2
      have h3 := ih (by omega)
      have hsplit : ∑ k ∈ Finset.Icc (L - (d + 1)) L, chi k =
          chi (L - (d + 1)) + ∑ k ∈ Finset.Icc (L - d) L, chi k := by
        have hIcc : Finset.Icc (L - (d + 1)) L =
            insert (L - (d + 1)) (Finset.Icc (L - d) L) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      omega
  by_cases hL0 : L = 0
  · subst hL0
    omega
  · have hpos0 : S_pos 0 ≤ chi 0 + ∑ k ∈ Finset.Icc 1 L, chi k := by
      have h0 := hmain L le_rfl
      rw [Nat.sub_self] at h0
      have hIcc : Finset.Icc 0 L = insert 0 (Finset.Icc 1 L) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)] at h0
      exact h0
    have hneg0 : S_neg 0 ≤ ∑ k ∈ Finset.Icc 1 L, chi k := by
      have h1 := hstep_neg 0 (by omega)
      simp only [zero_add] at h1
      have h2 := hmain (L - 1) (Nat.sub_le L 1)
      have hsub : L - (L - 1) = 1 := by omega
      rw [hsub] at h2
      omega
    omega






set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
structure ZeroCycleLe (Z : Type*) [Fintype Z] (K : ℕ) where
  mult : Z → ℕ
  pos_deg : 1 ≤ ∑ x : Z, mult x
  le_K : ∑ x : Z, mult x ≤ K


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
instance {Z : Type*} [Fintype Z] {K : ℕ} : PartialOrder (ZeroCycleLe Z K) where
  le a b := ∀ x : Z, a.mult x ≤ b.mult x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 x := (h1 x).trans (h2 x)
  le_antisymm a b h1 h2 := by
    cases a; cases b; congr; funext x; exact le_antisymm (h1 x) (h2 x)



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
structure MultFreeCycleLe (Z : Type*) [Fintype Z] (K : ℕ) extends ZeroCycleLe Z K where
  mult_le_one : ∀ x : Z, mult x ≤ 1


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
instance {Z : Type*} [Fintype Z] {K : ℕ} : PartialOrder (MultFreeCycleLe Z K) where
  le a b := a.toZeroCycleLe ≤ b.toZeroCycleLe
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 x := (h1 x).trans (h2 x)
  le_antisymm a b h1 h2 := by
    cases a; cases b; congr; exact le_antisymm h1 h2



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def multFreeIncl {Z : Type*} [Fintype Z] {K : ℕ} :
    MultFreeCycleLe Z K → ZeroCycleLe Z K :=
  fun s => s.toZeroCycleLe



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
def supportMap {Z : Type*} [Fintype Z] {K : ℕ} (ξ : ZeroCycleLe Z K) :
    MultFreeCycleLe Z K where
  mult x := min (ξ.mult x) 1
  pos_deg := by
    by_contra hlt
    have h0 : ∑ x : Z, min (ξ.mult x) 1 = 0 := by omega
    have hall : ∀ x : Z, ξ.mult x = 0 := by
      intro x
      have hx := (Finset.sum_eq_zero_iff.mp h0) x (Finset.mem_univ x)
      omega
    have hsum0 : ∑ x : Z, ξ.mult x = 0 := Finset.sum_eq_zero (fun x _ => hall x)
    linarith [ξ.pos_deg]
  le_K := (Finset.sum_le_sum (fun x _ => min_le_left (ξ.mult x) 1)).trans ξ.le_K
  mult_le_one x := min_le_right (ξ.mult x) 1


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem supportMap_monotone {Z : Type*} [Fintype Z] {K : ℕ} :
    Monotone (@supportMap Z _ K) := by
  intro a b hab x
  exact min_le_min_right 1 (hab x)


set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem multFreeIncl_monotone {Z : Type*} [Fintype Z] {K : ℕ} :
    Monotone (@multFreeIncl Z _ K) :=
  fun _ _ hab => hab



set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem supportMap_comp_incl {Z : Type*} [Fintype Z] {K : ℕ} (s : MultFreeCycleLe Z K) :
    supportMap (multFreeIncl s) = s := by
  cases s with
  | mk z h1 =>
    cases z
    simp only [supportMap, multFreeIncl, MultFreeCycleLe.mk.injEq, ZeroCycleLe.mk.injEq]
    funext x
    exact min_eq_left (h1 x)




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem incl_comp_supportMap_le {Z : Type*} [Fintype Z] {K : ℕ} (ξ : ZeroCycleLe Z K) :
    multFreeIncl (supportMap ξ) ≤ ξ :=
  fun x => min_le_left (ξ.mult x) 1









set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exact_four_lemma_injective
    {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄]
    (a₁ : A₁ →+ A₂) (a₂ : A₂ →+ A₃) (a₃ : A₃ →+ A₄)
    (b₁ : B₁ →+ B₂) (b₂ : B₂ →+ B₃) (b₃ : B₃ →+ B₄)
    (f₁ : A₁ →+ B₁) (f₂ : A₂ →+ B₂) (f₃ : A₃ →+ B₃) (f₄ : A₄ →+ B₄)
    (hcomm₁ : ∀ x, f₂ (a₁ x) = b₁ (f₁ x))
    (hcomm₂ : ∀ x, f₃ (a₂ x) = b₂ (f₂ x))
    (hcomm₃ : ∀ x, f₄ (a₃ x) = b₃ (f₃ x))
    (hexA₂ : ∀ x, a₃ x = 0 → ∃ y, a₂ y = x)
    (hexB₁ : ∀ x, b₂ x = 0 → ∃ y, b₁ y = x)
    (hA_comp : ∀ x, a₂ (a₁ x) = 0)
    (hf₁ : Function.Surjective f₁)
    (hf₂ : Function.Injective f₂)
    (hf₄ : Function.Injective f₄) :
    Function.Injective f₃ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have ha₃ : a₃ x = 0 := hf₄ (by rw [hcomm₃, hx, map_zero, map_zero])
  obtain ⟨y, rfl⟩ := hexA₂ x ha₃
  have hb₂ : b₂ (f₂ y) = 0 := by rw [← hcomm₂, hx]
  obtain ⟨z, hz⟩ := hexB₁ (f₂ y) hb₂
  obtain ⟨w, rfl⟩ := hf₁ z
  have hy : a₁ w = y := hf₂ (by rw [hcomm₁, hz])
  rw [← hy, hA_comp]




set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exact_four_lemma_surjective
    {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄]
    (a₁ : A₁ →+ A₂) (a₂ : A₂ →+ A₃) (a₃ : A₃ →+ A₄)
    (b₁ : B₁ →+ B₂) (b₂ : B₂ →+ B₃) (b₃ : B₃ →+ B₄)
    (f₁ : A₁ →+ B₁) (f₂ : A₂ →+ B₂) (f₃ : A₃ →+ B₃) (f₄ : A₄ →+ B₄)
    (hcomm₁ : ∀ x, f₂ (a₁ x) = b₁ (f₁ x))
    (hcomm₂ : ∀ x, f₃ (a₂ x) = b₂ (f₂ x))
    (hcomm₃ : ∀ x, f₄ (a₃ x) = b₃ (f₃ x))
    (hexA₂ : ∀ x, a₃ x = 0 → ∃ y, a₂ y = x)
    (hexB₁ : ∀ x, b₂ x = 0 → ∃ y, b₁ y = x)
    (hB_comp : ∀ x, b₃ (b₂ x) = 0)
    (hf₁ : Function.Surjective f₁)
    (hf₃ : Function.Surjective f₃)
    (hf₄ : Function.Injective f₄) :
    Function.Surjective f₂ := by
  intro y
  obtain ⟨x₃, hx₃⟩ := hf₃ (b₂ y)
  have ha₃ : a₃ x₃ = 0 := hf₄ (by rw [hcomm₃, hx₃, hB_comp, map_zero])
  obtain ⟨x₂, rfl⟩ := hexA₂ x₃ ha₃
  have hb₂ : b₂ (y - f₂ x₂) = 0 := by
    rw [map_sub, ← hcomm₂, hx₃, sub_self]
  obtain ⟨z₁, hz₁⟩ := hexB₁ (y - f₂ x₂) hb₂
  obtain ⟨x₁, rfl⟩ := hf₁ z₁
  refine ⟨x₂ + a₁ x₁, ?_⟩
  rw [map_add, hcomm₁, hz₁, add_sub_cancel]


end PolynomialGoldbach

end
end
