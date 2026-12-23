import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_015
import Conjectures.CenterManuscripts.BaysDagger.B_011
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_009

section BaysSec_165




 
























































































 

 public section

noncomputable section

open Finset

open scoped ENNReal

namespace MvPolynomial

 

section EvalZeroAt

variable {σ R : Type*} [CommRing R] [DecidableEq σ]

 
def evalZeroAt (t : σ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun s ↦ if s = t then 0 else X s

theorem coeff_evalZeroAt (t : σ) (P : MvPolynomial σ R) (ν : σ →₀ ℕ) :
    (evalZeroAt t P).coeff ν = if ν t = 0 then P.coeff ν else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ a =>
      by_cases hμ : μ t = 0
      · have hprod : (μ.prod fun s k ↦ (if s = t then (0 : MvPolynomial σ R) else X s) ^ k)
            = μ.prod fun s k ↦ X s ^ k :=
          Finset.prod_congr rfl fun s hs ↦ by
            have hst : s ≠ t := fun hc ↦ (Finsupp.mem_support_iff.mp hs) (hc ▸ hμ)
            simp [hst]
        have hev : evalZeroAt t (monomial μ a) = monomial μ a := by
          rw [evalZeroAt, aeval_monomial, hprod, MvPolynomial.algebraMap_eq, ← monomial_eq]
        rw [hev]
        split_ifs with hν
        · rfl
        · have hne : μ ≠ ν := fun hc ↦ hν (hc ▸ hμ)
          simp [MvPolynomial.coeff_monomial, hne]
      · have hts : t ∈ μ.support := Finsupp.mem_support_iff.mpr hμ
        have hev : evalZeroAt t (monomial μ a) = 0 := by
          rw [evalZeroAt, aeval_monomial]
          have hz : (μ.prod fun s k ↦ (if s = t then (0 : MvPolynomial σ R) else X s) ^ k) = 0 := by
            rw [Finsupp.prod, ← Finset.prod_erase_mul _ _ hts]
            simp [hμ]
          rw [hz, mul_zero]
        rw [hev]
        split_ifs with hν
        · have hne : μ ≠ ν := fun hc ↦ hμ (hc ▸ hν)
          simp [MvPolynomial.coeff_monomial, hne]
        · simp
  | add p q hp hq =>
      have hsum : ((evalZeroAt t p + evalZeroAt t q).coeff ν)
          = (evalZeroAt t p).coeff ν + (evalZeroAt t q).coeff ν := by simp
      have hpq : ((p + q).coeff ν) = p.coeff ν + q.coeff ν := by simp
      rw [map_add, hsum, hp, hq, hpq]
      split_ifs <;> simp

theorem coeff_evalZeroAt_ne_zero {t : σ} {P : MvPolynomial σ R} {ν : σ →₀ ℕ}
    (h : (evalZeroAt t P).coeff ν ≠ 0) : ν t = 0 ∧ P.coeff ν ≠ 0 := by
  rw [coeff_evalZeroAt] at h
  by_cases hν : ν t = 0
  · exact ⟨hν, by rwa [ite_eq_left hν] at h⟩
  · exact absurd (ite_eq_right hν) h

theorem weightedOrder_le_weightedOrder_evalZeroAt (w : σ → ℝ≥0∞) (t : σ)
    (P : MvPolynomial σ R) :
    weightedOrder w P ≤ weightedOrder w (evalZeroAt t P) :=
  le_weightedOrder fun _ hν ↦
    weightedOrder_le_of_coeff_ne_zero (coeff_evalZeroAt_ne_zero hν).2

end EvalZeroAt

 

section Commute

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem evalZeroAt_X_self {σ R : Type*} [CommRing R] [DecidableEq σ] (t : σ) :
    evalZeroAt t (X t : MvPolynomial σ R) = 0 := by simp [evalZeroAt]

omit [Fintype ι] [DecidableEq ι] in
theorem evalZeroAt_X_of_ne {σ R : Type*} [CommRing R] [DecidableEq σ] {s t : σ} (h : s ≠ t) :
    evalZeroAt t (X s : MvPolynomial σ R) = X s := by simp [evalZeroAt, h]

 
def zeroAt (t : κ × ι) (M : κ → ι → K) : κ → ι → K :=
  fun h i ↦ if (h, i) = t then 0 else M h i

omit [Fintype ι] in
theorem zeroAt_apply_of_ne {t : κ × ι} (M : κ → ι → K) {h : κ} {i : ι}
    (hc : ((h, i) : κ × ι) ≠ t) : zeroAt t M h i = M h i := by simp [zeroAt, hc]


 
theorem evalZeroAt_substFormInv {i₀ : κ → ι} (M : κ → ι → K) {t : κ × ι} (ht : t.2 ≠ i₀ t.1)
    (P : MvPolynomial (κ × ι) K) :
    evalZeroAt t (substFormInv i₀ M P) = substFormInv i₀ (zeroAt t M) (evalZeroAt t P) := by
  have key : (evalZeroAt t).comp (substFormInv i₀ M)
      = (substFormInv i₀ (zeroAt t M)).comp (evalZeroAt t) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    have hne : ((h, i₀ h) : κ × ι) ≠ t := fun hc ↦ ht (by rw [← hc])
    simp only [AlgHom.comp_apply]
    by_cases hi : i = i₀ h
    · subst hi
      have hsum : ∑ i' ∈ univ.erase (i₀ h), evalZeroAt t (C (M h i') * X ((h, i') : κ × ι))
          = ∑ i' ∈ univ.erase (i₀ h), C (zeroAt t M h i') * X ((h, i') : κ × ι) := by
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
        by_cases hc : ((h, i') : κ × ι) = t
        · rw [hc, evalZeroAt_X_self, mul_zero, zeroAt]
          simp [← hc]
        · rw [evalZeroAt_X_of_ne hc, zeroAt_apply_of_ne M hc]
      rw [evalZeroAt_X_of_ne hne, substFormInv_X_self, substFormInv_X_self,
        zeroAt_apply_of_ne M hne, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        map_sub, evalZeroAt_X_of_ne hne, map_sum, hsum]
    · rw [substFormInv_X_of_ne i₀ M hi]
      by_cases hc : ((h, i) : κ × ι) = t
      · rw [hc, evalZeroAt_X_self, map_zero]
      · rw [evalZeroAt_X_of_ne hc, substFormInv_X_of_ne i₀ _ hi]
  exact congrArg (fun f ↦ f P) key

end Commute

 

section Elim

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]




 
theorem exists_layer {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} {M : κ → ι → K}
    (hM : ∀ h, M h (i₀ h) ≠ 0) {t : κ × ι} (ht : t.2 ≠ i₀ t.1)
    {r : κ → ℕ} {P : MvPolynomial (κ × ι) K} (hP0 : P ≠ 0) (hP : IsMultiHomogeneous r P) :
    ∃ (e : κ × ι →₀ ℕ) (Q : MvPolynomial (κ × ι) K), (∀ s, s ≠ t → e s = 0) ∧ Q ≠ 0 ∧
      (∀ ν, Q.coeff ν ≠ 0 → Q.coeff ν = P.coeff (ν + e)) ∧
      (∀ ν ∈ Q.support, ν t = 0) ∧
      (∃ r' : κ → ℕ, (∀ h, r' h ≤ r h) ∧ IsMultiHomogeneous r' Q) ∧
      formIndex d M P ≤ formIndex d (zeroAt t M) Q := by
  classical
  obtain ⟨t₁, t₂⟩ := t
  have hsupp : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun hc ↦ hP0 (support_eq_empty.mp hc)
  have hSne : (P.support.image fun ν ↦ ν ((t₁, t₂) : κ × ι)).Nonempty := hsupp.image _
  set k := (P.support.image fun ν ↦ ν ((t₁, t₂) : κ × ι)).min' hSne with hkdef
  have hkle : ∀ ν ∈ P.support, k ≤ ν ((t₁, t₂) : κ × ι) := fun ν hν ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hν)
  obtain ⟨ν₀, hν₀, hν₀t⟩ : ∃ ν₀ ∈ P.support, ν₀ ((t₁, t₂) : κ × ι) = k :=
    Finset.mem_image.mp (Finset.min'_mem _ hSne)
  set e : κ × ι →₀ ℕ := Finsupp.single ((t₁, t₂) : κ × ι) k with hedef
  have hezero : ∀ s, s ≠ ((t₁, t₂) : κ × ι) → e s = 0 := fun s hs ↦ by
    rw [hedef, Finsupp.single_apply, ite_eq_right (Ne.symm hs)]
  have hele : ∀ ν ∈ P.support, e ≤ ν := by
    intro ν hν s
    rcases eq_or_ne s ((t₁, t₂) : κ × ι) with rfl | hs
    · rw [hedef, Finsupp.single_eq_same]
      exact hkle ν hν
    · rw [hezero s hs]
      exact Nat.zero_le _
  have hmod : modMonomial P e = 0 := by
    ext ν
    by_cases hle : e ≤ ν
    · rw [coeff_modMonomial_of_le _ hle]
      simp
    · rw [coeff_modMonomial_of_not_le _ hle]
      have hns : ν ∉ P.support := fun hc ↦ hle (hele ν hc)
      simp [notMem_support_iff.mp hns]
  have hPR : monomial e 1 * divMonomial P e = P := by
    have h := divMonomial_add_modMonomial P e
    rwa [hmod, add_zero] at h
  set R := divMonomial P e with hRdef
  have hcoeffR : ∀ ν, R.coeff ν = P.coeff (ν + e) := fun ν ↦ by
    rw [hRdef, coeff_divMonomial, add_comm]
  set Q := evalZeroAt ((t₁, t₂) : κ × ι) R with hQdef
  have hcoeffQ : ∀ ν, Q.coeff ν ≠ 0 → Q.coeff ν = P.coeff (ν + e) := by
    intro ν hν
    rw [hQdef, coeff_evalZeroAt, ite_eq_left (coeff_evalZeroAt_ne_zero (by rwa [← hQdef])).1,
      hcoeffR]
  have hsuppQ : ∀ ν ∈ Q.support, ν ((t₁, t₂) : κ × ι) = 0 := fun ν hν ↦
    (coeff_evalZeroAt_ne_zero (by rw [← hQdef]; exact mem_support_iff.mp hν)).1
  have hQ0 : Q ≠ 0 := by
    have hle0 : e ≤ ν₀ := hele ν₀ hν₀
    refine fun hc ↦ (mem_support_iff.mp hν₀) ?_
    have hcq : Q.coeff (ν₀ - e) = 0 := by rw [hc]; simp
    rw [hQdef, coeff_evalZeroAt] at hcq
    have hz : (ν₀ - e) ((t₁, t₂) : κ × ι) = 0 := by
      have : e ((t₁, t₂) : κ × ι) = k := by rw [hedef, Finsupp.single_eq_same]
      simp [Finsupp.tsub_apply, this, hν₀t]
    rw [ite_eq_left hz, hcoeffR, tsub_add_cancel_of_le hle0] at hcq
    exact hcq
  refine ⟨e, Q, hezero, hQ0, hcoeffQ, hsuppQ,
    ⟨fun h ↦ r h - ∑ i, e (h, i), fun h ↦ Nat.sub_le _ _, ?_⟩, ?_⟩
  · intro ν hν h
    have hPc : P.coeff (ν + e) ≠ 0 := by rw [← hcoeffQ ν hν]; exact hν
    have hr := hP hPc h
    have hsplit : ∑ i, (ν + e) (h, i) = (∑ i, ν (h, i)) + ∑ i, e (h, i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    change ∑ i, ν (h, i) = r h - ∑ i, e (h, i)
    omega
  · have hne : ((t₁, i₀ t₁) : κ × ι) ≠ (t₁, t₂) := fun hc ↦ ht (congrArg Prod.snd hc).symm
    have hM' : ∀ h, zeroAt ((t₁, t₂) : κ × ι) M h (i₀ h) ≠ 0 := by
      intro h
      rw [zeroAt_apply_of_ne M (fun hc ↦ ht (by rw [← hc]))]
      exact hM h
    have hw : formWeight i₀ d ((t₁, t₂) : κ × ι) = 0 := by simp [formWeight, ht]
    have hXt : substFormInv i₀ M (X ((t₁, t₂) : κ × ι)) = X (t₁, t₂) :=
      substFormInv_X_of_ne i₀ M ht
    have hmone : substFormInv i₀ M (monomial e 1) = monomial e 1 := by
      rw [hedef, ← X_pow_eq_monomial, map_pow, hXt]
    have hsubP : substFormInv i₀ M P = monomial e 1 * substFormInv i₀ M R := by
      rw [← hPR, map_mul, hmone]
    have hweight : Finsupp.weight (formWeight i₀ d) e = 0 := by
      rw [hedef, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), hw, smul_zero]
    rw [formIndex_eq_weightedOrder hd hM, formIndex_eq_weightedOrder hd hM', hsubP,
      weightedOrder_mul (formWeight_ne_top i₀ d), weightedOrder_monomial one_ne_zero, hweight,
      zero_add, hQdef, ← evalZeroAt_substFormInv M ht]
    exact weightedOrder_le_weightedOrder_evalZeroAt _ _ _

end Elim

 

section ElimSet

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

 
def zeroOut (T : Finset (κ × ι)) (M : κ → ι → K) : κ → ι → K :=
  fun h i ↦ if (h, i) ∈ T then 0 else M h i

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem zeroOut_empty (M : κ → ι → K) : zeroOut ∅ M = M := by
  funext h i
  simp [zeroOut]

omit [Fintype ι] [Fintype κ] in
theorem zeroOut_zeroAt (t : κ × ι) (T : Finset (κ × ι)) (M : κ → ι → K) :
    zeroOut T (zeroAt t M) = zeroOut (insert t T) M := by
  funext h i
  simp only [zeroOut, zeroAt, Finset.mem_insert]
  split_ifs <;> tauto

omit [Fintype ι] [Fintype κ] in
theorem zeroOut_apply_of_mem {T : Finset (κ × ι)} (M : κ → ι → K) {h : κ} {i : ι}
    (hc : ((h, i) : κ × ι) ∈ T) : zeroOut T M h i = 0 := by simp [zeroOut, hc]

omit [Fintype ι] [Fintype κ] in
theorem zeroOut_apply_of_notMem {T : Finset (κ × ι)} (M : κ → ι → K) {h : κ} {i : ι}
    (hc : ((h, i) : κ × ι) ∉ T) : zeroOut T M h i = M h i := by simp [zeroOut, hc]




 
theorem exists_elimination {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} (T : Finset (κ × ι)) :
    (∀ t ∈ T, t.2 ≠ i₀ t.1) → ∀ (M : κ → ι → K), (∀ h, M h (i₀ h) ≠ 0) →
      ∀ (r : κ → ℕ) (P : MvPolynomial (κ × ι) K), P ≠ 0 → IsMultiHomogeneous r P →
      ∃ (k : κ × ι →₀ ℕ) (Q : MvPolynomial (κ × ι) K),
        (∀ s, s ∉ T → k s = 0) ∧ Q ≠ 0 ∧
        (∀ ν, Q.coeff ν ≠ 0 → Q.coeff ν = P.coeff (ν + k)) ∧
        (∀ t ∈ T, ∀ ν ∈ Q.support, ν t = 0) ∧
        (∃ r' : κ → ℕ, (∀ h, r' h ≤ r h) ∧ IsMultiHomogeneous r' Q) ∧
        formIndex d M P ≤ formIndex d (zeroOut T M) Q := by
  classical
  induction T using Finset.induction with
  | empty =>
      intro _ M _ r P hP0 hP
      refine ⟨0, P, fun s _ ↦ rfl, hP0, fun ν _ ↦ by simp, fun t ht ↦ absurd ht (by simp),
        ⟨r, fun _ ↦ le_rfl, hP⟩, ?_⟩
      rw [zeroOut_empty]
  | insert t T htT ih =>
      intro hT M hM r P hP0 hP
      have htne : t.2 ≠ i₀ t.1 := hT t (Finset.mem_insert_self t T)
      obtain ⟨e, P₁, hezero, hP₁0, hP₁coeff, hP₁supp, ⟨r₁, hr₁, hP₁⟩, hP₁idx⟩ :=
        exists_layer hd hM htne hP0 hP
      have hM₁ : ∀ h, zeroAt t M h (i₀ h) ≠ 0 := by
        intro h
        rw [zeroAt_apply_of_ne M (fun hc ↦ htne (by rw [← hc]))]
        exact hM h
      obtain ⟨k, Q, hkzero, hQ0, hQcoeff, hQsupp, ⟨r₂, hr₂, hQ⟩, hQidx⟩ :=
        ih (fun t' ht' ↦ hT t' (Finset.mem_insert_of_mem ht')) (zeroAt t M) hM₁ r₁ P₁ hP₁0 hP₁
      have hkt : k t = 0 := hkzero t htT
      have hQt : ∀ ν, Q.coeff ν ≠ 0 → ν t = 0 := by
        intro ν hν
        have h1 : P₁.coeff (ν + k) ≠ 0 := by rw [← hQcoeff ν hν]; exact hν
        have h2 := hP₁supp (ν + k) (mem_support_iff.mpr h1)
        simpa [hkt] using h2
      refine ⟨k + e, Q, ?_, hQ0, ?_, ?_, ⟨r₂, fun h ↦ (hr₂ h).trans (hr₁ h), hQ⟩, ?_⟩
      · intro s hs
        rw [Finset.mem_insert] at hs
        push Not at hs
        simp [hkzero s hs.2, hezero s hs.1]
      · intro ν hν
        have h1 : P₁.coeff (ν + k) ≠ 0 := by rw [← hQcoeff ν hν]; exact hν
        rw [hQcoeff ν hν, hP₁coeff (ν + k) h1, add_assoc]
      · intro t' ht' ν hν
        rw [Finset.mem_insert] at ht'
        rcases ht' with rfl | ht'
        · exact hQt ν (mem_support_iff.mp hν)
        · exact hQsupp t' ht' ν hν
      · rw [← zeroOut_zeroAt]
        exact le_trans hP₁idx hQidx

end ElimSet

 

theorem sum_single_apply {α : Type*} [Fintype α] (c : α → ℕ) (a : α) :
    (∑ b, Finsupp.single b (c b)) a = c a := by
  classical
  rw [Finset.sum_apply',
    Finset.sum_eq_single_of_mem (f := fun b ↦ (Finsupp.single b (c b) : α →₀ ℕ) a) a
      (Finset.mem_univ a) (fun b _ hb ↦ by simp [hb])]
  exact Finsupp.single_eq_same

theorem monomial_eq_prod_X_pow {σ K : Type*} [Field K] [Fintype σ] (ν : σ →₀ ℕ) (a : K) :
    monomial ν a = C a * ∏ p : σ, X p ^ ν p := by
  classical
  rw [monomial_eq, Finsupp.prod]
  refine congrArg _ (Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ ?_)
  rw [Finsupp.notMem_support_iff.mp hp, pow_zero]

section DeHom

variable {K : Type*} [Field K] {κ ι : Type*} [DecidableEq ι]


 
def deHom (i₀ i₁ : κ → ι) : MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial κ K :=
  aeval fun p : κ × ι ↦ if p.2 = i₀ p.1 then X p.1 else if p.2 = i₁ p.1 then 1 else 0

variable (i₀ i₁ : κ → ι)

@[simp]
theorem deHom_X_i₀ (h : κ) : deHom i₀ i₁ (X ((h, i₀ h) : κ × ι)) = (X h : MvPolynomial κ K) := by
  simp [deHom]

theorem deHom_X_i₁ {h : κ} (hne : i₁ h ≠ i₀ h) :
    deHom i₀ i₁ (X ((h, i₁ h) : κ × ι)) = (1 : MvPolynomial κ K) := by
  simp [deHom, hne]

theorem deHom_X_other {h : κ} {i : ι} (h0 : i ≠ i₀ h) (h1 : i ≠ i₁ h) :
    deHom i₀ i₁ (X ((h, i) : κ × ι)) = (0 : MvPolynomial κ K) := by
  simp [deHom, h0, h1]

variable [Finite ι] [Fintype κ]

omit [DecidableEq ι] in
 
def blockProj (ν : κ × ι →₀ ℕ) : κ →₀ ℕ :=
  ∑ h, Finsupp.single h (ν (h, i₀ h))

omit [DecidableEq ι] [Finite ι] in
theorem blockProj_apply (ν : κ × ι →₀ ℕ) (h : κ) : blockProj i₀ ν h = ν (h, i₀ h) :=
  sum_single_apply _ h

 
theorem deHom_monomial (hne : ∀ h, i₁ h ≠ i₀ h) {ν : κ × ι →₀ ℕ}
    (hdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → ν (h, i) = 0) (a : K) :
    deHom i₀ i₁ (monomial ν a) = monomial (blockProj i₀ ν) a := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hblock : ∀ h : κ, ∏ i, deHom i₀ i₁ (X ((h, i) : κ × ι)) ^ ν (h, i)
      = (X h : MvPolynomial κ K) ^ ν (h, i₀ h) := by
    intro h
    rw [Finset.prod_eq_single_of_mem (i₀ h) (Finset.mem_univ _) (fun i _ hi ↦ ?_), deHom_X_i₀]
    by_cases h1 : i = i₁ h
    · rw [h1, deHom_X_i₁ i₀ i₁ (hne h), one_pow]
    · rw [deHom_X_other i₀ i₁ hi h1, hdrop h i hi h1, pow_zero]
  rw [monomial_eq_prod_X_pow, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
    map_prod, Fintype.prod_prod_type]
  simp only [map_pow]
  rw [Finset.prod_congr rfl fun h _ ↦ hblock h, blockProj, prod_X_pow_eq_monomial_finset_sum,
    C_mul_monomial, mul_one]

end DeHom

 

section Compare

variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] (i₀ i₁ : κ → ι) {M : κ → ι → K}

omit [Fintype ι] [Fintype κ] in
theorem evalZeroAt_eq_self_iff {t : κ × ι} {P : MvPolynomial (κ × ι) K} :
    evalZeroAt t P = P ↔ ∀ ν ∈ P.support, ν t = 0 := by
  constructor
  · intro h ν hν
    rw [← h] at hν
    exact (coeff_evalZeroAt_ne_zero (mem_support_iff.mp hν)).1
  · intro h
    ext ν
    rw [coeff_evalZeroAt]
    split_ifs with hν
    · rfl
    · exact (notMem_support_iff.mp fun hc ↦ hν (h ν hc)).symm

omit [Fintype κ] [DecidableEq κ] in
 
theorem deHom_substFormInv (hne : ∀ h, i₁ h ≠ i₀ h) (hM1 : ∀ h, M h (i₀ h) = 1)
    (P : MvPolynomial (κ × ι) K) :
    deHom i₀ i₁ (substFormInv i₀ M P)
      = taylorAt (fun h ↦ -(M h (i₁ h))) (deHom i₀ i₁ P) := by
  have key : (deHom i₀ i₁).comp (substFormInv i₀ M)
      = (taylorAt (fun h ↦ -(M h (i₁ h)))).comp (deHom i₀ i₁) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    simp only [AlgHom.comp_apply]
    by_cases hi : i = i₀ h
    · subst hi
      have hsum : ∑ i ∈ univ.erase (i₀ h), deHom i₀ i₁ (C (M h i) * X ((h, i) : κ × ι))
          = C (M h (i₁ h)) := by
        rw [Finset.sum_eq_single_of_mem (i₁ h)
          (Finset.mem_erase.mpr ⟨hne h, Finset.mem_univ _⟩) (fun i hi hi1 ↦ ?_)]
        · rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
            deHom_X_i₁ i₀ i₁ (hne h), mul_one]
        · rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
            deHom_X_other i₀ i₁ (Finset.mem_erase.mp hi).1 hi1, mul_zero]
      rw [substFormInv_X_self, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        map_sub, deHom_X_i₀, map_sum, hsum, hM1 h, inv_one, map_one, one_mul,
        taylorAt_X]
      rw [map_neg]
      ring
    · rw [substFormInv_X_of_ne i₀ M hi]
      by_cases h1 : i = i₁ h
      · rw [h1, deHom_X_i₁ i₀ i₁ (hne h), map_one]
      · rw [deHom_X_other i₀ i₁ hi h1, map_zero]
  exact congrArg (fun f ↦ f P) key

omit [Fintype ι] [Fintype κ] in
theorem zeroAt_eq_self {t : κ × ι} (M : κ → ι → K) (ht : M t.1 t.2 = 0) : zeroAt t M = M := by
  obtain ⟨t₁, t₂⟩ := t
  funext h i
  simp only [zeroAt]
  split_ifs with hc
  · have h1 : h = t₁ := congrArg Prod.fst hc
    have h2 : i = t₂ := congrArg Prod.snd hc
    subst h1
    subst h2
    exact ht.symm
  · rfl

omit [DecidableEq κ] in



 
theorem deHom_coeff_correspondence (hne : ∀ h, i₁ h ≠ i₀ h) {r : κ → ℕ}
    {S : MvPolynomial (κ × ι) K} (hS : IsMultiHomogeneous r S)
    (hSdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → ∀ ν ∈ S.support, ν (h, i) = 0) :
    (∀ ν ∈ S.support, (deHom i₀ i₁ S).coeff (blockProj i₀ ν) = S.coeff ν) ∧
      ∀ l : κ →₀ ℕ, (deHom i₀ i₁ S).coeff l ≠ 0 → ∃ ν ∈ S.support, blockProj i₀ ν = l := by
  classical
  have hdeHom : deHom i₀ i₁ S
      = ∑ ν ∈ S.support, monomial (blockProj i₀ ν) (S.coeff ν) := by
    conv_lhs => rw [S.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun ν hν ↦
      deHom_monomial i₀ i₁ hne (fun h i hi0 hi1 ↦ hSdrop h i hi0 hi1 ν hν) _
  have hpair : ∀ ν ∈ S.support, ∀ h, ν (h, i₀ h) + ν (h, i₁ h) = r h := by
    intro ν hν h
    rw [← hS (mem_support_iff.mp hν) h,
      ← Finset.sum_subset (Finset.subset_univ ({i₀ h, i₁ h} : Finset ι))
        (fun i _ hi ↦ hSdrop h i (fun hc ↦ hi (by simp [hc])) (fun hc ↦ hi (by simp [hc])) ν hν),
      Finset.sum_pair (Ne.symm (hne h))]
  have hinj : ∀ ν ∈ S.support, ∀ ν' ∈ S.support, blockProj i₀ ν = blockProj i₀ ν' → ν = ν' := by
    intro ν hν ν' hν' hbp
    ext p
    obtain ⟨h, i⟩ := p
    have h0 : ν (h, i₀ h) = ν' (h, i₀ h) := by
      rw [← blockProj_apply i₀ ν h, ← blockProj_apply i₀ ν' h, hbp]
    by_cases hi0 : i = i₀ h
    · rw [hi0]; exact h0
    · by_cases hi1 : i = i₁ h
      · have e1 := hpair ν hν h
        have e2 := hpair ν' hν' h
        rw [hi1]
        omega
      · rw [hSdrop h i hi0 hi1 ν hν, hSdrop h i hi0 hi1 ν' hν']
  refine ⟨fun ν hν ↦ ?_, fun l hl ↦ ?_⟩
  · rw [hdeHom, coeff_sum, Finset.sum_eq_single_of_mem ν hν (fun ν' hν' hne' ↦ ?_)]
    · simp [coeff_monomial]
    · rw [coeff_monomial]
      exact ite_eq_right (fun hc ↦ hne' (hinj ν' hν' ν hν hc))
  · by_contra hc
    push Not at hc
    rw [hdeHom, coeff_sum] at hl
    exact hl (Finset.sum_eq_zero fun ν hν ↦ by
      rw [coeff_monomial]
      exact ite_eq_right (hc ν hν))

omit [DecidableEq κ] in

 
theorem formIndex_eq_index_deHom {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (hne : ∀ h, i₁ h ≠ i₀ h)
    (hM1 : ∀ h, M h (i₀ h) = 1) (hMdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → M h i = 0)
    {r : κ → ℕ} {Q : MvPolynomial (κ × ι) K} (hQ : IsMultiHomogeneous r Q)
    (hQdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → ∀ ν ∈ Q.support, ν (h, i) = 0) :
    formIndex d M Q = index d (fun h ↦ -(M h (i₁ h))) (deHom i₀ i₁ Q) := by
  classical
  have hM0 : ∀ h, M h (i₀ h) ≠ 0 := fun h ↦ by rw [hM1 h]; exact one_ne_zero
  have hRdrop : ∀ (h : κ) (i : ι), i ≠ i₀ h → i ≠ i₁ h →
      ∀ ν ∈ (substFormInv i₀ M Q).support, ν (h, i) = 0 := by
    intro h i hi0 hi1
    have hQt : evalZeroAt ((h, i) : κ × ι) Q = Q :=
      evalZeroAt_eq_self_iff.mpr (fun ν hν ↦ hQdrop h i hi0 hi1 ν hν)
    have hcomm := evalZeroAt_substFormInv (t := ((h, i) : κ × ι)) M hi0 Q
    rw [hQt, zeroAt_eq_self M (hMdrop h i hi0 hi1)] at hcomm
    exact evalZeroAt_eq_self_iff.mp hcomm
  obtain ⟨hcoeff, hsurj⟩ :=
    deHom_coeff_correspondence i₀ i₁ hne (hQ.substFormInv i₀ M) hRdrop
  have hwt : ∀ ν : κ × ι →₀ ℕ,
      Finsupp.weight (fun h ↦ ENNReal.ofReal (d h)⁻¹) (blockProj i₀ ν)
        = Finsupp.weight (formWeight i₀ d) ν := by
    intro ν
    rw [weight_formWeight hd, Finsupp.weight_ofReal_inv d hd,
      Finsupp.sum_fintype _ _ (by simp)]
    exact congrArg _ (Finset.sum_congr rfl fun h _ ↦ by rw [blockProj_apply])
  have hord : weightedOrder (formWeight i₀ d) (substFormInv i₀ M Q)
      = weightedOrder (fun h ↦ ENNReal.ofReal (d h)⁻¹)
          (deHom i₀ i₁ (substFormInv i₀ M Q)) := by
    refine le_antisymm (le_weightedOrder fun l hl ↦ ?_) (le_weightedOrder fun ν hν ↦ ?_)
    · obtain ⟨ν, hν, rfl⟩ := hsurj l hl
      rw [hwt]
      exact weightedOrder_le_of_coeff_ne_zero (mem_support_iff.mp hν)
    · rw [← hwt ν]
      exact weightedOrder_le_of_coeff_ne_zero
        (by rw [hcoeff ν (mem_support_iff.mpr hν)]; exact hν)
  rw [formIndex_eq_weightedOrder hd hM0, index_eq_weightedOrder d hd,
    ← deHom_substFormInv i₀ i₁ hne hM1]
  exact hord

end Compare

end MvPolynomial
end
end
end BaysSec_165

section BaysSec_166




 
























































































 

 public section

open Module

section Core

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]



 
noncomputable def evertseConst (A : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => max (evertseConst A m) (max (m * evertseConst A m) (max (m * A * evertseConst A m)
      (2 * max 1 (m * (2 * max (m * A * evertseConst A m) 1)))))

 
theorem one_le_evertseConst (A : ℝ) (m : ℕ) : 1 ≤ evertseConst A m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans (le_max_left _ _)

namespace AbsoluteValue

 
private theorem bp166_apply_sum_fin_le_mul (v : AbsoluteValue K ℝ) {n : ℕ} (f : Fin n → K) {b : ℝ}
    (h : ∀ i, v (f i) ≤ b) : v (∑ i, f i) ≤ n * b := by
  calc v (∑ i, f i) ≤ ∑ i, v (f i) := v.sum_le _ _
    _ ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ ↦ h i
    _ = n * b := by simp

 
private theorem bp166_apply_sum_fin_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v)
    {n : ℕ} (f : Fin n → K) {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, v (f i) ≤ b) :
    v (∑ i, f i) ≤ b :=
  Finset.sum_induction f (fun y ↦ v y ≤ b) (fun a c ha hc ↦ (hv a c).trans (max_le ha hc))
    (by simpa using hb) fun i _ ↦ h i




 
private theorem bp166_exists_reduction {m : ℕ} (v : AbsoluteValue K ℝ) {a : Fin (m + 1) → Fin (m + 1) → K}
    (ha : LinearIndependent K a) {ν : Fin (m + 1) → ℝ} (hν : ∀ k, 0 < ν k) :
    ∃ k₀ : Fin (m + 1), ∃ β : Fin m → K,
      (∀ j : Fin m, a k₀ j.castSucc = ∑ i, β i * a (k₀.succAbove i) j.castSucc) ∧
      (∀ i, v (β i) * ν (k₀.succAbove i) ≤ ν k₀) ∧
      LinearIndependent K fun i (j : Fin m) ↦ a (k₀.succAbove i) j.castSucc := by
  set ρ : (Fin (m + 1) → K) →ₗ[K] (Fin m → K) := LinearMap.funLeft K K Fin.castSucc with hρ
  set r : Fin (m + 1) → Fin m → K := fun k j ↦ a k j.castSucc with hr
  have hr' : r = ρ ∘ a := rfl
  have hnot : ¬ LinearIndependent K r := fun h ↦ by
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨α, hα, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hnot
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k ↦ v (α k) * ν k)
    Finset.univ_nonempty
  have hα₀ : α k₀ ≠ 0 := by
    intro h0
    have h1 := hk₀ i₀ (Finset.mem_univ _)
    rw [h0, map_zero, zero_mul] at h1
    have : 0 < v (α i₀) * ν i₀ := mul_pos (v.pos hi₀) (hν i₀)
    linarith
  have hv₀ : 0 < v (α k₀) := v.pos hα₀
  have hrel : ∀ j : Fin m, a k₀ j.castSucc =
      ∑ i, -α (k₀.succAbove i) / α k₀ * a (k₀.succAbove i) j.castSucc := by
    intro j
    have hj := congrFun hα j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hr] at hj
    rw [Fin.sum_univ_succAbove _ k₀] at hj
    have : ∑ i, -α (k₀.succAbove i) / α k₀ * a (k₀.succAbove i) j.castSucc =
        -(∑ i, α (k₀.succAbove i) * a (k₀.succAbove i) j.castSucc) / α k₀ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, eq_div_iff hα₀]
    linear_combination hj
  refine ⟨k₀, fun i ↦ -α (k₀.succAbove i) / α k₀, hrel, fun i ↦ ?_, ?_⟩
  · simp only
    rw [map_div₀, v.map_neg, div_mul_eq_mul_div, div_le_iff₀ hv₀]
    have := hk₀ (k₀.succAbove i) (Finset.mem_univ _)
    linarith
  · refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
    have htop : Submodule.span K (Set.range r) = ⊤ := by
      rw [hr', Set.range_comp, Submodule.span_image,
        ha.span_eq_top_of_card_eq_finrank (by simp), Submodule.map_top,
        LinearMap.range_eq_top]
      exact LinearMap.funLeft_surjective_of_injective K K _ (Fin.castSucc_injective m)
    rw [← htop]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove k₀ k with rfl | ⟨i, rfl⟩
    · have : r k = ∑ i, (-α (k.succAbove i) / α k) • r (k.succAbove i) := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hr]
        exact hrel j
      rw [this]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.subset_span ⟨i, rfl⟩



 
private theorem bp166_exists_solve {m : ℕ} (L : Fin m → E →ₗ[K] K) {x y : Fin m → E}
    (hxy : ∀ j, x j ∈ Submodule.span K (Set.range y))
    (hL : LinearIndependent K fun i j ↦ L i (x j)) (x₀ : E) :
    ∃ γ : Fin m → K, ∀ i, L i x₀ = ∑ j, γ j * L i (y j) := by
  classical
  set M : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ L i (x j)
  have hM : IsUnit M := Matrix.linearIndependent_row_iff_isUnit.1 hL
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hM fun i ↦ L i x₀
  have hu : ∑ j, c j • x j ∈ Submodule.span K (Set.range y) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hxy j)
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hu
  refine ⟨γ, fun i ↦ ?_⟩
  have h1 := congrFun hc i
  simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at h1
  have h2 := congrArg (L i) hγ
  simp only [map_sum, map_smul, smul_eq_mul] at h2
  rw [← h1, h2]
  exact Finset.sum_congr rfl fun j _ ↦ by ring




 
private theorem bp166_step_bounds (v : AbsoluteValue K ℝ) (τ : ℕ → ℝ) (hτ0 : ∀ n, 0 ≤ τ n)
    (hτ : ∀ (n : ℕ) (f : Fin n → K) (b : ℝ), 0 ≤ b → (∀ i, v (f i) ≤ b) → v (∑ i, f i) ≤ τ n * b)
    {m : ℕ} {Av Cv : ℝ} (hAv : 0 ≤ Av) (hCv : 0 ≤ Cv)
    {L₀ : E →ₗ[K] K} {L' : Fin m → E →ₗ[K] K} {β : Fin m → K} {V : Submodule K E}
    (hrel : ∀ u ∈ V, L₀ u = ∑ i, β i * L' i u)
    {y' : Fin m → E} (hy'V : ∀ j, y' j ∈ V) {x₀ : E} {γ ξ : Fin m → K}
    (hγ : ∀ i, L' i x₀ = ∑ j, γ j * L' i (y' j)) (hξ : ∀ j, v (ξ j + γ j) ≤ Av)
    {ν₀ μ₀ : ℝ} {ν' μ' : Fin m → ℝ} (hν₀ : 0 < ν₀) (hν' : ∀ i, 0 < ν' i)
    (hμ' : ∀ j, 0 ≤ μ' j) (hμ₀ : ∀ j, μ' j ≤ μ₀)
    (hβ : ∀ i, v (β i) * ν' i ≤ ν₀)
    (hL'y' : ∀ i j, v (L' i (y' j)) ≤ Cv * ν' i * min (μ' i) (μ' j))
    (hL₀x₀ : v (L₀ x₀) ≤ ν₀ * μ₀) (hL'x₀ : ∀ i, v (L' i x₀) ≤ ν' i * μ₀) :
    (∀ j, v (L₀ (y' j)) ≤ τ m * Cv * ν₀ * μ' j) ∧
    (∀ i, v (L' i (x₀ + ∑ j, ξ j • y' j)) ≤ τ m * Av * Cv * ν' i * μ' i) ∧
    v (L₀ (x₀ + ∑ j, ξ j • y' j)) ≤
      τ 2 * max 1 (τ m * (τ 2 * max (τ m * Av * Cv) 1)) * ν₀ * μ₀ := by
  have hμ₀0 : 0 ≤ μ₀ := by
    rcases eq_or_ne m 0 with rfl | hm
    · exact (mul_nonneg_iff_of_pos_left hν₀).1 ((v.nonneg _).trans hL₀x₀)
    · exact (hμ' ⟨0, Nat.pos_of_ne_zero hm⟩).trans (hμ₀ _)
  
  have ha : ∀ j, v (L₀ (y' j)) ≤ τ m * Cv * ν₀ * μ' j := by
    intro j
    rw [hrel _ (hy'V j), mul_assoc, mul_assoc]
    refine hτ m _ _ (mul_nonneg hCv (mul_nonneg hν₀.le (hμ' j))) fun i ↦ ?_
    rw [map_mul]
    calc v (β i) * v (L' i (y' j)) ≤ v (β i) * (Cv * ν' i * μ' j) :=
          mul_le_mul_of_nonneg_left ((hL'y' i j).trans (mul_le_mul_of_nonneg_left
            (min_le_right _ _) (mul_nonneg hCv (hν' i).le))) (v.nonneg _)
      _ = Cv * (v (β i) * ν' i) * μ' j := by ring
      _ ≤ Cv * ν₀ * μ' j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ i) hCv) (hμ' j)
      _ = Cv * (ν₀ * μ' j) := by ring
  
  have hsum : ∀ i, L' i (x₀ + ∑ j, ξ j • y' j) = ∑ j, (ξ j + γ j) * L' i (y' j) := by
    intro i
    simp only [map_add, map_sum, map_smul, smul_eq_mul, hγ i, add_mul, Finset.sum_add_distrib]
    ring
  have hb : ∀ i, v (L' i (x₀ + ∑ j, ξ j • y' j)) ≤ τ m * Av * Cv * ν' i * μ' i := by
    intro i
    rw [hsum i, mul_assoc, mul_assoc, mul_assoc]
    refine hτ m _ _ (by have := hν' i; have := hμ' i; positivity) fun j ↦ ?_
    rw [map_mul]
    calc v (ξ j + γ j) * v (L' i (y' j)) ≤ Av * (Cv * ν' i * μ' i) :=
          mul_le_mul (hξ j) ((hL'y' i j).trans (mul_le_mul_of_nonneg_left
            (min_le_left _ _) (mul_nonneg hCv (hν' i).le))) (v.nonneg _) hAv
      _ = Av * (Cv * (ν' i * μ' i)) := by ring
  
  refine ⟨ha, hb, ?_⟩
  set y₀ := x₀ + ∑ j, ξ j • y' j with hy₀
  have hV : y₀ - x₀ ∈ V := by
    rw [hy₀, add_sub_cancel_left]
    exact V.sum_mem fun j _ ↦ V.smul_mem _ (hy'V j)
  set D := max (τ m * Av * Cv) 1 with hD
  have hD0 : 0 ≤ D := le_max_of_le_right zero_le_one
  have hdiff : ∀ i, v (L' i y₀ - L' i x₀) ≤ τ 2 * D * ν' i * μ₀ := by
    intro i
    have h2 : L' i y₀ - L' i x₀ = ∑ k : Fin 2, ![L' i y₀, -L' i x₀] k := by
      simp [sub_eq_add_neg]
    rw [h2, mul_assoc, mul_assoc]
    refine hτ 2 _ _ (by have := hν' i; positivity) fun k ↦ ?_
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      calc v (L' i y₀) ≤ τ m * Av * Cv * ν' i * μ' i := hb i
        _ ≤ D * ν' i * μ₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (hν' i).le) (hμ₀ i)
              (hμ' i) (mul_nonneg hD0 (hν' i).le)
        _ = D * (ν' i * μ₀) := by ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        v.map_neg]
      calc v (L' i x₀) ≤ ν' i * μ₀ := hL'x₀ i
        _ ≤ D * (ν' i * μ₀) := by
            have := hν' i
            exact le_mul_of_one_le_left (by positivity) (le_max_right _ _)
  have hlast : L₀ y₀ = ∑ k : Fin 2, ![L₀ x₀, ∑ i, β i * (L' i y₀ - L' i x₀)] k := by
    have := hrel _ hV
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib] at this
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_sub, Finset.sum_sub_distrib]
    linear_combination this
  rw [hlast, mul_assoc, mul_assoc]
  refine hτ 2 _ _ (by positivity) fun k ↦ ?_
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    calc v (L₀ x₀) ≤ ν₀ * μ₀ := hL₀x₀
      _ ≤ max 1 (τ m * (τ 2 * D)) * (ν₀ * μ₀) :=
          le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc v (∑ i, β i * (L' i y₀ - L' i x₀)) ≤ τ m * (τ 2 * D * (ν₀ * μ₀)) := by
          refine hτ m _ _ (mul_nonneg (mul_nonneg (hτ0 2) hD0) (mul_nonneg hν₀.le hμ₀0))
            fun i ↦ ?_
          rw [map_mul]
          calc v (β i) * v (L' i y₀ - L' i x₀) ≤ v (β i) * (τ 2 * D * ν' i * μ₀) :=
                mul_le_mul_of_nonneg_left (hdiff i) (v.nonneg _)
            _ = τ 2 * D * (v (β i) * ν' i) * μ₀ := by ring
            _ ≤ τ 2 * D * ν₀ * μ₀ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ i)
                  (mul_nonneg (hτ0 2) hD0)) hμ₀0
            _ = τ 2 * D * (ν₀ * μ₀) := by ring
      _ = τ m * (τ 2 * D) * (ν₀ * μ₀) := by ring
      _ ≤ max 1 (τ m * (τ 2 * D)) * (ν₀ * μ₀) := by
          gcongr
          exact le_max_right _ _








 
theorem exists_evertse_of_approx {A : ℝ} (hA : 0 ≤ A) (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    C = evertseConst A m ∧ ∀ (R : Subring K) (P N : Set (AbsoluteValue K ℝ)),
    (∀ v ∈ N, IsNonarchimedean v) →
    (∀ γ : AbsoluteValue K ℝ → K, ∃ ξ ∈ R, (∀ v ∈ P, v (ξ + γ v) ≤ A) ∧
      ∀ v ∈ N, v (ξ + γ v) ≤ 1) →
    ∀ (x : Fin m → E) (L : AbsoluteValue K ℝ → Fin m → E →ₗ[K] K)
      (μ ν : AbsoluteValue K ℝ → Fin m → ℝ),
    (∀ v ∈ P ∪ N, LinearIndependent K fun k j ↦ L v k (x j)) → (∀ v, Monotone (μ v)) →
    (∀ v k, 0 < ν v k) → (∀ v ∈ P ∪ N, ∀ k j, v (L v k (x j)) ≤ ν v k * μ v j) →
    ∃ y : Fin m → E, (∀ j, y j - x j ∈ Submodule.span R (x '' Set.Iio j)) ∧
      (∀ j, x j ∈ Submodule.span K (Set.range y)) ∧
      ∃ π : AbsoluteValue K ℝ → Equiv.Perm (Fin m),
        (∀ v ∈ P, ∀ i j, v (L v (π v i) (y j)) ≤ C * ν v (π v i) * min (μ v i) (μ v j)) ∧
        ∀ v ∈ N, ∀ i j, v (L v (π v i) (y j)) ≤ ν v (π v i) * min (μ v i) (μ v j) := by
  induction m with
  | zero =>
    exact ⟨1, one_pos, rfl, fun R P N _ _ x L μ ν _ _ _ _ ↦
      ⟨x, fun j ↦ j.elim0, fun j ↦ j.elim0, fun _ ↦ 1, fun _ _ i ↦ i.elim0,
        fun _ _ i ↦ i.elim0⟩⟩
  | succ m ih =>
    obtain ⟨C, hC, hCeq, ih⟩ := ih
    set C' : ℝ := max C (max (m * C) (max (m * A * C)
      (2 * max 1 (m * (2 * max (m * A * C) 1))))) with hC'
    refine ⟨C', lt_max_of_lt_left hC, by rw [hC', hCeq, evertseConst], ?_⟩
    intro R P N hN happrox x L μ ν hL hμ hν hLx
    classical
    have hμ0 : ∀ v ∈ P ∪ N, ∀ j, 0 ≤ μ v j := fun v hv j ↦
      (mul_nonneg_iff_of_pos_left (hν v 0)).1 ((v.nonneg _).trans (hLx v hv 0 j))
    have hred : ∀ v : AbsoluteValue K ℝ, ∃ k₀ : Fin (m + 1), ∃ β : Fin m → K, v ∈ P ∪ N →
        (∀ j : Fin m, L v k₀ (x j.castSucc) =
          ∑ i, β i * L v (k₀.succAbove i) (x j.castSucc)) ∧
        (∀ i, v (β i) * ν v (k₀.succAbove i) ≤ ν v k₀) ∧
        LinearIndependent K fun i (j : Fin m) ↦ L v (k₀.succAbove i) (x j.castSucc) := by
      intro v
      by_cases hv : v ∈ P ∪ N
      · obtain ⟨k₀, β, h⟩ := bp166_exists_reduction v (hL v hv) (hν v)
        exact ⟨k₀, β, fun _ ↦ h⟩
      · exact ⟨0, 0, fun h ↦ (hv h).elim⟩
    choose k₀ β hred using hred
    set x' : Fin m → E := fun j ↦ x j.castSucc with hx'
    set L' : AbsoluteValue K ℝ → Fin m → E →ₗ[K] K := fun v i ↦ L v ((k₀ v).succAbove i)
      with hL'
    obtain ⟨y', hy'x, hxy', π', hπ'P, hπ'N⟩ := ih R P N hN happrox x' L'
      (fun v j ↦ μ v j.castSucc) (fun v i ↦ ν v ((k₀ v).succAbove i))
      (fun v hv ↦ (hred v hv).2.2) (fun v ↦ (hμ v).comp Fin.strictMono_castSucc.monotone)
      (fun v i ↦ hν v _) (fun v hv i j ↦ hLx v hv _ _)
    
    set V := Submodule.span K (Set.range x') with hV
    have hy'V : ∀ j, y' j ∈ V := by
      intro j
      have h1 : y' j - x' j ∈ V :=
        Submodule.span_mono (Set.image_subset_range _ _)
          (Submodule.span_le_restrictScalars R K (x' '' Set.Iio j) (hy'x j))
      have h2 : x' j ∈ V := Submodule.subset_span ⟨j, rfl⟩
      simpa using V.add_mem h1 h2
    have hrelV : ∀ v ∈ P ∪ N, ∀ u ∈ V, L v (k₀ v) u = ∑ i, β v i * L' v i u := by
      intro v hv u hu
      induction hu using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        exact (hred v hv).1 j
      | zero => simp
      | add a b _ _ ha hb => simp only [map_add, ha, hb, mul_add, Finset.sum_add_distrib]
      | smul c a _ ha =>
        simp only [map_smul, smul_eq_mul, ha, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    
    have hsolve : ∀ v : AbsoluteValue K ℝ, ∃ γ : Fin m → K, v ∈ P ∪ N →
        ∀ i, L' v (π' v i) (x (Fin.last m)) = ∑ j, γ j * L' v (π' v i) (y' j) := by
      intro v
      by_cases hv : v ∈ P ∪ N
      · obtain ⟨γ, h⟩ := bp166_exists_solve (fun i ↦ L' v (π' v i)) hxy'
          ((hred v hv).2.2.comp _ (π' v).injective) (x (Fin.last m))
        exact ⟨γ, fun _ ↦ h⟩
      · exact ⟨0, fun h ↦ (hv h).elim⟩
    choose γ hγ using hsolve
    choose ξ hξR hξP hξN using fun j : Fin m ↦ happrox fun v ↦ γ v j
    
    set y : Fin (m + 1) → E :=
      Fin.snoc (α := fun _ ↦ E) y' (x (Fin.last m) + ∑ j, ξ j • y' j) with hy
    set π : AbsoluteValue K ℝ → Equiv.Perm (Fin (m + 1)) := fun v ↦
      finSuccEquivLast.trans ((Equiv.optionCongr (π' v)).trans (finSuccEquiv' (k₀ v)).symm)
      with hπ
    have hπc : ∀ v i, π v i.castSucc = (k₀ v).succAbove (π' v i) := by
      intro v i; simp [hπ]
    have hπl : ∀ v, π v (Fin.last m) = k₀ v := by
      intro v; simp [hπ]
    have hyc : ∀ j, y j.castSucc = y' j := fun j ↦ by simp [hy]
    have hyl : y (Fin.last m) = x (Fin.last m) + ∑ j, ξ j • y' j := by simp [hy]
    have hrelπ : ∀ v ∈ P ∪ N, ∀ u ∈ V,
        L v (k₀ v) u = ∑ i, β v (π' v i) * L' v (π' v i) u := fun v hv u hu ↦ by
      rw [hrelV v hv u hu]
      exact (Equiv.sum_comp (π' v) fun i ↦ β v i * L' v i u).symm
    refine ⟨y, ?_, ?_, π, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [hyl, add_sub_cancel_left]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        have hmem : y' j ∈ Submodule.span R (x '' Set.Iio (Fin.last m)) := by
          have h1 : y' j - x' j ∈ Submodule.span R (x '' Set.Iio (Fin.last m)) := by
            refine Submodule.span_mono ?_ (hy'x j)
            rintro _ ⟨l, -, rfl⟩
            exact ⟨l.castSucc, Fin.castSucc_lt_last l, rfl⟩
          have h2 : x' j ∈ Submodule.span R (x '' Set.Iio (Fin.last m)) :=
            Submodule.subset_span ⟨j.castSucc, Fin.castSucc_lt_last j, rfl⟩
          simpa using Submodule.add_mem _ h1 h2
        exact Submodule.smul_mem _ (⟨ξ j, hξR j⟩ : R) hmem
      · rw [hyc]
        refine Submodule.span_mono ?_ (hy'x j)
        rintro _ ⟨l, hl, rfl⟩
        exact ⟨l.castSucc, Fin.castSucc_lt_castSucc_iff.2 hl, rfl⟩
    · have hsub : Submodule.span K (Set.range y') ≤ Submodule.span K (Set.range y) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨j, rfl⟩
        exact ⟨j.castSucc, hyc j⟩
      intro j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · have : x (Fin.last m) = y (Fin.last m) - ∑ j, ξ j • y' j := by rw [hyl]; abel
        rw [this]
        refine Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) ?_
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (hsub (Submodule.subset_span ⟨j, rfl⟩))
      · exact hsub (hxy' j)
    · intro v hvP i j
      have hv : v ∈ P ∪ N := Or.inl hvP
      obtain ⟨ha, hb, hc⟩ := bp166_step_bounds v (fun n ↦ n) (fun n ↦ Nat.cast_nonneg n)
        (fun n f b _ h ↦ bp166_apply_sum_fin_le_mul v f h) hA hC.le
        (L₀ := L v (k₀ v)) (L' := fun i ↦ L' v (π' v i)) (β := fun i ↦ β v (π' v i))
        (hrelπ v hv) hy'V (hγ v hv) (fun j ↦ hξP j v hvP)
        (ν' := fun i ↦ ν v ((k₀ v).succAbove (π' v i))) (μ' := fun j ↦ μ v j.castSucc)
        (hν v _) (fun i ↦ hν v _) (fun j ↦ hμ0 v hv _) (fun j ↦ hμ v (Fin.le_last _))
        (fun i ↦ (hred v hv).2.1 (π' v i)) (fun i j ↦ hπ'P v hvP i j)
        (hLx v hv _ _) (fun i ↦ hLx v hv _ _)
      have hνk : 0 ≤ ν v (k₀ v) := (hν v _).le
      refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [hπl, hyl, min_self]
        refine hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hνk)
          (hμ0 v hv _))
        push_cast
        exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
      · rw [hπl, hyc, min_eq_right (hμ v (Fin.le_last _))]
        refine (ha j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hνk)
          (hμ0 v hv _))
        exact le_max_of_le_right (le_max_left _ _)
      · rw [hπc, hyl, min_eq_left (hμ v (Fin.le_last _))]
        refine (hb i).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
          (hν v _).le) (hμ0 v hv _))
        exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      · rw [hπc, hyc]
        refine (hπ'P v hvP i j).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hν v _).le)
          (le_min (hμ0 v hv _) (hμ0 v hv _)))
    · intro v hvN i j
      have hv : v ∈ P ∪ N := Or.inr hvN
      obtain ⟨ha, hb, hc⟩ := bp166_step_bounds v (fun _ ↦ 1) (fun _ ↦ zero_le_one)
        (fun n f b hb h ↦ by
          rw [one_mul]; exact bp166_apply_sum_fin_le_of_isNonarchimedean (hN v hvN) f hb h)
        zero_le_one zero_le_one
        (L₀ := L v (k₀ v)) (L' := fun i ↦ L' v (π' v i)) (β := fun i ↦ β v (π' v i))
        (hrelπ v hv) hy'V (hγ v hv) (fun j ↦ hξN j v hvN)
        (ν' := fun i ↦ ν v ((k₀ v).succAbove (π' v i))) (μ' := fun j ↦ μ v j.castSucc)
        (hν v _) (fun i ↦ hν v _) (fun j ↦ hμ0 v hv _) (fun j ↦ hμ v (Fin.le_last _))
        (fun i ↦ (hred v hv).2.1 (π' v i)) (fun i j ↦ by rw [one_mul]; exact hπ'N v hvN i j)
        (hLx v hv _ _) (fun i ↦ hLx v hv _ _)
      simp only [one_mul, max_self] at ha hb hc
      refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rw [hπl, hyl, min_self]
        exact hc
      · rw [hπl, hyc, min_eq_right (hμ v (Fin.le_last _))]
        exact ha j
      · rw [hπc, hyl, min_eq_left (hμ v (Fin.le_last _))]
        exact hb i
      · rw [hπc, hyc]
        exact hπ'N v hvN i j

end AbsoluteValue

end Core

 
theorem LinearIndependent.apply_of_span_eq_top {K V κ : Type*} [Field K] [AddCommGroup V]
    [Module K V] {l : κ → Dual K V} (hl : LinearIndependent K l) {n : ℕ} {x : Fin n → V}
    (hx : Submodule.span K (Set.range x) = ⊤) : LinearIndependent K fun k j ↦ l k (x j) := by
  set Φ : Dual K V →ₗ[K] (Fin n → K) := LinearMap.pi fun j ↦ Dual.eval K V (x j) with hΦ
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro φ hφ
    exact LinearMap.ext_on_range hx fun j ↦ by simpa [hΦ] using congrFun hφ j
  exact hl.map' Φ hker

namespace NumberField

variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]







 
theorem exists_evertse : ∃ C : ℝ, 0 < C ∧
    C = evertseConst (finrank ℚ K * reducedBasisBound K) (Fintype.card ι) ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∀ (x : Fin (Fintype.card ι) → ι → K), LinearIndependent K x →
    ∀ (μ : AbsoluteValue K ℝ → Fin (Fintype.card ι) → ℝ) (ν : AbsoluteValue K ℝ → ι → ℝ),
    (∀ v, Monotone (μ v)) → (∀ v i, 0 < ν v i) →
    (∀ (w : InfinitePlace K) i j, w (L w.1 i (x j)) ≤ ν w.1 i * μ w.1 j) →
    (∀ v ∈ Sfin, ∀ i j, v (L v.1 i (x j)) ≤ ν v.1 i * μ v.1 j) →
    ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι,
        (∀ (w : InfinitePlace K) i j,
          w (L w.1 (π w.1 i) (x j + ∑ l ∈ Finset.Iio j, ξ j l • x l)) ≤
            C * ν w.1 (π w.1 i) * min (μ w.1 i) (μ w.1 j)) ∧
        ∀ v ∈ Sfin, ∀ i j,
          v (L v.1 (π v.1 i) (x j + ∑ l ∈ Finset.Iio j, ξ j l • x l)) ≤
            ν v.1 (π v.1 i) * min (μ v.1 i) (μ v.1 j) := by
  classical
  set A : ℝ := finrank ℚ K * reducedBasisBound K with hAdef
  have hA : 0 ≤ A := by rw [hAdef, reducedBasisBound]; positivity
  have happ := exists_forall_apply_add_le (K := K)
  obtain ⟨C, hC, hCeq, hcore⟩ :=
    AbsoluteValue.exists_evertse_of_approx (K := K) (E := ι → K) hA (Fintype.card ι)
  refine ⟨C, hC, hCeq, fun Sfin L hLInf hLFin x hx μ ν hμ hν hInf hFin ↦ ?_⟩
  set e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm with he
  
  let R : Subring K :=
    { carrier := {z | ∀ v : FinitePlace K, v ∉ Sfin → v z ≤ 1}
      , mul_mem' := fun {a b} ha hb v hv ↦ by
          rw [map_mul]
          calc v a * v b ≤ 1 * 1 := mul_le_mul (ha v hv) (hb v hv) (apply_nonneg _ _) zero_le_one
            _ = 1 := one_mul 1
      , one_mem' := fun v _ ↦ by rw [map_one]
      , add_mem' := fun {a b} ha hb v hv ↦ (v.add_le a b).trans (max_le (ha v hv) (hb v hv))
      , zero_mem' := fun v _ ↦ by rw [map_zero]; exact zero_le_one
      , neg_mem' := fun {a} ha v hv ↦ by
          rw [FinitePlace.coe_apply, AbsoluteValue.map_neg, ← FinitePlace.coe_apply]
          exact ha v hv }
  set P : Set (AbsoluteValue K ℝ) := Set.range fun w : InfinitePlace K ↦ w.1 with hP
  set N : Set (AbsoluteValue K ℝ) := (fun v : FinitePlace K ↦ v.1) '' (Sfin : Set _) with hN
  have hNna : ∀ v ∈ N, IsNonarchimedean v := by
    rintro _ ⟨u, -, rfl⟩ a b
    exact u.add_le a b
  have happrox : ∀ γ : AbsoluteValue K ℝ → K, ∃ ξ ∈ R, (∀ v ∈ P, v (ξ + γ v) ≤ A) ∧
      ∀ v ∈ N, v (ξ + γ v) ≤ 1 := by
    intro γ
    obtain ⟨ξ, h1, h2, h3⟩ := happ Sfin γ
    refine ⟨ξ, h1, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact h3 w
    · rintro _ ⟨u, hu, rfl⟩
      exact h2 u hu
  have hspan : Submodule.span K (Set.range x) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hx]; simp)
  have hrows : ∀ v ∈ P ∪ N, LinearIndependent K fun k j ↦ L v (e k) (x j) := by
    rintro _ (⟨w, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ((hLInf w).comp e e.injective).apply_of_span_eq_top hspan
    · exact ((hLFin u hu).comp e e.injective).apply_of_span_eq_top hspan
  have hbd : ∀ v ∈ P ∪ N, ∀ k j, v (L v (e k) (x j)) ≤ ν v (e k) * μ v j := by
    rintro _ (⟨w, rfl⟩ | ⟨u, hu, rfl⟩) k j
    · exact hInf w (e k) j
    · exact hFin u hu (e k) j
  obtain ⟨y, hyx, -, π, hπP, hπN⟩ := hcore R P N hNna happrox x (fun v k ↦ L v (e k)) μ
    (fun v k ↦ ν v (e k)) hrows hμ (fun v k ↦ hν v _) hbd
  
  have hcoef : ∀ j, ∃ c : Fin (Fintype.card ι) → K,
      (∀ l, ∀ v : FinitePlace K, v ∉ Sfin → v (c l) ≤ 1) ∧
        y j = x j + ∑ l ∈ Finset.Iio j, c l • x l := by
    intro j
    obtain ⟨f, hf, hfx⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 (hyx j)
    refine ⟨fun l ↦ (f l : K), fun l ↦ (f l).2, ?_⟩
    have hsum : ∑ l ∈ Finset.Iio j, (f l : K) • x l = ∑ l, (f l : K) • x l :=
      Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ by
        rw [(Finsupp.mem_supported' R f).1 hf l (by simpa using hl)]
        simp
    rw [hsum, ← sub_eq_iff_eq_add', ← hfx, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ (by simp)]
    rfl
  choose ξ hξ hyξ using hcoef
  refine ⟨ξ, fun i j v hv ↦ hξ i j v hv, fun v ↦ (π v).trans e, fun w i j ↦ ?_,
    fun v hv i j ↦ ?_⟩
  · rw [← hyξ j]
    exact hπP w.1 ⟨w, rfl⟩ i j
  · rw [← hyξ j]
    exact hπN v.1 ⟨v, hv, rfl⟩ i j

 
theorem exists_evertse_unweighted : ∃ C : ℝ, 0 < C ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∀ (x : Fin (Fintype.card ι) → ι → K), LinearIndependent K x →
    ∀ μ : AbsoluteValue K ℝ → Fin (Fintype.card ι) → ℝ, (∀ v, Monotone (μ v)) →
    (∀ (w : InfinitePlace K) i j, w (L w.1 i (x j)) ≤ μ w.1 j) →
    (∀ v ∈ Sfin, ∀ i j, v (L v.1 i (x j)) ≤ μ v.1 j) →
    ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : AbsoluteValue K ℝ → Fin (Fintype.card ι) ≃ ι,
        (∀ (w : InfinitePlace K) i j,
          w (L w.1 (π w.1 i) (x j + ∑ l ∈ Finset.Iio j, ξ j l • x l)) ≤
            C * min (μ w.1 i) (μ w.1 j)) ∧
        ∀ v ∈ Sfin, ∀ i j,
          v (L v.1 (π v.1 i) (x j + ∑ l ∈ Finset.Iio j, ξ j l • x l)) ≤
            min (μ v.1 i) (μ v.1 j) := by
  obtain ⟨C, hC, -, h⟩ := exists_evertse K ι
  refine ⟨C, hC, fun Sfin L hLInf hLFin x hx μ hμ hInf hFin ↦ ?_⟩
  obtain ⟨ξ, hξ, π, hπInf, hπFin⟩ := h Sfin L hLInf hLFin x hx μ (fun _ _ ↦ 1) hμ
    (fun _ _ ↦ one_pos) (fun w i j ↦ by rw [one_mul]; exact hInf w i j)
    (fun v hv i j ↦ by rw [one_mul]; exact hFin v hv i j)
  refine ⟨ξ, hξ, π, fun w i j ↦ ?_, fun v hv i j ↦ ?_⟩
  · simpa using hπInf w i j
  · simpa using hπFin v hv i j

end NumberField

section Tests

open NumberField

 
private def bp166_form2 (a b : ℚ) : Dual ℚ (Fin 2 → ℚ) := a • LinearMap.proj 0 + b • LinearMap.proj 1

private theorem bp166_form2_apply (a b : ℚ) (z : Fin 2 → ℚ) : bp166_form2 a b z = a * z 0 + b * z 1 := by
  simp [bp166_form2]

 
private def bp166_basis2 : Fin (Fintype.card (Fin 2)) → Fin 2 → ℚ := ![![1, 0], ![0, 1]]

private theorem bp166_basis2_zero : bp166_basis2 0 = ![1, 0] := rfl

private theorem bp166_basis2_one : bp166_basis2 1 = ![0, 1] := rfl

 
private theorem bp166_basis2_one_add (ξ : Fin (Fintype.card (Fin 2)) → ℚ) :
    bp166_basis2 1 + ∑ l ∈ Finset.Iio 1, ξ l • bp166_basis2 l = ![ξ 0, 1] := by
  have hI : Finset.Iio (1 : Fin (Fintype.card (Fin 2))) = {0} := by decide
  rw [hI, Finset.sum_singleton, bp166_basis2_zero, bp166_basis2_one]
  funext k
  fin_cases k <;> simp

private theorem bp166_basis2_zero_add (ξ : Fin (Fintype.card (Fin 2)) → ℚ) :
    bp166_basis2 0 + ∑ l ∈ Finset.Iio 0, ξ l • bp166_basis2 l = ![1, 0] := by
  have hI : Finset.Iio (0 : Fin (Fintype.card (Fin 2))) = ∅ := by decide
  rw [hI, Finset.sum_empty, add_zero, bp166_basis2_zero]

 
private theorem bp166_equiv_fin_two_cases (π : Fin (Fintype.card (Fin 2)) ≃ Fin 2) :
    (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  generalize π 0 = a at h01 ⊢
  generalize π 1 = b at h01 ⊢
  fin_cases a <;> fin_cases b <;> simp_all

private theorem bp166_fin_card_two_cases (j : Fin (Fintype.card (Fin 2))) : j = 0 ∨ j = 1 := by
  revert j; decide

private theorem bp166_infinitePlace_rat_apply (w : InfinitePlace ℚ) (x : ℚ) : w x = |(x : ℝ)| := by
  rw [Subsingleton.elim w Rat.infinitePlace, Rat.infinitePlace_apply, Rat.cast_abs]





 
example : ∃ (ξ : Fin (Fintype.card (Fin 2)) → Fin (Fintype.card (Fin 2)) → ℚ)
      (π : AbsoluteValue ℚ ℝ → Fin (Fintype.card (Fin 2)) ≃ Fin 2),
      ∀ (w : InfinitePlace ℚ) i j,
        w (![bp166_form2 (2/5) 1, bp166_form2 (-2/5) 1] (π w.1 i)
          (bp166_basis2 j + ∑ l ∈ Finset.Iio j, ξ j l • bp166_basis2 l)) ≤
          9 / 5 * min ((![2/5, 1] : Fin (Fintype.card (Fin 2)) → ℝ) i) (![2/5, 1] j) := by
  refine ⟨fun _ _ ↦ -2, fun _ ↦ finCongr (Fintype.card_fin 2), fun w i j ↦ ?_⟩
  rw [bp166_infinitePlace_rat_apply]
  rcases bp166_fin_card_two_cases i with rfl | rfl <;> rcases bp166_fin_card_two_cases j with rfl | rfl
  · rw [bp166_basis2_zero_add]
    change |((bp166_form2 (2/5) 1 ![1, 0] : ℚ) : ℝ)| ≤ 9 / 5 * min (2 / 5 : ℝ) (2 / 5)
    norm_num [bp166_form2_apply]
  · rw [bp166_basis2_one_add]
    change |((bp166_form2 (2/5) 1 ![-2, 1] : ℚ) : ℝ)| ≤ 9 / 5 * min (2 / 5 : ℝ) 1
    norm_num [bp166_form2_apply, abs_le]
  · rw [bp166_basis2_zero_add]
    change |((bp166_form2 (-2/5) 1 ![1, 0] : ℚ) : ℝ)| ≤ 9 / 5 * min (1 : ℝ) (2 / 5)
    norm_num [bp166_form2_apply, abs_le]
  · rw [bp166_basis2_one_add]
    change |((bp166_form2 (-2/5) 1 ![-2, 1] : ℚ) : ℝ)| ≤ 9 / 5 * min (1 : ℝ) 1
    norm_num [bp166_form2_apply, abs_le]






 
example : (∀ (w : InfinitePlace ℚ) i j, w (![bp166_form2 (2/5) 1, bp166_form2 (-2/5) 1] i (bp166_basis2 j)) ≤
      (![2/5, 1] : Fin (Fintype.card (Fin 2)) → ℝ) j) ∧
    ¬ ∃ (ξ : Fin (Fintype.card (Fin 2)) → Fin (Fintype.card (Fin 2)) → ℚ)
      (π : AbsoluteValue ℚ ℝ → Fin (Fintype.card (Fin 2)) ≃ Fin 2),
      ∀ (w : InfinitePlace ℚ) i j,
        w (![bp166_form2 (2/5) 1, bp166_form2 (-2/5) 1] (π w.1 i)
          (bp166_basis2 j + ∑ l ∈ Finset.Iio j, ξ j l • bp166_basis2 l)) ≤
          min ((![2/5, 1] : Fin (Fintype.card (Fin 2)) → ℝ) i) (![2/5, 1] j) := by
  refine ⟨fun w i j ↦ ?_, ?_⟩
  · rw [bp166_infinitePlace_rat_apply]
    rcases bp166_fin_card_two_cases j with rfl | rfl <;>
      rcases (by revert i; decide : i = 0 ∨ i = 1) with rfl | rfl <;>
      norm_num [bp166_form2_apply, bp166_basis2_zero, bp166_basis2_one]
  rintro ⟨ξ, π, h⟩
  have h0 := h Rat.infinitePlace 0 1
  have h1 := h Rat.infinitePlace 1 1
  rw [bp166_basis2_one_add, bp166_infinitePlace_rat_apply] at h0 h1
  rcases bp166_equiv_fin_two_cases (π Rat.infinitePlace.1) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    simp only [ha, hb, bp166_form2_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 <;>
    push_cast at h0 h1 <;>
    generalize (ξ 1 0 : ℝ) = t at h0 h1 <;>
    norm_num [abs_le] at h0 h1 <;>
    linarith [h0.1, h0.2, h1.1, h1.2]




 
example (C : ℝ) : ∃ ε : ℚ, 0 < ε ∧
    (∀ (w : InfinitePlace ℚ) i j, w (![bp166_form2 1 ε, bp166_form2 1 (-ε)] i (bp166_basis2 j)) ≤
      (![1, (ε : ℝ)] : Fin (Fintype.card (Fin 2)) → ℝ) j) ∧
    ¬ ∃ (ξ : Fin (Fintype.card (Fin 2)) → Fin (Fintype.card (Fin 2)) → ℚ)
      (π : AbsoluteValue ℚ ℝ → Fin (Fintype.card (Fin 2)) ≃ Fin 2),
      ∀ (w : InfinitePlace ℚ) i j,
        w (![bp166_form2 1 ε, bp166_form2 1 (-ε)] (π w.1 i)
          (bp166_basis2 j + ∑ l ∈ Finset.Iio j, ξ j l • bp166_basis2 l)) ≤
          C * min ((![1, (ε : ℝ)] : Fin (Fintype.card (Fin 2)) → ℝ) i) (![1, (ε : ℝ)] j) := by
  have hn : (0 : ℝ) < ⌈C⌉₊ + 1 := by positivity
  refine ⟨1 / (⌈C⌉₊ + 1), by positivity, fun w i j ↦ ?_, ?_⟩
  · rw [bp166_infinitePlace_rat_apply]
    rcases bp166_fin_card_two_cases j with rfl | rfl <;>
      rcases (by revert i; decide : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [bp166_form2_apply, bp166_basis2_zero, bp166_basis2_one, abs_of_pos hn]
  rintro ⟨ξ, π, h⟩
  have h10 := h Rat.infinitePlace 1 0
  rw [bp166_basis2_zero_add, bp166_infinitePlace_rat_apply] at h10
  have hval : ∀ k, ![bp166_form2 1 (1 / (⌈C⌉₊ + 1)), bp166_form2 1 (-(1 / (⌈C⌉₊ + 1)))] k ![1, 0] = 1 := by
    intro k
    rcases (by revert k; decide : k = 0 ∨ k = 1) with rfl | rfl <;> simp [bp166_form2_apply]
  rw [hval] at h10
  have hε : (((1 / (⌈C⌉₊ + 1) : ℚ) : ℝ)) ≤ 1 := by
    push_cast
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg ⌈C⌉₊ : (0 : ℝ) ≤ ⌈C⌉₊)]
  change _ ≤ C * min (((1 / (⌈C⌉₊ + 1) : ℚ) : ℝ)) 1 at h10
  rw [min_eq_left hε, Rat.cast_one, abs_one] at h10
  have hC : C * (((1 / (⌈C⌉₊ + 1) : ℚ) : ℝ)) < 1 := by
    push_cast
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith [Nat.le_ceil C]
  linarith

 
private theorem bp166_finitePlace_two_apply (x : ℚ) :
    Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes) x = ((padicNorm 2 x : ℚ) : ℝ) :=
  Rat.finitePlace_apply _ x





 
example : (∀ i j, Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes)
      (![bp166_form2 4 1, bp166_form2 4 3] i (bp166_basis2 j)) ≤
      (![1 / 4, 1] : Fin (Fintype.card (Fin 2)) → ℝ) j) ∧
    ¬ ∃ (ξ : Fin (Fintype.card (Fin 2)) → Fin (Fintype.card (Fin 2)) → ℚ)
      (π : AbsoluteValue ℚ ℝ → Fin (Fintype.card (Fin 2)) ≃ Fin 2),
      (∀ i j, ∀ v : FinitePlace ℚ, v (ξ i j) ≤ 1) ∧
      ∀ i j, Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes)
        (![bp166_form2 4 1, bp166_form2 4 3] (π (Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes)).1 i)
          (bp166_basis2 j + ∑ l ∈ Finset.Iio j, ξ j l • bp166_basis2 l)) ≤
          min ((![1 / 4, 1] : Fin (Fintype.card (Fin 2)) → ℝ) i) (![1 / 4, 1] j) := by
  set v := Rat.finitePlace (⟨2, Nat.prime_two⟩ : Nat.Primes) with hv
  have h2 : v 2 = 1 / 2 := by
    have := padicNorm.padicNorm_p_of_prime (p := 2)
    rw [Nat.cast_ofNat] at this
    rw [hv, bp166_finitePlace_two_apply, this]
    norm_num
  have h4 : v 4 = 1 / 4 := by
    rw [show (4 : ℚ) = 2 * 2 by norm_num, map_mul, h2]
    norm_num
  have h3 : v 3 = 1 := by
    rw [hv, bp166_finitePlace_two_apply]
    have := padicNorm.padicNorm_of_prime_of_ne (p := 2) (q := 3) (by decide)
    exact_mod_cast congrArg (fun q : ℚ ↦ (q : ℝ)) this
  refine ⟨fun i j ↦ ?_, ?_⟩
  · rcases bp166_fin_card_two_cases j with rfl | rfl <;>
      rcases (by revert i; decide : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [bp166_form2_apply, bp166_basis2_zero, bp166_basis2_one, h3, h4]
  rintro ⟨ξ, π, hint, h⟩
  have h01 := h 0 1
  rw [bp166_basis2_one_add] at h01
  change _ ≤ min (1 / 4 : ℝ) 1 at h01
  rw [min_eq_left (by norm_num)] at h01
  have hξ4 : v (4 * ξ 1 0) ≤ 1 / 4 := by
    rw [map_mul, h4]
    have := hint 1 0 v
    nlinarith [apply_nonneg v (ξ 1 0)]
  
  have key : ∀ c : ℚ, v c = 1 → v (4 * ξ 1 0 + c) ≤ 1 / 4 → False := by
    intro c hc hle
    have : v c ≤ max (v (4 * ξ 1 0 + c)) (v (-(4 * ξ 1 0))) := by
      have := v.add_le (4 * ξ 1 0 + c) (-(4 * ξ 1 0))
      rwa [add_neg_cancel_comm] at this
    rw [FinitePlace.coe_apply v (-(4 * ξ 1 0)), AbsoluteValue.map_neg,
      ← FinitePlace.coe_apply] at this
    rw [hc] at this
    have := this.trans (max_le hle hξ4)
    norm_num at this
  rcases bp166_equiv_fin_two_cases (π v.1) with ⟨ha, -⟩ | ⟨ha, -⟩ <;>
    simp only [ha, bp166_form2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h01
  · exact key 1 (map_one v) h01
  · exact key 3 h3 h01

end Tests
end
end BaysSec_166

section BaysSec_167




 







































 

 public section

open NumberField

namespace Real

 
theorem iSup_pow_eq {ι : Type*} [Finite ι] [Nonempty ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    ⨆ i, f i ^ n = (⨆ i, f i) ^ n := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max f
  have h1 : ⨆ i, f i = f i₀ :=
    le_antisymm (Real.iSup_le hi₀ (hf i₀)) (Finite.le_ciSup_of_le i₀ le_rfl)
  have h2 : ⨆ i, f i ^ n = f i₀ ^ n :=
    le_antisymm (Real.iSup_le (fun i ↦ pow_le_pow_left₀ (hf i) (hi₀ i) n) (pow_nonneg (hf i₀) n))
      (Finite.le_ciSup_of_le i₀ le_rfl)
  rw [h1, h2]

end Real

namespace NumberField

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]



 
theorem InfinitePlace.exists_algEquiv_apply_eq [IsGalois K E] (v : InfinitePlace K)
    (w' : AbsoluteValue E ℝ) [w'.LiesOver v.1] (V : InfinitePlace E) (hV : V.LiesOver v) :
    ∃ σ : E ≃ₐ[K] E, ∀ z : E, V (σ z) = w' z := by
  have hmem : V.1 ∈ {w' : AbsoluteValue E ℝ | w'.LiesOver v.1} := hV
  rw [setOf_liesOver_eq_range_smul v.1 (Or.inl (isInfinitePlace v)) w'] at hmem
  obtain ⟨σ, hσ⟩ := hmem
  exact ⟨σ, fun z ↦ by rw [show V (σ z) = V.1 (σ z) from rfl, ← hσ]; simp⟩



 
theorem FinitePlace.exists_algEquiv_apply_eq [IsGalois K E] (v : FinitePlace K)
    (w' : AbsoluteValue E ℝ) [w'.LiesOver v.1] (V : FinitePlace E) (hV : V.LiesOver v) :
    ∃ σ : E ≃ₐ[K] E, ∀ z : E, V (σ z) = w' z ^ V.localDegree K := by
  have := hV
  have he : 0 < V.localDegree K := V.localDegree_pos
  have hna : IsNonarchimedean (V.1 : E → ℝ) := by
    rw [← V.mk_maximalIdeal]
    exact isNonarchimedean_mk _
  have hinv : (0 : ℝ) < ((V.localDegree K : ℝ))⁻¹ := by positivity
  set Vt := AbsoluteValue.nonarchRpow hna hinv with hVt
  have hpow : ∀ z : E, Vt z ^ V.localDegree K = V z := by
    intro z
    rw [hVt, AbsoluteValue.nonarchRpow_apply, ← Real.rpow_natCast (V.1 z ^ _) _,
      ← Real.rpow_mul (V.1.nonneg z), inv_mul_cancel₀ (by exact_mod_cast he.ne'),
      Real.rpow_one]
    rfl
  have hVtover : Vt.LiesOver v.1 := by
    refine ⟨AbsoluteValue.ext fun y ↦ ?_⟩
    change Vt (algebraMap K E y) = v y
    have hy : (0 : ℝ) ≤ v y := apply_nonneg _ _
    rw [hVt, AbsoluteValue.nonarchRpow_apply,
      show V.1 (algebraMap K E y) = v y ^ V.localDegree K from V.apply_algebraMap v y,
      ← Real.rpow_natCast (v y) (V.localDegree K), ← Real.rpow_mul hy,
      mul_inv_cancel₀ (by exact_mod_cast he.ne'), Real.rpow_one]
  have hmem : Vt ∈ {w' : AbsoluteValue E ℝ | w'.LiesOver v.1} := hVtover
  rw [setOf_liesOver_eq_range_smul v.1 (Or.inr (isFinitePlace v)) w'] at hmem
  obtain ⟨σ, hσ⟩ := hmem
  refine ⟨σ, fun z ↦ ?_⟩
  rw [← hpow (σ z), ← hσ]
  simp

end NumberField
end
end BaysSec_167

section BaysSec_168















 

open NumberField Polynomial

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N)

 
def scale (δ L l m₀ : ℕ) (m : Fin N → ℕ) : ℕ := δ ^ (m₀ + ∑ r, m r + (N + 1) * (l * L))

 
noncomputable def Qd (δ l m₀ : ℕ) (j : Idx N) : K :=
  ∑ μ ∈ Finset.range (m₀ + 1),
    ((m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) * δ ^ μ : ℕ) : K) *
      ((δ : K) * A.β₀) ^ (m₀ - μ)

 
noncomputable def Γd (δ : ℕ) (m : Fin N → ℕ) (j : Idx N) : K :=
  ∏ r, (((δ * j.2.1 r : ℕ) : K) + (j.2.2 : K) * ((δ : K) * A.β r)) ^ m r

 
noncomputable def Ad (δ L l : ℕ) (j : Idx N) : K :=
  (∏ r, ((δ ^ (l * (L - j.2.1 r)) : ℕ) : K) * ((δ : K) * A.α r) ^ (l * j.2.1 r)) *
    (((δ ^ (l * (L - j.2.2)) : ℕ) : K) * ((δ : K) * A.αn) ^ (l * j.2.2))

lemma pow_mul_pow_eq (δ : ℕ) (x : K) {L j : ℕ} (hj : j ≤ L) (l : ℕ) :
    (δ : K) ^ (l * L) * x ^ (l * j) = ((δ ^ (l * (L - j)) : ℕ) : K) * ((δ : K) * x) ^ (l * j) := by
  rw [mul_pow, ← mul_assoc, Nat.cast_pow, ← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj]

lemma pow_mul_eval_Q (δ l m₀ : ℕ) (j : Idx N) :
    (δ : K) ^ m₀ * (Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K) = A.Qd δ l m₀ j := by
  rw [eval_Q, Finset.mul_sum, Qd]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
  have hδ : (δ : K) ^ m₀ = (δ : K) ^ μ * (δ : K) ^ (m₀ - μ) := by
    rw [← pow_add, Nat.add_sub_cancel' hμ']
  rw [hδ]
  push_cast
  ring

lemma pow_mul_prod_γ (δ : ℕ) (m : Fin N → ℕ) (j : Idx N) :
    (δ : K) ^ (∑ r, m r) * ∏ r, A.γ j r ^ m r = A.Γd δ m j := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Γd]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← mul_pow, γ]
  push_cast
  ring

lemma pow_mul_prod_α {δ L : ℕ} (l : ℕ) {j : Idx N} (hj : j ∈ box N L) :
    (δ : K) ^ ((N + 1) * (l * L)) * ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2)) =
      A.Ad δ L l j := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hsplit : (δ : K) ^ ((N + 1) * (l * L)) =
      (∏ _r : Fin N, (δ : K) ^ (l * L)) * (δ : K) ^ (l * L) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hsplit, Ad, ← pow_mul_pow_eq δ A.αn h2 l]
  rw [show ∀ a b c d : K, a * b * (c * d) = (a * c) * (b * d) from fun _ _ _ _ ↦ by ring,
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun r _ ↦ pow_mul_pow_eq δ (A.α r) (h1 r) l

 
theorem scale_mul_τ (δ : ℕ) {L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {j : Idx N}
    (hj : j ∈ box N L) :
    (scale δ L l m₀ m : K) * A.τ j m₀ m l = A.Qd δ l m₀ j * A.Γd δ m j * A.Ad δ L l j := by
  rw [← A.pow_mul_eval_Q, ← A.pow_mul_prod_γ, ← A.pow_mul_prod_α l hj, scale, τ, Nat.cast_pow,
    pow_add, pow_add]
  ring

section Integral

variable {δ : ℕ} (hα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (hαn : IsIntegral ℤ ((δ : K) * A.αn))
  (hβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (hβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
include hα hαn hβ hβ₀

 
theorem isIntegral_scale_mul_τ {L : ℕ} (l m₀ : ℕ) (m : Fin N → ℕ) {j : Idx N}
    (hj : j ∈ box N L) : IsIntegral ℤ ((scale δ L l m₀ m : K) * A.τ j m₀ m l) := by
  rw [A.scale_mul_τ δ l m₀ m hj]
  refine ((IsIntegral.sum _ fun μ _ ↦ (isIntegral_natCast _).mul (hβ₀.pow _)).mul
    (IsIntegral.prod _ fun r _ ↦ ((isIntegral_natCast _).add
      ((isIntegral_natCast _).mul (hβ r))).pow _)).mul ?_
  exact (IsIntegral.prod _ fun r _ ↦ (isIntegral_natCast _).mul ((hα r).pow _)).mul
    ((isIntegral_natCast _).mul (hαn.pow _))

end Integral

section House

variable [NumberField K]

omit [NumberField K] in
lemma natCast_eq_intCast (n : ℕ) : (n : K) = ((n : ℤ) : K) := (Int.cast_natCast n).symm

lemma house_natCast (n : ℕ) : house (n : K) = n := by
  rw [natCast_eq_intCast, house_intCast]
  simp

lemma house_natCast_mul (n : ℕ) (x : K) : house ((n : K) * x) = n * house x := house_nat_mul x n

omit A in
 
lemma house_prod_le' {ι : Type*} (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  simpa [house, map_prod] using Finset.norm_prod_le s (fun i ↦ canonicalEmbedding K (f i))

variable {δ : ℕ} {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
  (hα : ∀ r, house ((δ : K) * A.α r) ≤ G) (hαn : house ((δ : K) * A.αn) ≤ G)
  (hβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (hβ₀ : house ((δ : K) * A.β₀) ≤ G)
  {L : ℕ} {j : Idx N} (hj : j ∈ box N L)
include hG hj

include hδG hβ₀ in
lemma house_Qd_le (l m₀ : ℕ) :
    house (A.Qd δ l m₀ j) ≤ (m₀ + 1) * ((2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L) := by
  obtain ⟨h0, -, h2⟩ := mem_box.mp hj
  have hG0 : 0 ≤ G := by linarith
  refine (house_sum_le_sum_house _ _).trans ?_
  have hterm : ∀ μ ∈ Finset.range (m₀ + 1),
      house (((m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) * δ ^ μ : ℕ)
        : K) * ((δ : K) * A.β₀) ^ (m₀ - μ)) ≤ (2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L := by
    intro μ hμ
    have hμ' : μ ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
    rw [house_natCast_mul, house_pow]
    push_cast
    have hL1 : ((j.1 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h0.trans (Nat.le_succ L)
    have hL2 : ((j.2.2 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h2.trans (Nat.le_succ L)
    have hch : ((m₀.choose μ : ℕ) : ℝ) ≤ 2 ^ m₀ := by exact_mod_cast Nat.choose_le_two_pow m₀ μ
    have hdesc : ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ μ := by
      calc ((j.1.descFactorial μ : ℕ) : ℝ) ≤ ((j.1 : ℕ) : ℝ) ^ μ := by
            exact_mod_cast Nat.descFactorial_le_pow _ _
        _ ≤ _ := by gcongr
    have hl : ((l : ℝ)) ^ (j.1 - μ) ≤ ((l : ℝ) + 1) ^ L := by
      calc ((l : ℝ)) ^ (j.1 - μ) ≤ ((l : ℝ) + 1) ^ (j.1 - μ) := by gcongr; linarith
        _ ≤ ((l : ℝ) + 1) ^ L := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
            (by omega)
    have hh := house_nonneg ((δ : K) * A.β₀)
    have hh' := pow_nonneg hh (m₀ - μ)
    have e1 : ((L : ℝ) + 1) ^ μ * ((L : ℝ) + 1) ^ (m₀ - μ) = ((L : ℝ) + 1) ^ m₀ := by
      rw [← pow_add, Nat.add_sub_cancel' hμ']
    have e2 : G ^ μ * G ^ (m₀ - μ) = G ^ m₀ := by rw [← pow_add, Nat.add_sub_cancel' hμ']
    calc (m₀.choose μ : ℝ) * (j.1.descFactorial μ : ℝ) * (j.2.2 : ℝ) ^ (m₀ - μ) *
          (l : ℝ) ^ (j.1 - μ) * (δ : ℝ) ^ μ * house ((δ : K) * A.β₀) ^ (m₀ - μ)
        ≤ 2 ^ m₀ * ((L : ℝ) + 1) ^ μ * ((L : ℝ) + 1) ^ (m₀ - μ) * ((l : ℝ) + 1) ^ L * G ^ μ *
            G ^ (m₀ - μ) := by
          gcongr
      _ = 2 ^ m₀ * (((L : ℝ) + 1) ^ μ * ((L : ℝ) + 1) ^ (m₀ - μ)) * ((l : ℝ) + 1) ^ L *
            (G ^ μ * G ^ (m₀ - μ)) := by ring
      _ = (2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L := by
          rw [e1, e2, mul_pow, mul_pow]
          ring
  calc ∑ μ ∈ Finset.range (m₀ + 1), house _ ≤
        ∑ _μ ∈ Finset.range (m₀ + 1), (2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L :=
        Finset.sum_le_sum hterm
    _ = _ := by simp

include hδG hβ in
lemma house_Γd_le (m : Fin N → ℕ) :
    house (A.Γd δ m j) ≤ (2 * (L + 1) * G) ^ (∑ r, m r) := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hG0 : 0 ≤ G := by linarith
  rw [Γd, ← Finset.prod_pow_eq_pow_sum]
  refine (house_prod_le' _ _).trans (Finset.prod_le_prod₀ (fun _ _ ↦ house_nonneg _)
    fun r _ ↦ ?_)
  rw [house_pow]
  refine pow_le_pow_left₀ (house_nonneg _) ?_ _
  have hL1 : ((j.2.1 r : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast (h1 r).trans (Nat.le_succ L)
  have hL2 : ((j.2.2 : ℕ) : ℝ) ≤ L + 1 := by exact_mod_cast h2.trans (Nat.le_succ L)
  calc house (((δ * j.2.1 r : ℕ) : K) + (j.2.2 : K) * ((δ : K) * A.β r))
      ≤ house ((δ * j.2.1 r : ℕ) : K) + house ((j.2.2 : K) * ((δ : K) * A.β r)) :=
        house_add_le _ _
    _ = (δ : ℝ) * j.2.1 r + j.2.2 * house ((δ : K) * A.β r) := by
        rw [house_natCast, house_natCast_mul]; push_cast; ring
    _ ≤ G * (L + 1) + (L + 1) * G := by
        have hb := hβ r
        have hh := house_nonneg ((δ : K) * A.β r)
        gcongr
    _ = 2 * (L + 1) * G := by ring

include hδG hα hαn in
lemma house_Ad_le (l : ℕ) : house (A.Ad δ L l j) ≤ G ^ ((N + 1) * (l * L)) := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hG0 : 0 ≤ G := by linarith
  have hfac : ∀ (x : K) (e : ℕ), e ≤ L → house ((δ : K) * x) ≤ G →
      house (((δ ^ (l * (L - e)) : ℕ) : K) * ((δ : K) * x) ^ (l * e)) ≤ G ^ (l * L) := by
    intro x e he hx
    rw [house_natCast_mul, house_pow]
    push_cast
    have hh := house_nonneg ((δ : K) * x)
    have hh' := pow_nonneg hh (l * e)
    calc (δ : ℝ) ^ (l * (L - e)) * house ((δ : K) * x) ^ (l * e)
        ≤ G ^ (l * (L - e)) * G ^ (l * e) := by
          gcongr
      _ = G ^ (l * L) := by rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel he]
  rw [Ad]
  refine (house_mul_le _ _).trans ?_
  calc house (∏ r, ((δ ^ (l * (L - j.2.1 r)) : ℕ) : K) * ((δ : K) * A.α r) ^ (l * j.2.1 r)) *
        house (((δ ^ (l * (L - j.2.2)) : ℕ) : K) * ((δ : K) * A.αn) ^ (l * j.2.2))
      ≤ (∏ _r : Fin N, G ^ (l * L)) * G ^ (l * L) := by
        refine mul_le_mul ((house_prod_le' _ _).trans (Finset.prod_le_prod₀
          (fun _ _ ↦ house_nonneg _) fun r _ ↦ hfac _ _ (h1 r) (hα r))) (hfac _ _ h2 hαn)
          (house_nonneg _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hG0 _)
    _ = G ^ ((N + 1) * (l * L)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
        congr 1
        ring

include hδG hα hαn hβ hβ₀ in
 
theorem house_scale_mul_τ_le (l m₀ : ℕ) (m : Fin N → ℕ) :
    house ((scale δ L l m₀ m : K) * A.τ j m₀ m l) ≤
      (m₀ + 1) * ((2 * (L + 1) * G) ^ m₀ * (l + 1) ^ L) * (2 * (L + 1) * G) ^ (∑ r, m r) *
        G ^ ((N + 1) * (l * L)) := by
  rw [A.scale_mul_τ δ l m₀ m hj]
  refine (house_mul_le _ _).trans ?_
  refine mul_le_mul ((house_mul_le _ _).trans ?_) (A.house_Ad_le hG hδG hα hαn hj l)
    (house_nonneg _) (by positivity)
  exact mul_le_mul (A.house_Qd_le hG hδG hβ₀ hj l m₀) (A.house_Γd_le hG hδG hβ hj m)
    (house_nonneg _) (by positivity)

end House

end Matveev.Baker.AlgData
end BaysSec_168
