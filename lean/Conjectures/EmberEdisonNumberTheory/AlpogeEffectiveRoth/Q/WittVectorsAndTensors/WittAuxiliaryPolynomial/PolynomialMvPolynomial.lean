module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WeightedTotalDegreeMemVars

@[expose] public section

noncomputable section
namespace WittVectorDegrees
namespace MvPolynomialCertIsHomogeneousData
open MvPolynomial
open scoped Polynomial

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

def mvPolynomialInProof_12 (y : σ) : MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] :=
  (renameEquiv k (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft k {u // u ≠ y})

def polynomialMvPolynomial (y : σ) : MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
  (Polynomial.mapRingHom (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom).comp
    (mvPolynomialInProof_12 y).toRingEquiv.toRingHom

theorem mvPolynomialRename_4 (y : σ) (P : MvPolynomial σ k) :
    polynomialMvPolynomial y P = (mvPolynomialInProof_12 y P).map (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom := rfl

theorem mvPolynomialEqPolynomial_6 (y : σ) : polynomialMvPolynomial y (X y : MvPolynomial σ k) = Polynomial.X := by
  simp [mvPolynomialRename_4, mvPolynomialInProof_12]

theorem mvPolynomialEqPolynomial_4 {y u : σ} (h : u ≠ y) : polynomialMvPolynomial y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [mvPolynomialRename_4, mvPolynomialInProof_12, Equiv.optionSubtypeNe_symm_of_ne h]

theorem mvPolynomialEqPolynomial_5 (y : σ) (a : k) : polynomialMvPolynomial y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [mvPolynomialRename_4, mvPolynomialInProof_12]

theorem coeffIdentity_68 (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((polynomialMvPolynomial y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  classical
  rw [mvPolynomialRename_4, Polynomial.coeff_map]
  split_ifs with hb
  · have hsub : (↑b.support : Set σ) ⊆ Set.range (Subtype.val : {u // u ≠ y} → σ) := by
      intro u hu
      refine ⟨⟨u, ?_⟩, rfl⟩
      rintro rfl; exact (Finsupp.mem_support_iff.mp hu) hb
    set d := Finsupp.comapDomain (Subtype.val : {u // u ≠ y} → σ) b
      Subtype.val_injective.injOn with hd0Impl
    have hd : Finsupp.mapDomain Subtype.val d = b :=
      Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ hsub
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hd, coeff_rename_mapDomain _ Subtype.val_injective, hd]
    simp only [mvPolynomialInProof_12, AlgEquiv.trans_apply, renameEquiv_apply]
    rw [optionEquivLeft_coeff_coeff]
    have : d.optionElim i =
        Finsupp.mapDomain (Equiv.optionSubtypeNe y).symm (b + Finsupp.single y i) := by
      ext o
      rw [Finsupp.mapDomain_equiv_apply]
      cases o with
      | none => simp [hb]
      | some u => simp [hd0Impl, Ne.symm u.2]
    rw [this, coeff_rename_mapDomain _ (Equiv.injective _)]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [coeff_rename_eq_zero]
    intro d hd
    exfalso; apply hb
    rw [← hd, Finsupp.mapDomain_of_notMem_range]
    simp

theorem finsuppIdentity_95 {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((polynomialMvPolynomial y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [mem_support_iff, coeffIdentity_68] at hb
  split_ifs at hb with h
  · exact ⟨h, mem_support_iff.mpr hb⟩
  · exact absurd rfl hb

omit [DecidableEq σ] in
theorem finsuppIdentity_39 (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [map_add, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem polynomialConditionCoeff {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : PolynomialCondition w N P) (i : ℕ) :
    PolynomialCondition w (N - i * w y) ((polynomialMvPolynomial y P).coeff i) := by
  intro b hb
  have h1 := h _ (finsuppIdentity_95 hb).2
  rw [finsuppIdentity_39] at h1
  omega

theorem coeffInProof_11 {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : SupportFinsuppCondition w s P) (i : ℕ) :
    SupportFinsuppCondition w (s - i * w y) ((polynomialMvPolynomial y P).coeff i) := by
  intro b hb
  have h1 := h _ (finsuppIdentity_95 hb).2
  rw [finsuppIdentity_39] at h1
  omega

theorem natDegreeLeN_6 {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : PolynomialCondition w N P) :
    (polynomialMvPolynomial y P).natDegree * w y ≤ N := by
  by_cases h0 : polynomialMvPolynomial y P = 0
  · simp [h0]
  have hl : (polynomialMvPolynomial y P).coeff (polynomialMvPolynomial y P).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
  obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.mp hl
  rw [← mem_support_iff] at hb
  have h1 := h _ (finsuppIdentity_95 hb).2
  rw [finsuppIdentity_39] at h1
  omega

theorem coeffMemSupported {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (polynomialMvPolynomial y P).coeff i ∈ supported k {v | rk v < l} := by
  classical
  rw [mem_supported] at hP ⊢
  intro u hu
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu
  obtain ⟨b, hb, hubImpl⟩ := hu
  obtain ⟨hby, hb2⟩ := finsuppIdentity_95 hb
  have huy : u ≠ y := by rintro rfl; exact (Finsupp.mem_support_iff.mp hubImpl) hby
  have : u ∈ P.vars := by
    rw [mem_vars_iff_mem_support]
    refine ⟨_, hb2, ?_⟩
    rw [Finsupp.mem_support_iff] at hubImpl ⊢
    simp [Ne.symm huy, hubImpl]
  have h2 : rk u < l + 1 := hP this
  have h3 : rk u ≠ l := fun h => huy (hrk (h.trans hy.symm))
  show rk u < l
  omega

theorem polynomialIdentity_37 {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : polynomialMvPolynomial y c = Polynomial.C c := by
  rw [supported_eq_range_rename] at hc
  obtain ⟨c', rfl⟩ := hc
  have : (polynomialMvPolynomial y).comp (rename ((↑) : s → σ)).toRingHom =
      (Polynomial.C : MvPolynomial σ k →+* (MvPolynomial σ k)[X]).comp (rename ((↑) : s → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [mvPolynomialEqPolynomial_5]
    · intro u
      have hu : (u : σ) ≠ y := fun h => hy (h ▸ u.2)
      simp [mvPolynomialEqPolynomial_4 hu]
  exact congrArg (fun f => f c') this

theorem natDegreeEqMvPolynomial (y : σ) (P : MvPolynomial σ k) :
    (polynomialMvPolynomial y P).natDegree = (mvPolynomialInProof_12 y P).natDegree := by
  rw [mvPolynomialRename_4]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _

end MvPolynomialCertIsHomogeneousData
end WittVectorDegrees
