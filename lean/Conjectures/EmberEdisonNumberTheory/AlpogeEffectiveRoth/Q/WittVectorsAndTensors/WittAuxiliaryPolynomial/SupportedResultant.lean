module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WeightedTotalDegreeMemVars
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.PolynomialMvPolynomial
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ResultantNeZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.RangePos

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

namespace MvPolynomialCertIsHomogeneousData

theorem natDegreeBound_21 {σ k : Type*} [CommRing k] [DecidableEq σ] (y : σ)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support) : a y ≤ (polynomialMvPolynomial y P).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  rw [MvPolynomial.ne_zero_iff]
  refine ⟨a - Finsupp.single y (a y), ?_⟩
  rw [coeffIdentity_68, if_pos (by simp)]
  have : a - Finsupp.single y (a y) + Finsupp.single y (a y) = a :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr le_rfl)
  rw [this]; exact mem_support_iff.mp ha

theorem polynomialIdentity_74 {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : ConstVarSaturationData rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    polynomialMvPolynomial y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((polynomialMvPolynomial y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  set c := τ (X y) - X y with hc
  have hcs : c ∈ supported k {v | rk v < l} := by have := hτ y; rwa [hy] at this
  have hynImpl : y ∉ {v | rk v < l} := by simp [hy]
  have mvPowerSeries_49 : ∀ a, τ (C a) = C a := fun a => by rw [← MvPolynomial.algebraMap_eq]; exact τ.commutes a
  rw [supported_eq_range_rename] at hP
  obtain ⟨P', rfl⟩ := hP
  have : ((polynomialMvPolynomial y).comp (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom =
      (((Polynomial.taylorAlgHom c).toRingHom).comp
        ((Polynomial.mapRingHom (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp (polynomialMvPolynomial y))).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [mvPowerSeries_49, mvPolynomialEqPolynomial_5]
    · intro u
      by_cases huy : (u : σ) = y
      · have hYIdentity_3 : τ (X y) = X y + c := by rw [hc]; ring
        simp [huy, hYIdentity_3, mvPolynomialEqPolynomial_6, polynomialIdentity_37    hynImpl hcs]
      · have hul : rk (u : σ) < l := by
          have h1 : rk (u : σ) < l + 1 := u.2
          have h2 : rk (u : σ) ≠ l := fun h => huy (hrk (h.trans hy.symm))
          omega
        have hSupportedEqBy : τ (X (u : σ)) ∈ supported k {v | rk v < l} := by
          have h1 := hτ (u : σ)
          have h2 : X (u : σ) ∈ supported k {v | rk v < l} := X_mem_supported.mpr hul
          have h3 : τ (X (u : σ)) - X (u : σ) ∈ supported k {v | rk v < l} :=
            supported_mono (s := {v | rk v < rk (u : σ)}) (t := {v | rk v < l})
              (by intro v hvImpl; exact lt_trans hvImpl hul) h1
          simpa using add_mem h3 h2
        simp [mvPolynomialEqPolynomial_4 huy, polynomialIdentity_37 hynImpl hSupportedEqBy]
  have := congrArg (fun f => f P') this
  simpa using this

end MvPolynomialCertIsHomogeneousData

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem elim (hw : ∀ v, 0 < w v) (hrk : Function.Injective rk) {P Q : MvPolynomial σ k}
    {N s M l : ℕ} (hP : P ≠ 0) (hPQ : IsRelPrime P Q)
    (hPl : P ∈ supported k {v | rk v < l + 1}) (hQl : Q ∈ supported k {v | rk v < l + 1})
    (hPN : PolynomialCondition w N P) (polynomialCondition_12 : PolynomialCondition w N Q) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧ PolynomialCondition w N' R ∧
      0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
      ∀ τ, ConstVarSaturationData rk τ → SupportFinsuppCondition w s (τ P) → SupportFinsuppCondition w s (τ Q) → SupportFinsuppCondition w s' (τ R) := by
  classical
  have hPMemSupported : P ∈ supported k {v | rk v < l} →
      ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧
        PolynomialCondition w N' R ∧ 0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
        ∀ τ, ConstVarSaturationData rk τ → SupportFinsuppCondition w s (τ P) → SupportFinsuppCondition w s (τ Q) → SupportFinsuppCondition w s' (τ R) := by
    intro h
    refine ⟨P, N, s, hP, h, hPN, hs, ?_, fun τ _ h1 _ => h1⟩
    calc N ≤ M * s := hM
      _ ≤ 8 * (M + 1) ^ 2 * s := Nat.mul_le_mul_right _ (by nlinarith)
  by_cases hy : ∃ y, rk y = l
  swap
  · push Not at hy
    apply hPMemSupported
    refine supported_mono ?_ hPl
    intro v hvImpl
    simp only [Set.mem_ofPred_eq] at hvImpl ⊢
    have := hy v; omega
  obtain ⟨y, hy⟩ := hy
  by_cases hδ1 : (MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y P).natDegree = 0
  · apply hPMemSupported
    rw [mem_supported] at hPl ⊢
    intro u hu
    have hu' := hu
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu'
    obtain ⟨a, ha, hua⟩ := hu'
    have h1 : rk u < l + 1 := hPl hu
    have h2 : u ≠ y := by
      rintro rfl
      have := MvPolynomialCertIsHomogeneousData.natDegreeBound_21 u ha
      rw [hδ1] at this
      exact (Finsupp.mem_support_iff.mp hua) (by omega)
    have h3 : rk u ≠ l := fun h => h2 (hrk (h.trans hy.symm))
    show rk u < l
    omega
  have hdP := MvPolynomialCertIsHomogeneousData.natDegreeLeN_6 (y := y) hPN
  have hMvPolynomialIdentity_8 := MvPolynomialCertIsHomogeneousData.natDegreeLeN_6 (y := y) polynomialCondition_12
  set F := MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y P with hF
  set G := MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y Q with hG
  have hsum := MvPolynomialCertIsHomogeneousData.rangePos (δ := F.natDegree + G.natDegree) (W := w y) (M := M) (N := N)
    (by omega) (hw y) hs hM
    (by rw [Nat.add_mul]; omega)
  refine ⟨Polynomial.resultant F G F.natDegree G.natDegree, (F.natDegree + G.natDegree) * N,
    ∑ i ∈ Finset.range (F.natDegree + G.natDegree), (s - i * w y), ?_, ?_, ?_, hsum.1, hsum.2, ?_⟩
  ·
    have hrel : IsRelPrime (MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 (k := k) y P) (MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 y Q) := by
      intro d h1 h2
      have hu := hPQ (by simpa using map_dvd (MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 y).symm h1)
        (by simpa using map_dvd (MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 y).symm h2)
      simpa using hu.map (MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 y)
    have hP' : MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 (k := k) y P ≠ 0 :=
      fun h => hP ((MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 y).injective (h.trans (map_zero _).symm))
    have hNeInProof := MvPolynomialCertIsHomogeneousData.resultantNeZero_2 hP' hrel
    have hEvalGt : Polynomial.resultant F G F.natDegree G.natDegree =
        rename (Subtype.val : {u // u ≠ y} → σ) (Polynomial.resultant (MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 y P) (MvPolynomialCertIsHomogeneousData.mvPolynomialInProof_12 y Q)) := by
      rw [hF, hG, MvPolynomialCertIsHomogeneousData.natDegreeEqMvPolynomial, MvPolynomialCertIsHomogeneousData.natDegreeEqMvPolynomial, MvPolynomialCertIsHomogeneousData.mvPolynomialRename_4, MvPolynomialCertIsHomogeneousData.mvPolynomialRename_4,
        Polynomial.resultant_map_map]
      rfl
    rw [hEvalGt]
    intro h0
    apply hNeInProof
    exact rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm)
  ·
    exact MvPolynomialCertIsHomogeneousData.resultantMembership (supported k {v | rk v < l}).toSubring
      (fun i => MvPolynomialCertIsHomogeneousData.coeffMemSupported hrk hy hPl i) (fun i => MvPolynomialCertIsHomogeneousData.coeffMemSupported hrk hy hQl i) _ _
  ·
    exact MvPolynomialCertIsHomogeneousData.polynomialConditionResultant (fun i => (MvPolynomialCertIsHomogeneousData.polynomialConditionCoeff hPN i).mono (Nat.sub_le _ _))
      (fun i => (MvPolynomialCertIsHomogeneousData.polynomialConditionCoeff polynomialCondition_12 i).mono (Nat.sub_le _ _)) _ _
  ·
    intro τ hτ hPBound_7 hAlgebraMapIdentity_16
    have e1 : τ (Polynomial.resultant F G F.natDegree G.natDegree) =
        Polynomial.resultant (MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y (τ P)) (MvPolynomialCertIsHomogeneousData.polynomialMvPolynomial y (τ Q)) F.natDegree G.natDegree := by
      rw [MvPolynomialCertIsHomogeneousData.polynomialIdentity_74 hrk hy hτ hPl, MvPolynomialCertIsHomogeneousData.polynomialIdentity_74 hrk hy hτ hQl, MvPolynomialCertIsHomogeneousData.resultantIdentity _ _ _
        (Polynomial.natDegree_map_le) (Polynomial.natDegree_map_le), Polynomial.resultant_map_map]
      rfl
    rw [e1]
    exact MvPolynomialCertIsHomogeneousData.sumMemRange_4 (fun i => MvPolynomialCertIsHomogeneousData.coeffInProof_11 hPBound_7 i) (fun i => MvPolynomialCertIsHomogeneousData.coeffInProof_11 hAlgebraMapIdentity_16 i) _ _

end WittVectorDegrees
