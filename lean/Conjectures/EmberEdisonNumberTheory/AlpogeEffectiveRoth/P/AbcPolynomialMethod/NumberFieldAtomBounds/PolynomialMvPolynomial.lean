module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.RenameEqTotalDegree

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ArithmeticAllDegreesFormCondition
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def polynomialMvPolynomial_3 (v : elimInr fun _ : Fin d => n) : WittVectorDegrees.V d := v.1

theorem injectiveElimInr_3 : Function.Injective (polynomialMvPolynomial_3 : elimInr (fun _ : Fin d => n) → WittVectorDegrees.V d) := Subtype.val_injective

theorem univEqOne {ι : Type} [Fintype ι] [DecidableEq ι] : valuationLtOne_2 (Finset.univ : Finset ι) = 1 := by
  funext l
  simp [valuationLtOne_2]

theorem finsuppIdentity_6 (a : ProjectiveVarietiesCondition fun _ : Fin d => n) :
    (Finsupp.weight (WittVectorDegrees.depInProof_15 p) (a.mapDomain polynomialMvPolynomial_3) : ℝ) = asIdealEqP p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := finsuppEqPow (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have e : Finsupp.weight (WittVectorDegrees.depInProof_15 p) (a.mapDomain polynomialMvPolynomial_3) = Finsupp.weight (depInProof_3 p n Finset.univ) a := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj injectiveElimInr_3]
    simp [depInProof_3, WittVectorDegrees.depInProof_15, polynomialMvPolynomial_3]
  rw [e, ← mul_div_assoc, ← univEqOne, ← h, mul_div_cancel_right₀ _ hp]

variable {K : Type} [Field K]

theorem bEqMapDomain {Q : idealMvPowerSeries K fun _ : Fin d => n} {b : WittVectorDegrees.V d →₀ ℕ} (hb : b ∈ (rename polynomialMvPolynomial_3 Q).support) :
    ∃ a ∈ Q.support, b = a.mapDomain polynomialMvPolynomial_3 := by
  classical
  rw [support_rename_of_injective injectiveElimInr_3, Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨a, ha, rfl⟩

theorem renameInProof {N : ℝ} {Q : idealMvPowerSeries K fun _ : Fin d => n} (hQ : Q ∈ submoduleDep p _ K 1 N) :
    WittVectorDegrees.PolynomialCondition (WittVectorDegrees.depInProof_15 p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename polynomialMvPolynomial_3 Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := bEqMapDomain hb
  refine Nat.le_floor ?_
  rw [finsuppIdentity_6]
  exact mul_le_mul_of_nonneg_right (depIffSupport.1 hQ a ha) (by positivity)

theorem renameInProof_2 {θ : ℝ} (hθ : 0 < θ) {Q : idealMvPowerSeries K fun _ : Fin d => n} (hQ : Q ∈ submoduleDep_7 p _ K 1 θ) :
    WittVectorDegrees.SupportFinsuppCondition (WittVectorDegrees.depInProof_15 p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename polynomialMvPolynomial_3 Q) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  intro b hb
  obtain ⟨a, ha, rfl⟩ := bEqMapDomain hb
  refine Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 ?_)
  rw [finsuppIdentity_6]
  exact mul_lt_mul_of_pos_right (depIffSupport_5.1 hQ a ha) (by positivity)

theorem renameMemSupported (Q : idealMvPowerSeries K fun _ : Fin d => n) :
    rename polynomialMvPolynomial_3 Q ∈ supported K {v : WittVectorDegrees.V d | WittVectorDegrees.wittVector_52 v < n * d} := by
  classical
  rw [mem_supported]
  intro v hvImpl
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (vars_rename polynomialMvPolynomial_3 Q (Finset.mem_coe.1 hvImpl))
  have h1 : u.1.2 + 1 ≤ n := u.2
  have h2 := u.1.1.2
  have h3 := Nat.mul_le_mul_right d h1
  change u.1.2 * d + u.1.1 < n * d
  rw [add_mul] at h3
  omega

theorem renameIdentity_4 (z : Pt p (Fin d) K) (Q : idealMvPowerSeries K fun _ : Fin d => n) :
    WittVectorDegrees.trans z (rename polynomialMvPolynomial_3 Q) = rename polynomialMvPolynomial_3 (algebraicIndependentEqZero _ K z Q) := by
  have e : WittVectorDegrees.trans z (rename polynomialMvPolynomial_3 Q) =
      ev K (fun _ : Fin d => n) (fun i => WittVectorDegrees.coeffEqSupport p K (MvPolynomial (WittVectorDegrees.V d) K) (z i) + WittVectorDegrees.aevalIdentity p K i) Q := by
    rw [WittVectorDegrees.trans, WittVectorDegrees.ev, aeval_rename]
    rfl
  rw [e, algebraicIndependentEqZero, subfieldIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun i => ?_) Q
  rw [Pt.addIdentity_41, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [Pt.map, WittVectorDegrees.coeffEqSupport]
  · refine TruncatedWittVector.ext fun j => ?_
    have hX := rename_X (R := K) polynomialMvPolynomial_3 (⟨(i, j), j.2⟩ : elimInr fun _ : Fin d => n)
    refine Eq.trans ?_ (hX.symm.trans ?_) <;> simp [WittVector.coeff_truncate, Pt.map, aevalIdentity, WittVectorDegrees.aevalIdentity, j.2, polynomialMvPolynomial_3]

omit [Fact p.Prime] in
theorem gEqZero_3 [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K} (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) : H = 0 := by
  classical
  have hinj : Set.InjOn (fun k : ℕ => (k : K)) (Finset.range (D + 1) : Finset ℕ) := by
    intro a ha b hb hab
    have ha' : a < D + 1 := by simpa using ha
    have hb' : b < D + 1 := by simpa using hb
    exact CharP.natCast_injOn_Iio K p (show a < p by omega) (show b < p by omega) hab
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image fun k : ℕ => (k : K))
    (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    have := h (fun i => k i) fun i => by
      have := Finset.mem_range.1 (hk i)
      omega
    simpa [hkx] using this

theorem normLePow (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : idealMvPowerSeries K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ submoduleDep p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ submoduleDep_4 _ K (wittVector_2 p K ω) 1 θ) → Q = 0 := by
  obtain ⟨D, hD⟩ := WittVectorDegrees.constantCoeffEqZero_3 (n * d) M
  refine ⟨D, fun p _ hAdjoinMembership K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra hAevalGtElim
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have hNsImpl : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, hAevalEqAlgebraMap_4, hPeriodicIdentity_2⟩ := hD (WittVectorDegrees.depInProof_37 (p := p) (n := d) (k := K)) (rename polynomialMvPolynomial_3 Q) _ _
    (fun h => hAevalGtElim (rename_injective polynomialMvPolynomial_3 injectiveElimInr_3 (by simpa using h))) (renameMemSupported Q) (renameInProof hQ)
    (Nat.succ_pos _) hNsImpl
  obtain ⟨H₀, rfl, hdegImpl⟩ := WittVectorDegrees.LeWeightOfNeZeroExistsRenameEqOfTheory.renameEqTotalDegree hAdjoinMembership hAevalEqAlgebraMap_4
  refine hH ?_
  rw [gEqZero_3 hAdjoinMembership hdegImpl fun ω h => ?_, map_zero]
  have h2 := hPeriodicIdentity_2 (WittVectorDegrees.trans (wittVector_2 p K ω)) (WittVectorDegrees.supportedToSubring _) (WittVectorDegrees.shiftGt_4 _) (by
    rw [renameIdentity_4]
    exact renameInProof_2 hθ (hω ω h))
  rw [WittVectorDegrees.constantCoeffIdentity_3, WittVectorDegrees.ev, aeval_rename] at h2
  simpa [Function.comp_def, wittVectorIdentity_8, aeval_eq_eval] using h2

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ArithmeticAllDegreesFormCondition
