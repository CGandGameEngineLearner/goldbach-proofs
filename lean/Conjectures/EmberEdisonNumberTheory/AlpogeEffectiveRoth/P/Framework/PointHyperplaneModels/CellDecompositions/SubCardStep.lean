module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.PowPosOut
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.SignType

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {α α' : M.F} (h : L2Filtration.IsOpposite α α') {ϱ : ℕ}

def subCardStep (ϱ f : ℕ) (x : submonoidEnd_2 (Frobenius.ofPerfectRing K p) M) (i : ℕ) : ℝ :=
  subCard (fun n => (supportMonomial_3 p h f 0 ϱ).z'.step n) (Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (submonoidEnd_2.submonoidEndSub (f + i) (0 : K) (supportMonomial_3 p h (f + i) 0 ϱ) x)

theorem submonoidEndBound_17 {I : Type} [Fintype I] {e c : BinaryForms.TopIntSmulSubData M} {Γ Γ₀ Γ₁ : Set ℝ} (C : EtaleCoordinates e α α' ϱ Γ I)
    (h₁ : L2Filtration.PairingsCancelOnSteps e.z e.z' α) (h₂ : L2Filtration.PairingsCancelOnSteps e.z e.z' α') {f i₀ i i' : ℕ} {τ : ℤ → ℝ}
    (hτ : ∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) (hc : SupportMonomialComapBoundStepStep e c fun m => supportMonomial_3 p h (f + i) (τ m) ϱ) {X : SaturatedFamily M}
    (hX : X.HasFiniteDegree) (hXe : ∀ u : M.toSubmoduleSystem.subalgebraEnd, (∀ S, L2Filtration.PairingsCancelAt e.z e.z' S → S.subInProof_3 u ≤ S) →
      ∀ q, (X.b q).subInProof_3 u ≤ X.b q)
    (g₀ : normLePow (p ^ (f + i₀)) 0 ⊆ Γ₀) (g₁ : ∀ k, normLePow (p ^ (f + i)) (τ (C.m k)) ⊆ Γ₁)
    (g' : normLePow (p ^ (f + i')) 0 ⊆ Γ) (s₀ : Γ₀ ⊆ Γ) (s₁ : Γ₁ ⊆ Γ) {δ₀ δ₁ β : ℝ} (hδ₀ : 2 / ((p ^ i : ℕ) : ℝ) ≤ δ₀)
    (hδ₁ : 2 / ((p ^ i' : ℕ) : ℝ) ≤ δ₁) (b₀ : val (C.E (C.finitePlaceEqFinrank Γ₀ δ₀)) ≤ β) (b₁ : val (C.E (C.finitePlaceEqFinrank Γ₁ δ₁)) ≤ β) :
    RealValuedLattice.rankDistance (submonoidEnd_2.submonoidEndSub (f + i') (0 : K) (supportMonomial_3 p h (f + i') 0 ϱ) (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX))
      ((supportMonomial_3 p h (f + i') 0 ϱ).subInProof_27 Unit (submonoidEnd_2.submonoidEndSub (f + i) (0 : K) c (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX))) ≤
      (8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1)) * β +
        2 * (subCardStep h ϱ f (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX) i' - subCardStep h ϱ f (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX) i₀) := by
  have pos : ∀ n, 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos
  have hN : (1 : ℝ) ≤ p ^ f := by exact_mod_cast pos f
  have zero : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have subInProof_11 := (powInclusion p f i₀).trans g₀
  have hx := C.powBoundInProof_187 (p := p) f
  have inlDep := C.inlConditionGtSignType h h₁ h₂ f i₀ (g₀.trans s₀)
  have coeffEqAeval := C.inlConditionGtSignType h h₁ h₂ f i' g'
  have hUnionInterDistribRight := C.inlConditionGtPow h h₁ h₂ f zero (subInProof_11.trans s₀)
  have rep := C.inlConditionGt hc (f := fun m k => ⌊p ^ (f + i) * C.a k + τ m⌋) fun k =>
    C.inlConditionGtPow h h₁ h₂ (f + i) (hτ _) ((g₁ k).trans s₁)
  obtain ⟨d, hUnionInterDistribRight_2⟩ := C.existsSupportMonomialInlCondition fun k =>
    (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + signType (p ^ i) (τ (C.m k)) (p ^ f * C.a k)
  have isOpenMemTarget : RealValuedLattice.rankDistance (submonoidEnd_2.submonoidEndSub (f + i) (0 : K) d (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX))
      (submonoidEnd_2.submonoidEndSub (f + i) (0 : K) c (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX)) ≤ 4 * val (C.E (C.finitePlaceEqFinrank Γ₀ δ₀)) := by
    rw [submonoidEndEqPull, submonoidEndEqPull]
    refine C.stepLeMul hUnionInterDistribRight_2 rep (fun k hk => ?_) _ (by rw [matrixEqOne_2]; exact one_ne_zero)
    rw [← C.addEqSignType hN (pos i) (hτ _) subInProof_11 hδ₀ hk]
    congr 1
    push_cast; ring
  have comapBoundZeroLeOneLe : C.finrankIdentityLowRange C.m (C.subInProof_91 (fun k => ⌊(p : ℝ) ^ f * C.a k⌋) (ϱ * p ^ f) (X.supportMemIdeal (toZeroMatrix (0 : K)) _)) :=
    SubalgebraEndIdemSupportIdentityData_3.hsSumIff fun m => submoduleSystemSub_11 X (by rw [C.mulEqInter_2, Set.inter_self])
      (fun q => iffSubEnd.2 (hXe _ (C.comapBound m) q)) _ _
  have core := C.subCardBound_2 (x := fun k => ⌊(p : ℝ) ^ f * C.a k⌋) comapBoundZeroLeOneLe
    (s := Finset.Icc (-(ϱ * p ^ f : ℕ)) (ϱ * p ^ f : ℕ))
    (c' := fun k => (p ^ i' : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + signType (p ^ i') 0 (p ^ f * C.a k))
    (fun k => Finset.mem_Icc.2 (abs_le.1 ((abs_neg _).trans_le (hx k))))
    (fun k l e => by simp only [e, add_le_add_iff_left])
    (C.signTypeIdentity_4 hN (pos i) (pos i') (θ := τ) (θ' := fun _ => 0) (fun _ => zero)
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₁ k) hδ₁)
    (C.signTypeIdentity_4 hN (pos i₀) (pos i) (θ := fun _ => 0) hτ
      (fun k => by simpa only [Nat.cast_pow, ← pow_add] using g₀) hδ₀)
  have steps : (fun n : ℤ => (supportMonomial_3 p h f 0 ϱ).z'.step n) =
      fun n => C.E {k | n ≤ (-fun k => ⌊(p : ℝ) ^ f * C.a k⌋) k} := funext fun n => by
    simp only [(hUnionInterDistribRight n).2, add_zero, Pi.neg_apply, ← Int.cast_neg, Int.cast_le]
  rw [← SubalgebraEndIdemSupportIdentityData_3.submonoidEndIdentity_5 p hx f i₀ hX (fun k => signTypeNonneg (pos _) le_rfl _) inlDep,
    ← SubalgebraEndIdemSupportIdentityData_3.submonoidEndIdentity_5 p hx f i' hX (fun k => signTypeNonneg (pos _) le_rfl _) coeffEqAeval,
    ← SubalgebraEndIdemSupportIdentityData_3.submonoidEndIdentity_5 p hx f i hX (fun k => signTypeNonneg (pos _) (hτ _).1 _) hUnionInterDistribRight_2, ← steps] at core
  have card : ((Finset.Icc (-(ϱ * p ^ f : ℕ) : ℤ) (ϱ * p ^ f : ℕ)).card : ℝ) = 2 * (ϱ * p ^ f : ℕ) + 1 := by
    rw [Int.card_Icc, show ((ϱ * p ^ f : ℕ) : ℤ) + 1 - -(ϱ * p ^ f : ℕ) = (2 * (ϱ * p ^ f) + 1 : ℕ) by push_cast; ring,
      Int.toNat_natCast]
    push_cast; ring
  rw [card] at core
  rw [coeffEqAeval.subInProof_27, subCardStep, subCardStep]
  have L : (0 : ℝ) ≤ 2 * (ϱ * p ^ f : ℕ) + 1 := by positivity
  refine (RealValuedLattice.relBound_4 _ _ _).trans ((add_le_add core ((C.subBoundSubLe _ _ _).trans isOpenMemTarget)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left b₀ L, mul_le_mul_of_nonneg_left b₁ L]

theorem submonoidEndBound_2 (ϱ f : ℕ) {X : SaturatedFamily M} (hX : X.HasFiniteDegree) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ (e c : BinaryForms.TopIntSmulSubData M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toSubmoduleSystem.subalgebraEnd, (∀ S, L2Filtration.PairingsCancelAt e.z e.z' S → S.subInProof_3 u ≤ S) → ∀ q, (X.b q).subInProof_3 u ≤ X.b q) →
      L2Filtration.PairingsCancelOnSteps e.z e.z' α → L2Filtration.PairingsCancelOnSteps e.z e.z' α' → SupportMonomialComapBoundStepStep e c (fun m => supportMonomial_3 p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        RealValuedLattice.rankDistance (submonoidEnd_2.submonoidEndSub j' (0 : K) (supportMonomial_3 p h j' 0 ϱ) (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX))
          ((supportMonomial_3 p h j' 0 ϱ).subInProof_27 Unit (submonoidEnd_2.submonoidEndSub j (0 : K) c (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX))) ≤ η := by
  have bdd : BddAbove (Set.range (subCardStep h ϱ f (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX))) :=
    ⟨_, Set.forall_mem_range.2 fun _ => maxLeLog _ _ _⟩
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ i, subCardStep h ϱ f (submonoidEnd_2.gen (Frobenius.ofPerfectRing K p) f X hX) i)
    (show 0 < η / 4 by positivity))
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 8 + 16 * (2 * (ϱ * p ^ f : ℕ) + 1) := ⟨_, rfl⟩
  have hL' : 0 < L := by rw [hL]; positivity
  have hβ : 0 < η / 2 / L := by positivity
  obtain ⟨δ₀, hδ₀, b₀⟩ := asIdealIdentity α α' ϱ (icc_7 (powStrictBound_2 p (f + i₀)) 0 _ _) hβ
  obtain ⟨i₁, hi₁⟩ := powGe_3 p hδ₀
  filter_upwards [eventually_ge_atTop (f + i₁)] with j hj e c τ hτ hXe h₁ h₂ hc
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj)
  have fin : ∀ a b, ((⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, normLePow (p ^ (f + i)) (τ m)) ∩ Set.Icc a b).Finite := fun a b => by
    rw [Set.iUnion₂_inter]
    exact (Set.finite_Icc _ _).biUnion fun m _ => icc_7 (powStrictBound_2 p _) _ _ _
  obtain ⟨δ₁, hδ₁, b₁⟩ := asIdealIdentity α α' ϱ (fin _ _) hβ
  obtain ⟨i₂, hi₂⟩ := powGe_3 p hδ₁
  filter_upwards [eventually_ge_atTop (f + i₂)] with j' hj'
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hj')
  obtain ⟨I, _, ⟨C⟩⟩ := exists_etaleChart p h ϱ e h₁ h₂ (Γ := normLePow (p ^ (f + i')) 0 ∪ (normLePow (p ^ (f + i₀)) 0 ∪
    ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, normLePow (p ^ (f + i)) (τ m))) (by
      rw [Set.union_inter_distrib_right, Set.union_inter_distrib_right]
      exact (icc_7 (powStrictBound_2 p _) _ _ _).union ((icc_7 (powStrictBound_2 p _) _ _ _).union (fin _ _)))
  have s₀ := (Set.subset_union_left (s := normLePow (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := normLePow (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, normLePow (p ^ (f + i)) (τ m)))
  have s₁ := (Set.subset_union_right (s := normLePow (p ^ (f + i₀)) 0)).trans (Set.subset_union_right
    (s := normLePow (p ^ (f + i')) 0) (t := _ ∪ ⋃ m ∈ Set.Icc (-e.R : ℤ) e.R, normLePow (p ^ (f + i)) (τ m)))
  refine (submonoidEndBound_17 h C h₁ h₂ hτ hc hX hXe subset_rfl
    (fun k => Set.subset_biUnion_of_mem (u := fun m => normLePow (p ^ (f + i)) (τ m)) (abs_le.1 (C.natAbsLeSubgroup k)))
    Set.subset_union_left s₀ s₁ (hi₁ i (by omega)) (hi₂ i' (by omega)) (b₀ _ _ _ C s₀) (b₁ _ _ _ C s₁)).trans ?_
  rw [← hL, mul_div_cancel₀ _ hL'.ne']
  linarith [le_ciSup bdd i']
end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
