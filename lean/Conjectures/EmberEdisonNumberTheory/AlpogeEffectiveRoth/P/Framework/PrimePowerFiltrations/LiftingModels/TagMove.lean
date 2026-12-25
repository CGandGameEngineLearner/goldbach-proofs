module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
open RadialMetricAction IsCompleteCAT0 FiniteMassSubmoduleSystem

section Action
variable {K : Type} [Field K] {N : FiniteMassSubmoduleSystem.{0} K} {Γ T : Type}

def subInProof_85 {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) : N.Sub κ :=
  ⨆ i, SubmoduleSystem.Sub.columnImage (fun k => t k i) ((x i).step (α i))

theorem appMatrix_2 {N' : FiniteMassSubmoduleSystem.{0} K} (φ : N.toSubmoduleSystem.Hom N'.toSubmoduleSystem)
    (h : ∀ A : N.Sub Unit, rank (M := N') (φ.app Unit A) = rank A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (subInProof_85 t x α) = subInProof_85 t (fun i => mapFiltration φ h (x i)) α := by
  simp only [subInProof_85, appIdentity_14, φ.appIdentity_6, coneEqApp]

def MatrixCondition_17 (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    rank (subInProof_85 t (fun i => x (σ g (a i))) α) = rank (subInProof_85 t (fun i => x (a i)) α)

theorem appEqStep_2 {x : T → N.F} {σ : Γ → T → T} (inv : MatrixCondition_17 x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι], N.genClosure (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.toSubmoduleSystem.Hom N.toSubmoduleSystem, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), rank (M := N) (ψ.app ι A) = rank A := by
  let r : Option (T × ℝ) → T × ℝ := fun q => q.getD (o, 0)
  have range : (Set.range fun q => (x (r q).1).step (r q).2) = Set.range fun q : T × ℝ => (x q.1).step q.2 :=
    Function.Surjective.range_comp (f := r) (fun q => ⟨some q, rfl⟩) fun q : T × ℝ => (x q.1).step q.2
  obtain ⟨ψ, hψ, hlg⟩ := toRingHomEqAlgebraMap N N (fun q => (x (r q).1).step (r q).2) (fun q => (x (σ g (r q).1)).step (r q).2)
    (by simp [r, ho, L2Filtration.stepEqBot]) (by simp [r, hσ, L2Filtration.stepEqBot]) (fun ι _ => by rw [range, gen])
    fun a t => (inv g t (fun i => (r (a i)).1) fun i => (r (a i)).2).symm
  exact ⟨ψ, fun τ α => hψ (some (τ, α)), hlg⟩

theorem existsSub_5 [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : MatrixCondition_17 x σ) {o : T} (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : FiniteMassSubmoduleSystem.{0} K) (φ : M₀.toSubmoduleSystem.Hom N.toSubmoduleSystem)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), rank (M := N) (φ.app ι S) = rank S) (a : Action Γ M₀) (x₀ : T → M₀.F),
      M₀.mass = N.mass ∧ (∀ τ, mapFiltration φ (hφ Unit) (x₀ τ) = x τ) ∧ ∀ g τ, a.smul g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ => (x q.1).step q.2
  have hφ := fun (ι : Type) [Fintype ι] => N.genApp 𝒰 (ι := ι)
  choose x₀ hx₀ using fun τ => coneEqY (N.genInProof_3 𝒰) (hφ Unit) (y := x τ) fun α =>
    (N.rangeIff_4 𝒰).2 (N.aMembership_11 𝒰 (.gen ⟨(τ, α), rfl⟩))
  have gen : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).genClosure (Set.range fun q : T × ℝ => (x₀ q.1).step q.2) ι = Set.univ := fun ι _ => genEqUniv <| by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, ⟨q, rfl⟩, by rw [← coneEqApp _ (hφ Unit), hx₀]⟩
  have inv₀ : MatrixCondition_17 x₀ σ := fun g ι κ _ _ t a α => by
    rw [← hφ, ← hφ, appMatrix_2 _ (hφ Unit), appMatrix_2 _ (hφ Unit)]
    simpa only [hx₀] using inv g t a α
  have zero : ∀ g, x₀ (σ g o) = 0 := fun g =>
    (isometryCone _ (hφ Unit)).injective (by rw [hx₀, ho, FiniteMassSubmoduleSystem.coneEqZero])
  choose ψ hψ hlg using appEqStep_2 inv₀ (by simpa only [one] using zero 1) zero gen
  refine ⟨N.gen 𝒰, N.genInProof_3 𝒰, hφ, ⟨⟨ψ, fun ι _ S => ?_, fun g h ι _ S => ?_⟩, hlg⟩, x₀, rfl, hx₀,
    fun g τ => L2Filtration.ext (funext (hψ g τ))⟩
  · refine appSub_3 (ψ 1) (ψ := .idImpl _) (gen ι) (hlg 1 ι) (fun _ => rfl) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [hψ, one, SubmoduleSystem.Hom.appEqA]
  · refine appSub_3 (ψ (g * h)) (ψ := (ψ g).comp (ψ h)) (gen ι) (hlg _ ι)
      (fun A => by rw [SubmoduleSystem.Hom.appIdentity_10, hlg, hlg]) ?_ S
    rintro _ ⟨q, rfl⟩
    rw [SubmoduleSystem.Hom.appIdentity_10, hψ, hψ, hψ, mul]
end Action

variable {p : ℕ} [Fact p.Prime]
abbrev Tag (p : ℕ) [Fact p.Prime] : Type := FpSpace p ⊕ {φ : FpDual p // IsNonzeroFinitelySupported p φ}

theorem toLinearMapInProof (g : eventuallyFixingGL p) {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) : IsNonzeroFinitelySupported p (φ ∘ₗ g.1.symm.toLinearMap) := by
  refine ⟨fun e => h.1 (LinearMap.ext fun d => ?_), (h.2.and g.2).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun e (g.1 d)
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, g.1.symm_apply_eq.2 hn.2.symm, hn.1]
theorem iffNeEqSmulEqZero {c : ZMod p} (hc : c ≠ 0) {φ : FpDual p} : IsNonzeroFinitelySupported p (c • φ) ↔ IsNonzeroFinitelySupported p φ := by
  simp only [IsNonzeroFinitelySupported, ne_eq, smul_eq_zero, hc, false_or, LinearMap.smul_apply]
theorem eventuallyGtAtTopMono (i : ℕ) : IsNonzeroFinitelySupported p (coordFunctional p i) := by
  refine ⟨fun h => ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩
  · simpa [coordFunctional, e] using LinearMap.congr_fun h (e p i)
  · simp [coordFunctional, e, hn.ne]
theorem addIdentityZMod : IsNonzeroFinitelySupported p (coordFunctional p 0 + coordFunctional p 1) := by
  refine ⟨fun h => ?_, ((eventuallyGtAtTopMono (p := p) 0).2.and (eventuallyGtAtTopMono (p := p) 1).2).mono fun n hn => ?_⟩
  · simpa [coordFunctional, e] using LinearMap.congr_fun h (e p 0)
  · rw [LinearMap.add_apply, hn.1, hn.2, add_zero]

def Tag.move (g : eventuallyFixingGL p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, toLinearMapInProof g φ.2⟩

structure SubfieldMatrixConditionElimTagData {N : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (F : FpSpace p → N.F) (H : FpDual p → N.F) : Prop where
  valueEqZero_25 : F 0 = 0
  inv : MatrixCondition_17 (Sum.elim F fun φ => H φ.1) Tag.move
  smulEq : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  smulTopEq : ∀ (c : ZMod p) φ, c ≠ 0 → IsNonzeroFinitelySupported p φ → H (c • φ) = H φ
  mean : (F (e p 0)).firstMoment = 0
  topInProof : L2Filtration.IsOpposite (F (e p 0)) (H (coordFunctional p 0))
  hMatrixEqZero : conePairing (F (e p 0)) (F (e p 1)) = 0
  hMatrixEqZero_3 : conePairing (F (e p 0)) (H (coordFunctional p 1)) = 0
  hMatrixEqZero_2 : conePairing (H (coordFunctional p 0)) (H (coordFunctional p 1)) = 0
  addIdentity_9 : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  hFinsuppLapplyIdentity : H (coordFunctional p 0 + coordFunctional p 1) ⊞₂ H (coordFunctional p 1) = H (coordFunctional p 0) ⊞₂ H (coordFunctional p 1)

open Classical in
theorem SubfieldMatrixConditionElimTagData.measurableSetEqIoc {N : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (hN : N.mass = 1) {F : FpSpace p → N.F} {H : FpDual p → N.F}
    (h : SubfieldMatrixConditionElimTagData F H) : ∃ Z : WeightedProjectiveModel p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, IsNonzeroFinitelySupported p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, ι, hι, a, x₀, mass, hx, move⟩ := existsSub_5 (σ := Tag.move) (by rintro (d | φ) <;> rfl)
    (by rintro g g' (d | φ) <;> rfl) h.inv (o := .inl 0) fun g => by simpa [Tag.move] using h.valueEqZero_25
  let H₀ : FpDual p → M₀.F := fun φ => if hφ : IsNonzeroFinitelySupported p φ then x₀ (.inr ⟨φ, hφ⟩) else 0
  have hInrIdentity_62 : ∀ {φ} (hφ : IsNonzeroFinitelySupported p φ), H₀ φ = x₀ (.inr ⟨φ, hφ⟩) := fun hφ => dite_eq_left hφ
  have hF : ∀ d, mapFiltration ι (hι Unit) (x₀ (.inl d)) = F d := fun d => hx _
  have hH : ∀ {φ}, IsNonzeroFinitelySupported p φ → mapFiltration ι (hι Unit) (H₀ φ) = H φ := fun hφ => by rw [hInrIdentity_62 hφ, hx]; rfl
  have inj := (isometryCone ι (hι Unit)).injective
  have e₀ := eventuallyGtAtTopMono (p := p) 0
  have e₁ := eventuallyGtAtTopMono (p := p) 1
  let X : PointHyperplaneModel a :=
    { F := fun d => x₀ (.inl d)
      H := H₀
      smul_F := fun g d _ => move g _
      smul_H := fun g φ hφ => by rw [hInrIdentity_62 hφ, hInrIdentity_62 (toLinearMapInProof g hφ), move]; rfl
      F_smul := fun c d hc => inj (by rw [hF, hF, h.smulEq c d hc])
      H_smul := fun c φ hc => by
        by_cases hφ : IsNonzeroFinitelySupported p φ
        · exact inj (by rw [hH hφ, hH ((iffNeEqSmulEqZero hc).2 hφ), h.smulTopEq c φ hc hφ])
        · simp only [H₀, iffNeEqSmulEqZero hc, hφ, dite_false]
      mean := by rw [← FiniteMassSubmoduleSystem.coneIdentity_5 ι (hι Unit), hF, h.mean]
      antipodal := by rw [← coneIff ι (hι Unit), hF, hH e₀]; exact h.topInProof
      conePairing_F_F_eq_zero := by rw [← FiniteMassSubmoduleSystem.matrixIdentity_20 ι (hι Unit), hF, hF, h.hMatrixEqZero]
      conePairing_F_H_eq_zero := by rw [← FiniteMassSubmoduleSystem.matrixIdentity_20 ι (hι Unit), hF, hH e₁, h.hMatrixEqZero_3]
      conePairing_H_H_eq_zero := by rw [← FiniteMassSubmoduleSystem.matrixIdentity_20 ι (hι Unit), hH e₀, hH e₁, h.hMatrixEqZero_2]
      box_F_add_self_left := inj (by simp only [FiniteMassSubmoduleSystem.coneIdentity, hF, h.addIdentity_9])
      box_H_add_self_left := inj (by simp only [FiniteMassSubmoduleSystem.coneIdentity, hH e₀, hH e₁, hH addIdentityZMod, h.hFinsuppLapplyIdentity]) }
  obtain ⟨B⟩ := ArithmeticProofFramework.ResidueGeometry.measurableSetEqIoc (mass.trans hN) X
  let Z : WeightedProjectiveModel p N := ⟨M₀, mass.trans hN, a, X, B, ι, hι⟩
  exact ⟨Z, fun d hd => (Z.allIdentity hd).trans (hF d), fun φ hφ => (Z.rangeIdentity_17 hφ).trans (hH hφ)⟩

end ArithmeticProofFramework.ResidueGeometry.SupportedEqSpanSingleSupportSingleTheory
