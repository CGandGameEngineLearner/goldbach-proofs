module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.GenClosure
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.FiniteMassSubmoduleSystem
open RadialMetricAction
universe u
variable {R : Type} [CommRing R]

section Isometric
variable {M N : FiniteMassSubmoduleSystem.{u} R} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) {ι : Type} [Fintype ι]

theorem appSub (h : ∀ A : M.Sub ι, rank (M := N) (φ.app ι A) = rank A) (A B : M.Sub ι) :
    RealValuedLattice.rankDistance (L := N.Sub ι) (φ.app ι A) (φ.app ι B) = RealValuedLattice.rankDistance A B := by
  change rank (M := N) (φ.app ι A ⊔ φ.app ι B) - rank (M := N) (φ.app ι A ⊓ φ.app ι B) = rank (A ⊔ B) - rank (A ⊓ B)
  rw [← φ.appIdentity_3, ← φ.appIdentity, h, h]

theorem appInjective (h : ∀ A : M.Sub ι, rank (M := N) (φ.app ι A) = rank A) : Function.Injective (φ.app ι) :=
  fun A B e => RealValuedLattice.aEqB_5 (L := M.Sub ι) (by rw [← appSub φ h, e, RealValuedLattice.valueEqZero_30])

theorem appIdentity_14 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    φ.app ι (⨆ i, A i : M.Sub ι) = (⨆ i, φ.app ι (A i) : N.Sub ι) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.appEqSup _ A

theorem appSub_3 {ψ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem} {𝒰 : Set (M.Sub Unit)} (hgen : M.genClosure 𝒰 ι = Set.univ)
    (hφ : ∀ A : M.Sub ι, rank (M := N) (φ.app ι A) = rank A) (hψ : ∀ A : M.Sub ι, rank (M := N) (ψ.app ι A) = rank A)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U) (A : M.Sub ι) : φ.app ι A = ψ.app ι A := by
  refine RealValuedLattice.aEqB_5 (L := N.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (RealValuedLattice.valueNonneg_8 _ _))
  obtain ⟨B, hB, d⟩ := hgen.ge (Set.mem_univ A) (ε / 2) (half_pos hε)
  have triImpl := RealValuedLattice.relBound_4 (L := N.Sub ι) (φ.app ι A) (φ.app ι B) (ψ.app ι A)
  rw [appSub φ hφ, φ.appIdentity_15 h hB, appSub ψ hψ, RealValuedLattice.supCommInfCommEq B] at triImpl
  linarith

variable (h : ∀ A : M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A)
theorem matrixIdentity_20 (x y : M.F) : conePairing (mapFiltration φ h x) (mapFiltration φ h y) = conePairing x y := matrixIdentity_120 (isometryCone φ h) (coneEqZero φ h) x y
theorem coneIdentity_5 (x : M.F) : (mapFiltration φ h x).firstMoment = x.firstMoment := L2Filtration.measurableSndEq _ _ _ x
theorem coneIff {x y : M.F} : L2Filtration.IsOpposite (mapFiltration φ h x) (mapFiltration φ h y) ↔ L2Filtration.IsOpposite x y := by
  rw [L2Filtration.IsOpposite, L2Filtration.IsOpposite, ← coneIdentity, ← coneEqZero φ h, (isometryCone φ h).injective.eq_iff]
theorem coneInProof_4 {n n' x : M.F} (o : L2Filtration.IsOpposite n n') (k : L2Filtration.PairingsCancelOnSteps n n' x) :
    L2Filtration.PairingsCancelOnSteps (mapFiltration φ h n) (mapFiltration φ h n') (mapFiltration φ h x) := by
  rw [((coneIff φ h).2 o).sEqStep, matrixIdentity_20, matrixIdentity_20]
  exact (o.sEqStep x).1 k

theorem coneEqY {y : N.F} (hy : ∀ a, y.step a ∈ Set.range (φ.app Unit)) : ∃ x : M.F, mapFiltration φ h x = y := by
  choose s hs using hy
  have inj := appInjective φ h
  have mono : Monotone (φ.app Unit) := fun _ _ => φ.mono
  have anti : Antitone s := fun a b hab => by
    rw [← inf_eq_left]
    refine inj ?_
    rw [φ.appIdentity, hs, hs]
    exact inf_eq_left.2 (y.anti hab)
  have evalBoundInProof : ∀ A B : M.Sub Unit, B ≤ A →
      val (L := N.Sub Unit) (φ.app Unit A) - val (L := N.Sub Unit) (φ.app Unit B) ≤ 1 * (val A - val B) :=
    fun A B _ => by simp only [subCardEq, h, one_mul, le_refl]
  have hStepIdentity_7 : ∀ a, val (s a) = val (y.step a) := fun a => by rw [← hs, subCardEq, subCardEq, h]
  have matrixEqRange : ArithmeticProofFramework.totalRank (M.Sub Unit) = ArithmeticProofFramework.totalRank (N.Sub Unit) := by
    rw [ArithmeticProofFramework.totalRank, ArithmeticProofFramework.totalRank, subCardEq, subCardEq, ← h, φ.appEqTop]
  refine ⟨⟨s, anti, fun a => inj ?_, inj ?_, inj ?_, ?_, ?_⟩, L2Filtration.ext (funext hs)⟩
  · have : Nonempty (Set.Iio a) := ⟨⟨a - 1, by simp⟩⟩
    have dir : Directed (· ≥ ·) fun b : Set.Iio a => s b := (anti.comp_monotone (Subtype.mono_coe _)).directed_ge
    rw [hs, y.left, iInf_subtype', iInf_subtype', CompleteRankLattice.directedSemilatticeSupEq (L' := N.Sub Unit) mono evalBoundInProof dir]
    simp only [hs]
  · rw [CompleteRankLattice.monotoneDirectedEq (L' := N.Sub Unit) mono evalBoundInProof anti.directed_le, φ.appEqTop]
    simp only [hs]
    exact y.top
  · rw [CompleteRankLattice.directedSemilatticeSupEq (L' := N.Sub Unit) mono evalBoundInProof anti.directed_ge, φ.appEqBot]
    simp only [hs]
    exact y.bot
  · simpa only [hStepIdentity_7] using y.integrableOn_Ioi_mul_val
  · simpa only [hStepIdentity_7, matrixEqRange] using y.integrableOn_Iio_mul_sub_val
end Isometric

section Gen
variable (M : FiniteMassSubmoduleSystem.{u} R) (𝒰 : Set (M.Sub Unit)) {ι : Type} [hι : Fintype ι]
theorem genApp (A : (M.gen 𝒰).Sub ι) : rank (M := M) ((M.genInProof_3 𝒰).app ι A) = rank A := rfl
theorem rangeIff_4 {A : M.Sub ι} : A ∈ Set.range ((M.genInProof_3 𝒰).app ι) ↔ A ∈ M.genClosure 𝒰 ι := by
  constructor
  · rintro ⟨B, rfl⟩
    exact B.2.2
  · intro h
    exact ⟨⟨A.1, A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩, rfl⟩
theorem aMembership_11 {A : M.Sub ι} (h : SubmoduleSystem.GeneratedBy 𝒰 ι A) : A ∈ M.genClosure 𝒰 ι :=
  fun _ hε => ⟨A, h, by rwa [RealValuedLattice.valueEqZero_30]⟩

variable {M 𝒰}
theorem submoduleSystemEqB {N : FiniteMassSubmoduleSystem.{u} R} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : SubmoduleSystem.GeneratedBy 𝒰 ι B) :
    ∃ A, SubmoduleSystem.GeneratedBy 𝒱 ι A ∧ φ.app ι A = B := by
  induction hB with
  | gen hU => obtain ⟨V, hV, e⟩ := h _ hU; exact ⟨V, .gen hV, e⟩
  | bot => exact ⟨⊥, .bot _, φ.appEqBot⟩
  | inf _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.inf b, φ.appIdentity A B⟩
  | sup _ _ a b => obtain ⟨A, a, rfl⟩ := a; obtain ⟨B, b, rfl⟩ := b; exact ⟨_, a.sup b, φ.appIdentity_3 A B⟩
  | map t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.map t, φ.app_map t A⟩
  | comap t _ a => obtain ⟨A, a, rfl⟩ := a; exact ⟨_, a.comap t, φ.app_comap t A⟩

theorem genEqUniv {𝒱 : Set ((M.gen 𝒰).Sub Unit)} (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, (M.genInProof_3 𝒰).app Unit V = U) :
    (M.gen 𝒰).genClosure 𝒱 ι = Set.univ := Set.eq_univ_of_forall fun A ε hε => by
  obtain ⟨B, hB, d⟩ := (M.rangeIff_4 𝒰).1 ⟨A, rfl⟩ ε hε
  obtain ⟨B', hB', rfl⟩ := submoduleSystemEqB (M.genInProof_3 𝒰) h hB
  exact ⟨B', hB', by rwa [appSub _ (M.genApp 𝒰)] at d⟩
end Gen

end ArithmeticProofFramework.FiniteMassSubmoduleSystem
