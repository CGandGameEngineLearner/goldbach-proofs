module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.FromRowsFromCols
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubCarrier
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace InfAssocFromRowsTheory
open SubmoduleSystem SubmoduleSystem.Sub Matrix ClosedSubmoduleSystem

variable {M : FiniteMassSubmoduleSystem.{0} ℚ} {T : ClosedSubmoduleSystem} {A : Type} {U : A → M.Sub Unit} {V : A → T.Sub Unit}
  {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable (pure : ∀ a, T.IsPure (V a))
include pure

theorem submoduleSystemMembership {ρ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (a : κ → A) :
    (isUnitGtElim v fun i => V (a i)) ∈ T.C ρ ∧ (isUnitGtElim v fun i => V (a i)) ≤ T.o.pow ρ :=
  ⟨submoduleSystemMembership_2 v fun _ => (pure _).1, supLeLe v fun _ => (pure _).2.1.trans (SubmoduleSystem.Sub.nIdentity _).le⟩

omit pure in
theorem evalEqAeval_4 (d : PosSubmoduleEquivTendstoLocallyData A ι) : d.eval V = ((isUnitGtElim d.v fun i => V (d.a i)) ⊓ comap d.k ⊥).map d.p := by
  rw [PosSubmoduleEquivTendstoLocallyData.eval, tIdentity_6, tIdentity_6, tIdentity_6]

theorem evalBoundInProof_2 (d : PosSubmoduleEquivTendstoLocallyData A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  have h := submoduleSystemMembership pure d.v d.a
  rw [evalEqAeval_4]
  exact ⟨T.map_mem_C _ _ (T.inf_comap_mem_C _ _ h.1 _ (T.bot_mem' _)), monoIdentityLe _ (inf_le_left.trans h.2)⟩

theorem inrBoundIdentity_13 (d : PosSubmoduleEquivTendstoLocallyData A ι) : T.localRank (T.inrBound (d.eval V)) =
    T.localRank (T.inrBound (isUnitGtElim (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.localRank (T.inrBound (isUnitGtElim (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hX, ho⟩ := submoduleSystemMembership pure d.v d.a
  have h₁ := inrBoundIdentity_2 d.k hX ho
  have h₂ := inrBoundIdentity_2 (fromRows d.k d.p) hX ho
  have h₃ := inrBoundIdentity_2 d.p (T.inf_comap_mem_C d.k _ hX _ (T.bot_mem' _)) (inf_le_left.trans ho)
  rw [inf_assoc, ← subIdentity_33] at h₃
  rw [← algebraMapMemSubmodule_3, ← algebraMapMemSubmodule_3, evalEqAeval_4]
  linarith

def evalEvalBound (d : PosSubmoduleEquivTendstoLocallyData A ι) : SubCarrier T ι := subCarrier_2 (d.eval V) (evalBoundInProof_2 pure d).1 (evalBoundInProof_2 pure d).2

theorem pureIdentity_2 (a : A) : (evalEvalBound pure (PosSubmoduleEquivTendstoLocallyData.gen a)).1 = V a := by
  change T.inrBound _ = _
  rw [PosSubmoduleEquivTendstoLocallyData.genIdentity_9, inrBoundEqS (pure a)]

theorem pureIdentity (d d' : PosSubmoduleEquivTendstoLocallyData A ι) : evalEvalBound pure (d.degreeOfLeN d') = evalEvalBound pure d ⊓ evalEvalBound pure d' := by
  refine Subtype.ext ?_
  change T.inrBound _ = T.inrBound _ ⊓ T.inrBound _
  rw [PosSubmoduleEquivTendstoLocallyData.evalIdentity_20, inrBoundIdentity_4 (evalBoundInProof_2 pure d).1 (evalBoundInProof_2 pure d).2 (evalBoundInProof_2 pure d').1 (evalBoundInProof_2 pure d').2]

theorem pureIdentity_3 (t : Matrix κ ι ℤ) (d : PosSubmoduleEquivTendstoLocallyData A ι) : evalEvalBound pure (d.map t) = subCarrier t (evalEvalBound pure d) := by
  refine Subtype.ext ?_
  change T.inrBound _ = T.inrBound (Sub.map t (T.inrBound _))
  rw [PosSubmoduleEquivTendstoLocallyData.evalIdentity_17, tIdentity_6, inrBoundIdentity_5 t (evalBoundInProof_2 pure d).1 (evalBoundInProof_2 pure d).2]
end

theorem subBound_4 (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    RealValuedLattice.rankDistance (S.map t : M.Sub κ) (S'.map t) ≤ RealValuedLattice.rankDistance S S' :=
  (le_add_of_nonneg_right (RealValuedLattice.valueNonneg_8 _ _)).trans (FiniteMassSubmoduleSystem.subBound_17 t S S')

theorem subIdentity_26 (gen : ∀ (ι : Type) [Fintype ι], M.genClosure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.IsPure (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.localRank (T.inrBound (isUnitGtElim v fun i => V (a i))) = FiniteMassSubmoduleSystem.rank (columnSpan v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → SubCarrier T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.localRank (f ι S).1 = FiniteMassSubmoduleSystem.rank S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (intMatrixCast ℚ t)) = subCarrier t (f ι S) := by
  let P : ∀ (ι : Type) [Fintype ι], M.Sub ι → SubCarrier T ι → Prop := fun ι _ S X =>
    ∃ d : PosSubmoduleEquivTendstoLocallyData A ι, d.eval U = S ∧ evalEvalBound pure d = X
  have val_eq : ∀ (ι : Type) [Fintype ι] {S X}, P ι S X → val X = val S := by
    rintro ι _ _ _ ⟨d, rfl, rfl⟩
    change T.localRank (T.inrBound (d.eval V)) = FiniteMassSubmoduleSystem.rank (M := M) (d.eval U)
    rw [inrBoundIdentity_13 pure, PosSubmoduleEquivTendstoLocallyData.existsMatrixSub, rk, rk, submoduleSystemIdentity_5, submoduleSystemIdentity_5]
  have inf : ∀ (ι : Type) [Fintype ι] {S X S' X'}, P ι S X → P ι S' X' → P ι (S ⊓ S') (X ⊓ X') := by
    rintro ι _ _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
    exact ⟨d.degreeOfLeN d', PosSubmoduleEquivTendstoLocallyData.evalIdentity_20 U d d', pureIdentity pure d d'⟩
  have dense : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), S ∈ RealValuedLattice.isAlgClosedIsLocalRing {B | ∃ X, P ι B X} := fun ι _ S ε hε => by
    obtain ⟨B, hB, isOpenMemTarget⟩ := (Set.eq_univ_iff_forall.1 (gen ι) S) ε hε
    obtain ⟨d, rfl⟩ := PosSubmoduleEquivTendstoLocallyData.evalEqX top hB
    exact ⟨_, ⟨_, d, rfl, rfl⟩, isOpenMemTarget⟩
  choose f ext toPIdentitySubringEq valEqInf using fun (ι : Type) [Fintype ι] => RealValuedLattice.appEqRel (val_eq ι) (inf ι) (dense ι)
  have evalBoundInProof : ∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), RealValuedLattice.rankDistance (f ι S) (f ι S') ≤ RealValuedLattice.rankDistance S S' := fun ι _ =>
    RealValuedLattice.subBound_4 (Monotone.of_map_inf (valEqInf ι)) (toPIdentitySubringEq ι)
  refine ⟨f, fun a => ?_, toPIdentitySubringEq, valEqInf, fun ι κ _ _ t => ?_⟩
  · rw [ext Unit _ _ ⟨PosSubmoduleEquivTendstoLocallyData.gen a, PosSubmoduleEquivTendstoLocallyData.genIdentity_9 U a, rfl⟩, pureIdentity_2]
  · refine RealValuedLattice.leAntisymmLeOfForallPosLeAddEq (dense ι) (fun _ _ => (evalBoundInProof κ _ _).trans (subBound_4 ..))
      (fun _ _ => (subCarrierBound ..).trans (evalBoundInProof ι _ _)) ?_
    rintro _ ⟨_, d, rfl, rfl⟩
    rw [ext ι _ _ ⟨d, rfl, rfl⟩, ext κ _ _ ⟨d.map t, PosSubmoduleEquivTendstoLocallyData.evalIdentity_17 U t d, rfl⟩, pureIdentity_3]

end InfAssocFromRowsTheory
end ArithmeticProofFramework
