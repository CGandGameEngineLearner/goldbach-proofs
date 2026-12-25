module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StepIciData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.BinaryForms
variable {K : Type} [Field K] {M N P : FiniteMassSubmoduleSystem.{0} K}

theorem uIdentity (A : M.Sub Unit) : (piSubspace fun _ : Unit => A) = A :=
  SubmoduleSystem.Sub.ext fun x => (iffEquivIdentity _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem arithmeticActionEqCompLeft {W W' : Type} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι K) :
    arithmeticAction W' t ∘ₗ f.compLeft ι = f.compLeft κ ∘ₗ arithmeticAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arithmeticActionEqSum, map_sum]

def AppSubMatrixAppData.appMem (f : M.W →ₗ[K] N.W)
    (mem : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), A.1.map (f.compLeft ι) ∈ N.D ι)
    (rel : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), B ≤ A → N.rel ⟨_, mem ι A⟩ ⟨_, mem ι B⟩ ≤ M.rel A B) :
    AppSubMatrixAppData M N where
  app ι _ := ⟨fun A => ⟨_, mem ι A⟩, fun _ _ h => Submodule.map_mono h⟩
  appIdentity_3 A B := Subtype.ext (Submodule.map_sup _ _ _)
  kroneckerMapApplyOneApplyEq t A := Subtype.ext <| by
    change (A.1.map _).map _ = (A.1.map _).map _
    rw [← Submodule.map_comp, ← Submodule.map_comp, arithmeticActionEqCompLeft]
  evalBoundInProof {ι} _ A B h := by
    rw [← FiniteMassSubmoduleSystem.relEqSub h, ← FiniteMassSubmoduleSystem.relEqSub (M := N) (Submodule.map_mono h)]
    exact ENNReal.toReal_mono (FiniteMassSubmoduleSystem.relDistinct _ _) (rel ι A B h)
  appEqBot ι _ := Subtype.ext (Submodule.map_bot _)

section Matrix2g
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

omit [Fintype κ] in
theorem submoduleSystemIff_4 {A B : M.Sub κ} {ι : Type} {S T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    SubmoduleSystem.submoduleInProof_129 A B S ≤ SubmoduleSystem.submoduleInProof_129 A B T ↔ S ≤ T := by
  refine ⟨fun h q hq => ?_, fun h x ⟨hx, hS⟩ => ⟨hx, h hS⟩⟩
  choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
  obtain rfl : q = fun i => Submodule.Quotient.mk (y i) := funext fun i => (hy i).symm
  exact (h (show (fun p : ι × κ => (y p.1).1 p.2) ∈ SubmoduleSystem.submoduleInProof_129 A B S from ⟨fun i => (y i).2, hq⟩)).2

theorem iffSubmoduleSystemSubmodule {A B : M.Sub κ} (h : B ≤ A) {ι : Type} {x : ι × κ → M.W} :
    x ∈ SubmoduleSystem.submoduleInProof_129 A B (⊥ : Submodule K (ι → _)) ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 := by
  constructor
  · rintro ⟨hx, h0⟩ i
    exact (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun (show _ = 0 from h0) i)
  · exact fun hx => ⟨fun i => h (hx i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (hx i)⟩

open Classical in
def matrixInProof_108 (ι : Type) (t : Matrix κ' κ K) : Matrix (ι × κ') (ι × κ) K :=
  fun p q => if q.1 = p.1 then t p.2 q.2 else 0
omit [Fintype κ'] in
theorem arithmeticActionIdentity_121 {ι : Type} [Fintype ι] (t : Matrix κ' κ K) (x : ι × κ → M.W) (i : ι) :
    (fun k => arithmeticAction M.W (matrixInProof_108 ι t) x (i, k)) = arithmeticAction M.W t fun k => x (i, k) := by
  funext k
  rw [arithmeticActionEqSum, Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => by simp [matrixInProof_108, hj]) (by simp)]
  simp [arithmeticActionEqSum, matrixInProof_108]

theorem submoduleSystemIff_3 {A B : M.Sub κ} {P Q : M.Sub κ'} (hBA : B ≤ A) (hQP : Q ≤ P) (t : Matrix κ' κ K)
    (hA : A.map t ≤ P) (hB : B.map t ≤ Q) :
    ∃ ρ : AppSubMatrixAppData (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA (FiniteMassSubmoduleSystem.relDistinct _ _)) (M.toCompleteMeasuredSubmoduleSystem.sNeMass P Q hQP (FiniteMassSubmoduleSystem.relDistinct _ _)),
      ∀ (T) (x : Unit × κ' → M.W), x ∈ SubmoduleSystem.submoduleInProof_129 P Q (ρ.app Unit T).1 ↔
        ∃ y ∈ SubmoduleSystem.submoduleInProof_129 A B T.1, ((fun k => x ((), k)) - arithmeticAction M.W t fun k => y ((), k)) ∈ Q.1 := by
  let g : A.1 →ₗ[K] P.1 := ((arithmeticAction M.W t).domRestrict A.1).codRestrict P.1 fun a => hA ⟨a.1, a.2, rfl⟩
  let f : (A.1 ⧸ B.1.comap A.1.subtype) →ₗ[K] (P.1 ⧸ Q.1.comap P.1.subtype) :=
    Submodule.mapQ _ _ g fun a ha => hB ⟨a.1, ha, rfl⟩
  have key : ∀ (ι : Type) [Fintype ι] (T : Submodule K (ι → A.1 ⧸ B.1.comap A.1.subtype)),
      SubmoduleSystem.submoduleInProof_129 P Q (T.map (f.compLeft ι)) = (SubmoduleSystem.submoduleInProof_129 A B T).map (arithmeticAction M.W (matrixInProof_108 ι t)) ⊔ SubmoduleSystem.submoduleInProof_129 P Q ⊥ := by
    intro ι _ T
    refine le_antisymm ?_ (sup_le ?_ (submoduleSystemIff_4.2 bot_le))
    · rintro x ⟨hx, q, hq, e⟩
      choose y hy using fun i => Submodule.Quotient.mk_surjective _ (q i)
      obtain rfl : q = fun i => Submodule.Quotient.mk (y i) := funext fun i => (hy i).symm
      refine Submodule.mem_sup.2 ⟨_, ⟨fun p => (y p.1).1 p.2, ⟨fun i => (y i).2, hq⟩, rfl⟩,
        x - arithmeticAction M.W (matrixInProof_108 ι t) fun p => (y p.1).1 p.2, (iffSubmoduleSystemSubmodule hQP).2 fun i => ?_, add_sub_cancel _ _⟩
      have := (Submodule.Quotient.eq _).1 (show Submodule.Quotient.mk _ = Submodule.Quotient.mk (g (y i)) from
        (congrFun e i).symm)
      have e' := arithmeticActionIdentity_121 t (fun p => (y p.1).1 p.2) i
      change ((fun k => x (i, k)) - fun k => arithmeticAction M.W (matrixInProof_108 ι t) (fun p => (y p.1).1 p.2) (i, k)) ∈ Q.1
      rw [e']
      exact this
    · rintro _ ⟨y, ⟨hy, hT⟩, rfl⟩
      refine ⟨fun i => arithmeticActionIdentity_121 t y i ▸ hA ⟨_, hy i, rfl⟩, _, hT, funext fun i => ?_⟩
      exact congrArg Submodule.Quotient.mk (Subtype.ext (arithmeticActionIdentity_121 t y i).symm)
  have mem : ∀ (ι : Type) [Fintype ι] (T : (M.toCompleteMeasuredSubmoduleSystem.sNeMass A B hBA (FiniteMassSubmoduleSystem.relDistinct _ _)).Sub ι),
      T.1.map (f.compLeft ι) ∈ (M.toCompleteMeasuredSubmoduleSystem.sNeMass P Q hQP (FiniteMassSubmoduleSystem.relDistinct _ _)).D ι := fun ι _ T => by
    have := M.sup_mem (M.map_mem (matrixInProof_108 ι t) T.2) ((SubmoduleSystem.sNeMass P Q hQP).bot_mem ι)
    exact (congrArg (· ∈ M.D (ι × κ')) (key ι T.1)).mpr this
  refine ⟨AppSubMatrixAppData.appMem f mem fun ι _ T T' _ => ?_, fun T x => ?_⟩
  · let O : M.Sub (ι × κ') := ⟨SubmoduleSystem.submoduleInProof_129 P Q ⊥, (SubmoduleSystem.sNeMass P Q hQP).bot_mem ι⟩
    have := (M.relLeENNReal _ _ O).trans (M.relBound_5 (matrixInProof_108 ι t) ⟨SubmoduleSystem.submoduleInProof_129 A B T.1, T.2⟩ ⟨SubmoduleSystem.submoduleInProof_129 A B T'.1, T'.2⟩)
    refine le_of_eq_of_le ?_ this
    exact congrArg₂ M.rel (Subtype.ext (key ι T.1)) (Subtype.ext (key ι T'.1))
  · refine (iff_of_eq (congrArg (x ∈ ·) (key Unit T.1))).trans ⟨fun hx => ?_, fun ⟨y, hy, hx⟩ => ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
      refine ⟨y, hy, ?_⟩
      rw [← arithmeticActionIdentity_121]
      convert (iffSubmoduleSystemSubmodule hQP).1 hc () using 1
      funext k
      simp
    · refine Submodule.mem_sup.2 ⟨_, ⟨y, hy, rfl⟩, x - arithmeticAction M.W (matrixInProof_108 Unit t) y,
        (iffSubmoduleSystemSubmodule hQP).2 fun i => ?_, add_sub_cancel _ _⟩
      rw [← arithmeticActionIdentity_121] at hx
      exact hx
end Matrix2g

end ArithmeticProofFramework.BinaryForms
