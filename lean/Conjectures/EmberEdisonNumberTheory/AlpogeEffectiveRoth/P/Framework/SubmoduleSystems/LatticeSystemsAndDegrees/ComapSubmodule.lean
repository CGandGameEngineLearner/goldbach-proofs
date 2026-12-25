module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.OverValuationCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.DepCondition
open SubmoduleSystem SubmoduleSystem.Sub
universe u
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} (P : ℕ → M.Sub Unit) {ι κ : Type}

def cardEqLinearMap (q : ℕ) : Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)

abbrev SingleIdentityCondition : Type u := ∀ q, M.W ⧸ cardEqLinearMap P q

def transitionMapImpl (ι : Type) : (ℕ → ι → M.W) →ₗ[R] ι → SingleIdentityCondition P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem surjectiveTransitionMap : Function.Surjective (transitionMapImpl P ι) := fun x => by
  choose y hy using fun q k => Submodule.Quotient.mk_surjective (cardEqLinearMap P q) (x k q)
  exact ⟨y, funext fun k => funext fun q => hy q k⟩

def submoduleInProof_217 (A : ℕ → M.Sub ι) : Submodule R (ι → SingleIdentityCondition P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (transitionMapImpl P ι)

theorem transitionMapMemSubmodule {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) : transitionMapImpl P ι y ∈ submoduleInProof_217 P A :=
  ⟨y, fun q _ => h q, rfl⟩

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem arithmeticActionEqTransitionMap (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    arithmeticAction (SingleIdentityCondition P) t (transitionMapImpl P ι y) = transitionMapImpl P κ fun q => arithmeticAction M.W t (y q) := by
  funext k q
  simp only [arithmeticActionEqSum, Finset.sum_apply, Pi.smul_apply]
  exact (map_sum (cardEqLinearMap P q).mkQ (fun i => t k i • y q i) Finset.univ).symm

theorem transitionMapIffSub {y z : ℕ → ι → M.W} : transitionMapImpl P ι y = transitionMapImpl P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  simp only [funext_iff, aevalMemSubmodule_3]
  exact forall_comm.trans (forall₂_congr fun q k => Submodule.Quotient.eq _)

theorem transitionMapIff_2 {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    transitionMapImpl P ι y ∈ submoduleInProof_217 P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  constructor
  · rintro ⟨z, hz, e⟩ q
    exact addIff_3.2 ⟨z q, hz q trivial, _, (transitionMapIffSub P).1 e.symm q, add_sub_cancel _ _⟩
  · intro h
    choose a ha p hp e using fun q => addIff_3.1 (h q)
    refine ⟨a, fun q _ => ha q, ((transitionMapIffSub P).2 fun q => ?_).symm⟩
    rw [← e, add_sub_cancel_left]
    exact hp q

theorem submoduleIff_55 {A B : ℕ → M.Sub ι} : submoduleInProof_217 P A ≤ submoduleInProof_217 P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q y hy
    have hA : ∀ q', (Pi.single q y : ℕ → ι → M.W) q' ∈ (A q').1 := fun q' => by
      by_cases e : q' = q
      · rwa [e, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne e]
        exact (A q').1.zero_mem
    simpa only [Pi.single_eq_same] using (transitionMapIff_2 P).1 (h (transitionMapMemSubmodule P hA)) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (transitionMapIff_2 P).2 fun q => h q (hy q trivial)

theorem submoduleIdentity_158 (A : ℕ → M.Sub ι) : submoduleInProof_217 P (fun q => A q ⊔ (P q).pow ι) = submoduleInProof_217 P A :=
  le_antisymm ((submoduleIff_55 P).2 fun _ => le_rfl) ((submoduleIff_55 P).2 fun _ => le_sup_left.trans le_sup_left)

theorem submoduleEqBot : submoduleInProof_217 P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by
  refine bot_unique ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [show y = 0 from funext fun q => Sub.subIff_3.1 (hy q trivial), map_zero]
  exact Submodule.zero_mem _

theorem submoduleIdentity_72 (A B : ℕ → M.Sub ι) : submoduleInProof_217 P (fun q => A q ⊔ B q) = submoduleInProof_217 P A ⊔ submoduleInProof_217 P B := by
  refine le_antisymm ?_ (sup_le ((submoduleIff_55 P).2 fun _ => le_sup_left.trans le_sup_left)
    ((submoduleIff_55 P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => addIff_3.1 (hy q trivial)
  rw [show y = a + b from funext fun q => (e q).symm, map_add]
  exact Submodule.add_mem_sup (transitionMapMemSubmodule P ha) (transitionMapMemSubmodule P hb)

theorem submoduleIdentity_63 (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    submoduleInProof_217 P (fun q => (A q).map t) = (submoduleInProof_217 P A).map (arithmeticAction (SingleIdentityCondition P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose a ha e using fun q => specIffTop.1 (hy q trivial)
    exact ⟨_, transitionMapMemSubmodule P ha, by rw [arithmeticActionEqTransitionMap, funext e]⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [arithmeticActionEqTransitionMap]
    exact transitionMapMemSubmodule P fun q => ⟨_, hy q trivial, rfl⟩

structure SubAntiAntitoneTowData (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem SubAntiAntitoneTowData.limIdentity_3 (hA : SubAntiAntitoneTowData P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)

theorem SubAntiAntitoneTowData.degreeOfLeN (hA : SubAntiAntitoneTowData P A) (hB : SubAntiAntitoneTowData P B) : SubAntiAntitoneTowData P fun q => A q ⊓ B q :=
  ⟨hA.anti.inf hB.anti, fun q => le_inf (hA.ge q) (hB.ge q)⟩

theorem SubAntiAntitoneTowData.comapSubmodule (t : Matrix κ ι R) (hC : SubAntiAntitoneTowData P C) : SubAntiAntitoneTowData P fun q => (C q).comap t :=
  ⟨fun _ _ h => monotoneSetoid t (hC.anti h), fun q => comapSubmoduleIff.1 ((arithmeticActionSumMemLe t _).trans (hC.ge q))⟩

theorem supLeSupSpanBoundGt (hP : Antitone P) (hA : Antitone A) : SubAntiAntitoneTowData P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (spanBound_2 (hP h)), fun _ => le_sup_right⟩

theorem submoduleIdentity_62 (hA : SubAntiAntitoneTowData P A) (hB : SubAntiAntitoneTowData P B) :
    submoduleInProof_217 P (fun q => A q ⊓ B q) = submoduleInProof_217 P A ⊓ submoduleInProof_217 P B := by
  ext x
  obtain ⟨y, rfl⟩ := surjectiveTransitionMap P x
  simp only [Submodule.mem_inf, transitionMapIff_2, (hA.degreeOfLeN hB).limIdentity_3, hA.limIdentity_3, hB.limIdentity_3, iffIff, forall_and]

theorem submoduleIdentity_56 (t : Matrix κ ι R) (hC : SubAntiAntitoneTowData P C) :
    submoduleInProof_217 P (fun q => (C q).comap t) = (submoduleInProof_217 P C).comap (arithmeticAction (SingleIdentityCondition P) t) := by
  ext x
  obtain ⟨y, rfl⟩ := surjectiveTransitionMap P x
  simp only [Submodule.mem_comap, arithmeticActionEqTransitionMap, transitionMapIff_2, (hC.comapSubmodule t).limIdentity_3, hC.limIdentity_3, submoduleSystemIffArithmeticAction]

variable (P) in
def submoduleInProof_43 (ι : Type) : Set (Submodule R (ι → SingleIdentityCondition P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ submoduleInProof_217 P A = S}

theorem submoduleEqS_4 (hP : Antitone P) {S : Submodule R (ι → SingleIdentityCondition P)} (h : S ∈ submoduleInProof_43 P ι) :
    ∃ A, SubAntiAntitoneTowData P A ∧ submoduleInProof_217 P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, supLeSupSpanBoundGt hP hA, submoduleIdentity_158 P A⟩

theorem rangeGt (hP : Antitone P) : SubmoduleBotMemInfMemBotMemData R (SingleIdentityCondition P) (submoduleInProof_43 P) where
  bot_mem _ _ := ⟨fun _ => ⊥, antitone_const, submoduleEqBot P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := submoduleEqS_4 hP hS
    obtain ⟨B, hB, rfl⟩ := submoduleEqS_4 hP hT
    exact ⟨_, (hA.degreeOfLeN hB).anti, submoduleIdentity_62 hA hB⟩
  sup_mem := by
    rintro _ _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, hA.sup hB, submoduleIdentity_72 P A B⟩
  map_mem t := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => monoIdentity t (hA h), submoduleIdentity_63 P t A⟩
  aMemComap t _ hT := by
    obtain ⟨B, hB, rfl⟩ := submoduleEqS_4 hP hT
    exact ⟨_, (hB.comapSubmodule t).anti, submoduleIdentity_56 t hB⟩

abbrev linearIndependentEqInl (hP : Antitone P) : SubmoduleSystem.{u} R := SubmoduleSystem.subringLinearMap (SingleIdentityCondition P) (submoduleInProof_43 P) (rangeGt hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (linearIndependentEqInl hP).Sub ι := ⟨submoduleInProof_217 P A, A, hA, rfl⟩

def tow (S : (linearIndependentEqInl hP).Sub ι) : ℕ → M.Sub ι := (submoduleEqS_4 hP S.2).choose

theorem towInProof (S : (linearIndependentEqInl hP).Sub ι) : SubAntiAntitoneTowData P (tow hP S) := (submoduleEqS_4 hP S.2).choose_spec.1

theorem submoduleIdentity_187 (S : (linearIndependentEqInl hP).Sub ι) : submoduleInProof_217 P (tow hP S) = S.1 := (submoduleEqS_4 hP S.2).choose_spec.2

theorem towIdentity {S : (linearIndependentEqInl hP).Sub ι} (h : submoduleInProof_217 P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  rw [← submoduleIdentity_187] at h
  refine le_antisymm ((submoduleIff_55 P).1 h.ge q) (sup_le ?_ ((towInProof hP S).ge q))
  exact ((submoduleIff_55 P).1 h.le q).trans ((towInProof hP S).limIdentity_3 q).le

theorem towBound {S T : (linearIndependentEqInl hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q := by
  have h' : submoduleInProof_217 P (tow hP S) ≤ submoduleInProof_217 P (tow hP T) := by rwa [submoduleIdentity_187, submoduleIdentity_187]
  exact ((submoduleIff_55 P).1 h' q).trans ((towInProof hP T).limIdentity_3 q).le

theorem towIdentity_3 (S T : (linearIndependentEqInl hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q := by
  have hS := towInProof hP S
  have hT := towInProof hP T
  rw [towIdentity hP (A := fun q => tow hP S q ⊓ tow hP T q) (by rw [submoduleIdentity_62 hS hT, submoduleIdentity_187, submoduleIdentity_187]; rfl),
    (hS.degreeOfLeN hT).limIdentity_3]

theorem towIdentity_2 (t : Matrix κ ι R) (T : (linearIndependentEqInl hP).Sub κ) (q : ℕ) :
    tow hP (T.comap t) q = (tow hP T q).comap t := by
  have hT := towInProof hP T
  rw [towIdentity hP (A := fun q => (tow hP T q).comap t) (by rw [submoduleIdentity_56 t hT, submoduleIdentity_187]; rfl),
    (hT.comapSubmodule t).limIdentity_3]

theorem towIdentity_4 (t : Matrix κ ι R) (S : (linearIndependentEqInl hP).Sub ι) (T : (linearIndependentEqInl hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [towIdentity hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [submoduleIdentity_72, submoduleIdentity_63, submoduleIdentity_187, submoduleIdentity_187]; rfl), sup_assoc, (towInProof hP T).limIdentity_3]

end ArithmeticProofFramework.DepCondition
