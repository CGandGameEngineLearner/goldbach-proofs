module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace SubringCondition_2
universe u

section Action
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ : Type}

theorem arithmeticActionEqSum [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : arithmeticAction W t x k = ∑ i, t k i • x i := rfl

theorem arithmeticActionIdentity [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) := by
  funext m
  simp only [arithmeticActionEqSum, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem arithmeticActionEqEval [Fintype ι] [DecidableEq ι] (x : ι → W) : arithmeticAction W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [arithmeticActionEqSum, Matrix.one_apply]

theorem arithmeticActionIdentity_5 [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : arithmeticAction W (s + t) x = arithmeticAction W s x + arithmeticAction W t x := by
  funext k
  simp [arithmeticActionEqSum, add_smul, Finset.sum_add_distrib]

theorem arithmeticActionEqZero [Fintype ι] (x : ι → W) : arithmeticAction W (0 : Matrix κ ι R) x = 0 := by
  funext k
  simp [arithmeticActionEqSum]

end Action

def matrixInProof_287 {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem matrixIdentity_540 {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * matrixInProof_287 v = matrixInProof_287 (t.mulVec v) := rfl

section Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem sIdentity_6 {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem addIff_3 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x :=
  Submodule.mem_sup
theorem submoduleSystemIffArithmeticAction {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.comap t).1 ↔ arithmeticAction M.W t x ∈ B.1 := Iff.rfl
theorem aevalMemSubmodule_3 {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := by
  simp only [SubmoduleSystem.Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
  rfl

theorem subEqTop_15 : (⊤ : M.Sub Unit).pow ι = ⊤ := top_le_iff.1 fun _ _ => aevalMemSubmodule_3.2 fun _ => trivial

theorem hIdentity (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := by
  refine sIdentity_6 fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, arithmeticActionIdentity s t x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (arithmeticActionIdentity s t x).symm⟩

theorem matrixEqS [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  refine sIdentity_6 fun z => ⟨?_, fun hz => ⟨z, hz, arithmeticActionEqEval z⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [arithmeticActionEqEval]

theorem comapIffValuation_4 [DecidableEq ι] (A : M.Sub ι) : A.comap (1 : Matrix ι ι R) = A :=
  sIdentity_6 fun z => by rw [submoduleSystemIffArithmeticAction, arithmeticActionEqEval]

theorem subEqTop_2 (t : Matrix κ ι R) : (⊤ : M.Sub κ).comap t = ⊤ := top_le_iff.1 fun _ _ => trivial

theorem arithmeticActionMembership_11 {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    arithmeticAction M.W t x ∈ (U.pow κ).1 := by
  refine aevalMemSubmodule_3.2 fun k => ?_
  have : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext _
    simp [arithmeticActionEqSum]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (aevalMemSubmodule_3.1 hx i)

theorem iffArithmeticCondition {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 :=
  aevalMemSubmodule_3.trans ⟨fun h => h (), fun h _ => h⟩

theorem arithmeticActionMembership_9 {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    arithmeticAction M.W (matrixInProof_287 v) x ∈ (U.pow ι).1 := arithmeticActionMembership_11 _ (iffArithmeticCondition.2 hx)

end Sub

structure ArithmeticCondition {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Matrix κ ι R) (r : Matrix ι κ R) (c : ι → R) (d : Matrix Unit ι R) : Prop where
  bijectiveKer : s * r = 1
  hValueEqZero_4 : s * matrixInProof_287 c = 0
  fueterPolyaConjectureStatement : r * s + matrixInProof_287 c * d = 1

namespace ArithmeticCondition
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem ofRealIdentity_3 {R' : Type} [CommRing R'] (f : R →+* R') (h : ArithmeticCondition s r c d) :
    ArithmeticCondition (s.map f) (r.map f) (fun i => f (c i)) (d.map f) where
  bijectiveKer := by rw [← Matrix.map_mul, h.bijectiveKer, Matrix.map_one _ f.map_zero f.map_one]
  hValueEqZero_4 := by
    have : matrixInProof_287 (fun i => f (c i)) = (matrixInProof_287 c).map f := rfl
    rw [this, ← Matrix.map_mul, h.hValueEqZero_4, Matrix.map_zero _ f.map_zero]
  fueterPolyaConjectureStatement := by
    have : matrixInProof_287 (fun i => f (c i)) = (matrixInProof_287 c).map f := rfl
    rw [this, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.fueterPolyaConjectureStatement,
      Matrix.map_one _ f.map_zero f.map_one]

theorem arithmeticActionEqY_4 (h : ArithmeticCondition s r c d) (y : κ → M.W) : arithmeticAction M.W s (arithmeticAction M.W r y) = y := by
  rw [← arithmeticActionIdentity, h.bijectiveKer, arithmeticActionEqEval]

theorem arithmeticActionEqZero_3 (h : ArithmeticCondition s r c d) (z : Unit → M.W) : arithmeticAction M.W s (arithmeticAction M.W (matrixInProof_287 c) z) = 0 := by
  rw [← arithmeticActionIdentity, h.hValueEqZero_4, arithmeticActionEqZero]

theorem arithmeticActionEqX_4 (h : ArithmeticCondition s r c d) {x : ι → M.W} (hx : arithmeticAction M.W s x = 0) :
    arithmeticAction M.W (matrixInProof_287 c) (arithmeticAction M.W d x) = x := by
  have := arithmeticActionIdentity_5 (r * s) (matrixInProof_287 c * d) x
  rw [h.fueterPolyaConjectureStatement, arithmeticActionEqEval, arithmeticActionIdentity, arithmeticActionIdentity, hx, map_zero, zero_add] at this
  exact this.symm

variable (U : M.Sub Unit)

theorem comapSubmoduleEqSub (h : ArithmeticCondition s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.comap s).map s = Y := by
  refine sIdentity_6 fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · refine ⟨arithmeticAction M.W r y, ⟨arithmeticActionMembership_11 r (hY hy), ?_⟩, h.arithmeticActionEqY_4 y⟩
    exact submoduleSystemIffArithmeticAction.2 ((h.arithmeticActionEqY_4 y).symm ▸ hy)

theorem scalarColumnImageEqComapSubmodule (h : ArithmeticCondition s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.columnImage u).comap s = (U.pow ι ⊓ B.comap s) ⊔ U.columnImage (r.mulVec u) := by
  have hs : ∀ z, arithmeticAction M.W s (arithmeticAction M.W (matrixInProof_287 (r.mulVec u)) z) = arithmeticAction M.W (matrixInProof_287 u) z := fun z => by
    rw [← matrixIdentity_540, arithmeticActionIdentity, h.arithmeticActionEqY_4]
  refine sIdentity_6 fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, hx'⟩
    obtain ⟨b, hb, _, ⟨z, hz, rfl⟩, hsum⟩ := addIff_3.1 (submoduleSystemIffArithmeticAction.1 hx')
    refine addIff_3.2 ⟨x - arithmeticAction M.W (matrixInProof_287 (r.mulVec u)) z, ⟨?_, ?_⟩, _, ⟨z, hz, rfl⟩, sub_add_cancel _ _⟩
    · exact Submodule.sub_mem _ hx (arithmeticActionMembership_9 _ hz)
    · change arithmeticAction M.W s _ ∈ B.1
      rw [map_sub, hs, ← hsum]
      exact (add_sub_cancel_right b _).symm ▸ hb
  · obtain ⟨y, ⟨hy, hy'⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := addIff_3.1 hx
    refine ⟨Submodule.add_mem _ hy (arithmeticActionMembership_9 _ hz), ?_⟩
    change arithmeticAction M.W s _ ∈ (B ⊔ U.columnImage u).1
    rw [map_add]
    exact addIff_3.2 ⟨_, hy', _, ⟨z, hz, (hs z).symm⟩, rfl⟩

theorem algebraMapEqI (h : ArithmeticCondition s r c d) {Z : M.Sub ι} (hZImpl : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).comap s = Z ⊔ U.columnImage c := by
  refine sIdentity_6 fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, z, hz, heightLeFinrank⟩
    have hkerImpl : arithmeticAction M.W s (x - z) = 0 := by rw [map_sub, heightLeFinrank, sub_self]
    have hd : arithmeticAction M.W d (x - z) ∈ U.1 := iffArithmeticCondition.1 (arithmeticActionMembership_11 d (Submodule.sub_mem _ hx (hZImpl hz)))
    exact addIff_3.2 ⟨z, hz, x - z, ⟨_, hd, h.arithmeticActionEqX_4 hkerImpl⟩, add_sub_cancel _ _⟩
  · obtain ⟨z, hz, _, ⟨w, hw, rfl⟩, rfl⟩ := addIff_3.1 hx
    refine ⟨Submodule.add_mem _ (hZImpl hz) (arithmeticActionMembership_9 _ hw), z, hz, ?_⟩
    have := h.arithmeticActionEqZero_3 (M := M) w
    rw [map_add]
    exact (add_zero _).symm.trans (congrArg _ this.symm)

end ArithmeticCondition

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem relEqENNReal_16 (M : MeasuredSubmoduleSystem.{u} R) (A B : M.toSubmoduleSystem.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  have := M.rel_map (1 : Matrix ι ι R) A B
  rwa [matrixEqS, comapIffValuation_4] at this

theorem ArithmeticCondition.relIdentity_54 (h : ArithmeticCondition s r c d) (M : MeasuredSubmoduleSystem.{u} R) (U : M.toSubmoduleSystem.Sub Unit) {Y : M.toSubmoduleSystem.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.toSubmoduleSystem.Sub κ) :
    M.rel (U.pow ι ⊓ Y.comap s) (U.pow ι ⊓ B.comap s) = M.rel Y B := by
  have h1 := M.rel_map s (U.pow ι ⊓ Y.comap s) B
  rw [h.comapSubmoduleEqSub U hY, relEqENNReal_16] at h1
  rw [h1, ← M.rel_inf, ← M.rel_inf _ (B.comap s), ← inf_inf_distrib_left, inf_assoc]

theorem ArithmeticCondition.comapSubmoduleEqSub_2 (h : ArithmeticCondition s r c d) (M : FiniteMassSubmoduleSystem.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : FiniteMassSubmoduleSystem.rank (M := M) (T.comap s) = FiniteMassSubmoduleSystem.rank T + M.mass := by
  have key : ∀ T : M.Sub κ, FiniteMassSubmoduleSystem.rank (M := M) (T.comap s) =
      FiniteMassSubmoduleSystem.rank T + FiniteMassSubmoduleSystem.rank (M := M) (SubmoduleSystem.Sub.comap s (⊥ : M.Sub κ)) := fun T => by
    have hmapImpl := h.comapSubmoduleEqSub (⊤ : M.Sub Unit) (Y := T) (le_top.trans subEqTop_15.ge)
    rw [subEqTop_15, top_inf_eq] at hmapImpl
    have hkerImpl : T.comap s ⊓ SubmoduleSystem.Sub.comap s ⊥ = SubmoduleSystem.Sub.comap s ⊥ :=
      inf_eq_right.2 fun x hx => (bot_le : ⊥ ≤ T) hx
    rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker s (T.comap s), hmapImpl, hkerImpl]
  have htop := key ⊤
  rw [subEqTop_2, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, hc] at htop
  rw [key T]
  push_cast at htop
  linarith

end Rel

end SubringCondition_2
end ArithmeticProofFramework
