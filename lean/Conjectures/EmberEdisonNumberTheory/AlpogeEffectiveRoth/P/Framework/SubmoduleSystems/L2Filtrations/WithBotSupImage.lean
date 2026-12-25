module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]

def withBotRecBotCoe (x : L2Filtration L) (a : WithBot ℝ) : L := WithBot.recBotCoe ⊤ x.step a
@[simp] theorem botEqTop (x : L2Filtration L) : x.withBotRecBotCoe ⊥ = ⊤ := rfl
@[simp] theorem stepIdentity_49 (x : L2Filtration L) (a : ℝ) : x.withBotRecBotCoe a = x.step a := rfl
theorem antitoneInProof_18 (x : L2Filtration L) : Antitone x.withBotRecBotCoe := fun a b h => by
  induction a with
  | bot => exact le_top
  | coe a =>
    induction b with
    | bot => exact absurd h (by simp)
    | coe b => exact x.anti (WithBot.coe_le_coe.1 h)

def mvPolynomialEqLam (a : WithBot ℝ) : Set ℝ := {t | a ≤ t}
@[simp] theorem botEqUniv : mvPolynomialEqLam ⊥ = univ := eq_univ_of_forall fun _ => bot_le (α := WithBot ℝ)
@[simp] theorem iciIdentity_5 (a : ℝ) : mvPolynomialEqLam a = Ici a := Set.ext fun _ => WithBot.coe_le_coe
theorem maxEqInter (a b : WithBot ℝ) : mvPolynomialEqLam (max a b) = mvPolynomialEqLam a ∩ mvPolynomialEqLam b :=
  Set.ext fun t => max_le_iff (c := (t : WithBot ℝ))
theorem measurableSetInProof_16 (a : WithBot ℝ) : MeasurableSet (mvPolynomialEqLam a) := by
  induction a <;> simp

abbrev DepDistCondition := WithBot ℝ × WithBot ℝ
def distBound_4 (p : DepDistCondition) : Set (ℝ × ℝ) := mvPolynomialEqLam p.1 ×ˢ mvPolynomialEqLam p.2
def distBound_6 (x y : L2Filtration L) (p : DepDistCondition) : L := x.withBotRecBotCoe p.1 ⊓ y.withBotRecBotCoe p.2

theorem measurableSetDistBound (p : DepDistCondition) : MeasurableSet (distBound_4 p) := (measurableSetInProof_16 _).prod (measurableSetInProof_16 _)
theorem distBoundIdentity_19 (p q : DepDistCondition) : distBound_4 (p ⊔ q) = distBound_4 p ∩ distBound_4 q := by
  rw [distBound_4, distBound_4, distBound_4, prod_inter_prod, ← maxEqInter, ← maxEqInter]; rfl
theorem realEqDistBound (x y : L2Filtration L) (p : DepDistCondition) : (jointRankMeasure x y).real (distBound_4 p) = val (distBound_6 x y p) := by
  obtain ⟨a, b⟩ := p
  induction a <;> induction b <;> simp only [distBound_4, distBound_6, botEqUniv, iciIdentity_5, botEqTop, stepIdentity_49, inf_top_eq,
    top_inf_eq, jointRankMeasure_Ici_prod_Ici, measureEqStep_2, measureEqStep_3]
  rw [univ_prod_univ, measureIdentity_5, totalRank]

theorem supIdentity_17 (x y : L2Filtration L) (s t : Finset DepDistCondition) :
    s.sup (distBound_6 x y) ⊓ t.sup (distBound_6 x y) = (s ×ˢ t).sup fun q => distBound_6 x y (q.1 ⊔ q.2) :=
  supIdentity_5 x.antitoneInProof_18 y.antitoneInProof_18 s t

theorem supEqMeasure (x y : L2Filtration L) {J : Type*} (s : Finset J) (p : J → DepDistCondition) :
    val (s.sup fun j => distBound_6 x y (p j)) = (jointRankMeasure x y).real (⋃ j ∈ s, distBound_4 (p j)) := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simp [CompleteRankLattice.val_bot]
  | insert j s _ ih =>
    have meet : (s.sup fun i => distBound_6 x y (p i)) ⊓ distBound_6 x y (p j) = s.sup fun i => distBound_6 x y (p i ⊔ p j) := by
      have := supIdentity_17 x y (s.image p) {p j}
      rwa [Finset.sup_image, Finset.sup_singleton, Finset.product_singleton, Finset.sup_map, Finset.sup_image]
        at this
    have inter : (⋃ i ∈ s, distBound_4 (p i)) ∩ distBound_4 (p j) = ⋃ i ∈ s, distBound_4 (p i ⊔ p j) := by
      simp only [distBoundIdentity_19, iUnion_inter]
    have h₁ := RealValuedLattice.val_sup_add_val_inf (s.sup fun i => distBound_6 x y (p i)) (distBound_6 x y (p j))
    have h₂ := measureReal_union_add_inter (μ := jointRankMeasure x y) (s := ⋃ i ∈ s, distBound_4 (p i)) (measurableSetDistBound (p j))
      (measure_ne_top _ _) (measure_ne_top _ _)
    rw [meet, ih, ih, ← realEqDistBound] at h₁
    rw [inter] at h₂
    rw [Finset.sup_insert, Finset.set_biUnion_insert, sup_comm, union_comm]
    linarith

def DepTauCardDepData (x y : L2Filtration L) (U : L) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ s : Finset DepDistCondition, U = s.sup (distBound_6 x y) ∧ A = ⋃ p ∈ s, distBound_4 p

namespace DepTauCardDepData
variable {x y : L2Filtration L} {U V : L} {A B : Set (ℝ × ℝ)}
theorem numberFieldEqOne : DepTauCardDepData x y ⊥ ∅ := ⟨∅, rfl, by simp⟩
theorem distBound_144 (p : DepDistCondition) : DepTauCardDepData x y (distBound_6 x y p) (distBound_4 p) := ⟨{p}, by simp, by simp⟩
theorem top : DepTauCardDepData x y ⊤ univ := by simpa [distBound_6, distBound_4] using distBound_144 (x := x) (y := y) (⊥, ⊥)
theorem submoduleEqTop (h : DepTauCardDepData x y U A) (h' : DepTauCardDepData x y V B) : DepTauCardDepData x y (U ⊔ V) (A ∪ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s ∪ t, Finset.sup_union.symm, (Finset.set_biUnion_union s t _).symm⟩
theorem degreeOfLeN (h : DepTauCardDepData x y U A) (h' : DepTauCardDepData x y V B) : DepTauCardDepData x y (U ⊓ V) (A ∩ B) := by
  classical
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  refine ⟨(s ×ˢ t).image fun q => q.1 ⊔ q.2, ?_, ?_⟩
  · rw [supIdentity_17, Finset.sup_image]; rfl
  · rw [Finset.set_biUnion_finset_image]
    ext r
    simp only [distBoundIdentity_19, mem_inter_iff, mem_iUnion, Finset.mem_product, Prod.exists, exists_prop]
    exact ⟨fun ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩ => ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩,
      fun ⟨a, b, c, d, ⟨h₁, h₃⟩, h₂, h₄⟩ => ⟨⟨a, b, h₁, h₂⟩, c, d, h₃, h₄⟩⟩
theorem aevalEqC (h : DepTauCardDepData x y U A) : val U = (jointRankMeasure x y).real A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact supEqMeasure x y s id
theorem measurableSetInProof_10 (h : DepTauCardDepData x y U A) : MeasurableSet A := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact s.measurableSet_biUnion fun p _ => measurableSetDistBound p
theorem zModIff (h : DepTauCardDepData x y U A) {𝒜 : Sublattice L} (bot : ⊥ ∈ 𝒜) (top : ⊤ ∈ 𝒜) (hx : ∀ a, x.step a ∈ 𝒜)
    (hy : ∀ a, y.step a ∈ 𝒜) : U ∈ 𝒜 := by
  obtain ⟨s, rfl, -⟩ := h
  have key : ∀ z : L2Filtration L, (∀ a, z.step a ∈ 𝒜) → ∀ a, z.withBotRecBotCoe a ∈ 𝒜 := fun z hz a => by
    induction a with
    | bot => exact top
    | coe a => exact hz a
  exact Finset.sup_induction bot (fun _ a _ b => 𝒜.sup_mem a b) fun p _ => 𝒜.inf_mem (key x hx _) (key y hy _)
end DepTauCardDepData

end L2Filtration
end ArithmeticProofFramework
