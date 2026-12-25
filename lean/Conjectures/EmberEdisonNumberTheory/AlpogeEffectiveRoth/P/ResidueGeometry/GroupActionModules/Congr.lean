module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.SubfieldActSubgroupZModModulesDataOver
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.DomLCongrSingleK

@[expose] public section

open Filter Finsupp
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ}

abbrev subringInProof_85 (p m : ℕ) (S : Set ℕ) : subringInProof_5 p m := Finsupp.supported _ _ S

theorem valueEqZero_135 {S : Set ℕ} {v : VectorModPow p m} : v ∈ subringInProof_85 p m S ↔ ∀ l, l ∉ S → v l = 0 := Finsupp.mem_supported' _ _

theorem submoduleSubfieldMemSubring {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (basisVec l : VectorModPow p m) ∈ subringInProof_85 p m S :=
  Finsupp.single_mem_supported _ _ h

theorem subringBound_6 {S T : Set ℕ} (h : S ⊆ T) : subringInProof_85 p m S ≤ subringInProof_85 p m T := Finsupp.supported_mono h

theorem subringLeN {S : Set ℕ} {f : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m} {N : subringInProof_5 p m}
    (h : ∀ l ∈ S, f (basisVec l) ∈ N) : (subringInProof_85 p m S).map f ≤ N := by
  rw [subringInProof_85, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

theorem coeInjectiveImageCongrEq {B : subringInProof_5 p m} {f g : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m} (h : ∀ v ∈ B, f v = g v) :
    B.map f = B.map g :=
  SetLike.coe_injective (Set.image_congr h)

theorem bLeSubring {B : subringInProof_5 p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ subringInProof_85 p m s := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v hvImpl => ?_⟩
  exact (Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem Finsupp.support hvImpl))

theorem addEqSym (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def mvPolynomialIffMatrix (S : Set ℕ) [DecidablePred (· ∈ S)] : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem subringConditionMem (S : Set ℕ) [DecidablePred (· ∈ S)] (v : VectorModPow p m) (l : ℕ) :
    mvPolynomialIffMatrix S v l = if l ∈ S then v l else 0 := rfl

theorem vIdentity_47 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : VectorModPow p m} (h : v ∈ subringInProof_85 p m S) : mvPolynomialIffMatrix S v = v := by
  ext l
  rw [subringConditionMem]
  split_ifs with hl
  · rfl
  · exact (valueEqZero_135.1 h l hl).symm

theorem valueEqZero_669 {S : Set ℕ} [DecidablePred (· ∈ S)] {v : VectorModPow p m} (h : v ∈ subringInProof_85 p m Sᶜ) : mvPolynomialIffMatrix S v = 0 := by
  ext l
  rw [subringConditionMem]
  split_ifs with hl
  · exact valueEqZero_135.1 h l (not_not.2 hl)
  · rfl

theorem subringConditionEq (a : ℕ) (v : VectorModPow p m) (l : ℕ) : continuousLinearMapProj a v l = if l = a then 0 else v l := by
  by_cases h : l = a <;> simp [continuousLinearMapProj, h]

def subgroupZMod_15 (φ : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m) (h2 : ∀ v, φ (φ v) = 0) (h0 : ∀ᶠ l in atTop, φ (basisVec l) = 0) :
    stableGLModPow p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change basisVec l + φ (basisVec l) = basisVec l
      rw [hl, add_zero]⟩

theorem subgroupZMod_69 {φ : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (basisVec l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (basisVec l) ∈ subringInProof_44 p m k (k l)) :
    SubringSubmoduleSubfieldCondition (subgroupZMod_15 φ h2 h0) k k := by
  intro c
  have hφ : ∀ v ∈ subringInProof_44 p m k c, φ v ∈ subringInProof_44 p m k c := fun v hvImpl =>
    subringLeN (S := {l | k l = c}) (fun l (hl : k l = c) => hl ▸ hk l) ⟨v, hvImpl, rfl⟩
  refine le_antisymm ?_ fun v hvImpl => ⟨v - φ v, sub_mem hvImpl (hφ v hvImpl), ?_⟩
  · rintro _ ⟨v, hvImpl, rfl⟩
    exact add_mem hvImpl (hφ v hvImpl)
  · exact (subgroupZMod_15 φ h2 h0).1.apply_symm_apply v

variable [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

theorem neZeroPowNeZero_2 {N N' : subringInProof_5 p m} (h : N'.FG) (le : N ≤ N') : N.FG := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact h.of_le le

namespace SubfieldActSubgroupZModModulesData
namespace SubringCondition_6
variable {k k' : ℕ →₀ ℤ} {B : subringInProof_5 p m}

theorem congr (hB : B.FG) (e : B ≤ subringInProof_85 p m {l | k l = k' l}) (h : X.SubringCondition_6 k B) : X.SubringCondition_6 k' B := by
  have h0 : X.SubringCondition_6 (k' - k) B := subringCondition_2 (.inl hB) <| leAntisymmLeISupOfLe (c := 0) <|
    e.trans <| subringBound_6 fun l (hl : k l = k' l) => show (k' - k) l = 0 by simp [hl]
  simpa using h.add h0

theorem aevalElim (hB : B.FG) (h : X.SubringCondition_6 k B) (s : Finset ℕ) : X.SubringCondition_6 k (B.map (mvPolynomialIffMatrix (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    have : (mvPolynomialIffMatrix (↑(∅ : Finset ℕ))ᶜ : VectorModPow p m →ₗ[_] _) = LinearMap.id := by
      ext1 v; ext1; ext l; simp [subringConditionMem]
    rwa [this, Submodule.map_id]
  | insert a s _ ih =>
    have e : (mvPolynomialIffMatrix (↑(insert a s))ᶜ : VectorModPow p m →ₗ[_] _) = continuousLinearMapProj a ∘ₗ mvPolynomialIffMatrix (↑s)ᶜ := by
      refine LinearMap.ext fun v => Finsupp.ext fun l => ?_
      by_cases hl : l = a <;> simp [subringConditionMem, subringConditionEq, hl]
    rw [e, Submodule.map_comp]
    refine (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_
    rintro _ ⟨v, -, rfl⟩
    refine valueEqZero_135.2 fun l hl => ?_
    by_cases hla : l = a
    · simp [subringConditionEq, hla]
    · exact absurd (Finsupp.erase_ne hla) hl

theorem aevalEqRange (hB : B.FG) (h : X.SubringCondition_6 k B) (s : Finset ℕ) : X.SubringCondition_6 k (B ⊓ subringInProof_85 p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa [subringInProof_85] using h
  | insert a s _ ih =>
    have e : B ⊓ subringInProof_85 p m (↑(insert a s))ᶜ = B ⊓ subringInProof_85 p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, valueEqZero_135, subgroupZModIff, Set.mem_compl_iff, not_not, Finset.mem_coe,
        Finset.forall_mem_insert]
      tauto
    rw [e]
    refine (ih.degreeOfLeN (neZeroPowNeZero_2 hB inf_le_left) a).congr (neZeroPowNeZero_2 hB (inf_le_left.trans inf_le_left)) ?_
    rintro v ⟨-, hvImpl⟩
    refine valueEqZero_135.2 fun l hl => ?_
    by_cases hla : l = a
    · exact hla ▸ subgroupZModIff.1 hvImpl
    · exact absurd (Finsupp.erase_ne hla) hl

theorem submoduleInProof_272 (hB : B.FG) {s : Finset ℕ} (hs : B ≤ subringInProof_85 p m s) {f : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m}
    (hf : ∀ l ∈ s, f (basisVec l) ∈ subringInProof_85 p m (↑s)ᶜ) (hk : ∀ l ∈ s, f (basisVec l) ∈ subringInProof_44 p m k (k l)) (h : X.SubringCondition_6 k B) :
    X.SubringCondition_6 k (B.map f) := by
  set φ : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m := f ∘ₗ mvPolynomialIffMatrix (↑s) with hφ
  have off : ∀ l, l ∉ s → φ (basisVec l) = 0 := fun l hl => by
    rw [hφ, LinearMap.comp_apply, valueEqZero_669 (submoduleSubfieldMemSubring hl), map_zero]
  have on : ∀ v ∈ subringInProof_85 p m s, φ v = f v := fun v hvImpl => by rw [hφ, LinearMap.comp_apply, vIdentity_47 hvImpl]
  have im : ∀ v, φ v ∈ subringInProof_85 p m (↑s)ᶜ := fun v =>
    subringLeN hf ⟨mvPolynomialIffMatrix (↑s) v, valueEqZero_135.2 fun l hl => by rw [subringConditionMem, ite_eq_right hl], rfl⟩
  have h2 : ∀ v, φ (φ v) = 0 := fun v => by
    rw [hφ, LinearMap.comp_apply, valueEqZero_669 (im v), map_zero]
  have h0 : ∀ᶠ l in atTop, φ (basisVec l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => off l fun hs => (Finset.le_sup (f := id) hs).not_gt hl
  have hk' : ∀ l, φ (basisVec l) ∈ subringInProof_44 p m k (k l) := fun l => by
    by_cases hl : l ∈ s
    · exact on _ (submoduleSubfieldMemSubring hl) ▸ hk l hl
    · exact off l hl ▸ zero_mem _
  have key : X.SubringCondition_6 k ((B.map (LinearMap.id + φ)).map (mvPolynomialIffMatrix (↑s)ᶜ)) :=
    (h.map (subgroupZMod_69 h2 h0 hk') (.inl hB)).aevalElim (hB.map _) s
  rw [← Submodule.map_comp] at key
  refine coeInjectiveImageCongrEq (fun v hvImpl => ?_) ▸ key
  change mvPolynomialIffMatrix (↑s)ᶜ (v + φ v) = f v
  rw [map_add, vIdentity_47 (im v), valueEqZero_669 (by simpa using hs hvImpl), zero_add, on v (hs hvImpl)]
end SubringCondition_6
end SubfieldActSubgroupZModModulesData
end ArithmeticProofFramework.PrimePowerModules
