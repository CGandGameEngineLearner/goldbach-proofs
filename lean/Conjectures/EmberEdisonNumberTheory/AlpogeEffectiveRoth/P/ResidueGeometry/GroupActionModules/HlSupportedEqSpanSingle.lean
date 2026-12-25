module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.Congr

@[expose] public section

open Filter Finsupp
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ}

abbrev supportEqAlgebraMap (p m : ℕ) (r : ℕ → ℕ) : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m := Finsupp.lmapDomain _ _ r

theorem finsuppMapDomainSingleEq (r : ℕ → ℕ) (l : ℕ) : supportEqAlgebraMap p m r (basisVec l) = basisVec (r l) := Finsupp.mapDomain_single

theorem finsuppLmapDomainCompEq (r r' : ℕ → ℕ) : supportEqAlgebraMap p m r ∘ₗ supportEqAlgebraMap p m r' = supportEqAlgebraMap p m (r ∘ r') := (Finsupp.lmapDomain_comp _ _ _ _).symm

theorem linearMapIdentity_6 {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) : supportEqAlgebraMap p m r ∘ₗ supportEqAlgebraMap p m r' = LinearMap.id := by
  rw [finsuppLmapDomainCompEq, show r ∘ r' = id from funext h, supportEqAlgebraMap, Finsupp.lmapDomain_id]

theorem submoduleMapMonoLe {B : subringInProof_5 p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ subringInProof_85 p m S) (h : ∀ l ∈ S, r l ∈ T) :
    B.map (supportEqAlgebraMap p m r) ≤ subringInProof_85 p m T :=
  (Submodule.map_mono hB).trans (subringLeN fun l hl => finsuppMapDomainSingleEq r l ▸ submoduleSubfieldMemSubring (h l hl))

theorem bLeUniv (B : subringInProof_5 p m) : B ≤ subringInProof_85 p m Set.univ := fun _ _ => valueEqZero_135.2 fun _ h => absurd trivial h

theorem interIff {S T : Set ℕ} {v : VectorModPow p m} : v ∈ subringInProof_85 p m (S ∩ T) ↔ v ∈ subringInProof_85 p m S ∧ v ∈ subringInProof_85 p m T := by
  rw [subringInProof_85, Finsupp.supported_inter, Submodule.mem_inf]

def SubalgebraEndIdemSupportIdentityData (f : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (basisVec l) ∈ subringInProof_85 p m {l' | w' l' = w l}

theorem submoduleInProof_259 {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : SubalgebraEndIdemSupportIdentityData (supportEqAlgebraMap p m r) w w' :=
  fun l => finsuppMapDomainSingleEq (p := p) (m := m) r l ▸ submoduleSubfieldMemSubring (h l)

theorem SubalgebraEndIdemSupportIdentityData.intermediateFieldGt {f g : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m} {w w' : ℕ → ℤ} (hf : SubalgebraEndIdemSupportIdentityData f w w') (hg : SubalgebraEndIdemSupportIdentityData g w w') :
    SubalgebraEndIdemSupportIdentityData (f - g) w w' := fun l => sub_mem (hf l) (hg l)

theorem SubalgebraEndIdemSupportIdentityData.smul {f : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m} {w w' : ℕ → ℤ} (hf : SubalgebraEndIdemSupportIdentityData f w w')
    (c : ZMod (p ^ (m + 1))) : SubalgebraEndIdemSupportIdentityData (c • f) w w' := fun l => Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : SubfieldActSubgroupZModModulesData m Ω κ}

namespace SubfieldActSubgroupZModModulesData
variable (X) in
def submoduleInProof_72 (w : ℕ → ℤ) (B : subringInProof_5 p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ subringInProof_85 p m {l | k l = w l} → X.SubringCondition_6 k B

namespace submoduleInProof_72
variable {w w' : ℕ → ℤ} {B B' : subringInProof_5 p m} {f : VectorModPow p m →ₗ[ZMod (p ^ (m + 1))] VectorModPow p m}

theorem subringLinearMap {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ subringInProof_85 p m {l | k l = w l}) (h : X.SubringCondition_6 k B) : X.submoduleInProof_72 w B :=
  ⟨hB, fun k' e' => h.congr hB fun _ hvImpl =>
    subringBound_6 (S := {l | k l = w l} ∩ {l | k' l = w l})
      (fun _ hl => hl.1.trans hl.2.symm) (interIff.2 ⟨e hvImpl, e' hvImpl⟩)⟩

theorem submoduleInProof_207 {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.SubringCondition_6 k B) : X.submoduleInProof_72 k B :=
  subringLinearMap hB (fun _ _ => valueEqZero_135.2 fun _ hl => absurd rfl hl) h

theorem subringCondition {k : ℕ →₀ ℤ} (h : X.submoduleInProof_72 k B) : X.SubringCondition_6 k B := h.2 k fun _ _ => valueEqZero_135.2 fun _ hl => absurd rfl hl

theorem congr (h : X.submoduleInProof_72 w B) (e : B ≤ subringInProof_85 p m {l | w l = w' l}) : X.submoduleInProof_72 w' B :=
  ⟨h.1, fun k e' => h.2 k fun _ hvImpl =>
    subringBound_6 (S := {l | k l = w' l} ∩ {l | w l = w' l})
      (fun _ hl => hl.1.trans hl.2.symm) (interIff.2 ⟨e' hvImpl, e hvImpl⟩)⟩

theorem evalDistinct_2 (hB : B.FG) {c : ℤ} (e : B ≤ subringInProof_85 p m {l | w l = c}) : X.submoduleInProof_72 w B :=
  ⟨hB, fun k e' => .subringCondition_2 (.inl hB) <| leAntisymmLeISupOfLe (c := c) fun _ hvImpl =>
    subringBound_6 (S := {l | k l = w l} ∩ {l | w l = c}) (fun _ hl => hl.1.trans hl.2) (interIff.2 ⟨e' hvImpl, e hvImpl⟩)⟩

theorem numberFieldEqOne : X.submoduleInProof_72 w ⊥ := evalDistinct_2 Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.submoduleInProof_72 w B) (h' : X.submoduleInProof_72 w' B) : X.submoduleInProof_72 (w + w') B := by
  obtain ⟨s, hs⟩ := bLeSubring h.1
  obtain ⟨k, hk⟩ := addEqSym s w
  obtain ⟨k', hk'⟩ := addEqSym s w'
  refine subringLinearMap h.1 (hs.trans (subringBound_6 fun l hl => ?_))
    ((h.2 k (hs.trans (subringBound_6 hk))).add (h'.2 k' (hs.trans (subringBound_6 hk'))))
  exact congrArg₂ (· + ·) (hk l hl) (hk' l hl)

theorem aevalEqRange (h : X.submoduleInProof_72 w B) (T : Set ℕ) : X.submoduleInProof_72 w (B ⊓ subringInProof_85 p m T) := by
  classical
  obtain ⟨s, hs⟩ := bLeSubring h.1
  obtain ⟨k, hk⟩ := addEqSym s w
  have e : B ⊓ subringInProof_85 p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ subringInProof_85 p m T := by
    refine le_antisymm (fun v hvImpl => ⟨hvImpl.1, ?_⟩) (inf_le_inf_left _ (subringBound_6 fun l hl => by simp [hl]))
    refine subringBound_6 (fun l hl => ?_) (interIff.2 ⟨hs hvImpl.1, hvImpl.2⟩)
    by_contra hT
    exact hl.2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hl.1, hT⟩))
  exact subringLinearMap (neZeroPowNeZero_2 h.1 inf_le_left) (inf_le_left.trans (hs.trans (subringBound_6 hk)))
    (e ▸ (h.2 k (hs.trans (subringBound_6 hk))).aevalEqRange h.1 _)

theorem submoduleInProof_272 (h : X.submoduleInProof_72 w B) {s t : Finset ℕ} (hs : B ≤ subringInProof_85 p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (basisVec l) ∈ subringInProof_85 p m (t ∩ {l' | w l' = w l})) : X.submoduleInProof_72 w (B.map f) := by
  obtain ⟨k, hk⟩ := addEqSym (s ∪ t) w
  have mulIdentity_8 : ∀ l ∈ s, k l = w l := fun l hl => hk l (Finset.mem_union_left _ hl)
  have zeroLeCardDistinct : ∀ l ∈ t, k l = w l := fun l hl => hk l (Finset.mem_union_right _ hl)
  refine subringLinearMap (h.1.map f) ((Submodule.map_mono hs).trans (subringLeN fun l hl => ?_))
    (SubringCondition_6.submoduleInProof_272 h.1 hs (fun l hl => ?_) (fun l hl => ?_) (h.2 k (hs.trans (subringBound_6 mulIdentity_8))))
  · exact subringBound_6 (S := (t : Set ℕ) ∩ {l' | w l' = w l})
      (fun l' hl' => zeroLeCardDistinct l' hl'.1) (hf l hl)
  · exact subringBound_6 (S := (t : Set ℕ) ∩ {l' | w l' = w l})
      (fun _ hl' => Finset.disjoint_right.1 d hl'.1) (hf l hl)
  · exact subringBound_6 (S := (t : Set ℕ) ∩ {l' | w l' = w l})
      (fun l' hl' => (zeroLeCardDistinct l' hl'.1).trans
        (hl'.2.trans (mulIdentity_8 l hl).symm)) (hf l hl)

theorem submoduleInProof_426 (h : X.submoduleInProof_72 w B) {s t : Finset ℕ} (hs : B ≤ subringInProof_85 p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (basisVec l) ∈ subringInProof_85 p m (t ∩ {l' | w' l' = w l})) : X.submoduleInProof_72 w' (B.map f) := by
  have h₁ : X.submoduleInProof_72 (fun l => if l ∈ s then w l else w' l) B :=
    h.congr (hs.trans (subringBound_6 fun l (hl : l ∈ s) => (ite_eq_left hl).symm))
  have off : ∀ l ∈ t, (if l ∈ s then w l else w' l) = w' l := fun l hl => ite_eq_right (Finset.disjoint_right.1 d hl)
  refine (h₁.submoduleInProof_272 hs d fun l hl => subringBound_6 (S := (t : Set ℕ) ∩ {l' | w' l' = w l}) ?_ (hf l hl)).congr ?_
  · exact fun l' hl' => ⟨hl'.1, (off l' hl'.1).trans (hl'.2.trans (ite_eq_left hl).symm)⟩
  · exact (Submodule.map_mono hs).trans (subringLeN fun l hl => subringBound_6
      (S := (t : Set ℕ) ∩ {l' | w' l' = w l}) (fun l' hl' => off l' hl'.1) (hf l hl))

theorem map (h : X.submoduleInProof_72 w B) (hf : SubalgebraEndIdemSupportIdentityData f w w') : X.submoduleInProof_72 w' (B.map f) := by
  obtain ⟨s, hs⟩ := bLeSubring h.1
  set t := s.biUnion fun l => (f (basisVec l)).support
  set N := (s ∪ t).sup id + 1
  have lt : ∀ l ∈ s ∪ t, l < N := fun l hl => Nat.lt_succ_of_le (Finset.le_sup (f := id) hl)
  have d : ∀ u ⊆ s ∪ t, Disjoint u (s.image (· + N)) := fun u hu => Finset.disjoint_left.2 fun l hl hl' => by
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hl'
    exact absurd (lt _ (hu hl)) (by omega)
  have h₁ : X.submoduleInProof_72 (fun l => w (l - N)) (B.map (supportEqAlgebraMap p m (· + N))) :=
    h.submoduleInProof_426 hs (d s Finset.subset_union_left) fun l hl => finsuppMapDomainSingleEq (p := p) (m := m) (· + N) l ▸
      submoduleSubfieldMemSubring ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ : X.submoduleInProof_72 w' ((B.map (supportEqAlgebraMap p m (· + N))).map (f ∘ₗ supportEqAlgebraMap p m (· - N))) := by
    refine h₁.submoduleInProof_426 (s := s.image (· + N)) (submoduleMapMonoLe hs fun l hl => Finset.mem_image_of_mem (· + N) hl)
      (d t Finset.subset_union_right).symm fun l hl => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl
    rw [LinearMap.comp_apply, finsuppMapDomainSingleEq, Nat.add_sub_cancel]
    exact interIff.2 ⟨(Finsupp.mem_supported _ _).2
      (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun l => (f (basisVec l)).support) ha)), hf a⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc, linearMapIdentity_6 (fun l => Nat.add_sub_cancel l N),
    LinearMap.comp_id] at h₂

theorem submoduleInProof_518 (h : X.submoduleInProof_72 w B) (h' : X.submoduleInProof_72 w B') (d : Disjoint B B') : X.submoduleInProof_72 w (B ⊔ B') :=
  ⟨h.1.sup h'.1, fun k e => SubringCondition_6.submoduleEqTop (.inl h.1) (.inl h'.1) d (h.2 k (le_sup_left.trans e))
    (h'.2 k (le_sup_right.trans e))⟩

theorem submoduleEqTop (h : X.submoduleInProof_72 w B) (h' : X.submoduleInProof_72 w B') : X.submoduleInProof_72 w (B ⊔ B') := by
  have e₀ : ∀ l, 2 * l / 2 = l := fun l => by omega
  have e₁ : ∀ l, (2 * l + 1) / 2 = l := fun l => by omega
  have h₀ : X.submoduleInProof_72 (fun l => w (l / 2)) (B.map (supportEqAlgebraMap p m (2 * ·))) := h.map (submoduleInProof_259 fun l => by rw [e₀])
  have h₁ : X.submoduleInProof_72 (fun l => w (l / 2)) (B'.map (supportEqAlgebraMap p m (2 * · + 1))) := h'.map (submoduleInProof_259 fun l => by rw [e₁])
  have d : Disjoint (B.map (supportEqAlgebraMap p m (2 * ·))) (B'.map (supportEqAlgebraMap p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported (s := {l | l % 2 = 0}) (t := {l | l % 2 = 1})
      (Set.disjoint_left.2 fun l (a : l % 2 = 0) (b : l % 2 = 1) => by omega)).mono
      (submoduleMapMonoLe (bLeUniv B) fun l _ => show 2 * l % 2 = 0 by omega)
      (submoduleMapMonoLe (bLeUniv B') fun l _ => show (2 * l + 1) % 2 = 1 by omega)
  have key := (h₀.submoduleInProof_518 h₁ d).map (w' := w) (submoduleInProof_259 (r := (· / 2)) fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, linearMapIdentity_6 e₀, linearMapIdentity_6 e₁,
    Submodule.map_id, Submodule.map_id] at key

theorem submoduleInProof_241 (s : Finset ℕ) : X.submoduleInProof_72 w (subringInProof_85 p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [subringInProof_85] using numberFieldEqOne
  | insert a s _ ih =>
    have e : subringInProof_85 p m (insert a s : Finset ℕ) = aevalIdentity_2 (basisVec a) ⊔ subringInProof_85 p m s := by
      rw [subringInProof_85, subringInProof_85, Finset.coe_insert, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
        Set.image_insert_eq, Submodule.span_insert]
    rw [e]
    exact (evalDistinct_2 (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (submoduleSubfieldMemSubring rfl))).submoduleEqTop ih
end submoduleInProof_72
end SubfieldActSubgroupZModModulesData
end ArithmeticProofFramework.PrimePowerModules
