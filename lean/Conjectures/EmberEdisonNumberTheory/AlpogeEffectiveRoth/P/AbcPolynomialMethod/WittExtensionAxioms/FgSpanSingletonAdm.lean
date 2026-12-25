module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.MonoidAlgebraMapDomainAdd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.Low

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

section NameSpanChartKindData

private def dNotMemAdjoin (m i : ℕ) : ℕ := if i ≤ m then i + 2 else 1

private def derivationGtGt_2 (p m : ℕ) (s : Finset ℕ) : subringInProof_5 p m := ⨆ l ∈ s, isHomogeneousMemAlgebraMap (ResidueGeometry.column 1 l) (m + 3 - l)

private def subringInProof_57 (p m : ℕ) : subringInProof_5 p m := derivationGtGt_2 p m (Finset.Ico 2 (m + 3))

omit [Fact p.Prime] in
private theorem submoduleFgBiSup (s : Finset ℕ) : (derivationGtGt_2 p m s).FG :=
  Submodule.fg_biSup _ _ fun _ _ => Submodule.fg_span_singleton _

omit [Fact p.Prime] in
private theorem submoduleSubfieldMemFinsupp {s : Set ℕ} {l : ℕ} (h : l ∈ s) (c : ZMod (p ^ (m + 1))) :
    c • (basisVec l : VectorModPow p m) ∈ Finsupp.supported (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) s :=
  Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ h)

omit [Fact p.Prime] in
private theorem finsuppBound_19 (s : Finset ℕ) : derivationGtGt_2 p m s ≤ Finsupp.supported _ _ (s : Set ℕ) :=
  iSup₂_le fun _ hl => (Submodule.span_singleton_le_iff_mem _ _).2 (submoduleSubfieldMemFinsupp (Finset.mem_coe.2 hl) _)

omit [Fact p.Prime] in
private theorem finsuppMemSupportedLe {s : Finset ℕ} {a : ℕ} (h : a ∉ s) : derivationGtGt_2 p m s ≤ hyp 1 a := fun _ hvImpl =>
  subgroupZModIff.2 ((Finsupp.mem_supported' _ _).1 (finsuppBound_19 s hvImpl) a h)

omit [Fact p.Prime] in
private theorem subringBound_26 : subringInProof_57 p m ≤ hyp 1 0 := finsuppMemSupportedLe (by simp)

omit [Fact p.Prime] in
private theorem submoduleSubfieldIdentity_13 {s : Finset ℕ} {a : ℕ} (h : a ∈ s) :
    derivationGtGt_2 p m s = isHomogeneousMemAlgebraMap (basisVec a) (m + 3 - a) ⊔ derivationGtGt_2 p m (s.erase a) := by
  conv_lhs => rw [← Finset.insert_erase h]
  exact Finset.iSup_insert _ _ _

omit [Fact p.Prime] in
private theorem submoduleSubfieldEqAevalIdentity {i : ℕ} (hi : i ≤ m + 1) (a : VectorModPow p m) : isHomogeneousMemAlgebraMap a (m + 3 - (i + 2)) = aevalIdentity_2 (p ^ i • a) := by
  rw [isHomogeneousMemAlgebraMap, show m + 1 - (m + 3 - (i + 2)) = i by omega, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

omit [Fact p.Prime] in
private theorem subringEqAevalIdentity (i a b : ℕ) : (primrecGtUnpair_2 i a b 0 : subringInProof_5 p m) = aevalIdentity_2 (p ^ i • basisVec a) ⊔ aevalIdentity_2 (p ^ (i + 1) • basisVec b) := by
  rw [primrecGtUnpair_2, zero_smul, add_zero]

omit [Fact p.Prime] in
private theorem subringLeFinsupp (i a b : ℕ) : (primrecGtUnpair_2 i a b 0 : subringInProof_5 p m) ≤ Finsupp.supported _ _ {a, b} := by
  rw [subringEqAevalIdentity, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1)))]
  exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (submoduleSubfieldMemFinsupp (by simp) _))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (submoduleSubfieldMemFinsupp (by simp) _))

omit [Fact p.Prime] in
private theorem subringEqIco {i : ℕ} (hi : i ≤ m) : subringInProof_57 p m = primrecGtUnpair_2 i (dNotMemAdjoin m i) (dNotMemAdjoin m (i + 1)) 0 ⊔
    derivationGtGt_2 p m (((Finset.Ico 2 (m + 3)).erase (dNotMemAdjoin m i)).erase (dNotMemAdjoin m (i + 1))) := by
  rw [subringInProof_57, submoduleSubfieldIdentity_13 (a := i + 2) (by simp; omega), submoduleSubfieldEqAevalIdentity (by omega), subringEqAevalIdentity, dNotMemAdjoin, ite_eq_left hi, sup_assoc]
  congr 1
  rcases hi.lt_or_eq with hi | rfl
  · rw [dNotMemAdjoin, ite_eq_left (by omega), submoduleSubfieldIdentity_13 (a := i + 1 + 2) (by simp; omega), submoduleSubfieldEqAevalIdentity (by omega)]
  · rw [dNotMemAdjoin, ite_eq_right (by omega), Finset.erase_eq_of_notMem (a := 1) (by simp),
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (i + 1))), ZMod.natCast_self, zero_smul, aevalIdentity_2, Submodule.span_zero_singleton,
      bot_sup_eq]

omit [Fact p.Prime] in
private theorem disjointAevalIdentity {v : VectorModPow p m} (hvImpl : v 0 = 1) {N : subringInProof_5 p m} (hN : N ≤ hyp 1 0) : Disjoint (aevalIdentity_2 v) N := by
  refine Submodule.disjoint_def.2 fun w hw hw' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have : c = 0 := by simpa [hvImpl] using subgroupZModIff.1 (hN hw')
  rw [this, zero_smul]

omit [Fact p.Prime] in
private theorem aevalIdentityIdentity_39 {v w : VectorModPow p m} {N : subringInProof_5 p m} (hw : w ∈ N) : aevalIdentity_2 (v + w) ⊔ N = aevalIdentity_2 v ⊔ N := by
  have key : ∀ {v w : VectorModPow p m}, w ∈ N → aevalIdentity_2 (v + w) ⊔ N ≤ aevalIdentity_2 v ⊔ N := fun hw =>
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2
      (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) hw)) le_sup_right
  refine le_antisymm (key hw) ?_
  simpa using key (v := v + w) (N.neg_mem hw)

private theorem submoduleSubfieldEqZero_6 {a b : ℕ} (h : a ≠ b) (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (t : ι → PrimeFieldClosure p) :
    smImpl χ (basisVec b : VectorModPow p m) t a = 0 := by
  simp [smImpl, Finsupp.single_eq_of_ne h]

end NameSpanChartKindData

namespace SubfieldActSubgroupZModModulesData
def subgroupRingAut (N : subringInProof_5 p m) (x : toAffinePoint_9 p m ι) : Prop :=
  AtTopCondition p (fun D i => X.pxImpl x D i ⊞₂ X.ζ N) fun _ _ => X.ζ (aevalIdentity_2 (basisVec 0)) ⊞₂ X.ζ N
variable {X} {N : subringInProof_5 p m} {x y : toAffinePoint_9 p m ι}
theorem subgroupRingAut.aevalIff : X.subgroupRingAut N (0 : toAffinePoint_9 p m ι) := AtTopCondition.of_eqImpl fun D i => by rw [aevalIdentityIdentity_18]

private theorem subgroupRingAut.shift (h : ModulesCondition N) (hN : N ≤ hyp 1 0) (hx : X.subgroupRingAut N x) (y : toAffinePoint_9 p m ι) :
    AtTopCondition p (fun D i => X.pxImpl (y + x) D i ⊞₂ X.ζ N) fun D i => X.pxImpl y D i ⊞₂ X.ζ N := by
  have e : ∀ z : toAffinePoint_9 p m ι, AtTopCondition p (fun D i => X.mvPolynomialInProof_10 y D i • (X.pxImpl z D i ⊞₂ X.ζ N))
      fun D i => X.pxImpl (y + z) D i ⊞₂ X.ζ N := fun z =>
    (AtTopCondition.of_eqImpl fun D i => by rw [subgroupInProof_17.boxIdentity, X.mvPolynomialIdentity_116 y D i h hN]).trans ((X.mvPolynomialGt_5 y z).box (.reflImpl _))
  have e₀ := e 0
  rw [add_zero] at e₀
  exact (e x).symm.trans ((AtTopCondition.smul _ (AtTopCondition.trans hx subgroupRingAut.aevalIff.symm)).trans e₀)

theorem subgroupRingAut.add (h : ModulesCondition N) (hN : N ≤ hyp 1 0) (hx : X.subgroupRingAut N x) (hy : X.subgroupRingAut N y) : X.subgroupRingAut N (x + y) :=
  (hy.shift h hN x).trans hx

theorem subgroupRingAut.existsCharZeroIsAlgClosed (h : ModulesCondition N) (hN : N ≤ hyp 1 0) (hx : X.subgroupRingAut N x) : X.subgroupRingAut N (-x) := by
  have e := hx.shift h hN (-x)
  have hzero : (-x + x : toAffinePoint_9 p m ι) = 0 := by
    ext1 r
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.zero_apply, neg_add_cancel]
  rw [hzero] at e
  exact e.symm.trans subgroupRingAut.aevalIff

variable (X)

private theorem subringSubfield_2 : X.subgroupRingAut (subringInProof_57 p m) (smImpl (1 : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (basisVec (dNotMemAdjoin m 0))) := by
  have one : smImpl (1 : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) (basisVec (dNotMemAdjoin m 0) : VectorModPow p m) = Finsupp.single 1 (basisVec 2) := by
    simpa [colIdentity, dNotMemAdjoin, MonoidAlgebra.one_def] using colIdentityEqFinsupp (p := p) (m := m) (ι := ι) 1 1 (basisVec 2)
  have mem : (basisVec 2 : VectorModPow p m) ∈ subringInProof_57 p m := by
    rw [subringInProof_57, submoduleSubfieldIdentity_13 (a := 0 + 2) (by simp), submoduleSubfieldEqAevalIdentity (by omega), pow_zero, one_smul]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have sum : ∀ v : VectorModPow p m, v 0 = 1 → X.ζ (aevalIdentity_2 v) ⊞₂ X.ζ (subringInProof_57 p m) = X.ζ (aevalIdentity_2 v ⊔ subringInProof_57 p m) := fun _ hvImpl =>
    (X.aevalIdentityIdentity_11 (.inl (Submodule.fg_span_singleton _)) (.inl (submoduleFgBiSup _)) (disjointAevalIdentity hvImpl subringBound_26)).symm
  rw [subgroupRingAut, one]
  refine ((X.subfieldGtMvPolynomial _).box (.reflImpl _)).trans (.of_eqImpl fun _ _ => ?_)
  change X.ζ (aevalIdentity_2 (basisVec 0 + (basisVec 2).erase 0)) ⊞₂ _ = _
  rw [Finsupp.erase_single_ne (by omega), sum _ (by simp), sum _ (by simp), aevalIdentityIdentity_39 mem]

section Step
variable {a b : ℕ} (s t : ι → PrimeFieldClosure p)

variable (a b) in
private def castGtDistinct (D : ℕ) (x : ι) : subgroupInProof_17 (Ω.Sub Unit) :=
  (X.gam a (basisVec b) D (t x))⁻¹ * X.gam a (basisVec b) D (s x + t x) * (X.gam a (basisVec b) D (s x))⁻¹

private theorem gamSubmoduleSubfieldEq (D : ℕ) (x : ι) (h : ModulesCondition N) (hN : N ≤ hyp 1 a) : X.castGtDistinct a b s t D x • X.ζ N = X.ζ N := by
  have inv : ∀ r, (X.gam a (basisVec b) D r)⁻¹ • X.ζ N = X.ζ N := fun r => inv_smul_eq_iff.2 (X.gamIdentity_10 _ _ _ _ h hN).symm
  rw [castGtDistinct, mul_smul, mul_smul, inv, X.gamIdentity_10 _ _ _ _ h hN, inv]

private theorem submoduleSubfieldGt_2 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) :
    AtTopCondition p (fun D x => X.castGtDistinct a b s t D x • X.pxImpl (smImpl χ (basisVec a)) D x)
      (X.pxImpl (smImpl χ (basisVec a) + -smImpl (χ * matrixInProof_73 s t) (basisVec b))) := by
  have off : ∀ (χ' : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)) {y : toAffinePoint_9 p m ι}, (∀ r, y r a = 0) → ∀ r, (smImpl χ' (basisVec b) + y : toAffinePoint_9 p m ι) r a = 0 :=
    fun χ' y hy r => by rw [Finsupp.add_apply, Finsupp.add_apply, submoduleSubfieldEqZero_6 hab, hy, add_zero]
  have h₀ : ∀ r, (0 : toAffinePoint_9 p m ι) r a = 0 := fun _ => rfl
  have h₁ := X.gamGt_4 ha χ h₀ hb hab s
  have h₂ := X.gamGt_3 ha χ (off (-(colIdentity s * χ)) h₀) hb hab (s + t)
  have h₃ := X.gamGt_4 ha χ (off (colIdentity (s + t) * χ) (off (-(colIdentity s * χ)) h₀)) hb hab t
  have e : smImpl (-(colIdentity t * χ)) (basisVec b) + (smImpl (colIdentity (s + t) * χ) (basisVec b) + (smImpl (-(colIdentity s * χ)) (basisVec b) + 0)) =
      -smImpl (χ * matrixInProof_73 s t) (basisVec b : VectorModPow p m) := by
    rw [add_zero, ← addIdentity_37, ← addIdentity_37, ← submoduleSubfieldSubfieldEq, matrixInProof_73]
    congr 1
    ring
  rw [e] at h₃
  rw [add_zero (smImpl χ (basisVec a))] at h₁
  exact (AtTopCondition.of_eqImpl fun D x => by rw [castGtDistinct, mul_smul, mul_smul]; rfl).trans
    ((AtTopCondition.smul _ ((AtTopCondition.smul _ h₁).trans h₂)).trans h₃)

private theorem matrixSubmoduleSubfield_2 (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (h : ModulesCondition N) (hN : N ≤ hyp 1 0)
    (rel : AtTopCondition p (fun D x => X.castGtDistinct a b s t D x • X.ζ N) fun _ _ => X.ζ N) {χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)}
    (hχ : X.subgroupRingAut N (smImpl χ (basisVec a))) : X.subgroupRingAut N (smImpl (χ * matrixInProof_73 s t) (basisVec b)) := by
  have hZImpl : aevalIdentity_2 (basisVec 0 : VectorModPow p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (subgroupZModIff.2 (Finsupp.single_eq_of_ne ha))
  have existsMatrixFull : X.subgroupRingAut N (smImpl χ (basisVec a) + -smImpl (χ * matrixInProof_73 s t) (basisVec b)) := by
    refine ((X.submoduleSubfieldGt_2 s t ha hb hab χ).symm.box rel.symm).trans ?_
    refine (AtTopCondition.of_eqImpl fun D x => (subgroupInProof_17.boxIdentity _ _ _).symm).trans ((AtTopCondition.smul _ hχ).trans ?_)
    refine (AtTopCondition.of_eqImpl fun D x => ?_).trans ((AtTopCondition.reflImpl _).box rel)
    rw [subgroupInProof_17.boxIdentity, X.gamSubmoduleSubfieldEq s t D x (.inl (Submodule.fg_span_singleton _)) hZImpl]
  let u : toAffinePoint_9 p m ι := smImpl χ (basisVec a)
  let v : toAffinePoint_9 p m ι := smImpl (χ * matrixInProof_73 s t) (basisVec b)
  have hs : X.subgroupRingAut N (u + -(u + -v)) :=
    hχ.add h hN (existsMatrixFull.existsCharZeroIsAlgClosed h hN)
  have heq : u + -(u + -v) = v := by
    ext1 r
    simp only [Finsupp.add_apply, Finsupp.neg_apply]
    abel
  rw [heq] at hs
  exact hs

private theorem subringGt_17 {i : ℕ} (hi : i ≤ m) (hst : ∀ x, s x + t x ≠ 0) :
    AtTopCondition p (fun D x => X.castGtDistinct (dNotMemAdjoin m i) (dNotMemAdjoin m (i + 1)) s t D x • X.ζ (subringInProof_57 p m)) fun _ _ => X.ζ (subringInProof_57 p m) := by
  have ne : dNotMemAdjoin m i ≠ dNotMemAdjoin m (i + 1) := by unfold dNotMemAdjoin; split_ifs <;> omega
  have fg : (primrecGtUnpair_2 i (dNotMemAdjoin m i) (dNotMemAdjoin m (i + 1)) 0 : subringInProof_5 p m).FG :=
    (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
  rw [subringEqIco hi, X.aevalIdentityIdentity_11 (.inl fg) (.inl (submoduleFgBiSup _)) ((Finsupp.disjoint_supported_supported (by
    simp +contextual [Set.disjoint_left])).mono (subringLeFinsupp _ _ _) (finsuppBound_19 _))]
  refine (AtTopCondition.of_eqImpl fun D x => ?_).trans ((X.gamGt_2 hi ne s t hst).box (.reflImpl _))
  rw [subgroupInProof_17.boxIdentity, X.gamSubmoduleSubfieldEq s t D x (.inl (submoduleFgBiSup _)) (finsuppMemSupportedLe (by simp)), castGtDistinct]

end Step

private theorem subringMemRange (s t : ℕ → ι → PrimeFieldClosure p) (h : ∀ j x, s j x + t j x ≠ 0) {i : ℕ} (hi : i ≤ m + 1) :
    X.subgroupRingAut (subringInProof_57 p m) (smImpl (∏ j ∈ Finset.range i, matrixInProof_73 (s j) (t j)) (basisVec (dNotMemAdjoin m i))) := by
  induction i with
  | zero => exact X.subringSubfield_2
  | succ i ih =>
    rw [Finset.prod_range_succ]
    refine X.matrixSubmoduleSubfield_2 _ _ ?_ ?_ ?_ (.inl (submoduleFgBiSup _)) subringBound_26 (X.subringGt_17 _ _ (by omega) (h i)) (ih (by omega))
    all_goals unfold dNotMemAdjoin; split_ifs <;> omega

private theorem submoduleSubfield_39 {χ : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)} (h : X.subgroupRingAut (subringInProof_57 p m) (smImpl χ (basisVec 1))) : X.subgroupRingAut ⊥ (smImpl χ (basisVec 1)) := by
  have line : ∀ l, l ≠ 0 → ∀ u ∈ hyp (1 : stableGLModPow p m) l, FinrankIdentityCondition 1 l (aevalIdentity_2 (basisVec 0 + u.erase 0)) := fun l hl u hu =>
    .inl ⟨Submodule.fg_span_singleton _, (Submodule.span_singleton_le_iff_mem _ _).2 (subgroupZModIff.2 (by
      simp [Finsupp.single_eq_of_ne hl, Finsupp.erase_ne hl, subgroupZModIff.1 hu]))⟩
  refine AtTopCondition.box ?_ (.reflImpl _)
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun D hD x => inductionOnEmpty 1 (Finset.Ico 2 (m + 3)) (j := fun l => m + 3 - l) (fun l hl => ?_)
    (fun l hl => ?_) (fun l hl => ?_) (hD x)⟩
  all_goals have hl₂ : 2 ≤ l := (Finset.mem_Ico.1 hl).1
  · omega
  · have hHyp : FinrankIdentityCondition (1 : stableGLModPow p m) l (hyp 1 0) :=
      .inr ⟨filterUpwardsEventuallyNeAtTop 1 0, subgroupZModIff.2 (Finsupp.single_eq_of_ne (by omega))⟩
    exact X.overInProof_11 (𝒩 := {N | FinrankIdentityCondition (1 : stableGLModPow p m) l N})
      (line l (by omega)) hHyp
      (fun r => subgroupZModIff.2 (submoduleSubfieldEqZero_6 (by omega) χ r)) D x
  · exact .zeta (by simpa using line l (by omega) 0 (zero_mem _))

theorem matrixSubmoduleSubfield (s t : Fin (m + 1) → ι → PrimeFieldClosure p) (h : ∀ j i, s j i + t j i ≠ 0) :
    X.subgroupRingAut ⊥ (smImpl (∏ j, matrixInProof_73 (s j) (t j)) (basisVec 1)) := by
  have e := X.subringMemRange (fun j => s (Fin.ofNat _ j)) (fun j => t (Fin.ofNat _ j)) (fun _ => h _) le_rfl
  rw [Finset.prod_range, dNotMemAdjoin, ite_eq_right (by omega)] at e
  simp only [Fin.ofNat_val_eq_self] at e
  exact X.submoduleSubfield_39 e

theorem submoduleSubfield_15 {χ χ' : monoidAlgebraColIdentity (ι → PrimeFieldClosure p)} (h : χ - χ' ∈ colLeSpan (ι → PrimeFieldClosure p) ^ (m + 1)) :
    AtTopCondition p (X.pxImpl (smImpl χ (basisVec 1))) (X.pxImpl (smImpl χ' (basisVec 1))) := by
  have adm : ModulesCondition (⊥ : subringInProof_5 p m) := .inl Submodule.fg_bot
  have fx : X.subgroupRingAut ⊥ (smImpl (χ - χ') (basisVec 1)) := by
    refine AddSubgroup.closure_induction (p := fun ψ _ => X.subgroupRingAut ⊥ (smImpl ψ (basisVec 1))) ?_ ?_ ?_ ?_ (addEqMatrix_3 m h)
    · rintro _ ⟨s, t, hst, rfl⟩
      exact X.matrixSubmoduleSubfield s t hst
    · rw [subringMvPowerSeries_3]; exact subgroupRingAut.aevalIff
    · intro ψ ψ' _ _ hψ hψ'
      rw [addIdentity_37]; exact hψ.add adm bot_le hψ'
    · intro ψ _ hψ
      rw [submoduleSubfieldSubfieldEq]; exact hψ.existsCharZeroIsAlgClosed adm bot_le
  have e := fx.shift adm bot_le (smImpl χ' (basisVec 1))
  rw [← addIdentity_37, add_sub_cancel, X.bGt.bot] at e
  simpa only [boxEqTop] using e
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules
