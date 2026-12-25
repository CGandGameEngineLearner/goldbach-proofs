module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.IsAdaptedBasis
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.LinearEquivDilatransvection

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : stableGLModPow p j} {s s' : Finset ℕ} {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)}

namespace SupportSingleSubsetIsDenseTheory
theorem logHeightLeLog (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def idealInclusion : stableGLModPow p j →* stableGL (ZMod p) := (subgroupIdentity (p := p) (n := j)).choose
theorem idealInclusionEqZMod (g : stableGLModPow p j) (a : VectorModPow p j) : (idealInclusion g).1 (reduceModP a) = reduceModP (g.1 a) :=
  (subgroupIdentity (p := p) (n := j)).choose_spec.2.1 g a
theorem exists_liftImpl {h : stableGL (ZMod p)} (hh : stableGL.ActsBelow h d) : ∃ g : stableGLModPow p j, idealInclusion g = h ∧ stableGL.ActsBelow g d :=
  (subgroupIdentity (p := p) (n := j)).choose_spec.2.2 h d hh

theorem zModIdentity_26 (n : ℕ) : digitAt p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [digitAt, pow_zero, Nat.div_one, ZMod.val_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero))
theorem zModEqX_4 (x : ZMod p) : digitAt p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [zModIdentity_26, ZMod.natCast_zmod_val]
theorem zModIdentity_104 (a : VectorModPow p j) (l : ℕ) : reduceModP a l = digitAt p 0 (a l) := rfl
theorem zModEqFinsupp (l : ℕ) : reduceModP (basisVec l : VectorModPow p j) = Finsupp.single l 1 := by
  rw [reduceModP, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), zModIdentity_26, Nat.cast_one]
theorem zModIdentity_4 (a b : VectorModPow p j) : reduceModP (a + b) = reduceModP a + reduceModP b := Finsupp.ext fun _ => zModIdentity_5 _ _
theorem zModIdentity_11 (c : ZMod (p ^ (j + 1))) (a : VectorModPow p j) : reduceModP (c • a) = digitAt p 0 c • reduceModP a :=
  Finsupp.ext fun _ => zModIdentity_6 _ _
theorem surjectiveZMod_3 : Function.Surjective (reduceModP : VectorModPow p j → FpSpace p) := fun v =>
  ⟨v.mapRange (fun x => (x.val : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => zModEqX_4 (v l)⟩
theorem zModMemAevalIdentity {a : VectorModPow p j} (h : a.support ⊆ s) : reduceModP a ∈ aevalIdentity_2 (ZMod p) s :=
  aevalIdentityIffValuationBound.2 (Finsupp.support_mapRange.trans h)
theorem idealInclusionEqZMod_2 (g : stableGLModPow p j) (l : ℕ) : (idealInclusion g).1 (Finsupp.single l 1) = reduceModP (column g l) := by
  rw [← idealInclusionEqZMod, zModEqFinsupp]
theorem zModNeZero (g : stableGLModPow p j) (l : ℕ) : reduceModP (column g l) ≠ 0 := by
  rw [← idealInclusionEqZMod_2]
  simp
theorem subgroupSubalgebra_11 (hg : stableGL.ActsBelow g d) : stableGL.ActsBelow (idealInclusion g) d :=
  ⟨fun l hl => by rw [idealInclusionEqZMod_2, column, hg.1 l hl, zModEqFinsupp],
    fun l hl => by rw [idealInclusionEqZMod_2]; exact aevalIdentityIffValuationBound.1 (zModMemAevalIdentity (hg.2 l hl))⟩
theorem finsuppSupportedMonoLe {d d' : ℕ} (h : d ≤ d') : coordSubspace p d ≤ coordSubspace p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))

theorem subgroupIff_3 : IsAdaptedBasis g s d BsImpl ↔
    stableGL.ActsBelow g d ∧ s ⊆ Finset.range d ∧ BsImpl = (aevalIdentity_2 (ZMod p) s).map (idealInclusion g).1.toLinearMap := by
  simp only [IsAdaptedBasis, aevalIdentityEqSpan, Submodule.map_span, Set.image_image, LinearEquiv.coe_coe, idealInclusionEqZMod_2]
theorem rangeInProof_15 (hg : stableGL.ActsBelow g d) : IsAdaptedBasis g (Finset.range d) d (coordSubspace p d) :=
  subgroupIff_3.2 ⟨hg, subset_rfl, (aevalIdentityIdentity_31 (subgroupSubalgebra_11 hg)).symm⟩
theorem emptySubsetSubgroup (hg : stableGL.ActsBelow g d) : IsAdaptedBasis g ∅ d ⊥ := ⟨hg, Finset.empty_subset _, by simp⟩
theorem submoduleSpanInProof_3 (hg : stableGL.ActsBelow g d) {i : ℕ} (hi : i < d) :
    IsAdaptedBasis g {i} d (Submodule.span (ZMod p) {reduceModP (column g i)}) := ⟨hg, by simpa using hi, by simp⟩
end SupportSingleSubsetIsDenseTheory
open SupportSingleSubsetIsDenseTheory

namespace IsAdaptedBasis
theorem finrankEqCard_2 (h : IsAdaptedBasis g s d BsImpl) : Module.finrank (ZMod p) BsImpl = s.card := by
  rw [(subgroupIff_3.1 h).2.2, LinearEquiv.finrank_map_eq, finrankEqCard]
theorem mono (h : IsAdaptedBasis g s d BsImpl) {d' : ℕ} (hd : d ≤ d') : IsAdaptedBasis g s d' BsImpl :=
  ⟨subalgebraInProof_33 h.1 hd, h.2.1.trans (Finset.range_mono hd), h.2.2⟩
theorem submoduleEqTop (h : IsAdaptedBasis g s d BsImpl) (h' : IsAdaptedBasis g s' d finrankZModSubmodule) : IsAdaptedBasis g (s ∪ s') d (BsImpl ⊔ finrankZModSubmodule) := by
  refine subgroupIff_3.2 ⟨h.1, Finset.union_subset h.2.1 h'.2.1, ?_⟩
  rw [(subgroupIff_3.1 h).2.2, (subgroupIff_3.1 h').2.2, ← Submodule.map_sup, ← Finsupp.supported_union,
    ← Finset.coe_union]
theorem degreeOfLeN (h : IsAdaptedBasis g s d BsImpl) (h' : IsAdaptedBasis g s' d finrankZModSubmodule) : IsAdaptedBasis g (s ∩ s') d (BsImpl ⊓ finrankZModSubmodule) := by
  refine subgroupIff_3.2 ⟨h.1, Finset.inter_subset_left.trans h.2.1, ?_⟩
  rw [(subgroupIff_3.1 h).2.2, (subgroupIff_3.1 h').2.2, ← Submodule.map_inf _ (idealInclusion g).1.injective,
    ← Finsupp.supported_inter, ← Finset.coe_inter]
theorem move (h : IsAdaptedBasis g s d BsImpl) (hg : stableGL.ActsBelow g' d) (e : ∀ a, reduceModP a ∈ BsImpl ↔ reduceModP (g'.1 a) ∈ finrankZModSubmodule) :
    IsAdaptedBasis (g' * g) s d finrankZModSubmodule := by
  refine subgroupIff_3.2 ⟨subalgebraInProof_30 hg h.1, h.2.1, Submodule.ext fun v => ?_⟩
  obtain ⟨a, rfl⟩ := surjectiveZMod_3 (j := j) v
  obtain ⟨a, rfl⟩ := g'.1.surjective a
  rw [← e, (subgroupIff_3.1 h).2.2, ← idealInclusionEqZMod, map_mul]
  exact exists_congr fun x => and_congr_right fun _ => (idealInclusion g').1.injective.eq_iff.symm
end IsAdaptedBasis

theorem existsSubgroupZMod {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)} {d : ℕ} (h : BsImpl ≤ coordSubspace p d) (h' : finrankZModSubmodule ≤ coordSubspace p d) :
    ∃ (g : stableGLModPow p j) (s s' : Finset ℕ), IsAdaptedBasis g s d BsImpl ∧ IsAdaptedBasis g s' d finrankZModSubmodule ∧ IsAdaptedBasis g (s ∪ s') d (BsImpl ⊔ finrankZModSubmodule) ∧
      IsAdaptedBasis g (s ∩ s') d (BsImpl ⊓ finrankZModSubmodule) := by
  obtain ⟨k, s, s', hk, hs, hs', e, e'⟩ := subalgebraEqAevalIdentity h h'
  obtain ⟨g, rfl, hg⟩ := exists_liftImpl (j := j) hk
  have a := subgroupIff_3.2 ⟨hg, hs, e⟩
  have a' := subgroupIff_3.2 ⟨hg, hs', e'⟩
  exact ⟨g, s, s', a, a', a.submoduleEqTop a', a.degreeOfLeN a'⟩
theorem spanIdentity_27 {BsImpl : Submodule (ZMod p) (FpSpace p)} {d : ℕ} (h : BsImpl ≤ coordSubspace p d) :
    ∃ (g : stableGLModPow p j) (s : Finset ℕ), IsAdaptedBasis g s d BsImpl :=
  let ⟨g, s, _, a, _⟩ := existsSubgroupZMod (j := j) h h
  ⟨g, s, a⟩

namespace SupportSingleSubsetIsDenseTheory
theorem finrankIdentityEqA_2 (h : BsImpl ≤ coordSubspace p d) {a : VectorModPow p j} (ha : reduceModP a ≠ 0) (sumBound : a.support ⊆ Finset.range d) :
    ∃ (g : stableGLModPow p j) (s : Finset ℕ) (i : ℕ), IsAdaptedBasis g s d BsImpl ∧ i < d ∧ column g i = a := by
  obtain ⟨g, s, s', hs, hs', -⟩ := existsSubgroupZMod (j := j) (finrankZModSubmodule := Submodule.span (ZMod p) {reduceModP a}) h
    (Submodule.span_le.2 (Set.singleton_subset_iff.2 (zModMemAevalIdentity sumBound)))
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (hs'.finrankEqCard_2.symm.trans (finrank_span_singleton ha))
  have hi : i < d := by simpa using hs'.2.1
  have line : Submodule.span (ZMod p) {reduceModP a} = Submodule.span (ZMod p) {reduceModP (column g i)} := by simpa using hs'.2.2
  obtain ⟨v, rfl⟩ := g.1.surjective a
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (line.le (Submodule.mem_span_singleton_self _))
  have hvImpl : reduceModP v = c • Finsupp.single i 1 := (idealInclusion g).1.injective (by rw [idealInclusionEqZMod, map_smul, idealInclusionEqZMod_2, hc])
  have unit : IsUnit (1 + Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (v - basisVec i)) := by
    have : digitAt p 0 (v i) = c := by simpa [zModIdentity_104] using congrArg (· i) hvImpl
    rw [isUnitIffZMod]
    simpa [this] using fun e => ha (by rw [← hc, e, zero_smul])
  have fin : ∀ l, d ≤ l → Finsupp.lapply (R := ZMod (p ^ (j + 1))) i (basisVec l : VectorModPow p j) = 0 := fun l hl =>
    Finsupp.single_eq_of_ne (by omega)
  let k := linearEquivDilatransvection _ _ unit (eventually_atTop.2 ⟨d, fin⟩)
  have hk : stableGL.ActsBelow k d := subalgebraInProof_42 _ _ fin
    (sub_mem (aMemAevalIdentity_2 hs.1 (aevalIdentityIffValuationBound.2 sumBound)) (singleMemAevalIdentity (Finset.mem_range.2 hi)))
  have self : column (g * k) i = g.1 v := congrArg g.1 (by simp [k, addIdentity_81])
  have other : ∀ l ≠ i, column (g * k) l = column g l := fun l hl => congrArg g.1 (by
    simp [k, addIdentity_81, Finsupp.single_eq_of_ne hl.symm])
  refine ⟨g * k, s, i, ⟨subalgebraInProof_30 hs.1 hk, hs.2.1, ?_⟩, hi, self⟩
  rw [hs.2.2, Submodule.span_eq_iSup_of_singleton_spans, Submodule.span_eq_iSup_of_singleton_spans,
    iSup_image, iSup_image]
  refine iSup_congr fun l => iSup_congr fun _ => ?_
  rcases eq_or_ne l i with rfl | hl
  · rw [self, line]
  · rw [other l hl]

theorem isUnitEqFinsupp (h : IsAdaptedBasis g s d BsImpl) (h' : IsAdaptedBasis g' s' d BsImpl) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧ (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → digitAt p 0 (M α β) = 0) ∧
      ∀ α, column g' (π α) = ∑ β, M α β • column g β := by
  have card : ∀ t ⊆ Finset.range d, Fintype.card {α : Fin d // (α : ℕ) ∈ t} = t.card := fun t ht => by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun α => ⟨α.1, α.2⟩, fun l => ⟨⟨l, Finset.mem_range.1 (ht l.2)⟩, l.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e : {α : Fin d // (α : ℕ) ∈ s} ≃ {α : Fin d // (α : ℕ) ∈ s'} := Fintype.equivOfCardEq (by
    rw [card s h.2.1, card s' h'.2.1, ← h.finrankEqCard_2, ← h'.finrankEqCard_2])
  have hk := subalgebraInProof_30 (subalgebraInProof_39 h.1) h'.1
  have back : ∀ a, g.1 ((g⁻¹ * g').1 a) = g'.1 a := fun a => g.1.apply_symm_apply _
  refine ⟨e.extendSubtype, _, isUnitGtSingle hk e.extendSubtype,
    fun α => ⟨not_imp_not.1 (e.extendSubtype_not_mem α), e.extendSubtype_mem α⟩, fun α β hα hβ => ?_, fun α => ?_⟩
  · have mem : reduceModP (column g' (e.extendSubtype α)) ∈ BsImpl :=
      h'.2.2.ge (Submodule.subset_span ⟨_, e.extendSubtype_mem α hα, rfl⟩)
    obtain ⟨x, hx, ex⟩ := (subgroupIff_3.1 h).2.2.le mem
    rw [column, ← back, ← idealInclusionEqZMod] at ex
    rw [(idealInclusion g).1.injective ex] at hx
    exact Finsupp.notMem_support_iff.1 fun hm => hβ (aevalIdentityIffValuationBound.1 hx hm)
  · rw [column, ← back, aEqSingle (aevalIdentityMembership hk (singleMemAevalIdentity (Finset.mem_range.2 (e.extendSubtype α).2))), map_sum]
    simp only [map_smul, Matrix.of_apply]

theorem existsSubgroupZModFinsupp {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) : ∃ (g : stableGLModPow p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0) ∧ (∀ l ∉ t, column g l = basisVec l) ∧ column g i = basisVec i ∧
    (∀ l, (column g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ Finset.range d → IsAdaptedBasis g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ coordSubspace p d) := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, ∀ l, l ∈ t ↔ φ (Finsupp.single l 1) ≠ 0 :=
    ⟨(Finset.range d₀).filter fun l => φ (Finsupp.single l 1) ≠ 0, fun l => by
      simpa using fun h => lt_of_not_ge fun hl => h (hd₀ l hl)⟩
  obtain ⟨i, hi⟩ : ∃ i, φ (Finsupp.single i 1) ≠ 0 := by
    by_contra! h
    exact hφ.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h l))
  let c : ℕ → ZMod p := fun l => if l = i then 0 else -(φ (Finsupp.single l 1) / φ (Finsupp.single i 1))
  let ψ := Finsupp.linearCombination (ZMod (p ^ (j + 1))) fun l => ((c l).val : ZMod (p ^ (j + 1)))
  have hψ : ∀ l, ψ (basisVec l) = (c l).val := fun l => by simp [ψ]
  have zero : ∀ l ∉ t, ψ (basisVec l) = 0 := fun l hl => by simp [hψ, c, not_not.1 (mt (ht l).2 hl)]
  have self : ψ (basisVec i) = 0 := by simp [hψ, c]
  have signIdentity : ∀ d, t ⊆ Finset.range d → ∀ l, d ≤ l → ψ (basisVec l) = 0 := fun d hd l hl =>
    zero l fun h => (Finset.mem_range.1 (hd h)).not_ge hl
  let g := linearEquivDilatransvection ψ (basisVec i) (by simp [self]) (eventually_atTop.2 ⟨_, signIdentity _ t.subset_range_sup_succ⟩)
  have hg : ∀ l, column g l = basisVec l + ψ (basisVec l) • basisVec i := fun l => addIdentity_81 _ _ _
  have gi : column g i = basisVec i := by rw [hg, self, zero_smul, add_zero]
  refine ⟨g, i, t, (ht i).2 hi, ht, fun l hl => by rw [hg, zero l hl, zero_smul, add_zero], gi, fun l => ?_,
    fun d hd => ?_⟩
  · rw [hg]
    exact aevalIdentityIffValuationBound.1 (add_mem (singleMemAevalIdentity (by simp)) (Submodule.smul_mem _ _ (singleMemAevalIdentity (by simp))))
  have hinImpl : stableGL.ActsBelow g d := subalgebraInProof_42 _ _ (signIdentity d hd) (singleMemAevalIdentity (hd ((ht i).2 hi)))
  have val : ∀ x, φ ((idealInclusion g).1 x) = x i * φ (Finsupp.single i 1) := fun x => by
    refine LinearMap.congr_fun (f := φ ∘ₗ (idealInclusion g).1.toLinearMap)
      (g := (Finsupp.lapply i).smulRight (φ (Finsupp.single i 1))) (Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_) x
    change φ ((idealInclusion g).1 (Finsupp.single l 1)) = Finsupp.single l (1 : ZMod p) i • φ (Finsupp.single i 1)
    rw [idealInclusionEqZMod_2, hg, zModIdentity_4, zModIdentity_11, zModEqFinsupp, zModEqFinsupp, hψ, zModEqX_4, map_add, map_smul]
    rcases eq_or_ne l i with rfl | hl
    · simp [c]
    · simp [c, hl, hi, Finsupp.single_eq_of_ne hl.symm]
  refine subgroupIff_3.2 ⟨hinImpl, Finset.erase_subset _ _, Submodule.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := (idealInclusion g).1.surjective y
  rw [Submodule.mem_inf, LinearMap.mem_ker, val, mul_eq_zero_iff_right hi]
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨x, aevalIdentityIffValuationBound.2 (Finset.subset_erase.2 ⟨aevalIdentityIffValuationBound.1 (aMemAevalIdentity_2 (subgroupSubalgebra_11 hinImpl) h₂), ?_⟩), rfl⟩,
    fun ⟨x', hx', e⟩ => ?_⟩
  · exact Finsupp.notMem_support_iff.2 h₁
  · obtain rfl : x' = x := (idealInclusion g).1.injective e
    have := Finset.subset_erase.1 (aevalIdentityIffValuationBound.1 hx')
    exact ⟨Finsupp.notMem_support_iff.1 this.2, aevalIdentityMembership (subgroupSubalgebra_11 hinImpl) (aevalIdentityIffValuationBound.2 this.1)⟩
end SupportSingleSubsetIsDenseTheory

end ArithmeticProofFramework.ResidueGeometry
