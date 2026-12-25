module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.LiftingModels.FinsuppSingleEqSubmoduleZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

namespace IsDenseAtTopTheory

theorem powBoundInProof_21 : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem zModIdentity_26 (n : ℕ) (hn : n < p) : digitAt p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [digitAt, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one]

theorem zModEqC (c : ZMod p) : digitAt p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [zModIdentity_26 _ (ZMod.val_lt c), ZMod.natCast_zmod_val]

theorem zModEqFinsupp (l : ℕ) : reduceModP (basisVec l : VectorModPow p j) = Finsupp.single l 1 := by
  have one : digitAt p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    simpa using zModIdentity_26 (j := j) 1 (Fact.out : p.Prime).one_lt
  rw [reduceModP, Finsupp.mapRange_single, one]

theorem zModIdentity_4 (a b : VectorModPow p j) : reduceModP (a + b) = reduceModP a + reduceModP b :=
  Finsupp.ext fun l => zModIdentity_5 (a l) (b l)

theorem zModIdentity_11 (c : ZMod (p ^ (j + 1))) (a : VectorModPow p j) : reduceModP (c • a) = digitAt p 0 c • reduceModP a :=
  Finsupp.ext fun l => zModIdentity_6 c (a l)

theorem zModEqD (d : FpSpace p) : ∃ a : VectorModPow p j, reduceModP a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => zModEqC (d l)⟩

theorem filterIdentity_2 (g : stableGLModPow p j) : ∃ c : eventuallyFixingGL p, ∀ a, c.1 (reduceModP a) = reduceModP (g.1 a) :=
  let ⟨b, _, hb, _⟩ := subgroupIdentity (p := p) (n := j)
  ⟨⟨(b g).1, (b g).2⟩, hb g⟩

omit [Fact p.Prime] in
theorem finrankLeTotalDegree (l : ℕ) : column (1 : stableGLModPow p j) l = basisVec l := rfl

theorem zModNeZero (g : stableGLModPow p j) (i : ℕ) : reduceModP (column g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := filterIdentity_2 g
  rw [← hc, zModEqFinsupp]
  simp

theorem linearIndependentZMod_2 {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : FpSpace p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e₁ := DFunLike.congr_fun e i
  have e₂ := DFunLike.congr_fun e i'
  simp [h, h.symm] at e₁ e₂
  exact ⟨e₁, e₂⟩

theorem finrankIdentityIdentity_4 {i : ℕ} {a : VectorModPow p j} (ha : ¬ IsSupportedBelow p i (reduceModP a)) :
    ∃ g : stableGLModPow p j, column g i = a ∧ ∀ l < i, column g l = basisVec l := by
  have ind : LinearIndependent (ZMod p) fun l : Fin (i + 1) =>
      reduceModP ((Fin.snoc (fun l : Fin i => basisVec l) a : Fin (i + 1) → VectorModPow p j) l) := by
    have e := Fin.comp_snoc (reduceModP : VectorModPow p j → FpSpace p) (fun l : Fin i => basisVec l) a
    rw [← Function.comp_def reduceModP, e, linearIndependent_finSnoc]
    simp only [Function.comp_def, zModEqFinsupp]
    refine ⟨(Finsupp.basisSingleOne (R := ZMod p)).linearIndependent.comp Fin.val Fin.val_injective, fun h => ha ?_⟩
    have le : Submodule.span (ZMod p) (Set.range fun l : Fin i => (Finsupp.single l 1 : FpSpace p)) ≤ coordSubspace p i := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact Finsupp.single_mem_supported _ _ (by simp)
    exact Finset.coe_subset.1 (le h)
  obtain ⟨g, hg⟩ := derivationIdentity _ ind Fin.valEmbedding
  exact ⟨g, by simpa using hg (Fin.last i), fun l hl =>
    (hg (Fin.castSucc ⟨l, hl⟩)).trans (by rw [Fin.snoc_castSucc])⟩

theorem iffInfty {d : FpSpace p} : IsSupportedBelow p 0 d ↔ d = 0 := by simp [IsSupportedBelow]

theorem dNeZero_2 {i : ℕ} {d : FpSpace p} (h : ¬ IsSupportedBelow p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [IsSupportedBelow])

theorem finrankIdentityEqA {a : VectorModPow p j} (ha : reduceModP a ≠ 0) : ∃ g : stableGLModPow p j, column g 0 = a :=
  (finrankIdentityIdentity_4 (i := 0) (by rwa [iffInfty])).imp fun _ h => h.1

theorem supportSubsetRange_2 {R : Type} [Zero R] (a : ℕ →₀ R) : ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  (eventually_gt_atTop (a.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)

theorem submoduleBound_37 {d : FpSpace p} {n : ℕ} (h : d.support ⊆ Finset.range n) : Submodule.span (ZMod p) {d} ≤ coordSubspace p n := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact Finset.coe_subset.2 h

theorem submoduleBound_6 (d : FpSpace p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ coordSubspace p n :=
  (supportSubsetRange_2 d).mono fun _ => submoduleBound_37

theorem isHomogeneousIffClosure {d : FpSpace p} (hd : d ≠ 0) : ∃ φ : FpDual p, IsNonzeroFinitelySupported p φ ∧ φ d ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  refine ⟨Finsupp.lapply i, ⟨fun e => hi ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩, hi⟩
  · exact DFunLike.congr_fun e d
  · simp [e, hn.ne']

theorem finsuppLapply_2 (i : ℕ) : IsNonzeroFinitelySupported p (Finsupp.lapply i) := by
  refine ⟨fun e => ?_, (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
  simpa using DFunLike.congr_fun e (Finsupp.single i 1)

theorem AtTopSubgroupZModCondition.finsuppEqZero_2 {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  let ⟨n, hn⟩ := eventually_atTop.1 hφ.2
  (eventually_ge_atTop n).mono fun _ hd i hi => hn i (hd.trans hi)

theorem toLinearMapIdentity_2 {g : stableGLModPow p j} {i : ℕ} (hg : stableGL.ActsBelow g i) {c : eventuallyFixingGL p} (hc : ∀ a, c.1 (reduceModP a) = reduceModP (g.1 a))
    {φ : FpDual p} (hφ : FinsuppSingleCondition_2 p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have valuationBound_4 : ∀ d : FpSpace p, d.support ⊆ Finset.range i → φ d = 0 := fun d hd => by
    rw [← d.sum_single, map_finsuppSum]
    refine Finset.sum_eq_zero fun l hl => ?_
    beta_reduce
    rw [← Finsupp.smul_single_one, φ.map_smul, hφ l (Finset.mem_range.1 (hd hl)), smul_eq_mul, mul_zero]
  have e : φ ∘ₗ c.1.toLinearMap = φ := by
    refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_
    change φ (c.1 (Finsupp.single l 1)) = φ (Finsupp.single l 1)
    rw [← zModEqFinsupp (j := j), hc]
    rcases lt_or_ge l i with hl | hl
    · rw [valuationBound_4 (reduceModP (column g l)) (Finsupp.support_mapRange.trans (hg.2 l hl)), zModEqFinsupp, hφ l hl]
    · rw [hg.1 l hl]
  refine LinearMap.ext fun d => ?_
  simpa using (DFunLike.congr_fun e (c.1.symm d)).symm

def onePointZMod_27 (j : ℕ) : OnePoint (ZMod p) → VectorModPow p j
  | OnePoint.infty => basisVec 1
  | (s : ZMod p) => basisVec 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • basisVec 1
def onePointZMod_28 (j : ℕ) : OnePoint (ZMod p) → VectorModPow p j
  | OnePoint.infty => basisVec 0
  | (_ : ZMod p) => basisVec 1

omit [Fact p.Prime] in
theorem inftyEq (v : OnePoint (ZMod p)) : evenForm (onePointZMod_27 j v) = onePointZMod (evenForm (basisVec 0)) (evenForm (basisVec 1)) v := by
  cases v with
  | infty => rfl
  | coe s => exact (formEqSym evenEmbedding _ _).trans (by rw [mulEqMvPolynomial]; rfl)

omit [Fact p.Prime] in
theorem submoduleZModIdentity_8 (v : OnePoint (ZMod p)) : evenForm (onePointZMod_28 j v) = onePointZMod_2 (evenForm (basisVec 0)) (evenForm (basisVec 1)) v := by
  cases v <;> rfl

theorem zModEqFinsupp_3 (v : OnePoint (ZMod p)) :
    reduceModP (onePointZMod_27 j v) = onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  cases v with
  | infty => exact zModEqFinsupp 1
  | coe s => exact (zModIdentity_4 _ _).trans (by rw [zModIdentity_11, zModEqC, zModEqFinsupp, zModEqFinsupp]; rfl)

omit [Fact p.Prime] in
theorem supportSubsetRange_3 (v : OnePoint (ZMod p)) :
    (onePointZMod_27 j v).support ⊆ Finset.range 2 ∧ (onePointZMod_28 j v).support ⊆ Finset.range 2 := by
  have s : ∀ l < 2, (basisVec l : VectorModPow p j).support ⊆ Finset.range 2 := fun l hl =>
    Finsupp.support_single_subset.trans (by simpa using hl)
  cases v with
  | infty => exact ⟨s 1 one_lt_two, s 0 two_pos⟩
  | coe c =>
    exact ⟨Finsupp.support_add.trans (Finset.union_subset (s 0 two_pos) (Finsupp.support_smul.trans (s 1 one_lt_two))),
      s 1 one_lt_two⟩

theorem finrankIdentityIdentity_8 (v : OnePoint (ZMod p)) : ∃ g : stableGLModPow p j, column g 0 = onePointZMod_27 j v ∧ column g 1 = onePointZMod_28 j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (column g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (column (1 : stableGLModPow p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have ind : LinearIndependent (ZMod p) fun l : Fin 2 => reduceModP ((![onePointZMod_27 j v, onePointZMod_28 j v] : Fin 2 → VectorModPow p j) l) := by
    have e : (fun l : Fin 2 => reduceModP ((![onePointZMod_27 j v, onePointZMod_28 j v] : Fin 2 → VectorModPow p j) l)) =
        ![reduceModP (onePointZMod_27 j v), reduceModP (onePointZMod_28 j v)] := by
      ext1 l; fin_cases l <;> rfl
    rw [e, zModEqFinsupp_3]
    cases v with
    | infty => simpa [onePointZMod_9, onePointZMod_28, zModEqFinsupp] using linearIndependentZMod_2 (p := p) (one_ne_zero (α := ℕ))
    | coe s =>
      rw [LinearIndependent.pair_iff]
      intro a b e
      have e₁ := DFunLike.congr_fun e 0
      have e₂ := DFunLike.congr_fun e 1
      simp [onePointZMod_9, onePointZMod_28, zModEqFinsupp] at e₁ e₂
      exact ⟨e₁, by simpa [e₁] using e₂⟩
  obtain ⟨g, hg⟩ := derivationIdentity _ ind Fin.valEmbedding
  have h₀ : column g 0 = onePointZMod_27 j v := hg 0
  have h₁ : column g 1 = onePointZMod_28 j v := hg 1
  refine ⟨g, h₀, h₁, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, h₀, h₁, finrankLeTotalDegree]
  cases v with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    refine Submodule.ext fun x => ?_
    simp only [Submodule.mem_span_pair, onePointZMod_27, onePointZMod_28]
    constructor <;> rintro ⟨a, b, rfl⟩
    · exact ⟨a, a * s.val + b, by module⟩
    · exact ⟨a, b - a * s.val, by module⟩

end IsDenseAtTopTheory

end ArithmeticProofFramework.ResidueGeometry
