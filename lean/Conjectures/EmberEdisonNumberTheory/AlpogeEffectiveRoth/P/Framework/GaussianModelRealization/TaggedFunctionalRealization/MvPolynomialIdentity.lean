module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.AppIdentity

@[expose] public section

open Matrix Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
open SubmoduleSystem SubmoduleSystem.Sub

section prod
variable {I : Type} {M : I → SubmoduleSystem.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def submoduleSystemProductSubmodules_2 (S : ∀ i, (M i).Sub ι) : (SubmoduleSystem.productSubmodules M).Sub ι :=
  ⟨Submodule.comap (LinearMap.pi fun i => LinearMap.pi fun k =>
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k) (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem iffDiteEqLeft (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (submoduleSystemProductSubmodules_2 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem arithmeticActionIdentity_101 (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => arithmeticAction (∀ i, (M i).W) t x k i) = arithmeticAction (M i).W t fun k => x k i := by
  funext k
  simp [arithmeticActionEqSum]

theorem subEqBot_18 : submoduleSystemProductSubmodules_2 (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  le_bot_iff.1 fun x hx => subIff_3.2 (funext₂ fun k i => congrFun (subIff_3.1 ((iffDiteEqLeft _ x).1 hx i)) k)

theorem subEqTop_17 : submoduleSystemProductSubmodules_2 (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  top_le_iff.1 fun x _ => (iffDiteEqLeft _ x).2 fun _ => xMemSub _

theorem forallAndAndCongrGt (S T : ∀ i, (M i).Sub ι) : submoduleSystemProductSubmodules_2 (fun i => S i ⊓ T i) = submoduleSystemProductSubmodules_2 S ⊓ submoduleSystemProductSubmodules_2 T :=
  aEqB fun x => (iffDiteEqLeft _ x).trans <|
    forall_and.trans (and_congr (iffDiteEqLeft S x).symm (iffDiteEqLeft T x).symm)

theorem iffGt (S T : ∀ i, (M i).Sub ι) : submoduleSystemProductSubmodules_2 (fun i => S i ⊔ T i) = submoduleSystemProductSubmodules_2 S ⊔ submoduleSystemProductSubmodules_2 T := by
  refine aEqB fun x => (iffDiteEqLeft _ x).trans (Iff.trans ⟨fun h => ?_, ?_⟩ addIff_3.symm)
  · choose y hy z hz e using fun i => addIff_3.1 (h i)
    exact ⟨fun k i => y i k, (iffDiteEqLeft _ _).2 hy, fun k i => z i k, (iffDiteEqLeft _ _).2 hz,
      funext₂ fun k i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact addIff_3.2 ⟨_, (iffDiteEqLeft _ _).1 hy i, _, (iffDiteEqLeft _ _).1 hz i, rfl⟩

theorem diteEqLeftGt_2 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    submoduleSystemProductSubmodules_2 (fun i => (S i).map t) = (submoduleSystemProductSubmodules_2 S).map t := by
  refine aEqB fun x => (iffDiteEqLeft _ x).trans ⟨fun h => ?_, ?_⟩
  · choose y hy e using fun i => specIffTop.1 (h i)
    exact ⟨fun k i => y i k, (iffDiteEqLeft _ _).2 hy,
      funext₂ fun k i => congrFun ((arithmeticActionIdentity_101 t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (iffDiteEqLeft _ _).1 hy i, (arithmeticActionIdentity_101 t y i).symm⟩

theorem comapSubmoduleIdentity_86 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    submoduleSystemProductSubmodules_2 (fun i => (S i).comap t) = (submoduleSystemProductSubmodules_2 S).comap t :=
  aEqB fun x => (iffDiteEqLeft _ x).trans <| Iff.trans
    (forall_congr' fun i => by rw [arithmeticActionIdentity_101 t x i]; exact submoduleSystemIffArithmeticAction) (iffDiteEqLeft S (arithmeticAction _ t x)).symm

theorem unfoldUnivGt_2 (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    submoduleSystemProductSubmodules_2 (fun i => detNeZero_2 q fun j => U j i) = detNeZero_2 q fun j => submoduleSystemProductSubmodules_2 (U j) := by
  classical
  unfold detNeZero_2
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact subEqBot_18
  | insert j s _ ih =>
    simp only [Finset.sup_insert]
    rw [iffGt, ih]
    exact congrArg (· ⊔ _) (diteEqLeftGt_2 _ _)

theorem unfoldUnivGt (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    submoduleSystemProductSubmodules_2 (fun i => mvPolynomialIffEval p fun j => K j i) = mvPolynomialIffEval p fun j => submoduleSystemProductSubmodules_2 (K j) := by
  classical
  unfold mvPolynomialIffEval
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact subEqTop_17
  | insert j s _ ih =>
    simp only [Finset.inf_insert]
    rw [forallAndAndCongrGt, ih]
    exact congrArg (· ⊓ _) (comapSubmoduleIdentity_86 _ _)
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : PreorderMatrixColTagData C R)

theorem keySub {I : Type} (𝒰 : Ultrafilter I) (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → MeasuredSubmoduleSystem.{0} ℚ) (U : C → ∀ i, (M i).toSubmoduleSystem.Sub Unit) (K : R → ∀ i, (M i).toSubmoduleSystem.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (detNeZero_2 q fun j => U (a j) i) (mvPolynomialIffEval p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (PreorderSubMonotoneTagData r) := by
  obtain ⟨N, φ, -, hφ⟩ := FiniteMassSubmoduleSystem.tendstoIff_2 𝒰 M hc
  have key : ∀ (ι : Type) [Fintype ι] (S T : ∀ i, (M i).toSubmoduleSystem.Sub ι) (c : ℝ≥0∞),
      (∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = c) →
        N.rel (φ.app ι (submoduleSystemProductSubmodules_2 S)) (φ.app ι (submoduleSystemProductSubmodules_2 T)) = c := fun ι _ S T c h =>
    tendsto_nhds_unique (hφ ι S T _ _ (iffDiteEqLeft S) (iffDiteEqLeft T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (submoduleSystemProductSubmodules_2 (U a)), fun b => φ.app Unit (submoduleSystemProductSubmodules_2 (K b)),
    fun a a' h => N.strict (key _ _ _ _ ((hU a a' h).mono fun i => (M i).rel_eq_zero_of_le)),
    fun b b' h => N.strict (key _ _ _ _ ((hK b b' h).mono fun i => (M i).rel_eq_zero_of_le)), fun a b p q => ?_⟩⟩
  have := key _ _ _ _ (hN a b p q)
  rwa [unfoldUnivGt_2, unfoldUnivGt, appIdentity_30, appIdentity_24] at this

def mvPolynomialIdentity_12 (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem ultrafilterAtTop (h : ∀ (s : Finset C) (t : Finset R), Nonempty (PreorderSubMonotoneTagData (r.pull (mvPolynomialIdentity_12 s) (mvPolynomialIdentity_12 t)))) :
    Nonempty (PreorderSubMonotoneTagData r) := by
  classical
  let I := Finset C × Finset R × ℕ
  let 𝒰 : Ultrafilter I := Ultrafilter.of atTop
  have h𝒰 : ∀ i₀ : I, ∀ᶠ i in (𝒰 : Filter I), i₀ ≤ i := fun i₀ => Ultrafilter.of_le atTop (eventually_ge_atTop i₀)
  have hC : ∀ a : C, ∀ᶠ i in (𝒰 : Filter I), a ∈ i.1 := fun a =>
    (h𝒰 ({a}, ∅, 0)).mono fun i hi => hi.1 (Finset.mem_singleton_self a)
  have hR : ∀ b : R, ∀ᶠ i in (𝒰 : Filter I), b ∈ i.2.1 := fun b =>
    (h𝒰 (∅, {b}, 0)).mono fun i hi => hi.2.1 (Finset.mem_singleton_self b)
  let ρ : ∀ i : I, PreorderSubMonotoneTagData (r.pull (mvPolynomialIdentity_12 i.1) (mvPolynomialIdentity_12 i.2.1)) := fun i => (h i.1 i.2.1).some
  refine keySub r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => ?_, ?_⟩ (fun i => (ρ i).M.toMeasuredSubmoduleSystem)
    (fun a i => if h : a ∈ i.1 then (ρ i).U ⟨a, h⟩ else ⊥) (fun b i => if h : b ∈ i.2.1 then (ρ i).K ⟨b, h⟩ else ⊤)
    (fun a a' e => ?_) (fun b b' e => ?_) fun a b p q => ?_
  · exact (h𝒰 (∅, ∅, n)).mono fun i hi => hi.2.2
  · exact Set.eq_empty_of_forall_notMem fun i hi => Nat.not_succ_le_self _ (Set.mem_iInter.1 hi (i.2.2 + 1))
  · filter_upwards [hC a, hC a'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).monotoneInProof_7 e
  · filter_upwards [hR b, hR b'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).monotoneInProof_10 e
  · filter_upwards [eventually_all.2 fun j => hC (a j), eventually_all.2 fun k => hR (b k)] with i h h'
    simp only [h, h', dite_eq_left]
    exact (ρ i).rel_eq (fun j => ⟨a j, h j⟩) (fun k => ⟨b k, h' k⟩) p q

end ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
