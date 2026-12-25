module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.GeneralPosition

@[expose] public section

open Matrix
noncomputable section
namespace ArithmeticProofFramework.PreorderOrderTopTheory

variable {R T W : Type} [CommRing R] [AddCommGroup W] [Module R W] (U : T → Submodule R W)
  {ι κ ν ν' μ μ' : Type} [Fintype ν] [Fintype ν']

def bindEqAdd (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) : Submodule R (ι → W) :=
  (Submodule.pi Set.univ (fun j => U (a j)) ⊓ LinearMap.ker (arithmeticAction W k)).map (arithmeticAction W p)

variable {U}

theorem arithmeticActionIff_4 {a : ν → T} {k : Matrix μ ν R} {p : Matrix ι ν R} {x : ι → W} :
    x ∈ bindEqAdd U a k p ↔ ∃ y, (∀ j, y j ∈ U (a j)) ∧ arithmeticAction W k y = 0 ∧ arithmeticAction W p y = x := by
  simp only [bindEqAdd, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, forall_const,
    LinearMap.mem_ker, and_assoc]

theorem arithmeticActionIff_7 {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    arithmeticAction W (fromRows k k') y = 0 ↔ arithmeticAction W k y = 0 ∧ arithmeticAction W k' y = 0 := by
  simp only [arithmeticActionEqElim, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]

theorem arithmeticActionIff_6 {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    arithmeticAction W (fromBlocks k 0 0 k') y = 0 ↔ arithmeticAction W k (fun j => y (.inl j)) = 0 ∧ arithmeticAction W k' (fun j => y (.inr j)) = 0 := by
  simp only [arithmeticActionEqElim_2, arithmeticActionEqZero, add_zero, zero_add, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply]

theorem elimIffArithmeticAction {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R} {x : ι → W} :
    x ∈ bindEqAdd U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      arithmeticAction W k (Sum.elim y z) = 0 ∧ arithmeticAction W p (Sum.elim y z) = x := by
  rw [arithmeticActionIff_4]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    refine ⟨y ∘ .inl, y ∘ .inr, fun j => hy (.inl j), fun j => hy (.inr j), ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨hk, hp⟩
  · rintro ⟨y, z, hy, hz, h⟩
    exact ⟨Sum.elim y z, Sum.rec hy hz, h⟩

theorem matrixEqBot_6 (a : ν → T) (k : Matrix μ ν R) : bindEqAdd U a k (0 : Matrix ι ν R) = ⊥ := by simp [bindEqAdd]

theorem aevalIdentity_55 [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    (bindEqAdd U a k p).map (arithmeticAction W t) = bindEqAdd U a k (t * p) := by
  rw [bindEqAdd, bindEqAdd, arithmeticActionIdentity_12, Submodule.map_comp]

theorem comapEqFromRows [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    bindEqAdd U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (arithmeticAction W t) = bindEqAdd U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, arithmeticActionIff_4, arithmeticActionIff_7, arithmeticActionIdentity]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, h⟩
    exact ⟨y, hy, ⟨hk, h⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, h⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, h⟩

theorem elimIdentity_77 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) :
    bindEqAdd U a k p ⊔ bindEqAdd U a' k' p' = bindEqAdd U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  simp only [Submodule.mem_sup, elimIffArithmeticAction, arithmeticActionIff_6, arithmeticActionIdentity_6, Sum.elim_inl, Sum.elim_inr]
  simp only [arithmeticActionIff_4]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩

theorem elimIdentity_70 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) : bindEqAdd U a k p ⊓ bindEqAdd U a' k' p' =
      bindEqAdd U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  simp only [Submodule.mem_inf, elimIffArithmeticAction, arithmeticActionIff_7, arithmeticActionIff_6, arithmeticActionIdentity_6, Sum.elim_inl,
    Sum.elim_inr, arithmeticActionIdentity_11, arithmeticActionEqZero, add_zero, add_neg_eq_zero]
  simp only [arithmeticActionIff_4]
  constructor
  · rintro ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e.trans e'.symm⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e'⟩, e⟩
    exact ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'.symm.trans e⟩

theorem comapEqElim [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T) (k : Matrix μ ν R)
    (p : Matrix κ ν R) (t : Matrix κ ι R) : (bindEqAdd U a k p).comap (arithmeticAction W t) =
      bindEqAdd U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t))) (fromCols 0 1) := by
  ext x
  simp only [Submodule.mem_comap, elimIffArithmeticAction, arithmeticActionIff_7, arithmeticActionIdentity_6, Sum.elim_inl,
    Sum.elim_inr, arithmeticActionIdentity_11, arithmeticActionEqZero, arithmeticActionEqEval, add_zero, zero_add, add_neg_eq_zero, h₀, Submodule.mem_top]
  simp only [arithmeticActionIff_4]
  constructor
  · rintro ⟨y, hy, hk, e⟩
    exact ⟨y, x, hy, fun _ => trivial, ⟨hk, e⟩, rfl⟩
  · rintro ⟨y, z, hy, -, ⟨hk, e⟩, rfl⟩
    exact ⟨y, hy, hk, e⟩

structure MatrixAttributeFromColsData (R T ι : Type) : Type 1 where
  {ν μ : Type}
  [fromColsInProof_4 : Fintype ν]
  [fromColsInProof_3 : Fintype μ]
  a : ν → T
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] MatrixAttributeFromColsData.fromColsInProof_4 MatrixAttributeFromColsData.fromColsInProof_3

variable (U) in
def MatrixAttributeFromColsData.val (w : MatrixAttributeFromColsData R T ι) : Submodule R (ι → W) := bindEqAdd U w.a w.k w.p

theorem rangeInProof_35 {t₀ : T} (h₀ : U t₀ = ⊤) : SubmoduleBotMemInfMemBotMemData R W fun ι => Set.range (MatrixAttributeFromColsData.val U : MatrixAttributeFromColsData R T ι → _) where
  bot_mem ι _ := ⟨⟨(Empty.elim : Empty → T), (0 : Matrix Empty Empty R), 0⟩, matrixEqBot_6 _ _⟩
  inf_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (elimIdentity_70 w.a w'.a w.k w'.k w.p w'.p).symm⟩
  sup_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (elimIdentity_77 w.a w'.a w.k w'.k w.p w'.p).symm⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (aevalIdentity_55 w.a w.k w.p t).symm⟩
  aMemComap := by
    classical
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (comapEqElim h₀ w.a w.k w.p t).symm⟩

theorem matrixEqLinearMap_2 (a : ν → T) (t : Matrix κ ν R) : bindEqAdd U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  refine le_antisymm (fun x hx => ?_) (iSup_le fun i => ?_)
  · obtain ⟨y, hy, -, rfl⟩ := arithmeticActionIff_4.1 hx
    have : arithmeticAction W t y = ∑ i, (LinearMap.pi fun k => t k i • LinearMap.id : W →ₗ[R] κ → W) (y i) := by
      funext k
      simp [arithmeticActionEqSum]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨y i, hy i, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine arithmeticActionIff_4.2 ⟨Pi.single i u, fun j => ?_, arithmeticActionEqZero _, ?_⟩
    · by_cases h : j = i
      · rwa [h, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]
        exact Submodule.zero_mem _
    · funext k
      simp [arithmeticActionEqSum, Pi.single_apply]

end ArithmeticProofFramework.PreorderOrderTopTheory
