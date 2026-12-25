module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.GradedFamily
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem iffKeyInf {J : Type} [Fintype J] {A : J → M.Sub ι} {x} : x ∈ (⨅ j, A j).1 ↔ ∀ j, x ∈ (A j).1 := by
  rw [← Finset.inf_univ_eq_iInf]
  exact infIff.trans (by simp)

theorem submoduleSystemEqSub {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    SubmoduleSystem.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub κ) (galoisConnectionSub_2 t)

theorem aEqB_9 {A B : M.Sub ι} (h : A ≤ B) (h' : rank B ≤ rank A) : A = B :=
  RealValuedLattice.aEqB_3 (L := M.Sub ι) h h'

theorem addBound_21 (s t : Matrix κ ι K) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact addIff_3.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (arithmeticActionIdentity_5 s t x).symm⟩

theorem sumLeB_2 {J : Type} (s : Finset J) (t : J → Matrix κ ι K) {A : M.Sub ι} {B : M.Sub κ}
    (h : ∀ j ∈ s, A.map (t j) ≤ B) : A.map (∑ j ∈ s, t j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (addBound_21 _ _ A).trans (sup_le (h j (Finset.mem_insert_self j s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem subInfBotEq {t : Matrix κ ι K} (ht : comap t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    rank (M := M) (A.map t) = rank A := by
  rw [rank_eq_rank_map_add_rank_inf_ker t A, ht, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem comapSubmoduleEqBot_2 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : comap t (⊥ : M.Sub ι) = ⊥ :=
  comapSubmoduleEqBot (Matrix.nonsing_inv_mul t ht.isUnit)

theorem comapSubmoduleEqA [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).comap t = A := by
  rw [algebraMapEqI, comapSubmoduleEqBot_2 ht, sup_bot_eq]

theorem comapSubmoduleIdentity_24 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.comap t = A.map t⁻¹ :=
  (comapSubmoduleIdentity (Matrix.nonsing_inv_mul t ht.isUnit) (Matrix.mul_nonsing_inv t ht.isUnit) A).symm

theorem comapSubmoduleEqA_2 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.comap t).map t = A := by
  rw [comapSubmoduleIdentity_24 ht, hIdentity, Matrix.mul_nonsing_inv t ht.isUnit, SubmoduleSystem.Sub.matrixEqS]

theorem comapSubmoduleInfCommEq {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : comap t (⊥ : M.Sub κ) = ⊥) (hJImpl : comap J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    rank B = rank (M := M) (B.map J) + rank (M := M) (B.comap t) := by
  rw [rank_eq_rank_map_add_rank_inf_ker J B, hJImpl, inf_comm, ← comapSubmoduleEqSub, subInfBotEq ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def subInProof_55 (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).comap (selImpl K (f j))

theorem iffApp {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (subInProof_55 f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 := by
  simp only [subInProof_55, iffKeyInf, comapSubmoduleIff_2]

theorem iffIffForallAndGt (A B : ∀ j, M.Sub (τ j)) :
    subInProof_55 f A ⊓ subInProof_55 f B = subInProof_55 f fun j => A j ⊓ B j :=
  aEqB fun x => by simp only [iffIff, iffApp, forall_and]

theorem iffAppLe {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ subInProof_55 f A := by
  rintro _ ⟨x, hx, rfl⟩
  exact (iffApp f).2 fun j => h j ⟨x, hx, rfl⟩

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem arithmeticActionIdentity_62 (t : Matrix κ ι K) (x : ι → M.W) :
    arithmeticAction M.W t x = ∑ j, arithmeticAction M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k
  rw [Finset.sum_apply, arithmeticActionEqSum, ← hf.sum_comp, Fintype.sum_sigma]
  rfl

theorem bBound_6 {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (subInProof_55 f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticActionIdentity_62 hf]
  exact B.1.sum_mem fun j _ => h j ⟨_, (iffApp f).1 hx j, rfl⟩

open Classical in
private theorem insertEqBot (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    rank (subInProof_55 f fun i => if i ∈ insert j s then A i else ⊥) =
      rank (A j) + rank (subInProof_55 f fun i => if i ∈ s then A i else ⊥) := by
  rw [rank_eq_rank_map_add_rank_inf_ker (selImpl K (f j))]
  congr 2
  · refine le_antisymm (comapSubmoduleIff.2 fun x hx => comapSubmoduleIff_2.2 ?_) fun y hy => ?_
    · simpa using (iffApp f).1 hx j
    · let e := Equiv.ofBijective _ hf
      let x : ι → M.W := fun i => Pi.single (M := fun i => τ i → M.W) j y (e.symm i).1 (e.symm i).2
      have hx : ∀ i, x ∘ f i = Pi.single (M := fun i => τ i → M.W) j y i := fun i => funext fun a => by
        have : e.symm (f i a) = ⟨i, a⟩ := e.symm_apply_apply ⟨i, a⟩
        simp only [x, Function.comp_apply]
        rw [this]
      refine selIff.2 ⟨x, (iffApp f).2 fun i => ?_, by rw [hx, Pi.single_eq_same]⟩
      rw [hx]
      by_cases hi : i = j
      · subst hi
        simpa using hy
      · rw [Pi.single_eq_of_ne hi]
        exact Submodule.zero_mem _
  · refine aEqB fun x => ?_
    simp only [iffIff, iffApp, comapSubmoduleIff_2]
    constructor
    · rintro ⟨h, h'⟩ i
      by_cases hi : i = j
      · subst hi
        simpa [hj] using h'
      · simpa [hi] using h i
    · intro h
      refine ⟨fun i => ?_, by simpa [hj] using h j⟩
      by_cases hi : i = j
      · subst hi
        rw [show x ∘ f i = 0 by simpa [hj] using h i]
        exact Submodule.zero_mem _
      · simpa [hi] using h i

theorem sumIdentity_34 (A : ∀ j, M.Sub (τ j)) : rank (subInProof_55 f A) = ∑ j, rank (A j) := by
  classical
  have h : ∀ s : Finset J, rank (subInProof_55 f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, rank (A j) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have : (subInProof_55 f fun i => (⊥ : M.Sub (τ i))) = ⊥ := le_bot_iff.1 fun x hx => subIff_3.2 <| funext fun i => by
        obtain ⟨p, rfl⟩ := hf.2 i
        exact congrFun (subIff_3.1 ((iffApp f).1 hx p.1)) p.2
      simp [this, FiniteMassSubmoduleSystem.rank_bot]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih]
      convert insertEqBot hf A s hj
  simpa using h Finset.univ
end Blocks

section Hom
variable {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
  (hφ : ∀ A : M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A)
include hφ

theorem appISupCongr (A : M.Sub ι) : rank (M := N) (φ.app ι A) = rank A := by
  classical
  have h : ∀ (s : Finset ι) (A : M.Sub ι), (∀ x ∈ A.1, ∀ i ∉ s, x i = 0) → rank (M := N) (φ.app ι A) = rank A := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A hA
      have : A = ⊥ := le_bot_iff.1 fun x hx => subIff_3.2 (funext fun i => hA x hx i (by simp))
      rw [this, φ.appEqBot, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot]
    | insert j s _ ih =>
      intro A hA
      rw [rank_eq_rank_map_add_rank_inf_ker (selImpl K fun _ : Unit => j) A, rank_eq_rank_map_add_rank_inf_ker (selImpl K fun _ : Unit => j) (φ.app ι A), ← φ.app_map, hφ,
        ← ih (A ⊓ _), φ.appIdentity, φ.app_comap, φ.appEqBot]
      intro x hx i hi
      by_cases hij : i = j
      · exact hij ▸ congrFun (subIff_3.1 (comapSubmoduleIff_2.1 hx.2)) ()
      · exact hA x hx.1 i (by simp [hi, hij])
  exact h Finset.univ A fun _ _ i hi => absurd (Finset.mem_univ i) hi

theorem appIdentity_7 {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) := by
  classical
  have hdir : Directed (· ≤ ·) fun s : Finset J => (s.sup A : M.Sub ι) :=
    Monotone.directed_le fun _ _ h => Finset.sup_mono h
  have h := CompleteRankLattice.monotoneDirectedEq (L := M.Sub ι) (L' := N.Sub ι) (f := φ.app ι) (fun _ _ h => φ.mono h)
    (C := 1) (fun x y _ => by simp only [subCardEq, appISupCongr φ hφ, one_mul, le_refl]) hdir
  have e : ∀ {L : Type} [CompleteLattice L] (B : J → L), ⨆ j, B j = ⨆ s : Finset J, s.sup B := fun B => by
    simp only [Finset.sup_eq_iSup]
    exact iSup_eq_iSup_finset B
  rw [e A, h, e fun j => φ.app ι (A j)]
  exact iSup_congr fun s => map_finset_sup (φ.app ι) s A
end Hom

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework
