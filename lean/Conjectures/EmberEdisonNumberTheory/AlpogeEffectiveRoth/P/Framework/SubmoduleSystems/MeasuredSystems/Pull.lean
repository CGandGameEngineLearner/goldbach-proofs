module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ElimCompMapPullTheory
open SubmoduleSystem Function Set
universe u v
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem surjectiveBound {t : Set X} (ht : t.Finite) : ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, w, hw⟩ := ht.fin_embedding
  exact ⟨n, w, w.injective, hw⟩

theorem aevalAevalEqEvalEval {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) : ∃ f : α → β, x = w ∘ f := by
  choose f hf using fun i => h (mem_range_self i)
  exact ⟨f, funext fun i => (hf i).symm⟩

theorem polynomialNeNum (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n), Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, e⟩ := surjectiveBound ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := aevalAevalEqEvalEval (x := x) (w := w) (e ▸ subset_union_left)
  obtain ⟨g, hg⟩ := aevalAevalEqEvalEval (x := y) (w := w) (e ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem comapSubmoduleEqS {f : ι → κ} (hf : Injective f) (S : M.Sub ι) : (S.comap (selImpl R f)).map (selImpl R f) = S := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.selIff.1 h
    exact Sub.comapSubmoduleIff_2.1 hx
  · have e : extend f y 0 ∘ f = y := extend_comp hf y 0
    exact Sub.selIff.2 ⟨_, Sub.comapSubmoduleIff_2.2 (e.symm ▸ h), e⟩

theorem comapSubmoduleEqSel_2 (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.comap (selImpl R (Sum.map f id))).map (selImpl R Sum.inl) = (T.map (selImpl R Sum.inl)).comap (selImpl R f) := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.selIff.1 h
    exact Sub.comapSubmoduleIff_2.2 (Sub.selIff.2 ⟨_, Sub.comapSubmoduleIff_2.1 hx, rfl⟩)
  · obtain ⟨x, hx, e⟩ := Sub.selIff.1 (Sub.comapSubmoduleIff_2.1 h)
    refine Sub.selIff.2 ⟨Sum.elim y (x ∘ Sum.inr), Sub.comapSubmoduleIff_2.2 ?_, rfl⟩
    convert hx using 1
    funext k
    cases k with
    | inl i => exact (congrFun e i).symm
    | inr j => rfl

theorem infInfComm (c : M.RealZMODCondition) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') : c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T S', inf_comm T T']
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (LinearMap.funLeft R M.W x)

theorem frameIff {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 := Iff.rfl

theorem pullIdentity_9 (z : κ → X) (f : ι → κ) (S : M.Sub ι) : pull (z ∘ f) S = pull z (S.comap (selImpl R f)) :=
  Submodule.ext fun _ => by rw [frameIff, frameIff, Sub.comapSubmoduleIff_2]; rfl

theorem pullIdentity_20 (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

theorem sLeT_5 {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) : S ≤ T := by
  intro y hy
  have e : extend z y 0 ∘ z = y := extend_comp hz y 0
  have := frameIff.1 (h (frameIff.2 (e.symm ▸ hy)))
  rwa [e] at this

def subringInProof_3 (M : SubmoduleSystem.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem subringPull {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : subringInProof_3 M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem subringInProof_3.mono {s t : Set X} {A} (h : subringInProof_3 M s A) (hst : s ⊆ t) : subringInProof_3 M t A := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := h
  exact subringPull (hx.trans hst) S

theorem subringTop (s : Set X) : subringInProof_3 M s ⊤ := ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨e, _⟩ => e.elim, rfl⟩

theorem subringInProof_3.degreeOfLeN {s : Set X} {A B} (hA : subringInProof_3 M s A) (hB : subringInProof_3 M s B) : subringInProof_3 M s (A ⊓ B) := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ, _, y, T, hy, rfl⟩ := hB
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim x y, S.directSum T, by simp [hx, hy], rfl⟩

theorem subringInf {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, subringInProof_3 M s (A j)) : subringInProof_3 M s (G.inf A) :=
  Finset.inf_induction (subringTop s) (fun _ a _ b => a.degreeOfLeN b) h

def Le (c : M.RealZMODCondition) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.RealZMODCondition} {A B C : Submodule R (X → M.W)}

theorem pullInProof_4 (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, _, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.relBound_17 (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, hAB.trans h₁, h₂, h₃⟩

theorem Le.pullInProof (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, h₁, h₂, h₃.trans hBC⟩

theorem subringInProof_3.pullOfLe {s : Set X} (h : subringInProof_3 M s A) : Le c A A := by
  obtain ⟨ι, _, x, S, -, rfl⟩ := h
  exact pullInProof_4 x (c.of_le le_rfl)

theorem subringTopUniv : Le c A ⊤ := (subringTop univ).pullOfLe.relBound_17 le_top

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := polynomialNeNum x y
  simp only [pullIdentity_9] at h₁ h₃ h₁' h₃'
  have mid := c.of_le (sLeT_5 hw (h₃.trans h₁'))
  exact ⟨_, _, w, _, _, h₁, c.trans (c.comap _ h₂) (c.trans mid (c.comap _ h₂')), h₃'⟩

theorem Le.degreeOfLeN (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, -, rfl, rfl⟩ := polynomialNeNum x y
  simp only [pullIdentity_9] at h₁ h₃ h₁' h₃'
  exact ((pullInProof_4 w (infInfComm c (c.comap _ h₂) (c.comap _ h₂'))).relBound_17 (le_inf h₁ h₁')).pullInProof
    (inf_le_inf h₃ h₃')

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) : c.le S T := by
  obtain ⟨κ, _, y, S', T', h₁, h₂, h₃⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := polynomialNeNum z y
  simp only [pullIdentity_9] at h₁ h₃
  have h := c.trans (c.of_le (sLeT_5 hw h₁)) (c.trans (c.comap _ h₂) (c.of_le (sLeT_5 hw h₃)))
  simpa only [comapSubmoduleEqS hz.of_comp] using c.map (selImpl R f) h

theorem Le.elim {s : Set X} (hC : subringInProof_3 M s C) (hA : subringInProof_3 M s A) {x : ι → X} (hx : range x ⊆ s) {y : μ → X}
    (hy : Injective y) (hysImpl : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)} (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (selImpl R Sum.inl))) A := by
  obtain ⟨α, _, a, C', ha, rfl⟩ := hC
  obtain ⟨β, _, b, A', hb, rfl⟩ := hA
  obtain ⟨n, w, hw, e⟩ := surjectiveBound (((finite_range a).union (finite_range b)).union (finite_range x))
  have hws : range w ⊆ s := e ▸ union_subset (union_subset ha hb) hx
  obtain ⟨fa, rfl⟩ := aevalAevalEqEvalEval (x := a) (w := w) (e ▸ subset_union_left.trans subset_union_left)
  obtain ⟨fb, rfl⟩ := aevalAevalEqEvalEval (x := b) (w := w) (e ▸ subset_union_right.trans subset_union_left)
  obtain ⟨f, rfl⟩ := aevalAevalEqEvalEval (x := x) (w := w) (e ▸ subset_union_right)
  have hwy : Injective (Sum.elim w y) := hw.sumElim hy fun i j h => hysImpl j (hws ⟨i, h⟩)
  have e₁ : ∀ S : M.Sub (Fin n), pull w S = pull (Sum.elim w y) (S.comap (selImpl R Sum.inl)) := fun S =>
    pullIdentity_9 (Sum.elim w y) Sum.inl S
  have e₂ : Sum.elim (w ∘ f) y = Sum.elim w y ∘ Sum.map f id := by rw [Sum.elim_comp_map]; rfl
  rw [e₂] at h
  simp only [pullIdentity_9] at h ⊢
  rw [e₁, e₁, ← pullIdentity_20] at h
  have h' := c.map (selImpl R Sum.inl) (h.congr hwy)
  rw [comapSubmoduleEqS Sum.inl_injective, inf_comm, Sub.comapSubmoduleIdentity_2, comapSubmoduleEqSel_2, inf_comm] at h'
  exact pullInProof_4 w h'

def ev (M : SubmoduleSystem.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' r ω := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm r]

theorem depIdentity_2 {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def liftInProof_4 (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R := fun i => Finsupp.single (x i) 1

theorem liftIdentity_14 {α : Type} (x : α → X) (ω : X → M.W) : ev M (liftInProof_4 R x) ω = ω ∘ x := by
  funext i; simp [depIdentity_2, liftInProof_4]

theorem arithmeticActionIdentity_61 (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (arithmeticAction (X →₀ R) t v) ω = arithmeticAction M.W t (ev M v ω) := by
  funext k; simp [depIdentity_2, arithmeticActionEqSum]

theorem addIdentity_16 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v + v') ω = ev M v ω + ev M v' ω := by
  funext i; simp [depIdentity_2]

theorem evalIdentity_16 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v - v') ω = ev M v ω - ev M v' ω := by
  funext i; simp [depIdentity_2]

theorem mvPolynomialIdentity_11 {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) : ev M (r • v) ω = r • ev M v ω := by
  funext i; simp [depIdentity_2]

theorem depEqConstantCoeff {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 := by
  funext i; simp [depIdentity_2]

theorem isUnitEqFinsupp (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = arithmeticAction (X →₀ R) V (liftInProof_4 R x) := by
  classical
  obtain ⟨n, x, hx, e⟩ := surjectiveBound (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, x, Matrix.of fun i k => v i (x k), funext fun i => Finsupp.ext fun a => ?_⟩
  simp only [arithmeticActionEqSum, liftInProof_4, Matrix.of_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases ha : a ∈ range x
  · obtain ⟨k, rfl⟩ := ha
    simp [hx.eq_iff]
  · have h0 : v i a = 0 := by
      by_contra h
      exact ha (e ▸ mem_iUnion.2 ⟨i, Finsupp.mem_support_iff.2 h⟩)
    have : ∀ k, x k ≠ a := fun k h => ha ⟨k, h⟩
    simp [h0, this]

def intermediateFieldGt {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem iffInterIdentityInterSelf {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} : ω ∈ intermediateFieldGt v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem liftEqPull {α : Type} (x : α → X) (S : M.Sub α) : intermediateFieldGt (liftInProof_4 R x) S = pull x S :=
  Submodule.ext fun ω => by rw [iffInterIdentityInterSelf, liftIdentity_14, frameIff]

theorem arithmeticActionEqComapSubmodule (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    intermediateFieldGt (arithmeticAction (X →₀ R) t v) S = intermediateFieldGt v (S.comap t) :=
  Submodule.ext fun ω => by rw [iffInterIdentityInterSelf, arithmeticActionIdentity_61, iffInterIdentityInterSelf, Sub.submoduleSystemIffArithmeticAction]

theorem pullComap (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (intermediateFieldGt v S) (intermediateFieldGt v T) := by
  obtain ⟨n, x, V, rfl⟩ := isUnitEqFinsupp v
  rw [arithmeticActionEqComapSubmodule, arithmeticActionEqComapSubmodule, liftEqPull, liftEqPull]
  exact pullInProof_4 x (c.comap V h)

end ArithmeticProofFramework.ElimCompMapPullTheory
