import Conjectures.TriangleLogSaving.Lc13.Defs

open Finset Filter
open scoped Topology
namespace LeafD

def binaryV {ι : Type} (f : Finset ι → ℝ) : Prop := ∀ T, f T = 0 ∨ f T = 1

def Sensitive {ι : Type} (f : Finset ι → ℝ) : Prop :=
  binaryV f ∧ f ∅ = 0 ∧ ∀ i : ι, f {i} = 1

theorem test_iff {m d : ℕ} :
    Test m d ↔ ∃ f : Finset (Fin m) → ℝ, Rep d f ∧ Sensitive f := by
  constructor
  · rintro ⟨a,h1,h2,h3,h4⟩
    exact ⟨_, ⟨a,h1,fun _ => rfl⟩,h2,h3,h4⟩
  · rintro ⟨f,⟨a,h1,ha⟩,h2,h3,h4⟩
    exact ⟨a,h1,fun T => by dsimp only; rw [← ha]; exact h2 T, by dsimp only; rw [← ha]; exact h3,
      fun i => by dsimp only; rw [← ha]; exact h4 i⟩

private theorem prod_01 {κ : Type} (f : κ → ℝ)
    (h : ∀ i, f i = 0 ∨ f i = 1) (A : Finset κ) :
    (∏ i ∈ A, f i) = 0 ∨ (∏ i ∈ A, f i) = 1 := by
  classical
  by_cases he : ∃ i ∈ A, f i = 0
  · obtain ⟨i,hi,e⟩ := he
    exact Or.inl (prod_eq_zero hi e)
  · exact Or.inr (prod_eq_one fun i hi => (h i).resolve_left fun e => he ⟨i,hi,e⟩)

theorem detect {ι κ : Type} [Fintype κ] (f : κ → Finset ι → ℝ)
    (h : ∀ i, binaryV (f i)) (h0 : ∀ i, f i ∅ = 0) :
    let g := fun T => 1 - ∏ i, (1 - f i T)
    binaryV g ∧ g ∅ = 0 ∧ (∀ T, (∃ i, f i T = 1) → g T = 1) := by
  dsimp only
  refine ⟨fun T => ?_,by simp [h0],?_⟩
  · have ht (i) : 1 - f i T = 0 ∨ 1 - f i T = 1 := by rcases h i T with t|t <;> simp [t]
    rcases prod_01 _ ht univ with g|g <;> simp [g]
  · rintro T ⟨i,hi⟩
    have e := prod_eq_zero (f := fun i => 1 - f i T) (mem_univ i) (by simp [hi])
    rw [e, sub_zero]

theorem eval_comp {ι : Type} {m d k : ℕ}
    (substP : ∀ (a : Finset (Fin m) → ℝ), (∀ T, a T ≠ 0 → T.card ≤ d) →
       ∀ f : Fin m → Finset ι → ℝ, (∀ i, Rep k (f i)) →
       Rep (k*d) (fun T => ∑ U : Finset (Fin m), a U * ∏ i ∈ U, f i T))
    (h : Test m d) (f : Fin m → Finset ι → ℝ)
    (hf : ∀ i, Rep k (f i)) (hb : ∀ i, binaryV (f i))
    (h0 : ∀ i, f i ∅ = 0) :
    ∃ g : Finset ι → ℝ, Rep (k*d) g ∧ binaryV g ∧ g ∅ = 0 ∧
      ∀ T, (∃! i, f i T = 1) → g T = 1 := by
  classical
  obtain ⟨a,ha,hh,hz,ho⟩ := h
  let W (T : Finset ι) := univ.filter fun i => f i T = 1
  let g (T : Finset ι) := ∑ U : Finset (Fin m), a U * ∏ i ∈ U, f i T
  have ev T : g T = ∑ U ∈ (W T).powerset, a U := by
    unfold g
    rw [← sum_subset (subset_univ ((W T).powerset)) (f := fun U => a U * ∏ i ∈ U, f i T)
      (by
        intro U _ hu
        rw [mem_powerset] at hu
        obtain ⟨i,hi,he⟩ := not_subset.mp hu
        have hne : f i T ≠ 1 := fun e => he (mem_filter.mpr ⟨mem_univ _,e⟩)
        rw [prod_eq_zero hi ((hb i T).resolve_right hne), mul_zero])]
    refine sum_congr rfl fun U hu => ?_
    rw [prod_eq_one (f := fun i => f i T) fun i hi =>
      (mem_filter.mp ((mem_powerset.mp hu) hi)).2, mul_one]
  refine ⟨g,substP a ha f hf,fun T => by rw [ev]; exact hh _,?_,?_⟩
  · rw [ev, show W ∅ = ∅ by ext; simp [W,h0]]
    exact hz
  · rintro T ⟨i,hi,hu⟩
    have eq : W T = {i} := by
      ext j
      simp only [W, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨hu j,fun he => he.symm ▸ hi⟩
    rw [ev,eq]
    exact ho i
end LeafD
