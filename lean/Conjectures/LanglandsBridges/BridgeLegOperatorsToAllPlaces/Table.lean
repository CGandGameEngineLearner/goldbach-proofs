import Mathlib

import Conjectures.LanglandsBridges.CuspidalExcursionCharacterAndMatchingWeilLabel
namespace GTable

open ExcLabel
variable {k Γ J P : Type} [Field k] [Group Γ] [Group J] [Group P] {n : ℕ}

def Fits (inv : ∀ l : ℕ, Set ((Fin l → J) → k))
    (ev : ∀ l : ℕ, (Fin l → Γ) → ((Fin l → J) → k) → k)
    {m : ℕ} (y : Fin m → Γ) (x : Fin m → J) : Prop :=
  ∀ f ∈ inv m, f x = ev m y f

def Good (r : J →* Matrix (Fin n) (Fin n) k) {m : ℕ} (x : Fin m → J) : Prop :=
  let R := Algebra.adjoin k (Set.range (fun i => r (x i)))
  ∀ a ∈ R, (∀ b ∈ R, Matrix.trace (a*b) = 0) → a = 0

end GTable
namespace GTable
open ExcLabel Module
variable {k Γ J P : Type} [Field k] [Group Γ] [Group J] [Group P] {n m : ℕ}
variable (r : J →* Matrix (Fin n) (Fin n) k)

noncomputable def space (x : Fin m → J) :=
  (Algebra.adjoin k (Set.range (fun i => r (x i)))).toSubmodule

lemma red_space {x : Fin m → J} (hx : Good r x) : red n (space r x) :=
  ⟨Subalgebra.one_mem _,fun _ ha _ hb => Subalgebra.mul_mem _ ha hb,hx⟩

lemma finite_span {ι V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (f : ι → V) : ∃ S : Finset ι, Submodule.span k (f '' (S : Set ι)) =
      Submodule.span k (Set.range f) := by
  classical
  obtain ⟨T,ht,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := k) (Set.range f)).mp (IsNoetherian.noetherian _)
  choose a ha using (fun t : T => ht t.property)
  let S := Finset.univ.image a
  refine ⟨S,le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) ?_⟩
  rw [e]
  apply Submodule.span_mono
  intro t h
  exact ⟨a ⟨t,h⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),ha ⟨t,h⟩⟩

def readWord {ι G : Type} [Group G] (x : ι → G) (w : List ι) := (w.map x).prod

lemma words (x : Fin m → J) :
    ∃ S : Finset (List (Fin m)), alg J n r (readWord x '' (S : Set (List (Fin m)))) =
      space r x := by
  have eq : (Submonoid.closure (Set.range (fun i => r (x i))) : Set (Matrix (Fin n) (Fin n) k)) =
      Set.range (fun w => r (readWord x w)) := by
    ext a
    constructor
    · intro h
      induction h using Submonoid.closure_induction with
      | mem a h => obtain ⟨i,rfl⟩ := h; exact ⟨[i],by simp [readWord]⟩
      | one => exact ⟨[],by simp [readWord]⟩
      | mul a b _ _ ha hb =>
        obtain ⟨u,rfl⟩ := ha
        obtain ⟨v,rfl⟩ := hb
        exact ⟨u++v,by simp [readWord]⟩
    · rintro ⟨w,rfl⟩
      induction w with
      | nil => simp [readWord]
      | cons i w ih =>
        simp only [readWord,List.map_cons,List.prod_cons,map_mul]
        exact Submonoid.mul_mem _ (Submonoid.subset_closure (Set.mem_range_self i)) ih
  obtain ⟨S,hS⟩ := finite_span (k := k) (fun w => r (readWord x w))
  refine ⟨S,?_⟩
  rw [space,Algebra.adjoin_eq_span,eq,alg,Set.image_image]
  exact hS

variable (inv : ∀ l : ℕ, Set ((Fin l → J) → k))
    (ev : ∀ l : ℕ, (Fin l → Γ) → ((Fin l → J) → k) → k)

def Wing (T : Finset Γ) (x : Γ → J) :=
  ∀ l (y : Fin l → Γ), (∀ i, y i ∈ T) → Fits inv ev y (fun i => x (y i))

def WSub := ∀ {m} {y : Fin m → Γ} {x : Fin m → J}, Fits inv ev y x →
  ∀ l (w : Fin l → List (Fin m)), Fits inv ev (fun j => ((w j).map y).prod)
    (fun j => ((w j).map x).prod)

lemma region (repr : ∀ m (y : Fin m → Γ), ∃ x : Fin m → J, Good r x ∧ Fits inv ev y x)
    (word : WSub inv ev)
    (T : Finset Γ) :
    ∃ (l : ℕ) (z : Fin l → Γ) (x : Fin l → J) (a : Γ → J),
      Good r x ∧ Fits inv ev z x ∧ Wing inv ev T a ∧ a '' (T : Set Γ) = Set.range x := by
  classical
  let l := Fintype.card T
  let e : Fin l ≃ T := (Fintype.equivFin T).symm
  let z := fun i => (e i).val
  obtain ⟨x,hx,hi⟩ := repr l z
  let a := fun g => if h : g ∈ T then x (e.symm ⟨g,h⟩) else 1
  have az (i) : a (z i) = x i := by simp [a,z]
  refine ⟨l,z,x,a,hx,hi,?_,?_⟩
  · intro d y hy
    let j := fun i => e.symm ⟨y i,hy i⟩
    have h := word hi d (fun i => [j i])
    have eq : (fun i => z (j i)) = y := by funext i; simp [z,j]
    have aa : (fun i => x (j i)) = fun i => a (y i) := by
      funext i
      rw [← az,show z (j i) = y i from congrFun eq i]
    simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,eq,aa] using h
  · ext u
    constructor
    · rintro ⟨g,hg,rfl⟩
      change g ∈ T at hg
      exact ⟨e.symm ⟨g,hg⟩,by simp [a,hg]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨z i,(e i).property,az i⟩

lemma maximum (repr : ∀ m (y : Fin m → Γ), ∃ x : Fin m → J, Good r x ∧ Fits inv ev y x) :
    ∃ (m : ℕ) (y : Fin m → Γ) (x : Fin m → J), Good r x ∧ Fits inv ev y x ∧
      ∀ (l : ℕ) (z : Fin l → Γ) (b : Fin l → J), Good r b → Fits inv ev z b →
        finrank k (space r b) ≤ finrank k (space r x) := by
  let D : Set ℕ := {d | ∃ (m : ℕ) (y : Fin m → Γ) (x : Fin m → J),
    Good r x ∧ Fits inv ev y x ∧ finrank k (space r x) = d}
  have bd : BddAbove D := by
    refine ⟨finrank k (Matrix (Fin n) (Fin n) k),?_⟩
    rintro _ ⟨m,y,x,_,_,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨a,ha,fa⟩ := repr 1 (fun _ => 1)
  obtain ⟨_,⟨m,y,x,hx,fx,rfl⟩,hm⟩ := bd.exists_isGreatest_of_nonempty
    ⟨_,1,_,a,ha,fa,rfl⟩
  exact ⟨m,y,x,hx,fx,fun l z b hb fb => hm ⟨l,z,b,hb,fb,rfl⟩⟩

def Trace1 (r : J →* Matrix (Fin n) (Fin n) k) (τ : Γ → k)
    (inv : ∀ l : ℕ, Set ((Fin l → J) → k))
    (ev : ∀ l : ℕ, (Fin l → Γ) → ((Fin l → J) → k) → k) :=
  ∀ {y : Fin 1 → Γ} {x : Fin 1 → J}, Fits inv ev y x → Matrix.trace (r (x 0)) = τ (y 0)

variable {r inv ev} {τ : Γ → k}

lemma pairs (word : WSub inv ev) (trace : Trace1 r τ inv ev)
    {T : Finset Γ} {a : Γ → J} (ht : Wing inv ev T a)
    (g : Γ) (hg : g ∈ T) (h : Γ) (hh : h ∈ T) :
    Matrix.trace (r (a g) * r (a h)) = τ (g*h) := by
  have f := ht 2 ![g,h] (by intro i; fin_cases i <;> assumption)
  simpa using trace (word f 1 (fun _ => [0,1]))

lemma mult (hr : Function.Injective r) (word : WSub inv ev) (trace : Trace1 r τ inv ev)
    {T : Finset Γ} {a : Γ → J} (ht : Wing inv ev T a)
    (hred : red n (alg J n r (a '' (T : Set Γ))))
    (g : Γ) (hg : g ∈ T) (h : Γ) (hh : h ∈ T) (hgh : g*h ∈ T) :
    a (g*h) = a g * a h := by
  have mem (x) (hx : x ∈ T) : r (a x) ∈ alg J n r (a '' (T : Set Γ)) :=
    Submodule.subset_span ⟨a x,⟨x,hx,rfl⟩,rfl⟩
  apply hr
  rw [map_mul]
  apply row_unique r T a hred (mem _ hgh) (hred.2.1 _ (mem _ hg) _ (mem _ hh))
  funext z
  change Matrix.trace (r (a (g*h)) * r (a z.val)) =
    Matrix.trace (r (a g) * r (a h) * r (a z.val))
  rw [pairs word trace ht _ hgh _ z.property]
  have f := ht 3 ![g,h,z.val] (by
    intro i
    fin_cases i
    · exact hg
    · exact hh
    · exact z.property)
  simpa [mul_assoc] using (trace (word f 1 (fun _ => [0,1,2]))).symm

lemma wide (word : WSub inv ev) (trace : Trace1 r τ inv ev)
    {y : Fin m → Γ} {x : Fin m → J} (hx : Good r x) (fx : Fits inv ev y x)
    {T : Finset Γ} {a : Γ → J} (ht : Wing inv ev T a)
    (S : Finset (List (Fin m)))
    (eq : alg J n r (readWord x '' (S : Set (List (Fin m)))) = space r x)
    (sub : ∀ w ∈ S, readWord y w ∈ T) :
    finrank k (space r x) ≤ finrank k (alg J n r (a '' (T : Set Γ))) := by
  have hred : red n (alg J n r (readWord x '' (S : Set (List (Fin m))))) :=
    eq.symm ▸ red_space r hx
  have ct (u : List (Fin m)) (hu : u ∈ S) (v : List (Fin m)) (hv : v ∈ S) :
      (r (readWord x u) * r (readWord x v)).trace =
      (r (a (readWord y u)) * r (a (readWord y v))).trace := by
    rw [pairs word trace ht _ (sub _ hu) _ (sub _ hv)]
    simpa [readWord] using trace (word fx 1 (fun _ => u++v))
  have le := row_rank r S (readWord x) (fun w => a (readWord y w)) hred ct
  rw [eq] at le
  apply le.trans
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  apply Set.image_mono
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨_,sub u hu,rfl⟩

end GTable
namespace GTable
open ExcLabel
variable {k Γ J P : Type} [Field k] [Group Γ] [Group J] [Group P] {n : ℕ}

theorem table (r : J →* Matrix (Fin n) (Fin n) k)
    (p : J →* P) (δ : Γ →* P) (τ : Γ → k)
    (inv : ∀ l : ℕ, Set ((Fin l → J) → k))
    (ev : ∀ l : ℕ, (Fin l → Γ) → ((Fin l → J) → k) → k)
    (hr : Function.Injective r)
    (repr : ∀ m (y : Fin m → Γ), ∃ x : Fin m → J, Good r x ∧ Fits inv ev y x)
    (word : ∀ {m} {y : Fin m → Γ} {x : Fin m → J}, Fits inv ev y x →
      ∀ l (w : Fin l → List (Fin m)), Fits inv ev (fun j => ((w j).map y).prod)
        (fun j => ((w j).map x).prod))
    (comp : ∀ {y : Fin 1 → Γ} {x : Fin 1 → J}, Fits inv ev y x → p (x 0) = δ (y 0))
    (trace : ∀ {y : Fin 1 → Γ} {x : Fin 1 → J}, Fits inv ev y x →
      Matrix.trace (r (x 0)) = τ (y 0)) :
    ∀ U : Finset Γ, ∃ (S : Finset Γ) (x : Γ → J), U ⊆ S ∧
      Table r p δ τ inv ev S x := by
  classical
  intro U
  obtain ⟨m,y,x,hx,fx,hm⟩ := maximum r inv ev repr
  obtain ⟨S,hs⟩ := words r x
  let T := U ∪ S.image (readWord y)
  obtain ⟨l,z,b,a,hb,fb,ht,he⟩ := region r inv ev repr word T
  have le : alg J n r (a '' (T : Set Γ)) ≤ space r b := by
    rw [he]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact Algebra.subset_adjoin (Set.mem_range_self i)
  have eq := Submodule.eq_of_le_of_finrank_le le
    ((hm l z b hb fb).trans (wide word trace hx fx ht S hs
      (fun w hw => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hw))))
  have red : red n (alg J n r (a '' (T : Set Γ))) := eq.symm ▸ red_space r hb
  exact ⟨T,a,Finset.subset_union_left,red,
    fun g hg => comp (ht 1 (fun _ => g) (fun _ => hg)),
    pairs word trace ht,mult hr word trace ht red,ht⟩

end GTable
