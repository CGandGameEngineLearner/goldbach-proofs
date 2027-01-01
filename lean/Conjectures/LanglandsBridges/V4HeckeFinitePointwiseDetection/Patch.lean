import Mathlib
open Filter
set_option maxHeartbeats 400000 in
theorem HFD.patch : (by
  classical
  exact
    ∀ (A I B Ω : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
      [Countable Ω] (rat good : A → Prop) (rad : B → A → Prop) (elliptic : Prop)
      (D : Subgroup A) (J : ℕ → Subgroup A) (lab : A → Ω) (x₀ : A)
      (pt : ℕ → Ω → A) (R : I → Finset A) (C : Subring ℂ) (c : I → C)
      (d : ℕ → ℕ) (reps : ℕ → A → Finset A)
      (S : B → Finset A → Finset A) (m : ℕ → Ω → ℕ)
      (b : ∀ t i, Fin (m t i) → A),
    let avg := fun {k : Type} [Field k] (f : Ω → k) (t : ℕ) (x g : A) =>
      ∑ a∈reps t g, f (lab (x*a*g))
    (∀ (J : Type) [Preorder J] [IsDirectedOrder J] [Nonempty J]
       (k : J → Type) [∀ i, Field (k i)] (σ : ∀ i, C →+* k i),
       (∀ a : C, a ≠ 0 → ∀ᶠ i in atTop, σ i a ≠ 0) →
       ∀ (ι : Type) [Countable ι] (x : ι → ∀ i, k i),
       ∃ (T : Subring (∀ i, k i)) (π : T →+* ℂ),
       (∀ u, x u ∈ T) ∧ (∀ a : C, ∃ h : (fun i => σ i a) ∈ T, π ⟨_,h⟩ = a.val) ∧
       ∀ a b : T, (∀ᶠ i in atTop, a.val i = b.val i) → π a = π b) →
    (∀ (D₀ : Finset C) (L : Finset A) (T : Finset I)
        (N : Finset ℕ) (P : Finset B) (Y : Finset Ω),
      ∃ (k : Type) (_ : Field k) (σ : C →+* k) (f : Ω → k)
        (z : ∀ t i, Fin (m t i) → k),
        (∀ a∈D₀, a ≠ 0 → σ a ≠ 0) ∧ f (lab x₀) = 1 ∧
        (∀ a∈L, rat a → ∀ x∈L, f (lab (a*x)) = f (lab x)) ∧
        (∀ i∈T, ∀ x∈L, (∑ a∈R i, f (lab (x*a))) = σ (c i) * f (lab x)) ∧
        (∀ t∈N, ∀ x g : Fin (d t + 1) → A,
          (∀ j, x j∈L ∧ g j∈L) →
          (Matrix.of fun i j => avg f t (x i) (g j)).det = 0) ∧
        (elliptic →
          (∀ p∈P, ∀ W : Finset A, W ⊆ L → ∀ x∈W, ∀ y∈L, rad p y →
            (∑ a∈S p W, f (lab (a*y*x))) = 0) ∧
          ∀ t∈N, ∀ i∈Y, ∀ x∈L, ∀ g∈L,
            (∑ j, z t i j * avg f t (x*b t i j) g) =
              avg f t (pt t i) g * f (lab x))) →
    ∃ (f : Ω → ℂ) (z : ∀ t i, Fin (m t i) → ℂ), f (lab x₀) = 1 ∧
        (∀ a, rat a → ∀ x, f (lab (a*x)) = f (lab x)) ∧
        (∀ i, ∀ x, (∑ a∈R i, f (lab (x*a))) = (c i : ℂ) * f (lab x)) ∧
        (∀ t, ∀ x g : Fin (d t + 1) → A,
          (Matrix.of fun i j => avg f t (x i) (g j)).det = 0) ∧
        (elliptic →
          (∀ p, ∀ W : Finset A, ∀ x∈W, ∀ y, rad p y →
            (∑ a∈S p W, f (lab (a*y*x))) = 0) ∧
          ∀ t, ∀ i, ∀ x, ∀ g,
            (∑ j, z t i j * avg f t (x*b t i j) g) =
              avg f t (pt t i) g * f (lab x))) := by
  classical
  intro A I B Ω _ _ _ _ rat good rad ell D J lab x₀ pt R C c d reps S m b avg glue hyp
  let U := Finset C × Finset A × Finset I × Finset ℕ × Finset B × Finset Ω
  choose k inst σ f z h using fun u : U => hyp u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2
  letI : ∀ u : U, Field (k u) := inst
  have inj (a : C) (ha : a ≠ 0) : ∀ᶠ u in atTop, σ u a ≠ 0 := by
    filter_upwards [eventually_ge_atTop (({a},∅,∅,∅,∅,∅) : U)] with u hu
    exact (h u).1 a (hu.1 (Finset.mem_singleton_self _)) ha
  let idx := Ω ⊕ (Σ t : ℕ, Σ i : Ω, Fin (m t i))
  let vars : idx → ∀ u, k u := Sum.elim (fun i u => f u i)
    (fun q u => z u q.1 q.2.1 q.2.2)
  obtain ⟨T,π,hvar,hc,he⟩ := glue U k σ inj idx vars
  let F : Ω → T := fun i => ⟨_,hvar (.inl i)⟩
  let Z : ∀ t i, Fin (m t i) → T := fun t i j => ⟨_,hvar (.inr ⟨t,i,j⟩)⟩
  let E (u : U) : T →+* k u := (Pi.evalRingHom k u).comp T.subtype
  have transfer (a b : T) (hab : ∀ᶠ u in atTop, E u a = E u b) : π a = π b := he a b hab
  let av (t : ℕ) (x g : A) := ∑ a∈reps t g, F (lab (x*a*g))
  refine ⟨fun i => π (F i), fun t i j => π (Z t i j), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_one π]
    apply transfer
    exact Eventually.of_forall fun u => by rw [map_one]; exact (h u).2.1
  · intro a ha x
    apply transfer
    filter_upwards [eventually_ge_atTop ((∅,{a,x},∅,∅,∅,∅) : U)] with u hu
    exact (h u).2.2.1 a (hu.2.1 (by simp)) ha x (hu.2.1 (by simp))
  · intro i x
    obtain ⟨hci,hc'⟩ := hc (c i)
    rw [← hc', ← map_sum, ← map_mul]
    apply transfer
    filter_upwards [eventually_ge_atTop ((∅,{x},{i},∅,∅,∅) : U)] with u hu
    rw [map_sum,map_mul]
    exact (h u).2.2.2.1 i (hu.2.2.1 (by simp)) x (hu.2.1 (by simp))
  · intro t x g
    let M := Matrix.of fun i j => av t (x i) (g j)
    have det {L : Type} [Field L] (ψ : T →+* L) :
        ψ M.det = (Matrix.of fun i j => avg (fun s => ψ (F s)) t (x i) (g j)).det := by
      rw [RingHom.map_det]
      apply congrArg Matrix.det
      ext i j
      change ψ (av t (x i) (g j)) = ∑ a∈reps t (g j), ψ (F (lab (x i*a*g j)))
      exact map_sum _ _ _
    rw [← det π, ← map_zero π]
    apply transfer
    filter_upwards [eventually_ge_atTop ((∅,Finset.univ.image x ∪ Finset.univ.image g,∅,{t},∅,∅) : U)] with u hu
    rw [det,map_zero]
    exact (h u).2.2.2.2.1 t (hu.2.2.2.1 (by simp)) x g fun j =>
      ⟨hu.2.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ j))),
       hu.2.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ j)))⟩
  · intro hh
    constructor
    · intro p W x hx y hy
      rw [← map_sum, ← map_zero π]
      apply transfer
      filter_upwards [eventually_ge_atTop ((∅,insert y W,∅,∅,{p},∅) : U)] with u hu
      rw [map_sum,map_zero]
      exact ((h u).2.2.2.2.2 hh).1 p (hu.2.2.2.2.1 (by simp)) W
        (fun _ ha => hu.2.1 (Finset.mem_insert_of_mem ha)) x hx y (hu.2.1 (by simp)) hy
    · intro t i x g
      have hh' : π (∑ j, Z t i j * av t (x*b t i j) g) = π (av t (pt t i) g * F (lab x)) := by
        apply transfer
        filter_upwards [eventually_ge_atTop ((∅,{x,g},∅,{t},∅,{i}) : U)] with u hu
        simp only [av,map_sum,map_mul]
        exact ((h u).2.2.2.2.2 hh).2 t (hu.2.2.2.1 (by simp)) i
          (hu.2.2.2.2.2 (by simp)) x (hu.2.1 (by simp)) g (hu.2.1 (by simp))
      simpa only [avg,av,map_sum,map_mul] using hh'
