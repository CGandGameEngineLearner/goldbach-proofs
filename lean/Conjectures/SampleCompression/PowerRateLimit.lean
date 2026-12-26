import Mathlib

theorem Conjectures.SampleCompression.PowerRateLimit : (by
  classical
  let budget (X : Type) (H : Set (X → Bool)) (p : Bool) (n k : ℕ) : Prop :=
    ∃ D : Finset ((Fin n × X) × Bool) → (Fin n × X) → Bool,
      (p = true → ∀ T, ∀ i, (fun x => D T (i,x)) ∈ H) ∧
      ∀ S : Finset ((Fin n × X) × Bool),
        (∃ h : Fin n → X → Bool, (∀ i, h i ∈ H) ∧
          ∀ i x b, ((i,x),b) ∈ S → h i x = b) →
        ∃ T : Finset ((Fin n × X) × Bool), T ⊆ S ∧ T.card ≤ k ∧
          ∀ y b, (y,b) ∈ S → D T y = b
  let optimal (X : Type) (H : Set (X → Bool)) (p : Bool) (k : ℕ → ℕ) : Prop :=
    ∀ n, budget X H p n (k n) ∧ ∀ a, budget X H p n a → k n ≤ a
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)), H.Nonempty →
    ∀ p : Bool, ∃ k : ℕ → ℕ, optimal X H p k ∧
      (∀ m n, k (m+n) ≤ k m + k n) ∧
      ∃ r : ℝ, IsGLB {v : ℝ | ∃ n : ℕ, 0 < n ∧ v = (k n : ℝ) / n} r ∧
        Filter.Tendsto (fun n : ℕ => (k n : ℝ) / n) Filter.atTop (nhds r)) := by
  classical
  intro budget optimal X _ H ⟨h₀, hh₀⟩ p
  have h_ex : ∀ n : ℕ, ∃ a : ℕ,
      ∃ D : Finset ((Fin n × X) × Bool) → (Fin n × X) → Bool,
        (p = true → ∀ T, ∀ i, (fun x => D T (i, x)) ∈ H) ∧
        ∀ S : Finset ((Fin n × X) × Bool),
          (∃ h : Fin n → X → Bool, (∀ i, h i ∈ H) ∧
            ∀ i x b, ((i, x), b) ∈ S → h i x = b) →
          ∃ T : Finset ((Fin n × X) × Bool), T ⊆ S ∧ T.card ≤ a ∧
            ∀ y b, (y, b) ∈ S → D T y = b := by
    intro n
    refine ⟨Fintype.card (Fin n × X), ?_⟩
    let D : Finset ((Fin n × X) × Bool) → (Fin n × X) → Bool := fun T y =>
      if hT : ∃ h : Fin n → X → Bool, (∀ i, h i ∈ H) ∧
          ∀ i x b, ((i, x), b) ∈ T → h i x = b
      then Classical.choose hT y.1 y.2
      else h₀ y.2
    refine ⟨D, ?_, ?_⟩
    · intro _ T i
      dsimp [D]
      split_ifs with hT
      · exact (Classical.choose_spec hT).1 i
      · exact hh₀
    · intro S hS
      refine ⟨S, Finset.Subset.rfl, ?_, ?_⟩
      · rcases hS with ⟨h, _, hh⟩
        have hinj : Set.InjOn Prod.fst (S : Set ((Fin n × X) × Bool)) := by
          intro ⟨⟨i₁, x₁⟩, b₁⟩ h₁ ⟨⟨i₂, x₂⟩, b₂⟩ h₂ heq
          simp only at heq
          have hi : i₁ = i₂ := congrArg Prod.fst heq
          have hx : x₁ = x₂ := congrArg Prod.snd heq
          subst hi hx
          have hb₁ := hh i₁ x₁ b₁ h₁
          have hb₂ := hh i₁ x₁ b₂ h₂
          simp [hb₁.symm.trans hb₂]
        calc S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card (Fin n × X) := rfl
      · intro y b hy
        dsimp [D]
        rw [dite_eq_left hS]
        exact (Classical.choose_spec hS).2 y.1 y.2 b hy
  let k : ℕ → ℕ := fun n => Nat.find (h_ex n)
  have hk_spec : ∀ n, ∃ D : Finset ((Fin n × X) × Bool) → (Fin n × X) → Bool,
      (p = true → ∀ T, ∀ i, (fun x => D T (i, x)) ∈ H) ∧
      ∀ S : Finset ((Fin n × X) × Bool),
        (∃ h : Fin n → X → Bool, (∀ i, h i ∈ H) ∧
          ∀ i x b, ((i, x), b) ∈ S → h i x = b) →
        ∃ T : Finset ((Fin n × X) × Bool), T ⊆ S ∧ T.card ≤ k n ∧
          ∀ y b, (y, b) ∈ S → D T y = b :=
    fun n => Nat.find_spec (h_ex n)
  have hk_min : ∀ n a,
      (∃ D : Finset ((Fin n × X) × Bool) → (Fin n × X) → Bool,
        (p = true → ∀ T, ∀ i, (fun x => D T (i, x)) ∈ H) ∧
        ∀ S : Finset ((Fin n × X) × Bool),
          (∃ h : Fin n → X → Bool, (∀ i, h i ∈ H) ∧
            ∀ i x b, ((i, x), b) ∈ S → h i x = b) →
          ∃ T : Finset ((Fin n × X) × Bool), T ⊆ S ∧ T.card ≤ a ∧
            ∀ y b, (y, b) ∈ S → D T y = b) →
      k n ≤ a :=
    fun n a ha => Nat.find_min' (h_ex n) ha
  have hk_sub : ∀ m n, k (m + n) ≤ k m + k n := by
    intro m n
    apply hk_min
    obtain ⟨D₁, hD₁p, hD₁c⟩ := hk_spec m
    obtain ⟨D₂, hD₂p, hD₂c⟩ := hk_spec n
    let leftT : Finset ((Fin (m + n) × X) × Bool) → Finset ((Fin m × X) × Bool) :=
      fun T => Finset.univ.filter (fun t => ((Fin.castAdd n t.1.1, t.1.2), t.2) ∈ T)
    let rightT : Finset ((Fin (m + n) × X) × Bool) → Finset ((Fin n × X) × Bool) :=
      fun T => Finset.univ.filter (fun t => ((Fin.natAdd m t.1.1, t.1.2), t.2) ∈ T)
    let mapL : (Fin m × X) × Bool → (Fin (m + n) × X) × Bool :=
      fun t => ((Fin.castAdd n t.1.1, t.1.2), t.2)
    let mapR : (Fin n × X) × Bool → (Fin (m + n) × X) × Bool :=
      fun t => ((Fin.natAdd m t.1.1, t.1.2), t.2)
    let D : Finset ((Fin (m + n) × X) × Bool) → (Fin (m + n) × X) → Bool := fun T y =>
      if h : y.1.val < m then
        D₁ (leftT T) (⟨y.1.val, h⟩, y.2)
      else
        D₂ (rightT T) (⟨y.1.val - m, by omega⟩, y.2)
    refine ⟨D, ?_, ?_⟩
    · intro hp T i
      dsimp [D]
      split_ifs with h
      · exact hD₁p hp (leftT T) ⟨i.val, h⟩
      · exact hD₂p hp (rightT T) ⟨i.val - m, by omega⟩
    · intro S ⟨h, hhH, hhS⟩
      have hS₁ : ∃ h₁ : Fin m → X → Bool, (∀ i, h₁ i ∈ H) ∧
          ∀ i x b, ((i, x), b) ∈ leftT S → h₁ i x = b := by
        refine ⟨fun i x => h (Fin.castAdd n i) x, fun i => hhH _, ?_⟩
        intro i x b hmem
        simp only [leftT, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hhS _ x b hmem
      have hS₂ : ∃ h₂ : Fin n → X → Bool, (∀ j, h₂ j ∈ H) ∧
          ∀ j x b, ((j, x), b) ∈ rightT S → h₂ j x = b := by
        refine ⟨fun j x => h (Fin.natAdd m j) x, fun j => hhH _, ?_⟩
        intro j x b hmem
        simp only [rightT, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hhS _ x b hmem
      obtain ⟨T₁, hT₁sub, hT₁card, hT₁eq⟩ := hD₁c (leftT S) hS₁
      obtain ⟨T₂, hT₂sub, hT₂card, hT₂eq⟩ := hD₂c (rightT S) hS₂
      let T := T₁.image mapL ∪ T₂.image mapR
      have hleft_eq : leftT T = T₁ := by
        ext ⟨⟨i, x⟩, b⟩
        simp only [leftT, T, mapL, mapR, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_image, Prod.mk.injEq, Fin.ext_iff, Fin.val_castAdd,
          Fin.val_natAdd]
        constructor
        · rintro (⟨⟨⟨i', x'⟩, b'⟩, ht, ⟨hi, hx⟩, hb⟩ | ⟨⟨⟨j', x'⟩, b'⟩, _, ⟨hi, _⟩, _⟩)
          · have : i' = i := Fin.ext hi
            subst this hx hb; exact ht
          · omega
        · intro ht
          exact Or.inl ⟨((i, x), b), ht, ⟨rfl, rfl⟩, rfl⟩
      have hright_eq : rightT T = T₂ := by
        ext ⟨⟨j, x⟩, b⟩
        simp only [rightT, T, mapL, mapR, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_image, Prod.mk.injEq, Fin.ext_iff, Fin.val_castAdd,
          Fin.val_natAdd]
        constructor
        · rintro (⟨⟨⟨i', x'⟩, b'⟩, _, ⟨hj, _⟩, _⟩ | ⟨⟨⟨j', x'⟩, b'⟩, ht, ⟨hj, hx⟩, hb⟩)
          · omega
          · have : j' = j := Fin.ext (Nat.add_left_cancel hj)
            subst this hx hb; exact ht
        · intro ht
          exact Or.inr ⟨((j, x), b), ht, ⟨rfl, rfl⟩, rfl⟩
      refine ⟨T, ?_, ?_, ?_⟩
      · refine Finset.union_subset ?_ ?_
        · intro z hz
          rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
          have := hT₁sub ht
          simp only [leftT, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
        · intro z hz
          rcases Finset.mem_image.mp hz with ⟨t, ht, rfl⟩
          have := hT₂sub ht
          simp only [rightT, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
      · calc T.card ≤ (T₁.image mapL).card + (T₂.image mapR).card := Finset.card_union_le _ _
          _ ≤ T₁.card + T₂.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ ≤ k m + k n := Nat.add_le_add hT₁card hT₂card
      · intro ⟨i, x⟩ b hmem
        dsimp [D]
        split_ifs with hlt
        · rw [hleft_eq]
          apply hT₁eq
          simp only [leftT, Finset.mem_filter, Finset.mem_univ, true_and]
          have hfin : Fin.castAdd n ⟨i.val, hlt⟩ = i := Fin.ext rfl
          rw [hfin]
          exact hmem
        · rw [hright_eq]
          apply hT₂eq
          simp only [rightT, Finset.mem_filter, Finset.mem_univ, true_and]
          have hfin : Fin.natAdd m ⟨i.val - m, by omega⟩ = i := Fin.ext (by simp; omega)
          rw [hfin]
          exact hmem
  have hsub : Subadditive (fun n : ℕ => (k n : ℝ)) := by
    intro m n
    dsimp only
    exact_mod_cast hk_sub m n
  have hbdd : BddBelow (Set.range (fun n : ℕ => (k n : ℝ) / n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    positivity
  refine ⟨k, fun n => ⟨hk_spec n, hk_min n⟩, hk_sub, hsub.lim, ?_, hsub.tendsto_lim hbdd⟩
  have hset_eq : {v : ℝ | ∃ n : ℕ, 0 < n ∧ v = (k n : ℝ) / n} =
      (fun n : ℕ => (k n : ℝ) / n) '' Set.Ici 1 := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Ici]
    constructor
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩
  rw [hset_eq]
  unfold Subadditive.lim
  apply isGLB_csInf
  · exact ⟨(k 1 : ℝ) / 1, 1, Nat.le_refl 1, rfl⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    positivity
