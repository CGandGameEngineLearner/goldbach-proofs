import Mathlib

def Conjectures.MolsTen.KraftAllBoolLists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => ((Conjectures.MolsTen.KraftAllBoolLists n).image (fun l => false :: l))
      ∪ ((Conjectures.MolsTen.KraftAllBoolLists n).image (fun l => true :: l))

theorem Conjectures.MolsTen.KraftPrefixCodeInequality : ∀ (ι : Type) (s : Finset ι) (c : ι → List Bool), (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ c i <+: c j) → ∑ i ∈ s, (1 / 2 : ℝ) ^ (c i).length ≤ 1 := by
  intro ι s c hprefix
  classical
  set allLists := Conjectures.MolsTen.KraftAllBoolLists with hall
  have hmem_of_length : ∀ (L : ℕ) (w : List Bool), w.length = L → w ∈ allLists L := by
    intro L
    induction L with
    | zero =>
      intro w hw
      have : w = [] := List.eq_nil_of_length_eq_zero hw
      subst this
      simp [hall, Conjectures.MolsTen.KraftAllBoolLists]
    | succ L ih =>
      intro w hw
      cases w with
      | nil => simp at hw
      | cons b t =>
        have ht : t.length = L := by simpa using hw
        have htmem := ih t ht
        cases b with
        | false =>
          simp only [hall, Conjectures.MolsTen.KraftAllBoolLists, Finset.mem_union,
            Finset.mem_image]
          exact Or.inl ⟨t, htmem, rfl⟩
        | true =>
          simp only [hall, Conjectures.MolsTen.KraftAllBoolLists, Finset.mem_union,
            Finset.mem_image]
          exact Or.inr ⟨t, htmem, rfl⟩
  have hlength_of_mem : ∀ (L : ℕ) (w : List Bool), w ∈ allLists L → w.length = L := by
    intro L
    induction L with
    | zero =>
      intro w hw
      simp only [hall, Conjectures.MolsTen.KraftAllBoolLists, Finset.mem_singleton] at hw
      rw [hw]; rfl
    | succ L ih =>
      intro w hw
      simp only [hall, Conjectures.MolsTen.KraftAllBoolLists, Finset.mem_union,
        Finset.mem_image] at hw
      rcases hw with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp [ih t ht]
  have hcard_all : ∀ L : ℕ, (allLists L).card = 2 ^ L := by
    intro L
    induction L with
    | zero => simp [hall, Conjectures.MolsTen.KraftAllBoolLists]
    | succ L ih =>
      have hdisj : Disjoint ((allLists L).image (fun l => false :: l))
          ((allLists L).image (fun l => true :: l)) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_image] at hw1 hw2
        obtain ⟨a, -, rfl⟩ := hw1
        obtain ⟨b, -, hb⟩ := hw2
        simp at hb
      have hinj : ∀ b : Bool, Function.Injective (fun l : List Bool => b :: l) := by
        intro b
        exact List.cons_injective
      calc (allLists (L + 1)).card
          = ((allLists L).image (fun l => false :: l)).card
            + ((allLists L).image (fun l => true :: l)).card := by
            simp only [hall, Conjectures.MolsTen.KraftAllBoolLists]
            exact Finset.card_union_of_disjoint hdisj
        _ = 2 ^ L + 2 ^ L := by
            rw [Finset.card_image_of_injective _ (hinj false),
              Finset.card_image_of_injective _ (hinj true), ih]
        _ = 2 ^ (L + 1) := by ring
  by_cases hs : s = ∅
  · subst hs
    simp
  · obtain ⟨i₀, hi₀⟩ : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    obtain ⟨i₁, hi₁, hmax⟩ := Finset.exists_max_image s (fun i => (c i).length) ⟨i₀, hi₀⟩
    set L := (c i₁).length with hL
    set E : ι → Finset (List Bool) :=
      fun i => (allLists (L - (c i).length)).image (fun t => c i ++ t) with hE
    have hEcard : ∀ i ∈ s, (E i).card = 2 ^ (L - (c i).length) := by
      intro i _
      simp only [hE]
      rw [Finset.card_image_of_injective]
      · exact hcard_all _
      · intro a b h
        exact List.append_inj_right h rfl
    have hEsub : ∀ i ∈ s, E i ⊆ allLists L := by
      intro i hi w hw
      simp only [hE, Finset.mem_image] at hw
      obtain ⟨t, ht, rfl⟩ := hw
      apply hmem_of_length
      rw [List.length_append, hlength_of_mem _ t ht]
      exact Nat.add_sub_cancel' (hmax i hi)
    have hcomparable : ∀ {a b w : List Bool}, a <+: w → b <+: w →
        a.length ≤ b.length → a <+: b := by
      intro a b w ha hb hle
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, hy⟩ := hb
      have htake : a = b.take a.length := by
        have h1 : (a ++ x).take a.length = a := List.take_left
        have h2 : (b ++ y).take a.length = b.take a.length :=
          List.take_append_of_le_length hle
        rw [← hy] at h1
        rw [h2] at h1
        exact h1.symm
      exact ⟨b.drop a.length, by nth_rewrite 1 [htake]; exact List.take_append_drop _ _⟩
    have hdisj : (↑s : Set ι).PairwiseDisjoint E := by
      intro i hi j hj hij
      show Disjoint (E i) (E j)
      rw [Finset.disjoint_left]
      intro w hwi hwj
      simp only [hE, Finset.mem_image] at hwi hwj
      obtain ⟨t₁, -, rfl⟩ := hwi
      obtain ⟨t₂, -, hEq⟩ := hwj
      have hpre_i : c i <+: c i ++ t₁ := ⟨t₁, rfl⟩
      have hpre_j : c j <+: c i ++ t₁ := ⟨t₂, hEq⟩
      rcases le_total (c i).length (c j).length with hle | hle
      · exact hprefix i hi j hj hij (hcomparable hpre_i hpre_j hle)
      · exact hprefix j hj i hi (Ne.symm hij) (hcomparable hpre_j hpre_i hle)
    have hcount : ∑ i ∈ s, 2 ^ (L - (c i).length) ≤ 2 ^ L := by
      calc ∑ i ∈ s, 2 ^ (L - (c i).length)
          = ∑ i ∈ s, (E i).card := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hEcard i hi]
        _ = (s.biUnion E).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (allLists L).card := by
            apply Finset.card_le_card
            intro w hw
            simp only [Finset.mem_biUnion] at hw
            obtain ⟨i, hi, hwi⟩ := hw
            exact hEsub i hi hwi
        _ = 2 ^ L := hcard_all L
    have hterm : ∀ i ∈ s, (1 / 2 : ℝ) ^ (c i).length
        = (2 ^ (L - (c i).length) : ℝ) / (2 : ℝ) ^ L := by
      intro i hi
      have hle : (c i).length ≤ L := hmax i hi
      have hpow : (2 : ℝ) ^ L = (2 : ℝ) ^ (c i).length * (2 : ℝ) ^ (L - (c i).length) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hpow]
      field_simp
      rw [one_div, inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
    calc ∑ i ∈ s, (1 / 2 : ℝ) ^ (c i).length
        = (∑ i ∈ s, (2 ^ (L - (c i).length) : ℝ)) / (2 : ℝ) ^ L := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          rw [hterm i hi]
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hcast : ((∑ i ∈ s, 2 ^ (L - (c i).length) : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
            exact_mod_cast hcount
          push_cast at hcast
          exact hcast
