import Mathlib

theorem Conjectures.MolsTen.IntercalateSwitchLatin : ∀ (ι : Type) [DecidableEq ι] (X : ι → ι → ι) (r₁ r₂ c₁ c₂ a b : ι), (∀ r c c' : ι, X r c = X r c' → c = c') → (∀ r r' c : ι, X r c = X r' c → r = r') → r₁ ≠ r₂ → c₁ ≠ c₂ → X r₁ c₁ = a → X r₁ c₂ = b → X r₂ c₁ = b → X r₂ c₂ = a → ∃ X' : ι → ι → ι, (∀ r c : ι, r ≠ r₁ → r ≠ r₂ → X' r c = X r c) ∧ X' r₁ c₁ = b ∧ X' r₁ c₂ = a ∧ X' r₂ c₁ = a ∧ X' r₂ c₂ = b ∧ (∀ r c c' : ι, X' r c = X' r c' → c = c') ∧ (∀ r r' c : ι, X' r c = X' r' c → r = r') := by
  intro ι _ X r₁ r₂ c₁ c₂ a b hXr hXc hr hc h11 h12 h21 h22
  have hab : a ≠ b := by
    intro h
    apply hc
    apply hXr r₁ c₁ c₂
    rw [h11, h12, h]
  set τ : ι → ι := fun s => if s = a then b else if s = b then a else s with hτdef
  have hτa : τ a = b := if_pos rfl
  have hτb : τ b = a := by
    show (if b = a then b else if b = b then a else b) = a
    rw [if_neg (Ne.symm hab), if_pos rfl]
  have hτfix : ∀ s : ι, s ≠ a → s ≠ b → τ s = s := by
    intro s hsa hsb
    show (if s = a then b else if s = b then a else s) = s
    rw [if_neg hsa, if_neg hsb]
  have hτinj : ∀ s t : ι, τ s = τ t → s = t := by
    intro s t h
    by_cases hsa : s = a
    · rw [hsa, hτa] at h
      by_cases hta : t = a
      · rw [hsa, hta]
      · by_cases htb : t = b
        · rw [htb, hτb] at h
          exact absurd h.symm hab
        · rw [hτfix t hta htb] at h
          exact absurd h.symm htb
    · by_cases hsb : s = b
      · rw [hsb, hτb] at h
        by_cases hta : t = a
        · rw [hta, hτa] at h
          exact absurd h hab
        · by_cases htb : t = b
          · rw [hsb, htb]
          · rw [hτfix t hta htb] at h
            exact absurd h.symm hta
      · rw [hτfix s hsa hsb] at h
        by_cases hta : t = a
        · rw [hta, hτa] at h
          exact absurd h hsb
        · by_cases htb : t = b
          · rw [htb, hτb] at h
            exact absurd h hsa
          · rw [hτfix t hta htb] at h
            exact h
  have hτmem : ∀ s : ι, s = a ∨ s = b → τ s = a ∨ τ s = b := by
    intro s hs
    rcases hs with hs | hs
    · rw [hs]
      exact Or.inr hτa
    · rw [hs]
      exact Or.inl hτb
  set X' : ι → ι → ι :=
    fun r c => if r = r₁ ∨ r = r₂ then τ (X r c) else X r c with hX'def
  have hX'in : ∀ r c : ι, r = r₁ ∨ r = r₂ → X' r c = τ (X r c) := by
    intro r c h
    show (if r = r₁ ∨ r = r₂ then τ (X r c) else X r c) = τ (X r c)
    rw [if_pos h]
  have hX'out : ∀ r c : ι, r ≠ r₁ → r ≠ r₂ → X' r c = X r c := by
    intro r c h1 h2
    show (if r = r₁ ∨ r = r₂ then τ (X r c) else X r c) = X r c
    rw [if_neg (by push Not; exact ⟨h1, h2⟩)]
  have hcol_of_mem : ∀ r c : ι, (r = r₁ ∨ r = r₂) →
      (X r c = a ∨ X r c = b) → c = c₁ ∨ c = c₂ := by
    intro r c hrr hmem
    rcases hrr with hrr | hrr
    · rw [hrr] at hmem
      rcases hmem with h | h
      · left
        apply hXr r₁ c c₁
        rw [h, h11]
      · right
        apply hXr r₁ c c₂
        rw [h, h12]
    · rw [hrr] at hmem
      rcases hmem with h | h
      · right
        apply hXr r₂ c c₂
        rw [h, h22]
      · left
        apply hXr r₂ c c₁
        rw [h, h21]
  have hnotmem_out : ∀ s c : ι, s ≠ r₁ → s ≠ r₂ →
      (c = c₁ ∨ c = c₂) → X s c ≠ a ∧ X s c ≠ b := by
    intro s c hs1 hs2 hcc
    constructor
    · intro h
      rcases hcc with hcc | hcc
      · apply hs1
        apply hXc s r₁ c
        rw [h, hcc, h11]
      · apply hs2
        apply hXc s r₂ c
        rw [h, hcc, h22]
    · intro h
      rcases hcc with hcc | hcc
      · apply hs2
        apply hXc s r₂ c
        rw [h, hcc, h21]
      · apply hs1
        apply hXc s r₁ c
        rw [h, hcc, h12]
  refine ⟨X', hX'out, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hX'in r₁ c₁ (Or.inl rfl), h11, hτa]
  · rw [hX'in r₁ c₂ (Or.inl rfl), h12, hτb]
  · rw [hX'in r₂ c₁ (Or.inr rfl), h21, hτb]
  · rw [hX'in r₂ c₂ (Or.inr rfl), h22, hτa]
  · intro r c c' h
    by_cases hrr : r = r₁ ∨ r = r₂
    · rw [hX'in r c hrr, hX'in r c' hrr] at h
      exact hXr r c c' (hτinj (X r c) (X r c') h)
    · push Not at hrr
      rw [hX'out r c hrr.1 hrr.2, hX'out r c' hrr.1 hrr.2] at h
      exact hXr r c c' h
  · intro r s c h
    by_cases hrr : r = r₁ ∨ r = r₂
    · by_cases hss : s = r₁ ∨ s = r₂
      · rw [hX'in r c hrr, hX'in s c hss] at h
        exact hXc r s c (hτinj (X r c) (X s c) h)
      · push Not at hss
        rw [hX'in r c hrr, hX'out s c hss.1 hss.2] at h
        by_cases hmem : X r c = a ∨ X r c = b
        · have hcc : c = c₁ ∨ c = c₂ := hcol_of_mem r c hrr hmem
          have hnm := hnotmem_out s c hss.1 hss.2 hcc
          rcases hτmem (X r c) hmem with hτ | hτ
          · exact absurd (hτ.symm.trans h).symm hnm.1
          · exact absurd (hτ.symm.trans h).symm hnm.2
        · push Not at hmem
          rw [hτfix (X r c) hmem.1 hmem.2] at h
          have hrs : r = s := hXc r s c h
          rcases hrr with rfl | rfl
          · exact absurd hrs.symm hss.1
          · exact absurd hrs.symm hss.2
    · push Not at hrr
      by_cases hss : s = r₁ ∨ s = r₂
      · rw [hX'out r c hrr.1 hrr.2, hX'in s c hss] at h
        by_cases hmem : X s c = a ∨ X s c = b
        · have hcc : c = c₁ ∨ c = c₂ := hcol_of_mem s c hss hmem
          have hnm := hnotmem_out r c hrr.1 hrr.2 hcc
          rcases hτmem (X s c) hmem with hτ | hτ
          · exact absurd (h.trans hτ) hnm.1
          · exact absurd (h.trans hτ) hnm.2
        · push Not at hmem
          rw [hτfix (X s c) hmem.1 hmem.2] at h
          have hrs : r = s := hXc r s c h
          rcases hss with rfl | rfl
          · exact absurd hrs hrr.1
          · exact absurd hrs hrr.2
      · push Not at hss
        rw [hX'out r c hrr.1 hrr.2, hX'out s c hss.1 hss.2] at h
        exact hXc r s c h
