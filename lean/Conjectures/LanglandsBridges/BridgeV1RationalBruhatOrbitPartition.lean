import Mathlib

theorem Conjectures.LanglandsBridges.BridgeV1RationalBruhatOrbitPartition : (by
  classical
  exact
    ∀ (G N D : Type) [Group G] [Group N] [Countable D]
      (P Γ : Subgroup G) (δ : D → ↥Γ) (u : N →* G) (b : ℕ) (w : Fin b → ↥Γ),
      let cell := fun (x : G) => {d : D | ∃ n, (δ d).val * (x * u n)⁻¹ ∈ P}
      (∀ g : ↥Γ, ∃! d, g.val * (δ d).val⁻¹ ∈ P) →
      (∀ n, u n ∈ Γ ∧ u n ∈ P) →
      (∀ i, (w i).val ∉ P) →
      (∀ i j n, (w i).val * ((w j).val * u n)⁻¹ ∈ P → i = j) →
      (∃ (o : D) (tag : D → Option (Fin b)) (I : Set D),
        (δ o).val ∈ P ∧ tag o = none ∧
        (∀ i, {d | tag d = some i} = cell (w i).val) ∧
        (∀ d, tag d = none ∧ d ≠ o ↔ ∃ i : I, d ∈ cell (δ i.val).val) ∧
        (∀ i j : I, ∀ d, d ∈ cell (δ i.val).val → d ∈ cell (δ j.val).val → i = j)) ∧
      ∀ (x : ↥Γ) (L : Type) [Group L] (p : L →* N),
        Function.Injective p →
        (∀ n, x.val * u n * x.val⁻¹ ∈ P ↔ ∃ l, p l = n) →
        ∃ t : ↥(cell x.val) → N,
          Function.Bijective (fun y : L × ↥(cell x.val) => p y.1 * t y.2) ∧
          ∀ i, ∃ a : ↥P, a.val ∈ Γ ∧ (δ i.val).val = a.val * x.val * u (t i)) := by
  classical
  intro G N D _ _ _ P Γ δ u b w cell hδ hu hw hd
  have huniq : ∀ (g : G), g ∈ Γ → ∀ d e, g * (δ d).val⁻¹ ∈ P → g * (δ e).val⁻¹ ∈ P → d = e := by
    intro g hg d e h1 h2
    exact (hδ ⟨g, hg⟩).unique h1 h2
  have hrefl : ∀ d, d ∈ cell (δ d).val := by
    intro d
    refine ⟨1, ?_⟩
    simp [P.one_mem]
  have htrans : ∀ (x : G) (d e : D), d ∈ cell (δ e).val → e ∈ cell x → d ∈ cell x := by
    rintro x d e ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨m * n, ?_⟩
    have h := P.mul_mem hn hm
    have e1 : (δ d).val * (x * u (m * n))⁻¹
        = (δ d).val * ((δ e).val * u n)⁻¹ * ((δ e).val * (x * u m)⁻¹) := by
      rw [map_mul]; group
    rw [e1]; exact h
  have hsymm : ∀ (d e : D), d ∈ cell (δ e).val → e ∈ cell (δ d).val := by
    rintro d e ⟨n, hn⟩
    refine ⟨n⁻¹, ?_⟩
    have h := P.inv_mem hn
    have e1 : (δ e).val * ((δ d).val * u n⁻¹)⁻¹ = ((δ d).val * ((δ e).val * u n)⁻¹)⁻¹ := by
      rw [map_inv]; group
    rw [e1]; exact h
  constructor
  · obtain ⟨o, ho, -⟩ := hδ 1
    have ho' : (δ o).val ∈ P := by
      have h := P.inv_mem ho
      simpa using h
    have hdisj : ∀ (d : D) (i j : Fin b), d ∈ cell (w i).val → d ∈ cell (w j).val → i = j := by
      rintro d i j ⟨n, hn⟩ ⟨m, hm⟩
      apply hd i j (m * n⁻¹)
      have h := P.mul_mem (P.inv_mem hn) hm
      have e1 : (w i).val * ((w j).val * u (m * n⁻¹))⁻¹
          = ((δ d).val * ((w i).val * u n)⁻¹)⁻¹ * ((δ d).val * ((w j).val * u m)⁻¹) := by
        rw [map_mul, map_inv]; group
      rw [e1]; exact h
    have how : ∀ i, o ∉ cell (w i).val := by
      rintro i ⟨n, hn⟩
      apply hw i
      have h := P.mul_mem (P.mul_mem (P.inv_mem hn) ho') (P.inv_mem (hu n).2)
      have e1 : (w i).val = ((δ o).val * ((w i).val * u n)⁻¹)⁻¹ * (δ o).val * (u n)⁻¹ := by
        group
      rw [e1]; exact h
    have hoo : ∀ i, o ∈ cell (δ i).val → i = o := by
      rintro i ⟨n, hn⟩
      have h := P.mul_mem (P.mul_mem (P.inv_mem hn) ho') (P.inv_mem (hu n).2)
      have e1 : (δ i).val = ((δ o).val * ((δ i).val * u n)⁻¹)⁻¹ * (δ o).val * (u n)⁻¹ := by
        group
      have h' : (δ i).val ∈ P := by rw [e1]; exact h
      exact huniq 1 Γ.one_mem i o (by simpa using h') (by simpa using ho')
    let S : Setoid D :=
      { r := fun d e => d ∈ cell (δ e).val
        iseqv := ⟨hrefl, fun {d e} h => hsymm d e h, fun {d e f} h1 h2 => htrans _ d e h1 h2⟩ }
    let rep : D → D := fun d => (Quotient.mk S d).out
    have hrep : ∀ d, rep d ∈ cell (δ d).val := fun d => Quotient.exact (Quotient.out_eq (Quotient.mk S d))
    have hrepeq : ∀ d e, d ∈ cell (δ e).val → rep d = rep e := by
      intro d e h
      have h2 : Quotient.mk S d = Quotient.mk S e := Quotient.sound h
      change (Quotient.mk S d).out = (Quotient.mk S e).out
      rw [h2]
    let tag : D → Option (Fin b) := fun d =>
      if h : ∃ i, d ∈ cell (w i).val then some h.choose else none
    have htag : ∀ d i, tag d = some i ↔ d ∈ cell (w i).val := by
      intro d i
      by_cases h : ∃ i, d ∈ cell (w i).val
      · have e1 : tag d = some h.choose := dif_pos h
        rw [e1]
        constructor
        · intro h2
          rw [← Option.some.inj h2]
          exact h.choose_spec
        · intro h2
          rw [hdisj d _ _ h.choose_spec h2]
      · have e1 : tag d = none := dif_neg h
        rw [e1]
        constructor
        · intro h2; cases h2
        · intro h2; exact absurd ⟨i, h2⟩ h
    have htagn : ∀ d, tag d = none ↔ ∀ i, d ∉ cell (w i).val := by
      intro d
      rw [Option.eq_none_iff_forall_ne_some]
      exact forall_congr' fun i => not_congr (htag d i)
    have hinv : ∀ d e, d ∈ cell (δ e).val → (tag d = none ∧ d ≠ o) → (tag e = none ∧ e ≠ o) := by
      rintro d e h ⟨h1, h2⟩
      refine ⟨(htagn e).2 fun i hi => (htagn d).1 h1 i (htrans _ d e h hi), ?_⟩
      rintro rfl
      exact h2 (hoo d (hsymm _ _ h))
    refine ⟨o, tag, {d | (tag d = none ∧ d ≠ o) ∧ rep d = d}, ho', (htagn o).2 how, ?_, ?_, ?_⟩
    · intro i
      ext d
      exact htag d i
    · intro d
      constructor
      · intro h
        have h1 := hrep d
        exact ⟨⟨rep d, hinv d (rep d) (hsymm _ _ h1) h, hrepeq _ _ h1⟩, hsymm _ _ h1⟩
      · rintro ⟨⟨i, hi, _⟩, h⟩
        exact hinv i d (hsymm _ _ h) hi
    · rintro ⟨i, hi, hi'⟩ ⟨j, hj, hj'⟩ d h1 h2
      apply Subtype.ext
      change i = j
      rw [← hi', ← hj', ← hrepeq _ _ h1, ← hrepeq _ _ h2]
  · intro x L _ p hp hstab
    have ht : ∀ d : ↥(cell x.val), ∃ n, (δ d.val).val * (x.val * u n)⁻¹ ∈ P := fun d => d.2
    choose t ht using ht
    have key : ∀ (l : L) (d : ↥(cell x.val)),
        (x.val * u (p l * t d)) * (δ d.val).val⁻¹ ∈ P := by
      intro l d
      have h := P.mul_mem ((hstab (p l)).2 ⟨l, rfl⟩) (P.inv_mem (ht d))
      have e1 : (x.val * u (p l * t d)) * (δ d.val).val⁻¹
          = (x.val * u (p l) * x.val⁻¹) * ((δ d.val).val * (x.val * u (t d))⁻¹)⁻¹ := by
        rw [map_mul]; group
      rw [e1]; exact h
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨l, d⟩ ⟨l', d'⟩ h
      have h' : p l * t d = p l' * t d' := h
      have h1 := key l d
      have h2 := key l' d'
      rw [← h'] at h2
      have hdd : d = d' := Subtype.ext
        (huniq _ (Γ.mul_mem x.2 (hu _).1) _ _ h1 h2)
      subst hdd
      rw [hp (mul_right_cancel h')]
    · intro n
      obtain ⟨d, hdn, -⟩ := hδ (x * ⟨u n, (hu n).1⟩)
      have hdn' : x.val * u n * (δ d).val⁻¹ ∈ P := hdn
      have hmem : d ∈ cell x.val := by
        refine ⟨n, ?_⟩
        have h := P.inv_mem hdn'
        have e1 : (δ d).val * (x.val * u n)⁻¹ = (x.val * u n * (δ d).val⁻¹)⁻¹ := by group
        rw [e1]; exact h
      have h := P.mul_mem hdn' (ht ⟨d, hmem⟩)
      have e1 : x.val * u (n * (t ⟨d, hmem⟩)⁻¹) * x.val⁻¹
          = (x.val * u n * (δ d).val⁻¹) * ((δ d).val * (x.val * u (t ⟨d, hmem⟩))⁻¹) := by
        rw [map_mul, map_inv]; group
      rw [← e1] at h
      obtain ⟨l, hl⟩ := (hstab _).1 h
      refine ⟨(l, ⟨d, hmem⟩), ?_⟩
      change p l * t ⟨d, hmem⟩ = n
      rw [hl]; group
    · intro i
      refine ⟨⟨_, ht i⟩, ?_, ?_⟩
      · exact Γ.mul_mem (δ i.val).2 (Γ.inv_mem (Γ.mul_mem x.2 (hu _).1))
      · change (δ i.val).val = (δ i.val).val * (x.val * u (t i))⁻¹ * x.val * u (t i)
        group
