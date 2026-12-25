import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixMusuppLattice :
    (∀ {a : ℕ}, 0 < a → ∀ s t : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a), Conjectures.Bsd.MegaC14C15.Mix.muSupp (s ∩ t) = Conjectures.Bsd.MegaC14C15.Mix.muSupp s ∩ Conjectures.Bsd.MegaC14C15.Mix.muSupp t ∧ Conjectures.Bsd.MegaC14C15.Mix.muSupp (s ∪ t) = Conjectures.Bsd.MegaC14C15.Mix.muSupp s ∪ Conjectures.Bsd.MegaC14C15.Mix.muSupp t ∧ (Disjoint (Conjectures.Bsd.MegaC14C15.Mix.muSupp s) (Conjectures.Bsd.MegaC14C15.Mix.muSupp t) ↔ Disjoint s t) ∧ (Conjectures.Bsd.MegaC14C15.Mix.muSupp s ⊆ Conjectures.Bsd.MegaC14C15.Mix.muSupp t ↔ s ⊆ t) ∧ ∀ l : Conjectures.Bsd.MegaC14C15.Mix.Lane a, ∀ j : Fin 4, (Conjectures.Bsd.MegaC14C15.Mix.mu l j ∈ Conjectures.Bsd.MegaC14C15.Mix.muSupp s ↔ l ∈ s)) := by
  classical
  intro a ha s t
  have hmu : ∀ (l l' : Conjectures.Bsd.MegaC14C15.Mix.Lane a) (j j' : Fin 4),
      Conjectures.Bsd.MegaC14C15.Mix.mu l j =
        Conjectures.Bsd.MegaC14C15.Mix.mu l' j' → l = l' ∧ j = j' := by
    intro l l' j j' h
    have hjb := j.isLt
    have hjb' := j'.isLt
    have hl := l.1.isLt
    have hl' := l'.1.isLt
    unfold Conjectures.Bsd.MegaC14C15.Mix.mu at h
    have hA : a * l.2 + l.1.val = a * l'.2 + l'.1.val := by omega
    have hj : j.val = j'.val := by omega
    have hmod : l.1.val = l'.1.val := by
      have e1 : (a * l.2 + l.1.val) % a = l.1.val := by
        rw [Nat.add_comm (a * l.2) l.1.val, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hl]
      have e2 : (a * l'.2 + l'.1.val) % a = l'.1.val := by
        rw [Nat.add_comm (a * l'.2) l'.1.val, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hl']
      rw [hA] at e1
      exact e1.symm.trans e2
    have hdiv : l.2 = l'.2 := by
      have e1 : (a * l.2 + l.1.val) / a = l.2 := by
        rw [Nat.add_comm (a * l.2) l.1.val,
          Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hl, zero_add]
      have e2 : (a * l'.2 + l'.1.val) / a = l'.2 := by
        rw [Nat.add_comm (a * l'.2) l'.1.val,
          Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hl', zero_add]
      rw [hA] at e1
      exact e1.symm.trans e2
    exact ⟨Prod.ext (Fin.ext hmod) hdiv, Fin.ext hj⟩
  have hmem : ∀ (u : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a))
      (x : ℕ), x ∈ Conjectures.Bsd.MegaC14C15.Mix.muSupp u ↔
      ∃ l ∈ u, ∃ j : Fin 4, Conjectures.Bsd.MegaC14C15.Mix.mu l j = x := by
    intro u x
    unfold Conjectures.Bsd.MegaC14C15.Mix.muSupp
    simp [Finset.mem_biUnion, Finset.mem_image]
  have hmem_mu : ∀ (u : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a))
      (l : Conjectures.Bsd.MegaC14C15.Mix.Lane a) (j : Fin 4),
      (Conjectures.Bsd.MegaC14C15.Mix.mu l j ∈
        Conjectures.Bsd.MegaC14C15.Mix.muSupp u ↔ l ∈ u) := by
    intro u l j
    constructor
    · intro hx
      obtain ⟨l', hl', j', hj'⟩ := (hmem u _).mp hx
      exact (hmu l' l j' j hj').1 ▸ hl'
    · intro hl
      exact (hmem u _).mpr ⟨l, hl, j, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, fun l j => hmem_mu s l j⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨l, hl, j, hj⟩ := (hmem (s ∩ t) x).mp hx
      obtain ⟨hls, hlt⟩ := Finset.mem_inter.mp hl
      exact Finset.mem_inter.mpr
        ⟨(hmem s x).mpr ⟨l, hls, j, hj⟩, (hmem t x).mpr ⟨l, hlt, j, hj⟩⟩
    · intro hx
      obtain ⟨hxs, hxt⟩ := Finset.mem_inter.mp hx
      obtain ⟨l, hls, j, hj⟩ := (hmem s x).mp hxs
      obtain ⟨l', hlt, j', hj'⟩ := (hmem t x).mp hxt
      have hll : l = l' := (hmu l l' j j' (hj.trans hj'.symm)).1
      exact (hmem (s ∩ t) x).mpr
        ⟨l, Finset.mem_inter.mpr ⟨hls, hll ▸ hlt⟩, j, hj⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨l, hl, j, hj⟩ := (hmem (s ∪ t) x).mp hx
      rcases Finset.mem_union.mp hl with hl | hl
      · exact Finset.mem_union_left _ ((hmem s x).mpr ⟨l, hl, j, hj⟩)
      · exact Finset.mem_union_right _ ((hmem t x).mpr ⟨l, hl, j, hj⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨l, hl, j, hj⟩ := (hmem s x).mp hx
        exact (hmem (s ∪ t) x).mpr
          ⟨l, Finset.mem_union_left _ hl, j, hj⟩
      · obtain ⟨l, hl, j, hj⟩ := (hmem t x).mp hx
        exact (hmem (s ∪ t) x).mpr
          ⟨l, Finset.mem_union_right _ hl, j, hj⟩
  · constructor
    · intro hd
      rw [Finset.disjoint_left] at hd ⊢
      intro l hls hlt
      exact hd ((hmem_mu s l 0).mpr hls) ((hmem_mu t l 0).mpr hlt)
    · intro hd
      rw [Finset.disjoint_left] at hd ⊢
      intro x hxs hxt
      obtain ⟨l, hls, j, hj⟩ := (hmem s x).mp hxs
      obtain ⟨l', hlt, j', hj'⟩ := (hmem t x).mp hxt
      have hll : l = l' := (hmu l l' j j' (hj.trans hj'.symm)).1
      exact hd hls (hll ▸ hlt)
  · constructor
    · intro hsub l hls
      exact (hmem_mu t l 0).mp (hsub ((hmem_mu s l 0).mpr hls))
    · intro hsub x hx
      obtain ⟨l, hls, j, hj⟩ := (hmem s x).mp hx
      exact (hmem t x).mpr ⟨l, hsub hls, j, hj⟩
