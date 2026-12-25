import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixMusuppQuarterPartition :
    (∀ {a : ℕ}, 0 < a → ∀ s : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a), Conjectures.Bsd.MegaC14C15.Mix.muSupp s = Finset.univ.biUnion (fun j : Fin 4 => s.image (fun l => Conjectures.Bsd.MegaC14C15.Mix.mu l j)) ∧ (∀ j : Fin 4, (s.image (fun l => Conjectures.Bsd.MegaC14C15.Mix.mu l j)).card = s.card) ∧ (∀ j j' : Fin 4, j ≠ j' → Disjoint (s.image (fun l => Conjectures.Bsd.MegaC14C15.Mix.mu l j)) (s.image (fun l => Conjectures.Bsd.MegaC14C15.Mix.mu l j'))) ∧ (∀ x : ℕ, x ∈ Conjectures.Bsd.MegaC14C15.Mix.muSupp s → ∃! j : Fin 4, x ∈ s.image (fun l => Conjectures.Bsd.MegaC14C15.Mix.mu l j)) ∧ (∀ l : Conjectures.Bsd.MegaC14C15.Mix.Lane a, ∀ j : Fin 4, Conjectures.Bsd.MegaC14C15.Mix.mu l j % 8 = (2 * j.val + 2) % 8)) := by
  classical
  intro a ha s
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
  refine ⟨?_, fun j => ?_, fun j j' hjj => ?_, fun x hx => ?_,
    fun l j => ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨l, hl, j, hj⟩ := (hmem s x).mp hx
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_image.mpr ⟨l, hl, hj⟩⟩
    · intro hx
      obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨l, hl, hj⟩ := Finset.mem_image.mp hxj
      exact (hmem s x).mpr ⟨l, hl, j, hj⟩
  · rw [Finset.card_image_of_injOn]
    intro l _ l' _ h
    exact (hmu l l' j j h).1
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨l, -, hj⟩ := Finset.mem_image.mp hx
    obtain ⟨l', -, hj'⟩ := Finset.mem_image.mp hx'
    exact hjj (hmu l l' j j' (hj.trans hj'.symm)).2
  · obtain ⟨l, hl, j, hj⟩ := (hmem s x).mp hx
    refine ⟨j, Finset.mem_image.mpr ⟨l, hl, hj⟩, fun j' hj' => ?_⟩
    obtain ⟨l', -, hj'⟩ := Finset.mem_image.mp hj'
    exact (hmu l' l j' j (hj'.trans hj.symm)).2
  · unfold Conjectures.Bsd.MegaC14C15.Mix.mu
    have hj := j.isLt
    omega
