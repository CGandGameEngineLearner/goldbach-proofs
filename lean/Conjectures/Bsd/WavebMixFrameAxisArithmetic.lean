import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixFrameAxisArithmetic :
    (∀ {a : ℕ}, 0 < a → (∀ (l l' : Conjectures.Bsd.MegaC14C15.Mix.Lane a) (j j' : Fin 4), Conjectures.Bsd.MegaC14C15.Mix.mu l j = Conjectures.Bsd.MegaC14C15.Mix.mu l' j' → l = l' ∧ j = j') ∧ (∀ s : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a), (Conjectures.Bsd.MegaC14C15.Mix.muSupp s).card = 4 * s.card) ∧ (∀ b : Conjectures.Bsd.MegaC14C15.Mix.Frame a, b.aux.card = 4 * b.slots.card) ∧ (∀ n n' : ℕ, Conjectures.Bsd.MegaC14C15.Mix.xi n = Conjectures.Bsd.MegaC14C15.Mix.xi n' → n = n') ∧ (∀ (l : Conjectures.Bsd.MegaC14C15.Mix.Lane a) (j : Fin 4), Conjectures.Bsd.MegaC14C15.Mix.mu l j % 8 = (2 * j.val + 2) % 8) ∧ (∀ n : ℕ, Conjectures.Bsd.MegaC14C15.Mix.xi n % 8 = 0)) := by
  intro a ha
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
  have hcard : ∀ s : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a),
      (Conjectures.Bsd.MegaC14C15.Mix.muSupp s).card = 4 * s.card := by
    intro s
    unfold Conjectures.Bsd.MegaC14C15.Mix.muSupp
    rw [Finset.card_biUnion]
    · have hone : ∀ l ∈ s,
          (Finset.univ.image (Conjectures.Bsd.MegaC14C15.Mix.mu l)).card = 4 := by
        intro l _
        rw [Finset.card_image_of_injOn]
        · simp
        · intro j _ j' _ h
          exact (hmu l l j j' h).2
      rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro l _ l' _ hll
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hx'
      exact hll (hmu l l' j j' hj'.symm).1
  refine ⟨hmu, hcard, ?_, ?_, ?_, ?_⟩
  · intro b
    exact hcard b.slots
  · intro n n' h
    unfold Conjectures.Bsd.MegaC14C15.Mix.xi at h
    omega
  · intro l j
    unfold Conjectures.Bsd.MegaC14C15.Mix.mu
    omega
  · intro n
    unfold Conjectures.Bsd.MegaC14C15.Mix.xi
    omega
