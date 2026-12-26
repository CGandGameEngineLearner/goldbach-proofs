import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixFrameAxesMonotone :
    (∀ {a : ℕ}, 0 < a → ∀ b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a, b.Valid → c.Valid → b.mark ⊆ c.mark → b.slots ⊆ c.slots → b.aux ⊆ c.aux ∧ b.axes ⊆ c.axes ∧ b.axes.card ≤ c.axes.card ∧ (b.axes.card = c.axes.card → b = c) ∧ (b.mark.card = c.mark.card → b.mark = c.mark) ∧ (b.slots.card = c.slots.card → b.slots = c.slots)) := by
  classical
  intro a ha b c hb hc hmark hslots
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
  have hmusub : ∀ {u v : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a)},
      u ⊆ v → Conjectures.Bsd.MegaC14C15.Mix.muSupp u ⊆
        Conjectures.Bsd.MegaC14C15.Mix.muSupp v := by
    intro u v huv x hx
    obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨l, huv hl, hxl⟩
  have haxescard : ∀ u : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      u.Valid → u.axes.card = u.mark.card + 4 * u.slots.card := by
    intro u hu
    show (u.mark ∪ u.aux).card = u.mark.card + 4 * u.slots.card
    rw [Finset.card_union_of_disjoint hu.disj]
    have haux : u.aux.card = 4 * u.slots.card := hcard u.slots
    omega
  have haux : b.aux ⊆ c.aux := hmusub hslots
  have haxes : b.axes ⊆ c.axes := by
    intro x hx
    have hx' : x ∈ b.mark ∪ b.aux := hx
    have hx'' : x ∈ c.mark ∪ c.aux := by
      rcases Finset.mem_union.mp hx' with hx' | hx'
      · exact Finset.mem_union_left _ (hmark hx')
      · exact Finset.mem_union_right _ (haux hx')
    exact hx''
  have hbcard := haxescard b hb
  have hccard := haxescard c hc
  have hmarkcard : b.mark.card ≤ c.mark.card := Finset.card_le_card hmark
  have hslotcard : b.slots.card ≤ c.slots.card :=
    Finset.card_le_card hslots
  refine ⟨haux, haxes, by omega, ?_, ?_, ?_⟩
  · intro heq
    have hmarkeq : b.mark = c.mark :=
      Finset.eq_of_subset_of_card_le hmark (by omega)
    have hsloteq : b.slots = c.slots :=
      Finset.eq_of_subset_of_card_le hslots (by omega)
    cases b with
    | mk bm bs =>
      cases c with
      | mk cm cs =>
        have h1 : bm = cm := hmarkeq
        have h2 : bs = cs := hsloteq
        rw [h1, h2]
  · intro heq
    exact Finset.eq_of_subset_of_card_le hmark (le_of_eq heq.symm)
  · intro heq
    exact Finset.eq_of_subset_of_card_le hslots (le_of_eq heq.symm)
