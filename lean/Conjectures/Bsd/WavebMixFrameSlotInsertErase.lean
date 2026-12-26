import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixFrameSlotInsertErase :
    (∀ {a : ℕ}, 0 < a → ∀ (b : Conjectures.Bsd.MegaC14C15.Mix.Frame a) (l : Conjectures.Bsd.MegaC14C15.Mix.Lane a), b.Valid → l ∉ b.slots → (∀ j : Fin 4, Conjectures.Bsd.MegaC14C15.Mix.mu l j ∉ b.mark) → (⟨b.mark, insert l b.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).Valid ∧ (⟨b.mark, insert l b.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).aux = b.aux ∪ Conjectures.Bsd.MegaC14C15.Mix.muSupp {l} ∧ (⟨b.mark, insert l b.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).axes.card = b.axes.card + 4 ∧ Disjoint b.aux (Conjectures.Bsd.MegaC14C15.Mix.muSupp {l}) ∧ ∀ l' : Conjectures.Bsd.MegaC14C15.Mix.Lane a, l' ∈ b.slots → (⟨b.mark, b.slots.erase l'⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).Valid ∧ (⟨b.mark, b.slots.erase l'⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).axes.card + 4 = b.axes.card) := by
  classical
  intro a ha b l hb hl hmark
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
  have hmem : ∀ (u : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a))
      (x : ℕ), x ∈ Conjectures.Bsd.MegaC14C15.Mix.muSupp u ↔
      ∃ l ∈ u, ∃ j : Fin 4,
        Conjectures.Bsd.MegaC14C15.Mix.mu l j = x := by
    intro u x
    unfold Conjectures.Bsd.MegaC14C15.Mix.muSupp
    simp [Finset.mem_biUnion, Finset.mem_image]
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
  have hauxins : Conjectures.Bsd.MegaC14C15.Mix.muSupp (insert l b.slots) =
      Conjectures.Bsd.MegaC14C15.Mix.muSupp b.slots ∪
        Conjectures.Bsd.MegaC14C15.Mix.muSupp {l} := by
    ext x
    constructor
    · intro hx
      obtain ⟨l', hl', j, hj⟩ := (hmem _ x).mp hx
      rcases Finset.mem_insert.mp hl' with hl'eq | hl'
      · rw [hl'eq] at hj
        exact Finset.mem_union_right _
          ((hmem {l} x).mpr ⟨l, Finset.mem_singleton_self l, j, hj⟩)
      · exact Finset.mem_union_left _
          ((hmem b.slots x).mpr ⟨l', hl', j, hj⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨l', hl', j, hj⟩ := (hmem _ x).mp hx
        exact (hmem _ x).mpr
          ⟨l', Finset.mem_insert_of_mem hl', j, hj⟩
      · obtain ⟨l', hl', j, hj⟩ := (hmem _ x).mp hx
        have hl'eq : l' = l := Finset.mem_singleton.mp hl'
        rw [hl'eq] at hj
        exact (hmem _ x).mpr ⟨l, Finset.mem_insert_self l b.slots, j, hj⟩
  have hdisj_aux : Disjoint b.aux
      (Conjectures.Bsd.MegaC14C15.Mix.muSupp {l}) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hx1 : x ∈ Conjectures.Bsd.MegaC14C15.Mix.muSupp b.slots := hx
    obtain ⟨l', hl', j, hj⟩ := (hmem _ x).mp hx1
    obtain ⟨l'', hl'', j', hj'⟩ := (hmem _ x).mp hx'
    have hl''eq : l'' = l := Finset.mem_singleton.mp hl''
    rw [hl''eq] at hj'
    have hll : l' = l := (hmu l' l j j' (hj.trans hj'.symm)).1
    exact hl (hll ▸ hl')
  have hvalid_ins : (⟨b.mark, insert l b.slots⟩ :
      Conjectures.Bsd.MegaC14C15.Mix.Frame a).Valid := by
    refine ⟨hb.color_mark, ?_⟩
    show Disjoint b.mark
      (Conjectures.Bsd.MegaC14C15.Mix.muSupp (insert l b.slots))
    rw [hauxins, Finset.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · exact hb.disj
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨l', hl', j, hj⟩ := (hmem _ x).mp hx'
      have hl'eq : l' = l := Finset.mem_singleton.mp hl'
      rw [hl'eq] at hj
      exact hmark j (hj ▸ hx)
  refine ⟨hvalid_ins, hauxins, ?_, hdisj_aux, ?_⟩
  · have h1 := haxescard _ hvalid_ins
    have h2 := haxescard b hb
    have h3 : (insert l b.slots).card = b.slots.card + 1 :=
      Finset.card_insert_of_notMem hl
    simp only [] at h1
    omega
  · intro l' hl'
    have hvalid_era : (⟨b.mark, b.slots.erase l'⟩ :
        Conjectures.Bsd.MegaC14C15.Mix.Frame a).Valid := by
      refine ⟨hb.color_mark, ?_⟩
      show Disjoint b.mark
        (Conjectures.Bsd.MegaC14C15.Mix.muSupp (b.slots.erase l'))
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact Finset.disjoint_left.mp hb.disj hx
        (hmusub (Finset.erase_subset l' b.slots) hx')
    refine ⟨hvalid_era, ?_⟩
    have h1 := haxescard _ hvalid_era
    have h2 := haxescard b hb
    have h3 : (b.slots.erase l').card + 1 = b.slots.card :=
      Finset.card_erase_add_one hl'
    simp only [] at h1
    omega
