import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixFrameSupValidIff :
    (∀ {a : ℕ}, 0 < a → ∀ b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a, b.Valid → c.Valid → ((b ⊔ c).Valid ↔ Disjoint b.mark c.aux ∧ Disjoint c.mark b.aux) ∧ (b ⊔ c).mark.card + (b.mark ∩ c.mark).card = b.mark.card + c.mark.card ∧ (b ⊔ c).slots.card + (b.slots ∩ c.slots).card = b.slots.card + c.slots.card ∧ (b ⊔ c).aux.card = 4 * (b.slots ∪ c.slots).card ∧ (b ⊔ c).axes = b.axes ∪ c.axes ∧ (b ⊔ c).axes.card + (b.axes ∩ c.axes).card = b.axes.card + c.axes.card) := by
  classical
  intro a ha b c hb hc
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
  have haux_sup : ∀ u v : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      (u ⊔ v).aux = u.aux ∪ v.aux := by
    intro u v
    ext x
    constructor
    · intro hx
      obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
      rcases Finset.mem_union.mp hl with hl | hl
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l, hl, hxl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, hl, hxl⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_union_left _ hl, hxl⟩
      · obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_union_right _ hl, hxl⟩
  have haxes_sup : ∀ u v : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      (u ⊔ v).axes = u.axes ∪ v.axes := by
    intro u v
    show (u.mark ∪ v.mark) ∪ (u ⊔ v).aux =
      (u.mark ∪ u.aux) ∪ (v.mark ∪ v.aux)
    rw [haux_sup]
    ext x
    simp only [Finset.mem_union]
    tauto
  have hmark_sup : (b ⊔ c).mark = b.mark ∪ c.mark := rfl
  have hslots_sup : (b ⊔ c).slots = b.slots ∪ c.slots := rfl
  refine ⟨⟨fun hsup => ?_, fun hcross => ?_⟩, ?_, ?_, ?_, haxes_sup b c, ?_⟩
  · have hd := hsup.disj
    rw [hmark_sup, haux_sup] at hd
    constructor <;> rw [Finset.disjoint_left] at hd ⊢ <;> intro x hx hxu
    · exact hd (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hxu)
    · exact hd (Finset.mem_union_right _ hx) (Finset.mem_union_left _ hxu)
  · refine ⟨fun i hi => ?_, ?_⟩
    · rw [hmark_sup] at hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hb.color_mark i hi
      · exact hc.color_mark i hi
    · rw [hmark_sup, haux_sup, Finset.disjoint_left]
      intro x hx hxu
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hxu with hxu | hxu
      · exact Finset.disjoint_left.mp hb.disj hx hxu
      · exact Finset.disjoint_left.mp hcross.1 hx hxu
      · exact Finset.disjoint_left.mp hcross.2 hx hxu
      · exact Finset.disjoint_left.mp hc.disj hx hxu
  · rw [hmark_sup]
    exact Finset.card_union_add_card_inter b.mark c.mark
  · rw [hslots_sup]
    exact Finset.card_union_add_card_inter b.slots c.slots
  · have hauxcard := hcard (b ⊔ c).slots
    rw [hslots_sup] at hauxcard
    exact hauxcard
  · rw [haxes_sup]
    exact Finset.card_union_add_card_inter b.axes c.axes
