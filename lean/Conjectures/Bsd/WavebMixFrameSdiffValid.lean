import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixFrameSdiffValid :
    (∀ {a : ℕ}, 0 < a → ∀ b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a, b.Valid → (⟨b.mark \ c.mark, b.slots \ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).Valid ∧ (⟨b.mark \ c.mark, b.slots \ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).aux.card = 4 * (b.slots \ c.slots).card ∧ (⟨b.mark \ c.mark, b.slots \ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).axes ⊆ b.axes ∧ Disjoint (⟨b.mark \ c.mark, b.slots \ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).mark c.mark ∧ Disjoint (⟨b.mark \ c.mark, b.slots \ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).aux c.aux ∧ Disjoint (⟨b.mark \ c.mark, b.slots \ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).slots c.slots ∧ (c.mark ⊆ b.mark → c.slots ⊆ b.slots → (⟨b.mark \ c.mark, b.slots \ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) ⊔ c = b) ∧ (⟨b.mark \ c.mark, b.slots \ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).axes.card = (b.mark \ c.mark).card + 4 * (b.slots \ c.slots).card) := by
  classical
  intro a ha b c hb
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
  have hvalid : (⟨b.mark \ c.mark, b.slots \ c.slots⟩ :
      Conjectures.Bsd.MegaC14C15.Mix.Frame a).Valid := by
    refine ⟨fun i hi => hb.color_mark i (Finset.mem_sdiff.mp hi).1, ?_⟩
    rw [Finset.disjoint_left]
    intro x hx hxu
    exact Finset.disjoint_left.mp hb.disj (Finset.mem_sdiff.mp hx).1
      (hmusub Finset.sdiff_subset hxu)
  have haxes : (⟨b.mark \ c.mark, b.slots \ c.slots⟩ :
      Conjectures.Bsd.MegaC14C15.Mix.Frame a).axes ⊆ b.axes := by
    intro x hx
    have hx' : x ∈ (b.mark \ c.mark) ∪
        Conjectures.Bsd.MegaC14C15.Mix.muSupp (b.slots \ c.slots) := hx
    have hx'' : x ∈ b.mark ∪ b.aux := by
      rcases Finset.mem_union.mp hx' with hx' | hx'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hx').1
      · exact Finset.mem_union_right _
          (hmusub Finset.sdiff_subset hx')
    exact hx''
  refine ⟨hvalid, hcard (b.slots \ c.slots), haxes, ?_, ?_, ?_,
    fun hm hs => ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hxc
    exact (Finset.mem_sdiff.mp hx).2 hxc
  · rw [Finset.disjoint_left]
    intro x hx hxc
    obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨l', hl', hxl'⟩ := Finset.mem_biUnion.mp hxc
    have hll : l = l' := by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hxl
      obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp hxl'
      exact (hmu l l' j j' (hj.trans hj'.symm)).1
    exact (Finset.mem_sdiff.mp hl).2 (hll ▸ hl')
  · rw [Finset.disjoint_left]
    intro x hx hxc
    exact (Finset.mem_sdiff.mp hx).2 hxc
  · cases b with
    | mk bm bs =>
      cases c with
      | mk cm cs =>
        show (⟨(bm \ cm) ∪ cm, (bs \ cs) ∪ cs⟩ :
          Conjectures.Bsd.MegaC14C15.Mix.Frame a) = ⟨bm, bs⟩
        congr 1
        · exact Finset.sdiff_union_of_subset hm
        · exact Finset.sdiff_union_of_subset hs
  · show ((b.mark \ c.mark) ∪
        Conjectures.Bsd.MegaC14C15.Mix.muSupp (b.slots \ c.slots)).card =
      (b.mark \ c.mark).card + 4 * (b.slots \ c.slots).card
    have hdisj : Disjoint (b.mark \ c.mark)
        (Conjectures.Bsd.MegaC14C15.Mix.muSupp (b.slots \ c.slots)) :=
      hvalid.disj
    rw [Finset.card_union_of_disjoint hdisj, hcard]
