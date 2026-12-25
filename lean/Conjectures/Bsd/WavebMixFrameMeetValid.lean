import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixFrameMeetValid :
    (∀ {a : ℕ}, 0 < a → ∀ b c : Conjectures.Bsd.MegaC14C15.Mix.Frame a, b.Valid → c.Valid → (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).Valid ∧ (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).axes ⊆ b.axes ∩ c.axes ∧ (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).aux.card = 4 * (b.slots ∩ c.slots).card ∧ (∀ d : Conjectures.Bsd.MegaC14C15.Mix.Frame a, d.Apart b → (⟨d.mark ∩ c.mark, d.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).Apart b) ∧ b ⊔ (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) = b ∧ (⟨b.mark ∩ (b ⊔ c).mark, b.slots ∩ (b ⊔ c).slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) = b) := by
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
  have hmusub : ∀ {u v : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a)},
      u ⊆ v → Conjectures.Bsd.MegaC14C15.Mix.muSupp u ⊆
        Conjectures.Bsd.MegaC14C15.Mix.muSupp v := by
    intro u v huv x hx
    obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨l, huv hl, hxl⟩
  have haxes_meet : ∀ u v : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      (⟨u.mark ∩ v.mark, u.slots ∩ v.slots⟩ :
        Conjectures.Bsd.MegaC14C15.Mix.Frame a).axes ⊆ u.axes := by
    intro u v x hx
    have hx' : x ∈ (u.mark ∩ v.mark) ∪
        Conjectures.Bsd.MegaC14C15.Mix.muSupp (u.slots ∩ v.slots) := hx
    have hx'' : x ∈ u.mark ∪ u.aux := by
      rcases Finset.mem_union.mp hx' with hx' | hx'
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp hx').1
      · exact Finset.mem_union_right _
          (hmusub Finset.inter_subset_left hx')
    exact hx''
  refine ⟨⟨fun i hi => hb.color_mark i (Finset.mem_inter.mp hi).1, ?_⟩,
    Finset.subset_inter (haxes_meet b c) (by
      have h := haxes_meet c b
      rwa [Finset.inter_comm c.mark b.mark,
        Finset.inter_comm c.slots b.slots] at h),
    hcard (b.slots ∩ c.slots), fun d hd => ⟨?_⟩, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hxu
    have hxu' : x ∈ Conjectures.Bsd.MegaC14C15.Mix.muSupp
        (b.slots ∩ c.slots) := hxu
    exact Finset.disjoint_left.mp hb.disj
      (Finset.mem_inter.mp hx).1
      (hmusub Finset.inter_subset_left hxu')
  · rw [Finset.disjoint_left]
    intro x hx hxu
    exact Finset.disjoint_left.mp hd.disj (haxes_meet d c hx) hxu
  · cases b with
    | mk bm bs =>
      cases c with
      | mk cm cs =>
        show (⟨bm ∪ (bm ∩ cm), bs ∪ (bs ∩ cs)⟩ :
          Conjectures.Bsd.MegaC14C15.Mix.Frame a) = ⟨bm, bs⟩
        congr 1 <;> ext x <;> simp only [Finset.mem_union, Finset.mem_inter] <;>
          tauto
  · cases b with
    | mk bm bs =>
      cases c with
      | mk cm cs =>
        show (⟨bm ∩ (bm ∪ cm), bs ∩ (bs ∪ cs)⟩ :
          Conjectures.Bsd.MegaC14C15.Mix.Frame a) = ⟨bm, bs⟩
        congr 1 <;> ext x <;> simp only [Finset.mem_union, Finset.mem_inter] <;>
          tauto
