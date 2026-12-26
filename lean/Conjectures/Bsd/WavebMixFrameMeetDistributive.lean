import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixFrameMeetDistributive :
    (∀ {a : ℕ}, 0 < a → ∀ b c d : Conjectures.Bsd.MegaC14C15.Mix.Frame a, b.Valid → c.Valid → d.Valid → (⟨b.mark ∩ (c ⊔ d).mark, b.slots ∩ (c ⊔ d).slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) = (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) ⊔ (⟨b.mark ∩ d.mark, b.slots ∩ d.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) ∧ (⟨(b ⊔ c).mark ∩ d.mark, (b ⊔ c).slots ∩ d.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) = (⟨b.mark ∩ d.mark, b.slots ∩ d.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) ⊔ (⟨c.mark ∩ d.mark, c.slots ∩ d.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) ∧ (⟨b.mark ∩ (⟨c.mark ∩ d.mark, c.slots ∩ d.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).mark, b.slots ∩ (⟨c.mark ∩ d.mark, c.slots ∩ d.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) = (⟨(⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).mark ∩ d.mark, (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).slots ∩ d.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) ∧ (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) = (⟨c.mark ∩ b.mark, c.slots ∩ b.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) ∧ (⟨b.mark ∩ b.mark, b.slots ∩ b.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a) = b ∧ (⟨(⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).mark ∩ d.mark, (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).slots ∩ d.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).Valid ∧ (⟨(⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).mark ∩ d.mark, (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).slots ∩ d.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).axes ⊆ b.axes ∩ c.axes ∩ d.axes ∧ (⟨(⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).mark ∩ d.mark, (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).slots ∩ d.slots⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).aux.card = 4 * (b.slots ∩ c.slots ∩ d.slots).card) := by
  classical
  intro a ha b c d hb hc hd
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
  have hframe_eq : ∀ u v : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      u.mark = v.mark → u.slots = v.slots → u = v := by
    intro u v hm hs
    cases u with
    | mk um us =>
      cases v with
      | mk vm vs =>
        simp only [] at hm hs
        rw [hm, hs]
  have hmeet_valid : ∀ u v : Conjectures.Bsd.MegaC14C15.Mix.Frame a,
      u.Valid → v.Valid →
      (⟨u.mark ∩ v.mark, u.slots ∩ v.slots⟩ :
        Conjectures.Bsd.MegaC14C15.Mix.Frame a).Valid := by
    intro u v hu hv
    refine ⟨fun i hi => hu.color_mark i (Finset.mem_inter.mp hi).1, ?_⟩
    rw [Finset.disjoint_left]
    intro x hx hxu
    exact Finset.disjoint_left.mp hu.disj (Finset.mem_inter.mp hx).1
      (hmusub Finset.inter_subset_left hxu)
  refine ⟨?_, ?_, ?_, ?_, ?_, hmeet_valid _ d (hmeet_valid b c hb hc) hd,
    ?_, ?_⟩
  · cases b with
    | mk bm bs =>
      cases c with
      | mk cm cs =>
        cases d with
        | mk dm ds =>
          show (⟨bm ∩ (cm ∪ dm), bs ∩ (cs ∪ ds)⟩ :
              Conjectures.Bsd.MegaC14C15.Mix.Frame a) =
            ⟨(bm ∩ cm) ∪ (bm ∩ dm), (bs ∩ cs) ∪ (bs ∩ ds)⟩
          congr 1 <;> ext x <;>
            simp only [Finset.mem_inter, Finset.mem_union] <;> tauto
  · cases b with
    | mk bm bs =>
      cases c with
      | mk cm cs =>
        cases d with
        | mk dm ds =>
          show (⟨(bm ∪ cm) ∩ dm, (bs ∪ cs) ∩ ds⟩ :
              Conjectures.Bsd.MegaC14C15.Mix.Frame a) =
            ⟨(bm ∩ dm) ∪ (cm ∩ dm), (bs ∩ ds) ∪ (cs ∩ ds)⟩
          congr 1 <;> ext x <;>
            simp only [Finset.mem_inter, Finset.mem_union] <;> tauto
  · apply hframe_eq <;> ext x <;>
      simp only [Finset.mem_inter] <;> tauto
  · apply hframe_eq <;> ext x <;>
      simp only [Finset.mem_inter] <;> tauto
  · apply hframe_eq <;> ext x <;>
      simp only [Finset.mem_inter] <;> tauto
  · have h1 := haxes_meet (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ :
        Conjectures.Bsd.MegaC14C15.Mix.Frame a) d
    have h2 : (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ :
        Conjectures.Bsd.MegaC14C15.Mix.Frame a).axes ⊆
        b.axes ∩ c.axes := by
      apply Finset.subset_inter (haxes_meet b c)
      have h := haxes_meet c b
      rwa [Finset.inter_comm c.mark b.mark,
        Finset.inter_comm c.slots b.slots] at h
    have h3 : (⟨(⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ :
          Conjectures.Bsd.MegaC14C15.Mix.Frame a).mark ∩ d.mark,
        (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ :
          Conjectures.Bsd.MegaC14C15.Mix.Frame a).slots ∩ d.slots⟩ :
        Conjectures.Bsd.MegaC14C15.Mix.Frame a).axes ⊆ d.axes := by
      have h := haxes_meet d (⟨b.mark ∩ c.mark, b.slots ∩ c.slots⟩ :
        Conjectures.Bsd.MegaC14C15.Mix.Frame a)
      rwa [Finset.inter_comm d.mark (b.mark ∩ c.mark),
        Finset.inter_comm d.slots (b.slots ∩ c.slots)] at h
    exact Finset.subset_inter (h1.trans h2) h3
  · show (Conjectures.Bsd.MegaC14C15.Mix.muSupp
        ((b.slots ∩ c.slots) ∩ d.slots)).card =
      4 * (b.slots ∩ c.slots ∩ d.slots).card
    rw [hcard]
