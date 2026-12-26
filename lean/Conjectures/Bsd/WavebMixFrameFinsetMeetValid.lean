import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixFrameFinsetMeetValid :
    (∀ {a : ℕ}, 0 < a → ∀ {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f : ι → Conjectures.Bsd.MegaC14C15.Mix.Frame a), (∀ i ∈ s, (f i).Valid) → (⟨s.inf' hs (fun i => (f i).mark), s.inf' hs (fun i => (f i).slots)⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).Valid ∧ (∀ i ∈ s, (⟨s.inf' hs (fun i => (f i).mark), s.inf' hs (fun i => (f i).slots)⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).axes ⊆ (f i).axes ∧ s.inf' hs (fun i => (f i).mark) ⊆ (f i).mark ∧ s.inf' hs (fun i => (f i).slots) ⊆ (f i).slots) ∧ (⟨s.inf' hs (fun i => (f i).mark), s.inf' hs (fun i => (f i).slots)⟩ : Conjectures.Bsd.MegaC14C15.Mix.Frame a).aux.card = 4 * (s.inf' hs (fun i => (f i).slots)).card) := by
  classical
  intro a ha ι s hsne f hf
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
  have hmark_le : ∀ i ∈ s,
      s.inf' hsne (fun i => (f i).mark) ⊆ (f i).mark :=
    fun i hi => Finset.inf'_le _ hi
  have hslots_le : ∀ i ∈ s,
      s.inf' hsne (fun i => (f i).slots) ⊆ (f i).slots :=
    fun i hi => Finset.inf'_le _ hi
  have hscopy := hsne
  obtain ⟨i0, hi0⟩ := hscopy
  have hvalid : (⟨s.inf' hsne (fun i => (f i).mark),
      s.inf' hsne (fun i => (f i).slots)⟩ :
      Conjectures.Bsd.MegaC14C15.Mix.Frame a).Valid := by
    refine ⟨fun i hi => (hf i0 hi0).color_mark i
      (hmark_le i0 hi0 hi), ?_⟩
    rw [Finset.disjoint_left]
    intro x hx hxu
    exact Finset.disjoint_left.mp (hf i0 hi0).disj
      (hmark_le i0 hi0 hx) (hmusub (hslots_le i0 hi0) hxu)
  refine ⟨hvalid, fun i hi => ⟨?_, hmark_le i hi, hslots_le i hi⟩,
    hcard _⟩
  intro x hx
  have hx' : x ∈ s.inf' hsne (fun i => (f i).mark) ∪
      Conjectures.Bsd.MegaC14C15.Mix.muSupp
        (s.inf' hsne (fun i => (f i).slots)) := hx
  have hx'' : x ∈ (f i).mark ∪ (f i).aux := by
    rcases Finset.mem_union.mp hx' with hx' | hx'
    · exact Finset.mem_union_left _ (hmark_le i hi hx')
    · exact Finset.mem_union_right _
        (hmusub (hslots_le i hi) hx')
  exact hx''
