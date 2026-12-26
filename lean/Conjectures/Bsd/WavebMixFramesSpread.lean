import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixFramesSpread :
    (∀ {a : ℕ} {ι : Type} [Fintype ι], 0 < a → ∀ p : ι → Conjectures.Bsd.MegaC14C15.Mix.Post a, (Conjectures.Bsd.MegaC14C15.Mix.frames p).mark = Finset.univ.biUnion (fun i => (p i).fr.mark) ∧ (Conjectures.Bsd.MegaC14C15.Mix.frames p).slots = Finset.univ.biUnion (fun i => (p i).fr.slots) ∧ (Conjectures.Bsd.MegaC14C15.Mix.frames p).aux = Finset.univ.biUnion (fun i => (p i).fr.aux) ∧ (Conjectures.Bsd.MegaC14C15.Mix.frames p).axes = Finset.univ.biUnion (fun i => (p i).fr.axes) ∧ (Conjectures.Bsd.MegaC14C15.Mix.Spread p → (Conjectures.Bsd.MegaC14C15.Mix.frames p).axes.card = ∑ i, (p i).fr.axes.card) ∧ ((∀ i, (p i).fr.Valid) → Conjectures.Bsd.MegaC14C15.Mix.Spread p → (Conjectures.Bsd.MegaC14C15.Mix.frames p).Valid) ∧ (Conjectures.Bsd.MegaC14C15.Mix.frames p).axes.card ≤ ∑ i, (p i).fr.axes.card ∧ ∀ i, (p i).fr.mark ⊆ (Conjectures.Bsd.MegaC14C15.Mix.frames p).mark ∧ (p i).fr.slots ⊆ (Conjectures.Bsd.MegaC14C15.Mix.frames p).slots ∧ (p i).fr.axes ⊆ (Conjectures.Bsd.MegaC14C15.Mix.frames p).axes) := by
  classical
  intro a ι _ ha p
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
          Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hl]
        simp
      have e2 : (a * l'.2 + l'.1.val) / a = l'.2 := by
        rw [Nat.add_comm (a * l'.2) l'.1.val,
          Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hl']
        simp
      rw [hA] at e1
      exact e1.symm.trans e2
    exact ⟨Prod.ext (Fin.ext hmod) hdiv, Fin.ext hj⟩
  have hcard : ∀ s : Finset (Conjectures.Bsd.MegaC14C15.Mix.Lane a),
      (Conjectures.Bsd.MegaC14C15.Mix.muSupp s).card = 4 * s.card := by
    intro s
    unfold Conjectures.Bsd.MegaC14C15.Mix.muSupp
    rw [Finset.card_biUnion]
    · have hone : ∀ l ∈ s,
          (Finset.univ.image
            (Conjectures.Bsd.MegaC14C15.Mix.mu l)).card = 4 := by
        intro l _
        rw [Finset.card_image_of_injOn]
        · simp
        · intro j _ j' _ hjj
          exact (hmu l l j j' hjj).2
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
  have hsupmark : ∀ (s : Finset ι)
      (f : ι → Conjectures.Bsd.MegaC14C15.Mix.Frame a),
      (s.sup f).mark = s.biUnion (fun i => (f i).mark) := by
    intro s f
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sup_empty, Finset.biUnion_empty]
      rfl
    | insert i s hi ih =>
      rw [Finset.sup_insert, Finset.biUnion_insert]
      show (f i).mark ∪ (s.sup f).mark =
        (f i).mark ∪ s.biUnion (fun i => (f i).mark)
      rw [ih]
  have hsupslots : ∀ (s : Finset ι)
      (f : ι → Conjectures.Bsd.MegaC14C15.Mix.Frame a),
      (s.sup f).slots = s.biUnion (fun i => (f i).slots) := by
    intro s f
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sup_empty, Finset.biUnion_empty]
      rfl
    | insert i s hi ih =>
      rw [Finset.sup_insert, Finset.biUnion_insert]
      show (f i).slots ∪ (s.sup f).slots =
        (f i).slots ∪ s.biUnion (fun i => (f i).slots)
      rw [ih]
  have hmark : (Conjectures.Bsd.MegaC14C15.Mix.frames p).mark =
      Finset.univ.biUnion (fun i => (p i).fr.mark) :=
    hsupmark Finset.univ (fun i => (p i).fr)
  have hslots : (Conjectures.Bsd.MegaC14C15.Mix.frames p).slots =
      Finset.univ.biUnion (fun i => (p i).fr.slots) :=
    hsupslots Finset.univ (fun i => (p i).fr)
  have haux : (Conjectures.Bsd.MegaC14C15.Mix.frames p).aux =
      Finset.univ.biUnion (fun i => (p i).fr.aux) := by
    have h1 : (Conjectures.Bsd.MegaC14C15.Mix.frames p).aux =
        Conjectures.Bsd.MegaC14C15.Mix.muSupp
          (Finset.univ.biUnion (fun i => (p i).fr.slots)) := by
      show Conjectures.Bsd.MegaC14C15.Mix.muSupp
          (Conjectures.Bsd.MegaC14C15.Mix.frames p).slots = _
      rw [hslots]
    rw [h1]
    ext x
    constructor
    · intro hx
      rw [hmem] at hx
      obtain ⟨l, hl, j, rfl⟩ := hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hl
      apply Finset.mem_biUnion.mpr
      refine ⟨i, Finset.mem_univ i, ?_⟩
      show Conjectures.Bsd.MegaC14C15.Mix.mu l j ∈
        Conjectures.Bsd.MegaC14C15.Mix.muSupp (p i).fr.slots
      rw [hmem]
      exact ⟨l, hi, j, rfl⟩
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      have hi' : x ∈ Conjectures.Bsd.MegaC14C15.Mix.muSupp
          (p i).fr.slots := hi
      rw [hmem] at hi'
      obtain ⟨l, hl, j, rfl⟩ := hi'
      rw [hmem]
      exact ⟨l, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hl⟩, j, rfl⟩
  have haxes : (Conjectures.Bsd.MegaC14C15.Mix.frames p).axes =
      Finset.univ.biUnion (fun i => (p i).fr.axes) := by
    ext x
    have h1 : x ∈ (Conjectures.Bsd.MegaC14C15.Mix.frames p).axes ↔
        x ∈ (Conjectures.Bsd.MegaC14C15.Mix.frames p).mark ∨
          x ∈ (Conjectures.Bsd.MegaC14C15.Mix.frames p).aux :=
      Finset.mem_union
    rw [h1, hmark, haux]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨i, Finset.mem_union_left _ hi⟩
      · exact ⟨i, Finset.mem_union_right _ hi⟩
    · rintro ⟨i, hi⟩
      rcases Finset.mem_union.mp hi with hi | hi
      · exact Or.inl ⟨i, hi⟩
      · exact Or.inr ⟨i, hi⟩
  refine ⟨hmark, hslots, haux, haxes, ?_, ?_, ?_, ?_⟩
  · intro hspread
    rw [haxes, Finset.card_biUnion]
    intro i _ j _ hij
    exact (hspread hij).disj
  · intro hvalid hspread
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [hmark] at hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      exact (hvalid i).color_mark x hi
    · rw [Finset.disjoint_left]
      intro x hx hx'
      rw [hmark] at hx
      rw [haux] at hx'
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx'
      by_cases hij : i = j
      · subst hij
        have hd := (hvalid i).disj
        rw [Finset.disjoint_left] at hd
        exact hd hi hj
      · have hd := (hspread hij).disj
        rw [Finset.disjoint_left] at hd
        exact hd (Finset.mem_union_left _ hi) (Finset.mem_union_right _ hj)
  · rw [haxes]
    exact Finset.card_biUnion_le
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [hmark]
      exact Finset.subset_biUnion_of_mem (fun i => (p i).fr.mark)
        (Finset.mem_univ i)
    · rw [hslots]
      exact Finset.subset_biUnion_of_mem (fun i => (p i).fr.slots)
        (Finset.mem_univ i)
    · rw [haxes]
      exact Finset.subset_biUnion_of_mem (fun i => (p i).fr.axes)
        (Finset.mem_univ i)
