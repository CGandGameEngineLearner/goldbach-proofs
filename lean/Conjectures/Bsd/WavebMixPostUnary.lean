import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

theorem Conjectures.Bsd.WavebMixPostUnary :
    (∀ {a : ℕ}, 0 < a → ∀ p q : Conjectures.Bsd.MegaC14C15.Mix.Post a, p.fr.mark = {p.z} ∧ p.fr.slots = {p.lane} ∧ p.fr.aux = Conjectures.Bsd.MegaC14C15.Mix.muSupp {p.lane} ∧ p.fr.axes = {p.z} ∪ Conjectures.Bsd.MegaC14C15.Mix.muSupp {p.lane} ∧ p.z ∈ p.fr.axes ∧ p.u ∈ p.fr.axes ∧ p.z ≠ p.u ∧ p.fr.axes.card ≤ 5 ∧ (p.fr.Valid ↔ Conjectures.Bsd.SeedEcTower.color p.z = Conjectures.Bsd.SeedEcTower.Color.E ∧ p.z ∉ Conjectures.Bsd.MegaC14C15.Mix.muSupp {p.lane}) ∧ (p.Apart q ↔ Disjoint p.fr.axes q.fr.axes) ∧ ¬ p.Apart p ∧ (p.Twin q → p.lane.1 = q.lane.1 ∧ p.Apart q) ∧ (∀ (i : ℕ) (l : Conjectures.Bsd.MegaC14C15.Mix.Lane a), (Conjectures.Bsd.MegaC14C15.Mix.Frame.unary i l).mark = {Conjectures.Bsd.MegaC14C15.Mix.xi i} ∧ (Conjectures.Bsd.MegaC14C15.Mix.Frame.unary i l).slots = {l} ∧ (Conjectures.Bsd.MegaC14C15.Mix.Frame.unary i l).axes.card ≤ 5 ∧ ((Conjectures.Bsd.MegaC14C15.Mix.Frame.unary i l).axes.card = 5 ↔ Conjectures.Bsd.MegaC14C15.Mix.xi i ∉ Conjectures.Bsd.MegaC14C15.Mix.muSupp {l})) ∧ ∀ i j : Fin a, (Conjectures.Bsd.MegaC14C15.Mix.startPost i).z = Conjectures.Bsd.MegaC14C15.Mix.xi i.val ∧ (Conjectures.Bsd.MegaC14C15.Mix.startPost i).u = 8 * i.val + 2 ∧ (Conjectures.Bsd.MegaC14C15.Mix.startPost i).lane = (i, 0) ∧ (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val → (Conjectures.Bsd.MegaC14C15.Mix.startPost i).Apart (Conjectures.Bsd.MegaC14C15.Mix.startPost j)) ∧ (j.val = i.val + 1 → ¬ (Conjectures.Bsd.MegaC14C15.Mix.startPost i).Apart (Conjectures.Bsd.MegaC14C15.Mix.startPost j)) ∧ (i.val = j.val + 1 → ¬ (Conjectures.Bsd.MegaC14C15.Mix.startPost i).Apart (Conjectures.Bsd.MegaC14C15.Mix.startPost j))) := by
  classical
  intro a ha p q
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
  have haux : ∀ (b : Conjectures.Bsd.MegaC14C15.Mix.Frame a),
      b.aux = Conjectures.Bsd.MegaC14C15.Mix.muSupp b.slots := fun _ => rfl
  have haxes : ∀ (b : Conjectures.Bsd.MegaC14C15.Mix.Frame a),
      b.axes = b.mark ∪ b.aux := fun _ => rfl
  have hfrmark : p.fr.mark = {p.z} := rfl
  have hfrslots : p.fr.slots = {p.lane} := rfl
  have hfraux : p.fr.aux =
      Conjectures.Bsd.MegaC14C15.Mix.muSupp {p.lane} := rfl
  have hfraxes : p.fr.axes = {p.z} ∪
      Conjectures.Bsd.MegaC14C15.Mix.muSupp {p.lane} := rfl
  have hzmem : p.z ∈ p.fr.axes := by
    rw [hfraxes]; exact Finset.mem_union_left _ (Finset.mem_singleton_self p.z)
  have humem : p.u ∈ p.fr.axes := by
    rw [hfraxes]
    apply Finset.mem_union_right
    rw [hmem]
    exact ⟨p.lane, Finset.mem_singleton_self p.lane, 0, rfl⟩
  have hzne : p.z ≠ p.u := by
    intro heq
    have h1 : p.z % 8 = 0 := by
      unfold Conjectures.Bsd.MegaC14C15.Mix.Post.z
        Conjectures.Bsd.MegaC14C15.Mix.xi
      omega
    have h2 : p.u % 8 = 2 := by
      unfold Conjectures.Bsd.MegaC14C15.Mix.Post.u
        Conjectures.Bsd.MegaC14C15.Mix.mu
      omega
    rw [heq] at h1
    omega
  have hcard5 : ∀ (i : ℕ) (l : Conjectures.Bsd.MegaC14C15.Mix.Lane a),
      (Conjectures.Bsd.MegaC14C15.Mix.Frame.unary i l).axes.card ≤ 5 ∧
      ((Conjectures.Bsd.MegaC14C15.Mix.Frame.unary i l).axes.card = 5 ↔
        Conjectures.Bsd.MegaC14C15.Mix.xi i ∉
          Conjectures.Bsd.MegaC14C15.Mix.muSupp {l}) := by
    intro i l
    have hax : (Conjectures.Bsd.MegaC14C15.Mix.Frame.unary i l).axes =
        {Conjectures.Bsd.MegaC14C15.Mix.xi i} ∪
          Conjectures.Bsd.MegaC14C15.Mix.muSupp {l} := rfl
    have hc : (Conjectures.Bsd.MegaC14C15.Mix.muSupp {l}).card = 4 := by
      rw [hcard]; simp
    rw [hax]
    constructor
    · have hsub : {Conjectures.Bsd.MegaC14C15.Mix.xi i} ∪
          Conjectures.Bsd.MegaC14C15.Mix.muSupp {l} ⊆
          insert (Conjectures.Bsd.MegaC14C15.Mix.xi i)
            (Conjectures.Bsd.MegaC14C15.Mix.muSupp {l}) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · rw [Finset.mem_singleton] at hx
          rw [hx]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hx
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le
        (Conjectures.Bsd.MegaC14C15.Mix.xi i)
        (Conjectures.Bsd.MegaC14C15.Mix.muSupp {l})
      rw [hc] at h2
      omega
    · constructor
      · intro heq hmemxi
        have hunion : {Conjectures.Bsd.MegaC14C15.Mix.xi i} ∪
            Conjectures.Bsd.MegaC14C15.Mix.muSupp {l} =
            Conjectures.Bsd.MegaC14C15.Mix.muSupp {l} :=
          Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hmemxi)
        rw [hunion, hc] at heq
        omega
      · intro hnot
        have hdisj : Disjoint {Conjectures.Bsd.MegaC14C15.Mix.xi i}
            (Conjectures.Bsd.MegaC14C15.Mix.muSupp {l}) :=
          Finset.disjoint_singleton_left.mpr hnot
        rw [Finset.card_union_of_disjoint hdisj, hc]
        simp
  have hstartaxes : ∀ i : Fin a,
      (Conjectures.Bsd.MegaC14C15.Mix.startPost i).fr.axes =
        {8 * i.val} ∪ Conjectures.Bsd.MegaC14C15.Mix.muSupp {(i, 0)} := by
    intro i
    rfl
  have hbound : ∀ (i : Fin a) (x : ℕ),
      x ∈ (Conjectures.Bsd.MegaC14C15.Mix.startPost i).fr.axes →
      8 * i.val ≤ x ∧ x ≤ 8 * i.val + 8 := by
    intro i x hx
    rw [hstartaxes] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [Finset.mem_singleton] at hx
      omega
    · rw [hmem] at hx
      obtain ⟨l, hl, j, hj⟩ := hx
      rw [Finset.mem_singleton] at hl
      subst hl
      have hjb := j.isLt
      unfold Conjectures.Bsd.MegaC14C15.Mix.mu at hj
      simp at hj
      omega
  have hcommon : ∀ i j : Fin a, j.val = i.val + 1 →
      8 * i.val + 8 ∈
        (Conjectures.Bsd.MegaC14C15.Mix.startPost i).fr.axes ∧
      8 * i.val + 8 ∈
        (Conjectures.Bsd.MegaC14C15.Mix.startPost j).fr.axes := by
    intro i j hj
    constructor
    · rw [hstartaxes]
      apply Finset.mem_union_right
      rw [hmem]
      refine ⟨(i, 0), Finset.mem_singleton_self (i, 0), 3, ?_⟩
      unfold Conjectures.Bsd.MegaC14C15.Mix.mu
      simp
    · rw [hstartaxes]
      apply Finset.mem_union_left
      rw [Finset.mem_singleton]
      omega
  refine ⟨hfrmark, hfrslots, hfraux, hfraxes, hzmem, humem, hzne,
    (hcard5 p.idx p.lane).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hv
      refine ⟨hv.color_mark p.z ?_, ?_⟩
      · rw [hfrmark]; exact Finset.mem_singleton_self p.z
      · have hd := hv.disj
        rw [hfrmark, hfraux] at hd
        exact Finset.disjoint_singleton_left.mp hd
    · rintro ⟨hcolor, hnot⟩
      refine ⟨?_, ?_⟩
      · intro i hi
        rw [hfrmark, Finset.mem_singleton] at hi
        rw [hi]; exact hcolor
      · rw [hfrmark, hfraux]
        exact Finset.disjoint_singleton_left.mpr hnot
  · constructor
    · intro h
      exact h.disj
    · intro h
      exact ⟨h⟩
  · intro h
    have hd := h.disj
    rw [Finset.disjoint_left] at hd
    exact hd hzmem hzmem
  · intro h
    exact ⟨h.axis, h.apart⟩
  · intro i l
    exact ⟨rfl, rfl, (hcard5 i l).1, (hcard5 i l).2⟩
  · intro i j
    refine ⟨rfl, ?_, rfl, ?_, ?_, ?_⟩
    · unfold Conjectures.Bsd.MegaC14C15.Mix.startPost
        Conjectures.Bsd.MegaC14C15.Mix.Post.u
        Conjectures.Bsd.MegaC14C15.Mix.mu
      simp
    · intro hdiff
      refine ⟨?_⟩
      rw [Finset.disjoint_left]
      intro x hx hx'
      have h1 := hbound i x hx
      have h2 := hbound j x hx'
      rcases hdiff with hdiff | hdiff <;> omega
    · intro hj hap
      have hc := hcommon i j hj
      have hd := hap.disj
      rw [Finset.disjoint_left] at hd
      exact hd hc.1 hc.2
    · intro hi hap
      have hc := hcommon j i hi
      have hd := hap.disj
      rw [Finset.disjoint_left] at hd
      exact hd hc.2 hc.1
