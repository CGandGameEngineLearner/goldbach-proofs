import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.CutTerminal

namespace WAM.CutWitness
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : CutWitness G)

structure ControlCol (p : Option C.X) (f : C.Y → C.X) (y : C.Y) (u : C.X → ℕ) : Prop where
  total : ∑ x, u x = 24
  upper : ∀ x, u x ≤ 8
  pos : ∀ x, 0 < u x → 6 ≤ u x ∧ G.Adj x y ∧ x ≠ f y ∧ p ≠ some x
  full : ∀ x : C.X, p = none → G.Adj x y → f y ≠ x → C.dy y ≤ 5 →
    6 ≤ u x ∧ (C.dy y = 4 → 8 ≤ u x)

lemma control_col (h : ∀ x : V, 7 ≤ G.degree x) (p : Option C.X) (hp : C.designateOk p)
    (f : C.Y → C.X) (hf : ∀ y, G.Adj (f y) y) (y : C.Y) :
    ∃ u : C.X → ℕ, C.ControlCol p f y u := by
  let A := univ.filter (fun x : C.X => G.Adj x y)
  let L := (A.erase (f y)).filter (fun x => p ≠ some x)
  have hA : f y ∈ A := mem_filter.mpr ⟨mem_univ _, hf y⟩
  have ht : (A.erase (f y)).card = C.dy y - 1 := card_erase_of_mem hA
  have hL : p = none → L.card = C.dy y - 1 := by
    intro h0
    simpa [L, h0] using ht
  have hl : 3 ≤ L.card := by
    by_cases h0 : p = none
    · rw [hL h0]
      have h4 : 4 ≤ C.dy y := C.four y
      omega
    · have h7 : 7 ≤ C.dy y := by rw [C.dy_degree_of_cross (hp h0).1]; exact h y
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp h0
      have hu : (A.erase (f y)).erase v ⊆ L := by
        intro x hx
        obtain ⟨hne, hx'⟩ := mem_erase.mp hx
        exact mem_filter.mpr ⟨hx', by simp [hv, Ne.symm hne]⟩
      have hh := card_le_card hu
      have hle := pred_card_le_card_erase (s := A.erase (f y)) (a := v)
      omega
  have hB : ∃ B : Finset C.X, ∃ d : ℕ, B ⊆ L ∧ 6 ≤ d ∧ d ≤ 8 ∧
      B.card * d = 24 ∧ (L.card ≤ 4 → B = L) ∧ (L.card = 3 → d = 8) := by
    by_cases h3 : L.card = 3
    · exact ⟨L, 8, Subset.rfl, by decide, le_rfl, by rw [h3], fun _ => rfl, fun _ => rfl⟩
    · obtain ⟨B, hb, h4⟩ := exists_subset_card_eq (show 4 ≤ L.card by omega)
      exact ⟨B, 6, hb, le_rfl, by decide, by rw [h4],
        fun ht' => eq_of_subset_of_card_le hb (by omega), fun h' => (h3 h').elim⟩
  obtain ⟨B, d, hb, hd, hd', hbd, hb', h3⟩ := hB
  refine ⟨fun x => if x ∈ B then d else 0, ?_⟩
  constructor
  · rw [← sum_filter, show univ.filter (fun x => x ∈ B) = B by ext; simp,
      sum_const, smul_eq_mul, hbd]
  · intro x; split <;> omega
  · intro x hu
    by_cases hx : x ∈ B
    · obtain ⟨he, hp'⟩ := mem_filter.mp (hb hx)
      obtain ⟨hne, hx'⟩ := mem_erase.mp he
      rw [ite_eq_left hx]
      exact ⟨hd, (mem_filter.mp hx').2, hne, hp'⟩
    · simp [hx] at hu
  · intro x h0 hadj hne h5
    have hc := hL h0
    have hx : x ∈ L := mem_filter.mpr
      ⟨mem_erase.mpr ⟨Ne.symm hne, mem_filter.mpr ⟨mem_univ _, hadj⟩⟩, by simp [h0]⟩
    rw [hb' (by omega), ite_eq_left hx]
    exact ⟨hd, fun h4 => le_of_eq (h3 (by omega)).symm⟩

lemma ctrl_upper (p : Option C.X) (f : C.Y → C.X) (hm : ∀ x, f (C.m x) = x)
    (u : C.Y → C.X → ℕ) (hc : ∀ y, C.ControlCol p f y (u y)) (x : C.X) :
    (∑ y, u y x) + 8 ≤ 8 * G.degree (x : V) := by
  calc
    _ = ∑ y : C.Y, (u y x + (if C.m x = y then 8 else 0)) := by
      rw [sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _)]
    _ ≤ ∑ y : C.Y, (if G.Adj x y then 8 else 0) := by
      apply sum_le_sum
      intro y _
      by_cases h : 0 < u y x
      · obtain ⟨-, ha, hne, -⟩ := (hc y).pos x h
        have hn : C.m x ≠ y := by
          rintro rfl
          exact hne (hm x).symm
        simpa [hn, ha] using (hc y).upper x
      · by_cases he : C.m x = y
        · subst y; simp [Nat.eq_zero_of_not_pos h, C.adj x]
        · simp [Nat.eq_zero_of_not_pos h, he]
    _ ≤ _ := by rw [C.sum_row]; exact Nat.mul_le_mul_left _ (C.dx_le_degree x)

lemma ctrl_lower (f a b : C.Y → C.X) (x : C.X) (u : C.Y → ℕ)
    (ha : ∀ y, a y = x → 6 ≤ u y) (hb : ∀ y, b y = x → 6 ≤ u y)
    (P : C.Y → Prop) [DecidablePred P] (d : ℕ)
    (hs : ∀ y : C.Y, G.Adj x y → f y ≠ x → P y → d ≤ u y) :
    6 * C.dj a b x + d * ((C.rem f a b x).filter P).card ≤ ∑ y, u y := by
  let S := univ.filter (fun y => a y = x ∨ b y = x)
  let T := (C.rem f a b x).filter P
  have hd : Disjoint S T := by
    refine disjoint_left.mpr ?_
    intro y hy hz
    obtain ⟨-, -, h1, h2⟩ := (mem_filter.mp (mem_filter.mp hz).1).2
    exact (mem_filter.mp hy).2.elim h1 h2
  have hu : (∑ _ ∈ S, 6) + (∑ _ ∈ T, d) ≤ ∑ y, u y := by
    calc
      _ ≤ (∑ y ∈ S, u y) + ∑ y ∈ T, u y := by
        apply Nat.add_le_add
        · exact sum_le_sum fun y hy => (mem_filter.mp hy).2.elim (ha y) (hb y)
        · apply sum_le_sum
          intro y hy
          obtain ⟨hy', hpy⟩ := mem_filter.mp hy
          obtain ⟨hadj, hne, -⟩ := (mem_filter.mp hy').2
          exact hs y hadj hne hpy
      _ ≤ _ := by rw [← sum_union hd]; exact sum_le_sum_of_subset (subset_univ _)
  rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, Nat.mul_comm S.card, Nat.mul_comm T.card] at hu
  exact hu

end WAM.CutWitness
