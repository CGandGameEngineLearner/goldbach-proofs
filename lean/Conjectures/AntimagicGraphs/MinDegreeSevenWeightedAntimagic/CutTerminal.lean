import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.CutBase
import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.CutTable

namespace WAM.CutWitness
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : CutWitness G)

lemma dx_le_degree (x : C.X) : C.dx x ≤ G.degree (x : V) := by
  unfold dx
  rw [← G.card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype _)
    (s := univ.filter (fun y : C.Y => G.Adj x y))]
  apply card_le_card
  intro y hy
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
  exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hv).2

lemma dy_degree_of_cross (hc : C.allCross) (y : C.Y) : C.dy y = G.degree (y : V) := by
  unfold dy
  rw [← G.card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype _)
    (s := univ.filter (fun x : C.X => G.Adj x y))]
  apply congrArg Finset.card
  ext v
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_map.mp h
    exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2.symm
  · intro h
    have ha := ((G.mem_neighborFinset _ _).mp h).symm
    have hx := (hc v y ha).mpr y.property
    exact mem_map.mpr ⟨⟨v, hx⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩

lemma sum_row (x : C.X) (d : ℕ) :
    (∑ y : C.Y, if G.Adj x y then d else 0) = d * C.dx x := by
  unfold dx
  rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]

lemma terminal_col (y : C.Y) :
    ∃ u : C.X → ℕ, (∑ x, u x) = 12 ∧ ∀ x,
      u x ≤ (if G.Adj x y then 3 else 0) + (if C.m x = y then 9 else 0) ∧
      (0 < u x → G.Adj x y) ∧ (∀ z, C.m z = y → 0 < u x → x = z) := by
  by_cases he : ∃ x, C.m x = y
  · obtain ⟨v, rfl⟩ := he
    refine ⟨fun x => if x = v then 12 else 0, by simp, ?_⟩
    intro x
    by_cases hx : x = v
    · subst x
      simp [C.adj v, C.inj.eq_iff, eq_comm]
    · simp [hx]
  · obtain ⟨B, hB, hc⟩ := exists_subset_card_eq (C.four y)
    refine ⟨fun x => if x ∈ B then 3 else 0, ?_, ?_⟩
    · rw [← sum_filter, show univ.filter (fun x => x ∈ B) = B by ext; simp, sum_const, hc]
      rfl
    · intro x
      by_cases hx : x ∈ B
      · have ha := (mem_filter.mp (hB hx)).2
        simp [hx, ha, show ∀ z, C.m z ≠ y from fun z h => he ⟨z, h⟩]
      · simp [hx]

lemma terminals :
    ∃ f : C.Y → C.X, (∀ x, f (C.m x) = x) ∧ (∀ y, G.Adj (f y) y) ∧
      ∀ x, C.dt f x ≤ 1 + (C.dx x + 2) / 4 := by
  choose u hu hv using C.terminal_col
  let w := fun x y => u y x
  have hle : ∀ x y, w x y ≤ 12 := by
    intro x y
    apply (hv y x).1.trans
    split <;> split <;> decide
  obtain ⟨T, ht, hpos, hround⟩ :=
    CutRound.roundTable w hle 1 (fun y => hu y)
  choose f hf using fun y => card_eq_one.mp (ht y)
  have hp : ∀ y, 0 < u y (f y) := fun y => hpos y (f y) (by simp [hf])
  refine ⟨f, fun x => (hv (C.m x) _).2.2 x rfl (hp _),
    fun y => (hv y _).2.1 (hp _), ?_⟩
  intro x
  have hw : ∑ y, w x y ≤ 3 * C.dx x + 9 := by
    calc
      _ ≤ ∑ y : C.Y, ((if G.Adj x y then 3 else 0) + (if C.m x = y then 9 else 0)) :=
        sum_le_sum (fun y _ => (hv y x).1)
      _ = _ := by rw [sum_add_distrib, C.sum_row, sum_ite_eq, ite_eq_left (mem_univ _)]
  have hr := (hround x).1
  have heq : univ.filter (fun y => x ∈ T y) = univ.filter (fun y => f y = x) := by
    ext y; simp [hf, eq_comm]
  rw [heq] at hr
  unfold dt
  omega

end WAM.CutWitness
