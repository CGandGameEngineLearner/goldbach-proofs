import Conjectures.TriangleLogSaving.Lc03.Fit
import Conjectures.TriangleLogSaving.Lc03.Lower

-- Disjoint blocks and column arithmetic adapted from uctpexx-hs,
-- Conjectures.TriangleLogSaving.Lc04 (verified SHA256 623c14e8d484d106e6ae31fb5a22a89ba3a336df124bc114b777ca879f50f0a1).
namespace BoolLC
theorem tab {r : ℕ} (A : Finset ℕ) (M : Finset ℕ → ℤ)
    (h0 : M ∅ = 0)
    (hadd : ∀ S T, S ⊆ A → T ⊆ A → Disjoint S T → M (S ∪ T) = M S + M T)
    (S T : Fin r → Finset ℕ)
    (hv : ∀ i, S i ⊆ A ∧ T i ⊆ A ∧ M (S i) = 0 ∧ M (T i) = -10)
    (hd : ∀ i j, i ≠ j → Disjoint (S i ∪ T i) (S j ∪ T j))
    (I b : Finset (Fin r)) :
    0 ≤ M ((Finset.univ.biUnion fun i => if i ∈ b then S i else T i) ∩
      I.biUnion (fun i => S i ∪ T i)) ↔ I ⊆ b := by
  let Y := fun i => if i ∈ b then S i else T i
  have sy (i) : Y i ⊆ S i ∪ T i := by
    unfold Y
    split
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have ya (I : Finset (Fin r)) : I.biUnion Y ⊆ A := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.union_subset (hv i).1 (hv i).2.1) (sy i hi)
  have eq : (Finset.univ.biUnion Y ∩ I.biUnion (fun i => S i ∪ T i)) = I.biUnion Y := by
    ext x
    constructor
    · intro hx
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hx
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h₁
      obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp h₂
      have e : i = j := by_contra fun ne => Finset.disjoint_left.mp (hd i j ne) (sy i hi) hxj
      exact Finset.mem_biUnion.mpr ⟨i,e.symm ▸ hj,hi⟩
    · intro hx
      obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hxi⟩,
        Finset.mem_biUnion.mpr ⟨i,hi,sy i hxi⟩⟩
  rw [eq]
  suffices aux : ∀ L : Finset (Fin r), M (L.biUnion Y) ≤ 0 ∧
      (0 ≤ M (L.biUnion Y) ↔ L ⊆ b) from (aux I).2
  intro L
  induction L using Finset.induction_on with
  | empty => simp [h0]
  | @insert i L hi ih =>
    have dy : Disjoint (Y i) (L.biUnion Y) := by
      refine Finset.disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hx'
      exact Finset.disjoint_left.mp (hd i j (by rintro rfl; contradiction)) (sy i hx) (sy j hxj)
    have hsub := (sy i).trans (Finset.union_subset (hv i).1 (hv i).2.1)
    rw [Finset.biUnion_insert, hadd _ _ hsub (ya L) dy, Finset.insert_subset_iff]
    by_cases hb : i ∈ b
    · have hm : M (Y i) = 0 := by simpa [Y,hb] using (hv i).2.2.1
      simp only [hm,zero_add,hb,true_and]
      exact ih
    · have hm : M (Y i) = -10 := by simpa [Y,hb] using (hv i).2.2.2
      simp only [hm, hb, false_and, iff_false]
      omega

theorem colDisjoint (N k : ℕ)
    (A : Finset ℕ) (ha : ∀ i ∈ A, i < k)
    (S T : Finset ℕ) (hs : S ⊆ A) (ht : T ⊆ A) (hd : Disjoint S T) :
    let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
    Disjoint (S.biUnion col) (T.biUnion col) := by
  intro col
  refine Finset.disjoint_left.mpr fun x h₁ h₂ => ?_
  obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp h₁
  obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp h₂
  obtain ⟨a,_,ha'⟩ := Finset.mem_image.mp hxi
  obtain ⟨b,_,hb'⟩ := Finset.mem_image.mp hxj
  have he : (i + k*a) % k = (j + k*b) % k := congrArg (· % k) (by omega)
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha i (hs hi)),
    Nat.mod_eq_of_lt (ha j (ht hj))] at he
  exact Finset.disjoint_left.mp hd hi (he.symm ▸ hj)

theorem addCount (col : ℕ → Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (S T : Finset ℕ) (hd : Disjoint (S.biUnion col) (T.biUnion col)) :
    (((S ∪ T).biUnion col).filter p).card =
      ((S.biUnion col).filter p).card + ((T.biUnion col).filter p).card := by
  rw [Finset.union_biUnion, Finset.filter_union, Finset.card_union_of_disjoint]
  exact hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
end BoolLC
