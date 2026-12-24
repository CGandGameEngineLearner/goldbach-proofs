import Mathlib
import Conjectures.SierksmaTverberg.FourPartBilinearRankLowerBound.HighDimMain

/- Convert the unordered partition count of Tomás Correia to the unique-block
membership and subtype cardinality in the platform target. The six supporting
modules retain their MIT notices and source locations. -/

theorem Conjectures.SierksmaTverberg.FourPartBilinearRankLowerBound : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  exact
    ∀ (d : ℕ), 1 ≤ d →
      ∀ P : Fin (3 * (d + 1) + 1) → (Fin d → ℝ),
        2 ^ ((d + 1) + ((d + 1) + 1) / 2) ≤ 6 * TverbergCount d 4 P) := by
  classical
  intro valid count d hd P
  have equiv (F : Finset (Finset (Fin (3*(d+1)+1)))) :
      F ∈ SierksmaTv42.tverbergPartitions 4 P ↔ valid d 4 P F := by
    rw [SierksmaTv42.mem_tverbergPartitions_iff]
    unfold SierksmaTv42.IsTverbergPartition SierksmaTv42.IsPartitionInto
    constructor
    · rintro ⟨⟨hc,ne,pair,all⟩,z⟩
      refine ⟨hc,ne,?_,z⟩
      intro i
      have mem : i ∈ F.biUnion id := by rw [all]; exact Finset.mem_univ _
      obtain ⟨B,hB,hb⟩ := Finset.mem_biUnion.mp mem
      exact ⟨B,⟨hB,hb⟩,fun C hC =>
        pair.elim hC.1 hB fun dis => Finset.disjoint_left.mp dis hC.2 hb⟩
    · rintro ⟨hc,ne,uniq,z⟩
      refine ⟨⟨hc,ne,?_,?_⟩,z⟩
      · intro B hB C hC diff
        apply Finset.disjoint_left.mpr
        intro j hj hk
        exact diff ((uniq j).unique ⟨hB,hj⟩ ⟨hC,hk⟩)
      · apply Finset.eq_univ_of_forall
        intro i
        obtain ⟨B,hB,_⟩ := uniq i
        exact Finset.mem_biUnion.mpr ⟨B,hB.1,hB.2⟩
  have cnt : count d 4 P = SierksmaTv42.tverbergCount 4 P := by
    unfold count SierksmaTv42.tverbergCount
    let e : {F // valid d 4 P F} ≃ ↥(SierksmaTv42.tverbergPartitions 4 P) :=
      ⟨fun F => ⟨F.val,(equiv F.val).mpr F.property⟩,
       fun F => ⟨F.val,(equiv F.val).mp F.property⟩,
       fun _ => rfl, fun _ => rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [cnt]
  exact SierksmaTv42.theorem_highdim_all d P
