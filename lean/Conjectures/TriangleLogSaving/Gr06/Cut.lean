import Conjectures.TriangleLogSaving.Gr06.Table
import Conjectures.TriangleLogSaving.Gr06.Mask

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace PairV

open scoped Topology

open Crown
open EngineV

theorem wp : 0 < wheel :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primesLE hp).pos

def restricted (T : ℕ) (i : Fin 7) (b : Bool) :=
  wins (scale*T) (rows ∩ (towers i \ removed i b)) (chosen ∩ (towers i \ removed i b))
    (valAt (model T))

theorem wide {T : ℕ} (i : Fin 7) (z : Var → ℕ) : restricted T i true z := by
  simp [restricted,removed,wins,dry]

private theorem sliceEq {T : ℕ} (ht : 1 ≤ T) {z : Var → ℕ} :
    z ∈ grid Var T wheel → ∀ i,
     rowok T i z ↔ wins (scale*T) (rows ∩ towers i) (chosen ∩ towers i) (valAt (model T)) z := by
  have tt := @table T z ht
  generalize (z ∈ grid Var T wheel) = P at tt ⊢
  intro hz i
  have sm : (univ.filter fun k : K => groupOf k.1 ∈ ({i} : Finset _)) = towers i := by
    simp [towers]
  have sp : (chosen.filter fun k => groupOf k.1 ∈ ({i} : Finset _)) = chosen ∩ towers i := by
    ext; simp [towers]
  have a := tt hz {i}
  rw [sm,sp] at a
  simp only [mem_singleton,forall_eq] at a
  rw [← a]
  refine and_congr_left fun _ => ⟨fun h k hk => h k (mem_inter.mp hk).2,?_⟩
  intro h k hk p hp
  obtain ⟨j,hj,he,eq⟩ := allrows (sample (model T) z) k
  have hj' : j ∈ towers i := by simpa [towers,he] using (show groupOf k.1 = i by simpa [towers] using hk)
  change ¬ (p:ℤ) ∣ test k (sample (model T) z)
  rw [← eq]; exact h j (mem_inter.mpr ⟨hj,hj'⟩) p hp

theorem kept {T : ℕ} (ht : 1 ≤ T) {z : Var → ℕ} :
    z ∈ grid Var T wheel → ∀ i, rowok T i z → restricted T i false z := by
  have s := @sliceEq T ht z
  generalize (z ∈ grid Var T wheel) = P at s ⊢
  intro hz i hr
  obtain ⟨h,h'⟩ := (s hz i).mp hr
  exact ⟨fun k hk => h k (mem_inter.mpr ⟨(mem_inter.mp hk).1,(mem_sdiff.mp (mem_inter.mp hk).2).1⟩),
    fun k hk => h' k (mem_inter.mpr ⟨(mem_inter.mp hk).1,(mem_sdiff.mp (mem_inter.mp hk).2).1⟩)⟩

theorem rolled (T : ℕ) (i : Fin 7) (z : Var → ℕ) (x : ℕ) :
    restricted T i false (repl .roll z x) ↔ restricted T i false z := by
  have eq (k) (hk : k ∈ towers i \ removed i false) :
      valAt (model T) k (repl .roll z x) = valAt (model T) k z := by
    have hk' : ¬ k.2.val < 3 := by
      intro h; exact (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨(mem_sdiff.mp hk).1,.inr h⟩)
    rw [affine (model T) k,fixed _ hk',zero_mul,add_zero]
  unfold restricted wins dry
  exact and_congr (forall_congr' fun k => forall_congr' fun h => by rw [eq k (mem_inter.mp h).2])
    (forall_congr' fun k => forall_congr' fun h => by rw [eq k (mem_inter.mp h).2])

theorem measureRows {T : ℕ} (ht : 1 ≤ T) {z : Var → ℕ} :
    z ∈ grid Var T wheel →
    (wins (scale*T) rows chosen (valAt (model T)) z ↔ ∀ i, rowok T i z) ∧
    ∀ i b, (wins (scale*T) (rows \ removed i b) (chosen \ removed i b)
     (valAt (model T)) z ↔ (∀ j, j ≠ i → rowok T j z) ∧ restricted T i b z) := by
  have tt := @sliceEq T ht z
  generalize (z ∈ grid Var T wheel) = P at tt ⊢
  intro hz
  constructor
  · constructor
    · rintro ⟨h,k⟩ i
      exact (tt hz i).mpr ⟨fun j hj => h j (mem_inter.mp hj).1,fun j hj => k j (mem_inter.mp hj).1⟩
    intro h
    have t (j : K) : j ∈ towers (groupOf j.1) := by simp [towers]
    exact ⟨fun j hj => ((tt hz _).mp (h _)).1 j (mem_inter.mpr ⟨hj,t j⟩),
      fun j hj => ((tt hz _).mp (h _)).2 j (mem_inter.mpr ⟨hj,t j⟩)⟩
  intro i b
  have inR {S : Finset K} {j : Fin 7} (hn : j ≠ i) : S ∩ towers j ⊆ S \ removed i b := by
    intro k hk
    obtain ⟨hs,ht'⟩ := mem_inter.mp hk
    exact mem_sdiff.mpr ⟨hs,fun h => hn (Eq.trans (by simpa [towers] using ht' :
      groupOf k.1 = j).symm (by simpa [towers] using (mem_filter.mp h).1))⟩
  constructor
  · rintro ⟨h,k⟩
    refine ⟨fun j hj => (tt hz j).mpr ⟨fun a ha => h _ (inR hj ha),fun a ha => k _ (inR hj ha)⟩,?_,?_⟩
    · exact fun a ha => h a (mem_sdiff.mpr ⟨(mem_inter.mp ha).1,(mem_sdiff.mp (mem_inter.mp ha).2).2⟩)
    · exact fun a ha => k a (mem_sdiff.mpr ⟨(mem_inter.mp ha).1,(mem_sdiff.mp (mem_inter.mp ha).2).2⟩)
  rintro ⟨h,k⟩
  have t (j : K) : j ∈ towers (groupOf j.1) := by simp [towers]
  constructor
  · intro j hj
    obtain ⟨hs,hc⟩ := mem_sdiff.mp hj
    by_cases e : groupOf j.1 = i
    · exact k.1 j (mem_inter.mpr ⟨hs,mem_sdiff.mpr ⟨by simp [towers,e],hc⟩⟩)
    exact ((tt hz _).mp (h _ e)).1 j (mem_inter.mpr ⟨hs,t j⟩)
  intro j hj
  obtain ⟨hs,hc⟩ := mem_sdiff.mp hj
  by_cases e : groupOf j.1 = i
  · exact k.2 j (mem_inter.mpr ⟨hs,mem_sdiff.mpr ⟨by simp [towers,e],hc⟩⟩)
  exact ((tt hz _).mp (h _ e)).2 j (mem_inter.mpr ⟨hs,t j⟩)

end PairV
