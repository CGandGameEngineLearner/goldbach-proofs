import Conjectures.TriangleLogSaving.Lc03.Block
import Conjectures.TriangleLogSaving.Lc03.Count

theorem Conjectures.TriangleLogSaving.Lc03 : (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let G := fun S : Finset ℕ => ((rows S).filter Nat.Prime).card
let H := fun S : Finset ℕ => ((rows S).filter fun x => x.minFac^5 ≤ N^2).card
let M := fun S : Finset ℕ => 30*(H S : ℤ) + 10*(G S : ℤ) - 27*(S.card : ℤ)
let valid := fun (r : ℕ) (S T : Fin r → Finset ℕ) =>
  (∀ i, S i ⊆ A ∧ T i ⊆ A ∧ same (S i) (T i) ∧
    (S i).card = 420 ∧ H (S i) = 101 ∧ H (T i) = 101 ∧
    M (S i) = 0 ∧ M (T i) = -10) ∧
  (∀ i j, i ≠ j → Disjoint (S i ∪ T i) (S j ∪ T j))
∀ S T : Fin 12 → Finset ℕ, valid 12 S T →
let table := fun b : Finset (Fin 12) => Finset.univ.biUnion fun i => if i ∈ b then S i else T i
let fits := fun (full : Bool) (s : ℕ) =>
  ∃ (l : ℕ) (a : Finset (Fin l) → ℝ) (X : Fin 12 → Finset (Fin l)) (Y : Finset (Fin 12) → Finset (Fin l)),
    let f := fun T : Finset (Fin l) => ∑ U ∈ T.powerset, a U
    (full = true → ∀ T, f T = 0 ∨ f T = 1) ∧
    (∀ i b, f (X i ∩ Y b) = if 0 ≤ M (table b ∩ (S i ∪ T i)) then 1 else 0) ∧
    (Finset.univ.filter fun U => U ≠ ∅ ∧ a U ≠ 0).card ≤ s
∀ s : ℕ, (fits false s ↔ 12 ≤ s) ∧ (fits true s ↔ 23 ≤ s)) := by
  intro N k col A rows same G H M valid S T hv table fits
  have add (U V : Finset ℕ) (hu : U ⊆ A) (hv : V ⊆ A) (hd : Disjoint U V) :
      M (U ∪ V) = M U + M V := by
    have he : Disjoint (rows U) (rows V) := BoolLC.colDisjoint N k A
      (fun _ hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1) U V hu hv hd
    have hg : G (U ∪ V) = G U + G V := BoolLC.addCount col Nat.Prime U V he
    have hh : H (U ∪ V) = H U + H V := BoolLC.addCount col
      (fun x => x.minFac^5 ≤ N^2) U V he
    dsimp only [M]
    rw [hg,hh,Finset.card_union_of_disjoint hd]
    push_cast
    ring
  have hst (i) : S i ⊆ A ∧ T i ⊆ A ∧ M (S i) = 0 ∧ M (T i) = -10 := by
    obtain ⟨hs,ht,_,_,_,_,h₁,h₂⟩ := hv.1 i
    exact ⟨hs,ht,h₁,h₂⟩
  have he (i : Fin 12) (b) : 0 ≤ M (table b ∩ (S i ∪ T i)) ↔ i ∈ b := by
    simpa only [Finset.singleton_biUnion, Finset.singleton_subset_iff] using
      BoolLC.tab A M (by simp [M,G,H,rows]) add S T hst hv.2 {i} b
  have eq (full : Bool) (s : ℕ) : fits full s ↔ BoolLC.fit full s := by
    dsimp only [fits,BoolLC.fit]
    simp only [he]
  intro s
  rw [eq,eq]
  exact ⟨BoolLC.loc s, BoolLC.lower BoolLC.all_count s, BoolLC.glob s⟩
