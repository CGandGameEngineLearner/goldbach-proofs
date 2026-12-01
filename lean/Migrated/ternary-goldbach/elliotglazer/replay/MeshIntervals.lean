import FlexibleRows

namespace GoldbachBoxes

def MeshInterval (s : Slab) (rows : Array Box) (sizes : Array Nat) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → Box.withMesh s rows[i]! sizes[i]!

theorem MeshInterval.one (s : Slab) (rows : Array Box) (sizes : Array Nat) (i m : Nat)
    (size_eq : sizes[i]! = m) (row : Box.withMesh s rows[i]! m) : MeshInterval s rows sizes i (i+1) := by
  intro j lo hi
  have eqn : j=i := by omega
  subst j
  rw [size_eq]
  exact row

theorem MeshInterval.join {s : Slab} {rows : Array Box} {sizes : Array Nat} {a b c : Nat}
    (l : MeshInterval s rows sizes a b) (r : MeshInterval s rows sizes b c) :
    MeshInterval s rows sizes a c := by
  intro i lo hi
  by_cases h : i < b
  · exact l i lo h
  · exact r i (Nat.le_of_not_lt h) hi

theorem MeshInterval.all {s : Slab} {rows : Array Box} {sizes : Array Nat} {k : Nat}
    (size_eq : rows.size=k) (h : MeshInterval s rows sizes 0 k) :
    ∀ i, i < rows.size → Box.withMesh s rows[i]! sizes[i]! := by
  intro i hi
  exact h i (Nat.zero_le _) (size_eq ▸ hi)

#print axioms MeshInterval.join
end GoldbachBoxes
