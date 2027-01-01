import Conjectures.LanglandsBridges.Assembly.TranslatedSeed

namespace LiuEisenstein.RowBudget
open Matrix Finset
variable {G I S : Type} [Group G] {F : S → Type} [∀ v, Field (F v)] {m : ℕ}

/-- On a supported cell δᵢg = pk the row of δᵢ is the parabolic scalar
multiplied by the row of k g⁻¹. A rational nonzero entry controls its total
order by the product formula, independently of the choice of i and p. -/
theorem characterUpper (ν : ∀ v, F v → ℤ) (laws : ∀ v, OrderLaws (ν v))
    (R : ∀ v, G →* Matrix (Fin m) (Fin m) (F v)) (o : Fin m)
    (Q K : Subgroup G) (δ : I → G) (W : Q →* Multiplicative ℤ)
    (poles : ∀ g, ∃ E : S →₀ ℕ, ∀ v j l, -(E v : ℤ) ≤ ν v (R v g j l))
    (compact : ∃ B : S →₀ ℕ, ∀ k ∈ K, ∀ v j l, -(B v : ℤ) ≤ ν v (R v k j l))
    (line : ∀ p : Q, ∀ v j, j ≠ o → R v p.val o j = 0)
    (deg : ∀ p : Q, ∃ D : S →₀ ℤ, (∀ v, ν v (R v p.val o o) = D v) ∧ (W p).toAdd = total D)
    (rat : ∀ i, ∃ j, ∃ A : S →₀ ℤ, total A = 0 ∧ ∀ v,
      R v (δ i) o j ≠ 0 ∧ ν v (R v (δ i) o j) = A v) :
    ∀ g, ∃ c : ℕ, ∀ i (p : Q), p.val⁻¹ * (δ i * g) ∈ K → (W p).toAdd ≤ (c : ℤ) := by
  classical
  intro g
  obtain ⟨E,hE⟩ := poles g⁻¹
  obtain ⟨B,hB⟩ := compact
  refine ⟨cost (B + E),?_⟩
  intro i p hp
  obtain ⟨j,A,ha,hj⟩ := rat i
  obtain ⟨D,hD,hd⟩ := deg p
  let k := p.val⁻¹ * (δ i * g)
  have decomp : δ i = p.val * (k * g⁻¹) := by simp [k,mul_assoc]
  have bnd (v) : D v ≤ A v + ((B + E) v : ℤ) := by
    have he : R v (δ i) o j = R v p.val o o * R v (k * g⁻¹) o j := by
      rw [decomp,map_mul,Matrix.mul_apply]
      exact sum_eq_single_of_mem o (mem_univ _) fun l _ hl => by rw [line p v l hl, zero_mul]
    obtain ⟨nz,ord⟩ := hj v
    rw [he] at nz ord
    rw [(laws v).mul _ _ (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),hD] at ord
    have lo := fh_mat (ν v) (laws v).zero (laws v).mul (laws v).add (B v) (E v)
      (by positivity) (by positivity) (R v k) (R v g⁻¹) (hB k hp v) (hE v) o j
    rw [← map_mul] at lo
    rw [Finsupp.add_apply,Nat.cast_add]
    omega
  let U := (B + E).mapRange (fun x : ℕ => (x : ℤ)) (by simp)
  have le : total D ≤ total (A + U) := by
    apply Finsupp.sum_le_sum_index (f₁ := D) (f₂ := A + U) (h := fun _ z => z)
    · intro v; exact bnd v
    · exact fun _ _ _ _ h => h
    · exact fun _ _ => rfl
  have add : total (A + U) = total A + total U :=
    Finsupp.sum_add_index' (h := fun _ z => z) (fun _ => rfl) (fun _ _ _ => rfl)
  have cast : total U = (cost (B + E) : ℤ) := by
    unfold total U cost
    rw [Finsupp.sum_mapRange_index (by simp)]
    simp [Finsupp.sum]
  rw [add,ha,zero_add,cast] at le
  exact hd.trans_le le

#print axioms characterUpper
end LiuEisenstein.RowBudget
