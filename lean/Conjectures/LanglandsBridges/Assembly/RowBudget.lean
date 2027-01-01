import Conjectures.LanglandsBridges.BridgeV1AdelicFlagHeightAndGrowth

/-!
The row height uses only nonzero entries. A change of the adelic argument
acts on the right by the same matrix for every row. Its forward and inverse
pole costs control the change in total degree **independently of the row**.

The convention ν(0) = 0 is the one used by the imported flag estimates.
All degrees below are integers; the local orders already include residue degree.
-/
namespace LiuEisenstein.RowBudget
open Matrix Finset

variable {m : ℕ} {K : Type} [Field K]

structure OrderLaws (ν : K → ℤ) : Prop where
  zero : ν 0 = 0
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x + ν y
  add : ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν x) (ν y) ≤ ν (x+y)

/-- Exactly the two fields of the local minimum in the shifted matrix task. -/
def MinAt (ν : K → ℤ) (x : Fin m → K) (l : ℤ) : Prop :=
  (∃ b, x b ≠ 0 ∧ ν (x b) = l) ∧ ∀ b, x b ≠ 0 → l ≤ ν (x b)

theorem MinAt.unique {ν : K → ℤ} {x : Fin m → K} {l l' : ℤ}
    (h : MinAt ν x l) (h' : MinAt ν x l') : l = l' := by
  obtain ⟨b,hb,rfl⟩ := h.1
  obtain ⟨c,hc,rfl⟩ := h'.1
  exact le_antisymm (h.2 c hc) (h'.2 b hb)

theorem minAt_exists (ν : K → ℤ) (x : Fin m → K) (hx : x ≠ 0) :
    ∃ l, MinAt ν x l := by
  classical
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  let T := univ.filter (fun i => x i ≠ 0)
  have ne : T.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  obtain ⟨k,hk,le⟩ := Finset.exists_min_image T (fun i => ν (x i)) ne
  exact ⟨_,⟨k,(mem_filter.mp hk).2,rfl⟩,fun i hi => le i (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩

/-- Normalize by a nonzero pivot before applying `fh_sum`. This remains valid
when l > 0 and some entries vanish, unlike applying an unshifted minimum. -/
theorem minAt_mul_lower {ν : K → ℤ} (laws : OrderLaws ν) {x : Fin m → K} {l : ℤ}
    (hx : MinAt ν x l) (A : Matrix (Fin m) (Fin m) K) (E : ℕ)
    (hA : ∀ i j, -(E : ℤ) ≤ ν (A i j)) (j : Fin m) (hj : (x ᵥ* A) j ≠ 0) :
    l - E ≤ ν ((x ᵥ* A) j) := by
  obtain ⟨k,hk,eq⟩ := hx.1
  have ord (z : K) (hz : z ≠ 0) : ν (z / x k) = ν z - l := by
    have h := laws.mul _ _ (div_ne_zero hz hk) hk
    rw [div_mul_cancel₀ _ hk, eq] at h
    omega
  have hnorm (i : Fin m) : -(0 : ℤ) ≤ ν (x i / x k) := by
    by_cases e : x i = 0
    · simp [e,laws.zero]
    · rw [ord _ e]; have := hx.2 i e; omega
  have h := fh_sum ν laws.zero laws.add (0 + E) (by omega)
    (fun i => x i / x k * A i j) univ (fun i _ =>
      fh_mul ν laws.zero laws.mul 0 E (by omega) (by omega) _ _ (hnorm i) (hA i j))
  have e : ∑ i, x i / x k * A i j = (x ᵥ* A) j / x k := by
    rw [Matrix.vecMul_apply_eq_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, ord _ hj] at h
  omega

theorem minAt_mul_compare {ν : K → ℤ} (laws : OrderLaws ν) {x : Fin m → K} {l : ℤ}
    (hx : MinAt ν x l) (A B : Matrix (Fin m) (Fin m) K) (hAB : A * B = 1) (E : ℕ)
    (bound : ∀ i j, -(E : ℤ) ≤ ν (A i j) ∧ -(E : ℤ) ≤ ν (B i j)) :
    ∃ l', MinAt ν (x ᵥ* A) l' ∧ |l' - l| ≤ E := by
  have back : (x ᵥ* A) ᵥ* B = x := by rw [vecMul_vecMul, hAB, vecMul_one]
  obtain ⟨k,hk,ek⟩ := hx.1
  have ne : x ᵥ* A ≠ 0 := by
    intro e
    rw [e, zero_vecMul] at back
    exact hk (congrFun back.symm k)
  obtain ⟨l',hy⟩ := minAt_exists ν _ ne
  obtain ⟨j,hj,ej⟩ := hy.1
  have lo := minAt_mul_lower laws hx A E (fun i j => (bound i j).1) j hj
  have hi := minAt_mul_lower laws hy B E (fun i j => (bound i j).2) k (by rwa [back])
  rw [back, ek] at hi
  rw [ej] at lo
  exact ⟨l',hy,abs_le.mpr ⟨by omega,by omega⟩⟩

variable {V : Type} {F : V → Type} [∀ v, Field (F v)]

def total (L : V →₀ ℤ) : ℤ := L.sum fun _ z => z
def cost (E : V →₀ ℕ) : ℕ := E.sum fun _ z => z

theorem total_compare {L L' : V →₀ ℤ} {E : V →₀ ℕ}
    (h : ∀ v, |L' v - L v| ≤ E v) : |total L' - total L| ≤ cost E := by
  classical
  let T := (L.support ∪ L'.support) ∪ E.support
  have s : L.support ⊆ T := subset_trans subset_union_left subset_union_left
  have s' : L'.support ⊆ T := subset_trans subset_union_right subset_union_left
  have se : E.support ⊆ T := subset_union_right
  unfold total cost
  rw [L.sum_of_support_subset s _ (fun _ _ => rfl),
      L'.sum_of_support_subset s' _ (fun _ _ => rfl),
      E.sum_of_support_subset se _ (fun _ _ => rfl), ← sum_sub_distrib, Nat.cast_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => h v)

/-- The target row automatically has a finite minimum divisor. -/
theorem changeArgument (ν : ∀ v, F v → ℤ) (laws : ∀ v, OrderLaws (ν v))
    (x : ∀ v, Fin m → F v) (L : V →₀ ℤ) (hx : ∀ v, MinAt (ν v) (x v) (L v))
    (A B : ∀ v, Matrix (Fin m) (Fin m) (F v)) (hAB : ∀ v, A v * B v = 1)
    (E : V →₀ ℕ) (bound : ∀ v i j, -(E v : ℤ) ≤ ν v (A v i j) ∧ -(E v : ℤ) ≤ ν v (B v i j)) :
    ∃ L' : V →₀ ℤ, (∀ v, MinAt (ν v) (x v ᵥ* A v) (L' v)) ∧
      (∀ v, |L' v - L v| ≤ E v) ∧ |total L' - total L| ≤ cost E := by
  classical
  choose l hl hd using fun v => minAt_mul_compare (laws v) (hx v) (A v) (B v) (hAB v) (E v) (bound v)
  have fin : (Function.support l).Finite := by
    refine (L.support ∪ E.support).finite_toSet.subset ?_
    intro v hv
    by_contra h
    have z : L v = 0 ∧ E v = 0 := by simpa [Finsupp.mem_support_iff] using h
    have b := hd v
    rw [z.1,z.2] at b
    exact hv (by simpa using b)
  let L' := Finsupp.ofSupportFinite l fin
  exact ⟨L',hl,hd,total_compare (L := L) (L' := L') (E := E) hd⟩

#print axioms minAt_mul_compare
#print axioms changeArgument
end LiuEisenstein.RowBudget
