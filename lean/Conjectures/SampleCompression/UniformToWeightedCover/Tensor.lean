import Conjectures.SampleCompression.UniformToWeightedCover.Blocks
namespace SC32
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {n : ℕ}

def cell (w : Sample X → ℝ) (z : ℝ) (T : Sample X) (f : X → Bool) (S : Sample X) :=
  if T ⊆ S ∧ fits f S then w S * z^T.card else 0

def revenue (w : Sample X → ℝ) (z : ℝ) (D : Table X) :=
  ∑ T, ∑ S, cell w z T (D T) S

def optimal (w : Sample X → ℝ) (z : ℝ) (D : Table X) :=
  ∀ T f, (∑ S, cell w z T f S) ≤ ∑ S, cell w z T (D T) S

lemma best (w : Sample X → ℝ) (z : ℝ) : ∃ D, optimal w z D := by
  have h (T : Sample X) := exists_max_image (univ : Finset (X → Bool))
    (fun f => ∑ S, cell w z T f S) univ_nonempty
  choose D _ hD using h
  exact ⟨D, fun T f => hD T f (mem_univ _)⟩

lemma unpack_score (w : Sample X → ℝ) (z : ℝ) (D : Table X) :
    revenue w z D = ∑ S, w S * ∑ T ∈ S.powerset, if fits (D T) S then z^T.card else 0 := by
  unfold revenue
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  have hs : S.powerset = univ.filter (fun T => T ⊆ S) := by ext; simp
  rw [hs,sum_filter,mul_sum]
  apply sum_congr rfl
  intro T _
  by_cases h : T ⊆ S <;> by_cases e : fits (D T) S <;> simp [cell,h,e]

variable {w : Sample X → ℝ} {z : ℝ} {D : Table X}
variable (hw : ∀ S, 0 ≤ w S) (hz : 0 ≤ z)
include hw hz

lemma cell_pos (T : Sample X) (f : X → Bool) (S : Sample X) :
    0 ≤ cell w z T f S := by
  unfold cell
  split
  · exact mul_nonneg (hw S) (pow_nonneg hz _)
  · exact le_rfl

lemma revenue_pos (D : Table X) : 0 ≤ revenue w z D :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => cell_pos hw hz _ _ _

def pay (w : Sample X → ℝ) (z : ℝ) (A : Table (Fin n × X))
    (s t : Fin n → Sample X) :=
  ∏ i, cell w z (t i) (fun x => A (assemble t) (i,x)) (s i)

lemma tensor (hd : optimal w z D) (A : Table (Fin n × X))
    (F : Finset (Fin n → Sample X)) :
    (∑ s ∈ F, ∑ t, pay w z A s t) ≤ (revenue w z D)^n := by
  rw [sum_comm]
  have rhs : (revenue w z D)^n =
      ∏ _ : Fin n, ∑ T, ∑ S, cell w z T (D T) S := by simp [revenue]
  rw [rhs,Fintype.prod_sum]
  apply sum_le_sum
  intro t _
  let f (i : Fin n) (x : X) := A (assemble t) (i,x)
  calc
    _ ≤ ∑ s, pay w z A s t := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prod_nonneg (fun _ _ => cell_pos hw hz _ _ _))
    _ = ∏ i, ∑ S, cell w z (t i) (f i) S := by rw [Fintype.prod_sum]; rfl
    _ ≤ _ := prod_le_prod₀ (fun i _ => sum_nonneg (fun S _ => cell_pos hw hz _ _ _))
      (fun i _ => hd (t i) (f i))

lemma payment (A : Table (Fin n × X)) (s : Fin n → Sample X) {k : ℕ}
    (h : served A k (assemble s)) :
    (∏ i, w (s i)) * z^k ≤ ∑ t, pay w z A s t := by
  obtain ⟨T,hT,hk,hf⟩ := h
  obtain ⟨t,rfl⟩ := split_key T
  refine le_trans ?_ (single_le_sum (f := fun u => pay w z A s u)
    (fun u _ => prod_nonneg fun i _ => cell_pos hw hz _ _ _) (mem_univ t))
  rw [← hk,size,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply le_of_eq
  apply prod_congr rfl
  intro i _
  refine (ite_eq_left ⟨?_,?_⟩).symm
  · rintro ⟨x,y⟩ h
    exact (member ..).mp (hT ((member ..).mpr h))
  · intro x y h
    exact hf (i,x) y ((member ..).mpr h)

end
end SC32
