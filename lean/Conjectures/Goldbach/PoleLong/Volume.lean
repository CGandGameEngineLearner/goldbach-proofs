import Mathlib

/-!
Absolute minors, counted on ordered tuples including repetitions.
This is k! times the corresponding unordered volume. Using both
numerator and denominator at the same k removes the factorial.
-/
noncomputable section
namespace HeckeVolume
open Finset Matrix

variable {k : ℕ}

def tuples (k : ℕ) (P : Finset ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ => P

def rows (v : ℕ → Fin k → ℝ) (x : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i => v (x i)

def minor (v : ℕ → Fin k → ℝ) (x : Fin k → ℕ) : ℝ := |(rows v x).det|

def vol (v : ℕ → Fin k → ℝ) (P : Finset ℕ) : ℝ :=
  ∑ x ∈ tuples k P, minor v x

theorem exchange (v : ℕ → Fin k → ℝ) (x : Fin k → ℕ) (p : ℕ) (c : Fin k → ℝ) :
    minor v x * |v p ⬝ᵥ c| ≤
      ∑ j, minor v (Function.update x j p) * |v (x j) ⬝ᵥ c| := by
  let M := rows v x
  have eq (j : Fin k) : M.updateRow j (v p) = rows v (Function.update x j p) := by
    ext i l
    by_cases hi : i = j
    · subst i; simp [rows]
    · simp [M,rows,hi]
  have iden : M.det * (v p ⬝ᵥ c) = ∑ j, (M.updateRow j (v p)).det * (v (x j) ⬝ᵥ c) := by
    have hc := Mᵀ.mulVec_cramer (v p)
    rw [mulVec_transpose, det_transpose] at hc
    calc
      _ = (M.det • v p) ⬝ᵥ c := (smul_dotProduct _ _ _).symm
      _ = Mᵀ.cramer (v p) ⬝ᵥ (M *ᵥ c) := by rw [← hc, dotProduct_mulVec]
      _ = _ := by
        unfold dotProduct
        apply sum_congr rfl
        intro j _
        rw [cramer_transpose_apply]
        rfl
  change |M.det| * _ ≤ _
  rw [← abs_mul, iden]
  apply (abs_sum_le_sum_abs _ _).trans_eq
  exact sum_congr rfl fun j _ => by rw [abs_mul, eq]; rfl

theorem replace_sum (P : Finset ℕ) (p : ℕ) (hp : p ∈ P) (j : Fin k)
    (g : (Fin k → ℕ) → ℝ) (f : ℕ → ℝ) :
    (∑ x ∈ tuples k P, g (Function.update x j p) * f (x j)) =
    ∑ x ∈ tuples k P, if x j = p then g x * (∑ i ∈ P, f i) else 0 := by
  have update_mem (x : Fin k → ℕ) (hx : x ∈ tuples k P) (i : ℕ) (hi : i ∈ P) :
      Function.update x j i ∈ tuples k P := by
    apply Fintype.mem_piFinset.mpr
    intro l
    by_cases h : l = j
    · subst l; simpa using hi
    · rw [Function.update_of_ne h]; exact Fintype.mem_piFinset.mp hx l
  rw [← sum_filter]
  simp_rw [mul_sum]
  rw [← sum_product']
  refine sum_bij' (fun x _ => (Function.update x j p, x j))
    (fun y _ => Function.update y.1 j y.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨update_mem x hx p hp, by simp⟩,
      Fintype.mem_piFinset.mp hx j⟩
  · intro y hy
    obtain ⟨h1,h2⟩ := mem_product.mp hy
    exact update_mem _ (mem_filter.mp h1).1 _ h2
  · intro x _; simp
  · rintro ⟨x,q⟩ h
    have he : x j = p := (mem_filter.mp (mem_product.mp h).1).2
    simp [← he]
  · intros; rfl

theorem count_once (v : ℕ → Fin k → ℝ) (p : ℕ) (x : Fin k → ℕ) :
    (∑ j, if x j = p then minor v x else 0) =
    if (∀ j, x j ≠ p) then 0 else minor v x := by
  by_cases h : ∀ j, x j ≠ p
  · simp [h]
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨j,hj⟩ := h
  rw [sum_eq_single_of_mem j (mem_univ _), ite_eq_left hj]
  intro i _ hij
  split
  · rename_i hi
    have eq : rows v x i = rows v x j := by change v (x i) = v (x j); rw [hi,hj]
    simp [minor, Matrix.det_zero_of_row_eq hij eq]
  · rfl

theorem sensitivity (P : Finset ℕ) (p : ℕ) (hp : p ∈ P) (v : ℕ → Fin k → ℝ)
    (c : Fin k → ℝ) :
    vol v P * |v p ⬝ᵥ c| ≤
      (vol v P - vol v (P.erase p)) * ∑ i ∈ P, |v i ⬝ᵥ c| := by
  have he : tuples k (P.erase p) = (tuples k P).filter (fun x => ∀ j, x j ≠ p) := by
    ext x
    simp only [tuples, Fintype.mem_piFinset, mem_erase, mem_filter, forall_and, and_comm]
  unfold vol
  rw [he, sum_filter, ← sum_sub_distrib, sum_mul, sum_mul]
  apply le_trans (sum_le_sum fun x _ => exchange v x p c)
  rw [sum_comm]
  simp_rw [replace_sum P p hp _ (minor v) (fun i => |v i ⬝ᵥ c|)]
  rw [sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  have aux (j : Fin k) (a : ℝ) :
      (if x j = p then minor v x * a else 0) =
        (if x j = p then minor v x else 0) * a := by split <;> simp
  simp_rw [aux]
  rw [← sum_mul, count_once]
  split <;> simp

theorem log_step (P : Finset ℕ) (p : ℕ) (hp : p ∈ P) (v : ℕ → Fin k → ℝ)
    (h₀ : 0 < vol v (P.erase p)) (h₁ : 0 < vol v P) (c : Fin k → ℝ) :
    |v p ⬝ᵥ c| ≤
      (Real.log (vol v P) - Real.log (vol v (P.erase p))) * ∑ i ∈ P, |v i ⬝ᵥ c| := by
  have h := Real.log_le_sub_one_of_pos (div_pos h₀ h₁)
  rw [Real.log_div h₀.ne' h₁.ne'] at h
  have hs : (vol v P - vol v (P.erase p)) / vol v P ≤
      Real.log (vol v P) - Real.log (vol v (P.erase p)) := by
    rw [sub_div, div_self h₁.ne']
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (sum_nonneg fun i _ => abs_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ h₁, mul_comm]
  exact sensitivity P p hp v c

def powers (k : ℕ) (x : ℕ → ℝ) (p : ℕ) (i : Fin k) : ℝ := x p ^ (i : ℕ)

theorem powers_pos (P : Finset ℕ) (x : ℕ → ℝ) (u : Fin k → ℕ)
    (hu : ∀ i, u i ∈ P) (hx : Function.Injective (x ∘ u)) :
    0 < vol (powers k x) P := by
  refine sum_pos' (fun i _ => abs_nonneg _) ⟨u, Fintype.mem_piFinset.mpr hu, ?_⟩
  exact abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)

-- One logarithm per scan once a nonsingular minor exists.
theorem log_scan (v : ℕ → Fin k → ℝ) (P : ℕ → Finset ℕ) (p : ℕ → ℕ) (n : ℕ)
    (hpos : ∀ j ≤ n, 0 < vol v (P j))
    (hmem : ∀ j < n, p j ∈ P (j+1)) (herase : ∀ j < n, (P (j+1)).erase (p j) = P j)
    (c : ℕ → Fin k → ℝ)
    (hnorm : ∀ j < n, (∑ i ∈ P (j+1), |v i ⬝ᵥ c j|) ≤ 1) :
    (∑ j ∈ range n, |v (p j) ⬝ᵥ c j|) ≤ Real.log (vol v (P n)) - Real.log (vol v (P 0)) := by
  let f j := Real.log (vol v (P j))
  change _ ≤ f n - f 0
  rw [← sum_range_sub f]
  apply sum_le_sum
  intro j hj
  have hjn := mem_range.mp hj
  have h₀ : 0 < vol v ((P (j+1)).erase (p j)) := by
    rw [herase j hjn]; exact hpos j hjn.le
  have h := log_step _ _ (hmem j hjn) v h₀ (hpos _ hjn) (c j)
  rw [herase j hjn] at h
  have hm : vol v (P j) ≤ vol v (P (j+1)) := by
    rw [← herase j hjn]
    exact sum_le_sum_of_subset_of_nonneg
      (fun u hu => Fintype.mem_piFinset.mpr fun i => mem_of_mem_erase (Fintype.mem_piFinset.mp hu i))
      (fun _ _ _ => abs_nonneg _)
  exact h.trans (mul_le_of_le_one_right
    (sub_nonneg.mpr (Real.log_le_log (hpos _ hjn.le) hm)) (hnorm j hjn))

end HeckeVolume
