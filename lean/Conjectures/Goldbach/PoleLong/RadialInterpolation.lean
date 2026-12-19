import Mathlib

/-! Interpolation at a centre with geometrically separated radii.
The points can lie on either side. The norm bound has no degree factor. -/
noncomputable section
namespace HeckeShadow.Radial
open Finset Polynomial
variable {v : ℕ → ℝ} {z : ℝ} {S : Finset ℕ} {a : ℕ}

def radius (v : ℕ → ℝ) (z : ℝ) (i : ℕ) : ℝ := |v i - z|

def separated (v : ℕ → ℝ) (z : ℝ) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    radius v z i ≠ radius v z j ∧
      (4 * radius v z i ≤ radius v z j ∨ 4 * radius v z j ≤ radius v z i)

theorem separated.subset {T : Finset ℕ} (h : separated v z S) (ht : T ⊆ S) :
    separated v z T := fun i hi j hj => h i (ht hi) j (ht hj)

theorem separated.inj (h : separated v z S) : Set.InjOn v S := by
  intro i hi j hj he
  by_contra hn
  exact (h i hi j hj hn).1 (by rw [radius,radius,he])

def weight (v : ℕ → ℝ) (z : ℝ) (S : Finset ℕ) (i : ℕ) :=
  eval z (Lagrange.basis S v i)

theorem sum_weights (h : separated v z S) (hs : S.Nonempty) :
    ∑ i ∈ S, weight v z S i = 1 := by
  unfold weight
  rw [← eval_finsetSum, Lagrange.sum_basis h.inj hs, eval_one]

theorem weight_insert {i : ℕ} (ha : a ∉ S) (hi : i ∈ S) :
    weight v z (insert a S) i = ((z - v a) / (v i - v a)) * weight v z S i := by
  have hne : a ≠ i := by rintro rfl; contradiction
  unfold weight Lagrange.basis
  rw [erase_insert_of_ne hne, prod_insert (by simp [ha]), eval_mul,
    Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, div_eq_mul_inv]
  ring

/-- Adding an inner node contracts each of the old weights. -/
theorem tail_bound (ha : a ∉ S) {t : ℝ}
    (hd : ∀ i ∈ S, (t+1)*radius v z a ≤ radius v z i) :
    t * ∑ i ∈ S, |weight v z (insert a S) i| ≤ ∑ i ∈ S, |weight v z S i| := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [weight_insert ha hi, abs_mul, ← mul_assoc]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [abs_div,abs_sub_comm z,← mul_div_assoc]
  by_cases hz : |v i - v a| = 0
  · simp [hz]
  apply (div_le_iff₀ (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz))).mpr
  have h := hd i hi
  unfold radius at h
  linarith [abs_sub_le (v i) (v a) z]

theorem norm_bound (h : separated v z S) :
    ∑ i ∈ S, |weight v z S i| ≤ 3 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl | hs
    · simp
    obtain ⟨a,ha,hmin⟩ := S.exists_min_image (radius v z) hs
    have hd (i : ℕ) (hi : i ∈ S.erase a) :
        ((3:ℝ)+1)*radius v z a ≤ radius v z i := by
      obtain ⟨hne,hi⟩ := mem_erase.mp hi
      obtain ⟨hne',hr⟩ := h a ha i hi hne.symm
      rcases hr with hr|hr
      · linarith
      · linarith [lt_of_le_of_ne (hmin i hi) hne', show 0 ≤ radius v z a from abs_nonneg _]
    have ht := tail_bound (notMem_erase a S) (t := 3) hd
    rw [insert_erase ha] at ht
    have hb := ht.trans (ih _ (erase_ssubset ha) (h.subset (erase_subset _ _)))
    have he := sum_weights h hs
    rw [← sum_erase_add _ _ ha] at he ⊢
    have hu := abs_sum_le_sum_abs (fun i => weight v z S i) (S.erase a)
    have hv := abs_le.mp (hu.trans (show ∑ i ∈ S.erase a, |weight v z S i| ≤ 1 by linarith))
    have hw : |weight v z S a| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith

theorem expansion (h : separated v z S) (g : ℝ[X]) (hg : g.natDegree < S.card) :
    eval z g = ∑ i ∈ S, eval (v i) g * weight v z S i := by
  have hd : g.degree < ↑S.card := degree_le_natDegree.trans_lt (by exact_mod_cast hg)
  have he := congrArg (eval z) (Lagrange.eq_interpolate h.inj hd)
  simpa only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, weight] using he

theorem interpolate_bound (h : separated v z S) (g : ℝ[X]) (hg : g.natDegree < S.card)
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ i ∈ S, |eval (v i) g| ≤ M) :
    |eval z g| ≤ 3*M := by
  rw [expansion h g hg]
  calc
    _ ≤ ∑ i ∈ S, |eval (v i) g * weight v z S i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, |weight v z S i| * M := sum_le_sum fun i hi => by
      rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_left (hm i hi) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (norm_bound h) hM

end HeckeShadow.Radial
