import Conjectures.Goldbach.PoleLong.PrimeSigned

/-! A lower frame bound from interpolation after adversarial removals.
The hypothesis uses products of squared distances, with no fixed grid. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset Polynomial
open scoped Classical

def condition (T : Finset ℕ) (i : ℕ) (B : ℝ) : Prop :=
  4^(T.card-1) ≤ B * ∏ j ∈ T.erase i, (value i - value j)^2

def robust (S : Finset ℕ) (D H : ℕ) (B : ℝ) : Prop :=
  ∀ Z ⊆ S, Z.card < H →
    ∃ T ⊆ S \ Z, T.card = D+1 ∧ ∀ i ∈ T, condition T i B

variable {S T : Finset ℕ} {B z : ℝ} {D H : ℕ}

theorem weight_sq (hi : Set.InjOn value T) (hp : ∀ j ∈ T, Nat.Prime j)
    (hz : |z| ≤ 1) {i : ℕ} (hit : i ∈ T) (hc : condition T i B) :
    (Radial.weight value z T i)^2 ≤ B := by
  have hd : 0 < ∏ j ∈ T.erase i, (value i - value j)^2 := by
    apply prod_pos
    intro j hj
    obtain ⟨hne,hjt⟩ := mem_erase.mp hj
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => hne (hi hjt hit h.symm)))
  unfold Radial.weight Lagrange.basis
  rw [eval_prod,← prod_pow]
  simp only [Lagrange.basisDivisor,eval_mul,eval_C,eval_sub,eval_X,mul_pow,inv_pow,
    prod_mul_distrib,prod_inv_distrib]
  rw [inv_mul_le_iff₀ hd,mul_comm _ B]
  refine le_trans ?_ hc
  rw [← card_erase_of_mem hit,← prod_const]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j hj => ?_
  have h := prime_value_bound (hp j (mem_of_mem_erase hj))
  have hb : |z-value j| ≤ 2 := by linarith [abs_sub z (value j)]
  nlinarith [sq_abs (z-value j),abs_nonneg (z-value j)]

theorem robust_point (hs : Set.InjOn value S) (hp : ∀ j ∈ S, Nat.Prime j)
    (hr : robust S D H B) (hz : |z| ≤ 1)
    {g : ℝ[X]} (hg : g.natDegree ≤ D) :
    H ≤ (S.filter fun i => (eval z g)^2 ≤
      ((D:ℝ)+1)^2 * B * (eval (value i) g)^2).card := by
  by_contra! h
  let Z := S.filter fun i => (eval z g)^2 ≤ ((D:ℝ)+1)^2 * B * (eval (value i) g)^2
  obtain ⟨T,ht,hc,hcond⟩ := hr Z (filter_subset _ _) h
  have hts : T ⊆ S := ht.trans sdiff_subset
  have hi := hs.mono (coe_subset.mpr hts)
  obtain ⟨i,hit,hmax⟩ := T.exists_max_image (fun j => (eval (value j) g)^2)
    (card_pos.mp (by omega))
  have hd : (eval z g)^2 ≤ ((D:ℝ)+1)^2 * B * (eval (value i) g)^2 := by
    rw [lagrange hi (by omega : g.natDegree < T.card) z]
    refine (sum_mul_sq_le_sq_mul_sq T (fun j => eval (value j) g)
      (fun j => Radial.weight value z T j)).trans ?_
    have hu := T.sum_le_card_nsmul _ _ hmax
    have hv := T.sum_le_card_nsmul _ B (fun j hj =>
      weight_sq hi (fun u hu => hp u (hts hu)) hz hj (hcond j hj))
    rw [nsmul_eq_mul,hc,Nat.cast_add,Nat.cast_one] at hu hv
    exact (mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq (by ring)
  exact (mem_sdiff.mp (ht hit)).2 (mem_filter.mpr ⟨hts hit,hd⟩)

theorem frame (hs : Set.InjOn value S) (hp : ∀ j ∈ S, Nat.Prime j)
    (hB : 0 ≤ B) (hr : robust S D H B) (hz : |z| ≤ 1)
    {g : ℝ[X]} (hg : g.natDegree ≤ D) :
    (H:ℝ) * (eval z g)^2 ≤ ((D:ℝ)+1)^2 * B * ∑ i ∈ S, (eval (value i) g)^2 := by
  let A := ((D:ℝ)+1)^2 * B
  let Z := S.filter fun i => (eval z g)^2 ≤ A * (eval (value i) g)^2
  have hm : H ≤ Z.card := robust_point hs hp hr hz hg
  calc
    _ ≤ (Z.card:ℝ)*(eval z g)^2 :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _)
    _ = ∑ _i ∈ Z, (eval z g)^2 := by simp
    _ ≤ ∑ i ∈ Z, A * (eval (value i) g)^2 :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => sq_nonneg _) (by unfold A; positivity)

end HeckeShadow.Jacobi
