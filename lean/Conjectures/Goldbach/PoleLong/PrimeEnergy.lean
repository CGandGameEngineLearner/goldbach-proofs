import Conjectures.Goldbach.PoleLong.PrimeFrame

/-! Logarithmic energy of the squared labels. All arguments of log off the
diagonal are positive rationals. We set the diagonal contribution to zero. -/
noncomputable section
namespace HeckeShadow.Jacobi
open Finset
open scoped Classical

def loss (i j : ℕ) : ℝ :=
  if i = j then 0 else Real.log (16/(value i^2 - value j^2)^2)
def charge (S : Finset ℕ) (i : ℕ) := ∑ j ∈ S, loss i j
def energy (S : Finset ℕ) := ∑ i ∈ S, charge S i
def proper (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, Nat.Prime i) ∧ Set.InjOn (fun i => |value i|) S

variable {S T : Finset ℕ} {i j : ℕ}

theorem proper.subset (hs : proper S) (ht : T ⊆ S) : proper T :=
  ⟨fun _ h => hs.1 _ (ht h), hs.2.mono (coe_subset.mpr ht)⟩

theorem sample_proper {Y : ℕ} {a : Fin 30} (ha : a.val.Coprime 30) :
    proper (samples Y a) := ⟨fun _ hi => (sample_info ha hi).2.2.1,abs_inj ha⟩

theorem loss_symm (i j : ℕ) : loss i j = loss j i := by
  unfold loss
  by_cases h : i = j
  · subst j; rfl
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h),sub_sq_comm]

theorem proper.diff (hs : proper S) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    value i^2 - value j^2 ≠ 0 := by
  intro he
  apply hne
  apply hs.2 hi hj
  exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by rw [sq_abs,sq_abs,sub_eq_zero.mp he])

theorem loss_nonneg (hs : proper S) (hi : i ∈ S) (hj : j ∈ S) : 0 ≤ loss i j := by
  unfold loss
  split
  · exact le_rfl
  · rename_i hn
    have hi' := pow_le_one₀ (abs_nonneg _) (prime_value_bound (hs.1 i hi)) (n:=2)
    have hj' := pow_le_one₀ (abs_nonneg _) (prime_value_bound (hs.1 j hj)) (n:=2)
    rw [sq_abs] at hi' hj'
    have h : |value i^2-value j^2| ≤ 1 :=
      abs_le.mpr ⟨by linarith [sq_nonneg (value i)],by linarith [sq_nonneg (value j)]⟩
    apply Real.log_nonneg
    apply (one_le_div (sq_pos_of_ne_zero (hs.diff hi hj hn))).mpr
    nlinarith [sq_abs (value i^2-value j^2),abs_nonneg (value i^2-value j^2)]

theorem charge_nonneg (hs : proper S) (hi : i ∈ S) : 0 ≤ charge S i :=
  sum_nonneg fun _ hj => loss_nonneg hs hi hj

theorem energy_mono (hs : proper S) (ht : T ⊆ S) : energy T ≤ energy S := by
  unfold energy
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht fun _ hi _ => charge_nonneg hs hi)
  exact sum_le_sum fun _ hi =>
    sum_le_sum_of_subset_of_nonneg ht fun _ hj _ => loss_nonneg hs (ht hi) hj

theorem energy_insert (hi : i ∉ S) :
    energy (insert i S) = energy S + 2*charge S i := by
  have he (j : ℕ) : charge (insert i S) j = loss i j + charge S j := by
    rw [charge,sum_insert hi,loss_symm j i]; rfl
  rw [energy,sum_insert hi]
  simp_rw [he,sum_add_distrib]
  rw [show loss i i = 0 by simp [loss],energy,charge]
  ring

theorem charge_condition {A : ℝ} (hs : proper S) (hi : i ∈ S)
    (h : charge (S.erase i) i ≤ A) : condition S i (Real.exp A) := by
  have ht (j : ℕ) (hj : j ∈ S.erase i) :
      4 ≤ Real.exp (loss i j) * (value i-value j)^2 := by
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    have hpos := sq_pos_of_ne_zero (hs.diff hi hj hn.symm)
    rw [loss,ite_eq_right hn.symm,Real.exp_log (by positivity),div_mul_eq_mul_div,
      le_div_iff₀ hpos,sq_sub_sq,mul_pow]
    have h₁ := prime_value_bound (hs.1 i hi)
    have h₂ := prime_value_bound (hs.1 j hj)
    have hu : |value i + value j| ≤ 2 := by linarith [abs_add_le (value i) (value j)]
    have hb : (value i+value j)^2 ≤ 4 :=
      by nlinarith [sq_abs (value i+value j),abs_nonneg (value i+value j)]
    nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (value i-value j))]
  have hp := prod_le_prod₀ (s:=S.erase i) (fun _ _ => by norm_num : ∀ _ ∈ S.erase i, (0:ℝ) ≤ 4) ht
  rw [prod_const,card_erase_of_mem hi,prod_mul_distrib,← Real.exp_sum] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h)
    (prod_nonneg fun _ _ => sq_nonneg _))

end HeckeShadow.Jacobi
