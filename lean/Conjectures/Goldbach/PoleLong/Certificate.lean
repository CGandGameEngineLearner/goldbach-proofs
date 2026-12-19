import Conjectures.Goldbach.PoleLong.Repair
import Conjectures.Goldbach.PoleLong.Volume

/-! A sufficient test using only equality of labels and absolute determinants.
For simultaneous applications, the witness may be a subset of a residue class
and the dimension can be larger than required. -/
noncomputable section
namespace HeckeShadow.Partial
open Finset HeckeVolume Matrix
open scoped Classical

def threshold (D : ℕ) : ℕ := (12 * (8 * (2*D+1)))^2

def certified (D : ℕ) (F : Finset ℕ) (p : ℕ) : Prop :=
  threshold D ≤ (F.filter fun i => value i = value p).card ∨
    ∃ S ⊆ F, p ∈ S ∧ ∃ k : ℕ, 2*D+1 ≤ k ∧
      let v := powers k value
      0 < vol v S ∧ (threshold D : ℝ) * (vol v S - vol v (S.erase p)) ≤ vol v S

theorem square_coeff {D k : ℕ} (hk : 2*D+1 ≤ k)
    (L : (Fin (D+1) → ℝ) →L[ℝ] ℝ) :
    ∃ c : Fin k → ℝ, ∀ p, powers k value p ⬝ᵥ c = (L (row D p))^2 := by
  let index (i j : Fin (D+1)) : Fin k := ⟨i.val+j.val,by omega⟩
  let a (i : Fin (D+1)) := L (Pi.single i 1)
  refine ⟨∑ i, ∑ j, Pi.single (index i j) (a i * a j),?_⟩
  intro p
  have rep : L (row D p) = ∑ i : Fin (D+1), value p ^ i.val * a i := by
    have eq : row D p = ∑ i : Fin (D+1), value p ^ i.val • (Pi.single i 1 : Fin (D+1) → ℝ) := by
      ext i
      simp [Pi.single_apply,row]
    rw [eq]
    simp [a,map_sum]
  rw [rep,pow_two,Finset.sum_mul_sum]
  simp only [dotProduct_sum,dotProduct_single,powers,index,pow_add]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem square_le {D : ℕ} {F : Finset ℕ} {p : ℕ} (h : certified D F p)
    (L : (Fin (D+1) → ℝ) →L[ℝ] ℝ) :
    (threshold D:ℝ) * L (row D p)^2 ≤ ∑ i ∈ F, L (row D i)^2 := by
  rcases h with ha|⟨S,hs,hp,k,hk,hpos,hvol⟩
  · let A := F.filter fun i => value i = value p
    calc
      _ ≤ (A.card:ℝ) * L (row D p)^2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (sq_nonneg _)
      _ = ∑ _i ∈ A, L (row D p)^2 := by simp
      _ = ∑ i ∈ A, L (row D i)^2 := by
        apply sum_congr rfl
        intro i hi
        have he : row D i = row D p := by ext j; simp [row,(mem_filter.mp hi).2]
        rw [he]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  · obtain ⟨c,hc⟩ := square_coeff hk L
    let v := powers k value
    have hv := sensitivity S p hp (powers k value) c
    simp only [hc, abs_pow, sq_abs] at hv
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ = (threshold D:ℝ) * (vol v S * (L (row D p))^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (threshold D))
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hvol (sum_nonneg fun _ _ => sq_nonneg _)

theorem log_ratio {n p i : ℕ} (hn : 93 ≤ n)
    (hp : p ∈ central n) (hi : i ∈ central n) : Real.log p / 2 ≤ Real.log i := by
  have h₁ := (mem_Icc.mp (mem_filter.mp hp).1).2
  have h₂ := (mem_Icc.mp (mem_filter.mp hi).1).1
  have hpi : (p:ℝ) ≤ (i:ℝ)^2 := by
    exact_mod_cast (show p ≤ i^2 by nlinarith [show p ≤ 2*i by omega, show 2 ≤ i by omega])
  have hlog := Real.log_le_log (show (0:ℝ) < p by exact_mod_cast (mem_filter.mp hp).2.pos) hpi
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

theorem canDrop_of_certified {n p : ℕ} (hn : 93 ≤ n) (hp : p ∈ central n)
    (hc : certified (deg n) (cls (central n) (tag p)) p) : canDrop n p := by
  intro L q hq
  let r := 8 * (2*deg n+1)
  let F := cls (central n) (tag p)
  let f i := L (row (deg n) i)
  have ha : (12 * (r:ℝ) * |f p|)^2 ≤ ∑ i ∈ F, f i ^ 2 := by
    have hs := square_le hc L
    rw [show threshold (deg n) = (12*r)^2 by rfl] at hs
    push_cast at hs
    rw [mul_pow,sq_abs]
    exact hs
  have hb : |f q|^2 ≤ ∑ i ∈ F, f i ^ 2 := by
    rw [sq_abs]
    exact single_le_sum (f := fun i => f i ^ 2) (fun i _ => sq_nonneg _) hq
  have prod : 12 * (r:ℝ) * |f p| * |f q| ≤ ∑ i ∈ F, f i ^ 2 := by
    nlinarith [sq_nonneg (12 * (r:ℝ) * |f p| - |f q|)]
  change 6 * (r:ℝ) * |Real.log p * f p| * |f q| ≤ ∑ i ∈ F, Real.log i * f i ^ 2
  rw [abs_mul,abs_of_nonneg (Real.log_natCast_nonneg _)]
  calc
    _ = Real.log p / 2 * (12 * (r:ℝ) * |f p| * |f q|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left prod (div_nonneg (Real.log_natCast_nonneg p) (by norm_num))
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (log_ratio hn hp (mem_filter.mp hi).1) (sq_nonneg _)

def exceptions (n : ℕ) := (central n).filter fun p =>
  ¬ certified (deg n) (cls (central n) (tag p)) p

theorem failure_sum {n : ℕ} (hn : 93 ≤ n) (hf : ¬ GoalAt n) :
    ∃ p ∈ exceptions n, ∃ q ∈ exceptions n, p + q = n := by
  obtain ⟨p,hp,hq,hp',hq'⟩ := failure_heavy_pair hn hf
  have hu := (mem_Icc.mp (mem_filter.mp hp).1).2
  exact ⟨p,mem_filter.mpr ⟨hp,mt (canDrop_of_certified hn hp) hp'⟩,
    n-p,mem_filter.mpr ⟨hq,mt (canDrop_of_certified hn hq) hq'⟩,by omega⟩

/-- A shared set of exceptional primes controls all the failures in a block. -/
theorem failures_in_block (I W : Finset ℕ) (hi : ∀ n ∈ I, 93 ≤ n)
    (hw : ∀ n ∈ I, exceptions n ⊆ W) :
    (I.filter fun n => ¬ GoalAt n).card ≤ W.card ^ 2 := by
  let pairs := (W ×ˢ W).image (fun pq => pq.1 + pq.2)
  have hs : (I.filter fun n => ¬ GoalAt n) ⊆ pairs := by
    intro n hn
    obtain ⟨hn,hf⟩ := mem_filter.mp hn
    obtain ⟨p,hp,q,hq,he⟩ := failure_sum (hi n hn) hf
    exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hw n hn hp,hw n hn hq⟩,he⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_product,pow_two]

end HeckeShadow.Partial
