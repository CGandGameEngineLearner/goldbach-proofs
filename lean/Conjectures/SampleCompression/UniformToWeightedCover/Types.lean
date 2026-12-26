import Conjectures.SampleCompression.UniformToWeightedCover.Blocks
namespace SC32
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {n : ℕ}

def freq (s : Fin n → Sample X) (S : Sample X) : Fin (n+1) :=
  ⟨(univ.filter (fun i => s i = S)).card, Nat.lt_succ_of_le
    ((card_filter_le ..).trans (by simp))⟩

lemma freq_prod (w : Sample X → ℝ) (s : Fin n → Sample X) :
    (∏ i, w (s i)) = ∏ S, w S ^ (freq s S).val := by
  rw [← prod_fiberwise univ s (fun i => w (s i))]
  apply prod_congr rfl
  intro S _
  unfold freq
  rw [← prod_const]
  apply prod_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

lemma group_bound (n : ℕ) {w : Sample X → ℝ} (hw : ∀ S, 0 ≤ w S) (B : ℝ)
    (pos : 0 ≤ B)
    (h : ∀ (F : Finset (Fin n → Sample X)) (v : ℝ), 0 ≤ v →
      (∀ s ∈ F, (∏ i, w (s i)) = v) → 0 < v → F.card * v ≤ B) :
    (∑ S, w S)^n ≤ ((n:ℝ)+1)^(Fintype.card (Sample X)) * B := by
  have eq : (∑ S, w S)^n = ∑ s : Fin n → Sample X, ∏ i, w (s i) := by
    simpa using Fintype.prod_sum (fun (_ : Fin n) (S : Sample X) => w S)
  rw [eq,← sum_fiberwise univ freq (fun s : Fin n → Sample X => ∏ i, w (s i))]
  calc
    _ ≤ ∑ _ : Sample X → Fin (n+1), B := by
      apply sum_le_sum
      intro a _
      let F := univ.filter (fun s : Fin n → Sample X => freq s = a)
      let v := ∏ S, w S ^ (a S).val
      have hv : 0 ≤ v := prod_nonneg fun S _ => pow_nonneg (hw S) _
      have e (s : Fin n → Sample X) (hs : s ∈ F) : (∏ i, w (s i)) = v := by
        rw [freq_prod,(mem_filter.mp hs).2]
      rw [sum_congr (s₂ := F) (g := fun _ => v) rfl e,sum_const,nsmul_eq_mul]
      rcases hv.eq_or_lt with h0|h0
      · rw [← h0,mul_zero]; exact pos
      · exact h F v hv e h0
    _ = _ := by simp [Fintype.card_fun]

lemma recover {C d m : ℕ} {H : Set (X → Bool)}
    (hp : partialR C) (hn : 0 < n) (hd : 0 < d) (hv : vc H d) (hm : 2*(C*d) ≤ m)
    (F : Finset (Fin n → Sample X)) (hf : ∀ s ∈ F, ∀ i, valid H m (s i)) :
    ∃ A : Table (Fin n × X), F.card ≤ (n*m).choose (n*(C*d)) *
      (F.filter fun s => served A (n*(C*d)) (assemble s)).card := by
  have e : C*(n*d) = n*(C*d) := by ring
  obtain ⟨A,hA⟩ := hp (Fin n × X) (blocks H n) (n*d) (n*m)
    (Nat.mul_pos hn hd) (blocks_vc hv)
    (by rw [e,← Nat.mul_assoc,Nat.mul_comm 2 n,Nat.mul_assoc]; exact Nat.mul_le_mul_left n hm)
    (F.image assemble) (by
      intro S hS
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hS
      exact assemble_valid (hf s hs))
  refine ⟨A,?_⟩
  rw [e,card_image_iff.mpr inj.injOn,filter_image,card_image_iff.mpr inj.injOn] at hA
  exact hA

end
end SC32
