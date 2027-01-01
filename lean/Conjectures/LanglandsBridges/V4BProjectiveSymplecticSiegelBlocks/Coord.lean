import Mathlib
namespace SB
variable {k Γ I : Type} [Field k] [CharZero k] [Group Γ] [Fintype I] [DecidableEq I]
theorem coords (B : Matrix I I k) (σ : Γ →* (Matrix I I k)ˣ) (hB : IsUnit B)
    (adj : ∀ A, (∀ g, Commute A (σ g).val) → A.transpose * B = B * A)
    {s : ℕ} (P : Fin s → Matrix I I k) (h1 : ∑ i, P i = 1)
    (hn : ∀ i, P i ≠ 0) (hp : ∀ i, P i * P i = P i)
    (hc : ∀ i g, Commute (P i) (σ g).val)
    (hz : ∀ i j, i ≠ j → P i * P j = 0)
    (hs : ∀ X, (∀ g, Commute X (σ g).val) → ∀ i, ∃ a : k, X * P i = a • P i) :
    (∀ X : Matrix I I k, (∀ g, Commute X (σ g).val) →
      ∃! a : Fin s → k, X = ∑ i, a i • P i) ∧
    ∀ X : Matrix I I k, Iff (X.transpose * B * X = B ∧ ∀ g, Commute X (σ g).val)
      (∃ a : Fin s → k, (∀ i, a i ^ 2 = 1) ∧ X = ∑ i, a i • P i) := by
  classical
  have mulP (a : Fin s → k) (i : Fin s) : (∑ j, a j • P j) * P i = a i • P i := by
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, hp]
    · intro j _ hji
      rw [smul_mul_assoc, hz j i hji, smul_zero]
    · simp
  have unique (X : Matrix I I k) (hx : ∀ g, Commute X (σ g).val) :
      ∃! a : Fin s → k, X = ∑ i, a i • P i := by
    choose a ha using hs X hx
    refine ⟨a, ?_, ?_⟩
    · calc
        X = X * (∑ i, P i) := by rw [h1,mul_one]
        _ = _ := by rw [Finset.mul_sum]; simp only [ha]
    · intro b hb
      funext i
      apply smul_left_injective k (hn i)
      exact (mulP b i).symm.trans ((congrArg (fun Y => Y * P i) hb.symm).trans (ha i))
  refine ⟨unique, ?_⟩
  intro X
  constructor
  · rintro ⟨ho,hx⟩
    obtain ⟨a,h,_⟩ := unique X hx
    refine ⟨a, ?_, h⟩
    rw [adj X hx, mul_assoc] at ho
    have hxx : X*X = 1 := hB.mul_left_cancel (ho.trans (mul_one _).symm)
    intro i
    have he : X * P i = a i • P i := h.symm ▸ mulP a i
    have hu := congrArg (fun Z => Z * P i) hxx
    change X * X * P i = 1 * P i at hu
    rw [mul_assoc,he,mul_smul_comm,he,smul_smul,← sq,one_mul] at hu
    exact smul_left_injective k (hn i) (hu.trans (one_smul k _).symm)
  · rintro ⟨a,ha,rfl⟩
    have hc' : ∀ g, Commute (∑ i, a i • P i) (σ g).val := by
      intro g
      change _ * _ = _ * _
      rw [Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [smul_mul_assoc,mul_smul_comm,(hc i g).eq])
    refine ⟨?_,hc'⟩
    rw [adj _ hc',mul_assoc]
    suffices hh : (∑ i, a i • P i) * (∑ i, a i • P i) = 1 by rw [hh,mul_one]
    rw [Finset.mul_sum]
    refine Eq.trans ?_ h1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm,mulP,smul_smul,← sq,ha,one_smul]
end SB
