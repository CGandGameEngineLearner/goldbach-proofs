import Mathlib
namespace SU
open Matrix
variable {E : Type} [Field E] {n : ℕ}

def pair (σ : E ≃+* E) (i j : Fin n) (x : E) : Matrix (Fin n) (Fin n) E :=
  single i j x + single j.rev i.rev (σ x)

private theorem skewOne (J : Matrix (Fin n) (Fin n) E)
    (hJ : ∀ i j, J i j = if i.val+j.val+1=n then (-1:E)^i.val else 0)
    (i j : Fin n) (hij : i.val+1=j.val) (x : E) :
    single j i x * J = -(J * single j.rev i.rev x) := by
  ext a b
  rw [Matrix.neg_apply]
  by_cases ha : a = j
  · subst a
    rw [single_mul_apply_same]
    by_cases hb : b = i.rev
    · subst b
      rw [mul_single_apply_same,hJ,hJ,if_pos (by rw [Fin.val_rev]; omega),
        if_pos (by rw [Fin.val_rev]; omega),← hij,pow_succ]
      ring
    · rw [mul_single_apply_of_ne _ _ _ _ _ hb, hJ,if_neg (by
        intro he; exact hb (Fin.ext (by rw [Fin.val_rev]; omega)))]
      ring
  · rw [single_mul_apply_of_ne _ _ _ _ _ ha]
    by_cases hb : b = i.rev
    · subst b
      rw [mul_single_apply_same,hJ,if_neg (by
        intro he; apply ha; apply Fin.ext; rw [Fin.val_rev] at he; omega)]
      ring
    · rw [mul_single_apply_of_ne _ _ _ _ _ hb,neg_zero]

theorem skew (σ : E ≃+* E) (hs : Function.Involutive σ) (J : Matrix (Fin n) (Fin n) E)
    (hJ : ∀ i j, J i j = if i.val+j.val+1=n then (-1:E)^i.val else 0)
    (i j : Fin n) (hij : i.val+1=j.val) (x : E) :
    ((pair σ i j x).map σ).transpose * J = -(J * pair σ i j x) := by
  have hji : j.rev.val+1=i.rev.val := by simp only [Fin.val_rev]; omega
  simp only [pair,Matrix.map_add σ (map_add σ),map_single,transpose_add,transpose_single,
    Matrix.add_mul,Matrix.mul_add,skewOne J hJ i j hij,skewOne J hJ j.rev i.rev hji,hs x,Fin.rev_rev]
  abel

theorem cube (σ : E ≃+* E) (i j : Fin n) (hij : i.val+1=j.val) (x : E) :
    pair σ i j x * pair σ i j x * pair σ i j x = 0 := by
  let A := pair σ i j x
  have ht (a b : Fin n) (h : A a b ≠ 0) : a.val + 1 = b.val ∧ (a = i ∨ a = j.rev) := by
    have hji : j.rev.val+1=i.rev.val := by simp only [Fin.val_rev]; omega
    simp only [A,pair,Matrix.add_apply,Matrix.single_apply] at h
    by_cases he : i = a ∧ j = b
    · obtain ⟨rfl,rfl⟩ := he
      exact ⟨hij,Or.inl rfl⟩
    rw [if_neg he,zero_add] at h
    by_cases hf : j.rev = a ∧ i.rev = b
    · obtain ⟨rfl,rfl⟩ := hf
      exact ⟨hji,Or.inr rfl⟩
    exact (h (if_neg hf)).elim
  ext a b
  rw [Matrix.zero_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine Finset.sum_eq_zero fun d _ => ?_
  change A a d * A d c * A c b = 0
  by_cases h : A a d = 0
  · rw [h,zero_mul,zero_mul]
  by_cases h' : A d c = 0
  · rw [h',mul_zero,zero_mul]
  by_cases h'' : A c b = 0
  · rw [h'',mul_zero]
  obtain ⟨_,ha⟩ := ht a d h
  obtain ⟨_,hd⟩ := ht d c h'
  obtain ⟨_,hc⟩ := ht c b h''
  omega

theorem make (σ : E ≃+* E) (c : E) (hc : c + σ c = 1)
    (A J : Matrix (Fin n) (Fin n) E) (h3 : A*A*A=0)
    (hsk : (A.map σ).transpose * J = -(J * A)) :
    ∃ u : (Matrix (Fin n) (Fin n) E)ˣ, u.val = 1 + A + c • (A*A) ∧
      (u⁻¹).val = 1 - A + σ c • (A*A) ∧ (u.val.map σ).transpose * J * u.val = J := by
  have hinv : (1 - A + σ c • (A*A)) * (1 + A + c • (A*A)) = 1 := by
    have hc' : c • (A*A) + σ c • (A*A) = A*A := by rw [← add_smul,hc,one_smul]
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,h3,Matrix.zero_mul,smul_zero]
    rw [show σ c • (A*A) = A*A - c • (A*A) from eq_sub_of_add_eq (by rw [add_comm]; exact hc')]
    abel
  refine ⟨⟨_,_,mul_eq_one_comm.mp hinv,hinv⟩,rfl,rfl,?_⟩
  change ((1 + A + c • (A*A)).map σ).transpose * J * (1 + A + c • (A*A)) = J
  have haux : ((1 + A + c • (A*A)).map σ).transpose * J = J * (1 - A + σ c • (A*A)) := by
    simp only [Matrix.map_add σ (map_add σ), Matrix.map_one σ (map_zero σ) (map_one σ),
      Matrix.map_smul' σ _ _ (map_mul σ), Matrix.map_mul,transpose_add,transpose_smul,
      transpose_mul,transpose_one,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,hsk,
      Matrix.mul_neg,Matrix.neg_mul,neg_neg,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul]
    rw [← Matrix.mul_assoc (A.map σ).transpose,hsk,Matrix.neg_mul,neg_neg,Matrix.mul_assoc,sub_eq_add_neg]
  rw [haux,Matrix.mul_assoc,hinv,Matrix.mul_one]
end SU
