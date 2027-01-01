import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Diagonal
import Conjectures.Cuts.Refuteca18b2982c9ad09cac8958d0.Many
namespace TS

variable {E : Type} [Field E] (A : Subfield E) (O : ValuationSubring E)
    (H : Subgroup (M E)ˣ) (K : Subgroup H)
    (hh : ∀ x, x ∈ H ↔ ∀ i j, x.val i j ∈ A)
    (hk : ∀ x : H, x ∈ K ↔ ∀ i j, x.val.val i j ∈ O ∧ x.val.inv i j ∈ O)


include hk in
theorem near (t : E) (x y : K)
    (hxy : ∀ i j, (y.val.val.val i j - x.val.val.val i j) / t ∈ O) :
    (x.val⁻¹ * y.val).val.val 0 1 / t ∈ O := by
  have he : (x.val⁻¹ * y.val).val.val 0 1 =
      (x.val.val.inv * (y.val.val.val - x.val.val.val)) 0 1 := by
    rw [mul_sub, x.val.val.inv_val, Matrix.sub_apply, Matrix.one_apply_ne (by decide : (0:Fin 2) ≠ 1), sub_zero]
    rfl
  rw [he,Matrix.mul_apply,Finset.sum_div]
  apply O.sum_mem
  intro i _
  rw [Matrix.sub_apply,mul_div_assoc]
  exact mul_mem (((hk _).mp x.property 0 i).2) (hxy i 1)

include hk in
theorem scaled (t : E) (ht : t ∈ O) (b : H)
    (hb : b.val.val = Matrix.diagonal ![t,1])
    (hbi : b.val.inv = Matrix.diagonal (fun i => (![t,1] i)⁻¹))
    (x : H) (hx : x ∈ K) (h : x.val.val 0 1 / t ∈ O) (i j : Fin 2) :
    (b⁻¹ * x * b).val.val i j ∈ O := by
  change (b.val.inv * x.val.val * b.val.val) i j ∈ O
  rw [hb,hbi,Matrix.mul_diagonal,Matrix.diagonal_mul]
  have hx' := ((hk x).mp hx i j).1
  fin_cases i <;> fin_cases j
  · change t⁻¹ * x.val.val 0 0 * t ∈ O
    by_cases hn : t = 0
    · simp [hn]
    · rwa [mul_comm,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  · change t⁻¹ * x.val.val 0 1 * 1 ∈ O
    rwa [mul_one,mul_comm,← div_eq_mul_inv]
  · change (1:E)⁻¹ * x.val.val 1 0 * t ∈ O
    rw [inv_one,one_mul]
    exact mul_mem hx' ht
  · change (1:E)⁻¹ * x.val.val 1 1 * 1 ∈ O
    rwa [inv_one,one_mul,mul_one]

include hh hk in
theorem big (t : E) (ha : t ∈ A) (ht0 : t ≠ 0) (ht : t ∈ O) (ht' : t⁻¹ ∉ O)
    {ι : Type} [Finite ι] (code : E → ι)
    (hc : ∀ x ∈ A, x ∈ O → ∀ y ∈ A, y ∈ O → code x = code y → (x-y)/t ∈ O) :
    ∃ (b : H) (R : Finset H), reps K b R ∧ 1 < R.card := by
  obtain ⟨b,hb,hbi⟩ := diagonalH A H hh ![t,1] (by
    intro i; fin_cases i <;> simp [ht0]) (by intro i; fin_cases i <;> simp [ha])
  obtain ⟨s,hs,h01⟩ := swapH A O H K hh hk
  have bad : b⁻¹ * s * b ∉ K := by
    intro hx
    have hh' := ((hk _).mp hx 0 1).1
    change (b.val.inv * s.val.val * b.val.val) 0 1 ∈ O at hh'
    rw [hb,hbi,Matrix.mul_diagonal,Matrix.diagonal_mul,h01] at hh'
    exact ht' (by simpa using hh')
  let f (x : K) (i j : Fin 2) := code (x.val.val.val i j)
  have good (x y : K) (he : f x = f y) (i j : Fin 2) :
      (b⁻¹ * (x.val⁻¹ * y.val) * b).val.val i j ∈ O := by
    refine scaled O H K hk t ht b hb hbi _ (K.mul_mem (K.inv_mem x.property) y.property) ?_ i j
    apply near O H K hk t x y
    intro l m
    exact hc _ ((hh _).mp y.val.property l m) (((hk _).mp y.property l m).1)
      _ ((hh _).mp x.val.property l m) (((hk _).mp x.property l m).1) (congrFun (congrFun he.symm l) m)
  refine ⟨b,many K b s hs bad f ?_⟩
  intro x y he
  apply (hk _).mpr
  intro i j
  refine ⟨good x y he i j,?_⟩
  change ((b⁻¹ * (x.val⁻¹ * y.val) * b)⁻¹).val.val i j ∈ O
  simpa only [mul_inv_rev,inv_inv,mul_assoc] using good y x he.symm i j

end TS
