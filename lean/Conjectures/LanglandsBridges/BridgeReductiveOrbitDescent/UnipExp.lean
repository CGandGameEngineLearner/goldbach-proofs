import Conjectures.LanglandsBridges.BridgeReductiveOrbitDescent.DX

noncomputable section
namespace ODesc
open Polynomial
variable {k : Type} [Field k] [CharZero k] {n : ℕ}

private def arcTerm (A : Mat k n) (i : IX n) (j : ℕ) : k[X] :=
  C ((j.factorial : k)⁻¹ * (A^j) i.1 i.2) * X^j

private def arcE (A : Mat k n) (d : ℕ) (i : IX n) : k[X] :=
  ∑ j ∈ Finset.range (d+1), arcTerm A i j

private theorem arcStep (A : Mat k n) (i : IX n) (j : ℕ) :
    derivative (arcTerm A i (j+1)) =
      ∑ l, arcTerm A (i.1,l) j * C (A l i.2) := by
  unfold arcTerm
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow_succ,
    ← mul_assoc, ← map_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_succ A, Matrix.mul_apply]
  have e : (↑j + 1 : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have cancel (b x : k) : ((j + 1 : k) * b)⁻¹ * x * (j + 1) = b⁻¹ * x := by
    rw [mul_inv, mul_right_comm _ x, mul_right_comm _ b⁻¹, inv_mul_cancel₀ e, one_mul]
  rw [cancel]
  simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [← mul_assoc, map_mul]
  ring

private theorem arcFlow (A : Mat k n) {d : ℕ} (hd : A^d = 0) (i : IX n) :
    derivative (arcE A d i) = ∑ l, arcE A d (i.1,l) * C (A l i.2) := by
  unfold arcE
  rw [Finset.sum_range_succ', map_add, map_sum]
  have h : derivative (arcTerm A i 0) = 0 := by simp [arcTerm]
  rw [h, add_zero]
  simp_rw [arcStep]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_range_succ, show arcTerm A (i.1,l) d = 0 by simp [arcTerm, hd], add_zero, Finset.sum_mul]

private theorem arcDer (A : Mat k n) {d : ℕ} (hd : A^d = 0) (p : MvPolynomial (IX n) k) :
    derivative (MvPolynomial.aeval (arcE A d) p) =
      MvPolynomial.aeval (arcE A d) (DX A p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [DX_C, Polynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, derivative_mul, hp, DX_mul, map_add, DX_X, map_sum,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, arcFlow A hd]

omit [CharZero k] in
private theorem arcEval (A : Mat k n) (d : ℕ) (t : k) (p : MvPolynomial (IX n) k) :
    eval t (MvPolynomial.aeval (arcE A d) p) =
      MvPolynomial.eval (fun i => eval t (arcE A d i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem arcVan {H : Subgroup (Mat k n)ˣ} {A : Mat k n} (ha : A ∈ alg H)
    {d : ℕ} (hd : A^d = 0) (p : MvPolynomial (IX n) k) (hp : Van (pts H) p) :
    MvPolynomial.aeval (arcE A d) p = 0 := by
  ext i
  rw [coeff_zero]
  induction i generalizing p with
  | zero =>
    rw [coeff_zero_eq_eval_zero, arcEval]
    have he : (fun i => eval 0 (arcE A d i)) = mat (1 : Mat k n) := by
      funext i
      unfold arcE
      rw [Finset.sum_range_succ']
      simp [eval_finsetSum, arcTerm, mat]
    rw [he]
    exact hp _ ⟨1, rfl⟩
  | succ i ih =>
    have hh := ih _ (DX_Van ha p hp)
    rw [← arcDer A hd, coeff_derivative] at hh
    exact (mul_eq_zero.mp hh).resolve_right (by exact_mod_cast Nat.succ_ne_zero i)

omit [CharZero k] in
private theorem nilTail {A : Mat k n} (ha : IsNilpotent A) (f : ℕ → k) (d : ℕ) :
    IsNilpotent (∑ j ∈ Finset.range d, f j • A^(j+1)) := by
  apply Commute.isNilpotent_sum fun _ _ => (ha.pow_of_pos (by positivity)).smul _
  intro i j _ _
  exact (((Commute.refl A).pow_pow (i+1) (j+1)).smul_left _).smul_right _

omit [CharZero k] in
private theorem nonzeroTail {A : Mat k n} (ha : IsNilpotent A) (hne : A ≠ 0)
    {f : ℕ → k} (hf : f 0 = 1) (d : ℕ) :
    (∑ j ∈ Finset.range (d+1), f j • A^(j+1)) ≠ 0 := by
  have hu := (nilTail ha (fun j => f (j+1)) d).isUnit_one_add
  rw [Finset.sum_range_succ', hf, one_smul, zero_add, pow_one, add_comm]
  intro hz
  apply hne
  apply hu.mul_left_cancel
  rw [mul_zero, add_mul, one_mul, Finset.sum_mul]
  simp_rw [smul_mul_assoc, ← pow_succ]
  exact hz

theorem unipExp {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (H : Subgroup (Mat k n)ˣ) (hc : ∀ g : (Mat k n)ˣ, Zcl (pts H) (mat g.val) → g ∈ H)
    (X : Mat k n) (hx : X ∈ alg H) (hn : IsNilpotent X) (hne : X ≠ 0) :
    ∃ g : H, g ≠ 1 ∧ ∃ f : ℕ → k, ∃ d : ℕ,
      g.val.val - 1 = ∑ i ∈ Finset.range d, f i • X^(i+1) := by
  obtain ⟨d, hd⟩ := hn
  have hnil : IsNilpotent X := ⟨d, hd⟩
  let f : ℕ → k := fun j => ((j+1).factorial : k)⁻¹
  have hf : f 0 = 1 := by simp [f]
  let B := ∑ j ∈ Finset.range (d+1), f j • X^(j+1)
  obtain ⟨g, hg⟩ := (nilTail hnil f (d+1)).isUnit_one_add
  have hval : g.val - 1 = B := by rw [hg, add_sub_cancel_left]
  have hpt : mat g.val = fun i => eval 1 (arcE X (d+1) i) := by
    funext i
    unfold arcE
    rw [Finset.sum_range_succ', hg]
    simp [mat, eval_finsetSum, arcTerm, Matrix.sum_apply, f, add_comm]
  have hmem : g ∈ H := by
    apply hc
    intro p hp
    rw [hpt, ← arcEval, arcVan hx (show X^(d+1) = 0 by rw [pow_succ, hd, zero_mul]) p hp,
      eval_zero]
  refine ⟨⟨g, hmem⟩, ?_, f, d+1, hval⟩
  intro he
  have he' : g = 1 := congrArg Subtype.val he
  apply nonzeroTail hnil hne hf d
  change B = 0
  rw [← hval, he', Units.val_one, sub_self]

end ODesc
