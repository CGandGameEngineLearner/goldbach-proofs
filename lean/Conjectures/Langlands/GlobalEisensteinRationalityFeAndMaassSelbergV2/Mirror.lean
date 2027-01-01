import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Cutoff

namespace GlobalEis
open scoped Classical
open Function
noncomputable section
variable {G I : Type} {h : G → ℤ} {lift : I → G → G} {tw : Family G}
  {Q : Polynomial ℂ} {f : G → ℂ} {S : Finset ℤ} {v : ℤ → G → ℂ}

/-- A finite reflected packet written in the basis of height coefficients. -/
def mirror (Q : Polynomial ℂ) (h : G → ℤ) (lift : I → G → G) (tw : Family G)
    (f : G → ℂ) (S : Finset ℤ) (v : ℤ → G → ℂ) :=
  ∀ x n, defect Q h lift tw f x n = ∑ i ∈ S, coeffAt h lift tw (v i) x (i-n)

/-- The original and reflected packets each bound one end of the support. -/
lemma mirror.regular (e : mirror Q h lift tw f S v) (hl : lower h lift tw f)
    (hv : ∀ i ∈ S, lower h lift tw (v i)) : GlobalEis.regular Q h lift tw f := by
  intro x
  obtain ⟨b,hb⟩ := hl x
  choose c hc using fun i : ↥S => hv i.val i.property x
  obtain ⟨a,ha⟩ := (Set.finite_range (fun i : ↥S => i.val - c i)).bddAbove
  apply (Set.finite_Icc b a).subset
  intro n hn
  change defect Q h lift tw f x n ≠ 0 at hn
  constructor
  · by_contra! hlt
    apply hn
    apply Finset.sum_eq_zero
    intro j _
    exact mul_eq_zero_of_right _ (hb (n-j) (by omega))
  · by_contra! hgt
    apply hn
    rw [e x n]
    apply Finset.sum_eq_zero
    intro i hi
    have hle : i - c ⟨i,hi⟩ ≤ a := ha (Set.mem_range_self (f := fun i : ↥S => i.val - c i) ⟨i,hi⟩)
    exact hc ⟨i,hi⟩ _ (by omega)

def fourier (u : ℤ → ℂ) (z : ℂ) := ∑' n, u n * z ^ n

lemma fourier_sum {u : ℤ → ℂ} (h : HasFiniteSupport u) (z : ℂ) :
    HasSum (fun n => u n * z ^ n) (fourier u z) :=
  (summable_of_hasFiniteSupport (h.mul_left (fun n => z ^ n))).hasSum

lemma fourier_flip {u : ℤ → ℂ} (h : HasFiniteSupport u) (z : ℂ) :
    HasSum (fun n : ℤ => u (-n) * z⁻¹ ^ n) (fourier u z) := by
  apply ((Equiv.neg ℤ).hasSum_iff.mpr (fourier_sum h z)).congr_fun
  intro n
  simp [zpow_neg]

lemma fourier_add {u : ℤ → ℂ} (h : HasFiniteSupport u) {z : ℂ} (hz : z ≠ 0) (i : ℤ) :
    HasSum (fun n : ℤ => u (i+n) * z⁻¹ ^ n) (z^i * fourier u z⁻¹) := by
  apply (((Equiv.addLeft i).hasSum_iff.mpr (fourier_sum h z⁻¹)).mul_left (z^i)).congr_fun
  intro n
  change u (i+n) * z⁻¹ ^ n = z^i * (u (i+n) * z⁻¹ ^ (i+n))
  rw [zpow_add₀ (inv_ne_zero hz),inv_zpow z i,mul_left_comm,← mul_assoc (z^i),mul_inv_cancel₀ (zpow_ne_zero _ hz),one_mul]

lemma mirror.transform (e : mirror Q h lift tw f S v) (rf : GlobalEis.regular Q h lift tw f)
    (rv : ∀ i ∈ S, GlobalEis.regular Q h lift tw (v i)) (x : G) {z : ℂ} (hz : z ≠ 0) :
    Q.eval z⁻¹ * fourier (defect Q h lift tw f x) z =
      ∑ i ∈ S, z^i * fourier (defect Q h lift tw (v i) x) z⁻¹ := by
  have h₁ := times_denominator Q (inv_ne_zero hz) (fourier_flip (rf x) z)
  have h₂ := hasSum_sum (s := S) (fun i hi => fourier_add (rv i hi x) hz i)
  apply h₁.unique
  apply h₂.congr_fun
  intro n
  simp only [convolve,e x,← Finset.sum_mul]
  congr 1
  symm
  change (∑ i ∈ S, ∑ j ∈ Q.support, Q.coeff j * coeffAt h lift tw (v i) x (i+n-j)) =
    ∑ j ∈ Q.support, Q.coeff j * ∑ i ∈ S, coeffAt h lift tw (v i) x (i - -(n-j))
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show i - -(n - (j : ℤ)) = i + n - (j : ℤ) by omega]

end
end GlobalEis