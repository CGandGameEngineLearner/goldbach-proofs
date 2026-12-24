import Conjectures.Bsd.ClosureDotPort02.EcSeedPlaceHeight

-- Remaining actual normalized height arithmetic from Place/Divisor
-- d8092fcec5ebc61300885cad0454c039253cb43a L294-355,
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
noncomputable section

namespace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux

open Conjectures.Bsd.SeedPlace NumberField Module Filter Real

variable {K : Type*} [Field K] [NumberField K]

namespace Divisor

lemma bill_inv (x : K) : bill x⁻¹ = bill x - prin x := by
  apply Divisor.ext
  intro v
  rw [bill_apply,sub_apply,bill_apply,prin_apply,map_inv₀]
  linarith [Real.posLog_sub_posLog_inv (x := v.abs x)]

@[simp] lemma bill_pow (x : K) (n : ℕ) : bill (x^n) = n • bill x := by
  apply Divisor.ext
  intro v
  calc
    (bill (x^n)) v = (n:ℝ) * bill x v := by
      rw [bill_apply,map_pow,posLog_pow,bill_apply]
    _ = (n • bill x) v := by
      change _ = eval v (n • bill x)
      rw [map_nsmul,eval_apply,nsmul_eq_mul]

end Divisor

open Divisor

@[simp] lemma ht_inv (x : K) : ht x⁻¹ = ht x := by simp [ht_eq,bill_inv]

@[simp] lemma ht_pow (x : K) (n : ℕ) : ht (x^n) = n * ht x := by
  rw [ht_eq,ht_eq,bill_pow,←nsmul_eq_mul]
  exact map_nsmul degree _ _

lemma ht_div_le (x y : K) : ht (x/y) ≤ ht x + ht y := by
  simpa [div_eq_mul_inv] using ht_mul_le x y⁻¹

lemma ht_sum_le {ι : Type*} (s : Finset ι) (x : ι → K) :
    ht (∑ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) + log s.card := by
  have h i (hi : i ∈ s) : Cost (∑ j ∈ s, bill (x j)) (x i) :=
    (cost_bill _).mono (Finset.single_le_sum (fun j _ ↦ bill_nonneg (x j)) hi)
  have h' := (cost_sum s x h).ht_le (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ bill_nonneg _)
    (by simpa using arch_mono (K := K) (Divisor.log_nat_nonneg s.card)))
  simpa [ht_eq] using h'

lemma ht_add_le (x y : K) : ht (x+y) ≤ ht x + ht y + log 2 := by
  simpa using ht_sum_le Finset.univ ![x,y]

lemma ht_sub_le (x y : K) : ht (x-y) ≤ ht x + ht y + log 2 := by
  simpa [sub_eq_add_neg] using ht_add_le x (-y)

theorem ht_of_integral_arch_le {x : K} {B : ℝ} (hi : IsIntegral ℤ x)
    (hB : 0 ≤ B) (h : ∀ g : Arch K, ‖g x‖ ≤ exp B) :
    ht x ≤ B := by
  have hc : Cost (arch B) x := by
    intro v
    cases v with
    | arch g => simpa only [arch_arch,Place.arch_abs] using h g
    | fin v =>
      change ‖v.2 x‖ ≤ Real.exp ((arch (K := K) B) (.fin v))
      rw [arch_fin,Real.exp_zero]
      exact finEmb_norm_le_one v.2 (⟨x,hi⟩ : 𝓞 K)
  have hb : 0 ≤ arch (K := K) B := by
    simpa using arch_mono (K := K) hB
  exact (hc.ht_le hb).trans_eq (deg_arch B)

end Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux
