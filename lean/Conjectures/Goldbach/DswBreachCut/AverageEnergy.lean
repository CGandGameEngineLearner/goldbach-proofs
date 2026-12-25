import Conjectures.Goldbach.DswBreachCut.ShortEnergy
import Conjectures.Goldbach.DswBreachCut.Cusp.Cusp

/- Sum the diagonal in the multiplier C first. The homogeneous count
   absorbs the common factors of C with the unweighted part of the level.
   In particular L need only exceed the degree of the smooth slot, instead
   of the degree of the full modulus. Based on the CommonEnergy expansion
   in OddtwinSignedSieveProducts by xiao-qiu-qiu. -/
namespace BreachPort
open scoped Polynomial Classical
open Polynomial Finset OddTwin
open OddTwin.Char3ReflectionEngine
open FruitG1.Collapse FruitG1.Dispersion FruitG1.CommonEnergy FruitG1.Cusp
noncomputable section
namespace ShortProduct

variable {F : Type} [Field F] [Fintype F] {L z Y H B k b v n : ℕ} {W h : F[X]}
  {ψ : AddChar F ℂ} {e : ℝ}

theorem diagonal (hw : W.Monic) (hψ : ψ ≠ 1) (bud : Budget F n e B)
    (hH : 0 < H) (hz : H < z) (hkz : k < z) (hL : H ≤ L)
    (hv : z+Y+W.natDegree ≤ L+H) (hn : L+z+Y+W.natDegree ≤ 20*n) (h : F[X]) :
    (∑ C : M F k, ∑ U : M F Y, ∑ P ∈ primes z h, diag ψ H L P.val (U.val*W) C.val h) ≤
      B*(1+(B:ℝ)) * (Fintype.card F:ℝ)^(k+(z+Y+L+H)) := by
  let K := B*(1+(B:ℝ)) * (Fintype.card F:ℝ)^(k+L+H)
  have he (U : M F Y) (P : M F z) (hp : P ∈ primes z h) :
      (∑ C : M F k, diag ψ H L P.val (U.val*W) C.val h) ≤ K := by
    have hpm := P.property.1
    have hum := U.property.1.mul hw
    let N := P.val*(U.val*W)
    have hN : N.Monic := hpm.mul hum
    have hd : N.natDegree = z+Y+W.natDegree := by
      unfold N
      rw [hpm.natDegree_mul hum,U.property.1.natDegree_mul hw,U.property.2,P.property.2,add_assoc]
    have hc (C : M F k) : ¬ N ∣ C.val*h := by
      intro hc
      obtain ⟨hir,hh⟩ := (mem_filter.mp hp).2
      exact (hir.coprime_iff_not_dvd.mp ((short_unit hkz hp C).symm.mul_right hh))
        ((dvd_mul_right _ _).trans hc)
    let d := z+Y+W.natDegree-H
    have hb : lossAt F (L+d) B := fun A hA ha => bud.loss A hA (by dsimp [d] at ha; omega)
    simp_rw [fun C : M F k => diag_eq hpm hum (short_unit hkz hp C) (mem_filter.mp hp).2.2 ψ H L]
    apply (average hN hc hb hH (by dsimp [d]; omega) hψ hL (by dsimp [d]; omega)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (bud.loss N hN.ne_zero (by omega))) (by positivity)) (by positivity)
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (M F k))) (t := primes z h)]
  apply (sum_le_sum (fun U _ => sum_le_sum (he U))).trans
  simp only [sum_const,nsmul_eq_mul,card_univ,card_M,Nat.cast_pow]
  have hc := card_le_univ (primes z h)
  rw [card_M] at hc
  have hk : 0 ≤ K := by unfold K; positivity
  calc
    _ ≤ (Fintype.card F:ℝ)^Y * ((Fintype.card F:ℝ)^z * K) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hk)
        (by positivity)
    _ = _ := by unfold K; simp only [pow_add]; ring

theorem energy_bound (hw : W.Monic) (hψ : ψ ≠ 1) (bud : Budget F n e B)
    (hH : 0 < H) (hz : H < z) (hkz : k < z) (hL : H ≤ v+(k+1))
    (hv : z+Y+W.natDegree ≤ v+(k+1)+H) (hn : v+(k+1)+z+Y+W.natDegree ≤ 20*n)
    (hb : b+v+(k+1) = 2*z+Y+W.natDegree) (h : F[X]) :
    (Fintype.card F:ℝ)^k * energy ψ z Y H v W h ≤
      B*(1+(B:ℝ)) * (Fintype.card F:ℝ)^(k+(z+Y+(v+(k+1))+H)) +
      ((Fintype.card F:ℝ)^b)⁻¹ *
        ((Fintype.card F:ℝ)^k * ‖central ψ z Y H W h‖ + ‖mainTerm ψ z Y H b k W h‖) := by
  have hs := sum_le_sum (s := univ) (fun C (_ : C ∈ (univ : Finset (M F k))) =>
    expand_energy (v := v) hw (show k < k+1 by omega) hkz ψ Y H h C)
  simp_rw [FruitG1.CommonEnergy.split ψ z H (v+(k+1)),sum_add_distrib,
    ← Complex.re_sum, sum_cross hw hψ hkz (L := v+(k+1))
      (by omega : b+(v+(k+1)) = 2*z+Y+W.natDegree)] at hs
  rw [sum_const,card_univ,card_M,nsmul_eq_mul,Nat.cast_pow] at hs
  apply hs.trans
  apply add_le_add (diagonal hw hψ bud hH hz hkz hL hv hn h)
  rw [← mul_sum,average_off hψ hw,← Complex.ofReal_natCast,← Complex.ofReal_pow,
    ← Complex.ofReal_inv,Complex.re_ofReal_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Complex.re_le_norm _).trans
  apply (norm_add_le _ _).trans_eq
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]

end ShortProduct
end
end BreachPort
