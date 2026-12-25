import Conjectures.Goldbach.DswBreachCut.QuotientCount

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Refined
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open DswBreach.Duplicates FruitG1.CommonEnergy
variable {C₁ : F[X]} {m t A : ℕ} {ι : Type} {L : ι → F[X]} {S : Finset ι}

lemma triple_sum (S : Finset (Triple F z Y)) (hw : W.Monic) (hc : C₁ ∈ M F k)
    (hD : 2*z+W.natDegree+Y = d+(z+H)) (hM : 2*z+W.natDegree+Y = m+b)
    (ht : d+m ≤ t) (hk : k ≤ t) (hh : (h*C₁).natDegree ≤ t) (hh₀ : h ≠ 0)
    (hb : lossAt F t B) (hH : 0 < z+H) (hψ : ψ ≠ 1) :
    ‖∑ p ∈ S, detected ψ z H b (level W p) C₁ h‖ ≤
      ((B:ℝ) * (Fintype.card F:ℝ)^(k+2*z+Y) +
       (Fintype.card F:ℝ)^(d+m) * (B:ℝ)^4) * (Fintype.card F:ℝ)^(H+H+b) := by
  have hl := fun p (_ : p ∈ S) => level_degree hw p
  have he := sample_count hl hc ht hh hh₀ (hb _ (mul_ne_zero hh₀ hc.1.ne_zero) hh)
    (hb _ hc.1.ne_zero (by rw [hc.2];exact hk)) (triple_dvd (W := W) S hb)
  rw [sampled hl hD hM hH hψ,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hm := Nat.add_le_add_right (Nat.mul_le_mul_left B
    (Nat.mul_le_mul_left (Fintype.card F ^ k) (triple_total S)))
    (Fintype.card F^m * B^3 * (B * Fintype.card F^d))
  have h₀ : (samples S (level W) C₁ h (2*z+W.natDegree+Y) d m).card ≤
      B * Fintype.card F^(k+2*z+Y) + Fintype.card F^(d+m) * B^4 := by
    apply (he.trans hm).trans_eq
    simp only [pow_add]
    ring
  exact_mod_cast h₀

theorem average_bound {σ v : ℕ} (E : Finset (M F z × M F z))
    (hw : W.Monic) (hD : 2*z+W.natDegree+Y = d+(z+H))
    (hM : 2*z+W.natDegree+Y = (v+k+1)+b)
    (ht : d+(v+k+1) ≤ t) (hk : k ≤ t) (hh : h.natDegree+k ≤ t) (hh₀ : h ≠ 0)
    (hb : lossAt F t B) (hH : 0 < z+H) (hψ : ψ ≠ 1)
    (h₁ : σ+2*H+k ≤ v) (h₂ : σ+W.natDegree+H+k+1 ≤ z) :
    ‖total ψ z Y H b k W h E‖ ≤
      ((B:ℝ) + (B:ℝ)^4) * (Fintype.card F:ℝ)^(k+b+(v+2*z+Y-σ)) := by
  let q := (Fintype.card F:ℝ)
  have hq : 1 ≤ q := Nat.one_le_cast.mpr (Nat.succ_le_of_lt Fintype.card_pos)
  let e := b+(v+2*z+Y-σ)
  let S := E ×ˢ (univ : Finset (M F Y))
  have hsingle (C : M F k) :
      ‖∑ p ∈ S, detected ψ z H b (level W p) C.val h‖ ≤ ((B:ℝ) + (B:ℝ)^4) * q^e := by
    have hf : (h*C.val).natDegree ≤ t :=
      natDegree_mul_le.trans (by rw [C.property.2];exact hh)
    apply (triple_sum S hw C.property hD hM ht hk hf hh₀ hb hH hψ).trans
    rw [add_mul,add_mul,mul_assoc,← pow_add,mul_comm _ ((B:ℝ)^4),
      mul_assoc,← pow_add]
    unfold q e
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (by positivity))
  unfold Duplicates.total
  apply (norm_sum_le _ _).trans
  have hp (C : M F k) := hsingle C
  simp only [S,sum_product,level] at hp
  apply (sum_le_sum (fun C _ => hp C)).trans_eq
  rw [sum_const,nsmul_eq_mul,card_univ,card_M,Nat.cast_pow,Nat.add_assoc k,
    pow_add _ k,mul_left_comm]


end DswBreach.Refined
