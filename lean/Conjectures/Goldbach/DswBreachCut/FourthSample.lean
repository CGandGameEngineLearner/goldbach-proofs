import Conjectures.Goldbach.DswBreachCut.RoughRows

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Fourth
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open Filter UniqueFactorizationMonoid
open Conjectures.Goldbach.DswProp26Bridge
open FruitG1.Balanced
variable {T : F[X]} {η κ : ℝ} {ds : Multiset ℕ} {S : Finset (M F z)}


lemma save {q x τ E : ℝ} (hq : 1 < q)
    (hd : r = c+d) (he : 4*(d:ℝ)+4*H+5*E ≤ z+τ)
    (hb : x^4 ≤ (q^(r+z))^3 * (q^(E-τ)*q^(4*(Y+H)+r))) :
    x ≤ q^(-E)*q^(Y+z+c) := by
  have hq' := zero_lt_one.trans hq
  apply le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) (by positivity)
  apply hb.trans
  rw [← Real.rpow_natCast q (r+z),← Real.rpow_natCast q (4*(Y+H)+r),
    ← Real.rpow_natCast q (Y+z+c),← Real.rpow_mul_natCast hq'.le,
    ← Real.rpow_add hq',← Real.rpow_add hq',← Real.rpow_add hq',
    ← Real.rpow_mul_natCast hq'.le]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  rw [hd]
  push_cast
  linarith only [he]

theorem sample (hψ : ψ ≠ 1) (hm : Moment ψ n κ η) (ht : T.Monic)
    (hd : T.natDegree+c = d+H)
    (hH : 1 ≤ H) (hy : H ≤ Y) (hY : Y ≤ n) (hz : z < d+H)
    (he : 4*(T.natDegree:ℝ)+4*H+5*(η*n) ≤ z+HighCorner.weight Y H (d+H:ℕ))
    (hds : ∀ y ∈ ds, κ*n < (y:ℝ)) (f : F[X] → ℂ) (hf : ∀ P, ‖f P‖ ≤ 1)
    (g : M F c × M F z → ℂ) (hg : ∀ i ∈ samples c S W T (-h) 1, ‖g i‖ ≤ 1) :
    ‖∑ i ∈ samples c S W T (-h) 1, g i * discrepancy Y d H ds f
      (T*i.1.val) h (i.2.val*W)‖ ≤
        (Fintype.card F:ℝ)^(-(η*n))*(Fintype.card F:ℝ)^(Y+z+c) := by
  let I := samples c S W T (-h) 1
  let q := (Fintype.card F:ℝ)
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq' := zero_lt_one.trans hq
  have heq : T.natDegree+c-(1:F[X]).natDegree = d+H := by rw [natDegree_one,Nat.sub_zero,hd]
  have hc : (I.card:ℝ) ≤ q^(d+H+z) := by rw [← heq]; exact sample_size ht
  have hzero : (0:F[X]) ∈ dswV F 0 := mem_dswV_iff.mpr (Submodule.zero_mem _)
  have hs := HighCorner.fourth_sample I (dswV F 0) (dswM F (d+H)) (units (d+H))
    (row ψ Y H (d+H) ds f (-1)) (modulus T 1) (residue W T (-h) 1) hzero
    (fun _ hi => by rw [← heq];exact sample_modulus ht hi)
    (fun _ hi => by
      rw [← heq]
      exact mem_filter.mpr ⟨residue_mem ht hi,residue_unit ht hi⟩)
    (fun _ hi _ hj => sample_inj ht (by rw [heq];exact hz) hi hj)
  have ha := hm Y H (d+H) hH hy hY (by omega) ds hds f (-1) hf
  rw [Nat.add_zero,div_le_iff₀ (by positivity)] at ha
  rw [sum_congr rfl (fun i hi => congrArg (g i * ·) (row_eq hH hψ ht hd hi Y ds f))]
  apply save (r := d+H) (d := T.natDegree) (τ := HighCorner.weight Y H (d+H:ℕ))
    hq (by omega) he
  apply (HighCorner.fourth_weighted _ _ _ hg).trans
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hc 3) (hs.trans ha)
    (by positivity) (by positivity)

end DswBreach.Fourth
