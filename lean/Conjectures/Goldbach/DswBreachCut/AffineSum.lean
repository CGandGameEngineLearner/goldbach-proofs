import Conjectures.Goldbach.DswBreachCut.AffineWeight

noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Affine
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open Filter UniqueFactorizationMonoid
open Conjectures.Goldbach.DswProp26Bridge
open Zone
variable {T : F[X]} {η κ : ℝ} {ds : Multiset ℕ} {S : Finset (M F z)}

variable {u v l E w : ℕ} {Q D : F[X]} {a : F}


lemma unit_test (ha : a ≠ 0) {f : F[X] → ℂ}
    (hf : ∀ P, f P ≠ 0 → IsCoprime P (h*W)) (U : M F Y) (ds : Multiset ℕ)
    (hx : ¬IsCoprime U.val (backwards a h * W)) :
    typed Y ds f U.val = 0 := by
  by_contra he
  apply hx
  obtain ⟨h₁,h₂⟩ := IsCoprime.mul_right_iff.mp (typed_unit U.property.1 hf he)
  exact ((shift_left ha h).mpr h₁.symm).symm.mul_right h₂

def total (c Y d H : ℕ) (S : Finset (M F z)) (W T h : F[X])
    (ds : Multiset ℕ) (f : F[X] → ℂ) (g : M F c → ℂ) :=
  ∑ i ∈ Fourth.outer c S T h,
    g i.1 * Fourth.discrepancy Y d H ds f (T*i.1.val) h (i.2.val*W)

lemma total_eq (ha : a ≠ 0) (hh : h-C (1-a)*X^n ∈ dswV F n)
    (ht : T.Monic) (hw : W.Monic) (hv : T.natDegree+c+l=n) (hu : z+Y+W.natDegree+d=n)
    (H : ℕ) (S : Finset (M F z)) (ds : Multiset ℕ) (f : F[X] → ℂ) (g : M F c → ℂ)
    (hf : ∀ P, f P ≠ 0 → IsCoprime P (h*W)) :
    total c Y d H S W T h ds f g =
      ∑ i ∈ Transfer.outer Y c W (backwards a h),
        mult c W T h ds f g i * Overlap.centered z H l S W (backwards a h) i.1.val (T*i.2.val) := by
  rw [total,Fourth.outer,Transfer.outer,sum_product,sum_product]
  unfold Fourth.discrepancy
  simp_rw [sum_type Y ds f,mul_sum]
  rw [sum_comm (s := (univ.filter (fun U : M F Y => IsCoprime U.val (backwards a h*W))))]
  let aSet := univ.filter fun A : M F c => IsCoprime h (T*A.val)
  have he (A : M F c) :
      (∑ U ∈ univ.filter (fun U : M F Y => IsCoprime U.val (backwards a h*W)),
          mult c W T h ds f g (U,A) *
            Overlap.centered z H l S W (backwards a h) U.val (T*A.val)) =
      if IsCoprime h (T*A.val) then
        ∑ P ∈ S, ∑ U : M F Y, g A * (typed Y ds f U.val *
          Fourth.centered d H (T*A.val) h (P.val*W) U.val) else 0 := by
    by_cases hx : IsCoprime h (T*A.val)
    · rw [ite_eq_left hx,sum_comm (s := S),sum_filter]
      refine sum_congr rfl fun U _ => ?_
      simp only [mult,hx,ite_true]
      split
      · rw [Overlap.centered,mul_sum]
        refine sum_congr rfl fun P _ => ?_
        rw [entry ha hh ht hw hv hu,mul_assoc]
      · rename_i hU
        simp only [unit_test ha hf U ds hU,zero_mul,mul_zero,sum_const_zero]
    simp only [mult,hx,ite_false,zero_mul,sum_const_zero]
  simp only [he,← sum_filter]

end DswBreach.Affine
