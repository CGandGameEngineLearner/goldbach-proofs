import Conjectures.TriangleLogSaving.Eg05.CutBudget

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05

open Fourier

variable {W M α β L R : ℕ} [NeZero L] {A : Side} {U : Band}
variable {u : ℕ → ℂ} {c : ℝ}

def twist (α : ℕ) (u : ℕ → ℂ) (t : ZMod L) (p : Core) :=
  wt2 p * wave t (↑(α*prod2 p)) * u p.1

def Band.tri (U : Band) (α : ℕ) (u : ℕ → ℂ) (t v : ZMod L) :=
  ∑ p ∈ U.base, twist α u t p * U.signal α p v

lemma tri_as_poly (α : ℕ) (t v : ZMod L) :
    U.tri α u t v = poly U.terms (fun x => (↑(α*prod3 x):ℤ))
      (fun x => twist α u t x.1 * wt x.2) v := by
  simp only [poly,Band.terms,prod3,sum_product,Band.tri,Band.signal,mul_sum,
    Nat.cast_mul,mul_assoc]

lemma tri_as_bilinear (α : ℕ) (t v : ZMod L) :
    U.tri α u t v = ∑ p ∈ U.base, ∑ f ∈ U.F,
      twist α u t p * wt f * wave ((α:ZMod L)*v) ((prod2 p:ℤ)*f) := by
  simp only [Band.tri,Band.signal,mul_sum,mul_assoc]
  refine sum_congr rfl fun p _ => sum_congr rfl fun f _ => ?_
  rw [← Int.cast_natCast (R := ZMod L) α,scale_wave,Nat.cast_mul,mul_assoc]

lemma Side.dot_cut (u u' : ℕ → ℂ) (t : ZMod L) (S : Finset (ZMod L)) (H : ℤ) :
    (A.cloud α β (A.cut α β S)).dot H t (fun p => u p.1*u' p.2) =
      (∑ v ∈ S, A.U.tri α u t v *
        conj (A.V.tri β (fun i => conj (u' i)) t v) * A.bridge H v)/L := by
  simp only [Cloud.dot,Side.cloud,Side.twins,sum_product,Side.cut_eq,base2,wtx,drift,wave_sub]
  simp only [← mul_div_assoc,div_mul_eq_mul_div,← sum_div]
  congr 1
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  simp only [Band.tri,map_sum,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  refine sum_congr rfl fun p' _ => ?_
  simp only [twist,wt2,wt,map_mul,Complex.conj_conj,Complex.conj_ofReal]
  ring

namespace Fit

variable (h : Fit U M W) (r : Span M W)
include h r

lemma twist_norm (hu : ∀ p ∈ U.base, ‖u p.1‖ ≤ c) (α : ℕ) (t : ZMod L)
    (p) (hp : p ∈ U.base) : ‖twist α u t p‖ ≤ (W:ℝ)^2*c := by
  rw [twist,norm_mul,norm_mul,norm_wave,mul_one]
  exact mul_le_mul (h.wt2_le r hp) (hu _ hp) (norm_nonneg _) (by positivity)

lemma tri_minor (hu : ∀ p ∈ U.base, ‖u p.1‖ ≤ c) (t v : ZMod L)
    (hm : MatrixBound ((α:ZMod L)*v) (M^2) M R) :
    R*‖U.tri α u t v‖^2 ≤ 22*(M:ℝ)^6*W^6*c^2 := by
  rw [tri_as_bilinear]
  have hp : Set.InjOn (fun i : ℕ => i) ↑U.F := fun _ _ _ _ e => e
  have he := hm.inject U.base U.F prod2 (fun i => i) (fun _ hi => h.prod2_lt hi)
    (fun _ hi => (h.f _ hi).hi) h.prod2_inj hp (twist α u t) wt
  apply he.trans
  have h1 : ∑ p ∈ U.base, ‖twist α u t p‖^2 ≤ (M:ℝ)^2*((W:ℝ)^2*c)^2 := by
    refine (sum_le_sum fun p hp => pow_le_pow_left₀ (norm_nonneg _) (h.twist_norm r hu α t p hp) 2).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.baseCard) (sq_nonneg _)
  have h2 : ∑ f ∈ U.F, ‖wt f‖ ^ 2 ≤ (M:ℝ)*W^2 := by
    refine (sum_le_sum fun p hp => pow_le_pow_left₀ (norm_nonneg _) ((h.f p hp).mass r) 2).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Sized.card h.f) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity)
    (by positivity)) (by positivity)).trans_eq ?_
  push_cast
  ring

lemma tri_energy (hu : ∀ p ∈ U.base, ‖u p.1‖ ≤ c) (hc : 0 ≤ c)
    (hα : 0 < α) (ha : α ≤ W) (t : ZMod L) (z : Room M L) (S : Finset (ZMod L)) :
    ∑ v ∈ S, ‖U.tri α u t v‖^2 ≤ L * ((M:ℝ)^3 * W^6*c^2) := by
  let a := fun x : Core × ℕ => (↑(α*prod3 x):ℤ)
  let w := fun x : Core × ℕ => twist α u t x.1 * wt x.2
  have hi : Set.InjOn a ↑U.terms := by
    intro i hi j hj e
    exact h.prod3_inj hi hj (Nat.eq_of_mul_eq_mul_left hα (by unfold a at e; exact_mod_cast e))
  have hv (i) (hi : i ∈ U.terms) : α * prod3 i < L :=
    ((Nat.mul_le_mul ha (h.prod3_lt hi).le).trans ((Nat.mul_le_mul_right (M^3)
      ((Nat.le_self_pow (by decide) W).trans
        (Nat.le_mul_of_pos_left (W^2) (by decide : 0 < 8)))).trans r.size3)).trans_lt z.big
  have hb (i) (hi : i ∈ U.terms) (j) (hj : j ∈ U.terms) : (a i-a j).natAbs < L := by
    have := hv i hi
    have := hv j hj
    unfold a
    omega
  have he := parseval_short U.terms a w hi hb
  rw [Fintype.expect_eq_sum_div_card,ZMod.card, div_eq_iff
    (by exact_mod_cast (NeZero.pos L).ne' : (L:ℝ) ≠ 0),mul_comm _ (L:ℝ)] at he
  simp_rw [tri_as_poly]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => by positivity)).trans ?_
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hw (x) (hx : x ∈ U.terms) : ‖w x‖ ≤ (W:ℝ)^2*c*W := by
    unfold w
    rw [norm_mul]
    exact mul_le_mul (h.twist_norm r hu α t _ (mem_product.mp hx).1)
      ((h.f _ (mem_product.mp hx).2).mass r) (norm_nonneg _) (by positivity)
  refine (sum_le_sum fun p hp => pow_le_pow_left₀ (norm_nonneg _) (hw _ hp) 2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h.termCard : (U.terms.card:ℝ) ≤ (M:ℝ)^3)
    (sq_nonneg _)).trans_eq (by ring)

end Fit
end EG05
end
