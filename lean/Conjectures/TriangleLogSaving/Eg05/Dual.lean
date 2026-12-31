import Conjectures.TriangleLogSaving.Eg05.BridgeEnergy

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M W α β L R : ℕ} [NeZero L] {A : Side} {S : Finset (ZMod L)}

def magnitude (W M : ℕ) : ℝ := (W:ℝ)^22*M^5

lemma Budget.dual {w : ℤ → Twin → ℂ} {F : Twin → ℝ} (h : Budget A M W w F)
    (r : Span M W) (α β : ℕ) (t : ZMod L) :
    (A.cloud α β w).Dual (heights M W) t (magnitude W M) := by
  rintro x d ⟨u,v,c,e,hc,he,rfl,rfl,hu,hv⟩
  have point (H) :
      ‖(A.cloud α β w).dot H t (fun p => u p.1*v p.2)‖ ≤ W^20*(M:ℝ)^4*(c*e) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b:=∑ i ∈ A.twins, F i*(c*e)) (sum_le_sum fun i hi => ?_) ?_
    · rw [norm_mul,norm_mul,norm_wave,mul_one,norm_mul]
      exact mul_le_mul (h.cap H _ hi) (mul_le_mul (hu _ hi) (hv _ hi) (norm_nonneg _) hc)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (h.nonneg _)
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right h.total (by positivity)
  refine (sum_le_sum fun H _ => pow_le_pow_left₀ (norm_nonneg _) (point H) 2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hs : ((heights M W).card:ℝ) ≤ (W:ℝ)^4*M^2 :=
    le_trans (by exact_mod_cast height_card r : ((heights M W).card:ℝ) ≤ 3*(W:ℝ)^2*M^2)
      (mul_le_mul_of_nonneg_right (r.absorb (by decide) (by norm_num)) (by positivity))
  exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq (by unfold magnitude; ring)

namespace Valid

variable (h : Valid A M W) (r : Span M W) (l : PairSize W α β) (z : Room M L)
  {u v : ℕ → ℂ} {c e : ℝ}
  (hc : 0 ≤ c) (he : 0 ≤ e)
  (hu : ∀ p ∈ A.U.base, ‖u p.1‖ ≤ c) (hv : ∀ p ∈ A.V.base, ‖v p.1‖ ≤ e)
include h r l z hc he hu hv

lemma dual_point (t : ZMod L) (H : ℤ) (S : Finset (ZMod L)) :
    ‖(A.cloud α β (A.cut α β S)).dot H t (fun p => u p.1*v p.2)‖ ≤
      (M:ℝ)^4 * W^7*(c*e) := by
  let F := A.U.tri α u t
  let G := A.V.tri β (fun i => conj (v i)) t
  let J (k : ZMod L) := conj (G k) * A.bridge H k
  have hF := h.left.tri_energy r hu hc l.ap l.al t z S
  have hv' (p) (hp : p ∈ A.V.base) : ‖conj (v p.1)‖ ≤ e := by simpa using hv p hp
  have hG := h.right.tri_energy (u:=fun i => conj (v i)) r hv' he l.bp l.bl t z S
  have hJ : ∑ k ∈ S, ‖J k‖^2 ≤ L*((M:ℝ)^3*W^6*e^2)*((M:ℝ)*W)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hG (sq_nonneg _))
    rw [sum_mul]
    apply sum_le_sum
    intro k _
    unfold J
    rw [norm_mul,mul_pow,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.bridge_norm r H k) 2)
      (sq_nonneg _)
  rw [Side.dot_cut,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast NeZero.pos L
    : (0:ℝ)<L)]
  apply le_of_sq_le_sq _ (by positivity)
  simp_rw [mul_assoc (A.U.tri _ _ _ _)]
  exact (cs_prod S F J).trans ((mul_le_mul hF hJ (by positivity) (by positivity)).trans_eq (by ring))

omit hc in
lemma dual_minor_sq (t : ZMod L)
    (hm : ∀ k ∈ S, MatrixBound ((α:ZMod L)*k) (M^2) M (R^2)) :
    (R:ℝ)^2 * ∑ H ∈ (heights M W).erase 0,
        ‖(A.cloud α β (A.cut α β S)).dot H t (fun p => u p.1*v p.2)‖^2 ≤
      22*(M:ℝ)^10*W^15*(c*e)^2 := by
  let F := A.U.tri α u t
  let G := A.V.tri β (fun i => conj (v i)) t
  let J (k : ZMod L) := F k * conj (G k)
  have hv' (p) (hp : p ∈ A.V.base) : ‖conj (v p.1)‖ ≤ e := by simpa using hv p hp
  have hG := h.right.tri_energy (u:=fun i => conj (v i)) r hv' he l.bp l.bl t z S
  have hJ : (R:ℝ)^2 * ∑ k ∈ S, ‖J k‖^2 ≤
      (22*(M:ℝ)^6*W^6*c^2)*(L*((M:ℝ)^3*W^6*e^2)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hG (by positivity))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro k hk
    unfold J
    rw [norm_mul,mul_pow,Complex.norm_conj,← mul_assoc,← Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right (h.left.tri_minor r hu _ _ (hm k hk)) (sq_nonneg _)
  have hb := h.bridge_energy r z S J
  simp_rw [Side.dot_cut]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_
  rw [mul_left_comm,← mul_div_assoc]
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hJ hl.le)
    (by positivity)).trans_eq ?_
  field_simp

lemma dual_minor_all (t : ZMod L)
    (hm : ∀ k ∈ S, MatrixBound ((α:ZMod L)*k) (M^2) M (R^2)) (hR : 0 < R) (hr : R ≤ M) :
    ∑ H ∈ heights M W, ‖(A.cloud α β (A.cut α β S)).dot H t (fun p => u p.1*v p.2)‖^2 ≤
      (magnitude W M/R*(c*e))^2 := by
  rw [div_mul_eq_mul_div,div_pow,le_div_iff₀ (by positivity),mul_comm _ ((R:ℝ)^2)]
  rw [← add_sum_erase _ _ (show (0:ℤ) ∈ heights M W from mem_heights.mpr (by simp)),mul_add]
  refine (add_le_add (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg R)
    (Nat.cast_le.mpr hr) 2) (pow_le_pow_left₀ (norm_nonneg _)
      (h.dual_point r l z hc he hu hv t 0 S) 2) (sq_nonneg _) (sq_nonneg _))
    (h.dual_minor_sq r l z he hu hv t hm)).trans ?_
  have hw : (W:ℝ)^14 + 22*(W:ℝ)^15 ≤ (W:ℝ)^44 := by
    have h1 := r.power (show 14 ≤ 15 by decide)
    have h2 := r.absorb (show 15 < 44 by decide) (show (23:ℝ) ≤ 100 by norm_num)
    linarith only [h1,h2]
  unfold magnitude
  convert mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (M:ℝ)^10*(c*e)^2) using 1 <;> ring

omit hc he hu hv in
lemma dual_minor (t : ZMod L)
    (hm : ∀ k ∈ S, MatrixBound ((α:ZMod L)*k) (M^2) M (R^2)) (hR : 0 < R) (hr : R ≤ M) :
    (A.cloud α β (A.cut α β S)).Dual (heights M W) t (magnitude W M/R) := by
  rintro x d ⟨u,v,c,e,hc,he,rfl,rfl,hu,hv⟩
  rcases A.twins.eq_empty_or_nonempty with hs|⟨p,hp⟩
  · simp [Cloud.dot,Side.cloud,hs,sq_nonneg]
  obtain ⟨hp,hp'⟩ := mem_product.mp hp
  apply h.dual_minor_all r l z hc he _ _ t hm hR hr
  · exact fun i hi => hu (i,p.2) (mem_product.mpr ⟨hi,hp'⟩)
  · exact fun j hj => hv (p.1,j) (mem_product.mpr ⟨hp,hj⟩)

end Valid
end EG05
end
