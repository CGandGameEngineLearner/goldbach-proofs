import Conjectures.TriangleLogSaving.Eg05.Trilinear

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05
open Fourier

variable {M W L : ℕ} [NeZero L] {A : Side}

def pull (p : ℤ × ℕ) := -p.1*(p.2:ℤ)
def redPull (L : ℕ) (p : ℤ × ℕ) := (pull p : ZMod L)

lemma pull_small (r : Span M W) {p : ℤ × ℕ} (hh : p.1 ∈ heights M W) (hb : p.2 < M) :
    2*(pull p).natAbs ≤ M^6 := by
  rw [pull,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
  refine le_trans ?_ r.size3
  refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (mem_heights.mp hh) hb.le)).trans ?_
  rw [mul_assoc (W^2),← pow_succ,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

omit [NeZero L] in
lemma pull_card (h : Valid A M W) (r : Span M W) (z : Room M L) (y : ZMod L) :
    (((heights M W).erase 0 ×ˢ A.B).filter fun p => redPull L p = y).card ≤ W := by
  let T := ((heights M W).erase 0 ×ˢ A.B).filter fun p => redPull L p = y
  have mems (p) (hp : p ∈ T) : p.1 ≠ 0 ∧ p.1 ∈ heights M W ∧ p.2 ∈ A.B := by
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hp).1
    exact ⟨(mem_erase.mp h1).1,(mem_erase.mp h1).2,h2⟩
  have small (p) (hp : p ∈ T) : 2*(pull p).natAbs ≤ M^6 :=
    pull_small r (mems _ hp).2.1 (h.anchor _ (mems _ hp).2.2).hi
  have eq (p) (hp : p ∈ T) (q) (hq : q ∈ T) : pull p = pull q := by
    apply sub_eq_zero.mp
    apply near_zero (L:=L)
    · refine (Int.natAbs_sub_le _ _).trans_lt ?_
      have := small p hp
      have := small q hq
      have := z.big
      omega
    rw [Int.cast_sub,sub_eq_zero]
    exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  change T.card ≤ W
  rcases T.eq_empty_or_nonempty with e|⟨p,hp⟩
  · simp [e]
  have pos (j) (hj : j ∈ T) : (j.2:ℤ) ≠ 0 := by
    exact_mod_cast (h.anchor _ (mems _ hj).2.2).prime.ne_zero
  have hpos : pull p ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (mems _ hp).1) (pos _ hp)
  refine le_trans ?_ (r.tau (pull p).natAbs (Int.natAbs_pos.mpr hpos)
    (by have := small _ hp; omega))
  apply card_le_card_of_injOn Prod.snd
  · intro q hq
    apply Nat.mem_divisors.mpr
    refine ⟨?_, (Int.natAbs_pos.mpr hpos).ne'⟩
    rw [eq _ hp q hq,pull,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_left _ _
  · intro i hi j hj e
    have he := eq i hi j hj
    unfold pull at he
    rw [e] at he
    exact Prod.ext (neg_injective (mul_right_cancel₀ (pos j hj) he)) e

def sample (S : Finset (ZMod L)) (f : ZMod L → ℂ) (y : ZMod L) :=
  poly S (fun t => t.val) f y / L

lemma sample_eq (S : Finset (ZMod L)) (f : ZMod L → ℂ) (n : ℤ) :
    sample S f (n:ZMod L) = (∑ t ∈ S, f t * wave t n)/L := by
  unfold sample poly
  simp only [wave,Int.cast_natCast,ZMod.natCast_zmod_val]
  simp only [mul_comm (n:ZMod L)]

lemma sample_energy (S : Finset (ZMod L)) (f : ZMod L → ℂ) :
    ∑ y, ‖sample S f y‖^2 = (∑ t ∈ S, ‖f t‖^2)/L := by
  have hi : Set.InjOn (fun t : ZMod L => (((t.val:ℤ):ZMod L))) ↑S := by
    intro t _ v _ e
    simpa using e
  have he := parseval S (fun t => t.val) f hi
  rw [Fintype.expect_eq_sum_div_card,ZMod.card] at he
  simp only [sample,norm_div,Complex.norm_natCast,div_pow,← Finset.sum_div]
  rw [sq,← div_div,he]

lemma bridge_sum (S : Finset (ZMod L)) (f : ZMod L → ℂ) (H : ℤ) :
    (∑ t ∈ S, f t*A.bridge H t)/L =
    ∑ b ∈ A.B, wt b * sample S f (redPull L (H,b)) := by
  simp only [Side.bridge,mul_sum,redPull,pull,sample_eq,neg_mul,mul_div_assoc']
  rw [sum_comm]
  simp only [Finset.sum_div]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Valid.bridge_energy (h : Valid A M W) (r : Span M W) (z : Room M L)
    (S : Finset (ZMod L)) (f : ZMod L → ℂ) :
    ∑ H ∈ (heights M W).erase 0, ‖(∑ t ∈ S, f t*A.bridge H t)/L‖^2 ≤
      (M:ℝ)*W^3*((∑ t ∈ S, ‖f t‖^2)/L) := by
  let T := (heights M W).erase 0 ×ˢ A.B
  have hv : ∑ p ∈ T, ‖sample S f (redPull L p)‖^2 ≤ (W:ℝ)*((∑ t ∈ S, ‖f t‖^2)/L) := by
    refine (sum_fibers_upper (m:=W) T (redPull L) (fun y => ‖sample S f y‖^2)
      (fun _ => sq_nonneg _) (pull_card h r z)).trans ?_
    rw [← sample_energy S f]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)) (by positivity)
  have hw : ∑ b ∈ A.B, ‖wt b‖^2 ≤ (M:ℝ)*W^2 := by
    refine (sum_le_sum fun i hi =>
      pow_le_pow_left₀ (norm_nonneg _) ((h.anchor _ hi).mass r) 2).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Sized.card h.anchor) (sq_nonneg _)
  simp_rw [bridge_sum]
  refine (sum_le_sum fun H _ => (cs_prod A.B wt (fun b => sample S f (redPull L (H,b)))).trans
    (mul_le_mul_of_nonneg_right hw (by positivity))).trans ?_
  rw [← mul_sum, ← sum_product']
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)

end EG05
end
