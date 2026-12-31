import Conjectures.TriangleLogSaving.Eg05.Taper

open Finset OGPLongProof.High
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

def dilate (a : ℕ) (β : ℕ → ℂ) (n : ℕ) := if a ∣ n then β (n/a) else 0

structure FactorSum {N : ℕ} [NeZero N] (X : ℕ) (U : Finset ℕ)
    (g : ZMod N → ℂ) (β : ℕ → ℂ) : Prop where
  unit : ∀ z, ‖g z‖ ≤ 1
  bound : ∀ b, ‖β b‖ ≤ 1
  prime : ∀ a ∈ U, Nat.Prime a
  value : ∀ z, g z = if z.val ≤ X then ∑ a ∈ U, dilate a β z.val else 0

variable {M W X N : ℕ} [NeZero N] {U : Finset ℕ} {g : ZMod N → ℂ} {β : ℕ → ℂ}

lemma sum_all (F : ZMod N → ℂ) : ∑ z, F z = ∑ n ∈ range N, F n := by
  symm
  apply sum_bij (fun (n : ℕ) _ => (n:ZMod N))
  · exact fun _ _ => mem_univ _
  · intro i hi j hj he
    have he' := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (mem_range.mp hi),ZMod.val_natCast_of_lt (mem_range.mp hj)] at he'
  · exact fun z _ => ⟨z.val,mem_range.mpr z.val_lt,ZMod.natCast_zmod_val z⟩
  · exact fun _ _ => rfl

lemma sum_cutoff (h : X < N) {F : ℕ → ℂ} (hu : ∀ z : ZMod N,
    g z = if z.val ≤ X then F z.val else 0) (L : ZMod N → ℂ) :
    ∑ z, g z * L z = ∑ n ∈ range (X+1), F n * L n := by
  rw [sum_all]
  have he : range (X+1) = (range N).filter (fun n => n ≤ X) := by
    ext n; simp only [mem_filter,mem_range]; omega
  rw [he,sum_filter]
  exact sum_congr rfl fun n hn => by rw [hu,ZMod.val_natCast_of_lt (mem_range.mp hn),
    ite_mul,zero_mul]

lemma sum_dilate {a : ℕ} (ha : 0 < a) (X : ℕ) (β : ℕ → ℂ) (L : ℕ → ℂ) :
    (∑ n ∈ range (X+1), dilate a β n * L n) =
      ∑ b ∈ range (X/a+1), β b * L (a*b) := by
  have h : (range (X+1)).filter (fun n => a ∣ n) =
      (range (X/a+1)).image (fun b => a*b) := by
    ext n
    rw [mem_filter,mem_range,Nat.lt_succ_iff,mem_image]
    constructor
    · rintro ⟨hl,b,rfl⟩
      exact ⟨b,mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha).mpr
        (by rwa [Nat.mul_comm]))),rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le ha).mp (Nat.lt_succ_iff.mp (mem_range.mp hb)),dvd_mul_right _ _⟩
  simp only [dilate,ite_mul,zero_mul,←sum_filter]
  rw [h,sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left ha e)]
  simp only [Nat.mul_div_cancel_left _ ha]

lemma FactorSum.total (h : FactorSum X U g β) (hx : X < N) (L : ZMod N → ℂ) :
    ∑ z, g z * L z =
      ∑ a ∈ U, ∑ b ∈ range (X/a+1), β b * L ((a:ZMod N)*b) := by
  rw [sum_cutoff (F:=fun n => ∑ a ∈ U, dilate a β n) hx h.value]
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a ha => by
    simpa only [Nat.cast_mul] using sum_dilate (h.prime a ha).pos X β (fun n => L n)

lemma FactorSum.cubes (h : FactorSum X U g β) (hx : X < N) (s : ℕ) :
    ‖cube s g‖ ≤ (∑ a ∈ U, rowNorm (X/a+1) s a g β)/(N:ℝ) := by
  rw [cube_dual,Fintype.expect_eq_sum_div_card,ZMod.card,h.total hx,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le ..) (by positivity)

lemma dyadic_count (h : Span M W) : Nat.log 2 M ≤ 2*W := by
  have he : (2:ℝ)^(Nat.log 2 M) ≤ M := by
    exact_mod_cast Nat.pow_log_le_self 2 h.mpos.ne'
  have hg := (Real.log_le_log (by positivity) he).trans h.small_log
  rw [Real.log_pow] at hg
  have hl : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht : (Nat.log 2 M:ℝ) ≤ 2*W := by
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 M))]
  exact_mod_cast ht

lemma mark_log {a t : ℕ} (ha : Nat.Prime a) (ht : Nat.log 2 a = t) : mark (2^t) a := by
  subst t
  exact ⟨ha,Nat.pow_log_le_self _ ha.ne_zero,by
    rw [←pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) _⟩

end EG05.Uniform
end
