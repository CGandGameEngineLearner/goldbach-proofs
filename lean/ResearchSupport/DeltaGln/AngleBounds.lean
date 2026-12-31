import ResearchSupport.DeltaGln.AngleFourier
import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich

/-! A half-interval refinement of the verified Vaaler module. In addition
to the sandwich, we need frequency decay. We use the unweighted integral
of the boundary kernel, which controls all cosine moments at once. -/
set_option autoImplicit false
open Finset Real MeasureTheory
noncomputable section
namespace GoldbachGL
namespace Angle

theorem coefficient_bounds {M : ℕ} (hM : 2 ≤ M) {f w : ℝ → ℝ}
    (hf : Vaaler.CosPoly (8*M) f) (hw : Continuous w)
    (hi : (∫ t in (0:ℝ)..π, w t) ≤ 4194304 / (M:ℝ))
    (hL : ∀ t, 0 ≤ t → t ≤ π/2 → |f t-1| ≤ w t)
    (hR : ∀ t, π/2 ≤ t → t ≤ π → |f t-(-1)| ≤ w t) :
    ∃ a : ℕ → ℝ, (∀ m ≤ 8*M, |a m| ≤ 100000000 / ((m:ℝ)+1)) ∧
      |a 0| ≤ 100000000 / (M:ℝ) ∧ |a 2| ≤ 100000000 / (M:ℝ) ∧
      ∀ t, (∑ j ∈ range (8*M+1), a j * Real.cos ((j:ℝ)*t)) = f t := by
  have hfc := Vaaler.poly_cont hf
  obtain ⟨a, ha⟩ := hf
  have hM' : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0:ℝ) < M := by linarith
  have hb (m : ℕ) (hm : m ≤ 8*M) : |a m| ≤ |ideal m| + 4194304 / (M:ℝ) :=
    (bound_by_width ha hm hfc hw hL hR).trans (add_le_add le_rfl hi)
  have hsmall : 4194304 / (M:ℝ) ≤ 100000000 / (M:ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) hMp.le
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro m hm
    have hmr : (m:ℝ) ≤ 8*M := by exact_mod_cast hm
    have ht : 4194304 / (M:ℝ) ≤ 99999996 / ((m:ℝ)+1) := by
      rw [div_le_div_iff₀ hMp (by positivity)]
      linarith
    exact (hb m hm).trans ((add_le_add (ideal_le m) ht).trans_eq (by rw [← add_div]; norm_num))
  · have h := hb 0 (Nat.zero_le _)
    rw [ideal_zero, abs_zero, zero_add] at h
    exact h.trans hsmall
  · have h := hb 2 (by omega)
    rw [ideal_two, abs_zero, zero_add] at h
    exact h.trans hsmall
  · intro t
    rw [ha, show Icc 0 (8*M) = range (8*M+1) by ext i; simp]

theorem two_sided {u l w : ℝ → ℝ} (hgap : ∀ t, u t - l t = w t)
    {x z : ℝ} (hz : l x ≤ z ∧ z ≤ u x) {f : ℝ → ℝ} (hf : ∀ t, l t ≤ f t ∧ f t ≤ u t) :
    |f x-z| ≤ w x := by
  rw [abs_le, ← hgap]
  constructor <;> linarith [hf x]

end Angle

open GoldbachGL.Angle in
theorem sign_cos_bounds (M : ℕ) (hM : 2 ≤ M) :
    ∃ c d : ℕ → ℝ,
      (∀ m ≤ 8*M, |c m| ≤ 100000000 / ((m:ℝ)+1) ∧ |d m| ≤ 100000000 / ((m:ℝ)+1)) ∧
      |c 0| ≤ 100000000 / (M:ℝ) ∧ |c 2| ≤ 100000000 / (M:ℝ) ∧
      |d 0| ≤ 100000000 / (M:ℝ) ∧ |d 2| ≤ 100000000 / (M:ℝ) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ π →
        (∑ m ∈ range (8*M+1), c m * Real.cos ((m:ℝ)*θ)) ≤ (if 0 ≤ Real.cos θ then 1 else -1) ∧
        (if 0 ≤ Real.cos θ then 1 else -1) ≤ (∑ m ∈ range (8*M+1), d m * Real.cos ((m:ℝ)*θ)) := by
  let n := 4*M
  have hn : 1 ≤ n := by unfold n; omega
  have hnm : 2*n ≤ 8*M := by unfold n; omega
  have hc : 0 ≤ π/2 := by positivity
  have hc' : π/2 ≤ π := by linarith [pi_pos]
  let F t := 2 * Vaaler.A n (π/2) t - 1
  let B := Vaaler.J n (π/2)
  let l t := F t - 131072 * B t
  let u t := F t + 131072 * B t
  let w t := 262144 * B t
  have hF : Vaaler.CosPoly (8*M) F :=
    ((Vaaler.A_cos hnm (π/2)).smul 2).sub (Vaaler.CosPoly.const (8*M) 1)
  have hB : Vaaler.CosPoly (8*M) B := Vaaler.J_cos hnm (π/2)
  have hw : Continuous w := Vaaler.poly_cont (hB.smul 262144)
  have hl : Vaaler.CosPoly (8*M) l := hF.sub (hB.smul 131072)
  have hu : Vaaler.CosPoly (8*M) u := hF.add (hB.smul 131072)
  have hgap (t : ℝ) : u t - l t = w t := by unfold u l w; ring
  have horder (t : ℝ) : l t ≤ u t := by
    unfold l u B
    linarith [(Vaaler.J_bound n (π/2) t).1]
  have hi : (∫ t in (0:ℝ)..π, w t) ≤ 4194304 / (M:ℝ) := by
    unfold w B
    rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (Vaaler.J_integral hn (π/2)) (by norm_num :
      (0:ℝ) ≤ 262144)).trans_eq ?_
    unfold n
    push_cast
    ring
  have left (t : ℝ) (h₀ : 0 ≤ t) (ht : t ≤ π/2) : l t ≤ 1 ∧ 1 ≤ u t := by
    unfold l u F B
    have hj := (Vaaler.J_bound n (π/2) t).1
    have ha := (Vaaler.A_bound hn hc hc' t).2
    have hr := Vaaler.near_left hn hc hc' h₀ ht
    constructor <;> linarith
  have right (t : ℝ) (ht : π/2 ≤ t) (hπ : t ≤ π) : l t ≤ -1 ∧ -1 ≤ u t := by
    unfold l u F B
    have hj := (Vaaler.J_bound n (π/2) t).1
    have ha := (Vaaler.A_bound hn hc hc' t).1
    have hr := Vaaler.near_right hn hc hc' ht hπ
    constructor <;> linarith
  obtain ⟨c, hc₁, hc₀, hc₂, hec⟩ := coefficient_bounds hM hl hw hi
    (fun t ht ht' => two_sided hgap (left t ht ht') (fun x => ⟨le_rfl, horder x⟩))
    (fun t ht ht' => two_sided hgap (right t ht ht') (fun x => ⟨le_rfl, horder x⟩))
  obtain ⟨d, hd₁, hd₀, hd₂, hed⟩ := coefficient_bounds hM hu hw hi
    (fun t ht ht' => two_sided hgap (left t ht ht') (fun x => ⟨horder x, le_rfl⟩))
    (fun t ht ht' => two_sided hgap (right t ht ht') (fun x => ⟨horder x, le_rfl⟩))
  refine ⟨c,d,fun m hm => ⟨hc₁ m hm, hd₁ m hm⟩,hc₀,hc₂,hd₀,hd₂,?_⟩
  intro θ h₀ hπ
  rw [hec, hed]
  rcases le_or_gt θ (π/2) with h|h
  · rw [ite_eq_left (cos_nonneg_of_mem_Icc ⟨by linarith, h⟩)]
    exact left θ h₀ h
  · rw [ite_eq_right (not_le.mpr (cos_neg_of_pi_div_two_lt_of_lt h (by linarith [pi_pos])))]
    exact right θ h.le hπ

end GoldbachGL
