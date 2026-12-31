import Conjectures.TriangleLogSaving.Eg05.Dyadic

open Finset OGPLongProof.High
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

variable {M W K N s L C : ℕ} [NeZero N]
  {U : Finset ℕ} {g : ZMod N → ℂ} {β : ℕ → ℂ}

lemma lower_bound_two {r : ℝ} (hr : 0 ≤ r) (h : ∀ z, ‖g z‖ ≤ 1)
    (ht : ∀ t, ‖coeff g t‖ ≤ r) : ‖cube 2 g‖ ≤ r := by
  have hd (x : ZMod N) : ‖dual 2 g x‖ ≤ r := by
    rw [dual_two_dft]
    apply (norm_sum_le ..).trans
    apply le_trans _ (mul_le_of_le_one_left hr (coeff_parseval h))
    rw [sum_mul]
    refine sum_le_sum fun t _ => ?_
    simp only [norm_mul,norm_star,character,ZMod.stdAddChar_apply,Circle.norm_coe,
      mul_one,sq]
    exact mul_le_mul_of_nonneg_left (ht t) (by positivity)
  rw [cube_dual,Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  apply (norm_sum_le ..).trans
  refine (sum_le_card_nsmul _ _ r (fun z _ => ?_)).trans_eq
    (by rw [nsmul_eq_mul,card_univ,mul_comm])
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h z)).trans (hd z)

def gain (K L : ℕ) := (L+2)*2*K

lemma gain_pos (hK : 1 ≤ K) (L : ℕ) : 1 ≤ gain K L :=
  Nat.mul_pos (by omega) hK

lemma take_step (s : ℕ) (hs : 2 ≤ s) : ∃ K : ℕ, 1 ≤ K ∧
    ∀ {M W N L : ℕ} [NeZero N] {g : ZMod N → ℂ},
    Span M W → N = 8*M^3 → (∀ x, ‖g x‖ ≤ 1) →
    ‖cube s g‖ ≤ ((W:ℝ)^(2*gain K L+1))⁻¹ →
    AllRect M W (W^(L+2)) (s+1) (gain K L) g := by
  obtain ⟨k,hk,up⟩ := bilinear_lower s hs
  refine ⟨k,hk,?_⟩
  intro M W N L _ g h hn hg h₀ A hlo hhi
  have hA : 1 ≤ A := (one_le_pow₀ h.pos).trans hlo
  have hAM : A ≤ M := (Nat.le_pow (gain_pos hk L)).trans hhi
  have hB := spanB_range h.mpos hA hAM
  let D := (W^(L+2))^2
  have he : D^k = W^gain k L := by unfold D gain; rw [←pow_mul,←pow_mul, mul_assoc]
  have hd : 16 ≤ (D:ℝ) := by
    have he' : W ≤ D := (Nat.le_pow (show 0 < L+2 by omega)).trans (Nat.le_pow (by decide))
    have := h.wide
    exact_mod_cast (show 16 ≤ D by omega)
  have hn' : (N:ℝ) ≤ 16*(A*spanB M A:ℝ) := by exact_mod_cast
    (show N ≤ 16*(A*spanB M A) by have := hB.2.1; omega)
  have hp : (D:ℝ)^k ≤ A := by exact_mod_cast he.trans_le hlo
  have hmn : M ≤ N := (Nat.le_pow (show 0 < 3 by decide)).trans (by omega)
  have hq : (A:ℝ)^k ≤ N := by
    have hle : k ≤ gain k L := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast (Nat.pow_le_pow_right hA hle).trans (hhi.trans hmn)
  have hw : 1 < (W:ℝ) := by have := h.wide; exact_mod_cast (show 1 < W by omega)
  have hlt : ‖cube s g‖ < 1/(D:ℝ)^(2*k) := by
    rw [one_div,show 2*k=k*2 by omega,pow_mul,←Nat.cast_pow D,he,Nat.cast_pow,
      ←pow_mul,mul_comm (gain k L)]
    exact h₀.trans_lt (inv_lt_inv₀ (by positivity) (by positivity) |>.mpr
      (pow_lt_pow_right₀ hw (by omega)))
  intro β hb
  have hl : bi A (spanB M A) (s+1) (fun _ => g) β ≤ 1/(D:ℝ) :=
    (lt_of_not_ge (fun h' => hlt.not_ge
      (up hd (h.mpos.trans_le hB.1) hn' hp hq g β hg hb h'))).le
  rw [bi_total]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by rw [← mul_div_assoc,mul_one])

def Raise (s L C : ℕ) :=
  ∀ {M W N : ℕ} [NeZero N] {U : Finset ℕ} {g : ZMod N → ℂ} {β : ℕ → ℂ},
  Span M W → N = 8*M^3 → W^C ≤ M → RangeOf M W C U →
  FactorSum (2*M^3) U g β → (∀ t, ‖coeff g t‖ ≤ ((W:ℝ)^C)⁻¹) →
  ‖cube s g‖ ≤ ((W:ℝ)^L)⁻¹

theorem raise_rule (s : ℕ) (hs : 2 ≤ s) (L : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ Raise s L C := by
  induction s,hs using Nat.le_induction generalizing L with
  | base =>
    refine ⟨L+1,by omega,?_⟩
    intro M W N _ U g β h _ _ _ hg hw
    have hw1 : 1 ≤ (W:ℝ) := by exact_mod_cast h.pos
    exact (lower_bound_two (by positivity) hg.unit hw).trans
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ hw1 (by omega)))
  | succ s hs ih =>
    obtain ⟨k,hk,up⟩ := take_step s hs
    obtain ⟨c,_,hr⟩ := ih (2*gain k L+1)
    let d := c+gain k L+L+2
    refine ⟨d,by unfold d; omega,?_⟩
    intro M W N _ U g β h hn hm hr' hg hw
    have hv (i : ℕ) (hi : i ≤ d) := (Nat.pow_le_pow_right h.pos hi).trans hm
    have hw1 : 1 ≤ (W:ℝ) := by exact_mod_cast h.pos
    have hh := hr h hn (hv c (by unfold d; omega))
      (hr'.sub h.pos hg.prime (by unfold d; omega)) hg (fun t =>
        (hw t).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hw1 (by unfold d; omega))))
    exact hg.large h hn (gain_pos hk L) (hr'.sub h.pos hg.prime (by unfold d; omega))
      (hv _ (by unfold d; omega)) (up h hn hg.unit hh)

end EG05.Uniform
end
