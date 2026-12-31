import Conjectures.TriangleLogSaving.Gc06.Bill
import Conjectures.TriangleLogSaving.Gc06.Tempo
import Conjectures.TriangleLogSaving.Gc06.EulerG
import Conjectures.TriangleLogSaving.Gc06.Pass

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

open GreenTao
private theorem payNum (G F L C N U B X ε : ℝ) (hg : 0 ≤ G) (_hu : 0 ≤ U)
    (hN : 0 ≤ N) (hl : 1 ≤ L) (hc : G ≤ L)
    (hc' : U ≤ L^3) (hd : L^10 ≤ B) (hb : X*L^4 ≤ N)
    (hx : 0 ≤ X) (he : 4 ≤ ε*L)
    (hi : 1-U/B ≤ G*F) (hj : N*F ≤ C+2*N/B*U+X) : (1-ε)*N ≤ G*C := by
  have hp : 0 < L := by linarith
  have bp : 0 < B := lt_of_lt_of_le (by positivity) hd
  have h5 : L^5 ≤ B := le_trans (pow_le_pow_right₀ hl (by decide)) hd
  have hU : U*G*L ≤ B := by
    calc
      _ ≤ L^3*L*L := mul_le_mul_of_nonneg_right (mul_le_mul hc' hc hg (by positivity)) hp.le
      _ = L^5 := by ring
      _ ≤ _ := h5
  have h1 : U/B*N ≤ N/L := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ bp hp]
    have hUL : U*L ≤ B := le_trans (mul_le_mul_of_nonneg_right hc' hp.le)
      (by nlinarith [show L^4 ≤ B from (pow_le_pow_right₀ hl (by decide : 4 ≤ 10)).trans hd])
    nlinarith only [mul_le_mul_of_nonneg_right hUL hN]
  have h2 : G*(2*N/B*U) ≤ 2*N/L := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ bp hp]
    linarith only [mul_le_mul_of_nonneg_left hU hN]
  have h3 : G*X ≤ N/L := by
    apply (le_div_iff₀ hp).mpr
    have hr : G*L ≤ L^4 := (mul_le_mul_of_nonneg_right hc hp.le).trans
      (by simpa [pow_two] using pow_le_pow_right₀ hl (by decide : 2 ≤ 4))
    nlinarith only [hb,mul_le_mul_of_nonneg_left hr hx]
  have h4 : 4*N/L ≤ ε*N := (div_le_iff₀ hp).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right he hN])
  rw [mul_div_assoc 2 N L] at h2
  rw [mul_div_assoc] at h4
  linarith only [mul_le_mul_of_nonneg_left hj hg,mul_le_mul_of_nonneg_right hi hN,h1,h2,h3,h4]

theorem fogBound (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ w : ℕ,
      selbergG (fogV k w N) (gtR k N) ≤ C*√(log N) := by
  obtain ⟨C,hc,h⟩ := bill
  refine ⟨C,hc,?_⟩
  filter_upwards [h,tempo k hk] with N ha hs w
  obtain ⟨hy,m,hm,_,hR,_⟩ := hs
  have hy' := (le_self_pow₀ (by omega : 1 ≤ cutY N) hm.ne').trans hR
  exact (ha (gtW w) (gtR k N)).2 (eulerG (W:=gtW w) (by
    unfold gtW
    exact prod_pos fun p hp => (mem_filter.mp hp).2.pos) hR hy' (by omega)).2

theorem massPass (k : ℕ) (hk : 3 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ W b : ℕ, 0 < W →
      (1-ε)*(N:ℝ) ≤ selbergG (sieveV W (gtR k N) (cutY N)) (gtR k N) *
        (((range N).filter fun x : ℕ => passP W (cutY N) b x).card:ℝ) := by
  obtain ⟨C,hc,h⟩ := bill
  have tl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,tempo k hk,tl.eventually_ge_atTop 1,tl.eventually_ge_atTop (C^2),
    tl.eventually_ge_atTop (4/ε)] with N ha hs hl hlc he' W b hw
  obtain ⟨hy,m,hm,hB,hR,hX⟩ := hs
  have hy' := (le_self_pow₀ (by omega : 1 ≤ cutY N) hm.ne').trans hR
  have hG := eulerG hw hR hy' (by omega)
  have hu := ha W (gtR k N)
  have hC : C ≤ √(log N) := le_sqrt_of_sq_le hlc
  have hC' : C * √(log N) ≤ log N := by nlinarith [sq_sqrt (log_natCast_nonneg N)]
  apply payNum _ _ _ _ _ _ _ _ _ (selbergG_nonneg _ _) (prod_nonneg fun _ _ => by positivity)
    (by positivity) hl ((hu.2 hG.2).trans hC') hu.1 hB hX (by positivity)
    (by rw [div_le_iff₀ he] at he'; linarith) hG.1
  exact passCount hw hy hm
end TileC
