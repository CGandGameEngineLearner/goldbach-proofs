import Conjectures.Goldbach.SurplusAffineHingeMove.HAccount
import Conjectures.Goldbach.SurplusAffineHingeMove.HBundle
import Conjectures.Goldbach.SurplusAffineHingeMove.HFinishBands
import Conjectures.Goldbach.SurplusAffineHingeMove.HMiddleBase
namespace NianAffineMove
open Finset Filter
open scoped Classical
noncomputable section

private lemma combine_outer {L M G P A B C x y X Y T : ℝ}
    (hl : 0 < L) (hm : 0 ≤ M) (hg : 1 ≤ G) (hp : 0 ≤ P) (ha : 0 < A)
    (ht : T ≤ x+y+M/L^3)
    (hx : x ≤ A*G*M/L^2*X) (hy : y ≤ A*G*M/L^2*Y)
    (hb : X ≤ B*P) (hb0 : 0 < B) (hc : Y ≤ C*(P+1/L)) :
    T ≤ G*M/L^2*(A*(B+C)+1)*(P+1/L) := by
  have gg : 0 < G := zero_lt_one.trans_le hg
  have ha' : 0 ≤ A*G*M/L^2 := by positivity
  have hi : M/L^3 ≤ G*M/L^2 * (P+1/L) := by
    calc
      _ = M/L^2 * (1/L) := by field_simp
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right
        (le_mul_of_one_le_left hm hg) (by positivity))
        (le_add_of_nonneg_left hp) (by positivity) (by positivity)
  have hxb := hx.trans (mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (show 0 ≤ 1/L by positivity) : P ≤ P + 1/L) hb0.le)) ha')
  have hyc := hy.trans (mul_le_mul_of_nonneg_left hc ha')
  exact (ht.trans (add_le_add (add_le_add hxb hyc) hi)).trans (le_of_eq (by ring))

theorem finish_outer (inv : InvInput) (mid : MidLaw) (siv : HSieveLaw) : OuterLaw := by
  intro δ hd hu
  obtain ⟨A,ha,hA⟩ := bundled siv
  obtain ⟨B,hb,hB⟩ := firstBound
  obtain ⟨C,hc,hC⟩ := pairBound inv mid hd
  refine ⟨A*(B+C)+1,by positivity,?_⟩
  filter_upwards [accounting inv hd hu,hB,hC,eventually_ge_atTop 2] with N hn h1 h2 hN
  intro he g b h a hg hgn hh ha0 ha1 hz0 hz1
  have hl := Real.log_pos (by exact_mod_cast hN : (1:ℝ)<N)
  have hu' := Peel.u_nn hl g
  have hz : |a| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have ht := hn g b h a hg hgn hh ha0 ha1 hz0 hz1
  obtain ⟨hx,hy⟩ := hA N g δ b h a hN he hg
  rw [mul_assoc A (oddEuler N)] at hx hy
  have hG := one_le_mul_of_one_le_of_one_le (oddEuler_ge_one N) (oddEuler_ge_one g)
  exact combine_outer hl (by positivity) hG (Peel.gain_nn b h) ha ht hx hy
    (h1 b h) hb (h2 b h a hh hz)

end
end NianAffineMove
