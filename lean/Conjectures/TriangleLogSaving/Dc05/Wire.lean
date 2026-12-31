import Conjectures.TriangleLogSaving.Dc05.Mass
import Conjectures.TriangleLogSaving.Dc05.Logs
import Conjectures.TriangleLogSaving.Dc05.Tone

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Wdg

open scoped Topology

variable {Z N D : ℕ} {X V d δ : ℝ}

theorem normalized (g : Geo Z N D X V d δ) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ δ) (hc : 0 ≤ c) (hc' : c ≤ δ) :
    let S := stripe Z N D V d a b c
    |(S.card:ℝ) * rate X V d - wt N S| * log Z ≤ 64*wt N S := by
  intro S
  have hl : 0 ≤ log Z := by linarith [g.large]
  have hh := (logs g ha hab hb hc hc').2
  have he : (S.card:ℝ) * rate X V d = ∑ _e ∈ S, rate X V d := by simp
  rw [he,wt,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hl).trans ?_
  rw [sum_mul,mul_sum]
  exact sum_le_sum fun e he => (hh e he).2

theorem charged (g : Geo Z N D X V d δ) (hn : Nice Z N) (hk : Kind Z)
    (hz : (log Z ^ 11)^4 ≤ Z) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ δ) (hc : 0 ≤ c) (hc' : c ≤ δ) :
    let S := stripe Z N D V d a b c
    let m := (pside V a - pside V b)*(qtop D d c - qbot D)
    |wt N S - sg N * m| * log Z ^ 11 ≤ 4*sg N*X := by
  intro S m
  have hV := g.vp
  have hd : 100 ≤ d := by linarith [g.wide,g.gap]
  have ht : log Z ^ 11 ≤ V/2 := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0)
    (by positivity) (hz.trans g.big)
  have h0 : 100 ≤ V/2 :=
    (g.large.trans (le_self_pow₀ (by linarith [g.large]) (by decide : 11 ≠ 0))).trans ht
  obtain ⟨l1,l2,l3,r1,r2,r3,r4⟩ := framed g ha hab hb hc hc'
  have hp : V/2 ≤ pside V b := by linarith
  have hq : V/2 ≤ qbot D := by linarith [g.gap]
  have hm : (Z:ℝ)/8 ≤ pside V b * qbot D := by
    have hi := mul_le_mul hp r1 (by linarith) (by linarith)
    have hj : (Z:ℝ) ≤ N := by exact_mod_cast g.nz
    linarith [g.half,g.prod]
  have hu : pside V a * qtop D d c ≤ 2*(Z:ℝ)/3 := by
    have hi := mul_le_mul l3 r4 (by linarith) hV.le
    have hj : (8:ℝ)*N ≤ 9*Z := by exact_mod_cast g.zn
    linarith [g.half,g.prod]
  refine (mass hn hk (tone g) g.large _ _ _ _ (h0.trans hp) (by linarith)
    (g.big.trans (pow_le_pow_left₀ (by linarith) hp 4))
    (g.big.trans (pow_le_pow_left₀ (by linarith) hq 4))
    l2 (by linarith) r3 (by linarith) hm hu (l3.trans (cap g).1.le)).trans ?_
  have hs := tone g
  have hi := mul_le_mul (l2.trans l3) (show qbot D ≤ 2*d by linarith) (by linarith) hV.le
  linarith only [mul_le_mul_of_nonneg_left (show pside V b * qbot D ≤ 2*X by linarith [g.prod])
    (show 0 ≤ sg N by linarith)]

end Wdg
