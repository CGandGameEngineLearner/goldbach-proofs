import Conjectures.Cuts.Refute92d1305f419496a992206c8f.MassDens
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.MassCount

-- Uses our verified GR05 price estimate (following kamyururi and zcxiaobao).
open Finset Filter Real
open scoped Classical
noncomputable section
namespace AsymG
open Crown

private theorem cashBound : ∀ᶠ n : ℕ in atTop, 100 * cash n * z n 9 ≤ n := by
  obtain ⟨a,ha,h⟩ := price
  have ht : Tendsto T atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [room,h,ht.eventually_ge_atTop (100/a)] with n r hp hb
  have hr : root n = T n ^ 8 := by
    rw [root,level,r.logeq,show (16:ℕ) = 8*2 by decide,pow_mul]
    exact Real.sqrt_sq (pow_nonneg r.tp.le _)
  have h1 : 100 * cash n ≤ T n ^ 9 := by
    calc
      _ ≤ 100 * (root n/a) := mul_le_mul_of_nonneg_left hp.2.1 (by norm_num)
      _ = 100/a * T n ^ 8 := by rw [hr]; ring
      _ ≤ T n * T n ^ 8 := mul_le_mul_of_nonneg_right hb (pow_nonneg r.tp.le _)
      _ = _ := (pow_succ' _ 8).symm
  rw [r.zz, ← mul_div_assoc, div_le_iff₀ (pow_pos r.tp _), mul_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_right h1 r.np.le

private theorem massStep {n : ℕ} (r : Room n) (i : ℕ) (hi : i ≤ 100) {c : ℝ}
    (h : 3 * z n i ≤ c * level n + 2 * z n 100) :
    z n (i+16) ≤ c := by
  have hl : 0 < level n := by rw [level,r.logeq]; exact pow_pos r.tp _
  apply le_of_mul_le_mul_right _ hl
  have he : z n (i+16) * level n = z n i := by
    have ht := r.tp
    rw [r.zz, r.zz, level, r.logeq, pow_add]
    field_simp
  rw [he]
  linarith only [h,r.zm hi]

theorem mass : ∀ᶠ n : ℕ in atTop, z n 17 ≤ ((core n).card:ℝ) ∧
    ∀ D : ℕ, 8*D ≤ n → Even D → z n 25 ≤ ((move n D).card:ℝ) := by
  filter_upwards [room,bank,cashBound,MassAux.count] with n r g hb hc
  obtain ⟨k,g⟩ := g
  have len (D : ℕ) (hd : 8*D ≤ n) : (n:ℝ) ≤ 10 * ((J n D).card:ℝ) := by
    have hn := r.n0
    exact_mod_cast (show n ≤ 10 * (J n D).card by
      rw [J, Nat.card_Icc, AsymG.lo, hiB]
      omega)
  constructor
  · have h := hc 0 (by omega)
    rw [MassAux.oneDens,one_mul] at h
    have sub : move n 0 ⊆ core n := by
      intro x hx
      obtain ⟨hi,hp,_⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨by simpa only [J,Nat.sub_zero,band] using hi,hp⟩
    refine le_trans (massStep r 1 (by decide) ?_ (c:=((move n 0).card:ℝ)))
      (by exact_mod_cast card_le_card sub)
    have low := r.zstep (by decide : 0 < 1)
    rw [r.z0] at low
    linarith only [h, len 0 (by omega), low,
      mul_le_mul_of_nonneg_right r.big (r.zp 1).le, r.np]
  · intro D hd he
    apply massStep r 9 (by decide)
    refine le_trans ?_ (hc D hd)
    apply le_of_mul_le_mul_left _ g.price.1
    have h := mul_le_mul_of_nonneg_right (MassAux.doubleDens n D he)
      (Nat.cast_nonneg (J n D).card : (0:ℝ) ≤ _)
    linarith only [h, len D hd, hb, r.np]

end AsymG
