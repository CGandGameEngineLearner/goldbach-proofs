import Conjectures.Collatz.InverseWindowShift.Stop

/- For a fixed r the shortened orbit has at most 3·4^r different
endpoints. If l=n, work backwards. Otherwise bound their diameter
using the affine identity and the size of the window. -/
namespace IWIN
open Branch26 Finset IRAD IEB
variable {n m k y L l r a : ℕ}

theorem span (hb : 2^m * 3^k < 2^(l+1)) (hr : 2*r ≤ l)
    {x z : ℕ} (hx : x ∈ slice k l r (win m a (pool n y)))
    (hz : z ∈ slice k l r (win m a (pool n y))) :
    X (l-2*r) x < X (l-2*r) z + 3*4^r := by
  let d := l-2*r
  obtain ⟨hx',hxw,hxr⟩ := mem_filter.mp hx
  obtain ⟨hz',hzw,_⟩ := mem_filter.mp hz
  have hzx := (mem_filter.mp hx').2.2.trans_le
    (Nat.add_le_add_right (mem_filter.mp hz').2.1 (2^m))
  have h1 := Nat.mul_lt_mul_of_pos_left hzx (show 0 < 3^(k-r) by positivity)
  rw [mul_add] at h1
  have h2 : 3^(k-r)*2^m < 2^d*(2*4^r) := by
    rw [show 2^d*(2*4^r) = 2^(l+1) by
      rw [show (4:ℕ) = 2^2 by decide,← pow_mul,mul_left_comm,← pow_add,
        show d+2*r = l by unfold d; omega,pow_succ']
      ,mul_comm (3^_)]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))).trans_lt hb
  have h3 : R d x < 2^d*4^r := lt_of_lt_of_le hxr (Nat.le_mul_of_pos_right _ (by positivity))
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [mul_add,affine,affine,hxw,hzw]
  have h4 : 2^d*(3*4^r) = 2^d*(2*4^r)+2^d*4^r := by ring
  unfold d at *
  omega

theorem images (hb : l = n ∨ 2^m * 3^k < 2^(l+1)) (hr : 2*r ≤ l) (a y : ℕ) :
    ((slice k l r (win m a (pool n y))).image (X (l-2*r))).card ≤ 3*4^r := by
  let S := slice k l r (win m a (pool n y))
  let D := S.image (X (l-2*r))
  change D.card ≤ _
  rcases hb with rfl|hb
  · have h : D.card ≤ 2^(2*r) := by
      apply pre_card (z:=y)
      intro w hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      rw [← (block (l-2*r) (2*r) x).1,Nat.sub_add_cancel hr]
      exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
    rw [pow_mul] at h
    exact h.trans (Nat.le_mul_of_pos_left _ (by decide))
  · by_cases h : D.Nonempty
    · let b := D.min' h
      obtain ⟨z,hz,hb'⟩ := mem_image.mp (show b ∈ D from min'_mem D h)
      have hs : D ⊆ Ico b (b+3*4^r) := by
        intro v hv
        refine mem_Ico.mpr ⟨min'_le _ _ hv,?_⟩
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
        rw [← hb']
        exact span hb hr hx hz
      simpa using card_le_card hs
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem price (hk : 0 < k) (hl : 4 ≤ L) (hc : k ≤ 3^(L*(L+1)/2))
    (hn : 3^(L+4)*k ≤ l) (hb : l = n ∨ 2^m * 3^k < 2^(l+1)) (hr : r ≤ k) (a : ℕ) :
    (q k:ℝ)*((slice k l r (win m a (pool n y))).card:ℝ) ≤
      6*(12*((k:ℝ)/l))^r*(l.choose k:ℝ) := by
  have hr' : 2*r ≤ l := (Nat.mul_le_mul (by
    exact (show 2 ≤ 3^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))) hr).trans hn
  let d := l-2*r
  let S := slice k l r (win m a (pool n y))
  let D := S.image (X d)
  have hpos (x : ℕ) (hx : x ∈ S) : 0 < x := by
    have h := mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    exact lt_of_lt_of_le (by positivity) h.1
  have hs : S ⊆ D.biUnion fun w => fibre (k-r) d w := by
    intro x hx
    exact mem_biUnion.mpr ⟨X d x,mem_image_of_mem _ hx,
      in_fibre.mpr ⟨hpos _ hx,rfl,(mem_filter.mp hx).2.1⟩⟩
  have ht : S.card ≤ ∑ w ∈ D, F (k-r) d w := (card_le_card hs).trans card_biUnion_le
  let C := 2*(3*((k:ℝ)/l))^r*(l.choose k:ℝ)
  calc
    _ ≤ (q k:ℝ)*((∑ w ∈ D, F (k-r) d w:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)
    _ ≤ ∑ _w ∈ D, C := by
      rw [Nat.cast_sum,mul_sum]
      refine sum_le_sum fun w hw => ?_
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      have hw' : W d x = k-r := (mem_filter.mp hx).2.1
      exact shorter_fibre hk hl hc hn (xpos d (hpos _ hx)) le_rfl hr (by omega)
        (fun h => oddUnit (show 0 < W d x by omega))
    _ ≤ 3*4^r * C := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast images (k:=k) hb hr' a y)
        (by unfold C; positivity)
    _ = _ := by
      unfold C
      rw [show 12*((k:ℝ)/l) = 4*(3*((k:ℝ)/l)) by ring,mul_pow 4]
      ring
end IWIN
