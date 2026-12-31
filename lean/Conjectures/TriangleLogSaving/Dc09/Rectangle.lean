import Conjectures.TriangleLogSaving.Dc09.Zone
import Conjectures.TriangleLogSaving.Dc09.Logs
import Conjectures.TriangleLogSaving.Dc09.Mesh

noncomputable section
namespace Dike
open Finset Real Filter Wdg Lanes
open scoped Classical Topology
variable {K Z N D : ℕ} {X V d δ u : ℝ}

private theorem perEdge (g : Region K Z N D X V d δ u) {i : ℕ} (hi : i ≤ 2*K) {s t h : ℝ}
    (hs : -u ≤ s) (hs' : s+h ≤ H+u) (ht : -u ≤ t) (ht' : t+h ≤ H+u)
    (hR : ((1+spanH h)*lo V d i s h)*((1+spanH h)*lo V d (i+1) t h) ≤ 2*(Z:ℝ)/3)
    {e : ℕ × ℕ} (he : e ∈ arc Z N (spanH h) (lo V d i s h) (spanH h) (lo V d (i+1) t h)) :
    (1-u)*(r K i * wt i * (log Z)^3) ≤ prodL N e ∧
      prodL N e ≤ (1+u)*(r K i * wt i * (log Z)^3) := by
  obtain ⟨p,q⟩ := e
  obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp he).1
  obtain ⟨pp,pa,pb⟩ := bnd g.toSite _ _ _ hp
  obtain ⟨qp,qa,qb⟩ := bnd g.toSite _ _ _ hq
  apply weight g hi pp.pos qp.pos
  · rw [abs_le]
    unfold H at hs'
    constructor <;> linarith [g.us,log_two_lt_d9]
  · rw [abs_le]
    unfold H at ht'
    constructor <;> linarith [g.us,log_two_lt_d9]
  · have hp' := (mem_filter.mp hp).2.2.2
    have hq' := (mem_filter.mp hq).2.2.2
    have h := (mul_le_mul hp'.le hq'.le (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hp'.le)).trans hR
    have hz : (Z:ℝ) ≤ N := by exact_mod_cast g.nz
    have hpq : p*q ≤ N := by exact_mod_cast (show (p:ℝ)*q ≤ N by linarith)
    rw [Nat.cast_sub hpq,Nat.cast_mul]
    linarith

private theorem rectNum {L a b h y c : ℝ} (hu : 0 < u) (hs : u ≤ 1/100000)
    (hl : 100 ≤ L) (hr : 1000000 ≤ u*L) (ha : 0 < a) (hb : 0 < b)
    (hh : h ≤ u) (hh' : 1 ≤ h*L^3) (hx : 0 < X) (_hy : 0 ≤ y)
    (hy' : y ≤ (1+10*u)*b*X)
    (hc : c*((1-u)*(a*b*L^3)) ≤ y*(spanH h*spanH h)*(1+1/L^3)) :
    c ≤ X/L^3*(1+30*u)*h^2/a := by
  have lp : 0 < L := by linarith
  have hp : 0 < h := pos_of_mul_pos_left (by linarith : 0 < h*L^3) (by positivity)
  have hsp : 0 ≤ spanH h := by unfold spanH; linarith [add_one_le_exp h]
  have hsu : spanH h ≤ (1+u)*h := by
    have ht := abs_le.mp (abs_exp_sub_one_sub_id_le (x := h) (by rw [abs_of_pos hp]; linarith))
    unfold spanH
    nlinarith [ht.2]
  have he : 1/L^3 ≤ u := by
    rw [div_le_iff₀ (by positivity)]
    exact le_trans (by linarith : 1 ≤ u*L) (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by linarith) (by decide)) hu.le)
  have h2 : u^2 ≤ u/100 := by nlinarith
  have h3 : u^3 ≤ u^2 := by nlinarith [mul_le_mul_of_nonneg_left h2 hu.le]
  have h4 : u^4 ≤ u^3 := by nlinarith [mul_le_mul_of_nonneg_left h3 hu.le]
  have key : (1+10*u)*(1+u)^3 ≤ (1+30*u)*(1-u) := by linarith
  have hm : 0 < 1-u := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < (1-u)*(a*b*L^3) by positivity)
  calc
    _ ≤ _ := hc
    _ ≤ (1+10*u)*b*X*(((1+u)*h)*((1+u)*h))*(1+u) := by gcongr
    _ = (1+10*u)*(1+u)^3*(b*X*h^2) := by ring
    _ ≤ (1+30*u)*(1-u)*(b*X*h^2) := by gcongr
    _ = _ := by field_simp

private theorem downNum {L a b h y c z w : ℝ} (hu : 0 < u) (hs : u ≤ 1/100000)
    (hl : 100 ≤ L) (ha : 0 < a) (hb : 0 < b) (hh : 1 ≤ h*L^3)
    (hx : 0 < X) (hz : z ∈ Set.Icc (1:ℝ) 5) (hc : 0 ≤ c)
    (hy : (1-10*u)*b*X*(z*a) ≤ y)
    (hw : y*(spanH h*spanH h)*w ≤ c*((1+u)*(a*b*L^3))) :
    X/L^3*(1-30*u)*h^2*z*w ≤ c := by
  have lp : 0 < L := by linarith
  have hp : 0 < h := pos_of_mul_pos_left (by linarith : 0 < h*L^3) (by positivity)
  have hsp : h ≤ spanH h := by unfold spanH; linarith [add_one_le_exp h]
  have hm : 0 < 1-30*u := by linarith
  have hq : 0 < 1-10*u := by linarith
  have zp : 0 < z := zero_lt_one.trans_le hz.1
  by_cases wp : 0 ≤ w
  · have key : (1-30*u)*(1+u) ≤ 1-10*u := by nlinarith
    apply le_of_mul_le_mul_right _ (show 0 < (1+u)*(a*b*L^3) by positivity)
    calc
      _ = (1-30*u)*(1+u)*(b*X*(z*a)*(h*h)*w) := by field_simp
      _ ≤ (1-10*u)*(b*X*(z*a)*(h*h)*w) := by gcongr
      _ = (1-10*u)*b*X*(z*a)*(h*h)*w := by ring
      _ ≤ y*(spanH h*spanH h)*w := by
        have : 0 ≤ y := (by positivity : 0 ≤ (1-10*u)*b*X*(z*a)).trans hy
        have hspan : 0 ≤ spanH h := hp.le.trans hsp
        gcongr
      _ ≤ _ := hw
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge wp)).trans hc

theorem rectUp (g : Region K Z N D X V d δ u) {i : ℕ} (hi : i ≤ 2*K) {s t h : ℝ}
    (hs : -u ≤ s) (hs' : s+h ≤ H+u) (ht : -u ≤ t) (ht' : t+h ≤ H+u)
    (ha : 1 ≤ h*(log Z)^3) (hh : h ≤ u)
    (hL : (Z:ℝ)/8 ≤ lo V d i s h * lo V d (i+1) t h)
    (hR : ((1+spanH h)*lo V d i s h)*((1+spanH h)*lo V d (i+1) t h) ≤ 2*(Z:ℝ)/3)
    (hU : lo V d i s h * lo V d (i+1) t h ≤ (1+10*u)*wt i*X) :
    ((arc Z N (spanH h) (lo V d i s h) (spanH h) (lo V d (i+1) t h)).card:ℝ) ≤
      normC K N X * (1+30*u) * h^2 / r K i := by
  have hsg : 0 < sg N := by linarith [g.one]
  have hX : 0 < X := by rw [← g.prod]; exact mul_pos g.vp (by linarith [g.gap,g.vp])
  have hr : 0 < r K i := by linarith [(ar (le_trans (by decide) g.k) hi).2.2.1]
  have hw : 0 < wt i := by unfold wt; split <;> norm_num
  have hu := rectOK g (by omega : i ≤ 2*K+1) hs hs' ha hh
  have hv := rectOK g (by omega : i+1 ≤ 2*K+1) ht ht' ha hh
  unfold normC lengthL
  rw [← g.base]
  have room : 1000000 ≤ u*log Z := by linarith [g.roomK,mul_le_mul_of_nonneg_left g.l g.up.le]
  refine rectNum g.up g.us g.large room hr hw hh ha (mul_pos hsg hX)
    (mul_nonneg hsg.le ((by positivity : 0 ≤ (Z:ℝ)/8).trans hL)) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left hU hsg.le]
  · apply le_trans _ (gross g.toSite hu hv hL hR)
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun e he => (perEdge g hi hs hs' ht ht' hR he).1

theorem rectDown (g : Region K Z N D X V d δ u) {i : ℕ} (hi : i ≤ 2*K) {s t h : ℝ}
    (hs : -u ≤ s) (hs' : s+h ≤ H+u) (ht : -u ≤ t) (ht' : t+h ≤ H+u)
    (ha : 1 ≤ h*(log Z)^3) (hh : h ≤ u)
    (hL : (Z:ℝ)/8 ≤ lo V d i s h * lo V d (i+1) t h)
    (hR : ((1+spanH h)*lo V d i s h)*((1+spanH h)*lo V d (i+1) t h) ≤ 2*(Z:ℝ)/3)
    {z : ℝ} (hz : 1 ≤ z) (hz' : z ≤ 5)
    (hD : (1-10*u)*wt i*X*(z*r K i) ≤ lo V d i s h * lo V d (i+1) t h)
    (S T : Set ℕ) :
    normC K N X * (1-30*u) * h^2 * z *
      (max (frac Z (spanH h) (lo V d i s h) S - frac Z (spanH h) (lo V d (i+1) t h) T) 0 - 1/(log Z)^3) ≤
      (fee Z N (spanH h) (lo V d i s h) (spanH h) (lo V d (i+1) t h) S T : ℝ) := by
  have hsg : 0 < sg N := by linarith [g.one]
  have hX : 0 < X := by rw [← g.prod]; exact mul_pos g.vp (by linarith [g.gap,g.vp])
  have hr : 0 < r K i := by linarith [(ar (le_trans (by decide) g.k) hi).2.2.1]
  have hw : 0 < wt i := by unfold wt; split <;> norm_num
  have hu := rectOK g (by omega : i ≤ 2*K+1) hs hs' ha hh
  have hv := rectOK g (by omega : i+1 ≤ 2*K+1) ht ht' ha hh
  unfold normC lengthL
  rw [← g.base]
  refine downNum (y := sg N * (lo V d i s h * lo V d (i+1) t h))
    g.up g.us g.large hr hw ha (mul_pos hsg hX) ⟨hz,hz'⟩ (Nat.cast_nonneg _) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left hD hsg.le]
  · apply le_trans (fees g.toSite hu hv hL hR S T)
    rw [fee, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun e he => (perEdge g hi hs hs' ht ht' hR (mem_filter.mp he).1).2

end Dike
