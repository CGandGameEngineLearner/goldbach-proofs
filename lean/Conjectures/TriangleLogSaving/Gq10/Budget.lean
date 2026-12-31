import Conjectures.TriangleLogSaving.Gq10.Margin

-- Adapted from our GQ05 with original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DenseQ

open scoped Topology

open Crown
open EngineD

private theorem costStep {u b h y x c v L r : ℝ} {m k p : ℕ}
    (hb : 0 < b) (_hh : 0 < h) (_hc : 0 ≤ c) (_hv : 0 ≤ v) (hl : 0 ≤ L) (hr : 1 ≤ r)
    (_hs : 0 ≤ x) (he : 0 ≤ y)
    (ht : b*c^m ≤ r^m) (hu : b ≤ L^k*r^k)
    (hw : h*x ≤ y*c^m)
    (d : L^(p+k)*y ≤ u+v) :
    h*b^2*(L^p*x) ≤ (u+v)*r^(m+k) := by
  calc
    _ = L^p * ((h*x)*b) * b := by ring
    _ ≤ L^p * ((y*c^m)*b) * b := by gcongr
    _ = L^p * (y*(b*c^m)) * b := by ring
    _ ≤ L^p * (y*r^m) * (L^k*r^k) := by gcongr
    _ = L^(p+k)*y*r^(m+k) := by rw [pow_add,pow_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right d (by positivity)

theorem budget (b h : ℝ) (hb : 0 < b) (hh : 0 < h) :
    ∃ a : ℝ, 0 < a ∧ ∀ d : ℝ, 0 < d → ∀ᶠ N : ℕ in atTop,
    ∀ (p k m : ℕ), p+k ≤ 130 → m ≤ 130 →
     (∀ r s : ℕ, r ≤ 130 → s ≤ 130 → b ≤ rate N ^ s * root N ^ s ∧
      b*cash N ^ r ≤ root N ^ r) →
    ∀ (x y g w w' : ℝ), 0 ≤ x → 0 ≤ y → 0 < g →
      d*g ≤ y*cash N^103 → h*x ≤ y*cash N^m →
      rate N^(p+k)*y ≤ w + g/level N^400 →
      w' ≤ 2^130 * (rate N^p*x + g/level N^400) →
      0 < w ∧ a*w' ≤ w*root N^(m+k) := by
  let q := h*b^2
  have qp : 0 < q := by unfold q; positivity
  refine ⟨(q/(2+q))/2^130,by positivity,?_⟩
  intro d hd
  have inf : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [inf.eventually_ge_atTop 1,inf.eventually_ge_atTop (2/(d*b^2))]
    with N hN hbig p k m hpk hm hc x y g w w' hx hy hg hbase hpeel hfull hdel
  have hp : 0 < level N := by linarith
  have hr : 1 ≤ root N := Real.one_le_sqrt.mpr hN
  have hroot : root N ^ 2 = level N := sq_sqrt hp.le
  have ca : 0 ≤ cash N := by
    apply prod_nonneg
    intro i hi
    have hv : 1 ≤ (i:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hi).one_le
    exact div_nonneg (by linarith) (by linarith)
  have rr : 0 ≤ rate N := div_nonneg ca (by positivity)
  have e := costStep (p:=0) hb hd ca (show 0 ≤ g/level N^400 by positivity) rr hr hg.le hy
    (hc 103 (p+k) (by decide) hpk).2 (hc 103 (p+k) (by decide) hpk).1 hbase
    (by simpa using hfull)
  rw [pow_zero,one_mul] at e
  generalize heer : g/level N^400 = er at e hfull hdel
  have ev : 2*er*(root N)^(103+(p+k)) ≤ d*b^2*g := by
    have hs : 2 ≤ level N*(d*b^2) := (div_le_iff₀ (by positivity)).mp hbig
    calc
      _ ≤ 2*er*(root N)^(2*399) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) (by rw [← heer]; positivity)
      _ = 2/level N*g := by rw [pow_mul,hroot];rw [← heer];field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr (by linarith)) hg.le
  have ep : 0 < er := by rw [← heer]; positivity
  have ew : er ≤ w := by
    apply le_of_mul_le_mul_right _ (show 0 < root N ^ (103+(p+k)) by positivity)
    change d*b^2*g ≤ (w+er)*root N^(103+(p+k)) at e
    linarith only [e,ev]
  have v := costStep (p:=p) hb hh ca ep.le rr hr hx hy (hc m k hm (by omega)).2
    (hc m k hm (by omega)).1 hpeel hfull
  have hw := ep.trans_le ew
  refine ⟨hw,?_⟩
  have h1 : er ≤ w*root N^(m+k) := ew.trans (le_mul_of_one_le_right hw.le (one_le_pow₀ hr))
  have h2 : (w+er)*root N^(m+k) ≤ (w+w)*root N^(m+k) := mul_le_mul_of_nonneg_right (add_le_add le_rfl ew) (pow_nonneg (by linarith only [hr]) _)
  have h3 : q*(rate N^p*x+er) ≤ (2+q)*(w*root N^(m+k)) := by
    change q*(rate N^p*x) ≤ (w+er)*root N^(m+k) at v
    linarith only [v,h2,mul_le_mul_of_nonneg_left h1 qp.le]
  refine (mul_le_mul_of_nonneg_left hdel (by positivity :
    0 ≤ q/(2+q)/(2:ℝ)^130)).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (by norm_num), div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [h3])

end DenseQ
