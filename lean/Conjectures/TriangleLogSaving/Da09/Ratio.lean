import Conjectures.TriangleLogSaving.Da09.Rad
import Conjectures.TriangleLogSaving.Da09.Rect

namespace Lad

private theorem ratioSep {h V r : ℝ} (hh : 0 < h) (hs : h ≤ 1/100000)
    (hv : 200 ≤ V) (hr : 1+160*h ≤ r) {a b : ℕ} {c e : ℝ}
    (hc : c = 1-150*h ∨ c = 1-130*h) (he : e = 1-150*h ∨ e = 1-130*h)
    (hab : a < b ∨ a = b ∧ c < e) :
    (1+h)*(c*V*r^a) ≤ e*V*r^b := by
  have hr' : 1 ≤ r := by linarith
  have hv' : 0 < V := by linarith
  have he' : 0 < e := by rcases he with h | h <;> linarith
  rcases hab with hab | ⟨rfl, hce⟩
  · have hx : (1+h)*c ≤ e*r := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hr he'.le)
      rcases hc with rfl | rfl <;> rcases he with rfl | rfl <;>
        nlinarith [mul_le_mul_of_nonneg_right hs hh.le]
    calc
      _ = (1+h)*c*(V*r^a) := by ring
      _ ≤ e*r*(V*r^a) := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = e*V*r^(a+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr' hab) (by positivity)
  · have hx : (1+h)*c ≤ e := by
      rcases hc with rfl | rfl <;> rcases he with rfl | rfl <;> nlinarith
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hv'.le) (by positivity)

private theorem ratioRange {K : ℕ} {h V d r : ℝ} (hh : 0 < h) (hs : h ≤ 1/100000)
    (hv : 200 ≤ V) (hd : d = 2^(K-1)*V) (ht : 1 ≤ h*V)
    (hr : 1+160*h ≤ r) (hr3 : r^K = (1+200*h)*2^(K-1))
    {a : ℕ} {c : ℝ} (ha : a ≤ K) (hc : c = 1-150*h ∨ c = 1-130*h) :
    (1-150*h)*V ≤ c*V*r^a ∧ (1+h)*(c*V*r^a) ≤ 2*d ∧
      (a = K → d+1 < c*V*r^a) ∧ (a ≠ K → (1+h)*(c*V*r^a) ≤ d) := by
  have hr' : 1 ≤ r := by linarith
  have hv' : 0 < V := by linarith
  have hc' : 0 < c := by rcases hc with h | h <;> linarith
  have hdv : V ≤ d := by
    rw [hd]
    exact le_mul_of_one_le_left hv'.le (one_le_pow₀ (by norm_num))
  have hd' : 0 < d := by linarith
  have he : c*V*r^K = c*(1+200*h)*d := by rw [hr3, hd]; ring
  have hb : (1+2*h)*d ≤ c*V*r^K ∧ c*V*r^K ≤ (1+70*h)*d := by
    rw [he]
    constructor <;> apply mul_le_mul_of_nonneg_right _ hd'.le <;>
      rcases hc with rfl | rfl <;> nlinarith [mul_le_mul_of_nonneg_right hs hh.le]
  have hu : (1+h)*(c*V*r^K) ≤ (1+160*h)*d := by
    refine (mul_le_mul_of_nonneg_left hb.2 (by positivity : 0 ≤ 1+h)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hd'.le
    nlinarith [mul_le_mul_of_nonneg_right hs hh.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ c*V) (one_le_pow₀ hr'))
    apply mul_le_mul_of_nonneg_right _ hv'.le
    rcases hc with rfl | rfl <;> linarith
  · refine le_trans ?_ (hu.trans (mul_le_mul_of_nonneg_right (by linarith) hd'.le))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr' ha) (by positivity)) (by positivity)
  · rintro rfl
    exact lt_of_lt_of_le (by nlinarith [mul_le_mul_of_nonneg_left hdv hh.le]) hb.1
  · intro hne
    apply le_of_mul_le_mul_right _ (by linarith : 0 < r)
    calc
      _ = (1+h)*(c*V*r^(a+1)) := by ring
      _ ≤ (1+h)*(c*V*r^K) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr' (by omega)) (by positivity)) (by positivity)
      _ ≤ (1+160*h)*d := hu
      _ ≤ d*r := by rw [mul_comm d]; exact mul_le_mul_of_nonneg_right hr hd'.le

theorem geom {Y N K D : ℕ} {h V d : ℝ} (hk : 1 ≤ K) (hy : 1024 ≤ Y)
    (hn : Y ≤ N) (hu : 4*N ≤ 5*Y) (he : Even N)
    (hh : 0 < h) (hs : h*K ≤ 1/100000) (hv : 200 ≤ V)
    (hd : d = 2^(K-1)*V) (hl : d ≤ D) (hr : (D:ℝ) ≤ d+1)
    (hv1 : V*d = (N:ℝ)/2) (hv2 : (Y:ℝ) ≤ (V/2)^4) (ht : 1 ≤ h*V)
    (hv3 : (N:ℝ) < ((1-150*h)*V)^3)
    (hD : 2^(K-1)*(N/2) ≤ D^2) (hD' : D^2 < 2^K*(N/2)) (h2 : 2*D < N/2) :
    ∃ P : ℕ → ℝ, Chain Y N K D h P := by
  obtain ⟨r, hr1, hr2, hr3⟩ := rad hk hh hs
  have htiny : h ≤ 1/100000 := by
    have : (1:ℝ) ≤ K := by exact_mod_cast hk
    nlinarith
  let a (i : ℕ) := if i % 2 = 0 then K-i/2 else i/2
  let c (i : ℕ) := if i % 2 = 0 then 1-130*h else 1-150*h
  let P (i : ℕ) := c i*V*r^(a i)
  have hc (i : ℕ) : c i = 1-150*h ∨ c i = 1-130*h := by unfold c; split <;> simp
  have ha (i : ℕ) (hi : i ≤ 2*K+1) : a i ≤ K := by unfold a; split <;> omega
  have ran (i : ℕ) (hi : i ≤ 2*K+1) := ratioRange hh htiny hv hd ht hr1 hr3 (ha i hi) (hc i)
  refine ⟨P, hk, hy, hn, hu, he, hh, by linarith, hD, hD', h2, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hlo, hup, _⟩ := ran i hi
    have hvp : 0 ≤ V := by linarith
    have hhalf : V/2 ≤ (1-150*h)*V := by
      nlinarith [mul_le_mul_of_nonneg_right htiny hvp]
    have hdy : 2*d ≤ Y := by
      have hd' : 0 < d := by rw [hd]; positivity
      have hu' : 4*(N:ℝ) ≤ 5*Y := by exact_mod_cast hu
      nlinarith
    exact ⟨by unfold P; linarith, hv2.trans (pow_le_pow_left₀ (by positivity)
      (hhalf.trans hlo) _), hup.trans hdy,
      hv3.trans_le (pow_le_pow_left₀ (by linarith) hlo _)⟩
  · intro i hi p hp
    obtain ⟨_, _, top, mid⟩ := ran i hi
    obtain ⟨_, _, lo, up⟩ := Finset.mem_filter.mp hp
    have hend : a i = K ↔ i = 0 ∨ i = 2*K+1 := by unfold a; split <;> omega
    rw [← hend]
    constructor
    · intro hdp
      by_contra hne
      have : (p:ℝ) < D := up.trans_le ((mid hne).trans hl)
      exact (not_lt_of_ge hdp.le) (by exact_mod_cast this)
    · intro ht'
      have : (D:ℝ) < p := (hr.trans_lt (top ht')).trans_le lo
      exact_mod_cast this
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨_, _, ilo, iup⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, jlo, jup⟩ := Finset.mem_filter.mp hq
    have ns (u v : ℕ) (hu' : (p:ℝ) < (1+h)*P u) (hv' : P v ≤ p) :
        ¬(a u < a v ∨ a u = a v ∧ c u < c v) := by
      intro hlt
      exact (not_lt_of_ge hv') (hu'.trans_le (ratioSep hh htiny hv hr1 (hc u) (hc v) hlt))
    have h1 := ns i j iup jlo
    have h2' := ns j i jup ilo
    have hae : a i = a j := by omega
    have hce : c i = c j := le_antisymm (le_of_not_gt fun h' => h2' (.inr ⟨hae.symm,h'⟩))
      (le_of_not_gt fun h' => h1 (.inr ⟨hae,h'⟩))
    unfold c at hce
    unfold a at hae
    split_ifs at hce hae <;> first | omega | linarith
  · intro i hi
    have hrn := rectNum hk hh hs hv hd hv1 hr1 hr2 hr3
    by_cases he' : i % 2 = 0
    · have ho : (i+1) % 2 ≠ 0 := by omega
      have hm := hrn (a (i+1)) (a i) (by unfold a; rw [ite_eq_right ho, ite_eq_left he']; omega)
      rw [mul_comm (P i), mul_comm ((1+h)*P i)]
      simpa only [P, c, ite_eq_right ho, ite_eq_left he'] using hm
    · have ho : (i+1) % 2 = 0 := by omega
      have hm := hrn (a i) (a (i+1)) (by unfold a; rw [ite_eq_right he', ite_eq_left ho]; omega)
      simpa only [P, c, ite_eq_right he', ite_eq_left ho] using hm

end Lad
