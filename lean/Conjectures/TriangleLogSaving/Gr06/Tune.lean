import Conjectures.TriangleLogSaving.Gr06.BCut
import Conjectures.TriangleLogSaving.Gr05.Price

-- Adapted from our GQ05 Margin, GL06 Capitalize and GR05 Price based on kamyururi's Gu01 and Gf05.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PairV
open EngineV Crown

private theorem powerSide {d x y : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hx : 0 ≤ x) (h : d*x ≤ y) {r : ℕ} (hr : r ≤ 130) :
    d^130*x^r ≤ y^r := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd.le hd1 hr)
    (pow_nonneg hx _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h _

private theorem tuneErr {L R e g : ℝ} (hl : 1 ≤ L) (he : 0 < e) (hle : 1/e ≤ L)
    (hr : 1 ≤ R) (hs : R^2 = L) (hg : 0 < g) {i : ℕ} (hi : i ≤ 260) :
    g / L^400 * R^i ≤ e*g := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hh : R^i ≤ L^399 := by
    rw [← hs,← pow_mul]
    exact pow_le_pow_right₀ hr (by omega)
  calc
    _ ≤ g * L^399 := by gcongr
    _ ≤ g * L^399 * (L*e) := le_mul_of_one_le_right (by positivity) ((div_le_iff₀ he).mp hle)
    _ = _ := by rw [show (400:ℕ) = 399+1 from rfl,pow_succ]; ring

theorem tune (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (r p : ℕ), r ≤ 130 → p ≤ 130 →
      ∀ (m v w g : ℝ), 0 < g → 0 ≤ m → 0 ≤ v → 0 ≤ w →
      |rate N^p*m-v| ≤ g / level N^400 →
      v ≤ w → w ≤ 2^130*v →
      m*cash N^r ≤ C*g →
      a*(w*root N^(r+p)) ≤ g ∧ (c*g ≤ m*cash N^r → a*g ≤ w*root N^(r+p)) := by
  obtain ⟨b,hb,h⟩ := price
  let d := min (b/2) 1
  obtain ⟨k,hk0⟩ : ∃ k : ℝ, k = d^130 := ⟨_,rfl⟩
  let e := k*k*c/2
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdb : d ≤ b := (min_le_left _ _).trans (half_le_self hb.le)
  have hk : 0 < k := by rw [hk0]; positivity
  have he : 0 < e := by unfold e; positivity
  obtain ⟨B,hB0⟩ : ∃ B : ℝ, B = (2:ℝ)^130*(C+k*k*e) := ⟨_,rfl⟩
  have hB : 0 < B := by rw [hB0]; positivity
  refine ⟨min 1 (min e (k*k/B)),by positivity,min_le_left _ _,?_⟩
  have ht : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,ht.eventually_ge_atTop 1,ht.eventually_ge_atTop (1/e)] with N h hl hle
  intro r p hrr hpp m v w g hg hm _hv hw herr hvw hwv hmc
  have hr : 1 ≤ root N := by simpa [root] using sqrt_le_sqrt hl
  have hp : 0 < level N := zero_lt_one.trans_le hl
  have hrp : 0 < root N := zero_lt_one.trans_le hr
  have hs : root N ^ 2 = level N := sq_sqrt hp.le
  have hx := (mul_pos hb hrp).trans_le h.1
  have hcash := (le_div_iff₀ hb).mp h.2.1
  have h₁ : d * root N ≤ cash N := (mul_le_mul_of_nonneg_right hdb hrp.le).trans h.1
  have h₂ : d * cash N ≤ root N := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hdb hx.le).trans hcash
  have h₃ : d * 1 ≤ rate N * root N := by
    rw [mul_one]
    refine (min_le_left _ _).trans ?_
    rw [rate,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),← hs]
    linarith only [mul_le_mul_of_nonneg_right h.1 hrp.le]
  have h₄ : d * (rate N * root N) ≤ 1 := by
    rw [rate,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by positivity),← hs]
    linarith only [mul_le_mul_of_nonneg_right h₂ hrp.le,sq_nonneg (root N)]
  have hy : 0 < rate N * root N := (by positivity : 0 < d * 1).trans_le h₃
  have u := powerSide hd hd1 hrp.le h₁ hrr
  have l := powerSide hd hd1 hx.le h₂ hrr
  have l' := powerSide hd hd1 zero_le_one h₃ hpp
  have u' := powerSide hd hd1 hy.le h₄ hpp
  rw [one_pow,mul_one] at l'
  rw [one_pow] at u'
  let R := root N^(r+p)
  have hR : 0 ≤ R := by unfold R; positivity
  have eq : rate N^p*m*R = m*((rate N*root N)^p*root N^r) := by
    unfold R
    rw [pow_add,mul_pow]
    ring
  have up : k*k*(rate N^p*m*R) ≤ C*g := by
    rw [eq]
    refine le_trans ?_ hmc
    have hu := mul_le_mul_of_nonneg_left (mul_le_mul u' u (by positivity) zero_le_one) hm
    rw [hk0]
    linarith only [hu]
  have low : k*k*(m*cash N^r) ≤ rate N^p*m*R := by
    rw [eq]
    have hl' := mul_le_mul_of_nonneg_left (mul_le_mul l' l (by positivity) (by positivity)) hm
    rw [hk0]
    linarith only [hl']
  have he0 := tuneErr (i := r+p) (R := root N) (L := level N) (e := e) (g := g) hl he hle hr hs hg (Nat.add_le_add hrr hpp)
  have err : |rate N^p*m-v| * R ≤ e*g := le_trans (mul_le_mul_of_nonneg_right herr hR) he0
  rw [← abs_of_nonneg hR,← abs_mul,sub_mul,abs_le] at err
  constructor
  · have hu : k*k*(v*R) ≤ (C+k*k*e)*g := by
      linarith only [up,mul_le_mul_of_nonneg_left err.1 (by positivity : 0 ≤ k*k)]
    have hb' : k*k*(w*R) ≤ B*g := by
      rw [hB0]
      linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2:ℝ)^130),
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwv hR) (by positivity : 0 ≤ k*k)]
    refine (mul_le_mul_of_nonneg_right ((min_le_right (1:ℝ) (min e (k*k/B))).trans (min_le_right _ _))
      (mul_nonneg hw hR)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ hB,mul_comm g]
    exact hb'
  · intro hlow
    refine (mul_le_mul_of_nonneg_right ((min_le_right (1:ℝ) (min e (k*k/B))).trans (min_le_left _ _)) hg.le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hvw hR)
    have hh := (mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ k*k)).trans low
    unfold e at err ⊢
    linarith only [err.2,hh]

end PairV
