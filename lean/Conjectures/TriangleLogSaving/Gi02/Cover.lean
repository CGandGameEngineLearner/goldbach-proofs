import Conjectures.TriangleLogSaving.Gi02.Base
import Conjectures.TriangleLogSaving.Gh08.Mert

-- Our verified GH08 Mertens estimate (OpenAI JointDickman) and two-prime argument from GH08 Pack.
open Finset Filter Real DR
open scoped Topology Classical
noncomputable section
namespace PhaseWin

private def bandC (x : ℕ) := AreaH.layer x (1/5) (3/5)

private theorem inBand {x p : ℕ} (hx : 2 ≤ x) (hp : p.Prime)
    (h4 : x < p^4) (h2 : p^2 ≤ x) : p ∈ bandC x := by
  have hp2 := hp.two_le
  have hl : 0 < log x := log_pos (by exact_mod_cast show 1 < x by omega)
  have h₁ := Real.log_lt_log (show (0:ℝ) < x by positivity)
    (show (x:ℝ) < (p:ℝ)^4 by exact_mod_cast h4)
  have h₂ := Real.log_le_log (show (0:ℝ) < (p:ℝ)^2 by positivity)
    (show (p:ℝ)^2 ≤ x by exact_mod_cast h2)
  rw [log_pow] at h₁ h₂
  norm_num at h₁ h₂
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp2, by nlinarith⟩, hp⟩,
    (lt_div_iff₀ hl).mpr (by linarith), (div_le_iff₀ hl).mpr (by linarith)⟩

private def qsC (x p r : ℕ) :=
  ((Ioc 0 ⌊(x:ℝ) / p / r⌋₊).filter Nat.Prime).filter fun q => x < q^4

private theorem qsBound (x p r : ℕ) (hx : 2 ≤ x) :
    ((qsC x p r).card:ℝ)*log x ≤
      4*log 4*x*(1/(p:ℝ))*(1/(r:ℝ)) := by
  calc
    _ = ∑ _q ∈ qsC x p r, log x := by simp
    _ ≤ ∑ q ∈ qsC x p r, 4 * log q := by
      refine sum_le_sum fun q hq => ?_
      have h := Real.log_lt_log (show (0:ℝ) < x by positivity)
        (show (x:ℝ) < (q:ℝ)^4 by exact_mod_cast (mem_filter.mp hq).2)
      rw [log_pow] at h
      norm_num at h
      exact h.le
    _ ≤ 4*Chebyshev.theta ((x:ℝ)/p/r) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q hq _ =>
        log_nonneg (by exact_mod_cast (mem_filter.mp hq).2.one_le)
    _ ≤ 4*(log 4*((x:ℝ)/p/r)) :=
      mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity)) (by norm_num)
    _ = _ := by ring

private theorem twoCover {n p u : ℕ} (h : n < p^3) (hl : p*u < n) (hp : 0 < p)
    (hu : 2 ≤ u) (hm : n < u.minFac^4) (hn : ¬u.Prime) :
    ∃ v : ℕ, u.minFac ≤ v ∧ v.Prime ∧ u.minFac*v = u := by
  let r := u.minFac
  let v := u / r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hv : r ≤ v := Nat.minFac_le_div (by omega) hn
  have eq : r*v = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  refine ⟨v,hv,?_,eq⟩
  have hv2 := hr.two_le.trans hv
  have hr2 := hr.two_le
  by_contra hc
  have hrv : r ≤ v.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (n := v) (by omega)).two_le
    (dvd_trans (Nat.minFac_dvd v) (show v ∣ u by rw [← eq]; exact dvd_mul_left v r))
  have hsq := (Nat.pow_le_pow_left hrv 2).trans (Nat.minFac_sq_le_self (by omega) hc)
  have hu3 : r^3 ≤ u := by rw [← eq, pow_succ', Nat.mul_le_mul_left_iff hr.pos]; exact hsq
  change n < r^4 at hm
  rcases le_total r p with hle | hle
  · exact hm.not_ge (calc
      r^4 = r*r^3 := pow_succ' _ _
      _ ≤ p*u := Nat.mul_le_mul hle hu3
      _ ≤ n := hl.le)
  · have h3 := (Nat.pow_le_pow_left hle 3).trans hu3
    have hu' : u ≤ p*u := Nat.le_mul_of_pos_left _ hp
    omega

private def rowsC (x : ℕ) :=
  (bandC x).biUnion fun p => (insert 1 (bandC x)).biUnion fun r =>
    (qsC x p r).image fun q => (p,r*q)

private theorem rowC {x n : ℕ} (hx : 2 ≤ x) (hn : n ∈ Ico x (2*x)) :
    goodRows n ⊆ rowsC x := by
  rintro ⟨p,u⟩ ht
  simp only [goodRows, mem_filter, mem_product, mem_Icc] at ht
  obtain ⟨⟨_,hu,_⟩,hp,h3,hpu,_,hl,hm⟩ := ht
  obtain ⟨hxn,hnx⟩ := mem_Ico.mp hn
  have hpx : p*u < x := by omega
  have hu' := Nat.le_mul_of_pos_left u hp.pos
  have h4 := Nat.pow_le_pow_right hp.pos (by decide : 3 ≤ 4)
  have hpB := inBand hx hp (by omega) ((pow_two p).le.trans
    ((Nat.mul_le_mul_left p hpu).trans hpx.le))
  obtain ⟨r,q,hr,hq,hqr,eq⟩ : ∃ r q : ℕ, r ∈ insert 1 (bandC x) ∧ q.Prime ∧
      x < q^4 ∧ r*q = u := by
    by_cases h : u.Prime
    · rw [h.minFac_eq] at hm
      exact ⟨1,u,mem_insert_self ..,h,by omega,one_mul _⟩
    obtain ⟨q,hq,hpr,e⟩ := twoCover h3 (by omega) hp.pos hu hm h
    have hr := Nat.minFac_prime (n := u) (by omega)
    have hs : u.minFac^2 ≤ u := by rw [pow_two]; exact (Nat.mul_le_mul_left _ hq).trans e.le
    exact ⟨u.minFac,q,mem_insert_of_mem (inBand hx hr (by omega) (by omega)),hpr,
      (hxn.trans_lt hm).trans_le (Nat.pow_le_pow_left hq 4),e⟩
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at eq; omega)
  have hq0 := hq.pos
  have hp0 := hp.pos
  refine mem_biUnion.mpr ⟨p,hpB,mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨q,?_,by rw [eq]⟩⟩⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq0,Nat.le_floor ?_⟩,hq⟩,hqr⟩
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  exact_mod_cast show q*r*p ≤ x by rw [mul_comm q,eq,mul_comm]; exact hpx.le

theorem cover : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ∃ U : Finset (ℕ × ℕ), (U.card:ℝ)*log x ≤ C*x ∧
      ∀ n ∈ Ico x (2*x), goodRows n ⊆ U := by
  let B := 1 + |∫ t in (1:ℝ)/5..3/5, (1:ℝ)/t|
  have hB : 0 < B := by unfold B; positivity
  have h4 : 0 < log 4 := log_pos (by norm_num)
  refine ⟨4*log 4*B*(1+B),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2, AreaH.mert 1 one_pos] with x hx hm
  have hb : (∑ p ∈ bandC x, 1/(p:ℝ)) ≤ B := by
    have h := (abs_le.mp (hm (1/5) (3/5) le_rfl (by norm_num) le_rfl)).2
    unfold B bandC
    linarith [le_abs_self (∫ t in (1:ℝ)/5..3/5, (1:ℝ)/t)]
  have hr : (∑ r ∈ insert 1 (bandC x), 1/(r:ℝ)) ≤ 1+B := by
    rw [sum_insert (by simp [bandC,AreaH.layer,AreaH.pool])]
    simpa using add_le_add_right hb 1
  refine ⟨rowsC x,?_,fun n hn => rowC hx hn⟩
  have hl : 0 ≤ log x := log_nonneg (by exact_mod_cast show 1 ≤ x by omega)
  calc
    _ ≤ (∑ p ∈ bandC x, ∑ r ∈ insert 1 (bandC x), ((qsC x p r).card:ℝ))*log x := by
      apply mul_le_mul_of_nonneg_right _ hl
      norm_cast
      exact card_biUnion_le.trans (sum_le_sum fun p _ =>
        card_biUnion_le.trans (sum_le_sum fun r _ => card_image_le))
    _ ≤ ∑ p ∈ bandC x, ∑ r ∈ insert 1 (bandC x),
        4*log 4*x*(1/(p:ℝ))*(1/(r:ℝ)) := by
      simp only [sum_mul]
      exact sum_le_sum fun p _ => sum_le_sum fun r _ => qsBound x p r hx
    _ = 4*log 4*x*(∑ p ∈ bandC x, 1/(p:ℝ))*(∑ r ∈ insert 1 (bandC x), 1/(r:ℝ)) := by
      simp only [mul_sum, sum_mul]
      exact sum_comm
    _ ≤ 4*log 4*x*B*(1+B) := by gcongr
    _ = _ := by ring

end PhaseWin
