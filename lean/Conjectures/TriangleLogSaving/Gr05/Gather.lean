import Conjectures.TriangleLogSaving.Gr05.Filtered

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Crown

open scoped Topology


def delta (N z : ℕ) := cash N * rough N z - pw z
def deltaM (N m t : ℕ) : ℝ :=
  (if ok N m t then cash N * den (ban N m) / m else (0:ℝ)) -
  (if t.Coprime m then 1/(m.totient:ℝ) else 0)

private lemma decomp (l h m b N : ℕ) (α : ℝ) :
    (∑ z ∈ box l h m b, (delta N z:ℂ)*wave α z) =
      (cash N:ℂ)*(∑ z ∈ (box l h m b).filter (clean N), wave α z) -
      ∑ z ∈ box l h m b, (pw z:ℂ)*wave α z := by
  rw [sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : clean N z <;> simp [delta,rough,h,sub_mul]

private lemma approx_delta (N m b : ℕ) (Z S T : ℂ) (A B : ℝ) (hc : 0 ≤ cash N)
    (hs : ‖S - (if ok N m b then Z/m*(den (ban N m):ℂ) else 0)‖ ≤ A)
    (ht : ‖T - (if b.Coprime m then Z/(m.totient:ℂ) else 0)‖ ≤ B) :
    ‖(cash N:ℂ)*S - T‖ ≤ ‖Z‖ * |deltaM N m b| + (cash N * A + B) := by
  let X := if ok N m b then Z/m*(den (ban N m):ℂ) else 0
  let Y := if b.Coprime m then Z/(m.totient:ℂ) else 0
  have e : (cash N:ℂ)*S - T = Z * (deltaM N m b:ℂ) + ((cash N:ℂ)*(S-X)-(T-Y)) := by
    dsimp only [X,Y,deltaM]
    split_ifs <;> push_cast <;> ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans (add_le_add ?_ ht)))
  · simp
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hs hc

private lemma budget_delta {N k : ℕ} (g : Bank N k) (m : ℕ) (hm : 0 < m) (D : ℝ) (hd : 0 ≤ D) :
    cash N * ((N:ℝ)/((m:ℝ)*(level N)^250) + rack N*D) + D ≤
      (N:ℝ)/((m:ℝ)*(level N)^200) + (rack N)^3*D := by
  have hl := g.lp
  have hr := g.rp
  have h1 := g.l.trans g.r
  have h2 : (2:ℝ) ≤ rack N := le_trans (by norm_num) (g.lg.trans g.r)
  rw [mul_add, add_assoc]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right g.price.2 (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = (N:ℝ)*((m:ℝ)*(level N)^201) := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g.l (by decide)) (by positivity)) (by positivity)
  · rw [← mul_assoc, ← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ hd
    have h := mul_le_mul_of_nonneg_right (g.price.2.trans g.r) hr.le
    rw [pow_succ, sq]
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ rack N*rack N by positivity)]

theorem gather {N k : ℕ} (g : Bank N k) {l h m b : ℕ} (hh : h ≤ 15*N)
    (hm : 0 < m) (hm' : (m:ℝ) ≤ (rack N)^501)
    (α : ℝ) (Z : ℂ) (D : ℝ) (hz : ‖Z‖ ≤ 20*N) (hD : 0 ≤ D)
    (est : ∀ t a : ℕ, 0 < t → (t:ℝ) ≤ rack N →
       ‖(∑ z ∈ box l h (m*t) a, wave α z) - Z/((m*t:ℕ):ℂ)‖ ≤ D)
    (est' : ‖(∑ z ∈ box l h m b, (pw z : ℂ)*wave α z) -
      (if b.Coprime m then Z/(m.totient:ℂ) else 0)‖ ≤ D) :
    ‖∑ z ∈ box l h m b, (delta N z:ℂ)*wave α z‖ ≤
      20*N*|deltaM N m b| + ((N:ℝ)/((m:ℝ)*(level N)^200) + (rack N)^3*D) := by
  rw [decomp]
  exact (approx_delta N m b Z _ _ _ _ g.price.1.le
    (sieveBox g hh hm hm' α Z D hz hD est) est').trans
    (add_le_add (mul_le_mul_of_nonneg_right hz (abs_nonneg _)) (budget_delta g m hm D hD))
end Crown
