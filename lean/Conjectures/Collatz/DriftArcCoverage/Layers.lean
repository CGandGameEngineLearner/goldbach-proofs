import Conjectures.Collatz.DriftArcCoverage.Endpoints
import Conjectures.Collatz.DriftArcCoverage.Geometric

noncomputable section
open Finset CollatzDriftPairs DWB MeasureTheory
namespace DAC

variable {S : Finset ℕ}

theorem read_card (O : Finset ℕ) (a : ℝ) :
    read O a =
      ((O.filter (fun x => Int.fract (a - phase (3*x)) < slope x)).card : ℝ) := by
  unfold read light arc
  rw [Finset.sum_boole]

def layer (S : Finset ℕ) (j : ℕ) (a : ℝ) : ℝ := read (shell S j) a

theorem layer_le (S : Finset ℕ) (j : ℕ) (a : ℝ) : layer S j a ≤ 1 := by
  rw [layer,read_card, Nat.cast_le_one]
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,px⟩ := mem_filter.mp hx
  obtain ⟨hy,py⟩ := mem_filter.mp hy
  exact same_layer (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2 px py

theorem boundary_zero (hs : Good S) : boundary S (fun _ => 1) = 0 := by
  apply sum_eq_zero
  intro y hy
  have yy : y ∈ S.image T := hs.2.symm ▸ hy
  obtain ⟨x,hx,hxy⟩ := mem_image.mp yy
  have h1 : (1:ℝ) ≤ ∑ _ ∈ S.filter (fun x => T x = y), (1:ℝ) :=
    single_le_sum (f:=fun _ => (1:ℝ)) (fun _ _ => zero_le_one) (mem_filter.mpr ⟨hx,hxy⟩)
  exact max_eq_left (sub_nonpos.mpr h1)

theorem shell_size (hs : Good S) (j : ℕ) : ((shell S j).card:ℝ) ≤ 6 * (r^j)^38 := by
  have he := shell_bound (f:=fun _ => 1) (fun x hx => ⟨hs.1 x hx,zero_le_one,le_rfl⟩) j
  rw [boundary_zero hs, mul_zero,zero_add] at he
  simpa using he.trans (exception_bound j)

def stopLevel (S : Finset ℕ) : ℕ := S.sup (Nat.log 2) + 1

theorem decompose (hs : Good S) {n : ℕ} (hn : stopLevel S ≤ n) (a : ℝ) :
    read (odds S) a = ∑ j ∈ range n, layer S j a := by
  unfold layer read odds shell
  simp_rw [sum_filter]
  rw [sum_comm (s:=range n) (t:=S)]
  refine sum_congr rfl fun x hx => ?_
  have hl : Nat.log 2 x ∈ range n := mem_range.mpr <|
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f:=Nat.log 2) hx)) hn
  have hg (j : ℕ) : 2^j ≤ x ∧ x < 2^(j+1) ↔ Nat.log 2 x = j :=
    (Nat.log_eq_iff (Or.inr ⟨by decide,(hs.1 x hx).ne'⟩)).symm
  simp_rw [hg]
  by_cases he : x % 2 = 1
  · simp [he,hl]
  · simp [he]

def changeAt (S : Finset ℕ) (b : ℝ) (j : ℕ) (a : ℝ) :=
    |layer S j (a+b) - layer S j a|

theorem change_bounds (S : Finset ℕ) (b : ℝ) (j : ℕ) (a : ℝ) :
    0 ≤ changeAt S b j a ∧ changeAt S b j a ≤ 1 := by
  refine ⟨abs_nonneg _, abs_le.mpr ?_⟩
  have ha : 0 ≤ layer S j a := read_nonneg _ _
  have hb : 0 ≤ layer S j (a+b) := read_nonneg _ _
  constructor <;> linarith [layer_le S j (a+b), layer_le S j a]

def below (S : Finset ℕ) (b : ℝ) (m j : ℕ) (a : ℝ) := changeAt S b (m-1-j) a
def above (S : Finset ℕ) (b : ℝ) (m j : ℕ) (a : ℝ) := changeAt S b (m+j) a

theorem diff_bound (hs : Good S) (b a : ℝ) (m : ℕ) :
    Real.exp (|read (odds S) (a+b) - read (odds S) a| / 100) - 1 ≤
      charge m (below S b m) a + charge (stopLevel S) (above S b m) a := by
  let n := stopLevel S
  let U := ∑ j ∈ range m, below S b m j a
  let V := ∑ j ∈ range n, above S b m j a
  have hdiff : |read (odds S) (a+b) - read (odds S) a| ≤ U + V := by
    have hn : stopLevel S ≤ m+n := Nat.le_add_left _ _
    rw [decompose hs hn, decompose hs hn, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    change ∑ j ∈ range (m+n), changeAt S b j a ≤ U + V
    rw [sum_range_add]
    unfold U V below above
    rw [sum_range_reflect (fun j => changeAt S b j a) m]
  have hl : Real.exp (U / 50) - 1 ≤ charge m (below S b m) a :=
    exp_sum (fun j => below S b m j a) m (fun _ _ => change_bounds _ _ _ _)
  have hu : Real.exp (V / 50) - 1 ≤ charge n (above S b m) a :=
    exp_sum (fun j => above S b m j a) n (fun _ _ => change_bounds _ _ _ _)
  have hl0 : 0 ≤ charge m (below S b m) a :=
    sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg q_pos.le _) (abs_nonneg _))
  have hu0 : 0 ≤ charge n (above S b m) a :=
    sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg q_pos.le _) (abs_nonneg _))
  rcases le_total U V with h|h
  · refine le_trans ?_ (hu.trans (le_add_of_nonneg_left hl0))
    apply sub_le_sub_right
    exact Real.exp_le_exp.mpr (by linarith only [h,hdiff])
  · refine le_trans ?_ (hl.trans (le_add_of_nonneg_right hu0))
    apply sub_le_sub_right
    exact Real.exp_le_exp.mpr (by linarith only [h,hdiff])

end DAC
end
