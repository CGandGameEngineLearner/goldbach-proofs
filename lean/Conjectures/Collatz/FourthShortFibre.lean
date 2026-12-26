import Conjectures.Collatz.FourthFibreDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


namespace FourthLift.Short
open Finset

private def phi9 : ℕ → ℕ
  | 1 => 1
  | 4 => 2
  | 5 => 2
  | 7 => 3
  | 8 => 1
  | _ => 0

def pot (z : ℕ) := phi9 (z % 9)

private def pair9 : ℕ → ℕ × ℕ
  | 1 => (2,4)
  | 2 => (1,3)
  | 4 => (2,6)
  | 5 => (3,5)
  | 7 => (4,6)
  | 8 => (1,5)
  | _ => (1,2)

def gap (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 6*(j/2) + if j % 2 = 0 then (pair9 (z % 9)).1 else (pair9 (z % 9)).2

noncomputable def err (z j : ℕ) : ℝ :=
  (gap z j : ℝ) + pot (D z (gap z j)) - pot z + 1 - 3*j

private theorem data9 : ∀ r : Fin 9, phi9 r ≤ 3 ∧ 0 < (pair9 r).1 ∧
    (pair9 r).1 < (pair9 r).2 ∧ (pair9 r).2 ≤ 6 := by decide

theorem pot_le (z : ℕ) : pot z ≤ 3 :=
  (data9 ⟨z % 9, Nat.mod_lt _ (by decide)⟩).1

private theorem classify : ∀ r : Fin 9, r.val % 3 ≠ 0 → ∀ d : Fin 6,
    (ok 1 r.val (d.val+1) ↔ d.val+1 = (pair9 r).1 ∨ d.val+1 = (pair9 r).2) := by
  decide

private theorem listed {z b : ℕ} (hz : z % 3 ≠ 0) (hb : 0 < b) :
    ok 1 z b ↔ (b-1) % 6+1 = (pair9 (z % 9)).1 ∨ (b-1) % 6+1 = (pair9 (z % 9)).2 := by
  let d := (b-1) % 6
  have hd : d < 6 := Nat.mod_lt _ (by decide)
  have h : Nat.ModEq 9 (2^6) 1 := by decide
  have e : b = d+1+6*((b-1)/6) := by unfold d; omega
  have g : Nat.ModEq 9 (2^b*z) (2^(d+1)*(z % 9)) := by
    refine Nat.ModEq.mul ?_ (Nat.mod_mod _ _).symm
    have hh := (h.pow ((b-1)/6)).mul_left (2^(d+1))
    rw [one_pow,mul_one,← pow_mul,← pow_add,← e] at hh
    exact hh
  have c := classify ⟨z % 9,Nat.mod_lt _ (by decide)⟩
    (show (z % 9) % 3 ≠ 0 by omega) ⟨d,hd⟩
  refine Iff.trans ?_ c
  change ok 1 z b ↔ ok 1 (z % 9) (d+1)
  have a : 2^b*z % 3 = 2^(d+1)*(z % 9) % 3 := g.of_dvd (by decide : 3 ∣ 9)
  have t : 2^b*z % 9 = 2^(d+1)*(z % 9) % 9 := g
  rw [ok,ok,a,t]
  simp [hb]

theorem law {z : ℕ} (hz : z % 3 ≠ 0) :
    StrictMono (gap z) ∧ ∀ j : ℕ, 0 < j → ok 1 z (gap z j) ∧ D z (gap z j) % 3 ≠ 0 := by
  have h : 0 < (pair9 (z % 9)).1 ∧ (pair9 (z % 9)).1 < (pair9 (z % 9)).2 ∧
      (pair9 (z % 9)).2 ≤ 6 := (data9 ⟨z % 9,Nat.mod_lt _ (by decide)⟩).2
  have hm : StrictMono (gap z) := by
    apply strictMono_nat_of_lt_succ
    intro j
    cases j with
    | zero => simp [gap,h.1]
    | succ j => rw [gap,gap]; split_ifs <;> omega
  refine ⟨hm,fun j hj => ?_⟩
  have a : ok 1 z (gap z j) := by
    rw [listed hz (show 0 < gap z j from hm hj)]
    cases j with
    | zero => omega
    | succ j => rw [gap]; split <;> omega
  refine ⟨a,?_⟩
  have e := a.2.1
  have t := a.2.2.resolve_left (by decide)
  unfold D
  omega

theorem exhaust {z b : ℕ} (hz : z % 3 ≠ 0) (hb : ok 1 z b) :
    ∃ j : ℕ, 0 < j ∧ gap z j = b := by
  have hp := hb.1
  rcases (listed hz hp).mp hb with h|h
  · refine ⟨2*((b-1)/6)+1,by omega,?_⟩
    rw [gap,ite_eq_left (by omega)]
    omega
  · refine ⟨2*((b-1)/6)+1+1,by omega,?_⟩
    rw [gap,ite_eq_right (by omega)]
    omega

private def cost (z j : ℕ) : ℤ :=
  (gap z j : ℤ) + pot (D z (gap z j)) - pot z + 1 - 3*j

private def acc (z : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => acc z j + cost z (j+1)

private theorem data27 : ∀ z : Fin 27, z.val % 3 ≠ 0 → ∀ j : Fin 6,
    (-2 ≤ cost z (j.val+1) ∧ cost z (j.val+1) ≤ 2) ∧
    (-2 ≤ acc z j ∧ acc z j ≤ 2) ∧
    acc z ((j.val+1) % 6) = acc z j + cost z (j.val+1) := by
  decide +kernel

private theorem costReduce {z : ℕ} (hz : z % 3 ≠ 0) (j : ℕ) :
    cost z (j+1) = cost (z % 27) (j % 6+1) := by
  have hz9 : z % 27 % 9 = z % 9 := Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27)
  let a := gap (z % 27) (j % 6+1)
  have eg : gap z (j+1) = a + 18*(j/6) := by
    unfold a
    rw [gap,gap,hz9, show j % 6 % 2 = j % 2 by omega]
    omega
  have h : Nat.ModEq 27 (2^18) 1 := by decide
  have em : Nat.ModEq 27 (2^(gap z (j+1))*z) (2^a*(z % 27)) := by
    refine Nat.ModEq.mul ?_ (Nat.mod_mod _ _).symm
    have hh := (h.pow (j/6)).mul_left (2^a)
    rw [one_pow,mul_one,← pow_mul,← pow_add,← eg] at hh
    exact hh
  have ep : pot (D z (gap z (j+1))) = pot (D (z % 27) a) := by
    have e : 2^(gap z (j+1))*z % 27 = 2^a*(z % 27) % 27 := em
    have hp : 0 < z := by omega
    have hq : 0 < z % 27 := by omega
    have hp1 : 0 < 2^(gap z (j+1))*z := by positivity
    have hp2 : 0 < 2^a*(z % 27) := by positivity
    unfold pot D
    exact congrArg phi9 (by omega)
  have eq : pot (z % 27) = pot z := by rw [pot,pot,hz9]
  unfold cost
  rw [ep,eq,eg]
  change (↑(a + 18*(j/6)) : ℤ) + ↑(pot (D (z % 27) a)) - ↑(pot z) + 1 - 3*↑(j+1) =
    ↑a + ↑(pot (D (z % 27) a)) - ↑(pot z) + 1 - 3*↑(j % 6+1)
  omega

private theorem errReduce {z : ℕ} (hz : z % 3 ≠ 0) (j : ℕ) :
    err z (j+1) = (cost (z % 27) (j % 6+1) : ℝ) := by
  rw [← costReduce hz, err, cost]
  push_cast
  rfl

private theorem boundsAt {z : ℕ} (hz : z % 3 ≠ 0) (j : ℕ) :
    (-2 ≤ cost (z % 27) (j % 6+1) ∧ cost (z % 27) (j % 6+1) ≤ 2) ∧
    (-2 ≤ acc (z % 27) (j % 6) ∧ acc (z % 27) (j % 6) ≤ 2) ∧
    acc (z % 27) ((j+1) % 6) = acc (z % 27) (j % 6) + cost (z % 27) (j % 6+1) := by
  rw [show (j+1) % 6 = (j % 6+1) % 6 by omega]
  exact data27 ⟨z % 27,Nat.mod_lt _ (by decide)⟩
    (show (z % 27) % 3 ≠ 0 by omega) ⟨j % 6,Nat.mod_lt _ (by decide)⟩

theorem small_err {z j : ℕ} (hz : z % 3 ≠ 0) (hj : 0 < j) : |err z j| ≤ 2 := by
  cases j with
  | zero => omega
  | succ j =>
    rw [errReduce hz,abs_le]
    exact_mod_cast (boundsAt hz j).1

private theorem partialSum {z : ℕ} (hz : z % 3 ≠ 0) (N : ℕ) :
    (∑ j ∈ Icc 1 N, err z j) = (acc (z % 27) (N % 6) : ℝ) := by
  induction N with
  | zero => simp [acc]
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih, errReduce hz, (boundsAt hz N).2.2, Int.cast_add]

theorem cum_err {z : ℕ} (hz : z % 3 ≠ 0) (N : ℕ) :
    |∑ j ∈ Icc 1 N, err z j| ≤ 2 := by
  rw [partialSum hz,abs_le]
  exact_mod_cast (boundsAt hz N).2.1

end FourthLift.Short


namespace FourthLift.Short
open Finset

theorem rotate (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Icc 1 n, f i) = (∑ i ∈ range n, f (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), sum_range_succ, ih]

theorem abel (e f : ℕ → ℝ) (he : ∀ m, (∑ i ∈ range m, e i) ≤ 2)
    (hf : ∀ i, 0 ≤ f i) (hd : Antitone f) (n : ℕ) :
    (∑ i ∈ range n, e i * f i) ≤ 2*f 0 := by
  suffices h : (∑ i ∈ range n, e i * f i) ≤ 2*f 0 + ((∑ i ∈ range n, e i)-2)*f n by
    exact h.trans (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (he n)) (hf n)))
  induction n with
  | zero => simp
  | succ n ih =>
    have hz := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he (n+1)))
      (sub_nonneg.mpr (hd (Nat.le_succ n)))
    rw [sum_range_succ] at hz
    rw [sum_range_succ,sum_range_succ]
    linarith

end FourthLift.Short


namespace FourthLift.Short
open Finset
noncomputable section

private def count (H k : ℕ) : ℝ := H.choose k
private def edge (H k : ℕ) : ℝ := count H k - count (H-1) k

private theorem edge_pos (H k : ℕ) : 0 ≤ edge H k := by
  unfold edge count
  exact sub_nonneg.mpr (by exact_mod_cast Nat.choose_le_choose k (Nat.sub_le H 1))

private theorem edge_step (H k : ℕ) : edge (H+1) (k+1) = count H k := by
  simp [edge,count,Nat.choose_succ_succ]

private theorem mirror (F : ℕ → ℝ) (H : ℕ) :
    (∑ j ∈ Icc 1 H, F (H-j)) = ∑ r ∈ range H, F r := by
  rw [rotate, ← sum_range_reflect F H]
  apply sum_congr rfl
  intro i _
  rw [Nat.sub_sub, add_comm i 1]

private theorem count_sum (H k : ℕ) :
    (∑ j ∈ Icc 1 H, count (H-j) k) = count H (k+1) := by
  rw [mirror (fun r => count r k)]
  induction H with
  | zero => simp [count]
  | succ H ih =>
    rw [sum_range_succ, ih]
    simp [count,Nat.choose_succ_succ,add_comm]

private theorem edge_sum (H k : ℕ) :
    (∑ j ∈ Icc 1 H, edge (H-j) k) ≤ edge H (k+1) := by
  rw [mirror (fun r => edge r k)]
  induction H with
  | zero => simp [edge]
  | succ H ih =>
    rw [sum_range_succ,edge_step]
    apply (add_le_add_left ih _).trans
    cases H with
    | zero => simp [edge,count]
    | succ H => rw [edge_step]; unfold edge; simp

private theorem penalty (H k : ℕ) :
    H * edge H k = (k:ℝ) * count H k := by
  cases H with
  | zero => cases k <;> simp [count]
  | succ H =>
    cases k with
    | zero => simp [edge,count]
    | succ k =>
      rw [edge_step]
      unfold count
      have he := Nat.choose_mul (n:=H+1) (k:=k+1) (s:=1) (by omega)
      simp at he
      rw [mul_comm _ ((Nat.choose (H+1) (k+1)):ℝ)]
      exact_mod_cast he.symm

private theorem errCount {z : ℕ} (hz : z % 3 ≠ 0) (H k : ℕ) :
    (∑ j ∈ Icc 1 H, err z j * count (H-j) k) ≤ 2*edge H (k+1) := by
  cases H with
  | zero => simp [edge]
  | succ H =>
    rw [edge_step,rotate]
    refine abel (fun i => err z (i+1)) (fun i => count (H+1-(i+1)) k)
      (fun m => ?_) (fun i => by unfold count; positivity) ?_ _
    · rw [← rotate (err z)]
      exact (abs_le.mp (cum_err hz m)).2
    · intro i j hij
      dsimp [count]
      exact_mod_cast Nat.choose_le_choose k (show H+1-(j+1) ≤ H+1-(i+1) by omega)

private def rawSize (k n z : ℕ) : ℝ := size (fun _ => True) k n z

private def slack (k n H z : ℕ) : ℝ := (n:ℝ) + k - 3*H - pot z
private def val (s : ℝ) (H k : ℕ) : ℝ := s * count H k - 2*k*edge H k

private theorem val_sum {z : ℕ} (hz : z % 3 ≠ 0) (s : ℝ) (H k : ℕ) :
    val s H (k+1) ≤ ∑ j ∈ Icc 1 H, val (s-err z j) (H-j) k := by
  unfold val
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, count_sum]
  push_cast
  linarith only [errCount hz H k, mul_le_mul_of_nonneg_left (edge_sum H k) (by positivity : (0:ℝ) ≤ 2*k)]

private theorem exactSlack {k n H z j : ℕ} (hj : j ≤ H) (hg : gap z j ≤ n) :
    slack (k+1) n H z - err z j = slack k (n-gap z j) (H-j) (D z (gap z j)) := by
  unfold slack err
  rw [Nat.cast_sub hg,Nat.cast_sub hj,Nat.cast_add,Nat.cast_one]
  ring

private theorem emptySlack {k n H z j : ℕ} (hj : j ≤ H) (hg : n < gap z j) :
    val (slack (k+1) n H z - err z j) (H-j) k ≤ 0 := by
  apply sub_nonpos.mpr
  apply le_trans _ (mul_nonneg (by positivity) (edge_pos (H-j) k))
  by_cases h : H-j < k
  · simp [count,Nat.choose_eq_zero_of_lt h]
  apply mul_nonpos_of_nonpos_of_nonneg _ (by unfold count; positivity)
  have hnj : (n:ℝ)+1 ≤ gap z j := by exact_mod_cast hg
  have hjk : (k:ℝ)+j ≤ H := by exact_mod_cast (show k+j ≤ H by omega)
  unfold slack err
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) (D z (gap z j)),
    Nat.cast_nonneg (α:=ℝ) (pot (D z (gap z j)))]

private theorem less (k n H z : ℕ) (hz : z % 3 ≠ 0) :
    (∑ j ∈ Icc 1 H, if gap z j ≤ n then rawSize k (n-gap z j) (D z (gap z j)) else 0)
      ≤ rawSize (k+1) n z := by
  let F (b : ℕ) : ℝ := if ok k z b then rawSize k (n-b) (D z b) else 0
  have hf : rawSize (k+1) n z = ∑ b ∈ Icc 1 n, F b := by
    unfold F rawSize
    rw [tails]
    push_cast
    apply sum_congr rfl
    intro b _
    split <;> simp
  rw [hf, ← sum_filter]
  let A := (Icc 1 H).filter fun j => gap z j ≤ n
  have sub : A.image (gap z) ⊆ Icc 1 n := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨((law hz).2 j (mem_Icc.mp hj).1).1.1,h⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=F) sub (by
    intro b _ _
    unfold F rawSize
    split <;> positivity))
  rw [sum_image (law hz).1.injective.injOn]
  apply sum_le_sum
  intro j hj
  have h := ((law hz).2 j (mem_Icc.mp (mem_filter.mp hj).1).1).1
  have a : ok k z (gap z j) := ⟨h.1,h.2.1,Or.inr (h.2.2.resolve_left (by decide))⟩
  exact le_of_eq (ite_eq_left a).symm

private theorem subSolution (U : ℝ) (hu : 0 ≤ U) (k n H z : ℕ) (hz : z % 3 ≠ 0)
    (h : slack k n H z + 2*k ≤ U) :
    val (slack k n H z) H k ≤ U * rawSize k n z := by
  induction k generalizing n H z with
  | zero =>
    have he : (1:ℝ) ≤ rawSize 0 n z := by
      unfold rawSize size
      have he := (ordinary n 0 z hz).1
      simp [low,wt,size] at he
      exact_mod_cast (card_pos.mpr he)
    have hl := mul_le_mul_of_nonneg_left he hu
    simp [val,count] at h ⊢
    linarith
  | succ k ih =>
    apply (val_sum hz _ _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (less k n H z hz) hu)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    obtain ⟨hj,hjH⟩ := mem_Icc.mp hj
    split
    next hg =>
      rw [exactSlack hjH hg]
      apply ih _ _ _ ((law hz).2 j hj).2
      rw [← exactSlack hjH hg]
      push_cast at h
      linarith only [h,(abs_le.mp (small_err hz hj)).1]
    next hg =>
      rw [mul_zero]
      exact emptySlack hjH (lt_of_not_ge hg)

theorem sharp_lower {k n z : ℕ} (hk : 100 ≤ k) (hn : 20*k ≤ n) (hz : z % 3 ≠ 0) :
    (((n + k/2)/3).choose k:ℝ) ≤ 100 * size (fun _ => True) k n z := by
  let H := (n+k/2)/3
  have hm : 6*(k:ℝ) ≤ H := by exact_mod_cast (show 6*k ≤ H by unfold H; omega)
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkc : 100 ≤ (k:ℝ) := by exact_mod_cast hk
  have h1 : 2*(n:ℝ)+k ≤ 6*H+5 := by
    exact_mod_cast (show 2*n+k ≤ 6*H+5 by unfold H; omega)
  have h2 : 6*(H:ℝ) ≤ 2*n+k := by
    exact_mod_cast (show 6*H ≤ 2*n+k by unfold H; omega)
  have h3 : (pot z:ℝ) ≤ 3 := by exact_mod_cast pot_le z
  have hS : slack k n H z + 2*k ≤ 3*k := by
    unfold slack
    linarith [Nat.cast_nonneg (α:=ℝ) (pot z)]
  have hsl : (k:ℝ)/2 - 3 ≤ slack k n H z := by unfold slack; linarith
  have hb := subSolution _ (by positivity) _ _ _ _ hz hS
  have he := mul_le_mul_of_nonneg_right hm (edge_pos H k)
  rw [penalty] at he
  have hc : 0 ≤ count H k := by unfold count; positivity
  have hf : (k:ℝ)/10 * count H k ≤ 3*k * rawSize k n z := by
    apply le_trans _ hb
    unfold val
    linarith only [he,hc,mul_le_mul_of_nonneg_right hsl hc,mul_le_mul_of_nonneg_right hkc hc]
  change count H k ≤ 100 * rawSize k n z
  apply le_of_mul_le_mul_left _ hkp
  linarith only [hf,mul_nonneg hkp.le (show 0 ≤ rawSize k n z by unfold rawSize; positivity)]

end
end FourthLift.Short


namespace FourthLift.Short
open Finset

private noncomputable def stepCost (t : ℝ) := t * (1-(1-t)/4) * (1/(1-t^3))

private theorem shortGeom {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) (n : ℕ) :
    (∑ i ∈ range n, x^i) ≤ 1/(1-x) := by
  have e : (∑ i ∈ range n, x^i)*(1-x) = 1-x^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [le_div_iff₀ (by linarith : 0 < 1-x), e]
  exact sub_le_self _ (pow_nonneg hx _)

private theorem powError {t : ℝ} (ht : 94/100 ≤ t) (htu : t < 1)
    {a b : ℕ} (he : |(a:ℝ)-b| ≤ 2) :
    t^a ≤ t^b * (1-((a:ℝ)-b)*(1-t)+4*(1-t)^2) := by
  have hp : 0 < t := by linarith
  have ha : a ≤ b+2 := by
    exact_mod_cast (show (a:ℝ) ≤ b+2 by linarith only [(abs_le.mp he).2])
  have hb : b ≤ a+2 := by
    exact_mod_cast (show (b:ℝ) ≤ a+2 by linarith only [(abs_le.mp he).1])
  rcases (show a+2=b ∨ a+1=b ∨ a=b ∨ a=b+1 ∨ a=b+2 by omega) with e|e|e|e|e
  · subst b
    rw [pow_add, mul_assoc]
    apply le_mul_of_one_le_right (by positivity)
    push_cast
    have hq : 0 ≤ 4*t^2+2*(1-t)-3 := by nlinarith
    nlinarith only [mul_nonneg (sq_nonneg (1-t)) hq]
  · subst b
    rw [pow_succ, mul_assoc]
    apply le_mul_of_one_le_right (by positivity)
    push_cast
    nlinarith only [mul_nonneg (sq_nonneg (1-t)) (by linarith : 0 ≤ 4*t-1)]
  · subst a
    apply le_mul_of_one_le_right (by positivity)
    linarith [sq_nonneg (1-t)]
  · subst a
    rw [pow_succ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast
    nlinarith [sq_nonneg (1-t)]
  · subst a
    rw [pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    push_cast
    nlinarith [sq_nonneg (1-t)]

private theorem costFacts {t : ℝ} (ht : 94/100 ≤ t) (htu : t < 1) :
    0 < stepCost t ∧ 4/(1-t) ≤ 100*stepCost t*t^3 ∧
    t^2*((1+4*(1-t)^2)*(1/(1-t^3))+(1-t)*2) ≤ stepCost t := by
  have hp : 0 < t := by linarith
  have hu : 0 < 1-t := by linarith
  have hp3 : 0 < 1-t^3 := sub_pos.mpr (pow_lt_one₀ hp.le htu (by decide))
  have hfac : 0 < 1-(1-t)/4 := by linarith
  have h3 : 1-t^3 ≤ 3*(1-t) := by
    nlinarith only [mul_nonneg (sq_nonneg (1-t)) (by linarith : 0 ≤ t+2)]
  unfold stepCost
  refine ⟨by positivity,?_,?_⟩
  · have hnum : 12 ≤ 100*t*(1-(1-t)/4)*t^3 := by
      have low := mul_le_mul (show (9:ℝ)/10 ≤ t by linarith)
        (show (9:ℝ)/10 ≤ 1-(1-t)/4 by linarith) (by norm_num) hp.le
      have high := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/10)
        (show (9:ℝ)/10 ≤ t by linarith) 3
      nlinarith only [mul_le_mul low high (by norm_num) (by positivity)]
    field_simp
    nlinarith only [h3,mul_le_mul_of_nonneg_right hnum hu.le]
  · have hnum : t*(1+10*(1-t)^2) ≤ 1-(1-t)/4 := by
      have hsmall : 10*t*(1-t) ≤ 3/4 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_right hsmall hu.le]
    have he : (1+4*(1-t)^2)*(1/(1-t^3))+(1-t)*2 ≤
        (1+10*(1-t)^2)*(1/(1-t^3)) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left h3 hu.le]
    apply le_trans (mul_le_mul_of_nonneg_left he (sq_nonneg t))
    calc
      _ = t*(t*(1+10*(1-t)^2))*(1/(1-t^3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hp.le) (by positivity)

private theorem upperBase {t : ℝ} (ht : 94/100 ≤ t) (htu : t < 1) (n z : ℕ)
    (hz : z % 3 ≠ 0) : (size (fun _ => True) 1 n z:ℝ)*t^n ≤
      100*stepCost t*t^(pot z) := by
  have hp : 0 < t := by linarith
  have upper : size (fun _ => True) 1 n z ≤ n+3 := by
    have h := (ordinary n 1 z hz).2
    simp only [wt, q, top, ite_false, Nat.choose_one_right, mul_one,
      Nat.sub_self, pow_zero, Nat.reduceEqDiff] at h
    omega
  have he : (n:ℝ)*t^n ≤ 1/(1-t) := by
    apply le_trans _ (shortGeom hp.le htu n)
    calc
      _ = ∑ _ ∈ range n,t^n := by simp
      _ ≤ _ := sum_le_sum fun i hi => pow_le_pow_of_le_one hp.le htu.le (mem_range.mp hi).le
  have ht1 : t^n ≤ 1/(1-t) := by
    refine (pow_le_one₀ hp.le htu.le).trans ?_
    rw [le_div_iff₀ (by linarith : 0 < 1-t)]
    linarith
  have hf := costFacts ht htu
  calc
    _ ≤ ((n:ℝ)+3)*t^n := mul_le_mul_of_nonneg_right (by exact_mod_cast upper) (by positivity)
    _ ≤ 4/(1-t) := by rw [show (4:ℝ)/(1-t)=4*(1/(1-t)) by ring]; nlinarith only [he,ht1]
    _ ≤ _ := hf.2.1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.le htu.le (pot_le z)) (mul_nonneg (by norm_num) hf.1.le))

private theorem sumShort {t : ℝ} (ht : 94/100 ≤ t) (htu : t < 1)
    {z : ℕ} (hz : z % 3 ≠ 0) (n : ℕ) :
    (∑ j ∈ Icc 1 n, t^(gap z j + pot (D z (gap z j)))) ≤
      t^(pot z)*stepCost t := by
  let f := fun i : ℕ => (t^3)^i
  let e := fun i : ℕ => -err z (i+1)
  have hp : 0 < t := by linarith
  have ht3 : t^3 < 1 := pow_lt_one₀ hp.le htu (by decide)
  have sumE (m : ℕ) : (∑ i ∈ range m,e i) ≤ 2 := by
    unfold e
    rw [sum_neg_distrib, ← rotate (err z) m]
    linarith only [(abs_le.mp (cum_err hz m)).1]
  have wE : (∑ i ∈ range n,e i * f i) ≤ 2 := by
    have hdec : Antitone f := fun _ _ hij => pow_le_pow_of_le_one
      (by positivity : 0 ≤ t^3) ht3.le hij
    simpa only [f, pow_zero, mul_one] using
      abel e f sumE (fun i => by unfold f; positivity) hdec n
  have wF : (∑ i ∈ range n,f i) ≤ 1/(1-t^3) := shortGeom (by positivity) ht3 n
  rw [rotate]
  calc
    _ ≤ ∑ i ∈ range n, t^(pot z) * (t^2*((1+4*(1-t)^2)*f i + (1-t)*(e i*f i))) := by
      refine sum_le_sum fun i _ => ?_
      have he : ((gap z (i+1)+pot (D z (gap z (i+1))) : ℕ):ℝ) -
          ((pot z + (2 + 3*i):ℕ):ℝ) = err z (i+1) := by
        unfold err
        push_cast
        ring
      have l := powError ht htu (he.symm ▸ small_err hz (Nat.succ_pos i) :
        |((gap z (i+1)+pot (D z (gap z (i+1))) : ℕ):ℝ) - ((pot z+(2+3*i):ℕ):ℝ)| ≤ 2)
      rw [he,pow_add t (pot z),pow_add t 2,pow_mul t 3] at l
      refine l.trans_eq ?_
      unfold e f
      ring
    _ = t^(pot z) * (t^2*((1+4*(1-t)^2)*(∑ i ∈ range n,f i) +
        (1-t)*(∑ i ∈ range n,e i*f i))) := by
      rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum,mul_sum]
    _ ≤ t^(pot z) * (t^2*((1+4*(1-t)^2)*(1/(1-t^3))+(1-t)*2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left wF (by positivity : 0 ≤ 1+4*(1-t)^2),
        mul_le_mul_of_nonneg_left wE (by linarith : 0 ≤ 1-t)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (costFacts ht htu).2.2 (by positivity)

private theorem sumLegal {t : ℝ} (ht : 94/100 ≤ t) (htu : t < 1)
    {z k : ℕ} (hz : z % 3 ≠ 0) (hk : 0 < k) (n : ℕ) :
    (∑ b ∈ (Icc 1 n).filter (ok k z), t^(b + pot (D z b))) ≤
      t^(pot z)*stepCost t := by
  have hp : 0 < t := by linarith
  have hm := (law hz).1
  have sub : (Icc 1 n).filter (ok k z) ⊆ (Icc 1 n).image (gap z) := by
    intro b hb
    obtain ⟨hbn,ho⟩ := mem_filter.mp hb
    have h1 : ok 1 z b := ⟨ho.1,ho.2.1,Or.inr (ho.2.2.resolve_left hk.ne')⟩
    obtain ⟨j,hj,he⟩ := exhaust hz h1
    have hjn : j ≤ n := (hm.id_le j).trans (he.le.trans (mem_Icc.mp hbn).2)
    exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj,hjn⟩,he⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  rw [sum_image hm.injective.injOn]
  exact sumShort ht htu hz n

private theorem upperPot {t : ℝ} (ht : 94/100 ≤ t) (htu : t < 1)
    (n k z : ℕ) (hk : 0 < k) (hz : z % 3 ≠ 0) :
    (size (fun _ => True) k n z:ℝ)*t^n ≤ 100*(stepCost t)^k*t^(pot z) := by
  have hp : 0 < t := by linarith
  have hs := (costFacts ht htu).1
  induction k, hk using Nat.le_induction generalizing n z with
  | base => rw [pow_one]; exact upperBase ht htu n z hz
  | succ k hk ih =>
    change 0 < k at hk
    rw [tails, ← sum_filter, Nat.cast_sum, sum_mul]
    calc
      _ ≤ ∑ b ∈ (Icc 1 n).filter (ok k z), 100*(stepCost t)^k*t^(b+pot (D z b)) := by
        refine sum_le_sum fun b hb => ?_
        obtain ⟨hbn,ho⟩ := mem_filter.mp hb
        have hle := (mem_Icc.mp hbn).2
        have h1 : ok 1 z b := ⟨ho.1,ho.2.1,Or.inr (ho.2.2.resolve_left hk.ne')⟩
        obtain ⟨j,hj,he⟩ := exhaust hz h1
        have hnz := ((law hz).2 j hj).2
        rw [he] at hnz
        have hstep := mul_le_mul_of_nonneg_right (ih (n-b) (D z b) hnz)
          (by positivity : 0 ≤ t^b)
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle] at hstep
        refine hstep.trans_eq ?_
        rw [pow_add]
        ring
      _ ≤ 100*(stepCost t)^k * (t^(pot z)*stepCost t) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sumLegal ht htu hz hk n) (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem sharp_upper {t : ℝ} (ht : 94/100 ≤ t) (htu : t < 1)
    (n k z : ℕ) (hk : 0 < k) (hz : z % 3 ≠ 0) :
    (size (fun _ => True) k n z:ℝ)*t^n ≤ 100*(t*(1-(1-t)/4)*(1/(1-t^3)))^k := by
  have hp : 0 < t := by linarith
  have hs := (costFacts ht htu).1
  exact (upperPot ht htu n k z hk hz).trans
    (mul_le_of_le_one_right (by positivity : 0 ≤ 100*(stepCost t)^k)
      (pow_le_one₀ hp.le htu.le))

end FourthLift.Short


namespace FourthLift.Short
open Finset

private theorem binPeak {H i : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p+q = 1) (he : (H:ℝ)*p = i) (hi : i ≤ H) :
    1 ≤ ((H:ℝ)+1) * (p^i * q^(H-i) * H.choose i) := by
  let F : ℕ → ℝ := fun j => p^j * q^(H-j) * H.choose j
  have h0 (j : ℕ) : 0 ≤ F j := by unfold F; positivity
  have step (j : ℕ) (hj : j < H) :
      F (j+1) * (((j:ℝ)+1)*q) = F j * (((H:ℝ)-j)*p) := by
    have h : (H.choose (j+1):ℝ) * ((j:ℝ)+1) = (H.choose j:ℝ) * ((H:ℝ)-j) := by
      rw [← Nat.cast_sub hj.le]
      exact_mod_cast Nat.choose_succ_right_eq H j
    unfold F
    rw [pow_succ p j, show H-j = H-(j+1)+1 by omega, pow_succ q]
    calc
      _ = p^j * p * (q^(H-(j+1)) * q) * ((H.choose (j+1):ℝ) * ((j:ℝ)+1)) := by ring
      _ = _ := by rw [h]; ring
  have diff (j : ℕ) :
      ((H:ℝ)-j)*p - ((j:ℝ)+1)*q = (i:ℝ)-j-q := by
    linarith only [he, congrArg ((j:ℝ) * ·) hpq]
  have inc (j : ℕ) (hj : j < i) : F j ≤ F (j+1) := by
    apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*q by positivity)
    rw [step j (by omega)]
    apply mul_le_mul_of_nonneg_left _ (h0 j)
    have hj' : (j:ℝ)+1 ≤ i := by exact_mod_cast hj
    linarith only [diff j,hj',hpq,hp]
  have dec (j : ℕ) (hj : i ≤ j) (hlt : j < H) : F (j+1) ≤ F j := by
    apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*q by positivity)
    rw [step j hlt]
    apply mul_le_mul_of_nonneg_left _ (h0 j)
    have hj' : (i:ℝ) ≤ j := by exact_mod_cast hj
    linarith only [diff j,hj',hq]
  have hmax (j : ℕ) (hj : j ≤ H) : F j ≤ F i := by
    rcases le_total j i with h|h
    · clear hj
      induction h using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ j hj ih => exact (inc j hj).trans ih
    · induction j,h using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj' ih => exact (dec j hj' (by omega)).trans (ih (by omega))
  calc
    (1:ℝ) = (p+q)^H := by rw [hpq, one_pow]
    _ = ∑ j ∈ range (H+1), F j := add_pow p q H
    _ ≤ ∑ _ ∈ range (H+1), F i := sum_le_sum fun j hj => hmax j (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add_one]

theorem mode {H i : ℕ} (hi : 0 < i) (hl : i < H) {t : ℝ} (ht : 0 < t)
    (he : t^3 = 1-(i:ℝ)/H) :
    (1/(1-t^3))^i ≤ ((H:ℝ)+1) * H.choose i * (t^3)^(H-i) := by
  have hH := hi.trans hl
  have hp : 0 < 1-t^3 := by rw [he, sub_sub_cancel]; positivity
  have hs : (H:ℝ)*(1-t^3) = i := by
    rw [he, sub_sub_cancel, mul_div_cancel₀ _ (by positivity)]
  have h := binPeak hp (show 0 < t^3 by positivity) (by ring) hs hl.le
  rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

theorem chooseMono {n i j : ℕ} (hk : 20*j ≤ n) (hij : i ≤ j) :
    ((n + i/2)/3).choose i ≤ ((n + j/2)/3).choose j := by
  apply (Nat.choose_le_choose i (show (n+i/2)/3 ≤ (n+j/2)/3 by omega)).trans
  induction hij using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ k h ih => exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans ih

end FourthLift.Short



namespace FourthLift.Short

private theorem pickTilt {i H : ℕ} (hi : 0 < i) (hl : 6*i ≤ H) (hu : H ≤ 160*i) :
    ∃ t : ℝ, 94/100 ≤ t ∧ t ≤ 1-1/750 ∧ t^3 = 1-(i:ℝ)/H := by
  have hh : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have a : (i:ℝ)/H ≤ 1/6 := by
    apply (div_le_iff₀ hh).mpr
    linarith only [show 6*(i:ℝ) ≤ H by exact_mod_cast hl]
  have b : (1:ℝ)/160 ≤ (i:ℝ)/H := by
    apply (le_div_iff₀ hh).mpr
    linarith only [show (H:ℝ) ≤ 160*(i:ℝ) by exact_mod_cast hu]
  let t := (1-(i:ℝ)/H) ^ ((↑(3:ℕ):ℝ)⁻¹)
  have h : 0 ≤ 1-(i:ℝ)/H := by linarith only [a]
  have e : t^3 = 1-(i:ℝ)/H := Real.rpow_inv_natCast_pow h (by decide)
  refine ⟨t, ?_, ?_, e⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Real.rpow_nonneg h _)
    rw [e]
    linarith only [a]
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by norm_num)
    rw [e]
    linarith only [b]

private theorem powerLoss {n p : ℕ} {t : ℝ} (ht : 94/100 ≤ t)
    (hu : t < 1) (hp : n ≤ p+4) : t^p ≤ 2*t^n := by
  have h0 : 0 < t := by linarith
  have h : 1 ≤ 2*t^4 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 94/100) ht 4]
  calc
    _ ≤ t^p * (2*t^4) := le_mul_of_one_le_right (by positivity) h
    _ = 2*t^(p+4) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le hu.le hp) (by norm_num)

theorem merge {n k i : ℕ} {A B:ℝ} (_ha : 0 ≤ A) (hb : 0 ≤ B)
    (hk : 5000 ≤ k) (hn : n = 20*k) (hi : k ≤ 20*i) (hik : i ≤ k)
    (lower : ((((n + 3*i/2 + i/2)/3).choose i):ℝ) ≤ 100*B)
    (upper : ∀ t : ℝ, 94/100 ≤ t → t < 1 →
      A*t^n ≤ 100*(t*(1-(1-t)/4)*(1/(1-t^3)))^i) :
    A ≤ (1000000*(k:ℝ)+1000000)*(1-1/3000:ℝ)^i * B := by
  let H := (n + 3*i/2 + i/2)/3
  have hip : 0 < i := by omega
  have hl : 6*i ≤ H := by unfold H; omega
  have hu : H ≤ 160*i := by unfold H; omega
  have hK : (H:ℝ) ≤ 8*(k:ℝ) := by exact_mod_cast (show H ≤ 8*k by unfold H; omega)
  obtain ⟨t,ht,ht',he⟩ := pickTilt hip hl hu
  have ht0 : 0 < t := by linarith only [ht]
  have ht1 : t < 1 := by linarith only [ht']
  have hm := mode hip (show i < H by omega) ht0 he
  let d := 1-(1-t)/4
  have hd : 0 ≤ d := by unfold d; linarith only [ht]
  have he' : d ≤ 1-1/3000 := by unfold d; linarith only [ht']
  have hp := powerLoss (n := n) (p := i+3*(H-i)) ht ht1 (by unfold H; omega)
  have hf : 20000*((H:ℝ)+1) ≤ 1000000*k+1000000 := by
    linarith only [hK, Nat.cast_nonneg (α := ℝ) k]
  have hch : (H.choose i:ℝ) ≤ 100*B := lower
  have hmul : 100*((H:ℝ)+1)*(H.choose i:ℝ) ≤ 10000*((H:ℝ)+1)*B := by
    exact (mul_le_mul_of_nonneg_left hch
      (by positivity : (0:ℝ) ≤ 100*((H:ℝ)+1))).trans_eq (by ring)
  apply le_of_mul_le_mul_right _ (show 0 < t^n by positivity)
  calc
    _ ≤ 100*(t*d*(1/(1-t^3)))^i := upper t ht ht1
    _ = 100*(t*d)^i*(1/(1-t^3))^i := by rw [mul_pow (t*d), mul_assoc]
    _ ≤ 100*(t*d)^i*(((H:ℝ)+1) * H.choose i * (t^3)^(H-i)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 100*((H:ℝ)+1)*H.choose i * d^i * t^(i+3*(H-i)) := by
      rw [mul_pow t d, pow_add, pow_mul]
      ring
    _ ≤ 10000*((H:ℝ)+1)*B * (1-1/3000)^i * (2*t^n) :=
      mul_le_mul (mul_le_mul hmul (pow_le_pow_left₀ hd he' i)
        (by positivity) (by positivity)) hp (by positivity) (by positivity)
    _ = 20000*((H:ℝ)+1)*(1-1/3000)^i*B*t^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf (by positivity)) hb) (by positivity)

end FourthLift.Short


namespace FourthLift
open Finset

private theorem groupPow (i : ℕ) : 2^(3*i/2) ≤ 3^i := by
  have hs : (2^(3*i/2))^2 ≤ (3^i)^2 := by
    calc
      _ = 2^((3*i/2)*2) := (pow_mul _ _ _).symm
      _ ≤ 2^(3*i) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 8^i := by rw [pow_mul, show (2:ℕ)^3 = 8 by decide]
      _ ≤ 9^i := Nat.pow_le_pow_left (by decide) i
      _ = _ := by rw [← pow_mul, Nat.mul_comm i 2, pow_mul, show (3:ℕ)^2 = 9 by decide]
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) hs

private theorem groupRecover {a b w v : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (he : w/a = v/a) (hm : w % b = v % b) : w = v := by
  have lo (x : ℕ) : x/a*a ≤ x := Nat.div_mul_le_self x a
  have up (x : ℕ) : x < x/a*a + a := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  have uw := up w
  have lw := lo w
  rw [he] at uw lw
  have uv := up v
  have lv := lo v
  apply (show w ≡ v [MOD b] from hm).eq_of_abs_lt
  rw [abs_lt]
  constructor <;> omega

private theorem middleUnique {n h i x v : ℕ} (hp : 2^h ≤ 3^i)
    (hx : K n x = i) (hv : K n v = i)
    (he : R n (x % 2^n) = R n (v % 2^n))
    (hk : K (n+h) x = K (n+h) v) (hz : R (n+h) x = R (n+h) v) :
    R n x = R n v := by
  rw [(block n h x).2, (block n h v).2, hx, hv] at hk
  rw [(block n h x).1, (block n h v).1] at hz
  rw [label, label, hx, hv] at he
  apply groupRecover (by positivity) hp _ he
  rw [← quotient, ← quotient h (R n v), hz, Nat.add_left_cancel hk]

private theorem groupTotal {A : Finset ℕ} {g : ℕ → ℕ × ℕ} {D : Finset (ℕ × ℕ)}
    (hm : ∀ x ∈ A, g x ∈ D) :
    (A.card:ℝ) = ∑ d ∈ D, ((A.filter fun x => g x = d).card:ℝ) := by
  simpa using (sum_fiberwise_of_maps_to (g := g) hm (fun _ => (1:ℝ))).symm

theorem tagged {n k i y u : ℕ} (hi : 0 < i) (hik : i ≤ k) (hn : n = 20*k)
    (hl : 3^k < y) (hu : y < 2*3^k) (C : ℝ) (hc : 0 ≤ C)
    (H : ∀ w j z : ℕ, w % 3 ≠ 0 → i ≤ j → j ≤ k → z % 3 ≠ 0 →
      (size (fun _ => True) i n w:ℝ) ≤ C * size (fun _ => True) j (n+3*i/2) z) :
    (entries n y i u:ℝ) ≤ C * (subjects n y).card := by
  let h := 3*i/2
  let g := fun x => (K (n+h) x, R (n+h) x)
  let A := subjects n y
  let E := (row n y i).filter fun x => R n (x % 2^n) = u
  let D := A.image g
  have hA : ∀ x ∈ A, g x ∈ D := fun x hx => mem_image_of_mem g hx
  have hE : ∀ x ∈ E, g x ∈ D :=
    fun x hx => hA x (mem_filter.mp (mem_filter.mp hx).1).1
  have band : A = fiber (fun _ => True) k (2*n) y := bandEq n k y hl hu
  have split (x : ℕ) : R (2*n) x = R (n-h) (R (n+h) x) ∧
      K (2*n) x = K (n+h) x + K (n-h) (R (n+h) x) := by
    have e := block (n+h) (n-h) x
    rw [show n+h+(n-h)=2*n by unfold h; omega] at e
    exact e
  change (E.card:ℝ) ≤ C * (A.card:ℝ)
  rw [groupTotal hE, groupTotal hA, mul_sum]
  refine sum_le_sum fun d _ => ?_
  by_cases hem : (E.filter fun x => g x = d).Nonempty
  · obtain ⟨x,hx⟩ := hem
    obtain ⟨xe,xd⟩ := mem_filter.mp hx
    obtain ⟨xr,xu⟩ := mem_filter.mp xe
    obtain ⟨xa,xi⟩ := mem_filter.mp xr
    have xf : x ∈ fiber (fun _ => True) k (2*n) y := band ▸ (show x ∈ A from xa)
    obtain ⟨_,_,xk,xy⟩ := mem.mp xf
    have xlo : i ≤ K (n+h) x := by rw [(block n h x).2, xi]; omega
    have xhi : K (n+h) x ≤ k := by rw [(split x).2] at xk; omega
    have left : (E.filter fun v => g v = d) ⊆ fiber (fun _ => True) i n (R n x) := by
      intro v hvs
      obtain ⟨ve,vd⟩ := mem_filter.mp hvs
      obtain ⟨vr,vu⟩ := mem_filter.mp ve
      obtain ⟨va,vi⟩ := mem_filter.mp vr
      have vf : v ∈ fiber (fun _ => True) k (2*n) y := band ▸ (show v ∈ A from va)
      have vg := vd.trans xd.symm
      exact mem.mpr ⟨(mem.mp vf).1,trivial,vi,
        middleUnique (groupPow i) vi xi (vu.trans xu.symm)
          (congrArg Prod.fst vg) (congrArg Prod.snd vg)⟩
    have right : fiber (fun _ => True) (K (n+h) x) (n+h) (R (n+h) x) ⊆
        A.filter fun v => g v = d := by
      intro v hv
      obtain ⟨vp,_,vk,vz⟩ := mem.mp hv
      refine mem_filter.mpr ⟨?_,(Prod.ext vk vz).trans xd⟩
      rw [band, mem]
      refine ⟨vp,trivial,?_,?_⟩
      · rw [(split v).2,vk,vz,← (split x).2,xk]
      · rw [(split v).1,vz,← (split x).1,xy]
    have he := H (R n x) (K (n+h) x) (R (n+h) x)
      (indiv _ _ (xi.symm ▸ hi)) xlo xhi (indiv _ _ (hi.trans_le xlo))
    exact (Nat.cast_le.mpr (card_le_card left)).trans
      (he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card right)) hc))
  · rw [not_nonempty_iff_eq_empty.mp hem, card_empty, Nat.cast_zero]
    positivity

end FourthLift


namespace FourthLift.Short
open Finset

private theorem smallWeight {i k : ℕ} (hi : 20*i ≤ k) :
    (k.choose i:ℝ) ≤ (3/2:ℝ)^k := by
  have h8 : (8:ℝ)^i ≤ (4/3:ℝ)^k := by
    calc
      _ ≤ ((4/3:ℝ)^20)^i := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (4/3:ℝ)^(20*i) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hi
  have h9 : (8:ℝ)^(k-i) * k.choose i ≤ 9^k := by
    have h := single_le_sum (s := range (k+1))
      (f := fun j => (1:ℝ)^j * 8^(k-j) * k.choose j) (fun _ _ => by positivity)
      (show i ∈ range (k+1) from mem_range.mpr (by omega))
    rw [← add_pow, one_pow, one_mul] at h
    norm_num at h
    exact h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8^k by positivity)
  calc
    _ = (8:ℝ)^i * (8^(k-i) * k.choose i) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (show i ≤ k by omega)]
    _ ≤ (4/3:ℝ)^k * 9^k := mul_le_mul h8 h9 (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num

private theorem shrinkChoice (k : ℕ) :
    ((24*k).choose k:ℝ) ≤ (24/37:ℝ)^k * (37*k).choose k := by
  suffices h : ∀ j ≤ k, ((24*k).choose j:ℝ) ≤ (24/37:ℝ)^j * (37*k).choose j from h k le_rfl
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have step (m : ℕ) :
        (m.choose (j+1):ℝ) * ((j:ℝ)+1) = (m.choose j:ℝ) * ((m-j:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq m j
    have fac : ((24*k-j:ℕ):ℝ) ≤ (24/37:ℝ) * ((37*k-j:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) j]
    apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)+1 by positivity)
    rw [step, mul_assoc, step, pow_succ]
    exact (mul_le_mul (ih (by omega)) fac (by positivity) (by positivity)).trans_eq (by ring)

theorem tiny_row {n k i y : ℕ} (hk : 0 < k) (hn : n = 20*k) (hi : 20*i ≤ k)
    (hl : 3^k < y) (hu : y < 2*3^k) (hy : y % 3 ≠ 0) :
    ((row n y i).card:ℝ) ≤ (36/37:ℝ)^k * (subjects n y).card := by
  have hik : i ≤ k := by omega
  have hs : low (2*n) k ≤ wt k * (subjects n y).card := by
    rw [bandEq n k y hl hu]
    exact (ordinary (2*n) k y hy).1
  have hr := (rows n i (k-i) y hy (by rw [Nat.add_sub_of_le hik]; exact bandEq n k y hl hu)).2
  rw [Nat.add_sub_of_le hik] at hr
  have hp : wt k * (row n y i).card ≤ (24*k).choose k * k.choose i := by
    rw [Nat.choose_mul hik]
    apply hr.trans
    unfold top
    exact Nat.mul_le_mul (Nat.choose_le_choose _ (by omega)) (Nat.choose_le_choose _ (by omega))
  have hp' : (wt k:ℝ) * (row n y i).card ≤ ((24*k).choose k:ℝ) * k.choose i := by
    exact_mod_cast hp
  rw [low, show 2*n-3*k = 37*k by omega] at hs
  have hs' : ((37*k).choose k:ℝ) ≤ (wt k:ℝ) * (subjects n y).card := by exact_mod_cast hs
  have hw : (0:ℝ) < wt k := by rw [wt,ite_eq_right hk.ne',q]; positivity
  apply le_of_mul_le_mul_left _ hw
  calc
    _ ≤ ((24*k).choose k:ℝ) * k.choose i := hp'
    _ ≤ ((24/37:ℝ)^k * (37*k).choose k) * (3/2:ℝ)^k :=
      mul_le_mul (shrinkChoice k) (smallWeight hi) (by positivity) (by positivity)
    _ = (36/37:ℝ)^k * (37*k).choose k := by
      rw [mul_right_comm, ← mul_pow]
      norm_num
    _ ≤ (36/37:ℝ)^k * ((wt k:ℝ) * (subjects n y).card) :=
      mul_le_mul_of_nonneg_left hs' (by positivity)
    _ = _ := by ring

end FourthLift.Short



namespace FourthLift.Short

theorem decay : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 5000 ≤ N ∧ ∀ k : ℕ, N ≤ k →
    (36/37:ℝ)^k ≤ Real.exp (-(c*k)) ∧ ∀ i : ℕ, k ≤ 20*i →
    (1000000*(k:ℝ)+1000000)*(1-1/3000:ℝ)^i ≤ Real.exp (-(c*k)) := by
  refine ⟨1/120000, by norm_num, 100000000000000000, by norm_num, ?_⟩
  intro k hk
  constructor
  · have h : (36/37:ℝ) ≤ Real.exp (-(1/120000)) :=
      le_trans (by norm_num) (Real.add_one_le_exp _)
    apply (pow_le_pow_left₀ (by norm_num) h k).trans_eq
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  intro i hi
  have hk' : (100000000000000000:ℝ) ≤ k := by exact_mod_cast hk
  have hi' : (k:ℝ) ≤ 20*i := by exact_mod_cast hi
  have hpoly : 1000000*(k:ℝ)+1000000 ≤ Real.exp ((k:ℝ)/120000) := by
    calc
      _ ≤ ((k:ℝ)/240000+1)^2 := by
        linarith only [hk', mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg k)]
      _ ≤ (Real.exp ((k:ℝ)/240000))^2 :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = _ := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have he : (1-1/3000:ℝ) ≤ Real.exp (-(1/3000)) :=
    le_trans (by norm_num) (Real.add_one_le_exp _)
  apply (mul_le_mul hpoly (pow_le_pow_left₀ (by norm_num) he i)
    (pow_nonneg (by norm_num) i) (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hi']

end FourthLift.Short


open FourthLift FourthLift.Short Finset
theorem Conjectures.Collatz.FourthShortFibre : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k y : ℕ, k₀ ≤ k → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let n := 20 * k; let S := (I (2 * n)).filter (fun x => U (2 * n) x = y); let E := ((S ×ˢ S).filter (fun w => J n w.1 = J n w.2)).card; 0 < S.card ∧ (E : ℝ) ≤ Real.exp (-(c * (k : ℝ))) * (S.card : ℝ) ^ 2)) := by
  classical
  dsimp only
  obtain ⟨c,hc,N,hN,h⟩ := decay
  refine ⟨c,hc,N,by omega,?_⟩
  intro k y hNk hl hu hy
  let n := 20*k
  have hn : n = 20*k := rfl
  have hk : 0 < k := by omega
  have hf := bandEq n k y hl hu
  let s := (subjects n y).card
  have hs : low (2*n) k ≤ wt k * s := by
    unfold s
    rw [hf]
    exact (ordinary _ _ _ hy).1
  have hpos : 0 < s := Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (Nat.choose_pos (by omega : k ≤ 2*n - 3*k)) hs)
  have hK (x : ℕ) (hx : x ∈ subjects n y) : K (2*n) x = k := by
    rw [hf] at hx
    exact (mem.mp hx).2.2.1
  have hsum : (∑ i ∈ range (k+1), ((row n y i).card:ℝ)) = (s:ℝ) := by
    have hmap : ∀ x ∈ subjects n y, K n x ∈ range (k+1) := by
      intro x hx
      rw [mem_range, ← hK _ hx, two_mul, (block n n x).2]
      omega
    simpa [s,row] using (sum_fiberwise_of_maps_to (g:= K n) hmap (fun _ => (1:ℝ)))
  let M := Real.exp (-(c*k)) * s
  have bound (i : ℕ) (hi : i ≤ k) (u : ℕ) : (entries n y i u:ℝ) ≤ M := by
    by_cases hh : 20*i ≤ k
    · have hcard : entries n y i u ≤ (row n y i).card := card_filter_le _ _
      exact le_trans (by exact_mod_cast hcard : (entries n y i u:ℝ) ≤ (row n y i).card)
        ((tiny_row hk hn hh hl hu hy).trans
          (mul_le_mul_of_nonneg_right (h k hNk).1 (by positivity)))
    apply tagged (by omega) hi hn hl hu _ (Real.exp_pos _).le
    intro w j z hw hij hj hz
    refine le_trans (FourthLift.Short.merge (by positivity) (by positivity) (hN.trans hNk)
      hn (by omega : k ≤ 20*i) hi ?_ ?_)
      (mul_le_mul_of_nonneg_right ((h k hNk).2 i (by omega)) (by positivity))
    · have hh' : 20*j ≤ n + 3*i/2 := by omega
      refine le_trans ?_ (sharp_lower (by omega : 100 ≤ j) hh' hz)
      exact_mod_cast chooseMono hh' hij
    · exact fun _ ht htu => sharp_upper ht htu _ _ _ (by omega) hw
  have hE : (∑ i ∈ range (k+1), energy n y i) ≤ Real.exp (-(c*k)) * (s:ℝ)^2 := by
    calc
      _ ≤ ∑ i ∈ range (k+1), ((row n y i).card:ℝ) * M := by
        apply sum_le_sum
        intro i hi
        exact (rowSq n y i).2 _ (bound i (Nat.le_of_lt_succ (mem_range.mp hi)))
      _ = _ := by rw [← sum_mul,hsum]; unfold M; ring
  rw [← splitEnergy n k y hK] at hE
  exact ⟨hpos,hE⟩
