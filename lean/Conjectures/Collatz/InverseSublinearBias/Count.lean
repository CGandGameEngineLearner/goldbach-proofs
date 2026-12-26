import Conjectures.Collatz.InverseEndpointBias

noncomputable section
open Finset
namespace SubBias


/-- 以三的幂归一化，令每次逆奇步都带相同因子。 -/
def B (k n z : ℕ) : ℝ := (3:ℝ)^k * FourthLift.size (fun _ => True) k n z

def gamma (z : ℕ) : ℝ :=
  let A := (Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4,7} : Finset ℕ))
  (7 - A.sum (fun b => (b : ℝ))) / 2

def err (k n z : ℕ) : ℝ :=
  2/3 * B k n z - n.choose k - gamma z * ((n-1).choose (k-1):ℝ)

def d (k h z : ℕ) : ℝ :=
  if h = 0 then 0 else B k h z - B k (h-1) z - B (k-1) (h-1) z

theorem B_small {n k : ℕ} (h : n < k) (z : ℕ) : B k n z = 0 := by
  suffices e : FourthLift.fiber (fun _ => True) k n z = ∅ by simp [B, FourthLift.size, e]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have ha := (FourthLift.mem.mp hx).2.2.1
  have hb : FourthLift.K n x ≤ n :=
    (card_filter_le _ _).trans (card_range n).le
  omega

theorem B_zero (n z : ℕ) (hz : 0 < z) : B 0 n z = 1 := by
  have he (x m : ℕ) : FourthLift.K m x = 0 ∧ FourthLift.R m x = z ↔ x = 2^m*z := by
    suffices e : ∀ u, FourthLift.K m x = 0 ∧ FourthLift.R m x = u ↔ x = 2^m*u from e z
    induction m with
    | zero =>
      intro u
      have h : FourthLift.K 0 x = 0 := (Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans (card_range 0).le))
      rw [h, pow_zero, one_mul, and_iff_right rfl]
      rfl
    | succ m ih =>
      intro u
      rw [FourthLift.visits, FourthLift.next, pow_succ,mul_assoc, ← ih]
      unfold FourthLift.T
      split_ifs <;> first | omega | (simp only [false_and, false_iff]; omega)
  have e : FourthLift.fiber (fun _ => True) 0 n z = {2^n*z} := by
    ext x
    rw [FourthLift.mem,mem_singleton, true_and, he]
    exact and_iff_right_of_imp (by intro h; rw [h]; positivity)
  simp [B,FourthLift.size,e]

theorem B_bad {k n z : ℕ} (hk : 0 < k) (hz : z % 3 = 0) : B k n z = 0 := by
  suffices e : FourthLift.fiber (fun _ => True) k n z = ∅ by simp [B, FourthLift.size, e]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨_,_,h1,h2⟩ := FourthLift.mem.mp hx
  exact FourthLift.indiv n x (by omega) (by rw [h2,hz])

theorem B_rec (k n z : ℕ) :
    B (k+1) n z = ∑ b ∈ Icc 1 n, if 2^b*z % 3 = 1 then
      3 * B k (n-b) ((2^b*z-1)/3) else 0 := by
  unfold B
  rw [FourthLift.tails, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have bp := (mem_Icc.mp hb).1
  by_cases u : 2^b*z % 3 = 1
  · rw [ite_eq_left u]
    by_cases v : k = 0 ∨ 2^b*z % 9 ≠ 1
    · rw [ite_eq_left (show FourthLift.ok k z b from ⟨bp,u,v⟩),pow_succ',mul_assoc]
      rfl
    · rw [ite_eq_right (show ¬ FourthLift.ok k z b from fun t => v t.2.2), Nat.cast_zero, mul_zero]
      rw [show (3:ℝ)^k * (FourthLift.size (fun _ => True) k (n-b) ((2^b*z-1)/3):ℝ) = 0 from
        B_bad (by omega) (by omega),mul_zero]
  · rw [ite_eq_right u, ite_eq_right (show ¬FourthLift.ok k z b from fun t => u t.2.1)]
    simp

lemma chooseSum (n k : ℕ) : ∑ j ∈ range n, j.choose k = n.choose (k+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

theorem F_le (k s n z : ℕ) : MX.F k s n z ≤ (3:ℤ)^k * (n.choose (s+k):ℤ) := by
  induction k generalizing n z with
  | zero => simp [MX.F]
  | succ k ih =>
    rw [MX.F,pow_succ',mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by decide : (0:ℤ) ≤ 3)
    have h : ∑ i ∈ range n, (3:ℤ)^k * ((n-(i+1)).choose (s+k):ℤ) =
        3^k * (n.choose (s+k.succ):ℤ) := by
      have he : (fun i => (n-(i+1)).choose (s+k)) = (fun i => (n-1-i).choose (s+k)) := by
        funext i
        rw [Nat.sub_sub, add_comm 1]
      rw [← mul_sum, ← Nat.cast_sum,he]
      rw [sum_range_reflect (fun j => j.choose (s+k)),
        chooseSum]
      rfl
    apply le_trans _ h.le
    apply sum_le_sum
    intro i _
    split
    · exact ih _ _
    · positivity

theorem pair {z : ℕ} (hz : z % 3 ≠ 0) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ b ≤ 6 ∧ MX.valid a z ∧ MX.valid b z ∧
      gamma z = (7 - (a:ℝ) - b)/2 := by
  let S := fun y : ℕ => (Icc 1 6).filter (fun i => MX.valid i y)
  have tab : ∀ y : Fin 9, y.val % 3 ≠ 0 →
      ∃ a b : Fin 7, 0 < a.val ∧ a.val < b.val ∧ S y.val = {a.val,b.val} := by
    decide +kernel
  obtain ⟨a,b,ha,hab,e⟩ := tab ⟨z % 9,by omega⟩ (show z % 9 % 3 ≠ 0 by omega)
  have hS : S z = {a.val,b.val} := by
    refine Eq.trans ?_ e
    ext i
    have ee : 2^i*z % 9 = 2^i*(z % 9) % 9 := by
      rw [Nat.mul_mod (2^i) z, Nat.mul_mod (2^i) (z % 9), Nat.mod_mod]
    unfold S
    rw [mem_filter,mem_filter]
    simp only [MX.valid,ee]
  have ha' := mem_filter.mp (show a.val ∈ S z by rw [hS]; simp)
  have hb' := mem_filter.mp (show b.val ∈ S z by rw [hS]; simp)
  refine ⟨a.val,b.val,ha,hab,by omega,ha'.2,hb'.2,?_⟩
  change (7 - ∑ i ∈ S z, (i:ℝ))/2 = _
  rw [hS,sum_pair hab.ne]
  ring

end SubBias
