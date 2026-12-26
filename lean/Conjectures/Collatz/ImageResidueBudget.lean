import Mathlib

open Finset
open scoped Classical
namespace ResidueBudget

def step (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def run (k x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => step y) k

def oddCount (k x : ℕ) := ((range k).filter fun i => run i x % 2 = 1).card


lemma translate (h x c : ℕ) :
    run h (x + c * 2^h) = run h x + c * 3^oddCount h x ∧
    oddCount h (x + c * 2^h) = oddCount h x := by
  have more (k y : ℕ) : oddCount (k+1) y =
      oddCount k y + if run k y % 2 = 1 then 1 else 0 := by
    simp only [oddCount, card_filter, sum_range_succ]
  induction h generalizing c with
  | zero =>
    simp only [oddCount, card_filter, sum_range_zero, pow_zero, mul_one, and_true]
    rfl
  | succ k ih =>
    rw [show c * 2^(k+1) = (c*2) * 2^k by ring, more, more]
    obtain ⟨he, ho⟩ := ih (c*2)
    change step (run k _) = step (run k x) + _ ∧ _
    rw [he, ho]
    have he2 : c * 2 * 3 ^ oddCount k x = c * 3 ^ oddCount k x * 2 := by ring
    rw [he2]
    by_cases h1 : run k x % 2 = 1
    · simp only [step, show (run k x + c * 3 ^ oddCount k x * 2) % 2 = 1 by omega,
        h1, if_true, if_false, Nat.one_ne_zero, pow_succ, ← mul_assoc]
      constructor <;> first | trivial | omega
    · have h0 : run k x % 2 = 0 := by omega
      simp only [step, show (run k x + c * 3 ^ oddCount k x * 2) % 2 = 0 by omega,
        h0, if_true, if_false, Nat.zero_ne_one, add_zero]
      constructor <;> first | trivial | omega

lemma add_one (h x : ℕ) :
    oddCount (h+1) x = oddCount h x + if run h x % 2 = 1 then 1 else 0 := by
  simp only [oddCount, card_filter, sum_range_succ]

lemma zeroRun (a : ℕ) : run a 0 = 0 ∧ oddCount a 0 = 0 := by
  induction a with
  | zero => exact ⟨rfl, by simp only [oddCount, card_filter, sum_range_zero]⟩
  | succ k ih =>
    rw [add_one, ih.1, ih.2]
    change step (run k 0) = 0 ∧ _
    rw [ih.1]
    decide

lemma oneRun (a : ℕ) :
    run a (2^a-1) + 1 = 3^a ∧ oddCount a (2^a-1) = a := by
  induction a with
  | zero => exact ⟨rfl, (zeroRun 0).2⟩
  | succ k ih =>
    have p : 0 < 2^k := by positivity
    have e : 2^(k+1)-1 = (2^k-1) + 1*2^k := by rw [pow_succ]; omega
    obtain ⟨f,g⟩ := translate k (2^k-1) 1
    rw [ih.2, one_mul (3^k)] at f
    rw [e, add_one, f, g, ih.2, pow_succ]
    change step (run k _) + 1 = _ ∧ _
    rw [f]
    have h := ih.1
    simp only [step]
    split_ifs <;> omega

def count (a m x : ℕ) :=
  ∑ i ∈ range (2^m), oddCount (a+m) (x+i*2^a)

lemma count_next (a m x : ℕ) :
    count a (m+1) x = 2 * count a m x + 2^m := by
  unfold count
  rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib, mul_sum]
  conv =>
    rhs
    rhs
    rw [show (2:ℕ)^m = ∑ _ ∈ range (2^m), (1:ℕ) by simp]
  rw [← sum_add_distrib]
  apply sum_congr
  · rfl
  intro i _
  rw [← add_assoc a m 1, show x + (2^m+i)*2^a = x+i*2^a+1*2^(a+m) by rw [pow_add]; ring]
  let y := x + i * 2^a
  obtain ⟨e, f⟩ := translate (a+m) y 1
  rw [add_one, add_one, e, f]
  have ho : Odd (3 ^ oddCount (a+m) y) := (by decide : Odd (3:ℕ)).pow
  obtain ⟨t, ht⟩ := ho
  unfold y at *
  rw [ht]
  split_ifs <;> omega

lemma count_diff (a m x y : ℕ) (hx : oddCount a x = a) (hy : oddCount a y = 0) :
    count a m x = count a m y + a * 2^m := by
  induction m with
  | zero => simp [count, hx, hy]
  | succ m ih =>
    rw [count_next, count_next, ih, pow_succ]
    ring

def peak (f : ℕ → ℕ) (x u : ℕ) := (range u).sup (fun i => f (x+i))

lemma rise (f : ℕ → ℕ) (x : ℕ) {u v : ℕ} (e : u ≤ v) :
    peak f x u ≤ peak f x v :=
  sup_mono (range_mono e)

lemma cover (f : ℕ → ℕ) (x u v : ℕ) :
    peak f x (u+v) = max (peak f x u) (peak f (x+u) v) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    by_cases e : i < u
    · exact le_max_of_le_left (Finset.le_sup (f := fun j => f (x+j)) (mem_range.mpr e))
    · rw [mem_range] at hi
      have z := Finset.le_sup (f := fun j => f (x+u+j)) (mem_range.mpr (show i-u < v by omega))
      rw [show x+u+(i-u)=x+i by omega] at z
      exact le_max_of_le_right z
  · refine max_le (rise _ _ (by omega)) ?_
    apply Finset.sup_le
    intro i hi
    rw [add_assoc]
    exact Finset.le_sup (f := fun j => f (x+j)) (mem_range.mpr (Nat.add_lt_add_left (mem_range.mp hi) u))

lemma diminishing (f : ℕ → ℕ) (x q m : ℕ) :
    peak f x ((m+2)*q) + peak f (x+q) (m*q) ≤
      peak f x ((m+1)*q) + peak f (x+q) ((m+1)*q) := by
  rw [show (m+2)*q=q+(m+1)*q by ring, show (m+1)*q=q+m*q by ring]
  rw [cover f x q, cover f x q]
  have h := rise f (x+q) (show m*q ≤ q+m*q by omega)
  omega

def spanJ (h x u : ℕ) := peak (oddCount h) x u -
  (h - peak (fun t => h - oddCount h t) x u)

lemma Jle (h x : ℕ) : oddCount h x ≤ h := by
  unfold oddCount
  exact (card_filter_le _ _).trans_eq (card_range h)

lemma span_bound (h x u : ℕ) : spanJ h x u ≤ h := by
  refine (Nat.sub_le _ _).trans ?_
  exact Finset.sup_le fun i _ => Jle _ _

lemma span_formula (h x u : ℕ) (hu : 0 < u) :
    spanJ h x u + h = peak (oddCount h) x u + peak (fun t => h - oddCount h t) x u := by
  have a := Finset.le_sup (f := fun j => oddCount h (x+j)) (mem_range.mpr hu)
  have b := Finset.le_sup (f := fun j => h - oddCount h (x+j)) (mem_range.mpr hu)
  have c : peak (fun t => h - oddCount h t) x u ≤ h := Finset.sup_le fun _ _ => Nat.sub_le _ _
  simp only [spanJ, peak] at *
  omega

lemma span_mono (h x : ℕ) {u v : ℕ} (e : u ≤ v) : spanJ h x u ≤ spanJ h x v :=
  tsub_le_tsub (rise _ _ e) (Nat.sub_le_sub_left (rise _ _ e) _)

lemma span_drop (h x q m : ℕ) (hq : 0 < q) (hm : 0 < m) :
    spanJ h x ((m+2)*q) + spanJ h (x+q) (m*q) ≤
    spanJ h x ((m+1)*q) + spanJ h (x+q) ((m+1)*q) := by
  have a := span_formula h x ((m+2)*q) (by positivity)
  have b := span_formula h (x+q) (m*q) (by positivity)
  have c := span_formula h x ((m+1)*q) (by positivity)
  have d := span_formula h (x+q) ((m+1)*q) (by positivity)
  have e := diminishing (oddCount h) x q m
  have f := diminishing (fun t => h - oddCount h t) x q m
  omega

def block (a t r k : ℕ) :=
  ∑ i ∈ range (2^t), spanJ (a+t) (r + i * 2^a) (k * 2^a)

lemma periodic (h r w : ℕ) : spanJ h (r + 2^h) w = spanJ h r w := by
  have key (i : ℕ) : oddCount h (r + 2^h + i) = oddCount h (r+i) := by
    rw [show r+2^h+i=r+i+1*2^h by omega]
    exact (translate h (r+i) 1).2
  simp only [spanJ, peak, key]

lemma block_rotate (a t r k : ℕ) :
    (∑ i ∈ range (2^t), spanJ (a+t) (r + i * 2^a + 2^a) (k * 2^a)) =
    block a t r k := by
  let f := fun i => spanJ (a+t) (r + i * 2^a) (k * 2^a)
  have endeq : f (2^t) = f 0 := by
    simp only [f, zero_mul, add_zero, ← pow_add, add_comm t a, periodic]
  have rot := Nat.add_right_cancel ((sum_range_succ' f (2^t)).symm.trans
    ((sum_range_succ f (2^t)).trans (congrArg (_ + ·) endeq)))
  simp only [f, add_mul, one_mul, ← add_assoc] at rot
  exact rot

lemma monoW (a t r : ℕ) : Monotone (block a t r) := fun _ _ e =>
  sum_le_sum fun _ _ => span_mono _ _ (Nat.mul_le_mul_right _ e)

lemma dropW (a t r m : ℕ) (hm : 0 < m) :
    block a t r (m+2) - block a t r (m+1) ≤ block a t r (m+1) - block a t r m := by
  have z := sum_le_sum (s := range (2^t)) (fun i _ =>
    span_drop (a+t) (r+i*2^a) (2^a) m (by positivity) hm)
  rw [sum_add_distrib, sum_add_distrib, block_rotate, block_rotate] at z
  change block a t r (m+2) + block a t r m ≤ block a t r (m+1) + block a t r (m+1) at z
  omega

lemma within (h x y z q : ℕ) (hy : x ≤ y) (hy' : y < x+q)
    (hz : x ≤ z) (hz' : z < x+q) :
    oddCount h z ≤ oddCount h y + spanJ h x q := by
  have a : oddCount h z ≤ peak (oddCount h) x q := by
    have p := Finset.le_sup (f := fun j => oddCount h (x+j))
      (mem_range.mpr (show z-x < q by omega))
    rwa [Nat.add_sub_of_le hz] at p
  have b : h - oddCount h y ≤ peak (fun t => h - oddCount h t) x q := by
    have p := Finset.le_sup (f := fun j => h - oddCount h (x+j))
      (mem_range.mpr (show y-x < q by omega))
    rwa [Nat.add_sub_of_le hy] at p
  unfold spanJ
  omega

lemma block_start (a t r : ℕ) (hr : r < 2^a) : a * 2^t ≤ block a t r 1 := by
  let y := if r = 0 then 0 else 2^a
  have e : oddCount a y = 0 := by
    dsimp only [y]
    split
    · exact (zeroRun a).2
    · simpa only [one_mul, zero_add, (zeroRun a).2] using (translate a 0 1).2
  have hy : r ≤ y ∧ y < r+2^a := by dsimp only [y]; split <;> omega
  have p : count a t (2^a-1) ≤ count a t y + block a t r 1 := by
    unfold count block
    rw [one_mul, ← sum_add_distrib]
    exact sum_le_sum fun i _ => within _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  rw [count_diff a t _ _ (oneRun a).2 e] at p
  omega

def delta (a t r i : ℕ) := block a t r (i+1) - block a t r i

lemma budget (a t r : ℕ) (hr : r < 2^a) :
    (∑ i ∈ range (2^t), delta a t r (i+1)) ≤ t * 2^t := by
  have ub : block a t r (2^t+1) ≤ (a+t) * 2^t := by
    unfold block
    apply le_trans (b := ∑ _ ∈ range (2^t), (a+t)) (sum_le_sum fun i _ => span_bound (a+t) (r+i*2^a) ((2^t+1)*2^a))
    simp [mul_comm]
  have lo := block_start a t r hr
  have hm : Monotone (fun i => block a t r (i+1)) := fun _ _ he =>
    monoW a t r (Nat.add_le_add_right he 1)
  unfold delta
  rw [sum_range_tsub hm, zero_add]
  rw [add_mul] at ub
  omega

lemma dyadic (g : ℕ → ℕ) (hg : ∀ i, 0 < i → g (i+1) ≤ g i) (m : ℕ) :
    (∑ k ∈ range (m+1), 2^k * g (2^k)) ≤ 2 * ∑ i ∈ range (2^m), g (i+1) := by
  have anti : Antitone (fun j => g (j+1)) := antitone_nat_of_succ_le fun i => hg _ (by omega)
  induction m with
  | zero => simp; omega
  | succ m ih =>
    rw [sum_range_succ, pow_succ, mul_two, sum_range_add _ (2^m) (2^m), mul_add]
    refine Nat.add_le_add ih ?_
    rw [← two_mul, mul_assoc]
    apply Nat.mul_le_mul_left
    have e : ∑ _ ∈ range (2^m), g (2 * 2^m) = 2^m * g (2 * 2^m) := by simp
    rw [← e]
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    have b := anti (show 2^m+i ≤ 2 * 2^m - 1 by omega)
    change g (2 * 2^m - 1 + 1) ≤ _ at b
    rwa [show 2 * 2^m - 1 + 1 = 2 * 2^m by omega] at b

lemma scales (g : ℕ → ℕ) (hg : ∀ i, 0 < i → g (i+1) ≤ g i)
    (t : ℕ) (he : (∑ i ∈ range (2^t), g (i+1)) ≤ t * 2^t)
    (c : ℝ) :
    c * (((range (t+1)).filter (fun k => (2 : ℝ)^k * g (2^k) > c * ((2^t : ℕ) : ℝ))).card : ℝ)
      ≤ 2 * (t : ℝ) := by
  let S := (range (t+1)).filter (fun k => (2 : ℝ)^k * g (2^k) > c * ((2^t : ℕ) : ℝ))
  have h := le_trans (dyadic g hg t) (Nat.mul_le_mul_left 2 he)
  have npos : 0 < ((2^t : ℕ) : ℝ) := by positivity
  apply le_of_mul_le_mul_right _ npos
  calc
    _ = ∑ _ ∈ S, c * ((2^t : ℕ) : ℝ) := by rw [sum_const, nsmul_eq_mul]; dsimp [S]; ring
    _ ≤ ∑ k ∈ S, (2 : ℝ)^k * g (2^k) := sum_le_sum fun k hk => (mem_filter.mp hk).2.le
    _ ≤ ∑ k ∈ range (t+1), (2 : ℝ)^k * g (2^k) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact_mod_cast h
end ResidueBudget

open ResidueBudget

theorem Conjectures.Collatz.ImageResidueBudget : (
by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let V : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let J : ℕ → ℕ → ℕ := fun h x => ((Finset.range h).filter (fun i => V i x % 2 = 1)).card; let U : ℕ → ℕ → ℕ → ℕ := fun h x D => (Finset.range D).sup (fun i => J h (x + i)); let L : ℕ → ℕ → ℕ → ℕ := fun h x D => h - (Finset.range D).sup (fun i => h - J h (x + i)); let R : ℕ → ℕ → ℕ → ℕ := fun h x D => U h x D - L h x D; ∀ h a r : ℕ, a ≤ h → r < 2 ^ a → (let q : ℕ := 2 ^ a; let n : ℕ := 2 ^ (h - a); let W : ℕ → ℕ := fun m => ∑ i ∈ Finset.range n, R h (r + i * q) (m * q); let G : ℕ → ℕ := fun m => W (m + 1) - W m; (∀ m : ℕ, 0 < m → G (m + 1) ≤ G m) ∧ ((∑ i ∈ Finset.range n, G (i + 1)) ≤ (h - a) * n) ∧ (∀ c : ℝ, 0 < c → c * (((Finset.range (h - a + 1)).filter (fun k => (2 : ℝ) ^ k * G (2 ^ k) > c * n)).card : ℝ) ≤ 2 * ((h - a : ℕ) : ℝ))))
) := by
  classical
  intro T V J U L R h a r ha hr q n W G
  obtain ⟨t, hta⟩ := Nat.exists_eq_add_of_le ha
  subst h
  have nt : a+t-a = t := Nat.add_sub_cancel_left a t
  have geq : G = delta a t r := by
    dsimp only [G, W, n]
    rw [nt]
    rfl
  have hg : ∀ i, 0 < i → delta a t r (i+1) ≤ delta a t r i := dropW a t r
  have hb := budget a t r hr
  rw [geq]
  simp only [n, nt]
  exact ⟨hg, hb, fun c _ => scales _ hg t hb c⟩
