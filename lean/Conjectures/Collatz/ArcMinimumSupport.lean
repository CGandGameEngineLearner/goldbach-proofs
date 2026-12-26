import Mathlib

/-!
# Residues carrying comparable running minima

The motivating question is L-collatz-arc-short-drop. The estimate
below controls a union over all heights. It does not bound the
largest height of an exception.

The finite parity distribution is classical. Compare Terras,
Acta Arithmetica 30 (1976), Theorems 1.1 and 1.2 and Corollary 1.3,
and Everett, Advances in Mathematics 25 (1977), Theorems 1 and 2.
We derive the needed counting statements and all estimates here.
-/

namespace ArcScale

open Finset

def jump (v : ℕ) := if v % 2=0 then v/2 else (3*v+1)/2

def wt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, v => wt n (jump v) + v % 2

theorem wt_add (m n v : ℕ) :
    wt (m+n) v = wt m v + wt n (jump^[m] v) := by
  induction m generalizing v with
  | zero => simp [wt]
  | succ m ih =>
    rw [Nat.succ_add, wt, wt, ih, Function.iterate_succ_apply]
    omega

theorem high (n v : ℕ) :
    2^n * jump^[n] v ≤ 3^(wt n v) * (v+2^n) := by
  induction n generalizing v with
  | zero => simp [wt]
  | succ n ih =>
    rw [Function.iterate_succ_apply, wt, pow_succ, pow_add]
    have p : 0 < 2^n := by positivity
    have h := ih (jump v)
    rcases (show v % 2=0 ∨ v % 2=1 by omega) with he|ho
    · rw [he, pow_zero, mul_one]
      have eq : 2*jump v = v := by unfold jump; split <;> omega
      nlinarith only [h, congrArg (fun t => 3^(wt n (jump v))*t) eq]
    · rw [ho, pow_one]
      have eq : 2*jump v = 3*v+1 := by unfold jump; split <;> omega
      nlinarith only [h, congrArg (fun t => 3^(wt n (jump v))*t) eq,
        Nat.mul_le_mul_left (3^(wt n (jump v))) (show 1 ≤ 4*2^n by omega)]

theorem jump_lift (n v q : ℕ) :
    wt n (v+2^n*q) = wt n v ∧
    jump^[n] (v+2^n*q) = jump^[n] v + 3^(wt n v)*q := by
  induction n generalizing v q with
  | zero => simp [wt]
  | succ n ih =>
    have par : (v+2^(n+1)*q) % 2 = v % 2 := by rw [pow_succ',mul_assoc]; omega
    have step : jump (v+2^(n+1)*q) = jump v + 2^n*(3^(v % 2)*q) := by
      unfold jump
      rw [par]
      split
      · rename_i he
        rw [he,pow_zero,one_mul,pow_succ',mul_assoc]
        omega
      · have ho : v % 2=1 := by omega
        rw [ho,pow_one,pow_succ',mul_assoc,← mul_assoc (2^n),mul_comm (2^n) 3,
          mul_assoc 3]
        omega
    rw [wt,wt,Function.iterate_succ_apply,Function.iterate_succ_apply,par,step,
      (ih _ _).1, (ih _ _).2,pow_add,mul_assoc]
    simp


/-- Returns to a running minimum of comparable size. Up to time n we ask
for a drop bounded linearly in the elapsed time. Longer returns may have
an arbitrary drop within the ratio constraint. -/
def Slow (k B n v : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (∀ j ≤ m, jump^[m] v ≤ jump^[j] v) ∧
    v ≤ (k+1) * jump^[m] v ∧ (m < n → v ≤ jump^[m] v + k * B * m)

theorem Slow.mono {v n N k B : ℕ} (h : Slow k B N v) (hn : n ≤ N) : Slow k B n v := by
  obtain ⟨m,hm,low,hr,hd⟩ := h
  exact ⟨m,hm,low,hr,fun lt => hd (lt.trans_le hn)⟩

theorem step_formula (v : ℕ) :
    2 * jump v = 3^(v % 2)*v + v % 2 := by
  unfold jump
  rcases (show v % 2=0 ∨ v % 2=1 by omega) with e|e <;> rw [e] <;> norm_num <;> omega

/-- At a running minimum the affine offset is at most the elapsed time.
Every suffix multiplier is at most one. -/
theorem minimum_bounds (m v : ℕ) (pos : 0 < jump^[m] v)
    (low : ∀ j ≤ m, jump^[m] v ≤ jump^[j] v) :
    3^(wt m v) * v ≤ 2^m * jump^[m] v ∧
    2^m * jump^[m] v ≤ 3^(wt m v) * v + m * 2^m ∧
    3^(wt m v) ≤ 2^m := by
  have both : 3^(wt m v) * v ≤ 2^m * jump^[m] v ∧
      2^m * jump^[m] v ≤ 3^(wt m v) * v + m * 2^m := by
    induction m generalizing v with
    | zero => simp [wt]
    | succ m ih =>
      rw [Function.iterate_succ_apply] at pos
      have tail (j) (hj : j ≤ m) : jump^[m] (jump v) ≤ jump^[j] (jump v) := by
        simpa only [Function.iterate_succ_apply] using low (j+1) (by omega)
      obtain ⟨a,b⟩ := ih (jump v) pos tail
      have hy : jump^[m] (jump v) ≤ jump v := tail 0 (Nat.zero_le _)
      have mult := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hy).trans a) pos
      have carry := Nat.mul_le_mul mult (show v % 2 ≤ 1 by omega)
      have eq := congrArg (fun z => 3^(wt m (jump v))*z) (step_formula v)
      rw [wt,Function.iterate_succ_apply,pow_succ,pow_add]
      constructor
      · nlinarith only [a,eq,Nat.zero_le (3^(wt m (jump v))*(v % 2))]
      · nlinarith only [b,eq,carry,Nat.zero_le (2^m)]
  have start : jump^[m] v ≤ v := low 0 (Nat.zero_le _)
  exact ⟨both.1,both.2,Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ start).trans both.1) pos⟩

theorem short_window {m v k : ℕ} (hm : 0 < m)
    (low : ∀ j ≤ m, jump^[m] v ≤ jump^[j] v)
    (py : 0 < jump^[m] v) (hd : v ≤ jump^[m] v + k*m) :
    v ≤ (k+1)*m*(2 * 3^(wt m v)) := by
  obtain ⟨_,up,h⟩ := minimum_bounds m v py low
  have ne : 3^(wt m v) ≠ 2^m := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    intro e
    have odd : 3^(wt (j+1) v) % 2=1 := by rw [Nat.pow_mod]; simp
    rw [e,pow_succ] at odd
    omega
  let g := 2^m - 3^(wt m v)
  have ge : 3^(wt m v) + g = 2^m := Nat.add_sub_of_le h
  have pg : 0 < g := Nat.sub_pos_of_lt (lt_of_le_of_ne h ne)
  have t : v*g ≤ (k+1)*m * 2^m := by
    nlinarith only [up,Nat.mul_le_mul_left (2^m) hd,congrArg (fun z => v*z) ge]
  have ratio : 2^m ≤ 2 * 3^(wt m v) * g := by
    have a := Nat.mul_le_mul_left (3^(wt m v)) (show 1 ≤ g from pg)
    have b := Nat.mul_le_mul_right g (show 1 ≤ 3^(wt m v) by exact Nat.one_le_pow _ _ (by decide))
    nlinarith only [ge,a,b]
  apply Nat.le_of_mul_le_mul_right _ pg
  rw [mul_assoc ((k+1)*m)]
  exact t.trans (Nat.mul_le_mul_left _ ratio)

theorem Slow.heavy {k v B n : ℕ} (h : Slow k B n v) (hb : 0 < B) (ht : B*2^n ≤ v) :
    2^n ≤ (k+1)*(2*n+3)*3^(wt n v) := by
  obtain ⟨m,hm,low,hr,hd⟩ := h
  have hn : 2^n ≤ v := (Nat.le_mul_of_pos_left _ hb).trans ht
  have hp : 0 < v := (show 0 < 2^n by positivity).trans_le hn
  rcases le_or_gt n m with hnm|hmn
  · have kx := hr.trans (Nat.mul_le_mul_left (k+1) (low n hnm))
    have top := (Nat.mul_le_mul_left (2^n) kx)
    have p := Nat.mul_le_mul_left (k+1) (high n v)
    have b := Nat.mul_le_mul_left ((k+1)*3^(wt n v)) hn
    apply Nat.le_of_mul_le_mul_right _ hp
    nlinarith only [top,p,b,Nat.zero_le ((k+1)*3^(wt n v)*v),
      Nat.zero_le ((k+1)*n*3^(wt n v)*v)]
  · have py : 0 < jump^[m] v := Nat.pos_of_mul_pos_left (hp.trans_le hr)
    have small := short_window hm low py (hd hmn)
    have w : wt m v ≤ wt n v := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hmn.le
      rw [wt_add]; omega
    apply Nat.le_of_mul_le_mul_left _ hb
    apply (ht.trans small).trans
    have e : k * B + 1 ≤ B * (k + 1) := by rw [mul_add, mul_one,mul_comm B]; omega
    calc
      _ = ((k * B + 1) * (2 * m)) * 3^(wt m v) := by ring
      _ ≤ (B * (k + 1) * (2 * n + 3)) * 3^(wt n v) :=
        Nat.mul_le_mul (Nat.mul_le_mul e (by omega)) (Nat.pow_le_pow_right (by decide) w)
      _ = _ := by ring

/-- The two representatives over each initial segment have complementary next parities. -/
theorem weight_pair (z : ℝ) (n v : ℕ) :
    z^(wt (n+1) v) + z^(wt (n+1) (2^n+v)) = z^(wt n v)*(1+z) := by
  obtain ⟨w,j⟩ := jump_lift n v 1
  simp only [mul_one] at w j
  rw [add_comm (2^n), wt_add, wt_add,w,j]
  have odd : 3^(wt n v) % 2=1 := by rw [Nat.pow_mod]; simp
  simp only [wt,zero_add,pow_add]
  rcases (show (jump^[n] v) % 2=0 ∨ (jump^[n] v) % 2=1 by omega) with e|e
  · rw [e,show (jump^[n] v+3^(wt n v)) % 2=1 by omega]
    ring
  · rw [e,show (jump^[n] v+3^(wt n v)) % 2=0 by omega]
    ring

theorem moment (z : ℝ) (n : ℕ) :
    (∑ v ∈ range (2^n), z^(wt n v)) = (1+z)^n := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [pow_succ 2, mul_two, sum_range_add, ← sum_add_distrib, pow_succ, ← ih, sum_mul]
    exact sum_congr rfl fun v _ => weight_pair z n v

theorem block_moment (z : ℝ) (n s : ℕ) :
    (∑ v ∈ Ico s (s+2^n), z^(wt n v)) = (1+z)^n := by
  induction s with
  | zero => simpa [sum_Ico_eq_sum_range] using moment z n
  | succ s ih =>
    have h : s < s+2^n := Nat.lt_add_of_pos_right (by positivity)
    have e := (jump_lift n s 1).1
    rw [mul_one] at e
    rw [Nat.succ_add, sum_Ico_succ_top (show s+1 ≤ s+2^n from h),e]
    rw [add_comm _ (z^wt n s)]
    rw [sum_eq_sum_Ico_succ_bot h] at ih
    exact ih

open Real

noncomputable def rate := (1+√3)/√2

theorem block_upper (s n k : ℕ) (S : Finset ℕ) (sub : S ⊆ Ico s (s+2^n))
    (req : ∀ v ∈ S, 2^n ≤ (k+1)*(2*n+3)*3^(wt n v)) :
    ((S).card : ℝ) ≤ √((k+1)*(2*n+3))*rate^n := by
  classical
  have lower (v) (hv : v ∈ S) :
      (√2)^n ≤ √((k+1)*(2*n+3))*(√3)^(wt n v) := by
    have e := req v hv
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, pow_right_comm (√2),
      pow_right_comm (√3), Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by norm_num)]
    exact_mod_cast e
  rw [rate, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _v ∈ S, (√2)^n := by simp
    _ ≤ ∑ v ∈ S, √((k+1)*(2*n+3))*(√3)^(wt n v) := sum_le_sum lower
    _ ≤ ∑ v ∈ Ico s (s+2^n), √((k+1)*(2*n+3))*(√3)^(wt n v) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = _ := by rw [← mul_sum,block_moment]

private noncomputable def base : ℝ := 1931872/1000000

private theorem smaller : base^20 ≤ (2:ℝ)^19 := by norm_num [base]

private theorem absorb (n : ℕ) : √(2*n+3)*rate^n ≤ 320*base^n := by
  have h : rate ≤ 1931852/1000000 := by
    have sp := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have h3 : √3 ≤ 1732051 / 1000000 := by
      rw [← sq_le_sq₀ (by positivity) (by positivity),sp]
      norm_num
    rw [rate, ← sq_le_sq₀ (by positivity) (by positivity),div_pow,
      Real.sq_sqrt (by norm_num),div_le_iff₀ (by norm_num)]
    nlinarith only [sp,h3]
  have p : √(2*n+3) ≤ 320*(1+1/100000)^n := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),Real.sq_sqrt (by positivity),
      mul_pow,←pow_mul]
    have w := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/100000) (n*2)
    push_cast at w
    nlinarith only [w, Nat.cast_nonneg (α:=ℝ) n]
  have r : 0 ≤ rate := by unfold rate; positivity
  calc
    _ ≤ 320*(1+1/100000)^n*(1931852/1000000)^n :=
      mul_le_mul p (pow_le_pow_left₀ r h _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc,← mul_pow]
      gcongr
      norm_num [base]


private theorem heavy_count (s n k : ℕ) (S : Finset ℕ) (sub : S ⊆ Ico s (s+2^n))
    (req : ∀ v ∈ S, 2^n ≤ (k+1)*(2*n+3)*3^(wt n v)) :
    (S.card : ℝ) ≤ √(k+1) * (320*base^n) := by
  apply (block_upper s n k S sub req).trans
  rw [Real.sqrt_mul (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (absorb _) (by positivity)

/-- A whole number of periods of the initial segment law. -/
private theorem many_blocks (n k B s : ℕ) :
    (by classical exact (((Ico s (s+B*2^n)).filter
      (fun v => 2^n ≤ (k+1)*(2*n+3)*3^(wt n v))).card : ℝ) : ℝ)
        ≤ (B:ℝ) * (√(k+1) * (320*base^n)) := by
  classical
  let q := fun v => 2^n ≤ (k+1)*(2*n+3)*3^(wt n v)
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.succ_mul B (2^n),← add_assoc s,← Ico_union_Ico_eq_Ico
      (Nat.le_add_right s (B*2^n)) (Nat.le_add_right (s+B*2^n) (2^n)),filter_union]
    have cr := card_union_le ((Ico s (s+B*2^n)).filter q)
      ((Ico (s+B*2^n) (s+B*2^n+2^n)).filter q)
    have c := Nat.cast_le (α:=ℝ) |>.mpr cr
    rw [Nat.cast_add] at c
    apply c.trans
    rw [Nat.cast_succ,add_mul (B:ℝ),one_mul]
    exact add_le_add ih (heavy_count _ n k _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))

noncomputable def candidates (k B n : ℕ) : Finset ℕ := by
  classical
  exact (Ico 0 (B * 2^n)).filter (Slow k B n)

theorem interval_bound (k B n : ℕ) (hb : 0 < B) :
    ((candidates k B n).card : ℝ) ≤ (B:ℝ) * (√(k+1) * (384*base^n)) := by
  classical
  induction n with
  | zero =>
    have h : (candidates k B 0).card ≤ B := by
      apply le_trans (card_le_card (filter_subset (Slow k B 0) _))
      simp
    have h1 : (1:ℝ) ≤ √(k+1) := by
      rw [← sq_le_sq₀ (by norm_num) (by positivity),Real.sq_sqrt (by positivity)]
      simp
    apply (show ((candidates k B 0).card : ℝ) ≤ B by exact_mod_cast h).trans
    apply le_mul_of_one_le_right (by positivity)
    rw [pow_zero,mul_one]
    linarith only [h1]
  | succ n ih =>
    let S := (Ico (B*2^n) (B*2^n+B*2^n)).filter
      (fun v => 2^n ≤ (k+1)*(2*n+3)*3^(wt n v))
    have cut : candidates k B (n+1) ⊆ candidates k B n ∪ S := by
      intro v hv
      obtain ⟨mem,h⟩ := mem_filter.mp hv
      have hi := (mem_Ico.mp mem).2
      rw [pow_succ,← mul_assoc,mul_two] at hi
      have old := h.mono (Nat.le_succ n)
      rcases lt_or_ge v (B*2^n) with lt|ge
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,lt⟩,old⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨ge,hi⟩,old.heavy hb ge⟩)
    have cr := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card cut).trans (card_union_le _ _))
    rw [Nat.cast_add] at cr
    apply cr.trans
    apply (add_le_add ih (many_blocks n k B (B*2^n))).trans
    rw [← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [←add_mul,pow_succ base,mul_comm (base^n),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [base]) (by unfold base; positivity)

/-- Classes with an early small drop or a late comparable minimum,
with the union taken over all heights before counting. -/
noncomputable def footprint (k B n : ℕ) : Finset ℕ := by
  classical
  exact (range (B * 2^n)).filter (fun r => ∃ v, Slow k B n v ∧ v % (B * 2^n) = r)

theorem Slow.residue {k B n v : ℕ} (h : Slow k B n v) (hb : 0 < B) :
    v % (B*2^n) ∈ footprint k B n := by
  classical
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),v,h,rfl⟩

theorem footprint_size (k B n : ℕ) (hb : 0 < B) :
    ((footprint k B n).card : ℝ) ≤ (B:ℝ) * (√(k+1) * (704*base^n)) := by
  classical
  let S := (Ico 0 (0+B*2^n)).filter (fun r => 2^n ≤ (k+1)*(2*n+3)*3^(wt n r))
  have inc : footprint k B n ⊆ candidates k B n ∪ S := by
    intro r hr
    obtain ⟨rr,v,hv,rfl⟩ := mem_filter.mp hr
    rcases lt_or_ge v (B*2^n) with small|big
    · rw [Nat.mod_eq_of_lt small]
      exact mem_union_left _ (mem_filter.mpr ⟨by simpa using small,hv⟩)
    · apply mem_union_right
      have w := (jump_lift n (v % (B*2^n)) (B*(v/(B*2^n)))).1
      rw [← mul_assoc,mul_comm (2^n) B,Nat.mod_add_div] at w
      exact mem_filter.mpr ⟨by simpa using mem_range.mp rr,by rw [← w]; exact hv.heavy hb big⟩
  have count := (card_le_card inc).trans (card_union_le _ _)
  have cr : ((footprint k B n).card : ℝ) ≤ (candidates k B n).card + (S.card : ℝ) :=
    by exact_mod_cast count
  apply cr.trans
  apply (add_le_add (interval_bound k B n hb) (many_blocks n k B 0)).trans
  exact le_of_eq (by ring)

theorem footprint_bound (k B n : ℕ) (hb : 0 < B) :
    (footprint k B n).card ^ 20 ≤ B^20 * ((k+1)^10 * 704^20 * (2^n)^19) := by
  suffices ((footprint k B n).card : ℝ)^20 ≤
      (B:ℝ)^20 * (((k:ℝ)+1)^10 * 704^20 * ((2:ℝ)^n)^19) by exact_mod_cast this
  apply le_trans (pow_le_pow_left₀ (by positivity) (footprint_size k B n hb) 20)
  rw [mul_pow (B:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = ((k:ℝ)+1)^10 * 704^20 * (base^20)^n := by
      rw [mul_pow,mul_pow,← mul_assoc,pow_right_comm base,
        show (√((k:ℝ)+1))^20 = ((k:ℝ)+1)^10 by
          rw [show (20:ℕ) = 2*10 by rfl,pow_mul,Real.sq_sqrt (by positivity)]]
    _ ≤ ((k:ℝ)+1)^10 * 704^20 * ((2:ℝ)^19)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold base; positivity) smaller _) (by positivity)
    _ = _ := by rw [pow_right_comm (2:ℝ)]

theorem footprint_density (k B n : ℕ) (hb : 0 < B) :
    (footprint k B n).card ^ 20 * 2^n ≤ (k+1)^10 * (704 * (B * 2^n))^20 := by
  apply le_trans (Nat.mul_le_mul_right _ (footprint_bound k B n hb))
  rw [mul_assoc, mul_assoc ((k+1)^10 * 704^20),← pow_succ,mul_pow 704,mul_pow B]
  rw [mul_assoc ((k+1)^10),mul_left_comm (B^20) ((k+1)^10),mul_left_comm (B^20) (704^20)]

end ArcScale

theorem Conjectures.Collatz.ArcMinimumSupport : (by
  classical
  let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  exact
    ∀ (k B n : ℕ), 0 < B →
      let M := B * 2^n
      let eligible := fun (v : ℕ) => ∃ m : ℕ, 0 < m ∧
        (∀ j ≤ m, T^[m] v ≤ T^[j] v) ∧ v ≤ (k+1) * T^[m] v ∧
        (m < n → v ≤ T^[m] v + k * B * m)
      ((Finset.range M).filter (fun r => ∃ v, eligible v ∧ v % M = r)).card ^ 20 * 2^n ≤
        (k+1)^10 * (704 * M)^20) := by
  exact ArcScale.footprint_density
