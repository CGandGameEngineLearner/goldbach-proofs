import AnchorGroups

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace ButheAnchor.Seven

abbrev A : ℕ := 1000000000000
abbrev R : ℕ := 1000000

private theorem fiber {n q d : ℕ} (hq : 0<q) (hd : d ∈ Ioc (n/(q+1)) (n/q)) :
    n/d=q := by
  obtain ⟨l,r⟩ := mem_Ioc.mp hd
  have pos : 0<d := lt_of_le_of_lt (Nat.zero_le _) l
  apply Nat.le_antisymm
  · have hh := (Nat.div_lt_iff_lt_mul (by omega : 0<q+1)).mp l
    have := (Nat.div_lt_iff_lt_mul pos).mpr (show n<(q+1)*d by simpa [Nat.mul_comm] using hh)
    omega
  · apply (Nat.le_div_iff_mul_le pos).mpr
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hq).mp r

private theorem single_fiber (n q : ℕ) (hq : 0<q) :
    (∑ d ∈ Ioc (n/(q+1)) (n/q), (μ d:ℝ)*Real.log (n/d).factorial) =
    ((mertens (n/q)-mertens (n/(q+1)):ℤ):ℝ)*Real.log q.factorial := by
  have h : (∑ d ∈ Ioc (n/(q+1)) (n/q), μ d)=mertens (n/q)-mertens (n/(q+1)) := by
    unfold mertens
    rw [←sum_Ioc_consecutive (fun d => μ d) (Nat.zero_le _)
      (show n/(q+1)≤n/q from Nat.div_le_div_left (by omega) hq)]
    ring
  rw [←h,Int.cast_sum,sum_mul]
  exact sum_congr rfl fun d hd => by rw [fiber hq hd]

theorem grouped_tail (n k : ℕ) :
    (∑ d ∈ Ioc (n/(k+1)) n, (μ d:ℝ)*Real.log (n/d).factorial) =
    ∑ j ∈ range k, ((mertens (n/(j+1))-mertens (n/(j+2)):ℤ):ℝ)*Real.log (j+1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,←ih,←single_fiber n (k+1) (by omega)]
    symm
    rw [add_comm]
    exact sum_Ioc_consecutive _ (show n/((k+1)+1)≤n/(k+1) from
      Nat.div_le_div_left (by omega) (by omega)) (Nat.div_le_self ..)

def arg (j : ℕ) := if j<R then A/(j+1) else j-R+1
noncomputable def coeff (j : ℕ) : ℤ :=
  if j<R then μ (j+1) else mertens (A/(j-R+1))-mertens (A/(j-R+2))

theorem arg_bounds {i : ℕ} (h : i<1999999) : 0<arg i ∧ arg i<2^40 := by
  unfold arg
  split_ifs with c
  · have p := Nat.div_pos (show i+1 ≤ A by dsimp [A,R] at *; omega) (by omega)
    have b := Nat.div_le_self A (i+1)
    exact ⟨p,b.trans_lt (by decide)⟩
  · dsimp [R]; omega

private theorem ioc_from_zero (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Ioc 0 n, f i = ∑ j ∈ range n, f (j+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Ioc_succ_top (Nat.zero_le n),sum_range_succ,ih]

theorem exact_anchor_sum :
    Chebyshev.psi (A:ℝ) = ∑ j ∈ range 1999999, (coeff j:ℝ)*Real.log (arg j).factorial := by
  rw [psi_via_factorials]
  rw [←sum_Ioc_consecutive (fun d => (μ d:ℝ)*Real.log (A/d).factorial) (Nat.zero_le R)
    (show R≤A by decide)]
  have tail := grouped_tail A 999999
  change (∑ d ∈ Ioc R A, (μ d:ℝ)*Real.log (A/d).factorial) = _ at tail
  have add (f : ℕ → ℝ) : (∑ i ∈ range 1999999, f i) =
    (∑ i ∈ range R, f i) + ∑ i ∈ range 999999, f (R+i) := sum_range_add f R 999999
  rw [tail,add]
  apply congrArg₂ (·+·)
  · rw [ioc_from_zero]
    apply sum_congr rfl
    intro i hi; have h := mem_range.mp hi
    simp [arg,coeff,h]
  · apply sum_congr rfl
    intro j _
    simp [arg,coeff,Nat.add_comm R j]

end ButheAnchor.Seven
