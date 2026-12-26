import Conjectures.TriangleLogSaving.Oz05.OGProto

/- The argument for packed nonvanishing uses the verified Oz04 theorem
   of the same name. The lane count, bounds and set of exceptions change
   here because the actual support is partitioned into tied classes. -/
namespace OZG
open Finset RowZ0.Gale

structure Packed (f : ℕ → V) (p : V) : Prop where
  bound : ∀ i < 184, ∀ k : Fin 5, |(f i).get k| ≤ (2:ℤ)^34
  fields : ∀ k : Fin 5, p.get k = ∑ i ∈ range 184, (f i).get k * (2:ℤ)^(192*i)

variable {f : ℕ → V} {p : V} {e : ℕ}

theorem Packed.dot_total (h : Packed f p) (n : V) :
    dot n p = ∑ i ∈ range 184, dot n (f i) * (2:ℤ)^(192*i) := by
  simp only [dot_sum,h.fields,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem Packed.fits (h : Packed f p) (n : V) (hs : small n (2^150) = true)
    {i : ℕ} (hi : i < 184) : |dot n (f i)| < (2:ℤ)^191 := by
  rw [dot_sum]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  have ub (k : Fin 5) : |n.get k * (f i).get k| ≤ ((2^150:ℕ):ℤ) * (2:ℤ)^34 := by
    rw [abs_mul]
    exact mul_le_mul (scalar n hs k) (h.bound i hi k) (abs_nonneg _) (by positivity)
  refine (sum_le_sum (fun k _ => ub k)).trans_lt ?_
  norm_num

lemma exc_false {s : List ℕ} (hn : e ∉ s) :
    (omitBits s).testBit (192*e+191) = false := by
  induction s with
  | nil => simp [omitBits]
  | cons i t ih =>
    rw [List.mem_cons,not_or] at hn
    simp [omitBits,Nat.testBit_or,Nat.testBit_two_pow,Ne.symm hn.1,ih hn.2]

theorem Packed.detect (h : Packed f p) {a b c d : List ℕ} (he : e < 184)
    (ha : e ∉ a) (hb : e ∉ b) (hc : e ∉ c) (hd : e ∉ d)
    (test : scout f p a b c d = true) : dot (orth f a b c d) (f e) ≠ 0 := by
  unfold scout at test
  dsimp only at test
  rw [Bool.and_eq_true] at test
  let n := orth f a b c d
  apply RowZ0.packed_nonzero (n := 184) (fun i => dot n (f i)) wideR wideM wideT
    ((wideT:ℤ) + dot n p).toNat (omitBits a ||| omitBits b ||| omitBits c ||| omitBits d)
    (RowZ0.packed_R _) rfl rfl ?_ (fun _ hi => h.fits n test.1 hi) (eq_of_beq test.2)
    e he
  · simp only [Nat.testBit_or,exc_false ha,exc_false hb,exc_false hc,exc_false hd]
    rfl
  · rw [h.dot_total]

lemma acc_eq (a : ℕ → ℤ) (n : ℕ) :
    acc a n = ∑ i ∈ range n, a i * (2:ℤ)^(192*i) := by
  induction n with
  | zero => simp [acc]
  | succ n ih => rw [acc,ih,sum_range_succ]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
private theorem exactV : ∀ b ∈ range 3, ∀ k : Fin 5,
    (totalV b).get k = acc (fun i => (base b i).get k) 184 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem smallV : ∀ b ∈ range 3, ∀ i ∈ range 184, small (base b i) (2^29) = true := by
  decide +kernel

theorem base_packed {b : ℕ} (hb : b ∈ range 3) : Packed (base b) (totalV b) where
  bound := by
    intro i hi k
    exact (scalar _ (smallV _ hb _ (mem_range.mpr hi)) k).trans (by norm_num)
  fields := fun k => (exactV b hb k).trans (acc_eq _ _)

end OZG
