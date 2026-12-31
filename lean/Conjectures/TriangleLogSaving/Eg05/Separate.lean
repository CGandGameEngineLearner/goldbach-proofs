import Conjectures.TriangleLogSaving.Eg05.Arc
import Conjectures.TriangleLogSaving.Eg05.Approx

open Finset
open scoped BigOperators Classical ComplexConjugate
noncomputable section
namespace EG05.Fourier

variable {L Q N X Y : ℕ} [NeZero L] {ι : Type*}

lemma wave_shift (t : ZMod L) {q : ℕ} (hq : addOrderOf t ∣ q) (a : ℕ) (b : ℤ) :
    wave t ((a:ℤ)*b) = wave t (((a % q:ℕ):ℤ)*b) := by
  have he : (a:ZMod L) = ↑(a % q)+(q:ZMod L)*↑(a/q) :=
    by exact_mod_cast (congrArg (Nat.cast : ℕ → ZMod L) (Nat.mod_add_div a q)).symm
  rw [← scale_wave,← scale_wave,Int.cast_natCast,Int.cast_natCast,he,add_mul,
    mul_right_comm (q:ZMod L),order_test.mp hq,zero_mul,add_zero]

lemma wave_slow {z b : ℤ} (hz : z.natAbs*N ≤ L) (hN : 0 < N) (hb : b.natAbs ≤ Y) :
    ‖wave (z:ZMod L) b - 1‖ ≤ 8*(Y:ℝ)/N := by
  rw [wave, ← Int.cast_mul]
  apply le_trans (Approx.chord_upper (P:=L) (b*z))
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos _
  rw [div_le_div_iff₀ hl (by positivity),← Int.cast_abs, ← Int.natCast_natAbs,Int.natAbs_mul]
  push_cast
  have hb' : (b.natAbs:ℝ) ≤ Y := by exact_mod_cast hb
  have hz' : (z.natAbs:ℝ)*N ≤ L := by exact_mod_cast hz
  simp only [Nat.cast_natAbs,Int.cast_abs] at hb' hz'
  nlinarith only [mul_le_mul hb' hz' (by positivity) (by positivity)]

lemma wave_telescope (t : ZMod L) (a : ℕ) (b : ℤ) (ha : a ≤ X) :
    wave t ((a:ℤ)*b) = 1 + ∑ j ∈ range X, (if j < a then (1:ℂ) else 0) *
      (wave t ((j:ℤ)*b) * (wave t b - 1)) := by
  have he : (range X).filter (fun j => j < a) = range a := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  have hi (j : ℕ) : wave t ((j:ℤ)*b) * (wave t b-1) =
      wave t ((↑(j+1:ℕ):ℤ)*b) - wave t ((j:ℤ)*b) := by
    rw [Nat.cast_succ,add_mul,one_mul,wave_add,mul_sub,mul_one]
  simp_rw [ite_mul,one_mul,zero_mul]
  rw [← sum_filter,he]
  simp_rw [hi]
  rw [sum_range_sub (fun j : ℕ => wave t ((j:ℤ)*b))]
  simp

def Separated (S : Finset ι) (f : ι → ℂ) (a : ι → ℕ) (b : ι → ℤ) (C : ℝ) : Prop :=
  ∀ (x : ℕ → ℂ) (y : ℤ → ℂ) (B : ℝ), 0 ≤ B →
    (∀ i ∈ S, ‖x (a i)‖ ≤ 1) → (∀ i ∈ S, ‖y (b i)‖ ≤ B) →
      ‖∑ i ∈ S, f i * x (a i) * y (b i)‖ ≤ C*B

variable {S : Finset ι} {f : ι → ℂ} {a : ι → ℕ} {b : ι → ℤ} {C : ℝ}

lemma separate_slow (hf : Separated S f a b C) {z : ℤ}
    (hz : z.natAbs*N ≤ L) (hN : 0 < N)
    (ha : ∀ i ∈ S, a i ≤ X) (hb : ∀ i ∈ S, (b i).natAbs ≤ Y) :
    ‖∑ i ∈ S, f i * wave (z:ZMod L) ((a i:ℤ)*b i)‖ ≤ C * (1 + X * (8*(Y:ℝ)/N)) := by
  let t := (z:ZMod L)
  let u (j r : ℕ) := if j < r then (1:ℂ) else 0
  let v (j : ℕ) (s : ℤ) := wave t ((j:ℤ)*s)*(wave t s-1)
  have he : ∑ i ∈ S, f i * wave t ((a i:ℤ)*b i) =
      (∑ i ∈ S, f i) + ∑ j ∈ range X, ∑ i ∈ S, f i * u j (a i) * v j (b i) := by
    rw [sum_comm (s:=range X),← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [wave_telescope t _ _ (ha _ hi),mul_add,mul_one,mul_sum]
    simp only [u,v,mul_assoc]
  have h0 : ‖∑ i ∈ S, f i‖ ≤ C :=
    by simpa using (hf (fun _ => 1) (fun _ => 1) 1 zero_le_one
      (fun _ _ => le_of_eq norm_one) (fun _ _ => le_of_eq norm_one))
  have hj (j : ℕ) : ‖∑ i ∈ S, f i * u j (a i) * v j (b i)‖ ≤ C*(8*(Y:ℝ)/N) := by
    apply hf _ _ _ (by positivity)
    · intro i _
      unfold u
      split <;> simp
    · intro i hi
      rw [show v j (b i) = wave t _ * _ from rfl,norm_mul,norm_wave,one_mul]
      exact wave_slow hz hN (hb _ hi)
  rw [he]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add h0 ((norm_sum_le _ _).trans (sum_le_sum fun j _ => hj j))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  ring

lemma separate_major (hf : Separated S f a b C) (hc : 0 ≤ C)
    {t : ZMod L} (ht : Major Q N t) (hN : 0 < N)
    (ha : ∀ i ∈ S, a i ≤ X) (hb : ∀ i ∈ S, (b i).natAbs ≤ Y) :
    ‖∑ i ∈ S, f i * wave t ((a i:ℤ)*b i)‖ ≤ Q * (C * (1 + X * (8*(Y:ℝ)/N))) := by
  obtain ⟨u,hu,z,hz,rfl⟩ := ht
  let q := addOrderOf u
  let r (i : ι) := a i % q
  have hm (i) (_ : i ∈ S) : r i ∈ range q := mem_range.mpr (Nat.mod_lt _ (addOrderOf_pos _))
  let g (j : ℕ) (i : ι) := f i * wave u ((j:ℤ)*b i)
  let U (j) := S.filter fun i => r i = j
  have hsep (j) : Separated (U j) (g j) a b C := by
    intro x y B hB hx hy
    let x' (s) := if s % q = j then x s else 0
    let y' (v : ℤ) := if ‖y v‖ ≤ B then wave u ((j:ℤ)*v) * y v else 0
    have e : ∑ i ∈ U j, g j i*x (a i)*y (b i) = ∑ i ∈ S, f i*x' (a i)*y' (b i) := by
      rw [show U j = S.filter _ from rfl, sum_filter]
      refine sum_congr rfl fun i hi => ?_
      unfold x' y' g r
      split_ifs with h h'
      · ring
      · exact (h' (hy i (mem_filter.mpr ⟨hi,h⟩))).elim
      · ring
      · ring
    rw [e]
    apply hf x' y' B hB
    · intro i hi
      unfold x'
      split
      · exact hx i (mem_filter.mpr ⟨hi,by assumption⟩)
      · simp
    · intro i hi
      unfold y'
      split
      · rwa [norm_mul,norm_wave,one_mul]
      · simpa using hB
  rw [← sum_fiberwise_of_maps_to hm]
  apply (norm_sum_le _ _).trans
  have h (j : ℕ) : ‖∑ i ∈ U j, f i * wave (u+(z:ZMod L)) ((a i:ℤ)*b i)‖ ≤
      C * (1 + X * (8*(Y:ℝ)/N)) := by
    refine le_trans (le_of_eq ?_) (separate_slow (hsep j) hz hN
      (fun i hi => ha i (mem_filter.mp hi).1) (fun i hi => hb i (mem_filter.mp hi).1))
    apply congrArg (fun a : ℂ => ‖a‖)
    apply sum_congr rfl
    intro i hi
    rw [add_wave,wave_shift _ (dvd_refl q),show a i % q = j from (mem_filter.mp hi).2]
    exact (mul_assoc _ _ _).symm
  refine (sum_le_sum fun j _ => h j).trans ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity)

end EG05.Fourier
end
