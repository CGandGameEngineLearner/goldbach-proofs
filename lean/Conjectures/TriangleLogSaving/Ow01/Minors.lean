import Conjectures.TriangleLogSaving.Ow01.Triangles
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open Finset

private def ouOnes : ℕ := (2^(144*184)-1) / (2^144-1)

private def ouMarker : ℕ := ouOnes <<< 142

def ouDet (r s t a b c : ℕ) : ℤ :=
  ouK r a * (ouK s b * ouK t c - ouK s c * ouK t b) +
  ouK r b * (ouK s c * ouK t a - ouK s a * ouK t c) +
  ouK r c * (ouK s a * ouK t b - ouK s b * ouK t a)

private def ouDigits (x y z w h : ℤ) (u v s t l : ℕ) : ℤ :=
  x * (u - 2^32 * (l : ℤ)) + y * (v - 2^32 * (l : ℤ)) +
  z * (s - 2^32 * (l : ℤ)) + w * (t - 2^32 * (l : ℤ)) + h * (l : ℤ)

private def ouPacked (x y z w h : ℤ) : ℤ :=
  ouDigits x y z w h (ouP 0) (ouP 1) (ouP 2) (ouP 3) ouOnes

private def ouUnit (i : ℕ) : ℕ := 1 <<< (144*i+142)

private def ouCheck4 (a b c : ℕ) (x y z w : ℤ) : Bool :=
  let p := ouPacked x y z w (2^142)
  decide (w ≠ 0) && decide (x.natAbs ≤ 2^96) && decide (y.natAbs ≤ 2^96) &&
    decide (z.natAbs ≤ 2^96) && decide (w.natAbs ≤ 2^96) &&
    decide ((ouOnes : ℤ) ≤ p) &&
    (((p.toNat ^^^ (p - ouOnes).toNat) &&& ouMarker) ==
      (ouUnit a ||| ouUnit b ||| ouUnit c))

def ouFF (a b c : ℕ) : Bool :=
  ouCheck4 a b c (ouDet 1 2 3 a b c) (-(ouDet 0 2 3 a b c))
    (ouDet 0 1 3 a b c) (-(ouDet 0 1 2 a b c))


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
private theorem ouLowProp :
    ∀ i : Fin 184, let t : ℕ := 2^(144*i.val);
    (ouOnes / t) % 2^144 = 1 ∧ (ouMarker.testBit (144*i.val+142) = true) ∧
    ouOnes % t * 2^143 < t ∧
    ouP 0 % t ≤ 2^33 * (ouOnes % t) ∧ ouP 1 % t ≤ 2^33 * (ouOnes % t) ∧
    ouP 2 % t ≤ 2^33 * (ouOnes % t) ∧ ouP 3 % t ≤ 2^33 * (ouOnes % t) := by
  decide +kernel

private theorem ouBound (a : ℤ) (u l : ℕ) (ha : a.natAbs ≤ 2^96)
    (hu : u ≤ 2^33 * l) :
    - (2^128 * (l:ℤ)) ≤ a * (u - 2^32 * (l:ℤ)) ∧
    a * (u - 2^32 * (l:ℤ)) ≤ 2^128 * (l:ℤ) := by
  have h1 : |a| ≤ (2:ℤ)^96 := by rw [abs_le]; omega
  have h2 : |(u:ℤ) - 2^32 * (l:ℤ)| ≤ 2^32 * (l:ℤ) := by rw [abs_le]; omega
  have h := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  rw [← abs_mul, ← mul_assoc, ← pow_add] at h
  exact abs_le.mp h

private theorem ouDecompose (q t : ℕ) :
    (q:ℤ) = (q % t:ℕ) + (((q/t % 2^144:ℕ):ℤ) + ((q/t/2^144:ℕ):ℤ) * 2^144) * t := by
  have h := (Int.emod_add_mul_ediv q t).symm
  have h' := (Int.emod_add_mul_ediv ((q/t:ℕ):ℤ) ((2^144:ℕ):ℤ)).symm
  rw [Int.natCast_pow] at h'
  simp only [Int.natCast_emod, Int.natCast_ediv, Int.natCast_pow, Nat.cast_ofNat] at h' ⊢
  linear_combination h + (t:ℤ) * h'

private theorem ouRead (q n d : ℕ) (r z : ℤ) (hd : d < 2^144)
    (hr : 0 ≤ r) (hr' : r < ((2^n:ℕ):ℤ))
    (hq : (q:ℤ) = r + ((d:ℤ) + z * 2^144) * ((2^n:ℕ):ℤ)) :
    q.testBit (n+142) = d.testBit 142 := by
  have hp : ((2^n:ℕ):ℤ) ≠ 0 := by omega
  have he : (q / 2^n) % 2^144 = d := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod, Int.natCast_ediv, hq, Int.add_mul_ediv_right _ _ hp,
      Int.ediv_eq_zero_of_lt hr hr', zero_add, Int.natCast_pow, Nat.cast_ofNat,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg d)]
    exact_mod_cast hd
  rw [Nat.add_comm, ← Nat.testBit_div_two_pow]
  have hh := congrArg (fun x : ℕ => x.testBit 142) he
  simpa only [Nat.testBit_mod_two_pow, show decide (142 < 144) = true by decide,
    Bool.true_and, Bool.and_true] using hh

private def ouD4 (x y z w : ℤ) (i : ℕ) : ℤ :=
  x * ouK 0 i + y * ouK 1 i + z * ouK 2 i + w * ouK 3 i

set_option maxHeartbeats 3600000 in
private theorem ouMarked (x y z w : ℤ) (i q h : ℕ) (hi : i < 184)
    (hx : x.natAbs ≤ 2^96) (hy : y.natAbs ≤ 2^96)
    (hz : z.natAbs ≤ 2^96) (hw : w.natAbs ≤ 2^96)
    (hd : ouD4 x y z w i = 0) (hh : 2^142 - 1 ≤ h ∧ h ≤ 2^142)
    (hq : (q:ℤ) = ouPacked x y z w h) :
    q.testBit (144*i+142) = h.testBit 142 := by
  let t := 2^(144*i)
  obtain ⟨hu,_,hl,h0,h1,h2,h3⟩ := ouLowProp ⟨i,hi⟩
  let r := ouDigits x y z w h (ouP 0 % t) (ouP 1 % t) (ouP 2 % t) (ouP 3 % t) (ouOnes % t)
  let d := ouDigits x y z w h (ouP 0/t/2^144) (ouP 1/t/2^144) (ouP 2/t/2^144)
    (ouP 3/t/2^144) (ouOnes/t/2^144)
  have hr : 0 ≤ r ∧ r < (t:ℤ) := by
    have b0 := ouBound x _ _ hx h0
    have b1 := ouBound y _ _ hy h1
    have b2 := ouBound z _ _ hz h2
    have b3 := ouBound w _ _ hw h3
    have b4 := Nat.mul_le_mul_right (ouOnes % t) hh.1
    have b5 := Nat.mul_le_mul_right (ouOnes % t) hh.2
    dsimp only [r, ouDigits]
    rw [← Int.natCast_mul]
    dsimp only [t] at *
    omega
  apply ouRead q (144*i) h r d (by omega) hr.1 hr.2
  have H (m : ℕ) :=
    ouDecompose m t
  have A := H (ouP 0)
  have B := H (ouP 1)
  have C := H (ouP 2)
  have D := H (ouP 3)
  have E := H ouOnes
  change ouOnes / t % 2^144 = 1 at hu
  rw [hu] at E
  unfold ouD4 ouK at hd
  simp only [Nat.shiftRight_eq_div_pow] at hd
  change (q : ℤ) = r + ((h:ℤ) + d * 2^144) * t
  dsimp only [r,d,ouPacked,ouDigits] at hq ⊢
  simp only [Int.natCast_one] at E
  unfold t at *
  linear_combination hq + x*A + y*B + z*C + w*D +
    ((h:ℤ)-2^32*(x+y+z+w))*E + ((2^(144*i):ℕ):ℤ)*hd

private theorem ouCheck4_sound (a b c : ℕ) (x y z w : ℤ)
    (h : ouCheck4 a b c x y z w = true) :
    w ≠ 0 ∧ ∀ i < 184, i ≠ a → i ≠ b → i ≠ c → ouD4 x y z w i ≠ 0 := by
  simp only [ouCheck4, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn,hx⟩,hy⟩,hz⟩,hw⟩,hp⟩,he⟩ := h
  refine ⟨hn, ?_⟩
  intro i hi ha hb hc hd
  let p := ouPacked x y z w (2^142)
  have hx1 : p.toNat.testBit (144*i+142) = true := by
    rw [ouMarked x y z w i p.toNat (2^142) hi hx hy hz hw hd (by decide) (by
      rw [Int.toNat_of_nonneg (show 0 ≤ p from le_trans (Int.natCast_nonneg _) hp)]
      rfl)]
    decide +kernel
  have hx2 : (p - ouOnes).toNat.testBit (144*i+142) = false := by
    rw [ouMarked x y z w i _ (2^142-1) hi hx hy hz hw hd (by decide) (by
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hp)]
      dsimp [ouPacked,ouDigits]
      ring)]
    decide +kernel
  have hM : ouMarker.testBit (144*i+142) = true := (ouLowProp ⟨i,hi⟩).2.1
  have hbit := congrArg (fun k : ℕ => k.testBit (144*i+142)) he
  change ((p.toNat ^^^ (p - ouOnes).toNat) &&& ouMarker).testBit (144*i+142) =
    (ouUnit a ||| ouUnit b ||| ouUnit c).testBit (144*i+142) at hbit
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hx1, hx2, hM,
    ouUnit, Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne (show 144*a+142 ≠ 144*i+142 by omega),
    Nat.testBit_two_pow_of_ne (show 144*b+142 ≠ 144*i+142 by omega),
    Nat.testBit_two_pow_of_ne (show 144*c+142 ≠ 144*i+142 by omega)] at hbit
  contradiction


private theorem ouCramer (A B C D E F G H I x y z : ℝ)
    (hdet : A*(E*I-F*H) + B*(F*G-D*I) + C*(D*H-E*G) ≠ 0)
    (h0 : A*x+B*y+C*z = 0) (h1 : D*x+E*y+F*z = 0) (h2 : G*x+H*y+I*z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨(mul_eq_zero.mp ?_).resolve_left hdet, (mul_eq_zero.mp ?_).resolve_left hdet,
    (mul_eq_zero.mp ?_).resolve_left hdet⟩
  · linear_combination (E*I-F*H)*h0 + (C*H-B*I)*h1 + (B*F-C*E)*h2
  · linear_combination (F*G-D*I)*h0 + (A*I-C*G)*h1 + (C*D-A*F)*h2
  · linear_combination (D*H-E*G)*h0 + (B*G-A*H)*h1 + (A*E-B*D)*h2

private theorem ouOrth (x y z w : ℤ) (v : ℕ → ℝ)
    (hv : ∀ r < 4, ∑ i ∈ range 184, (ouK r i : ℝ) * v i = 0) :
    ∑ i ∈ range 184, (ouD4 x y z w i : ℝ) * v i = 0 := by
  simp only [ouD4, Int.cast_add, Int.cast_mul, add_mul, mul_assoc, sum_add_distrib,
    ← mul_sum, hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide),
    mul_zero, add_zero]

set_option maxHeartbeats 2200000 in
theorem ouK_sound (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < 184)
    (htr : ouFF a b c = true) (e : ℕ) (z : ℕ → ℝ)
    (hs : ∀ i < 184, i ≠ a → i ≠ b → i ≠ c → i ≠ e → z i = 0)
    (hz : ∀ r < 4, ∑ i ∈ range 184, (ouK r i : ℝ) * z i = 0) :
    ∀ i < 184, z i = 0 := by
  let X := ouDet 1 2 3 a b c
  let Y := -(ouDet 0 2 3 a b c)
  let Z := ouDet 0 1 3 a b c
  let W := -(ouDet 0 1 2 a b c)
  obtain ⟨hdet,hn⟩ := ouCheck4_sound a b c X Y Z W htr
  have hm (j : ℕ) (hj : j = a ∨ j = b ∨ j = c) : ouD4 X Y Z W j = 0 := by
    rcases hj with rfl | rfl | rfl <;> dsimp [ouD4,X,Y,Z,W,ouDet] <;> ring
  have hv (i : ℕ) (hi : i < 184) (ha : i ≠ a) (hb : i ≠ b) (hc' : i ≠ c) : z i = 0 := by
    by_cases he : i = e
    · have h := ouOrth X Y Z W z hz
      rw [sum_eq_single i] at h
      · exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn i hi ha hb hc')
      · intro j hj hji
        by_cases hx : j = a ∨ j = b ∨ j = c
        · rw [hm j hx, Int.cast_zero, zero_mul]
        · rw [hs j (mem_range.mp hj) (fun h' => hx (Or.inl h')) (fun h' => hx (Or.inr (Or.inl h'))) (fun h' => hx (Or.inr (Or.inr h'))) (by omega), mul_zero]
      · exact fun h => False.elim (h (mem_range.mpr hi))
    · exact hs i hi ha hb hc' he
  have hsum (r : ℕ) (hr : r < 4) :
      (ouK r a : ℝ)*z a + (ouK r b : ℝ)*z b + (ouK r c : ℝ)*z c = 0 := by
    let F := fun i => (ouK r i : ℝ)*z i
    have hu : ({a,b,c} : Finset ℕ) ⊆ range 184 := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      exact mem_range.mpr (by omega)
    have ht : ∑ i ∈ ({a,b,c} : Finset ℕ), F i = 0 := by
      rw [sum_subset hu]
      · exact hz r hr
      · intro i hi h
        simp only [mem_insert,mem_singleton] at h
        dsimp only [F]
        rw [hv i (mem_range.mp hi) (fun h' => h (Or.inl h')) (fun h' => h (Or.inr (Or.inl h'))) (fun h' => h (Or.inr (Or.inr h'))), mul_zero]
    rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton, ← add_assoc] at ht
    exact ht
  have hdet' : ouDet 0 1 2 a b c ≠ 0 := neg_ne_zero.mp hdet
  have hd : (ouDet 0 1 2 a b c : ℝ) ≠ 0 := by exact_mod_cast hdet'
  simp only [ouDet, Int.cast_add, Int.cast_sub, Int.cast_mul] at hd
  obtain ⟨ha,hb,hc'⟩ := ouCramer _ _ _ _ _ _ _ _ _ _ _ _ hd
    (hsum 0 (by decide)) (hsum 1 (by decide)) (hsum 2 (by decide))
  intro i hi
  by_cases h : i = a ∨ i = b ∨ i = c
  · rcases h with rfl | rfl | rfl <;> assumption
  · exact hv i hi (fun h' => h (Or.inl h')) (fun h' => h (Or.inr (Or.inl h'))) (fun h' => h (Or.inr (Or.inr h')))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 70000000 in
theorem ouFF_checked : allTriples ouFF = true := by decide +kernel
