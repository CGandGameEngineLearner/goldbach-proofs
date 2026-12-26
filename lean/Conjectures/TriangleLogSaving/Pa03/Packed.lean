import Conjectures.TriangleLogSaving.Pa03.Matrix

/- Adapted from Ow01.Minors (same repository), with a zero column for
   the omitted measurement. This screens the 181 possible erasures together
   and leaves any exceptional triangles for a separate exact check. -/
namespace PA3
open Finset
private def ouOnes : ℕ := (2^(144*184)-1) / (2^144-1)

private def ouMarker : ℕ := ouOnes <<< 142

private def ouDigits (x y z w h : ℤ) (u v s t l : ℕ) : ℤ :=
  x * (u - 2^32 * (l : ℤ)) + y * (v - 2^32 * (l : ℤ)) +
  z * (s - 2^32 * (l : ℤ)) + w * (t - 2^32 * (l : ℤ)) + h * (l : ℤ)

private def ouPacked (j : ℕ) (x y z w h : ℤ) : ℤ :=
  ouDigits x y z w h (packed j 0) (packed j 1) (packed j 2) (packed j 3) ouOnes

private def ouUnit (i : ℕ) : ℕ := 1 <<< (144*i+142)

private def ouCheck4 (j a b c : ℕ) (x y z w : ℤ) : Bool :=
  let p := ouPacked j x y z w (2^142)
  decide (w ≠ 0) && decide (x.natAbs ≤ 2^96) && decide (y.natAbs ≤ 2^96) &&
    decide (z.natAbs ≤ 2^96) && decide (w.natAbs ≤ 2^96) &&
    decide ((ouOnes : ℤ) ≤ p) &&
    (((p.toNat ^^^ (p - ouOnes).toNat) &&& ouMarker) ==
      (ouUnit a ||| ouUnit b ||| ouUnit c ||| ouUnit j))

def clearAt (j a b c : ℕ) : Bool :=
  ouCheck4 j a b c (det j 1 2 3 a b c) (-(det j 0 2 3 a b c))
    (det j 0 1 3 a b c) (-(det j 0 1 2 a b c))


set_option maxRecDepth 4096 in
set_option maxHeartbeats 6500000 in
private theorem ouLowProp (j : ℕ) (hj : valid j) :
    ∀ i : Fin 184, let t : ℕ := 2^(144*i.val);
    (ouOnes / t) % 2^144 = 1 ∧ (ouMarker.testBit (144*i.val+142) = true) ∧
    ouOnes % t * 2^143 < t ∧
    packed j 0 % t ≤ 2^33 * (ouOnes % t) ∧ packed j 1 % t ≤ 2^33 * (ouOnes % t) ∧
    packed j 2 % t ≤ 2^33 * (ouOnes % t) ∧ packed j 3 % t ≤ 2^33 * (ouOnes % t) := by
  rcases hj with rfl|rfl|rfl <;> decide +kernel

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

set_option maxHeartbeats 3600000 in
private theorem ouMarked (j : ℕ) (hj : valid j) (x y z w : ℤ) (i q h : ℕ) (hi : i < 184)
    (hx : x.natAbs ≤ 2^96) (hy : y.natAbs ≤ 2^96)
    (hz : z.natAbs ≤ 2^96) (hw : w.natAbs ≤ 2^96)
    (hd : comb j x y z w i = 0) (hh : 2^142 - 1 ≤ h ∧ h ≤ 2^142)
    (hq : (q:ℤ) = ouPacked j x y z w h) :
    q.testBit (144*i+142) = h.testBit 142 := by
  let t := 2^(144*i)
  obtain ⟨hu,_,hl,h0,h1,h2,h3⟩ := ouLowProp j hj ⟨i,hi⟩
  let r := ouDigits x y z w h (packed j 0 % t) (packed j 1 % t) (packed j 2 % t) (packed j 3 % t) (ouOnes % t)
  let d := ouDigits x y z w h (packed j 0/t/2^144) (packed j 1/t/2^144) (packed j 2/t/2^144)
    (packed j 3/t/2^144) (ouOnes/t/2^144)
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
  have A := H (packed j 0)
  have B := H (packed j 1)
  have C := H (packed j 2)
  have D := H (packed j 3)
  have E := H ouOnes
  change ouOnes / t % 2^144 = 1 at hu
  rw [hu] at E
  unfold comb K at hd
  simp only [Nat.shiftRight_eq_div_pow] at hd
  change (q : ℤ) = r + ((h:ℤ) + d * 2^144) * t
  dsimp only [r,d,ouPacked,ouDigits] at hq ⊢
  simp only [Int.natCast_one] at E
  unfold t at *
  linear_combination hq + x*A + y*B + z*C + w*D +
    ((h:ℤ)-2^32*(x+y+z+w))*E + ((2^(144*i):ℕ):ℤ)*hd

private theorem ouCheck4_sound (j : ℕ) (hj : valid j) (a b c : ℕ) (x y z w : ℤ)
    (h : ouCheck4 j a b c x y z w = true) :
    w ≠ 0 ∧ ∀ i < 184, i ≠ a → i ≠ b → i ≠ c → i ≠ j → comb j x y z w i ≠ 0 := by
  simp only [ouCheck4, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn,hx⟩,hy⟩,hz⟩,hw⟩,hp⟩,he⟩ := h
  refine ⟨hn, ?_⟩
  intro i hi ha hb hc hne hd
  let p := ouPacked j x y z w (2^142)
  have hx1 : p.toNat.testBit (144*i+142) = true := by
    rw [ouMarked j hj x y z w i p.toNat (2^142) hi hx hy hz hw hd (by decide) (by
      rw [Int.toNat_of_nonneg (show 0 ≤ p from le_trans (Int.natCast_nonneg _) hp)]
      rfl)]
    decide +kernel
  have hx2 : (p - ouOnes).toNat.testBit (144*i+142) = false := by
    rw [ouMarked j hj x y z w i _ (2^142-1) hi hx hy hz hw hd (by decide) (by
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hp)]
      dsimp [ouPacked,ouDigits]
      ring)]
    decide +kernel
  have hM : ouMarker.testBit (144*i+142) = true := (ouLowProp j hj ⟨i,hi⟩).2.1
  have hbit := congrArg (fun k : ℕ => k.testBit (144*i+142)) he
  change ((p.toNat ^^^ (p - ouOnes).toNat) &&& ouMarker).testBit (144*i+142) =
    (ouUnit a ||| ouUnit b ||| ouUnit c ||| ouUnit j).testBit (144*i+142) at hbit
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hx1, hx2, hM,
    ouUnit, Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne (show 144*a+142 ≠ 144*i+142 by omega),
    Nat.testBit_two_pow_of_ne (show 144*b+142 ≠ 144*i+142 by omega),
    Nat.testBit_two_pow_of_ne (show 144*c+142 ≠ 144*i+142 by omega),
    Nat.testBit_two_pow_of_ne (show 144*j+142 ≠ 144*i+142 by omega)] at hbit
  contradiction



def screen (j a b c : ℕ) : Bool :=
  ouFF a b c && (j == a || j == b || j == c || clearAt j a b c ||
    (triples j).any fun n => n.1 == (a,b,c))

theorem lookup {j a b c e : ℕ} (hj : valid j) (he : e < 181)
    (hn : e ≠ a ∧ e ≠ b ∧ e ≠ c) (hd : j ≠ a ∧ j ≠ b ∧ j ≠ c)
    (hz : residual j (a,b,c) e = 0) (h : screen j a b c = true) :
    ∃ n ∈ triples j, n.1 = (a,b,c) := by
  have hje : e ≠ j := by unfold valid at hj; omega
  simp only [screen, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h.2 with (((ha|hb)|hc)|hm)|hl
  · exact (hd.1 ha).elim
  · exact (hd.2.1 hb).elim
  · exact (hd.2.2 hc).elim
  · exact ((ouCheck4_sound j hj a b c _ _ _ _ hm).2 e (by omega) hn.1 hn.2.1 hn.2.2 hje hz).elim
  · exact hl

end PA3
