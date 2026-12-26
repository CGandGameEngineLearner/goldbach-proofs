import Conjectures.TriangleLogSaving.Ow01.Triangles
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
/- PB05. The packed arithmetic, sparse evaluation, table bridge and recovery
   argument adapt the verified Ow01 proof (goldbach-proofs, Apache-2.0).
   Here the dual matrix is parameterized and zero rows are padded to keep
   the original index graph. Every matrix and obstruction is checked anew. -/

namespace PB5
open Finset

def pbK (tbl : ℕ → ℕ) (r i : ℕ) : ℤ :=
  (((tbl r >>> (144*i)) % 2^144:ℕ):ℤ) - 2^32



private def pbOnes : ℕ := (2^(144*184)-1) / (2^144-1)

private def pbMarker : ℕ := pbOnes <<< 142

def pbDet (tbl : ℕ → ℕ) (r s t a b c : ℕ) : ℤ :=
  pbK tbl r a * (pbK tbl s b * pbK tbl t c - pbK tbl s c * pbK tbl t b) +
  pbK tbl r b * (pbK tbl s c * pbK tbl t a - pbK tbl s a * pbK tbl t c) +
  pbK tbl r c * (pbK tbl s a * pbK tbl t b - pbK tbl s b * pbK tbl t a)

private def pbDigits (x y z w h : ℤ) (u v s t l : ℕ) : ℤ :=
  x * (u - 2^32 * (l : ℤ)) + y * (v - 2^32 * (l : ℤ)) +
  z * (s - 2^32 * (l : ℤ)) + w * (t - 2^32 * (l : ℤ)) + h * (l : ℤ)

private def pbPacked (tbl : ℕ → ℕ) (x y z w h : ℤ) : ℤ :=
  pbDigits x y z w h (tbl 0) (tbl 1) (tbl 2) (tbl 3) pbOnes

private def pbUnit (i : ℕ) : ℕ := 1 <<< (144*i+142)

private def pbCheck4 (tbl : ℕ → ℕ) (a b c : ℕ) (x y z w : ℤ) : Bool :=
  let p := pbPacked tbl x y z w (2^142)
  decide (w ≠ 0) && decide (x.natAbs ≤ 2^96) && decide (y.natAbs ≤ 2^96) &&
    decide (z.natAbs ≤ 2^96) && decide (w.natAbs ≤ 2^96) &&
    decide ((pbOnes : ℤ) ≤ p) &&
    (((p.toNat ^^^ (p - pbOnes).toNat) &&& pbMarker) ==
      (pbUnit a ||| pbUnit b ||| pbUnit c))

def pbFF (tbl : ℕ → ℕ) (a b c : ℕ) : Bool :=
  pbCheck4 tbl a b c (pbDet tbl 1 2 3 a b c) (-(pbDet tbl 0 2 3 a b c))
    (pbDet tbl 0 1 3 a b c) (-(pbDet tbl 0 1 2 a b c))


def Low (tbl : ℕ → ℕ) : Prop :=
    ∀ i : Fin 184, let t : ℕ := 2^(144*i.val);
    (pbOnes / t) % 2^144 = 1 ∧ (pbMarker.testBit (144*i.val+142) = true) ∧
    pbOnes % t * 2^143 < t ∧
    tbl 0 % t ≤ 2^33 * (pbOnes % t) ∧ tbl 1 % t ≤ 2^33 * (pbOnes % t) ∧
    tbl 2 % t ≤ 2^33 * (pbOnes % t) ∧ tbl 3 % t ≤ 2^33 * (pbOnes % t)

private theorem pbBound (a : ℤ) (u l : ℕ) (ha : a.natAbs ≤ 2^96)
    (hu : u ≤ 2^33 * l) :
    - (2^128 * (l:ℤ)) ≤ a * (u - 2^32 * (l:ℤ)) ∧
    a * (u - 2^32 * (l:ℤ)) ≤ 2^128 * (l:ℤ) := by
  have h1 : |a| ≤ (2:ℤ)^96 := by rw [abs_le]; omega
  have h2 : |(u:ℤ) - 2^32 * (l:ℤ)| ≤ 2^32 * (l:ℤ) := by rw [abs_le]; omega
  have h := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  rw [← abs_mul, ← mul_assoc, ← pow_add] at h
  exact abs_le.mp h

private theorem pbDecompose (q t : ℕ) :
    (q:ℤ) = (q % t:ℕ) + (((q/t % 2^144:ℕ):ℤ) + ((q/t/2^144:ℕ):ℤ) * 2^144) * t := by
  have h := (Int.emod_add_mul_ediv q t).symm
  have h' := (Int.emod_add_mul_ediv ((q/t:ℕ):ℤ) ((2^144:ℕ):ℤ)).symm
  rw [Int.natCast_pow] at h'
  simp only [Int.natCast_emod, Int.natCast_ediv, Int.natCast_pow, Nat.cast_ofNat] at h' ⊢
  linear_combination h + (t:ℤ) * h'

private theorem pbRead (q n d : ℕ) (r z : ℤ) (hd : d < 2^144)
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

private def pbD4 (tbl : ℕ → ℕ) (x y z w : ℤ) (i : ℕ) : ℤ :=
  x * pbK tbl 0 i + y * pbK tbl 1 i + z * pbK tbl 2 i + w * pbK tbl 3 i

set_option maxHeartbeats 3600000 in
private theorem pbMarked (tbl : ℕ → ℕ) (low : Low tbl) (x y z w : ℤ) (i q h : ℕ) (hi : i < 184)
    (hx : x.natAbs ≤ 2^96) (hy : y.natAbs ≤ 2^96)
    (hz : z.natAbs ≤ 2^96) (hw : w.natAbs ≤ 2^96)
    (hd : pbD4 tbl x y z w i = 0) (hh : 2^142 - 1 ≤ h ∧ h ≤ 2^142)
    (hq : (q:ℤ) = pbPacked tbl x y z w h) :
    q.testBit (144*i+142) = h.testBit 142 := by
  let t := 2^(144*i)
  obtain ⟨hu,_,hl,h0,h1,h2,h3⟩ := low ⟨i,hi⟩
  let r := pbDigits x y z w h (tbl 0 % t) (tbl 1 % t) (tbl 2 % t) (tbl 3 % t) (pbOnes % t)
  let d := pbDigits x y z w h (tbl 0/t/2^144) (tbl 1/t/2^144) (tbl 2/t/2^144)
    (tbl 3/t/2^144) (pbOnes/t/2^144)
  have hr : 0 ≤ r ∧ r < (t:ℤ) := by
    have b0 := pbBound x _ _ hx h0
    have b1 := pbBound y _ _ hy h1
    have b2 := pbBound z _ _ hz h2
    have b3 := pbBound w _ _ hw h3
    have b4 := Nat.mul_le_mul_right (pbOnes % t) hh.1
    have b5 := Nat.mul_le_mul_right (pbOnes % t) hh.2
    dsimp only [r, pbDigits]
    rw [← Int.natCast_mul]
    dsimp only [t] at *
    omega
  apply pbRead q (144*i) h r d (by omega) hr.1 hr.2
  have H (m : ℕ) :=
    pbDecompose m t
  have A := H (tbl 0)
  have B := H (tbl 1)
  have C := H (tbl 2)
  have D := H (tbl 3)
  have E := H pbOnes
  change pbOnes / t % 2^144 = 1 at hu
  rw [hu] at E
  unfold pbD4 pbK at hd
  simp only [Nat.shiftRight_eq_div_pow] at hd
  change (q : ℤ) = r + ((h:ℤ) + d * 2^144) * t
  dsimp only [r,d,pbPacked,pbDigits] at hq ⊢
  simp only [Int.natCast_one] at E
  unfold t at *
  linear_combination hq + x*A + y*B + z*C + w*D +
    ((h:ℤ)-2^32*(x+y+z+w))*E + ((2^(144*i):ℕ):ℤ)*hd

private theorem pbCheck4_sound (tbl : ℕ → ℕ) (low : Low tbl) (a b c : ℕ) (x y z w : ℤ)
    (h : pbCheck4 tbl a b c x y z w = true) :
    w ≠ 0 ∧ ∀ i < 184, i ≠ a → i ≠ b → i ≠ c → pbD4 tbl x y z w i ≠ 0 := by
  simp only [pbCheck4, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn,hx⟩,hy⟩,hz⟩,hw⟩,hp⟩,he⟩ := h
  refine ⟨hn, ?_⟩
  intro i hi ha hb hc hd
  let p := pbPacked tbl x y z w (2^142)
  have hx1 : p.toNat.testBit (144*i+142) = true := by
    rw [pbMarked tbl low x y z w i p.toNat (2^142) hi hx hy hz hw hd (by decide) (by
      rw [Int.toNat_of_nonneg (show 0 ≤ p from le_trans (Int.natCast_nonneg _) hp)]
      rfl)]
    decide +kernel
  have hx2 : (p - pbOnes).toNat.testBit (144*i+142) = false := by
    rw [pbMarked tbl low x y z w i _ (2^142-1) hi hx hy hz hw hd (by decide) (by
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hp)]
      dsimp [pbPacked,pbDigits]
      ring)]
    decide +kernel
  have hM : pbMarker.testBit (144*i+142) = true := (low ⟨i,hi⟩).2.1
  have hbit := congrArg (fun k : ℕ => k.testBit (144*i+142)) he
  change ((p.toNat ^^^ (p - pbOnes).toNat) &&& pbMarker).testBit (144*i+142) =
    (pbUnit a ||| pbUnit b ||| pbUnit c).testBit (144*i+142) at hbit
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hx1, hx2, hM,
    pbUnit, Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne (show 144*a+142 ≠ 144*i+142 by omega),
    Nat.testBit_two_pow_of_ne (show 144*b+142 ≠ 144*i+142 by omega),
    Nat.testBit_two_pow_of_ne (show 144*c+142 ≠ 144*i+142 by omega)] at hbit
  contradiction


private theorem pbCramer (A B C D E F G H I x y z : ℝ)
    (hdet : A*(E*I-F*H) + B*(F*G-D*I) + C*(D*H-E*G) ≠ 0)
    (h0 : A*x+B*y+C*z = 0) (h1 : D*x+E*y+F*z = 0) (h2 : G*x+H*y+I*z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨(mul_eq_zero.mp ?_).resolve_left hdet, (mul_eq_zero.mp ?_).resolve_left hdet,
    (mul_eq_zero.mp ?_).resolve_left hdet⟩
  · linear_combination (E*I-F*H)*h0 + (C*H-B*I)*h1 + (B*F-C*E)*h2
  · linear_combination (F*G-D*I)*h0 + (A*I-C*G)*h1 + (C*D-A*F)*h2
  · linear_combination (D*H-E*G)*h0 + (B*G-A*H)*h1 + (A*E-B*D)*h2

private theorem pbOrth (tbl : ℕ → ℕ) (x y z w : ℤ) (v : ℕ → ℝ)
    (hv : ∀ r < 4, ∑ i ∈ range 184, (pbK tbl r i : ℝ) * v i = 0) :
    ∑ i ∈ range 184, (pbD4 tbl x y z w i : ℝ) * v i = 0 := by
  simp only [pbD4, Int.cast_add, Int.cast_mul, add_mul, mul_assoc, sum_add_distrib,
    ← mul_sum, hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide),
    mul_zero, add_zero]

set_option maxHeartbeats 2200000 in
theorem pbK_sound (tbl : ℕ → ℕ) (low : Low tbl) (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < 184)
    (htr : pbFF tbl a b c = true) (e : ℕ) (z : ℕ → ℝ)
    (hs : ∀ i < 184, i ≠ a → i ≠ b → i ≠ c → i ≠ e → z i = 0)
    (hz : ∀ r < 4, ∑ i ∈ range 184, (pbK tbl r i : ℝ) * z i = 0) :
    ∀ i < 184, z i = 0 := by
  let X := pbDet tbl 1 2 3 a b c
  let Y := -(pbDet tbl 0 2 3 a b c)
  let Z := pbDet tbl 0 1 3 a b c
  let W := -(pbDet tbl 0 1 2 a b c)
  obtain ⟨hdet,hn⟩ := pbCheck4_sound tbl low a b c X Y Z W htr
  have hm (j : ℕ) (hj : j = a ∨ j = b ∨ j = c) : pbD4 tbl X Y Z W j = 0 := by
    rcases hj with rfl | rfl | rfl <;> dsimp [pbD4,X,Y,Z,W,pbDet] <;> ring
  have hv (i : ℕ) (hi : i < 184) (ha : i ≠ a) (hb : i ≠ b) (hc' : i ≠ c) : z i = 0 := by
    by_cases he : i = e
    · have h := pbOrth tbl X Y Z W z hz
      rw [sum_eq_single i] at h
      · exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn i hi ha hb hc')
      · intro j hj hji
        by_cases hx : j = a ∨ j = b ∨ j = c
        · rw [hm j hx, Int.cast_zero, zero_mul]
        · rw [hs j (mem_range.mp hj) (fun h' => hx (Or.inl h')) (fun h' => hx (Or.inr (Or.inl h'))) (fun h' => hx (Or.inr (Or.inr h'))) (by omega), mul_zero]
      · exact fun h => False.elim (h (mem_range.mpr hi))
    · exact hs i hi ha hb hc' he
  have hsum (r : ℕ) (hr : r < 4) :
      (pbK tbl r a : ℝ)*z a + (pbK tbl r b : ℝ)*z b + (pbK tbl r c : ℝ)*z c = 0 := by
    let F := fun i => (pbK tbl r i : ℝ)*z i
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
  have hdet' : pbDet tbl 0 1 2 a b c ≠ 0 := neg_ne_zero.mp hdet
  have hd : (pbDet tbl 0 1 2 a b c : ℝ) ≠ 0 := by exact_mod_cast hdet'
  simp only [pbDet, Int.cast_add, Int.cast_sub, Int.cast_mul] at hd
  obtain ⟨ha,hb,hc'⟩ := pbCramer _ _ _ _ _ _ _ _ _ _ _ _ hd
    (hsum 0 (by decide)) (hsum 1 (by decide)) (hsum 2 (by decide))
  intro i hi
  by_cases h : i = a ∨ i = b ∨ i = c
  · rcases h with rfl | rfl | rfl <;> assumption
  · exact hv i hi (fun h' => h (Or.inl h')) (fun h' => h (Or.inr (Or.inl h'))) (fun h' => h (Or.inr (Or.inr h')))


def keep (a i : ℕ) : Bool :=
  decide (i < 169 ∨ (169 ≤ i ∧ i < 172 ∧ i ≠ a) ∨ i = 174 ∨ (180 ≤ i ∧ i < 184))

def nullRow (a : ℕ) (tbl : ℕ → ℕ) (r i : ℕ) : ℤ :=
  if keep a i then pbK tbl r i else 0

def checkNull (a : ℕ) (tbl : ℕ → ℕ) (r : ℕ) : Bool :=
  (List.range 171).all fun x => ouDot (nullRow a tbl r) x == 0

def GoodTable (a : ℕ) (tbl : ℕ → ℕ) : Prop :=
  Low tbl ∧ allTriples (pbFF tbl) = true ∧ ∀ r < 4, checkNull a tbl r = true

end PB5
