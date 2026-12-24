import Mathlib
import Conjectures.ArxivProblems.BalancedDenseHalf.Poly

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

open Finset

theorem half_pos : 0 < halfBase := by decide +kernel
theorem base_pos : 0 < base := by decide +kernel
theorem base_eq : base = halfBase * 2 := by decide +kernel

theorem geomRept : rept = ∑ i ∈ range 145, base ^ i := by
  unfold rept
  rw [Nat.geomSum_eq (m := base) (by decide +kernel)]

def digitSum (d : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, d i * base ^ i

theorem digitSum_lt (d : ℕ → ℕ) (n : ℕ) (hd : ∀ j < n, d j < base) :
    digitSum d n < base ^ n := by
  induction n with
  | zero => simp [digitSum]
  | succ n ih =>
    rw [digitSum, sum_range_succ, pow_succ']
    have h := ih (fun j hj => hd j (by omega))
    have q : (d n + 1) * base ^ n ≤ base * base ^ n :=
      Nat.mul_le_mul_right _ (hd n (by omega))
    rw [Nat.add_mul, Nat.one_mul] at q
    unfold digitSum at h
    omega

theorem digitSum_read (d : ℕ → ℕ) (n i : ℕ) (hd : ∀ j < n, d j < base) (hi : i < n) :
    digitSum d n / base ^ i % base = d i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hs : digitSum d (n+1) = digitSum d n + d n * base ^ n := sum_range_succ _ n
    rw [hs]
    have hp := Nat.pow_pos (n := i) base_pos
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
    · subst n
      rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (digitSum_lt d i
        (fun j hj => hd j (by omega))), Nat.zero_add, Nat.mod_eq_of_lt (hd i hi)]
    · have e : d n * base ^ n = base ^ i * (base * (base ^ (n-(i+1)) * d n)) := by
        have z : n = i+1+(n-(i+1)) := by omega
        conv => lhs; rhs; rw [z, pow_add, pow_succ]
        rw [Nat.mul_comm (d n),Nat.mul_assoc,Nat.mul_assoc]
      rw [e,Nat.add_mul_div_left _ _ hp,Nat.add_mul_mod_self_left]
      exact ih (fun j hj => hd j (by omega)) h

theorem digit_bit (d : ℕ → ℕ) (i : ℕ) (hd : ∀ j < 145, d j < base) (hi : i < 145) :
    (digitSum d 145).testBit (stride*i+(stride-1)) = true ↔ halfBase ≤ d i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, pow_add, pow_mul]
  rw [show (2 : ℕ) ^ stride = base by decide +kernel,
      show (2 : ℕ) ^ (stride-1) = halfBase by decide +kernel]
  rw [← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self, ← base_eq,
    digitSum_read d 145 i hd hi]
  have h := hd i hi
  rw [base_eq] at h
  have hl : d i / halfBase < 2 :=
    (Nat.div_lt_iff_lt_mul half_pos).mpr (by rw [Nat.mul_comm]; exact h)
  have he : d i / halfBase < 1 ↔ d i < 1 * halfBase := Nat.div_lt_iff_lt_mul half_pos
  simp only [Nat.one_mul] at he
  omega

theorem mask_read (d : ℕ → ℕ) (hd : ∀ j < 145, d j < base)
    (ht : (digitSum d 145 &&& highBits) = highBits) (i : ℕ) (hi : i < 145) :
    halfBase ≤ d i := by
  have hb : highBits.testBit (stride*i+(stride-1)) = true := by
    have hh : highBits = digitSum (fun _ => halfBase) 145 := by
      rw [highBits,geomRept,Finset.mul_sum]
      rfl
    rw [hh, digit_bit _ _ (by intro j _; rw [base_eq]; have := half_pos; omega) hi]
  have H := congrArg (fun x : ℕ => x.testBit (stride*i+(stride-1))) ht
  simpa only [Nat.testBit_and, hb, Bool.and_true, digit_bit d i hd hi] using H



def fromDigits (c : ℕ → ℤ) : ℤ := ∑ i ∈ range 145, c i * (base:ℤ) ^ i

theorem negDigits (c : ℕ → ℤ) : fromDigits (fun i => -c i) = -fromDigits c := by
  simp [fromDigits, sum_neg_distrib]

theorem packedLower {u v n r : ℕ} {c : ℕ → ℤ}
    (hc : (u : ℤ) - v = fromDigits c)
    (hn : ∀ i < 145, |c i| ≤ (n:ℤ)) (h : n + r < halfBase)
    (ht : (((halfBase+r)*rept + u - v) &&& highBits) = highBits)
    (i : ℕ) (hi : i < 145) : -(r:ℤ) ≤ c i := by
  let d := fun j => ((halfBase:ℤ) + r + c j).toNat
  have hcast : ∀ j < 145, (d j:ℤ) = (halfBase:ℤ) + r + c j := by
    intro j hj
    have ha := (abs_le.mp (hn j hj)).1
    exact Int.toNat_of_nonneg (by omega)
  have hlt : ∀ j < 145, d j < base := by
    intro j hj
    have ha := (abs_le.mp (hn j hj)).2
    have := hcast j hj
    rw [base_eq]
    omega
  have he : (digitSum d 145 : ℤ) =
      ((halfBase:ℤ) + r) * (rept:ℤ) + (u:ℤ) - v := by
    rw [add_sub_assoc, hc, digitSum, geomRept, fromDigits]
    push_cast
    rw [Finset.mul_sum, ← sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [hcast j (mem_range.mp hj), add_mul]
  have hnEq : digitSum d 145 = (halfBase+r)*rept + u - v := by
    have ha : (digitSum d 145 : ℤ) = (((halfBase+r)*rept + u : ℕ):ℤ) - v := by
      push_cast
      exact he
    omega
  rw [← hnEq] at ht
  have := mask_read d hlt ht i hi
  have := hcast i hi
  omega

theorem packedAbs {x : Packed} {c : ℕ → ℤ} {r : ℕ}
    (hc : (x.u:ℤ) - x.v = fromDigits c)
    (hn : ∀ i < 145, |c i| ≤ (x.n:ℤ)) (h : x.check r = true) :
    ∀ i < 145, |c i| ≤ (r:ℤ) := by
  simp only [Packed.check, Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
  obtain ⟨⟨hm, hp⟩, hq⟩ := h
  intro i hi
  apply abs_le.mpr
  refine ⟨packedLower hc hn hm hp i hi, ?_⟩
  have ha : (x.v:ℤ) - x.u = fromDigits (fun j => -c j) := by
    rw [negDigits, ← hc]
    ring
  have hs := packedLower ha (fun j hj => by simpa only [abs_neg] using hn j hj) hm hq i hi
  omega


end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

open Finset
noncomputable section

structure Point where
  t : ℕ → ℝ
  ok : ∀ i < 10, |t i| ≤ 1

abbrev Ix := Fin 11

def pos (i : Ix) : ℕ := if i.val = 0 then 0 else mark (i.val-1)
def key (z : Ix × Ix) := pos z.1 + pos z.2

set_option maxHeartbeats 10000000 in
theorem sidon : ∀ i j k l : Ix, pos i + pos j = pos k + pos l →
    i = k ∧ j = l ∨ i = l ∧ j = k := by decide +kernel

theorem pos_lt : ∀ i : Ix, pos i ≤ 72 := by decide +kernel

def touched := univ.image key

theorem inTouched (z : Ix × Ix) : key z ∈ touched :=
  mem_image.mpr ⟨z, mem_univ _, rfl⟩

theorem touched_count : touched.card ≤ 121 := by
  refine (card_image_le).trans ?_
  simp [Ix]

def Point.atIx (g : Point) (i : Ix) := if i.val = 0 then (1:ℝ) else g.t (i.val - 1)

theorem Point.atIx_ok (g : Point) (i : Ix) : |g.atIx i| ≤ 1 := by
  unfold atIx
  split
  · simp
  · exact g.ok _ (by omega)

theorem foundPair {k : ℕ} (h : k ∈ touched) : ∃ z, key z = k := by
  obtain ⟨z,_,hz⟩ := mem_image.mp h
  exact ⟨z,hz⟩

def Point.psi (g : Point) (k : ℕ) : ℝ :=
  if h : k ∈ touched then
    let z := Classical.choose (foundPair h)
    g.atIx z.1 * g.atIx z.2
  else 0

theorem Point.psi_key (g : Point) (i j : Ix) :
    g.psi (pos i + pos j) = g.atIx i * g.atIx j := by
  have hm : pos i + pos j ∈ touched := inTouched (i,j)
  rw [psi, dite_eq_left hm]
  let z := Classical.choose (foundPair hm)
  have hz : pos z.1 + pos z.2 = pos i + pos j := Classical.choose_spec (foundPair hm)
  change g.atIx z.1 * g.atIx z.2 = _
  rcases sidon _ _ _ _ hz with h|h
  · rw [h.1,h.2]
  · rw [h.1,h.2,mul_comm]

theorem Point.psi_zero (g : Point) : g.psi 0 = 1 := by
  have h := g.psi_key 0 0
  simpa [pos,atIx] using h

theorem Point.psi_ok (g : Point) (k : ℕ) : |g.psi k| ≤ 1 := by
  unfold psi
  split
  · dsimp only
    rw [abs_mul]
    exact (mul_le_mul (g.atIx_ok _) (g.atIx_ok _) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  · simp

def imageAt (g : Point) (c : ℕ → ℤ) :=
  ∑ i ∈ range 145, (c i : ℝ) * g.psi i

theorem imageAt_bound {g : Point} {c : ℕ → ℤ} {m : ℕ}
    (h : ∀ i < 145, |c i| ≤ (m:ℤ)) : |imageAt g c| ≤ 121 * (m:ℝ) := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  let J := (range 145).filter (· ∈ touched)
  have hj : J.card ≤ 121 :=
    (card_le_card (show J ⊆ touched from fun i hi => (mem_filter.mp hi).2)).trans touched_count
  have he : ∑ i ∈ range 145, |(c i:ℝ) * g.psi i| = ∑ i ∈ J, |(c i:ℝ) * g.psi i| := by
    unfold J
    rw [sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases hh : i ∈ touched
    · simp [hh]
    · simp [hh,Point.psi]
  rw [he]
  apply (sum_le_card_nsmul J _ (m:ℝ) ?_).trans
  · rw [nsmul_eq_mul]
    gcongr
    exact_mod_cast hj
  · intro i hi
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (g.psi_ok i)).trans
    exact_mod_cast h i (mem_range.mp (mem_filter.mp hi).1)

end


end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

open Finset
noncomputable section

def Rep (g : Point) (x : ℤ) (a : ℝ) (n : ℕ) : Prop :=
  ∃ c : ℕ → ℤ, x = fromDigits c ∧ a = imageAt g c ∧ ∀ i < 145, |c i| ≤ (n:ℤ)

def dmg (a b : ℕ) : ℕ := a - b + (b - a)

theorem dmg_abs (a b : ℕ) : (dmg a b : ℤ) = |(a:ℤ) - b| := by
  unfold dmg
  rw [abs_eq_max_neg]
  omega

theorem dmg_real (a b : ℕ) : (dmg a b : ℝ) = |(a:ℝ) - b| := by
  exact_mod_cast dmg_abs a b

namespace Rep

variable {g : Point} {x y : ℤ} {a b : ℝ} {m n : ℕ}

theorem atom (g : Point) (i : ℕ) (hi : i < 145) :
    Rep g ((base:ℤ)^i) (g.psi i) 1 := by
  refine ⟨fun j => if j = i then 1 else 0, ?_, ?_, ?_⟩
  · simp [fromDigits, hi]
  · simp [imageAt, hi]
  · intro j _
    by_cases h : j = i <;> simp [h]

theorem add (h : Rep g x a m) (k : Rep g y b n) : Rep g (x+y) (a+b) (m+n) := by
  obtain ⟨c, hx, ha, hc⟩ := h
  rw [hx,ha]
  obtain ⟨d, hy, hb, hd⟩ := k
  rw [hy,hb]
  refine ⟨fun j => c j + d j, ?_, ?_, ?_⟩
  · simp [fromDigits,add_mul,sum_add_distrib]
  · simp [imageAt,add_mul,sum_add_distrib]
  · intro j hj
    rw [Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hc j hj) (hd j hj))

theorem neg (h : Rep g x a m) : Rep g (-x) (-a) m := by
  obtain ⟨c, hx, ha, hc⟩ := h
  rw [hx,ha]
  exact ⟨fun j => -c j, (negDigits c).symm, by simp [imageAt,sum_neg_distrib],
    fun j hj => by simpa only [abs_neg] using hc j hj⟩

theorem sub (h : Rep g x a m) (k : Rep g y b n) : Rep g (x-y) (a-b) (m+n) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem scale (h : Rep g x a m) (n : ℕ) : Rep g (x*n) (a*n) (m*n) := by
  obtain ⟨c, hx, ha, hc⟩ := h
  rw [hx,ha]
  refine ⟨fun j => c j * n, ?_, ?_, ?_⟩
  · simp only [fromDigits,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp only [imageAt,Finset.sum_mul,Int.cast_mul,Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro j hj
    rw [Nat.cast_mul,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (hc j hj) (by positivity)

theorem scaleL (n : ℕ) (h : Rep g x a m) : Rep g (n*x) (n*a) (n*m) := by
  rw [mul_comm (n:ℤ),mul_comm (n:ℝ),mul_comm n]
  exact h.scale n

theorem signed (h : Rep g x a m) (u v : ℕ) :
    Rep g (x*((u:ℤ)-v)) (a*((u:ℝ)-v)) (m*dmg u v) := by
  rcases le_total v u with h₀|h₀
  · simpa only [dmg,Nat.sub_eq_zero_of_le h₀,add_zero,Nat.cast_sub h₀] using h.scale (u-v)
  · have he : dmg u v = v-u := by unfold dmg; omega
    rw [he, ← neg_sub (v:ℤ), ← neg_sub (v:ℝ), mul_neg, mul_neg]
    simpa only [Nat.cast_sub h₀] using (h.scale (v-u)).neg

theorem signedL (u v : ℕ) (h : Rep g x a m) :
    Rep g (((u:ℤ)-v)*x) (((u:ℝ)-v)*a) (dmg u v*m) := by
  rw [mul_comm _ x,mul_comm _ a,mul_comm _ m]
  exact h.signed u v

theorem lit (g : Point) (n : ℕ) : Rep g n n n := by
  simpa [Point.psi_zero] using (Rep.atom g 0 (by decide)).scale n

theorem enlarge (h : Rep g x a m) (hm : m ≤ n) : Rep g x a n := by
  obtain ⟨c, hx, ha, hc⟩ := h
  exact ⟨c,hx,ha,fun j hj => (hc j hj).trans (by exact_mod_cast hm)⟩

theorem impossible {p : Packed} {r : ℕ} (h : Rep g ((p.u:ℤ)-p.v) a p.n)
    (ht : p.check r = true) (ha : 128*(r:ℝ) ≤ a) (hr : 0 < r) : False := by
  obtain ⟨c,hc,hy,hn⟩ := h
  have hb := imageAt_bound (g := g) (packedAbs hc hn ht)
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hz := (abs_le.mp hb).2
  rw [← hy] at hz
  linarith only [ha,hp,hz]

end Rep
end


end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

open Finset
noncomputable section

def addr (i : Ix) := base ^ pos i

theorem addr_zero : addr 0 = 1 := by simp [addr,pos]
theorem Point.atIx_zero (g : Point) : g.atIx 0 = 1 := by simp [atIx]

theorem addr_prod (g : Point) (i j : Ix) :
    Rep g ((addr i:ℤ)*addr j) (g.atIx i*g.atIx j) 1 := by
  have h : pos i + pos j < 145 := by have := pos_lt i; have := pos_lt j; omega
  have z := Rep.atom g _ h
  rw [g.psi_key,pow_add] at z
  simpa only [addr,Nat.cast_pow] using z

theorem addr_atom (g : Point) (i : Ix) : Rep g (addr i) (g.atIx i) 1 := by
  simpa [addr_zero,Point.atIx_zero] using addr_prod g i 0

inductive Lin (g : Point) : ℤ → ℝ → ℕ → ℕ → ℝ → Prop where
  | atom (i : Ix) : Lin g (addr i) (g.atIx i) 1 (addr i*addr i) ((g.atIx i)^2)
  | add {x y a b m n u v q r} (p : Lin g x a m u q) (h : Lin g y b n v r) :
      Lin g (x+y) (a+b) (m+n) (u+v) (q+r)
  | neg {x a m u q} (p : Lin g x a m u q) : Lin g (-x) (-a) m u q
  | scale {x a m u q} (p : Lin g x a m u q) (n : ℕ) :
      Lin g (x*n) (a*n) (m*n) (u*n) (q*n)

namespace Lin

variable {g : Point} {x y : ℤ} {a b q r : ℝ} {m n u v : ℕ}

theorem zero (g : Point) : Lin g 0 0 0 0 0 := by
  simpa using (Lin.atom (g := g) 0).scale 0

theorem sub (p : Lin g x a m u q) (h : Lin g y b n v r) :
    Lin g (x-y) (a-b) (m+n) (u+v) (q+r) := by
  simpa only [sub_eq_add_neg] using p.add h.neg

theorem signed (p : Lin g x a m u q) (i j : ℕ) :
    Lin g (x*((i:ℤ)-j)) (a*((i:ℝ)-j)) (m*dmg i j) (u*dmg i j) (q*dmg i j) := by
  rcases le_total j i with h|h
  · have he : dmg i j = i-j := by unfold dmg; omega
    rw [he]
    simpa only [Nat.cast_sub h] using p.scale (i-j)
  · have he : dmg i j = j-i := by unfold dmg; omega
    rw [he, ← neg_sub (j:ℤ), ← neg_sub (j:ℝ), mul_neg, mul_neg]
    simpa only [Nat.cast_sub h] using (p.scale (j-i)).neg

theorem signedL (i j : ℕ) (p : Lin g x a m u q) :
    Lin g (((i:ℤ)-j)*x) (((i:ℝ)-j)*a) (dmg i j*m) (dmg i j*u) ((dmg i j:ℝ)*q) := by
  rw [mul_comm _ x,mul_comm _ a,mul_comm _ m,mul_comm _ u,mul_comm _ q]
  exact p.signed i j

theorem rep (p : Lin g x a m u q) : Rep g x a m := by
  induction p with
  | atom i => exact addr_atom _ _
  | add _ _ ih it => exact ih.add it
  | neg _ ih => exact ih.neg
  | scale _ _ ih => exact ih.scale _

theorem diag (p : Lin g x a m u q) : Rep g u q m := by
  induction p with
  | atom i => simpa [pow_two] using addr_prod g i i
  | add _ _ ih it => simpa only [Nat.cast_add] using ih.add it
  | neg _ ih => exact ih
  | scale _ _ ih => simpa only [Nat.cast_mul] using ih.scale _

theorem timesAtom (p : Lin g x a m u q) (i : Ix) :
    Rep g (x*addr i) (a*g.atIx i) m := by
  induction p with
  | atom j => exact addr_prod g j i
  | add _ _ ih it => rw [add_mul,add_mul]; exact ih.add it
  | neg _ ih => rw [neg_mul,neg_mul]; exact ih.neg
  | scale _ k ih => rw [mul_right_comm _ (k:ℤ),mul_right_comm _ (k:ℝ)]; exact ih.scale _

theorem prod (p : Lin g x a m u q) (h : Lin g y b n v r) :
    Rep g (x*y) (a*b) (m*n) := by
  induction h with
  | atom i => rw [mul_one]; exact p.timesAtom i
  | add _ _ ih it => rw [mul_add,mul_add,mul_add]; exact ih.add it
  | neg _ ih => rw [mul_neg,mul_neg]; exact ih.neg
  | scale _ k ih => rw [← mul_assoc,← mul_assoc,← mul_assoc]; exact ih.scale _

theorem bounds (p : Lin g x a m u q) : |a| ≤ m ∧ 0 ≤ q ∧ q ≤ m := by
  induction p with
  | atom i =>
    have ht := g.atIx_ok i
    rw [Nat.cast_one]
    exact ⟨ht,sq_nonneg _,by nlinarith [(abs_le.mp ht).1,(abs_le.mp ht).2]⟩
  | add _ _ ih it =>
    rw [Nat.cast_add]
    exact ⟨(abs_add_le _ _).trans (add_le_add ih.1 it.1),add_nonneg ih.2.1 it.2.1,
      (add_le_add ih.2.2 it.2.2)⟩
  | neg _ ih => simpa only [abs_neg] using ih
  | scale _ k ih =>
    rw [Nat.cast_mul,abs_mul,Nat.abs_cast]
    exact ⟨mul_le_mul_of_nonneg_right ih.1 (by positivity),mul_nonneg ih.2.1 (by positivity),
      mul_le_mul_of_nonneg_right ih.2.2 (by positivity)⟩

theorem prodAtomBound (p : Lin g x a m u q) (b : ℝ) :
    2 * |a*b| ≤ q + (m:ℝ)*b^2 := by
  rw [abs_mul]
  induction p with
  | atom i =>
    rw [Nat.cast_one,one_mul]
    nlinarith [sq_nonneg (|g.atIx i|-|b|),sq_abs (g.atIx i),sq_abs b]
  | @add _ _ c d _ _ _ _ _ _ h k ih it =>
    rw [Nat.cast_add]
    have he := mul_le_mul_of_nonneg_right (abs_add_le c d) (abs_nonneg b)
    linarith only [he,ih,it]
  | neg _ ih => simpa only [abs_neg] using ih
  | scale _ k ih =>
    rw [Nat.cast_mul,abs_mul,Nat.abs_cast]
    linarith only [mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg (α := ℝ) k)]

theorem prodBound (p : Lin g x a m u q) (h : Lin g y b n v r) :
    2 * |a*b| ≤ q*n + (m:ℝ)*r := by
  induction h with
  | atom i => rw [Nat.cast_one,mul_one]; exact p.prodAtomBound _
  | @add _ _ c d _ _ _ _ _ _ _ _ ih it =>
    rw [Nat.cast_add,mul_add a]
    have he := abs_add_le (a*c) (a*d)
    linarith only [he,ih,it]
  | neg _ ih => simpa only [mul_neg,abs_neg] using ih
  | scale _ k ih =>
    rw [← mul_assoc a, abs_mul _ (k:ℝ), Nat.abs_cast,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg (α := ℝ) k)]

end Lin
end


end BDH

/-
SPDX-License-Identifier: Apache-2.0
Balanced bisections in graphs without a four-clique.
See the entry module for credits, notices and the license.
Upstream reference lsernau/abc-lean
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
-/

namespace BDH

noncomputable section

def Envelope (g : Point) (u n : ℕ) (a : ℝ) : Prop :=
  ∃ z : ℝ, Rep g u z (2*n) ∧ 2*|a| ≤ z ∧ z ≤ 2*(n:ℝ)

namespace Envelope

variable {g : Point} {a b : ℝ} {u v n m k : ℕ}

theorem zero (g : Point) : Envelope g 0 0 0 := by
  refine ⟨0,?_,by norm_num,by norm_num⟩
  simpa using Rep.lit g 0

theorem bound (h : Envelope g u n a) : |a| ≤ (n:ℝ) := by
  obtain ⟨_,_,ha,hb⟩ := h
  linarith only [ha,hb]

theorem neg (h : Envelope g u n a) : Envelope g u n (-a) := by
  simpa only [Envelope,abs_neg] using h

theorem add (h : Envelope g u n a) (p : Envelope g v m b) :
    Envelope g (u+v) (n+m) (a+b) := by
  obtain ⟨z,hz,h₁,h₂⟩ := h
  obtain ⟨w,hw,k₁,k₂⟩ := p
  refine ⟨z+w,?_,?_,?_⟩
  · simpa only [Nat.cast_add,mul_add] using hz.add hw
  · linarith only [h₁,k₁,abs_add_le a b]
  · rw [Nat.cast_add]
    linarith only [h₂,k₂]

theorem sub (h : Envelope g u n a) (p : Envelope g v m b) :
    Envelope g (u+v) (n+m) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add p.neg

theorem scale (h : Envelope g u n a) (hb : |b| ≤ (k:ℝ)) :
    Envelope g (u*k) (n*k) (a*b) := by
  obtain ⟨z,hz,h₁,h₂⟩ := h
  refine ⟨z*k,?_,?_,?_⟩
  · simpa only [Nat.cast_mul,mul_assoc] using hz.scale k
  · rw [abs_mul,← mul_assoc]
    exact mul_le_mul h₁ hb (abs_nonneg b) ((by positivity : 0 ≤ 2*|a|).trans h₁)
  · rw [Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)

theorem scaleL (hb : |b| ≤ (k:ℝ)) (h : Envelope g u n a) :
    Envelope g (k*u) (k*n) (b*a) := by
  rw [mul_comm k u,mul_comm k n,mul_comm b]
  exact h.scale hb

theorem linearProd {x y : ℤ} {p q : ℝ}
    (h : Lin g x a n u p) (l : Lin g y b m v q) :
    Envelope g (u*m+n*v) (n*m) (a*b) := by
  refine ⟨p*m + n*q, ?_, h.prodBound l, ?_⟩
  · have he := (h.diag.scale m).add (l.diag.scaleL n)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,two_mul]
    exact he
  · rw [Nat.cast_mul,two_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right h.bounds.2.2 (by positivity))
      (mul_le_mul_of_nonneg_left l.bounds.2.2 (by positivity))

end Envelope

def Jet.real (x : Jet) : ℝ := (x.z:ℝ)-x.y
def Jet.magnitude (x : Jet) : ℕ := dmg x.z x.y
def Jet.linear (x : Jet) : ℤ := (x.l:ℤ)-x.m
def Jet.second (x : Jet) : ℤ := (x.j:ℤ)-x.k

theorem Jet.real_abs (x : Jet) : |x.real| = (x.magnitude:ℝ) := (dmg_real _ _).symm

def Accurate (g : Point) (x : Jet) (a : ℝ) : Prop :=
  ∃ l q e w : ℝ, Lin g x.linear l x.a x.u w ∧ Rep g x.second q x.b ∧
    Envelope g x.v x.b q ∧ Envelope g x.w x.r e ∧ a = x.real + l + q + e

theorem plusN (a b : ℕ) : Nat.add a b = a+b := rfl
theorem timesN (a b : ℕ) : Nat.mul a b = a*b := rfl

theorem addr_succ (i : ℕ) (hi : i < 10) : addr ⟨i+1, by omega⟩ = sid i := by
  have h : pos ⟨i+1,by omega⟩ = mark i := by simp [pos]
  rw [addr,h]
  change _ = 1 <<< (stride * mark i)
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]
  rw [show (2:ℕ)^stride = base by decide +kernel]

theorem atIx_succ (g : Point) (i : ℕ) (hi : i < 10) :
    g.atIx ⟨i+1,by omega⟩ = g.t i := by simp [Point.atIx]

theorem Lin.variableAt (g : Point) (i : ℕ) (hi : i < 10) :
    Lin g (sid i) (g.t i) 1 (sid i*sid i) ((g.t i)^2) := by
  simpa only [addr_succ i hi,atIx_succ g i hi] using (Lin.atom (g:=g) ⟨i+1,by omega⟩)

namespace Accurate
variable {g : Point} {a b : ℝ} {x y : Jet}

theorem lit (g : Point) (n : ℕ) : Accurate g (Jet.val n) n := by
  refine ⟨0,0,0,0,?_,?_,Envelope.zero _,Envelope.zero _,?_⟩
  · simpa [Jet.linear,Jet.val] using Lin.zero g
  · simpa [Jet.second,Jet.val] using Rep.lit g 0
  · simp [Jet.real,Jet.val]

theorem box (g : Point) (i z h : ℕ) (hi : i < 10) :
    Accurate g (Jet.box i z h) ((z:ℝ) + h*g.t i) := by
  refine ⟨g.t i*h,0,0,(g.t i)^2*h,?_,?_,Envelope.zero _,Envelope.zero _,?_⟩
  · have he := (Lin.variableAt g i hi).scale h
    simp only [Jet.box,Jet.linear, timesN,Nat.cast_mul,Nat.cast_zero,sub_zero]
    rw [mul_comm (h:ℤ),mul_comm (h*sid i) (sid i),mul_comm h,← mul_assoc]
    simpa using he
  · simpa [Jet.second,Jet.box] using Rep.lit g 0
  · simp [Jet.real,Jet.box,mul_comm]

end Accurate
end


end BDH
