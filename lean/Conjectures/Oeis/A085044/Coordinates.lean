import Mathlib
import Conjectures.Oeis.A085044.Layers

/- SPDX-License-Identifier: Apache-2.0 -/

/- BitValTable -/

namespace Winter.BitVal
open Concrete FiveBox

/-- The zeroth layer contributes a multiple of the full modulus. The
    order of the two pairs reverses in the second group of blocks. -/
def power (s : Bool) (i : Layer) (v : Bool) : ℕ :=
  if i = 0 then 16 else
    (if s then ![0,4,7,0,1] i else ![0,0,1,4,7] i) + 8*v.toNat

def powers (s a b c d : Bool) : Layer → ℕ :=
  fun i => power s i (![false,a,b,c,d] i)

def low (f : Layer → ℕ) (j : Layer) : ℕ :=
  min (min (if j = 1 then 16 else f 1) (if j = 2 then 16 else f 2))
    (min (if j = 3 then 16 else f 3) (if j = 4 then 16 else f 4))

def excess (f : Layer → ℕ) (j : Layer) : ℕ := low f j - low f 0

def pairValue (s a b c d k : Bool) : ℕ :=
  if s then (if k then FiveLayers.b2 else FiveLayers.b1) (row c d a b)
  else (if k then FiveLayers.b1 else FiveLayers.b2) (row a b c d)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem table : ∀ s a b c d : Bool, let f := powers s a b c d
    (∀ j : Layer,
      low f 0 ≤ low f j ∧ low f j < 16 ∧
      ∃ i : Layer, i ≠ j ∧ f i = low f j ∧
        ∀ l : Layer, l ≠ i → l = j ∨ low f j < f l) ∧
    (∀ k : Bool, (excess f (left k)+1)*(excess f (right k)+1) = pairValue s a b c d k)
    := by decide +kernel

def exps (b : Blocks) (g : Word) :=
  powers b.1 (dig g 1 b) (dig g 2 b) (dig g 3 b) (dig g 4 b)

lemma specializes (b : Blocks) (g : Word) (i : Layer) :
    power b.1 i (dig g i b) = exps b g i := by
  fin_cases i <;> rfl

lemma first_at_zero (b : Blocks) (g : Word) :
    exps b g 0 = 16 := by rfl

theorem unique (b : Blocks) (g : Word) (j : Layer) :
    low (exps b g) 0 ≤ low (exps b g) j ∧ low (exps b g) j < 16 ∧
    ∃ i : Layer, i ≠ j ∧ exps b g i = low (exps b g) j ∧
      ∀ l : Layer, l ≠ i → l = j ∨ low (exps b g) j < exps b g l :=
  (table b.1 (dig g 1 b) (dig g 2 b) (dig g 3 b) (dig g 4 b)).1 j

theorem pair (b : Blocks) (g : Word) (k : Bool) :
    (excess (exps b g) (left k)+1)*(excess (exps b g) (right k)+1) = qb g b k :=
  (table b.1 (dig g 1 b) (dig g 2 b) (dig g 3 b) (dig g 4 b)).2 k

end Winter.BitVal

/- BitValues -/

namespace Winter
open Finset Concrete FiveBox Simultaneous BitVal
theorem bit_data (r q : ℕ) (hr : 3 < r) (hq : Nat.Prime q) (big : 2*r < q)
    (b : Blocks) :
    ∃ (w : Family) (u : Word → ℕ) (e : Word → Layer → ℕ),
      (∀ g, u g < 16) ∧ (∀ g j, u g + e g j < 16) ∧ (∀ g, e g 0 = 0) ∧
      (∀ g d, (e g (left d)+1)*(e g (right d)+1) = qb g b d) ∧
      ∀ (W : Family), (∀ i x, W i x ≡ w i x [MOD q^16]) →
        ∀ (P : ℕ), q^16 ∣ P →
          (∀ g, Exact q (u g) (P+delta W g)) ∧
          ∀ (O : ℕ), q^16 ∣ O → ∀ (g : Word) (j : Layer) (a : ℕ),
            (a:ℤ) = raw r W P O g j → Exact q (u g+e g j) a := by
  let w : Family := fun i x => q^(BitVal.power b.1 i (x b))
  let u := fun g => low (exps b g) 0
  let e := fun g => excess (exps b g)
  have plus (g : Word) (j : Layer) : u g + e g j = low (exps b g) j :=
    Nat.add_sub_of_le (BitVal.unique b g j).1
  refine ⟨w,u,e,fun g => (BitVal.unique b g 0).2.1,?_,?_,BitVal.pair b,?_⟩
  · intro g j
    rw [plus]
    exact (BitVal.unique b g j).2.1
  · intro g
    exact Nat.sub_self _
  intro W hw P hP
  have wcong (g : Word) (i : Layer) :
      W i (dig g i) ≡ q^(exps b g i) [MOD q^16] := by
    rw [← specializes]
    exact hw i (dig g i)
  have pcong : (q:ℤ)^16 ∣ (P:ℤ) := by exact_mod_cast hP
  constructor
  · intro g
    obtain ⟨_,lt,i,_,eq,rest⟩ := BitVal.unique b g 0
    refine one_term hq.pos lt (fun l => W l (dig g l)) (exps b g)
      (fun _ => 1) (P:ℤ) (wcong g) ?_ pcong i eq ?_ ?_
    · simp only [delta,Nat.cast_add,Nat.cast_sum,one_mul]
    · exact_mod_cast hq.not_dvd_one
    · intro l ne
      rcases rest l ne with z | t
      · subst l
        right
        rw [first_at_zero]
        exact lt
      · exact Or.inr t
  · intro O hO g j a ha
    rw [plus]
    obtain ⟨_,lt,i,ne,eq,rest⟩ := BitVal.unique b g j
    have ocong : (q:ℤ)^16 ∣ (O:ℤ) := by exact_mod_cast hO
    refine one_term hq.pos lt (fun l => W l (dig g l)) (exps b g)
      (fun l => (height r j:ℤ) - height r l) ((O:ℤ) + (height r j:ℤ)*P)
      (wcong g) ha (dvd_add ocong (dvd_mul_of_dvd_right pcong _))
      i eq (height_unit hr big j i ne) ?_
    intro l nl
    rcases rest l nl with z | t
    · subst l
      exact Or.inl (sub_self _)
    · exact Or.inr t

end Winter

/- Disperse -/

namespace Winter
open Finset Concrete FiveBox

private theorem nat_in_mod {x y p : ℕ} (hx : x < p) (hy : y < p)
    (e : (x : ZMod p) = (y : ZMod p)) : x = y := by
  have t : x % p = y % p := (ZMod.natCast_eq_natCast_iff x y p).mp e
  rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at t

/-- Give each component its own auxiliary prime. The prescribed residues
    modulo M are unchanged. -/
theorem separate {r M : ℕ} (hr : 3 < r) (hm : 0 < M) (A : Family) :
    ∃ W : Family, (∀ i x, W i x ≡ A i x [MOD M]) ∧ Function.Injective (delta W) ∧
      ∀ (g h : Word) (j : Layer), offset r W g j = offset r W h j → node g j = node h j := by
  classical
  obtain ⟨p,inj,pr,big⟩ := newPrimes (Layer × Digit) (M+2*r)
  let D := ∏ k, p k
  have cp : M.Coprime D := by
    apply Nat.coprime_prod_right_iff.mpr
    intro k _
    exact (pr k).coprime_iff_not_dvd.mpr
      (fun h => by have := Nat.le_of_dvd hm h; have := big k; omega) |>.symm
  have build (i : Layer) (x : Digit) : ∃ u : ℕ, u ≡ A i x [MOD M] ∧
      ∀ k, (u : ZMod (p k)) = if (i,x) = k then 1 else 0 := by
    obtain ⟨s,hs⟩ := prescribed p inj pr (fun k => if (i,x) = k then 1 else 0) (fun _ => 1)
    obtain ⟨t,ta,tb⟩ := Nat.chineseRemainder cp (A i x) s
    refine ⟨t,ta,fun k => ?_⟩
    have st : s ≡ (if (i,x) = k then 1 else 0) [MOD p k] := by simpa using hs k
    have eq := (tb.of_dvd (dvd_prod_of_mem p (mem_univ k))).trans st
    simpa only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
  choose W hW Wmod using build
  have off (g h : Word) (i : Layer) (j : Layer) :
      (offset r W h j : ZMod (p (i,dig g i))) =
        ((height r j:ZMod (p (i,dig g i)))-height r i) *
          (if dig h i = dig g i then 1 else 0) := by
    unfold offset
    push_cast
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [Wmod]
    · intro k _ ne
      simp [Wmod,ne]
  have val (g h : Word) (i : Layer) :
      (delta W h : ZMod (p (i,dig g i))) = if dig h i = dig g i then 1 else 0 := by
    unfold delta
    rw [Nat.cast_sum,sum_eq_single_of_mem i (mem_univ i)]
    · simp [Wmod]
    · intro k _ ne
      simp [Wmod,ne]
  refine ⟨W,hW,?_,?_⟩
  · intro g h e
    apply dig_inj
    intro i
    have hp := (pr (i,dig g i)).one_lt
    by_contra ne
    have t := val g g i
    rw [e,val g h i,ite_eq_right (Ne.symm ne),ite_eq_left rfl] at t
    have t0 : ((0:ℕ) : ZMod (p (i,dig g i))) = ((1:ℕ) : ZMod (p (i,dig g i))) := by
      simpa only [Nat.cast_zero,Nat.cast_one] using t
    exact Nat.zero_ne_one (nat_in_mod (by omega) hp t0)
  · intro g h j e
    apply (face _ _ _).mpr
    intro i ne
    by_contra nd
    have t := off g g i j
    rw [e,off g h i j,ite_eq_right (Ne.symm nd),mul_zero,ite_eq_left rfl,mul_one] at t
    have l := big (i,dig g i)
    exact ne (level_inj hr (nat_in_mod (lt_of_le_of_lt (level_cap hr j) (by omega))
      (lt_of_le_of_lt (level_cap hr i) (by omega)) (sub_eq_zero.mp t.symm))).symm
end Winter

/- Seed -/

namespace Winter
open Finset Concrete FiveBox Simultaneous SieveStart

def smalls (Y : ℕ) := (range (Y+1)).filter Nat.Prime
theorem inSm {p Y : ℕ} : p ∈ smalls Y ↔ p.Prime ∧ p ≤ Y := by
  simp only [smalls,mem_filter,mem_range,Nat.lt_succ_iff,and_comm]

def liftExp (n p : ℕ) := n.factorization p + 16
theorem leLift (n p : ℕ) : 16 ≤ liftExp n p := by unfold liftExp; omega

structure Seed (n : ℕ) where
  r : ℕ
  rp : r.Prime
  hr : 3 < r
  rn : n < r
  q : Blocks → ℕ
  iq : Function.Injective q
  pq : ∀ b, (q b).Prime
  lq : ∀ b, 2*r < q b
  Y : ℕ
  yr : 2*r+1 ≤ Y
  yq : ∀ b, q b ≤ Y
  ynode : Fintype.card Node ≤ Y
  yword : Fintype.card Word ≤ Y
  W : Family
  di : Function.Injective (delta W)
  fi : ∀ (g h : Word) (j : Layer), offset r W g j = offset r W h j → node g j = node h j
  u : Blocks → Word → ℕ
  bit : Blocks → Word → Layer → ℕ
  ub : ∀ b g, u b g < 16
  zero : ∀ b g, bit b g 0 = 0
  bits : ∀ b g d, (bit b g (left d)+1)*(bit b g (right d)+1) = qb g b d
  plain : ∀ p ∈ smalls Y, (∀ b, p ≠ q b) → ∀ i x, p^(liftExp n p) ∣ W i x
  rootQ : ∀ b P, (q b)^16 ∣ P → ∀ g, Exact (q b) (u b g) (P+delta W g)
  shiftQ : ∀ b P, (q b)^16 ∣ P → ∀ O, (q b)^16 ∣ O → ∀ g j (a : ℕ),
    (a:ℤ) = raw r W P O g j → Exact (q b) (u b g+bit b g j) a

theorem seed_exists (n : ℕ) : Nonempty (Seed n) := by
  classical
  obtain ⟨r,rr,pr⟩ := Nat.exists_infinite_primes (n+4)
  have hr : 3 < r := by omega
  obtain ⟨q,iq,pq,lq⟩ := newPrimes Blocks (2*r)
  let Y := 2*r + 1 + univ.sup q + Fintype.card Node + Fintype.card Word
  have yq (b : Blocks) : q b ≤ Y := by
    have : q b ≤ univ.sup q := le_sup (f := q) (mem_univ b)
    unfold Y
    omega
  choose w u e hu _he zero bits ev using
    (fun b : Blocks => bit_data r (q b) hr (pq b) (lq b) b)
  let s := smalls Y
  have ps : ∀ p ∈ s, Nat.Prime p := fun p hp => (inSm.mp hp).1
  let M := moduli s (liftExp n)
  let z : Family := fun _ _ => 0
  let f := Function.extend q w (fun _ => z)
  have aux (i : Layer) (x : Digit) : ∃ a : ℕ, ∀ p ∈ s,
      a ≡ f p i x [MOD p^liftExp n p] := by
    obtain ⟨t,h⟩ := Nat.chineseRemainderOfFinset (fun p => f p i x)
      (fun p => p^liftExp n p) s (fun p hp => pow_ne_zero _ (ps p hp).ne_zero)
      (fun p hp q hq hn => Nat.coprime_pow_primes _ _ (ps p hp) (ps q hq) hn)
    exact ⟨t,h⟩
  choose A hA using aux
  obtain ⟨W,c,di,fi⟩ := separate hr (show 0 < M from positive ps _) A
  have cong (i : Layer) (x : Digit) (p : ℕ) (hp : p ∈ s) :
      W i x ≡ f p i x [MOD p^liftExp n p] :=
    ((c i x).of_dvd (dvd_prod_of_mem (fun t => t^liftExp n t) hp)).trans (hA i x p hp)
  have res (b : Blocks) (i : Layer) (x : Digit) :
      W i x ≡ w b i x [MOD (q b)^16] := by
    have hg := cong i x (q b) (inSm.mpr ⟨pq b,yq b⟩)
    have fz : f (q b) = w b := iq.extend_apply w _ b
    rw [fz] at hg
    exact hg.of_dvd (pow_dvd_pow _ (leLift _ _))
  refine ⟨⟨r,pr,hr,by omega,q,iq,pq,lq,Y,by unfold Y; omega,yq,
    by unfold Y; omega,by unfold Y; omega,W,di,fi,u,e,hu,zero,bits,?_,
    fun b P hp => (ev b W (res b) P hp).1,
    fun b P hp => (ev b W (res b) P hp).2⟩⟩
  intro p hp hn i x
  have c0 : ¬ ∃ b, q b = p := fun ⟨b,hb⟩ => hn b hb.symm
  have fz : f p = z := by simp [f,c0]
  have hc := cong i x p hp
  rw [fz] at hc
  exact Nat.modEq_zero_iff_dvd.mp hc

end Winter

/- Plan -/

namespace Winter
open Finset Concrete FiveBox Simultaneous

structure Plan {n : ℕ} (A : Seed n) where
  Y' : ℕ
  grow : A.Y ≤ Y'
  caps : ∀ g i, (offset A.r A.W g i).natAbs * 2 ≤ Y'
  P : ℕ
  huge : Y' < P
  unit : ∀ p ∈ smalls A.Y, (∀ b, p ≠ A.q b) → P ≡ 1 [MOD p^(liftExp n p)]
  qdiv : ∀ b, (A.q b)^16 ∣ P
  R : Word → Finset ℕ
  z : Word → Count
  prime : ∀ g, ∀ p ∈ R g, Nat.Prime p
  large : ∀ g, ∀ p ∈ R g, Y' < p
  alone : ∀ g h, g ≠ h → Disjoint (R g) (R h)
  size : ∀ g, (R g).card = 113072 + cnt (z g)
  decomp : ∀ g, P + delta A.W g = (∏ b : Blocks, (A.q b)^(A.u b g)) * ∏ p ∈ R g, p

end Winter

/- CoordLine -/

namespace Winter.Coord
open Finset Concrete FiveBox
variable {n : ℕ} {A : Seed n} (F : Plan A) (O : ℕ)

def shift (v : Node) :=
  (raw A.r A.W F.P O (fill v) v.1).toNat

theorem eq (large : F.Y' ≤ O) (g : Word) (i : Layer) :
    (shift F O (node g i) : ℤ) = raw A.r A.W F.P O g i := by
  change ((raw A.r A.W F.P O (fill (node g i)) i).toNat : ℤ) = _
  have a : node (fill (node g i)) i = node g i := back (node g i)
  unfold raw
  rw [offset_eq A.r A.W _ _ i a]
  apply Int.toNat_of_nonneg
  have non : (0:ℤ) ≤ (height A.r i:ℤ) * F.P := by positivity
  have b := F.caps g i
  omega

theorem line (large : F.Y' ≤ O) (g : Word) (i : Layer) :
    (shift F O (node g i) : ℤ) = (shift F O (node g 0) : ℤ) +
      ((height A.r i:ℤ) - A.r) * ((F.P + delta A.W g:ℕ) : ℤ) := by
  have t : offset A.r A.W g i - offset A.r A.W g 0 =
      ((height A.r i:ℤ) - A.r) * (delta A.W g : ℤ) := by
    unfold offset delta
    rw [height0, ← sum_sub_distrib, Nat.cast_sum, mul_sum]
    refine sum_congr rfl (fun l _ => ?_)
    ring
  rw [eq F O large,eq F O large]
  unfold raw
  rw [height0, Nat.cast_add]
  linear_combination t

theorem ascend {i j : Layer} (lt : height A.r i < height A.r j) (g h : Word) :
    raw A.r A.W F.P O g i < raw A.r A.W F.P O h j := by
  have lower : ((height A.r i:ℤ)+1)*F.P ≤ (height A.r j:ℤ)*F.P :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  rw [add_mul,one_mul] at lower
  have a := F.caps g i
  have b := F.caps h j
  have c := F.huge
  unfold raw
  omega

theorem inj (large : F.Y' ≤ O) : Function.Injective (shift F O) := by
  intro v w h
  have z : raw A.r A.W F.P O (fill v) v.1 = raw A.r A.W F.P O (fill w) w.1 := by
    rw [← eq F O large, ← eq F O large, back v, back w,h]
  rcases lt_trichotomy (height A.r v.1) (height A.r w.1) with lower | e | upper
  · exact False.elim (ne_of_lt (ascend F O lower _ _) z)
  · have same := level_inj A.hr e
    unfold raw at z
    rw [same] at z
    have t := A.fi _ _ _ (add_left_cancel z)
    rwa [back w, ← same, back v] at t
  · exact False.elim (ne_of_lt (ascend F O upper _ _) z.symm)

theorem isolated (large : F.Y' ≤ O) (g : Word) (p : ℕ) (hp : p ∈ F.R g)
    (v : Node) (ne : v ≠ node g v.1) :
    ¬ shift F O v ≡ shift F O (node g v.1) [MOD p] := by
  intro congr
  have d := Nat.modEq_iff_dvd.mp congr
  have hv : (shift F O v:ℤ) = raw A.r A.W F.P O (fill v) v.1 := by
    rw [← eq F O large,back v]
  rw [eq F O large,hv] at d
  unfold raw at d
  rw [add_sub_add_left_eq_sub] at d
  have d0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by
    have := F.large g p hp
    have a := F.caps g v.1
    have b := F.caps (fill v) v.1
    omega)
  have t := A.fi _ _ _ (sub_eq_zero.mp d0)
  rw [back v] at t
  exact ne t.symm

end Winter.Coord

/- CoordMod -/

namespace Winter.Coord
open Finset Concrete FiveBox Simultaneous
variable {n : ℕ} {A : Seed n} (F : Plan A) (O : ℕ)

theorem shift_exists : ∃ O : ℕ, F.Y' ≤ O ∧ ∀ p ∈ smalls A.Y, p^liftExp n p ∣ O := by
  let D := ∏ p ∈ smalls A.Y, p^liftExp n p
  have pos : 0 < D := prod_pos fun p h => pow_pos (inSm.mp h).1.pos _
  refine ⟨F.Y' * D,le_mul_of_one_le_right (Nat.zero_le _) pos, fun p h => ?_⟩
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ h) _

theorem mod_height (large : F.Y' ≤ O) {p : ℕ} (hp : p ∈ smalls A.Y)
    (away : ∀ b, p ≠ A.q b) (ho : p^liftExp n p ∣ O) (v : Node) :
    shift F O v ≡ height A.r v.1 [MOD p^liftExp n p] := by
  have u := Nat.modEq_iff_dvd.mp (F.unit p hp away).symm
  rw [Nat.cast_one] at u
  have off : ((p^liftExp n p:ℕ):ℤ) ∣ offset A.r A.W (fill v) v.1 := by
    apply dvd_sum
    intro i _
    apply dvd_mul_of_dvd_right
    exact_mod_cast A.plain p hp away i (dig (fill v) i)
  have main := dvd_add (dvd_add (show ((p^liftExp n p:ℕ):ℤ) ∣ (O:ℤ) by exact_mod_cast ho)
    (dvd_mul_of_dvd_right u (height A.r v.1:ℤ))) off
  have e := eq F O large (fill v) v.1
  rw [back] at e
  symm
  apply Nat.modEq_iff_dvd.mpr
  rw [e]
  unfold raw
  convert main using 1
  ring

noncomputable def box (S : Seed n) : Finset ℕ := by
  classical
  exact (smalls S.Y).filter fun p => p ≠ S.r ∧ ∀ b, p ≠ S.q b

theorem inBox {p : ℕ} : p ∈ box A ↔ p ∈ smalls A.Y ∧ p ≠ A.r ∧ ∀ b, p ≠ A.q b :=
  mem_filter

theorem included (hn : 0 < n) (S : Seed n) : n.primeFactors ⊆ box S := by
  intro p hp
  have d := Nat.mem_primeFactors.mp hp
  have le := Nat.le_of_dvd hn d.2.1
  have sr := S.rn
  have sy := S.yr
  refine inBox.mpr ⟨inSm.mpr ⟨d.1,by omega⟩,by omega,fun b => ?_⟩
  have := S.lq b
  omega

theorem two (S : Seed n) : 2 ∈ box S := by
  have sr := S.hr
  have sy := S.yr
  refine inBox.mpr ⟨inSm.mpr ⟨Nat.prime_two,by omega⟩,by omega,fun b => ?_⟩
  have := S.lq b
  omega

theorem sep (g : Word) (p : ℕ) (hp : p ∈ F.R g) :
    p ∉ box A ∧ p ≠ A.r ∧ (∀ b, p ≠ A.q b) := by
  have big := lt_of_le_of_lt F.grow (F.large g p hp)
  have sy := A.yr
  refine ⟨fun h => big.not_ge (inSm.mp (inBox.mp h).1).2,by omega,fun b => ?_⟩
  have := A.yq b
  omega

end Winter.Coord

/- CoordLocal -/

namespace Winter.Coord
open Finset Concrete FiveBox Simultaneous

theorem transfer {x y p e L : ℕ} (lt : e < L)
    (cong : x ≡ y [MOD p^L]) (ey : Exact p e y) : Exact p e x :=
  ⟨(cong.dvd_iff (pow_dvd_pow p lt.le)).mpr ey.1,
    fun top => ey.2 ((cong.dvd_iff (pow_dvd_pow p lt)).mp top)⟩

theorem separated {r p : ℕ} (hr : 3 < r) (hp : p.Prime) (i : Layer)
    (hi : i ≠ 0) (sep : i = 3 ∨ i = 4 → ¬p ∣ r) :
    ¬height r i ≡ r [MOD p] := by
  intro con
  have dv := Nat.modEq_iff_dvd.mp con
  have unit : ¬(p:ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  fin_cases i
  · exact hi rfl
  · have h : (r:ℤ) - height r 1 = 1 := by simp [height]; omega
    exact unit (h ▸ dv)
  · have t : (r:ℤ) - height r 2 = -1 := by simp [height]
    have d : (p:ℤ) ∣ -1 := t ▸ dv
    exact unit (dvd_neg.mp d)
  · have t : (r:ℤ) - height r 3 = r := by simp [height]
    have d : (p:ℤ) ∣ (r:ℤ) := t ▸ dv
    exact sep (Or.inl rfl) (by exact_mod_cast d)
  · have t : (r:ℤ) - height r 4 = -(r:ℤ) := by simp [height]; ring
    have d : (p:ℤ) ∣ -(r:ℤ) := t ▸ dv
    have rdiv : (p:ℤ) ∣ (r:ℤ) := dvd_neg.mp d
    exact sep (Or.inr rfl) (by exact_mod_cast rdiv)

theorem self_height {r : ℕ} (hr : 3 < r) (hp : r.Prime) (i : Layer) :
    Exact r (rowExtra i) (r+height r i) := by
  have good (k : ℕ) (pos : 0 < k) (small : k < r) : Exact r 1 (r*k) := by
    refine ⟨by rw [pow_one]; exact dvd_mul_right _ _,?_⟩
    intro top
    rw [show 1+1 = 2 from rfl,sq] at top
    exact (not_le_of_gt small) (Nat.le_of_dvd pos ((mul_dvd_mul_iff_left hp.ne_zero).mp top))
  by_cases h : i = 0 ∨ i = 3 ∨ i = 4
  · rw [rowExtra,ite_eq_left h]
    rcases h with h | h | h
    · rw [h,height0, ← mul_two]
      exact good 2 (by decide) (by omega)
    · rw [h,show r+height r 3 = r*1 by simp [height]]
      exact good 1 (by decide) (by omega)
    · rw [h,show r+height r 4 = r*3 by simp [height]; ring]
      exact good 3 (by decide) hr
  rw [rowExtra,ite_eq_right h]
  exact HighVal.away (dvd_add dvd_rfl dvd_rfl)
    (separated hr hp i (fun z => h (Or.inl z)) (fun z => False.elim (h (Or.inr z))))

theorem base_height {p r : ℕ} (hr : 3 < r) (rp : r.Prime) (hp : p.Prime)
    (ne : p ≠ r) (n : ℕ) :
    ∃ a, ∀ i : Layer, Exact p (if i = 0 then n.factorization p + 1 else 0)
      (a + height r i) := by
  obtain ⟨a,h⟩ := HighVal.force hp (n.factorization p + 1) r
  refine ⟨a,fun i => ?_⟩
  by_cases z : i = 0
  · rw [ite_eq_left z,z,height0]
    exact h
  rw [ite_eq_right z]
  have sep : ¬p ∣ r := fun d => ne (((Nat.dvd_prime rp).mp d).resolve_left hp.ne_one)
  exact HighVal.away (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero _)) h.1)
    (separated hr hp i z (fun _ => sep))

end Winter.Coord

/- Coordinates -/

namespace Winter
open Finset Concrete FiveBox Simultaneous

theorem frame_from_plan {n : ℕ} (hn : 0 < n) (A : Seed n) (F : Plan A) :
    Nonempty (Frame n) := by
  obtain ⟨O,large,ho⟩ := Coord.shift_exists F
  refine ⟨{
    r := A.r
    rp := A.rp
    hr := A.hr
    q := A.q
    iq := A.iq
    pq := A.pq
    lq := A.lq
    B := Coord.box A
    pr := fun _ h => (inSm.mp (Coord.inBox.mp h).1).1
    inc := Coord.included hn A
    two := Coord.two A
    noR := fun h => (Coord.inBox.mp h).2.1 rfl
    noQ := fun b h => (Coord.inBox.mp h).2.2 b rfl
    away := ?_
    u := A.u
    bit := A.bit
    zero := A.zero
    bits := A.bits
    D := fun g => F.P + delta A.W g
    pos := fun _ => Nat.add_pos_left (lt_of_le_of_lt (Nat.zero_le _) F.huge) _
    z := F.z
    R := F.R
    rprime := F.prime
    rbig := fun g p h => lt_of_le_of_lt (A.yr.trans F.grow) (F.large g p h)
    sep := Coord.sep F
    alone := F.alone
    size := F.size
    decomp := F.decomp
    shift := Coord.shift F O
    inj := Coord.inj F O large
    line := Coord.line F O large
    localB := ?_
    localR := ?_
    localQ := ?_
    isolated := Coord.isolated F O large
  }⟩
  · intro p hp np nr nq
    refine lt_of_le_of_lt A.ynode (lt_of_not_ge (fun le => np ?_))
    exact Coord.inBox.mpr ⟨inSm.mpr ⟨hp,le⟩,nr,nq⟩
  · intro p hp
    obtain ⟨small,nr,nq⟩ := Coord.inBox.mp hp
    obtain ⟨a,h⟩ := Coord.base_height A.hr A.rp (inSm.mp small).1 nr n
    refine ⟨a,fun v => ?_⟩
    refine Coord.transfer ?_ ((Coord.mod_height F O large small nq (ho p small) v).add_left a)
      (h v.1)
    unfold liftExp
    split <;> omega
  · have small : A.r ∈ smalls A.Y :=
      inSm.mpr ⟨A.rp,by have := A.yr; omega⟩
    have nq : ∀ b, A.r ≠ A.q b := by
      intro b
      have := A.lq b
      omega
    refine ⟨A.r,fun v => ?_⟩
    refine Coord.transfer ?_ ((Coord.mod_height F O large small nq (ho A.r small) v).add_left A.r)
      (Coord.self_height A.hr A.rp v.1)
    unfold rowExtra liftExp
    split <;> omega
  · intro b g i
    have small := inSm.mpr ⟨A.pq b,A.yq b⟩
    have d := dvd_trans (pow_dvd_pow (A.q b) (leLift n (A.q b))) (ho _ small)
    exact A.shiftQ b F.P (F.qdiv b) O d g i _ (Coord.eq F O large g i)

end Winter
