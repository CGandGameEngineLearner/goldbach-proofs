import Conjectures.Cuts.Refute8631efd33cb77313e6ee6551.Band11A

/-
Analytic number theory adapted from Mikhail Ivanov, DOI 10.5281/zenodo.25456332,
via Conjectures.ArxivProblems.HoweOrderTwo (commit 1f412fae2d).
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


/- Upstream section PrimeWidth. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt

namespace FiveCycle.PrimeWidth

theorem bound {F : Finset ℕ} (k : ℕ) (h : MasterCrt.Primes F) :
    ((2 : ℕ)^F.card)^k ≤ (2^k)^(2^k) * MasterCrt.modulus F := by
  let B : ℕ := 2^k
  let S := F.filter fun r => r < B
  let T := F.filter fun r => ¬r < B
  have hB : 1 ≤ B := by exact pow_pos (by decide : 0 < (2 : ℕ)) _
  have hCard : S.card ≤ B := by
    have hs : S ⊆ Finset.range B := fun r hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    simpa only [Finset.card_range] using Finset.card_le_card hs
  have hCards : S.card + T.card = F.card := Finset.card_filter_add_card_filter_not _
  have hLarge : B^T.card ≤ modulus T := by
    calc
      _ = ∏ _r ∈ T, B := (Finset.prod_const B).symm
      _ ≤ _ := Finset.prod_le_prod' fun r hr => le_of_not_gt (Finset.mem_filter.mp hr).2
  have hSmall : 1 ≤ modulus S := Finset.prod_pos fun p hp => (h p (Finset.mem_filter.mp hp).1).pos
  have hProd : modulus S * modulus T = modulus F :=
    Finset.prod_filter_mul_prod_filter_not F (fun r => r < B) id
  calc
    _ = B^F.card := by
      change ((2 : ℕ)^F.card)^k = ((2 : ℕ)^k)^F.card
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = B^S.card * B^T.card := by rw [← pow_add, hCards]
    _ ≤ B^B * modulus T := Nat.mul_le_mul (Nat.pow_le_pow_right hB hCard) hLarge
    _ ≤ B^B * (modulus S * modulus T) := Nat.mul_le_mul_left _
      (by simpa only [one_mul] using Nat.mul_le_mul_right (modulus T) hSmall)
    _ = _ := by rw [hProd]

end FiveCycle.PrimeWidth
end

/- Upstream section PrimeSpread. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PrimeInput FiveCycle.PrimeDraw

namespace FiveCycle.PrimeSpread

variable {X T Z R k W i : ℕ} (u : Supply X T Z R)
include u

set_option maxHeartbeats 650000 in
theorem upper (hi : i ∈ u.I) :
    modulus (plus Z i ∪ minus Z i) ≤ X^2 := by
  have hh := (u.signs i hi).1
  have hx := (u.interval i hi).1
  have hdiv {F : Finset ℕ} {n : ℕ} (h : F ⊆ n.primeFactors) (hn : 0 < n) :
      modulus F ≤ n := Nat.le_of_dvd hn
    ((Finset.prod_dvd_prod_of_subset _ _ _ h).trans (Nat.prod_primeFactors_dvd n))
  rw [modulus,Finset.prod_union (apart (by omega : 1 < i) Z).symm,sq]
  exact Nat.mul_le_mul ((hdiv (n := i+1) Finset.inter_subset_left (by omega)).trans hx)
    ((hdiv (n := i-1) Finset.inter_subset_left (by omega)).trans (by omega))

set_option maxHeartbeats 650000 in
theorem width (hk : 0 < k) (hw : (2^k)^(2^k)*X^2 ≤ W^k) (hi : i ∈ u.I) :
    2^(plus Z i ∪ minus Z i).card ≤ W := by
  have hp : Primes (plus Z i ∪ minus Z i) := by
    intro r hr
    rcases Finset.mem_union.mp hr with h|h <;>
      exact (mem_low.mp (Finset.mem_inter.mp h).2).1
  exact (Nat.pow_le_pow_iff_left hk.ne').mp ((PrimeWidth.bound k hp).trans
    ((Nat.mul_le_mul_left _ (upper u hi)).trans hw))

set_option maxHeartbeats 650000 in
noncomputable def marginal (u : Supply X T Z R)
    (hk : 0 < k) (hw : (2^k)^(2^k)*X^2 ≤ W^k) {ρ : ℝ} (hp : 0 < ρ)
    (hl : ∀ i ∈ u.I, ρ * W * modulus (medium T Z i) ≤ (T:ℝ)^(medium T Z i).card) :
    Marginal u where
  ρ := ρ
  pos := hp
  lower := by
    intro i hi
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Finset.card_filter_le (plus Z i ∪ minus Z i) (fun r => r ≤ T))
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ hp.le) (Nat.cast_nonneg _)) (hl i hi)
    exact_mod_cast hh.trans (width u hk hw hi)

end FiveCycle.PrimeSpread
end

/- Upstream section PrimeMiddle. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PrimeInput

namespace FiveCycle.PrimeMiddle

set_option maxHeartbeats 600000 in
private theorem mem_mid {T Z r : ℕ} (ht : 3 ≤ T) :
    r ∈ mid T Z ↔ r.Prime ∧ T < r ∧ r ≤ Z := by
  rw [mid, Finset.mem_filter, mem_low]
  constructor
  · rintro ⟨⟨hp,_,hz⟩,hr⟩
    exact ⟨hp,hr,hz⟩
  · rintro ⟨hp,hr,hz⟩
    exact ⟨⟨hp,ht.trans hr.le,hz⟩,hr⟩

set_option maxHeartbeats 600000 in
private theorem reciprocal {T : ℕ} (ht : 3 ≤ T) (J : ℕ) :
    (∑ r ∈ mid T (T^(2^J)), 1/(r : ℝ)) ≤ 12*(J : ℝ) := by
  induction J with
  | zero =>
    simp only [pow_zero, pow_one, Nat.cast_zero, mul_zero]
    have hEmpty : mid T T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨_,hl,hu⟩ := (mem_mid ht).mp hr
      omega
    rw [hEmpty, Finset.sum_empty]
  | succ J ih =>
    let y := T^(2^J)
    have hTy : T ≤ y := by
      calc
        T = T^1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (show 0 < (2 : ℕ)^J by positivity)
    have hy3 : 3 ≤ y := ht.trans hTy
    have hySq : y ≤ y^2 := (pow_one y).symm.trans_le
      (Nat.pow_le_pow_right (by omega : 1 ≤ y) (by decide : 1 ≤ 2))
    have he : T^(2^(J+1)) = y^2 := by
      rw [pow_succ (2 : ℕ), pow_mul]
    have hSplit : mid T (y^2) = mid T y ∪ mid y (y^2) := by
      ext r
      simp only [Finset.mem_union, mem_mid ht, mem_mid hy3]
      by_cases hp : r.Prime
      · simp only [hp, true_and]
        omega
      · simp [hp]
    have hDisjoint : Disjoint (mid T y) (mid y (y^2)) := by
      apply Finset.disjoint_left.mpr
      intro r hr hs
      exact (not_lt_of_ge ((mem_mid ht).mp hr).2.2) ((mem_mid hy3).mp hs).2.1
    have hBlock := ShortHarmonic.bound (mid y (y^2)) y (by omega) (fun r hr => by
      obtain ⟨hp,hl,hu⟩ := (mem_mid hy3).mp hr
      exact ⟨hp,hl,hu.trans (Nat.pow_le_pow_left (Nat.le_succ y) 2)⟩)
    rw [he,hSplit,Finset.sum_union hDisjoint, Nat.cast_succ]
    exact (add_le_add ih hBlock).trans_eq (by ring)

set_option maxHeartbeats 600000 in
theorem bound {T Z : ℕ} (ht : 3 ≤ T) (J : ℕ) (hz : Z ≤ T^(2^J)) :
    (∑ r ∈ PrimeInput.mid T Z, PrimeInput.prob T r) ≤ 12*(J : ℝ)*T := by
  have hSub : mid T Z ⊆ mid T (T^(2^J)) := fun r hr => by
    obtain ⟨hp,hl,hu⟩ := (mem_mid ht).mp hr
    exact (mem_mid ht).mpr ⟨hp,hl,hu.trans hz⟩
  have hSum : (∑ r ∈ mid T Z, 1/(r : ℝ)) ≤ 12*(J : ℝ) := by
    calc
      _ ≤ ∑ r ∈ mid T (T^(2^J)), 1/(r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
      _ ≤ _ := reciprocal ht J
  calc
    _ = (T : ℝ) * ∑ r ∈ mid T Z, 1/(r : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r hr => by
        rw [prob, if_neg (not_le_of_gt ((mem_mid ht).mp hr).2.1), mul_one_div]
    _ ≤ (T : ℝ) * (12*(J : ℝ)) := mul_le_mul_of_nonneg_left hSum (Nat.cast_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem width {T Z i : ℕ} (ht : 3 ≤ T) (J : ℕ) (hi : i+1 ≤ T^(2^J)) :
    (PrimeInput.medium T Z i).card ≤ 2^J := by
  let F := medium T Z i
  have hSub : F ⊆ (i+1).primeFactors := fun r hr =>
    (Finset.mem_inter.mp (Finset.mem_inter.mp hr).2).1
  have hT : 1 < T := by omega
  apply (Nat.pow_le_pow_iff_right hT).mp
  calc
    T^F.card = ∏ _r ∈ F, T := (Finset.prod_const T).symm
    _ ≤ modulus F := Finset.prod_le_prod' fun r hr =>
      ((mem_mid ht).mp (Finset.mem_inter.mp hr).1).2.1.le
    _ ≤ i+1 := Nat.le_of_dvd (Nat.succ_pos i)
      ((Finset.prod_dvd_prod_of_subset _ _ _ hSub).trans (Nat.prod_primeFactors_dvd _))
    _ ≤ _ := hi

end FiveCycle.PrimeMiddle
end

/- Upstream section PrimeConfig. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PoolPrivate FiveCycle.PrimeInput FiveCycle.PrimeDraw

namespace FiveCycle.PrimeConfig

variable {X T Z R : ℕ} {u : Supply X T Z R} {v : Marginal u}

set_option maxHeartbeats 850000 in
structure Parameters (v : Marginal u) where
  D : ℕ
  a : ℝ
  h : ℝ
  target : ℝ
  K : ℕ
  degree : ℕ
  s : ℕ
  m : ℕ
  qmax : ℕ
  C : ℝ
  V : ℕ
  G : ℝ
  t : ℕ
  J : ℕ
  j : ℕ
  L : ℕ
  Q : ℕ
  H : ℝ
  Y : ℝ
  ha : 0 < a
  hh : 1+Real.log X ≤ h
  hG : 0 < G
  hT : 0 < target
  hX : R ≤ X
  hzX : Z ≤ X
  cap : ∀ i ∈ u.I, modulus (large Z R i) ≤ R
  hD : R < Z^(D+1)
  hJ : X ≤ T^(2^J)
  hj : X ≤ Z*2^j
  hL : 0 < L
  hLT : L ≤ T
  hQ : 0 < Q
  hZ : Q^2 ≤ Z
  hY : 1 < Y
  space : Y ≤ (X:ℝ)/(L*R)
  tail : ∀ i ∈ u.I, (2:ℝ)^(plus Z i ∪ minus Z i).card / L ≤ H
  pop : 93 * Real.log X ≤ 100 * Real.log ((u.I.card:ℝ)*v.ρ/8)
  small : 2*(a*(2*G+1)) ≤ (Z:ℝ)^(11/100:ℝ)
  floor : a/h^2 ≤ Z
  product : 16*target*R ≤ (u.I.card:ℝ)*v.ρ
  hC : 0 < C
  hR : 0 < R
  ht : 0 < t
  fixed : 8*(t:ℝ)*R ≤ (u.I.card:ℝ)*v.ρ
  energy : PrimePair.upper X D Z Q j u.I.card v.ρ H Y ≤ (C/16)*(u.I.card:ℝ)^2
  overlap : (u.I.card:ℝ) * ((R:ℝ)/v.ρ + (2:ℝ)^D * X * (1 + Real.log L + H)) ≤
    (G/64)*(u.I.card:ℝ)^2
  large_fee : h^2 ≤ a
  degree_bound : (degree:ℝ)+1 ≤ target/8
  pos : 1 < V
  pair : 100*((2*C+2*D+1)*a^2) ≤ Real.log V
  count : 4*(a*(D+1:ℝ)) ≤ (K:ℝ)+1
  risk : 10*PoolRates.charge a h target G D ≤ (target/8)*((degree:ℝ)+1)

variable (q : Parameters v)

set_option maxHeartbeats 850000 in
theorem width {i : ℕ} (hi : i ∈ u.I) : (large Z R i).card ≤ q.D := by
  have hz : 1 ≤ Z := (by decide : 1 ≤ 3).trans (u.ht.trans u.hz)
  have he : Z^(large Z R i).card ≤ modulus (large Z R i) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun r hr => (mem_high.mp (Finset.mem_inter.mp hr).2).2.1.le
  by_contra! h
  exact (not_le.mpr q.hD) ((Nat.pow_le_pow_right hz h).trans (he.trans (q.cap i hi)))

set_option maxHeartbeats 850000 in
noncomputable def plan (q : Parameters v) : PoolOutput.Plan (source v) where
  D := q.D
  z := Z
  a := q.a
  h := q.h
  T := q.target
  K := q.K
  degree := q.degree
  s := q.s
  m := q.m
  qmax := q.qmax
  C := q.C
  V := q.V
  G := q.G
  M := (2:ℝ)^q.J + 12*q.J*T
  R := R
  t := q.t
  ha := q.ha
  hh := q.hh
  hG := q.hG
  hT := q.hT
  hz := (by decide : 0 < 3).trans_le (u.ht.trans u.hz)
  hs := fun _ h => (mem_high.mp h).2.1.le
  width := fun _ hi => width q hi
  pop := q.pop
  small := q.small
  floor := q.floor
  cap := q.cap
  product := q.product
  hC := q.hC
  hM := by positivity
  hR := q.hR
  ht := q.ht
  fixed := q.fixed
  energy := by
    have hz := (by decide : 1 < 3).trans_le (u.ht.trans u.hz)
    have hx := q.hR.trans_le q.hX
    refine le_trans (PrimePair.energy (data v) (cover v q.hL q.hLT) hx u.prime
      (S := high Z R) (fun _ _ => Finset.inter_subset_right) ?_
      (fun _ hi => width q hi) q.tail q.hQ hz q.hZ q.hj q.hY) q.energy
    intro r hr
    obtain ⟨hp,hl,hu⟩ := mem_high.mp hr
    have hL := q.hL
    have hr' := hp.pos
    exact ⟨hp,hl,hu.trans q.hX,fun h => (not_lt.mpr (mem_low.mp h).2.2) hl,
      q.space.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)))⟩
  overlap := (PoolNumeric.overlap (data v) (cover v q.hL q.hLT)
    (fun _ hi => width q hi) q.cap q.tail).trans q.overlap
  middle := by
    intro i hi
    rw [PoolPrivate.middle]
    have hn := PrimeMiddle.width (Z := Z) u.ht q.J ((u.interval i hi).1.trans q.hJ)
    exact add_le_add (by exact_mod_cast hn :
      ((medium T Z i).card:ℝ) ≤ (2:ℝ)^q.J)
      (PrimeMiddle.bound u.ht q.J (q.hzX.trans q.hJ))
  large := q.large_fee
  degree_bound := q.degree_bound
  pos := q.pos
  pair := q.pair
  count := q.count
  risk := q.risk

set_option maxHeartbeats 850000 in
theorem result : Nonempty (PoolOutput.Result (plan q)) :=
  PoolOutput.select _

end FiveCycle.PrimeConfig
end

/- Upstream section PrimeProduct. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.PrimeInput FiveCycle.PrimeDraw

namespace FiveCycle.PrimeProduct

variable {X T Z R i : ℕ}

set_option maxHeartbeats 650000 in
theorem pos (Z R i : ℕ) : 0 < modulus (large Z R i) :=
  Finset.prod_pos fun _ h => (mem_high.mp (Finset.mem_inter.mp h).2).1.pos

set_option maxHeartbeats 650000 in
theorem divides (T Z R i : ℕ) :
    modulus (medium T Z i) * modulus (large Z R i) ∣ i+1 := by
  have hd : Disjoint (medium T Z i) (large Z R i) := by
    refine Finset.disjoint_left.mpr fun r hr hu => ?_
    have hl := (mem_low.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).1).2.2
    exact (not_lt.mpr hl) (mem_high.mp (Finset.mem_inter.mp hu).2).2.1
  have hs : medium T Z i ∪ large Z R i ⊆ (i+1).primeFactors :=
    Finset.union_subset (Finset.inter_subset_right.trans Finset.inter_subset_left)
      Finset.inter_subset_left
  rw [modulus,modulus,← Finset.prod_union hd]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd _)

set_option maxHeartbeats 650000 in
theorem power (T Z i : ℕ) : T^(medium T Z i).card ≤ modulus (medium T Z i) := by
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod' fun r hr =>
    (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).2.le

set_option maxHeartbeats 650000 in
structure Window (u : Supply X T Z X) (A H : ℕ) : Prop where
  single : ∀ i ∈ u.I, modulus (medium T Z i) ≤ A * T^(medium T Z i).card
  joint : ∀ i ∈ u.I, modulus (medium T Z i) * modulus (large Z X i) ≤
    H * T^(medium T Z i).card

variable {u : Supply X T Z X} {A H K : ℕ}

set_option maxHeartbeats 650000 in
theorem window (hm : ∀ i ∈ u.I, modulus (medium T Z i) ≤ A)
    (hk : ∀ i ∈ u.I, K ≤ (medium T Z i).card) (hx : X ≤ H*T^K) :
    Window u A H := by
  have hp := (by decide : 0 < 3).trans_le u.ht
  refine ⟨fun i hi => (hm i hi).trans (Nat.le_mul_of_pos_right _ (by positivity)),?_⟩
  intro i hi
  exact (Nat.le_of_dvd (by omega : 0 < i+1) (divides T Z X i)).trans
    ((u.interval i hi).1.trans (hx.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (hk i hi)))))

set_option maxHeartbeats 650000 in
theorem cap (h : Window u A H) (hi : i ∈ u.I) : modulus (large Z X i) ≤ H := by
  have hp := (by decide : 0 < 3).trans_le u.ht
  have hh := (Nat.mul_le_mul_right _ (power T Z i)).trans (h.joint i hi)
  rw [mul_comm H] at hh
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

set_option maxHeartbeats 650000 in
theorem shrink {U : Finset ℕ} (hU : U ⊆ u.I)
    (hn : ∀ i ∈ U, modulus (large Z X i) ≤ R) (hi : i ∈ U)
    {r : ℕ} (hr : r.Prime) (hd : r ∣ i+1) (hl : Z < r) : r ≤ R := by
  have hu := (Nat.le_of_dvd (by omega : 0 < i+1) hd).trans (u.interval i (hU hi)).1
  have hm : r ∈ large Z X i := Finset.mem_inter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩,mem_high.mpr ⟨hr,hl,hu⟩⟩
  exact (Nat.le_of_dvd (pos Z X i) (Finset.dvd_prod_of_mem id hm)).trans (hn i hi)

set_option maxHeartbeats 650000 in
def restrict (u : Supply X T Z X) {U : Finset ℕ} (hU : U ⊆ u.I)
    (hu : U.Nonempty) (hn : ∀ i ∈ U, modulus (large Z X i) ≤ R) : Supply X T Z R where
  I := U
  nonempty := hu
  prime i hi := u.prime i (hU hi)
  signs i hi := u.signs i (hU hi)
  interval i hi := u.interval i (hU hi)
  ht := u.ht
  hz := u.hz
  smooth i hi := u.smooth i (hU hi)
  cap _ hi _ hr hd hl := shrink hU hn hi hr hd hl
  simple i hi := u.simple i (hU hi)

set_option maxHeartbeats 650000 in
theorem sub (hr : R ≤ X) (Z i : ℕ) :
    modulus (large Z R i) ≤ modulus (large Z X i) := by
  have hh : large Z R i ⊆ large Z X i := by
    intro r h
    obtain ⟨hl,hu⟩ := Finset.mem_inter.mp h
    obtain ⟨hp,he,hx⟩ := mem_high.mp hu
    exact Finset.mem_inter.mpr ⟨hl,mem_high.mpr ⟨hp,he,hx.trans hr⟩⟩
  exact Nat.le_of_dvd (pos Z X i) (Finset.prod_dvd_prod_of_subset _ _ _ hh)

end FiveCycle.PrimeProduct
end

/- Upstream section CutoffPad. -/
section
open scoped BigOperators

namespace FiveCycle.CutoffPad

theorem pad {H F : Finset ℕ} {D : ℕ} (h : F ⊆ H) (hd : F.card ≤ D) :
    ∃ t : Fin D → Option (↥H), ∀ f : ℕ → ℕ,
      (∏ i, (t i).elim 1 (fun r => f r.val)) = ∏ r ∈ F, f r := by
  induction D generalizing F with
  | zero =>
    have hF : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    exact ⟨fun _ => none, fun f => by simp [hF]⟩
  | succ D ih =>
    rcases F.eq_empty_or_nonempty with hF | ⟨r, hr⟩
    · exact ⟨fun _ => none, fun f => by simp [hF]⟩
    have hsub : F.erase r ⊆ H := (Finset.erase_subset _ _).trans h
    have hcard : (F.erase r).card ≤ D := by
      rw [Finset.card_erase_of_mem hr]
      omega
    obtain ⟨t, ht⟩ := ih hsub hcard
    refine ⟨Fin.cons (some ⟨r, h hr⟩) t, fun f => ?_⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Option.elim_some, ht f]
    exact Finset.mul_prod_erase F f hr

end FiveCycle.CutoffPad
end

/- Upstream section CutoffTensor. -/
section
open scoped BigOperators Classical

namespace FiveCycle.CutoffTensor

set_option maxHeartbeats 650000 in
theorem transfer {I α β : Type} [Fintype I] [Fintype α] [Fintype β] {D : ℕ}
    (K : α → β → ℝ) (hK : ∀ a b, 0 ≤ K a b)
    (t : I → Fin D → α) (hi : Function.Injective t)
    (T : Finset (Fin D → β)) (hT : ∀ x y, (∀ i, K (t x i) (y i) ≠ 0) → y ∈ T)
    {C : ℝ} (hc : ∀ b, (∑ a, K a b) ≤ C) :
    (∑ x, ∏ i, ∑ b, K (t x i) b) ≤ T.card * C^D := by
  let f (z : Fin D → α) (y : Fin D → β) := ∏ i, K (z i) (y i)
  have he (x : I) : (∏ i, ∑ b, K (t x i) b) = ∑ y ∈ T, f (t x) y := by
    refine (Fintype.prod_sum (κ := fun _ : Fin D => β) fun i b => K (t x i) b).trans ?_
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro y _ hy
    by_contra hn
    exact hy (hT x y (fun i => Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _)))
  calc
    _ = ∑ y ∈ T, ∑ x, f (t x) y := by simp_rw [he]; rw [Finset.sum_comm]
    _ ≤ ∑ _y ∈ T, C^D := by
      refine Finset.sum_le_sum fun y _ => ?_
      calc
        _ = ∑ z ∈ Finset.univ.image t, f z y :=
          (Finset.sum_image (f := fun z => f z y) hi.injOn).symm
        _ ≤ ∑ z : Fin D → α, f z y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun z _ _ => Finset.prod_nonneg fun i _ => hK _ _
        _ = ∏ i, ∑ a, K a (y i) :=
          (Fintype.prod_sum (κ := fun _ : Fin D => α) fun i a => K a (y i)).symm
        _ ≤ ∏ _i : Fin D, C :=
          Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hK _ _) (fun _ _ => hc _)
        _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

end FiveCycle.CutoffTensor
end

/- Upstream section CutoffModulus. -/
section
open scoped BigOperators Classical

namespace FiveCycle.CutoffModulus

variable {n m E a p : ℕ}

set_option maxHeartbeats 650000 in
def small (n : ℕ) := (Finset.Icc 1 (2^n)).filter Nat.Prime
set_option maxHeartbeats 650000 in
def block (n m : ℕ) := small m \ small n
set_option maxHeartbeats 650000 in
def modulus (E n : ℕ) := (∏ p ∈ small n, p)^E

set_option maxHeartbeats 650000 in
theorem mem : p ∈ small n ↔ p.Prime ∧ p ≤ 2^n := by
  simp only [small,Finset.mem_filter,Finset.mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

set_option maxHeartbeats 650000 in
theorem at_block (p : ℕ) (h : p ∈ block n m) :
    p.Prime ∧ 2^n < p ∧ p ≤ 2^m := by
  rw [block,Finset.mem_sdiff,mem,mem] at h
  exact ⟨h.1.1,lt_of_not_ge (fun hh => h.2 ⟨h.1.1,hh⟩),h.1.2⟩

set_option maxHeartbeats 650000 in
theorem pos (E n : ℕ) : 0 < modulus E n :=
  pow_pos (Finset.prod_pos fun _ h => (mem.mp h).1.pos) _

set_option maxHeartbeats 650000 in
theorem factors (he : 0 < E) (p : ℕ) (h : p ∈ (modulus E n).primeFactors) :
    p ≤ 2^n := by
  rw [modulus,Nat.primeFactors_pow _ he.ne',Nat.primeFactors_prod
    (fun _ h => (mem.mp h).1)] at h
  exact (mem.mp h).2

set_option maxHeartbeats 650000 in
theorem split (E : ℕ) (h : n ≤ m) :
    modulus E m = modulus E n * (∏ p ∈ block n m, p)^E := by
  have hs : small n ⊆ small m := fun p hp => mem.mpr
    ⟨(mem.mp hp).1,(mem.mp hp).2.trans (Nat.pow_le_pow_right (by decide) h)⟩
  rw [modulus,modulus,block,← mul_pow,mul_comm,Finset.prod_sdiff hs]

set_option maxHeartbeats 650000 in
theorem divides (E : ℕ) (h : n ≤ m) : modulus E n ∣ modulus E m := by
  rw [split E h]
  exact dvd_mul_right _ _

set_option maxHeartbeats 650000 in
theorem covers (he : n ≤ E) (ha : 0 < a) (hu : a ≤ 2^n) : a ∣ modulus E n := by
  have hs : a.primeFactors ⊆ small n := by
    intro p hp
    obtain ⟨hh,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem.mpr ⟨hh,(Nat.le_of_dvd ha hd).trans hu⟩
  calc
    a = ∏ p ∈ a.primeFactors, p^a.factorization p :=
      (Nat.prod_primeFactors_pow_factorization ha.ne')
    _ ∣ ∏ p ∈ a.primeFactors, p^E := by
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow _ (le_trans ?_ he)
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      exact (Nat.pow_le_pow_left (mem.mp (hs hp)).1.two_le _).trans
        ((Nat.le_of_dvd ha (Nat.ordProj_dvd a p)).trans hu)
    _ ∣ modulus E n := by
      rw [modulus,← Finset.prod_pow]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hs

set_option maxHeartbeats 650000 in
theorem big (he : n ≤ E) (hn : 1 ≤ n) : 1 < modulus E n := by
  have ht := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
  rw [pow_one] at ht
  exact Nat.le_of_dvd (pos E n) (covers he (by decide : 0 < 2) ht)

end FiveCycle.CutoffModulus
end

/- Upstream section CutoffDiscount. -/
section
open scoped BigOperators Classical
open ArithmeticFunction

namespace FiveCycle.CutoffDiscount

set_option maxHeartbeats 600000 in
private theorem log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by positivity)
  rw [Real.log_inv] at h
  norm_num at h ⊢
  linarith

set_option maxHeartbeats 600000 in
private theorem exp_neg_two_mul_le_sub {g : ℝ} (hg : 0 ≤ g) (hh : g ≤ 1 / 2) :
    Real.exp (-(2 * g)) ≤ 1 - g := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _), mul_comm]
  refine le_trans ?_
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * g)) (by linarith))
  have h := mul_nonneg hg (show 0 ≤ 1 - 2 * g by linarith)
  nlinarith

set_option maxHeartbeats 600000 in
theorem lower {n R D : ℕ} (hn : 2 ≤ n) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2^n < p ∧ p ≤ 2^(n*R)) :
    Real.exp (-(96 * (D : ℝ) * R)) ≤ ∏ p ∈ P, (1 - 1/(p.totient : ℝ))^D := by
  let g := fun p : ℕ => 1 / (p.totient : ℝ)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hl (p : ℕ) (hP : p ∈ P) : (n : ℝ) / 2 ≤ Real.log p := by
    have hpow : (2 : ℝ)^n ≤ p := by exact_mod_cast (hp p hP).2.1.le
    calc
      _ ≤ (n : ℝ) * Real.log 2 := by
        have h := mul_le_mul_of_nonneg_left log_two_ge_half hn0.le
        linarith
      _ = Real.log ((2 : ℝ)^n) := (Real.log_pow _ _).symm
      _ ≤ Real.log p := Real.log_le_log (by positivity) hpow
  have hg (p : ℕ) (hP : p ∈ P) : 0 ≤ g p ∧ g p ≤ 1 / 2 ∧ g p ≤ 2 / (p : ℝ) := by
    have hpp := (hp p hP).1
    have hp4 : (4 : ℝ) ≤ p := by
      have hfour : 4 ≤ (2 : ℕ)^n := calc
        4 = (2 : ℕ)^2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hn
      exact_mod_cast hfour.trans (hp p hP).2.1.le
    have hden : 0 < (p : ℝ) - 1 := by linarith
    have hp0 : 0 < (p : ℝ) := by linarith
    change 0 ≤ 1 / (p.totient : ℝ) ∧ _
    simp only [g, Nat.totient_prime hpp, Nat.cast_sub hpp.one_le, Nat.cast_one]
    refine ⟨div_nonneg (by norm_num) hden.le, ?_, ?_⟩
    · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · apply (div_le_div_iff₀ hden hp0).2
      linarith
  have hs : (∑ p ∈ P, vonMangoldt p / (p : ℝ)) ≤ 12 * ((n * R : ℕ) : ℝ) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 (2^(n*R))) ?_ ?_)
      (PoolDyadic.first (n*R))
    · intro p hP
      exact Finset.mem_Icc.mpr ⟨(hp p hP).1.one_le, (hp p hP).2.2⟩
    · intro p _ _
      exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hr : (∑ p ∈ P, 1 / (p : ℝ)) ≤ 24 * (R : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hn0
    calc
      _ = ∑ p ∈ P, (n : ℝ) * (1 / (p : ℝ)) := Finset.mul_sum ..
      _ ≤ ∑ p ∈ P, 2 * (vonMangoldt p / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hP
        rw [vonMangoldt_apply_prime (hp p hP).1]
        have h := mul_le_mul_of_nonneg_right (hl p hP)
          (show 0 ≤ (2 : ℝ) / p by positivity)
        convert h using 1 <;> ring
      _ = 2 * ∑ p ∈ P, vonMangoldt p / (p : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ _ := by
        rw [Nat.cast_mul] at hs
        linarith
  have ht : (∑ p ∈ P, 2 * g p) ≤ 96 * (R : ℝ) := by
    calc
      _ ≤ ∑ p ∈ P, 4 * (1 / (p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hP
        calc
          _ ≤ 2 * (2 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (hg p hP).2.2 (by norm_num)
          _ = _ := by ring
      _ = 4 * ∑ p ∈ P, 1 / (p : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ _ := by linarith
  calc
    _ ≤ Real.exp (∑ p ∈ P, -(D : ℝ) * (2 * g p)) := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
      linarith
    _ = ∏ p ∈ P, Real.exp (-(D : ℝ) * (2 * g p)) := Real.exp_sum ..
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le)
      intro p hP
      rw [show -(D : ℝ) * (2 * g p) = (D : ℝ) * (-(2 * g p)) by ring,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le
        (exp_neg_two_mul_le_sub (hg p hP).1 (hg p hP).2.1) D

end FiveCycle.CutoffDiscount
end

/- Upstream section SieveAccess. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.MasterAverage FiveCycle.HitDesign

namespace FiveCycle.SieveAccess

variable {ι : Type*} [Fintype ι] {d : ℕ}

private theorem dvd_iff_subset {S : Finset ℕ} (hS : Primes S) {f : ℕ}
    (hf : Squarefree f) : f ∣ modulus S ↔ f.primeFactors ⊆ S := by
  constructor
  · intro h
    simpa only [show (modulus S).primeFactors = S from Nat.primeFactors_prod hS] using
      Nat.primeFactors_mono h (MasterLaw.squarefree hS).ne_zero
  · intro h
    rw [← Nat.prod_primeFactors_of_squarefree hf]
    exact Finset.prod_dvd_prod_of_subset _ _ _ h

theorem chance_eq (G : Pool ι d) (f : ℕ) (hdiv : f ∣ modulus G.S) :
    chance G.S G.p (fun S => f ∣ modulus S) = ∏ r ∈ f.primeFactors, G.p r := by
  have hf : Squarefree f := (MasterLaw.squarefree G.highPrime).squarefree_of_dvd hdiv
  have hSub : f.primeFactors ⊆ G.S := (dvd_iff_subset G.highPrime hf).mp hdiv
  calc
    _ = ∑ S ∈ G.S.powerset,
        if f.primeFactors ⊆ S then JointBernoulli.bernoulliWeight G.S G.p S else 0 := by
      simp only [chance, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S hS
      have hPrime : Primes S := fun p hp => G.highPrime p (Finset.mem_powerset.mp hS hp)
      have hIff := dvd_iff_subset hPrime hf
      by_cases hContains : f.primeFactors ⊆ S
      · rw [if_pos (hIff.mpr hContains), if_pos hContains]
      · rw [if_neg (fun h => hContains (hIff.mp h)), if_neg hContains]
    _ = _ := by
      have hDec : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
        Subsingleton.elim (α := DecidableEq ℕ) _ _
      have h := MasterThinning.sum_containing_eq_prod G.S f.primeFactors G.p hSub
      rw [hDec] at h
      simpa only [Finset.sum_filter] using h

theorem bound (G : Pool ι d) (f : ℕ) (hf : 0 < f) :
    chance G.S G.p (fun S => f ∣ modulus S) ≤ (f : ℝ) ^ (-89 / 100 : ℝ) := by
  by_cases hdiv : f ∣ modulus G.S
  · have hSq : Squarefree f := (MasterLaw.squarefree G.highPrime).squarefree_of_dvd hdiv
    have hSub := (dvd_iff_subset G.highPrime hSq).mp hdiv
    rw [chance_eq G f hdiv]
    calc
      _ ≤ ∏ r ∈ f.primeFactors, (r : ℝ) ^ (-89 / 100 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro r hr
          exact (G.prob r (hSub hr)).1
        · intro r hr
          have hpr := (G.prob r (hSub hr)).1
          have hsmall := G.small r (hSub hr)
          linarith only [hpr, hsmall]
      _ = _ := by
        rw [Real.finsetProd_rpow _ _ (fun r _ => Nat.cast_nonneg r), ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hSq]
  · unfold chance
    rw [Finset.sum_filter]
    calc
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro A hA
        exact if_neg (fun haDvd => hdiv
          (haDvd.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hA))))
      _ ≤ _ := Real.rpow_nonneg (by exact_mod_cast hf.le) _

end FiveCycle.SieveAccess
end

/- Upstream section SieveLower. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.SievePaid FiveCycle.SieveScreen FiveCycle.SieveMain FiveCycle.SieveSubtract
open FiveCycle.ShortJoin FiveCycle.ShortPair FiveCycle.ShortCount FiveCycle.ShortSieve FiveCycle.SieveLists
open FiveCycle.NeighbourFullNeighbours FiveCycle.SieveLift FiveCycle.SieveCoset

namespace FiveCycle.SieveLower

set_option maxHeartbeats 560000 in
def indices (S : Finset ℕ) (z : ℕ) := S.powerset.filter fun W => modulus W ≤ z^441

set_option maxHeartbeats 560000 in
noncomputable def loss (T Q : Finset ℕ) (d P z : ℕ) (w : ℕ → ℝ) (m : ℝ) :=
  err (indices (primes d P z Q) z) (price T w hits) density m + lifts T Q w

variable {T Q : Finset ℕ} {d P z E A L Y n : ℕ} {w : ℕ → ℝ} {K m : ℝ}

set_option maxHeartbeats 560000 in
set_option maxRecDepth 4096 in
theorem lower (hw : Raw T P w K) (hQ : Primes Q) (hd : small ∣ d) (hz : 1 < z)
    (b A : ℕ) (H : Subgroup (ZMod (modulus Q))ˣ) (x : (ZMod (modulus Q))ˣ)
    (hm : 0 ≤ m) :
    m / (2 * factor z) - loss T Q d P z (weight w b d A H x) m ≤
      K * (tags T b d z A H x).card := by
  let S := primes d P z Q
  have hd' := (by decide : 12 ∣ small).trans hd
  obtain ⟨a,ha,hu⟩ := weights hd' P z Q hz.le (show Even 218 from ⟨109,rfl⟩)
  have he := fee_le (by decide : 217 ≤ 218)
  have hg (i) (hi : i ∈ S) : 0 ≤ density i ∧ density i ≤ 1 :=
    ⟨(local_bounds hd' hi).1,(local_bounds hd' hi).2.1.trans (by norm_num)⟩
  have hsub : ShortPair.lower a ⊆ indices S z := by
    intro W h
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.mem_union.mp h).elim (a.iu W) (a.ib W)),?_⟩
    simpa only [← pow_succ] using lower_level a hz.le W h
  have hpos := factor_pos hz
  have hmain : 1 / factor z ≤ model S density :=
    (div_le_iff₀' hpos).mpr (main hd P Q hz)
  have hfee : m / (2 * factor z) ≤ m * ((1-ShortTail.fee 218) * model S density) := by
    rw [show m / (2 * factor z) = m * ((1/2)*(1/factor z)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [he]) hmain
      (by positivity) (by linarith only [he])) hm
  refine le_trans ?_ (lower_count (screen hw hQ b d z A H x) a ha hu
    (by linarith only [he]) hg hm)
  rw [loss,← sub_sub]
  exact sub_le_sub (sub_le_sub hfee (Finset.sum_le_sum_of_subset_of_nonneg
    hsub (fun _ _ _ => abs_nonneg _))) le_rfl

set_option maxHeartbeats 560000 in
def Control (T Q : Finset ℕ) (d P z E A L n Y : ℕ) (w : ℕ → ℝ) (K : ℝ) :=
  ∀ b : ℕ, b.Coprime d → Residues b → safe d b →
  ∀ H : Subgroup (ZMod (modulus Q))ˣ, powers H E →
    H.index ≤ L^2 * Nat.card {y : (ZMod (modulus Q))ˣ // y^E = 1} →
    ∀ x : (ZMod (modulus Q))ˣ, ∃ m : ℝ, 0 ≤ m ∧
      K * ((n:ℝ) + 2 * ((Y:ℝ)+1) / z) ≤ m / (4 * factor z) ∧
      loss T Q d P z (weight w b d A H x) m ≤ m / (4 * factor z)

set_option maxHeartbeats 560000 in
theorem lists (hw : Raw T P w K) (hQ : Primes Q) (hd : small ∣ d) (hz : 1 < z)
    (hc : Control T Q d P z E A L n Y w K) :
    Lower T d (modulus Q) z E A L n Y := by
  intro b hb hres hs H hh hi x
  obtain ⟨m,hm,hsize,herr⟩ := hc b hb hres hs H hh hi x
  apply le_of_mul_le_mul_left _ hw.pos
  refine hsize.trans (le_trans ?_ (lower hw hQ hd hz b A H x hm))
  rw [show m / (2 * factor z) = 2 * (m / (4 * factor z)) by ring]
  linarith only [herr]

end FiveCycle.SieveLower
end

/- Upstream section SieveRisk. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.MasterAverage FiveCycle.MasterBernoulli FiveCycle.HitDesign
open FiveCycle.SieveLower FiveCycle.SieveSample FiveCycle.SieveScreen

namespace FiveCycle.SieveRisk

variable {ι β : Type*} [Fintype ι] {d : ℕ} (G : Pool ι d)
    (I : Finset β) (f : β → ℕ) (u : β → ℝ)

set_option maxHeartbeats 600000 in
noncomputable def cost (S : Finset ℕ) :=
  ∑ i ∈ I, if f i ∣ modulus S then u i else 0

set_option maxHeartbeats 600000 in
noncomputable def mean :=
  ∑ i ∈ I, (f i : ℝ)^(-89/100:ℝ) * u i

set_option maxHeartbeats 600000 in
theorem expected (hf : ∀ i ∈ I, 0 < f i) (hu : ∀ i ∈ I, 0 ≤ u i) :
    expectation G.S G.p (cost I f u) ≤ mean I f u := by
  unfold expectation cost mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (SieveAccess.bound G (f i) (hf i hi)) (hu i hi))
  rw [chance,Finset.sum_mul,Finset.sum_filter]
  exact le_of_eq (Finset.sum_congr rfl fun S _ => by by_cases h : f i ∣ modulus S <;> simp [h])

set_option maxHeartbeats 600000 in
theorem ample (hf : ∀ i ∈ I, 0 < f i) (hu : ∀ i ∈ I, 0 ≤ u i)
    (hm : mean I f u ≤ 1/100) (keep : Finset ℕ → Prop)
    (h : ∀ S ⊆ G.S, cost I f u S < 1 → keep S) :
    99/100 ≤ chance G.S G.p keep := by
  have hp (S) (_ : S ∈ G.S.powerset) : 0 ≤ cost I f u S := by
    refine Finset.sum_nonneg fun i hi => ?_
    split
    · exact hu i hi
    · exact le_rfl
  have hb : chance G.S G.p (fun _ => True) = 1 := by
    simpa [chance] using total G.S G.p
  have hh := HitRisk.restrict G.prob (fun _ => True) keep _ hp zero_lt_one
    (fun S hs => h S (Finset.mem_powerset.mp hs))
  rw [hb,div_one,show (fun S => True ∧ keep S) = keep by funext; simp] at hh
  linarith only [hh,(expected G I f u hf hu).trans hm]

set_option maxHeartbeats 600000 in
theorem event_bound {T : Finset ℕ} {P z E A L n Y : ℕ} {w : ℕ → ℝ} {K : ℝ}
    (hw : Raw T P w K) (hd : SievePaid.small ∣ d) (hz : 1 < z)
    (hf : ∀ i ∈ I, 0 < f i) (hu : ∀ i ∈ I, 0 ≤ u i)
    (hm : mean I f u ≤ 1/100)
    (hc : ∀ S ⊆ G.S, cost I f u S < 1 → S.card ≤ G.K →
      ∀ Q ⊆ S, Control T Q d P z E A L n Y w K) :
    99/100 ≤ chance G.S G.p (event G T z E A L n Y) := by
  refine ample G I f u hf hu hm _ ?_
  intro S hs he hcard Q hq
  exact lists hw (fun p hp => G.highPrime p (hs (hq hp))) hd hz (hc S hs he hcard Q hq)

end FiveCycle.SieveRisk
end

/- Upstream section SieveFourier. -/
section
open scoped BigOperators Classical

namespace FiveCycle.SieveFourier

variable {ι V : Type*} [CommGroup V] [Fintype V]
set_option maxHeartbeats 560000 in
abbrev Dual (V : Type*) [CommGroup V] := AddChar (Additive V) ℂ

set_option maxHeartbeats 560000 in
noncomputable def target (C : Finset V) (χ : Dual V) :=
  ∑ y ∈ C, χ (Additive.ofMul y⁻¹)

set_option maxHeartbeats 560000 in
noncomputable def raw (T : Finset ι) (w : ι → ℝ) (b : ι → V) (χ : Dual V) :=
  ∑ i ∈ T, (w i : ℂ) * χ (Additive.ofMul (b i))

set_option maxHeartbeats 560000 in
noncomputable def count (T : Finset ι) (w : ι → ℝ) (b : ι → V) (C : Finset V) :=
  ∑ i ∈ T, if b i ∈ C then w i else 0

set_option maxHeartbeats 560000 in
theorem point (C : Finset V) (x : V) :
    (∑ χ : Dual V, target C χ * χ (Additive.ofMul x)) =
    if x ∈ C then (Fintype.card V : ℂ) else 0 := by
  have he (y : V) : Additive.ofMul y⁻¹ + Additive.ofMul x = 0 ↔ y = x := by
    change y⁻¹ * x = 1 ↔ y = x
    rw [inv_mul_eq_one]
  simp only [target,Finset.sum_mul,← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  simp only [AddChar.sum_apply_eq_ite,he,Fintype.card_congr (Additive.ofMul : V ≃ Additive V).symm]
  simp

set_option maxHeartbeats 560000 in
theorem inversion (T : Finset ι) (w : ι → ℝ) (b : ι → V) (C : Finset V) :
    (∑ χ : Dual V, target C χ * raw T w b χ) =
    (Fintype.card V : ℂ) * (count T w b C : ℂ) := by
  simp only [raw,Finset.mul_sum]
  rw [Finset.sum_comm,count,Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (target C _) (w i : ℂ),← Finset.mul_sum,point]
  by_cases h : b i ∈ C <;> simp [h,mul_comm]

set_option maxHeartbeats 560000 in
theorem difference (T : Finset ι) (w : ι → ℝ) (b : ι → V) (C : Finset V) :
    (∑ χ ∈ (Finset.univ : Finset (Dual V)).erase 1, target C χ * raw T w b χ) =
    ((Fintype.card V * count T w b C - C.card * (∑ i ∈ T, w i) : ℝ) : ℂ) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),inversion]
  simp [target,raw,Complex.ofReal_sum]

set_option maxHeartbeats 560000 in
theorem discrepancy (T : Finset ι) (w : ι → ℝ) (b : ι → V) (C : Finset V)
    (u : Dual V → ℝ) (hu : ∀ χ, χ ≠ 1 → 0 ≤ u χ)
    (h : ∀ χ, χ ≠ 1 → target C χ ≠ 0 → ‖raw T w b χ‖ ≤ u χ) :
    |(Fintype.card V : ℝ) * count T w b C - C.card * (∑ i ∈ T, w i)| ≤
      C.card * ∑ χ ∈ (Finset.univ : Finset (Dual V)).erase 1, u χ := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,← difference,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ hχ => ?_)
  have hn := (Finset.mem_erase.mp hχ).1
  by_cases he : target C χ = 0
  · rw [he,zero_mul,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hu χ hn)
  have hc : ‖target C χ‖ ≤ C.card := by
    refine (norm_sum_le _ _).trans ?_
    simp [AddChar.norm_apply]
  rw [norm_mul]
  exact mul_le_mul hc (h χ hn he) (norm_nonneg _) (Nat.cast_nonneg _)

end FiveCycle.SieveFourier
end

/- Upstream section SievePrimitive. -/
section
open scoped BigOperators Classical
open FiveCycle.SieveFourier

namespace FiveCycle.SievePrimitive

set_option maxHeartbeats 560000 in
abbrev Packet := Σ n : ℕ, DirichletCharacter ℂ n

set_option maxHeartbeats 560000 in
noncomputable def sum (T : Finset ℕ) (w : ℕ → ℝ) (i : Packet) :=
  ∑ a ∈ T, (w a : ℂ) * i.2 (a : ZMod i.1)

variable {M : ℕ} {V : Type*} [CommGroup V] (π : (ZMod M)ˣ →* V)

set_option maxHeartbeats 560000 in
noncomputable def lift (χ : Dual V) : DirichletCharacter ℂ M :=
  let f : (ZMod M)ˣ →* ℂ := {
    toFun := fun x => χ (Additive.ofMul (π x))
    map_one' := by simp
    map_mul' := fun x y => by rw [map_mul]; exact χ.map_add_eq_mul _ _
  }
  MulChar.ofUnitHom f.toHomUnits

set_option maxHeartbeats 560000 in
theorem unit (χ : Dual V) (x : (ZMod M)ˣ) :
    lift π χ x = χ (Additive.ofMul (π x)) := by simp [lift]

set_option maxHeartbeats 560000 in
noncomputable def key (χ : Dual V) : Packet :=
  ⟨(lift π χ).conductor,(lift π χ).primitiveCharacter⟩

set_option maxHeartbeats 560000 in
private noncomputable def restore (M : ℕ) (i : Packet) : DirichletCharacter ℂ M :=
  if h : i.1 ∣ M then DirichletCharacter.changeLevel h i.2 else 1

set_option maxHeartbeats 560000 in
private theorem restore_key (χ : Dual V) : restore M (key π χ) = lift π χ := by
  unfold restore key
  split
  · exact (lift π χ).changeLevel_primitiveCharacter
  · rename_i h
    exact (h (lift π χ).conductor_dvd_level).elim

set_option maxHeartbeats 560000 in
theorem injective (hs : Function.Surjective π) : Function.Injective (key π) := by
  intro χ ψ h
  have he : lift π χ = lift π ψ := by
    simpa only [restore_key] using congrArg (restore M) h
  apply DFunLike.ext
  intro y
  obtain ⟨x,hx⟩ := hs y.toMul
  have hxy : Additive.ofMul (π x) = y := congrArg Additive.ofMul hx
  rw [← hxy,← unit,← unit,he]

set_option maxHeartbeats 560000 in
theorem valid [NeZero M] (hs : Function.Surjective π) (χ : Dual V) (hχ : χ ≠ 1) :
    1 < (key π χ).1 ∧ (key π χ).1 ∣ M ∧ (key π χ).2.IsPrimitive := by
  refine ⟨?_,(lift π χ).conductor_dvd_level,(lift π χ).primitiveCharacter_isPrimitive⟩
  have hp := Nat.pos_of_dvd_of_pos (lift π χ).conductor_dvd_level (NeZero.pos M)
  have hn : (lift π χ).conductor ≠ 1 := by
    intro he
    have hu : lift π χ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr he
    apply hχ
    apply DFunLike.ext
    intro y
    obtain ⟨x,hx⟩ := hs y.toMul
    have hxy : Additive.ofMul (π x) = y := congrArg Additive.ofMul hx
    rw [← hxy,← unit,hu]
    simp
  change 1 < (lift π χ).conductor
  omega

set_option maxHeartbeats 560000 in
theorem eq_sum (T : Finset ℕ) (w : ℕ → ℝ) (b : ℕ → V)
    (hb : ∀ a ∈ T, w a ≠ 0 → ∃ x : (ZMod M)ˣ, (x : ZMod M) = a ∧ π x = b a)
    (χ : Dual V) : raw T w b χ = sum T w (key π χ) := by
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases h : w a = 0
  · simp [h]
  obtain ⟨x,hx,hb'⟩ := hb a ha h
  have hc : IsCoprime (a : ℤ) (M : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime a M).mp (hx ▸ x.isUnit))
  have he := (lift π χ).primitiveCharacter_apply_of_isCoprime hc
  simp only [Int.cast_natCast] at he
  rw [← hb',← unit,hx]
  exact congrArg ((w a : ℂ) * ·) he.symm

end FiveCycle.SievePrimitive
end

/- Upstream section SieveBound. -/
section
open scoped BigOperators Classical
open FiveCycle.SieveFourier FiveCycle.SievePrimitive

namespace FiveCycle.SieveBound

variable {V : Type*} [CommGroup V] [Fintype V] {M : ℕ}

set_option maxHeartbeats 600000 in
noncomputable def fee (I : Finset Packet) (u : Packet → ℝ) (M : ℕ) :=
  ∑ i ∈ I.filter (fun i => i.1 ∣ M), u i

set_option maxHeartbeats 600000 in
noncomputable def charge (I : Finset Packet) (u : Packet → ℝ) (i : Packet) :=
  if i ∈ I then u i else 0

variable (π : (ZMod M)ˣ →* V) (I : Finset Packet) (u : Packet → ℝ)

set_option maxHeartbeats 600000 in
theorem aggregate (hs : Function.Surjective π) (hu : ∀ i ∈ I, 0 ≤ u i)
    {e : ℝ} (he : 0 ≤ e) :
    (∑ χ ∈ (Finset.univ : Finset (Dual V)).erase 1, (charge I u (key π χ) + e)) ≤
      fee I u M + Fintype.card V * e := by
  let A := (Finset.univ : Finset (Dual V)).erase 1
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ he)
  · unfold fee charge
    rw [← Finset.sum_filter,← Finset.sum_image (injective π hs).injOn]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨χ,hχ,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hχ).2,
        (lift π χ).conductor_dvd_level⟩
    · exact fun _ h _ => hu _ (Finset.mem_filter.mp h).1
  · have hh := Finset.card_le_univ A
    change A.card ≤ Fintype.card (AddChar (Additive V) ℂ) at hh
    rw [AddChar.card_eq,Fintype.card_congr (Additive.ofMul : V ≃ Additive V).symm] at hh
    exact_mod_cast hh

set_option maxHeartbeats 600000 in
theorem estimate [NeZero M] (hs : Function.Surjective π) (hu : ∀ i ∈ I, 0 ≤ u i)
    {e : ℝ} (he : 0 ≤ e) (T : Finset ℕ) (w : ℕ → ℝ) (b : ℕ → V) (C : Finset V)
    (hb : ∀ a ∈ T, w a ≠ 0 → ∃ x : (ZMod M)ˣ, (x : ZMod M) = a ∧ π x = b a)
    (except : Packet → Prop)
    (hz : ∀ χ, except (key π χ) → target C χ = 0)
    (h : ∀ i : Packet, 1 < i.1 → i.1 ∣ M → i.2.IsPrimitive → ¬except i →
      ‖SievePrimitive.sum T w i‖ ≤ charge I u i + e)
    {δ : ℝ} (hd : Fintype.card V * δ = (C.card : ℝ)) :
    |count T w b C - δ * (∑ i ∈ T, w i)| ≤ δ * fee I u M + C.card * e := by
  have hp : 0 < (Fintype.card V : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,← mul_assoc,hd]
  have hc : (Fintype.card V : ℝ) * (δ * fee I u M + C.card * e) =
      C.card * (fee I u M + Fintype.card V * e) := by rw [← hd]; ring
  rw [hc]
  refine le_trans (discrepancy T w b C (fun χ => charge I u (key π χ) + e) ?_ ?_)
    (mul_le_mul_of_nonneg_left (aggregate π I u hs hu he) (Nat.cast_nonneg _))
  · intro χ _
    refine add_nonneg ?_ he
    unfold charge
    split
    · exact hu _ ‹_›
    · exact le_rfl
  · intro χ hn hne
    obtain ⟨hl,hdv,hi⟩ := valid π hs χ hn
    rw [eq_sum π T w b hb]
    exact h _ hl hdv hi (fun hh => hne (hz χ hh))

end FiveCycle.SieveBound
end

/- Upstream section SieveLoss. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.SieveScreen FiveCycle.SieveSubtract FiveCycle.SieveLower
open FiveCycle.SieveBound FiveCycle.SievePrimitive FiveCycle.ShortJoin FiveCycle.ShortCount

namespace FiveCycle.SieveLoss

set_option maxHeartbeats 600000 in
noncomputable def g (W : Finset ℕ) := ∏ p ∈ W, density p

set_option maxHeartbeats 600000 in
noncomputable def tail (A : Family) (Q : Finset ℕ) (D : ℕ)
    (I : Finset Packet) (u : Packet → ℝ) :=
  (∑ W ∈ A, g W * fee I u (D * modulus Q * modulus W)) +
    ∑ r ∈ Q, (1/(r:ℝ)) * fee I u (D * modulus Q * r)

set_option maxHeartbeats 600000 in
noncomputable def liftPrice (T : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) :=
  ∑ a ∈ T, if r^2 ∣ a+1 then w a else 0

set_option maxHeartbeats 600000 in
noncomputable def invSum (Q : Finset ℕ) := ∑ r ∈ Q, 1/(r:ℝ)

variable {T Q : Finset ℕ} {d P z D : ℕ} {I : Finset Packet} {u : Packet → ℝ}
    {w : ℕ → ℝ} {μ c E : ℝ}

set_option maxHeartbeats 600000 in
theorem bound (A : Family) (ha : A = indices (primes d P z Q) z)
    (hmain : ∀ W ∈ A, |price T w hits W - (c * g W) * μ| ≤
      c * g W * fee I u (D * modulus Q * modulus W) + E)
    (hlift : ∀ r ∈ Q, liftPrice T w r ≤
      c * (1/(r:ℝ)) * (μ + fee I u (D * modulus Q * r)) + E) :
    loss T Q d P z w (c * μ) ≤
      c * (tail A Q D I u + μ * invSum Q) + (A.card + (Q.card:ℝ)) * E := by
  rw [loss,← ha]
  unfold ShortSieve.err
  have hh (W) (hw : W ∈ A) :
      |price T w hits W - c * μ * (∏ i ∈ W, density i)| ≤
        c * (g W * fee I u (D * modulus Q * modulus W)) + E := by
    simpa only [g,mul_assoc,mul_comm,mul_left_comm] using hmain W hw
  have hh' (r) (hr : r ∈ Q) :
      liftPrice T w r ≤ c * ((1/(r:ℝ)) * fee I u (D * modulus Q * r)) +
        (c * μ) * (1/(r:ℝ)) + E := by
    exact (hlift r hr).trans_eq (by ring)
  refine le_trans (add_le_add (Finset.sum_le_sum hh) (Finset.sum_le_sum hh')) ?_
  simp only [tail,invSum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  exact le_of_eq (by ring)

set_option maxHeartbeats 600000 in
noncomputable def localFee (A : Family) (Q : Finset ℕ) (D n : ℕ) :=
  (∑ W ∈ A, if n ∣ D * modulus Q * modulus W then g W else 0) +
    ∑ r ∈ Q, if n ∣ D * modulus Q * r then 1/(r:ℝ) else 0

set_option maxHeartbeats 600000 in
theorem expand (A : Family) (Q : Finset ℕ) (D : ℕ) (I : Finset Packet) (u : Packet → ℝ) :
    tail A Q D I u = ∑ i ∈ I, localFee A Q D i.1 * u i := by
  unfold tail localFee fee
  simp only [Finset.sum_filter,Finset.mul_sum,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun W _ => ?_
    by_cases h : i.fst ∣ D * modulus Q * modulus W <;> simp [h]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases h : i.fst ∣ D * modulus Q * r <;> simp [h]

end FiveCycle.SieveLoss
end

/- Upstream section SieveRadical. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt

namespace FiveCycle.SieveRadical

set_option maxHeartbeats 550000 in
def required (D n : ℕ) := n.primeFactors.filter fun p => ¬ p ∣ D

variable {Q W S : Finset ℕ} {D n b : ℕ}

set_option maxHeartbeats 550000 in
theorem prime (D n : ℕ) : Primes (required D n) :=
  fun _ h => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).1

set_option maxHeartbeats 550000 in
theorem large (hd : SievePaid.small ∣ D) {p : ℕ} (h : p ∈ required D n) :
    17 ≤ p := by
  by_contra! hh
  have hc : ∀ i : Fin 17, i.val.Prime → i.val ∣ SievePaid.small := by decide
  exact (Finset.mem_filter.mp h).2 ((hc ⟨p,hh⟩ (prime D n p h)).trans hd)

set_option maxHeartbeats 550000 in
theorem shrink (hp : Primes W) (hd : ∀ p ∈ W, ¬p ∣ D) (hn : 0 < n)
    (h : n ∣ b * modulus W) : n ∣ b * modulus (required D n) := by
  let R := required D n
  have hc : n.Coprime (modulus (W \ R)) := by
    refine Nat.coprime_prod_right_iff.mpr fun p hm => ?_
    obtain ⟨hw,hr⟩ := Finset.mem_sdiff.mp hm
    exact ((hp p hw).coprime_iff_not_dvd.mpr fun hx =>
      hr (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp p hw,hx,hn.ne'⟩,hd p hw⟩)).symm
  have he : modulus (W ∩ R) * modulus (W \ R) = modulus W := by
    rw [modulus,modulus,← Finset.prod_union (by simp [Finset.disjoint_left]; aesop)]
    congr 1
    ext p
    simp <;> tauto
  rw [← he,← mul_assoc] at h
  exact (hc.dvd_of_dvd_mul_right h).trans (mul_dvd_mul (dvd_refl _)
    (Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right))

set_option maxHeartbeats 550000 in
theorem size (hQ : Primes Q) (hW : Primes W)
    (hd : ∀ p ∈ Q, ¬p ∣ D) (hw : ∀ p ∈ W, ¬p ∣ D)
    (hn : 0 < n) (hD : 0 < D) (h : n ∣ D * modulus Q * modulus W) :
    n ≤ D * modulus (required D n)^2 := by
  have hh := shrink hW hw hn h
  rw [mul_right_comm] at hh
  have hu := shrink hQ hd hn hh
  rw [mul_assoc,← pow_two] at hu
  exact Nat.le_of_dvd (mul_pos hD (pow_pos
    (Finset.prod_pos fun i hi => (prime D n i hi).pos) _)) hu

set_option maxHeartbeats 550000 in
theorem missing (hQ : Primes Q) (hW : Primes W) (hs : Q ⊆ S)
    (h : n ∣ D * modulus Q * modulus W) : required D n \ S ⊆ W := by
  intro p hp
  obtain ⟨hr,hh⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hf,hd⟩ := Finset.mem_filter.mp hr
  obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hf
  rcases hpr.dvd_mul.mp (hpn.trans h) with hu | hu
  · exact False.elim (hh (hs (PrimitiveCrt.mem_of_dvd hQ hpr ((hpr.dvd_mul.mp hu).resolve_left hd))))
  · exact PrimitiveCrt.mem_of_dvd hW hpr hu

end FiveCycle.SieveRadical
end

/- Upstream section SieveFree. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.SieveScreen FiveCycle.SieveLoss FiveCycle.SieveLower
open FiveCycle.SieveMain FiveCycle.ShortJoin FiveCycle.ShortPair

namespace FiveCycle.SieveFree

variable {Q W U R : Finset ℕ} {d P z : ℕ}

set_option maxHeartbeats 600000 in
theorem pos (hp : Primes W) : 0 ≤ g W := by
  refine Finset.prod_nonneg fun p h => ?_
  have hh : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
  exact div_nonneg (by norm_num) (sub_nonneg.mpr hh.le)

set_option maxHeartbeats 600000 in
theorem mass (hd : SievePaid.small ∣ d) (P : ℕ) (Q : Finset ℕ) (hz : 1 < z) :
    (∑ W ∈ (primes d P z Q).powerset, g W) ≤ factor z := by
  let S := primes d P z Q
  have hc := (by decide : 12 ∣ SievePaid.small).trans hd
  have h := main hd P Q hz
  have hm : 0 < model S density :=
    pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one h) (factor_pos hz).le
  apply le_of_mul_le_mul_right _ hm
  refine le_trans ?_ h
  unfold g
  rw [← Finset.prod_one_add,model,← Finset.prod_mul_distrib]
  apply Finset.prod_le_one₀
  · intro p hp
    obtain ⟨hl,hh,_⟩ := local_bounds hc hp
    exact mul_nonneg (by linarith) (by linarith)
  · intro p _
    nlinarith [sq_nonneg (density p)]

set_option maxHeartbeats 600000 in
theorem peel (A : Family) (hu : Primes U) (hr : Primes R)
    (hs : inside A U) (hh : ∀ W ∈ A, R ⊆ W) :
    (∑ W ∈ A, g W) ≤ g R * ∑ W ∈ U.powerset, g W := by
  let f (W : Finset ℕ) := W \ R
  have he (W) (hw : W ∈ A) : f W ∪ R = W := Finset.sdiff_union_of_subset (hh W hw)
  have hi : Set.InjOn f ↑A := by
    intro W hw X hx h
    exact (he W hw).symm.trans ((congrArg (· ∪ R) h).trans (he X hx))
  have hm : A.image f ⊆ U.powerset := by
    intro V h
    obtain ⟨W,hw,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset.trans (hs W hw))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (f := g) hm
      (fun W h _ => pos fun p hp => hu p (Finset.mem_powerset.mp h hp))) (pos hr))
  rw [Finset.sum_image hi,Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun W hw => ?_)
  rw [mul_comm, g,g,g,← Finset.prod_union (show Disjoint (f W) R from Finset.sdiff_disjoint),he W hw]

end FiveCycle.SieveFree
end

/- Upstream section SieveEnvelope. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.SieveScreen FiveCycle.SieveLoss FiveCycle.SieveLower
open FiveCycle.SieveMain FiveCycle.ShortJoin FiveCycle.SieveRadical FiveCycle.SieveFree

namespace FiveCycle.SieveEnvelope

variable {Q S : Finset ℕ} {D d P z n : ℕ}

set_option maxHeartbeats 600000 in
noncomputable def cost (D n : ℕ) (S : Finset ℕ) := g (required D n \ S)

set_option maxHeartbeats 600000 in
theorem pos (D n : ℕ) (S : Finset ℕ) : 0 ≤ cost D n S :=
  SieveFree.pos fun p hp => prime D n p (Finset.mem_sdiff.mp hp).1

set_option maxHeartbeats 600000 in
theorem lift (hQ : Primes Q) (hs : Q ⊆ S) :
    (∑ r ∈ Q, if n ∣ D * modulus Q * r then 1/(r:ℝ) else 0) ≤
      cost D n S * Q.card := by
  rw [mul_comm (cost D n S),← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun r hr => ?_
  split
  · next h =>
    have hp : Primes {r} := by simpa [Primes] using hQ r hr
    have hh := missing hQ hp hs (D := D) (n := n) (by simpa [modulus] using h)
    have he : required D n \ S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hmem
      have hpr : p = r := Finset.mem_singleton.mp (hh hmem)
      exact (Finset.mem_sdiff.mp hmem).2 (hpr ▸ hs hr)
    simpa [cost,he,g] using (one_div_le_one_div_of_le zero_lt_one
      (show (1:ℝ) ≤ r by exact_mod_cast (hQ r hr).one_le))
  · exact pos _ _ _

set_option maxHeartbeats 600000 in
theorem envelope (hQ : Primes Q) (hs : Q ⊆ S) (hd : SievePaid.small ∣ d)
    (hz : 1 < z) (P D n : ℕ) :
    localFee (indices (primes d P z Q) z) Q D n ≤ cost D n S * (factor z + S.card) := by
  let U := primes d P z Q
  let A := (indices U z).filter fun W => n ∣ D * modulus Q * modulus W
  have hp : Primes U := fun p h => (Finset.mem_filter.mp h).2.1
  have hi : inside A U := fun W hw =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
  have hr : Primes (required D n \ S) := fun p h =>
    prime D n p (Finset.mem_sdiff.mp h).1
  rw [localFee,← Finset.sum_filter,mul_add]
  refine add_le_add ?_ ((lift hQ hs).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card hs)) (pos D n S)))
  refine (peel A hp hr hi ?_).trans (mul_le_mul_of_nonneg_left (mass hd P Q hz) (pos D n S))
  intro W hw
  exact missing hQ (fun p h => hp p (hi W hw h)) hs (Finset.mem_filter.mp hw).2

end FiveCycle.SieveEnvelope
end

/- Upstream section SieveReach. -/
section
open scoped BigOperators Classical
open FiveCycle.MasterCrt FiveCycle.SieveScreen FiveCycle.SieveLoss FiveCycle.SieveLower
open FiveCycle.SieveRadical FiveCycle.SieveEnvelope

namespace FiveCycle.SieveReach

variable {Q S W : Finset ℕ} {D n Z r : ℕ}

set_option maxHeartbeats 550000 in
theorem one_le (hp : Primes W) : 1 ≤ (modulus W : ℝ) * g W := by
  rw [modulus,Nat.cast_prod,g,← Finset.prod_mul_distrib]
  refine Finset.one_le_prod₀ ?_
  intro p h
  have hh : (1:ℝ) < p := by exact_mod_cast (hp p h).one_lt
  rw [density,← mul_div_assoc]
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

set_option maxHeartbeats 550000 in
theorem charge (hQ : Primes Q) (hW : Primes W) (hs : Q ⊆ S)
    (h : n ∣ D * modulus Q * modulus W) (hz : modulus W ≤ Z) :
    1 ≤ (Z:ℝ) * cost D n S := by
  have hu := missing hQ hW hs h
  have hdiv : modulus (required D n \ S) ∣ modulus W :=
    Finset.prod_dvd_prod_of_subset _ _ _ hu
  have hl := (Nat.le_of_dvd (Finset.prod_pos fun i hi => (hW i hi).pos) hdiv).trans hz
  exact (one_le (fun p hp => hW p (hu hp))).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (pos D n S))

set_option maxHeartbeats 550000 in
theorem lift_charge (hQ : Primes Q) (hs : Q ⊆ S) (hr : r ∈ Q)
    (h : n ∣ D * modulus Q * r) : cost D n S = 1 := by
  have hh := missing hQ (show Primes {r} by simpa [Primes] using hQ r hr)
    hs (D := D) (n := n) (by simpa [modulus] using h)
  have he : required D n \ S = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    have hpr : p = r := Finset.mem_singleton.mp (hh hp)
    exact (Finset.mem_sdiff.mp hp).2 (hpr ▸ hs hr)
  simp [cost,g,he]

set_option maxHeartbeats 550000 in
theorem dominate (D n : ℕ) (S : Finset ℕ) :
    cost D n S ≤ SieveRisk.cost (required D n).powerset modulus
      (fun W => g (required D n \ W)) S := by
  let R := required D n
  have hm : R ∩ S ∈ R.powerset := Finset.mem_powerset.mpr Finset.inter_subset_left
  have hd : modulus (R ∩ S) ∣ modulus S :=
    Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right
  have he : R \ (R ∩ S) = R \ S := by ext; simp
  have hnn (W : Finset ℕ) (_ : W ∈ R.powerset) :
      0 ≤ if modulus W ∣ modulus S then g (R \ W) else 0 := by
    split
    · exact pos D n W
    · exact le_rfl
  have hh := Finset.single_le_sum hnn hm
  rw [if_pos hd,he] at hh
  exact hh

set_option maxHeartbeats 550000 in
theorem mean_eq (R : Finset ℕ) :
    SieveRisk.mean R.powerset modulus (fun W => g (R \ W)) =
      ∏ p ∈ R, (density p + (p:ℝ)^(-89/100:ℝ)) := by
  simp_rw [add_comm (density _)]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [modulus,Nat.cast_prod,Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
  rfl

end FiveCycle.SieveReach
end
