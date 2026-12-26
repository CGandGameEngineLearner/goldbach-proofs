import Mathlib


/- The auxiliary word recurrences and integer arithmetic below are adapted
from qubyyang, Conjectures.Collatz.IntegerDisplacement, commit 372f67965
in goldbach-proofs, Apache 2.0. We extend the identity to every length,
and also extract the cyclic permutation of the full numerators. -/
open Finset Function
namespace WindowGCD

variable (p : ℕ → Prop) [DecidablePred p]

private def positions (i k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun j => p (i + j))

private def weight (i k : ℕ) : ℕ := (positions p i k).card

private def numerator (i k : ℕ) : ℕ :=
  (positions p i k).sum (fun t => 2 ^ t * 3 ^ ((positions p i k).filter (fun j => t < j)).card)

private theorem positions_succ (i k : ℕ) :
    positions p i (k + 1) =
      if p (i + k) then insert k (positions p i k) else positions p i k := by
  simp only [positions, Finset.range_add_one, Finset.filter_insert]

private theorem weight_succ (i k : ℕ) :
    weight p i (k + 1) = weight p i k + (if p (i + k) then 1 else 0) := by
  have hk : k ∉ positions p i k := by simp [positions]
  by_cases hb : p (i + k)
  · simp only [weight, positions_succ, ite_eq_left hb, Finset.card_insert_of_notMem hk]
  · simp only [weight, positions_succ, ite_eq_right hb, Nat.add_zero]

private theorem numerator_succ (i k : ℕ) :
    numerator p i (k + 1) =
      3 ^ (if p (i + k) then 1 else 0 : ℕ) * numerator p i k +
        2 ^ k * (if p (i + k) then 1 else 0) := by
  have hk : k ∉ positions p i k := by simp [positions]
  by_cases hb : p (i + k)
  · have hlast : (insert k (positions p i k)).filter (fun j => k < j) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Nat.lt_irrefl _
      · have hjk : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        omega
    have hlater (t : ℕ) (ht : t ∈ positions p i k) :
        ((insert k (positions p i k)).filter (fun j => t < j)).card =
          ((positions p i k).filter (fun j => t < j)).card + 1 := by
      have htk : t < k := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have hnot : k ∉ (positions p i k).filter (fun j => t < j) :=
        fun h => hk (Finset.mem_filter.mp h).1
      rw [Finset.filter_insert, ite_eq_left htk, Finset.card_insert_of_notMem hnot]
    simp only [numerator, positions_succ, ite_eq_left hb, Finset.sum_insert hk, hlast,
      Finset.card_empty, pow_zero, mul_one, pow_one]
    rw [add_comm (2 ^ k), Finset.mul_sum]
    apply congrArg (fun z : ℕ => z + 2 ^ k)
    apply Finset.sum_congr rfl
    intro t ht
    rw [hlater t ht, pow_succ]
    ring
  · simp only [numerator, positions_succ, ite_eq_right hb, pow_zero, one_mul, mul_zero, add_zero]

private theorem numerator_add (i a b : ℕ) :
    numerator p i (a + b) =
      3 ^ weight p (i + a) b * numerator p i a + 2 ^ a * numerator p (i + a) b := by
  induction b with
  | zero => simp [weight, numerator, positions]
  | succ b ih =>
      rw [Nat.add_succ, numerator_succ p i (a + b), numerator_succ p (i + a) b,
        weight_succ p (i + a) b, ih, Nat.add_assoc i a b, pow_add 3, pow_add 2]
      ring

private theorem abs_sub_cast (a b : ℕ) :
    ((a : ℤ) - (b : ℤ)).natAbs = (a - b) + (b - a) := by
  rcases le_total b a with h | h
  · rw [← Int.ofNat_sub h]
    simp only [Int.natAbs_natCast, Nat.sub_eq_zero_of_le h, add_zero]
  · rw [show (a : ℤ) - (b : ℤ) = -((b : ℤ) - (a : ℤ)) by ring,
      Int.natAbs_neg, ← Int.ofNat_sub h]
    simp only [Int.natAbs_natCast, Nat.sub_eq_zero_of_le h, zero_add]

private theorem gcd_affine (d a b q : ℕ) (x y : ℤ) (hc : d.Coprime a)
    (he : (a : ℤ) * x = y * (b : ℤ) + (d : ℤ) * (q : ℤ)) :
    d.gcd x.natAbs = d.gcd (y.natAbs * b) := by
  calc
    _ = Int.gcd (d : ℤ) ((a : ℤ) * x) := by
      simp only [Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast]
      exact (hc.symm.gcd_mul_left_cancel_right x.natAbs).symm
    _ = Int.gcd (d : ℤ) (y * (b : ℤ)) := by
      rw [he, add_comm (y * (b : ℤ)), Int.gcd_mul_left_add_right]
    _ = _ := by simp only [Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast]

private theorem gcd_factor (d b t : ℕ) (hd : 0 < d) :
    d.gcd (t * b) = d.gcd b * (d / d.gcd b).gcd t := by
  let g := d.gcd b
  have hD : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d b)
  have hB : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right d b)
  have hc : (b / g).Coprime (d / g) :=
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b hd)).symm
  change d.gcd (t * b) = g * (d / g).gcd t
  calc
    _ = (g * (d / g)).gcd (g * ((b / g) * t)) := by
      rw [← mul_assoc, hD, hB, mul_comm b t]
    _ = _ := by rw [Nat.gcd_mul_left, hc.gcd_mul_left_cancel_right t]


private def step (d x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x+d)/2
private def Fval (n : ℕ) (s : Finset ℕ) (i : ℕ) :=
  numerator (fun x => x % n ∈ s) i n
private def delta (d a b : ℕ) := d.gcd ((a-b)+(b-a))

private lemma orbit (n : ℕ) (s : Finset ℕ) (hn : 0 < n) (hs : s ⊆ range n)
    (hcard : 0 < s.card) (hlt : 3 ^ s.card < 2 ^ n) :
    let d := 2 ^ n - 3 ^ s.card
    let F := Fval n s
    let g := d.gcd (F 0)
    d.Coprime 6 ∧ (∀ i, 0 < F i) ∧
    (∀ i, F (i+n) = F i) ∧
    (∀ i, F (i+1) = step d (F i)) ∧
    (∀ i, d.gcd (F i) = g) ∧
    ∀ i h : ℕ, delta d (F (i+h)) (F i) =
      g * delta (d/g) (2^h) (3^(weight (fun x => x % n ∈ s) i h)) := by
  dsimp only
  let p : ℕ → Prop := fun x => x % n ∈ s
  let _ : DecidablePred p := fun x => inferInstanceAs (Decidable (x % n ∈ s))
  let F := fun a : ℕ => numerator p a n
  let d : ℕ := 2 ^ n - 3 ^ s.card
  let g := d.gcd (F 0)
  have hfull (a : ℕ) : weight p a n = s.card := by
    unfold weight
    refine Finset.card_bij (fun j _ => (a + j) % n) ?_ ?_ ?_
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro j hj k hk he
      have hm : Nat.ModEq n j k := Nat.ModEq.add_left_cancel' a he
      change j % n = k % n at hm
      have hjlt : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hklt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      simpa only [Nat.mod_eq_of_lt hjlt, Nat.mod_eq_of_lt hklt] using hm
    · intro b hb
      have hb' : b < n := Finset.mem_range.mp (hs hb)
      let j := (n - a % n + b) % n
      have hsum : a % n + (n - a % n + b) = n + b := by
        have := Nat.mod_lt a hn
        omega
      have hj : (a + j) % n = b := by
        dsimp only [j]
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod a n (n - a % n + b), hsum,
          Nat.add_mod_left, Nat.mod_eq_of_lt hb']
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩, hj⟩
      change (a + j) % n ∈ s
      rwa [hj]
  have hperiod (a k : ℕ) : positions p (a + n) k = positions p a k := by
    unfold positions
    apply Finset.filter_congr
    intro j _
    change ((a + n + j) % n ∈ s) ↔ ((a + j) % n ∈ s)
    rw [show a + n + j = (a + j) + n by omega, Nat.add_mod_right]
  have hsplit (a k : ℕ) :
      3 ^ weight p a k * F a + 2 ^ n * numerator p a k =
        3 ^ s.card * numerator p a k + 2 ^ k * F (a + k) := by
    have h₁ := numerator_add p a n k
    have h₂ := numerator_add p a k n
    have hw : weight p (a + n) k = weight p a k := congrArg Finset.card (hperiod a k)
    have hnum : numerator p (a + n) k = numerator p a k := by
      unfold numerator
      rw [hperiod a k]
    rw [Nat.add_comm n k, hw, hnum] at h₁
    rw [hfull (a + k)] at h₂
    exact h₁.symm.trans h₂
  have hdadd : d + 3 ^ s.card = 2 ^ n := Nat.sub_add_cancel hlt.le
  have hdpos : 0 < d := Nat.sub_pos_of_lt hlt
  have hc2 : d.Coprime 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hdiv
    have ht : 2 ∣ d + 3 ^ s.card := hdadd.symm ▸ dvd_pow_self 2 hn.ne'
    exact (by decide : ¬ 2 ∣ (3 : ℕ))
      (Nat.prime_two.dvd_of_dvd_pow ((Nat.dvd_add_iff_right hdiv).mpr ht))
  have hc3 : d.Coprime 3 := by
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hdiv
    have ht : 3 ∣ 2 ^ n := hdadd ▸ Nat.dvd_add hdiv (dvd_pow_self 3 hcard.ne')
    exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow ht)
  have hdaddZ : (d : ℤ) + (3 : ℤ) ^ s.card = (2 : ℤ) ^ n := by
    exact_mod_cast hdadd
  have haff (a k : ℕ) :
      (2 : ℤ) ^ k * (F (a + k) : ℤ) =
        (3 : ℤ) ^ weight p a k * (F a : ℤ) + (d : ℤ) * (numerator p a k : ℤ) := by
    have he : (3 : ℤ) ^ weight p a k * (F a : ℤ) +
          (2 : ℤ) ^ n * (numerator p a k : ℤ) =
        (3 : ℤ) ^ s.card * (numerator p a k : ℤ) +
          (2 : ℤ) ^ k * (F (a + k) : ℤ) := by
      exact_mod_cast hsplit a k
    rw [← hdaddZ, add_mul] at he
    linear_combination -he
  have hg (a : ℕ) : d.gcd (F a) = g := by
    have he : ((2 ^ a : ℕ) : ℤ) * (F a : ℤ) =
        ((3 ^ weight p 0 a : ℕ) : ℤ) * (F 0 : ℤ) +
          (d : ℤ) * (numerator p 0 a : ℤ) := by
      simpa only [Nat.zero_add, Nat.cast_pow, Nat.cast_ofNat] using haff 0 a
    have hh := gcd_affine d (2 ^ a) (F 0) (numerator p 0 a)
      (F a : ℤ) ((3 ^ weight p 0 a : ℕ) : ℤ) (hc2.pow_right a) he
    simpa only [Int.natAbs_natCast, (hc3.pow_right (weight p 0 a)).symm.gcd_mul_left_cancel_right
      (F 0), g] using hh

  refine ⟨hc2.mul_right hc3,fun i => ?_,fun i => ?_, fun i => ?_, hg, fun i h => ?_⟩
  · change 0 < numerator p i n
    apply Finset.sum_pos (fun _ _ => by positivity)
    exact Finset.card_pos.mp (show 0 < weight p i n by rw [hfull]; exact hcard)
  · change numerator p (i+n) n = numerator p i n
    unfold numerator
    rw [hperiod i n]
  · change F (i+1) = step d (F i)
    have HH := haff i 1
    have odd := Nat.odd_iff.mp hc2.odd_of_right
    rw [show (1:ℕ) = 0+1 from rfl, numerator_succ p i 0, weight_succ p i 0] at HH
    by_cases h : p i
    · have eq : 2 * F (i+1) = 3 * F i + d := by
        simp [h, numerator, weight, positions] at HH
        omega
      rw [step, ite_eq_right (show F i % 2 ≠ 0 by omega)]
      omega
    · have eq : 2 * F (i+1) = F i := by
        simp [h, numerator, weight, positions] at HH
        omega
      rw [step, ite_eq_left (show F i % 2 = 0 by omega)]
      omega
  · let w := weight p i h
    change d.gcd ((F (i+h) - F i) + (F i - F (i+h))) =
      g * (d/g).gcd ((2^h - 3^w) + (3^w - 2^h))
    have hdiff : ((2 ^ h : ℕ) : ℤ) * ((F (i + h) : ℤ) - (F i : ℤ)) =
        ((3 : ℤ) ^ w - (2 : ℤ) ^ h) * (F i : ℤ) + (d : ℤ) * (numerator p i h : ℤ) := by
      simp only [Nat.cast_pow, Nat.cast_ofNat, w]
      linear_combination haff i h
    have hdist : ((3 : ℤ) ^ w - (2 : ℤ) ^ h).natAbs =
        ((2 : ℕ) ^ h - 3 ^ w) + (3 ^ w - 2 ^ h) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, add_comm] using abs_sub_cast (3 ^ w) (2 ^ h)
    have he := gcd_affine d (2 ^ h) (F i) (numerator p i h)
      ((F (i + h) : ℤ) - (F i : ℤ)) ((3 : ℤ) ^ w - (2 : ℤ) ^ h)
      (hc2.pow_right h) hdiff
    rw [abs_sub_cast (F (i + h)) (F i), hdist] at he
    rw [he, gcd_factor d (F i) _ hdpos, hg i]

private theorem cycleList (f : ℕ → ℕ) (n : ℕ) (hn : 0 < n) (T : ℕ → ℕ)
    (cy : ∀ i, f (i+n) = f i) (nxt : ∀ i, f (i+1) = T (f i)) :
    let R := (range n).image f
    let p := R.card
    0 < p ∧ p ∣ n ∧ R = (range p).image f ∧ Set.InjOn f ↑(range p) ∧
      (∀ i, f (i+p) = f i) ∧ ∀ i, f i = f 0 ↔ p ∣ i := by
  let p := minimalPeriod T (f 0)
  have H (i : ℕ) : f i = T^[i] (f 0) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [nxt, ih, iterate_succ_apply']
  have q : IsPeriodicPt T n (f 0) := by
    change T^[n] (f 0) = f 0
    rw [← H]; simpa using cy 0
  have hp : 0 < p := q.minimalPeriod_pos hn
  have hd : p ∣ n := q.minimalPeriod_dvd
  have hi : Set.InjOn f ↑(range p) := by
    intro a ha b hb e
    rw [H a,H b] at e
    exact iterate_injOn_Iio_minimalPeriod (f := T) (x := f 0)
      (mem_range.mp ha) (mem_range.mp hb) e
  have hR : (range n).image f = (range p).image f := by
    apply Subset.antisymm _ (image_mono f (range_mono (Nat.le_of_dvd hn hd)))
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨i % p,mem_range.mpr (Nat.mod_lt i hp),by
      rw [H (i % p),H i]; exact iterate_mod_minimalPeriod_eq⟩
  have hc : ((range n).image f).card = p := by rw [hR, card_image_of_injOn hi, card_range]
  dsimp only
  rw [hc]
  refine ⟨hp,hd,hR,hi,?_,?_⟩
  · intro i
    rw [H (i+p),H i]; exact iterate_add_minimalPeriod_eq
  · intro i
    rw [H i]
    exact isPeriodicPt_iff_minimalPeriod_dvd


private lemma heavy (d x y z k : ℕ) (hd : 0 < d)
    (hy : d ≤ k * delta d x y) (hz : d ≤ k * delta d x z) :
    d ≤ k^2 * delta d y z := by
  let a := delta d x y
  let b := delta d x z
  have ha : a ∣ d := Nat.gcd_dvd_left _ _
  have hb : b ∣ d := Nat.gcd_dvd_left _ _
  have hyz : a.gcd b ∣ delta d y z := by
    apply Nat.dvd_gcd ((Nat.gcd_dvd_left a b).trans ha)
    rw [← abs_sub_cast, ← Int.natCast_dvd]
    have sub (u v : ℕ) (h : u ∣ delta d x v) : (u:ℤ) ∣ (x:ℤ) - v := by
      rw [Int.natCast_dvd, abs_sub_cast]
      exact h.trans (Nat.gcd_dvd_right _ _)
    convert dvd_sub (sub _ _ (Nat.gcd_dvd_right a b)) (sub _ _ (Nat.gcd_dvd_left a b)) using 1
    ring
  have lo := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left ((y-z)+(z-y)) hd) hyz
  have hi := Nat.le_of_dvd hd (Nat.lcm_dvd ha hb)
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    d*d ≤ (k*a)*(k*b) := Nat.mul_le_mul hy hz
    _ = k^2 * (a.gcd b * a.lcm b) := by rw [Nat.gcd_mul_lcm]; ring
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul lo hi)

private lemma smalldelta (q i j k : ℕ) (hi : 0 < i) (hij : j ≤ i) (hk : i ≤ k) :
    delta q (2^i) (3^j) ≤ 3^k := by
  have hne : 2^i ≠ 3^j := by
    intro e
    have h : 2 ∣ (3:ℕ)^j := e ▸ dvd_pow_self 2 hi.ne'
    exact (by decide : ¬ 2 ∣ (3:ℕ)) (Nat.prime_two.dvd_of_dvd_pow h)
  have h2 : 2^i ≤ (3:ℕ)^k := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) i).trans
    (Nat.pow_le_pow_right (by decide) hk)
  have h3 : 3^j ≤ (3:ℕ)^k := Nat.pow_le_pow_right (by decide) (hij.trans hk)
  unfold delta
  apply (Nat.gcd_le_right q (by omega)).trans
  rcases le_total ((2:ℕ)^i) (3^j) with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    exact (Nat.sub_le _ _).trans h3
  · rw [Nat.sub_eq_zero_of_le h,add_zero]
    exact (Nat.sub_le _ _).trans h2

private lemma oneRow (d p k : ℕ) (f : ℕ → ℕ) (hd : 0 < d) (hk : 0 < k)
    (hp : k ≤ p)
    (gap : ∀ i j : ℕ, i < j → j ≤ i+k → k^2 * delta d (f j) (f i) < d)
    (x : ℕ) :
    k * (∑ i ∈ range p, delta d x (f i)) ≤ 3 * d * p := by
  let L := fun i => delta d x (f i)
  let A := (range p).filter (fun i => d ≤ k * L i)
  have dif (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (hij : i / k = j / k) : ¬ i < j := by
    intro lt
    have v := Nat.lt_div_mul_add (a := j) hk
    rw [← hij] at v
    have t := Nat.div_mul_le_self i k
    exact (gap i j lt (by omega)).not_ge
      (heavy _ _ _ _ k hd (mem_filter.mp hj).2 (mem_filter.mp hi).2)
  have size : A.card ≤ p/k+1 := by
    rw [← card_range (p/k+1)]
    refine card_le_card_of_injOn (fun i => i/k) ?_ ?_
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp hi).1).le))
    · intro i hi j hj he
      exact le_antisymm (le_of_not_gt (dif j i hj hi he.symm))
        (le_of_not_gt (dif i j hi hj he))
  have hA : k*A.card ≤ 2*p := by
    have h := Nat.mul_le_mul_right k size
    rw [add_mul,one_mul,mul_comm A.card] at h
    have := Nat.div_mul_le_self p k
    omega
  change k * (∑ i ∈ range p, L i) ≤ _
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ range p, (d + if d ≤ k*L i then k*d else 0) := by
      apply sum_le_sum
      intro i _
      split
      · exact (Nat.mul_le_mul_left k (Nat.gcd_le_left _ hd)).trans (Nat.le_add_left _ _)
      · omega
    _ = p*d + A.card*(k*d) := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range]
      simp only [smul_eq_mul];rfl
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right d hA]


private lemma step_eq (q x : ℕ) (h : Odd q) :
    2 * step q x = if x % 2 = 0 then x else 3*x + q := by
  have := Nat.odd_iff.mp h
  unfold step
  split <;> omega

private lemma scale (q g x : ℕ) (hq : Odd q) (hg : Odd g) :
    step (g*q) (g*x) = g*step q x := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [step_eq _ _ (hg.mul hq),mul_left_comm 2 g,step_eq _ _ hq]
  have e : g*x % 2 = x % 2 := by rw [Nat.mul_mod, Nat.odd_iff.mp hg,one_mul,Nat.mod_mod]
  rw [e]
  split <;> ring

private def numSet (n : ℕ) (s : Finset ℕ) := (range n).image (Fval n s)
private def energy (d : ℕ) (A : Finset ℕ) := ∑ x ∈ A, ∑ y ∈ A, delta d x y
private def dens : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ range n →
      0 < s.card → 3 ^ s.card < 2 ^ n →
      let d := 2 ^ n - 3 ^ s.card
      let p := (numSet n s).card
      let q := d / Nat.gcd d (Fval n s 0)
      1 < q → ε * (d : ℝ) * (p : ℝ)^2 ≤ (energy d (numSet n s) : ℝ) → p ≤ P
private def cycles : Prop :=
    ∀ q : ℕ, 1 < q → Nat.Coprime q 6 → ∃ B : ℕ, ∀ x a : ℕ, 0 < x →
      Nat.Coprime x q → 0 < a → (step q)^[a] x = x → x ≤ B

private theorem sparse (H : cycles) : dens := by
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (3/ε)
  have hkε : 3 < (k:ℝ)*ε := (div_lt_iff₀ hε).mp hk
  have hk0 : 0 < k := by
    exact_mod_cast (show (0:ℝ) < k by exact lt_trans (by positivity) hk)
  have b (q : ℕ) : ∃ B : ℕ, 1 < q → Nat.Coprime q 6 → ∀ x a : ℕ, 0 < x →
      Nat.Coprime x q → 0 < a → (step q)^[a] x = x → x ≤ B := by
    by_cases hq : 1 < q ∧ Nat.Coprime q 6
    · obtain ⟨B,hB⟩ := H q hq.1 hq.2
      exact ⟨B,fun _ _ => hB⟩
    · exact ⟨0,fun h t => (hq ⟨h,t⟩).elim⟩
  choose B hB using b
  let Q := k^2 * 3^k
  refine ⟨max k ((range (Q+1)).sup B + 1),?_⟩
  intro n s hn hs hcard hlt
  let F := Fval n s
  let d := 2^n - 3^s.card
  let g := d.gcd (F 0)
  let q := d / g
  let R := numSet n s
  let p := R.card
  change 1 < q → ε * (d:ℝ) * (p:ℝ)^2 ≤ (energy d R:ℝ) → p ≤ _
  intro hq HE
  obtain ⟨hc,fp,cy,nxt,hg,disp⟩ := orbit n s hn hs hcard hlt
  obtain ⟨hp,_,hr,hi,_,_⟩ := cycleList F n hn (step d) cy nxt
  change ∀ i, F (i+n) = F i at cy
  change ∀ i, F (i+1) = step d (F i) at nxt
  change ∀ i, d.gcd (F i) = g at hg
  change Set.InjOn F ↑(range p) at hi
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hgd : g ∣ d := Nat.gcd_dvd_left _ _
  have hgd' : g*q = d := Nat.mul_div_cancel' hgd
  have hqc : q.Coprime 6 := Nat.Coprime.of_dvd_left (show q ∣ d from ⟨g,by rw [mul_comm,hgd']⟩) hc
  by_cases small : q ≤ Q
  · have hg2 : Odd g := (Nat.Coprime.of_dvd_left hgd hc).of_dvd_right
        (by decide : 2 ∣ (6:ℕ)) |>.odd_of_right
    have hq2 : Odd q := (hqc.of_dvd_right (by decide : 2 ∣ (6:ℕ))).odd_of_right
    let f (i : ℕ) := F i / g
    have val (i : ℕ) : g*f i = F i := Nat.mul_div_cancel'
      (show g ∣ F i by rw [← hg i]; exact Nat.gcd_dvd_right _ _)
    have acts (i a : ℕ) : (step q)^[a] (f i) = f (i+a) := by
      induction a with
      | zero => rfl
      | succ a ih =>
        rw [iterate_succ_apply',ih,← Nat.add_assoc]
        apply Nat.eq_of_mul_eq_mul_left hgp
        rw [← scale q g _ hq2 hg2,val,val,hgd',nxt]
    have bound (i : ℕ) : f i ≤ B q := by
      apply hB q hq hqc _ n _ _ hn
      · apply Nat.eq_of_mul_eq_mul_left hgp
        rw [acts,val,val,cy]
      · have e := fp i
        change 0 < F i at e
        rw [← val] at e
        exact Nat.pos_of_mul_pos_left e
      · have h : q.Coprime (f i) := by
          have e := hg i
          change d.gcd (F i) = g at e
          rw [← val,← hgd',Nat.gcd_mul_left] at e
          exact Nat.eq_of_mul_eq_mul_left hgp (e.trans (mul_one g).symm)
        exact h.symm
    have le : R ⊆ (range (B q + 1)).image (fun x => g*x) := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨f i, mem_range.mpr (Nat.lt_succ_of_le (bound i)),val i⟩
    have bb : B q ≤ (range (Q+1)).sup B := le_sup (mem_range.mpr (Nat.lt_succ_of_le small))
    exact le_trans ((card_le_card le).trans card_image_le)
      (by rw [card_range]; omega)
  by_cases short : p ≤ k
  · exact le_max_of_le_left short
  have gap (i j : ℕ) (lij : i < j) (u : j ≤ i + k) : k^2 * delta d (F j) (F i) < d := by
    have hw : weight (fun x => x % n ∈ s) i (j-i) ≤ j-i :=
      (card_filter_le ..).trans (card_range _).le
    have e := disp i (j-i)
    rw [Nat.add_sub_of_le lij.le] at e
    change delta d (F j) (F i) = g * delta q (2^(j-i))
      (3^(weight (fun x => x % n ∈ s) i (j-i))) at e
    rw [e,mul_left_comm]
    calc
      _ ≤ g * Q := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (smalldelta _ _ _ _ (by omega) hw (by omega)))
      _ < d := (Nat.mul_lt_mul_of_pos_left (lt_of_not_ge small) hgp).trans_eq hgd'
  have aux : k * energy d R ≤ 3*d*p^2 := by
    unfold energy
    rw [mul_sum]
    calc
      _ ≤ ∑ _x ∈ R, 3*d*p := by
        apply sum_le_sum
        intro x _
        have e : R = (range p).image F := hr
        rw [e,sum_image hi]
        exact oneRow d p k F hd hk0 (by omega) gap x
      _ = _ := by rw [sum_const,smul_eq_mul]; change p * _ = _;ring
  have aux' : (k:ℝ) * energy d R ≤ 3*d*(p:ℝ)^2 := by exact_mod_cast aux
  have hpp : 0 < p := hp
  have H1 := mul_le_mul_of_nonneg_left HE (Nat.cast_nonneg (α := ℝ) k)
  have H2 := mul_lt_mul_of_pos_right hkε (show (0:ℝ) < d*(p:ℝ)^2 by exact mul_pos (Nat.cast_pos.mpr hd) (pow_pos (Nat.cast_pos.mpr hpp) _))
  exfalso
  linarith


private lemma cycleWord (q x : ℕ) (hq : 1 < q) (hqc : q.Coprime 6)
    (hx : 0 < x) (hxc : x.Coprime q) (hn : 0 < minimalPeriod (step q) x) :
    let n := minimalPeriod (step q) x
    ∃ s : Finset ℕ, s ⊆ range n ∧ 0 < s.card ∧ 3^s.card < 2^n ∧
      ∃ g : ℕ, 0 < g ∧ 2^n - 3^s.card = g*q ∧
        ∀ i, Fval n s i = g*(step q)^[i] x := by
  let n := minimalPeriod (step q) x
  let X := fun i : ℕ => (step q)^[i] x
  have Xn : X n = x := (isPeriodicPt_minimalPeriod _ _).eq
  let s := (range n).filter (fun i => X i % 2 = 1)
  let p := fun i : ℕ => i % n ∈ s
  have hs : s ⊆ range n := filter_subset _ _
  have pX (i : ℕ) : p i ↔ X i % 2 = 1 := by
    have m : X (i % n) = X i := iterate_mod_minimalPeriod_eq
    simp [p,s,m]; intro _; exact Nat.mod_lt i hn
  have hw : positions p 0 n = s := by
    ext i
    by_cases hi : i < n
    · simp [positions,p,hi,Nat.mod_eq_of_lt hi]
    · have h : i ∉ s := fun h => hi (mem_range.mp (hs h))
      simp [positions,hi,h]
  have hq2 := (hqc.of_dvd_right (by decide : 2 ∣ (6:ℕ))).odd_of_right
  have aff (i : ℕ) :
      2^i * X i = 3^weight p 0 i * x + q * numerator p 0 i := by
    induction i with
    | zero => simp [X,weight,positions,numerator]
    | succ i ih =>
      have e : 2 * X (i+1) = if X i % 2 = 0 then X i else 3*X i+q := by
        unfold X
        rw [iterate_succ_apply',step_eq _ _ hq2]
      rw [pow_succ 2,mul_assoc,e,weight_succ,numerator_succ,zero_add,pow_add]
      by_cases h : X i % 2 = 0
      · have h' : ¬ p i := fun e => by have := (pX i).mp e;omega
        simp only [h',h,ite_true,ite_false,pow_zero,mul_one,one_mul,
          mul_zero,add_zero]
        exact ih
      · have h' := (pX i).mpr (by omega)
        simp only [h',h,ite_true,ite_false,pow_one,mul_one]
        nlinarith only [ih]
  have H : 2^n*x = 3^s.card*x + q*Fval n s 0 := by
    have e := aff n
    rw [Xn,weight,hw] at e
    exact e
  have hsc : 0 < s.card := by
    by_contra! h
    have hz : s = ∅ := card_eq_zero.mp (by omega)
    have e : Fval n s 0 = 0 := by
      change numerator p 0 n = 0
      rw [numerator,hw,hz,sum_empty]
    rw [e,hz,card_empty,pow_zero,one_mul,mul_zero,add_zero] at H
    have hh := Nat.eq_of_mul_eq_mul_right hx (H.trans (one_mul x).symm)
    have : 1 < (2:ℕ)^n := one_lt_pow₀ (by decide) hn.ne'
    omega
  have hF : 0 < Fval n s 0 := by
    change 0 < numerator p 0 n
    apply sum_pos (fun _ _ => by positivity)
    rw [hw]; exact card_pos.mp hsc
  have hlt : 3^s.card < 2^n := by
    have e : 3^s.card*x < 2^n*x := by rw [H];exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hF)
    exact lt_of_mul_lt_mul_right e (by omega)
  let d := 2^n - 3^s.card
  have ha : d*x = q*Fval n s 0 := by
    rw [show d = _ from rfl, Nat.sub_mul,H,Nat.add_sub_cancel_left]
  have hqd : q ∣ d := hxc.symm.dvd_of_dvd_mul_right (ha.symm ▸ dvd_mul_right q (Fval n s 0))
  obtain ⟨g,he⟩ := hqd
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hg : 0 < g := Nat.pos_of_mul_pos_left (he ▸ hd)
  have he' : d = g*q := he.trans (mul_comm _ _)
  have h0 : Fval n s 0 = g*x := by
    apply Nat.mul_left_cancel (show 0 < q by omega)
    rw [← ha,he,mul_assoc]
  obtain ⟨hc,_,_,nxt,_⟩ := orbit n s hn hs hsc hlt
  change d.Coprime 6 at hc
  change ∀ i, Fval n s (i+1) = step d (Fval n s i) at nxt
  have hg2 := ((hc.of_dvd_left (show g ∣ d from ⟨q,he'⟩)).of_dvd_right
    (by decide : 2 ∣ (6:ℕ))).odd_of_right
  refine ⟨s,hs,hsc,hlt,g,hg,he',?_⟩
  intro i
  induction i with
  | zero => exact h0
  | succ i ih => rw [nxt,ih,iterate_succ_apply',he',scale _ _ _ hq2 hg2]

private theorem close (H : dens) : cycles := by
  intro q hq hc
  have hqp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨P,hP⟩ := H (1/q) (by positivity)
  refine ⟨P * (2^P * 3^P),?_⟩
  intro x a hx hxc ha per
  let n := minimalPeriod (step q) x
  have hn : 0 < n := IsPeriodicPt.minimalPeriod_pos ha (show IsPeriodicPt (step q) a x from per)
  obtain ⟨s,hs,hsc,hlt,g,hg,hd,hF⟩ := cycleWord q x hq hc hx hxc hn
  change s ⊆ range n at hs
  change 3^s.card < 2^n at hlt
  change 2^n - 3^s.card = g*q at hd
  change ∀ i, Fval n s i = g * (step q)^[i] x at hF
  let R := numSet n s
  have h0 : Fval n s 0 = g*x := hF 0
  have hR : R.card = n := by
    unfold R numSet
    rw [card_image_of_injOn,card_range]
    intro i hi j hj e
    rw [hF,hF] at e
    exact iterate_injOn_Iio_minimalPeriod (f := step q) (x := x)
      (mem_range.mp hi) (mem_range.mp hj) (Nat.mul_left_cancel hg e)
  have hdv (v : ℕ) (hv : v ∈ R) : g ∣ v := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ⟨_,hF i⟩
  have hE : g*n^2 ≤ energy (g*q) R := by
    calc
      _ = ∑ _u ∈ R, ∑ _v ∈ R, g := by simp only [sum_const,smul_eq_mul,hR];ring
      _ ≤ _ := by
        apply sum_le_sum
        intro u hu
        apply sum_le_sum
        intro v hv
        exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by positivity))
          (Nat.dvd_gcd (dvd_mul_right g q) (Nat.dvd_add (Nat.dvd_sub (hdv u hu) (hdv v hv))
            (Nat.dvd_sub (hdv v hv) (hdv u hu))))
  have e := hP n s hn hs hsc hlt
  dsimp only at e
  rw [hd,h0,Nat.gcd_mul_left,hxc.symm.gcd_eq_one,mul_one,Nat.mul_div_cancel_left _ hg,hR] at e
  have b : n ≤ P := by
    apply e hq
    calc
      _ = ((g*n^2:ℕ):ℝ) := by push_cast;field_simp
      _ ≤ _ := by exact_mod_cast hE
  have e0 : x ≤ Fval n s 0 := by rw [h0]; exact Nat.le_mul_of_pos_left x hg
  apply e0.trans
  let p := fun i : ℕ => i % n ∈ s
  let A := positions p 0 n
  have size : A.card ≤ P := le_trans (card_filter_le _ _) ((card_range n).le.trans b)
  change (∑ t ∈ A, 2^t * 3^(A.filter (fun j => t < j)).card) ≤ _
  calc
    _ ≤ ∑ _t ∈ A, (2^P*3^P) := by
      apply sum_le_sum
      intro i hi
      have hi' : i < n := mem_range.mp (mem_filter.mp hi).1
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hi'.le.trans b))
        (Nat.pow_le_pow_right (by decide) ((card_filter_le ..).trans size))
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ size
end WindowGCD

theorem Conjectures.Collatz.IntegerLayerCriterion : (by
  classical
  exact (let T : ℕ → ℕ → ℕ := fun q x => if x % 2 = 0 then x / 2 else (3 * x + q) / 2; let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; let R : ℕ → Finset ℕ → Finset ℕ := fun n s => (Finset.range n).image (F n s); let E : ℕ → Finset ℕ → ℕ := fun d r => r.sum (fun u => r.sum (fun v => Nat.gcd d ((u - v) + (v - u)))); ((∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ (n : ℕ) (s : Finset ℕ), 0 < n → s ⊆ Finset.range n → 0 < s.card → 3 ^ s.card < 2 ^ n → let d := D n s; let p := (R n s).card; let q := d / Nat.gcd d (F n s 0); 1 < q → ε * (d : ℝ) * (p : ℝ) ^ 2 ≤ (E d (R n s) : ℝ) → p ≤ P) ↔ (∀ q : ℕ, 1 < q → Nat.Coprime q 6 → ∃ B : ℕ, ∀ x a : ℕ, 0 < x → Nat.Coprime x q → 0 < a → (T q)^[a] x = x → x ≤ B)))) := by
  exact show WindowGCD.dens ↔ WindowGCD.cycles from ⟨WindowGCD.close, WindowGCD.sparse⟩
