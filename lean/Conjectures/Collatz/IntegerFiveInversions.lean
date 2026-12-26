import Mathlib

namespace FiveInversionsProof
open Finset
private def V (w : Finset ℕ) (n : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (0,0) (fun i v =>
    if i ∈ w then (v.1+3,3*v.2+2^(v.1+2)) else (v.1+2,9*v.2+5*2^v.1)) n
private def I (n : ℕ) (w : Finset ℕ) :=
  w.sum (fun i => ((Finset.range n).filter (fun j => i < j ∧ j ∉ w)).card)
private def wt (r b : ℕ) : ℤ := if b % 5 = r % 5 then 4 else -1
private def A (r n : ℕ) (k : ℤ) (b : ℕ) : ℤ :=
  ∑ w ∈ (range n).powerset, if (w.card : ℤ) = k then wt r (b + ∑ i ∈ w, i) else 0


-- Count the selected positions before n. Only an unselected new position
-- creates new inversions, one for each selected position preceding it.
private def prefixK (n : ℕ) (w : Finset ℕ) := (w.filter (fun i => i < n)).card

private theorem prefixStep (n : ℕ) (w : Finset ℕ) :
    prefixK (n+1) w = prefixK n w + if n ∈ w then 1 else 0 := by
  have he (i : ℕ) : (if i < n+1 then 1 else 0 : ℕ) =
      (if i < n then 1 else 0) + (if i = n then 1 else 0) := by
    split_ifs <;> omega
  simp only [prefixK, card_filter, he, sum_add_distrib]
  simp

private theorem invStep (n : ℕ) (w : Finset ℕ) :
    I (n+1) w = I n w + if n ∈ w then 0 else prefixK n w := by
  simp only [I, card_filter, sum_range_succ, sum_add_distrib, prefixK]
  by_cases hn : n ∈ w <;> simp [hn]

private theorem valueStep (n : ℕ) (w : Finset ℕ) :
    V w (n+1) = if n ∈ w then ((V w n).1+3, 3*(V w n).2+2^((V w n).1+2))
      else ((V w n).1+2, 9*(V w n).2+5*2^(V w n).1) := rfl

-- Normalizing by the dyadic factor gives this polynomial modulo 25.
-- The next two identities clear denominators, avoiding modular division.
private def residuePoly (n k i : ℕ) := 20*n + 8*k + 10*k^2 + 10*i

private theorem residueSelect (n k i : ℕ) :
    3 * residuePoly n k i + 4 ≡ 8 * residuePoly (n+1) (k+1) i [MOD 25] := by
  have h : 8 * residuePoly (n+1) (k+1) i =
      3 * residuePoly n k i + 4 + 25 * (4*n + 8*k + 2*k^2 + 2*i + 12) := by
    unfold residuePoly
    ring
  rw [h, Nat.modEq_add_modulus_mul_iff]

private theorem residueSkip (n k i : ℕ) :
    9 * residuePoly n k i + 5 ≡ 4 * residuePoly (n+1) k (i+k) [MOD 25] := by
  have h : 9 * residuePoly n k i + 5 + 25 * 3 =
      4 * residuePoly (n+1) k (i+k) + 25 * (4*n + 2*k^2 + 2*i) := by
    unfold residuePoly
    ring
  rw [← Nat.add_modulus_mul_modEq_iff (b := 3), h, Nat.add_modulus_mul_modEq_iff]

private theorem residuePrefix (n : ℕ) (w : Finset ℕ) :
    (V w n).1 = 2*n + prefixK n w ∧
    (V w n).2 ≡ 2^(V w n).1 * residuePoly n (prefixK n w) (I n w) [MOD 25] := by
  induction n with
  | zero => simp [V, I, prefixK, residuePoly, Nat.ModEq]
  | succ n ih =>
    rw [valueStep, prefixStep, invStep]
    obtain ⟨hf, hm⟩ := ih
    by_cases hn : n ∈ w
    · rw [ite_eq_left hn, ite_eq_left hn, ite_eq_left hn, Nat.add_zero]
      refine ⟨by dsimp only; omega, ?_⟩
      dsimp only
      apply ((hm.mul_left 3).add_right _).trans
      rw [pow_add, pow_add,
        show 3 * (2^(V w n).1 * residuePoly n (prefixK n w) (I n w)) + 2^(V w n).1 * 2^2 =
          2^(V w n).1 * (3 * residuePoly n (prefixK n w) (I n w) + 4) by ring,
        mul_assoc]
      exact (residueSelect n (prefixK n w) (I n w)).mul_left _
    · rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn, Nat.add_zero]
      refine ⟨by dsimp only; omega, ?_⟩
      dsimp only
      apply ((hm.mul_left 9).add_right _).trans
      rw [pow_add,
        show 9 * (2^(V w n).1 * residuePoly n (prefixK n w) (I n w)) + 5 * 2^(V w n).1 =
          2^(V w n).1 * (9 * residuePoly n (prefixK n w) (I n w) + 5) by ring,
        mul_assoc]
      exact (residueSkip n (prefixK n w) (I n w)).mul_left _

private theorem residue (t a : ℕ) (_ha : 0 < a) (_ht : a < t) (w : Finset ℕ)
    (hw : w ∈ (range (5*t)).powersetCard (5*a)) :
    (V w (5*t)).2 % 25 = (5 * 2^(10*t+5*a) * (3*a+2*I (5*t) w)) % 25 := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hw
  have hk : prefixK (5*t) w = 5*a := by
    rw [prefixK, filter_true_of_mem (fun _ hi => mem_range.mp (hsub hi)), hcard]
  obtain ⟨hf, hm⟩ := residuePrefix (5*t) w
  rw [hk, show 2*(5*t) = 10*t by omega] at hf
  rw [hf, hk] at hm
  have h (i : ℕ) : residuePoly (5*t) (5*a) i = 5 * (3*a+2*i) + 25 * (4*t+a+10*a^2) := by
    unfold residuePoly
    ring
  rw [h, mul_add, show 2^(10*t+5*a) * (25 * (4*t+a+10*a^2)) =
      25 * (2^(10*t+5*a) * (4*t+a+10*a^2)) by ring, Nat.modEq_add_modulus_mul_iff] at hm
  rw [show 5 * 2^(10*t+5*a) * (3*a+2*I (5*t) w) =
      2^(10*t+5*a) * (5 * (3*a+2*I (5*t) w)) by ring]
  exact hm


-- Count the ordered pairs inside w twice, once in each orientation.
private theorem index (t a : ℕ) (w : Finset ℕ)
    (hw : w ∈ (range (5*t)).powersetCard (5*a)) :
    (I (5*t) w % 5 = a % 5) ↔ (∑ i ∈ w, i) % 5 = (5 - a % 5) % 5 := by
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hw
  let q := fun i => (w.filter (fun j => i < j)).card
  let p := fun i => (w.filter (fun j => j < i)).card
  have swap : ∑ i ∈ w, q i = ∑ i ∈ w, p i := by
    simp only [q, p, Finset.card_filter]
    rw [sum_comm]
  have pair (i : ℕ) (hi : i ∈ w) : q i + p i + 1 = w.card := by
    have hdis : Disjoint (w.filter (fun j => i < j)) (w.filter (fun j => j < i)) := by
      simp only [disjoint_left, mem_filter]
      intro j h1 h2
      omega
    have hun : w.filter (fun j => i < j) ∪ w.filter (fun j => j < i) = w.erase i := by
      ext j
      simp only [mem_union, mem_filter, mem_erase]
      by_cases hj : j ∈ w <;> simp [hj]
      omega
    unfold q p
    rw [← card_union_of_disjoint hdis, hun, card_erase_add_one hi]
  have pairs := sum_congr (s₁ := w) rfl pair
  rw [sum_add_distrib, sum_add_distrib, ← swap, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, mul_one, size] at pairs
  have row (i : ℕ) (hi : i ∈ w) :
      ((range (5*t)).filter (fun j => i < j ∧ j ∉ w)).card + q i + (i + 1) = 5*t := by
    have hi' := mem_range.mp (sub hi)
    have hlow : (range (5*t)).filter (fun j => ¬ i < j) = range (i+1) := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    let s := (range (5*t)).filter (fun j => i < j)
    have hsel : s.filter (fun j => j ∈ w) = w.filter (fun j => i < j) := by
      ext j
      simp only [s, mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨sub h.1, h.2⟩, h.1⟩⟩
    have hs := card_filter_add_card_filter_not (s := s) (fun j => j ∈ w)
    rw [hsel] at hs
    have hr := card_filter_add_card_filter_not (s := range (5*t)) (fun j => i < j)
    rw [hlow, card_range, card_range] at hr
    unfold q
    rw [add_comm _ (w.filter _).card, ← filter_filter]
    exact (congrArg (· + (i + 1)) hs).trans hr
  have rows := sum_congr (s₁ := w) rfl row
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, mul_one, size] at rows
  rw [mul_assoc 5 a] at pairs rows
  unfold I
  omega


-- A is the excess over uniformity, with an offset b in the sum of positions.
-- Integer indices allow the recursion to pass through k = 0 without truncation.
private theorem step (r n : ℕ) (k : ℤ) (b : ℕ) :
    A r (n+1) k b = A r n k b + A r n (k-1) (b+n) := by
  have hn (w : Finset ℕ) (hw : w ∈ (range n).powerset) : n ∉ w :=
    fun h => notMem_range_self (mem_powerset.mp hw h)
  have dis : Disjoint (range n).powerset ((range n).powerset.image (insert n)) := by
    rw [disjoint_left]
    intro w hw h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact hn _ hw (mem_insert_self ..)
  have inj : Set.InjOn (fun w : Finset ℕ => insert n w) ↑((range n).powerset) := by
    intro u hu v hv h
    have e := congrArg (fun s : Finset ℕ => s.erase n) h
    simpa only [erase_insert (hn u hu), erase_insert (hn v hv)] using e
  unfold A
  rw [range_add_one, powerset_insert, sum_union dis, sum_image inj]
  congr 1
  apply sum_congr rfl
  intro w hw
  rw [card_insert_of_notMem (hn _ hw), sum_insert (hn _ hw), ← add_assoc,
    Nat.cast_add, Nat.cast_one]
  simp only [eq_sub_iff_add_eq]

private theorem azero (r : ℕ) (k : ℤ) (b : ℕ) :
    A r 0 k b = if k = 0 then wt r b else 0 := by
  simp [A, eq_comm]

private theorem per (r n : ℕ) (k : ℤ) (b c : ℕ) (h : b % 5 = c % 5) :
    A r n k b = A r n k c := by
  unfold A
  apply sum_congr rfl
  intro w _
  unfold wt
  rw [Nat.add_mod b, Nat.add_mod c, h]

private theorem neg (r n : ℕ) (k : ℤ) (b : ℕ) (h : k < 0) : A r n k b = 0 := by
  unfold A
  apply sum_eq_zero
  intro w _
  rw [ite_eq_right (by omega)]

private theorem cancel (r n : ℕ) (k : ℤ) :
    A r n k 0 + A r n k 1 + A r n k 2 + A r n k 3 + A r n k 4 = 0 := by
  unfold A
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro w _
  by_cases hw : (w.card : ℤ) = k
  · simp only [hw, ite_true, wt]
    split_ifs <;> omega
  · simp only [hw, ite_false, add_zero]


-- In the last block the selected indices contribute their residues 0 through 4.
-- For sizes 1, 2, 3, 4, each residue sum occurs 1, 2, 2, 1 times respectively.
private theorem fiveStep (r t : ℕ) (k : ℤ) :
    A r (5*(t+1)) k 0 = A r (5*t) k 0 + A r (5*t) (k-5) 0 := by
  have block (j : ℕ) (u : ℤ) (b : ℕ) :
      A r (5*t+j+1) u b = A r (5*t+j) u b + A r (5*t+j) (u-1) (b+j) := by
    rw [step, per r _ (u-1) (b+(5*t+j)) (b+j) (by omega)]
  have first (u : ℤ) (b : ℕ) :
      A r (5*t+1) u b = A r (5*t) u b + A r (5*t) (u-1) b := block 0 u b
  let B (u : ℤ) (b : ℕ) := A r (5*t) u b
  have red (u : ℤ) (b : ℕ) : A r (5*t) u b = B u (b % 5) :=
    per _ _ _ _ _ (Nat.mod_mod _ _).symm
  have zero (u : ℤ) : B u 0 + B u 1 + B u 2 + B u 3 + B u 4 = 0 :=
    cancel r (5*t) u
  rw [show 5*(t+1) = 5*t+1+1+1+1+1 by omega,
    show k-5 = k-1-1-1-1-1 by omega]
  simp only [block, first, red]
  norm_num only
  linarith only [zero (k-1), zero (k-1-1), zero (k-1-1-1), zero (k-1-1-1-1)]

private theorem five (r t a : ℕ) :
    A r (5*t) (5*(a : ℤ)) 0 = (Nat.choose t a : ℤ) * wt r 0 := by
  induction t generalizing a with
  | zero =>
    rw [Nat.mul_zero, azero]
    cases a with
    | zero => simp
    | succ a =>
      rw [ite_eq_right (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
  | succ t ih =>
    rw [fiveStep, ih]
    cases a with
    | zero =>
      rw [neg _ _ _ _ (by omega)]
      simp
    | succ a =>
      rw [show 5 * ((a.succ : ℕ) : ℤ) - 5 = 5 * (a : ℤ) by omega, ih,
        Nat.choose_succ_succ, Nat.cast_add]
      ring



private theorem test25 (a i n v : ℕ)
    (h : v % 25 = (5 * 2^n * (3*a+2*i)) % 25) :
    25 ∣ v ↔ i % 5 = a % 5 := by
  have p : 25 ∣ v ↔ 25 ∣ 5 * 2^n * (3*a+2*i) := by
    rw [Nat.dvd_iff_mod_eq_zero, h, ← Nat.dvd_iff_mod_eq_zero]
  rw [p, mul_assoc]
  have aux (u : ℕ) : 25 ∣ 5 * u ↔ 5 ∣ u :=
    ⟨fun d => Nat.dvd_of_mul_dvd_mul_left (k:=5) (by decide) d,
      fun d => Nat.mul_dvd_mul_left 5 d⟩
  rw [aux]
  have co : Nat.Coprime 5 (2^n) := Nat.Coprime.pow_right n (by decide)
  refine Iff.trans ⟨fun h => co.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩ ?_
  omega

private theorem test125 (d v : ℕ) (_hd : 0 < d) (hq : d / Nat.gcd d v = 5) :
    125 ∣ d ↔ 25 ∣ v := by
  have e : 5 * Nat.gcd d v = d := by rw [← hq, Nat.div_mul_cancel (Nat.gcd_dvd_left d v)]
  constructor
  · intro h
    have h' : 5 * 25 ∣ 5 * Nat.gcd d v := e.symm ▸ h
    exact dvd_trans (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) h') (Nat.gcd_dvd_right _ _)
  · intro h
    have a : 5 ∣ d := ⟨_, e.symm⟩
    have b := Nat.dvd_gcd a (show 5 ∣ v by omega)
    have c := Nat.mul_dvd_mul_left 5 b
    rw [e] at c
    have g := Nat.dvd_gcd (show 25 ∣ d from c) h
    have r := Nat.mul_dvd_mul_left 5 g
    rw [e] at r
    exact r

private theorem excess (r t a : ℕ) :
    let S := (range (5*t)).powersetCard (5*a)
    let Z := (S.filter (fun w => (∑ i ∈ w, i) % 5 = r % 5)).card
    5 * (Z : ℤ) - Nat.choose (5*t) (5*a) = (Nat.choose t a : ℤ) * wt r 0 := by
  intro S Z
  rw [← five]
  have total : S.card = Nat.choose (5*t) (5*a) := by rw [card_powersetCard, card_range]
  have h : A r (5*t) (5*(a : ℤ)) 0 = ∑ w ∈ S, wt r (∑ i ∈ w, i) := by
    unfold A S
    rw [powersetCard_eq_filter, sum_filter]
    apply sum_congr rfl
    intro w _
    rw [zero_add]
    split_ifs <;> first | rfl | omega
  rw [h, ← total]
  have idn (w : Finset ℕ) : wt r (∑ i ∈ w, i) =
      5 * (if (∑ i ∈ w, i) % 5 = r % 5 then (1:ℤ) else 0) - 1 := by
    unfold wt
    split <;> norm_num
  simp_rw [idn]
  rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one]

end FiveInversionsProof

open FiveInversionsProof in
theorem Conjectures.Collatz.IntegerFiveInversions : (by
  classical
  exact (∀ t a : ℕ, 0 < a → a < t → let d := 2 ^ (10*t+5*a) - 3 ^ (10*t-5*a); let S := (Finset.range (5*t)).powersetCard (5*a); let F : Finset ℕ → ℕ := fun w => (Nat.rec (motive := fun _ => ℕ × ℕ) (0,0) (fun i v => if i ∈ w then (v.1+3,3*v.2+2^(v.1+2)) else (v.1+2,9*v.2+5*2^v.1)) (5*t)).2; let I : Finset ℕ → ℕ := fun w => w.sum (fun i => ((Finset.range (5*t)).filter (fun j => i < j ∧ j ∉ w)).card); let M := (S.filter (fun w => 25 ∣ F w)).card; (∀ w ∈ S, (F w % 25 = (5 * 2^(10*t+5*a) * (3*a+2*I w)) % 25) ∧ ((25 ∣ F w) ↔ (I w % 5 = a % 5)) ∧ (0 < d → d / Nat.gcd d (F w) = 5 → ((125 ∣ d) ↔ (I w % 5 = a % 5)))) ∧ 5 * M + Nat.choose t a = Nat.choose (5*t) (5*a) + (if 5 ∣ a then 5*Nat.choose t a else 0))) := by
  intro t a ha ht d S F I' M
  have rule (w : Finset ℕ) (hw : w ∈ S) : 25 ∣ F w ↔ I' w % 5 = a % 5 :=
    test25 a (I' w) (10*t+5*a) (F w) (residue t a ha ht w hw)
  constructor
  · intro w hw
    refine ⟨residue t a ha ht w hw, rule w hw, ?_⟩
    intro hd hq
    exact (test125 d (F w) hd hq).trans (rule w hw)
  · let r := 5 - a % 5
    have eq : M = (S.filter (fun w => (∑ i ∈ w, i) % 5 = r % 5)).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro w hw
      exact (rule w hw).trans (index t a w hw)
    have e : 5 * (M : ℤ) - Nat.choose (5*t) (5*a) = (Nat.choose t a : ℤ) * wt r 0 := by
      rw [eq]
      exact excess r t a
    unfold wt r at e
    split at e <;> split <;> omega
