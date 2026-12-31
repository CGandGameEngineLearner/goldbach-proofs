import Conjectures.TriangleLogSaving.Gv03.Progress

-- CRT reindexing adapted from our private GU06 and GP06 drafts.
open Finset
open scoped Classical
noncomputable section
namespace CellP

private theorem phiT (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime) :
    (Nat.totient (∏ p ∈ T, p) : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T ht ih =>
    have h := hp p (mem_insert_self _ _)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have cop : p.Coprime (∏ q ∈ T, q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      exact (Nat.coprime_primes h (hT q hq)).mpr (by rintro rfl; contradiction)
    rw [prod_insert ht, prod_insert ht, Nat.totient_mul cop, Nat.totient_prime h,
      Nat.cast_mul, Nat.cast_sub h.one_le, Nat.cast_one, ih hT]

private def shiftSet (a h p : ℕ) (S : Finset ℕ) : Finset (ZMod p) :=
  (res a S p).image fun b : ℕ => ((b : ZMod p) - a) * h

private theorem shiftCard (a h p : ℕ) (S : Finset ℕ) (hc : h.Coprime p) :
    (shiftSet a h p S).card = (res a S p).card := by
  unfold shiftSet
  refine card_image_of_injOn ?_
  intro x hx y hy he
  have hxy : (x : ZMod p) = y := sub_left_injective (b := (a : ZMod p)) ((ZMod.isUnit_iff_coprime h p).mpr hc
    |>.mul_left_inj.mp he)
  obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_erase.mp hx).2
  obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_erase.mp hy).2
  rw [ZMod.natCast_mod, ZMod.natCast_mod] at hxy
  exact (ZMod.natCast_eq_natCast_iff i j p).mp hxy

private theorem shiftMem (a h p z : ℕ) (S : Finset ℕ) (hp : p.Prime) (hc : h.Coprime p) :
    (z : ZMod p) ∈ shiftSet a h p S ↔
      p.Coprime z ∧ ∃ b ∈ S, (z+a*h) % p = (b*h) % p := by
  have H (b : ℕ) : (((b % p : ℕ) : ZMod p) - a) * h = z ↔
      (z+a*h) % p = (b*h) % p := by
    rw [ZMod.natCast_mod, sub_mul, sub_eq_iff_eq_add, eq_comm]
    exact (show (z : ZMod p) + a * h = b * h ↔ _ by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.ModEq] using ZMod.natCast_eq_natCast_iff (z+a*h) (b*h) p)
  rw [shiftSet, mem_image, hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨x, hx, hz⟩
    obtain ⟨hxa, hx⟩ := mem_erase.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    refine ⟨?_, b, hb, (H b).mp hz⟩
    intro h0
    rw [h0, ZMod.natCast_mod, ← zero_mul (h : ZMod p)] at hz
    exact hxa ((ZMod.natCast_eq_natCast_iff b a p).mp
      (sub_eq_zero.mp (((ZMod.isUnit_iff_coprime h p).mpr hc).mul_left_inj.mp hz)))
  · rintro ⟨hz, b, hb, he⟩
    refine ⟨b % p, mem_erase.mpr ⟨?_, mem_image_of_mem (· % p) hb⟩, (H b).mpr he⟩
    intro heq
    apply hz
    rw [← (H b).mpr he, heq, ZMod.natCast_mod, sub_self, zero_mul]

private theorem classSum (C : ℝ) (hC : 0 < C)
    (H : ∀ (n q a l u : ℕ), 1024 ≤ n → 0 < q → q ≤ n →
      a.Coprime q → l ≤ u → u ≤ n →
      |(∑ z ∈ (Ico l u).filter (fun z => z % q = a % q), tw z) -
        ((u-l : ℕ) : ℝ) / (Nat.totient q : ℝ)| ≤ C * tau n ^ 4 * Real.sqrt n)
    (n q l u : ℕ) [NeZero q] (hn : 1024 ≤ n) (hqn : q ≤ n) (hlu : l ≤ u) (hun : u ≤ n)
    (R : Finset (ZMod q)) (hc : ∀ r ∈ R, (ZMod.val r).Coprime q) :
    |(∑ z ∈ (Ico l u).filter (fun z : ℕ => (z : ZMod q) ∈ R), tw z) -
      ((u-l : ℕ) : ℝ) * (R.card / (Nat.totient q : ℝ))| ≤ C * tau n ^ 4 * Real.sqrt n * q := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : R.card ≤ q := by simpa only [ZMod.card] using card_le_univ R
  have hmain : ((u-l : ℕ) : ℝ) * (R.card / (Nat.totient q : ℝ)) =
      ∑ _r ∈ R, ((u-l : ℕ) : ℝ) / (Nat.totient q : ℝ) := by
    rw [sum_const, nsmul_eq_mul]
    ring
  rw [← sum_fiberwise_eq_sum_filter (Ico l u) R (fun z : ℕ => (z : ZMod q)) tw, hmain,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => C * tau n ^ 4 * Real.sqrt n) ?_).trans ?_
  · intro r hr
    have he : (Ico l u).filter (fun z : ℕ => (z : ZMod q) = r) =
        (Ico l u).filter (fun z => z % q = r.val % q) := by
      refine filter_congr fun z _ => ?_
      have h := ZMod.natCast_eq_natCast_iff z r.val q
      rw [ZMod.natCast_zmod_val] at h
      exact h
    rw [he]
    exact H n q r.val l u hn hq hqn (hc r hr) hlu hun
  · rw [sum_const, nsmul_eq_mul, mul_comm (R.card : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)

theorem crossP : ∃ C : ℝ, 0 < C ∧ ∀ (n h a l u : ℕ) (S T : Finset ℕ),
    1024 ≤ n → (∃ j : ℕ, h = 2^j) → l ≤ u → u ≤ n → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p < l) →
    (∏ p ∈ T, p) ≤ n →
    |(∑ z ∈ (Ico l u).filter (fun z => ∀ p ∈ T, ∃ b ∈ S, (z+a*h) % p = (b*h) % p), tw z)
       - ((u-l : ℕ) : ℝ) * ∏ p ∈ T, ((res a S p).card : ℝ) / ((p:ℝ)-1)| ≤
      C * tau n ^ 4 * Real.sqrt n * ∏ p ∈ T, (p:ℝ) := by
  obtain ⟨C, hC, H⟩ := progress
  refine ⟨C, hC, ?_⟩
  intro n h a l u S T hn hh hlu hun hT hprod
  have hp : ∀ p ∈ T, Nat.Prime p := fun p ht => (hT p ht).1
  have hc : ∀ p ∈ T, h.Coprime p := by
    obtain ⟨j, rfl⟩ := hh
    intro p ht
    exact (((Nat.coprime_primes (hp p ht) Nat.prime_two).mpr (hT p ht).2.1).pow_right j).symm
  let q := ∏ p : T, p.val
  have hq : q = ∏ p ∈ T, p := prod_attach T id
  have : NeZero q := ⟨(prod_pos fun p _ => (hp p.val p.property).pos).ne'⟩
  let e : ZMod q ≃+* (∀ p : T, ZMod p.val) :=
    ZMod.prodEquivPi (fun p : T => p.val) fun i j hij =>
      (Nat.coprime_primes (hp _ i.property) (hp _ j.property)).mpr
        (fun he => hij (Subtype.ext he))
  let s := fun p : T => shiftSet a h p.val S
  let R := univ.filter fun x : ZMod q => e x ∈ Fintype.piFinset s
  have card : R.card = ∏ p ∈ T, (res a S p).card := by
    calc
      _ = (Fintype.piFinset s).card := card_equiv e.toEquiv (fun x => by
        simp only [R, mem_filter, mem_univ, true_and]; rfl)
      _ = ∏ p : T, (res a S p.val).card := by
        rw [Fintype.card_piFinset]
        exact prod_congr rfl fun p _ => shiftCard a h _ S (hc _ p.property)
      _ = _ := prod_attach T (fun p => (res a S p).card)
  have mem (z : ℕ) : (z : ZMod q) ∈ R ↔
      ∀ p ∈ T, p.Coprime z ∧ ∃ b ∈ S, (z+a*h) % p = (b*h) % p := by
    simp only [R, mem_filter, mem_univ, true_and, map_natCast, Fintype.mem_piFinset,
      Pi.natCast_apply, s, Subtype.forall]
    exact forall_congr' fun p => forall_congr' fun ht => shiftMem a h p z S (hp p ht) (hc p ht)
  have cop : ∀ r ∈ R, (ZMod.val r).Coprime q := by
    intro r hr
    have he := (mem r.val).mp (by rwa [ZMod.natCast_zmod_val])
    conv => rhs; rw [hq]
    exact Nat.coprime_prod_right_iff.mpr fun p ht => (he p ht).1.symm
  have eq : (∑ z ∈ (Ico l u).filter (fun z => ∀ p ∈ T, ∃ b ∈ S,
      (z+a*h) % p = (b*h) % p), tw z) =
      ∑ z ∈ (Ico l u).filter (fun z : ℕ => (z : ZMod q) ∈ R), tw z := by
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun z hz => ?_
    by_cases hzp : z.Prime
    · have iffZ : (z : ZMod q) ∈ R ↔
          ∀ p ∈ T, ∃ b ∈ S, (z+a*h) % p = (b*h) % p := by
        rw [mem]
        exact forall_congr' fun p => forall_congr' fun ht => and_iff_right
          ((Nat.coprime_primes (hp p ht) hzp).mpr
            (ne_of_lt ((hT p ht).2.2.trans_le (mem_Ico.mp hz).1)))
      simp only [iffZ]
    · simp [tw, hzp]
  rw [eq, prod_div_distrib, ← Nat.cast_prod, ← card, ← phiT T hp, ← Nat.cast_prod, ← hq]
  exact classSum C hC H n q l u hn (hq.le.trans hprod) hlu hun R cop

end CellP
