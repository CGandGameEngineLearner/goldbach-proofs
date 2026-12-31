import Conjectures.TriangleLogSaving.Gv03.AvgNum

-- CRT reindexing adapted from our private GU06 draft, following kamyururi's Gu01.
open Finset Filter Real
open scoped Classical
noncomputable section
namespace CellP

private theorem periodBound (q : ℕ) [NeZero q] (f : ZMod q → Prop) [DecidablePred f] (Q : ℕ) :
    |(((range Q).filter fun i : ℕ => f (i : ZMod q)).card : ℝ) -
      Q * ((univ.filter f).card / (q : ℝ))| ≤ q := by
  have hq : 0 < q := NeZero.pos q
  have qr : (0 : ℝ) < q := by exact_mod_cast hq
  have hf : ((univ.filter f).card : ℝ) ≤ q := by
    exact_mod_cast (show (univ.filter f).card ≤ q by
      simpa only [card_univ, ZMod.card] using card_filter_le univ f)
  have full : ((range q).filter fun i : ℕ => f (i : ZMod q)).card = (univ.filter f).card := by
    apply card_bij (fun (i : ℕ) _ => (i : ZMod q))
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    · intro i hi j hj h
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1),
        Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)] using congrArg ZMod.val h
    · intro z hz
      refine ⟨z.val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt z), ?_⟩, ZMod.natCast_zmod_val z⟩
      rw [ZMod.natCast_zmod_val]
      exact (mem_filter.mp hz).2
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    by_cases h : Q < q
    · have hm := card_filter_le (range Q) fun i : ℕ => f (i : ZMod q)
      rw [card_range] at hm
      have hm' : ((((range Q).filter fun i : ℕ => f (i : ZMod q)).card) : ℝ) ≤ q := by
        exact_mod_cast hm.trans h.le
      have hs : (Q : ℝ) * ((univ.filter f).card / (q : ℝ)) ≤ q := by
        exact (mul_le_of_le_one_right (by positivity) ((div_le_one qr).mpr hf)).trans
          (by exact_mod_cast h.le)
      exact abs_sub_le_iff.mpr ⟨by linarith [show (0:ℝ) ≤ Q * ((univ.filter f).card / (q:ℝ)) by positivity],
        by linarith [show (0:ℝ) ≤ (((range Q).filter fun i : ℕ => f (i : ZMod q)).card : ℝ) by positivity]⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have hsum : ((range (q+n)).filter fun i : ℕ => f (i : ZMod q)).card =
        (univ.filter f).card + ((range n).filter fun i : ℕ => f (i : ZMod q)).card := by
      rw [← full, card_filter, sum_range_add, card_filter, card_filter]
      simp
    rw [hsum, Nat.cast_add, Nat.cast_add, add_mul, mul_div_cancel₀ _ qr.ne', add_sub_add_left_eq_sub]
    exact ih n (by omega)

private def avoids (P : Finset ℕ) (c : P → ℕ) (i : ℕ) := ∀ p : P, i % p.val ≠ c p

private theorem crtBound (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (c : P → ℕ) (hc : ∀ p : P, c p < p.val) (Q : ℕ) :
    |(((range Q).filter (avoids P c)).card : ℝ) - Q * rat P| ≤ ∏ p ∈ P, (p : ℝ) := by
  let q := ∏ p : P, p.val
  have : NeZero q := ⟨(prod_pos fun p _ => (hp p.val p.property).pos).ne'⟩
  have hn (p : P) : NeZero p.val := ⟨(hp _ p.property).ne_zero⟩
  let e : ZMod q ≃+* (∀ p : P, ZMod p.val) :=
    ZMod.prodEquivPi (fun p : P => p.val) fun i j hij =>
      (Nat.coprime_primes (hp _ i.property) (hp _ j.property)).mpr
        (fun h => hij (Subtype.ext h))
  let s := fun p : P => (univ : Finset (ZMod p.val)).erase (c p : ZMod p.val)
  let F := fun x : ZMod q => e x ∈ Fintype.piFinset s
  let : DecidablePred F := Classical.decPred _
  have cf : (univ.filter F).card = ∏ p ∈ P, (p - 1) := by
    calc
      _ = (Fintype.piFinset s).card := card_equiv e.toEquiv (fun x => by
        simp only [mem_filter, mem_univ, true_and]; rfl)
      _ = ∏ p : P, (p.val - 1) := by
        rw [Fintype.card_piFinset]
        exact prod_congr rfl fun p _ => by
          simp only [s, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
      _ = _ := prod_attach P (fun p => p - 1)
  have eq : (range Q).filter (avoids P c) = (range Q).filter (fun i : ℕ => F (i : ZMod q)) := by
    refine filter_congr fun i _ => ?_
    simp only [F, map_natCast, Fintype.mem_piFinset, Pi.natCast_apply, s, mem_erase, mem_univ,
      and_true, ne_eq, ZMod.natCast_eq_natCast_iff, Nat.ModEq, avoids]
    exact forall_congr' fun p => by rw [Nat.mod_eq_of_lt (hc p)]
  have hq : q = ∏ p ∈ P, p := prod_attach P id
  have hr : rat P = (univ.filter F).card / (q : ℝ) := by
    rw [cf, hq, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    refine prod_congr rfl fun p h => ?_
    rw [Nat.cast_sub (hp _ h).one_le, Nat.cast_one, sub_div, div_self (by exact_mod_cast (hp _ h).ne_zero)]
  rw [eq, hr, ← Nat.cast_prod, ← hq]
  exact periodBound q F Q

private def toss (P : Finset ℕ) (a : ℕ) : Finset (P → ℕ) :=
  Fintype.piFinset (fun p : P => (range p.val).erase (a % p.val))

private def survivors (P : Finset ℕ) (a Q : ℕ) (c : P → ℕ) :=
  ((range Q).filter (avoids P c)).erase a

private theorem approxCount (y a Q : ℕ) (c : oddP y → ℕ) (hc : c ∈ toss (oddP y) a) :
    |((survivors (oddP y) a Q c).card : ℝ) - Q * rat (oddP y)| ≤ (4:ℝ)^y + 1 := by
  have hc' : ∀ p : oddP y, c p < p.val :=
    fun p => mem_range.mp (mem_erase.mp (Fintype.mem_piFinset.mp hc p)).2
  have h := crtBound (oddP y) (fun _ hx => odd_prime hx) c hc' Q
  have hq : (∏ p ∈ oddP y, (p : ℝ)) ≤ (4 : ℝ)^y := by
    rw [← Nat.cast_prod]
    have h' : (∏ p ∈ oddP y, p) ≤ 4^y := by
      refine le_trans ?_ (primorial_le_four_pow y)
      rw [primorial_eq_prod_primesLE]
      exact prod_le_prod_of_subset_of_one_le₀ (erase_subset _ _) (by intros; omega)
        fun _ hp _ => (Nat.mem_primesLE.mp hp).2.one_le
    exact_mod_cast h'
  let T := (range Q).filter (avoids (oddP y) c)
  have h1 : ((T.erase a).card : ℝ) ≤ T.card := by exact_mod_cast card_erase_le
  have h2 : (T.card : ℝ) ≤ (T.erase a).card + (1:ℝ) := by
    exact_mod_cast (show T.card ≤ (T.erase a).card + 1 by
      by_cases ha : a ∈ T
      · rw [card_erase_of_mem ha]; omega
      rw [erase_eq_of_notMem ha]; omega)
  change |((T.erase a).card : ℝ) - Q * rat (oddP y)| ≤ _
  have h3 : |(T.card : ℝ) - Q * rat (oddP y)| ≤ (4:ℝ)^y := h.trans hq
  rw [abs_le] at h3 ⊢
  constructor <;> linarith

private theorem tossCount (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (a : ℕ) (S : Finset ℕ) :
    ((toss P a).card : ℝ) * mulP P a S =
    (((toss P a).filter fun c => ∀ i ∈ S, avoids P c i).card : ℝ) := by
  let D := fun p : ℕ => (range p).erase (a % p)
  have sub (p : ℕ) (h : p ∈ P) : res a S p ⊆ D p := by
    intro x hx
    obtain ⟨hn, hm⟩ := mem_erase.mp hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hm
    exact mem_erase.mpr ⟨hn, mem_range.mpr (Nat.mod_lt _ (hp _ h).pos)⟩
  have eq : ((toss P a).filter fun c => ∀ i ∈ S, avoids P c i) =
      Fintype.piFinset (fun p : P => D p.val \ res a S p.val) := by
    apply Finset.ext
    intro c
    rw [mem_filter, toss, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hm, hx⟩ p
      refine mem_sdiff.mpr ⟨hm p, fun h => ?_⟩
      obtain ⟨i, hi, he⟩ := mem_image.mp (mem_erase.mp h).2
      exact hx i hi p he
    · intro h
      refine ⟨fun p => (mem_sdiff.mp (h p)).1, ?_⟩
      intro i hi p he
      obtain ⟨ha, hb⟩ := mem_sdiff.mp (h p)
      exact hb (mem_erase.mpr ⟨(mem_erase.mp ha).1, mem_image.mpr ⟨i, hi, he⟩⟩)
  rw [eq, toss, Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_prod, mulP,
    ← prod_attach P (fun p => 1 - ((res a S p).card : ℝ) / ((p:ℝ)-1)), attach_eq_univ, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  have hp' := (hp _ p.property).two_le
  have hd : ((D p.val).card : ℝ) = (p.val : ℝ) - 1 := by
    dsimp [D]
    rw [card_erase_of_mem (mem_range.mpr (Nat.mod_lt _ (hp _ p.property).pos)), card_range,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hpos : (1:ℝ) < p.val := by exact_mod_cast (show 1 < p.val by omega)
  rw [card_sdiff_of_subset (sub _ p.property), Nat.cast_sub (card_le_card (sub _ p.property))]
  dsimp [D] at hd ⊢
  rw [hd, mul_sub, mul_one, mul_div_cancel₀ _ (sub_ne_zero.mpr hpos.ne')]

private theorem tossSum (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (a Q k : ℕ) (b : ℝ) :
    ((toss P a).card : ℝ) * (∑ S ∈ choices Q a k, mulP P a S * b^k) =
      ∑ c ∈ toss P a, ((survivors P a Q c).card.choose k : ℝ) * b^k := by
  have eq (c : P → ℕ) : ((choices Q a k).filter fun S => ∀ i ∈ S, avoids P c i) =
      (survivors P a Q c).powersetCard k := by
    apply Finset.ext
    intro S
    rw [mem_filter, choices, mem_powersetCard, mem_powersetCard]
    constructor
    · rintro ⟨⟨h, rfl⟩, ha⟩
      refine ⟨fun i hi => ?_, rfl⟩
      obtain ⟨hn, hm⟩ := mem_erase.mp (h hi)
      exact mem_erase.mpr ⟨hn, mem_filter.mpr ⟨hm, ha i hi⟩⟩
    · rintro ⟨h, rfl⟩
      refine ⟨⟨fun i hi => ?_, rfl⟩, fun i hi => (mem_filter.mp (mem_erase.mp (h hi)).2).2⟩
      obtain ⟨hn, hm⟩ := mem_erase.mp (h hi)
      exact mem_erase.mpr ⟨hn, (mem_filter.mp hm).1⟩
  rw [← sum_mul, ← mul_assoc, ← sum_mul]
  congr 1
  rw [mul_sum]
  simp_rw [tossCount P hp a, ← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_boole, eq, card_powersetCard]

theorem avg (k : ℕ) (ε : ℝ) (he : 0 < ε) : ∀ᶠ t : ℝ in atTop,
  ∀ (Q a : ℕ) (v b : ℝ), 0 ≤ b → b ≤ 1 → rat (oddP (cutoff t)) * b ≤ 2 / t →
  0 ≤ v → v ≤ 12*t → |(Q:ℝ)-v| ≤ 1 →
  |(∑ S ∈ choices Q a k, mulP (oddP (cutoff t)) a S * b ^ k) -
      expo (v * (rat (oddP (cutoff t)) * b)) k| ≤ ε := by
  filter_upwards [avgNum k ε he] with t h
  intro Q a v b hb hb' hrat hv hv' hQ
  let P := oddP (cutoff t)
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ hx => odd_prime hx
  have ht : 0 < ((toss P a).card : ℝ) := by
    apply Nat.cast_pos.mpr
    apply card_pos.mpr
    apply Fintype.piFinset_nonempty.mpr
    intro p
    apply card_pos.mp
    have h2 := (hp _ p.property).two_le
    rw [card_erase_of_mem (mem_range.mpr (Nat.mod_lt _ (hp _ p.property).pos)), card_range]
    omega
  let z := expo (v * (rat P * b)) k
  apply le_of_mul_le_mul_left _ ht
  rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht, mul_sub, tossSum P hp]
  have hc (r : ℝ) : ((toss P a).card : ℝ) * r = ∑ _c ∈ toss P a, r := by
    rw [sum_const, nsmul_eq_mul]
  rw [hc z, hc ε, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hm => ?_)
  exact h Q v b hb hb' hrat hv hv' hQ _ (approxCount (cutoff t) a Q c hm)

end CellP
