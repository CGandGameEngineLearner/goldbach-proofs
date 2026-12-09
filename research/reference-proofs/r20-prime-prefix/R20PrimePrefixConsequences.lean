import R20PrimePrefixRank

/-! Exact formulations of Kátai and Phong's 2015 Conjecture 2, an elementary
count of exceptional primes on every finite interval, and interpolation into
arbitrary abelian groups on an individual prime prefix. -/

/- A prime without descent introduces one new positive even difference for every
earlier odd prime. Counting these differences gives an explicit exceptional-set bound. -/

open scoped Classical BigOperators

noncomputable section
namespace R20Prefix

private theorem prime_prefix_mem {q n : ℕ} :
    q ∈ primesTo n ↔ 3 ≤ q ∧ q ≤ n ∧ q.Prime ∧ Odd q := by
  simp [primesTo, and_assoc]

private theorem earlier_lt {q p : ℕ} (hq : q ∈ primesTo (p - 1)) : q < p := by
  obtain ⟨h3, hle, _⟩ := prime_prefix_mem.mp hq
  omega

private theorem move_before {q n p : ℕ} (hq : q ∈ primesTo n) (hlt : q < p) :
    q ∈ primesTo (p - 1) := by
  obtain ⟨h3, _, hpr, ho⟩ := prime_prefix_mem.mp hq
  exact prime_prefix_mem.mpr ⟨h3, by omega, hpr, ho⟩

/-- Descent is exactly a repetition of one of the new positive differences. -/
theorem descent_iff_repeated_difference (p : ℕ) :
    Descends p ↔ ∃ q ∈ primesTo (p - 1), ∃ a ∈ primesTo (p - 1),
      ∃ b ∈ primesTo (p - 1), p - q = b - a := by
  constructor
  · rintro ⟨a, q, b, ha, hq, hb, he⟩
    exact ⟨q, hq, a, ha, b, hb, by omega⟩
  · rintro ⟨q, hq, a, ha, b, hb, he⟩
    have := earlier_lt hq
    exact ⟨a, q, b, ha, hq, hb, by omega⟩

def failedPrimes (X : ℕ) : Finset ℕ :=
  (primesTo X).filter fun p => 7 ≤ p ∧ ¬ Descends p

def failurePairs (X : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (failedPrimes X).sigma fun p => primesTo (p - 1)

def halfDifference (z : Σ _ : ℕ, ℕ) : ℕ := (z.1 - z.2) / 2

private theorem recover_difference {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    2 * ((p - q) / 2) = p - q := by
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hq
  omega

/-- Distinct pairs from failed primes never spend the same even difference. -/
theorem halfDifference_injective (X : ℕ) :
    Set.InjOn halfDifference (failurePairs X : Set (Σ _ : ℕ, ℕ)) := by
  rintro ⟨p, q⟩ hx ⟨r, s⟩ hy he
  have Hx : p ∈ failedPrimes X ∧ q ∈ primesTo (p - 1) := Finset.mem_sigma.mp hx
  have Hy : r ∈ failedPrimes X ∧ s ∈ primesTo (r - 1) := Finset.mem_sigma.mp hy
  obtain ⟨hp, hq⟩ := Hx
  obtain ⟨hr, hs⟩ := Hy
  obtain ⟨hpX, _, hnp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hrX, _, hnr⟩ := Finset.mem_filter.mp hr
  have hqp := earlier_lt hq
  have hsr := earlier_lt hs
  have h₁ := recover_difference (prime_prefix_mem.mp hpX).2.2.2 (prime_prefix_mem.mp hq).2.2.2
  have h₂ := recover_difference (prime_prefix_mem.mp hrX).2.2.2 (prime_prefix_mem.mp hs).2.2.2
  change (p - q) / 2 = (r - s) / 2 at he
  have hd : p - q = r - s := by omega
  have hpr : p = r := by
    rcases lt_trichotomy p r with hlt | h | hgt
    · exact False.elim (hnr ((descent_iff_repeated_difference r).mpr
        ⟨s, hs, q, move_before hq (hqp.trans hlt), p, move_before hpX hlt, hd.symm⟩))
    · exact h
    · exact False.elim (hnp ((descent_iff_repeated_difference p).mpr
        ⟨q, hq, s, move_before hs (hsr.trans hgt), r, move_before hrX hgt, hd⟩))
  subst r
  have hqs : q = s := by omega
  subst s
  rfl

private theorem earlier_card {p : ℕ} (h7 : 7 ≤ p) (hp : p.Prime) :
    (primesTo (p - 1)).card = Nat.primeCounting p - 2 := by
  have he : primesTo (p - 1) = ((Nat.primesLE p).erase 2).erase p := by
    ext q
    constructor
    · intro hq
      obtain ⟨h3, hle, hpr, _⟩ := prime_prefix_mem.mp hq
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr
        ⟨by omega, Nat.mem_primesLE.mpr ⟨by omega, hpr⟩⟩⟩
    · intro hq
      obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
      obtain ⟨h2, hq⟩ := Finset.mem_erase.mp hq
      obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hq
      have := hpr.two_le
      exact prime_prefix_mem.mpr ⟨by omega, by omega, hpr, hpr.odd_of_ne_two h2⟩
  have h2 : 2 ∈ Nat.primesLE p := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have hpm : p ∈ (Nat.primesLE p).erase 2 :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_primesLE.mpr ⟨le_rfl, hp⟩⟩
  rw [he, Finset.card_erase_of_mem hpm, Finset.card_erase_of_mem h2,
    Nat.primesLE_card_eq_primeCounting]
  omega

/-- For every cutoff, the total number of earlier odd primes over all failures
is bounded by the number of positive even differences at most `X - 3`. -/
theorem weighted_failures_le (X : ℕ) :
    ∑ p ∈ failedPrimes X, (Nat.primeCounting p - 2) ≤ (X - 3) / 2 := by
  have hmap : Set.MapsTo halfDifference (failurePairs X : Set (Σ _ : ℕ, ℕ))
      (Finset.Ioc 0 ((X - 3) / 2) : Set ℕ) := by
    rintro ⟨p, q⟩ h
    have Hz : p ∈ failedPrimes X ∧ q ∈ primesTo (p - 1) := Finset.mem_sigma.mp h
    obtain ⟨hp, hq⟩ := Hz
    obtain ⟨hpX, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hp_le, _, hop⟩ := prime_prefix_mem.mp hpX
    obtain ⟨hq3, _, _, hoq⟩ := prime_prefix_mem.mp hq
    have hlt := earlier_lt hq
    have he := recover_difference hop hoq
    apply Finset.mem_Ioc.mpr
    change 0 < (p - q) / 2 ∧ (p - q) / 2 ≤ (X - 3) / 2
    omega
  have hcard := Finset.card_le_card_of_injOn _ hmap (halfDifference_injective X)
  rw [failurePairs, Finset.card_sigma, Nat.card_Ioc, Nat.sub_zero] at hcard
  convert hcard using 1
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpX, h7, _⟩ := Finset.mem_filter.mp hp
  exact (earlier_card h7 (prime_prefix_mem.mp hpX).2.2.1).symm

/-- Conjecture 2 of Kátai and Phong, Publ. Math. Debrecen 86 (2015), p. 469.
The original quantifies over all primes and writes the signed equality in ℤ. -/
def KataiPhongConjectureTwo : Prop :=
  ∀ P : ℕ, 7 ≤ P → P.Prime → ∃ p₁ p₂ p₃ : ℕ,
    p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ < P ∧ p₂ < P ∧ p₃ < P ∧
      (P : ℤ) = (p₁ : ℤ) + p₂ - p₃

/-- The strict bounds exclude the prime 2 from every witness in the original
conjecture. The endpoint `P = 7` allows the repeated positive summands `5,5`. -/
theorem allDescent_iff_kataiPhong : AllDescent ↔ KataiPhongConjectureTwo := by
  constructor
  · intro h P h7 hP
    obtain ⟨a, b, c, ha, hb, hc, he⟩ := h P hP h7
    exact ⟨b, c, a, (prime_prefix_mem.mp hb).2.2.1, (prime_prefix_mem.mp hc).2.2.1,
      (prime_prefix_mem.mp ha).2.2.1, earlier_lt hb, earlier_lt hc, earlier_lt ha, by omega⟩
  · intro h P hP h7
    obtain ⟨b, c, a, hb, hc, ha, hbP, hcP, haP, he⟩ := h P h7 hP
    have hnat : P + a = b + c := by omega
    have hodd : P % 2 = 1 := hP.eq_two_or_odd.resolve_left (by omega)
    have htwo : a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2 := by
      rcases ha.eq_two_or_odd with h₁ | h₁ <;>
        rcases hb.eq_two_or_odd with h₂ | h₂ <;>
        rcases hc.eq_two_or_odd with h₃ | h₃ <;> omega
    have inside {q : ℕ} (hq : q.Prime) (hlt : q < P) (hne : q ≠ 2) :
        q ∈ primesTo (P - 1) := by
      have := hq.two_le
      exact prime_prefix_mem.mpr ⟨by omega, by omega, hq, hq.odd_of_ne_two hne⟩
    exact ⟨a, b, c, inside ha haP htwo.1, inside hb hbP htwo.2.1,
      inside hc hcP htwo.2.2, hnat⟩

theorem all_ranks_iff_kataiPhong :
    (∀ m : ℕ, 5 ≤ m → RankAt m) ↔ KataiPhongConjectureTwo :=
  frozen_rank_iff_descent.trans allDescent_iff_kataiPhong


private theorem count_increases_at_prime {Y p : ℕ} (hyp : Y < p) (hp : p.Prime) :
    Nat.primeCounting Y < Nat.primeCounting p := by
  have hs : Nat.primesLE Y ⊂ Nat.primesLE p := by
    apply Finset.ssubset_iff_exists_subset_erase.mpr
    refine ⟨p, Nat.mem_primesLE.mpr ⟨le_rfl, hp⟩, ?_⟩
    intro q hq
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hq
    exact Finset.mem_erase.mpr ⟨by omega, Nat.mem_primesLE.mpr ⟨by omega, hprime⟩⟩
  simpa using Finset.card_lt_card hs

/-- Every dyadic interval has a directly computable budget, with the left
endpoint excluded and the right endpoint included. -/
theorem dyadic_failure_count (Y : ℕ) (hY : 3 ≤ Y) :
    ((failedPrimes (2 * Y)).filter fun p => Y < p).card ≤
      (Y - 2) / (Nat.primeCounting Y - 1) := by
  let F := (failedPrimes (2 * Y)).filter fun p => Y < p
  have hπ : 2 ≤ Nat.primeCounting Y :=
    (by decide : 2 ≤ Nat.primeCounting 3).trans (Nat.monotone_primeCounting hY)
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  change F.card * (Nat.primeCounting Y - 1) ≤ Y - 2
  calc
    _ = ∑ p ∈ F, (Nat.primeCounting Y - 1) := by simp
    _ ≤ ∑ p ∈ F, (Nat.primeCounting p - 2) := by
      apply Finset.sum_le_sum
      intro p hm
      obtain ⟨hfail, hyp⟩ := Finset.mem_filter.mp hm
      obtain ⟨hprefix, _⟩ := Finset.mem_filter.mp hfail
      have hp := (Finset.mem_filter.mp hprefix).2.1
      have := count_increases_at_prime hyp hp
      omega
    _ ≤ ∑ p ∈ failedPrimes (2 * Y), (Nat.primeCounting p - 2) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ (2 * Y - 3) / 2 := weighted_failures_le (2 * Y)
    _ = Y - 2 := by omega

end R20Prefix

end

/- Values of a Freiman homomorphism on a single finite prime prefix. -/

open scoped Classical BigOperators
noncomputable section

namespace R20Local

open R20Prefix

/-- Pair the coefficients of a finitely supported relation with values in any abelian group. -/
def eval {A : Type*} [AddCommGroup A] (S : Finset ℕ) (g : ℕ → A) : Vector →ₗ[ℤ] A :=
  ∑ i ∈ S, (LinearMap.proj (R := ℤ) (φ := fun _ : ℕ => ℤ) i).smulRight (g i)

@[simp] theorem eval_unit {A : Type*} [AddCommGroup A] (S : Finset ℕ) (g : ℕ → A)
    {i : ℕ} (hi : i ∈ S) : eval S g (unitVector i) = g i := by
  simp [eval, unitVector, LinearMap.sum_apply, Pi.single_apply, ite_smul, hi, eq_comm]

theorem affine_values {A : Type*} [AddCommGroup A] {S : Finset ℕ} (g : ℕ → A)
    (h3 : 3 ∈ S) (h5 : 5 ∈ S)
    (hrel : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a+b = c+d → g a + g b = g c + g d)
    (hA : ∀ p ∈ S, affineRow p ∈ lattice S) :
    ∀ p ∈ S, g p = g 3 + ((p-3)/2) • (g 5 - g 3) := by
  have hann : lattice S ≤ LinearMap.ker (eval S g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,c,d,ha,hb,hc,hd,hs,rfl⟩
    change eval S g (row a b c d) = 0
    simp only [row, map_sub, map_add, eval_unit S g ha, eval_unit S g hb,
      eval_unit S g hc, eval_unit S g hd]
    rw [hrel a ha b hb c hc d hd hs]
    abel
  intro p hp
  have he := LinearMap.mem_ker.mp (hann (hA p hp))
  simpa only [affineRow, map_sub, map_add, map_nsmul, eval_unit S g hp,
    eval_unit S g h3, eval_unit S g h5, sub_eq_zero] using he

/-- On each sufficiently large truncation, a map on that truncation satisfying its
own equal-sum relations is affine there, for every target abelian group. -/
theorem eventual_prefix_interpolation : ∃ M ≥ 5, ∀ m ≥ M,
    ∀ (A : Type*) [AddCommGroup A] (g : ℕ → A),
      (∀ a ∈ primesTo m, ∀ b ∈ primesTo m, ∀ c ∈ primesTo m, ∀ d ∈ primesTo m,
        a+b = c+d → g a + g b = g c + g d) →
      ∀ p ∈ primesTo m, g p = g 3 + ((p-3)/2) • (g 5 - g 3) := by
  obtain ⟨M,hM,h⟩ := R20Global.eventual_affine_membership
  refine ⟨M,hM,?_⟩
  intro m hm A _ g hrel
  have h3 : 3 ∈ primesTo m :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  have h5 : 5 ∈ primesTo m :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  exact affine_values g h3 h5 hrel (h m hm)

/-- Interpolation tested on a single finite prefix, with every abelian target group. -/
def Interpolates (m : ℕ) : Prop :=
  ∀ (A : Type) [AddCommGroup A] (g : ℕ → A),
    (∀ a ∈ primesTo m, ∀ b ∈ primesTo m, ∀ c ∈ primesTo m, ∀ d ∈ primesTo m,
      a+b = c+d → g a + g b = g c + g d) →
    ∀ p ∈ primesTo m, g p = g 3 + ((p-3)/2) • (g 5 - g 3)

/-- The quotient by the finite relation lattice tests every integral affine deviation. -/
theorem interpolates_iff {m : ℕ} (hm : 5 ≤ m) :
    Interpolates m ↔ ∀ p ∈ primesTo m, affineRow p ∈ lattice (primesTo m) := by
  constructor
  · intro h p hp
    let S := primesTo m
    let Q := Vector ⧸ lattice S
    let proj := (lattice S).mkQ
    let g := fun i => proj (unitVector i)
    have hg : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        a+b = c+d → g a + g b = g c + g d := by
      intro a ha b hb c hc d hd he
      have hrow : row a b c d ∈ lattice S := Submodule.subset_span ⟨a,b,c,d,ha,hb,hc,hd,he,rfl⟩
      have hz : proj (row a b c d) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hrow
      simpa only [g, row, map_sub, map_add, sub_sub, sub_eq_zero] using hz
    have hp' := h Q g hg p hp
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change proj (affineRow p) = 0
    simpa only [g, affineRow, map_sub, map_add, map_nsmul, sub_eq_zero] using hp'
  · intro h A _ g hg
    have h3 : 3 ∈ primesTo m :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
    have h5 : 5 ∈ primesTo m :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,hm⟩,by decide⟩
    exact affine_values g h3 h5 hg h

/-- The word “every” on both sides includes every earlier truncation. -/
theorem all_prefixes_iff : (∀ m, 5 ≤ m → RankAt m) ↔ ∀ m, 5 ≤ m → Interpolates m := by
  constructor
  · intro h m hm
    apply (interpolates_iff hm).mpr
    apply affine_of_descent
    intro p hp hp7
    have hpri : p.Prime := (Finset.mem_filter.mp hp).2.1
    exact descent_of_rank hpri hp7 (h p (by omega))
  · intro h m hm
    have h3 : 3 ∈ primesTo m :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
    have h5 : 5 ∈ primesTo m :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,hm⟩,by decide⟩
    have hA := (interpolates_iff hm).mp (h m hm)
    exact rank_eq_of_affine h3 h5 (fun p hp => hA p
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))

end R20Local

end

#print axioms R20Prefix.all_ranks_iff_kataiPhong
#print axioms R20Prefix.descent_iff_repeated_difference
#print axioms R20Prefix.halfDifference_injective
#print axioms R20Prefix.weighted_failures_le
#print axioms R20Prefix.dyadic_failure_count
#print axioms R20Local.affine_values
#print axioms R20Local.interpolates_iff
#print axioms R20Local.all_prefixes_iff
#print axioms R20Local.eventual_prefix_interpolation
